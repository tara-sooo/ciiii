"""Necessary congruent-number tests for the four rational distances problem.
Run: python congruent_class_sieve.py --max-n 20000
n=B*D is odd squarefree with prime support 1,7 mod 8.
No BSD assumption; rank bounds are from elementary 2-isogeny descent.
"""
from argparse import ArgumentParser
from collections import Counter
from functools import lru_cache
from math import isqrt, gcd

MODS = (256,81,125,49,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149)
@lru_cache(None)
def table(m):
    return {i*i%m for i in range(m)}, {i**4%m for i in range(m)}

def divisors(n):
    out=[1]
    p=2
    while p*p<=n:
        if n%p==0:
            out += [p*d for d in out]
            while n%p==0:n//=p
        p+=1
    if n>1:out += [n*d for d in out]
    return sorted(out)

def descend(B, ds):
    good=[];failed={}
    for d in ds:
        assert B%d==0
        for m in MODS:
            sq, fourth=table(m)
            a,b=d%m,(B//d)%m
            if not any((a+b*u)%m in sq or (b+a*u)%m in sq for u in fourth):
                failed[d]=m;break
        else:good.append(d)
    return good,failed

@lru_cache(None)
def rank_bound(n):
    ds=divisors(n)
    a,na=descend(-n*n,ds+[-d for d in ds])
    b,nb=descend(4*n*n,divisors(2*n))
    # 2^r = |alpha(E)| |alpha(E')| / 4. Only upper bounds here.
    assert len(a)*len(b)>=4
    return (len(a)*len(b)).bit_length()-3, a,b

def sf_product(a,b):
    return a*b//gcd(a,b)**2

def primes_of(n):
    result=[];p=2
    while p*p<=n:
        if n%p==0:
            result.append(p)
            while n%p==0:n//=p
        p+=1
    if n>1:result.append(n)
    return result

def leg(a,p):
    return pow(a%p,(p-1)//2,p)

def bad_prime(n,d,e,f,p):
    N=n//p
    if d%p and e%p and f%p:
        return leg(d*e,p)!=1 or leg(d*f,p)!=1
    if d%p==0 and e%p==0:
        return leg(-N*(d//p),p)!=1 or leg(-2*N*(e//p),p)!=1
    if d%p==0 and f%p==0:
        return leg(N*(d//p),p)!=1 or leg(2*N*(f//p),p)!=1
    assert e%p==0 and f%p==0
    return leg(-N*(e//p),p)!=1 or leg(N*(f//p),p)!=1

@lru_cache(None)
def sq_scaled(m,d):
    return {d*x*x%m for x in range(m)}

def mod_ok(n,d,e,f,m):
    E=sq_scaled(m,e%m);F=sq_scaled(m,f%m)
    S,_=table(m);a,b=d%m,n%m
    return any((a*x-b)%m in E and (a*x+b)%m in F or
               (a-b*x)%m in E and (a+b*x)%m in F for x in S)

@lru_cache(None)
def full_bound(n):
    out=[];ps=primes_of(n)
    # Full 2-descent triples: x, x-n, x+n; signs +++ or --+.
    for d0 in divisors(n):
        for e0 in divisors(2*n):
            f=sf_product(d0,e0)
            for d,e in ((d0,e0),(-d0,-e0)):
                if any(bad_prime(n,d,e,f,p) for p in ps):continue
                if not all(mod_ok(n,d,e,f,m) for m in (256,81,125,49,11,13,17,19,23,29,31)):continue
                out.append((d,e,f))
    assert (1,1,1) in out and (n,2,2*n) in out and (-1,-n,n) in out and (-n,-2*n,2) in out
    return len(out).bit_length()-3, out

def counts(N):
    """f,g for x²+2y²+8z², x²+2y²+32z², all signed triples."""
    rep=[0]*(N+1)
    for x in range(isqrt(N)+1):
        for y in range(isqrt((N-x*x)//2)+1):
            rep[x*x+2*y*y]+=(1+(x!=0))*(1+(y!=0))
    out=[]
    for c in (8,32):
        v=rep.copy()
        for z in range(1,isqrt(N//c)+1):
            u=c*z*z
            for n in range(u,N+1):v[n]+=2*rep[n-u]
        out.append(v)
    return out

def brute(n,c):
    return sum(1+(v!=0) for z in range(-isqrt(n//c),isqrt(n//c)+1)
               for y in range(-isqrt((n-c*z*z)//2),isqrt((n-c*z*z)//2)+1)
               for v in (n-c*z*z-2*y*y,) if isqrt(v)**2==v)

def admissible(n):
    ps=primes_of(n)
    return all(p%8 in (1,7) and n%(p*p) for p in ps)

def run(N):
    f,g=counts(N);hist=Counter();examples={}
    for n in range(1,min(N,200)+1):
        assert f[n]==brute(n,8) and g[n]==brute(n,32)
    for n in (7,17,23,31,119,161,217,391):
        for d in divisors(n):
            for e in divisors(2*n):
                f0=sf_product(d,e)
                for p in primes_of(n):
                    assert bad_prime(n,d,e,f0,p)==(not mod_ok(n,d,e,f0,p*p))
    for n in range(1,N+1,2):
        if not admissible(n):continue
        hist['n']+=1
        composite=len(divisors(n))>=4
        if composite:hist['composite']+=1
        r, a,b=rank_bound(n)
        r2, triples=full_bound(n)
        r=min(r,r2)
        hist['rank_bound_'+str(r)]+=1
        if f[n]!=2*g[n]:hist['Tunnell_excluded']+=1
        if r==0:hist['rank_zero']+=1
        # Count unordered factorizations with both B,D > 1.
        for B in divisors(n):
            D=n//B
            if not 1<B<D:continue
            hist['nontrivial_splits']+=1
            if f[n]!=2*g[n] or r<2:
                hist['splits_excluded_rank_or_tunnell']+=1
                continue
            S=set(triples)
            if not any((D,sf_product(n,c),sf_product(B,c)) in S and
                       (B,sf_product(n,c),sf_product(D,c)) in S
                       for c in divisors(2*n)):
                hist['splits_excluded_full_classes']+=1
            else:hist['splits_remaining']+=1
        if f[n]!=2*g[n] or r==0:
            hist['unconditionally_excluded']+=1
            if composite:hist['composite_excluded']+=1
        elif r==1 and composite:
            hist['additional_composite_rank_le_one']+=1
            if len(examples)<12:examples[n]=(f[n],g[n],len(triples))
    print('N',N,dict(hist),'examples of composite rank <=1 passing Tunnell:',examples)
    for n in (1,17,119,217,287,713):
        if n<=N:print(n,'f,g',f[n],g[n],'rank bound and classes',rank_bound(n),'full bound',full_bound(n))
    return hist

if __name__=='__main__':
    ap=ArgumentParser(description=__doc__);ap.add_argument('--max-n',type=int,default=20000);args=ap.parse_args();run(args.max_n)
