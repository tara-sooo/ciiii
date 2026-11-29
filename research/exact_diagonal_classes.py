"""Exact diagonal squareclass linkage and finite-field sieve.
Run: python exact_diagonal_classes.py --max-q 20000
All exclusions are necessary conditions; candidate counts are bounded by max-q.
Standard library only, independent of previous scripts.
"""
from argparse import ArgumentParser
from collections import Counter
from functools import lru_cache
from math import gcd, isqrt

def primes(n):
    a=bytearray(b'\x01')*(n+1);a[:2]=b'\0\0'
    for p in range(2,isqrt(n)+1):
        if a[p]:a[p*p:n+1:p]=b'\0'*((n-p*p)//p+1)
    return [p for p in range(2,n+1) if a[p]]

def v(n,p):
    k=0
    while n%p==0:n//=p;k+=1
    return k

@lru_cache(None)
def sf(n):
    d=1
    for p in range(2,isqrt(n)+1):
        if p*p>n:break
        if n%p==0:
            k=0
            while n%p==0:n//=p;k^=1
            if k:d*=p
    return d*n

def tables(cap):
    # q=Q/s, h=t/s; exclude q=+-1 separately using prime support.
    # At good nonsplit primes x=U/s^2 is a nonsquare unit.
    # For p=5 mod 8, sign of d is immaterial. bit 1: d square; bit 2: nonsquare.
    bad={};mask={};squares={}
    for p in primes(cap):
        if p%8 not in (3,5):continue
        S={i*i%p for i in range(p)};T={2*i%p for i in S};squares[p]=S
        rs={i*i%p:i for i in range(p)}
        no=[];M=[]
        for q in range(p):
            if q in (1,p-1):no.append(q);M.append(3);continue
            q2=q*q%p
            if not any(all(z%p in T for z in ((q-1)**2+h*h,(q+1)**2+h*h,(q-h)**2+1,(q+h)**2+1)) for h in range(p)):
                no.append(q)
            if p%8!=5 or q==0:M.append(3);continue
            m=0
            for x in range(1,p):
                if x in S:continue
                y=rs.get(x*(x-q2)*(x-1)%p)
                if y is None:continue
                h=y*pow(x,-1,p)%p
                if ((q-h)**2+1)%p in T and ((q+h)**2+1)%p in T:
                    m|=1 if (x-1)%p in S else 2
                if m==3:break
            M.append(m)
        if no:bad[p]=frozenset(no)
        if p%8==5 and any(m!=3 for m in M):mask[p]=tuple(M)
    return bad,mask,squares

@lru_cache(None)
def prime_divisors(n):
    out=[]
    for p in range(2,isqrt(n)+1):
        if p*p>n:break
        if n%p==0:
            out.append(p)
            while n%p==0:n//=p
    if n>1:out.append(n)
    return tuple(out)

def chi(a,p):
    return pow(a%p,(p-1)//2,p)

def reciprocal(Q,s,t,d,e):
    # The mutual condition at primes dividing d or e.
    return all(chi(c,p)==1 for n,c in ((d,e),(e,d))
               for p in prime_divisors(n) if p%8==1)

def leading_conditions(Q,s,t,d,e):
    # For p|Q, p=1 mod 4: choose the zero root of the paired equation
    # (unless the other fixed coordinate also vanishes). Then both
    # diagonal squareclasses are squares modulo p.
    for p in prime_divisors(Q):
        if p%4==1 and (chi(d,p)!=1 or chi(e,p)!=1):return False
    for a,b,D,E in ((s,t,d,e),(t,s,e,d)):
        # b = variable of F_{Q,a}; D = its absolute squareclass.
        diff=Q*Q-a*a
        for p in prime_divisors(b):
            if p%8!=1:continue
            # On F_{Q,b}, two roots have product zero modulo p.
            N=Q*Q+a*a
            if N%p and chi(E,p)!=chi(N,p):return False
            n,c=v(b,p),v(diff,p)
            if n==c:continue
            # On F_{Q,a}, r,r' satisfy r+r'=diff+b^2, rr'=-a^2 b^2.
            # If c<n, a root has valuation c and leading unit diff/p^c.
            # If n<c, both roots have valuation n and leading unit +-a*b/p^n.
            # The sign is a square at these primes.
            target=diff//p**c if c<n else a*(b//p**n)
            reduced=D//p if D%p==0 else D
            if chi(reduced,p)!=chi(target,p):return False
    return True

def run(N,cap):
    bad,mask,sq=tables(cap)
    support=bytearray(b'\x01')*(2*N+1);support[0]=0
    for p in primes(2*N):
        if p%8 not in (1,7):support[p:2*N+1:p]=b'\0'*((2*N)//p)
    @lru_cache(None)
    def line(Q,s):
        for p,B in bad.items():
            if Q*pow(s,-1,p)%p in B:return False
        for p,q0,eps0 in ((5,2,1),(13,6,-1)):
            q=Q*pow(s,-1,p)%p
            if q in (q0,-q0%p):
                eps=eps0 if q==q0 else -eps0
                if v((Q+eps*s)**2+s*s,p)%2:return False
        return True
    @lru_cache(None)
    def class_ok(Q,s,d):
        for p,M in mask.items():
            if Q%p==0:continue
            q=Q*pow(s,-1,p)%p
            assert d%p!=0
            if not (M[q] & (1 if d%p in sq[p] else 2)):return False
        return True
    @lru_cache(None)
    def descent(Q,s,d):
        # Necessary local Kummer conditions for either sign. At all moduli
        # used here the same sign must survive, not a new sign at each prime.
        mods=(256,81,125,49,11,13,17,19,23,29,31,37,41,43,47,53,59,61)
        for sign in (1,-1):
            e=d*sign
            for m in mods:
                S={x*x%m for x in range(m)};A={2*e*x%m for x in S};B={e*x%m for x in S}
                a,b=Q*Q%m,s*s%m
                if not any((2*x-a)%m in A and (2*x-b)%m in B or (2-a*x)%m in A and (2-b*x)%m in B for x in S):break
            else:return True
        return False
    counts=Counter();first=[];new=[]
    for Q in range(24,N+1,24):
        ss=[]
        for s in range(1,Q,2):
            if not(support[s] and support[Q-s] and support[Q+s]):continue
            g=gcd(Q,s)
            if line(Q//g,s//g):ss.append((s,g))
        for i,(s,gs) in enumerate(ss):
            for t,gt in ss[:i]:
                if t+s>=Q:break
                if gcd(gs,t)!=1:continue
                X,Y=(Q-s+t)//2,(Q-s-t)//2
                if X*Y%4 or X*Y%3:continue
                counts['local']+=1
                d,e=sf(gcd(t,Q*Q-s*s)),sf(gcd(s,Q*Q-t*t))
                assert gcd(d,e)==1
                if not class_ok(Q//gs,s//gs,d) or not class_ok(Q//gt,t//gt,e):continue
                counts['class']+=1
                if not reciprocal(Q,s,t,d,e):
                    counts['reciprocal_removed']+=1
                    if len(new)<5:new.append((Q,s,t,d,e))
                    continue
                counts['reciprocal']+=1
                if not leading_conditions(Q,s,t,d,e):continue
                counts['leading']+=1
                if not descent(Q//gs,s//gs,d) or not descent(Q//gt,t//gt,e):continue
                counts['descent']+=1
                if len(first)<10:first.append((Q,s,t,d,e))
                # Final bounded point test (separate from line exclusions).
                if all(isqrt(w//2)**2==w//2 and w%2==0 for w in ((Q-s)**2+t*t,(Q+s)**2+t*t,(Q-t)**2+s*s,(Q+t)**2+s*s)):
                    counts['solutions']+=1
                if all(all(w%p in {2*j*j%p for j in range(p)} for w in ((Q-s)**2+t*t,(Q+s)**2+t*t,(Q-t)**2+s*s,(Q+t)**2+s*s)) for p in (7,17,23,31,41,47,71,73)):
                    counts['point_mod']+=1
    print('N,cap:',N,cap,'counts:',dict(counts),'first:',first,'reciprocity exclusions:',new,flush=True)
    return counts

if __name__=='__main__':
    ap=ArgumentParser(description=__doc__);ap.add_argument('--max-q',type=int,default=20000);ap.add_argument('--prime-cap',type=int,default=197);a=ap.parse_args();run(a.max_q,a.prime_cap)
