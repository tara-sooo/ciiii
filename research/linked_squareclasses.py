"""Exact squareclass exclusions and linked diagonal conditions.
Run in research/: python linked_squareclasses.py
Dependencies: prior diagonal_local_sieve.py, rank_one_diagonal_sieve.py.
No bound on rational point heights is used for line exclusions.
"""
from collections import Counter
from functools import lru_cache
from math import gcd, isqrt
from diagonal_local_sieve import primes, run
from rank_one_diagonal_sieve import divisors, rank_bound, MODS

@lru_cache(maxsize=8192)
def squares(m, d):
    return {d*i*i % m for i in range(m)}

def moduli(Q, s):
    D = Q*Q-s*s
    return tuple(dict.fromkeys((256,81,125,49)+tuple(p for p in primes(5000)
                         if Q*s*D % p == 0)+MODS))

def passes(Q,s,d,e,f,m):
    E,F = squares(m,e%m),squares(m,f%m)
    a,b,d = Q*Q%m,s*s%m,d%m
    # Clear the common squared denominator; normalize one unit variable.
    return any(((d*u-a)%m in E and (d*u-b)%m in F) or
               ((d-a*u)%m in E and (d-b*u)%m in F) for u in squares(m,1))

def classes(Q,s,cap=3000):
    D=Q*Q-s*s
    # With x class 2, the other classes are 2d,d, |d| squarefree dividing D.
    C=[v for d in divisors(D) for v in (d,-d)]
    for m in moduli(Q,s):
        C=[d for d in C if passes(Q,s,2,2*d,d,m)]
        if not C:return [],('descent',m)
    for p in primes(cap):
        if p%8 not in (3,5) or Q*s*D%p==0:continue
        S=squares(p,1);two=squares(p,2);Q2=Q*Q%p;s2=s*s%p
        signs={2*d%p in S for d in C}
        roots={r*r%p:r for r in range(p)};allowed=set()
        for x in range(1,p):
            if x in S:continue
            sig=(x-Q2)%p in S
            if sig not in signs or sig in allowed:continue
            y=roots.get(x*(x-Q2)*(x-s2)%p)
            if y is None:continue
            t=y*pow(x,-1,p)%p
            if ((Q-t)**2+s2)%p in two and ((Q+t)**2+s2)%p in two:
                allowed.add(sig)
            if allowed==signs:break
        C=[d for d in C if (2*d%p in S) in allowed]
        if not C:return [],('combined',p)
    return C,None

def full_classes(Q,s,fs):
    D=Q*Q-s*s;B=divisors(Q*D);C=set(divisors(s*D));out=[]
    for d in fs:
        for e in B:
            f=d*e//gcd(d,e)**2
            if f not in C:continue
            for sign in (1,-1):
                a,b=sign*e,sign*f
                if all(passes(Q,s,d,a,b,m) for m in moduli(Q,s)):
                    out.append((d,a,b))
    return out

def rankone_certificate(Q,s,k,p):
    D=Q*Q-s*s;A=-(Q*Q+s*s);B=(Q*s)**2
    bound,_,fs,*_=rank_bound(Q,s)
    assert bound<=2 and len(full_classes(Q,s,fs))==8
    assert isqrt(D)**2!=D and Q*s*D%p and p%8 in (3,5)
    x=2*k*k;z=x*(x*x+A*x+B);y=isqrt(z)
    assert y*y==z and y!=0
    # Class 2 is nontrivial on the free part, all rational torsion has
    # trivial x-class. Therefore rank=1 and this point has odd index.
    def add(P,R):
        if P is None:return R
        if R is None:return P
        x,y=P;z,w=R
        if x==z:
            if (y+w)%p==0:return None
            slope=(3*x*x+2*A*x+B)*pow(2*y,-1,p)%p
        else:slope=(w-y)*pow(z-x,-1,p)%p
        u=(slope*slope-A-x-z)%p
        return u,(slope*(x-u)-y)%p
    def mul(k,P):
        R=None
        while k:
            if k&1:R=add(R,P)
            P=add(P,P);k//=2
        return R
    roots={r*r%p:r for r in range(p)};two=squares(p,2)
    group=[None]
    for u in range(p):
        v=roots.get(u*(u*u+A*u+B)%p)
        if v is not None:
            group.append((u,v))
            if v:group.append((u,-v%p))
    N=len(group);odd=N
    while odd%2==0:odd//=2
    g=mul(odd,(x%p,y%p));step=mul(2,g);seq={g};cur=add(g,step)
    while cur not in seq:seq.add(cur);cur=add(cur,step)
    T=[None,(0,0),(Q*Q%p,0),(s*s%p,0)]
    glob={add(R,T0) for R in seq for T0 in T};loc=set()
    for P in group:
        if P is None or P[0] in roots:continue
        u,v=P;t=v*pow(u,-1,p)%p
        if ((Q-t)**2+s*s)%p in two and ((Q+t)**2+s*s)%p in two:
            loc.add(mul(odd,P))
    assert loc and not loc&glob
    print('rank-one excluded',Q,s,p,N,'global',sorted(glob,key=str),'local',sorted(loc,key=str))

def pair_scan(N,allowed_classes):
    ok=bytearray(b'\x01')*(2*N+1);ok[0]=0
    for p in primes(2*N):
        if p%8 not in (1,7):
            for i in range(p,2*N+1,p):ok[i]=0
    total=0;linked=[]
    for Q in range(24,N+1,24):
        ss=[]
        for s in range(1,Q,2):
            if not(ok[s] and ok[Q-s] and ok[Q+s]):continue
            g=gcd(Q,s)
            if (Q//g,s//g) in allowed_classes:ss.append(s)
        for s in ss:
            for t in ss:
                if t>=s or s+t>=Q:break
                gs,gt=gcd(Q,s),gcd(Q,t)
                if gcd(gs,t)!=1:continue
                X,Y=(Q-s+t)//2,(Q-s-t)//2
                if X*Y%4 or X*Y%3:continue
                total+=1
                # Every prime dividing d also divides numerator(t/gs).
                # As gcd(gs,t)=1, this implies |d| divides t.
                ds=[d for d in allowed_classes[Q//gs,s//gs] if t%abs(d)==0]
                dt=[d for d in allowed_classes[Q//gt,t//gt] if s%abs(d)==0]
                if ds and dt:linked.append((Q,s,t,ds,dt))
    return total,linked

def main():
    survivors=run(5000);C={};hist=Counter();ranks=Counter()
    for Q,s in sorted(survivors):
        v,reason=classes(Q,s)
        if v:C[Q,s]=v
        else:hist[reason]+=1
        r,_,fs,*_=rank_bound(Q,s)
        if r<=2:
            rr=len(full_classes(Q,s,fs)).bit_length()-3
            ranks[r,min(r,rr)]+=1
    assert len(C)==83 and sum(hist.values())==234
    assert ranks=={(1,1):3,(2,1):14,(2,2):9}
    print('squareclass exclusion histogram',dict(hist),'rank bounds',dict(ranks))
    for Q,s,k,p in ((600,553,1825,53),(1560,617,420,29),(3480,1553,2465,37)):
        rankone_certificate(Q,s,k,p)
    total,linked=pair_scan(5000,C)
    assert total==53 and linked==[(3600,1049,983,[1,-1],[1,-1])]
    # Previously certified rank-two obstruction, and the new rank-one one.
    for key in ((3120,3001),(3480,1553)):del C[key]
    total,linked=pair_scan(5000,C)
    assert total==52 and len(linked)==1 and len(C)==81
    Q,s,t,*_=linked[0]
    assert ((Q+s)**2+t*t)%7==3 and 3 not in squares(7,2)
    print('after prior and new Mordell-Weil exclusions:',len(C),'paired',total,
          'linked',linked,'last point fails mod 7')

if __name__=='__main__':main()
