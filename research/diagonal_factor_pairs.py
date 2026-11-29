"""Enumerate diagonal numerator pairs, with no bound on Q.
Run: python diagonal_factor_pairs.py --max-st 5000
Depends only on Python standard library. Finite s,t range, all Q covered.
"""
from argparse import ArgumentParser
from collections import Counter
from functools import lru_cache
from math import gcd, isqrt

@lru_cache(None)
def factor(n):
    a={}
    for p in range(2,isqrt(n)+1):
        if p*p>n:break
        while n%p==0:n//=p;a[p]=a.get(p,0)+1
    if n>1:a[n]=1
    return a

def divisors(f):
    a=[1]
    for p,e in f.items():
        old=a[:];k=1
        for i in range(e):
            k*=p;a.extend(k*d for d in old)
    return a

def support(n):
    return all(p%8 in (1,7) for p in factor(n))

def sf(n):
    a=1
    for p,e in factor(n).items():
        if e%2:a*=p
    return a

def square(n):
    return n>=0 and isqrt(n)**2==n

def run(N):
    numbers=[n for n in range(1,N+1,2) if support(n)]
    counts=Counter();examples=[];maximum=0
    for s in numbers:
        fs=factor(s)
        for t in numbers:
            if t>=s:break
            counts['pairs']+=1
            ft=factor(t)
            f=dict(fs)
            for p,e in ft.items():f[p]=f.get(p,0)+e
            for d in divisors({p:1 for p in fs}):
                fd={p:e-int(d%p==0) for p,e in f.items()}
                st=s*t//d
                for n0 in divisors(fd):
                    if n0*n0>=st:continue
                    n=st//n0
                    q2=d*(n*n-n0*n0)-s*s+t*t
                    if q2<=(s+t)**2 or q2%576 or not square(q2):continue
                    Q=isqrt(q2)
                    if gcd(gcd(Q,s),t)!=1:continue
                    if d!=sf(gcd(s,Q*Q-t*t)):continue
                    counts['one_pair']+=1
                    if not all(support(x) for x in (Q-s,Q+s,Q-t,Q+t)):continue
                    counts['prime_support']+=1
                    maximum=max(maximum,Q)
                    a,b=(Q-s)**2+t*t,(Q+s)**2+t*t
                    if not square(a*b):continue
                    counts['both_pairs']+=1
                    if len(examples)<10:examples.append((Q,s,t,d))
                    if all(x%2==0 and square(x//2) for x in (a,b,(Q-t)**2+s*s,(Q+t)**2+s*s)):
                        counts['solutions']+=1
    print('max_st',N,'supported integers',len(numbers),'counts',dict(counts),'max Q after support',maximum,'examples',examples,flush=True)
    return counts

if __name__=='__main__':
    ap=ArgumentParser(description=__doc__);ap.add_argument('--max-st',type=int,default=5000);a=ap.parse_args();run(a.max_st)
