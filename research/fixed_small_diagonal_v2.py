"""Exhaust all primitive interior candidates with 0<t<=max_t, t<s, s+t<Q.
No upper bound on s or Q. Python standard library only.
Additional necessary condition: d=t^2-2*l^2 with l=(C-B)/2 an integer.
Proof: positive odd factors ab=cd=s²t², a-b=Q²-s²+t²,
 c-d=Q²+s²-t² imply t<=d<t²/2 and b>d. With j=t²-2d,
 Delta=d*t²-j*b>0, s²*Delta=b*d*(2*t²+b-d), and
 Delta | 2*d²*t²*(t²-d)². These necessary conditions suffice to
 enumerate all candidates, regardless of the size of s,Q.
"""
from argparse import ArgumentParser
from collections import Counter
from functools import lru_cache
from math import gcd, isqrt

def run(max_t):
    limit=max(2,max_t*max_t)
    from array import array
    spf=array("I",range(limit+1))
    for p in range(2,isqrt(limit)+1):
        if spf[p]==p:
            for i in range(p*p,limit+1,p):
                if spf[i]==i:spf[i]=p
    ok=bytearray(b'\x01')*(limit+1);ok[0]=0
    for p in range(2,limit+1):
        if spf[p]==p and p%8 not in (1,7):
            ok[p:limit+1:p]=b'\x00'*(limit//p)
    @lru_cache(32768)
    def factor(n):
        out={}
        while n>1:
            p=spf[n];out[p]=out.get(p,0)+1;n//=p
        return out
    def divisors_bounded(f,cap):
        ds=[1]
        for p,e in f.items():
            old=ds;ds=[];pe=1
            for _ in range(e+1):
                if pe>cap:break
                ds.extend(x*pe for x in old if x*pe<=cap)
                pe*=p
        return ds
    def square(n):return n>=0 and isqrt(n)**2==n
    counts=Counter();examples=[];solutions=[];maximum_s=maximum_Q=0
    for t in range(1,max_t+1,2):
        if not ok[t]:continue
        counts['t_values']+=1
        tt=t*t;ft=factor(t)
        for l in range((t+1)//2,isqrt((tt-t)//2)+1):
            d=tt-2*l*l
            assert t<=d and 2*d<tt
            if not ok[d]:continue
            counts['d_values']+=1
            j=tt-2*d
            f={2:1}
            for n in (d,t,tt-d):
                for p,e in factor(n).items():f[p]=f.get(p,0)+2*e
            for Delta in divisors_bounded(f,2*d*d-1):
                if Delta%2 or (d*tt-Delta)%j:continue
                b=(d*tt-Delta)//j
                if b<=d or b%2==0:continue
                counts['factor_pairs']+=1
                sn=b*d*(2*tt+b-d)
                if sn%Delta:continue
                ss=sn//Delta
                if ss<=tt or not square(ss):continue
                s=isqrt(ss)
                counts['square_s']+=1
                if ss*tt%b or ss*tt%d:continue
                q2=ss*tt//d-d-ss+tt
                if q2<=(s+t)**2 or not square(q2):continue
                Q=isqrt(q2)
                counts['square_Q']+=1
                if Q%24 or gcd(gcd(Q,s),t)!=1:continue
                counts['primitive_Q24']+=1
                if len(examples)<10:examples.append((Q,s,t,b,d))
                maximum_s=max(maximum_s,s);maximum_Q=max(maximum_Q,Q)
                if all(x%2==0 and square(x//2) for x in ((Q-s)**2+tt,(Q+s)**2+tt,(Q-t)**2+ss,(Q+t)**2+ss)):
                    solutions.append((Q,s,t))
    print('max_t',max_t,'counts',dict(counts),'examples',examples,'max_s',maximum_s,'max_Q',maximum_Q,'solutions',solutions,flush=True)
    return counts,solutions

if __name__=='__main__':
    ap=ArgumentParser(description=__doc__);ap.add_argument('--max-t',type=int,default=200);args=ap.parse_args();run(args.max_t)
