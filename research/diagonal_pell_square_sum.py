"""Complete fixed-small-diagonal search with a congruence wheel.
Requires diagonal_pell_sieve.py (stdlib only). No bound on s or Q.
Additional necessary square condition: (b+d)/gcd(b,d) is a square or twice a square.
"""
from argparse import ArgumentParser
from collections import Counter
from functools import lru_cache
from math import gcd,isqrt
from time import monotonic
from diagonal_pell_sieve import b_values

PRIMES=(3,5,7,11,13,17,19,23,29,31)
ROOT={p:{i*i%p:i for i in range(p)} for p in PRIMES}

@lru_cache(maxsize=None)
def residues(p,t,b):
    """Necessary residue classes for l, with d=t^2-2*l^2.
    Singular denominator: numerator must also vanish, no division attempted.
    """
    T=t*t%p;root=ROOT[p];ok=[]
    for l in range(p):
        d=(T-2*l*l)%p
        D=(d*(2*b+T)-b*T)%p
        N=b*d*(2*T+b-d)%p
        M=(T-d)*(b+d)*(b+T)%p
        if not D:
            if not N and not M:ok.append(l)
            continue
        inv=pow(D,-1,p);S=N*inv%p;Q2=M*inv%p
        if S not in root or Q2 not in root:continue
        if p==3 and Q2:continue
        if p%8 in (3,5) and (not S or Q2==S or Q2==T):continue
        if T==0 and S==0 and Q2==0:continue
        s,q=root[S],root[Q2]
        inv2=pow(2,-1,p)
        if all(z*inv2%p in root for z in ((q-s)**2+T,(q+s)**2+T,(q-t)**2+S,(q+t)**2+S)):
            ok.append(l)
    return tuple(ok)


def wheel(t,b,lo,hi):
    """Generate all l in range passing the necessary finite-field tests."""
    sets=[(p,residues(p,t%p,b%p)) for p in PRIMES]
    if any(not a for p,a in sets):return
    # Select most restrictive prime(s), combine with CRT until modulus
    # exceeds interval length or the wheel contains too many residues.
    sets.sort(key=lambda z:len(z[1])/z[0])
    mod=1;vals=[0]
    while sets and mod<=hi-lo and len(vals)*len(sets[0][1])<=512:
        p,a=sets.pop(0);inv=pow(mod,-1,p)
        vals=[r+mod*((v-r)*inv%p) for r in vals for v in a];mod*=p
    rest=[(p,set(a)) for p,a in sets if len(a)<p]
    for r in vals:
        for l in range(lo+(r-lo)%mod,hi+1,mod):
            if all(l%p in a for p,a in rest):yield l


def run(N,start=1):
    spf=list(range(N+1));clock=monotonic();cnt=Counter();hits=[]
    for p in range(2,isqrt(N)+1):
        if spf[p]==p:
            for j in range(p*p,N+1,p):
                if spf[j]==j:spf[j]=p
    for t in range(start|1,N+1,2):
        n=t;f={}
        while n>1:
            p=spf[n];f[p]=f.get(p,0)+1;n//=p
        if any(p%8 not in (1,7) for p in f):continue
        cnt['t']+=1;T=t*t
        for b in b_values(t,f):
            cnt['b']+=1
            lower=max(t,b*T//(2*b+T)+1);upper=min(b-1,(T-1)//2)
            if lower>upper:continue
            lo=isqrt((T-upper+1)//2)
            if 2*lo*lo<T-upper:lo+=1
            hi=isqrt((T-lower)//2)
            if hi<lo:continue
            cnt['raw_bd']+=hi-lo+1
            ls=list(wheel(t,b,lo,hi))
            if t<=300:
                assert set(ls)=={l for l in range(lo,hi+1) if all(l%p in residues(p,t%p,b%p) for p in PRIMES)}
            for l in ls:
                cnt['wheel_bd']+=1;d=T-2*l*l
                m=(b+d)//gcd(b,d)
                if isqrt(m)**2!=m and (m%2 or isqrt(m//2)**2!=m//2):continue
                cnt['sum_squareclass']+=1
                D=d*(2*b+T)-b*T;N0=b*d*(2*T+b-d)
                if N0%D:continue
                cnt['integral_s2']+=1;S=N0//D;s=isqrt(S)
                if S<=T or s*s!=S:continue
                cnt['square_s']+=1
                if S*T%b or S*T%d:continue
                M=(T-d)*(b+d)*(b+T)
                if M%D:continue
                Q2=M//D;Q=isqrt(Q2)
                if Q2<=(s+t)**2 or Q*Q!=Q2:continue
                cnt['square_Q']+=1
                if Q%24 or gcd(gcd(Q,s),t)!=1:continue
                cnt['primitive']+=1
                if all(x%2==0 and isqrt(x//2)**2==x//2 for x in ((Q-s)**2+T,(Q+s)**2+T,(Q-t)**2+S,(Q+t)**2+S)):
                    hits.append((Q,s,t))
    print(start,N,dict(cnt),'hits',hits,'seconds',round(monotonic()-clock,3),flush=True)
    return cnt,hits

if __name__=='__main__':
    p=ArgumentParser(description=__doc__);p.add_argument('--max-t',type=int,default=10000);p.add_argument('--start',type=int,default=1);a=p.parse_args();run(a.max_t,a.start)
