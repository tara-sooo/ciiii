"""Exact checks of doubled-coordinate factorizations for linked elliptic pairs.
Requires congruent_two_adic_depth.py and its dependencies.
Samples are linked pairs, NOT known four-distance solutions.
"""
from fractions import Fraction as F
from math import gcd, lcm, isqrt
from collections import Counter
from itertools import product
from congruent_two_adic_depth import BASES, product as classes, depth, v2, square, torsion
from congruent_class_sieve import sf_product


def root(x):
    x=F(x)
    assert square(x)
    return F(isqrt(x.numerator),isqrt(x.denominator))


def add(n,P,R):
    if P is None:return R
    if R is None:return P
    x,y=P;u,v=R
    if x==u and y==-v:return None
    m=(v-y)/(u-x) if x!=u else (3*x*x-n*n)/(2*y)
    z=m*m-x-u
    return z,m*(x-z)-y


def mul(n,k,P):
    if k<0:return mul(n,-k,(P[0],-P[1]))
    R=None
    while k:
        if k&1:R=add(n,R,P)
        P=add(n,P,P);k//=2
    return R


def check(n,P,R,c):
    r,j=P[0]/n,R[0]/n
    assert r>j>1
    S=root(j*(r*r-1)/(r*(j*j-1)))
    Q=root((r+j)**2/(r*(j*j-1)))
    t=lcm(S.denominator,Q.denominator);s=int(S*t);Q=int(Q*t)
    assert gcd(gcd(s,t),Q)==1
    if Q%2 or s%2==0 or t%2==0:return None
    N=s*s+t*t;g=gcd(Q,N)//2
    ds=[((Q-s)**2+t*t)//2,((Q+s)**2+t*t)//2,
        ((Q-t)**2+s*s)//2,((Q+t)**2+s*s)//2]
    assert g==gcd(*ds) and all(square(F(v,g)) for v in ds)
    target=(P[0]+R[0])/(2*n*c)
    assert square(target/g)
    assert square(target)==square(F(g))
    U,V=(root(add(n,W,W)[0]) for W in (P,R))
    assert U.denominator%(Q//g)==V.denominator%(Q//g)==0
    assert U.denominator*V.denominator==F(Q*Q*s*t,n*g*g)
    assert U.numerator*V.numerator==F(Q**4+N*N,4*g*g)
    assert (r*j-1)/(r+j)==F(N,Q*Q)
    assert depth(n,P[0])==depth(n,R[0])==v2(F(Q))
    unit=target/F(2)**v2(target)
    local=(v2(target)%2==0 and unit.numerator*pow(unit.denominator,-1,8)%8==1)
    if v2(F(Q))>=3:
        q=v2(F(Q))
        plus=add(n,P,R);minus=add(n,P,(R[0],-R[1]))
        assert plus and minus and plus[1] and minus[1]
        dd=sorted((depth(n,plus[0]),depth(n,minus[0])))
        assert dd[0]==q+1 and (dd[1]>=q+3)==local
    return Q,s,t,g,local,square(target)


def points(n,ww):
    G=[]
    for d,e,f,a,b in ww:
        x=F(d*a*a,b*b);G.append(((x,root(x*(x*x-n*n))),(d,e,f)))
    out={}
    for i,j in product(range(-2,3),repeat=2):
        if not(i or j):continue
        P=add(n,mul(n,i,G[0][0]),mul(n,j,G[1][0]))
        C=classes(G[0][1] if i%2 else (1,1,1),G[1][1] if j%2 else (1,1,1))
        for T,K in zip((None,(F(0),F(0)),(F(n),F(0)),(F(-n),F(0))),torsion(n)):
            W=add(n,P,T);A=classes(C,K)
            if W and W[0]>n:
                assert all(square(v/k) for v,k in zip((W[0],W[0]-n,W[0]+n),A))
                out[W[0]]=(W,A)
    return list(out.values())


def main():
    hist=Counter()
    for n,ww in BASES.items():
        pts=points(n,ww)
        for (P,C),(R,D) in product(pts,repeat=2):
            if P[0]<=R[0] or C[0]*D[0]!=n or C[1]!=D[1]:continue
            c=sf_product(n,C[1]);B,D0=D[0],C[0]
            if 2*n%c or C[2]!=sf_product(B,c) or D[2]!=sf_product(D0,c):continue
            hist['linked']+=1
            v=check(n,P,R,c)
            if v is None:continue
            hist['odd_diagonals']+=1
            hist['local_square_2']+=v[-2]
            hist['global_square']+=v[-1]
    n=721;P=(F(80752,9),F(22873004,27));R=(F(59248,81),F(2429812,729))
    for m in (1,3):
        W=mul(n,m,R);v=check(n,P,W,103)
        assert v[-2:]==(m==3,False)
        print('721, multiplier',m,'Q,s,t,g,local2,global',v)
    print(dict(hist))

if __name__=='__main__':main()
