"""Complex multiplication and the common squareclass of the four distances.
Dependencies: congruent_double_factorization.py and its prior research scripts.
Exact arithmetic; bounded tests of identities, not a full nonexistence search.
"""
from fractions import Fraction as F
from math import gcd, isqrt
from itertools import product
from collections import Counter
from congruent_double_factorization import BASES, points, check, mul, square
from congruent_class_sieve import sf_product


def norm(a):
    return a[0]*a[0]+a[1]*a[1]


def conj(a):
    return a[0],-a[1]


def mult(a,b):
    return a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]


def div(a,b):
    d=norm(b); c=mult(a,conj(b))
    return F(c[0],d),F(c[1],d)


def exact_div(a,b):
    c=div(a,b)
    assert all(v.denominator==1 for v in c)
    return tuple(int(v) for v in c)


def ggcd(a,b):
    while b!=(0,0):
        q=tuple(round(x) for x in div(a,b))
        c=mult(q,b); r=(a[0]-c[0],a[1]-c[1])
        assert norm(r)<norm(b)
        a,b=b,r
    return a


def audit(n,P,R,Q,s,t,g):
    x,y=P; X,Y=R; y,Y=abs(y),abs(Y)
    # S=P+[i]R with [i](X,Y)=(-X,iY).
    m=(y/(x+X),-Y/(x+X)); z=mult(m,m)
    Sx=(z[0]-x+X,z[1]); Sy=mult(m,(x-Sx[0],-Sx[1])); Sy=(Sy[0]-y,Sy[1])
    a=(t,-s)
    assert Sx==tuple(F(n*u,Q*Q) for u in mult(a,a))
    cube=mult(mult(Sx,Sx),Sx)
    assert mult(Sy,Sy)==(cube[0]-n*n*Sx[0],cube[1]-n*n*Sx[1])
    assert norm(Sx)==F(n*n*(s*s+t*t)**2,Q**4)
    assert gcd(n,Q)==1
    delta=ggcd((Q,0),a)
    aa,bb=exact_div(a,delta),exact_div((Q,0),delta)
    assert norm(ggcd(aa,bb))==1
    assert norm(delta)==2*g and norm(bb)==F(Q*Q,2*g)
    common=ggcd(bb,conj(bb)); tail=exact_div(bb,common)
    assert norm(common)==F(Q*Q,2*g*g)
    assert norm(tail)==g and norm(ggcd(tail,conj(tail)))==1
    assert square(F(g))==square(F(norm(bb),2))
    return delta,bb,common,tail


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
            Q,s,t,g,local,glob=v
            audit(n,P,R,Q,s,t,g);hist['gaussian_checked']+=1
            hist['global_square']+=glob
    n=721; P=(F(80752,9),F(22873004,27));R=(F(59248,81),F(2429812,729))
    for k in (1,3):
        W=mul(n,k,R);Q,s,t,g,local,glob=check(n,P,W,103)
        delta,bb,common,tail=audit(n,P,W,Q,s,t,g)
        print('721 multiplier',k,'g',g,'delta',delta,'denominator',bb,'common',common,'tail',tail,'norm tail',norm(tail))
    print(dict(hist))

if __name__=='__main__':main()
