"""Four-distance obstruction from the common depth of doubled elliptic points.
No BSD or point-height bound.  Requires prior research scripts.
Run python congruent_two_adic_depth.py (rechecks previous local sieve too).
Witness coordinates are x=d*a^2/b^2 with claimed Kummer triple (d,e,f).
"""
from collections import Counter
from fractions import Fraction as F
from math import isqrt
from congruent_class_sieve import sf_product, full_bound, rank_bound
from congruent_linked_local import run

# Each pair is independent modulo 2 and torsion, verified below.
BASES = {
    721: ((1,2,2,73,1),(7,7,1,92,9)),
    889: ((1,2,2,661,17),(127,127,1,8,3)),
    1081: ((1,2,2,37,1),(23,47,1081,564,11)),
    1241: ((1,2,2,53,1),(1,1241,1241,6205,176)),
    1561: ((1,2,2,4549,79),(7,7,1,116,3)),
    1649: ((1,2,2,593,7),(1,1649,1649,1649,40)),
    4249: ((1,2,2,493,7),(7,7,1,9116,339)),
    9641: ((31,622,19282,2177,69),(311,622,2,1911,103)),
    15841: ((73,217,15841,217,12),(217,217,1,10477,204)),
}

OLD_RANK1 = {239,479,1799,2111,2471,2999,4991,10031,13991,15551,
             17639,18959,359,431,1151,3431,10511}
OLD_RANK2 = {(1,1241),(7,223)}


def v2(x):
    x = F(x)
    assert x
    def e(a):
        a = abs(a)
        return (a & -a).bit_length()-1
    return e(x.numerator)-e(x.denominator)


def product(c,d):
    return tuple(sf_product(a,b) for a,b in zip(c,d))


def torsion(n):
    return [(1,1,1),(-1,-n,n),(n,2,2*n),(-n,-2*n,2)]


def coset(n,c):
    return min(product(c,t) for t in torsion(n))


def square(q):
    return q >= 0 and isqrt(q.numerator)**2 == q.numerator and isqrt(q.denominator)**2 == q.denominator


def depth(n,x):
    # Duplication formula: x([2]G)=(x(G)^2+n^2)^2/(4*x(G)*(x(G)^2-n^2)).
    x2 = (x*x+n*n)**2/(4*x*(x*x-n*n))
    k = v2(x2)
    assert k <= -4 and k % 2 == 0
    return -k//2


def check_point(n,w):
    d,e,f,a,b = w
    x = F(d*a*a,b*b)
    assert x>n and square(x*(x*x-n*n))
    assert all(square(v/k) for v,k in zip((x,x-n,x+n),(d,e,f)))
    return (d,e,f), depth(n,x)


def certificate(n,ww):
    # Full 2-descent or 2-isogeny upper bound, no BSD.
    assert min(rank_bound(n)[0],full_bound(n)[0]) == 2
    (C,a),(D,b) = [check_point(n,w) for w in ww]
    I = coset(n,(1,1,1))
    C0,D0 = coset(n,C),coset(n,D)
    assert C0!=I and D0!=I and C0!=D0
    # Independent classes in E(Q)/(2E(Q)+torsion) establish rank >= 2
    # and odd index.  Equal minimal-depth summands cancel modulo 2.
    mu = min(a,b)
    u,v = int(a==mu),int(b==mu)
    lam = {I:0,C0:u,D0:v,coset(n,product(C,D)):u^v}
    assert len(lam)==4
    key = coset(n,(1,2,2))
    assert key in lam
    return a,b,mu,lam[key],lam


def main():
    certs = {n:certificate(n,w) for n,w in BASES.items()}
    for n,(a,b,mu,obstruct,lam) in certs.items():
        print(n,'depths',a,b,'mu',mu,'lambda(1,2,2)',obstruct,flush=True)
    bad = {n for n,x in certs.items() if x[3]}
    assert bad=={889,1081,1241,1561,4249,9641}
    hist,remaining=run(20000)
    # The earlier local sieve yields 208 splits.  Rank <=1 is now
    # excluded theoretically for every n; no rational point needed.
    r1 = {(B,D) for B,D,r,cs in remaining if r<=1}
    r2 = {(B,D) for B,D,r,cs in remaining if B*D in bad}
    old1 = {(1,n) for n in OLD_RANK1}
    assert old1<=r1 and OLD_RANK2<=r2 and not r1&r2
    new1,new2=r1-old1,r2-OLD_RANK2
    assert len(r1)==88 and len(new1)==71 and len(r2)==8 and len(new2)==6
    left=[(B,D,r,cs) for B,D,r,cs in remaining if (B,D) not in r1|r2]
    assert len(remaining)==208 and len(left)==112
    print('new rank-one exclusions',len(new1))
    print('new rank-two exclusions',sorted(new2))
    print('remaining rank upper bounds',dict(Counter(r for B,D,r,cs in left)))
    print('total exclusions',2398-len(left),'of 2398')
    # Example: if the required classes themselves are independent,
    # equal depth forces both to have exactly the minimum mu.
    n=721
    a,b,mu,o,lam=certs[n]
    C,D=(103,7,721),(7,7,1)
    assert lam[coset(n,C)]==lam[coset(n,D)]==1 and mu==3
    print('n=721: v2(Q)=3 necessary')

if __name__=='__main__':
    main()
