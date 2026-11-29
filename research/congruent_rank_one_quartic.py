"""Rank-one certificates using quartic witnesses, with exact Mordell-Weil cosets.
Requires congruent_rank_two_saturated.py and prior rank-one code.
"""
from fractions import Fraction as F
from math import isqrt
from congruent_class_sieve import rank_bound,full_bound,primes_of
from congruent_rank_one_saturated import red,subgroup
from congruent_rank_one_pair import ec,primes
from congruent_rank_two_saturated import local_pair,point
from congruent_linked_local import character

WITNESSES=((359,1,359,10721,1,81274741),
(431,1,431,22271,943,443230489),
(1151,1,1151,15841,47,177448561),
(3431,47,73,13441,6473,6381744637),
(10511,1,10511,21287,239,531888769))

def quartic_point(n,d,e,a,b,w):
    assert d*e==n and d*d*a**4+e*e*b**4==2*w*w
    return point(n,F(w,a*b)**2,(1,2,2))

def certificate(w):
    n=w[0];G=quartic_point(*w)
    assert min(rank_bound(n)[0],full_bound(n)[0])==1
    known={2:None};data={}
    for p in primes(251):
        if n%p==0:continue
        group,H,cl,mul=subgroup(n,G,p);data[p]=(group,H,cl,mul)
        for l in primes_of(len(group)):
            if l not in known and mul(len(group)//l,red(G,p)) is not None:
                known[l]=(p,len(group),red(G,p),mul(len(group)//l,red(G,p)))
    for p,(group,H,cl,mul) in data.items():
        idx=len(group)//len(H)
        if not all(l in known for l in primes_of(idx)):continue
        _,add,_,_,_=ec(p,n%p)
        cosets=[{add(z,mul(2,h)) for h in H} for z in ((n%p,0),red(G,p))]
        if not local_pair(1,n,2*n,p,H,cl,cosets):
            return G,(p,len(group),len(H),red(G,p),{l:known[l] for l in primes_of(idx)})
    # These larger primes have exact reduction to two-torsion.
    large={359:(18301,{5:13,181:761}),10511:(557,{149:569})}
    if n in large:
        p,checks=large[n]
        group,H,cl,mul=subgroup(n,G,p)
        assert len(H)==4 and red(G,p)==(0,0) and character(n,p)==-1
        idx=len(group)//len(H)
        assert set(primes_of(idx))==set(checks)
        sat={}
        for l,q in checks.items():
            assert n%q
            g,add,m,cl0,_=ec(q,n%q)
            assert len(g)%l==0
            z=red(G,q);v=m(len(g)//l,z)
            assert v is not None
            sat[l]=(q,len(g),z,v)
        # P in T_n+2H, P' in G+2H, hence finite x values n,0.
        assert all(mul(2,h) is None for h in H)
        return G,(p,len(group),len(H),red(G,p),sat)
    return G,None

if __name__=='__main__':
    for w in WITNESSES:
        G,cert=certificate(w);assert cert is not None
        print(w,G,cert,flush=True)
