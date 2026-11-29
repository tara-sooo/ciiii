"""Rank-one finite reduction certificate from an explicit odd-index point.
No height bound on excluded four-distance solutions. Uses prior 2-descent and
local-geometry code. Run: python congruent_rank_one_saturated.py.
"""
from math import gcd,isqrt
from itertools import product
from fractions import Fraction
from congruent_class_sieve import rank_bound, full_bound, primes_of
from congruent_rank_one_pair import ec, primes, local_geometry
from congruent_linked_local import character

# (n,m,k): primitive Pythagorean triangle (m^2-k^2,2mk,m^2+k^2).
WITNESSES=((239,12,5),(1799,30,29),(10031,32,27),(2999,65,42),
           (479,193,120),(2111,228,205),(4991,304,135),(13991,819,514),
           (17639,2226,1465),(18959,3077,1380),(2471,3305,1794),(15551,4680,2137))

def point(n,m,k):
    a,b,w=m*m-k*k,2*m*k,m*m+k*k
    den=abs(a*a-b*b)//n
    assert den>0 and den*n==abs(a*a-b*b) and isqrt(den)**2==den
    d=isqrt(den)
    X,Y=Fraction(w*w,den),Fraction(2*a*b*w,d**3)
    assert Y*Y==X*(X*X-n*n)
    assert X-n==2*Fraction(min(a,b),d)**2 and X+n==2*Fraction(max(a,b),d)**2
    return X,Y

def red(G,p):
    if G[0].denominator%p==0:return None
    assert G[1].denominator%p
    return tuple(v.numerator*pow(v.denominator,-1,p)%p for v in G)

def subgroup(n,G,p):
    group,add,mul,cl,proj=ec(p,n%p)
    T=[None,(0,0),(n%p,0),(-n%p,0)]
    z=red(G,p);C={None};v=z
    while v is not None:
        assert v not in C
        C.add(v);v=add(v,z)
    H={add(P,Q) for P in C for Q in T}
    assert len(group)%len(H)==0
    return group,H,cl,mul

def local_pair(n,p,H,cl):
    # c=2n; P has Kummer class of (n,0), P' has (1,2,2).
    def chars(*vs):return tuple(character(v,p) for v in vs)
    P=[a for a in H if cl(a)==chars(n,2,2*n)]
    R=[a for a in H if cl(a)==chars(1,2,2)]
    if not P or not R:return False
    def possible(points,num,den):
        if not den and not num:return points # unresolved reduction, relaxed
        if not den:return [Q for Q in points if Q is None]
        x=n*num*pow(den,-1,p)%p
        return [Q for Q in points if Q is not None and Q[0]==x]
    B,D,c=chars(1,n,2*n)
    want=(B,B,D,D,c,B*D*c,D*c,B*c)
    for actual,b,d,u,v,w,z in local_geometry(p):
        if not all(a==0 or a==r for a,r in zip(actual,want)):continue
        for Q,S in product(possible(P,u,v),possible(R,w,z)):
            if Q is not None and S is not None and character(Q[0]+S[0],p)==-1:continue
            if (Q is None)!=(S is None):
                # Pole has even valuation; its leading unit has the global
                # x-class. A finite coordinate cannot cancel that pole.
                if Q is None and character(n,p)==-1:continue
            if Q is not None and S is not None and b*S[0]%p!=d*Q[0]%p:continue
            return True
    return False

def certificate(n,m,k):
    assert min(rank_bound(n)[0],full_bound(n)[0])==1
    G=point(n,m,k)
    # No 4-torsion on E_n and odd-index follows from (1,2,2).
    # Every odd prime ell for which [#E(F_q)/ell] G != O at a good q
    # is absent from the index modulo torsion (odd torsion is absent).
    known={2:None};data={}
    for p in primes(251):
        if n%p==0:continue
        group,H,cl,mul=subgroup(n,G,p);data[p]=(group,H,cl)
        for ell in primes_of(len(group)):
            if ell not in known and mul(len(group)//ell,red(G,p)) is not None:
                known[ell]=(p,len(group),red(G,p),mul(len(group)//ell,red(G,p)))
    for p,(group,H,cl) in data.items():
        index=len(group)//len(H)
        if not all(ell in known for ell in primes_of(index)):continue
        if not local_pair(n,p,H,cl):
            cert=(n,p,len(group),len(H),red(G,p),{ell:known[ell] for ell in primes_of(index)})
            return cert
    return None

if __name__=='__main__':
    out=[]
    for n,m,k in WITNESSES:
        v=certificate(n,m,k);print(n,'point',point(n,m,k),'certificate',v,flush=True)
        if v:out.append(v)
    assert any(v[0]==239 and v[1]==13 for v in out)
    print('excluded',len(out),[v[0] for v in out],flush=True)
