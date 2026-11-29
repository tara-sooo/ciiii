"""Rank-two saturation and linked local obstructions for congruent curves.
Requires congruent_rank_one_saturated.py and its dependencies.
"""
from fractions import Fraction as F
from itertools import product
from math import isqrt
from congruent_class_sieve import rank_bound,full_bound,primes_of,sf_product
from congruent_rank_one_saturated import red
from congruent_rank_one_pair import ec,primes,local_geometry
from congruent_linked_local import character

# (B,D,c, numerator,denominator of sqrt(x(P)/D), same for P')
WITNESSES=((7,103,103,28,3,92,9),(1,1241,1,29,20,6205,176),(7,223,223,1904,159,116,3))

def root(q):
    assert q>0
    a,b=isqrt(q.numerator),isqrt(q.denominator)
    assert a*a==q.numerator and b*b==q.denominator
    return F(a,b)

def point(n,x,classes):
    for v,d in zip((x,x-n,x+n),classes):root(v/d)
    return x,root(x*(x*x-n*n))

def data_for(n,G,p):
    group,add,mul,cl,_=ec(p,n%p)
    T=[None,(0,0),(n%p,0),(-n%p,0)]
    Z=[red(P,p) for P in G]
    H=set(T)
    for z in Z:
        prev=list(H);v=z
        while v not in H:
            H.update(add(P,v) for P in prev);v=add(v,z)
    assert len(group)%len(H)==0
    return group,add,mul,cl,H,Z

def kernel(data,l):
    group,add,mul,cl,H,Z=data
    image={mul(l,P) for P in group}
    # Odd l: rational torsion is l-divisible. Coefficient vectors in F_l².
    return {(i,j) for i,j in product(range(l),repeat=2) if add(mul(i,Z[0]),mul(j,Z[1])) in image}

def local_pair(B,D,c,p,H,cl,cosets=None):
    n=B*D
    def chars(*vs):return tuple(character(v,p) for v in vs)
    P=[a for a in H if cl(a)==chars(D,n*c,B*c)]
    R=[a for a in H if cl(a)==chars(B,n*c,D*c)]
    if cosets is not None:
        P=[a for a in P if a in cosets[0]]
        R=[a for a in R if a in cosets[1]]
    if not P or not R:return False
    def possible(points,num,den):
        if not den and not num:return points
        if not den:return [Q for Q in points if Q is None]
        x=n*num*pow(den,-1,p)%p
        return [Q for Q in points if Q is not None and Q[0]==x]
    B0,D0,c0=chars(B,D,c)
    want=(B0,B0,D0,D0,c0,B0*D0*c0,D0*c0,B0*c0)
    target=character(2*n*c,p)
    for actual,b,d,u,v,w,z in local_geometry(p):
        if not all(a==0 or a==r for a,r in zip(actual,want)):continue
        for Q,S in product(possible(P,u,v),possible(R,w,z)):
            if Q is not None and S is not None:
                if character(Q[0]+S[0],p) not in (0,target):continue
                if b*S[0]%p!=d*Q[0]%p:continue
            elif Q is None and S is not None:
                if D0!=target:continue
            elif S is None and Q is not None:
                if B0!=target:continue
            return True
    return False

def certificate(B,D,c,a,b,e,f):
    n=B*D
    assert min(rank_bound(n)[0],full_bound(n)[0])==2
    K=((D,sf_product(n,c),sf_product(B,c)),(B,sf_product(n,c),sf_product(D,c)))
    T={(1,1,1),(-1,-n,n),(n,2,2*n),(-n,-2*n,2)}
    assert all(k not in T for k in (*K,tuple(sf_product(x,y) for x,y in zip(*K))))
    G=(point(n,D*F(a,b)**2,K[0]),point(n,B*F(e,f)**2,K[1]))
    data={p:data_for(n,G,p) for p in primes(251) if n%p}
    ls={l for d in data.values() for l in primes_of(len(d[0])//len(d[4])) if l!=2}
    known={2:[]}
    for l in sorted(ls):
        rem=set(product(range(l),repeat=2));used=[]
        for p,d in data.items():
            if len(d[0])%l:continue
            new=rem & kernel(d,l)
            if new!=rem:used.append(p);rem=new
            if rem=={(0,0)}:known[l]=used;break
    for p,d in data.items():
        group,add,mul,cl,H,Z=d
        idx=len(group)//len(H)
        if not all(l in known for l in primes_of(idx)):continue
        cosets=[{add(z,mul(2,h)) for h in H} for z in Z]
        if not local_pair(B,D,c,p,H,cl,cosets):
            return G,(p,len(group),len(H),Z,{l:known[l] for l in primes_of(idx)})
    return G,None

if __name__=='__main__':
    for w in WITNESSES:print(w,certificate(*w),flush=True)
