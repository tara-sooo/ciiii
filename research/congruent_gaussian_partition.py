"""Gaussian factor partition obstruction for rational distances.
No BSD assumption or coordinate bound. Requires earlier research scripts.
Run: python congruent_gaussian_partition.py
"""
from congruent_class_sieve import primes_of, sf_product
from congruent_linked_local import run, character
from congruent_two_adic_depth import BASES, certificate
from congruent_double_factorization import points, check
from congruent_gaussian_denominator import ggcd, exact_div, norm, mult
from itertools import product
from collections import Counter
from math import isqrt


def chi_i(p):
    assert p%8==1
    i=next(i for i in range(1,p) if i*i%p==p-1)
    k=character(1+i,p)
    assert k==character(1-i,p)
    assert k%p==((-1)**((p-1)//8)*pow(2,(p-1)//4,p))%p
    return k


def allocations(B,D):
    ps,qs=primes_of(B),primes_of(D)
    bs,ds=[p for p in ps if p%8==1],[p for p in qs if p%8==1]
    if any(character(D,p)!=1 for p in bs) or any(character(B,p)!=1 for p in ds):return []
    out=[]
    for xs in product((0,1),repeat=len(ps)+len(qs)):
        A,C=[1,1],[1,1];z=dict(zip(ps+qs,xs))
        for p in ps:A[z[p]]*=p
        for p in qs:C[z[p]]*=p
        if all(character(A[1-z[p]]*C[0],p)==chi_i(p) for p in bs) and all(character(C[1-z[p]]*A[0],p)==chi_i(p) for p in ds):out.append((tuple(A),tuple(C)))
    return out


def linear_possible(B,D):
    """Equivalent F_2 linear system, Gaussian elimination on bit rows."""
    ps,qs=primes_of(B),primes_of(D)
    allp=ps+qs; idx={p:i for i,p in enumerate(allp)}
    basis={}
    for p in allp:
        if p%8!=1:continue
        same,other=(ps,qs) if p in ps else (qs,ps)
        if character(D if p in ps else B,p)!=1:return False
        row=0;rhs=int(chi_i(p)==-1)
        for q in same:
            if p!=q and character(q,p)==-1:
                row^=(1<<idx[p]) | (1<<idx[q])
        for q in other:
            if character(q,p)==-1:row^=1<<idx[q]
        while row:
            k=row.bit_length()-1
            if k not in basis:
                basis[k]=(row,rhs);break
            r,b=basis[k];row^=r;rhs^=b
        else:
            if rhs:return False
    return True


def gauss_square(z):
    a,b=z;N=norm(z);r=isqrt(N)
    if r*r!=N or (r+a)%2:return False
    x,y=isqrt((r+a)//2),isqrt((r-a)//2)
    return x*x-y*y==a and abs(2*x*y)==abs(b)


def audit(B,D,Q,s,t):
    n=B*D
    assert Q%4==0 and s%2==t%2==1 and t%B==s%D==0
    delta=ggcd((Q,0),(t,-s))
    beta,gamma=exact_div((t,-s),delta),exact_div((Q,0),delta)
    A,C=[1,1],[1,1]
    for p in primes_of(B):
        assert (s-Q)%p==0 or (s+Q)%p==0
        A[0 if (s+Q)%p==0 else 1]*=p
    for p in primes_of(D):
        assert (t-Q)%p==0 or (t+Q)%p==0
        C[0 if (t-Q)%p==0 else 1]*=p
    vals=[]
    for unit,k in zip(((1,0),(-1,0),(0,1),(0,-1)),C+A):
        a=mult(unit,gamma);z=(beta[0]-a[0],beta[1]-a[1])
        w=exact_div(z,(k,0))
        vals.append(w)
    # Common unit class, independently check exact Gaussian squares.
    assert any(all(gauss_square(mult(unit,w)) for w in vals) for unit in ((1,0),(0,-1)))
    assert (tuple(A),tuple(C)) in allocations(B,D)


def main():
    hist=Counter()
    for n,ww in BASES.items():
        pts=points(n,ww)
        for (P,C),(R,D) in product(pts,repeat=2):
            if P[0]<=R[0] or C[0]*D[0]!=n or C[1]!=D[1]:continue
            c=sf_product(n,C[1]);B,D0=D[0],C[0]
            if 2*n%c or C[2]!=sf_product(B,c) or D[2]!=sf_product(D0,c):continue
            v=check(n,P,R,c)
            if v is None:continue
            Q,s,t,g,local,glob=v
            audit(B,D0,Q,s,t);hist['audited']+=1
    print('Gaussian factorizations',dict(hist),flush=True)
    assert hist['audited']==34
    _,rem=run(20000)
    bad={n for n,w in BASES.items() if certificate(n,w)[3]}
    rem=[(B,D,r,cs) for B,D,r,cs in rem if r>1 and B*D not in bad]
    assert len(rem)==112
    assert all(linear_possible(B,D)==bool(allocations(B,D)) for B,D,r,cs in rem)
    exc=[(B,D,r,cs) for B,D,r,cs in rem if not allocations(B,D)]
    left=[(B,D,r,cs) for B,D,r,cs in rem if allocations(B,D)]
    print('excluded',len(exc),exc)
    print('cross-character-only exclusions',sum(any(p%8==1 and character(D,p)!=1 for p in primes_of(B)) or any(p%8==1 and character(B,p)!=1 for p in primes_of(D)) for B,D,r,cs in exc))
    print('excluded by upper rank',dict(Counter(r for B,D,r,cs in exc)))
    print('remaining by upper rank',dict(Counter(r for B,D,r,cs in left)))
    print('first survivors',left[:10])
    assert len(exc)==42 and len(left)==70
    assert not allocations(7,233) and allocations(7,103)

if __name__=='__main__':main()
