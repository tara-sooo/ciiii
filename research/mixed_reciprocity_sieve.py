"""Necessary squareclass/allocation conditions for primitive interior four-distance points.
Works for overlapping supports and primes 1 or 7 modulo 8. No bound on Q.
Run: python mixed_reciprocity_sieve.py
"""
from itertools import combinations
from math import prod
from collections import Counter

def legendre(a,p):
    r=pow(a%p,(p-1)//2,p)
    assert r in (1,p-1)
    return 1 if r==1 else -1

def classes(P):
    out=[1]
    for p in P:out += [p*d for d in out]
    return out

def allowed(S,T,check_split=True):
    s=prod(p**e for p,e in S.items());t=prod(p**e for p,e in T.items())
    assert s>t>0 and all(p%8 in (1,7) for p in (*S,*T))
    def side(A,C,limit,scale):
        out=[]
        for B in classes(C.keys()-A.keys()):
            if check_split and any(p%8==1 and legendre(B,p)==-1 for p in A):continue
            L=B*prod(p**(2*(e+C.get(p,0))) for p,e in A.items() if p%8==7 and legendre(B,p)==1)
            if scale*L<limit:out.append(B)
        return out
    Bs=side(S,T,s*s,1)
    Bs=[B for B in Bs if 4*B*prod(p**(2*(e+T.get(p,0))) for p,e in S.items() if p%8==7 and legendre(B,p)==1)<t**3]
    Ds=side(T,S,t*t,2)
    return Bs,Ds

def main():
    primes=[7,17,23,31,41,47,71,73,79,89,97,103,113,127,137,151,167,191,193,199]
    assert all(all(p%d for d in range(2,int(p**.5)+1)) and p%8 in (1,7) for p in primes)
    pairs=sorted((prod(v),v) for v in combinations(primes,2))
    hist=Counter();examples={}
    for i,(s,ps) in enumerate(pairs):
        S=dict.fromkeys(ps,1)
        for t,qs in pairs[:i]:
            T=dict.fromkeys(qs,1)
            category=('overlap' if set(ps)&set(qs) else 'disjoint','all7' if all(p%8==7 for p in (*ps,*qs)) else 'all1' if all(p%8==1 for p in (*ps,*qs)) else 'mixed')
            hist[category,'total']+=1
            B,D=allowed(S,T,False)
            B1,D1=allowed(S,T,True)
            if not (B and D):hist[category,'allocation']+=1
            elif not (B1 and D1):
                hist[category,'new_p1']+=1
                examples.setdefault(category,(s,t,ps,qs,B,D,B1,D1))
            else:hist[category,'survive']+=1
    for k in sorted(set(k for k,v in hist)):
        print(k,{v:hist[k,v] for v in ('total','allocation','new_p1','survive')})
    print('examples:',examples)
    for a,b in ((1,1),(2,1),(1,2),(2,2)):
        assert not allowed({23:a,113:b},{7:1})[1]
    # Examples of all-7 overlapping supports: if all primes of t also
    # divide s, then B=1 forces s^2 | b, contradicting b<s^2.
    assert not allowed({7:2,23:1},{7:1,23:1})[0]
    return hist

if __name__=='__main__':main()
