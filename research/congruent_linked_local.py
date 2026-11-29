"""Linked four-distance local conditions on congruent-number classes.
Run: python congruent_linked_local.py --max-n 20000
Requires congruent_class_sieve.py. No BSD assumption or coordinate bounds.
"""
from argparse import ArgumentParser
from collections import Counter
from itertools import product
from congruent_class_sieve import (admissible, counts, divisors, full_bound,
                                   rank_bound, sf_product)

SIGNS = set(product((1, -1), repeat=3))
PRIMES = (3, 5, 7, 11, 13)

def character(a, p):
    a %= p
    if not a:
        return 0
    return 1 if pow(a, (p-1)//2, p) == 1 else -1


def table(p, normalize=True):
    """Allowed signs (B,D,c) for p not dividing 2*B*D.
    A zero residue of a squareclass-representing expression is allowed;
    this deliberately overestimates the possible local images.
    """
    roots = [[] for _ in range(p)]
    for x in range(p):
        roots[x*x % p].append(x)
    ch = [character(x,p) for x in range(p)]
    inv2 = pow(2,-1,p)
    if normalize:
        triples = [(q,1,t) for q in range(p) for t in range(p)]
        triples += [(q,0,1) for q in range(p)] + [(1,0,0)]
    else:
        triples = [a for a in product(range(p),repeat=3) if any(a)]
    out = set()
    for q,s,t in triples:
        if p % 8 in (3,5) and not all(v % p for v in (s,t,q-s,q+s,q-t,q+t)):
            continue
        if p == 3 and q:
            continue
        A,D,B,C = [roots[v*inv2%p] for v in ((q-s)**2+t*t,(q+s)**2+t*t,
                                                (q-t)**2+s*s,(q+t)**2+s*s)]
        if not all((A,D,B,C)):
            continue
        bs = {(s*s-2*((v-u)*inv2%p)**2)%p for u,v in product(A,D)}
        ds = {(t*t-2*((v-u)*inv2%p)**2)%p for u,v in product(B,C)}
        for b,d in product(bs,ds):
            a = (b+q*q-s*s+t*t)%p
            e = (d+q*q+s*s-t*t)%p
            actual = [ch[x%p] for x in (a,b,e,d,(b+d)*inv2,(a+e)*inv2,a-d,e-b)]
            for B0,D0,C0 in SIGNS-out:
                want = (B0,B0,D0,D0,C0,B0*D0*C0,D0*C0,B0*C0)
                if all(x==0 or x==y for x,y in zip(actual,want)):
                    out.add((B0,D0,C0))
        if out == SIGNS:
            break
    return out


def two_ok(B,D,c):
    # B,D odd and 1 or 7 mod 8. Mixed types have c=2*sf(g), g=7 mod 8.
    if B%8 == D%8:
        return c%8 == B%8
    return c%16 == 14


def three_ok(B,D,c):
    return c%3 == (2 if B%3 == D%3 == 2 else 1)


def run(N):
    tables = {p:table(p) for p in PRIMES}
    for p,v in tables.items():
        assert v == table(p,False)  # independent unnormalized residue sweep
        print('p',p,'allowed',sorted(v))
    assert tables[3] == tables[11] == {(1,1,1),(1,-1,1),(-1,1,1),(-1,-1,-1)}
    assert all(B==D for B,D,c in tables[5])
    f,g = counts(N)
    hist,examples,remaining = Counter(),{},[]
    for n in range(1,N+1,2):
        if not admissible(n):
            continue
        r = min(rank_bound(n)[0],full_bound(n)[0])
        S = set(full_bound(n)[1])
        for B in divisors(n):
            D = n//B
            if B>D:
                continue
            kind = 'trivial' if B==1 else 'nontrivial'
            hist[kind,'total'] += 1
            if f[n] != 2*g[n] or r==0 or (B>1 and r<2):
                hist[kind,'prior_rank_or_tunnell'] += 1
                continue
            cs = [c for c in divisors(2*n)
                  if (D,sf_product(n,c),sf_product(B,c)) in S
                  and (B,sf_product(n,c),sf_product(D,c)) in S
                  and (B>1 or r>=2 or c in (n,2*n))]
            if not cs:
                hist[kind,'prior_class'] += 1
                continue
            hist[kind,'prior_survive'] += 1
            filters = [('mod2',lambda c:two_ok(B,D,c)),('mod3',lambda c:three_ok(B,D,c))]
            for p in PRIMES[1:]:
                filters.append((f'mod{p}',lambda c,p=p: n%p==0 or tuple(character(a,p) for a in (B,D,c)) in tables[p]))
            for name,test in filters:
                old=cs
                cs=[c for c in cs if test(c)]
                if not cs:
                    hist[kind,name] += 1
                    examples.setdefault((kind,name),(B,D,r,old))
                    break
            else:
                hist[kind,'remaining'] += 1
                remaining.append((B,D,r,cs))
    for key in ('trivial','nontrivial'):
        print(key,{k:v for (a,k),v in hist.items() if a==key})
    print('examples',examples)
    print('first surviving nontrivial',[v for v in remaining if v[0]>1][:10])
    print('first surviving trivial',[v for v in remaining if v[0]==1][:10])
    if N==20000:
        assert hist['trivial','prior_survive']==1015 and hist['trivial','remaining']==154
        assert hist['nontrivial','prior_survive']==206 and hist['nontrivial','remaining']==54
    return hist, remaining

if __name__=='__main__':
    ap=ArgumentParser(description=__doc__)
    ap.add_argument('--max-n',type=int,default=20000)
    run(ap.parse_args().max_n)
