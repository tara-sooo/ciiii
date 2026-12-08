"""Exact audit of normalized five-label configurations for the rank-one case."""
from itertools import combinations
import sympy as s

B = (s.Integer(0), s.Integer(1), s.I, 1+s.I, s.oo)


def normalize(z, p, q, c):
    """Mobius map taking p,q,c to 0,infinity,1 (z is distinct from p,q)."""
    def ratio(w):
        if p == s.oo:
            return 1/(w-q)
        if q == s.oo:
            return w-p
        if w == s.oo:
            return s.Integer(1)
        return (w-p)/(w-q)
    return s.simplify(ratio(z)/ratio(c))


def audit():
    total = 0
    reciprocal = []
    survivors = []
    for p,q in combinations(B, 2):
        for c in B:
            if c in (p,q):
                continue
            k,l = (z for z in B if z not in (p,q,c))
            a,b = normalize(k,p,q,c), normalize(l,p,q,c)
            total += 1
            if s.simplify(a*b-1) != 0:
                continue
            w = s.simplify(a+b+2)
            n = s.simplify(w*s.conjugate(w))
            reciprocal.append((p,q,c,k,l,a,b,n))
            if n == 16:
                survivors.append(reciprocal[-1])
    assert total == 30
    assert reciprocal == [(0,1+s.I,s.oo,1,s.I,s.I,-s.I,4),
                          (1,s.I,s.oo,0,1+s.I,-s.I,s.I,4)]
    assert not survivors
    print('Configurations:', total)
    print('Reciprocal condition passes:', len(reciprocal))
    for row in reciprocal:
        print(row)
    print('Both conditions pass:', len(survivors))


if __name__ == '__main__':
    audit()
