"""Exact checks for the degree-four exclusion: Gaussian squares and S4."""
from itertools import permutations, product
from collections import Counter


def gaussian_audit():
    squares = {((a*a-b*b)%4, (2*a*b)%4)
               for a,b in product(range(4), repeat=2)}
    assert squares == {(0,0),(0,2),(1,0),(3,0)}
    survivors = [(a,b) for a,b in product(range(4), repeat=2)
                 if ((1-a)%4, -b%4) in squares
                 and ((1+b)%4, -a%4) in squares
                 and ((2-a+b)%4, (-a-b)%4) in squares]
    assert not survivors
    print('Gaussian residues modulo 4: 16 checked, 0 survivors')


I = tuple(range(4))
S4 = list(permutations(I))


def mul(p,q):
    return tuple(p[q[i]] for i in I)


def cycle_type(p):
    seen = set()
    sizes = []
    for i in I:
        if i not in seen:
            j = i
            size = 0
            while j not in seen:
                seen.add(j)
                size += 1
                j = p[j]
            sizes.append(size)
    return tuple(sorted(sizes))


def group(gens):
    H = {I}
    queue = [I]
    for h in queue:
        for g in gens:
            k = mul(h,g)
            if k not in H:
                H.add(k)
                queue.append(k)
    return H


def transitive(H):
    return {p[0] for p in H} == set(I)


def product_is_identity(gs):
    p = I
    for g in gs:
        p = mul(p,g)
    return p == I


def monodromy_audit():
    D = [p for p in S4 if cycle_type(p) == (2,2)]
    T = [p for p in S4 if cycle_type(p) == (1,1,2)]
    C = [p for p in S4 if cycle_type(p) == (1,3)]
    ct = Counter()
    for gs in product(D, repeat=4):
        if product_is_identity(gs):
            H = group(gs)
            if transitive(H):
                assert len(H) == 4 and all(p == I or p in D for p in H)
                ct['four double transpositions'] += 1
    for ds in product(D, repeat=3):
        for c in C:
            assert not product_is_identity(ds+(c,))
        for ts in product(T, repeat=2):
            gs = ds+ts
            if not product_is_identity(gs):
                continue
            H = group(gs)
            if not transitive(H):
                continue
            assert len(H) == 8
            deck = [p for p in S4 if all(mul(p,h) == mul(h,p) for h in H)]
            assert len(deck) == 2
            assert all(p == I or p in D for p in deck)
            ct['three doubles and two simple transpositions'] += 1
    assert ct['four double transpositions'] > 0
    assert ct['three doubles and two simple transpositions'] > 0
    print(dict(ct))
    print('Three double transpositions plus a 3-cycle: impossible')


if __name__ == '__main__':
    gaussian_audit()
    monodromy_audit()
