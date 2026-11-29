"""Necessary inequalities for coprime diagonal numerators supported on primes 7 mod 8.
The test excludes all Q and is not a bounded search over distances.
Run: python reciprocity_factor_sieve.py
"""
from itertools import combinations, product
from math import prod, gcd


def legendre(a, p):
    r = pow(a % p, (p-1)//2, p)
    assert r in (1, p-1)
    return 1 if r == 1 else -1


def classes(primes):
    return [prod(p for p, bit in zip(primes, bits) if bit)
            for bits in product((0, 1), repeat=len(primes)) if any(bits)]


def allowed(S, T):
    # S and T map distinct primes to their positive exponents.
    s = prod(p**e for p,e in S.items())
    t = prod(q**f for q,f in T.items())
    assert s > t > 1 and gcd(s,t) == 1
    assert all(p % 8 == 7 for p in (*S, *T))
    Bs, Ds = [], []
    for B in classes(T):
        b = B*prod(p**(2*e) for p,e in S.items() if legendre(B,p) == 1)
        if b < s*s and 4*b < t**3:
            Bs.append(B)
    for D in classes(S):
        d = D*prod(q**(2*f) for q,f in T.items() if legendre(D,q) == 1)
        if 2*d < t*t:
            Ds.append(D)
    return Bs, Ds


def main():
    primes = [7,23,31,47,71,79,103,127,151,167,191,199]
    pairs = [(prod(v),v) for v in combinations(primes,2)]
    total = uniform = mixed_excluded = surviving = 0
    for s, ps in pairs:
        for t, qs in pairs:
            if s <= t or set(ps)&set(qs):
                continue
            total += 1
            signs = {legendre(q,p) for q in qs for p in ps}
            B,D = allowed(dict.fromkeys(ps,1),dict.fromkeys(qs,1))
            if len(signs) == 1:
                assert not (B and D)
                uniform += 1
            elif not (B and D):
                mixed_excluded += 1
            else:
                surviving += 1
    assert (total,uniform,mixed_excluded,surviving) == (1485,142,95,1248)
    print('total, uniform excluded, mixed excluded, surviving:',total,uniform,mixed_excluded,surviving)
    assert allowed({23:1,31:1},{7:1,79:1})[1] == []
    print('example:',713,553,allowed({23:1,31:1},{7:1,79:1}))

if __name__ == '__main__':
    main()
