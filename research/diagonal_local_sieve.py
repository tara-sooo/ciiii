"""Four rational distances: exact local obstruction for diagonal lines.
Python 3.8+; no dependencies. Run: python diagonal_local_sieve.py --max-q 5000
A surviving parameter or point is not a rational-distance solution.
"""
import argparse
from collections import Counter
from math import gcd


def primes(n):
    sieve = bytearray(b'\x01') * (n + 1)
    sieve[:2] = b'\x00\x00'
    for p in range(2, n + 1):
        if sieve[p]:
            yield p
            for k in range(p*p, n+1, p):
                sieve[k] = 0


def local_tables():
    bad, singular = {}, {}
    for p in primes(1199):
        if p % 8 not in (3, 5):
            continue
        squares = {2*r*r % p for r in range(p)}
        excluded, singular_only = [], []
        for q in range(p):
            if q in (1, p-1):
                continue  # already excluded by prime support
            hit = smooth = False
            for h in range(p):
                a = ((q-1)**2+h*h) % p
                b = ((q+1)**2+h*h) % p
                c = ((q-h)**2+1) % p
                d = ((q+h)**2+1) % p
                vals = (a, b, c, d)
                if all(v in squares for v in vals):
                    hit = True
                    if vals.count(0) <= 1:
                        smooth = True
                        break
            if not hit:
                excluded.append(q)
            elif not smooth:
                singular_only.append(q)
        if excluded:
            bad[p] = excluded
        if singular_only:
            singular[p] = singular_only
    assert singular == {5: [2, 3], 13: [6, 7]}
    for p, q, eps in ((5, 2, 1), (13, 6, -1)):
        kappa = (1+eps*q) % p
        sq = {r*r % p for r in range(1, p)}
        assert kappa not in sq and kappa != 1
        assert all(any((a+l) % p in sq and (a+kappa*l) % p in sq
                       for l in range(p)) for a in range(1, p))
    return bad, singular


def valuation(n, p):
    assert n != 0
    k = 0
    while n % p == 0:
        n //= p
        k += 1
    return k


def obstruction(Q, s, bad):
    # Q,s coprime, Q divisible by 24, s,Q-s,Q+s supported on p=1,7 mod 8.
    for p, excluded in bad.items():
        if Q*pow(s, -1, p) % p in excluded:
            return 'mod', p
    for p, q0, eps0 in ((5, 2, 1), (13, 6, -1)):
        q = Q*pow(s, -1, p) % p
        if q in (q0, -q0 % p):
            eps = eps0 if q == q0 else -eps0
            if valuation((Q+eps*s)**2+s*s, p) % 2:
                return 'valuation', p
    return None


def run(N):
    bad, singular = local_tables()
    print('modular obstructions:', bad)
    print('singular-only residues:', singular)
    allowed = bytearray(b'\x01') * (2*N+1)
    allowed[0] = 0
    for p in primes(2*N):
        if p % 8 not in (1, 7):
            for k in range(p, 2*N+1, p):
                allowed[k] = 0
    survivors = set()
    exclusions = Counter()
    total = 0
    candidates = {}
    for Q in range(24, N+1, 24):
        candidates[Q] = ss = [s for s in range(1, Q, 2)
                               if allowed[s] and allowed[Q-s] and allowed[Q+s]]
        for s in ss:
            if gcd(Q, s) != 1:
                continue
            total += 1
            reason = obstruction(Q, s, bad)
            if reason:
                exclusions[reason] += 1
            else:
                survivors.add((Q, s))
    n0 = n1 = 0
    first = None
    for Q, ss in candidates.items():
        survived = set()
        for s in ss:
            g = gcd(Q, s)
            if (Q//g, s//g) in survivors:
                survived.add(s)
        for s in ss:
            for t in ss:
                if t >= s or s+t >= Q:
                    break
                if gcd(gcd(Q, s), t) != 1:
                    continue
                X, Y = (Q-s+t)//2, (Q-s-t)//2
                if X*Y % 4 or X*Y % 3:
                    continue
                n0 += 1
                if s in survived and t in survived:
                    n1 += 1
                    if first is None:
                        first = (Q, s, t, X, Y)
    print('parameter total:', total)
    print('excluded by modulus:', sum(n for (kind, p), n in exclusions.items() if kind == 'mod'))
    print('excluded by valuation:', {p:n for (kind, p), n in exclusions.items() if kind == 'valuation'})
    print('parameter survivors:', len(survivors))
    print('wedge candidates before/after:', n0, n1, 'first:', first)
    if N == 5000:
        assert (total, len(survivors), n0, n1, first) == (14847, 317, 406614, 673, (480,343,31,84,53))
    return survivors


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--max-q', type=int, default=5000)
    args = parser.parse_args()
    if args.max_q < 24:
        parser.error('--max-q must be >=24')
    run(args.max_q)
