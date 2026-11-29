"""Exact rank-one Mordell-Weil sieve for four rational distances.
Run in research/: python rank_one_diagonal_sieve.py
Requires diagonal_local_sieve.py from this repository; no external packages.
The descent computes upper bounds, not exact ranks without witnesses.
"""
from collections import Counter
from fractions import Fraction
from math import isqrt
from diagonal_local_sieve import primes, run

MODS = (256, 81, 125, 49) + tuple(p for p in primes(149) if p >= 11)
TABLE = {m: ({i*i % m for i in range(m)},
             [(i*i % m, i**4 % m) for i in range(m)]) for m in MODS}


def divisors(n):
    result = [1]
    for p in primes(isqrt(n)):
        if n % p == 0:
            result += [d*p for d in result]
            while n % p == 0:
                n //= p
        if p*p > n:
            break
    if n > 1:
        result += [d*n for d in result]
    return result


def descent(A, B, classes):
    good, failed = [], {}
    for d in classes:
        assert B % d == 0
        for m, (sq, powers) in TABLE.items():
            a, b, c = d % m, A % m, (B//d) % m
            if not any((a+b*u+c*v) % m in sq or (c+b*u+a*v) % m in sq
                       for u, v in powers):
                failed[d] = m
                break
        else:
            good.append(d)
    return sorted(good), failed


def rank_bound(Q, s):
    a, b = Q-s, Q+s
    A, B = a*a+b*b, (a*b)**2
    ds = divisors(a*b)
    e, ne = descent(A, B, ds+[-d for d in ds])
    f, nf = descent(-2*A, (a*a-b*b)**2, divisors(b*b-a*a))
    return (len(e)*len(f)).bit_length()-3, e, f, ne, nf


def extra_local_check():
    # For p>=1310, Riemann-Hurwitz and Hasse-Weil guarantee a smooth
    # point away from branches (see accompanying research proof).
    for p in primes(1309):
        if p < 1200 or p % 8 not in (3, 5):
            continue
        squares = {2*r*r % p for r in range(p)}
        for q in range(p):
            if q in (1, p-1):
                continue
            for h in range(p):
                v = (((q-1)**2+h*h) % p, ((q+1)**2+h*h) % p,
                     ((q-h)**2+1) % p, ((q+h)**2+1) % p)
                if v.count(0) <= 1 and all(x in squares for x in v):
                    break
            else:
                raise AssertionError((p, q))
    print('Additional local primes 1200..1309: all passed')


def certificate(Q, s, n, d, r, u, p):
    a, b = Q-s, Q+s
    bound, e, f, ne, nf = rank_bound(Q, s)
    assert bound == 1 and len(e)*len(f) == 8
    assert a*a*d*d+n*n == 2*r*r and b*b*d*d+n*n == 2*u*u
    assert isqrt(a*b)**2 != a*b  # F has no rational order-four point
    U = Fraction((r+u)**2, 2*d*d)
    V = U*Fraction(n, d)
    A, B = -(Q*Q+s*s), (Q*s)**2
    assert V*V == U*(U*U+A*U+B)
    assert Q*s*(Q*Q-s*s) % p and p % 8 in (3, 5)

    def add(P, R):
        if P is None:
            return R
        if R is None:
            return P
        x,y = P
        z,w = R
        if x == z:
            if (y+w) % p == 0:
                return None
            m = (3*x*x+2*A*x+B)*pow(2*y, -1, p) % p
        else:
            m = (w-y)*pow(z-x, -1, p) % p
        xx = (m*m-A-x-z) % p
        return xx, (m*(x-xx)-y) % p

    def mul(k, P):
        R = None
        for _ in range(k):
            R = add(R, P)
        return R

    sq = {i*i % p for i in range(p)}
    two_sq = {2*x % p for x in sq}
    N = 1+sum(1 if z == 0 else 2 if z in sq else 0
              for x in range(p) for z in [x*(x*x+A*x+B) % p])
    assert N & (N-1) == 0  # pure 2-group, odd index is invertible
    P = tuple(v.numerator*pow(v.denominator, -1, p) % p for v in (U,V))
    assert mul(8,P) is None and mul(4,P) is not None
    T = [None, (0,0), (Q*Q % p,0), (s*s % p,0)]
    coset = {add(mul(k,P),R) for k in (1,3,5,7) for R in T}
    assert all(R is not None and R[0] != 0 for R in coset)
    global_t = {y*pow(x,-1,p) % p for x,y in coset}
    local_t = {t for t in range(p) if all(v % p in two_sq for v in
               ((Q-s)**2+t*t, (Q+s)**2+t*t, (Q-t)**2+s*s, (Q+t)**2+s*s))}
    assert local_t and not global_t & local_t
    print('excluded:', Q,s,'p',p,'#F',N,'global',sorted(global_t),'local',sorted(local_t))
    print('descent survivors:', e, f, 'failed moduli:', ne, nf)


if __name__ == '__main__':
    extra_local_check()
    survivors = run(5000)
    hist, low = Counter(), []
    for Q,s in sorted(survivors):
        bound, *_ = rank_bound(Q,s)
        hist[bound] += 1
        if bound <= 1:
            low.append((Q,s,bound))
    assert low == [(600,289,1),(1272,959,1),(1440,17,1)]
    print('rank upper bound histogram:', dict(sorted(hist.items())))
    print('rank <= 1:', low)
    certificate(600,289,31,1,221,629,29)
    certificate(1272,959,839,17,3809,26825,269)
