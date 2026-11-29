"""Exact rank-zero line exclusions for the unit-square four-distance problem.
Run: python3 research/rank_zero_lines.py --max-b 200 > rank-zero-lines.json
No third-party dependencies. Modular failures are certificates for the two
2-isogeny squareclass images, not bounded searches for rational points.
"""
import argparse
import json
from collections import Counter
from functools import lru_cache
from itertools import product
from math import gcd, isqrt

PRIMES = (3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97)
MODS = (256,81,125,49) + PRIMES[3:]
TABLE = {m: ({x*x % m for x in range(m)}, [(x*x % m,x**4 % m) for x in range(m)]) for m in MODS}

@lru_cache(None)
def squarefree_divisors(n):
    assert n > 0
    result = [1]
    p = 2
    while p*p <= n:
        if n % p == 0:
            result += [d*p for d in result]
            while n % p == 0:
                n //= p
        p += 1
    if n > 1:
        result += [d*n for d in result]
    return result

def possible(d,A,B,m):
    # For a primitive (u,v), at least one is a unit modulo p^k.
    # Normalize that variable to 1; scaling changes RHS by a fourth power.
    squares,powers = TABLE[m]
    a,b,c = d % m,A % m,(B//d) % m
    return any((a+b*x+c*y)%m in squares or (c+b*x+a*y)%m in squares for x,y in powers)

def descent(A,B,classes):
    survivors,failures = [],{}
    for d in classes:
        assert B % d == 0
        for m in MODS:
            if not possible(d,A,B,m):
                failures[d] = m
                break
        else:
            survivors.append(d)
    return sorted(survivors),failures

def torsion_bound(a,b):
    g,counts = 0,[]
    for p in PRIMES:
        if a*b*(a*a-b*b)%p == 0:
            continue
        squares = {i*i%p for i in range(1,p)}
        n = 1
        for x in range(p):
            z = x*(x+a*a)*(x+b*b)%p
            n += 1 if z == 0 else 2 if z in squares else 0
        counts.append([p,n])
        g = gcd(g,n)
        if g == 8:
            break
    return g,counts

def diagonal_excluded(a,b,bound):
    # For x+y=2a/(a+b) and interior points, t=(a+b)(x-y)/2
    # has |t|<a. Opposite distances force U=t^2 on E and t!=0.
    # Rational torsion of order 4 has U=+-ab, too large if positive.
    if bound == 8:
        return True,[]
    if bound != 16:
        return False,[]
    squares = (a*b,a*(a+b),b*(a+b))
    roots = tuple(isqrt(x) for x in squares)
    if any(r*r != s for r,s in zip(roots,squares)):
        return True,[]  # no rational half of the positive order-four point
    xs = sorted({a*b+r*s+s*t+t*r for r,s,t in product(*[(-v,v) for v in roots])})
    return not any(0<x<a*a and isqrt(x)**2==x for x in xs),xs

def run(max_b):
    records,hist,thist = [],Counter(),Counter()
    total=0
    for b in range(2,max_b+1):
        for a in range(1,b):
            if gcd(a,b)!=1:
                continue
            total += 1
            A,B = a*a+b*b,(a*b)**2
            ds = squarefree_divisors(a*b)
            e,ne = descent(A,B,ds+[-d for d in ds])
            f,nf = descent(-2*A,(a*a-b*b)**2,squarefree_divisors(b*b-a*a))
            hist[f'{len(e)}x{len(f)}'] += 1
            if len(e)*len(f)!=4:
                continue
            # 2^rank <= |e|*|f|/4; all these bounds are exact rank zero.
            # Mazur + rational 2- and 4-torsion exclude the full axial line.
            bound,counts=torsion_bound(a,b)
            thist[bound]+=1
            diag,xs=diagonal_excluded(a,b,bound)
            records.append(dict(a=a,b=b,E=e,dual=f,E_fail=ne,dual_fail=nf,
                                torsion_bound=bound,good_prime_counts=counts,
                                diagonal_excluded=diag,order8_x=xs))
    return dict(max_b=max_b,models=total,rank_zero=len(records),
                diagonal_excluded=sum(r['diagonal_excluded'] for r in records),
                descent_histogram=dict(hist),torsion_bounds=dict(thist),records=records)

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--max-b',type=int,default=200)
    args=parser.parse_args()
    if args.max_b<2:
        parser.error('--max-b must be >=2')
    print(json.dumps(run(args.max_b),separators=(',',':')))
