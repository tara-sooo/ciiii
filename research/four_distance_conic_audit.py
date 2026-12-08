"""Exact finite incidence audit for low-genus four-distance conics (SymPy)."""
from itertools import combinations, permutations
import sympy as s

I = s.I
V = (0, 1, I, 1 + I)
x, y, z, u, v = s.symbols('x y z u v')
mon = (x*x, x*y, y*y, x, y, s.Integer(1))
uv = [s.expand(m.subs({x:(u+v)/2, y:(u-v)/(2*I)})) for m in mon]

def kernel(pairs):
    rows = []
    for j, k in pairs:
        a = [s.expand(m.subs({u:V[j], v:s.conjugate(V[k])})) for m in uv]
        rows += [[s.re(w) for w in a], [s.im(w) for w in a]]
    return s.Matrix(rows).nullspace()

def check(pairs, tangent=None):
    basis = kernel(pairs)
    assert len(basis) <= 1
    if not basis:
        return 'zero'
    w = basis[0]
    p = s.expand(sum(c*m for c,m in zip(w,mon)))
    q = s.expand(sum(c*m for c,m in zip(w,uv)))
    h = s.Poly(p,x,y).homogenize(z).as_expr()
    if s.det(s.hessian(h,(x,y,z))) == 0:
        return 'singular'
    if tangent is not None:
        assert s.degree(q,v) == 2
        assert s.simplify(s.discriminant(q.subs(u,V[tangent]),v)) != 0
        return 'not_tangent'
    raise AssertionError(('unexcluded',p))

def audit():
    from collections import Counter
    c21, c31, c4 = Counter(), Counter(), Counter()
    for a,b in combinations(range(4),2):
        for c,d in permutations(set(range(4))-{a,b}):
            c21[check([(a,a),(b,b),(a,c),(c,a),(b,c),(c,b)],d)] += 1
    for t in range(4):
        rest = set(range(4))-{t}
        for j,k in combinations(sorted(rest),2):
            c31[check([(a,a) for a in sorted(rest)]+[(j,k),(k,j)],t)] += 1
    for k in range(1,4):
        j,l = sorted(set(range(4))-{0,k})
        c4[check([(a,a) for a in range(4)]+[(0,k),(k,0),(j,l),(l,j)])] += 1
    assert c21 == {'zero':8,'not_tangent':4}
    assert c31 == {'not_tangent':8,'singular':4}
    assert c4 == {'zero':2,'singular':1}
    # Focus conics: X^2/a+Y^2/b=1 and a-b=f^2.
    a=s.symbols('a')
    adj=s.solve(s.expand(a*(a-s.Rational(1,4))-(a-s.Rational(1,4))/4-a),a)
    assert set(adj)=={(3+2*s.sqrt(2))/4,(3-2*s.sqrt(2))/4}
    for A in adj+[s.Integer(1)]:
        f2=s.Rational(1,4) if A!=1 else s.Rational(1,2)
        assert A!=0 and A-f2!=0 and s.simplify(2*A-f2)!=0
    print('2 on, 1 ordinary, 1 tangent:',dict(c21))
    print('3 on, 1 tangent:',dict(c31))
    print('4 on:',dict(c4))
    print('All 27 incidence configurations excluded; focus-conic formulas checked.')

if __name__ == '__main__':
    audit()
