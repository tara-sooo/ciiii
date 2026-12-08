# Four-distance exceptional curves VI: common rational poles in degree six

2026-12-08 JST. Continuation of [the degree-six reduction](https://github.com/tara-sooo/ciiii/blob/f4377e3bec1a93f32216a6b94fa46e897792b851/research/four_distance_degree_six_reduction.md). The common-pole lemma below is independent of degree and genus. Applied to the 34 rank-zero degree-six ramification profiles in that note, it removes six; a separate genus-zero squareclass argument removes one more. The remaining 27 are necessary-condition profiles, not realizable curves. This is a classical proof note, not a Lean verification or a solution to the four-distance problem.

## 1. Rational poles are shared

Let \(K=\mathbb Q(i)\), \(u=x+iy\), \(v=x-iy\), and let \(\alpha=(0,1,i,1+i)\). On the smooth projective normalization over \(K\) of a geometrically integral \(\mathbb Q\)-defined curve in the four-distance surface, write
\[
r_j^2=(u-\alpha_j)(v-\bar\alpha_j).
\]
As in the preceding note, take \(u,v\) nonconstant and the distance functions used in ratios nonzero as functions. If a \(K\)-rational point is a pole of \(u\), then it is also a pole of \(v\), and conversely.

Indeed, suppose \(u\) has a pole at a \(K\)-rational point \(P\) but \(v\) has finite value \(b\). If \(b=0\), the residue of \((r_2/r_1)^2\) is \(-i\), which is not a square in \(K\). If \(b\ne0\), set \(t=1/b\). Each \((r_j/r_0)^2\), \(j=1,2,3\), is regular at \(P\), so \(r_j/r_0\) is regular there as well. Their residues show that
\[
1-t,\qquad 1+it,\qquad 1-(1-i)t
\]
are squares in \(K\), allowing zero. Substitute \(t=((1+i)+(1-i)X)/2\). Their product is \((i/2)X(1-X^2)\), with \(i/2=((1+i)/2)^2\). Hence there is a \(K\)-point on \(E:y^2=x^3-x\) with \(x=-X\).

For completeness, \(E(\mathbb Q)=E[2](\mathbb Q)\), as recorded in the [LMFDB entry for 32a2](https://www.lmfdb.org/EllipticCurve/Q/32a2/) (equivalently the classical noncongruent-number result for 1). For \(R\in E(K)\), both \(R+\bar R\) and \([i](R-\bar R)\) are rational: conjugation sends the CM automorphism \([i]:(x,y)\mapsto(-x,iy)\) to \([-i]\). Thus \(2(R+\bar R)=2(R-\bar R)=0\) and \(4R=0\). At a split prime above 5 the good reduction has eight points: the numbers of affine solutions for \(x=0,1,2,3,4\) are \(1,1,2,2,1\). Prime-to-5 torsion injects under reduction, so the eight points
\[
O,\ (0,0),\ (\pm1,0),\ (i,\pm(1-i)),\ (-i,\pm(1+i))
\]
exhaust \(E(K)\).

The resulting possibilities for \(t\) are \(0,1,i,(1+i)/2,1+i\). At the middle three nonzero values, respectively \(1+it=1+i\), \(1-t=1-i\), and \(1-t=(1-i)/2\) have odd valuation at \(1+i\). At \(t=1+i\), \(1-t=-i\), which is not a square in \(K\) (a square root would require rational coefficients of common absolute value \(1/\sqrt 2\)). Thus only \(t=0\) remains, contradicting \(t=1/b\). Conjugation gives the reverse implication.

## 2. Six exclusions from identical pole divisors

Use the preceding note's rank-zero degree-six notation. The odd-order pole supports coincide and the pole multiplicity partitions coincide by conjugation. For partitions \(2+1+1+1+1\), \(4+1+1\), and \(6\), the unique even-order pole is \(K\)-rational. By the lemma it lies in both pole supports. It has even order for both maps, since their odd supports coincide, and must have the same multiplicity for both. All remaining pole orders are 1. Thus these three partitions force identical full pole divisors.

If there is an A or C finite fiber, its shared odd support is already the whole fiber, with the same multiplicities for both maps. With full pole divisors also equal, \((u-\alpha_j)/(v-\bar\alpha_j)\) has trivial divisor and is constant. This contradicts \(\mathbb C(D)=\mathbb C(u,v)\) and \(\deg u=6\). The six exclusions are genus-zero ABBB with \(2+1+1+1+1\) or \(4+1+1\); genus-one ABBB with those two or \(6\); and genus-one CBBB with \(2+1+1+1+1\).

## 3. The genus-zero ABBB case with pole partition 4+2

In this partition the two pole points are both \(K\)-rational because their orders differ. The common-pole lemma gives the same two points for both maps. If the orders agree pointwise, the argument in §2 applies. Otherwise let \(P,Q\) have orders \(4,2\) for \(u\) and \(2,4\) for \(v\). Apply a square symmetry so that the common A vertex is 0. Then the common zero divisor gives
\[
\operatorname{div}(v/u)=2P-2Q.
\]
In genus zero, Riemann–Roch over \(K\) yields a degree-one function \(z\) with divisor \(P-Q\), and \(v/u=c z^2\) for some \(c\in K^\times\).

At each of the other three vertices, the two odd points of its B fiber are distinct and conjugate over \(K\) with residue field \(K(\sqrt2)\), by §4 of the preceding note. They have the same nonzero value of \(v/u\) and hence the same square of \(z\). Since \(z\) has degree one it separates the points. Thus the conjugation of \(K(\sqrt2)/K\) negates their \(z\)-values, so each such value is in \(\sqrt2\,K^\times\). This puts all three \(v/u\) values in the same squareclass \(2c\) over \(K\). But the actual values at \(1,i,1+i\) are \(1,-1,-i\), which do not lie in one squareclass. This excludes the genus-zero case. The genus-one case is not excluded: \(P-Q\) may represent a nontrivial 2-torsion class.

## 4. Remaining counts

| Genus | BBBB | ABBB | CBBB | Total |
| --- | ---: | ---: | ---: | ---: |
| 0 | 4 | 5 | 0 | 9 |
| 1 | 10 | 6 | 2 | 18 |
| **Total** | **14** | **11** | **2** | **27** |

The common-pole lemma concerns \(K\)-rational poles, not all poles over \(\bar K\). The arguments leave the other profiles and the global problem open.
