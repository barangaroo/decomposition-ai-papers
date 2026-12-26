# f(101) = R(C4, K_{1,101}) = 112 (Erdős #552)

**Status (23 Dec 2026): proved. No earlier source found by two separate searches, but see "Novelty".**

f(n) is the least N such that every graph on N vertices has a C4 or its complement has a K_{1,n}. So f(n) > N exactly when some C4-free graph on
N vertices has minimum degree >= N - n.

**Lower bound, f(101) >= 112.** `witness_N111_delta10.txt`: a C4-free graph on 111 vertices with minimum degree 10 (579 edges), the
polarity graph ER_11 minus the 22 points in `deleted_points.txt`, found by SAT. `check.py` checks it from the edge list alone;
`rebuild_from_polarity.py deleted_points.txt` rebuilds it from PG(2,11) (the form x0y2+x2y0-2x1y1).

**Upper bound, f(101) <= 112.** This is the case l = 10 of Parsons' theorem f(l^2+1) <= l^2+l+2. A direct proof:
suppose G is C4-free on 112 vertices with minimum degree >= 11.
1. Let v have degree D. Each neighbour of v has at most one neighbour inside N(v), so N(v) spans at most floor(D/2) edges, and the other
   neighbours of the neighbours are distinct. So 112 >= 1 + D + 10D - 2 floor(D/2). For D >= 12 the right side is at least 121. So G is 11-regular,
   and for D = 11 the right side is exactly 112: every N(v) spans exactly 5 edges and every vertex is within distance 2 of v.
2. So each v has exactly one neighbour with which it shares no neighbour. These edges form a perfect matching with matrix M.
   Every other pair of vertices has exactly one common neighbour. With A the adjacency matrix, A^2 = J + 10 I - M.
3. A commutes with J and with A^2, so with M. On the space orthogonal to the all-ones vector, M has eigenvalues 1 and -1, and A^2 = 10 - M there, so A has
   eigenvalues +-3 or +-sqrt(11). The trace of A is 0 = 11 + 3a + b sqrt(11) with integers a, b. So b = 0 and 3 divides 11, a contradiction.

**Novelty.** The upper half is old (Parsons). Only the graph is ours. Zhang-Chen-Cheng and others prove f((q-1)^2+1) = q^2-q+2 for even q only; for odd q the
values f(17), f(65) are Parsons' and f(37)=44 is Boza's. Searched without a hit: Zenodo, arXiv, GitHub (code and repositories, with each
author's sibling repositories), Boza v1 and v2, Kawane, Yu, lnv-louis, Waddle (zach7036), JuliBD, juanfran, derekblair, erdosproblems.com 552 and 85.
**Method.** Not ours: Z. Waddle (github.com/zach7036/ramsey-c4-stars-102-103, Aug 2026) published the same integer program on ER_11 with 21 and 20 deleted
vertices, for n = 102 and 103. The graph here is the next case, 22 deleted vertices. Last search for earlier sources: `PRIOR_ART.md` (23 Dec 2026, none found).
Theorems 6 and 7 of Zhang-Chen-Cheng 2017 were read in a public transcription, not in the original; neither covers n = 101. Many groups are active on this
problem and the witness takes seconds to find, so look once more on the day of any public claim.

It does not follow from the published f(102) witness: no vertex can be deleted from that graph while keeping minimum degree 10 (checked by the reviewer).
