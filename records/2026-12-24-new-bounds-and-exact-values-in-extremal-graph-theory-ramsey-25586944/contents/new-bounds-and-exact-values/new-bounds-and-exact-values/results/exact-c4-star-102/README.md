# Exact value: R(C4, K_{1,102}) = 113

**Classification: NOT NEW (found earlier by others; independent witness).** Added 23 December 2026, after
the final search for earlier work: the value 113 was stated first in the GitHub repository zach7036/ramsey-c4-stars-102-103 (Z. Waddle,
research draft of 7 August 2026, created 8 August 2026; it also states R(C4,K1,103) = 114), with an induced
subgraph of ER(11) and the parity argument, and again in lnv-louis/math
(`programs/erdos552/values/STAR_VALUES.md`, commit 7252a73, 8 December 2026) with a 10-regular witness, and the upper bound f(102) <= 113 is Proposition 12 of L. Boza, arXiv:2409.12770v1
(September 2024; dropped in v2). Our witness below is an independent one (it is not regular). The notes
below were written before these sources were found; where they say "new", read "independent".

This is the quadrilateral-versus-star Ramsey number f(n) = R(C4, K_{1,n}). Erdős Problem #552 asks
about its behaviour, and the Radziszowski survey DS1, Table IVa, lists small values. By the
complement correspondence, f(n) > N exactly when some C4-free graph on N vertices has minimum
degree at least N - n.

| half | statement | status | depends on |
|---|---|---|---|
| lower | f(102) >= 113 | independent witness (first stated in zach7036/ramsey-c4-stars-102-103, 7 Aug 2026), checked by `check.py` | nothing (exact integer check) |
| upper | f(102) <= 113 | known: Boza, arXiv:2409.12770v1, Prop. 12 (2024); also Kawane, Zenodo 10.5281/zenodo.24944411 (Dec 2026), Thm 2 (m ≡ 4 mod 6); also immediate by parity | elementary argument below |

## Lower bound (independent witness)

`witness_N112_delta10.txt` is an edge list with header `112 585`. It is the Erdős–Rényi polarity
graph ER_11 (133 vertices) with 21 vertices deleted. The deletion set was found by SAT, with the
search set up so that every remaining vertex keeps degree at least 10. The result is C4-free, with
minimum degree 10 and maximum common-neighbour count 1. So its complement has no K_{1,102}, and
R(C4, K_{1,102}) >= 113.

Verify: `python3 check.py` (standard library only, a few seconds). `python3 stress.py` recomputes the
witness independently, checks that `er11_embedding.txt` places its 112 vertices on points of PG(2,11) so that
adjacency is exactly orthogonality mod 11 (so it is ER_11 minus 21 points; the embedding was recovered on
23 December 2026 by an induced-subgraph search, as the deletion set had not been recorded), and checks that
check.py rejects 8 corrupted witnesses and refuses `python -O`.

## Upper bound (known, elementary)

Let G be a C4-free graph on 113 vertices with minimum degree at least 11, and let v have degree D.
The private second neighbourhoods of v's neighbours are pairwise disjoint, and each neighbour has
at most one neighbour inside N(v). So 113 >= 1 + D + 10D - 2·floor(D/2). If D >= 12 this gives
113 >= 121, a contradiction, so G is 11-regular. But then the degree sum 113·11 is odd, which is
impossible. Hence f(102) <= 113. The same argument covers every even m >= 4 in f(m²+2) <= m²+m+3; Yi Yu (Zenodo 24722916) gives the parity
remark for a family with d >= 14. Kawane states the m ≡ 4 (mod 6) case, which includes m = 10.

## Prior-art check (2026-12-22)

No source we found states f(102) >= 113 or f(102) = 113:

- **DS1 rev. 18:** Table IVa goes only to n ≤ 41.
- **Boza, arXiv:2409.12770v2:** tables stop at n ≤ 82.
- **Zhang–Chen–Cheng, DM 2017 and FFA 2017:** their odd-q results, per the authors' 2025 survey, reach
  n = 104, 106, 108 and n = 115–120 for q = 11, but not 102.
- **Parsons 1976:** does not reach 102.
- **Wu–Sun–Zhang–Radziszowski 2015:** small n only, per the survey summaries.
- **Kawane (Zenodo, Dec 2026):** gives lower bounds only for q = 2^a.
- **Yi Yu's Zenodo notes:** upper bounds only.
- **Other Zenodo records:** papers on n = 39, 42, 46 and 52, none at 102.
- **zach7036/c4-star-ramsey:** covers f(39) and f(51) only.
- **Others:** ramseygraphs.org, erdosproblems.com/552 and OEIS A006672 (terms to n = 38) have nothing at 102.

Caveats: the Zhang–Chen–Cheng and Wu–Sun–Zhang–Radziszowski papers were not read in full, because
ScienceDirect blocked them. Their theorem ranges were taken from the authors' 2025 survey. Very
recent unindexed preprints cannot be ruled out.

## Credit

The deletion set was found by a SAT search for 21 vertices of ER_11 whose removal leaves minimum degree
at least 10. The same search reproduces the known values f(18) = 23, f(38) = 45 and f(66) = 75, which serves
as calibration. The witness was checked by two separate programs written independently of the search
(`check.py` and `stress.py`).
