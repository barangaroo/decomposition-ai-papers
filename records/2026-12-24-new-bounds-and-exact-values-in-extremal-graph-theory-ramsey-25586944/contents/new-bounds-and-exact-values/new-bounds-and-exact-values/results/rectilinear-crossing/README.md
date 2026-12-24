# Rectilinear crossing number of K_n: new upper bound cr̄(K_67) ≤ 283224

## The problem

The rectilinear crossing number cr̄(K_n) is the least number of edge crossings in a drawing of the
complete graph K_n with straight-line edges. It equals the least number of convex quadrilaterals
(4-subsets in convex position) over all sets of n points in general position, so it is tied to
Sylvester's four-point problem and to k-edges and halving lines. It is OEIS A014540. Exact values
are known only for small n (n ≤ 27 and n = 30). For larger n, the best upper bounds come from
explicit point sets, and these are tracked in Aichholzer's rectilinear crossing tables, in
leapsinbounds.org (daniel-munro/leaps-in-bounds, constant `rectilinear-crossing-n`), in
rhyschappell/rcn-records and, most recently, in table "newRCN" of arXiv:2612.20719
(Choi, Lidický, Kim, Joo). Better point sets for single n also matter for the asymptotic constant
lim cr̄(K_n)/C(n,4) ≈ 0.380, because some upper-bound constructions for the constant start from good
sets for a fixed n and replicate them.

## Results

Classification: **NEW-STRONG** means strictly below every published value we found, with a public
certificate that we checked. **NOT-NEW** means it only equals a published value.

| n | value (this package) | previous best | source of previous best | classification |
|---|---|---|---|---|
| 67 | **283224** | 283234 | arXiv:2612.20719, table newRCN (also leapsinbounds.org 283236; rcn-records 283238) | **NEW-STRONG** (10 below the paper, 12 below leapsinbounds) |

Certificate: `certificates/rectilinear-crossing-67-upper-283224.yml`. The same points are in
`points/rcn67_283224.txt` (one `x y` integer pair per line). Integer coordinates, |coord| ≤ 2.71·10^12.

Before this result, the same project found a 283232 set (`research/seeds/rcn/final/rcn67_283232.txt`
in this repo, 2026-12-22). It was never published outside this repo, so it is not counted as "previous best".

### Ties only. NOT-NEW, but the certificates are independent and public

These sets **equal** the values in arXiv:2612.20719 table newRCN. They are **not** records. We include
them because, as far as we could find, the paper's point sets are not public. Here are public, checked
point sets that attain these values.

| n | value | previous best | source of previous best | classification |
|---|---|---|---|---|
| 46 | 59457 | 59457 | arXiv:2612.20719 (leapsinbounds 59459) | NOT-NEW, independent certificate |
| 48 | 71007 | 71007 | arXiv:2612.20719 (leapsinbounds 71008) | NOT-NEW, independent certificate |
| 50 | 84215 | 84215 | arXiv:2612.20719 (leapsinbounds 84216) | NOT-NEW, independent certificate |

Files: `points/rcn46_59457.txt`, `points/rcn48_71007.txt`, `points/rcn50_84215.txt`.

## Method

Simulated annealing over integer point sets. One move takes a single point and slides it along a
line. For every cell of the line arrangement on that line, the crossing count is updated exactly
from the identity cr = (Σ over pairs (a − b)² − 3·C(n,3)) / 4, where a and b count the points on
either side of the line through the pair. Orientation tests use 128-bit integers, and every accepted
move is recounted exactly in O(n²). Seeds came from leapsinbounds certificates. For n = 67 the chain
was 68-point record (301043) minus its best point → 283232 → 283230 → 283224 (search code in this repo:
`research/seeds/rcn/src/sa3.cpp`). The sweep covered n = 44..87 (5 minutes each, plus longer runs on
selected n) on 4 cores, about 2.75 h of wall time. No other n went below its record.

## How to verify

```
python3 check_rcn.py certificates/*.yml points/*.txt
```

`check_rcn.py` was written fresh for this package. It uses the Python standard library only and exact
Python integers, and it takes about a second. It checks:

1. **General position.** No duplicate points and no 3 collinear points (all C(n,3) orientation
   determinants are nonzero).
2. **Main count, O(n⁴).** It visits all C(n,4) 4-subsets. For a,b,c,d with A=det(bcd), B=det(acd),
   C=det(abd), D=det(abc), the vector (A,−B,C,−D) is the affine dependence of the 4 points, and its
   sign split is the Radon partition. The 4-set is convex iff the split is 2+2, that is, iff A·B·C·D > 0.
3. **Independent cross-check, O(n³).** convex = C(n,4) − Σ_p #(triangles containing p). For each p,
   it counts the triangles that lie in an open half-plane through p, using an exact angular sort
   around p and a rotating half-turn window.
4. For `.yml` certificates, it checks that `constant`, `bound: upper` and `value` match the recount.
   The exit status is non-zero on any mismatch.

On 330 random point sets (n = 4..14, coordinates up to 10^15), the checker was tested against a
brute-force convex-hull count. It agreed on all of them and rejected collinear, duplicate and
wrong-value inputs. Output for the certificates in this package is in `CHECK_OUTPUT.txt`. All five
files pass, and both counting methods agree.

## Caveats

- This is an upper bound only. Nothing is claimed about optimality, and the gap to the lower bounds
  for n = 67 is not addressed here.
- The improvement is small: 10 crossings, or 0.0035%. It comes from a heuristic search. It does not
  change the known asymptotic constant.
- arXiv:2612.20719 is a very recent e-print, and its table values are taken from the e-print source.
  We could not check its point sets because they do not appear to be public. If unpublished sets below
  283224 exist elsewhere, we have not seen them.
- The prior-art survey (leapsinbounds certificates and literature CSV, Aichholzer's table via
  rcn-records, the arXiv e-print) was done on 2026-12-22. A second agent re-parsed it independently
  and found no discrepancies. Other sources may exist that we did not find.

## Credit and competing claims

- Earlier record point sets and tables: O. Aichholzer and coauthors (rectilinear crossing tables);
  B. Ábrego, S. Fernández-Merchant and coauthors (exact values and constructions); the
  leapsinbounds.org project (daniel-munro/leaps-in-bounds); and rhyschappell/rcn-records (GitHub).
  Their certificates were used as search seeds.
- Competing recent work: arXiv:2612.20719 (Choi, Lidický, Kim, Joo), table newRCN. It improves many
  n in the range 46–87. Its value 283234 for n = 67 was the best published value we found. Its values
  for n = 46, 48 and 50 are tied above, not beaten.
- This result was found and checked by Claude Code (an AI agent) in this repo. The original run logs are
  on branch `claude/sweep-rcn` under `research/results/rcn/`.
