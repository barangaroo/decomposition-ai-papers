# Referee report: size-2 columns (PROOF2.md, enc42.py, run42.py, check42.py, test42.py)

**Verdict: no unsound constraint and no missing root type found in the extension.** Only the differences from enc4 were reviewed; the source of the pair list (zar's LP) is not covered.

## By hand
- Types: a point has d-1 further lines, 3f + h + 2(d-1-f-h) = 2(d-1)+f-h further points, distinct as in Lemma 1 (its argument does not use line sizes). h <= min(d-1-f, z), sum h <= z are necessary. Correct.
- Lemma 2: only degrees and size-4 lines occur; smin is unchanged. Correct.
- H: every size-2 line on a root point is a ball line, so exactly NH = z - sum h lie outside the ball, on non-root points. The third-point clause is dropped only for size-2 ball lines and released by H elsewhere.
  H[u,v] -> joined and no third point. H is thereby false on ball lines (the root point is a third point), inside a root group (not joined), and on X-lines (two third points). All three are true in G.
- Degrees: joined - X-lines + H-lines = 2 deg + (1, 0, -1), so the constant is right for ball lines of size 4, 3, 2 and for outer points.
- Ball: one-point blocks come last; only equal sizes are swapped; generators stay involutions. The lex string contains neither H nor X; both are functions of the graph (X up to names).

## Tests (own code)
| test | result |
|---|---|
| `z0.py`: z=0 against enc4 | type and root lists equal for 60 pairs; `build` returns the identical clause list for 113 types |
| `exh42.cpp`: exhaustive search without SAT, z<=3, all types with M=17..20 (85 of 91 finished) and z<=1, M=21 (8 of 10) | `truth42.txt` |
| `compare42.py`, M=17,18 and part of 19, all (R,y,z) in a box | 448 runs, 43 realisable: 0 mismatches |
| `compare42.py`, M=19,20, all realisable, 15% of the others (overlaps the row above at M=19) | 426 runs, 169 realisable: 0 mismatches |
| `compare42.py`, M=21, z<=1, whole box | 98 runs, 32 realisable: 0 mismatches |
| `planted42.py`: 40 published, 42 W(3), 18 GQ(4,2) graphs with 1 to 6 size-2 columns | 220/220 planted SAT (99 with h>0, 191 with NH>0); types in `types`, one in `roots`; generators ok |
| the same with z wrong by one | 110/110 UNSAT |
| `audit42.py`: `types` = own brute force, `roots` complete | 12 random (R,y,z) |

No run timed out. The unfinished types are those with small load and spare outer points.

## Pair 4^11 3^13, y=6, z=1
Own count of root types: 47 of 73, equal to `enc42.roots`; smin = 4. When checked, 26 of 47 rows were finished, all verified, all 26 CNF hashes reproduced. **The pair is still open: 21 types are missing.**
- Refuted by exhaustive search without SAT (`exh42_24.log`), 8 types: 4.1.1 3.2.0 3.0.0 3.0.0; 4.2.1 3.1.0 3.0.0 3.0.0; 4.3.0 3.0.1 3.0.0 3.0.0; 4.2.0 3.0.0 3.0.0 3.0.0 (the size-2 line is outside the ball);
  4.2.0 3.1.0 3.0.1 3.0.0; 4.1.0 3.1.0 3.1.0 3.0.1; 4.1.0 3.2.0 3.0.1 3.0.0; 4.2.0 3.0.1 3.0.0 3.0.0.
- 4.3.0 3.0.1 3.0.0 3.0.0 and 4.2.0 3.1.0 3.0.1 3.0.0 also with the line-variable model (`indep42.py`). That model timed out (250 s) on 4.1.1 3.2.0 3.0.0 3.0.0 and 4.2.1 3.1.0 3.0.0 3.0.0. It is SAT on 36 realisable small cases (`indep42_controls.log`).
- The other 39 types were not re-refuted independently.

## Runner and checker
The differences are the z argument, names d.f.h, the file prefix and the FIRST order. No new path to 's VERIFIED UNSAT'. A realisable case gives SAT, a short limit TIMEOUT, a known type VERIFIED. check42 correctly reports OPEN 26/47.

## Issues
1. Low (as in run4): resumed runs trust old rows without comparing cnf_sha; use `check42.py --hash` for the final count.
2. Cosmetic: the docstring of run42.py still says "usage: run4.py".
3. Cosmetic: PROOF2.md could say that H is forced false on ball lines, inside a root group and on X-lines, and that this holds in G.
