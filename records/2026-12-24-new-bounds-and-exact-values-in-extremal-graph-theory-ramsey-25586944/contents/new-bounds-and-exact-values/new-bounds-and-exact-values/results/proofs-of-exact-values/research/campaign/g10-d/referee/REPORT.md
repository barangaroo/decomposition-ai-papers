# Referee report: g10-d, tree cubes for ex(21,n; {C4,C6,C8})

**Verdict.** No soundness error found. ex(21,24) <= 60 is accepted, given the already published V-ledger values it cites.
(21,25) and (21,27) were still being solved at review time. Their cube lists are complete, but the cells are not certified yet.

## Proof review
| item | result |
|---|---|
| Tree fact | OK. Extra D3-D4 edges or a second neighbour close a cycle of length <= 8. Connectedness is not needed |
| D, minimum degrees, edge sum | OK. G has exactly E edges |
| B (rows, columns) | OK: (R+C-1)+(m-R)+U, and the mirror image |
| D2 | OK: edges meeting S = R+C-1 with S = R rows, deg v columns |
| DE | OK: (C(j)-1+deg j)+(R(v)-1+deg v)-(deg v+deg j-1) = R(v)+C(j)-1 |
| D4 | OK: every D4 row has exactly one edge into D3 |
| M | **Gap in text and code, harmless here.** See F1 |
| S, P, X, F, one-step D | OK. The (19,22)<=54 behind X is in `aux_certified.csv` |
| Root choice | OK. The bound for C(a) counts r_a + (d0-1) + siblings + D4 rows, all distinct in the tree |
| Degree cap 12 | OK for n = 24, 25, 27 with minimum degrees 2,2 (column: R >= 26 > 21. Row: C >= 26, too large or B fails). `levels.cpp` uses no cap and gets the same lists |
| Symmetry breaking | OK. The root is fixed. Only outside rows within a class and outside columns are permuted, and all other clauses are invariant. The row-major maximum satisfies both orders. Sorting D2 rows by degree agrees with the order used by `parse` |

`enum.cpp`: `recRow` (A+2+(rmin-1)(cmin-1) > m), `recCol` (R >= e+x, C >= rmin+..., size), `recRoot` (B, size, D, D4, root choice), `join`/`single` and the
cap test were checked for off-by-one errors: OK. Orientation of U: always read through (min,max), and `treeenc` swaps the arguments for columns correctly.

`treeenc.py`: tree constants, totalizers (including truncation at the cap and constant folding), C4/C6/C8 clauses on both sides, minimum degrees, cap, edge sum, E counts, t3,
`att`, B, D2, DE, `d4`, root maximality, block order, lex and fixed degrees: OK. Unary lists are cut at 13 only for degrees, and degree >= 13 is forbidden.

`cell.py`: `parse` sorts (degree, leaves) decreasingly, and the CNF labels blocks, D3 columns and D4 rows in that same order: OK. If the tree does not fit, `encode` returns None or
raises, so the run aborts and no row is marked verified. `pipe.py`: `s VERIFIED UNSAT` needs CaDiCaL exit 20, checker exit 0, no pump error and that exact last line, on the
file whose sha256 was taken just before: OK.

## Findings
- **F1 (missing check).** README M and `enum.cpp` check only U(a,b) >= U(a-1,b). The column form of B, the threshold clauses of D2 for rows and the column cap test need the strict
  U(a,b) >= U(a-1,b)+1. `bounds_check.py` verifies the strict form for 1<=a<=21, 1<=b<=n in the tables for n = 24, 25, 27, so no result changes. Add it to `enum.cpp` and to the text.
- **F2 (bookkeeping).** `finish.py` does not compare stored CNF hashes with the U table it uses. (21,27) is being run with a provisional ledger that assumes (21,25) <= 61. It counts only
  after (21,25) is certified and all its CNF hashes are regenerated from the final ledger (`recheck.py` without the sample argument, or `hashes.py`).
- **F3.** An exported `NOCAP` variable turns the failed cap test into a warning, and `cell.py` / `finish.py` do not clear it. It had no effect on the lists here.
- **F4 (documentation).** At review time the README still had STATUS and VALIDATION placeholders and `U_provenance.txt` was missing.

## Bounds
`bounds_check.py` computes its own closure of the elementary rules over the ledgers. No U entry is below it (no unjustified bound), and no sentinel 999 lies in range.
The V entries were taken from the ledgers as given. Their proofs were not re-run.

## Cover comparison (`levels.cpp`, `compare.py`; unordered rooted trees)
| cell, E | U table | my trees | their cubes | missing | extra |
|---|---|---|---|---|---|
| (21,24), 61 | small_certified | 703 | 703 (`cubes_21_24.csv`) | 0 | 0 |
| (21,25), 62 | + (21,24)<=60 | 8880 | 8880 (enum output) | 0 | 0 |
| (21,27), 65 | + (21,24)<=60, (21,25)<=61 **assumed** | 8249 | 8249 (enum output) | 0 | 0 |

`levels.cpp` works level by level with exact R and C after the D2 level, its own subset DP and no degree cap. It uses the same necessary conditions as the README, and the same U files
from `bounds.py`, so it tests the enumeration, not the lemmas. The lemmas are tested by hand above and by the next check.

## Extra checks
- `hashes.py`: all 703 CNFs of (21,24) regenerated, 703 hashes equal. Every 70th cube (11) solved again: all `s VERIFIED UNSAT`, with equal proof hashes.
- `models.py`: all graphs with E = ex edges (own generator, no SAT, no lemmas) against all models of all cube CNFs, with options '', 'nolow' and 'att,d4'. Cells (8,10,20), (9,9,20), (9,10,21),
  (10,9,21), (10,10,23), (11,12,27), (12,11,27), (10,12,25): the isomorphism classes agree in all 24 runs, none lost, none extra, no illegal model.
  Not tested: (10,11), (11,11) (cut by a time limit), and I stopped the job before (12,13), (13,12), (11,13), (10,14), (14,10), (10,15), (12,12), (14,15) and (13,16) finished.

## How to run (in this folder, W = a scratch directory)
```
g++ -O2 -std=c++17 levels.cpp -o W/levels
(cd .. && python3 bounds.py W/U.txt small_certified.csv certified.csv)     # for (21,24): small_certified.csv only
W/levels 21 25 62 2 2 W/U.txt > W/t.txt                                    # m n E rowmin colmin U ; minimum degrees must be >= 2
python3 compare.py W/t.txt ../cubes_21_25.csv                              # exit 1 if a tree is missing; needs the finished csv, or the saved output of enum ... p
python3 bounds_check.py 21 25 62 W/U.txt ../small_certified.csv ../certified.csv
python3 hashes.py 21 25 61 W 0 ../small_certified.csv ../certified.csv
```
The ledgers must not contain the cell itself or a later one. For (21,27) use E = 65 and a `certified.csv` that already has (21,25). Without it colmin is 0 and the cell cannot be run.
