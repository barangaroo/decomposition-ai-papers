# Thread g8-b: row m = 15 of ex(m,n;{C4,C6}), 15 <= n <= 21

| cell | value | upper bound |
|---|---|---|
| (15,16) | 46 | 174 column types, all `s VERIFIED UNSAT` (re-certifies the existing ledger row) |
| (15,17) | 47 | 134 column types, all `s VERIFIED UNSAT`; also a hand proof below |
| **(15,18)** | **48** | 101 column types, all `s VERIFIED UNSAT` |
| **(15,19)** | **50** | deletion from (15,18): 51 edges have a column of degree <= 2, leaving >= 49 edges on (15,18) |
| **(15,20)** | **52** | deletion from (15,19): 53 edges have a column of degree <= 2, leaving >= 51 edges on (15,19) |
| (15,21) | 53 | 77 column types, all `s VERIFIED UNSAT`. New exact value; not in `exact_table.csv` |

(14,15) <= 42 and (15,15) <= 45 follow by deletion from the ledger row (13,15) <= 39.
Consequence for thread g8-c (their cells, not claimed here): one more deletion step from (15,21) <= 53 gives
ex(15,22) <= 55 and then ex(15,23) <= 57 (56 and 58 edges both have a column of degree <= 2).

## Method: split by the exact column-degree sequence
To refute e edges on (m,n), delete edges until exactly e remain. Every column then has degree >= colmin = e - U, where
U is a certified bound on ex(m,n-1). Sort the columns by degree. The degree sequence is one of finitely many non-increasing sequences
with entries in [colmin,m] and sum e. `run_types.py` enumerates **all** of them, with no hand pruning, and refutes each with its own CNF.
So the cover is a list of integer partitions; `audit.py` re-enumerates it with a different algorithm.
No row-degree bound is used, so nothing here depends on the m=14 cells beyond (14,15).

The CNF (`encode_type.py`) differs from the earlier encoder in three ways, and the whole of (15,18) takes 18 s where it timed out before:
exact column degrees replace the global `sum x >= e` totalizer; C6 is encoded through "rows a,b share a column" variables,
with about 20k clauses instead of millions; the lex ordering of columns is kept within each equal-degree class. The docstring proves
exactness and the soundness of the symmetry breaking.

## Hand proof that ex(15,17) <= 47 (given ex(15,16) <= 46 and ex(13,15) <= 39)
Suppose 15 points (rows) and 17 blocks (columns) have exactly 48 incidences and girth >= 8.
1. *Block sizes.* Each block has size >= 48-46 = 2. With a blocks of size 2, 48 >= 2a+3(17-a), so a >= 3. If a >= 4, deleting
   four of them leaves 13 blocks with 40 > 39 incidences. So a = 3, and the other 14 blocks have 42 incidences and size >= 3: all are triples.
2. *Distance-3 count.* Let point i lie in t_i triples and s_i pairs, so sum t_i = 42 and sum s_i = 6. For a triple w, the other points of
   the other blocks through the points of w are pairwise distinct and outside w (girth >= 8), so
   sum_{i in w} (2(t_i-1)+s_i) <= 12. Summing over the 14 triples: **2 sum t_i^2 + sum t_i s_i <= 252**.
3. *Contradiction.* Let T = sum t_i^2, which is even, and P = sum t_i s_i <= 252-2T. The deviations d_i = t_i-3 have sum -3 and
   sum of squares T-117. P is also the sum of t_u+t_v over the three pairs {u,v}, and two pairs never coincide (C4).
   - T = 120: t = (3^12,2^3), P <= 12. Since t_i >= 2 and sum s_i = 6, every pair joins two points with t = 2. There are three such points, so the
     three pairs form a triangle, which is a C6.
   - T = 122: P <= 8, and t = (3^13,2,1) or (4,3^10,2^4). In the first case at most one pair has t_u+t_v = 3 and the others have >= 4, so P >= 11.
     In the second P >= 12.
   - T = 124: P <= 4. The squares sum to 7, so no t_i is 0, and P >= 6.
   - T = 126: P <= 0, so both ends of every pair have t = 0. The squares sum to 9, so at most one point has t = 0.
   - T >= 128: P < 0.
   (T = 120 is the least possible value.) QED

## Files
- `certified.csv`: one row per cell. For a cell proved by types, `cnf_sha` is the sha256 of its `types_*.csv`, and `proof_sha` is `per-type`;
  that file holds the CNF sha256, proof sha256, proof bytes, verdict and seconds of every type. `proof_bytes` and `seconds` are totals.
- `deps.csv`: every bound used and where it is verified.
- `types_15_n_e.csv`: per-type ledger. Regenerate a CNF with `encode_type.py 15 n TYPE out.cnf`.
- `run_types.py 15 n e colmin`: solver + `cake_lpr` driver. The proof goes through FIFOs and is hashed on the way.
- `validate.py`, `validation_log.txt`, `validation_m15_log.txt`: brute force on 8 small shapes agrees with the CNF for every column type, with and
  without symmetry breaking and with rowmin 0, 1 and 2 (3144 CNFs). All 47 table witnesses with n <= 16 and the m=15 witnesses with n <= 20 are SAT at their own
  type in both orientations, and each model is re-checked by BFS.
- `audit.py`, `audit_log.txt`: re-derives the cover, every CNF hash, every colmin and deletion step, and checks the lower-bound graphs.
- `SCALING.md`, `plan.py`, `plan_*.txt`, `types_16_16_48.csv`: benchmark and planner for larger cells (no cells claimed).
- `REFEREE.md`: report of the separate referee agent.
