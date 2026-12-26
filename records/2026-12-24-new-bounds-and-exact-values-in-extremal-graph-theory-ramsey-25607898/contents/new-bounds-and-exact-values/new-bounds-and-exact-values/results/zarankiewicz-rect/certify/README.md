# Certified SAT upper bounds for z(m,n;2,2)

Goal: replace the conditional upper bound "ex(m,n) <= E(m+n)-1" (which rests on
Afzaly–McKay's unrefereed completeness claim for their b4 lists) by an
unconditional proof: an m x n C4-free 0/1 matrix with ex+1 ones does not exist,
shown by CaDiCaL 3.1.1 with an LRAT proof checked by cake_lpr (formally
verified checker, CakeML).

Results are in `../certified_upper.csv`
(`m,n,ex,cnf_sha,proof_sha,proof_bytes,cake_lpr_verdict,solve_seconds`).
Each row means: the CNF produced by `python3 encode.py m n ex+1 out.cnf`
(defaults: `--symm dlex --card totalizer`, python-sat 1.9.dev27; the CNF is
byte-reproducible, compare the sha256) is UNSAT, and cake_lpr printed
`s VERIFIED UNSAT` on the LRAT proof whose sha256 is listed. Proof files were
deleted after checking (disk), so to re-check, regenerate the CNF, re-run
`cadical --lrat --binary=false` and check; the proof hash should match since
CaDiCaL is deterministic (verified once: the 10x10 proof hash was reproduced
exactly in a second run).
Timeouts and cells not attempted are in `timeouts.csv`.

## Encoding (`encode.py`, stdlib + pysat only)

* `x[i][j] = i*N+j+1`, i < M rows, j < N columns.
* C4: for every pair of rows and pair of columns, clause `(-x[i1][j1] -x[i1][j2] -x[i2][j1] -x[i2][j2])`.
* Cardinality: `sum x >= K` with pysat `CardEnc.atleast(..., EncType.totalizer)`.
* Symmetry breaking ("dlex"): row i >=lex row i+1 for all i AND column j >=lex
  column j+1 for all j (index 0 most significant). Encoded with prefix-equality
  auxiliaries e_k: `e_k -> (a_k or -b_k)`, `e_k & -a_k -> e_{k+1}`,
  `e_k & b_k -> e_{k+1}` (e_0 = true). Any pair a >=lex b satisfies these with
  e_k := [a,b agree on the first k positions], so the clauses exclude only
  matrices that are not doubly lex-ordered.

### Why doubly-lexical symmetry breaking is sound

Permuting rows/columns preserves both C4-freeness and the number of ones, so it
suffices that every 0/1 matrix A has a row/column permutation whose rows and
columns are both lex non-increasing. Take, among all matrices obtained from A by
row and column permutations (finitely many), one whose row-major reading
(row 0, then row 1, ...) is lexicographically largest. If some row i were
<lex row i+1, swapping them strictly increases the row-major string (rows
before i are unchanged, and row i gets bigger). If some column j were <lex
column j+1, let k be the first row where they differ (so A[k][j]=0,
A[k][j+1]=1); swapping the columns leaves rows 0..k-1 unchanged (they agree in
columns j, j+1) and makes row k bigger, so the row-major string strictly
increases. Both contradict maximality. (This is the standard argument for
doubly lexical orderings, cf. Lubiw 1987.)

## Validation of the encoder

1. Tiny cells vs independent brute force (`brute.py`, row-bitmask DFS, no SAT):
   z(4,4)=9, z(4,5)=10, z(5,5)=12, z(5,6)=14, z(6,6)=16 (classical, Guy).
   Encoder: SAT at the value, UNSAT at value+1 (LRAT checked) for all five;
   also z(7,7)=21: SAT at 21, UNSAT at 22.
2. SAT at ex for 8x9, 9x9, 10x10, 11x12, 12x12, 12x13; each model passes the
   independent checker `checkmodel.py` (edge count, no two rows sharing two columns).
3. For the 5 new cells and 12x13, 13x13 the explicit certificate graph in
   `../certs/` was decoded independently (`embed.py`: graph6 decode, 2-colouring,
   C4 check, edge count), put into doubly-lexical form by alternate row/column
   sorting, and fixed by unit clauses in the CNF at K=ex: SAT in every case. So
   the dlex constraints do not cut off the known extremal graphs.

## Runs

* `run.py`: encode, solve with proof on disk, cake_lpr, record hashes, delete proof.
* `stream.sh`: same but the LRAT proof is streamed through a FIFO into cake_lpr
  (tee into sha256sum / wc -c), so multi-GB proofs never touch the disk. Solver
  and checker are pinned to one CPU (`taskset`), so `solve_seconds` for these
  rows (13x13 and later) is wall time shared with the checker.
* `driver.sh`: the attempt on the five new cells, 40 min each, within the 3.5 h budget.

Calibration rows in `certified_upper.csv` (8x9 ... 13x13) are cells whose values
are already published; they are listed to show the pipeline and its scaling
(roughly x2-x4 solve time per unit of m+n). At that rate the new cells
23x25 ... 27x29 are far out of reach of this plain encoding.
