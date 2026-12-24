# Certified upper bounds (no reliance on Afzaly–McKay completeness)

The "new" rows of `../exact_table.csv` get their upper bound ex(m,n) ≤ E(N) − 1 from
Afzaly–McKay's claim that their list of extremal graphs on N = m+n vertices is complete.
This directory replaces that step with a checked SAT proof: the CNF "there is an m × n
bipartite graph with no C4 and no C6 and at least ex+1 edges" is unsatisfiable, and
CaDiCaL's LRAT proof of this was accepted by `cake_lpr`, a formally verified (CakeML)
LRAT checker. With the explicit lower-bound graphs in `../certs/`, each row listed in
`../certified_upper.csv` is an unconditional exact value.

## Files

- `encode.py`: the standalone encoder (stdlib + pysat). Variables x(i,j) = i·n + j + 1.
  - C4 clauses: one per 2 rows × 2 columns.
  - C6 clauses: one per 3 rows × ordered triple of distinct columns. That is each of the
    6 Hamiltonian cycles of every K_{3,3} once.
  - `sum x ≥ k`: a pysat `CardEnc.atleast` totalizer.
  - Symmetry breaking: rows lexicographically non-increasing, and columns
    lexicographically non-increasing too (double-lex). The docstring proves this is
    sound. Read the matrix row-major as a binary number. Swapping two out-of-order rows,
    or two out-of-order columns, strictly increases that number. So repeated swaps stop,
    and they stop at a doubly-lex-ordered matrix in the same isomorphism class
    (Lubiw 1987; Flener et al. 2002).
- `run_cell.py`: encodes one cell and solves it with
  `cadical -q --lrat --binary=false`.
  - SAT: the model is checked by `check_model.py`.
  - UNSAT: the LRAT proof is checked by `cake_lpr`.
  - With `--stream`, the proof never touches the disk. CaDiCaL writes it to a FIFO.
    A pump thread computes the sha256 and byte count and feeds the same bytes to
    `cake_lpr` through a second FIFO. This mode was needed because the text proofs
    reach several GB and free disk was about 8 GB. It gives the same sha256 as file
    mode (tested on (6,12), k=22).
- `run_all.py`: the driver.
  - Takes the new rows in order of increasing m+n and runs 2 cells in parallel.
  - For each cell it first runs a SAT check at k = ex (no proof, 120 s limit), then
    the proof run at k = ex+1 (20 min limit).
  - It writes every run to `runs.jsonl`. Cells that cake_lpr verified go to
    `../certified_upper.csv`.
- `check_model.py`: independent BFS girth checker for solver models (stdlib only).
- `brute.py`: exhaustive branch-and-bound for tiny cells. It uses no SAT and no
  symmetry breaking.
- `validation.txt`: the encoder validation log.

## Validation of the encoder

(a) **At k = ex the CNF is SAT.** For every new cell that was attempted, the model passed
`check_model.py`: girth 8 and ≥ ex edges. These runs are the `sat_at_ex` lines in
`runs.jsonl`.

(b) **Small cells with unconditional values.** `brute.py` gives ex(4,4)=8, ex(4,5)=9,
ex(5,5)=10 and ex(5,6)=12. For each, the encoder is SAT at the value and UNSAT at
value+1, and every UNSAT proof was accepted by cake_lpr. For (5,5) and (5,6) the same
answers come out with row-lex only and with no symmetry breaking. As a consistency
check, the Afzaly–McKay read-off cells (6,11):20 and (7,10):20 come out SAT at 20 and
UNSAT at 21.

## Reproducing a row

```
python3 encode.py m n ex+1 -o f.cnf          # sha256(f.cnf) = cnf_sha
cadical -q --lrat --binary=false f.cnf f.lrat  # sha256(f.lrat) = proof_sha (CaDiCaL 3.1.1, default options)
cake_lpr f.cnf f.lrat                          # -> s VERIFIED UNSAT
```

CaDiCaL is deterministic with default options, so the same binary should reproduce the
proof byte-for-byte. The CNF sha256 depends only on encode.py and pysat's totalizer
(pysat 1.9.dev27 here). The proofs themselves were not kept because of their size.

## Derived cells (`../certified_upper_derived.csv`)

Some cells need no SAT run of their own, or need only an easier one. Two elementary
lemmas do this. Each is applied only to upper bounds that are already certified:
plain SAT + cake_lpr rows of `certified_upper.csv`, the cake_lpr validation cells
(4,4), (4,5), (5,5), (5,6), (6,11), (7,10), and earlier derived rows. They are
never applied to Afzaly–McKay values.

1. **Averaging (deletion) lemma.** Delete each column of an m × n graph G in turn.
   This gives (n−1)·e(G) = Σ_j (e(G) − deg j) ≤ n·ex(m,n−1), so
   ex(m,n) ≤ ⌊n·ex(m,n−1)/(n−1)⌋. The same holds for rows. Example:
   ex(9,15) ≤ 31 (SAT) gives ex(9,16) ≤ ⌊16·31/15⌋ = 33.
2. **Minimum degree.** Suppose ex(m−1,n) ≤ U is certified. In any m × n girth-8
   graph with e ≥ k edges, deleting a row leaves an (m−1)×n graph, so every row has
   degree ≥ k − U. The same holds for columns. The UNSAT run then adds these
   cardinality constraints (`encode.py ... --rowmin a --colmin b`). Degree
   constraints are invariant under row/column permutations, so they are compatible
   with double-lex. These rows record the CNF/proof sha256 and the cake_lpr verdict
   inside the `argument` field, and list their dependencies in `depends_on`.

`run_all3.py` is the driver that does this. It also defers a cell that would become
derivable once a running cell finishes. `run_queue.py` does the same work from an
explicit queue. It also certified some Afzaly–McKay "read off list" cells as
stepping stones; these are written to `../certified_upper_readoff.csv`.

### Frontier (`run_frontier.py`)

From m+n = 28 on, the driver works level by level in increasing m+n, over a band of
near-balanced cells (n − m ≤ 8).

1. **Certified upper bounds UB(m,n).** It keeps one for every cell. Each comes from
   one of these sources:
   - the trivial bounds ex(1,n) = n and ex(2,n) ≤ n+1 (two rows share ≤ 1 column);
   - every cake_lpr-verified UNSAT;
   - closure of the above under the averaging lemma and under monotonicity
     (ex(m,n) ≤ ex(m,n+1)).
2. **Target.** A cell's target is its `exact_table` value. If it has none, the target
   is the Afzaly–McKay conditional bound. That number is only what we try to prove;
   it is never used as a fact.
3. **Cells with UB ≤ target.** These are done. A new cell finished this way is
   written to `certified_upper_derived.csv` with argument "closure".
4. **Other cells.** The driver runs `encode.py m n t+1 --rowmin t+1−UB(m−1,n)
   --colmin t+1−UB(m,n−1)`.

Bounds certified for cells outside the table go to `../certified_upper_frontier.csv`.
They are unconditional upper bounds, not claimed exact values.

Sanity check: the closure never gives UB < ex for any of the 182 table cells, whose
lower bounds are explicit graphs.

`encode.py` was later changed to stream the cycle clauses from a generator, to save
memory. Its output is byte-identical to the earlier version: the same sha256 on 8 test
configurations.

## Results

See `../certified_upper.csv` (columns m,n,ex,cnf_sha,proof_sha,proof_bytes,
cake_lpr_verdict,solve_seconds). Cells that hit the 20-minute limit are logged in
`runs.jsonl` with status TIMEOUT. They remain conditional on Afzaly–McKay.
