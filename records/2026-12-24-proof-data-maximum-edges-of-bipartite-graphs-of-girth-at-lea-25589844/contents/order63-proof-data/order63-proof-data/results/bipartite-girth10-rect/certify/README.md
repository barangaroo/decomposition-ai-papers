# Certified upper bounds (no reliance on Afzaly–McKay completeness)

`../certified_upper.csv` lists cells of `../exact_table.csv` marked `new` whose upper bound
ex(m,n) ≤ ex is now proved by a SAT solver run with a proof that a formally verified checker
accepted. For each listed cell the CNF "a bipartite graph with sides m, n, girth ≥ 10 and
at least ex+1 edges" is unsatisfiable:

- CaDiCaL 3.1.1 (`--lrat --binary=false`) wrote an LRAT proof.
- `cake_lpr` (a formally verified CakeML LRAT checker) printed `s VERIFIED UNSAT` on that CNF and proof.

The certificates in `../certs/` give the matching lower bound, so these values are
**unconditional** and no longer rest on the unrefereed completeness claim.

**Status (session 2 stopped 2026-12-23 05:26 UTC):**
- 45 of the 73 `new` cells are in `../certified_upper.csv`. Session 2 added (19,25), (19,27) and (20,29).
- 66 of the 124 cells that are not marked new are in `aux_certified.csv` (proved only to supply bounds, see below). Session 2 added (19,26), (20,25), (20,26) and (20,27).
- 28 `new` cells remain conditional.
  - 12 were attempted in session 2 and are **not certified**.
    - Timed out at the 45-minute cap: (18,23), (19,24), (19,28), (20,24), (20,28), (20,30), (21,25), (21,27), (21,28), (22,22) and (22,27).
    - (22,29) was cut at the 05:25 deadline after 1815 s.
    - (19,28) and (21,25) each also had a run that ended early because the kernel OOM-killed its `cake_lpr` (see "Session 2 memory").
    - A cube-and-conquer run on (19,24) split it into 12 cubes (degree of row 0 ∈ {2,3,4,≥5} × degree of column 0 ∈ {2,3,≥4}). The cover check was verified. The cubes (2,2) and (2,3) were still unsolved after 12 minutes, and the other 10 were never started. The run was stopped by hand to free memory, so it certified nothing.
  - 16 were never attempted: (23,26), (21,32), (22,31), (23,30), (23,31), (24,30), (22,33), (23,32), (23,33), (24,32), (24,33), (25,32), (26,32), (27,31), (27,32) and (29,30). Most of them have no rowmin or colmin bound available, because their neighbours are not verified.
- Aux cells not certified: (20,20), (20,22) and (21,21) timed out at 30 minutes in session 1, and (21,22) was cut at that deadline. They were not retried in session 2.
- Session 1 (3 h, stopped 01:44 UTC) had verified 42 new and 62 aux cells.
- Every timeout and failure is in `run_log.txt`.

The CSV columns are `m,n,ex,cnf_sha,proof_sha,proof_bytes,cake_lpr_verdict,solve_seconds`:
- `cnf_sha` is the sha256 of the DIMACS file that `encode.py m n ex+1 out.cnf` writes. The encoder is deterministic, so the CNF can be regenerated and compared with this hash.
- The proofs were deleted to save disk. Only their sha256 and their size in bytes are kept.
- `solve_seconds` is wall-clock time. The first nine rows were measured with 2-second polling.

## Files
- `encode.py` is the standalone encoder (stdlib + python-sat). Its docstring gives the full encoding and the soundness and completeness arguments.
- `validate.py` validates the encoder. Its output is in `validation_log.txt`.
- `run.py` is the serial driver. It also holds `certified()`, `degree_bounds()` and `derived()`, which decide which bounds a cell may use.
- `run_par.py` is the parallel driver, used since 22:48 on 2026-12-22. It runs up to 3 cells at once, with a 30-minute limit per cell.
  - Session 2 (2026-12-23 02:20–05:25) ran it with `--timeout=2700` (45 minutes per cell). It added two scheduling-only options: `--cells=m,n;...` attempts only the listed cells, in that order, and `--failed=...` marks cells as already resolved. Cells not listed count as resolved for the wait rule. Neither option changes the encoder arguments, the solver, the checker or the bound rule.
  - With `--cells`, the driver's end line lists every unlisted cell as "not certified", even one that another driver verified meanwhile (see the notes in `run_log.txt`).
- `cube.py` is a cube-and-conquer driver for one cell, using the same CNF, solver and checker invocation as `run_par.py`. It splits on the degree of row 0, column 0 and (optionally) row 1. Each cube F∧L_i is its own CNF. A cover CNF F∧¬L_1∧…∧¬L_k must also be `s VERIFIED UNSAT`, which proves that the cubes cover every model of F. Each run is a line of `cubes.csv`. A cell counts only if every cube and the cover are verified. It was tried once in session 2 (on (19,24), see the status) and certified nothing. `cubes.csv` holds only the verified cover run of that attempt.
- `run_log.txt` is the log of both drivers. It records every timeout, failure and restart.
- `deps.csv` lists, for every verified cell, each bound used, the value it rests on and the file that value is verified in (see "Dependency rule").
- `degree_bounds.csv` gives the exact encoder arguments for each cell.
- `check_cnf_hashes.py` regenerates CNFs from `degree_bounds.csv` and compares their sha256. It also re-checks every cited value, including derived ones.
- `validate_paths.py` validates the path and tree options. Its output is in `validation_paths_log.txt`.
- `duplicate_runs.txt` holds 8 cells that a stale driver process verified a second time (see "Pipeline notes"). Only the first verification of each cell is kept in the main files.

## Encoding (summary)
The graph is an m×n 0/1 matrix `x`, with rows on side m. The auxiliary variables are:
- `c[a][b][j]`, which holds exactly when x[a][j] = x[b][j] = 1;
- `p[a][b]`, which holds exactly when OR_j c[a][b][j] holds, i.e. rows a and b are at distance 2.

The constraints are:
- **C4:** for each pair of rows, at most one j has `c[a][b][j]`.
- **C6:** if three rows are pairwise at distance 2, they lie on a common column. The clauses are c[a][b][j] ∧ p[b][c] ∧ p[a][c] → x[c][j].
- **C8:** for a 4-cycle a-b-c-d of rows in the distance-2 relation, p[a][c] and p[b][d] hold.
- **Edge count:** sum x ≥ ex+1, encoded with the pysat totalizer.

**Symmetry breaking.** Rows are lexicographically non-increasing, and so are columns. This is sound because the row and column permutation whose row-major vector is lexicographically largest satisfies both orderings. Swapping two rows, or two columns, that violate the ordering would make that vector larger.

## Validation (`validation_log.txt`, all OK)
1. **Model counts.** With no symmetry breaking and no edge bound, the number of CNF models (projected on x) equals a brute-force count of girth-≥10 matrices on 2×3, 3×3, 3×4, 4×4 and 3×5. The counts are 54, 328, 1856, 16145 and 9984.
2. **Small cells.** An exhaustive non-SAT search gives ex(4,6) = 9, ex(5,5) = 10, ex(5,6) = 11 and ex(6,6) = 12. With both-lex, row-lex and no symmetry breaking, the CNF is SAT at ex and UNSAT at ex+1 in every case.
3. **Table cells.** For (7,11), (7,12), (8,12), (9,11), (8,13) and (10,13), the CNF is SAT at ex. Each model has girth exactly 10 under a BFS girth checker and under networkx.
4. **Degree bounds.** The bounds are derived as in the next section, from the exhaustive values or from the certified neighbours.
   - (5,6) and (6,6) are SAT at ex and UNSAT at ex+1.
   - (12,17) at E = ex = 35 with rowmin 2 is SAT, and the model has girth 10.
5. **Pair bounds.**
   - The unary counters are exact on 300 random inputs.
   - (5,6) and (6,6) with edgesum, rowpair and colpair are SAT at ex and UNSAT at ex+1.
   - (14,16) at E = 37 with all five bounds is SAT with girth 10, and so is (13,19) at E = 39 with rowmin 2.

## Degree and pair bounds (used from row (12,17) on)
Most cells are proved with extra constraints. Each one comes from an upper bound that was already proved here. The argument for "≥ E edges" goes as follows:

- Suppose a girth-≥10 graph with at least E edges exists. Delete edges until exactly E remain, and call the result G'.
- Deleting a row of degree r from G' leaves an (m−1,n) graph with E−r edges. So r ≥ E − ex(m−1,n).
- Deleting both ends a, j of an edge gives deg a + deg j ≥ E + 1 − ex(m−1,n−1).
- Deleting two rows gives deg a + deg b ≥ E − ex(m−2,n), and similarly for columns.
- **General form (trees with ≤ 5 vertices).** Take any tree T in G' with k ≤ 5 vertices, s of them rows and t columns. G' has girth ≥ 10, so T has no other edges among its vertices, because such an edge would close a cycle of length ≤ 5. The edges that meet V(T) therefore number exactly (sum of the degrees in T) − (k − 1). Deleting V(T) gives sum of degrees in T ≥ E + (k − 1) − ex(m − s, n − t).
- The options are named by tree shape:
  - `--edgesum` (k = 2);
  - `--rcr`, `--crc` (paths with 3 vertices);
  - `--p4`, `--star31`, `--star13` (k = 4);
  - `--p5r`, `--p5c`, `--chairr`, `--chairc`, `--star14`, `--star41` (k = 5).
- `--rowpair` and `--colpair` cover two rows (or two columns) at any distance. They remove no edge twice.
- These constraints do not change under row and column permutations, so the double-lex symmetry breaking stays sound.

The pair and tree constraints use exact unary degree counters. Dropping any option only removes constraints, so it is always sound.

**Dependency rule** (`run.degree_bounds`, recorded per cell in `deps.csv`). A bound may use a value ex(m',n') only if that value is unconditional, in one of two ways:
1. **Verified.** The cell (m',n') has `s VERIFIED UNSAT` from `cake_lpr` in `../certified_upper.csv` or `aux_certified.csv`, and its lower bound comes from a certificate graph.
2. **Derived.** The cell is not verified, but a neighbour (m',n'−1) or (m'−1,n') is verified (rule 1). The bound then follows from deleting a vertex of minimum degree:
   - A girth-≥10 graph with sides a, b and e edges has a side-b vertex of degree ≤ ⌊e/b⌋.
   - Deleting that vertex leaves an (a, b−1) graph with ≥ e − ⌊e/b⌋ edges.
   - So e − ⌊e/b⌋ ≤ ex(a,b−1), and ex(a,b) ≤ max{e : e − ⌊e/b⌋ ≤ ex(a,b−1)}.
   - The same holds with the side of size a.
   - Example: ex(13,19) ≤ 39 is verified, so ex(13,20) ≤ 41. This gives `--rowmin=2` for (14,20), which then solved in 31 s. The run without that bound was still unsolved after 17 min.
   - Derivations use one step only, never a derived value. `deps.csv` marks each one as `[derived: min-degree vertex deletion from ex(c,d)<=v, <file>]`.

No value comes from Afzaly–McKay completeness, from `../exact_table.csv` or from any unproved claim.

- `degree_bounds.csv` records the encoder arguments for each cell and the proved values they come from. The command `encode.py m n ex+1 out.cnf <encode_args>` regenerates the CNF whose sha256 is listed.
  - A derived value appears as `ex(a;b)<=u{mindeg-deletion:ex(c;d)<=v}`.
  - When a cell's CNF passed 200 MB, the path and star options were dropped. The recorded arguments are the ones actually used.
- Cells with no `degree_bounds.csv` entry used no extra arguments.

`aux_certified.csv` uses the same columns. It holds table cells that are **not** marked new (the "read off list" cells). They were proved only to supply these bounds, and that also makes their upper bounds unconditional.

The whole chain of dependencies is made of `cake_lpr`-verified UNSAT results:
- (7,10) and (8,9) were proved with no extra constraints.
- Every later bound comes from cells with smaller m+n.

## Pipeline notes
- The first nine rows were checked from a proof file. The run used CaDiCaL's default configuration and checked the proof after the solve.
- (11,17) failed that way: its proof passed the 4.5 GB disk cap, so the run was stopped.
- Later rows used `--unsat`, which halved the solve time on (11,14). Their proof was streamed: CaDiCaL wrote to a FIFO, `run.py` computed the sha256 and byte count, and a second FIFO fed `cake_lpr`. So `cake_lpr` checked exactly the byte stream that was hashed, and no proof file was written to disk.
- `--unsat` is a solver option. It does not change the CNF.
- The proof sha256 values are not reproducible across solver configurations or runs. The CNF hashes are reproducible.
- Each cell had a 20-minute limit with `run.py`. `run_par.py` used 30 minutes. A cell that hits the limit is logged in `run_log.txt` and stays conditional.
- `run_par.py` starts a cell only when every table cell that could supply it a bound is resolved (verified, failed or timed out), so each cell gets the strongest bounds available. That cell set is (m−1,n), (m,n−1), (m−1,n−1), (m−2,n) and (m,n−2).
- **CNF size.** With weak degree thresholds, the path and star options can make the CNF very large.
  - (15,25) reached 1.1 GB, and the encoder for (17,28) was killed by the OOM killer.
  - On their first attempts, `cake_lpr` exited early on the 308 MB, 1.1 GB and 766 MB CNFs of (14,20), (15,25) and (16,26). For the last two it returned rc=1. Its output was not captured, so the cause is not certain. The most likely cause is its 2.5 GB heap: CNFs up to 168 MB loaded fine.
  - Since 00:28 the driver therefore re-encodes without `p4/p5*/chair*/star14/star41` (and then without `star13/star31`) when the CNF passes 200 MB or the encoder passes its 3 GB memory cap.
  - It gives `cake_lpr` a 4.5 GB heap for CNFs of 175 MB and more, and stops the solver if `cake_lpr` exits early.
  - All four of those cells were later verified.
- **Restarts and duplicates.** The driver was restarted several times to add these changes. Each time, the cells still running were left to the old process, and the new one waited for them (`--external`).
  - Two old processes had stale pending lists. They re-verified (14,21), (15,20), (14,22), (15,21), (16,20), (16,21), (17,19) and (18,18). Those runs are valid results too, but only the first verification of each cell is kept in the main files. The second ones are in `duplicate_runs.txt`.
  - Two `cake_lpr exited early` lines at 00:16 for (14,21) and (15,20) were a race in the new check (solver and checker had both finished). Both cells were rerun and verified.
- `check_cnf_hashes.py` was run on all 39 cells verified in session 1, after the duplicates were removed. Every CNF regenerated with the recorded sha256, and every cited value checked out, derived ones included (0 failures).
- In session 2 it was run on the 7 cells verified in that session: (19,25), (19,26), (19,27), (20,25), (20,26), (20,27) and (20,29). All 7 were OK, with 0 failures, both at 04:32 and again after the run ended.
- Proofs were streamed and never stored. Disk free stayed at 8.0 GB or more whenever it was checked during session 1, and at 8.6 GB or more in session 2.
- **Session 2 memory.** The memory cgroup limit is 14.3 GB (`memory.limit_in_bytes`). The driver's `MemAvailable` check sees the 16 GB host RAM instead.
  - Each `cake_lpr` keeps its whole heap resident: 2.5 GB, or 4.6 GB for CNFs of 175 MB and more. The encoder can use up to its 3 GB cap.
  - The kernel OOM-killed a `cake_lpr` three times: (19,28) at 02:33, and (21,25) at 04:08 and 04:22. Each time the solver stopped and the cell was logged as not certified. (19,28) and (21,25) were rerun later with less running beside them.
  - After that, at most three cells ran at once. A watchdog script would have stopped the newest solver if usage passed 13.7 GB.
