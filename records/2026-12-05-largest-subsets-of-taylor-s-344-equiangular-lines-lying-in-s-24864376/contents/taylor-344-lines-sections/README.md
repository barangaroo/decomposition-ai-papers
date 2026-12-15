# Largest subsets of Taylor's 344 equiangular lines lying in subspaces of dimension 39 to 42

Companion archive to the preprint of the same title (Aditya Reddy Pullagurla, decomposition.ai, 5 December 2026; preprint, not peer reviewed).

**Statement.** Let X be the 344 equiangular lines in R^43 (angle arccos(1/7)) defined by the integer Gram matrix M of the paper, built from the Hermitian form over F_49 (the unitary two-graph; Lin and Yu attribute these lines to Taylor). The largest number of lines of X lying in a subspace of dimension 42, 41, 40, 39 is 248, 200, 168, 152 respectively. The proof is computer-assisted. It concerns this one configuration and gives no new bound on the maximum number of equiangular lines in these dimensions.

## Contents

- `paper/` LaTeX source and PDF.
- `verify/` all programs and witness files; `verify/run_all.sh` runs every check.
- `logs/` the run of `run_all.sh` from a fresh unzip of this archive (`fresh_unzip_run.log`) and the mutation tests (`mutation.log`).
- `LICENSE` CC BY 4.0 for text, MIT for code and data.

## How to verify

Requirements: Python 3.9 or later (tested with 3.9.6), NumPy 2.0 or later, a C++17 compiler.

```sh
cd verify
sh run_all.sh
```

Expected final line: `ALL STEPS EXITED 0`. Runtime about one minute of CPU time (54.2 s user CPU and 1 min 40 s wall in the logged run; up to 2 min 9 s wall when the machine was shared) on an Apple M5 Max (single thread per program, Python 3.9.6, Apple clang 21.0.0, NumPy 2.0.2). The script compiles with assertions enabled and stops at the first failing step.

| Step | Program | Checks |
|---|---|---|
| 1 | `automorphisms.py` | six coordinate permutations map the binary code C onto itself; the group they generate is transitive; a transposition is rejected (control) |
| 2, 3 | `taylor_sections.cpp`, `taylor.py` | M^2 = 56M, trace, dim C = 43, fibre parity; exhaustive normalised enumeration: minimum weight 96, no weights 97 to 103 |
| 4, 5 | `taylor_sections.cpp --rank-three`, `taylor_d3.py` | 16,464 minimum words through infinity; smallest union of three of them is 176 |
| 6, 7 | `taylor_rank_four.cpp`, `taylor_rank_four_replay.py` + `taylor_rank_four_direct.cpp` | 58,996 minimum words; no four independent minimum words of the required form have union at most 191 |
| 8 | `section_witnesses.py`, `taylor_witness.py` | the four stored sections have exact integer rank 42, 41, 40, 39 (Bareiss elimination) |
| 9 | `taylor_rank_four.cpp --check-section` | the same ranks modulo 22 primes plus a Hadamard bound |

Every printed count is guarded by an assertion on the same value, except the entry counts of the dimension-42 eigenvector, which `taylor_witness.py` prints as illustrative. `taylor_witness.py` asserts that the eigenvector's zero set equals `taylor-rank42-witness.txt`. No saved verdicts are read. Witness files store only index lists (and, for dimension 42, an integer eigenvector); everything else is recomputed. The reductions and counting arguments that turn these finite facts into the theorem are proved in the paper and are not checked by code.

`find_sections.py` shows how the dimension-41 and dimension-40 witnesses were found. It is not part of the proof and writes to new files only.

## Mutation tests

`logs/mutation.log`: replacing one index of `taylor-rank39-witness.txt` makes both rank checks fail (exit codes 1 and 134); flipping one sign pair of M makes `taylor.py` fail its assertion M^2 = 56M.
