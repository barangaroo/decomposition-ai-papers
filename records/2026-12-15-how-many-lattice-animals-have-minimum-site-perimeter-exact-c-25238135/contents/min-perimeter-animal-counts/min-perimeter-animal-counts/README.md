# How many lattice animals have minimum site perimeter? Exact counts for every size and their subexponential growth on hexagonal and square grids

Aditya Reddy Pullagurla (decomposition.ai), 2026-12-15. DOI: 10.5281/zenodo.25238135. Preprint, not peer reviewed.

## What this archive contains

The paper proves exact formulas, valid for every size n, for the number of fixed (translation classes of) n-cell animals of minimum site perimeter on the hexagonal grid (Theorem 1) and the square grid (Theorem 3); shows that hexagonal site-perimeter and edge-perimeter minimizers coincide (Proposition 2); and derives their asymptotics (Theorem 4), the growth of the counts at the roots of inflation chains (Corollary 5, ratio of consecutive root counts tends to 1) and the limiting shape law of the bounding polygon (Corollary 6). The square-grid minimizers were characterised earlier by Gupta, Levcovitz, Margolis and Stark (doi:10.37236/10055); the new part there is the count. The proofs are on paper. The scripts check the formulas at finitely many sizes; they do not check the proofs or the asymptotic statements.

| Path | Content |
|---|---|
| `paper/` | LaTeX source and PDF. `paper/figures/make_figs.py` writes the TikZ/pgfplots sources of Figures 1 and 2 and checks the drawn shapes. |
| `verify/formulas.py` | The formulas of Theorems 1 and 3 in exact integer arithmetic. |
| `verify/counts.py` | Evaluates both formulas for n = 1..200; compares two parametrisations of Theorem 1; checks side-length bounds and constancy along inflation chains. |
| `verify/census.py`, `verify/census.c` | Exhaustive enumeration of all fixed polyhexes with at most 14 cells and all fixed polyominoes with at most 16 cells; compares minima and minimizer counts with the formulas. |
| `verify/cuts.py`, `verify/cuts.c` | Removes every subset of the right size from every envelope, without corner structure, at 72 sizes up to 72 (hexagonal) and 57 (square) cells; `--long` runs the hexagonal size 103 (deficit 5). |
| `verify/asymptotics.py` | Numerical comparison of exact counts with the asymptotic equivalents (an observation, not a proof). |
| `verify/stress.py` | Second enumeration by set growth, direct count of corner ideals, boundary cases, 9 mutation tests, and the `python3 -O` refusal of every script. |
| `logs/` | Fresh-unzip replay logs with local paths removed. |
| `PRIOR_WORK_SWEEP_2026-12-15.md` | Dated prior-work search log. |
| `SHA256SUMS`, `LICENSE` | Checksums; MIT licence for code, CC BY 4.0 for text. |

## How to verify

Requirements: Python 3.9 or later (standard library only, assertions enabled; do not pass `-O`) and a C compiler available as `cc`.

```bash
shasum -a 256 -c SHA256SUMS
cd verify
python3 -B -I counts.py
python3 -B -I census.py
python3 -B -I cuts.py
python3 -B -I cuts.py --long
python3 -B -I asymptotics.py
python3 -B -I stress.py
```

Runtimes on an Apple M5 Max laptop (arm64), Python 3.9.6, one thread: 5 s, 6 s, 16 s, 5 min (long run), 3 s and 7 s. The finite checks reach envelope deficits of at most 5 (hexagonal) and 5 (square); larger cut configurations rest on the proofs. Each script prints a summary line in square brackets only after all of its assertions pass; the expected output is in `logs/`.

The first values are

- hexagonal, n = 1..30: 1, 3, 2, 3, 6, 14, 1, 6, 27, 3, 24, 2, 27, 3, 42, 6, 87, 14, 1, 42, 6, 147, 27, 3, 128, 24, 2, 147, 27, 3
- square, n = 1..30: 1, 2, 4, 9, 1, 4, 22, 4, 28, 4, 52, 9, 1, 28, 4, 106, 22, 4, 124, 28, 4, 206, 52, 9, 1, 124, 28, 4, 392, 106
