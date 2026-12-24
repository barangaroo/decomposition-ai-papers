# How many lattice animals have minimum site perimeter? Exact counts, symmetries and subexponential growth on hexagonal and square grids

Aditya Reddy Pullagurla (decomposition.ai), 2026-12-24. Version 2. DOI: 10.5281/zenodo.25593509 (version 1: 10.5281/zenodo.25238135). Preprint, not peer reviewed.

## What this archive contains

The paper proves exact formulas, valid for every size n, for the number of fixed (translation classes of) n-cell animals of minimum site perimeter on the hexagonal grid (Theorem 1) and the square grid (Theorem 3); shows that hexagonal site-perimeter and edge-perimeter minimizers coincide (Proposition 2); and derives their asymptotics (Theorem 4), the growth of the counts at the roots of inflation chains (Corollary 5, ratio of consecutive root counts tends to 1) and the limiting shape law of the bounding polygon (Corollary 6). The square-grid minimizers were characterised earlier by Gupta, Levcovitz, Margolis and Stark (doi:10.37236/10055); the new part there is the count. Version 2 adds the counts of minimizers fixed by every group of lattice symmetries (Theorem 17, with Lemma 16 on self-conjugate checkerboard ideals), the expansions of the total and symmetric counts with exponentially small error and the probability that a minimizer is symmetric (Theorem 18), and the law of the largest regular hexagon inside a uniformly random polyhex minimizer (Theorem 19, proved on paper only). The proofs are on paper. The scripts check the formulas at finitely many sizes; they do not check the proofs or the asymptotic statements.

| Path | Content |
|---|---|
| `paper/` | LaTeX source and PDF. `paper/figures/make_figs.py` writes the TikZ/pgfplots sources of Figures 1 and 2 and checks the drawn shapes. |
| `verify/formulas.py` | The formulas of Theorems 1 and 3 in exact integer arithmetic. |
| `verify/counts.py` | Evaluates both formulas for n = 1..200; compares two parametrisations of Theorem 1; checks side-length bounds and constancy along inflation chains. |
| `verify/census.py`, `verify/census.c` | Exhaustive enumeration of all fixed polyhexes with at most 14 cells and all fixed polyominoes with at most 16 cells; compares minima and minimizer counts with the formulas. |
| `verify/cuts.py`, `verify/cuts.c` | Removes every subset of the right size from every envelope, without corner structure, at 72 sizes up to 72 (hexagonal) and 57 (square) cells; `--long` runs the hexagonal size 103 (deficit 5). |
| `verify/asymptotics.py` | Numerical comparison of exact counts with the asymptotic equivalents (an observation, not a proof). |
| `verify/minimizers.c`, `verify/symmetry.py`, `verify/symmetry_census.py` | Version 2. Lists every minimizer with at most 14 (hexagonal) and 16 (square) cells, applies every lattice symmetry to it and compares the stabilizer histograms, rotation classes and congruence classes with Theorem 17 (`symmetry.py`); does the same for all hexagonal minimizers with 22, 45 and 49 cells, listed directly from lattice hexagons; checks the six corner series against explicit ideals up to 18 cells. |
| `verify/symmetry_asymptotics.py` | Version 2. Exact G and J at 24 sizes up to n = 9,720,002 against the expansions of Theorem 18 (a numerical test of the constants, not a proof). |
| `verify/symmetry_stress.py` | Version 2. Independent recomputation of the corner series, Burnside versus subgroup inversion, boundary cases, 18 mutation tests, `python3 -O` refusal. |
| `verify/stress.py` | Second enumeration by set growth, direct count of corner ideals, boundary cases, 9 mutation tests, and the `python3 -O` refusal of every script. |
| `logs/` | Fresh-unzip replay logs with local paths removed. |
| `PRIOR_WORK_SWEEP_2026-12-15.md`, `SEARCH_LOG_2026-12-24.md` | Dated prior-work search logs (version 1 and version 2). |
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
python3 -B -I symmetry_census.py
python3 -B -I symmetry_asymptotics.py
python3 -B -I symmetry_stress.py
```

Runtimes on an Apple M5 Max laptop (arm64, shared with other jobs), Python 3.9.6, one thread: 4 s, 5 s, 15 s, 8 min (long run), 3 s, 7 s, 10 s, 13 s and 27 s. The finite checks reach envelope deficits of at most 5 (hexagonal) and 5 (square); larger cut configurations rest on the proofs. Each script prints its summary lines only after the corresponding assertions pass, and the version 2 scripts end with a line ending in `ALL CHECKS SUCCEEDED`; the expected output is in `logs/`.

The first values are

- hexagonal, n = 1..30: 1, 3, 2, 3, 6, 14, 1, 6, 27, 3, 24, 2, 27, 3, 42, 6, 87, 14, 1, 42, 6, 147, 27, 3, 128, 24, 2, 147, 27, 3
- square, n = 1..30: 1, 2, 4, 9, 1, 4, 22, 4, 28, 4, 52, 9, 1, 28, 4, 106, 22, 4, 124, 28, 4, 206, 52, 9, 1, 124, 28, 4, 392, 106

- hexagonal, up to rotation and reflection, n = 1..30: 1, 1, 1, 1, 1, 3, 1, 1, 4, 1, 2, 1, 4, 1, 4, 1, 9, 3, 1, 4, 1, 16, 4, 1, 13, 2, 1, 16, 4, 1
- square, up to rotation and reflection, n = 1..30: 1, 1, 1, 3, 1, 1, 4, 2, 4, 1, 9, 3, 1, 4, 1, 18, 4, 2, 17, 4, 1, 32, 9, 3, 1, 17, 4, 1, 54, 18
