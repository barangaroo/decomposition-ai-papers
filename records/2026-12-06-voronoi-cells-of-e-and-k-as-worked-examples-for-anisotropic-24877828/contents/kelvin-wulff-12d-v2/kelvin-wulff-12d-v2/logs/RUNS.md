# Runs recorded in this archive

Hardware: Apple M5 Max computer, macOS, Python 3.9 (Xcode command-line tools), NumPy 2.0.2, one process.

## Fresh run (archive unzipped into an empty directory, 6 December 2026, after the second referee pass)

Raw record: `logs/fresh/exit_codes.txt`. stdout and stderr of each program are in `logs/fresh/<program>.log`;
the absolute path of the scratch directory is replaced by `<archive>`.

| Command | Exit code | Wall time |
|---|---|---|
| `python3 verify/verify.py` | 0 | 22 s |
| `python3 verify/verify_exact_table.py` | 0 | 72 s |
| `python3 verify/crosscheck_numpy/gate_window_exact.py` | 0 | 95 s |
| `python3 verify/crosscheck_numpy/gate_voronoi_designs_exact.py` | 0 | 2 s |
| `python3 verify/rsurf_mc.py 20000 20000` | 0 | 140 s |
| `python3 verify/make_tables.py mc_estimates_fresh.json` | 0 | <1 s |

The Monte Carlo rerun uses 2 x 10^4 samples per sampler (a small documented run; same random seeds, so its samples
are an initial segment of those of the full run). Its output, written as `data/mc_estimates_fresh.json`, was renamed
afterwards to `data/mc_estimates_fresh_2e4.json`; `make_tables.py` also rewrote the table files of the fresh copy with
these smaller-sample values (the archive's `paper/` tables come from the full run). The values are estimates; no
program prints a verdict about them. In this small run the largest A-B discrepancy is 3.26 combined standard errors
and the largest deviation from an exact value 2.14 standard errors (39 rows, 20 comparisons with exact values).

`rsurf_mc.py` prints `RuntimeWarning: divide by zero / overflow / invalid value encountered in matmul` on stderr
under NumPy 2.0.2 with Apple's Accelerate library. The warnings come from the floating-point pruning step of the
lattice-vector enumeration; every enumerated vector is then filtered by its exact integer norm, every class of
L/2L must be hit, and the catalogue determinants, minimal norms and kissing numbers are asserted, so the vectors
used do not depend on these floating-point flags.

## Full Monte Carlo run reported in the paper

`python3 -W ignore verify/rsurf_mc.py 1000000 1000000` with the same `verify/rsurf_mc.py` (byte-identical), on 5
December 2026; wall time 93 min 28 s (5608 s inside the program); log `logs/rsurf_mc_full_1e6.log`, output
`data/mc_estimates_1e6.json`. The tables in `paper/` are produced from that file by `python3 verify/make_tables.py`.

## Mutation tests (separate scratch copies)

1. `verify/verify_exact_table.py`: covolume of D_n changed from 2 to 3 (`covol_sq` 4 -> 9): `AssertionError`, exit 1.
2. `data/catalogue_grams.json`: one off-diagonal Gram entry of Lambda9 increased by 1;
   `python3 verify/rsurf_mc.py 1000 1000 Lambda9`: `AssertionError` (det 1856, kissing 144 against 512, 272), exit 1.
3. `verify/verify_exact_table.py` (earlier layout): facet-volume exponent in the A_n^* cone identity changed
   (k^(k-1) -> k^k): `AssertionError`, exit 1.
4. `verify/verify_exact_table.py`: permutohedron volume exponent k^(k-2) -> k^(k-1) in `vol_perm` (the facet volumes are
   computed once and used for both the cone identity and the perimeter): `AssertionError` at the cone identity, exit 1.
5. `verify/verify_exact_table.py`: perimeter term sqrt(k(m-k)) -> sqrt(k(m-k)+1): `AssertionError` at the comparison with
   the second (subset-sum) perimeter expression, exit 1.
