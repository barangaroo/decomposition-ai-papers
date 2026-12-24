# Zero-error codes for odd-cycle channels: smaller upper bounds for cycles of length 2ᵈ+1 and for powers of the nine-cycle

Aditya Reddy Pullagurla (decomposition.ai), 23 December 2026. Preprint, not peer reviewed. A version of this paper was submitted to IEEE Transactions on Information Theory on 5 December 2026.

## What this archive contains

The paper proves three upper bounds on the independence numbers of strong powers of odd cycles, that is, on the largest zero-error codes for channels whose confusability graph is an odd cycle.

- Theorem 1 (proof by hand): for every d ≥ 3 and p = 2^d + 1, α(C_p^{⊠(d+1)}) ≤ (p^d − p)/2. This is 2^{d−1} − 1 below the bound (p^d − 3)/2 stated by Baumert, McEliece, Rodemich, Rumsey, Stanley and Taylor (1971, p. 106). The proof uses the classification of maximum independent sets of C_p^{⊠d} by Bohman, Holzman and Natarajan (Electron. J. Combin. 16, 2009, Lemma 1 and Theorem 2).
- Theorem 2 (computer-assisted): α(C_9^{⊠4}) ≤ 352, α(C_9^{⊠5}) ≤ 1547 and α(C_9^{⊠6}) ≤ 6784, by exact rational dual certificates for a linear programme with Fourier, line-slice and planar-slice constraints. The previous published upper bounds are 361, 1575 and 6870 (integer parts of the Lovász bound); an unpublished bound α(C_9^{⊠4}) ≤ 350, announced by Bohman, Holzman and Natarajan, is stronger than 352. The best known codes have 324, 1458 and 6561 words.
- Theorem 3 (computer-assisted): an independent set of C_9^{⊠5} invariant under at least 81 translations has at most 1458 words, and 1458 is attained. Corollary 1: a larger code has at most 27 translation symmetries; in C_9^{⊠6}, at least 243 translation symmetries force at most 6561 words.

We searched arXiv, OpenAlex (with citing works), Zenodo and the web on 4 and 5 December 2026, and arXiv, OpenAlex, TheoremSearch, zbMATH Open, Zenodo and GitHub on 23 December 2026 (803 hits; zbMATH Open failed on all six of its queries and the automatic list of later works of the first author of the 2013 paper was rate-limited; we listed those later works by hand through Crossref; log in this archive). Apart from the unpublished 350 we found no upper bound below the Lovász floors for these powers and no improvement of the 1971 bound. This is not a claim of priority.

| Path | Content |
|---|---|
| `paper/` | LaTeX source and PDF; `paper/figures/make_fig1.py` draws Figure 1 (`fig1.tex`) and reads the bounds of Theorem 2 from the certificate files. |
| `verify/run_all.sh` | Reruns every exact check below; stops at the first failed assertion. |
| `verify/family/` | Theorem 1 and Table 2: `family_check.py` (exact table values with rigorous intervals for π and cosines; template incompatibility for d = 3, 4), `theta_floors_check.py` (Lovász floors 361, 1575, 6870 from the cubic of cos(π/9)). |
| `verify/planar/` | Theorem 2: certificates `c9_power{4,5,6}_dual.json`; verifier 1 (`check_planar_certificate.py`, `cyclic_phase.py`, `plane_states.cpp`: phase histograms and a table of 73,913,875 planar rows), verifier 2 (`replay_planar_global.py`, `cubic_field.py`, `replay_planes.cpp`: all 9^n displacements in the real cubic field, and a census of 411,346,408 representatives checked against the trace of the 9th power of the row-compatibility matrix); `mutation_check.py`; `fourier_only_baseline.py` and `line_only_baseline.py` (illustrative, floating point, need SciPy, not run by `run_all.sh`; output in `logs/baselines.log`): the optimum of the programme with the Fourier inequalities only, and with the Fourier inequalities and line slices only. |
| `verify/symmetry/` | Theorem 3: subgroup census and 645 dual certificates; primary replays and independent replays (`independent_duals.py`, `independent_histograms.cpp`, `independent_census.py`). |
| `verify/stress.py` | Stress tests that import none of the verifiers: the slice identities (Lemma 2) recomputed literally on 5 concrete codes, with the certificate inequalities checked on 26238048 slices that occur; 4 groups of boundary cases; 39 corrupted certificates, data files and test variants that must be rejected. |
| `logs/` | Replay logs from a fresh unzip (`check.log` is `run_all.sh`, `baselines.log` the two illustrative programmes), the `python3 -O` refusals and the checksum check. |
| `PRIOR_WORK_SEARCH_2026-12-23.md` | Dated search for earlier work: queries, channels, failed channels, relevant hits and verdicts. |
| `SHA256SUMS`, `LICENSE` | Checksums; licences (CC BY 4.0 for text, MIT for code and data). |

`verify/` is the supplementary material submitted with the journal version, with these changes: every Python file now refuses to run under `python3 -O`; `run_all.sh` takes the interpreter from `$PYTHON`; `check_planar_certificate.py` now reports the exact minimum slack over nonempty planar slices (it printed the initial value 0 before); two library modules name their importers correctly in their exit messages. `stress.py` and `line_only_baseline.py` are new.

## How to verify

Needs Python 3 with NumPy and a C++17 compiler; `run_all.sh` writes a temporary table of 1.18 GB and deletes it. Do not pass `-O` to Python.

```bash
shasum -a 256 -c SHA256SUMS
cd verify
bash run_all.sh            # uses $PYTHON if set, otherwise python3
python3 stress.py
```

On an Apple M5 Max with Python 3.9.6, NumPy 2.0.2 and Apple clang 21.0.0, `run_all.sh` took 67 s and `stress.py` 48 s (one thread each). Their last lines, printed only after all assertions hold, are

```
All checks completed without assertion failures.
stress: all assertions held: 5 codes, 26238048 slices, 4 boundary checks, 39 mutants rejected
```

## What is not checked by code

The classification of Bohman, Holzman and Natarajan and the general-d argument of Theorem 1 (the code checks d = 3, 4); Lemma 2 in general (checked on 5 codes), Proposition 2 and the reductions in the proof of Theorem 3, which are proved in the paper. The certificates were found by floating-point solvers and rounded; only the rounded certificates are checked and used.
