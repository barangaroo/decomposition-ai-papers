# Zero-error codes for odd-cycle channels: smaller upper bounds for cycles of length 2ᵈ+1 and for powers of the nine-cycle

Aditya Reddy Pullagurla (decomposition.ai), 30 December 2026. Version 3, DOI 10.5281/zenodo.25768079 (version 2: doi:10.5281/zenodo.25601809; version 1: doi:10.5281/zenodo.25557889). Preprint, not peer reviewed. A version of this paper (without Theorems 4 and 5) was submitted to IEEE Transactions on Information Theory on 5 December 2026.

## What this archive contains

The paper proves five upper bounds on the independence numbers of strong powers of odd cycles, that is, on the largest zero-error codes for channels whose confusability graph is an odd cycle.

- Theorem 1 (proof by hand): for every d ≥ 3 and p = 2^d + 1, α(C_p^{⊠(d+1)}) ≤ (p^d − p)/2. This is 2^{d−1} − 1 below the bound (p^d − 3)/2 stated by Baumert, McEliece, Rodemich, Rumsey, Stanley and Taylor (1971, p. 106). The proof uses the classification of maximum independent sets of C_p^{⊠d} by Bohman, Holzman and Natarajan (Electron. J. Combin. 16, 2009, Lemma 1 and Theorem 2).
- Theorem 2 (computer-assisted): α(C_9^{⊠4}) ≤ 352, α(C_9^{⊠5}) ≤ 1547 and α(C_9^{⊠6}) ≤ 6784, by exact rational dual certificates for a linear programme with Fourier, line-slice and planar-slice constraints. The previous published upper bounds are 361, 1575 and 6870 (integer parts of the Lovász bound); an unpublished bound α(C_9^{⊠4}) ≤ 350 has been announced by Bohman, Holzman and Natarajan. The best known codes have 325 (doi:10.5281/zenodo.25592477), 1458 and 6561 words.
- Theorem 4 (computer-assisted, new in version 2): α(C_9^{⊠4}) ≤ 348, by a stability argument: near-maximum independent sets of C_9^{⊠3} (at least 77 words) are close to one of the 72 maximum sets, which constrains the windows of an independent set of C_9^{⊠4}. Three finite lemmas are checked by computer: one by exhaustive enumeration, and two by case analyses in which every case is refuted either by SAT solving (CaDiCaL; each proof was checked by the formally verified checker cake_lpr when it was produced) or by a short counting step in Python.
- Theorem 5 (computer-assisted, new in version 3): α(C_9^{⊠5}) ≤ 1545 and α(C_9^{⊠6}) ≤ 6773. The linear programme of Theorem 2 is strengthened: the planar inequality need only hold after summation over all planar slices. Each planar slice is charged for the pair of lines through each of its 81 binary squares, and a finite inequality between the n lines through a common binary box of the torus makes the total charge nonpositive. At length six the exact numbers of planar slices and of slices through a word are also used.
- Concurrent work: an unrefereed note of G. Mergen (dated 17 December 2026, web page updated 27 December 2026) states α(C_9^{⊠4}) ≤ 346 and α(C_9^{⊠5}) ≤ 1557. We did not check its argument. At length four it is below Theorem 4; at length five it is above Theorem 5.
- Theorem 3 (computer-assisted): an independent set of C_9^{⊠5} invariant under at least 81 translations has at most 1458 words, and 1458 is attained. Corollary 1: a larger code has at most 27 translation symmetries; in C_9^{⊠6}, at least 243 translation symmetries force at most 6561 words.

We searched arXiv, OpenAlex (with citing works), Zenodo and the web on 4 and 5 December 2026, and arXiv, OpenAlex, TheoremSearch, zbMATH Open, Zenodo and GitHub on 23 December 2026, again for Theorem 4 on 24 December 2026 (507 hits; arXiv refused three of the five queries (rate limit), so arXiv was also searched through the web), and for Theorem 5 on 30 December 2026 (469 hits, no channel errors, but OpenAlex's daily budget ran out before the two citing works it reports could be listed; also Zenodo newest first, GitHub and the web by hand); logs are in this archive. Apart from the unpublished 350 and the concurrent note above we found no upper bound below the Lovász floors for these powers and no improvement of the 1971 bound. This is not a claim of priority.

| Path | Content |
|---|---|
| `paper/` | LaTeX source and PDF; `paper/figures/make_fig1.py` draws Figure 1 (`fig1.tex`) and reads the bounds of Theorem 2 from the certificate files. |
| `verify/run_all.sh` | Reruns every exact check below; stops at the first failed assertion. |
| `verify/family/` | Theorem 1 and Table 2: `family_check.py` (exact table values with rigorous intervals for π and cosines; template incompatibility for d = 3, 4), `theta_floors_check.py` (Lovász floors 361, 1575, 6870 from the cubic of cos(π/9)). |
| `verify/planar/` | Theorem 2: certificates `c9_power{4,5,6}_dual.json`; verifier 1 (`check_planar_certificate.py`, `cyclic_phase.py`, `plane_states.cpp`: phase histograms and a table of 73,913,875 planar rows), verifier 2 (`replay_planar_global.py`, `cubic_field.py`, `replay_planes.cpp`: all 9^n displacements in the real cubic field, and a census of 411,346,408 representatives checked against the trace of the 9th power of the row-compatibility matrix); `mutation_check.py`; `fourier_only_baseline.py` and `line_only_baseline.py` (illustrative, floating point, need SciPy, not run by `run_all.sh`; output in `logs/baselines.log`): the optimum of the programme with the Fourier inequalities only, and with the Fourier inequalities and line slices only. |
| `verify/symmetry/` | Theorem 3: subgroup census and 645 dual certificates; primary replays and independent replays (`independent_duals.py`, `independent_histograms.cpp`, `independent_census.py`). |
| `verify/c9_348/` | Theorem 4 (separate implementation, Python standard library, CaDiCaL, cake_lpr): `c9sq.py` (maximum sets of C_9^{⊠2}), `outliers.py` (Lemma 4), `threeaxis.py` (Lemma 6), `topo.py` (colourings of C_9), `stab2.py` and `l43.py` (the 3 × 1915 cases of Lemma 3 and the 3744 cases of Lemma 5, of which 3364 are excluded by a count, `l43.outside_groups`), `drive.py` (writes each case, runs CaDiCaL on it with LRAT output and checks the proof with cake_lpr), `run_shard.py`, `merge_logs.py`, `run_stab.py` and `run_l43.py` (the full runs, in shards or with a process pool), `run_348.py` (replay: enumerations, completeness of the records, a re-solved sample; `--full` repeats every case), `stress_348.py` (sharpness witnesses, a boundary colouring, mutations), `logs/` (per-case records of the full runs with formula hashes, and the enumeration logs). |
| `verify/c9_lines/` | Theorem 5: certificates `dual-5.json`, `dual-6.json`; verifier 1 (`check.py` with `fourier/fourier.py`, `fourier/symmetry.py` and `planes.cpp`: all multisets of line labels, the profile inequalities from grouped phase counts cross-checked against an ungrouped count, and 73,913,875 planar slices up to symmetry); verifier 2 (`cross.py` and `direct.cpp`, sharing no code with verifier 1: all 9^n displacements in the real cubic field, and 411,346,408 representatives reconstructing all 22,909,432,780 labelled planar slices); `expected_check.json` and `expected_cross.json` (the outputs, compared byte for byte by `run_all.sh`); `micro_test.py` (the box-to-slice incidence count of Lemma 11 on explicit sets, and a base case); `stress.py` (product constructions, the 18-word planar slice with a negative planar value, the transfer-matrix count, 14 corrupted inputs rejected). |
| `verify/stress.py` | Stress tests that import none of the verifiers: the slice identities (Lemma 2) recomputed literally on 5 concrete codes, with the certificate inequalities checked on 26238048 slices that occur; 4 groups of boundary cases; 39 corrupted certificates, data files and test variants that must be rejected. |
| `logs/` | Replay logs from a fresh unzip (`check.log` is `run_all.sh`, `baselines.log` the two illustrative programmes), the `python3 -O` refusals and the checksum check. |
| `PRIOR_WORK_SEARCH_2026-12-23.md`, `PRIOR_WORK_SEARCH_2026-12-24.md`, `PRIOR_WORK_SEARCH_2026-12-30.md` | Dated searches for earlier work (version 1, version 2 for Theorem 4, version 3 for Theorem 5): queries, channels, failed channels, relevant hits and verdicts. |
| `SHA256SUMS`, `LICENSE` | Checksums; licences (CC BY 4.0 for text, MIT for code and data). |

`verify/` is the supplementary material submitted with the journal version, with these changes: every Python file now refuses to run under `python3 -O`; `run_all.sh` takes the interpreter from `$PYTHON`; `check_planar_certificate.py` now reports the exact minimum slack over nonempty planar slices (it printed the initial value 0 before); two library modules name their importers correctly in their exit messages. `stress.py` and `line_only_baseline.py` are new. `verify/c9_lines/` is new in version 3, and `run_all.sh` now also runs it.

## How to verify

Needs Python 3.9 or later with NumPy and a C++17 compiler; `run_all.sh` writes a temporary table of 1.18 GB and deletes it. Do not pass `-O` to Python.

```bash
shasum -a 256 -c SHA256SUMS
cd verify
bash run_all.sh            # uses $PYTHON if set, otherwise python3
python3 stress.py
```

On an Apple M5 Max with Python 3.9.6, NumPy 2.0.2 and Apple clang 21.0.0, `run_all.sh` took 184 s and `stress.py` 82 s (one thread each). Their last lines, printed only after all assertions hold, are

```
All checks completed without assertion failures.
stress: all assertions held: 5 codes, 26238048 slices, 4 boundary checks, 39 mutants rejected
```

Theorem 4 needs `cadical` and `cake_lpr` on the path (CaDiCaL 3.1.1 and cake_lpr were used):

```bash
cd verify/c9_348
python3 run_348.py         # about 3 min; add --full to regenerate and check all 6,999 LRAT proofs (2.4 hours of CPU time)
python3 stress_348.py
```

Last lines:

```
Theorem 4 replay: all enumerations and sampled SAT cases verified.
stress_348: all assertions held: 2 sharpness witnesses, 1 boundary colouring, 7 mutants rejected
```

## What is not checked by code

The classification of Bohman, Holzman and Natarajan and the general-d argument of Theorem 1 (the code checks d = 3, 4); the reductions of Section 6 for Theorem 4 (choice of cases, linked components, Lemmas 7 and 8, the final colouring), which are proved in the paper; the SAT solver itself is not trusted (each SAT verdict used was checked by cake_lpr when it was produced), but the propositional encodings and the short counting step of Lemma 5 (`l43.outside_groups`, `outside_groups_z`; 2,886 cases and 675 subcases rest on it alone, and `run_348.py` recomputes it for every one) are part of the trusted base. The 6,999 LRAT proofs are not in the archive: `logs/` records for every case its method; a SAT case or subcase was recorded only after cake_lpr printed `s VERIFIED UNSAT`, and its record carries a 16-hex-digit prefix of the SHA-256 hash of its formula (count cases carry the number of pairs outside T0 ∪ Tb); `run_348.py` regenerates and checks a random sample, and `run_348.py --full` regenerates and checks all of them; without `--full`, the unsampled SAT verdicts are the logged results; Lemma 2 in general (checked on 5 codes), Proposition 2, Lemma 11 in general (checked on explicit sets), the averaging step for Theorem 5 and the reductions in the proof of Theorem 3, which are proved in the paper. The certificates were found by floating-point solvers and rounded; only the rounded certificates are checked and used.
