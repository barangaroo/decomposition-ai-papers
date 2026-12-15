# Macbeath's genus-7 Hurwitz surface is a strict local maximum of $\lambda_1$ in $\mathcal{T}_7$ (computer-assisted)

Version 2, 6 December 2026 (corrective version of version 1 of 4 December 2026). Author: Aditya Reddy Pullagurla (decomposition.ai). Version 1 DOI: 10.5281/zenodo.24829807. Preprint, not peer reviewed.

## What changed relative to version 1

Version 1 certified the numerical inequalities with a per-cell quadrature rule that omitted the mixed second-order Lagrange remainder: on a cell with half-widths $h_s,h_v$ it used the midpoint value plus $c_{20}\int u^2+c_{02}\int w^2$ and dropped the term $\int c_{11}(\xi)\,u\,w$, which is bounded by $\sup|c_{11}|\,h_s^2h_v^2$. The rule was therefore not rigorous. Version 2 adds the enclosure $c_{11}(\text{cell})\cdot[-h_s^2h_v^2,\,h_s^2h_v^2]$ in

- the C99 certifier (`verify/certify_macbeath_core.c`),
- the Python interval recomputation of the 16 integrals (`verify/verify_macbeath_local_max.py`),
- the second checker (`verify/cleanroom/cleanroom_part2.cpp`).

The second checker had the same omission and was corrected in the same way, so it is **not independent of the main certifier on this point**. All conclusions of version 1 still certify, with slightly changed constants (see `paper/` and `CHANGES_V2.md`).

Other changes found by comparing the version-1 code with this archive:

- **Representation-matrix stability certificates (added).** `verify/certify_reps_macbeath.py` (with `verify/rep_stability_macbeath.py`) computes, in exact integer midpoint-radius arithmetic, the orthogonality defect of the generators and the defect on every edge of the Cayley graph of $G$, and from these (Lemmas 1 and 2 of the paper's Section 4.2) asserts that an exact orthogonal representation lies within $\omega=10^{-13}$ of each closed-form matrix used. The C certifier (7206 units of $2^{-56}\ge10^{-13}$, entrywise) and the Python verifier (all derived group computations after the checks of Theorem 1(c)) widen every representation-matrix interval by $\omega$. The invariance and trace tolerances in the Python verifier were relaxed from $10^{-20}$ to $10^{-9}$ accordingly. `--dump-gens` in the C program prints the generator matrices it builds, for the comparison made by the stability script.
- **Tail-bound assertion.** The ESM_1 copy of the verifier asserted the tail decay rate with $1/R_{\max}$ in place of $1/d_0$ (a weaker test than the derivation in Section 3.2 needs). This archive restores the version-1 line with $1/d_0$; the value is $>12$ either way.
- **Second checker mutation tests** run on a $20\times20$ instead of $16\times16$ quadrature grid. After the correction its fixed sanity threshold $\tau<-0.008$ failed on the coarse grid (the certified value on the main grid is $\tau_{9_3^-}\le-0.010341534$); the threshold was kept and the grid refined.
- Removal of a packaging remark from the second checker's driver (comment only). `verify/run_all.sh` keeps its name and now also runs step 2b (representation stability). In the comments of `rep_stability_macbeath.py` and `certify_macbeath_core.c`, "manuscript, Section 6" means Section 4.2 of the paper in `paper/`.
- The witness file `data/macbeath_certificates.json` and the generator `tools/generate_macbeath_certificates.py` are byte-identical to version 1.

## Contents

- `paper/` - paper source (Markdown) and PDF.
- `data/macbeath_certificates.json` - witness: candidate eigenvalues (40-digit decimals), mode lists and coefficients of five polynomial approximations, rational parameters. Everything else is recomputed at verification time.
- `verify/certify_macbeath_core.c` - integer-only C99 interval certifier (fixed point, scale $2^{56}$, 128/256-bit arithmetic, no floating-point types, no libm).
- `verify/verify_macbeath_local_max.py` - main verifier: exact symbolic checks (SymPy), outward-rounded interval checks (`mpmath.iv`, 35 digits), drives the C certifier, recomputes its 16 quadrature integrals in separately written code (same cell rule), asserts every inequality of Theorems 2-5, runs 10 mutation tests.
- `verify/certify_reps_macbeath.py`, `verify/rep_stability_macbeath.py` - representation-matrix stability certificate (added in version 2).
- `verify/test_rule_consistency.py` - exact constants of the cell rule, presence of the mixed term in the three implementations (source scan) and consistency of the widening constants. No mutation test of the verifiers targets the cell rule or the widening (their assertions are inequalities that hold either way). This script does catch some source edits, but the three scans are regular-expression presence checks, so they catch deleting or shrinking the mixed-term lines, a C widening of 0 or too small, and a base representation left unwidened, but not a change elsewhere (for example setting the error term to 0 after the matched lines). No run-time test discriminates the corrected rule from the old one. The rule rests on the derivation in the paper and on review by AI systems only; no human specialist has reviewed it.
- `verify/cleanroom/` - a second implementation (separate code, but the same witness file, the same formulas and, since the correction, the same quadrature rule, so it catches implementation errors, not errors in the mathematics): `cleanroom_part1.py` (algebra and geometry cross-checks in exact arithmetic or 40-50-digit floating point; a cross-check, not a certificate), `cleanroom_part2.cpp` + `cleanroom_driver.py` (integer-only C++17 interval certifier, scale $2^{52}$, different grids and tensor seeds, 6 mutation tests). It uses the closed-form representation matrices without the widening.
- `verify/run_all.sh` - runs everything.
- `tools/generate_macbeath_certificates.py` - the floating-point program that produced the witness. Not part of the proof.
- `logs/` - logs of the replay of this archive from a clean copy (`replay_v2.log`).

## How to verify

Requirements: `clang` and `clang++` (tested: Apple clang 21.0.0), Python 3 with `sympy` and `mpmath` (non-standard-library dependencies; tested: Python 3.12.13, SymPy 1.14.0, mpmath 1.3.0), and `nm`, `shasum`. NumPy is optional: `rep_stability_macbeath.py` uses it only to speed up exact integer matrix products when it is installed; the logged run used an interpreter without NumPy.

```
bash verify/run_all.sh            # or: PY=/path/to/python bash verify/run_all.sh
```

Expected: the main verifier prints `ALL 10/10 TARGETED MUTATION TESTS PASSED!`, part 1 prints `CLEAN-ROOM PART 1 COMPLETE — ALL CHECKS PASSED.`, part 2 prints `ALL CLEAN-ROOM PART 2 CHECKS PASSED ... 6/6 TARGETED MUTATIONS REJECTED.`, and the script ends with `ALL STEPS EXITED 0`. Each "PASS"/"PASSED" line is printed only after the corresponding assertions succeed; a failed assertion stops the run with a nonzero exit code. The line `CLEANROOM_V2 FATAL: d7_cos0` in the log is the expected stderr output of the first mutation test of part 2.

Runtime of the logged replay (`logs/replay_v2.log`; copy of the archive in a fresh directory, Python 3.12.13 run with `-I`, no NumPy; Apple M5 Max, Apple clang 21.0.0; the machine was shared with other jobs): 341 s wall time in total. Main verifier 284 s (207 s for the full verification: 103 s for the symbolic Theorem 1 part, 65 s for the C certifier, 39 s for the separately coded Python recomputation of the 16 integrals; the rest for the 10 mutation tests); representation stability certificate 2 s; second implementation part 1: 8 s, part 2: 43 s (6 s for the certification itself). Run times depend on the machine and its load: an earlier replay of this code (before the one-line change to the tail assertion) took about 1,570 s in total on a heavily loaded machine, so expect anything from about 5 to about 26 minutes.

## What is checked and what is not

Checked by code: all algebraic statements of Theorem 1 (exactly, except that the relations of the explicit representation matrices are checked in interval arithmetic, and that an exact representation within $10^{-13}$ of them is certified by the stability script), all interval inequalities of Theorems 2-5 (partition of unity, overlap mismatches, quasimode residuals, heat-trace bound, quadratic-differential bounds, splitting integrals, second-order trace bounds), outward rounding of every printed bound, and the mutation tests.

Not checked by code (proved on paper): the spectral theorem and pre-trace formula, the heat-kernel formula and Lemma A, the mean-value inequality, the maximum principle, the variational resolvent bound, the second-order perturbation formula, the mixed-term bound of the quadrature rule and Lemmas 1 and 2 on representation stability (the code checks their hypotheses), and the Ahlfors chart / Kato reduction of Section 3.6.

## Licence

Text: CC BY 4.0. Code and data: MIT. See `LICENSE`.

Text and code were produced with substantial help from AI systems; the author directed the work.
