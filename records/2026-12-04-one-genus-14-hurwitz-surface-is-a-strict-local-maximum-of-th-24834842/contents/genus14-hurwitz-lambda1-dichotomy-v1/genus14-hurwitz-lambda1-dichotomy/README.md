# One genus-14 Hurwitz surface is a strict local maximum of the first Laplace eigenvalue on Teichmüller space, and another is a saddle point (computer-assisted)

Version 1, 4 December 2026. Author: Aditya Reddy Pullagurla (decomposition.ai). DOI: 10.5281/zenodo.24834842. Preprint, not peer reviewed.

## What this is

The paper (`paper/genus14-hurwitz-lambda1-dichotomy.pdf`, source `.md`) treats two of the three genus-14 Hurwitz surfaces, $X^{(1)}$ (prime ideal $(13,\eta-7)$, isometry group $\mathrm{PGL}_2(\mathbb{F}_{13})$) and $X^{(3)}$ (prime ideal $(13,\eta-10)$, isometry group $\mathrm{PSL}_2(\mathbb{F}_{13})\times C_2$), $\eta=2\cos(2\pi/7)$. It proves:

- $X^{(1)}$ has a neighbourhood $U$ in the Teichmüller space $\mathcal{T}_{14}$ with $\lambda_1(X)<\lambda_1(X^{(1)})$ for all $X\in U\setminus\{X^{(1)}\}$;
- every neighbourhood of $X^{(3)}$ contains surfaces with larger and with smaller $\lambda_1$;
- $\lambda_1(X^{(1)})\in[0.9097659,0.9106417]$ with multiplicity 12, and $\lambda_1(X^{(3)})\in[0.7467653,0.7473788]$ with multiplicity 7.

The proof is computer-assisted: the numerical inequalities are certified by the programs in `verify/`; the analytic framework is proved on paper (Section 5 of the paper lists the steps the code does not check). The neighbourhood is not quantified, global maximality is not claimed, and the third genus-14 Hurwitz surface is not treated.

## Contents

- `paper/` – paper source (Markdown) and PDF.
- `data/hurwitz14_certificates.json` – witness: candidate eigenvalues, coefficients of the eigenmode, quadratic-differential and PDE approximations, integer seeds for the invariant tensors, rational trial scalars. Everything else is recomputed at verification time.
- `verify/certify_hurwitz14_core.c` – integer-only C99 interval certifier (fixed point, scale $2^{56}$, 128/256-bit arithmetic, no floating-point types, no libm; 16 POSIX threads with deterministic reduction).
- `verify/hurwitz14_reps.py` – closed-form real orthogonal representations of $\mathrm{PGL}_2(\mathbb{F}_{13})$ and $\mathrm{PSL}_2(\mathbb{F}_{13})$ in `mpmath.iv`.
- `verify/verify_hurwitz14_dichotomy.py` – main verifier: exact symbolic checks (SymPy), outward-rounded interval checks (`mpmath.iv`, 35 digits), drives the C certifier, evaluates 24 sample integrands independently of it, asserts every inequality of Theorems 1–5, runs 12 mutation tests.
- `verify/cleanroom/cleanroom_hurwitz14.py` – a second, independently written checker (no shared code). It covers the algebra (order, reductions mod $\mathfrak{p}_r$, group generation), torsion-freeness and systole bounds, characters and Eichler decompositions over $\mathrm{PSL}_2(\mathbb{F}_{13})$ only, the triangle eigenvalue bounds, and both heat-trace bounds (separate code, but the same method as the paper: Lemma A and ball counting). The $\mathrm{PGL}_2(\mathbb{F}_{13})$-level splitting at $X^{(1)}$ ($13^-$ in $Q_1$ versus $13^+$ in $Q_2$, used in Theorem 4) is checked only by the main verifier. It does not recompute the quasimode residuals, quadratic-differential bounds, splitting constants or second-order bounds.
- `verify/run_all.sh` – runs everything.
- `tools/generate_hurwitz14_certificates.py` – the floating-point program (NumPy/SciPy) that produced the witness. Not part of the proof and not run by `run_all.sh`; to rerun it, put `verify/` on `PYTHONPATH` (it imports `hurwitz14_reps`).
- `logs/fresh_unzip_run.log` – log of the run from a fresh unzip of this archive.

## How to verify

Requirements: `clang` with POSIX threads (tested: Apple clang 21.0.0), Python 3 with `sympy` and `mpmath` (non-standard-library dependencies; tested: Python 3.12.13, SymPy 1.14.0, mpmath 1.3.0), and `nm`, `shasum`.

```
bash verify/run_all.sh            # or: PY=/path/to/python bash verify/run_all.sh
```

Expected: the main verifier ends with `[PASS] 12/12 targeted non-vacuous adversarial mutations REJECTED!`, the second checker prints `ALL INDEPENDENT CLEAN-ROOM CHECKS COMPLETED.`, and the script ends with `ALL STEPS EXITED 0`. Each "PASS"/"OK" line is printed only after the corresponding assertions succeed; a failed assertion stops the run with a nonzero exit code. Printed totals are computed from unrounded intervals, so sums of printed components may differ in the last digit.

Runtime of the logged run (fresh unzip; Apple M5 Max, Apple clang 21.0.0, Python 3.12.13, SymPy 1.14.0, mpmath 1.3.0): 174 s wall time in total; main verifier 171 s (C certifier 80.0 s on 16 threads, the rest single-threaded Python including the 12 mutation tests); second checker 1 s.

## What is checked and what is not

Checked by code: the algebraic statements of Theorem 1 (exactly, except that the relations of the explicit representation matrices and the invariant tensors are checked in interval arithmetic), the constants of the triangle eigenvalue bounds, all interval inequalities of Theorems 2–5 (partition of unity, overlap mismatches, quasimode residuals, heat-trace bounds, quadratic-differential bounds, splitting integrals, second-order bounds), outward rounding of every printed bound, and the mutation tests.

Not checked by code (proved on paper): the spectral theorem and pre-trace formula, McKean's heat-kernel formula and Lemma A, the ball counting, Lemmas B–E (triangle eigenvalue bounds, second-order trace formula, variational bounds), the Bochner identity (Lemma F) and mean-value inequality, the maximum principle, and the Ahlfors chart / Rellich / Kato reduction of Section 3.6.

## Packaging changes to the code

Relative to the project's working copy: the path of the witness file in the main verifier now points to `data/`; in the main verifier one docstring was shortened, informal comments were removed and two printed [PASS] labels were reworded (no logic changed); in the second checker informal comments were removed, the absolute path was made relative and a simulation of a superseded rounding issue in an earlier version of the C quadrature grid (it did not read or check the released code) was removed. No mathematical check was changed.

## Licence

Text: CC BY 4.0. Code and data: MIT. See `LICENSE`.

Text and code were produced with substantial help from AI systems; the author directed the work.
