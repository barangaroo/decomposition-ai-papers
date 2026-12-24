# One genus-14 Hurwitz surface strictly locally maximizes the first Laplace eigenvalue on Teichmüller space; another is a saddle point (computer-assisted)

Version 2, 24 December 2026. DOI: 10.5281/zenodo.25574274. New version of doi:10.5281/zenodo.24834842 (version 1, 4 December 2026). Author: Aditya Reddy Pullagurla (decomposition.ai). Preprint, not peer reviewed.

## What this is

The paper (`paper/genus14-hurwitz-lambda1-dichotomy-v2.pdf`, Markdown source beside it) treats two of the three genus-14 Hurwitz surfaces: $X^{(1)}$ (prime ideal $(13,\eta-7)$, isometry group $\mathrm{PGL}_2(\mathbb{F}_{13})$) and $X^{(3)}$ (prime ideal $(13,\eta-10)$, isometry group $\mathrm{PSL}_2(\mathbb{F}_{13})\times C_2$), where $\eta=2\cos(2\pi/7)$. It proves:

- $X^{(1)}$ has a neighbourhood $U$ in the Teichmüller space $\mathcal{T}_{14}$ with $\lambda_1(X)<\lambda_1(X^{(1)})$ for all $X\in U\setminus\{X^{(1)}\}$;
- every neighbourhood of $X^{(3)}$ contains surfaces with larger and with smaller $\lambda_1$;
- $\lambda_1(X^{(1)})\in[0.9097654,0.9106422]$ with multiplicity 12, and $\lambda_1(X^{(3)})\in[0.7467653,0.7473788]$ with multiplicity 7.

The proof is computer-assisted. The numerical inequalities are certified by the programs in `verify/`. The analytic framework is proved on paper; Section 5 of the paper lists the steps the code does not check. The neighbourhood is not quantified, global maximality is not claimed, and the third genus-14 Hurwitz surface is not treated.

## Changes in version 2

Version 1 had one gap in its certification; its conclusions hold, but its printed constants were not certified as stated.

1. The gap: version 1 treated the closed-form representation matrices as exact representations. They are not: for $14_{k1},14_{k2},14_{k4},14_{k5}$ products along two words for the same element differ by up to $7\times10^{-16}$, for reasons we do not know. Version 2 certifies that every closed-form matrix used lies within $\omega\le10^{-12}$ of an exact orthogonal representation and widens all intervals accordingly (paper, Section 3.7, Lemmas G and H).
2. The per-cell quadrature rule of version 1 (midpoint value plus second-order terms in $u^2$ and $w^2$) had no written derivation. It is valid, and the paper now derives it (Section 3.2). Version 2 uses a more conservative rule with an extra mixed-term enclosure $\pm\sup_{\rm cell}|c_{11}|\,h_s^2h_v^2$, also derived there; this loosens some constants slightly.

All constants were recomputed; some changed by more than rounding (the paper's section "Changes in version 2" lists them). For example $\lambda_1(X^{(1)})\in[0.9097654,0.9106422]$ (was $[0.9097659,0.9106417]$), cone slope $0.0057530$ (was $0.0057570$), $\tau_{13^+}\le-0.0005882$ (was $-0.0006077$), $\tau_{12_{c2}}\le-0.0007118$ (was $-0.0007267$), $\tau_{12_3^+}\ge0.0015604$ (was $0.0015633$). The new programs are `verify/certify_reps_hurwitz14.py`, `verify/rep_stability_hurwitz14.py`, `verify/check_constants_hurwitz14.py` and `verify/stress.py`. The C certifier gained a self-test of its cell rule.

## Contents

- `paper/`: paper source (Markdown), PDF, and `figures/` (TikZ source and PDF of Figure 1).
- `data/hurwitz14_certificates.json`: the witness (candidate eigenvalues, coefficients of the eigenmodes, quadratic-differential and PDE approximations, integer seeds for the invariant tensors, rational trial scalars). Everything else is recomputed at verification time.
- `verify/certify_hurwitz14_core.c`: integer-only C99 interval certifier (fixed point, scale $2^{56}$, 128/256-bit arithmetic, no floating-point types, no libm; 16 POSIX threads with deterministic reduction). `--self-test` runs only the self-test of the cell rule.
- `verify/hurwitz14_reps.py`: closed-form real orthogonal representations of $\mathrm{PGL}_2(\mathbb{F}_{13})$ and $\mathrm{PSL}_2(\mathbb{F}_{13})$ in `mpmath.iv`.
- `verify/certify_reps_hurwitz14.py`, `verify/rep_stability_hurwitz14.py`: the stability certificate (Lemma G).
- `verify/verify_hurwitz14_dichotomy.py`: main verifier. It makes exact symbolic checks (SymPy) and outward-rounded interval checks (`mpmath.iv`, 35 digits), drives the C certifier and evaluates 24 sample integrands independently of it. It asserts every inequality of Theorems 1–5 and runs 12 mutation tests.
- `verify/check_constants_hurwitz14.py`: asserts that 41 printed lines of the main verifier equal those of the version 2 run (a regression check, not a proof).
- `verify/cleanroom/cleanroom_hurwitz14.py`: a second checker with no shared code. It covers the algebra, torsion-freeness and systole bounds, characters and decompositions over $\mathrm{PSL}_2(\mathbb{F}_{13})$, the triangle eigenvalue bounds and both heat-trace bounds. It does not recompute the quadratures, residuals, splitting constants or second-order bounds, and it does not exercise the cell rule.
- `verify/stress.py`: stress tests (7 mutations of the new safeguards, exact rechecks of the cell rule and of the constants of Lemmas G and H).
- `verify/run_all.sh`: runs every check except the stress tests.
- `tools/generate_hurwitz14_certificates.py`: the floating-point program (NumPy/SciPy) that produced the witness. It is not part of the proof and is not run by `run_all.sh`.
- `PRIOR_WORK_SWEEP_2026-12-23.md`: the literature search made for version 2.
- `logs/`: logs of the runs from a fresh unzip of this archive.

## How to verify

Requirements: `clang` with POSIX threads, `nm`, `shasum`, and Python 3 with NumPy, SymPy and mpmath. The recorded runs used Apple clang 21.0.0, Python 3.9.6, NumPy 2.0.2, SymPy 1.14.0 and mpmath 1.3.0 on an Apple M5 Max.

    shasum -a 256 -c SHA256SUMS
    PY=python3 bash verify/run_all.sh
    cd verify && python3 stress.py

Set `PY` to an interpreter that imports NumPy, SymPy and mpmath. Each "PASS" or "OK" line is printed only after the assertions it reports have succeeded. A failed assertion stops the run with a nonzero exit code. Every Python program refuses to run under `python -O`.

Recorded run times (fresh unzip, machine shared with other jobs): `run_all.sh` 318 s in total (stability certificate 56 s, main verifier 257 s, second checker 2 s); `stress.py` 25 s.

## Expected output

    run_all.sh:  ALL STEPS EXITED 0
    stress.py:   STRESS PASSED: rejected 7 mutations, per-cell rule exact on 500 polynomials, Lemma G and H constants and cone constants rechecked

## What is checked and what is not

Checked by code: the algebraic statements of Theorem 1 (exactly, except that the closed-form representation matrices and invariant tensors are checked in interval arithmetic), the stability certificate of Lemma G and the widening of Lemma H, the constants of the triangle eigenvalue bounds, all interval inequalities of Theorems 2–5, the outward rounding of every printed bound, the self-test of the cell rule, and the mutation tests.

Not checked by code (proved on paper): the spectral theorem and pre-trace formula, McKean's heat-kernel formula and Lemma A, the ball counting, Lemmas B–H, the derivation of the cell rule, the Bochner identity and mean-value inequality, the maximum principle, and the Ahlfors chart, Rellich and Kato reduction of Section 3.6. The new parts of version 2 (the cell rule, Lemmas G and H) were checked by AI review only.

## Licence

Text: CC BY 4.0. Code and data: MIT. See `LICENSE`. SHA256SUMS covers every other file in this archive.

Text and code were produced with substantial help from AI systems; the author directed the work.
