# Assuming abc, the k-Free Values of a Squarefree Integer Polynomial Have the Euler-Product Density: A Lean 4 Formalization of Granville's Method

**Author:** Aditya Reddy Pullagurla (`decomposition.ai`)  
**Date:** December 23, 2026  
**DOI:** https://doi.org/10.5281/zenodo.25544788  
**Status:** Preprint, not peer reviewed.

Standalone, pure-Mathlib Lean 4 (`leanprover/lean4:v4.34.1`) formalization of the exact asymptotic density theorem for squarefree values of univariate integer polynomials (Andrew Granville, 1998, *IMRN*, doi:10.1155/S1073792898000592, Theorem 1, in the case $B' = 1$ where no prime square divides every value of the polynomial) together with its $k$-free ($k \ge 2$) density extension and exact infinitude equivalence via Granville's method, conditional on the classical integer $abc$ conjecture, accompanied by unconditional sharpness counterexamples, a preprint (`paper/main.pdf`), and an independent pure-stdlib Python verification and stress-testing suite.

## Main Results (`lean/GranvilleSquarefree/`)

Every conditional theorem is stated explicitly as a Lean 4 implication `ClassicalABCStatement -> ...` without importing `openai/math`. In `lean/AxiomCheck.lean`, Lean verifies by `rfl` that our 8 interface definitions match verbatim inline copies of the comparator definitions from `OAI.NumberTheory.ABC` (`lean/ComparatorChallenges/ClassicalABC.lean`) and `OAI.QuarticPowerFree` (`lean/ComparatorChallenges/PowerFreeValues.lean`, commit `0a7d702ba75d`, December 12, 2026; OpenAI's proof of $abc$ has not been peer reviewed by human mathematicians). The project imports only Mathlib (`d13f23b723b8a846827a245b89c10fc7d3f11612`), contains zero `sorry`, zero `admit`, zero `native_decide`, and zero custom axioms, and checks cleanly under `lake env leanchecker GranvilleSquarefree`.

| Module | Lines | Core Declarations |
| --- | ---: | --- |
| `lean/GranvilleSquarefree/Defs.lean` | 307 | `radical`, `ClassicalABCStatement`, `PowerFree`, `rho`, `countNat`, `count`, `LocallyAdmissible`, `localFactor`, `densityConstant`, `abc_int_add_eq_const` |
| `lean/GranvilleSquarefree/Belyi.lean` | 1,005 | `exists_belyi_poly` (elementary polynomial Belyi's theorem over $\mathbb{Q}$), `belyi_radical_decomp` ($\deg R = \deg P + 1$, $F \mid R$, $P(1-P) \mid R^{2 \deg P}$) |
| `lean/GranvilleSquarefree/RadicalBound.lean` | 388 | `granville_radical_lower_bound` (self-contained re-formalization of $\mathrm{rad}(|F(n)|) \gg_{\varepsilon, F} n^{\deg F - 1 - \varepsilon}$) |
| `lean/GranvilleSquarefree/LocalDensity.lean` | 745 | Hensel lifting (`rho_prime_pow_le_of_squarefree`), `multipliable_localFactor`, `densityConstant_eq_zero_of_not_admissible`, `densityConstant_pos_iff`, CRT truncated density |
| `lean/GranvilleSquarefree/Density.lean` | 1,050 | Shifted-product pigeonhole tail bound, `granville_kfree_density_tendsto`, `granville_kfree_density_isLittleO`, `granville_squarefree_density_tendsto`, `granville_kfree_infinite_iff`, `granville_squarefree_infinite_iff` |
| `lean/GranvilleSquarefree/Sharpness.lean` | 173 | Unconditional `sharpness_non_squarefree_X_sq`, `sharpness_k_eq_one_X`, `locally_obstructed_quartic_example` ($X^4 + 3X^2 + 8$) |
| `lean/GranvilleSquarefree.lean` & `lean/AxiomCheck.lean` | 78 | Library umbrella import, 8 `rfl` inline-copy comparator checks, and `#print axioms` audit on all 15 audited theorems |

`Belyi.lean` is a re-formalization: OpenAI's `exists_belyi` (`openai/math`, commit `0a7d702ba75d`, `lean/OAI/NumberTheory/Vojta/Unbounded/BelyiPolynomial.lean`, line 268) already formalizes the same content (a Belyi polynomial $R$ with $R(R-1) = R'E$, $\deg E = \deg R + 1$, $R(R-1) \mid E^{2\deg R}$ and $E$ vanishing on a given finite set), and `lana-agents/belyi` formalizes the polynomial reduction (`exists_aeval_mem_and_critVal_mem_zeroOne`, `Belyi/Polynomial/ReductionCombined.lean`, line 39), which is the statement of our `exists_belyi_poly`, as is `exists_polynomial_aeval_mem_criticalValues_subset` in `TauCetiProject/TauCeti` (`TauCeti/Algebra/Polynomial/Belyi.lean`). `granville_radical_lower_bound` is Granville's Corollary 1 (1998).

Total Lean source: 8 files, 3,746 lines (source only; no `.lake/` caches shipped).

## Archive Layout

- `lean/` — standalone Lean 4 (`v4.34.1`) Lake project (`GranvilleSquarefree.lean`, `GranvilleSquarefree/*.lean`, `AxiomCheck.lean`, `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`).
- `paper/` — LaTeX source (`paper/main.tex`) and compiled preprint (`paper/main.pdf`).
- `verify/` — pure-stdlib Python verifier (`verify/verify.py`) and independent stress/mutation suite (`verify/stress.py`).
- `reproduce.sh` — end-to-end checksum, Python, and Lean 4 replay script.
- `PRIOR_WORK_SWEEP_2026-12-14.md` — dated prior-work search log (2026-12-14, with the repeated search of 2026-12-23 at the end).
- `logs/` — fresh-unzip replay logs (`lean_replay.log`, `axioms.log`, `verify.log`, `stress.log`, `python39_isolated.log`, `optimized_refused.log`, `checksums.log`).
- `SHA256SUMS` — SHA-256 manifest for all files in the archive.
- `LICENSE` — MIT for original code; CC BY 4.0 for original text and logs.

## Reproduction and Verification

Reference hardware and software: Apple M5 Max (128 GB unified memory), Lean `4.34.1` (`leanprover/lean4:v4.34.1`), Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`, Python `3.12.13` and macOS system Python `3.9.6`.

### Quick Checksums and Full Replay

```sh
bash reproduce.sh            # checksums + Python verify/stress/-O + Lean build/leanchecker/AxiomCheck
bash reproduce.sh --python   # checksums + Python verify/stress/-O only
bash reproduce.sh --lean     # checksums + Lean build/leanchecker/AxiomCheck only
```

### 1. Lean 4 Build, Kernel Check, and Axiom Audit

```sh
cd lean
lake build
lake env leanchecker GranvilleSquarefree
lake env lean AxiomCheck.lean
```

Expected outputs (archived in `logs/lean_replay.log` and `logs/axioms.log`):
- `lake build` completes all 8,931 jobs with exit code `0`, zero errors, and zero warnings (reference runtime: 110.46 s; Mathlib cache can be fetched via `lake exe cache get`).
- `lake env leanchecker GranvilleSquarefree` exits with code `0` (reference runtime: 23.48 s).
- `lake env lean AxiomCheck.lean` exits with code `0`, verifies by `rfl` all 8 definitions against verbatim inline copies of the comparator definitions from `OAI.NumberTheory.ABC` and `OAI.QuarticPowerFree`, and prints exclusively `[propext, Classical.choice, Quot.sound]` for all 15 audited theorems (reference runtime: 8.87 s).
- Lean mutation tests (`logs/lean_replay.log`): 3/3 tampered inputs rejected.

### 2. Independent Pure-Stdlib Python Verifier and Stress Suite

```sh
python3 -B -I verify/verify.py
python3 -B -I verify/stress.py
python3 -B -I -O verify/verify.py    # expected: non-zero exit (RuntimeError: refuses -O)
python3 -B -I -O verify/stress.py    # expected: non-zero exit (RuntimeError: refuses -O)
```

Expected outputs and reference runtimes:
- `verify/verify.py`: verifies 6 exact $\mathbb{Q}[X]$ Polynomial Belyi certificates (via polynomial GCD/division), 5 exact Sylvester resultant conductors, 73 exact Hensel lifting identities, the local obstruction of $X^4 + 3X^2 + 8$, and 6 empirical $k$-free counts vs. floating-point truncated Euler products (`p <= 1000`); final line starts with `[VERIFIED] ALL ASSERTIONS (6 Belyi certs, 5 resultant checks, 73 Hensel checks, 6 empirical checks)`. Runtime: 52.21 s on Python `3.12.13`, 158.20 s on isolated `/usr/bin/python3` `3.9.6`. This script checks concrete algebraic certificates and finite-range counts; it does not check the Lean 4 proof.
- `verify/stress.py`: independently re-verifies all 6 Belyi certificates via exact fraction-free Bareiss--Sylvester determinants, exact Lagrange interpolation of critical-value and root-value resultants, and Sylvester matrix rank (zero calls to `verify.py`'s polynomial division/GCD routines), plus 68 independent Newton--Hensel recomputations, 5 independent full-factorization count checks, 4 boundary/excluded cases, 11/11 rejected live mutations (9 Belyi corruptions rejected by both verifiers, including $P(X) = X^2$ for $F(X) = X^2 + 1$, plus 1 incomplete resultant conductor and 1 ramified Newton--Hensel invocation), `-O` refusal checks on both scripts, and an 8-file (3,746-line) Lean source scan with zero forbidden tokens; final line starts with `[VERIFIED] STRESS SUITE COMPLETE`. Runtime: 0.85 s on Python `3.12.13`, 0.73 s on Python `3.9.6`.

## AI Disclosure

Text and code were produced with substantial help from AI systems; the author directed the work.
