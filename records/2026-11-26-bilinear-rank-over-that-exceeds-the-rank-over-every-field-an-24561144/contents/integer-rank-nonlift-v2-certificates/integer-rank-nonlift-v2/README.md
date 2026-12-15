# Bilinear rank over Z exceeding the rank over every field, and 2-adic non-liftability (v2)

Verification files and certificates for Version 2 of the paper of the same name (A. R. Pullagurla, 2026; Zenodo concept DOI `10.5281/zenodo.24529725`).

## Results

### Included from Version 1
- **Rank over ℤ:** `R_ℤ(ℤ[x]/(x⁴+1)) = 9` (also over `ℤ₂` and `ℤ/4`). Over `ℚ` the rank is `7`, and over every finite field it is `≤ 8`.
- **Rank over ℤ:** `R_ℤ(ℤ[∛2]) = 6`. Over `ℚ` and over every `F_p` the rank is `5`.
- **Never lift:** the five known rank-47 schemes for `4×4` matrix multiplication over `F₂` never lift to any ring in which `2 ≠ 0` locally (all ramification indices).
- **Do not lift for e ≤ 2:** the `F₂` schemes `4×4×5:60`, `4×5×5:73`, and `4×5×6:89` (two orbits) do not lift to `O/(π^{e+1})` for ramification `e = 1, 2`.
- **Remark:** `⟨2,2,2⟩_ss` has rank `6` over `F₂` and over `ℤ`.

### New in Version 2
- **Quintic 2-Eisenstein lower bound & `[12, 13]` interval:** for all `16` mod-4 Eisenstein deformations `(ℤ/4)[y]/(y⁵ − 2f(y))` (`f(0) = 1`) and every monic 2-Eisenstein quintic `g ∈ ℤ[y]` (in particular `ℤ[y]/(y⁵ − 2)`), `12 ≤ R_R(R[y]/(g)) ≤ 13` over every commutative ring `R` mapping to `ℤ/4` (`ℤ`, `ℤ₂`, `ℤ/4`). By contrast, `R_ℚ(ℚ[y]/(y⁵−2)) = 9`, `R_{F₂}(F₂[y]/(y⁵)) = 11`, and `R_{F_p}(F_p[y]/(y⁵−2)) ≤ 10` for every odd prime `p`.
- **Exact rank-13 integral upper bound:** explicit exact `ℤ`-scheme for `ℤ[y]/(y⁵−2)` (`data/upper/y5m2_r13_z_scheme.json`, `max|coef| = 6`, verified on `125/125` entries over `ℤ`) derived from Montgomery's (2005) 5-term 13-product Karatsuba-like formula.
- **Complete 32-ring mod-4 dichotomy:** across all `15,434` `H_lift`-orbit rank-1 bases of the `146,944` subspaces of `S₁₁(F₂[y]/(y⁵))` (`1,707,520` decompositions total):
  - `f₀ = 1` (`16` Eisenstein rings): `0 / 15,434` lift (`0 / 1,707,520` without symmetry reduction for `y⁵−2`) `⇒ R_{ℤ/4} ≥ 12`;
  - `(f₀, f₁) = (0, 1)` (`8` rings, e.g. `y⁵−2y`): `5,427 / 15,434` lift `⇒ R_{ℤ/4} = 11`;
  - `(f₀, f₁) = (0, 0)` (`8` rings, e.g. `y⁵`): `15,434 / 15,434` lift `⇒ R_{ℤ/4} = 11`.
- **Small-degree Eisenstein ranks & Covanov Table 6 reconciliation:** exact ranks `3, 6, 9` for `R[y]/(yⁿ−2)` (`n = 2, 3, 4`) over `ℤ/4` and `ℤ` (including `data/upper/y4m2_r9_z_scheme.json`), and reconciliation of Covanov's Table 6 class counts (`220` for `n=4`, `11,424` for `n=5`) as orbits under the one-sided unit subgroup of order `2^{n-1}`.

## Run everything

```sh
./run_all.sh
```

Needs `cc`, `g++` (C++20 with `-pthread`), and `python3` (standard library; `verify/independent/rigid.py` also needs `numpy`). All multi-threaded/multi-process verifiers are capped at `≤ 4` threads/processes, and all verification uses exact integer / `F₂` / `ℤ/4` arithmetic with zero floating-point operations. Reference logs are saved in `logs/`.

### Verification components

1. **v1 Enumeration & lifting** (`verify/independent/cover_enum.c`, `verify/independent/liftcheck.py`): exhaustive `F₂` enumeration and exact `ℤ/4` lifting test for `x⁴+1`, `x⁴−1`, `y³−2`, `y³`, and `⟨2,2,2⟩_ss`.
2. **Upper bounds & `F₃` check** (`data/upper/`, `verify/independent/verify_upper.py`, `verify/independent/f3_y3_rank5.py`): exact `ℤ` verification of `x⁴+1` (rank 9), `y³−2` (rank 6), `y⁴−2` (rank 9), `y⁵−2` (rank 13, Montgomery 2005), `⟨2,2,2⟩_ss` (rank 6), and `F₃[y]/(y³−2)` (rank 5).
3. **v1 Matrix-multiplication schemes** (`data/nonlift/`, `verify/independent/rigid.py`, `verify/search/verify_universal_rigidity.py`, `verify/search/verify_e2_hessian.py`): dual-verified certificates for all nine schemes (`4×4:47` universal rigidity; `4×4×5:60`, `4×5×5:73`, `4×5×6:89` `e ≤ 2` non-liftability).
4. **v2 Quintic C++20 self-certifying verifier** (`verify/quintic/cpp/verify_target_b_full_and_farkas.cpp`): proves `|S₁₀(T₅/F₂)| = 0`, classifies all `146,944` subspaces of `S₁₁(T₅/F₂)`, audits orbit counts (`128`, `658`, `6,960`, `11,424`), verifies all `32` mod-4 rings across `15,434` bases (`284,596` dual vectors), and runs zero-symmetry-reduction Farkas exhaustion over all `1,707,520` decompositions for `y⁵−2`.
5. **v2 Clean-room verifier & tamper tests** (`verify/independent/verify_quintic_tamper_and_ub13.py`): pure Python 3 stdlib, zero shared code. Independently verifies Montgomery's full 5-term formula (`225/225` over `ℤ`) and `y5m2_r13_z_scheme.json` (`125/125` over `ℤ`), re-verifies Farkas duals directly (`A·L = 0` and `⟨A, rhs⟩ = 1` without trusting Gaussian elimination) across all `658` `H_lift` orbits (`15,434` bases), and runs explicit tamper tests (corrupted rank-13 scheme rejected, single-bit Farkas dual flips rejected, positive controls `y⁵` and `y⁵−2y` reconstruct verified `125/125` mod-4 lifts).
6. **v2 Independent pure Python 3 stdlib quintic suite** (`verify/quintic/py_verify/`):
   - `verify_symmetries_and_small_n.py`: exact stabilizers, `H_lift` for `n = 2..5`, isotopy tangent space, and exhaustive small-`n` ranks (`n = 2, 3, 4`).
   - `verify_s10_and_s11_from_scratch.py`: from-scratch `S₁₀ = ∅` and `S₁₁ = 146,944` re-proof, 7-subgroup orbit-stabilizer audit, and 100% set-equality cross-check against the C++20 orbit files.
   - `verify_mod4_lifts_and_farkas.py`: all `15,434` bases, `284,596` dual vectors, 32-ring dichotomy, slice-restriction checks, and explicit `125/125` mod-4 lifts for `y⁵, y⁵−2y, y⁵−2y², y⁵−2y³, y⁵−2y⁴`.

The code was written with substantial AI assistance; correctness rests on the arguments in the paper and these exact checks. License: MIT (code), CC BY 4.0 (paper).
