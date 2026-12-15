# Weyl-invariant degree spectra for packing–covering cusps on the BCC lattice, E₈ and the Leech lattice Λ₂₄, with smooth polynomial convex bodies (computer-assisted)

Preprint, not peer reviewed.
Author: Aditya Reddy Pullagurla (decomposition.ai). Date: 2026-12-06. Reserved DOI: 10.5281/zenodo.24889171.

## Contents

- `paper/paper.md`, `paper/weyl-cusps-bcc-e8-leech.pdf` – the manuscript (Theorems 1–4, proofs, verification, scope and limits, references).
- `verify/verify_py.py` – exact verifier, Python 3 standard library only (`int`, `fractions.Fraction`).
- `verify/verify_cpp.cpp` – separately written exact verifier, C++17 with its own big-integer and big-rational classes.
- `verify/run_tamper_tests.py` – 14 corrupted copies of the certificate; each must be rejected by both verifiers.
- `verify/certs/certificates.json` – the certificate bundle both verifiers recompute and compare field by field.
- `verify/run_all.sh` – runs the two verifiers, the tamper tests and the Lean file.
- `lean/WeylCusps.lean` – Lean 4 (core library only, no Mathlib): finite integer and rational identities and two universal integer polynomial inequalities. It does not formalise Euclidean space, norms, lattices, spherical harmonics or Voronoi polytopes.
- `logs/run_all.log` – output of `bash verify/run_all.sh` run from the unzipped archive.
- `REFEREE.md` – independent referee reports (Round 1, Round 2); `SELF_CHECK.md` – record of changes and checks.

## Results (scope exactly as in the paper)

1. **Theorem 1 (BCC lattice, Euclidean 3-ball).** A first-order upper bound on $\gamma^*(K_\varepsilon)-\sqrt{5/3}$ with full $\mathrm{SL}_3(\mathbb{R})$ lattice relaxation, and strict positivity of the normalised kernel norm $\mathcal{N}_{\mathrm{BCC}}(2\ell)$ for every even $2\ell\ge4$ (minimum $188847548819188959079/8609344200000000000000\approx0.0219351840$ at $2\ell=18$). Consequence: a strictly negative first-order derivative for every nonzero single-degree even harmonic $\psi\in\mathcal{H}_{2\ell}(S^2)$, $2\ell\ge4$. This is not a proof of full local maximality over multi-degree perturbations.
2. **Theorem 2 (E₈).** 𝒩_E8(2ℓ) = 0 exactly for 2ℓ ∈ {2, 4, 6, 10}; an exact orthogonal splitting ℋ₄(S⁷) = V₈₄ ⊕ K₂₁₀ at fixed (undeformed) E₈ with derivative +(7/8)√2 on the standard quartic and −√2/8 on an explicit integer harmonic ψ₄\* ∈ K₂₁₀.
3. **Theorem 3 (E₈, smooth L₈ body).** γ(K_c⁽⁸⁾, E₈) = √2 ((160+19c)/(160+26c))^(1/8), decreasing in c, limit (152/13)^(1/8) ≈ 1.3598391156. This is a bound for a non-spherical body, not for the Euclidean 8-ball.
4. **Theorem 4 (Leech lattice, smooth $L_{12}$ body).** $(6968/129)^{1/12}\le\gamma(K_\infty^{(24)},\Lambda_{24})\le(506/9)^{1/12}\approx1.3990256187<\sqrt2$, from one degree-10 sum-of-squares identity plus a Bernstein certificate.

Recalled facts used without re-proof: the Venkov (1984) design property of E₈ and Λ₂₄ shells (the E₈ 7-design case is also verified here by computation; Venkov's paper was not read) and the Conway–Parker–Sloane (1982) covering radius √2 of Λ₂₄.

## How to verify

Tested on an Apple M5 Max (macOS), Python 3.9.6, Apple clang 21.0.0, Lean 4.36.0, single-threaded. Requires `python3`, `g++` or `clang++` with C++17, and `lean` (set `LEAN_BIN` if it is not at `~/.elan/bin/lean`).

```bash
bash verify/run_all.sh
```

Expected: every stage exits 0; the last line is `=== ALL FOUR INDEPENDENT VERIFICATION LAYERS COMPLETED WITH EXIT 0 ===`. Runtime about 5 min 20 s wall time (measured 5 min 20.9 s from the unzipped archive). The expected output is in `logs/run_all.log`.

What the code checks: finite exact (integer and rational) identities, matrix ranks mod primes and exact integer Gram identities, Gegenbauer and Legendre coefficient positivity for the listed degrees, tail-bound arithmetic, Coxeter-alcove vertex norms, Golay-code and Leech minimal-vector enumeration, and the SOS and Bernstein identities, with exact equality against every field of the certificate. What it does not check: the analytic steps proved on paper (implicit function theorem, Laplace-integral and Gegenbauer decay bounds, convexity and smoothness, compactness arguments) and the recalled external facts.
