# χ(ℝ¹⁰) ≤ 31213

An explicit 31213-coloring (31213 = 13·7⁴) of 10-dimensional Euclidean space with no two
points at distance 1 of the same color. It improves χ(ℝ¹⁰) ≤ 45619 = 19·7⁴
(Ivanov–Glushkova, arXiv:2609.20436, 2026). A second coloring with 38416 colors has a
wider margin.

Announced as a candidate in https://doi.org/10.5281/zenodo.24521545. The files in
`data/committed/` are byte-identical to the ones whose SHA-256 values that record lists,
and `data/certificate_k*.json` use exactly their L and S.

## Verify it (under a second each, no dependencies)

```bash
python3 verify/verify_fib.py data/certificate_k31213.json 10001/10000
python3 verify/verify_fib.py data/certificate_k38416.json 101/100
```

Python 3.8+ standard library only; every decision is exact (`fractions.Fraction`).
Expected last lines:

```
VERIFIED: chi(R^10) <= 31213   [...]
VERIFIED: chi(R^10, [1, l]) <= 31213 for l = 10001/10000   [exact arithmetic]
```

(the optional second argument also checks the interval statement χ(ℝ¹⁰, [1, ℓ]) ≤ k).

## The construction

L = [[B₁, G], [0, B₂]] with B₁ = (23151/50000)·E, E a basis of E₈ (minimal norm 2), a
shear G ∈ ℚ^{8×2} and a planar base B₂ (exact values in `paper/main.tex` and in the
certificate). Colors are the cosets of S ℤ¹⁰, index 31213, quotient (ℤ/7)³ × ℤ/91.

| | k = 31213 | k = 38416 |
|---|---|---|
| diam(V)² ≤ | 0.999897481628 | 0.987226433158 |
| min distance between same-colored cells ≥ | 1.0000580876 | 1.0066750552 |
| same-colored vectors certified (|s|² ≤ 4) | 450 | 522 |

## What the verifier checks

1. |det S| = k; L is a basis and is block upper triangular.
2. B₁ᵀB₁ = t·M with M integral, det M = 1 and even diagonal, so B₁ℤ⁸ = √t·E₈ and its
   covering radius² is t (E₈ is the unique even unimodular lattice of rank 8; its covering
   radius at minimal norm 2 is 1).
3. The planar base has an obtuse superbase; its covering radius is the circumradius of the
   non-obtuse Delaunay triangle.
4. Fibration lemma: R(Λ)² ≤ R(B₁)² + R(B₂)², and diam V = 2R(Λ) < 1.
5. Complete exact enumeration of same-colored s with |s|² ≤ 4; for each, a certificate
   g = Σ λᵢ vᵢ (λᵢ ≥ 0, vᵢ lattice vectors) with s·g − Σ λᵢ|vᵢ|² > |g|, which separates s
   from 2V at distance > 1. Longer s are > 1 away automatically.

`verify/verify_fib.py` explains why these steps prove the theorem.

## Files

| file | contents |
|---|---|
| `data/certificate_k31213.json`, `data/certificate_k38416.json` | exact certificates for `verify_fib.py` |
| `data/committed/` | the candidate files committed by SHA-256 in doi:10.5281/zenodo.24521545 |
| `verify/verify_fib.py` | the standard-library verifier |
| `tools/export_fib_cert.py` | regenerates the certificates (numpy/scipy only to *find* multipliers) |
| `logs/` | outputs of `verify_fib.py` and of the separately written `highd_exact_verify.py` |
| `paper/` | the accompanying note (LaTeX source and PDF) |

## License

MIT (see `LICENSE`).
