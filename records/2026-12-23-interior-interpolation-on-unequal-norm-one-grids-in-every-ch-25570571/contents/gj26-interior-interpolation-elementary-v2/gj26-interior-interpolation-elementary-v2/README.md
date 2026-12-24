# Interior interpolation on unequal norm-one grids in every characteristic: an elementary proof and a conditional linear-degree bound in dimension three

Aditya Reddy Pullagurla (decomposition.ai), version 2, 23 December 2026. DOI: 10.5281/zenodo.25570571 (version 1: doi:10.5281/zenodo.25461797). Preprint, not peer reviewed.

## What this archive contains

Gay and Jeronimo (arXiv:2609.20780v2, Theorem 12.2) prove, in characteristic two over an algebraically closed field, that every function on the interior of a closed set T in a product Ω = Ω₁ × ⋯ × Ω_r of norm-one groups (Ω_i = (q_i+1)-st roots of unity, q_r ≤ τ q₁, r ≤ t) is the restriction of a polynomial of total degree at most C(t, τ)ℓ, where T is the common zero set of polynomials of degree at most ℓ in each variable. The paper proves this for every prime p and every field containing the Ω_i (Theorem 2), with C = ⌈tτ⌉·κ_t(p^{D_p(τ)}), D_p(τ) = lcm(1, …, ⌊log_p τ⌋), for two explicit sequences κ. At p = 2, τ = 2^{t−1} (the parameters used there) this is 538,816 (or 38,560) for t = 4, against 7.601·10²², and 4.763·10¹³⁹ (or 1.818·10¹³⁴) for t = 8, against 4.027·10³⁸⁵⁴¹. Theorem 6 gives the product-expansion constant ρ = (1/t)(ε/(κ_t τ))^t for Reed–Solomon codes on these grids (log₁₀ ρ = -23.53 instead of -102.96 at t = 4, τ = 8, ε = 1/4). Theorem 7 gives O(τ²) for two directions and shows that no constant below √τ works. For fixed t and large τ these constants grow faster than any power of τ, while those of Gay and Jeronimo are polynomial in τ.

The proof follows the induction of Tan and Zhu (unrefereed manuscript, November 2026, GitHub repository guanyuzhu2014/Uniform-product-expansion---theory-and-Lean-certification, commit 5e07f3a) with a derivative-isolation lemma valid in every characteristic (Theorem 1, proved here) and the elementary cylinder-gluing theorem of doi:10.5281/zenodo.25454467 in place of the cylinder-gluing theorem of Chen, Huang, Liu and Tang, which is proved by sheaf cohomology. The five linear-algebra lemmas of that manuscript used by the induction (stated there in characteristic two) are proved in every characteristic in the appendix (Lemmas 10–14). The only outside input to Theorem 2 is Theorem 1(2) of doi:10.5281/zenodo.25454467, a published record of the author, not peer reviewed; it is used in Proposition 5 and hence in Theorems 2, 6 and 7(a). Theorem 6 also uses Lemma 6.2 of Gay and Jeronimo (product expansion over field extensions).

## New in version 2 (Section 4; the statements of version 1 keep their numbers)

- Theorem 15 (multi-shift elimination, no outside input): a linear combination of r Frobenius shifts of F gives, at a zero z of F in Ω where no partial derivative of the underlying polynomial vanishes, a polynomial vanishing at the other zeros of F in Ω, of degree at most rτ^{r−1} times deg F in each variable; Theorem 16 brings the factor to τ + 2 for r = 3; Corollary 17 applies this to sets without low-degree separators.
- Theorem 21 (no outside input): on the family of Proposition 8 (τ = p^{4k}, u₀ = 4k² + 2k), every single Frobenius shift with a monomial substitution X_i ↦ X_i^{c_i} (any integer shift, signed exponents, no condition on the other partial derivatives) whose exponent c₀ is prime to p, so that the partial derivative in X₀ survives, multiplies the degree in some variable by at least p^{2k²+k} (max_i |c_i|/p^{u_i} ≥ p^{2k²+k}); this is attained. If some c_j is prime to p, the exponents satisfy max_i |c_i| ≥ p^{2k²+k−1}; this bounds the exponents themselves, not the degree factor (the identity substitution has factor 1).
- Theorems 19 and 20 are **conditional**: they assume Hypothesis (G_p), which consists of Theorems 12.4, 12.5 and Lemmas 12.6, 12.8, 12.10–12.12, 12.14, 12.15 of Gay and Jeronimo (arXiv:2609.20780v2, an unrefereed preprint), stated there in characteristic two over an algebraically closed field and assumed here in characteristic p. For p = 2 the hypothesis is the statements of that preprint. Under it, Theorem 19 gives degree 216⌈(1 + 1/p + 1/p²)τ⌉ℓ ≤ (378τ + 216)ℓ for three directions (1,512 at τ = 4 and 24,192 at τ = 64 for p = 2) and 2(⌈τ⌉ + 1)ℓ for two, and Theorem 20 gives, for r ≤ t with t ≥ 4, a constant of order τ^{e_{t−2}}, e_m = m!·Σ_{j<m} 1/j! (exponents 4, 15, 64, 325, 1956 for t = 4, …, 8, against 7, 31, 165, 1031, 7423 for the constant of Gay and Jeronimo). At τ = 2^{t−1} the elementary constant of Theorem 2(b) is still the smallest.

| Path | Content |
|---|---|
| `paper/` | LaTeX source and PDF; `paper/figures/make_fig1.py` and `make_fig2.py` draw Figures 1 and 2 (`fig1.tex`, `fig2.tex`) from `fig1_data.json` and `fig2_data.json` (constants computed by `verify/check.py` and `verify/multishift.py`). |
| `verify/check.py` | Exact checks for Sections 2–3: the inequalities of Lemma 4 (6,688), the constants of Table 2 and the values of ρ (exact integers and fractions), Theorem 1 in 50 cases over GF(p^s) for p = 2, 3, 5 (500 planted zeros), Lemma 9, Lemma 3 (30 unions), Proposition 5 at H = κ^P_2 d (44 cases), Lemmas 10 and 13(ii), Theorem 7(b) and Proposition 8. |
| `verify/stress.py` | Independent recomputation (constants by separate code, Theorem 1 at every grid point, Proposition 5 by a second method), separate searches for Theorem 7(b) and Proposition 8, and 7 mutations (altered copies of `check.py` rejected by its own assertions). |
| `verify/multishift.py` | Exact checks for Section 4: Theorem 15 by exact polynomial identities over GF(2¹²) and GF(3⁶), Theorem 16 and Corollary 17, every inequality of the proofs of Theorems 19 (105 grids) and 20 (90 cases), Tables 4 and 5, Theorem 21. |
| `verify/stress_multishift.py` | Theorems 15 and 16 evaluated pointwise with separate field arithmetic (20,154 points), the tables and Figure 2 recomputed by separate code, Theorem 21 by a full-period search, and 6 mutations of `multishift.py`. |
| `logs/` | Replay logs from a fresh unzip. |
| `PRIOR_WORK_SWEEP_2026-12-21.md`, `PRIOR_WORK_SWEEP_2026-12-23.md` | Dated searches for earlier work (version 1 and version 2). |
| `SHA256SUMS`, `LICENSE` | Checksums; licences (CC BY 4.0 for text, MIT for code). |

## How to verify

Needs Python 3.9 or later (standard library only). Do not pass `-O` to Python.

```bash
shasum -a 256 -c SHA256SUMS
cd verify
python3 check.py
python3 stress.py
python3 multishift.py
python3 stress_multishift.py
```

On an Apple M5 Max (macOS, Python 3, one thread), `check.py` takes 5.9 s, `stress.py` 1.8 s, `multishift.py` 0.8 s and `stress_multishift.py` 24.5 s. Their last lines, printed only after all assertions hold, are

```
all assertions held: Theorem 1, Lemmas 3, 4, 9, 10 and 13(ii), Proposition 5 at H = kappa^P_2 d, Theorem 7(b), Proposition 8 and Table 2 on every tested case
all stress checks held: 5 table rows recomputed, 10 Theorem 1 cases at every grid point, 3 Proposition 5 cases by a second method, 2 separate searches, 7 mutations rejected
all assertions held: Theorems 15, 16 and 21, Corollary 17, the inequalities of Theorems 19 and 20 and Tables 4 and 5 on every tested case
all stress checks held: Theorems 15 and 16 in 8 cases at 20154 points, 3 iff cases, 10 table rows recomputed, Theorem 21 over full periods in 4 cases, 6 mutations rejected
```

## What is not checked by code

The statements are proved on paper for every prime, field and grid; the programs test them on finite cases. Theorem 1(2) of doi:10.5281/zenodo.25454467, used in step (III) of Proposition 5, is not checked here, and neither is Hypothesis (G_p), on which Theorems 19 and 20 depend.
