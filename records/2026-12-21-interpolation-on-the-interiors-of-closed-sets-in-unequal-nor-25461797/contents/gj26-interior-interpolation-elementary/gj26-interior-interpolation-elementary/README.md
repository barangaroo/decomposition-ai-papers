# Interpolation on the interiors of closed sets in unequal norm-one grids, in every characteristic, by an elementary induction

Aditya Reddy Pullagurla (decomposition.ai), 21 December 2026. DOI: 10.5281/zenodo.25461797. Preprint, not peer reviewed.

## What this archive contains

Gay and Jeronimo (arXiv:2609.20780v2, Theorem 12.2) prove, in characteristic two over an algebraically closed field, that every function on the interior of a closed set T in a product Ω = Ω₁ × ⋯ × Ω_r of norm-one groups (Ω_i = (q_i+1)-st roots of unity, q_r ≤ τ q₁, r ≤ t) is the restriction of a polynomial of total degree at most C(t, τ)ℓ, where T is the common zero set of polynomials of degree at most ℓ in each variable. The paper proves this for every prime p and every field containing the Ω_i (Theorem 2), with C = ⌈tτ⌉·κ_t(p^{D_p(τ)}), D_p(τ) = lcm(1, …, ⌊log_p τ⌋), for two explicit sequences κ. At p = 2, τ = 2^{t−1} (the parameters used there) this is 538,816 (or 38,560) for t = 4, against 7.601·10²², and 4.763·10¹³⁹ (or 1.818·10¹³⁴) for t = 8, against 4.027·10³⁸⁵⁴¹. Theorem 6 gives the product-expansion constant ρ = (1/t)(ε/(κ_t τ))^t for Reed–Solomon codes on these grids (log₁₀ ρ = -23.53 instead of -102.96 at t = 4, τ = 8, ε = 1/4). Theorem 7 gives O(τ²) for two directions and shows that no constant below √τ works. For fixed t and large τ our constants grow faster than any power of τ, while those of Gay and Jeronimo are polynomial in τ.

The proof follows the induction of Tan and Zhu (unrefereed manuscript, November 2026, GitHub repository guanyuzhu2014/Uniform-product-expansion---theory-and-Lean-certification, commit 5e07f3a) with a derivative-isolation lemma valid in every characteristic (Theorem 1, proved here) and the elementary cylinder-gluing theorem of doi:10.5281/zenodo.25454467 in place of the cylinder-gluing theorem of Chen, Huang, Liu and Tang, which is proved by sheaf cohomology. The five linear-algebra lemmas of that manuscript used by the induction (stated there in characteristic two) are proved in every characteristic in the appendix (Lemmas 10–14). The only outside input to Theorem 2 is Theorem 1(2) of doi:10.5281/zenodo.25454467, a published record of the author, not peer reviewed; it is used in Proposition 5 and hence in Theorems 2, 6 and 7(a). Theorem 6 also uses Lemma 6.2 of Gay and Jeronimo (product expansion over field extensions).

| Path | Content |
|---|---|
| `paper/` | LaTeX source and PDF; `paper/figures/make_fig1.py` draws Figure 1 (`fig1.tex`) from `fig1_data.json` (constants computed by `verify/check.py`). |
| `verify/check.py` | Exact checks: the inequalities of Lemma 4 (6,688), the constants of Table 2 and the values of ρ (exact integers and fractions), Theorem 1 in 50 cases over GF(p^s) for p = 2, 3, 5 (500 planted zeros), Lemma 9, Lemma 3 (30 unions), Proposition 5 at H = κ^P_2 d (44 cases), Lemmas 10 and 13(ii), Theorem 7(b) and Proposition 8. |
| `verify/stress.py` | Independent recomputation (constants by separate code, Theorem 1 at every grid point, Proposition 5 by a second method), separate searches for Theorem 7(b) and Proposition 8, and 7 mutations (altered copies of `check.py` rejected by its own assertions). |
| `logs/` | Replay logs from a fresh unzip. |
| `PRIOR_WORK_SWEEP_2026-12-21.md` | Dated search for earlier work. |
| `SHA256SUMS`, `LICENSE` | Checksums; licences (CC BY 4.0 for text, MIT for code). |

## How to verify

Needs Python 3 (standard library only). Do not pass `-O` to Python.

```bash
shasum -a 256 -c SHA256SUMS
cd verify
python3 check.py
python3 stress.py
```

On an Apple M5 Max (macOS, Python 3, one thread), `check.py` takes 5.1 s and `stress.py` 1.4 s. Their last lines, printed only after all assertions hold, are

```
all assertions held: Theorem 1, Lemmas 3, 4, 9, 10 and 13(ii), Proposition 5 at H = kappa^P_2 d, Theorem 7(b), Proposition 8 and Table 2 on every tested case
all stress checks held: 5 table rows recomputed, 10 Theorem 1 cases at every grid point, 3 Proposition 5 cases by a second method, 2 separate searches, 7 mutations rejected
```

## What is not checked by code

The statements are proved on paper for every prime, field and grid; the programs test them on finite cases. Theorem 1(2) of doi:10.5281/zenodo.25454467, used in step (III) of Proposition 5, is not checked here.
