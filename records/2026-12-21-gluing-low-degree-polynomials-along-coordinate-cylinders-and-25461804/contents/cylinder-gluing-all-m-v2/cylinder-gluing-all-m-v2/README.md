# Gluing low-degree polynomials along coordinate cylinders and disjoint affine flats: a sharp bound for cylinders, an explicit bound for flats

Aditya Reddy Pullagurla (decomposition.ai), 21 December 2026. Version 2 of the record doi:10.5281/zenodo.25454467. DOI: 10.5281/zenodo.25461804. Preprint, not peer reviewed.

## What this archive contains

**Cylinders (unchanged from version 1).** Theorem 1: over every field F and in every dimension m, polynomials prescribed on a finite union of coordinate cylinders in a grid S₁ × ⋯ × S_m, compatible on the overlaps and of degree less than h_j in each free variable, are the restrictions of one polynomial of degree less than h_j in each variable, as soon as h_i ≥ max{1, Σ_{α: i ∈ I_α} w_α}, where w_α is an interpolation bound of the base of cylinder α. For h_i ≤ |S_i| this is equivalent (Lemma 6) to: every Reed–Solomon tensor codeword supported on the union is a sum of line codewords on lines inside the cylinders. Theorem 2: the threshold cannot be lowered by one at any coordinate i whenever |S_i| ≥ Σ_{α: i ∈ I_α} w_α. In dual form this contains, under weaker hypotheses, the cylinder-gluing theorem of Chen, Huang, Liu and Tang (arXiv:2609.28028v1, Theorem B.6), proved there by sheaf cohomology in characteristic two.

**Product expansion in every characteristic (Corollary 3, replaced in version 2).** Lemma 7 proves the derivative-isolation lemma (Lemma 4.1) of the Tan–Zhu manuscript on uniform product expansion of Reed–Solomon codes on coprime-degree subfield grids (GitHub repository guanyuzhu2014/Uniform-product-expansion---theory-and-Lean-certification, commit 5e07f3a) in every prime characteristic p; Lemma 8 and Pascal's identity shorten step (I′) of its Proposition 4.13. If that unrefereed manuscript (November 2026, not on arXiv) is correct outside its Lemma 4.1 and Theorem 4.9, its Theorem 1.4 holds for every prime p, without its cylinder-gluing hypothesis, with constant κ_r(P): κ₂(2) = 7, κ₃(2) = 20 and κ₆(2) = 3,707, against 160, 23,472 and 88,615,179,892,224 in the manuscript and 10, 84 and 2,765,322 in version 1. For r = 3, P = 2, ν = 1/8 the product-expansion constant becomes 8.1380·10⁻⁸, 74.09 times the constant of version 1 and 1.616·10⁹ times that of the manuscript.

**Disjoint affine flats (new in version 2).** Theorem 9: over every field, data of degree at most t on pairwise disjoint affine flats grouped into s parallel families, family α admitting total-degree interpolation with bound w_α, are the restrictions of an explicit polynomial of total degree at most t + Σ_α w_α − 1. Proposition 10: the bound is attained for t = 0 and for s = 1, and not in general for t ≥ 1, s ≥ 2. On arrangements of 12 and 18 skew lines over 𝔽₁₀₁ the bound at t = 0 is 5 and 8, which exact computation shows to be the least degree; the elementary construction with one separator for each pair of the d flats gives t + d − 1 = 11 and 17 (the Derksen–Sidman regularity theorem is a different, projective statement).

| Path | Content |
|---|---|
| `paper/` | LaTeX source and PDF; `paper/figures/make_fig1.py` draws Figure 1 (`fig1.tex`) from `fig1_data.json` (constants computed by `verify/check.py`). |
| `verify/check.py` | Runs the recursive construction of Lemma 4 and Theorem 1(1) on every vector of a basis of the compatible data of 9 structural and 120 random cases over finite fields (1,023 and 713 basis vectors), asserting the invariants of Lemma 4 at every recursive call; checks Theorem 1(2) by parity checks (7 cases) and the sharpness configurations of Theorem 2; computes the constants of Corollary 3 exactly and checks its inequalities, the Pascal identity of step (I′) and the count of step (III). |
| `verify/charp.py` | Lemma 7 in 41 cases (p = 2, 3, 5, 7; f ≤ 3), conclusions (a) and (c) at all 181,475 grid points; Lemma 8 on 60 random families. |
| `verify/flats.py` | Theorem 9 on 8 arrangements (57 flats), restrictions checked as polynomial identities; least uniform extension degrees of skew12 and skew18; Proposition 10 and the obstructions of the remark after it. |
| `verify/stress.py` | Independent recomputations (ranks instead of the recursion; B_h spanned by line codewords; κ_r by enumerating subsets; Theorem 9 pointwise; least degrees from coefficients; Lemma 7 on random polynomials with separate arithmetic), boundary cases of Theorem 2, and 13 mutations, each rejected by an assertion. |
| `logs/` | Replay logs from a fresh unzip. |
| `PRIOR_WORK_SWEEP_2026-12-21.md`, `PRIOR_WORK_SWEEP_2026-12-21_github.txt` | Dated search for earlier work. |
| `SHA256SUMS`, `LICENSE` | Checksums; licences (CC BY 4.0 for text, MIT for code). |

## How to verify

Needs Python 3 (standard library only). Do not pass `-O` to Python.

```bash
shasum -a 256 -c SHA256SUMS
cd verify
python3 check.py
python3 charp.py
python3 flats.py
python3 stress.py
```

On an Apple M5 Max (macOS, Python 3, one thread), `check.py` takes 2.4 s, `charp.py` 4.7 s, `flats.py` 1.0 s and `stress.py` 10.4 s. Their last lines, printed only after all assertions hold, are

```
all assertions held: Lemma 4 and Theorem 1 on every tested case; Theorem 2 configurations fail at K-1 and pass at K; the constants kappa_m satisfy (A*), (B), (C*) for P = 2..1024, m <= 20
all assertions held: Lemma 7 in 41 cases (p in [2, 3, 5, 7], f <= 3), (a) and (c) at all 181475 grid points; Lemma 8 in 60 random families
all assertions held: Theorem 9 idempotents exact on 8 arrangements (57 flats); least uniform degrees skew12 5/5, skew18 8/8 (t = 0/2); Proposition 10 on 18 configurations; the two obstructions of the remark after it
all stress assertions held: 186 extension and 92 dual recomputations, 36 Theorem 2 boundary configurations, 14 Corollary 3 rows, 3 pointwise Theorem 9 runs, 78 random Lemma 7 cases, 13 mutations rejected
```

## What is not checked by code

Lemmas 4–8, Theorems 1, 2 and 9, Proposition 10 and Corollary 3(1) are proved on paper for every field and every m; the programs test them on finite cases. Corollary 3(2) is conditional on the Tan–Zhu manuscript outside its Lemma 4.1 and Theorem 4.9, which we did not referee as a whole.

## Changes from version 1

Corollary 3 is replaced: version 1 covered characteristic two with K″₃(2) = 84; version 2 covers every prime characteristic with κ₃(2) = 20 (Section 8 of the paper explains why). Section 5 (Theorem 9, Proposition 10) and the scripts `charp.py` and `flats.py` are new. Theorems 1 and 2 and Lemmas 4–6 are unchanged.
