# Gluing polynomials with prescribed derivatives on coordinate slices: a degree bound over fields, sharp for constant multiplicities, and what changes over rings

Aditya Reddy Pullagurla (decomposition.ai), 21 December 2026. DOI: 10.5281/zenodo.25461801. Preprint, not peer reviewed.

## What this archive contains

The paper proves (Theorem 1) that, over every field F, jets prescribed on a finite family of coordinate cylinders (values and Hasse derivatives of total order less than ρ_α(p) in the fixed variables, of degree less than h_j in each free variable X_j, compatible where cylinders meet) come from one polynomial of degree less than h_j in each variable as soon as h_i ≥ max{1, Σ_{α: i ∈ I_α} r_α w_α}, where w_α is an interpolation bound of the base of cylinder α and r_α its largest multiplicity; part (2) is the dual statement for tensor products of univariate multiplicity codes. This extends the values-only theorem of doi:10.5281/zenodo.25454467 (ρ ≡ 1). Theorem 2: for constant multiplicities the threshold cannot be lowered by one at any coordinate i when |S_i| ≥ Σ w_α, for extension and for the dual form (L spanned by codewords on free-direction fibres, as in the earlier record). Theorem 3: over a commutative local ring the extension statement holds when the coordinates of the bases have distinct residues, and the dual form holds over finite chain rings (for example ℤ/p^kℤ and GR(p^k, d)). Theorem 4: an exact criterion for gluing along hyperplanes over finite chain rings with colliding residues. Theorem 5: three lines in (ℤ/4ℤ)³ with pairwise compatible data and no extension of any degree. The proofs are self-contained.

| Path | Content |
|---|---|
| `paper/` | LaTeX source and PDF; `paper/figures/make_fig1.py` draws Figure 1 (`fig1.tex`) from exact definitions. |
| `verify/check.py` | Runs the recursive construction of Lemma 7 and Theorem 3(1) on every vector of a basis of the compatible jet data in 9 cases over fields (213 vectors, 2,928 recursive calls, invariants asserted at every call), and on planted data over fields and over ℤ/4ℤ, ℤ/8ℤ, ℤ/9ℤ, GR(4,2); checks the dual form (7 cases), the sharpness configurations, the dual form over ℤ/9ℤ and GR(4,2), Theorem 4 (5 cases) and Theorem 5. |
| `verify/stress.py` | Independent recomputation by other routes (ranks instead of the recursion; B_h spanned by fibre codewords; brute-force enumeration over ℤ/4ℤ, ℤ/9ℤ and GR(4,2)) and 6 mutation tests (altered copies of `check.py` rejected by its own assertions). |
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

On an Apple M5 Max (macOS, Python 3, one thread), `check.py` takes 0.3 s and `stress.py` 4.0 s. Their last lines, printed only after all assertions hold, are

```
all assertions held: Lemma 7, Theorems 1 to 5 on every tested case
all stress checks held: 7 extension and 14 dual recomputations, 4 Theorem 2(1) configurations, 8 brute-force ring checks, 6 mutations rejected
```

## What is not checked by code

All statements are proved on paper for every field, ring and m; the programs test them on finite cases.
