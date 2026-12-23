# Gluing linearized polynomials along coordinate cylinders: across dimensions, no constant multiple of the Reed–Solomon degree bound suffices

Aditya Reddy Pullagurla (decomposition.ai), 21 December 2026. DOI: 10.5281/zenodo.25472351. Preprint, not peer reviewed.

## What this archive contains

For Reed–Solomon codes, compatible polynomial data of degree less than h_j on finitely many coordinate cylinders of a grid S₁ × ⋯ × S_m extend to one polynomial of degree less than h_j in each variable as soon as h_i ≥ max{1, σ_i}, where σ_i is the sum of the interpolation bounds of the cylinders through coordinate i (doi:10.5281/zenodo.25454467, Theorem 1; a preprint by the same author, not peer reviewed). The paper shows (Theorem 6) that the analogue fails for multivariate linearized polynomials, i.e. tensor products of Gabidulin codes, with interpolation bounds measured by q-degree: for every prime power q, m ≥ 2 and w ≥ 1 there is a family of m hyperplane cylinders over a common w-element base and one w^m-point cylinder, so σ_i = 2w, whose gap at h_i = 2w + c is at least w^m − C(w + c + m − 1, m). Corollary 7: the bound σ_i fails for all m, w ≥ 2, and every 1 ≤ h_i < σ_i fails (Theorem 6(2)); for m = 2 no fixed additive offset suffices; for every m and every factor α < (1 + (m!)^{1/m})/2 the bound ⌊α σ_i⌋ fails for large w, so no constant multiple of σ_i suffices; the same holds for linearized Reed–Solomon (sum-rank) codes. Corollary 8: families made only of lines fail for every m ≥ 3. On each computed witness the same bases also admit ordinary interpolation with bound w and the Reed–Solomon gap is 0. The paper also gives self-contained proofs of the support bound |T_i| ≤ h_i for arbitrary linear codes (Proposition 2; the same statement appears in the companion preprint doi:10.5281/zenodo.25461803 by the same author, released at the same time), of the known duals of Gabidulin, linearized Reed–Solomon and skew Reed–Solomon codes (Proposition 4), and a slice bound for free skew polynomials (Proposition 9, from Martínez-Peñas and Kschischang, J. Algebra 2019, Theorem 2).

| Path | Content |
|---|---|
| `paper/` | LaTeX source and PDF; `paper/figures/make_fig1.py` draws Figure 1 (`fig1.tex`) from `fig1_data.json` (written from the output of `verify/check.py`). |
| `verify/check.py` | Exact GF(p^n) checks of Propositions 2, 4, 9, Corollaries 3, 8 and the witnesses of Theorem 6 (Table 3 of the paper); runs the construction of Proposition 2 on every vector of a basis of the compatible data (145 vectors in 12 cases). `--mutate` runs four false statements that must be rejected. |
| `verify/stress.py` | Independent recomputation (own field arithmetic, other moduli, own construction of the witnesses, gaps computed directly and with the space of compatible data computed from its definition, skew evaluation by right division), boundary cases, and 11 mutation tests (7 altered copies of `check.py` and the 4 false statements of `check.py --mutate`). |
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

On an Apple M5 Max (macOS, Python 3, one thread), `check.py` takes 4.3 s and `stress.py` 17.1 s. Their last lines, printed only after all assertions hold, are

```
all assertions held: Propositions 2, 4, 9, Corollaries 3, 8 and Theorem 6 on every tested case
stress: all assertions held: 34 dual-code identities, 17 gap computations, 12 skew slice ranks, 9 boundary cases, 11 mutations rejected
```

## What is not checked by code

The theorems are proved on paper for every q, m and w; the programs test them on finite cases. The Reed–Solomon comparison uses Theorem 1 of the preprint doi:10.5281/zenodo.25454467 (same author, not peer reviewed); that the bases of Theorem 6 also admit ordinary interpolation with bound w is checked on the computed witnesses only, not proved in general.
