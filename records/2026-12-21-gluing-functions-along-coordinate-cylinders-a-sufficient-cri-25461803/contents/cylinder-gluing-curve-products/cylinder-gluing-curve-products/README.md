# Gluing functions along coordinate cylinders: a sufficient criterion for linear codes, with degree bounds for curve products and symmetric polynomials

Aditya Reddy Pullagurla (decomposition.ai), 21 December 2026. DOI: 10.5281/zenodo.25461803. Preprint, not peer reviewed.

## What this archive contains

A cylinder in a grid S₁ × ⋯ × S_m fixes the coordinates in a set I and leaves the others free. Given spaces V_i of functions on S_i, the paper asks when functions given on finitely many cylinders, in the tensor product of the free factors and agreeing on overlaps, are restrictions of one element of V₁ ⊗ ⋯ ⊗ V_m.

- Theorem 1 (every field, every m): it holds when restriction from V_i to T_i, the set of i-th coordinates of the cylinders through i, is onto; necessary for hyperplane cylinders; dual form for the codewords of Σ V_i^⊥ ⊗ F^(other coordinates) supported on the union. For m = 2 and hyperplanes this is Lemma 7 of Kalachev–Panteleev (arXiv:2206.09973v3); for hyperplanes and polynomial spaces it is Proposition 4.11(a) of the Tan–Zhu manuscript on uniform product expansion (GitHub, commit 5e07f3a). The companion note on rank-metric codes by the same author (doi:10.5281/zenodo.25461799, released at the same time) uses the same statement.
- Corollary 2 and Theorem 3 (curves over a finite field): Riemann–Roch spaces glue when deg D_i ≥ |T_i| + 2g_i − 1; for one-point divisors this fails at |T_i| + 2g_i − 2 when T_i is a union of fibres of x, on hyperelliptic curves at a rational ramification point of the degree-two map x and on Hermitian curves (for any divisor, exactly when D_i ∼ K + T_i).
- Theorem 4: one-point spaces L(d_i P_i) on products of curves glue when d_i ≥ Σ_{α ∋ i}(w_α + σ_i) − σ_i, where w_α is the interpolation pole order of a base and σ_i ≤ 2g_i + 1 the least pole order separating points of S_i; extends Theorem 1 of doi:10.5281/zenodo.25454467 from the projective line. On H₉³ it applies where Corollary 2 does not.
- Theorem 5 (every field): symmetric and alternating polynomials of degree < h in each variable glue along the hyperplanes X_i = a, without dividing by m!, by the Boolean sum of interpolation projectors (Gordon's blending-function methods; for hyperplane data with polynomial spaces this is the argument of Tan–Zhu, Proposition 4.11(a)); for total degree the needed degree can rise from 4 to 5.

| Path | Content |
|---|---|
| `paper/` | LaTeX source and PDF; `paper/figures/make_fig1.py` draws Figure 1 (`fig1.tex`) from `fig1_data.json` (written from `verify/check.py` output). |
| `verify/check.py` | Exact finite-field checks of Theorems 1, 3, 4, 5, Corollary 2 and the computational result on H₉³; runs the recursive lift (Lemma 7 of the paper) and the construction of Theorem 4, asserting the lemma's hypothesis and conclusions at all 2,351 recursive calls. |
| `verify/stress.py` | Independent code: rank checks on six curves, extension recomputed as rank versus dimension of compatible data (36 configurations, 14 predicted failures), Theorem 5 in coefficient space (121 + 55 cases), and 8 altered copies of `check.py` that must be rejected. |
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

On an Apple M5 Max (macOS, Python 3, one thread), `check.py` takes 0.9 s and `stress.py` 3.5 s. Their last lines, printed only after all assertions hold, are

```
all assertions held: Theorem 1, Corollary 2, Theorem 3, Lemma 7 (recursive lift), Theorem 4 and Theorem 5 on every tested case
stress: all assertions held: 42 single-curve rank checks, 36 extension recomputations, 14 failure configurations, 121 Sym_h and 55 Alt_h cases, 8 mutations rejected
```

## What is not checked by code

All statements are proved on paper; the programs test them on finite cases. The curve statements are stated over finite fields, the setting of the sources used for the Riemann–Roch theorem.
