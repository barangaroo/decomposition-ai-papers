# Real tensor rank of SO(3) Clebsch–Gordan tensors

Verification files for the paper of the same name (A. R. Pullagurla, 2026).

## Main results

**Stretched channels** (ℓ₁, ℓ₂ → d = ℓ₁ + ℓ₂). The complex rank is 2d + 1. Over ℝ:
- the border rank is ≥ 2d + 2;
- the rank is ≥ 2d + 3 when d ≥ 3;
- the rank is ≥ 2d + 4 when ℓ₁, ℓ₂ ≥ 2.

The exact real ranks are:

| Channel | Real rank |
|---|---|
| (1,1→2) | 6 |
| (1,2→3) | 9 |
| (2,2→4) | 12 |

**Spin channels** (1, ℓ → ℓ). The complex border rank is exactly 3ℓ + 2 for every ℓ (lower bound from the Koszul flattening, which is Strassen's 3-slice matrix; upper bound from Strassen 1983, see Ottaviani arXiv:math/0702151, Remark 3.3). For ℓ = 2, …, 6 the real and complex ranks are exactly 8, 11, 14, 17 and 20 (computer-assisted for ℓ ≥ 3).

**Two further results:**
- (3,3→5) has real border rank ≥ 14.
- (2,2→2) has complex rank and Waring rank 8.

**Upper bounds** are given for 27 distinct channels with ℓ₁, ℓ₂ ≤ 4 (Table 1 of the paper has 30 rows; (3,3→2), (4,4→2), (4,4→3) repeat (2,3→3), (2,4→4), (3,4→4) with the factors permuted; (3,4→6), (4,4→5), (4,4→7) are not covered). The 30 rows sum to 501, the 27 distinct channels to 444.

## Files

- `data/discovery/tensors`, `data/discovery/colab_fp64/tensors`: integer CG tensors. Each is a list of (i, j, k, value) entries.
- `data/discovery/exact_q`, `data/discovery/colab_fp64/exact_q`, `data/chem/schemes`: exact rational and integer decompositions.
- `data/discovery/colab_fp64/certified_kernels_expanded.json`: all 30 decompositions, with certificate type (exact or Krawczyk).
- `verify/`: checkers, written independently of the search code.
- `logs/`: their outputs.
- `paper/`: LaTeX source and PDF.

## Checkers

These four use the Python 3 standard library only. Run each from inside `verify/`:

| Script | Checks |
|---|---|
| `v1_exact_decomps.py` | Every exact ℚ / ℤ decomposition, exactly |
| `v4_real_slice_certs.py` | Exact Positivstellensatz certificates that no real slice has rank 1 (7 stretched channels), and that every real slice of (3,3→5) has rank ≥ 4 |
| `v5_koszul.py` | Exact Koszul flattening ranks: (1,ℓ→ℓ) for ℓ = 1..8, and the 50×50 flattening of (2,2→2) |
| `v6_cube_identity.py` | The 8-cube identity for (2,2→2), in exact ℚ(ζ₇, √−2) arithmetic |

These three need numpy, torch and e3nn (`v3` also scipy):

| Script | Checks |
|---|---|
| `v2_e3nn_identity.py` | The integer tensors equal e3nn's `wigner_3j` up to rescaling each basis vector |
| `v3_krawczyk_own.py` | An independent Krawczyk existence proof for each certified (non-exact) decomposition |
| `v7_baselines.py` | Baselines: 1683 nonzero coefficients, 1203 distinct input products, rank sum 501 |

`so3poly.py` is the exact polynomial model, ℝ[x,y,z]/(x²+y²+z²), used by v4 and v5.

The searches and code were produced with substantial AI assistance. Correctness rests on the
arguments in the paper and these checks. License: MIT (code), CC BY 4.0 (paper).

## Version 1.2 (2026-11-28)

Corrections, no theorem changed. Reviewed by two independent AI agents (a prior-work search and an adversarial referee; not a human referee); their report is summarised here.

- Theorem 2: the border-rank lower bound is Strassen's 3-slice theorem (BCS Ch. 19; Strassen 1983; Ottaviani arXiv:math/0702151, Thm 3.2, Rem. 3.3), now credited, and stated as an equality br_ℂ = 3ℓ + 2 for every ℓ.
- The real-versus-complex effect is now presented as an instance of the classical interpolation principle (Winograd 1976, doi:10.1007/BF01683270; Ja'Ja' 1979, doi:10.1137/0208037).
- Proofs: the Hilbert-function and τ-action steps of Lemma 3 and the case split in Theorem 1(3) are written out; Proposition 4 says that the Pfaffian identity is a computation (`v4`) and that only definiteness is used.
- Section 4 said "30 channels"; the table covers 27 distinct ones (see above). The description of the Krawczyk certificates was inaccurate (box around a 220-bit refinement, not "within 10⁻⁴⁰ of the stored one"; `v3` uses floating-point error bounds, `v8` exact arithmetic).
- `v8_spin_l5_l6.py` now uses a NumPy column-pivoting step instead of SciPy's pivoted QR; it selects the same coordinates and reproduces the version 1.1 output (`logs/v8_spin_l5_l6.log`).
- (3,3→3) is the G₂ cross product on ℝ⁷: cross-reference to doi:10.5281/zenodo.24530921.

## Version 1.1 (2026-11-26)

Adds the exact ranks of two more spin channels: $R_\mathbb{R}=R_\mathbb{C}=17$ for $(1,5\to5)$ and $20$ for $(1,6\to6)$, extending Theorem 2 from $\ell\le4$ to $\ell\le6$. The lower bound $3\ell+2$ was already proved for every $\ell$ in version 1. The new upper bounds are Krawczyk existence proofs.

- `data/spin56/tensors/cg_1_5_5.json`, `cg_1_6_6.json`: the integer tensors.
- `data/spin56/krawczyk/`: the numerical decompositions used as starting points.
- `verify/v8_spin_l5_l6.py` (NumPy only since version 1.2; version 1.1 also imported SciPy): the Krawczyk proof on the full unsymmetrised system; residual, Jacobian and contraction matrix in exact integer arithmetic. Reference output: `logs/v8_spin_l5_l6.log`.
- `verify/v9_spin_l5_l6_e3nn_identity.py` (NumPy, PyTorch, e3nn): the integer tensors agree with e3nn `wigner_3j` up to rescaling of basis vectors. Reference output: `logs/v9_spin_l5_l6_e3nn_identity.log`.

Nothing else has changed since version 1 (doi:10.5281/zenodo.24530747).
