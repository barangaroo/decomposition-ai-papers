# Tensor rank of the seven-dimensional cross product and of the split octonions

Verification files for the paper of the same name (A. R. Pullagurla, 2026).

## Results

| Tensor | Bound | File | Coefficients |
|---|---|---|---|
| 7D cross product φ, real rank | 15 ≤ R_ℝ ≤ 19 | `data/oct7d_real_R19_cert.json` | numerical decomposition plus Krawczyk certificate |
| 7D cross product φ, complex rank | 13 ≤ R_ℂ ≤ 17 | `data/oct7d_gf3_R17_p9_EXACT_sp1.json` | exact, ℤ[½, √−2] |
| split octonions (Zorn basis) | ≤ 21 | `data/zorn_gf3_R21_p0_sd0_tr0_EXACT_PURE_Q.json` | exact, ℤ[½] |
| octonions | ≤ 29 | `data/oct8_z2_R29.json` | ℤ |
| sedenions | ≤ 115 | `data/sed_z3_R115.json` | ℤ |
| sl₃ (Chevalley basis) | ≤ 20 | `data/sl3_zt_R20.json` | ℤ |

The lower bounds 15 and 13 are proved by hand in the paper (Section 2); no computation is needed.

## Verify

Run from inside `verify/`.

    python3 verify_exact.py                 # standard library only; writes verify_exact.log
    python3 verify_krawczyk_7d.py           # needs numpy (only to compute an approximate inverse)
    python3 check_hyperbolic_octonions.py   # side check for the remark in the paper

`verify_exact.py` rebuilds each multiplication tensor from its definition in `algebras.py`:
- octonions from the Fano plane, and by Cayley–Dickson doubling;
- sedenions by Cayley–Dickson doubling;
- split octonions as Zorn vector matrices;
- the cross product as Im(uv);
- sl₃ in the Chevalley basis.

It then checks every decomposition entry by entry in exact arithmetic.

`verify_krawczyk_7d.py` checks the real rank-19 claim. It uses only the dyadic point x₀ and the 343 active coordinates from the certificate. Every quantity in the Krawczyk test is bounded with exact integer arithmetic, and the condition holds at radii 1e-8, 1e-9 and 1e-10. So an exact real decomposition exists within 1e-8 of x₀.

The checkers were written independently of the search code. Reference outputs are in `logs/`.

The decompositions were found by computer search with substantial AI assistance. License: MIT (code), CC BY 4.0 (paper).
