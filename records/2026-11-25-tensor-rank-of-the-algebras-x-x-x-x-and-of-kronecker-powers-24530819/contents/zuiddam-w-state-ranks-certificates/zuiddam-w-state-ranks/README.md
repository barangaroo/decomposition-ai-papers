# Tensor rank of A_{d,n} = F[x_1..x_n]/(x_1^d..x_n^d) and of W-state powers W^{⊠n}

Verification files for the paper of the same name (A. R. Pullagurla, 2026).

## Upper bounds (explicit decompositions in `data/`)

| Tensor | New bound | Previous | Field of the coefficients | File |
|---|---|---|---|---|
| W^{⊠4} = A_{2,4} | 43 | 48 | Q(√1213) ⊂ ℝ | `w3p4_gf3_R43_p5_EXACT_REAL_Qsqrt1213.json` |
| A_{3,2} | 21 | 25 | Q | `a32_gf3_R21_p1_EXACT_PURE_Q.json` |
| A_{4,2} | 47 | 49 | Q | `A42_gf5_best_p1_EXACT_PURE_Q.json` |
| A_{3,3} | 102 | 125 | Q | `A33_gf3_R102_p1_EXACT_PURE_Q.json` |
| A_{3,2}, A_{4,2}, A_{3,3} (remark) | 24, 63, 117 | 25, 64, 125 | ℤ (coefficients in {−1,0,1}) | `a32_zt_R24.json`, `A42_zt_R63.json`, `A33_zt_R117.json` |

Format: `terms` is a list of `{a, b, c}` vectors of length d^n in the monomial basis
(index i = Σ e_t d^t). Entries are integers, rational strings, or pairs [p, q] meaning
p + q√D, where D is the `discriminant` field.

Check them (Python 3 standard library):

    python3 verify/check_decomposition.py data/w3p4_gf3_R43_p5_EXACT_REAL_Qsqrt1213.json 2 4
    python3 verify/check_decomposition.py data/a32_gf3_R21_p1_EXACT_PURE_Q.json 3 2
    python3 verify/check_decomposition.py data/A42_gf5_best_p1_EXACT_PURE_Q.json 4 2
    python3 verify/check_decomposition.py data/A33_gf3_R102_p1_EXACT_PURE_Q.json 3 3

A second, independently written checker, which also tries both digit orders:

    python3 verify/independent/verify_ub.py data/w3p4_gf3_R43_p5_EXACT_REAL_Qsqrt1213.json 2 4 1213 Q
    python3 verify/independent/verify_ub.py data/A33_gf3_R102_p1_EXACT_PURE_Q.json 3 3 - Q

## Lower bounds (Table 1 of the paper)

    python3 verify/independent/lb_tables.py              # Table 1 for n <= 5, d <= 6 (stops on time), Table 2 row
    python3 verify/independent/lb_tables_extra_entries.py   # (6,2), (6,3), (5,5)

These evaluate Theorems 3 and 4 of the paper. They first check against brute force, on
3501 small instances, that colex initial segments attain the Clements–Lindström minimum.

## Files

- `data/`: decompositions.
- `verify/`: the checkers.
- `logs/`: their outputs.
- `paper/`: LaTeX source and PDF.

The decompositions were found by computer search with substantial AI assistance. The upper
bounds rest only on the exact certificates. License: MIT (code), CC BY 4.0 (paper).
