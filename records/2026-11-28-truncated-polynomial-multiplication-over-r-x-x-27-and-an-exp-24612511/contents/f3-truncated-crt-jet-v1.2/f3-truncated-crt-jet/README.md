# Truncated polynomial multiplication over F_3: R(F_3[x]/(x^10)) <= 27 and an explicit family of rank 4n - 13

Aditya Reddy Pullagurla (Independent Researcher), v1.2, 28 November 2026. Paper: `paper/main.pdf`.

## Check it

    python3 verify/verify.py data

Python 3 standard library only. For each scheme `data/Tnn_F3_rankR.json` it checks
`sum_r a_r[i] b_r[j] c_r[k] = [i + j == k] (mod 3)` for all `0 <= i, j, k < n`, i.e.
`A*B mod x^n = sum_r a_r(A) b_r(B) c_r`, and that five corrupted copies are rejected.
Our run is in `logs/verify.log`.

## Contents

- `data/`: 55 schemes, n = 6..60, ranks 3n-5 (n <= 8), 4n-13 (9 <= n <= 24) and ceil((9n-50)/2) (24 <= n <= 60). `T10_F3_rank27.json` gives the bound R(T_10) <= 27.
- `verify/verify.py`: independent checker.
- `tools/export_family.py` (n = 6..24) and `tools/build_family.py` + `tools/plan.py` (n = 25..60): the scripts that produced the schemes. They read our earlier P-022 certificates for the boundary maps; included for transparency.

v1.1 extends v1 from n <= 24 to n <= 60. The results of v1 are unchanged.

Earlier bounds: P-022, https://doi.org/10.5281/zenodo.24561897 (R(T_10) <= 28).

AI assistance: schemes, programs and the paper draft were produced with substantial help from AI assistants,
including Claude (Anthropic). The author re-ran the verification and checked the arguments.

License: CC BY 4.0.

v1.2 changes the paper only (schemes, checker, tools and log are unchanged): it adds the sections "How to verify" and "What this note does not show", and rewords two verbs that overstated a step so that they say what was done.
