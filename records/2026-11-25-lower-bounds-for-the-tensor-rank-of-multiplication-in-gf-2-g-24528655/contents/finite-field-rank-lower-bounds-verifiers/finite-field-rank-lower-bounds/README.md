# Lower bounds for the tensor rank of multiplication in F_{2^8}, F_{3^6} and F_{4^6}

Verification files for the paper of the same name (A. R. Pullagurla, 2026).

| Result | Bound | Previous |
|---|---|---|
| Every 8-dim division algebra over F₂ (incl. the AES field F_{2^8}) | rank ≥ 21, so μ₂(8) ∈ [21, 24] | [20, 24] |
| Every 6-dim division algebra over F₃ (incl. F_{3^6}) | rank ≥ 13, so μ₃(6) ∈ [13, 15] | [12, 15] (13 known only for symmetric / L = R decompositions) |
| Every 6-dim division algebra over F₄ (incl. F_{4^6}), computer-assisted | rank ≥ 13, so μ₄(6) ∈ [13, 14] | [12, 14] |
| F₃[x]/(x⁷ − 1) and F₃[x]/(x⁷ + 1) | rank ∈ [14, 16] | [13, 16] |

"Rank" is the general (asymmetric) tensor rank, or bilinear complexity, over the base field.

## Verify

Python 3 standard library only, unless stated otherwise. Run from this folder.

Independent verifiers, written separately from the search code:

    python3 verify/independent/verify_row6_f2_8.py     # F_2, part (1): about 1 s
    python3 verify/independent/verify_row19_f3_6.py    # F_3, part (2) and the corollary: about 5 s
    python3 verify/independent/verify_row14_f4_6.py    # F_4, part (3): exhaustive, about 15-20 min (multiprocessing)

Verifiers from the search:

    python3 verify/search/verify_golay_lower_bound.py  # F_3 Steiner-system argument, F_2 dimension-4 remark
    python3 verify/search/verify_c7_gf3.py             # corollary for length-7 convolutions
    g++ -O3 -std=c++20 verify/search/verify_gf4_12_6_6_theorem.cpp -o gf4 && ./gf4   # F_4 exhaustive search, about 30 s
    python3 verify/search/verify_all_double_down_lb.py # runs all of the above; needs python-sat (CaDiCaL) and g++

Part (1) is a computer-free proof (Section 3 of the paper). Its verifiers check every
numerical step, but the proof does not depend on any computation. Part (2) uses the
uniqueness of the ternary Golay code (Pless 1968) and the classical fact that no three
Steiner systems S(5,6,12) on 12 points are pairwise disjoint; the verifiers also check the
latter exhaustively. Part (3) uses the uniqueness of the quaternary [12,6,6] code
(Bierbrauer–Marcugini–Pambianco) and an exhaustive search, done twice with different
symmetry reductions.

## Files

- `paper/`: LaTeX source and PDF.
- `verify/independent/`: the independent verifiers.
- `verify/search/`: verifiers from the search.
- `logs/`: outputs of all verifiers.

The proofs were found and the code written with substantial AI assistance; correctness
rests on the arguments in the paper and the exact checks above. License: MIT (code),
CC BY 4.0 (paper).
