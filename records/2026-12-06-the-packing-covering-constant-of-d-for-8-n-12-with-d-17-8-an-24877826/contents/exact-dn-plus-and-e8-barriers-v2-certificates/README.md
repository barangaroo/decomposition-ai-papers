# Packing–covering constant of D_n^+ for 8 ≤ n ≤ 12, and whole-cell colourings of E_8 (version 2)

Author: Aditya Reddy Pullagurla (independent researcher, Sydney, Australia; ORCID 0009-0005-2870-4637).
Preprint, not peer reviewed. Version 2 of doi:10.5281/zenodo.24561586.

This archive accompanies the paper `paper/main.pdf` (LaTeX source `paper/main.tex`). It proves:

1. **Theorem 1.** For 8 ≤ n ≤ 12 the set D_n^+ = D_n ∪ (D_n + (1/2)^n) has minimal distance √2 and squared
   covering radius exactly n/8 (n even) or (2n−1)/16 (n odd). So γ(D_n^+)² = n/4 or (2n−1)/8, and in particular
   γ(D_9^+) = √(17/8) ≈ 1.4577380. Version 1 proved only the lower bounds; version 2 adds the matching upper bound.
2. **Theorem 3** (proof unchanged from version 1). A colouring of ℝ⁸ with no monochromatic pair at distance 2 that is
   constant on each open Voronoi cell of E_8 (cell diameter 2) uses at least 2401 colours. For colourings by the
   cosets of a sublattice of E_8 this bound, and its attainment by the sublattice (3+ω)E_8, is Theorem 5.4 of
   Ivanov and Glushkova (arXiv:2609.20436v1). The only new part is that the bound holds for all whole-cell
   colourings, periodic or not (via Viazovska's theorem). With a boundary rule given in the paper (each point takes the
   colour of its lexicographically least nearest E_8 point), the (3+ω)E_8 colouring meets the hypotheses, so the
   minimum is exactly 2401.

## How to verify

Requirements: Python 3 (standard library only) and a C++20 compiler.

```sh
sh verify/run_all.sh
```

Expected output: each of the six steps prints its log and `exit 0`, and the last line is
`All six programs exited with status 0.` The script stops with a nonzero status at the first failed assertion.
Logs are written to `logs/`.

| Step | Program | What it checks | Exit | Wall time |
|---|---|---|---|---|
| 1 | `verify/verify_covering_radius_vrep.py` (new) | λ₁² = 2; exact distance from h_n to D_n^+; maximum of the paper's bound over the vertices of P₊ and P₋, listed from the vertices of the simplex P and the crossings of H = 0 on its edges; prints the n = 9 vertex table | 0 | 5 s |
| 2 | `verify/verify_covering_radius_hrep.cpp` (new) | exact distance from h_n to D_n^+; the same maximum, with the vertices found by solving every n×n subsystem of the n+2 defining inequalities | 0 | under 1 s |
| 3, 4 | `verify/verify_dn_plus_obstruction.{py,cpp}` (from version 1, output labels reworded) | λ₁² = 2, kissing numbers and the lower bounds of Theorem 1 | 0 | 2 s |
| 5, 6 | `verify/verify_8d_floor_{py.py,cpp.cpp}` (from version 1, output labels reworded, one assertion added) | all 117,360 × 240 root inner products and the other checks of Theorem 3; the final colour-count line asserts only the arithmetic (next E_8 norm 14, (14/2)⁴ = 2401) | 0 | 5 s |

Times (whole seconds, from `run_all.sh`) are from a fresh unzip on an Apple M5 Max (one thread, Python 3.9.6,
Apple clang 21); the C++ steps take under 1 s each. The whole script, including compilation, took 18.8 s.
See `logs/fresh_run_summary.txt`.

All arithmetic is exact (Python `fractions.Fraction`, C++ 64- and 128-bit integers). Programs 1 and 2 share no code
and enumerate the vertices in different ways; both find 21, 30, 31, 42 and 43 vertices of P₊ for n = 8, …, 12, and
Program 1 asserts these counts. Every verdict line is printed only after the assertion that checks it (for the
final line of programs 5 and 6, only the arithmetic is asserted). Program 1 also compares the bound of
Lemma 4 with the exact distance at 2000 random rational points; that part is illustrative and not part of the proof.

**Not checked by the programs:** Lemma 4 (parity bound), the convexity step that reduces the covering radius to the
vertices of P₊ and P₋ (Lemma 5 is checked), and the use of Viazovska's theorem in Theorem 3. These are proved in the paper. For n = 9 the
vertex values are also derived by hand in the paper.

**Mutation tests** (run on a fresh copy, recorded in `logs/mutation_tests.txt`): lowering the asserted squared covering
radius for odd n by 1/1000; removing all edge-crossing vertices, or only those on edges at v₀ or vₙ (Python); making the
constraint on H vacuous (C++); and changing the colour-count assertion of program 5 each make the program exit with status 1.

## Contents

- `paper/` — `main.tex`, `main.pdf`.
- `verify/` — the six programs and `run_all.sh`.
- `logs/` — logs from a fresh run of `run_all.sh`, the run summary, and the mutation tests (local paths removed).
- `LICENSE` — licence terms.
- `SHA256SUMS.txt` — SHA-256 checksums of all other files (`shasum -a 256 -c SHA256SUMS.txt`).

## Changes since version 1

Adds the upper bound for the covering radius of D_n^+ (so the values are exact), the corollary for n = 9, two new
programs, and updated lattice comparison values. The version 1 programs are included with reworded output labels,
tidied comments and one added assertion; their computations are unchanged. The proof of Theorem 3 is unchanged; the
paper now cites Ivanov–Glushkova's Theorem 5.4 for the sublattice case and the sharpness of 2401.

Text and code were produced with substantial help from AI systems (Google Gemini, Anthropic Claude, OpenAI ChatGPT);
the author directed the work.
