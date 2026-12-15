# Colorings of ℝᵈ (d = 4–7) avoiding a forbidden interval of distances

Exact certificates and verifiers for the paper "Colorings of ℝᵈ, d = 4,…,7, avoiding a
forbidden interval of distances" (A. R. Pullagurla, 2026). The paper shows
χ(ℝᵈ, [1, ℓ]) ≤ k for:

| d | ℓ = 3/2 | ℓ = 2 | ℓ = 3 |
|---|---|---|---|
| 4 | 112 | 237 | 750 |
| 5 | 405 | 999 | 4352 |
| 6 | 1458 | 4050 | 24576 |
| 7 | 4374 = 2·3⁷ | 16384 = 4⁷ | 156250 = 2·5⁷ |

Each `data/chi_*.json` holds a lattice (Gram matrix `G_num / G_den`), an integer matrix
`H_int` whose columns span the color sublattice (k = |det H|), and ℓ (`interval_ell`).
Some files also include a Delaunay triangulation. The coloring paints each Voronoi cell by
its coset modulo the sublattice. It is valid when every nonzero sublattice vector s
satisfies dist(s, 2V) > ℓ·D, where D is the diameter of the Voronoi cell V.

## Verify (Python 3 standard library only)

Independent verifier, written separately from the search code:

    python3 verify/indep_interval_verify.py data/chi_7d_ell3p0_k156250_famA_A7star.json verify/hints/chi_7d_ell3p0_k156250_famA_A7star.hints.json

It proves a Delaunay triangulation, which gives the Voronoi vertices and D exactly. It then
enumerates every short sublattice vector and checks an exact separating vector for each.
The separating vectors in `verify/hints/` were found numerically by
`verify/gen_interval_hints.py` (numpy/scipy); only their exact check matters. Most cases
take seconds; the d = 7 cases take a few minutes each.

Verifier from the search, which uses the same certificates:

    python3 verify/search_verifiers/verify_chi.py data/chi_4d_ell3p0_k750_famB_A4star.json

## Files

- `data/`: certificates.
- `verify/`: both verifiers and the separating-vector hints.
- `logs/`: outputs of both verifiers (`indep_interval_*.log`, `*.verify_report.json`).
- `paper/`: LaTeX source and PDF.

The colorings were found by an AI-assisted computer search, and the code was written with
substantial AI help. Correctness rests only on the certificates. License: MIT (code), CC BY 4.0 (paper).
