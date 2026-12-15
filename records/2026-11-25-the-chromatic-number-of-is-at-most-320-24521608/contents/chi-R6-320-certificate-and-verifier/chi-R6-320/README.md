# χ(ℝ⁶) ≤ 320

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24520681.svg)](https://doi.org/10.5281/zenodo.24520681)

Archived on Zenodo: https://doi.org/10.5281/zenodo.24520681 (v1, 25 Nov 2026).

An explicit 320-coloring of 6-dimensional Euclidean space in which no two points at
distance 1 share a color. It improves the previous upper bound χ(ℝ⁶) ≤ 343
(Arman–Bondarenko–Prymak–Radchenko, Electron. J. Combin. 31 (2024) #P2.35).

Companion to χ(ℝ⁵) ≤ 124: https://doi.org/10.5281/zenodo.24516913

## Verify it (about 15 seconds, no dependencies)

```bash
python3 verify/verify.py
```

Needs only Python 3.8+ and its standard library. Every decision is made in exact
integer / rational arithmetic (`fractions.Fraction`); there is no floating point and
no square root. Expected last line:

```
VERIFIED: chi(R^6) <= 320   [...s, exact rational arithmetic only]
```

## The construction

Lattice Λ = L ℤ⁶ (columns of L are the basis), with

```
        1   [ 144  -24  -24  -24  -24  -24 ]
  L = ----- [   0  115  -23  -23  -23  -23 ]
       200  [   0    0  113  -28  -28  -28 ]
            [   0    0    0  109  -36  -36 ]
            [   0    0    0    0  103  -51 ]
            [   0    0    0    0    0   89 ]
```

Color the Voronoi cell of the lattice point L z by

  φ(z) = (z₃, z₂+z₃+z₄, z₆, z₃+z₄+z₅+z₆ mod 2; 16z₁+9z₂+19z₃+9z₄+9z₅+19z₆ mod 20)
       ∈ (ℤ/2)⁴ × ℤ/20.

The kernel of φ is the sublattice S ℤ⁶ with S in `data/certificate.json`
(index 320, Smith normal form (1, 2, 2, 2, 2, 20)).

Key exact quantities (Voronoi cell: 126 facets, 5040 vertices):

| quantity | value |
|---|---|
| diam(V)² | 53571231793822419512673 / 53952305103331107272000 ≈ 0.992937 < 1 |
| min distance² between same-colored cells | > 1.0053 (certified; numerically 1.0026476² ≈ 1.005302) |

## What the verifier checks

1. `[ℤ⁶ : Sℤ⁶] = |det S| = 320` and the lattice basis is non-degenerate.
2. Every listed point is a simple vertex of the polytope cut out by the 126 facet vectors.
3. Walking every edge from every vertex lands on a listed vertex, so the list is all the vertices.
4. No lattice vector cuts the polytope, so it is exactly the Voronoi cell.
5. The cell's diameter (= 2 × max vertex norm, by central symmetry) is below 1.
6. Every same-color lattice vector s with |s|² ≤ 4 carries a separating-hyperplane
   certificate proving dist(V, V + s)² > 1.0053; longer ones are > 1 away automatically.

`verify/verify.py` explains in its header why these steps prove the theorem.

## Corollary: a forbidden distance interval

The same coloring avoids a whole interval of distances: **χ(ℝ⁶, [1, ℓ]) ≤ 320 for all
1 ≤ ℓ ≤ 5031/5000** (≈ 1.0062). Here no two points of the same color may be at any distance in [1, ℓ].
The 343-coloring of Arman–Bondarenko–Prymak–Radchenko (width √(7/6) ≈ 1.080) remains best for 5031/5000 < ℓ < √(7/6).

Two separately written checks (run `verify/verify.py` first):

```bash
python3 verify/verify_interval.py data/certificate.json 5031/5000       # stdlib only, exact, ~215 s
python3 tools/check_voronoi_coloring.py data/source_candidate.json 5031/5000   # needs numpy + scipy, ~170 s
```

`verify_interval.py` reuses the certificate's vertex list (validated by `verify.py`). It enumerates every lattice
vector with |s|² ≤ (1+ℓ)² diam² exactly and checks gap² > ℓ² diam² |g|² for every same-color one.
`check_voronoi_coloring.py` recomputes the Voronoi cell and its own separating vectors from the lattice alone.
In it, floating point only finds candidates, and every decision is exact. Both report a certified width
(min distance between same-colored cells ÷ cell diameter) ≥ 1.006207. Both reject a slightly larger ℓ.
Outputs are in `logs/`.

## Files

| file | contents |
|---|---|
| `data/certificate.json` | the exact certificate checked by `verify/verify.py` |
| `data/source_candidate.json` | the lattice and sublattice as found by the search |
| `verify/verify_interval.py` | exact check of the forbidden-interval corollary (stdlib only) |
| `tools/check_voronoi_coloring.py` | independent exact checker; recomputes the cell from the lattice (numpy/scipy to find, exact to decide) |
| `tools/export_certificate.py` | regenerates `certificate.json` (uses numpy/scipy only to *find* data; nothing it computes is trusted) |
| `logs/` | outputs of this verifier and of two further exact checkers run on the same data |
| `paper/` | the accompanying note (LaTeX source and PDF) |

## How it was found

By AI-assisted computer search: screening of sublattices (all abelian quotient types)
of candidate parent lattices, followed by numerical optimization of the lattice's 21
parameters and rounding to the denominator 200. The proof does not depend on the
search; it rests only on the certificate above.

## License

MIT (see `LICENSE`).
