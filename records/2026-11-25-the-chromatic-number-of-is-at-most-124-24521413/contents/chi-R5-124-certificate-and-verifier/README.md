# χ(ℝ⁵) ≤ 124

An explicit 124-coloring of 5-dimensional Euclidean space in which no two points at
distance 1 share a color. It improves the previous upper bound χ(ℝ⁵) ≤ 132
(Ivanov–Glushkova, arXiv:2609.20436, 2026), which improved χ(ℝ⁵) ≤ 140
(Arman–Bondarenko–Prymak–Radchenko, Electron. J. Combin. 31 (2024) #P2.35).

## Verify it (about 25 seconds, no dependencies)

```bash
python3 verify/verify.py
```

Needs only Python 3.8+ and its standard library. Every decision is made in exact
rational arithmetic (`fractions.Fraction`); there is no floating point and no
square root. Expected last line:

```
VERIFIED: chi(R^5) <= 124   [...s, exact rational arithmetic only]
```

## The construction

Lattice Λ = L ℤ⁵ (columns of L are the basis), with

```
        1   [ 694  -19  338  -288  -372 ]
  L = ----- [   0  696  347  -294  -385 ]
       999  [   0    0  561  -186  -252 ]
            [   0    0    0   500  -244 ]
            [   0    0    0     0   472 ]
```

Color the Voronoi cell of the lattice point L z by

  φ(z) = (z₁ mod 2, z₂ mod 2, 27z₁ + 27z₂ + z₃ + 23z₄ + 20z₅ mod 31) ∈ ℤ/2 × ℤ/2 × ℤ/31 ≅ ℤ/2 × ℤ/62.

The kernel of φ is the sublattice S ℤ⁵ with S in `data/certificate.json`
(index 124, Smith normal form (1, 1, 1, 2, 62)).

Key exact quantities (Voronoi cell: 62 facets, 720 vertices):

| quantity | value |
|---|---|
| diam(V)² | 1304653725367470564540221 / 1307748342499633267200000 ≈ 0.997634 < 1 |
| min distance² between same-colored cells | 42859588398212038 / 42726404206255365 ≈ 1.003117 > 1 |

## What the verifier checks

1. `[ℤ⁵ : Sℤ⁵] = |det S| = 124` and the lattice basis is non-degenerate.
2. Every listed point is a simple vertex of the polytope cut out by the 62 facet vectors.
3. Walking every edge from every vertex lands on a listed vertex, so the list is all the vertices.
4. No lattice vector cuts the polytope, so it is exactly the Voronoi cell.
5. The cell's diameter is below 1.
6. Every same-color lattice vector s with |s|² ≤ 4 carries a separating-hyperplane
   certificate proving dist(V, V + s) > 1; longer ones are > 1 away automatically.

`verify/verify.py` explains in its header why these steps prove the theorem.

## Corollary: a forbidden distance interval

The same coloring avoids a whole interval of distances: **χ(ℝ⁵, [1, ℓ]) ≤ 124 for all
1 ≤ ℓ ≤ 10027/10000** (≈ 1.0027). Here no two points of the same color may be at any distance in [1, ℓ].
Ivanov–Glushkova's 132-coloring (margin 101/100) remains best for 10027/10000 < ℓ ≤ 101/100.

Two separately written checks (run `verify/verify.py` first):

```bash
python3 verify/verify_interval.py data/certificate.json 10027/10000       # stdlib only, exact, ~13 s
python3 tools/check_voronoi_coloring.py data/source_candidate.json 10027/10000   # needs numpy + scipy, ~5 s
```

`verify_interval.py` reuses the certificate's vertex list (validated by `verify.py`). It enumerates every lattice
vector with |s|² ≤ (1+ℓ)² diam² exactly and checks gap² > ℓ² diam² |g|² for every same-color one.
`check_voronoi_coloring.py` recomputes the Voronoi cell and its own separating vectors from the lattice alone.
In it, floating point only finds candidates, and every decision is exact. Both report a certified width
(min distance between same-colored cells ÷ cell diameter) ≥ 1.002744. Both reject a slightly larger ℓ.
Outputs are in `logs/`.

## Files

| file | contents |
|---|---|
| `data/certificate.json` | the exact certificate checked by `verify/verify.py` |
| `data/source_candidate.json` | the lattice and sublattice as found by the search |
| `data/ivanov_format_certificate.json` | the same coloring in the format of the verifier in [ivaleo/Chromatic](https://github.com/ivaleo/Chromatic) (`verify_exact_voronoi.py`), which also passes it |
| `verify/verify_interval.py` | exact check of the forbidden-interval corollary (stdlib only) |
| `tools/check_voronoi_coloring.py` | independent exact checker; recomputes the cell from the lattice (numpy/scipy to find, exact to decide) |
| `tools/export_certificate.py` | regenerates `certificate.json` (uses numpy/scipy only to *find* data; nothing it computes is trusted) |
| `logs/` | outputs of `verify.py` and of both interval checks on this data |
| `paper/` | the accompanying note (LaTeX source and PDF) |

## How it was found

By AI-assisted computer search: screening of sublattices of candidate parent lattices,
followed by numerical optimization of the lattice's 15 parameters and rounding to the
denominator 999. The proof does not depend on the search; it rests only on the
certificate above.

## License

MIT (see `LICENSE`).
