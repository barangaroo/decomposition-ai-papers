# χ(ℝ⁷) ≤ 832

An explicit 832-coloring of 7-dimensional Euclidean space in which no two points at
distance 1 share a color. It improves the previous upper bound χ(ℝ⁷) ≤ 1029
(Ivanov–Glushkova, arXiv:2609.20436, 2026), which improved χ(ℝ⁷) ≤ 1372
(Arman–Bondarenko–Prymak–Radchenko, Electron. J. Combin. 31 (2024) #P2.35).

Companion records: χ(ℝ⁵) ≤ 124 (https://doi.org/10.5281/zenodo.24516913),
χ(ℝ⁶) ≤ 320 (https://doi.org/10.5281/zenodo.24520681).

## Verify it (about 3–4 minutes, no dependencies)

```bash
python3 verify/verify.py
```

Needs only Python 3.8+ and its standard library. Every decision is made in exact
integer / rational arithmetic (`fractions.Fraction`); there is no floating point and
no square root. Expected last line:

```
VERIFIED: chi(R^7) <= 832   [...s, exact rational arithmetic only]
```

## The construction

Lattice Λ = L ℤ⁷ (columns of L are the basis), with

```
         1   [ 2565  -366  -366  -366  -366  -366  -366 ]
  L = ------ [    0  2902  -484  -484  -484  -484  -484 ]
       4998  [    0     0  2861  -572  -572  -572  -572 ]
             [    0     0     0  2804  -701  -701  -701 ]
             [    0     0     0     0  2715  -905  -905 ]
             [    0     0     0     0     0  2559 -1280 ]
             [    0     0     0     0     0     0  2216 ]
```

Color the Voronoi cell of the lattice point L z by

  φ(z) = (z₂, z₃, z₂+z₃+z₄, z₅, z₂+z₃+z₄+z₅+z₆ mod 2; 6z₁+z₂+z₃+z₄+z₅+z₆+z₇ mod 26)
       ∈ (ℤ/2)⁵ × ℤ/26.

The kernel of φ is the sublattice S ℤ⁷ with S in `data/certificate.json`
(index 832, Smith normal form (1, 2, 2, 2, 2, 2, 26)).

Key exact quantities (Voronoi cell: 254 facets, 40320 vertices):

| quantity | value |
|---|---|
| diam(V)² | 12521072963289573722179136732110549950813740609 / 12535995870791505750149059508443360063203393600 ≈ 0.998810 < 1 |
| min distance² between same-colored cells | > 1.0014 (certified; numerically 1.0007374² ≈ 1.001475) |

## Interval corollary (about 2–3 hours, no dependencies)

```bash
python3 verify/verify_interval.py data/certificate.json 1001/1000
```

Run `verify/verify.py` first. `verify_interval.py` then checks, in exact arithmetic,
that every same-color vector with |s|² ≤ (1+ℓ)² diam(V)² is separated from 2V by more
than ℓ·diam(V):

  χ(ℝ⁷, [1, ℓ]) ≤ 832 for ℓ = 1001/1000 (certified width ≥ 1.001334).

## Further exact checkers

`logs/` holds the outputs of three further exact checkers run on the same lattice:
`highd_exact_verify.py`, and `certify.py` and `check_voronoi_coloring.py`, which
recompute the Voronoi cell from the lattice alone. The last two were written for
d ≤ 6 and were run with small changes that affect only speed or a floating-point
seeding step; `protocol/` contains the patched copies and their diffs against the
originals. All agree on 40320 vertices, 254 facets, diam² = 0.998809595…, and
min same-color distance 1.0007374….

## What the verifier checks

1. `[ℤ⁷ : Sℤ⁷] = |det S| = 832` and the lattice basis is non-degenerate.
2. Every listed point is a simple vertex of the polytope cut out by the 254 facet vectors.
3. Walking every edge from every vertex lands on a listed vertex, so the list is all the vertices.
4. No lattice vector cuts the polytope, so it is exactly the Voronoi cell.
5. The cell's diameter (= 2 × max vertex norm, by central symmetry) is below 1.
6. Every same-color lattice vector s with |s|² ≤ 4 carries a separating-hyperplane
   certificate proving dist(V, V + s)² > 1.0014; longer ones are > 1 away automatically.

`verify/verify.py` explains in its header why these steps prove the theorem.

## Files

| file | contents |
|---|---|
| `data/certificate.json` | the exact certificate checked by `verify/verify.py` |
| `data/source_candidate.json` | the lattice and sublattice as found by the search |
| `verify/verify_interval.py` | checks the interval corollary χ(ℝ⁷, [1, ℓ]) ≤ 832 from the same certificate |
| `tools/export_certificate.py` | regenerates `certificate.json` (uses numpy/scipy only to *find* data; nothing it computes is trusted) |
| `logs/` | outputs of this verifier and of the further exact checkers run on the same data |
| `protocol/` | patched copies of `certify.py` (Qhull seeding, hash dedup) and `check_voronoi_coloring.py` (2R diameter), with diffs |
| `paper/` | the accompanying note (LaTeX source and PDF) |

## How it was found

By AI-assisted computer search: screening of sublattices (all abelian quotient types)
of A₇*, D₇*, E₇* and E₇, followed by numerical optimization of the lattice's 28
parameters and rounding to the denominator 4998. The proof does not depend on the
search; it rests only on the certificate above.

## License

MIT (see `LICENSE`).
