# Chromatic numbers of ℝ¹¹ … ℝ¹⁴ below 3ⁿ, and colorings of ℝ⁹ and ℝ¹⁰ avoiding an interval of distances

Verification files for the paper of the same name (A. R. Pullagurla, 2026).

## Results

| Bound | Previous best published | Certificate |
|---|---|---|
| χ(ℝ¹¹) ≤ 137781 = 3⁹·7 | 3¹¹ = 177147 | `data/chi_d11_k137781_fib.json` |
| χ(ℝ¹²) ≤ 400221 = 3⁸·61 | 3¹² = 531441 | `data/chi_d12_k400221_fib.json` |
| χ(ℝ¹³) ≤ 1240029 = 3¹¹·7 | 3¹³ = 1594323 | `data/chi_d13_k1240029_fib.json` |
| χ(ℝ¹⁴) ≤ 4251528 = 2³·3¹² | 3¹⁴ = 4782969 | `data/chi_d14_k4251528_fib.json` |
| χ(ℝ⁹, [1, 3/2]) ≤ 82944 | none found | `data/chi_d9_ell1p5_k82944_fib.json` |
| χ(ℝ⁹, [1, 2]) ≤ 393216 | none found | `data/chi_d9_ell2p0_k393216_fib.json` |
| χ(ℝ¹⁰, [1, 3/2]) ≤ 371293 = 13⁵ | none found | `data/chi_d10_ell1p5_k371293_fib.json` |
| χ(ℝ¹⁰, [1, 2]) ≤ 2818048 | none found | `data/chi_d10_ell2p0_k2818048_fib.json` |

χ(ℝⁿ, [1, ℓ]) is the least number of colors with no two points of the same color at a distance in [1, ℓ]. The 3ⁿ bounds are from Arman–Bondarenko–Prymak–Radchenko, EJC 31 (2024) P2.35, Table 1.

## Verify

Python 3.8+ standard library only; all decisions use exact rational arithmetic. From the package root:

    sh verify/run_all.sh

It takes about a minute and writes `logs/`. Reference outputs are already in `logs/`.

| Script | Checks |
|---|---|
| `verify/check_delaunay.py` | The covering radius of A₁₁⁴ (used in 13D and 14D) is √(19/16): 16 orbits of Delaunay polytopes with empty circumspheres, and every facet matched by a certified neighbour, so they tile space. |
| `verify/check_link.py` | The A₁₁⁴ block in the 13D and 14D certificates is exactly the lattice of that Delaunay certificate. |
| `verify/check_fib.py` | Each coloring: identifies every block from its Gram matrix, bounds the cell diameter, enumerates all same-colored vectors that need checking (it does not read them from the certificate), and checks every separation exactly. |
| `verify/verify_fib_2.py` (+ `indep_verify_exact.py`) | A separately written second verifier for the colorings; it re-verifies the A₁₁⁴ Delaunay certificate itself. |

## Certificate format

Each `chi_*.json` gives the Gram matrix `G_L` of a lattice Λ, an integer matrix `S` with |det S| = k, the block sizes, and for each same-colored lattice vector `z` a list of lattice vectors `v` with nonnegative multipliers `lam`. The coloring colors the Voronoi cell of Λ at Lz by the coset z + SZⁿ. The paper explains why the checks prove the bounds.

The colorings were found by computer search with substantial AI assistance; correctness rests on the exact certificates. License: MIT (code), CC BY 4.0 (paper).
