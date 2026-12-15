# Thinner lattice coverings in dimensions 11, 12 and 15, and a lattice packing–covering constant in dimension 13

Verification files for the paper of the same name (A. R. Pullagurla, 2026).

## Results

| Quantity | New value | Previous best published | Certificate |
|---|---|---|---|
| Θ₁₁ (covering density) | 5.5014843304 | 5.505591 (Dutour Sikirić–Schürmann–Vallentin 2008, Table 2) | `data/d11_theta_L11_m6r3_S10xS1_orbit_cert.json` |
| Θ₁₂ | 6.4637953219 | 7.465518 (same) | `data/d12_theta_L12_5_S12_orbit_cert.json` |
| Θ₁₅ | 10.9115487102 | 11.004951 (same) | `data/d15_theta_L15_7_S15_orbit_cert.json` |
| γ₁₃ (packing–covering constant) | √(75/26) = 1.6984155512 | 1.718249, the Coxeter lattice A₁₃⁷ (from Schürmann–Vallentin 2006) | `data/d13_gamma_projA14r3_S12xS3_orbit_cert.json` |

Θ = κₙ μⁿ / det Λ and γ = 2μ / λ₁, where μ is the covering radius and λ₁ the minimal distance.

The lattices (paper, Section 2):
- Λ₁₂ = L₁₂,₅(79/100) and Λ₁₅ = L₁₅,₇(1/2), where L_{n,m}(c) = ℤⁿ + ℤ(1/m)𝟏 with Gram matrix I + cJ on ℤⁿ.
- Λ₁₁ = ℤ¹⁰ ⊕ ℤ + ℤ(1/6)(𝟏₁₀, 3), with an explicit quadratic form.
- Γ₁₃ is the projection of A₁₄⁵ along a glue vector, with one block rescaled by 13/8.

## Verify

Python 3.8+ standard library only; all decisions are exact. From the package root:

    sh verify/run_all.sh

It takes about 10 minutes on 8 cores; the 13-dimensional certificate dominates. Reference outputs are in `logs/`.

| Script | Checks |
|---|---|
| `verify/construct_check.py` | The Gram matrix in each certificate is exactly the lattice described in the paper. |
| `verify/check_delaunay.py` | For each Delaunay-polytope orbit: the vertices are co-spherical; the triangulation is valid; the polytope's facets are derived from it (not read from the certificate). Every facet has a certified neighbour (a lattice automorphism U with UᵀGU = G, \|det U\| = 1). Every circumsphere is empty and meets the lattice exactly in the vertices. So the polytopes tile space and μ² is the largest circumradius². Also: det G, λ₁² and kissing number. |
| `verify/verify_delaunay_2.py` | A separately written second verifier of the same certificates. |
| `verify/numeric_holes.py` (needs numpy; not part of the proof) | A floating-point search for deep holes using only the Gram matrix. |

The lattices were found by computer search with substantial AI assistance; correctness rests on the exact certificates. License: MIT (code), CC BY 4.0 (paper).
