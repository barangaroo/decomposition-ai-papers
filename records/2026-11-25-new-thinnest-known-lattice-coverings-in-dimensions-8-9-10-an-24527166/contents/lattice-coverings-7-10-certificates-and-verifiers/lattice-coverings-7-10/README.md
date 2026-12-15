# Lattice coverings (n = 8, 9, 10) and packing–coverings (n = 7–10)

Exact certificates and verifiers for the paper "New thinnest known lattice coverings in
dimensions 8, 9, 10 and lattice packing–coverings in dimensions 7–10" (A. R. Pullagurla, 2026).

| Lattice | File | Value | Previous best (lattice) |
|---|---|---|---|
| Λ₈ | `data/d8_theta_E8_S6xZ2_3p1205_orbit_cert.json` | Θ = 3.1206784037… | 3.142202 (Dutour Sikirić–Schürmann–Vallentin 2008) |
| Λ₉ | `data/d9_theta_L9_m5r2_S8xS1_orbit_cert.json` | Θ = 4.0766907485… | 4.268575 (same) |
| Λ₁₀ | `data/d10_theta_L10_m5r2_S9xS1_orbit_cert.json` | Θ = 4.7604485219… | 5.154463 (same) |
| L₉ (remark) | `data/d9_theta_L9_5_c19_54_exact_orbit_cert.json` | Θ = 4.1409925618… (closed form) | — |
| Γ₇ | `data/d7_gamma_full_E7_star_p.json` | γ = 1.49495773817… | 1.494983 (Schürmann 2009, as quoted in arXiv:2609.30513) |
| Γ₈ | `data/d8_gamma_E8_tabu_1p41409.json` | γ = 1.41409673198… | 1.41413038 (Li–Zong, arXiv:2609.22887) |
| Γ₉ | `data/d9_gamma_L9_sh_10_9_orbit_cert.json` | γ = √(7/3) | 1.57982271 (Li–Zong) |
| Γ₁₀ | `data/d10_gamma_L10_sh_10_9_orbit_cert.json` | γ = √(12/5) | 1.56347674 (Li–Zong) |

Conventions: Θ = κₙ μⁿ / det Λ and γ = μ / (λ₁/2) = 2μ/λ₁ (μ = covering radius).

## Verify (Python 3 standard library only)

Independent verifier, written separately from the search code:

    python3 verify/indep_delaunay_verify.py data/*.json

Most lattices take under 15 s each; Γ₇ takes about 1 min and Γ₈ about 10 min.

Verifiers from the search, which use the same certificates:

    python3 verify/search_verifiers/verify_covering_orbit.py data/d9_theta_L9_m5r2_S8xS1_orbit_cert.json
    python3 verify/search_verifiers/verify_covering.py data/d7_gamma_full_E7_star_p.json

`verify_covering_orbit.py` handles the `*_orbit_cert.json` files and `verify_covering.py`
handles the two triangulation files (Γ₇, Γ₈).

Both verifiers prove that the listed polytopes form the whole Delaunay subdivision. They
check empty circumspheres by exact Fincke–Pohst enumeration, and they check either facet
pairing plus a volume sum, or closure under facet crossing modulo automorphisms. The
covering radius is then the largest circumradius. See Section 3 of the paper.

## Files

- `data/`: certificates (Gram matrix `G_num / G_den` plus Delaunay data).
- `verify/`: the two verifiers.
- `logs/`: outputs of both verifiers (`indep_delaunay_*.log`, `*.verify_report.json`).
- `paper/`: LaTeX source and PDF.

The lattices were found by an AI-assisted computer search, and the code was written with
substantial AI help. Correctness rests only on the certificates. License: MIT (code), CC BY 4.0 (paper).
