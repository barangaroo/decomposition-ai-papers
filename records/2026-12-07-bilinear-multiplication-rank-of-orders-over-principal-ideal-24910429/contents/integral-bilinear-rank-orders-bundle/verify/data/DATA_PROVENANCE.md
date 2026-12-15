# Verification Data Provenance

This directory contains the two exhaustive finite-field orbit/decomposition census files used by the C++17 degree-4 and degree-5 lifting verifiers in `verify/cpp/`.

## 1. `y4_K8.txt`

- **Contents:** All $9{,}248$ distinct minimal rank-$8$ decompositions (spanning $1{,}440$ distinct $8$-dimensional subspaces of $M_4(\mathbb{F}_2)$) of $\mathbb{F}_2[y]/(y^4)$, stored as 8 space-separated rank-$1$ matrix indices per line.
- **Line count:** $9{,}248$ lines ($226{,}260$ bytes).
- **SHA-256:** `48be4b245f39c3797be8fd229ec68ac2df491bcd7bf3cdf6db300f407d36272e`
- **Provenance & Regeneration:** Generated from scratch by `verify/cpp/deg4_analyze.cpp` (which independently proves `0` rank-$7$ decompositions of $\mathbb{F}_2[y]/(y^4)$, enumerates all $9{,}248$ rank-$8$ decompositions spanning $1{,}440$ distinct $8$-dimensional subspaces, and verifies mod-$4$ liftability across all $16$ mod-$4$ quartic classes). Running `verify/run_all.py --full` regenerates `y4_K8.txt` to a temporary file and asserts byte-for-byte SHA-256 identity with `verify/data/y4_K8.txt`.

## 2. `orbits_658_hlift.txt`

- **Contents:** Complete list of all $658$ $H_{\mathrm{lift}}$-orbits (representing all $146{,}944$ $11$-dimensional subspaces and all $15{,}434$ representative bases, totaling $1{,}707{,}520$ minimal rank-$11$ decompositions) of $\mathbb{F}_2[y]/(y^5)$.
- **Line count:** $659$ lines ($36{,}441$ bytes; header `658` followed by `orbit_size` and 11 hex $25$-bit RREF subspace masks per line).
- **SHA-256:** `349d9f3ea3b4c68e34c6a5b51895d8db788a5c8d0577f9b6802989622029c74a`
- **Provenance:** External census dependency from A. R. Pullagurla, *Bilinear rank over $\mathbb{Z}$ that exceeds the rank over every field, and 2-adic non-liftability of matrix multiplication schemes*, Zenodo v2 (2026), https://doi.org/10.5281/zenodo.24561144 (concept DOI https://doi.org/10.5281/zenodo.24529724), which establishes both $R_{\mathbb{F}_2}(\mathbb{F}_2[y]/(y^5)) = 11$ and completeness of these $658$ $H_{\mathrm{lift}}$-orbits. Used by `verify/cpp/deg5_all_mod8.cpp` and `verify/cpp/deg5_y5m4_mod16.cpp`.
