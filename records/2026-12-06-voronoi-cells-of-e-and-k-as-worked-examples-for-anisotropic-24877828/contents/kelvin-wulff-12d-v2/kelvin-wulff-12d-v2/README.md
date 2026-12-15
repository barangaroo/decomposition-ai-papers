# Voronoi cells of E8 and K12 as worked examples for anisotropic surface area (version 2)

Exact checks of facts about lattice Voronoi cells in the setting of Novaga and Song
(arXiv:2611.34898), plus Monte Carlo estimates. Start with `paper/kelvin-wulff-12d-v2.pdf`.
Version 1 of this record: doi:10.5281/zenodo.24734174.

1. **12D quartic convexity window (a routine lemma).** `Phi_eps(x) = |x| (1 + eps (sum u_i^4 - 3/14))`,
   `u = x/|x|`, is convex on R^12 iff `eps` is in `[-7/30, 14/45]`. In the Karma-Rappel normalisation
   `1 - 3e + 4e sum n_i^4` this is the classical threshold `|e| <= 1/15`, in every dimension.
2. **Per(Vor(E8)) = 8 sqrt2** at covolume 1, so `R_surf(E8) = (384/pi^4)^(1/8) = 1.187043042019`.
3. **Design rigidity.** The quartic anisotropic perimeter of Vor(R K12) equals Per_0(K12) for every rotation R
   and every eps; the same holds for Vor(E8) and harmonic perturbations of degree <= 7.
4. **New in version 2: exact values for Z^n, D_n, A_n, n = 8..15.** The Voronoi-relevant vectors of D_n and A_n
   are the roots (short proof in the paper), so every facet is at height 1/sqrt2 and
   `R_surf(D_n) = sqrt2 2^(1/n) / omega_n^(1/n)`, `R_surf(A_n) = sqrt2 (n+1)^(1/(2n)) / omega_n^(1/n)`,
   `R_surf(Z^n) = 2 / omega_n^(1/n)`; and a closed form for A_n^* assuming the permutohedron description of its
   Voronoi cell. These are immediate from classical facts and not claimed as new. The general-n statements are
   a hand proof (roots of D_n, A_n) and an assumption (A_n^*); the verifier checks them exhaustively only for
   n = 8 and 9, and the A_n^* volume identity for n = 8..15.
5. **New in version 2: Monte Carlo estimates (not proofs)** of `R_surf` in dimensions 8 to 15 for 35 lattices
   (laminated lattices from the Nebe-Sloane catalogue, the duals of those in dimensions 13-15, K10, K11, K12, D_n^+,
   A_n^*, glue lattices A_n[s]) and the non-lattice packing D9+, each from two samplers with 10^6 samples.

## Contents

| Path | What it is |
|---|---|
| `paper/` | the note (`.tex`, its two generated table files and other inputs, `.pdf`) |
| `verify/verify.py` | version-1 standard-library verifier of the exact statements of Sections 2-4 (unchanged) |
| `verify/verify_exact_table.py` | standard-library verifier of Section 5 (Lemma 4, Corollary 5); writes `data/exact_table.json` |
| `verify/rsurf_mc.py` | Monte Carlo samplers A and B of Section 6 (NumPy); prints estimates, no verdict |
| `verify/make_tables.py` | writes the paper's tables from `data/*.json` and prints the gaps used in Section 6 |
| `verify/crosscheck_numpy/` | version-1 NumPy cross-checks (unchanged) |
| `data/catalogue_grams.json` | Gram matrices copied from the Nebe-Sloane Catalogue of Lattices (5 December 2026) with the printed invariants |
| `data/exact_table.json` | exact values of Section 5 (decimals) |
| `data/mc_estimates_1e6.json` | Monte Carlo estimates of Section 6 (10^6 samples per sampler; estimates, not proofs) |
| `data/mc_estimates_fresh_2e4.json` | output of the small fresh rerun (2 x 10^4 samples per sampler) recorded in `logs/` |
| `data/v1/` | data files of version 1 (unchanged) |
| `logs/` | outputs of every program, run in a fresh unzipped copy of this archive (see `logs/RUNS.md`) |

## How to verify

```
python3 verify/verify.py                 # expected last line: ALL CHECKS PASSED in ... s (10-30 s)
python3 verify/verify_exact_table.py     # expected last line: ALL EXACT CHECKS PASSED in ... s (1-2 min)
python3 verify/rsurf_mc.py 20000 20000   # Monte Carlo, NumPy; 2-4 minutes; prints estimates only
python3 verify/rsurf_mc.py 1000000 1000000   # the run reported in the paper (see logs/RUNS.md for its runtime)
python3 verify/make_tables.py            # regenerates paper/table_*.tex and prints the gaps
```
The exact verifiers use the standard library only; every `OK`/`PASS` line follows a check that can fail
(assertions in `verify_exact_table.py`; a check that exits with status 1 in the version-1 `verify.py`).
The Monte Carlo program asserts only the structural facts it uses (catalogue invariants, every class of L/2L
covered, slicer convergence, the neighbour radius for D9+) and prints no verdict. The NumPy cross-checks of
version 1 are run as described in `logs/RUNS.md`.

## What this does not show

- The window is the classical `1/15` fourfold-anisotropy threshold in another normalisation; the E8 value and
  the D_n, A_n, Z^n values are immediate consequences of classical facts. None is claimed as new.
- The Monte Carlo values are estimates. No exact surface area is given for those lattices, and no lattice is shown
  to minimise `R_surf` in any dimension. Comparisons are computational observations about the listed point sets.
  Samplers A and B share the list of Voronoi-relevant vectors.
- That values lie below sqrt2 is automatic from `R_surf <= Delta_pack^(-1/n)`.
- Nothing about other anisotropies (for example l_p norms) is claimed.

## Licence

Paper, data and logs: CC BY 4.0. Programs: MIT. See `LICENSE`. The Gram matrices in
`data/catalogue_grams.json` are copied from the Nebe-Sloane Catalogue of Lattices
(http://www.math.rwth-aachen.de/~Gabriele.Nebe/LATTICES/), which states no licence; they are mathematical data
and are credited to that catalogue.
