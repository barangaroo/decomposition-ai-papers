# Same density, zero current, different magnetic fields: total-current Hohenberg–Kohn counterexamples for noninteracting spinless fermions, N divisible by 2, 3, 5 or 7

Aditya Reddy Pullagurla (decomposition.ai), 21 December 2026. DOI: reserved at upload. Preprint, not peer reviewed.

## What this archive contains

The total-current Hohenberg–Kohn conjecture, as formulated by Laestadius and Csirik (arXiv:2610.27294v1, an unrefereed preprint), asserts that the ground-state density ρ and total current j = jᵖ + ρA of a nondegenerate ground state determine v up to a constant and A up to a gauge. They disproved it for N = 2 noninteracting spinless fermions (and four spin-½ particles without Zeeman coupling); Laestadius (arXiv:2612.22943v1) did so for N = 2 with Coulomb repulsion. The paper (Theorem 1.1) shows that for noninteracting spinless fermions the conjecture fails in ℝ³ for every N ≥ 2 divisible by 2, 3, 5 or 7: H(v, A) and H(v, −A) have simple, isolated N-particle ground states with the same density ρ > 0 and zero total current, with ∇×A ≠ 0. For even N, v and A are smooth and bounded (Theorem 3.2, which uses the planar construction of Laestadius and Csirik as stated there). For N divisible by 3, 5 or 7 (even such N are also covered by the bounded construction), a second construction gives smooth bounded A and smooth v with v − (x² + y²) bounded on each slab |z| ≤ Z; for N ∈ {3, 5, 7} and any c > N − 1, v = v⊥(x, y) + c²z² − c and the density is the Gaussian (N/π)√(c/π) e^(−x²−y²−cz²) (Theorem 4.4, computer-assisted; N₀ = 2 is the Gaussian example of Laestadius and Csirik); for multiples N = N₀M with N₀ ∈ {3, 5, 7} and M ≥ 2 the axial potential is a bounded chain of M widely separated wells, whose M lowest states are occupied, and the density is Gaussian only in x, y. Spin-½ without Zeeman coupling: N = 2N_orb with N_orb ≥ 2 divisible by 2, 3, 5 or 7, bounded potentials when 4 divides N; for odd N_orb (e.g. N = 6) v is unbounded (Corollary 5.1). Odd N not divisible by 3, 5 or 7 (from N = 11 on) are not covered.

| Path | Content |
|---|---|
| `paper/` | LaTeX source and PDF; `paper/figures/make_fig1.py` draws the schematic Figure 1 (`fig1.tex`). |
| `verify/gaussian_family.py` | Exact interval and Sturm-sequence checks of the inequalities in the proof of Theorem 4.4 (N₀ = 3, 5, 7; N₀ = 2 as calibration). |
| `verify/check.py` | Runs it and checks its final line and reported rows. |
| `verify/stress.py` | Independent floating-point cross-checks (quadrature and Newton iteration, finite-volume spectra, Pöschl–Teller level counts, the planar pair of Laestadius and Csirik), exact identities at random rational points, four known-false control statements that must be refuted, and 3 altered copies of the verifier that must each fail with the expected assertion. |
| `logs/` | Replay logs from a fresh unzip. |
| `PRIOR_WORK_SWEEP_2026-12-21.md` | Dated search for earlier work. |
| `DATACITE_zenodo.25032917_2026-12-21.json` | DataCite metadata of doi:10.5281/zenodo.25032917 (Zixuan He), fetched from api.datacite.org on 21 December 2026 (CC0 metadata). |
| `SHA256SUMS`, `LICENSE` | Checksums; licences (CC BY 4.0 for text, MIT for code). |

## How to verify

Needs Python 3.9 or later (standard library only). Do not pass `-O` to Python.

```bash
shasum -a 256 -c SHA256SUMS
cd verify
python3 check.py
python3 stress.py
```

On an Apple M5 Max (macOS, Python 3, one thread), `check.py` takes 2 s and `stress.py` 5 s. Their last lines, printed only after all assertions hold, are

```
check: all assertions held: Theorem 4.4 (N_0 = 2, 3, 5, 7)
stress: all assertions held: 1050 checks, 4 negative controls, 3 mutations rejected
```

## What is not checked by code

The analytic parts of the proofs (Lemmas 3.1, 4.1–4.3 and the reductions in Theorems 3.2 and 4.4) are proved on paper and were read by AI referees, not by specialists. Theorem 3.2 uses the planar construction of arXiv:2610.27294v1 as stated there.
