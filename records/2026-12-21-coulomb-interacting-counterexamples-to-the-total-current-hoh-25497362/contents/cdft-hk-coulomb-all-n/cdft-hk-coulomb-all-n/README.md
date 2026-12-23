# Coulomb-interacting counterexamples to the total-current Hohenberg–Kohn conjecture for N ≥ 2 spinless and even N ≥ 4 spin-½ electrons without Zeeman term

Aditya Reddy Pullagurla (decomposition.ai), 21 December 2026. DOI: reserved at upload. Preprint, not peer reviewed.

## What this archive contains

The paper proves (Theorems 1.1 and 1.2) that for every N ≥ 2 spinless electrons, and for every even N ≥ 4 spin-½ electrons with a Hamiltonian without Zeeman term, at full Coulomb repulsion in ℝ³, there are a real, axisymmetric, smooth, compactly supported scalar potential v and a smooth, divergence-free, azimuthal vector potential A, bounded with all its derivatives, with curl A ≠ 0 and |A(x)| ≤ C(1+|x|)^(−4) such that the Hamiltonians with (v, A) and (v, −A) have simple isolated ground states with the same density, positive everywhere, and zero physical current everywhere. A and −A are not gauge equivalent, so the total-current Hohenberg–Kohn conjecture fails for these N. No sharp decay rate of the derivatives of A is established. The case N = 2, with a smooth bounded scalar potential and a continuous A, was proved by A. Laestadius (arXiv:2612.22943v1, an unrefereed preprint); this paper follows his method and proves every step itself. The thresholds and final bounds may depend on N.

| Path | Content |
|---|---|
| `paper/` | LaTeX source and PDF; `paper/figures/make_fig1.py` draws the schematic Figure 1. |
| `verify/seed_bounds.py` | Exact interval arithmetic (integers at scale 10^20, outward rounding) for the numerical inequalities of the reference pair (Section 3): Bessel zero brackets j₀,₁ < 2.41 < 3.80 < j₁,₁, the sign of a test-function boundary term, two trace and Parseval margins, and rational margins. |
| `verify/shell_bounds.py` | Exact rational checks of the elementary inequalities of Sections 4–5 that involve only the reference-pair constants (shell spacing checked for K ≤ 300 shells; proved in the paper for every K). |
| `verify/check.py` | Runs both scripts and their mutation modes and asserts their verdicts. |
| `verify/stress.py` | Double-precision recomputation of the Bessel zeros and the boundary term (a cross-check), 9 altered copies of the scripts that must fail, and the `python -O` refusal. |
| `logs/` | Replay logs from a fresh unzip. |
| `PRIOR_WORK_SWEEP_2026-12-21.md` | Dated search for earlier work. |
| `prior_work/` | DataCite metadata (read 21 December 2026) of the Zenodo record doi:10.5281/zenodo.25032917 discussed in Section 9. |
| `SHA256SUMS`, `LICENSE` | Checksums; licences (CC BY 4.0 for text, MIT for code). |

## How to verify

Needs Python 3.9 or later (standard library only). Do not pass `-O` to Python.

```bash
shasum -a 256 -c SHA256SUMS
cd verify
python3 check.py
python3 stress.py
```

On an Apple M5 Max (macOS, Python 3, one thread), `check.py` takes about 1 s and `stress.py` about 1 s. Their last lines, printed only after all assertions hold, are

```
check: seed_bounds 7 checks, shell_bounds 6 checks; all assertions held
stress: all assertions held: 32 checks, 9 altered copies rejected
```

## What is not checked by code

The theorems are proved on paper (Sections 2–7 of the paper). The scripts check finitely many numerical inequalities used in Sections 3–5; they do not check the analytic arguments. The proofs were read by AI referees, not by specialists.
