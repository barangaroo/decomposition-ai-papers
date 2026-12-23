# Coulomb-interacting counterexamples to the total-current Hohenberg–Kohn conjecture for N ≥ 2 spinless and even N ≥ 4 spin-½ electrons without Zeeman term

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-21 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25497362.svg)](https://doi.org/10.5281/zenodo.25497362)

- **Read:** [cdft-hk-coulomb-all-n.pdf](cdft-hk-coulomb-all-n.pdf) · [web page](https://decomposition.ai/papers/cdft-hk-coulomb-all-n/) · [Zenodo record](https://zenodo.org/records/25497362)
- **Cite:** [doi:10.5281/zenodo.25497362](https://doi.org/10.5281/zenodo.25497362) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Quantum Information and Physics · Mathematical Physics
- **Keywords:** current-density functional theory, Hohenberg-Kohn theorem, total current, Coulomb interaction, magnetic Schrödinger operator, Leray-Schauder degree, inverse problem

## Abstract

The total-current Hohenberg–Kohn conjecture asserts that the density and the physical (total) current density of a nondegenerate ground state of an electronic system determine the external scalar potential up to a constant and the vector potential up to a gauge. For two spinless electrons with full Coulomb repulsion it was disproved by A. Laestadius (arXiv:2612.22943v1, an unrefereed preprint). We prove that it fails for every number $N\ge2$ of spinless electrons and for every even number $N\ge4$ of spin-1/2 electrons without Zeeman term, at full Coulomb coupling in $\mathbb{R}^3$. For each such $N$ we construct a real, axisymmetric, smooth, compactly supported scalar potential $v$ and a smooth, divergence-free, azimuthal vector potential $\mathbf A$, bounded with all its derivatives, with nonzero curl and $|\mathbf A(x)|\le C(1+|x|)^{-4}$ such that $H(v,\mathbf A)$ and $H(v,-\mathbf A)$ have simple isolated ground states with the same density, positive everywhere, and identically zero physical current; $\mathbf A$ and $-\mathbf A$ are not gauge equivalent. The thresholds and final bounds may depend on $N$. Preprint, not peer reviewed.

**Background.** Garrigue (2020) and Penz et al. (2023) recorded the many-electron question as open. Laestadius and Csirik (arXiv:2610.27294v1) gave counterexamples for two noninteracting spinless fermions, four noninteracting spin-1/2 fermions without Zeeman term, and two Coulomb-interacting fermions in antisymmetric spatial states with Dirac monopoles defined on patches; Laestadius (arXiv:2612.22943v1, Theorem 1.1) treated two Coulomb-interacting spinless fermions with a bounded smooth scalar potential and a continuous vector potential. We found no earlier counterexample for interacting electrons with $N\ge3$ (arXiv, OpenAlex, TheoremSearch, Zenodo and GitHub, searched 21 December 2026; four of five zbMATH Open queries failed, the remaining one returned nothing). A Zenodo record by Z. He (doi:10.5281/zenodo.25032917; DataCite metadata read 21 December 2026) states, for positive Coulomb coupling, local injectivity modulo gauge transformations and constants near a fixed smooth decaying baseline with a simple gapped ground state, for perturbations of small supremum norm whose scalar part vanishes at infinity and whose divergence-free magnetic part is supported in a suitable closed ball centred at positive density, and says it does not prove global uniqueness; we did not check whether our pairs fall in its class. This is not a claim of priority.

**Method.** We follow the route of Laestadius: at zero coupling the ground state is a Slater determinant whose paramagnetic current is cancelled pointwise by the diamagnetic term; the zero-current condition is a fixed-point equation for the vector potential; Leray–Schauder degree theory gives a solution at every sufficiently small coupling. Dilation then takes each solution, at its positive coupling, to unit coupling. New here: a two-orbital reference pair (an orbital of angular momentum $-1$ concentrated in a solid torus surrounded by a high wall) whose linearized fixed-point map $D_aT_0$ satisfies a quadratic-form bound $3/16$, so $I-D_aT_0$ is invertible and the degree is $+1$ without scalar feedback; $N-2$ (for even $N\ge6$ with spin, $N/2-2$; none for $N=2$ spinless or $N=4$ with spin) thin spherical shell wells that carry the remaining electrons; a far-field analysis with an $(N-1)$-electron ion, including the spin-1/2 case; and an elliptic bootstrap giving smoothness of $\mathbf A$ with bounded derivatives (no sharp decay rate of the derivatives is established). Every step is proved in the paper; no statement of the earlier preprints is used as an input. Figure 1 shows the potential schematically; Table 1 compares known counterexamples.

**Verification.** The theorems are proved on paper. `verify/seed_bounds.py` checks the numerical inequalities used for the reference pair in exact interval arithmetic (Bessel zero brackets, a test-function boundary term, trace and Parseval margins); `verify/shell_bounds.py` checks the elementary inequalities of the shell construction in exact rational arithmetic (the shell spacing for up to 300 shells; the paper proves it for every number of shells); `verify/check.py` runs both with their mutation modes, and `verify/stress.py` recomputes the main numbers in floating point and rejects 9 altered copies. All run in seconds with Python 3.9 or later and refuse to run under `python3 -O`.

**Scope and limits.** The thresholds and final bounds (the coupling before dilation, the shell radius when shells are present, the size and support of $v$, the bounds on the derivatives of $\mathbf A$) may depend on $N$ and are not computed. Odd $N$ with spin, Zeeman coupling and compactly supported vector potentials are not covered. The scripts check finitely many numbers, not the analytic arguments. The proofs were read by AI referees, not by specialists; the paper was written with AI assistance. Nothing is formalised in a proof assistant.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [cdft-hk-coulomb-all-n.pdf](cdft-hk-coulomb-all-n.pdf) | 652,505 | `7f0b3db44f4ad4d97cb5724c491af08c` |
| [cdft-hk-coulomb-all-n.zip](cdft-hk-coulomb-all-n.zip) | 791,807 | `842338daab52162f2611ce0eac90aebc` |

## How to cite

```bibtex
@misc{pullagurla_cdft_hk_coulomb_all_n,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Coulomb-interacting counterexamples to the total-current Hohenberg–Kohn conjecture for N ≥ 2 spinless and even N ≥ 4 spin-½ electrons without Zeeman term},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.25497362},
  url          = {https://doi.org/10.5281/zenodo.25497362}
}
```
