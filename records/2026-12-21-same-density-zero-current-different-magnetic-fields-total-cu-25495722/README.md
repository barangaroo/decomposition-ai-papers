# Same density, zero current, different magnetic fields: total-current Hohenberg–Kohn counterexamples for noninteracting spinless fermions, N divisible by 2, 3, 5 or 7

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-21 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25495722.svg)](https://doi.org/10.5281/zenodo.25495722)

- **Read:** [cdft-hohenberg-kohn-counterexamples.pdf](cdft-hohenberg-kohn-counterexamples.pdf) · [web page](https://decomposition.ai/papers/cdft-hohenberg-kohn-counterexamples/) · [Zenodo record](https://zenodo.org/records/25495722)
- **Cite:** [doi:10.5281/zenodo.25495722](https://doi.org/10.5281/zenodo.25495722) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Quantum Information and Physics · Mathematical Physics
- **Keywords:** current-density functional theory, Hohenberg-Kohn theorem, total current, magnetic Schrödinger operator, counterexample, noninteracting fermions, computer-assisted proof

## Abstract

For $N$ spinless fermions in $\mathbb{R}^3$ with one-particle Hamiltonian $(-i\nabla+\mathbf{A})^2+v$, the total-current Hohenberg–Kohn conjecture, as formulated by Laestadius and Csirik (arXiv:2610.27294v1, an unrefereed preprint), asserts that the density $\rho$ and total current $\mathbf{j}=\mathbf{j}^{\mathrm p}+\rho\mathbf{A}$ of a nondegenerate ground state determine $v$ up to a constant and $\mathbf{A}$ up to a gauge. We show that for noninteracting spinless fermions it fails for every $N\ge2$ divisible by $2$, $3$, $5$ or $7$: there are real $v$, $\mathbf{A}$ with $\nabla\times\mathbf{A}\ne0$ such that $H(v,\mathbf{A})$ and $H(v,-\mathbf{A})$ have simple, isolated $N$-particle ground states with the same density $\rho>0$ and identically zero total current. For even $N$ the potentials are smooth and bounded. For $N$ divisible by $3$, $5$ or $7$ (even such $N$ are also covered by the bounded construction) a second construction gives smooth bounded $\mathbf{A}$ and smooth $v$ with $v-(x^2+y^2)$ bounded on each slab $|z|\le Z$; for $N\in\{3,5,7\}$ (with any $c>N-1$), $v=v_\perp(x,y)+c^2z^2-c$ and the density is the Gaussian $\frac N\pi\sqrt{c/\pi}\,e^{-x^2-y^2-cz^2}$; for multiples $N=N_0M$ with $N_0\in\{3,5,7\}$ and $M\ge2$ the axial potential is a bounded chain of $M$ widely separated wells whose $M$ lowest states are occupied, and the density is Gaussian in $x,y$ only. Without Zeeman coupling the same holds for $N=2N_{\mathrm{orb}}$ spin-$\tfrac12$ fermions with $N_{\mathrm{orb}}\ge2$ divisible by $2$, $3$, $5$ or $7$ (bounded potentials when $4\mid N$). Odd $N$ not divisible by $3$, $5$ or $7$ (from $N=11$ on) are not covered. Preprint, not peer reviewed.

**Background.** Laestadius and Csirik disproved the conjecture for $N=2$ noninteracting fermions (Theorem 3.1 of arXiv:2610.27294v1), for $N=2$ with Coulomb repulsion and monopole fields (Theorem 4.1), and for four spin-$\tfrac12$ particles (Remark 3.3); Laestadius (arXiv:2612.22943v1, Theorem 1.1) did so for $N=2$ with Coulomb repulsion and bounded $v$. For $N=1$ the statement holds under regularity assumptions; for $N\ge2$ it had been recorded as open (Laestadius–Benedicks 2015, Garrigue 2020, Penz et al. 2023). Counterexamples for the paramagnetic current (Capelle–Vignale 2002) do not carry over to the total current: by $\mathbf{j}=\mathbf{j}^{\mathrm p}+\rho\mathbf{A}$, two potentials with the same ground state have total currents differing by $\rho(\mathbf{A}_1-\mathbf{A}_2)$, which is nonzero where $\rho>0$ and $\mathbf{A}_1\ne\mathbf{A}_2$. We found no counterexample with everywhere positive density for $N\ge3$ spinless fermions (Penz et al. discuss idealized examples with density vanishing on a tube) (arXiv, OpenAlex with Semantic Scholar and Crossref fallbacks including citation queries, TheoremSearch, Zenodo, GitHub; searched 21 December 2026; zbMATH Open failed for 3 of five queries). A Zenodo record by Zixuan He (doi:10.5281/zenodo.25032917) cites Laestadius and Csirik; according to its DataCite metadata (read on 21 December 2026), it treats the interacting Hamiltonian with Coulomb coupling $\kappa>0$ and gives local injectivity for magnetic variations supported in a ball, so it does not concern the noninteracting systems treated here. The SSRN preprint doi:10.2139/ssrn.4813317 could not be read. This is not a claim of priority.

**Method.** All constructions use the time-reversal mechanism of Laestadius and Csirik: a nondegenerate ground state with zero total current and $\nabla\times\mathbf{A}\ne0$ gives, by complex conjugation, a second Hamiltonian with $-\mathbf{A}$ and the same density and current. For even $N$ we multiply their planar construction by the $N/2$ lowest eigenstates of a chain of $N/2$ widely separated Pöschl–Teller wells. For $N_0\in\{3,5,7\}$ and multiples $N=N_0M$ ($M\ge1$) we build an explicit family (with $N_0=2$, the Gaussian example of Laestadius and Csirik, as a calibration of the verifier) in which planar orbitals of angular momenta $0,-1,\dots,-(N_0-1)$ have equal norms (a strictly convex minimisation) and Gaussian total density; a factorisation reduces the spectral ordering to two scalar inequalities, checked by exact interval arithmetic and Sturm sequences. Multiples of $N_0$ follow from the chain of wells. Figure 1 shows the occupied levels.

**Verification.** `verify/gaussian_family.py` checks the finite inequalities in the proof for $N_0\in\{3,5,7\}$ (and the calibration $N_0=2$) in exact integer interval arithmetic and exact rational arithmetic; `verify/check.py` runs it. `verify/stress.py` recomputes key quantities by independent floating-point routes, checks identities exactly at random rational points, refutes four known-false control statements and rejects 3 altered copies of the verifier, each by the expected assertion. All need Python 3.9 or later, refuse to run under `python3 -O` and finish in under a minute.

**Scope and limits.** Noninteracting only; interacting $N\ge3$ is not addressed. For odd $N$ the scalar potential is unbounded, and odd $N$ not divisible by $3$, $5$ or $7$ are not covered. The even case uses the planar construction of arXiv:2610.27294v1 as stated there. The proofs were read by AI referees, not by specialists; nothing is formalised in a proof assistant.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [cdft-hohenberg-kohn-counterexamples.pdf](cdft-hohenberg-kohn-counterexamples.pdf) | 189,092 | `b83248109c35dff65a80baaac6e1d0b0` |
| [cdft-hohenberg-kohn-counterexamples.zip](cdft-hohenberg-kohn-counterexamples.zip) | 271,631 | `33b6ce0011b6e100b0aa3617093f3a06` |

## How to cite

```bibtex
@misc{pullagurla_cdft_hohenberg_kohn_counterexamples,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Same density, zero current, different magnetic fields: total-current Hohenberg–Kohn counterexamples for noninteracting spinless fermions, N divisible by 2, 3, 5 or 7},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.25495722},
  url          = {https://doi.org/10.5281/zenodo.25495722}
}
```
