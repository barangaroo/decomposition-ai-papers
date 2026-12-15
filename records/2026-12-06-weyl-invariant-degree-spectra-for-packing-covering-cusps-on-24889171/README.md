# Weyl-invariant degree spectra for packing–covering cusps on the BCC lattice, E₈ and the Leech lattice Λ₂₄, with smooth polynomial convex bodies (computer-assisted)

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-06 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24889171.svg)](https://doi.org/10.5281/zenodo.24889171)

- **Read:** [weyl-cusps-bcc-e8-leech.pdf](weyl-cusps-bcc-e8-leech.pdf) · [web page](https://decomposition.ai/papers/weyl-cusps-bcc-e8-leech/) · [Zenodo record](https://zenodo.org/records/24889171)
- **Cite:** [doi:10.5281/zenodo.24889171](https://doi.org/10.5281/zenodo.24889171) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Geometry, Lattices and Coverings · Lattice Coverings
- **Keywords:** lattice packing-covering constant, body-centred cubic lattice, E8 lattice, Leech lattice, spherical harmonics, Weyl group invariants, computer-assisted verification

## Abstract

For a centrally symmetric convex body $K$ let $\gamma^*(K)=\inf_\Lambda R(K,\Lambda)/r(K,\Lambda)$ be the lattice packing–covering constant. Böröczky (1986) showed $\gamma^*(B_2^3)=\sqrt{5/3}$, attained by the body-centred cubic lattice $A_3^*$; Kallus (arXiv:1212.2551v3, arXiv:1301.5895v3) treated the 3-ball as a local pessimum for packing and for covering separately. For the Euclidean 8-ball the best upper bounds we know are $1.41413038$ (Li–Zong, arXiv:2609.22887v1) and $1.41409673198\ldots$ (doi:10.5281/zenodo.24527166). This preprint computes first-order and exact quantities for perturbations of balls and for smooth Weyl-invariant polynomial norms on $A_3^*$, $E_8$ and the Leech lattice $\Lambda_{24}$.

- **Theorem 1 ($A_3^*$, $B_2^3$).** A first-order upper bound on $\gamma^*(K_\varepsilon)-\sqrt{5/3}$ with full $\mathrm{SL}_3(\mathbb{R})$ lattice relaxation; the normalised kernel norm $\mathcal{N}_{\mathrm{BCC}}(2\ell)$ is positive for every even $2\ell\ge 4$ (minimum $188847548819188959079/8609344200000000000000\approx 0.0219351840$ at $2\ell=18$). Hence the first-order derivative is strictly negative for every nonzero $\psi\in\mathcal{H}_{2\ell}(S^2)$, $2\ell\ge4$.
- **Theorem 2 ($E_8$).** $\mathcal{N}_{E_8}(2\ell)=0$ exactly for $2\ell\in\{2,4,6,10\}$. At fixed $E_8$ the 135 cross-polytope frames give an orthogonal splitting $\mathcal{H}_4(S^7)=V_{84}\oplus K_{210}$, with derivative $+\tfrac78\sqrt2$ for the standard quartic and $-\tfrac{\sqrt2}{8}$ for an explicit integer harmonic $\psi_4^*\in K_{210}$.
- **Theorem 3 ($E_8$, smooth $L_8$ body).** $\gamma(K_c^{(8)},E_8)=\sqrt2\,((160+19c)/(160+26c))^{1/8}$, decreasing in $c$, with limit $(152/13)^{1/8}\approx1.3598391156$.
- **Theorem 4 ($\Lambda_{24}$, smooth $L_{12}$ body).** $(6968/129)^{1/12}\le\gamma(K_\infty^{(24)},\Lambda_{24})\le(506/9)^{1/12}\approx1.3990256187<\sqrt2$, from one degree-10 sum-of-squares identity and a Bernstein certificate.

**Checks.** Two separately written exact verifiers (Python standard library; C++17) recompute every finite identity, rank, enumeration and polynomial identity in exact arithmetic and compare against a certificate file; 14 corrupted certificates are rejected by both. A core Lean 4 file (no Mathlib) proves the finite integer identities and two universal integer polynomial inequalities. To run: unzip, then `bash verify/run_all.sh` (about 5 minutes on an Apple M5 Max).

**What this does not show.** Theorem 1 is a first-order statement for single-degree harmonic perturbations; it does not prove full local or global maximality of $\gamma^*(B_2^3)$ over multi-degree or non-smooth perturbations. Theorem 2 is at undeformed $E_8$ and does not decide the effect of full $\mathrm{SL}_8(\mathbb{R})$ lattice relaxation. Theorems 3 and 4 concern non-spherical bodies and do not improve $\gamma^*(B_2^8)$ or $\gamma^*(B_2^{24})$. The analytic steps (implicit function theorem, decay bounds, convexity) are proved on paper only. The Venkov (1984) design property of $E_8$ and $\Lambda_{24}$ shells and the Conway–Parker–Sloane (1982) covering radius of $\Lambda_{24}$ are recalled, not re-proved; Venkov's paper was not read. The arXiv prior-work search was run on 2026-12-06; the OpenAlex and Zenodo searches failed that day, so they were not searched. The proofs were written with substantial help from AI systems and reviewed by AI referees; no human specialist has read them.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [weyl-cusps-bcc-e8-leech.pdf](weyl-cusps-bcc-e8-leech.pdf) | 165,770 | `06f1c12c14adbd398b365a26e2c1dcec` |
| [weyl-cusps-bcc-e8-leech-v1.zip](weyl-cusps-bcc-e8-leech-v1.zip) | 227,096 | `fece9cfef46b43588308929d7ec21f09` |

## How to cite

```bibtex
@misc{pullagurla_weyl_cusps_bcc_e8_leech,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Weyl-invariant degree spectra for packing–covering cusps on the BCC lattice, E₈ and the Leech lattice Λ₂₄, with smooth polynomial convex bodies (computer-assisted)},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.24889171},
  url          = {https://doi.org/10.5281/zenodo.24889171}
}
```
