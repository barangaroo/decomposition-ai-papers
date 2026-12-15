# Local hidden-variable models for two-qubit Werner states under all nonsequential POVMs above v = 1/2, a bound K_G(3) ≤ 1.453435412225, and a strict GHZ₃–W₃ gap (computer-assisted)

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-06 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24885517.svg)](https://doi.org/10.5281/zenodo.24885517)

- **Read:** [paper.pdf](paper.pdf) · [web page](https://decomposition.ai/papers/quantum-nonlocality-werner-povm/) · [Zenodo record](https://zenodo.org/records/24885517)
- **Cite:** [doi:10.5281/zenodo.24885517](https://doi.org/10.5281/zenodo.24885517) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Quantum Information and Physics · Quantum Control & Optics
- **Keywords:** Bell nonlocality, EPR steering, Werner states, POVM, Grothendieck constant, GHZ state, W state, local hidden variable models, computer-assisted proof

## Abstract

We give explicit local hidden-variable (LHV) models, computer-assisted and not peer reviewed, certifying three bounds. (1) For the two-qubit Werner state $\rho_v^{\mathrm{Wer}} = v|\psi^-\rangle\langle\psi^-| + (1-v)I/4$, every nonsequential POVM measurement is local for $v \le 0.535729191889$, so $v_c^{\mathrm{POVM}}(\rho_v^{\mathrm{Wer}}) \ge 0.535729191889 > 1/2 = v_{\mathrm{steer}}^{\mathrm{POVM}}$: these states are EPR-steerable under POVMs yet Bell local under all nonsequential POVMs. (2) For projective measurements, $v_c^{\mathrm{PVM}}(\rho_v^{\mathrm{Wer}}) \ge 0.688025069149$, equivalently $K_G(3) \le 1.453435412225$, improving the bound $0.6875$ / $1.4546$ of Designolle et al. (2023). (3) For projective measurements on three qubits, $v_c(\mathrm{W}_3) \ge 0.496399581034 > 0.491599141896 \ge v_c(\mathrm{GHZ}_3)$, a gap of at least $0.004800439138$, restoring the strict separation after the October 2026 erratum to Designolle et al.

**Background.** Barrett (2002) gave the first POVM LHV model for Werner states; Hirsch et al. (2017) and Designolle et al. (2023) improved projective-measurement models; Zhang–Chitambar (2024) and Renner (2024) proved the exact POVM steering threshold $1/2$; Designolle–Vértesi–Pokutta (2026) give finite-order Grothendieck bounds. We searched arXiv, OpenAlex, Zenodo, APS journals and the web on 6 December 2026 and found no earlier LHV model for Werner states under all nonsequential POVMs above $v=1/2$; this is not a claim of priority.

**Method.** Frank–Wolfe-type symmetric polytope constructions (Designolle et al.) combined with the POVM-to-projective simulation of Oszmaniec et al. and D'Ariano–Lo Presti–Perinotti; a three-stage $I_h$-symmetric polytope reduction on a 92-vertex polytope with $300{,}046$ extreme points in $2{,}632$ $I_h$-orbits; orbit collapse under $I_h \times \mathbb{Z}_2^{\mathrm{swap}}$ (order 240) and $D_{20h} \times S_3$ (order 480); blended pairwise conditional gradients followed by exact linear programming.

**Verification.** From the unzipped archive run `bash verifiers/run_all_verifications.sh` (exit 0 in about 74 s on an Apple M-series laptop; log in `logs/`): Lean 4.36 kernel check of eight structural lemmas (no Mathlib, no `sorry`, axioms `propext`, `Classical.choice`, `Quot.sound`); a C99 exhaustive cover of all $2{,}632$ orbits in exact $\mathbb{Z}[\varphi]$ arithmetic; 200-bit flint.arb verifiers with bit-for-bit orbit-set equality to the C99 output; an independent 55-digit mpmath and Fraction verifier sharing no code; and 9 adversarial mutations, all rejected.

**Scope and limits.** Lower bounds on critical visibilities only; no upper bounds or exact thresholds are claimed. Witnesses contain floating-point optimizer output, certified a posteriori by the verifiers above with interval or exact arithmetic. The Lean file formalizes structural reduction lemmas, not the numerical certificates. Cited sources are listed in the paper; theorem numbers of Designolle et al. were read in arXiv:2302.04721v4. Preprint (`paper`) CC BY 4.0; code (`lean/`, `verifiers/`) MIT.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [qnl-werner-povm-certificates.zip](qnl-werner-povm-certificates.zip) | 3,018,674 | `f720108669777522d3155caffcbae16d` |
| [paper.pdf](paper.pdf) | 131,681 | `eb1ee6906596a247561033b8146efcd9` |

## How to cite

```bibtex
@misc{pullagurla_quantum_nonlocality_werner_povm,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Local hidden-variable models for two-qubit Werner states under all nonsequential POVMs above v = 1/2, a bound K_G(3) ≤ 1.453435412225, and a strict GHZ₃–W₃ gap (computer-assisted)},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.24885517},
  url          = {https://doi.org/10.5281/zenodo.24885517}
}
```
