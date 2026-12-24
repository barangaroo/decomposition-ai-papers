# Sharp disk thresholds for unbounded four-wave resonance closure in a square periodic tank, with conditional finite-depth and mixed-dispersion results

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-23 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25570138.svg)](https://doi.org/10.5281/zenodo.25570138)

- **Read:** [four-wave-resonance-disk-thresholds.pdf](four-wave-resonance-disk-thresholds.pdf) · [web page](https://decomposition.ai/papers/four-wave-resonance-disk-thresholds/) · [Zenodo record](https://zenodo.org/records/25570138)
- **Cite:** [doi:10.5281/zenodo.25570138](https://doi.org/10.5281/zenodo.25570138) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Quantum Information and Physics · Mathematical Physics
- **Keywords:** water waves, four-wave resonance, discrete wave turbulence, resonance clusters, integer lattice, energy cascade, Schanuel's conjecture, computer-assisted proof

## Abstract

A periodic square tank carries waves whose wavevectors form the lattice $\mathbb Z^2$. Start with every mode in the disk $0<|k|\le s$ and repeatedly add the fourth mode of any exactly resonant four-wave interaction of deep-water gravity waves whose other three modes are present. We prove that this closure is finite for $s<64\sqrt2$ and unbounded for $s\ge64\sqrt2$, and that the sharp threshold is $400\sqrt5$ if the resonant quartic coefficient of the water-wave Hamiltonian must also be nonzero. Just below the two thresholds the closures contain exactly 27,288 and 2,519,652 modes. Related unconditional results: from thin annuli far from the origin the least reached radius is $1$, or $36$ with nonzero coupling; the reachable coordinate space of the forced exact quartic resonant system is the closure, and under Brownian forcing of a disk the support of the solution is the closure at almost every time, with a positive lower limit of time-averaged energy above any fixed radius that is uniform in the cutoff; at finite depth $h$ the frequency tolerance needed for unbounded closure from a disk of radius $R$ decays exponentially in $R$ with exact rate $2h$; mixed gravity–capillary waves in deep water have finite resonance classes; and there is a quartet whose resonant depth is unique, with nonzero coupling. Preprint, not peer reviewed.

**Conditional results.** Statements about all frequency relations at every positive finite depth (one finite exceptional set of radii), uniform class bounds for mixed gravity–capillary waves (Theorem U and the algebraic irrational case of Theorem R) and statements about constant-vorticity currents assume three unrefereed OpenAI preprints (dated 9 and 11 December 2026, added to github.com/openai/math on 12 December 2026): Schanuel's conjecture (Theorem 1.1), The abc conjecture (Theorem B, used over a fixed number field) and Vojta's conjecture and strong Bombieri–Lang (Theorem A, used for products of marked lines). The paper states each input exactly and labels every statement that uses one.

**Background.** Zhang and Pan (Phys. Rev. E 106, 044213, 2022) applied this kinematic method, used earlier for gravity waves by Lvov, Nazarenko and Pokorni (Physica D 218, 24, 2006), to surface gravity waves; in their preprint arXiv:2205.15459 (Figure 2) they use a finite domain of radius 2500 with lower and upper approximations for angle transfer and observe a transition for initial radii between 60 and 110. The value $64\sqrt2\approx90.5$ is consistent with that interval, which measures a different, finite-box quantity. Kartashova, Nazarenko and Rudenko (Phys. Rev. E 78, 016304, 2008) described classes, angle and scale resonances and tridents in a finite basin. We found no earlier determination of the thresholds (arXiv, OpenAlex, Semantic Scholar including works citing these papers, zbMATH Open, a theorem-statement index, Zenodo, GitHub and the web; searched 23 December 2026; several arXiv queries were rate limited and were covered through the other indexes). This is not a claim of priority.

**Method.** Fourth roots of distinct fourth-power-free integers are linearly independent, so every exact quartet either preserves lengths or lies in one class with weights satisfying $n_a+n_b=n_c+n_d$. Below the thresholds an explicit closed superset is checked by two independent programs; at the thresholds finite derivations reach two dilations of a seed set with multiplicatively independent factors, and a replication argument gives unbounded growth. The nonzero coefficient is certified by interval arithmetic and independently by a finite-field projection.

**Verification.** `verify/check.py`, `verify/verify-width.py` and `verify/stress.py` replay all finite certificates in exact arithmetic from a fresh unzip in about 20 seconds; the stress suite rejects sixteen damaged witnesses and three mutated controls and the verifiers refuse `python -O`. The reductions, limit arguments, probability statements and conditional deductions are written proofs.

**Scope and limits.** The results concern exact resonant reductions and specified forced polynomial systems, not unbounded cascades in one solution of the free-surface Euler equations. The time averages are lower limits; no bound uniform in the observed radius is given. An earlier version was read by an AI-based reviewer; there has been no human peer review. Nothing is formalized in a proof assistant.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [four-wave-resonance-disk-thresholds.pdf](four-wave-resonance-disk-thresholds.pdf) | 358,336 | `93dd8e677132cf7ed48eaec9c9cc43a5` |
| [four-wave-resonance-disk-thresholds.zip](four-wave-resonance-disk-thresholds.zip) | 539,724 | `98accf71c9ec791c7cdcb8a2ee8cca03` |

## How to cite

```bibtex
@misc{pullagurla_four_wave_resonance_disk_thresholds,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Sharp disk thresholds for unbounded four-wave resonance closure in a square periodic tank, with conditional finite-depth and mixed-dispersion results},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.25570138},
  url          = {https://doi.org/10.5281/zenodo.25570138}
}
```
