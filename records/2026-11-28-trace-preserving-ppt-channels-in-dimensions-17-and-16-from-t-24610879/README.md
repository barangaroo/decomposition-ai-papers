# Trace-preserving PPT channels in dimensions 17 and 16 from the dimension-ten pair of OpenAI, with squares that are not entanglement breaking if OpenAI's Theorem 1.2 holds

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-11-28 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24610879.svg)](https://doi.org/10.5281/zenodo.24610879)

- **Read:** [ppt2-channel-d17-d16.pdf](ppt2-channel-d17-d16.pdf) · [web page](https://decomposition.ai/papers/ppt2-channel-d17-d16/) · [Zenodo record](https://zenodo.org/records/24610879)
- **Cite:** [doi:10.5281/zenodo.24610879](https://doi.org/10.5281/zenodo.24610879) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Quantum Information and Physics · Quantum Control & Optics
- **Keywords:** PPT-squared conjecture, PPT channels, entanglement breaking channels, positive partial transpose, realignment criterion, Choi matrix, exact certificates, computer-assisted proof, quantum information

## Abstract

A preprint of OpenAI (*Entanglement with zero distillable secret key in local dimension ten*, 27 September 2026) constructs two PPT maps on $M_{10}$ whose composition is not entanglement breaking (its Theorem 1.2), and from them a trace-preserving PPT channel on $M_{21}$ whose square is not entanglement breaking (its Theorem 1.3). The two maps factor through $M_6$. This note records what follows from completing the rectangular factors $M_{10}\to M_6\to M_{10}$ directly.

**Theorem 3.** With the same integer data there is a trace-preserving PPT channel $\Theta_{17}$ on $M_{17}$ ($17=10+6+1$) with a rational Choi matrix, and a corner of $J(\Theta_{17}\circ\Theta_{17})$ is a positive multiple of an integer matrix $\widetilde Z$ that is locally equivalent to the matrix $Z$ of the OpenAI preprint.

**Theorem 6.** After a rescaling that makes both rectangular maps trace preserving, no flag is needed: there is a trace-preserving PPT channel $\Theta_{16}$ on $M_{16}$ ($16=10+6$), with real algebraic entries.

In both cases the square is not entanglement breaking **if** $Z$ is not separable, which is Theorem 1.2 of the OpenAI preprint. That theorem was not re-proved or verified here, and the preprint has not, as far as we know, been refereed.

**Theorem 8 (unconditional).** If $F$ and $G$ are PPT maps and $\Omega=J(G\circ F)$, then $\|\Omega^{R}\|_1\le\operatorname{tr}\Omega$, where $R$ is realignment. So the realignment (CCNR) criterion does not detect entanglement of $\Omega$.

**What this paper does not show.** (1) That $Z$ is not separable: OpenAI's Theorem 1.2 was not verified and no program here checks it. (2) $\Theta_{16}$ in exact form: the programs check only that two integer matrices are positive definite; the rest is a written proof. (3) Any lower bound on the dimension. (4) Priority: the literature search was three web queries on 28 November 2026, which found no channel in dimension below $21$ and no statement of Theorem 8; no priority is claimed. (5) Independent verification: the Python verifier and the C++ verifier are a program and a port of it and are not independent checks; a third, definition-level script is a single implementation that shares only the integer input matrices. The note has not been refereed.

**What is shown.** Complete positivity, the PPT property, trace preservation and the corner identity for $\Theta_{17}$ (written proof and exact rational computation); positive definiteness of the two integer matrices used for $M_{16}$ (exact computation); Theorem 8 (written proof only).

**How to verify.** Unzip the archive and run `./verify/run_verify.sh` (needs python3 and a C++20 compiler). Expected last line: `== ALL CHECKS PASSED ==`. Measured runtime: 64 seconds on an Apple M5 Max. Suites 1–3 of the two verifiers belong to the companion record 10.5281/zenodo.24610109.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [ppt2-channel-d17-d16.pdf](ppt2-channel-d17-d16.pdf) | 127,225 | `0dce607b455568e8c4177ec8a8bd7bf7` |
| [ppt2-channel-d17-d16-v1.zip](ppt2-channel-d17-d16-v1.zip) | 304,699 | `8b0475257f565bf4263475cb57c02372` |

## How to cite

```bibtex
@misc{pullagurla_ppt2_channel_d17_d16,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Trace-preserving PPT channels in dimensions 17 and 16 from the dimension-ten pair of OpenAI, with squares that are not entanglement breaking if OpenAI's Theorem 1.2 holds},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.24610879},
  url          = {https://doi.org/10.5281/zenodo.24610879}
}
```
