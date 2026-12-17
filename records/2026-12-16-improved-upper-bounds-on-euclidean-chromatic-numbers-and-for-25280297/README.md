# Improved upper bounds on Euclidean chromatic numbers and forbidden-interval colorings in dimensions 9, 10 and 12 (computer-assisted)

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-16 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25280297.svg)](https://doi.org/10.5281/zenodo.25280297)

- **Read:** [chi-rn-updates-2026-12.pdf](chi-rn-updates-2026-12.pdf) · [web page](https://decomposition.ai/papers/chi-rn-updates-2026-12/) · [Zenodo record](https://zenodo.org/records/25280297)
- **Cite:** [doi:10.5281/zenodo.25280297](https://doi.org/10.5281/zenodo.25280297) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Geometry, Lattices and Coverings · Chromatic Number
- **Keywords:** chromatic number of Euclidean space, Hadwiger-Nelson problem, forbidden distance interval, lattice coloring, Delaunay tiling, computer-assisted proof

## Abstract

We prove four improved upper bounds on the chromatic numbers of Euclidean spaces with a forbidden distance or forbidden distance interval: $\chi(\mathbb{R}^{12}) \le 367,416$ (improving on $400,221$), $\chi(\mathbb{R}^9, [1, 2]) \le 327,680$ (improving on $393,216$), $\chi(\mathbb{R}^{10}, [1, 3/2]) \le 331,776$ (improving on $371,293$), and $\chi(\mathbb{R}^{10}, [1, 2]) \le 1,638,400$ (improving on $2,818,048$). All four bounds are computer-assisted proofs verified in exact integer and rational arithmetic. Preprint, not peer reviewed.

**Background.** The previous explicit bounds in these four entries were proved by Pullagurla (Zenodo 10.5281/zenodo.24533701, November 2026), improving on $3^{12} = 531{,}441$ for $\chi(\mathbb{R}^{12})$ (Arman, Bondarenko, Prymak and Radchenko 2024, DOI 10.37236/11794; Ivanov and Glushkova, arXiv:2609.20436). In December 2026, Ryan Ding (Zenodo 10.5281/zenodo.25033718, releases v1.2.0 and v1.3.0, the latter archived as 10.5281/zenodo.25269246, unrefereed) superseded Pullagurla's earlier bounds in dimensions $10$, $11$, and $14$ ($\chi(\mathbb{R}^{10}) \le 21{,}609$, $\chi(\mathbb{R}^{11}) \le 115{,}248$, and $\chi(\mathbb{R}^{14}) \le 3{,}720{,}087$ as reported in Ding's repository; not re-verified inside this archive). We searched arXiv, Zenodo, GitHub, Ding's v1.3.0 repository, and the web on 2026-12-16 and found no earlier proof improving the four bounds proved here; this is not a claim of priority.

**Method.** Our covering-radius bounds apply and extend methods introduced by Ryan Ding (Zenodo 10.5281/zenodo.25033718). For $\chi(\mathbb{R}^9, [1, 2]) \le 327,680$, we apply Ding's two-layer deep-hole displacement lemma (Lemma C in chromatic/chi14/SPEC14.md) directly to a sheared $E_8 + \mathbb{Z}$ lattice with a closed-form exact evaluation (Figure 1a). For $\chi(\mathbb{R}^{12}) \le 367,416$, we generalize Ding's deep-hole displacement argument to an $m$-vertex Delaunay simplex and apply it to the five-vertex simplices ($m = 5$) of the $24$-simplex Kuhn triangulation of $A_4^*$ in a sheared $E_8 + A_4^*$ lattice (Figure 1b). For $\chi(\mathbb{R}^{10}, [1, 3/2]) \le 331,776$ and $\chi(\mathbb{R}^{10}, [1, 2]) \le 1,638,400$, we combine the exact Delaunay-cell volume-identity workflow (used in Pullagurla's $A_{11}^4$ certificate and Ding's $\chi(\mathbb{R}^{10}) \le 21{,}609$ proof) with $E_6$-symmetric ($43$ orbits, $112,746$ classes) and $(D_4 \oplus A_2)$-symmetric ($261$ orbits, $233,652$ classes) sheared $E_8 + A_2$ lattices.

**Verification.** Every certificate is verified in exact rational arithmetic (zero floating point) by two independently written programs: `verify/check.py` (Python 3 standard library only, refuses `python3 -O`, runtime approx. 30 s on Apple Silicon (arm64), single thread) and `verify/verify_indep.c` (C99 with `__int128` overflow checks, ignores stored triangulations and independently recomputes forward and reverse placing triangulations, runtime approx. 2 s on Apple Silicon (arm64), single thread). Both bind each theorem's dimension, color count, forbidden interval $\ell$, and $L_w$ by explicit assertions, verify the $2$-orbit Delaunay tiling of $E_8$ (volume sum $8!$), exact covering-radius bounds, exact Fincke–Pohst enumeration of all window vectors ($129$, $381$, $159$, and $180$ pairs), and exact dual separation certificates. A stress script (`verify/stress.py`, runtime approx. 55 s) checks independent recomputation, spectral and parameter boundary cases, `-O` refusal, and rejects 26 deliberate certificate mutations across both verifiers. The verifiers check all finite rational computations; the paper proofs of Lemmas 1–5 are checked on paper and not formalized in a proof assistant.

**Scope and limits.** Preprint, not peer reviewed. No proof assistant (such as Lean 4) is used here; Lemmas 1–5 rest on paper proofs. The bounds $\chi(\mathbb{R}^{10}) \le 21{,}609$, $\chi(\mathbb{R}^{11}) \le 115{,}248$, and $\chi(\mathbb{R}^{14}) \le 3{,}720{,}087$ cited from Ding (10.5281/zenodo.25033718) are not re-verified inside this archive. Our earlier bounds $\chi(\mathbb{R}^9, [1, 3/2]) \le 82{,}944$ and $\chi(\mathbb{R}^{13}) \le 1{,}240{,}029$ were not improved here. All code and certificates in this archive are original to this work and carry CC-BY-4.0 / MIT licensing.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [chi-rn-updates-2026-12.pdf](chi-rn-updates-2026-12.pdf) | 174,188 | `ade6fcf00b1565cd49e75d150466fb76` |
| [chi-rn-updates-2026-12.zip](chi-rn-updates-2026-12.zip) | 294,957 | `157a7c00e0bfab83b19a9be5848407fe` |

## How to cite

```bibtex
@misc{pullagurla_chi_rn_updates_2026_12,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Improved upper bounds on Euclidean chromatic numbers and forbidden-interval colorings in dimensions 9, 10 and 12 (computer-assisted)},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.25280297},
  url          = {https://doi.org/10.5281/zenodo.25280297}
}
```
