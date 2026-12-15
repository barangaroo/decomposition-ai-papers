# A partial independent replay of the finite computations in "Real equiangular lines in dimensions 18–20 and sharp fixed-angle bounds" (arXiv:2611.34855v1)

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-06 · version v2 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24877836.svg)](https://doi.org/10.5281/zenodo.24877836)

- **Read:** [x30-equiangular-replay.pdf](x30-equiangular-replay.pdf) · [web page](https://decomposition.ai/papers/x30-equiangular-replay/) · [Zenodo record](https://zenodo.org/records/24877836)
- **Cite:** [doi:10.5281/zenodo.24877836](https://doi.org/10.5281/zenodo.24877836) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Formal Verification · Formal Audits & Bridges
- **Keywords:** equiangular lines, Niemeier lattices, Leech lattice, Golay code, Farkas certificates, computer-assisted proof, independent verification, Type II codes

## Abstract

V. Djaljapayan, Z.-Q. Liao and W.-H. Yu (arXiv:2611.34855v1, 25 Nov 2026, in collaboration with OpenAI's GPT-6) prove $N(18)=57$, $N(19)=72$ and $N(20)=90$ for real equiangular lines. The theorems and proofs are theirs. This record adds no bound: it is a replay, by a party other than the authors, of part of the paper's finite computations, written from the manuscript text in exact arithmetic.

**Added in version 2.**

- **Dimension 19, Sections 3.6.2–3.6.3** (marked sections of Niemeier lattices). For $A_3^8$: $13192$ marking records in $29$ classes, all bounded by at most $72$ axes. For $A_2^{12}$: $43980$ marking records, of which $42396$ are bounded by at most $72$ axes by computation and $1584$ have the shape that the paper excludes by a written argument. For the twenty other rooted types: every marking bounded by $144$ points, with $542$ second-pass sections. Two second implementations confirm the numbers ($39$ class representatives; $5739$ first-pass rows and $542$ sections).
- **Dimension 18, part of Theorem 2.4.** Of the $5366$ root types that the theorem excludes, $2735$ are excluded by our recomputation ($19$ of rank at most $5$; $1131$ of rank $17$ and $1585$ of rank $18$, by $35308$ stored exact cuts that a standard-library verifier re-checks and one inequality for types with an $E_8$ factor), and $11$ more by a scan of all $2691920$ placements in each of the nine Type II codes of length $24$, given the paper's reduction of those types to codes. The table of Section 2.4.5 ($562$ representatives) is reproduced.

**Unchanged from version 1.** The authors' replay at commit `9277bb1` exits 0. Dimension 20: every finite computation of Section 4. Dimension 19: the 72-line witness, the root-type coverage, $6705$ root types excluded by $20561$ stored Farkas certificates, the $A_1^{11}$ enumeration. Dimension 18: the 57-line witness and the lattice stage ($22$ Niemeier models, $15$ terminal records, $472704$ plane tests, none passing).

We found no mathematical error. Observations for the authors, none of them an error in a theorem: (1)–(3) as in version 1 (the grouped one-label row after Lemma 3.7; two cells of Table 13; one order-dependent entry of Table 12); (4) for root ranks 6–16 of Theorem 2.4 the text names its tests without defining them, so they cannot be re-implemented from the text, and at rank 17 our reading of the stated tests leaves four root types more than the paper's two; (5) five bounds of Table 10 are not reproduced; the cause is unknown (for two of them a different colouring order gives the paper's value, for three no order tried does); the orbit counts of Table 9 for $A_2^{12}$ are reproduced only under a group of order $1320$ that the text does not name and that was found by trying subgroups.

How to verify: unzip and run `python3 independent/d20/run_all.py`, `python3 independent/d19/run_all.py`, `python3 independent/d18/run_all.py` (Python 3.12 with numpy, networkx, sympy; our run logs with runtimes are in `logs/`). The dimension-19 runner reads one file from a checkout of the authors' repository, which has no open licence and is not included.

What this does not show: it is not an independent proof of $N(18) \le 57$. Of the $5366$ root types of Theorem 2.4, $7$ terminal types rest on the paper's prose bounds, $4$ types of rank $17$ are not excluded by our tests, and the $2609$ types of ranks 6–16 were checked only by rerunning the authors' own code. It is not a formal proof of $N(19) \le 72$ or $N(20) \le 90$ either: prose arguments were read by AI agents and are not machine-checked. Our scripts follow the paper's algorithms, so an error shared with the paper would not be detected. Section 5 of the paper was not examined. All work was done by AI agents of one lab; no human specialist has read it, and it has not been shown to the authors.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [x30-equiangular-replay-v2.zip](x30-equiangular-replay-v2.zip) | 1,271,187 | `a44a06ed76b12e54170e957c1fc089ce` |
| [x30-equiangular-replay.pdf](x30-equiangular-replay.pdf) | 94,416 | `dcd4d28f9d4d09f837b4de0b0426fa86` |

## How to cite

```bibtex
@misc{pullagurla_x30_equiangular_replay,
  author       = {Pullagurla, Aditya Reddy},
  title        = {A partial independent replay of the finite computations in "Real equiangular lines in dimensions 18–20 and sharp fixed-angle bounds" (arXiv:2611.34855v1)},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v2},
  doi          = {10.5281/zenodo.24877836},
  url          = {https://doi.org/10.5281/zenodo.24877836}
}
```
