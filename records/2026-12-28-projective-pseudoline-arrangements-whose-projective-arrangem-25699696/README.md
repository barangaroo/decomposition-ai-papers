# Projective Pseudoline Arrangements Whose Projective Arrangement Graphs Need Four Colours: Infinitely Many, and None With 7 to 11 Pseudolines

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-28 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25699696.svg)](https://doi.org/10.5281/zenodo.25699696)

- **Read:** [projective-arrangement-graphs-need-four-colours.pdf](projective-arrangement-graphs-need-four-colours.pdf) · [web page](https://decomposition.ai/papers/projective-arrangement-graphs-need-four-colours/) · [Zenodo record](https://zenodo.org/records/25699696)
- **Cite:** [doi:10.5281/zenodo.25699696](https://doi.org/10.5281/zenodo.25699696) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Combinatorics · Graphs and Networks
- **Keywords:** pseudoline arrangements, projective arrangements, great-pseudocircle arrangements, antipodal colouring, arrangement graphs, graph colouring, triangles in arrangements, discrete geometry

## Abstract

The projective arrangement graph of a simple arrangement of $n$ pseudolines has the crossings as vertices, two crossings adjacent when they are cyclically consecutive along a pseudoline; its proper 3-colourings are the antipodal 3-colourings of the corresponding great-pseudocircle arrangement. We show that for $n\equiv2 \pmod 3$ every simple projective arrangement with at least $(n(n-1)-5)/3$ triangles has a graph that needs four colours, so every triangle-maximal arrangement with $n\equiv2\pmod 6$ is a counterexample to the conjecture of Chiu, Felsner, Scheucher, Schröder, Steiner and Vogtenhuber that three colours suffice for $n\ge7$. With Blanc's existence result for such arrangements this gives counterexamples for every $n=24\cdot2^t+2$, $t\ge0$. By two independent exhaustive computations, every simple projective arrangement of 7 to 11 pseudolines is 3-colourable, so the smallest counterexample has between 12 and 26 pseudolines (Chiu et al.'s experiments behind the threshold $n\ge7$ are unpublished, and this computation probably repeats part of them). Preprint, not peer reviewed.

**Background.** Chiu et al. (arXiv:2205.08181v1, Conjecture 17(c); Conjecture 8(c) of the journal version) conjectured that every simple arrangement of $n\ge7$ great-pseudocircles has an antipodal 3-colouring; S. M. Roch restates it as Conjecture 3 of the dissertation (TU Berlin, 2026, doi:10.14279/depositonce-25298). J. W. G. Seamons (Zenodo, doi:10.5281/zenodo.22969049) refuted it with 26 great circles, by counting 215 triangles and one pentagon. The same count appears for planar graphs as Lemma 5 of Chiu et al. As far as we found (arXiv, OpenAlex including citing works, Semantic Scholar, Crossref, zbMATH Open, TheoremSearch, Zenodo, DataCite, GitHub and the web, searched 28 December 2026), the results below are not stated explicitly elsewhere. The general obstruction and the infinite family are nevertheless immediate consequences of Seamons' observation and of J. Blanc's results on triangles in pseudoline arrangements (arXiv:0801.2845v2, Lemma 3.0.8: the pentagon at equality; Corollary 5.0.13: existence for $n=24\cdot2^t+2$); no priority is claimed.

**Method.** Two triangles of the projective arrangement graph never share an edge when $n\ge5$. If the triangles number $(n(n-1)-5)/3$, the remaining five edges form a 5-cycle (for $n\equiv2\pmod 6$ this pentagon is in Blanc's Lemma 3.0.8), and a parity count of colour classes against triangles rules out three colours. Blanc's doubling lemma preserves triangle-maximality from $n$ to $2n-2$ starting at $n=26$.

**Verification.** Five standard-library Python programs run in under 60 seconds on an Apple Silicon Mac. They check Seamons' great circles in exact rational arithmetic, rebuild explicit doubled arrangements of 50, 98 and 194 pseudolines and recount them with separate code, enumerate all arrangements of up to 8 pseudolines, and catch 86 attacks (corrupted certificates, perturbed coordinates, a false variant of the counting lemma, optimised-mode runs). For 9 to 11 pseudolines, two independent exhaustive programs are included with their recorded outputs: one enumerates commutation classes of reduced words in C (4,716,589,110 words at $n=11$), the other single-element extensions in Python (462,112,413 extensions at $n=11$).

**Scope and limits.** The infinite family for $t\ge4$ rests on Blanc's Corollary 5.0.13 and doubling lemma; for $t\ge1$ the arrangements are pseudoline arrangements, and stretchability is not addressed. No counterexample with $n\not\equiv2\pmod 6$, $n\ge7$, or with $12\le n\le25$ is known. The coordinates of the 26 great circles are Seamons', rounding straight-line data of Parpalak and Utkin (arXiv:2604.22035). The proofs were checked by AI referees, not peer reviewed or formalised. Text and code were produced with substantial help from AI systems.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [projective-arrangement-graphs-need-four-colours.pdf](projective-arrangement-graphs-need-four-colours.pdf) | 114,105 | `77efde145f39d7072b0d8d758d8fc779` |
| [projective-arrangement-graphs-need-four-colours.zip](projective-arrangement-graphs-need-four-colours.zip) | 209,428 | `3492d88934cd12661dab758f6a9e2efa` |

## How to cite

```bibtex
@misc{pullagurla_projective_arrangement_graphs_need_four_colours,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Projective Pseudoline Arrangements Whose Projective Arrangement Graphs Need Four Colours: Infinitely Many, and None With 7 to 11 Pseudolines},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.25699696},
  url          = {https://doi.org/10.5281/zenodo.25699696}
}
```
