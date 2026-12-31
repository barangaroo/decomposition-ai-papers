# Infinitely many line arrangements whose arrangement graphs have odd chromatic number three

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-28 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25692736.svg)](https://doi.org/10.5281/zenodo.25692736)

- **Read:** [line-arrangements-with-odd-chromatic-number-three.pdf](line-arrangements-with-odd-chromatic-number-three.pdf) · [web page](https://decomposition.ai/papers/line-arrangements-with-odd-chromatic-number-three/) · [Zenodo record](https://zenodo.org/records/25692736)
- **Cite:** [doi:10.5281/zenodo.25692736](https://doi.org/10.5281/zenodo.25692736) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Combinatorics · Graphs and Networks
- **Keywords:** pseudoline arrangements, line arrangements, arrangement graphs, odd colouring, odd chromatic number, graph colouring, discrete geometry, combinatorics

## Abstract

For every integer $t\ge1$, replacing each side line $\langle x,e(\theta_k)\rangle=1$ of a regular $(6t+3)$-gon circumscribed about the unit circle by the two lines $\langle x,e(\theta_k)\rangle=1+\varepsilon$ and $\langle x,e(\theta_k-\delta)\rangle=1-\varepsilon$, with $0<\delta\ll\varepsilon$ small and the same turn for every side, gives a simple arrangement of $12t+6$ straight lines. Its arrangement graph (crossings as vertices, adjacent when consecutive along a line) has odd chromatic number $3$: there is a proper 3-colouring in which every vertex sees some colour an odd number of times. This answers the second part of Conjecture 4 of S. M. Roch's dissertation, which asks for an infinite family of arrangements with odd chromatic number three. Preprint, not peer reviewed.

**Background.** S. M. Roch (Arrangements: Combinatorial and Computational Problems, TU Berlin, 2026, doi:10.14279/depositonce-25298, Conjecture 4) conjectured two things. First, every simple Euclidean or projective pseudoline arrangement graph has odd chromatic number at most four. Second, some infinite family of Euclidean arrangements has odd chromatic number three. He gave one example with 8 pseudolines. We found no earlier proof of either statement (arXiv, OpenAlex including citing works, Semantic Scholar, Crossref, zbMATH Open, TheoremSearch, Zenodo, DataCite, Hexagon, GitHub and the web, searched 27 December 2026; citing works and later papers rechecked 28 December 2026). This is not a claim of priority.

**Method.** A perturbation argument gives the order of the crossings along every line. A closed colour formula depends only on the bundle index modulo 3, on which of the two lines of each bundle meet at a crossing, and on whether the crossing is in the first, the last or an intermediate layer. Rotating the polygon counter-clockwise by one step subtracts one from every colour modulo 3, and a band argument reduces the check to at most 21 local classes, the same for every $t\ge2$ (17 of them occur for $t=1$); these are listed in a table.

**Further results.** Simple projective arrangements of four or five pseudolines need five colours, so the first statement of the conjecture, read literally, fails for them. A finite simple 4-regular graph with an odd 3-colouring has colour classes of even size; hence the projective arrangement graph of a simple arrangement of $n\ge4$ pseudolines with $n\equiv2,3 \pmod 4$ never has odd chromatic number three.

**Verification.** Four standard-library Python programs, sharing one module, run in under 30 seconds on an Apple Silicon Mac. They check the colouring on every member with $t\le30$ and the class table. They confirm the crossing order for straight lines with $m=3,9,15,21,27,33$ in 90-digit decimal arithmetic (numerical, not certified), check the small projective cases over all wiring diagrams, and reject 171 mutated inputs (altered colourings, words, tables and table layouts).

**Scope and limits.** The family covers $n\equiv6 \pmod{12}$, $n\ge18$. The bound of four colours for larger arrangements is not addressed. The proofs were checked by AI referees, not peer reviewed or formalised. The construction and colour rule were found by Google Antigravity during a search directed by the author.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [line-arrangements-with-odd-chromatic-number-three.zip](line-arrangements-with-odd-chromatic-number-three.zip) | 204,564 | `b0c787478f06cabac88c247fe582d081` |
| [line-arrangements-with-odd-chromatic-number-three.pdf](line-arrangements-with-odd-chromatic-number-three.pdf) | 119,484 | `560732604894056c5c793c2a57b9ced8` |

## How to cite

```bibtex
@misc{pullagurla_line_arrangements_with_odd_chromatic_number_three,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Infinitely many line arrangements whose arrangement graphs have odd chromatic number three},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.25692736},
  url          = {https://doi.org/10.5281/zenodo.25692736}
}
```
