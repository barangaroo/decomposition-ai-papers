# Every Kochen–Specker set of rays in dimension d has at least 3d+1 rays

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-21 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25501010.svg)](https://doi.org/10.5281/zenodo.25501010)

- **Read:** [kochen-specker-ray-lower-bounds.pdf](kochen-specker-ray-lower-bounds.pdf) · [web page](https://decomposition.ai/papers/kochen-specker-ray-lower-bounds/) · [Zenodo record](https://zenodo.org/records/25501010)
- **Cite:** [doi:10.5281/zenodo.25501010](https://doi.org/10.5281/zenodo.25501010) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Quantum Information and Physics · Quantum Information
- **Keywords:** Kochen-Specker theorem, contextuality, Peres conjecture, lower bounds, orthogonality graph, GHZ proof, rays

## Abstract

A Kochen–Specker (KS) set in $\mathbb{R}^d$ or $\mathbb{C}^d$ is a finite set of rays admitting no assignment of $0$s and $1$s that gives orthogonal rays at most one $1$ and every orthonormal basis in the set exactly one $1$. We prove that every KS set of rays in $\mathbb{R}^d$ or $\mathbb{C}^d$ has at least $3d+1$ rays. In $\mathbb{C}^5$ we prove, with a computer enumeration, that every KS set whose rays each have at most seven orthogonal partners has at least $20$ rays; with a result of Bu, Wu and Xu that rests on their computer classification of ten-ray proofs, this gives $20\le m_5\le29$ for the least size $m_5$ of a KS set in $\mathbb{C}^5$. Preprint, not peer reviewed.

**Background.** Xu, Chen and Gühne (Phys. Rev. Lett. 124 (2020) 230401) state that every KS set has at least $18$ vectors and prove it for $d\ge5$ (for $d=3,4$ they cite earlier results); Bu, Wu and Xu (arXiv:2612.27917v1, December 2026, an unrefereed preprint) prove that for every $d\ge3$ a KS proof over $\mathbb{C}^d$ contains at least $18$ rays, proved $m_3\ge25$, $m_4=18$, $m_5\ge19$, $m_6=21$, and their argument gives $m_d\ge\lfloor 3d/2\rfloor+11$ for $d\ge6$, the strongest general lower bound we found. The table of rank-one KS sets of Waegell and Aravind (Phys. Rev. A 95 (2017) 050101) includes sets of $21n$ rays in dimension $6n$. Our bound $3d+1$ exceeds $\lfloor 3d/2\rfloor+11$ for every $d\ge7$; for $3\le d\le6$ the known lower bounds are larger. Bu, Wu and Xu show that a $19$-ray KS set in $\mathbb{C}^5$ would need maximum degree seven; our second theorem excludes that case. We found no earlier lower bound growing like $3d$ and no earlier proof of $m_5\ge20$ (arXiv, OpenAlex including works citing the two papers above, Zenodo, TheoremSearch, GitHub; searched 21 December 2026; 346 log entries including two author headings; zbMATH Open failed on three of four automatic queries, and OpenAlex queries fell back to Semantic Scholar or Crossref where marked). This is not a claim of priority.

**Method.** Fix an orthonormal basis $B$ in the set. For $u\in B$, weight each ray $x\ne u$ not orthogonal to $u$ by $|\langle x|u\rangle|^2$. The residual contexts (the parts on these rays of the bases avoiding $u$) have weight $1$, and no orthonormal set of these rays has more, so the residual contexts are maximum-weight cliques. A weighted form of Hajnal's inequality for maximum-weight cliques, applied to the residual contexts through a ray lying in the largest number of them, gives $w(U)+w(P)\ge2$ for the union $U$ and intersection $P$ of those residual contexts; a further residual context $D$ adds weight $w(D\setminus U)\ge w(P)$ outside $U$, and one more ray of positive weight outside both makes the total more than $2$; by Parseval's identity in $B$ the totals over $u\in B$ add up to the number of rays outside $B$, which is therefore more than $2d$. In $\mathbb{C}^5$, for a set of at most $19$ rays with degrees at most seven, we analyse how bases overlap and build a valid assignment from the possible overlap patterns, which a program enumerates. Figure 1 compares the bounds.

**Verification.** The first theorem is proved on paper; the second is proved on paper with a computer enumeration. `verify/check.py` tests the argument of the first theorem step by step, in exact arithmetic over $\mathbb{Q}$ and $\mathbb{Q}(\omega)$, on the known KS sets CEG18 in $\mathbb{R}^4$ and LBPC21 in $\mathbb{C}^6$, and checks every finite step of the second: the $5$-clique configurations, the $38$ component types (after the $7$ cycle types excluded geometrically are removed, $19$ of the remaining $31$ admit no frozen transversal and receive certificates) and the $32$ combinations. `verify/stress.py` tests the weighted Hajnal inequality on random data, recomputes the other checks partly by other routes, and rejects 9 mutations. Both run in seconds and refuse to run under `python3 -O`.

**Scope and limits.** The results concern rays (rank-one projectors), not KS sets of higher-rank projectors. The $m_5\ge20$ statement depends on the unrefereed computer classification of Bu, Wu and Xu, which we did not reproduce. The proofs were read by AI referees, not by specialists. Nothing is formalised in a proof assistant.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [kochen-specker-ray-lower-bounds.pdf](kochen-specker-ray-lower-bounds.pdf) | 154,691 | `0a72fb3e07a7ddd9e8c26be6cac55923` |
| [kochen-specker-ray-lower-bounds.zip](kochen-specker-ray-lower-bounds.zip) | 208,993 | `0d2033eecc71059f27c47a408b1a7a19` |

## How to cite

```bibtex
@misc{pullagurla_kochen_specker_ray_lower_bounds,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Every Kochen–Specker set of rays in dimension d has at least 3d+1 rays},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.25501010},
  url          = {https://doi.org/10.5281/zenodo.25501010}
}
```
