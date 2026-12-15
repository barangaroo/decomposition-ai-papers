# Non-parallelepiped polytopes in ℝ³ with at most 10 vertices are illuminated by 7 directions (Lean 4 verified)

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-03 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24763732.svg)](https://doi.org/10.5281/zenodo.24763732)

- **Read:** [hadwiger-3d-few-vertices-7.pdf](hadwiger-3d-few-vertices-7.pdf) · [web page](https://decomposition.ai/papers/hadwiger-3d-few-vertices-7/) · [Zenodo record](https://zenodo.org/records/24763732)
- **Cite:** [doi:10.5281/zenodo.24763732](https://doi.org/10.5281/zenodo.24763732) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Geometry, Lattices and Coverings · Hadwiger & Illumination
- **Keywords:** Hadwiger covering problem, illumination, convex polytopes, homothetic covering, shadow boundary, Lean 4, formal verification

## Abstract

Let $K = \operatorname{conv}(V) \subset \mathbb{R}^3$ be a convex polytope with nonempty interior and $|V| \le 10$ that is not a parallelepiped. This record proves that $K$ is illuminated by $7$ directions; equivalently, $K$ is covered by $7$ smaller positive homothetic copies $rK + v_i$ with one ratio $r \in (0,1)$, so $c(K) \le 7$. Since $c(P) \le |V(P)|$ for every polytope $P$ (a folklore bound), the statement has content only for $|V| \in \{8, 9, 10\}$. By Euler's formula it covers every non-parallelepiped $3$-polytope with at most $7$ facets. A cube with one corner cut off ($10$ vertices) has $c(K) = 7$, so the bound is attained in this class; that lower bound is a short prose proof (seven cube vertices need seven directions from disjoint open orthants) and is not formalised.

**Method.** Aiger, Har-Peled and Žužić (arXiv:2611.32334) showed that, after an affine normalisation, every non-parallelepiped has a direction $w$ whose shadow boundary $\Sigma(K,w)$ has length $< 12$ in the norm of $S = \frac{1}{2}(K-K)$; arcs of $S$-length $< 2$ are lit by one direction. When the projection of $K$ along $w$ has at most $10$ vertices, a combinatorial reach argument (a monotone map $\rho$ on $\mathbb{Z}$ with $\rho(i+n) = \rho(i) + n$ has $\rho^5(i) \ge i + n$ or $\rho^6(i) \le i + n$ for some $i$ when $n \le 10$) splits $\Sigma(K,w)$ into $5$ pieces each lit by one direction; $\pm w$ light the rest. The argument fails at $n = 11$ ($\rho(i) = i+2$). A lemma, also in Lean, gives $c(K) \le 6$ when a segment-free shadow boundary lies in a plane (Levi's four planar directions plus $\pm w$).

**Formal verification.** The two forms of the main theorem and the two forms of the planar lemma are proved in Lean 4 (v4.33.1, Mathlib v4.33.1) with no `sorry`; `#print axioms` reports only `propext`, `Classical.choice`, `Quot.sound`. They are stated in a separate challenge file with Mathlib definitions only, and an included check confirms the proved theorems have the identical kernel types. Further Lean statements (a low-mean-width criterion: $c(K) \le 7$ if $B^3 \subseteq S$ and $\int_{S^2} h_S \, d\tilde\sigma < 5/4$; a three-point lemma; a rigidity lemma) are proved with the same axioms but use project definitions and were not independently audited against their prose. Python checks on examples (floating point) are computational observations, not proofs.

**Provenance.** The Lean project includes, byte-identical, the $34$-file, $13{,}725$-line formalization shipped as an arXiv ancillary file with arXiv:2611.32334 (including their $c(K) \le 8$ theorem); that is the work of Aiger, Har-Peled and Žužić. `Solution/Lassak/` comes from the author's earlier record (doi:10.5281/zenodo.24734558). `Solution/Asym7/` ($3{,}630$ lines) and the challenge/solution files were written for this record.

How to verify: `cd lean && lake exe cache get && lake build Hadwiger7Challenge Hadwiger7Solution` (about $3$ min on an Apple Silicon Mac), then `lake env lean audit/Axioms.lean` and `lake env lean audit/CompareModules.lean`. Expected output and logs are in the zip.

**Prior work and limits.** In $\mathbb{R}^3$ the general bound was $16$ (Papadoperakis, 1999), then $14$ (Prymak, arXiv:2112.10698), then $8$ (Aiger, Har-Peled, Žužić, arXiv:2611.32334, not refereed), whose concluding remarks leave open whether every body other than an affine cube has $c(K) \le 7$. This record answers that only for polytopes with at most $10$ vertices. Related: Lassak (1984) proved $c(K) \le 8$ for centrally symmetric bodies; Sun and Vritsiou (arXiv:2407.10314) treated $1$-symmetric bodies; the author's earlier record gives $c(K) \le 6$ for centrally symmetric non-parallelepipeds; Martini proved $I(P) \le 6$ for belt polytopes in $\mathbb{R}^3$ other than parallelepipeds (as reported by Bezdek and Khan, arXiv:1602.06040); Livshyts and Tikhomirov (arXiv:1710.05070) proved $c(K) \le 2^n - 1$ for non-parallelotopes close enough to the cube. We found no earlier statement of $c(K) \le 7$ for non-parallelepiped $3$-polytopes with $8$ to $10$ vertices (OpenAlex and arXiv searches and the Bezdek–Khan survey, 3 December 2026); this is not a claim of priority. The general case and polytopes with $11$ or more vertices remain open. Specialists have not reviewed the note.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [hadwiger-3d-few-vertices-7.pdf](hadwiger-3d-few-vertices-7.pdf) | 105,931 | `cc7059a8443630ab54bcce97d146a77b` |
| [hadwiger-3d-few-vertices-7.zip](hadwiger-3d-few-vertices-7.zip) | 426,546 | `fc1b357bda3841a293de423e53842d28` |

## How to cite

```bibtex
@misc{pullagurla_hadwiger_3d_few_vertices_7,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Non-parallelepiped polytopes in ℝ³ with at most 10 vertices are illuminated by 7 directions (Lean 4 verified)},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.24763732},
  url          = {https://doi.org/10.5281/zenodo.24763732}
}
```
