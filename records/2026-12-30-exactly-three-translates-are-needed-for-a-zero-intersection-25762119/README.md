# Exactly three translates are needed for a zero intersection: two infinite families of subspaces in irreducible representations of Sp₄(ℂ)

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-30 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25762119.svg)](https://doi.org/10.5281/zenodo.25762119)

- **Read:** [sp4-three-translates.pdf](sp4-three-translates.pdf) · [web page](https://decomposition.ai/papers/sp4-three-translates/) · [Zenodo record](https://zenodo.org/records/25762119)
- **Cite:** [doi:10.5281/zenodo.25762119](https://doi.org/10.5281/zenodo.25762119) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Algebra and Representation Theory · Representation Theory
- **Keywords:** symplectic group, Sp4, representation theory, group-additive diameter, covering complexity, translates of subspaces, intersections of subspaces, isotropic flags, polar derivatives

## Abstract

Let $V$ be an irreducible representation of $\mathrm{Sp}_4(\mathbb{C})$ of highest weight $M\omega_1+B\omega_2$ or $B\omega_1+M\omega_2$, with integers $M\ge B\ge1$ and $B$ even in the second case, and let $S\le V$ be generated, under the opposite unipotent radical of a maximal parabolic, by the explicit vector $v_F$ of Section 2.1 of the paper, which is fixed by its derived Levi subgroup. **Theorem 2:** translates $h_1S,\dots,h_kS$ have zero intersection if and only if the vectors $h_1a,\dots,h_ka$ span at least three dimensions, where $a=f_1$ in the standard representation or $a=f_1\wedge f_2$ in the five-dimensional representation. Every two translates share at least $M+1$ dimensions, and the map $g:e_1\mapsto e_2\mapsto f_1\mapsto f_2\mapsto-e_1$ gives $S\cap gS\cap g^2S=0$. So exactly three translates are needed, and exactly three translates of the annihilator $S^\circ$ span $V^*$. A repeated step succeeds at the third copy or never. Preprint, not peer reviewed.

**Further results.** Theorem 1 is, for fixed integers $m,d\ge1$ ($d$ is the order of the polar derivative), a dimension formula for the intersection of the polar-derivative spaces of every nonempty finite list of admissible labels along isotropic flags, in symplectic spaces of even dimension at least four and orthogonal spaces of dimension at least five. Theorem 3: four fixed elements of $\mathrm{Sp}_4(\mathbb{C})$ work for every starting translate at once, and four is the least number. Theorem 4: every nonzero subspace of codimension $r$ in $S$ with $2r<M+1$ still needs three translates, and the covering ratio of $S^\circ$ is $3/2$ for $B\ge2$ and $1$ for $B=1$.

**Background.** Jezernik and Špenko (arXiv:2609.03882v1) define the group-additive diameter of a subspace and, for irreducible actions, the covering ratio and the covering complexity $C(V)$, the maximum of the covering ratio over nonzero subspaces (Definition 3.6), prove $\liminf_k C(V(k\lambda))\ge\dim G/B_G$ for a connected reductive group $G$ with Borel subgroup $B_G$, regular dominant $\lambda$ and $\dim G/B_G>0$ (Corollary 5.4), and ask whether $C(V)$ is bounded over all irreducible rational representations of a fixed connected reductive group over $\mathbb{C}$ (Question 7.9). The present results compute the diameter for two infinite families of particular subspaces; they give no upper bound for the covering complexity $C(V)$ and do not answer Question 7.9. Related work: Jezernik and Špenko, arXiv:2504.07573; Ingrosso, arXiv:2609.06023; the author's result for $\mathrm{SL}_3(\mathbb{C})$, doi:10.5281/zenodo.25650977. We found no earlier statement of these theorems (arXiv, OpenAlex and works citing arXiv:2609.03882, TheoremSearch, zbMATH Open, Zenodo, DataCite, GitHub, the web; searched 30 December 2026; the full list of works citing arXiv:2609.03882 could not be retrieved); this is not a claim of priority.

**Method.** By the Poincaré–Birkhoff–Witt theorem and the presentation of irreducible modules, $S$ is identified with the image of a polar derivative $\Pi_aF=[t^d]F(x+tz_a)$ on functions of isotropic covector pairs. On a normalized chart for two independent admissible labels $a,b$, membership in two such spaces becomes, after division by $[a,b]^d$, an equality of directional derivatives of binary forms. For independent labels that pair nontrivially, comparing coefficients over a family of frames that depends on a transverse null vector and a scalar parameter forces the quotients to be independent of the frame, hence binary; for orthogonal labels in dimension above four, two families of vector fields on the frames do this; the Lagrangian case in dimension four reduces to a commutator condition on two weighted shift operators.

**Verification.** The proofs are on paper, except that Theorem 3 also uses the exact computation of two odd integer determinants ($20951$ and $9366465$), checked over the integers and modulo $2$ by two programs. Seven programs in the archive check the formulas in exact arithmetic, through several different constructions, including an independent construction of $S$ in tensor models in $20$ cases (node, $M$, $B$); each rejects a deliberate error.

**Scope and limits.** Theorems 2–4 cover only the two families and their subspaces. Nothing is formalized in a proof assistant. The proofs were checked by AI referees; there has been no human peer review.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [sp4-three-translates.pdf](sp4-three-translates.pdf) | 182,799 | `199628b5169a4d33ff8f02447d65553d` |
| [sp4-three-translates.zip](sp4-three-translates.zip) | 271,803 | `5c5317bcbed7359d5e57ed8b530b720c` |

## How to cite

```bibtex
@misc{pullagurla_sp4_three_translates,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Exactly three translates are needed for a zero intersection: two infinite families of subspaces in irreducible representations of Sp₄(ℂ)},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.25762119},
  url          = {https://doi.org/10.5281/zenodo.25762119}
}
```
