# Minimal covering polytopes in ℝ³ with six facets are parallelepipeds, and other special cases of a conjecture of Lian and Xue

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-02 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24734024.svg)](https://doi.org/10.5281/zenodo.24734024)

- **Read:** [lian-xue-special-cases.pdf](lian-xue-special-cases.pdf) · [web page](https://decomposition.ai/papers/lian-xue-special-cases/) · [Zenodo record](https://zenodo.org/records/24734024)
- **Cite:** [doi:10.5281/zenodo.24734024](https://doi.org/10.5281/zenodo.24734024) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Geometry, Lattices and Coverings · Lattice Coverings
- **Keywords:** lattice covering, minimal covering body, convex polytopes, parallelepiped, lattice tiling, Lean 4, computer-assisted proof

## Abstract

A convex body $K \subset \mathbb{R}^d$ is a *minimal covering body* for a full-rank lattice $\Lambda$ if $K + \Lambda = \mathbb{R}^d$ and no proper compact convex subset of $K$ has this property. Codenotti, Freyer and Krivokuća (arXiv:2606.14442, Thm. 2.7) showed that such a body is a polytope with at least $2d$ facets and noted that the cube attains the bound. This record contains a short paper and its checks.

- **Theorem 1 (prose proof, written out in full).** A minimal covering polytope $P \subset \mathbb{R}^3$ with exactly $6$ facets is a parallelepiped that tiles $\mathbb{R}^3$ by $\Lambda$, so $\mathrm{vol}\,P = \det\Lambda$. Tiling parallelepipeds are minimal covering bodies, so for $d = 3$ equality in $|F(P)| \ge 2d$ holds exactly for the parallelepipeds that tile by $\Lambda$. The proof is a short corollary of the argument CFK give for their Thm. 2.7. Its finite steps are checked by an exact computation: $195$ labelled simplicial $2$-spheres on $6$ vertices in $2$ isomorphism classes; all $180$ labellings of the wedge type are eliminated and all $15$ of the cube type are forced to three antiparallel facet pairs.
- **Theorem 2.** Every minimal covering parallelotope in $\mathbb{R}^n$ tiles by $\Lambda$. This step may be folklore.
- **Lean 4.** Nine declarations (Lean v4.34.1, Mathlib d13f23b7; no `sorry`, no `native_decide`; axioms `propext`, `Classical.choice`, `Quot.sound` only) give elementary special cases of the conclusion of the Lian–Xue boundary-vertex conjecture (arXiv:2606.14584, Conj. 3.3 in v1, 3.4 in v3): convex lattice tiles, bodies that project onto a tile, lattice width at most $1$ for $\mathbb{Z}^n$, and the Reeve-type bodies of Lian–Xue by width. None of them uses minimality.
- **Data.** $27$ exact rational certificates ($19$ bodies in $\mathbb{R}^3$, $8$ in $\mathbb{R}^4$), accepted by two verifiers with separate code ($27/27$ each; $10/10$ tampered inputs rejected by each). These are data, not a theorem.

Theorems 1 and 2 imply the Lian–Xue boundary-vertex property for the bodies they cover. We read the full sources of both arXiv papers and searched arXiv (by web search) and GitHub on 2 December 2026; we found no statement of Theorem 1 or 2 (details in the paper).

How to verify: `bash run_verify.sh` (standard library Python; $103$ s on an Apple M5 Max) runs the 6-facet check and verifier V1; the README gives the C++ verifier (about $16$ min) and the Lean command.

What this does not show: nothing about minimal covering bodies that neither tile nor project onto a tile, where the conjecture remains open. Theorem 1 is not formalized in Lean. Whether a minimal covering polytope in $\mathbb{R}^3$ can have $7$ facets, and whether $2d$ facets force a parallelotope for $d \ge 4$, are posed as open questions.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [lian-xue-special-cases-v1.zip](lian-xue-special-cases-v1.zip) | 173,635 | `cc7e0c697c811e5eafe7fc718aea9e3f` |
| [lian-xue-special-cases.pdf](lian-xue-special-cases.pdf) | 95,384 | `650fe5e5c0909f133602ae1e5fe06aea` |

## How to cite

```bibtex
@misc{pullagurla_lian_xue_special_cases,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Minimal covering polytopes in ℝ³ with six facets are parallelepipeds, and other special cases of a conjecture of Lian and Xue},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.24734024},
  url          = {https://doi.org/10.5281/zenodo.24734024}
}
```
