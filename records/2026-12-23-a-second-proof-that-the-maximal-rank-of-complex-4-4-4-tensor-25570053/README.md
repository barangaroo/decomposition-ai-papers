# A second proof that the maximal rank of complex 4 × 4 × 4 tensors is eight

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-23 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25570053.svg)](https://doi.org/10.5281/zenodo.25570053)

- **Read:** [maximal-rank-444-second-proof.pdf](maximal-rank-444-second-proof.pdf) · [web page](https://decomposition.ai/papers/maximal-rank-444-second-proof/) · [Zenodo record](https://zenodo.org/records/25570053)
- **Cite:** [doi:10.5281/zenodo.25570053](https://doi.org/10.5281/zenodo.25570053) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Tensor Rank and Algebraic Complexity · Tensor Rank
- **Keywords:** tensor rank, maximal rank, matrix pencils, 3-tensors, exterior algebra, unambiguous state discrimination, second proof

## Abstract

Every tensor in $\mathbb{C}^4\otimes\mathbb{C}^4\otimes\mathbb{C}^4$ is a sum of at most eight simple tensors, and multiplication in the exterior algebra $\Lambda(\mathbb{C}^2)$ requires eight, so the maximal ordinary rank of complex $4\times4\times4$ tensors is $8$. Proof on paper; preprint, not peer reviewed.

**This result is not new.** It was first stated and proved by K. Josefsson in the public GitHub repository github.com/kejace/maxrank-444: the manuscript "The maximal rank of a 4 × 4 × 4 tensor is eight", dated 13 December 2026, and a Lean 4 formalization of the complex statement, both present in its first commit (1c26e55, 13 December 2026, 10:33 UTC; cited at revision 643804e). Its Theorem 1.1 gives the value over every algebraically closed field of characteristic zero. Earlier, M. D. Atkinson and S. Lloyd (Linear Algebra Appl. 31 (1980), 19–31, p. 21) reported $8\le r(4,4,4)\le 9$ over $\mathbb{C}$ from unpublished work of Lloyd, and their Theorem 2 (an $n\times n\times 4$ tensor whose slice determinant is nonzero with no repeated factor has rank at most $2n$) is the criterion used here. Open Math Results posted a proof of $8\le r(4,4,4)\le 9$ with the same exterior-algebra example on 7 December 2026. This record is a second proof. By the author's account it was completed before the author read Josefsson's manuscript; its earliest dated record is from 16 December 2026, after that manuscript, and the record contains no evidence of the order. We claim no priority.

**What differs.** Josefsson's upper bound uses a cyclic slice made self-adjoint for a symmetric form, a rank-one perturbation giving five terms, and a kernel plane selected by a binary Pfaffian that reduces the rest to a $3\times3$ pencil costing three terms, with the degenerate cases treated separately. This proof uses no cyclic $4\times4$ slice made self-adjoint, no self-adjoint rank-one perturbation and no Pfaffian. It adjoins any four rank-one terms covering a pencil of slices to the complementary pencil and applies the Atkinson–Lloyd squarefree criterion (four plus four terms). Failure in every direction forces a contraction of rank two, then a scalar block, then a single explicit tensor up to changes of bases, which receives eight rational rank-one terms. Both proofs use the same rank-eight example and a substitution argument for its lower bound. Section 11 of the paper lists the shared and differing steps. The record also notes the consequence for unambiguous local discrimination: 3 shared three-qubit GHZ states suffice for every known basis of three four-level systems, and some bases need that many (a specialization of Bandyopadhyay, Halder and Nathanson, arXiv:1510.02443v3, Example 2).

**Verification and scope.** Two Python programs check the finite identities exactly: `check.py` (SymPy) and `stress.py` (integers and fractions, independent of the first), which also rejects 60 mutations of the final decomposition. They do not check the case analysis. The proof is written over $\mathbb{C}$ only; we have not examined which steps extend to other fields. It has not been formalized, and it has been checked by automated referees, not by specialists. The prior-work search of 23 December 2026 is archived with the channels that failed. Text and code were produced with substantial help from AI systems; the author directed the work.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [maximal-rank-444-second-proof.pdf](maximal-rank-444-second-proof.pdf) | 139,604 | `37d5bb9676a6dbefc649ae8d7c702b55` |
| [maximal-rank-444-second-proof.zip](maximal-rank-444-second-proof.zip) | 172,061 | `b89124faf21d611820a6bef3b8a4d225` |

## How to cite

```bibtex
@misc{pullagurla_maximal_rank_444_second_proof,
  author       = {Pullagurla, Aditya Reddy},
  title        = {A second proof that the maximal rank of complex 4 × 4 × 4 tensors is eight},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.25570053},
  url          = {https://doi.org/10.5281/zenodo.25570053}
}
```
