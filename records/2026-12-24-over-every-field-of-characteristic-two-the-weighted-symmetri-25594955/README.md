# Over every field of characteristic two, the weighted symmetric rank of an order-three symmetric tensor can exceed its rank by any amount

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-24 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25594955.svg)](https://doi.org/10.5281/zenodo.25594955)

- **Read:** [determinant-blocks-char2.pdf](determinant-blocks-char2.pdf) · [web page](https://decomposition.ai/papers/determinant-blocks-char2/) · [Zenodo record](https://zenodo.org/records/25594955)
- **Cite:** [doi:10.5281/zenodo.25594955](https://doi.org/10.5281/zenodo.25594955) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Tensor Rank and Algebraic Complexity · Tensor Rank
- **Keywords:** Comon's conjecture, symmetric tensor rank, tensor rank, border rank, determinant tensor, characteristic two, finite fields

## Abstract

In characteristic two the $3\times3$ determinant tensor $D$ is a symmetric tensor of order three. Let $D_k$ be the direct sum of $k$ copies of $D$. Over every field $\mathbb{F}$ of characteristic two we prove that the weighted symmetric rank of $D_k$ (the least number of terms $\lambda\,h\otimes h\otimes h$ with sum $D_k$) is $6k$ if $\mathbb{F}$ contains $\mathbb{F}_4$ and $6k+1$ otherwise, while its rank is at most $5k$, with equality for $k=1$. Hence the difference between weighted symmetric rank and rank is at least $k$, so it is unbounded over every field of characteristic two; with the author's earlier record for characteristic different from two (doi:10.5281/zenodo.25574273), it is unbounded over every field. Over an algebraically closed field of characteristic two, the border rank and the symmetric border rank of $D_k$ both equal $4k$. Preprint, not peer reviewed.

**Background.** The rank $5$ of $D$ over every field is due to Krishna and Makam (doi:10.13001/ela.2021.5107, Theorem 1.3). Over $\mathbb{F}_2$ the symmetric rank $6k+1$ is known: it is the $T$-count of $k$ disjoint CCZ gates (upper bound by Campbell and Howard, lower bound by Mazumder, arXiv:2610.01024v3, Appendices B–C and Table 1). For $k=1$ the border rank $4$ follows from Liu's grid degeneration (hexagon:2611.01116v1) and the lower bound of Krishna and Makam (also Derksen and Makam, arXiv:1709.06131v1, Lemma 1.13, for the permanent, which equals the determinant in characteristic two), which answers Krishna and Makam's Problem 3.7; no novelty is claimed for $k=1$. Shitov (arXiv:1705.08740v2, Problem 23) asked whether some field has equal rank and symmetric rank for every symmetric tensor. A search on 24 December 2026 (arXiv, OpenAlex citers, TheoremSearch, zbMATH Open, Zenodo, the Hexagon catalogue, GitHub; several channels rate limited, listed in the archive) found no statement of these values over fields other than $\mathbb{F}_2$. No priority is claimed.

**Method.** The lower bound $6k$ is Mazumder's isotropy argument over an arbitrary field with weights: the squared and the plain coefficient matrices of a decomposition have orthogonal row spaces of full dimension. Without $\mathbb{F}_4$, after adjoining cube roots (an odd-degree extension), the row space of a decomposition with $6k$ terms is fixed by the entrywise fourth-power map, so it is spanned by binary vectors; then the all-ones vector contracts $D_k$ to zero, a contradiction. The upper bounds are explicit; the border rank lower bound is a Koszul flattening of rank $8k$.

**Verification.** Run `bash verify/run_all.sh` from the unpacked archive (about five seconds, Python standard library only, exact arithmetic over $\mathbb{F}_2$ and $\mathbb{F}_4$). It checks the decompositions, the identities used in the proofs, and by exhaustion the least counts $7$ over $\mathbb{F}_2$ and $6$ over $\mathbb{F}_4$ for one block and $13$ for two blocks over $\mathbb{F}_2$; seven mutation tests must be rejected. The general lower bounds rest on the written proofs.

**Scope and limits.** Rank $5k$ for $k\ge2$ is not claimed. It would follow from the additivity criterion of Buczyński, Postinghel and Rupniewski (doi:10.1137/19M1243099, Theorem 4.17), but its proof uses their Lemma 4.15(i), which the author's records doi:10.5281/zenodo.25571820 (Theorem 1, Corollary 2) and doi:10.5281/zenodo.25586963 state fails as written; the symmetric-rank values and the gap bound do not use it. Song, Zheng and Huang (doi:10.1016/j.laa.2022.07.013) study symmetric tensors of dimension at most four over $\mathbb{F}_2$; we could not read it. The proofs were checked by AI referees and have not been peer reviewed. The full texts of Zheng–Huang–Song–Xu (doi:10.1016/j.laa.2019.11.010) and of Shitov's 2024 preprint were not read; Campbell and Howard's bound is used as stated by Mazumder. The statement over every field relies, in characteristic different from two, on the author's earlier preprint. Text and code were produced with substantial help from AI systems; the author directed the work.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [determinant-blocks-char2.zip](determinant-blocks-char2.zip) | 152,709 | `6eba19d041f4b11cac369656d6e69995` |
| [determinant-blocks-char2.pdf](determinant-blocks-char2.pdf) | 132,285 | `1dd74c330a2bf48bec865abf87b3575c` |

## How to cite

```bibtex
@misc{pullagurla_determinant_blocks_char2,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Over every field of characteristic two, the weighted symmetric rank of an order-three symmetric tensor can exceed its rank by any amount},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.25594955},
  url          = {https://doi.org/10.5281/zenodo.25594955}
}
```
