# Conditional on Lee's thin matrix multiplication bound, b identical tensor copies can have rank at most about √b times one copy

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-23 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25555845.svg)](https://doi.org/10.5281/zenodo.25555845)

- **Read:** [identical-copies-tensor-rank.pdf](identical-copies-tensor-rank.pdf) · [web page](https://decomposition.ai/papers/identical-copies-tensor-rank/) · [Zenodo record](https://zenodo.org/records/25555845)
- **Cite:** [doi:10.5281/zenodo.25555845](https://doi.org/10.5281/zenodo.25555845) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Tensor Rank and Algebraic Complexity · Tensor Rank
- **Keywords:** tensor rank, direct sum, Strassen's direct sum conjecture, identical copies, rank excess, generic tensors, matrix multiplication, symmetric rank

## Abstract

For a three-tensor $T$ over a field, let $R(T)$ be its rank and $T^{\oplus b}$ the direct sum of $b$ copies of $T$ in disjoint coordinates. Assuming Keewoo Lee's theorem that thin matrix multiplication $\langle N,N,\lfloor N^{1/10}\rfloor\rangle$ has rank $O(N^2)$ over every field (arXiv:2612.07975v2, Theorem 1.1; December 2026, not refereed, with a Lean formalization at github.com/keewoolee/thin-matmul-lean that we did not rebuild): over every field, for every $B\ge2$ and $\delta>0$, there are tensors of arbitrarily large rank with $R(T^{\oplus b})\le(1+\delta)\sqrt b\,R(T)$ for all $1\le b\le B$, and likewise for symmetric tensors under ordinary rank and under weighted symmetric rank. For complex or real tensors with algebraically independent entries and sorted dimensions $x\le y\le z$, $R(T^{\oplus k})\ge\frac x{24}\min\{ky,\sqrt{kyz}\}$ unconditionally, and, under the same assumption, this order is attained once $x\ge k^{10}\binom{k}{\lfloor\sqrt k\rfloor}$. The following results are unconditional. Over every field, every $r\ge 992,000$ is the rank of a tensor with $R(T\oplus T)\le2r-\max\{42,\lceil r/25000\rceil\}$, and at prescribed rank excess $e$ (rank minus the largest flattening rank) the largest two-copy saving is $e-O(e^{3/4})$. Preprint, not peer reviewed.

**Background.** Chen and Friedland (arXiv:1708.08578v2, equation (5)) state the restricted direct sum question $R(T^{\oplus k})=kR(T)$ for identical copies. Strassen's direct sum conjecture fails for pairs of tensors over every infinite field (Shitov, arXiv:1712.08660v1, Theorem 4) and over the binary field (Siyuan Li, Hexagon preprint 2612.04423v1, two tensors built from different cores). Jianze Li (arXiv:2611.04502v1, Theorem 3.1) bounds the saving for two summands by $e-\lceil(\sqrt{4e+1}-1)/2\rceil$ for $e\ge21$ over the reals and complexes, and this bound holds over every field (doi:10.5281/zenodo.25188925, Theorem 9(1); not refereed); in particular the upper bound $e$ for two copies was known. On MathOverflow (question 444412), Shitov (9 December 2026, four-tensors, every field) and Jin Xie (14 December 2026, three-tensors over the complex numbers) give different summands whose joint rank over the sum of ranks tends to $1/2$; neither answer is refereed. Our searches on 23 December 2026 covered arXiv, OpenAlex citations, Zenodo, GitHub, Hexagon, MathOverflow and the web; zbMATH Open timed out and was not searched. We found no earlier proof of these statements. This is not a claim of priority.

**Method.** The square-root upper bound combines an identity over subsets of the copy labels with Lee's bound. The lower bounds differentiate a decomposition with respect to the entries and balance three covering subspaces by simultaneous changes of basis on quotients. The prescribed-rank and prescribed-excess constructions follow Shitov's method of eliminating and adjoining slices, with a shifted grid, auxiliary matrices that replace matrix corrections by rank-one slices over every field, and permutations with distinct shifts.

**Verification.** All theorems are proved on paper. From the unpacked archive, `python3 verify/stress.py` and the eight programs listed in the README check finite instances of the identities, counts and constants in exact arithmetic; the stress program rejects 34 mutations and checks that every program refuses to run under `python3 -O`. Each program took at most 10 seconds on an Apple M5 Max.

**Scope and limits.** The square-root results (Theorem 1, Corollaries 2 and 3, Theorem 4(b) and the second sentence of Theorem 4(c)) are conditional on Lee's unrefereed theorem, stated as Hypothesis (L) in Section 2.1; the other results are unconditional. The results are existence statements and bounds. Assuming Lee's theorem, the infimum of $R(T\oplus T)/(2R(T))$ lies between $1/2$ and $1/\sqrt2$ and is not determined here; without it, the prescribed-rank theorem gives only the upper bound $1-1/1240$, so the unconditional interval is $[1/2,\,1-1/1240]$. The generic lower bound needs algebraically independent entries. No explicit tensor of rank $992,000$ is given. The proofs have been checked by AI referees and the author, not by peer review, and are not formalized. Code is MIT licensed.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [identical-copies-tensor-rank.zip](identical-copies-tensor-rank.zip) | 326,962 | `18b15afb83250120f3ab4239d12cf3f8` |
| [identical-copies-tensor-rank.pdf](identical-copies-tensor-rank.pdf) | 223,988 | `2c44e57e5a34c73e34d71f8e2e03a251` |

## How to cite

```bibtex
@misc{pullagurla_identical_copies_tensor_rank,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Conditional on Lee's thin matrix multiplication bound, b identical tensor copies can have rank at most about √b times one copy},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.25555845},
  url          = {https://doi.org/10.5281/zenodo.25555845}
}
```
