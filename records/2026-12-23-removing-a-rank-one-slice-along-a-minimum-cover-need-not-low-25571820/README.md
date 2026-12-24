# Removing a rank-one slice along a minimum cover need not lower the rank of a tensor direct sum; deletion-free bounds on savings

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-23 · version v2 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25571820.svg)](https://doi.org/10.5281/zenodo.25571820)

- **Read:** [rank-one-deletion-direct-sums.pdf](rank-one-deletion-direct-sums.pdf) · [web page](https://decomposition.ai/papers/rank-one-deletion-direct-sums/) · [Zenodo record](https://zenodo.org/records/25571820)
- **Cite:** [doi:10.5281/zenodo.25571820](https://doi.org/10.5281/zenodo.25571820) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Tensor Rank and Algebraic Complexity · Tensor Rank
- **Keywords:** tensor rank, Strassen additivity, direct sum, digestion, rank excess, matrix spaces, reflexivity

## Abstract

Over every field, deleting one pure rank-one basis element of a minimum cover from its own summand of a direct sum of matrix spaces (one-element digestion) can leave the joint rank unchanged, for many elements of one fully replete pair at once and with rank gap at least any prescribed $b$. In the simultaneous version the rank formula can fail by any prescribed amount for every minimum cover and every adapted basis. These statements contradict the rank formulas in Lemma 6.3.3(i) and Corollary 6.3.5(iv) of arXiv:2209.11040v1 and Lemma 4.15(i) of arXiv:1902.06582v2 as written there. We give a proof without deletion that the rank saved by a direct sum of two three-tensors is at most $\max\{0,e-1-\lceil\sqrt{e+1}\rceil\}$, where $e$ is the smaller rank excess, over every field. We also show that the largest value of rank minus dimension over spaces of $n\times n$ matrices is $n^2-\Theta(n^{3/2})$ uniformly over fields, which bounds a positive saving by $e-\lceil\sqrt e+e^{1/4}/(2\sqrt2)-1\rceil$. Preprint, not peer reviewed.

**Background.** Buczyński, Postinghel and Rupniewski introduced repletion and digestion (arXiv:1902.06582v2, Section 4) and Rupniewski the one-element version (arXiv:2209.11040v1, Section 6.3). Li (arXiv:2611.04502v1, Theorem 3.1 and (3.2)) bounds the saving over the real and complex numbers by a control function of the smaller excess, and Open Problem 8.1 there asks for improvements. Its proof, and the all-field extension in our earlier record (doi:10.5281/zenodo.25188925, Theorem 9), use the one-element formula. At $e=21$ the bounds are $16$ (Li) and $15$ (here); at $e=10^6$ they are 999,000, 998,998 and 998,989. Searches on 23 December 2026 covered arXiv, OpenAlex including citing works, TheoremSearch, Zenodo, GitHub and the web; zbMATH Open was unavailable. We read the arXiv versions only. This is not a claim of priority.

**Method.** The counterexample combines a shifted grid, a parameter count that makes a core resist one-sided corrections on four spaces, and auxiliary private spaces for rank-one generators, following the framework of Shitov and a transposed grid of S. Li. Two endpoint inequalities then force at least $b$ deletions that keep the rank. The upper bounds use two projection kernels of a minimum cover, a rectangle bound, and a reflexivity criterion due essentially to Azoff, in the form given by Meshulam and Šemrl, applied in blocks of rows.

**Verification.** Run `python3 verify/check.py` and `python3 verify/stress.py` in the unpacked archive; each used about 3–5 s of CPU (user) time on an Apple M5 Max (3–5 s for the second, including its subprocesses). They check small models over GF(2) and GF(3) and the integer arithmetic of the proofs exactly, recompute them by other methods, reject 14 mutations and refuse to run without assertions.

**Scope and limits.** All theorems are proved on paper, checked by AI referees and not peer reviewed; there is no formal proof. Theorem 1 and Corollary 2 are existence statements for very large tensors. We do not decide part (ii) of the cited lemmas, the further results of the cited papers that use them, or the true second-order term of the largest saving. The code is MIT licensed.

**Changes in version 2.** Version 1 (doi:10.5281/zenodo.25556156) stated that the verification programs run with Python 3.8 or later. They use `int.bit_count`, which was added in Python 3.10, so on Python 3.8 and 3.9 they stop with an error. Version 2 corrects the stated minimum to Python 3.10. The mathematics, the programs and the results they print are unchanged. The logs come from a fresh run, so the run times recorded in them differ slightly, and the CPU times quoted above now read about 3–5 s instead of 4–5 s; nothing else differs apart from the version number, the DOI and this note.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [rank-one-deletion-direct-sums.pdf](rank-one-deletion-direct-sums.pdf) | 183,516 | `73e3b8a9e2fc99f6ce47e2d607824d8f` |
| [rank-one-deletion-direct-sums.zip](rank-one-deletion-direct-sums.zip) | 227,060 | `061cb020c78045ea3920f3f9b8a6ed67` |

## How to cite

```bibtex
@misc{pullagurla_rank_one_deletion_direct_sums,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Removing a rank-one slice along a minimum cover need not lower the rank of a tensor direct sum; deletion-free bounds on savings},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v2},
  doi          = {10.5281/zenodo.25571820},
  url          = {https://doi.org/10.5281/zenodo.25571820}
}
```
