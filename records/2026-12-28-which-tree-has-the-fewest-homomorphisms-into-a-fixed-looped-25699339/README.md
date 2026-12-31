# Which Tree Has the Fewest Homomorphisms into a Fixed Looped Tree of Depth Three? An Exact Answer at Every Order

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-28 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25699339.svg)](https://doi.org/10.5281/zenodo.25699339)

- **Read:** [fewest-colorings-of-trees-by-a-looped-tree.pdf](fewest-colorings-of-trees-by-a-looped-tree.pdf) · [web page](https://decomposition.ai/papers/fewest-colorings-of-trees-by-a-looped-tree/) · [Zenodo record](https://zenodo.org/records/25699339)
- **Cite:** [doi:10.5281/zenodo.25699339](https://doi.org/10.5281/zenodo.25699339) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Combinatorics · Graphs and Networks
- **Keywords:** graph homomorphism, H-coloring, trees, Hoffman–London inequality, Leontovich graph, extremal graph theory, spectral method, computer-assisted proof

## Abstract

Let $H=\widehat T(400,3,800)$ be the target graph of D. Galvin, E. McMillon, J. Nir and A. Redlich (arXiv:2510.18770v1): a rooted tree whose root has 400 children, each of those 3 children and each of those 800 children, with a loop at the root. For every number of vertices $n$ we determine the unique tree with the fewest homomorphisms into $H$ ($H$-colorings), every tree with fewer $H$-colorings than the path $P_n$, and the largest integer $d_H(n)\le n-1$ such that every tree of diameter at most $d_H(n)$ has at least as many $H$-colorings as $P_n$. This answers, for this $H$, the minimizer question that the paper notes as open (p. 15) and its Problem 4.2; $d_H(n)$ is an integer in $[0,n-1]$. Computer-assisted; preprint, not peer reviewed.

**Result.** The minimizer is $E_7$ at $n=7$; at every odd $n\ge 9$ and every even $n\ge 10866$ it is the tree $D_n$ that joins two forks (a vertex with arms of lengths 1 and 2) by a path of length $n-7$; at all other orders it is the path. Accordingly $d_H(7)=4$, $d_H(n)=n-4$ where $D_n$ wins, and $d_H(n)=n-1$ (no tree beats the path) otherwise. At $n=10866$ the margin is only $1.049\times 10^{-8}$ relative to the path. Every tree outside $P_n$, $E_n$, $D_n$ has at least $402065063319533201/401900468261728001$ times as many $H$-colorings as $P_n$, with equality only for one nine-vertex tree. The results extend to finite undirected graphs with a four-cell equitable partition whose quotient matrix is $kM$, where $M$ is the $4\times4$ level matrix of $H$ and $k$ a positive integer, including arbitrarily large simple bipartite ones.

**Background.** Galvin, McMillon, Nir and Redlich proved that $E_n$, a single fork with a long third arm, has fewer $H$-colorings than $P_n$ for all large $n$ (Theorem 1.4 of arXiv:2510.18770v1), noted that the minimizer is open, and asked for $d_H(n)$ (Problem 4.2). Research drafts on GitHub dated 17 December 2026 describe eventual minimizers for finite connected nonbipartite weighted targets that are not regular and give a logarithmic lower bound on $d_H(n)$ for this target, without the exact answer. We found no earlier determination (arXiv, OpenAlex with citing works, Semantic Scholar, zbMATH, TheoremSearch, Zenodo, DataCite, Hexagon, GitHub, searched 28 December 2026); this is not a claim of priority.

**Method.** The four level counts of a rooted tree are normalized by the leading eigenvalue of the $4\times 4$ level matrix, and a fifth coordinate records the alternating term from a negative eigenvalue of almost the same modulus. A finite list of 338 rational vectors and 35 operators standing for paths of every positive length satisfy an explicit finite system of conic inclusions that keeps the signed term, covering bare paths, extensions of one sublist $\mathcal D$ of the list by paths of positive length, and products in a fixed pattern. This separates every tree outside the three families from the path; the three families are then compared exactly.

**Verification.** 37,011 cover witnesses and 6,904,327 strict inequalities are checked in exact arithmetic by a Python program and by a separately written C++/GMP program; a stress file spot-checks the prescribed switch orders by polynomial reduction and requires corrupted certificates and false bounds to be rejected. Everything runs in under two minutes on an Apple M5 Max. Commands and expected output are in the archive's README.

**Scope and limits.** The result concerns this one target and finite undirected graphs with a four-cell equitable partition whose quotient matrix is $kM$ ($M$ the level matrix of $H$). The reduction is proved on paper and was checked by AI referees; it has not been peer reviewed or formalized.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [fewest-colorings-of-trees-by-a-looped-tree.zip](fewest-colorings-of-trees-by-a-looped-tree.zip) | 296,525 | `fefabc00dc4c05684746b47646ed298b` |
| [fewest-colorings-of-trees-by-a-looped-tree.pdf](fewest-colorings-of-trees-by-a-looped-tree.pdf) | 151,246 | `1cf4eacdbc759fa59edd56f50fab51bb` |

## How to cite

```bibtex
@misc{pullagurla_fewest_colorings_of_trees_by_a_looped_tree,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Which Tree Has the Fewest Homomorphisms into a Fixed Looped Tree of Depth Three? An Exact Answer at Every Order},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.25699339},
  url          = {https://doi.org/10.5281/zenodo.25699339}
}
```
