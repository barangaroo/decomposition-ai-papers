# New bounds and exact values in extremal graph theory, Ramsey theory and combinatorial design (computer-assisted)

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-24 · version v3 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25607898.svg)](https://doi.org/10.5281/zenodo.25607898)

- **Read:** [new-bounds-and-exact-values.pdf](new-bounds-and-exact-values.pdf) · [web page](https://decomposition.ai/papers/new-bounds-and-exact-values/) · [Zenodo record](https://zenodo.org/records/25607898)
- **Cite:** [doi:10.5281/zenodo.25607898](https://doi.org/10.5281/zenodo.25607898) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Combinatorics · Extremal Combinatorics
- **Keywords:** extremal graph theory, Ramsey numbers, Zarankiewicz problem, girth, cages, rectilinear crossing number, Latin squares, computer-assisted proof

## Abstract

Version 3. We report 127 explicit constructions improving the best bounds we could find for graphs of girth at least 5, 6, 7 and 8, symmetric Zarankiewicz numbers, bi-regular cages of girth 7, 8, 10 and 12, the rectilinear crossing number of K_67, sets without three-term progressions, and intercalates in Latin squares. We determine 116 bipartite extremal numbers with prescribed part sizes, 61 of ex(m,n;{C_4,C_6}) and 55 of ex(m,n;{C_4,C_6,C_8}), and the Zarankiewicz number z(20,37;2,2) = 137, without using the published but unrefereed lists of extremal graphs of Afzaly and McKay. With the same methods we prove that a bipartite graph of girth at least 8 has at most 112 edges on 63 vertices and at most 115 on 64, and that a bipartite graph of girth at least 10 has at most 90 edges on 63 vertices and at most 92 on 64. Afzaly and McKay had found graphs with these numbers of edges; we found no earlier proof of the upper bounds. The proofs combine written lemmas (minimum-degree deletion, counting over the neighbourhood of a vertex, splits on degree sequences) with unsatisfiability proofs checked by the formally verified checker cake_lpr and with exact integer certificates for systems of linear inequalities. We show R(C_4, K_1,101) = 112, for which we found no earlier statement; the upper bound is due to Parsons and the construction uses a deletion method published earlier by Waddle. We give a second, independent proof that R(K_2,5, K_2,8) = 22, a value first announced in the computation records *ramsey-cells* (October 2026), and an independent witness for R(C_4, K_1,102) = 113, a value stated earlier by others. A point-and-line splitting of a projective plane explains several of the bounds.

Changes from version 2: nine exact values added to the 109 of version 2, which are unchanged: ex(m,n;{C_4,C_6}) for (m,n) = (25,34), (26,29), (26,30), (26,36), (27,27), (29,32) and ex(m,n;{C_4,C_6,C_8}) for (27,31), (27,32), (29,30). Seven of the nine were conditional on the lists of Afzaly and McKay in version 2; no value counted now is. The upper bounds for 63 and 64 vertices are also new; their proof data were first deposited in 10.5281/zenodo.25589844.

Changes from version 1 to version 2: 72 exact values added to the 37 of version 1, which are unchanged; the first statement of R(C_4, K_1,102) = 113 is now credited to Waddle (August 2026); z(23,25;2,2) = 121 and z(24,26;2,2) = 129, listed in version 1 as new conditional values, have short proofs and are no longer counted.

The archive contains the certificates, checkers, generators, proof records and logs; run `bash verify_all.sh` for the fast checks, and see `results/proofs-of-exact-values/README.md` for the checks of the values new since version 1. The LRAT proofs are identified by hash and are not included. The searches, programs, proofs and first drafts were produced by AI agents under the author's direction. Not peer reviewed.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [new-bounds-and-exact-values.pdf](new-bounds-and-exact-values.pdf) | 465,517 | `51e915c94d68a2ae652d17bd0f93fee4` |
| [new-bounds-and-exact-values.zip](https://github.com/barangaroo/decomposition-ai-papers/releases/download/zenodo-25607898/new-bounds-and-exact-values.zip) (GitHub release asset, as the file is over GitHub's 100 MB limit for repository files; also on [Zenodo](https://zenodo.org/records/25607898/files/new-bounds-and-exact-values.zip?download=1); unpacked below) | 139,815,316 | `cad26c62f841e6069b7c595686abb134` |

## How to cite

```bibtex
@misc{pullagurla_new_bounds_and_exact_values,
  author       = {Pullagurla, Aditya Reddy},
  title        = {New bounds and exact values in extremal graph theory, Ramsey theory and combinatorial design (computer-assisted)},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v3},
  doi          = {10.5281/zenodo.25607898},
  url          = {https://doi.org/10.5281/zenodo.25607898}
}
```
