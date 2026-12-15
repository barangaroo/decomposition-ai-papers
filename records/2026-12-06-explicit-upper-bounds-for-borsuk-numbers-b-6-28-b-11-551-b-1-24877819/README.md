# Explicit upper bounds for Borsuk numbers: b(6) ≤ 28, b(11) ≤ 551, b(12) ≤ 1105, b(13) ≤ 2137, and b(n) for 14 ≤ n ≤ 24

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-06 · version v2 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24877819.svg)](https://doi.org/10.5281/zenodo.24877819)

- **Read:** [borsuk-explicit-bounds-v2.pdf](borsuk-explicit-bounds-v2.pdf) · [web page](https://decomposition.ai/papers/borsuk-explicit-bounds/) · [Zenodo record](https://zenodo.org/records/24877819)
- **Cite:** [doi:10.5281/zenodo.24877819](https://doi.org/10.5281/zenodo.24877819) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Geometry, Lattices and Coverings · Discrete Geometry
- **Keywords:** Borsuk problem, Borsuk numbers, illumination, bodies of constant width, spherical coverings, lattice coverings, multiple Borsuk numbers, computer-assisted proof

## Abstract

Let $b(n)$ be the least $m$ such that every bounded set of positive diameter in $\mathbb{R}^n$ is the union of $m$ sets of smaller diameter. This record proves the following upper bounds and contains the certificates and verifiers. Computer-assisted; preprint, not peer reviewed.

- **Dimension 6.** $K(5, 1569/20000) \le 27$ by $27$ integer sites, hence $b(6) \le 28$ by Tolmachev's reduction (arXiv:2611.16775, Proposition 3.3). The integer certificate has $1350$ rays, $1268$ leaves and $1{,}224{,}234$ ray-pair tests. Previous: $b(6) \le 31$.
- **Dimensions 11 to 13.** $K(10, 401/10000) \le 550$, $K(11, 3/100) \le 1104$, $K(12, 3/100) \le 2136$, hence $b(11) \le 551$, $b(12) \le 1105$, $b(13) \le 2137$. Previous (Tolmachev, Table 1): $625$, $1245$, $2313$.
- **Dimensions 14 to 24.** $b(n) \le 4067, 5671, 7825, 10650, 14513, 19528, 26146, 35020, 46789, 61475, 80285$ for $n = 14, \dots, 24$. The same numbers bound the illumination number of convex bodies of constant width. Previous: $4977, 7745, 13729, 24337, 48673$ for $n = 14, \dots, 18$ (Tolmachev); Schramm's explicit formula (Mathematika 35 (1988), p. 188, as reproduced in arXiv:2011.06398, eq. (1)) gives $91921$ at $n = 19$ and $122623$ at $n = 20$. Method: the polar of a patch of normals has measure at least a full spherical cap (by averaging over opposite directions), lattice coverings bound the number of boundary patches, and rotated simplex or cross-polytope frames are counted with an exact lens bound on pairwise overlaps. The lattice covering densities are those of Dutour Sikirić, Schürmann and Vallentin (arXiv:math/0601084v4, Table 2) for $n = 14, 15, 17, \dots, 21, 24$; at $n = 22, 23$ they are proved in the paper ($A_{22}^*$, $\Theta < 44.395$; the projection of the Leech lattice along a minimal vector, $\Theta < 22.074$); at $n = 16$ the lattice $L_{16,7}(1/2)$ with covering density $\Theta \le 12.780025$ is used, whose Delaunay certificate is included, and the paper proves how it bounds the covering radius. With the published density of $A_{16}^*$ the exact programs give $7846$ and $7845$, and a separately written program with its own search over the patch diameter gives $7840$.
- **Multifold covers.** Explicit bounds for $s$-fold covers by smaller sets for $s = 2, 3, 10, 100$ and $n = 14, \dots, 24$ (e.g. $4451$ for $s = 2$, $n = 14$), and $b_s(n) \le s/p_0 + O_n(\sqrt{s \log s})$.
- **Dimension 4.** If $A \subset \mathbb{R}^4$ contains a unit equilateral triangle and the union of its images under the quarter turn $T$ of the orthogonal plane has diameter at most $251/250$, then $A$ is the union of $5$ sets of squared diameter at most $124877/125000$. This is a narrow special case.

**Changes from version 1 (corrections).** The bounds at $n = 22, 23$ in version 1 used the densities $27.8839$ ($\Lambda_{22}^*$) and $15.3218$ ($\Lambda_{23}^*$), which Dutour Sikirić, Schürmann and Vallentin list as an estimate by Smith; we could not check that argument. Version 2 uses densities proved in the paper and corrects these values upwards: $b(22) \le 46542 \to 46789$, $b(23) \le 61234 \to 61475$; multifold rows $n = 22$: $49173, 51297, 63100, 157186 \to 49291, 51409, 63194, 157255$; $n = 23$: $64569, 67254, 82183 \to 64644, 67321, 82218$ ($s = 2, 3, 10$; $201133$ for $s = 100$ is unchanged). The version-1 values at $n = 22, 23$ are withdrawn, except $201133$ ($s = 100$, $n = 23$), which is kept. No other value changes. At $n = 14, 15, 18$ version 1's exact programs used the inputs $8.7751$, $10.9116$ (lattices whose proofs were not part of the record) and $21.10$, which is not a valid ceiling (it is below the exact density $21.840949$ of $A_{18}^*$); version 2 uses there the published densities of $L_{14}^c$, $L_{15}^c$, $A_{18}^*$ (rounded up to $8.8253$, $11.005$, $21.841$), and the stated values stand. Version 1 also multiplied the lens bound by $103/100$ so that both computations certified one shared number; with that factor, the published densities and the same parameters the budgets would be $4068$, $5672$ and $14520$ at $n = 14, 15, 18$. Version 2 drops the factor in the exact programs (the stated $b(22)$, $b(23)$ include it; the multifold rows are exact program values), and each computation asserts its own budget: $4065$ and $4064$ at $n = 14$, $5668$ and $5667$ at $n = 15$, $14502$ and $14496$ at $n = 18$, all at most the stated values, as are all $44$ multifold entries. A separately written interval-arithmetic program, rerun with the version-2 inputs, confirms every ordinary and multifold value. The paper now also contains the proof that the Delaunay certificate bounds the covering radius of $L_{16,7}(1/2)$, and the comparison at $n = 19$ uses Schramm's bound.

How to verify: `python3 verify/verify.py` (standard library, $6.5$ to $8.5$ minutes on an Apple M5 Max laptop) re-runs two exact computations for each result in dimensions $6$, $11$ to $13$ and $14$ to $24$, the exact inequalities for dimension $4$, and the four checkers of the $16$-dimensional lattice. Clean-room programs written by a reviewer who did not read these verifiers, with their outputs, are in `gate/`.

Limits: these are upper bounds only, with no claim of optimality. Specialists have not reviewed the note. The value at $n = 16$ rests on the included lattice certificate, which has not been checked outside this record. The densities taken from Table 2 of Dutour Sikirić, Schürmann and Vallentin were not recomputed here, and the covering radius of the Leech lattice is used as cited there. We found no earlier statement of these bounds in arXiv (listings up to 25 November 2026), GitHub or the optimization-constants table, searched on 2 December 2026; the arXiv and Zenodo searches for "Borsuk" were repeated on 5 December 2026. This is not a claim of priority.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [borsuk-explicit-bounds-v2.zip](borsuk-explicit-bounds-v2.zip) | 477,094 | `6de53681d126db4b743d4b760d991706` |
| [borsuk-explicit-bounds-v2.pdf](borsuk-explicit-bounds-v2.pdf) | 147,834 | `1346134566b5242e8a22decb5551d20c` |

## How to cite

```bibtex
@misc{pullagurla_borsuk_explicit_bounds,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Explicit upper bounds for Borsuk numbers: b(6) ≤ 28, b(11) ≤ 551, b(12) ≤ 1105, b(13) ≤ 2137, and b(n) for 14 ≤ n ≤ 24},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v2},
  doi          = {10.5281/zenodo.24877819},
  url          = {https://doi.org/10.5281/zenodo.24877819}
}
```
