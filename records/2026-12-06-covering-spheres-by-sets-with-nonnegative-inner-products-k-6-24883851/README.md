# Covering spheres by sets with nonnegative inner products: K(6,0) ≤ 54 from E₆*, and K(m,0) ≤ 2ᵐ⁻¹ + 2m² for m ≥ 9

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-06 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24883851.svg)](https://doi.org/10.5281/zenodo.24883851)

- **Read:** [nonobtuse-spherical-partitions.pdf](nonobtuse-spherical-partitions.pdf) · [web page](https://decomposition.ai/papers/nonobtuse-spherical-partitions/) · [Zenodo record](https://zenodo.org/records/24883851)
- **Cite:** [doi:10.5281/zenodo.24883851](https://doi.org/10.5281/zenodo.24883851) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Geometry, Lattices and Coverings · Discrete Geometry
- **Keywords:** spherical coverings, Borsuk problem, normal cones, E6* lattice, nonobtuse partitions, computer-assisted proof, exact arithmetic

## Abstract

Following Tolmachev (arXiv:2611.16775, Definition 3.1), let $K(m,0)$ be the least number of closed sets covering the unit sphere $S^{m-1}$ such that any two vectors in the same set have nonnegative inner product. We show that the normal cones of the $54$ minimal vectors of the lattice $E_6^*$ have this property, so $K(6,0)\le 54$ (computational result, two independent exact checks). We also prove by hand that $K(m,0)\le 2^{m-1}+2m^2$ for every $m\ge 9$, using the normal cones of the half-cube vectors, the vectors $\pm2e_i\pm2e_j$ and the axes $\pm3e_i$; an exact replay confirms the statement at $m=9$. Preprint, not peer reviewed.

**Background.** The closed orthants give $K(m,0)\le 2^m$; Tolmachev proved $K(7,0)\le 88$ and $K(8,0)\le 156$ (Proposition 6.2) and the product lemma $K(a+b,\mu)\le K(a,\mu)K(b,\mu)$ (Lemma 3.2). Products of these blocks give $64$, $2496$ and $4992$ for $m=6,12,13$; our values are $54$, $2336$ and $4434$. For $m=9,10,11,14,15$ the product bounds are smaller than ours. Without the axes, our configuration for $m\ge9$ is Tolmachev's $V^D_{m,2}$ (his (7.1), Proposition 7.2), whose normal regions have a positive tolerance; adding the axes $\pm3e_i$ brings it to zero. None of these bounds improves a known bound on a Borsuk number ($b(7)\le45$ by Tolmachev; $b(13)\le2137$, $b(14)\le4067$ in doi:10.5281/zenodo.24734223). We searched arXiv, Zenodo and the web on 5 December 2026 and found no smaller bound on $K(6,0)$, $K(12,0)$ or $K(13,0)$; on 6 December 2026 the two works citing Tolmachev's paper in OpenAlex were both earlier records by the author and give no such bound. This is not a claim of priority.

**Method.** For each site set, the sphere is covered by the normal cones $\{x:\langle x,s\rangle\ge\langle x,s'\rangle\ \forall s'\}$, and one shows each cone is nonobtuse. For $E_6^*$ this is checked by computing the extreme rays of the cones exactly. For $m\ge9$ the proof uses symmetry to reduce to three cones and bounds the tail coordinates by an elementary inequality; the half-cube case follows the sign-cone argument of Tolmachev's Lemmas 3.8 and 3.9.

**Verification.** Python 3 standard library, exact integer and rational arithmetic, every result behind an assertion. `sh run_all.sh` runs: `check_e6.py` (Weyl orbits in Dynkin coordinates, symmetry reduction), `replay_e6_dd.py` (independent: $E_6^*$ as a projection of $E_8$, exact double description of all 54 cones), a mutation test (one site deleted, which must produce an obtuse cone), and `replay_roots_dd.py` at $m=9$ (theorem's boundary case), $m=8$ (outside the theorem) and $m=7$ (negative control, an axis cone is obtuse). On an Apple M5 Max the whole run takes about 2.5 minutes on a lightly loaded machine and up to about 16 minutes on a heavily loaded one, from a fresh unzip; logs are in the archive.

**Scope and limits.** The general $m\ge9$ statement is a hand proof, read by one independent referee; the exact replay covers only $m=9$. Specialists have not reviewed the note. No optimality is claimed. The comparison is with the orthant bound and products of Tolmachev's blocks only.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [nonobtuse-spherical-partitions.pdf](nonobtuse-spherical-partitions.pdf) | 79,273 | `8fad3aa8e80dea17f9ee1806c6dae1d6` |
| [nonobtuse-spherical-partitions-v1.zip](nonobtuse-spherical-partitions-v1.zip) | 95,162 | `94e50ebecea3123e7af37fdcfc8f36c9` |

## How to cite

```bibtex
@misc{pullagurla_nonobtuse_spherical_partitions,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Covering spheres by sets with nonnegative inner products: K(6,0) ≤ 54 from E₆*, and K(m,0) ≤ 2ᵐ⁻¹ + 2m² for m ≥ 9},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.24883851},
  url          = {https://doi.org/10.5281/zenodo.24883851}
}
```
