# An equilateral triangle cannot be divided into five congruent connected open sets (computer-assisted)

Aditya Reddy Pullagurla ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-30 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25775710.svg)](https://doi.org/10.5281/zenodo.25775710)

- **Read:** [equilateral-triangle-five-congruent-connected.pdf](equilateral-triangle-five-congruent-connected.pdf) · [web page](https://decomposition.ai/papers/equilateral-triangle-five-congruent-connected/) · [Zenodo record](https://zenodo.org/records/25775710)
- **Cite:** [doi:10.5281/zenodo.25775710](https://doi.org/10.5281/zenodo.25775710) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Geometry, Lattices and Coverings · Discrete Geometry
- **Keywords:** equilateral triangle, dissection, congruent pieces, connected open sets, monohedral tiling, Patrakeev's problem, computer-assisted proof, exact arithmetic, disk chain lemma

## Abstract

**Theorem 1.** A closed equilateral triangle $T$ is not the union of the closures of five pairwise disjoint, congruent, connected open subsets of the plane. Congruences of both orientations are allowed, and nothing is assumed about the boundaries of the pieces: they may be fractal or of positive area. **Corollary 2:** $T$ is not the union of five congruent closed sets with connected, pairwise disjoint interiors (for example, regions bounded by simple polygons). This answers Problem 2 of M. A. Patrakeev (Amer. Math. Monthly 124 (2017), p. 547) in the negative for connected open pieces. The proof is computer-assisted. Preprint, not peer reviewed.

**Background.** Patrakeev gave a dissection of $T$ into five congruent open sets whose pieces are disconnected, and asked whether connected pieces are possible. The atlas of congruent polygon dissections maintained by dtq1997 on GitHub lists this question as open. Its exact reconstruction of Patrakeev's example is used here as a control. Our corner argument adapts a ray-marking argument of yingqi-z20 (GitHub), which credits the corner-marking idea to dtq1997, from polygons to arbitrary open sets. The displacement bound uses the translation case of the disk chain lemma that M. Bonino's notes attribute to Franks; we prove that case directly. We found no earlier proof or disproof of the connected question (arXiv, OpenAlex including works citing Patrakeev's paper, Crossref, zbMATH Open, Zenodo, DataCite, Hexagon, GitHub; searched 29–30 December 2026). This is not a claim of priority.

**Method.** A topological argument about the pieces at the three corners reduces every hypothetical dissection to four families of placements of three corner pieces, with the other two pieces arbitrary. A limiting measure on the prototype, dominated by area, gives centroid bounds. It also gives a lower bound on the displacement between two pieces related by a translation or rotation. Each family is excluded over its whole continuous parameter space by finite certificates. These are trees of polytope subdivisions in the translation parameters and interval subdivisions in the angles, whose leaves carry strict local contradictions. At fixed angles every test is affine in the parameters, so vertex checks suffice, with a uniform remainder for the angular error. Near configurations of five triangle symmetries a rescaling argument replaces the absolute error bound.

**Verification.** The certificates have 124,646,360 terminal nodes in the four families, plus 524,967 in the two small-turn lemmas. Every certificate is checked by two independently written programs in exact integer arithmetic. Each run must read exactly the prescribed list of roots, and the two programs must report identical counts that match the manifest. Further programs check sample paths over whole angular intervals with integer polynomials, the discarded half-spaces of every one-sided cut, the coefficients of every point test, the angle hypotheses, and the small-turn rule. A stress file runs 15 mutation controls and checks that every Python driver refuses `-O`. The complete check took 2.6 hours on 12 cores of an Apple M5 Max (9.1 hours of summed job time). The archive contains its logs from a fresh unpacking. The programs do not check the topological and measure-theoretic arguments.

**Scope and limits.** Closed connected pieces whose interiors are disconnected, being joined only at points, are not covered, and neither is Patrakeev's Problem 3. The written arguments were checked by the author and by independent AI referees (Claude); the long proofs (Lemma 8, Proposition 9, Theorem 14, Lemmas 15–20) were each followed line by line by a referee asked to check only that part. They have not been peer reviewed or formalised in a proof assistant. The cached certificate streams are identified by SHA-256 digests. Regenerating them from their plans uses floating point and may give different streams on other platforms, which must then be checked in full. The GitHub sources are unrefereed and are cited at fixed commits. For Franks's lemma we rely on Bonino's notes.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [equilateral-triangle-five-congruent-connected.pdf](equilateral-triangle-five-congruent-connected.pdf) | 303,578 | `160b7d9619661a33c74a423f6a009220` |
| [equilateral-triangle-five-congruent-connected.zip](https://github.com/barangaroo/decomposition-ai-papers/releases/download/zenodo-25775710/equilateral-triangle-five-congruent-connected.zip) (GitHub release asset, as the file is over GitHub's 100 MB limit for repository files; also on [Zenodo](https://zenodo.org/records/25775710/files/equilateral-triangle-five-congruent-connected.zip?download=1); unpacked below) | 1,889,464,646 | `bd974f3254e9a21ca54d3502b47dc65e` |

## How to cite

```bibtex
@misc{pullagurla_equilateral_triangle_five_congruent_connected,
  author       = {Pullagurla, Aditya Reddy},
  title        = {An equilateral triangle cannot be divided into five congruent connected open sets (computer-assisted)},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.25775710},
  url          = {https://doi.org/10.5281/zenodo.25775710}
}
```
