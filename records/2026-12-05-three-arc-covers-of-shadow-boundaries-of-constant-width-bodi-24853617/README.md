# Three-arc covers of shadow boundaries of constant-width bodies in three dimensions

**DOI:** [10.5281/zenodo.24853617](https://doi.org/10.5281/zenodo.24853617)  
**Zenodo record:** https://zenodo.org/records/24853617  
**Authors:** Pullagurla, Aditya Reddy  
**Published:** 2026-12-05  
**Version:** v1  
**License:** cc-by-4.0

The Zenodo record is the version of record; cite the DOI. Files here are byte-identical copies (MD5 checked against Zenodo).

## Files

- [shadow-boundaries.pdf](shadow-boundaries.pdf) (77,875 bytes, md5 `483fa3eea9645e26277bb9d4904f0960`)
- [shadow-boundaries.zip](shadow-boundaries.zip) (90,930 bytes, md5 `5cd868bac598474c72a9732ce63f923b`)

## Description

We prove that for every convex body $K\subset\mathbb{R}^3$ of constant width and every viewing direction $u$, the shadow boundary of $K$ in direction $u$ can be covered by three closed arcs of diameter smaller than the width of $K$, except when $K$ contains a regular tetrahedron of full diameter and $u$ is parallel to the line joining the midpoints of two opposite edges. In that exceptional case four pieces are necessary and sufficient. So the Borsuk number of the shadow boundary is $3$, or $4$ in the exceptional case. This is a preprint that has not been peer reviewed.
Background. G. López-Campos and D. Oliveros (On the Borsuk number of shadow boundaries, arXiv:2612.00866v1, Theorem 1) proved this criterion for smooth bodies of constant width, bodies of revolution and bodies contained in a Reuleaux polyhedron, and stated it for all bodies of constant width as Conjecture 1 in Section 6. Searches of arXiv and Zenodo on 5 December 2026, and of OpenAlex (including works citing that preprint) and the web on 4 December 2026, found no other proof of the general case. The conjecture was posted on 1 December 2026, so this is not a claim of priority.
Method. The proof is by hand. Unit-distance pairs on the shadow are represented by signed chords in the disk of horizontal normals, and we show that these chords do not cross. A three-point piercing argument for circular-arc families, together with a compactness step that handles corners of the projection and infinite families of diameters, reduces any failure of a three-arc cover to finite families of $4$, $7$ or $10$ arcs. Each of these is excluded: four arcs by projected chord lengths, seven by circular order, and ten by also using equal heights at antipodal support normals. The upper bound of four in the exceptional case uses the classical three-dimensional Borsuk theorem.
Verification. The archive contains the paper (PDF and LaTeX source) and two independently written programs, one in C++ and one in Python, both using only the standard library. They enumerate every cyclic order of arc endpoints and antipodes, ties included, for the seven-arc case and the ten-arc case. They are optional cross-checks and not part of the proof. Both reproduce $282772$ orders with no survivor for seven arcs, and $3363$ orders with one noncrossing order and no survivor of the height conditions for ten arcs. Both exit with an error if a count differs. Run from checks/: c++ -std=c++17 -O3 order_kernel.cpp -o order_kernel && ./order_kernel && ./order_kernel 10 3 all and python3 replay_order.py. The Python run takes about 2 s on an Apple M5 Max. Both were rerun from a fresh unzip of this archive.
Scope and limits. The result concerns shadow boundaries of bodies of constant width in dimension three only. The proof was checked by AI-assisted internal reviews. Specialists in convex geometry have not yet reviewed it.
