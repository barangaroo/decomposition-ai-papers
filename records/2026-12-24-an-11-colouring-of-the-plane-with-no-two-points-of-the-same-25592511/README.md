# An 11-colouring of the plane with no two points of the same colour at distance between 1 and 1.73724

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-24 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25592511.svg)](https://doi.org/10.5281/zenodo.25592511)

- **Read:** [plane-11-colouring-interval.pdf](plane-11-colouring-interval.pdf) · [web page](https://decomposition.ai/papers/plane-11-colouring-interval/) · [Zenodo record](https://zenodo.org/records/25592511)
- **Cite:** [doi:10.5281/zenodo.25592511](https://doi.org/10.5281/zenodo.25592511) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Geometry, Lattices and Coverings · Forbidden Intervals
- **Keywords:** chromatic number of the plane, forbidden distance interval, Hadwiger-Nelson problem, plane colouring, Voronoi tiling, computer-assisted proof, exact rational arithmetic

## Abstract

A $k$-colouring of the plane avoids the interval $[1,d]$ if no two points of the same colour are at a distance in $[1,d]$. For $11$ colours, the largest $d$ in the table of J. Parts (arXiv:2303.14722, Table 1) is $\sqrt3\approx1.732051$, the value of a $9$-colouring, and Parts names breaking the threshold $\sqrt3$ for $10$ and $11$ colours as the most obvious goal (Sections 6 and 7 there). We give an explicit periodic $11$-colouring of the plane in which no two points of the same colour are at a distance in $[1,\,1.73724]$; more precisely, scaled suitably, it avoids $[1,d]$ for every $d<d_0\approx1.7372419$, where $d_0^2\approx3.0180094563$ is an exact rational number. This answers the $11$-colour part of Parts's question; the $10$-colour case remains open. Preprint, not peer reviewed.

**Construction.** Each colour class is a lattice of translates of one convex polygon. The eleven polygons (eight hexagons, two pentagons and one octagon) are the Voronoi cells of eleven points with rational coordinates in a rational period lattice; all coordinates have denominator $10^6$. If $D$ is the largest cell diameter and $\delta$ the smallest distance between two different cells of the same colour, scaling gives a colouring avoiding $[1,d]$ for every $d<\delta/D$.

**Verification.** The proof is computer-assisted. Three separately written programs compute the cells, $D^2$, $\delta^2$ and $d_0^2=\delta^2/D^2$ in exact rational arithmetic, with different algorithms (half-plane clipping, empty circumcircles, vertex enumeration with Minkowski differences), and agree on the exact fraction. A stress test checks known square-grid cases, invariance under change of basis, translation and scaling, rejection of eleven mutated inputs, and a sampling check from the definition. Python 3, standard library only; on the development machine the three checkers take about 1.2, 17 and 1.2 seconds and the stress test about 80 seconds.

**Background.** The values $\sqrt3$ for $10$ and $11$ colours, and the thresholds above which $10$ and $11$ colours are known not to suffice ($1.858032$ and $1.941451$), are from Table 1 of Parts (arXiv:2303.14722; Geombinatorics 32(4), 2023). Chybowska-Sokół, Junosza-Szaniawski and Węsek (arXiv:2201.04499; Discrete Mathematics 346, 2023) also note that no such colouring with $b>\sqrt3$ was known. The $9$-colouring by regular hexagons giving $\sqrt3$ is credited to L. L. Ivanov (2007) by Chybowska-Sokół et al.; in the search of de Grey and Parts (arXiv:2206.12635), which they describe as not exhaustive, the best tiling by congruent hexagons with congruent colour classes gives $1.674155$ with $11$ colours, and Parts's own search with one fixed tile shape per colour, the class our colouring belongs to, found nothing better than $\sqrt3$ for $10$ and $11$ colours. We found no earlier $11$-colouring beating $\sqrt3$ (arXiv, OpenAlex with citing works, a theorem-statement index, zbMATH Open, Zenodo, GitHub, the Hexagon repository and the web; searched 24 December 2026); one citing work, a 2024 survey book by A. Soifer, could not be checked. This is not a claim of priority. We do not claim that $1.73724$ is close to optimal.

**Contents.** Paper (PDF and Markdown source, with Figure 1 drawn from the certificate), the certificate, the three exact checkers, the stress test, replay logs from a fresh unzip, the dated search log and checksums. Text and code were produced with substantial help from AI systems; the author directed the work.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [plane-11-colouring-interval.pdf](plane-11-colouring-interval.pdf) | 82,530 | `8a632c8c5d97deebc0b68c2ed67ec8c9` |
| [plane-11-colouring-interval.zip](plane-11-colouring-interval.zip) | 118,256 | `c87ec3526c80a35036f5d2835fc0b808` |

## How to cite

```bibtex
@misc{pullagurla_plane_11_colouring_interval,
  author       = {Pullagurla, Aditya Reddy},
  title        = {An 11-colouring of the plane with no two points of the same colour at distance between 1 and 1.73724},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.25592511},
  url          = {https://doi.org/10.5281/zenodo.25592511}
}
```
