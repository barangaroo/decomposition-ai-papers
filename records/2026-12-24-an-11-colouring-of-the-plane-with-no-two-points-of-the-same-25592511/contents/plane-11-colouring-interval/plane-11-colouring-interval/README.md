# An 11-colouring of the plane with no two points of the same colour at distance between 1 and 1.73724

Aditya Reddy Pullagurla (decomposition.ai), 24 December 2026. DOI 10.5281/zenodo.25592511. Preprint, not peer reviewed.

## What this archive contains

A k-colouring of the plane avoids the interval [1, d] if no two points of the same colour are at a distance in [1, d]. For 11 colours the largest d in the table of J. Parts (arXiv:2303.14722, Table 1) is √3 ≈ 1.732051, the value of a 9-colouring, and Parts names breaking the threshold √3 for 10 and 11 colours as the most obvious goal (Sections 6 and 7 there). The paper proves:

- **Theorem 1.** There is an 11-colouring of the plane avoiding [1, 1.73724]; more precisely, scaled suitably, it avoids [1, d] for every d < d₀ ≈ 1.7372419, where d₀² ≈ 3.0180094563 is an exact rational number.
- **Lemma 2.** A periodic colouring by Voronoi cells with largest cell diameter D and smallest distance δ between different cells of one colour avoids [1, d] after scaling, for every d < δ/D.
- **Computational result 3.** For the certificate in `verify/k11_colouring.json`: the cells, D² ≈ 1.0000015754, δ² ≈ 3.0180142109 and d₀² = δ²/D², computed exactly.

Each colour class of the colouring is a lattice of translates of one convex polygon (eight hexagons, two pentagons and one octagon per period). The 10-colour case is not treated and remains open as far as we know.

| Path | Content |
|---|---|
| `paper/` | Markdown source and PDF of the paper; `paper/figures/` holds the script that draws Figure 1 from the certificate and its TikZ output. |
| `verify/k11_colouring.json` | The certificate: period vectors, 11 sites in fractional coordinates (denominator 10⁶) and their colours. |
| `verify/check_halfplane.py` | Exact check A: cells by half-plane clipping, vertex-to-edge distances. |
| `verify/check_delaunay.py` | Exact check B: cells from empty circumcircles, edge-to-edge distances. |
| `verify/check_minkowski.py` | Exact check C: cells by vertex enumeration, distances via Minkowski differences. |
| `verify/stress.py` | Agreement of A, B, C; known square-grid cases; invariances; eleven mutated inputs that must be rejected; a sampling check from the definition; refusal of `python -O`. |
| `logs/` | Replay logs from a fresh unzip, with the exact fractions. |
| `SEARCH_LOG_2026-12-24.md` | Dated search for earlier work. |
| `SHA256SUMS`, `LICENSE` | Checksums; licences (MIT for code, CC BY 4.0 for text). |

## How to verify

Needs Python 3 (standard library only). Do not pass `-O` to Python.

```bash
shasum -a 256 -c SHA256SUMS
cd verify
python3 check_halfplane.py
python3 check_delaunay.py
python3 check_minkowski.py
python3 stress.py
```

On the development machine these take about 1.2, 17, 1.2 and 80 seconds. Their last lines, printed only after all assertions hold, are

```
check_halfplane: d*^2 ~ 3.018009456270 > 3.0180028176; d* ~ 1.737241911; PASS
check_delaunay: d*^2 ~ 3.018009456270 > 3.0180028176; d* ~ 1.737241911; PASS
check_minkowski: d*^2 ~ 3.018009456270 > 3.0180028176; d* ~ 1.737241911; PASS
stress: all checks passed (41 assertion groups)
```

Each checker also accepts another certificate file and another claimed bound: `python3 check_minkowski.py FILE.json BOUND`.

## What is not checked by code

Lemma 2 and the soundness arguments for the three checkers (Section 4 of the paper) are proved in the paper. The values quoted from Parts (arXiv:2303.14722), Chybowska-Sokół, Junosza-Szaniawski and Węsek (arXiv:2201.04499) and de Grey and Parts (arXiv:2206.12635) are read from those papers; Ivanov (2007) is cited as credited by Chybowska-Sokół et al. The figure script uses floating point for drawing only.
