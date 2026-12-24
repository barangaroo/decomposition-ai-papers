# Prior-work search, 15 December 2026

Target: exact counts of fixed minimum-site-perimeter polyhexes and polyominoes for every size, the coincidence of site and edge minimizers on the hexagonal grid, and the growth of the counts at the roots of inflation chains.

## Channels and queries

- arXiv (listing API): "minimal perimeter" with polyomino, polyhex, lattice animals; "site perimeter"; "vertex boundary" with minimal and lattice; "vertex isoperimetric" with triangular.
- OpenAlex: works citing doi:10.37236/10770 and doi:10.1007/s00453-022-01008-9 (the service refused further queries with HTTP 429; Semantic Scholar citation lists were used instead for these and for doi:10.37236/337, doi:10.1016/j.ejc.2006.12.008, doi:10.1016/j.tcs.2008.06.043 and doi:10.37236/10055).
- Crossref: metadata of every cited DOI.
- Zenodo: "minimum perimeter polyomino", "polyhex perimeter", "minimal perimeter lattice animals", "site perimeter", "minimum perimeter polyhex", "inflation chain lattice animals", "polyominoes minimum perimeter count". No record counts minimizers.
- GitHub repositories and code: "minimum perimeter polyomino", "minimal perimeter polyhex", "site perimeter", "inflation chain", "constant isomer", "polyhex minimum perimeter count", "edge-perimeter-polyhex", "minimal-perimeter polyominoes". Relevant hits: jhparkerb/polyplets and deficit-structure-lab/edge-perimeter-polyhex-growth.
- OEIS: "minimum perimeter polyhexes", "minimal site perimeter", the first values of both count sequences (no hit), the two corner series (A053993, A201077).
- Web search for the problem in words.

## Sources read and what they contain

- Barequet and Ben-Shachar, EuroCG 2020 paper 49 (full text): body-and-caps and column counting algorithms for polyhexes; Section 4.3 asks whether a growth constant exists at inflation-chain roots, also for polyominoes.
- Barequet and Ben-Shachar, SoCG 2019 multimedia exposition (full text): Section 3 says the upper envelope of the polyomino counts seems exponential.
- Barequet and Ben-Shachar, Electron. J. Combin. 29(3) P3.45 (arXiv:2205.07025v1, full text): inflation bijection (Theorem 1), roots (Theorem 7), minimum perimeters quoted as Theorems 11 and 20. No counting formula.
- Barequet and Ben-Shachar, Algorithmica 85 (2023): abstract only (closed access).
- Kurz, arXiv:2612.18485v1 (full text of Section II.10): Theorem C counts polyhexes of minimum convex-hull area; in his case (a) these are the uncut minimum-perimeter lattice hexagons; at n = 121 (case (b)) they have perimeter 78 or 80.
- Kurz, arXiv:math/0506428v2: edge-perimeter polyominoes, rectangle with four Ferrers corners; no asymptotics.
- Gupta, Levcovitz, Margolis and Stark, arXiv:2009.12122v1 (introduction and Theorem A): characterisation of all minimal-vertex-boundary sets of Z^2; no counts.
- Gyenge, Nemethi and Szendroi, arXiv:1512.06848v3, Proposition 2.7; Bertsch, Gyenge and Szendroi, arXiv:2310.14361v4, Theorem 4.6 (statement).
- jhparkerb/polyplets, commit 92c508e (2026-11-21), results/perimeter.md and paper/L6-perimeter-gradings.tex (machine-written, marked not verified by a person): measurements on single hulls of the per-corner factors (P(x) on a hexagon; Andrews' phi_2 = A053993 and A201077 at the two square corner types) and of their independence (products C^4, C^2D^2, D^4); for tri6 (polyhexes) a model stated without proof, C(p,i) = sum over hulls of [x^j]P(x)^6, with hulls from a computer search, reproducing 18 measured columns for site perimeter <= 30 (our p <= 27); no proofs, no explicit hull description, no square formula for every n, no asymptotics.
- deficit-structure-lab/edge-perimeter-polyhex-growth: growth of individual edge-perimeter minimizers; no counting.
- Gouyou-Beauchamps and Leroux, arXiv:math/0403168v1: convex polyhexes by area and perimeter (abstract and setup).
- Fulep and Sieben, Electron. J. Combin. 17 (2010) R65: minimum site perimeter of polyhexes.

## Conclusion

No earlier exact formula for the counts at every size, no asymptotic formula, no proof that hexagonal site and edge minimizers coincide, and no answer to the growth question were found. The square-grid characterisation of minimizers (Gupta et al.) and the numerical observations of the corner series (polyplets) are credited in the paper. This is not a claim of priority.
