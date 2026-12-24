# Prior-work search log (2026-12-23)

This is the dated search behind the paper's search statement. It lists the channels, the queries, the hits that bear on the results and what we concluded from each. It is not a claim of priority.

## Channels

- arXiv full-text search; OpenAlex, with Semantic Scholar and Crossref as fallbacks when the OpenAlex budget was exhausted; works citing the key papers; later works of their first authors.
- TheoremSearch (statement search over arXiv theorem statements).
- zbMATH Open. Two queries failed with "HTTP 502 Proxy Error" ("translation limits of spiral point sets n^s exp(2 pi i n alpha)" and "F(3)+F(3) sums of continued fractions gaps"); the other queries returned results.
- Zenodo (records API and DataCite).
- GitHub: repositories and forks, code search, issues and pull requests; also by hand for "Chabauty", "Fermat spiral", "Chabauty limits spiral", "Tevet Fermat spiral".
- Web search, by hand.

## Queries

By label and in words: "Chabauty limits of Fermat spirals"; "translation limits of spiral point sets n^s exp(2 pi i n alpha)"; "Fermat spiral phyllotaxis local lattice"; "Vogel spiral golden angle local lattice structure"; "spiral Delone sets"; "Archimedean spiral lattice radial exponent"; "power spiral lattices grain boundaries"; "phyllotaxis spiral diffraction quasicrystal"; "badly approximable continued fraction realizes every lattice"; "realize every lattice by a badly approximable spiral bounded partial quotients"; "sum of two continued fraction Cantor sets partial quotients at most 3"; "F(3)+F(3) sums of continued fractions gaps"; and by hand the names Akiyama, Marklof, Yudin, Baake and Grimm, Sadoc, Rivier and Charvolin, Dettmann and Georgiou, Hlavka, Astels, Cusick, Diviš, Freiman.

Citers and later works were collected for: Tevet, Chabauty limits of Fermat spirals (arXiv:2506.22863 and doi:10.2140/cnt.2025.14.239); Bacher, On geodesics of phyllotaxis (arXiv:1301.7568); Sushida and Yamagishi, Grain boundaries in parabolic spiral lattices (arXiv:2612.03388); Akiyama, Spiral Delone sets and three distance theorem (arXiv:1904.10815); Kleinbock and Rao (arXiv:2210.09299); Shulga (arXiv:2411.17379); Diviš (doi:10.4064/aa-22-2-157-173).

## Relevant hits and verdicts

| Source | What it contains | Bearing on this paper |
|---|---|---|
| Tevet, arXiv:2506.22863v2 (CNT 2025) | Nonempty translation limits of the square-root spiral are translates of closed subgroups (Thm 1); for badly approximable turns, an explicit list of the lattice limits (Thm 2); for rational turns, the empty set and lines (stated without proof, p. 2); three open questions (p. 12) | The lattice list for badly approximable turns and the rational case at s = 1/2 are known and credited. The paper answers the questions on other irrational turns and on covolume, and gives a quantitative form of the realization question. |
| Bacher, arXiv:1301.7568v2 | Local affine-lattice model near each point, up to similarity (Thm 1.1); explicit linearization (Prop 4.1, Cor 4.2), area π (Rem 4.3); bounded digits equivalent to uniform discreteness (Prop 7.1, proof left to the reader) | The chart lemma is this linearization in other coordinates; credited. Excluding stacks is a short consequence once the area is fixed; the paper says so. |
| Akiyama, arXiv:1904.10815v2 (Nonlinearity 2020); Akiyama, "Delone sets on spirals" (MATRIX Annals 2021) | The square-root spiral is Delone iff the turn is badly approximable | Background; no translation limits. |
| Yamagishi, arXiv:2012.07282v1 | Delone properties of n^α e(nθ) in a relative (rescaled) metric | Different question (rescaled metric); credited. |
| Yamagishi, Sushida and Sadoc, arXiv:2006.14723 | Asymptotics of Voronoi cell areas of power spirals for badly approximable turns | Different question (cell areas). |
| Sushida and Yamagishi, arXiv:2612.03388v1 | Voronoi grain boundaries of power spirals (Richards formula); shape limits of Delaunay quadrilaterals | Different question; cites Tevet; no translation-limit classification. |
| Marklof, arXiv:2003.08319 | Delone property of √n e(α√n) | Different point set. |
| Dettmann and Georgiou, "Sunflower hard disk graphs" (2023, Bristol preprint) | Far from the origin the golden-angle sunflower is close to log-periodically varying lattices; graph properties | Golden angle only; no classification. |
| Sadoc, Rivier and Charvolin, arXiv:1201.1432 (Acta Cryst. A 2012); Charvolin and Sadoc on collagen | Physical phyllotactic packing, grain boundaries, diffraction models | Different question. |
| Baake and Grimm, aperiodic order | No statement about translation limits of n^s e(nα) was found by the searches; the monograph itself was not read | None found. |
| Kleinbock and Rao, arXiv:2210.09299v2 | A lattice with bounded two-sided orbit lies in the forward orbit closure of Λ_α for a dimension-one set of badly approximable α (Thm 1.3, Prop 2.4) | The single-lattice realization can be deduced from this; credited. |
| Einsiedler, Kleinbock and Rao, arXiv:2511.16095v2 | Bounded orbits whose closure contains a given compact invariant set (Thm 1.4) | Closely related to the collection statement, for general points rather than the one-parameter family; credited. |
| Astels, Ph.D. thesis, Waterloo 1999 (hdl:10012/351), read | Thm 1.0.8: products of numbers with digits ≤ m and ≤ n fill two rays (m ≥ 3, n ≥ 4); Thm 1.0.11: a complete description of Z + K₃ + K₃, as a union of explicit intervals and a set of points coded by the blocks 3 and 13; reports that Freiman (1973) claimed the interval part and Schecker (1977) proved that K₃ + K₃ contains an interval | A description of K₃ + K₃ that we had derived by the same interval method is Astels's theorem; it is therefore not included in this paper. The shifted-product lemma is in the circle of Astels's criteria; credited. |
| Gayfulin and Pitcyn, arXiv:2601.10051 | Quotes the interval [0.62202, 1.52752] ⊂ K₃ + K₃ (Freiman; Astels) | Led to the thesis above. |
| Shulga, arXiv:2411.17379v2 | Survey of sums of continued-fraction Cantor sets (Hall, Cusick, Diviš, Hlavka, Astels) | Background. |
| Diviš, Acta Arith. 22 (1973) | K₃ + K₃ contains no interval of length one; an explicit gap | Background only (the sum result is not in this paper). |
| GitHub (repositories, code, issues, pull requests) | No repository or code on translation limits of spirals or on digit ceilings for lattices was found | None found. |
| Zenodo | No record on these questions was found | None found. |

## Sources that could not be read

- Hlavka, Trans. Amer. Math. Soc. 211 (1975), and Astels's papers in Trans. Amer. Math. Soc. (1999/2000), Proc. Amer. Math. Soc. (2001) and J. Number Theory (2001): the publishers' sites refused automated access. Astels's thesis, which has the same title as the 2000 paper, was read. A reproduction of the abstract of the 2001 J. Number Theory paper found by web search concerns sums of F(5) or F(6) with F(2), not F(3) + F(3).
- Hall (Ann. of Math. 1947): not read; cited as described by Astels.

## Conclusion

We found no earlier statement of: the list of translation limits of the square-root spiral for irrational turns that are not badly approximable (including the exclusion of stacks of lines and the covolume π of the lattice limits for all irrational turns); the list for growth rates s ≠ 1/2; the exact accessible region for ceilings D ≥ 4; or the one-turn threshold δ⁴ ≥ 4/(D² + 4D − 1) for D ≥ 3. This is not a claim of priority.
