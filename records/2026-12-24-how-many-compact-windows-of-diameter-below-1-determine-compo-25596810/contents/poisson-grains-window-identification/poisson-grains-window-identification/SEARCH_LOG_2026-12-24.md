# Prior-work search log, 16 and 24 December 2026

## Questions searched

What the exact joint laws of a stationary Poisson union of convex grains in a bounded number k of small windows determine: the least k for which component density, or the model parameters, are determined when grain diameters are at most one; which functions of the vector of mean Betti numbers per volume are determined without a size bound; and how the answer depends on boundary regularity (quasianalytic classes against classes with compactly supported bumps).

## Channels and queries

Automated sweep, 24 December 2026: arXiv, OpenAlex (with Semantic Scholar and Crossref fallbacks), a theorem-statement index (TheoremSearch), zbMATH Open, Zenodo (records and DataCite), GitHub repositories and forks, GitHub code and Markdown files, and a local index of public Lean and LaTeX repositories. Queries in words:

* Boolean model identifiability from observation windows
* Poisson union convex grains Borsuk number windows
* Boolean model Betti numbers locally determined Euler characteristic density
* number of windows needed to identify connectivity of random set
* germ-grain model typical grain determined by capacity functional on small sets
* Boolean model component density not determined by local statistics
* quasianalytic convex grains Boolean model reconstruction from one window
* Borsuk partition covering boundary of convex body by sets of smaller diameter

Citing works and later works of the first author were requested for Hug, Last and Weil (arXiv:2308.05861), Pabst (arXiv:2506.13429) and Skolnick and Torquato (arXiv:2107.12856).

Hand searches, 24 December 2026:

* arXiv API, abstract searches: "Boolean model" with identifiability or identifiable; "Boolean model" with Borsuk; "Boolean model" with Betti; "germ-grain" with identifiability; "Euler characteristic" with "locally determined"; "Boolean model" with "connected components" and density; "random closed set" with "determined by" and window; Borsuk with random; quasianalytic with "convex body".
* Zenodo record search by relevance: Borsuk Boolean model windows; Boolean model identifiability windows Betti; Poisson grains component density windows; smaller windows identify component density.
* GitHub code search and repository search: "Boolean model" "Borsuk number"; "Borsuk number" windows identify component density; "Poisson union" "Borsuk"; "component density" "Euler density" identifiable; and "Borsuk number" alone (which returns problem lists and formal statements of the geometric problem only).
* Web search: identifiability of Boolean models from bounded windows; Borsuk number and germ-grain identifiability; Betti numbers of Boolean models not determined by finite-dimensional laws; degeneracy of n-point correlation functions for connectivity; Euler characteristic as the only locally determined statistic of random closed sets; 2026 preprints on Boolean-model inverse problems.

Search of 16 December 2026 (summary): arXiv, OpenAlex with author and citer queries, Zenodo via DataCite, GitHub repositories, forks, code, and open and closed formal-conjectures pull requests and issues, and the web, with queries on local information and Euler characteristic for Boolean models, indistinguishable random media, locally determined homotopy invariants, the typical grain and the capacity functional, restricted observation windows, Denjoy–Carleman classes and random shapes, and Borsuk partitions with window coverings; OpenCitations citers of Kahn and Kalai.

## Relevant sources found, with verdicts

* Last and Penrose, *Lectures on the Poisson Process* (version of 21 August 2017), Theorem 17.10; Hug, Last and Weil, *Boolean models*, arXiv:2308.05861v1, (2.3). Recovery of intensity and grain law from void probabilities of all compact sets. Antecedent of the inversion used in Section 4.1; no restriction to k windows.
* Skolnick and Torquato, arXiv:2107.12856v2; Jiao, Stillinger and Torquato on ambiguity of pair statistics (arXiv:1007.1374, found by web search). Different structures with the same two-point data. Different observation (two-point functions only).
* Benjamini, Gurel-Gurevich and Peled, arXiv:1201.3261v1, Theorem 19. k-wise independent site processes with different percolation. Related parity mechanism on a lattice; not the Poisson grain setting and not component density per volume.
* Levitt (1992), Forman (2000), and a 2014 arXiv note on locally determined functions of simplicial complexes. Uniqueness of Euler characteristic among local sums. Different hypothesis (a formula summing local terms), not identification from laws.
* Pabst, arXiv:2506.13429v2; Lachièze-Rey on bicovariograms and Euler characteristic (arXiv:1510.00501); Rataj on mean Euler characteristic of stationary random closed sets; Schmidt and Spodarev on local connectivity numbers. Estimation and limit theory for Euler characteristic and Betti numbers. Not the identification question.
* Márquez and Silva-Toro, Zenodo 10.5281/zenodo.22884521 (22 September 2026), and two related Zenodo records by the same authors (10.5281/zenodo.22884693, 10.5281/zenodo.24965377). Boolean random closed sets when part of the configuration is hidden before observation. Different question (hidden truncation of the observed configuration, not a bound on the number of windows).
* Gracar, Korfhage and Mörters (2026), robustness in the Poisson Boolean model with convex grains; Gouéré and Labéy (2023), percolation with convex grains in high dimension; Thäle (2026), visible rays. Percolation and visibility. Not identification.
* Kahn and Kalai (1993); Zong, arXiv:2001.03720v1; Chalmers, arXiv:2611.17375v1; Tolmachev, arXiv:2611.16775v1; Xiang, Zenodo 10.5281/zenodo.25246007 (five-part partitions in four dimensions at small and large circumradius). Geometric Borsuk partition literature. The paper uses the Borsuk number and does not claim any new geometric bound.
* Lv, Wu and Yuan, *Covering the boundary of a convex body with its smaller homothetic copies*, Discrete Mathematics 342(2), 393–404 (2019), doi:10.1016/j.disc.2018.10.020. Bibliographic record read; the full text was not available to us. By its title and record it concerns covers of the boundary by homothetic copies of the body with ratio below one (a Hadwiger-type covering number), not partitions into sets of smaller diameter. Not cited; the paper states that its boundary-to-partition reduction in Corollary 2 is elementary and makes no claim that it is new.
* Hug, Last and Weil, arXiv:2308.05861v1, Theorem 3.2 and Corollary 3.26 (mean values of additive functionals in a window; Miles' formulas). Cited for the classical locality of the Euler-characteristic density. Hörrmann and Svane, arXiv:1511.00820v1: local digital estimators of specific intrinsic volumes of Boolean models (for the Euler characteristic, when the grains are balls). Cited as related work; not the identification question.
* Rainer, arXiv:2107.01061v2. Denjoy–Carleman theorem used in Section 4.2.

No source found states the boundary criterion of Theorem 1, the equality of the least window number with the Borsuk number (Corollary 2), or the classification of identifiable functions of Betti densities (Theorem 3).

## Failed or incomplete channels

* 24 December, OpenAlex: HTTP 429 (rate limit) for the queries on Betti numbers and Euler characteristic and on component density; the Semantic Scholar and Crossref fallbacks also returned HTTP 429. The citer lists for arXiv:2308.05861 and arXiv:2506.13429 returned unrelated records from the fallback; a direct Semantic Scholar request for the citers of arXiv:2308.05861 returned HTTP 429. The one Semantic Scholar citer of arXiv:2506.13429 is a 2026 paper on eigenvalue statistics of random spatial networks, unrelated.
* 24 December, arXiv API (automated sweep): HTTP 429 for three queries (component density, quasianalytic reconstruction, Borsuk boundary covering); the hand searches above repeated the corresponding abstract searches successfully.
* 24 December, zbMATH Open: HTTP 502 for two queries. Zenodo: one query timed out; hand searches covered Zenodo by relevance.
* 16 December: the final Borsuk search reached the OpenAlex daily limit after the Chalmers citation query; citer searches on Tolmachev, Zong and Kahn and Kalai were incomplete in that index.

These searches are title and abstract screens with selected readings. They do not establish priority, and no priority is claimed.
