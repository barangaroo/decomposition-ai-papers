# Prior-work sweep: real-rational-universal-tensor-squares

Date: 2026-12-14. Tool: automated multi-database literature search script supplemented by direct API and web queries on 2026-12-14 across arXiv, OpenAlex, Semantic Scholar, Crossref, Zenodo (DataCite and Zenodo REST API), Palomar Registry, Hexagon Math, GitHub, and web search.

> **Reproducibility note (external live API queries):** This document records both the automated multi-database search pass and live online API and web supplements executed on **2026-12-14** to close channels where OpenAlex (`api.openalex.org`) and arXiv (`export.arxiv.org`) returned HTTP 429 rate-limit responses or an unlinked-author `AttributeError`. Because live remote APIs evolve over time and raw JSON payloads are not archived offline, the live online query counts and results below were **externally checked on 2026-12-14** rather than offline-reproducible from this archive; exact query terms and endpoints are recorded so any reader can re-query them directly.

---

## 1. Automated Multi-Database Search Pass (2026-12-14)

- **Queries:** `'universal tensor square'`, `'Steinberg square'`, `'tensor square finite simple group'`, `'real irreducible representation tensor square'`, `'rational representation tensor square'`, `'Schur index finite simple group'`, `'Schur index sporadic'`, `'PSU unitary tensor square'`.
- **Sources queried for citers and author follow-up:** `10.1112/plms/pds062`, `arXiv:1209.1768`, `arXiv:2609.17319`, `arXiv:2612.02906`.
- **Raw hits:** 138 (arXiv phrase queries + Zenodo via DataCite).
- **Channels that errored during the automated pass (closed via manual follow-up in Sections 2--6 below):**
  - OpenAlex `/works` endpoint returned `HTTP 429: Too Many Requests` (`Insufficient budget` on shared-IP keyless quota) on all 8 keyword searches and all 4 citer lists.
  - OpenAlex `Later works of first author` returned `AttributeError: 'NoneType' object has no attribute 'rsplit'` on `10.1112/plms/pds062` / `arXiv:1209.1768` (OpenAlex work `W1986361427` stores `author.id = null` for first author Gerhard Heide) and `HTTP 429` on `arXiv:2609.17319` and `arXiv:2612.02906`.
  - arXiv `export.arxiv.org/api/query` succeeded on the first 5 phrase queries (returning `arXiv:1209.1768v1` Heide--Saxl--Tiep--Zalesski 2013 and `arXiv:1812.06711v1` Paul Sobaje 2018 on modular tilting modules, plus 0 hits on the other 4) and returned `HTTP 429` on the last 3 phrase queries.

### Relevant automated hits inspected
1. **`arXiv:1209.1768v1` / `doi:10.1112/plms/pds062`** (G. Heide, J. Saxl, P. H. Tiep, A. E. Zalesski, *Conjugacy action, induced representations and the Steinberg square for simple groups of Lie type*, Proc. London Math. Soc. 106 (2013), 908--930): read in full (LaTeX source and 24-page PDF of `1209.1768v1`). Treats complex characters ($\mathbb{C}$) only; proves Theorem 1.2 (Steinberg square universality outside $\mathrm{PSU}_m(q)$ with $m \ge 3$ and $\gcd(m, 2(q+1)) = 1$) and Lemma 5.3 (complex non-existence in the exceptional unitary family). Does not study tensor-square universality over $\mathbb{R}$ or $\mathbb{Q}$ or Schur indices $m_{\mathbb{Q}}(\chi) = 1$.
2. **`arXiv:1812.06711v1`** (P. Sobaje, *Steinberg squares and tensor products of tilting modules with simple modules*, 2018): defining-characteristic algebraic-group tilting modules, unrelated.
3. **`doi:10.5281/zenodo.25149199`** (concept DOI `10.5281/zenodo.25149198`, A. R. Pullagurla, *Universal Tensor Squares for All Alternating Groups $A_n$ ($n \ge 5$), with a Re-Verification of the Sporadic Simple Groups*, 2026-12-13): our own prior release proving the complex alternating-group theorem (Theorem 1), re-verifying E. O'Brien's complex sporadic check [HSTZ13, Remark 1.3(3)] together with the Tits-group case ${}^2F_4(2)'$ [HSTZ13, Remark 1.3(1)] (Computational result 3), and recording the complex simple-group corollary (Corollary 2). Does not eliminate the $\mathrm{PSU}_m(q)$ exception over $\mathbb{R}$ or $\mathbb{Q}$ and does not certify rational Schur indices $m_{\mathbb{Q}}(\chi) = 1$ for sporadic groups, ${}^2F_4(2)'$, or groups of Lie type.
4. **`doi:10.5281/zenodo.25021519`** (T. Correia, *The first-row criterion for full support and Steinberg vanishing in unipotent tensor squares of finite general linear groups*, 2026-12-09): proves Letellier--Nam's conjecture on unipotent tensor squares of $\mathrm{GL}_n(q)$ over $\mathbb{C}$; unrelated to $\mathbb{R}$/$\mathbb{Q}$ tensor squares or $\mathrm{PSU}_m(q)$.

---

## 2. Citation Graph Audit of Heide--Saxl--Tiep--Zalesski (2013) (`10.1112/plms/pds062` / `W1986361427`)

Because OpenAlex's keyless endpoint returned HTTP 429 on 2026-12-14, we audited the full citation graph via **Semantic Scholar Graph API** live on **2026-12-14** (`GET /graph/v1/paper/DOI:10.1112/plms/pds062/citations?limit=100`, returning **all 53 citations** spanning 2010--2027), cross-checked against OpenAlex work `W1986361427` (confirmed live on 2026-12-14 to still have `cited_by_count = 55`, unchanged from our 2026-12-13 audit of its 50 newest unique citers in `doi:10.5281/zenodo.25149199`).

All recent and relevant citers of HSTZ (2013) were inspected:
- **2026--2027 (9 works):** Cossey--Navarro--Tiep (`10.1016/j.jalgebra.2026.11.018`, height zero characters); Z. Slonim (`arXiv:2612.02906v2`, *The Saxl conjecture*, exposition of OpenAI's $S_{N_m}$ proof and Conjecture 9.1 on $A_{N_m}$ over $\mathbb{C}$); C. A. Schroeder (`arXiv:2609.26464v2`, class functions / Robinson's conjecture); N. Monteiro & A. Stasinski (`arXiv:2609.17319v1`, *A tensor square theorem for characters of $\mathrm{GL}_n(q)$*, complex characters trivial on the centre); Dolfi--Tiep--Zeng (`arXiv:2607.01706v1`, $p$-rational character degrees); Dietzel--Roelants (`arXiv:2605.30408v1`, Killing forms on real conjugacy classes); G. Nam (`arXiv:2605.26963v3`, quasi-parabolic $G$-bundles); Monteiro--Stasinski (`10.1016/j.jpaa.2026.108263`, conjugation rep over finite local rings); L. T. Young (`arXiv:2601.01379v2`, values and zeros of $S_n$ characters).
- **2024--2025 (10 works):** Velmurugan (`arXiv:2512.14381v1`, dihedral branching); Nam (`arXiv:2512.01432`, Drinfeld doubles); Ebrahimi (`arXiv:2511.03484v3`, $S_n$ Saxl conjecture); Zalesski (`10.1007/s40863-025-00516-0`, fixed-point-free actions); Adin--Roichman--Tsilevich (`arXiv:2509.12904`, higher Lie characters); Letellier--Nam (`10.5802/alco.434`, unipotent characters of $\mathrm{GL}_n(q)$); Piterman--Roelants (`10.1016/j.jpaa.2026.108226`, Killing forms); Tiep--Zalesski (`arXiv:2503.11542`, minimal polynomials of $p$-elements); Kundu--Velmurugan (`10.37236/13289`, $S_n$ covering numbers); Ayyer--Dey--Paul (`arXiv:2406.06036`, character table sums).
- **2010--2023 (34 works):** Includes two pre-2013 Semantic Scholar metadata entries (*Lie theory of finite simple groups and the Roth property*, `10.1017/S030500411600102X`, indexed under year 2010 in Semantic Scholar; *Tensor products of unipotent characters of general linear groups over finite fields*, `10.1007/s00031-013-9211-3`, indexed under year 2012 in Semantic Scholar) plus 32 works in 2013--2023, among them Bessenrodt--Bowman (`10.5802/alco.294`), Harman--Ryba (`10.5802/alco.267`), Bessenrodt--Bowman--Sutton (`10.1090/btran/70`), Sellke (`10.1007/s00208-022-02532-3`), Larsen--Shalev--Tiep (`10.1093/imrn/rnac172`), Liebeck--Shalev--Tiep (`10.1090/tran/8395`, `10.1007/s11856-021-2109-1`), Pak--Panova--Vallejo (`10.1016/j.aim.2015.11.002`), Zalesski (`10.1515/jgth-2016-0501`, Singer torus in $\mathrm{GL}_n(q)$), and **P. H. Tiep** (*Real ordinary characters and real Brauer characters*, Trans. Amer. Math. Soc. 367 (2015), 1273--1312, `doi:10.1090/S0002-9947-2014-06148-5`, indexed under 2014 online date in Semantic Scholar, which proves an Itô--Michler theorem for real character degrees and does not address tensor-square universality). (This exact Semantic Scholar partition is $9 + 10 + 34 = 53$ across all 53 citations returned by the API; separately, the 50 newest unique OpenAlex citers of `W1986361427` out of 55 total audited in `doi:10.5281/zenodo.25149199` also include Tiep's character bounds survey `10.1017/9781009563208.010`, published online December 2024 / print 2025, which is not among the 53 Semantic Scholar citations—earlier drafts of this log had mistakenly listed it inside the Semantic Scholar bullet while keeping the exact API count of 53.)

**Finding:** Zero citers of HSTZ (2013) prove universal tensor squares over $\mathbb{R}$ or $\mathbb{Q}$, eliminate the $\mathrm{PSU}_m(q)$ exception over $\mathbb{R}$ or $\mathbb{Q}$, or classify absolutely irreducible $\mathbb{Q}$-realizable universal modules of finite simple groups.

---

## 3. Targeted Mathematical-Object Searches (Crossref, Semantic Scholar, arXiv via Web, Web Search, 2026-12-14)

- **Crossref API (`api.crossref.org/works`)** queried across 8 object/author queries:
  1. `universal tensor square real rational finite simple group` (0 relevant hits).
  2. `Steinberg square real rational Schur index` (returned R. Gow 1976, *Real-valued characters and the Schur index*, J. Algebra `10.1016/0021-8693(76)90096-x`, general Schur-index theory; 0 hits on tensor squares).
  3. `Harish-Chandra tensor square PSU unitary` (0 hits on universal tensor squares).
  4. `Schur index odd degree sporadic simple group` (returned M. Benard 1979 `10.1016/0021-8693(79)90177-7`, plus Feit 1983 `10.1007/BF02762888` and Feit 1996 `10.1007/BF02761105` on Schur indices of sporadic groups, and W. R. Unger `arXiv:1712.00907` on algorithms for computing Schur indices; none connects Schur indices to universal tensor squares).
  5. `Steinberg character rational representation Solomon Tits` (returned Curtis--Lehrer--Tits 1980 `10.1007/BF01390251`, Hiss--Zalesski 2009 `10.1090/s1088-4165-09-00351-3`; standard Steinberg-module realization over $\mathbb{Q}$, which we use and cite).
  6. `Tiep Zalesski Steinberg square tensor square` (HSTZ 2013 itself; 0 later real/rational tensor-square papers).
  7. `Burness Guralnick tensor square real simple group` (0 hits on real/rational universal tensor squares).
  8. `Bessenrodt Bowman Sutton tensor square real rational` (only their $\mathbb{C}$ / 2-modular $S_n$ Kronecker papers).
- **Semantic Scholar API search** (`tensor square Frobenius-Schur indicator simple group`, 59 hits): all on fusion categories / quasi-Hopf algebras / Drinfeld doubles (Ng--Schauenburg, Guralnick--Montgomery); 0 hits on universal tensor squares of finite simple groups.
- **Web and `site:arxiv.org` searches (2026-12-14):**
  - `"universal tensor square" OR "Steinberg square" "real" OR "rational" OR "Schur index" "finite simple"`
  - `"tensor square" "PSU" "Weil" "real" OR "rational" OR "Frobenius-Schur" finite simple group`
  - `site:arxiv.org "tensor square" ("real representation" OR "rational representation" OR "Schur index") "finite simple group"`
  - `site:arxiv.org "Schur index" "sporadic" "odd degree" OR "2F4(2)'" OR "Tits group"`
  - `"Burness" "Guralnick" OR "Tiep" "Zalesski" "real" "tensor square" OR "universal" "finite simple"`
  - `"Lusztig" "Schur index" OR "Steinberg" "rational" OR "orthogonal" "finite simple" "tensor square"`
  - All returned only background literature (HSTZ 2013, Magaard--Malle--Tiep 2002 on irreducibility of tensor squares, Lusztig on Schur indices of unipotent characters, Feit 1983/1996 and Unger `arXiv:1712.00907` on sporadic Schur indices). Zero hits proving Theorems 1 or 2 or Proposition 3.

---

## 4. Zenodo, Palomar Registry, and Hexagon Math Audits (2026-12-14)

- **Zenodo REST API (`https://zenodo.org/api/records`)** exact-phrase and combined queries:
  - `"universal tensor square"` (0 hits on Zenodo REST exact-phrase index; DataCite returned only our own `doi:10.5281/zenodo.25149199` / `.25149198` on complex $A_n$ + sporadics).
  - `"Steinberg square"` (0 exact-phrase hits; unquoted search returned T. Correia `10.5281/zenodo.25021519` on unipotent characters of $\mathrm{GL}_n(q)$ over $\mathbb{C}$).
  - `"tensor square" "finite simple"`, `"tensor square" "PSU"`, `"tensor square" "Schur index"`, `"tensor square" "real" "simple group"`, `"tensor square" "rational" "simple group"`, `"Schur index" "sporadic"`: 0 relevant records.
- **Palomar Registry (`https://data.palomar-registry.org/api/v1/results`, 2,691 results across 1,994 projects on 2026-12-14):**
  - `q='tensor square'` (9 hits, all quantum/optimization), `q='Steinberg'` (3 hits, Coxeter/Krohn--Rhodes), `q='Schur index'` (1 hit, number fields), `q='unitary'` (25 hits, quantum/totient/matrices), `q='HSTZ'` (0 hits). Zero hits on finite simple group universal tensor squares.
- **Hexagon Math (`https://hexagonmath.org/api/v1/works`, 2026-12-14):**
  - `q='tensor square'` (4 hits), `q='Steinberg'` (7 hits), `q='Schur index'` (0 hits). Zero relevant hits.

---

## 5. GitHub Repositories and Pull Requests Audit (2026-12-14)

- **GitHub REST API (`api.github.com/search/repositories` and `/search/issues`):**
  - `universal tensor square` (0 repos), `Steinberg square` (0 repos), `real tensor square finite simple` (0 repos).
  - `Saxl conjecture` (4 repos): `alunik/common-neighbour-conjecture` (Saxl graphs), `keithadler/saxl-lean` ($S_{N_m}$ up to $m=4$), `d3v1nmb/TensorProductAnalysis` (2022 data), and **`chlee-0/hstz-alternating-groups`** (updated 2026-10-17; README and `Statements.lean` inspected verbatim). That repository contains a Lean 4 formalization of the complex alternating-group theorem `HSTZ.tensor_square_covering_ge5` ($A_n$, $n \ge 5$, over $\mathbb{C}$, built on OpenAI's Specht-module library and TauCeti). It does not address $\mathbb{R}$ or $\mathbb{Q}$ universal tensor squares, Schur indices, $\mathrm{PSU}_m(q)$, groups of Lie type, sporadic groups, or ${}^2F_4(2)'$.
  - `google-deepmind/formal-conjectures` issues/PRs (`tensor square OR Steinberg OR Schur index OR Saxl`): only PR `#7776` (open, $S_{N_m}$ Saxl conjecture statement); 0 items on $\mathbb{R}$/$\mathbb{Q}$ universal tensor squares.
  - `openai/math` issues/PRs: only closed housekeeping PRs (`#3`, `#4`, `#6`); its September 24, 2026 preprints treat complex $S_n$ and unipotent $\mathrm{GL}_n(\mathbb{F}_q)$ only.

---

## 6. Search Summary (2026-12-14)

Across arXiv (phrase API and web search), OpenAlex (work `W1986361427` citation count verified unchanged on 2026-12-14, supplemented by the full 53-paper Semantic Scholar citation graph of HSTZ 2013), Crossref, Zenodo (DataCite and Zenodo REST API), Palomar Registry, Hexagon Math, GitHub, and web search as of **2026-12-14**, we found **no earlier proof** of:
1. zero-exception universal tensor squares over $\mathbb{R}$ and $\mathbb{Q}$ for all non-abelian finite simple groups (Theorem 1, eliminating the $\mathrm{PSU}_m(q)$ exception via non-real Harish--Chandra pairs $\tau + \bar\tau$);
2. the sharp classification of absolutely irreducible $\mathbb{Q}$-realizable universal modules across all non-abelian finite simple groups (Theorem 2); or
3. the unconditional Singer-torus multiplicity identities for $\mathrm{PSU}_m(q)$ (Proposition 3).

This is not a claim of priority.
