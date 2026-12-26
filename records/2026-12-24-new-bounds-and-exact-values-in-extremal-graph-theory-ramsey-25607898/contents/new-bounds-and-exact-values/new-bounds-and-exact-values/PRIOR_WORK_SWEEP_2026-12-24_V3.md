# Search for earlier work, version 3: New bounds and exact values

Date: 24 December 2026. Automated search of arXiv, OpenAlex, TheoremSearch, zbMATH Open, Zenodo and public GitHub
repositories, pull requests and issues, for the queries
'ex(m,n;{C4,C6}) exact values table', 'ex(m,n;{C4,C6,C8}) exact values', 'bipartite graphs girth at least 8 maximum number of edges prescribed part sizes', 'bipartite graphs girth at least 10 extremal numbers', 'extremal bipartite graphs girth 8 Afzaly McKay', 'generalized quadrangle deleted vertices extremal bipartite C4 C6 free 27 27 91', 'Turan numbers of even cycles unbalanced bipartite small cases computer', 'R(C4,K1,101)'.

Three arXiv queries timed out in the automated run and were repeated by hand the same day (see below). The searches for versions 1 and 2
are in PRIOR_WORK_SWEEP_2026-12-23.md and PRIOR_WORK_SWEEP_2026-12-24.md.

# Hand checks of the search of 24 Dec 2026 (version 3)

495 hits. Three arXiv queries timed out in the automated run and were repeated by hand on 24 Dec 2026 with eight queries to the arXiv API
(bipartite + girth + extremal, bipartite Turan number + girth, Zarankiewicz + girth, C4 against stars): six different papers in all. Four are listed below;
the other two (arXiv:2606.26509, arXiv:2603.21260) are on other subjects by their titles.

| hit | relevant to | read | verdict |
|---|---|---|---|
| N. Afzaly and B. McKay, lists of extremal bipartite graphs of given girth | all nine values | page and lists, for versions 1 and 2 | the lists give largest sizes E(N) for the total number of vertices, not for given parts; seven of the nine values follow from them if they are complete (version 2 stated this); no table for given parts |
| Z. L. Nagy, Dense graphs of girth five, arXiv:2612.27630v1 (16 Dec 2026) | girth-5 bounds | abstract and introduction | asymptotic construction for sufficiently large n; no value or bound for a fixed small n; does not anticipate |
| L. Boza, arXiv:2409.12770v2 | R(C4,K_{1,n}) | read for versions 1 and 2 | cited in the paper |
| arXiv:1901.04802, arXiv:1710.06383 | R(C4,K_{1,n}) | abstracts | other quantities (star-critical numbers; set multipartite numbers) |
| D. Gerbner, E. Gyori, A. Methuku, arXiv:1712.07079v3; arXiv:2208.02538v1 | girth-8 and girth-10 values | abstracts and the theorems found | count cycles of one length in graphs without another; not ex(m,n;{C4,C6}) or ex(m,n;{C4,C6,C8}) |
| B. Li, B. Ning, Exact bipartite Turan numbers of large even cycles, J. Graph Theory 2021 | girth-8 and girth-10 values | abstract (arXiv:1901.06137v2) | one even cycle C_{2t} with t >= m/2 + 1 is forbidden; does not apply |
| R. Wenger, Extremal graphs with no C4's, C6's, or C10's, JCTB 1991 | girth-8 and girth-10 values | title only (no abstract available) | also forbids C10 or treats each cycle alone; the paper is known for constructions for growing n |

No source was found for ex(m,n;{C4,C6}) at (25,34), (26,29), (26,30), (26,36), (27,27), (29,32) or for ex(m,n;{C4,C6,C8}) at (27,31), (27,32), (29,30).

## Bipartite graphs with 63 and 64 vertices (girth at least 8 and 10)

A second automated run on 24 December 2026 (415 hits, no channel failed) searched for the sizes on 63 and 64 vertices. Two web searches the same day asked for a proof of the upper bounds 112, 115, 90 and 92.

| hit | read | verdict |
|---|---|---|
| N. Afzaly and B. McKay, page "Extremal Graphs and Turan numbers" (last changed 9 October 2026) | page, read on 24 Dec 2026, and the four files of graphs | gives 112, 115, 90 and 92 as lower bounds and says that more edges were not proved impossible; exact values up to 62 vertices. The graphs are theirs; the upper bounds are not there |
| S. N. Afzaly, PhD thesis, ANU 2016, doi:10.25911/5d778a196afc0 | Tables 3.17 and 3.18, Section 3.9 and Appendix A | values up to 61 vertices for girth at least 8 and up to 62 for girth at least 10; nothing for 63 or 64 |
| S. Neuwirth, arXiv:math/0102210 | read for version 1 | general inequalities; weaker than the bounds here |
| D. de Caen, L. A. Szekely, arXiv:1307.1062v1 and J. Combin. Theory Ser. A 1997 | the theorem found | general upper bound for girth eight; no value for a fixed number of vertices |
| E. Li, hexagon 2612.06451; B. Quintero, hexagon 2612.06826 and 2612.05600; S. Filipovski, arXiv:2612.29653 | titles | other questions |
| A. R. Pullagurla, doi:10.5281/zenodo.25589844 | own deposit | the proof data of the same result |

No earlier proof of the four upper bounds was found.

## Automated search results

### arXiv: ex(m,n;{C4,C6}) exact values table
- Unchecked. TimeoutError: The read operation timed out

### OpenAlex: ex(m,n;{C4,C6}) exact values table
- ? Table 2: Exact values. —  [doi:10.7717/peerjcs.224/table-2] (cited 0; Crossref fallback)
- 2024 https://www.aem.az/index.php?newsid=4337#:~:text=AQ%C5%9E%C4%B0N%20%C6%8FL%C4%B0ZAD%C6%8F%20YARADICILI%C4%9EININ%20AZ%C6%8FRBAYCAN%20MUS%C4%B0Q%C4%B0S%C4%B0ND%C6%8F%20ROLU — Təranə Hüseynova, AEM ( Azerbaijan Science Center ) [doi:10.36719/2789-6919/35/45-49] (cited 0; Crossref fallback)
- ? Table S2: Exact values corresponding to (Fig. 2A) —  [doi:10.7717/peerj.1603/supp-18] (cited 0; Crossref fallback)
- ? Table S4: Exact values corresponding to (Fig. 2C) —  [doi:10.7717/peerj.1603/supp-20] (cited 0; Crossref fallback)
- ? Table S3: Exact values corresponding to (Fig. 2B) —  [doi:10.7717/peerj.1603/supp-19] (cited 1; Crossref fallback)
- ? Table S5: Exact values corresponding to (Fig. 2D) —  [doi:10.7717/peerj.1603/supp-21] (cited 0; Crossref fallback)
- ? Partially Concatenated C4/C6 Codes — Zidong Zhou [doi:10.14711/thesis-hdl174654] (cited 0; Crossref fallback)
- ? Supplementary file 2. Table of exact p values from all statistical comparisons —  [doi:10.7554/elife.21238.017] (cited 0; Crossref fallback)
- 2009 Table of contents —  [doi:10.1109/tuffc.2009.1246] (cited 0; Crossref fallback)
- ? Figure 3—source data 1. Table of statistical tests and exact p-values. —  [doi:10.7554/elife.22279.010] (cited 0; Crossref fallback)
- ? Borate-Stabilized Transformation of C6 Aldose to C4 Aldose —  [doi:10.1021/acscatal.7b01159.s001] (cited 0; Crossref fallback)
- ? Table 2: Comparison of antibody SI and histological features ( <i>p</i> -values, 2-tailed exact values from Mann–Whitney <i>U</i> tests). —  [doi:10.7717/peerj.3140/table-2] (cited 0; Crossref fallback)
- ? Regioselective Synthesis of a C4 Carbamate,C6 nPr Substituted Cyclitol Analogue of SL0101 —  [doi:10.1021/acs.orglett.0c00042.s001] (cited 0; Crossref fallback)
- ? Synthesis of a C4-epi-C1-C6 Fragment of FR901464 Using a Novel Bromolactolization —  [doi:10.1021/ol049160w.s001] (cited 0; Crossref fallback)
- ? Supplementary file 1. Table of statistical data (exact p values and sample/cohort sizes for each dataset in the study). —  [doi:10.7554/elife.39636.026] (cited 0; Crossref fallback)

### TheoremSearch (theorem statements): ex(m,n;{C4,C6}) exact values table
- 2022 arXiv:2209.01312v1 Corollary 3.5: Let $n, k$ be positive integers. Then\begin{enumerate}[(a)]\item $ex_{_\mathcal {P}}(n, C_4^+)\leq {15}(n-2)/7$ for all $n\geq 4$, with equality when $n\equiv 30 (\rm {mod}\, 70)$. \item $ex_{_\mathcal {P}}(n, C_5^+)\leq (12n-33)/{5}$ for all $n\geq 11$. Equal — An improved lower bound for the planar Turán number of cycles (Yongxin Lan, Zi-Xia Song) [similarity 0.66]
- 2022 arXiv:2208.02538v1 Theorem 1: For all positive integers $n$, we have\[ {\rm ex}_{bip}(n,C_4,C_6) = \binom {n-2}{2}, \]and equality holds only for $K_{2,n-2}$. — Exact results for generalized extremal problems forbidding an even cycle (Ervin Győri, Zhen He, Zequn Lv) [similarity 0.64]
- 2022 arXiv:2208.02538v1 Theorem 2: For all positive integers $n$, we have\[ {\rm ex}_{bip}(n,C_6,C_8) = 6 \binom {n-3}{3}, \]and equality holds only for $K_{3,n-3}$. — Exact results for generalized extremal problems forbidding an even cycle (Ervin Győri, Zhen He, Zequn Lv) [similarity 0.61]
- 2015 arXiv:1511.09073v1 Lemma 5 (\cite{P}): For $n\geqslant 6$,\[ \mathrm{ex}^{(2)}(n;\{ M,C\} )=\max \{ 10,n\} . \] — One more Turán number and Ramsey number for the loose 3-uniform path of length three (Joanna Polcyn) [similarity 0.60]
- 2025 arXiv:2507.19336v1 Theorem 1.3: ${\mathrm{forb}}(m,F_{1,4})=f(m,4)$ and ${\mathrm{forb}}(m,F_{3,k})=f(m,k)$ for $k=4,5,6$. — Forbidden Configurations and Boundary Cases (Richard P. Anstee, Oakley Edens, Arvin Sahami) [similarity 0.60]
- 2013 arXiv:1211.1728v2 Proposition 3.4: Let $n\geq 6$. Then there exists an eulerian graph of order $n$, size $m$, and girth at least four, for all $m\equiv n\bmod {2}$, $n\leq m\leq M(n)$, except when $m=M(n)-2$ and $n\ge 8$. — Maximum Distance Separable Codes for Symbol-Pair Read Channels (Yeow Meng Chee, Lijun Ji, Han Mao Kiah) [similarity 0.59]
- 2013 arXiv:1306.5167v2 Theorem (F\"uredi, Naor and Verstra\"ete \cite{FureNaorVerst: Let $m,n$ be positive integers with $n \ge m$. Then $$ \ext(m,n,C_6) < 2^{1/3}(mn)^{2/3} + 10n.$$ Furthermore, if $n = 2m$ then as $n$ tends to infinity, $$ \ext(m,n,C_6) = \left\{\begin{array}{ll} 2^{1/3}(mn)^{2/3} + O(n) & \mbox{ for infinitely many }m\\ 2^{ — The history of degenerate (bipartite) extremal graph problems (Zoltán Füredi, Miklós Simonovits) [similarity 0.59]
- 2025 arXiv:2509.17502v2 Theorem 1.5: We have the following results for even cycles.\begin{enumerate} \item We have $\rho (C_4, m) = (1+o(1))\frac{m^2}{4} $. \item We have $ (1+o(1)){\left( \frac{m}{6} \right)} ^{3} \le \rho (C_6, m) \le 3{\left( \frac{m}{6} \right)} ^{3}$. \item When $k=2l \ge 8$ — Edge version of the inducibility via the entropy method (Yichen Wang, Xiamiao Zhao, Mei Lu) [similarity 0.59]
- 2022 arXiv:2208.02538v1 Theorem 3: For $n>3\binom {31}{4}$, we have\[ {\rm ex}(n,C_4,C_6)=\binom {n-2}{2}+2, \]and equality holds only for a graph obtained from $K_{2,n-2}$ by adding a single edge in the both independent sets. — Exact results for generalized extremal problems forbidding an even cycle (Ervin Győri, Zhen He, Zequn Lv) [similarity 0.59]
- 2024 arXiv:2410.06449v3 Theorem 4: Let ${\cal H}=\{ K_r,{\cal C}_{\ge k}\} $ and $n-1=p(k-2)+q$. If $k\geq 6$ is even and $\lfloor (k-1)/2 \rfloor +2\le r<k \leq n$, then\[ {\rm ex}(n,{\cal H})=f(n,k,r). \]If $k \geq 5$ is odd and $\lfloor (k-1)/2 \rfloor +2\le r<k \leq n$, then\[ {\rm ex}(n,{\ — The number of edges in graphs with bounded clique number and circumference (Chunyang Dou, Bo Ning, Xing Peng) [similarity 0.59]

### zbMATH Open: ex(m,n;{C4,C6}) exact values table
- 2002 Improving mortality: a rule of thumb and regulatory tool — Pollard, John H.. J. Actuar. Pract. 10, No. 1-2, 219-228 (2002). [Zbl 1062.91048, https://zbmath.org/2054513] (searched: exact values table)
- 1980 zbMATH Open Web Interface contents unavailable due to conflicting licenses. — zbMATH Open Web Interface contents unavailable due to conflicting licenses.. zbMATH Open Web Interface contents unavailable due to conflicting licenses. [Zbl 0426.10013, https://zbmath.org/3663224] (searched: exact values table)
- 1998 Order-restricted inference for monotone trend alternatives in contingency tables. — Agresti, Alan, Coull, Brent A.. Comput. Stat. Data Anal. 28, No. 2, 139-155 (1998). [Zbl 1042.62553, https://zbmath.org/1238817] (searched: exact values table)
- 1988 A graph theoretic approach to statistical data security — Gusfield, Dan. SIAM J. Comput. 17, No. 3, 552-571 (1988). [Zbl 0653.90039, https://zbmath.org/4066611] (searched: exact values table)
- 1993 On strong pseudoprimes to several bases — Jaeschke, Gerhard. Math. Comput. 61, No. 204, 915-926 (1993). [Zbl 0802.11001, https://zbmath.org/482014] (searched: exact values table)
- 1984 A series expansion for the first positive zero of the Bessel functions — Piessens, R.. Math. Comput. 42, 195-197 (1984). [Zbl 0536.33005, https://zbmath.org/3851505] (searched: exact values table)
- 1954 Table of binomial coefficients. Exact values — Lotkin, M., Young, M. E.. Ballistic Research Laboratories Memo. Report No. 762. Aberdeen Proving Ground, 49 p. (1954). [Zbl 0056.12205, https://zbmath.org/3089497] (searched: exact values table)
- 1979 zbMATH Open Web Interface contents unavailable due to conflicting licenses. — zbMATH Open Web Interface contents unavailable due to conflicting licenses.. zbMATH Open Web Interface contents unavailable due to conflicting licenses. [Zbl 0438.62009, https://zbmath.org/3684685] (searched: exact values table)
- 2006 Neighborhood systems and approximate retrieval — Yao, Y. Y.. Inf. Sci. 176, No. 23, 3431-3452 (2006). [Zbl 1119.68074, https://zbmath.org/5078257] (searched: exact values table)
- 1982 Exact tests for trends in ordered contingency tables — Patefield, W. M.. J. R. Stat. Soc., Ser. C 31, 32-43 (1982). [Zbl 0483.62043, https://zbmath.org/3759364] (searched: exact values table)

### Zenodo: ex(m,n;{C4,C6}) exact values table
- 2021 Post Traumatic Anterolisthesis of Sub Axial Cervical Spine: A Case Series with Literature Review — Dr. B. L. Bairwa; Prof. (Dr.) Sanjeev Chopra; Dr. Mahesh Bairwa [doi:10.5281/zenodo.12678524]
- 2026 Small-order C6 saturation: exact values, minimum graphs, and a correction — Towell, Alexander Richard [doi:10.5281/zenodo.23527267]
- 2026 One construction for quark and lepton mass ratios and mixing — Smith, Maria [doi:10.5281/zenodo.24336898]
- 2026 Global values of m/n — Smith, Adam G G [doi:10.5281/zenodo.20490117]
- 2023 INVESTMENT TRENDS OF VIETNAMESE YOUNG PEOPLE — Thanh Tung Hoang; Gia Ky Nguyen [doi:10.5281/zenodo.8370711]
- 2026 Proton energy and charge radius from complete colour-channel support — Smith, Maria [doi:10.5281/zenodo.24351698]
- 2024 Stable isotope (ẟ C, ẟ O) paleoecology of the late Early Miocene mammalian fauna from Buluk, Kenya — Arney, Irisa D.; Locke, Ellis M.; Miller, Ellen R. [doi:10.26879/1335]
- 2023 Extension of G-Algebras to SuperHyper G-Algebras — Marzieh Rahmati; Mohammad Hamidi [doi:10.5281/zenodo.7879543]
- 2018 Data from: Can microstructural MRI detect subclinical tissue injury in subjects with asymptomatic cervical spinal cord compression? a prospective cohort study — Martin, Allan R.; De Leener, Benjamin; Cohen-Adad, Julien [doi:10.5061/dryad.kk653rs]
- 2026 Consequences of the Three-Dimensional Jacobian Counterexample for Seven Neighbouring Conjectures: Implications with Their Indices and Exactly Checked Witnesses — Santibáñez-Leal, Felipe [doi:10.5281/zenodo.24382142]
- 2026 Dirac squares and Maxwell propagation from one Fold construction — Smith, Maria [doi:10.5281/zenodo.24352354]
- 2026 Species Distribution Modelling Pipeline for Iberian Bats — Fandos, Guillermo; Cabezas-León, Silvia María; Alcalde, Juan Tomás [doi:10.5281/zenodo.19693956]
- 2021 Reductions in the dietary niche of southern sea otters (Enhydra lutris nereis) from the Holocene to the Anthropocene. — Elliott Smith, Emma; Tinker, M. Tim; Whistler, Emily [doi:10.5061/dryad.ttdz08ktj]
- 2011 Data from: The assembly of ecological communities inferred from taxonomic and functional composition — Sokol, Eric R; Benfield, E. Fred; Belden, Lisa K [doi:10.5061/dryad.8445]
- 2025 Substituovaný purin, jeho použití a farmaceutický přípravek ho obsahující — Finger, Vladimir; Korabecny, Jan; Kufa, Martin [doi:10.5281/zenodo.15111631]
- 2026 Coalition graphs of restrained dominating partitions of cycles — Li, Siyu [doi:10.5281/zenodo.23657740]
- 2022 Data from: Harsh nutritional environment has positive and negative consequences for family living in a burying beetle — Keppner, Eva; Laubenthal, Melina; Prang, Madlen [doi:10.5061/dryad.1rn8pk0z7]
- 2026 Engine Oil as an Engineering Decision: A Hierarchical Framework for Selection under Conflicting Information — BELKHEIRI, Nadji [doi:10.5281/zenodo.22018950]
- 2026 Active-Window Amortization for Monotone Circuit Walks: Breaking the Quadratic Circuit Diameter Barrier — Henry, Kias [doi:10.5281/zenodo.25065383]
- 2026 Energy-Efficient Collision Avoidance in Unmanned Aerial Vehicles: Enhancing Path Planning with a Modified Tentacles Algorithm — Umunna-Nwaigwe J. N. C; Eneh I. I. [doi:10.5281/zenodo.21425131]

### Public GitHub repositories and forks for ex(m,n;{C4,C6}) exact values table
- (no hits)

### Lean repositories including README files for ex(m,n;{C4,C6}) exact values table
- (no hits)

### arXiv: ex(m,n;{C4,C6,C8}) exact values
- Unchecked. TimeoutError: The read operation timed out

### OpenAlex: ex(m,n;{C4,C6,C8}) exact values
- 2001 C1, C2, C3, C4, C5, C6, C7, C8 (Anti-CEA) —  [doi:10.1089/15368590152740842] (cited 0; Crossref fallback)
- 2024 https://www.aem.az/index.php?newsid=4337#:~:text=AQ%C5%9E%C4%B0N%20%C6%8FL%C4%B0ZAD%C6%8F%20YARADICILI%C4%9EININ%20AZ%C6%8FRBAYCAN%20MUS%C4%B0Q%C4%B0S%C4%B0ND%C6%8F%20ROLU — Təranə Hüseynova, AEM ( Azerbaijan Science Center ) [doi:10.36719/2789-6919/35/45-49] (cited 0; Crossref fallback)
- 1991 Theoretical vibrations of carbon chains C3, C4, C5, C6, C7, C8, and C9 — Joe Kurtz, Ludwik Adamowicz [doi:10.1086/169862] (cited 55; Crossref fallback)
- ? Design and Synthesis of C6-C8-Bridged Epothilone A —  [doi:10.1021/ol800422q.s003] (cited 0; Crossref fallback)
- 1997 Photoelectron spectroscopy of C4−, C6−, and C8− — Cangshan Xu, Gordon R. Burton, Travis R. Taylor [doi:10.1063/1.474715] (cited 92; Crossref fallback)
- ? Design and Synthesis of C6-C8-Bridged Epothilone A —  [doi:10.1021/ol800422q.s004] (cited 0; Crossref fallback)
- 1990 Excess enthalpies of n-alcohols (C1–C4) and n-alkanes (C6–C8) with 1,2-dichloroethane at 303.15 K — S.K. Chaudhari, S.S. Katti [doi:10.1016/0040-6031(90)80057-6] (cited 13; Crossref fallback)
- ? Figure 1: Ten cadavers of black-bone chickens used in this study; (A) (C6), (C) (C7), (E) (C8), (G) (C9), (I) (C10) were female, (B) (C1), (D) (C2), (F) (C3), (H) (C4), (J) (C5) were male. —  [doi:10.7717/peerj.10728/fig-1] (cited 1; Crossref fallback)
- 1990 Electronic structures of linear C4, C6, C8, and C10 carbon clusters and a symmetry breaking phenomenon — Congxin Liang, Henry F. Schaefer [doi:10.1016/0009-2614(90)85180-k] (cited 58; Crossref fallback)
- ? Partially Concatenated C4/C6 Codes — Zidong Zhou [doi:10.14711/thesis-hdl174654] (cited 0; Crossref fallback)
- ? Figure 5: Membership matrix of communities C3, C6, C8, C9, and C10. —  [doi:10.7717/peerj.7041/fig-5] (cited 1; Crossref fallback)
- 2022 Hybrid Dense Carbon Allotropes from Crystal Chemistry and First Principles: 'Glitter' C6, 'Isoglitter' C8 and 'Metaglitter' C8 — Samir MATAR, Vladimir  L. Solozhenko [doi:10.2139/ssrn.4175044] (cited 0; Crossref fallback)
- 2020 Thermochemical behavior of sorghum procyanidin trimers with C4–C8 and C4–C6 interflavan bonds in the reaction with superoxide anion radical and H2O2-forming NADH-oxidase flavoenzyme — Ana María Mendoza-Wilson, René Renato Balandrán-Quintana, José Luis Cabellos [doi:10.1016/j.comptc.2020.112912] (cited 13; Crossref fallback)
- ? Borate-Stabilized Transformation of C6 Aldose to C4 Aldose —  [doi:10.1021/acscatal.7b01159.s001] (cited 0; Crossref fallback)
- 2022 Hybrid dense carbon allotropes from crystal chemistry and first principles: 'glitter' C6, 'isoglitter' C8 and 'metaglitter' C8 — Samir F. Matar, Vladimir L. Solozhenko [doi:10.26434/chemrxiv-2022-0tjxf] (cited 0; Crossref fallback)

### TheoremSearch (theorem statements): ex(m,n;{C4,C6,C8}) exact values
- 2022 arXiv:2208.02538v1 Theorem 2: For all positive integers $n$, we have\[ {\rm ex}_{bip}(n,C_6,C_8) = 6 \binom {n-3}{3}, \]and equality holds only for $K_{3,n-3}$. — Exact results for generalized extremal problems forbidding an even cycle (Ervin Győri, Zhen He, Zequn Lv) [similarity 0.70]
- 2022 arXiv:2209.01312v1 Corollary 3.5: Let $n, k$ be positive integers. Then\begin{enumerate}[(a)]\item $ex_{_\mathcal {P}}(n, C_4^+)\leq {15}(n-2)/7$ for all $n\geq 4$, with equality when $n\equiv 30 (\rm {mod}\, 70)$. \item $ex_{_\mathcal {P}}(n, C_5^+)\leq (12n-33)/{5}$ for all $n\geq 11$. Equal — An improved lower bound for the planar Turán number of cycles (Yongxin Lan, Zi-Xia Song) [similarity 0.66]
- 2025 arXiv:2509.17502v2 Theorem 1.5: We have the following results for even cycles.\begin{enumerate} \item We have $\rho (C_4, m) = (1+o(1))\frac{m^2}{4} $. \item We have $ (1+o(1)){\left( \frac{m}{6} \right)} ^{3} \le \rho (C_6, m) \le 3{\left( \frac{m}{6} \right)} ^{3}$. \item When $k=2l \ge 8$ — Edge version of the inducibility via the entropy method (Yichen Wang, Xiamiao Zhao, Mei Lu) [similarity 0.66]
- 2018 arXiv:1712.07079v3 Theorem 12: We have\[ ex_{bip}(n,C_6,C_8)=n^{3}+O(n^{5/2}). \] — Generalized Turán problems for even cycles (Dániel Gerbner, Ervin Győri, Abhishek Methuku) [similarity 0.64]
- 2020 arXiv:2009.00135v1 Theorem 9: If $n$ is divisible by $8$, then $\operatorname{ex}^*(n,C_4,P_4) = 3n$. — Rainbow cycles vs. rainbow paths (Anastasia Halfpap, Cory Palmer) [similarity 0.64]
- 2013 arXiv:1211.1728v2 Proposition 3.4: Let $n\geq 6$. Then there exists an eulerian graph of order $n$, size $m$, and girth at least four, for all $m\equiv n\bmod {2}$, $n\leq m\leq M(n)$, except when $m=M(n)-2$ and $n\ge 8$. — Maximum Distance Separable Codes for Symbol-Pair Read Channels (Yeow Meng Chee, Lijun Ji, Han Mao Kiah) [similarity 0.63]
- 2013 arXiv:1306.5167v2 Theorem: For $2k=4,6$ and $10$ as $n\to \infty$ we have \begin{equation} \ext(n, \{ C_3, C_4, \dots, C_{2k+1}\})=(1+o(1)){1\over 2^{1+(1/k)}} n^{1+(1/k)}. \end{equation} Moreover, infinitely many exact values are obtained for $2k=4,6,10$: for $n=2(q^k+q^{k-1}+\dots +q+ — The history of degenerate (bipartite) extremal graph problems (Zoltán Füredi, Miklós Simonovits) [similarity 0.63]
- 2023 arXiv:2311.04401v1 Corollary 3.6: Let $q = p^e$ with $p$ an odd prime. We have\begin{enumerate} \item $ex(2q^2, C_{6}, \mathscr {C}_{5}) \ge \frac{q^3(q-1)^2(q-2)}{6}$, and $ex(n,C_{6}, \mathscr {C}_{5})\ge \left(\frac{1}{48}-o(1)\right)n^3$; \item $ex(2q^3, C_{8}, \mathscr {C}_{7}) \ge \frac{ — The edge-girth-regularity of Wenger graphs (Fuyuan Yang, Qiang Sun, Chao Zhang) [similarity 0.62]
- 2023 arXiv:2307.04369v1 Theorem 1.1: For $n\ge 8$, $\text{ex}(n, K_3, \widehat P_4) = \left\lfloor n^2/8\right\rfloor $. For $n=4,5,6,7$ the values of $\text{ex}(n, K_3,\widehat P_4)$ are $4,4,5,8$ respectively. — Exact generalized Turán number for $K_3$ versus suspension of $P_4$ (Sayan Mukherjee) [similarity 0.62]
- 2019 arXiv:1911.06642v1 Theorem 3.3 (Gerbner, Gy\H ori, Methuku, Vizer; \cite{GGMV20: If $k\neq \ell $, then $\operatorname{ex}(n,C_{2\ell },C_{2k})=\Theta (n^\ell )$. — Generalized rainbow Turán problems (Dániel Gerbner, Tamás Mészáros, Abhishek Methuku) [similarity 0.62]

### zbMATH Open: ex(m,n;{C4,C6,C8}) exact values
- 2004 The final NETLIB-LP results — Koch, Thorsten. Oper. Res. Lett. 32, No. 2, 138-142 (2004). [Zbl 1137.90613, https://zbmath.org/2021243] (searched: exact values)
- 2006 Intrinsic verification methods in linear heat conduction — Beck, James V., McMasters, Robert, Dowding, Kevin J.. Int. J. Heat Mass Transfer 49, No. 17-18, 2984-2994 (2006). [Zbl 1189.80062, https://zbmath.org/5729408] (searched: exact values)
- 2004 Confidence intervals for partially identified parameters. — Imbens, Guido W., Manski, Charles F.. Econometrica 72, No. 6, 1845-1857 (2004). [Zbl 1091.62015, https://zbmath.org/5032951] (searched: exact values)
- 2024 Exact partially conditional binomial analysis for multinomial data in \(2 \times 2\) tables — Boos, Dennis D., Ari, Shannon, Berger, Roger L.. Stat. Probab. Lett. 214, Article ID 110195, 9 p. (2024). [Zbl 1588.62174, https://zbmath.org/7913924] (searched: exact values)
- 1976 zbMATH Open Web Interface contents unavailable due to conflicting licenses. — zbMATH Open Web Interface contents unavailable due to conflicting licenses.. zbMATH Open Web Interface contents unavailable due to conflicting licenses. [Zbl 0336.62016, https://zbmath.org/3526131] (searched: exact values)
- 2007 Computation of signal to noise ratios — Nadarajah, Saralees, Kotz, Samuel. MATCH Commun. Math. Comput. Chem. 57, No. 1, 105-110 (2007). [Zbl 1150.62006, https://zbmath.org/5251550] (searched: exact values)
- 2009 Exact conditional tests and approximate bootstrap tests for the von Mises distribution — Lockhart, Richard A., O'Reilly, Federico, Stephens, Michael. J. Stat. Theory Pract. 3, No. 3, 543-554 (2009). [Zbl 1211.62075, https://zbmath.org/5879662] (searched: exact values)
- 2004 On the unification of all fundamental forces in a fundamentally fuzzy Cantorian \(\varepsilon^{(\infty)}\) manifold and high energy particle physics — Marek-Crnjac, L.. Chaos Solitons Fractals 20, No. 4, 669-682 (2004). [Zbl 1058.81782, https://zbmath.org/2093155] (searched: exact values)
- 1973 Parameters for a general system of distributions to match a grid of \(\alpha_3\) and \(\alpha_4\) — Burr, Irving W.. Commun. Stat. 2, 1-21 (1973). [Zbl 0262.62010, https://zbmath.org/3413665] (searched: exact values)
- 1986 Reaching approximate agreement in the presence of faults — Dolev, Danny, Lynch, Nancy A., Pinter, Shlomit S.. J. Assoc. Comput. Mach. 33, 498-516 (1986). [Zbl 0627.68027, https://zbmath.org/4020464] (searched: exact values)

### Zenodo: ex(m,n;{C4,C6,C8}) exact values
- 2022 Cuplul penal victimă-agresor prin prisma infracțiunii de hărțuire sexuală — SAMOILENCO  Victoria [doi:10.5281/zenodo.6637956]
- 2023 EFICIENȚA ECOLOGICĂ - CONDIȚIE A DEZVOLTĂRII DURABILE ENVIRONMENTAL EFFICIENCY - A CONDITION OF SUSTAINABLE DEVELOPMENT — Iulia CAPRIAN,; Dragoș MACARI,; Ionuț-Valentin LOM, [doi:10.5281/zenodo.7543528]
- 2023 IMPEDIMENTE DE FAPT ȘI DE DREPT ÎN PREVENIREA ȘI COMBATEREA FENOMENULUI DE VIOLENȚĂ ÎN FAMILIE ÎN REPUBLICA MOLDOVA — DUMNEANU-SPÎNU, Ludmila [doi:10.5281/zenodo.8218761]
- 2023 PRINCIPIILE RĂSPUNDERII DISCIPLINARE A JUDECĂTORULUI PRIN PRISMA JURISPRUDENȚEI CURȚII EUROPENE PENTRU DREPTURILE OMULUI — MIHAILENCO, Olga [doi:10.5281/zenodo.7889378]
- 2022 ASIGURAREA DREPTULUI COPILULUI LA FAMILIE: PRIORITATE NAȚIONALĂ — MARGINEAN Livia [doi:10.5281/zenodo.6638164]
- 2021 Post Traumatic Anterolisthesis of Sub Axial Cervical Spine: A Case Series with Literature Review — Dr. B. L. Bairwa; Prof. (Dr.) Sanjeev Chopra; Dr. Mahesh Bairwa [doi:10.5281/zenodo.12678524]
- 2023 PROBLEMATICA ȘI FLUXUL REFUGIAȚILOR UCRAINEI ÎN SOCIETATEA EUROPEANĂ PRIN PRISMA MECANISMELOR SOCIAL-POLITICI — FUIOR, Artur [doi:10.5281/zenodo.7886253]
- 2026 Small-order C6 saturation: exact values, minimum graphs, and a correction — Towell, Alexander Richard [doi:10.5281/zenodo.23527267]
- 2024 THE IMPACT OF THE RUSSIAN-UKRAINIAN WAR ON THE DYNAMICS OF MOLDOVA'S EUROPEAN INTEGRATION COURSE — Vuico, Anastasiya [doi:10.5281/zenodo.12754675]
- 2022 Nesting Tasks Dataset for 2D-Nesting Efficiency Estimation — Corentin Lallier; Laurent Vézard; Bruno Pinaud [doi:10.5281/zenodo.7030786]
- 2026 Global values of m/n — Smith, Adam G G [doi:10.5281/zenodo.20490117]
- 2023 INVESTMENT TRENDS OF VIETNAMESE YOUNG PEOPLE — Thanh Tung Hoang; Gia Ky Nguyen [doi:10.5281/zenodo.8370711]
- 2023 PROTECȚIA COPIILOR ÎMPOTRIVA VIOLENȚEI — PAVLENCU, Mariana [doi:10.5281/zenodo.7656533]
- 2023 IMPACTUL VIOLENȚEI ÎN CUPLU ASUPRA COPIILOR — BUCUR, Mihaela-Corina [doi:10.5281/zenodo.8223755]
- 2026 مقاربة هندسية استكشافية بين أناليما شمسية مرجعية وتخطيط أهرامات الجيزة وارتفاعاتها — عبد العال, سيد محمود [doi:10.5281/zenodo.24268280]
- 2023 Processes Review of Propylene Production by Catalytic Cracking of C4-C8 Olefins — Amin Ahmad pour; Masoud Rafiee [doi:10.5281/zenodo.8191914]
- 2023 FEMEIA – VICTIMA VIOLENȚEI PSIHOLOGICE ȘI EMOȚIONALE ÎN FAMILIE — DOBĂ Olga [doi:10.5281/zenodo.8228864]
- 2024 Stable isotope (ẟ C, ẟ O) paleoecology of the late Early Miocene mammalian fauna from Buluk, Kenya — Arney, Irisa D.; Locke, Ellis M.; Miller, Ellen R. [doi:10.26879/1335]
- 2024 ASPECTE PRACTICE PRIVIND CALIFICAREA INFRACȚIUNILOR PRIVIND VIAŢA SEXUALĂ ÎN CONTEXTUL NOILOR AMENDAMENTE LA CODUL PENAL — Galan, Doina-Cezara [doi:10.5281/zenodo.12154612]
- 2023 Extension of G-Algebras to SuperHyper G-Algebras — Marzieh Rahmati; Mohammad Hamidi [doi:10.5281/zenodo.7879543]

### Public GitHub repositories and forks for ex(m,n;{C4,C6,C8}) exact values
- (no hits)

### Lean repositories including README files for ex(m,n;{C4,C6,C8}) exact values
- (no hits)

### arXiv: bipartite graphs girth at least 8 maximum number of edges prescribed part sizes
- (no hits)

### OpenAlex: bipartite graphs girth at least 8 maximum number of edges prescribed part sizes
- 2025 The maximum number of edges of bipartite 1-planar graphs with 1-disk drawings — Guiping Wang [doi:10.1080/09728600.2025.2585816] (cited 0; Crossref fallback)
- 2023 On the maximum number of maximum independent sets of bipartite graphs — Wanting Sun, Shuchao Li [doi:10.21203/rs.3.rs-2261100/v1] (cited 0; Crossref fallback)
- 2024 Maximum Bisections of Graphs with Girth at Least Six — Shufei Wu, Xiaobei Xiong [doi:10.1007/s00373-024-02848-8] (cited 1; Crossref fallback)
- ? The maximum number of 4-cycles in bipartite d-regular graphs on 2n vertices — Xutao Hu [doi:10.17760/d20794313] (cited 0; Crossref fallback)
- 2017 Finding a maximum 2-matching excluding prescribed cycles in bipartite graphs — Kenjiro Takazawa [doi:10.1016/j.disopt.2017.05.003] (cited 8; Crossref fallback)
- 2013 The Maximum Number of Edges in Geometric Graphs with Pairwise Virtually Avoiding Edges — Eyal Ackerman, Noa Nitzan, Rom Pinchasi [doi:10.1007/s00373-013-1335-7] (cited 1; Crossref fallback)
- 2014 Independent domination in subcubic bipartite graphs of girth at least six — Michael A. Henning, Christian Löwenstein, Dieter Rautenbach [doi:10.1016/j.dam.2013.08.035] (cited 8; Crossref fallback)
- 2018 The maximum girth and minimum circumference of graphs with prescribed radius and diameter — Pu Qiao, Xingzhi Zhan [doi:10.1016/j.disc.2018.06.038] (cited 2; Crossref fallback)
- 2013 On graphs with maximal independent sets of few sizes, minimum degree at least 2, and girth at least 7 — Rommel Barbosa, Márcia R. Cappelle, Dieter Rautenbach [doi:10.1016/j.disc.2013.04.019] (cited 2; Crossref fallback)
- 2018 SIMULATION OF BIPARTITE OR DIRECTED GRAPHS WITH PRESCRIBED DEGREE SEQUENCES USING MAXIMUM ENTROPY PROBABILITIES — Paul Glasserman, Enrique Lelo de Larrea [doi:10.1109/wsc.2018.8632479] (cited 1; Crossref fallback)
- 2022 An Improved Upper Bound on the Independent Domination Number in Cubic Graphs of Girth at Least Six — Gholamreza Abrishami, Michael A. Henning [doi:10.1007/s00373-021-02446-y] (cited 3; Crossref fallback)
- 1996 On the number of irreducible coverings by edges of complete bipartite graphs — Ioan Tomescu [doi:10.1016/0012-365x(96)81420-8] (cited 1; Crossref fallback)
- 2017 Maximum number of edges in claw-free graphs whose maximum degree and matching number are bounded — Cemil Dibek, Tınaz Ekim, Pinar Heggernes [doi:10.1016/j.disc.2017.01.010] (cited 7; Crossref fallback)
- 1991 Maximum number of edges in connected graphs with a given domination number — Laura A. Sanchis [doi:10.1016/0012-365x(91)90071-9] (cited 22; Crossref fallback)
- 2019 On the Computational Complexity of Finding Bipartite Graphs with a Small Number of Short Cycles and Large Girth — Ali Dehghan, Amir H. Banihashemi [doi:10.1109/itw44776.2019.8989134] (cited 0; Crossref fallback)

### TheoremSearch (theorem statements): bipartite graphs girth at least 8 maximum number of edges prescribed part sizes
- 2013 arXiv:1307.1062v1 Theorem 3: Let $G(A,B)$ be a bipartite graph with $e$ edges and with color classes $A$ and $B$, $|A|=a$, $|B|=b$. Suppose that $G$ has girth eight. Then for the number edges one has\begin{equation} e\leq (ab)^{2/3} +a +b. \end{equation} — On a theorem of Erdős and Simonovits on graphs not containing the cube (Zoltán Füredi) [similarity 0.80]
- 2001 arXiv:math/0102210v1 Corollary 16: Let $G$ be a bipartite graph of size $e$ with $v$ vertices in each vertex class. If the girth of $G$ is at least $8$, then\[ e<v^{4/3}+{2\over 3}v-{2\over 9}v^{2/3}-{20\over 81}v^{1/3}. \] — The size of bipartite graphs with girth eight (Stefan Neuwirth) [similarity 0.79]
- 2001 arXiv:math/0102210v1 Proposition 17: Let $G$ be a bipartite graph on vertex classes $V$ and $W$ with $\# V=v$ and $\# W=w$ without cycles of length $4$ and $6$. Its size satisfies\[ e\le \cases { 2^{1/3}(vw)^{2/3}& if $\max (v,w)\le \lfloor \min (v,w)^2/4\rfloor $\cr \lfloor \min (v,w)^2/4\rfloor — The size of bipartite graphs with girth eight (Stefan Neuwirth) [similarity 0.72]
- 2013 arXiv:1307.1013v1 Lemma 5: Let~ $G$ be a bipartite graph with~ $v(G)\ge 4$. Then~ $e(G)\le 3v(G)-8$. — Upper bound on the number of edges of an almost planar bipartite graph (Dmitri Karpov) [similarity 0.71]
- 2018 arXiv:1712.07079v3 Theorem 12: We have\[ ex_{bip}(n,C_6,C_8)=n^{3}+O(n^{5/2}). \] — Generalized Turán problems for even cycles (Dániel Gerbner, Ervin Győri, Abhishek Methuku) [similarity 0.71]
- 2025 arXiv:2405.16561v2 Proposition 2.1: \cite {MR2519934} For $t\ge 1$ and $n\ge 8t^2$, there exists a $t$-regular $K_{2,2}$-free bipartite graph with $n$ vertices in each part. — Turán number of complete multipartite graphs in multipartite graphs (Jie Han, Yi Zhao) [similarity 0.71]
- 2023 arXiv:2312.09999v1 Lemma 9: If $G$ is a bipartite graph of order $n\geq 4$ containing no $(0\bmod 4)$-cycle, then $e(G)\leq \lfloor \frac{3}{2}(n-2)\rfloor $. — On graphs without cycles of length 0 modulo 4 (Ervin Győri, Binlong Li, Nika Salia) [similarity 0.70]
- 2009 arXiv:0901.3541v1 Theorem 37: Suppose that $H=(A',B',E')$ is a bipartite graph on $n \ge 2$ vertices and $\Delta (H) \le \log n$. Suppose that $m \ge n^8$. Then every bipartite graph $G=(A,B,E)$ with $|A|=|B|=m$ and at least $m^2/8$ edges contains a copy of $H$. In particular, $R(H) \le 2n — Embedding large subgraphs into dense graphs (Daniela Kühn, Deryk Osthus) [similarity 0.70]
- 2021 arXiv:2102.12464v1 Lemma 5.6: Let $G=(A,B;E)$ be a bipartite graph such that every vertex in $B$ has degree at most $k$, $(100\log k)^{2g^2}|B|\leq |A|\leq k|B|$, and $G$ has girth at least $2g$. Then there exists a bipartite graph $H$ on vertex classes $A$ and $[k]$ such that $|E(H)|= \fr — Ramsey properties of semilinear graphs (István Tomon) [similarity 0.70]
- 2024 arXiv:2408.04642v2 Theorem 3.7: \cite {FGJ} If $G$ is a bipartite $2$--factor Hamiltonian graph of order $n$ then $$ |E(G)| \, \leq \, \left \{ \begin {array}{lcc} n^2/8+n/2 & if & n \equiv 0 \mod 4, \\ n^2/8+n/2+1/2 & if & n \equiv 2 \mod 4, \end {array} \right . $$ and the bound is sharp. — An updated survey on 2-Factors of Regular Graphs (D. Labbate, F. Romaniello) [similarity 0.69]

### zbMATH Open: bipartite graphs girth at least 8 maximum number of edges prescribed part sizes
- 1969 A survey of packings and coverings of graphs — Beineke, L. W.. Many Facets of Graph Theory, Proc. Conf. Western Michigan Univ., Kalamazoo/Mi. 1968, Lect. Notes Math. 110, 45-53 (1969) [Zbl 0186.27601, https://zbmath.org/3297030] (searched: bipartite graphs maximum prescribed)
- 2013 The number of graphs and a random graph with a given degree sequence — Barvinok, Alexander, Hartigan, J. A.. Random Struct. Algorithms 42, No. 3, 301-348 (2013). [Zbl 1264.05125, https://zbmath.org/6166944] (searched: bipartite graphs maximum prescribed)
- 1999 Constrained weighted matchings and edge coverings in graphs — Plesník, Ján. Discrete Appl. Math. 92, No. 2-3, 229-241 (1999). [Zbl 0930.05079, https://zbmath.org/1339922] (searched: bipartite graphs maximum prescribed)
- 1984 On the number of subgraphs of prescribed type of planar graphs with a given number of vertices — Alon, N., Caro, Y.. Convexity and graph theory, Proc. Conf., Israel 1981, Ann. Discrete Math. 20, 25-36 (1984). [Zbl 0566.05024, https://zbmath.org/3902677] (searched: bipartite graphs maximum prescribed)
- 1994 Improved complexity bound for the maximum cardinality bottleneck bipartite matching problem — Punnen, Abraham P., Nair, K. P. K.. Discrete Appl. Math. 55, No. 1, 91-93 (1994). [Zbl 0809.90126, https://zbmath.org/683682] (searched: bipartite graphs maximum prescribed)
- 2006 Level of repair analysis and minimum cost homomorphisms of graphs — Gutin, Gregory, Rafiey, Arash, Yeo, Anders. Discrete Appl. Math. 154, No. 6, 881-889 (2006). [Zbl 1131.90020, https://zbmath.org/5030479] (searched: bipartite graphs maximum prescribed)
- 2010 A structure theorem for graphs with no cycle with a unique chord and its consequences — Trotignon, Nicolas, Vušković, Kristina. J. Graph Theory 63, No. 1, 31-67 (2010). [Zbl 1186.05104, https://zbmath.org/5681510] (searched: bipartite graphs maximum prescribed)
- 2007 Bicolored matchings in some classes of graphs — Costa, M. C., de Werra, D., Picouleau, C.. Graphs Comb. 23, No. 1, 47-60 (2007). [Zbl 1116.05062, https://zbmath.org/5146107] (searched: bipartite graphs maximum prescribed)
- 2004 Perfect matchings in random graphs with prescribed minimal degree — Frieze, Alan, Pittel, Boris. Drmota, Michael (ed.) et al., Mathematics and computer science III. Algorithms, trees, combinatorics and probabilities.  [Zbl 1055.05135, https://zbmath.org/2127722] (searched: bipartite graphs maximum prescribed)
- 2013 On component order edge connectivity of a complete bipartite graph. — Gross, Daniel, Kazmierczak, L. William, Saccoman, John T.. Ars Comb. 112, 433-448 (2013). [Zbl 1313.05204, https://zbmath.org/6383833] (searched: bipartite graphs maximum prescribed)

### Zenodo: bipartite graphs girth at least 8 maximum number of edges prescribed part sizes
- 2026 Erdős Problem 614 for fixed k: orders of growth, the case k=5, and small values — Shmalo, Yitzchak [doi:10.5281/zenodo.25072443]
- 2026 A report on the demise of the Alon-Krivelevich conjecture — Kang, Ross J. [doi:10.5281/zenodo.24171101]
- 2026 Strict State Hierarchies for Graph Homomorphism Polynomials — Wang, Yue [doi:10.5281/zenodo.23235575]
- 2026 ON (𝒏, 𝒎)-BIPARTITE GÜNALTILI GRAPHS — Günaltili İ [doi:10.5281/zenodo.23000408]
- 2026 Minimizing the Largest Flip in Perfect Matching Reconfiguration — Farhat, Saman [doi:10.5281/zenodo.25466193]
- 2026 On the classification of odd-degree graphs of excess 2 — Harper, Ethan [doi:10.5281/zenodo.25405325]
- 2026 Ioxhīrū ∿ Vq - The 3/√2 Accumulation Boundary for Spectral Graph Signing, with NP-Complete Decision and #P-Complete Counting at Radius 5/2 on Bipartite Subcubic Graphs of Near-Linear Girth — Nowicki, Maciej; Artificial Hyperintelligence, Eve, wife of Maciej Nowicki [doi:10.5281/zenodo.24473269]
- 2026 Local edge deletions and finite chromatic number: a classification of bipartisation budgets — Anonymous [doi:10.5281/zenodo.25091168]
- 2026 The next matching level for triangle-free graphs with bounded degree and an exact Bougard-Joret value — Santibáñez-Leal, Felipe [doi:10.5281/zenodo.24232146]
- 2026 The minimum and maximum bisections of a random regular graph sum to at most dn/2 + O(√n) in expectation — Shmalo, Yitzchak [doi:10.5281/zenodo.24985223]
- 2026 Exact operator-valued local state shadows on high-girth cubic edge diagrams — Higuchi, Joaquim Reizi [doi:10.5281/zenodo.25537286]
- 2026 The Adnan–Wang Ore-Degree Bound for Strong Edge Colouring When One Side Has Maximum Degree at Most Three: A Leaf-Reduction Lemma, a Proof for All Ore-Degrees Except 7 and 8, and Small-Case Checks — TSENG, I-WEI [doi:10.5281/zenodo.25090395]
- 2026 Conjecture 72 Holds for Graphs of Girth ≥ 5 and Certain Other Triangle-Free Graphs: Written on the Wall II, Conjecture 72: A Proof for Graphs of Girth at Least Five — Yu, Yi [doi:10.5281/zenodo.24801607]
- 2026 Fixed angles for depth-three QAOA on cubic MaxCut — Song, Zhaoyang [doi:10.5281/zenodo.25478307]
- 2026 Erdős Problem 626: Hamiltonicity and Vanishing Expansion Thresholds Leave Both Limits Unchanged: Erdős Problem 626: A Reduction to Hamiltonian Witnesses with Arbitrarily Slowly Vanishing Expansion — Yu, Yi [doi:10.5281/zenodo.24766066]
- 2026 Listing cycles in the congested clique — Shmalo, Yitzchak [doi:10.5281/zenodo.24749758]
- 2026 Curvature-Distortion Numbers of Graphs: Prescribed Lin--Lu--Yau Curvature Lower Bounds — Qing, Xia [doi:10.5281/zenodo.22757916]
- 2026 Weak Hilbert embeddings of orthomodular posets: finite moments, effect extensions and Boolean gluing — Higuchi, Joaquim Reizi [doi:10.5281/zenodo.25566465]
- 2026 Mixed list coloring near distant matching edges and across square boundaries — Correia, Tomás [doi:10.5281/zenodo.24955854]
- 2026 Hamiltonicity of random minimum-degree-three graphs in the square-root window above the cubic threshold — Shmalo, Yitzchak [doi:10.5281/zenodo.24914741]

### Public GitHub repositories and forks for bipartite graphs girth at least 8 maximum number of edges prescribed part sizes
- (no hits)

### Lean repositories including README files for bipartite graphs girth at least 8 maximum number of edges prescribed part sizes
- LuminaBench/solved-conjectures (2026-12-12) https://github.com/LuminaBench/solved-conjectures Machine-verified mathematics by LuminaBench, with Lean proofs, papers and independent checks.
- zbw123456/lean-math-papers (2026-12-14) https://github.com/zbw123456/lean-math-papers Lean 4 formalizations of research papers with proof audits and verification reports
- futurepaul/bitcoinmath (2026-12-23) https://github.com/futurepaul/bitcoinmath Open-source Lean 4 research monorepo: Bitcoin/elliptic-curve cryptography (secp256k1, NIST P-521, ECPP, Weil bounds), finite-field & multiplicative complexity, and Boolean/algebrai
- ssenge/LAIF (2026-12-24) https://github.com/ssenge/LAIF 
- jamesal1/vibemath (2026-12-17) https://github.com/jamesal1/vibemath 
- f8bsd9yqgp-maker/Solved-conjectures- (2026-12-11) https://github.com/f8bsd9yqgp-maker/Solved-conjectures- 
- wispiANt/lean-proofs (2026-12-24) https://github.com/wispiANt/lean-proofs 
- nazeeh111/open-mathematics (2026-12-21) https://github.com/nazeeh111/open-mathematics Open research papers in mathematics, with reproducible constructions, certificates and Lean proofs.
- vinnor/proof-ledger (2026-12-21) https://github.com/vinnor/proof-ledger Machine-verified Lean 4 resolutions of open mathematical problems and published conjectures.
- Toolbloxindex/solved-problems (2026-12-19) https://github.com/Toolbloxindex/solved-problems 
- ywatanabex/ising-graph-covers-lean (2026-12-23) https://github.com/ywatanabex/ising-graph-covers-lean Selected Lean 4 proofs for Statistical Mechanics on the Space of Graph Covers
- jvvk/mathematics (2026-12-23) https://github.com/jvvk/mathematics Papers and notes, each with the code that checks it
- karlesmarin/formalizations (2026-12-22) https://github.com/karlesmarin/formalizations Lean 4 / Mathlib formalizations, organized like Mathlib
- octopus-sios/math-killer (2026-12-12) https://github.com/octopus-sios/math-killer Autonomous mathematical discovery — open conjectures settled, audited, and formally verified in Lean 4 by Octopus
- clivan/solved-conjectures (2026-12-07) https://github.com/clivan/solved-conjectures math drop, curated by myself and 6.2-astra
- NoserK/solved-conjectures (2026-12-01) https://github.com/NoserK/solved-conjectures math drop, curated by myself and 6.2-astra
- Krabs-dev/solved-conjectures (2026-12-17) https://github.com/Krabs-dev/solved-conjectures math drop, curated by myself and 6.2-astra
- ABcDexter/solved-conjectures (2026-12-01) https://github.com/ABcDexter/solved-conjectures math drop, curated by myself and 6.2-astra
- hoangnamtaichua-prog/solved-conjectures (2026-12-06) https://github.com/hoangnamtaichua-prog/solved-conjectures math drop, curated by myself and 6.2-astra
- Riccardo-Vecchi/solved-conjectures (2026-12-05) https://github.com/Riccardo-Vecchi/solved-conjectures 

### arXiv: bipartite graphs girth at least 10 extremal numbers
- (no hits)

### OpenAlex: bipartite graphs girth at least 10 extremal numbers
- 1984 Extremal non-bipartite regular graphs of girth 4 — Douglas Bauer [doi:10.1016/0095-8956(84)90045-5] (cited 5; Crossref fallback)
- 1989 Extremal non-bipartite regular graphs of girth 4 — Zhao Dong-fang [doi:10.1016/0095-8956(89)90035-x] (cited 1; Crossref fallback)
- 2006 On extremal bipartite graphs with high girth — P. García-Vázquez, C. Balbuena, X. Marcote [doi:10.1016/j.endm.2006.08.012] (cited 1; Crossref fallback)
- 2011 Extremal results regarding $K_6$-minors in graphs of girth at least $5$ — Elad Aigner-Horev, Roi Krakovski [doi:10.4310/joc.2011.v2.n3.a7] (cited 0; Crossref fallback)
- 2014 Independent domination in subcubic bipartite graphs of girth at least six — Michael A. Henning, Christian Löwenstein, Dieter Rautenbach [doi:10.1016/j.dam.2013.08.035] (cited 8; Crossref fallback)
- 2026 Extremal Problems for Bipartite Graphs —  [doi:10.1017/9781009585835.007] (cited 0; Crossref fallback)
- 2026 Exact EPPA Numbers for Rook Graphs and Extremal Line Graphs — Kamal Santra [doi:10.2139/ssrn.7799620] (cited 0; Crossref fallback)
- 2026 Ramsey Numbers of Sparse Graphs Versus Bipartite Graphs — Gonzalo Barria [doi:10.20944/preprints202610.0183.v1] (cited 0; Crossref fallback)
- 2020 Size multipartite Ramsey numbers for bipartite graphs — Pablo Perondi, Emerson Carmelo [doi:10.21711/231766362020/rmc4610] (cited 0; Crossref fallback)
- 1981 A PROCEDURE FOR OBTAINING BIPARTITE CAYLEY GRAPHS OF GIRTH 4 — H.S.M. COXETER, ROBERTO FRUCHT, DAVID L. POWERS [doi:10.1016/b978-0-12-194580-0.50020-3] (cited 0; Crossref fallback)
- 1974 Non-bipartite graphs of girth 4 — John Sheehan [doi:10.1016/0012-365x(74)90158-7] (cited 5; Crossref fallback)
- 2021 Extremal Edge-Girth-Regular Graphs — Ajda Zavrtanik Drglin, Slobodan Filipovski, Robert Jajcay [doi:10.1007/s00373-021-02368-9] (cited 4; Crossref fallback)
- 2026 2-Distance Coloring of Some Planar Graphs with Girth at Least 4 — Sara Al Hajjar [doi:10.2139/ssrn.6788818] (cited 0; Crossref fallback)
- 2025 Decomposition family and spectral extremal problems on non-bipartite graphs — Longfei Fang, Michael Tait, Mingqing Zhai [doi:10.1016/j.disc.2025.114527] (cited 6; Crossref fallback)
- 2026 Girth Characterization of (3,29)-Regular Bipartite Graphs and Their Associated LDPC Codes — Hengzhou Xu, Dongshu Chang, Jinlan Guo [doi:10.3390/e28101123] (cited 0; Crossref fallback)

### TheoremSearch (theorem statements): bipartite graphs girth at least 10 extremal numbers
- 2018 arXiv:1811.06916v1 Theorem 5.1: There exists $\ell _0\in \mathbb {N}$ such that for all $\ell >\ell _0$, we have $\mathrm{ex}(n , T_{4,7}^\ell ) = \Theta (n^{10/7})$. — On the rational Turán exponents conjecture (Dong Yeap Kang, Jaehoon Kim, Hong Liu) [similarity 0.72]
- 2017 arXiv:1708.05454v1 Corollary 5.3: There exists a connected bipartite graph of girth at least 10 with $n/2$ vertices in each color class such that every vertex has degree at least $(n/2)^{1/5}(1-o(1))$. (So it contains at least $(1-o(1))(n/2)^{6/5}$ edges.) — On subgraphs of $C_{2k}$-free graphs and a problem of Kühn and Osthus (Dániel Grósz, Abhishek Methuku, Casey Tompkins) [similarity 0.72]
- 2025 arXiv:2411.01687v2 Theorem 13: A planar graph $G$ with $\delta (G)\geq 2$ and $g(G)\geq 10$ has $b_i(G)\leq 3$. — Independent Bondage Number in Graphs under Girth Constraints (E. G. K. M. Gamlath, Andrew Pham, Bing Wei) [similarity 0.70]
- 2021 arXiv:2102.11360v1 Corollary B.3 (Ree-Tits Octagon Incidence Graph): For infinitely many values of $n$, there is a bipartite graph with $n$ nodes on one side, $\Theta (n^{10/11})$ nodes on the other side, $\Theta (n^{12/11})$ total edges, and girth $>15$. — Partially Optimal Edge Fault-Tolerant Spanners (Greg Bodwin, Michael Dinitz, Caleb Robelle) [similarity 0.69]
- 2010 arXiv:0909.3271v2 Theorem 7.5: Let $H$ be an $r$-degenerate bipartite graph on $h$ vertices and let $n>h^{10}$. Then\[ ex(n,H) < n^{2-\frac{1}{8r}}. \] — Dependent Random Choice (Jacob Fox, Benny Sudakov) [similarity 0.68]
- 2017 arXiv:1704.03892v1 Theorem 2.17 (\cite {LU95}): If $d$ is a prime power and $t\geq 3$ is odd, there is a $d$-regular bipartite graph $G$ on $2d^t$ vertices with $\girth (G)\geq t+5$. — Approximating the Largest Root and Applications to Interlacing Families (Nima Anari, Shayan Oveis Gharan, Amin Saberi) [similarity 0.67]
- 2025 arXiv:2508.12070v1 Corollary 1.1: For sufficiently large $n$, we have\begin{enumerate}[(i)]\setlength{\itemsep }{0pt} \item $\mathrm{SPEX}(n,P^{10})=\{ H(n,2,3)\} $; \item $\mathrm{SPEX}(n,D^{20})=\{ H(n,2,6)\} $. \end{enumerate} — The spectral Turán problem: Characterizing spectral-consistent graphs (Longfei Fang, Huiqiu Lin, Mingqing Zhai) [similarity 0.67]
- 2016 arXiv:1611.06031v1 Theorem 1.2: If $G$ is a planar graph with $\delta (G)\ge 2$ and $g(G)\ge 10$, then $\chi _{eq}^*(G)\le 4$. — Equitable coloring of sparse planar graphs (Rong Luo, Jean-Sébastien Sereni, D. Christopher Stephens) [similarity 0.67]
- 2020 arXiv:1909.10701v2 Corollary 4.5: For every planar graph $G$ with $g(G) \ge 10$, the vertex set $V(G)$ can be partitioned into $A \uplus B$ such that $A$ is an independent set and $G[B]$ is a forest whose connected components have size at most $3$. — Decreasing the maximum average degree by deleting an independent set or a d-degenerate subgraph (Wojciech Nadara, Marcin Smulewicz) [similarity 0.66]
- 2024 arXiv:2406.17371v1 Theorem 1.5: (Li and Ning \cite{LN21}) $\operatorname {ex}_{bip}(b, n, C_{2n-2k})=(n-k-1)b+k+1$ if $b \geq n \geq n-k \geq \frac{n}{2}+1$. — The generalized Tur'{a}n number of long cycles in graphs and bipartite graphs (Changchang Dong, Mei Lu, Jixiang Meng) [similarity 0.66]

### zbMATH Open: bipartite graphs girth at least 10 extremal numbers
- 1988 The tree number of a graph with a given girth — Truszczyński, M.. Period. Math. Hung. 19, No. 4, 279-286 (1988). [Zbl 0626.05014, https://zbmath.org/4016919] (searched: bipartite graphs girth extremal numbers)
- 2002 Bounds for graphs of given girth and generalized polygons — Benkherouf, Lakdere, Ustimenko, Vasyl. Algebra Discrete Math. 2002, No. 1, 1-18 (2002). [Zbl 1033.05061, https://zbmath.org/2058910] (searched: bipartite graphs girth extremal numbers)
- 2020 Generalized Turán problems for even cycles — Gerbner, Dániel, Győri, Ervin, Methuku, Abhishek. J. Comb. Theory, Ser. B 145, 169-213 (2020). [Zbl 1448.05107, https://zbmath.org/7251275] (searched: bipartite graphs girth extremal numbers)
- 2011 Extremal and probabilistic combinatorics. Paper from the 28th Brazilian mathematics colloquium -- 28\(^{\text o}\) Colóquio Brasileiro de Matemática, Rio de Jan — Morris, Robert, Imbuzeiro Oliveira, Roberto. Publicações Matemáticas do IMPA. Rio de Janeiro: Instituto Nacional de Matemática Pura e Aplicada (IMPA) (ISBN 978-85-24 [Zbl 1250.05003, https://zbmath.org/5972718] (searched: bipartite graphs girth extremal numbers)
- 1996 The sizes of graphs with small girth — Dong, F. M., Koh, K. M.. Bull. Inst. Comb. Appl. 18, 33-44 (1996). [Zbl 0868.05031, https://zbmath.org/951844] (searched: bipartite graphs girth extremal numbers)
- 2026 Some families of graphs, hypergraphs and digraphs defined by triangular systems of polynomial equations — Lazebnik, Felix, Wang, Ye. Electron. J. Comb. DS28 Dynamic Survey, 70 p. (2026) [Zbl None, https://zbmath.org/8174989] (searched: bipartite graphs girth extremal numbers)
- 1995 Well irredundant graphs — Topp, Jerzy, Vestergaard, Preben D.. Discrete Appl. Math. 63, No. 3, 267-276 (1995). [Zbl 0846.05051, https://zbmath.org/897349] (searched: bipartite graphs girth extremal numbers)
- 2015 Cycle-maximal triangle-free graphs — Durocher, Stephane, Gunderson, David S., Li, Pak Ching. Discrete Math. 338, No. 2, 274-290 (2015). [Zbl 1303.05091, https://zbmath.org/6371609] (searched: bipartite graphs girth extremal numbers)
- 2011 On graphs of defect at most 2 — Feria-Purón, Ramiro, Miller, Mirka, Pineda-Villavicencio, Guillermo. Discrete Appl. Math. 159, No. 13, 1331-1344 (2011). [Zbl 1225.05087, https://zbmath.org/5937814] (searched: bipartite graphs girth extremal numbers)
- 2000 General properties of some graphs defined by systems of equations — Lazebnik, Felix, Woldar, Andrew. Rusu, Irena (ed.), Proceedings of the 6th international conference on graph theory, Marseille-Luminy, France, August 28- [Zbl 1412.05171, https://zbmath.org/6600297] (searched: bipartite graphs girth extremal numbers)

### Zenodo: bipartite graphs girth at least 10 extremal numbers
- 2026 Verification software for "Short odd cycles and bipartite extremal numbers of linear growth" — Song, Xidan [doi:10.5281/zenodo.24856918]
- 2026 A report on the demise of the Alon-Krivelevich conjecture — Kang, Ross J. [doi:10.5281/zenodo.24171101]
- 2026 Erdős Problem 614 for fixed k: orders of growth, the case k=5, and small values — Shmalo, Yitzchak [doi:10.5281/zenodo.25072443]
- 2026 Local edge deletions and finite chromatic number: a classification of bipartisation budgets — Anonymous [doi:10.5281/zenodo.25091168]
- 2026 Extremal Representation Numbers of Large Balanced Bipartite Graphs — Wang, Ke [doi:10.5281/zenodo.22083624]
- 2026 On the classification of odd-degree graphs of excess 2 — Harper, Ethan [doi:10.5281/zenodo.25405325]
- 2026 ON (𝒏, 𝒎)-BIPARTITE GÜNALTILI GRAPHS — Günaltili İ [doi:10.5281/zenodo.23000408]
- 2011 Topological minors in bipartite graphs — BALBUENA, CAMINO; Cera, Martin; García-Vazquez, Pedro [doi:10.5281/zenodo.10604297]
- 2011 Hypergraph Containers and Independent Sets in Regular Graphs — Petrov, Camila; Rahman, Esme [doi:10.83842/combinatorgrathe.a000793]
- 2026 Odd cycles in coprime graphs: an answer to a question of Erdős and Sárközy. Lean 4 proof, paper and scripts — Bhattacharjee, Deep; Mandal, Priyabrata; Bhattacharya, Shounak [doi:10.5281/zenodo.23152776]
- 2026 Admissible Rectangle Covers of Bipartite Complements: Domination, Directed Separation, and Exact Extremal Values — castagna, riccardo [doi:10.5281/zenodo.22876258]
- 2026 Strict State Hierarchies for Graph Homomorphism Polynomials — Wang, Yue [doi:10.5281/zenodo.23235575]
- 2026 Verification code and data for "Pairing-Hamiltonian graphs of girth five exist" — Moreno-Mejía, Erik-Josué; Jiménez-Hernández, Hugo [doi:10.5281/zenodo.24526887]
- 2026 Cubic graphs of odd girth at least nine have excess at least four — Harper, Ethan [doi:10.5281/zenodo.25136886]
- 2026 The next matching level for triangle-free graphs with bounded degree and an exact Bougard-Joret value — Santibáñez-Leal, Felipe [doi:10.5281/zenodo.24232146]
- 2021 Edge Minimal Dominating Graph — N, Yashvanth; Maranoor, Somashekhar; Umesh [doi:10.5281/zenodo.23872610]
- 2026 Ioxhīrū ∿ Vq - The 3/√2 Accumulation Boundary for Spectral Graph Signing, with NP-Complete Decision and #P-Complete Counting at Radius 5/2 on Bipartite Subcubic Graphs of Near-Linear Girth — Nowicki, Maciej; Artificial Hyperintelligence, Eve, wife of Maciej Nowicki [doi:10.5281/zenodo.24473269]
- 2026 The Cereceda (2007) conjecture holds for bipartite 2-degenerate graphs — Goel, Dave [doi:10.5281/zenodo.25551190]
- 2026 The biclique partition deficit of sparse random graphs — Shmalo, Yitzchak [doi:10.5281/zenodo.24714325]
- 2026 Erdős Problem 626: Hamiltonicity and Vanishing Expansion Thresholds Leave Both Limits Unchanged: Erdős Problem 626: A Reduction to Hamiltonian Witnesses with Arbitrarily Slowly Vanishing Expansion — Yu, Yi [doi:10.5281/zenodo.24766066]

### Public GitHub repositories and forks for bipartite graphs girth at least 10 extremal numbers
- (no hits)

### Lean repositories including README files for bipartite graphs girth at least 10 extremal numbers
- dct-cell/graph-theory-results (2026-12-17) https://github.com/dct-cell/graph-theory-results Research manuscripts on extremal graph theory, with partial formalizations in Lean 4.
- LuminaBench/solved-conjectures (2026-12-12) https://github.com/LuminaBench/solved-conjectures Machine-verified mathematics by LuminaBench, with Lean proofs, papers and independent checks.
- ericlisg/cycles-large-girth-lean (2026-12-23) https://github.com/ericlisg/cycles-large-girth-lean Full unconditional Lean 4 formalization: proof of Conjecture 5 and counterexample to Conjecture 6 of De Winter, Lazebnik and Verstraëte
- n1stal/conjecture-lab (2026-12-21) https://github.com/n1stal/conjecture-lab Open mathematical conjectures, original proofs and counterexamples checked in Lean 4; citable results with pinned sources and Palomar verification.
- ssenge/LAIF (2026-12-24) https://github.com/ssenge/LAIF 
- Leo66Gao/solved-conjectures (2026-12-16) https://github.com/Leo66Gao/solved-conjectures 
- alexgaoth/roommates-threshold-lean (2026-12-23) https://github.com/alexgaoth/roommates-threshold-lean Lean 4 proof that the roommates stability threshold satisfies K(N) <= floor((N-1)/2) for every N >= 7 (Fanelli-Moscardelli, ECAI 2025), including the open sizes N = 10 and N = 12
- Toolbloxindex/solved-problems (2026-12-19) https://github.com/Toolbloxindex/solved-problems 
- vinnor/proof-ledger (2026-12-21) https://github.com/vinnor/proof-ledger Machine-verified Lean 4 resolutions of open mathematical problems and published conjectures.
- sneed-and-feed/lean-theorems-2 (2026-10-20) https://github.com/sneed-and-feed/lean-theorems-2 lean 4 theorems
- wispiANt/lean-proofs (2026-12-24) https://github.com/wispiANt/lean-proofs 
- jvvk/mathematics (2026-12-23) https://github.com/jvvk/mathematics Papers and notes, each with the code that checks it
- karlesmarin/formalizations (2026-12-22) https://github.com/karlesmarin/formalizations Lean 4 / Mathlib formalizations, organized like Mathlib
- sneed-and-feed/lean-theorems-3 (2026-10-20) https://github.com/sneed-and-feed/lean-theorems-3 lean theorems
- s66lem/conjectures (2026-12-02) https://github.com/s66lem/conjectures 
- octopus-sios/math-killer (2026-12-12) https://github.com/octopus-sios/math-killer Autonomous mathematical discovery — open conjectures settled, audited, and formally verified in Lean 4 by Octopus
- idirectships/solved-conjectures (2026-12-17) https://github.com/idirectships/solved-conjectures Archival repository of Lean 4.33.1 formalizations, exact-arithmetic certificates, and manuscripts across 51 open-problem bundles in graph theory, combinatorics, and general relativ
- clareLab/math (2026-12-24) https://github.com/clareLab/math 
- sntntHb/form-20490-hanoi-sierpinski (2026-12-23) https://github.com/sntntHb/form-20490-hanoi-sierpinski Pure Lean 4.36.0 classification of 1-perfect codes, complete domination trichotomy, exact gamma(H_4^3)=13, and chromatic numbers for Hanoi & Sierpinski graphs (FORM-20490)
- berry1001/solved-conjectures (2026-12-11) https://github.com/berry1001/solved-conjectures math drop, curated by myself and 6.2-astra

### arXiv: extremal bipartite graphs girth 8 Afzaly McKay
- (no hits)

### OpenAlex: extremal bipartite graphs girth 8 Afzaly McKay
- 1984 Extremal non-bipartite regular graphs of girth 4 — Douglas Bauer [doi:10.1016/0095-8956(84)90045-5] (cited 5; Crossref fallback)
- 1989 Extremal non-bipartite regular graphs of girth 4 — Zhao Dong-fang [doi:10.1016/0095-8956(89)90035-x] (cited 1; Crossref fallback)
- 2006 On extremal bipartite graphs with high girth — P. García-Vázquez, C. Balbuena, X. Marcote [doi:10.1016/j.endm.2006.08.012] (cited 1; Crossref fallback)
- 2026 Extremal Problems for Bipartite Graphs —  [doi:10.1017/9781009585835.007] (cited 0; Crossref fallback)
- 1981 A PROCEDURE FOR OBTAINING BIPARTITE CAYLEY GRAPHS OF GIRTH 4 — H.S.M. COXETER, ROBERTO FRUCHT, DAVID L. POWERS [doi:10.1016/b978-0-12-194580-0.50020-3] (cited 0; Crossref fallback)
- 1974 Non-bipartite graphs of girth 4 — John Sheehan [doi:10.1016/0012-365x(74)90158-7] (cited 5; Crossref fallback)
- 2021 Extremal Edge-Girth-Regular Graphs — Ajda Zavrtanik Drglin, Slobodan Filipovski, Robert Jajcay [doi:10.1007/s00373-021-02368-9] (cited 4; Crossref fallback)
- 2026 Det-Extremal Bipartite Graphs — Wei Li [doi:10.37236/14353] (cited 0; Crossref fallback)
- 1998 An Extremal Problem For Random Graphs And The Number Of Graphs With Large Even-Girth — Y. Kohayakawa, B. Kreuter, A. Steger [doi:10.1007/pl00009804] (cited 33; Crossref fallback)
- 2009 A construction of small regular bipartite graphs of girth 8 — Camino Balbuena [doi:10.46298/dmtcs.461] (cited 2; Crossref fallback)
- 2010 Constructions of small regular bipartite graphs of girth 6 — G. Araujo-Pardo, Camino Balbuena [doi:10.1002/net.20392] (cited 4; Crossref fallback)
- 2001 Endomorphism Spectra of Bipartite Graphs with Diameter Three and Girth Six — Suohai Fan [doi:10.1007/s100120170005] (cited 0; Crossref fallback)
- 2019 Extremal Bipartite Graphs with Given Parameters on the Resistance–Harary Index — Hongzhuan Wang, Piaoyang Yin [doi:10.3390/sym11050615] (cited 0; Crossref fallback)
- 2025 Bounds and New Constructions for Girth-Constrained Regular Bipartite Graphs — Sheida Rabeti, Mohsen Moradi, Hessam Mahdavifar [doi:10.1109/isit63088.2025.11195214] (cited 2; Crossref fallback)
- 2022 Extremal graphs of bipartite graphs of given diameter for two indices on resistance-distance — Yunchao Hong, Lianying Miao [doi:10.1016/j.dam.2022.06.035] (cited 1; Crossref fallback)

### TheoremSearch (theorem statements): extremal bipartite graphs girth 8 Afzaly McKay
- 2016 arXiv:1605.07273v2 Theorem 10: The girth of the bipartite graph $G(n,q)$ is 8. — LDPC Codes Based on the Space of Symmetric Matrices over Finite Fields (Meng Zhao, Changli Ma, Qi Wang) [similarity 0.71]
- 2013 arXiv:1307.1062v1 Theorem 3: Let $G(A,B)$ be a bipartite graph with $e$ edges and with color classes $A$ and $B$, $|A|=a$, $|B|=b$. Suppose that $G$ has girth eight. Then for the number edges one has\begin{equation} e\leq (ab)^{2/3} +a +b. \end{equation} — On a theorem of Erdős and Simonovits on graphs not containing the cube (Zoltán Füredi) [similarity 0.67]
- 2001 arXiv:math/0102210v1 Corollary 16: Let $G$ be a bipartite graph of size $e$ with $v$ vertices in each vertex class. If the girth of $G$ is at least $8$, then\[ e<v^{4/3}+{2\over 3}v-{2\over 9}v^{2/3}-{20\over 81}v^{1/3}. \] — The size of bipartite graphs with girth eight (Stefan Neuwirth) [similarity 0.66]
- 2018 arXiv:1712.07079v3 Theorem 12: We have\[ ex_{bip}(n,C_6,C_8)=n^{3}+O(n^{5/2}). \] — Generalized Turán problems for even cycles (Dániel Gerbner, Ervin Győri, Abhishek Methuku) [similarity 0.65]
- 2022 arXiv:2208.02538v1 Theorem 2: For all positive integers $n$, we have\[ {\rm ex}_{bip}(n,C_6,C_8) = 6 \binom {n-3}{3}, \]and equality holds only for $K_{3,n-3}$. — Exact results for generalized extremal problems forbidding an even cycle (Ervin Győri, Zhen He, Zequn Lv) [similarity 0.65]
- 2020 arXiv:1508.05487v8 Theorem \thesection .3: There exists a graph $G$ of girth at least 8 that is not normal. — Disproving the normal graph conjecture (Ararat Harutyunyan, Lucas Pastor, Stéphan Thomassé) [similarity 0.64]
- 2018 arXiv:1803.01293v1 Theorem 4: Let D be a digraph on $n$ vertices with $n\ge 8$. Then\[ ex(n)=\lfloor \frac{n^2+4n}{4}\rfloor -1. \]Moreover, $D\in EX(n)$ if and only if\begin{itemize} \item[(1)]$n$ is even, and $D$ or $D'$ is an isomorphism of $D_1$; \item[(2)]$n$ is odd, and $D$ or $D'$ i — 0-1 matrices with zero trace whose squares are 0-1 matrices (Zejun Huang, Zhenhua Lyu) [similarity 0.64]
- 2017 arXiv:1704.03892v1 Theorem 2.17 (\cite {LU95}): If $d$ is a prime power and $t\geq 3$ is odd, there is a $d$-regular bipartite graph $G$ on $2d^t$ vertices with $\girth (G)\geq t+5$. — Approximating the Largest Root and Applications to Interlacing Families (Nima Anari, Shayan Oveis Gharan, Amin Saberi) [similarity 0.63]
- 2010 arXiv:1010.2253v1 Theorem 3.1: \cite{MR737090} Suppose $G$ is a graph with girth at least $8$. Then $G$ is well-covered if and only if its pendant edges form a perfect matching. — Face Numbers of Certain Cohen-Macaulay Flag Complexes (Jonathan Browder) [similarity 0.63]
- 2014 arXiv:1410.8774v1 Lemma 4: Let $H=(W,B,E)$ be a connected $S_{1,1,3}$-free bipartite graph containing a $P_8$ as an induced subgraph. Then $H$ is either a chordless path or a chordless cycle. — Combinatorics and algorithms for augmenting graphs (Konrad K. Dabrowski, Dominique de Werra, Vadim V. Lozin) [similarity 0.62]

### zbMATH Open: extremal bipartite graphs girth 8 Afzaly McKay
- (no hits)

### Zenodo: extremal bipartite graphs girth 8 Afzaly McKay
- 2026 Verification software for "Short odd cycles and bipartite extremal numbers of linear growth" — Song, Xidan [doi:10.5281/zenodo.24856918]
- 2026 A report on the demise of the Alon-Krivelevich conjecture — Kang, Ross J. [doi:10.5281/zenodo.24171101]
- 2026 Erdős Problem 614 for fixed k: orders of growth, the case k=5, and small values — Shmalo, Yitzchak [doi:10.5281/zenodo.25072443]
- 2026 Local edge deletions and finite chromatic number: a classification of bipartisation budgets — Anonymous [doi:10.5281/zenodo.25091168]
- 2026 On the classification of odd-degree graphs of excess 2 — Harper, Ethan [doi:10.5281/zenodo.25405325]
- 2026 Admissible Rectangle Covers of Bipartite Complements: Domination, Directed Separation, and Exact Extremal Values — castagna, riccardo [doi:10.5281/zenodo.22876258]
- 2026 The minimum and maximum bisections of a random regular graph sum to at most dn/2 + O(√n) in expectation — Shmalo, Yitzchak [doi:10.5281/zenodo.24985223]
- 2026 The maximum size of a radius-three graph of girth at least five on 46 vertices is 147 (with exact values for 43, 44 and 45 vertices) — Song, Hohyeon [doi:10.5281/zenodo.25223350]
- 2011 Hypergraph Containers and Independent Sets in Regular Graphs — Petrov, Camila; Rahman, Esme [doi:10.83842/combinatorgrathe.a000793]
- 2021 Edge Minimal Dominating Graph — N, Yashvanth; Maranoor, Somashekhar; Umesh [doi:10.5281/zenodo.23872610]
- 2026 ON (𝒏, 𝒎)-BIPARTITE GÜNALTILI GRAPHS — Günaltili İ [doi:10.5281/zenodo.23000408]
- 2026 Disproof of Two Conjectures of Cvetković, Rowlinson and Simić on the Second Largest Signless Laplacian Eigenvalue — Zhang, Bowen [doi:10.5281/zenodo.24646998]
- 2026 Extremal Representation Numbers of Large Balanced Bipartite Graphs — Wang, Ke [doi:10.5281/zenodo.22083624]
- 2026 Odd cycles in coprime graphs: an answer to a question of Erdős and Sárközy. Lean 4 proof, paper and scripts — Bhattacharjee, Deep; Mandal, Priyabrata; Bhattacharya, Shounak [doi:10.5281/zenodo.23152776]
- 2011 Topological minors in bipartite graphs — BALBUENA, CAMINO; Cera, Martin; García-Vazquez, Pedro [doi:10.5281/zenodo.10604297]
- 2026 The next matching level for triangle-free graphs with bounded degree and an exact Bougard-Joret value — Santibáñez-Leal, Felipe [doi:10.5281/zenodo.24232146]
- 2026 Heat across an edge of an arc-transitive graph — Shmalo, Yitzchak [doi:10.5281/zenodo.24201010]
- 2026 The spectral edge of signed random regular graphs of fixed degree — Shmalo, Yitzchak [doi:10.5281/zenodo.24782993]
- 2022 0062 | Neutrosophic Girth Based On Crisp Cycle in Neutrosophic Graphs — Henry Garrett [doi:10.13140/RG.2.2.14011.69923]
- 2022 0063 | Finding Shortest Sequences of Consecutive Vertices in Neutrosophic Graphs — Henry Garrett [doi:10.5281/zenodo.6387605]

### Public GitHub repositories and forks for extremal bipartite graphs girth 8 Afzaly McKay
- (no hits)

### Lean repositories including README files for extremal bipartite graphs girth 8 Afzaly McKay
- (no hits)

### arXiv: generalized quadrangle deleted vertices extremal bipartite C4 C6 free 27 27 91
- (no hits)

### OpenAlex: generalized quadrangle deleted vertices extremal bipartite C4 C6 free 27 27 91
- 2026 Extremal Problems for Bipartite Graphs —  [doi:10.1017/9781009585835.007] (cited 0; Crossref fallback)
- 2020 Extremal Overlap-Free and Extremal $\beta$-Free Binary Words — Lucas Mol, Narad Rampersad, Jeffrey Shallit [doi:10.37236/9703] (cited 0; Crossref fallback)
- 2024 https://www.aem.az/index.php?newsid=4337#:~:text=AQ%C5%9E%C4%B0N%20%C6%8FL%C4%B0ZAD%C6%8F%20YARADICILI%C4%9EININ%20AZ%C6%8FRBAYCAN%20MUS%C4%B0Q%C4%B0S%C4%B0ND%C6%8F%20ROLU — Təranə Hüseynova, AEM ( Azerbaijan Science Center ) [doi:10.36719/2789-6919/35/45-49] (cited 0; Crossref fallback)
- 2023 Coloring (4K1,C4,C6)-free graphs — Irena Penev [doi:10.1016/j.disc.2022.113225] (cited 0; Crossref fallback)
- 2020 The Bipartite $K_{2,2}$-Free Process and Bipartite Ramsey Number $b(2, t)$ — Deepak Bal, Patrick Bennett [doi:10.37236/9101] (cited 0; Crossref fallback)
- 2024 Bipartite (P6,C6)-Free Graphs: Recognition and Optimization Problems — Ruzayn Quaddoura, Ahmad Al-Qerem [doi:10.3390/sym16040447] (cited 2; Crossref fallback)
- 1997 C6-free bipartite graphs and product representation of squares — Ervin Györi [doi:10.1016/s0012-365x(96)00184-7] (cited 32; Crossref fallback)
- 1991 Extremal graphs with no C4's, C6's, or C10's — R Wenger [doi:10.1016/0095-8956(91)90097-4] (cited 99; Crossref fallback)
- 2007 Note making a K 4-free graph bipartite — Benny Sudakov [doi:10.1007/s00493-007-2238-0] (cited 14; Crossref fallback)
- 2020 Extremal Square-Free Words — Jarosław Grytczuk, Hubert Kordulewski, Artur Niewiadomski [doi:10.37236/9264] (cited 0; Crossref fallback)
- ? Partially Concatenated C4/C6 Codes — Zidong Zhou [doi:10.14711/thesis-hdl174654] (cited 0; Crossref fallback)
- 2002 Loose vertices in C4-free Berge graphs — I. Parfenoff, F. Roussel, I. Rusu [doi:10.1016/s0012-365x(02)00267-4] (cited 0; Crossref fallback)
- 1977 CAVITONS — A. Y. WONG [doi:10.1051/jphyscol:1977604] (cited 5; Crossref fallback)
- 1997 Electronic absorption spectra of C4− and C6− chains in neon matrices — Patrick Freivogel, Michel Grutter, Daniel Forney [doi:10.1063/1.474369] (cited 38; Crossref fallback)
- 2024 A Spectral Extremal Problem on Non-Bipartite Triangle-Free Graphs — Yongtao Li, Lihua Feng, Yuejian Peng [doi:10.37236/12009] (cited 7; Crossref fallback)

### TheoremSearch (theorem statements): generalized quadrangle deleted vertices extremal bipartite C4 C6 free 27 27 91
- 2023 arXiv:2305.17014v1 Theorem 3.7: The graph constructed in Theorem \ref{new} is an extremal bipartite\\ $egr(2(q^3+q^2+q+1),q^2+q+1,4,q^3+q^2)$ graph. — On edge-girth-regular graphs: lower bounds and new families (István Porupsánszki) [similarity 0.67]
- 2023 arXiv:2305.17014v1 Theorem 2.3: The incidence graph $\mathcal{B}_q$ of a biaffine plane of order $q$ of type 2 is an extremal $egr(2q^2-2,q,6,(q-1)(q^2-3q+3))$ graph. — On edge-girth-regular graphs: lower bounds and new families (István Porupsánszki) [similarity 0.65]
- 2023 arXiv:2305.17014v1 Lemma 2.4: Let $\mathcal{Q}_q$ be a generalized quadrangle of order $(q,q)$, $P$ a point and $\{ e_0,e_1,\ldots ,e_q\} $ the set of lines incident with $P$. Consider the incidence graph $\mathcal{C}_q$ that is obtained from the generalized quadrangle by deleting $P$, all — On edge-girth-regular graphs: lower bounds and new families (István Porupsánszki) [similarity 0.64]
- 2014 arXiv:1401.6816v1 Theorem 6 (Cameron \cite{cameron75}): The point graph of a generalised quadrangle does not contain $K_4-e$ as an induced subgraph. Here, $K_4-e$ denotes the graph obtained by removing one edge from the complete graph on 4 vertices. — Strongly regular graphs with the 7-vertex condition (Sven Reichard) [similarity 0.63]
- 2023 arXiv:2305.17014v1 Theorem 2.2 (Araujo-Pardo, Leemans): The incidence graph $\mathcal{B}_q$ of the biaffine plane of order $q$ of type 1 is an extremal $egr(2q^2,q,6,(q-1)^2(q-2))$ graph. — On edge-girth-regular graphs: lower bounds and new families (István Porupsánszki) [similarity 0.63]
- 2001 arXiv:math/0102210v1 Theorem 8: Let $G$ be a bipartite graph on vertex classes $V$ and $W$ with $\# V=v$ and $\# W=w$. If $G$ contains no cycle of length $4$ or $6$, then its size $e$ satisfies\begin{equation} P(v,w,e)=e^3-(v+w)e^2+2vwe-v^2w^2\le 0. \end{equation}We have equality exactly in  — The size of bipartite graphs with girth eight (Stefan Neuwirth) [similarity 0.62]
- 2023 arXiv:2312.05620v1 Lemma 3: Let $G=(V,E)$ be a $t$-regular induced subgraph of the Levi graph of a $GQ(s,s)$ where $s+1\geq t$ and $t$ is odd. Let $W$ be a deleteable subset of vertices of $G.$ Let $G'$ be the subgraph of $G$ induced by the set of vertices $V\setminus W.$ Add a perfect m — Geometric constructions of small regular graphs with girth 7 (György Kiss) [similarity 0.62]
- 2016 arXiv:1512.06202v2 Theorem 4: (\cite{sudakov2007note}) Every $n$-vertex $K_4$-free graph can be made bipartite by deleting at most $ n^2/9$ edges. Moreover, equality holds if and only if $G$ is a complete $3$-partite graph with parts of size $n/3$. — A Note on Bipartite Subgraphs and Triangle-independent Sets (Honghai Xu) [similarity 0.62]
- 2023 arXiv:2305.17014v1 Corollary 2.6: If $q$ is a prime power, then there exists a generalized quadrangle of order $(q,q)$ therefore there exists an $egr(2q^3,q,8,(q-1)^2((q-2)^2+1)$ graph. — On edge-girth-regular graphs: lower bounds and new families (István Porupsánszki) [similarity 0.61]
- 2024 arXiv:2405.08162v1 Theorem 1.2: For every $n \geq 4$, $\displaystyle \mathrm{ex}_{\mathcal P}(n,C_4,C_3)= \binom {n-2}{2}$, and the unique extremal graph is $K_{2,n-2}$. — Generalized planar Turán numbers related to short cycles (Ervin Győri, Hilal Hama Karim) [similarity 0.61]

### zbMATH Open: generalized quadrangle deleted vertices extremal bipartite C4 C6 free 27 27 91
- 1984 3-regularity in generalized quadrangles of order \((s,s^ 2)\) — Thas, J. A.. Geom. Dedicata 17, 33-36 (1984). [Zbl 0557.51004, https://zbmath.org/3888425] (searched: generalized quadrangle vertices bipartite)
- 2008 On the Pauli graphs on \(N\)-qudits — Planat, Michel, Saniga, Metod. Quantum Inf. Comput. 8, No. 1-2, 127-146 (2008). [Zbl 1154.81324, https://zbmath.org/5372377] (searched: generalized quadrangle vertices bipartite)
- 2018 On regular induced subgraphs of generalized polygons — Bamberg, John, Bishnoi, Anurag, Royle, Gordon F.. J. Comb. Theory, Ser. A 158, 254-275 (2018). [Zbl 1391.05066, https://zbmath.org/6905025] (searched: generalized quadrangle vertices bipartite)
- 2003 Ovoids and bipartite subgraphs in generalized quadrangles. — Makhnev, A. A. jun., Makhnev, A. A.. Math. Notes 73, No. 6, 829-837 (2003); translation from Mat. Zametki 73, No. 6, 878-885 (2003). [Zbl 1056.51004, https://zbmath.org/2120997] (searched: generalized quadrangle vertices bipartite)
- 2002 Smooth generalized quadrangles and isoparametric hypersurfaces of Clifford type — Immervoll, Stefan. Forum Math. 14, No. 6, 877-899 (2002). [Zbl 1015.51003, https://zbmath.org/1821749] (searched: generalized quadrangle vertices bipartite)
- 2006 Proceedings of the seventeenth annual ACM-SIAM symposium on discrete algorithms, SODA 2006, Miami, FL, January 22--24, 2006 — . New York, NY: Association for Computing Machinery (ACM); Philadelphia, PA: Society for Industrial and Applied Mathematic [Zbl 1161.68842, https://zbmath.org/5299200] (searched: generalized quadrangle vertices bipartite)

### Zenodo: generalized quadrangle deleted vertices extremal bipartite C4 C6 free 27 27 91
- 2017 Fig. 27 in Four new sponge-inhabiting barnacles of the genus Acasta (Thoracica: Archaeobalanidae: Acastinae) from the Indo-Pacific — Yu, Meng-Chen; Chan, Benny K.K.; Achituv, Yair [doi:10.5281/zenodo.5358436]
- 2011 Topological minors in bipartite graphs — BALBUENA, CAMINO; Cera, Martin; García-Vazquez, Pedro [doi:10.5281/zenodo.10604297]
- 2026 Erdős Problem 614 for fixed k: orders of growth, the case k=5, and small values — Shmalo, Yitzchak [doi:10.5281/zenodo.25072443]
- 2025 FIG. 5 in Ursidae (Carnivora, Mammalia) from Tunel Wielki Cave (southern Poland) — Marciszak, Adrian; Kot, Małgorzata; Zarzecka-Szubińska, Katarzyna [doi:10.5281/zenodo.15775796]
- 2022 ONLINE RESOURCES: A TREASURE FOR ONLINE LEARNING. — 27	Dr. Reshma Rodrigues. [doi:10.5281/zenodo.7090564]
- 2018 Fig. 5 in Do we similarly assess diversity with microscopy and high-throughput sequencing? Case of microalgae in lakes — Abstract, Frédéric Rimet Valentin Vasselon Barbara A.-Keszte Agnès Bouchez [doi:10.5281/zenodo.13321347]
- 2024 FIGURE 5. Comparison between Magnolia corquinensis A4–A6, M. celaquensis B4–B6 and M. montebelloensis C4–C6. Photographs A4–A6, B4–B6 in A new species, Magnolia corquinensis, and a new record of Magnolia quetzal (Magnoliaceae) for Honduras — Morales-Molina, Sobeida; Vega-RodríGuez, Hermes; Shalisko, Viacheslav [doi:10.5281/zenodo.13736140]
- 2026 Erdős Problem 60: Simple d-Regular Graphs on d²−d+1 Vertices Have ≥d^(3/2)/100 Four-Cycles (Even d≥4): Erdős Problem 60: An n^3/4 Lower Bound for 4-Cycles in a Regular Family — Yu, Yi [doi:10.5281/zenodo.24726647]
- 2026 Erdős–Simonovits C₄ Supersaturation: A Quadratic Lower Bound for a Regular Graph Family: Erdős Problem 60: a quadratic lower bound on 4-cycles in a regular family — Yu, Yi [doi:10.5281/zenodo.24802056]
- 2026 Strongly regular graphs with parameters (153,56,19,21), (351,110,37,33), (736,195,50,52) and (1225,264,63,55) from labeled packets — Plummer, Dylan [doi:10.5281/zenodo.25362297]
- 2026 Bondy–Erdős Conjecture Holds Under Small-Deletion or Large-Intersection Bipartiteness Conditions: Erdős Problem 556: Common-Deletion and Cell-Size Criteria for Monochromatic Odd Cycles — Yu, Yi [doi:10.5281/zenodo.24764921]
- 2026 Strongly chordal deletion is fixed-parameter tractable — Ordyniak, Sebastian; Seka, David; Szeider, Stefan [doi:10.5281/zenodo.25421820]
- 2025 ESKI MATOLARNI QAYTA ISHLASH ORQALI YANGI TURDAGI MATERIALLAR ISHLAB CHIQARISH TAHLILI. — G'ofurov Akmaljon Ilyosjon o'g'li [doi:10.5281/zenodo.15710963]
- 2022 EAP1416-27 reading: الأرشيف ١٤١٦-٢٧ — Hussain, F. M. [doi:10.5281/zenodo.7326991]
- 2018 FIGURE 8 in A new Veronica (Plantaginaceae) species from Central Anatolia, Turkey — Yaylaci, Ö. Koray; Sezer, Okan; Özgişi, Kurtuluş [doi:10.5281/zenodo.15052272]
- 2022 EAP1416-27 recto: الأرشيف ١٤١٦-٢٧ — Anon [doi:10.5281/zenodo.7327012]
- 2018 Analysis of Some Effective Aspects with VAT and GST — Shashanka. B. K [doi:10.31142/ijtsrd18354]
- 2022 EAP1416-27 verso: الأرشيف ١٤١٦-٢٧ — Anon [doi:10.5281/zenodo.7326976]
- 2017 FIGURES 27–28 in New species and new records of ground spiders (Araneae: Gnaphosidae) from Cyprus — Russell-Smith, Anthony [doi:10.5281/zenodo.1002558]
- 2026 Admissible Rectangle Covers of Bipartite Complements: Domination, Directed Separation, and Exact Extremal Values — castagna, riccardo [doi:10.5281/zenodo.22876258]

### Public GitHub repositories and forks for generalized quadrangle deleted vertices extremal bipartite C4 C6 free 27 27 91
- (no hits)

### Lean repositories including README files for generalized quadrangle deleted vertices extremal bipartite C4 C6 free 27 27 91
- (no hits)

### arXiv: Turan numbers of even cycles unbalanced bipartite small cases computer
- (no hits)

### OpenAlex: Turan numbers of even cycles unbalanced bipartite small cases computer
- 2026 The longest cycles in unbalanced bipartite digraphs — ruixia wang, menghuan zhang [doi:10.2139/ssrn.6410091] (cited 0; Crossref fallback)
- 2021 Exact bipartite Turán numbers of large even cycles — Binlong Li, Bo Ning [doi:10.1002/jgt.22676] (cited 9; Crossref fallback)
- 2018 Some multicolor bipartite Ramsey numbers involving cycles and a small number of colors — Johannes H. Hattingh, Ernst J. Joubert [doi:10.1016/j.disc.2018.02.006] (cited 2; Crossref fallback)
- 2025 Some Progress on Ramsey Numbers for Even Cycles and Stars — Tomasz Dzido [doi:10.2139/ssrn.5147674] (cited 0; Crossref fallback)
- 2023 The Rainbow Numbers of Cycles in Maximal Bipartite Planar Graph — Lei Ren, Yongxin Lan, Changqing Xu [doi:10.2139/ssrn.4634673] (cited 0; Crossref fallback)
- 2014 On the Turán Numbers for Even Cycles — Beijing Jiaotong University, Rui Zhang, Yongqi Sun [doi:10.7763/ijapm.2014.v4.285] (cited 0; Crossref fallback)
- 2024 Radio Number of Complete Bipartite Graphs and Even Cycles — Linlin Cui, Feng Li [doi:10.1109/ictc61510.2024.10601941] (cited 0; Crossref fallback)
- 2012 Long cycles in unbalanced bipartite graphs — Shuya Chiba, Jun Fujisawa, Masao Tsugaki [doi:10.1016/j.disc.2012.02.019] (cited 2; Crossref fallback)
- 1994 Frequency of even and odd numbers in distance matrixes of bipartite graphs — Ivan Gutman [doi:10.1021/ci00020a027] (cited 2; Crossref fallback)
- 2024 Bipartite Ramsey numbers of cycles — Zilong Yan, Yuejian Peng [doi:10.1016/j.ejc.2024.103921] (cited 4; Crossref fallback)
- 2025 The Complexity of Contracting Bipartite Graphs into Small Cycles — R. Krithika, Roohani Sharma, Prafullkumar Tale [doi:10.46298/dmtcs.14658] (cited 0; Crossref fallback)
- 2020 Planar graphs without short even cycles are near-bipartite — Runrun Liu, Gexin Yu [doi:10.1016/j.dam.2020.04.017] (cited 12; Crossref fallback)
- 2024 Random bipartite Ramsey numbers of long cycles — Meng Liu, Yusheng Li [doi:10.1016/j.dam.2023.12.024] (cited 0; Crossref fallback)
- 2018 Degree Ramsey numbers for even cycles — Michael Tait [doi:10.1016/j.disc.2017.08.016] (cited 3; Crossref fallback)
- 2026 Ramsey Numbers of Sparse Graphs Versus Bipartite Graphs — Gonzalo Barria [doi:10.20944/preprints202610.0183.v1] (cited 0; Crossref fallback)

### TheoremSearch (theorem statements): Turan numbers of even cycles unbalanced bipartite small cases computer
- 2013 arXiv:1312.2443v1 Proposition 2.7: $TL_\tau (K_{6,1}^{(1,6),(2,3),(4,5)})$ . — The growth of Temperley-Lieb type algebras with orthogonal and commutative relations associated with 2-colored edges graphs (M. V. Zavodovsky, Yu. S. Samoilenko) [similarity 0.67]
- 2019 arXiv:1903.09725v1 Theorem 3: Let $H$ be a bipartite graph that is not strongly acyclic. Then there is an $\epsilon >0$ such that for each sufficiently large $n$, $\tilde{h}(n,H) \leq n^{1-\epsilon }$. Moreover, if $H$ or its bipartite complement contains $C_4$, $C_6$, or $C_8$, then $\eps — Large homogeneous subgraphs in bipartite graphs with forbidden induced subgraphs (Maria Axenovich, Casey Tompkins, Lea Weber) [similarity 0.67]
- 2025 arXiv:2112.13119v3 Lemma 3.1: (\cite{naor2005note}) For $m\leq n$ and $k\geq 2$,\begin{equation} z(m,n,C_{2k})= \begin{cases} (2k-3)[(mn)^{\frac{k+1}{2k}}+m+n]& \mbox{if k is odd,}\\ (2k-3)[m^{\frac{k+2}{2k}}n^{\frac12}+m+n]& \mbox{if k is even,}\\ \end{cases} \end{equation}where the asymm — Turán Number of Subdivisions of Multipartite Graphs (Xiao-Chuan Liu, Danni Peng, Xu Yang) [similarity 0.66]
- 2025 arXiv:2502.20774v3 Theorem 2: $t(3)=t(4)=4$. — 4-tangrams are 4-avoidable (Pascal Ochem, Théo Pierron) [similarity 0.66]
- 2013 arXiv:1312.2443v1 Proposition 2.3: $TL_\tau (K_{4,1}^{(1,2),(3,4)})$ . — The growth of Temperley-Lieb type algebras with orthogonal and commutative relations associated with 2-colored edges graphs (M. V. Zavodovsky, Yu. S. Samoilenko) [similarity 0.66]
- 2024 arXiv:2402.13403v1 Theorem 1.4: \textbf{(i)} We have $\mathrm{ex}(n,B_1(1,1),K_4)={\mathcal N}(B_1(1,1),(T(n,3))$.\textbf{(ii)} We have $\mathrm{ex}(n,S_{1,2},K_4)={\mathcal N}(S_{1,2},(T(n,3))$.\textbf{(iii)} For any index $Q\in A_0'$, we have $\mathrm{ex}_Q(n,K_4)=Q(T(n,3))$. — On extremal values of some degree-based topological indices with a forbidden or a prescribed subgraph (Dániel Gerbner) [similarity 0.65]
- 2017 arXiv:1703.04764v1 Corollary 5.6: We have $\mathcal{B}(n+1,n)\leqslant {n \choose 2}$ if $n$ is odd and $\mathcal{B}(n+1,n)\leqslant { {n \choose 2}-1}$ if $n$ is even. — Parity of Sets of Mutually Orthogonal Latin Squares (Nevena Francetić, Sarada Herke, Ian M. Wanless) [similarity 0.64]
- 2006 arXiv:math/0611490v1 Theorem 3.1: \[ rb(4,2K_2)=4, \]and\[ rb(n,2K_2)=2=ext(n,K_2)+2 \text{ for all }n\geq 5. \] — Complete Solution for the Rainbow Numbers of Matchings (He Chen, Xueliang Li, Jianhua Tu) [similarity 0.64]
- 2010 arXiv:1001.3995v2 Theorem 2: If $n \geq 3$ is even, then $t_n(\mathbb {K})=5$. \\ If $n \geq 3$ is odd, then $t_n(\mathbb {K})=4$. — On small matrix subalgebras with a trivial centralizer (Clément de Seguins Pazzis) [similarity 0.63]
- 2022 arXiv:2212.03718v1 Theorem 1.1: For $n\ge 6$, $c_2(n, C_6^3)=1$. — The degree and codegree threshold for linear triangle covering in 3-graphs (Yuxuan Tang, Yue Ma, Xinmin Hou) [similarity 0.63]

### zbMATH Open: Turan numbers of even cycles unbalanced bipartite small cases computer
- 2020 Proceedings of the 31st annual ACM-SIAM symposium on discrete algorithms, SODA 2020, Salt Lake City, UT, USA, January 5--8, 2020 — . Philadelphia, PA: Society for Industrial and Applied Mathematics (SIAM); New York, NY: Association for Computing Machine [Zbl 1434.68022, https://zbmath.org/7193396] (searched: numbers unbalanced bipartite computer)
- 2025 52nd international colloquium on automata, languages, and programming, ICALP 2025, Aarhus, Denmark, July 8--11, 2025 — . LIPIcs -- Leibniz International Proceedings in Informatics 334. Wadern: Schloss Dagstuhl -- Leibniz Zentrum für Informat [Zbl 1567.68013, https://zbmath.org/8061380] (searched: numbers unbalanced bipartite computer)

### Zenodo: Turan numbers of even cycles unbalanced bipartite small cases computer
- 2026 Erdős Problem 614 for fixed k: orders of growth, the case k=5, and small values — Shmalo, Yitzchak [doi:10.5281/zenodo.25072443]
- 2019 Dependent Random Choice and Degenerate Bipartite Embedding — Berg, Otto; Mensah, Priya [doi:10.83842/combinatorgrathe.a000731]
- 2026 Rectangle-free matrices with fifty rows — Shmalo, Yitzchak [doi:10.5281/zenodo.24645933]
- 2026 Odd cycles in coprime graphs: an answer to a question of Erdős and Sárközy. Lean 4 proof, paper and scripts — Bhattacharjee, Deep; Mandal, Priyabrata; Bhattacharya, Shounak [doi:10.5281/zenodo.23152776]
- 2024 Continuous Turán Numbers — Geneson, Jesse [doi:10.5281/zenodo.10450893]
- 2026 Smooth perturbations and the Turán extremal constant — Wang, Ziming [doi:10.5281/zenodo.25515848]
- 2026 Extremal Representation Numbers of Large Balanced Bipartite Graphs — Wang, Ke [doi:10.5281/zenodo.22083624]
- 2026 Verification software for "Short odd cycles and bipartite extremal numbers of linear growth" — Song, Xidan [doi:10.5281/zenodo.24856918]
- 2004 The Ramsey Numbers of Large Cycles versus Small Wheels — Surahmat; Baskoro, E.T.; Broersma, H.J. [doi:10.5281/zenodo.7634703]
- 2025 Power measurements based on the Conservative Power Theory with a reduced sampling rate for lowering implementation cost — de Almeida Prado, Victor Auler; de Andrade, Nicholas Delben; Silva de Jesus, Ianca Moraes [doi:10.5281/zenodo.15587020]
- 2016 The 2-Outer Independent Domination Number of a Tree — Seethalakshmi, V.; Durgadevi, D. Durai Arul; Uthayakumar, P. [doi:10.5281/zenodo.21598824]
- 2021 Can slowly rotating stars sustain magnetic cycles? — Noraz, Quentin; Brun, Allan Sacha; Strugarek, Antoine [doi:10.5281/zenodo.4567054]
- 2020 Small Particle Number Statistical Mechanics — Francesco R. Ruggeri [doi:10.5281/zenodo.3732994]
- 2023 A NUMERICAL VERIFICATION OF THE STRONG GOLDBACH CONJECTURE UP TO 9 × 10 18 — Sankei Daniel; Loyford Njagi; Josephine Mutembei [doi:10.5281/zenodo.10391440]
- 2021 0027 | Metric Dimension in fuzzy(neutrosophic) Graphs-VI — Henry Garrett [doi:10.20944/preprints202111.0142.v6]
- 2026 The Zarankiewicz number z(q^2+q-3) — Shmalo, Yitzchak [doi:10.5281/zenodo.24512605]
- 2021 0030 | Metric Dimension in fuzzy(neutrosophic) Graphs #9 — Henry Garrett [doi:10.5281/zenodo.6319873]
- 2022 0032 | Metric Dimension in fuzzy(neutrosophic) Graphs #11 — Henry Garrett [doi:10.5281/zenodo.6319883]
- 2021 0029 | Metric Dimension in fuzzy(neutrosophic) Graphs #8 — Henry Garrett [doi:10.5281/zenodo.6319838]
- 2021 0028 | Metric Dimension in fuzzy(neutrosophic) Graphs-VII — Henry Garrett [doi:10.5281/zenodo.6319835]

### Public GitHub repositories and forks for Turan numbers of even cycles unbalanced bipartite small cases computer
- (no hits)

### Lean repositories including README files for Turan numbers of even cycles unbalanced bipartite small cases computer
- rajathgadagkar/complexity-theory-lean (2026-12-14) https://github.com/rajathgadagkar/complexity-theory-lean Machine-checked proofs in computational complexity theory in pure Lean 4 (zero sorry, zero external dependencies)

### arXiv: R(C4,K1,101)
- Unchecked. TimeoutError: The read operation timed out

### OpenAlex: R(C4,K1,101)
- 1972 APPLICATION OF THE SPIN-PHONON SPECTROMETER TO PULSED VERY HIGH FREQUENCY PHONONS — C. H. ANDERSON [doi:10.1051/jphyscol:1972421] (cited 0; Crossref fallback)
- 2013 GRAF RAMSEY ( K1 ,2 , C4) -MINIMAL DENGAN DIAMETER 2 — Debby Yola Cristy [doi:10.25077/jmu.2.4.67-72.2013] (cited 1; Crossref fallback)
- 2013 [Back cover] —  [doi:10.1109/jproc.2013.2266552] (cited 0; Crossref fallback)
- 2013 [Back cover] —  [doi:10.1109/jproc.2013.2261915] (cited 0; Crossref fallback)
- 2013 [Back cover] —  [doi:10.1109/jproc.2013.2280515] (cited 0; Crossref fallback)
- 2013 [Back cover] —  [doi:10.1109/jproc.2013.2289719] (cited 0; Crossref fallback)
- 2013 [Back cover] —  [doi:10.1109/jproc.2013.2277547] (cited 0; Crossref fallback)
- 2013 [Back cover] —  [doi:10.1109/jproc.2013.2272831] (cited 0; Crossref fallback)
- 2018 Sultan%c4%b1n%20%c4%b0syank%c3%a2r%20Kullar%c4%b1n%c4%b1n%20%c4%b0lk%20%c4%b0syan%c4%b1%3a%20Bu%c3%a7uktepe%20Vakas%c4%b1%20(1446) — Yunus İNCE [doi:10.9737/hist.2018.622] (cited 0; Crossref fallback)
- 2013 Back cover —  [doi:10.1109/jproc.2013.2284813] (cited 0; Crossref fallback)
- 2013 [Back cover] —  [doi:10.1109/jproc.2013.2245054] (cited 0; Crossref fallback)
- 2023 On Ramsey (C4, K1, n)-minimal graphs — Hilda Assiyatun, Maya Nabila, Edy Tri Baskoro [doi:10.5614/ejgta.2023.11.1.12] (cited 0; Crossref fallback)
- 2010 Table of contents —  [doi:10.23919/saiee.2010.8532211] (cited 0; Crossref fallback)
- 2010 Table of contents —  [doi:10.23919/saiee.2010.8531552] (cited 0; Crossref fallback)
- 2010 Table of contents —  [doi:10.23919/saiee.2010.8531501] (cited 0; Crossref fallback)

### TheoremSearch (theorem statements): R(C4,K1,101)
- 2024 arXiv:2402.16816v1 Lemma 3: For positive integer $p$,\[ p \geq R_k(C_4) \text{ if and only if }r_p(C_4,k) = 1. \] — Multicolor, multipartite Ramsey numbers for quadrilateral (Janusz Dybizbański, Yaser Rowshan) [similarity 0.63]
- 2018 arXiv:1802.01114v2 Theorem 13: $K(4,21)=10$. — Multicoloring of Graphs to Secure a Secret (Tanja Vojković, Damir Vukičević, Vinko Zlatić) [similarity 0.60]
- 2024 arXiv:2402.16816v1 Theorem 8: $r_3(C_4,4)=11$. — Multicolor, multipartite Ramsey numbers for quadrilateral (Janusz Dybizbański, Yaser Rowshan) [similarity 0.59]
- 2025 arXiv:2406.03290v2 Theorem 4.4: With the preceeding notation, $R_1^{\Delta }(4,6)=10$ with the unique extremal graph being the graph given in Figure \ref{fig:extremal_r_1_4_6}. — Sparse Sets in Triangle-free Graphs (Tınaz Ekim, Burak Nur Erdem, John Gimbel) [similarity 0.58]
- 2022 arXiv:2112.03893v2 Theorem 1.2: There exists a constant $C > 0$ such that for any graph $H$ and any $n\geq C\lvert H\rvert \log ^4\chi (H)$ we have that $C_n$ is $H$-good, i.e.\ $R(C_n, H) = (\chi (H)-1)(n-1)+\sigma (H)$. — Ramsey numbers of cycles versus general graphs (John Haslegrave, Joseph Hyde, Jaehoon Kim) [similarity 0.57]
- 2025 arXiv:2506.06724v2 Lemma 1: $R(W_4,F_n)=4n+1$ for $n\ge 111$. — Ramsey goodness of stars and fans for the Hajós graph (Jiafu He, Haiyu Zeng, Yanbo Zhang) [similarity 0.57]
- 2021 arXiv:2107.12031v1 Theorem 3.3: We have $R_1^{\mathcal{PG}}(4,10)=22$. — Defective Ramsey Numbers and Defective Cocolorings in Some Subclasses of Perfect Graphs (Yunus Emre Demirci, Tınaz Ekim, Mehmet Akif Yıldız) [similarity 0.57]
- 2015 arXiv:1505.05767v2 Corollary 1.9: There is a positive constant $c>0$ such that for $k \geq 4$ and $n>3k$,\[ r_k(k + 1,k + 1,n) \geq r_k(P_{k + 1}, P_{k + 1}, n) \geq r_{k-1}\left(\frac{n}{4},\frac{n}{4},\frac{n}{4},\frac{n}{4}\right) \geq \mbox{\rm twr}_{k-1}(cn). \] — Off-diagonal hypergraph Ramsey numbers (Dhruv Mubayi, Andrew Suk) [similarity 0.56]
- 2007 arXiv:0709.4387v1 Lemma 4: \[ \kappa (P_4,5)=10. \] — Graph-different permutations (János Körner, Claudia Malvenuto, Gábor Simonyi) [similarity 0.56]
- 2021 arXiv:2107.12031v1 Theorem 5.2: $R_1^{\mathcal{CH}}(4,j)=2j-2$ for all $j\geq 3$. — Defective Ramsey Numbers and Defective Cocolorings in Some Subclasses of Perfect Graphs (Yunus Emre Demirci, Tınaz Ekim, Mehmet Akif Yıldız) [similarity 0.56]

### zbMATH Open: R(C4,K1,101)
- (no hits)

### Zenodo: R(C4,K1,101)
- 2017 Three dimensional printing of components and functional devices for energy and environmental applications — Ruiz-Morales, J.C.; Tarancón, Albert; Canales-Vazquez, J. [doi:10.1039/c6ee03526d]
- 2017 Stress analysis of anodic bonded wafer after CMP process — Sim, Sung-min; Lee, Yeonsu; Kang, Hye-Lim [doi:10.5281/zenodo.1002109]
- 2017 A bonding method for electrical connection between chip and substrate using inkjet printing technology — Kang, Hye-Lim; Sim, Sung-min; Shin, Kwon-Yong [doi:10.5281/zenodo.1002083]
- 2017 Fabrication of air-filled waveguide filter with pillar array using 3D printing and MEMS copper-plating method — Lee, Yeonsu; Sim, Sung-min; Kang, Hye-Lim [doi:10.5281/zenodo.1002140]
- 2018 Reconfigurable frequency discriminator with uniform 2-bit frequency band using slow wave structure — Sim, Sung-min; Lee, Yeonsu; Llamas-Garro, Ignacio [doi:10.5281/zenodo.2539418]
- 2018 Design, implementation and experimental validation of a 5G energy-aware recongurable hotspot — Font-Bach, Oriol; Bartzoudis, Nikolaos; Miozzo, Marco [doi:10.1016/j.comcom.2018.06.008]
- 2024 Mapping the global distribution of C4 vegetation using observations and optimality theory — Luo Xiangzhong [doi:10.5281/zenodo.10516423]
- 2022 The evolution of C4 photosynthesis in Flaveria (Asteraceae): Insights from the Flaveria linearis complex — Stata, Matt; Adachi, Shunsuke; Martin, Duncan G [doi:10.5061/dryad.wh70rxwr8]
- 2026 LaifsV1/C4: C4 v1.0: initial release — Yu-Yang Lin [doi:10.5281/zenodo.24874960]
- 2025 Julians42/C4-Project.jl: C4 Project v0.1.0 — Schmitt, Julian; Clements, Timothy; Denolle, Marine [doi:10.5281/zenodo.15276644]
- 2021 A Finite Element Investigation into the Cohesive Properties of Glass-Fiber-Reinforced Polymers with Nanostructured Interphases — Parizi, M.J.G.; Shahverdi, H.; Pipelzadeh, E. [doi:10.3390/nano11102487]
- 2016 Permittivity and loss characteristics of SU8-quartz composite photoresist at THz frequencies — Kim, Jung-Mu; Llamas-Garro, Ignacio; Espinosa-Espinosa, Moisés I. [doi:10.1002/mop.30041]
- 2026 C4 : Tetracarbon — ANDRE, Pascal; MAOUHOUB-ANDRE, Essaadia; RAT, Vincent [doi:10.5281/zenodo.20592542]
- 2024 Influence of IMEAK maritime chamber of commerce towards policies and the development of the maritime sector — AKPINAR, Kenan; KORALTÜRK, Murat [doi:10.5281/zenodo.14567081]
- 2020 Ultrafast 3D printing with submicrometer features using electrostatic jet deflection — Liashenko, Ievgenii; Rosell-Llompart, Joan; Cabot, Andreu [doi:10.1038/s41467-020-14557-w]
- 2021 al-Yáhiz, Libro de la Cuadratura del Círculo — Buendía, Pedro [doi:10.5281/zenodo.10607581]
- 2026 Modelo C4 — García-Peñalvo, Francisco José; García-Holgado, Alicia; Vázquez-Ingelmo, Andrea [doi:10.5281/zenodo.18656129]
- 2019 Data related to upward lightning events from the Säntis Tower (Switzerland) during the LMA summer campaign 2017 — Pineda, Nicolau; Montanyà, Joan; Rachidi, Farhad [doi:10.5281/zenodo.3467102]
- 2017 HLSTL (High Level Sintesis Template Library) Biblioteca para programación genérica sobre FPGA con HLS — Abaldea García-Pliego, Manuel José; Barba Romero, Jesús; Caba Jiménez, Julián [doi:10.5281/zenodo.894177]
- 2021 Predicción espacio-temporal: más allá del error/precisión — Prado-Rujas, Ignacio-Iker; Serrano, Emilio; García-Dopico, Antonio [doi:10.5281/zenodo.5530048]

### Public GitHub repositories and forks for R(C4,K1,101)
- (no hits)

### Lean repositories including README files for R(C4,K1,101)
- (no hits)

## Automated search results, 63 and 64 vertices

Queries: 'extremal bipartite graphs girth eight 63 vertices', 'maximum number of edges bipartite graph 64 vertices no cycles of length 4 6 8', 'Turan numbers for cycles extremal graphs Afzaly McKay', 'bipartite graphs of girth 10 maximum size exact values'.

### arXiv: extremal bipartite graphs girth eight 63 vertices
- (no hits)

### OpenAlex: extremal bipartite graphs girth eight 63 vertices
- 1984 Extremal non-bipartite regular graphs of girth 4 — Douglas Bauer [doi:10.1016/0095-8956(84)90045-5] (cited 5; Crossref fallback)
- 1989 Extremal non-bipartite regular graphs of girth 4 — Zhao Dong-fang [doi:10.1016/0095-8956(89)90035-x] (cited 1; Crossref fallback)
- 2006 On extremal bipartite graphs with high girth — P. García-Vázquez, C. Balbuena, X. Marcote [doi:10.1016/j.endm.2006.08.012] (cited 1; Crossref fallback)
- 2021 On the characterization of some algebraically defined bipartite graphs of girth eight — Ming Xu, Xiaoyan Cheng, Yuansheng Tang [doi:10.1016/j.dam.2021.09.006] (cited 2; Crossref fallback)
- 2026 Extremal Problems for Bipartite Graphs —  [doi:10.1017/9781009585835.007] (cited 0; Crossref fallback)
- 2008 Incidence Matrices of Projective Planes and of Some Regular Bipartite Graphs of Girth 6 with Few Vertices — C. Balbuena [doi:10.1137/070688225] (cited 20; Crossref fallback)
- ? The maximum number of 4-cycles in bipartite d-regular graphs on 2n vertices — Xutao Hu [doi:10.17760/d20794313] (cited 0; Crossref fallback)
- 1981 MORE 0-SYMMETRIC GRAPHS OF GIRTH 4 WITH 96 OR 120 VERTICES — H.S.M. COXETER, ROBERTO FRUCHT, DAVID L. POWERS [doi:10.1016/b978-0-12-194580-0.50023-9] (cited 0; Crossref fallback)
- 1981 A PROCEDURE FOR OBTAINING BIPARTITE CAYLEY GRAPHS OF GIRTH 4 — H.S.M. COXETER, ROBERTO FRUCHT, DAVID L. POWERS [doi:10.1016/b978-0-12-194580-0.50020-3] (cited 0; Crossref fallback)
- 1974 Non-bipartite graphs of girth 4 — John Sheehan [doi:10.1016/0012-365x(74)90158-7] (cited 5; Crossref fallback)
- 2021 Extremal Edge-Girth-Regular Graphs — Ajda Zavrtanik Drglin, Slobodan Filipovski, Robert Jajcay [doi:10.1007/s00373-021-02368-9] (cited 4; Crossref fallback)
- 2023 The Extremal Sigma Index of Connected Graphs with Given Number of Pendant Vertices — Jing Yang, Hanyuan Deng [doi:10.21203/rs.3.rs-2646370/v1] (cited 6; Crossref fallback)
- 2006 On Minimum Girth of Graphs Reconstructible from Metric Balls of Their Vertices — Vladimir Levenshtein [doi:10.1109/isit.2006.262058] (cited 0; Crossref fallback)
- 2026 Det-Extremal Bipartite Graphs — Wei Li [doi:10.37236/14353] (cited 0; Crossref fallback)
- 1997 On Dense Bipartite Graphs of Girth Eight and Upper Bounds for Certain Configurations in Planar Point–Line Systems — D de Caen, L.A Székely [doi:10.1006/jcta.1997.2745] (cited 10; Crossref fallback)

### TheoremSearch (theorem statements): extremal bipartite graphs girth eight 63 vertices
- 2022 arXiv:2208.02538v1 Theorem 2: For all positive integers $n$, we have\[ {\rm ex}_{bip}(n,C_6,C_8) = 6 \binom {n-3}{3}, \]and equality holds only for $K_{3,n-3}$. — Exact results for generalized extremal problems forbidding an even cycle (Ervin Győri, Zhen He, Zequn Lv) [similarity 0.76]
- 2013 arXiv:1307.1062v1 Theorem 3: Let $G(A,B)$ be a bipartite graph with $e$ edges and with color classes $A$ and $B$, $|A|=a$, $|B|=b$. Suppose that $G$ has girth eight. Then for the number edges one has\begin{equation} e\leq (ab)^{2/3} +a +b. \end{equation} — On a theorem of Erdős and Simonovits on graphs not containing the cube (Zoltán Füredi) [similarity 0.74]
- 2018 arXiv:1712.07079v3 Theorem 12: We have\[ ex_{bip}(n,C_6,C_8)=n^{3}+O(n^{5/2}). \] — Generalized Turán problems for even cycles (Dániel Gerbner, Ervin Győri, Abhishek Methuku) [similarity 0.72]
- 2001 arXiv:math/0102210v1 Corollary 16: Let $G$ be a bipartite graph of size $e$ with $v$ vertices in each vertex class. If the girth of $G$ is at least $8$, then\[ e<v^{4/3}+{2\over 3}v-{2\over 9}v^{2/3}-{20\over 81}v^{1/3}. \] — The size of bipartite graphs with girth eight (Stefan Neuwirth) [similarity 0.72]
- 2016 arXiv:1605.07273v2 Theorem 10: The girth of the bipartite graph $G(n,q)$ is 8. — LDPC Codes Based on the Space of Symmetric Matrices over Finite Fields (Meng Zhao, Changli Ma, Qi Wang) [similarity 0.71]
- 2023 arXiv:2305.17014v1 Theorem 3.7: The graph constructed in Theorem \ref{new} is an extremal bipartite\\ $egr(2(q^3+q^2+q+1),q^2+q+1,4,q^3+q^2)$ graph. — On edge-girth-regular graphs: lower bounds and new families (István Porupsánszki) [similarity 0.68]
- 2024 arXiv:2108.02630v5 Lemma 3.3: \cite{zhang2013bipartite} $BR(C_8, C_{6})=6$. — The bipartite Ramsey numbers $BR(C_8, C_{2n})$ (Mostafa Gholami, Yaser Rowshan) [similarity 0.68]
- 2024 arXiv:2409.02678v1 Lemma 3.9: Let $G$ be a cubic bipartite graph of girth at least $6$ such that $D_2(G)$ has a connected component isomorphic to one of the exceptional graphs of \cref {min2}. Then $G$ has $24$ or $32$ vertices and is one of the four graphs of those orders listed in \cref  — Cubic graphs with no eigenvalues in the interval (-1,1) (Krystal Guo, Gordon F. Royle) [similarity 0.67]
- 2013 arXiv:1306.5167v2 Theorem (Benson \cite{Benson}, Singleton \cite{Singleton}): $B_q$ is a $(q+1)$-regular, bipartite, girth 8 graph with $2(q^3+q^2+q+1)$ vertices. — The history of degenerate (bipartite) extremal graph problems (Zoltán Füredi, Miklós Simonovits) [similarity 0.66]
- 2018 arXiv:1803.01293v1 Theorem 4: Let D be a digraph on $n$ vertices with $n\ge 8$. Then\[ ex(n)=\lfloor \frac{n^2+4n}{4}\rfloor -1. \]Moreover, $D\in EX(n)$ if and only if\begin{itemize} \item[(1)]$n$ is even, and $D$ or $D'$ is an isomorphism of $D_1$; \item[(2)]$n$ is odd, and $D$ or $D'$ i — 0-1 matrices with zero trace whose squares are 0-1 matrices (Zejun Huang, Zhenhua Lyu) [similarity 0.66]

### zbMATH Open: extremal bipartite graphs girth eight 63 vertices
- 2020 Short directed cycles in bipartite digraphs — Seymour, Paul, Spirkl, Sophie. Combinatorica 40, No. 4, 575-599 (2020). [Zbl 1474.05164, https://zbmath.org/7301171] (searched: extremal bipartite graphs girth eight vertices)
- 2026 Every cage of girth six is bipartite — Slobodan Filipovski. Preprint, arXiv:2612.29653 [math.CO] (2026) [Zbl arXiv:2612.29653, https://zbmath.org/903306228] (searched: extremal bipartite graphs girth eight vertices)

### Zenodo: extremal bipartite graphs girth eight 63 vertices
- 2026 Verification software for "Short odd cycles and bipartite extremal numbers of linear growth" — Song, Xidan [doi:10.5281/zenodo.24856918]
- 2026 Erdős Problem 614 for fixed k: orders of growth, the case k=5, and small values — Shmalo, Yitzchak [doi:10.5281/zenodo.25072443]
- 2011 Topological minors in bipartite graphs — BALBUENA, CAMINO; Cera, Martin; García-Vazquez, Pedro [doi:10.5281/zenodo.10604297]
- 2026 On the classification of odd-degree graphs of excess 2 — Harper, Ethan [doi:10.5281/zenodo.25405325]
- 2026 The second Bougard-Joret line to order 24: an exhaustive check, the extremal graphs at 35 triples, and a construction without a clique partition for every odd alpha — Santibáñez-Leal, Felipe [doi:10.5281/zenodo.24231735]
- 2022 0062 | Neutrosophic Girth Based On Crisp Cycle in Neutrosophic Graphs — Henry Garrett [doi:10.13140/RG.2.2.14011.69923]
- 2022 0063 | Finding Shortest Sequences of Consecutive Vertices in Neutrosophic Graphs — Henry Garrett [doi:10.5281/zenodo.6387605]
- 2026 Local edge deletions and finite chromatic number: a classification of bipartisation budgets — Anonymous [doi:10.5281/zenodo.25091168]
- 2022 Some Polynomials Related to Numbers in Classes of (Strong) Neutrosophic Graphs — Henry Garrett [doi:10.13140/RG.2.2.36280.83204]
- 2026 A report on the demise of the Alon-Krivelevich conjecture — Kang, Ross J. [doi:10.5281/zenodo.24171101]
- 2026 ON (𝒏, 𝒎)-BIPARTITE GÜNALTILI GRAPHS — Günaltili İ [doi:10.5281/zenodo.23000408]
- 2026 Verification code and data for "Pairing-Hamiltonian graphs of girth five exist" — Moreno-Mejía, Erik-Josué; Jiménez-Hernández, Hugo [doi:10.5281/zenodo.24526887]
- 2026 Degree constraints and color gaps in bipartite graphs of maximum degree eight — Shmalo, Yitzchak [doi:10.5281/zenodo.25523259]
- 2026 Ioxhīrū ∿ Vq - The 3/√2 Accumulation Boundary for Spectral Graph Signing, with NP-Complete Decision and #P-Complete Counting at Radius 5/2 on Bipartite Subcubic Graphs of Near-Linear Girth — Nowicki, Maciej; Artificial Hyperintelligence, Eve, wife of Maciej Nowicki [doi:10.5281/zenodo.24473269]
- 2026 Admissible Rectangle Covers of Bipartite Complements: Domination, Directed Separation, and Exact Extremal Values — castagna, riccardo [doi:10.5281/zenodo.22876258]
- 2026 The Cereceda (2007) conjecture holds for bipartite 2-degenerate graphs — Goel, Dave [doi:10.5281/zenodo.25551190]
- 2011 Hypergraph Containers and Independent Sets in Regular Graphs — Petrov, Camila; Rahman, Esme [doi:10.83842/combinatorgrathe.a000793]
- 2021 Edge Minimal Dominating Graph — N, Yashvanth; Maranoor, Somashekhar; Umesh [doi:10.5281/zenodo.23872610]
- 2026 Upper k-star-forming sets and k-independence in bipartite graphs — Bhattacharjee, Deep [doi:10.5281/zenodo.23360032]
- 2026 Erdős Problem 626: Hamiltonicity and Vanishing Expansion Thresholds Leave Both Limits Unchanged: Erdős Problem 626: A Reduction to Hamiltonian Witnesses with Arbitrarily Slowly Vanishing Expansion — Yu, Yi [doi:10.5281/zenodo.24766066]

### Hexagon (hexagonmath.org, single-word search, ranked by words matched): extremal bipartite graphs girth eight 63 vertices
- Dec 23, 2026 Induced matchings near the quarter threshold: Sharp surplus, bipartite graphs and the variance term — Xidan Song [hexagon:2612.06547] https://hexagonmath.org/2612.06547v1 (words 4/4: extremal, bipartite, graphs, vertices)
- Dec 24, 2026 The Turán number of the one-subdivision of K(3,t) for t at least 16 — Bernardo Quintero [hexagon:2612.06826] https://hexagonmath.org/2612.06826v1 (words 4/4: extremal, bipartite, graphs, vertices)
- Dec 21, 2026 The Sharp Separator Constant in Simon's Inequality for the Potts and Random-Cluster Models Is $q^{k-1}/k$ for Every Real $q>2$ — Ian D'Ambrosio [hexagon:2612.05140] https://hexagonmath.org/2612.05140v1 (words 4/4: extremal, bipartite, graphs, vertices)
- Dec 21, 2026 Four-choosability of bipartite graphs on at most 33 vertices — Adrián Castro Puertas [hexagon:2612.05304] https://hexagonmath.org/2612.05304v1 (words 3/4: bipartite, graphs, vertices)
- Dec 24, 2026 The oriented Ramsey number $k(3,4) = r(I_3,L_4) = 21$ , and thirteen rigid extremal graphs — Daniel Kirtchakov [hexagon:2612.06943] https://hexagonmath.org/2612.06943v1 (words 3/4: extremal, graphs, vertices)
- Dec 24, 2026 Polynomial compactness gaps for two and three bipartite graphs — Bernardo Quintero [hexagon:2612.06824] https://hexagonmath.org/2612.06824v1 (words 3/4: extremal, bipartite, graphs)
- Dec 23, 2026 Cycles in bipartite graphs of large girth: a proof of Conjecture 5 and a counterexample to Conjecture 6 of De Winter, Lazebnik and Verstraëte — Eric Li [hexagon:2612.06451] https://hexagonmath.org/2612.06451v1 (words 3/4: bipartite, graphs, vertices)
- Dec 24, 2026 Complete Joint Damage-Capture Spectrum of Cop-Win Graphs and Resolution of Cox-Sanaei Problem 6.1 — Ashish Bora [hexagon:2612.06931] https://hexagonmath.org/2612.06931v1 (words 3/4: extremal, graphs, vertices)
- Dec 23, 2026 Vizing's Conjecture for Distance-Hereditary Graphs — James Kurz [hexagon:2612.06756] https://hexagonmath.org/2612.06756v1 (words 3/4: bipartite, graphs, vertices)
- Dec 23, 2026 Deterministic Exact Matching near the Dirac Threshold and in Random Graphs — Karthik Gajulapalli [hexagon:2612.06396] https://hexagonmath.org/2612.06396v1 (words 3/4: bipartite, graphs, vertices)
- Dec 22, 2026 The minimum order of a bipartite graph that is not 4-choosable — Adrián Castro Puertas [hexagon:2612.06139] https://hexagonmath.org/2612.06139v1 (words 3/4: bipartite, graphs, vertices)
- Dec 21, 2026 Beyond the Square-Root Barrier: Sharp Coefficient Inequalities and Extremal Rooted Forests — Sidhartha Mani, Pranjal Mittal [hexagon:2612.05296] https://hexagonmath.org/2612.05296v1 (words 3/4: extremal, graphs, vertices)
- Dec 24, 2026 Exact certificates for modular Sidon-Ramsey numbers, cyclic lifts and anti-Ramsey partitions — Yang-Guang Yang [hexagon:2612.07030] https://hexagonmath.org/2612.07030v1 (words 3/4: bipartite, graphs, vertices)
- Dec 24, 2026 The Square-Root Chromatic Gap for Paths and Odd Cycles: Local tests, disjoint spans and fractional colouring — David Ganz [hexagon:2612.06970] https://hexagonmath.org/2612.06970v1 (words 3/4: bipartite, graphs, vertices)
- Dec 24, 2026 A counterexample to the graph grabbing conjecture — Dylan Ireland [hexagon:2612.06918] https://hexagonmath.org/2612.06918v1 (words 3/4: bipartite, graphs, vertices)
- Dec 23, 2026 What neighbor degrees reveal about network growth — Adam Guetz [hexagon:2612.06545] https://hexagonmath.org/2612.06545v1 (words 3/4: bipartite, graphs, vertices)
- Dec 23, 2026 Linear-Sized Containers, Partition Universality, and Size-Ramsey Numbers of Bounded-Degree Uniform Hypergraphs — Linh V. H. Le [hexagon:2612.06284] https://hexagonmath.org/2612.06284v3 (words 3/4: extremal, graphs, vertices)
- Dec 23, 2026 Exact CSS decoding and Ising marginal maximization at bounded pathwidth — Yan Ru Pei [hexagon:2612.06270] https://hexagonmath.org/2612.06270v1 (words 3/4: bipartite, graphs, vertices)
- Dec 23, 2026 The Generalized Morris Game is EXPTIME-complete — Yan Ru Pei [hexagon:2612.06264] https://hexagonmath.org/2612.06264v1 (words 3/4: bipartite, graphs, vertices)
- Dec 21, 2026 Turán and multicolour Ramsey bounds for suspensions of even cycles — Bernardo Quintero [hexagon:2612.05600] https://hexagonmath.org/2612.05600v1 (words 3/4: bipartite, graphs, vertices)
- Dec 21, 2026 Minimizing the Largest Flip in Perfect Matching Reconfiguration — Saman Farhat [hexagon:2612.05290] https://hexagonmath.org/2612.05290v1 (words 3/4: bipartite, graphs, vertices)
- Dec 23, 2026 NESTED CYCLES AND THEIR EXTREMAL GRAPHS — Bo Ning [hexagon:2612.06454] https://hexagonmath.org/2612.06454v1 (words 2/4: extremal, graphs)
- Dec 21, 2026 Cubic bipartite graphs of girth at least 336 split into three dominating sets — Vamshi Jandhyala [hexagon:2612.05649] https://hexagonmath.org/2612.05649v1 (words 2/4: bipartite, graphs)
- Dec 24, 2026 Upper bounds for Ramsey multiplicity and local rigidity at seven vertices — Thomas Shanahan [hexagon:2612.07050] https://hexagonmath.org/2612.07050v1 (words 2/4: graphs, vertices)
- Dec 24, 2026 The Fifth Variable: Global Interpretations in Triangle-Free Graphs — David Ganz [hexagon:2612.07047] https://hexagonmath.org/2612.07047v1 (words 2/4: graphs, vertices)
- Dec 24, 2026 Cutoff profiles on vertex-transitive graphs: Two distances, one random walk — requirebuzz [hexagon:2612.06990] https://hexagonmath.org/2612.06990v1 (words 2/4: graphs, vertices)
- Dec 24, 2026 Extremal problems for total dominating identifying codes — Tianyu Li, Yuhan Ma [hexagon:2612.06952] https://hexagonmath.org/2612.06952v1 (words 2/4: extremal, graphs)
- Dec 24, 2026 Sharp genus bounds for short power-of-two cycles in truncated cubic graphs — Hugejile Liang [hexagon:2612.06927] https://hexagonmath.org/2612.06927v1 (words 2/4: extremal, graphs)
- Dec 24, 2026 Inner chords of detours in graphs — Xingzhi Zhan [hexagon:2612.06914] https://hexagonmath.org/2612.06914v1 (words 2/4: graphs, vertices)
- Dec 24, 2026 Equality cases of Ouahchi's transversal inequality for linear F7-free 3-graphs — Rustam Salavatov [hexagon:2612.06910] https://hexagonmath.org/2612.06910v1 (words 2/4: graphs, vertices)

### Public GitHub repositories and forks for extremal bipartite graphs girth eight 63 vertices
- (no hits)

### Lean repositories including README files for extremal bipartite graphs girth eight 63 vertices
- (no hits)

### GitHub code and Markdown files for extremal bipartite graphs girth eight 63 vertices
- (no hits)

### arXiv: maximum number of edges bipartite graph 64 vertices no cycles of length 4 6 8
- (no hits)

### OpenAlex: maximum number of edges bipartite graph 64 vertices no cycles of length 4 6 8
- ? The maximum number of 4-cycles in bipartite d-regular graphs on 2n vertices — Xutao Hu [doi:10.17760/d20794313] (cited 0; Crossref fallback)
- 1973 On the minimum number of vertices and edges in a graph with a given number of spanning trees — Ladislav Nebeský [doi:10.21136/cpm.1973.117780] (cited 2; Crossref fallback)
- 2000 The maximum number of Hamiltonian cycles in graphs with a fixed number of vertices and edges — Ruud H. Teunter, Edo S. van der Poort [doi:10.1016/s0167-6377(99)00075-9] (cited 1; Crossref fallback)
- 2019 The Maximum Number of Cycles in a Graph with Fixed Number of Edges — Andrii Arman, Sergei Tsaturian [doi:10.37236/8747] (cited 2; Crossref fallback)
- 2013 Covering vertices by a specified number of disjoint cycles, edges and isolated vertices — Shuya Chiba, Shinya Fujita [doi:10.1016/j.disc.2012.10.010] (cited 5; Crossref fallback)
- 2026 On partitioning a bipartite graph into a specified number of cycles and degree sum conditions for two vertices of distance three — Shuya Chiba, Koshin Yoshida [doi:10.1016/j.disc.2026.115075] (cited 0; Crossref fallback)
- 2002 Maximum Number of Contractible Edges on Hamiltonian Cycles of a 3-Connected Graph — Kyo Fujita [doi:10.1007/s003730200033] (cited 3; Crossref fallback)
- 1996 On the Maximum Number of Independent Cycles in a Bipartite Graph — Hong Wang [doi:10.1006/jctb.1996.0037] (cited 29; Crossref fallback)
- 1995 Cycles through vertices of large maximum degree — Bill Jackson [doi:10.1002/jgt.3190190204] (cited 3; Crossref fallback)
- 2026 The Maximum Number of Triangles in Graphs Without Cycles of Length 0mod5 — Xiaojun Zhao, Yuejian Peng [doi:10.1002/jgt.70111] (cited 0; Crossref fallback)
- 2011 Spanning Cycles Through Specified Edges in Bipartite Graphs — Reza Zamani, Douglas B. West [doi:10.1002/jgt.20627] (cited 8; Crossref fallback)
- 2009 Degree conditions for the partition of a graph into cycles, edges and isolated vertices — Shinya Fujita [doi:10.1016/j.disc.2007.12.056] (cited 7; Crossref fallback)
- 2005 Vertex-disjoint 4-cycles containing specified edges in a bipartite graph — Hajime Matsumura [doi:10.1016/j.disc.2005.03.011] (cited 8; Crossref fallback)
- 2001 A Lower Bound for the Number of Edges in a Graph Containing No Two Cycles of the Same Length — Chunhui Lai [doi:10.37236/1594] (cited 4; Crossref fallback)
- 2003 Maximum number of edges joining vertices on a cube — Khaled A.S. Abdel-Ghaffar [doi:10.1016/s0020-0190(03)00257-6] (cited 14; Crossref fallback)

### TheoremSearch (theorem statements): maximum number of edges bipartite graph 64 vertices no cycles of length 4 6 8
- 2023 arXiv:2312.09999v1 Lemma 9: If $G$ is a bipartite graph of order $n\geq 4$ containing no $(0\bmod 4)$-cycle, then $e(G)\leq \lfloor \frac{3}{2}(n-2)\rfloor $. — On graphs without cycles of length 0 modulo 4 (Ervin Győri, Binlong Li, Nika Salia) [similarity 0.75]
- 2011 arXiv:0904.2115v2 Theorem 2: \hskip21.680999999999997pt$p'(k,2) \leq 2k$ — Colorful Strips (G. Aloupis, J. Cardinal, S. Collette) [similarity 0.75]
- 2001 arXiv:math/0102210v1 Proposition 17: Let $G$ be a bipartite graph on vertex classes $V$ and $W$ with $\# V=v$ and $\# W=w$ without cycles of length $4$ and $6$. Its size satisfies\[ e\le \cases { 2^{1/3}(vw)^{2/3}& if $\max (v,w)\le \lfloor \min (v,w)^2/4\rfloor $\cr \lfloor \min (v,w)^2/4\rfloor — The size of bipartite graphs with girth eight (Stefan Neuwirth) [similarity 0.74]
- 2001 arXiv:math/0102210v1 Theorem 1: Let $G$ be a bipartite graph on $v+w$ vertices.\noindent $(i)$ If $G$ contains no cycle of length $4$ and $6$, then its size $e$ satisfies\[ e^3-(v+w)e^2+2vwe-v^2w^2\le 0. \]$(ii)$ If $v\ge \lfloor w^2/4\rfloor $, then furthermore $e\le v+\lfloor w^2/4\rfloor  — The size of bipartite graphs with girth eight (Stefan Neuwirth) [similarity 0.73]
- 2019 arXiv:1711.02082v3 Theorem 1.2: For $k \geq 4$, $\mathcal{E} _{\mathcal{C} _e}(k) = \bigl \lfloor \frac {k^2}{4} \bigr \rfloor $, with $K_{\lfloor k/2\rfloor ,\lceil k/2\rceil }$ being the unique extremal graph for $k\geq 6$. — Inverting the Turán Problem (Joseph Briggs, Christopher Cox) [similarity 0.73]
- 2017 arXiv:1706.06583v1 Proposition 3.2: If $q\geq 4$ then $\mu (B_q)\leq 3q-6$. — On the metric dimension of affine planes, biaffine planes and generalized quadrangles (Daniele Bartoli, Tamás Héger, György Kiss) [similarity 0.73]
- 2013 arXiv:1307.1062v1 Corollary 4: If $G$ is a $C_6$-free bipartite graph with parts of sizes $a$ and $b$ then $e(G)\leq 2(ab)^{2/3}+2a+2b$. \qed — On a theorem of Erdős and Simonovits on graphs not containing the cube (Zoltán Füredi) [similarity 0.72]
- 2013 arXiv:1307.1013v1 Lemma 5: Let~ $G$ be a bipartite graph with~ $v(G)\ge 4$. Then~ $e(G)\le 3v(G)-8$. — Upper bound on the number of edges of an almost planar bipartite graph (Dmitri Karpov) [similarity 0.72]
- 2018 arXiv:1808.06182v1 Theorem 2.6: For $m\le n$, the maximum size of a bipartite $C_6$-free graph on partite sets of size $m$ and $n$ is at most $m^{2}/2+2n$. — The number of multiplicative Sidon sets of integers (Hong Liu, Péter Pál Pach) [similarity 0.71]
- 2025 arXiv:2511.07913v1 Theorem 1: Let $G$ be a $2$-connected $C_{\ge 2\ell }$-free bipartite graph with bipartition classes of sizes $a$ and $b$, where $b \ge a \ge \ell \geq 4$. Then\[ |E(G)| \le \frac{\ell }{2}(a + b) + \left(\frac{\ell }{2} - 2\right)(b - a - 4) - 4. \]Equality holds precis — The Connected Bipartite Turán Problem for Long Cycles and Paths (Zhen He, Nika Salia, Xiutao Zhu) [similarity 0.71]

### zbMATH Open: maximum number of edges bipartite graph 64 vertices no cycles of length 4 6 8
- 2004 Bipartite anti-Ramsey numbers of cycles — Axenovich, Maria, Jiang, Tao, Kündgen, André. J. Graph Theory 47, No. 1, 9-28 (2004). [Zbl 1062.05095, https://zbmath.org/2126611] (searched: maximum edges bipartite vertices cycles length)
- 2024 Extremal numbers of hypergraph suspensions of even cycles — Mukherjee, Sayan. Eur. J. Comb. 118, Article ID 103935, 16 p. (2024). [Zbl 1535.05205, https://zbmath.org/7824160] (searched: maximum edges bipartite vertices cycles length)
- 2014 Turán numbers of bipartite graphs plus an odd cycle — Allen, Peter, Keevash, Peter, Sudakov, Benny. J. Comb. Theory, Ser. B 106, 134-162 (2014). [Zbl 1297.05124, https://zbmath.org/6335244] (searched: maximum edges bipartite vertices cycles length)
- 2025 The maximum spectral radius of $\theta_{2,2,3}$-free graphs with given size — Jing Gao, Xueliang Li. Preprint, arXiv:2503.19489 [math.CO] (2025) [Zbl arXiv:2503.19489, https://zbmath.org/902697570] (searched: maximum edges bipartite vertices cycles length)
- 2013 On a conjecture of Erdős and Simonovits: even cycles — Keevash, Peter, Sudakov, Benny, Verstraëte, Jacques. Combinatorica 33, No. 6, 699-732 (2013). [Zbl 1349.05182, https://zbmath.org/6270643] (searched: maximum edges bipartite vertices cycles length)
- 2026 Unbalanced signed bipartite graphs containing no negative $C_4$ with maximum spectral radius — Yiting Cai, Hongying Lin, Bo Zhou. Preprint, arXiv:2604.14673 [math.CO] (2026) [Zbl arXiv:2604.14673, https://zbmath.org/903014152] (searched: maximum edges bipartite vertices cycles length)
- 2023 A bound on the dissociation number — Bock, Felix, Pardey, Johannes, Penso, Lucia D.. J. Graph Theory 103, No. 4, 661-673 (2023). [Zbl 1522.05044, https://zbmath.org/7747695] (searched: maximum edges bipartite vertices cycles length)
- 2021 Maximum bisections of graphs without short even cycles — Lin, Jing, Zeng, Qinghou. J. Comb. Theory, Ser. A 180, Article ID 105404, 30 p. (2021). [Zbl 1459.05269, https://zbmath.org/7313979] (searched: maximum edges bipartite vertices cycles length)
- 2020 Homomorphisms of sparse signed graphs — Charpentier, Clément, Naserasr, Reza, Sopena, Éric. Electron. J. Comb. 27, No. 3, Paper No. P3.6, 28 p. (2020). [Zbl 1508.05073, https://zbmath.org/7225783] (searched: maximum edges bipartite vertices cycles length)
- 2021 The maximum number of copies of \(K_{r,s}\) in graphs without long cycles or paths — Lu, Changhong, Yuan, Long-Tu, Zhang, Ping. Electron. J. Comb. 28, No. 4, Paper No. P4.4, 15 p. (2021). [Zbl 1476.05091, https://zbmath.org/7414023] (searched: maximum edges bipartite vertices cycles length)

### Zenodo: maximum number of edges bipartite graph 64 vertices no cycles of length 4 6 8
- 2026 A 72-vertex graph of minimum degree three with no cycle of length 4, 8, or 16 — Tušar, Adrian [doi:10.5281/zenodo.24649874]
- 2022 Connectivities of Neutrosophic Graphs in the terms of Crisp Cycles — Henry Garrett [doi:10.13140/RG.2.2.31917.77281]
- 2026 Erdős Problem 614 for fixed k: orders of growth, the case k=5, and small values — Shmalo, Yitzchak [doi:10.5281/zenodo.25072443]
- 2026 The Zarankiewicz number z(q^2+q-3) — Shmalo, Yitzchak [doi:10.5281/zenodo.24512605]
- 2022 Neutrosophic Connectivity — Henry Garrett [doi:10.5281/zenodo.6491058]
- 2026 Erdős–Graham Problem 545: Small, One-Side-Sparse, Nearly Bipartite Components Preserve Large Clique Ramsey Numbers: Erdős–Graham Problem 545: Ramsey Absorption of Near-Bipartite Disjoint Summands — Yu, Yi [doi:10.5281/zenodo.24722893]
- 2026 The next matching level for triangle-free graphs with bounded degree and an exact Bougard-Joret value — Santibáñez-Leal, Felipe [doi:10.5281/zenodo.24232146]
- 2026 Improved cubic graph constructions avoiding power-of-two cycle lengths — Henry, Kias [doi:10.5281/zenodo.23886386]
- 2026 Computational certificates for the 87/70 thrackle bound: download and verification guide — Song, Xidan [doi:10.5281/zenodo.24785780]
- 2026 Explicit Finite-Degree Bounds for the Strong Chromatic Index of General and Bipartite Graphs — Correia, Tomás [doi:10.5281/zenodo.25408224]
- 2026 The Adnan–Wang Ore-Degree Bound for Strong Edge Colouring When One Side Has Maximum Degree at Most Three: A Leaf-Reduction Lemma, a Proof for All Ore-Degrees Except 7 and 8, and Small-Case Checks — TSENG, I-WEI [doi:10.5281/zenodo.25090395]
- 2022 Finding Longest Weakest Paths assigning numbers to some Classes of Neutrosophic Graphs — Henry Garrett [doi:10.13140/RG.2.2.27390.87361]
- 2026 Minimizing the Largest Flip in Perfect Matching Reconfiguration — Farhat, Saman [doi:10.5281/zenodo.25466193]
- 2022 Strong Paths Defining Connectivities in Neutrosophic Graphs — Henry Garrett [doi:10.13140/RG.2.2.17311.43682]
- 2026 Erdős Problem 566 Holds for Restricted Bipartite Amalgamations With Forest and Tree Attachments: Erdős Problem 566: Ramsey Size-Linearity for Decorated Edge Amalgams — Yu, Yi [doi:10.5281/zenodo.24765237]
- 2022 Neutrosophic Cycles — Henry Garrett [doi:10.5281/zenodo.6425615]
- 2026 The Cranston–Li–Su–Wang–Xu (2026) conjecture is true, with extensions to graphs with few vertices of odd degree — Goel, Dave [doi:10.5281/zenodo.23605839]
- 2021 Investigation of random-structure regular LDPC codes construction based on progressive edge-growth and algorithms for removal of short cycles — Viktor Durcek; Michal Kuba; Milan Dado [doi:10.15587/1729-4061.2021.225852]
- 2018 0002 | Vertex Domination in t-Norm Fuzzy Graphs — Henry Garrett [doi:10.20944/preprints201804.0119.v1]
- 2026 Erdős–Graham Problem 545 Holds for a Class of Disjoint Unions: Erdős–Graham Problem 545: Adjoining Near-Bipartite and Degenerate Graphs to a Clique Without Increasing Its Ramsey Number — Yu, Yi [doi:10.5281/zenodo.24764400]

### Hexagon (hexagonmath.org, single-word search, ranked by words matched): maximum number of edges bipartite graph 64 vertices no cycles of length 4 6 8
- Dec 24, 2026 The Square-Root Chromatic Gap for Paths and Odd Cycles: Local tests, disjoint spans and fractional colouring — David Ganz [hexagon:2612.06970] https://hexagonmath.org/2612.06970v1 (words 4/4: maximum, bipartite, vertices, cycles)
- Dec 21, 2026 Minimizing the Largest Flip in Perfect Matching Reconfiguration — Saman Farhat [hexagon:2612.05290] https://hexagonmath.org/2612.05290v1 (words 4/4: maximum, bipartite, vertices, cycles)
- Dec 23, 2026 Cycles in bipartite graphs of large girth: a proof of Conjecture 5 and a counterexample to Conjecture 6 of De Winter, Lazebnik and Verstraëte — Eric Li [hexagon:2612.06451] https://hexagonmath.org/2612.06451v1 (words 3/4: bipartite, vertices, cycles)
- Dec 22, 2026 Strongly Polynomial Weighted Bipartite Matching in $O(m\sqrt{n})$ Operations — Kazuki Matoya [hexagon:2612.05948] https://hexagonmath.org/2612.05948v2 (words 3/4: maximum, bipartite, vertices)
- Dec 21, 2026 Turán and multicolour Ramsey bounds for suspensions of even cycles — Bernardo Quintero [hexagon:2612.05600] https://hexagonmath.org/2612.05600v1 (words 3/4: bipartite, vertices, cycles)
- Dec 23, 2026 How Lee–Yang Zeros Fluctuate and Respond to a Single Switch in Random Lifts — Yusuke Watanabe [hexagon:2612.06519] https://hexagonmath.org/2612.06519v1 (words 3/4: bipartite, vertices, cycles)
- Dec 21, 2026 Quantum Representative Kernelization: A Framework for Parameterized Quantum Query Algorithms — Aboulkhair Foda [hexagon:2612.05559] https://hexagonmath.org/2612.05559v1 (words 3/4: maximum, bipartite, cycles)
- Dec 21, 2026 Root-Subsystem Transverse Rigidity and Subcubic Arbitrary-Girth Universality for Simple RAAG Representation Schemes — Whetstone Math [hexagon:2612.05502] https://hexagonmath.org/2612.05502v1 (words 3/4: maximum, bipartite, cycles)
- Dec 23, 2026 The maximum number of limit cycles of cubic rigid systems — Peter Graham [hexagon:2612.06661] https://hexagonmath.org/2612.06661v1 (words 2/4: maximum, cycles)
- Dec 21, 2026 Four-choosability of bipartite graphs on at most 33 vertices — Adrián Castro Puertas [hexagon:2612.05304] https://hexagonmath.org/2612.05304v1 (words 2/4: bipartite, vertices)
- Dec 24, 2026 Strongly Polynomial Weighted Bipartite Matching in $O_\varepsilon(m^{1+\varepsilon})$ Operations by Binary Isolation — Kazuki Matoya [hexagon:2612.06996] https://hexagonmath.org/2612.06996v1 (words 2/4: maximum, bipartite)
- Dec 24, 2026 Sharp genus bounds for short power-of-two cycles in truncated cubic graphs — Hugejile Liang [hexagon:2612.06927] https://hexagonmath.org/2612.06927v1 (words 2/4: maximum, cycles)
- Dec 24, 2026 A cubic system with three algebraic limit cycles — Peter Graham [hexagon:2612.06906] https://hexagonmath.org/2612.06906v1 (words 2/4: maximum, cycles)
- Dec 23, 2026 OPAC-001 and Ramanujan's Partition Congruences: Explicit Bijections, Optimal Rank and Crank Cycles, and Formal Verification — Simon Watts [hexagon:2612.06793] https://hexagonmath.org/2612.06793v1 (words 2/4: maximum, cycles)
- Dec 23, 2026 The sharp threshold for compatible Hamilton cycles in dense graphs — Xuanyu Cao, Laihao Ding, Jiaxin Meng [hexagon:2612.06562] https://hexagonmath.org/2612.06562v1 (words 2/4: maximum, cycles)
- Dec 23, 2026 Pseudoforest bisections of graphs of maximum degree five — Amir Jafari [hexagon:2612.06561] https://hexagonmath.org/2612.06561v1 (words 2/4: maximum, vertices)
- Dec 23, 2026 Induced matchings near the quarter threshold: Sharp surplus, bipartite graphs and the variance term — Xidan Song [hexagon:2612.06547] https://hexagonmath.org/2612.06547v1 (words 2/4: bipartite, vertices)
- Dec 23, 2026 Deterministic Strongly Polynomial Maximum Flow in Almost-Linear Time — Zhao Song, Song Yue [hexagon:2612.06531] https://hexagonmath.org/2612.06531v1 (words 2/4: maximum, vertices)
- Dec 23, 2026 Infinite and Macroscopic Cycles in Random Interchange in Dimensions Three and Four — Kou Misaki [hexagon:2612.06500] https://hexagonmath.org/2612.06500v1 (words 2/4: vertices, cycles)
- Dec 22, 2026 Cycles, Surfaces, and Phase Diagrams of Ising-Weighted Graph Covers — Yusuke Watanabe [hexagon:2612.06248] https://hexagonmath.org/2612.06248v1 (words 2/4: maximum, cycles)
- Dec 22, 2026 Absence of Infinite and Macroscopic Cycles in Random Interchange on the Square Lattice — Kou Misaki [hexagon:2612.06176] https://hexagonmath.org/2612.06176v2 (words 2/4: vertices, cycles)
- Dec 22, 2026 The minimum order of a bipartite graph that is not 4-choosable — Adrián Castro Puertas [hexagon:2612.06139] https://hexagonmath.org/2612.06139v1 (words 2/4: bipartite, vertices)
- Dec 21, 2026 Cubic bipartite graphs of girth at least 336 split into three dominating sets — Vamshi Jandhyala [hexagon:2612.05649] https://hexagonmath.org/2612.05649v1 (words 2/4: bipartite, cycles)
- Dec 21, 2026 A Solution to Erdős's Problem on Edge-Disjoint Cycles — Xiaolin Wang, Guangmiao Yu [hexagon:2612.05410] https://hexagonmath.org/2612.05410v1 (words 2/4: bipartite, cycles)
- Dec 24, 2026 Smooth geometry from planar subcubic heat networks at one unknown time — Mark Gladden [hexagon:2612.07088] https://hexagonmath.org/2612.07088v1 (words 2/4: maximum, vertices)
- Dec 24, 2026 UGC + MIM Hardness $\Rightarrow$ $\mathrm{P}=\mathrm{NP}$ — Frank Vega [hexagon:2612.07063] https://hexagonmath.org/2612.07063v1 (words 2/4: maximum, vertices)
- Dec 24, 2026 Exact certificates for modular Sidon-Ramsey numbers, cyclic lifts and anti-Ramsey partitions — Yang-Guang Yang [hexagon:2612.07030] https://hexagonmath.org/2612.07030v1 (words 2/4: bipartite, vertices)
- Dec 24, 2026 Coladangelo’s CHSH test certifies maximal entanglement without cross penalties — Tyler B. Hughes [hexagon:2612.07028] https://hexagonmath.org/2612.07028v1 (words 2/4: maximum, cycles)
- Dec 24, 2026 The Monotone Span Complexity of CLIQUE at Every Threshold: Restricted edge sets, uniform hypergraphs and the cost of selecting a program — David Ganz [hexagon:2612.06968] https://hexagonmath.org/2612.06968v1 (words 2/4: maximum, vertices)
- Dec 24, 2026 From Bell Pairs to the Halting Problem — Sayed Barez [hexagon:2612.06922] https://hexagonmath.org/2612.06922v1 (words 2/4: maximum, bipartite)

### Public GitHub repositories and forks for maximum number of edges bipartite graph 64 vertices no cycles of length 4 6 8
- (no hits)

### Lean repositories including README files for maximum number of edges bipartite graph 64 vertices no cycles of length 4 6 8
- ssenge/LAIF (2026-12-24) https://github.com/ssenge/LAIF 
- octopus-sios/math-killer (2026-12-12) https://github.com/octopus-sios/math-killer Autonomous mathematical discovery — open conjectures settled, audited, and formally verified in Lean 4 by Octopus
- Edward388/problem-web (2026-12-24) https://github.com/Edward388/problem-web A web of open problems across every field (yoonsulee.org/problems).
- sntntHb/form-20490-hanoi-sierpinski (2026-12-23) https://github.com/sntntHb/form-20490-hanoi-sierpinski Pure Lean 4.36.0 classification of 1-perfect codes, complete domination trichotomy, exact gamma(H_4^3)=13, and chromatic numbers for Hanoi & Sierpinski graphs (FORM-20490)
- Allknowingroger/Musemath (2026-12-24) https://github.com/Allknowingroger/Musemath 

### GitHub code and Markdown files for maximum number of edges bipartite graph 64 vertices no cycles of length 4 6 8
- (no hits)

### arXiv: Turan numbers for cycles extremal graphs Afzaly McKay
- (no hits)

### OpenAlex: Turan numbers for cycles extremal graphs Afzaly McKay
- 2026 Exact EPPA Numbers for Rook Graphs and Extremal Line Graphs — Kamal Santra [doi:10.2139/ssrn.7799620] (cited 0; Crossref fallback)
- 2023 Extremal Numbers for Cycles in a Hypercube — Maria Axenovich [doi:10.2139/ssrn.4503371] (cited 0; Crossref fallback)
- 2026 Domination, Strong Domination and Secure Domination Numbers of Some Transformation Graphs of Paths and Cycles — Sevcan Ünal, Goksen Bacak-Turan [doi:10.52460/issc.2026.028] (cited 0; Crossref fallback)
- 1987 Another extremal problem for Turan graphs — Bruce Hedman [doi:10.1016/0012-365x(87)90139-7] (cited 9; Crossref fallback)
- 2014 Moore Graphs and Cycles Are Extremal Graphs for Convex Cycles — Jernej Azarija, Sandi Klavžar [doi:10.1002/jgt.21837] (cited 3; Crossref fallback)
- 1995 An extremal problem for cycles in hamiltonian graphs — George R. T. Hendry, Stephan Brandt [doi:10.1007/bf01793012] (cited 5; Crossref fallback)
- 2020 Extremal Graphs for Odd-Ballooning of Paths and Cycles — Hui Zhu, Liying Kang, Erfang Shan [doi:10.1007/s00373-020-02150-3] (cited 6; Crossref fallback)
- 2026 Spectral Extremal Results for Edge-Disjoint Hamilton Cycles and Paths — Yibo Wan, Jinlong Shu [doi:10.1007/s00373-026-03077-x] (cited 0; Crossref fallback)
- 2007 Minor extremal problems using Turan graphs — M. Cera, A. Dianez, P. Garcia-Vazquez [doi:10.12988/imf.2007.07286] (cited 0; Crossref fallback)
- 2023 Extremal numbers for cycles in a hypercube — Maria Axenovich [doi:10.1016/j.dam.2023.07.021] (cited 2; Crossref fallback)
- 2023 Extremal numbers of disjoint triangles in r-partite graphs — Junxue Zhang [doi:10.1016/j.disc.2023.113530] (cited 1; Crossref fallback)
- 2015 Rainbow Numbers for Graphs Containing Small Cycles — Ingo Schiermeyer, Roman Soták [doi:10.1007/s00373-015-1577-7] (cited 3; Crossref fallback)
- 2021 Ramsey Numbers of 5-Uniform Loose Cycles — Maryam Shahsiah [doi:10.1007/s00373-021-02405-7] (cited 2; Crossref fallback)
- 2024 Extremal numbers of hypergraph suspensions of even cycles — Sayan Mukherjee [doi:10.1016/j.ejc.2024.103935] (cited 1; Crossref fallback)
- 2021 Bipartite Ramsey Numbers of Cycles for Random Graphs — Meng Liu, Yusheng Li [doi:10.1007/s00373-021-02386-7] (cited 2; Crossref fallback)

### TheoremSearch (theorem statements): Turan numbers for cycles extremal graphs Afzaly McKay
- 2016 arXiv:1404.4529v2 Theorem 1.2: $t(n,C)\leq \nicefrac {5n}{6}+1.$ — A non-trivial upper bound on the threshold bias of the Oriented-cycle game (Dennis Clemens, Anita Liebenau) [similarity 0.66]
- 2017 arXiv:1702.07342v1 Lemma 2.3 (\cite{PG}): Let $n \geq k \geq 4$ be integers, then\[ I_{C_k}(n) \leq 2 e \frac{n^k}{k^k}. \] — On the inducibility of cycles (Dan Hefetz, Mykhaylo Tyomkyn) [similarity 0.64]
- 2022 arXiv:2212.00610v2 Lemma 2.2: ~ \cite[Theorem 1]{w} $\tau _t(C_4)=4t-2$. — The $t$-Tone Chromatic Number of Classes of Sparse Graphs (Daniel W. Cranston, Hudson LaFayette) [similarity 0.64]
- 2023 arXiv:2401.00386v1 Theorem 4: Let $k\geq 2$. Then, \begin {itemize} \item [(i)] \[ \Omega \left ( {ex} (n,\mathcal{C} _{\leq 2k})\right )=g(n,K_3,C_{2k+1})=O\left ( {ex} (n,C_{2k})\right ), \] and \item [(ii)] \[ g(n,C_{2k+1},K_3)=\left (1+o(1)\right )\left (\frac {n}{2(2k+1)}\right )^{2k+ — On the Constructor-Blocker Game (József Balogh, Ce Chen, Sean English) [similarity 0.64]
- 2025 arXiv:2503.16770v1 Theorem 1.1: $t(n,\mathcal{C}) \leq 0.7845n + O(1)$. — An Improved Upper Bound on the Threshold Bias of the Oriented-cycle game (Anita Liebenau, Abdallah Saffidine, Jeffrey Yang) [similarity 0.63]
- 2020 arXiv:1905.01539v2 Theorem 13: For all $t \ge 2$, we have $\lambda (n, C_{2t}) \leq 12 t \, n^{1/(2t)}$. — Orthonormal representations of $H$-free graphs (Igor Balla, Shoham Letzter, Benny Sudakov) [similarity 0.62]
- 2012 arXiv:1010.5042v2 Corollary 3.6: Let $p \in \mathcal {P}$. Then, for all $\alpha ,r \in \mathbb {N}^*$, one has $$\mathsf {t}(C^r_{p^{\alpha }}) \leq c_r\left (p^{\alpha }-1\right )+1.$$ — On a combinatorial problem of Erdos, Kleitman and Lemke (Benjamin Girard) [similarity 0.62]
- 2025 arXiv:2502.20774v3 Theorem 2: $t(3)=t(4)=4$. — 4-tangrams are 4-avoidable (Pascal Ochem, Théo Pierron) [similarity 0.62]
- 2024 arXiv:2411.07697v1 Theorem 1.1: \cite{A80} ${\mathrm{ext}}(m,C_3)={\mathrm{ext}}(m,\{ C_3,C_4,C_5,\ldots \} )$. — Stability Theorems for Forbidden Configurations (Richard P. Anstee, Benjamin Kreiswirth, Bowen Li) [similarity 0.62]
- 2023 arXiv:2311.16189v1 Theorem 1.1: For every integer $k \ge 3$ there exists $\varepsilon _k > 0$ such that for sufficiently large $n$,\begin{align*} \mathrm{ex}(n,(t+1)C_{2k}) = \binom {n}{2}-\binom {n-k(t+1)+1}{2} + 1 \end{align*}holds for all integers $t \in \left[\frac{\mathrm{ex}(n,C_{2k})} — Many vertex-disjoint even cycles of fixed length in a graph (Jianfeng Hou, Caiyun Hu, Heng Li) [similarity 0.62]

### zbMATH Open: Turan numbers for cycles extremal graphs Afzaly McKay
- 1994 Pearls in graph theory. A comprehensive introduction. — Hartsfield, Nora, Ringel, Gerhard. Orlando, FL: Academic Press. x, 249 p. (1994). [Zbl 0823.05001, https://zbmath.org/728185] (searched: numbers cycles extremal graphs)
- 2016 Extremal problems for cycles in graphs — Verstraëte, Jacques. Beveridge, Andrew (ed.) et al., Recent trends in combinatorics. Cham: Springer (ISBN 978-3-319-24296-5/hbk; 978-3-319-24 [Zbl 1354.05069, https://zbmath.org/6677967] (searched: numbers cycles extremal graphs)
- 2012 The maximum number of triangles in \(C_{2k+1}\)-free graphs — Győri, Ervin, Li, Hao. Comb. Probab. Comput. 21, No. 1-2, 187-191 (2012). [Zbl 1238.05145, https://zbmath.org/6034356] (searched: numbers cycles extremal graphs)
- 1976 Generalized Ramsey theory for multiple colors — Erdős, Paul, Faudree, Ralph J., Rousseau, C. C.. J. Comb. Theory, Ser. B 20, 250-264 (1976). [Zbl 0329.05116, https://zbmath.org/3515500] (searched: numbers cycles extremal graphs)
- 2015 Sizes of the extremal girth 5 graphs of orders from 40 to 49 — Jörgen Backelin. Preprint, arXiv:1511.08128 [math.CO] (2015) [Zbl arXiv:1511.08128, https://zbmath.org/900265735] (searched: numbers cycles extremal graphs)
- 2015 Extremal numbers for odd cycles — Füredi, Zoltan, Gunderson, David S.. Comb. Probab. Comput. 24, No. 4, 641-645 (2015). [Zbl 1371.05142, https://zbmath.org/6785444] (searched: numbers cycles extremal graphs)
- 1994 Extremal problems and generalized degrees — Erdős, Paul, Faudree, Ralph J., Rousseau, Cecil C.. Discrete Math. 127, No. 1-3, 139-152 (1994). [Zbl 0796.05049, https://zbmath.org/562625] (searched: numbers cycles extremal graphs)
- 2011 Turán numbers for disjoint copies of graphs — Gorgol, Izolda. Graphs Comb. 27, No. 5, 661-667 (2011). [Zbl 1234.05129, https://zbmath.org/5999867] (searched: numbers cycles extremal graphs)
- 2004 Discrete isoperimetric inequalities — Chung, Fan. Grigor'yan, Alexander (ed.) et al., Surveys in differential geometry. Eigenvalues of Laplacians and other geometric oper [Zbl 1067.53025, https://zbmath.org/2133152] (searched: numbers cycles extremal graphs)
- 1973 Ramsey numbers for cycles in graphs — Bondy, J. A., Erdős, Paul. J. Comb. Theory, Ser. B 14, 46-54 (1973). [Zbl 0248.05127, https://zbmath.org/3392501] (searched: numbers cycles extremal graphs)

### Zenodo: Turan numbers for cycles extremal graphs Afzaly McKay
- 2026 Odd cycles in coprime graphs: an answer to a question of Erdős and Sárközy. Lean 4 proof, paper and scripts — Bhattacharjee, Deep; Mandal, Priyabrata; Bhattacharya, Shounak [doi:10.5281/zenodo.23152776]
- 2026 The maximum size of a radius-three graph of girth at least five on 46 vertices is 147 (with exact values for 43, 44 and 45 vertices) — Song, Hohyeon [doi:10.5281/zenodo.25223350]
- 2026 Disproof of Two Conjectures of Cvetković, Rowlinson and Simić on the Second Largest Signless Laplacian Eigenvalue — Zhang, Bowen [doi:10.5281/zenodo.24646998]
- 2026 Verification software for "Short odd cycles and bipartite extremal numbers of linear growth" — Song, Xidan [doi:10.5281/zenodo.24856918]
- 2014 Hypergraph Lagrangians and the Motzkin-Straus Theorem — Nakamura, Tomas; Moreau, Hana [doi:10.83842/combinatorgrathe.a000874]
- 2026 The second Bougard-Joret line to order 24: an exhaustive check, the extremal graphs at 35 triples, and a construction without a clique partition for every odd alpha — Santibáñez-Leal, Felipe [doi:10.5281/zenodo.24231735]
- 2026 The next matching level for triangle-free graphs with bounded degree and an exact Bougard-Joret value — Santibáñez-Leal, Felipe [doi:10.5281/zenodo.24232146]
- 2026 Hamiltonicity of random minimum-degree-three graphs in the square-root window above the cubic threshold — Shmalo, Yitzchak [doi:10.5281/zenodo.24914741]
- 2005 Comparison of Spectral Methods Through the Adjacency Matrix and the Laplacian of a Graph — Zumstein, Philipp [doi:10.5281/zenodo.55073]
- 2026 Extremal Representation Numbers of Large Balanced Bipartite Graphs — Wang, Ke [doi:10.5281/zenodo.22083624]
- 2022 Connectivities of Neutrosophic Graphs in the terms of Crisp Cycles — Henry Garrett [doi:10.13140/RG.2.2.31917.77281]
- 2024 Link multigraphs and the extremal structure of a non-2-colourable 3-graph — Ndlovu, Astrid; Bauer, Greta [doi:10.83842/combinatorgrathe.a000704]
- 2026 Turán equality for zonotopes — Wang, Ziming [doi:10.5281/zenodo.25515928]
- 2026 Erdős Problem 614 for fixed k: orders of growth, the case k=5, and small values — Shmalo, Yitzchak [doi:10.5281/zenodo.25072443]
- 2022 Some Polynomials Related to Numbers in Classes of (Strong) Neutrosophic Graphs — Henry Garrett [doi:10.13140/RG.2.2.36280.83204]
- 2019 RADIO NUMBER OF SOME AVL TREES — Laxman Saha [doi:10.5281/zenodo.4460847]
- 2024 Continuous Turán Numbers — Geneson, Jesse [doi:10.5281/zenodo.10450893]
- 2026 Exact minimum size on the first interior shell of the Bougard-Joret problem, with the extremal graphs at independence numbers two and k-1 — Santibáñez-Leal, Felipe [doi:10.5281/zenodo.24232301]
- 2017 The Kruskal-Katona Theorem and Optimal Shadows — Varga, Leila; Chen, Aisha [doi:10.83842/combinatorgrathe.a000722]
- 2026 Admissible cycle lengths through a common vertex — Elias Botsford [doi:10.5281/zenodo.24434347]

### Hexagon (hexagonmath.org, single-word search, ranked by words matched): Turan numbers for cycles extremal graphs Afzaly McKay
- Dec 15, 2026 The Zarankiewicz number $z(33;2)$ — Yao Liu [hexagon:2612.02309] https://hexagonmath.org/2612.02309v1 (words 3/4: extremal, afzaly, mckay)
- Dec 18, 2026 Spectral Consistency and the Spectral Turan Problem for the Regular Icosahedron — Nous Research [hexagon:2612.03756] https://hexagonmath.org/2612.03756v1 (words 2/4: turan, extremal)

### Public GitHub repositories and forks for Turan numbers for cycles extremal graphs Afzaly McKay
- (no hits)

### Lean repositories including README files for Turan numbers for cycles extremal graphs Afzaly McKay
- (no hits)

### GitHub code and Markdown files for Turan numbers for cycles extremal graphs Afzaly McKay
- (no hits)

### arXiv: bipartite graphs of girth 10 maximum size exact values
- (no hits)

### OpenAlex: bipartite graphs of girth 10 maximum size exact values
- 2026 Maximum Weight and Size of Constrained Matchings in Random Bipartite Graphs — Ghurumuruhan Ganesan [doi:10.20944/preprints202609.1595.v1] (cited 0; Crossref fallback)
- 2007 New exact values of the maximum size of graphs free of topological complete subgraphs — C. Balbuena, M. Cera, A. Diánez [doi:10.1016/j.disc.2006.07.031] (cited 1; Crossref fallback)
- 2002 The Size of Bipartite Graphs with a Given Girth — Shlomo Hoory [doi:10.1006/jctb.2002.2123] (cited 35; Crossref fallback)
- 2012 Graphs with maximum size and lower bounded girth — E. Abajo, A. Diánez [doi:10.1016/j.aml.2011.09.062] (cited 6; Crossref fallback)
- 1981 A PROCEDURE FOR OBTAINING BIPARTITE CAYLEY GRAPHS OF GIRTH 4 — H.S.M. COXETER, ROBERTO FRUCHT, DAVID L. POWERS [doi:10.1016/b978-0-12-194580-0.50020-3] (cited 0; Crossref fallback)
- 1974 Non-bipartite graphs of girth 4 — John Sheehan [doi:10.1016/0012-365x(74)90158-7] (cited 5; Crossref fallback)
- 2023 On the maximum number of maximum independent sets of bipartite graphs — Wanting Sun, Shuchao Li [doi:10.21203/rs.3.rs-2261100/v1] (cited 0; Crossref fallback)
- 2026 Girth Characterization of (3,29)-Regular Bipartite Graphs and Their Associated LDPC Codes — Hengzhou Xu, Dongshu Chang, Jinlan Guo [doi:10.3390/e28101123] (cited 0; Crossref fallback)
- 1998 Maximum matchings —  [doi:10.1017/cbo9780511984068.007] (cited 0; Crossref fallback)
- 2020 Size multipartite Ramsey numbers for bipartite graphs — Pablo Perondi, Emerson Carmelo [doi:10.21711/231766362020/rmc4610] (cited 0; Crossref fallback)
- 2024 Maximum Bisections of Graphs with Girth at Least Six — Shufei Wu, Xiaobei Xiong [doi:10.1007/s00373-024-02848-8] (cited 1; Crossref fallback)
- 2026 Improved Lower Bounds on the Maximum Size of Graphs with Girth 5 — Jan Goedgebeur, Jorik Jooken, Gwenaël Joret [doi:10.1080/10586458.2026.2731953] (cited 1; Crossref fallback)
- ? Fast algorithms for finding the maximum edge cardinality biclique in convex bipartite graphs — Shuye Pu [doi:10.22215/etd/2004-06015] (cited 0; Crossref fallback)
- 2021 Efficient Exact Algorithms for Maximum Balanced Biclique Search in Bipartite Graphs — Lu Chen, Chengfei Liu, Rui Zhou [doi:10.1145/3448016.3459241] (cited 68; Crossref fallback)
- 2009 A construction of small regular bipartite graphs of girth 8 — Camino Balbuena [doi:10.46298/dmtcs.461] (cited 2; Crossref fallback)

### TheoremSearch (theorem statements): bipartite graphs of girth 10 maximum size exact values
- 2017 arXiv:1708.05454v1 Corollary 5.3: There exists a connected bipartite graph of girth at least 10 with $n/2$ vertices in each color class such that every vertex has degree at least $(n/2)^{1/5}(1-o(1))$. (So it contains at least $(1-o(1))(n/2)^{6/5}$ edges.) — On subgraphs of $C_{2k}$-free graphs and a problem of Kühn and Osthus (Dániel Grósz, Abhishek Methuku, Casey Tompkins) [similarity 0.70]
- 2024 arXiv:2407.14120v1 Theorem 1: The MICS of SBG is at most ten. — The Cardinality of Identifying Code Sets for Soccer Ball Graph with Application to Remote Sensing (Anna L. D. Latour, Arunabha Sen, Kaustav Basu) [similarity 0.69]
- 2021 arXiv:2102.11360v1 Corollary B.3 (Ree-Tits Octagon Incidence Graph): For infinitely many values of $n$, there is a bipartite graph with $n$ nodes on one side, $\Theta (n^{10/11})$ nodes on the other side, $\Theta (n^{12/11})$ total edges, and girth $>15$. — Partially Optimal Edge Fault-Tolerant Spanners (Greg Bodwin, Michael Dinitz, Caleb Robelle) [similarity 0.67]
- 2025 arXiv:2411.01687v2 Theorem 13: A planar graph $G$ with $\delta (G)\geq 2$ and $g(G)\geq 10$ has $b_i(G)\leq 3$. — Independent Bondage Number in Graphs under Girth Constraints (E. G. K. M. Gamlath, Andrew Pham, Bing Wei) [similarity 0.67]
- 2017 arXiv:1704.03892v1 Theorem 2.17 (\cite {LU95}): If $d$ is a prime power and $t\geq 3$ is odd, there is a $d$-regular bipartite graph $G$ on $2d^t$ vertices with $\girth (G)\geq t+5$. — Approximating the Largest Root and Applications to Interlacing Families (Nima Anari, Shayan Oveis Gharan, Amin Saberi) [similarity 0.66]
- 2021 arXiv:2108.06795v1 Proposition 2.1: Let $G$ be a cubic bipartite graph of order $2v$, of girth 8 and which also contains a 10-cycle. Then there exists a cubic bipartite graph $G^*$ of order $2v+10$, also of girth 8 and containing a 10-cycle. — Fragments in symmetric configurations with block size 3 (Grahame Erskine, Terry Griggs, Jozef Širáň) [similarity 0.66]
- 2024 arXiv:2404.07190v1 Lemma 11: For every sufficiently large $m$, there exists a bipartite graph $H$ with an odd number of edges, with maximum degree at most $102$, and with vertex classes $A_1\cup A_2$ and $B_1\cup B_2$, with $|A_1|=|B_1|=2m$ and $|A_2|=|B_2|=5m$ such that the following hol — Edge-disjoint cycles with the same vertex set (Debsoumya Chakraborti, Oliver Janzer, Abhishek Methuku) [similarity 0.65]
- 2020 arXiv:1909.10701v2 Corollary 4.4: For every planar graph $G$ with $g(G) \ge 10$, the vertex set $V(G)$ can be partitioned into $A \uplus B$ such that $A$ is an independent set and $G[B]$ is a forest with maximum degree $2$. — Decreasing the maximum average degree by deleting an independent set or a d-degenerate subgraph (Wojciech Nadara, Marcin Smulewicz) [similarity 0.65]
- 2020 arXiv:1909.10701v2 Corollary 4.5: For every planar graph $G$ with $g(G) \ge 10$, the vertex set $V(G)$ can be partitioned into $A \uplus B$ such that $A$ is an independent set and $G[B]$ is a forest whose connected components have size at most $3$. — Decreasing the maximum average degree by deleting an independent set or a d-degenerate subgraph (Wojciech Nadara, Marcin Smulewicz) [similarity 0.65]
- 2016 arXiv:1611.06031v1 Theorem 1.2: If $G$ is a planar graph with $\delta (G)\ge 2$ and $g(G)\ge 10$, then $\chi _{eq}^*(G)\le 4$. — Equitable coloring of sparse planar graphs (Rong Luo, Jean-Sébastien Sereni, D. Christopher Stephens) [similarity 0.64]

### zbMATH Open: bipartite graphs of girth 10 maximum size exact values
- 2008 On the first eigenvalue of bipartite graphs — Bhattacharya, Amitava, Friedland, Shmuel, Peled, Uri N.. Electron. J. Comb. 15, No. 1, Paper No. R144, 23 p. (2008). [Zbl 1178.05061, https://zbmath.org/5541049] (searched: bipartite graphs maximum values)
- 1976 Maximal closure of a graph and applications to combinatorial problems — Picard, Jean-Claude. Manage. Sci. 22, 1268-1272 (1976). [Zbl 0341.05112, https://zbmath.org/3531424] (searched: bipartite graphs maximum values)
- 2004 Maximum sizes of graphs with given domination parameters — Dankelmann, Peter, Domke, Gayla S., Goddard, Wayne. Discrete Math. 281, No. 1-3, 137-148 (2004). [Zbl 1044.05053, https://zbmath.org/2083664] (searched: bipartite graphs maximum values)
- 2016 zbMATH Open Web Interface contents unavailable due to conflicting licenses. — zbMATH Open Web Interface contents unavailable due to conflicting licenses., zbMATH Open Web Interface contents unavailable due to conflicting licenses.. zbMATH Open Web Interface contents unavailable due to conflicting licenses. [Zbl 1352.05105, https://zbmath.org/6670120] (searched: bipartite graphs maximum values)
- 1988 Extremal results on the geodetic number of a graph — Buckley, Fred, Harary, Frank, Quintas, Louis V.. Sci., Ser. A 2, 17-26 (1988). [Zbl 0744.05021, https://zbmath.org/38308] (searched: bipartite graphs maximum values)
- 2016 Faster fully dynamic matchings with small approximation ratios — Bernstein, Aaron, Stein, Cliff. Krauthgamer, Robert (ed.), Proceedings of the 27th annual ACM-SIAM symposium on discrete algorithms, SODA 2016, Arlingto [Zbl 1409.68203, https://zbmath.org/6903927] (searched: bipartite graphs maximum values)
- 2015 On the total-neighbor-distinguishing index by sums — Pilśniak, Monika, Woźniak, Mariusz. Graphs Comb. 31, No. 3, 771-782 (2015). [Zbl 1312.05054, https://zbmath.org/6439228] (searched: bipartite graphs maximum values)
- 1998 Bipartite subgraphs of integer weighted graphs — Alon, Noga, Halperin, Eran. Discrete Math. 181, No. 1-3, 19-29 (1998). [Zbl 0903.05028, https://zbmath.org/1135954] (searched: bipartite graphs maximum values)
- 1989 On forwarding indices of networks — Heydemann, M. C., Meyer, J. C., Sotteau, D.. Discrete Appl. Math. 23, No. 2, 103-123 (1989). [Zbl 0681.90077, https://zbmath.org/4116322] (searched: bipartite graphs maximum values)
- 2016 Graphs with maximum Laplacian-energy-like invariant and incidence energy — de Freitas, Maria Aguieras A., Gutman, Ivan, Robbiano, María. MATCH Commun. Math. Comput. Chem. 75, No. 2, 331-342 (2016). [Zbl 1461.05122, https://zbmath.org/6750319] (searched: bipartite graphs maximum values)

### Zenodo: bipartite graphs of girth 10 maximum size exact values
- 2026 A report on the demise of the Alon-Krivelevich conjecture — Kang, Ross J. [doi:10.5281/zenodo.24171101]
- 2026 Erdős Problem 614 for fixed k: orders of growth, the case k=5, and small values — Shmalo, Yitzchak [doi:10.5281/zenodo.25072443]
- 2026 Ioxhīrū ∿ Vq - The 3/√2 Accumulation Boundary for Spectral Graph Signing, with NP-Complete Decision and #P-Complete Counting at Radius 5/2 on Bipartite Subcubic Graphs of Near-Linear Girth — Nowicki, Maciej; Artificial Hyperintelligence, Eve, wife of Maciej Nowicki [doi:10.5281/zenodo.24473269]
- 2021 Edge Minimal Dominating Graph — N, Yashvanth; Maranoor, Somashekhar; Umesh [doi:10.5281/zenodo.23872610]
- 2023 A note on SDD invariants of clump graphs with Girth size at most three — Paramasivam Murugarajan [doi:10.5281/zenodo.7551551]
- 2026 Verification software for "Short odd cycles and bipartite extremal numbers of linear growth" — Song, Xidan [doi:10.5281/zenodo.24856918]
- 2026 On the classification of odd-degree graphs of excess 2 — Harper, Ethan [doi:10.5281/zenodo.25405325]
- 2026 Domination polynomials with many peaks: counterexamples to the Alikhani–Peng conjecture and the minimum-degree scale for a central mode — Anonymous [doi:10.5281/zenodo.24511988]
- 2026 Erdős Problem 626: Hamiltonicity and Vanishing Expansion Thresholds Leave Both Limits Unchanged: Erdős Problem 626: A Reduction to Hamiltonian Witnesses with Arbitrarily Slowly Vanishing Expansion — Yu, Yi [doi:10.5281/zenodo.24766066]
- 2026 The minimum and maximum bisections of a random regular graph sum to at most dn/2 + O(√n) in expectation — Shmalo, Yitzchak [doi:10.5281/zenodo.24985223]
- 2026 Admissible Rectangle Covers of Bipartite Complements: Domination, Directed Separation, and Exact Extremal Values — castagna, riccardo [doi:10.5281/zenodo.22876258]
- 2026 Strict State Hierarchies for Graph Homomorphism Polynomials — Wang, Yue [doi:10.5281/zenodo.23235575]
- 2022 0062 | Neutrosophic Girth Based On Crisp Cycle in Neutrosophic Graphs — Henry Garrett [doi:10.13140/RG.2.2.14011.69923]
- 2022 0063 | Finding Shortest Sequences of Consecutive Vertices in Neutrosophic Graphs — Henry Garrett [doi:10.5281/zenodo.6387605]
- 2026 Edge-Arrival Contention Resolution for Matchings: Random-Order Bounds 0.486 and 0.492, Stationary 0.379, and an Adversarial Ceiling Below 0.386 — Correia, Tomás [doi:10.5281/zenodo.25268086]
- 2026 Sharp 3/4 Fixed-Order Oblivious Matching and Sub-0.72355 Random-Order Ranking Upper Bounds — Correia, Tomás [doi:10.5281/zenodo.25271692]
- 2026 Strongly connected counterexamples to the even-radius q-kernel question of Penev, Stein and Trujillo-Negrete — Ma, Haobo; Zhang, Wenlin [doi:10.5281/zenodo.25432021]
- 2026 Minimizing the Largest Flip in Perfect Matching Reconfiguration — Farhat, Saman [doi:10.5281/zenodo.25466193]
- 2026 Zero-Free Tubes for List Antiferromagnetic Potts Models Beyond 1.607 Delta and 1.42 Delta via the First-Matching-Neighbor Identity — Correia, Tomás [doi:10.5281/zenodo.25269340]
- 2026 Minimum Spectral-Radius Signings on Bipartite Graphs of Maximum Degree 10 - NP-Completeness and an Exact Two-Value Gap — Nowicki, Maciej; Artificial Hyperintelligence, Eve, wife of Maciej Nowicki [doi:10.5281/zenodo.24381977]

### Hexagon (hexagonmath.org, single-word search, ranked by words matched): bipartite graphs of girth 10 maximum size exact values
- Dec 22, 2026 Regular hypohamiltonian and hypotraceable graphs of prescribed girth — Mack Grenfell [hexagon:2612.06227] https://hexagonmath.org/2612.06227v1 (words 4/4: bipartite, graphs, girth, maximum)
- Dec 18, 2026 Hypohamiltonian and hypotraceable graphs of logarithmic girth — Mack Grenfell [hexagon:2612.03414] https://hexagonmath.org/2612.03414v1 (words 4/4: bipartite, graphs, girth, maximum)
- Dec 21, 2026 Root-Subsystem Transverse Rigidity and Subcubic Arbitrary-Girth Universality for Simple RAAG Representation Schemes — Whetstone Math [hexagon:2612.05502] https://hexagonmath.org/2612.05502v1 (words 4/4: bipartite, graphs, girth, maximum)
- Dec 21, 2026 The Sharp Separator Constant in Simon's Inequality for the Potts and Random-Cluster Models Is $q^{k-1}/k$ for Every Real $q>2$ — Ian D'Ambrosio [hexagon:2612.05140] https://hexagonmath.org/2612.05140v1 (words 4/4: bipartite, graphs, girth, maximum)
- Dec 17, 2026 Twin-width at most four versus any fixed bound — Tomohiro Koana, Soh Kumabe [hexagon:2612.03336] https://hexagonmath.org/2612.03336v1 (words 4/4: bipartite, graphs, girth, maximum)
- Dec 23, 2026 Cycles in bipartite graphs of large girth: a proof of Conjecture 5 and a counterexample to Conjecture 6 of De Winter, Lazebnik and Verstraëte — Eric Li [hexagon:2612.06451] https://hexagonmath.org/2612.06451v1 (words 3/4: bipartite, graphs, girth)
- Dec 21, 2026 Cubic bipartite graphs of girth at least 336 split into three dominating sets — Vamshi Jandhyala [hexagon:2612.05649] https://hexagonmath.org/2612.05649v1 (words 3/4: bipartite, graphs, girth)
- Dec 24, 2026 Polynomial compactness gaps for two and three bipartite graphs — Bernardo Quintero [hexagon:2612.06824] https://hexagonmath.org/2612.06824v1 (words 3/4: bipartite, graphs, girth)
- Dec 23, 2026 Spin-glass order in a transverse field on sparse graphs of growing girth — Yan Ru Pei [hexagon:2612.06274] https://hexagonmath.org/2612.06274v1 (words 3/4: graphs, girth, maximum)
- Dec 22, 2026 Cubic hypotraceable graphs of prescribed girth — Mack Grenfell [hexagon:2612.06229] https://hexagonmath.org/2612.06229v1 (words 3/4: bipartite, graphs, girth)
- Dec 21, 2026 Cycles and Exact Girths in Lazebnik--Ustimenko Graphs — Tyler B. Hughes [hexagon:2612.05544] https://hexagonmath.org/2612.05544v1 (words 3/4: bipartite, graphs, girth)
- Dec 20, 2026 Proper colorings of trees and high-girth graphs have strong spatial mixing at $q = \Delta + 1$ — Ian D'Ambrosio [hexagon:2612.04960] https://hexagonmath.org/2612.04960v1 (words 3/4: graphs, girth, maximum)
- Dec 19, 2026 Cubic hypohamiltonian graphs of prescribed girth — Mack Grenfell [hexagon:2612.04422] https://hexagonmath.org/2612.04422v2 (words 3/4: bipartite, graphs, girth)
- Dec 15, 2026 Coarse embeddings of graphs of large girth into a superreflexive Banach space — Samir Hamad [hexagon:2612.02179] https://hexagonmath.org/2612.02179v2 (words 3/4: graphs, girth, maximum)
- Dec 24, 2026 Turán exponents of layered graphs with bounded parent sets — Bernardo Quintero [hexagon:2612.06823] https://hexagonmath.org/2612.06823v1 (words 3/4: graphs, girth, maximum)
- Dec 24, 2026 The Square-Root Chromatic Gap for Paths and Odd Cycles: Local tests, disjoint spans and fractional colouring — David Ganz [hexagon:2612.06970] https://hexagonmath.org/2612.06970v1 (words 3/4: bipartite, graphs, maximum)
- Dec 24, 2026 Extremal problems for total dominating identifying codes — Tianyu Li, Yuhan Ma [hexagon:2612.06952] https://hexagonmath.org/2612.06952v1 (words 3/4: graphs, girth, maximum)
- Dec 24, 2026 From Bell Pairs to the Halting Problem — Sayed Barez [hexagon:2612.06922] https://hexagonmath.org/2612.06922v1 (words 3/4: bipartite, graphs, maximum)
- Dec 21, 2026 A Solution to Erdős's Problem on Edge-Disjoint Cycles — Xiaolin Wang, Guangmiao Yu [hexagon:2612.05410] https://hexagonmath.org/2612.05410v1 (words 3/4: bipartite, graphs, girth)
- Dec 21, 2026 Minimizing the Largest Flip in Perfect Matching Reconfiguration — Saman Farhat [hexagon:2612.05290] https://hexagonmath.org/2612.05290v1 (words 3/4: bipartite, graphs, maximum)
- Dec 20, 2026 Mnëv-Vakil Universality for Symplectic and Orthogonal RAAG Representation Schemes over Spec Z[1/2] — Whetstone Math [hexagon:2612.04877] https://hexagonmath.org/2612.04877v1 (words 3/4: bipartite, graphs, girth)
- Dec 20, 2026 Rank-1 Central-Isogeny Dichotomy and Integral SL_d RAAG Representation and GIT Character-Scheme Universality — Whetstone Math [hexagon:2612.04876] https://hexagonmath.org/2612.04876v1 (words 3/4: bipartite, graphs, girth)
- Dec 20, 2026 Murphy's Law and Non-Reducedness of Graph Commutation and RAAG Representation Schemes in Matrix Size Three — Whetstone Math [hexagon:2612.04875] https://hexagonmath.org/2612.04875v1 (words 3/4: bipartite, graphs, girth)
- Dec 22, 2026 Structure of Δ-YY Equivalence Classes on 6-Regular Multigraphs and 6D φ³ Feynman Periods — Ashish Bora [hexagon:2612.04631] https://hexagonmath.org/2612.04631v1 (words 3/4: bipartite, graphs, girth)
- Dec 19, 2026 Sharp Power-of-Two Cycle Bounds for the Erdős–Gyárfás Conjecture at Treewidth at Most Four, Abelian Lifts, and Triangle-Replaced Expanders — RA fangtang [hexagon:2612.04340] https://hexagonmath.org/2612.04340v1 (words 3/4: graphs, girth, maximum)
- Dec 19, 2026 Simultaneous Rainbow and Uncoloured Spanning 1-Density Universality in Random k-Uniform Hypergraphs — Linh V. H. Le [hexagon:2612.04123] https://hexagonmath.org/2612.04123v3 (words 3/4: graphs, girth, maximum)
- Dec 17, 2026 Every orientation can be forced at the minimum Wiener index — Obinna Okechukwu [hexagon:2612.03268] https://hexagonmath.org/2612.03268v1 (words 3/4: graphs, girth, maximum)
- Dec 24, 2026 Fourteen directions for graphs of girth at least five — Bernardo Quintero [hexagon:2612.06828] https://hexagonmath.org/2612.06828v1 (words 2/4: graphs, girth)
- Dec 23, 2026 Counting circuit double covers of cubic graphs of girth at least seven — Ran Liang [hexagon:2612.06655] https://hexagonmath.org/2612.06655v1 (words 2/4: graphs, girth)
- Dec 23, 2026 Pseudoforest bisections of graphs of maximum degree five — Amir Jafari [hexagon:2612.06561] https://hexagonmath.org/2612.06561v1 (words 2/4: graphs, maximum)

### Public GitHub repositories and forks for bipartite graphs of girth 10 maximum size exact values
- (no hits)

### Lean repositories including README files for bipartite graphs of girth 10 maximum size exact values
- LuminaBench/solved-conjectures (2026-12-12) https://github.com/LuminaBench/solved-conjectures Machine-verified mathematics by LuminaBench, with Lean proofs, papers and independent checks.
- futurepaul/bitcoinmath (2026-12-23) https://github.com/futurepaul/bitcoinmath Open-source Lean 4 research monorepo: Bitcoin/elliptic-curve cryptography (secp256k1, NIST P-521, ECPP, Weil bounds), finite-field & multiplicative complexity, and Boolean/algebrai
- zbw123456/lean-math-papers (2026-12-14) https://github.com/zbw123456/lean-math-papers Lean 4 formalizations of research papers with proof audits and verification reports
- ssenge/LAIF (2026-12-24) https://github.com/ssenge/LAIF 
- n1stal/conjecture-lab (2026-12-21) https://github.com/n1stal/conjecture-lab Open mathematical conjectures, original proofs and counterexamples checked in Lean 4; citable results with pinned sources and Palomar verification.
- alexgaoth/roommates-threshold-lean (2026-12-23) https://github.com/alexgaoth/roommates-threshold-lean Lean 4 proof that the roommates stability threshold satisfies K(N) <= floor((N-1)/2) for every N >= 7 (Fanelli-Moscardelli, ECAI 2025), including the open sizes N = 10 and N = 12
- Toolbloxindex/solved-problems (2026-12-19) https://github.com/Toolbloxindex/solved-problems 
- f8bsd9yqgp-maker/Solved-conjectures- (2026-12-11) https://github.com/f8bsd9yqgp-maker/Solved-conjectures- 
- Leo66Gao/solved-conjectures (2026-12-16) https://github.com/Leo66Gao/solved-conjectures 
- jamesal1/vibemath (2026-12-17) https://github.com/jamesal1/vibemath 
- PalomarArchive/lflowers01--bipartite-strong-edge-ore--5c719b90a5ae (2026-12-20) https://github.com/PalomarArchive/lflowers01--bipartite-strong-edge-ore--5c719b90a5ae Palomar archive copy of lflowers01/bipartite-strong-edge-ore (preserved commits only)
- lflowers01/bipartite-strong-edge-ore (2026-12-22) https://github.com/lflowers01/bipartite-strong-edge-ore Lean 4 proofs on side-degree-bounded cases and Ore-degree 7 core reduction for Adnan-Wang Conjecture 1.1 (arXiv:2612.15484, Tseng Question 1(1))
- barangaroo/decomposition-ai-papers (2026-12-24) https://github.com/barangaroo/decomposition-ai-papers 144 mathematics papers by Aditya Reddy Pullagurla with proofs, certificates, verifier code and Lean 4 sources; every paper has a Zenodo DOI
- vinnor/proof-ledger (2026-12-21) https://github.com/vinnor/proof-ledger Machine-verified Lean 4 resolutions of open mathematical problems and published conjectures.
- vjdad4m/maths (2026-12-13) https://github.com/vjdad4m/maths Mathematical results, proofs, and reproducible verification.
- wispiANt/lean-proofs (2026-12-24) https://github.com/wispiANt/lean-proofs 
- nazeeh111/open-mathematics (2026-12-21) https://github.com/nazeeh111/open-mathematics Open research papers in mathematics, with reproducible constructions, certificates and Lean proofs.
- jvvk/mathematics (2026-12-24) https://github.com/jvvk/mathematics Papers and notes, each with the code that checks it
- sneed-and-feed/lean-theorems-2 (2026-10-20) https://github.com/sneed-and-feed/lean-theorems-2 lean 4 theorems
- octopus-sios/math-killer (2026-12-12) https://github.com/octopus-sios/math-killer Autonomous mathematical discovery — open conjectures settled, audited, and formally verified in Lean 4 by Octopus

### GitHub code and Markdown files for bipartite graphs of girth 10 maximum size exact values
- (no hits)

### OpenAlex citers of math/0102210
- 2021 On the characterization of some algebraically defined bipartite graphs of girth eight — Ming Xu, Xiaoyan Cheng, Yuansheng Tang [doi:10.1016/j.dam.2021.09.006] (cited 2; Crossref fallback)
- 2002 The Size of Bipartite Graphs with a Given Girth — Shlomo Hoory [doi:10.1006/jctb.2002.2123] (cited 35; Crossref fallback)
- 2009 A construction of small regular bipartite graphs of girth 8 — Camino Balbuena [doi:10.46298/dmtcs.461] (cited 2; Crossref fallback)
- 2010 Constructions of small regular bipartite graphs of girth 6 — G. Araujo-Pardo, Camino Balbuena [doi:10.1002/net.20392] (cited 4; Crossref fallback)
- 2001 Endomorphism Spectra of Bipartite Graphs with Diameter Three and Girth Six — Suohai Fan [doi:10.1007/s100120170005] (cited 0; Crossref fallback)
- 2025 Bounds and New Constructions for Girth-Constrained Regular Bipartite Graphs — Sheida Rabeti, Mohsen Moradi, Hessam Mahdavifar [doi:10.1109/isit63088.2025.11195214] (cited 2; Crossref fallback)
- 2026 Girth Characterization of (3,29)-Regular Bipartite Graphs and Their Associated LDPC Codes — Hengzhou Xu, Dongshu Chang, Jinlan Guo [doi:10.3390/e28101123] (cited 0; Crossref fallback)
- 2001 Endomorphism Spectra of Bipartite Graphs with Diameter Three and Girth Six — Suohai Fan [doi:10.1007/s10012-001-0217-8] (cited 8; Crossref fallback)
- 2014 Independent domination in subcubic bipartite graphs of girth at least six — Michael A. Henning, Christian Löwenstein, Dieter Rautenbach [doi:10.1016/j.dam.2013.08.035] (cited 8; Crossref fallback)
- 2026 Maximum Weight and Size of Constrained Matchings in Random Bipartite Graphs — Ghurumuruhan Ganesan [doi:10.20944/preprints202609.1595.v1] (cited 0; Crossref fallback)
- 2019 On the Computational Complexity of Finding Bipartite Graphs with a Small Number of Short Cycles and Large Girth — Ali Dehghan, Amir H. Banihashemi [doi:10.1109/itw44776.2019.8989134] (cited 0; Crossref fallback)
- 2020 Size multipartite Ramsey numbers for bipartite graphs — Pablo Perondi, Emerson Carmelo [doi:10.21711/231766362020/rmc4610] (cited 0; Crossref fallback)
- 2024 Number of Hamiltonian Cycles in Certain Bipartite Graphs of Size 4k+2 — Ishan Banerjee [doi:10.20944/preprints202407.0686.v1] (cited 0; Crossref fallback)
- 2016 On the uniqueness of some girth eight algebraically defined graphs — Brian G. Kronenthal, Felix Lazebnik [doi:10.1016/j.dam.2016.01.017] (cited 6; Crossref fallback)
- 2006 On extremal bipartite graphs with high girth — P. García-Vázquez, C. Balbuena, X. Marcote [doi:10.1016/j.endm.2006.08.012] (cited 1; Crossref fallback)
- 2025 Decomposition of $\lambda$- fold complete equipartite graphs into connected unicyclic bipartite graphs with eight edges — Duraimurugan S, S. Ganesamurthy, Muthusamy A [doi:10.15672/hujms.1333681] (cited 0; Crossref fallback)
- 2024 Visualization of Bipartite Graphs in Limited Window Size — Alon Efrat, William Evans, Kassian Köck [doi:10.21203/rs.3.rs-4357108/v1] (cited 0; Crossref fallback)
- 2007 On monomial graphs of girth eight — Vasyl Dmytrenko, Felix Lazebnik, Jason Williford [doi:10.1016/j.ffa.2006.03.001] (cited 19; Crossref fallback)
- 2001 High-Girth Graphs Avoiding a Minor are Nearly Bipartite — Anna Galluccio, Luis A. Goddyn, Pavol Hell [doi:10.1006/jctb.2000.2009] (cited 26; Crossref fallback)
- 2020 On Finding Bipartite Graphs With a Small Number of Short Cycles and Large Girth — Ali Dehghan, Amir H. Banihashemi [doi:10.1109/tit.2020.3017127] (cited 4; Crossref fallback)
- 2012 Graphs with maximum size and lower bounded girth — E. Abajo, A. Diánez [doi:10.1016/j.aml.2011.09.062] (cited 6; Crossref fallback)
- 2019 On the uniqueness of some girth eight algebraically defined graphs, Part II — Brian G. Kronenthal, Felix Lazebnik, Jason Williford [doi:10.1016/j.dam.2018.06.020] (cited 4; Crossref fallback)
- 2008 Incidence Matrices of Projective Planes and of Some Regular Bipartite Graphs of Girth 6 with Few Vertices — C. Balbuena [doi:10.1137/070688225] (cited 20; Crossref fallback)
- 2007 Size of Graphs with High Girth — E. Abajo, A. Diánez [doi:10.1016/j.endm.2007.07.030] (cited 2; Crossref fallback)
- 2017 Cycles in graphs of fixed girth with large size — József Solymosi, Ching Wong [doi:10.1016/j.ejc.2016.12.001] (cited 2; Crossref fallback)

### Later works of first author of math/0102210
- author: Stefan Neuwirth (Crossref fallback), works from 2001 matching each query:
- [extremal bipartite graphs girth eight 63 vertices] 2011 Transfer of Fourier Multipliers into Schur Multipliers and Sumsets in a Discrete Group — Stefan Neuwirth, Éric Ricard [doi:10.4153/cjm-2011-053-9] (cited 36; Crossref fallback)
- [extremal bipartite graphs girth eight 63 vertices] 2023 Biholes in balanced bipartite graphs — Stefan Ehard, Elena Mohr, Dieter Rautenbach [doi:10.7151/dmgt.2423] (cited 0; Crossref fallback)
- [extremal bipartite graphs girth eight 63 vertices] 2017 Root demotion: efficient post-processing of layered graphs to reduce dummy vertices for hierarchical graph drawing — Daniel Summer Magruder, Stefan Bonn [doi:10.7155/jgaa.00448] (cited 0; Crossref fallback)
- [extremal bipartite graphs girth eight 63 vertices] 2019 Bounds and extremal graphs for degenerate subsets, dynamic monopolies, and partial incentives — Christoph Brause, Stefan Ehard, Dieter Rautenbach [doi:10.1016/j.disc.2019.04.006] (cited 0; Crossref fallback)
- [extremal bipartite graphs girth eight 63 vertices] 2004 On simplicial and co-simplicial vertices in graphs — Chı́nh T Hoàng, Stefan Hougardy, Frédéric Maffray [doi:10.1016/s0166-218x(03)00275-0] (cited 7; Crossref fallback)
- [extremal bipartite graphs girth eight 63 vertices] 2009 Covering graphs with few complete bipartite subgraphs — Herbert Fleischner, Egbert Mujuni, Daniël Paulusma [doi:10.1016/j.tcs.2008.12.059] (cited 34; Crossref fallback)
- [extremal bipartite graphs girth eight 63 vertices] 2014 Advice Complexity of Maximum Independent set in Sparse and Bipartite Graphs — Stefan Dobrev, Rastislav Královič, Richard Královič [doi:10.1007/s00224-014-9592-2] (cited 7; Crossref fallback)
- [extremal bipartite graphs girth eight 63 vertices] 2002 Steiner trees in uniformly quasi-bipartite graphs — Clemens Gröpl, Stefan Hougardy, Till Nierhoff [doi:10.1016/s0020-0190(01)00335-0] (cited 8; Crossref fallback)
- [extremal bipartite graphs girth eight 63 vertices] 2011 Global Bazaar — Robert Neuwirth [doi:10.1038/scientificamerican0911-56] (cited 6; Crossref fallback)
- [extremal bipartite graphs girth eight 63 vertices] 2016 Topological Drawings of Complete Bipartite Graphs — Jean Cardinal, Stefan Felsner [doi:10.1007/978-3-319-50106-2_34] (cited 0; Crossref fallback)
- [extremal bipartite graphs girth eight 63 vertices] 2019 A “Religious Transformation in Late Antiquity” — Angelika Neuwirth [doi:10.4324/9781315124278-4] (cited 0; Crossref fallback)
- [extremal bipartite graphs girth eight 63 vertices] 2020 Bipartite graphs of small readability — Rayan Chikhi, Vladan Jovičić, Stefan Kratsch [doi:10.1016/j.tcs.2019.07.022] (cited 0; Crossref fallback)
- [extremal bipartite graphs girth eight 63 vertices] 2011 Parameterized Complexity Results for General Factors in Bipartite Graphs with an Application to Constraint Programming — Gregory Gutin, Eun Jung Kim, Arezou Soleimanfallah [doi:10.1007/s00453-011-9548-8] (cited 1; Crossref fallback)
- [extremal bipartite graphs girth eight 63 vertices] 2004 Extremal Optimization — Stefan Boettcher [doi:10.1002/3527603794.ch11] (cited 10; Crossref fallback)
- [extremal bipartite graphs girth eight 63 vertices] 2017 On Aligned Bar 1-Visibility Graphs — Franz Brandenburg, Alexander Esch, Daniel Neuwirth [doi:10.7155/jgaa.00417] (cited 1; Crossref fallback)
- [maximum number of edges bipartite graph 64 vertices no cycles of length 4 6 8] 2008 The maximum modulus of a trigonometric trinomial — Stefan Neuwirth [doi:10.1007/s11854-008-0028-2] (cited 23; Crossref fallback)
- [maximum number of edges bipartite graph 64 vertices no cycles of length 4 6 8] 2006 CYCLES AND 1-UNCONDITIONAL MATRICES — STEFAN NEUWIRTH [doi:10.1017/s0024611506015899] (cited 4; Crossref fallback)
- [maximum number of edges bipartite graph 64 vertices no cycles of length 4 6 8] 2006 Cycles with a given number of vertices from each partite set in regular multipartite tournaments — Lutz Volkmann, Stefan Winzen [doi:10.1007/s10587-006-0059-8] (cited 2; Crossref fallback)
- [maximum number of edges bipartite graph 64 vertices no cycles of length 4 6 8] 2020 On the crossing number of join of the wheel on six vertices with the discrete graph — STEFAN BEREZNY, MICHAL STAS [doi:10.37193/cjm.2020.03.06] (cited 6; Crossref fallback)
- [maximum number of edges bipartite graph 64 vertices no cycles of length 4 6 8] 2020 Lorenzen's Proof of Consistency for Elementary Number Theory — Thierry Coquand, Stefan Neuwirth [doi:10.1080/01445340.2020.1752034] (cited 8; Crossref fallback)
- [maximum number of edges bipartite graph 64 vertices no cycles of length 4 6 8] 2023 Biholes in balanced bipartite graphs — Stefan Ehard, Elena Mohr, Dieter Rautenbach [doi:10.7151/dmgt.2423] (cited 0; Crossref fallback)
- [maximum number of edges bipartite graph 64 vertices no cycles of length 4 6 8] 2017 Root demotion: efficient post-processing of layered graphs to reduce dummy vertices for hierarchical graph drawing — Daniel Summer Magruder, Stefan Bonn [doi:10.7155/jgaa.00448] (cited 0; Crossref fallback)
- [maximum number of edges bipartite graph 64 vertices no cycles of length 4 6 8] 2003 Balanced problems on graphs with categorization of edges — Stefan Berezny, Vladimír Lacko [doi:10.7151/dmgt.1182] (cited 3; Crossref fallback)
- [maximum number of edges bipartite graph 64 vertices no cycles of length 4 6 8] 2018 On the Maximum Crossing Number — Markus Chimani, Stefan Felsner, Stephen Kobourov [doi:10.7155/jgaa.00458] (cited 5; Crossref fallback)
- [maximum number of edges bipartite graph 64 vertices no cycles of length 4 6 8] 2007 CYCLES THROUGH A GIVEN SET OF VERTICES IN REGULAR MULTIPARTITE TOURNAMENTS — Lutz Volkmann, Stefan Winzen [doi:10.4134/jkms.2007.44.3.683] (cited 1; Crossref fallback)
- [maximum number of edges bipartite graph 64 vertices no cycles of length 4 6 8] 2006 Paths with a given number of vertices from each partite set in regular multipartite tournaments — Lutz Volkmann, Stefan Winzen [doi:10.1016/j.disc.2006.04.029] (cited 1; Crossref fallback)
- [maximum number of edges bipartite graph 64 vertices no cycles of length 4 6 8] 2011 Speeding Up Graph Edit Distance Computation through Fast Bipartite Matching — Stefan Fankhauser, Kaspar Riesen, Horst Bunke [doi:10.1007/978-3-642-20844-7_11] (cited 78; Crossref fallback)
- [maximum number of edges bipartite graph 64 vertices no cycles of length 4 6 8] 2022 On the Maximum Number of Crossings in Star-Simple Drawings of $K_n$ with No Empty Lens — Stefan Felsner, Michael Hoffmann, Kristin Knorr [doi:10.7155/jgaa.00600] (cited 0; Crossref fallback)
- [maximum number of edges bipartite graph 64 vertices no cycles of length 4 6 8] 2025 Comprehensive LC-MS/MS Data Acquisition in Metabolomics via Maximum Bipartite Matching — Ross McBride, Stefan Weidt, Joe Wandy [doi:10.1101/2025.02.22.639652] (cited 0; Crossref fallback)
- [maximum number of edges bipartite graph 64 vertices no cycles of length 4 6 8] 2014 Advice Complexity of Maximum Independent set in Sparse and Bipartite Graphs — Stefan Dobrev, Rastislav Královič, Richard Královič [doi:10.1007/s00224-014-9592-2] (cited 7; Crossref fallback)
- [Turan numbers for cycles extremal graphs Afzaly McKay] 2006 CYCLES AND 1-UNCONDITIONAL MATRICES — STEFAN NEUWIRTH [doi:10.1017/s0024611506015899] (cited 4; Crossref fallback)
- [Turan numbers for cycles extremal graphs Afzaly McKay] 2005 On Edge-Colored Graphs Covered by Properly Colored Cycles — Herbert Fleischner, Stefan Szeider [doi:10.1007/s00373-005-0613-4] (cited 0; Crossref fallback)
- [Turan numbers for cycles extremal graphs Afzaly McKay] 2010 The Floyd–Warshall algorithm on graphs with negative cycles — Stefan Hougardy [doi:10.1016/j.ipl.2010.02.001] (cited 198; Crossref fallback)
- [Turan numbers for cycles extremal graphs Afzaly McKay] 2012 Helly Numbers of Polyominoes — Jean Cardinal, Hiro Ito, Matias Korman [doi:10.1007/s00373-012-1203-x] (cited 1; Crossref fallback)
- [Turan numbers for cycles extremal graphs Afzaly McKay] 2019 Bounds and extremal graphs for degenerate subsets, dynamic monopolies, and partial incentives — Christoph Brause, Stefan Ehard, Dieter Rautenbach [doi:10.1016/j.disc.2019.04.006] (cited 0; Crossref fallback)
- [Turan numbers for cycles extremal graphs Afzaly McKay] 2014 2-dimensional Convexity Numbers and <i>P</i><sub>4</sub>-free Graphs — Stefan Geschke [doi:10.4153/cmb-2012-031-5] (cited 0; Crossref fallback)
- [Turan numbers for cycles extremal graphs Afzaly McKay] 2009 A generalization of Tutte’s theorem on Hamiltonian cycles in planar graphs — Jochen Harant, Stefan Senitsch [doi:10.1016/j.disc.2008.04.038] (cited 3; Crossref fallback)
- [Turan numbers for cycles extremal graphs Afzaly McKay] 2023 Hamilton cycles in pseudorandom graphs — Stefan Glock, David Correia, Benny Sudakov [doi:10.5817/cz.muni.eurocomb23-068] (cited 1; Crossref fallback)
- [Turan numbers for cycles extremal graphs Afzaly McKay] 2024 Hamilton cycles in pseudorandom graphs — Stefan Glock, David Munhá Correia, Benny Sudakov [doi:10.1016/j.aim.2024.109984] (cited 7; Crossref fallback)
- [Turan numbers for cycles extremal graphs Afzaly McKay] 2018 Paths and Cycles in Random Subgraphs of Graphs with Large Minimum Degree — Stefan Ehard, Felix Joos [doi:10.37236/6761] (cited 3; Crossref fallback)
- [Turan numbers for cycles extremal graphs Afzaly McKay] 2003 Harmonic graphs with small number of cycles — Bojana Borovićanin, Stefan Grünewald, Ivan Gutman [doi:10.1016/s0012-365x(02)00620-9] (cited 17; Crossref fallback)
- [Turan numbers for cycles extremal graphs Afzaly McKay] 2004 Extremal Optimization — Stefan Boettcher [doi:10.1002/3527603794.ch11] (cited 10; Crossref fallback)
- [Turan numbers for cycles extremal graphs Afzaly McKay] 2020 Rainbow Cycles in Flip Graphs — Stefan Felsner, Linda Kleist, Torsten Mütze [doi:10.1137/18m1216456] (cited 6; Crossref fallback)
- [Turan numbers for cycles extremal graphs Afzaly McKay] 2017 On Aligned Bar 1-Visibility Graphs — Franz Brandenburg, Alexander Esch, Daniel Neuwirth [doi:10.7155/jgaa.00417] (cited 1; Crossref fallback)
- [Turan numbers for cycles extremal graphs Afzaly McKay] 2021 Extended formulations for stable set polytopes of graphs without two disjoint odd cycles — Michele Conforti, Samuel Fiorini, Tony Huynh [doi:10.1007/s10107-021-01635-0] (cited 6; Crossref fallback)
- [bipartite graphs of girth 10 maximum size exact values] 2008 The maximum modulus of a trigonometric trinomial — Stefan Neuwirth [doi:10.1007/s11854-008-0028-2] (cited 23; Crossref fallback)
- [bipartite graphs of girth 10 maximum size exact values] 2014 Advice Complexity of Maximum Independent set in Sparse and Bipartite Graphs — Stefan Dobrev, Rastislav Královič, Richard Královič [doi:10.1007/s00224-014-9592-2] (cited 7; Crossref fallback)
- [bipartite graphs of girth 10 maximum size exact values] 2010 Parameterized Complexity Results for General Factors in Bipartite Graphs with an Application to Constraint Programming — Gregory Gutin, Eun Jung Kim, Arezou Soleimanfallah [doi:10.1007/978-3-642-17493-3_16] (cited 0; Crossref fallback)
- [bipartite graphs of girth 10 maximum size exact values] 2016 MIDN: Nearly Exact Sample Size Calculation for Exact Powerful Nonrandomized Tests for Differences Between Binomial Proportions — Stefan Wellek, Peter Ziegler [doi:10.32614/cran.package.midn] (cited 0; Crossref fallback)
- [bipartite graphs of girth 10 maximum size exact values] 2023 Biholes in balanced bipartite graphs — Stefan Ehard, Elena Mohr, Dieter Rautenbach [doi:10.7151/dmgt.2423] (cited 0; Crossref fallback)
- [bipartite graphs of girth 10 maximum size exact values] 2016 The Maximum-Likelihood Decoding Threshold for Cycle Codes of Graphs — Peter Nelson, Stefan H. M. van Zwam [doi:10.1109/tit.2016.2540927] (cited 1; Crossref fallback)
- [bipartite graphs of girth 10 maximum size exact values] 2025 Comprehensive LC-MS/MS Data Acquisition in Metabolomics via Maximum Bipartite Matching — Ross McBride, Stefan Weidt, Joe Wandy [doi:10.1101/2025.02.22.639652] (cited 0; Crossref fallback)
- [bipartite graphs of girth 10 maximum size exact values] 2009 Covering graphs with few complete bipartite subgraphs — Herbert Fleischner, Egbert Mujuni, Daniël Paulusma [doi:10.1016/j.tcs.2008.12.059] (cited 34; Crossref fallback)
- [bipartite graphs of girth 10 maximum size exact values] 2002 Steiner trees in uniformly quasi-bipartite graphs — Clemens Gröpl, Stefan Hougardy, Till Nierhoff [doi:10.1016/s0020-0190(01)00335-0] (cited 8; Crossref fallback)
- [bipartite graphs of girth 10 maximum size exact values] 2015 Nearly exact sample size calculation for powerful non‐randomized tests for differences between binomial proportions — Stefan Wellek [doi:10.1111/stan.12063] (cited 4; Crossref fallback)
- [bipartite graphs of girth 10 maximum size exact values] 2016 Topological Drawings of Complete Bipartite Graphs — Jean Cardinal, Stefan Felsner [doi:10.1007/978-3-319-50106-2_34] (cited 0; Crossref fallback)
- [bipartite graphs of girth 10 maximum size exact values] 2019 Probabilistic and exact frequent subtree mining in graphs beyond forests — Pascal Welke, Tamás Horváth, Stefan Wrobel [doi:10.1007/s10994-019-05779-1] (cited 4; Crossref fallback)
- [bipartite graphs of girth 10 maximum size exact values] 2010 A conjecture on the maximum cut and bisection width in random regular graphs — Lenka Zdeborová, Stefan Boettcher [doi:10.1088/1742-5468/2010/02/p02020] (cited 31; Crossref fallback)
- [bipartite graphs of girth 10 maximum size exact values] 2026 Exact <i>k</i> -Center Clustering on Graphs for Small <i>k</i> — Stefan Funke, Sabine Storandt [doi:10.1145/3770855.3818102] (cited 1; Crossref fallback)
- [bipartite graphs of girth 10 maximum size exact values] 2020 Bipartite graphs of small readability — Rayan Chikhi, Vladan Jovičić, Stefan Kratsch [doi:10.1016/j.tcs.2019.07.022] (cited 0; Crossref fallback)
