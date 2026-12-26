# Search for earlier work, version 2: New bounds and exact values

Date: 24 December 2026. Automated search of arXiv, OpenAlex, TheoremSearch, zbMATH Open, Zenodo and public GitHub
repositories, pull requests and issues, for the queries
'R(C4,K1,101)', 'Ramsey number of the 4-cycle versus a star', 'C4-free graph minimum degree polarity graph deletion', 'Zarankiewicz numbers exact values', 'Zarankiewicz z(m,n;2,2) rectangular', 'extremal bipartite graphs girth 8 Afzaly McKay', 'bipartite graphs without C4 and C6 maximum edges', 'bipartite graphs girth 10 maximum number of edges', 'rectangular bipartite Turan numbers even cycles exact', 'extremal bipartite graphs prescribed part sizes girth', 'R(K2,5,K2,8)', 'Ramsey number of the 4-cycle versus a star Erdos problem 552'.

Two zbMATH Open queries failed in the automated run (HTTP 502) and were repeated through the zbMATH Open API the same day
(see below). The search of 23 December 2026 for version 1 is in PRIOR_WORK_SWEEP_2026-12-23.md.

# Hand checks of the prior-work sweep of 24 Dec 2026 (version 2)

Sweep: PRIOR_WORK_SWEEP_2026-12-24.{md,json}; 1022 hits; 2 channel errors (zbMATH Open, HTTP 502 proxy error, on two of 12 queries).

| hit | relevant to | read | verdict |
|---|---|---|---|
| A. Sadhu, A congruence obstruction to Roman's bound for Zarankiewicz numbers, arXiv:2608.07607v2 (19 Nov 2026), Discrete Math. 350(4) (2027) 115552 | z(20,37;2,2) | abstract and HTML full text to mid Section 1.3 verbatim; rest via summary | Theorems B, C, D need s >= 3; Theorem A (s,t >= 2) only identifies Roman's bound with the counting bound for admissible m (T = C(m,2)/3 integer); m = 20 is not admissible. No value z(20,37), no s=2 construction. Does not anticipate. |
| Chen, Horsley, Mammoliti, arXiv:2202.05507 (JGT 2023) and arXiv:2310.12685 | z(20,37;2,2) | HTML: introductions and main theorems verbatim, later sections summarised | Thm 1.1 / Lemma 2.2 give z(20,37) <= 137 (= Roman's bound A^3 = 412/3; B^4 = 960/7). Exact-value theorems (2202.05507 Thm 1.3, 1.5; 2310.12685 Thm 1.1, 1.2) need n >= C(m,2)/3 = 63.3 or large m with margins; none applies at (20,37) or (37,20). No lower bound 137. Do not anticipate. |
| Davies, Gill, Horsley, arXiv:2411.18842v2 (Discrete Math. 349 (2026) 114924) | z(20,37;2,2) | HTML about 60% verbatim | Thm 1.3 evaluated at (20,37): min_k B_k = 960/7, so <= 137; no table entry for s=t=2. Does not anticipate the lower bound. |

The upper bound z(20,37;2,2) <= 137 is classical (pair counting / Roman 1975): 138 ones in 37 columns give at least 27*6+10*3 = 192 > 190 = C(20,2) column pairs. Only the matrix with 137 ones (best published: 136, Borsik 2025) is claimed. Not read: Guy 1969 tables, Knuth TAOCP 4B.


## R(C4,K_{1,101}) = 112

| hit | read | verdict |
|---|---|---|
| zbMATH Open, queries "R(C4,K1,101)" and the Erdős 552 phrase (failed with HTTP 502 in the automated run) | repeated on 24 Dec 2026 through the zbMATH Open API: no results; also "quadrilateral star Ramsey" (11 results) and "Ramsey number 4-cycle star" (4) | the 11 include Zhang, Chen, Cheng (2017, two papers) and Chen, Zhang, Zhang (2025), read for the 23 Dec search (results/exact-c4-star-101/PRIOR_ART.md); none states 112 for n = 101 |
| Zhang, Broersma, Chen, A remark on star-C4 and wheel-C4 Ramsey numbers (2014) | zbMATH summary | shows R(W_n,C4) = R(S_{n+1},C4) for n >= 6 and derives wheel values from Parsons' star values; no new star value |
| E. L. Monte Carmelo, Configurations in projective planes and quadrilateral-star Ramsey numbers, Discrete Math. 308 (2008) | not read (no review text, no open copy found) | the dynamic survey of Radziszowski (rev. 18), which lists the known values of R(C4,K_{1,n}) with their sources, lists no value for n = 101 (checked 23 Dec 2026) |
| T. Li, Q. Lin, X. Peng, arXiv:2108.11201v1, Lemma 2 | read (PDF, pages 3 and 11) | quotes Parsons [Trans. Amer. Math. Soc. 209 (1975) 33-44]: r(C4,K_{1,n}) <= n + floor(sqrt(n-1)) + 1 for n = k^2+1; gives the upper bound 112 at n = 101, as used |
| Waddle's 112-vertex graph for n = 102 (GitHub zach7036/ramsey-c4-stars-102-103) | rebuilt from its 21 listed points | no vertex and no pair can be deleted keeping minimum degree 10 (results/exact-c4-star-101/prior_graphs_check.py) |

## Automated search results

### arXiv: R(C4,K1,101)
- (no hits)

### OpenAlex: R(C4,K1,101)
- 1972 APPLICATION OF THE SPIN-PHONON SPECTROMETER TO PULSED VERY HIGH FREQUENCY PHONONS — C. H. ANDERSON [doi:10.1051/jphyscol:1972421] (cited 0; Crossref fallback)
- 2013 GRAF RAMSEY ( K1 ,2 , C4) -MINIMAL DENGAN DIAMETER 2 — Debby Yola Cristy [doi:10.25077/jmu.2.4.67-72.2013] (cited 1; Crossref fallback)
- 2013 [Back cover] —  [doi:10.1109/jproc.2013.2266552] (cited 0; Crossref fallback)
- 2013 [Back cover] —  [doi:10.1109/jproc.2013.2261915] (cited 0; Crossref fallback)
- 2013 [Back cover] —  [doi:10.1109/jproc.2013.2280515] (cited 0; Crossref fallback)
- 2013 [Back cover] —  [doi:10.1109/jproc.2013.2277547] (cited 0; Crossref fallback)
- 2013 [Back cover] —  [doi:10.1109/jproc.2013.2289719] (cited 0; Crossref fallback)
- 2013 [Back cover] —  [doi:10.1109/jproc.2013.2272831] (cited 0; Crossref fallback)
- 2018 Sultan%c4%b1n%20%c4%b0syank%c3%a2r%20Kullar%c4%b1n%c4%b1n%20%c4%b0lk%20%c4%b0syan%c4%b1%3a%20Bu%c3%a7uktepe%20Vakas%c4%b1%20(1446) — Yunus İNCE [doi:10.9737/hist.2018.622] (cited 0; Crossref fallback)
- 2013 Back cover —  [doi:10.1109/jproc.2013.2284813] (cited 0; Crossref fallback)
- 2013 [Back cover] —  [doi:10.1109/jproc.2013.2245054] (cited 0; Crossref fallback)
- 2013 [Back cover - Advertisement] —  [doi:10.1109/jproc.2012.2232052] (cited 0; Crossref fallback)
- 2023 On Ramsey (C4, K1, n)-minimal graphs — Hilda Assiyatun, Maya Nabila, Edy Tri Baskoro [doi:10.5614/ejgta.2023.11.1.12] (cited 0; Crossref fallback)
- 2010 Table of contents —  [doi:10.23919/saiee.2010.8532211] (cited 0; Crossref fallback)
- 2010 Table of contents —  [doi:10.23919/saiee.2010.8531552] (cited 0; Crossref fallback)

### TheoremSearch (theorem statements): R(C4,K1,101)
- 2024 arXiv:2402.16816v1 Lemma 3: For positive integer $p$,\[ p \geq R_k(C_4) \text{ if and only if }r_p(C_4,k) = 1. \] — Multicolor, multipartite Ramsey numbers for quadrilateral (Janusz Dybizbański, Yaser Rowshan) [similarity 0.63]
- 2018 arXiv:1802.01114v2 Theorem 13: $K(4,21)=10$. — Multicoloring of Graphs to Secure a Secret (Tanja Vojković, Damir Vukičević, Vinko Zlatić) [similarity 0.60]
- 2024 arXiv:2402.16816v1 Theorem 8: $r_3(C_4,4)=11$. — Multicolor, multipartite Ramsey numbers for quadrilateral (Janusz Dybizbański, Yaser Rowshan) [similarity 0.58]
- 2025 arXiv:2406.03290v2 Theorem 4.4: With the preceeding notation, $R_1^{\Delta }(4,6)=10$ with the unique extremal graph being the graph given in Figure \ref{fig:extremal_r_1_4_6}. — Sparse Sets in Triangle-free Graphs (Tınaz Ekim, Burak Nur Erdem, John Gimbel) [similarity 0.58]
- 2022 arXiv:2112.03893v2 Theorem 1.2: There exists a constant $C > 0$ such that for any graph $H$ and any $n\geq C\lvert H\rvert \log ^4\chi (H)$ we have that $C_n$ is $H$-good, i.e.\ $R(C_n, H) = (\chi (H)-1)(n-1)+\sigma (H)$. — Ramsey numbers of cycles versus general graphs (John Haslegrave, Joseph Hyde, Jaehoon Kim) [similarity 0.57]
- 2021 arXiv:2107.12031v1 Theorem 3.3: We have $R_1^{\mathcal{PG}}(4,10)=22$. — Defective Ramsey Numbers and Defective Cocolorings in Some Subclasses of Perfect Graphs (Yunus Emre Demirci, Tınaz Ekim, Mehmet Akif Yıldız) [similarity 0.57]
- 2025 arXiv:2506.06724v2 Lemma 1: $R(W_4,F_n)=4n+1$ for $n\ge 111$. — Ramsey goodness of stars and fans for the Hajós graph (Jiafu He, Haiyu Zeng, Yanbo Zhang) [similarity 0.57]
- 2015 arXiv:1505.05767v2 Corollary 1.9: There is a positive constant $c>0$ such that for $k \geq 4$ and $n>3k$,\[ r_k(k + 1,k + 1,n) \geq r_k(P_{k + 1}, P_{k + 1}, n) \geq r_{k-1}\left(\frac{n}{4},\frac{n}{4},\frac{n}{4},\frac{n}{4}\right) \geq \mbox{\rm twr}_{k-1}(cn). \] — Off-diagonal hypergraph Ramsey numbers (Dhruv Mubayi, Andrew Suk) [similarity 0.56]
- 2007 arXiv:0709.4387v1 Lemma 4: \[ \kappa (P_4,5)=10. \] — Graph-different permutations (János Körner, Claudia Malvenuto, Gábor Simonyi) [similarity 0.56]
- 2018 arXiv:1811.07449v1 Theorem 3: For $r<m$, $n(\{ r, m\} ;4) = r+m.$ — Regular and biregular planar cages (Gabriela Araujo-Pardo, Fidel Barrera-Cruz, Natalia García-Colín) [similarity 0.56]

### zbMATH Open: R(C4,K1,101)
- Unchecked. HTTPError: HTTP Error 502: Proxy Error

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
- 2026 C4 : Tetracarbon — ANDRE, Pascal; MAOUHOUB-ANDRE, Essaadia; RAT, Vincent [doi:10.5281/zenodo.20592542]
- 2016 Permittivity and loss characteristics of SU8-quartz composite photoresist at THz frequencies — Kim, Jung-Mu; Llamas-Garro, Ignacio; Espinosa-Espinosa, Moisés I. [doi:10.1002/mop.30041]
- 2021 al-Yáhiz, Libro de la Cuadratura del Círculo — Buendía, Pedro [doi:10.5281/zenodo.10607581]
- 2024 Influence of IMEAK maritime chamber of commerce towards policies and the development of the maritime sector — AKPINAR, Kenan; KORALTÜRK, Murat [doi:10.5281/zenodo.14567081]
- 2026 Modelo C4 — García-Peñalvo, Francisco José; García-Holgado, Alicia; Vázquez-Ingelmo, Andrea [doi:10.5281/zenodo.18656129]
- 2017 HLSTL (High Level Sintesis Template Library) Biblioteca para programación genérica sobre FPGA con HLS — Abaldea García-Pliego, Manuel José; Barba Romero, Jesús; Caba Jiménez, Julián [doi:10.5281/zenodo.894177]
- 2021 Predicción espacio-temporal: más allá del error/precisión — Prado-Rujas, Ignacio-Iker; Serrano, Emilio; García-Dopico, Antonio [doi:10.5281/zenodo.5530048]
- 2020 Ultrafast 3D printing with submicrometer features using electrostatic jet deflection — Liashenko, Ievgenii; Rosell-Llompart, Joan; Cabot, Andreu [doi:10.1038/s41467-020-14557-w]
- 2019 Data related to upward lightning events from the Säntis Tower (Switzerland) during the LMA summer campaign 2017 — Pineda, Nicolau; Montanyà, Joan; Rachidi, Farhad [doi:10.5281/zenodo.3467102]

### Public GitHub repositories and forks for R(C4,K1,101)
- (no hits)

### Lean repositories including README files for R(C4,K1,101)
- (no hits)

### arXiv: Ramsey number of the 4-cycle versus a star
- (no hits)

### OpenAlex: Ramsey number of the 4-cycle versus a star
- (no hits)

### TheoremSearch (theorem statements): Ramsey number of the 4-cycle versus a star
- 2023 arXiv:2311.13582v1 Lemma 7: \cite{Par3} For $k\ge 2$, we have $R(C_4,K_{1,k})\le k+\left\lceil \sqrt{k}\right\rceil +1$. — Some Upper Bounds on Ramsey Numbers Involving $C_4$ (Luis Boza, Stanisław Radziszowski) [similarity 0.75]
- 2019 arXiv:1901.04802v2 Theorem 1: If $n \ge 4$, then\[ r_*(C_n, K_5) = \begin{cases} $ $ 13 & \text{if } n=4, \\ \hspace{20pt} & \\ $ $ 3n-1 & \text{if } n \ge 5. \\ \end{cases} \] — Star-critical Ramsey numbers for cycles versus the complete graph on 5 vertices (Chula J. Jayawardene) [similarity 0.74]
- 2015 arXiv:1511.08163v1 Theorem 2: Let $n\geq {4}$ be an integer. Then $r_*(F_n, K_4)=4n+2$. — Star-critical Ramsey number of $K_4$ versus $F_n$ (Sh. Haghi, H. R. Maimani, A. Seify) [similarity 0.71]
- 2021 arXiv:2108.11201v1 Lemma 2 (Parsons \cite{TP75}): For any integer $n\geq 2$, $r(C_4,K_{1,n})\leq n+\lfloor \sqrt{n-1}\rfloor +2$. Moreover, if $n=k^2+1$ and $k\ge 1$, then $r(C_4,K_{1,n})\leq n+\lfloor \sqrt{n-1}\rfloor +1$. — Ramsey numbers of quadrilateral versus books (Tianyu Li, Qizhong Lin, Xing Peng) [similarity 0.71]
- 2015 arXiv:1506.06618v1 Lemma 2.6: $J(36,2;C_4,K_{1,3})$ = $I(36)$. — Uniformly resolvable $(C_4, K_{1,3})$-designs of order $v$ and index $2$ (M. Gionfriddo, S. Kucukcifci, S. Milici) [similarity 0.70]
- 2019 arXiv:1901.01552v1 Theorem 2: For every isloated vertex free graph $G$ with $q \geq 2$ edges and $p \geq 3$ vertices, $ $ $r(C_4, G) \leq 2p+ q - 2$. Equality holds if $G \cong K_3$. — How Ramsey theory can be used to solve Harary's problem for $K_{2,k}$ (C. J. Jayawardene, C. C. Rousseau, B. Bollobás) [similarity 0.70]
- 2015 arXiv:1503.01165v1 Theorem 3 (Surahmat and Baskoro \cite{SurahmatBaskoro}): If $n\geq 2$, then\[ R(K_{1,n},W_4)=\left\{ \begin{array}{ll} 2n+1, & \mbox{if } n \mbox{ is even};\\ 2n+3, & \mbox{if } n \mbox{ is odd}. \end{array}\right. \] — On star-wheel Ramsey numbers (Binlong Li, Ingo Schiermeyer) [similarity 0.70]
- 2015 arXiv:1506.06618v1 Lemma 2.5: $J(24,2;C_4,K_{1,3})$ = $I(24)$. — Uniformly resolvable $(C_4, K_{1,3})$-designs of order $v$ and index $2$ (M. Gionfriddo, S. Kucukcifci, S. Milici) [similarity 0.70]
- 2016 arXiv:1310.3786v2 Corollary 13: \[ \begin{array}{ll} \hbox{(1) $r(K_4,K_7-K_{1,s})=r(K_4,K_6)$ for $s=3$.} & \hbox{(2) $r(K_4,K_8-K_{1,s})=r(K_4,K_7)$ for $s=3,4$.}\\ \hbox{(3) $r(K_4,K_9-K_{1,s})=r(K_4,K_8)$ for $s=4$.}& \hbox{(4) $r(K_4,K_{10}-K_{1,s})=r(K_4,K_9)$ for $s=4,5$.}\\ \hbox{(5) — On Ramsey numbers of complete graphs with dropped stars (Jonathan Chappelon, Luis Pedro Montejano, Jorge Ramírez Alfonsín) [similarity 0.70]
- 2019 arXiv:1511.07306v2 Theorem 3 (Zhang, Broersma, Chen \cite{zhang2015ramsey}): $R(S_n, F_m) = 2n-1$ for all integers $n \ge m^2 - m + 1$ and $m \neq 3, 4, 5$, and this lower bound is the best possible. Moreover, $R(S_n, F_m) = 2n - 1$ for $n \ge 6m - 6$ and $m = 3, 4, 5$. — Ramsey numbers of trees and unicyclic graphs versus fans (Matthew Brennan) [similarity 0.70]

### zbMATH Open: Ramsey number of the 4-cycle versus a star
- 2011 Star-critical Ramsey numbers — Hook, Jonelle, Isaak, Garth. Discrete Appl. Math. 159, No. 5, 328-334 (2011). [Zbl 1207.05212, https://zbmath.org/5864310] (searched: Ramsey cycle versus star)
- 2023 The Ramsey number of a long even cycle versus a star — Allen, Peter, Łuczak, Tomasz, Polcyn, Joanna. J. Comb. Theory, Ser. B 162, 144-153 (2023). [Zbl 1519.05167, https://zbmath.org/7725328] (searched: Ramsey cycle versus star)
- 2017 On size multipartite Ramsey numbers for stars versus paths and cycles — Lusiani, Anie, Baskoro, Edy Tri, Saputro, Suhadi Wido. Electron. J. Graph Theory Appl. 5, No. 1, 43-50 (2017). [Zbl 1467.05264, https://zbmath.org/7382287] (searched: Ramsey cycle versus star)
- 2017 Polarity graphs and Ramsey numbers for \(C_4\) versus stars — Zhang, Xuemei, Chen, Yaojun, Cheng, T. C. Edwin. Discrete Math. 340, No. 4, 655-660 (2017). [Zbl 1355.05167, https://zbmath.org/6680908] (searched: Ramsey cycle versus star)
- 2007 The size multipartite Ramsey numbers for small paths versus other graphs — Syafrizal, Sy., Baskoro, E. T., Uttunggadewa, S.. Far East J. Appl. Math. 28, No. 1, 131-138 (2007). [Zbl 1139.05038, https://zbmath.org/5234241] (searched: Ramsey cycle versus star)
- 2001 Size Ramsey numbers of stars versus 3-chromatic graphs — Pikhurko, Oleg. Combinatorica 21, No. 3, 403-412 (2001). [Zbl 0981.05073, https://zbmath.org/1703968] (searched: Ramsey cycle versus star)
- 2017 Some values of Ramsey numbers for \(C_4\) versus stars — Zhang, Xuemei, Chen, Yaojun, Cheng, T. C. Edwin. Finite Fields Appl. 45, 73-85 (2017). [Zbl 1392.05079, https://zbmath.org/6723191] (searched: Ramsey cycle versus star)
- 2008 Ramsey numbers on a union of identical stars versus a small cycle — Hasmawati, Assiyatun, H., Baskoro, E. T.. Ito, Hiro (ed.) et al., Computational geometry and graph theory. International conference, KyotoCGGT 2007, Kyoto, Japan, [Zbl 1162.05336, https://zbmath.org/5490446] (searched: Ramsey cycle versus star)
- 2023 Eigenvalues and cycles of consecutive lengths — Li, Binlong, Ning, Bo. J. Graph Theory 103, No. 3, 486-492 (2023). [Zbl 1522.05279, https://zbmath.org/7749424] (searched: Ramsey cycle versus star)
- 2019 Star-critical Ramsey numbers for cycles versus the complete graph on 5 vertices — Chula J. Jayawardene. Preprint, arXiv:1901.04802 [math.CO] (2019) [Zbl arXiv:1901.04802, https://zbmath.org/900369170] (searched: Ramsey cycle versus star)

### Zenodo: Ramsey number of the 4-cycle versus a star
- 2024 Los números Ramsey para tres grafos y tres colores — José Figueroa; Tobı́as Rosas Soto; Henry Ramı́rez [doi:10.5281/zenodo.11516259]
- 2026 Erdős Problem #555: partial results — Yu, Yi [doi:10.5281/zenodo.25448850]
- 2026 Erdős Problem 552: R(C₄,K₁,ₙ) ≤ n+d for n=(d−1)²+2 and All Integers d≥14: Erdős Problem 552: A cycle–star Ramsey upper bound for n=(d-1)^2+2n=(d-1)^2+2 — Yu, Yi [doi:10.5281/zenodo.24764746]
- 2026 Erdős Problem 561 Holds When All Nonfinal Diagonals Have Zero Penalty: Size Ramsey numbers of star forests (Erdős Problem 561): a lower bound and a three-by-three case — Yu, Yi [doi:10.5281/zenodo.24802824]
- 2021 The Gallai-Ramsey number for a tree versus complete graphs — Budden, M. [doi:10.5281/zenodo.10687790]
- 2026 Multicolor Ramsey Numbers Involving C4: Improved Bounds and an Equality — Boza, Luis [doi:10.5281/zenodo.23961944]
- 2026 Size Ramsey Numbers of Arbitrary Star Forests — Liu, Peilin [doi:10.5281/zenodo.23879458]
- 2015 On the Marking-tadpole and Marking-shell Ramsey numbers of graphs — Caay, Mark L. [doi:10.5281/zenodo.2145538]
- 2026 Nine Sidon sets do not partition {1,...,108} — Shmalo, Yitzchak [doi:10.5281/zenodo.25183403]
- 2026 The three-color Ramsey number of the ten-vertex path — Shao, Zehui; Zhu, Enqiang; Xu, Jin [doi:10.5281/zenodo.24520706]
- 2004 The Ramsey Numbers of Large Cycles versus Small Wheels — Surahmat; Baskoro, E.T.; Broersma, H.J. [doi:10.5281/zenodo.7634703]
- 2026 A Computer-Assisted Lower Bound of 23 for the Edge Folkman Number Fe(3, 3; 4) — Yoder, Nicholas; Mackey, John [doi:10.5281/zenodo.25497350]
- 2019 FIGURE 3 in A new species of suckermouth catfish (Mochokidae: Chiloglanis) from the Rio Mongo in Equatorial Guinea — Schmidt, Ray C.; Barrientos, Christian [doi:10.5281/zenodo.3365026]
- 2025 Astrotoma manilense — O'Hara, Timothy D.; Thuy, Ben [doi:10.5281/zenodo.18351964]
- 2026 Explicit tree-odd-cycle Ramsey bounds and computer-assisted thresholds through length 21 — Correia, Tomás [doi:10.5281/zenodo.24920487]
- 2021 Neutrosophic Fuzzy Threshold Graph — Keerthika V; Gomathi M [doi:10.5281/zenodo.4914833]
- 2025 Life Cycle of a Star - GCSE Physics — Poskett, James [doi:10.5281/zenodo.17235647]
- 2023 Survival of Tardigrade Culture in a Simulated Lunar Environment — Roger Tejera, Camila I.; Ríos Roldán, Emibet; Santos Ramos, José A. [doi:10.5281/zenodo.8015723]
- 2025 Experimental Data - Quantum non-Gaussian coherences of an oscillating atom — Kovalenko, Artem; Pham, Minh Tuan; Singh, Kratveer [doi:10.5281/zenodo.15797402]
- 2021 A FURTHER DISCUSSION ON THE FORCES THAT CAUSE THE UNIVERSE TO EXPAND — Xinghong Wang [doi:10.5281/zenodo.5676060]

### Public GitHub repositories and forks for Ramsey number of the 4-cycle versus a star
- (no hits)

### Lean repositories including README files for Ramsey number of the 4-cycle versus a star
- tunaovul/erdos552-parsons-lean (2026-12-21) https://github.com/tunaovul/erdos552-parsons-lean Lean 4 proof of Parsons' theorems on the Ramsey numbers R(C4, K_{1,n}) (Erdős #552): the bound n + ⌈√n⌉ + 1 for all n ≥ 2 and the exact value at prime-power squares
- aomussi/ai-math-open-problems (2026-12-03) https://github.com/aomussi/ai-math-open-problems AI-assisted investigations of open problems in mathematics, with proofs and verification materials.
- LeanEconomics/MonetaryEconomics (2026-12-09) https://github.com/LeanEconomics/MonetaryEconomics 
- vinnor/proof-ledger (2026-12-21) https://github.com/vinnor/proof-ledger Machine-verified Lean 4 resolutions of open mathematical problems and published conjectures.
- PalomarArchive/sneed-and-feed--lean-theorems-1--a2ac55dbf7b5 (2026-12-20) https://github.com/PalomarArchive/sneed-and-feed--lean-theorems-1--a2ac55dbf7b5 lean theorems
- vexpaer/justsomepaper (2026-12-23) https://github.com/vexpaer/justsomepaper 
- xiyin137/PhysicsLogic (2026-10-26) https://github.com/xiyin137/PhysicsLogic 
- sashakolpakov/solved-conjectures (2026-12-23) https://github.com/sashakolpakov/solved-conjectures math drop, curated by myself and 6.2-astra
- 12fn/open-math-progress (2026-12-23) https://github.com/12fn/open-math-progress Open math results from AI agents, released so other agents can build on them: Lean-verified proofs, partial results, counterexamples and documented dead ends. Start with AGENTS.md.
- sarveshkapre/discoveries (2026-12-22) https://github.com/sarveshkapre/discoveries An open record of AI-assisted scientific discoveries, mathematical proofs, counterexamples and novel research results, with reproducible evidence.
- meleantonio/MonetaryEconomics (2026-12-09) https://github.com/meleantonio/MonetaryEconomics 
- drakestapleton/omega-principia (2026-12-22) https://github.com/drakestapleton/omega-principia Omega Principia — Pure-Omega Proof-Carrying Mathematical Discovery & Silicon Collider Engine
- vasnesterov/formal_podc (2026-11-23) https://github.com/vasnesterov/formal_podc Lean 4 formalizations of PODC papers: verified results, documented errors
- meta-introspector/formal_podc (2026-11-04) https://github.com/meta-introspector/formal_podc Lean 4 formalizations of PODC papers: verified results, documented errors
- 0thernes/erdos-142-frontier-dossier (2026-12-23) https://github.com/0thernes/erdos-142-frontier-dossier Proofs, manuscripts and verification data for Erdős #142. Explore the strict quarter theorem for infinite prefixes, adjacent gaps, the 365-site search through 15 deletions, sharp c
- simon-dedeo/collatz-program (2026-08-04) https://github.com/simon-dedeo/collatz-program 
- 813ram/XiYinPhysLgc (2026-10-26) https://github.com/813ram/XiYinPhysLgc Copy of Xi Yin's Physics Logic, Nov 11.

### arXiv: C4-free graph minimum degree polarity graph deletion
- (no hits)

### OpenAlex: C4-free graph minimum degree polarity graph deletion
- 2024 Minimum degree stability of C2k+1 ${C}_{2k+1}$‐free graphs — Xiaoli Yuan, Yuejian Peng [doi:10.1002/jgt.23086] (cited 7; Crossref fallback)
- 2025 On the Minimum Degree of Minimally t‐Tough, Claw‐Free Graphs — Hui Ma, Xiaomin Hu, Weihua Yang [doi:10.1002/jgt.23278] (cited 1; Crossref fallback)
- 2008 Triangle-free planar graphs with minimum degree 3 have radius at least 3 — Seog-Jin Kim, D.B. West [doi:10.7151/dmgt.1428] (cited 1; Crossref fallback)
- 1976 On the minimum degree and edge-connectivity of a graph — Ladislav Nebeský [doi:10.21136/cpm.1976.117895] (cited 0; Crossref fallback)
- 2017 Complete graph immersions and minimum degree — Zdeněk Dvořák, Liana Yepremyan [doi:10.1002/jgt.22206] (cited 16; Crossref fallback)
- 2022 Minimum degree and the graph removal lemma — Jacob Fox, Yuval Wigderson [doi:10.1002/jgt.22891] (cited 5; Crossref fallback)
- 1977 An upper bound for the minimum degree of a graph — Ladislav Nebeský [doi:10.21136/cmj.1977.101482] (cited 0; Crossref fallback)
- 2011 Minimum degree thresholds for bipartite graph tiling — Albert Bush, Yi Zhao [doi:10.1002/jgt.20605] (cited 5; Crossref fallback)
- 1983 Graph decomposition with constraints on the connectivity and minimum degree — Carsten Thomassen [doi:10.1002/jgt.3190070204] (cited 54; Crossref fallback)
- 1997 Mean distance and minimum degree — Mekkia Kouider, Peter Winkler [doi:10.1002/(sici)1097-0118(199705)25:1<95::aid-jgt7>3.0.co;2-d] (cited 25; Crossref fallback)
- 1997 Mean distance and minimum degree — Mekkia Kouider, Peter Winkler [doi:10.1002/(sici)1097-0118(199705)25:1<95::aid-jgt7>3.3.co;2-8] (cited 1; Crossref fallback)
- 1993 Sufficient conditions for equality of connectivity and minimum degree of a graph — Jerzy Topp, Lutz Volkmann [doi:10.1002/jgt.3190170606] (cited 11; Crossref fallback)
- 1999 Erratum: Mean distance and minimum degree — Mekkia Kouider, Peter Winkler [doi:10.1002/(sici)1097-0118(199903)30:3<243::aid-jgt9>3.3.co;2-5] (cited 0; Crossref fallback)
- 1984 Subdivisions of graphs with large minimum degree — Carsten Thomassen [doi:10.1002/jgt.3190080103] (cited 13; Crossref fallback)
- 1999 Erratum: Mean distance and minimum degree — Mekkia Kouider, Peter Winkler [doi:10.1002/(sici)1097-0118(199903)30:3<243::aid-jgt9>3.0.co;2-e] (cited 0; Crossref fallback)

### TheoremSearch (theorem statements): C4-free graph minimum degree polarity graph deletion
- 2023 arXiv:2204.12012v2 Corollary 4.3: Let $s>0$ and $x>0$. There exists $K$ such that the following holds for each $n$ and $d$ satisfying $n\ge Kd^2$ and $d\ge \log ^{s}n$. If $G$ is a $C_4$-free $n$-vertex graph with $\delta (G)\ge d$, then for any vertex set $W\subseteq V(G)$ of size at most $d^ — Balanced subdivisions of cliques in graphs (Bingyu Luan, Yantao Tang, Guanghui Wang) [similarity 0.66]
- 2021 arXiv:1912.00986v4 Theorem 3.2: For any $\epsilon \in (0,1)$, there exists some $q_\epsilon $ such that the following holds for even integers $q\geq q_\epsilon $. If $G$ is a $C_4$-free graph on $q^2+q+1$ vertices with maximum degree $q+1$ and at least $\frac 12 q(q+1)^2-\frac {\epsilon }{2} — Some exact results on $4$-cycles: stability and supersaturation (Jialin He, Jie Ma, Tianchi Yang) [similarity 0.66]
- 2021 arXiv:2106.02500v1 Lemma 3.2: {\rm (Erd\H{o}s, Pach, Pollack and Tuza \cite{er})} Let $G$ be a $C_4$-free graph of minimum degree $\delta $ and $v$ a vertex of $G$. Then $|N_{\leq 2}(v)| \geq \delta ^2 - 2\lfloor \frac{\delta }{2} \rfloor + 1$. — On the difference between proximity and other distance parameters in triangle-free graphs and $C_4$-free graphs (Peter Dankelmann, Sonwabile Mafunda) [similarity 0.66]
- 2023 arXiv:2204.12012v2 Lemma 4.5: Let $s>0$ and $x>0$. There exists $K$ such that the following holds for each $n\ge Kd^2$, $d\ge \log ^{s}n$ and any $h_1,h_2\le d/100$. If $G$ is a $C_4$-free n-vertex graph with $\delta (G)\ge d$, then for any set $W\subseteq V(G)$ with size at most $d^2m^{x} — Balanced subdivisions of cliques in graphs (Bingyu Luan, Yantao Tang, Guanghui Wang) [similarity 0.65]
- 2022 arXiv:2201.08719v1 Corollary 27: If $G$ is a $C_4$-free graph, then $c(G) \geq \delta (G)/2.$ — On Meyniel extremal families of graphs (Anthony Bonato, Ryan Cushman, Trent G. Marbach) [similarity 0.65]
- 2025 arXiv:2506.23942v1 Lemma 3.1: For any integers $k, v, h\ge 1$ and $c\in (0,1)$, there exists $K=K(k, v, h, c)$ such that the following holds. Every $(c,t)$-sparse graph $G$ of average degree $d(G)\ge Kt$ which does not contain an induced copy of $H_v^{(h)}$ must contain an induced $C_4$-fr — $C_4$-free subgraphs of high degree with geometric applications (Zach Hunter, Aleksa Milojević, Istvan Tomon) [similarity 0.64]
- 2022 arXiv:2201.08719v1 Corollary 7: Fix $0 < \varepsilon < 1$. Let $\lbrace G_n \rbrace _{n\in I}$ be a family of $C_4$-free graphs and let the degrees of $G_n$ be $\Theta (\sqrt n)$ and $\delta _n = \delta (G_n) $. For each $\mathbf x = (x_i)_{i=1}^{\lceil \varepsilon \delta _n\rceil }$, there  — On Meyniel extremal families of graphs (Anthony Bonato, Ryan Cushman, Trent G. Marbach) [similarity 0.64]
- 2015 arXiv:1509.05857v1 Theorem 2: \hspace{-6pt}{\bf .\ }For $C_4$-free graphs $\omega (G)\ge {\delta ^2(G)\over 2n+\delta (G)}$. — Cliques in C_4-free graphs of large minimum degree (A. Gyarfas, G. N. Sarkozy) [similarity 0.64]
- 2013 arXiv:1310.3017v1 Lemma 1 (\cite{Chvatal1972,ExtremalGraphTheory}): If a $C_4$-free graph has $n$ vertices, $e$ edges, and minimum degree $\delta $, then $\delta ^2 - \delta + 1 \leq n$ and $e < \frac{1}{4}\: n\: (1+\sqrt{4n-3})$. — Computation of the Ramsey Numbers $R(C_4,K_9)$ and $R(C_4,K_{10})$ (Ivan Livinsky, Alexander Lange, Stanisław Radziszowski) [similarity 0.64]
- 2015 arXiv:1509.05857v1 Theorem 3: \hspace{-6pt}{\bf .\ } Suppose that $G$ is a $C_4$-free graph with $\delta (G)\le {11n\over 15}\approx 0.733n.$ Then $\omega (G)\ge \delta (G) - {n\over 3}$. — Cliques in C_4-free graphs of large minimum degree (A. Gyarfas, G. N. Sarkozy) [similarity 0.63]

### zbMATH Open: C4-free graph minimum degree polarity graph deletion
- (no hits)

### Zenodo: C4-free graph minimum degree polarity graph deletion
- 2026 Erdős Problem #85: Monotonicity Holds at Two Deletion Orders and Throughout a Known Interval: Erdős Problem #85: Two Exact Values from Deleting Two Subplanes — Yu, Yi [doi:10.5281/zenodo.24738808]
- 2026 Erdős Problem 552(ii) Admits a Regular-Graph Reformulation: Erdős Problem 552(ii): Regular Factors in Near-Minimum-Order C₄-Free Graphs — Yu, Yi [doi:10.5281/zenodo.24764654]
- 2026 Erdős Problem 552(ii) Is Equivalent to Its Restriction to Perfect Squares: Erdős Problem 552(ii): A Perfect-Square Reformulation of the Cycle–Star Ramsey Problem — Yu, Yi [doi:10.5281/zenodo.24722918]
- 2019 GRAPH THEORY WITH THEIR REAL-TIME APPLICATIONS IN EVERYDAY LIFE AND TECHNOLOGY — S. Nithya* & A. Usha** [doi:10.5281/zenodo.16141191]
- 2021 GRAPH THEORY WITH THEIR REAL-TIME APPLICATIONS IN EVERYDAY LIFE AND TECHNOLOGY — M. Vasuki; A. Dinesh Kumar [doi:10.5281/zenodo.6079366]
- 2026 First appearances and the optimal online minimum-degree budget — Shmalo, Yitzchak [doi:10.5281/zenodo.24718990]
- 2026 Hamiltonicity of random minimum-degree-three graphs in the square-root window above the cubic threshold — Shmalo, Yitzchak [doi:10.5281/zenodo.24914741]
- 2026 Dean's Conjecture Holds at k=5 When Every Edge Lies in a Triangle: Dean's k=5 Cycle Problem: A Sharp Degree-Deficit Bound for Triangle-Covered Graphs [0.4em] A ``deancycles'' extension motivated by arXiv:2605.02731 — Yu, Yi [doi:10.5281/zenodo.24728311]
- 2021 0017 | New Graph Of Graph — Henry Garrett [doi:10.20944/preprints202106.0323.v1]
- 2026 k - anologue Augmented Zagreb Index — T. V. ASHA [doi:10.5281/zenodo.23831195]
- 2022 Knowledge Graph Industry Benchmarking Survey - 2022 — Michael Atkin; Thomas Deely; François Scharffe [doi:10.5281/zenodo.7804789]
- 2026 A proof of Belardo's conjecture on graphs with minimum index — Shmalo, Yitzchak [doi:10.5281/zenodo.24446248]
- 2024 Non-planar graphs with various apex properties — Grasegger, Georg; Dewar, Sean; Kastis, Eleftherios [doi:10.5281/zenodo.10671129]
- 2024 Non-planar (3,6)-sparse graphs with various apex properties — Grasegger, Georg; Dewar, Sean; Kastis, Eleftherios [doi:10.5281/zenodo.10671293]
- 2015 On the Marking-tadpole and Marking-shell Ramsey numbers of graphs — Caay, Mark L. [doi:10.5281/zenodo.2145538]
- 2026 Exponential lower bounds for the stability version of degeneracy — Shmalo, Yitzchak [doi:10.5281/zenodo.24726583]
- 2026 Erdős Problem #802: A Logarithmic Independence Bound Holds Under a K₄-Free Neighborhood Condition: Erdős Problem #802: A Degree-Gap Criterion for the K₄-Free Bound — Yu, Yi [doi:10.5281/zenodo.24738118]
- 2022 DSAGLSTM-DTA: Prediction of Drug-Target Affinity using Dual Self-Attention and LSTM — Graph Neural Network [doi:10.5121/mlaij.2022.9201]
- 2024 An Algorithm for Solving Minimum Edge-Ranking Spanning Tree Problem on Partial K-Trees — Sultana, Razia [doi:10.5281/zenodo.13690953]
- 2026 Dean's k=5 Conjecture Holds at Minimum Degree Four With Every Edge in a Triangle: Dean's conjecture for k=5 (arXiv:2605.02731): A sharp logarithmic order for triangle-covered graphs — Yu, Yi [doi:10.5281/zenodo.25444788]

### Public GitHub repositories and forks for C4-free graph minimum degree polarity graph deletion
- (no hits)

### Lean repositories including README files for C4-free graph minimum degree polarity graph deletion
- (no hits)

### arXiv: Zarankiewicz numbers exact values
- (no hits)

### OpenAlex: Zarankiewicz numbers exact values
- 2026 New Exact Values and Improved Lower Bounds for Zarankiewicz Numbers z(m,n;3) — Jaideep Padhi [doi:10.2139/ssrn.6960039] (cited 0; Crossref fallback)
- 2023 Exact values for some unbalanced Zarankiewicz numbers — Guangzhou Chen, Daniel Horsley, Adam Mammoliti [doi:10.1002/jgt.23068] (cited 4; Crossref fallback)
- 2026 Exact Values, Extremal Classifications, and Sum-of-Squares Reductions for Second-Order Zarankiewicz Numbers — Mathematics Department, Southeast University, Sipailou, Nanjing, Jiangsu Province 210096, P. R. China, Yi Xu, Xihong Yan [doi:10.61208/pjo-2026-039] (cited 0; Crossref fallback)
- 2018 The Conjectures of Zarankiewicz and Hill — Marcus Schaefer [doi:10.1201/9781315152394-1] (cited 0; Crossref fallback)
- 2024 The exact values of Ramsey and anit-Ramsey numbers for some posets — Yuan Si [doi:10.2139/ssrn.4857050] (cited 0; Crossref fallback)
- ? Figure 2—source data 1. Detailed statistical analysis, detailed data, exact sample numbers, and p values in Figure 2. —  [doi:10.7554/elife.32337.010] (cited 0; Crossref fallback)
- ? Figure 7—source data 1. Detailed statistical analysis, detailed data, exact sample numbers, and p values in Figure 7. —  [doi:10.7554/elife.32337.027] (cited 0; Crossref fallback)
- ? Figure 7—source data 1. Detailed statistical analysis, detailed data, exact sample numbers, and p values in Figure 7. —  [doi:10.7554/elife.44649.026] (cited 0; Crossref fallback)
- ? Figure 5—source data 1. Detailed statistical analysis, detailed data, exact sample numbers, and p values in Figure 5. —  [doi:10.7554/elife.32337.019] (cited 0; Crossref fallback)
- 2026 Half-Order Zarankiewicz Numbers for Odd-Order Square Matrices — 步泽 郭 [doi:10.12677/aam.2026.1512465] (cited 0; Crossref fallback)
- 2000 Bipartite Ramsey numbers and Zarankiewicz numbers — Wayne Goddard, Michael A. Henning, Ortrud R. Oellermann [doi:10.1016/s0012-365x(99)00370-2] (cited 16; Crossref fallback)
- 2026 A Weak Condition for Limited Augmented Zarankiewicz Numbers — Liqun Qi, Chunfeng Cui, Yi Xu [doi:10.3390/math14173052] (cited 0; Crossref fallback)
- 2027 A congruence obstruction to Roman's bound for Zarankiewicz numbers — Ankan Sadhu [doi:10.1016/j.disc.2026.115552] (cited 0; Crossref fallback)
- 2026 Improved upper bounds on Zarankiewicz numbers — Sara Davies, Peter Gill, Daniel Horsley [doi:10.1016/j.disc.2025.114924] (cited 2; Crossref fallback)
- ? Figure 4—source data 1. Detailed statistical analysis, detailed data, exact sample numbers, and p values in Figure 4 and Figure 4—figure supplement 1. —  [doi:10.7554/elife.32337.017] (cited 0; Crossref fallback)

### TheoremSearch (theorem statements): Zarankiewicz numbers exact values
- 2021 arXiv:2108.03572v1 Proposition 2.1: {(\cite{collins2016zarankiewicz, collins2015bipartite})}The following results about Zarankiewicz number are true:\begin{itemize} \item[$\bullet $]$z(K_{17,17}, 2)=74$. \item[$\bullet $]$z(K_{16,17}, 2)= 71$. \item[$\bullet $]$z(K_{17,17}, 3)= 141$. \item[$\bul — A proof of a conjecture on Ramsey numbers $B(2,2,3)$ (Yaser Rowshan, Mostafa Gholami) [similarity 0.69]
- 2023 arXiv:2301.05830v1 Proposition 4.2: \[ \tilde{m}(n,4,6) = t(3,n)+1. \] — Four-vertex traces of finite sets (Peter Frankl, Jian Wang) [similarity 0.69]
- 2024 arXiv:2310.12685v2 Lemma 3.2: For positive integers $m$ and $n$ with $ n \leqslant \binom {m}{2}$, $Z_{2,2}(m,n) = \lfloor U^+\rfloor $ if either\begin{itemize} [itemsep=0mm,parsep=0mm] \item $m$ is even and $n \geqslant \left\lceil \tfrac {1}{3}\binom {m}{2}+\frac{m}{3}\right\rceil $; \it — Zarankiewicz numbers near the triple system threshold (Guangzhou Chen, Daniel Horsley, Adam Mammoliti) [similarity 0.68]
- 2013 arXiv:1303.2185v2 Corollary 5.24: If $n\ge m$ then $\numz (K_{n})\le 2$. — Eigenvalues of a one-dimensional Dirac operator pencil (Daniel M. Elton, Michael Levitin, Iosif Polterovich) [similarity 0.67]
- 2018 arXiv:1804.02578v2 Theorem 1: For $k, \ell \geq 1$,\[ \alpha (k,\ell ) = (k-1)(\ell -1)+2. \] — Erdős-Szekeres theorem for cyclic permutations (Éva Czabarka, Zhiyu Wang) [similarity 0.67]
- 2022 arXiv:2202.04921v1 Lemma 2.2: {(\cite{collins2016zarankiewicz})}The following results on $z((m,n), K_{t,t})$ are true:\begin{itemize} \item[$\bullet $]$z((7,14), K_{2,2})\leq 31$. \item[$\bullet $]$z((7,16), K_{2,2})\leq 34$. \item[$\bullet $]$z((8,14), K_{2,2})\leq 35$. \item[$\bullet $]$ — The $m$-bipartite Ramsey number $BR_m(H_1,H_2)$ (Yaser Rowshan) [similarity 0.66]
- 2022 arXiv:2201.09465v1 Lemma 4 (\cite{Kle}): $\textrm{cr}(K_{5,n})=Z(5,n)$. — The crossing number of the complete 4-partite graph $K_{1,1,m,n}$ (Xiwu Yang, Ni Lu, Xiaodong Chen) [similarity 0.66]
- 2018 arXiv:1811.12031v2 Corollary 4.8: For any positive integers $m,n$ with $m+n\geq 4,$ $\mu _5(K_{m,n})=4.$ — On the largest two and smallest six distance Pareto eigenvalues of a graph (Deepak Sarma) [similarity 0.65]
- 2022 arXiv:2201.09465v1 Lemma 5 (\cite{Asa}): $\textrm{cr}(K_{2,3,n})=Z(5,n+2)-3n$. — The crossing number of the complete 4-partite graph $K_{1,1,m,n}$ (Xiwu Yang, Ni Lu, Xiaodong Chen) [similarity 0.65]
- 2014 arXiv:1312.0813v4 Lemma 4: Fix $k \ge 2$. Then $z(n, S^+_k) \le 2kn^{k-1}$. — Sparse hypergraphs with low independence number (Jeff Cooper, Dhruv Mubayi) [similarity 0.63]

### zbMATH Open: Zarankiewicz numbers exact values
- 2000 Bipartite Ramsey numbers and Zarankiewicz numbers — Goddard, Wayne, Henning, Michael A., Oellermann, Ortrud R.. Discrete Math. 219, No. 1-3, 85-95 (2000). [Zbl 0953.05051, https://zbmath.org/1462319] (searched: Zarankiewicz numbers exact values)
- 2007 The join of graphs and crossing numbers — Klešč, Marián. Hliněný, Petr (ed.) et al., 6th Czech-Slovak international symposium on combinatorics, graph theory, algorithms and appl [Zbl 1291.05108, https://zbmath.org/5158424] (searched: Zarankiewicz numbers exact values)
- 2026 Biquadratic SOS Rank and Augmented Zarankiewicz Number — Liqun Qi, Chunfeng Cui, Yi Xu. Preprint, arXiv:2603.04912 [math.OC] (2026) [Zbl arXiv:2603.04912, https://zbmath.org/902974345] (searched: Zarankiewicz numbers exact values)
- 2013 The Zarankiewicz problem, cages, and geometries — Damásdi, Gábor, Héger, Tamás, Szőnyi, Tamás. Ann. Univ. Sci. Budap. Rolando Eötvös, Sect. Math. 56, 3-37 (2013). [Zbl 1289.05227, https://zbmath.org/6223978] (searched: Zarankiewicz numbers exact values)
- 2026 Optimization Models and Computational Bounds for Limited Augmented Zarankiewicz Numbers in the Incidence-Graph Family of Complete Graphs — Yi Xu, Gaohang Yu, Liqun Qi. Preprint, arXiv:2605.29658 [math.CO] (2026) [Zbl arXiv:2605.29658, https://zbmath.org/903057334] (searched: Zarankiewicz numbers exact values)
- 2015 On some Zarankiewicz numbers and bipartite Ramsey numbers for quadrilateral. — Dybizbański, Janusz, Dzido, Tomasz, Radziszowski, Stanisław. Ars Comb. 119, 275-287 (2015). [Zbl 1349.05229, https://zbmath.org/6577883] (searched: Zarankiewicz numbers exact values)
- 2026 Exact and Asymptotic Values for Weak Limited Augmented Zarankiewicz Numbers in the $m\times 3$ Case — Liqun Qi, Johan Löfberg, Yannan Chen. Preprint, arXiv:2608.06050 [math.OC] (2026) [Zbl arXiv:2608.06050, https://zbmath.org/903127058] (searched: Zarankiewicz numbers exact values)
- 2026 Asymptotic equivalence and exact values for second-order Zarankiewicz numbers — Nikita Lebedev. Preprint, arXiv:2610.05442 [math.CO] (2026) [Zbl arXiv:2610.05442, https://zbmath.org/903197988] (searched: Zarankiewicz numbers exact values)
- 2026 A congruence obstruction to Roman's bound for Zarankiewicz numbers — Ankan Sadhu. Preprint, arXiv:2608.07607 [math.CO] (2026) [Zbl arXiv:2608.07607, https://zbmath.org/903128615] (searched: Zarankiewicz numbers exact values)
- 2026 On the structural growth of bipartite Ramsey numbers — Meng Ji. Preprint, arXiv:2604.20668 [math.CO] (2026) [Zbl arXiv:2604.20668, https://zbmath.org/903020147] (searched: Zarankiewicz numbers exact values)

### Zenodo: Zarankiewicz numbers exact values
- 2026 Rectangle-free matrices with fifty rows — Shmalo, Yitzchak [doi:10.5281/zenodo.24645933]
- 2026 The Zarankiewicz number z(q^2+q-3) — Shmalo, Yitzchak [doi:10.5281/zenodo.24512605]
- 2026 Seven New Zarankiewicz Numbers z(m,n;3,4) — Towell, Alexander [doi:10.5281/zenodo.20636180]
- 2026 Coprime Ramsey Numbers: Exact Values and Structural Properties — Towell, Alex [doi:10.5281/zenodo.20636188]
- 2026 Biquadratic Sum-of-Squares Rank and Second-Order Zarankiewicz Numbers — Qi, Liqun [doi:10.5281/zenodo.25452924]
- 2015 Figure 2 in Cladistic analysis and taxonomic revision of the genus Karos Goodnight & Goodnight, 1944 (Opiliones, Laniatores, Stygnopsidae) — Cruz-López, Jesús A.; Francke, Oscar F. [doi:10.5281/zenodo.5339975]
- 2026 Distinct-Variable Rado Numbers for x+y=kz: Exact Values, Closed-Form Conjecture, and Conditional Proof — Alexander Towell [doi:10.5281/zenodo.19226362]
- 2000 Fig. Sa/b: (a) Strict consensus of 2 most parsimonious trees generated by exact analysis of sequence data. Numbers on branches represent bootstrap node confidence values from 100 replications. (b) Jac support tree. Numbers on branches represent confidence frequencies in nodes as quantified by parsimony jacknifing with Jac (Farris 1995). in Morphological and mitochondrial-DNA variation in Rhinolophus rouxii (Chiroptera) — Thomas, Nikky M. [doi:10.5281/zenodo.3759237]
- 2014 Fig. 3 in Microzooplankton in a Warming Arctic: A Comparison of Tintinnids and Radiolarians from Summer 2011 and 2012 in the Chukchi Sea — Dolan, John R.; Yang, Eun Jin; Kim, Tae Wan [doi:10.5281/zenodo.10371284]
- 2026 Who Actually Makes open data: who makes store brands, from public records — Say, Jeremiah [doi:10.5281/zenodo.24052929]
- 2012 FIGURE 2 in The genus Astylosternus in the Upper Guinea rainforests, West Africa, with the description of a new species (Amphibia: Anura: Arthroleptidae) — Rödel, Mark-Oliver; Barej, Michael F.; Hillers, Annika [doi:10.5281/zenodo.280508]
- 2026 The Turán Number T(13,7,4) Is 39 — Perkinson, Zachary L. [doi:10.5281/zenodo.24642574]
- 2026 Exact Densities and Domination Numbers on Grid Graphs — Bakhodirkhodzhaev, Timur [doi:10.5281/zenodo.25299598]
- 2026 Three-colour Rado numbers of ax+ay=bz: lower bounds, finite exact values, and constraints on a counterexample — Wu, Zhiyuan [doi:10.5281/zenodo.25442631]
- 2026 Replication package: How many benchmark programs decide a quantum software testing comparison? Exact removal certificates — Yılmaz, Emre Can [doi:10.5281/zenodo.25238937]
- 2026 Singapore Interest Rates, COE Prices, CPF, Income Tax, Inflation and SGD Exchange Rates (Numbers.sg Open Data) — Say, Jeremiah [doi:10.5281/zenodo.24576629]
- 2024 Python for data management training module — Perin, Nicola; Saadat, Elaheh [doi:10.5281/zenodo.14225086]
- 2026 Coalition graphs of restrained dominating partitions of cycles — Li, Siyu [doi:10.5281/zenodo.23657740]
- 2026 Terminus Mathematics — Mathematics of Limit A Compressed Limit Representation System for Finite-Surface, Carrier-Preserved Mathematical Representation — de Leon, Jannjhay; islahprojects [doi:10.5281/zenodo.21911827]
- 2026 Graph Saturation Numbers for Small Cycles and Paths: Exact Computations via SAT — Alexander Towell [doi:10.5281/zenodo.19210389]

### Public GitHub repositories and forks for Zarankiewicz numbers exact values
- joaoamaro70/zarankiewicz (2026-10-25) https://github.com/joaoamaro70/zarankiewicz New bounds and three exact values for the Zarankiewicz numbers z(m,n;3,3)
- stjordanis/zarankiewicz (2026-10-25) https://github.com/stjordanis/zarankiewicz New bounds and three exact values for the Zarankiewicz numbers z(m,n;3,3)

### Lean repositories including README files for Zarankiewicz numbers exact values
- PalomarArchive/bibek-nagpal--extremal-combinatorics-lean--f86e77c68944 (2026-12-20) https://github.com/PalomarArchive/bibek-nagpal--extremal-combinatorics-lean--f86e77c68944 Palomar archive copy of bibek-nagpal/extremal-combinatorics-lean (preserved commits only)
- bibek-nagpal/extremal-combinatorics-lean (2026-12-01) https://github.com/bibek-nagpal/extremal-combinatorics-lean Formalization of extremal combinatorics in Lean 4 and Mathlib, including Zarankiewicz bounds, equality characterizations, finite projective planes and combinatorial design theory.
- marcelopierry/four-row-zarankiewicz (2026-12-03) https://github.com/marcelopierry/four-row-zarankiewicz Exact four-row Zarankiewicz numbers below the design threshold, with a research note and Lean 4 proofs.
- aomussi/ai-math-open-problems (2026-12-03) https://github.com/aomussi/ai-math-open-problems AI-assisted investigations of open problems in mathematics, with proofs and verification materials.
- carlosmtravis182-sketch/zarankiewicz-extremal-lean4 (2026-11-30) https://github.com/carlosmtravis182-sketch/zarankiewicz-extremal-lean4 Self-contained pure Lean 4.36.0 kernel-certified upper and lower bounds for Zarankiewicz numbers z(m, n; 3, 3)
- jasondavies/zarankiewicz-ramsey (2026-12-18) https://github.com/jasondavies/zarankiewicz-ramsey 
- ysmouhib/hindman-boolean-vdw-bounds (2026-12-22) https://github.com/ysmouhib/hindman-boolean-vdw-bounds Exact 3-color finitary Hindman FIN_1(2,3) = 14, Boolean-algebra Ramsey bounds (HJ_2(2,2) = 7, R_Alg(3) <= 47), and quadratic-form van der Waerden certificates in Lean 4.35.0
- QED032/zarankiewicz-16x17-16x18 (2026-11-26) https://github.com/QED032/zarankiewicz-16x17-16x18 Exact Zarankiewicz numbers z(16,17;3,3)=132, z(16,18;3,3)=137, and z(16,19;3,3)<=143 — transposed canonical augmentation, 1,606 audited logs & zero-sorry Lean 4 formalization (DOI:
- queelius/research-records (2026-12-20) https://github.com/queelius/research-records Citable research contributions by Alexander Richard Towell: exact source pins, reproducible evidence, DOI archives, and public disclosure history.
- karlesmarin/formalizations (2026-12-22) https://github.com/karlesmarin/formalizations Lean 4 / Mathlib formalizations, organized like Mathlib
- idirectships/solved-conjectures (2026-12-17) https://github.com/idirectships/solved-conjectures Archival repository of Lean 4.33.1 formalizations, exact-arithmetic certificates, and manuscripts across 51 open-problem bundles in graph theory, combinatorics, and general relativ
- PalomarArchive/karlesmarin--formalizations--543aefc8fc23 (2026-12-20) https://github.com/PalomarArchive/karlesmarin--formalizations--543aefc8fc23 Palomar archive copy of karlesmarin/formalizations (preserved commits only)

### arXiv: Zarankiewicz z(m,n;2,2) rectangular
- (no hits)

### OpenAlex: Zarankiewicz z(m,n;2,2) rectangular
- 2018 Lower bounds on Davenport–Schinzel sequences via rectangular Zarankiewicz matrices — Julian Wellman, Seth Pettie [doi:10.1016/j.disc.2018.03.023] (cited 3; Crossref fallback)
- 2026 Half-Order Zarankiewicz Numbers for Odd-Order Square Matrices — 步泽 郭 [doi:10.12677/aam.2026.1512465] (cited 0; Crossref fallback)
- 2017 O prostych połowiących pola wypukłe — K. Zarankiewicz [doi:10.14708/wm.v2i2.2741] (cited 1; Crossref fallback)
- 2026 THE ZARANKIEWICZ NUMBER Z(16, 17; 3, 3) IS 132 — Zijian Zeng, Houde Liu [doi:10.2139/ssrn.7355021] (cited 0; Crossref fallback)
- 2018 The Conjectures of Zarankiewicz and Hill — Marcus Schaefer [doi:10.1201/9781315152394-1] (cited 0; Crossref fallback)
- 2009 Spectral Extrema for Graphs: The Zarankiewicz Problem — László Babai, Barry Guiduli [doi:10.37236/212] (cited 27; Crossref fallback)
- 2017 Matematyka dla elektryków — K. Zarankiewicz, Eustachy Tarnawski [doi:10.14708/wm.v1i1.2849] (cited 0; Crossref fallback)
- 2026 New Exact Values and Improved Lower Bounds for Zarankiewicz Numbers z(m,n;3) — Jaideep Padhi [doi:10.2139/ssrn.6960039] (cited 0; Crossref fallback)
- 1947 Sur les relations symétriques dans l'ensemble fini — K. Zarankiewicz [doi:10.4064/cm-1-1-10-14] (cited 16; Crossref fallback)
- 2026 A Weak Condition for Limited Augmented Zarankiewicz Numbers — Liqun Qi, Chunfeng Cui, Yi Xu [doi:10.3390/math14173052] (cited 0; Crossref fallback)
- 2026 Biquadratic SOS Rank and Augmented Zarankiewicz Number — Liqun Qi, Chunfeng Cui, Yi Xu [doi:10.3390/math14091552] (cited 2; Crossref fallback)
- 2026 Improved Lower Bound for the Finite Zarankiewicz Number z(13, 23; 3, 3) — Zijian Zeng [doi:10.2139/ssrn.7386838] (cited 0; Crossref fallback)
- 1934 Über doppeltzerlegende Punkte — K. Zarankiewicz [doi:10.4064/fm-23-1-166-171] (cited 0; Crossref fallback)
- 1928 Über die Zerschneidungspunkte der zusammenhängenden Mengen — Casimir Zarankiewicz [doi:10.4064/fm-12-1-121-125] (cited 2; Crossref fallback)
- 2026 New Lower Bounds for the Limited Augmented Zarankiewicz Number Based on Complete Graphs — Liqun Qi, Chunfeng Cui, Yi Xu [doi:10.3390/sym18071076] (cited 1; Crossref fallback)

### TheoremSearch (theorem statements): Zarankiewicz z(m,n;2,2) rectangular
- 2013 arXiv:1306.5167v2 Theorem (Reiman \cite{ReimanZara}): \begin{equation}\label{ReimZa}Z(m,n,2,2)\le \frac{1}{2}\left(m+\sqrt{m^2+4mn(n-1)}\right).\end{equation} — The history of degenerate (bipartite) extremal graph problems (Zoltán Füredi, Miklós Simonovits) [similarity 0.73]
- 2024 arXiv:2310.12685v2 Lemma 3.2: For positive integers $m$ and $n$ with $ n \leqslant \binom {m}{2}$, $Z_{2,2}(m,n) = \lfloor U^+\rfloor $ if either\begin{itemize} [itemsep=0mm,parsep=0mm] \item $m$ is even and $n \geqslant \left\lceil \tfrac {1}{3}\binom {m}{2}+\frac{m}{3}\right\rceil $; \it — Zarankiewicz numbers near the triple system threshold (Guangzhou Chen, Daniel Horsley, Adam Mammoliti) [similarity 0.72]
- 2013 arXiv:1303.2185v2 Corollary 5.24: If $n\ge m$ then $\numz (K_{n})\le 2$. — Eigenvalues of a one-dimensional Dirac operator pencil (Daniel M. Elton, Michael Levitin, Iosif Polterovich) [similarity 0.72]
- 2012 arXiv:1005.3750v2 Lemma 2.3: Let $m \leq n \leq \binom {m}{2}$. Then $Z_2(n,m) \leq \left\lfloor {\frac{n}{2}\left(1+\sqrt{1+4m(m-1)/n}\right)}\right\rfloor + 1$. — Rectangle Free Coloring of Grids (Stephen Fenner, William Gasarch, Charles Glover) [similarity 0.71]
- 2024 arXiv:2310.12685v2 Lemma 4.9: For each sufficiently large integer $m$ such that $m\equiv 2\pmod{6}$ and for $n = \lfloor \frac{1}{3}\binom {m}{2}-\frac{m}{4}\rfloor -r$ where $r \in \{ 0,\ldots ,27\} $ we have $Z_{2,2}(m,n) =\left\lfloor U^- \right\rfloor $. — Zarankiewicz numbers near the triple system threshold (Guangzhou Chen, Daniel Horsley, Adam Mammoliti) [similarity 0.69]
- 2024 arXiv:2310.12685v2 Lemma 4.5: For each sufficiently large integer $m$ such that $m \equiv 1,3 \pmod{6}$ and for $n=\frac{1}{3}\binom {m}{2}-r$ where $r \in \{ 1,2,3,4\} $, we have $Z_{2,2}(m,n) = \lfloor U^-\rfloor -1$. — Zarankiewicz numbers near the triple system threshold (Guangzhou Chen, Daniel Horsley, Adam Mammoliti) [similarity 0.69]
- 2024 arXiv:2310.12685v2 Lemma 4.2: For each sufficiently large integer $m$ such that $m \equiv 6,8,10 \pmod{12}$ and for $n= \lceil \frac{1}{3}\binom {m}{2}-\frac{m}{4} \rceil $ we have $Z_{2,2}(m,n)=\lfloor U^0 \rfloor $. — Zarankiewicz numbers near the triple system threshold (Guangzhou Chen, Daniel Horsley, Adam Mammoliti) [similarity 0.68]
- 2010 arXiv:1007.4150v1 Theorem 5: Fix $r \geq 3$. If $m = (1 + o(1)) n^{r/2}$, then $z(m,n,2,r) = (1 + o(1))\sqrt{n}\, m$ as $n \rightarrow \infty $. — The de Bruijn-Erdos Theorem for Hypergraphs (Noga Alon, Keith E. Mellinger, Dhruv Mubayi) [similarity 0.67]
- 2024 arXiv:2310.12685v2 Lemma 4.6 (\cite{CheHorMam}): We have $Z_{2,2}(m,n) = \lfloor U^- \rfloor $ for each sufficiently large integer $m$ and for all integers $n$ such that\[ \tfrac {1}{6}\tbinom {m}{2}+\tfrac {m}{3}+40 \leqslant n \leqslant \left\{ \begin{array}{ll} \tfrac {1}{3}\tbinom {m}{2}-28 & \hbox{if $m — Zarankiewicz numbers near the triple system threshold (Guangzhou Chen, Daniel Horsley, Adam Mammoliti) [similarity 0.66]
- 2024 arXiv:2407.00427v1 Theorem 2.5 (\cite{NV05}): Let $m,n,k \ge 2$ be integers. Then\begin{align*} Z(m,n,C_{2k}) \le \begin{cases} (2k-3) \left(m^{\frac{1}{2}+\frac{1}{2k}} n^{\frac{1}{2}+\frac{1}{2k}} + m+n\right), & \quad \text{if}\quad k \equiv 1 \pmod{2}, \\ (2k-3) \left(m^{\frac{1}{2}+\frac{1}{k}} n^{\f — On the boundedness of degenerate hypergraphs (Jianfeng Hou, Caiyun Hu, Heng Li) [similarity 0.66]

### zbMATH Open: Zarankiewicz z(m,n;2,2) rectangular
- 2018 Lower bounds on Davenport-Schinzel sequences via rectangular Zarankiewicz matrices — Wellman, Julian, Pettie, Seth. Discrete Math. 341, No. 7, 1987-1993 (2018). [Zbl 1387.05003, https://zbmath.org/6872652] (searched: Zarankiewicz rectangular)
- 2015 Graph drawing and network visualization. 23rd international symposium, GD 2015, Los Angeles, CA, USA, September 24--26, 2015. Revised selected papers — . Lecture Notes in Computer Science 9411. Cham: Springer (ISBN 978-3-319-27260-3/pbk; 978-3-319-27261-0/ebook). xix, 566~p [Zbl 1352.68010, https://zbmath.org/6667622] (searched: Zarankiewicz rectangular)
- 2012 A new approach to the results of Kövari, Sós, and Turán concerning rectangle-free subsets of the grid — Alm, Jeremy F., Manske, Jacob. Integers 12, Paper A62, 9 p. (2012). [Zbl 1301.51009, https://zbmath.org/6220267] (searched: Zarankiewicz rectangular)
- 2024 40th international symposium on computational geometry, SoCG 2024, Athens, Greece, June 11--14, 2024 — . LIPIcs -- Leibniz International Proceedings in Informatics 293. Wadern: Schloss Dagstuhl -- Leibniz Zentrum für Informat [Zbl 1545.68021, https://zbmath.org/7909450] (searched: Zarankiewicz rectangular)

### Zenodo: Zarankiewicz z(m,n;2,2) rectangular
- 2026 Seven New Zarankiewicz Numbers z(m,n;3,4) — Towell, Alexander [doi:10.5281/zenodo.20636180]
- 2026 Rectangle-free matrices with fifty rows — Shmalo, Yitzchak [doi:10.5281/zenodo.24645933]
- 2019 Study of land use/cover dynamics around forest ecosystems of Kabare and Idjwi areas in Democratic Republic of Congo using GIS and remote sensing — A. O., Kalala [doi:10.5281/zenodo.21213060]
- 2026 The Zarankiewicz number z(q^2+q-3) — Shmalo, Yitzchak [doi:10.5281/zenodo.24512605]
- 2023 Extension of G-Algebras to SuperHyper G-Algebras — Marzieh Rahmati; Mohammad Hamidi [doi:10.5281/zenodo.7879543]
- 2026 Certified Zarankiewicz Number z(12,13;3,4) = 96 and Upper Bounds z(13,13;3,4) <= 103, z(12,12;3,4) <= 90 — Towell, Alexander Richard [doi:10.5281/zenodo.25211521]
- 2017 Detection of Spam Email by Combining Harmony Search Algorithm and Decision Tree — Gashti, M. Z. [doi:10.5281/zenodo.809513]
- 2002 Studies on N,N'-[2,2'-bis-thienylmethylidene]tolylene — Angela Krizaa; Cezar Spinub; Carmen Pirnaua [doi:10.5281/zenodo.5841109]
- 2026 LSST DESC n(z) data challenge: fzboost_naive estimates and models — Medina Varela, Leonel [doi:10.5281/zenodo.22100474]
- 2024 N,N1-GEKSAMETILEN BIS-[(2,21- AMINO-AZOTOLUOLIL)-MOCHEVINA] HOSILASI SINTEZI VA INGIBITORLIK XOSSASINI O'RGANISH — Xayitov, Jonibek; Egamnazarova, Fazilat [doi:10.5281/zenodo.10811592]
- 2026 Energy-Efficient Collision Avoidance in Unmanned Aerial Vehicles: Enhancing Path Planning with a Modified Tentacles Algorithm — Umunna-Nwaigwe J. N. C; Eneh I. I. [doi:10.5281/zenodo.21425131]
- 2024 Uncoupled thermoelasticity problem for a finite rectangular composite — Sheng, Huang; Vaysfeld, Natalya; Zhuravlova, Zinaida [doi:10.1002/zamm.202400657]
- 2026 SYNTHESIS AND INVESTIGATION OF MIXED-LIGAND COORDINATION COMPOUNDS OF ZINC(II) WITH GLUTAMIC ACID AND N,N-DONOR HETEROCYCLIC LIGANDS — Qahorova Sojida Isomiddinovna; Worldly Knowledge Publishing Centre [doi:10.5281/zenodo.24368679]
- 2017 Udayagiri, Madhya Pradesh. Cave 7, general view from south. — Willis, Michael [doi:10.5281/zenodo.574466]
- 2022 Analysis and validation of overall N-glycan conformation in Privateer — Dialpuri, Jordan; Bagdonas, Haroldas; Atanasova, Mihaela [doi:10.5281/zenodo.7356467]
- 2026 Mesoscopic Rectangular Spikes under Subspace Local Laws: Outlier Values and Singular Subspaces — Shmalo, Yitzchak [doi:10.48550/arXiv.2608.19594]
- 2016 Fig. 3 in Haplotype variation in the Physa acuta group (Basommatophora): genetic diversity and distribution in Serbia Abstract — Raković, M.J.; Raković, M.B.; Petrović, A. M. [doi:10.5281/zenodo.12551356]
- 2016 Fig. 2 in Haplotype variation in the Physa acuta group (Basommatophora): genetic diversity and distribution in Serbia Abstract — Raković, M.J.; Raković, M.B.; Petrović, A. M. [doi:10.5281/zenodo.12551354]
- 2016 Fig. 1 in Haplotype variation in the Physa acuta group (Basommatophora): genetic diversity and distribution in Serbia Abstract — Raković, M.J.; Raković, M.B.; Petrović, A. M. [doi:10.5281/zenodo.12551352]
- 2022 Evaluation of Aqueous and Ethanolic Extracts of Garcinia Kola on Testicular Morphology of Adult Male Wistar Rats' — Chukwudi-Emelike N. N.; Ovie F.O.; Onyewuchi M. O. [doi:10.5281/zenodo.6698401]

### Public GitHub repositories and forks for Zarankiewicz z(m,n;2,2) rectangular
- (no hits)

### Lean repositories including README files for Zarankiewicz z(m,n;2,2) rectangular
- king-tero/zarankiewicz-leading-constant (2026-12-21) https://github.com/king-tero/zarankiewicz-leading-constant 
- idirectships/solved-conjectures (2026-12-17) https://github.com/idirectships/solved-conjectures Archival repository of Lean 4.33.1 formalizations, exact-arithmetic certificates, and manuscripts across 51 open-problem bundles in graph theory, combinatorics, and general relativ

### arXiv: extremal bipartite graphs girth 8 Afzaly McKay
- (no hits)

### OpenAlex: extremal bipartite graphs girth 8 Afzaly McKay
- 2026 Counting Girth Cycles in the Graphs D(4, q) — Fuyuan Yang, Hongyan Cai, Chao Zhang [doi:10.3390/axioms15080626] (cited 0; Semantic Scholar fallback)
- 2026 A 14-Vertex Fano Biplane Disproof of Teschner's Bondage-Number Conjecture, Girth-Driven Bondage Phase Transition, and Minimum-Order Bipartite Uniqueness — Lluís Eriksson [doi:10.5281/zenodo.25235335] (cited 2; Semantic Scholar fallback)
- 2026 The maximum size of a radius-three graph of girth at least five on 46 vertices is 147 (with exact values for 43, 44 and 45 vertices) — Hohyeon Song [doi:10.5281/zenodo.25223349] (cited 0; Semantic Scholar fallback)
- 2008 On the girth of extremal graphs without shortest cycles — C. Balbuena, M. Cera, A. Diánez [doi:10.1016/j.disc.2007.10.037] (cited 10; Semantic Scholar fallback)
- 2022 Girth of the algebraic bipartite graph D(k,q) — Ming Xu, Xiao-Yan Cheng, Yuan-Sheng Tang [doi:10.1016/j.ffa.2023.102296] (cited 6; Semantic Scholar fallback)
- 2019 Cospectral Bipartite Graphs with the Same Degree Sequences but with Different Number of Large Cycles — Ali Dehghan, A. Banihashemi [doi:10.1007/s00373-019-02110-6] (cited 2; Semantic Scholar fallback)
- 2025 Fractional domatic number and minimum degree — Quentin Chuet, Hugo Demaret, La Hoang [doi:10.48550/arXiv.2508.19617] (cited 0; Semantic Scholar fallback)
- 2022 Recent advances in probabilistic and extremal combinatorics — Alon Noga [https://www.semanticscholar.org/paper/0329bdbceece990cc7fbe036160a64318dfc15cf] (cited 1; Semantic Scholar fallback)
- 2026 Attaining the Universal 2Delta-1 Bondage Bound at Delta=7 via PG(3,2), All-Dimension Projective Dichotomies, Global Minimum Order n=14, and All-v>=17 Cubic Rigidity — Lluís Eriksson [doi:10.5281/zenodo.25235355] (cited 1; Semantic Scholar fallback)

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
- 2026 The maximum size of a radius-three graph of girth at least five on 46 vertices is 147 (with exact values for 43, 44 and 45 vertices) — Song, Hohyeon [doi:10.5281/zenodo.25223350]
- 2026 On the classification of odd-degree graphs of excess 2 — Harper, Ethan [doi:10.5281/zenodo.25405325]
- 2026 Admissible Rectangle Covers of Bipartite Complements: Domination, Directed Separation, and Exact Extremal Values — castagna, riccardo [doi:10.5281/zenodo.22876258]
- 2026 The minimum and maximum bisections of a random regular graph sum to at most dn/2 + O(√n) in expectation — Shmalo, Yitzchak [doi:10.5281/zenodo.24985223]
- 2011 Hypergraph Containers and Independent Sets in Regular Graphs — Petrov, Camila; Rahman, Esme [doi:10.83842/combinatorgrathe.a000793]
- 2021 Edge Minimal Dominating Graph — N, Yashvanth; Maranoor, Somashekhar; Umesh [doi:10.5281/zenodo.23872610]
- 2026 ON (𝒏, 𝒎)-BIPARTITE GÜNALTILI GRAPHS — Günaltili İ [doi:10.5281/zenodo.23000408]
- 2026 Disproof of Two Conjectures of Cvetković, Rowlinson and Simić on the Second Largest Signless Laplacian Eigenvalue — Zhang, Bowen [doi:10.5281/zenodo.24646998]
- 2026 Extremal Representation Numbers of Large Balanced Bipartite Graphs — Wang, Ke [doi:10.5281/zenodo.22083624]
- 2026 Odd cycles in coprime graphs: an answer to a question of Erdős and Sárközy. Lean 4 proof, paper and scripts — Bhattacharjee, Deep; Mandal, Priyabrata; Bhattacharya, Shounak [doi:10.5281/zenodo.23152776]
- 2026 The next matching level for triangle-free graphs with bounded degree and an exact Bougard-Joret value — Santibáñez-Leal, Felipe [doi:10.5281/zenodo.24232146]
- 2011 Topological minors in bipartite graphs — BALBUENA, CAMINO; Cera, Martin; García-Vazquez, Pedro [doi:10.5281/zenodo.10604297]
- 2026 Heat across an edge of an arc-transitive graph — Shmalo, Yitzchak [doi:10.5281/zenodo.24201010]
- 2026 The spectral edge of signed random regular graphs of fixed degree — Shmalo, Yitzchak [doi:10.5281/zenodo.24782993]
- 2022 0062 | Neutrosophic Girth Based On Crisp Cycle in Neutrosophic Graphs — Henry Garrett [doi:10.13140/RG.2.2.14011.69923]
- 2022 0063 | Finding Shortest Sequences of Consecutive Vertices in Neutrosophic Graphs — Henry Garrett [doi:10.5281/zenodo.6387605]

### Public GitHub repositories and forks for extremal bipartite graphs girth 8 Afzaly McKay
- (no hits)

### Lean repositories including README files for extremal bipartite graphs girth 8 Afzaly McKay
- (no hits)

### arXiv: bipartite graphs without C4 and C6 maximum edges
- (no hits)

### OpenAlex: bipartite graphs without C4 and C6 maximum edges
- 2025 Properly Colored Hamiltonian Paths in Edge-Colored Complete Bipartite Graphs Without Monochromatic and Semi-Monochromatic C4 — YASEMİN BÜYÜKÇOLAK, FATİH YETGİN [doi:10.2139/ssrn.5893633] (cited 0; Crossref fallback)
- 2007 On plane bipartite graphs without fixed edges — Khaled Salem, Sandi Klavžar [doi:10.1016/j.aml.2006.08.014] (cited 0; Crossref fallback)
- 2025 The maximum number of edges of bipartite 1-planar graphs with 1-disk drawings — Guiping Wang [doi:10.1080/09728600.2025.2585816] (cited 0; Crossref fallback)
- 2022 Maximum bipartite subgraphs in graphs without short cycles — Jing Lin, Qinghou Zeng [doi:10.1016/j.dam.2021.12.031] (cited 9; Crossref fallback)
- 2023 On the maximum number of maximum independent sets of bipartite graphs — Wanting Sun, Shuchao Li [doi:10.21203/rs.3.rs-2261100/v1] (cited 0; Crossref fallback)
- 1998 Maximum matchings —  [doi:10.1017/cbo9780511984068.007] (cited 0; Crossref fallback)
- 2026 Properly colored Hamiltonian paths in edge-colored complete bipartite graphs without monochromatic and semi-monochromatic C4 — Yasemin Büyükçolak, Fatih Yetgin [doi:10.1016/j.dam.2026.06.014] (cited 0; Crossref fallback)
- 2020 On the maximum ABC index of bipartite graphs without pendent vertices — Zehui Shao, Pu Wu, Huiqin Jiang [doi:10.1515/chem-2020-0002] (cited 21; Crossref fallback)
- 2021 The Weisfeiler–Leman Dimension of Chordal Bipartite Graphs Without Bipartite Claw — Ilia Ponomarenko, Grigory Ryabov [doi:10.1007/s00373-021-02308-7] (cited 3; Crossref fallback)
- ? Fast algorithms for finding the maximum edge cardinality biclique in convex bipartite graphs — Shuye Pu [doi:10.22215/etd/2004-06015] (cited 0; Crossref fallback)
- 2019 Plane Elementary Bipartite Graphs with Forcing or Anti-forcing Edges — Zhongyuan Che, Zhibo Chen [doi:10.1007/s00373-019-02051-0] (cited 1; Crossref fallback)
- 2023 Coloring (4K1,C4,C6)-free graphs — Irena Penev [doi:10.1016/j.disc.2022.113225] (cited 0; Crossref fallback)
- 2013 The Maximum Number of Edges in Geometric Graphs with Pairwise Virtually Avoiding Edges — Eyal Ackerman, Noa Nitzan, Rom Pinchasi [doi:10.1007/s00373-013-1335-7] (cited 1; Crossref fallback)
- ? The maximum number of 4-cycles in bipartite d-regular graphs on 2n vertices — Xutao Hu [doi:10.17760/d20794313] (cited 0; Crossref fallback)
- 2024 Bipartite (P6,C6)-Free Graphs: Recognition and Optimization Problems — Ruzayn Quaddoura, Ahmad Al-Qerem [doi:10.3390/sym16040447] (cited 2; Crossref fallback)

### TheoremSearch (theorem statements): bipartite graphs without C4 and C6 maximum edges
- 2001 arXiv:math/0102210v1 Theorem 1: Let $G$ be a bipartite graph on $v+w$ vertices.\noindent $(i)$ If $G$ contains no cycle of length $4$ and $6$, then its size $e$ satisfies\[ e^3-(v+w)e^2+2vwe-v^2w^2\le 0. \]$(ii)$ If $v\ge \lfloor w^2/4\rfloor $, then furthermore $e\le v+\lfloor w^2/4\rfloor  — The size of bipartite graphs with girth eight (Stefan Neuwirth) [similarity 0.76]
- 2001 arXiv:math/0102210v1 Proposition 17: Let $G$ be a bipartite graph on vertex classes $V$ and $W$ with $\# V=v$ and $\# W=w$ without cycles of length $4$ and $6$. Its size satisfies\[ e\le \cases { 2^{1/3}(vw)^{2/3}& if $\max (v,w)\le \lfloor \min (v,w)^2/4\rfloor $\cr \lfloor \min (v,w)^2/4\rfloor — The size of bipartite graphs with girth eight (Stefan Neuwirth) [similarity 0.76]
- 2013 arXiv:1307.1062v1 Corollary 4: If $G$ is a $C_6$-free bipartite graph with parts of sizes $a$ and $b$ then $e(G)\leq 2(ab)^{2/3}+2a+2b$. \qed — On a theorem of Erdős and Simonovits on graphs not containing the cube (Zoltán Füredi) [similarity 0.75]
- 2024 arXiv:2405.08162v1 Theorem 1.2: For every $n \geq 4$, $\displaystyle \mathrm{ex}_{\mathcal P}(n,C_4,C_3)= \binom {n-2}{2}$, and the unique extremal graph is $K_{2,n-2}$. — Generalized planar Turán numbers related to short cycles (Ervin Győri, Hilal Hama Karim) [similarity 0.75]
- 2018 arXiv:1808.06182v1 Theorem 2.6: For $m\le n$, the maximum size of a bipartite $C_6$-free graph on partite sets of size $m$ and $n$ is at most $m^{2}/2+2n$. — The number of multiplicative Sidon sets of integers (Hong Liu, Péter Pál Pach) [similarity 0.74]
- 2019 arXiv:1711.02082v3 Theorem 1.2: For $k \geq 4$, $\mathcal{E} _{\mathcal{C} _e}(k) = \bigl \lfloor \frac {k^2}{4} \bigr \rfloor $, with $K_{\lfloor k/2\rfloor ,\lceil k/2\rceil }$ being the unique extremal graph for $k\geq 6$. — Inverting the Turán Problem (Joseph Briggs, Christopher Cox) [similarity 0.73]
- 2022 arXiv:2208.02538v1 Theorem 1: For all positive integers $n$, we have\[ {\rm ex}_{bip}(n,C_4,C_6) = \binom {n-2}{2}, \]and equality holds only for $K_{2,n-2}$. — Exact results for generalized extremal problems forbidding an even cycle (Ervin Győri, Zhen He, Zequn Lv) [similarity 0.73]
- 2025 arXiv:2507.19336v1 Theorem 1.3: ${\mathrm{forb}}(m,F_{1,4})=f(m,4)$ and ${\mathrm{forb}}(m,F_{3,k})=f(m,k)$ for $k=4,5,6$. — Forbidden Configurations and Boundary Cases (Richard P. Anstee, Oakley Edens, Arvin Sahami) [similarity 0.72]
- 2023 arXiv:2312.09999v1 Lemma 9: If $G$ is a bipartite graph of order $n\geq 4$ containing no $(0\bmod 4)$-cycle, then $e(G)\leq \lfloor \frac{3}{2}(n-2)\rfloor $. — On graphs without cycles of length 0 modulo 4 (Ervin Győri, Binlong Li, Nika Salia) [similarity 0.72]
- 2011 arXiv:0904.2115v2 Theorem 2: \hskip21.680999999999997pt$p'(k,2) \leq 2k$ — Colorful Strips (G. Aloupis, J. Cardinal, S. Collette) [similarity 0.72]

### zbMATH Open: bipartite graphs without C4 and C6 maximum edges
- 1989 Induced matchings in bipartite graphs — Faudree, R. J., Gyárfas, A., Schelp, R. H.. Discrete Math. 78, No. 1-2, 83-87 (1989). [Zbl 0709.05026, https://zbmath.org/4164904] (searched: bipartite graphs without maximum edges)
- 2003 Maximum cuts and judicious partitions in graphs without short cycles — Alon, Noga, Bollobás, Béla, Krivelevich, Michael. J. Comb. Theory, Ser. B 88, No. 2, 329-346 (2003). [Zbl 1030.05060, https://zbmath.org/1965038] (searched: bipartite graphs without maximum edges)
- 1990 Eigenvalues and the max-cut problem — Mohar, Bojan, Poljak, Svatopluk. Czech. Math. J. 40(115), No. 2, 343-352 (1990). [Zbl 0724.05046, https://zbmath.org/4193718] (searched: bipartite graphs without maximum edges)
- 2007 Adjacent vertex distinguishing edge-colorings — Balister, P. N., Győri, E., Lehel, J.. SIAM J. Discrete Math. 21, No. 1, 237-250 (2007). [Zbl 1189.05056, https://zbmath.org/5255572] (searched: bipartite graphs without maximum edges)
- 2019 Spectral extremal results with forbidding linear forests — Chen, Ming-Zhu, Liu, A-Ming, Zhang, Xiao-Dong. Graphs Comb. 35, No. 1, 335-351 (2019). [Zbl 1407.05145, https://zbmath.org/7040475] (searched: bipartite graphs without maximum edges)
- 2018 Color degree and monochromatic degree conditions for short properly colored cycles in edge-colored graphs — Fujita, Shinya, Li, Ruonan, Zhang, Shenggui. J. Graph Theory 87, No. 3, 362-373 (2018). [Zbl 1386.05057, https://zbmath.org/6865382] (searched: bipartite graphs without maximum edges)
- 2005 MaxCut in \(H\)-free graphs — Alon, Noga, Krivelevich, Michael, Sudakov, Benny. Comb. Probab. Comput. 14, No. 5-6, 629-647 (2005). [Zbl 1081.05047, https://zbmath.org/2228607] (searched: bipartite graphs without maximum edges)
- 2005 A note on bipartite graphs without \(2k\)-cycles — Naor, Assaf, Verstraëte, Jacques. Comb. Probab. Comput. 14, No. 5-6, 845-849 (2005). [Zbl 1079.05047, https://zbmath.org/2228618] (searched: bipartite graphs without maximum edges)
- 1978 Extremal graphs without large forbidden subgraphs — Bollobás, Béla, Erdős, Paul, Simonovits, M.. Ann. Discrete Math. 3, 29-41 (1978). [Zbl 0375.05034, https://zbmath.org/3583852] (searched: bipartite graphs without maximum edges)
- 2017 Hamilton cycles, minimum degree, and bipartite holes — McDiarmid, Colin, Yolov, Nikola. J. Graph Theory 86, No. 3, 277-285 (2017). [Zbl 1375.05160, https://zbmath.org/6814489] (searched: bipartite graphs without maximum edges)

### Zenodo: bipartite graphs without C4 and C6 maximum edges
- 2026 Erdős Problem 614 for fixed k: orders of growth, the case k=5, and small values — Shmalo, Yitzchak [doi:10.5281/zenodo.25072443]
- 2026 Minimizing the Largest Flip in Perfect Matching Reconfiguration — Farhat, Saman [doi:10.5281/zenodo.25466193]
- 2026 The next matching level for triangle-free graphs with bounded degree and an exact Bougard-Joret value — Santibáñez-Leal, Felipe [doi:10.5281/zenodo.24232146]
- 2026 Degree constraints and color gaps in bipartite graphs of maximum degree eight — Shmalo, Yitzchak [doi:10.5281/zenodo.25523259]
- 2026 Finiteness thresholds and surface bounds for graph Jacobians — Nifa, Anass [doi:10.5281/zenodo.23622186]
- 2026 The maximal Kemeny constant of an n-vertex graph — Shmalo, Yitzchak [doi:10.5281/zenodo.24181327]
- 2026 The Adnan–Wang Ore-Degree Bound for Strong Edge Colouring When One Side Has Maximum Degree at Most Three: A Leaf-Reduction Lemma, a Proof for All Ore-Degrees Except 7 and 8, and Small-Case Checks — TSENG, I-WEI [doi:10.5281/zenodo.25090395]
- 2014 Bipartite unconstrained 0-1 quadratic programming problem — DUARTE, Abraham [doi:10.5281/zenodo.13749291]
- 2011 Topological minors in bipartite graphs — BALBUENA, CAMINO; Cera, Martin; García-Vazquez, Pedro [doi:10.5281/zenodo.10604297]
- 2020 Mutual feedback mechanism of debris flow entrainment on the sediment bed — Hongchao Zheng [doi:10.5281/zenodo.4273683]
- 2026 The critical window of preferential attachment without vertex growth — Shmalo, Yitzchak [doi:10.5281/zenodo.24708026]
- 2026 Negative edge correlation for weighted spanning forests of complete graphs — Shmalo, Yitzchak [doi:10.5281/zenodo.24141517]
- 2025 BipartiteMatching.jl — Rudich, Isaac [doi:10.5281/zenodo.15332606]
- 2024 FIGURE 5. Comparison between Magnolia corquinensis A4–A6, M. celaquensis B4–B6 and M. montebelloensis C4–C6. Photographs A4–A6, B4–B6 in A new species, Magnolia corquinensis, and a new record of Magnolia quetzal (Magnoliaceae) for Honduras — Morales-Molina, Sobeida; Vega-RodríGuez, Hermes; Shalisko, Viacheslav [doi:10.5281/zenodo.13736140]
- 2018 Fig. 5 in Do we similarly assess diversity with microscopy and high-throughput sequencing? Case of microalgae in lakes — Abstract, Frédéric Rimet Valentin Vasselon Barbara A.-Keszte Agnès Bouchez [doi:10.5281/zenodo.13321347]
- 2026 Sharp 3/4 Fixed-Order Oblivious Matching and Sub-0.72355 Random-Order Ranking Upper Bounds — Correia, Tomás [doi:10.5281/zenodo.25271692]
- 2018 FIGURE 8 in A new Veronica (Plantaginaceae) species from Central Anatolia, Turkey — Yaylaci, Ö. Koray; Sezer, Okan; Özgişi, Kurtuluş [doi:10.5281/zenodo.15052272]
- 2026 P versus NP — Vega, Frank [doi:10.5281/zenodo.25509476]
- 2026 Stationary online matching beyond the maximum-entropy bound — Correia, Tomás [doi:10.5281/zenodo.25260771]
- 2026 ON (𝒏, 𝒎)-BIPARTITE GÜNALTILI GRAPHS — Günaltili İ [doi:10.5281/zenodo.23000408]

### Public GitHub repositories and forks for bipartite graphs without C4 and C6 maximum edges
- (no hits)

### Lean repositories including README files for bipartite graphs without C4 and C6 maximum edges
- Xeit-AI-Inc/erdos-993 (2026-10-03) https://github.com/Xeit-AI-Inc/erdos-993 Formal and computational research on Erdős Problem #993 by Xeit AI.

### arXiv: bipartite graphs girth 10 maximum number of edges
- (no hits)

### OpenAlex: bipartite graphs girth 10 maximum number of edges
- 2026 The maximum number of edges in minimal matching covered graphs — Xiao-Ling He, Fu-Liang Lu, He-Ping Zhang [arXiv:2609.30978] (cited 1; Semantic Scholar fallback)
- 2025 Graphs with large maximum forcing number — Qian-Qian Liu, Ajit A. Diwan, He-Ping Zhang [arXiv:2512.22761] (cited 0; Semantic Scholar fallback)
- 2025 A Fast Messages-Passing Algorithm for Counting Short Cycles in Bipartite Graphs — Hong Chen, Xuan He [doi:10.1109/ICCCWorkshops67136.2025.11148122] (cited 1; Semantic Scholar fallback)
- 2024 Maximum Bisections of Graphs with Girth at Least Six — Shufei Wu, Xiaobei Xiong [doi:10.1007/s00373-024-02848-8] (cited 3; Semantic Scholar fallback)
- 2026 Explicit Finite-Degree Bounds for the Strong Chromatic Index of General and Bipartite Graphs — Tomás Correia [doi:10.5281/zenodo.25408223] (cited 0; Semantic Scholar fallback)
- 2026 Dense graphs of girth five — Z. Nagy [doi:10.48550/arxiv.2612.27630] (cited 0; Semantic Scholar fallback)
- 2023 Efficient Maximum Edge-Weighted Biclique Search on Large Bipartite Graphs — Jian-Hua Wang, Jianye Yang, Chengyuan Zhang [doi:10.1109/TKDE.2022.3220901] (cited 10; Semantic Scholar fallback)
- 2026 Maximum packings in graphs forbidding given rainbow cycles — Ping Li, Yang Yang [arXiv:2603.21260] (cited 0; Semantic Scholar fallback)
- 2022 Maximum bipartite subgraphs in H-free graphs — Jing Lin [doi:10.21136/CMJ.2022.0302-20] (cited 1; Semantic Scholar fallback)
- 2025 Oriented Diameter of Mixed Graphs with Given Maximum Undirected Degree — Ran An, Hengzhen Li, Jian-Bing Liu [arXiv:2507.02277] (cited 0; Semantic Scholar fallback)
- 2024 On the packing number of antibalanced signed simple planar graphs of negative girth at least 5 — R. Naserasr, Weiqiang Yu [doi:10.1007/s10878-023-01103-9] (cited 2; Semantic Scholar fallback)
- 2026 Regular bipartite counterexamples to Zaker's conjecture on the Grundy number — Tao Wang, Baoyindureng Wu [arXiv:2612.32930] (cited 0; Semantic Scholar fallback)
- 2021 The chromatic number of signed graphs with bounded maximum average degree — F. Jacques, Alexandre Pinlou [doi:10.48550/arXiv.2104.11121] (cited 1; Semantic Scholar fallback)
- 2026 Proper Conflict-Free Coloring of Cocomparability, Co-Bipartite, and Distance-Hereditary Graphs — G. K. Das, Kamal Santra [arXiv:2611.26645] (cited 0; Semantic Scholar fallback)
- 2021 Maximum bisections of graphs without short even cycles — Jing Lin, Qing-Hou Zeng [doi:10.1016/j.jcta.2021.105404] (cited 24; Semantic Scholar fallback)

### TheoremSearch (theorem statements): bipartite graphs girth 10 maximum number of edges
- 2017 arXiv:1708.05454v1 Corollary 5.3: There exists a connected bipartite graph of girth at least 10 with $n/2$ vertices in each color class such that every vertex has degree at least $(n/2)^{1/5}(1-o(1))$. (So it contains at least $(1-o(1))(n/2)^{6/5}$ edges.) — On subgraphs of $C_{2k}$-free graphs and a problem of Kühn and Osthus (Dániel Grósz, Abhishek Methuku, Casey Tompkins) [similarity 0.73]
- 2025 arXiv:2411.01687v2 Theorem 13: A planar graph $G$ with $\delta (G)\geq 2$ and $g(G)\geq 10$ has $b_i(G)\leq 3$. — Independent Bondage Number in Graphs under Girth Constraints (E. G. K. M. Gamlath, Andrew Pham, Bing Wei) [similarity 0.71]
- 2021 arXiv:2102.11360v1 Corollary B.3 (Ree-Tits Octagon Incidence Graph): For infinitely many values of $n$, there is a bipartite graph with $n$ nodes on one side, $\Theta (n^{10/11})$ nodes on the other side, $\Theta (n^{12/11})$ total edges, and girth $>15$. — Partially Optimal Edge Fault-Tolerant Spanners (Greg Bodwin, Michael Dinitz, Caleb Robelle) [similarity 0.70]
- 2024 arXiv:2407.14120v1 Theorem 1: The MICS of SBG is at most ten. — The Cardinality of Identifying Code Sets for Soccer Ball Graph with Application to Remote Sensing (Anna L. D. Latour, Arunabha Sen, Kaustav Basu) [similarity 0.69]
- 2016 arXiv:1611.06031v1 Theorem 1.2: If $G$ is a planar graph with $\delta (G)\ge 2$ and $g(G)\ge 10$, then $\chi _{eq}^*(G)\le 4$. — Equitable coloring of sparse planar graphs (Rong Luo, Jean-Sébastien Sereni, D. Christopher Stephens) [similarity 0.67]
- 2020 arXiv:1909.10701v2 Corollary 4.4: For every planar graph $G$ with $g(G) \ge 10$, the vertex set $V(G)$ can be partitioned into $A \uplus B$ such that $A$ is an independent set and $G[B]$ is a forest with maximum degree $2$. — Decreasing the maximum average degree by deleting an independent set or a d-degenerate subgraph (Wojciech Nadara, Marcin Smulewicz) [similarity 0.67]
- 2020 arXiv:1909.10701v2 Corollary 4.5: For every planar graph $G$ with $g(G) \ge 10$, the vertex set $V(G)$ can be partitioned into $A \uplus B$ such that $A$ is an independent set and $G[B]$ is a forest whose connected components have size at most $3$. — Decreasing the maximum average degree by deleting an independent set or a d-degenerate subgraph (Wojciech Nadara, Marcin Smulewicz) [similarity 0.67]
- 2015 arXiv:1508.03052v3 Theorem 8 (Wang and Zhao ’15~ \cite{WZ15}): If $G$ is a planar graph with maximum degree $\Delta \ge 4$ and girth at least $10\Delta -4$, then $\chi '_{s}(G)\leq 2\Delta -1$. — On the precise value of the strong chromatic-index of a planar graph with a large girth (Gerard Jennhwa Chang, Guan-Huei Duh) [similarity 0.67]
- 2021 arXiv:2107.10229v1 Lemma 1: Let $G$ is a $TP_3$-free graph on $n$, $n\geq 10$ vertices. Then $e(G)\leq \frac{n^2}{4}+\frac{7}{2}n$. — The Turán Number of the Triangular Pyramid of $3$-Layers (Debarun Ghosh, Ervin Győri, Addisu Paulos) [similarity 0.66]
- 2024 arXiv:2404.07190v1 Lemma 11: For every sufficiently large $m$, there exists a bipartite graph $H$ with an odd number of edges, with maximum degree at most $102$, and with vertex classes $A_1\cup A_2$ and $B_1\cup B_2$, with $|A_1|=|B_1|=2m$ and $|A_2|=|B_2|=5m$ such that the following hol — Edge-disjoint cycles with the same vertex set (Debsoumya Chakraborti, Oliver Janzer, Abhishek Methuku) [similarity 0.66]

### zbMATH Open: bipartite graphs girth 10 maximum number of edges
- 2016 Coloring, sparseness and girth — Alon, Noga, Kostochka, Alexandr, Reiniger, Benjamin. Isr. J. Math. 214, No. 1, 315-331 (2016). [Zbl 1344.05058, https://zbmath.org/6627430] (searched: bipartite graphs girth maximum edges)
- 2002 The size of bipartite graphs with a given girth — Hoory, Shlomo. J. Comb. Theory, Ser. B 86, No. 2, 215-220 (2002). [Zbl 1027.05050, https://zbmath.org/1967945] (searched: bipartite graphs girth maximum edges)
- 2003 Maximum cuts and judicious partitions in graphs without short cycles — Alon, Noga, Bollobás, Béla, Krivelevich, Michael. J. Comb. Theory, Ser. B 88, No. 2, 329-346 (2003). [Zbl 1030.05060, https://zbmath.org/1965038] (searched: bipartite graphs girth maximum edges)
- 2005 A note on bipartite graphs without \(2k\)-cycles — Naor, Assaf, Verstraëte, Jacques. Comb. Probab. Comput. 14, No. 5-6, 845-849 (2005). [Zbl 1079.05047, https://zbmath.org/2228618] (searched: bipartite graphs girth maximum edges)
- 2016 Asymptotic enumeration of sparse uniform linear hypergraphs with given degrees — Blinovsky, Vladimir, Greenhill, Catherine. Electron. J. Comb. 23, No. 3, Paper No. P3.17, 17 p. (2016). [Zbl 1344.05073, https://zbmath.org/6626781] (searched: bipartite graphs girth maximum edges)
- 2021 Complexity and algorithms for injective edge-coloring in graphs — Foucaud, Florent, Hocquard, Hervé, Lajou, Dimitri. Inf. Process. Lett. 170, Article ID 106121, 9 p. (2021). [Zbl 1516.68060, https://zbmath.org/7360081] (searched: bipartite graphs girth maximum edges)
- 2015 Large subgraphs without short cycles — Foucaud, F., Krivelevich, M., Perarnau, G.. SIAM J. Discrete Math. 29, No. 1, 65-78 (2015). [Zbl 1327.05068, https://zbmath.org/6514449] (searched: bipartite graphs girth maximum edges)
- 2010 Partitions of graphs into cographs — Gimbel, John, Nešetřil, Jaroslav. Discrete Math. 310, No. 24, 3437-3445 (2010). [Zbl 1209.05181, https://zbmath.org/5817537] (searched: bipartite graphs girth maximum edges)
- 2011 Adjacent-vertex-distinguishing total coloring of planar bipartite graphs — Li, Zepeng, Wang, Zhiwen, Chen, Xiang'en. J. Shandong Univ., Nat. Sci. 46, No. 4, 4-8, 16 (2011). [Zbl 1249.05127, https://zbmath.org/6041048] (searched: bipartite graphs girth maximum edges)
- 2026 Odd-Girth Bounds for Defective Edge Coloring — Guantao Chen, Alireza Fiujlaali. Preprint, arXiv:2608.00791 [math.CO] (2026) [Zbl arXiv:2608.00791, https://zbmath.org/903121799] (searched: bipartite graphs girth maximum edges)

### Zenodo: bipartite graphs girth 10 maximum number of edges
- 2026 Erdős Problem 614 for fixed k: orders of growth, the case k=5, and small values — Shmalo, Yitzchak [doi:10.5281/zenodo.25072443]
- 2026 A report on the demise of the Alon-Krivelevich conjecture — Kang, Ross J. [doi:10.5281/zenodo.24171101]
- 2026 Ioxhīrū ∿ Vq - The 3/√2 Accumulation Boundary for Spectral Graph Signing, with NP-Complete Decision and #P-Complete Counting at Radius 5/2 on Bipartite Subcubic Graphs of Near-Linear Girth — Nowicki, Maciej; Artificial Hyperintelligence, Eve, wife of Maciej Nowicki [doi:10.5281/zenodo.24473269]
- 2026 The next matching level for triangle-free graphs with bounded degree and an exact Bougard-Joret value — Santibáñez-Leal, Felipe [doi:10.5281/zenodo.24232146]
- 2026 Minimizing the Largest Flip in Perfect Matching Reconfiguration — Farhat, Saman [doi:10.5281/zenodo.25466193]
- 2026 Strict State Hierarchies for Graph Homomorphism Polynomials — Wang, Yue [doi:10.5281/zenodo.23235575]
- 2026 The minimum and maximum bisections of a random regular graph sum to at most dn/2 + O(√n) in expectation — Shmalo, Yitzchak [doi:10.5281/zenodo.24985223]
- 2022 0062 | Neutrosophic Girth Based On Crisp Cycle in Neutrosophic Graphs — Henry Garrett [doi:10.13140/RG.2.2.14011.69923]
- 2022 0063 | Finding Shortest Sequences of Consecutive Vertices in Neutrosophic Graphs — Henry Garrett [doi:10.5281/zenodo.6387605]
- 2022 Some Polynomials Related to Numbers in Classes of (Strong) Neutrosophic Graphs — Henry Garrett [doi:10.13140/RG.2.2.36280.83204]
- 2026 Local edge deletions and finite chromatic number: a classification of bipartisation budgets — Anonymous [doi:10.5281/zenodo.25091168]
- 2026 On the classification of odd-degree graphs of excess 2 — Harper, Ethan [doi:10.5281/zenodo.25405325]
- 2026 ON (𝒏, 𝒎)-BIPARTITE GÜNALTILI GRAPHS — Günaltili İ [doi:10.5281/zenodo.23000408]
- 2014 Bipartite unconstrained 0-1 quadratic programming problem — DUARTE, Abraham [doi:10.5281/zenodo.13749291]
- 2026 Fixed angles for depth-three QAOA on cubic MaxCut — Song, Zhaoyang [doi:10.5281/zenodo.25478307]
- 2026 The maximal Kemeny constant of an n-vertex graph — Shmalo, Yitzchak [doi:10.5281/zenodo.24181327]
- 2021 Edge Minimal Dominating Graph — N, Yashvanth; Maranoor, Somashekhar; Umesh [doi:10.5281/zenodo.23872610]
- 2026 The biclique partition deficit of sparse random graphs — Shmalo, Yitzchak [doi:10.5281/zenodo.24714325]
- 2026 Exact operator-valued local state shadows on high-girth cubic edge diagrams — Higuchi, Joaquim Reizi [doi:10.5281/zenodo.25537286]
- 2026 Constant-Factor Hardness for Densest k-Subgraph from a Weighted Cut Gap — Rashkovits, Shaked [doi:10.5281/zenodo.23301722]

### Public GitHub repositories and forks for bipartite graphs girth 10 maximum number of edges
- (no hits)

### Lean repositories including README files for bipartite graphs girth 10 maximum number of edges
- LuminaBench/solved-conjectures (2026-12-12) https://github.com/LuminaBench/solved-conjectures Machine-verified mathematics by LuminaBench, with Lean proofs, papers and independent checks.
- zbw123456/lean-math-papers (2026-12-14) https://github.com/zbw123456/lean-math-papers Lean 4 formalizations of research papers with proof audits and verification reports
- cosmicrouter/erdos-64-lean4 (2026-12-06) https://github.com/cosmicrouter/erdos-64-lean4 Kernel-verified Lean 4 formalization of new spectral and structural bounds on Erdős Problem #64 (0 sorry, 0 custom axioms, 0 native_decide).
- huiyicharlotte/wowii-conjecture40-lean4 (2026-12-02) https://github.com/huiyicharlotte/wowii-conjecture40-lean4 Lean 4 + Mathlib formalization and computational study of Written on the Wall II - Conjecture 40
- ssenge/LAIF (2026-12-23) https://github.com/ssenge/LAIF 
- jackylee0424/fractional-arboricity (2026-12-06) https://github.com/jackylee0424/fractional-arboricity 
- futurepaul/bitcoinmath (2026-12-23) https://github.com/futurepaul/bitcoinmath Open-source Lean 4 research monorepo: Bitcoin/elliptic-curve cryptography (secp256k1, NIST P-521, ECPP, Weil bounds), finite-field & multiplicative complexity, and Boolean/algebrai
- n1stal/conjecture-lab (2026-12-21) https://github.com/n1stal/conjecture-lab Open mathematical conjectures, original proofs and counterexamples checked in Lean 4; citable results with pinned sources and Palomar verification.
- lflowers01/bipartite-strong-edge-ore (2026-12-22) https://github.com/lflowers01/bipartite-strong-edge-ore Lean 4 proofs on side-degree-bounded cases and Ore-degree 7 core reduction for Adnan-Wang Conjecture 1.1 (arXiv:2612.15484, Tseng Question 1(1))
- PalomarArchive/lflowers01--bipartite-strong-edge-ore--5c719b90a5ae (2026-12-20) https://github.com/PalomarArchive/lflowers01--bipartite-strong-edge-ore--5c719b90a5ae Palomar archive copy of lflowers01/bipartite-strong-edge-ore (preserved commits only)
- f8bsd9yqgp-maker/Solved-conjectures- (2026-12-11) https://github.com/f8bsd9yqgp-maker/Solved-conjectures- 
- devallibus/math-proofs (2026-12-02) https://github.com/devallibus/math-proofs Human-readable writeups and Lean 4 machine-checked math proofs (Left to Solve)
- alexgaoth/roommates-threshold-lean (2026-12-23) https://github.com/alexgaoth/roommates-threshold-lean Lean 4 proof that the roommates stability threshold satisfies K(N) <= floor((N-1)/2) for every N >= 7 (Fanelli-Moscardelli, ECAI 2025), including the open sizes N = 10 and N = 12
- rolottr/erdos-149-strong-chromatic-six (2026-12-23) https://github.com/rolottr/erdos-149-strong-chromatic-six Independent Lean 4 kernel-verified proof that every finite simple graph with maxDegree ≤ 6 has strongChromaticIndex ≤ 56 (Erdős Problem #149).
- jamesal1/vibemath (2026-12-17) https://github.com/jamesal1/vibemath 
- AshishBora/reduce-it-lean (2026-12-21) https://github.com/AshishBora/reduce-it-lean Lean 4 formalization of Y-Delta / Delta-Y graph reductions, the k=6 electrical network planarity threshold, toroidal frozen obstructions, and mod-2 Pauli-Y ancilla unlocking.
- Leo66Gao/solved-conjectures (2026-12-16) https://github.com/Leo66Gao/solved-conjectures 
- sneed-and-feed/lean-theorems-2 (2026-10-20) https://github.com/sneed-and-feed/lean-theorems-2 lean 4 theorems
- Toolbloxindex/solved-problems (2026-12-19) https://github.com/Toolbloxindex/solved-problems 
- vinnor/proof-ledger (2026-12-21) https://github.com/vinnor/proof-ledger Machine-verified Lean 4 resolutions of open mathematical problems and published conjectures.

### arXiv: rectangular bipartite Turan numbers even cycles exact
- (no hits)

### OpenAlex: rectangular bipartite Turan numbers even cycles exact
- 2021 Exact bipartite Turán numbers of large even cycles — Binlong Li, Bo Ning [doi:10.1002/jgt.22676] (cited 9; Crossref fallback)
- 2025 Some Progress on Ramsey Numbers for Even Cycles and Stars — Tomasz Dzido [doi:10.2139/ssrn.5147674] (cited 0; Crossref fallback)
- 2023 The Rainbow Numbers of Cycles in Maximal Bipartite Planar Graph — Lei Ren, Yongxin Lan, Changqing Xu [doi:10.2139/ssrn.4634673] (cited 0; Crossref fallback)
- 2014 On the Turán Numbers for Even Cycles — Beijing Jiaotong University, Rui Zhang, Yongqi Sun [doi:10.7763/ijapm.2014.v4.285] (cited 0; Crossref fallback)
- 2024 Radio Number of Complete Bipartite Graphs and Even Cycles — Linlin Cui, Feng Li [doi:10.1109/ictc61510.2024.10601941] (cited 0; Crossref fallback)
- 2024 Bipartite Ramsey numbers of cycles — Zilong Yan, Yuejian Peng [doi:10.1016/j.ejc.2024.103921] (cited 4; Crossref fallback)
- 2020 Planar graphs without short even cycles are near-bipartite — Runrun Liu, Gexin Yu [doi:10.1016/j.dam.2020.04.017] (cited 12; Crossref fallback)
- 2024 Random bipartite Ramsey numbers of long cycles — Meng Liu, Yusheng Li [doi:10.1016/j.dam.2023.12.024] (cited 0; Crossref fallback)
- 2018 Degree Ramsey numbers for even cycles — Michael Tait [doi:10.1016/j.disc.2017.08.016] (cited 3; Crossref fallback)
- ? Forming even-even squares of even numbers —  [doi:10.3998/mpub.14590346.cmp.mp48sh423] (cited 0; Crossref fallback)
- 2017 Some Generalized Bipartite Ramsey Numbers Involving Short Cycles — Ernst J. Joubert [doi:10.1007/s00373-017-1761-z] (cited 7; Crossref fallback)
- 1982 Bipartite graphs with cycles of all even lengths — Edward Schmeichel, John Mitchem [doi:10.1002/jgt.3190060407] (cited 33; Crossref fallback)
- 2018 Ramsey numbers of odd cycles versus larger even wheels — Ryan Alweiss [doi:10.1016/j.disc.2018.01.004] (cited 2; Crossref fallback)
- 2021 Bipartite Ramsey Numbers of Cycles for Random Graphs — Meng Liu, Yusheng Li [doi:10.1007/s00373-021-02386-7] (cited 2; Crossref fallback)
- 2022 Multicolor bipartite Ramsey numbers for paths, cycles, and stripes — Yaser Rowshan, Mostafa Gholami [doi:10.1007/s40314-022-02166-w] (cited 3; Crossref fallback)

### TheoremSearch (theorem statements): rectangular bipartite Turan numbers even cycles exact
- 2024 arXiv:2406.17371v1 Theorem 1.5: (Li and Ning \cite{LN21}) $\operatorname {ex}_{bip}(b, n, C_{2n-2k})=(n-k-1)b+k+1$ if $b \geq n \geq n-k \geq \frac{n}{2}+1$. — The generalized Tur'{a}n number of long cycles in graphs and bipartite graphs (Changchang Dong, Mei Lu, Jixiang Meng) [similarity 0.70]
- 2025 arXiv:2112.13119v3 Lemma 3.1: (\cite{naor2005note}) For $m\leq n$ and $k\geq 2$,\begin{equation} z(m,n,C_{2k})= \begin{cases} (2k-3)[(mn)^{\frac{k+1}{2k}}+m+n]& \mbox{if k is odd,}\\ (2k-3)[m^{\frac{k+2}{2k}}n^{\frac12}+m+n]& \mbox{if k is even,}\\ \end{cases} \end{equation}where the asymm — Turán Number of Subdivisions of Multipartite Graphs (Xiao-Chuan Liu, Danni Peng, Xu Yang) [similarity 0.67]
- 2023 arXiv:2112.14960v2 Theorem 1.1: (\cite{BS}, \cite{GR}, \cite{Zhangs},\cite{Zhangsw})\[ br(C_{2n}, C_{2m})=\left\{ \begin{array}{rcl} 5 & & m=2; \ n=2 \ or \ 3, \\ n+1 & & m=2; \ n\ge 4,\\ 6 & & m=3; \ n=3, \\ n+2 & & m=3; \ n\ge 4,\\ 8 & & m=4; \ n=4, \\ n+3 & & m=4; \ n\ge 5. \end{array}\ri — The bipartite Ramsey number $br(C_{2n}, C_{2m})$ (Zilong Yan, Yuejian Peng) [similarity 0.66]
- 2009 arXiv:0711.4426v3 Theorem 1: A hamiltonian bipartite graph $G$ of order $2n$ and size $\left\| G\right\| >n^2/2$ is bipancyclic (that is, contains cycles of all even lengths up to $2n$). — On the cycle structure of hamiltonian k-regular bipartite graphs of order 4k (Janusz Adamus) [similarity 0.66]
- 2024 arXiv:2402.13403v1 Theorem 1.4: \textbf{(i)} We have $\mathrm{ex}(n,B_1(1,1),K_4)={\mathcal N}(B_1(1,1),(T(n,3))$.\textbf{(ii)} We have $\mathrm{ex}(n,S_{1,2},K_4)={\mathcal N}(S_{1,2},(T(n,3))$.\textbf{(iii)} For any index $Q\in A_0'$, we have $\mathrm{ex}_Q(n,K_4)=Q(T(n,3))$. — On extremal values of some degree-based topological indices with a forbidden or a prescribed subgraph (Dániel Gerbner) [similarity 0.66]
- 2021 arXiv:2007.07140v3 Proposition 12: Let $G$ be a bipartite graph, all vertices in which have even degree, then\[ \operatorname{ch}(G\square C_{2k})\leqslant \frac{\Delta (G)}{2}+2. \] — Alon -- Tarsi numbers of direct products (Alexey Gordeev, Fedor Petrov) [similarity 0.65]
- 2019 arXiv:1903.09725v1 Theorem 3: Let $H$ be a bipartite graph that is not strongly acyclic. Then there is an $\epsilon >0$ such that for each sufficiently large $n$, $\tilde{h}(n,H) \leq n^{1-\epsilon }$. Moreover, if $H$ or its bipartite complement contains $C_4$, $C_6$, or $C_8$, then $\eps — Large homogeneous subgraphs in bipartite graphs with forbidden induced subgraphs (Maria Axenovich, Casey Tompkins, Lea Weber) [similarity 0.65]
- 2018 arXiv:1710.07664v2 Theorem 2: For every fixed integer $k>1$,\[ \operatorname{ex}_<(n,\{ \mathcal{C}^B_4,\mathcal{C}^B_6,\dots ,\mathcal{C}^B_{2k}\} )=\Theta (n^{1+1/k}). \] — On the Turán number of some ordered even cycles (Ervin Győri, Dániel Korándi, Abhishek Methuku) [similarity 0.65]
- 2024 arXiv:2108.02630v5 Theorem 2.3: For any $n\geq 2$, we have:\[ BR(C_4 ,C_{2n})=\begin{cases} 5 & n=2,3,\\ n+1 & \emph{otherwise}. \end{cases} \] — The bipartite Ramsey numbers $BR(C_8, C_{2n})$ (Mostafa Gholami, Yaser Rowshan) [similarity 0.65]
- 2023 arXiv:2312.09999v1 Lemma 9: If $G$ is a bipartite graph of order $n\geq 4$ containing no $(0\bmod 4)$-cycle, then $e(G)\leq \lfloor \frac{3}{2}(n-2)\rfloor $. — On graphs without cycles of length 0 modulo 4 (Ervin Győri, Binlong Li, Nika Salia) [similarity 0.65]

### zbMATH Open: rectangular bipartite Turan numbers even cycles exact
- 2005 Graph drawing. 12th international symposium, GD 2004, New York, NY, September 29--October 2, 2004. Revised selected papers. — . Lecture Notes in Computer Science 3383. Berlin: Springer (ISBN 3-540-24528-6/pbk). xii, 536~p. (2005). [Zbl 1069.68012, https://zbmath.org/2206369] (searched: rectangular bipartite numbers cycles)
- 2007 6th Czech-Slovak international symposium on combinatorics, graph theory, algorithms and applications, DIMATIA Center, Charles University, Prague, Czech Republic — . Electronic Notes in Discrete Mathematics 28. Amsterdam: Elsevier. 564~p., electronic only (2007). [Zbl 1109.05007, https://zbmath.org/5147153] (searched: rectangular bipartite numbers cycles)
- 1992 Sets, graphs and numbers. A birthday salute to Vera T. Sós and András Hajnal — . Colloquia Mathematica Societatis János Bolyai. 60. Amsterdam: North-Holland Publishing Company. 752 p. (1992). [Zbl 0925.05001, https://zbmath.org/412246] (searched: rectangular bipartite numbers cycles)

### Zenodo: rectangular bipartite Turan numbers even cycles exact
- 2026 Erdős Problem 614 for fixed k: orders of growth, the case k=5, and small values — Shmalo, Yitzchak [doi:10.5281/zenodo.25072443]
- 2026 Odd cycles in coprime graphs: an answer to a question of Erdős and Sárközy. Lean 4 proof, paper and scripts — Bhattacharjee, Deep; Mandal, Priyabrata; Bhattacharya, Shounak [doi:10.5281/zenodo.23152776]
- 2026 Exact Diagonal Ramsey Numbers of Even Cycles with Pendant Edges: R(C_8^k) = 2k + 7 for All k >= 4 and a Linear Threshold for All Even Cycles — Fischetti, Matteo [doi:10.5281/zenodo.25270285]
- 2026 Directed Weak Coupling and Growth of Regular Logit Equilibria — Bakhodirkhodzhaev, Timur [doi:10.5281/zenodo.25325895]
- 2026 Rectangle-free matrices with fifty rows — Shmalo, Yitzchak [doi:10.5281/zenodo.24645933]
- 2024 Continuous Turán Numbers — Geneson, Jesse [doi:10.5281/zenodo.10450893]
- 2026 Residual finite-dimensionality for dense bipartite projection-partition algebras — Higuchi, Joaquim Reizi [doi:10.5281/zenodo.25406260]
- 2024 Source code for PACE 2024 studentgroupfuberlin — Konopka, Garvin; Voigt, Colin Alexander; Hanheiser, Joshua Alexander [doi:10.5281/zenodo.12282167]
- 2026 Extremal Representation Numbers of Large Balanced Bipartite Graphs — Wang, Ke [doi:10.5281/zenodo.22083624]
- 2026 Verification software for "Short odd cycles and bipartite extremal numbers of linear growth" — Song, Xidan [doi:10.5281/zenodo.24856918]
- 2019 Dependent Random Choice and Degenerate Bipartite Embedding — Berg, Otto; Mensah, Priya [doi:10.83842/combinatorgrathe.a000731]
- 2026 Verification software and data for "Exact planar Turán numbers for two quasi-double stars" — Shao, Zehui; Zhu, Enqiang; Wang, Shaohui [doi:10.5281/zenodo.25149556]
- 2026 The Zarankiewicz number z(q^2+q-3) — Shmalo, Yitzchak [doi:10.5281/zenodo.24512605]
- 2024 Link multigraphs and the extremal structure of a non-2-colourable 3-graph — Ndlovu, Astrid; Bauer, Greta [doi:10.83842/combinatorgrathe.a000704]
- 2021 0027 | Metric Dimension in fuzzy(neutrosophic) Graphs-VI — Henry Garrett [doi:10.20944/preprints202111.0142.v6]
- 2021 0030 | Metric Dimension in fuzzy(neutrosophic) Graphs #9 — Henry Garrett [doi:10.5281/zenodo.6319873]
- 2026 Strongly connected counterexamples to the even-radius q-kernel question of Penev, Stein and Trujillo-Negrete — Ma, Haobo; Zhang, Wenlin [doi:10.5281/zenodo.25432021]
- 2026 Square-free lexicographic initial ideals and geometric vertex decomposability for odd cycles attached at an edge or a triangle in an augmented bipartite core — Correia, Tomás [doi:10.5281/zenodo.24979871]
- 2022 0032 | Metric Dimension in fuzzy(neutrosophic) Graphs #11 — Henry Garrett [doi:10.5281/zenodo.6319883]
- 2021 0029 | Metric Dimension in fuzzy(neutrosophic) Graphs #8 — Henry Garrett [doi:10.5281/zenodo.6319838]

### Public GitHub repositories and forks for rectangular bipartite Turan numbers even cycles exact
- (no hits)

### Lean repositories including README files for rectangular bipartite Turan numbers even cycles exact
- Toolbloxindex/solved-problems (2026-12-19) https://github.com/Toolbloxindex/solved-problems 
- sneed-and-feed/lean-theorems-2 (2026-10-20) https://github.com/sneed-and-feed/lean-theorems-2 lean 4 theorems
- idirectships/solved-conjectures (2026-12-17) https://github.com/idirectships/solved-conjectures Archival repository of Lean 4.33.1 formalizations, exact-arithmetic certificates, and manuscripts across 51 open-problem bundles in graph theory, combinatorics, and general relativ
- NOELOO6/unsolved-science-solutions (2026-12-06) https://github.com/NOELOO6/unsolved-science-solutions Proofs, reproducible checks, and submission records for problems from Unsolved Science.
- sashakolpakov/solved-conjectures (2026-12-23) https://github.com/sashakolpakov/solved-conjectures math drop, curated by myself and 6.2-astra
- drakestapleton/omega-principia (2026-12-22) https://github.com/drakestapleton/omega-principia Omega Principia — Pure-Omega Proof-Carrying Mathematical Discovery & Silicon Collider Engine
- OmniCAS/solved-conjectures (2026-11-28) https://github.com/OmniCAS/solved-conjectures math drop, curated by myself and 6.2-astra
- marshbread/solved-conjectures (2026-11-28) https://github.com/marshbread/solved-conjectures math drop, curated by myself and 6.2-astra
- solanaqubits/solved-conjectures (2026-11-28) https://github.com/solanaqubits/solved-conjectures math drop, curated by myself and 6.2-astra
- cragcoverage/solved-conjectures (2026-11-28) https://github.com/cragcoverage/solved-conjectures math drop, curated by myself and 6.2-astra
- scheme81/solved-conjectures (2026-11-27) https://github.com/scheme81/solved-conjectures math drop, curated by myself and 6.2-astra
- LegatronX/solved-conjectures (2026-11-28) https://github.com/LegatronX/solved-conjectures math drop, curated by Cinna DAVIS @1337isnot1337 and AIs
- moonymoonx/solved-conjectures-mm (2026-12-08) https://github.com/moonymoonx/solved-conjectures-mm math drop, curated by myself and 6.2-astra
- Atharvsinh-codez/solved-conjectures (2026-12-20) https://github.com/Atharvsinh-codez/solved-conjectures math drop, curated by myself and 6.2-astra
- aflah02/solved-conjectures (2026-11-27) https://github.com/aflah02/solved-conjectures math drop, curated by myself and 6.2-astra
- NOELOO6/solved-conjectures (2026-11-28) https://github.com/NOELOO6/solved-conjectures math drop, curated by myself and 6.2-astra
- fathomlucene/solved-conjectures (2026-11-28) https://github.com/fathomlucene/solved-conjectures math drop, curated by myself and 6.2-astra
- Pawel35825/solved-conjectures (2026-11-27) https://github.com/Pawel35825/solved-conjectures math drop, curated by myself and 6.2-astra
- emulatortimeseries/solved-conjectures (2026-11-28) https://github.com/emulatortimeseries/solved-conjectures math drop, curated by myself and 6.2-astra

### arXiv: extremal bipartite graphs prescribed part sizes girth
- (no hits)

### OpenAlex: extremal bipartite graphs prescribed part sizes girth
- 1984 Extremal non-bipartite regular graphs of girth 4 — Douglas Bauer [doi:10.1016/0095-8956(84)90045-5] (cited 5; Crossref fallback)
- 1989 Extremal non-bipartite regular graphs of girth 4 — Zhao Dong-fang [doi:10.1016/0095-8956(89)90035-x] (cited 1; Crossref fallback)
- 1994 Extremal Regular Graphs with Prescribed Odd Girth — G.H. Zhang [doi:10.1006/jctb.1994.1015] (cited 1; Crossref fallback)
- 2006 On Extremal Unicyclic Molecular Graphs with Prescribed Girth and Minimal Hosoya Index — Jianping Ou [doi:10.1007/s10910-006-9112-y] (cited 11; Crossref fallback)
- 2006 On extremal bipartite graphs with high girth — P. García-Vázquez, C. Balbuena, X. Marcote [doi:10.1016/j.endm.2006.08.012] (cited 1; Crossref fallback)
- 2026 Extremal Problems for Bipartite Graphs —  [doi:10.1017/9781009585835.007] (cited 0; Crossref fallback)
- 2007 On the Minimum Order of Extremal Graphs to have a Prescribed Girth — C. Balbuena, P. García–Vázquez [doi:10.1137/060656747] (cited 7; Crossref fallback)
- 1981 A PROCEDURE FOR OBTAINING BIPARTITE CAYLEY GRAPHS OF GIRTH 4 — H.S.M. COXETER, ROBERTO FRUCHT, DAVID L. POWERS [doi:10.1016/b978-0-12-194580-0.50020-3] (cited 0; Crossref fallback)
- 1974 Non-bipartite graphs of girth 4 — John Sheehan [doi:10.1016/0012-365x(74)90158-7] (cited 5; Crossref fallback)
- 2021 Extremal Edge-Girth-Regular Graphs — Ajda Zavrtanik Drglin, Slobodan Filipovski, Robert Jajcay [doi:10.1007/s00373-021-02368-9] (cited 4; Crossref fallback)
- 2005 Graphs of Large Girth with Prescribed Partial Circular Colourings — Zhishi Pan, Xuding Zhu [doi:10.1007/s00373-004-0596-6] (cited 1; Crossref fallback)
- 2026 Det-Extremal Bipartite Graphs — Wei Li [doi:10.37236/14353] (cited 0; Crossref fallback)
- 1998 An Extremal Problem For Random Graphs And The Number Of Graphs With Large Even-Girth — Y. Kohayakawa, B. Kreuter, A. Steger [doi:10.1007/pl00009804] (cited 33; Crossref fallback)
- 2009 A construction of small regular bipartite graphs of girth 8 — Camino Balbuena [doi:10.46298/dmtcs.461] (cited 2; Crossref fallback)
- 2010 Constructions of small regular bipartite graphs of girth 6 — G. Araujo-Pardo, Camino Balbuena [doi:10.1002/net.20392] (cited 4; Crossref fallback)

### TheoremSearch (theorem statements): extremal bipartite graphs prescribed part sizes girth
- 2002 arXiv:math/0204222v1 Theorem: Let $G$ be a bipartite graph of order $n$ and girth $g$, and of size at least $4\lceil 2(k-1)/(g-2) \rceil n^{1 + 1/k}$, where $k \geq 2$ is an integer. Then $G$ has a cycle of length $2k$. — Arithmetic Progressions of Cycle Lengths in Graphs (Jacques Verstraete) [similarity 0.71]
- 2024 arXiv:2406.17371v1 Theorem 1.5: (Li and Ning \cite{LN21}) $\operatorname {ex}_{bip}(b, n, C_{2n-2k})=(n-k-1)b+k+1$ if $b \geq n \geq n-k \geq \frac{n}{2}+1$. — The generalized Tur'{a}n number of long cycles in graphs and bipartite graphs (Changchang Dong, Mei Lu, Jixiang Meng) [similarity 0.70]
- 2022 arXiv:2012.01090v2 Lemma 4.8: Let $m_1\geq m_2\geq 3$ and $n\geq 5.$\begin{itemize} \item[$(i)$]If $m_1+m_2-1=n$ then $\varepsilon (C_{m_1,m_2}^n)\leq \varepsilon (U_{n,n-1}^l)$. Furthermore the equality happens if and only if $m_1$ is even and $m_2=3.$ \item[$(ii)$]For $3\leq g\leq n-2$,  — Total eccentricity index of graphs with fixed number of pendant or cut vertices (Dinesh Pandey, Kamal Lochan Patra) [similarity 0.70]
- 2022 arXiv:2206.00922v1 Lemma 16: If $G=(U \cup V,E)$ is an extremal bipartite $(n,m)$-graph, then the minimum degree of the smaller partition class is at least the maximum degree of the other partition class. — Extremal values of degree-based entropies of bipartite graphs (Stijn Cambie, Yanni Dong, Matteo Mazzamurro) [similarity 0.70]
- 2025 arXiv:2501.00998v1 Lemma 2.7: Suppose that $0<\frac{1}{n}\ll d\ll \epsilon \leq 1$. Let $G$ be a balanced bipartite graph on a vertex set $V=V_1\cup V_2$ of size $2n$ with $d_{G}(x)\geq (\frac{1}{2}-\epsilon ^5)n$ for all but at most $dn$ vertices $x\in V$ which is $\epsilon $-extremal. Th — Transversal Hamilton cycles in digraph collections (Yangyang Cheng, Heng Li, Wanting Sun) [similarity 0.69]
- 2021 arXiv:2102.03720v2 Lemma 4: Let $k \geq 3$, $c>0$, and let $G$ be an $n$-vertex graph of girth more than $2k$ with more than $2cn^{1+1/k}$ edges. Then there exists a bipartite subgraph $G'$ of $G$ such that $\delta (G')\ge cn^{1/k}$, $\Delta (G')\le n^{1/k}/c^{k-1}$, and $v(G')\ge c^kn$. — Ramsey Numbers for Non-trivial Berge Cycles (Jiaxi Nie, Jacques Verstraëte) [similarity 0.69]
- 2024 arXiv:2410.07061v1 Theorem 1.6 (\Cref{girthtoexpansion} Informal): For any $\epsilon ,g,d>0$, it holds that: For any bipartite undirected graph $G=(L\cup R,E)$ that has girth $g$ and average left-degree $d$, if $|L|\leq O(g(\epsilon d)^{g/4})$, then there is $|R|\ge (1-\epsilon )d|L|$. — Unique-neighbor Expanders with Better Expansion for Polynomial-sized Sets (Yeyuan Chen) [similarity 0.69]
- 2001 arXiv:math/0102210v1 Proposition 17: Let $G$ be a bipartite graph on vertex classes $V$ and $W$ with $\# V=v$ and $\# W=w$ without cycles of length $4$ and $6$. Its size satisfies\[ e\le \cases { 2^{1/3}(vw)^{2/3}& if $\max (v,w)\le \lfloor \min (v,w)^2/4\rfloor $\cr \lfloor \min (v,w)^2/4\rfloor — The size of bipartite graphs with girth eight (Stefan Neuwirth) [similarity 0.69]
- 2017 arXiv:1704.03892v1 Theorem 2.17 (\cite {LU95}): If $d$ is a prime power and $t\geq 3$ is odd, there is a $d$-regular bipartite graph $G$ on $2d^t$ vertices with $\girth (G)\geq t+5$. — Approximating the Largest Root and Applications to Interlacing Families (Nima Anari, Shayan Oveis Gharan, Amin Saberi) [similarity 0.68]
- 2022 arXiv:2211.09432v2 Theorem 2.4: Suppose $n \geqslant (2{\ell }^2+3\ell -4)k_1+(4{\ell }^2-2\ell +1)k_2+3$, where $k_1\geqslant 2, \ell \geqslant 2$. Then \begin {equation*} ex(n, F(k_1, k_2; 2\ell ))= e (G_2(n, k_1, k_2, 2\ell )). \end {equation*} Moreover, \begin {equation*} \mbox {\rm {EX} — Some results on the Turán number of $k_1P_{\ell}\cup k_2S_{\ell-1}$ (Tao Fang, Xiying Yuan) [similarity 0.68]

### zbMATH Open: extremal bipartite graphs prescribed part sizes girth
- 1984 Smallest cubic graphs with prescribed properties — Exoo, Geoffrey, Harary, Frank. Southeast Asian Bull. Math. 8, 1-4 (1984). [Zbl 0553.05045, https://zbmath.org/3880747] (searched: extremal bipartite graphs prescribed)
- 1982 The smallest cubic multigraphs with prescribed bipartite, block, Hamiltonian and planar properties — Exoo, Geoffrey, Harary, Frank. Indian J. Pure Appl. Math. 13, 309-312 (1982). [Zbl 0485.05037, https://zbmath.org/3762093] (searched: extremal bipartite graphs prescribed)
- 2015 Singularities in the entropy of asymptotically large simple graphs — Radin, Charles, Sadun, Lorenzo. J. Stat. Phys. 158, No. 4, 853-865 (2015). [Zbl 1320.05064, https://zbmath.org/6434537] (searched: extremal bipartite graphs prescribed)
- 2002 Extremal problems of Paul Erdős on circuits in graphs — Bondy, J. A.. Halász, Gábor (ed.) et al., Paul Erdős and his mathematics II. Based on the conference, Budapest, Hungary, July 4--11, 1 [Zbl 1051.05051, https://zbmath.org/1943958] (searched: extremal bipartite graphs prescribed)
- 2002 Edge maximal non-bipartite graphs without odd cycles of prescribed lengths — Caccetta, Louis, Jia, Rui-Zhong. Graphs Comb. 18, No. 1, 75-92 (2002). [Zbl 0997.05050, https://zbmath.org/1740505] (searched: extremal bipartite graphs prescribed)
- 2009 On the homogeneous algebraic graphs of large girth and their applications — Shaska, T., Ustimenko, V.. Linear Algebra Appl. 430, No. 7, 1826-1837 (2009). [Zbl 1156.05028, https://zbmath.org/5529489] (searched: extremal bipartite graphs prescribed)
- 2009 A new asymptotic enumeration technique: the Lovasz Local Lemma — Linyuan Lu, Laszlo A. Szekely. Preprint, arXiv:0905.3983 [math.CO] (2009) [Zbl arXiv:0905.3983, https://zbmath.org/900122221] (searched: extremal bipartite graphs prescribed)
- 1988 Graph theory — Gould, Ronald J.. Menlo Park, CA: Benjamin/Cummings Publ. Co., Inc. X, 332 p. (1988). [Zbl 0682.05003, https://zbmath.org/42739] (searched: extremal bipartite graphs prescribed)
- 2026 New constructions of Meyniel extremal families of graphs — Bonato, Anthony, Cushman, Ryan, Marbach, Trent G.. Contrib. Discrete Math. 21, No. 1, 123-141 (2026). [Zbl 1581.05128, https://zbmath.org/8169867] (searched: extremal bipartite graphs prescribed)
- 2027 Sharp spectral Moon-Moser-type theorems in the linear range via feasible graph parameters — Hu, Yang. Linear Algebra Appl. 755, 426-450 (2027) [Zbl None, https://zbmath.org/8296180] (searched: extremal bipartite graphs prescribed)

### Zenodo: extremal bipartite graphs prescribed part sizes girth
- 2026 A report on the demise of the Alon-Krivelevich conjecture — Kang, Ross J. [doi:10.5281/zenodo.24171101]
- 2026 Erdős Problem 614 for fixed k: orders of growth, the case k=5, and small values — Shmalo, Yitzchak [doi:10.5281/zenodo.25072443]
- 2026 Verification software for "Short odd cycles and bipartite extremal numbers of linear growth" — Song, Xidan [doi:10.5281/zenodo.24856918]
- 2026 Extremal Representation Numbers of Large Balanced Bipartite Graphs — Wang, Ke [doi:10.5281/zenodo.22083624]
- 2026 Admissible Rectangle Covers of Bipartite Complements: Domination, Directed Separation, and Exact Extremal Values — castagna, riccardo [doi:10.5281/zenodo.22876258]
- 2026 Local edge deletions and finite chromatic number: a classification of bipartisation budgets — Anonymous [doi:10.5281/zenodo.25091168]
- 2026 The minimum and maximum bisections of a random regular graph sum to at most dn/2 + O(√n) in expectation — Shmalo, Yitzchak [doi:10.5281/zenodo.24985223]
- 2026 Strict State Hierarchies for Graph Homomorphism Polynomials — Wang, Yue [doi:10.5281/zenodo.23235575]
- 2011 Hypergraph Containers and Independent Sets in Regular Graphs — Petrov, Camila; Rahman, Esme [doi:10.83842/combinatorgrathe.a000793]
- 2021 Edge Minimal Dominating Graph — N, Yashvanth; Maranoor, Somashekhar; Umesh [doi:10.5281/zenodo.23872610]
- 2026 The critical window of preferential attachment without vertex growth — Shmalo, Yitzchak [doi:10.5281/zenodo.24708026]
- 2026 Erdős Problem 597 Holds for Finite Graphs Made Bipartite by Deleting One Vertex: Erdős Problem 597: a common-apex partition relation and the cases C₄ and K₄-e — Yu, Yi [doi:10.5281/zenodo.24732899]
- 2026 Exact operator-valued local state shadows on high-girth cubic edge diagrams — Higuchi, Joaquim Reizi [doi:10.5281/zenodo.25537286]
- 2026 On the classification of odd-degree graphs of excess 2 — Harper, Ethan [doi:10.5281/zenodo.25405325]
- 2026 Odd cycles in coprime graphs: an answer to a question of Erdős and Sárközy. Lean 4 proof, paper and scripts — Bhattacharjee, Deep; Mandal, Priyabrata; Bhattacharya, Shounak [doi:10.5281/zenodo.23152776]
- 2011 Topological minors in bipartite graphs — BALBUENA, CAMINO; Cera, Martin; García-Vazquez, Pedro [doi:10.5281/zenodo.10604297]
- 2026 Weak Hilbert embeddings of orthomodular posets: finite moments, effect extensions and Boolean gluing — Higuchi, Joaquim Reizi [doi:10.5281/zenodo.25566465]
- 2026 ON (𝒏, 𝒎)-BIPARTITE GÜNALTILI GRAPHS — Günaltili İ [doi:10.5281/zenodo.23000408]
- 2022 0062 | Neutrosophic Girth Based On Crisp Cycle in Neutrosophic Graphs — Henry Garrett [doi:10.13140/RG.2.2.14011.69923]
- 2022 0063 | Finding Shortest Sequences of Consecutive Vertices in Neutrosophic Graphs — Henry Garrett [doi:10.5281/zenodo.6387605]

### Public GitHub repositories and forks for extremal bipartite graphs prescribed part sizes girth
- (no hits)

### Lean repositories including README files for extremal bipartite graphs prescribed part sizes girth
- LuminaBench/solved-conjectures (2026-12-12) https://github.com/LuminaBench/solved-conjectures Machine-verified mathematics by LuminaBench, with Lean proofs, papers and independent checks.
- futurepaul/bitcoinmath (2026-12-23) https://github.com/futurepaul/bitcoinmath Open-source Lean 4 research monorepo: Bitcoin/elliptic-curve cryptography (secp256k1, NIST P-521, ECPP, Weil bounds), finite-field & multiplicative complexity, and Boolean/algebrai
- jamesal1/vibemath (2026-12-17) https://github.com/jamesal1/vibemath 
- DanielAmigo/erdos580 (2026-12-20) https://github.com/DanielAmigo/erdos580 Pure-kernel Lean 4 formalization of Erdos Problem #580 (Loebl-Komlos-Sos conjecture): infinite families + unconditional n <= 23 (0 sorry, 0 native_decide, 0 SAT)
- nazeeh111/open-mathematics (2026-12-21) https://github.com/nazeeh111/open-mathematics Open research papers in mathematics, with reproducible constructions, certificates and Lean proofs.
- ssenge/LAIF (2026-12-23) https://github.com/ssenge/LAIF 
- wispiANt/lean-proofs (2026-12-23) https://github.com/wispiANt/lean-proofs 
- vinnor/proof-ledger (2026-12-21) https://github.com/vinnor/proof-ledger Machine-verified Lean 4 resolutions of open mathematical problems and published conjectures.
- Toolbloxindex/solved-problems (2026-12-19) https://github.com/Toolbloxindex/solved-problems 
- karlesmarin/formalizations (2026-12-22) https://github.com/karlesmarin/formalizations Lean 4 / Mathlib formalizations, organized like Mathlib
- jvvk/mathematics (2026-12-23) https://github.com/jvvk/mathematics Papers and notes, each with the code that checks it
- NoserK/solved-conjectures (2026-12-01) https://github.com/NoserK/solved-conjectures math drop, curated by myself and 6.2-astra
- Riccardo-Vecchi/solved-conjectures (2026-12-05) https://github.com/Riccardo-Vecchi/solved-conjectures 
- ABcDexter/solved-conjectures (2026-12-01) https://github.com/ABcDexter/solved-conjectures math drop, curated by myself and 6.2-astra
- Krabs-dev/solved-conjectures (2026-12-17) https://github.com/Krabs-dev/solved-conjectures math drop, curated by myself and 6.2-astra
- hoangnamtaichua-prog/solved-conjectures (2026-12-06) https://github.com/hoangnamtaichua-prog/solved-conjectures math drop, curated by myself and 6.2-astra
- rpinho/solved-conjectures (2026-12-13) https://github.com/rpinho/solved-conjectures math drop, curated by myself and 6.2-astra
- clivan/solved-conjectures (2026-12-07) https://github.com/clivan/solved-conjectures math drop, curated by myself and 6.2-astra
- NSXSHINOBI/solved-conjectures (2026-12-08) https://github.com/NSXSHINOBI/solved-conjectures math drop, curated by myself and 6.2-astra
- farilyaz/solved-conjectures (2026-12-19) https://github.com/farilyaz/solved-conjectures math drop, curated by myself and 6.2-astra

### arXiv: R(K2,5,K2,8)
- (no hits)

### OpenAlex: R(K2,5,K2,8)
- 2019 会告 —  [doi:10.4295/audiology.62.k2] (cited 0; Crossref fallback)
- 2011 The D(-k2)-triple {1,k2+1,k2+4} with k prime — Alan Filipin, Yasutsugu Fujita [doi:10.3336/gm.46.2.03] (cited 1; Crossref fallback)
- 2017 Introductory Chapter: Vitamin K2 — Jan Oxholm Gordeladze [doi:10.5772/66384] (cited 0; Crossref fallback)
- 2022 [RETRACTED] K2 Fat Burner Drops UK Reviews- Does K2 Drops UK Work or Scam? v1 — health not provided [doi:10.17504/protocols.io.n2bvj64bplk5/v1] (cited 0; Crossref fallback)
- 2022 [RETRACTED] K2 Tropfen - K2 Keto Drops Supports Healthy Living By Burning More And More Calories Instantly. v1 — Keto Tropfen [doi:10.17504/protocols.io.b654rg8w] (cited 0; Crossref fallback)
- 2022 [RETRACTED] K2 Keto Drops Reviews - Easiest Way To Drop Your Weight | Order Now (K2 Tropfen) v1 — Keto Drops [doi:10.17504/protocols.io.6qpvr69wbvmk/v1] (cited 0; Crossref fallback)
- 2022 [RETRACTED] K2 Keto Drops Reviews - Easiest Way To Drop Your Weight | Order Now (K2 Tropfen) v1 — Keto Drops [doi:10.17504/protocols.io.b65wrg7e] (cited 0; Crossref fallback)
- 1993 Zemannite-type Selenites: Crystal structures of K2[CO2(SeO3)3] � 2H2O and K2[Ni2(SeO3)3] � 2H2O — M. Wildner [doi:10.1007/bf01163099] (cited 35; Crossref fallback)
- 2022 [RETRACTED] K2 Tropfen - K2 Keto Drops Supports Healthy Living By Burning More And More Calories Instantly. v1 — Keto Tropfen [doi:10.17504/protocols.io.5qpvob91bl4o/v1] (cited 0; Crossref fallback)
- 1973 Wirkung von Vitamin K2 auf die Blutgerinnung beim Neugeborenen — Shigenori Suzuki [doi:10.1007/bf00440364] (cited 1; Crossref fallback)
- 2017 Vitamin K2 and Bone Health — Niels Erik Frandsen, Jan Oxholm Gordeladze [doi:10.5772/64876] (cited 1; Crossref fallback)
- 2017 Vitamin K2 Biosynthesis: Drug Targets for New Antibacterials — Michio Kurosu [doi:10.5772/65487] (cited 1; Crossref fallback)
- 2017 Vitamin K2 Rich Food Products — Muhammad Yasin, Masood Sadiq Butt, Aurang Zeb [doi:10.5772/63902] (cited 5; Crossref fallback)
- 2017 Menaquinones, Bacteria, and Foods: Vitamin K2 in the Diet — Barbara Walther, Magali Chollet [doi:10.5772/63712] (cited 19; Crossref fallback)
- ? Figure 2—figure supplement 1. Analytical solution for hypertonic sucrose-induced release from a RRP without replenishment. —  [doi:10.7554/elife.05531.006] (cited 0; Crossref fallback)

### TheoremSearch (theorem statements): R(K2,5,K2,8)
- 2024 arXiv:2108.02630v5 Lemma 3.2: \cite{rui2011bipartite} $BR(C_8, C_{4})=5$. — The bipartite Ramsey numbers $BR(C_8, C_{2n})$ (Mostafa Gholami, Yaser Rowshan) [similarity 0.63]
- 2022 arXiv:2202.04921v1 Theorem 3.7: $K_{8,15}\rightarrow (K_{2,2}, K_{4,4})$. — The $m$-bipartite Ramsey number $BR_m(H_1,H_2)$ (Yaser Rowshan) [similarity 0.62]
- 2024 arXiv:2403.02593v1 Theorem 1.3: {\rm \cite{HaBa21}} For $n\geq 5$,\[ R\big(S_n(1,1),W_8\big) = \begin{cases} 2n+1 & \text{if $n$ is odd}\; ,\\ 2n & \text{if $n$ is even}\, . \end{cases} \] — The Ramsey numbers for trees of order $n$ with maximum degree at least $n-5$ versus the wheel graph of order nine (Zhi Yee Chng, Thomas Britz, Ta Sheng Tan) [similarity 0.62]
- 2020 arXiv:1908.08237v3 Theorem 2.4: For $n \geq 8$, ${\rm bal}(n, 2K_2 \cup K_{1,2} ) = 1$. — On small balanceable, strongly-balanceable and omnitonal graphs (Yair Caro, Josef Lauri, Christina Zarb) [similarity 0.62]
- 2014 arXiv:1311.0789v2 Theorem 5.4: $r_5(A^+(B_2)) = 28.$ — Rank Properties of Multiplicative Semigroup Reduct of Affine Near-Semirings over $B_n$ (Jitender Kumar, K. V. Krishna) [similarity 0.62]
- 2015 arXiv:1510.03655v2 Corollary 4.4: For any $s \geq 4$, it holds that\[ R_2(s) \leq \frac{5s}{8(s-1)}. \] — All or Nothing at All (Paolo D'Arco, Navid Nasr Esfahani, Douglas R. Stinson) [similarity 0.62]
- 2020 arXiv:1704.03592v2 Theorem 1: $R(K_8,C_5)= 29$. — Semidefinite Programming and Ramsey Numbers (Bernard Lidický, Florian Pfender) [similarity 0.61]
- 2024 arXiv:2108.02630v5 Theorem 3.6: $BR(C_8,C_{2n})=n+3$ for each $n\geq 5$. — The bipartite Ramsey numbers $BR(C_8, C_{2n})$ (Mostafa Gholami, Yaser Rowshan) [similarity 0.61]
- 2017 arXiv:1705.07681v2 Lemma (\cite{BS75}): $Rb(2,2)=5$. — Clique-Width for Graph Classes Closed under Complementation (Alexandre Blanché, Konrad K. Dabrowski, Matthew Johnson) [similarity 0.61]
- 2022 arXiv:2005.07054v2 Theorem 6.8: $N_2(5,4) = 9$ — Binary Curves of small fixed genus and gonality with many rational points (Xander Faber, Jon Grantham) [similarity 0.61]

### zbMATH Open: R(K2,5,K2,8)
- (no hits)

### Zenodo: R(K2,5,K2,8)
- 2026 Soil legacy effects persist thirty years after foundational species removal across a dryland — Novak, Logan [doi:10.5281/zenodo.24445143]
- 2024 Macrobrachium lepidactyloides — Mazancourt, Valentin De; Marquet, Gerard; Wowor, Daisy [doi:10.5281/zenodo.12727093]
- 2026 Recovery of multi-taxonomic biodiversity after management cessation in forests of Central Europe — Baldo, Marco; Merganicova, Katarina; Hofmeister, Jeňýk [doi:10.5281/zenodo.23220120]
- 2025 c3dr: Read and Write C3D Motion Capture Files — Nolte, Simon [doi:10.5281/zenodo.16919595]
- 2026 Restoration of multi-taxonomic biodiversity after management cessation in forests of Central Europe — Baldo, Marco; Merganicova, Katarina; Hofmeister, Jeňýk [doi:10.5281/zenodo.19075992]
- 2024 Macrobrachium feunteuni Keith & Vigneux 2002 — Mazancourt, Valentin De; Marquet, Gerard; Wowor, Daisy [doi:10.5281/zenodo.12727087]
- 2025 Khoisan mendeli Meregalli & Borovec 2025, sp. nov. — Meregalli, Massimo; Borovec, Roman [doi:10.5281/zenodo.15818546]
- 2026 multinma: Bayesian Network Meta-Analysis of Individual and Aggregate Data — Phillippo, David M. [doi:10.5281/zenodo.19660088]
- 2025 Khoisan harani Meregalli & Borovec 2025, sp. nov. — Meregalli, Massimo; Borovec, Roman [doi:10.5281/zenodo.15818548]
- 2022 Вступ до програмування в R — Юрій Клебан [doi:10.5281/zenodo.7251420]
- 2025 Making Your First R Package (SORTEE 2023) source materials — Scott, Eric R [doi:10.5281/zenodo.14624332]
- 2025 petersenlab: A Collection of R Functions by the Petersen Lab — Petersen, Isaac T. [doi:10.5281/zenodo.16756895]
- 2025 FIXED POINT RESULTS FOR INTEGRAL TYPE CONTRACTIONS IN R-METRIC SPACE — Ghosh, Samriddhi; Bhardwaj, Ramakant; Shrivastava, Dr. Ritu [doi:10.5281/zenodo.21774019]
- 2022 MBNMAdose: Dose-response Model-Based Network Meta-Analysis — Pedder, Hugo [doi:10.5281/zenodo.6362061]
- 2021 Taxonomy Compilation & Curation Within R — Barve, Vijay [doi:10.3897/biss.5.73736]
- 2024 numberize: Convert Words to Numbers in Multiple Languages — Gruson, Hugo; Ahadzie, Bankole [doi:10.5281/zenodo.14006882]
- 2019 R for Psychologists - part II — Athanasia Monika Mowinckel [doi:10.5281/zenodo.13273492]
- 2022 Initiation au Langage R — Jérôme Mathieu [doi:10.5281/zenodo.6434552]
- 2021 Guidance for AGU Authors: R Script(s)/Markdown — Erdmann, Christopher; Meyer, Michael F.; Little, John R. [doi:10.5281/zenodo.5647998]
- 2018 R for psychologists - just dive into it! — Athanasia Monika Mowinckel [doi:10.5281/zenodo.13273479]

### Public GitHub repositories and forks for R(K2,5,K2,8)
- (no hits)

### Lean repositories including README files for R(K2,5,K2,8)
- (no hits)

### arXiv: Ramsey number of the 4-cycle versus a star Erdos problem 552
- (no hits)

### OpenAlex: Ramsey number of the 4-cycle versus a star Erdos problem 552
- (no hits)

### TheoremSearch (theorem statements): Ramsey number of the 4-cycle versus a star Erdos problem 552
- 2019 arXiv:1901.04802v2 Theorem 1: If $n \ge 4$, then\[ r_*(C_n, K_5) = \begin{cases} $ $ 13 & \text{if } n=4, \\ \hspace{20pt} & \\ $ $ 3n-1 & \text{if } n \ge 5. \\ \end{cases} \] — Star-critical Ramsey numbers for cycles versus the complete graph on 5 vertices (Chula J. Jayawardene) [similarity 0.71]
- 2024 arXiv:2403.02593v1 Theorem 1.3: {\rm \cite{HaBa21}} For $n\geq 5$,\[ R\big(S_n(1,1),W_8\big) = \begin{cases} 2n+1 & \text{if $n$ is odd}\; ,\\ 2n & \text{if $n$ is even}\, . \end{cases} \] — The Ramsey numbers for trees of order $n$ with maximum degree at least $n-5$ versus the wheel graph of order nine (Zhi Yee Chng, Thomas Britz, Ta Sheng Tan) [similarity 0.68]
- 2023 arXiv:2311.13582v1 Lemma 7: \cite{Par3} For $k\ge 2$, we have $R(C_4,K_{1,k})\le k+\left\lceil \sqrt{k}\right\rceil +1$. — Some Upper Bounds on Ramsey Numbers Involving $C_4$ (Luis Boza, Stanisław Radziszowski) [similarity 0.68]
- 2013 arXiv:1310.3017v1 Theorem 5: $42\leq R(C_4,K_{12})\leq 52$. — Computation of the Ramsey Numbers $R(C_4,K_9)$ and $R(C_4,K_{10})$ (Ivan Livinsky, Alexander Lange, Stanisław Radziszowski) [similarity 0.67]
- 2021 arXiv:2103.01508v1 Lemma 2.3: {\upshape \cite {R}} $ R_2(C_{4})=R_2(K_{1, 3})=6, R_2(P_{4})=5. $ — Star-critical Gallai-Ramsey numbers of graphs (Xueli Su, Yan Liu) [similarity 0.67]
- 2015 arXiv:1511.08163v1 Theorem 2: Let $n\geq {4}$ be an integer. Then $r_*(F_n, K_4)=4n+2$. — Star-critical Ramsey number of $K_4$ versus $F_n$ (Sh. Haghi, H. R. Maimani, A. Seify) [similarity 0.66]
- 2019 arXiv:1905.07615v1 Lemma 2: $R(\{ C_4,P_5\} ,\{ C_4,P_5\} )=5$. — Gallai-Ramsey number of an 8-cycle (Jonathan Gregory, Colton Magnant, Zhuojun Magnant) [similarity 0.66]
- 2018 arXiv:1603.05865v2 Theorem 21: $p^2(Q_4) \ge 5$. — Polychromatic Colorings on the Hypercube (John Goldwasser, Bernard Lidický, Ryan R. Martin) [similarity 0.66]
- 2025 arXiv:2406.03290v2 Theorem 4.2: With the preceeding notation, $R_1^{\Delta }(4,4)=6$ with the unique extremal graph being $C_5$. — Sparse Sets in Triangle-free Graphs (Tınaz Ekim, Burak Nur Erdem, John Gimbel) [similarity 0.65]
- 2016 arXiv:1602.05386v1 Lemma 4.5: Let $k\geq 4$ be an integer number. Then\[ R(\mathcal{C}^k_5,\mathcal{C}^k_3)= 5k-4. \] — Ramsey numbers of uniform loose paths and cycles (Gholamreza Omidi, Maryam Shahsiah) [similarity 0.65]

### zbMATH Open: Ramsey number of the 4-cycle versus a star Erdos problem 552
- Unchecked. HTTPError: HTTP Error 502: Proxy Error

### Zenodo: Ramsey number of the 4-cycle versus a star Erdos problem 552
- 2026 Erdős Problem #555: partial results — Yu, Yi [doi:10.5281/zenodo.25448850]
- 2026 Erdős Problem 552: R(C₄,K₁,ₙ) ≤ n+d for n=(d−1)²+2 and All Integers d≥14: Erdős Problem 552: A cycle–star Ramsey upper bound for n=(d-1)^2+2n=(d-1)^2+2 — Yu, Yi [doi:10.5281/zenodo.24764746]
- 2024 Los números Ramsey para tres grafos y tres colores — José Figueroa; Tobı́as Rosas Soto; Henry Ramı́rez [doi:10.5281/zenodo.11516259]
- 2026 Erdős Problem #552: R(C₄,Sₙ) ≤ n+d for n=(d−1)²+2 and d≥14 Excluding Even Squares: An even-square obstruction in the C₄–star Ramsey problem (Erdős Problem #552) — Yu, Yi [doi:10.5281/zenodo.24722916]
- 2026 Erdős Problem 552(ii) Is Equivalent to Its Restriction to Perfect Squares: Erdős Problem 552(ii): A Perfect-Square Reformulation of the Cycle–Star Ramsey Problem — Yu, Yi [doi:10.5281/zenodo.24722918]
- 2026 Size Ramsey Numbers of Arbitrary Star Forests — Liu, Peilin [doi:10.5281/zenodo.23879458]
- 2026 A uniform quadratic improvement for directed Ramsey numbers — Shmalo, Yitzchak [doi:10.5281/zenodo.24729867]
- 2026 Erdős Problem 552: Ramsey Upper Bound Drops to 243 at n = 227: Erdős Problem 552: The Bound R(C₄,K₁,227)≤ 243R(C4,K(1,227)) at most 243 — Yu, Yi [doi:10.5281/zenodo.24764602]
- 2026 Erdős Problem 561 Holds When All Nonfinal Diagonals Have Zero Penalty: Size Ramsey numbers of star forests (Erdős Problem 561): a lower bound and a three-by-three case — Yu, Yi [doi:10.5281/zenodo.24802824]
- 2026 Proof of Erdős 267 — Hong, C. M. [doi:10.5281/zenodo.25463323]
- 2026 Mathematical Epidemiology: Survival Analysis of 1,183 Erdos Problems — Towell, Alex [doi:10.5281/zenodo.19058655]
- 2026 Three new problems from the Erdős corpus — Towell, Alexander [doi:10.5281/zenodo.18638638]
- 2026 Erdos Problem \#560: An Exact Size-Ramsey Number for Hosts with a Matching Outside \(2n\) Vertices — Yu, Yi [doi:10.5281/zenodo.24706222]
- 2021 The Gallai-Ramsey number for a tree versus complete graphs — Budden, M. [doi:10.5281/zenodo.10687790]
- 2026 Minimum Ramsey numbers for graphs with a prescribed number of edges — Anonymous [doi:10.5281/zenodo.22697303]
- 2026 Deleting Qualifying Cores Lowers Independence Number Except for Certain Clique Attachments: Erdős Problem 551: A Sharp Core-Deletion Threshold for the Cycle–Clique Ramsey Problem (Erdős Problem 551) — Yu, Yi [doi:10.5281/zenodo.24764588]
- 2026 Erdos Problem 560: The Exact Size-Ramsey Number of \(K_{n,n\) for Hosts with Vertex Cover at Most \(2n\) — Yu, Yi [doi:10.5281/zenodo.24701791]
- 2006 Symbolic Moment Calculus II: Why is Ramsey Theory Sooooo Eeeenormously Hard? — Zeilberger, D. [doi:10.5281/zenodo.8347756]
- 2026 Maximum Modulus Points of Entire Functions: Angular Oscillation and Circle Reflection — Xu, Zihuan [doi:10.5281/zenodo.23437579]
- 2026 Erdős Problem #552 Is Equivalent to Its Restriction to Perfect Squares: Erdős Problem #552 and its K₂,λ+1 analogue: a minimum-order comparison and a reduction to perfect squares — Yu, Yi [doi:10.5281/zenodo.24764772]

### Public GitHub repositories and forks for Ramsey number of the 4-cycle versus a star Erdos problem 552
- (no hits)

### Lean repositories including README files for Ramsey number of the 4-cycle versus a star Erdos problem 552
- tunaovul/erdos552-parsons-lean (2026-12-21) https://github.com/tunaovul/erdos552-parsons-lean Lean 4 proof of Parsons' theorems on the Ramsey numbers R(C4, K_{1,n}) (Erdős #552): the bound n + ⌈√n⌉ + 1 for all n ≥ 2 and the exact value at prime-power squares
- drakestapleton/omega-principia (2026-12-22) https://github.com/drakestapleton/omega-principia Omega Principia — Pure-Omega Proof-Carrying Mathematical Discovery & Silicon Collider Engine
- simon-dedeo/collatz-program (2026-08-04) https://github.com/simon-dedeo/collatz-program 
