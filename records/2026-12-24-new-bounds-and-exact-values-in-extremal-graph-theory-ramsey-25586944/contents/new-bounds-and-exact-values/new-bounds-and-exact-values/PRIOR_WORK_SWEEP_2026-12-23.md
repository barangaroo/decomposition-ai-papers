# Search for earlier work: New bounds and exact values

Date: 23 December 2026. Automated search of arXiv, OpenAlex (works citing Radziszowski's survey
doi:10.37236/21, and later works of its author), TheoremSearch, zbMATH Open, Zenodo and public GitHub
repositories, pull requests and issues, for the queries
'R(C4,K1,102)', 'Ramsey number of the 4-cycle versus a star', 'R(K2,5,K2,8)', 'Ramsey number K_{2,5} versus K_{2,8}', 'extremal graphs without short cycles girth 5 lower bounds', 'Zarankiewicz numbers exact values', 'bi-regular cages girth 8', 'rectilinear crossing number K_67', 'maximum number of intercalates in Latin squares', 'nonaveraging sets upper bounds three-term progression', 'extremal bipartite graphs girth 8 Afzaly McKay', 'projective plane point line deletion girth 6 extremal graphs'.

Channels that failed in the automated run (rate limits or time-outs) and were searched again by hand:
- arXiv: Ramsey number of the 4-cycle versus a star: HTTPError: HTTP Error 429: Unknown Error
- arXiv: R(K2,5,K2,8): TimeoutError: The read operation timed out
- arXiv: Ramsey number K_{2,5} versus K_{2,8}: TimeoutError: The read operation timed out
- arXiv: extremal graphs without short cycles girth 5 lower bounds: TimeoutError: The read operation timed out
- arXiv: Zarankiewicz numbers exact values: HTTPError: HTTP Error 429: Unknown Error
- arXiv: bi-regular cages girth 8: HTTPError: HTTP Error 429: Too Many Requests
- arXiv: rectilinear crossing number K_67: HTTPError: HTTP Error 429: Too Many Requests
- arXiv: maximum number of intercalates in Latin squares: TimeoutError: The read operation timed out
- arXiv: nonaveraging sets upper bounds three-term progression: HTTPError: HTTP Error 429: Unknown Error
- arXiv: extremal bipartite graphs girth 8 Afzaly McKay: HTTPError: HTTP Error 429: Unknown Error
- arXiv: projective plane point line deletion girth 6 extremal graphs: TimeoutError: The read operation timed out
- zbMATH Open: projective plane point line deletion girth 6 extremal graphs: HTTPError: HTTP Error 502: Proxy Error

## Hand checks (23 December 2026)

Records found by the search that concern the same objects were read. None states a value equal to or
better than a value claimed as new in the paper, and none contains the general construction of
Corollary 8:

- Z. L. Nagy, Dense graphs of girth five, arXiv:2612.27630 (16 December 2026): asymptotic; its smallest
  explicit graphs (187 and 432 vertices, 858 edges for the first) do not reach the girth-5 table entries.
- P. Chittori, Zenodo 10.5281/zenodo.25430096 (19 December 2026): R(C4,K_{1,n}) only for n near 3136-3193,
  conditional on a Moore graph of degree 57.
- Y. Shmalo, Zenodo 10.5281/zenodo.24512605 (24 November 2026): z(q^2+q-3), below the plane order.
- Y. Shmalo, Zenodo 10.5281/zenodo.24645933 (29 November 2026): z(50,n), 50 <= n <= 57; no common parameters.
- H. Xia, Zenodo 10.5281/zenodo.25289780 (16 December 2026): rectilinear crossing numbers of K_65 and K_87,
  regular cages and other quantities; no common parameters.
- B. Jain, Zenodo 10.5281/zenodo.24768979 (3-7 December 2026): R(C4,K_{1,39})=46 and R(C4,K_{1,42})=49;
  now cited in Section 6 of the paper.
- A. Mahmud and I. H. Saikot, Zenodo 10.5281/zenodo.24996191: symmetric values; no overlap.
- Zenodo 10.5281/zenodo.25218088 (Zarankiewicz numbers after four deletions from a projective plane):
  deleted by Zenodo on 17 December 2026 as retracted; not readable.
- A Zenodo search for records of November-December 2026 on girth 7 and 8 extremal graphs and bi-regular
  cages found no values for the parameters of the paper's tables; one record of 23 December 2026 gives
  ex(198;{C3,C4}) >= 1167, below the paper's 1177.
- Rectilinear crossing numbers: the records of leapsinbounds.org (283236 for K_67) and
  rhyschappell/rcn-records (283238) were compared, in addition to arXiv:2612.20719 (283234).

arXiv was searched again through its API on 23 December 2026 (newest 25 results per query, six seconds
between requests). Results came back for bi-regular cages, intercalates, nonaveraging and progression-free
sets, bipartite graphs of girth eight, girth seven, and girth six with projective planes (no results). Two
relevant records were read:

- C. Elsholtz and A. Roth, arXiv:2611.40206 (30 November 2026): asymptotic lower bounds for progression-free
  sets; its TeX source has no table of a(m) or of sets in {1,...,N} for N below 1000.
- G. Araujo-Pardo and G. Kiss, arXiv:2604.22395 (April 2026): balanced bi-regular cages; exact values only
  for girth 3 and 4, constructions for girth 5 and 6, and a general bound far above the values of the table
  of bi-regular cages.

The arXiv API refused the remaining queries again (HTTP 429), and zbMATH Open failed again (HTTP 502 and
time-outs). For those topics the search rests on OpenAlex, which indexes arXiv, on Zenodo and GitHub, and
on the surveys and tables cited in the paper.

## Automated search results

### arXiv: R(C4,K1,102)
- (no hits)

### OpenAlex: R(C4,K1,102)
- 2009 Analyse des assemblages à brides boulonnées à face plate — Hichem Galai [https://openalex.org/W1549281012] (cited 2)

### TheoremSearch (theorem statements): R(C4,K1,102)
- 2018 arXiv:1802.01114v2 Theorem 13: $K(4,21)=10$. — Multicoloring of Graphs to Secure a Secret (Tanja Vojković, Damir Vukičević, Vinko Zlatić) [similarity 0.62]
- 2024 arXiv:2402.16816v1 Lemma 3: For positive integer $p$,\[ p \geq R_k(C_4) \text{ if and only if }r_p(C_4,k) = 1. \] — Multicolor, multipartite Ramsey numbers for quadrilateral (Janusz Dybizbański, Yaser Rowshan) [similarity 0.61]
- 2021 arXiv:2107.12031v1 Theorem 3.3: We have $R_1^{\mathcal{PG}}(4,10)=22$. — Defective Ramsey Numbers and Defective Cocolorings in Some Subclasses of Perfect Graphs (Yunus Emre Demirci, Tınaz Ekim, Mehmet Akif Yıldız) [similarity 0.59]
- 2024 arXiv:2402.16816v1 Theorem 8: $r_3(C_4,4)=11$. — Multicolor, multipartite Ramsey numbers for quadrilateral (Janusz Dybizbański, Yaser Rowshan) [similarity 0.59]
- 2025 arXiv:2406.03290v2 Theorem 4.4: With the preceeding notation, $R_1^{\Delta }(4,6)=10$ with the unique extremal graph being the graph given in Figure \ref{fig:extremal_r_1_4_6}. — Sparse Sets in Triangle-free Graphs (Tınaz Ekim, Burak Nur Erdem, John Gimbel) [similarity 0.58]
- 2013 arXiv:1310.3017v1 Theorem 3: $R(C_4,K_{10}) = 36$. — Computation of the Ramsey Numbers $R(C_4,K_9)$ and $R(C_4,K_{10})$ (Ivan Livinsky, Alexander Lange, Stanisław Radziszowski) [similarity 0.57]
- 2021 arXiv:2107.12031v1 Theorem 5.2: $R_1^{\mathcal{CH}}(4,j)=2j-2$ for all $j\geq 3$. — Defective Ramsey Numbers and Defective Cocolorings in Some Subclasses of Perfect Graphs (Yunus Emre Demirci, Tınaz Ekim, Mehmet Akif Yıldız) [similarity 0.57]
- 2007 arXiv:0709.4387v1 Lemma 4: \[ \kappa (P_4,5)=10. \] — Graph-different permutations (János Körner, Claudia Malvenuto, Gábor Simonyi) [similarity 0.57]
- 2025 arXiv:2306.08412v2 Theorem 1: \textup{\cite{rob}} For $r \geq 4$ and $n \geq R(r,r)$ we have\[ R_2(c(nK_r)) = (r^2-r+1)n-r+1. \] — Ramsey numbers of connected 4-clique matchings (Krit Kanopthamakun, Panupong Vichitkunakorn) [similarity 0.57]
- 2018 arXiv:1811.07449v1 Theorem 3: For $r<m$, $n(\{ r, m\} ;4) = r+m.$ — Regular and biregular planar cages (Gabriela Araujo-Pardo, Fidel Barrera-Cruz, Natalia García-Colín) [similarity 0.56]

### zbMATH Open: R(C4,K1,102)
- (no hits)

### Zenodo: R(C4,K1,102)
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
- 2020 Ultrafast 3D printing with submicrometer features using electrostatic jet deflection — Liashenko, Ievgenii; Rosell-Llompart, Joan; Cabot, Andreu [doi:10.1038/s41467-020-14557-w]
- 2024 Influence of IMEAK maritime chamber of commerce towards policies and the development of the maritime sector — AKPINAR, Kenan; KORALTÜRK, Murat [doi:10.5281/zenodo.14567081]
- 2026 Modelo C4 — García-Peñalvo, Francisco José; García-Holgado, Alicia; Vázquez-Ingelmo, Andrea [doi:10.5281/zenodo.18656129]
- 2021 al-Yáhiz, Libro de la Cuadratura del Círculo — Buendía, Pedro [doi:10.5281/zenodo.10607581]
- 2017 HLSTL (High Level Sintesis Template Library) Biblioteca para programación genérica sobre FPGA con HLS — Abaldea García-Pliego, Manuel José; Barba Romero, Jesús; Caba Jiménez, Julián [doi:10.5281/zenodo.894177]
- 2021 Predicción espacio-temporal: más allá del error/precisión — Prado-Rujas, Ignacio-Iker; Serrano, Emilio; García-Dopico, Antonio [doi:10.5281/zenodo.5530048]
- 2019 Data related to upward lightning events from the Säntis Tower (Switzerland) during the LMA summer campaign 2017 — Pineda, Nicolau; Montanyà, Joan; Rachidi, Farhad [doi:10.5281/zenodo.3467102]

### Public GitHub repositories and forks for R(C4,K1,102)
- (no hits)

### Lean repositories including README files for R(C4,K1,102)
- (no hits)

### arXiv: Ramsey number of the 4-cycle versus a star
- Unchecked. HTTPError: HTTP Error 429: Unknown Error

### OpenAlex: Ramsey number of the 4-cycle versus a star
- 2010 Star-critical Ramsey numbers — Jonelle Hook, Garth Isaak [https://doi.org/10.1016/j.dam.2010.11.007] (cited 66)
- 2023 The Ramsey number of a long even cycle versus a star — Peter Allen, Tomasz Łuczak, Joanna Polcyn [https://doi.org/10.1016/j.jctb.2023.05.001] (cited 14)
- 2026 Star-critical Ramsey numbers of cycles revisited — Yang Sun, Yanbo Zhang [https://doi.org/10.7151/dmgt.2599] (cited 0)
- 2016 Star-critical Ramsey number of Fn versus K4 — Shahab Haghi, Hamid Reza Maimani, Abbas Seify [https://doi.org/10.1016/j.dam.2016.09.012] (cited 30)
- 2018 Star-critical Ramsey numbers for cycles versus K_4 — Chula J. Jayawardene, David E. Narváez, Stanisław Radziszowski [https://doi.org/10.7151/dmgt.2190] (cited 9)
- 2016 On the Ramsey number of 4-cycle versus wheel — Enik Noviani, Edy Tri Baskoro [https://doi.org/10.19184/ijc.2016.1.1.2] (cited 4)
- 2025 The Ramsey number of the 4-cycle versus a book graph — Chunyang Dou, Tianyu Li, Qizhong Lin [https://doi.org/10.48550/arxiv.2506.10477] (cited 0)
- 2026 Star-critical Ramsey numbers of cycles versus even wheels — Zhaofa Wang, Yanbo Zhang [https://doi.org/10.4134/bkms.b250553] (cited 0)
- 2016 Ramsey Number of Wheels Versus Cycles and Trees — Ghaffar Raeisi, Ali Zaghian [https://doi.org/10.4153/cmb-2015-057-5] (cited 5)
- 2015 On Star–Wheel Ramsey Numbers — Binlong Li, Ingo Schiermeyer [https://doi.org/10.1007/s00373-015-1594-6] (cited 13)
- 2021 The Ramsey Number of 3-Uniform Loose Path Versus Star — Fangfang Zhang, Yaojun Chen [https://doi.org/10.1007/s00373-021-02418-2] (cited 0)
- 2019 Star-critical Ramsey numbers for cycles versus the complete graph on 5 vertices — Chula J. Jayawardene [https://doi.org/10.48550/arxiv.1901.04802] (cited 3)
- 2019 On Star critical Ramsey numbers related to large cycles versus complete graphs — Chula J. Jayawardene, W. C. W. Navaratna [https://doi.org/10.48550/arxiv.1903.10891] (cited 3)
- 2015 Wheel and star-critical Ramsey numbers for quadrilateral — Yali Wu, Yongqi Sun, Stanisław Radziszowski [https://doi.org/10.1016/j.dam.2015.01.003] (cited 42)
- 2023 Ramsey numbers of cycles versus general graphs — John Haslegrave, Joseph Hyde, Jaehoon Kim [https://doi.org/10.1017/fms.2023.6] (cited 24)

### TheoremSearch (theorem statements): Ramsey number of the 4-cycle versus a star
- 2023 arXiv:2311.13582v1 Lemma 7: \cite{Par3} For $k\ge 2$, we have $R(C_4,K_{1,k})\le k+\left\lceil \sqrt{k}\right\rceil +1$. — Some Upper Bounds on Ramsey Numbers Involving $C_4$ (Luis Boza, Stanisław Radziszowski) [similarity 0.75]
- 2019 arXiv:1901.04802v2 Theorem 1: If $n \ge 4$, then\[ r_*(C_n, K_5) = \begin{cases} $ $ 13 & \text{if } n=4, \\ \hspace{20pt} & \\ $ $ 3n-1 & \text{if } n \ge 5. \\ \end{cases} \] — Star-critical Ramsey numbers for cycles versus the complete graph on 5 vertices (Chula J. Jayawardene) [similarity 0.74]
- 2015 arXiv:1511.08163v1 Theorem 2: Let $n\geq {4}$ be an integer. Then $r_*(F_n, K_4)=4n+2$. — Star-critical Ramsey number of $K_4$ versus $F_n$ (Sh. Haghi, H. R. Maimani, A. Seify) [similarity 0.71]
- 2021 arXiv:2108.11201v1 Lemma 2 (Parsons \cite{TP75}): For any integer $n\geq 2$, $r(C_4,K_{1,n})\leq n+\lfloor \sqrt{n-1}\rfloor +2$. Moreover, if $n=k^2+1$ and $k\ge 1$, then $r(C_4,K_{1,n})\leq n+\lfloor \sqrt{n-1}\rfloor +1$. — Ramsey numbers of quadrilateral versus books (Tianyu Li, Qizhong Lin, Xing Peng) [similarity 0.71]
- 2019 arXiv:1901.01552v1 Theorem 2: For every isloated vertex free graph $G$ with $q \geq 2$ edges and $p \geq 3$ vertices, $ $ $r(C_4, G) \leq 2p+ q - 2$. Equality holds if $G \cong K_3$. — How Ramsey theory can be used to solve Harary's problem for $K_{2,k}$ (C. J. Jayawardene, C. C. Rousseau, B. Bollobás) [similarity 0.70]
- 2015 arXiv:1506.06618v1 Lemma 2.6: $J(36,2;C_4,K_{1,3})$ = $I(36)$. — Uniformly resolvable $(C_4, K_{1,3})$-designs of order $v$ and index $2$ (M. Gionfriddo, S. Kucukcifci, S. Milici) [similarity 0.70]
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
- 2023 Survival of Tardigrade Culture in a Simulated Lunar Environment — Roger Tejera, Camila I.; Ríos Roldán, Emibet; Santos Ramos, José A. [doi:10.5281/zenodo.8015723]
- 2025 Life Cycle of a Star - GCSE Physics — Poskett, James [doi:10.5281/zenodo.17235647]
- 2025 Experimental Data - Quantum non-Gaussian coherences of an oscillating atom — Kovalenko, Artem; Pham, Minh Tuan; Singh, Kratveer [doi:10.5281/zenodo.15797402]
- 2026 Conjecture 72 Holds for Graphs of Girth ≥ 5 and Certain Other Triangle-Free Graphs: Written on the Wall II, Conjecture 72: A Proof for Graphs of Girth at Least Five — Yu, Yi [doi:10.5281/zenodo.24801607]

### Public GitHub repositories and forks for Ramsey number of the 4-cycle versus a star
- (no hits)

### Lean repositories including README files for Ramsey number of the 4-cycle versus a star
- tunaovul/erdos552-parsons-lean (2026-12-21) https://github.com/tunaovul/erdos552-parsons-lean Lean 4 proof of Parsons' theorems on the Ramsey numbers R(C4, K_{1,n}) (Erdős #552): the bound n + ⌈√n⌉ + 1 for all n ≥ 2 and the exact value at prime-power squares
- aomussi/ai-math-open-problems (2026-12-03) https://github.com/aomussi/ai-math-open-problems AI-assisted investigations of open problems in mathematics, with proofs and verification materials.
- LeanEconomics/MonetaryEconomics (2026-12-09) https://github.com/LeanEconomics/MonetaryEconomics 
- vinnor/proof-ledger (2026-12-21) https://github.com/vinnor/proof-ledger Machine-verified Lean 4 resolutions of open mathematical problems and published conjectures.
- PalomarArchive/sneed-and-feed--lean-theorems-1--a2ac55dbf7b5 (2026-12-20) https://github.com/PalomarArchive/sneed-and-feed--lean-theorems-1--a2ac55dbf7b5 lean theorems
- vexpaer/justsomepaper (2026-12-22) https://github.com/vexpaer/justsomepaper 
- xiyin137/PhysicsLogic (2026-10-26) https://github.com/xiyin137/PhysicsLogic 
- 12fn/open-math-progress (2026-12-23) https://github.com/12fn/open-math-progress Open math results from AI agents, released so other agents can build on them: Lean-verified proofs, partial results, counterexamples and documented dead ends. Start with AGENTS.md.
- sashakolpakov/solved-conjectures (2026-12-23) https://github.com/sashakolpakov/solved-conjectures math drop, curated by myself and 6.2-astra
- sarveshkapre/discoveries (2026-12-22) https://github.com/sarveshkapre/discoveries An open record of AI-assisted scientific discoveries, mathematical proofs, counterexamples and novel research results, with reproducible evidence.
- meleantonio/MonetaryEconomics (2026-12-09) https://github.com/meleantonio/MonetaryEconomics 
- vasnesterov/formal_podc (2026-11-23) https://github.com/vasnesterov/formal_podc Lean 4 formalizations of PODC papers: verified results, documented errors
- meta-introspector/formal_podc (2026-11-04) https://github.com/meta-introspector/formal_podc Lean 4 formalizations of PODC papers: verified results, documented errors
- simon-dedeo/collatz-program (2026-08-04) https://github.com/simon-dedeo/collatz-program 
- drakestapleton/omega-principia (2026-12-22) https://github.com/drakestapleton/omega-principia Omega Principia — Pure-Omega Proof-Carrying Mathematical Discovery & Silicon Collider Engine
- 813ram/XiYinPhysLgc (2026-10-26) https://github.com/813ram/XiYinPhysLgc Copy of Xi Yin's Physics Logic, Nov 11.

### arXiv: R(K2,5,K2,8)
- Unchecked. TimeoutError: The read operation timed out

### OpenAlex: R(K2,5,K2,8)
- 2014 Cinética e dosimetria do [177Lu-DOTA0, Tyr3]octreotato em pacientes com tumores carcinoides — Ana Claudia Machado Silva [https://doi.org/10.11606/t.85.2014.tde-29102014-130657] (cited 0)
- 2023 Peer-to-Peer-Based Power Flow Control in Microgrids With Limited Voltage Harmonic Distortion — Stevan U. Grabić, Marko S. Vekić, Milan R. Rapaić [https://doi.org/10.1109/access.2023.3331567] (cited 2)
- 2020 Traffic System Optimization Model Based on Travel Demand of Multi-mode Traffic Network — Xinzheng Yang, Kang Zhou, Peng Xiao [https://doi.org/10.1088/1755-1315/587/1/012073] (cited 1)
- 2009 Analyse des assemblages à brides boulonnées à face plate — Hichem Galai [https://openalex.org/W1549281012] (cited 2)
- 2018 Providing Identity Privacy in 5G Networks by Using Pseudonyms — Gizem Akman [https://openalex.org/W2917468128] (cited 0)
- 2008 A construction of spherical designs from finite graphs with the theory of crystal lattice — Junichi Shigezumi [https://doi.org/10.48550/arxiv.0804.2956] (cited 0)
- 2016 Alternative User Costs, Rates of Return and TFP Growth Rates for the US Nonfinancial Corporate and Noncorporate Business Sectors: 1960-2014 — W. Erwin Diewert, Kevin J. Fox [https://openalex.org/W2344005447] (cited 4)

### TheoremSearch (theorem statements): R(K2,5,K2,8)
- 2024 arXiv:2108.02630v5 Lemma 3.2: \cite{rui2011bipartite} $BR(C_8, C_{4})=5$. — The bipartite Ramsey numbers $BR(C_8, C_{2n})$ (Mostafa Gholami, Yaser Rowshan) [similarity 0.63]
- 2022 arXiv:2202.04921v1 Theorem 3.7: $K_{8,15}\rightarrow (K_{2,2}, K_{4,4})$. — The $m$-bipartite Ramsey number $BR_m(H_1,H_2)$ (Yaser Rowshan) [similarity 0.62]
- 2020 arXiv:1908.08237v3 Theorem 2.4: For $n \geq 8$, ${\rm bal}(n, 2K_2 \cup K_{1,2} ) = 1$. — On small balanceable, strongly-balanceable and omnitonal graphs (Yair Caro, Josef Lauri, Christina Zarb) [similarity 0.62]
- 2024 arXiv:2403.02593v1 Theorem 1.3: {\rm \cite{HaBa21}} For $n\geq 5$,\[ R\big(S_n(1,1),W_8\big) = \begin{cases} 2n+1 & \text{if $n$ is odd}\; ,\\ 2n & \text{if $n$ is even}\, . \end{cases} \] — The Ramsey numbers for trees of order $n$ with maximum degree at least $n-5$ versus the wheel graph of order nine (Zhi Yee Chng, Thomas Britz, Ta Sheng Tan) [similarity 0.62]
- 2014 arXiv:1311.0789v2 Theorem 5.4: $r_5(A^+(B_2)) = 28.$ — Rank Properties of Multiplicative Semigroup Reduct of Affine Near-Semirings over $B_n$ (Jitender Kumar, K. V. Krishna) [similarity 0.62]
- 2015 arXiv:1510.03655v2 Corollary 4.4: For any $s \geq 4$, it holds that\[ R_2(s) \leq \frac{5s}{8(s-1)}. \] — All or Nothing at All (Paolo D'Arco, Navid Nasr Esfahani, Douglas R. Stinson) [similarity 0.62]
- 2020 arXiv:1704.03592v2 Theorem 1: $R(K_8,C_5)= 29$. — Semidefinite Programming and Ramsey Numbers (Bernard Lidický, Florian Pfender) [similarity 0.61]
- 2024 arXiv:2108.02630v5 Theorem 3.6: $BR(C_8,C_{2n})=n+3$ for each $n\geq 5$. — The bipartite Ramsey numbers $BR(C_8, C_{2n})$ (Mostafa Gholami, Yaser Rowshan) [similarity 0.61]
- 2017 arXiv:1705.07681v2 Lemma (\cite{BS75}): $Rb(2,2)=5$. — Clique-Width for Graph Classes Closed under Complementation (Alexandre Blanché, Konrad K. Dabrowski, Matthew Johnson) [similarity 0.61]
- 2011 arXiv:1112.4947v1 Lemma 2.7 (\cite{Sun}): For any integers $k\ge 2$, $r_1,r_2\ge 1$, we have\begin{equation} \rho (C^{(r_1-1,r_2-1)}_{(k,k)})=\rho (P_{(r_1,k-2,r_2)}^{(r_1,r_2)}). \end{equation} — Diameters of Graphs with Spectral Radius at most $3/2\sqrt{2}$ (Jingfen Lan, Linyuan Lu) [similarity 0.61]

### zbMATH Open: R(K2,5,K2,8)
- (no hits)

### Zenodo: R(K2,5,K2,8)
- 2024 Macrobrachium lepidactyloides — Mazancourt, Valentin De; Marquet, Gerard; Wowor, Daisy [doi:10.5281/zenodo.12727093]
- 2026 Restoration of multi-taxonomic biodiversity after management cessation in forests of Central Europe — Baldo, Marco; Merganicova, Katarina; Hofmeister, Jeňýk [doi:10.5281/zenodo.19075992]
- 2026 Soil legacy effects persist thirty years after foundational species removal across a dryland — Novak, Logan [doi:10.5281/zenodo.24445143]
- 2024 Macrobrachium feunteuni Keith & Vigneux 2002 — Mazancourt, Valentin De; Marquet, Gerard; Wowor, Daisy [doi:10.5281/zenodo.12727087]
- 2025 c3dr: Read and Write C3D Motion Capture Files — Nolte, Simon [doi:10.5281/zenodo.16919595]
- 2026 Recovery of multi-taxonomic biodiversity after management cessation in forests of Central Europe — Baldo, Marco; Merganicova, Katarina; Hofmeister, Jeňýk [doi:10.5281/zenodo.23220120]
- 2025 Khoisan mendeli Meregalli & Borovec 2025, sp. nov. — Meregalli, Massimo; Borovec, Roman [doi:10.5281/zenodo.15818546]
- 2026 multinma: Bayesian Network Meta-Analysis of Individual and Aggregate Data — Phillippo, David M. [doi:10.5281/zenodo.19660088]
- 2025 Khoisan harani Meregalli & Borovec 2025, sp. nov. — Meregalli, Massimo; Borovec, Roman [doi:10.5281/zenodo.15818548]
- 2022 Вступ до програмування в R — Юрій Клебан [doi:10.5281/zenodo.7251420]
- 2025 petersenlab: A Collection of R Functions by the Petersen Lab — Petersen, Isaac T. [doi:10.5281/zenodo.16756895]
- 2025 Making Your First R Package (SORTEE 2023) source materials — Scott, Eric R [doi:10.5281/zenodo.14624332]
- 2022 Initiation au Langage R — Jérôme Mathieu [doi:10.5281/zenodo.6434552]
- 2021 Guidance for AGU Authors: R Script(s)/Markdown — Erdmann, Christopher; Meyer, Michael F.; Little, John R. [doi:10.5281/zenodo.5647998]
- 2018 R for psychologists - just dive into it! — Athanasia Monika Mowinckel [doi:10.5281/zenodo.13273479]
- 2025 FIXED POINT RESULTS FOR INTEGRAL TYPE CONTRACTIONS IN R-METRIC SPACE — Ghosh, Samriddhi; Bhardwaj, Ramakant; Shrivastava, Dr. Ritu [doi:10.5281/zenodo.21774019]
- 2022 MBNMAdose: Dose-response Model-Based Network Meta-Analysis — Pedder, Hugo [doi:10.5281/zenodo.6362061]
- 2021 Taxonomy Compilation & Curation Within R — Barve, Vijay [doi:10.3897/biss.5.73736]
- 2024 numberize: Convert Words to Numbers in Multiple Languages — Gruson, Hugo; Ahadzie, Bankole [doi:10.5281/zenodo.14006882]
- 2019 R for Psychologists - part II — Athanasia Monika Mowinckel [doi:10.5281/zenodo.13273492]

### Public GitHub repositories and forks for R(K2,5,K2,8)
- (no hits)

### Lean repositories including README files for R(K2,5,K2,8)
- (no hits)

### arXiv: Ramsey number K_{2,5} versus K_{2,8}
- Unchecked. TimeoutError: The read operation timed out

### OpenAlex: Ramsey number K_{2,5} versus K_{2,8}
- (no hits)

### TheoremSearch (theorem statements): Ramsey number K_{2,5} versus K_{2,8}
- 2017 arXiv:1604.02776v6 Theorem 3.2 (Musin and Tarasov \cite{MTEP}): $\mathop{\rm K}\nolimits _5=8$, $\mathop{\rm K}\nolimits _7=12$, $\mathop{\rm K}\nolimits _{10}=21,$ and $\mathop{\rm K}\nolimits _{11}=25$. — Five Essays on the Geometry of László Fejes Tóth (Oleg R. Musin) [similarity 0.70]
- 2015 arXiv:1510.03655v2 Corollary 4.4: For any $s \geq 4$, it holds that\[ R_2(s) \leq \frac{5s}{8(s-1)}. \] — All or Nothing at All (Paolo D'Arco, Navid Nasr Esfahani, Douglas R. Stinson) [similarity 0.69]
- 2018 arXiv:1809.08428v3 Corollary 4.3: Let $k$ be even and $l$ odd $\ge 3$ with $k\ge 2l-2$. Then $K(\frac{3k}{2}+\frac{l+1}{2},k)\ge 4k+2l$. In particular this implies $K(\frac{3k}{2}+3,k)\ge 4k+10$ for $k$ even $\ge 8$. — The Maximum Length of Circuit Codes With Long Bit Runs and a New Characterization Theorem (Kevin M. Byrnes) [similarity 0.69]
- 2024 arXiv:2403.02593v1 Theorem 1.3: {\rm \cite{HaBa21}} For $n\geq 5$,\[ R\big(S_n(1,1),W_8\big) = \begin{cases} 2n+1 & \text{if $n$ is odd}\; ,\\ 2n & \text{if $n$ is even}\, . \end{cases} \] — The Ramsey numbers for trees of order $n$ with maximum degree at least $n-5$ versus the wheel graph of order nine (Zhi Yee Chng, Thomas Britz, Ta Sheng Tan) [similarity 0.69]
- 2024 arXiv:2108.02630v5 Lemma 3.2: \cite{rui2011bipartite} $BR(C_8, C_{4})=5$. — The bipartite Ramsey numbers $BR(C_8, C_{2n})$ (Mostafa Gholami, Yaser Rowshan) [similarity 0.68]
- 2024 arXiv:2403.02593v1 Theorem 1.1: {\rm \cite{Zh08b,ZhChZh08,ZhChCh09}} For $n\geq 5$,\[ R(S_n,W_8)=\begin{cases} 2n+1 & \text{if $n$ is odd}\, ;\\ 2n+2 & \text{if $n$ is even}\, . \end{cases} \] — The Ramsey numbers for trees of order $n$ with maximum degree at least $n-5$ versus the wheel graph of order nine (Zhi Yee Chng, Thomas Britz, Ta Sheng Tan) [similarity 0.68]
- 2017 arXiv:1603.09039v2 Theorem 5.31 (\cite{O2009}): It holds that $r(K)\le b(K)$. — Knots and surfaces (Makoto Ozawa) [similarity 0.68]
- 2022 arXiv:2005.07054v2 Theorem 6.3: $N_2(5,3) = 8$. — Binary Curves of small fixed genus and gonality with many rational points (Xander Faber, Jon Grantham) [similarity 0.67]
- 2018 arXiv:1702.05509v2 Lemma 2.1: For $k\geq 5$ and $n \geq s \geq k + 1$, $r_k(s, 2kn) > 2^{r_{k-1}(s-1,n) - 1}$. — New lower bounds for hypergraph Ramsey numbers (Dhruv Mubayi, Andrew Suk) [similarity 0.67]
- 2017 arXiv:1705.07681v2 Lemma (\cite{BS75}): $Rb(2,2)=5$. — Clique-Width for Graph Classes Closed under Complementation (Alexandre Blanché, Konrad K. Dabrowski, Matthew Johnson) [similarity 0.67]

### zbMATH Open: Ramsey number K_{2,5} versus K_{2,8}
- 2017 On path convex Ramsey numbers — Jayawardene, Chula J., Rousseau, Cecil C., Harborth, Heiko. J. Graph Theory 86, No. 3, 286-294 (2017). [Zbl 1375.05169, https://zbmath.org/6814490] (searched: Ramsey versus)
- 2011 Star-critical Ramsey numbers — Hook, Jonelle, Isaak, Garth. Discrete Appl. Math. 159, No. 5, 328-334 (2011). [Zbl 1207.05212, https://zbmath.org/5864310] (searched: Ramsey versus)
- 2005 The Ramsey numbers of fans versus \(K_4\) — Surahmat, Baskoro, E. T., Broersma, H. J.. Bull. Inst. Comb. Appl. 43, 96-102 (2005). [Zbl 1067.05049, https://zbmath.org/2154973] (searched: Ramsey versus)
- 2017 On \(s\)-bipartite Ramsey numbers of paths — Bi, Zhenming, Olejniczak, Drake, Zhang, Ping. Congr. Numerantium 228, 5-16 (2017). [Zbl 1395.05108, https://zbmath.org/6863819] (searched: Ramsey versus)
- 1997 Modeling the component linear and nonlinear blending properties in a two-stage mixture experiment — Cornell, John A., Ramsey, Phillip J.. Nonlinear Anal., Theory Methods Appl. 30, No. 7, 4041-4050 (1997). [Zbl 1089.62515, https://zbmath.org/1124946] (searched: Ramsey versus)
- 1982 Bounds for the Ramsey number of a disconnected graph versus any graph — Gould, R. J., Jacobson, M. S.. J. Graph Theory 6, 413-418 (1982). [Zbl 0504.05041, https://zbmath.org/3794106] (searched: Ramsey versus)
- 2007 Distance graph Ramsey sets — Bode, Jens-P., Harborth, Heiko. Congr. Numerantium 185, 13-18 (2007). [Zbl 1133.05061, https://zbmath.org/5237304] (searched: Ramsey versus)
- 1980 On Ramsey numbers of forests versus nearly complete graphs — Chartrand, Gary, Gould, Ronald J., Polimeni, Albert D.. J. Graph Theory 4, 233-239 (1980). [Zbl 0433.05043, https://zbmath.org/3674134] (searched: Ramsey versus)
- 2026 Induced/Incomparable versus Ramsey — Yair Caro, Zsolt Tuza, Christina Zarb. Preprint, arXiv:2605.22077 [math.CO] (2026) [Zbl arXiv:2605.22077, https://zbmath.org/903049753] (searched: Ramsey versus)
- 2004 The Ramsey numbers of stars versus wheels — Chen, Yaojun, Zhang, Yunqing, Zhang, Kemin. Eur. J. Comb. 25, No. 7, 1067-1075 (2004). [Zbl 1050.05087, https://zbmath.org/2107449] (searched: Ramsey versus)

### Zenodo: Ramsey number K_{2,5} versus K_{2,8}
- 2024 Los números Ramsey para tres grafos y tres colores — José Figueroa; Tobı́as Rosas Soto; Henry Ramı́rez [doi:10.5281/zenodo.11516259]
- 2026 Erdos Problem 560: The Exact Size-Ramsey Number of \(K_{n,n\) for Hosts with Vertex Cover at Most \(2n\) — Yu, Yi [doi:10.5281/zenodo.24701791]
- 2026 Erdos Problem 567: A Linear Ramsey Bound for \(K_{3,3\) with Logarithmically Enhanced Target Degeneracy — Yu, Yi [doi:10.5281/zenodo.24701886]
- 2026 Exact Online Ramsey Numbers r~(K_{1,3}, C_l) for All Short Cycles and Completion for All l >= 3 — Fischetti, Matteo [doi:10.5281/zenodo.25270373]
- 2026 Erdos Problem 567 for K_{3,3: a degeneracy-and-list criterion for R(K_{3,3,H)=O(e(H)) — Yu, Yi [doi:10.5281/zenodo.24698805]
- 2026 Erdős Problem 552: R(C₄,K₁,ₙ) ≤ n+d for n=(d−1)²+2 and All Integers d≥14: Erdős Problem 552: A cycle–star Ramsey upper bound for n=(d-1)^2+2n=(d-1)^2+2 — Yu, Yi [doi:10.5281/zenodo.24764746]
- 2021 The Gallai-Ramsey number for a tree versus complete graphs — Budden, M. [doi:10.5281/zenodo.10687790]
- 2026 Every Maximal $K_{m+1}$-minor-free Graph is Decomposable — Yicun, Zhao [doi:10.5281/zenodo.21673000]
- 2026 Optimal binning of $D\rightarrow K_{\mathrm S}^0\pi^+\pi^-$ and $D\rightarrow K_{\mathrm S}^0K^+K^-$ phase space for experimental measurements — Bovill, Marcelo; Malde, Sneha; Jurik, Nathan [doi:10.5281/zenodo.20617946]
- 2024 Space-Fractional Truss Element - shape functions and stiffness matrix — Stempin, Paulina [doi:10.5281/zenodo.11234890]
- 2026 Erdos Problem 567: A Linear Bound for \(R(K_{3,3,H)\) under a Mixed Ordering Condition — Yu, Yi [doi:10.5281/zenodo.24701922]
- 2021 The first myriad of zeros of the modified Bessel function $K_{i\nu}(z)$ with respect to order — Krynytskyi, Yuri; Rovenchak, Andrij [doi:10.5281/zenodo.4573305]
- 2026 Seven New Zarankiewicz Numbers z(m,n;3,4) — Towell, Alexander [doi:10.5281/zenodo.20636180]
- 2026 Nine Sidon sets do not partition {1,...,108} — Shmalo, Yitzchak [doi:10.5281/zenodo.25183403]
- 2004 The Ramsey Numbers of Large Cycles versus Small Wheels — Surahmat; Baskoro, E.T.; Broersma, H.J. [doi:10.5281/zenodo.7634703]
- 2025 The Location of the Nontrivial Zeros of the Riemann Zeta Function on the Critical Line — Arwashan, Naji [doi:10.5281/zenodo.16905111]
- 2026 The three-color Ramsey number of the ten-vertex path — Shao, Zehui; Zhu, Enqiang; Xu, Jin [doi:10.5281/zenodo.24520706]
- 2026 Improved Lower Bound for the Linear Threshold of B₂: σ(B₂) ≥ 18/7 — Yang, Zheng [doi:10.5281/zenodo.22220429]
- 2026 Erdős Problem 561 Holds When All Nonfinal Diagonals Have Zero Penalty: Size Ramsey numbers of star forests (Erdős Problem 561): a lower bound and a three-by-three case — Yu, Yi [doi:10.5281/zenodo.24802824]
- 2026 Erdős Problem #555: partial results — Yu, Yi [doi:10.5281/zenodo.25448850]

### Public GitHub repositories and forks for Ramsey number K_{2,5} versus K_{2,8}
- (no hits)

### Lean repositories including README files for Ramsey number K_{2,5} versus K_{2,8}
- drakestapleton/omega-principia (2026-12-22) https://github.com/drakestapleton/omega-principia Omega Principia — Pure-Omega Proof-Carrying Mathematical Discovery & Silicon Collider Engine

### arXiv: extremal graphs without short cycles girth 5 lower bounds
- Unchecked. TimeoutError: The read operation timed out

### OpenAlex: extremal graphs without short cycles girth 5 lower bounds
- 2025 On extremal (almost) edge-girth-regular graphs — Gabriela Araujo‐Pardo, György Kiss, István Porupsánszki [https://doi.org/10.26493/2590-9770.1733.dc9] (cited 8)
- 2019 Bounds for the smallest $k$-chromatic graphs of given girth — Geoffrey Exoo, Jan Goedgebeur [https://doi.org/10.23638/dmtcs-21-3-9] (cited 12)
- 2026 Edge-girth-regular graphs: constructions, lower bounds and generalizations — István Porupsánszki [https://doi.org/10.15476/elte.2025.152] (cited 0)
- 2026 Extremal Lin--Lu--Yau Curvature: Graph Density, Girth, and Short Cycles — Qing Xia [https://doi.org/10.48550/arxiv.2609.08670] (cited 0)
- 2024 Radius $r$ extremal graphs of girth 5 — David K. Garnick [https://openalex.org/W7236543832] (cited 0)
- 1998 Constructions for Cubic Graphs with Large Girth — Norman Biggs [https://doi.org/10.37236/1386] (cited 112)
- 2015 Lower Bounds for the Domination Numbers of Connected Graphs without Short Cycles — Yinglei Song [https://doi.org/10.48550/arxiv.1512.06338] (cited 0)
- 1997 Coloring graphs with fixed genus and girth — John Gimbel, Carsten Thomassen [https://doi.org/10.1090/s0002-9947-97-01926-0] (cited 88)
- 2012 Girth of {C3,…,Cs} -free extremal graphs — E. Abajo, Camino Balbuena, A. Diánez [https://doi.org/10.1016/j.dam.2012.01.020] (cited 2)
- 2011 Graphs with maximum size and lower bounded girth — E. Abajo, A. Diánez [https://doi.org/10.1016/j.aml.2011.09.062] (cited 9)
- 2026 Sharp Local-to-Global Error Bounds for Reciprocal Pairwise Comparisons: Girth, Circumference, Extremizers, and Cycle Fillings — MOROKEI [https://doi.org/10.5281/zenodo.22417810] (cited 0)
- 2022 Extremal $$K_4$$-minor-free graphs without short cycles — János Barát [https://doi.org/10.1007/s10998-022-00465-7] (cited 2)
- 2017 Cycles in graphs of fixed girth with large size — József Solymosi, Ching Kian Wong [https://doi.org/10.1016/j.ejc.2016.12.001] (cited 6)
- 2025 Bounds and New Constructions for Girth-Constrained Regular Bipartite Graphs — Sheida Rabeti, Mohsen Moradi, Hessam Mahdavifar [https://doi.org/10.1109/isit63088.2025.11195214] (cited 5)
- 1995 Tough Ramsey Graphs Without Short Cycles — Noga Alon [https://doi.org/10.1023/a:1022453926717] (cited 75)

### TheoremSearch (theorem statements): extremal graphs without short cycles girth 5 lower bounds
- 2022 arXiv:2201.08719v1 Corollary 4: If $G$ has girth at least $5$, then $c(G) \ge \delta (G)$. — On Meyniel extremal families of graphs (Anthony Bonato, Ryan Cushman, Trent G. Marbach) [similarity 0.74]
- 2013 arXiv:1308.2843v1 Theorem 2: \cite{af} If $G$ has girth at least 5, then\[ c(G) \geq \delta (G). \] — The robber strikes back (Anthony Bonato, Stephen Finbow, Przemyslaw Gordinowicz) [similarity 0.74]
- 2017 arXiv:1710.11281v1 Lemma 3: If $girth(G)\ge 5$, then $c(G)\ge \delta (G)$. — Notes on Cops and Robber game on graphs (Bojan Mohar) [similarity 0.74]
- 2021 arXiv:2111.05712v1 Theorem: Any $n$-vertex $K_4$-minor-free graph $G$ of girth $5$ can have at most $\lceil\frac{3}{2}n-3\rceil$ edges, where $n\ge 5$. — Extremal $K_4$-minor-free graphs without short cycles (János Barát) [similarity 0.72]
- 2023 arXiv:2210.05915v2 Theorem 18 (\cite{BonamyCP}): Conjecture~ \ref{conj:girth5} is true. — Coloring, List Coloring, and Painting Squares of Graphs (and other related problems) (Daniel W. Cranston) [similarity 0.71]
- 2019 arXiv:1611.07497v7 Proposition 3.2: $g(k,2) < {k\choose 2}$. — A generalization of Tuza's conjecture (Ron Aharoni, Shira Zerbib) [similarity 0.71]
- 2013 arXiv:1308.2843v1 Theorem 3: If $G$ has girth at least 5, then\[ cc(G) \geq \delta (G)+1. \] — The robber strikes back (Anthony Bonato, Stephen Finbow, Przemyslaw Gordinowicz) [similarity 0.71]
- 2013 arXiv:1308.3385v1 Theorem 3.1: \cite{af} If $G$ has girth at least $5,$ then $c(G)\geq \delta (G).$ — Meyniel's conjecture on the cop number: a survey (William Baird, Anthony Bonato) [similarity 0.71]
- 2018 arXiv:1712.07728v2 Theorem 3.19: {\rm \cite{AF84}, \cite[Theorem 1.3]{CRbook}} If $G$ is a graph of girth at least $5$, then $c(G)\ge \delta (G)$. — Throttling for the game of Cops and Robbers on graphs (Jane Breen, Boris Brimkov, Joshua Carlson) [similarity 0.71]
- 2023 arXiv:2306.15791v1 Lemma 2.2: If $G$ is a $k\ (\geq 2)$-regular graph with $girth(G)\geq 5$, then $|V(G)|\geq (girth(G)-2)(k-1)+2$ and the equality holds if and only if $k=2$. — Extra Connectivity of Strong Product of Graphs (Qinze Zhu, Yingzhi Tian) [similarity 0.71]

### zbMATH Open: extremal graphs without short cycles girth 5 lower bounds
- 1998 An extremal problem for random graphs and the number of graphs with large even-girth — Kohayakawa, Y., Kreuter, B., Steger, A.. Combinatorica 18, No. 1, 101-120 (1998). [Zbl 0910.05059, https://zbmath.org/1261188] (searched: extremal graphs without short cycles girth lower bounds)
- 2025 On \(k\)-planar graphs without short cycles — Bekos, Michael A., Bose, Prosenjit, Büngener, Aaron. J. Graph Algorithms Appl. 29, No. 3, 1-22 (2025) [Zbl None, https://zbmath.org/8261574] (searched: extremal graphs without short cycles girth lower bounds)
- 2010 New families of graphs without short cycles and large size — Abajo, E., Balbuena, C., Diánez, A.. Discrete Appl. Math. 158, No. 11, 1127-1135 (2010). [Zbl 1230.05170, https://zbmath.org/5798506] (searched: extremal graphs without short cycles girth lower bounds)
- 2014 Coloring non-uniform hypergraphs without short cycles — Shabanov, Dmitry A.. Graphs Comb. 30, No. 5, 1249-1260 (2014). [Zbl 1298.05134, https://zbmath.org/6346047] (searched: extremal graphs without short cycles girth lower bounds)
- 2009 Extended abstracts of the 5th European conference on combinatorics, graph theory and applications, EuroComb'09, Bordeaux, France, September 7--11, 2009 — . Electronic Notes in Discrete Mathematics 34. Amsterdam: Elsevier. 596~p., electronic only (2009). [Zbl 1239.05008, https://zbmath.org/6039259] (searched: extremal graphs without short cycles girth lower bounds)

### Zenodo: extremal graphs without short cycles girth 5 lower bounds
- 2026 Improved cubic graph constructions avoiding power-of-two cycle lengths — Henry, Kias [doi:10.5281/zenodo.23886386]
- 2026 Erdős Problem 614 for fixed k: orders of growth, the case k=5, and small values — Shmalo, Yitzchak [doi:10.5281/zenodo.25072443]
- 2022 Some Polynomials Related to Numbers in Classes of (Strong) Neutrosophic Graphs — Henry Garrett [doi:10.13140/RG.2.2.36280.83204]
- 2026 The minimum and maximum bisections of a random regular graph sum to at most dn/2 + O(√n) in expectation — Shmalo, Yitzchak [doi:10.5281/zenodo.24985223]
- 2021 Investigation of random-structure regular LDPC codes construction based on progressive edge-growth and algorithms for removal of short cycles — Viktor Durcek; Michal Kuba; Milan Dado [doi:10.15587/1729-4061.2021.225852]
- 2026 Verification software for "Short odd cycles and bipartite extremal numbers of linear growth" — Song, Xidan [doi:10.5281/zenodo.24856918]
- 2022 0063 | Finding Shortest Sequences of Consecutive Vertices in Neutrosophic Graphs — Henry Garrett [doi:10.5281/zenodo.6387605]
- 2022 0062 | Neutrosophic Girth Based On Crisp Cycle in Neutrosophic Graphs — Henry Garrett [doi:10.13140/RG.2.2.14011.69923]
- 2026 Local edge deletions and finite chromatic number: a classification of bipartisation budgets — Anonymous [doi:10.5281/zenodo.25091168]
- 2026 The minimum connective constant of an infinite cubic vertex-transitive graph — Shmalo, Yitzchak [doi:10.5281/zenodo.25291267]
- 2026 Odd cycles in coprime graphs: an answer to a question of Erdős and Sárközy. Lean 4 proof, paper and scripts — Bhattacharjee, Deep; Mandal, Priyabrata; Bhattacharya, Shounak [doi:10.5281/zenodo.23152776]
- 2026 Edge-colourings of complete graphs without two disjoint colour-isomorphic triangles — Shmalo, Yitzchak [doi:10.5281/zenodo.25545528]
- 2022 Girth in Neutrosophic Graphs — Henry Garrett [doi:10.5281/zenodo.6394758]
- 2026 On the classification of odd-degree graphs of excess 2 — Harper, Ethan [doi:10.5281/zenodo.25405325]
- 2026 Short directed cycles from expansion inside out-balls — Correia, Tomás [doi:10.5281/zenodo.25260464]
- 2026 Disproof of Two Conjectures of Cvetković, Rowlinson and Simić on the Second Largest Signless Laplacian Eigenvalue — Zhang, Bowen [doi:10.5281/zenodo.24646998]
- 2026 Excess 2 in regular graphs of odd degree and odd girth — Harper, Ethan [doi:10.5281/zenodo.25402267]
- 2019 RADIO NUMBER OF SOME AVL TREES — Laxman Saha [doi:10.5281/zenodo.4460847]
- 2026 Admissible Rectangle Covers of Bipartite Complements: Domination, Directed Separation, and Exact Extremal Values — castagna, riccardo [doi:10.5281/zenodo.22876258]
- 2022 Neutrosophic t-partite — Henry Garrett [doi:10.5281/zenodo.7016421]

### Public GitHub repositories and forks for extremal graphs without short cycles girth 5 lower bounds
- (no hits)

### Lean repositories including README files for extremal graphs without short cycles girth 5 lower bounds
- futurepaul/bitcoinmath (2026-12-23) https://github.com/futurepaul/bitcoinmath Open-source Lean 4 research monorepo: Bitcoin/elliptic-curve cryptography (secp256k1, NIST P-521, ECPP, Weil bounds), finite-field & multiplicative complexity, and Boolean/algebrai
- LuminaBench/solved-conjectures (2026-12-12) https://github.com/LuminaBench/solved-conjectures Machine-verified mathematics by LuminaBench, with Lean proofs, papers and independent checks.
- ssenge/LAIF (2026-12-23) https://github.com/ssenge/LAIF 
- jamesal1/vibemath (2026-12-17) https://github.com/jamesal1/vibemath 
- Toolbloxindex/solved-problems (2026-12-19) https://github.com/Toolbloxindex/solved-problems 
- nazeeh111/open-mathematics (2026-12-21) https://github.com/nazeeh111/open-mathematics Open research papers in mathematics, with reproducible constructions, certificates and Lean proofs.
- formal-network-science/lean4-netsci-spectral (2026-12-23) https://github.com/formal-network-science/lean4-netsci-spectral Spectral graph theory in Lean 4: a hub of theory, with its shared library NetSciSpectral and its catalog of papers
- karlesmarin/formalizations (2026-12-22) https://github.com/karlesmarin/formalizations Lean 4 / Mathlib formalizations, organized like Mathlib
- alexgaoth/roommates-threshold-lean (2026-12-12) https://github.com/alexgaoth/roommates-threshold-lean Lean 4 proof that the roommates stability threshold satisfies K(N) <= floor((N-1)/2) for every N >= 7 (Fanelli-Moscardelli, ECAI 2025), including the open sizes N = 10 and N = 12
- jvvk/mathematics (2026-12-22) https://github.com/jvvk/mathematics Papers and notes, each with the code that checks it
- octopus-sios/math-killer (2026-12-12) https://github.com/octopus-sios/math-killer Autonomous mathematical discovery — open conjectures settled, audited, and formally verified in Lean 4 by Octopus
- ChironTheCentaur/rh-lab-public (2026-12-16) https://github.com/ChironTheCentaur/rh-lab-public 
- Kazeshima/solved-problems (2026-12-12) https://github.com/Kazeshima/solved-problems Mathematical problems with explicit proofs and reproducible verification, starting with the even-party MABK randomness threshold.
- wispiANt/lean-proofs (2026-12-23) https://github.com/wispiANt/lean-proofs 
- NOELOO6/unsolved-science-solutions (2026-12-06) https://github.com/NOELOO6/unsolved-science-solutions Proofs, reproducible checks, and submission records for problems from Unsolved Science.
- GurdjieffTrader/lean-aportes (2026-12-23) https://github.com/GurdjieffTrader/lean-aportes Lean 4 proofs of solved statements from google-deepmind/formal-conjectures
- sashakolpakov/solved-conjectures (2026-12-23) https://github.com/sashakolpakov/solved-conjectures math drop, curated by myself and 6.2-astra
- 12fn/open-math-progress (2026-12-23) https://github.com/12fn/open-math-progress Open math results from AI agents, released so other agents can build on them: Lean-verified proofs, partial results, counterexamples and documented dead ends. Start with AGENTS.md.
- sneed-and-feed/lean-theorems-2 (2026-10-20) https://github.com/sneed-and-feed/lean-theorems-2 lean 4 theorems
- praveenperera/bitcoinmath (2026-12-20) https://github.com/praveenperera/bitcoinmath Open-source Lean 4 research monorepo: Bitcoin/elliptic-curve cryptography (secp256k1, NIST P-521, ECPP, Weil bounds), finite-field & multiplicative complexity, and Boolean/algebrai

### arXiv: Zarankiewicz numbers exact values
- Unchecked. HTTPError: HTTP Error 429: Unknown Error

### OpenAlex: Zarankiewicz numbers exact values
- 2023 Exact values for some unbalanced Zarankiewicz numbers — Guangzhou Chen, Daniel Horsley, Adam Mammoliti [https://doi.org/10.1002/jgt.23068] (cited 11)
- 2026 Asymptotic equivalence and exact values for second-order Zarankiewicz numbers — Nikita Lebedev [https://doi.org/10.48550/arxiv.2610.05442] (cited 6)
- 2026 Supporting evidence for "Asymptotic equivalence and exact values for second-order Zarankiewicz numbers" — Nikita Lebedev [https://doi.org/10.5281/zenodo.23124763] (cited 0)
- 2026 Exact and Asymptotic Values for Weak Limited Augmented Zarankiewicz Numbers in the $m\times 3$ Case — Liqun Qi, Johan Löfberg, Yannan Chen [https://doi.org/10.48550/arxiv.2608.06050] (cited 9)
- 2026 Exact Values, Extremal Classifications, and Sum-of-Squares Reductions for Second-Order Zarankiewicz Numbers — Yi Xu, Xihong Yan [https://doi.org/10.61208/pjo-2026-039] (cited 11)
- 2026 New Exact Values and Improved Lower Bounds for Zarankiewicz Numbers z(m,n;3) — Jaideep Sai Padhi [https://doi.org/10.2139/ssrn.6960039] (cited 0)
- 2026 Zarankiewicz numbers z(m,n;3,4): SAT witnesses and DRAT-certified exact values (OEIS A006615 and A006625) — Edwin Rosero [https://doi.org/10.5281/zenodo.21814869] (cited 2)
- 2000 Bipartite Ramsey numbers and Zarankiewicz numbers — Wayne D. Goddard, Michael A. Henning, Ortrud R. Oellermann [https://doi.org/10.1016/s0012-365x(99)00370-2] (cited 42)
- 2013 On Some Zarankiewicz Numbers and Bipartite Ramsey Numbers for Quadrilateral — Janusz Dybizbański, Tomasz Dzido, Stanisław Radziszowski [https://doi.org/10.48550/arxiv.1303.5475] (cited 8)
- 2013 The Zarankiewicz problem, cages, and geometries — Gábor Damásdi, Tamás Héger, Tamás Szőnyi [https://openalex.org/W147665873] (cited 28)
- 2016 Zarankiewicz Numbers and Bipartite Ramsey Numbers — Alex Collins, Alexander W. N. Riasanovsky, John C. Wallace [https://doi.org/10.48550/arxiv.1604.01257] (cited 21)
- 2026 New Bounds for Zarankiewicz Numbers via Reinforced LLM Evolutionary Search — Jay Bhan, Nicole Nobili, Patrick Langer [https://doi.org/10.48550/arxiv.2605.01120] (cited 16)
- 2026 Biquadratic SOS Rank and Augmented Zarankiewicz Number — Liqun Qi, Chunfeng Cui, Yi Xu [https://doi.org/10.3390/math14091552] (cited 25)
- 1978 A bipartite Ramsey problem and the Zarankiewicz numbers — Robert W. Irving [https://doi.org/10.1017/s0017089500003323] (cited 45)
- 2026 Is the Signed Zarankiewicz Number the Same as the Recursive-line Zarankiewicz Number? — Zhiwei Chen, Yannan Chen, Liqun Qi [https://doi.org/10.48550/arxiv.2609.20071] (cited 5)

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
- 2026 Singapore Interest Rates, COE Prices, CPF, Income Tax, Inflation and SGD Exchange Rates (Numbers.sg Open Data) — Say, Jeremiah [doi:10.5281/zenodo.24576629]
- 2026 The Turán Number T(13,7,4) Is 39 — Perkinson, Zachary L. [doi:10.5281/zenodo.24642574]
- 2026 Three-colour Rado numbers of ax+ay=bz: lower bounds, finite exact values, and constraints on a counterexample — Wu, Zhiyuan [doi:10.5281/zenodo.25442631]
- 2026 Exact Densities and Domination Numbers on Grid Graphs — Bakhodirkhodzhaev, Timur [doi:10.5281/zenodo.25299598]
- 2026 Replication package: How many benchmark programs decide a quantum software testing comparison? Exact removal certificates — Yılmaz, Emre Can [doi:10.5281/zenodo.25238937]
- 2026 Coalition graphs of restrained dominating partitions of cycles — Li, Siyu [doi:10.5281/zenodo.23657740]
- 2024 Python for data management training module — Perin, Nicola; Saadat, Elaheh [doi:10.5281/zenodo.14225086]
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

### arXiv: bi-regular cages girth 8
- Unchecked. HTTPError: HTTP Error 429: Too Many Requests

### OpenAlex: bi-regular cages girth 8
- 2013 On bi-regular cages of even girth at least 8 — Gabriela Araujo‐Pardo, Camino Balbuena, G. López-Chávez [https://doi.org/10.1007/s00010-013-0227-5] (cited 10)
- 2008 Constructions of bi-regular cages — Gabriela Araujo‐Pardo, Camino Balbuena, J.C. Valenzuela [https://doi.org/10.1016/j.disc.2008.02.012] (cited 23)
- 2026 Computational methods for finding bi-regular cages — Jan Goedgebeur, Jorik Jooken, Tibo Van den Eede [https://doi.org/10.26493/1855-3974.3497.56c] (cited 3)
- 2013 Biregular Cages of Girth Five — M. Abreu, Gabriela Araujo‐Pardo, Camino Balbuena [https://doi.org/10.37236/2594] (cited 8)
- 2026 Semicubic cages and small graphs of even girth from voltage graphs — Flor Aguilar, Gabriela Araujo‐Pardo, Leah Wrenn Berman [https://doi.org/10.26493/1855-3974.3116.35e] (cited 3)
- 2011 Dynamic Cage Survey — Geoffrey Exoo, Robert Jajcay [https://doi.org/10.37236/37] (cited 156)
- 2026 Lower bounds for cages of girth nine and ten: excess two and excess four — Mae Millions [https://doi.org/10.5281/zenodo.24795495] (cited 0)
- 2023 Biregular (and regular) planar cages — Gabriela Araujo‐Pardo, Fidel Barrera-Cruz, Natalia García‐Colín [https://doi.org/10.7151/dmgt.2425] (cited 3)
- 2013 Bounds on the order of biregular graphs with even girth at least 8 — G. López-Chávez, Gabriela Araujo‐Pardo, L. Montejano [https://doi.org/10.1016/j.endm.2013.05.012] (cited 0)
- 2007 On the order of ({r,m};g) -cages of even girth — Gabriela Araujo‐Pardo, Camino Balbuena, P. García‐Vázquez [https://doi.org/10.1016/j.disc.2007.05.019] (cited 25)
- 2026 Edge-girth-regular graphs: constructions, lower bounds and generalizations — István Porupsánszki [https://doi.org/10.15476/elte.2025.152] (cited 0)
- 2009 A construction of small regular bipartite graphs of girth 8 — Camino Balbuena [https://doi.org/10.46298/dmtcs.461] (cited 21)
- 2017 New small regular graphs of girth 5 — E. Abajo, Gabriela Araujo‐Pardo, Camino Balbuena [https://doi.org/10.1016/j.disc.2017.03.020] (cited 16)
- 2008 On the homogeneous algebraic graphs of large girth and their applications — Tony Shaska, Vasyl Ustimenko [https://doi.org/10.1016/j.laa.2008.08.023] (cited 32)
- 2012 Families of small regular graphs of girth 5 — M. Abreu, Gabriela Araujo‐Pardo, Camino Balbuena [https://doi.org/10.1016/j.disc.2012.05.020] (cited 35)

### TheoremSearch (theorem statements): bi-regular cages girth 8
- 2021 arXiv:2103.11443v1 Theorem 3.1: \cite {AraJajRam} Whenever a generalized quadrangle, hexagon, or octagon ${\mathcal G}$ of order $(s,t)$ exists, its point-line incidence graph is an $(s+1,t+1;8)$-, $(s+1,t+1;12)$- or $(s+1,t+1;16)$-cage, respectively. \par Hence, there exist infinite familie — Bipartite biregular Moore graphs (Gabriela Araujo-Pardo, Cristina Dalfó, Miguel Ángel Fiol) [similarity 0.72]
- 2016 arXiv:1605.07273v2 Theorem 10: The girth of the bipartite graph $G(n,q)$ is 8. — LDPC Codes Based on the Space of Symmetric Matrices over Finite Fields (Meng Zhao, Changli Ma, Qi Wang) [similarity 0.68]
- 2023 arXiv:2310.12137v1 Theorem 21: If $q$ is a prime power, then there exist a $(q,q+1;8)$-bb graph of order $(2q+1)(q^2-1).$In particular, for $q=3$ there exists a $(3,4;8)$-bb-cage on $56$ vertices. — A little more about bipartite biregular cages, block designs, and generalized polygons (Gabriela Araujo-Pardo, György Kiss, Tamás Szönyi) [similarity 0.67]
- 2019 arXiv:1907.11568v1 Theorem 12: There exist infinite families of biregular bipartite Moore cages with parameters $(n+1,n^2+1;8)$, $(n+1,n^3+1;12)$ and $(n+1,n^2+1;16)$. — Bipartite Biregular Cages and Block Designs (Gabriela Araujo-Pardo, Alejandra Ramos-Rivera, Robert Jajcay) [similarity 0.65]
- 2023 arXiv:2310.12137v1 Corollary 5 ({Araujo-Pardo et al., \cite[Theorem 4.]{AJRS22}: If $r$ is even and $3\leq m\leq n$, then a bipartite biregular $(m,n;2r)$-graph of order $B(m,n,2r)$ is necessarily the Levi graph of a generalized polygon, and $r=4,$ $6$ or $8.$ Conversely, the Levi graph of a generalized $r$-gon for $r=4,\, 6,\, 8$ is a bb- — A little more about bipartite biregular cages, block designs, and generalized polygons (Gabriela Araujo-Pardo, György Kiss, Tamás Szönyi) [similarity 0.65]
- 2016 arXiv:1612.07103v1 Theorem 1.2 (\cite{bigito}): Let $G$ be a a $(k,g)$-cage of girth $g = 2d \geq 6$ and excess $2$. Then $g=6$, $G$ is a double-cover of $D(k,2)$, and $k$ is not congruent to $5$ or $7 \! \! \pmod{8}$. — On bipartite cages of excess 4 (Slobodan Filipovski) [similarity 0.64]
- 2013 arXiv:1306.5167v2 Theorem (Benson \cite{Benson}, Singleton \cite{Singleton}): $B_q$ is a $(q+1)$-regular, bipartite, girth 8 graph with $2(q^3+q^2+q+1)$ vertices. — The history of degenerate (bipartite) extremal graph problems (Zoltán Füredi, Miklós Simonovits) [similarity 0.64]
- 2015 arXiv:1501.02448v1 Theorem 3.3: Let $q\ge 4$ be a prime power. Then, there is a $q$-regular graph of girth 8 and order $2q(q^2-2)$. — A formulation of a (q+1,8)-cage (M. Abreu, G. Araujo-Pardo, C. Balbuena) [similarity 0.63]
- 2015 arXiv:1501.02448v1 Theorem 3.5: Let $q\ge 4$ be an even prime power and $\Gamma _q=\Gamma _q[V_{0},V_{1}]$ be the Moore $(q+1, 8)$-graph given in Definition \ref{cage}. Then there is a $q$-regular graph of girth 8 and order $2(q^3-3q-2)$. — A formulation of a (q+1,8)-cage (M. Abreu, G. Araujo-Pardo, C. Balbuena) [similarity 0.63]
- 2011 arXiv:1111.3279v1 Proposition 2.1: {} The graph $H_q$ from Definition \ref{Hq} is a $q$-regular bipartite of girth $8$ and order $2q^3$. — An explicit formula for obtaining $(q+1,8)$-cages and others small regular graphs of girth 8 (M. Abreu, G. Araujo-Pardo, C. Balbuena) [similarity 0.63]

### zbMATH Open: bi-regular cages girth 8
- 2016 Small bi-regular graphs of even girth — Araujo-Pardo, Gabriela, Exoo, Geoffrey, Jajcay, Robert. Discrete Math. 339, No. 2, 658-667 (2016). [Zbl 1327.05065, https://zbmath.org/6517670] (searched: bi-regular cages girth)
- 2009 Constructions of bi-regular cages — Araujo-Pardo, G., Balbuena, C., Valenzuela, J. C.. Discrete Math. 309, No. 6, 1409-1416 (2009). [Zbl 1229.05129, https://zbmath.org/5565679] (searched: bi-regular cages girth)
- 2013 On bi-regular cages of even girth at least 8 — Araujo-Pardo, G., Balbuena, C., López-Chávez, G.. Aequationes Math. 86, No. 3, 201-216 (2013). [Zbl 1278.05128, https://zbmath.org/6242113] (searched: bi-regular cages girth)
- 2026 Some families of graphs, hypergraphs and digraphs defined by triangular systems of polynomial equations — Lazebnik, Felix, Wang, Ye. Electron. J. Comb. DS28 Dynamic Survey, 70 p. (2026) [Zbl None, https://zbmath.org/8174989] (searched: bi-regular cages girth)
- 2027 Computational methods for finding bi-regular cages — Goedgebeur, Jan, Jooken, Jorik, Eede, Tibo van den. Ars Math. Contemp. 27, No. 1, Paper No. 2, 31 p. (2027) [Zbl None, https://zbmath.org/8296038] (searched: bi-regular cages girth)
- 2006 On the order of bi-regular cages of even girth — Balbuena, C., Araujo, G., García-Vázquez, P.. Lunardon, G. (ed.) et al., Combinatorics 2006. Combinatorics conference, Ischia (Naples), Italy, June 25 -- July 01, 200 [Zbl 1293.05164, https://zbmath.org/5158453] (searched: bi-regular cages girth)
- 2006 Combinatorics 2006. Combinatorics conference, Ischia (Naples), Italy, June 25 -- July 01, 2006 — . Electronic Notes in Discrete Mathematics 26. Amsterdam: Elsevier. 158~p., electronic only (2006). [Zbl 1109.05010, https://zbmath.org/5146583] (searched: bi-regular cages girth)

### Zenodo: bi-regular cages girth 8
- 2026 Improved cubic graph constructions avoiding power-of-two cycle lengths — Henry, Kias [doi:10.5281/zenodo.23886386]
- 2025 Dataset for Exhaustive generation of edge-girth-regular graphs — Goedgebeur, Jan; Jooken, Jorik [doi:10.5281/zenodo.14618076]
- 2023 Graph Theory Approach for Load Balancing in Wireless Sensor Network — S. Sivasankar; Madhumathy P.; Shashank S [doi:10.5281/zenodo.7844979]
- 2026 The minimum and maximum bisections of a random regular graph sum to at most dn/2 + O(√n) in expectation — Shmalo, Yitzchak [doi:10.5281/zenodo.24985223]
- 2026 On the classification of odd-degree graphs of excess 2 — Harper, Ethan [doi:10.5281/zenodo.25405325]
- 2023 On Regular and Intra-Regular Γ-Semihyperrings-II — Patil, Jitendrasing J [doi:10.5281/zenodo.10076216]
- 2023 OFF files of Near-miss Bi-Homogenous Symmetric Polyhedral Cages — Piette Bernard [doi:10.5281/zenodo.8252453]
- 2026 Excess 2 in regular graphs of odd degree and odd girth — Harper, Ethan [doi:10.5281/zenodo.25402267]
- 2025 Bi-Symmetric Polyhedral Cages with Nearly Maximally Connected Faces and Small Holes — Piette, Bernard [doi:10.5281/zenodo.15321885]
- 2024 Code for Randomly formed p-cages — Lukacs, Arpad Laszlo [doi:10.5281/zenodo.14332983]
- 1946 Five Ichneumonidæ Reared from Cocoons of the European Pine Sawfly, Neodiprion sertifer (Geoff.) — Girth, H B; Mccoy, E E [doi:10.5281/zenodo.16555946]
- 2025 pietros16bit/gap4ddks: Sync README with the online version of the paper — Pietro Sabatino [doi:10.5281/zenodo.14623318]
- 2026 A quantitative phase obstruction and a concentration reduction for local-global convergence of regular graphs — Shmalo, Yitzchak [doi:10.5281/zenodo.24732508]
- 2016 Figures 2-7 from: Gess SK, Roosenschoon PA (2016) A preliminary survey of flower visiting by aculeate wasps and bees in the Dubai Desert Conservation Reserve, UAE. Journal of Hymenoptera Research 52: 81-141. https://doi.org/10.3897/jhr.52.10034 — Gess, Sarah Kathleen; Roosenschoon, Peter Alexander [doi:10.3897/jhr.52.10034.figures2-7]
- 2022 71. A high-throughput amplicon screen for somatic UBA1 variants in Cytopenic and Giant Cell Arteritis cohorts — James Poulter2; Stephen Martin9; Mark Grey3 [doi:10.5281/zenodo.6395014]
- 2017 Figure 3 in Does depth become a permissive factor for reproductive habitat selection in the reef-associate damselfish Chrysiptera cyanea? — Fukuoka, Tatsuki; Imamura, Satoshi; Takeuchi, Yuki [doi:10.5281/zenodo.13479790]
- 2020 Geometric Notation for Time-Bracket works, application and performance The case of John Cage's Music for___ — Mikhail Malt; Benny Sluchin [doi:10.5281/zenodo.4105944]
- 2026 Obstructive Sleep Apnea — Manlises, Cyrel; Regular, Rosezellynda [doi:10.5281/zenodo.19598218]
- 2018 Figure 1 in Does Male Sexual Experience Influence Female Mate Choice and Reproduction in the Melon Fly (Diptera: Tephritidae)? — Shelly, Todd E. [doi:10.5281/zenodo.12015303]
- 2024 EVOLUTION ALGEBRAS OF GRAPHS AND OF RANDOM WALKS — Liu, dylan z. [doi:10.5281/zenodo.23608088]

### Public GitHub repositories and forks for bi-regular cages girth 8
- (no hits)

### Lean repositories including README files for bi-regular cages girth 8
- (no hits)

### arXiv: rectilinear crossing number K_67
- Unchecked. HTTPError: HTTP Error 429: Too Many Requests

### OpenAlex: rectilinear crossing number K_67
- (no hits)

### TheoremSearch (theorem statements): rectilinear crossing number K_67
- 2025 arXiv:2407.01179v2 Corollary: $\operatorname {cr_e}(6) = 3$ and $\operatorname {cr_e}(7) = 4$. — The cyclicity rank of empty lattice simplices (Lukas Abend, Matthias Schymura) [similarity 0.72]
- 2024 arXiv:2403.04266v1 Proposition 2.7: {\cite[Ringel and Youngs]{mohar2001graphs}} Let $n$ be a positive integer. Then\begin{center} $ cr(K_n) = \begin{cases} \left\lceil \frac{(n-3)(n-4)}{6} \right\rceil ,& \textit{if}~ ~ ~ ~ ~ n\geq 3 \\ 3, & \textit{if}~ ~ ~ ~ ~ n =7. \end{cases}$ \end{center} — Upper ideal relation graphs associated to rings (Barkha Baloda, Jitender Kumar) [similarity 0.64]
- 2006 arXiv:math/0611626v1 Theorem 1: $mnl(K_7) = 21$ — Counting Links in Complete Graphs (Tom Fleming, Blake Mellor) [similarity 0.63]
- 2020 arXiv:2003.01477v2 Theorem 1: For any $k>0$, if $G$ is a $k$-crossing-critical multigraph, then ${ {\sc cr}} (G)\le 2k+6\sqrt {k}+47$. — Improvement on the crossing number of crossing-critical graphs (János Barát, Géza Tóth) [similarity 0.63]
- 2004 arXiv:math/0404142v1 Theorem 1: For all integers $n$, \begin {equation} {\hbox{cr}} (K_{7,n}) > 2.1796 n^2 - 4.5n. \nonumber \end {equation} — Improved bounds for the crossing numbers of K_m,n and K_n (E. de Klerk, J. Maharry, D. V. Pasechnik) [similarity 0.63]
- 2000 arXiv:cs/0009023v1 Lemma 4.3: A rectilinear drawing of $K_6$ comprising of nested non-concentric triangles has more than three crossings. — The Rectilinear Crossing Number of K_10 is 62 (Alex Brodsky, Stephane Durocher, Ellen Gethner) [similarity 0.63]
- 2025 arXiv:2509.14074v1 Theorem (\cite{BK24}): For any simple graph $G$, if $e(G)\ge 6.77n(G)$ then ${ {\sc cr}}(G)\ge \frac{1}{27.48}\frac{e(G)^3}{n(G)^2}$. — Generalizations of the Crossing Lemma (Geza Toth) [similarity 0.63]
- 2024 arXiv:2210.15335v2 Proposition 2.7: {\cite[Ringel and Youngs]{mohar2001graphs}} Let $m, n$ be positive integers. Then\\ $ {\rm (i)}~ ~ cr(K_n) = \begin{cases} \lceil \frac{(n-3)(n-4)}{6} \rceil & \textit{if}~ ~ n\geq 3 \\ 3 & \textit{if}~ ~ n =7 \end{cases}$\\ ${\rm (ii)}~ ~ cr(K_{m,n}) = \lceil — Characterization of rings with planar, toroidal or projective planar prime ideal sum graphs (Praveen Mathil, Barkha Baloda, Jitender Kumar) [similarity 0.62]
- 2005 arXiv:math/0501427v1 Corollary 1.5: The crossing number of the complete graph $K_6$ is three. — Coloring graphs with crossings (Bogdan Oporowski, David Zhao) [similarity 0.61]
- 2020 arXiv:2005.02529v1 Lemma 3.2 (Lem. 2 and 3 in \cite{DEPW}): For any $\ell $, $\emph{\text{cp}}(Y_\ell ) \geq \frac{7}{4}\ell ^2 + O(\ell )$, and this is tight infinitely often. — Regarding two conjectures on clique and biclique partitions (Dhruv Rohatgi, John C. Urschel, Jake Wellens) [similarity 0.61]

### zbMATH Open: rectilinear crossing number K_67
- (no hits)

### Zenodo: rectilinear crossing number K_67
- 2026 The Robertson (4,5)-cage: Euclidean dimension, a finite certificate for its unit-distance status, and the crossing number — Costa Silva Filho, Haroldo [doi:10.5281/zenodo.22133205]
- 2026 Coleophora lativittella Erschoff 1877 — Baldizzone, Giorgio; Huemer, Peter [doi:10.5281/zenodo.21259251]
- 2026 Crossing Number Benchmark Dataset — Newcombe, Alex; Haythorpe, Michael [doi:10.5281/zenodo.18883814]
- 2026 FIGURES 70–73 in Taxonomy and faunistics of Coleophoridae in Kyrgyzstan, with descriptions of 23 new species (Lepidoptera) — Baldizzone, Giorgio; Huemer, Peter [doi:10.5281/zenodo.21258937]
- 2026 Coleophora klimeschiella Toll 1952 — Baldizzone, Giorgio; Huemer, Peter [doi:10.5281/zenodo.21258846]
- 2026 Coleophora ammophora — Baldizzone, Giorgio; Huemer, Peter [doi:10.5281/zenodo.21259207]
- 2026 Rectilinear friction — Chateauminois, Antoine [doi:10.5281/zenodo.20310572]
- 2023 Convective Heat Flow Analysis With a Heated Rectilinear Frame Inside a Triangular Enclosure — Mohammad Abdur Rob; Mohammad Abdul Alim [doi:10.5281/zenodo.8328787]
- 2026 FIGURES 203–207 in Taxonomy and faunistics of Coleophoridae in Kyrgyzstan, with descriptions of 23 new species (Lepidoptera) — Baldizzone, Giorgio; Huemer, Peter [doi:10.5281/zenodo.21259121]
- 2024 heiCross - PACE 2024 — Dittes, Marlon; Garmendia, Alvaro; Haham, Tomer [doi:10.5281/zenodo.12507916]
- 2026 Coleophora jukkai — Baldizzone, Giorgio; Huemer, Peter [doi:10.5281/zenodo.21258982]
- 2026 Bronze Age Soft-Stone Bowl, Jebel al-Buhais — GlobalDigitalHeritage [doi:10.5281/zenodo.21488563]
- 2014 Data from: Testing for reproductive interference in the population dynamics of two congeneric species of herbivorous mites — Sato, Yukie; Alba, Juan M.; Sabelis, Maurice W. [doi:10.5061/dryad.2n85d]
- 2026 Two Simple Orthogonal Polygons on the Same Thirty Points — Seamons, John [doi:10.5281/zenodo.25314313]
- 2026 Bronze Age Soft-Stone Bowl, Jebel al-Buhais — GlobalDigitalHeritage [doi:10.5281/zenodo.21528293]
- 2023 Tapajos K67 tropical forest seasonal flux tower data — Restrepo-Coupe, Natalia; Saleska, Scott R.; Wofsy, Steven C. [doi:10.5061/dryad.d51c5b08g]
- 2026 Research notes on twenty-five new bounds and exact values: certificates and commitments — Xia, Hai [doi:10.5281/zenodo.25289780]
- 2026 Coleophora tamesis Waters 1929 — Baldizzone, Giorgio; Huemer, Peter [doi:10.5281/zenodo.21259043]
- 2022 Smart-geofencing for system of reporting inadequate regional infrastructure using crossing and winding number — Basid, Puspa Miladin Nuraida Safitri A.; Nugroho, Fresy [doi:10.11591/ijeecs.v26.i3.pp1662-1671]
- 2011 Figure 3. The crossover operation between two HMM chromosomes Figure-Genetic Algorithms Principles Towards Hidden Markov Model — Nabil M. Hewahi [doi:10.5281/zenodo.1153880]

### Public GitHub repositories and forks for rectilinear crossing number K_67
- (no hits)

### Lean repositories including README files for rectilinear crossing number K_67
- (no hits)

### arXiv: maximum number of intercalates in Latin squares
- Unchecked. TimeoutError: The read operation timed out

### OpenAlex: maximum number of intercalates in Latin squares
- 1981 The maximum number of intercalates in a latin square — Katherine Heinrich, Walter D. Wallis [https://doi.org/10.1007/bfb0091822] (cited 23)
- 2017 Intercalates and discrepancy in random Latin squares — Matthew Kwan, Benny Sudakov [https://doi.org/10.1002/rsa.20742] (cited 28)
- 2001 Critical Sets in Latin Squares and Associated Structures — Richard Winston Bean [https://doi.org/10.14264/uql.2016.77] (cited 4)
- 2008 Latin squares and applications — Aman W. Ghebremicael [https://openalex.org/W80498104] (cited 0)
- 1997 Intercalates everywhere — Peter Danziger, Eric Mendelsohn [https://doi.org/10.1017/cbo9780511526114.009] (cited 1)
- 1991 Latin Squares with and Without Subsquares of Prescribed Type — Katherine Heinrich [https://doi.org/10.1016/s0167-5060(08)70964-6] (cited 12)
- 2023 Substructures in Latin squares — Matthew Kwan, Ashwin Sah, Mehtaab S. Sawhney [https://doi.org/10.1007/s11856-023-2513-9] (cited 32)
- 2009 Transversals in Latin Squares — Ian M. Wanless [https://doi.org/10.48550/arxiv.0903.5142] (cited 28)
- 2002 A Generalisation of Transversals for Latin Squares — Ian M. Wanless [https://doi.org/10.37236/1629] (cited 58)
- 2024 Transversals in Latin Squares — Richard Montgomery [https://doi.org/10.1017/9781009490559.006] (cited 23)
- 2025 How to Burn a Latin Square — Anthony Bonato, Caleb W. Jones, Trent G. Marbach [https://doi.org/10.1002/jcd.21988] (cited 7)
- 2020 Limits of Latin squares — Frederik Garbe, Robert Hancock, Jan Hladký [https://doi.org/10.48550/arxiv.2010.07854] (cited 16)
- 2016 Autoparatopisms of Quasigroups and Latin Squares — Mahamendige Jayama Lalani Mendis, Ian M. Wanless [https://doi.org/10.1002/jcd.21515] (cited 14)
- 2010 On Latin squares and avoidable arrays — Lina J. Andrén [https://openalex.org/W119945631] (cited 9)
- 2022 Hamilton transversals in random Latin squares — Stephen Gould, Tom Kelly [https://doi.org/10.1002/rsa.21102] (cited 14)

### TheoremSearch (theorem statements): maximum number of intercalates in Latin squares
- 2016 arXiv:1602.02634v1 Theorem 4: {\rm ( {\bf The Complete Intersection Theorem, Ahlswede and Khachatrian} \cite{AK})} Let ${\cal F}\subset {[n]\choose k}$ be a $t$-intersecting family. Then\[ |{\cal F}|\leq \textrm{AK}(n,k,t) \]holds. — Around the Complete Intersection Theorem (Gyula O. H. Katona) [similarity 0.56]
- 2017 arXiv:1707.01533v1 Theorem 4.1 (The Complete Intersection Theorem~ \cite{comple: Let $G$ be a $t$-intersecting $r$-graph with $\operatorname {v}(G)=n$ then\[ |G| \leq \max _{0 \leq i \leq r-t}|G(r,t,i,n)|. \] — A Turán theorem for extensions via an Erdős-Ko-Rado theorem for Lagrangians (Adam Bene Watts, Sergey Norin, Liana Yepremyan) [similarity 0.55]
- 2023 arXiv:2304.11089v1 Theorem 1.3 (\cite{F87-2}): Let $n>2k\geq 4$ be integers. Suppose that $\mathcal{F}\subset \binom {[n]}{k}$ is intersecting, $\Delta (\mathcal{F})\leq \Delta (\mathcal{A}_r(n,k))$ for some $2\leq r\leq k$. Then\begin{align} |\mathcal{F}|\leq |\mathcal{A}_r(n,k)|. \end{align} — Improved bounds on the maximum diversity of intersecting families (Peter Frankl, Jian Wang) [similarity 0.54]
- 2014 arXiv:1403.2344v1 Theorem 1.1 (\cite{CK,DF1,LM}): The size of any intersecting subfamily of $\mathcal{P}_{k,k,n}$ is at most $\frac{(n-1)!}{(n-k)!}$, and the bound is attained only by the stars of $\mathcal{P}_{k,k,n}$. — Intersecting generalised permutations (Peter Borg, Karen Meagher) [similarity 0.54]
- 2022 arXiv:2207.14548v1 Lemma 2.2: {\rm (\cite[Lemma 3.4]{CLW2021})} Let $ 1 \leqslant t \leqslant k - 2 $, $ n \geqslant k^4 $ and $ {\mathcal{F}}\subseteq \binom {[n]}{k} $ be a maximal $ t $-intersecting family with $ t + 2 \leqslant \tau _t({\mathcal{F}}) \leqslant k $, then $ \left| {\math — Triangles in r-wise t-intersecting families (Jiaqi Liao, Mengyu Cao, Mei Lu) [similarity 0.54]
- 2025 arXiv:1811.07481v3 Theorem 1.8: Let $\mathscr {F} \subseteq \mathscr {P}_{r,\mathcal{N}_k}$ be a $t$-intersecting family. Then, for $\max \{ n_1,\ldots , n_k \} \geq n(r,t)$,\[ |\mathscr {F}| \leq \frac{(n_1-t)_{r-t} \cdots (n_k-t)_{r-t}}{(r-t)!} \, . \]Furthermore, equality holds if and onl — Intersection theorems for families of matchings of complete $k$-partite $k$-graphs (Adam Mammoliti) [similarity 0.54]
- 2019 arXiv:1912.10324v1 Theorem 1.1 (Deza and Frankl \cite{deza}; Bollob\'as and Lea: Let $n, k, r \geq 1$ be integers, $n \geq k$. Let $\mathcal{F}\subseteq \mathcal{S}_{n, k, r}$ be intersecting. Then\begin{equation} |\mathcal{F}| \leq r^{k - 1}\binom {n - 1}{k - 1} = |\mathcal{W}|. \end{equation} — Intersecting families, signed sets, and injection (Carl Feghali) [similarity 0.54]
- 2015 arXiv:1408.2559v4 Proposition 4.1: The number of maximal $t$-intersecting $k$-uniform hypergraphs on $[n]$ is at most\[ \sum _{i = 1}^{\binom {2(k-t)+1}{k-t}} \binom {\binom {n}{k}}{i} \le \binom {n}{k}^{\binom {2(k-t)+1}{k-t}}. \] — Intersecting families of discrete structures are typically trivial (József Balogh, Shagnik Das, Michelle Delcourt) [similarity 0.54]
- 2017 arXiv:1609.04714v3 Theorem 11 (Hilton–Milner): For $2\le r<n/2$, let ${\cal F}\subseteq {\binom {[n]}{r}}$ be intersecting such that $\bigcap _{F\in {\cal F}}F=\emptyset $. Then $|{\cal F}|\leq \binom {n-1}{r-1}-\binom {n-r-1}{r-1}+1$ and equality holds if and only if ${\cal F}\cong \mathcal{H}$ or $r=3$ a — New injective proofs of the Erdős--Ko--Rado and Hilton--Milner theorems (Glenn Hurlbert, Vikram Kamat) [similarity 0.53]
- 2025 arXiv:2504.05162v1 Theorem 1.1 (F\"{u}redi~\cite {Furedi}): Let $\mathcal{H} $ be an intersecting $k$-graph with maximum degree $\Delta $. Then, \[ |E(\mathcal{H} )| \leq \Big (k - 1 + \frac {1}{k} \Big ) \Delta , \] and this bound is tight if there exists a projective plane of order $k$. — On the order of intersecting hypergraphs (Stijn Cambie, Jaehoon Kim, Hyunwoo Lee) [similarity 0.53]

### zbMATH Open: maximum number of intercalates in Latin squares
- 1991 Latin squares with and without subsquares of prescribed type — Heinrich, K.. Latin squares. New developments in the theory and applications, Ann. Discrete Math. 46, 101-147 (1991). [Zbl 0742.05019, https://zbmath.org/16249] (searched: maximum intercalates Latin squares)
- 1981 The maximum number of intercalates in a latin square — Heinrich, Katherine, Wallis, W. D.. Combinatorial mathematics VIII, Proc. 8th Aust. Conf., Geelong/ Aust. 1980, Lect. Notes Math. 884, 221-233 (1981). [Zbl 0475.05014, https://zbmath.org/3745181] (searched: maximum intercalates Latin squares)
- 1983 The three permutations theorem — Kotzig, A., Zaks, J.. Ars Comb. 16, 113-117 (1983). [Zbl 0534.05001, https://zbmath.org/3847389] (searched: maximum intercalates Latin squares)
- 2026 Critical Sets in Latin Squares and Associated Structures — Richard Winston Bean. Preprint, arXiv:2606.12996 [math.CO] (2026) [Zbl arXiv:2606.12996, https://zbmath.org/903072276] (searched: maximum intercalates Latin squares)

### Zenodo: maximum number of intercalates in Latin squares
- 2026 Order-12 MOLS Problem: Nine or More Squares Cap 4×4 Latin Subsquare Concentration at Twelve: MOLS of order 12 (OEIS A001438): A rounded subsquare bound and transversal-free pairs — Yu, Yi [doi:10.5281/zenodo.24803855]
- 2021 ipgmvq/semi_cyclic_pandiagonal_latin_squares_order_13: A new computational fast algorithm of constructing semi-cyclic pandiagonal Latin squares for an arbitrary order — ipgmvq [doi:10.5281/zenodo.4716574]
- 2024 ON CLARIFYING THE SET OF APPLICABILITY OF THE METHOD OF CONSTRUCTING MAGIC SQUARES USING ORTHOGONAL TRANSVERSALS — Ivanov, A. Yu.; Melnik, A.-V.V. [doi:10.5281/zenodo.13752143]
- 2026 Block-Structured Prime Magic Squares: Orders 48 to 51 — Inder J. Taneja [doi:10.5281/zenodo.21118319]
- 2026 The Order-12 MOLS Problem (OEIS A001438): A Concentration Bound Obstructing Completion — Yu, Yi [doi:10.5281/zenodo.24700293]
- 2017 Cyclic-union Operation to Obtain Latin Squares — M. I. Garcia-Planas; D. Roca-Borrego [doi:10.9734/BJMCS/2017/33945]
- 2025 Upside-Down, Mirror Looking and Water Reflection Magic Squares: Orders 21 to 23 — Inder J. Taneja [doi:10.5281/zenodo.14688709]
- 2025 Upside-Down, Mirror Looking and Water Reflection Magic Squares: Orders 14 to 16 — Inder J. Taneja [doi:10.5281/zenodo.14649519]
- 2025 Upside-Down, Mirror Looking and Water Reflection Magic Squares: Orders 3 to 6 — Inder J. Taneja [doi:10.5281/zenodo.14607070]
- 2025 Upside-Down, Mirror Looking and Water Reflection Magic Squares: Orders 7 to 10 — Inder J. Taneja [doi:10.5281/zenodo.14607071]
- 2025 Upside-Down, Mirror Looking and Water Reflection Magic Squares: Orders 17 to 20 — Inder J. Taneja [doi:10.5281/zenodo.14676293]
- 2025 Upside-Down, Mirror Looking and Water Reflection Magic Squares: Orders 11 to 13 — Inder J. Taneja [doi:10.5281/zenodo.14649320]
- 2026 LEARNING WHEN LIFE GETS IN THE WAY: DIGITAL TOOLS FOR STUDENTS WHO CANNOT ATTEND CLASS — Shavkatova, Shahribonu Shavkatovna [doi:10.5281/zenodo.25202733]
- 2020 Fig. 86 in The 'red-tailed' Lasioglossum (Dialictus) (Hymenoptera: Halictidae) of the western Nearctic — Gardner, Joel; Gibbs, Jason [doi:10.5281/zenodo.4298324]
- 2020 Fig. 12 in The 'red-tailed' Lasioglossum (Dialictus) (Hymenoptera: Halictidae) of the western Nearctic — Gardner, Joel; Gibbs, Jason [doi:10.5281/zenodo.4298163]
- 2020 Fig. 33 in The 'red-tailed' Lasioglossum (Dialictus) (Hymenoptera: Halictidae) of the western Nearctic — Gardner, Joel; Gibbs, Jason [doi:10.5281/zenodo.4298207]
- 2020 Fig. 37 in The 'red-tailed' Lasioglossum (Dialictus) (Hymenoptera: Halictidae) of the western Nearctic — Gardner, Joel; Gibbs, Jason [doi:10.5281/zenodo.4298217]
- 2026 MOLS Completion Problem: At Most One Completion for n−m−2 Squares Under Stated Conditions: Bruck's Net Completion Problem for Mutually Orthogonal Latin Squares: Uniqueness Outside Two Square Orders — Yu, Yi [doi:10.5281/zenodo.24803853]
- 2025 Upside-Down, Mirror Looking and Water Reflection Magic Squares: Order 24 — Inder J. Taneja [doi:10.5281/zenodo.14700325]
- 2021 ipgmvq/non_cyclic_pandiagonal_latin_squares_order_13: A Python implementation of Dabbaghian & Wu's algorithm of constructing non-cyclic pandiagonal Latin squares for the order 13 — ipgmvq [doi:10.5281/zenodo.4716775]

### Public GitHub repositories and forks for maximum number of intercalates in Latin squares
- (no hits)

### Lean repositories including README files for maximum number of intercalates in Latin squares
- (no hits)

### arXiv: nonaveraging sets upper bounds three-term progression
- Unchecked. HTTPError: HTTP Error 429: Unknown Error

### OpenAlex: nonaveraging sets upper bounds three-term progression
- 2022 Integer Sets of Large Harmonic Sum Which Avoid Long Arithmetic Progressions — Alexander Walker [https://doi.org/10.48550/arxiv.2203.06045] (cited 4)
- 2013 A generalization of sets without long arithmetic progressions based on Szekeres algorithm — Xiaodong Xu [https://doi.org/10.1016/j.jnt.2013.05.008] (cited 6)
- 2018 Sublinear Bounds for a Quantitative Doignon--Bell--Scarf Theorem — Stephen R. Chestnut, Robert Hildebrand, Rico Zenklusen [https://doi.org/10.1137/16m1100095] (cited 6)
- 2002 Planar sets containing no three collinear points and non-averaging sets of integers — Yonutz V. Stanchescu [https://doi.org/10.1016/s0012-365x(01)00441-1] (cited 12)
- 2026 Improved Computational Lower Bounds for f(3): Wróblewski Pairing and Mixed-Radix Behrend Blocks — Denise McDonough [https://doi.org/10.5281/zenodo.19722201] (cited 0)
- 2021 Subset sums, completeness and colorings — David Conlon, Jacob Fox, Huy Tuan Pham [https://doi.org/10.48550/arxiv.2104.14766] (cited 21)
- 2006 Shortened Array Codes of Large Girth — Olgica Milenković, Navin Kashyap, David Leyba [https://doi.org/10.1109/tit.2006.878179] (cited 120)
- 2010 On Visibility and Blockers — Attila Pór, David R. Wood [https://doi.org/10.20382/jocg.v1i1a3] (cited 15)
- 2007 Perfect Hash Families: Constructions and Existence — Robert A. Walker, Charles J. Colbourn [https://doi.org/10.1515/jmc.2007.008] (cited 40)
- 2012 Exploiting word-level parallelism for fast convolutions and their applications in approximate string matching — Kimmo Fredriksson, Szymon Grabowski [https://doi.org/10.1016/j.ejc.2012.07.013] (cited 14)
- 2026 Subset Sum and Integer Programming Feasibility Test in Near-Optimal Time — Lin Chen, Yuchen Mao, Guochuan Zhang [https://doi.org/10.48550/arxiv.2610.12953] (cited 6)
- 2026 Do Simulated Users Steer Like Humans? A Biomechanical Reinforcement Learning Testbed for Systematic Steering Law Evaluation — Hannah Selder, Ankit Bhattarai, Florian Fischer [https://doi.org/10.1145/3830398.3830528] (cited 0)
- 2026 Combinatorics — Jacob Fox, Peter Keevash, Wojciech Samotij [https://doi.org/10.4171/owr/2026/1] (cited 5)
- 2026 Combinatorics — Mathematisches Forschungsinstitut Oberwolfach [https://doi.org/10.14760/owr-2026-1] (cited 0)
- 2022 Sparse Functional Boxplots for Multivariate Curves — Zhuo Qu, Marc G. Genton [https://doi.org/10.1080/10618600.2022.2066680] (cited 21)

### TheoremSearch (theorem statements): nonaveraging sets upper bounds three-term progression
- 2020 arXiv:1905.08457v2 Proposition 6.7: Let $A \subset \mathbb Z$ be a set of size $N$ such that the number of three-term progressions satisfies $T(A)= N^2 / t(A)$. Then $A$ contains a three-term progression free subset $A'$ such that\[ |A'| \gg N \cdot \frac{\left[\log \left( \frac{N}{t(A)} \right) — Four-term progression free sets with three-term progressions in all large subsets (Cosmin Pohoata, Oliver Roche-Newton) [similarity 0.70]
- 2017 arXiv:1612.01929v2 Corollary 3 (\cite{ellegijs}): A subset $S$ of $\mathbb {F}_q^n$ containing no three-term arithmetic progression has size at most $M(\mathbb {F}_q^n)$. — Sumsets as unions of sumsets of subsets (Jordan S. Ellenberg) [similarity 0.70]
- 2023 arXiv:2309.02353v1 Theorem 1: If $A\subseteq \{ 1,\ldots ,N\} $ contains only trivial three-term arithmetic progressions, then\[ \left\lvert A\right\rvert \leq \exp (-c(\log N)^{1/9})N \]for some constant $c>0$. — An improvement to the Kelley-Meka bounds on three-term arithmetic progressions (Thomas F. Bloom, Olof Sisask) [similarity 0.70]
- 2021 arXiv:2111.06585v1 Lemma 3.5: $|\mathcal{Q}(n)| \le |\mathcal{Q}_s(n)|\cdot 2^{2{n \choose \le n/3}}$. — Enumeration of extensions of the cycle matroid of a complete graph (Peter Nelson, Shayla Redlin, Jorn van der Pol) [similarity 0.69]
- 2018 arXiv:1403.2957v4 Theorem 2.1 (Roth): If $A \subseteq \mathbb{Z} _N$ is $3$-AP-free, then $\left \lvertA \right \rvert = o(N)$. — The Green-Tao theorem: an exposition (David Conlon, Jacob Fox, Yufei Zhao) [similarity 0.68]
- 2015 arXiv:1510.05260v1 Theorem 2 (Hilbert cubes in progression-free sets): {} Let $k\geq 3$ be a positive integer, and let $S$ denote a set of integers without an arithmetic progression of length $k$. Moreover, let\[ c = \frac{k}{k-1}. \]Then, for sufficiently large $N$, the following holds true: If $a_0$ is a non-negative integer an — Hilbert cubes in arithmetic sets (Rainer Dietmann, Christian Elsholtz) [similarity 0.68]
- 2025 arXiv:2510.20737v1 Corollary: When $m = n$, we have $Z_{\chain^3}(n;k) \leq 9(k-1)n$. — On Geometric Bipartite Graphs with Asymptotically Smallest Zarankiewicz Numbers (Parinya Chalermsook, Ly Orgo, Minoo Zarsav) [similarity 0.68]
- 2004 arXiv:math/0302311v3 Proposition 1.2 (Bourgain): We have $r_3(N) \ll \left(\log \log N/\log N\right)^{1/2}$.\hfill {\usebox{\proofbox }} — Roth's theorem in the primes (Ben Green) [similarity 0.67]
- 2021 arXiv:2007.03528v2 Theorem 1.1: Let $N\geq 2$ and $A\subset \{ 1,\ldots ,N\} $ be a set with no non-trivial three-term arithmetic progressions, i.e. solutions to $x+y=2z$ with $x\neq y$. Then\[ \left\lvert A\right\rvert \ll \frac{N}{(\log N)^{1+c}}, \]where $c>0$ is an absolute constant. — Breaking the logarithmic barrier in Roth's theorem on arithmetic progressions (Thomas F. Bloom, Olof Sisask) [similarity 0.67]
- 2011 arXiv:1007.5444v2 Theorem 1.1: Suppose that $A \subset \{ 1,\dots ,N\} $ contains no non-trivial three-term arithmetic progressions. Then \begin{equation*} |A| = O(N / \log ^{3/4 - o(1)} N). \end{equation*} — On certain other sets of integers (Tom Sanders) [similarity 0.67]

### zbMATH Open: nonaveraging sets upper bounds three-term progression
- (no hits)

### Zenodo: nonaveraging sets upper bounds three-term progression
- 2026 Fiber-Capped Upper Bounds for Three-Term Progression-Free Sets in (Z/2^k Z)^n — Correia, Tomás [doi:10.5281/zenodo.25165957]
- 2017 Roth's Theorem via Density Increment — Singh, Elias; Haddad, Clara [doi:10.83842/combinatorgrathe.a000761]
- 2026 Erdős–Graham Two-Set Permutation Problem: Nonempty Polynomial Return Tails to Open Torus Sets Obstruct Counterexamples: A Joint Polynomial Return-Time Obstruction for the Erdős–Graham Two-Set Permutation Problem (Erdős Problem 197) — Yu, Yi [doi:10.5281/zenodo.24732205]
- 2026 Erdős Problem #197 Has No Nonlinear Irrational-Leading Polynomial Threshold Solution, Even After Finite Recoloring: Erdős Problem #197: A Finite-Anchor Obstruction to Polynomial-Phase Partitions — Yu, Yi [doi:10.5281/zenodo.24718808]
- 2026 Deterministic Colouring Gives Red-Point Guarantees for Residue-Bounded Supplied Families in Green's Problem 14: Green's Problem 14: Deterministic Hits in Supplied Families at Length r^3-1/m — Yu, Yi [doi:10.5281/zenodo.24898240]
- 2026 Data and code for "Local optima and computable bounds for four-term progression-free sets" — Shao, Zehui [doi:10.5281/zenodo.25404338]
- 2026 An Upper Bound of 284 for Cap Sets in F_3^7 via Global Minimum-Direction Pencils and Exact Integer Certificates — Correia, Tomás [doi:10.5281/zenodo.25110330]
- 2026 Fixed-gap progression centers permit infinite deletion with one extra summand — Correia, Tomás [doi:10.5281/zenodo.24794738]
- 2014 Upper and Lower Bounds on B_k^+-Sets — Timmons, C. [doi:10.5281/zenodo.10429099]
- 2026 Green's Problem 14: Polynomial-Time 3-AP-Free Hitting With Near-Linear Intersections for Polynomial-Size Families: Green's Problem 14 on Van der Waerden Numbers: Deterministic Multiple Hits for Arbitrary Families — Yu, Yi [doi:10.5281/zenodo.24896697]
- 2026 The Reflexivity of Twelve Points Is Four: An Explicit Integer Witness — Seamons, John [doi:10.5281/zenodo.22239187]
- 2026 A five-term proof of the Erdős–Woods conjecture in Lean 4 and partial results on Erdős problem 850 — Gao, Mingze [doi:10.5281/zenodo.25417516]
- 2016 Upper Bounds for Bh[g]-sets With Small h — Timmons, C. [doi:10.5281/zenodo.10629922]
- 2026 Off-Diagonal Van der Waerden Bound w(3,r)>⌊r^(3−1/m)⌋ Holds Constructively for Large r: Green's Problem 14 on w(3,r)w(3,r): A Deterministic Construction for Supplied Transversals — Yu, Yi [doi:10.5281/zenodo.24894733]
- 2026 Green's Problem 17: The Fixed-Density Progression Bound Holds for Quadratic Zero Sets: Green's Problem 17: Counting Restricted Three-Term Progressions in Quadratic Zero Sets — Yu, Yi [doi:10.5281/zenodo.24740270]
- 2026 Almost-linear upper bounds for halving lines and planar k-sets — Gu, Qiyuan [doi:10.5281/zenodo.25381723]
- 2026 Erdos Problem 513: A Phase-Sensitive Tie Bound and a Uniform Gap for Progression-Free Taylor Supports — Yu, Yi [doi:10.5281/zenodo.24701751]
- 2026 Moment-Conditioned Paired Kernels and Improved Upper Bounds for Generalized Sidon Sets — Correia, Tomás [doi:10.5281/zenodo.25420365]
- 2026 Nine Sidon sets do not partition {1,...,108} — Shmalo, Yitzchak [doi:10.5281/zenodo.25183403]
- 2025 Reimagining Resilient Energy Access: A Whole-Systems Framework for Evaluating the Climate Resilience of Off-Grid Energy Solutions — Bounds, Martin [doi:10.5281/zenodo.17314260]

### Public GitHub repositories and forks for nonaveraging sets upper bounds three-term progression
- (no hits)

### Lean repositories including README files for nonaveraging sets upper bounds three-term progression
- Drag0ndddd1118/jsp-000179-formalization (2026-09-18) https://github.com/Drag0ndddd1118/jsp-000179-formalization 

### arXiv: extremal bipartite graphs girth 8 Afzaly McKay
- Unchecked. HTTPError: HTTP Error 429: Unknown Error

### OpenAlex: extremal bipartite graphs girth 8 Afzaly McKay
- 2025 Computer-assisted graph theory: a survey — Jorik Jooken [https://doi.org/10.48550/arxiv.2508.20825] (cited 12)
- 2026 Zarankiewicz numbers after four deletions from a projective plane — YE Zi-ning [https://doi.org/10.5281/zenodo.25218088] (cited 0)
- 2026 The Zarankiewicz Number z(q^2+q-3) — Yitzchak Shmalo [https://doi.org/10.13140/rg.2.2.20472.69123] (cited 0)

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
- 2011 Topological minors in bipartite graphs — BALBUENA, CAMINO; Cera, Martin; García-Vazquez, Pedro [doi:10.5281/zenodo.10604297]
- 2026 The next matching level for triangle-free graphs with bounded degree and an exact Bougard-Joret value — Santibáñez-Leal, Felipe [doi:10.5281/zenodo.24232146]
- 2026 Heat across an edge of an arc-transitive graph — Shmalo, Yitzchak [doi:10.5281/zenodo.24201010]
- 2026 The spectral edge of signed random regular graphs of fixed degree — Shmalo, Yitzchak [doi:10.5281/zenodo.24782993]
- 2022 0063 | Finding Shortest Sequences of Consecutive Vertices in Neutrosophic Graphs — Henry Garrett [doi:10.5281/zenodo.6387605]
- 2022 0062 | Neutrosophic Girth Based On Crisp Cycle in Neutrosophic Graphs — Henry Garrett [doi:10.13140/RG.2.2.14011.69923]

### Public GitHub repositories and forks for extremal bipartite graphs girth 8 Afzaly McKay
- (no hits)

### Lean repositories including README files for extremal bipartite graphs girth 8 Afzaly McKay
- (no hits)

### arXiv: projective plane point line deletion girth 6 extremal graphs
- Unchecked. TimeoutError: The read operation timed out

### OpenAlex: projective plane point line deletion girth 6 extremal graphs
- 2025 On extremal (almost) edge-girth-regular graphs — Gabriela Araujo‐Pardo, György Kiss, István Porupsánszki [https://doi.org/10.26493/2590-9770.1733.dc9] (cited 8)
- 2026 Graphs of large girth — Christian Reiher [https://doi.org/10.1016/j.cosrev.2025.100858] (cited 8)
- 2026 Extremal totally regular mixed graphs and partially oriented incidence graphs of projective and biaffine planes — Tatiana Bagin Jajcay, Robert Jajcay, György Kiss [https://openalex.org/W7163982221] (cited 0)
- 2025 Extremal Totally Regular Mixed Graphs and Partially Oriented Incidence Graphs of Projective and Biaffine Planes — Tatiana B. Jajcayová, Robert Jajcay, György Kiss [https://doi.org/10.1007/s00026-025-00788-5] (cited 3)
- 2026 Dense graphs of girth five — Zoltán Lóránt Nagy [https://doi.org/10.48550/arxiv.2612.27630] (cited 0)
- 2017 New small regular graphs of girth 5 — E. Abajo, Gabriela Araujo‐Pardo, Camino Balbuena [https://doi.org/10.1016/j.disc.2017.03.020] (cited 16)
- 2026 Edge-girth-regular graphs: constructions, lower bounds and generalizations — István Porupsánszki [https://doi.org/10.15476/elte.2025.152] (cited 0)
- 2022 On the automorphisms of a family of small q-regular graphs of girth 8 — Štefan Gyürki, Pavol Jánoš [https://doi.org/10.26493/2590-9770.1425.1de] (cited 0)
- 2026 Quantitative Stability for Maximal Induced Matchings in Outerplanar Graphs of Girth at Least Five — Minjun Park [https://doi.org/10.48550/arxiv.2612.09597] (cited 0)
- 2023 Bridge Girth: A Unifying Notion in Network Design — Greg Bodwin, Gary Hoppenworth, Ohad Trabelsi [https://doi.org/10.1109/focs57990.2023.00043] (cited 16)
- 2010 Problems in extremal graph theory — Lale Özkahya [https://openalex.org/W72774703] (cited 0)
- 2016 Drawing Graphs on Few Lines and Few Planes — Steven Chaplick, Krzysztof Fleszar, Fabian Lipp [https://doi.org/10.1007/978-3-319-50106-2_14] (cited 20)
- 2010 Three Existence Problems in Extremal Graph Theory — Paul S. Wenger [https://openalex.org/W83413774] (cited 6)
- 2020 Drawing graphs on few lines and few planes — Steven Chaplick, Krzysztof Fleszar, Fabian Lipp [https://openalex.org/W3108168007] (cited 8)
- 1992 Problems in the graph theory. — Ping Wang [https://doi.org/10.82465/6143] (cited 0)

### TheoremSearch (theorem statements): projective plane point line deletion girth 6 extremal graphs
- 2020 arXiv:2006.15518v1 Lemma 4.2: For any complete $6$-arc $K$ of $PG_{2}(8)$, there do not exist six points $P_{1},P_{2},P_{3},P_{4},\\ P_{5},P_{6}\in PG_{2}(8)$ such that $PG_{2}(8)\backslash (K\cup \{ P_{1},P_{2},P_{3},P_{4},P_{5},P_{6}\} )$ contains no line. — New lower bounds for the Turán density of $PG_{m}(q)$ (Tao Zhang, Gennian Ge) [similarity 0.66]
- 2020 arXiv:2006.15518v1 Lemma 4.1: For any complete $6$-arc $K$ of $PG_{2}(7)$, there do not exist five points $P_{1},P_{2},P_{3},P_{4},\\ P_{5}\in PG_{2}(7)$ such that $PG_{2}(7)\backslash (K\cup \{ P_{1},P_{2},P_{3},P_{4},P_{5}\} )$ contains no line. — New lower bounds for the Turán density of $PG_{m}(q)$ (Tao Zhang, Gennian Ge) [similarity 0.65]
- 2016 arXiv:1512.02496v3 Corollary (Aksenov, Borodin and Ivanova \cite{MR3414174}): If $G$ is a planar graph with $\delta(G) = 2$ and girth at least $6$, then $G$ has a $(2, 2, \infty, 2)$-path or $\omega_{3} \leq 9$. — Light subgraphs in graphs with average degree at most four (Tao Wang) [similarity 0.64]
- 2019 arXiv:1908.06300v1 Lemma 31: For all graphs $G$ embedded on the projective plane, there exists a set $X \subseteq V(G)$ and a $2$-packing $ \mathcal {W}$ of $2$-sided odd closed walks such that $G-X$ does not contain a $2$-sided odd cycle and $|X| \leqslant 6| \mathcal W|$. — The stable set problem in graphs with bounded genus and bounded odd cycle packing number (Michele Conforti, Samuel Fiorin, Tony Huynh) [similarity 0.63]
- 2023 arXiv:2305.17014v1 Theorem 2.3: The incidence graph $\mathcal{B}_q$ of a biaffine plane of order $q$ of type 2 is an extremal $egr(2q^2-2,q,6,(q-1)(q^2-3q+3))$ graph. — On edge-girth-regular graphs: lower bounds and new families (István Porupsánszki) [similarity 0.61]
- 2017 arXiv:1709.06149v1 Corollary 2.2: There exists no finite projective plane of order $6$. — Character tables and the problem of existence of finite projective planes (Máté Matolcsi, Mihály Weiner) [similarity 0.61]
- 2014 arXiv:1401.1870v1 Theorem 1.1: Let $G$ be a graph embedded on the projective plane. If\/ $\mathop{\mathrm{fw}}(G) \geq 4$, then $K_6 \leq _{\mathrm{m}}G$. — Homological face-width condition forcing $K_6$-minors in graphs on surfaces (Roi Krakovski, Bojan Mohar) [similarity 0.60]
- 2022 arXiv:2210.04424v2 Lemma 30: Let $X$ be the graph embedded on ${ \mathbb {P}}$ shown in the left-hand side of Figure \ref{K6-e} ($K_6$ minus an edge). If a triangulation $G$ of ${ \mathbb {P}}$ has a subgraph $X$ but does not have $K_6$, then $G$ has a weak $2$-coloring. — Spanning bipartite quadrangulations of triangulations of the projective plane (Kenta Noguchi) [similarity 0.60]
- 2018 arXiv:1808.01313v1 Theorem 3.1: There is no squco graph of girth $6$. — Searching for square-complementary graphs: non-existence results and complexity of recognition (Ratko Darda, Martin Milanič, Miguel Pizaña) [similarity 0.60]
- 2024 arXiv:2405.16586v1 Corollary 3.17: Let $G$ be a minimal counterexample that is embedded in the projective plane $\Sigma $. If the representativity of $G$ in $\Sigma $ is at least six, then none of our reducible configurations in $\mathcal{K}$ is a subgraph in $G$. — Three-edge-coloring projective planar cubic graphs: A generalization of the Four Color Theorem (Yuta Inoue, Ken-ichi Kawarabayashi, Atsuyuki Miyashita) [similarity 0.60]

### zbMATH Open: projective plane point line deletion girth 6 extremal graphs
- Unchecked. HTTPError: HTTP Error 502: Proxy Error

### Zenodo: projective plane point line deletion girth 6 extremal graphs
- 2026 Block-Design Erdős Problem #664 Has Deletion-Robust Bounds for Spread Translation Planes: The Block-Design Variant of Erdős Problem #664: Bounded Blocking After Deletions in Translation Planes — Yu, Yi [doi:10.5281/zenodo.24803088]
- 2026 Erdős Problem 664's Block-Design Conclusion Holds for Certain Punctured Projective André Planes: Erdős Problem 664, Block-Design Variant: Bounded Intersections in Punctured André Planes — Yu, Yi [doi:10.5281/zenodo.24732986]
- 2026 On the classification of odd-degree graphs of excess 2 — Harper, Ethan [doi:10.5281/zenodo.25405325]
- 2026 Local edge deletions and finite chromatic number: a classification of bipartisation budgets — Anonymous [doi:10.5281/zenodo.25091168]
- 2026 The minimum and maximum bisections of a random regular graph sum to at most dn/2 + O(√n) in expectation — Shmalo, Yitzchak [doi:10.5281/zenodo.24985223]
- 2026 Verification software for "Short odd cycles and bipartite extremal numbers of linear growth" — Song, Xidan [doi:10.5281/zenodo.24856918]
- 2009 Supersaturation of Triangle-Free Graphs and the Stability Method — Vasquez, Victor; Sato, Idris [doi:10.83842/combinatorgrathe.a000696]
- 2026 Subcubic even-girth matchstick graphs with bounded Euler deficit — Winkler, Mike [doi:10.5281/zenodo.23365963]
- 2026 The Morton–Silverman (1994) Conjecture Holds on the Projective Plane; Zariski-Dense Orbits Obey Dynamical Lang — Goel, Dave [doi:10.5281/zenodo.25450857]
- 2022 0063 | Finding Shortest Sequences of Consecutive Vertices in Neutrosophic Graphs — Henry Garrett [doi:10.5281/zenodo.6387605]
- 2022 0062 | Neutrosophic Girth Based On Crisp Cycle in Neutrosophic Graphs — Henry Garrett [doi:10.13140/RG.2.2.14011.69923]
- 2022 Some Polynomials Related to Numbers in Classes of (Strong) Neutrosophic Graphs — Henry Garrett [doi:10.13140/RG.2.2.36280.83204]
- 2014 Fig. 3 in The haploinsufficiency profile of -hederin suggests a caspofungin-like antifungal mode of action — Prescott, Thomas A.K.; Rigby, Luke P.; Veitch, Nigel C. [doi:10.5281/zenodo.10490122]
- 2026 The Robertson (4,5)-cage: Euclidean dimension, a finite certificate for its unit-distance status, and the crossing number — Costa Silva Filho, Haroldo [doi:10.5281/zenodo.22133205]
- 2026 The Higashitani–Kummer–Michałek Conjecture Fails: The Exact Dimensions — Ziegler, Aran S. [doi:10.5281/zenodo.24918249]
- 2026 The Cycle-Space Relaxation of the Erdős–Gyárfás Conjecture — Devine, Michael [doi:10.5281/zenodo.25075222]
- 2025 Dataset for Exhaustive generation of edge-girth-regular graphs — Goedgebeur, Jan; Jooken, Jorik [doi:10.5281/zenodo.14618076]
- 2026 Computational certificates for even-girth matchstick graphs — Winkler, Mike [doi:10.5281/zenodo.23126851]
- 2026 Plane Thrackles on at Least Six Vertices Have at Most (1991n−2058)/1602 Edges (Computer-Assisted) — Correia, Tomás [doi:10.5281/zenodo.24876550]
- 2026 Improved cubic graph constructions avoiding power-of-two cycle lengths — Henry, Kias [doi:10.5281/zenodo.23886386]

### Public GitHub repositories and forks for projective plane point line deletion girth 6 extremal graphs
- (no hits)

### Lean repositories including README files for projective plane point line deletion girth 6 extremal graphs
- 1337isnot1337/solved-conjectures (2026-12-23) https://github.com/1337isnot1337/solved-conjectures math drop, curated by OpenAI Codex and Cinna Davis
- futurepaul/bitcoinmath (2026-12-23) https://github.com/futurepaul/bitcoinmath Open-source Lean 4 research monorepo: Bitcoin/elliptic-curve cryptography (secp256k1, NIST P-521, ECPP, Weil bounds), finite-field & multiplicative complexity, and Boolean/algebrai
- Toolbloxindex/solved-problems (2026-12-19) https://github.com/Toolbloxindex/solved-problems 
- ssenge/LAIF (2026-12-23) https://github.com/ssenge/LAIF 
- NoserK/solved-conjectures (2026-12-01) https://github.com/NoserK/solved-conjectures math drop, curated by myself and 6.2-astra
- Krabs-dev/solved-conjectures (2026-12-17) https://github.com/Krabs-dev/solved-conjectures math drop, curated by myself and 6.2-astra
- NSXSHINOBI/solved-conjectures (2026-12-08) https://github.com/NSXSHINOBI/solved-conjectures math drop, curated by myself and 6.2-astra
- ABcDexter/solved-conjectures (2026-12-01) https://github.com/ABcDexter/solved-conjectures math drop, curated by myself and 6.2-astra
- hoangnamtaichua-prog/solved-conjectures (2026-12-06) https://github.com/hoangnamtaichua-prog/solved-conjectures math drop, curated by myself and 6.2-astra
- rpinho/solved-conjectures (2026-12-13) https://github.com/rpinho/solved-conjectures math drop, curated by myself and 6.2-astra
- farilyaz/solved-conjectures (2026-12-19) https://github.com/farilyaz/solved-conjectures math drop, curated by myself and 6.2-astra
- clivan/solved-conjectures (2026-12-07) https://github.com/clivan/solved-conjectures math drop, curated by myself and 6.2-astra
- WadeDavis/solved-conjectures (2026-11-27) https://github.com/WadeDavis/solved-conjectures math drop, curated by myself and 6.2-astra
- habbylabby737/solved-conjectures (2026-11-27) https://github.com/habbylabby737/solved-conjectures math drop, curated by myself and 6.2-astra
- usehoplite/solved-conjectures (2026-12-11) https://github.com/usehoplite/solved-conjectures math drop, curated by myself and 6.2-astra
- marshbread/solved-conjectures (2026-11-28) https://github.com/marshbread/solved-conjectures math drop, curated by myself and 6.2-astra
- solanaqubits/solved-conjectures (2026-11-28) https://github.com/solanaqubits/solved-conjectures math drop, curated by myself and 6.2-astra
- Gregg668/solved-conjectures (2026-11-27) https://github.com/Gregg668/solved-conjectures math drop, curated by myself and 6.2-astra
- moonymoonx/solved-conjectures-mm (2026-12-08) https://github.com/moonymoonx/solved-conjectures-mm math drop, curated by myself and 6.2-astra
- scheme81/solved-conjectures (2026-11-27) https://github.com/scheme81/solved-conjectures math drop, curated by myself and 6.2-astra

### OpenAlex citers of 10.37236/21
- 2026 An 89 Gluing Computation for the Ramsey Number R(F3,F4)+ — Hanxin Jiang, Zehui Shao [https://doi.org/10.3390/math14244702] (cited 3)
- 2026 GRACE: An Independently Developed Non-LLM Developmental Pure-Reasoning AI VI. Excluding saturated blue edges in a Ramsey neighbourhood of order 24 — min-su Han [https://doi.org/10.5281/zenodo.25401092] (cited 0)
- 2026 The Degree-57 Moore Graph and Ramsey Numbers of the Four-Cycle Versus Large Stars — Prajjwal Chittori [https://doi.org/10.5281/zenodo.25430096] (cited 0)
- 2026 The book Ramsey number R(B₅, B₁₃) = 37 — Ruslan Varfolomeev [https://doi.org/10.5281/zenodo.25327945] (cited 0)
- 2026 Two constructive increments for Ramsey numbers from Taylor graphs and twin blocks — Peter J. Chrisbacher [https://doi.org/10.5281/zenodo.25393861] (cited 0)
- 2026 On the Set Ramsey Number R(6, m; 4, n) — Wancai Guo, Jiaju Yang [https://doi.org/10.83249/n9t2-bj32] (cited 0)
- 2026 A new lower bound R(5,24) ≥ 565 from two-block cyclotomic graphs — Taehyeok Heo [https://doi.org/10.5281/zenodo.25317445] (cited 0)
- 2026 An Improved Composition Bound for Triangle Ramsey Numbers and Applications to Two Conjectures on the Chromatic Gap — Zifan Yang [https://doi.org/10.5281/zenodo.25311490] (cited 0)
- 2026 Three upper bounds for book Ramsey numbers: R(B₄, B₁₀) ≤ 29, R(B₄, B₁₁) ≤ 31 and R(B₅, B₁₀) ≤ 31 — Ruslan Varfolomeev [https://doi.org/10.5281/zenodo.25253534] (cited 0)
- 2026 The book Ramsey number R(B_7, B_11) = 37 — Ruslan Varfolomeev [https://doi.org/10.5281/zenodo.24951312] (cited 4)
- 2026 The book Ramsey number R(B_3, B_11) = 28 — Ruslan Varfolomeev [https://doi.org/10.5281/zenodo.25241029] (cited 3)
- 2026 The book Ramsey number R(B_3, B_8) = 22 — Ruslan Varfolomeev [https://doi.org/10.5281/zenodo.25242940] (cited 3)
- 2026 Lower bounds for 33 book Ramsey numbers from circulant graphs — Ruslan Varfolomeev [https://doi.org/10.5281/zenodo.24949654] (cited 0)
- 2026 Large induced Ramsey subgraphs of the Mathon–Shearer graph — @exgota [https://doi.org/10.5281/zenodo.25144399] (cited 0)
- 2026 The book Ramsey number R(B4, B7) = 22 — Ruslan Varfolomeev [https://doi.org/10.5281/zenodo.25073635] (cited 5)
- 2026 The Anatomy of AI-Assisted Mathematical Discovery: What Works, What Fails, and Why — Tuyen Tran, Raffay Hamid [https://doi.org/10.48550/arxiv.2612.19445] (cited 0)
- 2026 Graphs with small EPPA witnesses — David Bradley-Williams, Sofia Brenner, Peter J. Cameron [https://doi.org/10.48550/arxiv.2612.19397] (cited 0)
- 2026 Improved Lower Bounds for Diagonal Complete Bipartite Ramsey Numbers R(K_{3,8}, K_{3,8}) >= 50, R(K_{4,6}, K_{4,6}) >= 50, and R(K_{4,7}, K_{4,7}) >= 62 with Formal Verification in Standalone Lean 4 — Kaan Basmacı [https://doi.org/10.5281/zenodo.25046872] (cited 0)
- 2026 A 6-colouring of K_36 with no monochromatic 4-cycle: R_6(C_4) ≥ 37 — Daniel Kirtchakov [https://doi.org/10.5281/zenodo.24992467] (cited 0)
- 2026 Exact Evaluation of the Ramsey Number R(K_{2,2}, K_{2,19}) = 29 with Formal Verification in Lean 4 — Kaan Basmacı [https://doi.org/10.5281/zenodo.25023490] (cited 0)
- 2026 Upper bounds for Ramsey numbers for regular induced subgraphs of order six — Paul W. Dyson [https://doi.org/10.48550/arxiv.2612.14762] (cited 0)
- 2026 Sharpening R(C₄, K₁₁) ≤ 42, an Infinite Upper-Bound Cascade, and Machine-Checked Lower-Bound Witnesses for Erdős Problem 159 — Reid Kawane [https://doi.org/10.5281/zenodo.24910029] (cited 0)
- 2026 A New Lower Bound for the Three-Color Ramsey Number R(3,3,10) >= 152 — Jeremy González [https://doi.org/10.5281/zenodo.24912267] (cited 0)
- 2026 Computational Obstructions, CaDiCaL SAT Rigidity, and Lean 4 Machine-Checked Certificates Across 20 Open Benchmarks in Ramsey Theory and Circuit Complexity — Ivan Antsipau [https://doi.org/10.5281/zenodo.24948794] (cited 0)
- 2026 A Pure-Kernel Lean 4 Proof of R_5(6, 6) >= 87 and Stronger-Symmetry Formalization of R_4(6, 6) >= 685 — Matt Van Horn [https://doi.org/10.5281/zenodo.24918813] (cited 1)
- 2026 The Ramsey numbers R(C4,K1,39)=46 and R(C4,K1,42)=49 — Bhav Jain [https://doi.org/10.5281/zenodo.24768979] (cited 0)
- 2026 Erdős Problem #151 for graphs on at most 59 vertices — 21ybv [https://doi.org/10.5281/zenodo.24753678] (cited 0)
- 2026 The Ramsey Number of a Hexagon With k Pendant Edges at One Vertex Is 2k + 5 for Even k ≥ 4 — Om Shah [https://doi.org/10.48550/arxiv.2612.03131] (cited 1)
- 2026 Sixteen neighborhood cases for the book Ramsey number R(B4,B7) — Henry Chan Jung [https://doi.org/10.5281/zenodo.24706790] (cited 0)
- 2026 Schur and weak Schur numbers: state of the art, ten new lower bounds, five new templates, and new upper bounds on both, with WS(k) ≤ 2⌊k!e⌋ − 2 — Lucas Masbatin [https://doi.org/10.5281/zenodo.24688854] (cited 0)
- 2026 Ramsey Certificates and Extremal Configurations in Residue-Generated Cayley Graphs — Oscar Lemonidis [https://doi.org/10.5281/zenodo.24690392] (cited 1)
- 2026 Arithmetic Phase Geometry: From Prime Factorisation to Phase Dynamics in Hilbert Space — Stephan Pilger [https://doi.org/10.5281/zenodo.24690929] (cited 4)
- 2026 A new lower bound for the Ramsey number R(4,24): R(4,24) >= 370 — Daniel Maldonado Félix [https://doi.org/10.5281/zenodo.24642442] (cited 0)
- 2026 The exact book Ramsey number R(B₅,B₉) = 29 — Hitesh Singh Anottra [https://doi.org/10.5281/zenodo.24583394] (cited 0)
- 2026 Improving the stepping-up lemma for hypergraph Ramsey numbers, with proofs verified in Lean — Christian Lysenstøen [https://doi.org/10.48550/arxiv.2612.00040] (cited 3)
- 2026 Kernel-Evaluated Ramsey Bounds in Lean 4 — Bryan W. Daugherty, Gregory Ward, Shawn Ryan [https://doi.org/10.5281/zenodo.24505784] (cited 2)
- 2026 New lower bounds for six small hypergraph Ramsey numbers — Christian Lysenstøen [https://doi.org/10.48550/arxiv.2611.25143] (cited 4)
- 2026 An Overview of Methods on the Search for R(6,6) — Yifeng Cai [https://doi.org/10.5281/zenodo.24286551] (cited 0)
- 2026 Three exact book and K2,n Ramsey numbers from recent strongly regular graphs — Adib Mahmud, Istiak Hossain Saikot [https://doi.org/10.5281/zenodo.24996191] (cited 0)
- 2026 Some results in spectral and extremal graph theory — Ivan Damnjanović [https://openalex.org/W7225607399] (cited 0)
- 2026 Multicolor Ramsey Numbers Involving C4: Improved Bounds and an Equality — L. Boza [https://doi.org/10.5281/zenodo.23961943] (cited 0)
- 2026 New values of small Ramsey numbers for fans and complete bipartite graphs — Yuichi Murakami [https://doi.org/10.5281/zenodo.23910235] (cited 0)
- 2026 Bilangan ramsey untuk graf bintang dan graf siklus — Miftahul Hidayah [https://openalex.org/W7225277056] (cited 0)
- 2026 Four new values of small Ramsey numbers: R(F3,F5)=21, R(F4,F5)=22, R(K3,3,K3,4)=19 and R(K2,4,K3,5)=19 — Yuichi Murakami [https://doi.org/10.5281/zenodo.23840068] (cited 1)
- 2026 Lower bounds for the hypergraph Ramsey numbers R(5,5;4) and R(5,6;4) from PSL(2,q)-invariant colourings — Kerem Özdemir [https://doi.org/10.5281/zenodo.23689460] (cited 3)
- 2026 An upper bound of 60 for the Ramsey number R(3,3,3,3) — Milos Tatarevic [https://doi.org/10.48550/arxiv.2610.36648] (cited 1)
- 2026 A sum-free 7-colouring of {1, ..., 1698}: S(7) >= 1698, R_7(3) >= 1700, S(12) >= 645388 and WS(10) >= 71340 — Kerem Özdemir [https://doi.org/10.5281/zenodo.23670664] (cited 1)
- 2026 count-catcher: Lean Theorems from Model Counting Certificates — Johannes Klaus Fichte, Stefan Szeider [https://doi.org/10.48550/arxiv.2610.36196] (cited 0)
- 2026 The Ramsey number of the fan F_4 is 18 — Yuichi Murakami [https://doi.org/10.5281/zenodo.23642924] (cited 2)
- 2026 Book Ramsey numbers R(B_{n-1},B_n)=4n-1 from a quartic-character construction — Touko Ursin [https://doi.org/10.5281/zenodo.23603740] (cited 0)

### Later works of first author of 10.37236/21
- author: Stanisław Radziszowski (https://openalex.org/A5075568055), works from 2011 matching each query:
- [Ramsey number of the 4-cycle versus a star] 2018 Star-critical Ramsey numbers for cycles versus K_4 — Chula J. Jayawardene, David E. Narváez, Stanisław Radziszowski [https://doi.org/10.7151/dmgt.2190] (cited 9)
- [Ramsey number of the 4-cycle versus a star] 2015 Wheel and star-critical Ramsey numbers for quadrilateral — Yali Wu, Yongqi Sun, Stanisław Radziszowski [https://doi.org/10.1016/j.dam.2015.01.003] (cited 42)
- [Ramsey number of the 4-cycle versus a star] 2011 Small Ramsey Numbers — Stanisław Radziszowski [https://doi.org/10.37236/21] (cited 229)
- [Ramsey number of the 4-cycle versus a star] 2025 Some upper bounds on Ramsey numbers involving C4 — L. Boza, Stanisław Radziszowski [https://doi.org/10.7151/dmgt.2557] (cited 4)
- [Ramsey number of the 4-cycle versus a star] 2023 The Complexity of $$(P_k, P_\ell )$$-Arrowing — Zohair Raza Hassan, Edith Hemaspaandra, Stanisław Radziszowski [https://doi.org/10.1007/978-3-031-43587-4_18] (cited 2)
- [extremal graphs without short cycles girth 5 lower bounds] 2026 On Small Folkman Graphs Arrowing $K_2$ or $K_3$ — Zohair Raza Hassan, Stanisław Radziszowski, Steven Van Overberghe [https://doi.org/10.48550/arxiv.2605.16542] (cited 9)
- [Zarankiewicz numbers exact values] 2013 On Some Zarankiewicz Numbers and Bipartite Ramsey Numbers for Quadrilateral — Janusz Dybizbański, Tomasz Dzido, Stanisław Radziszowski [https://doi.org/10.48550/arxiv.1303.5475] (cited 8)
- [Zarankiewicz numbers exact values] 2016 Zarankiewicz Numbers and Bipartite Ramsey Numbers — Alex Collins, Alexander W. N. Riasanovsky, John C. Wallace [https://doi.org/10.48550/arxiv.1604.01257] (cited 21)
