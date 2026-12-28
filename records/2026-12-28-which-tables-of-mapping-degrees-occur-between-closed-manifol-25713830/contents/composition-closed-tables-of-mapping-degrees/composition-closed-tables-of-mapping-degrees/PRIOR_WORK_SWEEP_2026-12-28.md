# Literature search: tables of mapping degrees between closed manifolds

Three automated searches were run on 28 December 2026 over arXiv, OpenAlex (attempted for works citing the source papers and later works of their first authors; OpenAlex was rate limited, so the recorded lists are Crossref keyword candidates, and in one case a Semantic Scholar citation list), TheoremSearch, zbMATH Open, Zenodo, DataCite (figshare, ResearchGate and other repositories), the Palomar registry, Hexagon, GitHub (code, Lean repositories, issues, pull requests and forks, and public trackers of AI-produced results) and an offline index of pinned theorem repositories: 576, 379 and 307 listed result rows respectively (counted in the per-channel sections below, excluding the short introductory list of tracker records at the head of each search, which repeats rows of those sections, and excluding timeout and empty-result markers; the rows overlap between searches and their number is not a measure of relevance). In the first search three Zenodo queries timed out; Zenodo was then searched by hand on the same day (queries "mapping degree sets", "self-mapping degrees", "degrees of self-maps", "mapping degree table composition", "computably enumerable degree sets manifold", "Ganz Question 11.7"; the only relevant record was Ercan's paper, also listed on Hexagon). Where OpenAlex was rate limited, the Crossref keyword fallback returned many unrelated records; they are kept as returned and establish neither citation nor authorship. Titles alone do not establish a proof.

Hand searches on 28 December 2026 for follow-ups of the two fresh sources (Ganz, Hexagon 2612.04005v1, posted 19 December 2026; Ercan, Hexagon 2612.08436v1, posted 26 December 2026): Hexagon single-word searches (degree, degrees, selfmap, self-mapping, self-degree, mapping, computably, aspherical, realization, realizes, unrestricted, nonrecursive, composition, tables, monoid, multiplicative, injective, degree-one, halting, enumerable, Ganz, Ercan, Hopf, domination, manifold); Zenodo searches by subject (listed above) and by the author names Ganz, Ercan and Henriksson (Ercan's paper is the Zenodo record 10.5281/zenodo.25659198; no other relevant record by Ganz or Ercan was returned; the two records by Henriksson are discussed below); GitHub repository and code searches for "mapping degree sets computably enumerable", "self-mapping degrees monoid", "degree sets manifolds composition", "Ganz Question 11.7", "self-degree set realization" and the two identifiers. Related records found and read: Peng, Hexagon 2612.03117 (degrees of maps to the Heisenberg manifold and domination of three-manifolds; one fixed target); Ganz, Hexagon 2612.03772 (simply connected strongly inflexible manifolds); a GitHub file of informal notes on degree sets onto one fixed target (Dugongue/MathProofs, CombinedTheoremsAcrossPackages/Proof.md). Also read on 28 December 2026: the GitHub repository SauersML/group-approximation (commit 8e2f9299d4cb989ef73d9c5829b2a20864b80dc0; its research/ and papers/ folders searched for degree, mapping degree, degree set, self-map and composition; the relevant items concern degree-one self-maps and mutual domination of manifolds, papers/hopf-degree-one and papers/mutual-domination), and A. Henriksson's Zenodo preprints doi:10.5281/zenodo.24571309 (degree-one self-maps from one-sided inverses, 26 November 2026) and doi:10.5281/zenodo.25106089 (degree-one self-maps with a rational kernel, 11 December 2026); no later records by the same author were found by Zenodo search. These concern degree-one self-maps; the first is credited in the paper for the transfer of a homotopy section to a double. None states a criterion for tables of degree sets between several manifolds, a universal source, or the realization of all computably enumerable multiplicative monoids as self-map degree sets.

Read in source on 28 December 2026: Neofytidis, Sun, Tian, Wang and Wang (arXiv:2303.11922v2, Problems 1.1 and 1.5, Theorem 2.1, Question 2.5); Löh and Uschold (arXiv:2202.03159v4, Proposition A.1); Ganz (Hexagon 2612.04005v1, Theorem A, Questions 11.4, 11.6, 11.7); Ercan (Hexagon 2612.08436v1, Theorems 1.1 and 4.1); Wagner (arXiv:2404.00841v2, Theorem A); OpenAI, A universal group of type F-infinity (pinned commit, Lemmas 2.2 and 3.1, Proposition 4.1); Bridson and Short (doi:10.1017/S0004972723001442, Theorems A, 3.1, 4.1, Lemma 2.3, Corollary 2.2, Proposition 5.1); Francis and Elliott (lecture notes, Theorem 1.5 and Lemma 1.6). Read in abstract: Costoya, Muñoz and Viruel (arXiv:2301.13719); Costoya, Muñoz, Valverde-Morales and Viruel (arXiv:2607.27993). No statement of the main results was found. This is not a claim of priority.

## Search 1: degree tables, degree sets, self-map monoids, regular-language criteria

Queries: ['table of mapping degrees between closed manifolds composition', 'realizable sets of degrees of maps between manifolds computably enumerable', 'Ganz aspherical manifold computably enumerable mapping degree set', 'self-map degree sets multiplicative monoid realization manifold', 'regular language condition composition closed table monoid']. Sources: ['2303.11922', '2202.03159']. 

- dice-planar-degree-realization https://github.com/FlareZ123/sniper/blob/45f5eec7cb99ce77184f13448005e822bca3db9c/results/records/dice-planar-degree-realization.md
- oneill-chain-degree-hilbert-realization-6-8 https://github.com/FlareZ123/sniper/blob/45f5eec7cb99ce77184f13448005e822bca3db9c/results/records/oneill-chain-degree-hilbert-realization-6-8.md
- planar-achievement-sets-regular-closed https://github.com/FlareZ123/sniper/blob/45f5eec7cb99ce77184f13448005e822bca3db9c/results/records/planar-achievement-sets-regular-closed.md
- bounded-degree-independent-set-peaks https://github.com/FlareZ123/sniper/blob/45f5eec7cb99ce77184f13448005e822bca3db9c/results/records/bounded-degree-independent-set-peaks.md
- achievement-cantorval-minimal-tail-condition https://github.com/FlareZ123/sniper/blob/45f5eec7cb99ce77184f13448005e822bca3db9c/results/records/achievement-cantorval-minimal-tail-condition.md
- absolute-multiplicative-persistence https://github.com/richcfno1/formal-math-studies/tree/f88d749a6754ec10e43659032d5742228e6a3619/studies/absolute-multiplicative-persistence
- composition-maximum-log-concavity https://github.com/richcfno1/formal-math-studies/tree/f88d749a6754ec10e43659032d5742228e6a3619/studies/composition-maximum-log-concavity
- base-five-regular-kaprekar-cycles https://github.com/richcfno1/formal-math-studies/tree/f88d749a6754ec10e43659032d5742228e6a3619/studies/base-five-regular-kaprekar-cycles
- frankl-regular-spectrum https://github.com/richcfno1/formal-math-studies/tree/f88d749a6754ec10e43659032d5742228e6a3619/studies/frankl-regular-spectrum
- The connected-set growth gap in regular graphs https://github.com/DannyExperiments/connected-set-gap
- A growth-condition counterexample for frequent hypercyclicity of weighted derivatives https://github.com/DannyExperiments/frequent-derivatives-counterexample
- Counting realizable gaussoids over infinite fields https://github.com/DannyExperiments/realizable-gaussoids-cubic-growth
- Finite attainment for approximate language equations https://github.com/DannyExperiments/finite-language-distance-attainment
- Guarded Kleene algebra with tests has NL-complete language inclusion https://github.com/DannyExperiments/gkat-inclusion-complexity

Channels that timed out in this run (searched again by hand, see the header):
- Zenodo: realizable sets of degrees of maps between manifolds computably enumerable: TimeoutError: The read operation timed out
- Zenodo: self-map degree sets multiplicative monoid realization manifold: TimeoutError: The read operation timed out
- Zenodo: regular language condition composition closed table monoid: TimeoutError: The read operation timed out

### Offline index of pinned theorem repositories
- (no hits)

### GitHub result index (FlareZ123/sniper)
- dice-planar-degree-realization https://github.com/FlareZ123/sniper/blob/45f5eec7cb99ce77184f13448005e822bca3db9c/results/records/dice-planar-degree-realization.md
- oneill-chain-degree-hilbert-realization-6-8 https://github.com/FlareZ123/sniper/blob/45f5eec7cb99ce77184f13448005e822bca3db9c/results/records/oneill-chain-degree-hilbert-realization-6-8.md
- planar-achievement-sets-regular-closed https://github.com/FlareZ123/sniper/blob/45f5eec7cb99ce77184f13448005e822bca3db9c/results/records/planar-achievement-sets-regular-closed.md
- bounded-degree-independent-set-peaks https://github.com/FlareZ123/sniper/blob/45f5eec7cb99ce77184f13448005e822bca3db9c/results/records/bounded-degree-independent-set-peaks.md
- achievement-cantorval-minimal-tail-condition https://github.com/FlareZ123/sniper/blob/45f5eec7cb99ce77184f13448005e822bca3db9c/results/records/achievement-cantorval-minimal-tail-condition.md

### GitHub result index (richcfno1/formal-math-studies)
- absolute-multiplicative-persistence https://github.com/richcfno1/formal-math-studies/tree/f88d749a6754ec10e43659032d5742228e6a3619/studies/absolute-multiplicative-persistence
- composition-maximum-log-concavity https://github.com/richcfno1/formal-math-studies/tree/f88d749a6754ec10e43659032d5742228e6a3619/studies/composition-maximum-log-concavity
- base-five-regular-kaprekar-cycles https://github.com/richcfno1/formal-math-studies/tree/f88d749a6754ec10e43659032d5742228e6a3619/studies/base-five-regular-kaprekar-cycles
- frankl-regular-spectrum https://github.com/richcfno1/formal-math-studies/tree/f88d749a6754ec10e43659032d5742228e6a3619/studies/frankl-regular-spectrum

### GitHub result index (DannyExperiments/Resolved-Open-Problems)
- The connected-set growth gap in regular graphs https://github.com/DannyExperiments/connected-set-gap
- A growth-condition counterexample for frequent hypercyclicity of weighted derivatives https://github.com/DannyExperiments/frequent-derivatives-counterexample
- Counting realizable gaussoids over infinite fields https://github.com/DannyExperiments/realizable-gaussoids-cubic-growth
- Finite attainment for approximate language equations https://github.com/DannyExperiments/finite-language-distance-attainment
- Guarded Kleene algebra with tests has NL-complete language inclusion https://github.com/DannyExperiments/gkat-inclusion-complexity

### arXiv: table of mapping degrees between closed manifolds composition
- (no hits)

### OpenAlex: table of mapping degrees between closed manifolds composition
- 2017 Mapping degrees between spherical $ 3$-manifolds — D L Gonçalves, P Wong, X Zhao [doi:10.1070/sm8818] (cited 0; Crossref fallback)
- 2006 On mapping degrees between 1-connected 5-manifolds — Liang Tan [doi:10.1007/s11425-006-2012-6] (cited 4; Crossref fallback)
- 2017 Степени отображений между трехмерными сферическими многообразиями — Daciberg Lima Goncalves, Peter Wong, Xuezhi Zhao [doi:10.4213/sm8818] (cited 0; Crossref fallback)
- ? Table 3: Comparison of joints angles at key events between EA and MA (unit: degrees). —  [doi:10.7717/peerj.10841/table-3] (cited 0; Crossref fallback)
- 2004 Natural pseudodistances between closed manifolds —  [doi:10.1515/form.2004.032] (cited 33; Crossref fallback)
- 2003 The degrees of maps between manifolds — H. Duan, S. Wang [doi:10.1007/s00209-002-0475-x] (cited 22; Crossref fallback)
- ? Table 1: Comparisons of the joint ranges of motion (degrees) between the OpenSim-generated and experimental results. —  [doi:10.7717/peerj.16180/table-1] (cited 0; Crossref fallback)
- 2009 On self-mapping degrees of S 3-geometry manifolds — Xiao Ming Du [doi:10.1007/s10114-009-8077-8] (cited 16; Crossref fallback)
- 1967 Table 37: Composition of Scientific Workers by Academic Degrees and Ranks —  [doi:10.2753/res1060-9393091237a] (cited 0; Crossref fallback)
- ? Table 4: Comparison of ROM at the phase of BS and FS between EA and MA (unit: degrees). —  [doi:10.7717/peerj.10841/table-4] (cited 0; Crossref fallback)
- ? Table 3: Differences between prisoners and general population in stability parameters with eyes closed. —  [doi:10.7717/peerj.12489/table-3] (cited 0; Crossref fallback)
- ? Table 2: Body composition comparison between O-MF-BIA and ADP for body composition variables. —  [doi:10.7717/peerj.21301/table-2] (cited 0; Crossref fallback)
- ? Table 1: Mapping between data leakage types and ML pipeline phases. —  [doi:10.7717/peerj-cs.2730/table-1] (cited 0; Crossref fallback)
- 2019 Erratum to “On Self-mapping Degrees of S3-geometry Manifolds” — Xiao Ming Du, Xue Zhi Zhao [doi:10.1007/s10114-019-9022-0] (cited 0; Crossref fallback)

### TheoremSearch (theorem statements): table of mapping degrees between closed manifolds composition
- 2024 arXiv:2409.00907v1 Proposition 2: Let $K, L$, and $M$ be triangulated closed orientable $n$-manifolds. If $f: K \rightarrow L$ and $g: L \rightarrow M$ are simplicial maps with degrees $d$ and $d'$, respectively, then the degree of the composite map $g \circ f$ is $d'\cdot d$. — Simplicial degree $d$ self-maps on $n$-spheres (Biplab Basak, Raju Kumar Gupta, Ayushi Trivedi) [similarity 0.76]
- 2025 arXiv:2505.02386v1 Proposition 2: Let $K, L$, and $M$ be triangulated closed orientable $n$-manifolds. If $f: K \rightarrow L$ and $g: L \rightarrow M$ are simplicial maps with degrees $d$ and $d'$, respectively, then the degree of the composite map $g \circ f$ is $d'\cdot d$. — Minimal Simplicial Degree $d$ Maps from Genus $g$ Surfaces to the Torus (Biplab Basak, Ayushi Trivedi) [similarity 0.76]
- 2016 arXiv:1609.06637v1 Proposition 1.6: Let $M, N, P$ be oriented connected closed manifolds of the same dimension $n$.\vskip5.690551181102362pt(1) Let $f : M \longrightarrow N$ and $g : N \longrightarrow P$ be continuous maps. Then $ \deg (g \circ f) = \deg (f) \deg (g) . $\vskip5.690551181102362pt — Brouwer degree, domination of manifolds, and groups presentable by products (Pierre de la Harpe) [similarity 0.76]
- 2016 arXiv:1610.05979v1 Proposition 4.9: Notations as above, we have\[ \deg (\alpha _1 C_\v \alpha _2) = \deg (\alpha _1|_{I_1}) \deg (\alpha _2|_{I_2}). \] — The combinatorial Chow ring of products of graphs (Omid Amini) [similarity 0.75]
- 2025 arXiv:2506.11174v1 Lemma 2.8: Let $M$, $M'$ and $M''$ be closed oriented manifolds and let $f:M\longrightarrow M'$ and $g:M'\longrightarrow M''$ be exporting non-zero degree maps with constants $C$ and $D$ respectively. Then $g\circ f:M\longrightarrow M''$ exports group actions with consta — Large and iterated finite group actions on manifolds admitting non-zero degree maps to nilmanifolds (Jordi Daura Serrano) [similarity 0.71]
- 2021 arXiv:2112.05799v1 Lemma 3: (Standard; see \cite[Sec. 2.2]{Hatcher_2002}, for instance) If $u, u_1, u_2 : S^1 \to S^1$ are smooth maps such that $u = u_2 \circ u_1$, then $deg(u) = deg(u_2) deg(u_1)$. — Constant rank factorizations of smooth maps (Michael Robinson) [similarity 0.71]
- 2006 arXiv:math/0608018v1 Corollary 1: \begin{equation} \deg \gamma _R = \deg \gamma _P \, \deg \gamma _Q \, . \end{equation} — Geometry of planar log-fronts (Grigory Mikhalkin, Andrei Okounkov) [similarity 0.70]
- 2019 arXiv:1907.13336v1 Lemma 3.5 ({\cite[Lemma 2.1]{Wells74}}): In the above diagram \eqref{3.5}, $\mu \varrho = \pi _\ast \widetilde{\varrho }\pi ^\ast $ where $ \mu $ is the degree of the mapping $ \pi $. — On the Morse--Novikov Cohomology of blowing up complex manifolds (Yongpan Zou) [similarity 0.70]
- 2022 arXiv:2109.13790v2 Lemma 4.4: Given closed oriented $n$-manifolds $M,N$ and $m$-manifolds $W,Z$, we have\[ D(M,N)\cdot D(W,Z)\subseteq D(M\times W, N\times Z). \] — Realising sets of integers as mapping degree sets (Christoforos Neofytidis, Shicheng Wang, Zhongzi Wang) [similarity 0.70]
- 2013 arXiv:1307.0200v1 Lemma 6.4: ~ We have $\operatorname{\mathtt{h}}^{(N+i)}(\overline{X}\times \overline{X})\circ \operatorname{\mathtt{h}}^{(N+j)}(\overline{X}\times \overline{X})\subseteq \operatorname{\mathtt{h}}^{(N+i+j)}(\overline{X}\times \overline{X})$. — Motives and oriented cohomology of a linear algebraic group (Alexander Neshitov) [similarity 0.69]

### zbMATH Open: table of mapping degrees between closed manifolds composition
- 2020 Seeing the monodromy group of a Blaschke product — Wegert, Elias. Notices Am. Math. Soc. 67, No. 7, 965-975 (2020). [Zbl 1467.30035, https://zbmath.org/7308972] (searched: mapping degrees manifolds composition)
- 2014 Localization and homological stability of configuration spaces — Bendersky, Martin, Miller, Jeremy. Q. J. Math. 65, No. 3, 807-815 (2014). [Zbl 1306.55010, https://zbmath.org/6353662] (searched: mapping degrees manifolds composition)
- 2026 On the non-triviality of the torsion subgroup of the abelianized Johnson kernel — Faes, Quentin, Massuyeau, Gwénaël. Ann. Inst. Fourier 76, No. 1, 425-475 (2026) [Zbl None, https://zbmath.org/8152393] (searched: mapping degrees manifolds composition)

### Zenodo: table of mapping degrees between closed manifolds composition
- 2026 Nonzero-degree maps from flag fibers in generalized Dold manifolds — Lupini, Martino [doi:10.5281/zenodo.25150700]
- 2026 A Counterexample to the Kühnel–Lutz Strong Minimality Conjecture — Seamons, John [doi:10.5281/zenodo.25072887]
- 2022 closed — closed [doi:10.5281/zenodo.7400841]
- 2019 Application of latent heat Si PCM for CHP — Pan Vrettos; Nathan Levinson [doi:10.5281/zenodo.3554414]
- 2024 TPRoGI: a comprehensive rock glacier inventory for the Tibetan Plateau using deep learning — Sun, Zhangyu; Hu, Yan; Racoviteanu, Adina [doi:10.5281/zenodo.10732042]
- 2019 Emergence of life from excited strings in a new version of Darwinian's theory — Sepehri, Alireza [doi:10.5281/zenodo.3376190]
- 2026 TULLY STRUCTURAL MATHEMATICS & ALGEBRAIC TAXONOMY • VERSION 2.0 (FROZEN) A Mathematical Correspondence Between the Ordinary Periodic Table and the Dark Periodic Table Self-Contained Five-Fold Graded Algebraic Projection, Complete 118-Element Atlas, Extremal Analysis, and Deterministic Implementation — Tully, Chloe [doi:10.5281/zenodo.24735025]
- 2021 Taxonomic utility of Early Cretaceous Australian plesiosaurian vertebrae — Vakil, Vikram; Webb, Gregory; Cook, Alex [doi:10.26879/1095]
- 2016 47deg/macroid: Version 2.0 — Nick; Javi Pacheco; Sean Griffin [doi:10.5281/zenodo.205987]
- 2019 Hybrid electromagnetic suspension for high-speed vacuum transport — Nikolay Grebennikov; Alexander Kireev; Nikolay Kozhemyaka [doi:10.11591/ijpeds.v10.i1.pp74-82]
- 2019 FIGURE 9 in PE Note: Corrigenda to Murphey et al. 2018 — Murphey, Paul C. [doi:10.5281/zenodo.13355524]
- 2026 Prime periods of geodesics on Besse manifolds of complex projective type — Nifa, Anass [doi:10.5281/zenodo.24151012]
- 2019 Constructing biological Darwin's mechanism in string theory: Emergence of life and anti-life from highly excited strings — Sepehri, Alireza [doi:10.5281/zenodo.3376476]
- 2024 Gut microbiome strain-sharing within isolated village social networks (extended metadata) — Beghini, Francesco; Christakis, Nicholas; Nicoll, Liza [doi:10.5281/zenodo.11153185]
- 2022 Closed — Closed [doi:10.5281/zenodo.6461178]
- 2026 Coherence Theorem: A Base-12 Relative Phase Recursion Framework for Hex-Fibonacci Lattice Geometry — Lesperance, Joel Michael [doi:10.5281/zenodo.18643741]
- 2026 The Information Geometry of Diplomatic Games: Replicator Dynamics, Euclidean Topologies, and the Tetris Morphologies of Statecraft (Volume III) — Mamun, Syed Muntasir [doi:10.5281/zenodo.22990299]
- 2022 Closed — Closed [doi:10.5281/zenodo.6462581]
- 2026 Spheres and projective spaces determined by the one-form spectrum — Nifa, Anass [doi:10.5281/zenodo.24106555]
- 2025 Magnetic field closure as a topological constraint on universe geometry and boundary conditions — Ovando, Roberto B. B. [doi:10.5281/zenodo.16738841]

### DataCite repositories (figshare/ResearchGate/ValencyHub/all DOIs): table of mapping degrees between closed manifolds composition
- (no hits)

### Palomar registry (Lean-backed claims): table of mapping degrees between closed manifolds composition
- (no hits)

### Hexagon (hexagonmath.org, single-word search, ranked by words matched): table of mapping degrees between closed manifolds composition
- Dec 17, 2026 Mapping degrees to the Heisenberg manifold and undecidability of three-manifold domination — Xuyang Peng [hexagon:2612.03117] https://hexagonmath.org/2612.03117v1 (words 3/4: mapping, degrees, manifolds)
- Dec 26, 2026 Nonrecursive degrees of self-maps of a single closed manifold — Eren Ercan [hexagon:2612.08436] https://hexagonmath.org/2612.08436v1 (words 3/4: mapping, degrees, manifolds)
- Dec 19, 2026 One aspherical manifold realizes every computably enumerable mapping degree set — David Ganz [hexagon:2612.04005] https://hexagonmath.org/2612.04005v1 (words 3/4: mapping, degrees, manifolds)
- Dec 19, 2026 Simply connected strongly inflexible manifolds — David Ganz [hexagon:2612.03772] https://hexagonmath.org/2612.03772v1 (words 3/4: mapping, degrees, manifolds)
- Dec 27, 2026 A derived Kobayashi--Hitchin correspondence and virtual degrees for Haydys--Witten fields on mapping tori — Yexu Xing [hexagon:2612.08939] https://hexagonmath.org/2612.08939v2 (words 2/4: mapping, degrees)
- Dec 26, 2026 The boundary of the convex core of anti-de Sitter spacetimes with particles and of quasi-Fuchsian manifolds — Tejasvi Singh Tomar [hexagon:2612.08026] https://hexagonmath.org/2612.08026v1 (words 2/4: manifolds, composition)
- Dec 24, 2026 Fixed-point degrees for elementary abelian groups at odd primes — Rui Hao [hexagon:2612.07066] https://hexagonmath.org/2612.07066v2 (words 2/4: mapping, degrees)
- Dec 21, 2026 CW STRUCTURES ON TOPOLOGICAL FOUR-MANIFOLDS — Renxun Huang [hexagon:2612.05264] https://hexagonmath.org/2612.05264v1 (words 2/4: mapping, manifolds)
- Dec 20, 2026 Arithmetic mapping tori of a prescribed surface — Saijun Wang [hexagon:2612.04847] https://hexagonmath.org/2612.04847v1 (words 2/4: mapping, manifolds)
- Dec 19, 2026 Affine periods, Morita covers and first cohomology of mapping class groups — Ilyas Bayramov, Nikolay Bogachev [hexagon:2612.04188] https://hexagonmath.org/2612.04188v2 (words 2/4: mapping, degrees)
- Dec 27, 2026 Finite Complexity Is Bounded by Codepth over Every Noetherian Local Ring — Toru Tanaka [hexagon:2612.09433] https://hexagonmath.org/2612.09433v1 (words 2/4: degrees, composition)
- Dec 27, 2026 Universal Groups, Simplicial Seminorms and Bounded Cohomology — Luca Blanchi [hexagon:2612.09284] https://hexagonmath.org/2612.09284v2 (words 2/4: degrees, manifolds)
- Dec 27, 2026 Nonvanishing of unframed rigid secondary classes of foliations — Nuutti Kuosa [hexagon:2612.09255] https://hexagonmath.org/2612.09255v1 (words 2/4: degrees, manifolds)
- Dec 27, 2026 Explicit Root-Defect Ideals for Unrestricted Border Arithmetic Circuits, Log-Free Schatten-Moment and Character-Correlation Bounds, and Effective N^{1/6}-Regime Threshold-Circuit Lower Bounds on Prime-Order Elliptic Curves — T.J. Barton [hexagon:2612.07414] https://hexagonmath.org/2612.07414v1 (words 2/4: degrees, composition)
- Dec 22, 2026 Mass and Support of Integral Fundamental Cycles in Dimension Three — Luca Blanchi [hexagon:2612.05962] https://hexagonmath.org/2612.05962v2 (words 2/4: mapping, manifolds)
- Dec 22, 2026 The Baum–Connes map with coefficients and free actions — Qingyun Zeng [hexagon:2612.05919] https://hexagonmath.org/2612.05919v1 (words 2/4: mapping, degrees)
- Dec 19, 2026 Homotopical and Strict Fractional Suspensions: Picard Spectra, Obstructions, and the Height-One Case — Yuri Ximenes Lecca, Willian Goulart Gomes Velasco [hexagon:2612.04331] https://hexagonmath.org/2612.04331v1 (words 2/4: mapping, degrees)

### AI-math GitHub trackers (trureturing/open-math-agents/JSP/solved-conjectures): table of mapping degrees between closed manifolds composition
- (no hits)

### Public GitHub repositories and forks for table of mapping degrees between closed manifolds composition
- (no hits)

### Lean repositories including README files for table of mapping degrees between closed manifolds composition
- ssenge/LAIF (2026-12-28) https://github.com/ssenge/LAIF 
- Edward388/problem-web (2026-12-28) https://github.com/Edward388/problem-web A web of open problems across every field (yoonsulee.org/problems).
- xiyin137/PhysicsLogic (2026-10-26) https://github.com/xiyin137/PhysicsLogic 
- simon-dedeo/collatz-program (2026-08-04) https://github.com/simon-dedeo/collatz-program 
- Masa202611/hodge_conjecture_lean (2026-12-26) https://github.com/Masa202611/hodge_conjecture_lean Formalizing Hodge Theory, Structural Reductions, Obstruction Witnesses, and Mathlib4 PR Bridges in Lean 4
- drakestapleton/omega-principia (2026-12-22) https://github.com/drakestapleton/omega-principia Omega Principia — Pure-Omega Proof-Carrying Mathematical Discovery & Silicon Collider Engine
- synth-laboratories/rl (2026-12-28) https://github.com/synth-laboratories/rl FrontierRL · Reinforcement learning questions, published solutions and source records
- meta-introspector/SK_EFT_Hawking (2026-06-03) https://github.com/meta-introspector/SK_EFT_Hawking 
- 813ram/XiYinPhysLgc (2026-10-26) https://github.com/813ram/XiYinPhysLgc Copy of Xi Yin's Physics Logic, Nov 11.

### GitHub code and Markdown files for table of mapping degrees between closed manifolds composition
- (no hits)

### arXiv: realizable sets of degrees of maps between manifolds computably enumerable
- (no hits)

### OpenAlex: realizable sets of degrees of maps between manifolds computably enumerable
- ? Cupping in the computably enumerable degrees — Hong Hanh Tran [doi:10.32657/10356/165558] (cited 0; Crossref fallback)
- 2012 Maximal Pairs of Computably Enumerable Sets in the Computably Lipschitz Degrees — Klaus Ambos-Spies, Decheng Ding, Yun Fan [doi:10.1007/s00224-012-9424-1] (cited 10; Crossref fallback)
- 2022 $$sQ_1$$-degrees of computably enumerable sets — Roland Sh. Omanadze [doi:10.1007/s00153-022-00847-1] (cited 2; Crossref fallback)
- 2020 A Hierarchy of Turing Degrees — Rod Downey, Noam Greenberg [doi:10.23943/princeton/9780691199665.001.0001] (cited 6; Crossref fallback)
- 2020 Introduction — Rod Downey, Noam Greenberg [doi:10.23943/princeton/9780691199665.003.0001] (cited 0; Crossref fallback)
- 2020 Maximal totally α‎-c.a. degrees — Rod Downey, Noam Greenberg [doi:10.23943/princeton/9780691199665.003.0004] (cited 0; Crossref fallback)
- 2020 m-topped degrees — Rod Downey, Noam Greenberg [doi:10.23943/princeton/9780691199665.003.0006] (cited 0; Crossref fallback)
- 2020 Frontmatter —  [doi:10.1515/9780691200217-fm] (cited 0; Crossref fallback)
- 1988 RECURSIVELY ENUMERABLE SETS AND DEGREES A Study of Computably Generated Sets (Perspectives in Mathematical Logic) — Richard A. Shore [doi:10.1112/blms/20.5.541] (cited 0; Crossref fallback)
- 1988 Book Review: Recursively enumerable sets and degrees: A study of computable functions and computably generated sets — Marian Boykan Pour-El [doi:10.1090/s0273-0979-1988-15624-8] (cited 0; Crossref fallback)
- 2003 Definable Relations on the Computably Enumerable Degrees — Angsheng Li [doi:10.1007/978-1-4615-0755-0_12] (cited 1; Crossref fallback)
- 2020 Prompt permissions — Rod Downey, Noam Greenberg [doi:10.23943/princeton/9780691199665.003.0008] (cited 0; Crossref fallback)
- 2020 The hierarchy of totally α‎-c.a. degrees — Rod Downey, Noam Greenberg [doi:10.23943/princeton/9780691199665.003.0003] (cited 0; Crossref fallback)
- 2005 Computably Enumerable Sets in the Solovay and the Strong Weak Truth Table Degrees — George Barmpalias [doi:10.1007/11494645_2] (cited 11; Crossref fallback)
- 2010 The computable Lipschitz degrees of computably enumerable sets are not dense — Adam R. Day [doi:10.1016/j.apal.2010.06.008] (cited 10; Crossref fallback)

### TheoremSearch (theorem statements): realizable sets of degrees of maps between manifolds computably enumerable
- 2012 arXiv:1210.2101v1 Lemma 12.2: The set $\mathcal{CAS}$ is recursively enumerable. — Recognizing geometric 3-manifold groups using the word problem (Daniel Groves, Jason Fox Manning, Henry Wilton) [similarity 0.63]
- 2018 arXiv:1810.07103v1 Lemma 5.1: The Turing degrees of the dialectical sets, and of the $q$-dialectical sets, are exactly the c.e. Turing degrees. — Trial and error mathematics: Dialectical systems and completions of theories (Jacopo Amidei, Uri Andrews, Duccio Pianigiani) [similarity 0.63]
- 2021 arXiv:2110.01268v1 Proposition 3.7: The degree spectrum of $g$, as defined in Example \ref{ex:involution}, is all of the c.e. degrees. — Intrinsic complexity of recursive functions on natural numbers with standard order (Nikolay Bazhenov, Dariusz Kalociński, Michał Wrocławski) [similarity 0.61]
- 2020 arXiv:2011.00272v1 Theorem 8.18: If $A$ is an inhabited subset of $\mathbb{N} $, then the following are equivalent. \begin {enumerate} \item $A$ is the domain of a computable partial function. \item $A$ is the range of a computable partial function. \item $A$ is the range of a computable tota — Partial Functions and Recursion in Univalent Type Theory (Cory Knapp) [similarity 0.61]
- 2021 arXiv:2109.02037v1 Proposition 3.18: The following are equivalent for a set $A \subseteq \omega $: \begin {enumerate} \item $A$ is c.e., i.e.\ there is an algorithm which lists the elements of $A$. \par \item $A$ is the domain of a partial computable function. \par \item $A$ is the range of a par — Reverse mathematics of rings (Jordan Mitchell Barrett) [similarity 0.61]
- 2008 arXiv:0801.0350v1 Proposition 2.6: There exists an acceptable enumeration of partial computable functionals $\mathbb {X}\times P(\mathbb {N})\to \mathbb {Y}$. — Refinment of the "up to a constant" ordering using contructive co-immunity and alike. Application to the Min/Max hierarchy of Kolmogorov complexities (Marie Ferbus-Zanda, Serge Grigorieff) [similarity 0.60]
- 2017 arXiv:1703.09406v1 Lemma 4.5: Suppose that ${\mathcal{G}}$ has finite degree. Then $\deg _{\mathcal{G}}\leq _{\mathrm{T}}\mathbf{0}'$. — On the computability of graph Turing machines (Nathanael Ackerman, Cameron Freer) [similarity 0.60]
- 2023 arXiv:2305.18581v1 Theorem 3: For every finite sequence of c.e. degrees $\mathbf a_1, \mathbf a_2,\dots , \mathbf a_k$ there is a pair of c.e. sets $U\subseteq V$ such that an $\mathbf x$-computable set $X$, $U\subseteq X\subseteq V,$ exists if and only if $$ \mathbf a_1\le \mathbf x\mbox  — Degrees of selector functions and relative computable categoricity (I. Sh. Kalimullin) [similarity 0.60]
- 2021 arXiv:2110.01268v1 Proposition 3.15: Let $f$ be a computable block function with infinitely many pairwise non-embeddable types, each occurring finitely often. Then $\deg (c_f)$ is c.e. and $f_\mathcal {A} \geq _T c_f$ implies that $ deg(f_\mathcal {A})$ is c.e. — Intrinsic complexity of recursive functions on natural numbers with standard order (Nikolay Bazhenov, Dariusz Kalociński, Michał Wrocławski) [similarity 0.60]
- 2025 arXiv:2509.24343v1 Theorem 4.2: The class of Turing degrees of languages of SFTs on dimension $d\geq 2$ equals the class of computably enumerable Turing degrees. — Parametrized complexity of relations between multidimensional subshifts (Nicanor Carrasco-Vargas, Benjamin Hellouin de Menibus, Rémi Pallen) [similarity 0.60]

### zbMATH Open: realizable sets of degrees of maps between manifolds computably enumerable
- (no hits)

### Zenodo: realizable sets of degrees of maps between manifolds computably enumerable
- Unchecked. TimeoutError: The read operation timed out

### DataCite repositories (figshare/ResearchGate/ValencyHub/all DOIs): realizable sets of degrees of maps between manifolds computably enumerable
- (no hits)

### Palomar registry (Lean-backed claims): realizable sets of degrees of maps between manifolds computably enumerable
- (no hits)

### Hexagon (hexagonmath.org, single-word search, ranked by words matched): realizable sets of degrees of maps between manifolds computably enumerable
- Dec 27, 2026 Universal Classification Complexity in Profinite and Homological Fibres — Luca Blanchi [hexagon:2612.09651] https://hexagonmath.org/2612.09651v1 (words 3/4: manifolds, computably, enumerable)
- Dec 26, 2026 Nonrecursive degrees of self-maps of a single closed manifold — Eren Ercan [hexagon:2612.08436] https://hexagonmath.org/2612.08436v1 (words 3/4: manifolds, computably, enumerable)
- Dec 11, 2026 Local geometry of the realizable set, variational stability of the Einstein volume, and the DeWitt cone on three-manifolds — Jay Thrussell [hexagon:2612.01176] https://hexagonmath.org/2612.01176v2 (words 2/4: realizable, manifolds)
- Dec 11, 2026 Three-manifolds as hypersurfaces of four-dimensional space forms: the shifted Einstein adjugate, unimodular Lie groups, and the eight Thurston geometries — Jay Thrussell [hexagon:2612.01177] https://hexagonmath.org/2612.01177v2 (words 2/4: realizable, manifolds)
- Dec 11, 2026 The Einstein volume of three-manifolds: topological floors, global variational bounds, chiral helicity, and the Gauss-map Skyrme bound — Jay Thrussell [hexagon:2612.01108] https://hexagonmath.org/2612.01108v3 (words 2/4: realizable, manifolds)
- Dec 28, 2026 Unit congruences in a totally real field — Taoyu Zhu [hexagon:2612.09849] https://hexagonmath.org/2612.09849v1 (words 2/4: computably, enumerable)
- Dec 28, 2026 Exact counts on affine quartics with a K3 model — Taoyu Zhu [hexagon:2612.09805] https://hexagonmath.org/2612.09805v1 (words 2/4: computably, enumerable)
- Dec 28, 2026 Quartics over orders of prime-power index — Taoyu Zhu [hexagon:2612.09800] https://hexagonmath.org/2612.09800v1 (words 2/4: computably, enumerable)
- Dec 27, 2026 How many unknown alphabet sizes make causal identification undecidable? — Ryan Saklad [hexagon:2612.09588] https://hexagonmath.org/2612.09588v1 (words 2/4: computably, enumerable)
- Dec 27, 2026 Convex neural codes are undecidable in dimensions three and higher — Zhenyu Sun [hexagon:2612.09527] https://hexagonmath.org/2612.09527v1 (words 2/4: computably, enumerable)
- Dec 27, 2026 Counting points on cubics in real cyclotomic towers — Taoyu Zhu [hexagon:2612.09369] https://hexagonmath.org/2612.09369v1 (words 2/4: computably, enumerable)
- Dec 27, 2026 A fixed cubic with one integral witness — Taoyu Zhu [hexagon:2612.09365] https://hexagonmath.org/2612.09365v1 (words 2/4: computably, enumerable)
- Dec 27, 2026 Sextic representations in three variables over localisations of number rings — Taoyu Zhu [hexagon:2612.09364] https://hexagonmath.org/2612.09364v1 (words 2/4: computably, enumerable)
- Dec 27, 2026 Quartic representations over localisations selected by elliptic orders — Taoyu Zhu [hexagon:2612.09356] https://hexagonmath.org/2612.09356v1 (words 2/4: computably, enumerable)
- Dec 27, 2026 Quadratic equations and finite sets of integral points in multiquadratic extensions — Taoyu Zhu [hexagon:2612.09351] https://hexagonmath.org/2612.09351v1 (words 2/4: computably, enumerable)
- Dec 27, 2026 Finite-fold representations with one square root — Taoyu Zhu [hexagon:2612.09348] https://hexagonmath.org/2612.09348v1 (words 2/4: computably, enumerable)
- Dec 27, 2026 Finite-fold representations with one algebraic coordinate of degree nine — Taoyu Zhu [hexagon:2612.09342] https://hexagonmath.org/2612.09342v1 (words 2/4: computably, enumerable)
- Dec 27, 2026 Finite-fold representations in three algebraic integers — Taoyu Zhu [hexagon:2612.09336] https://hexagonmath.org/2612.09336v1 (words 2/4: computably, enumerable)
- Dec 27, 2026 Which coordinate may be a quadratic integer? — Taoyu Zhu [hexagon:2612.09322] https://hexagonmath.org/2612.09322v1 (words 2/4: computably, enumerable)
- Dec 27, 2026 Universal Groups, Simplicial Seminorms and Bounded Cohomology — Luca Blanchi [hexagon:2612.09284] https://hexagonmath.org/2612.09284v2 (words 2/4: manifolds, enumerable)
- Dec 26, 2026 Integer and Liouville Volumes Along a Fixed Divisor Progression — Sayed Barez [hexagon:2612.08711] https://hexagonmath.org/2612.08711v1 (words 2/4: computably, enumerable)
- Dec 26, 2026 A fixed norm equation in a totally real multiquadratic field — Taoyu Zhu [hexagon:2612.08156] https://hexagonmath.org/2612.08156v1 (words 2/4: computably, enumerable)
- Dec 26, 2026 Six unknowns over all quadratic orders — Taoyu Zhu [hexagon:2612.08153] https://hexagonmath.org/2612.08153v1 (words 2/4: computably, enumerable)
- Dec 26, 2026 Counting with prime denominators in totally real quartic fields — Taoyu Zhu [hexagon:2612.08152] https://hexagonmath.org/2612.08152v1 (words 2/4: computably, enumerable)
- Dec 26, 2026 Three and four polynomial unknowns in positive characteristic — Taoyu Zhu [hexagon:2612.08149] https://hexagonmath.org/2612.08149v1 (words 2/4: computably, enumerable)
- Dec 26, 2026 Exact counts with a common prime denominator on a plane cubic — Taoyu Zhu [hexagon:2612.08148] https://hexagonmath.org/2612.08148v1 (words 2/4: computably, enumerable)
- Dec 26, 2026 One prime denominator on a quartic surface — Taoyu Zhu [hexagon:2612.08147] https://hexagonmath.org/2612.08147v1 (words 2/4: computably, enumerable)
- Dec 26, 2026 How many denominator primes does a reciprocal equation need? — Taoyu Zhu [hexagon:2612.08144] https://hexagonmath.org/2612.08144v1 (words 2/4: computably, enumerable)
- Dec 26, 2026 Decidable quadratics and universal plane cubics over localised number rings — Taoyu Zhu [hexagon:2612.08142] https://hexagonmath.org/2612.08142v1 (words 2/4: computably, enumerable)
- Dec 26, 2026 One rank-one curve over the cyclotomic tower at three — Taoyu Zhu [hexagon:2612.08135] https://hexagonmath.org/2612.08135v1 (words 2/4: computably, enumerable)

### AI-math GitHub trackers (trureturing/open-math-agents/JSP/solved-conjectures): realizable sets of degrees of maps between manifolds computably enumerable
- (no hits)

### Public GitHub repositories and forks for realizable sets of degrees of maps between manifolds computably enumerable
- (no hits)

### Lean repositories including README files for realizable sets of degrees of maps between manifolds computably enumerable
- ssenge/LAIF (2026-12-28) https://github.com/ssenge/LAIF 
- NOELOO6/lean-conjecture-proofs (2026-12-03) https://github.com/NOELOO6/lean-conjecture-proofs Lean-verified solutions to conjectures and an index of independent research projects.
- arogee88/lean-conjecture-proofs (2026-12-28) https://github.com/arogee88/lean-conjecture-proofs Lean-verified solutions to conjectures and an index of independent research projects.
- synth-laboratories/rl (2026-12-28) https://github.com/synth-laboratories/rl FrontierRL · Reinforcement learning questions, published solutions and source records
- vexpaer/justsomepaper (2026-12-28) https://github.com/vexpaer/justsomepaper 
- s66lem/conjectures (2026-12-02) https://github.com/s66lem/conjectures 
- simon-dedeo/collatz-program (2026-08-04) https://github.com/simon-dedeo/collatz-program 
- drakestapleton/omega-principia (2026-12-22) https://github.com/drakestapleton/omega-principia Omega Principia — Pure-Omega Proof-Carrying Mathematical Discovery & Silicon Collider Engine

### GitHub code and Markdown files for realizable sets of degrees of maps between manifolds computably enumerable
- (no hits)

### arXiv: Ganz aspherical manifold computably enumerable mapping degree set
- (no hits)

### OpenAlex: Ganz aspherical manifold computably enumerable mapping degree set
- ? Cupping in the computably enumerable degrees — Hong Hanh Tran [doi:10.32657/10356/165558] (cited 0; Crossref fallback)
- 1999 Degree-Theoretic Aspects of Computably Enumerable Reals — Cristian S. Calude, Richard Coles, Peter H. Hertling [doi:10.1017/cbo9780511565670.003] (cited 9; Crossref fallback)
- 2018 A Computably Enumerable Partial Ordering Without Computably Enumerable Maximal Chains and Antichains — A. S. Morozov [doi:10.1134/s0037446618030096] (cited 0; Crossref fallback)
- 2008 Prime models of computably enumerable degree — Rachel Epstein [doi:10.2178/jsl/1230396926] (cited 1; Crossref fallback)
- 2009 Every computably enumerable random real is provably computably enumerable random — C. S. Calude, N. J. Hay [doi:10.1093/jigpal/jzp015] (cited 4; Crossref fallback)
- 2023 Set Theory, Requirements, Witnesses — Kenneth J. Supowit [doi:10.1007/978-3-031-26904-2_2] (cited 0; Crossref fallback)
- 2025 Computably Enumerable Semisimple Rings — Huishan Wu [doi:10.3390/math13030337] (cited 0; Crossref fallback)
- 2007 A Cappable Almost Everywhere Dominating Computably Enumerable Degree — George Barmpalias, Antonio Montalbán [doi:10.1016/j.entcs.2006.08.005] (cited 5; Crossref fallback)
- 2001 Every incomplete computably enumerable truth-table degree is branching — Peter A. Fejer, Richard A. Shore [doi:10.1007/s001530000050] (cited 0; Crossref fallback)
- 2001 On the filter of computably enumerable supersets of an r-maximal set — Steffen Lempp, André Nies, D. Reed Solomon [doi:10.1007/pl00003846] (cited 3; Crossref fallback)
- 2026 Continuity Properties of Constructive Operators on the Set of Computably Enumerable Real Numbers — M. Kh. Faizrakhmanov, Z. K. Shchedrikova [doi:10.1134/s1055134426010025] (cited 0; Crossref fallback)
- 2009 Computably Enumerable Languages —  [doi:10.1007/978-1-84882-497-3_7] (cited 0; Crossref fallback)
- 2003 Truth-Table Complete Computably Enumerable Sets — Marat M. Arslanov [doi:10.1007/978-1-4615-0755-0_1] (cited 7; Crossref fallback)
- 2012 Maximal Pairs of Computably Enumerable Sets in the Computably Lipschitz Degrees — Klaus Ambos-Spies, Decheng Ding, Yun Fan [doi:10.1007/s00224-012-9424-1] (cited 10; Crossref fallback)
- 2003 Definable Relations on the Computably Enumerable Degrees — Angsheng Li [doi:10.1007/978-1-4615-0755-0_12] (cited 1; Crossref fallback)

### TheoremSearch (theorem statements): Ganz aspherical manifold computably enumerable mapping degree set
- 2021 arXiv:2110.01268v1 Proposition 3.7: The degree spectrum of $g$, as defined in Example \ref{ex:involution}, is all of the c.e. degrees. — Intrinsic complexity of recursive functions on natural numbers with standard order (Nikolay Bazhenov, Dariusz Kalociński, Michał Wrocławski) [similarity 0.61]
- 2017 arXiv:1703.09406v1 Theorem 4.7: Suppose that ${\mathcal{G}}$ has finite degree and $\{ {\mathfrak {M}}\} $ is total. Then $\{ {\mathfrak {M}}\} $ is computable from $\deg _{\mathcal{G}}$ and its range is contained in $\mathfrak {A}^{<G}$. — On the computability of graph Turing machines (Nathanael Ackerman, Cameron Freer) [similarity 0.59]
- 2021 arXiv:2110.01268v1 Theorem 3.12: The spectrum of any unary total computable non-quasi-block function is equal to the c.e. degrees. — Intrinsic complexity of recursive functions on natural numbers with standard order (Nikolay Bazhenov, Dariusz Kalociński, Michał Wrocławski) [similarity 0.57]
- 2015 arXiv:1505.01707v1 Theorem 5.5 (Hirschfeldt, Jockusch, McNicholl, and Schupp \c: Every nonlow c.e.\ degree contains a c.e.\ set $A$ such that $\rho (A)=\frac{1}{2}$ and $A$ is not coarsely computable. — Coarse Reducibility and Algorithmic Randomness (Denis R. Hirschfeldt, Carl G. Jockusch, Rutger Kuyper) [similarity 0.56]
- 2005 arXiv:math/0408279v4 Theorem 5.3 (Soare’s Automorphism Theorem \cite{Soare:74}): Let $A$ and $\widehat{A}$ be two noncomputable computably enumerable sets.\begin{enumerate} \item Then there is a $\Delta ^0_3$ isomorphism $\Lambda $ between $\mathcal{E}(A) \cup \mathcal{C}(A)$ and $\mathcal{E}(\widehat{A}) \cup \mathcal{C}(\widehat{A})$. Fu — Extensions Theorems, Orbits, and Automorphisms of the Computably Enumerable Sets (Peter Cholak, Leo Harrington) [similarity 0.56]
- 2018 arXiv:1810.07103v1 Lemma 5.1: The Turing degrees of the dialectical sets, and of the $q$-dialectical sets, are exactly the c.e. Turing degrees. — Trial and error mathematics: Dialectical systems and completions of theories (Jacopo Amidei, Uri Andrews, Duccio Pianigiani) [similarity 0.55]
- 2023 arXiv:2207.08316v3 Theorem 3: If a rigid structure $\mathcal A$ has a uniform degree of relative computable categoricity ${\bf d}$ then the degree ${\bf d}$ is c.e. — Notes on degrees of relative computable categoricity (I. Sh. Kalimullin) [similarity 0.55]
- 2017 arXiv:1703.09406v1 Lemma 4.5: Suppose that ${\mathcal{G}}$ has finite degree. Then $\deg _{\mathcal{G}}\leq _{\mathrm{T}}\mathbf{0}'$. — On the computability of graph Turing machines (Nathanael Ackerman, Cameron Freer) [similarity 0.55]
- 2015 arXiv:1505.01901v1 Corollary 4.3: If $\mathbf{a}$ is a c.e. degree, then $\mathbf{a}$ is low if and only if every c.e. set in $\mathbf{a}$ that has a density is coarsely computable. — Asymptotic density and the coarse computability bound (Denis R. Hirschfeldt, Carl G. Jockusch,, Timothy H. McNicholl) [similarity 0.55]
- 2018 arXiv:1811.07172v1 Proposition 2.3: There is a c.e.\@ set $A$ such that $\alpha (A)=1$ but $A$ is not densely computable. — Dense computability, upper cones, and minimal pairs (Eric P. Astor, Denis R. Hirschfeldt, Carl G. Jockusch) [similarity 0.55]

### zbMATH Open: Ganz aspherical manifold computably enumerable mapping degree set
- (no hits)

### Zenodo: Ganz aspherical manifold computably enumerable mapping degree set
- 2026 Predicting prefixes with finite lists in high computably enumerable degrees (DRAFT) — Geiger, Lukas [doi:10.5281/zenodo.25649167]
- 2016 The Friedberg–Muchnik Theorem and the Finite Injury Method — Sokolov, Camila; Singh, Elena [doi:10.83842/archaeologmetexc.a000922]
- 2019 Minimal Pairs and the Local Structure of the C.E. Degrees — Jensen, Soren; Petrov, Clara [doi:10.83842/laparoscopminacc.a000931]
- 2026 Exact rational columns do not control meet computability — Higuchi, Joaquim Reizi [doi:10.5281/zenodo.25533823]
- 2026 Two-variable undecidability in free lattice-ordered groups — Lupini, Martino [doi:10.5281/zenodo.25213149]
- 2002 Additive Distances and Quasi_Distances Between Words — Calude, Cristian S.; Salomaa, Kai; Yu, Sheng [doi:10.3217/jucs-008-02-0141]
- 2026 Recursive Enumerability of Classical Worlds in Finite-Information Ontologies — Williams, Lance R. [doi:10.5281/zenodo.18962039]
- 2026 Disjoint Length Equalities Make Strict-Regular Word Equations Undecidable — Li, Qiaoshu [doi:10.5281/zenodo.24805225]
- 2017 A new proof of Smorynski's theorem — Tyszka Apoloniusz [doi:10.5281/zenodo.949497]
- 1997 Surjective Functions on Computably Growing Cantor Sets — Hertling, Peter [doi:10.3217/jucs-003-11-1226]
- 2026 The symmetry group of Turk's head links, and survey Problem D for links — Stanggassinger, Werner Alois [doi:10.5281/zenodo.25181054]
- 2026 Hilbert's Tenth Problem Is Undecidable for Every Function Field of Positive Characteristic — Goel, Dave [doi:10.5281/zenodo.25670541]
- 2026 Semantic covers of Hilbert-term outputs bound the size of facial reductions — Higuchi, Joaquim Reizi [doi:10.5281/zenodo.25536772]
- 1915 Cavernous Angeioma in the Wall of the Left Auricle. — Manifold, R. F. [doi:10.1016/s0140-6736(01)58569-4]
- 2026 Nonzero-degree maps from flag fibers in generalized Dold manifolds — Lupini, Martino [doi:10.5281/zenodo.25150700]
- 2019 OPPO NMT System for IWSLT 2019 — Li, Xiaopu; Xue, Zhengshan; Hao, Jie [doi:10.5281/zenodo.3525570]
- 2010 An Axiomatization of a First-order Branching Time Temporal Logic — Doder, Dragan; Ognjanović, Zoran; Marković, Zoran [doi:10.3217/jucs-016-11-1439]
- 2005 Ergodic properties of rational mappings with large topological degree — Guedj, Vincent [doi:10.4007/annals.2005.161.1589]
- 2026 Weak Hilbert embeddings of orthomodular posets: finite moments, effect extensions and Boolean gluing — Higuchi, Joaquim Reizi [doi:10.5281/zenodo.25685759]
- 2024 SoK EVM Gas Pricing Methods, Mechanics and Transaction Pricing Services — Bacha, Sam [doi:10.5281/zenodo.11077372]

### DataCite repositories (figshare/ResearchGate/ValencyHub/all DOIs): Ganz aspherical manifold computably enumerable mapping degree set
- (no hits)

### Palomar registry (Lean-backed claims): Ganz aspherical manifold computably enumerable mapping degree set
- (no hits)

### Hexagon (hexagonmath.org, single-word search, ranked by words matched): Ganz aspherical manifold computably enumerable mapping degree set
- Dec 19, 2026 One aspherical manifold realizes every computably enumerable mapping degree set — David Ganz [hexagon:2612.04005] https://hexagonmath.org/2612.04005v1 (words 3/4: aspherical, computably, enumerable)
- Dec 27, 2026 Universal Classification Complexity in Profinite and Homological Fibres — Luca Blanchi [hexagon:2612.09651] https://hexagonmath.org/2612.09651v1 (words 3/4: aspherical, computably, enumerable)
- Dec 28, 2026 Unit congruences in a totally real field — Taoyu Zhu [hexagon:2612.09849] https://hexagonmath.org/2612.09849v1 (words 2/4: computably, enumerable)
- Dec 28, 2026 Exact counts on affine quartics with a K3 model — Taoyu Zhu [hexagon:2612.09805] https://hexagonmath.org/2612.09805v1 (words 2/4: computably, enumerable)
- Dec 28, 2026 Quartics over orders of prime-power index — Taoyu Zhu [hexagon:2612.09800] https://hexagonmath.org/2612.09800v1 (words 2/4: computably, enumerable)
- Dec 27, 2026 How many unknown alphabet sizes make causal identification undecidable? — Ryan Saklad [hexagon:2612.09588] https://hexagonmath.org/2612.09588v1 (words 2/4: computably, enumerable)
- Dec 27, 2026 Convex neural codes are undecidable in dimensions three and higher — Zhenyu Sun [hexagon:2612.09527] https://hexagonmath.org/2612.09527v1 (words 2/4: computably, enumerable)
- Dec 27, 2026 Counting points on cubics in real cyclotomic towers — Taoyu Zhu [hexagon:2612.09369] https://hexagonmath.org/2612.09369v1 (words 2/4: computably, enumerable)
- Dec 27, 2026 A fixed cubic with one integral witness — Taoyu Zhu [hexagon:2612.09365] https://hexagonmath.org/2612.09365v1 (words 2/4: computably, enumerable)
- Dec 27, 2026 Sextic representations in three variables over localisations of number rings — Taoyu Zhu [hexagon:2612.09364] https://hexagonmath.org/2612.09364v1 (words 2/4: computably, enumerable)
- Dec 27, 2026 Quartic representations over localisations selected by elliptic orders — Taoyu Zhu [hexagon:2612.09356] https://hexagonmath.org/2612.09356v1 (words 2/4: computably, enumerable)
- Dec 27, 2026 Quadratic equations and finite sets of integral points in multiquadratic extensions — Taoyu Zhu [hexagon:2612.09351] https://hexagonmath.org/2612.09351v1 (words 2/4: computably, enumerable)
- Dec 27, 2026 Finite-fold representations with one square root — Taoyu Zhu [hexagon:2612.09348] https://hexagonmath.org/2612.09348v1 (words 2/4: computably, enumerable)
- Dec 27, 2026 Finite-fold representations with one algebraic coordinate of degree nine — Taoyu Zhu [hexagon:2612.09342] https://hexagonmath.org/2612.09342v1 (words 2/4: computably, enumerable)
- Dec 27, 2026 Finite-fold representations in three algebraic integers — Taoyu Zhu [hexagon:2612.09336] https://hexagonmath.org/2612.09336v1 (words 2/4: computably, enumerable)
- Dec 27, 2026 Which coordinate may be a quadratic integer? — Taoyu Zhu [hexagon:2612.09322] https://hexagonmath.org/2612.09322v1 (words 2/4: computably, enumerable)
- Dec 26, 2026 Integer and Liouville Volumes Along a Fixed Divisor Progression — Sayed Barez [hexagon:2612.08711] https://hexagonmath.org/2612.08711v1 (words 2/4: computably, enumerable)
- Dec 26, 2026 Nonrecursive degrees of self-maps of a single closed manifold — Eren Ercan [hexagon:2612.08436] https://hexagonmath.org/2612.08436v1 (words 2/4: computably, enumerable)
- Dec 26, 2026 A fixed norm equation in a totally real multiquadratic field — Taoyu Zhu [hexagon:2612.08156] https://hexagonmath.org/2612.08156v1 (words 2/4: computably, enumerable)
- Dec 26, 2026 Six unknowns over all quadratic orders — Taoyu Zhu [hexagon:2612.08153] https://hexagonmath.org/2612.08153v1 (words 2/4: computably, enumerable)
- Dec 26, 2026 Counting with prime denominators in totally real quartic fields — Taoyu Zhu [hexagon:2612.08152] https://hexagonmath.org/2612.08152v1 (words 2/4: computably, enumerable)
- Dec 26, 2026 Three and four polynomial unknowns in positive characteristic — Taoyu Zhu [hexagon:2612.08149] https://hexagonmath.org/2612.08149v1 (words 2/4: computably, enumerable)
- Dec 26, 2026 Exact counts with a common prime denominator on a plane cubic — Taoyu Zhu [hexagon:2612.08148] https://hexagonmath.org/2612.08148v1 (words 2/4: computably, enumerable)
- Dec 26, 2026 One prime denominator on a quartic surface — Taoyu Zhu [hexagon:2612.08147] https://hexagonmath.org/2612.08147v1 (words 2/4: computably, enumerable)
- Dec 26, 2026 How many denominator primes does a reciprocal equation need? — Taoyu Zhu [hexagon:2612.08144] https://hexagonmath.org/2612.08144v1 (words 2/4: computably, enumerable)
- Dec 26, 2026 Decidable quadratics and universal plane cubics over localised number rings — Taoyu Zhu [hexagon:2612.08142] https://hexagonmath.org/2612.08142v1 (words 2/4: computably, enumerable)
- Dec 26, 2026 One rank-one curve over the cyclotomic tower at three — Taoyu Zhu [hexagon:2612.08135] https://hexagonmath.org/2612.08135v1 (words 2/4: computably, enumerable)
- Dec 26, 2026 Four unknowns over a regular ring and compatibility at infinitely many primes — Taoyu Zhu [hexagon:2612.08134] https://hexagonmath.org/2612.08134v1 (words 2/4: computably, enumerable)
- Dec 26, 2026 Diophantine equations soluble near every proper closed subset — Taoyu Zhu [hexagon:2612.08133] https://hexagonmath.org/2612.08133v1 (words 2/4: computably, enumerable)
- Dec 26, 2026 Plane cubics and polynomial dependence on the input — Taoyu Zhu [hexagon:2612.08131] https://hexagonmath.org/2612.08131v1 (words 2/4: computably, enumerable)

### AI-math GitHub trackers (trureturing/open-math-agents/JSP/solved-conjectures): Ganz aspherical manifold computably enumerable mapping degree set
- (no hits)

### Public GitHub repositories and forks for Ganz aspherical manifold computably enumerable mapping degree set
- (no hits)

### Lean repositories including README files for Ganz aspherical manifold computably enumerable mapping degree set
- (no hits)

### GitHub code and Markdown files for Ganz aspherical manifold computably enumerable mapping degree set
- (no hits)

### arXiv: self-map degree sets multiplicative monoid realization manifold
- (no hits)

### OpenAlex: self-map degree sets multiplicative monoid realization manifold
- ? Figure 2: Heat map indicating the degree of mismatch between the Multiplicative Risk Model and the generalized functional response. —  [doi:10.7717/peerj.13920/fig-2] (cited 0; Crossref fallback)
- 2009 A Localized Linear Manifold Self-organizing Map — Hui-Cheng ZHENG, Wei SHEN [doi:10.3724/sp.j.1004.2008.01298] (cited 0; Crossref fallback)
- 2006 The Minimal Generating Sets of the Multiplicative Monoid of a Finite Commutative Ring — David E. Dobbs, Brian C. Irick [doi:10.1216/rmjm/1181069410] (cited 0; Crossref fallback)
- 2013 Manifold learning and visualization based on self-organizing map — Chao SHAO, Chunhong WAN [doi:10.3724/sp.j.1087.2013.01917] (cited 0; Crossref fallback)
- 2012 Preordered sets valued in a GL-monoid — Qiang Pu, Dexue Zhang [doi:10.1016/j.fss.2011.06.012] (cited 39; Crossref fallback)
- 1994 Fuzzy self-organizing map — Petri Vuorimaa [doi:10.1016/0165-0114(94)90312-3] (cited 94; Crossref fallback)
- 2011 Posets and monoid sets —  [doi:10.1017/cbo9780511863226.007] (cited 0; Crossref fallback)
- ? Self-organizing map quantization error approach for detecting temporal variations in image sets — John Mwangi Wandeto [doi:10.70675/4fdb3213z33dcz447bzac3dz177554d540ca] (cited 0; Crossref fallback)
- 2009 Grammar theory based on lattice-ordered monoid — Xiuhong Guo [doi:10.1016/j.fss.2008.07.009] (cited 12; Crossref fallback)
- 2025 On Enforcing Satisfiable, Coherent, and Minimal Sets of Self-Map Constraints in MatBase —  [doi:10.56831/psen-06-179] (cited 0; Crossref fallback)
- ? Degree Map —  [doi:10.4148/npp.12418.cmp.j9602469w] (cited 0; Crossref fallback)
- ? Manifold reconstruction from discrete point sets — Man Kwun Chiu [doi:10.14711/thesis-b1274233] (cited 1; Crossref fallback)
- 2019 Научные основания и практики измерения степени самореализованности человека (Scientific Basis and Practice of Measuring the Degree of Human Self-realization) — Anna Veryaskina [doi:10.2139/ssrn.3491328] (cited 0; Crossref fallback)
- 2007 The Hierarchical Isometric Self-Organizing Map for Manifold Representation — Haiying Guan, Matthew Turk [doi:10.1109/cvpr.2007.383402] (cited 5; Crossref fallback)
- 2012 Shifting the Mind‐Sets of Management: The Key Fix for Value Leaks —  [doi:10.1002/9781119198758.ch6] (cited 0; Crossref fallback)

### TheoremSearch (theorem statements): self-map degree sets multiplicative monoid realization manifold
- 2023 arXiv:2303.11922v2 Theorem 2.1: There exists a multiplicative set $A$ containing $\{ 0, 1\} $ which is not $D(M)$ for any closed oriented $n$-manifold $M$. — On the realisation problem for mapping degree sets (Christoforos Neofytidis, Hongbin Sun, Ye Tian) [similarity 0.65]
- 2024 arXiv:2301.13719v5 Corollary 3.4: Let $M_i, N_i, \, i=1, \ldots , r$, be oriented closed connected $n$-manifolds such that $\pi _{n-1}(N_i)=0$, $i=1,\ldots , r$, and $D(M_i,N_j)=\{ 0\} $, for $i\neq j$. Then\[ D(M_1 \# \cdots \# M_r, N_1 \# \cdots \# N_r )= \bigcap _{i=1}^r D(M_i,N_i). \] — Finite sets containing zero are mapping degree sets (Cristina Costoya, Vicente Muñoz, Antonio Viruel) [similarity 0.64]
- 2023 arXiv:2303.11922v2 Theorem 2.3: For each positive integer $n\ne 1, 2, 4, 5$, every finite set of integers containing $0$ is the mapping degree set of some $n$-manifolds.For each positive integer $n\ne 1, 2$, every finite multiplicative set containing $\{ 0,1 \} $ is the self-mapping degree s — On the realisation problem for mapping degree sets (Christoforos Neofytidis, Hongbin Sun, Ye Tian) [similarity 0.64]
- 2023 arXiv:2303.11922v2 Theorem 3.4: Let $M, N$ be two closed oriented manifolds of dimension $n$ and $W$ be a closed oriented manifold of dimension $k$. Suppose\begin{itemize} \item[(i)]$W$ does not admit maps of non-zero degree from direct products $W_1\times W_2$, where $\dim W_1, \dim W_2 >0$ — On the realisation problem for mapping degree sets (Christoforos Neofytidis, Hongbin Sun, Ye Tian) [similarity 0.64]
- 2016 arXiv:1605.08725v1 Theorem 17 (Amann--Weiss, F\"{u}hrer): There exists a unique map $\deg $ satisfying the following axioms: \begin {itemize} \item \textbf {Normalization.} $\deg ( {id} _{\overline {U}}, U) = 1$ for any open $U \subset \mathds{R} ^d$ containing the origin. \item \textbf {Additivity.} For every pair o — Uniqueness of dynamical zeta functions and symmetric products (Eduardo Blanco Gomez, Luis Hernandez-Corbato, Francisco R. Ruiz del Portal) [similarity 0.63]
- 2021 arXiv:2106.11431v1 Theorem 1.2: There exists a unique integer valued map\[ \deg : \mathscr {A} \to \mathbb {Z} \]satisfying the next properties:\begin{enumerate} \item[{\rm (N)}]\textbf{Normalization:} $\deg (L,\Omega ,\varepsilon )=\varepsilon (L)$ for all $L\in GL(X,Y)$ if $0\in \Omega $.  — Axiomatization of the degree of Fitzpatrick, Pejsachowicz and Rabier (Julián López-Gómez, Juan Carlos Sampedro) [similarity 0.63]
- 2019 arXiv:1911.01252v1 Theorem 2.4: \cite[Definition 2.9 and Theorem 2.10]{K} Let\[ \mathcal{M} =\{ (F,G,h)|G\in \mathcal{O}, T\in \mathcal{F}_1(\bar{G}), F\in \mathcal{F}_T(\bar{G}), h\notin F(\partial G)\} . \]There exists a unique degree function $d:\mathcal{M}\rightarrow \mathbb {Z}$ that sa — Dirichlet boundary value problem related to the $p(x)-$Laplacian with discontinuous nonlinearity (Mustapha Ait Hammou) [similarity 0.63]
- 2010 arXiv:1010.1638v1 Lemma 2.3: Let $M$ be a closed oriented manifold. Suppose $M$ has a self-map of degree $n$, i.e., $n\in \c{D}(M)$. Then there is a $\pi _1$-surjective map $g: M\# M\to M$ of degree $n+1$, i.e., $n+1\in \c{D}_{surj}(M\# M, M)$. — Finiteness of mapping degree sets for 3-manifolds (Pierre Derbez, Hongbin Sun, Shicheng Wang) [similarity 0.63]
- 2023 arXiv:2202.03159v4 Proposition A.1: Let $M$ and $N$ be oriented closed connected manifolds of the same dimension. Then the set \[ \deg (M,N) \coloneqq \bigl \{ \deg f \bigm | f \in \map (M,N) \bigr \} \subset \mathbb{Z} \] of mapping degrees is recursively enumerable. — $L^2$-Betti numbers and computability of reals (Clara Loeh, Matthias Uschold) [similarity 0.63]
- 2022 arXiv:2109.13790v2 Lemma 4.4: Given closed oriented $n$-manifolds $M,N$ and $m$-manifolds $W,Z$, we have\[ D(M,N)\cdot D(W,Z)\subseteq D(M\times W, N\times Z). \] — Realising sets of integers as mapping degree sets (Christoforos Neofytidis, Shicheng Wang, Zhongzi Wang) [similarity 0.63]

### zbMATH Open: self-map degree sets multiplicative monoid realization manifold
- (no hits)

### Zenodo: self-map degree sets multiplicative monoid realization manifold
- Unchecked. TimeoutError: The read operation timed out

### DataCite repositories (figshare/ResearchGate/ValencyHub/all DOIs): self-map degree sets multiplicative monoid realization manifold
- 2026 [Zenodo] Working Notes in Mathematics and Statistics — Rudd, Tavis [doi:10.5281/zenodo.25574602] (created:2026-12-23)
- 2026 [Zenodo] Working Notes in Mathematics and Statistics — Rudd, Tavis [doi:10.5281/zenodo.25708326] (created:2026-12-28)
- 2026 [Zenodo] Working Notes in Mathematics and Statistics — Rudd, Tavis [doi:10.5281/zenodo.25707879] (created:2026-12-28)
- 2026 [Zenodo] Working Notes in Mathematics and Statistics — Rudd, Tavis [doi:10.5281/zenodo.25706609] (created:2026-12-28)
- 2026 [Zenodo] Working Notes in Mathematics and Statistics — Rudd, Tavis [doi:10.5281/zenodo.25706374] (created:2026-12-28)
- 2026 [Zenodo] Working Notes in Mathematics and Statistics — Rudd, Tavis [doi:10.5281/zenodo.25706211] (created:2026-12-28)
- 2026 [Zenodo] Working Notes in Mathematics and Statistics — Rudd, Tavis [doi:10.5281/zenodo.25706052] (created:2026-12-28)
- 2026 [Zenodo] Working Notes in Mathematics and Statistics — Rudd, Tavis [doi:10.5281/zenodo.25705746] (created:2026-12-28)
- 2026 [Zenodo] Working Notes in Mathematics and Statistics — Rudd, Tavis [doi:10.5281/zenodo.25705507] (created:2026-12-28)
- 2026 [Zenodo] Working Notes in Mathematics and Statistics — Rudd, Tavis [doi:10.5281/zenodo.25705351] (created:2026-12-28)
- 2026 [Zenodo] Working Notes in Mathematics and Statistics — Rudd, Tavis [doi:10.5281/zenodo.25705121] (created:2026-12-28)
- 2026 [Zenodo] Working Notes in Mathematics and Statistics — Rudd, Tavis [doi:10.5281/zenodo.25701215] (created:2026-12-28)
- 2026 [Zenodo] Working Notes in Mathematics and Statistics — Rudd, Tavis [doi:10.5281/zenodo.25700591] (created:2026-12-27)
- 2026 [Zenodo] Working Notes in Mathematics and Statistics — Rudd, Tavis [doi:10.5281/zenodo.25700087] (created:2026-12-27)
- 2026 [Zenodo] Working Notes in Mathematics and Statistics — Rudd, Tavis [doi:10.5281/zenodo.25699077] (created:2026-12-27)
- 2026 [Zenodo] Working Notes in Mathematics and Statistics — Rudd, Tavis [doi:10.5281/zenodo.25698407] (created:2026-12-27)
- 2026 [Zenodo] Working Notes in Mathematics and Statistics — Rudd, Tavis [doi:10.5281/zenodo.25698347] (created:2026-12-27)
- 2026 [Zenodo] Working Notes in Mathematics and Statistics — Rudd, Tavis [doi:10.5281/zenodo.25698125] (created:2026-12-27)
- 2026 [Zenodo] Working Notes in Mathematics and Statistics — Rudd, Tavis [doi:10.5281/zenodo.25668261] (created:2026-12-26)
- 2026 [Zenodo] Working Notes in Mathematics and Statistics — Rudd, Tavis [doi:10.5281/zenodo.25667433] (created:2026-12-26)

### Palomar registry (Lean-backed claims): self-map degree sets multiplicative monoid realization manifold
- (no hits)

### Hexagon (hexagonmath.org, single-word search, ranked by words matched): self-map degree sets multiplicative monoid realization manifold
- Dec 27, 2026 Automatic semifreeness and Kähler realization of Hamiltonian circle actions on six-manifolds — Ce Shen [hexagon:2612.09210] https://hexagonmath.org/2612.09210v1 (words 3/4: degree, realization, manifold)
- Dec 26, 2026 Nonrecursive degrees of self-maps of a single closed manifold — Eren Ercan [hexagon:2612.08436] https://hexagonmath.org/2612.08436v1 (words 3/4: degree, realization, manifold)
- Dec 28, 2026 Fibre diameter and global Weil-Petersson distance in degenerations of Calabi-Yau manifolds — Christopher D. Long [hexagon:2612.09907] https://hexagonmath.org/2612.09907v1 (words 2/4: multiplicative, manifold)
- Dec 27, 2026 An exact saturation criterion for the type D realization of cyclotomic Brauer algebras — Annonymous [hexagon:2612.08998] https://hexagonmath.org/2612.08998v1 (words 2/4: degree, realization)
- Dec 27, 2026 SMOOTH s-COBORDISMS OF THE QUATERNIONIC THREE-MANIFOLD — Renxun Huang [hexagon:2612.08920] https://hexagonmath.org/2612.08920v1 (words 2/4: degree, manifold)
- Dec 26, 2026 Fourier gaps and exact low-degree projections of monotone Boolean functions — Yibo Peng, Haotian Tang, Zhihao Zheng [hexagon:2612.08577] https://hexagonmath.org/2612.08577v1 (words 2/4: degree, realization)
- Dec 25, 2026 The multiplicative complexity of $2\times 2$ matrix multiplication over $\mathbb{F}_2$ is seven — Vaibhav Tulsyan [hexagon:2612.07604] https://hexagonmath.org/2612.07604v1 (words 2/4: degree, multiplicative)
- Dec 28, 2026 Chern character numbers of Hilbert schemes of points and generalized Kummer varieties — Yexu Xing [hexagon:2612.10200] https://hexagonmath.org/2612.10200v1 (words 2/4: degree, manifold)
- Dec 28, 2026 Local criteria for Kochen–Specker colourings and frame probabilities over number fields — Eren Ercan [hexagon:2612.10192] https://hexagonmath.org/2612.10192v1 (words 2/4: degree, realization)
- Dec 28, 2026 Elliptic Chow projectors on reciprocal threefolds and cycles on their powers — Santiago Pineda Montoya, Vedran Menđušić [hexagon:2612.10043] https://hexagonmath.org/2612.10043v1 (words 2/4: degree, multiplicative)
- Dec 28, 2026 Reed-Solomon Codes, Vandermonde Determinants, MDS Optimality, and BCH Decoding Bounds in Lean 4 — Jaden Wong [hexagon:2612.09955] https://hexagonmath.org/2612.09955v1 (words 2/4: degree, multiplicative)
- Dec 27, 2026 The joint path law of r particles determines the random drift law exactly when (r + 1)α ≥ 1 — Nth Research Collective, Ian D'Ambrosio [hexagon:2612.09609] https://hexagonmath.org/2612.09609v1 (words 2/4: degree, manifold)
- Dec 27, 2026 Normal Fourier Conduction in One- and Two-Dimensional Autonomous Canonical Lattices — Kou Misaki [hexagon:2612.09599] https://hexagonmath.org/2612.09599v1 (words 2/4: degree, manifold)
- Dec 27, 2026 Riemann–Roch for Finite Seam Graphs in Synthetic Arithmetic Cohomology — Chunqing Liu, Chuyu Liu [hexagon:2612.09483] https://hexagonmath.org/2612.09483v1 (words 2/4: degree, realization)
- Dec 27, 2026 Universal optimal rate sets by changing one receiver price — David Ganz [hexagon:2612.09428] https://hexagonmath.org/2612.09428v1 (words 2/4: degree, realization)
- Dec 27, 2026 A gluing formula and six independent secondary periods in codimension four — Nuutti Kuosa [hexagon:2612.09377] https://hexagonmath.org/2612.09377v1 (words 2/4: degree, manifold)
- Dec 27, 2026 An unconditional effective twisted-class one-norm engine for third-scale integer factorization: Landau-Page matching, leading-factor genus cancellation, and applications to L_N[1/3, 8.70] and L_N[1/3, 7.25] — Artur Korb [hexagon:2612.09370] https://hexagonmath.org/2612.09370v1 (words 2/4: degree, multiplicative)
- Dec 27, 2026 The Mixed Hodge Zilber-Pink Conjecture Proven, Disproving a Published Density Test — Dave Goel [hexagon:2612.09311] https://hexagonmath.org/2612.09311v1 (words 2/4: degree, realization)
- Dec 27, 2026 Universal Groups, Simplicial Seminorms and Bounded Cohomology — Luca Blanchi [hexagon:2612.09284] https://hexagonmath.org/2612.09284v2 (words 2/4: degree, manifold)
- Dec 27, 2026 Nonvanishing of unframed rigid secondary classes of foliations — Nuutti Kuosa [hexagon:2612.09255] https://hexagonmath.org/2612.09255v1 (words 2/4: degree, manifold)
- Dec 27, 2026 Analytic test spaces and the derived Haydys--Witten quotient — Yexu Xing [hexagon:2612.09248] https://hexagonmath.org/2612.09248v2 (words 2/4: degree, realization)
- Dec 27, 2026 Global Algebraic, Height, and CM Obstructions for Finite-Field Discrete Logarithms Beyond the $n \asymp (\ln p / \ln\ln p)^2$ Threshold — Anonymous [hexagon:2612.09206] https://hexagonmath.org/2612.09206v1 (words 2/4: degree, multiplicative)
- Dec 27, 2026 Local physical returns and robust-gap mixing bounds for Pauli-positive quantum dynamics — Mark Gladden [hexagon:2612.09173] https://hexagonmath.org/2612.09173v1 (words 2/4: degree, realization)
- Dec 27, 2026 A cubic correlation threshold for Milnor's isospectral tori — Mark Gladden [hexagon:2612.09160] https://hexagonmath.org/2612.09160v1 (words 2/4: degree, manifold)
- Dec 27, 2026 Pressure and multifractal spectra for expanding maps with a common input — Mark Gladden [hexagon:2612.09153] https://hexagonmath.org/2612.09153v1 (words 2/4: degree, multiplicative)
- Dec 26, 2026 Exact Finite-Scale Bounds and 1D/2D Algebraic-Group Obstructions for Nodal and Cuspidal L_q[1/2] Elliptic-Net Algorithms — T.J. Barton [hexagon:2612.08561] https://hexagonmath.org/2612.08561v1 (words 2/4: degree, multiplicative)
- Dec 26, 2026 Threshold Secret Sharing in Lean 4: Shamir's Scheme, Lagrange Interpolation, and Information-Theoretic Perfect Secrecy — Jaden Wong [hexagon:2612.08482] https://hexagonmath.org/2612.08482v1 (words 2/4: degree, multiplicative)
- Dec 26, 2026 Pauli words at the two mixed questions in quantum cloning — Nazeeh Abdul-Hadi [hexagon:2612.08472] https://hexagonmath.org/2612.08472v1 (words 2/4: degree, realization)
- Dec 26, 2026 Beyond the Square-Root Barrier for the Sign-Rank of Explicit Paley Hadamard Matrices — Xidan Song [hexagon:2612.08466] https://hexagonmath.org/2612.08466v1 (words 2/4: degree, realization)
- Dec 26, 2026 Sparse Real Roots, Power Predicates, and Ordered Reachability — Kun He, Wenjie Jian [hexagon:2612.08440] https://hexagonmath.org/2612.08440v1 (words 2/4: degree, multiplicative)

### AI-math GitHub trackers (trureturing/open-math-agents/JSP/solved-conjectures): self-map degree sets multiplicative monoid realization manifold
- the-omega-institute/trureturing issue #35300 [OPEN] (2026-11-28): Research unit: improve the fidelity row-difference bound under bilateral transport https://github.com/the-omega-institute/trureturing/issues/35300
- 1337isnot1337/solved-conjectures issue #223 [OPEN] (2026-11-21): Paid mathematical problems with Lean permitted https://github.com/1337isnot1337/solved-conjectures/issues/223
- lefttosolve2/open-math-agents PR #182535 [OPEN] (2026-12-02): [batch] mo-502009: a Tychonoff space without a Fan-Gottesman base https://github.com/lefttosolve2/open-math-agents/pull/182535
- lefttosolve2/open-math-agents PR #226870 [CLOSED] (2026-12-08, closed:2026-12-16): reduction: dales-zelazko-conjecture.R5 https://github.com/lefttosolve2/open-math-agents/pull/226870

### Public GitHub repositories and forks for self-map degree sets multiplicative monoid realization manifold
- (no hits)

### Lean repositories including README files for self-map degree sets multiplicative monoid realization manifold
- 6/clank-lab (2026-12-28) https://github.com/6/clank-lab Proposed solutions to open problems in math, and new findings from public data.

### GitHub code and Markdown files for self-map degree sets multiplicative monoid realization manifold
- (no hits)

### arXiv: regular language condition composition closed table monoid
- (no hits)

### OpenAlex: regular language condition composition closed table monoid
- 2025 Topology and monoid representations II: Left regular bands of groups and Hsiao's monoid of ordered G-partitions — Benjamin Steinberg [doi:10.1016/j.jalgebra.2024.10.041] (cited 1; Crossref fallback)
- 2020 Unicyclic Graphs Whose Completely Regular Endomorphisms form a Monoid — Rui Gu, Hailong Hou [doi:10.3390/math8020240] (cited 4; Crossref fallback)
- 2020 Trees whose regular endomorphisms form a monoid — Rui Gu, Hailong Hou [doi:10.1016/j.disc.2019.111655] (cited 2; Crossref fallback)
- 1999 The Center of a Regular Algebraic Monoid — Yu Chen, Wenxue Huang [doi:10.1007/s002339900053] (cited 2; Crossref fallback)
- ? Table 2: List of the studied specimens with skeletal composition, sex, age class, condition and 3D acquisition details. —  [doi:10.7717/peerj.7647/table-2] (cited 0; Crossref fallback)
- 1996 Graphs with a regular endomorphism monoid — Elke Wilkeit [doi:10.1007/bf01207836] (cited 32; Crossref fallback)
- 1993 On the lattice of completely regular monoid varieties — Colleen Vachuska [doi:10.1007/bf02573564] (cited 1; Crossref fallback)
- 2013 Table of Contents —  [doi:10.2307/j.ctv36xw4s6.2] (cited 0; Crossref fallback)
- ? Table 2.8. Primary school composition by first language, special needs and disadvantaged homes —  [doi:10.1787/888933166371] (cited 0; Crossref fallback)
- ? Table 2.12.Web.2. Schools composition by first language, special needs and disadvantaged homes —  [doi:10.1787/888933042827] (cited 0; Crossref fallback)
- 2025 Finite generation of split-F-regular$\text{split-}F\text{-regular}$ monoid algebras — Rankeya Datta, Karl Schwede, Kevin Tucker [doi:10.1112/jlms.70234] (cited 0; Crossref fallback)
- 2022 A necessary and sufficient condition for the existence of simple closed geodesics on regular tetrahedra in spherical space — A. A. Borisenko [doi:10.1070/sm9576] (cited 3; Crossref fallback)
- 1975 TABLE OF CONTENTS —  [doi:10.1515/9783111349800-toc] (cited 0; Crossref fallback)
- 2017 The join of split graphs whose completely regular endomorphisms form a monoid — Hailong Hou, Yanhua Song, Rui Gu [doi:10.1515/math-2017-0071] (cited 3; Crossref fallback)

### TheoremSearch (theorem statements): regular language condition composition closed table monoid
- 2023 arXiv:2301.07589v1 Lemma 2.4 (Theorems 4.4, 4.8, 4.14 and 4.16 in \cite{Hopcrof: The family of regular language is closed under intersection, union, monoid homomorphism, and inverse monoid homomorphism. — On groups whose cogrowth series is the diagonal of a rational series (Alex Bishop) [similarity 0.65]
- 2025 arXiv:2511.05012v1 Proposition 6.1 (Myhill-Nerode theorem): A language $L$ is regular if and only if $\xi _{\mathcal{L}}(L) \in F_{\mathrm{o.f.}}$. — Normalization of a subgroup, in a topos, and of a word-congruence (Ryuya Hora) [similarity 0.65]
- 2016 arXiv:1407.6815v3 Proposition 2.11: We have\[ \mathrm{Reg}_\mathbb {M}^P(\mathcal{L}) = \mathrm{Conf}_{\mathbb {M}}^P(\mathcal{L}) = \left\{ \psi \in \mathbb {M}^P ~ \middle \arrowvert ~ y_{\psi (a)} = y_{\psi (b)} \right\} . \] — Universality theorems for linkages in homogeneous surfaces (Mickaël Kourganoff) [similarity 0.64]
- 2022 arXiv:2207.00526v1 Lemma 26 (Closure under monoidal product and factors): Let $L$ be a regular monoidal language. Then $\alpha ,\beta \in L \DOTSB \tmspace +\thickmuskip {.2777em}\DOTSB \Leftarrow \joinrel \Rightarrow \tmspace +\thickmuskip {.2777em}\alpha \otimes \beta \in L$. — Regular Monoidal Languages (Matthew Earnshaw, Paweł Sobociński) [similarity 0.64]
- 2018 arXiv:1701.06040v3 Theorem 3.8: The language $\mathcal{I}$ of irreducible compositions is regular. — Irreducible compositions of degree two polynomials over finite fields have regular structure (Andrea Ferraguti, Giacomo Micheli, Reto Schnyder) [similarity 0.63]
- 2015 arXiv:1508.06229v2 Lemma 5.2: Let $A$ and $B$ be two alphabets and $\mathcal L $ and $\mathcal M $ be regular languages over $A$. \begin {enumerate} \item [{\rm (1)}] $\mathcal L \cup \mathcal M $, $\mathcal L \cap \mathcal M $ and $\mathcal M -\mathcal L $ are regular, \item [{\rm (2)}] i — Formal conjugacy growth in acylindrically hyperbolic groups (Yago Antolín, Laura Ciobanu) [similarity 0.63]
- 2024 arXiv:2202.03791v6 Proposition: Parallel compositions of regular languages are regular. — Kleene Theorem for Higher-Dimensional Automata (Uli Fahrenberg, Christian Johansen, Georg Struth) [similarity 0.63]
- 2022 arXiv:2207.00526v1 Lemma 23 (Closure under union): Let $L$ and $L'$ be regular monoidal languages over $\Gamma $. Then $L \cup L'$ is a regular monoidal language over $\Gamma $. — Regular Monoidal Languages (Matthew Earnshaw, Paweł Sobociński) [similarity 0.62]
- 2008 arXiv:0803.4381v1 Theorem 2.1: Let $A$ and $B$ be any monoids. The product $A\Diamond B$ is regular if and only if\begin{enumerate} \item[$(i)$]$A$ and $B$ are regular, \item[$(ii)$]for every $(a, P, b)\in A\Diamond B$, either \[ P=aP_{1}b=\bigcup _{(a_{1}, b_{1})\in P_{1}}\{ (aa_{1}, b_{1} — Regularity of monoids under Schutzenberger products (Firat Ates, Ahmet Sinan Cevik) [similarity 0.62]
- 2007 arXiv:0710.3711v1 Corollary 3.3: $F_{Rat}(M)$ is a rational cone. In particular, it is closed under morphism, inverse morphism, intersection with regular languages, and (since it contains a non-empty language) union with regular languages. — Rational subsets of polycyclic monoids and valence automata (Elaine Render, Mark Kambites) [similarity 0.62]

### zbMATH Open: regular language condition composition closed table monoid
- 2006 The reactive engine for modular transducers — Huet, Gérard, Razet, Benoît. Futatsugi, Kokichi (ed.) et al., Algebra, meaning and computation. Essays dedicated to Joseph A. Goguen on the occasion  [Zbl 1132.68448, https://zbmath.org/5188833] (searched: regular language condition composition)
- 1984 Transducers and compositions of morphisms and inverse morphisms — Turakainen, Paavo. Ann. Univ. Turku., Ser. A I 186, 118-128 (1984). [Zbl 0541.68045, https://zbmath.org/3860412] (searched: regular language condition composition)
- 2012 On the solidity of general varieties of tree languages. — Steinby, Magnus. Discuss. Math., Gen. Algebra Appl. 32, 23-53 (2012). [Zbl 1306.08004, https://zbmath.org/6225649] (searched: regular language condition composition)
- 2021 On \(k\)-comma codes — Liu, Haiyan, Shum, K. P., Leng, Jing. Southeast Asian Bull. Math. 45, No. 6, 833-848 (2021). [Zbl 1513.68020, https://zbmath.org/7552098] (searched: regular language condition composition)
- 2015 Safety, liveness and run-time refinement for modular process-aware information systems with dynamic sub processes — Debois, Søren, Hildebrandt, Thomas, Slaats, Tijs. Bjørner, Nikolaj (ed.) et al., FM 2015: formal methods. 20th international symposium, Oslo, Norway, June 24--26, 2015. P [Zbl 1427.68188, https://zbmath.org/7145901] (searched: regular language condition composition)
- 2019 Some tables of right set properties in affine Weyl groups of type A — Scott, Leonard L., Zell, Ethan C.. Feldvoss, Jörg (ed.) et al., Advances in algebra. Proceedings of the southern regional algebra conference, SRAC 2017, Mo [Zbl 1472.20106, https://zbmath.org/7083550] (searched: regular language condition composition)
- 1994 Handbook of categorical algebra. 2: Categories and structures — Borceux, Francis. Encyclopedia of Mathematics and Its Applications. 51. Cambridge: Univ. Press. xvii, 443 p. (1994). [Zbl 0843.18001, https://zbmath.org/692330] (searched: regular language condition composition)
- 2022 Tangles, relative character varieties, and holonomy perturbed traceless flat moduli spaces — Cazassus, Guillem, Herald, Chris, Kirk, Paul. Baldwin, John A. (ed.) et al., Gauge theory and low-dimensional topology. Progress and interaction. Proceedings of the s [Zbl 1533.57019, https://zbmath.org/7720381] (searched: regular language condition composition)
- 2012 Foundations of algebraic specification and formal software development. — Sannella, Donald, Tarlecki, Andrzej. Monographs in Theoretical Computer Science. An EATCS Series. Berlin: Springer (ISBN 978-3-642-17335-6/hbk). xvi, 581~p.  [Zbl 1237.68129, https://zbmath.org/5824160] (searched: regular language condition composition)
- 1993 Feature logics, infinitary descriptions and grammar — Keller, Bill. CSLI Lecture Notes. 44. Stanford, CA: Stanford University, CSLI, Center for the Study of Language and Information. x, 17 [Zbl 0943.68084, https://zbmath.org/1488208] (searched: regular language condition composition)

### Zenodo: regular language condition composition closed table monoid
- Unchecked. TimeoutError: The read operation timed out

### DataCite repositories (figshare/ResearchGate/ValencyHub/all DOIs): regular language condition composition closed table monoid
- (no hits)

### Palomar registry (Lean-backed claims): regular language condition composition closed table monoid
- (no hits)

### Hexagon (hexagonmath.org, single-word search, ranked by words matched): regular language condition composition closed table monoid
- Dec 26, 2026 How Transformers Learn the Semantic Structure of Language: Compositionality and Invariants of Internal Representations — Hennadii Kutomanov [hexagon:2612.07750] https://hexagonmath.org/2612.07750v1 (words 3/4: language, condition, composition)
- Dec 28, 2026 Recovering filters from finite-index language classes — PeiFeng Zeng [hexagon:2612.09983] https://hexagonmath.org/2612.09983v1 (words 2/4: regular, language)
- Dec 27, 2026 Conditional Entropy and Actions of Sofic Groups on Hadamard Spaces — Yifeng Li [hexagon:2612.09554] https://hexagonmath.org/2612.09554v1 (words 2/4: regular, condition)
- Dec 27, 2026 Zero error, sabotage and randomized composition for read-once AND–OR formulas — Sebastian Ben Daniel [hexagon:2612.09244] https://hexagonmath.org/2612.09244v1 (words 2/4: condition, composition)
- Dec 27, 2026 Two-Axis Algebraic-Lattice LLM Compression: Differentiable Koszul Regularization and Mixed-Mode INT8-Spine x E8 Quantization — Jouni Helminen [hexagon:2612.08292] https://hexagonmath.org/2612.08292v1 (words 2/4: regular, language)
- Dec 27, 2026 Recovering a planted clique from phase-state copies: a conditional analysis of the seed measurement — Omar Shehab [hexagon:2612.07252] https://hexagonmath.org/2612.07252v1 (words 2/4: regular, condition)
- Dec 28, 2026 Comparing two-sided context filters by replacement graphs — PeiFeng Zeng [hexagon:2612.10085] https://hexagonmath.org/2612.10085v1 (words 2/4: regular, language)
- Dec 28, 2026 Real modular arcs for trinomial moments and counting in a fixed imaginary quadratic field — Santiago Pineda Montoya, Vedran Menđušić [hexagon:2612.10044] https://hexagonmath.org/2612.10044v1 (words 2/4: regular, condition)
- Dec 28, 2026 Graph Puzzles I.2-preview: Berge–Fulkerson covers of cycle permutation graphs — Nikolay Ulyanov [hexagon:2612.10000] https://hexagonmath.org/2612.10000v1 (words 2/4: regular, condition)
- Dec 28, 2026 The Asymptotic Number of Triangle Decompositions of Nearly Complete Graphs — James Kurz [hexagon:2612.09921] https://hexagonmath.org/2612.09921v2 (words 2/4: regular, condition)
- Dec 28, 2026 Limits of diagonal tensors on genus-one curves and finite generation — Axiom Math [hexagon:2612.09885] https://hexagonmath.org/2612.09885v1 (words 2/4: regular, condition)
- Dec 28, 2026 Point counts and linear statistics for determinantal subsets of Cauchy matrices — Sultan Zhanakhmetov [hexagon:2612.09856] https://hexagonmath.org/2612.09856v2 (words 2/4: regular, condition)
- Dec 28, 2026 An Exact Motion-Word Calculus for Langton's Ant: Continuation, Minimal Seeds and Parametric Decidability — T. daesaka [hexagon:2612.09852] https://hexagonmath.org/2612.09852v1 (words 2/4: regular, condition)
- Dec 28, 2026 Correlation comparisons and critical curves for disordered XY models — Yan Ru Pei [hexagon:2612.09783] https://hexagonmath.org/2612.09783v1 (words 2/4: regular, condition)
- Dec 27, 2026 Convergence and nonconvergence of the Wasserstein gradient flow of the Sinkhorn divergence — Matthew Rosenzweig [hexagon:2612.09622] https://hexagonmath.org/2612.09622v1 (words 2/4: regular, condition)
- Dec 27, 2026 Pair Superfluidity against Static Repulsion in a Difference-Density Ohmic Bath — Kou Misaki [hexagon:2612.09601] https://hexagonmath.org/2612.09601v1 (words 2/4: regular, condition)
- Dec 27, 2026 Real pencils and singularities in leaf closures on the complex projective plane — Nuutti Kuosa [hexagon:2612.09474] https://hexagonmath.org/2612.09474v1 (words 2/4: regular, condition)
- Dec 27, 2026 Finite Complexity Is Bounded by Codepth over Every Noetherian Local Ring — Toru Tanaka [hexagon:2612.09433] https://hexagonmath.org/2612.09433v1 (words 2/4: regular, composition)
- Dec 27, 2026 Uniform Explicit Lindelof Bounds on GL_n(A_K), Rank-Independent Adjoint Lower Bounds, Short-Interval Sato-Tate, Holomorphic L^4-Norms, and Gan-Gross-Prasad Periods — Minh Khoa Pham [hexagon:2612.09328] https://hexagonmath.org/2612.09328v2 (words 2/4: regular, condition)
- Dec 27, 2026 Finite cancellation for polynomial-time cardinality — David Ganz [hexagon:2612.09266] https://hexagonmath.org/2612.09266v1 (words 2/4: regular, language)
- Dec 27, 2026 Borel equidecomposition and the absorption of null sets — Wentao Li [hexagon:2612.09233] https://hexagonmath.org/2612.09233v1 (words 2/4: regular, condition)
- Dec 27, 2026 Separating triples and even-cycle decompositions of quartic graphs — Nazeeh Abdul-Hadi [hexagon:2612.08862] https://hexagonmath.org/2612.08862v2 (words 2/4: regular, condition)
- Dec 26, 2026 Wilkie's Conjecture and Semialgebraic Approximation for Period-Integral Structures and Riemann Theta Functions — Kun He, Wenjie Jian [hexagon:2612.08420] https://hexagonmath.org/2612.08420v1 (words 2/4: regular, language)
- Dec 26, 2026 Brahmagupta, Brāhmasphuṭasiddhānta (628 CE). Sanskrit text after Sudhākara Dvivedin (1902), collated with a 1497 manuscript and the 1966 edition, AI-transcribed, with an English AI translation — Floris Alderliefste [hexagon:2612.07900] https://hexagonmath.org/2612.07900v1 (words 2/4: regular, language)
- Dec 25, 2026 Formalized Context-Free Grammars: Chomsky Normal Form, Parse-Tree Size Bounds, CYK Parsing Correctness, and the Context-Free Pumping Lemma in Lean 4 — Jaden Wong [hexagon:2612.07564] https://hexagonmath.org/2612.07564v1 (words 2/4: language, condition)
- Dec 26, 2026 Richard Dedekind, Ideals, Fields and Modules: Writings 1863–1905, from the first printings. AI-transcribed original text with an AI translation into English — Floris Alderliefste [hexagon:2612.07170] https://hexagonmath.org/2612.07170v1 (words 2/4: language, composition)
- Dec 27, 2026 A Clearing Price Without a Book: Leak-free batch auctions across single and coupled markets, inside-MPC fill clamping, and shielded settlement — Ember Arlynx [hexagon:2612.06774] https://hexagonmath.org/2612.06774v1 (words 2/4: language, condition)
- Dec 26, 2026 Luigi Bianchi, Lezioni sulla teoria dei gruppi continui finiti di trasformazioni (1903), the whole book. AI-transcribed original text with an AI translation into English — Floris Alderliefste [hexagon:2612.06533] https://hexagonmath.org/2612.06533v1 (words 2/4: language, composition)
- Dec 26, 2026 Évariste Galois, Œuvres mathématiques (1897) and Manuscrits, edited by Jules Tannery (1908). AI-transcribed original text with an AI translation into English — Floris Alderliefste [hexagon:2612.06221] https://hexagonmath.org/2612.06221v1 (words 2/4: language, condition)

### AI-math GitHub trackers (trureturing/open-math-agents/JSP/solved-conjectures): regular language condition composition closed table monoid
- 1337isnot1337/solved-conjectures issue #223 [OPEN] (2026-11-21): Paid mathematical problems with Lean permitted https://github.com/1337isnot1337/solved-conjectures/issues/223
- 1337isnot1337/solved-conjectures issue #156 [OPEN] (2026-11-21): Named conjecture research https://github.com/1337isnot1337/solved-conjectures/issues/156
- 1337isnot1337/solved-conjectures issue #2026 [OPEN] (2026-12-13): Meyniel’s conjecture audit: weak bound claimed, square-root conjecture remains unproved https://github.com/1337isnot1337/solved-conjectures/issues/2026
- 1337isnot1337/solved-conjectures issue #1712 [OPEN] (2026-12-12): Bouchet’s conjecture https://github.com/1337isnot1337/solved-conjectures/issues/1712
- the-omega-institute/trureturing issue #35295 [OPEN] (2026-11-28): Research unit: AXIOM-Ω left heap invariance does not imply right heap invariance https://github.com/the-omega-institute/trureturing/issues/35295
- the-omega-institute/trureturing issue #35300 [OPEN] (2026-11-28): Research unit: improve the fidelity row-difference bound under bilateral transport https://github.com/the-omega-institute/trureturing/issues/35300
- lefttosolve2/open-math-agents PR #203028 [CLOSED] (2026-12-06, closed:2026-12-09): [batch] Wrap-up 1/4: 200 checked files https://github.com/lefttosolve2/open-math-agents/pull/203028
- the-omega-institute/trureturing issue #20336 [CLOSED] (2026-10-22, closed:2026-10-22): Research unit: prospective native Q probe with current source contracts https://github.com/the-omega-institute/trureturing/issues/20336

### Public GitHub repositories and forks for regular language condition composition closed table monoid
- (no hits)

### Lean repositories including README files for regular language condition composition closed table monoid
- dberlin/random-agent-research (2026-12-28) https://github.com/dberlin/random-agent-research Agent-generated esearch papers with Lean proofs, manuscript sources, and PDFs.

### GitHub code and Markdown files for regular language condition composition closed table monoid
- (no hits)

### Works citing 2303.11922 (Crossref keyword candidates, OpenAlex rate limited; these establish neither citation nor authorship)
- 2024 On the realisation problem for mapping degree sets — Christoforos Neofytidis, Hongbin Sun, Ye Tian [doi:10.1090/proc/16712] (cited 2; Crossref fallback)
- 2024 Finite sets containing zero are mapping degree sets — Cristina Costoya, Vicente Muñoz, Antonio Viruel [doi:10.1016/j.aim.2024.109942] (cited 1; Crossref fallback)
- 2023 Realising sets of integers as mapping degree sets — Christoforos Neofytidis, Shicheng Wang, Zhongzi Wang [doi:10.1112/blms.12813] (cited 4; Crossref fallback)
- 2026 RESTRICTION ON MINIMUM DEGREE IN THE CONTRACTIBLE SETS PROBLEM — N. A. Karol [doi:10.1007/s10958-026-08362-x] (cited 0; Crossref fallback)
- 2026 Maps between circle bundles: fiber-preserving, finiteness and realization of mapping degree sets — Christoforos Neofytidis, Hongbin Sun, Ye Tian [doi:10.1007/s00209-026-04156-8] (cited 0; Crossref fallback)
- 2026 levelSets: Ray-Based Mapping and Visualization of Level Sets (Excursion Sets) — Richard Raubertas [doi:10.32614/cran.package.levelsets] (cited 0; Crossref fallback)
- 2024 The fuzzy degree of nondensifiability and applications — G. García, G. Mora [doi:10.1016/j.fss.2024.108900] (cited 4; Crossref fallback)
- 2023 Regular Sets in Circulant Graphs with Degree 3 — Xiaomeng Wang, Yu-Xia Hao [doi:10.2139/ssrn.4503375] (cited 0; Crossref fallback)
- 2025 Review of Structured-Degree Uncertain Sets: Vector-, Matrix-, and Tensor-Valued Membership — Takaaki Fujita [doi:10.20944/preprints202512.2585.v1] (cited 0; Crossref fallback)
- 2026 Beyond Pathway Boundaries: A Degree-Aware Network Clustering Test for Gene Sets — Bryan Queme, Paul Marjoram, Huaiyu Mi [doi:10.64898/2026.05.04.722765] (cited 0; Crossref fallback)
- 2026 Modular indistinguishability: The aggregation problem — M.D.M. Bibiloni-Femenias, O. Valero [doi:10.1016/j.fss.2025.109679] (cited 1; Crossref fallback)
- 2026 Independent sets in K6-free graphs with large degree — Jeremy Lyle [doi:10.1016/j.disc.2025.114941] (cited 0; Crossref fallback)
- 2025 The Concept of Progressive Realisation —  [doi:10.5040/9781509982509.ch-002] (cited 0; Crossref fallback)
- 2023 Optimal allocation problem under uncertainty modeled by extended fuzzy intervals — Jaroslav Ramík [doi:10.1016/j.fss.2023.03.004] (cited 1; Crossref fallback)
- 2023 An answer to an open problem on convolution lattices — Zhi-qiang Liu [doi:10.1016/j.fss.2023.108631] (cited 5; Crossref fallback)
- 2025 Adjustment of Operational Parameters and Realisation of Hidden Exergetic Potential in a Gas Engine Driven Polyvalent Absorption Heat Pump System Via Thermal Sensitivity Mapping — Gábor L. Szabó, Szabolcs Józsa, Béla Bodó [doi:10.2139/ssrn.5360370] (cited 0; Crossref fallback)
- 2023 Sets of special subvarieties of bounded degree — David Urbanik [doi:10.1112/s0010437x23007029] (cited 2; Crossref fallback)
- 2023 Bankruptcy problem under uncertainty of claims and estate — Jaroslav Ramík, Milan Vlach [doi:10.1016/j.fss.2022.06.023] (cited 3; Crossref fallback)
- 2023 Applications of λ-dominance degree based rough sets in conflict problems — Noor Rehman, Abbas Ali, Peide Liu [doi:10.21203/rs.3.rs-2788324/v1] (cited 0; Crossref fallback)
- 2023 The slightly altruistic equilibrium in the one-leader-follower games with fuzzy mapping — Lang Mao, YanLong Yang [doi:10.1016/j.fss.2023.108651] (cited 1; Crossref fallback)
- 2025 Complementary degree equitable sets in graphs — L. Muthusubramanian, Raman Sundareswaran, V. Swaminathan [doi:10.5269/bspm.75317] (cited 0; Crossref fallback)
- 2024 Problem of Optimal Area Monitoring and Universal Motion Stabilisation System for its Practical Realisation — Askhat Diveev, Elena Sofronova [doi:10.1109/codit62066.2024.10708355] (cited 0; Crossref fallback)
- 2024 Separable programming problem with bipolar max-T fuzzy relation equation constraints — Ali Abbasi Molai [doi:10.1016/j.fss.2024.108944] (cited 1; Crossref fallback)
- 2023 Large Independent Sets on Random d-Regular Graphs with Fixed Degree d — Raffaele Marino, Scott Kirkpatrick [doi:10.3390/computation11100206] (cited 6; Crossref fallback)
- 2026 Grey water footprint dynamic fuzzy clustering predictive model based on normal fuzzy numbers and Riemann closeness degree — Zhili Huang, Yuehui Chen, Qinglin Li [doi:10.1016/j.fss.2026.110065] (cited 0; Crossref fallback)

### Later works of first author of 2303.11922 (Crossref keyword candidates; these establish neither authorship nor relevance)
- author: Christoforos Neofytidis (Crossref fallback), works from 2023 matching each query:
- [table of mapping degrees between closed manifolds composition] 2023 On a problem of Hopf for circle bundles over aspherical manifolds with hyperbolic fundamental groups — Christoforos Neofytidis [doi:10.2140/agt.2023.23.3205] (cited 5; Crossref fallback)
- [table of mapping degrees between closed manifolds composition] 2024 Endomorphisms of mapping tori — Christoforos Neofytidis [doi:10.1090/tran/9203] (cited 1; Crossref fallback)
- [table of mapping degrees between closed manifolds composition] 2023 Realising sets of integers as mapping degree sets — Christoforos Neofytidis, Shicheng Wang, Zhongzi Wang [doi:10.1112/blms.12813] (cited 4; Crossref fallback)
- [table of mapping degrees between closed manifolds composition] 2026 Maps between circle bundles: fiber-preserving, finiteness and realization of mapping degree sets — Christoforos Neofytidis, Hongbin Sun, Ye Tian [doi:10.1007/s00209-026-04156-8] (cited 0; Crossref fallback)
- [table of mapping degrees between closed manifolds composition] 2024 On the realisation problem for mapping degree sets — Christoforos Neofytidis, Hongbin Sun, Ye Tian [doi:10.1090/proc/16712] (cited 2; Crossref fallback)
- [table of mapping degrees between closed manifolds composition] 2024 Mapping recent wildfires in Greece and the associated built-up losses — Styliani Gkanis, Alexandros Paganias, Christoforos Pappas [doi:10.1117/12.3031800] (cited 0; Crossref fallback)
- [table of mapping degrees between closed manifolds composition] 2024 Exploring the Dynamic Relationship between the Gut Microbiome and Body Composition across the Human Lifespan: A Systematic Review — Ifigeneia Komodromou, Eleni Andreou, Angelos Vlahoyiannis [doi:10.3390/nu16050660] (cited 33; Crossref fallback)
- [table of mapping degrees between closed manifolds composition] 2026 Thermodynamics and Kinetics of Ga Surface Segregation in Cu–Ga Nanoparticles across Composition and Particle Size — Christoforos Eseroglou, Linus C. Erhard, Aleix Comas-Vives [doi:10.26434/chemrxiv.15010807/v1] (cited 0; Crossref fallback)
- [table of mapping degrees between closed manifolds composition] 2023 Mapping the Gaze of Poor and Good Readers in a Consistent Orthography — Argyro Fella, Christoforos Christoforou, Timothy C. Papadopoulos [doi:10.4018/978-1-6684-8203-2.ch012] (cited 1; Crossref fallback)
- [table of mapping degrees between closed manifolds composition] 2025 Estimating Commonsense Scene Composition on Belief Scene Graphs — Mario A.V. Saucedo, Vignesh Kottayam Viswanathan, Christoforos Kanellakis [doi:10.1109/icra55743.2025.11127920] (cited 2; Crossref fallback)
- [table of mapping degrees between closed manifolds composition] 2023 Tailoring energy barriers of Bloch-point-mediated transitions between topological spin textures — Yu Li, Yuzhe Zang, Runze Chen [doi:10.21203/rs.3.rs-2573036/v1] (cited 0; Crossref fallback)
- [table of mapping degrees between closed manifolds composition] 2025 Tribulus terrestris failed to improve exercise performance and body composition following a detraining period — Leila Ataei, Christoforos D. Giannaki, Christos Petrou [doi:10.1007/s11332-024-01309-2] (cited 2; Crossref fallback)
- [table of mapping degrees between closed manifolds composition] 2024 Tailoring energy barriers of Bloch-point-mediated transitions between topological spin textures — Yu Li, Yuzhe Zang, Runze Chen [doi:10.1103/physrevb.109.024418] (cited 7; Crossref fallback)
- [table of mapping degrees between closed manifolds composition] 2026 The interplay between cortical tracking and functional connectivity in musicians and non-musicians listening to speech and music — Noemi Bonfiglio, Christoforos Souganidis, Anastasia Klimovich-Gray [doi:10.64898/2026.10.27.762164] (cited 0; Crossref fallback)
- [table of mapping degrees between closed manifolds composition] 2023 Universality of trap-induced mobility fluctuations between 1/f noise and random telegraph noise in nanoscale FD-SOI MOSFETs — Owen Gauthier, Sébastien Haendler, Quentin Rafhay [doi:10.1063/5.0152734] (cited 6; Crossref fallback)
- [realizable sets of degrees of maps between manifolds computably enumerable] 2026 On $$\pi _1$$-injectivity of self-maps in low dimensions — Christoforos Neofytidis [doi:10.1007/s00229-026-01763-x] (cited 0; Crossref fallback)
- [realizable sets of degrees of maps between manifolds computably enumerable] 2023 On a problem of Hopf for circle bundles over aspherical manifolds with hyperbolic fundamental groups — Christoforos Neofytidis [doi:10.2140/agt.2023.23.3205] (cited 5; Crossref fallback)
- [realizable sets of degrees of maps between manifolds computably enumerable] 2026 Maps between circle bundles: fiber-preserving, finiteness and realization of mapping degree sets — Christoforos Neofytidis, Hongbin Sun, Ye Tian [doi:10.1007/s00209-026-04156-8] (cited 0; Crossref fallback)
- [realizable sets of degrees of maps between manifolds computably enumerable] 2023 Realising sets of integers as mapping degree sets — Christoforos Neofytidis, Shicheng Wang, Zhongzi Wang [doi:10.1112/blms.12813] (cited 4; Crossref fallback)
- [realizable sets of degrees of maps between manifolds computably enumerable] 2024 On the realisation problem for mapping degree sets — Christoforos Neofytidis, Hongbin Sun, Ye Tian [doi:10.1090/proc/16712] (cited 2; Crossref fallback)
- [realizable sets of degrees of maps between manifolds computably enumerable] 2023 Tailoring energy barriers of Bloch-point-mediated transitions between topological spin textures — Yu Li, Yuzhe Zang, Runze Chen [doi:10.21203/rs.3.rs-2573036/v1] (cited 0; Crossref fallback)
- [realizable sets of degrees of maps between manifolds computably enumerable] 2024 Tailoring energy barriers of Bloch-point-mediated transitions between topological spin textures — Yu Li, Yuzhe Zang, Runze Chen [doi:10.1103/physrevb.109.024418] (cited 7; Crossref fallback)
- [realizable sets of degrees of maps between manifolds computably enumerable] 2023 Universality of trap-induced mobility fluctuations between 1/f noise and random telegraph noise in nanoscale FD-SOI MOSFETs — Owen Gauthier, Sébastien Haendler, Quentin Rafhay [doi:10.1063/5.0152734] (cited 6; Crossref fallback)
- [realizable sets of degrees of maps between manifolds computably enumerable] 2026 The interplay between cortical tracking and functional connectivity in musicians and non-musicians listening to speech and music — Noemi Bonfiglio, Christoforos Souganidis, Anastasia Klimovich-Gray [doi:10.64898/2026.10.27.762164] (cited 0; Crossref fallback)
- [realizable sets of degrees of maps between manifolds computably enumerable] 2024 Green and sustainable approaches for the Friedel–Crafts reaction between aldehydes and indoles — Periklis X Kolagkis, Eirini M Galathri, Christoforos G Kokotos [doi:10.3762/bjoc.20.36] (cited 22; Crossref fallback)
- [realizable sets of degrees of maps between manifolds computably enumerable] 2025 Interactions Between Sleep and Exercise Performance — Angelos Vlahoyiannis, Gregory C. Bogdanis, Fabio Y. Nakamura [doi:10.1007/978-3-031-44270-4_14] (cited 0; Crossref fallback)
- [realizable sets of degrees of maps between manifolds computably enumerable] 2024 Exploring the Dynamic Relationship between the Gut Microbiome and Body Composition across the Human Lifespan: A Systematic Review — Ifigeneia Komodromou, Eleni Andreou, Angelos Vlahoyiannis [doi:10.3390/nu16050660] (cited 33; Crossref fallback)
- [realizable sets of degrees of maps between manifolds computably enumerable] 2025 High-Resolution Maps of Left Atrial Displacements and Strains Estimated With 3D Cine MRI Using Online Learning Neural Networks — Christoforos Galazis, Samuel Shepperd, Emma J. P. Brouwer [doi:10.1109/tmi.2025.3526364] (cited 8; Crossref fallback)
- [realizable sets of degrees of maps between manifolds computably enumerable] 2025 Machine learning-based identification of a transcriptomic blood signature discriminating between systemic autoimmunity and infection — Kleio-Maria Verrou, Nikolaos I. Vlachogiannis, Argyrios N. Theofilopoulos [doi:10.1016/j.medj.2025.100840] (cited 4; Crossref fallback)
- [realizable sets of degrees of maps between manifolds computably enumerable] 2024 Computational and Spectroscopic Studies on the Formation of Halogen‐Bonded Complexes Between Tertiary Amines and CBr <sub>4</sub> and Application in the Light‐Mediated Amino Acid Coupling — E. Alexandros Routsi, Christiana Mantzourani, Marie Rrapi [doi:10.1002/cplu.202400019] (cited 9; Crossref fallback)
- [Ganz aspherical manifold computably enumerable mapping degree set] 2023 On a problem of Hopf for circle bundles over aspherical manifolds with hyperbolic fundamental groups — Christoforos Neofytidis [doi:10.2140/agt.2023.23.3205] (cited 5; Crossref fallback)
- [Ganz aspherical manifold computably enumerable mapping degree set] 2024 Endomorphisms of mapping tori — Christoforos Neofytidis [doi:10.1090/tran/9203] (cited 1; Crossref fallback)
- [Ganz aspherical manifold computably enumerable mapping degree set] 2023 Realising sets of integers as mapping degree sets — Christoforos Neofytidis, Shicheng Wang, Zhongzi Wang [doi:10.1112/blms.12813] (cited 4; Crossref fallback)
- [Ganz aspherical manifold computably enumerable mapping degree set] 2026 Maps between circle bundles: fiber-preserving, finiteness and realization of mapping degree sets — Christoforos Neofytidis, Hongbin Sun, Ye Tian [doi:10.1007/s00209-026-04156-8] (cited 0; Crossref fallback)
- [Ganz aspherical manifold computably enumerable mapping degree set] 2024 On the realisation problem for mapping degree sets — Christoforos Neofytidis, Hongbin Sun, Ye Tian [doi:10.1090/proc/16712] (cited 2; Crossref fallback)
- [Ganz aspherical manifold computably enumerable mapping degree set] 2023 MAX CUT in Weighted Random Intersection Graphs and Discrepancy of Sparse Random Set Systems — Sotiris Nikoletseas, Christoforos Raptopoulos, Paul Spirakis [doi:10.1007/s00453-023-01121-3] (cited 0; Crossref fallback)
- [Ganz aspherical manifold computably enumerable mapping degree set] 2024 Mapping recent wildfires in Greece and the associated built-up losses — Styliani Gkanis, Alexandros Paganias, Christoforos Pappas [doi:10.1117/12.3031800] (cited 0; Crossref fallback)
- [Ganz aspherical manifold computably enumerable mapping degree set] 2023 Mapping the Gaze of Poor and Good Readers in a Consistent Orthography — Argyro Fella, Christoforos Christoforou, Timothy C. Papadopoulos [doi:10.4018/978-1-6684-8203-2.ch012] (cited 1; Crossref fallback)
- [Ganz aspherical manifold computably enumerable mapping degree set] 2023 Distributed computation of exact average degree and network size in finite time under quantized communication — Apostolos I. Rikos, Themistoklis Charalambous, Christoforos N. Hadjicostis [doi:10.1016/j.ejcon.2023.100848] (cited 5; Crossref fallback)
- [Ganz aspherical manifold computably enumerable mapping degree set] 2025 Cerebellar Micro Complex Model Using Histologic Boolean Mapping Simulates Adaptive Motor Control — Gregoris A. Orphanides, Christoforos Demosthenous, Ariadni Georgianakis [doi:10.1007/s12021-025-09730-9] (cited 0; Crossref fallback)
- [Ganz aspherical manifold computably enumerable mapping degree set] 2025 Exploring the Mediterranean: AUV High-Resolution Mapping of the Roman Wreck Offshore of Santo Stefano al Mare (Italy) — Christoforos Benetatos, Stefano Costa, Giorgio Giglio [doi:10.3390/jmse13101921] (cited 3; Crossref fallback)
- [Ganz aspherical manifold computably enumerable mapping degree set] 2025 RAFO-4 MRI: SIMULTANEOUS CARTILAGE MORPHOLOGY AND 3D T2 MAPPING WITH MACHINE LEARNING — Krithika Balaji, Michael Mendoza, Pedro M. Vicente [doi:10.1016/j.joca.2025.03.044] (cited 0; Crossref fallback)
- [self-map degree sets multiplicative monoid realization manifold] 2023 Realising sets of integers as mapping degree sets — Christoforos Neofytidis, Shicheng Wang, Zhongzi Wang [doi:10.1112/blms.12813] (cited 4; Crossref fallback)
- [self-map degree sets multiplicative monoid realization manifold] 2026 Maps between circle bundles: fiber-preserving, finiteness and realization of mapping degree sets — Christoforos Neofytidis, Hongbin Sun, Ye Tian [doi:10.1007/s00209-026-04156-8] (cited 0; Crossref fallback)
- [self-map degree sets multiplicative monoid realization manifold] 2026 On $$\pi _1$$-injectivity of self-maps in low dimensions — Christoforos Neofytidis [doi:10.1007/s00229-026-01763-x] (cited 0; Crossref fallback)
- [self-map degree sets multiplicative monoid realization manifold] 2024 On the realisation problem for mapping degree sets — Christoforos Neofytidis, Hongbin Sun, Ye Tian [doi:10.1090/proc/16712] (cited 2; Crossref fallback)
- [self-map degree sets multiplicative monoid realization manifold] 2024 A Map for Water — Christoforos Romanos [doi:10.4324/9781032706238-7] (cited 0; Crossref fallback)
- [self-map degree sets multiplicative monoid realization manifold] 2024 Self‐avoiding walks and polygons on hyperbolic graphs — Christoforos Panagiotis [doi:10.1002/jgt.23087] (cited 2; Crossref fallback)
- [self-map degree sets multiplicative monoid realization manifold] 2026 Teachers as architects of self-regulated learning: a systematic review of teacher practices for fostering self-regulated learning environments — Seda Aydan, Christoforos Mamas [doi:10.1080/10494820.2026.2759147] (cited 0; Crossref fallback)
- [self-map degree sets multiplicative monoid realization manifold] 2025 Self-regulated learning and students with disabilities: a mini review — Seda Aydan, Christoforos Mamas [doi:10.3389/feduc.2025.1600744] (cited 5; Crossref fallback)
- [self-map degree sets multiplicative monoid realization manifold] 2026 Quantitative sub-ballisticity of self-avoiding walk on the hexagonal lattice — Dmitrii Krachun, Christoforos Panagiotis [doi:10.1214/24-aop1730] (cited 0; Crossref fallback)
- [self-map degree sets multiplicative monoid realization manifold] 2024 A Road Map to the Structural Optimization of a Type-C Composite UAV — Christoforos S. Rekatsinas, Dimitris K. Dimitriou, Nikolaos A. Chrysochoidis [doi:10.3390/aerospace11030211] (cited 14; Crossref fallback)
- [self-map degree sets multiplicative monoid realization manifold] 2024 Multi-Tiered Self-Contrastive Learning for Medical Microwave Radiometry (Mwr) Breast Cancer Detection — Christoforos Galazis, Huiyi Wu, igor goryanin [doi:10.2139/ssrn.4950802] (cited 0; Crossref fallback)
- [self-map degree sets multiplicative monoid realization manifold] 2025 Breast Cancer Detection via Multi-Tiered Self-Contrastive Learning in Microwave Radiometric Imaging — Christoforos Galazis, Huiyi Wu, Igor Goryanin [doi:10.3390/diagnostics15050549] (cited 4; Crossref fallback)
- [self-map degree sets multiplicative monoid realization manifold] 2025 Self-avoiding walk is ballistic on graphs with more than one end — Florian Lehner, Christian Lindorfer, Christoforos Panagiotis [doi:10.1017/fms.2025.10131] (cited 0; Crossref fallback)
- [self-map degree sets multiplicative monoid realization manifold] 2023 Distributed computation of exact average degree and network size in finite time under quantized communication — Apostolos I. Rikos, Themistoklis Charalambous, Christoforos N. Hadjicostis [doi:10.1016/j.ejcon.2023.100848] (cited 5; Crossref fallback)
- [self-map degree sets multiplicative monoid realization manifold] 2025 Innovative Preservation of Fresh-Cut Potatoes: Synergistic Effects of Antimicrobial Edible Coatings, Ohmic Heating–Osmotic Dehydration, and MAP on Quality and Shelf Life — Alexandra Mari, Christina Drosou, Konstantina Theodora Laina [doi:10.3390/coatings15060726] (cited 3; Crossref fallback)
- [regular language condition composition closed table monoid] 2025 A Survey on Hardware Accelerators for Large Language Models — Christoforos Kachris [doi:10.3390/app15020586] (cited 60; Crossref fallback)
- [regular language condition composition closed table monoid] 2023 Language and Metaphysics — Christoforos Bouzanis [doi:10.4324/9780429201349-2] (cited 0; Crossref fallback)
- [regular language condition composition closed table monoid] 2026 Preattentive processing of plosive phonetic detail in Spanish–Basque bilinguals — Christoforos Souganidis, Antje Stoehr, Nicola Molinaro [doi:10.1080/23273798.2026.2751460] (cited 0; Crossref fallback)
- [regular language condition composition closed table monoid] 2025 Orthography and L2 Perception — Robert Cavaluzzi, Christoforos Souganidis, Antje Stoehr [doi:10.1002/9781394312375.ch11] (cited 0; Crossref fallback)
- [regular language condition composition closed table monoid] 2026 Thermodynamics and Kinetics of Ga Surface Segregation in Cu–Ga Nanoparticles across Composition and Particle Size — Christoforos Eseroglou, Linus C. Erhard, Aleix Comas-Vives [doi:10.26434/chemrxiv.15010807/v1] (cited 0; Crossref fallback)
- [regular language condition composition closed table monoid] 2024 Neurons in Large Language Models: Dead, N-gram, Positional — Elena Voita, Javier Ferrando, Christoforos Nalmpantis [doi:10.18653/v1/2024.findings-acl.75] (cited 6; Crossref fallback)
- [regular language condition composition closed table monoid] 2024 Cook2LTL: Translating Cooking Recipes to LTL Formulae using Large Language Models — Angelos Mavrogiannis, Christoforos Mavrogiannis, Yiannis Aloimonos [doi:10.1109/icra57147.2024.10611086] (cited 17; Crossref fallback)
- [regular language condition composition closed table monoid] 2026 Privacy-Aware Explainable Learner Profiling for Human-Centered Adaptive Language Learning — Ioanna Moustaka, Spyridon Doukakis, Christoforos Ntantogian [doi:10.1109/smap70822.2026.00019] (cited 0; Crossref fallback)
- [regular language condition composition closed table monoid] 2025 Estimating Commonsense Scene Composition on Belief Scene Graphs — Mario A.V. Saucedo, Vignesh Kottayam Viswanathan, Christoforos Kanellakis [doi:10.1109/icra55743.2025.11127920] (cited 2; Crossref fallback)
- [regular language condition composition closed table monoid] 2023 Opacity Enforcement in Discrete Event Systems Using Extended Insertion Functions Under Inserted Language Constraints — Xiaoyan Li, Christoforos N. Hadjicostis, Zhiwu Li [doi:10.1109/tac.2023.3239433] (cited 13; Crossref fallback)
- [regular language condition composition closed table monoid] 2025 Tribulus terrestris failed to improve exercise performance and body composition following a detraining period — Leila Ataei, Christoforos D. Giannaki, Christos Petrou [doi:10.1007/s11332-024-01309-2] (cited 2; Crossref fallback)
- [regular language condition composition closed table monoid] 2025 746 Post-transcriptional modulation of tapasin: Novel mechanisms driving immune escape, metastasis and tumor-immune cell crosstalk in melanoma — Yuan Wang, Chiara Massa, Anja Mueller [doi:10.1136/jitc-2025-sitc2025.0746] (cited 0; Crossref fallback)
- [regular language condition composition closed table monoid] 2026 Phonologically-aware Automatic Speech Recognition Evaluation of Low-Resource Languages: The Case of Basque Dialects — Christoforos Souganidis, Asier Herranz, Ibon Saratxaga [doi:10.63317/262fznwr54us] (cited 0; Crossref fallback)
- [regular language condition composition closed table monoid] 2024 Exploring the Dynamic Relationship between the Gut Microbiome and Body Composition across the Human Lifespan: A Systematic Review — Ifigeneia Komodromou, Eleni Andreou, Angelos Vlahoyiannis [doi:10.3390/nu16050660] (cited 33; Crossref fallback)
- [regular language condition composition closed table monoid] 2025 EnergiQ: A Prescriptive Large Language Model-Driven Intelligent Platform for Interpreting Appliance Energy Consumption Patterns — Christoforos Papaioannou, Ioannis Tzitzios, Alexios Papaioannou [doi:10.3390/s25164911] (cited 10; Crossref fallback)

### Works citing 2202.03159 (Crossref keyword candidates, OpenAlex rate limited; these establish neither citation nor authorship)
- 2023 L2-Betti numbers and computability of reals — Clara Löh, Matthias Uschold [doi:10.3233/com-220416] (cited 4; Crossref fallback)
- 2025 Binary Expansions of Regular Reals and Reordered Computable Numbers — Peter Hertling, Philip Janicki [doi:10.1007/978-3-031-95908-0_18] (cited 1; Crossref fallback)
- 2023 Nearly computable real numbers — Peter Hertling, Philip Janicki [doi:10.3233/com-230445] (cited 3; Crossref fallback)
- 2026 Strong Kurtz randomness and binary expansions of reordered computable numbers — Peter Hertling, Philip Janicki [doi:10.1177/22113568261510237] (cited 0; Crossref fallback)
- 2022 ℓ2-Betti Numbers —  [doi:10.1017/9781009183284.008] (cited 0; Crossref fallback)
- 2024 On Symplectically Harmonic Betti Numbers — Shanborlang Bynnud, Angom Tiken Singh [doi:10.21203/rs.3.rs-4293971/v1] (cited 0; Crossref fallback)
- 2026 Bishop’s (Up)Crossing Inequality and Lower Semicomputable Random Reals Revisited — Mikhail Andreev, Alexander Shen [doi:10.1007/978-3-032-31348-5_8] (cited 0; Crossref fallback)
- 2023 Effectively infinite classes of numberings and computable families of reals — Marat Faizrahmanov, Zlata Shchedrikova [doi:10.3233/com-230461] (cited 5; Crossref fallback)
- 2023 Using.Liouville’s function for Creating a weird numbers from Reals —  [doi:10.17762/atnaa.v7.i4.288] (cited 0; Crossref fallback)
- 2022 Rational Sequences Converging to Left-c.e. Reals of Positive Effective Hausdorff Dimension — Hiroyuki Imai, Masahiro Kumabe, Kenshi Miyabe [doi:10.1142/9789811259296_0005] (cited 1; Crossref fallback)
- 2024 Bounding Radon Numbers via Betti Numbers — Zuzana Patáková [doi:10.1093/imrn/rnae056] (cited 2; Crossref fallback)
- 2026 Sharp persistence thresholds for Betti numbers of Čech complexes — Amir Saki, Usef Faghihi [doi:10.2139/ssrn.7824942] (cited 0; Crossref fallback)
- 2026 Hyperplane Cuts and Persistent Betti Numbers of Čech Complexes — Amir Saki, Usef Faghihi [doi:10.2139/ssrn.7824238] (cited 0; Crossref fallback)
- 2023 On the complexity of algebraic numbers, and the bit-complexity of straight-line programs — Eric Allender, Nikhil Balaji, Samir Datta [doi:10.3233/com-220407] (cited 0; Crossref fallback)
- 2025 Examples of Open Manifolds with Almost Quadratic Volume Growth and Infinite Betti Numbers — Huihong Jiang [doi:10.2139/ssrn.5363810] (cited 0; Crossref fallback)
- 2026 The Frame of Reals — Bernhard Banaschewski [doi:10.1007/978-3-032-35889-9_2] (cited 0; Crossref fallback)
- 2022 Functional strong law of large numbers for Betti numbers in the tail — Takashi Owada, Zifu Wei [doi:10.1007/s10687-022-00441-x] (cited 5; Crossref fallback)
- 2026 Betti numbers of thick trees — Ralf Fröberg [doi:10.61091/um127-12] (cited 0; Crossref fallback)
- 2022 Quantum algorithm for persistent Betti numbers and topological data analysis — Ryu Hayakawa [doi:10.22331/q-2022-12-07-873] (cited 39; Crossref fallback)
- 2022 Computability, Notation, and de re Knowledge of Numbers — Stewart Shapiro, Eric Snyder, Richard Samuels [doi:10.3390/philosophies7010020] (cited 2; Crossref fallback)
- 2024 Betti splittings and multigraded Betti numbers of cover ideals of bipartite graphs — Satoshi Murai, Mitsuki Shiina [doi:10.1142/s0219498825502974] (cited 0; Crossref fallback)
- 2026 Tadaki Numbers and Speedability — Philip Janicki [doi:10.1007/978-3-032-31348-5_23] (cited 0; Crossref fallback)
- 2026 Multigraded Betti Numbers of Squarefree Monomial Ideals from Maximal, Nonattacking Rook Arrangements — Gwendolyn Flaherty [doi:10.20429/gs4.2026.027] (cited 0; Crossref fallback)
- 2022 Betti numbers under small perturbations — Luís Duarte [doi:10.1016/j.jalgebra.2021.12.004] (cited 7; Crossref fallback)
- 2024 On Signifiable Computability: Part I: Signification of Real Numbers, Sequences, and Types — Vladimir A. Kulyukin [doi:10.3390/math12182881] (cited 2; Crossref fallback)

### Later works of first author of 2202.03159 (Crossref keyword candidates; these establish neither authorship nor relevance)
- author: Clara Loeh (Crossref fallback), works from 2022 matching each query:
- [table of mapping degrees between closed manifolds composition] 2023 Associations between recent land use history and urban forest composition — Clara C. Pregitzer, Mark A. Bradford [doi:10.1016/j.ufug.2023.128134] (cited 15; Crossref fallback)
- [table of mapping degrees between closed manifolds composition] 2025 Hypercurveball algorithm for sampling hypergraphs with fixed degrees — Yanna J Kraakman, Clara Stegehuis [doi:10.1093/comnet/cnaf007] (cited 3; Crossref fallback)
- [table of mapping degrees between closed manifolds composition] 2026 Uniformly sampling random directed hypergraphs with fixed degrees — Yanna J. Kraakman, Clara Stegehuis [doi:10.1016/j.disc.2025.114961] (cited 1; Crossref fallback)
- [table of mapping degrees between closed manifolds composition] 2026 On quasi-isospectrality of potentials and Riemannian manifolds — Clara L. Aldana, Camilo Perez [doi:10.46298/cm.15976] (cited 0; Crossref fallback)
- [table of mapping degrees between closed manifolds composition] 2024 Two degrees versus two percent: How central bankers and members of the European Parliament developed a common pro-climate narrative — Elsa Clara Massoc [doi:10.1080/13501763.2024.2318473] (cited 21; Crossref fallback)
- [table of mapping degrees between closed manifolds composition] 2024 CRITICAL ENGAGEMENT WITH AI: MAPPING ETHICAL PRINCIPLES TO APPLICATIONS IN AGING — Clara Berridge [doi:10.1093/geroni/igae098.0914] (cited 0; Crossref fallback)
- [table of mapping degrees between closed manifolds composition] 2025 A Re-mapping of Womanhood and Creativity — Clara Oropeza, PhD [doi:10.4324/9781003255857] (cited 0; Crossref fallback)
- [table of mapping degrees between closed manifolds composition] 2024 Invariant manifolds of maps and vector fields with nilpotent parabolic tori — Clara Cufí-Cabré, Ernest Fontich [doi:10.1016/j.jde.2024.03.030] (cited 0; Crossref fallback)
- [table of mapping degrees between closed manifolds composition] 2022 Mapping Flooding and Inundation Dynamics Using Spaceborne GNSS-R Observations — Clara Chew, Eric Small [doi:10.5194/egusphere-egu22-974] (cited 0; Crossref fallback)
- [table of mapping degrees between closed manifolds composition] 2025 Introduction — Oropeza PhD Clara [doi:10.4324/9781003255857-1] (cited 0; Crossref fallback)
- [table of mapping degrees between closed manifolds composition] 2025 Epilogue — Oropeza PhD Clara [doi:10.4324/9781003255857-6] (cited 0; Crossref fallback)
- [table of mapping degrees between closed manifolds composition] 2024 PRACTICAL PROPOSAL TO WORK ON THE SUSTAINABLE DEVELOPMENT GOALS 3 AND 9 IN THE CALCULUS SUBJECT IN ENGINEERING DEGREES — Roger Arnau, Clara Burgos, Nuria Ortigosa [doi:10.21125/edulearn.2024.0935] (cited 0; Crossref fallback)
- [table of mapping degrees between closed manifolds composition] 2025 Seasons of My Discontent — Oropeza PhD Clara [doi:10.4324/9781003255857-5] (cited 0; Crossref fallback)
- [table of mapping degrees between closed manifolds composition] 2024 Closed-Loop Deep Brain Stimulation Via High-density Nano-based Microelectrode Array Configuration for Enhanced Targeting Precision — Clara Zhen, Christopher Hsu, Chloe Taylor [doi:10.58445/rars.1309] (cited 0; Crossref fallback)
- [table of mapping degrees between closed manifolds composition] 2022 On the simplicial volume and the Euler characteristic of (aspherical) manifolds — Clara Löh, Marco Moraschini, George Raptis [doi:10.1007/s40687-022-00341-3] (cited 8; Crossref fallback)
- [realizable sets of degrees of maps between manifolds computably enumerable] 2024 Invariant manifolds of maps and vector fields with nilpotent parabolic tori — Clara Cufí-Cabré, Ernest Fontich [doi:10.1016/j.jde.2024.03.030] (cited 0; Crossref fallback)
- [realizable sets of degrees of maps between manifolds computably enumerable] 2025 Hypercurveball algorithm for sampling hypergraphs with fixed degrees — Yanna J Kraakman, Clara Stegehuis [doi:10.1093/comnet/cnaf007] (cited 3; Crossref fallback)
- [realizable sets of degrees of maps between manifolds computably enumerable] 2026 Uniformly sampling random directed hypergraphs with fixed degrees — Yanna J. Kraakman, Clara Stegehuis [doi:10.1016/j.disc.2025.114961] (cited 1; Crossref fallback)
- [realizable sets of degrees of maps between manifolds computably enumerable] 2026 On quasi-isospectrality of potentials and Riemannian manifolds — Clara L. Aldana, Camilo Perez [doi:10.46298/cm.15976] (cited 0; Crossref fallback)
- [realizable sets of degrees of maps between manifolds computably enumerable] 2024 Visual Evidence: Images and Maps — Clara Rellensmann [doi:10.1007/978-3-031-67221-7_7] (cited 0; Crossref fallback)
- [realizable sets of degrees of maps between manifolds computably enumerable] 2024 Two degrees versus two percent: How central bankers and members of the European Parliament developed a common pro-climate narrative — Elsa Clara Massoc [doi:10.1080/13501763.2024.2318473] (cited 21; Crossref fallback)
- [realizable sets of degrees of maps between manifolds computably enumerable] 2024 PRACTICAL PROPOSAL TO WORK ON THE SUSTAINABLE DEVELOPMENT GOALS 3 AND 9 IN THE CALCULUS SUBJECT IN ENGINEERING DEGREES — Roger Arnau, Clara Burgos, Nuria Ortigosa [doi:10.21125/edulearn.2024.0935] (cited 0; Crossref fallback)
- [realizable sets of degrees of maps between manifolds computably enumerable] 2022 On the simplicial volume and the Euler characteristic of (aspherical) manifolds — Clara Löh, Marco Moraschini, George Raptis [doi:10.1007/s40687-022-00341-3] (cited 8; Crossref fallback)
- [realizable sets of degrees of maps between manifolds computably enumerable] 2023 Integrative analysis of untargeted metabolomic and transcriptomic profiles from different data sets: a yeast cell use case. — Fabrizio Mastrorocco, Clara Musicco, Sergio Giannattasio [doi:10.7490/f1000research.1119491.1] (cited 0; Crossref fallback)
- [realizable sets of degrees of maps between manifolds computably enumerable] 2023 Gender Relations and Relational Histories inLéonora Miano’s Novels Tels des astres éteints and Ces âmes chagrines — Clara Schumann [doi:10.5771/9783487423555-103] (cited 0; Crossref fallback)
- [realizable sets of degrees of maps between manifolds computably enumerable] 2025 Time-lapsed nanoscale maps of the elastic modulus of collagen during cross-linking by bimodal AFM — Clara Garcia-Sacristan, Ricardo Garcia [doi:10.1039/d5nr01313e] (cited 4; Crossref fallback)
- [realizable sets of degrees of maps between manifolds computably enumerable] 2023 Physics-Guided Neural Network for Regularization and Learning Unbalanced Data Sets: A Priori Prediction of Melt Pool Width Variation in Directed Energy Deposition — Clara Mock, Christopher Rinderspacher, Brandon McWilliams [doi:10.21236/ad1196030] (cited 0; Crossref fallback)
- [realizable sets of degrees of maps between manifolds computably enumerable] 2023 Flooding and inundation maps using interpolated CYGNSS reflectivity observations — Clara Chew, Eric Small, Hannah Huelsing [doi:10.1016/j.rse.2023.113598] (cited 65; Crossref fallback)
- [realizable sets of degrees of maps between manifolds computably enumerable] 2023 Large-scale magnetic field maps using structured kernel interpolation for Gaussian process regression — Clara Menzen, Marnix Fetter, Manon Kok [doi:10.23919/fusion52260.2023.10224210] (cited 2; Crossref fallback)
- [realizable sets of degrees of maps between manifolds computably enumerable] 2024 Monitoring Arc-Geodetic Sets of Oriented Graphs — PD Pavan, Tapas Das, Florent Foucaud [doi:10.2139/ssrn.4946602] (cited 0; Crossref fallback)
- [Ganz aspherical manifold computably enumerable mapping degree set] 2022 On the simplicial volume and the Euler characteristic of (aspherical) manifolds — Clara Löh, Marco Moraschini, George Raptis [doi:10.1007/s40687-022-00341-3] (cited 8; Crossref fallback)
- [Ganz aspherical manifold computably enumerable mapping degree set] 2024 CRITICAL ENGAGEMENT WITH AI: MAPPING ETHICAL PRINCIPLES TO APPLICATIONS IN AGING — Clara Berridge [doi:10.1093/geroni/igae098.0914] (cited 0; Crossref fallback)
- [Ganz aspherical manifold computably enumerable mapping degree set] 2025 A Re-mapping of Womanhood and Creativity — Clara Oropeza, PhD [doi:10.4324/9781003255857] (cited 0; Crossref fallback)
- [Ganz aspherical manifold computably enumerable mapping degree set] 2022 Mapping Flooding and Inundation Dynamics Using Spaceborne GNSS-R Observations — Clara Chew, Eric Small [doi:10.5194/egusphere-egu22-974] (cited 0; Crossref fallback)
- [Ganz aspherical manifold computably enumerable mapping degree set] 2026 Biobanks Set the Stage for Scaling Precision Medicine — Clara Rodríguez Fernández [doi:10.1177/27702294261446722] (cited 0; Crossref fallback)
- [Ganz aspherical manifold computably enumerable mapping degree set] 2025 Introduction — Oropeza PhD Clara [doi:10.4324/9781003255857-1] (cited 0; Crossref fallback)
- [Ganz aspherical manifold computably enumerable mapping degree set] 2025 Epilogue — Oropeza PhD Clara [doi:10.4324/9781003255857-6] (cited 0; Crossref fallback)
- [Ganz aspherical manifold computably enumerable mapping degree set] 2022 Degree distributions in AB random geometric graphs — Clara Stegehuis, Lotte Weedage [doi:10.1016/j.physa.2021.126460] (cited 6; Crossref fallback)
- [Ganz aspherical manifold computably enumerable mapping degree set] 2025 Seasons of My Discontent — Oropeza PhD Clara [doi:10.4324/9781003255857-5] (cited 0; Crossref fallback)
- [Ganz aspherical manifold computably enumerable mapping degree set] 2025 In Search of My Mother's Mythos — Oropeza PhD Clara [doi:10.4324/9781003255857-4] (cited 0; Crossref fallback)
- [Ganz aspherical manifold computably enumerable mapping degree set] 2026 Mapping a Tapestry of Emotions in “A Painful Case” — Ana Clara Birrento [doi:10.18848/2327-7912/cgp/a359] (cited 0; Crossref fallback)
- [Ganz aspherical manifold computably enumerable mapping degree set] 2022 Vinculación y transferencia tecnológica en el Centro Atómico Bariloche de la CNEA en el período 2006-2015 — Ana Clara Carro [doi:10.33255/3366/1077] (cited 0; Crossref fallback)
- [Ganz aspherical manifold computably enumerable mapping degree set] 2023 Targeting avoidant behaviors in social anxiety and agoraphobia using 360 degree immersive videos — Clara Della Libera, Krings Audrey, Quertemont Etienne [doi:10.31219/osf.io/m7w5q] (cited 0; Crossref fallback)
- [Ganz aspherical manifold computably enumerable mapping degree set] 2026 An Intelligent Value Stream Mapping Framework for Automated Current-State Analysis andFuture-State Generation — Osmano Morais, Clara  B. Vaz [doi:10.2139/ssrn.7320840] (cited 0; Crossref fallback)
- [Ganz aspherical manifold computably enumerable mapping degree set] 2025 The Individuation Path of a Mexican Woman: Fuerte y Desahogada (Strong and Undrowned) — Oropeza PhD Clara [doi:10.4324/9781003255857-3] (cited 0; Crossref fallback)
- [self-map degree sets multiplicative monoid realization manifold] 2026 Pati-Salam realization of the Nelson-Barr mechanism — Clara Murgui [doi:10.1103/9xq1-vym3] (cited 0; Crossref fallback)
- [self-map degree sets multiplicative monoid realization manifold] 2024 Self-Portrait in Scent — Clara Ursitti [doi:10.4324/9781003579540-37] (cited 0; Crossref fallback)
- [self-map degree sets multiplicative monoid realization manifold] 2023 THE DEVELOPMENT AND UTILIZATION OF IMAGE:NYC: THE INTERACTIVE MAP OF AGING — Elana Kieffer, Clara Scher [doi:10.1093/geroni/igad104.0711] (cited 1; Crossref fallback)
- [self-map degree sets multiplicative monoid realization manifold] 2022 Degree distributions in AB random geometric graphs — Clara Stegehuis, Lotte Weedage [doi:10.1016/j.physa.2021.126460] (cited 6; Crossref fallback)
- [self-map degree sets multiplicative monoid realization manifold] 2023 Humanitarian Technology Projects: An Efficient Methodology For Development And Value Realization — Clara Nensthiel Zorro, Oscar Javier Rodríguez Riveros [doi:10.1109/ghtc56179.2023.10354820] (cited 0; Crossref fallback)
- [self-map degree sets multiplicative monoid realization manifold] 2023 Integrative analysis of untargeted metabolomic and transcriptomic profiles from different data sets: a yeast cell use case. — Fabrizio Mastrorocco, Clara Musicco, Sergio Giannattasio [doi:10.7490/f1000research.1119491.1] (cited 0; Crossref fallback)
- [self-map degree sets multiplicative monoid realization manifold] 2022 Research Project: Landscapes of the Self — Ana Clara Birrento [doi:10.20935/al341] (cited 0; Crossref fallback)
- [self-map degree sets multiplicative monoid realization manifold] 2022 Investigating Students&amp;#39; Use of Online Formative Self-Assessments in Higher Education Using Learning Analytics — Clara Schumacher [doi:10.3102/ip.22.1890032] (cited 0; Crossref fallback)
- [self-map degree sets multiplicative monoid realization manifold] 2023 Targeting avoidant behaviors in social anxiety and agoraphobia using 360 degree immersive videos — Clara Della Libera, Krings Audrey, Quertemont Etienne [doi:10.31219/osf.io/m7w5q] (cited 0; Crossref fallback)
- [self-map degree sets multiplicative monoid realization manifold] 2023 Physics-Guided Neural Network for Regularization and Learning Unbalanced Data Sets: A Priori Prediction of Melt Pool Width Variation in Directed Energy Deposition — Clara Mock, Christopher Rinderspacher, Brandon McWilliams [doi:10.21236/ad1196030] (cited 0; Crossref fallback)
- [self-map degree sets multiplicative monoid realization manifold] 2026 The Dialogical Self in Psychotherapy: A Promising Path Awaiting Travelers — Clara Paz [doi:10.1080/10720537.2026.2639439] (cited 0; Crossref fallback)
- [self-map degree sets multiplicative monoid realization manifold] 2024 Monitoring Arc-Geodetic Sets of Oriented Graphs — PD Pavan, Tapas Das, Florent Foucaud [doi:10.2139/ssrn.4946602] (cited 0; Crossref fallback)
- [self-map degree sets multiplicative monoid realization manifold] 2026 An Algorithm for Monitoring Edge-Geodetic Sets in Chordal Graphs — Clara Marcille, Nacim Oijid [doi:10.1007/978-3-032-27732-9_31] (cited 0; Crossref fallback)
- [self-map degree sets multiplicative monoid realization manifold] 2025 Ensino, pesquisa e extensão: produção de modelos 3DR na licenciatura para escolas do campo — Lucas Rocha, Ana Clara Araújo Teixeira, Welson Barbosa Santos [doi:10.70860/ufnt.rbec.e19929] (cited 0; Crossref fallback)
- [self-map degree sets multiplicative monoid realization manifold] 2026 Reliability of retrospective self-report of shift work exposure in a large occupational cohort — Clara López-Velasco [doi:10.64898/2026.10.27.26366313] (cited 0; Crossref fallback)
- [regular language condition composition closed table monoid] 2026 “But I kind of suffer from impostor syndrome, teaching a language is not my L1”: targeting language ideologies among student teachers of English — Clara Molina [doi:10.1515/ijsl-2025-0128] (cited 0; Crossref fallback)
- [regular language condition composition closed table monoid] 2026 Linguistic insecurity and healing in the heritage language classroom: A critical review — Clara Burgo [doi:10.29140/mle.v6n1.103178] (cited 0; Crossref fallback)
- [regular language condition composition closed table monoid] 2024 Chapter 6 Language contact and expressives in Italian — Clara Cuonzo [doi:10.1515/9783111188348-006] (cited 0; Crossref fallback)
- [regular language condition composition closed table monoid] 2025 Swedish as a second language: Teachers’ perspectives on writing instruction for adult learners — Clara Palm [doi:10.21248/l1esll.2025.25.1.769] (cited 2; Crossref fallback)
- [regular language condition composition closed table monoid] 2026 Utilização das tecnologias da informação e comunicação na superação de barreiras para a construção do plano educacional individualizado no ensino regular — Denise Clara Schuck [doi:10.54899/rpd.v17n5-3259] (cited 0; Crossref fallback)
- [regular language condition composition closed table monoid] 2024 Linguistics in Philosophy — Ana Clara Polakof [doi:10.5040/9798216430339.ch-11] (cited 0; Crossref fallback)
- [regular language condition composition closed table monoid] 2023 Manual and nonmanual cues used for the prosodic encoding of contrastive focus in LSFB (French Belgian Sign Language) — Clara Lombart [doi:10.31009/feast.i5.09] (cited 2; Crossref fallback)
- [regular language condition composition closed table monoid] 2025 Poetry-based cloze tests as a language assessment tool for European Portuguese as a foreign language — Clara Setas, Beatriz Oliveira [doi:10.32038/ltf.2025.11.04] (cited 0; Crossref fallback)
- [regular language condition composition closed table monoid] 2025 Language Development — Clara Kassem [doi:10.4324/9781003251705-7] (cited 0; Crossref fallback)
- [regular language condition composition closed table monoid] 2024 Closed-Loop Deep Brain Stimulation Via High-density Nano-based Microelectrode Array Configuration for Enhanced Targeting Precision — Clara Zhen, Christopher Hsu, Chloe Taylor [doi:10.58445/rars.1309] (cited 0; Crossref fallback)
- [regular language condition composition closed table monoid] 2026 TokEval: A Tokenizer Analysis Suite — Clara Meister [doi:10.52202/087202-0535] (cited 0; Crossref fallback)
- [regular language condition composition closed table monoid] 2022 Prosodic marking of contrast in LSFB (French Belgian Sign Language) — Clara Lombart [doi:10.1075/bjl.00073.lom] (cited 1; Crossref fallback)
- [regular language condition composition closed table monoid] 2025 Identity and investment in English language learning — Maria Clara P. Palisuc [doi:10.4324/9781032621395-14] (cited 0; Crossref fallback)
- [regular language condition composition closed table monoid] 2022 Trajectories and individual determinants of regular cancer screening use over a long period based on data from the French E3N cohort — Clara Dugord, Carine Franc [doi:10.1016/j.socscimed.2021.114663] (cited 11; Crossref fallback)
- [regular language condition composition closed table monoid] 2022 New opportunities open by advances in table-top high-power broadband THz sources — Clara Saraceno [doi:10.1109/irmmw-thz50927.2022.9895683] (cited 0; Crossref fallback)

## Search 2: degree sets between manifolds and composition closure

Queries: ['degree sets between manifolds simultaneous composition closure', 'mapping degrees realizability prescribed directed graph manifold domination', 'self mapping degrees and simultaneous mapping degree sets monoids']. Sources: ['2303.11922', '2202.03159']. 

- achour-degree-times-domination https://github.com/FlareZ123/sniper/blob/45f5eec7cb99ce77184f13448005e822bca3db9c/results/records/achour-degree-times-domination.md
- domination-minimum-degree-threshold https://github.com/FlareZ123/sniper/blob/45f5eec7cb99ce77184f13448005e822bca3db9c/results/records/domination-minimum-degree-threshold.md
- distance-monoid-enumeration-integral-monoids https://github.com/FlareZ123/sniper/blob/45f5eec7cb99ce77184f13448005e822bca3db9c/results/records/distance-monoid-enumeration-integral-monoids.md
- bier-oriented-matroid-realizability https://github.com/FlareZ123/sniper/blob/45f5eec7cb99ce77184f13448005e822bca3db9c/results/records/bier-oriented-matroid-realizability.md
- li-fixed-length-composition-unimodality https://github.com/FlareZ123/sniper/blob/45f5eec7cb99ce77184f13448005e822bca3db9c/results/records/li-fixed-length-composition-unimodality.md
- closure-trigger-bound https://github.com/richcfno1/formal-math-studies/tree/f88d749a6754ec10e43659032d5742228e6a3619/studies/closure-trigger-bound
- composition-maximum-log-concavity https://github.com/richcfno1/formal-math-studies/tree/f88d749a6754ec10e43659032d5742228e6a3619/studies/composition-maximum-log-concavity
- directed-fusion-defect https://github.com/richcfno1/formal-math-studies/tree/f88d749a6754ec10e43659032d5742228e6a3619/studies/directed-fusion-defect
- A limiting law for common descendants in the uniform random directed acyclic graph https://github.com/DannyExperiments/common-descendants-random-dag
- A simultaneous adapted Ray–Knight coupling https://github.com/DannyExperiments/simultaneous-ray-knight-coupling
- A torsion sieve for elliptic curves with a prescribed point count https://github.com/DannyExperiments/prescribed-elliptic-curve-point-count
- Failure of cone closure for left tensor-nilpotence https://github.com/DannyExperiments/left-tensor-nilpotence-cone
- Ultra log-concavity of domination counts of powers of paths and cycles https://github.com/DannyExperiments/domination-powers-ultra-log-concave


### Offline index of pinned theorem repositories
- (no hits)

### GitHub result index (FlareZ123/sniper)
- achour-degree-times-domination https://github.com/FlareZ123/sniper/blob/45f5eec7cb99ce77184f13448005e822bca3db9c/results/records/achour-degree-times-domination.md
- domination-minimum-degree-threshold https://github.com/FlareZ123/sniper/blob/45f5eec7cb99ce77184f13448005e822bca3db9c/results/records/domination-minimum-degree-threshold.md
- distance-monoid-enumeration-integral-monoids https://github.com/FlareZ123/sniper/blob/45f5eec7cb99ce77184f13448005e822bca3db9c/results/records/distance-monoid-enumeration-integral-monoids.md
- bier-oriented-matroid-realizability https://github.com/FlareZ123/sniper/blob/45f5eec7cb99ce77184f13448005e822bca3db9c/results/records/bier-oriented-matroid-realizability.md
- li-fixed-length-composition-unimodality https://github.com/FlareZ123/sniper/blob/45f5eec7cb99ce77184f13448005e822bca3db9c/results/records/li-fixed-length-composition-unimodality.md

### GitHub result index (richcfno1/formal-math-studies)
- closure-trigger-bound https://github.com/richcfno1/formal-math-studies/tree/f88d749a6754ec10e43659032d5742228e6a3619/studies/closure-trigger-bound
- composition-maximum-log-concavity https://github.com/richcfno1/formal-math-studies/tree/f88d749a6754ec10e43659032d5742228e6a3619/studies/composition-maximum-log-concavity
- directed-fusion-defect https://github.com/richcfno1/formal-math-studies/tree/f88d749a6754ec10e43659032d5742228e6a3619/studies/directed-fusion-defect

### GitHub result index (DannyExperiments/Resolved-Open-Problems)
- A limiting law for common descendants in the uniform random directed acyclic graph https://github.com/DannyExperiments/common-descendants-random-dag
- A simultaneous adapted Ray–Knight coupling https://github.com/DannyExperiments/simultaneous-ray-knight-coupling
- A torsion sieve for elliptic curves with a prescribed point count https://github.com/DannyExperiments/prescribed-elliptic-curve-point-count
- Failure of cone closure for left tensor-nilpotence https://github.com/DannyExperiments/left-tensor-nilpotence-cone
- Ultra log-concavity of domination counts of powers of paths and cycles https://github.com/DannyExperiments/domination-powers-ultra-log-concave

### arXiv: degree sets between manifolds simultaneous composition closure
- (no hits)

### OpenAlex: degree sets between manifolds simultaneous composition closure
- 1993 Degree of mapping of manifolds based on that of Euclidean open sets — Masaya Yamaguti, Louis Nirenberg, Sigeru Mizohata [doi:10.1007/978-4-431-68222-6_34] (cited 0; Crossref fallback)
- 2026 ANALYSIS OF RELATIONSHIPS BETWEEN TRAINING SAMPLE OBJECTS ON MANIFOLDS OF LATENT FEATURE SETS —  [doi:10.65164/43sjv566] (cited 0; Crossref fallback)
- 2011 Finiteness of mapping degree sets for 3-manifolds — Pierre Derbez, Hong Bin Sun, Shi Cheng Wang [doi:10.1007/s10114-011-0416-x] (cited 10; Crossref fallback)
- 2000 Sequences of degree-one maps between geometric 3-manifolds — Teruhiko Soma [doi:10.1007/s002080050352] (cited 10; Crossref fallback)
- ? Mappings of Non-zero Degree between 3-manifolds: a New Obstruction — Dale Rolfsen [doi:10.1007/978-1-4020-2772-7_10] (cited 2; Crossref fallback)
- 1998 The degree of maps between certain 6-manifolds — Hans-Joachim Baues [doi:10.1023/a:1000203804884] (cited 5; Crossref fallback)
- 2013 On the relation between fuzzy closing morphological operators, fuzzy consequence operators induced by fuzzy preorders and fuzzy closure and co-closure systems — Jorge Elorza, Ramón Fuentes-González, Jean Bragard [doi:10.1016/j.fss.2012.08.010] (cited 13; Crossref fallback)
- 2018 Galois connections between sets of paths and closure operators in simple graphs — Josef Šlapal [doi:10.1515/math-2018-0128] (cited 2; Crossref fallback)
- 2020 Finiteness of nonzero degree maps between 3‐manifolds — Yi Liu [doi:10.1112/topo.12125] (cited 2; Crossref fallback)
- 2018 Simultaneous Determination of Distance Between Sets by Multivalued Kannan Type Coupling —  [doi:10.28924/2291-8639-16-2018-712] (cited 0; Crossref fallback)
- 1991 The existence of maps of nonzero degree between aspherical 3-manifolds — Shicheng Wang [doi:10.1007/bf02571516] (cited 16; Crossref fallback)
- 2026 Composition as a fuzzy conjunction between indexes of inclusion — Nicolás Madrid, Manuel Ojeda-Aciego [doi:10.1016/j.fss.2025.109685] (cited 0; Crossref fallback)
- 1992 Degree One Maps Between Geometric 3-Manifolds — Yongwu Rong [doi:10.2307/2154039] (cited 12; Crossref fallback)
- 1975 Monotone mappings and degree one mappings between PL manifolds — Alden H. Wright [doi:10.1007/bfb0066139] (cited 1; Crossref fallback)
- 1997 θ-Closure and δ-closure operators on fuzzy bitopological spaces — S. Sampath Kumar [doi:10.1016/s0165-0114(96)00014-0] (cited 3; Crossref fallback)

### TheoremSearch (theorem statements): degree sets between manifolds simultaneous composition closure
- 2013 arXiv:1307.0200v1 Lemma 6.4: ~ We have $\operatorname{\mathtt{h}}^{(N+i)}(\overline{X}\times \overline{X})\circ \operatorname{\mathtt{h}}^{(N+j)}(\overline{X}\times \overline{X})\subseteq \operatorname{\mathtt{h}}^{(N+i+j)}(\overline{X}\times \overline{X})$. — Motives and oriented cohomology of a linear algebraic group (Alexander Neshitov) [similarity 0.69]
- 2024 arXiv:2301.13719v5 Corollary 3.4: Let $M_i, N_i, \, i=1, \ldots , r$, be oriented closed connected $n$-manifolds such that $\pi _{n-1}(N_i)=0$, $i=1,\ldots , r$, and $D(M_i,N_j)=\{ 0\} $, for $i\neq j$. Then\[ D(M_1 \# \cdots \# M_r, N_1 \# \cdots \# N_r )= \bigcap _{i=1}^r D(M_i,N_i). \] — Finite sets containing zero are mapping degree sets (Cristina Costoya, Vicente Muñoz, Antonio Viruel) [similarity 0.68]
- 2024 arXiv:2301.13719v5 Proposition 3.3: Let $M_1,M_2$ and $N_1,N_2$ be oriented closed $n$-manifolds verifying that $\pi _{n-1}(N_j)=0$, $j=1,2$, and $D(M_i,N_j)=\{ 0\} $, for $i\neq j$. Then\[ D(M_1\# M_2,N_1\# N_2)= D(M_1,N_1) \cap D(M_2,N_2). \] — Finite sets containing zero are mapping degree sets (Cristina Costoya, Vicente Muñoz, Antonio Viruel) [similarity 0.68]
- 2025 arXiv:2505.02386v1 Proposition 2: Let $K, L$, and $M$ be triangulated closed orientable $n$-manifolds. If $f: K \rightarrow L$ and $g: L \rightarrow M$ are simplicial maps with degrees $d$ and $d'$, respectively, then the degree of the composite map $g \circ f$ is $d'\cdot d$. — Minimal Simplicial Degree $d$ Maps from Genus $g$ Surfaces to the Torus (Biplab Basak, Ayushi Trivedi) [similarity 0.66]
- 2024 arXiv:2409.00907v1 Proposition 2: Let $K, L$, and $M$ be triangulated closed orientable $n$-manifolds. If $f: K \rightarrow L$ and $g: L \rightarrow M$ are simplicial maps with degrees $d$ and $d'$, respectively, then the degree of the composite map $g \circ f$ is $d'\cdot d$. — Simplicial degree $d$ self-maps on $n$-spheres (Biplab Basak, Raju Kumar Gupta, Ayushi Trivedi) [similarity 0.66]
- 2024 arXiv:2301.13719v5 Lemma 3.2: Let $M$ and $N_1, N_2$ be oriented closed manifolds of the same dimension. Then\[ D(M,N_1\# N_2)\subseteq D(M,N_1)\cap D(M,N_2). \] — Finite sets containing zero are mapping degree sets (Cristina Costoya, Vicente Muñoz, Antonio Viruel) [similarity 0.65]
- 2016 arXiv:1610.05979v1 Proposition 4.9: Notations as above, we have\[ \deg (\alpha _1 C_\v \alpha _2) = \deg (\alpha _1|_{I_1}) \deg (\alpha _2|_{I_2}). \] — The combinatorial Chow ring of products of graphs (Omid Amini) [similarity 0.65]
- 2016 arXiv:1609.06637v1 Proposition 1.6: Let $M, N, P$ be oriented connected closed manifolds of the same dimension $n$.\vskip5.690551181102362pt(1) Let $f : M \longrightarrow N$ and $g : N \longrightarrow P$ be continuous maps. Then $ \deg (g \circ f) = \deg (f) \deg (g) . $\vskip5.690551181102362pt — Brouwer degree, domination of manifolds, and groups presentable by products (Pierre de la Harpe) [similarity 0.64]
- 2014 arXiv:1409.6702v1 Lemma 2.5: We have the following equality of sets\begin{align*} \overline{\mathrm{X}_1 \circ \mathrm{X}_2} & = \overline{\overline{\mathrm{X}}_1 \circ \mathrm{X}_2} = \overline{\mathrm{X}_1 \circ \overline{\mathrm{X}}_2} = \overline{\overline{\mathrm{X}}_1 \circ \overlin — Enumeration of curves with two singular points (Somnath Basu, Ritwik Mukherjee) [similarity 0.64]
- 2018 arXiv:1808.09662v1 Proposition 3.1: For composable foams $U$ and $V$,\[ \deg (UV) = \deg (U) + \deg (V). \] — Foam evaluation and Kronheimer--Mrowka theories (Mikhail Khovanov, Louis-Hadrien Robert) [similarity 0.64]

### zbMATH Open: degree sets between manifolds simultaneous composition closure
- (no hits)

### Zenodo: degree sets between manifolds simultaneous composition closure
- 2026 Nonzero-degree maps from flag fibers in generalized Dold manifolds — Lupini, Martino [doi:10.5281/zenodo.25150700]
- 1998 Patterns of macroparasite aggregation in wildlife host populations — Shaw, D. J.; Grenfell, B. T.; Dobson, A. P. [doi:10.1017/s0031182098003448]
- 2026 Effective Unlikely Intersections for K3 Surfaces, Hyperkähler Manifolds, and Cubic Fourfolds — Goel, Dave [doi:10.5281/zenodo.25084477]
- 2019 kisonecat/find-degree: clean version — Jim Fowler [doi:10.5281/zenodo.3227636]
- 2023 THE NEED OF INTERPRETATION IN MASS MEDIA DISCOURCE — Ergasheva Arofat [doi:10.5281/zenodo.7815276]
- 2026 Local Reconstruction and Sharp Detection Degrees for Implications over Finite Fields — Li, Yangcheng [doi:10.5281/zenodo.25687962]
- 2026 Energy Integration Complexity and Structural Coupling to a Fundamental Consciousness Field — Dhaliwal, Sandeep Singh [doi:10.13140/RG.2.2.15130.50885]
- 2026 A degree-one map that increases Heegaard genus — Seamons, John [doi:10.5281/zenodo.24883052]
- 2026 Outer vertex-isoperimetry of regular plane tessellations — Shmalo, Yitzchak [doi:10.13140/rg.2.2.25262.88643]
- 2023 Code for 'Simultaneous embedding of multiple attractor manifolds in a recurrent neural network using constrained gradient optimization' — Agmon, Haggai [doi:10.5281/zenodo.10016180]
- 1986 Effects of climate, dump closure, and other factors on Yellowstone grizzly bear litter size — Stringham, SF [doi:10.2307/3872803]
- 2025 Figure 4 from: Harimurti S, Amalia PN, Sukamdi DP, Widada H, Nurul Makiyah SN, Kesetyaningsih TW, Ghozali MT, Susanti H (2025) Optimization of sago starch and sodium alginate crosslink, including calcium chloride as a capsule alternative using the simplex lattice design. Pharmacia 72: 1-11. https://doi.org/10.3897/pharmacia.72.e138843 — Harimurti, Sabtanti; Amalia, Putri Nur; Sukamdi, Dyani Primasari [doi:10.3897/pharmacia.72.e138843.figure4]
- 2018 The role of urban forest patches in maintaining isopod diversity (Oniscidea) — Hornung, Elisabeth; Kásler, Andrea; Tóth, Zsolt [doi:10.3897/zookeys.801.22829]
- 2025 Coherence and Objectivity: A Dialogue Between the Coherence Field and the Theory of Objectivity — Hensgen, Allison [doi:10.5281/zenodo.17903885]
- 2019 Data from: Assembling the forest herb community after abandonment from agriculture: long-term successional dynamics differ with land-use history — Holmes, Marion A.; Matlack, Glenn R. [doi:10.5061/dryad.t7s3cr8]
- 2026 Minimal Determining Support under Full Mixing Closure (KA Constitutional Revision Notes IV) — Karimov Hikmat [doi:10.5281/zenodo.21601097]
- 2015 Species undersampling in tropical bat surveys: effects on emerging biodiversity patterns — Meyer, Christoph F. J.; Aguiar, Ludmilla M. S.; Aguirre, Luis F. [doi:10.5281/zenodo.13442560]
- 2025 The Coherence Field: A Generative Model for Coherence-Driven Physical Law — Hensgen, Allison [doi:10.5281/zenodo.18560546]
- 2023 Path-connectedness and topological closure of some sets related to the non-compact Stiefel manifold — El Idrissi, Nizar; Kabbaj, Samir; Moalige, Brahim [doi:10.22199/issn.0717-6279-4818]
- 2025 Magnetic field closure as a topological constraint on universe geometry and boundary conditions — Ovando, Roberto B. B. [doi:10.5281/zenodo.16738841]

### DataCite repositories (figshare/ResearchGate/ValencyHub/all DOIs): degree sets between manifolds simultaneous composition closure
- (no hits)

### Palomar registry (Lean-backed claims): degree sets between manifolds simultaneous composition closure
- (no hits)

### Hexagon (hexagonmath.org, single-word search, ranked by words matched): degree sets between manifolds simultaneous composition closure
- Dec 27, 2026 Real algebraic closure and universality of fractional graph ranks — David Ganz [hexagon:2612.09426] https://hexagonmath.org/2612.09426v1 (words 2/4: simultaneous, closure)
- Dec 27, 2026 Zero error, sabotage and randomized composition for read-once AND–OR formulas — Sebastian Ben Daniel [hexagon:2612.09244] https://hexagonmath.org/2612.09244v1 (words 2/4: simultaneous, composition)
- Dec 26, 2026 Absolute-Sum Closure of Diagonals with Finite Joint Spectrum — requirebuzz [hexagon:2612.08690] https://hexagonmath.org/2612.08690v1 (words 2/4: simultaneous, closure)
- Dec 26, 2026 The boundary of the convex core of anti-de Sitter spacetimes with particles and of quasi-Fuchsian manifolds — Tejasvi Singh Tomar [hexagon:2612.08026] https://hexagonmath.org/2612.08026v1 (words 2/4: manifolds, composition)
- Dec 28, 2026 Modal Mu-Calculus, Bekic's Lemma, and Finite Fixed-Point Iteration in Lean 4: Denotational Semantics, Duality, Convergence, and Bisimulation Invariance — Jaden Wong [hexagon:2612.09891] https://hexagonmath.org/2612.09891v1 (words 2/4: simultaneous, closure)
- Dec 28, 2026 Pure Hadamard states and the observability of spatial topology — Sai Vemprala [hexagon:2612.09744] https://hexagonmath.org/2612.09744v1 (words 2/4: manifolds, simultaneous)
- Dec 27, 2026 How Many Auxiliary Predicates Do Horn Proofs Need? — Yangcheng Li [hexagon:2612.09339] https://hexagonmath.org/2612.09339v1 (words 2/4: simultaneous, closure)
- Dec 27, 2026 Decomposition and the Cost of Bounded-Width Horn Proofs — Yangcheng Li [hexagon:2612.09331] https://hexagonmath.org/2612.09331v1 (words 2/4: simultaneous, closure)
- Dec 27, 2026 Signed Integer Marginals and Point Separation in Finite Subdirect Products — Yangcheng Li [hexagon:2612.09296] https://hexagonmath.org/2612.09296v1 (words 2/4: simultaneous, closure)
- Dec 27, 2026 Universal Groups, Simplicial Seminorms and Bounded Cohomology — Luca Blanchi [hexagon:2612.09284] https://hexagonmath.org/2612.09284v2 (words 2/4: manifolds, simultaneous)
- Dec 26, 2026 Lieb–Schultz–Mattis Constraints Beyond Ground States and Low-Temperature Thermodynamics of Two-Dimensional Bose Metals — Kou Misaki [hexagon:2612.08659] https://hexagonmath.org/2612.08659v1 (words 2/4: manifolds, simultaneous)
- Dec 26, 2026 Local and Global C^0-Inextendibility of Inhomogeneous Asymptotically Kasner-Like and Fournodavlos--Luk Spacetimes — Toru Tanaka [hexagon:2612.08052] https://hexagonmath.org/2612.08052v1 (words 2/4: manifolds, simultaneous)
- Dec 27, 2026 Explicit Root-Defect Ideals for Unrestricted Border Arithmetic Circuits, Log-Free Schatten-Moment and Character-Correlation Bounds, and Effective N^{1/6}-Regime Threshold-Circuit Lower Bounds on Prime-Order Elliptic Curves — T.J. Barton [hexagon:2612.07414] https://hexagonmath.org/2612.07414v1 (words 2/4: composition, closure)

### AI-math GitHub trackers (trureturing/open-math-agents/JSP/solved-conjectures): degree sets between manifolds simultaneous composition closure
- (no hits)

### Public GitHub repositories and forks for degree sets between manifolds simultaneous composition closure
- (no hits)

### Lean repositories including README files for degree sets between manifolds simultaneous composition closure
- rhovision-org/quantum-logical-framework (2026-12-27) https://github.com/rhovision-org/quantum-logical-framework quantum genesis constructive possibilist quantum logical synthesis
- scottnarmstrong/KAM-dev (2026-12-26) https://github.com/scottnarmstrong/KAM-dev Lean 4 + Mathlib formalization of the positive-measure KAM theorem (campaign HQ)
- exiard-creator/CRP-CRD (2026-12-28) https://github.com/exiard-creator/CRP-CRD 
- JoseBrox/Knot-moves-formalization (2026-12-14) https://github.com/JoseBrox/Knot-moves-formalization 
- luiscnoguera/Topology-Open-Problems (2026-12-15) https://github.com/luiscnoguera/Topology-Open-Problems Research on open problems in topology through mathematical redefinitions, structural equivalences, counterexamples, and formal proofs verified in Lean 4.
- VictorLiwentao/math (2026-12-26) https://github.com/VictorLiwentao/math 
- xiyin137/PhysicsLogic (2026-10-26) https://github.com/xiyin137/PhysicsLogic 
- simon-dedeo/collatz-program (2026-08-04) https://github.com/simon-dedeo/collatz-program 
- Masa202611/hodge_conjecture_lean (2026-12-26) https://github.com/Masa202611/hodge_conjecture_lean Formalizing Hodge Theory, Structural Reductions, Obstruction Witnesses, and Mathlib4 PR Bridges in Lean 4
- SiriRangsanTech/quantum-logical-framework (2026-09-01) https://github.com/SiriRangsanTech/quantum-logical-framework quantum genesis constructive possibilist quantum logical synthesis
- drakestapleton/omega-principia (2026-12-22) https://github.com/drakestapleton/omega-principia Omega Principia — Pure-Omega Proof-Carrying Mathematical Discovery & Silicon Collider Engine
- synth-laboratories/rl (2026-12-28) https://github.com/synth-laboratories/rl FrontierRL · Reinforcement learning questions, published solutions and source records
- xiaodaonaoyangyang-prog/Li-Zhong-QC-formalization (2026-11-01) https://github.com/xiaodaonaoyangyang-prog/Li-Zhong-QC-formalization 对李忠老师的书:"拟共形映射与Teichmuller空间"的形式化.
- tristan-f-r/mathlib4-tactics (2025-01-09) https://github.com/tristan-f-r/mathlib4-tactics autogenerated tactics list for mathlib4
- 813ram/XiYinPhysLgc (2026-10-26) https://github.com/813ram/XiYinPhysLgc Copy of Xi Yin's Physics Logic, Nov 11.
- aravindkarthigeyan/KAM-dev (2026-10-28) https://github.com/aravindkarthigeyan/KAM-dev Lean 4 + Mathlib formalization of the positive-measure KAM theorem (campaign HQ)
- meta-introspector/KAM-dev (2026-11-04) https://github.com/meta-introspector/KAM-dev Lean 4 + Mathlib formalization of the positive-measure KAM theorem (campaign HQ)

### GitHub code and Markdown files for degree sets between manifolds simultaneous composition closure
- (no hits)

### arXiv: mapping degrees realizability prescribed directed graph manifold domination
- (no hits)

### OpenAlex: mapping degrees realizability prescribed directed graph manifold domination
- 1997 THE REALIZABILITY OF DIRECTED GRAPHS WITH PRESCRIBED DEGREES —  [doi:10.1142/9789812831743_0006] (cited 0; Crossref fallback)
- 1971 The Realizability of Directed Graphs with Prescribed Degrees —  [doi:10.1016/b978-0-7204-2362-4.50011-9] (cited 0; Crossref fallback)
- 1980 Realizability of <i>p</i>‐point graphs with prescribed minimum degree, maximum degree, and line connectivity — F. T. Boesch, C. L. Suffel [doi:10.1002/jgt.3190040404] (cited 8; Crossref fallback)
- 1997 Constructing a bipartite graph of maximum connectivity with prescribed degrees — Takao Asano [doi:10.1002/(sici)1097-0037(199707)29:4<245::aid-net7>3.0.co;2-f] (cited 0; Crossref fallback)
- 1997 Constructing a bipartite graph of maximum connectivity with prescribed degrees — Takao Asano [doi:10.1002/(sici)1097-0037(199707)29:4<245::aid-net7>3.3.co;2-h] (cited 0; Crossref fallback)
- 2017 Twin minus total domination numbers in directed graphs — Maryam Atapour, Nasrin Dehgardi [doi:10.7151/dmgt.1983] (cited 1; Crossref fallback)
- 2013 On domination of Cartesian product of directed cycles: Results for certain equivalence classes of lengths — M. Mollard [doi:10.7151/dmgt.1668] (cited 8; Crossref fallback)
- 1976 Construction of a Maximally Edge‐Connected Graph with Prescribed Degrees — D. L. Wang [doi:10.1002/sapm197655187] (cited 12; Crossref fallback)
- 1975 Graphs with Degrees from Prescribed Intervals — Michael Koren [doi:10.21236/ada005418] (cited 0; Crossref fallback)
- 2026 Domination, total domination, and component domination — Teresa Haynes, Michael A. Henning [doi:10.7151/dmgt.2641] (cited 0; Crossref fallback)
- 2026 Realizability in Proper Total Domination in Graphs — Gary Chartrand, Ebrahim Salehi, Ping Zhang [doi:10.47443/dml.2026.029] (cited 0; Crossref fallback)
- ? Variational methods for problems with prescribed degrees boundary conditions — Rémy Rodiac [doi:10.70675/a2547d04zeec1z49a6z9fe7zf8adf417f4a9] (cited 0; Crossref fallback)
- 2022 On subgraphs with degrees of prescribed residues in the random graph — Asaf Ferber, Liam Hardiman, Michael Krivelevich [doi:10.1002/rsa.21137] (cited 2; Crossref fallback)
- 2012 Total domination versus paired domination — Oliver Schaudt [doi:10.7151/dmgt.1614] (cited 4; Crossref fallback)
- 2020 The Slater and sub-k-domination number of a graph with applications to domination and k-domination — David Amos, John Asplund, Boris Brimkov [doi:10.7151/dmgt.2134] (cited 1; Crossref fallback)

### TheoremSearch (theorem statements): mapping degrees realizability prescribed directed graph manifold domination
- 2017 arXiv:1608.05729v2 Theorem 2 (Ore): Let $(m_o,m_i)$ be a degree-specification meeting \eqref{(gamma)}. \medskip\noindent {\bf (A)} There always exists a digraph realizing $(m_o,m_i)$.\medskip \noindent {\bf (B)} There is a loopless digraph realizing $(m_o,m_i)$ if and only if\begin{equation} \hb — Supermodularity in Unweighted Graph Opitimization III: Highly-connected Digraphs (Kristóf Bérczi, András Frank) [similarity 0.62]
- 2020 arXiv:2007.13132v3 Proposition 1.2 (\cite{Vol}): Let $D$ be a digraph of order $n$. Then $\gamma _I(D) \leq n$ and $\gamma _I(D) = n$ if and only if $\Delta ^+(D), \Delta ^-(D) \leq 1$. — The Italian domination numbers of some products of directed cycles (Kijung Kim) [similarity 0.60]
- 2024 arXiv:2304.09320v3 Lemma 3.2: Let $G$ be a graph of maximum degree $\Delta \geq 2$ with degeneracy $d \leq \Delta -1$. If $T$ is a $(\Delta -1, \Delta )$-comprehensive tournament, then $G$ has an oriented homomorphism to $T$. — Oriented Colouring Graphs of Bounded Degree and Degeneracy (Alexander Clow, Ladislav Stacho) [similarity 0.60]
- 2019 arXiv:1702.00646v3 Theorem 2: Let $T$ be an orientation of $K_8$. If there exists $v\in V(T)$ such that $ id (v) = 2$ or $od (v) = 2$, then $\gamma ^{*}(T)\leq 4$. — Twin domination number of Tournaments (Dorota Osula, Rita Zuazua) [similarity 0.60]
- 2019 arXiv:1702.00646v3 Theorem 3: Let $T$ be an orientation of $K_8$. If there exists $v\in V(T)$ such that $ id (v) = 1$ or $od (v) = 1$, then $\gamma ^{*}(T)\leq 4$. — Twin domination number of Tournaments (Dorota Osula, Rita Zuazua) [similarity 0.60]
- 2024 arXiv:2304.09320v3 Lemma 3.6: Let $G$ be a graph of maximum degree $\Delta $ and degeneracy $d$. If $T$ is a $(d, d\Delta )$-comprehensive tournament, then $G$ has an oriented homomorphism to $T$. — Oriented Colouring Graphs of Bounded Degree and Degeneracy (Alexander Clow, Ladislav Stacho) [similarity 0.60]
- 2015 arXiv:1503.04048v1 Corollary 3.19: Let $D$ be a digraph with $\delta ^0> 0,$ then $\gamma _{os}(D)\leq \lfloor \frac{2n}3\rfloor .$ — Secure Domination in Digraphs (Martin Manrique, Karam Ebadi, Morteza Ebrahimi) [similarity 0.60]
- 2012 arXiv:1010.5552v2 Theorem 3.7: If a pinned graph $\widetilde{G} = (I,P;E)$ satisfies the Necessary pinned $d$-counts for some $d$, then it has a $d$-directed orientation with all inner vertices of out-degree $d$ and inner vertices of out-degree $0$. — Directed Graphs, Decompositions, and Spatial Linkages (Offer Shai, Adnan Sljoka, Walter Whiteley) [similarity 0.59]
- 2015 arXiv:1503.04048v1 Proposition 3.3: Let $G$ be a simple graph. Then there exists an orientation $D$ of $G$ such that $\gamma _{s}(G)=\gamma _{os}(D).$ — Secure Domination in Digraphs (Martin Manrique, Karam Ebadi, Morteza Ebrahimi) [similarity 0.59]
- 2014 arXiv:1403.7272v1 Lemma 2 (Hakimi): Let $H=(V,F)$ be an undirected graph and $m(v)$ be a non-negative integer for every $v \in V$. Then, $H$ has an orientation such that $\rho (v) = m(v)$ for all $v$ if and only if\begin{equation} |F|=\sum _{v \in V}m(v) \qquad \text{ and } \qquad |F(X)| \leq \s — Extended Formulations for Sparsity Matroids (Satoru Iwata, Naoyuki Kamiyama, Naoki Katoh) [similarity 0.59]

### zbMATH Open: mapping degrees realizability prescribed directed graph manifold domination
- (no hits)

### Zenodo: mapping degrees realizability prescribed directed graph manifold domination
- 2026 Domination in Perforated and Recursive Graphs — Bakhodirkhodzhaev, Timur [doi:10.5281/zenodo.25151795]
- 2026 The critical window of preferential attachment without vertex growth — Shmalo, Yitzchak [doi:10.5281/zenodo.24708026]
- 2026 Domination and Enumeration in Perforated Block Grids — Bakhodirkhodzhaev, Timur [doi:10.5281/zenodo.25166348]
- 2022 PENDANT DOMINATION IN GRID GRAPHS — Nayaka S. R; Puttaswamy; Purushothama S. [doi:10.5281/zenodo.7269675]
- 2026 COMPUTING INVERSE DOMINATION AND INVERSE TOTAL DOMINATION NUMBERS OF SIERPIŃSKI STAR GRAPHS — Putri, Siti Rahmawati; Firmansyah, Muhammad Rizky [doi:10.5281/zenodo.24104947]
- 2026 A sharp degree bound correcting the vertex deletion conjecture of Anderson, Dravec, Johnston and Kuenzel on upper orientable total domination — Ma, Haobo; Zhang, Wenlin [doi:10.5281/zenodo.25510770]
- 2022 CONNECTED DOMSATURATION NUMBER OF A GRAPH — R. Elavarasi; R. Suganya [doi:10.5281/zenodo.6500292]
- 2026 Davila–Brimkov–Pepper Conjecture 3 Holds for Bipartite r-Regular Graphs with Shore Size ≤ 2r, r≥1: Conjecture 3 of Davila–Brimkov–Pepper (arXiv:2507.17780): the dense bipartite case and a sharp gap bound — Yu, Yi [doi:10.5281/zenodo.24712487]
- 2026 Optimal Domination in Periodically Perforated Graphs — Bakhodirkhodzhaev, Timur [doi:10.5281/zenodo.25152206]
- 2018 0001 | The Results on Vertex Domination in Fuzzy Graphs — Henry Garrett [doi:10.20944/preprints201804.0085.v1]
- 2019 0005 | The results on vertex domination in Fuzzy graphs — Henry Garrett [doi:10.20944/preprints201804.0085.v2]
- 2018 0002 | Vertex Domination in t-Norm Fuzzy Graphs — Henry Garrett [doi:10.20944/preprints201804.0119.v1]
- 2016 The 2-Outer Independent Domination Number of a Tree — Seethalakshmi, V.; Durgadevi, D. Durai Arul; Uthayakumar, P. [doi:10.5281/zenodo.21598824]
- 2020 Double Domination Number of Some Families of Graph — Manjula. C. Gudgeri; Varsha [doi:10.35940/ijrte.B3307.079220]
- 2023 MODIFIED DOMINATION SOMBOR INDEX AND ITS EXPONENTIAL OF A GRAPH — V. R. Kulli [doi:10.5281/zenodo.8246454]
- 2023 ON HYPER GOURAVA DOMINATION INDICES — V. R. Kulli [doi:10.5281/zenodo.10036777]
- 2025 On Degree Dominating Functions in Graphs — V. Thukarama [doi:10.35940/ijrte.B8250.14020725]
- 2017 ON A FAIR MANIFOLD FARE RATING ON A LONG TRAFFIC LINE — PALÚCH, Stanislav; MAJER, Tomáš [doi:10.20858/tp.2017.12.2.1]
- 2026 Exact Densities and Domination Numbers on Grid Graphs — Bakhodirkhodzhaev, Timur [doi:10.5281/zenodo.25299598]
- 2023 DOMINATION PARAMETERS ON BIPARTITE GRAPHS OF THE COMMUTATIVE RING ZN — Dr.A.Swetha,; Dr.D.Sunitha, [doi:10.5281/zenodo.8246494]

### DataCite repositories (figshare/ResearchGate/ValencyHub/all DOIs): mapping degrees realizability prescribed directed graph manifold domination
- (no hits)

### Palomar registry (Lean-backed claims): mapping degrees realizability prescribed directed graph manifold domination
- (no hits)

### Hexagon (hexagonmath.org, single-word search, ranked by words matched): mapping degrees realizability prescribed directed graph manifold domination
- Dec 22, 2026 Uniform Paired Palettes for Vizing's Conjecture: Symplectic, Paley, Dense Strongly Regular, and Random Graphs — Shiwei Chen [hexagon:2612.05891] https://hexagonmath.org/2612.05891v1 (words 3/4: prescribed, directed, domination)
- Dec 27, 2026 The GNRS conjecture via prescribed heights — Andrew Kim [hexagon:2612.09501] https://hexagonmath.org/2612.09501v4 (words 2/4: prescribed, directed)
- Dec 27, 2026 Critical mass and collapse in directed Riesz systems without spatial moment assumptions — Peiwei Wu, Qian Peng [hexagon:2612.08975] https://hexagonmath.org/2612.08975v1 (words 2/4: prescribed, directed)
- Dec 24, 2026 Degrees of Domination Between Locally Birational Varieties — David Ganz [hexagon:2612.07045] https://hexagonmath.org/2612.07045v1 (words 2/4: directed, domination)
- Dec 18, 2026 Hidden cycle affinities from one stationary sensor: finite interventions, realizability, and kinetic limits — Mark Gladden [hexagon:2612.03861] https://hexagonmath.org/2612.03861v2 (words 2/4: realizability, prescribed)
- Dec 19, 2026 Asymptotic domination in Cartesian products of graphs — Xuda Ye [hexagon:2612.03402] https://hexagonmath.org/2612.03402v2 (words 2/4: prescribed, domination)
- Dec 28, 2026 Directional limits and prediction in planar first-passage percolation — Mark Gladden [hexagon:2612.10094] https://hexagonmath.org/2612.10094v1 (words 2/4: prescribed, directed)
- Dec 27, 2026 Identifying additive feedback equations with correlated Gaussian noise — Ryan Saklad [hexagon:2612.09596] https://hexagonmath.org/2612.09596v1 (words 2/4: prescribed, directed)
- Dec 27, 2026 Positive growth and exact powers in virtually nilpotent groups — Sławomir Borzdyński [hexagon:2612.09314] https://hexagonmath.org/2612.09314v1 (words 2/4: prescribed, directed)
- Dec 27, 2026 Structural Complexity of Mathematical Methods: Method Bases, Certified Interaction, and Sparse Criteria for Short Proofs — Yangcheng Li [hexagon:2612.09219] https://hexagonmath.org/2612.09219v1 (words 2/4: prescribed, directed)
- Dec 27, 2026 Packing transversal bases in different matroids — Saman Farhat [hexagon:2612.09042] https://hexagonmath.org/2612.09042v1 (words 2/4: prescribed, directed)
- Dec 18, 2026 The Full-Disc Hydrohedron: Sharp Diffusion Bounds and Sound Attenuation Near the Light Cone — Whetstone Math [hexagon:2612.03779] https://hexagonmath.org/2612.03779v1 (words 2/4: prescribed, domination)
- Dec 16, 2026 A sharp genus bound for pairwise intersecting graph arrangements — Vamshi Jandhyala [hexagon:2612.02564] https://hexagonmath.org/2612.02564v2 (words 2/4: realizability, prescribed)
- Dec 15, 2026 Matrix balancing in every norm: positive multipliers and sharp Schatten discrepancy — Eren Ercan [hexagon:2612.02167] https://hexagonmath.org/2612.02167v1 (words 2/4: prescribed, domination)
- Oct 20, 2026 An intrinsic interval-deletion characterization of digraph support families — Michael Mislan [hexagon:2610.00391] https://hexagonmath.org/2610.00391v1 (words 2/4: realizability, directed)

### AI-math GitHub trackers (trureturing/open-math-agents/JSP/solved-conjectures): mapping degrees realizability prescribed directed graph manifold domination
- 1337isnot1337/solved-conjectures issue #1712 [OPEN] (2026-12-12): Bouchet’s conjecture https://github.com/1337isnot1337/solved-conjectures/issues/1712
- 1337isnot1337/solved-conjectures issue #156 [OPEN] (2026-11-21): Named conjecture research https://github.com/1337isnot1337/solved-conjectures/issues/156
- the-omega-institute/trureturing issue #39201 [OPEN] (2026-12-03): [Plan][MUB] Transfer three-branch Born cancellation to a quantitative common-C3 witness https://github.com/the-omega-institute/trureturing/issues/39201
- the-omega-institute/trureturing issue #8450 [OPEN] (2026-09-17): research: prioritize unclaimed Erdős targets and track full-solution KPI https://github.com/the-omega-institute/trureturing/issues/8450
- lefttosolve2/open-math-agents PR #244605 [CLOSED] (2026-12-10, closed:2026-12-20): Erdos128.erdos_128.R4 https://github.com/lefttosolve2/open-math-agents/pull/244605

### Public GitHub repositories and forks for mapping degrees realizability prescribed directed graph manifold domination
- (no hits)

### Lean repositories including README files for mapping degrees realizability prescribed directed graph manifold domination
- ssenge/LAIF (2026-12-28) https://github.com/ssenge/LAIF 

### GitHub code and Markdown files for mapping degrees realizability prescribed directed graph manifold domination
- (no hits)

### arXiv: self mapping degrees and simultaneous mapping degree sets monoids
- (no hits)

### OpenAlex: self mapping degrees and simultaneous mapping degree sets monoids
- 2024 Finite sets containing zero are mapping degree sets — Cristina Costoya, Vicente Muñoz, Antonio Viruel [doi:10.1016/j.aim.2024.109942] (cited 1; Crossref fallback)
- 2018 Mapping Borel Sets onto Balls and Self-similar Sets by Lipschitz and Nearly Lipschitz Maps — Ondřej Zindulka [doi:10.1093/imrn/rny008] (cited 1; Crossref fallback)
- 2023 Realising sets of integers as mapping degree sets — Christoforos Neofytidis, Shicheng Wang, Zhongzi Wang [doi:10.1112/blms.12813] (cited 4; Crossref fallback)
- 2003 Mapping Sets and Exponentials —  [doi:10.1017/cbo9780511755460.006] (cited 0; Crossref fallback)
- 2026 Self-Study as Continuous Mapping — Ruth Jörgensdóttir Rauterberg [doi:10.59668/2802.28284] (cited 0; Crossref fallback)
- 2022 Simultaneous Localization and Mapping — Janusz Będkowski [doi:10.1007/978-981-19-1972-5_4] (cited 2; Crossref fallback)
- 1993 Degree of mapping of manifolds based on that of Euclidean open sets — Masaya Yamaguti, Louis Nirenberg, Sigeru Mizohata [doi:10.1007/978-4-431-68222-6_34] (cited 0; Crossref fallback)
- ? Simultaneous Nanoscale Excitation and Emission Mapping by Cathodoluminescence —  [doi:10.1021/acsnano.2c09973.s001] (cited 0; Crossref fallback)
- 2022 On PM-mapping class monoids — Toshinori Miyatani [doi:10.1016/j.topol.2022.108325] (cited 0; Crossref fallback)
- 2017 REALISABLE SETS OF CATENARY DEGREES OF NUMERICAL MONOIDS — CHRISTOPHER O’NEILL, ROBERTO PELAYO [doi:10.1017/s0004972717000995] (cited 8; Crossref fallback)
- 2026 Random Finite Sets Meet Simultaneous Localization and Mapping — Martin Adams, Felipe Inostroza, Keith Leung [doi:10.1002/9781394332045.ch17] (cited 0; Crossref fallback)
- ? Signature Sets, Minimal Fragment Sets for Identifying Protein Disulfide Structures with Cyanylation-Based Mass Mapping Methodology —  [doi:10.1021/pr049961t.s001] (cited 0; Crossref fallback)
- 1995 Self-Mapping of Mandelbrot Sets by Preiteration — S. Dean Calahan, Jim Flanagan [doi:10.1142/9789812832061_0066] (cited 0; Crossref fallback)
- 2015 Monoids in the mapping class group — John B Etnyre, Jeremy Van Horn-Morris [doi:10.2140/gtm.2015.19.319] (cited 15; Crossref fallback)
- 2026 Mapping the Sandbox of Learning — Megumi Nishida [doi:10.59668/2802.28294] (cited 0; Crossref fallback)

### TheoremSearch (theorem statements): self mapping degrees and simultaneous mapping degree sets monoids
- 2024 arXiv:2301.13719v5 Corollary 3.4: Let $M_i, N_i, \, i=1, \ldots , r$, be oriented closed connected $n$-manifolds such that $\pi _{n-1}(N_i)=0$, $i=1,\ldots , r$, and $D(M_i,N_j)=\{ 0\} $, for $i\neq j$. Then\[ D(M_1 \# \cdots \# M_r, N_1 \# \cdots \# N_r )= \bigcap _{i=1}^r D(M_i,N_i). \] — Finite sets containing zero are mapping degree sets (Cristina Costoya, Vicente Muñoz, Antonio Viruel) [similarity 0.63]
- 2008 arXiv:0810.1801v2 Lemma 3.8: Suppose $f_i: M_i\to M_i'$ is a map of degree $d$ between closed $n$-manifolds, $n\ge 3$, $f_{i*}$ is surjective on $\pi _1$, $i=1,2$. Then there is a map $f: M_1\# M_2\to M_1'\# M_2'$ of degree $d$ and $f_{*}$ is surjective on $\pi _1$. In particular,(1) $D_{ — Self-mapping Degrees of 3-Manifolds (Hongbin Sun, Shicheng Wang, Jianchun Wu) [similarity 0.62]
- 2024 arXiv:2301.13719v5 Lemma 3.1 ({\cite[Lemma 7.8]{CMuV1}, \cite[Lemma 3.5]{NWW}}): Let $M_1,M_2$ and $N$ be oriented closed connected $n$-manifolds. Then\[ D(M_1,N)+D(M_2,N) \subseteq D(M_1\# M_2,N) \]Moreover, if $\pi _{n-1}(N)=0$, then\[ D(M_1,N)+D(M_2,N) = D(M_1\# M_2,N). \] — Finite sets containing zero are mapping degree sets (Cristina Costoya, Vicente Muñoz, Antonio Viruel) [similarity 0.62]
- 2023 arXiv:2303.11922v2 Theorem 3.4: Let $M, N$ be two closed oriented manifolds of dimension $n$ and $W$ be a closed oriented manifold of dimension $k$. Suppose\begin{itemize} \item[(i)]$W$ does not admit maps of non-zero degree from direct products $W_1\times W_2$, where $\dim W_1, \dim W_2 >0$ — On the realisation problem for mapping degree sets (Christoforos Neofytidis, Hongbin Sun, Ye Tian) [similarity 0.62]
- 2013 arXiv:1307.0200v1 Lemma 6.4: ~ We have $\operatorname{\mathtt{h}}^{(N+i)}(\overline{X}\times \overline{X})\circ \operatorname{\mathtt{h}}^{(N+j)}(\overline{X}\times \overline{X})\subseteq \operatorname{\mathtt{h}}^{(N+i+j)}(\overline{X}\times \overline{X})$. — Motives and oriented cohomology of a linear algebraic group (Alexander Neshitov) [similarity 0.61]
- 2022 arXiv:2109.13790v2 Lemma 3.6: Let $M_1,M_2$ and $N$ be closed oriented manifolds of dimension $n$. Then\begin{equation} D(M_1,N)+D(M_2,N)\subseteq D(M_1\# M_2,N), \end{equation}with equality if $\pi _{n-1}(N)=0$. — Realising sets of integers as mapping degree sets (Christoforos Neofytidis, Shicheng Wang, Zhongzi Wang) [similarity 0.60]
- 2020 arXiv:2006.11611v1 Corollary 3.13: For the system $(X,T)$, the collection $\{ \mathcal D_p: p \in E(X)\} $ of self-maps on $2^X$ is a monoid in $(2^X)^{2^X}$ with $\mathcal D_e$ being an identity. — Characterization of Quasifactors (Anima Nagar) [similarity 0.60]
- 2016 arXiv:1610.05979v1 Proposition 4.9: Notations as above, we have\[ \deg (\alpha _1 C_\v \alpha _2) = \deg (\alpha _1|_{I_1}) \deg (\alpha _2|_{I_2}). \] — The combinatorial Chow ring of products of graphs (Omid Amini) [similarity 0.59]
- 2004 arXiv:math/0402117v1 Proposition 2.1: A monoid structure on a set $S$ determines and is determined by a family of maps\[ M(k):S^k\to S \]for $k\geq 0$ (where $S^k$ denotes the $k$-fold Cartesian product) such that(a) $M(1)$ is the identity map, and(b) the set $\{ M(k)\} _{k\geq 0}$ is closed under — Operads and cosimplicial objects: an introduction (James E. McClure, Jeffrey H. Smith) [similarity 0.59]
- 2016 arXiv:1605.08725v1 Theorem 17 (Amann--Weiss, F\"{u}hrer): There exists a unique map $\deg $ satisfying the following axioms: \begin {itemize} \item \textbf {Normalization.} $\deg ( {id} _{\overline {U}}, U) = 1$ for any open $U \subset \mathds{R} ^d$ containing the origin. \item \textbf {Additivity.} For every pair o — Uniqueness of dynamical zeta functions and symmetric products (Eduardo Blanco Gomez, Luis Hernandez-Corbato, Francisco R. Ruiz del Portal) [similarity 0.59]

### zbMATH Open: self mapping degrees and simultaneous mapping degree sets monoids
- 2007 6D SLAM -- 3D mapping outdoor environments — Nüchter, Andreas, Lingemann, Kai, Hertzberg, Joachim. J. Field Robot. 24, No. 8-9, 699-722 (2007). [Zbl 1243.68294, https://zbmath.org/6060855] (searched: mapping mapping degrees simultaneous)
- 1966 A theory of computer instructions — Maurer, Ward Douglas. J. Assoc. Comput. Mach. 13, 226-235 (1966). [Zbl 0178.52103, https://zbmath.org/3285795] (searched: mapping mapping degrees simultaneous)
- 1998 Synthesis of filter functions by the use of Fourier series and Chebyshev polynomials of the second kind — Pavlović, Vlastimir. J. Electrotech. Math. 3, 21-26 (1998). [Zbl 1059.78502, https://zbmath.org/2121260] (searched: mapping mapping degrees simultaneous)
- 2019 NeuroSLAM: a brain-inspired SLAM system for 3D environments — Yu, Fangwen, Shang, Jianga, Hu, Youjian. Biol. Cybern. 113, No. 5-6, 515-545 (2019). [Zbl 1425.93208, https://zbmath.org/7140222] (searched: mapping mapping degrees simultaneous)
- 2010 Towards scene understanding using a co-operative of robots — Franklin, S., Finn, A., Pattison, J.. J. Intell. Fuzzy Syst. 21, No. 1-2, 101-112 (2010). [Zbl 1208.68225, https://zbmath.org/5778642] (searched: mapping mapping degrees simultaneous)
- 1995 An efficient code to compute non-parallel steady flows and their linear stability — Dijkstra, Henk A., Molemaker, M. Jeroen, van der Ploeg, Auke. Comput. Fluids 24, No. 4, 415-434 (1995). [Zbl 0848.76056, https://zbmath.org/832023] (searched: mapping mapping degrees simultaneous)
- 2009 3D robotic mapping. The simultaneous localization and mapping problem with six degrees of freedom — Nüchter, Andreas. Springer Tracts in Advanced Robotics 52. Berlin: Springer (ISBN 978-3-540-89883-2/hbk). xix, 201~p. (2009). [Zbl 1161.68049, https://zbmath.org/5493646] (searched: mapping mapping degrees simultaneous)
- 2012 Impact of landmark parametrization on monocular EKF-SLAM with points and lines — Solà, Joan, Vidal-Calleja, Teresa, Civera, Javier. Int. J. Comput. Vis. 97, No. 3, 339-368 (2012). [Zbl 1235.68289, https://zbmath.org/6023439] (searched: mapping mapping degrees simultaneous)
- 2017 A FastSLAM algorithm based on nonlinear adaptive square root unscented Kalman filter — Zhang, Yu-feng, Zhou, Qi-xun, Zhang, Ju-zhong. Math. Probl. Eng. 2017, Article ID 4197635, 9 p. (2017). [Zbl 1426.62098, https://zbmath.org/6972084] (searched: mapping mapping degrees simultaneous)
- 2014 Monocular camera based trajectory tracking of 3-DOF helicopter — Li, Shuailing, Liu, Hao, Shi, Zongying. Asian J. Control 16, No. 3, 742-751 (2014). [Zbl 1302.93155, https://zbmath.org/6371377] (searched: mapping mapping degrees simultaneous)

### Zenodo: self mapping degrees and simultaneous mapping degree sets monoids
- 2025 Status at Ny-Ålesund Geodetic Earth Observatory — Garcia-Espada, Susana; Bolaño González, Ruben; Kirkvik, Ann-Silje [doi:10.5281/zenodo.15350031]
- 2020 Operational workflows for integration of citizen-observed data in authoritative systems — Liu, Lanfa; Jolivet, Laurence; Raimond, Ana-Maria [doi:10.5281/zenodo.3670938]
- 2022 Visual and light detection and ranging-based simultaneous localization and mapping for self-driving cars — El Farnane Abdelhafid; Youssefi My Abdelkader; Mouhsen Ahmed [doi:10.11591/ijece.v12i6.pp6284-6292]
- 2023 De-risking salar and paleosalar lithium-brine rich targets in the Lithium Triangle using satellite imagery — Alfie Baines; Mark Broadley; Jorge Gines [doi:10.5281/zenodo.7980232]
- 2025 Connecting Geodetic VLBI Telescope Generations at The Ny-Ålesund Geodetic Earth Observatory Through Short-Baseline Interferometry – Final Results — Handirk, Rebekka [doi:10.5281/zenodo.15275280]
- 2020 Crowd and community sourcing to update authoritative LULC data in urban areas — Olteanu-Raimond, Ana-Maria; Van Damme, Marie-Dominique; Marcuzzi, Julie [doi:10.5281/zenodo.3691827]
- 2020 D-NOSES Events 2 — Uribe, Jose; Arias, Rosa; Salas Seoane, Nora [doi:10.5281/zenodo.6074551]
- 2023 NMA MBES Agdenes (NTNU) — Norwegian Mapping Authority [doi:10.5281/zenodo.7554397]
- 2023 NMA MBES Tautra (NTNU) — Norwegian Mapping Authority [doi:10.5281/zenodo.7554425]
- 2023 NMA MBES NTNU Ocean Lab (NTNU) — Norwegian Mapping Authority [doi:10.5281/zenodo.7554411]
- 2023 NMA MBES Nordleksa (NTNU) — Norwegian Mapping Authority [doi:10.5281/zenodo.7554401]
- 2020 General concepts of multi-sensor data-fusion based SLAM — Klečka, Jan; Horák, Karel; Boštík, Ondřej [doi:10.11591/ijra.v9i2.pp63-72]
- 2023 NMA MBES Selva (NTNU) — Norwegian Mapping Authority [doi:10.5281/zenodo.7554419]
- 2021 Unfolding age-related measures of distinct hippocampal surface area and thickness — Haast, Roy AM; DeKraker, Jordan; Karat, Bradley [doi:10.5281/zenodo.5179874]
- 2024 Mapeo Sistemático de Literatura 2015-2024 — Riofrío, Gioconda [doi:10.5281/zenodo.12834203]
- 2025 Daily land uplift rates from GNSS at Svalbard, 2024 vs 2010-2020 — Kierulf, Halfdan Pascal [doi:10.5281/zenodo.15425591]
- 2024 R&D at the Norwegian Mapping Authority — Haugstvedt, Noortje Dijkstra [doi:10.5281/zenodo.14161175]
- 2025 Localization and mapping of autonomous wheel mobile robot using Google cartographer — Hidayati, Qory; Setyawan, Novendra; Faruq, Amrul [doi:10.11591/ijra.v14i3.pp322-331]
- 2025 D4.3 Enagement with citizen science trainers and educators (interim report) — Montanari, Madeleine Cléa; Haklay, Mordechai [doi:10.5281/zenodo.14795412]
- 2026 cross-model aser point clouds — Xu, Mengbing [doi:10.5281/zenodo.22104800]

### DataCite repositories (figshare/ResearchGate/ValencyHub/all DOIs): self mapping degrees and simultaneous mapping degree sets monoids
- (no hits)

### Palomar registry (Lean-backed claims): self mapping degrees and simultaneous mapping degree sets monoids
- (no hits)

### Hexagon (hexagonmath.org, single-word search, ranked by words matched): self mapping degrees and simultaneous mapping degree sets monoids
- Dec 27, 2026 A derived Kobayashi--Hitchin correspondence and virtual degrees for Haydys--Witten fields on mapping tori — Yexu Xing [hexagon:2612.08939] https://hexagonmath.org/2612.08939v2 (words 2/4: mapping, degrees)
- Dec 17, 2026 Mapping degrees to the Heisenberg manifold and undecidability of three-manifold domination — Xuyang Peng [hexagon:2612.03117] https://hexagonmath.org/2612.03117v1 (words 2/4: mapping, degrees)
- Dec 26, 2026 Nonrecursive degrees of self-maps of a single closed manifold — Eren Ercan [hexagon:2612.08436] https://hexagonmath.org/2612.08436v1 (words 2/4: mapping, degrees)
- Dec 24, 2026 Fixed-point degrees for elementary abelian groups at odd primes — Rui Hao [hexagon:2612.07066] https://hexagonmath.org/2612.07066v2 (words 2/4: mapping, degrees)
- Dec 21, 2026 Shorter subexponential zero words for finite rational matrix monoids — Eugene Gilburg [hexagon:2612.05399] https://hexagonmath.org/2612.05399v1 (words 2/4: degrees, monoids)
- Dec 19, 2026 Affine periods, Morita covers and first cohomology of mapping class groups — Ilyas Bayramov, Nikolay Bogachev [hexagon:2612.04188] https://hexagonmath.org/2612.04188v2 (words 2/4: mapping, degrees)
- Dec 19, 2026 One aspherical manifold realizes every computably enumerable mapping degree set — David Ganz [hexagon:2612.04005] https://hexagonmath.org/2612.04005v1 (words 2/4: mapping, degrees)
- Dec 17, 2026 MacNeille cuts of locally free monoids can create second homology in orbit spaces: Brown's isotropy sequence under Grothendieck totality — Floris Alderliefste [hexagon:2612.03276] https://hexagonmath.org/2612.03276v1 (words 2/4: degrees, monoids)
- Nov 25, 2026 Classifying spaces of finite monoids with bounded homology — Floris Alderliefste [hexagon:2611.01042] https://hexagonmath.org/2611.01042v1 (words 2/4: degrees, monoids)
- Dec 28, 2026 Elliptic Chow projectors on reciprocal threefolds and cycles on their powers — Santiago Pineda Montoya, Vedran Menđušić [hexagon:2612.10043] https://hexagonmath.org/2612.10043v1 (words 2/4: degrees, simultaneous)
- Dec 28, 2026 Unit congruences in a procyclic field — Taoyu Zhu [hexagon:2612.09861] https://hexagonmath.org/2612.09861v1 (words 2/4: degrees, simultaneous)
- Dec 28, 2026 Sets with prescribed intersections with all algebraic hypersurfaces — Sławomir Borzdyński [hexagon:2612.09738] https://hexagonmath.org/2612.09738v1 (words 2/4: degrees, simultaneous)
- Dec 27, 2026 How Many Auxiliary Predicates Do Horn Proofs Need? — Yangcheng Li [hexagon:2612.09339] https://hexagonmath.org/2612.09339v1 (words 2/4: degrees, simultaneous)
- Dec 25, 2026 Spectral Filtering and Identifiability in Cross-Modal Representation Alignment — Jouni Helminen [hexagon:2612.07381] https://hexagonmath.org/2612.07381v1 (words 2/4: mapping, simultaneous)
- Dec 22, 2026 The Baum–Connes map with coefficients and free actions — Qingyun Zeng [hexagon:2612.05919] https://hexagonmath.org/2612.05919v1 (words 2/4: mapping, degrees)
- Dec 22, 2026 Evasiveness at Every Order for Graph Properties Increasing under Homomorphisms — David Ganz [hexagon:2612.05897] https://hexagonmath.org/2612.05897v1 (words 2/4: mapping, simultaneous)
- Dec 19, 2026 Homotopical and Strict Fractional Suspensions: Picard Spectra, Obstructions, and the Height-One Case — Yuri Ximenes Lecca, Willian Goulart Gomes Velasco [hexagon:2612.04331] https://hexagonmath.org/2612.04331v1 (words 2/4: mapping, degrees)
- Dec 19, 2026 Isomorphism of smooth projective varieties is undecidable: a universal equivalence relation in one family over the projective line — David Ganz [hexagon:2612.04003] https://hexagonmath.org/2612.04003v1 (words 2/4: mapping, simultaneous)
- Dec 19, 2026 Simply connected strongly inflexible manifolds — David Ganz [hexagon:2612.03772] https://hexagonmath.org/2612.03772v1 (words 2/4: mapping, degrees)

### AI-math GitHub trackers (trureturing/open-math-agents/JSP/solved-conjectures): self mapping degrees and simultaneous mapping degree sets monoids
- 1337isnot1337/solved-conjectures issue #1357 [OPEN] (2026-12-11): Erdős #934 — asymptotic maximum size at fixed line graph diameter https://github.com/1337isnot1337/solved-conjectures/issues/1357
- 1337isnot1337/solved-conjectures issue #156 [OPEN] (2026-11-21): Named conjecture research https://github.com/1337isnot1337/solved-conjectures/issues/156
- 1337isnot1337/solved-conjectures issue #2026 [OPEN] (2026-12-13): Meyniel’s conjecture audit: weak bound claimed, square-root conjecture remains unproved https://github.com/1337isnot1337/solved-conjectures/issues/2026
- 1337isnot1337/solved-conjectures issue #1712 [OPEN] (2026-12-12): Bouchet’s conjecture https://github.com/1337isnot1337/solved-conjectures/issues/1712
- the-omega-institute/trureturing issue #39201 [OPEN] (2026-12-03): [Plan][MUB] Transfer three-branch Born cancellation to a quantitative common-C3 witness https://github.com/the-omega-institute/trureturing/issues/39201
- the-omega-institute/trureturing issue #42797 [OPEN] (2026-12-10): Research qualification: locality-preserving square-root rounding of almost commuting two-local qubit Hamiltonians https://github.com/the-omega-institute/trureturing/issues/42797
- 1337isnot1337/solved-conjectures issue #1138 [OPEN] (2026-11-28): Shared screening list of open Erdős problems not yet worked here https://github.com/1337isnot1337/solved-conjectures/issues/1138
- lefttosolve2/open-math-agents PR #244605 [CLOSED] (2026-12-10, closed:2026-12-20): Erdos128.erdos_128.R4 https://github.com/lefttosolve2/open-math-agents/pull/244605
- the-omega-institute/trureturing issue #8450 [OPEN] (2026-09-17): research: prioritize unclaimed Erdős targets and track full-solution KPI https://github.com/the-omega-institute/trureturing/issues/8450
- the-omega-institute/trureturing issue #11951 [OPEN] (2026-10-01): Preregister odd-order reduced URS tightness (Iurlano–Raidl) https://github.com/the-omega-institute/trureturing/issues/11951
- lefttosolve2/open-math-agents PR #226870 [CLOSED] (2026-12-08, closed:2026-12-16): reduction: dales-zelazko-conjecture.R5 https://github.com/lefttosolve2/open-math-agents/pull/226870
- the-omega-institute/trureturing issue #11383 [OPEN] (2026-09-30): Erdos #375: sparse Hall-support obstruction in composite blocks https://github.com/the-omega-institute/trureturing/issues/11383
- 1337isnot1337/solved-conjectures issue #675 [CLOSED] (2026-11-25, closed:2026-12-14): Rank-four dual Chow interlacing with a two-element hyperplane complement https://github.com/1337isnot1337/solved-conjectures/issues/675
- the-omega-institute/trureturing issue #20336 [CLOSED] (2026-10-22, closed:2026-10-22): Research unit: prospective native Q probe with current source contracts https://github.com/the-omega-institute/trureturing/issues/20336

### Public GitHub repositories and forks for self mapping degrees and simultaneous mapping degree sets monoids
- (no hits)

### Lean repositories including README files for self mapping degrees and simultaneous mapping degree sets monoids
- baragona/catlab (2026-04-05) https://github.com/baragona/catlab computer algebra system for categorical theories
- Toolbloxindex/solved-problems (2026-12-28) https://github.com/Toolbloxindex/solved-problems 
- FormalFrontier/sphere-topology (2026-11-04) https://github.com/FormalFrontier/sphere-topology Formal Frontier formalization: sphere-topology
- NOELOO6/unsolved-science-solutions (2026-12-06) https://github.com/NOELOO6/unsolved-science-solutions Proofs, reproducible checks, and submission records for problems from Unsolved Science.
- Jaaaayden/solved-conjectures (2026-12-27) https://github.com/Jaaaayden/solved-conjectures math drop, curated by myself and 6.2-astra
- orda-aska/solved-conjectures (2026-12-14) https://github.com/orda-aska/solved-conjectures math drop, curated by myself and 6.2-astra
- berry1001/solved-conjectures (2026-12-11) https://github.com/berry1001/solved-conjectures math drop, curated by myself and 6.2-astra
- clareLab/math (2026-12-27) https://github.com/clareLab/math 
- mkwatson/unique-products (2026-12-28) https://github.com/mkwatson/unique-products 
- seven0070/noether (2026-12-28) https://github.com/seven0070/noether Noether — A zero-dependency language for certified computational mathematics, physics, formal verification, and trustworthy AI.

### GitHub code and Markdown files for self mapping degrees and simultaneous mapping degree sets monoids
- (no hits)

### Works citing 2303.11922 (Crossref keyword candidates, OpenAlex rate limited; these establish neither citation nor authorship)
- 2024 On the realisation problem for mapping degree sets — Christoforos Neofytidis, Hongbin Sun, Ye Tian [doi:10.1090/proc/16712] (cited 2; Crossref fallback)
- 2024 Finite sets containing zero are mapping degree sets — Cristina Costoya, Vicente Muñoz, Antonio Viruel [doi:10.1016/j.aim.2024.109942] (cited 1; Crossref fallback)
- 2023 Realising sets of integers as mapping degree sets — Christoforos Neofytidis, Shicheng Wang, Zhongzi Wang [doi:10.1112/blms.12813] (cited 4; Crossref fallback)
- 2026 RESTRICTION ON MINIMUM DEGREE IN THE CONTRACTIBLE SETS PROBLEM — N. A. Karol [doi:10.1007/s10958-026-08362-x] (cited 0; Crossref fallback)
- 2026 Maps between circle bundles: fiber-preserving, finiteness and realization of mapping degree sets — Christoforos Neofytidis, Hongbin Sun, Ye Tian [doi:10.1007/s00209-026-04156-8] (cited 0; Crossref fallback)
- 2026 levelSets: Ray-Based Mapping and Visualization of Level Sets (Excursion Sets) — Richard Raubertas [doi:10.32614/cran.package.levelsets] (cited 0; Crossref fallback)
- 2024 The fuzzy degree of nondensifiability and applications — G. García, G. Mora [doi:10.1016/j.fss.2024.108900] (cited 4; Crossref fallback)
- 2023 Regular Sets in Circulant Graphs with Degree 3 — Xiaomeng Wang, Yu-Xia Hao [doi:10.2139/ssrn.4503375] (cited 0; Crossref fallback)
- 2025 Review of Structured-Degree Uncertain Sets: Vector-, Matrix-, and Tensor-Valued Membership — Takaaki Fujita [doi:10.20944/preprints202512.2585.v1] (cited 0; Crossref fallback)
- 2026 Beyond Pathway Boundaries: A Degree-Aware Network Clustering Test for Gene Sets — Bryan Queme, Paul Marjoram, Huaiyu Mi [doi:10.64898/2026.05.04.722765] (cited 0; Crossref fallback)
- 2026 Modular indistinguishability: The aggregation problem — M.D.M. Bibiloni-Femenias, O. Valero [doi:10.1016/j.fss.2025.109679] (cited 1; Crossref fallback)
- 2026 Independent sets in K6-free graphs with large degree — Jeremy Lyle [doi:10.1016/j.disc.2025.114941] (cited 0; Crossref fallback)
- 2023 An answer to an open problem on convolution lattices — Zhi-qiang Liu [doi:10.1016/j.fss.2023.108631] (cited 5; Crossref fallback)
- 2025 The Concept of Progressive Realisation —  [doi:10.5040/9781509982509.ch-002] (cited 0; Crossref fallback)
- 2023 Optimal allocation problem under uncertainty modeled by extended fuzzy intervals — Jaroslav Ramík [doi:10.1016/j.fss.2023.03.004] (cited 1; Crossref fallback)
- 2023 Sets of special subvarieties of bounded degree — David Urbanik [doi:10.1112/s0010437x23007029] (cited 2; Crossref fallback)
- 2025 Adjustment of Operational Parameters and Realisation of Hidden Exergetic Potential in a Gas Engine Driven Polyvalent Absorption Heat Pump System Via Thermal Sensitivity Mapping — Gábor L. Szabó, Szabolcs Józsa, Béla Bodó [doi:10.2139/ssrn.5360370] (cited 0; Crossref fallback)
- 2023 Bankruptcy problem under uncertainty of claims and estate — Jaroslav Ramík, Milan Vlach [doi:10.1016/j.fss.2022.06.023] (cited 3; Crossref fallback)
- 2023 Applications of λ-dominance degree based rough sets in conflict problems — Noor Rehman, Abbas Ali, Peide Liu [doi:10.21203/rs.3.rs-2788324/v1] (cited 0; Crossref fallback)
- 2023 The slightly altruistic equilibrium in the one-leader-follower games with fuzzy mapping — Lang Mao, YanLong Yang [doi:10.1016/j.fss.2023.108651] (cited 1; Crossref fallback)
- 2025 Complementary degree equitable sets in graphs — L. Muthusubramanian, Raman Sundareswaran, V. Swaminathan [doi:10.5269/bspm.75317] (cited 0; Crossref fallback)
- 2023 Large Independent Sets on Random d-Regular Graphs with Fixed Degree d — Raffaele Marino, Scott Kirkpatrick [doi:10.3390/computation11100206] (cited 6; Crossref fallback)
- 2024 Problem of Optimal Area Monitoring and Universal Motion Stabilisation System for its Practical Realisation — Askhat Diveev, Elena Sofronova [doi:10.1109/codit62066.2024.10708355] (cited 0; Crossref fallback)
- 2024 Separable programming problem with bipolar max-T fuzzy relation equation constraints — Ali Abbasi Molai [doi:10.1016/j.fss.2024.108944] (cited 1; Crossref fallback)
- 2026 Grey water footprint dynamic fuzzy clustering predictive model based on normal fuzzy numbers and Riemann closeness degree — Zhili Huang, Yuehui Chen, Qinglin Li [doi:10.1016/j.fss.2026.110065] (cited 0; Crossref fallback)

### Later works of first author of 2303.11922 (Crossref keyword candidates; these establish neither authorship nor relevance)
- author: Christoforos Neofytidis (Crossref fallback), works from 2023 matching each query:
- [degree sets between manifolds simultaneous composition closure] 2023 Realising sets of integers as mapping degree sets — Christoforos Neofytidis, Shicheng Wang, Zhongzi Wang [doi:10.1112/blms.12813] (cited 4; Crossref fallback)
- [degree sets between manifolds simultaneous composition closure] 2023 On a problem of Hopf for circle bundles over aspherical manifolds with hyperbolic fundamental groups — Christoforos Neofytidis [doi:10.2140/agt.2023.23.3205] (cited 5; Crossref fallback)
- [degree sets between manifolds simultaneous composition closure] 2026 Maps between circle bundles: fiber-preserving, finiteness and realization of mapping degree sets — Christoforos Neofytidis, Hongbin Sun, Ye Tian [doi:10.1007/s00209-026-04156-8] (cited 0; Crossref fallback)
- [degree sets between manifolds simultaneous composition closure] 2024 On the realisation problem for mapping degree sets — Christoforos Neofytidis, Hongbin Sun, Ye Tian [doi:10.1090/proc/16712] (cited 2; Crossref fallback)
- [degree sets between manifolds simultaneous composition closure] 2025 A Minimal Subset Approach for Efficient and Scalable Loop Closure — Nikolaos Stathoulopoulos, Christoforos Kanellakis, George Nikolakopoulos [doi:10.32388/6qnwb4] (cited 0; Crossref fallback)
- [degree sets between manifolds simultaneous composition closure] 2023 Simultaneous Breathing and ECG Measurements with e-Knits — Kristel Fobelets, Christoforos Panteli, Ghena Hammour [doi:10.3390/engproc2023030005] (cited 1; Crossref fallback)
- [degree sets between manifolds simultaneous composition closure] 2024 Obfuscation Mechanism for Simultaneous Public Information Release and Private Information Hiding in Discrete Event Systems — Wei Duan, Christoforos Hadjicostis, Zhiwu Li [doi:10.2139/ssrn.4785987] (cited 0; Crossref fallback)
- [degree sets between manifolds simultaneous composition closure] 2025 Obfuscation mechanism for simultaneous public event information release and private event information hiding in discrete event systems — Wei Duan, Christoforos N. Hadjicostis, Zhiwu Li [doi:10.1016/j.ins.2024.121554] (cited 0; Crossref fallback)
- [degree sets between manifolds simultaneous composition closure] 2023 Eye Movement Evidence for Simultaneous Cognitive Processing in Reading — Argyro Fella, Maria Loizou, Christoforos Christoforou [doi:10.3390/children10121855] (cited 9; Crossref fallback)
- [degree sets between manifolds simultaneous composition closure] 2024 Exploring the Dynamic Relationship between the Gut Microbiome and Body Composition across the Human Lifespan: A Systematic Review — Ifigeneia Komodromou, Eleni Andreou, Angelos Vlahoyiannis [doi:10.3390/nu16050660] (cited 33; Crossref fallback)
- [degree sets between manifolds simultaneous composition closure] 2026 Thermodynamics and Kinetics of Ga Surface Segregation in Cu–Ga Nanoparticles across Composition and Particle Size — Christoforos Eseroglou, Linus C. Erhard, Aleix Comas-Vives [doi:10.26434/chemrxiv.15010807/v1] (cited 0; Crossref fallback)
- [degree sets between manifolds simultaneous composition closure] 2024 Complete Scheme for Biosuccinic Acid Production from Candy-Factory Waste with Simultaneous Fermentation-Electrochemical Product Recovery,And Purification — Ioannis Zacharopoulos, Antonio Grimalt-Alemany, Christoforos Tsoumanis [doi:10.2139/ssrn.5042165] (cited 0; Crossref fallback)
- [degree sets between manifolds simultaneous composition closure] 2025 Complete scheme for biosuccinic acid production from candy-factory waste with simultaneous fermentation-electrochemical product recovery, and purification — Ioannis Zacharopoulos, Antonio Grimalt-Alemany, Christoforos Tsoumanis [doi:10.1016/j.bej.2025.109687] (cited 4; Crossref fallback)
- [degree sets between manifolds simultaneous composition closure] 2023 Distributed computation of exact average degree and network size in finite time under quantized communication — Apostolos I. Rikos, Themistoklis Charalambous, Christoforos N. Hadjicostis [doi:10.1016/j.ejcon.2023.100848] (cited 5; Crossref fallback)
- [degree sets between manifolds simultaneous composition closure] 2025 Estimating Commonsense Scene Composition on Belief Scene Graphs — Mario A.V. Saucedo, Vignesh Kottayam Viswanathan, Christoforos Kanellakis [doi:10.1109/icra55743.2025.11127920] (cited 2; Crossref fallback)
- [mapping degrees realizability prescribed directed graph manifold domination] 2024 Endomorphisms of mapping tori — Christoforos Neofytidis [doi:10.1090/tran/9203] (cited 1; Crossref fallback)
- [mapping degrees realizability prescribed directed graph manifold domination] 2023 Realising sets of integers as mapping degree sets — Christoforos Neofytidis, Shicheng Wang, Zhongzi Wang [doi:10.1112/blms.12813] (cited 4; Crossref fallback)
- [mapping degrees realizability prescribed directed graph manifold domination] 2024 On the realisation problem for mapping degree sets — Christoforos Neofytidis, Hongbin Sun, Ye Tian [doi:10.1090/proc/16712] (cited 2; Crossref fallback)
- [mapping degrees realizability prescribed directed graph manifold domination] 2026 Maps between circle bundles: fiber-preserving, finiteness and realization of mapping degree sets — Christoforos Neofytidis, Hongbin Sun, Ye Tian [doi:10.1007/s00209-026-04156-8] (cited 0; Crossref fallback)
- [mapping degrees realizability prescribed directed graph manifold domination] 2024 Self‐avoiding walks and polygons on hyperbolic graphs — Christoforos Panagiotis [doi:10.1002/jgt.23087] (cited 2; Crossref fallback)
- [mapping degrees realizability prescribed directed graph manifold domination] 2025 Shadow Banning in Directed Graphs for Fault-Tolerant Averaging — Christoforos N. Hadjicostis, Alejandro D. Domínguez-García [doi:10.23919/ecc65951.2025.11187028] (cited 1; Crossref fallback)
- [mapping degrees realizability prescribed directed graph manifold domination] 2023 Utilizing Feedback Channel Mechanisms for Reaching Average Consensus over Directed Network Topologies — Evagoras Makridis, Themistoklis Charalambous, Christoforos N. Hadjicostis [doi:10.23919/acc55779.2023.10155891] (cited 8; Crossref fallback)
- [mapping degrees realizability prescribed directed graph manifold domination] 2025 Average Consensus Over Time-Varying Directed Graphs With Broadcast Communication — Gabriele Oliva, Andrea Gasparri, Christoforos N. Hadjicostis [doi:10.1109/lcsys.2025.3573570] (cited 2; Crossref fallback)
- [mapping degrees realizability prescribed directed graph manifold domination] 2027 A hybrid Graph Neural Network for temperature-dependent viscosity prediction of multi-component mixtures — Christoforos Brozos, Thomas Nevolianis, Anja MacKenzie [doi:10.1016/j.compchemeng.2026.109980] (cited 0; Crossref fallback)
- [mapping degrees realizability prescribed directed graph manifold domination] 2026 A Hybrid Graph Neural Network for Temperature-Dependent Viscosity Prediction of Multi-Component Mixtures — Christoforos Brozos, Thomas Nevolianis, Anja MacKenzie [doi:10.26434/chemrxiv.15004670/v1] (cited 0; Crossref fallback)
- [mapping degrees realizability prescribed directed graph manifold domination] 2025 Have We Scene It All? Scene Graph-Aware Deep Point Cloud Compression — Nikolaos Stathoulopoulos, Christoforos Kanellakis, George Nikolakopoulos [doi:10.1109/lra.2025.3623045] (cited 4; Crossref fallback)
- [mapping degrees realizability prescribed directed graph manifold domination] 2024 Scaling limit of the cluster size distribution for the random current measure on the complete graph — Dmitrii Krachun, Christoforos Panagiotis, Romain Panis [doi:10.1214/24-ejp1223] (cited 2; Crossref fallback)
- [mapping degrees realizability prescribed directed graph manifold domination] 2024 Mapping recent wildfires in Greece and the associated built-up losses — Styliani Gkanis, Alexandros Paganias, Christoforos Pappas [doi:10.1117/12.3031800] (cited 0; Crossref fallback)
- [mapping degrees realizability prescribed directed graph manifold domination] 2026 Platform-Agnostic Reinforcement Learning Framework for Safe Exploration of Cluttered Environments with Graph Attention — Gabriele Calzolari, Vidya Sumathy, Christoforos Kanellakis [doi:10.1109/icra57385.2026.11696319] (cited 0; Crossref fallback)
- [mapping degrees realizability prescribed directed graph manifold domination] 2026 Relational inclusivity in elementary classrooms: an exponential random graph model analysis of peer networks in Nepal — Christoforos Mamas, Apsana Pariyar, Carlos Mallén-Lacambra [doi:10.3389/feduc.2026.1967455] (cited 0; Crossref fallback)
- [self mapping degrees and simultaneous mapping degree sets monoids] 2023 Realising sets of integers as mapping degree sets — Christoforos Neofytidis, Shicheng Wang, Zhongzi Wang [doi:10.1112/blms.12813] (cited 4; Crossref fallback)
- [self mapping degrees and simultaneous mapping degree sets monoids] 2024 Endomorphisms of mapping tori — Christoforos Neofytidis [doi:10.1090/tran/9203] (cited 1; Crossref fallback)
- [self mapping degrees and simultaneous mapping degree sets monoids] 2026 Maps between circle bundles: fiber-preserving, finiteness and realization of mapping degree sets — Christoforos Neofytidis, Hongbin Sun, Ye Tian [doi:10.1007/s00209-026-04156-8] (cited 0; Crossref fallback)
- [self mapping degrees and simultaneous mapping degree sets monoids] 2024 On the realisation problem for mapping degree sets — Christoforos Neofytidis, Hongbin Sun, Ye Tian [doi:10.1090/proc/16712] (cited 2; Crossref fallback)
- [self mapping degrees and simultaneous mapping degree sets monoids] 2026 On $$\pi _1$$-injectivity of self-maps in low dimensions — Christoforos Neofytidis [doi:10.1007/s00229-026-01763-x] (cited 0; Crossref fallback)
- [self mapping degrees and simultaneous mapping degree sets monoids] 2024 Mapping recent wildfires in Greece and the associated built-up losses — Styliani Gkanis, Alexandros Paganias, Christoforos Pappas [doi:10.1117/12.3031800] (cited 0; Crossref fallback)
- [self mapping degrees and simultaneous mapping degree sets monoids] 2025 RAFO-4 MRI: SIMULTANEOUS CARTILAGE MORPHOLOGY AND 3D T2 MAPPING WITH MACHINE LEARNING — Krithika Balaji, Michael Mendoza, Pedro M. Vicente [doi:10.1016/j.joca.2025.03.044] (cited 0; Crossref fallback)
- [self mapping degrees and simultaneous mapping degree sets monoids] 2023 Mapping the Gaze of Poor and Good Readers in a Consistent Orthography — Argyro Fella, Christoforos Christoforou, Timothy C. Papadopoulos [doi:10.4018/978-1-6684-8203-2.ch012] (cited 1; Crossref fallback)
- [self mapping degrees and simultaneous mapping degree sets monoids] 2024 Self‐avoiding walks and polygons on hyperbolic graphs — Christoforos Panagiotis [doi:10.1002/jgt.23087] (cited 2; Crossref fallback)
- [self mapping degrees and simultaneous mapping degree sets monoids] 2023 Simultaneous Breathing and ECG Measurements with e-Knits — Kristel Fobelets, Christoforos Panteli, Ghena Hammour [doi:10.3390/engproc2023030005] (cited 1; Crossref fallback)
- [self mapping degrees and simultaneous mapping degree sets monoids] 2026 Teachers as architects of self-regulated learning: a systematic review of teacher practices for fostering self-regulated learning environments — Seda Aydan, Christoforos Mamas [doi:10.1080/10494820.2026.2759147] (cited 0; Crossref fallback)
- [self mapping degrees and simultaneous mapping degree sets monoids] 2024 Obfuscation Mechanism for Simultaneous Public Information Release and Private Information Hiding in Discrete Event Systems — Wei Duan, Christoforos Hadjicostis, Zhiwu Li [doi:10.2139/ssrn.4785987] (cited 0; Crossref fallback)
- [self mapping degrees and simultaneous mapping degree sets monoids] 2025 Self-regulated learning and students with disabilities: a mini review — Seda Aydan, Christoforos Mamas [doi:10.3389/feduc.2025.1600744] (cited 5; Crossref fallback)
- [self mapping degrees and simultaneous mapping degree sets monoids] 2025 Cerebellar Micro Complex Model Using Histologic Boolean Mapping Simulates Adaptive Motor Control — Gregoris A. Orphanides, Christoforos Demosthenous, Ariadni Georgianakis [doi:10.1007/s12021-025-09730-9] (cited 0; Crossref fallback)
- [self mapping degrees and simultaneous mapping degree sets monoids] 2026 Quantitative sub-ballisticity of self-avoiding walk on the hexagonal lattice — Dmitrii Krachun, Christoforos Panagiotis [doi:10.1214/24-aop1730] (cited 0; Crossref fallback)

### Works citing 2202.03159 (Semantic Scholar citation list)
- 2026 Realizing additive monoids as mapping degree sets — C. Costoya, V. Muñoz, Bruno Valverde-Morales [arXiv:2607.27993] (cited 2; Semantic Scholar citers fallback)
- 2026 Coherent RFRS groups — Sam P. Fisher, Marco Linton, Pablo Sánchez-Peralta [arXiv:2603.16763] (cited 2; Semantic Scholar citers fallback)
- 2023 Some problems and conjectures about $L^2$-invariants — Dominik Kirstein, C. Kremer, Wolfgang Lueck [arXiv:2311.17830] (cited 2; Semantic Scholar citers fallback)
- 2023 Computing the twisted $L^{2}$-Euler characteristic — J. G. Chen [doi:10.4171/GGD/859] (cited 3; Semantic Scholar citers fallback)
- 2023 Exponential growth rates in hyperbolic groups (after Koji Fujiwara and Zlil Sela) — Clara Loeh [arXiv:2304.04424] (cited 1; Semantic Scholar citers fallback)
- 2023 On the realisation problem for mapping degree sets — C. Neofytidis, Hong-Bin Sun, Ye Tian [doi:10.1090/proc/16712] (cited 6; Semantic Scholar citers fallback)
- 2023 Finite sets containing zero are mapping degree sets — C. Costoya, V. Muñoz, A. Viruel [doi:10.1016/j.aim.2024.109942] (cited 8; Semantic Scholar citers fallback)
- 2026 Mapping degrees to the Heisenberg manifold and undecidability of three-manifold domination — Xu-Yang Peng [https://www.semanticscholar.org/paper/3ac3571ad331e01b326569726676498f89c9a6bf] (cited 1; Semantic Scholar citers fallback)
- 2026 One aspherical manifold realizes every computably enumerable mapping degree set — David Ganz [https://www.semanticscholar.org/paper/c6addf067d630ff94ad82eea5affd571a3a29d20] (cited 0; Semantic Scholar citers fallback)
- ? EXPONENTIAL GROWTH RATES IN HYPERBOLIC GROUPS — C. Loh [https://www.semanticscholar.org/paper/cb153fdf2ef6c3ecb42d03d2a0c6102ae425ed9e] (cited 0; Semantic Scholar citers fallback)

### Later works of first author of 2202.03159 (Crossref keyword candidates; these establish neither authorship nor relevance)
- author: Clara Loeh (Crossref fallback), works from 2022 matching each query:
- [degree sets between manifolds simultaneous composition closure] 2025 Development and validation of a UHPLC-MS/MS method for the simultaneous determination of coccidiostats, NSAIDs, sedatives, and antiparasitics in hen eggs — Francisco Moragues, Pablo Miralles, Carmen Igualada [doi:10.1016/j.jfca.2025.107528] (cited 7; Crossref fallback)
- [degree sets between manifolds simultaneous composition closure] 2023 Associations between recent land use history and urban forest composition — Clara C. Pregitzer, Mark A. Bradford [doi:10.1016/j.ufug.2023.128134] (cited 15; Crossref fallback)
- [degree sets between manifolds simultaneous composition closure] 2026 Parallel Relaxing Incisions for High-Tension Wound Closure: A Case Series on the Leg — Clara Jimenez Balcells [doi:10.5826/dpc.1602a6732] (cited 0; Crossref fallback)
- [degree sets between manifolds simultaneous composition closure] 2026 On quasi-isospectrality of potentials and Riemannian manifolds — Clara L. Aldana, Camilo Perez [doi:10.46298/cm.15976] (cited 0; Crossref fallback)
- [degree sets between manifolds simultaneous composition closure] 2024 The Relationship between Body Mass Index (BMI) and Degree of Hypertension in Hypertensive Patients — Clara Angelina, Selly Azmeila, Malayana Rahmita Nasution [doi:10.32734/jetromi.v6i3.14965] (cited 0; Crossref fallback)
- [degree sets between manifolds simultaneous composition closure] 2024 Invariant manifolds of maps and vector fields with nilpotent parabolic tori — Clara Cufí-Cabré, Ernest Fontich [doi:10.1016/j.jde.2024.03.030] (cited 0; Crossref fallback)
- [degree sets between manifolds simultaneous composition closure] 2022 Impact of Mine Closure on Groundwater Resource: Experience from Westrand Basin-Sa — Augustina Clara Alexander, julius Ndambuki [doi:10.2139/ssrn.4276593] (cited 0; Crossref fallback)
- [degree sets between manifolds simultaneous composition closure] 2022 Degree distributions in AB random geometric graphs — Clara Stegehuis, Lotte Weedage [doi:10.1016/j.physa.2021.126460] (cited 6; Crossref fallback)
- [degree sets between manifolds simultaneous composition closure] 2022 On the simplicial volume and the Euler characteristic of (aspherical) manifolds — Clara Löh, Marco Moraschini, George Raptis [doi:10.1007/s40687-022-00341-3] (cited 8; Crossref fallback)
- [degree sets between manifolds simultaneous composition closure] 2023 Relationship between coal composition, coal facies, and desorbed methane gas content: Thermal histories and exhumation processes in the middle Magdalena Valley basin, Colombia — Clara Guatame, Marco Rincón, Mauricio A. Bermúdez [doi:10.1016/j.jsames.2023.104369] (cited 6; Crossref fallback)
- [degree sets between manifolds simultaneous composition closure] 2023 Integrative analysis of untargeted metabolomic and transcriptomic profiles from different data sets: a yeast cell use case. — Fabrizio Mastrorocco, Clara Musicco, Sergio Giannattasio [doi:10.7490/f1000research.1119491.1] (cited 0; Crossref fallback)
- [degree sets between manifolds simultaneous composition closure] 2023 Gender Relations and Relational Histories inLéonora Miano’s Novels Tels des astres éteints and Ces âmes chagrines — Clara Schumann [doi:10.5771/9783487423555-103] (cited 0; Crossref fallback)
- [degree sets between manifolds simultaneous composition closure] 2023 Targeting avoidant behaviors in social anxiety and agoraphobia using 360 degree immersive videos — Clara Della Libera, Krings Audrey, Quertemont Etienne [doi:10.31219/osf.io/m7w5q] (cited 0; Crossref fallback)
- [degree sets between manifolds simultaneous composition closure] 2022 Bulk and Microscale Composition Analysis — M. Clara Wright [doi:10.1007/s11668-021-01323-3] (cited 1; Crossref fallback)
- [degree sets between manifolds simultaneous composition closure] 2023 BODY COMPOSITION AND BONE DENSITY BETWEEN VEGAN AND OMNIVOROUS WOMEN: DATA FROM BELIEVE STUDY (BONE METABOLISM LEGACY IN FEMALE VEGETARIANS) — Ana Clara Ribeiro Gazeta, Vera Lucia Szejnfeld, Alex Rocha Bernardes da Silva [doi:10.47660/cbr.2023.2530] (cited 0; Crossref fallback)
- [mapping degrees realizability prescribed directed graph manifold domination] 2026 Uniformly sampling random directed hypergraphs with fixed degrees — Yanna J. Kraakman, Clara Stegehuis [doi:10.1016/j.disc.2025.114961] (cited 1; Crossref fallback)
- [mapping degrees realizability prescribed directed graph manifold domination] 2025 Hypercurveball algorithm for sampling hypergraphs with fixed degrees — Yanna J Kraakman, Clara Stegehuis [doi:10.1093/comnet/cnaf007] (cited 3; Crossref fallback)
- [mapping degrees realizability prescribed directed graph manifold domination] 2024 Two degrees versus two percent: How central bankers and members of the European Parliament developed a common pro-climate narrative — Elsa Clara Massoc [doi:10.1080/13501763.2024.2318473] (cited 21; Crossref fallback)
- [mapping degrees realizability prescribed directed graph manifold domination] 2024 CRITICAL ENGAGEMENT WITH AI: MAPPING ETHICAL PRINCIPLES TO APPLICATIONS IN AGING — Clara Berridge [doi:10.1093/geroni/igae098.0914] (cited 0; Crossref fallback)
- [mapping degrees realizability prescribed directed graph manifold domination] 2025 A Re-mapping of Womanhood and Creativity — Clara Oropeza, PhD [doi:10.4324/9781003255857] (cited 0; Crossref fallback)
- [mapping degrees realizability prescribed directed graph manifold domination] 2022 Mapping Flooding and Inundation Dynamics Using Spaceborne GNSS-R Observations — Clara Chew, Eric Small [doi:10.5194/egusphere-egu22-974] (cited 0; Crossref fallback)
- [mapping degrees realizability prescribed directed graph manifold domination] 2025 Introduction — Oropeza PhD Clara [doi:10.4324/9781003255857-1] (cited 0; Crossref fallback)
- [mapping degrees realizability prescribed directed graph manifold domination] 2025 Epilogue — Oropeza PhD Clara [doi:10.4324/9781003255857-6] (cited 0; Crossref fallback)
- [mapping degrees realizability prescribed directed graph manifold domination] 2023 Phonetic Accommodation in Non-native Directed Speech Supports L2 Word Learning and Pronunciation. — Giorgio Piazza, Marina Kalashnikova, Clara Martin [doi:10.31234/osf.io/uvj5y] (cited 0; Crossref fallback)
- [mapping degrees realizability prescribed directed graph manifold domination] 2024 Long-Term Prescribed Burning Induced Changes on Soil Biochemical Properties: A 9-Year Chronosequence Approach — Andoni Alfaro-Leranoz, David Badía-Villas, Clara Martí-Dalmau [doi:10.2139/ssrn.4930757] (cited 0; Crossref fallback)
- [mapping degrees realizability prescribed directed graph manifold domination] 2024 PRACTICAL PROPOSAL TO WORK ON THE SUSTAINABLE DEVELOPMENT GOALS 3 AND 9 IN THE CALCULUS SUBJECT IN ENGINEERING DEGREES — Roger Arnau, Clara Burgos, Nuria Ortigosa [doi:10.21125/edulearn.2024.0935] (cited 0; Crossref fallback)
- [mapping degrees realizability prescribed directed graph manifold domination] 2025 Seasons of My Discontent — Oropeza PhD Clara [doi:10.4324/9781003255857-5] (cited 0; Crossref fallback)
- [mapping degrees realizability prescribed directed graph manifold domination] 2022 Segmentation Improves 3D Object Classification in Graph Convolutional Networks — Clara Holzhüter, Florian Teich, Florentin Wörgötter [doi:10.5220/0010778100003124] (cited 0; Crossref fallback)
- [mapping degrees realizability prescribed directed graph manifold domination] 2022 An Intelligent Convolution based Graph Cut Segmentation for Potato Leaf Disease Severity Prediction — Anuj Rapaka, Clara Kanmani A [doi:10.21203/rs.3.rs-1722231/v1] (cited 0; Crossref fallback)
- [mapping degrees realizability prescribed directed graph manifold domination] 2025 In Search of My Mother's Mythos — Oropeza PhD Clara [doi:10.4324/9781003255857-4] (cited 0; Crossref fallback)
- [self mapping degrees and simultaneous mapping degree sets monoids] 2022 Mapping Flooding and Inundation Dynamics Using Spaceborne GNSS-R Observations — Clara Chew, Eric Small [doi:10.5194/egusphere-egu22-974] (cited 0; Crossref fallback)
- [self mapping degrees and simultaneous mapping degree sets monoids] 2025 A Re-mapping of Womanhood and Creativity — Clara Oropeza, PhD [doi:10.4324/9781003255857] (cited 0; Crossref fallback)
- [self mapping degrees and simultaneous mapping degree sets monoids] 2024 CRITICAL ENGAGEMENT WITH AI: MAPPING ETHICAL PRINCIPLES TO APPLICATIONS IN AGING — Clara Berridge [doi:10.1093/geroni/igae098.0914] (cited 0; Crossref fallback)
- [self mapping degrees and simultaneous mapping degree sets monoids] 2025 Introduction — Oropeza PhD Clara [doi:10.4324/9781003255857-1] (cited 0; Crossref fallback)
- [self mapping degrees and simultaneous mapping degree sets monoids] 2025 Epilogue — Oropeza PhD Clara [doi:10.4324/9781003255857-6] (cited 0; Crossref fallback)
- [self mapping degrees and simultaneous mapping degree sets monoids] 2025 Seasons of My Discontent — Oropeza PhD Clara [doi:10.4324/9781003255857-5] (cited 0; Crossref fallback)
- [self mapping degrees and simultaneous mapping degree sets monoids] 2025 In Search of My Mother's Mythos — Oropeza PhD Clara [doi:10.4324/9781003255857-4] (cited 0; Crossref fallback)
- [self mapping degrees and simultaneous mapping degree sets monoids] 2026 An Intelligent Value Stream Mapping Framework for Automated Current-State Analysis andFuture-State Generation — Osmano Morais, Clara  B. Vaz [doi:10.2139/ssrn.7320840] (cited 0; Crossref fallback)
- [self mapping degrees and simultaneous mapping degree sets monoids] 2026 Mapping the Content Landscape of Self-Transcendent Emotional Experiences Using a Mixed-Method Approach — Tiago Bortolini, Maria Clara Laport, Giovanna Novaes Bortolini [doi:10.31234/osf.io/rsy4b_v1] (cited 0; Crossref fallback)
- [self mapping degrees and simultaneous mapping degree sets monoids] 2026 Mapping a Tapestry of Emotions in “A Painful Case” — Ana Clara Birrento [doi:10.18848/2327-7912/cgp/a359] (cited 0; Crossref fallback)
- [self mapping degrees and simultaneous mapping degree sets monoids] 2026 soilcnn: Convolutional Neural Networks for Digital Soil Mapping — Cássio Marques Moquedace, Clara Glória Oliveira Baldi [doi:10.32614/cran.package.soilcnn] (cited 0; Crossref fallback)
- [self mapping degrees and simultaneous mapping degree sets monoids] 2026 Mapping Ecological Connectivity among Isolated Freshwater Habitats Using Landscape-Based Spatial Analysis — Felix Bauer, Clara Hoffmann [doi:10.70102/aeef/v4i4/af260431] (cited 0; Crossref fallback)
- [self mapping degrees and simultaneous mapping degree sets monoids] 2025 OBSERVATÓRIOS COM PERSPECTIVA DE GÊNERO OU SOBRE MULHERES NO BRASIL: MAPEAMENTO — Marina Alves Amorim, Maria Clara Mendonça Maia, Julye Beserra [doi:10.22409/8dyn8m18] (cited 0; Crossref fallback)
- [self mapping degrees and simultaneous mapping degree sets monoids] 2025 The Individuation Path of a Mexican Woman: Fuerte y Desahogada (Strong and Undrowned) — Oropeza PhD Clara [doi:10.4324/9781003255857-3] (cited 0; Crossref fallback)
- [self mapping degrees and simultaneous mapping degree sets monoids] 2025 Feminine Identity and a Matrilineal Legacy in the Life and Work of Anaïs Nin — Oropeza PhD Clara [doi:10.4324/9781003255857-2] (cited 0; Crossref fallback)

## Search 3: regular languages, path languages and enumerable tables

Queries: ['universal enumerable composition tables regular languages paths', 'countable directed graphs simultaneous mapping degrees manifolds', 'universal countable manifold domination mapping degree sets']. Sources: ['2303.11922']. 

- autographforge-regular-outer-connected-domination https://github.com/FlareZ123/sniper/blob/45f5eec7cb99ce77184f13448005e822bca3db9c/results/records/autographforge-regular-outer-connected-domination.md
- achour-degree-times-domination https://github.com/FlareZ123/sniper/blob/45f5eec7cb99ce77184f13448005e822bca3db9c/results/records/achour-degree-times-domination.md
- domination-minimum-degree-threshold https://github.com/FlareZ123/sniper/blob/45f5eec7cb99ce77184f13448005e822bca3db9c/results/records/domination-minimum-degree-threshold.md
- achievement-cardinal-functions-countable-without-continuum https://github.com/FlareZ123/sniper/blob/45f5eec7cb99ce77184f13448005e822bca3db9c/results/records/achievement-cardinal-functions-countable-without-continuum.md
- li-fixed-length-composition-unimodality https://github.com/FlareZ123/sniper/blob/45f5eec7cb99ce77184f13448005e822bca3db9c/results/records/li-fixed-length-composition-unimodality.md
- composition-maximum-log-concavity https://github.com/richcfno1/formal-math-studies/tree/f88d749a6754ec10e43659032d5742228e6a3619/studies/composition-maximum-log-concavity
- directed-fusion-defect https://github.com/richcfno1/formal-math-studies/tree/f88d749a6754ec10e43659032d5742228e6a3619/studies/directed-fusion-defect
- exponential-threshold-languages https://github.com/richcfno1/formal-math-studies/tree/f88d749a6754ec10e43659032d5742228e6a3619/studies/exponential-threshold-languages
- base-five-regular-kaprekar-cycles https://github.com/richcfno1/formal-math-studies/tree/f88d749a6754ec10e43659032d5742228e6a3619/studies/base-five-regular-kaprekar-cycles
- frankl-regular-spectrum https://github.com/richcfno1/formal-math-studies/tree/f88d749a6754ec10e43659032d5742228e6a3619/studies/frankl-regular-spectrum
- Ultra log-concavity of domination counts of powers of paths and cycles https://github.com/DannyExperiments/domination-powers-ultra-log-concave
- A limiting law for common descendants in the uniform random directed acyclic graph https://github.com/DannyExperiments/common-descendants-random-dag
- A simultaneous adapted Ray–Knight coupling https://github.com/DannyExperiments/simultaneous-ray-knight-coupling
- An 840 × 6 shorthand universal torus for seven-symbol permutations https://github.com/DannyExperiments/permutation-torus-840-by-6
- Equal belief-propagation images without universal fields https://github.com/DannyExperiments/convex-bp-no-universal-fields


### Offline index of pinned theorem repositories
- (no hits)

### GitHub result index (FlareZ123/sniper)
- autographforge-regular-outer-connected-domination https://github.com/FlareZ123/sniper/blob/45f5eec7cb99ce77184f13448005e822bca3db9c/results/records/autographforge-regular-outer-connected-domination.md
- achour-degree-times-domination https://github.com/FlareZ123/sniper/blob/45f5eec7cb99ce77184f13448005e822bca3db9c/results/records/achour-degree-times-domination.md
- domination-minimum-degree-threshold https://github.com/FlareZ123/sniper/blob/45f5eec7cb99ce77184f13448005e822bca3db9c/results/records/domination-minimum-degree-threshold.md
- achievement-cardinal-functions-countable-without-continuum https://github.com/FlareZ123/sniper/blob/45f5eec7cb99ce77184f13448005e822bca3db9c/results/records/achievement-cardinal-functions-countable-without-continuum.md
- li-fixed-length-composition-unimodality https://github.com/FlareZ123/sniper/blob/45f5eec7cb99ce77184f13448005e822bca3db9c/results/records/li-fixed-length-composition-unimodality.md

### GitHub result index (richcfno1/formal-math-studies)
- composition-maximum-log-concavity https://github.com/richcfno1/formal-math-studies/tree/f88d749a6754ec10e43659032d5742228e6a3619/studies/composition-maximum-log-concavity
- directed-fusion-defect https://github.com/richcfno1/formal-math-studies/tree/f88d749a6754ec10e43659032d5742228e6a3619/studies/directed-fusion-defect
- exponential-threshold-languages https://github.com/richcfno1/formal-math-studies/tree/f88d749a6754ec10e43659032d5742228e6a3619/studies/exponential-threshold-languages
- base-five-regular-kaprekar-cycles https://github.com/richcfno1/formal-math-studies/tree/f88d749a6754ec10e43659032d5742228e6a3619/studies/base-five-regular-kaprekar-cycles
- frankl-regular-spectrum https://github.com/richcfno1/formal-math-studies/tree/f88d749a6754ec10e43659032d5742228e6a3619/studies/frankl-regular-spectrum

### GitHub result index (DannyExperiments/Resolved-Open-Problems)
- Ultra log-concavity of domination counts of powers of paths and cycles https://github.com/DannyExperiments/domination-powers-ultra-log-concave
- A limiting law for common descendants in the uniform random directed acyclic graph https://github.com/DannyExperiments/common-descendants-random-dag
- A simultaneous adapted Ray–Knight coupling https://github.com/DannyExperiments/simultaneous-ray-knight-coupling
- An 840 × 6 shorthand universal torus for seven-symbol permutations https://github.com/DannyExperiments/permutation-torus-840-by-6
- Equal belief-propagation images without universal fields https://github.com/DannyExperiments/convex-bp-no-universal-fields

### arXiv: universal enumerable composition tables regular languages paths
- (no hits)

### OpenAlex: universal enumerable composition tables regular languages paths
- 2011 Implementation of Recursively Enumerable Languages in Universal Turing Machine — Sumitha C. H, Krupa Ophelia Geddam [doi:10.7763/ijcte.2011.v3.298] (cited 0; Crossref fallback)
- 1991 On the power of cooperation: a regular representation of recursively enumerable languages — Erzsébet Csuhaj-Varjú, Jozef Kelemen [doi:10.1016/0304-3975(91)90198-b] (cited 2; Crossref fallback)
- 1999 Recursively Enumerable Languages —  [doi:10.1142/9789812815712_0008] (cited 0; Crossref fallback)
- 2024 Recursively Enumerable Languages —  [doi:10.1142/9789811294020_0006] (cited 0; Crossref fallback)
- 2008 Recursively Enumerable Sets and Languages — Ian M. Chiswell [doi:10.1007/978-1-84800-940-0_3] (cited 0; Crossref fallback)
- 1978 Equality languages, fixed point languages and representations of recursively enumerable languages — Joost Engelfriet, Grzegorz Rozenberg [doi:10.1109/sfcs.1978.14] (cited 8; Crossref fallback)
- 1981 Flow languages equal recursively enumerable languages — Toshiro Araki, Nobuki Tokura [doi:10.1007/bf00289261] (cited 16; Crossref fallback)
- 1980 Fixed Point Languages, Equality Languages, and Representation of Recursively Enumerable Languages — J. Engelfriet, G. Rozenberg [doi:10.1145/322203.322211] (cited 65; Crossref fallback)
- 2022 2 Regular expressions and regular languages —  [doi:10.1515/9783110752304-002] (cited 0; Crossref fallback)
- 2026 252 Regular expressions and regular languages —  [doi:10.1515/9783112223123-003] (cited 0; Crossref fallback)
- ? Algebraic classifications of regular tree languages — Magnus Steinby [doi:10.1007/1-4020-3817-8_13] (cited 2; Crossref fallback)
- 2019 Intuitionistic fuzzy recursive enumerable languages and recursive languages — M. Rajasekar, V. Sumathi [doi:10.1063/1.5135253] (cited 1; Crossref fallback)
- 2009 Computably Enumerable Languages —  [doi:10.1007/978-1-84882-497-3_7] (cited 0; Crossref fallback)
- 1996 Regular approximation of computation paths in logic and functional languages — John Gallagher, Laura Lafave [doi:10.1007/3-540-61580-6_7] (cited 18; Crossref fallback)
- 1978 On characterization of recursively enumerable languages in terms of linear languages and VW-grammars — Paavo Turakainen [doi:10.1016/1385-7258(78)90031-8] (cited 3; Crossref fallback)

### TheoremSearch (theorem statements): universal enumerable composition tables regular languages paths
- 2018 arXiv:1701.06040v3 Theorem 3.8: The language $\mathcal{I}$ of irreducible compositions is regular. — Irreducible compositions of degree two polynomials over finite fields have regular structure (Andrea Ferraguti, Giacomo Micheli, Reto Schnyder) [similarity 0.64]
- 2025 arXiv:2511.05141v1 Corollary 4.7: The language of all geodesics in $G$ is regular. — Automaticity of non-positively curved $k$-fold triangle groups (Ana Isaković) [similarity 0.59]
- 2014 arXiv:1307.0909v2 Corollary 3.14: Let $n\geq 4$ be fixed. The set of regular tableaux on $[n]$ is in bijective correspondence with the language $B \rlap {$^\star $}_{_{(ab,cd)}}$. — Regular systems of paths and families of convex sets in convex position (Michael G. Dobbins, Andreas F. Holmsen, Alfredo Hubard) [similarity 0.58]
- 2012 arXiv:1203.1257v1 Lemma \thesection .4: Let $G$ be an arbitrary graph. The set $\{ x\in \{ +,-\} ^*\mid p(x)\to G\} $ is a regular language. — On infinite-finite duality pairs of directed graphs (Péter L. Erdős, Claude Tardif, Gábor Tardos) [similarity 0.58]
- 2010 arXiv:1011.1842v2 Proposition 14: For a fixed collection of matrices $A_1,\dots , A_N$ and for each pair $i,k$ the language\begin{equation*} T^{\text{\textup{all},\: }\$ }_{ik}=\bigcup _{\boldsymbol j} T^{\$ }_{ik}(\boldsymbol j) \end{equation*}is regular for $\$ \in \{ +,-,\text{\upshape bad} — Orbits of linear maps and regular languages (S. Tarasov, M. Vyalyi) [similarity 0.58]
- 2005 arXiv:math/0505262v2 Theorem 35: Let $\alpha $ be a composition with $r$ parts. Denote the language defined by $F_k^\alpha (1,\dots ,1,L,R,U_1,\dots ,U_K)$ by $\mathcal{L}_k^\alpha $. This is a regular language, and abusing notation by equating a regular language to some regular expression th — Saturated chains in composition posets (Jan Snellman) [similarity 0.57]
- 2020 arXiv:2012.04969v1 Lemma 80: Let $w\in (A_{\$ })^*$ and let $S$ be the series recognized by $\mathcal{B}$. We have\[ I_\mathcal {B}(i_\mathcal {B})\sum _{\substack {c\in C_{\mathcal{B}\circ \mathcal{A}}(w)\\ i_c=(i_\mathcal {A},i_\mathcal {B})}} E(c)T(t_c) =\sum _{\substack {w’\in (B_{\$  — Regular sequences and synchronized sequences in abstract numeration systems (Émilie Charlier, Célia Cisternino, Manon Stipulanti) [similarity 0.57]
- 2024 arXiv:2202.03791v6 Proposition: Parallel compositions of regular languages are regular. — Kleene Theorem for Higher-Dimensional Automata (Uli Fahrenberg, Christian Johansen, Georg Struth) [similarity 0.56]
- 2013 arXiv:1306.3119v1 Proposition 1: Let $L$ denote a regular language over $\{0,1\}$ and $M = (Q,\delta ,q_0,F)$ any deterministic finite automaton recognizing the language $L$. For each positive integer $n$, there exists an $s$--$t$ path extended formulation of $P_n(L)$ with size at most $2|Q|n — Uncapacitated Flow-based Extended Formulations (Samuel Fiorini, Kanstantsin Pashkovich) [similarity 0.55]
- 2013 arXiv:1303.1112v1 Proposition 4.8 ({\cite[Proposition~ 2.3]{campbell_autsg}}): Let $U$ and $V$ be subsets of $A^+ \times A^+$ such that $U\delta _A$ and $V\delta _A$ are regular. Then\[ (U \circ V^{-1})\delta _A = \{ (u,v)\delta _A : (\exists w \in A^+)((u,w) \in U \land (v,w) \in V)\} \]is also a regular language over $A(2,\$ )$. — Automatic structures for subsemigroups of Baumslag--Solitar semigroups (Alan J. Cain) [similarity 0.55]

### zbMATH Open: universal enumerable composition tables regular languages paths
- 2008 Approximation and universality of fuzzy Turing machines — Li, YongMing. Sci. China, Ser. F. 51, No. 10, 1445-1465 (2008). [Zbl 1151.68011, https://zbmath.org/5363738] (searched: universal enumerable composition languages)
- 2006 P transducers — Ciobanu, Gabriel, Păun, Gheorge, Ştefănescu, Gheorge. New Generation Comput. 24, No. 1, 1-28 (2006). [Zbl 1103.68050, https://zbmath.org/5031393] (searched: universal enumerable composition languages)
- 2006 Theory and applications of models of computation. Third international conference, TAMC 2006, Beijing, China, May 15--20, 2006. Proceedings. — . Lecture Notes in Computer Science 3959. Berlin: Springer (ISBN 3-540-34021-1/pbk). xv, 794~p. (2006). [Zbl 1102.68004, https://zbmath.org/5080909] (searched: universal enumerable composition languages)
- 2025 First-order intuitionistic linear logic and hypergraph languages — Pshenitsyn, Tikhon. Censor-Hillel, Keren (ed.) et al., 52nd international colloquium on automata, languages, and programming, ICALP 2025, Aa [Zbl None, https://zbmath.org/8270229] (searched: universal enumerable composition languages)

### Zenodo: universal enumerable composition tables regular languages paths
- 2012 Controlled Pure Grammar Systems — Meduna, Alexander; Zemek, Petr [doi:10.3217/jucs-018-14-2024]
- 2002 Additive Distances and Quasi_Distances Between Words — Calude, Cristian S.; Salomaa, Kai; Yu, Sheng [doi:10.3217/jucs-008-02-0141]
- 2026 Reproducibility package for: Distinct conformational and interaction signatures of the FGFR1 V561M and N546K resistance-associated mutations: a multi-replicate molecular dynamics study — He, Jia [doi:10.5281/zenodo.22853570]
- 2003 Aspect Weaving Strategies — Piveta, Eduardo; Zancanella, Luiz [doi:10.3217/jucs-009-08-0970]
- 2018 STEM4you(th) project: The Astronomy course — Konstandinos Stefanidis; Georgios Bampasidis; Evangelia Panou [doi:10.5281/zenodo.1302374]
- 2002 Membrane Computing: The Power of (Rule) Creation — Arroyo, Fernando; Baranda, Angel; Castellanos, Juan [doi:10.3217/jucs-008-03-0369]
- 2018 Rasch data evaluating an astronomy course — Athanasios Verdis; Spryridon Kokkotas; Evi Panou [doi:10.5281/zenodo.1443244]
- 2018 Rasch analysis of a collection of Astronomy items — Athanasios Verdis; Spyridon Kokkotas; Evi Panou [doi:10.5281/zenodo.1469846]
- 1996 Remarks on Propagating Partition-Limited ETOL Systems — Fernau, Henning [doi:10.3217/jucs-002-11-0745]
- 1995 Conditional Tabled Eco-Grammar Systems — Csuhaj-Varju, Erzsebet; Paun, Gheorghe; Salomaa, Arto [doi:10.3217/jucs-001-05-0252]
- 2026 Undecidability of Hilbert lattice embeddability for finite orthomodular lattices — Higuchi, Joaquim Reizi [doi:10.5281/zenodo.25407202]
- 2026 Composition Tables — Ortega Avilés, Mayahuel [doi:10.5281/zenodo.21181584]
- 2026 INFINITY Image and Public Presence (D14.1) — Brizi, Francesca; Puglisi, Antonio [doi:10.5281/zenodo.19708332]
- 2026 COMPARATIVE DERIVATOLOGICAL TERMINOLOGY: ESTABLISHING CORRESPONDENCES — Gulimmatova Barchinoy; Olga Vladimirovna Shevtsova [doi:10.5281/zenodo.19663913]
- 2026 Analysis code for an exploratory microbiome-metabolome study of nasopharyngeal carcinoma — Chen, Long; Huang, Qiao; Tang, Jun [doi:10.5281/zenodo.25199379]
- 2002 Shuffle Decomposition of Regular Languages — Ito, Masami [doi:10.3217/jucs-008-02-0257]
- 2026 THE CONTEXTUAL PARADIGM OF FUNCTION WORDS IN CONTEMPORARY UZBEK: FUNCTIONAL CONVERGENCE AND SEMANTIC DIFFERENTIATION — Ibroximjonova, Saodat Salohitdin qizi [doi:10.5281/zenodo.25691840]
- 2026 Two-variable undecidability in free lattice-ordered groups — Lupini, Martino [doi:10.5281/zenodo.25213149]
- 2025 THE CATEGORY OF NUMBER IN ENGLISH AND UZBEK: A COMPARATIVE LINGUISTIC STUDY — Teshaboyeva, Nafisa; Khazratova, Zulfina [doi:10.5281/zenodo.17901979]
- 2025 Mathematical Language and Grammar (MLG): A Geometrodynamic Unification of Semiotic Systems via The Reality Framework — Yıldırım, Emirhan [doi:10.5281/zenodo.17058378]

### DataCite repositories (figshare/ResearchGate/ValencyHub/all DOIs): universal enumerable composition tables regular languages paths
- (no hits)

### Palomar registry (Lean-backed claims): universal enumerable composition tables regular languages paths
- (no hits)

### Hexagon (hexagonmath.org, single-word search, ranked by words matched): universal enumerable composition tables regular languages paths
- Dec 27, 2026 Universal tensor catalysis and exact catalyst spectra — David Ganz [hexagon:2612.09706] https://hexagonmath.org/2612.09706v1 (words 2/4: universal, enumerable)
- Dec 27, 2026 Universal Classification Complexity in Profinite and Homological Fibres — Luca Blanchi [hexagon:2612.09651] https://hexagonmath.org/2612.09651v1 (words 2/4: universal, enumerable)
- Dec 27, 2026 Universal Groups, Simplicial Seminorms and Bounded Cohomology — Luca Blanchi [hexagon:2612.09284] https://hexagonmath.org/2612.09284v2 (words 2/4: universal, enumerable)
- Dec 26, 2026 Decidable quadratics and universal plane cubics over localised number rings — Taoyu Zhu [hexagon:2612.08142] https://hexagonmath.org/2612.08142v1 (words 2/4: universal, enumerable)
- Dec 28, 2026 Nonlinear Bell-Jet and Sylvester-Schwarzian Differential-Algebraic Annihilators for Iterated Power Circuits and Sub-Quadratic Multi-Prime Order-Basis Reconstruction — T.J. Barton [hexagon:2612.09755] https://hexagonmath.org/2612.09755v1 (words 2/4: universal, composition)
- Dec 26, 2026 Nonrecursive degrees of self-maps of a single closed manifold — Eren Ercan [hexagon:2612.08436] https://hexagonmath.org/2612.08436v1 (words 2/4: universal, enumerable)
- Dec 26, 2026 The common two-block theory of three nonuniform degree orders — David Ganz [hexagon:2612.08169] https://hexagonmath.org/2612.08169v1 (words 2/4: universal, languages)
- Dec 26, 2026 Richard Dedekind, Ideals, Fields and Modules: Writings 1863–1905, from the first printings. AI-transcribed original text with an AI translation into English — Floris Alderliefste [hexagon:2612.07170] https://hexagonmath.org/2612.07170v1 (words 2/4: composition, languages)
- Dec 26, 2026 Luigi Bianchi, Lezioni sulla teoria dei gruppi continui finiti di trasformazioni (1903), the whole book. AI-transcribed original text with an AI translation into English — Floris Alderliefste [hexagon:2612.06533] https://hexagonmath.org/2612.06533v1 (words 2/4: composition, languages)
- Dec 23, 2026 The Computational Spectra of Isomorphic Test Algebras: Effective Presentations, Antichains and the Degrees of Satisfiability — David Ganz [hexagon:2612.06342] https://hexagonmath.org/2612.06342v1 (words 2/4: enumerable, languages)
- Dec 21, 2026 $\NPR\neq\PARR$, $\Sigma_2^{\RR}\neq\PARR$, and $\BIPR\neq\PARR$ — Samuel Everett [hexagon:2612.05562] https://hexagonmath.org/2612.05562v1 (words 2/4: universal, languages)
- Dec 20, 2026 Sophus Lie with Friedrich Engel, Theorie der Transformationsgruppen (Theory of Transformation Groups), volume II (1890). AI-transcribed original text with an AI translation into English — Floris Alderliefste [hexagon:2612.04999] https://hexagonmath.org/2612.04999v2 (words 2/4: composition, languages)

### AI-math GitHub trackers (trureturing/open-math-agents/JSP/solved-conjectures): universal enumerable composition tables regular languages paths
- (no hits)

### Public GitHub repositories and forks for universal enumerable composition tables regular languages paths
- (no hits)

### Lean repositories including README files for universal enumerable composition tables regular languages paths
- VladimirReshetnikov/ProveIt (2026-12-19) https://github.com/VladimirReshetnikov/ProveIt 
- gogoymh/meta-ontology-lean (2026-12-21) https://github.com/gogoymh/meta-ontology-lean Connect ontologies across communities, with Lean as a judge
- futurepaul/bitcoinmath (2026-12-27) https://github.com/futurepaul/bitcoinmath Open-source Lean 4 research monorepo: Bitcoin/elliptic-curve cryptography (secp256k1, NIST P-521, ECPP, Weil bounds), finite-field & multiplicative complexity, and Boolean/algebrai
- DiagonaLean/DiagonaLean (2026-12-12) https://github.com/DiagonaLean/DiagonaLean A Lean 4 library of many-one reductions for undecidable problems, built on Mathlib and Cslib.
- pure-algebra/lean4-nlp (2026-09-02) https://github.com/pure-algebra/lean4-nlp 
- rajathgadagkar/complexity-theory-lean (2026-12-14) https://github.com/rajathgadagkar/complexity-theory-lean Machine-checked proofs in computational complexity theory in pure Lean 4 (zero sorry, zero external dependencies)
- PalomarArchive/flengyel--CategoricalEssentialIncompleteness--ec03dec4ce63 (2026-12-20) https://github.com/PalomarArchive/flengyel--CategoricalEssentialIncompleteness--ec03dec4ce63 Lean formalization of Logical consequence and incompleteness in recursion categories
- BrunoTeheux/DiagonaLean (2026-12-19) https://github.com/BrunoTeheux/DiagonaLean A Lean 4 library of many-one reductions for undecidable problems, built on Mathlib and Cslib.
- holmesworcester/lean-quiet (2026-11-02) https://github.com/holmesworcester/lean-quiet 
- ssenge/LAIF (2026-12-28) https://github.com/ssenge/LAIF 
- sigilante/lean-ski (2026-12-28) https://github.com/sigilante/lean-ski 
- simon-dedeo/collatz-program (2026-08-04) https://github.com/simon-dedeo/collatz-program 
- drakestapleton/omega-principia (2026-12-22) https://github.com/drakestapleton/omega-principia Omega Principia — Pure-Omega Proof-Carrying Mathematical Discovery & Silicon Collider Engine
- sarveshkapre/discoveries (2026-12-28) https://github.com/sarveshkapre/discoveries An open record of AI-assisted scientific discoveries, mathematical proofs, counterexamples and novel research results, with reproducible evidence.
- joshlf/pnp (2026-12-22) https://github.com/joshlf/pnp Lean 4 formalization of constructive provability, certificates, and complexity-theoretic barriers around P vs. NP
- mischa-thisness/PhysProof-early (2026-12-20) https://github.com/mischa-thisness/PhysProof-early Historical 1st-gen PhysProof research archive (1,062 sessions, preserved public & unarchived) — succeeded by mischa-thisness/PhysProof (Lean 4.37, physproof.thisness.us).
- jacksundaynature/discrete-notes (2026-12-28) https://github.com/jacksundaynature/discrete-notes AI-produced research notes in discrete mathematics (not peer reviewed)
- praveenperera/bitcoinmath (2026-12-20) https://github.com/praveenperera/bitcoinmath Open-source Lean 4 research monorepo: Bitcoin/elliptic-curve cryptography (secp256k1, NIST P-521, ECPP, Weil bounds), finite-field & multiplicative complexity, and Boolean/algebrai
- dulcedu/bitcoinmath (2026-12-20) https://github.com/dulcedu/bitcoinmath Open-source Lean 4 research monorepo: Bitcoin/elliptic-curve cryptography (secp256k1, NIST P-521, ECPP, Weil bounds), finite-field & multiplicative complexity, and Boolean/algebrai
- octopus-sios/math-killer (2026-12-12) https://github.com/octopus-sios/math-killer Autonomous mathematical discovery — open conjectures settled, audited, and formally verified in Lean 4 by Octopus

### GitHub code and Markdown files for universal enumerable composition tables regular languages paths
- (no hits)

### arXiv: countable directed graphs simultaneous mapping degrees manifolds
- (no hits)

### OpenAlex: countable directed graphs simultaneous mapping degrees manifolds
- 1998 The classification of countable homogeneous directed graphs and countable homogeneous 𝑛-tournaments — Gregory L. Cherlin [doi:10.1090/memo/0621] (cited 50; Crossref fallback)
- 2002 A Ramsey theorem for countable homogeneous directed graphs — N.W. Sauer [doi:10.1016/s0012-365x(01)00448-4] (cited 5; Crossref fallback)
- 1997 THE REALIZABILITY OF DIRECTED GRAPHS WITH PRESCRIBED DEGREES —  [doi:10.1142/9789812831743_0006] (cited 0; Crossref fallback)
- ? Factor Graphs and Submap Simultaneous Localization and Mapping for Microbathymetry — James Vaughn [doi:10.23860/diss-vaughn-james-2015] (cited 1; Crossref fallback)
- 2006 Countable groups are mapping class groups of hyperbolic $3$-manifolds — Roberto Frigerio, Bruno Martelli [doi:10.4310/mrl.2006.v13.n6.a5] (cited 4; Crossref fallback)
- 2011 Averaging operator on countable directed graphs and its inversion formula — M. I. Graev, A. V. Koganov [doi:10.1134/s1064562411020396] (cited 0; Crossref fallback)
- 2021 Mapping the Federal Reserve's Reaction Function with Directed Acyclic Graphs — James Caton, Proma Gupta [doi:10.2139/ssrn.3949806] (cited 0; Crossref fallback)
- 2009 Random dense bipartite graphs and directed graphs with specified degrees — Catherine Greenhill, Brendan D. McKay [doi:10.1002/rsa.20273] (cited 15; Crossref fallback)
- 1983 Countable Usls — Manuel Lerman [doi:10.1007/978-3-662-21755-9_9] (cited 0; Crossref fallback)
- 1974 Gibbs states and Markov random fields on countable graphs —  [doi:10.1017/cbo9780511897122.005] (cited 0; Crossref fallback)
- 2017 Countable Usls —  [doi:10.1017/9781316717059.011] (cited 0; Crossref fallback)
- 1971 The Realizability of Directed Graphs with Prescribed Degrees —  [doi:10.1016/b978-0-7204-2362-4.50011-9] (cited 0; Crossref fallback)
- 2018 Amenability and unique ergodicity of automorphism groups of countable homogeneous directed graphs — MICHEAL PAWLIUK, MIODRAG SOKIĆ [doi:10.1017/etds.2018.84] (cited 8; Crossref fallback)
- 2017 Mapping degrees between spherical $ 3$-manifolds — D L Gonçalves, P Wong, X Zhao [doi:10.1070/sm8818] (cited 0; Crossref fallback)
- 1991 Conditions of strict exponential growth of the number of cycles in countable directed graphs — R F Galeeva, N I Chernov [doi:10.1070/rm1991v046n04abeh002814] (cited 0; Crossref fallback)

### TheoremSearch (theorem statements): countable directed graphs simultaneous mapping degrees manifolds
- 2023 arXiv:2202.03159v4 Proposition A.1: Let $M$ and $N$ be oriented closed connected manifolds of the same dimension. Then the set \[ \deg (M,N) \coloneqq \bigl \{ \deg f \bigm | f \in \map (M,N) \bigr \} \subset \mathbb{Z} \] of mapping degrees is recursively enumerable. — $L^2$-Betti numbers and computability of reals (Clara Loeh, Matthias Uschold) [similarity 0.66]
- 2022 arXiv:2105.12534v2 Lemma 4.17: For any countable graph $G$, there is a degree $\mathbf{c}\in \operatorname{Dark}$ so that $G_{\mathbf c}\cong G$ is isomorphic to a substructure of $H_{\bm {\iota }(\mathbf{c})}$ — On the structure of computable reducibility on equivalence relations of natural numbers (Uri Andrews, Daniel Belin, Luca San Mauro) [similarity 0.65]
- 2008 arXiv:0801.1946v3 Lemma 3.1: (1) Let $M$ and $N$ denote two closed oriented manifolds of the same dimension and let $p\colon \thinspace N'\to N$ be a finite covering of $N$. If $\c{D}(P,N')$ is finite for any closed manifold $P$ then the set $\c{D}(M,N)$ is finite.(2) If all manifolds inv — Finiteness of mapping degrees and ${\rm PSL}(2,{\R})$-volume on graph manifolds (Pierre Derbez, Shicheng Wang) [similarity 0.65]
- 2015 arXiv:1408.4107v2 Corollary 2.2: Let $\Gamma $~ be countable and either an algebraically closed graph, algebraically closed directed graph, or strongly algebraically closed bipartite graph. Let $\Omega $~ be, correspondingly, the countable universal graph, countable universal directed graph,  — Automorphism groups of countable algebraically closed graphs and endomorphisms of the random graph (Igor Dolinka, Robert D. Gray, Jillian D. McPhee) [similarity 0.65]
- 2010 arXiv:1007.4309v2 Lemma 5.12: The statements of Theorem \ref{tm:nw2} hold for countable graphs. — Elementary submodels in infinite combinatorics (Lajos Soukup) [similarity 0.63]
- 2025 arXiv:2511.06517v1 Proposition 3.4: There is a Borel map $F$ from the class of countable graphs without isolated vertices to the class of countable pointed reflexive graphs, such that for any countable connected graphs $\Gamma $ and $\Delta $, we have\[ \Gamma \preccurlyeq _1 \Delta \iff F(\Gamm — The epimorphism relation among countable groups is a complete analytic quasi-order (Su Gao, Feng Li, André Nies) [similarity 0.61]
- 2010 arXiv:1010.1638v1 Theorem 1.7: Let $N$ be closed orientable non-trivial graph manifold. Then $|\c{D}(M,N)|< \infty $ for any closed orientable 3-manifold $M$. — Finiteness of mapping degree sets for 3-manifolds (Pierre Derbez, Hongbin Sun, Shicheng Wang) [similarity 0.61]
- 2009 arXiv:0909.3489v1 Theorem 1.3: For each closed non-trivial graph manifold $N$ the set $\c{D}(M,N)$ of mapping degrees is finite for any $3$-manifold $M$. — Graph manifolds have virtually positive Seifert volume (Pierre Derbez, Shicheng Wang) [similarity 0.60]
- 2010 arXiv:1008.3062v2 Theorem 2.9: { \rm (\cite {Praeger1991})} Let $\Gamma $ be an infinite, connected, vertex and edge transitive directed graph with finite but unequal in- and out-valence. Then there is a graph epimorphism $\varphi $ from $\Gamma $ to the directed integer graph $ \mbox { \bf — Graphs, permutations and topological groups (Rognvaldur G. Moller) [similarity 0.60]
- 2023 arXiv:2308.07813v1 Proposition 1: If the map $f:M\to N$ is orientation-true, then $\deg f=\mathrm{Deg}\, f$. — Maximal degree of a map of surfaces (Andrey Ryabichev) [similarity 0.60]

### zbMATH Open: countable directed graphs simultaneous mapping degrees manifolds
- 2000 Proceedings of the 6th international conference on graph theory, Marseille-Luminy, France, August 28 -- September 2, 2000 — . Electronic Notes in Discrete Mathematics. 5. Amsterdam: Elsevier, approx. 92 papers (electronic) (2000). [Zbl 0974.00033, https://zbmath.org/1640611] (searched: countable directed simultaneous manifolds)

### Zenodo: countable directed graphs simultaneous mapping degrees manifolds
- 2026 Infinite big Ramsey degrees when a five-point hypertournament is forbidden — Shmalo, Yitzchak [doi:10.5281/zenodo.25582117]
- 2024 Various Degrees of Directed Single Valued Neutrosophic Graphs — V. Visalakshi; D. Keerthana; C. Rajapandiyan [doi:10.5281/zenodo.13989308]
- 2026 Erdős Problem 1174(i): Graphs up to λ_ω Admit a Level Decomposition: Erdős Problem 1174(i): a chromatic decomposition through λ_ω — Yu, Yi [doi:10.5281/zenodo.24731600]
- 2026 One Proof of All Three Cases of the Kannan–Tetali–Vempala Conjecture — Zhao, guangqian [doi:10.5281/zenodo.25166798]
- 2022 Lisbon Public Transport Network Graph — Aparicio, Joao Tiago; Henriques, Rui [doi:10.5281/zenodo.19074690]
- 2026 Erdős–Hajnal Problem 595: The Designated-Triangle Ramsey Property Forces an Uncountably Chromatic Link: Erdős–Hajnal Problem 595: Common-Apex and Countable-Part Necessary Conditions — Yu, Yi [doi:10.5281/zenodo.24765619]
- 2026 SCHUR RING STRUCTURES AND THE WEISFEILER–LEMAN ALGORITHM: AN ALGEBRAIC APPROACH TO DIRECT POWER GROUPS — Eze, Ifeoma Chiamaka; Nwosu, Kelechi Michael [doi:10.5281/zenodo.24104059]
- 2026 Erdős Problem 595: Counterexamples Contain an Induced K(n,n,𝔠⁺) for Every Finite n ≥ 2: Erdős Problem 595: A Necessary Complete Tripartite Subgraph in Any Counterexample — Yu, Yi [doi:10.5281/zenodo.24732895]
- 2016 The Enumeration Spectrum Hierarchy of α-families and Lowα Degrees — Faizrahmanov, Marat; Kalimullin, Iskander [doi:10.3217/jucs-022-07-0943]
- 2026 Erdős Problem 595 Counterexamples Require at Least One of Two Induced Complete Tripartite Shapes: Erdős Problem 595: A Two-Scale Box Criterion for Countable Triangle-Free Edge Covers — Yu, Yi [doi:10.5281/zenodo.24765530]
- 2026 Finite average degree is necessary for measurable unfriendly colourings — Shmalo, Yitzchak [doi:10.5281/zenodo.25157260]
- 2019 Application of latent heat Si PCM for CHP — Pan Vrettos; Nathan Levinson [doi:10.5281/zenodo.3554414]
- 2026 The critical window of preferential attachment without vertex growth — Shmalo, Yitzchak [doi:10.5281/zenodo.24708026]
- 2023 Betty: Enabling Large Scale GNN Training with Batch Level Graph Partitioning — Shuangyan yang; Minjia Zhang; Dong Li [doi:10.5281/zenodo.7439846]
- 2026 Connectivity of reinforced simple bipartite graphs — Shmalo, Yitzchak [doi:10.5281/zenodo.24712785]
- 2026 Which sets of integers are coalescence sets of finite Markov chains? — Shmalo, Yitzchak [doi:10.5281/zenodo.25627067]
- 2023 Kuramoto Networks with Infinitely Many Stable Equilibria — Davide, Sclosa [doi:10.5281/zenodo.8144228]
- 2026 Finite observations of joint actual ranges: a fixed negative chart approximated by positive charts — Higuchi, Joaquim Reizi [doi:10.5281/zenodo.25536092]
- 2026 Replication package for "Automatic layout of software architecture diagrams with the Sugiyama algorithm: an empirical study in industry" — Horna Silva, Fabio Ernesto; Liñian Sanchez, Fabian Enrique; Zárate Bocanegra, Jhony Alex [doi:10.5281/zenodo.23654422]
- 2020 Some Classes on Product of Intuitionistic Fuzzy Graphs — P. Karthick [doi:10.5281/zenodo.4067900]

### DataCite repositories (figshare/ResearchGate/ValencyHub/all DOIs): countable directed graphs simultaneous mapping degrees manifolds
- (no hits)

### Palomar registry (Lean-backed claims): countable directed graphs simultaneous mapping degrees manifolds
- (no hits)

### Hexagon (hexagonmath.org, single-word search, ranked by words matched): countable directed graphs simultaneous mapping degrees manifolds
- Dec 27, 2026 Simultaneous distance readings on random self-affine sets — Mark Gladden [hexagon:2612.09492] https://hexagonmath.org/2612.09492v1 (words 2/4: countable, simultaneous)
- Dec 27, 2026 Ilmanen's (1995) Multiplicity One Conjecture Holds for Surface Mean Curvature Flow in Bounded-Geometry 3-Manifolds Over Finite Time — Dave Goel [hexagon:2612.09201] https://hexagonmath.org/2612.09201v1 (words 2/4: countable, manifolds)
- Dec 28, 2026 Alternating symmetry, oriented circuits and exponential lower bounds — David Ganz [hexagon:2612.09950] https://hexagonmath.org/2612.09950v1 (words 2/4: directed, simultaneous)
- Dec 28, 2026 Pure Hadamard states and the observability of spatial topology — Sai Vemprala [hexagon:2612.09744] https://hexagonmath.org/2612.09744v1 (words 2/4: simultaneous, manifolds)
- Dec 27, 2026 Identifying additive feedback equations with correlated Gaussian noise — Ryan Saklad [hexagon:2612.09596] https://hexagonmath.org/2612.09596v1 (words 2/4: directed, simultaneous)
- Dec 27, 2026 Universal Groups, Simplicial Seminorms and Bounded Cohomology — Luca Blanchi [hexagon:2612.09284] https://hexagonmath.org/2612.09284v2 (words 2/4: simultaneous, manifolds)
- Dec 27, 2026 A sharp Hawaiian Whitehead theorem and compactified telescopes invisible to shrinking spheres — David Ganz [hexagon:2612.09268] https://hexagonmath.org/2612.09268v1 (words 2/4: countable, simultaneous)
- Dec 27, 2026 Meeting Principles, MAD Families, and the Katětov Order — Haoxuan Ye [hexagon:2612.08935] https://hexagonmath.org/2612.08935v1 (words 2/4: directed, simultaneous)
- Dec 26, 2026 Lieb–Schultz–Mattis Constraints Beyond Ground States and Low-Temperature Thermodynamics of Two-Dimensional Bose Metals — Kou Misaki [hexagon:2612.08659] https://hexagonmath.org/2612.08659v1 (words 2/4: simultaneous, manifolds)
- Dec 26, 2026 Local and Global C^0-Inextendibility of Inhomogeneous Asymptotically Kasner-Like and Fournodavlos--Luk Spacetimes — Toru Tanaka [hexagon:2612.08052] https://hexagonmath.org/2612.08052v1 (words 2/4: simultaneous, manifolds)
- Dec 26, 2026 An Infinite-Recursive Mathematical Framework for Endogenous Gravitational and Quantum Structures — Ace Huang [hexagon:2612.05327] https://hexagonmath.org/2612.05327v1 (words 2/4: countable, simultaneous)

### AI-math GitHub trackers (trureturing/open-math-agents/JSP/solved-conjectures): countable directed graphs simultaneous mapping degrees manifolds
- 1337isnot1337/solved-conjectures issue #156 [OPEN] (2026-11-21): Named conjecture research https://github.com/1337isnot1337/solved-conjectures/issues/156
- 1337isnot1337/solved-conjectures issue #1712 [OPEN] (2026-12-12): Bouchet’s conjecture https://github.com/1337isnot1337/solved-conjectures/issues/1712
- lefttosolve2/open-math-agents PR #244605 [CLOSED] (2026-12-10, closed:2026-12-20): Erdos128.erdos_128.R4 https://github.com/lefttosolve2/open-math-agents/pull/244605
- 1337isnot1337/solved-conjectures issue #1138 [OPEN] (2026-11-28): Shared screening list of open Erdős problems not yet worked here https://github.com/1337isnot1337/solved-conjectures/issues/1138

### Public GitHub repositories and forks for countable directed graphs simultaneous mapping degrees manifolds
- (no hits)

### Lean repositories including README files for countable directed graphs simultaneous mapping degrees manifolds
- TauCetiProject/TauCetiRoadmap (2026-12-28) https://github.com/TauCetiProject/TauCetiRoadmap Human-controlled roadmaps for Tau Ceti, an AIs-welcome Lean library downstream of Mathlib.
- joshsmith-tauceti-test/TauCetiTrialRoadmap (2026-12-01) https://github.com/joshsmith-tauceti-test/TauCetiTrialRoadmap Trial project copy
- Toolbloxindex/solved-problems (2026-12-28) https://github.com/Toolbloxindex/solved-problems 
- pimotte-agent/TauCetiRoadmap (2026-11-28) https://github.com/pimotte-agent/TauCetiRoadmap Human-controlled roadmaps for Tau Ceti, an AIs-welcome Lean library downstream of Mathlib.
- Jonahex-2/TauCetiRoadmap (2026-12-14) https://github.com/Jonahex-2/TauCetiRoadmap Human-controlled roadmaps for Tau Ceti, an AIs-welcome Lean library downstream of Mathlib.
- gotrevor/TauCetiRoadmap (2026-11-29) https://github.com/gotrevor/TauCetiRoadmap Human-controlled roadmaps for Tau Ceti, an AIs-welcome Lean library downstream of Mathlib.
- bwebste/TauCetiRoadmap (2026-12-27) https://github.com/bwebste/TauCetiRoadmap Human-controlled roadmaps for Tau Ceti, an AIs-welcome Lean library downstream of Mathlib.
- chrisromanmiller/TauCetiRoadmap (2026-12-21) https://github.com/chrisromanmiller/TauCetiRoadmap Human-controlled roadmaps for Tau Ceti, an AIs-welcome Lean library downstream of Mathlib.
- CrabBucket/TauCetiRoadmap (2026-12-01) https://github.com/CrabBucket/TauCetiRoadmap Human-controlled roadmaps for Tau Ceti, an AIs-welcome Lean library downstream of Mathlib.
- ouboub/TauCetiRoadmap-ub (2026-11-28) https://github.com/ouboub/TauCetiRoadmap-ub Human-controlled roadmaps for Tau Ceti, an AIs-welcome Lean library downstream of Mathlib.
- Deicyde/TauCetiRoadmap (2026-12-08) https://github.com/Deicyde/TauCetiRoadmap Human-controlled roadmaps for Tau Ceti, an AIs-welcome Lean library downstream of Mathlib.
- hongchaofei/TauCetiRoadmap (2026-12-01) https://github.com/hongchaofei/TauCetiRoadmap Human-controlled roadmaps for Tau Ceti, an AIs-welcome Lean library downstream of Mathlib.
- elorist/TauCetiRoadmap (2026-12-04) https://github.com/elorist/TauCetiRoadmap Human-controlled roadmaps for Tau Ceti, an AIs-welcome Lean library downstream of Mathlib.
- chris-dare-dev/TauCetiRoadmap (2026-12-17) https://github.com/chris-dare-dev/TauCetiRoadmap Human-controlled roadmaps for Tau Ceti, an AIs-welcome Lean library downstream of Mathlib.
- rotem4997/TauCetiRoadmap (2026-12-23) https://github.com/rotem4997/TauCetiRoadmap Human-controlled roadmaps for Tau Ceti, an AIs-welcome Lean library downstream of Mathlib.
- weiwensangsang/TauCetiRoadmap (2026-12-07) https://github.com/weiwensangsang/TauCetiRoadmap Human-controlled roadmaps for Tau Ceti, an AIs-welcome Lean library downstream of Mathlib.
- julianAI-bot/TauCetiRoadmap (2026-12-27) https://github.com/julianAI-bot/TauCetiRoadmap Human-controlled roadmaps for Tau Ceti, an AIs-welcome Lean library downstream of Mathlib.
- wilg/TauCetiRoadmap (2026-12-04) https://github.com/wilg/TauCetiRoadmap Human-controlled roadmaps for Tau Ceti, an AIs-welcome Lean library downstream of Mathlib.
- robin-carlier/TauCetiRoadmap (2026-12-12) https://github.com/robin-carlier/TauCetiRoadmap Human-controlled roadmaps for Tau Ceti, an AIs-welcome Lean library downstream of Mathlib.
- SmwYin/TauCetiRoadmap (2026-12-04) https://github.com/SmwYin/TauCetiRoadmap Human-controlled roadmaps for Tau Ceti, an AIs-welcome Lean library downstream of Mathlib.

### GitHub code and Markdown files for countable directed graphs simultaneous mapping degrees manifolds
- (no hits)

### arXiv: universal countable manifold domination mapping degree sets
- (no hits)

### OpenAlex: universal countable manifold domination mapping degree sets
- 2017 A Theorem on Countable Ordered Sets with an Application to Universal Graphs — Péter Komjáth [doi:10.1017/9781316756140.021] (cited 0; Crossref fallback)
- 1974 Gibbs states on countable sets —  [doi:10.1017/cbo9780511897122.006] (cited 0; Crossref fallback)
- 1995 Universal maps and absorbing sets in the classes of countable-dimensional spaces — M. Zarichnyi [doi:10.30970/ms.4.1.85-94] (cited 0; Crossref fallback)
- 1986 Countable Dimensional Universal Sets — Roman Pol [doi:10.2307/2000467] (cited 7; Crossref fallback)
- 1986 Countable-dimensional universal sets — Roman Pol [doi:10.1090/s0002-9947-1986-0849478-7] (cited 0; Crossref fallback)
- 2015 Probabilistic evaluations: A universal representation for preferences over countable sets — Vicki Knoblauch [doi:10.1016/j.jmateco.2015.01.004] (cited 0; Crossref fallback)
- 2021 Countable sets versus sets that are countable in reverse mathematics — Sam Sanders [doi:10.3233/com-210313] (cited 4; Crossref fallback)
- 2017 Strong domination by countable and second countable spaces — V.V. Tkachuk [doi:10.1016/j.topol.2017.06.011] (cited 7; Crossref fallback)
- 2019 Universal Entire Functions That Define Order Isomorphisms of Countable Real Sets — P. M. Gauthier [doi:10.4153/s0008439519000158] (cited 0; Crossref fallback)
- 1970 A Mapping Theorem for Countable Well-Ordered Sets — B. Rotman [doi:10.1112/jlms/2.part_3.509] (cited 3; Crossref fallback)
- 1988 On linearly ordered sets and permutation groups of countable degree — Hans Läuchli, Peter M. Neumann [doi:10.1007/bf01620766] (cited 5; Crossref fallback)
- 1974 Gibbs states and Markov random fields on countable graphs —  [doi:10.1017/cbo9780511897122.005] (cited 0; Crossref fallback)
- 2020 Classification of Efficient Total Domination Sets of Circulant Graphs of Degree 5 — Young Soo Soo Kwon, Moo Young Young Sohn [doi:10.3390/sym12121944] (cited 1; Crossref fallback)
- 2024 Finite sets containing zero are mapping degree sets — Cristina Costoya, Vicente Muñoz, Antonio Viruel [doi:10.1016/j.aim.2024.109942] (cited 1; Crossref fallback)
- 1976 On the existence of entire functions mapping countable dense sets onto each other — J.W Nienhuys, J.G.F Thiemann [doi:10.1016/1385-7258(76)90073-1] (cited 6; Crossref fallback)

### TheoremSearch (theorem statements): universal countable manifold domination mapping degree sets
- 2023 arXiv:2202.03159v4 Proposition A.1: Let $M$ and $N$ be oriented closed connected manifolds of the same dimension. Then the set \[ \deg (M,N) \coloneqq \bigl \{ \deg f \bigm | f \in \map (M,N) \bigr \} \subset \mathbb{Z} \] of mapping degrees is recursively enumerable. — $L^2$-Betti numbers and computability of reals (Clara Loeh, Matthias Uschold) [similarity 0.66]
- 2023 arXiv:2303.11922v2 Theorem 2.2: For each $n\in \mathbb {N}$ and $k\geq 3$, every mapping degree set $A$ of $n$-manifolds is the mapping degree set of some $(n+k)$-manifolds. Moreover there are infinitely many pairs of $(n+k)$ manifolds realising $A$. The same is true for self-mapping degree  — On the realisation problem for mapping degree sets (Christoforos Neofytidis, Hongbin Sun, Ye Tian) [similarity 0.63]
- 2008 arXiv:0801.1946v3 Lemma 3.1: (1) Let $M$ and $N$ denote two closed oriented manifolds of the same dimension and let $p\colon \thinspace N'\to N$ be a finite covering of $N$. If $\c{D}(P,N')$ is finite for any closed manifold $P$ then the set $\c{D}(M,N)$ is finite.(2) If all manifolds inv — Finiteness of mapping degrees and ${\rm PSL}(2,{\R})$-volume on graph manifolds (Pierre Derbez, Shicheng Wang) [similarity 0.63]
- 2025 arXiv:2505.16285v1 Theorem B: \cite [Theorem 2.3]{NSTWW} For each positive integer $n\ne 1, 2, 4, 5$, every finite set of integers containing $0$ is the mapping degree set of a pair of $n$-manifolds. — Maps between circle bundles: Fiber-preserving, Finiteness and Realization of mapping degree sets (Christoforos Neofytidis, Hongbin Sun, Ye Tian) [similarity 0.63]
- 2019 arXiv:1807.10326v2 Lemma B.3: Suppose that a subset $S$ of a metric space $Y$ is contained in the union of the images of a countable collection of maps $\varphi _n:U_n\to Y$, where each $U_n$ is a $\sigma $-compact topological manifold of dimension $\le d$, and either\begin{itemize} \setle — Relating VFCs on thin compactifications (Eleny-Nicoleta Ionel, Thomas H. Parker) [similarity 0.62]
- 2023 arXiv:2303.11922v2 Theorem 2.3: For each positive integer $n\ne 1, 2, 4, 5$, every finite set of integers containing $0$ is the mapping degree set of some $n$-manifolds.For each positive integer $n\ne 1, 2$, every finite multiplicative set containing $\{ 0,1 \} $ is the self-mapping degree s — On the realisation problem for mapping degree sets (Christoforos Neofytidis, Hongbin Sun, Ye Tian) [similarity 0.62]
- 2022 arXiv:2109.13790v2 Theorem 1.11: Given a sequence of integers $1\le d_1 \leq d_2 \leq \cdots \leq d_l$, there exist closed oriented manifolds $M$ and $N$ such that\[ D(M,N)=\{ 0,1\} \cup \biggl\{ \prod _{j\in S}d_j \ |\ \emptyset \ne S\subseteq \{ 1,2,...,l\} \biggl\} . \] — Realising sets of integers as mapping degree sets (Christoforos Neofytidis, Shicheng Wang, Zhongzi Wang) [similarity 0.61]
- 2025 arXiv:1911.06457v6 Lemma 2.3: Let $(f,M,m_1)$ be a non-singular system ($m_1 (A)=0 \Rightarrow m_1 (f^{-1}(A))=0$, where $M$ is a compact and connected manifold and suppose that $m_1$ be absolutely continuous with respect to Lebesgue. Suppose that $f:M\to M$ a local homeomorphism with degr — Hölder regularity and exponential decay of correlations for a class of piecewise partially hyperbolic maps (Rafael Bilbao, Ricardo Bioni, Rafael Lucena) [similarity 0.60]
- 2025 arXiv:2505.16285v1 Theorem C (Realization Theorem): For every finite set $A$ of integers containing 0 and each integer $n>2$, there exist closed, oriented $n$-manifolds $M$ and $N$ such that $D(M,N)=A$. — Maps between circle bundles: Fiber-preserving, Finiteness and Realization of mapping degree sets (Christoforos Neofytidis, Hongbin Sun, Ye Tian) [similarity 0.60]
- 2018 arXiv:1507.03531v2 Lemma 3.32: Let $X$ and $Y$ be definably locally compact, ${\mathbf J}$-bounded manifolds of positive dimension $n$ which are orientable. Suppose that $X$ is definably compact. Let $V$ be a definable open subset of $Y$. Then the following holds.\begin{enumerate} \item Let — On the o-minimal Hilbert's fifth problem (Mario J. Edmundo, Marcello Mamino, Luca Prelli) [similarity 0.60]

### zbMATH Open: universal countable manifold domination mapping degree sets
- (no hits)

### Zenodo: universal countable manifold domination mapping degree sets
- 2026 Topological isomorphism of abelian non-Archimedean Polish groups — Lupini, Martino [doi:10.5281/zenodo.24596891]
- 2016 The Enumeration Spectrum Hierarchy of α-families and Lowα Degrees — Faizrahmanov, Marat; Kalimullin, Iskander [doi:10.3217/jucs-022-07-0943]
- 2005 Ergodic properties of rational mappings with large topological degree — Guedj, Vincent [doi:10.4007/annals.2005.161.1589]
- 2025 Countably regular good spaces and almost Cκ-spaces — Hayati, Arash; Namdari, Mehrdad; Soltanpour, Somayeh [doi:10.4995/agt.2025.22006]
- 2026 Conull restrictions of countable Borel equivalence relations — Lupini, Martino [doi:10.5281/zenodo.25061137]
- 2026 CERTAIN PROPERTIES OF SETS OF TYPE FΣ AND GΔ IN METRIC AND TOPOLOGICAL SPACES — Abdirakhmonova, Ra'no Eshqobilovna; Laylo, Abdivayetova [doi:10.5281/zenodo.25088332]
- 2018 EXPLORING PRE-SERVICE MATHEMATICS TEACHERS' UNDERSTANDINGS OF COUNTABILITY AND INFINITY IN WEBQUEST BASED LEARNING ENVIRONMENT — Sevda Göktepe Yildiz; Seda Göktepe Körpeoğlu [doi:10.5281/zenodo.1403724]
- 2025 EQUIVALENCE PROCESS USING ZERMELO'S WELL-ORDERING THEOREM IN FINITE AND INFINITE SETS — Salvador Loria, Lester V. Gonzales, Christopher M. Bal-ut, Michelle O. Serafin, May Ann A. Acera [doi:10.5281/zenodo.17789662]
- 2026 How many peaks can a bounded-degree domination polynomial have? — Anonymous [doi:10.5281/zenodo.24733204]
- 2026 COMPUTING INVERSE DOMINATION AND INVERSE TOTAL DOMINATION NUMBERS OF SIERPIŃSKI STAR GRAPHS — Putri, Siti Rahmawati; Firmansyah, Muhammad Rizky [doi:10.5281/zenodo.24104947]
- 2025 On Degree Dominating Functions in Graphs — V. Thukarama [doi:10.35940/ijrte.B8250.14020725]
- 2026 Invariant countable uniformization for equality of countable sets and actions of closed subgroups of S∞ — Shmalo, Yitzchak [doi:10.5281/zenodo.25672638]
- 2026 The Borel complexity of boundaries in $\ell^1$-homology — Lupini, Martino [doi:10.5281/zenodo.24614432]
- 2026 Tone Theory and Mirzakhani Riemann Surface Volume Polynomials — SANTANA, Anthony [doi:10.5281/zenodo.22136704]
- 2026 Tone Theory and Mirzakhani Spacetime Lattices — Santana, Anthony [doi:10.5281/zenodo.22178798]
- 2026 Tone Theory and Mirzakhani Large Hyperbolas — SANTANA, Anthony [doi:10.5281/zenodo.22167339]
- 2026 Tone Theory and the Mirzakhani Invariant Boundary — SANTANA, Anthony [doi:10.5281/zenodo.22181901]
- 2023 DOMINATION NIRMALA INDICES OF GRAPHS — V.R.Kulli [doi:10.5281/zenodo.8095135]
- 2026 Optimal Domination in Periodically Perforated Graphs — Bakhodirkhodzhaev, Timur [doi:10.5281/zenodo.25152206]
- 2026 Domination and Enumeration in Perforated Block Grids — Bakhodirkhodzhaev, Timur [doi:10.5281/zenodo.25166348]

### DataCite repositories (figshare/ResearchGate/ValencyHub/all DOIs): universal countable manifold domination mapping degree sets
- (no hits)

### Palomar registry (Lean-backed claims): universal countable manifold domination mapping degree sets
- (no hits)

### Hexagon (hexagonmath.org, single-word search, ranked by words matched): universal countable manifold domination mapping degree sets
- Dec 17, 2026 Mapping degrees to the Heisenberg manifold and undecidability of three-manifold domination — Xuyang Peng [hexagon:2612.03117] https://hexagonmath.org/2612.03117v1 (words 2/4: manifold, domination)
- Dec 27, 2026 Universal Classification Complexity in Profinite and Homological Fibres — Luca Blanchi [hexagon:2612.09651] https://hexagonmath.org/2612.09651v1 (words 2/4: universal, manifold)
- Dec 27, 2026 An exact finite-order repair of a total domination conjecture: Distances from minimum-degree vertices in graphs of girth at least five — Divyansh Tiwari [hexagon:2612.09346] https://hexagonmath.org/2612.09346v1 (words 2/4: universal, domination)
- Dec 27, 2026 Universal Groups, Simplicial Seminorms and Bounded Cohomology — Luca Blanchi [hexagon:2612.09284] https://hexagonmath.org/2612.09284v2 (words 2/4: universal, manifold)
- Dec 27, 2026 Ilmanen's (1995) Multiplicity One Conjecture Holds for Surface Mean Curvature Flow in Bounded-Geometry 3-Manifolds Over Finite Time — Dave Goel [hexagon:2612.09201] https://hexagonmath.org/2612.09201v1 (words 2/4: countable, manifold)
- Dec 26, 2026 The closed geodesic problem for non-aspherical manifolds — Yi Wang [hexagon:2612.08712] https://hexagonmath.org/2612.08712v1 (words 2/4: universal, manifold)
- Dec 26, 2026 Universal Minimizer Spaces for Finite Tree-Density Functionals — requirebuzz [hexagon:2612.08611] https://hexagonmath.org/2612.08611v1 (words 2/4: universal, countable)
- Dec 26, 2026 Nonrecursive degrees of self-maps of a single closed manifold — Eren Ercan [hexagon:2612.08436] https://hexagonmath.org/2612.08436v1 (words 2/4: universal, manifold)
- Dec 25, 2026 Target-Set Discharging and Capped Packing for {2}-Domination in Planar and Degenerate Graph Products — James Kurz [hexagon:2612.07587] https://hexagonmath.org/2612.07587v1 (words 2/4: universal, domination)
- Dec 14, 2026 Time-Varying Wave Absorption and Broadband Matching Obey Exact Universal Causal Limits — Dave Goel [hexagon:2612.01883] https://hexagonmath.org/2612.01883v2 (words 2/4: universal, domination)
- Dec 13, 2026 Strong Modulus Marcus Inequality and Sub-Pate Permanental Domination for Rank-One Diagonal Block Matrices Across All m >= 1, k >= 3 — Samuil Petkov [hexagon:2612.01706] https://hexagonmath.org/2612.01706v1 (words 2/4: universal, domination)
- Dec 28, 2026 Hoare Logic for Imp/While Programs in Lean 4: Soundness, Weakest Liberal Preconditions, Cook-Style Relative Completeness, and Total Correctness — Jaden Wong [hexagon:2612.09876] https://hexagonmath.org/2612.09876v1 (words 2/4: universal, countable)
- Dec 27, 2026 Isomorphism and Factor Relations at Fixed Sofic Entropy Profiles — Luca Blanchi [hexagon:2612.09722] https://hexagonmath.org/2612.09722v1 (words 2/4: universal, countable)
- Dec 27, 2026 One analytic spin chain and all stationary continuous path laws on the three-torus — Nth Research Collective, Ian D'Ambrosio [hexagon:2612.09197] https://hexagonmath.org/2612.09197v1 (words 2/4: universal, manifold)
- Dec 27, 2026 The inverse-square critical jump and field inequalities for random clusters below weight two — Mark Gladden [hexagon:2612.09155] https://hexagonmath.org/2612.09155v1 (words 2/4: universal, countable)
- Dec 26, 2026 A single window for STFT phase retrieval on every affine lattice — Yibo Peng, Haotian Tang, Zhihao Zheng [hexagon:2612.08525] https://hexagonmath.org/2612.08525v2 (words 2/4: universal, countable)
- Dec 20, 2026 Approach-Set Maximal Operators and Three-Dimensional Power Weights — Linh V. H. Le [hexagon:2612.04617] https://hexagonmath.org/2612.04617v2 (words 2/4: universal, domination)
- Dec 15, 2026 Matrix balancing in every norm: positive multipliers and sharp Schatten discrepancy — Eren Ercan [hexagon:2612.02167] https://hexagonmath.org/2612.02167v1 (words 2/4: universal, domination)

### AI-math GitHub trackers (trureturing/open-math-agents/JSP/solved-conjectures): universal countable manifold domination mapping degree sets
- (no hits)

### Public GitHub repositories and forks for universal countable manifold domination mapping degree sets
- (no hits)

### Lean repositories including README files for universal countable manifold domination mapping degree sets
- SauersML/group-approximation (2026-12-21) https://github.com/SauersML/group-approximation 
- Toolbloxindex/solved-problems (2026-12-28) https://github.com/Toolbloxindex/solved-problems 
- ssenge/LAIF (2026-12-28) https://github.com/ssenge/LAIF 
- Edward388/problem-web (2026-12-28) https://github.com/Edward388/problem-web A web of open problems across every field (yoonsulee.org/problems).
- synth-laboratories/rl (2026-12-28) https://github.com/synth-laboratories/rl FrontierRL · Reinforcement learning questions, published solutions and source records

### GitHub code and Markdown files for universal countable manifold domination mapping degree sets
- (no hits)

### Works citing 2303.11922 (Crossref keyword candidates, OpenAlex rate limited; these establish neither citation nor authorship)
- 2024 On the realisation problem for mapping degree sets — Christoforos Neofytidis, Hongbin Sun, Ye Tian [doi:10.1090/proc/16712] (cited 2; Crossref fallback)
- 2024 Finite sets containing zero are mapping degree sets — Cristina Costoya, Vicente Muñoz, Antonio Viruel [doi:10.1016/j.aim.2024.109942] (cited 1; Crossref fallback)
- 2023 Realising sets of integers as mapping degree sets — Christoforos Neofytidis, Shicheng Wang, Zhongzi Wang [doi:10.1112/blms.12813] (cited 4; Crossref fallback)
- 2026 RESTRICTION ON MINIMUM DEGREE IN THE CONTRACTIBLE SETS PROBLEM — N. A. Karol [doi:10.1007/s10958-026-08362-x] (cited 0; Crossref fallback)
- 2026 Maps between circle bundles: fiber-preserving, finiteness and realization of mapping degree sets — Christoforos Neofytidis, Hongbin Sun, Ye Tian [doi:10.1007/s00209-026-04156-8] (cited 0; Crossref fallback)
- 2026 levelSets: Ray-Based Mapping and Visualization of Level Sets (Excursion Sets) — Richard Raubertas [doi:10.32614/cran.package.levelsets] (cited 0; Crossref fallback)
- 2024 The fuzzy degree of nondensifiability and applications — G. García, G. Mora [doi:10.1016/j.fss.2024.108900] (cited 4; Crossref fallback)
- 2023 Regular Sets in Circulant Graphs with Degree 3 — Xiaomeng Wang, Yu-Xia Hao [doi:10.2139/ssrn.4503375] (cited 0; Crossref fallback)
- 2025 Review of Structured-Degree Uncertain Sets: Vector-, Matrix-, and Tensor-Valued Membership — Takaaki Fujita [doi:10.20944/preprints202512.2585.v1] (cited 0; Crossref fallback)
- 2026 Beyond Pathway Boundaries: A Degree-Aware Network Clustering Test for Gene Sets — Bryan Queme, Paul Marjoram, Huaiyu Mi [doi:10.64898/2026.05.04.722765] (cited 0; Crossref fallback)
- 2026 Modular indistinguishability: The aggregation problem — M.D.M. Bibiloni-Femenias, O. Valero [doi:10.1016/j.fss.2025.109679] (cited 1; Crossref fallback)
- 2026 Independent sets in K6-free graphs with large degree — Jeremy Lyle [doi:10.1016/j.disc.2025.114941] (cited 0; Crossref fallback)
- 2025 The Concept of Progressive Realisation —  [doi:10.5040/9781509982509.ch-002] (cited 0; Crossref fallback)
- 2023 Optimal allocation problem under uncertainty modeled by extended fuzzy intervals — Jaroslav Ramík [doi:10.1016/j.fss.2023.03.004] (cited 1; Crossref fallback)
- 2023 An answer to an open problem on convolution lattices — Zhi-qiang Liu [doi:10.1016/j.fss.2023.108631] (cited 5; Crossref fallback)
- 2025 Adjustment of Operational Parameters and Realisation of Hidden Exergetic Potential in a Gas Engine Driven Polyvalent Absorption Heat Pump System Via Thermal Sensitivity Mapping — Gábor L. Szabó, Szabolcs Józsa, Béla Bodó [doi:10.2139/ssrn.5360370] (cited 0; Crossref fallback)
- 2023 Sets of special subvarieties of bounded degree — David Urbanik [doi:10.1112/s0010437x23007029] (cited 2; Crossref fallback)
- 2023 Bankruptcy problem under uncertainty of claims and estate — Jaroslav Ramík, Milan Vlach [doi:10.1016/j.fss.2022.06.023] (cited 3; Crossref fallback)
- 2023 The slightly altruistic equilibrium in the one-leader-follower games with fuzzy mapping — Lang Mao, YanLong Yang [doi:10.1016/j.fss.2023.108651] (cited 1; Crossref fallback)
- 2025 Complementary degree equitable sets in graphs — L. Muthusubramanian, Raman Sundareswaran, V. Swaminathan [doi:10.5269/bspm.75317] (cited 0; Crossref fallback)
- 2023 Applications of λ-dominance degree based rough sets in conflict problems — Noor Rehman, Abbas Ali, Peide Liu [doi:10.21203/rs.3.rs-2788324/v1] (cited 0; Crossref fallback)
- 2024 Problem of Optimal Area Monitoring and Universal Motion Stabilisation System for its Practical Realisation — Askhat Diveev, Elena Sofronova [doi:10.1109/codit62066.2024.10708355] (cited 0; Crossref fallback)
- 2024 Separable programming problem with bipolar max-T fuzzy relation equation constraints — Ali Abbasi Molai [doi:10.1016/j.fss.2024.108944] (cited 1; Crossref fallback)
- 2023 Large Independent Sets on Random d-Regular Graphs with Fixed Degree d — Raffaele Marino, Scott Kirkpatrick [doi:10.3390/computation11100206] (cited 6; Crossref fallback)
- 2026 Grey water footprint dynamic fuzzy clustering predictive model based on normal fuzzy numbers and Riemann closeness degree — Zhili Huang, Yuehui Chen, Qinglin Li [doi:10.1016/j.fss.2026.110065] (cited 0; Crossref fallback)

### Later works of first author of 2303.11922 (Crossref keyword candidates; these establish neither authorship nor relevance)
- author: Christoforos Neofytidis (Crossref fallback), works from 2023 matching each query:
- [universal enumerable composition tables regular languages paths] 2026 Thermodynamics and Kinetics of Ga Surface Segregation in Cu–Ga Nanoparticles across Composition and Particle Size — Christoforos Eseroglou, Linus C. Erhard, Aleix Comas-Vives [doi:10.26434/chemrxiv.15010807/v1] (cited 0; Crossref fallback)
- [universal enumerable composition tables regular languages paths] 2025 Estimating Commonsense Scene Composition on Belief Scene Graphs — Mario A.V. Saucedo, Vignesh Kottayam Viswanathan, Christoforos Kanellakis [doi:10.1109/icra55743.2025.11127920] (cited 2; Crossref fallback)
- [universal enumerable composition tables regular languages paths] 2025 Tribulus terrestris failed to improve exercise performance and body composition following a detraining period — Leila Ataei, Christoforos D. Giannaki, Christos Petrou [doi:10.1007/s11332-024-01309-2] (cited 2; Crossref fallback)
- [universal enumerable composition tables regular languages paths] 2026 Phonologically-aware Automatic Speech Recognition Evaluation of Low-Resource Languages: The Case of Basque Dialects — Christoforos Souganidis, Asier Herranz, Ibon Saratxaga [doi:10.63317/262fznwr54us] (cited 0; Crossref fallback)
- [universal enumerable composition tables regular languages paths] 2025 746 Post-transcriptional modulation of tapasin: Novel mechanisms driving immune escape, metastasis and tumor-immune cell crosstalk in melanoma — Yuan Wang, Chiara Massa, Anja Mueller [doi:10.1136/jitc-2025-sitc2025.0746] (cited 0; Crossref fallback)
- [universal enumerable composition tables regular languages paths] 2024 Exploring the Dynamic Relationship between the Gut Microbiome and Body Composition across the Human Lifespan: A Systematic Review — Ifigeneia Komodromou, Eleni Andreou, Angelos Vlahoyiannis [doi:10.3390/nu16050660] (cited 33; Crossref fallback)
- [universal enumerable composition tables regular languages paths] 2024 Evaluating the evening carbohydrate dilemma: the effect of within-the-day carbohydrate periodization on body composition and physical fitness — Angelos Vlahoyiannis, Eleni Andreou, George Aphamis [doi:10.1007/s00394-024-03540-6] (cited 2; Crossref fallback)
- [universal enumerable composition tables regular languages paths] 2024 Saponin and Phenolic Composition and Assessment of Biological Activities of Saponaria officinalis L. Root Extracts — Despina Charalambous, Michalis Christoforou, Krystallo Christou [doi:10.3390/plants13141982] (cited 16; Crossref fallback)
- [universal enumerable composition tables regular languages paths] 2024 Effects of Supplementation with Omega-3 and Omega-6 Polyunsaturated Fatty Acids and Antioxidant Vitamins, Combined with High-Intensity Functional Training, on Exercise Performance and Body Composition: A Randomized, Double-Blind, Placebo-Controlled Trial — Georgios Posnakidis, Christoforos D. Giannaki, Vassilis Mougios [doi:10.3390/nu16172914] (cited 12; Crossref fallback)
- [universal enumerable composition tables regular languages paths] 2025 Association of the composition of the bone marrow tumor microenvironment in BCR::ABL1-negative myeloproliferative neoplasms with IFN-γ signaling and driver mutations — Marcus Bauer, Christoforos Vaxevanis, Nadja Jaekel [doi:10.1038/s41375-025-02706-3] (cited 7; Crossref fallback)
- [universal enumerable composition tables regular languages paths] 2024 Speech Technologies in the ILENIA Project: Generating Resources to Develop Voice Applications in the Official Languages of Spain — Baybars Külebi, Inma Hernáez, Elisa Fernández Rei [doi:10.21437/iberspeech.2024-60] (cited 0; Crossref fallback)
- [countable directed graphs simultaneous mapping degrees manifolds] 2023 On a problem of Hopf for circle bundles over aspherical manifolds with hyperbolic fundamental groups — Christoforos Neofytidis [doi:10.2140/agt.2023.23.3205] (cited 5; Crossref fallback)
- [countable directed graphs simultaneous mapping degrees manifolds] 2024 Endomorphisms of mapping tori — Christoforos Neofytidis [doi:10.1090/tran/9203] (cited 1; Crossref fallback)
- [countable directed graphs simultaneous mapping degrees manifolds] 2023 Realising sets of integers as mapping degree sets — Christoforos Neofytidis, Shicheng Wang, Zhongzi Wang [doi:10.1112/blms.12813] (cited 4; Crossref fallback)
- [countable directed graphs simultaneous mapping degrees manifolds] 2026 Maps between circle bundles: fiber-preserving, finiteness and realization of mapping degree sets — Christoforos Neofytidis, Hongbin Sun, Ye Tian [doi:10.1007/s00209-026-04156-8] (cited 0; Crossref fallback)
- [countable directed graphs simultaneous mapping degrees manifolds] 2024 On the realisation problem for mapping degree sets — Christoforos Neofytidis, Hongbin Sun, Ye Tian [doi:10.1090/proc/16712] (cited 2; Crossref fallback)
- [countable directed graphs simultaneous mapping degrees manifolds] 2025 Shadow Banning in Directed Graphs for Fault-Tolerant Averaging — Christoforos N. Hadjicostis, Alejandro D. Domínguez-García [doi:10.23919/ecc65951.2025.11187028] (cited 1; Crossref fallback)
- [countable directed graphs simultaneous mapping degrees manifolds] 2025 Average Consensus Over Time-Varying Directed Graphs With Broadcast Communication — Gabriele Oliva, Andrea Gasparri, Christoforos N. Hadjicostis [doi:10.1109/lcsys.2025.3573570] (cited 2; Crossref fallback)
- [countable directed graphs simultaneous mapping degrees manifolds] 2024 Self‐avoiding walks and polygons on hyperbolic graphs — Christoforos Panagiotis [doi:10.1002/jgt.23087] (cited 2; Crossref fallback)
- [countable directed graphs simultaneous mapping degrees manifolds] 2023 Simultaneous Breathing and ECG Measurements with e-Knits — Kristel Fobelets, Christoforos Panteli, Ghena Hammour [doi:10.3390/engproc2023030005] (cited 1; Crossref fallback)
- [countable directed graphs simultaneous mapping degrees manifolds] 2023 Gap at 1 for the percolation threshold of Cayley graphs — Christoforos Panagiotis, Franco Severo [doi:10.1214/22-aihp1286] (cited 3; Crossref fallback)
- [countable directed graphs simultaneous mapping degrees manifolds] 2024 Obfuscation Mechanism for Simultaneous Public Information Release and Private Information Hiding in Discrete Event Systems — Wei Duan, Christoforos Hadjicostis, Zhiwu Li [doi:10.2139/ssrn.4785987] (cited 0; Crossref fallback)
- [countable directed graphs simultaneous mapping degrees manifolds] 2023 MAX CUT in Weighted Random Intersection Graphs and Discrepancy of Sparse Random Set Systems — Sotiris Nikoletseas, Christoforos Raptopoulos, Paul Spirakis [doi:10.1007/s00453-023-01121-3] (cited 0; Crossref fallback)
- [countable directed graphs simultaneous mapping degrees manifolds] 2025 Self-avoiding walk is ballistic on graphs with more than one end — Florian Lehner, Christian Lindorfer, Christoforos Panagiotis [doi:10.1017/fms.2025.10131] (cited 0; Crossref fallback)
- [countable directed graphs simultaneous mapping degrees manifolds] 2023 Utilizing Feedback Channel Mechanisms for Reaching Average Consensus over Directed Network Topologies — Evagoras Makridis, Themistoklis Charalambous, Christoforos N. Hadjicostis [doi:10.23919/acc55779.2023.10155891] (cited 8; Crossref fallback)
- [countable directed graphs simultaneous mapping degrees manifolds] 2025 Obfuscation mechanism for simultaneous public event information release and private event information hiding in discrete event systems — Wei Duan, Christoforos N. Hadjicostis, Zhiwu Li [doi:10.1016/j.ins.2024.121554] (cited 0; Crossref fallback)
- [universal countable manifold domination mapping degree sets] 2023 Realising sets of integers as mapping degree sets — Christoforos Neofytidis, Shicheng Wang, Zhongzi Wang [doi:10.1112/blms.12813] (cited 4; Crossref fallback)
- [universal countable manifold domination mapping degree sets] 2026 Maps between circle bundles: fiber-preserving, finiteness and realization of mapping degree sets — Christoforos Neofytidis, Hongbin Sun, Ye Tian [doi:10.1007/s00209-026-04156-8] (cited 0; Crossref fallback)
- [universal countable manifold domination mapping degree sets] 2024 On the realisation problem for mapping degree sets — Christoforos Neofytidis, Hongbin Sun, Ye Tian [doi:10.1090/proc/16712] (cited 2; Crossref fallback)
- [universal countable manifold domination mapping degree sets] 2024 Endomorphisms of mapping tori — Christoforos Neofytidis [doi:10.1090/tran/9203] (cited 1; Crossref fallback)
- [universal countable manifold domination mapping degree sets] 2024 Mapping recent wildfires in Greece and the associated built-up losses — Styliani Gkanis, Alexandros Paganias, Christoforos Pappas [doi:10.1117/12.3031800] (cited 0; Crossref fallback)
- [universal countable manifold domination mapping degree sets] 2023 Mapping the Gaze of Poor and Good Readers in a Consistent Orthography — Argyro Fella, Christoforos Christoforou, Timothy C. Papadopoulos [doi:10.4018/978-1-6684-8203-2.ch012] (cited 1; Crossref fallback)
- [universal countable manifold domination mapping degree sets] 2023 Distributed computation of exact average degree and network size in finite time under quantized communication — Apostolos I. Rikos, Themistoklis Charalambous, Christoforos N. Hadjicostis [doi:10.1016/j.ejcon.2023.100848] (cited 5; Crossref fallback)
- [universal countable manifold domination mapping degree sets] 2025 Cerebellar Micro Complex Model Using Histologic Boolean Mapping Simulates Adaptive Motor Control — Gregoris A. Orphanides, Christoforos Demosthenous, Ariadni Georgianakis [doi:10.1007/s12021-025-09730-9] (cited 0; Crossref fallback)
- [universal countable manifold domination mapping degree sets] 2025 RAFO-4 MRI: SIMULTANEOUS CARTILAGE MORPHOLOGY AND 3D T2 MAPPING WITH MACHINE LEARNING — Krithika Balaji, Michael Mendoza, Pedro M. Vicente [doi:10.1016/j.joca.2025.03.044] (cited 0; Crossref fallback)
- [universal countable manifold domination mapping degree sets] 2025 Exploring the Mediterranean: AUV High-Resolution Mapping of the Roman Wreck Offshore of Santo Stefano al Mare (Italy) — Christoforos Benetatos, Stefano Costa, Giorgio Giglio [doi:10.3390/jmse13101921] (cited 3; Crossref fallback)
