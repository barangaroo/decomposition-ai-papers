# Prior-work search log, 23 December 2026

Public record of the literature search behind the paper in this archive. The search was run on 23 December 2026 by a script that queries arXiv, OpenAlex (with Semantic Scholar and Crossref fallbacks for citing works), TheoremSearch, zbMATH Open, Zenodo and public GitHub repositories, pull requests and code, with each phrase below and with the works citing three key papers. The automatic part returned 416 hits. Below, the searches done by hand and the conclusion come first, then the automatic results as returned (titles, authors, identifiers), channel by channel.

## Searches by hand on the same day

- The zbMATH Open queries timed out and the author-works queries were rate limited (listed below). Instead, arXiv was searched by author name for I. Faisal, L. Chen with D. Ž. Đoković, and S. Rana, and by phrase for "NPT bound entangled", "negative eigenvalues" with "partial transpose", "number of negative eigenvalues", "logarithmic negativity" with "bound entangled", "zero distillable secret key", "rank five" with "distillable", and "negativity rank".
- Read in full or searched in their sources: arXiv:2611.34921v2 (Faisal), arXiv:2612.34897v1 (Johnston and Lovitz), arXiv:2611.37775v2 (Blakaj, Horodecki, Poszwa, Theurer and Winczewski), arXiv:2610.10820v1 (Chen and Klco, negativity rank), arXiv:2509.21258v1 and arXiv:2608.03710v1 (rank-five two-qutrit states), arXiv:1304.6775v2 (Rana), arXiv:1305.0257v2 (Johnston), arXiv:0706.0705v1 (Cubitt, Montanaro and Winter), arXiv:1602.04416v1 (Chen and Đoković), arXiv:quant-ph/9910022v1 (Dür, Cirac, Lewenstein and Bruß).
- READMEs of the public GitHub repositories found below on NPT bound entanglement were read for counts of negative eigenvalues; none gives one.
- After the first review, the referee pointed to Johnston and Kribs, arXiv:0909.3907v4 (J. Math. Phys. 51, 082202, 2010), whose Corollary 5.4 contains Proposition 5 of the paper. It was read in the source and is cited.

## Conclusion

No earlier construction of undistillable states with a negative partial transpose whose fraction of negative partial-transpose eigenvalues tends to one was found. The NPT bound entangled states in Faisal's preprint have at most one negative eigenvalue. The upper bound of Proposition 5 is known (Johnston and Kribs, Corollary 5.4). This is not a claim of priority.

## Automatic results

Queries: ['NPT bound entanglement negative eigenvalues partial transpose', 'number of negative eigenvalues of the partial transpose', 'undistillable state many negative eigenvalues partial transposition', 'bound entangled logarithmic negativity unbounded', 'negative partial transpose undistillable rank five two qutrits', 'NPT bound entangled']. Sources: ['2611.34921', '1602.04416', '1304.6775']. Lean names: -.

**Channels that failed (searched by hand as described above):**
- zbMATH Open: NPT bound entanglement negative eigenvalues partial transpose: TimeoutError: The read operation timed out
- zbMATH Open: number of negative eigenvalues of the partial transpose: TimeoutError: The read operation timed out
- zbMATH Open: undistillable state many negative eigenvalues partial transposition: TimeoutError: The read operation timed out
- zbMATH Open: bound entangled logarithmic negativity unbounded: TimeoutError: The read operation timed out
- zbMATH Open: negative partial transpose undistillable rank five two qutrits: HTTPError: HTTP Error 502: Proxy Error
- zbMATH Open: NPT bound entangled: HTTPError: HTTP Error 502: Proxy Error
- Later works of first author of 2611.34921: HTTPError: HTTP Error 429: Too Many Requests
- Later works of first author of 1602.04416: HTTPError: HTTP Error 429: Too Many Requests
- Later works of first author of 1304.6775: HTTPError: HTTP Error 429: Too Many Requests

### arXiv: NPT bound entanglement negative eigenvalues partial transpose
- (no hits)

### OpenAlex: NPT bound entanglement negative eigenvalues partial transpose
- 2008 Uncertainty Inequalities as Entanglement Criteria for Negative Partial-Transpose States — Hyunchul Nha, M. Suhail Zubairy [doi:10.1103/physrevlett.101.130402] (cited 58; Crossref fallback)
- 2003 Criterion for testing multiparticle negative-partial-transpose entanglement — B. Zeng, D. L. Zhou, P. Zhang [doi:10.1103/physreva.68.042316] (cited 5; Crossref fallback)
- 2026 Quantifying mixed-state entanglement via partial transpose and realignment moments — Poetri Sonya Tarabunga, Tobias Haug [doi:10.22331/q-2026-08-19-2194] (cited 2; Crossref fallback)
- 2023 Partial transpose moments, principal minors and entanglement detection — Mazhar Ali [doi:10.1007/s11128-023-03966-7] (cited 6; Crossref fallback)
- 2026 Optimizing the statistical power of negative-partial-transpose-based entanglement tests — Lydia A. Kanari-Naish, Amaya Calvo-Sánchez, Jack Clarke [doi:10.1103/h8gc-sv1v] (cited 0; Crossref fallback)
- 2000 Evidence for bound entangled states with negative partial transpose — David P. DiVincenzo, Peter W. Shor, John A. Smolin [doi:10.1103/physreva.61.062312] (cited 195; Crossref fallback)
- 2024 Nonpositive-transpose entanglement and bound entanglement: From distillability sets to inequalities and multivariable insights — Si-Yuan Qi, Geni Gupur, Yu-Chun Wu [doi:10.1103/physreva.110.012406] (cited 1; Crossref fallback)
- 2005 Multiparticle entanglement under asymptotic positive-partial-transpose-preserving operations — S. Ishizaka, M. B. Plenio [doi:10.1103/physreva.72.042325] (cited 15; Crossref fallback)
- 2025 Computable Entanglement Cost under Positive Partial Transpose Operations — Ludovico Lami, Francesco Anna Mele, Bartosz Regula [doi:10.1103/physrevlett.134.090202] (cited 6; Crossref fallback)
- 2005 Multiparticle entanglement manipulation under positive partial transpose preserving operations — Satoshi Ishizaka, Martin B. Plenio [doi:10.1103/physreva.71.052303] (cited 37; Crossref fallback)
- 2005 Entanglement in SU(2)-invariant quantum systems: The positive partial transpose criterion and others — John Schliemann [doi:10.1103/physreva.72.012307] (cited 33; Crossref fallback)
- 2003 Entanglement Cost under Positive-Partial-Transpose-Preserving Operations — K. Audenaert, M. B. Plenio, J. Eisert [doi:10.1103/physrevlett.90.027901] (cited 222; Crossref fallback)
- 2025 Fermionic partial transpose in the overlap matrix framework for entanglement negativity — Jun Qi Fang, Xiao Yan Xu [doi:10.1103/rq4y-35rv] (cited 3; Crossref fallback)
- 2021 Optimal Entanglement Certification from Moments of the Partial Transpose — Xiao-Dong Yu, Satoya Imai, Otfried Gühne [doi:10.1103/physrevlett.127.060504] (cited 73; Crossref fallback)
- 2026 Sparse anisotropic positive maps for qutrit entanglement: Exact indecomposability and positive-partial-transpose geometry — Massimiliano F. Sacchi [doi:10.1103/lbj6-bts5] (cited 0; Crossref fallback)

### TheoremSearch (theorem statements): NPT bound entanglement negative eigenvalues partial transpose
- 2014 arXiv:1311.6372v3 Theorem: Let $c_q$ and $c^q$ be the constants in Lemma~\ref{lem:bounds_for_S_new}, and the matrices $A$, $B$ and $C_{k}$ be those given in \eqref{eq:matrixForm}, $S$ be the pressure Schur complement in \eqref{eq:pressure-schur} and $Q$ the pressure mass matrix in~\eqre — Analysis of block-preconditioners for models of coupled magma/mantle dynamics (Sander Rhebergen, Garth N. Wells, Richard F. Katz) [similarity 0.57]
- 2021 arXiv:2102.12021v3 Theorem 8.12 (CLR Inequalities on NC Tori; 2nd Version): Let $n\geq 2$. Keeping on using the notation of Theorem~ \ref{thm:CLR.CLR-NCtori}, the following hold.\begin{enumerate} \item If $p>1$ and $V=V^*\in L_p(\mathbb {T}^n_\theta )$, then \begin{equation} N^{-}\big(\dot{\Delta }^{\frac{n}{2p}}+\dot{\lambda }(V)\big — Cwikel Estimates and Negative Eigenvalues of Schroedinger Operators on Noncommutative Tori (Edward McDonald, Raphael Ponge) [similarity 0.56]
- 2020 arXiv:2003.14387v1 Theorem 5.3: Let $\Omega \subset {\mathbb {R}}^3$ be a bounded domain with smooth boundary $\partial \Omega $ which is uniformly convex at all points. Then the associated NP operator possesses at most finitely many negative eigenvalues. — Spectral analysis of Neumann-Poincaré operator (Kazunori Ando, Hyeonbae Kang, Yoshihisa Miyanishi) [similarity 0.56]
- 2022 arXiv:2204.06743v1 Theorem 10 (exponential dichotomy): Under \cref {assFandG}, the operator~\cref {eqcL}, \(\cL =[\kappa _j(x)\partial _x\cdot ]_x\) subject to~\cref {eqsiecc0}, in~\LL \ has \(N\)~zero eigenvalues and all other eigenvalues~\(\lambda \) are negative and bounded away from zero by \(\lambda \leq -\be — Learning high-order spatial discretisations of PDEs with symmetry-preserving iterative algorithms (J. E. Bunder, A. J. Roberts) [similarity 0.55]
- 2019 arXiv:1912.04813v1 Proposition 14.4: Let $N$ be nonsingular. Then $J$ is a bounded invertible self-adjoint operator acting in $\mathfrak H$. Its negative spectrum consists of finitely many eigenvalues. The number of negative eigenvalues of the operator $J$ coincides with that of the matrix $N$. — Operator Pencils and Half-range Problem in Operator Theory (A. A. Shkalikov) [similarity 0.55]
- 2025 arXiv:2508.05760v2 Lemma 6: Let $A$ be an $n \times n$ non-negative matrix with $\| A\| _{\max } \le 1$. Then the real part of every eigenvalue of $A$ is at least $ - n /2$. — On the Maximum Spread of Non-Negative Matrices (Susie Lu, John Urschel) [similarity 0.55]
- 2021 arXiv:2107.01242v1 Proposition 7.1 (Abstract Birman-Schwinger Principle~ \cite{: Under the above assumptions, we have\begin{equation} N^{-}\left(H^{-\frac12}VH^{-\frac12};1\right)\leq N^{-}(H_{V}) \leq N^{-}\left(H^{-\frac12}VH^{-\frac12};1\right) + \dim \ker H. \end{equation} — Connes' integration and Weyl's laws (Raphael Ponge) [similarity 0.55]
- 2025 arXiv:2410.21820v2 Proposition 2.4: Let $N \geq 3$. Then the operator under consideration has at least one negative eigenvalue. — Optimization of quantum graph eigenvalues with preferred orientation vertex conditions (Pavel Exner, Jonathan Rohleder) [similarity 0.55]
- 2015 arXiv:1505.05672v1 Lemma 4.9: Assume that \eqref{eq:thm2-condition} holds and that zero is neither an eigenvalue of $\widetilde{\mathcal{A}}_1^0$ nor is it an $L^6$-eigenvalue of $\widetilde{\mathcal{A}}_3^0$. Then there exist $\lambda _*,\varepsilon _*>0$ such that for all $\varepsilon \i — Instabilities of the relativistic Vlasov-Maxwell system on unbounded domains (Jonathan Ben-Artzi, Thomas Holding) [similarity 0.55]
- 2015 arXiv:1512.03190v1 Lemma 2.8: The assertion of Theorem {\em \ref{t2}} is not true if $-\beta -1/2$ is an eigenvalue of the pencil ${\cal N}(\lambda )$. — On the nonstationary Stokes system in a cone (Vladimir Kozlov, Juergen Rossmann) [similarity 0.55]

### zbMATH Open: NPT bound entanglement negative eigenvalues partial transpose
- Unchecked. TimeoutError: The read operation timed out

### Zenodo: NPT bound entanglement negative eigenvalues partial transpose
- 2024 Characterizing the Entanglement of Anyonic Systems using the Anyonic Partial Transpose — Kirchner, Nico; Choi, Wonjune; Pollmann, Frank [doi:10.5281/zenodo.10825841]
- 2026 NPT states with zero distillable secret key and the relative entropy of secrecy — Blakaj, Vjosa; Horodecki, Karol; Poszwa, Szymon [doi:10.48550/arXiv.2611.37775]
- 2026 Uniform Slope-1 Entanglement-Breaking Bounds for Transpose-Invariant PPT Compositions, High-Fidelity Depolarizing Thresholds, and a Dimension-15 Single-Channel PPT^2 Counterexample — Henry, Kias [doi:10.5281/zenodo.24964330]
- 2021 Symmetry-resolved entanglement detection using partial transpose moments — Neven, Antoine; Carrasco, Jose; Vitale, Vittorio [doi:10.1038/s41534-021-00487-y]
- 2026 mxym/math: APPT and absolute separability for fixed upper deviations, rank limits and two-level spectra — mxym; Codex [doi:10.5281/zenodo.25546796]
- 2025 Quantifying mixed-state entanglement via partial transpose and realignment moments — Tarabunga, Poetri Sonya; Haug, Tobias [doi:10.5281/zenodo.17037053]
- 2026 PPT-assisted capacities of bosonic Gaussian channels — Barber, Matthew; Pirandola, Stefano [doi:10.5281/zenodo.23459263]
- 2024 Errata for "Cost of quantum entanglement simplified" and "Exact entanglement cost of quantum states and channels under PPT-preserving operations" — Wang, Xin; Wilde, Mark [doi:10.5281/zenodo.11061607]
- 2026 Reproducibility Data and Code for Structural Stability and Statistical Inference Limits of NPT Onset in Coherence-Attenuated Bipartite Quantum States — Srisa-An, Chetneti [doi:10.5281/zenodo.24521673]
- 2008 Partial Transposes of Permutation Matrices — Qing-Hu, Hou; Toufik, Mansour; Simone, Severini [doi:10.5281/zenodo.10100594]
- 2024 CB2 Receptor Signaling Complexes with Beta-Arrestin-2 and Gi Protein — Abrol, Ravinder; Heo, Eun Ha [doi:10.5281/zenodo.14232007]
- 2026 Disproof of the PPT^3 Conjecture and Unbounded Entanglement-Breaking Indices for Finite-Dimensional IPT Quantum Channels — Correia, Tomás [doi:10.5281/zenodo.25118710]
- 2026 Spectral Thresholds, Absolute Separability, Maximal Witness Negativity, and Volumes of Absolutely PPT States — Correia, Tomás [doi:10.5281/zenodo.25362643]
- 2023 Wound Management Using Negative Pressure Therapy — Mariana Gutiérrez Neri Pérez; Patricia Montzerrat Ursua Tovar; Saul Raciel Cárdenas Martínez [doi:10.5281/zenodo.10250892]
- 2026 MEMOS: Synthetic EXP02 and E3 Evidence and Reproducibility Code (Version 1.0) — Srisa-An, Chetneti [doi:10.5281/zenodo.24189392]
- 2025 Negative Kinetic Energy and Entanglement in Quantum Bound States — Ruggeri, Francesco R. [doi:10.5281/zenodo.14629922]
- 2026 Exact Schmidt Numbers and PPT Extremality of an Infinite Grid-State Family — Kias Henry [doi:10.5281/zenodo.23917258]
- 2026 Structural obstructions and basis-invariant benchmarks for complex-symmetric Lindblad generators — Ma, Qiyuan [doi:10.5281/zenodo.24418311]
- 2026 Componentwise-Minimal Qutrit Transpose-Degradable Channels, Exact (3, 4, 3) Obstructions, and an Infinite SL(2, F_{2^n}) Bent-Pauli Family with Unbounded Exact Capacity — Henry, Kias [doi:10.5281/zenodo.24945753]
- 2026 Gibbs States Pass Structured Joint Separability Tests; Ten Barriers Pinpoint What the 2D Reduction Still Needs — Goel, Dave [doi:10.5281/zenodo.25436817]

### Public GitHub repositories and forks for NPT bound entanglement negative eigenvalues partial transpose
- (no hits)

### Lean repositories including README files for NPT bound entanglement negative eigenvalues partial transpose
- LionSR/NPTEnt (2026-12-19) https://github.com/LionSR/NPTEnt Lean verification of NPT bound-entanglement criteria, with reusable QICLean foundations and exact finite certificates.

### arXiv: number of negative eigenvalues of the partial transpose
- arXiv:2209.03909v1 (2022-09-08) Structured Negativity: A physically realizable measure of entanglement based on structural physical approximation — Anu Kumari, Satyabrata Adhikari
- arXiv:1305.0257v2 (2013-05-01) Non-Positive Partial Transpose Subspaces Can be as Large as Any Entangled Subspace — Nathaniel Johnston

### OpenAlex: number of negative eigenvalues of the partial transpose
- 2015 On the number of negative eigenvalues of a partial integral operator — Yu. Kh. Eshkabilov, R. R. Kucharov [doi:10.3103/s1055134415030037] (cited 1; Crossref fallback)
- 2008 Uncertainty Inequalities as Entanglement Criteria for Negative Partial-Transpose States — Hyunchul Nha, M. Suhail Zubairy [doi:10.1103/physrevlett.101.130402] (cited 58; Crossref fallback)
- 2003 Criterion for testing multiparticle negative-partial-transpose entanglement — B. Zeng, D. L. Zhou, P. Zhang [doi:10.1103/physreva.68.042316] (cited 5; Crossref fallback)
- 1985 On graphs with a fixed number of negative eigenvalues — Aleksander Torgašev [doi:10.1016/0012-365x(85)90184-0] (cited 15; Crossref fallback)
- 2013 Negative eigenvalues of partial transposition of arbitrary bipartite states — Swapan Rana [doi:10.1103/physreva.87.054301] (cited 50; Crossref fallback)
- 1995 On Moments of Negative Eigenvalues of an Elliptic Operator — Yu. V. Egorov, V. A. Kondratiev [doi:10.1007/978-3-0348-9092-2_12] (cited 2; Crossref fallback)
- 2000 Evidence for bound entangled states with negative partial transpose — David P. DiVincenzo, Peter W. Shor, John A. Smolin [doi:10.1103/physreva.61.062312] (cited 195; Crossref fallback)
- 1987 Estimates for a number of negative eigenvalues of the Schrödinger operator with intensive magnetic field — Victor Ivrii [doi:10.5802/jedp.341] (cited 0; Crossref fallback)
- 1998 Extension of submanifolds of Cn preserving the number of negative Levi eigenvalues — Giuseppe ZAMPIERI [doi:10.14492/hokmj/1351001250] (cited 0; Crossref fallback)
- ? The Minimum Number of Distinct Eigenvalues —  [doi:10.1017/9781316155158.008] (cited 0; Crossref fallback)
- 2026 Optimizing the statistical power of negative-partial-transpose-based entanglement tests — Lydia A. Kanari-Naish, Amaya Calvo-Sánchez, Jack Clarke [doi:10.1103/h8gc-sv1v] (cited 0; Crossref fallback)
- 2005 On the Existence of Positive Eigenvalues for the Isotropic Linear Elasticity System with Negative Shear Modulus — Emil Ernst [doi:10.1081/pde-200040195] (cited 1; Crossref fallback)
- 2023 A note on positive partial transpose blocks — Moh. Alakhrass [doi:10.3934/math.20231208] (cited 3; Crossref fallback)
- 2024 Partial trace inequalities for partial transpose of positive semidefinite block matrices — Junjian Yang, Huan Xu [doi:10.1007/s11117-024-01039-2] (cited 0; Crossref fallback)
- 2007 Positive partial transpose from spectra — Roland Hildebrand [doi:10.1103/physreva.76.052325] (cited 47; Crossref fallback)

### TheoremSearch (theorem statements): number of negative eigenvalues of the partial transpose
- 2021 arXiv:2107.01242v1 Proposition 7.1 (Abstract Birman-Schwinger Principle~ \cite{: Under the above assumptions, we have\begin{equation} N^{-}\left(H^{-\frac12}VH^{-\frac12};1\right)\leq N^{-}(H_{V}) \leq N^{-}\left(H^{-\frac12}VH^{-\frac12};1\right) + \dim \ker H. \end{equation} — Connes' integration and Weyl's laws (Raphael Ponge) [similarity 0.64]
- 2021 arXiv:2110.11627v1 Corollary II.4: Define $G_N$ as the $r \times r$ matrix given by \begin {equation} G_N = \frac {c_N w_{+,N}}{\sqrt {x_{+,N}}} \frac {1}{M} \mathrm {Tr}(R_N(w_{+,N} I - R_N)^{-1}) \left [ \left ( \Theta _N^{*} (I_L \otimes (w_{+,N} I - R_N)^{-1}) \Theta _N \right )^{-1} - \Del — On the largest singular values of certain large random matrices with application to the estimation of the minimal dimension of the state-space representations of high-dimensional time series (Daria Tieplova, Philippe Loubaton) [similarity 0.63]
- 2015 arXiv:1505.05672v1 Lemma 4.9: Assume that \eqref{eq:thm2-condition} holds and that zero is neither an eigenvalue of $\widetilde{\mathcal{A}}_1^0$ nor is it an $L^6$-eigenvalue of $\widetilde{\mathcal{A}}_3^0$. Then there exist $\lambda _*,\varepsilon _*>0$ such that for all $\varepsilon \i — Instabilities of the relativistic Vlasov-Maxwell system on unbounded domains (Jonathan Ben-Artzi, Thomas Holding) [similarity 0.63]
- 2020 arXiv:2008.04494v1 Theorem B.2: Let $T$ be positive and boundedly invertible. Let $V$ be positive and bounded. Suppose that $V^{\frac12}T^{-\frac12}$ is compact. It follows that\[ N((-\infty ,0),T-V)=N((1,\infty ),T^{-\frac12}VT^{-\frac12}). \] — Cwikel-Solomyak estimates on tori and Euclidean spaces (Fedor Sukochev, Dmitriy Zanin) [similarity 0.63]
- 2013 arXiv:1212.3489v2 Lemma 5: Under assumptions (H1)–(H4) on $\mathcal{L}$, we have\begin{equation} n(A) = n(P\mathcal{M}P) = n(\mathcal{M})- n_0 = n(\mathcal{L}) - n_0, \end{equation}where $n_0 = 1$ if $\langle \mathcal{L}^{-1} \phi _0,\phi _0 \rangle < 0$ and $n_0 = 0$ if $\langle \mathc — Spectral stability of nonlinear waves in KdV-type evolution equations (Dmitry E. Pelinovsky) [similarity 0.62]
- 2013 arXiv:1304.2677v1 Theorem 3.14: Under the assumptions of Theorem~ \ref{FDH2}, we have\[ N_{-} (H)=N_{-} (V). \]In particular, $H \geq 0$ if and only if $V\geq 0$. — On finite rank Hankel operators (D. R. Yafaev) [similarity 0.62]
- 2021 arXiv:2106.08625v1 Lemma 2.4.3: If the operator \eqref{eq:proofneg1051} has $n$ negative eigenvalues (counting multiplicities), then\begin{equation} \int _{\mathbb {R}}M(x)dx>n\sqrt{4c+1}. \end{equation} — Estimation of the number of negative eigenvalues of magnetic Schrödinger operators in a strip (Ben Sorowen) [similarity 0.62]
- 2006 arXiv:math/0602386v1 Corollary 4.20: Let $N_{\rm neg} = {\rm dim}({\cal H}_{A + \delta K}^-) + {\rm dim}({\cal H}_K^-)$ be the total negative index of the shifted generalized eigenvalue problem (\ref{shifted_eigenvalue_problem}). Let $N_{\rm unst} = N_p^- + N_n^- + 2N_{c^+}$ be the total number o — Count of eigenvalues in the generalized eigenvalue problem (M. Chugunova, D. Pelinovsky) [similarity 0.62]
- 2024 arXiv:2411.02378v1 Theorem 1.12: If $P$ is a critical partition, then $n_-(\Hess \lambda_{\scriptscriptstyle P} ) = n_-(\Lambda_{\scriptscriptstyle P,\nu} )$. — Stability of spectral partitions with corners (Gregory Berkolaiko, Yaiza Canzani, Graham Cox) [similarity 0.62]
- 2024 arXiv:2207.06008v2 Proposition 3.4.1: The following inequalities hold\[ \# \{ k\mid \lambda _k(0)<0\} =2q+4p-1,\quad \# \{ k\mid \lambda _k(0)=0\} =3. \]If, in addition, $q$ is even, then\[ \# \{ k\mid \lambda _k^+(0)<0\} =q+2p-1,\quad \# \{ k\mid \lambda _k^+(0)=0\} =3. \] — Index of bipolar surfaces to Otsuki tori (Egor Morozov) [similarity 0.62]

### zbMATH Open: number of negative eigenvalues of the partial transpose
- Unchecked. TimeoutError: The read operation timed out

### Zenodo: number of negative eigenvalues of the partial transpose
- 2024 Characterizing the Entanglement of Anyonic Systems using the Anyonic Partial Transpose — Kirchner, Nico; Choi, Wonjune; Pollmann, Frank [doi:10.5281/zenodo.10825841]
- 2008 Partial Transposes of Permutation Matrices — Qing-Hu, Hou; Toufik, Mansour; Simone, Severini [doi:10.5281/zenodo.10100594]
- 2026 NPT states with zero distillable secret key and the relative entropy of secrecy — Blakaj, Vjosa; Horodecki, Karol; Poszwa, Szymon [doi:10.48550/arXiv.2611.37775]
- 2025 Theoretical and numerical study of the critical threshold of linear stability for the flow of a weakly viscoelastic fluid in a cylindrical pipe with a horizontal axis — Kama, Ibrahima; Yacine Ba, Mamadou; Ndiaye, Alpha Malick [doi:10.5281/zenodo.18334319]
- 2026 Absolute PPT and absolute separability for two qutrits — Yu, Yi [doi:10.5281/zenodo.24658450]
- 2018 The 4th Newsletter of the Patient Empowerment through Predictive Personalised Decision Support (PEPPER) Project — PEPPER Project, Consortium of the [doi:10.5281/zenodo.1326385]
- 2025 Erratum to: MOrphOlOgical and mOlecular evidence OF the Occurrence OF Artibeus amplus (ChirOptera: PhyllOstOmidae) in Brazil — Page; Figure, caption of the [doi:10.1590/S1984-4689.v42.e25er1]
- 1976 The commercial exploitation of the freshwater pearl mussel, Margaritifera margaritifera L. (Bivalvia: Margaritiferidae) in Great Britain — Cranbrook, The Earl of [doi:10.5962/p.407655]
- 1900 The corrosion of shells in cabinets — Conchology, The Journal Of [doi:10.5281/zenodo.16643208]
- 1970 Snail Shells under Starling Roosts — Cranbrook, The Earl of [doi:10.5962/p.407537]
- 2026 An Exact Partial-Transpose Norm Identity at the Next-to-Next-Highest Bosonic Photon Threshold — Henry, Kias [doi:10.5281/zenodo.23996459]
- 2026 mxym/math: APPT and absolute separability for fixed upper deviations, rank limits and two-level spectra — mxym; Codex [doi:10.5281/zenodo.25546796]
- 2024 OPTIMIZATION OF MODERN TREATMENT OF POST-TRAUMATIC DISEASES OF THE CORNEA — Kamilov Khalidjan Makhamadjanovich, Center for the development of professional qualifications of medical workers of the Ministry of  Health of the Republic of Uzbekistan; Khudoyberganov Azizbek Ruzbaevich, Center for the development of professional qualifications of medical workers of the Ministry of  Health of the Republic of Uzbekistan [doi:10.5281/zenodo.10805246]
- 2024 MEDICINAL PLANTS AND THEIR USE — Fayziyev Xayrullaxon Omonilloyevich, Military serviceman of the Ministry of Defense of the Republic of Uzbekistan; Asqarov Ibrohimjon Rahmonovich, Professor of the Department of Chemistry of Andijan State University, Honored  Inventor of Uzbekistan, Chairman of the Academy of Medicine of Uzbekistan; Islomov Akmal Xushvaqovich, Doctor of Chemical Sciences, Institute of Bioorganic Chemistry, Academy of  Sciences of the Republic of Uzbekistan [doi:10.5281/zenodo.10758737]
- 2022 APPLICATION OF EXPANSION OF NEGATIVE POWER OF OF KIFILIDEEN TRINOMIAL THEOREM FOR THE TRANSFORMATION OF COMPOUND FRACTION INTO SERIES OF PARTIAL FRACTIONS WITH OTHER DEVELOPMENTS — Kifilideen Lekan Osanyinpeju [doi:10.5281/zenodo.6409379]
- 2021 Symmetry-resolved entanglement detection using partial transpose moments — Neven, Antoine; Carrasco, Jose; Vitale, Vittorio [doi:10.1038/s41534-021-00487-y]
- 2022 Inauguration of Kifilideen theorem of matrix transformation of negative power of – n of trinomial expression in which three variables x, y and z are found in parts of the trinomial expression with some other applications — Kifilideen L.  Osanyinpeju [doi:10.5281/zenodo.6033760]
- 2024 PEDAGOGICAL BASIS AND PERFORMANCE DIRECTIONS OF TRADITIONAL SINGING — Shukurov Jo'rakul Tilauvovich, Professor of the National Singing Department of UzDSMI, Artist of the Republic of Uzbekistan [doi:10.5281/zenodo.11300733]
- 2024 THE ROLE OF THE WORKS OF FOLK MUSIC HERITAGE COMPOSERS IN THE PERFORMANCE OF THE NATIONAL CHORAL ART — Shukurov Jorakul Tilauvovich,, Professor of the National Singing Department of UzDSMI,  Artist of the Republic of Uzbekistan [doi:10.5281/zenodo.14556589]
- 2022 Inauguration of Kifilideen theorem of matrix transformation of negative power of – n of trinomial expression in which three variables x, y and z are found in parts of the trinomial expression with some other applications — Kifilideen L. Osanyinpeju [doi:10.5281/zenodo.5830179]

### Public GitHub repositories and forks for number of negative eigenvalues of the partial transpose
- (no hits)

### Lean repositories including README files for number of negative eigenvalues of the partial transpose
- LeanEconomics/DynamicProgramming (2026-12-09) https://github.com/LeanEconomics/DynamicProgramming Dynamic Programming results in Lean
- LionSR/NPTEnt (2026-12-19) https://github.com/LionSR/NPTEnt Lean verification of NPT bound-entanglement criteria, with reusable QICLean foundations and exact finite certificates.
- Sci-GenAI/werner-npt-lean (2026-12-10) https://github.com/Sci-GenAI/werner-npt-lean Lean 4 verification of the Tabia–Hsieh qutrit Werner certificate and its all-copy bound.
- PalomarArchive/jjtripodo-lgtm--qubit-spectral-sharing--211fdbd6e42a (2026-12-20) https://github.com/PalomarArchive/jjtripodo-lgtm--qubit-spectral-sharing--211fdbd6e42a Palomar archive copy of jjtripodo-lgtm/qubit-spectral-sharing (preserved commits only)
- jjtripodo-lgtm/qubit-spectral-sharing (2026-12-13) https://github.com/jjtripodo-lgtm/qubit-spectral-sharing Sharp spectral sharing and rank-two erasure inequalities for a qubit reference, with a Lean 4 formalization.
- ascendnoosphere/MOC (2026-11-27) https://github.com/ascendnoosphere/MOC Work on Marcus-de Oliveira Conjecture
- anaxia-research/4Y-M (2026-12-23) https://github.com/anaxia-research/4Y-M 
- johannedin/causal-sets-lean (2026-10-26) https://github.com/johannedin/causal-sets-lean A Lean 4/mathlib formalization of foundational causal-set theory, including intervals, links, order reconstruction, duality, and finite-order invariants.
- Toolbloxindex/solved-problems (2026-12-19) https://github.com/Toolbloxindex/solved-problems 
- jvvk/mathematics (2026-12-22) https://github.com/jvvk/mathematics Papers and notes, each with the code that checks it
- vexpaer/justsomepaper (2026-12-22) https://github.com/vexpaer/justsomepaper 
- continuable-intelligence/continuable-intelligence-mathematical-results (2026-12-22) https://github.com/continuable-intelligence/continuable-intelligence-mathematical-results Mathematical results from Continuable Intelligence, with research notes, reader guides and standalone Lean proofs.
- NOELOO6/lean-conjecture-proofs (2026-12-03) https://github.com/NOELOO6/lean-conjecture-proofs Lean-verified solutions to conjectures and an index of independent research projects.
- luiscnoguera/Topology-Open-Problems (2026-12-15) https://github.com/luiscnoguera/Topology-Open-Problems Research on open problems in topology through mathematical redefinitions, structural equivalences, counterexamples, and formal proofs verified in Lean 4.
- alexodas/TruncatedSieveFlux (2026-12-22) https://github.com/alexodas/TruncatedSieveFlux Formalized research on Möbius rounding errors, arithmetic inverse problems and exact spectral recovery of the Riemann zeta function, using Lean 4 and Mathlib.
- moreisee/collatz-conjecture-lean (2026-12-13) https://github.com/moreisee/collatz-conjecture-lean Lean 4 + Mathlib4 formalization of the Collatz (3n+1) conjecture literature: probability, p-adic/3-adic dynamics, cycle obstructions, number fields, and computability barriers (ful
- rkirov/enumerative-chromatic-choosability (2026-12-22) https://github.com/rkirov/enumerative-chromatic-choosability Lean 4 formalization of the list color function: Kirov & Naimi, "List coloring and n-monophilic graphs" (Ars Combin. 124 (2016) 329-340), with a Verso textbook companion
- WillyNilsson/OpenAIAnthropicMathExtensions (2026-12-19) https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions 
- karlesmarin/formalizations (2026-12-22) https://github.com/karlesmarin/formalizations Lean 4 / Mathlib formalizations, organized like Mathlib
- rpnewby/ToE (2026-12-22) https://github.com/rpnewby/ToE 

### arXiv: undistillable state many negative eigenvalues partial transposition
- (no hits)

### OpenAlex: undistillable state many negative eigenvalues partial transposition
- 2013 Negative eigenvalues of partial transposition of arbitrary bipartite states — Swapan Rana [doi:10.1103/physreva.87.054301] (cited 50; Crossref fallback)
- 2003 Classes of<mml:math xmlns:mml="http://www.w3.org/1998/Math/MathML" display="inline"><mml:mi>n</mml:mi></mml:math>-copy undistillable quantum states with negative partial transposition — Somshubhro Bandyopadhyay, Vwani Roychowdhury [doi:10.1103/physreva.68.022319] (cited 21; Crossref fallback)
- 2023 12 Problems with infinitely many positive and negative eigenvalues —  [doi:10.1515/9783111025438-012] (cited 0; Crossref fallback)
- 1995 On Moments of Negative Eigenvalues of an Elliptic Operator — Yu. V. Egorov, V. A. Kondratiev [doi:10.1007/978-3-0348-9092-2_12] (cited 2; Crossref fallback)
- 2016 Shape optimization for an elliptic operator with infinitely many positive and negative eigenvalues — Catherine Bandle, Alfred Wagner [doi:10.1515/anona-2015-0171] (cited 5; Crossref fallback)
- 2005 On the Existence of Positive Eigenvalues for the Isotropic Linear Elasticity System with Negative Shear Modulus — Emil Ernst [doi:10.1081/pde-200040195] (cited 1; Crossref fallback)
- 2007 C. Eigenvalues and Inner-Product Norms —  [doi:10.1137/1.9780898717839.appc] (cited 0; Crossref fallback)
- 2015 On the number of negative eigenvalues of a partial integral operator — Yu. Kh. Eshkabilov, R. R. Kucharov [doi:10.3103/s1055134415030037] (cited 1; Crossref fallback)
- 2011 Existence of partial transposition means representability in cylindric algebras — Miklös Ferenczi [doi:10.1002/malq.200910120] (cited 2; Crossref fallback)
- 1983 Instability of quasibound-state and embedded eigenvalues — Israel Michael Sigal [doi:10.1007/bfb0065401] (cited 0; Crossref fallback)
- 2024 Spurious negative eigenvalues of numerical variance-covariance matrices in many-body systems correlate with the existence of frozen degrees of freedom — Jonathan Hungerland, Ilia A Solov’yov, Fabian Schuhmann [doi:10.1088/1402-4896/ad623c] (cited 2; Crossref fallback)
- 2026 Quadratic interval of eigenvalues of the transposition graph — Cheng Yeaw Ku, Leyou Xu [doi:10.1016/j.disc.2026.115116] (cited 0; Crossref fallback)
- 1981 The Negative Eigenvalues — Martin Schechter [doi:10.1016/b978-0-444-00410-9.50011-1] (cited 0; Crossref fallback)
- 2015 Lower bounds of eigenvalues of the biharmonic operators by the rectangular Morley element methods — Jun Hu, Xueqin Yang [doi:10.1002/num.21964] (cited 4; Crossref fallback)
- 2026 Construction of PPT entangled state and its detection by using second-order moment of the partial transposition — Rohit Kumar, Satyabrata Adhikari [doi:10.1016/j.physleta.2025.131195] (cited 3; Crossref fallback)

### TheoremSearch (theorem statements): undistillable state many negative eigenvalues partial transposition
- 2010 arXiv:0905.3646v2 Proposition 5: A state with a density matrix $\rho $ on a bi-partite space $\mathcal {H}_N=\mathcal {H}_K\otimes \mathcal {H}_M$ is one-copy undistillable if and only if the $2$-entangled numerical range of its partial transpose is contained in the nonnegative semiaxis, $\La — Restricted numerical range: a versatile tool in the theory of quantum information (Piotr Gawron, Zbigniew Puchała, Jarosław Adam Miszczak) [similarity 0.72]
- 2010 arXiv:0905.3646v2 Proposition 6: Let $\rho $ correspond to a state on a bi-partite space $\mathcal {H}_N=\mathcal {H}_K\otimes \mathcal {H}_M$. For any integer $n$, the state is $n$-copy undistillable if and only if the $2$-entangled numerical range of $\left (\1\otimes T\right )\rho ^{\otime — Restricted numerical range: a versatile tool in the theory of quantum information (Piotr Gawron, Zbigniew Puchała, Jarosław Adam Miszczak) [similarity 0.71]
- 2024 arXiv:2408.11684v1 Theorem 5: Let $\rho $ be a mixed state on the Hilbert space $\mathcal {H}_{mn}$ with $m\leq n$. If the following condition holds: \begin {eqnarray}\label {MNNPPT} && \lambda _{\frac {(m-1)(m-2)}{2}+1}+\lambda _{\frac {(m-1)(m-2)}{2}+2}+\cdots +\lambda _{\frac {(m-1)m}{2 — Criteria of absolutely separability from spectrum for qudit-qudits states (Liang Xiong, Nung-Sing Sze) [similarity 0.67]
- 2023 arXiv:2204.01685v2 Lemma 3: \cite{Horodecki2003entanglement} Let $X\in (\mathcal{M}_{d_A}\otimes \mathcal{M}_{d_B})^+$ be a positive matrix such that\begin{equation*} \operatorname {rank}X < \max \{ \operatorname {rank} \operatorname{Tr}_A X, \operatorname {rank} \operatorname{Tr}_B X \} — Bi-PPT channels are entanglement breaking (Alexander Müller-Hermes, Satvik Singh) [similarity 0.64]
- 2022 arXiv:2202.03321v1 Proposition 2.6: Let $\rho _{AB}\in \mathrm{D}\left(\mathbb {C}^n\otimes \mathbb {C}^n\right)$ be a quantum state. If the PT-moment vector of $\rho _{AB}$ is $\boldsymbol {p}^{(n^2)} = (p_1,\ldots ,p_{n^2})$, where $p_k = \frac{(n+1)+(n-1)(-1)^k}{2n^{k-1}}$. Then $\lambda _{\m — A characterization of maximally entangled two-qubit states (Junjun Duan, Lin Zhang, Quan Qian) [similarity 0.64]
- 2022 arXiv:2202.03321v1 Corollary 2.2: Suppose $\rho _{AB}\in \mathrm{D}\left(\mathbb {C}^m\otimes \mathbb {C}^n\right)$ has the pure state decomposition: $\rho _{AB}=\sum _k\lambda _k| \psi _k\rangle \! \langle \psi _k |$, where $\lambda _k>0$ for all indices $k$. If $\lambda _{\min }\left(\rho ^{ — A characterization of maximally entangled two-qubit states (Junjun Duan, Lin Zhang, Quan Qian) [similarity 0.64]
- 2022 arXiv:1811.00308v2 Theorem 5: Let the density matrix $\rho _G$ represents a hypergraph state which is entangled with respect to the cut set $T$. Then the partial transpose $\rho ^{\tau _T}_G$ of $\rho _G$ with respect to the cut $T$ has at least one negative eigenvalue. — A Boolean Functions Theoretic Approach to Quantum Hypergraph States and Entanglement (Supriyo Dutta) [similarity 0.64]
- 2022 arXiv:2202.03321v1 Proposition 2.1: Let $\rho _{AB},\sigma _{AB},\tau _{AB}\in \mathrm{D}\left(\mathbb {C}^m\otimes \mathbb {C}^n\right)$, where $\rho _{AB}=t\sigma _{AB}+(1-t)\tau _{AB}$ for some $t\in (0,1)$. If $\lambda _{\min }\left(\rho ^{\t_ A}_{AB}\right)=-\frac12$, i.e., the minimal eige — A characterization of maximally entangled two-qubit states (Junjun Duan, Lin Zhang, Quan Qian) [similarity 0.63]
- 2022 arXiv:2202.03321v1 Proposition 2.3: All eigenvalues of $| \psi \rangle \! \langle \psi |^{\t_ A}$ is given by $\left\{ \sigma ^2_1,\ldots ,\sigma ^2_d; \pm \sigma _i\sigma _j(1\leqslant i< j\leqslant d)\right\} $. — A characterization of maximally entangled two-qubit states (Junjun Duan, Lin Zhang, Quan Qian) [similarity 0.62]
- 2024 arXiv:2405.04438v3 Corollary 1.26: If $\widehat{\rho }_G$ is NPT, then $\widehat{\rho }_{\operatorname{PG}}$ is NPT as well. — Positivity and entanglement of polynomial Gaussian integral operators (Richárd Balka, András Csordás, Gábor Homa) [similarity 0.61]

### zbMATH Open: undistillable state many negative eigenvalues partial transposition
- Unchecked. TimeoutError: The read operation timed out

### Zenodo: undistillable state many negative eigenvalues partial transposition
- 2018 Simple class of bound entangled states based on the properties of the antisymmetric subspace — Piani, Marco; Sindici, Enrico [doi:10.5281/zenodo.1172433]
- 2025 Unlocking State-Tracking in Linear RNNs Through Negative Eigenvalues — Grazzi, Riccardo; Siems, Julien; Zela, Arber [doi:10.48550/arXiv.2411.12537]
- 2024 Introduction to Machine Learning — Bandyopadhyay, Yajnavalkya [doi:10.5281/zenodo.13799024]
- 2026 AME(8,6) Existence Problem: Nontrivial Two-Eigenvalue Product Symmetries Require at Least Five Balanced Factors: The (8,6) existence problem (Open Quantum Problems 35): involution and rank restrictions on product symmetries — Yu, Yi [doi:10.5281/zenodo.24803811]
- 2008 Partial Transposes of Permutation Matrices — Qing-Hu, Hou; Toufik, Mansour; Simone, Severini [doi:10.5281/zenodo.10100594]
- 2004 FIGURE 2 in Molecular phylogenetics of Chaetodon and the Chaetodontidae (Teleostei: Perciformes) with reference to morphology — Littlewood, D. Timothy J.; Mcdonald, Sarah M.; Gill, Anthony C. [doi:10.5281/zenodo.5028935]
- 2024 Characterizing the Entanglement of Anyonic Systems using the Anyonic Partial Transpose — Kirchner, Nico; Choi, Wonjune; Pollmann, Frank [doi:10.5281/zenodo.10825841]
- 2026 Cutoff for cyclic-to-random transpositions — Shmalo, Yitzchak [doi:10.5281/zenodo.25243751]
- 2026 Sharp L^p and Sobolev integrability of invariant densities for random switching between two affine flows with a common linear part — Shmalo, Yitzchak [doi:10.5281/zenodo.25022246]
- 2025 ssoelvsten/bdd-benchmark: VMCAI 2026 — Steffan Sølvsten; Nils Husung; Anna Blume [doi:10.5281/zenodo.17552837]
- 2023 ELIMINATING LANGUAGE INTERFERENCE IN SECONDARY SCHOOLS — Mamadjanova Nozimaxon Azimxodjayevna [doi:10.5281/zenodo.7835243]
- 1909 A System of Medicine: — Writers, Many [doi:10.1097/00000441-190901000-00016]
- 2023 EFFECTS OF PARTIAL IMPLEMENTATION OF NEGOTIATION OUTCOMES ON PERFORMANCE OF CIVIL SERVANTS IN KWARA STATE, NIGERIA — Echebius ACHUGO; Hezekiah Olufemi ADETAYO; Lanre Raphael OLANIPEKUN [doi:10.5281/zenodo.7807966]
- 2018 Auxetic lightweight composite panels – enhanced mechanical properties and vibration damping in transportation structures — V.H. Carneiro; J. Meireles [doi:10.5281/zenodo.1491418]
- 2010 Combining UCT and Nested Monte Carlo Search for Single-Player General Game Playing — Méhat, Jean; Cazenave, Tristan [doi:10.1109/tciaig.2010.2088123]
- 2025 Chiral induced spin selectivity: How many transmission eigenvalues are in molecular junctions? — Pototschnig, Ulrich [doi:10.5281/zenodo.17789877]
- 2026 Uniform Slope-1 Entanglement-Breaking Bounds for Transpose-Invariant PPT Compositions, High-Fidelity Depolarizing Thresholds, and a Dimension-15 Single-Channel PPT^2 Counterexample — Henry, Kias [doi:10.5281/zenodo.24964330]
- 2022 Musique et violence : questions d'épistémologie — Velasco-Pufleau, Luis [doi:10.48350/165343]
- 2024 Nonrelativistic Limit of Dirac Equation Equivalent to Third Order Expansion of Relativistic Wave Equations? Part II — Ruggeri, Francesco R. [doi:10.5281/zenodo.12194027]
- 2026 CLINICAL AND DIAGNOSTIC FEATURES OF TRANSPOSITION OF THE GREAT ARTERIES IN NEWBORNS AND MODERN PRINCIPLES OF MANAGING CRITICAL HEMODYNAMIC CONDITIONS — Teshaboyev Umidjon Makhamatjon ugli; Worldly Knowledge Publishing Centre [doi:10.5281/zenodo.25133012]

### Public GitHub repositories and forks for undistillable state many negative eigenvalues partial transposition
- (no hits)

### Lean repositories including README files for undistillable state many negative eigenvalues partial transposition
- (no hits)

### arXiv: bound entangled logarithmic negativity unbounded
- (no hits)

### OpenAlex: bound entangled logarithmic negativity unbounded
- 2020 Bound states for logarithmic Schrödinger equations with potentials unbounded below — Chengxiang Zhang, Xu Zhang [doi:10.1007/s00526-019-1677-y] (cited 24; Crossref fallback)
- 2021 Unbounded generalization of logarithmic representation of infinitesimal generators — Yoritaka Iwata [doi:10.22541/au.161114046.61466890/v1] (cited 0; Crossref fallback)
- ? Non-Negativity, Zero Lower Bound and Affine Interest Rate Models — Guillaume Roussellet [doi:10.70675/43bb2d8fz7da4z4d44z8a7ezafbb2eb70a7d] (cited 0; Crossref fallback)
- 2021 On the Negativity of the Walsh–Kaczmarz–Riesz Logarithmic Kernels — György Gát, Gábor Lucskai [doi:10.1556/314.2021.00018] (cited 0; Crossref fallback)
- 2000 Logarithmic Derivatives of Heat Kernels and Logarithmic Sobolev Inequalities with Unbounded Diffusion Coefficients on Loop Spaces — Shigeki Aida [doi:10.1006/jfan.2000.3592] (cited 19; Crossref fallback)
- 2026 Logarithmic negativity typically equals exact entanglement cost — Bowen Ouyang, Jonah Kudler-Flam [doi:10.1103/gbs1-pl4z] (cited 0; Crossref fallback)
- 2005 Logarithmic Negativity: A Full Entanglement Monotone That is not Convex — M. B. Plenio [doi:10.1103/physrevlett.95.090503] (cited 1340; Crossref fallback)
- ? A logarithmic neural network architecture for unbounded non-linear function approximation — J.W. Hines [doi:10.1109/icnn.1996.549076] (cited 14; Crossref fallback)
- 2022 Constant-sized correlations are sufficient to self-test maximally entangled states with unbounded dimension — Honghao Fu [doi:10.22331/q-2022-01-03-614] (cited 9; Crossref fallback)
- 2023 No-Regret Learning with Unbounded Losses: The Case of Logarithmic Pooling — Eric Neyman, Tim Roughgarden [doi:10.52202/075280-0956] (cited 1; Crossref fallback)
- 2023 Logarithmic negativity in out-of-equilibrium open free-fermion chains: An exactly solvable case — Vincenzo Alba, Federico Carollo [doi:10.21468/scipostphys.15.3.124] (cited 25; Crossref fallback)
- 2024 Semiclassical solutions for fractional logarithmic Schrödinger equations with potentials unbounded below — Xiaoming An, Xian Yang [doi:10.12775/tmna.2023.063] (cited 0; Crossref fallback)
- 2018 Logarithmic negativity in Lifshitz harmonic models — M Reza Mohammadi Mozaffar, Ali Mollabashi [doi:10.1088/1742-5468/aac135] (cited 29; Crossref fallback)
- 2020 Dynamics of logarithmic negativity and mutual information in smooth quenches — Hiroyuki Fujita, Mitsuhiro Nishida, Masahiro Nozaki [doi:10.1093/ptep/ptaa078] (cited 3; Crossref fallback)
- 2021 Odd entanglement entropy and logarithmic negativity for thermofield double states — Mostafa Ghasemi, Ali Naseh, Reza Pirmoradian [doi:10.1007/jhep10(2021)128] (cited 10; Crossref fallback)

### TheoremSearch (theorem statements): bound entangled logarithmic negativity unbounded
- 2021 arXiv:1710.02915v3 Lemma 8: There exists an $e<0$ such that $E_b(\rho _R)\leq e$ for all large $R$. — Variational rotating solutions to non-isentropic Euler-Poisson equations with prescribed total mass (Yuan Yuan) [similarity 0.61]
- 2021 arXiv:2110.11825v2 Theorem 1.3 (Entanglement annihilation implies NPPT bound en: The existence of bound entangled quantum states with non-positive partial transpose would follow from the existence of an entanglement annihilating map that is not entanglement breaking. — Annihilating Entanglement Between Cones (Guillaume Aubrun, Alexander Müller-Hermes) [similarity 0.60]
- 2012 arXiv:1203.3974v1 Lemma 3.5: The following inequalities hold for any state $\rho $ on $\mathbf{C}^d \otimes \mathbf{C}^d$,\[ \frac{d}{d+1} \| \rho ^R - E/d \| _1 \leq \| \rho \| _\mathcal{R}\leq \frac{d}{d-1} \| \rho ^R - E/d \| _1 . \] — Realigning random states (Guillaume Aubrun, Ion Nechita) [similarity 0.58]
- 2014 arXiv:1206.3695v3 Lemma 2.5: Let $|\psi _n\rangle =\frac{1}{\sqrt{n}}\sum _{i=1}^n|ii\rangle $ be the maximally entangled state in dimension $n$, then\begin{align} LV_{|\psi _n\rangle }\leq D \frac{n}{\sqrt{\ln n}} \end{align}for certain universal constant $D$. — On the largest Bell violation attainable by a quantum state (Carlos Palazuelos) [similarity 0.58]
- 2022 arXiv:2108.09139v4 Theorem 4.2: The inequalities\begin{align*} C_R\leq E_R\leq \frac{1}{\tau ({\mathcal{U}})}C_R\end{align*}hold. In particular, this bound is sharp in the sense that for any $\delta >0$ there exist instances such that\begin{align*} E_R \geq \frac{1-\delta }{\tau ({\mathcal{U — Robust Market Equilibria under Uncertain Cost (Christian Biefel, Frauke Liers, Jan Rolfes) [similarity 0.58]
- 2019 arXiv:1803.09788v2 Proposition 1.4: For all unit length tensors $T \in ({\mathbb C}^n)^{\otimes k}$, we have\[ E(T)\leq F(T) \leq (k-1) \log _2(n). \] — Highly entangled tensors (Harm Derksen, Visu Makam) [similarity 0.58]
- 2023 arXiv:2303.06185v2 Theorem 3: Let $H$ be a separable Hilbert space, with the inner product $\langle .,.\rangle $. Let $u$ and $v$ be nonzero vectors in $H$, such that $u$ is not a multiple of $v$. Let $$ w=\frac {1}{||u||^2}u\otimes u+\frac {1}{||v||^2}v\otimes v \in H\otimes H. $$ There i — Coherent states and entropy (Tatyana Barron, Alexander Kazachek) [similarity 0.58]
- 2025 arXiv:2505.16804v2 Lemma 3.1 (\cite{W19}, Proposition 20): There is $\Cl {A_Lambda}> 0$ such that for any $\Lambda \subset \mathbb {Z}^2$, $\rho \in \mathrm{CDens}_{\Lambda }$,\begin{equation*} \log _2(1+\mathrm{d}_{\Lambda }(\rho ) ) \leq A_{\Lambda }(\rho )\leq \Cr {A_Lambda} \Big(|\mathcal{S}_0(\rho )| + \sum _{k=1 — Quantitative delocalization for solid-on-solid models at high temperature and arbitrary tilt (Sébastien Ott, Florian Schweiger) [similarity 0.58]
- 2021 arXiv:2110.11825v2 Theorem 1.2 (Theorem 4 in~ \cite{muller2016positivity}): The existence of bound entangled quantum states with non-positive partial transpose would follow from the existence of a positive map $P:\mathcal{M}_{d_A}\rightarrow \mathcal{M}_{d_B}$ satisfying the following two conditions:\begin{enumerate} \item Neither $P$ — Annihilating Entanglement Between Cones (Guillaume Aubrun, Alexander Müller-Hermes) [similarity 0.58]
- 2022 arXiv:2009.04469v3 Lemma 5: Let $\rho $ and $\sigma $ be quantum states of the Hilbert space $\mathcal{H}_A\otimes \mathcal{H}_B$ such that $\rho _B = \sigma _B$. Then,\begin{equation} \left|S(\rho ) - S(\sigma )\right| \le 2\ln \dim \mathcal{H}_A\, . \end{equation}\begin{proof} We have  — The Quantum Wasserstein Distance of Order 1 (Giacomo De Palma, Milad Marvian, Dario Trevisan) [similarity 0.58]

### zbMATH Open: bound entangled logarithmic negativity unbounded
- Unchecked. TimeoutError: The read operation timed out

### Zenodo: bound entangled logarithmic negativity unbounded
- 2024 Highly entangled stationary states from strong symmetries — Li, Yahui; Pollmann, Frank; Read, Nicholas [doi:10.5281/zenodo.13292265]
- 2023 Finite Temperature Entanglement Negativity of Fermionic Symmetry Protected Topological Phases and Quantum Critical Points in One Dimension — Choi, Wonjune; Knap, Michael; Pollmann, Frank [doi:10.5281/zenodo.10058476]
- 2026 Logarithmic-Grid Energy Cascades and Dissipative Regularization Thresholds in 3D Viscous Flows — RUSIASHVILI, GIORGI [doi:10.5281/zenodo.24919642]
- 2022 Data for Entanglement of Orbital Angular Momentum in Non-Sequential Double Ionization — Maxwell, Andrew S.; Madsen, Lars Bojer; Lewenstein, Maciej [doi:10.5281/zenodo.6610379]
- 2025 Three Technical Blocks for an Effective Reduction Toward the Riemann Hypothesis — Caraccioli Abrego, Ricardo Adonis [doi:10.5281/zenodo.16899990]
- 2026 Spectral Thresholds, Absolute Separability, Maximal Witness Negativity, and Volumes of Absolutely PPT States — Correia, Tomás [doi:10.5281/zenodo.25362643]
- 2026 Radical-Pair Reactions May Generate Entanglement Between Nuclear Spins — inquantio [doi:10.5281/zenodo.24550620]
- 2026 Unbounded violations of Hertz–Jabbour–Cerf's uncertainty bound: A pure-ensemble extension of Huang's concavity counterexample — Ma, Haobo; Zhang, Wenlin [doi:10.5281/zenodo.24377112]
- 2024 Characterizing the Entanglement of Anyonic Systems using the Anyonic Partial Transpose — Kirchner, Nico; Choi, Wonjune; Pollmann, Frank [doi:10.5281/zenodo.10825841]
- 2026 Minimax Quantum State Tomography with Periodic Clifford Measurements — Zhao, Hongru [doi:10.5281/zenodo.22906023]
- 2026 A Pell-Orbit Certificate Framework for Prime-Power Coordinates in Quadratic-Exponential Diophantine Equations — Hall, Matthew [doi:10.5281/zenodo.21461687]
- 1903 Reviews of Books — Bound, J. H. [doi:10.1093/ehr/xviii.lxix.148]
- 2025 Data simulations from: A new eco-physical, individual-based model of humpback whale (Megaptera novaeangliae, Borowski, 1781) swimming and diving. — Coston-Guarini, Jennifer [doi:10.5281/zenodo.15846700]
- 2026 Unbounded logarithmic limsup in Erdős Problem 684 via shifted carry scheduling — Bae, Ji Ho [doi:10.5281/zenodo.22264212]
- 2026 Transient objective convergence of spectrally weighted gradient descent — Anonymous [doi:10.5281/zenodo.24001734]
- 2025 An Explicit Chebyshev-Type Inequality for Bounding Gaps Between Consecutive Prime Numbers — Domingo, Liyan Elyt S.; Gregorio, Elvea Venice B.; Tubo Jr., Junnibert P. [doi:10.5281/zenodo.17700328]
- 2026 Bipolar-variable locality bounds the controlled interface of a Hilbert-lattice term — Higuchi, Joaquim Reizi [doi:10.5281/zenodo.25537548]
- 2026 Sharp Logarithmic-Product Bounds for List Replicability of Sign Matrices — Zhang, Guangjian [doi:10.5281/zenodo.24024852]
- 2026 Sharp Logarithmic-Product Bounds for List Replicability of Sign Matrices — Zhang, Guangjian [doi:10.5281/zenodo.24025020]
- 2021 Improving learning and life skills for marginalized children: Scaling the Learner Guide Program in Tanzania — Hannahan, Patrick; Perlman Robinson, Jenny; Kwauk, Christina [doi:10.5281/zenodo.24020792]

### Public GitHub repositories and forks for bound entangled logarithmic negativity unbounded
- (no hits)

### Lean repositories including README files for bound entangled logarithmic negativity unbounded
- n1stal/conjecture-lab (2026-12-21) https://github.com/n1stal/conjecture-lab Open mathematical conjectures, original proofs and counterexamples checked in Lean 4; citable results with pinned sources and Palomar verification.
- futurepaul/bitcoinmath (2026-12-23) https://github.com/futurepaul/bitcoinmath Open-source Lean 4 research monorepo: Bitcoin/elliptic-curve cryptography (secp256k1, NIST P-521, ECPP, Weil bounds), finite-field & multiplicative complexity, and Boolean/algebrai
- dvgyl/math-and-theory (2026-11-04) https://github.com/dvgyl/math-and-theory Mathematical research, counterexamples, and Lean 4 proofs in mathematics, optimization, quantum information, and theoretical computer science. Fully autonomous agentic research by 
- alexodas/TruncatedSieveFlux (2026-12-23) https://github.com/alexodas/TruncatedSieveFlux Formalized research on Möbius rounding errors, arithmetic inverse problems and exact spectral recovery of the Riemann zeta function, using Lean 4 and Mathlib.
- ssenge/LAIF (2026-12-23) https://github.com/ssenge/LAIF 
- sarveshkapre/discoveries (2026-12-22) https://github.com/sarveshkapre/discoveries An open record of AI-assisted scientific discoveries, mathematical proofs, counterexamples and novel research results, with reproducible evidence.
- Stratum-Research-Group/0.LeanMathlibs_proofed (2026-12-19) https://github.com/Stratum-Research-Group/0.LeanMathlibs_proofed Locally verified Lean 4 / Mathlib proofs (formal-math & openai-math)
- xiyin137/PhysicsLogic (2026-10-26) https://github.com/xiyin137/PhysicsLogic 
- mischa-thisness/PhysProof (2026-12-23) https://github.com/mischa-thisness/PhysProof M-Gemini · Kernel-checked mathematical physics in Lean 4.37: 1,778+9,095 modules, 43.5k+ theorems, 102 graded headlines, 0 native_decide, 0 escape hatches, CC0-1.0.
- clareLab/math (2026-12-23) https://github.com/clareLab/math 
- praveenperera/bitcoinmath (2026-12-20) https://github.com/praveenperera/bitcoinmath Open-source Lean 4 research monorepo: Bitcoin/elliptic-curve cryptography (secp256k1, NIST P-521, ECPP, Weil bounds), finite-field & multiplicative complexity, and Boolean/algebrai
- dulcedu/bitcoinmath (2026-12-20) https://github.com/dulcedu/bitcoinmath Open-source Lean 4 research monorepo: Bitcoin/elliptic-curve cryptography (secp256k1, NIST P-521, ECPP, Weil bounds), finite-field & multiplicative complexity, and Boolean/algebrai
- denoflore/bitcoinmath (2026-12-20) https://github.com/denoflore/bitcoinmath Open-source Lean 4 research monorepo: Bitcoin/elliptic-curve cryptography (secp256k1, NIST P-521, ECPP, Weil bounds), finite-field & multiplicative complexity, and Boolean/algebrai
- karlesmarin/formalizations (2026-12-22) https://github.com/karlesmarin/formalizations Lean 4 / Mathlib formalizations, organized like Mathlib
- 813ram/XiYinPhysLgc (2026-10-26) https://github.com/813ram/XiYinPhysLgc Copy of Xi Yin's Physics Logic, Nov 11.

### arXiv: negative partial transpose undistillable rank five two qutrits
- (no hits)

### OpenAlex: negative partial transpose undistillable rank five two qutrits
- 2026 Two-copy distillability of one-copy-undistillable negative-partial-transpose states in every dimension — G. Tabia, Kai-Siang Chen, Min-Hsiu Hsieh [arXiv:2608.08836] (cited 2; Semantic Scholar fallback)
- 2025 Entanglement distillation on symmetric two-qutrit entangled states of rank five — Zi-Hua Song, Lin Chen, Yongge Wang [doi:10.1142/s021974992550039x] (cited 1; Semantic Scholar fallback)
- 2011 Description of rank four entangled states of two qutrits having positive partial transpose — Lin Chen, D. Dokovic [doi:10.1063/1.3663837] (cited 43; Semantic Scholar fallback)
- 2026 Entanglement Distillation of some Rank-Five Symmetric NPT States in Two-Qutrit Systems — Yu-Wei Lei, Zi-Hua Song, Lin Chen [arXiv:2608.03710] (cited 0; Semantic Scholar fallback)
- 2016 Non-positive-partial-transpose quantum states of rank four are distillable — Lin Chen, D. Djoković [doi:10.1103/PhysRevA.94.052318] (cited 16; Semantic Scholar fallback)
- 2006 Bound Entangled States With Negative Partial Transpose Exist — Indrani Chattopadhyay, D. Sarkar [https://www.semanticscholar.org/paper/cc79a1822a3a9e29c5f2e3ccb4a5ca0a91eac86c] (cited 0; Semantic Scholar fallback)
- 2026 On the two-copy distillability of Werner states and a new partial trace inequality — Thomas C. Fraser, F. Huber, B. Pozsgay [arXiv:2607.24309] (cited 7; Semantic Scholar fallback)
- 2003 Classes of n-copy undistillable quantum states with negative partial transposition — Somshubhro Bandyopadhyay, V. Roychowdhury [doi:10.1103/PhysRevA.68.022319] (cited 18; Semantic Scholar fallback)
- 2026 Sharp Plucker Geometry for Three-Copy Werner Distillation — Tian-hao Wu, Qi-Ran Zou [arXiv:2608.02647] (cited 1; Semantic Scholar fallback)
- 2026 Bargmann Invariants Are Insufficient for Complete Local-Unitary Orbit Discrimination — Lin Zhang, Bing Xie [arXiv:2609.11090] (cited 2; Semantic Scholar fallback)
- 2026 Finite-time negativity freezing dynamics in $4 \otimes 4$ quantum systems — Wen-Lin Zhang, Mazhar Ali, Hao Ma [arXiv:2611.39402] (cited 0; Semantic Scholar fallback)
- 2026 Complete Unconditional Resolution of Marcus's Block-Permanent Conjecture at Order Six via a Three-Channel Multi-Bend Walled-Brauer Decomposition and Exact Rational LDL^T Certificates — Samuil Petkov [https://www.semanticscholar.org/paper/000558cf5118281ec4bafe73be9c75fa12686ce9] (cited 1; Semantic Scholar fallback)
- 2026 A Uniform 0.6578 Transposition Bound for Trace-Annihilating Quantum Perturbations and Unitary Maximizer Classification — Tomás Correia [doi:10.5281/zenodo.25294621] (cited 0; Semantic Scholar fallback)
- 2019 Investigating bound entangled two-qutrit states via the best separable approximation — A. Gabdulin, A. Mandilara [doi:10.1103/PhysRevA.100.062322] (cited 5; Semantic Scholar fallback)
- 2020 8 Boolean Atoms Spanning the 256-Dimensional Entanglement-Probability Three-Set Algebra of the Two-Qutrit Hiesmayr-Loffler Magic Simplex of Bell States — P. B. Slater [https://www.semanticscholar.org/paper/15fc80017773050369b23b686f91d13863cc58d7] (cited 1; Semantic Scholar fallback)

### TheoremSearch (theorem statements): negative partial transpose undistillable rank five two qutrits
- 2013 arXiv:1210.1088v5 Theorem 3.4: Every two-qutrit PPT entangled edge state of rank four is the difference of scalar multiples of two separable states with rank five. — Separable states with unique decompositions (Kil-Chan Ha, Seung-Hyeok Kye) [similarity 0.67]
- 2023 arXiv:2204.01685v2 Lemma 3: \cite{Horodecki2003entanglement} Let $X\in (\mathcal{M}_{d_A}\otimes \mathcal{M}_{d_B})^+$ be a positive matrix such that\begin{equation*} \operatorname {rank}X < \max \{ \operatorname {rank} \operatorname{Tr}_A X, \operatorname {rank} \operatorname{Tr}_B X \} — Bi-PPT channels are entanglement breaking (Alexander Müller-Hermes, Satvik Singh) [similarity 0.65]
- 2023 arXiv:2204.01685v2 Lemma 4: Let $X\in (\mathcal{M}_{d_A}\otimes \mathcal{M}_{d_B})^+$ be a positive matrix such that\begin{equation*} \operatorname {rank}X \leq \max \{ \operatorname {rank}\operatorname{Tr}_A X, \operatorname {rank} \operatorname{Tr}_B X \} . \end{equation*}Then, $X$ is  — Bi-PPT channels are entanglement breaking (Alexander Müller-Hermes, Satvik Singh) [similarity 0.64]
- 2010 arXiv:0905.3646v2 Proposition 5: A state with a density matrix $\rho $ on a bi-partite space $\mathcal {H}_N=\mathcal {H}_K\otimes \mathcal {H}_M$ is one-copy undistillable if and only if the $2$-entangled numerical range of its partial transpose is contained in the nonnegative semiaxis, $\La — Restricted numerical range: a versatile tool in the theory of quantum information (Piotr Gawron, Zbigniew Puchała, Jarosław Adam Miszczak) [similarity 0.62]
- 2013 arXiv:1212.5851v2 Corollary 2.3: Let $\rho\in\mathcal{M}_m\otimes\mathcal{M}_m$ be a bipartite density matrix. If either $m=2$ and ${\rm rank}(\rho_1)\leq3$ or $m=3$ and ${\rm rank}(\rho_1)\leq2$, then $\rho$ is separable iff it is PPT. — Constructing positive maps from block matrices (Yu Guo, Heng Fan) [similarity 0.62]
- 2021 arXiv:2012.02429v2 Theorem 6.13: No correlation matrix whose rank is $3$ and whose orthogonality graph is the orthogonality graph of a minimal UPB in $\mathbb {C}^3 \otimes \mathbb {C}^3$ can be CPSD. — Positively Factorizable Maps (Jeremy Levick, Mizanur Rahaman) [similarity 0.61]
- 2010 arXiv:0905.3646v2 Proposition 6: Let $\rho $ correspond to a state on a bi-partite space $\mathcal {H}_N=\mathcal {H}_K\otimes \mathcal {H}_M$. For any integer $n$, the state is $n$-copy undistillable if and only if the $2$-entangled numerical range of $\left (\1\otimes T\right )\rho ^{\otime — Restricted numerical range: a versatile tool in the theory of quantum information (Piotr Gawron, Zbigniew Puchała, Jarosław Adam Miszczak) [similarity 0.60]
- 2022 arXiv:2202.03321v1 Proposition 2.6: Let $\rho _{AB}\in \mathrm{D}\left(\mathbb {C}^n\otimes \mathbb {C}^n\right)$ be a quantum state. If the PT-moment vector of $\rho _{AB}$ is $\boldsymbol {p}^{(n^2)} = (p_1,\ldots ,p_{n^2})$, where $p_k = \frac{(n+1)+(n-1)(-1)^k}{2n^{k-1}}$. Then $\lambda _{\m — A characterization of maximally entangled two-qubit states (Junjun Duan, Lin Zhang, Quan Qian) [similarity 0.60]
- 2024 arXiv:2408.11684v1 Theorem 5: Let $\rho $ be a mixed state on the Hilbert space $\mathcal {H}_{mn}$ with $m\leq n$. If the following condition holds: \begin {eqnarray}\label {MNNPPT} && \lambda _{\frac {(m-1)(m-2)}{2}+1}+\lambda _{\frac {(m-1)(m-2)}{2}+2}+\cdots +\lambda _{\frac {(m-1)m}{2 — Criteria of absolutely separability from spectrum for qudit-qudits states (Liang Xiong, Nung-Sing Sze) [similarity 0.59]
- 2015 arXiv:1503.05995v1 Proposition 4.4: There exists $\xi \in {\mathcal H}_A\otimes {\mathcal H}_B\otimes {\mathcal H}_C$ such that ${\text{\rm SR}}\, (\xi )=(\alpha ,\beta ,\gamma )$ if and only if $(\alpha ,\beta ,\gamma )\in \Sigma _{a,b,c}$. — Various notions of positivity for bi-linear maps and applications to tri-partite entanglement (Kyung Hoon Han, Seung-Hyeok Kye) [similarity 0.59]

### zbMATH Open: negative partial transpose undistillable rank five two qutrits
- Unchecked. HTTPError: HTTP Error 502: Proxy Error

### Zenodo: negative partial transpose undistillable rank five two qutrits
- 2026 Componentwise-Minimal Qutrit Transpose-Degradable Channels, Exact (3, 4, 3) Obstructions, and an Infinite SL(2, F_{2^n}) Bent-Pauli Family with Unbounded Exact Capacity — Henry, Kias [doi:10.5281/zenodo.24945753]
- 2026 Saturation of the partial-transpose rank bound at Schmidt rank two: resolving Wang and Chen's open problem — Ma, Haobo; Zhang, Wenlin [doi:10.5281/zenodo.25452732]
- 2026 Delayed failure of multiplicativity in exact PPT distillation — Zhang, Yuxuan [doi:10.5281/zenodo.25417728]
- 2026 The minimal dimensions for strict transpose degradability are (2,5,4) and (3,5,3) — Yu, Yi [doi:10.5281/zenodo.25113198]
- 2018 Simple class of bound entangled states based on the properties of the antisymmetric subspace — Piani, Marco; Sindici, Enrico [doi:10.5281/zenodo.1172433]
- 2026 Rank-method barriers for Naslund's crossing problem — GREEN, Evan [doi:10.5281/zenodo.24539035]
- 2008 Partial Transposes of Permutation Matrices — Qing-Hu, Hou; Toufik, Mansour; Simone, Severini [doi:10.5281/zenodo.10100594]
- 2026 Absolute PPT and absolute separability for two qutrits — Yu, Yi [doi:10.5281/zenodo.24658450]
- 2024 Characterizing the Entanglement of Anyonic Systems using the Anyonic Partial Transpose — Kirchner, Nico; Choi, Wonjune; Pollmann, Frank [doi:10.5281/zenodo.10825841]
- 2025 Quantifying mixed-state entanglement via partial transpose and realignment moments — Tarabunga, Poetri Sonya; Haug, Tobias [doi:10.5281/zenodo.17037053]
- 2026 mxym/math: APPT and absolute separability for fixed upper deviations, rank limits and two-level spectra — mxym; Codex [doi:10.5281/zenodo.25546796]
- 2026 NPT states with zero distillable secret key and the relative entropy of secrecy — Blakaj, Vjosa; Horodecki, Karol; Poszwa, Szymon [doi:10.48550/arXiv.2611.37775]
- 2026 Negative mutual information in time in the smallest dimensions — Anonymous [doi:10.5281/zenodo.24269629]
- 2026 Reset Resource Frontiers for Source-Tagged Quantum Records — Zhang, Qingchun [doi:10.5281/zenodo.23873640]
- 2026 AME(8,6) Existence Problem: Nontrivial Two-Eigenvalue Product Symmetries Require at Least Five Balanced Factors: The (8,6) existence problem (Open Quantum Problems 35): involution and rank restrictions on product symmetries — Yu, Yi [doi:10.5281/zenodo.24803811]
- 2021 Symmetry-resolved entanglement detection using partial transpose moments — Neven, Antoine; Carrasco, Jose; Vitale, Vittorio [doi:10.1038/s41534-021-00487-y]
- 2023 Entomobrya margaretae Gruia 1967 — Winkler, Daniel; Grujić, Nikola Z.; Fiera, Cristina [doi:10.5281/zenodo.8407538]
- 2026 Two-qutrit entanglement invisible to real witnesses under every local filter — Anonymous [doi:10.5281/zenodo.24540619]
- 2026 Eventual Partial-Transpose Norm Equality at Photon Threshold Two for Arbitrary Photon Numbers — Henry, Kias [doi:10.5281/zenodo.23955775]
- 2026 A Sharp Rank-r Partial-Trace Inequality — Gershuni, Elazar [doi:10.5281/zenodo.21687943]

### Public GitHub repositories and forks for negative partial transpose undistillable rank five two qutrits
- (no hits)

### Lean repositories including README files for negative partial transpose undistillable rank five two qutrits
- LionSR/NPTEnt (2026-12-19) https://github.com/LionSR/NPTEnt Lean verification of NPT bound-entanglement criteria, with reusable QICLean foundations and exact finite certificates.
- michaelreaton/lean-proofs (2026-12-14) https://github.com/michaelreaton/lean-proofs Machine-checked proofs in Lean 4

### arXiv: NPT bound entangled
- arXiv:2611.34921v2 (2026-11-25) Bound Entanglement with Negative Partial Transpose Exists in Every Local Dimension at Least Three — Islam Faisal
- arXiv:2110.02113v2 (2021-10-05) Halos and undecidability of tensor stable positive maps — Mirte van der Eyden, Tim Netzer, Gemma De las Cuevas
- arXiv:1907.02552v7 (2019-07-04) Entanglement of a bipartite channel — Gilad Gour, Carlo Maria Scandolo
- arXiv:0711.2613v2 (2007-11-16) A few steps more towards NPT bound entanglement — Łukasz Pankowski, Marco Piani, Michał Horodecki
- arXiv:0609050v3 (2006-09-06) NPT Bound Entanglement- The Problem Revisited — Indrani Chattopadhyay, Debasis Sarkar
- arXiv:0510035v3 (2005-10-05) The distillability problem revisited — Lieven Clarisse
- arXiv:0104095v2 (2001-04-19) Distillability via protocols respecting the positivity of partial transpose — Tilo Eggeling, Karl Gerd H. Vollbrecht, Reinhard F. Werner

### OpenAlex: NPT bound entangled
- 2009 Entangled and bound — Antonio Acín [doi:10.1038/nphys1401] (cited 5; Crossref fallback)
- 2007 Class of positive-partial-transpose bound entangled states associated with almost any set of pure entangled states — Marco Piani, Caterina E. Mora [doi:10.1103/physreva.75.012305] (cited 46; Crossref fallback)
- 2021 Postextension Politics of the NPT — Michal Onderco [doi:10.11126/stanford/9781503628922.003.0007] (cited 0; Crossref fallback)
- 2026 Introduction: Bound waters, entangled routes — Amar Wahab [doi:10.13169/jofstudindentleg.6.2.0002] (cited 0; Crossref fallback)
- 2001 Four-party unlockable bound entangled state — John A. Smolin [doi:10.1103/physreva.63.032306] (cited 161; Crossref fallback)
- 2009 W-like bound entangled states and secure key distillation — R Augusiak, P Horodecki [doi:10.1209/0295-5075/85/50001] (cited 7; Crossref fallback)
- 2011 Continuous-variable multipartite unlockable bound entangled Gaussian states — Jing Zhang [doi:10.1103/physreva.83.052327] (cited 10; Crossref fallback)
- 2026 Rank-based entanglement detection for bound entangled states — Aabhas Gulati [doi:10.1103/4r1h-njb6] (cited 1; Crossref fallback)
- 2004 Bound Entanglement Provides Convertibility of Pure Entangled States — Satoshi Ishizaka [doi:10.1103/physrevlett.93.190501] (cited 48; Crossref fallback)
- 2001 Multipartite Bound Entangled States that Violate Bell’s Inequality — W. Dür [doi:10.1103/physrevlett.87.230402] (cited 76; Crossref fallback)
- 2024 Effect of quantum information scrambling on bound entangled states — Suprabhat Sinha [doi:10.1088/1402-4896/ad5912] (cited 1; Crossref fallback)
- 2017 Family of nonlocal bound entangled states — Sixia Yu, C. H. Oh [doi:10.1103/physreva.95.032111] (cited 23; Crossref fallback)
- 2022 Comparative Dynamical Study of a Bound Entangled State — Suprabhat Sinha [doi:10.1007/s10773-022-05269-6] (cited 2; Crossref fallback)
- 2026 Ancilla-assisted quantum process tomography using bound entangled states — Gurvir Singh [doi:10.1103/p1ks-qpnr] (cited 0; Crossref fallback)
- 2006 Construction of bound entangled edge states with special ranks — Lieven Clarisse [doi:10.1016/j.physleta.2006.07.045] (cited 34; Crossref fallback)

### TheoremSearch (theorem statements): NPT bound entangled
- 2015 arXiv:1502.05630v2 Theorem 4 (Non-trivial tensor-stable positivity implies NPPT: If there exists a non-trivial tensor-stable positive map $\mathcal{P}:\mathcal{M}_{d_1}\rightarrow \mathcal{M}_{d_2}$, then there exist NPPT bound-entangled states~ \cite{PhysRevLett.80.5239,PhysRevA.61.062313,PhysRevA.61.062312} in $\mathcal{M}_{d_1}\otimes \ — Positivity of linear maps under tensor powers (Alexander Müller-Hermes, David Reeb, Michael M. Wolf) [similarity 0.65]
- 2021 arXiv:2110.11825v2 Theorem 1.3 (Entanglement annihilation implies NPPT bound en: The existence of bound entangled quantum states with non-positive partial transpose would follow from the existence of an entanglement annihilating map that is not entanglement breaking. — Annihilating Entanglement Between Cones (Guillaume Aubrun, Alexander Müller-Hermes) [similarity 0.63]
- 2014 arXiv:1409.5093v1 Theorem 3.1: Let $\mathcal{H}=\bigotimes _{r=1}^k \mathcal{H}_r$. Let $P_\mathcal {S}$ be the projection on the completely entangled subspace $\mathcal{S}$. For each $j$, $P_\mathcal {S}$ is not positive under partial transpose at level $j$.In particular, $P_\mathcal {S}$  — Entanglement properties of positive operators with ranges in completely entangled subspaces (R Sengupta, Arvind, Ajit Iqbal Singh) [similarity 0.61]
- 2022 arXiv:2202.03321v1 Proposition 2.6: Let $\rho _{AB}\in \mathrm{D}\left(\mathbb {C}^n\otimes \mathbb {C}^n\right)$ be a quantum state. If the PT-moment vector of $\rho _{AB}$ is $\boldsymbol {p}^{(n^2)} = (p_1,\ldots ,p_{n^2})$, where $p_k = \frac{(n+1)+(n-1)(-1)^k}{2n^{k-1}}$. Then $\lambda _{\m — A characterization of maximally entangled two-qubit states (Junjun Duan, Lin Zhang, Quan Qian) [similarity 0.60]
- 2024 arXiv:2404.19308v1 Theorem 3.1: There is an entangled two-qubit state $\rho _{AB}$ compatible with the given PT-moment vector $\boldsymbol {p}^{(4)}=(p_1,p_2,p_3,p_4)$, where every PT moment $p_k$ is defined by Eq. \eqref{eq:defptm}, if and only if both the following two inequalities hold:\b — A characterization of entangled two-qubit states via partial-transpose-moments (Lin Zhang, Ming-Jing Zhao, Lin Chen) [similarity 0.60]
- 2021 arXiv:2110.11825v2 Theorem 1.2 (Theorem 4 in~ \cite{muller2016positivity}): The existence of bound entangled quantum states with non-positive partial transpose would follow from the existence of a positive map $P:\mathcal{M}_{d_A}\rightarrow \mathcal{M}_{d_B}$ satisfying the following two conditions:\begin{enumerate} \item Neither $P$ — Annihilating Entanglement Between Cones (Guillaume Aubrun, Alexander Müller-Hermes) [similarity 0.60]
- 2010 arXiv:0905.3646v2 Proposition 6: Let $\rho $ correspond to a state on a bi-partite space $\mathcal {H}_N=\mathcal {H}_K\otimes \mathcal {H}_M$. For any integer $n$, the state is $n$-copy undistillable if and only if the $2$-entangled numerical range of $\left (\1\otimes T\right )\rho ^{\otime — Restricted numerical range: a versatile tool in the theory of quantum information (Piotr Gawron, Zbigniew Puchała, Jarosław Adam Miszczak) [similarity 0.58]
- 2007 arXiv:0710.3071v2 Theorem 9: Let $\phi \colon B(H)\to M_n$ be normal positive and nondecomposable. Then there exists a normal state $\rho $ on $B(H)\otimes M_n $ with density operator $h$ such that $t\otimes \iota (h)\geq 0$, while $\iota \otimes \phi (h)$ is not positive. Hence $\rho $ i — Separable states and positive maps (Erling Størmer) [similarity 0.58]
- 2024 arXiv:2408.11684v1 Proposition 3: {\rm \cite {Filippov2017}} Let $\rho $ be a mixed state on the Hilbert space $\mathcal {H}_{mn}$ with $m\leq n$. If $\rho $ is absolutely positive partial transpose (PPT), the following inequalities hold: \begin {equation*} 1+\sqrt {\frac {k \operatorname {tr} — Criteria of absolutely separability from spectrum for qudit-qudits states (Liang Xiong, Nung-Sing Sze) [similarity 0.58]
- 2007 arXiv:math/0701571v1 Corollary 6.3: The PPT condition in the space ${\cal Q}(2) \otimes {\cal S}(n)$ is not sufficient for $Q_+(2) \otimes S_+(n)$-separability for $n \geq 4$. \qed — Semidefinite descriptions of separable matrix cones (Roland Hildebrand) [similarity 0.58]

### zbMATH Open: NPT bound entangled
- Unchecked. HTTPError: HTTP Error 502: Proxy Error

### Zenodo: NPT bound entangled
- 2024 CB2 Receptor Signaling Complexes with Beta-Arrestin-2 and Gi Protein — Abrol, Ravinder; Heo, Eun Ha [doi:10.5281/zenodo.14232007]
- 2021 Entropy-Driven Stochastic Policy for Fast Federated Learning in beyond 5G Edge-RAN — Brahim Aamer; Hatim Chergui; Mustapha Benjillali [doi:10.1109/GLOBECOM46510.2021.9685786]
- 2024 Molecular dynamics simulations of 20 complexes from the Protein-Protein Docking Benchmark — Krapp, Lucien Fabrice; Abriata, Luciano; Dal Peraro, Matteo [doi:10.5281/zenodo.12636581]
- 1903 Reviews of Books — Bound, J. H. [doi:10.1093/ehr/xviii.lxix.148]
- 2025 Data simulations from: A new eco-physical, individual-based model of humpback whale (Megaptera novaeangliae, Borowski, 1781) swimming and diving. — Coston-Guarini, Jennifer [doi:10.5281/zenodo.15846700]
- 2019 Anthophagus angusticollis — Janovska, Marina; Shavrin, Alexey V.; Enushchenko, Ilya V. [doi:10.5281/zenodo.12649529]
- 2019 Anthobium atrocephalum — Janovska, Marina; Shavrin, Alexey V.; Enushchenko, Ilya V. [doi:10.5281/zenodo.12649525]
- 2025 Raw Simulation Data for Paper "Microsecond Molecular Dynamics Simulations of an Alpha-Bungarotoxin Peptide Ligand" — Nowling, Ronald [doi:10.5281/zenodo.15127484]
- 2023 Wound Management Using Negative Pressure Therapy — Mariana Gutiérrez Neri Pérez; Patricia Montzerrat Ursua Tovar; Saul Raciel Cárdenas Martínez [doi:10.5281/zenodo.10250892]
- 2026 Molecular Dynamics Simulations of the ligand binding domain of human iGluR Delta-1 (GluD1) in complex with GABA, D-serine, acetylcholine, and choline — Ericksen, Spencer [doi:10.5281/zenodo.24767385]
- 2025 arc18_site1 — Spiwok, Vojtěch [doi:10.5281/zenodo.15446611]
- 2025 International Law and Nuclear Right — Dr. Mehmet Uçkaç, PhD; Prof, Dr. Mohammad Ekram YAWAR [doi:10.5281/zenodo.16886386]
- 2019 Rybaxis longicornis Leach 1817 — Janovska, Marina; Shavrin, Alexey V.; Enushchenko, Ilya V. [doi:10.5281/zenodo.12649653]
- 2025 Negative Kinetic Energy and Entanglement in Quantum Bound States — Ruggeri, Francesco R. [doi:10.5281/zenodo.14629922]
- 2025 arc523_NiRAN — Spiwok, Vojtech [doi:10.5281/zenodo.15461444]
- 2025 training_results - NPT MIV — O, Edgar [doi:10.26434/chemrxiv-2025-92x2f-v3]
- 2025 An Assessment of the Effectiveness of the Nuclear Non-Proliferation Treaty (NPT) and Emerging Challenges in the 21st Century — Robert Okari Maosa; Dr. Shadrack Kipkoech Sitienei Ph.D. [doi:10.5281/zenodo.16995967]
- 2019 Brachygluta fossulata Reichenbach 1816 — Janovska, Marina; Shavrin, Alexey V.; Enushchenko, Ilya V. [doi:10.5281/zenodo.12649645]
- 2025 Data for work "Variationally optimizing infinite projected entangled-pair states at large bond dimensions: A split-CTMRG approach" — Naumann, Jan; Weerda, Erik Lennart; Schmoll, Philipp [doi:10.5281/zenodo.15038377]
- 2019 Acidota crenata — Janovska, Marina; Shavrin, Alexey V.; Enushchenko, Ilya V. [doi:10.5281/zenodo.12649520]

### Public GitHub repositories and forks for NPT bound entangled
- vibemathing/problem-kcik-4 (2026-09-08) https://github.com/vibemathing/problem-kcik-4 [kcik-4] KCIK Problem 4: Existence of NPT bound entangled states — Vibe Mathing bounty problem repository.
- lluiseriksson/paper142-npt-bound-entanglement-barriers (2026-11-27) https://github.com/lluiseriksson/paper142-npt-bound-entanglement-barriers Paper 142: Exact Walled Brauer Spectral Collapse, d_min=8 Impossibility Barrier, All-d>=8 NPT Bound-Entangled Werner Families, and Equivariant Branch Uniqueness (Lean 4.36.0 + Zero
- lluiseriksson/npt-bound-entanglement-sharp-fidelity-and-threshold (2026-11-27) https://github.com/lluiseriksson/npt-bound-entanglement-sharp-fidelity-and-threshold Sharp Bell-state fidelity ceiling 1/2, exact dimensional threshold d_min=8 via 23 rational duals, and universal Theta(1/sqrt(d)) NPT bound entangled Werner families (20 Lean 4 theo

### Lean repositories including README files for NPT bound entangled
- LionSR/NPTEnt (2026-12-19) https://github.com/LionSR/NPTEnt Lean verification of NPT bound-entanglement criteria, with reusable QICLean foundations and exact finite certificates.
- Sci-GenAI/werner-npt-lean (2026-12-10) https://github.com/Sci-GenAI/werner-npt-lean Lean 4 verification of the Tabia–Hsieh qutrit Werner certificate and its all-copy bound.

### OpenAlex citers of 2611.34921
- 2026 Quantifying mixed-state entanglement via partial transpose and realignment moments — Poetri Sonya Tarabunga, Tobias Haug [doi:10.22331/q-2026-08-19-2194] (cited 2; Crossref fallback)
- 2026 Optimizing the statistical power of negative-partial-transpose-based entanglement tests — Lydia A. Kanari-Naish, Amaya Calvo-Sánchez, Jack Clarke [doi:10.1103/h8gc-sv1v] (cited 0; Crossref fallback)
- 2026 Sparse anisotropic positive maps for qutrit entanglement: Exact indecomposability and positive-partial-transpose geometry — Massimiliano F. Sacchi [doi:10.1103/lbj6-bts5] (cited 0; Crossref fallback)
- 2026 Detecting entanglement from few partial transpose moments and their decay via weight enumerators — Daniel Miller, Jens Eisert [doi:10.1088/1751-8121/ae98c6] (cited 0; Crossref fallback)
- 2026 Construction of three-qubit positive-partial-transpose entangled states of rank 4 — Yonggang Cheng, Lin Chen [doi:10.1103/5672-djvn] (cited 0; Crossref fallback)
- 2026 Entanglement criteria and bound entanglement identification via local random unitaries — Qiao-Qiao Lv, Jin-Min Liang, Zhi-Xi Wang [doi:10.1209/0295-5075/aea703] (cited 0; Crossref fallback)
- 2026 Scaling bound entanglement through local extensions — Robin Krebs, Mariami Gachechiladze [doi:10.1103/tcq7-q96m] (cited 0; Crossref fallback)
- 2026 The cubic Weyl inequality: a lower bound in every dimension and evidence for the Branca–Catino–Dameno–Mastrolia conjecture — Pierre Benaros [doi:10.84077/attila.2611.00024] (cited 0; Crossref fallback)
- 2026 Entanglement detection beyond the local bound with coarsely calibrated measurements — Liang-Liang Sun, Yong-Shun Song, Sixia Yu [doi:10.1103/msmm-46n3] (cited 2; Crossref fallback)
- 2026 Accretive partial transpose matrices and their connections to matrix means — Eman Aldabbas, Mohammad Sababheh [doi:10.1515/math-2025-0223] (cited 0; Crossref fallback)
- 2026 Numerical study of the three-boson bound-state problem in partial-wave and vector-variable formulations — Wolfgang Schadow, Mohammadreza R. Hadizadeh [doi:10.21203/rs.3.rs-10695059/v1] (cited 0; Crossref fallback)
- 2026 Partial transpose as a space-time swap — James Fullwood, Junxian Li [doi:10.1103/glvk-ns5c] (cited 0; Crossref fallback)
- 2026 Bipartite bound information exists — Jef Pauwels, Nicolas Gisin, Renato Renner [doi:10.1103/7b2s-gxy3] (cited 0; Crossref fallback)
- 2026 Regular K 3 -Irregular Graphs of Every Regularity at Least Nine — Zhanhe Zhang [doi:10.2139/ssrn.7415478] (cited 0; Crossref fallback)
- 2026 Geometric Characterization and Feasible Region Analysis of Bipartite Qutrit Bound Entanglement — Mazhar Ali [doi:10.2139/ssrn.7533219] (cited 0; Crossref fallback)
- 2026 Spectral criteria for absolute positive partial transpose (PPT) in qudit-qudit state systems — Liang Xiong, Nung-Sing Sze [doi:10.1063/5.0273779] (cited 0; Crossref fallback)
- 2026 Bound Entanglement Detection in 4 ⊗ 4 Systems via Generalized Choi Maps — Mazhar Ali [doi:10.20944/preprints202602.0393.v1] (cited 0; Crossref fallback)
- 2026 Numerical study of the three-boson bound-state problem in partial-wave and vector-variable formulations — Wolfgang Schadow, M. R. Hadizadeh [doi:10.1038/s41598-026-80968-2] (cited 0; Crossref fallback)
- 2026 Equality Condition for a Matrix Inequality by Partial Transpose — Nalan Wang, Lin Chen [doi:10.1142/s1230161226500071] (cited 0; Crossref fallback)
- 2026 Every Nontrivial Finite MRB Partial Sum Is Irrational Lebsir Version — Marvin Burns [doi:10.2139/ssrn.7442400] (cited 0; Crossref fallback)
- 2026 The three kinds of three-qubit entanglement — Szilárd Szalay [doi:10.22331/q-2026-10-22-2242] (cited 0; Crossref fallback)
- 2026 Revealing effects of the local dimension on a variable-range interacting model by connecting Lieb-Robinson bounds and multipartite entanglement — Keshav Das Agarwal, Debkanta Ghosh, Pritam Halder [doi:10.1103/3d7w-2n3m] (cited 0; Crossref fallback)
- 2026 Positive and Negative Attitudes Toward Artificial Intelligence and E-Healthy Diet Literacy Among Adults: A Partial Least Squares Structural Equation Modeling Study — Çiler Özenir, Canan Altınsoy, Mihrican Çubuk [doi:10.3390/nu18172931] (cited 0; Crossref fallback)
- 2026 Entanglement Labor: How Live Streamers Convert Negative Attention into Productive Content — Garvey Kevin [doi:10.21203/rs.3.rs-11476845/v1] (cited 0; Crossref fallback)
- 2026 Recursive Variance Constrained Partial Least Squares for Adaptive Spectroscopic Calibration — Mou Yi [doi:10.2139/ssrn.7403174] (cited 0; Crossref fallback)

### Later works of first author of 2611.34921
- Unchecked. HTTPError: HTTP Error 429: Too Many Requests

### OpenAlex citers of 1602.04416
- 2025 Equality Condition for a Matrix Inequality by Partial Transpose — Na Wang, Lin Chen [doi:10.1142/s1230161226500071] (cited 1; Semantic Scholar citers fallback)
- 2025 Genuinely entangled subspaces beyond strongly nonlocal unextendible biseparable bases — Subrata Bera, Atanu Bhunia, I. Biswas [doi:10.1103/rr9t-hf1j] (cited 4; Semantic Scholar citers fallback)
- 2025 Spectral characterizations of entanglement witnesses — Zhi-Wei Song, Lin Chen [doi:10.1063/5.0302887] (cited 4; Semantic Scholar citers fallback)
- 2024 Unextendible and strongly uncompletable product bases — Xiao-Fan Zhen, Hui-Juan Zuo, Fei Shi [doi:10.1063/5.0195550] (cited 3; Semantic Scholar citers fallback)
- 2024 Strong quantum nonlocality: Unextendible biseparability beyond unextendible product basis — Atanu Bhunia, Subrata Bera, I. Biswas [doi:10.1103/PhysRevA.109.052211] (cited 15; Semantic Scholar citers fallback)
- 2022 Distillability Problem of 4×4 Monomial Matrices — Yi-Jin Wang, Ao Zhang, Hong Zhang [doi:10.1088/1742-6596/2381/1/012014] (cited 2; Semantic Scholar citers fallback)
- 2021 Proof of a Conjectured 0-Rényi Entropy Inequality With Applications to Multipartite Entanglement — Zhi-Wei Song, Lin Chen, Yize Sun [doi:10.1109/TIT.2022.3227914] (cited 11; Semantic Scholar citers fallback)
- 2020 Locally maximally mixed states — Lin Chen, Mengyao Hu [doi:10.1007/s11128-020-02804-4] (cited 11; Semantic Scholar citers fallback)
- 2020 The distillability of entanglement of bipartite reduced density matrices of a tripartite state — Yize Sun, Lin Chen [doi:10.1088/1751-8121/ab985b] (cited 5; Semantic Scholar citers fallback)
- 2019 Entanglement distillation in terms of a conjectured matrix inequality — Yize Sun, Lin Chen [arXiv:1909.02748] (cited 2; Semantic Scholar citers fallback)
- 2019 A matrix inequality related to the entanglement distillation distillation problem — Li-Long Qian, Lin Chen, D. Chu [arXiv:1908.02428] (cited 3; Semantic Scholar citers fallback)
- 2018 Genuinely entangled subspace with all-encompassing distillable entanglement across every bipartition — Sristy Agrawal, Saronath Halder, Manik Banik [doi:10.1103/PhysRevA.99.032335] (cited 47; Semantic Scholar citers fallback)
- 2018 Generalized Choi states and 2-distillability of quantum states — Lin Chen, Wai-Shing Tang, Yu Yang [doi:10.1007/s11128-018-1880-3] (cited 4; Semantic Scholar citers fallback)
- 2018 Family of bound entangled states on the boundary of the Peres set — Saronath Halder, Manik Banik, Sibasish Ghosh [doi:10.1103/PhysRevA.99.062329] (cited 47; Semantic Scholar citers fallback)
- 2016 Schmidt number of bipartite and multipartite states under local projections — Lin Chen, Yu Yang, Wai-Shing Tang [doi:10.1007/s11128-016-1501-y] (cited 28; Semantic Scholar citers fallback)
- 2026 Two-Copy Stabilization of Arithmetic Quantum Maximal Correlation — T. Newton [doi:10.5281/zenodo.25191170] (cited 1; Semantic Scholar citers fallback)

### Later works of first author of 1602.04416
- Unchecked. HTTPError: HTTP Error 429: Too Many Requests

### OpenAlex citers of 1304.6775
- 2026 Gravitationally Mediated Entanglement in Interferometers with Repeated Splitting — R. Zampieri, S. Bose [arXiv:2610.38840] (cited 0; Semantic Scholar citers fallback)
- 2026 Susceptibility of qudit-qudit entanglement to quantum noise: insights from the negativity rank — Matthew Chen, N. Klco [arXiv:2610.10820] (cited 2; Semantic Scholar citers fallback)
- 2026 The Minimal Dimension of Entangled-Noise Advantage — Xiao-Ke Wang, Zi-Yuan Liu, Ming-Yang Li [arXiv:2609.28367] (cited 0; Semantic Scholar citers fallback)
- 2026 Spectral bounds for the partial transpose — Wei Jiang, Jing-Tao Qiu, Xiao-Dong Yu [arXiv:2609.06617] (cited 0; Semantic Scholar citers fallback)
- 2026 The inverse eigenvalue problem for Partial Transposes of Two-Qubit States and Sharp Entanglement Bounds from Their Low-order Moments — Ruo-Ting Dou, Sheng-Jun Wu, Zeng-Bing Chen [arXiv:2608.29068] (cited 0; Semantic Scholar citers fallback)
- 2026 Entanglement Distillation of some Rank-Five Symmetric NPT States in Two-Qutrit Systems — Yu-Wei Lei, Zi-Hua Song, Lin Chen [arXiv:2608.03710] (cited 0; Semantic Scholar citers fallback)
- 2026 Detecting entanglement of non-Gaussian continuous-variable states from single-copy homodyne measurements — Moritz Straeter, Michael Tsesmelis, L. Kwek [arXiv:2606.28698] (cited 1; Semantic Scholar citers fallback)
- 2026 Noise-robust one-copy distillation protocol for all distillable Bell-diagonal qutrits — Tobias C. Sutter, C. Popp, B. Hiesmayr [doi:10.1103/bgdw-3bln] (cited 0; Semantic Scholar citers fallback)
- 2026 Bounding the entanglement of a state from its spectrum — Jofre Abellanet-Vidal, Guillem Müller-Rigat, Albert Rico [doi:10.22331/q-2026-11-06-2260] (cited 4; Semantic Scholar citers fallback)
- 2026 Entanglement cost of bipartite quantum channel discrimination under positive partial transpose operations — Cheng-Kai Zhu, Shuyu He, Gereon Koßmann [arXiv:2603.12130] (cited 1; Semantic Scholar citers fallback)
- 2026 Learning partial transpose signatures in qubit ququart states from a few measurements — Christian Candeago, Paolo Da Rold, M. Grossi [arXiv:2602.19307] (cited 0; Semantic Scholar citers fallback)
- 2025 Group-theoretic perspective on the positive-partial-transpose and realignment criteria in the magic simplex for bipartite qutrits — Tobias C. Sutter, C. Popp, B. Hiesmayr [doi:10.1103/z7jn-4try] (cited 1; Semantic Scholar citers fallback)
- 2025 Spectral characterizations of entanglement witnesses — Zhi-Wei Song, Lin Chen [doi:10.1063/5.0302887] (cited 4; Semantic Scholar citers fallback)
- 2025 Realignment Criterion: A necessary and sufficient condition for two-qubit $X$-states — A. Gogia, A. Bagga, Satyabrata Adhikari [arXiv:2506.23727] (cited 0; Semantic Scholar citers fallback)
- 2025 Simple Sufficient Criteria for Optimality of Entanglement Witnesses — Frederik Vom Ende, Simon Cichy [arXiv:2505.15615] (cited 3; Semantic Scholar citers fallback)
- 2025 Entanglement Cost of Discriminating Quantum States Under Locality Constraints — Cheng-Hong Zhu, Cheng-Kai Zhu, Zhi-Ping Liu [doi:10.1109/tit.2025.3532701] (cited 2; Semantic Scholar citers fallback)
- 2025 Inertia Sets of Three-qubit Entanglement Witnesses — Q. Yu, Lin Chen, Mengfan Liang [doi:10.1007/s10773-025-05956-0] (cited 1; Semantic Scholar citers fallback)
- 2024 A 2D projection of partial transpose moments of all two-qubit states — Zhen Chen, Lai-Zhen Luo, Lin Zhang [doi:10.1140/epjp/s13360-024-05832-6] (cited 0; Semantic Scholar citers fallback)
- 2024 Sufficient criteria for absolute separability in arbitrary dimensions via linear map inverses — Jofre Abellanet-Vidal, Guillem Müller-Rigat, G. Rajchel-Mieldzioć [doi:10.1088/1361-6633/ae0cfa] (cited 15; Semantic Scholar citers fallback)
- 2024 Product Vectors in Quantum Computing — Wei Tang, Xin Luo [doi:10.1109/ICICC63565.2024.10780509] (cited 1; Semantic Scholar citers fallback)
- 2024 Entanglement cost of discriminating quantum states under locality constraints — Cheng-Hong Zhu, Cheng-Kai Zhu, Zhi-Ping Liu [doi:10.1109/ISIT57864.2024.10619706] (cited 14; Semantic Scholar citers fallback)
- 2024 Entanglement detection in postquench nonequilibrium states: thermal Gibbs vs. generalized Gibbs ensemble — F. Iglói, Csaba Zoltán Király [doi:10.1140/epjb/s10051-024-00715-2] (cited 2; Semantic Scholar citers fallback)
- 2024 Genuine entanglement detection via projection map in multipartite systems — Bivas Mallick, Sumit Nandi [doi:10.1088/1402-4896/ad7204] (cited 6; Semantic Scholar citers fallback)
- 2023 Many-Body Entropies and Entanglement from Polynomially Many Local Measurements — B. Vermersch, Marko Ljubotina, J. Cirac [doi:10.1103/PhysRevX.14.031035] (cited 30; Semantic Scholar citers fallback)
- 2023 Inertia of partial transpose of positive semidefinite matrices — Yixuan Liang, Jiahao Yan, Dongran Si [doi:10.1088/1751-8121/ad3056] (cited 5; Semantic Scholar citers fallback)
- 2023 Minimum Hilbert--Schmidt distance for pure states of Schmidt rank two — Palash Pandya [arXiv:2308.06245] (cited 0; Semantic Scholar citers fallback)
- 2023 Visualization of all two-qubit states via partial-transpose moments — Lin Zhang, Yi Shen, Hua Xiang [doi:10.1103/PhysRevA.108.012414] (cited 6; Semantic Scholar citers fallback)
- 2022 Concatenation of deleting machines — A. Nancy, S. Balakrishnan [doi:10.1140/epjp/s13360-022-03366-3] (cited 3; Semantic Scholar citers fallback)
- 2022 A Characterization of Entangled Two‐Qubit States via Partial‐Transpose‐Moments — Lin Zhang, Ming-Jing Zhao, Lin Chen [doi:10.1002/andp.202200289] (cited 7; Semantic Scholar citers fallback)
- 2022 Entanglement witnesses in the XY chain: Thermal equilibrium and postquench nonequilibrium states — F. Iglói, Géza Tóth [doi:10.1103/PhysRevResearch.5.013158] (cited 18; Semantic Scholar citers fallback)
- 2022 Controlling gain with loss: Bounds on localizable entanglement in multiqubit systems — Jithin G. Krishnan, K. J. Harikrishnan, A. Pal [doi:10.1103/PhysRevA.107.042411] (cited 5; Semantic Scholar citers fallback)
- 2022 Inertia of two-qutrit entanglement witnesses — Changchun Feng, Lin Chen, Chang Xu [doi:10.1080/03081087.2022.2159304] (cited 6; Semantic Scholar citers fallback)
- 2022 A Characterization of Maximally Entangled Two-Qubit States — Jun-Jun Duan, Lin Zhang, Quan Qian [doi:10.3390/e24020247] (cited 5; Semantic Scholar citers fallback)
- 2021 Building separable approximations for quantum states via neural networks — Antoine Girardin, N. Brunner, Tamás Kriváchy [doi:10.1103/PhysRevResearch.4.023238] (cited 27; Semantic Scholar citers fallback)
- 2021 Exponential clustering of bipartite quantum entanglement at arbitrary temperatures — Tomotaka Kuwahara, K. Saito [doi:10.1103/PhysRevX.12.021022] (cited 25; Semantic Scholar citers fallback)
- 2020 Inertias of entanglement witnesses — Yi Shen, Lin Chen, Lijun Zhao [doi:10.1088/1751-8121/abbec1] (cited 15; Semantic Scholar citers fallback)
- 2020 Mixed-state entanglement from local randomized measurements — A. Elben, R. Kueng, Hsin-Yuan Huang [doi:10.48550/arXiv.2007.06305] (cited 294; Semantic Scholar citers fallback)
- 2020 A field theory study of entanglement wedge cross section: odd entropy — A. Mollabashi, Kotaro Tamaoka [doi:10.1007/JHEP08(2020)078] (cited 20; Semantic Scholar citers fallback)
- 2019 Detection of a mixed bipartite entangled state in arbitrary dimension via a structural physical approximation of partial transposition — Anu Kumari, S. Adhikari [doi:10.1103/PhysRevA.100.052323] (cited 4; Semantic Scholar citers fallback)
- 2019 Minimum distance of the boundary of the set of PPT states from the maximally mixed state using the geometry of the positive semidefinite cone — Shreya M. Banerjee, Aryaman A. Patel, P. Panigrahi [doi:10.1007/s11128-019-2411-6] (cited 8; Semantic Scholar citers fallback)
- 2019 Many-Body Entanglement in Classical & Quantum Simulators — Johnnie Gray [https://www.semanticscholar.org/paper/c27ac172c93722f4c3e570b20f2ce0a591476a2c] (cited 0; Semantic Scholar citers fallback)
- 2018 Comparing geometric discord and negativity for bipartite states — Priyabrata Bag, Santanu S. Dey, H. Osaka [doi:10.1016/j.physleta.2019.125973] (cited 4; Semantic Scholar citers fallback)
- 2018 Binding complexity and multiparty entanglement — V. Balasubramanian, M. DeCross, Arjun Kar [doi:10.1007/JHEP02(2019)069] (cited 33; Semantic Scholar citers fallback)
- 2017 Genuine quantum correlations in quantum many-body systems: a review of recent progress — G. De Chiara, A. Sanpera [doi:10.1088/1361-6633/aabf61] (cited 202; Semantic Scholar citers fallback)
- 2017 Machine-Learning-Assisted Many-Body Entanglement Measurement. — Johnnie Gray, L. Banchi, A. Bayat [doi:10.1103/PhysRevLett.121.150503] (cited 119; Semantic Scholar citers fallback)
- 2017 The inverse eigenvalue problem for entanglement witnesses — N. Johnston, Everett A. Patterson [doi:10.1016/j.laa.2018.03.043] (cited 30; Semantic Scholar citers fallback)
- 2017 The Minimum Distance of PPT Bound Entangled States from the Maximally Mixed State — Shreya M. Banerjee, Aryaman A. Patel, P. Panigrahi [arXiv:1708.03885] (cited 0; Semantic Scholar citers fallback)
- 2016 Maximally entangled mixed states for qubit-qutrit systems — Paulo E. M. F. Mendonça, M. A. Marchiolli, Samuel R. Hedemann [doi:10.1103/PhysRevA.95.022324] (cited 23; Semantic Scholar citers fallback)
- 2016 Direct method for measuring and witnessing quantum entanglement of arbitrary two-qubit states through Hong-Ou-Mandel interference — K. Bartkiewicz, G. Chimczak, Karel Lemr [doi:10.1103/PhysRevA.95.022331] (cited 17; Semantic Scholar citers fallback)
- 2016 Genuine-multipartite entanglement criteria based on positive maps — F. Clivaz, Marcus Huber, L. Lami [doi:10.1063/1.4998433] (cited 24; Semantic Scholar citers fallback)

### Later works of first author of 1304.6775
- Unchecked. HTTPError: HTTP Error 429: Too Many Requests
