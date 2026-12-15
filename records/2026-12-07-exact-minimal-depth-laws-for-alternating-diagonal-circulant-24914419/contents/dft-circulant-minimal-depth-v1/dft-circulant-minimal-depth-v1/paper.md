---
title: "Exact Minimal-Depth Laws for Alternating Diagonal–Circulant and Diagonal–DFT Matrix Factorizations (Lean 4 and Computer-Assisted)"
author: "Aditya Reddy Pullagurla (decomposition.ai)"
date: "2026-12-07 · Preprint, not peer reviewed"
geometry: margin=1in
header-includes:
  - \usepackage{microtype}
  - \AtBeginDocument{\sloppy}
---

# Abstract

We prove five exact theorems governing the minimal depth of alternating diagonal–circulant and diagonal–discrete Fourier transform (DFT) factorizations over $\mathrm{GL}_N(\mathbb{C})$ and $U(N)$, and verify their algebraic, trigonometric, and pure-state foundations with a zero-`sorry` Lean 4 formalization (40 theorems, standard axioms only) together with two independent Python verifiers (SymPy exact algebra and a zero-dependency standard-library verifier).

1. **Generic Minimal Depth $N + 1$ over $\mathrm{GL}_N(\mathbb{C})$ (Theorem 1):** For every integer $N \ge 1$, the $(N + 1)$-factor alternating diagonal–circulant morphisms $\Psi_{N+1}^{(D)}$, $\Psi_{N+1}^{(C)}$ and the $(N + 1)$-mask diagonal–DFT morphism $\Phi_{N+1, F_N}$ are dominant onto $\mathrm{GL}_N(\mathbb{C})$: each image contains a nonempty Zariski-open dense subset of $\mathrm{GL}_N(\mathbb{C}) \subset \mathbb{C}^{N \times N}$ (open, dense, and of full Lebesgue measure). This improves the generic $2N - 1$ upper bound of Huhtanen and Perämäki (2015, doi:10.1007/s00041-015-9395-0) to the parameter-counting minimum $N + 1$ for every $N \ge 1$. For $N \ge 4$ with $q = \lfloor N / 2 \rfloor$, evaluating the right-translated Jacobian determinant at an explicit three-scale basepoint reduces the leading coefficient in $\mathbb{Z}[[\varepsilon]][[T^{-1}]][[S^{-1}]]$ to $\det(-N(J_q - I_q)) = -N^q(q - 1) \neq 0$, yielding separable dominance over every algebraically closed field $\mathbb{K}$ of characteristic $0$ or prime characteristic $p \nmid N(q - 1)$.
2. **Unitary Full Local Dimension at Depth $N + 1$ (Theorem 2):** For every $N \ge 1$, the unitary phase-mask map $\Phi_{N+1, F_N}^U : \mathbb{T}^{N(N+1)} \to U(N)$ has full real Jacobian rank $N^2$ on a dense open subset of full Haar measure in $\mathbb{T}^{N(N+1)}$, and its compact image $S_{F_N, N+1} \subset U(N)$ contains a nonempty open ball of positive Haar measure.
3. **Exact Minimal Universal Depth for $U(3)$ (Theorem 3):** $L_{\min}(3, F_3) = 5$. For every $N \ge 3$, every 4-mask unitary $W \in S_{F_N, 4}$ satisfies $\|W - (H_2 \oplus I_{N-2})\|_F^2 \ge 1 - \frac{\sqrt{2}}{N \sin(\pi/(2N))} > 0$ (at $N = 3$, $\|W - (H_2 \oplus 1)\|_F \ge \frac{2 - \sqrt{2}}{\sqrt{6}} \approx 0.23915$); conversely, every $U \in U(3)$ admits a 5-mask factorization $U = D_5 F_3 D_4 F_3 D_3 F_3 D_2 F_3 D_1$.
4. **Exact 2-DFT Pure-State Fidelity Ceiling for All $N \ge 2$ and $d_{\mathrm{state}}(3, F_3) = 3$ (Theorem 4):** For every $N \ge 2$ and $|\psi_*\rangle = \frac{1}{\sqrt{2}}(|0\rangle + |1\rangle)$, $\max_{D_1, D_2 \in \mathbb{T}^N} |\langle \psi_* | D_2 F_N D_1 F_N | 0 \rangle|^2 = \frac{2}{N^2 \sin^2(\pi/(2N))}$ (equal to $1$ at $N = 2$ and at most $8/9 < 1$ for all $N \ge 3$), whereas three DFT layers prepare every pure state in $\mathbb{C}^3$.
5. **Exact 3-DFT Pure-State Universality for $N = 4$ (Theorem 5):** Every pure state $|\psi\rangle \in \mathbb{C}^4$ admits an explicit closed-form 3-DFT preparation $|\psi\rangle = D_3 F_4 D_2 F_4 D_1 F_4 |0\rangle$, establishing $d_{\mathrm{state}}(4, F_4) = 3$.

Theorems 4(a) (exact ceiling and $N \ge 3$ non-universality), 4(b), and 5 are formalized end-to-end in Lean 4 (`T2DftDepth`); the all-$N$ reduced block-matrix and trigonometric cores of Theorems 1 and 3 are likewise formalized in Lean 4, while the differential and matrix reductions, boundary cases, asymptotic limit remark, and analytic/algebraic-geometric steps (Chevalley's theorem, the real inverse function theorem, Idel–Wolf's Sinkhorn normal form, and the 1D Intermediate Value Theorem) are proved in prose. Preprint, not peer reviewed.

---

# 1. Introduction and Prior Work

Factoring an arbitrary $N \times N$ matrix into an alternating product of diagonal and circulant matrices—equivalently, interlacing programmable diagonal phase masks $D_k$ with identical $N$-mode discrete Fourier transform (DFT) mixers $F_N$—arises across structured linear algebra, multiport optical interferometry, and parameter-efficient neural layers. Because an $N \times N$ diagonal or circulant matrix has $N$ scalar parameters and adjacent scalar multiples commute across factors, $L$ alternating factors supply $NL - (L - 1)$ independent parameters. Thus $L = N + 1$ ($N^2$ independent parameters) is the parameter-counting lower bound for generic reachability in $\mathrm{GL}_N(\mathbb{C})$ or $U(N)$.

**Prior work.**

- **Alternating diagonal–circulant factorizations over $\mathbb{C}^{N \times N}$:** Schmid, Steinwandt, Müller-Quade, Rötteler, and Beth (2000, doi:10.1016/s0024-3795(99)00250-5) proved that every square matrix admits a finite alternating diagonal–circulant factorization. Huhtanen and Perämäki (2015, doi:10.1007/s00041-015-9395-0) constructively proved that a generic matrix in $\mathbb{C}^{N \times N}$ factors into at most $2N - 1$ alternating circulant and diagonal factors; the parameter count above shows that no fewer than $N + 1$ factors can suffice generically. Recent citing papers in optics and machine learning—including Markowitz, Zelaya, and Miri (2024, doi:10.1103/PhysRevA.110.033501, arXiv:2312.05648v1), Girouard and Quesada (2025, doi:10.1364/JOSAB.577579, arXiv:2508.20010v2), Ding, Chen, Liao, and Wang (2025, arXiv:2505.00580v2), and Feng and Liao (2025/2026, arXiv:2510.25323v4)—continue to use $2N - 1$ as the sharpest proven generic bound.
- **Unitary phase-mask and DFT factorizations:** Idel and Wolf (2015, doi:10.1016/j.laa.2014.12.031, arXiv:1408.5728v3, Theorem 2) proved via Clifford torus non-displaceability (Biran, Entov, and Polterovich 2004, doi:10.1142/s0219199704001525, as quoted in arXiv:1408.5728v3, Theorem 1) that every $U \in U(N)$ factors as $U = L A R$ with diagonal unitaries $L, R \in \mathbb{T}^N$ and line sums $\sum_j A_{ij} = \sum_j A_{ji} = 1$, yielding a $(2N - 1)$-mask factorization using *partial* DFTs $\mathrm{id}_{k-1} \oplus F_{N-k+1}$ (arXiv:1408.5728v3, Corollary 1). With *identical* $N$-mode DFT mixers $F_N$, constructive global universality bounds for **even $N$** were proved for $6N + 1$ masks by López Pastor, Lundeen, and Marquardt (2021, doi:10.1364/OE.432787, arXiv:1912.04721v1) and improved by Girouard and Quesada (2025, doi:10.1364/JOSAB.577579, arXiv:2508.20010v2) to $2N + 5$ phase masks with $F_N$ for even $N$ (with odd $N$ handled in arXiv:2508.20010v2 by embedding $U \in U(N)$ into $U \oplus 1 \in U(N + 1)$, which uses $2N + 7$ masks with $(N + 1)$-mode DFT mixers $F_{N+1}$). For **arbitrary $N$** (both even and odd, without embedding into $U(N + 1)$), Garbaravičius and Wolf (2026, arXiv:2610.17826v1, Corollary 1) proved that every $U \in U(N)$ having a flat column—including $F_N$—achieves universality in at most $(6 + 2\pi^2/9) N - 5 < 8.2 N - 5$ alternating phase-mask factors (yielding at most $19$ masks at $N = 3$).
- **Numerical evidence and the $N = 4$ obstruction:** Saygin et al. (2020, doi:10.1103/PhysRevLett.124.010501) proposed $N + 1$ masks numerically. Pereira, Rojas, Lima, Delgado, Cañas, and Cabello (2025, doi:10.1103/PhysRevA.111.062603, arXiv:2002.01371v5) observed numerically that $N + 1$ masks fail on roughly 50 out of $10^3$ Haar-random targets for $N = 3, 4$ (Fig. 2) and on block-diagonal targets for $N = 3, \dots, 10$ (Fig. 3), while $N + 2$ masks succeeded numerically; they likewise observed numerically that two DFT layers fail to prepare some pure states for $N = 3, \dots, 10$ while three DFT layers succeeded (Fig. 4). Álvarez-Vizoso and Barral (arXiv:2510.19397v3) proved an exact obstruction at $N = 4, L = 5$ (Eqs. (5)–(6)) using the shift-trace invariant $\operatorname{tr}(W X W^\dagger X) = 0$ and proved a constructive 7-mask universality theorem for $U(4)$ (End Matter), establishing $6 \le L_{\min}(4, F_4) \le 7$ while leaving $L_{\min}(3, F_3)$, $L_{\min}(4, F_4)$, and the exact pure-state depths $d_{\mathrm{state}}(N, F_N)$ open.

**Method attribution.** Theorem 3(b) builds on the unitary Sinkhorn normal form of Idel and Wolf (2015, arXiv:1408.5728v3, Theorem 2) to reduce arbitrary $U \in U(3)$ to $1 \oplus W_2$. All other constructions—the three-scale Jacobian basepoint and quotient matrix $Q_N$ in Theorem 1, the diagonal-modulus equalization and circulant-modulus rigidity lemmas in Theorem 3(b), the exact cosine-modulus sum obstruction in Theorems 3(a) and 4(a), and the closed-form 3-DFT pure-state constructions in Theorems 4(b) and 5—are developed here.

**Dated prior-art search.** We searched arXiv, OpenAlex (including record `W1981479685` and its 34 indexed citing works), OpenCitations (doi:10.1007/s00041-015-9395-0, 20 indexed citing works), Crossref, Zenodo, and the web on **2026-12-07** using queries combining `"Huhtanen"`, `"Perämäki"`, `"circulant"`, `"diagonal"`, `"factoring"`, `"n+1"`, `"phase masks"`, `"discrete Fourier transform"`, `"Idel"`, `"Sinkhorn"`, and `"minimum optical depth"`. We found no earlier proof of any of Theorems 1–5; this is not a claim of priority.

---

# 2. Notation and Main Results

Fix an integer $N \ge 1$. Indices run over $\mathbb{Z} / N\mathbb{Z} = \{0, 1, \dots, N - 1\}$.

- $\mathcal{D}_N \subset M_N(\mathbb{C})$ denotes the $N$-dimensional subalgebra of diagonal matrices, $\mathcal{D}_N^\times = \mathcal{D}_N \cap \mathrm{GL}_N(\mathbb{C})$, and $\mathbb{T}^N = \mathcal{D}_N \cap U(N)$.
- $X \in U(N)$ denotes the cyclic shift matrix $(X)_{i, j} = \delta_{i, \, j + 1 \bmod N}$. $\mathcal{C}_N = \operatorname{span}\{I_N, X, \dots, X^{N-1}\}$ denotes the $N$-dimensional subalgebra of circulant matrices, and $\mathcal{C}_N^\times = \mathcal{C}_N \cap \mathrm{GL}_N(\mathbb{C})$. We write $\operatorname{circ}(c_0, \dots, c_{N-1}) := \sum_{s=0}^{N-1} c_s X^{-s} \in \mathcal{C}_N$ for the circulant matrix with first row $(c_0, \dots, c_{N-1})$, whose entries are $(\operatorname{circ}(c_0, \dots, c_{N-1}))_{i, j} = c_{(j - i) \bmod N}$.
- $J_N = \mathbf{1}\mathbf{1}^T = \sum_{s=0}^{N-1} X^s \in \mathcal{C}_N$ denotes the $N \times N$ all-ones matrix.
- $F_N \in U(N)$ denotes the unitary DFT matrix $(F_N)_{j, k} = N^{-1/2} \omega^{-jk}$ where $\omega = e^{2\pi i / N}$. Then $F_N^2 = P_{\mathrm{rev}}$ where $(P_{\mathrm{rev}})_{j, k} = \delta_{j, \, -k \bmod N}$, $F_N^4 = I_N$, $F_N^\dagger = F_N P_{\mathrm{rev}} = P_{\mathrm{rev}} F_N$, $P_{\mathrm{rev}} \mathcal{D}_N P_{\mathrm{rev}} = \mathcal{D}_N$, and $F_N \mathcal{D}_N F_N^\dagger = \mathcal{C}_N$.
- For $L \ge 1$, define the $L$-factor alternating diagonal–circulant morphisms
  $$\Psi_L^{(D)} : \mathcal{T}_1^\times \times \cdots \times \mathcal{T}_L^\times \longrightarrow \mathrm{GL}_N(\mathbb{C}), \qquad (B_1, \dots, B_L) \longmapsto B_1 B_2 \cdots B_L,$$
  where $\mathcal{T}_k = \mathcal{D}_N$ for odd $k$ and $\mathcal{T}_k = \mathcal{C}_N$ for even $k$, and $\Psi_L^{(C)}$ with $\mathcal{D}_N, \mathcal{C}_N$ interchanged.
- Define the $L$-mask diagonal–DFT morphism $\Phi_{L, F_N} : (\mathbb{C}^\times)^{NL} \to \mathrm{GL}_N(\mathbb{C})$ by
  $$\Phi_{L, F_N}(D_1, \dots, D_L) = D_L F_N D_{L-1} \cdots F_N D_1,$$
  and its unitary restriction $\Phi_{L, F_N}^U : \mathbb{T}^{NL} \to U(N)$ with compact image $S_{F_N, L} := \Phi_{L, F_N}^U(\mathbb{T}^{NL})$. Set $L_{\min}(N, F_N) := \min\{L \ge 1 : S_{F_N, L} = U(N)\}$.
- For pure-state preparation from $|0\rangle = (1, 0, \dots, 0)^T \in \mathbb{C}^N$, define $d_{\mathrm{state}}(N, F_N)$ as the smallest integer $d \ge 1$ such that every unit vector $|\psi\rangle \in \mathbb{C}^N$ can be written as $|\psi\rangle = D_d F_N \cdots D_1 F_N |0\rangle$ with $D_1, \dots, D_d \in \mathbb{T}^N$.

**Intertwining Equivalence.** Since $F_N \mathcal{D}_N^\times F_N^{-1} = \mathcal{C}_N^\times$ and $F_N \mathcal{C}_N^\times F_N^{-1} = \mathcal{D}_N^\times$, conjugating each factor by $F_N$ gives $\Psi_L^{(C)}(F_N B_1 F_N^{-1}, \dots, F_N B_L F_N^{-1}) = F_N \Psi_L^{(D)}(B_1, \dots, B_L) F_N^{-1}$, so the images of $\Psi_L^{(C)}$ and $\Psi_L^{(D)}$ are conjugate by $F_N$. Substituting $C_j = F_N \Lambda_j F_N^\dagger$ and moving all factors $P_{\mathrm{rev}} = F_N^2$ to the right via $P_{\mathrm{rev}} D = (P_{\mathrm{rev}} D P_{\mathrm{rev}}) P_{\mathrm{rev}}$ shows that the image of $\Psi_L^{(D)}$ equals the image of $\Phi_{L, F_N}$ right-multiplied by a fixed invertible matrix $R_L \in \{I_N, P_{\mathrm{rev}}, F_N, F_N^\dagger\}$ (specifically $R_L = P_{\mathrm{rev}}^{(L-1)/2}$ for odd $L$ and $R_L = F_N^\dagger P_{\mathrm{rev}}^{(L-2)/2}$ for even $L$). Hence dominance and Zariski-open dense image of $\Psi_{N+1}^{(D)}$, $\Psi_{N+1}^{(C)}$, and $\Phi_{N+1, F_N}$ are pairwise equivalent.

### Main Theorems

**Theorem 1 (Generic Minimal Depth $N + 1$ over $\mathrm{GL}_N(\mathbb{C})$).** *For every integer $N \ge 1$, the $(N + 1)$-factor alternating diagonal–circulant morphisms $\Psi_{N+1}^{(D)}$ and $\Psi_{N+1}^{(C)}$, and the $(N + 1)$-mask diagonal–DFT morphism $\Phi_{N+1, F_N}$, are dominant onto $\mathrm{GL}_N(\mathbb{C})$. In particular, the image of each morphism contains a nonempty Zariski-open dense subset $\mathcal{G} \subset \mathrm{GL}_N(\mathbb{C}) \subset \mathbb{C}^{N \times N}$, which is Euclidean open, Euclidean dense, and of full Lebesgue measure.*

*Moreover, for $N \ge 4$ with $q = \lfloor N / 2 \rfloor$, $\Psi_{N+1}^{(D)}$, $\Psi_{N+1}^{(C)}$, and $\Phi_{N+1, F_N}$ are separably dominant over every algebraically closed field $\mathbb{K}$ of characteristic $0$ or prime characteristic $p \nmid N(q - 1)$ (where $p \nmid N$ ensures that $\mathbb{K}$ contains a primitive $N$-th root of unity and that $F_N$ is invertible over $\mathbb{K}$).*

**Theorem 2 (Full Local Dimension and Nonempty Interior in $U(N)$ at Depth $N + 1$).** *For every integer $N \ge 1$, the unitary $(N + 1)$-mask DFT map $\Phi_{N+1, F_N}^U : \mathbb{T}^{N(N+1)} \to U(N)$ has full real Jacobian rank $N^2$ on a dense open subset of full Haar measure in $\mathbb{T}^{N(N+1)}$. Consequently, its compact image $S_{F_N, N+1} \subset U(N)$ contains a nonempty open ball in $U(N)$ and has strictly positive Haar measure.*

**Theorem 3 (Exact Minimal Universal Depth for $U(3)$: $L_{\min}(3, F_3) = 5$).**
*(a) All-$N \ge 3$ Depth-4 Quantitative Obstruction.* For every integer $N \ge 3$, let $H_2 = \frac{1}{\sqrt{2}}\begin{pmatrix} 1 & 1 \\ 1 & -1 \end{pmatrix}$ and $U_0 := H_2 \oplus I_{N-2} \in U(N)$. Every 4-mask unitary $W \in S_{F_N, 4}$ satisfies
$$\|W - U_0\|_F^2 \;\ge\; 1 - \frac{\sqrt{2}}{N \sin\!\left(\frac{\pi}{2N}\right)} \;>\; 0.$$
In particular, for $N = 3$, $\min_{W \in S_{F_3, 4}} \|W - (H_2 \oplus 1)\|_F \ge \frac{2 - \sqrt{2}}{\sqrt{6}} \approx 0.23915$ (normalized chordal distance $\rho_c(H_2 \oplus 1, S_{F_3, 4}) := \min_{W \in S_{F_3, 4}} \frac{1}{\sqrt{6}} \|W - (H_2 \oplus 1)\|_F \ge \frac{2 - \sqrt{2}}{6} \approx 0.09763$), so $S_{F_3, 4}$ misses an open ball of positive Haar measure in $U(3)$, and $L_{\min}(3, F_3) \ge 5$.

*(b) Global 5-Mask Universality for $U(3)$.* Every $U \in U(3)$ admits a 5-mask Fourier factorization $U = D_5 F_3 D_4 F_3 D_3 F_3 D_2 F_3 D_1$ with $D_1, \dots, D_5 \in \mathbb{T}^3$. Therefore
$$L_{\min}(3, F_3) \;=\; 5.$$

**Theorem 4 (Exact 2-DFT Pure-State Fidelity Ceiling for All $N \ge 2$ and $d_{\mathrm{state}}(3, F_3) = 3$).**
*(a) Sharp 2-DFT Fidelity Ceiling (All $N \ge 2$).* For every integer $N \ge 2$ and $|\psi_*\rangle := \frac{1}{\sqrt{2}}(|0\rangle + |1\rangle) \in \mathbb{C}^N$,
$$\max_{D_1, D_2 \in \mathbb{T}^N} \bigl|\langle \psi_* | D_2 F_N D_1 F_N | 0 \rangle\bigr|^2 \;=\; \frac{2}{N^2 \sin^2\!\left(\frac{\pi}{2N}\right)}.$$
This equals $1$ at $N = 2$ and satisfies $\frac{2}{N^2 \sin^2(\pi/(2N))} \le \frac{8}{9} < 1$ for every $N \ge 3$ (decreasing to $8/\pi^2 \approx 0.81057$ as $N \to \infty$). Hence $d_{\mathrm{state}}(N, F_N) \ge 3$ for all $N \ge 3$.

*(b) Exact 3-DFT Pure-State Universality for $N = 3$.* Every unit vector $|\psi\rangle \in \mathbb{C}^3$ satisfies $|\psi\rangle = D_3 F_3 D_2 F_3 D_1 F_3 |0\rangle$ for explicit $D_1, D_2, D_3 \in \mathbb{T}^3$. Hence $d_{\mathrm{state}}(3, F_3) = 3$.

**Theorem 5 (Exact 3-DFT Pure-State Universality for $N = 4$).** *Every unit vector $|\psi\rangle \in \mathbb{C}^4$ satisfies $|\psi\rangle = D_3 F_4 D_2 F_4 D_1 F_4 |0\rangle$ for explicit closed-form $D_1, D_2, D_3 \in \mathbb{T}^4$. Together with Theorem 4(a), this establishes*
$$d_{\mathrm{state}}(4, F_4) \;=\; 3.$$

---

# 3. Proofs

## 3.1 Proof of Theorem 1

By the intertwining equivalence in Section 2, it suffices to show that $\Psi_{N+1}^{(D)}$ has surjective differential at a single smooth point $(B_1, \dots, B_{N+1}) \in \mathcal{T}_1^\times \times \cdots \times \mathcal{T}_{N+1}^\times$.

**Step 0 (Right-translated differential and $N = 1$).** Set $P_0 := I_N$ and $P_k := B_1 \cdots B_k$ for $1 \le k \le N$. Right-translating $d\Psi_{N+1}^{(D)}$ at $(B_1, \dots, B_{N+1})$ by $(B_1 \cdots B_{N+1})^{-1}$ gives the linear map
$$(H_1, \dots, H_{N+1}) \in \mathcal{T}_1 \times \cdots \times \mathcal{T}_{N+1} \;\longmapsto\; \sum_{k=1}^{N+1} P_{k-1} H_k P_{k-1}^{-1} \in \mathfrak{gl}_N(\mathbb{C}),$$
where $H_k = (\delta B_k) B_k^{-1} \in \mathcal{T}_k$. Note that $B_{N+1}$ does not enter $P_0, \dots, P_N$. Because $P_0 \mathcal{T}_1 P_0^{-1} = \mathcal{D}_N$ spans all $N$ diagonal entries and has zero off-diagonal projection $\pi_{\mathrm{off}}$, restricting $H_k$ for $k \ge 2$ to an $(N - 1)$-dimensional complement of $\mathbb{C} I_N$ inside $\mathcal{T}_k$ and ordering the rows of $\mathfrak{gl}_N(\mathbb{C})$ with the $N$ diagonal entries first followed by the $N(N - 1)$ off-diagonal entries yields a block-triangular square $N^2 \times N^2$ Jacobian matrix $\mathcal{J}_N$ satisfying
$$\det \mathcal{J}_N \;=\; \pm \det \mathcal{J}_{\mathrm{off}}$$
(with $+1$ when diagonal rows and columns are matched in the same order), where $\mathcal{J}_{\mathrm{off}}$ is the $N(N - 1) \times N(N - 1)$ matrix whose columns are $\pi_{\mathrm{off}}(P_{k-1} H_k P_{k-1}^{-1})$ for $k = 2, \dots, N + 1$.

The case $N = 1$ is immediate ($\mathcal{D}_1^\times = \mathcal{C}_1^\times = \mathbb{C}^\times$). Let $c := \lceil N / 2 \rceil$ and $q := \lfloor N / 2 \rfloor$, so $c + q = N$. Among the $N + 1$ factors $B_1, \dots, B_{N+1}$, there are $q + 1$ diagonal factors $D_1, \dots, D_{q+1}$ (at odd indices $k = 2m + 1$, $0 \le m \le q$) and $c$ circulant factors $C_1, \dots, C_c$ (at even indices $k = 2m + 2$, $0 \le m \le c - 1$).

**Step 1 (Formal $\varepsilon$-expansion).** Fix invertible diagonal matrices $\Delta_0, \dots, \Delta_{c-1} \in \mathcal{D}_N^\times$ with entries $\Delta_m = \operatorname{diag}(\delta_{m,0}, \dots, \delta_{m,N-1})$. Set $D_1 := \Delta_0$, $D_{m+1} := \Delta_m \Delta_{m-1}^{-1}$ for $1 \le m \le c - 1$, and (when $N$ is even, so $q = c$) $D_{q+1} := I_N$. Set every circulant factor to the rank-1 perturbation
$$C_m(\varepsilon) \;:=\; I_N + \varepsilon J_N \qquad (1 \le m \le c),$$
which is invertible whenever $1 + N\varepsilon \neq 0$, with Sherman–Morrison inverse $C_m(\varepsilon)^{-1} = I_N - \frac{\varepsilon}{1 + N\varepsilon} J_N$ (formalized in Lean 4 as `sherman_morrison_circulant`). Because $(1 + N\varepsilon)^{-1} = \sum_{j \ge 0} (-N\varepsilon)^j \in \mathbb{Z}[[\varepsilon]]$ has unit constant term $1$, all matrix entries and determinants below expand in $\mathbb{Z}[\delta_{m, i}^{\pm 1}][[\varepsilon]]$ with no prime denominators.

Define the rank-1 matrices $E_m := \Delta_m J_N \Delta_m^{-1}$, with entries $(E_m)_{i, j} = \delta_{m, i} / \delta_{m, j}$. Inductively in $\varepsilon$,
$$P_{2m+1}(\varepsilon) = \Bigl(I_N + \varepsilon \sum_{r=0}^{m-1} E_r + O(\varepsilon^2)\Bigr) \Delta_m \quad (0 \le m \le c - 1),$$
$$P_{2m+2}(\varepsilon) = \Bigl(I_N + \varepsilon \sum_{r=0}^{m} E_r + O(\varepsilon^2)\Bigr) \Delta_m \quad (0 \le m \le q - 1).$$
Choose bases of size $N - 1$ for each factor $k \ge 2$:

- For each circulant factor $k = 2m + 2$ ($0 \le m \le c - 1$): $\{X^s : 1 \le s \le N - 1\}$, yielding columns $\pi_{\mathrm{off}}(P_{2m+1}(\varepsilon) X^s P_{2m+1}(\varepsilon)^{-1}) = \Delta_m X^s \Delta_m^{-1} + O(\varepsilon)$.
- For each diagonal factor $k = 2m + 3$ ($0 \le m \le q - 1$): $\{E_{r, r} : r \in \mathbb{Z}/N\mathbb{Z} \backslash \{a_m\}\}$ for a chosen omitted index $a_m \in \mathbb{Z}/N\mathbb{Z}$. Since $\Delta_m$ commutes with $E_{r, r}$,
  $$P_{2m+2}(\varepsilon) E_{r, r} P_{2m+2}(\varepsilon)^{-1} \;=\; E_{r, r} + \varepsilon \sum_{j=0}^{m} [E_j, E_{r, r}] + O(\varepsilon^2).$$
  Because $\pi_{\mathrm{off}}(E_{r, r}) = 0$ and $\sum_{r'=0}^{N-1} \pi_{\mathrm{off}}(P_{2m}(\varepsilon) E_{r', r'} P_{2m}(\varepsilon)^{-1}) = \pi_{\mathrm{off}}(I_N) = 0$, the vector $\pi_{\mathrm{off}}(P_{2m}(\varepsilon) E_{r, r} P_{2m}(\varepsilon)^{-1})$ lies in the span of the columns from factor $2m + 1$ (for $m \ge 1$, and vanishes for $m = 0$). Subtracting $\pi_{\mathrm{off}}(P_{2m}(\varepsilon) E_{r, r} P_{2m}(\varepsilon)^{-1})$ from the $(m, r)$-column in descending order $m = q - 1, \dots, 1$ preserves $\det \mathcal{J}_{\mathrm{off}}(\varepsilon)$ and yields
  $$\pi_{\mathrm{off}}\bigl(P_{2m+2}(\varepsilon) E_{r, r} P_{2m+2}(\varepsilon)^{-1} - P_{2m}(\varepsilon) E_{r, r} P_{2m}(\varepsilon)^{-1}\bigr) \;=\; \varepsilon \, [E_m, E_{r, r}] + O(\varepsilon^2).$$

Extracting the coefficient of $\varepsilon^{q(N-1)}$ in $\det \mathcal{J}_{\mathrm{off}}(\varepsilon) \in \mathbb{Z}[\delta_{m,i}^{\pm 1}][[\varepsilon]]$ (up to the column-permutation sign grouping all circulant columns $v^{(m, s)}$ before all diagonal columns $w^{(m, r)}$) gives
$$[\varepsilon^{q(N-1)}] \det \mathcal{J}_{\mathrm{off}}(\varepsilon) \;=\; \pm \det M_N(\Delta_0, \dots, \Delta_{c-1}),$$
where $M_N$ is the $N(N - 1) \times N(N - 1)$ matrix with columns
$$v^{(m, s)} := \Delta_m X^s \Delta_m^{-1} \;\; (0 \le m \le c - 1, \; 1 \le s \le N - 1), \qquad w^{(m, r)} := [E_m, E_{r, r}] \;\; (0 \le m \le q - 1, \; r \neq a_m).$$

**Explicit base cases $N = 2$ and $N = 3$.** Ordering off-diagonal rows lexicographically as $(i, j)$ with $i \neq j$ and columns as $[v^{(0,1)}, \dots, v^{(c-1, N-1)}, w^{(0, r)}, \dots]$:

- For $N = 2$ ($c = q = 1$), setting $\Delta_0 = \operatorname{diag}(1, 2)$ and $a_0 = 0$ gives $v^{(0,1)} = \frac{1}{2} E_{0,1} + 2 E_{1,0}$ and $w^{(0,1)} = \frac{1}{2} E_{0,1} - 2 E_{1,0}$, with $\det M_2 = -2 \neq 0$ (Lean 4 `det_M2_exact`).
- For $N = 3$ ($c = 2, q = 1$), setting $\Delta_0 = I_3$, $\Delta_1 = \operatorname{diag}(r_0, r_1, r_2)$, and $a_0 = 0$ yields over every field (Lean 4 `det_M3_symbolic` via a unimodular $3 \times 3$ Schur complement, and verified symbolically in `verify_t2_sympy.py`)
  $$\det M_3(r_0, r_1, r_2) \;=\; -3 \, \frac{(r_2^2 - r_0 r_1)(r_1^2 - r_0 r_2)(r_0^2 - r_1 r_2)}{r_0^2 r_1^2 r_2^2}.$$
  At $(r_0, r_1, r_2) = (1, 2, 3)$, $\det M_3(1, 2, 3) = \frac{35}{12} \neq 0$ (Lean 4 `det_M3_at_123`).

**Step 2 (Formal $T^{-1}$-expansion for all $N \ge 4$).** Assume $N \ge 4$, so $q = \lfloor N / 2 \rfloor \ge 2$. Partition $\mathbb{Z}/N\mathbb{Z} = A \sqcup B$ into $A := \{2m : 0 \le m \le c - 1\}$ and $B := \{2m + 1 : 0 \le m \le q - 1\}$. Set $a_m := 2m \in A$ and $b_m := 2m + 1 \in B$. Introduce indeterminates $T, S$ and define
$$\delta_{m, \, i} \;:=\; \begin{cases} T S & \text{if } i = 2m, \\ S & \text{if } m < q \text{ and } i = 2m + 1, \\ 1 & \text{otherwise.} \end{cases}$$
Write $z_{m, i} := S$ if $m < q$ and $i = 2m + 1$, and $z_{m, i} := 1$ otherwise (for $i \neq 2m$). Decompose $\mathfrak{gl}_N^{\mathrm{off}} = R_A \oplus R_B$, where $R_A = \operatorname{span}\{E_{i, j} : i \in A, \, j \neq i\}$ (dimension $c(N - 1)$) and $R_B = \operatorname{span}\{E_{i, j} : i \in B, \, j \neq i\}$ (dimension $q(N - 1)$).

1. For each $0 \le m \le c - 1$ and $1 \le s \le N - 1$, the unique $O(T)$ entry of $v^{(m, s)} = \Delta_m X^s \Delta_m^{-1}$ occurs at $(2m, \, 2m - s)$ with coefficient $T S / z_{m, \, 2m - s}$. Scaling each $v^{(m, s)}$ by $T^{-1}$ and extracting the $T^0$ term yields $\frac{S}{z_{m, \, 2m - s}} E_{2m, \, 2m - s} \in R_A$. These $c(N - 1)$ vectors form a diagonal block $\operatorname{Diag}_A(S)$ on $R_A$ with determinant $S^{c(N-1) - q}$ (Lean 4 `det_diagAMat`), and vanish identically on $R_B$.
2. For each $0 \le m \le q - 1$ and $r \neq 2m$, the commutator $w^{(m, r)} = [E_m, E_{r, r}]$ has unique $O(T)$ entry at $(2m, r)$ with coefficient $+T S / z_{m, r}$. Subtracting $v^{(m, \, 2m - r)}$ from $w^{(m, r)}$ (a determinant-preserving elementary column operation) cancels the $O(T)$ term identically, leaving $\widetilde{w}^{(m, r)}(T, S) = w^{(m, r)} - v^{(m, \, 2m - r)} \in \mathbb{Z}[S^{\pm 1}][T^{-1}]^{N(N-1)}$ whose $T^0$ projection onto $R_B$ is
   $$\widehat{w}^{(m, r)}(S) \;=\; \sum_{\substack{i \in B \\ i \neq r}} \frac{z_{m, i}}{z_{m, r}} E_{i, r} \;-\; \mathbf{1}_{r \in B} \sum_{\substack{j \neq r, \, 2m}} \frac{z_{m, r}}{z_{m, j}} E_{r, j} \;-\; \sum_{\substack{i \in B \\ i - (2m - r) \neq 2m}} \frac{z_{m, i}}{z_{m, \, i - (2m - r)}} E_{i, \, i - (2m - r)}.$$

Therefore $[T^{c(N-1)}] \det M_N(T, S) = \pm S^{c(N-1) - q} \det \widehat{W}_N(S)$, where $\widehat{W}_N(S)$ is the $q(N - 1) \times q(N - 1)$ matrix with columns $\widehat{w}^{(m, r)}(S)$.

**Step 3 (Formal $S^{-1}$-expansion and quotient matrix $Q_N$).** Fix $m \in \{0, \dots, q - 1\}$ and write $a := 2m \in A$, $b := 2m + 1 \in B$ ($b - a = 1$). Split $R_B$ into the $q$ disjoint $(N - 2)$-dimensional row slices $R_b^{\backslash a} := \operatorname{span}\{E_{b, j} : j \neq a, b\}$ and the $q$-dimensional remainder slice $U := \operatorname{span}\{u_k := E_{2k+1, \, 2k} : 0 \le k \le q - 1\}$.

1. **The $N - 2$ indices $r_t := (b + t) \bmod N$ ($1 \le t \le N - 2$):** Reading off the $O(S)$ coefficients from $z_{m, b} = S$ and $z_{m, k} = 1$ ($k \neq a, b$), Term 1 gives $+S E_{b, r_t}$, Term 2 is $O(1)$, and Term 3 at $i = b$ gives $-S E_{b, r_{t+1}}$ for $1 \le t \le N - 3$ and $O(1)$ at $t = N - 2$ (where $j = a$ is excluded). Thus the $S^0$ limit of $S^{-1} \widehat{w}^{(m, r_t)}(S)$ is $E_{b, r_t} - E_{b, r_{t+1}}$ ($t \le N - 3$) and $E_{b, r_{N-2}}$ ($t = N - 2$), forming an $(N - 2) \times (N - 2)$ unitriangular bidiagonal matrix $B_{N-2}$ on $R_b^{\backslash a}$ with $\det B_{N-2} = 1$ (Lean 4 `det_bidiagSlice`).
2. **The remaining index $r = b$:** In $\widehat{w}^{(m, b)}(S)$, Term 1 is $O(S^{-1})$, Term 2 equals $-S \sum_{t=1}^{N-2} E_{b, r_t}$, and Term 3 (shift $-1$, $j = i + 1$) gives $-S E_{b, r_1}$ at $i = b$ plus the $O(1)$ sum $-\sum_{i \in B \backslash \{b\}, \, i \neq a - 1} E_{i, i + 1}$ (for both even and odd $N \ge 4$, odd $i \le 2q - 1$ implies $i + 1$ is even, so $i + 1 \neq b$). By the exact telescopic identity $\sum_{t=1}^{N-2} (1 + t) B_{N-2}(\cdot, t) = E_{b, r_1} + \sum_{t=1}^{N-2} E_{b, r_t}$ (Lean 4 `bidiagSlice_cancel_sum`), the elementary column operation
   $$\zeta^{(m)}(S) \;:=\; \widehat{w}^{(m, b)}(S) \;+\; \sum_{t=1}^{N-2} (1 + t) \, \widehat{w}^{(m, r_t)}(S)$$
   cancels all $O(S)$ entries identically, leaving $\zeta^{(m)}(S) \in \mathbb{Z}[S^{-1}]^{q(N-1)}$.
3. **Exact $S^0$ projection onto $U$:** For $k = m$, column $a = 2m$ never appears in $\widehat{w}^{(m, r)}(S)$, giving $0$. For $k \neq m$, Term 3 of $\widehat{w}^{(m, b)}$ has shift $-1 \not\equiv +1 \pmod N$ ($N \ge 4$) and contributes $0$; Term 1 of $\widehat{w}^{(m, r_t)}$ hits $u_k$ at $r_t = 2k$ with weight $+(1 + t(2k))$; Term 2 hits $u_k$ at $r_t = 2k + 1$ with weight $-(1 + t(2k + 1))$; Term 3 hits $u_k$ at $r_t = a - 1 = r_{N-2}$ with weight $-(1 + (N - 2))$. For all $N \ge 4$ (even and odd) and $k \neq m < q$, the cyclic-arc position $t(x) = (x + N - (2m + 1)) \bmod N$ satisfies $1 \le t(2k) \le N - 3$ and $t(2k + 1) = t(2k) + 1$ (Lean 4 `arcPos_bounds_and_succ`). Summing yields
   $$[S^0] \bigl\langle u_k, \, \zeta^{(m)}(S) \bigr\rangle \;=\; (1 + t(2k)) - (1 + t(2k) + 1) - (N - 1) \;=\; -N \qquad (k \neq m).$$
   Thus the $q \times q$ quotient block on $U$ is $Q_N = -N(J_q - I_q)$ (Lean 4 `zetaQuotient_eq_QMat`), whose determinant over every commutative ring is
   $$\det(Q_N) \;=\; -N^q (q - 1)$$
   (Lean 4 `det_QMat`). After scaling the $q(N - 2)$ bidiagonal columns $\widehat{w}^{(m, r_t)}$ by $S^{-1}$, the full three-stage block-triangular leading matrix has determinant $-S^{c(N-1)-q} N^q (q - 1)$ (Lean 4 `det_block_reduction_allN`); before this $S^{-1}$-rescaling, the leading term of $[T^{c(N-1)}] \det M_N(T, S)$ is $\pm S^{N(N-1) - 2q} N^q (q - 1)$.

**Step 4 (Conclusion via Chevalley's theorem and characteristic $p$).** By Steps 1–3, the rational function $\det \mathcal{J}_{\mathrm{off}}(\varepsilon, T, S)$ has nonzero leading Laurent coefficient $\pm N^q(q - 1)$ in $\mathbb{Z}[[\varepsilon]][[T^{-1}]][[S^{-1}]]$ for all $N \ge 4$ (and nonzero explicit values $\pm 2$ at $N = 2$ and $\pm 35/12$ at $N = 3$). Because $\det \mathcal{J}_{\mathrm{off}}$ is a rational function whose denominator $(1 + N\varepsilon)^k$ evaluates to $1$ at $\varepsilon = 0$, it does not vanish identically over $\mathbb{C}$ (nor over any algebraically closed field $\mathbb{K}$ of characteristic $p \nmid N(q - 1)$ for $N \ge 4$, where $-N^q(q - 1) \not\equiv 0 \pmod p$, Lean 4 `det_QMat_ne_zero_charP`). Note also that $p \nmid N$ guarantees that $\mathbb{K}$ contains a primitive $N$-th root of unity and that $F_N$ is invertible over $\mathbb{K}$, preserving the intertwining equivalence between $\Psi_{N+1}^{(D)}$, $\Psi_{N+1}^{(C)}$, and $\Phi_{N+1, F_N}$.

At a smooth point with $\det \mathcal{J}_N \neq 0$, the differential $d\Psi_{N+1}^{(D)}$ is surjective. Over $\mathbb{C}$, the holomorphic submersion theorem yields an open ball in the image, so $\Psi_{N+1}^{(D)}$ is dominant; over any algebraically closed $\mathbb{K}$ with $p \nmid N(q - 1)$, surjectivity of the differential at a closed point implies separable dominance. By Chevalley's theorem, the image of a dominant morphism of affine varieties over an algebraically closed field is constructible and Zariski-dense, hence contains a nonempty Zariski-open subset $\mathcal{G} \subset \mathrm{GL}_N(\mathbb{K})$. Over $\mathbb{C}$, $\mathbb{C}^{N \times N} \backslash \mathcal{G}$ is a proper Zariski-closed subset (contained in a proper algebraic hypersurface), so $\mathcal{G}$ is Euclidean open, Euclidean dense, and of full Lebesgue measure. $\square$

---

## 3.2 Proof of Theorem 2

Fix $N \ge 1$. Because scalar multiples commute with $F_N$ and can be absorbed into $D_1$, restricting $\Phi_{N+1, F_N}$ to $(D_k)_{0,0} = 1$ for $k = 2, \dots, N + 1$ gives a morphism $\widetilde{\Phi} : (\mathbb{C}^\times)^{N^2} \to \mathrm{GL}_N(\mathbb{C})$ with the same image as $\Phi_{N+1, F_N}$. By Theorem 1, its right-translated $N^2 \times N^2$ complex Jacobian determinant $\Delta(z) := \det(d\widetilde{\Phi}_z \cdot \widetilde{\Phi}(z)^{-1})$ is a nonzero Laurent polynomial on $(\mathbb{C}^\times)^{N^2}$.

The compact torus $\mathbb{T}^{N^2} = \{z \in (\mathbb{C}^\times)^{N^2} : |z_j| = 1 \; \forall j\}$ is Zariski-dense in $(\mathbb{C}^\times)^{N^2}$ (by induction on the number of variables, since a univariate Laurent polynomial vanishing on the infinite circle $S^1$ vanishes identically). Hence $\Delta|_{\mathbb{T}^{N^2}}$ is a real-analytic function not identically zero on the connected manifold $\mathbb{T}^{N^2}$, so $\Omega := \{z \in \mathbb{T}^{N^2} : \Delta(z) \neq 0\}$ is dense, open, and of full Haar measure in $\mathbb{T}^{N^2}$.

At any $z \in \Omega$, let $U := \widetilde{\Phi}(z) \in U(N)$ and define the unitary prefix products
$$A_{N+1} := I_N, \qquad A_k := D_{N+1} F_N D_N F_N \cdots D_{k+1} F_N \in U(N) \quad (1 \le k \le N).$$
The right-translated real differential $L_z := d(\widetilde{\Phi}|_{\mathbb{T}^{N^2}})_z \cdot U^\dagger : \mathbb{R}^{N^2} \to \mathfrak{u}(N)$ maps $\dot{\phi} \in \mathbb{R}^{N^2}$ to $\sum_{k=1}^{N+1} A_k (i \operatorname{diag}(\dot{\phi}_k)) A_k^\dagger \in \mathfrak{u}(N)$ (with $\dot{\phi}_{k, 0} = 0$ for $k \ge 2$). Because $A_k \in U(N)$ satisfies $A_k^\dagger = A_k^{-1}$, complexifying $\mathbb{R}^{N^2} \otimes_{\mathbb{R}} \mathbb{C} = \mathbb{C}^{N^2}$ and $\mathfrak{u}(N) \otimes_{\mathbb{R}} \mathbb{C} = \mathfrak{gl}_N(\mathbb{C})$ recovers $d\widetilde{\Phi}_z \cdot U^{-1}$ composed with the invertible diagonal coordinate scaling $\dot{w}_{k, j} \mapsto i z_{k, j} \dot{w}_{k, j}$, which has complex rank $N^2$ since $\Delta(z) \neq 0$. Thus $\operatorname{rank}_{\mathbb{R}}(L_z) = \operatorname{rank}_{\mathbb{C}}(L_z \otimes_{\mathbb{R}} \mathbb{C}) = N^2$, and the real inverse function theorem maps a neighborhood of $z$ in $\mathbb{T}^{N^2}$ diffeomorphically onto an open neighborhood of $U$ in $U(N)$. Finally, under the global scalar-phase splitting $\mathbb{T}^{N(N+1)} \cong \mathbb{T}^{N^2} \times \mathbb{T}^N$ (parametrizing the $(D_k)_{0, 0}$ phases for $k = 2, \dots, N + 1$ and absorbing their product into $D_1$), the real Jacobian of $\Phi_{N+1, F_N}^U$ likewise has full rank $N^2$ on $\Omega \times \mathbb{T}^N$, which is dense, open, and of full Haar measure in $\mathbb{T}^{N(N+1)}$. $\square$

---

## 3.3 Proof of Theorem 3

We first prove an elementary trigonometric lemma (formalized in full in Lean 4 as `sum_cos_arith`, `sum_abs_cos_le`, `sum_abs_cos_attained`, `N_mul_sin_pi_div_two_N_ge`, and `depth4_obstruction_pos`).

**Lemma 3.1 (Sharp Cosine-Modulus Sum).** *For every integer $N \ge 2$,*
$$\max_{\gamma \in \mathbb{R}} \sum_{k=0}^{N-1} \left|\cos\!\left(\gamma + \frac{\pi k}{N}\right)\right| \;=\; \frac{1}{\sin\!\left(\frac{\pi}{2N}\right)},$$
*attained at $\gamma = -\frac{\pi}{2} + \frac{\pi}{2N}$. Moreover, for every $N \ge 3$, $N \sin(\frac{\pi}{2N}) \ge \frac{3}{2} > \sqrt{2}$, so $\frac{\sqrt{2}}{N \sin(\pi/(2N))} < 1$ (and equality holds at $N = 2$).*

*Proof.* Set $q := \lfloor (\gamma + \pi / 2) / (\pi / N) \rfloor \in \mathbb{Z}$ and $\alpha := \gamma - q \pi / N \in [-\frac{\pi}{2}, -\frac{\pi}{2} + \frac{\pi}{N})$. Reindexing by $k \mapsto (k + q) \bmod N$ and using $|\cos(x + m\pi)| = |\cos x|$ maps the sum to $\sum_{j=0}^{N-1} \cos(\alpha + \pi j / N)$, since every $\alpha + \pi j / N \in [-\frac{\pi}{2}, \frac{\pi}{2})$ has nonnegative cosine. Multiplying by $2 \sin(\frac{\pi}{2N})$ and telescoping via $2 \sin(\frac{\pi}{2N}) \cos(\alpha + \frac{\pi j}{N}) = \sin(\alpha + \frac{\pi(2j+1)}{2N}) - \sin(\alpha + \frac{\pi(2j-1)}{2N})$ gives
$$\sum_{j=0}^{N-1} \cos\!\left(\alpha + \frac{\pi j}{N}\right) \;=\; \frac{\cos\!\left(\alpha + \frac{\pi}{2} - \frac{\pi}{2N}\right)}{\sin\!\left(\frac{\pi}{2N}\right)} \;\le\; \frac{1}{\sin\!\left(\frac{\pi}{2N}\right)},$$
with equality at $\alpha = -\frac{\pi}{2} + \frac{\pi}{2N}$. Finally, because $\sin$ is concave on $[0, \pi]$, writing $\frac{\pi}{2N} = (1 - \frac{3}{N}) \cdot 0 + \frac{3}{N} \cdot \frac{\pi}{6}$ for $N \ge 3$ gives $\sin(\frac{\pi}{2N}) \ge \frac{3}{N} \sin(\frac{\pi}{6}) = \frac{3}{2N}$, hence $N \sin(\frac{\pi}{2N}) \ge \frac{3}{2} > \sqrt{2}$. At $N = 2$, $2 \sin(\frac{\pi}{4}) = \sqrt{2}$. $\square$

### Proof of Theorem 3(a)

Let $W = D_4 F_N D_3 F_N D_2 F_N D_1 \in S_{F_N, 4}$. Using $F_N D_3 F_N = (F_N D_3 F_N^\dagger) P_{\mathrm{rev}} = C_3 P_{\mathrm{rev}}$ ($C_3 = \operatorname{circ}(c_0, \dots, c_{N-1}) \in \mathcal{C}_N \cap U(N)$), $\widetilde{D}_2 := P_{\mathrm{rev}} D_2 P_{\mathrm{rev}} \in \mathbb{T}^N$, and $P_{\mathrm{rev}} F_N = F_N^\dagger$, we have
$$B := D_4^\dagger W D_1^\dagger F_N = C_3 \widetilde{D}_2, \qquad |B_{i, j}| = |c_{(j - i) \bmod N}|.$$
In particular, $|B_{0, k}| = |B_{2, (k+2)\bmod N}| = |c_{k \bmod N}|$ for all $k \in \mathbb{Z}/N\mathbb{Z}$. Let $A := D_4^\dagger U_0 D_1^\dagger F_N$ with $D_1^\dagger = \operatorname{diag}(e^{i\alpha_0}, \dots, e^{i\alpha_{N-1}})$. From $U_0 = H_2 \oplus I_{N-2}$, $|A_{2, k}| = \frac{1}{\sqrt{N}}$ and $|A_{0, k}| = \frac{1}{\sqrt{2N}} |e^{i\alpha_0} + e^{i\alpha_1} \omega^{-k}| = \sqrt{\frac{2}{N}} |\cos(\gamma + \frac{\pi k}{N})|$ where $\gamma := (\alpha_0 - \alpha_1)/2$. By unitary invariance of $\|\cdot\|_F$, the reverse triangle inequality, $(x - c)^2 + (y - c)^2 \ge \frac{1}{2}(x - y)^2$ (Lean 4 `depth4_row_comparison`), $\sum_k |A_{0,k}|^2 = \sum_k |A_{2,k}|^2 = 1$, and Lemma 3.1:
$$\|W - U_0\|_F^2 = \|A - B\|_F^2 \ge \frac{1}{2} \sum_{k=0}^{N-1} \bigl(|A_{0, k}| - |A_{2, k+2}|\bigr)^2 = 1 - \frac{\sqrt{2}}{N} \sum_{k=0}^{N-1} \left|\cos\!\left(\gamma + \frac{\pi k}{N}\right)\right| \ge 1 - \frac{\sqrt{2}}{N \sin\!\left(\frac{\pi}{2N}\right)} > 0.$$
At $N = 3$, $1 - \frac{\sqrt{2}}{3 \sin(\pi/6)} = 1 - \frac{2\sqrt{2}}{3} = \frac{(2 - \sqrt{2})^2}{6}$ (Lean 4 `depth4_obstruction_N3`), giving $\|W - (H_2 \oplus 1)\|_F \ge \frac{2 - \sqrt{2}}{\sqrt{6}}$ and $\rho_c(H_2 \oplus 1, S_{F_3, 4}) \ge \frac{2 - \sqrt{2}}{6}$. $\square$

### Proof of Theorem 3(b)

We combine three self-contained lemmas with Theorem 2 of Idel and Wolf (2015, arXiv:1408.5728v3).

**Lemma 3.2 (Doubly-Stochastic Circulant Criterion in $N = 3$).** *If a $3 \times 3$ matrix $P = (p_{ij})$ over a commutative ring has all row and column sums equal to $1$ and constant diagonal $p_{00} = p_{11} = p_{22} = a$, then $P$ is circulant: $p_{01} = p_{12} = p_{20}$ and $p_{02} = p_{10} = p_{21}$.*

*Proof.* Set $b := p_{01}$. Row 0 gives $p_{02} = 1 - a - b$; column 2 gives $p_{12} = b$; row 1 gives $p_{10} = 1 - a - b$; column 0 gives $p_{20} = b$; row 2 gives $p_{21} = 1 - a - b$ (Lean 4 `doubly_stochastic_eq_diag_circulant`). $\square$

**Lemma 3.3 (Circulant-Modulus Rigidity in $U(3)$).** *A matrix $M \in U(3)$ factors as $M = \Lambda_1 C_{\mathrm{mid}} \Lambda_2$ with $\Lambda_1, \Lambda_2 \in \mathbb{T}^3$ and $C_{\mathrm{mid}} \in \mathcal{C}_3 \cap U(3)$ if and only if its entrywise modulus matrix $|M|$ is circulant.*

*Proof.* Necessity is immediate. Conversely, suppose $|M_{ij}| = r_{(j-i)\bmod 3}$ with $r_0^2 + r_1^2 + r_2^2 = 1$.

- *Boundary case ($\min(r_0, r_1, r_2) = 0$):* Multiplying on the right by a cyclic shift $X^t \in \mathcal{C}_3 \cap U(3)$, assume $r_0 = 0$. Orthogonality of rows 0 and 1 gives $M_{02}\overline{M_{12}} = 0$, so $r_2 r_1 = 0$; hence a single entry $r_s = 1$ ($s \in \{1, 2\}$) and $M = \Lambda_1 X^{-s}$ (so the original matrix factors as $\Lambda_1 X^{-s-t}$).
- *Interior case ($r_0, r_1, r_2 > 0$):* Choose $L_{1,\mathrm{norm}}, L_{2,\mathrm{norm}} \in \mathbb{T}^3$ so row 0 and column 0 of $M' := L_{1,\mathrm{norm}} M L_{2,\mathrm{norm}}$ are real positive:
  $$M' \;=\; \begin{pmatrix} r_0 & r_1 & r_2 \\ r_2 & r_0 e^{i\alpha} & r_1 e^{i\beta} \\ r_1 & r_2 e^{i\gamma} & r_0 e^{i\delta} \end{pmatrix}.$$
  Orthogonality of Row 0 $\perp$ Row 2 ($r_0 r_1 + r_1 r_2 e^{i\gamma} + r_2 r_0 e^{i\delta} = 0$), Col 0 $\perp$ Col 1 ($r_0 r_1 + r_2 r_0 e^{i\alpha} + r_1 r_2 e^{i\gamma} = 0$), and Row 0 $\perp$ Row 1 ($r_0 r_2 + r_0 r_1 e^{i\alpha} + r_1 r_2 e^{i\beta} = 0$) implies $e^{i\delta} = e^{i\alpha}$ and $e^{i\gamma} = e^{i(\alpha - \beta)}$ (Lean 4 `circulant_modulus_rigidity_phase_elim`). Setting $\phi_2 := (-\alpha - \beta)/3$, $\phi_1 := -\alpha - \phi_2$, $A_1 := \operatorname{diag}(1, e^{-i\phi_2}, e^{-i\phi_1})$, $A_2 := \operatorname{diag}(1, e^{-i\phi_1}, e^{-i\phi_2})$, and $C_{\mathrm{mid}} := \operatorname{circ}(r_0, r_1 e^{i\phi_1}, r_2 e^{i\phi_2})$ yields $A_1 C_{\mathrm{mid}} A_2 = M'$ identically (Lean 4 `circulant_modulus_rigidity_assembly`), so $C_{\mathrm{mid}} \in \mathcal{C}_3 \cap U(3)$ and $M = (L_{1,\mathrm{norm}}^\dagger A_1) C_{\mathrm{mid}} (A_2 L_{2,\mathrm{norm}}^\dagger)$. $\square$

**Lemma 3.4 (Diagonal-Modulus Equalization for $1 \oplus W_2$).** *For every $W_2 \in U(2)$, there exists $C_1 \in \mathcal{C}_3 \cap U(3)$ such that $M := C_1(1 \oplus W_2)$ has equal diagonal moduli $|M_{00}| = |M_{11}| = |M_{22}|$.*

*Proof.* Write $W_2 = \begin{pmatrix} a & b \\ c & d \end{pmatrix} \in U(2)$ and $C_1 = \operatorname{circ}(u_0, u_1, u_2)$, so $M_{00} = u_0$, $M_{11} = u_0 a + u_1 c$, $M_{22} = u_0 d + u_2 b$.

- *Case 1 ($c = 0$):* Take $C_1 = I_3$; then $|M_{00}| = |M_{11}| = |M_{22}| = 1$.
- *Case 2 ($a = 0$):* Take $C_1 = \frac{1}{\sqrt{3}}\operatorname{circ}(1, \omega^2, 1)$ ($\omega = e^{2\pi i/3}$); then $|M_{00}| = |M_{11}| = |M_{22}| = 1/\sqrt{3}$.
- *Case 3 ($|a| = |d| = \cos\theta \in (0, 1)$, $|b| = |c| = \sin\theta \in (0, 1)$):* Set $p_1 := -a/c = \cot\theta \, e^{i\psi}$; by unitarity of $W_2$, $d/b = \overline{p_1}$. A normalized triple $(u_0, u_1, u_2) = u_0(1, z_1, z_2)$ ($u_0 = (1 + |z_1|^2 + |z_2|^2)^{-1/2} > 0$) generates a unitary circulant $C_1$ if and only if
  $$z_1 + \overline{z_1} z_2 + \overline{z_2} \;=\; 0. \tag{1}$$
  For $|z_1| \neq 1$, the unique solution is $z_2(z_1) = (\overline{z_1} - z_1^2)/(|z_1|^2 - 1)$ (Lean 4 `circulant_orthogonality_param`). Equal diagonal moduli hold if and only if $|z_1 - p_1| = \csc\theta$ and $g(z_1) := |\overline{p_1} + z_2|^2 - \csc^2\theta = 0$. Parameterize $\mathcal{C}_1 = \{|z_1 - p_1| = \csc\theta\}$ by $z_1(\psi + \tau) = p_1 + \csc\theta \, e^{i(\psi + \tau)}$; setting $\alpha_0 := \arccos(-\cos\theta) \in (\frac{\pi}{2}, \pi)$ defines the open outer arc $\mathcal{C}_1^{\mathrm{out}} = \{\tau \in (-\alpha_0, \alpha_0)\}$ on which $|z_1| > 1$, with unit-circle endpoint $z_1^+ := z_1(\psi + \alpha_0)$.

  Choose $k \in \{0, 1, 2\}$ maximizing $c_k := \cos(\psi - \frac{2\pi k}{3}) \ge \frac{1}{2} > 0$. Along the ray $\mathbb{R}_{>0} \omega^k$, the equation $|r \omega^k - p_1|^2 = \csc^2\theta$ gives the unique root $r_k = c_k \cot\theta + \sqrt{c_k^2 \cot^2\theta + 1} > 1$ with $2 c_k \cot\theta = r_k - r_k^{-1}$. At $z_1^{(k)} := r_k \omega^k \in \mathcal{C}_1^{\mathrm{out}}$, $z_2(z_1^{(k)}) = -\frac{r_k}{r_k + 1} \omega^{-k}$ (Lean 4 `cube_root_ray_z2`) and
  $$g(z_1^{(k)}) \;=\; (\cot^2\theta - \csc^2\theta) + \left(\frac{r_k}{r_k + 1}\right)^2 - \frac{r_k}{r_k + 1}\left(r_k - \frac{1}{r_k}\right) \;=\; -\frac{r_k(r_k^2 + r_k + 1)}{(r_k + 1)^2} \;<\; 0$$
  (Lean 4 `cube_root_ray_neg`).

  - *Subcase 3a ($(z_1^+)^3 \neq 1$):* As $\tau \uparrow \alpha_0$ along $\mathcal{C}_1^{\mathrm{out}}$, $|z_1|^2 - 1 \downarrow 0$ while $\overline{z_1} - z_1^2 \to (z_1^+)^{-1}(1 - (z_1^+)^3) \neq 0$, so $g(z_1(\psi + \tau)) \to +\infty$. By the Intermediate Value Theorem on $[\tau_k, \alpha_0)$, there exists $z_1^* \in \mathcal{C}_1^{\mathrm{out}}$ with $g(z_1^*) = 0$.
  - *Subcase 3b ($z_1^+ = \omega^j$):* Set $z_1^* := \omega^j \in \mathcal{C}_1$ and $z_2(y) := \omega^{-j}(-\frac{1}{2} + iy)$ for $y \ge 0$. This satisfies (1) identically (Lean 4 `degenerate_straight_line_orth`). Because $\omega^j = z_1^+ \in \mathcal{C}_1$, we have $|\omega^j - p_1|^2 = \csc^2\theta = 1 + |p_1|^2$, which implies $2\operatorname{Re}(\overline{p_1}\omega^j) = 0$ and hence $|\overline{p_1} + z_2(0)|^2 - \csc^2\theta = (|p_1|^2 + \frac{1}{4} - \operatorname{Re}(\overline{p_1}\omega^j)) - (1 + |p_1|^2) = -\frac{3}{4} < 0$ (Lean 4 `degenerate_y0_neg`), while $|\overline{p_1} + z_2(y)|^2 - \csc^2\theta \to +\infty$ as $y \to +\infty$. By the Intermediate Value Theorem, there exists $y^* > 0$ with $|\overline{p_1} + z_2(y^*)| = \csc\theta$. $\square$

**Completion of Proof of Theorem 3(b).** Let $U \in U(3)$. By Theorem 2 of Idel and Wolf (2015, arXiv:1408.5728v3), there exist $L, R \in \mathbb{T}^3$ such that $A := L^\dagger U R^\dagger$ satisfies $A \mathbf{1} = A^T \mathbf{1} = \mathbf{1}$. Since $A$ is unitary and $F_3 e_0 = F_3^\dagger e_0 = \frac{1}{\sqrt{3}} \mathbf{1}$, we have $F_3^\dagger A F_3 = 1 \oplus W_2$ for some $W_2 \in U(2)$, i.e. $U = L F_3 (1 \oplus W_2) F_3^\dagger R$. By Lemmas 3.4, 3.2, and 3.3, there exist $C_1, C_{\mathrm{mid}} \in \mathcal{C}_3 \cap U(3)$ and $\Lambda_1, \Lambda_2 \in \mathbb{T}^3$ with $1 \oplus W_2 = C_1^\dagger \Lambda_1 C_{\mathrm{mid}} \Lambda_2$. Using $P_{\mathrm{rev}} = F_3^2$ and defining the five diagonal unitaries
$$D_5 := L (F_3 C_1^\dagger F_3^\dagger), \quad D_4 := \Lambda_1, \quad D_3 := P_{\mathrm{rev}} (F_3 C_{\mathrm{mid}} F_3^\dagger) P_{\mathrm{rev}}, \quad D_2 := P_{\mathrm{rev}} \Lambda_2 P_{\mathrm{rev}}, \quad D_1 := R,$$
the ring identity `five_mask_fourier_assembly` (also verified symbolically in `verify_t2_sympy.py`) yields $D_5 F_3 D_4 F_3 D_3 F_3 D_2 F_3 D_1 = L F_3 (1 \oplus W_2) F_3^\dagger R = U$. Together with Theorem 3(a), $L_{\min}(3, F_3) = 5$. $\square$

---

## 3.4 Proof of Theorem 4

Both parts of Theorem 4 are formalized completely end-to-end in Lean 4 (`T2DftDepth/Theorem4And5States.lean`).

**(a)** Let $u := D_1 F_N |0\rangle = \frac{1}{\sqrt{N}}(d_{1,0}, \dots, d_{1,N-1})^T$ ($|d_{1,j}| = 1$) and $v := F_N u$. For any $D_2 \in \mathbb{T}^N$, $|\langle \psi_* | D_2 v \rangle| \le \frac{1}{\sqrt{2}}(|v_0| + |v_1|)$. Choosing unit scalars $a_0, a_1 \in \mathbb{T}$ with $a_0 v_0 = |v_0|$, $a_1 v_1 = |v_1|$, and writing $a_1 / a_0 = e^{i\delta}$, Lemma 3.1 gives
$$|v_0| + |v_1| \;=\; \frac{1}{N} \left|\sum_{j=0}^{N-1} a_0 d_{1,j}\bigl(1 + e^{i(\delta - 2\pi j / N)}\bigr)\right| \;\le\; \frac{2}{N} \sum_{j=0}^{N-1} \left|\cos\!\left(-\frac{\delta}{2} + \frac{\pi j}{N}\right)\right| \;\le\; \frac{2}{N \sin\!\left(\frac{\pi}{2N}\right)},$$
yielding $|\langle \psi_* | D_2 v \rangle|^2 \le \frac{2}{N^2 \sin^2(\pi/(2N))}$ (`twoDft_fidelity_upper_bound`). For attainment (`twoDft_fidelity_attained`), set $\alpha^* := -\frac{\pi}{2} + \frac{\pi}{2N}$, $d_{1, j} := e^{i(\alpha^* + \pi j / N)}$, $(D_2)_{00} := 1$, and $(D_2)_{11} := e^{-2i\alpha^*}$; then $v_0 = \frac{1}{N \sin(\pi/(2N))}$ (the imaginary part vanishes by $j \leftrightarrow N - 1 - j$ symmetry) and $(D_2)_{11} v_1 = \overline{v_0} = v_0$, attaining $\frac{2}{N^2 \sin^2(\pi/(2N))}$. At $N = 2$ this equals $1$ (`twoDft_ceiling_eq_one_at_2`); for all $N \ge 3$, Lemma 3.1 gives $N \sin(\frac{\pi}{2N}) \ge \frac{3}{2}$, so the ceiling is at most $\frac{8}{9} < 1$ (`twoDft_ceiling_le_eight_ninths`, `twoDft_not_universal_ge_3`). Moreover, because $x \mapsto \frac{\sin x}{x}$ is strictly decreasing on $(0, \frac{\pi}{2}]$ (its derivative $(x \cos x - \sin x)/x^2 < 0$ since $\tan x > x$ on $(0, \frac{\pi}{2})$) with $\lim_{x \to 0^+} \frac{\sin x}{x} = 1$, substituting $x = \frac{\pi}{2N}$ shows that $\frac{2}{N^2 \sin^2(\pi/(2N))} = \frac{8}{\pi^2}\bigl(\frac{x}{\sin x}\bigr)^2$ is strictly decreasing in $N \ge 2$ with limit $8 / \pi^2 \approx 0.81057$ as $N \to \infty$.

**(b)** Let $|\psi\rangle \in \mathbb{C}^3$ with $\|\psi\|_2 = 1$. Choose $D_3 \in \mathbb{T}^3$ so that $a := D_3^\dagger |\psi\rangle = (|\psi_0|, |\psi_1|, |\psi_2|)^T \in \mathbb{R}_{\ge 0}^3$, and set $w := F_3^\dagger a$. Then $w_0 = x := (a_0 + a_1 + a_2)/\sqrt{3} > 0$ and $|w_1| = |w_2| = y := \sqrt{(a_0^2 + a_1^2 + a_2^2 - a_0 a_1 - a_1 a_2 - a_2 a_0)/3} \ge 0$, with $x^2 + 2y^2 = 1$ and
$$4 x^2 - y^2 \;=\; (a_0^2 + a_1^2 + a_2^2) + 3(a_0 a_1 + a_1 a_2 + a_2 a_0) \;\ge\; 1 \;>\; 0$$
(`threeDft_N3_discriminant`). Thus $0 \le y / (2x) < 1$ and $\alpha := \arccos(-y / (2x))$ is well-defined. Choosing $D_2 \in \mathbb{T}^3$ so that $v := D_2^\dagger w = (x, y e^{i\alpha}, y e^{i\alpha})^T$ (taking $(D_2)_{kk} = 1$ whenever $v_k = 0$), direct evaluation of $u := F_3^\dagger v$ gives $3|u_0|^2 = |x + 2 y e^{i\alpha}|^2 = x^2 + 4y^2 + 4xy \cos\alpha = x^2 + 2y^2 = 1$ and $3|u_1|^2 = 3|u_2|^2 = |x - y e^{i\alpha}|^2 = x^2 + y^2 - 2xy \cos\alpha = x^2 + 2y^2 = 1$. Setting $D_1 := \sqrt{3} \operatorname{diag}(u) \in \mathbb{T}^3$ gives $D_3 F_3 D_2 F_3 D_1 F_3 |0\rangle = |\psi\rangle$ (`threeDft_state_universal_N3`). $\square$

---

## 3.5 Proof of Theorem 5

Theorem 5 is formalized completely end-to-end in Lean 4 (`threeDft_N4_inequality`, `threeDft_state_universal_N4`). Let $|\psi\rangle \in \mathbb{C}^4$ with $\|\psi\|_2 = 1$, and set $a_k := |\psi_k| \ge 0$ ($\sum_{k=0}^3 a_k^2 = 1$).

1. Choose $D_3 \in \mathbb{T}^4$ so that $a' := D_3^\dagger |\psi\rangle = (a_0, a_1, -a_2, -a_3)^T$ (taking $(D_3)_{kk} = 1$ if $a_k = 0$).
2. Set $p := a_0 + a_2 \ge 0$, $q := a_1 + a_3 \ge 0$, $u := a_0 - a_2$, $s := a_1 - a_3$, and compute $w := F_4^\dagger a'$ via $(F_4^\dagger)_{jk} = \frac{1}{2} i^{jk}$:
   $$w_0 = \frac{u + s}{2}, \qquad w_1 = \frac{p + i q}{2}, \qquad w_2 = \frac{u - s}{2}, \qquad w_3 = \frac{p - i q}{2}.$$
   Let $r_0 := |w_0| = |u + s|/2$, $r_2 := |w_2| = |u - s|/2$, and $y := |w_1| = |w_3| = \frac{1}{2}\sqrt{p^2 + q^2}$. Then $r_0^2 + r_2^2 + 2y^2 = 1$, $4y^2 = p^2 + q^2 = 1 + 2(a_0 a_2 + a_1 a_3) \ge 1 > 0$ (so $y \ge \frac{1}{2} > 0$), and
   $$4 r_0 r_2 \;=\; |u^2 - s^2| \;\le\; p^2 + q^2 \;=\; 4 y^2$$
   since $(p^2 + q^2) - (u^2 - s^2) = 4 a_0 a_2 + 2 a_1^2 + 2 a_3^2 \ge 0$ and $(p^2 + q^2) - (s^2 - u^2) = 4 a_1 a_3 + 2 a_0^2 + 2 a_2^2 \ge 0$.
3. Define $\eta := \frac{1}{2} \arccos(-r_0 r_2 / y^2) \in [\frac{\pi}{4}, \frac{\pi}{2}]$, so $\cos(2\eta) = -r_0 r_2 / y^2$, $4 y^2 \cos^2\eta = 2y^2 - 2 r_0 r_2$, and $4 y^2 \sin^2\eta = 2y^2 + 2 r_0 r_2$. Set $v := (r_0, \, i y e^{i\eta}, \, r_2, \, i y e^{-i\eta})^T$ (matching $|v_k| = |w_k|$) and choose $D_2 \in \mathbb{T}^4$ with $D_2^\dagger w = v$ (taking $(D_2)_{kk} = 1$ if $v_k = 0$).
4. Evaluating $u_{\mathrm{vec}} := F_4^\dagger v$ gives $2(u_{\mathrm{vec}})_{0, 2} = (r_0 + r_2) \pm 2 i y \cos\eta$ and $2(u_{\mathrm{vec}})_{1, 3} = (r_0 - r_2) \mp 2 i y \sin\eta$. Thus
   $$|2(u_{\mathrm{vec}})_{0, 2}|^2 = (r_0 + r_2)^2 + 4 y^2 \cos^2\eta = r_0^2 + r_2^2 + 2 y^2 = 1,$$
   $$|2(u_{\mathrm{vec}})_{1, 3}|^2 = (r_0 - r_2)^2 + 4 y^2 \sin^2\eta = r_0^2 + r_2^2 + 2 y^2 = 1.$$
   Setting $D_1 := 2 \operatorname{diag}(u_{\mathrm{vec}}) \in \mathbb{T}^4$ yields $D_3 F_4 D_2 F_4 D_1 F_4 |0\rangle = |\psi\rangle$. $\square$

---

# 4. Verification

Verification combines three independent layers run on an **Apple M5 Max** (macOS Darwin 27.2.0, single-threaded unless noted):

### 4.1 Lean 4 Formalization (`lean/T2DftDepth/`)

- **Toolchain:** Lean `4.34.1` (`leanprover/lean4:v4.34.1`).
- **Mathlib4 commit:** `d13f23b723b8a846827a245b89c10fc7d3f11612`.
- **Source size:** 2,347 lines across `T2DftDepth.lean` (3 lines), `T2DftDepth/Theorem1Core.lean` (481 lines), `T2DftDepth/Theorem3Identities.lean` (654 lines), `T2DftDepth/Theorem4And5States.lean` (1,153 lines), and `AuditAxioms.lean` (56 lines).
- **Commands:**
  ```bash
  lake exe cache get
  lake build T2DftDepth
  lake env lean AuditAxioms.lean
  grep -rnE '\b(sorry|axiom|native_decide|admit)\b' T2DftDepth.lean T2DftDepth/
  ```
- **Observed results (`logs/lean_build.log`, `logs/lean_axioms.log`):**
  - `lake build T2DftDepth`: exit code `0`, 3,212 jobs (`Theorem3Identities`: `3.0 s`; `Theorem1Core`: `5.2 s`; `Theorem4And5States`: `6.5 s`), 0 errors, 0 warnings.
  - `AuditAxioms.lean`: exit code `0`; all **40/40 audited theorems** depend solely on `[propext, Classical.choice, Quot.sound]` (`five_mask_fourier_assembly` depends on `[propext]` alone); source scan yields 0 occurrences of `sorry`, `axiom`, `native_decide`, or `admit`.

### 4.2 Dual Independent Python Verifiers (`verify/`)

| Verifier | Software Stack | Runtime | Built-in Tamper Checks |
|---|---|---|---|
| SymPy exact verifier | Python 3.9.6, SymPy 1.14.0 | 12.82 s | 5/5 caught |
| Clean-room stdlib verifier | Python 3.12.13 (stdlib only) | 1.56 s | 5/5 caught |

- **SymPy exact verifier** (`verify/verify_t2_sympy.py`, log `logs/verify_t2_sympy.log`):
  - *Exact checks:* Theorem 1 (`det(M_2) = -2`, 3-variable symbolic `det(M_3(r0, r1, r2))` equal to `35/12` at `(1, 2, 3)`, actual-product $\mathbb{Q}$-rank $N^2/N^2$ for $N = 2..6$ for both `D` and `C` starts, symbolic $O(S)$ cancellation and $Q_N = -N(J_q - I_q)$ for $N = 4..10$, DFT intertwining for $N = 2, 3, 4$); Theorem 3 (exact cube-root ray identity, degenerate line orthogonality, Circulant-Modulus Rigidity, full symbolic 5-mask assembly in $\mathbb{Q}[w_3]/(w_3^2 + w_3 + 1)$, exact $N = 3$ depth-4 bound $(2 - \sqrt{2})^2 / 6$); Theorem 4(a) (exact cyclotomic $\mathbb{Q}[z]/(z^{2N} + 1)$ attainment for $N = 2..10, 12$); Theorems 4(b) and 5 (exact symbolic $N = 3$ and $N = 4$ pure-state identities).
  - *Built-in tamper checks (5/5 caught):* (1) $L = 4$ at $N = 4$ drops rank to `13/16`; (2) $N = 3$ clock diagonal drops rank to `7/9`; (3) perturbed $\zeta^{(0)}$ leaves a nonzero $O(S)$ term; (4) omitting $P_{\mathrm{rev}}$ conjugation breaks 5-mask assembly; (5) flipping the sign of $\cos(2\eta)$ in Theorem 5 breaks flatness.
- **Clean-room standard-library verifier** (`verify/verify_t2_stdlib.py`, log `logs/verify_t2_stdlib.log`, zero third-party imports):
  - *Exact & computational checks:* Theorem 1 (actual-product rank $N^2/N^2$ for $N = 1..14$, both `D` and `C` starts, over two primes $p \in \{1000003, 1000033\}$, plus exact `Fraction` $\det(Q_N)$ for $N = 4..14$); Theorem 2 (real Jacobian rank $N^2/N^2$ at explicit unitary phases for $N = 2..8$, float64 sanity check); Theorem 3 (pure-stdlib bisection 5-mask factorization of 61 diverse and exact degenerate $U(3)$ cases, $\max \|U_{\mathrm{rec}} - U\|_F = 3.77 \times 10^{-15}$); Theorem 4(a) ($N = 2..50$ explicit $D_2$-aligned ceiling attainment and depth-4 bound $> 0$); Theorem 4(b) (1,009 $\mathbb{C}^3$ states including zero-amplitude edge cases, $\max \text{err} = 1.61 \times 10^{-15}$); Theorem 5 (1,039 $\mathbb{C}^4$ states including zero-amplitude edge cases, $\max \text{err} = 8.32 \times 10^{-16}$).
  - *Built-in tamper checks (5/5 caught):* (A) $L = N$ at $N = 5, 6$ drops rank; (B) unitary $L = 4$ at $N = 4$ drops rank to `13/16`; (C) flipped $z_2$ sign breaks circulant unitarity; (D) omitting the $(-a_2, -a_3)$ sign flip in Theorem 5 fails on $(|0\rangle + |2\rangle)/\sqrt{2}$; (E) corrupting $\alpha^*$ in Theorem 4(a) breaks explicit $D_2$ alignment and fidelity attainment.

**Commands to reproduce Python verification:**
```bash
python3 verify/verify_t2_sympy.py
python3.12 verify/verify_t2_stdlib.py
```

### 4.3 Theorem-to-Verification Traceability

| Result | Lean 4 End-to-End | Lean 4 Core | Python Checks | Prose-Only Steps |
|---|---|---|---|---|
| **Theorem 1** | No | 15 theorems | Exact $\mathbb{Q}$ ($N \le 6$), $\mathbb{F}_p$ ($N \le 14$), symbolic $Q_N$ ($N \le 10$) | Reduction from $d\Psi_{N+1}^{(D)}$ to block matrices, Laurent extraction, submersion, Chevalley |
| **Theorem 2** | No | Inherits Thm. 1 | Real Jacobian rank $N = 2..8$ (float64) | Zariski density of $\mathbb{T}^{N^2}$, complexification, real IFT, $\mathbb{T}^{N(N+1)}$ lift |
| **Theorem 3** | No | 16 theorems | Exact ray/rigidity/5-mask; 61 $U(3)$ cases (float64) | Thm. 3(a) matrix reduction, Idel–Wolf Thm. 2, boundary cases of Lemmas 3.3–3.4, 1D IVT, $F_3 C F_3^\dagger$ diagonality |
| **Theorem 4(a)** | **Yes** | 5 theorems | Exact cyclotomic $N \le 12$; float64 $N \le 50$ | Asymptotic limit $8/\pi^2$ remark only |
| **Theorem 4(b)** | **Yes** | 2 theorems | Exact symbolic; 1,009 $\mathbb{C}^3$ states (float64) | None |
| **Theorem 5** | **Yes** | 2 theorems | Exact symbolic; 1,039 $\mathbb{C}^4$ states (float64) | None |

**Lean 4 module mapping (40 audited theorems in `lean/AuditAxioms.lean`):**

- `T2DftDepth/Theorem1Core.lean` (15 theorems): formalizes the reduced block matrices and identities—Sherman–Morrison inverse, $\det Q_N$ over any `CommRing`, char-$0$ and char-$p$ nonvanishing, bidiagonal slice determinant and $O(S)$ cancellation, $\operatorname{Diag}_A$, cyclic-arc bounds, full $N(N - 1)$ block-triangular determinant (for arbitrary off-diagonal blocks), and $N = 2, 3$ base cases (`det_M2_exact`, `det_M3_symbolic`, `det_M3_at_123`). The derivation of these reduced blocks from $d\Psi_{N+1}^{(D)}$ is proved in Section 3.1 and checked on actual matrix products by the Python verifiers.
- `T2DftDepth/Theorem3Identities.lean` (16 theorems): formalizes the all-$N \ge 2$ Lemma 3.1 cosine-modulus sum and concavity threshold, $N = 3$ quantitative depth-4 lower bound, Lemma 3.2, Lemma 3.3 interior phase elimination and matrix assembly, Lemma 3.4 cube-root ray and degenerate straight-line identities, and the abstract ring identity `five_mask_fourier_assembly`. The Theorem 3(a) matrix reduction, boundary cases of Lemmas 3.3–3.4, and diagonality of $F_3 C F_3^\dagger$ are proved in Section 3.3 (with $F_3 C F_3^\dagger$ diagonality and full matrix assembly checked symbolically in `verify/verify_t2_sympy.py`).
- `T2DftDepth/Theorem4And5States.lean` (9 theorems): end-to-end proofs of Theorem 4(a) (`twoDft_fidelity_upper_bound`, `twoDft_fidelity_attained`, `twoDft_ceiling_eq_one_at_2`, `twoDft_ceiling_le_eight_ninths`, `twoDft_not_universal_ge_3`), Theorem 4(b) (`threeDft_N3_discriminant`, `threeDft_state_universal_N3`), and Theorem 5 (`threeDft_N4_inequality`, `threeDft_state_universal_N4`).

---

# 5. Computational Observations (Not Proofs) for Higher Dimensions

Multistart BFGS/L-BFGS-B floating-point experiments (IEEE-754 float64, 16–64 random restarts per target minimizing $\|W(\phi) - U_{\mathrm{target}}\|_F^2$ over unconstrained phase vectors $\phi \in \mathbb{R}^{NL}$) gave the following **computational observations (not proofs)** regarding $L_{\min}(N, F_N)$ and $d_{\mathrm{state}}(N, F_N)$ for higher $N$:

1. **$N = 4, L = 6$:** Across 25 Haar-random unitaries, 20 Fourier-absorption-residual targets $L_{F_4}(\phi) F_4$, and $P_{\mathrm{swap}}(0, 1)$, residuals reached $\le 1.88 \times 10^{-8}$. Restricting the left circulant $C_3$ to the 1-parameter family $T(a)$ of arXiv:2510.19397v3 failed on Haar targets (residual $0.116$), and Idel–Wolf targets $1 \oplus W_3$ did not fit in 4 alternating $C, D$ factors (worst squared Frobenius residual $\ge 0.342$).
2. **$N = 5, L = 6$:** On $P_{\mathrm{swap}}(0, 1)$ and $P_{\mathrm{swap}}(0, 2)$, residuals plateaued identically at $\|U - P\|_F^2 = 0.108197509215$ ($\|U - P\|_F = 0.328933897942$); on 3-cycles and $(0\,1)(2\,3)$, at $0.06243269$; on $H_2 \oplus I_3$, at $0.02211327$; whereas $I_5$ and Haar-random $U(5)$ targets reached $\le 2.6 \times 10^{-16}$. Quadratic shift-trace invariants $|\operatorname{tr}(M Z^a M^\dagger X^b)|$ attain their full unitary maximum $5.0$ on $C_5 D_4 C_3 D_2$, $P_{\mathrm{swap}}(0, 1)$ is approached over $\mathrm{GL}_5(\mathbb{C})$ at $L = 6$ ($\|U - P\|_F^2 \le 3.19 \times 10^{-5}$), and the unitary optimum at $0.1081975$ has real Jacobian rank $24 < 25$ (smooth codimension-1 boundary).
3. **$N = 6, L = 7$ and $N = 7, L = 8$:** $P_{\mathrm{swap}}(0, 1)$ reached $\le 5.1 \times 10^{-8}$ at both $(N=6, L=7)$ and $(N=7, L=8)$, while random block-diagonal $U_3 \oplus U_3$ targets at $(N=6, L=7)$ stalled at $2.2 \times 10^{-4}$ to $7.2 \times 10^{-3}$.
4. **Pure states at $N = 5, 6$:** Fixing $D_3^\dagger |\psi\rangle = |\psi|$ and optimizing only $D_2$ succeeded on sampled random states ($\le 2.2 \times 10^{-17}$) but failed at $N = 5$ on $(|0\rangle - |1\rangle)/\sqrt{2}$ (flatness loss $10^{-2}$), indicating that nontrivial phase choice in $D_3$ is necessary for $N \ge 5$.

---

# 6. Scope and Limits

- **Unread paywalled sources:** The Springer journal PDF of Huhtanen and Perämäki (2015, doi:10.1007/s00041-015-9395-0) and the journal PDFs of Schmid et al. (2000), Biran–Entov–Polterovich (2004), and Saygin et al. (2020) were not downloaded directly. Their bibliographic metadata were checked via Crossref and OpenCitations; statements attributed to them follow their published abstracts or direct quotations in the read LaTeX sources: arXiv:1408.5728v3, arXiv:1912.04721v1, arXiv:2002.01371v5, arXiv:2312.05648v1, arXiv:2505.00580v2, arXiv:2508.20010v2, arXiv:2510.19397v3, arXiv:2510.25323v4, and arXiv:2610.17826v1.
- **Unformalized steps:** As itemized in Section 4.3, Theorems 4(a) (exact ceiling and $N \ge 3$ non-universality), 4(b), and 5 are formalized end-to-end in Lean 4, whereas `Theorem1Core.lean` and `Theorem3Identities.lean` formalize the reduced block matrices and algebraic/trigonometric identities. The differential and matrix reductions from $d\Psi_{N+1}^{(D)}$ and $W \in S_{F_N, 4}$, boundary cases of Lemmas 3.3–3.4, diagonality of $F_3 C F_3^\dagger$, the asymptotic $8/\pi^2$ limit remark in Theorem 4(a), and the analytic/algebraic-geometric steps (Chevalley's theorem, real inverse function theorem, $\mathbb{T}^{N(N+1)}$ lift, Idel–Wolf Theorem 2, and 1D IVT gluing) are proved on paper and checked on finite cases by the Python verifiers.
- **Non-constructive dependence in Theorem 3(b):** Theorem 3(b) invokes Theorem 2 of Idel and Wolf (2015, arXiv:1408.5728v3), which relies on Clifford torus non-displaceability (Biran, Entov, and Polterovich 2004, doi:10.1142/s0219199704001525, as quoted in arXiv:1408.5728v3, Theorem 1) and is non-constructive. Given $1 \oplus W_2$, the rest of Theorem 3(b) is explicit up to 1D bracketed root finding.
- **Generic vs. everywhere in Theorem 1:** Theorem 1 proves Zariski-open dense (full Lebesgue measure) reachability in $\mathrm{GL}_N(\mathbb{C})$ at depth $N + 1$, not surjectivity onto all of $\mathrm{GL}_N(\mathbb{C})$.
- **Open problems:** Exact determination of $L_{\min}(4, F_4) \in \{6, 7\}$, proving or disproving $L_{\min}(5, F_5) \ge 7$, determining $L_{\min}(N, F_N)$ for $N \ge 4$, and proving $d_{\mathrm{state}}(N, F_N) = 3$ for $N \ge 5$.
- **Third-party provenance:** All Lean files in `lean/` and verifier scripts in `verify/` are original works of the author built on Mathlib4 (Apache-2.0) and Python/SymPy (BSD).

---

# 7. AI Disclosure

Text and code were produced with substantial help from AI systems; the author directed the work.

---

# References

1. M. Schmid, R. Steinwandt, J. Müller-Quade, M. Rötteler, and T. Beth, *Decomposing a matrix into circulant and diagonal factors*, Linear Algebra and its Applications 306 (2000), 131–143, doi:10.1016/s0024-3795(99)00250-5.
2. P. Biran, M. Entov, and L. Polterovich, *Calabi quasimorphisms for the symplectic ball*, Communications in Contemporary Mathematics 06 (2004), 793–802, doi:10.1142/s0219199704001525.
3. M. Huhtanen and A. Perämäki, *Factoring Matrices into the Product of Circulant and Diagonal Matrices*, Journal of Fourier Analysis and Applications 21 (2015), 1018–1033, doi:10.1007/s00041-015-9395-0.
4. M. Idel and M. M. Wolf, *Sinkhorn normal form for unitary matrices*, Linear Algebra and its Applications 471 (2015), 76–84, doi:10.1016/j.laa.2014.12.031, arXiv:1408.5728v3.
5. M. Y. Saygin, I. V. Kondratyev, I. V. Dyakonov, S. A. Mironov, S. S. Straupe, and S. P. Kulik, *Robust Architecture for Programmable Universal Unitaries*, Physical Review Letters 124 (2020), 010501, doi:10.1103/PhysRevLett.124.010501.
6. V. J. López Pastor, J. S. Lundeen, and F. Marquardt, *Arbitrary optical wave evolution with Fourier transforms and phase masks*, Optics Express 29 (2021), 38441, doi:10.1364/OE.432787, arXiv:1912.04721v1.
7. M. Markowitz, K. Zelaya, and M.-A. Miri, *Learning arbitrary complex matrices by interlacing amplitude and phase masks with fixed unitary operations*, Physical Review A 110 (2024), 033501, doi:10.1103/PhysRevA.110.033501, arXiv:2312.05648v1.
8. L. Pereira, A. Rojas, G. Lima, A. Delgado, G. Cañas, and A. Cabello, *Minimum optical depth multiport interferometers for approximating arbitrary unitary operations and pure states*, Physical Review A 111 (2025), 062603, doi:10.1103/PhysRevA.111.062603, arXiv:2002.01371v5.
9. V. Girouard and N. Quesada, *Near-optimal decomposition of unitary matrices using phase masks and the discrete Fourier transform*, Journal of the Optical Society of America B 43 (2025), A66, doi:10.1364/JOSAB.577579, arXiv:2508.20010v2.
10. J. Álvarez-Vizoso and D. Barral, *Universality of Layered Programmable Decompositions by Fourier Absorption*, arXiv:2510.19397v3 (2025/2026).
11. X. Ding, L. Chen, S. Liao, and Z. Wang, *Parameter-Efficient Fine-Tuning with Circulant and Diagonal Vectors*, arXiv:2505.00580v2 (2025).
12. X. Feng and S. Liao, *CDFlow: Building Invertible Layers with Circulant and Diagonal Matrices*, arXiv:2510.25323v4 (2025/2026).
13. M. Garbaravičius and M. M. Wolf, *How many switches does two-Hamiltonian universality require?*, arXiv:2610.17826v1 (2026).
