---
title: "The Exact 5-Dimensional HKZ Orthogonality Defect $D_5 = 328125/32768$ (Computer-Assisted)"
author: "Aditya Reddy Pullagurla (decomposition.ai)"
date: "2026-12-04 · Preprint, not peer reviewed"
---

# Abstract

Under the squared orthogonality-defect convention $\Delta(B) = \prod_{i=1}^n \|\mathbf{b}_i\|^2 / \det(\Lambda(B))^2$ and $D_n = \sup\{\Delta(B) : B \text{ is } n\text{-dimensional HKZ-reduced}\}$, prior published bounds in dimension $5$ were $\gamma_5^5 = 8 \le D_5 \le 78175/5184 \le 15.080055$ (Porter–Dable-Heath–Ling, *Res. Number Theory* 10:65, 2024, Theorem 3; exhaustive enumeration of the classical dual root lattice $D_5^*$ gives $625/64 = 9.765625$). We prove the exact global equality
$$D_5 = \frac{328125}{32768} = 10.013580322265625 \qquad \left(\sqrt{D_5} = \frac{125\sqrt{42}}{256} \approx 3.164424\right),$$
together with global uniqueness of the maximizing $5$-dimensional lattice up to similarity: in normalized subdiagonal sign gauge ($d_1 = 1$, $\mu_{i,i-1} \in [-1/2, 0]$), equality holds if and only if the basis is one of $8$ unimodular shear copies of an explicit rational basis $B_5^*$ combining Zhixing Li's $4$-dimensional maximizing prefix (`arXiv:2608.22943v2`, Theorem 1.2) with a $3$-dimensional $A_3$ suffix via an interior Gram–Schmidt entry $\mu_{5,4} = -1/3$.

The lower bound $D_5 \ge 328125/32768$ is formally verified in Lean 4 (`v4.34.1`, `HKZ5.exists_hkz_basis_5d_literal`, zero `sorry`, zero `native_decide`, standard axioms only) and by two independent zero-float exact rational verifiers (Python and C++20). The matching global upper bound and uniqueness proof follow the compactification, rational interval covering, and sharp-vertex local-maximality framework of Li (`arXiv:2608.22943v2`, Lemmas 4.1–4.4), combined with exact $13$-variable $d_5$-elimination, a $|z_5| \ge 2$ dominance lemma, multilinear Secant-Jacobian KKT local-maximality theorems covering a $9$-dimensional full-$\boldsymbol{\mu}_5$ absorption box and three wide $13$-dimensional landing boxes across all $(\mu_{5,1}, \mu_{5,2}) \in [-1/2, 1/2]^2$, and a self-contained zero-search binary proof-tree certificate (`EXACT_D5_CERT_V1`, `15,586,392` binary bytes / `14.86 MiB`, `4,776,505` encoded nodes, `2,383,620` leaves, `0` unresolved). Every non-local leaf and all three unbounded tails certify $\Delta(B_5) < 328125/32768$ strictly, without relying on completeness of Novikova's finite HKZ systems. The complete certificate and all local-maximality proofs are independently verified by two clean-room zero-float verifiers (C++20 full replay under `-O3` and ASan/UBSan at independent $2^{44}$ outward-rounded dyadic precision with exact `__int128`/`U256`, and pure Python `fractions.Fraction`), rejecting 14/14 clean-room tamper mutations.

Substituting $D_5 = 328125/32768$ into the prefix-suffix recursion of Porter–Dable-Heath–Ling (2024, Theorem 3) and Lagarias–Lenstra–Schnorr (1990) sharpens the upper bound for every $n \ge 6$ to $D_n \le \frac{328125}{32768}\gamma_{n-5}^{n-5}\prod_{i=6}^n (\frac{i}{4} + \frac{97}{48})$, yielding $D_6 \le 18484375/524288 \le 35.256148$, $D_7 \le 3345671875/18874368 \le 177.260075$, and $D_8 \le 645714671875/603979776 \le 1069.099824$. In dimensions $n \ge 6$, generalizing Li's coupled-block construction (`arXiv:2608.22943v2`, Proposition 3.3), we establish a prefix-suffix coupling theorem, dual-verified exact lower bounds $D_6 \ge 7551193/262144 \ge 28.805515$, $D_7 \ge 339803685/3670016 \ge 92.589156$, and $D_8 \ge 84611117565/244056064 \ge 346.687216$ (each exceeding $\gamma_n^n$), and an explicit family verified HKZ-reduced for $4 \le n \le 11$ with an exact failure proof for every $n \ge 12$. This manuscript is a preprint and has not been peer reviewed.

---

## 1. Summary, Main Results, and External Dependencies

Let $B = (\mathbf{b}_1, \ldots, \mathbf{b}_n)$ be an ordered basis of a full-rank Euclidean lattice $\Lambda = \Lambda(B) \subset \mathbb{R}^n$, with Gram–Schmidt orthogonalization $\mathbf{b}_i = \mathbf{b}_i^* + \sum_{j=1}^{i-1} \mu_{i,j} \mathbf{b}_j^*$, squared Gram–Schmidt norms $d_i = \|\mathbf{b}_i^*\|^2 > 0$, and orthogonal projections $\pi_i$ onto $\operatorname{span}_{\mathbb{R}}(\mathbf{b}_1, \ldots, \mathbf{b}_{i-1})^\perp$. Following Zhixing Li (`arXiv:2608.22943v2`, Section 1, Eqs. (1.1)–(1.2), and Section 2, Definition 2.1, p. 3), $B$ is *Hermite–Korkine–Zolotarev reduced* (*HKZ-reduced*) if:
1. $|\mu_{i,j}| \le 1/2$ for all $1 \le j < i \le n$ (closed interval), and
2. $\|\mathbf{b}_i^*\| = \lambda_1(\pi_i(\Lambda(B)))$ for all $1 \le i \le n$.

We adopt the squared orthogonality-defect and squared Hermite-constant conventions of Li (`arXiv:2608.22943v2`, Eqs. (1.1)–(1.2)) and Porter–Dable-Heath–Ling (*Res. Number Theory* 10:65, 2024, doi:10.1007/s40993-024-00554-1) as follows:
$$\Delta(B) := \frac{\prod_{i=1}^n \|\mathbf{b}_i\|^2}{\det(\Lambda(B))^2} = \prod_{i=1}^n \frac{\|\mathbf{b}_i\|^2}{d_i}, \qquad D_n := \sup\{\Delta(B) : B \text{ is } n\text{-dimensional HKZ-reduced}\}, \qquad \gamma_n := \sup_{\dim \Lambda = n} \frac{\lambda_1(\Lambda)^2}{\det(\Lambda)^{2/n}}.$$
Unsquared defects $\sqrt{\Delta(B)} = \prod_{i=1}^n \|\mathbf{b}_i\| / \det(\Lambda(B))$ are reported alongside squared values throughout. All decimal upper bounds are rounded upward (ceiling) and all decimal lower bounds are rounded downward (floor) unless marked as exact or approximate (`\approx`).

### 1.1 Main Theorem and Summary of Results

**Theorem 1 (Exact 5-Dimensional HKZ Orthogonality Defect and Global Uniqueness).** *The supremum of the squared orthogonality defect over all $5$-dimensional HKZ-reduced lattice bases is attained and equals*
$$D_5 = \frac{328125}{32768} = \frac{3 \cdot 5^6 \cdot 7}{2^{15}} = 10.013580322265625 \qquad \left(\sqrt{D_5} = \frac{125\sqrt{42}}{256} \in [3.1644241691,\, 3.1644241692]\right).$$
*Moreover, after normalizing $d_1 = 1$ by uniform scaling, aligning the Gram–Schmidt frame by an orthogonal transformation in $O(5)$, and placing the subdiagonal entries in the sign-flip gauge $\mu_{2,1}, \mu_{3,2}, \mu_{4,3}, \mu_{5,4} \in [-1/2, 0]$ via $\mathbf{b}_i \mapsto \pm \mathbf{b}_i$, equality $\Delta(B_5) = 328125/32768$ holds if and only if $B_5$ is one of the $8$ unimodular shear copies $p^*(\eta_3, \eta_4, \eta_5)$ ($\eta_3, \eta_4, \eta_5 \in \{-1, +1\}$) defined in Section 4.1. In particular, the maximizing $5$-dimensional lattice $\Lambda^* = \Lambda(B_5^*)$ is unique up to similarity (uniform positive scaling and orthogonal transformation), and every maximizing HKZ-reduced basis of $\Lambda^*$ lies in the similarity, basis-sign-flip, and unimodular $\mathbf{b}_1$-shear orbit of $B_5^*$.*

| Result | Exact Statement (Squared $\Delta$) | Unsquared $\sqrt{\Delta}$ | Strongest Prior Baseline & Absolute Difference | Verification Status |
|---|---|---|---|---|
| **Theorem 1** (Main Theorem; Sections 4–6) | $D_5 = \dfrac{328125}{32768} = 10.013580322265625$, unique maximizing lattice up to similarity ($8$ gauge-reduced copies) | $\dfrac{125\sqrt{42}}{256} \approx 3.164424$ | vs. prior LB $\gamma_5^5 = 8$: $+\dfrac{65981}{32768} \approx +2.013580$<br>vs. $D_5^* = \dfrac{625}{64} = 9.765625$: $+\dfrac{8125}{32768} \approx +0.247955$<br>vs. prior UB $\dfrac{78175}{5184}$ (Porter–Dable-Heath–Ling 2024, Thm. 3): $-\dfrac{13447475}{2654208} \approx -5.066474$ | **Lower bound:** Lean 4 (`v4.34.1`, 0 `sorry`, 0 `native_decide`, standard axioms) + dual zero-float Python/C++20.<br>**Upper bound & uniqueness:** Dual clean-room zero-float verified (`EXACT_D5_CERT_V1`, 2,383,620 leaves, 0 unresolved + pure-`Fraction` local boxes, 14/14 clean-room tamper rejections). |
| **Theorem 2** (Section 4) | $D_5 \ge \dfrac{328125}{32768}$, attained by explicit $B_5^*$ with $G_{\text{int}}$, $\det G_{\text{int}} = 159{,}252{,}480$ | $\ge 3.164424$ | vs. 5D all-half max $\dfrac{10351187}{1048576}$: $+\dfrac{148813}{1048576} \approx +0.141919$ | **Lean 4 verified** (`HKZ5.exists_hkz_basis_5d_literal`) **and dual-verified** in zero-float Python + C++20 |
| **Theorem 3** (Section 5.3) | Multilinear Secant-Jacobian 4D/5D local strict maximality, 3-way 13D-to-14D landing (`B13_WideD`, `B13_WideC`, `B13_Isotropic_1_20`), 9D full-$\boldsymbol{\mu}_5$ absorption (`B9_abs`), and 32 sign-corner uniqueness | — | Supersedes narrow $\ell_\infty$ $\varepsilon_0 = 1/2048$ KKT certificate (`theory/prove_5d_lemma44_local.py`) | **Dual zero-float pure-`Fraction` verified** (`exact_d5_theory/certify_wide_local_box.py` + independent clean-room `exact_d5_verify/verify_rules_and_local_py.py`; 6/6 + 6/6 tampers rejected) |
| **Theorem 4** (Section 6) | Global upper bound $D_5 \le \dfrac{328125}{32768}$ with strict $<$ on all $3$ analytic tails and all $2{,}382{,}753$ non-local leaves | $\le 3.164425$ | Closes earlier 9D-only intermediate UB $\dfrac{209}{20} = 10.45$ by $-\dfrac{71503}{163840} \approx -0.436420$ | **Dual zero-float verified** (`prove_d5_exact.cpp` $2^{30}$ self-replay + clean-room `verify_cert_cleanroom.cpp` $2^{44}$ `-O3`/ASan+UBSan full replay + clean-room Python `Fraction` 4,731-leaf stratified replay) |
| **Corollary 1** (Section 7.1) | $D_n \le \dfrac{328125}{32768}\gamma_{n-5}^{n-5}\displaystyle\prod_{i=6}^n\!\left(\frac{i}{4}+\frac{97}{48}\right)$ ($n \ge 6$):<br>$D_6 \le \dfrac{18484375}{524288} \le 35.256148$<br>$D_7 \le \dfrac{3345671875}{18874368} \le 177.260075$<br>$D_8 \le \dfrac{645714671875}{603979776} \le 1069.099824$ | $D_6^{1/2} \le 5.937689$<br>$D_7^{1/2} \le 13.313906$<br>$D_8^{1/2} \le 32.697092$ | vs. Porter–Dable-Heath–Ling (2024, Thm. 3):<br>$n=6$: $-26.006572$ (from $61.262720$)<br>$n=7$: $-185.211016$ (from $362.471090$)<br>$n=8$: $-1256.756337$ (from $2325.856161$)<br>vs. $D_4$-cascade: $-12.425802$, $-56.679492$, $-578.224620$ | **Pure-paper proof** from Theorem 1 + Porter–Dable-Heath–Ling (2024, Thm. 3) + Lagarias–Lenstra–Schnorr (1990, Thms. 2.1, 2.3); exact rational arithmetic checked in Python `Fraction` |
| **Theorem 5** (Section 7.2) | Prefix-suffix coupling $P_r \ltimes S_s$ is HKZ-reduced with exact product formula for $\Delta(P_r \ltimes S_s)$ | — | Generalizes Li (`arXiv:2608.22943v2`, Prop. 3.3); yields $A_1 \ltimes D_4 = D_5^*$, $A_1 \ltimes E_6 = 15625/192$, $A_1 \ltimes E_7 = 78125/256$ | **Pure-paper proof**; concrete instances dual-verified in zero-float Python + C++20 |
| **Computational Result 1** (Section 7.3–7.4) | $D_6 \ge \dfrac{7551193}{262144} \ge 28.805515$<br>$D_7 \ge \dfrac{339803685}{3670016} \ge 92.589156$<br>$D_8 \ge \dfrac{84611117565}{244056064} \ge 346.687216$<br>Finite Family A ($4 \le n \le 11$): $\dfrac{21}{16(n-1)}\!\left(\dfrac{25}{8}\right)^{n-2}$ (fails HKZ for every $n \ge 12$) | $\ge 5.367076$ ($n=6$)<br>$\ge 9.622325$ ($n=7$)<br>$\ge 18.619538$ ($n=8$) | vs. $\gamma_6^6 = \dfrac{64}{3}$: $+\dfrac{5876363}{786432} \approx +7.472182$<br>vs. $\gamma_7^7 = 64$: $+\dfrac{104922661}{3670016} \approx +28.589156$<br>vs. $\gamma_8^8 = 256$: $+\dfrac{22132765181}{244056064} \approx +90.687217$ | **Dual-verified** (12/12 witnesses in `theory/family_d6_d8_witnesses.json` + 8/8 valid and $n=12$ failure in `theory/family_a_n4_to_n12.json` via zero-float Python + C++20) |

### 1.2 Explicit External Theorem Dependencies

To make the logical footprint of the computer-assisted proof transparent, we list every external theorem used in this paper and where it enters:

1. **Dependencies of Theorem 1 ($D_5 = 328125/32768$ and global uniqueness):**
   - **Lower bound (Theorem 2):** Zero external theorem dependencies beyond HKZ Definition 2.1 (`lean/HKZ5/` is self-contained over Mathlib).
   - **Lower-dimensional exact orthogonality defects $D_2 = 4/3$ and $D_3 = 25/12$:** Porter–Dable-Heath–Ling (*Res. Number Theory* 10:65, 2024, doi:10.1007/s40993-024-00554-1, Theorem 2, p. 3; preprint `arXiv:2208.11092v1`, Theorem 2; also cited in Li `arXiv:2608.22943v2`, Section 1, p. 3). Used in Stage 0 Tails 2–3 and in $\overline{\Psi}$ Branch 2 (`0x11`, `0x12`, `0x14`, `0x16`).
   - **Exact 4-dimensional orthogonality defect $D_4 = 4375/1024$:** Zhixing Li (`arXiv:2608.22943v2`, Theorem 1.2, Eq. (1.9), p. 3). Used globally in the $\overline{\Delta}_4$ cap and in $\overline{\Psi}$ Branch 3 (`0x11`, `0x12`, `0x13`, `0x14`, `0x16`, `0x17`). *(Inside the local absorption boxes of Theorem 3, Gate A independently proves $\Delta(B_4) \le 4375/1024$ locally via the 4D Secant-Jacobian identity.)*
   - **Classical low-dimensional KZ inequalities** ($d_{i+1} \ge \frac{3}{4} d_i$, $d_{i+2} \ge \frac{2}{3} d_i$, $d_{i+3} \ge \frac{1}{2} d_i$; Korkine–Zolotareff 1873 `[unread]`, as cited in Li `arXiv:2608.22943v2`, Eq. (4.1), p. 10): self-contained consequences of HKZ Definition 2.1 (see Lemma 3 for the 3D inequality $d_{i+2} \ge \frac{2}{3} d_i$ and chaining $\frac{3}{4} \cdot \frac{2}{3} = \frac{1}{2}$).
   - **Zero dependence on Novikova completeness:** Every projected-SVP inequality used in `0x10` (`HKZ4_CONSTRAINTS[0..20]`, listed in Li `arXiv:2608.22943v2`, Eq. (4.2)), `0x13`–`0x17`, and Theorem 3 is an explicit nonzero integer vector $\mathbf{z}$ applied strictly in the *necessary* direction $Q_k(\mathbf{z}) \ge d_k$ of HKZ Definition 2.1.
2. **Additional dependencies of Corollary 1 ($n \ge 6$ upper-bound cascade):**
   - **Prefix-suffix recursion and successive-minima bounds:** Porter–Dable-Heath–Ling (2024, Theorem 3, p. 10; preprint `arXiv:2208.11092v1`, Theorem 3) and Lagarias–Lenstra–Schnorr (*Combinatorica* 10(4), 1990, doi:10.1007/BF02128669, Theorem 2.1, p. 336, and proof of Theorem 2.3, p. 340, via Minkowski's second theorem).
   - **Exact Hermite constants $\gamma_k^k$ for $k \le 8$** ($\gamma_1^1 = 1$, $\gamma_2^2 = 4/3$, $\gamma_3^3 = 2$, $\gamma_4^4 = 4$, $\gamma_5^5 = 8$, $\gamma_6^6 = 64/3$, $\gamma_7^7 = 64$, $\gamma_8^8 = 256$; as cited in Wen–Chang `arXiv:1702.08152v2`, Tables I–II, and Conway–Sloane 1999 `[unread]`).
3. **Method credit for Theorem 5 ($P_r \ltimes S_s$ lower-bound coupling):** Generalizes Li (`arXiv:2608.22943v2`, Proposition 3.3, pp. 5–6); its proof is self-contained from Definition 2.1.

---

## 2. Literature Review and 5D Baseline Table

### 2.1 Dated Prior-Work Search (2026-12-03)

On `2026-12-03` (UTC), we searched four indexes for prior bounds on $D_5$ and any work citing or post-dating Li (`arXiv:2608.22943v2`):
- **arXiv API (`export.arxiv.org`):** Queried `id_list=2608.22943`, `"orthogonality defect"` / `"orthogonality defects"` combined with `HKZ` / `"Korkine-Zolotarev"` / `"Korkin-Zolotarev"` / `"KZ-reduced"`, `"4375/1024"`, and `au:"Zhixing Li"`. Six papers on arXiv address HKZ/KZ orthogonality defects: Li (`arXiv:2608.22943v2`), Porter (`arXiv:2304.12135v2`), Porter–Dable-Heath–Ling (`arXiv:2208.11092v1`), Wen–Chang (`arXiv:2204.08021v1`, `arXiv:1702.08152v2`), and Wen–Chang–Weng (`arXiv:1904.09395v1`). Li's subsequent preprint `arXiv:2611.30885v1` (2026-11-23, abstract read) determines the Rankin number $\gamma_{5,2} = 16^{1/5}$ and does not treat $D_5$.
- **OpenAlex API (`api.openalex.org`):** Queried keyword searches and `cites:` citation graphs (2025–2026) for Li (`W7204176031`, 0 citers), Lagarias–Lenstra–Schnorr (1990, 22 citers), Schnorr (1987, 68 citers; 1994, 3 citers), Porter–Dable-Heath–Ling (2024, 3 citers), Wen–Chang (2019, 6 citers; 2022, 3 citers), Hanrot–Stehlé (2008, 5 citers), and Kim–Venkatesh (2018, 3 citers). No post-August-2026 work treats $D_5$.
- **Zenodo API (`zenodo.org/api/records`):** Queried `"orthogonality defect"`, `"orthogonality defects"`, `"HKZ-reduced"`, `"Hermite-Korkine-Zolotarev"`, `"Korkine-Zolotarev"`, `"Korkin-Zolotarev"`, `"4375/1024"`, and `"2608.22943"`. Zero deposits treat $D_5$ or cite Li (`arXiv:2608.22943v2`).
- **Web search:** Queried `"2608.22943"`, `"Orthogonality Defects of HKZ-Reduced Bases"`, and `"orthogonality defect"` with `HKZ` / `D_4` / `D_5`. All 2026 hits referred to Li (`arXiv:2608.22943`).

We found no earlier proof determining $D_5$ or tightening the lower or upper bounds on $D_5$ beyond $\gamma_5^5 = 8$ and Porter–Dable-Heath–Ling (2024, Theorem 3) (searched arXiv, OpenAlex, Zenodo, and the web on 2026-12-03); this is not a claim of priority.

### 2.2 Primary-Source Audit of Prior Literature

Every theorem, lemma, and equation number below was read directly in the primary PDF or LaTeX source. Classical or paywalled works not read directly are marked `[unread]` and cited only via read primary sources.

| Reference | Read Status | Verified Results and Exact Locations | Implied Bound at $n = 5$ (Squared $\Delta$) |
|---|---|---|---|
| **Zhixing Li (2026)**, `arXiv:2608.22943v2` (v1 2026-08-24, v2 2026-10-12) | Read in full (PDF + LaTeX) | **Thm. 1.1 (Eq. (1.8), p. 2):** $\log D_n = 2n\log n - n\log\log n + O(n)$. **Thm. 1.2 (Eq. (1.9), p. 3):** $D_4 = 4375/1024$ (unique lattice up to similarity), proved via Lemmas 4.1–4.4 and Appendix A (338,564 `Fraction` boxes). **Lemma 3.1 (Eq. (3.2), p. 4):** all-half unit-GSO block $A_r$ with $\Delta(A_r) = (r+3)!/(6 \cdot 4^r)$. **Prop. 3.3–3.4 (Eqs. (3.5)–(3.6), pp. 5–6):** coupled basis $B_{r,s}$ giving $D_n \ge F_n(r)$. **Prop. 3.7 (Eq. (3.9), p. 8):** $\log D_n \le 2n\log n - n\log\log n - n\log 4 + 4\log n$ ($n \ge 2$). Gives no explicit numerical bound for $D_5$; Remark 4.5 (p. 14) notes Novikova's finite HKZ systems through $n \le 8$ (unread primary source, as cited in Li). | Lower: $\Delta(A_5) = F_5(4) = \dfrac{105}{16} = 6.5625$<br>Upper (Prop. 3.7): $\approx 551961.73$ |
| **Porter–Dable-Heath–Ling (2024)**, *Res. Number Theory* 10:65, doi:10.1007/s40993-024-00554-1 (preprint `arXiv:2208.11092v1`) | Read both published PDF and preprint LaTeX | **Thm. 2 (p. 3; preprint `arXiv:2208.11092v1`, Thm. 2):** $D_1 = 1$, $D_2 = 4/3$, $D_3 = 25/12$. **Thm. 3 (p. 3, proved p. 10; preprint `arXiv:2208.11092v1`, Thm. 3):** $D_n \le \frac{25}{12}\gamma_{n-3}^{n-3}\prod_{i=4}^n (\frac{i}{4} + \frac{29}{24})$ for $n \ge 4$. Published §4 (p. 11) conjectured $D_4 = \gamma_4^4 = 4$ (preprint §4 conjectured $D_n = \gamma_n^n$ for $n \ge 4$); both are refuted by Li (`arXiv:2608.22943v2`, Thm. 1.2). | **Tightest prior upper bound:**<br>$\dfrac{25}{12}\cdot\dfrac{4}{3}\cdot\dfrac{53}{24}\cdot\dfrac{59}{24} = \dfrac{78175}{5184} \le 15.080055$<br>(unsquared $\le 3.883305$) |
| **Lagarias–Lenstra–Schnorr (1990)**, *Combinatorica* 10(4), 333–348, doi:10.1007/BF02128669 | Read in full (OA PDF) | **Thm. 2.1 (p. 336):** $\frac{4}{i+3}\lambda_i(\Lambda)^2 \le \|\mathbf{b}_i\|^2 \le \frac{i+3}{4}\lambda_i(\Lambda)^2$. **Thm. 2.3 (p. 336, proved p. 340):** $\Delta(B) \le \gamma_n^n \prod_{i=1}^n \frac{i+3}{4}$ (stated in squared form; prose calls $\sqrt{\Delta(B)}$ the orthogonality defect). | Upper: $8 \cdot \dfrac{105}{16} = \dfrac{105}{2} = 52.5$<br>(unsquared $\le 7.245689$) |
| **Wen–Chang (2019)**, *IEEE Trans. Inf. Theory* 65(3), 1921–1935, doi:10.1109/TIT.2018.2868945, `arXiv:1702.08152v2` | Read (`v2` LaTeX) | **Thm. 4 (`t:KZod`):** instantiates Lagarias–Lenstra–Schnorr (1990, Thm. 2.3) with exact $\gamma_n$ for $n \le 8$ and $\gamma_n \le \frac{n}{8} + \frac{6}{5}$ for $n \ge 9$ (sharpened for $n \ge 109$ in Wen–Chang 2022, doi:10.1007/s10623-022-01048-w, `arXiv:2204.08021v1`). Uses unsquared convention $\xi(B) = \sqrt{\Delta(B)}$. | Upper: $\dfrac{105}{2} = 52.5$ (exact $\gamma_5$); $\approx 132.8568$ with linear $\gamma_n$ bound |
| **Hanrot–Stehlé (2008)**, `arXiv:0801.3331v2` | Read (`v2` LaTeX) | **Thm. 1, Thm. 4–5:** worst-case HKZ GSO profiles and Schnorr constants $\alpha_k, \beta_k$. Used by Li (`arXiv:2608.22943v2`, Lemma 3.2) for asymptotic lower bounds. | Asymptotic only |
| **Nguyen–Stehlé (2009)**, *ACM Trans. Algorithms* 5(4), Art. 46, doi:10.1145/1597036.1597050 | Read (HAL PDF) | Unsquared $\delta^\perp(B) = \sqrt{\Delta(B)}$ (§2.1); **Lemma 2.2.3 (§2.2, p. 7):** HKZ and Minkowski reduction diverge starting at $n = 3$. No low-dimensional $D_5$ bound. | — |
| **Kim–Venkatesh (2018)**, *IMRN* 2018(20), 6442–6480, doi:10.1093/imrn/rnx074, `arXiv:1608.00767v1` | Read (`v1` LaTeX) | **Thm. 1.1:** counts **Siegel-reduced** bases of random covolume-1 lattices; contains zero results on HKZ reduction or $D_n$. | — |
| **Porter (2023)**, `arXiv:2304.12135v2`; **Lyu–Ling (2017)**, doi:10.1109/TSP.2017.2708020, `arXiv:1703.03303v4`; **Regavim (2021)**, `arXiv:2106.03183v2` | Read (arXiv LaTeX) | Porter (2023) studies *strongly reduced* bases (not HKZ); Lyu–Ling (2017) studies *boosted KZ* (Voronoi reduction); Regavim (2021) compares Minkowski and KZ vector lengths relative to $\lambda_k$. | Distinct reduction notions |
| **Korkine–Zolotareff (1873)**, doi:10.1007/BF01442795; **Hermite (1850)**, doi:10.1515/crll.1850.40.261; **Schnorr (1987)**, doi:10.1016/0304-3975(87)90064-8; **Schnorr (1994)**, doi:10.1017/S0963548300001371; **Conway–Sloane (1999)**, doi:10.1007/978-1-4757-6568-7; **Martinet (2003)**, doi:10.1007/978-3-662-05167-2 | `[unread]` (cited via read primary sources above) | Classical KZ inequalities ($d_{i+1} \ge \frac{3}{4} d_i$, $d_{i+2} \ge \frac{2}{3} d_i$, $d_{i+3} \ge \frac{1}{2} d_i$, as cited in Li `arXiv:2608.22943v2`, Eq. (4.1), p. 10), exact $\gamma_n^n$ for $n \le 8$ (as cited in Wen–Chang `arXiv:1702.08152v2`, Tables I–II), and root lattice definitions. | $\gamma_5^5 = 8$ (lower bound via $\|\mathbf{b}_i\| \ge \lambda_1$) |

### 2.3 Exact 5-Dimensional Baseline Table

We exhaustively enumerated all HKZ-reduced flags and closed size-reduction sign choices ($|\mu_{i,j}| \le 1/2$) in exact rational arithmetic for $\mathbb{Z}^5, A_5^*, A_5, D_5$, and $D_5^*$ (`search/calibration_and_baselines.json`), evaluated all 64 symmetry-reduced all-half corners, and place Theorem 1 alongside our earlier intermediate 9D bounds and prior literature bounds:

| 5D Baseline / Bound | Normalized GSO $r = (d_1,\ldots,d_5)$ | Exact Squared $\Delta(B)$ | Decimal $\Delta(B)$ | Unsquared $\sqrt{\Delta(B)}$ | Notes & Structural Features |
|---|---|---|---:|---:|---|
| $\mathbb{Z}^5$ | $(1, 1, 1, 1, 1)$ | $1$ | $1$ | $1$ | Unique HKZ defect; orthonormal basis |
| $A_5^*$ (dual root lattice) | $(1, \frac{24}{25}, \frac{9}{10}, \frac{4}{5}, \frac{3}{5})$ | $3125/1296$ | $\approx 2.411265432099$ | $\approx 1.552825$ | Unique HKZ defect across 146 flag nodes |
| $A_5$ (root lattice) | $(1, \frac{3}{4}, \frac{2}{3}, \frac{5}{8}, \frac{3}{5})$ | $16/3$ | $\approx 5.333333333333$ | $\approx 2.309401$ | Unique HKZ defect across 65 flag nodes |
| Li Lemma 3.1 / Prop. 3.4 ($A_5$ block, $F_5(4)$) | $(1, 1, 1, 1, 1)$ | $105/16$ | $6.5625$ | $\approx 2.561738$ | All $\mu_{i,j} = -1/2$; strictly slack SVP (`min_ratio = 1.25`) |
| $D_5$ (root lattice, attains $\gamma_5^5$) | $(1, \frac{3}{4}, \frac{2}{3}, \frac{1}{2}, \frac{1}{2})$ | $8$ | $8$ | $\approx 2.828427$ | Unique HKZ defect across 109 flag nodes; attains $\gamma_5^5 = 8$ |
| $D_5^*$ (dual root lattice, maximal HKZ basis) | $(1, 1, \frac{3}{4}, \frac{2}{3}, \frac{1}{2})$ | $625/64$ | $9.765625$ | $3.125$ | Non-unique HKZ defects $\{5, \frac{25}{4}, \frac{125}{16}, \frac{625}{64}\}$ across 349 flag nodes; interior $\mu_{4,3} = \mu_{5,3} = -1/3$ |
| Li $D_4$ prepend lift / best 5D all-half corner | $(1, \frac{20}{21}, \frac{16}{21}, \frac{16}{21}, \frac{4}{7})$ | $10351187/1048576$ | $\approx 9.871661186218$ | $\approx 3.141920$ | Best across all 64 symmetry-reduced $|\mu_{i,j}| = 1/2$ corners (multiplicity 8/64); 10/10 boundary faces active |
| **Theorem 1 (Exact $D_5$, Li $D_4$ + $A_3$ tail)** | **$(1, \frac{4}{5}, \frac{4}{5}, \frac{3}{5}, \frac{8}{15})$** | **$D_5 = 328125/32768$** | **$10.013580322265625$** | **$\approx 3.164424$** | **9/10 active $|\mu_{i,j}| = 1/2$ faces + single interior $\mu_{5,4} = -1/3$; unique maximizing lattice; Lean 4 LB & dual exact UB verified** |
| Intermediate 9D-only $\Psi_9^+$ UB (single-checker) | — | $< 2089/200$ | $< 10.445$ | $< 3.231873$ | Earlier 9D-only C++20 `__int128` bound (now closed by Theorem 1) |
| Intermediate 9D-only $\Psi_9^+$ UB (dual-verified) | — | $< 209/20$ | $< 10.45$ | $< 3.232646$ | Earlier 9D-only dual-verified Python/C++20 bound (now closed by Theorem 1) |
| Analytic 5-line $D_4$-based UB (Section 7.1) | — | $\le 581875/49152$ | $\le 11.838278$ | $\le 3.440680$ | Pure-paper bound from Li Thm. 1.2 + KZ (now closed by Theorem 1) |
| Porter–Dable-Heath–Ling (2024, Thm. 3 UB) | — | $\le 78175/5184$ | $\le 15.080055$ | $\le 3.883305$ | Prior published upper bound |
| Lagarias–Lenstra–Schnorr (1990, Thm. 2.3 UB) | — | $\le 105/2$ | $\le 52.5$ | $\le 7.245689$ | Classical upper bound using $\gamma_5^5 = 8$ |

The $D_5^*$ enumeration exhibits two structural properties: (i) a single lattice can admit multiple HKZ-reduced bases with distinct orthogonality defects ($\{5, 25/4, 125/16, 625/64\}$ on $D_5^*$), and (ii) $D_5^*$ attains $625/64 = 9.765625 > 8$ using interior off-diagonal entries $\mu_{4,3} = \mu_{5,3} = -1/3$, confirming that 5D maximization occurs in the interior of $[-1/2, 1/2]^{10}$ rather than at a $\{\pm 1/2\}^{10}$ corner.

---

## 3. Calibration and 14-Dimensional Global Search

All numerical search results in this section are **floating-point computational observations (not part of the exact proof)**, used to discover candidate maximizers, catalog competing local maxima, and curate projected-SVP test vectors. They were generated by `search/hkz_global.cpp` (18-thread C++20 differential evolution, sign-flip basin-hopping, adaptive Nelder–Mead, and pattern search using a Fincke–Pohst projected-SVP evaluator at roughly 2.9 million 5D evaluations per second per thread) paired with an independent Python active-set cutting-plane SLSQP polisher (`search/polish_slsqp.py` + `search/libhkz.cpp`). Data files are `search/calibration_and_baselines.json`, `search/candidates_5d.json`, and `search/stress_and_6d.json`.

### 3.1 Blind Calibration Gate ($n = 2, 3, 4$)

Before searching 5D, the optimizer was run in blind uniform-start mode (`hkz_global --mode blind`, zero boundary bias, zero seeds) on $n = 2, 3, 4$ followed by cutting-plane SLSQP polishing (`search/calibration_and_baselines.json`):

| Dim $n$ | Exact $D_n$ | Blind Best $\Delta$ | Absolute Error | `min_ratio` | Outcome |
|---:|---|---:|---:|---:|---|
| 2 | $4/3$ (`1.333333333333333`) | `1.333333333333333` | `0.00e+00` | `1.000000000000000` | Exact recovery |
| 3 | $25/12$ (`2.083333333333333`) | `2.083333333333333` | `4.44e-16` | `0.9999999999999998` | Exact recovery (both sign corners) |
| 4 | $4375/1024$ (`4.272460937500000`) | `4.272460937500020` | `1.95e-14` | `0.999999999999993` | Exact recovery of all 4 Li corners (no trapping at $D_4 = 4$) |

### 3.2 Full 14D Global Search Budget and Adversarial Stress Checks

With $d_1 = 1$ fixed by scale invariance, a 5D HKZ basis is parameterized by 14 real variables $(r_2, r_3, r_4, r_5; \mu_{2,1}, \ldots, \mu_{5,4}) \in \mathbb{R}_{>0}^4 \times [-1/2, 1/2]^{10}$. Relative sign flips $\mathbf{b}_i \mapsto \pm \mathbf{b}_i$ fix $\mu_{2,1}, \mu_{3,2}, \mu_{4,3}, \mu_{5,4} \in [-1/2, 0]$, leaving $2^6 = 64$ sign orthants for $(\mu_{3,1}, \mu_{4,1}, \mu_{4,2}, \mu_{5,1}, \mu_{5,2}, \mu_{5,3})$.

A total of **161,232 optimization runs** were executed across 7 sweep families (`search/candidates_5d.json`):
1. `corners64_cpp`: 32,000 restarts + 256 DE islands across all 64 symmetry-reduced all-half corners.
2. `orthants64_cpp`: 19,200 restarts + 256 DE islands across all 64 free-$\mu$ sign orthants.
3. `blind_14d_cpp_two_seeds`: 16,000 restarts + 320 DE islands (uniform unconstrained 14D).
4. `partial_boundary_cpp`: 15,360 restarts across 3,840 partial-boundary faces (all 1-free, all 2-free, and 3,000 random $k$-free subsets).
5. `warm_basin_hop_cpp`: 7,440 restarts + 48 DE islands around 93 seeds ($D_5^*, D_5, A_5, A_5^*$, Li $D_4$ lifts, small-$r_3$ interior-$\mu$ seeds, and 45 random HKZ-reduced 5D bases).
6. `slsqp_adversarial_2stage`: 20,000 two-stage (40,000 total) direct cutting-plane SLSQP runs across all 64 interior orthants, 5 disjoint $r$-slices, and $A_3/A_4/D_4$ profiles.
7. `slsqp_wave2_multi_interior`: 15,000 two-stage (30,000 total) direct cutting-plane SLSQP runs forcing 2–5 interior $\mu_{i,j}$ entries, extreme KZ slices, and non-monotone $r$.

Targeted adversarial stress tests (`search/stress_and_6d.json`, 27.6 s) tested three structured non-Li families:
- **$D_4$-tail family** $r = (1, c, \frac{3}{4}c, \frac{2}{3}c, \frac{1}{2}c)$ across 40 grid points $c \in [0.70, 1.05] \times 48$ starts (constrained maximum $625/64 = 9.765625$ at $c = 1$; unfrozen runs converged to $328125/32768$).
- **$D_5^*$ and Rank #3 (kissing-14 twin) deformations:** 360 multi-scale + sign-flip runs each; maximum reached was $328125/32768$.
- **Mixed $A_2 \oplus A_2$ tail families:** 300 starts each for `A2(23)+A2(45)` (constrained max $9.765625$), `A2(12)+A2(34)` (constrained max $9.710211$), and `A2(12)+A2(45)` (constrained max $8.803633$); all unfrozen runs peaked at $328125/32768$.

Across all 64 symmetry-reduced all-half corners ($|\mu_{i,j}| = 1/2$), exactly 6 distinct defect levels emerged, topped by $10351187/1048576 \approx 9.871661186218$ (multiplicity 8/64). Across all 161,232 global runs (2,053 pooled SLSQP-polished candidates deduplicated into 32 distinct orbits by theta series and invariants), zero feasible candidates exceeded $328125/32768 = 10.013580322265625$.

### 3.3 Top-10 Distinct 5D Local Maxima and Exact Symbolic Classification

Every Top-10 orbit from `search/candidates_5d.json` was reconstructed symbolically and analyzed via exact KKT conditions (`theory/kkt_top10_summary.json`):

| Rank | Exact $\Delta(B)$ | Decimal $\Delta$ | Active $|\mu|=\frac{1}{2}$ | Exact Number Field & GSO Profile $(r_2, r_3, r_4, r_5)$ | Symbolic KKT Classification |
|---:|---|---:|---:|---|---|
| **1** | $\mathbf{328125/32768}$ | **$10.013580322265625$** | 9/10 ($\mu_{5,4}=-\frac{1}{3}$) | $\mathbb{Q}$: $(\frac{4}{5}, \frac{4}{5}, \frac{3}{5}, \frac{8}{15})$ — Li $D_4$ + $A_3$ tail (8 copies) | **Global maximum** (Theorem 1); strict sharp vertex ($\det J_{14} = -\frac{6}{5}$) |
| **2** | $10351187/1048576$ | $\approx 9.871661186218$ | 10/10 (all-half) | $\mathbb{Q}$: $(\frac{20}{21}, \frac{16}{21}, \frac{16}{21}, \frac{4}{7})$ — best all-half corner | Strict sharp vertex ($\det J_{14} = -2$, $\lambda_{\min} = \frac{3664}{85547}$) |
| **3** | $625/64$ | $9.765625$ | 8/10 ($\mu_{4,3}=\mu_{5,3}=-\frac{1}{3}$) | $\mathbb{Q}$: $(1, \frac{3}{4}, \frac{2}{3}, \frac{1}{2})$ — kissing-14 twin of $D_5^*$ (30 active constraints) | Strict first-order sharp cone (0 non-decreasing cone directions) |
| **4** | $625/64$ | $9.765625$ | 8/10 ($\mu_{4,3}=\mu_{5,3}=-\frac{1}{3}$) | $\mathbb{Q}$: $(1, \frac{3}{4}, \frac{2}{3}, \frac{1}{2})$ — classical $D_5^*$, kissing 10 (28 active constraints) | Strict first-order sharp cone (0 non-decreasing cone directions) |
| **5** | $\dfrac{928736045 + 210635550\sqrt{17}}{187419648}$ | $\approx 9.589222289864$ | 9/10 ($\mu_{4,3}=\frac{\sqrt{17}-5}{2}$) | **Irrational $\mathbb{Q}(\sqrt{17})$:** $r_2 = \frac{188-32\sqrt{17}}{59}$, $r_3 = \frac{12+8\sqrt{17}}{59}$, $r_4 = \frac{185-34\sqrt{17}}{59}$, $r_5 = \frac{555-102\sqrt{17}}{236}$ | Exact algebraic stationary point; $\mu_{4,3}$ root of $x^2+5x+2=0$; minimal polynomial of $\Delta$: $10939310014464 y^2 - 108416930949120 y + 33729662901775 = 0$ |
| **6–7** | $126875/13312$ | $\approx 9.530874399038$ | 10/10 (all-half) | $\mathbb{Q}$: $(\frac{4}{5}, \frac{4}{5}, \frac{3}{5}, \frac{13}{20})$ — all-half append to Li $D_4$ (2 orbits) | Strict sharp vertices ($\det J_{14} = -\frac{3}{2}$) |
| **8** | $4875/512$ | $9.521484375$ | 10/10 (all-half) | $\mathbb{Q}$: $(1, \frac{4}{5}, \frac{4}{5}, \frac{3}{5})$ — unit-scale prepend $A_1 \ltimes \text{Li } D_4$ | Strict sharp vertex ($\det J_{14} = 1$, $\lambda_{\min} = \frac{3}{26}$) |
| **9** | $9375/1024$ | $9.1552734375$ | 9/10 ($\mu_{5,4}=-\frac{1}{6}$) | $\mathbb{Q}$: $(\frac{4}{5}, \frac{4}{5}, \frac{3}{5}, \frac{7}{12})$ — Li $D_4$ + $r_5 = \frac{7}{12}$ | Strict sharp vertex ($\det J_{14} = -\frac{3}{2}$, $\lambda_{\min} = \frac{24}{175}$) |
| **10** | $147175/16384$ | $\approx 8.982849121094$ | 10/10 (all-half) | $\mathbb{Q}$: $(\frac{4}{5}, \frac{4}{5}, \frac{4}{5}, \frac{3}{5})$ | Strict sharp vertex ($\det J_{14} = 2$, $\lambda_{\min} = \frac{25}{174}$) |

Rank #5 shows that irrational algebraic local maxima occur in 5D HKZ defect maximization (and the 6D scout in `search/stress_and_6d.json` similarly located a Rank #3 candidate near $\mathbb{Q}(\sqrt{5})$), whereas the unique global maximizer in 5D is purely rational.

---

## 4. Exact 5D Witness ($D_5 \ge 328125/32768$) and Lean 4 Formalization

### 4.1 Theorem 2: Explicit 5D Witness, Geometry, and Integral Gram Matrix

**Theorem 2 (5D HKZ Lower Bound — Lean 4 and Dual Zero-Float Verified).** *There exists a $5$-dimensional HKZ-reduced basis $B_5^*$ in $\mathbb{R}^5$ with exact squared orthogonality defect*
$$\Delta(B_5^*) = \frac{328125}{32768} = 10.013580322265625, \qquad \text{hence} \qquad D_5 \ge \frac{328125}{32768} > \frac{625}{64} > 8 = \gamma_5^5.$$

**Geometric origin:** In dimension 4, Li (`arXiv:2608.22943v2`, Lemma 4.1 & Eq. (4.4)) proved that $D_4 = 4375/1024$ is attained at $(d_1, d_2, d_3, d_4) = (1, \frac{4}{5}, \frac{4}{5}, \frac{3}{5})$ with all 6 off-diagonal coefficients at $|\mu_{i,j}| = 1/2$, so that the 2D suffix $\pi_3(\Lambda)$ is isometric to $A_2$ ($d_4 = \frac{3}{4} d_3$). Appending a fifth basis vector $\mathbf{b}_5$ while holding $\mu_{5,4} = -1/2$ forces parity cancellations in $\Lambda_3$ and $\Lambda_1$ that cap $d_5 \ge 13/20$ (Ranks #6–#7, $\Delta = 126875/13312 \approx 9.530874$). Rotating the single subdiagonal entry $\mu_{5,4}$ inward from $-1/2$ to $-1/3$ extends the 2D $A_2$ suffix into a 3D $A_3$ (face-centered cubic) suffix with GSO ratio $d_3 : d_4 : d_5 = 1 : \frac{3}{4} : \frac{2}{3} = \frac{4}{5} : \frac{3}{5} : \frac{8}{15}$, reaching the 3D KZ floor $d_5 = \frac{2}{3} d_3 = \frac{8}{15}$ while maintaining $\|\mathbf{b}_5\|^2 = \frac{5}{4}$.

In the canonical all-minus gauge (`theory/witness_d5_exact.json`, `D5_exact_champion_328125_32768`):
- **Normalized GSO squared norms:**
  $$d^* = \left(1,\ \frac{4}{5},\ \frac{4}{5},\ \frac{3}{5},\ \frac{8}{15}\right) \qquad \left(\text{cleared integer } R = (15, 12, 12, 9, 8),\ D_r = 15\right).$$
- **Lower-triangular GSO coefficients $\mu_{i,j}$ ($1 \le j < i \le 5$):**
  $$\mu^* = \begin{pmatrix} 1 & 0 & 0 & 0 & 0 \\ -1/2 & 1 & 0 & 0 & 0 \\ -1/2 & -1/2 & 1 & 0 & 0 \\ -1/2 & -1/2 & -1/2 & 1 & 0 \\ -1/2 & -1/2 & -1/2 & -1/3 & 1 \end{pmatrix} \qquad \left(D_\mu = 6;\ U_{5,4} = -2,\text{ all other } U_{i,j} = -3\right).$$
- **Basis squared norms and defect:**
  $$\|\mathbf{b}_1\|^2 = 1, \quad \|\mathbf{b}_2\|^2 = \frac{21}{20}, \quad \|\mathbf{b}_3\|^2 = \|\mathbf{b}_4\|^2 = \|\mathbf{b}_5\|^2 = \frac{5}{4}, \qquad \prod_{i=1}^5 \|\mathbf{b}_i\|^2 = \frac{525}{256}, \quad \det G_{\text{norm}} = \prod_{i=1}^5 d_i^* = \frac{128}{625},$$
  $$\Delta(B_5^*) = \frac{525/256}{128/625} = \frac{4375}{1024} \cdot \frac{5/4}{8/15} = \frac{4375}{1024} \cdot \frac{75}{32} = \frac{328125}{32768} = \frac{3 \cdot 5^6 \cdot 7}{2^{15}} = 10.013580322265625.$$
- **Smallest integral Gram matrix** (scaling $d^*$ by $60$, so $60 d^* = (60, 48, 48, 36, 32)$, exact determinant $\det G_{\text{int}} = 60 \cdot 48 \cdot 48 \cdot 36 \cdot 32 = 159\,252\,480$):
  $$G_{\text{int}} = \begin{pmatrix} 60 & -30 & -30 & -30 & -30 \\ -30 & 63 & -9 & -9 & -9 \\ -30 & -9 & 75 & 3 & 3 \\ -30 & -9 & 3 & 75 & 27 \\ -30 & -9 & 3 & 27 & 75 \end{pmatrix}, \qquad \Delta(B_5^*) = \frac{60 \cdot 63 \cdot 75^3}{159\,252\,480} = \frac{328125}{32768}.$$
- **Lattice invariants and the 8 unimodular shear copies:** Hermite invariant $\lambda_1^{10}/\det^2 = 625/128 = 4.8828125 < 8 = \gamma_5^5$ (as in 4D, the maximizing lattice is not a densest sphere packing). Kissing number $= 10$ (5 minimal pairs). Since $\mathbf{b}_1^* = \mathbf{b}_1$, for every $\eta = (\eta_3, \eta_4, \eta_5) \in \{-1, +1\}^3$, the unimodular shear $\mathbf{b}'_i = \mathbf{b}_i + \frac{\eta_i + 1}{2}\mathbf{b}_1$ ($i \in \{3,4,5\}$) produces a gauge-reduced HKZ basis $p^*(\eta_3, \eta_4, \eta_5)$ of the exact same lattice $\Lambda(B_5^*)$ with $\mu_{i,1} = \eta_i/2$ and identical $d^*$, $\det G$, and $\Delta = 328125/32768$.

Exact zero-float enumeration (`verify_py/VERIFICATION_LOG_PY.txt`, `verify_cpp/VERIFICATION_LOG_CPP.txt`) identifies all **12 nontrivial tight projected-SVP pairs** $Q_k(\mathbf{z}) = d_k^*$ at $p^*(-1,-1,-1)$ (excluding trivial basis vectors $\pm \mathbf{e}_1$ at each level):
- $k = 1$ ($d_1^* = 1$, 4 pairs): $\pm(1,1,0,0,1)$, $\pm(1,1,0,1,0)$, $\pm(1,1,1,0,0)$, $\pm(2,1,1,1,1)$;
- $k = 2$ ($d_2^* = 4/5$, 2 pairs): $\pm(1,1,0,1)$, $\pm(1,1,1,0)$;
- $k = 3$ ($d_3^* = 4/5$, 5 pairs): $\pm(0,0,1)$, $\pm(0,1,0)$, $\pm(1,0,1)$, $\pm(1,1,0)$, $\pm(1,1,1)$ ($\Lambda_3 \sim A_3$, kissing 12);
- $k = 4$ ($d_4^* = 3/5$, 1 pair): $\pm(0,1)$;
- $k = 5$ ($d_5^* = 8/15$, 0 nontrivial pairs; minimum nontrivial ratio $Q_5/d_5^* = 4$ at $\pm(2)$).

Together with the 9 active boundary faces $\mu_{i,j} = -1/2$ (every $(i,j)$ with $j < i$ except $(5,4)$), there are 21 active constraints at $p^*(-1,-1,-1)$.

### 4.2 Dual Clean-Room Exact Rational Witness Verification (Python and C++20)

Every witness JSON (`theory/witness_d5_exact.json`, `theory/controls_and_tampers.json`, `theory/family_d6_d8_witnesses.json`, `theory/family_a_n4_to_n12.json`) was independently verified by two clean-room exact-arithmetic implementations sharing zero code with each other or with `search/` and `theory/`:
1. **Python verifier (`verify_py/verify_hkz.py`, `sha256: 94f73b0f...`, log `verify_py/VERIFICATION_LOG_PY.txt`):** Uses Python 3.9.6 standard library only (`fractions.Fraction`, `math.isqrt`, `json`, `pathlib`, `sys`). An automated AST audit confirms zero float literals and zero `float`/`sqrt` calls. For each witness it verifies $d_m > 0$, $|\mu_{i,j}| \le 1/2$, exact Gram determinant $\det G = \prod d_m$, exact $\Delta(B) = (\prod G_{ii}) / \det G$, and exhaustive exact Fincke–Pohst integer enumeration over $Q_k(\mathbf{x}) \le d_k$ for $k = 1, \ldots, n$.
2. **C++20 verifier (`verify_cpp/verify_hkz.cpp`, `sha256: 6f138a4b...`, log `verify_cpp/VERIFICATION_LOG_CPP.txt`):** Compiled with `clang++ -std=c++20 -O3 -Wall -Wextra -Werror` and `-O1 -g -fsanitize=address,undefined` (Apple Clang 21.0.0; source audit confirms zero `float`/`double` occurrences). Implements custom arbitrary-precision base-$2^{32}$ `BigInt`, Knuth Algorithm D division, exact integer `isqrt`, `BigRat`, fraction-free Bareiss integer Gram determinants with Sylvester positivity checks, and 3-way $\Delta$ cross-checking. Enumerates levels $\pi_1, \ldots, \pi_{n-1}$ ($\pi_n$ is trivially $d_n x_n^2 \ge d_n$ for $x_n \ne 0$, accounting for the 1-node / 3-leaf offset relative to Python).

*(In addition, the clean-room verifier `exact_d5_verify/verify_rules_and_local_py.py` independently re-verified exact HKZ reduction and $\Delta = 328125/32768$ for all $8$ unimodular shear copies $p^*(\eta_3, \eta_4, \eta_5)$.)*

| Suite / Witness | Dim | Exact $\Delta(B)$ | Python Nodes / Leaves | C++20 Nodes / Leaves | Bareiss Det & 3-Way $\Delta$ | Violations | Strict Exit Code (Py / C++) |
|---|---:|---|---:|---:|---|---:|---:|
| `D2_exact` (positive control) | 2 | $4/3$ | 5 / 10 | 4 / 7 | Match (8-bit) | 0 | `0` / `0` |
| `D3_exact` (positive control) | 3 | $25/12$ | 16 / 15 | 15 / 12 | Match (12-bit) | 0 | `0` / `0` |
| `D4_li_exact` (positive control) | 4 | $4375/1024$ | 40 / 22 | 39 / 19 | Match (16-bit) | 0 | `0` / `0` |
| `D5_star_baseline` (positive control) | 5 | $625/64$ | 93 / 55 | 92 / 52 | Match (42-bit) | 0 | `0` / `0` |
| **`D5_exact_champion_328125_32768`** | **5** | **$328125/32768$** | **87 / 39** | **86 / 36** | **Match (44-bit)** | **0** | **`0` / `0`** |
| `D5_tamper_r5_minus_1e12` ($10^{-12}$ tamper) | 5 | $\approx 9.765625$ | 93 / 55 | 92 / 52 | Match (232-bit) | 24 (SVP) | `1` / `1` |
| `D5_tamper_r2_plus_1e12` ($10^{-12}$ tamper) | 5 | $\approx 9.765625$ | 75 / 47 | 74 / 44 | Match (232-bit) | 22 (SVP) | `1` / `1` |
| `D5_tamper_mu21_gt_half` ($10^{-12}$ tamper) | 5 | $\approx 9.765625$ | 93 / 47 | 92 / 44 | Match (431-bit) | 0 SVP; size-red fail | `1` / `1` |
| `D4_tamper_r4_minus_1e12` ($10^{-12}$ tamper) | 4 | $\approx 4.272461$ | 40 / 22 | 39 / 19 | Match (167-bit) | 8 (SVP) | `1` / `1` |
| `D5_champion_tamper_r5_minus_1e12` ($10^{-12}$ tamper) | 5 | $\approx 10.013580$ | 87 / 39 | 86 / 36 | Match (231-bit) | 14 (SVP) | `1` / `1` |
| `D5_champion_tamper_mu54_minus_1e12` ($10^{-12}$ tamper) | 5 | $\approx 10.013580$ | 79 / 29 | 78 / 26 | Match (432-bit) | 4 (SVP) | `1` / `1` |
| `family_d6_d8_witnesses.json` (12 entries, $n=6..8$) | 6–8 | See Section 7.4 | 137–738 nodes | 136–737 nodes | All 12 match | 0 (all 12) | `0` / `0` |
| `family_a_n4_to_n12.json` ($n=4..11$ valid, $n=12$ fail) | 4–12 | See Section 7.3 | 40–1224 nodes | 39–1223 nodes | All 9 match | 0 ($n \le 11$); 2 ($n=12$) | `0` ($n \le 11$), `1` ($n=12$) |

### 4.3 Lean 4 Formalization of Theorem 2 (Zero `native_decide`, Standard Axioms Only)

Theorem 2 ($D_5 \ge 328125/32768$) was formalized in Lean 4 (`lean/`, toolchain `leanprover/lean4:v4.34.1`, Lake 5.0.0, Mathlib commit `d13f23b723b8a846827a245b89c10fc7d3f11612`, verbatim log `lean/LEAN_AUDIT_LOG.txt`). A clean `lake build` from an empty `.lake/build` directory completed in **9.17 s** (`HKZ5.KernelCheck` 1.3 s, `HKZ5.RealBridge` 3.2 s, `HKZ5.Main` 2.1 s, `HKZ5` 1.7 s) with zero errors and zero warnings:

1. **`lean/HKZ5/KernelCheck.lean` (Mathlib-free, `Init` only):** Encodes `championWitness` in cleared-denominator integers (`dMu = 6`, `R = (15, 12, 12, 9, 8)`, `U = -3` below diagonal except `U_{4,3} = -2`), implements a structurally recursive binary-search `isqrt` with proof `isqrt_spec`, proves soundness of the general Fincke–Pohst branch-and-prune predicate `checkHKZ` (`HKZ5.checkHKZ_sound`, axioms `[Quot.sound, propext]`), proves an explicit static finite box bound (`HKZ5.champion_static_box_bound`), and discharges `champion_checkHKZ_kernel : checkHKZ championWitness = true` by `decide +kernel` with **zero axioms (`[]`)**.
2. **`lean/HKZ5/RealBridge.lean` (Mathlib):** Constructs `witnessBasis w dR : Fin 5 -> EuclideanSpace` $\mathbb{R}$ `(Fin 5)` in the orthogonalized frame $b_i = \sqrt{r_i}\,e_i + \sum_{j<i} \mu_{i,j}\sqrt{r_j}\,e_j$, proves linear independence, exact Gram–Schmidt vectors, exact orthogonal projection, full textbook HKZ-reducedness (`witnessBasis_isHKZReduced`), and equality of $\prod \|\mathbf{b}_i^*\|^2$ with both $\det(\text{Gram})$ and `ZLattice.covolume` squared.
3. **`lean/HKZ5/Main.lean` (Mathlib):** Instantiates `championBasis`, proves `champion_prod_norm_sq` ($= 525/256$), `champion_det_gram = champion_covolume_sq = champion_prod_gso_norm_sq` ($= 128/625$), `champion_sqOrthogonalityDefect = 328125/32768`, and the unfolded pure-Mathlib headline theorem **`HKZ5.exists_hkz_basis_5d_literal`** (`lean/HKZ5/Main.lean`, lines 214–231).

**Literal reading of `HKZ5.exists_hkz_basis_5d_literal`:** Every custom definition is unfolded so only standard Mathlib symbols appear. The theorem states literally that there exists $b : \operatorname{Fin} 5 \to \text{EuclideanSpace } \mathbb{R} \text{ (Fin 5)}$ such that:
- $b$ is $\mathbb{R}$-linearly independent;
- for all $i, j \in \operatorname{Fin} 5$ with $j < i$, $|\langle b_i, \operatorname{gramSchmidt}_{\mathbb{R}}(b)_j \rangle / \|\operatorname{gramSchmidt}_{\mathbb{R}}(b)_j\|^2| \le 1/2$;
- for all $k \in \operatorname{Fin} 5$ and $x : \operatorname{Fin} 5 \to \mathbb{Z}$, whenever the orthogonal projection (`starProjection` onto $(\operatorname{span}_{\mathbb{R}}(b(\{j : j < k\})))^\perp$) of $\sum_i x_i b_i$ is nonzero, its squared norm is at least $\|\operatorname{gramSchmidt}_{\mathbb{R}}(b)_k\|^2$;
- $(\prod_i \|b_i\|^2) / (\prod_i \|\operatorname{gramSchmidt}_{\mathbb{R}}(b)_i\|^2) = 328125/32768$; and
- $328125/32768 > 625/64 > 8$ in $\mathbb{R}$.

**Axiom audit and compile-checked mutation tests:** Running `lake env lean --run scripts/AuditAxioms.lean HKZ5` (`20.74 s`, exit code 0) scanned all **369** constants in namespace `HKZ5.*` (38,032 transitive constants): union of axioms `{Classical.choice, Quot.sound, propext}`, non-standard axioms `[]`, forbidden transitive constants (`sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`, `*native_decide*`) `[]`, and four zero-axiom (`[]`) `decide +kernel` mutation tests (`tamper_r5_minus_1e12_rejected`, `tamper_mu54_minus_1e12_rejected`, `tamper_mu43_half_rejected`, `tamper_size_reduced_rejected`) prove `checkHKZ = false` on infeasible perturbations (`lean/HKZ5/KernelCheck.lean`, lines 769–825).

---

## 5. Analytic Architecture for the Global Upper Bound ($D_5 \le 328125/32768$)

We set $T_5 := \frac{328125}{32768}$ and $D_4^* := \frac{4375}{1024}$. For a normalized 5D HKZ-reduced basis $B_5 = (B_4, d_5, \boldsymbol{\mu}_5)$ with $d_1 = 1$, write
$$B_4 = (d_2, d_3, d_4, \mu_{2,1}, \mu_{3,1}, \mu_{3,2}, \mu_{4,1}, \mu_{4,2}, \mu_{4,3}) \in \mathbb{R}^9, \qquad \boldsymbol{\mu}_5 = (\mu_{5,1}, \mu_{5,2}, \mu_{5,3}, \mu_{5,4}),$$
$$N_i := d_i + \sum_{j=1}^{i-1} \mu_{i,j}^2 d_j \quad (2 \le i \le 5), \qquad N_5^{(0)}(B_4, \boldsymbol{\mu}_5) := \mu_{5,1}^2 + d_2 \mu_{5,2}^2 + d_3 \mu_{5,3}^2 + d_4 \mu_{5,4}^2 = N_5 - d_5,$$
so that $\Delta(B_5) = \Delta(B_4)\bigl(1 + N_5^{(0)}(B_4, \boldsymbol{\mu}_5)/d_5\bigr)$ and at every copy $p^*(\eta)$ ($\eta \in \{-1, +1\}^3$),
$$N_2^* = \frac{21}{20},\quad N_3^* = N_4^* = N_5^* = \frac{5}{4},\quad N_5^{(0)*} = \frac{43}{60},\quad \frac{N_5^{(0)*}}{d_5^*} = \frac{43}{32},\quad \Delta(p^*(\eta)) = \frac{4375}{1024}\cdot\frac{75}{32} = \frac{328125}{32768}.$$

### 5.1 Sign-Gauge Reduction, Exact Grid, and Stage 0 Analytic Tails

By uniform scaling ($d_1 = 1$), orthogonal frame alignment, and sequential basis-vector sign flips $\mathbf{b}_i \mapsto \pm \mathbf{b}_i$ ($i = 2, 3, 4, 5$, preserving HKZ reduction, all $d_i$, and $\Delta(B_5)$), every 5D HKZ-reduced basis maps to a normalized gauge-reduced basis satisfying
$$\mu_{2,1},\; \mu_{3,2},\; \mu_{4,3},\; \mu_{5,4} \in \left[-\frac{1}{2},\, 0\right], \qquad \mu_{3,1},\; \mu_{4,1},\; \mu_{4,2},\; \mu_{5,1},\; \mu_{5,2},\; \mu_{5,3} \in \left[-\frac{1}{2},\, \frac{1}{2}\right].$$
The classical KZ inequalities give $d_2 \ge \frac{3}{4}$, $d_3 \ge \frac{2}{3}$, and $d_4 \ge \frac{1}{2}$ (Li `arXiv:2608.22943v2`, Eq. (4.1)). Outside the compact region $(d_2, d_3, d_4) \in [\frac{3}{4}, 2] \times [\frac{2}{3}, 2] \times [\frac{1}{2}, 2]$, three exhaustive analytic tails (5D analogue of Li `arXiv:2608.22943v2`, Lemma 4.2) satisfy $\Delta(B_5) < T_5$ strictly without computation:

- **Tail 1 ($d_2 \ge 2$):** Using $|\mu_{i,j}| \le 1/2$ and KZ inequalities ($d_3 \ge \frac{3}{4} d_2$, $d_1 \le 2 d_4, d_2 \le \frac{3}{2} d_4, d_3 \le \frac{4}{3} d_4$, and $d_1 \le \frac{1}{2} d_2 \le d_5$, $d_2 \le 2 d_5, d_3 \le \frac{3}{2} d_5, d_4 \le \frac{4}{3} d_5$):
  $$F_2 \le 1 + \frac{1}{8} = \frac{9}{8},\quad F_3 \le 1 + \frac{1/4 + d_2/4}{(3/4)d_2} \le \frac{3}{2},\quad F_4 \le 1 + \frac{1}{4}\!\left(2 + \frac{3}{2} + \frac{4}{3}\right) = \frac{53}{24},\quad F_5 \le 1 + \frac{1}{4}\!\left(1 + 2 + \frac{3}{2} + \frac{4}{3}\right) = \frac{59}{24},$$
  giving $\Delta(B_5) \le \frac{9}{8}\cdot\frac{3}{2}\cdot\frac{53}{24}\cdot\frac{59}{24} = \frac{9381}{1024} = 9.1611328125 < \frac{328125}{32768}$ (margin $\frac{27933}{32768} \ge 0.852447$).
- **Tail 2 ($d_2 < 2 \le d_3$):** Using $\Delta(B_2) \le D_2 = \frac{4}{3}$ (Porter–Dable-Heath–Ling 2024, Thm. 2), $F_3 < 1 + \frac{1/4 + 2/4}{2} = \frac{11}{8}$, $F_4 \le \frac{53}{24}$, and $d_5 \ge \frac{2}{3} d_3 \ge \frac{4}{3}$ (so $\frac{1}{d_5} \le \frac{3}{4}$, $\frac{d_2}{d_5} < \frac{3}{2}$, $\frac{d_3}{d_5} \le \frac{3}{2}$, $\frac{d_4}{d_5} \le \frac{4}{3}$, giving $F_5 < 1 + \frac{1}{4}(\frac{3}{4}+\frac{3}{2}+\frac{3}{2}+\frac{4}{3}) = \frac{109}{48}$):
  $$\Delta(B_5) < \frac{4}{3}\cdot\frac{11}{8}\cdot\frac{53}{24}\cdot\frac{109}{48} = \frac{63547}{6912} \le 9.193722 < \frac{328125}{32768} \qquad \left(\text{margin } \frac{725359}{884736} \ge 0.819859\right).$$
- **Tail 3 ($d_2, d_3 < 2 \le d_4$):** Using $\Delta(B_3) \le D_3 = \frac{25}{12}$ (Porter–Dable-Heath–Ling 2024, Thm. 2), $F_4 < 1 + \frac{1/4 + 2/4 + 2/4}{2} = \frac{13}{8}$, and $d_5 \ge \frac{3}{4} d_4 \ge \frac{3}{2}$ (so $\frac{1}{d_5} \le \frac{2}{3}$, $\frac{d_2}{d_5}, \frac{d_3}{d_5} < \frac{4}{3}$, $\frac{d_4}{d_5} \le \frac{4}{3}$, giving $F_5 < 1 + \frac{1}{4}(\frac{2}{3}+\frac{4}{3}+\frac{4}{3}+\frac{4}{3}) = \frac{13}{6}$):
  $$\Delta(B_5) < \frac{25}{12}\cdot\frac{13}{8}\cdot\frac{13}{6} = \frac{4225}{576} \le 7.335070 < \frac{328125}{32768} \qquad \left(\text{margin } \frac{789925}{294912} \ge 2.678510\right).$$

Inside $[\frac{3}{4}, 2] \times [\frac{2}{3}, 2] \times [\frac{1}{2}, 2]$, splitting the three unconstrained prefix signs $(\mu_{3,1}, \mu_{4,1}, \mu_{4,2}) \in [-1/2, 1/2]^3$ at $0$ partitions the compact 9D prefix space into **$2^3 = 8$ exact root orthants** (`s = 0..7`), all with exact integer endpoints on the uniform grid $Q = 15 \cdot 2^{18} = 3{,}932{,}160$ ($H = Q/2 = 1{,}966{,}080$; notice $240, 160, 120, 60, 48, 20, 16, 8, 4, 3, 2$ all divide $Q$, so every root bound and every certified local-box boundary is an exact grid multiple).

### 5.2 Lemma 1: Exact 13-Variable $d_5$-Elimination, $|z_5| \ge 2$ Dominance, and Unwrapped Cut

**Lemma 1 (`exact_d5_theory/LOCAL_AND_ELIMINATION_PROOFS.md`, Lemma 1).** *Let $B_5 = (B_4, d_5, \boldsymbol{\mu}_5)$ be any normalized 5D HKZ-reduced basis.*
1. *(Exact $d_5$-elimination.) For fixed $(B_4, \boldsymbol{\mu}_5)$, $\Delta(B_5) = \Delta(B_4)(1 + N_5^{(0)}/d_5)$ is non-increasing in $d_5 > 0$. Every projected-SVP inequality $Q_k(\mathbf{z}) \ge d_k$ ($k \in \{1, 2, 3, 4\}$, $\mathbf{z} = (z_k, \dots, z_5) \in \mathbb{Z}^{6-k}$) with $z_5 \neq 0$ is algebraically equivalent to the lower bound*
   $$d_5 \;\ge\; L_{k, \mathbf{z}}(B_4, \boldsymbol{\mu}_5) \;:=\; \frac{d_k - R_{k, \mathbf{z}}(B_4, \boldsymbol{\mu}_5)}{z_5^2}, \qquad R_{k, \mathbf{z}}(B_4, \boldsymbol{\mu}_5) := \sum_{m=k}^4 d_m \left(z_m + \sum_{i=m+1}^5 z_i \mu_{i,m}\right)^2,$$
   *whereas constraints with $z_5 = 0$ and size reduction do not involve $d_5$. Consequently, HKZ Definition 2.1 places no upper bound on $d_5$, and any valid lower bound $d_5^{\text{lb}} \le d_5$ yields $\Delta(B_5) \le \Delta(B_4)(1 + N_5^{(0)}/d_5^{\text{lb}})$.*
2. *($|z_5| \ge 2$ dominance.) For every $k \in \{1, 2, 3, 4\}$ and every $\mathbf{z} \in \mathbb{Z}^{6-k}$ with $|z_5| \ge 2$,*
   $$L_{k, \mathbf{z}}(B_4, \boldsymbol{\mu}_5) \;\le\; \frac{d_k}{4} \;<\; M_{\text{KZ}}(B_4) \;:=\; \max\!\left(\frac{1}{2} d_2,\; \frac{2}{3} d_3,\; \frac{3}{4} d_4\right) \;\le\; d_5.$$
   *Hence no projected-SVP vector with $|z_5| \ge 2$ can be tight or improve upon $M_{\text{KZ}}(B_4)$; by $\mathbf{z} \mapsto -\mathbf{z}$ symmetry, only $z_5 = 1$ need be considered.*
3. *(Unwrapped 13D monotonicity cut.) On a 13D box $\mathcal{B}_{13}$ with $\Delta(B_4) \le \overline{\Delta}_4 < T_5$ and $T_{\text{eff}} := T_5 / \overline{\Delta}_4 - 1 > 0$, fix $(k, \mathbf{z})$ with $z_5 = 1$ and write $c_m(\boldsymbol{\mu}) := z_m + \sum_{i=m+1}^5 z_i \mu_{i,m}$. Then $F_{k,\mathbf{z}} := N_5^{(0)} - T_{\text{eff}} L_{k,\mathbf{z}}$ is linear in $(d_2, d_3, d_4)$:*
   $$F_{k,\mathbf{z}} = \Bigl(\mu_{5,1}^2 + T_{\text{eff}}(c_1^2 - 1)\mathbf{1}_{k=1}\Bigr) + \sum_{m=2}^4 d_m \Bigl(\mu_{5,m}^2 + T_{\text{eff}}\bigl(c_m^2 \mathbf{1}_{m \ge k} - \mathbf{1}_{m = k}\bigr)\Bigr).$$
   *Substituting $\overline{\mu_{5,m}^2}$, $\overline{c_m^2}$, and choosing $\overline{d}_m$ when the bracketed coefficient is $\ge 0$ and $\underline{d}_m$ when it is $< 0$, a strictly negative upper bound simultaneously implies $L_{k,\mathbf{z}} > 0$ and $\Delta(B_5) < T_5$ across $\mathcal{B}_{13}$.*

*Proof.* (1) $Q_k(\mathbf{z}) = R_{k,\mathbf{z}}(B_4, \boldsymbol{\mu}_5) + z_5^2 d_5 \ge d_k$ rearranges directly to $d_5 \ge L_{k,\mathbf{z}}$, and $d_5 \ge \frac{3}{4} d_4 > 0$. (2) Since $R_{k,\mathbf{z}} \ge 0$ and $z_5^2 \ge 4$, $L_{k,\mathbf{z}} \le d_k/4$. By KZ inequalities on $B_5$, $d_5 \ge M_{\text{KZ}}(B_4)$ and $d_3 \ge \frac{2}{3} d_1 = \frac{2}{3}$, so $d_1/4 = \frac{1}{4} < \frac{4}{9} \le \frac{2}{3} d_3 \le M_{\text{KZ}}(B_4)$, while for $k \in \{2,3,4\}$, $d_k/4 < \max(\frac{1}{2} d_2, \frac{2}{3} d_3, \frac{3}{4} d_4)$. (3) Since $d_m > 0$ and $T_{\text{eff}} > 0$, the endpoint substitution gives a valid upper bound on $F_{k,\mathbf{z}}$; if $F_{k,\mathbf{z}} < 0$, then $T_{\text{eff}} L_{k,\mathbf{z}} > N_5^{(0)} \ge 0 \implies L_{k,\mathbf{z}} > 0$, whence $d_5 \ge L_{k,\mathbf{z}} > 0$ and $\Delta(B_5) \le \overline{\Delta}_4(1 + N_5^{(0)}/L_{k,\mathbf{z}}) < \overline{\Delta}_4(1 + T_{\text{eff}}) = T_5$. $\square$

### 5.3 Lemma 2 and Theorem 3: Multilinear Secant-Jacobian Local Maximality, 13D Landing, and 9D Absorption

**Lemma 2 (Rational Enclosure for $\psi(t) = \log(1+t)/t$).** *Define $\psi(t) := \log(1+t)/t$ on $(-1, \infty) \setminus \{0\}$ and $\psi(0) := 1$. Then $\psi$ is strictly decreasing on $(-1, \infty)$, $\psi(t) \ge \frac{2}{2+t}$ for $t \ge 0$, and $\psi(t) \le \frac{2+t}{2(1+t)}$ for $t \in (-1, 0]$. Hence for any $[-\alpha, \beta]$ with $0 \le \alpha < 1$ and $\beta \ge 0$, $\psi(t) \in \bigl[\frac{2}{2+\beta},\, \frac{2-\alpha}{2(1-\alpha)}\bigr]$.*

*Proof.* $\psi(t) = \int_0^1 (1 + st)^{-1}\,ds$ is strictly decreasing in $t > -1$. For $t \ge 0$, $h(t) := \log(1+t) - \frac{2t}{2+t}$ satisfies $h(0) = 0$ and $h'(t) = \frac{t^2}{(1+t)(2+t)^2} \ge 0$. For $u = -t \in [0, 1)$, $k(u) := \frac{u(2-u)}{2(1-u)} + \log(1-u)$ satisfies $k(0) = 0$ and $k'(u) = \frac{u^2}{2(1-u)^2} \ge 0$. $\square$

Fix any prefix copy $(\eta_3, \eta_4) \in \{-1, +1\}^2$ and $\mu_{5,3}$-patch sign $s_{53} \in \{-1, +1\}$ ($s_{53} = -1$ is the canonical patch around $\mu_{5,3}^* = -1/2$, $s_{53} = +1$ is the mirrored patch around $\mu_{5,3} = +1/2$), with $s_3 = (\eta_3 + 1)/2$, $s_4 = (\eta_4 + 1)/2$, $s_{53}' = (1 - s_{53})/2 \in \{0, 1\}$. Set $\delta d_i := d_i - d_i^*$ ($2 \le i \le 5$), $\delta\mu_{5,4} := \mu_{5,4} + \frac{1}{3}$, $p_i := \psi(\delta d_i / d_i^*)$, and the 7 nonnegative inward box coordinates
$$x_{21} := \mu_{2,1} + \frac{1}{2},\quad x_{31} := \frac{1}{2} - \eta_3\mu_{3,1},\quad x_{32} := \mu_{3,2} + \frac{1}{2},\quad x_{41} := \frac{1}{2} - \eta_4\mu_{4,1},\quad x_{42} := \mu_{4,2} + \frac{1}{2},\quad x_{43} := \mu_{4,3} + \frac{1}{2},\quad x_{53} := \frac{1}{2} - s_{53}\mu_{5,3}.$$
Since $\log u \le u - 1$ ($u > 0$, equality iff $u = 1$), $-\log(d_i/d_i^*) = -p_i \delta d_i / d_i^*$, and $\mu_{5,1}^2 \le \frac{1}{4}$, $d_2 \mu_{5,2}^2 \le \frac{1}{4} d_2$ across the **entire square** $(\mu_{5,1}, \mu_{5,2}) \in [-1/2, 1/2]^2$, defining $N_{5,\text{cap}} := d_5 + \frac{1}{4} + \frac{1}{4} d_2 + d_3 \mu_{5,3}^2 + d_4 \mu_{5,4}^2 \ge N_5$ gives
$$\log\frac{\Delta(B_4)}{D_4^*} \le \sum_{i=2}^4 \left(\frac{N_i - N_i^*}{N_i^*} - p_i\frac{\delta d_i}{d_i^*}\right) =: \mathcal{U}_4, \qquad \log\frac{\Delta(B_5)}{T_5} \le \mathcal{U}_4 + \frac{N_{5,\text{cap}} - N_5^*}{N_5^*} - p_5\frac{\delta d_5}{d_5^*} =: \mathcal{U}_5,$$
with equality $\log(\Delta(B_5)/T_5) = \mathcal{U}_5$ only if $N_i = N_i^*$ ($2 \le i \le 5$) and $|\mu_{5,1}| = |\mu_{5,2}| = 1/2$. Consider the 5 active projected-SVP polynomials (plus $g_{\text{aux}}$ for 4D), none of which involve $\mu_{5,1}$ or $\mu_{5,2}$:
$$\begin{aligned}
g_0 &:= Q_1(1-s_3, 1, 1, 0, 0) - 1 = (x_{21}-\eta_3 x_{31})^2 + d_2(\tfrac{1}{2}+x_{32})^2 + d_3 - 1 \ge 0,\\
g_1 &:= Q_1(1-s_4, 1, 0, 1, 0) - 1 = (x_{21}-\eta_4 x_{41})^2 + d_2(\tfrac{1}{2}+x_{42})^2 + d_3(-\tfrac{1}{2}+x_{43})^2 + d_4 - 1 \ge 0,\\
g_2 &:= Q_2(1, 1, 1, 0) - d_2 = d_2(x_{32}+x_{42})^2 + d_3(\tfrac{1}{2}+x_{43})^2 + d_4 - d_2 \ge 0,\\
g_3 &:= Q_3(s_{53}', 1, 1) - d_3 = d_3(x_{43}-s_{53}x_{53})^2 + d_4(\tfrac{2}{3}+\delta\mu_{5,4})^2 + d_5 - d_3 \ge 0,\\
g_4 &:= Q_4(0, 1) - d_4 = d_4(-\tfrac{1}{3}+\delta\mu_{5,4})^2 + d_5 - d_4 \ge 0,\qquad g_{\text{aux}} := Q_3(0, 1) - d_3 = d_3(-\tfrac{1}{2}+x_{43})^2 + d_4 - d_3 \ge 0.
\end{aligned}$$

**Theorem 3 (Multilinear Secant-Jacobian Local Maximality, 13D-to-14D Landing, and 9D Full-$\boldsymbol{\mu}_5$ Absorption; dual pure-`Fraction` verified).**
- **(a) 4D Secant-Jacobian local maximality:** With $w = \frac{3}{10}$ and the 9 multilinear rational multipliers $\ell_0 = \frac{5}{4} p_3 - \frac{5}{12} p_4 - \frac{4}{5} + w$, $\ell_1 = p_2 - \frac{1}{4} p_3 + \frac{17}{12} p_4 - \frac{164}{105} - w$, $\ell_2 = -p_2 + \frac{1}{4} p_3 + \frac{1}{4} p_4 + \frac{16}{21}$, and $\tilde{\gamma}_{21}^{(4)}, \dots, \tilde{\gamma}_{43}^{(4)}$ (`exact_d5_theory/LOCAL_AND_ELIMINATION_PROOFS.md`, Theorem 1), the exact 12-variable polynomial identity
  $$\mathcal{U}_4 + \ell_0 g_0 + \ell_1 g_1 + \ell_2 g_2 + w g_{\text{aux}} + \tilde{\gamma}_{21}^{(4)} x_{21} + \tilde{\gamma}_{31}^{(4)} x_{31} + d_2 \tilde{\gamma}_{32}^{(4)} x_{32} + \tilde{\gamma}_{41}^{(4)} x_{41} + d_2 \tilde{\gamma}_{42}^{(4)} x_{42} + d_3 \tilde{\gamma}_{43}^{(4)} x_{43} \;\equiv\; 0$$
  holds identically for all $4$ copies $(\eta_3, \eta_4) \in \{-1, +1\}^2$. On any 9D box $\mathcal{B}_9$ ($d_i > 0$) where all 9 multilinear vertex minima (over the Lemma 2 $p_i$-intervals and $x_k$-intervals) are strictly positive, every 4D HKZ-reduced $B_4 \in \mathcal{B}_9$ satisfies $\Delta(B_4) \le 4375/1024$ (equality iff $B_4 = B_4^*(\eta_3, \eta_4)$).
- **(b) Wide 14D Secant-Jacobian local strict maximality and 32 sign-corner uniqueness:** With the 12 multilinear rational multipliers
  $$\lambda_3 = \tfrac{15}{16}(\tfrac{2}{3} - \delta\mu_{5,4}) p_5,\qquad \lambda_4 = \tfrac{15}{16}(\tfrac{4}{3} + \delta\mu_{5,4}) p_5 - \tfrac{4}{5},\qquad \lambda_0 = \tfrac{5}{4} p_3 - \tfrac{5}{12} p_4 + (\tfrac{5}{12} - \tfrac{5}{4}\delta\mu_{5,4}) p_5 - \tfrac{4}{5},$$
  $$\lambda_1 = p_2 - \tfrac{1}{4} p_3 + \tfrac{17}{12} p_4 + (\tfrac{7}{12} + \tfrac{5}{4}\delta\mu_{5,4}) p_5 - \tfrac{248}{105},\qquad \lambda_2 = -p_2 + \tfrac{1}{4} p_3 + \tfrac{1}{4} p_4 + \tfrac{1}{4} p_5 + \tfrac{16}{21},$$
  and the 7 $d_j$-factored box multipliers $\tilde{\gamma}_{21}, \dots, \tilde{\gamma}_{53}$ (`exact_d5_theory/LOCAL_AND_ELIMINATION_PROOFS.md`, Theorem 2), the exact 16-variable polynomial identity
  $$\mathcal{U}_5 + \sum_{a=0}^4 \lambda_a g_a + \tilde{\gamma}_{21} x_{21} + \tilde{\gamma}_{31} x_{31} + d_2 \tilde{\gamma}_{32} x_{32} + \tilde{\gamma}_{41} x_{41} + d_2 \tilde{\gamma}_{42} x_{42} + d_3 \tilde{\gamma}_{43} x_{43} + d_3 \tilde{\gamma}_{53} x_{53} \;\equiv\; 0$$
  holds identically for all $8$ triples $(\eta_3, \eta_4, s_{53}) \in \{-1, +1\}^3$. On any 14D box $\mathcal{N}_{14} = \mathcal{B}_{13} \times [d_5^* - \varepsilon_{d_5}^-, d_5^* + \varepsilon_{d_5}^+]$ ($d_i > 0$, $(\mu_{5,1}, \mu_{5,2}) \in [-1/2, 1/2]^2$ unconstrained) where all 12 multilinear vertex minima are strictly positive, every 5D HKZ-reduced $B_5 \in \mathcal{N}_{14}$ satisfies $\Delta(B_5) \le 328125/32768$, with equality **if and only if** $s_{53} = -1$ and $B_5 = p^*(\eta_3, \eta_4, \pm 1)$.
- **(c) 13D-to-14D 3-Way Landing Lemma:** On any 13D box $\mathcal{B}_{13} = \mathcal{B}_9 \times [-1/2,1/2]^2 \times \mathcal{I}_{53}(s_{53}) \times [-1/3 - \varepsilon_{54}^-, -1/3 + \varepsilon_{54}^+]$ around $(B_4^*(\eta_3, \eta_4), \cdot, \cdot, s_{53}/2, -1/3)$ satisfying four rational gates:
  - *Gate A:* Part (a) holds on $\mathcal{B}_9$;
  - *Gate B:* Part (b) holds on $\mathcal{B}_{13} \times [d_5^* - \varepsilon_{d_5}^-, d_5^* + \varepsilon_{d_5}^+]$;
  - *Gate C:* $d_5^{\text{lb,cvx}} := \frac{1}{3}\underline{d}_3(1 - (\varepsilon_{43} + \varepsilon_{53})^2) + \underline{d}_4(\frac{4}{9} - \max(\varepsilon_{54}^-, \varepsilon_{54}^+)^2) \ge d_5^* - \varepsilon_{d_5}^-$;
  - *Gate D:* $\overline{N}_5^{(0)} / (d_5^* + \varepsilon_{d_5}^+) < \frac{43}{32}$, where $\overline{N}_5^{(0)} := \frac{1}{4} + \frac{1}{4}\overline{d}_2 + \frac{1}{4}\overline{d}_3 + (\frac{1}{3} + \varepsilon_{54}^-)^2 \overline{d}_4$;
  every 5D HKZ-reduced basis $B_5 = (B_4, d_5, \boldsymbol{\mu}_5)$ with $(B_4, \boldsymbol{\mu}_5) \in \mathcal{B}_{13}$ and **arbitrary** $d_5 > 0$ satisfies $\Delta(B_5) \le 328125/32768$, with equality if and only if $s_{53} = -1$ and $B_5 = p^*(\eta_3, \eta_4, \pm 1)$.
- **(d) 9D Full-$\boldsymbol{\mu}_5$ Absorption (`B9_abs`):** For each $(\eta_3, \eta_4) \in \{-1, +1\}^2$, define the 9D box $\mathcal{B}_9^{\text{abs}}(\eta_3, \eta_4)$ by $d_2, d_3 \in [\frac{187}{240}, \frac{197}{240}] = \frac{4}{5} \pm \frac{1}{48}$, $d_4 \in [\frac{139}{240}, \frac{149}{240}] = \frac{3}{5} \pm \frac{1}{48}$, $\mu_{2,1}, \frac{1}{2}-\eta_3\mu_{3,1}, \frac{1}{2}-\eta_4\mu_{4,1}$ within inward radius $\frac{1}{4}$, and $\mu_{3,2}, \mu_{4,2}, \mu_{4,3} \in [-\frac{1}{2}, -\frac{7}{16}]$ (inward radius $\frac{1}{16}$). Then every 5D HKZ-reduced $B_5$ with $B_4 \in \mathcal{B}_9^{\text{abs}}(\eta_3, \eta_4)$ — for **arbitrary** $\boldsymbol{\mu}_5 \in [-1/2, 1/2]^3 \times [-1/2, 0]$ and **arbitrary** $d_5 > 0$ — satisfies $\Delta(B_5) \le 328125/32768$, with equality if and only if $B_5 = p^*(\eta_3, \eta_4, \pm 1)$.

*Proof.*
- *(a)–(b):* Writing $d_m c_m^2 - d_m^* c_m^{*2} = c_m^{*2} \delta d_m + d_m(c_m + c_m^*)(c_m - c_m^*)$ renders the $5 \times 5$ secant Jacobian of $(g_0, \dots, g_4)$ in $(\delta d_2, \delta d_3, \delta d_4, \delta d_5, \delta\mu_{5,4})$ identically block lower-triangular with constant $3 \times 3$ block $A_3$ ($\det A_3 = -5/4$) and $2 \times 2$ lower-right block $D_2$ ($\det D_2 \equiv -2 d_4$), yielding exact multilinear multipliers (degree $\le 1$ in every variable). Both polynomial identities and strict multilinearity are verified term-by-term over $\mathbb{Q}$ for all 4 copies (4D) and all 8 sign triples (5D) in both `exact_d5_theory/certify_wide_local_box.py` and clean-room `exact_d5_verify/verify_rules_and_local_py.py`. When all 12 factors are strictly positive at all vertices, multilinearity gives $\log(\Delta(B_5)/T_5) \le \mathcal{U}_5 \le 0$. Equality $\Delta(B_5) = T_5$ forces $x_k = 0$ for all 7 box coordinates, $|\mu_{5,1}| = |\mu_{5,2}| = 1/2$, and $g_0 = \cdots = g_4 = 0$. Setting $x_k = 0$ gives $A_3(\delta d_2, \delta d_3, \delta d_4)^T = \mathbf{0} \implies \delta d_2 = \delta d_3 = \delta d_4 = 0$; $g_3 - g_4 = \frac{6}{5}(\mu_{5,4} + \frac{1}{3}) = 0 \implies \delta\mu_{5,4} = 0$; and $g_4 = \delta d_5 = 0$. Of the remaining $4 \times 8 = 32$ sign corners $(\eta_3, \eta_4, \mu_{5,1}, \mu_{5,2}, \mu_{5,3}) \in \{\pm 1\}^2 \times \{\pm 1/2\}^3$, the $8$ corners with $\mu_{5,2} = \mu_{5,3} = -1/2$ are precisely $p^*(\eta_3, \eta_4, \pm 1)$, while all $24$ non-canonical corners are HKZ-infeasible with $Q_1(\mathbf{z}) = 4/5 < 1$:
  - $(\mu_{5,2}, \mu_{5,3}) = (-1/2, +1/2)$: $\mathbf{z} = (-(\mu_{5,1} - \mu_{3,1}),\, 0,\, -1,\, 0,\, 1)$;
  - $(\mu_{5,2}, \mu_{5,3}) = (+1/2, -1/2)$: $\mathbf{z} = (\mu_{3,1} + \mu_{5,1},\, 0,\, -1,\, 0,\, -1)$;
  - $(\mu_{5,2}, \mu_{5,3}) = (+1/2, +1/2)$: $\mathbf{z} = (\mu_{4,1} + \mu_{5,1},\, 0,\, 0,\, -1,\, -1)$.
- *(c):* Split $d_5 > 0$ into three exhaustive cases: (i) $d_5 < d_5^* - \varepsilon_{d_5}^-$ is impossible because the convex combination $\frac{1}{3} g_3 + \frac{2}{3} g_4 \ge 0$ cancels the linear $\delta\mu_{5,4}$ term identically, giving $d_5 \ge \frac{1}{3} d_3(1 - c_3^2) + d_4(\frac{4}{9} - (\delta\mu_{5,4})^2) \ge d_5^{\text{lb,cvx}} \ge d_5^* - \varepsilon_{d_5}^-$; (ii) $d_5 \in [d_5^* - \varepsilon_{d_5}^-, d_5^* + \varepsilon_{d_5}^+]$ is discharged by Gate B and Part (b); (iii) $d_5 > d_5^* + \varepsilon_{d_5}^+$ satisfies $\Delta(B_5) \le \frac{4375}{1024}(1 + \overline{N}_5^{(0)}/(d_5^* + \varepsilon_{d_5}^+)) < \frac{4375}{1024}(1 + \frac{43}{32}) = T_5$ strictly by Gates A and D.
- *(d):* Partition $[-1/2, 1/2] \times [-1/2, 0]$ into the local patch $\mathcal{P} := ([-1/2, -1/4] \cup [1/4, 1/2]) \times [-5/12, -1/4]$ ($\varepsilon_{53} = 1/4$, $\varepsilon_{54}^\pm = 1/12$) and its complement $\mathcal{P}^c$. On $\mathcal{P}$, Part (c) holds with $(\varepsilon_{d_5}^-, \varepsilon_{d_5}^+) = (1/16, 1/16)$ (all four exact rational margins strictly positive below). On $\mathcal{P}^c$, Gate A gives $\Delta(B_4) \le 4375/1024$, and exact pure-`Fraction` 2D dyadic bisection certifies $N_5^{(0)} - \frac{43}{32} L < 0$ strictly (using Lemma 1(3) on `L4_(0,1)`, `L3_(1,1,1)`, `L3_(0,1,1)`, `L3_(0,0,1)`, and $d_5 \ge \frac{2}{3} d_3$) with 0 unresolved boxes (`97` 2D boxes at max depth 13 in `exact_d5_theory/certify_wide_local_box.py`; independently re-certified in `51` area-conserving 2D boxes at max depth 13 in clean-room `exact_d5_verify/verify_rules_and_local_py.py`). $\square$

**Machine-certified local absorption boxes** (all 4 gates independently verified in pure `Fraction` by both `certify_wide_local_box.py` and `verify_rules_and_local_py.py`; every decimal lower bound is outward-floored):

| Certified Box | $d_2, d_3$ | $d_4$ | Inward $\mu_{21},\mu_{31},\mu_{41}$ | Inward $\mu_{32},\mu_{42}$ | Inward $\mu_{43}$ | Inward $\mu_{53}$ (both ends) | $\mu_{5,4}$ | $(\varepsilon_{d_5}^-, \varepsilon_{d_5}^+)$ | Gate A ($\min$ 4D) | Gate B ($\min$ 14D) | Gate C gap | Gate D gap |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| **`B9_abs`** (patch $\mathcal{P}$ + $\mathcal{P}^c$) | $[\frac{187}{240}, \frac{197}{240}]$ | $[\frac{139}{240}, \frac{149}{240}]$ | $\frac{1}{4}$ | $\frac{1}{16}$ | $\frac{1}{16}$ | $\frac{1}{4}$ (all $\mathcal{P}^c$ covered) | $[-\frac{5}{12}, -\frac{1}{4}]$ (all $\mathcal{P}^c$ covered) | $(\frac{1}{16}, \frac{1}{16})$ | $\ge 0.241056$ | $\ge 0.031604$ | $\ge 0.016910$ | $\ge 0.054462$ |
| **`B13_WideD`** | $[\frac{91}{120}, \frac{101}{120}]$ | $[\frac{67}{120}, \frac{77}{120}]$ | $\frac{1}{4}$ | $\frac{1}{16}$ | $\frac{1}{8}$ | $\frac{1}{8}$ | $[-\frac{19}{48}, -\frac{13}{48}]$ | $(\frac{1}{16}, \frac{1}{16})$ | $\ge 0.219697$ | $\ge 0.033586$ | $\ge 0.012112$ | $\ge 0.049139$ |
| **`B13_WideC`** | $[\frac{123}{160}, \frac{133}{160}]$ | $[\frac{91}{160}, \frac{101}{160}]$ | $\frac{1}{4}$ | $\frac{1}{16}$ | $\frac{1}{8}$ | $\frac{1}{4}$ | $[-\frac{19}{48}, -\frac{13}{48}]$ | $(\frac{1}{12}, \frac{1}{20})$ | $\ge 0.230445$ | $\ge 0.032840$ | $\ge 0.020770$ | $\ge 0.033124$ |
| **`B13_Isotropic_1_20`** | $[\frac{3}{4}, \frac{17}{20}]$ | $[\frac{11}{20}, \frac{13}{20}]$ | $\frac{1}{20}$ | $\frac{1}{20}$ | $\frac{1}{20}$ | $\frac{1}{20}$ | $[-\frac{23}{60}, -\frac{17}{60}]$ | $(\frac{1}{12}, \frac{1}{8})$ | $\ge 0.209458$ | $\ge 0.057670$ | $\ge 0.040569$ | $\ge 0.173349$ |

*(Note: For `B9_abs`, the exact rational gate values are $\min\text{4D} = \frac{215787569}{895175358}$, $\min\text{14D} = \frac{4092152986387}{129478163781120}$, $d_5^{\text{lb,cvx}} = \frac{9989}{20480} > \frac{113}{240}$ with gap $\frac{1039}{61440}$, and $\overline{N}_5^{(0)}/(d_5^* + \frac{1}{16}) = \frac{26549}{20592} \le 1.289288 < \frac{43}{32}$ with gap $\frac{2243}{41184}$. Earlier in the project, we also certified the narrow isotropic $\ell_\infty$ neighborhood $\mathcal{N}(p^*(\eta), 1/2048) \subset \mathbb{R}^{14}$ via exact $14 \times 14$ KKT multipliers in `theory/prove_5d_lemma44_local.py`, giving $\det J_{14} = -6/5$, $\|J_{14}^{-1}\|_1 = 563/75$, $\lambda_{\min} = 4/105$, and $\log(\Delta(\mathbf{p})/T_5) \le -9.499511 \times 10^{-4}\|\mathbf{p} - p^*(\eta)\|_1$ across all 8 copies; relative to the 8-copy narrow $1/2048$ box, `B13_WideD` amplifies total certified 13D landing volume by exact factor $649037107316853453566312041152512/27 > 2.4 \times 10^{31}$ across the 4 canonical ($s_{53} = -1$) patches alone, and $1298074214633706907132624082305024/27 > 4.8 \times 10^{31}$ across all 8 patches including mirrored $s_{53} = +1$.)*

### 5.4 Lemmas 3 and 4: Coupled Suffix Lower Bound $M_3$ and Separate-Convexity / Quasiconvexity Cuts

The global proof-tree certificate (`EXACT_D5_CERT_V1`) discharges all non-local leaves using four elementary exact-arithmetic pruning principles: the 3D HKZ suffix lower bound $M_3$ (Lemma 3), separate-convexity corner evaluation for $\overline{\Psi}$ and `0x15` (Lemma 4(a)–(b)), quasiconvex $\mu_{5,4}$-elimination `0x16` (Lemma 4(c)), and the fixed KKT Lagrangian Baumann enclosure `0x17` (Lemma 4(d)).

**Lemma 3 (Closed-Form 3D HKZ Suffix Lower Bound $M_3 \le d_5$ and Box Lower Bound).** *Let $(\mathbf{v}_3, \mathbf{v}_4, \mathbf{v}_5)$ be any 3D HKZ-reduced basis with squared GSO norms $(d_3, d_4, d_5)$ and $a := |\mu_{4,3}| \in [0, 1/2]$ (so $d_4 \ge \frac{3}{4} d_3$). Define the continuous non-decreasing function on $(0, \infty) \times [0, \infty)$:*
$$h(d_4, R) := \begin{cases} \frac{3}{4} d_4 & \text{if } R \le d_4, \\ R - \frac{R^2}{4 d_4} & \text{if } d_4 < R < 2 d_4, \\ d_4 & \text{if } R \ge 2 d_4. \end{cases}$$
*Set $H_1(d_3, d_4, a) := h(d_4, d_3(1 - (\frac{1}{2} - a)^2))$, and define $H_3(d_3, d_4, a) := \frac{3}{4} d_4$ if $d_4 \ge d_3(1 - \frac{(1-a)^2}{4})$, else $H_3(d_3, d_4, a) := \min(d_3(1 - \frac{(1-a)^2}{4}) - \frac{1}{4} d_4,\ h(d_4, d_3(1 - (1 - a - u_2)^2)))$ with $u_2 := \sqrt{1 - d_4/d_3} \in (0, 1/2]$. Then $d_5 \ge M_3(d_3, d_4, a) := \min(H_1, H_3)$. Moreover, $M_3$ is non-decreasing in $(d_3, a)$, and on any box $[\underline{d}_3, \overline{d}_3] \times [\underline{d}_4, \overline{d}_4] \times [\underline{a}, \overline{a}]$ satisfying $\overline{d}_4 \ge \frac{3}{4}\underline{d}_3$ (so $u_2^{\min} := \sqrt{\max(0, 1 - \overline{d}_4/\underline{d}_3)} \le \frac{1}{2}$), every HKZ-feasible point satisfies $d_5 \ge M_3^{\text{lb}} := \min(A, B, C)$, where*
$$A := H_1(\underline{d}_3, \underline{d}_4, \underline{a}), \qquad B := \max\!\left(0,\ \underline{d}_3\!\left(1 - \frac{(1-\underline{a})^2}{4}\right) - \frac{1}{4}\overline{d}_4\right), \qquad C := h\!\left(\underline{d}_4,\ \underline{d}_3\!\left(1 - \max(0, 1 - \underline{a} - u_2^{\min})^2\right)\right).$$

*Proof.*
1. *Eliminating $b := |\mu_{5,4}| \in [0, 1/2]$:* Sign flips set $\mu_{4,3} = -a \le 0$, $\mu_{5,4} = -b \le 0$, and $\mu_{5,3} = c \in [-1/2, 1/2]$. Applying Definition 2.1 to $Q_4(0,1) \ge d_4$ and $Q_3(0,0,1), Q_3(0,1,1), Q_3(1,1,1) \ge d_3$ gives $d_5 \ge \max(P(c) - b^2 d_4,\ R(c) - (1-b)^2 d_4)$ with $P(c) := \max(d_4, d_3(1-c^2))$ and $R(c) := d_3(1 - \psi(c, a)^2)$ ($\psi(c, a) = |c-a|$ for $c \ge 0$, $\psi(c, a) = 1 - a + c$ for $c \le 0$). Minimizing over $b \in [0, 1/2]$ at the clamped crossing $b^* = \operatorname{clamp}((d_4 + P - R)/(2 d_4), 0, 1/2)$ yields $\Phi(P, R) := P - \frac{1}{4} d_4$ ($P \ge R$), $P - \frac{(d_4 + P - R)^2}{4 d_4}$ ($P < R < P + d_4$), and $P$ ($R \ge P + d_4$, a valid lower bound since $R - d_4 \ge P$, while $h(d_4, R) = \Phi(d_4, R)$ satisfies $\partial_{d_4} h = R^2/(4 d_4^2) > 0$, $\partial_R h = 1 - R/(2 d_4) > 0$ on $d_4 < R < 2 d_4$).
2. *Eliminating $c \in [-1/2, 1/2]$:* For $c \in [a, 1/2]$, both $P(c), R(c)$ decrease, so the minimum is at $c = 1/2$, giving $H_1$. For $c = t \in [0, a]$, $P(+t) = P(-t)$ and $R(+t) \ge R(-t)$, so $\Phi(+t) \ge \Phi(-t)$. For $c = -u$ ($u \in [0, 1/2]$), set $u_1 = (1-a)/2$; if $d_4 \ge d_3(1 - u_1^2)$ then $d_5 \ge \frac{3}{4} d_4 = H_3$, otherwise $u_1 < u_2 = \sqrt{1 - d_4/d_3} \le 1/2$, $\Phi$ decreases on $[0, u_1]$, is strictly concave quadratic in $u$ on $[u_1, u_2]$ (leading coefficient $-d_3 - d_3^2(1-a)^2/d_4 < 0$) whenever $R < P + d_4$ and $\ge d_4 \ge h(d_4, R(-u_2))$ otherwise, and increases on $[u_2, 1/2]$, placing the minimum at $u_1$ or $u_2$ and giving $H_3$.
3. *Box lower bound:* Monotonicity of $H_1, H_3$ in $(d_3, a)$ and of $h$ in $(d_4, R)$, combined with $u_2(\underline{d}_3, d_4) \ge u_2^{\min}$ (when $d_4 < \underline{d}_3(1 - (1-\underline{a})^2/4)$) and $d_5 \ge 0$, gives $d_5 \ge \min(A, B, C)$. $\square$

**Lemma 4 (Soundness of Corner-Evaluated, Quasiconvex, and Lagrangian Leaf Rules).** *On any coordinate box $\mathcal{B}$ with $\underline{d}_k > 0$, $s_{ij} = \mu_{i,j}^2 \in [\underline{s}_{ij}, \overline{s}_{ij}]$, and $\Delta_{\overline{s}}(d_2, d_3, d_4) := (1 + \frac{\overline{s}_{21}}{d_2})(1 + \frac{\overline{s}_{31} + d_2 \overline{s}_{32}}{d_3})(1 + \frac{\overline{s}_{41} + d_2 \overline{s}_{42} + d_3 \overline{s}_{43}}{d_4})$:*
- *(a) Coupled upper bound $\overline{\Psi}$ (`0x11`, `0x12`, `0x14`):* With any valid $d_5$ lower bound $M_{\text{lo}} = \max(\frac{1}{2}\underline{d}_2, \frac{2}{3}\underline{d}_3, \frac{3}{4}\underline{d}_4, M_3^{\text{lb}}, (1-\overline{s}_{54})\underline{d}_4, d_5^{\text{extra}}) > 0$ and $\overline{\Delta}_4 = \min(\frac{4375}{1024}, \max_{d_2, d_3 \text{ corners}} \Delta_{\overline{s}}(d_2, d_3, \underline{d}_4))$, all three branches of $\overline{\Psi}$ (`CERT_FORMAT.md`, Section 3.2) — Branch 1 ($U_1$ over 8 corners of $(d_2, d_3, d_4)$ or 4 corners at $\underline{d}_4$), Branch 2 ($U_2$ via $D_3 = 25/12$ over 8 corners of $(d_2, d_3, s_{43})$ at $\underline{d}_4$), and Branch 3 ($U_3$ via $D_4 = 4375/1024$) — yield valid upper bounds on $\Delta(B_5)$ across $\mathcal{B}$.
- *(b) 13D separately convex vector cut (`0x15`):* For any $(k, \mathbf{z})$ with $z_5 \ge 1$, $\overline{c_k^2} < 1$, and $D_{\min} := \underline{d}_k(1 - \overline{c_k^2}) - \sum_{m=k+1}^4 \overline{d}_m \overline{c_m^2} > 0$, the function
  $$\Phi_{k,\mathbf{z}}(d_2, d_3, d_4) := \Delta_{\overline{s}}(d_2, d_3, d_4)\left(1 + \frac{z_5^2(\overline{s}_{51} + d_2 \overline{s}_{52} + d_3 \overline{s}_{53} + d_4 \overline{s}_{54})}{d_k(1 - \overline{c_k^2}) - \sum_{m=k+1}^4 d_m \overline{c_m^2}}\right)$$
  upper-bounds $\Delta(B_5)$ on $\mathcal{B}$ and is separately convex in each of $d_2, d_3, d_4$, attaining its maximum at one of the $8$ corners of $(d_2, d_3, d_4)$.
- *(c) Quasiconvex $(P, R)$ $\mu_{5,4}$-elimination cut (`0x16`):* Given $v_P$ ($z_4 = 0, z_5 = 1$) and $v_R$ ($z_4 = 1, z_5 = 1$, $k_R \in \{1, 2, 3\}$) with $b = -\mu_{5,4} \in [\underline{b}, \overline{b}] \subseteq [0, 1/2]$, $D_4 = \overline{d}_4$, $P = \max(\underline{d}_4 + \underline{b}^2(\overline{d}_4 - \underline{d}_4), P_{\text{vec}})$, $R > 0$, crossing $b^* = (D_4 + P - R)/(2 D_4)$, and $b_{\text{mid}} = \operatorname{clamp}(b^*, \underline{b}, \overline{b})$ with $d_5^{\text{PR}}(b) := \max(P - D_4 b^2, R - D_4(1-b)^2)$ satisfying $d_5^{\text{PR}}(b_{\text{mid}}) > 0$: we have $d_5 \ge d_5^{\text{PR}}(b) \ge d_5^{\text{PR}}(b_{\text{mid}})$, and with $S(d_2, d_3) := \overline{s}_{51} + d_2 \overline{s}_{52} + d_3 \overline{s}_{53}$, the 4-corner maximum of $\Delta_{\overline{s}}(d_2, d_3, \underline{d}_4)\bigl(1 + \max_{b \in \{b_{\text{mid}}, \overline{b}\}} (S(d_2, d_3) + D_4 b^2)/d_5^{\text{PR}}(b)\bigr)$ over $(d_2, d_3)$ corners upper-bounds $\Delta(B_5)$ on $\mathcal{B}$.
- *(d) Fixed KKT Lagrangian Baumann enclosure (`0x17`):* For any $\eta \in \{0, \dots, 7\}$ ($\eta_3, \eta_5 \in \{-1, +1\}$, $z_1^{(5)} = (1 - \eta_5)/2$, $z_1^{(3)} = (1 - \eta_3)/2$), if $\overline{\Delta}_4 < T$ on $\mathcal{B}_{13}$, then every HKZ-feasible point $\mathbf{x} \in \mathcal{B}_{13}$ satisfies
  $$\Delta_4(\mathbf{x}) N_5^{(0)}(\mathbf{x}) - (T - \Delta_4(\mathbf{x})) d_5 \;\le\; H_\eta(\mathbf{x}) := \Delta_4(\mathbf{x})\bigl(N_5^{(0)}(\mathbf{x}) + A_\eta(\mathbf{x})\bigr) - T \cdot A_\eta(\mathbf{x}) + \frac{4375}{1024} g_{1,\eta}(\mathbf{x}) + \frac{39375}{16384} g_{2,\eta}(\mathbf{x}),$$
  where $A_\eta = \frac{32}{903} D_{1,(z_1^{(5)},1,0,0,1)} + \frac{52}{903} D_{2,(0,1,1,0,1)} + \frac{14}{43} D_{3,(0,0,0,0,1)} + \frac{25}{43} D_{3,(0,0,1,1,1)} \le d_5$ ($\frac{32}{903}+\frac{52}{903}+\frac{14}{43}+\frac{25}{43}=1$), $g_{1,\eta} = Q_1(z_1^{(3)},1,1,0,0) - 1 \ge 0$, and $g_{2,\eta} = Q_2(0,1,1,1,0) - d_2 \ge 0$. Hence any strictly negative Mean-Value-Theorem Baumann upper bound $\overline{H}_\eta(\mathbf{x}_0) + \sum_{i=0}^{12}\max(0, \overline{g}_i(\overline{x}_i - x_{0,i}), (-\underline{g}_i)(x_{0,i} - \underline{x}_i)) < 0$ implies $\Delta(B_5) < T$ strictly across $\mathcal{B}_{13}$.

*Proof.* Recall three elementary convexity properties on $(0, \infty)$: (i) every nonnegative Laurent polynomial $\sum c_k x^k$ ($c_k \ge 0$) is convex; (ii) the product of two positive, non-increasing, convex $C^2$ functions is positive, non-increasing, and convex ($(gh)'' = g''h + 2g'h' + gh'' \ge 0$); (iii) likewise the product of two positive, non-decreasing, convex $C^2$ functions is convex; and any separately convex function on a Cartesian box attains its maximum at a vertex.
- *(a):* Every Branch 1 mode is a product of positive Laurent polynomials in $(d_2, d_3, d_4)$ separately (and non-increasing in $d_4$ when $D = (1 - \overline{s}_{54}) d_4$). In Branch 2 ($\Delta(\pi_3(B_5)) \le D_3 = 25/12$ cancels $d_4$), $d_4 = \underline{d}_4$ maximizes every term; in $d_2$ all terms are positive Laurent polynomials; in $d_3$ the leading term multiplies two positive non-increasing convex factors $F_3(d_3)$ and $1 + (\overline{s}_{41} + d_2 \overline{s}_{42})/(\underline{d}_4 + d_3 s_{43})$; and in $s_{43}$ it is affine plus $c_1/(\underline{d}_4 + d_3 s_{43})$ ($c_1 \ge 0$). In Branch 3 ($\Delta(\pi_2(B_5)) \le D_4 = 4375/1024$), each denominator is minimized at $(\underline{d}_2, \underline{d}_3, \underline{d}_4, \underline{s}_{32}, \underline{s}_{42}, \underline{s}_{43})$.
- *(b):* By Lemma 1(1), $d_5 \ge D(d_2, d_3, d_4)/z_5^2 > 0$, so $\Delta(B_5) \le \Phi_{k,\mathbf{z}}$. Fix $x = d_m > 0$ ($m \in \{2, 3, 4\}$). The term $\Delta_{\overline{s}}$ is a positive Laurent polynomial in $x$. Expanding the ratio term yields nonnegative combinations of $x^r / D(x)$ with $r \in \{-1, 0, 1, 2, 3\}$:
  - if $m < k$, $D$ is constant in $x$ (positive Laurent polynomial);
  - if $m = k$, $D(x) = \alpha x - \beta > 0$ ($\alpha > 0, \beta \ge 0$): for $r = -1$, $1/(x(\alpha x - \beta))$ is convex by (ii); for $r = 0$, $1/(\alpha x - \beta)$ is convex; for $r \in \{1, 2, 3\}$, polynomial division writes $x^r/(\alpha x - \beta)$ as a nonnegative-coefficient polynomial of degree $r - 1$ plus $(\beta/\alpha)^r / (\alpha x - \beta)$, hence convex;
  - if $m > k$, $D(x) = \gamma - \delta x > 0$ ($\gamma > 0, \delta \ge 0$): for $r = -1$, $1/(x(\gamma - \delta x)) = \frac{1}{\gamma x} + \frac{\delta}{\gamma(\gamma - \delta x)}$ is convex; for $r = 0$, $1/(\gamma - \delta x)$ is convex; for $r \in \{1, 2, 3\}$, $x^r$ and $1/(\gamma - \delta x)$ are both positive, non-decreasing, and convex, hence their product is convex by (iii).
- *(c):* From $Q_4(0,1) \ge d_4$, $d_5 + D_4 b^2 \ge d_4(1-b^2) + \overline{d}_4 b^2 = \underline{d}_4 + (d_4 - \underline{d}_4)(1-b^2) + b^2(\overline{d}_4 - \underline{d}_4) \ge \underline{d}_4 + \underline{b}^2(\overline{d}_4 - \underline{d}_4) = P_{\text{base}}$, and $v_P, v_R$ give $d_5 \ge \max(P_{\text{vec}} - D_4 b^2, R - D_4(1-b)^2)$, hence $d_5 \ge d_5^{\text{PR}}(b)$. On $[\underline{b}, b_{\text{mid}}]$, $d_5^{\text{PR}}(b) = P - D_4 b^2$ decreases while $S + D_4 b^2$ increases, maximizing the ratio at $b_{\text{mid}}$. On $[b_{\text{mid}}, \overline{b}]$, $d_5^{\text{PR}}(b) = R - D_4(1-b)^2 > 0$, and for every $\lambda \ge 0$ the sublevel set $\{b : (S + D_4 b^2)/(R - D_4(1-b)^2) \le \lambda\} = \{b : D_4(1+\lambda)b^2 - 2\lambda D_4 b + S + \lambda(D_4 - R) \le 0\}$ is convex (positive leading coefficient $D_4(1+\lambda) > 0$), so the ratio is quasiconvex and maximized at $\{b_{\text{mid}}, \overline{b}\}$. For fixed $b$, the objective is non-increasing in $d_4$ and a positive Laurent polynomial in $(d_2, d_3)$ separately.
- *(d):* Immediate from $T - \Delta_4 > 0$, $d_5 \ge A_\eta$, $g_{1,\eta}, g_{2,\eta} \ge 0$, and the Mean Value Theorem with exact interval gradient enclosures. $\square$

---

## 6. Global Zero-Float Proof-Tree Certificate (`EXACT_D5_CERT_V1`) and Clean-Room Verification

### 6.1 Hierarchical 9D$\to$13D Prover and Zero-Search Certificate Format

The global upper bound $D_5 \le 328125/32768$ was established by a compiled zero-float C++20 hierarchical 9D$\to$13D branch-and-bound prover (`exact_d5_cpp/prove_d5_exact.cpp`, `sha256: 3f1ec822...`, zero occurrences of `float`/`double`/`cmath`/`cfenv`/`sqrt`, compiled under `-O3 -Wall -Wextra -Werror` and `-O1 -g -fsanitize=address,undefined` on Apple M5 Max, 18 cores, Apple Clang 21.0.0; verbatim log `exact_d5_cpp/PROVER_RUN_LOG.txt`).

In direct search mode (with interval constraint propagation and $\Psi_9^{++}$ enabled, 18 threads, grid $Q = 15 \cdot 2^{18} = 3{,}932{,}160$, outward dyadic scale $P = 2^{30}$), `prove_d5_exact` calibrates Li's 4D bound $D_4 \le 4375/1024$ in `15 ms` (`7,478` leaves, `0` unresolved), progresses down the 5D ladder ($10.30$ in `2.905 s`, $10.15$ in `5.227 s`, $10.05$ in `7.941 s`, $10.02$ in `9.273 s`), and certifies $D_5 \le 328125/32768$ in **`9.646 s`** (`834,814` leaves, `0` unresolved across all 8 orthants).

To eliminate all search heuristics, interval constraint propagation (ICP), and $\Psi_9^{++}$ complexity from verification, running `prove_d5_exact` with `--emit-cert` automatically disables ICP and $\Psi_9^{++}$ and emits a self-contained, zero-search binary proof tree (`exact_d5_cpp/cert_d5_exact/`, specification in `exact_d5_cpp/CERT_FORMAT.md`):
- **154 files total:** `manifest.txt` (`22,222` bytes), `root_tree.bin` (`1,560` bytes, covering all 8 root orthants down to `PRE_SPLIT_DEPTH = 7` and binding all 152 shard boxes), and `152` shards `shard_00000.bin`..`shard_00151.bin` (`15,584,832` bytes), totaling **`15,586,392` binary bytes** (`14.86 MiB`; `15,608,614` bytes / `14.89 MiB` including `manifest.txt`).
- **Zero-gap midpoint partition invariant:** Every `SPLIT_9D` (`0x01`) and `SPLIT_13D` (`0x03`) bisects an integer-grid interval $[\underline{x}_c, \overline{x}_c]$ ($\overline{x}_c - \underline{x}_c \ge 2$) at $m = \underline{x}_c + \lfloor(\overline{x}_c - \underline{x}_c)/2\rfloor$, producing $[\underline{x}_c, m] \cup [m, \overline{x}_c] = [\underline{x}_c, \overline{x}_c]$ with zero gap. Every `LIFT_9D_TO_13D` (`0x02`) appends $[-H, H]^3 \times [-H, 0]$. Every shard file and `root_tree.bin` must consume its stream to exact EOF.

| Opcode | Name | Mode | Total Count (`EXACT_D5_CERT_V1`) | Pure-Python `Fraction` Replay | Algebraic Rule & Strictness |
|---|---|---|---:|---:|---|
| `0x01` | `SPLIT_9D` | 9D | `42,351` | `42,351` (structural) | Exact integer midpoint bisection |
| `0x02` | `LIFT_9D_TO_13D` | 9D$\to$13D | `9,121` | `9,121` (structural) | Exact lift to $[-1/2,1/2]^3 \times [-1/2,0]$ |
| `0x03` | `SPLIT_13D` | 13D | `2,341,261` | `2,341,261` (structural) | Exact integer midpoint bisection |
| `0x04` | `SHARD_REF` | 9D root | `152` | `152` (structural) | Binds shards `0..151` exactly once; matches `manifest.txt` |
| `0x10` | `LEAF_INFEAS_4D` | 9D/13D | `350,393` | `707` (+ root) | Strict $< 0$ in exact `__int128` over $Q^3$ (empty feasible set) |
| `0x11` | `LEAF_PSI9PLUS` | 9D | `20,219` | `346` (+ root) | Lemma 3 + Lemma 4(a), strict $< T_5$ (0 KZ shortcuts) |
| `0x12` | `LEAF_PSI13_FAST` | 13D | `1,018,012` | `1,128` | Lemma 3 + Lemma 4(a), strict $< T_5$ (0 KZ shortcuts) |
| `0x13` | `LEAF_OBJ_13D_UNWRAPPED` | 13D | `137,285` | `216` | Lemma 1(3), $z_5 = 1$, $T_{\text{eff}} > 0$, strict $< 0 \implies \Delta < T_5$ |
| `0x14` | `LEAF_OBJ_13D_VEC_U` | 13D | `0` | `0` (unit-tested) | Unused in cert; Lemma 1(1) + Lemma 4(a), strict $< T_5$ |
| `0x15` | `LEAF_OBJ_13D_CONVEX` | 13D | `412,415` | `524` | Lemma 4(b), all 8 corners strict $< T_5$ |
| `0x16` | `LEAF_OBJ_13D_PR` | 13D | `393,798` | `510` | Lemma 4(c), $\mu_{5,4}$-eliminated 4 corners or $\overline{\Psi}$ strict $< T_5$ |
| `0x17` | `LEAF_LAGRANGIAN_13D` | 13D | `50,631` | `265` | Lemma 4(d), `Jet13` AD + Baumann form strict $< 0 \implies \Delta < T_5$ |
| `0x18` | `LEAF_LOCAL_B9_ABS` | 9D/13D | `80` | **`80` (all)** | Exact grid containment in `B9_abs` (`copy4`: `24, 18, 18, 20`); Thm. 3(d) |
| `0x19` | `LEAF_LOCAL_B13_AMP` | 13D | `787` | **`787` (all)** | Exact grid containment in `B13_*` (`WideD=373, WideC=0, Iso1/20=414`); Thm. 3(c) |
| **Total** | **All opcodes** | — | **`4,776,505` nodes (`2,383,620` leaves)** | **`4,731` leaves** (incl. 168 root) | **Tree invariant: $8 + 42{,}351 + 2{,}341{,}261 = 2{,}383{,}620$; `0` unresolved** |

### 6.2 Proof of Theorem 1 (Global Equality and Uniqueness)

Let $B_5$ be any $5$-dimensional HKZ-reduced lattice basis.
1. **Lower bound:** By Theorem 2, $B_5^*$ is HKZ-reduced and attains $\Delta(B_5^*) = 328125/32768 = T_5$, so $D_5 \ge T_5$.
2. **Upper bound and strictness outside the local boxes:** Normalize $B_5$ via uniform positive scaling ($d_1 = 1$), orthogonal frame alignment ($O(5)$), and sequential basis-vector sign flips $\mathbf{b}_i \mapsto \pm \mathbf{b}_i$ into a gauge-reduced HKZ basis $\tilde{B}_5$ with $\mu_{2,1}, \mu_{3,2}, \mu_{4,3}, \mu_{5,4} \in [-1/2, 0]$ and identical $\Delta(\tilde{B}_5) = \Delta(B_5)$.
   - If $(d_2, d_3, d_4) \notin [\frac{3}{4}, 2] \times [\frac{2}{3}, 2] \times [\frac{1}{2}, 2]$, then $\tilde{B}_5$ falls into one of the three Stage 0 analytic tails (Section 5.1), where $\Delta(\tilde{B}_5) \le \max(\frac{9381}{1024}, \frac{63547}{6912}, \frac{4225}{576}) = \frac{63547}{6912} < T_5$ strictly.
   - Otherwise, the 9D prefix $B_4$ lies in at least one of the 8 exact root orthants (`s = 0..7`). Since `EXACT_D5_CERT_V1` partitions all 8 root orthants into `2,383,620` leaves with zero gap, zero unresolved leaves, and exact EOF consumption, $(\tilde{B}_4, \tilde{\boldsymbol{\mu}}_5)$ belongs to at least one leaf box.
   - Every one of the `2,382,753` non-local leaves (`0x10..0x17`) verifies either HKZ-infeasibility (`0x10`) or strict inequality $\Delta(\tilde{B}_5) < T_5$ (`0x11..0x17`, by Lemmas 1, 3, and 4).
   - Every one of the `867` local absorption leaves (`80` `0x18` leaves contained in `B9_abs` and `787` `0x19` leaves contained in `B13_WideD` or `B13_Isotropic_1_20`) satisfies $\Delta(\tilde{B}_5) \le T_5$ by Theorem 3(c)–(d), with equality **if and only if** $\tilde{B}_5 = p^*(\eta_3, \eta_4, \eta_5)$ for some $(\eta_3, \eta_4, \eta_5) \in \{-1, +1\}^3$.
3. **Uniqueness of the maximizing lattice:** Every $p^*(\eta_3, \eta_4, \eta_5)$ differs from $p^*(-1, -1, -1)$ by the unimodular shear $\mathbf{b}'_i = \mathbf{b}_i + \frac{\eta_i + 1}{2}\mathbf{b}_1$ ($i \in \{3, 4, 5\}$) in $\operatorname{GL}_5(\mathbb{Z})$, and basis-vector sign flips lie in $\operatorname{GL}_5(\mathbb{Z})$. Hence $\Lambda(B_5)$ is similar to $\Lambda(B_5^*)$. $\square$

### 6.3 Independent Clean-Room Dual Verification, Digests, and Tamper Matrix

To eliminate single-implementation risk, two completely independent clean-room verifiers were constructed from scratch reading **only** `exact_d5_cpp/CERT_FORMAT.md`, `exact_d5_cpp/cert_d5_exact/`, `exact_d5_theory/LOCAL_AND_ELIMINATION_PROOFS.md`, `exact_d5_theory/certified_boxes.json`, and `theory/witness_d5_exact.json`, without reading a single line of `exact_d5_cpp/prove_d5_exact.cpp` or `exact_d5_theory/certify_wide_local_box.py` (`exact_d5_verify/CLEANROOM_AUDIT.md`, verbatim log `exact_d5_verify/CLEANROOM_LOG.txt`):

1. **Clean-room C++20 full certificate replayer (`exact_d5_verify/verify_cert_cleanroom.cpp`):** Zero occurrences of `float`/`double`/`cmath`/`cfenv`/`sqrt` (verified by grep and stripped-code literal regex). Uses independent **$2^{44}$** outward-rounded dyadic intervals backed by custom `U256` exact arithmetic and self-checked `u256_isqrt`, exact `__int128` over $Q^3$ for `0x10`, exact integer grid containment for `0x18`/`0x19`, and exact forward-mode interval automatic differentiation (`Jet13`) for `0x17`. Replays **every** node (`4,776,505`) and **every** leaf (`2,383,620`) across all 8 orthants and 152 shards:
   - `-O3 -Wall -Wextra -Werror -pthread` (18 threads): **`19.439 s`**, exit code `0`, 0 errors.
   - `-O1 -g -fsanitize=address,undefined -fno-omit-frame-pointer -Wall -Wextra -Werror -pthread` (18 threads): **`39.479 s`**, exit code `0`, 0 ASan/UBSan errors.
   - *(Cross-checked against prover self-replay `prove_d5_exact --verify-cert` at $2^{30}$: `2.172 s` under `-O3` on 18 threads, `2.689 s` under ASan+UBSan on 16 threads, matching every opcode count identically.)*
2. **Clean-room pure-Python exact `Fraction` verifier (`exact_d5_verify/verify_rules_and_local_py.py`):** AST-audited zero floats (`fractions.Fraction` + `math.isqrt` only, zero CAS). In **`13.360 s`** (exit code `0`), independently verifies: the lower-bound witness on all 8 unimodular copies, all 3 Stage 0 tails, the 4D (4 copies) and 5D (8 patches) symbolic Secant-Jacobian identities and multilinearity, all 32 sign corners, all 4 certified local boxes (`B9_abs` with an independent 51-box area-conserving 2D complement cover + `B13_WideD`, `B13_WideC`, `B13_Isotropic_1_20`), algebraic identities for `0x14`/`0x16`/`M_3`, exact 8-copy `0x17` KKT stationarity, full binary structure/EOF/SHA-256 audit of all 154 files, and exact `Fraction` replay of **`4,731` stratified leaves** (all `168` root leaves, all `80` `loc9` leaves, all `787` `loc13` leaves, plus exact `Fraction` samples of every active leaf opcode).

**Cryptographic SHA-256 manifest** (all certificate digests agree bit-for-bit across macOS `shasum -a 256`, Python `hashlib.sha256`, and the built-in FIPS 180-4 SHA-256 inside `verify_cert_cleanroom.cpp`; the full 154-file manifest is recorded in `exact_d5_verify/CLEANROOM_LOG.txt`):

| File / Artifact | Size (bytes) | SHA-256 |
|---|---:|---|
| `exact_d5_theory/certify_wide_local_box.py` | `47,027` | `fb6ae1ac9099204bb8a96655310603797f39b5d4ec69c14933b756ff1f0ad15b` |
| `exact_d5_theory/certified_boxes.json` | `7,846` | `9eea070d23cce67c5ad999074ca97956cca182a2fbed346a1a468f039bf332f8` |
| `exact_d5_cpp/prove_d5_exact.cpp` | `167,858` | `3f1ec822448781fb185f48ba08e00dc5f9abef432348deac6c7a05d08588dc25` |
| `exact_d5_cpp/CERT_FORMAT.md` | `21,261` | `ddddbf7964e7d7d618ec8343860a662eea0001e3b9d30777e45818b136bc7599` |
| `exact_d5_verify/verify_rules_and_local_py.py` | `88,835` | `bb54fa25452ab2fa0f74fe9ce00065d6146c0d58381feb1261e1ad512c0ba216` |
| `exact_d5_verify/verify_cert_cleanroom.cpp` | `73,361` | `1a190e6043fbdfdbcbdde9740e52f09fcf59e4c14f0979f5d8b9f70bb242e0ab` |
| `exact_d5_cpp/cert_d5_exact/manifest.txt` | `22,222` | `e9d459d853fcc1f49be7f41936c56920edbcc35c43d4624c9235ea85e9c7d580` |
| `exact_d5_cpp/cert_d5_exact/root_tree.bin` | `1,560` | `d6ff1560818236ff3707d027725150f2dd631c55cca29d71baa5e2a726ea26ec` |
| `exact_d5_cpp/cert_d5_exact/shard_00000..00151.bin` (concatenated raw bytes) | `15,584,832` | `053207c4933fa8667e65a8581f407c2e7ac087ad0f11281e8b7c225932a4f412` |
| `theory/witness_d5_exact.json` | `6,553` | `04e11627453ac7f080fb95cdd9d42480076ac4166d4932529a3cdd19406a5bd4` |

**Negative tamper rejection suites (27/27 hard-failed across all independent pipelines):**
- **Clean-room C++20 full-replay tampers (8/8 rejected, exit code `1`):** (C1) single bit-flip in `shard_00001.bin` (`0x16 -> 0x17`, rejected at `LEAF_LAGRANGIAN_13D`); (C2) lowered target $328125/32768 - 10^{-6}$ in `manifest.txt` (rejected by `loc9` target gate); (C3) same-size semantic leaf mutation `10 ff -> 10 00` in `shard_00012.bin` (rejected by `LEAF_INFEAS_4D`); (C4) replacing `0x11` with valid-syntax `0x18 0x00` in `shard_00012.bin` (rejected by `loc9` containment); (C5) 1-byte truncation of `shard_00002.bin` (rejected by EOF check); (C6) 1 trailing `0x00` byte appended to `shard_00012.bin` (rejected by unconsumed-bytes check); (C7) `LOCAL_AMP 0` in `manifest.txt` (rejected at `loc9`); (C8) forged shard-0 box coordinate `lo[0] += 1` in `manifest.txt` (rejected because `root_tree.bin` derived box disagrees with manifest).
- **Clean-room pure-Python tampers (6/6 rejected):** lowered target on `loc9`, expanded $1/16$ local box (Gate B negative `g32 = -6153612907/657370183680`), perturbed $\lambda_0 + 1/1000$ (2 nonzero polynomial terms), perturbed `0x17` Lagrangian weights (`dH_0/dx_0 = 3125/393216 != 0`), flipped byte in `shard_00001.bin`, and invalid `0x13` leaves ($z_5 = 0$ and bogus vector).
- **Producer local-box certifier tampers (6/6 rejected in `certify_wide_local_box.py`):** isotropic $1/16$ box, corrupted $\lambda_0$, too-tight Gate C ($1/64$), too-tight Gate D ($1/64$), tightened complement ratio $43/32 - 1/100$, and perturbed $\mu_{5,4}^* = -1/3 + 1/100$.
- **Prover self-test & certificate tampers (7/7 rejected in `prove_d5_exact.cpp` under ASan+UBSan):** Li 4D with local boxes disabled (`368` unresolved), 5D target $10013579/1000000 < T_5$ (`1,357` unresolved), 5D target $T_5$ with local boxes disabled (`776` unresolved), 5D tail tamper $9/1$ (tails fail + `1,448` unresolved), plus 3/3 certificate replay tampers (lowered target, `--verify-no-local`, and 1-bit flip at last byte of `shard_00000.bin`).

*(Archival note on earlier intermediate 9D-only upper bounds: Before developing the 13D proof tree and wide local boxes, we established the intermediate 9D-only dual-verified upper bound $D_5 < 209/20 = 10.45$ via `theory/prove_d5_upper_psi9plus.py` [`2,516,751` boxes / `265.902 s`] and `verify_ub_cpp/prove_d5_ub.cpp` [`3,779,140` boxes / `7.490 s`], plus single-checker $D_5 < 2089/200 = 10.445$ [`6,439,547` boxes / `12.604 s`]. Those intermediate bounds are now completely superseded by Theorem 1.)*

---

## 7. Higher-Dimensional Consequences ($n \ge 6$): Cascades, Coupling, and Exact Lower Bounds

### 7.1 Corollary 1: Sharpened Analytic Upper Bounds for $n \ge 6$

Adapting the recursive prefix-suffix upper-bound method of Porter–Dable-Heath–Ling (*Res. Number Theory* 10:65, 2024, doi:10.1007/s40993-024-00554-1, Theorem 3, p. 10; preprint `arXiv:2208.11092v1`, Theorem 3) and Lagarias–Lenstra–Schnorr (1990, Theorems 2.1 and 2.3) by splitting after the 5-dimensional HKZ prefix $B_5$ and substituting Theorem 1 ($D_5 = 328125/32768$) sharpens the upper bound for every dimension $n \ge 6$:

**Corollary 1 (General-$n$ Upper Bound from $D_5 = 328125/32768$).** *For every integer $n \ge 6$,*
$$D_n \;\le\; \frac{328125}{32768}\,\gamma_{n-5}^{n-5}\prod_{i=6}^n \left(\frac{i}{4} + \frac{97}{48}\right).$$
*In particular, using $\gamma_1^1 = 1$, $\gamma_2^2 = 4/3$, and $\gamma_3^3 = 2$:*
$$D_6 \;\le\; \frac{18484375}{524288} \;\le\; 35.256148, \qquad D_7 \;\le\; \frac{3345671875}{18874368} \;\le\; 177.260075, \qquad D_8 \;\le\; \frac{645714671875}{603979776} \;\le\; 1069.099824.$$

*Proof.* Let $B = (\mathbf{b}_1, \ldots, \mathbf{b}_n)$ be any $n$-dimensional HKZ-reduced basis ($n \ge 6$).
1. The 5D prefix $B_5 = (\mathbf{b}_1, \ldots, \mathbf{b}_5)$ is HKZ-reduced (since $\mathbf{b}_i^* \in \pi_i(\Lambda(B_5)) \subseteq \pi_i(\Lambda(B))$ for $i \le 5$), so $\Delta(B_5) \le D_5 = 328125/32768$ by Theorem 1.
2. Let $\Lambda_6 := \pi_6(\Lambda(B))$ (rank $n - 5$), whose basis $(\pi_6(\mathbf{b}_6), \ldots, \pi_6(\mathbf{b}_n))$ is HKZ-reduced with $d_6 = \lambda_1(\Lambda_6)^2 \le \lambda_{i-5}(\Lambda_6)^2$ for $6 \le i \le n$. Chaining the classical 2D and 3D KZ inequalities ($d_k \le \frac{4}{3} d_{k+1}$, $d_k \le \frac{3}{2} d_{k+2}$) gives:
   $$d_5 \le \frac{4}{3} d_6,\qquad d_4 \le \frac{3}{2} d_6,\qquad d_3 \le \frac{4}{3} d_4 \le 2 d_6,\qquad d_2 \le \frac{3}{2} d_4 \le \frac{9}{4} d_6,\qquad d_1 \le \frac{3}{2} d_3 \le 3 d_6,$$
   with sum $\sum_{j=1}^5 d_j \le \left(3 + \frac{9}{4} + 2 + \frac{3}{2} + \frac{4}{3}\right) d_6 = \frac{121}{12} d_6$.
3. For each $6 \le i \le n$, Pythagoras, $|\mu_{i,j}| \le 1/2$, Lagarias–Lenstra–Schnorr (1990, Theorem 2.1, p. 336) on $\Lambda_6$, and $d_6 \le \lambda_{i-5}(\Lambda_6)^2$ yield
   $$\|\mathbf{b}_i\|^2 = \|\pi_6(\mathbf{b}_i)\|^2 + \sum_{j=1}^5 \mu_{i,j}^2 d_j \le \frac{(i-5)+3}{4}\lambda_{i-5}(\Lambda_6)^2 + \frac{1}{4}\cdot\frac{121}{12} d_6 \le \left(\frac{i}{4} + \frac{97}{48}\right)\lambda_{i-5}(\Lambda_6)^2.$$
4. Multiplying over $i = 6, \ldots, n$, dividing by $\det(\Lambda_6)^2 = \prod_{i=6}^n d_i$, and applying Minkowski's second theorem $\prod_{k=1}^{n-5}\lambda_k(\Lambda_6)^2 \le \gamma_{n-5}^{n-5}\det(\Lambda_6)^2$ (Lagarias–Lenstra–Schnorr 1990, proof of Theorem 2.3, p. 340) gives the stated inequality. Evaluating at $n = 6$ ($\frac{169}{48}$), $n = 7$ ($\frac{4}{3}\cdot\frac{169}{48}\cdot\frac{181}{48}$), and $n = 8$ ($2\cdot\frac{169}{48}\cdot\frac{181}{48}\cdot\frac{193}{48}$) in exact rational arithmetic gives the listed bounds. $\square$

*(For comparison, splitting after $B_4$ with Li's $D_4 = 4375/1024$ yields the weaker $D_4$-based cascade $D_n \le \frac{4375}{1024}\gamma_{n-4}^{n-4}\prod_{i=5}^n (\frac{i}{4} + \frac{73}{48})$ for $n \ge 5$, giving $D_5 \le 581875/49152 \le 11.838278$.)*

| Dim $n$ | Dual-Verified Lower Bound (Sec. 7.4) | **Corollary 1 ($D_5 = 328125/32768$)** | Earlier 9D Cascade ($209/20$) | $D_4$-Based Cascade ($4375/1024$) | Porter–Dable-Heath–Ling (2024, Thm. 3) | Enclosure Width (Cor. 1 $-$ LB) |
|---:|---|---|---|---|---|---|
| **6** | $\dfrac{7551193}{262144} \ge 28.805515$ | **$\dfrac{18484375}{524288} \le 35.256148$** | $\dfrac{35321}{960} \le 36.792709$ | $\dfrac{84371875}{1769472} \le 47.681950$ | $\dfrac{5081375}{82944} \le 61.262720$ | $\dfrac{3381989}{524288} \approx 6.450632$ |
| **7** | $\dfrac{339803685}{3670016} \ge 92.589156$ | **$\dfrac{3345671875}{18874368} \le 177.260075$** | $\dfrac{6393101}{34560} \le 184.985562$ | $\dfrac{13246384375}{56623104} \le 233.939566$ | $\dfrac{360777625}{995328} \le 362.471090$ | $\dfrac{11186770465}{132120576} \approx 84.670918$ |
| **8** | $\dfrac{84611117565}{244056064} \ge 346.687216$ | **$\dfrac{645714671875}{603979776} \le 1069.099824$** | $\dfrac{1233868493}{1105920} \le 1115.694167$ | $\dfrac{2238638959375}{1358954496} \le 1647.324444$ | $\dfrac{27779877125}{11943936} \le 2325.856161$ | $\dfrac{406216344645865}{562305171456} \approx 722.412607$ |

Relative to the $D_4$-based cascade, Corollary 1 reduces the upper bound by $175896875/14155776 \approx 12.425802$ at $n = 6$, $1604684375/28311552 \approx 56.679492$ at $n = 7$, and $3143123790625/5435817984 \approx 578.224620$ at $n = 8$; relative to our earlier $209/20$ 9D cascade, the additional reductions are $12084007/7864320 \approx 1.536561$ ($n=6$), $2187205267/283115520 \approx 7.725487$ ($n=7$), and $422130616531/9059696640 \approx 46.594343$ ($n=8$).

### 7.2 Theorem 5: Prefix-Suffix Coupling Construction ($P_r \ltimes S_s$)

Generalizing the coupled-block construction $B_{r,s}$ of Zhixing Li (`arXiv:2608.22943v2`, Proposition 3.3, pp. 5–6), which couples the all-half unit-GSO block $A_r$ with a Hanrot–Stehlé block $C_s$, yields an exact composition rule for arbitrary HKZ-reduced prefixes and suffixes:

**Theorem 5 (Prefix-Suffix Coupling).** *Let $P_r$ be any $r$-dimensional HKZ-reduced basis with $d_i(P_r) \le 1$ for all $1 \le i \le r$, and let $S_s$ be any $s$-dimensional HKZ-reduced basis scaled to $d_1(S_s) = 1$, with basis vectors $\mathbf{u}_1, \ldots, \mathbf{u}_s$. Form the $(r+s)$-dimensional basis $P_r \ltimes S_s$ by placing $P_r$ and $S_s$ in orthogonal subspaces and setting all cross-block Gram–Schmidt coefficients to $\mu_{r+j, i} = -1/2$ ($1 \le i \le r$, $1 \le j \le s$). Then $P_r \ltimes S_s$ is HKZ-reduced with exact squared orthogonality defect*
$$\Delta(P_r \ltimes S_s) = \Delta(P_r)\cdot \Delta(S_s)\cdot \prod_{j=1}^s \left(1 + \frac{\sum_{i=1}^r d_i(P_r)}{4\|\mathbf{u}_j\|^2}\right).$$

*Proof.* Size reduction holds because $P_r, S_s$ are size-reduced and $|\mu_{r+j,i}| = 1/2$. For projected SVP at levels $k > r$, the projected lattice is $\pi_{k-r}(\Lambda(S_s))$, which is HKZ-reduced. For $1 \le k \le r$, any nonzero lattice vector $\mathbf{v}$ with zero $S_s$-part satisfies $\|\pi_k(\mathbf{v})\|^2 \ge d_k(P_r)$ since $P_r$ is HKZ-reduced; any vector with nonzero $S_s$-part has $\|\pi_k(\mathbf{v})\|^2 \ge \|\pi_{r+1}(\mathbf{v})\|^2 \ge d_1(S_s) = 1 \ge d_k(P_r)$. The defect formula follows from $\|\mathbf{b}_{r+j}\|^2 = \|\mathbf{u}_j\|^2 + \frac{1}{4}\sum_{i=1}^r d_i(P_r)$ and $\det(\Lambda(P_r \ltimes S_s))^2 = \det(\Lambda(P_r))^2 \det(\Lambda(S_s))^2$. $\square$

Specializing Theorem 5 recovers $D_5^* = A_1 \ltimes D_4 = 625/64$, yields dual-verified $A_1 \ltimes E_6 = 15625/192 \approx 81.380208$ ($n = 7$) and $A_1 \ltimes E_7 = 78125/256 = 305.17578125$ ($n = 8$, exceeding $E_8$'s $\gamma_8^8 = 256$), and extends to $A_r \ltimes E_8$ for $n \ge 9$.

### 7.3 Computational Result 1a: Finite Family A ($4 \le n \le 11$) and Exact Failure for $n \ge 12$

Attempting to extrapolate the $A_3$-tail geometry of Theorem 2 by setting $r_1 = 1$, $r_2 = 4/5$, $r_{2+t} = \frac{4}{5}\frac{t+1}{2t}$ ($1 \le t \le n - 2$), $\mu_{2,1} = -1/2$, and for $1 \le s \le n - 2$, $\mu_{2+s,1} = 1/2$, $\mu_{2+s,2} = -1/2$, $\mu_{2+s,2+t} = -1/(t+1)$ ($1 \le t < s$), gives basis norms $\|\mathbf{b}_i\|^2 = 5/4$ ($i \ge 3$) via the telescoping identity $\frac{s+1}{2s} + \frac{1}{2}\sum_{t=1}^{s-1}(\frac{1}{t} - \frac{1}{t+1}) = 1$ and closed-form defect
$$\Delta\!\left(B_n^{(A)}\right) = \frac{21}{16(n-1)}\left(\frac{25}{8}\right)^{n-2}.$$
At $n = 4$ and $n = 5$, $\pi_3(B_n^{(A)})$ is isometric to $A_2$ and $A_3$ respectively; for $n \ge 6$, however, the tail $\pi_3(B_n^{(A)})$ is not isometric to $A_{n-2}$ (for example, at $n = 6$ the projected Gram matrix has off-diagonal entry $1/6$). Moreover, **Family A is not HKZ-reduced for any $n \ge 12$**: for every $n \ge 5$, the difference vector $\mathbf{b}_n - \mathbf{b}_{n-1}$ cancels in coordinates $j = 1, \ldots, n-2$ (since $\mu_{n,j} = \mu_{n-1,j}$) and has exact squared norm
$$Q_1(\mathbf{b}_n - \mathbf{b}_{n-1}) = \left(-1 - \frac{1}{n-2}\right)^2 r_{n-1} + r_n = \frac{2}{5}\frac{n-1}{n-2}\!\left(\frac{n-1}{n-3} + 1\right) = \frac{4(n-1)}{5(n-3)}.$$
This equals $1$ at $n = 11$ (tight) and satisfies $Q_1(\mathbf{b}_n - \mathbf{b}_{n-1}) < 1 = r_1$ for every $n \ge 12$ (giving $44/45 < 1$, deficit $1/45$, at $n = 12$). Dual zero-float verification on `theory/family_a_n4_to_n12.json` (`verify_py/verify_hkz.py --suite` and `verify_cpp/verify_hkz --check-expected`, including ASan+UBSan, `< 1 s`) confirms that $B_n^{(A)}$ is HKZ-reduced for every $4 \le n \le 11$ and fails at $n = 12$:

| $n$ | Exact $\Delta(B_n^{(A)})$ | Decimal ($\approx$) | $Q_1(\mathbf{b}_n - \mathbf{b}_{n-1})$ | Dual-Verified HKZ Status |
|---:|---|---:|---:|---|
| 4 | $4375/1024$ | $\approx 4.272461$ | — | Verified HKZ (Li $D_4$) |
| 5 | $328125/32768$ | $\approx 10.013580$ | $8/5$ | Verified HKZ (Theorem 1) |
| 6 | $1640625/65536$ | $\approx 25.033951$ | $4/3$ | Verified HKZ ($> \gamma_6^6 = 64/3$) |
| 7 | $68359375/1048576$ | $\approx 65.192580$ | $6/5$ | Verified HKZ ($> \gamma_7^7 = 64$) |
| 8 | $732421875/4194304$ | $\approx 174.622983$ | $28/25$ | Verified HKZ ($< \gamma_8^8 = 256$) |
| 9 | $128173828125/268435456$ | $\approx 477.484718$ | $16/15$ | Verified HKZ |
| 10 | $1068115234375/805306368$ | $\approx 1326.346440$ | $36/35$ | Verified HKZ |
| 11 | $16021728515625/4294967296$ | $\approx 3730.349363$ | $1$ | Verified HKZ (tight at $\mathbf{b}_{11} - \mathbf{b}_{10}$) |
| 12 | $2002716064453125/188978561024$ | $\approx 10597.583417$ | $44/45 < 1$ | **Not HKZ** (level-1 violation $\mathbf{b}_{12} - \mathbf{b}_{11}$, rejected `rc=1`) |

### 7.4 Computational Result 1b: Dual-Verified $D_6$–$D_8$ Lower Bounds and Row-Level Even/Odd Alternation

A 20-variable 6D numerical scout (15,362 runs in `search/stress_and_6d.json`) located an all-half 6D double-prepend of Li's $D_4$ basis (`D6_double_prepend_allhalf`) exceeding both Family A and direct appends to our 5D witness. Iteratively extending this 6D basis revealed an even/odd alternation in the *newly appended row* between all-half boundary rows ($n = 4, 6, 8$) and single-interior-$\mu$ rows ($n = 5, 7$); in particular, the $n = 8$ witness (`D8_from_D7_append`) appends an all-half eighth row while retaining the inherited interior entry $\mu_{7,6} = -1/3$ (`27/28` half entries overall). All **12** exact rational witnesses in `theory/family_d6_d8_witnesses.json` are dual-verified by both zero-float Python and C++20 verifiers with zero violations:

| Dim $n$ | $\gamma_n^n$ | Li Lemma 3.1 $A_n$ | Family A $\Delta(B_n^{(A)})$ | Best Dual-Verified Witness (`family_d6_d8_witnesses.json`) | Decimal $\Delta$ | Absolute Gain over $\gamma_n^n$ | Boundary vs. Interior Structure |
|---:|---:|---:|---:|---|---:|---:|---|
| 4 | $4$ | $3.28125$ | $4375/1024$ | $4375/1024$ (Li Thm. 1.2) | $\approx 4.272461$ | $+279/1024 \approx +0.272461$ | All-half (6/6) |
| **5** | **$8$** | **$6.5625$** | **$328125/32768$** | **$328125/32768$ (`witness_d5_exact.json`)** | **$\approx 10.013580$** | **$+65981/32768 \approx +2.013580$** | **Interior $\mu_{5,4} = -1/3$ (9/10 half)** |
| **6** | **$64/3$** | **$14.765625$** | **$1640625/65536$** | **$7551193/262144$ (`D6_double_prepend_allhalf`)** | **$\ge 28.805515$** | **$+5876363/786432 \approx +7.472182$** | **All-half (15/15); $r=(1,\frac{21}{25},\frac{4}{5},\frac{16}{25},\frac{16}{25},\frac{12}{25})$, $\mu_{6,2}=+\frac{1}{2}$** |
| **7** | **$64$** | **$36.9140625$** | **$68359375/1048576$** | **$339803685/3670016$ (`D7_from_D6_append_A3`)** | **$\ge 92.589156$** | **$+104922661/3670016 \approx +28.589156$** | **Interior $\mu_{7,6} = -1/3$ (20/21 half); appends $r_7 = \frac{7}{15}$** |
| **8** | **$256$** | **$\approx 101.513672$** | **$732421875/4194304$** | **$84611117565/244056064$ (`D8_from_D7_append`)** | **$\ge 346.687216$** | **$+22132765181/244056064 \approx +90.687217$** | **All-half row 8, retains $\mu_{7,6} = -1/3$ (27/28 half); appends $r_8 = \frac{133}{300}$** |

Additional dual-verified witnesses in `theory/family_d6_d8_witnesses.json` include `D6_champion_append` ($28546875/1015808 \approx 28.102629$), `D6_A1_x_D5_champion` ($219375/8192 = 26.7791748046875$), `D7_champion_append2` ($827859375/9224192 \approx 89.748715$), `D7_A1_x_E6` ($15625/192 \approx 81.380208$), `D8_champion_A1_x_D7` ($190198125/576512 \approx 329.911823$), and `D8_A1_x_E7` ($78125/256 = 305.17578125$). For $n \le 8$, these witnesses exceed both $\gamma_n^n$ and Li's Proposition 3.4 finite-$n$ lower bound $F_n(r)$ (`arXiv:2608.22943v2`, Eq. (3.6)), where the factor $e^{-6(s-1)}$ suppresses $s \ge 2$ at small dimensions. As $n \to \infty$, Li's asymptotic law $\log D_n = 2n\log n - n\log\log n + O(n)$ (`arXiv:2608.22943v2`, Theorem 1.1) grows super-exponentially faster than fixed-suffix coupled families ($A_r \ltimes E_8$ grows as $O(n!/4^n)$).

---

## 8. Scope, Limitations, Verification Commands, and AI Disclosure

### 8.1 Scope and Limits

1. **Scope of the Lean 4 formalization:** `lean/HKZ5/` formally verifies only Theorem 2 ($D_5 \ge 328125/32768$ and $328125/32768 > 625/64 > 8$). The global upper bound and uniqueness proof (Theorems 1, 3, and 4; Lemmas 1–4; `EXACT_D5_CERT_V1` certificate replay), Corollary 1, Theorem 5, and Computational Result 1 are not formalized in Lean 4.
2. **External theorem dependencies:** As detailed in Section 1.2, the global upper bound in Theorem 1 relies on $D_2 = 4/3$ and $D_3 = 25/12$ (Porter–Dable-Heath–Ling 2024, Theorem 2) and $D_4 = 4375/1024$ (Li `arXiv:2608.22943v2`, Theorem 1.2), and Corollary 1 additionally relies on Lagarias–Lenstra–Schnorr (1990, Theorems 2.1, 2.3) and exact $\gamma_k^k$ ($k \le 8$). None of these external theorems are re-proved globally here (though Gate A of Theorem 3 re-proves $\Delta(B_4) \le 4375/1024$ locally on each absorption box, and `prove_d5_exact` calibrates $D_4 \le 4375/1024$).
3. **Coverage of the two independent certificate verifiers:** Clean-room C++20 (`exact_d5_verify/verify_cert_cleanroom.cpp`, at independent $2^{44}$ outward-rounded dyadic scale with exact `__int128`/`U256`) replays **all** `4,776,505` nodes and **all** `2,383,620` leaves under both `-O3` and ASan/UBSan (matching `prove_d5_exact --verify-cert` at $2^{30}$). Clean-room pure-Python `Fraction` (`exact_d5_verify/verify_rules_and_local_py.py`) independently verifies all symbolic identities, all 32 sign corners, all 3 Stage 0 tails, all 4 local boxes and the 2D complement, the full structure/EOF/SHA-256 of all 154 certificate files, all `168` root leaves, all `80` `loc9` leaves, all `787` `loc13` leaves, and a stratified exact-`Fraction` sample totaling `4,731` of the `2,383,620` leaves rather than replaying all 2.38 million leaves in interpreted Python.
4. **Prose-verified steps:** The proofs of Lemmas 1–4, Theorem 3(c)–(d), Corollary 1, and Theorem 5 are mathematical arguments checked on paper and audited in `exact_d5_verify/CLEANROOM_AUDIT.md`, while all algebraic polynomial identities, corner bounds, and complement covers they depend on are machine-checked in zero-float code.
5. **Higher dimensions ($n \ge 6$):** Exact values of $D_6, D_7, D_8$ remain open; our proved enclosures are $D_6 \in [7551193/262144, 18484375/524288]$, $D_7 \in [339803685/3670016, 3345671875/18874368]$, and $D_8 \in [84611117565/244056064, 645714671875/603979776]$. Family A fails HKZ for every $n \ge 12$.
6. **Unread secondary sources:** Classical works marked `[unread]` in Section 2.2 (Korkine–Zolotareff 1873, Hermite 1850, Schnorr 1987, Schnorr 1994, Conway–Sloane 1999, Martinet 2003, and Novikova's tables) were not read directly and are cited only through the read primary papers listed in Section 9.
7. **Prior-work coverage:** The four-index literature search in Section 2.1 reflects arXiv, OpenAlex, Zenodo, and web indexing as of `2026-12-03` and is not a claim of priority.

### 8.2 Reproducible Verification Commands

All commands below are run from the package root containing `exact_d5_theory/`, `exact_d5_cpp/`, `exact_d5_verify/`, `theory/`, `verify_py/`, `verify_cpp/`, `verify_ub_cpp/`, and `lean/`. Observed runtimes were measured on Apple Silicon (Apple M5 Max, 18 cores, `arm64-apple-darwin27.2.0`, Apple Clang 21.0.0, Python 3.9.6, Lean `v4.34.1`).

1. **Clean-room C++20 full `EXACT_D5_CERT_V1` certificate replay (`exact_d5_verify/verify_cert_cleanroom.cpp`, zero floats, $2^{44}$ dyadic + exact `__int128`/`U256`):**
   ```bash
   c++ -std=c++20 -O3 -Wall -Wextra -Werror -pthread exact_d5_verify/verify_cert_cleanroom.cpp -o /tmp/verify_cert_cleanroom_O3
   /tmp/verify_cert_cleanroom_O3 exact_d5_cpp/cert_d5_exact
   c++ -std=c++20 -O1 -g -fsanitize=address,undefined -fno-omit-frame-pointer -Wall -Wextra -Werror -pthread exact_d5_verify/verify_cert_cleanroom.cpp -o /tmp/verify_cert_cleanroom_asan
   /tmp/verify_cert_cleanroom_asan exact_d5_cpp/cert_d5_exact
   ```
   Expected output: exit code `0`, `Target : 328125/32768`, `Encoded nodes : 4776505`, `Total leaves : 2383620`, `KZ-infeas shortcuts in Psi: 0`, SHA-256 digests matching Section 6.3 (`19.439 s` under `-O3`, `39.479 s` under ASan+UBSan on 18 threads; verbatim log `exact_d5_verify/CLEANROOM_LOG.txt`). Negative checks `--override-target 5126952613/512000000` and `--disable-local-amp` exit with status `1`.

2. **Clean-room pure-Python exact `Fraction` verifier (`exact_d5_verify/verify_rules_and_local_py.py`, stdlib only, zero floats, `13.360 s`):**
   ```bash
   python3 exact_d5_verify/verify_rules_and_local_py.py
   ```
   Expected output: exit code `0`, AST zero-float check, 8-copy witness, 3 tails, 4D/5D symbolic identities, 32 sign corners, `B9_abs` (51-box 2D complement) + 3 wide 13D boxes, 8-copy `0x17` stationarity, full 154-file structural/SHA-256 audit, `4,731` stratified leaves verified, and 6/6 tamper rejections (`exact_d5_verify/CLEANROOM_LOG.txt`).

3. **Independent pure-Python wide local-box & 9D/13D absorption certifier (`exact_d5_theory/certify_wide_local_box.py`, stdlib only, zero floats, `0.407 s`):**
   ```bash
   python3 exact_d5_theory/certify_wide_local_box.py
   ```
   Expected output: exit code `0`, AST zero-float check, 12/12 symbolic identities, 32 sign corners, `B9_abs` (97-box 2D complement) + `B13_WideD`/`B13_WideC`/`B13_Isotropic_1_20`, and 6/6 negative tamper rejections (`exact_d5_theory/certify_wide_local_box_log.txt`).

4. **Global 9D$\to$13D prover self-test, direct run, and zero-search certificate self-replay (`exact_d5_cpp/prove_d5_exact.cpp`, zero floats):**
   ```bash
   clang++ -std=c++20 -O3 -Wall -Wextra -Werror -pthread exact_d5_cpp/prove_d5_exact.cpp -o /tmp/prove_d5_exact
   clang++ -std=c++20 -O1 -g -fsanitize=address,undefined -Wall -Wextra -Werror -pthread exact_d5_cpp/prove_d5_exact.cpp -o /tmp/prove_d5_exact_san
   /tmp/prove_d5_exact_san --threads 16 --self-test
   /tmp/prove_d5_exact --threads 18 --local-amp --prove 328125/32768
   /tmp/prove_d5_exact --threads 18 --verify-cert exact_d5_cpp/cert_d5_exact
   /tmp/prove_d5_exact_san --threads 16 --verify-cert exact_d5_cpp/cert_d5_exact
   ```
   Expected output: exit code `0`, direct run `Status: CERTIFIED | elapsed: 9646 ms | leaves: 834814 | unresolved: 0`, certificate replay `Verdict: VERIFIED_PASS | nodes: 4776505 | leaves: 2383620 | bytes: 15586392` (`2.172 s` `-O3`, `2.689 s` ASan+UBSan; verbatim log `exact_d5_cpp/PROVER_RUN_LOG.txt`). Tamper flags `--verify-target 10013579/1000000` and `--verify-no-local` exit with status `1`.

5. **Exact Python & C++20 HKZ witness verifiers (`verify_py/verify_hkz.py`, `verify_cpp/verify_hkz.cpp`, zero floats, `< 1 s` each):**
   ```bash
   python3 verify_py/verify_hkz.py --self-test
   python3 verify_py/verify_hkz.py --suite theory/controls_and_tampers.json
   python3 verify_py/verify_hkz.py --beat 625/64 theory/witness_d5_exact.json
   python3 verify_py/verify_hkz.py --suite theory/family_d6_d8_witnesses.json
   python3 verify_py/verify_hkz.py --suite theory/family_a_n4_to_n12.json
   clang++ -std=c++20 -O3 -Wall -Wextra -Werror verify_cpp/verify_hkz.cpp -o /tmp/verify_hkz
   /tmp/verify_hkz --self-test && /tmp/verify_hkz --builtin-positive
   /tmp/verify_hkz theory/controls_and_tampers.json --check-expected
   /tmp/verify_hkz theory/witness_d5_exact.json
   /tmp/verify_hkz theory/family_d6_d8_witnesses.json --check-expected
   /tmp/verify_hkz theory/family_a_n4_to_n12.json --check-expected
   ```
   Expected output: exit code `0`, `Delta(B) [exact] = 328125/32768`, `violations=0`, Bareiss determinant and 3-way $\Delta$ match, and exit code `1` on tamper entries or `FamilyA_n12_fails_HKZ` (`verify_py/VERIFICATION_LOG_PY.txt`, `verify_cpp/VERIFICATION_LOG_CPP.txt`).

6. **Lean 4 build and programmatic axiom audit (`lean/`, `9.17 s` build + `20.74 s` audit):**
   ```bash
   export PATH="$HOME/.elan/bin:$PATH"
   cd lean
   rm -rf .lake/build && lake build
   lake env lean --run scripts/AuditAxioms.lean HKZ5
   ```
   Expected output: `Build completed successfully`, `Union of all axioms across HKZ5.*: [Classical.choice, Quot.sound, propext]`, `Non-standard axioms: []`, `Forbidden transitive constants ...: []`, exit code `0` (`lean/LEAN_AUDIT_LOG.txt`).

7. **Archival narrow-box and 9D-only intermediate verifiers (`theory/`, `verify_ub_cpp/`):**
   ```bash
   python3 theory/prove_5d_lemma44_local.py
   python3 theory/prove_d5_upper_psi9plus.py --self-test --workers 16 --timeout 360 209/20
   clang++ -std=c++20 -O3 -Wall -Wextra -Werror -pthread verify_ub_cpp/prove_d5_ub.cpp -o /tmp/prove_d5_ub
   /tmp/prove_d5_ub --self-test --psi9-plus --prove 209/20 --prove 2089/200
   ```
   Expected output: exit code `0`, `0` unresolved (`theory/lemma44_local_log.txt`, `theory/d5_upper_psi9plus_proof_log.txt`, `verify_ub_cpp/UB_VERIFICATION_LOG_CPP.txt`).

### 8.3 AI Disclosure

Text and code were produced with substantial help from AI systems; the author directed the work.

---

## 9. References

1. **Zhixing Li (2026).** *Orthogonality Defects of HKZ-Reduced Bases*. `arXiv:2608.22943v2` (v1 2026-08-24; v2 2026-10-12). [Read in full.]
2. **Zhixing Li (2026).** *The Exact Value of the Rankin Number $\gamma_{5,2}$*. `arXiv:2611.30885v1` (2026-11-23). [Abstract read.]
3. **C. Porter, E. Dable-Heath, and C. Ling (2024).** *A new bound for the orthogonality defect of HKZ reduced lattices*. Research in Number Theory 10:65, doi:10.1007/s40993-024-00554-1 (preprint `arXiv:2208.11092v1`, 2022). [Read in full: both published PDF and preprint LaTeX.]
4. **J. C. Lagarias, H. W. Lenstra, Jr., and C. P. Schnorr (1990).** *Korkin–Zolotarev bases and successive minima of a lattice and its reciprocal lattice*. Combinatorica 10(4), 333–348, doi:10.1007/BF02128669. [Read in full.]
5. **J. Wen and X.-W. Chang (2019).** *On the KZ Reduction*. IEEE Transactions on Information Theory 65(3), 1921–1935, doi:10.1109/TIT.2018.2868945, `arXiv:1702.08152v2`. [Read in full.]
6. **J. Wen, X.-W. Chang, and J. Weng (2019).** *Improved Upper Bounds on the Hermite and KZ Constants*. `arXiv:1904.09395v1`. [Read in full.]
7. **J. Wen and X.-W. Chang (2022).** *Sharper bounds on four lattice constants*. Designs, Codes and Cryptography 90, doi:10.1007/s10623-022-01048-w, `arXiv:2204.08021v1`. [Read in full.]
8. **G. Hanrot and D. Stehlé (2008).** *Worst-Case Hermite–Korkine–Zolotarev Reduced Lattice Bases*. `arXiv:0801.3331v2`. [Read in full.]
9. **P. Q. Nguyen and D. Stehlé (2009).** *Low-dimensional lattice basis reduction revisited*. ACM Transactions on Algorithms 5(4), Art. 46, doi:10.1145/1597036.1597050. [Read in full.]
10. **S. Kim and A. Venkatesh (2018).** *The Behavior of Random Reduced Bases*. International Mathematics Research Notices 2018(20), 6442–6480, doi:10.1093/imrn/rnx074, `arXiv:1608.00767v1`. [Read in full.]
11. **C. Porter (2023).** *Strongly Reduced Lattice Bases*. `arXiv:2304.12135v2`. [Read in full.]
12. **S. Lyu and C. Ling (2017).** *Boosted KZ and LLL Algorithms*. IEEE Transactions on Signal Processing 65(18), 4784–4796, doi:10.1109/TSP.2017.2708020, `arXiv:1703.03303v4`. [Read in full.]
13. **S. Regavim (2021).** *Minkowski bases, Korkin–Zolotarev bases and successive minima*. `arXiv:2106.03183v2`. [Read in full.]
14. **A. Korkine and G. Zolotareff (1873).** *Sur les formes quadratiques*. Mathematische Annalen 6, 366–389, doi:10.1007/BF01442795. [Unread; cited via Lagarias–Lenstra–Schnorr (1990), Porter–Dable-Heath–Ling (2024), and Li (`arXiv:2608.22943v2`).]
15. **C. Hermite (1850).** *Extraits de lettres de M. Ch. Hermite à M. Jacobi sur différents objets de la théorie des nombres*. J. Reine Angew. Math. 40, 261–278, doi:10.1515/crll.1850.40.261. [Unread; cited via Lagarias–Lenstra–Schnorr (1990) and Li (`arXiv:2608.22943v2`).]
16. **C. P. Schnorr (1987).** *A hierarchy of polynomial time lattice basis reduction algorithms*. Theoretical Computer Science 53(2–3), 201–224, doi:10.1016/0304-3975(87)90064-8. [Unread; cited via Lagarias–Lenstra–Schnorr (1990) and Hanrot–Stehlé (`arXiv:0801.3331v2`).]
17. **C. P. Schnorr (1994).** *Block Reduced Lattice Bases and Successive Minima*. Combinatorics, Probability and Computing 3(4), 507–522, doi:10.1017/S0963548300001371. [Unread; cited via Hanrot–Stehlé (`arXiv:0801.3331v2`).]
18. **J. H. Conway and N. J. A. Sloane (1999).** *Sphere Packings, Lattices and Groups* (3rd ed.). Springer, doi:10.1007/978-1-4757-6568-7. [Unread; cited via Wen–Chang (`arXiv:1702.08152v2`) and Li (`arXiv:2608.22943v2`).]
19. **J. Martinet (2003).** *Perfect Lattices in Euclidean Spaces*. Springer, doi:10.1007/978-3-662-05167-2. [Unread; cited via Wen–Chang (`arXiv:1702.08152v2`) and Regavim (`arXiv:2106.03183v2`).]
