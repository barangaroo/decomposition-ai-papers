---
title: "An upper bound $K_G(4) \\le 1.538396970814$ for the order-four real Grothendieck constant via $H_4$-symmetric polytopes (computer-assisted)"
author: "Aditya Reddy Pullagurla (decomposition.ai)"
date: "2026-12-06 · doi:10.5281/zenodo.24889147 · Preprint, not peer reviewed"
---

# Abstract

We prove a certified upper bound on the order-four real Grothendieck constant,
$$K_G(4) \le 1.538396970814,$$
improving the previously best published rigorous upper bound $K_G(4) \le \pi/2 \approx 1.570796326795$ established by Krivine (1979) by at least $0.032399355980$. Combined with the exact certified lower bound $K_G(4) \ge 1.48579$ of Designolle, Vértesi, and Pokutta (2026, arXiv:2409.03739v4, Table 2b), this narrows the fully certified interval for $K_G(4)$ from $[1.485790, 1.570797]$ (width $0.085007$) to $[1.485790, 1.538397]$ (width $0.052607$); paired with the exact-denominator, numerical-numerator lower bound $K_G(4) \ge 1.486092$ of Márton, Bene, Diviánszky, and Vértesi (2026, arXiv:2611.22893v1, §4.1), the interval is $[1.486092, 1.538397]$.

The construction follows the finite-polytope shrinking and Frank–Wolfe local-polytope membership framework of Hirsch et al. (2017), Designolle et al. (2023/2026), and Designolle, Vértesi, and Pokutta (2026), lifted to the unit 3-sphere $S^3 \subset \mathbb{R}^4$ under the four-dimensional Coxeter group $H_4$ of order $14{,}400$. Every reflection generator $S_k \in H_4$ satisfies $2S_k \in \mathbb{Z}[\phi]^{4 \times 4}$ ($\phi = (1+\sqrt{5})/2$), allowing exact $\mathbb{Z}[\phi]$ representation of a family of $H_4$-invariant polytopes up to $m = 3{,}240$ antipodal pairs ($6{,}480$ vertices). Under $H_4 \times \mathbb{Z}_2^{\mathrm{swap}}$ (order $28{,}800$), the $3{,}240 \times 3{,}240 = 10{,}497{,}600$ entries of the Gram matrix collapse to $D = 1{,}048$ consistent signed orbits, with all $147{,}720$ inconsistent entries vanishing identically in exact $\mathbb{Z}[\phi]$. To certify the spherical inradius $\eta(P_4) \ge 0.993162778209$ ($\eta^2 \ge 0.986372304021$) without floating-point convex-hull or 3-manifold topological assumptions, we introduce an exact integer $\mathbb{Z}[\phi]$ binary space partition (BSP) cone-split certificate covering the single fundamental $H_4$ orthoscheme $\mathcal{C}$ with $6$ simplicial leaves (maximum depth $3$). All ten algebraic and structural reduction theorems—including $\mathbb{Z}[\phi]$ sign soundness, both-halfspace double-description cone-split soundness (covering the boundary $S_p = 0$ and $S_m = 0$ cases), simplicial cone inradius decomposition, the linear extreme-point principle on $[-1, 1]^n$, the two-sided polytope Grothendieck reduction, and $L_2$-ball residual absorption—are formalized in Lean 4.36 with zero `sorry`, zero `native_decide`, and standard axioms only. The numerical certificates are independently verified from raw algebraic seeds and raw $\pm 1$ deterministic strategies by three independently written checkers (standalone 128-bit $\mathbb{Z}[\phi]$ C99, 200-bit outward-rounded `python-flint` ball arithmetic, and 55-digit `mpmath` with exact rationals), plus $17$ adversarial mutation tests across all three verifiers (including negative-$v_0$ with sign-flipped strategies) that all exit nonzero. This preprint is not peer reviewed.

---

# 1. Introduction and prior work

For a real matrix $M \in \mathbb{R}^{m_1 \times m_2}$ and an integer $d \ge 1$, define
$$\mathrm{SDP}_d(M) = \max\left\{\sum_{x=1}^{m_1}\sum_{y=1}^{m_2} M_{xy}\langle a_x, b_y\rangle \;\Big|\; a_x, b_y \in S^{d-1}\right\},$$
where $S^{d-1} = \{u \in \mathbb{R}^d : \|u\|_2 = 1\}$ (so $S^0 = \{-1, +1\}$). The order-$d$ real Grothendieck constant (Grothendieck, 1953; Lindenstrauss and Pełczyński, 1968; Krivine, 1979) is
$$K_G(d) = \sup\left\{\frac{\mathrm{SDP}_d(M)}{\mathrm{SDP}_1(M)} \;\Big|\; m_1, m_2 \in \mathbb{N},\; M \in \mathbb{R}^{m_1 \times m_2},\; \mathrm{SDP}_1(M) > 0\right\},$$
with the infinite-dimensional constant $K_G = \lim_{d\to\infty} K_G(d)$.

Only $K_G(2) = \sqrt{2}$ is known exactly (Krivine, 1979). For $d = 3$, Acín, Gisin, and Toner (2006, arXiv:quant-ph/0606138v1), building on Tsirelson (1987), identified $K_G(3) = 1 / v_c^{\mathrm{PVM}}(\rho_v^{\mathrm{Wer}})$ with the reciprocal projective Bell-nonlocality visibility of two-qubit Werner states; certified published upper bounds progressed from $1.516247$ (Krivine, 1979) to $1.4644$ (Hirsch et al., 2017, arXiv:1609.06114v4), $1.4546$ (Designolle et al., 2023, arXiv:2302.04721v4), and $1.453435412225$ (Pullagurla, 2026, doi:10.5281/zenodo.24885517); an unpublished result of Porto et al. (2026), cited in Márton, Bene, Diviánszky, and Vértesi (2026, arXiv:2611.22893v1, §1), further reports $K_G(3) \le 1.44705$.

For $d = 4$, Krivine (1979) proved the analytical upper bound
$$K_G(4) \le \frac{\pi}{2} \approx 1.570796326795$$
(see also Briët, de Oliveira Filho, and Vallentin, 2014, arXiv:1011.1754v2, §5, which surveys Krivine's finite-rank bounds $K_G(2) = \sqrt{2}$, $K_G(3) \le 1.517$, and $K_G(4) \le \pi/2$). Subsequent improvements on upper bounds for the infinite-dimensional constant $K_G$ (Braverman, Makarychev, Makarychev, and Naor, 2013, arXiv:1103.6161v3) use Gaussian rounding and do not improve finite $d = 4$. The composition bound via $n = 2$ also fails to beat $\pi/2$: $K_G(4 \mapsto 2) \ge 9/8$ (Briët, Buhrman, and Toner, 2011, arXiv:0901.2009v1; Designolle, Vértesi, and Pokutta, 2026, arXiv:2409.03739v4, Table 3) forces $K_G(4 \mapsto 2) K_G(2) \ge \frac{9}{8}\sqrt{2} \approx 1.59099 > \pi/2$. On the lower-bound side, Diviánszky, Bene, and Vértesi (2017, arXiv:1707.04719v1) proved $K_G(3) < K_G(4)$, Designolle, Vértesi, and Pokutta (2026, arXiv:2409.03739v4, Table 2b) established the exact lower bound $K_G(4) \ge 1.48579$ (alongside a heuristic 120-cell candidate listed as $1.4996^*$ in Table 1 and $1.49956$ in Table 2a), and Márton, Bene, Diviánszky, and Vértesi (2026, arXiv:2611.22893v1, §4.1, Table 4) reported $K_G(4) \ge 1.486092$ on a $72 \times 360$ integer Bell matrix whose classical denominator $164{,}850{,}797$ is computed exactly by branch-and-bound while its vector-strategy numerator $q_4 \approx 2.449834 \times 10^8$ is evaluated numerically in floating-point arithmetic. Bene and Vértesi (2026, arXiv:2609.35399v1, Table 1) still list Krivine's $1.570796$ as the upper bound for $K_G(4)$.

We searched arXiv (`all:"Grothendieck constant"`, `all:"K_G(4)"`, and author queries for Designolle, Vértesi, Briët, Braverman, and Bene), a local listing of recent arXiv submissions, Zenodo (`site:zenodo.org`), and the web on 2026-12-06 (noting that the unauthenticated OpenAlex REST API returned HTTP 429 and the Zenodo REST API timed out on that date; recent 2026 arXiv upper-bound preprints such as arXiv:2608.11158v2, arXiv:2609.20074v1, arXiv:2610.10477v2, arXiv:2610.24417v1, and arXiv:2611.10961v1 all target the infinite-dimensional constant $K_G \in [1.773, 1.77987164]$). We found no earlier certified upper bound on $K_G(4)$ strictly smaller than $\pi/2$; this is not a claim of priority.

---

# 2. Results

**Theorem 1 (Certified upper bound on $K_G(4)$).**
*The order-four real Grothendieck constant satisfies*
$$K_G(4) \le 1.538396970814.$$
*In particular, every finite real matrix $M$ satisfies $\mathrm{SDP}_4(M) \le 1.538396970814 \cdot \mathrm{SDP}_1(M)$. This improves Krivine's upper bound $K_G(4) \le \pi/2 \approx 1.570796326795$ by at least $0.032399355980$ (the unrounded 200-bit Arb interval satisfies $\pi/2 - K_G(4) \ge 0.032399355981$).*

The result is established via a family of $H_4$-symmetric polytopes in $\mathbb{R}^4$ over $\mathbb{Z}[\phi]$. Table 1 summarizes the three polytopes backed by complete BSP and local-polytope certificates in `certs/` and independently verified by all three numerical checkers (200-bit outward-rounded Arb values shown). Table 2 lists three smaller uncertified solver-level runs (`.npz` witnesses only, without BSP certificates), whose top two rows serve as calibration checks against Table 1 of Designolle, Vértesi, and Pokutta (2026, arXiv:2409.03739v4).

**Table 1: Certified $H_4$-symmetric polytope upper bounds on $K_G(4)$ (complete BSP and LP certificates in `certs/`, 200-bit outward-rounded Arb).**

| Polytope ($H_4$ seed rays in $\mathbb{Z}[\phi]^4$) | Pairs $m$ ($2m$ verts) | Orbits $D$ | BSP leaves | Certified $\eta(P)$ | Certified $\eta(P)^2$ | Active strategies $K$ | Rational $v_0$ ($1/v_0$) | Arb residual $\|X - v_0 P\|_2$ | Certified $K_G(4) \le$ |
|------------------------|-------------:|------:|------:|--------------:|--------------:|--------:|--------------:|------------:|--------------:|
| `H4_m1920` ($w_3, w_0, w_2, w_0{+}2w_3$) | 1,920 (3,840) | 383 | 5 | 0.989676305881 | 0.979459190424 | 382 | 0.6590323545 (1.51737619) | $2.0354 \times 10^{-5}$ | **1.549229497804** |
| `H4_m2520` ($w_3, w_0, w_2, w_1, w_0{+}3w_3$) | 2,520 (5,040) | 635 | 6 | 0.992488142100 | 0.985032712210 | 634 | 0.6590059359 (1.51743701) | $5.9776 \times 10^{-7}$ | **1.540494952999** |
| `H4_m3240` ($w_3, w_0, w_2, w_1, w_0{+}2w_3, w_2{+}3w_3$) | 3,240 (6,480) | 1,048 | 6 | 0.993162778209 | 0.986372304021 | 1,048 | 0.6590080443 (1.51743216) | $3.1515 \times 10^{-9}$ | **1.538396970814** |

**Table 2: Uncertified solver-level calibration and preliminary polytopes (`.npz` solver outputs only; no BSP certificates attached).**

| Polytope ($H_4$ seed rays in $\mathbb{Z}[\phi]^4$) | Pairs $m$ ($2m$ verts) | Orbits $D$ | Solver $\eta(P)$ (uncertified) | Active strategies $K$ | Solver $v_0$ ($1/v_0$) | Solver residual $\|X - v_0 P\|_2$ | Implied solver $K_G(4)$ (uncertified) |
|---|---:|---:|---:|---:|---:|---:|---:|
| `V120` ($w_3$, 600-cell, calibration) | 60 (120) | 4 | 0.925614793410 | 4 | 0.6784276995 (1.47399642) | $4.17 \times 10^{-15}$ | 1.7204254350 |
| `V600` ($w_0$, 120-cell, calibration) | 300 (600) | 17 | 0.925614793410 | 17 | 0.6668618548 (1.49956096) | $2.05 \times 10^{-14}$ | 1.7502639589 |
| `H4_m720` ($w_3, w_0, w_2$, preliminary) | 720 (1,440) | 82 | 0.981202673657 | 82 | 0.6575613781 (1.52077058) | $1.27 \times 10^{-13}$ | 1.5795968434 |

**Calibration check against prior literature:** On the 600-cell (`V120`, $m=60, D=4$), our collapsed LP reaches $1/v_0 = 1.4739964196$ with residual $4.17 \times 10^{-15}$, matching the exact analytical value $\frac{100(16+15\sqrt{5})}{3361} = 1.4739964196\dots$ (listed as $\approx 1.4740$ in Table 1 of Designolle, Vértesi, and Pokutta, 2026, arXiv:2409.03739v4) to all 10 displayed digits. On the 120-cell (`V600`, $m=300, D=17$), our collapsed LP reaches $1/v_0 = 1.49956096$ with residual $2.05 \times 10^{-14}$, matching their putative 120-cell value ($1.4996^*$ in Table 1 and $1.49956$ in Table 2a of arXiv:2409.03739v4).

**Computational observation (not a proof):** On `H4_m2520`, blended pairwise conditional gradients (BPCG) converge exponentially to residual $< 3 \times 10^{-4}$ at $v_0 = 0.6590$, whereas runs at $v_0 = 0.6602$ and $v_0 = 0.6615$ plateau at Euclidean distances $0.332$ and $0.962$ from the symmetrized local polytope, respectively; linear extrapolation suggests $v_{\mathrm{poly}}(\mathrm{H4\_m2520}) \approx 0.6595$ ($1/v_{\mathrm{poly}} \approx 1.5163$). This observation is not used in any proof.

---

# 3. Proofs

## 3.1 Exact $\mathbb{Z}[\phi]$ representation of the Coxeter group $H_4$

Let $\phi = (1 + \sqrt{5})/2$, satisfying $\phi^2 = \phi + 1$ and $\phi^{-1} = \phi - 1$. In the ring $\mathbb{Z}[\phi] = \{a + b\phi : a, b \in \mathbb{Z}\}$, multiplication is $(a + b\phi)(c + d\phi) = (ac + bd) + (ad + bc + bd)\phi$, and the sign of $a + b\phi = \frac{(2a+b) + b\sqrt{5}}{2}$ is decided exactly in integer arithmetic via $(2a+b)^2$ versus $5b^2$ (formalized in Lean 4 as `sq_eq_five_sq_imp_zero` and `zphi_sign_neg`).

Consider the four simple roots $r_1, r_2, r_3, r_4 \in \frac{1}{2}\mathbb{Z}[\phi]^4$ of the Coxeter diagram $H_4$ ($\circ \stackrel{5}{-} \circ \stackrel{3}{-} \circ \stackrel{3}{-} \circ$), represented integrally as $2r_k \in \mathbb{Z}[\phi]^4$:
$$2r_1 = (0, 0, 0, 2), \quad 2r_2 = (0, \phi - 1, 1, -\phi), \quad 2r_3 = (0, 0, -2, 0), \quad 2r_4 = (\phi - 1, -\phi, 1, 0).$$
Direct ring arithmetic verifies the exact $H_4$ Cartan Gram matrix $(2r_i) \cdot (2r_j)$: diagonal entries $4$, off-diagonal entries $(2r_1)\cdot(2r_2) = -2\phi$, $(2r_2)\cdot(2r_3) = (2r_3)\cdot(2r_4) = -2$, and all remaining entries $0$. Each reflection $S_k(x) = x - 2\langle r_k, x\rangle r_k$ satisfies
$$2S_k = 2I_4 - (2r_k)(2r_k)^\top \in \mathbb{Z}[\phi]^{4 \times 4}, \qquad S_k^2 = I_4.$$
Because the 120 unit vertices of the regular 600-cell form the binary icosahedral group $2I \subset \frac{1}{2}\mathbb{Z}[\phi]^4$ containing the standard basis $\{e_0, e_1, e_2, e_3\}$, and $H_4$ preserves $2I$, every element $g \in H_4$ ($|H_4| = 14{,}400$) satisfies $2g \in \mathbb{Z}[\phi]^{4 \times 4}$. Consequently, for any seed $s \in \mathbb{Z}[\phi]^4$, the scaled orbit $H_4 \cdot (2s)$ lies entirely inside $\mathbb{Z}[\phi]^4$ and is generated by repeated application of the four reflections $x \mapsto \frac{1}{2}(2S_k)x$ with exact division by $2$ at every step.

The fundamental $H_4$ Weyl chamber (orthoscheme) is $\mathcal{C} = \{x \in \mathbb{R}^4 : \langle r_k, x\rangle \ge 0,\; k = 1, 2, 3, 4\}$. Its four extreme rays in $\mathbb{Z}[\phi]^4$ are
$$w_0 = (\phi + 1, 1, 0, 2 - \phi), \quad w_1 = (\phi + 1, 1, 0, 0), \quad w_2 = (\phi + 2, 1, 1 - \phi, 0), \quad w_3 = (1, 0, 0, 0),$$
satisfying $(2r_{j+1}) \cdot w_i = 0$ for $j \ne i$ and $(2r_{i+1}) \cdot w_i > 0$ for $i, j \in \{0, 1, 2, 3\}$. Their $H_4$-orbits are the 120-cell vertices ($|H_4 \cdot w_0| = 600$), the 600-cell face centers ($|H_4 \cdot w_1| = 1{,}200$), the 600-cell edge midpoints ($|H_4 \cdot w_2| = 720$), and the 600-cell vertices ($|H_4 \cdot w_3| = 120$). Adding the two interior edge seeds $w_0 + 2w_3 = (\phi + 3, 1, 0, 2 - \phi)$ (stabilizer $A_2 = S_3$ of order $6$, orbit size $2{,}400$) and $w_2 + 3w_3 = (\phi + 5, 1, 1 - \phi, 0)$ (stabilizer $I_2(5)$ of order $10$, orbit size $1{,}440$) yields the centrally symmetric $H_4$-invariant polytope `H4_m3240` with $2m = 120 + 600 + 720 + 1{,}200 + 2{,}400 + 1{,}440 = 6{,}480$ unit vertices ($m = 3{,}240$ antipodal pairs).

## 3.2 Exact $\mathbb{Z}[\phi]$ BSP cone-split certification of the 4D inradius $\eta(P)$

Let $V = \{\hat{v}_1, \dots, \hat{v}_m\} \subset S^3$ be the normalized antipodal pair representatives of $P = \operatorname{conv}(\pm V)$, where $\hat{v}_i = u_i / \|u_i\|_2$ with $u_i \in \mathbb{Z}[\phi]^4$. We certify $B_2^4(\eta) \subset \operatorname{conv}(\pm V)$ in three elementary steps without appealing to floating-point convex hulls or 3-manifold topology:

1. **Chamber reduction by $H_4$:** Let $\rho = w_0 + w_1 + w_2 + w_3 \in \operatorname{int}(\mathcal{C})$. For any $u \in S^3$, choose $g \in H_4$ maximizing $\langle g u, \rho\rangle$ over the finite group $H_4$. If $\langle r_k, g u\rangle < 0$ for some $k \in \{1, 2, 3, 4\}$, then $\langle S_k g u, \rho\rangle - \langle g u, \rho\rangle = -2\langle r_k, g u\rangle\langle r_k, \rho\rangle > 0$, contradicting maximality. Hence $g u \in \mathcal{C} \cap S^3$. Since $H_4$ preserves $\pm V$ and Euclidean norms, $\eta u \in \operatorname{conv}(\pm V)$ follows from $\eta (gu) \in \operatorname{conv}(\pm V)$.

2. **Exact $\mathbb{Z}[\phi]$ double-description BSP cone cover of $\mathcal{C}$:** Because $u_i$ and $\hat{v}_i = u_i / \|u_i\|_2$ differ only by a positive scalar, the simplicial cones coincide identically: $\operatorname{cone}(\hat{v}_{t,1}, \dots, \hat{v}_{t,4}) = \operatorname{cone}(u_{t,1}, \dots, u_{t,4})$. Every inward facet normal of $\operatorname{cone}(u_{t,1}, \dots, u_{t,4})$ is a 4D cross product of three $u_{t,j}$ vectors and lies strictly in $\mathbb{Z}[\phi]^4$. Starting from the root ray list $R(\mathcal{C}) = \{w_0, w_1, w_2, w_3\}$, each internal node of a finite binary space partition (BSP) tree splits a cone $K = \operatorname{cone}(R)$ along an exact hyperplane normal $h \in \mathbb{Z}[\phi]^4$ into $K^+ = K \cap \{h \cdot x \ge 0\}$ and $K^- = K \cap \{h \cdot x \le 0\}$, generating exact $\mathbb{Z}[\phi]^4$ child ray lists via the double-description intersection rays $q_{ij} = (h \cdot r_i) r_j + (-h \cdot r_j) r_i$ for $h \cdot r_i > 0 > h \cdot r_j$ (soundness for both halfspaces, including the boundary $S_p = 0$ and $S_m = 0$ cases, is formalized in Lean 4 as `cone_split_pos` and `cone_split_neg`). At every leaf $K_\ell = \operatorname{cone}(R_\ell)$, all rays $r \in R_\ell$ are checked in pure integer $\mathbb{Z}[\phi]$ arithmetic (`ZPhi.sign >= 0`) to lie inside a single simplicial cone $\operatorname{cone}(T_\ell)$ whose four vertices belong to $\pm V$. Thus $\mathcal{C} = \bigcup_\ell K_\ell \subset \bigcup_\ell \operatorname{cone}(T_\ell)$ holds without floating-point operations.

3. **Simplicial cone inradius bound:** For each leaf simplex $T_\ell = (\hat{v}_{\ell,1}, \dots, \hat{v}_{\ell,4})$, let $n_\ell \in S^3$ be the outward unit normal satisfying $\langle n_\ell, \hat{v}_{\ell,j}\rangle = d_\ell > 0$ for $j = 1, \dots, 4$. For any unit vector $u \in \operatorname{cone}(T_\ell) \cap S^3$, write $u = \sum_{j=1}^4 c_j \hat{v}_{\ell,j}$ with $c_j \ge 0$. Then $d_\ell \sum_{j=1}^4 c_j = \langle n_\ell, u\rangle \le \|n_\ell\|_2 \|u\|_2 = 1$, so $d_\ell u$ is an explicit convex combination of $\{\hat{v}_{\ell,1}, \dots, \hat{v}_{\ell,4}, -\hat{v}_{\ell,1}\} \subset \pm V$ (formalized in Lean 4 as `simplex_cone_inradius_decomp`). Taking $\eta = \min_\ell d_\ell$ proves $\eta S^3 \subset \operatorname{conv}(\pm V)$.

For `H4_m3240`, the BSP certificate has $6$ leaves (depth $3$), verified in exact $\mathbb{Z}[\phi]$ in under $0.01\text{ s}$, with 200-bit outward-rounded ball arithmetic certifying $\eta(\mathrm{H4\_m3240}) \ge 0.99316277820975$ ($\ge 0.993162778209$) and $\eta^2 \ge 0.98637230402132$ ($\ge 0.986372304021$).

## 3.3 Exact $H_4 \times \mathbb{Z}_2^{\mathrm{swap}}$ orbit collapse and local-polytope decomposition

Let $P \in \mathbb{R}^{m \times m}$ be the Gram matrix $P_{ij} = \langle \hat{v}_i, \hat{v}_j\rangle$. Each reflection generator $S_k \in H_4$ acts on the $m$ antipodal pairs by a signed permutation $S_k \hat{v}_i = \sigma_k(i) \hat{v}_{\pi_k(i)}$ ($\sigma_k(i) \in \{\pm 1\}$), verified directly in exact $\mathbb{Z}[\phi]$ via $(2S_k)u_i = 2\sigma_k(i) u_{\pi_k(i)}$. Breadth-first traversal of $[m] \times [m]$ under the four generators $(i, j) \mapsto (\pi_k(i), \pi_k(j))$ (multiplying the relative sign by $\sigma_k(i)\sigma_k(j)$) together with party swap $(i, j) \mapsto (j, i)$ partitions $[m]^2$ into $D$ consistent signed orbits $\mathcal{O}_0, \dots, \mathcal{O}_{D-1}$ (where every path between two entries yields the same relative sign `osg[i,j]`) and a union of inconsistent orbits (where some symmetry maps $(i, j)$ to itself with sign $-1$). Because $S_k \in O(4)$ preserves Euclidean inner products, $P_{ij}$ is identically zero on every inconsistent orbit (explicitly checked in exact $\mathbb{Z}[\phi]$ on all $147{,}720$ inconsistent entries of `H4_m3240`) and equals $\mathrm{osg}[i,j] \cdot p_{\mathrm{rep}}[o]$ on every entry $(i, j) \in \mathcal{O}_o$.

For any deterministic strategy $(a, b) \in \{\pm 1\}^m \times \{\pm 1\}^m$, averaging the signed-permuted strategies $(\sigma_g \circ a \circ \pi_g, \sigma_g \circ b \circ \pi_g)$ and their party-swapped copies uniformly over $H_4 \times \mathbb{Z}_2^{\mathrm{swap}}$ produces a matrix in the full-correlator local polytope $\mathcal{L}_m = \operatorname{conv}\{a b^\top : a, b \in \{\pm 1\}^m\}$ that vanishes on all inconsistent orbits and takes the exact rational value
$$c_o(a, b) = \frac{1}{|\mathcal{O}_o|}\sum_{(i, j) \in \mathcal{O}_o} \mathrm{osg}[i, j]\, a_i b_j$$
on each consistent orbit $\mathcal{O}_o$.

To find a high-visibility convex combination inside the $D$-dimensional collapsed polytope ($D = 1{,}048$ for `H4_m3240`), we run Gram-cached blended pairwise conditional gradients (BPCG) accelerated by batched Apple Accelerate `cblas_sgemm` alternating maximization (256 simultaneous restarts with 4D hyperplane, cubic-harmonic, and random $\pm 1$ seeds plus batched iterated local search) at $v_0 = 0.6590$, followed by symmetric $\ell_1$-minimization linear programming (HiGHS) with 10 dual-pricing polish rounds. Rationalizing the resulting $K = 1{,}048$ nonnegative weights to exact integers over denominator $10^{14}$ summing to $10^{14}$ yields an exact local matrix $X \in \mathcal{L}_{3240}$ whose full $3{,}240 \times 3{,}240$ Frobenius residual is
$$\|X - v_0 P\|_2 = \left(\sum_{o=0}^{1047} |\mathcal{O}_o|\,(x_{\mathrm{rep}}[o] - v_0 p_{\mathrm{rep}}[o])^2\right)^{1/2} \le 3.1515 \times 10^{-9}$$
at $v_0 = 6590080443 / 10^{10} = 0.6590080443$.

## 3.4 Analytical residual absorption and final bound

By Lemma 1 of Designolle et al. (2023, arXiv:2302.04721v4, Appendix D and §E.2), the closed unit Euclidean ball $\{R \in \mathbb{R}^{m \times m} : \|R\|_2 \le 1\}$ is contained in $\mathcal{L}_m$. Setting $R = \|X - v_0 P\|_2^{\mathrm{hi}} \le 3.1515 \times 10^{-9}$ and $\nu_2 = 1 / (1 + R) \ge 0.999999996848$ gives the exact convex combination $\nu_2 X + (1 - \nu_2)\frac{v_0 P - X}{R} = (\nu_2 v_0) P \in \mathcal{L}_m$ (formalized in Lean 4 as `l2_ball_visibility_shrinkage`).

Finally, applying Proposition 1 of Designolle, Vértesi, and Pokutta (2026, arXiv:2409.03739v4) with $\eta_1 = \eta_2 = \eta(P)$ and $\alpha = \nu_2 v_0$ (formalized for centrally symmetric polytopes in Lean 4 as `grothendieck_polytope_reduction` together with `linear_cube_le_signs`) gives (using the 200-bit outward-rounded Arb lower endpoints $\eta^2 \ge 0.98637230402132$ and $\nu_2 \ge 0.99999999684848$)
$$v_{\mathrm{cert}} = \eta^2 \nu_2 v_0 \ge 0.98637230402132 \times 0.99999999684848 \times 0.6590080443 \ge 0.6500272809762,$$
and therefore
$$K_G(4) \le \frac{1}{v_{\mathrm{cert}}} \le \frac{1}{0.6500272809762} < 1.538396970814 < 1.570796326795 \approx \frac{\pi}{2}. \qquad \square$$

---

# 4. Verification

All four verification layers and $17$ adversarial mutation tests are executed end-to-end from the package root directory by a single script (set `KG4_PYTHON` if your `python-flint`/`mpmath` interpreter is not on `PATH` and `KG4_LEAN` if `lean` is not on `PATH` or in `~/.elan/bin`):
```bash
bash verifiers/run_all_verifications.sh certs/cert_H4_m3240_v0.6590_LP.npz
```
(Hardware: Apple M5 Max, 18 CPU cores, 128 GB RAM, each verifier single-process. Run on the unzipped archive: Lean 4.36: 1.25 s; standalone C99: 4.96 s; 200-bit Arb: 98.3 s; 55-digit `mpmath`: 87.1 s; full 4-layer + 17-mutation script: 3 min 12.5 s wall-clock. The full output is in `logs/run_all_verifications.log`. The companion certificates `certs/cert_H4_m2520_v0.6590_LP.npz` and `certs/cert_H4_m1920_v0.6590_LP.npz` certify $K_G(4) \le 1.540494952999$ and $K_G(4) \le 1.549229497804$, respectively.)

1. **Lean 4.36.0 structural proofs (`lean/GrothendieckKG4.lean`, zero external dependencies, zero `sorry`, zero `native_decide`):**
   Command: `lean lean/GrothendieckKG4.lean` (exit code 0, 1.25 s).
   `#print axioms` reports only standard axioms `[propext, Classical.choice, Quot.sound]` for all ten theorems: `zphi_mul_comm`, `zphi_mul_assoc`, `sq_eq_five_sq_imp_zero`, `zphi_sign_neg`, `cone_split_pos`, `cone_split_neg`, `simplex_cone_inradius_decomp`, `linear_cube_le_signs`, `grothendieck_polytope_reduction`, and `l2_ball_visibility_shrinkage`.
2. **Standalone independently written C99 128-bit exact $\mathbb{Z}[\phi]$ verifier (`verifiers/verify_kg4_c99.c`, zero Python, zero external math libraries except `-lm`):**
   Command: `cc -O3 -Wall -Wextra -Werror verifiers/verify_kg4_c99.c -o verifiers/verify_kg4_c99 -lm && ./verifiers/verify_kg4_c99 certs/cert_H4_m3240_v0.6590_LP_cert.txt` (exit code 0, 4.96 s, 0 compiler warnings).
   Rebuilds $H_4$ and all $6{,}480$ vertices from raw $\mathbb{Z}[\phi]^4$ seeds in overflow-checked `__int128`, verifies all $6$ BSP cone-split leaves in exact integer arithmetic, verifies all $D = 1{,}048$ consistent orbits and all $147{,}720$ inconsistent zero dot products in exact `__int128` $\mathbb{Z}[\phi]$, accumulates all $K = 1{,}048$ strategy projections in exact `__int128`, enforces strict positivity (`v0 > 0`, `eta > 0`, `v_cert > 0`, `kg4_hi > 0`), and applies conservative outward safety pads (`1e-12` on $\eta$ and residual), certifying $\eta \ge 0.993162778209$, $\|X - v_0 P\|_2 \le 3.4316 \times 10^{-9}$, $\nu_2 \ge 0.999999996568$, and $K_G(4) \le 1.538396971248 < \pi/2$.
3. **Independently written 200-bit outward-rounded `python-flint` Arb + exact $\mathbb{Z}[\phi]$ verifier (`verifiers/verify_kg4_arb.py`, `python-flint` 0.9.0, 60 decimal digits, zero solver imports):**
   Command: `python3 verifiers/verify_kg4_arb.py certs/cert_H4_m3240_v0.6590_LP.npz certs/cert_H4_m3240_v0.6590_LP_bsp.json` (exit code 0, 98.3 s).
   Independently verifies exact $H_4$ orbit cardinality ($2m$) and pair-map bijection, the $6$-leaf exact $\mathbb{Z}[\phi]$ BSP cover, 200-bit outward-rounded $\eta \ge 0.993162778209$ ($\eta^2 \ge 0.986372304021$), $D = 1{,}048$ exact signed orbits, $147{,}720$ zero inconsistent entries, exact integer strategy accumulation, strict positivity (`v0 > 0`, `v_cert > 0`, `kg4_cert > 0` on Arb lower endpoints), $\|X - v_0 P\|_2 \le 3.1515 \times 10^{-9}$, $\nu_2 \ge 0.999999996848$, and $K_G(4) \le 1.538396970814 < \pi/2$ (with Arb-asserted outward decimal rounding on every displayed bound).
4. **Independent 55-digit `mpmath` + exact `Fraction` verifier (`verifiers/verify_kg4_mpmath.py`, zero `flint`, zero `scipy`):**
   Command: `python3 verifiers/verify_kg4_mpmath.py certs/cert_H4_m3240_v0.6590_LP_cert.txt` (exit code 0, 87.1 s).
   Independently verifies the $H_4$ Cartan Gram matrix, reflection involutions, orthoscheme ray orthogonality, non-empty BSP children, strict `+`/`-` strategy character parsing, strict positivity (`v0 > 0`, `v_cert > 0`, `kg4 > 0`), and reproduces $\eta \ge 0.99316277820976$, $\|X - v_0 P\|_2 \le 3.15152 \times 10^{-9}$, $\nu_2 \ge 0.99999999684848$, and $K_G(4) \le 1.5383969708136$.
5. **Adversarial tamper / mutation suite (17 mutations across all three numerical verifiers: 6 C99, 7 Arb, 4 `mpmath`):**
   Every mutation exits nonzero with an explicit failure: dropping a BSP leaf (`c99`, `arb`, `mpmath`), perturbing a BSP leaf vertex by $+1$ (`c99`, `arb`, `mpmath`), flipping a single sign entry `a[0, 0]` (`c99`, `arb`), setting an illegal strategy entry `a[0, 0] = 2` (`arb`) or invalid strategy character `'X'` (`mpmath`), perturbing a weight by $+0.05$ (`c99`, `arb`), inflating $v_0$ by $+0.01$ (`c99`, `arb`), and negating $v_0$ while flipping all $A$-strategy signs (`c99`, `arb`, `mpmath`).

**What is stored vs. recomputed:** The `.npz` and `_cert.txt` files store the raw $\mathbb{Z}[\phi]^4$ seeds, the BSP split hyperplanes and leaf vertex quadruples, the target $v_0$, and the raw strategy weights and $\pm 1$ matrices. All verifiers ignore cached scalar bounds (`eta`, `eta2`, `err`, `nu2`, `v_cert`, `kg4_cert`), recompute the $H_4$ group, all $6{,}480$ vertices, the complete BSP cone-split cover, the $H_4 \times \mathbb{Z}_2^{\mathrm{swap}}$ orbit partition, all inconsistent-orbit zeros, the exact integer orbit projections, the Frobenius residual, and the final $K_G(4)$ bound from scratch.

---

# 5. Scope and limits

- **Formalized vs. prose steps:** All ten algebraic reduction, sign-decision, both-halfspace cone-split, simplicial-inradius, linear extreme-point, Grothendieck-reduction, and visibility-shrinkage theorems are kernel-checked in Lean 4.36 over $\mathbb{Q}$. The finite-group chamber folding step (Section 3.2, Step 1), the Cauchy–Schwarz inequality $\langle n_\ell, u\rangle \le 1$ on $S^3$, the orbit-averaging preservation of $\mathcal{L}_m$, and Lemma 1 of Designolle et al. (2023, arXiv:2302.04721v4, Appendix D / §E.2) are proved in prose or cited from Designolle et al. (2023/2026) and are not formalized in Lean 4.
- **Exactness of arithmetic:** In the C99 verifier, all group operations, BSP cone-split checks, orbit collapse, inconsistent-orbit zero checks, and strategy projections execute in exact 128-bit integer arithmetic (`__int128`), while the final square roots for $\eta$ and $\|X - v_0 P\|_2$ use `long double` with explicit conservative safety pads (`1e-12`); full outward-rounded interval arithmetic for all real operations is provided by the independent 200-bit `python-flint` Arb verifier and cross-checked to 55 decimal digits by `mpmath`.
- **Unread primary sources:** Classical historical results of Grothendieck (1953), Lindenstrauss and Pełczyński (1968), Krivine (1979), Tsirelson (1987), Acín, Gisin, and Toner (2006), Briët, Buhrman, and Toner (2011), Braverman et al. (2013), and Diviánszky, Bene, and Vértesi (2017) are cited via verified abstracts/DOIs and via the primary LaTeX sources of Hirsch et al. (2017, arXiv:1609.06114v4), Designolle et al. (2023/2026, arXiv:2302.04721v4), and Designolle, Vértesi, and Pokutta (2026, arXiv:2409.03739v4), which were read in full locally. The primary LaTeX sources of Briët, de Oliveira Filho, and Vallentin (2014, arXiv:1011.1754v2), Bene and Vértesi (2026, arXiv:2609.35399v1), and Márton, Bene, Diviánszky, and Vértesi (2026, arXiv:2611.22893v1) were also inspected directly on 2026-12-06.
- **Third-party software:** Verification uses Lean 4.36.0 (Apache-2.0), `python-flint` 0.9.0 / FLINT (LGPL-3.0), `mpmath` (BSD-3), NumPy (BSD-3), SciPy/HiGHS (BSD-3 / MIT), and Apple Accelerate BLAS (solver only, not used by any verifier).

---

# 6. AI disclosure

Text and code were produced with substantial help from AI systems; the author directed the work.

---

# References

1. A. Grothendieck, *Résumé de la théorie métrique des produits tensoriels topologiques*, Bol. Soc. Mat. São Paulo **8**, 1–79 (1953).
2. J. Lindenstrauss and A. Pełczyński, *Absolutely summing operators in $\mathcal{L}_p$-spaces and their applications*, Studia Math. **29**, 275–326 (1968). doi:10.4064/sm-29-3-275-326
3. J.-L. Krivine, *Constantes de Grothendieck et fonctions de type positif sur les sphères*, Adv. Math. **31**(1), 16–30 (1979). doi:10.1016/0001-8708(79)90017-3
4. B. S. Tsirelson, *Quantum analogues of the Bell inequalities. The case of two spatially separated domains*, J. Sov. Math. **36**, 557–570 (1987). doi:10.1007/BF01663472
5. A. Acín, N. Gisin, and B. Toner, *Grothendieck's constant and local models for noisy entangled quantum states*, Phys. Rev. A **73**, 062105 (2006). doi:10.1103/PhysRevA.73.062105, arXiv:quant-ph/0606138v1
6. J. Briët, H. Buhrman, and B. Toner, *A Generalized Grothendieck Inequality and Nonlocal Correlations that Require High Entanglement*, Comm. Math. Phys. **305**, 827–843 (2011). doi:10.1007/s00220-011-1280-3, arXiv:0901.2009v1
7. J. Briët, F. M. de Oliveira Filho, and F. Vallentin, *Grothendieck inequalities for semidefinite programs with rank constraint*, Theory Comput. **10**, 77–105 (2014). doi:10.4086/toc.2014.v010a004, arXiv:1011.1754v2
8. M. Braverman, K. Makarychev, Y. Makarychev, and A. Naor, *The Grothendieck constant is strictly smaller than Krivine's bound*, Forum Math. Pi **1**, e4 (2013). doi:10.1017/fmp.2013.4, arXiv:1103.6161v3
9. F. Hirsch, M. T. Quintino, T. Vértesi, M. Navascués, and N. Brunner, *Better local hidden variable models for two-qubit Werner states and an upper bound on the Grothendieck constant $K_G(3)$*, Quantum **1**, 3 (2017). doi:10.22331/q-2017-04-25-3, arXiv:1609.06114v4
10. P. Diviánszky, E. Bene, and T. Vértesi, *Qutrit witness from the Grothendieck constant of order four*, Phys. Rev. A **96**, 012113 (2017). doi:10.1103/PhysRevA.96.012113, arXiv:1707.04719v1
11. S. Designolle, G. Iommazzo, M. Besançon, S. Knebel, P. Gelß, and S. Pokutta, *Improved local models and new Bell inequalities via Frank–Wolfe algorithms*, Phys. Rev. Research **5**, 043059 (2023), doi:10.1103/PhysRevResearch.5.043059; Erratum, Phys. Rev. Research **8**, 049001 (2026), doi:10.1103/knpj-2k73, arXiv:2302.04721v4
12. S. Designolle, T. Vértesi, and S. Pokutta, *Better bounds on finite-order Grothendieck constants with applications to Bell nonlocality*, Phys. Rev. A **113**, 022401 (2026). doi:10.1103/m5mn-c5dx, arXiv:2409.03739v4
13. E. Bene and T. Vértesi, *Heuristic lower bounds on real Grothendieck constants of finite and infinite order*, arXiv:2609.35399v1 (2026).
14. I. Márton, E. Bene, P. Diviánszky, and T. Vértesi, *Exact classical bounds of bipartite correlation Bell inequalities using improved branch-and-bound*, arXiv:2611.22893v1 (2026).
15. A. R. Pullagurla, *Local hidden-variable models for two-qubit Werner states under all nonsequential POVMs above $v = 1/2$, a bound $K_G(3) \le 1.453435412225$, and a strict $\mathrm{GHZ}_3$--$\mathrm{W}_3$ gap (computer-assisted)*, Zenodo (2026). doi:10.5281/zenodo.24885517
