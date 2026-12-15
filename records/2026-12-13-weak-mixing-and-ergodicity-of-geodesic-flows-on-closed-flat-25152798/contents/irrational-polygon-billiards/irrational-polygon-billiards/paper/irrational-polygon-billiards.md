---
title: "Weak Mixing and Ergodicity of Geodesic Flows on Closed Flat Cone Surfaces and Multiply-Connected Polygonal Billiards"
author: "Aditya Reddy Pullagurla (decomposition.ai)"
date: "2026-12-13 · doi:10.5281/zenodo.25152798 · Preprint, not peer reviewed"
geometry: margin=1in
fontsize: 11pt
header-includes:
  - \usepackage{amsmath,amssymb}
  - \usepackage{xurl}
  - \usepackage{booktabs}
  - \usepackage{array}
  - \usepackage{fvextra}
  - \fvset{breaklines=true,fontsize=\footnotesize}
  - \renewcommand{\setminus}{\mathbin{\backslash}}
  - \emergencystretch=1.5em
---

# Abstract

We prove that on any closed (compact, without boundary), connected, oriented flat cone surface $(\overline{M}, V)$ with a finite singular set $V$ of cone points having strictly positive cone angles $\Theta_v > 0$, the unit-speed geodesic flow $\Psi_t$ on $(SM, \nu)$ ($M := \overline{M} \setminus V$, with normalized Liouville probability measure $\nu$, outside the null set of trajectories hitting $V$) is weakly mixing if and only if it is ergodic, if and only if the rotational holonomy group $\operatorname{hol}(\pi_1(M)) \subset SO(2)$ is infinite (Theorem 1). Passing to the oriented flat double of any bounded, open, connected polygonal domain $Q \subset \mathbb{R}^2$ with finitely many edges (including simple convex and non-convex $N$-gons for $N \ge 3$, domains with polygonal holes, and domains with slits), we prove $\operatorname{hol}(\pi_1(M)) = G \cap SO(2)$ and deduce that the unit-speed billiard flow $\Phi_t$ on $(Q \times S^1, \mu)$ is weakly mixing if and only if it is ergodic, if and only if the linear edge-reflection group $G \subset O(2)$ is infinite; for simple $N$-gons, this holds if and only if at least one interior angle is an irrational multiple of $\pi$ (Corollary 2). The analytic transverse-rigidity step extends the unrefereed angular-Fourier spectral telescope and two-limit method of OpenAI (October 5, 2026, for triangles $N = 3$) and Forni--Moll (arXiv:2510.18128v1). Zero-frequency ($\lambda = 0$) ergodicity for simple irrational polygons—giving a negative answer to Gutkin's Open Problem 8 (2012, arXiv:1301.2547v1, Section 4)—was already claimed on October 15, 2026 in AIM Problem 142 / PR #170 (`github.com/MColbrook/AIM`) by extending OpenAI's argument at $\lambda = 0$; our contribution adds (i) nonzero-frequency rigidity ($\lambda \neq 0$) and weak mixing beyond triangles via finite generation of $\pi_1(M)$ and a developing-map maximum principle (with a planar Green's theorem alternative for polygons), (ii) both ergodicity and weak mixing for multiply-connected polygonal domains (holes and slits) and abstract closed flat cone surfaces via $\operatorname{hol}(\pi_1(M)) = G \cap SO(2)$, and (iii) in Appendix A, a standalone planar Euclidean Symmetric Lozenge Dual-Kernel (Theorem 12) and obtuse-angle convex wall-isolation bound (Proposition 13) not used in proving Theorem 1 or Corollary 2. Theorem 1, Corollary 2, and Appendix A are unformalized proofs on paper (`lean_audit/` documents only OpenAI's upstream $N = 3$ ergodicity Lean 4 formalization); accompanying Python scripts (`verify/verify.py`, `verify/stress.py`) provide auxiliary checks for Appendix A and Proposition 10 and are not evidence for Theorem 1 or Corollary 2. Strongest prior peer-reviewed baselines were dense-$G_\delta$ ergodicity (Kerckhoff--Masur--Smillie, 1986), rapid-approximation ergodicity (Vorobets, 1997), and dense-$G_\delta$ weak mixing (Chaika--Forni, 2026). Preprint, not peer reviewed.

# 1. Introduction and prior work

A unit-speed billiard trajectory in a bounded open connected polygonal domain $Q \subset \mathbb{R}^2$ travels along straight line segments in $Q$ and reflects specularly at open boundary edges; trajectories hitting a vertex in either time direction form a null set for normalized Liouville probability measure $d\mu = dA\,d\theta / (2\pi\operatorname{Area}(Q))$ on $Q \times S^1$. Unfolding reflections into straight continuations relates polygonal billiards to geodesic flows on flat surfaces with conical singularities, a framework introduced in its modern dynamical form by Zemlyakov and Katok [ZK75] (cited here as in [MT02] and [OAI26a]).

For a rational polygon, whose interior angles are rational multiples of $\pi$, the linear edge-reflection group $G \subset O(2)$ is finite and decomposes $Q \times S^1$ into invariant directional translation surfaces, so the full billiard flow on $Q \times S^1$ is not ergodic. Kerckhoff, Masur, and Smillie [KMS86] proved unique ergodicity in almost every fixed direction for rational polygons and deduced ergodicity of the full billiard flow for a dense $G_\delta$ set of polygons via Baire category (cited here as in [MT02] and [OAI26a]). Vorobets [Vor97] gave an explicit superexponential rational-approximation condition ensuring ergodicity of the full flow in concrete irrational polygons, including examples of irrational right triangles (cited here as in [OAI26a]). Masur and Tabachnikov [MT02] surveyed these developments and the geometry of flat cone surfaces.

In his September 27, 2004 lecture *Five Most Resistant Problems in Dynamics* [Kat04] (distinct from Katok's 1987 paper [Kat87] on subexponential growth of generalized diagonals), Katok formulated Problem 3 for billiards in general (non-rational) polygons with three questions: (1) orbit growth rate, (2) existence of periodic orbits, and (3) ergodicity. In his 2012 survey [Gut12] (doi:10.1063/1.4729307, arXiv:1301.2547v1, Section 4, read verbatim), Gutkin stated Open Problem 8: *"Give an example of an irrational but nonergodic polygon."* More recently, Chaika and Forni [CF26] (doi:10.4007/annals.2026.203.3.1, arXiv:2003.00890) proved weak mixing of the full billiard flow for a dense $G_\delta$ set of $n$-gons for every fixed $n \ge 3$ (cited here as in [OAI26b]), and Forni [For26] (arXiv:2606.10102) addressed part (2) of Katok's Problem 3 (existence of a regular periodic orbit in every finite bounded polygon and closed flat cone surface, orthogonal to ergodicity and weak mixing).

The analytic obstacle to proving ergodicity or weak mixing for every irrational polygon without Diophantine or Baire-category assumptions is low regularity. Forni and Moll [FM25] (arXiv:2510.18128v1, Section 3, Theorem 4.1, and Corollary 4.2, read verbatim) developed an angular Fourier and Cauchy--Riemann bundle framework on compact flat surfaces with finitely many cone points: under non-rational holonomy, [FM25, Theorem 4.1] proves that any $L^2$ function constant along leaves of the horizontal foliation ($Xu = Yu = 0$) is constant, and [FM25, Corollary 4.2] proves constancy of any geodesic-invariant function in the horizontal Sobolev space $H^{1,0}$. A general bounded measurable eigenfunction $f \in L^\infty$ satisfies $Xf = i\lambda f$ distributionally without a priori $H^{1,0}$ regularity.

In two unrefereed preprints dated September 25, 2026 [OAI26a] and October 5, 2026 [OAI26b] in the `openai/math` repository (audited here at commit \nolinkurl{0a7d702ba75db81ba09de7600adeefcd637588c1}, read verbatim), OpenAI eliminated the $H^{1,0}$ regularity assumption for nondegenerate Euclidean triangles ($N = 3$) with at least one angle irrational relative to $\pi$. Preprint [OAI26a] (Theorem 1; formalized in Lean 4 in `OAI/Dynamics/TriangleBilliards/`, 39 files, 12,363 lines; scope note `lean/docs/150.md` confirming that the Lean formalization proves ergodicity of triangles only) proved ergodicity via a two-limit spatial regularization and localized angular-Fourier energy estimate on the flat double of a triangle. Preprint [OAI26b] (Theorem 1.1, p. 1; Proposition 2.1, p. 4; Lemmas 3.1--3.3, pp. 5--7; Proposition 5.1, Equation (28), and Lemma 5.2, pp. 11--12; paper only, not formalized in Lean 4) extended this analytic engine to every real frequency $\lambda \in \mathbb{R}$ by introducing a telescoping spectral coupling $C_j - C_{j+1}$ for $A = X - i\lambda$, proving transverse rigidity ($Yf = 0$) and weak mixing for every irrational triangle ($N = 3$).

**Prior simple-polygon ergodicity claim (AIM Problem 142 / PR #170, October 15, 2026).** On October 15, 2026, the public catalogue entry AIM Problem 142 [AIM142] (`github.com/MColbrook/AIM`, `problems/142-irrational-nonergodic-polygon.md`, merged via PR #170 together with the companion AI review \nolinkurl{research/solution_reviews/2026-10-15-active-prs/142-independent-zero-frequency-review.md}, read verbatim) already claimed the **zero-frequency ($\lambda = 0$) ergodicity** of all simple irrational polygons (including non-convex reflex vertices), thereby recording a negative answer to Gutkin's Open Problem 8 by rebuilding the unrefereed [OAI26b] argument at $\lambda = 0$ on the flat double of any simple polygon and applying adjacent-side reflection rotation. The companion review explicitly scopes itself to $\lambda = 0$ on simple polygons: *"The stronger nonzero-frequency weak-mixing conclusion is unnecessary and is not certified here. No human or Lean verification is claimed."* It does not address nonzero-frequency eigenfunctions ($\lambda \neq 0$) or weak mixing beyond triangles, nor multiply-connected polygonal domains (with holes or slits), nor abstract closed oriented flat cone surfaces.

**Contribution and methods credited.** Lemma 4 and Proposition 5 in Section 3.2 directly adapt the unrefereed angular-Fourier spectral telescope, spatial mollification, and two-limit transverse rigidity engine of [OAI26b, Sections 2--4] (building on [FM25, Section 3] and [OAI26a]) to any closed oriented flat cone surface using the uniform injectivity floor of Lemma 3. Relative to [OAI26a, OAI26b] (triangles $N = 3$) and [AIM142] (zero-frequency ergodicity of simple polygons), the elementary additions proved here are:

1. **Nonzero-frequency rigidity ($\lambda \neq 0$) and weak mixing beyond triangles (Lemmas 6--8 and Proposition 10):** using compactness of $\overline{M}$ and finiteness of $V$ to guarantee finite generation of $\pi_1(M)$, extracting a single irrational holonomy rotation $\gamma_0$ from infinite $\operatorname{hol}(\pi_1(M)) \subset SO(2)$, centering the developing map at its unique fixed point $p_* = (I - R_{\gamma_0})^{-1} t_{\gamma_0}$ to force $\tilde{c} \equiv c_0$ and $\tilde{t}_\gamma = 0$ for all $\gamma \in \pi_1(M)$, and ruling out $\lambda \neq 0$ via the global maximum of $r_{\widetilde{D}} = \|\widetilde{D}\|$ on $\overline{M}$ (covering regular points, cone points with $\Theta_v \notin 2\pi\mathbb{Z}$, and cone points with $\Theta_v \in 2\pi\mathbb{Z}_{\ge 1}$); together with an elementary planar Green's theorem alternative (Proposition 10) for polygonal domains where opposite slit banks cancel pairwise.
2. **Multiply-connected polygonal domains (holes and slits) and abstract closed flat cone surfaces (Theorem 1, Corollary 2, and Lemma 9):** extending both ergodicity ($\lambda = 0$) and weak mixing ($\lambda \neq 0$) to arbitrary bounded open connected polygonal domains with finitely many edges (including domains with polygonal holes and slits, where single vertex angles need not be irrational) via the path-metric completion $\widehat{Q}$ and the explicit holonomy identity $\operatorname{hol}(\pi_1(M)) = G \cap SO(2)$ on the oriented flat double, as well as to arbitrary closed connected oriented flat cone surfaces (including higher-genus surfaces whose irrational holonomy arises from handle loops rather than cone angles).
3. **Standalone planar Euclidean regularization (Appendix A, Theorem 12 and Proposition 13):** not used in proving Theorem 1 or Corollary 2, Appendix A constructs the Symmetric Lozenge Dual-Kernel $(T^{(1)}, T^{\mathrm{sym}})$ for simple polygons and domains with disjoint closed polygonal holes (satisfying (P1)--(P5) under $0 < \varepsilon < \frac{1}{2}\eta_{\min}$) and proves an obtuse-angle-corrected convex wall-isolation bound $K_{\mathrm{conv}}(Q)$.

**Prior-work search statement.** Zero-frequency ergodicity of all simple irrational polygons (and the negative answer to Gutkin's Open Problem 8) was already publicly claimed on October 15, 2026 in [AIM142] (PR #170), extending OpenAI's unrefereed October 5, 2026 preprint [OAI26b] for triangles. We found no earlier proof of weak mixing ($\lambda \neq 0$) beyond triangles, nor of ergodicity or weak mixing for multiply-connected polygonal domains (with holes or slits) or abstract closed oriented flat cone surfaces, nor of the Symmetric Lozenge Dual-Kernel of Appendix A. On 2026-12-13, we searched arXiv (`math.DS`, including `2609.*`--`2612.*`), OpenAlex, Zenodo, GitHub (`openai/math`, `MColbrook/AIM`, `oai-math-revised`, `formal-conjectures`, `argus-mathematics`, `Foundation-0`), Hexagon (`hexagonmath.org`), Palomar (`palomar-registry.org`), and the web, and inspected [OAI26a], [OAI26b], and [AIM142] verbatim (\nolinkurl{PRIOR_WORK_SWEEP_2026-12-13.md}, noting that live web and registry queries performed on 2026-12-13 are not offline-reproducible from this archive). This is not a claim of priority.

# 2. Main results

Throughout, a *closed, connected, oriented flat cone surface* $(\overline{M}, V)$ means a compact, connected, oriented two-dimensional topological manifold $\overline{M}$ without boundary equipped with a finite subset $V \subset \overline{M}$ such that $M := \overline{M} \setminus V$ carries an oriented flat Euclidean atlas (transition maps are oriented Euclidean isometries $z \mapsto e^{i\phi} z + c$) whose metric completion is $\overline{M}$, and each $v \in V$ possesses a punctured metric neighborhood isometric to the open punctured Euclidean cone $C_{\Theta_v}(\rho_v) := (0, \rho_v) \times (\mathbb{R} / \Theta_v \mathbb{Z})$ with metric $d\rho^2 + \rho^2 d\phi^2$ and strictly positive cone angle $\Theta_v > 0$. Let $SM = T^1 M$ denote the unit tangent bundle of $M$, let $\nu$ denote the normalized Liouville probability measure $d\bar{A}\,d\theta / (2\pi)$ on $SM$ (where $d\bar{A} = dA / \operatorname{Area}(M)$ is normalized area on $M$), and let $\Psi_t$ be the unit-speed geodesic flow on $(SM, \nu)$ (defined on the full-measure complement of trajectories hitting $V$; Lemma 3). Parallel transport along loops in $M$ defines the rotational holonomy homomorphism $\operatorname{hol} : \pi_1(M) \to SO(2)$. A measure-preserving flow $\Psi_t$ on a probability space $(\Omega, \nu)$ is *weakly mixing* if the product flow $\Psi_t \times \Psi_t$ on $(\Omega \times \Omega, \nu \otimes \nu)$ is ergodic.

**Theorem 1 (Weak mixing and ergodicity for closed oriented flat cone surfaces).** Let $(\overline{M}, V)$ be a closed (compact, without boundary), connected, oriented flat cone surface with a finite singular set $V$ of cone points having strictly positive cone angles $\Theta_v > 0$ for every $v \in V$, and set $M := \overline{M} \setminus V$. Then the following three statements are equivalent:

1. the unit-speed geodesic flow $\Psi_t$ is weakly mixing on $(SM, \nu)$;
2. the unit-speed geodesic flow $\Psi_t$ is ergodic on $(SM, \nu)$;
3. the rotational holonomy group $\operatorname{hol}(\pi_1(M)) \subset SO(2)$ is infinite.

**Corollary 2 (Bounded open connected polygonal domains and simple $N$-gons).** Let $Q \subset \mathbb{R}^2$ be a bounded, open, connected polygonal domain whose boundary $\partial Q$ is a finite union of closed line segments (allowing simple convex and non-convex $N$-gons for $N \ge 3$, domains with polygonal holes, and domains with slits). Let $e_1, \dots, e_m$ be the open boundary sides of the path-metric completion $\widehat{Q}$ of $Q$, let $r_k \in O(2)$ be the linear orthogonal reflection parallel to $e_k$, and let $G := \langle r_1, \dots, r_m \rangle \subset O(2)$. Let $\Phi_t$ be the unit-speed billiard flow on $(Q \times S^1, \mu)$ with normalized Liouville measure $d\mu = dA\,d\theta / (2\pi\operatorname{Area}(Q))$ (outside the null set of trajectories hitting a vertex). Then:

1. $\Phi_t$ is weakly mixing on $(Q \times S^1, \mu)$ if and only if $\Phi_t$ is ergodic on $(Q \times S^1, \mu)$, if and only if $G$ is infinite.
2. In particular, if $Q \subset \mathbb{R}^2$ is the open Jordan interior of a simple closed polygonal curve with $N \ge 3$ vertices (convex or non-convex, without self-intersections, holes, or slits $\alpha = 2\pi$) and interior vertex angles $\alpha_1, \dots, \alpha_N \in (0, 2\pi) \setminus \{\pi\}$, then $G$ is infinite if and only if there exists $i \in \{1, \dots, N\}$ such that $\alpha_i / \pi \notin \mathbb{Q}$. Hence $\Phi_t$ is weakly mixing if and only if it is ergodic, if and only if at least one interior angle is an irrational multiple of $\pi$.

**Remark (Scope on holes, AIM 142, Katok Problem 3, and Gutkin Open Problem 8).** When $Q$ has polygonal holes, the single-vertex-angle condition in Corollary 2(2) does not characterize infiniteness of $G$: for example, $(0, 3)^2$ minus a square hole rotated by $\sqrt{2}$ radians has all eight interior vertex angles in $\{\pi/2, 3\pi/2\}$ yet infinite $G$, so Corollary 2(1) establishes weak mixing and ergodicity while Corollary 2(2)'s vertex-angle criterion does not apply. For simple irrational polygons, zero-frequency ergodicity (and the negative answer to Gutkin's Open Problem 8 [Gut12, Section 4]) was already recorded on October 15, 2026 in [AIM142]; Corollary 2(2) upgrades that simple-polygon ergodicity to weak mixing, and Corollary 2(1) extends both ergodicity and weak mixing to multiply-connected domains with holes and slits. Regarding Katok's Problem 3 [Kat04], Corollary 2 addresses only part (3) (ergodicity, upgraded to weak mixing) and does not address orbit growth rate (part (1)) or periodic orbits (part (2)).

# 3. Proofs of Theorem 1 and Corollary 2

All inner products on complex $L^2$ spaces are linear in the first slot and conjugate-linear in the second. Constants $C$ may depend on the fixed flat cone surface $(\overline{M}, V)$ or polygon $Q$, and $C_\lambda$ may also depend on $\lambda \in \mathbb{R}$, but not on angular Fourier indices or small approximation parameters $\varepsilon, s$.

## 3.1 Flat cone surface geometry, uniform injectivity floor, and geodesic flow

**Lemma 3 (Uniform injectivity floor, cone-annulus area, and completeness of the regular geodesic flow).** Let $(\overline{M}, V)$ be a closed, connected, oriented flat cone surface with finite singular set $V$ and cone angles $\Theta_v > 0$ ($v \in V$), and put $M := \overline{M} \setminus V$ and $r(x) := d_{\overline{M}}(x, V)$. Then:

1. In a punctured metric cone neighborhood $U_v \cong C_{\Theta_v}(\rho_v)$ of $v \in V$, every point $x \in U_v$ with radial distance $r(x) \in (0, \rho_v / 2)$ has an embedded flat Euclidean disk in $U_v$ of radius $r(x)\sin(\Theta_v / 2)$ when $\Theta_v < \pi$, and of radius $r(x)$ when $\Theta_v \ge \pi$.
2. There exist constants $c \in (0, 1]$ and $r_0 > 0$ such that every $x \in M$ has an embedded flat Euclidean disk of radius $\min(c\,r(x), r_0)$ in $M$. Setting $K := 4/c + 2$, for every $0 < \varepsilon < r_0 / 4$ every point $x \in M$ with $r(x) > (K - 2)\varepsilon$ has an embedded flat Euclidean disk of radius $4\varepsilon$ in $M$.
3. For every fixed $L > 0$ and all sufficiently small $\varepsilon > 0$,
   $$
   \bar{A}\{x \in M : r(x) \le L\varepsilon\} = \frac{1}{\operatorname{Area}(M)}\left(\frac{1}{2}\sum_{v \in V} \Theta_v\right) L^2 \varepsilon^2 = O_L(\varepsilon^2).
   $$
4. The set of states in $SM$ whose geodesic trajectory approaches $V$ in finite forward or backward time has $\nu$-measure zero. On its full-measure complement, the unit-speed geodesic flow $\Psi_t$ is defined for all $t \in \mathbb{R}$, preserves $\nu$, and defines a strongly continuous unitary group $U_t u := u \circ \Psi_t$ on $L^2(SM, \nu)$.

**Proof.** **(1)** Lift $U_v \cong (0, \rho_v) \times (\mathbb{R} / \Theta_v \mathbb{Z})$ to the universal cover $\widetilde{U}_v = (0, \rho_v) \times \mathbb{R}$, on which the map $(\rho, \phi) \mapsto \rho e^{i\phi} \in \mathbb{R}^2 \setminus \{0\}$ is a local isometry. A point $(\rho_0, \phi_0) \in \widetilde{U}_v$ with $0 < \rho_0 < \rho_v / 2$ has an open Euclidean disk $D \subset \mathbb{R}^2 \setminus \{0\}$ of radius $a \in (0, \rho_0)$ centered at $\rho_0 e^{i\phi_0}$; its radial coordinates lie in $(\rho_0 - a, \rho_0 + a) \subset (0, \rho_v)$, and its polar angles span $(\phi_0 - \arcsin(a/\rho_0), \phi_0 + \arcsin(a/\rho_0))$, a total angular width of $2\arcsin(a/\rho_0)$. The covering projection $\widetilde{U}_v \to U_v$ is injective on $D$ precisely when $2\arcsin(a/\rho_0) \le \Theta_v$. When $\Theta_v < \pi$, this holds for every $a < \rho_0 \sin(\Theta_v / 2)$; when $\Theta_v \ge \pi$ (including reflex cone angles $\Theta_v \in (2\pi, 4\pi)$), $2\arcsin(a/\rho_0) < \pi \le \Theta_v$ holds for every $a < \rho_0$.

**(2)** Shrinking $\rho_v > 0$ if necessary, assume the closed metric balls $\overline{B}_{\overline{M}}(v, \rho_v)$ are pairwise disjoint and isometric to closed model cones of radius $\rho_v$. Set $\rho_* := \frac{1}{2}\min_{v \in V} \rho_v > 0$ (if $V = \emptyset$, take $c = 1$ and skip the cone neighborhoods). On $\bigcup_{v \in V} (B(v, \rho_*) \setminus \{v\})$, part (1) provides embedded flat disks of radius $c_v r(x)$ with $c_v := \sin(\Theta_v / 2)$ for $\Theta_v < \pi$ and $c_v := 1$ for $\Theta_v \ge \pi$; put $c := \min_{v \in V} c_v \in (0, 1]$. On the compact complement $F := \overline{M} \setminus \bigcup_{v \in V} B(v, \rho_*) \subset M$, the injectivity radius of the flat metric is continuous and strictly positive, so it attains a positive minimum $r_1 > 0$. Setting $r_0 := \min(r_1, c\rho_*)$ gives an embedded flat disk of radius $\min(c\,r(x), r_0)$ around every $x \in M$. With $K = 4/c + 2$, whenever $0 < \varepsilon < r_0 / 4$ and $r(x) > (K - 2)\varepsilon = (4/c)\varepsilon$, we have $\min(c\,r(x), r_0) > 4\varepsilon$.

**(3)** When $L\varepsilon < \min_{v \in V} \rho_v$, $\{r \le L\varepsilon\}$ is the disjoint union over $v \in V$ of model cone disks of radius $L\varepsilon$ and area $\frac{1}{2}\Theta_v (L\varepsilon)^2$. Summing over $v \in V$ and dividing by $\operatorname{Area}(M) > 0$ yields the stated identity.

**(4)** A unit-speed geodesic curve $\gamma(t)$ on $M$ is $1$-Lipschitz in the metric of $\overline{M}$, so as $t$ approaches a finite maximal existence time $t_*$, $\gamma(t)$ is Cauchy in compact $\overline{M}$ and converges to a limit point $p \in \overline{M}$. If $p \in M$, an embedded flat disk around $p$ extends $\gamma$ past $t_*$. Hence every finite-time obstruction terminates at some $v \in V$. Fix $\delta_0 := \frac{1}{2}\min_{v \in V} \rho_v$. In a punctured cone $U_v$, lifting a geodesic to $\widetilde{U}_v \subset \mathbb{R}^2 \setminus \{0\}$ produces a Euclidean straight line; it terminates at the origin if and only if its direction is purely radial inward, so the set $E_v \subset SM$ of states in $U_v$ reaching $v$ within time $(0, \delta_0)$ without leaving $U_v$ is a smooth codimension-$1$ submanifold of $SM$, hence $\nu(E_v) = 0$.

Cover $M$ by a countable basis $\{B_n\}_{n \ge 1}$ of embedded open flat disks. If a regular state $z \in SM$ hits $v \in V$ at some finite time $t_* > 0$, choose rational times $0 = q_0 < q_1 < \dots < q_k < t_*$ with $t_* - q_k < \delta_0$ and disks $B_{n_1}, \dots, B_{n_k}$ covering the compact regular trajectory segment $\Psi_{[0, q_k]}(z)$ so that $\Psi_{[q_{j-1}, q_j]}(z) \subset B_{n_j}$ for $1 \le j \le k$ and $\Psi_{q_k}(z) \in E_v$. On the open set $W(n_1, \dots, n_k; q_1, \dots, q_k) \subset SM$ of states staying in those successive flat disks during $[q_{j-1}, q_j]$, the flow map $\Psi_{q_k}$ is a composition of flat translations in local Euclidean charts, hence a smooth local diffeomorphism preserving $dA\,d\theta$. Therefore $\Psi_{q_k}^{-1}(E_v) \cap W$ has $\nu$-measure zero. Taking the countable union over all finite tuples of disks, all rational step sequences, all $v \in V$, and both time directions (via time reversal $(x, v) \mapsto (x, -v)$) proves that the singular trajectory set is $\nu$-null.

On the full-measure regular set, $\Psi_t$ is defined for all $t \in \mathbb{R}$, satisfies $\Psi_{s+t} = \Psi_s \circ \Psi_t$, and preserves $\nu$ by local preservation in flat charts followed along finite chart covers. Strong continuity of $U_t u = u \circ \Psi_t$ on $L^2(SM, \nu)$ follows by dominated convergence on $C_c(SM)$ and density of $C_c(SM)$ in $L^2(SM, \nu)$. $\square$

## 3.2 Spatial regularization, localized spectral energy, and transverse rigidity

In any oriented flat chart $x = (x_1, x_2)$ on $M$ with unit tangent vector $v = (\cos\theta, \sin\theta)$, set
$$
\partial := \frac{1}{2}(\partial_{x_1} - i\partial_{x_2}), \qquad \bar\partial := \frac{1}{2}(\partial_{x_1} + i\partial_{x_2}),
$$
so that the geodesic vector field $X$ and the perpendicular parallel horizontal vector field $Y$ are
$$
X = e^{i\theta}\partial + e^{-i\theta}\bar\partial, \qquad Y = i e^{i\theta}\partial - i e^{-i\theta}\bar\partial.
$$
These are globally defined, locally commuting, formally skew-adjoint vector fields on $SM$. All distributional equations below are tested against $C_c^\infty(SM)$ (supported strictly away from $V$). Following Forni--Moll [FM25, Section 3] and OpenAI [OAI26a, Section 2; OAI26b, Section 2], decompose $u \in L^2(SM, \nu)$ into fiberwise angular Fourier modes $P_j u = u_j(x) e^{ij\theta}$ ($j \in \mathbb{Z}$), where $u_j(x) = \int_0^{2\pi} u(x, \theta) e^{-ij\theta} \frac{d\theta}{2\pi}$. Under an oriented chart transition $z' = e^{i\phi} z + c$, $\theta' = \theta + \phi$, so $u_j' = e^{-ij\phi} u_j$, $(\partial u_j)' = e^{-i(j+1)\phi}\partial u_j$, and $(\bar\partial u_j)' = e^{-i(j-1)\phi}\bar\partial u_j$. Thus each $u_j$ is a section of a flat unitary line bundle over $M$, and the distributional mode identities are
$$
(Xu)_j = \partial u_{j-1} + \bar\partial u_{j+1}, \qquad (Yu)_j = i\partial u_{j-1} - i\bar\partial u_{j+1}.
$$
Writing $\nabla$ for the flat spatial gradient at fixed chart angle, Parseval gives $\|\nabla u\|_2^2 = \|Xu\|_2^2 + \|Yu\|_2^2 = \sum_{j \in \mathbb{Z}} \|\nabla u_j\|_2^2$ whenever $Xu, Yu \in L^2(SM)$, and $|\nabla u_j|^2 = 2(|\partial u_j|^2 + |\bar\partial u_j|^2)$ pointwise. Fix $\lambda \in \mathbb{R}$ and put $A := X - i\lambda$, which is formally skew-adjoint.

Choose a nonnegative radial bump function $\rho \in C_c^\infty(\mathbb{R}^2)$ supported in $B(0, 1)$ with $\int_{\mathbb{R}^2} \rho = 1$, and set $\rho_\varepsilon(y) := \varepsilon^{-2}\rho(y/\varepsilon)$. With $K$ and $r_0$ from Lemma 3(2), for $0 < \varepsilon < r_0 / 4$ and $x \in M$ with $r(x) > K\varepsilon$, define spatial convolution at fixed parallel direction in the embedded flat disk $B(x, 4\varepsilon) \subset M$ by
$$
(S_\varepsilon u)(x, \theta) := \int_{\mathbb{R}^2} \rho_\varepsilon(y) u(x - y, \theta)\,dy,
$$
extended by zero to $\{r \le K\varepsilon\}$ (taking derivatives before zero extension). Radiality of $\rho$ makes $S_\varepsilon$ independent of the oriented flat chart.

**Lemma 4 (Localized spectral energy, spatial regularization, and individual coefficient regularity).** Let $(\overline{M}, V)$ satisfy the hypotheses of Theorem 1 and fix $\lambda \in \mathbb{R}$ and $A = X - i\lambda$. Then:

1. *(Localized spectral energy.)* Let $w \in L^2(SM)$ have compact spatial support in $M$ and be smooth in position with values in $L^2(S^1)$ in every flat chart. Suppose $Aw = 0$ over $M \setminus E$ for a measurable set $E \subset M$. Putting $D_j := \|\partial w_j\|_2^2$, one has $D_j = \|\bar\partial w_j\|_2^2 = \frac{1}{4}\|\nabla w_j\|_2^2$ and, for every $m \in \mathbb{Z}$,
   $$
   \frac{1}{2} D_m + D_{m+1} \le \|Aw\|_2 \|\mathbf{1}_E \nabla w\|_2 + \frac{\lambda^2}{2}\|w_{m+1}\|_2^2.
   $$
2. *(Spatial regularization.)* For every integer $\ell \ge 0$ and all $0 < \varepsilon < r_0 / 4$,
   $$
   \varepsilon^\ell \|\nabla^\ell S_\varepsilon u\|_{L^2(r > K\varepsilon)} \le C_\ell \|u\|_2, \qquad \varepsilon^\ell \|\nabla^\ell S_\varepsilon u\|_{L^\infty(r > K\varepsilon)} \le C_\ell \|u\|_\infty,
   $$
   with $\|S_\varepsilon u\|_\infty \le \|u\|_\infty$ and $S_\varepsilon u \to u$ in $L^2(SM)$ as $\varepsilon \to 0$ for every fixed $u \in L^2(SM)$. Moreover, $S_\varepsilon$ commutes locally with $X, Y, A$ in distributions; if $L > K + 4$ and $g \in L^2(SM)$ vanishes on $\{r < L\varepsilon\}$, then $S_\varepsilon g$ vanishes on $\{r < (L - 1)\varepsilon\}$, its zero extension has compact spatial support in $M$ with no boundary derivative, and $A(S_\varepsilon g) = S_\varepsilon(Ag)$ globally whenever $Ag \in L^2(SM)$.
3. *(Individual coefficient regularity.)* If $h \in L^\infty(SM)$ satisfies $\|h\|_\infty \le H$ and $(X - i\lambda)h = 0$ locally in distributions on $SM$, then every angular Fourier coefficient $h_j$ has a global weak flat gradient in $L^2(M)$ satisfying
   $$
   \|\nabla h_j\|_2 \le C_\lambda H \qquad (j \in \mathbb{Z}).
   $$

**Proof.** This adapts the unrefereed [OAI26b, Lemmas 3.1--3.3, pp. 5--7 (\nolinkurl{sections/energy.tex})] to $(\overline{M}, V)$ using Lemma 3; we give the self-contained proof.

**(1)** Since $w$ has compact spatial support in $M$ and is spatially smooth, integration by parts in flat charts (where $\partial^* = -\bar\partial$, $\bar\partial^* = -\partial$, $[\partial, \bar\partial] = 0$, and constant unitary transition factors cancel) yields $\|\partial w_j\|_2^2 = \|\bar\partial w_j\|_2^2 = \frac{1}{4}\|\nabla w_j\|_2^2$. Set $C_j := \operatorname{Re}\langle i\lambda w_{j+1}, \partial w_j \rangle$. Using $(Aw)_{j+1} = \partial w_j + \bar\partial w_{j+2} - i\lambda w_{j+1}$, expanding $\operatorname{Re}\langle \partial w_j + \bar\partial w_{j+2}, \partial w_j - \bar\partial w_{j+2} \rangle = D_j - D_{j+2}$, and integrating by parts in the spectral term,
$$
\begin{aligned}
\operatorname{Re}\langle i\lambda w_{j+1}, \bar\partial w_{j+2} \rangle
  &= \operatorname{Re}\langle -i\lambda \partial w_{j+1}, w_{j+2} \rangle \\
  &= \operatorname{Re}\langle w_{j+2}, -i\lambda \partial w_{j+1} \rangle
  = \operatorname{Re}\langle i\lambda w_{j+2}, \partial w_{j+1} \rangle = C_{j+1},
\end{aligned}
$$
we obtain the spectral telescoping identity
$$
D_j - D_{j+2} = \operatorname{Re}\langle (Aw)_{j+1}, \partial w_j - \bar\partial w_{j+2} \rangle + C_j - C_{j+1}.
$$
Summing over every integer $j = m, m+1, \dots, N$ yields
$$
D_m + D_{m+1} - D_{N+1} - D_{N+2} = \sum_{j=m}^N \operatorname{Re}\langle (Aw)_{j+1}, \partial w_j - \bar\partial w_{j+2} \rangle + C_m - C_{N+1}.
$$
Because $w$ and $\nabla w$ belong to $L^2(SM)$, Parseval implies $D_k \to 0$ and $|C_k| \le |\lambda|\|w_{k+1}\|_2 \sqrt{D_k} \to 0$ as $k \to +\infty$. Passing $N \to +\infty$, using that $Aw$ vanishes outside $E$, Cauchy--Schwarz, and the pointwise bound $\sum_{j \ge m} |\partial w_j - \bar\partial w_{j+2}|^2 \le 2\sum_{j \in \mathbb{Z}}(|\partial w_j|^2 + |\bar\partial w_j|^2) = \sum_{j \in \mathbb{Z}} |\nabla w_j|^2$ gives
$$
D_m + D_{m+1} \le \|Aw\|_2 \|\mathbf{1}_E \nabla w\|_2 + |C_m|.
$$
Since $|C_m| \le |\lambda|\|w_{m+1}\|_2 \sqrt{D_m} \le \frac{1}{2}D_m + \frac{\lambda^2}{2}\|w_{m+1}\|_2^2$, subtracting $\frac{1}{2}D_m$ yields the claimed inequality.

**(2)** By Lemma 3(2), for $0 < \varepsilon < r_0 / 4$ every point $x$ with $r(x) > (K - 2)\varepsilon$ has an embedded flat disk of radius $4\varepsilon$. Inside a common flat chart containing nearby convolution disks, $S_\varepsilon$ is ordinary Euclidean spatial convolution at fixed parallel angle, whose kernel and $\varepsilon^\ell$-scaled derivatives have uniformly bounded $L^1$ norms. Schur's test (or Cauchy--Schwarz) and parallel-transport preservation of angular measure yield the $L^2$ and $L^\infty$ bounds; nonnegativity and mass one give $\|S_\varepsilon u\|_\infty \le \|u\|_\infty$; constant-coefficient differentiation proves local commutation with $X, Y, A$. Approximate-identity convergence on $C_c^\infty(SM)$ and the uniform $L^2$ bound give $S_\varepsilon u \to u$ in $L^2(SM)$. Since $r$ is $1$-Lipschitz, if $g = 0$ on $\{r < L\varepsilon\}$ with $L > K + 4$, then every point in $B(x, \varepsilon)$ for $r(x) < (L - 1)\varepsilon$ lies in $\{r < L\varepsilon\}$, so $S_\varepsilon g = 0$ on $\{K\varepsilon < r < (L - 1)\varepsilon\}$; zero extension to $\{r \le K\varepsilon\}$ therefore creates no boundary derivative, and local commutation gives $A(S_\varepsilon g) = S_\varepsilon(Ag)$ globally.

**(3)** Fix a smooth cutoff $\chi_\varepsilon \in C^\infty(M)$ equal to $0$ on $\{r \le (K + 1)\varepsilon\}$ and $1$ on $\{r \ge (K + 2)\varepsilon\}$, with $0 \le \chi_\varepsilon \le 1$ and $|\nabla\chi_\varepsilon| \le C/\varepsilon$ (constructed on the disjoint cone annuli $\{(K+1)\varepsilon \le r \le (K+2)\varepsilon\}$ for small $\varepsilon$). Set $w_\varepsilon := \chi_\varepsilon S_\varepsilon h$, extended by zero near $V$. Then $w_\varepsilon$ has compact spatial support in $M$, is spatially smooth, and satisfies $Aw_\varepsilon = (X\chi_\varepsilon) S_\varepsilon h$ by local commutation and $Ah = 0$. Thus $Aw_\varepsilon$ is supported over the transition annuli $E_\varepsilon := \{(K+1)\varepsilon \le r \le (K+2)\varepsilon\}$, which by Lemma 3(3) satisfy $\bar{A}(E_\varepsilon) = O(\varepsilon^2)$. On $E_\varepsilon$, part (2) gives $|Aw_\varepsilon| + |\nabla w_\varepsilon| \le CH / \varepsilon$, hence $\|Aw_\varepsilon\|_2 \le CH$ and $\|\mathbf{1}_{E_\varepsilon}\nabla w_\varepsilon\|_2 \le CH$. Also $\|(w_\varepsilon)_{j+1}\|_2 \le \|w_\varepsilon\|_2 \le H$. Applying part (1) bounds $\|\nabla (w_\varepsilon)_j\|_2 \le C_\lambda H$ uniformly in $\varepsilon$ and $j$. As $\varepsilon \to 0$, $w_\varepsilon \to h$ in $L^2(SM)$ by part (2) and Lemma 3(3). For each fixed $j$, extracting a weakly convergent subsequence of $\nabla (w_\varepsilon)_j$ in $L^2$, testing in regular flat charts to identify the weak limit as $\nabla h_j$, and applying weak lower semicontinuity proves $\|\nabla h_j\|_2 \le C_\lambda H$. $\square$

**Proposition 5 (Transverse rigidity of bounded geodesic eigenfunctions on closed flat cone surfaces).** Let $(\overline{M}, V)$ satisfy the hypotheses of Theorem 1. Suppose $\lambda \in \mathbb{R}$ and $f \in L^\infty(SM, \nu)$ satisfy
$$
f \circ \Psi_t = e^{i\lambda t} f \qquad \text{in } L^2(SM, \nu) \quad \text{for every } t \in \mathbb{R}.
$$
Then $f$ has square-integrable horizontal weak derivatives on $SM$ satisfying
$$
Xf = i\lambda f, \qquad Yf = 0, \qquad \|\nabla f\|_2^2 = \lambda^2 \|f\|_2^2.
$$

**Proof.** This adapts the unrefereed [OAI26b, Proposition 2.1, pp. 4 and 8--11 (\nolinkurl{sections/geometry.tex} and \nolinkurl{sections/rigidity.tex})] to $(\overline{M}, V)$. Put $H := \|f\|_\infty$ and $A := X - i\lambda$. Testing $f \circ \Psi_t = e^{i\lambda t} f$ against $\varphi \in C_c^\infty(SM)$ via measure preservation gives $\langle f, \varphi \circ \Psi_{-t} \rangle = e^{i\lambda t}\langle f, \varphi \rangle$; differentiating at $t = 0$ on a compact regular neighborhood of $\operatorname{supp}(\varphi)$ gives $Af = 0$ locally in distributions. By Lemma 4(3), $\|\nabla f_j\|_2 \le C_\lambda H$ for every $j \in \mathbb{Z}$.

*Step 1: Boundary modes of a Fourier tail.* Fix $m \in \mathbb{Z}$ and define $U := \sum_{j \ge m} P_j f \in L^2(SM)$, $b := \bar\partial f_m$, $a := \partial f_{m-1}$, and the global $L^2(SM)$ field
$$
B := b(x) e^{i(m-1)\theta} - a(x) e^{im\theta}.
$$
For every $N \ge m + 2$, the mode recurrence $(A P_j f) = (\partial f_j) e^{i(j+1)\theta} + (\bar\partial f_j) e^{i(j-1)\theta} - i\lambda f_j e^{ij\theta}$ telescopes on finite tails to
$$
A\sum_{j=m}^N P_j f = B - (\bar\partial f_{N+1}) e^{iN\theta} + (\partial f_N) e^{i(N+1)\theta}.
$$
By Lemma 4(3), the two upper remainder terms are uniformly bounded in $L^2(SM)$ while their angular frequencies tend to $+\infty$, so they converge weakly to $0$ in $L^2(SM)$. Since the finite tails converge strongly to $U$ in $L^2(SM)$, we obtain $AU = B$ locally in distributions on $SM$.

*Step 2: Long clearance segments and twisted time averages.* Fix $L > K + 4$, $s \in (0, 1)$, and $0 < \varepsilon < \min(r_0 / 4, \rho_{\min} / (L + 1))$, and set $T := s / \varepsilon$. Let $G_\varepsilon \subset SM$ be the set of regular states $z$ whose trajectory segment $\{\Psi_t z : 0 \le t \le T\}$ lies entirely over $\{r > L\varepsilon\}$. Because $r$ is $1$-Lipschitz along unit-speed geodesics, any failure of $r(\Psi_t z) > L\varepsilon$ on $[0, T]$ is detected on a uniform time mesh of spacing at most $\varepsilon$ (at most $T/\varepsilon + 2$ points) by a visit to $\{r \le (L + 1)\varepsilon\}$. Measure preservation and Lemma 3(3) therefore give
$$
\nu(SM \setminus G_\varepsilon) \le (T/\varepsilon + 2)\,\bar{A}\{r \le (L+1)\varepsilon\} \le C(T\varepsilon + \varepsilon^2) = C(s + \varepsilon^2).
$$
Set $q_\varepsilon := f\mathbf{1}_{G_\varepsilon}$ and form the twisted negative-time average
$$
g_\varepsilon := \frac{1}{T}\int_0^T e^{i\lambda t} (q_\varepsilon \circ \Psi_{-t})\,dt.
$$
Since $f \circ \Psi_{-t} = e^{-i\lambda t} f$ in $L^2$, replacing $q_\varepsilon$ by $f$ in the integrand reproduces $f$. Hence $\|g_\varepsilon\|_\infty \le H$ and
$$
\|g_\varepsilon - f\|_2 \le \frac{1}{T}\int_0^T \|q_\varepsilon - f\|_2\,dt \le H\,\nu(SM \setminus G_\varepsilon)^{1/2} \le CH\sqrt{s + \varepsilon^2}.
$$
Testing $g_\varepsilon$ against $\varphi \in C_c^\infty(SM)$, changing variables by $\Psi_t$, and using $\frac{d}{dt}\bigl(e^{i\lambda t}\overline{\varphi(\Psi_t z)}\bigr) = e^{i\lambda t}\overline{(A\varphi)(\Psi_t z)}$ along every regular orbit gives the distributional identity (without differentiating $\mathbf{1}_{G_\varepsilon}$)
$$
Ag_\varepsilon = \frac{1}{T}\bigl(q_\varepsilon - e^{i\lambda T} q_\varepsilon \circ \Psi_{-T}\bigr), \qquad \|Ag_\varepsilon\|_2 \le \frac{2H}{T}.
$$
Because $\Psi_t(G_\varepsilon) \subset \{r > L\varepsilon\}$ for all $0 \le t \le T$, both $g_\varepsilon$ and $Ag_\varepsilon$ vanish over $\{r < L\varepsilon\}$. Set $w_\varepsilon := S_\varepsilon g_\varepsilon$ (zero-extended near $V$). By Lemma 4(2), $w_\varepsilon$ has compact spatial support in $M$, is spatially smooth with all spatial derivatives in $L^2$, satisfies $Aw_\varepsilon = S_\varepsilon Ag_\varepsilon$ globally, and obeys
$$
\|w_\varepsilon\|_\infty \le H, \qquad \|Aw_\varepsilon\|_2 \le \frac{CH}{T}, \qquad \|\nabla w_\varepsilon\|_2 \le \frac{CH}{\varepsilon}, \qquad \|YAw_\varepsilon\|_2 \le \frac{CH}{T\varepsilon} = \frac{CH}{s}.
$$

*Step 3: First limit ($\varepsilon \to 0$ at fixed $s$).* At fixed $s > 0$, $YAw_\varepsilon$ is bounded in $L^2(SM)$ while $Aw_\varepsilon \to 0$ in $L^2(SM)$. For every $\varphi \in C_c^\infty(SM)$, $\langle YAw_\varepsilon, \varphi \rangle = -\langle Aw_\varepsilon, Y\varphi \rangle \to 0$; by density of $C_c^\infty(SM)$ in $L^2(SM)$, $YAw_\varepsilon \rightharpoonup 0$ weakly in $L^2(SM)$. Approximating $Yw_\varepsilon$ by its finite angular Fourier partial sums (which belong to $C_c^\infty(SM)$ and converge to $Yw_\varepsilon$ together with their first horizontal derivatives in $L^2$) allows testing $AU = B$ against $Yw_\varepsilon$; since $[X, Y] = 0$ gives $AY = YA$, we obtain
$$
\langle B, Yw_\varepsilon \rangle = -\langle U, AYw_\varepsilon \rangle = -\langle U, YAw_\varepsilon \rangle \longrightarrow 0 \qquad (\varepsilon \to 0,\ s \text{ fixed}).
$$
Applying Lemma 4(1) with $E = M$ and the bounds above gives $\|\nabla (w_\varepsilon)_j\|_2^2 \le CH^2(s^{-1} + \lambda^2)$ for all $j \in \mathbb{Z}$. Extract a sequence $\varepsilon \downarrow 0$ along which $w_\varepsilon \rightharpoonup h_s$ weakly in $L^2(SM)$. Weak closedness of $\{u \in L^2 : |u| \le H\text{ a.e.}\}$ gives $\|h_s\|_\infty \le H$; $Aw_\varepsilon \to 0$ in $L^2$ gives $Ah_s = 0$ locally in distributions; writing $w_\varepsilon - f = S_\varepsilon(g_\varepsilon - f) + (S_\varepsilon f - f)$ and using Lemma 4(2) gives $\|h_s - f\|_2 \le CH\sqrt{s}$. Only the four coefficients with indices $m-2, m-1, m, m+1$ enter $(P_{m-1} + P_m)Yw_\varepsilon$; passing to a further subsequence on which their global $L^2$ gradients converge weakly (identified locally as those of $h_s$) and passing to the limit in $\langle B, Yw_\varepsilon \rangle \to 0$ yields
$$
\langle B, (P_{m-1} + P_m)Yh_s \rangle = 0.
$$

*Step 4: Second limit ($s \to 0$) and sharp energy bound.* Because $h_s$ satisfies $\|h_s\|_\infty \le H$ and the exact local equation $Ah_s = 0$, Lemma 4(3) supplies the $s$-independent bound $\|\nabla(h_s)_j\|_2 \le C_\lambda H$ for all $j \in \mathbb{Z}$. Taking $s \downarrow 0$, we have $h_s \to f$ strongly in $L^2(SM)$ (from $\|h_s - f\|_2 \le CH\sqrt{s}$); extracting a subsequence along which the gradients of modes $m-2, m-1, m, m+1$ converge weakly in $L^2$ to those of $f$ passes the pairing to the limit:
$$
\langle B, (P_{m-1} + P_m)Yf \rangle = 0.
$$
Now $Af = 0$ in modes $m-1$ and $m$ reads $\partial f_{m-2} + \bar\partial f_m = i\lambda f_{m-1}$ and $\partial f_{m-1} + \bar\partial f_{m+1} = i\lambda f_m$. Substituting into $(Yf)_j = i\partial f_{j-1} - i\bar\partial f_{j+1}$ gives
$$
(Yf)_{m-1} = -\lambda f_{m-1} - 2i b, \qquad (Yf)_m = \lambda f_m + 2i a.
$$
Inserting these into $\langle B, (P_{m-1} + P_m)Yf \rangle = \langle b, (Yf)_{m-1} \rangle - \langle a, (Yf)_m \rangle = 0$ (with first-slot linearity) yields
$$
2i\bigl(\|b\|_2^2 + \|a\|_2^2\bigr) = \lambda\bigl(\langle b, f_{m-1} \rangle + \langle a, f_m \rangle\bigr).
$$
Taking absolute values and applying Cauchy--Schwarz gives
$$
\|\bar\partial f_m\|_2^2 + \|\partial f_{m-1}\|_2^2 \le \frac{\lambda^2}{4}\bigl(\|f_{m-1}\|_2^2 + \|f_m\|_2^2\bigr)
$$
(valid both when the left side is zero and, after dividing by its square root, when it is positive). Summing over all $m \in \mathbb{Z}$ gives
$$
\sum_{j \in \mathbb{Z}} \|\nabla f_j\|_2^2 = 2\sum_{j \in \mathbb{Z}}\bigl(\|\partial f_j\|_2^2 + \|\bar\partial f_j\|_2^2\bigr) \le \lambda^2 \|f\|_2^2.
$$
Thus the horizontal weak derivatives of the angular partial sums of $f$ converge in $L^2(SM)$ to the weak horizontal derivatives $Xf, Yf \in L^2(SM)$, and Parseval gives $\|Xf\|_2^2 + \|Yf\|_2^2 = \|\nabla f\|_2^2 \le \lambda^2\|f\|_2^2$. Since $Xf = i\lambda f$, we already have $\|Xf\|_2^2 = \lambda^2\|f\|_2^2$, forcing $Yf = 0$ and $\|\nabla f\|_2^2 = \lambda^2\|f\|_2^2$. $\square$

## 3.3 Finite generation, developing-map rigidity, and proof of Theorem 1

**Lemma 6 (Existence of a single irrational holonomy rotation via finite generation).** Let $(\overline{M}, V)$ be a closed, connected, oriented flat cone surface with finite singular set $V$, and put $M := \overline{M} \setminus V$. Then $\pi_1(M)$ is finitely generated. Consequently, if $\operatorname{hol}(\pi_1(M)) \subset SO(2)$ is infinite, there exists $\gamma_0 \in \pi_1(M)$ whose rotational holonomy $R_{\gamma_0} = \operatorname{hol}(\gamma_0)$ has infinite order in $SO(2)$ (i.e., rotation by an irrational multiple of $2\pi$).

**Proof.** Every point of $M$ has a Euclidean disk neighborhood, and every $v \in V$ has a cone neighborhood homeomorphic to an open disk $\mathbb{R}^2$, so $\overline{M}$ is a closed, connected, orientable topological surface of some finite genus $g \ge 0$, and $V$ is a finite set of cardinality $k = |V| \ge 0$. Removing $k$ points from a closed orientable surface of genus $g$ yields a surface $M$ whose fundamental group $\pi_1(M)$ is finitely generated (by $2g$ standard handle generators when $k = 0$, or freely by $2g + k - 1$ generators when $k \ge 1$). Therefore the homomorphic image $\Gamma := \operatorname{hol}(\pi_1(M)) \subset SO(2)$ is a finitely generated abelian group. By the structure theorem for finitely generated abelian groups, $\Gamma \cong \mathbb{Z}^r \oplus T$ with finite torsion subgroup $T$. Since $\Gamma$ is infinite, $r \ge 1$, so $\Gamma$ contains an element $R_{\gamma_0}$ of infinite order, which is a rotation in $SO(2)$ by an angle $\varphi_0$ with $\varphi_0 / (2\pi) \notin \mathbb{Q}$. $\square$

*(Remark: Finiteness of $V$ is essential in Lemma 6, because the torsion group $\mathbb{Q}/\mathbb{Z} \subset SO(2)$ is infinite yet contains no element of infinite order.)*

**Lemma 7 (Elimination of nonconstant eigenfunctions and nonzero frequencies on $(\overline{M}, V)$).** Under the hypotheses of Theorem 1, suppose $\operatorname{hol}(\pi_1(M)) \subset SO(2)$ is infinite, and let $f \in L^2(SM, \nu)$ satisfy $f \circ \Psi_t = e^{i\lambda t} f$ in $L^2(SM, \nu)$ for all $t \in \mathbb{R}$ and some $\lambda \in \mathbb{R}$. Then $f$ is constant $\nu$-a.e.; if that constant is nonzero, then $\lambda = 0$.

**Proof.** Replacing $f$ by $\tilde{f}_b := f / (1 + |f|)$ reduces to the bounded case: the map $z \mapsto z / (1 + |z|)$ is bounded, injective on $\mathbb{C}$, and commutes with multiplication by unit complex scalars $e^{i\lambda t}$, so $\tilde{f}_b \in L^\infty(SM, \nu)$ is a bounded eigenfunction with the same frequency $\lambda$, and constancy of $\tilde{f}_b$ implies constancy of $f$. Assume henceforth that $f \in L^\infty(SM, \nu)$.

By Proposition 5, $Xf = i\lambda f$ and $Yf = 0$ in $L^2(SM, \nu)$, so in every oriented flat chart on $M$ we have $\nabla f = i\lambda v f$ distributionally. Let $\pi : \widetilde{M} \to M$ be the universal covering of the connected flat surface $M$, with left deck action of $\pi_1(M)$. Because $\widetilde{M}$ is simply connected and flat, it admits an orientation-preserving local Euclidean isometry (the developing map) $D : \widetilde{M} \to \mathbb{R}^2$ together with an affine holonomy homomorphism $\rho : \pi_1(M) \to \operatorname{Isom}^+(\mathbb{R}^2)$ of the form
$$
D(\gamma \cdot \tilde{x}) = \rho(\gamma)(D(\tilde{x})) = R_\gamma D(\tilde{x}) + t_\gamma \qquad (\tilde{x} \in \widetilde{M},\; \gamma \in \pi_1(M)),
$$
where $R_\gamma = \operatorname{hol}(\gamma) \in SO(2)$ and $t_\gamma \in \mathbb{R}^2$. Identifying $S\widetilde{M} \cong \widetilde{M} \times S^1$ via $dD$, the differential of $\gamma$ sends $(\tilde{x}, v) \mapsto (\gamma \cdot \tilde{x}, R_\gamma v)$. Pulling back $f$ to $\tilde{f}(\tilde{x}, v) := f(\pi(\tilde{x}), d\pi(v))$ gives a bounded measurable function on $\widetilde{M} \times S^1$ satisfying $\nabla_{\tilde{x}} \tilde{f} = i\lambda v \tilde{f}$ distributionally in every flat chart on $\widetilde{M}$, together with deck invariance $\tilde{f}(\gamma \cdot \tilde{x}, R_\gamma v) = \tilde{f}(\tilde{x}, v)$ a.e.

Hence the phase-removed function $u(\tilde{x}, v) := e^{-i\lambda D(\tilde{x}) \cdot v} \tilde{f}(\tilde{x}, v)$ satisfies $\nabla_{\tilde{x}} u = 0$ distributionally on every connected flat chart of $\widetilde{M}$. Taking angular Fourier coefficients in $v$, each coefficient $u_k(\tilde{x})$ has zero weak gradient on every connected chart and is therefore constant on connected $\widetilde{M}$. Thus there exists a bounded measurable function $c : S^1 \to \mathbb{C}$ such that
$$
\tilde{f}(\tilde{x}, v) = c(v) e^{i\lambda D(\tilde{x}) \cdot v} \qquad \text{for a.e. } (\tilde{x}, v) \in \widetilde{M} \times S^1.
$$
Substituting this into deck invariance $\tilde{f}(\gamma \cdot \tilde{x}, R_\gamma v) = \tilde{f}(\tilde{x}, v)$, using $R_\gamma D(\tilde{x}) \cdot (R_\gamma v) = D(\tilde{x}) \cdot v$ (since $R_\gamma \in SO(2)$), and cancelling the nonzero factor $e^{i\lambda D(\tilde{x}) \cdot v}$ yields
$$
c(R_\gamma v) e^{i\lambda t_\gamma \cdot (R_\gamma v)} = c(v) \qquad \text{for a.e. } v \in S^1,\ \forall \gamma \in \pi_1(M).
$$

By Lemma 6, choose $\gamma_0 \in \pi_1(M)$ such that $R_{\gamma_0} \in SO(2)$ is a rotation by an irrational multiple $\varphi_0$ of $2\pi$. In particular $R_{\gamma_0} \neq I$, so $I - R_{\gamma_0}$ is invertible on $\mathbb{R}^2$ and $\rho(\gamma_0)$ has the unique fixed point $p_* := (I - R_{\gamma_0})^{-1} t_{\gamma_0} \in \mathbb{R}^2$. Shift the developing map to $\widetilde{D}(\tilde{x}) := D(\tilde{x}) - p_*$; its affine holonomy is $\tilde{\rho}(\gamma)(y) = R_\gamma y + \tilde{t}_\gamma$ with
$$
\tilde{t}_\gamma := t_\gamma + (R_\gamma - I) p_*, \qquad \tilde{t}_{\gamma_0} = t_{\gamma_0} + (R_{\gamma_0} - I)(I - R_{\gamma_0})^{-1} t_{\gamma_0} = 0.
$$
Defining $\tilde{c}(v) := c(v) e^{i\lambda p_* \cdot v}$ gives $\tilde{f}(\tilde{x}, v) = \tilde{c}(v) e^{i\lambda \widetilde{D}(\tilde{x}) \cdot v}$ and
$$
\tilde{c}(R_\gamma v) e^{i\lambda \tilde{t}_\gamma \cdot (R_\gamma v)} = \tilde{c}(v) \qquad \text{for a.e. } v \in S^1,\ \forall \gamma \in \pi_1(M).
$$
At $\gamma = \gamma_0$ this reads $\tilde{c}(R_{\gamma_0} v) = \tilde{c}(v)$ a.e. on $S^1$. Passing to circle Fourier coefficients $\widehat{\tilde{c}}(k)$ yields $e^{ik\varphi_0}\widehat{\tilde{c}}(k) = \widehat{\tilde{c}}(k)$ for all $k \in \mathbb{Z}$; since $\varphi_0 / (2\pi) \notin \mathbb{Q}$, $\widehat{\tilde{c}}(k) = 0$ for every $k \neq 0$, so $\tilde{c}(v) \equiv c_0$ is constant a.e. on $S^1$.

If $c_0 = 0$, then $f = 0$ a.e. Suppose $c_0 \neq 0$ and, for contradiction, $\lambda \neq 0$. Cancelling $c_0$ in the deck relation gives $e^{i\lambda \tilde{t}_\gamma \cdot (R_\gamma v)} = 1$ for a.e. $v \in S^1$, hence for all $v \in S^1$ by continuity. Since $\tilde{t}_\gamma \cdot (R_\gamma v)$ fills the interval $[-\|\tilde{t}_\gamma\|, \|\tilde{t}_\gamma\|]$ and $\lambda \neq 0$, this forces $\tilde{t}_\gamma = 0$ for every $\gamma \in \pi_1(M)$.

Consequently $\widetilde{D}(\gamma \cdot \tilde{x}) = R_\gamma \widetilde{D}(\tilde{x})$ for all $\gamma \in \pi_1(M)$. Because each $R_\gamma \in SO(2)$ preserves Euclidean norm, the function $r_{\widetilde{D}}(x) := \|\widetilde{D}(\tilde{x})\|$ ($x = \pi(\tilde{x})$) is independent of the choice of lift $\tilde{x}$ and defines a continuous nonnegative function on $M$. Near any cone point $v \in V$ of cone angle $\Theta_v > 0$, a connected component $\widetilde{U}_v \cong (0, \rho_v) \times \mathbb{R}$ of $\pi^{-1}(U_v)$ develops into $\mathbb{C} \cong \mathbb{R}^2$ by an orientation-preserving local Euclidean isometry of the exact form
$$
\widetilde{D}(\rho, \phi) = q_v + \rho e^{i(\phi + \phi_0)} \qquad ((\rho, \phi) \in (0, \rho_v) \times \mathbb{R})
$$
for constants $q_v \in \mathbb{C}$ and $\phi_0 \in \mathbb{R}$ (with $|q_v|$ independent of the component of $\pi^{-1}(U_v)$ because deck transformations act transitively and preserve norm). As $\rho \to 0^+$, $\|\widetilde{D}(\rho, \phi)\| \to |q_v|$ uniformly, so $r_{\widetilde{D}}$ extends continuously to the compact completion $\overline{M}$ with $r_{\widetilde{D}}(v) = |q_v|$. Since $\widetilde{D}$ is a local isometry on the nonempty open set $M$, $r_{\widetilde{D}}$ is not identically zero. By compactness of $\overline{M}$, $r_{\widetilde{D}}$ attains a strictly positive global maximum $R_{\max} := \max_{\overline{M}} r_{\widetilde{D}} > 0$ at some point $x_* \in \overline{M}$. We exclude all three possibilities for $x_*$:

- *Case 1: $x_* \in M$.* On an embedded flat disk $B(x_*, \delta) \subset M$, $\widetilde{D}$ maps $B(x_*, \delta)$ isometrically onto the Euclidean disk $B(y_*, \delta) \subset \mathbb{R}^2$ centered at $y_* = \widetilde{D}(\tilde{x}_*)$ with $\|y_*\| = R_{\max} > 0$. In this disk $\Delta(r_{\widetilde{D}}^2) = 4 > 0$, and explicitly the point $y_* + (\delta / 2)(y_* / \|y_*\|) \in B(y_*, \delta)$ has norm $R_{\max} + \delta / 2 > R_{\max}$, contradicting maximality.
- *Case 2: $x_* = v \in V$ with $\Theta_v \notin 2\pi\mathbb{Z}$.* The puncture deck transformation $\gamma_v \in \pi_1(M)$ acts on $\widetilde{U}_v$ by $(\rho, \phi) \mapsto (\rho, \phi + \Theta_v)$, so
  $$
  \widetilde{D}(\gamma_v \cdot (\rho, \phi)) = q_v + \rho e^{i(\phi + \phi_0 + \Theta_v)} = e^{i\Theta_v}\widetilde{D}(\rho, \phi) + (1 - e^{i\Theta_v}) q_v.
  $$
  Thus $\tilde{t}_{\gamma_v} = (1 - e^{i\Theta_v}) q_v$. Since $\tilde{t}_{\gamma_v} = 0$ and $e^{i\Theta_v} \neq 1$, we get $q_v = 0$, so $r_{\widetilde{D}}(v) = 0 < R_{\max}$, a contradiction.
- *Case 3: $x_* = v \in V$ with $\Theta_v \in 2\pi\mathbb{Z}_{\ge 1}$.* Write $q_v = R_{\max} e^{i\psi}$. Since $\phi$ ranges over $\mathbb{R}$, choosing $\phi = \psi - \phi_0$ and $\rho = \rho_v / 2 \in (0, \rho_v)$ gives $\widetilde{D}(\rho_v/2, \psi - \phi_0) = (R_{\max} + \rho_v / 2) e^{i\psi}$, so $r_{\widetilde{D}}$ takes the value $R_{\max} + \rho_v / 2 > R_{\max}$ in $U_v$, contradicting maximality.

This contradiction forces $\lambda = 0$, whence $\tilde{f} \equiv c_0$ and $f \equiv c_0$ $\nu$-a.e. $\square$

**Lemma 8 (Spectral criterion for weak mixing).** Let $(\Omega, \nu)$ be a standard probability space and let $\Psi_t$ be a measure-preserving flow whose Koopman operators $U_t h := h \circ \Psi_t$ form a strongly continuous unitary group on $L^2(\Omega, \nu)$. If the only $L^2$ eigenfunctions of $\Psi_t$ are constants, then $\Psi_t$ is weakly mixing.

**Proof.** This is the standard compact-operator proof (also recalled in [OAI26b, Lemma 5.2, p. 12 (\nolinkurl{sections/conclusion.tex})]). The $\lambda = 0$ case shows $\Psi_t$ is ergodic. If $\Psi_t \times \Psi_t$ were not ergodic, there would exist a nonzero $(\Psi_t \times \Psi_t)$-invariant kernel $K \in L^2(\Omega \times \Omega, \nu \otimes \nu)$ of mean zero. Each marginal $x \mapsto \int K(x, y)\,d\nu(y)$ and $y \mapsto \int K(x, y)\,d\nu(x)$ is $\Psi_t$-invariant, hence constant by ergodicity, and therefore zero by the zero total mean. Thus the Hilbert--Schmidt operator $(Th)(x) := \int K(x, y) h(y)\,d\nu(y)$ maps $L^2_0(\Omega, \nu) := \{h \in L^2 : \int h\,d\nu = 0\}$ into itself, is nonzero on $L^2_0(\Omega, \nu)$, and commutes with every $U_t$ by product invariance of $K$. Consequently $T^*T$ restricted to $L^2_0(\Omega, \nu)$ is a nonzero positive compact self-adjoint operator commuting with every $U_t$. Pick a positive eigenvalue $\mu > 0$ of $T^*T$; its nonzero finite-dimensional eigenspace $E_\mu \subset L^2_0(\Omega, \nu)$ is invariant under the commuting unitary family $\{U_t\}_{t \in \mathbb{R}}$. Simultaneous diagonalization yields a nonzero common eigenvector $h \in E_\mu$ with $U_t h = \chi(t) h$; strong continuity of $U_t$ makes $\chi : \mathbb{R} \to S^1$ a continuous group homomorphism, so $\chi(t) = e^{i\lambda t}$ for some $\lambda \in \mathbb{R}$. This produces a nonconstant eigenfunction $h \in L^2_0(\Omega, \nu)$, a contradiction. $\square$

**Proof of Theorem 1.**
$(1) \implies (2)$: If $A \subset SM$ is $\Psi_t$-invariant, then $A \times SM$ is $(\Psi_t \times \Psi_t)$-invariant, so $\nu(A) = (\nu \otimes \nu)(A \times SM) \in \{0, 1\}$.

$(2) \implies (3)$: We prove the contrapositive. Suppose $\Gamma := \operatorname{hol}(\pi_1(M)) \subset SO(2)$ is finite of order $d \ge 1$ (note that this includes the flat torus $V = \emptyset$, where $d = 1$). Every finite subgroup of $SO(2)$ is cyclic of order $d$, generated by rotation by $2\pi / d$. Fix a basepoint $x_0 \in M$ and a reference vector $v_0 \in S_{x_0} M$. For any $(x, v) \in SM$, parallel transport $v$ to $S_{x_0} M$ along any path in $M$ from $x$ to $x_0$, and let $\theta(x, v) \in \mathbb{R} / 2\pi\mathbb{Z}$ be the oriented angle from $v_0$ to the transported vector. Different paths change $\theta(x, v)$ by an element of $\Gamma$, i.e., an integer multiple of $2\pi / d$. Hence $F(x, v) := \cos(d\,\theta(x, v))$ is globally well-defined, bounded, measurable, nonconstant (taking values across $[-1, 1]$ on every fiber $S_x M$), and constant along every regular geodesic (because geodesics are parallel-transported). Thus $F \circ \Psi_t = F$ a.e., so $\Psi_t$ is not ergodic.

$(3) \implies (1)$: Assume $\operatorname{hol}(\pi_1(M))$ is infinite. By Lemma 3(4), $U_t u = u \circ \Psi_t$ is a strongly continuous unitary group on $L^2(SM, \nu)$. By Lemma 7, the only $L^2$ eigenfunctions of $\Psi_t$ are constants. By Lemma 8, $\Psi_t$ is weakly mixing. $\square$

## 3.4 Flat double, holonomy identification, and proof of Corollary 2

**Lemma 9 (Oriented flat double and holonomy identification $\operatorname{hol}(\pi_1(M)) = G \cap SO(2)$).** Let $Q \subset \mathbb{R}^2$ satisfy the hypotheses of Corollary 2, with open boundary sides $e_1, \dots, e_m$ of its path-metric completion $\widehat{Q}$ and linear reflection group $G = \langle r_1, \dots, r_m \rangle \subset O(2)$. Gluing two oppositely oriented copies $\widehat{Q}_+, \widehat{Q}_-$ of $\widehat{Q}$ along corresponding open sides $e_k$ yields a closed, connected, oriented flat cone surface $(\overline{M}, V)$ with finite singular set $V$ and strictly positive cone angles $\Theta_v = 2\alpha_v > 0$, such that:

1. The folding map $\pi_{\mathrm{fold}} : (SM, \nu) \to (Q \times S^1, \mu)$ is a $2$-to-$1$ measure-preserving factor map intertwining $\Psi_t$ with the billiard flow $\Phi_t$.
2. $\operatorname{hol}(\pi_1(M)) = G \cap SO(2)$; in particular, $\operatorname{hol}(\pi_1(M))$ is infinite if and only if $G$ is infinite.
3. If $Q$ is the open Jordan interior of a simple closed polygonal curve with $N \ge 3$ vertices and interior angles $\alpha_1, \dots, \alpha_N \in (0, 2\pi) \setminus \{\pi\}$, then $G$ is infinite if and only if $\alpha_i / \pi \notin \mathbb{Q}$ for at least one $i \in \{1, \dots, N\}$.

**Proof.** Because $Q$ is bounded, open, and connected and $\partial Q$ is a finite union of closed line segments, the path-metric completion $\widehat{Q}$ is compact, with $\widehat{Q} \setminus Q$ partitioned into finitely many open straight boundary sides $e_1, \dots, e_m$ (opposite banks of any slit appear as distinct open sides of $\widehat{Q}$ carrying opposite inward normals) and a finite set $V$ of corner points (distinct angular sectors of $Q$ at a pinched boundary point or slit tip separate into distinct corners in $\widehat{Q}$), each having an interior sector angle $\alpha_v \in (0, 2\pi]$ (with $\alpha_v = 2\pi$ at a slit tip). Glue $\widehat{Q}_+ := \widehat{Q} \times \{+\}$ and $\widehat{Q}_- := \widehat{Q} \times \{-\}$ (the latter given the reversed orientation) along each open side $e_k \times \{+\} \sim e_k \times \{-\}$ by the identity on $e_k$, and identify $v \times \{+\} \sim v \times \{-\}$ for each $v \in V$. Across each open side $e_k$, reflecting $\widehat{Q}_-$ in the supporting line of $e_k$ reverses orientation and produces an oriented Euclidean flat chart on $M = \overline{M} \setminus V$; at each corner $v \in V$, gluing two sectors of angle $\alpha_v$ produces a flat cone point of cone angle $\Theta_v = 2\alpha_v \in (0, 4\pi]$. Because $Q$ is open and connected and $\widehat{Q}$ is compact, $(\overline{M}, V)$ is a closed, connected, oriented flat cone surface with finite $V$ and $\Theta_v > 0$.

**(1)** Folding $\widehat{Q}_\pm \to \widehat{Q}$ and sending tangent vectors on $Q_-$ via the identity identification of Euclidean coordinates on $Q$ (which is orientation-reversing on $Q_-$ and turns straight crossings of $e_k$ into specular reflections $v \mapsto r_k v$) preserves normalized area times uniform angular measure on the two equal-area sheets, yielding a $2$-to-$1$ measure-preserving factor map $(SM, \nu) \to (Q \times S^1, \mu)$ intertwining $\Psi_t$ with $\Phi_t$ (outside the null set of vertex hits).

**(2)** Fix a basepoint $x_0 \in Q_+ \subset M$. Any closed loop $\gamma$ in $M$ based at $x_0$ is homotopic in $M$ to a piecewise-smooth loop meeting the open edges $e_1, \dots, e_m$ transversely finitely many times, say in order $e_{i_1}, e_{i_2}, \dots, e_{i_{2p}}$ (the number of crossings is even because each crossing switches sheets between $Q_+$ and $Q_-$). Comparing the chart on $Q_+$ with the reflected chart across $e_k$ on $Q_-$ shows that crossing $e_k$ from $Q_+$ to $Q_-$ followed by crossing $e_\ell$ from $Q_-$ to $Q_+$ parallel-transports vectors in $Q_+$ coordinates by $r_\ell r_k \in SO(2)$. Inductively, $\operatorname{hol}(\gamma) = r_{i_{2p}} \cdots r_{i_2} r_{i_1} \in G \cap SO(2)$, so $\operatorname{hol}(\pi_1(M)) \subseteq G \cap SO(2)$.

Conversely, every element of $G \cap SO(2)$ is a product of an even number of generators $r_1, \dots, r_m$, hence a product of pairwise rotations $r_b r_a$ ($1 \le a, b \le m$). For any $a, b \in \{1, \dots, m\}$, pick points $p_a \in e_a$ and $p_b \in e_b$. Because $Q$ is open and connected, there exist paths in $Q_+ \cup \{p_a\}$ from $x_0$ to $p_a$, in $Q_- \cup \{p_a, p_b\}$ from $p_a$ to $p_b$, and in $Q_+ \cup \{p_b\}$ from $p_b$ back to $x_0$. Their concatenation is a loop $\gamma_{a,b} \in \pi_1(M, x_0)$ crossing only $e_a$ and $e_b$, with $\operatorname{hol}(\gamma_{a,b}) = r_b r_a$. Thus $\operatorname{hol}(\pi_1(M)) = G \cap SO(2)$. Since $G$ contains at least one reflection $r_1 \notin SO(2)$, $[G : G \cap SO(2)] = 2$, so $\operatorname{hol}(\pi_1(M))$ is infinite if and only if $G$ is infinite.

**(3)** For a simple $N$-gon oriented counterclockwise with edge direction angles $\phi_1, \dots, \phi_N \in \mathbb{R} / \pi\mathbb{Z}$, at vertex $v_k$ (meeting $e_{k-1}$ and $e_k$) the exterior turning angle is $\pi - \alpha_k$, so $\phi_k - \phi_{k-1} \equiv \pi - \alpha_k \pmod{\pi}$ and the pairwise product $r_k r_{k-1} \in G \cap SO(2)$ is rotation by $2(\phi_k - \phi_{k-1}) \equiv -2\alpha_k \pmod{2\pi}$. If some $\alpha_k / \pi \notin \mathbb{Q}$, then $r_k r_{k-1}$ has infinite order, so $G$ is infinite. Conversely, if $\alpha_k / \pi \in \mathbb{Q}$ for all $1 \le k \le N$, let $D \in \mathbb{Z}_{\ge 1}$ be a common denominator of all $\alpha_k / \pi$. Then for any $a, b$, $\phi_b - \phi_a \equiv \sum_{j=a+1}^b (\pi - \alpha_j) \pmod{\pi}$ is an integer multiple of $\pi / D$, so every generator $r_b r_a$ of $G \cap SO(2)$ is a rotation by an integer multiple of $2\pi / D$. Hence $|G \cap SO(2)| \le D$ and $|G| \le 2D < \infty$. $\square$

**Proof of Corollary 2.** Weak mixing implies ergodicity immediately. Conversely, if $G$ is finite, let $D := |G \cap SO(2)| \ge 1$ and let $\phi_1$ be the direction angle of edge $e_1$. The reflection $r_1$ sends $\theta \mapsto 2\phi_1 - \theta$, and every element of $G$ has the form $g$ or $g r_1$ with $g \in G \cap SO(2)$ rotating by a multiple of $2\pi / D$. Hence the bounded measurable function $h(x, \theta) := \cos(D(\theta - \phi_1))$ is nonconstant on $Q \times S^1$ yet invariant under every $r_k \in G$, and therefore $\Phi_t$-invariant a.e., contradicting ergodicity. Finally, if $G$ is infinite, Lemma 9(2) shows that the oriented flat double $(\overline{M}, V)$ satisfies Theorem 1 with infinite rotational holonomy, so $\Psi_t$ is weakly mixing on $(SM, \nu)$. By Lemma 9(1), $\pi_{\mathrm{fold}} \times \pi_{\mathrm{fold}}$ is a measure-preserving factor map from $\Psi_t \times \Psi_t$ onto $\Phi_t \times \Phi_t$, so $\Phi_t \times \Phi_t$ is ergodic, i.e., $\Phi_t$ is weakly mixing. Part (2) follows directly from Lemma 9(3). $\square$

We also record an elementary planar alternative to the developing-map maximum principle (Lemma 7) for polygonal domains, which avoids universal covers entirely.

**Proposition 10 (Elementary planar elimination of $\lambda \neq 0$ via Green's theorem).** Let $Q \subset \mathbb{R}^2$ satisfy the hypotheses of Corollary 2 with infinite reflection group $G$, and let $F \in L^\infty(Q \times S^1, \mu)$ be a bounded eigenfunction of $\Phi_t$ with frequency $\lambda \in \mathbb{R}$ whose lift $f$ to the flat double satisfies $Xf = i\lambda f$ and $Yf = 0$ (Proposition 5). Then $F$ is constant $\mu$-a.e.; if this constant is nonzero, then $\lambda = 0$.

**Proof.** Since $G \cap SO(2)$ is an infinite abelian group generated by the finite set of pairwise rotations $\{r_b r_a : 1 \le a, b \le m\}$, some pair $(a, b)$ yields an irrational rotation $r_b r_a \in SO(2)$ of infinite order. In particular the supporting lines of $e_a$ and $e_b$ are not parallel and intersect at a unique point $p_* \in \mathbb{R}^2$ (for a simple $N$-gon, one may take $p_* = v^*$ directly at an irrational convex or reflex vertex). Because $Q$ is open and connected and $\nabla F = i\lambda v F$ on $Q \times S^1$, we have $F(x, v) = c(v) e^{i\lambda (x - p_*) \cdot v}$ a.e. for a bounded measurable $c : S^1 \to \mathbb{C}$.

For each open side $e_k$ of $\widehat{Q}$ (with any point $v_k \in \overline{e_k}$ and inward unit normal $\nu_k^{\mathrm{in}}$), affine reflection across the supporting line of $e_k$ centered at $p_*$ takes the form $x - p_* \mapsto r_k(x - p_*) + d_k$, where
$$
d_k := 2\langle v_k - p_*, \nu_k^{\mathrm{in}} \rangle \nu_k^{\mathrm{in}} \in \mathbb{R}^2.
$$
Comparing $f$ on the two halves of a flat crossing chart across open side $e_k$ (as in [OAI26b, Proposition 5.1, Equation (28), pp. 11--12 (\nolinkurl{sections/conclusion.tex})]) yields the side relation
$$
c(v) = c(r_k v) e^{-i\lambda d_k \cdot v} \qquad \text{for a.e. } v \in S^1,\ \forall k \in \{1, \dots, m\}.
$$
Because $p_*$ lies on the supporting lines of both $e_a$ and $e_b$, we have $d_a = d_b = 0$, so $c(r_b r_a v) = c(v)$ a.e. on $S^1$. Since $r_b r_a$ is an irrational rotation, circle Fourier analysis forces $c(v) \equiv c_0$ constant a.e.

Now apply Green's theorem (the divergence theorem) to the smooth vector field $X_0(x) := x - p_*$ (with $\operatorname{div} X_0 \equiv 2$) on the bounded open polygonal domain $Q$:
$$
2\operatorname{Area}(Q) = \int_Q \operatorname{div}(x - p_*)\,dA = \sum_{k=1}^m \int_{e_k} \langle x - p_*, \nu_k^{\mathrm{out}} \rangle\,ds = \sum_{k=1}^m |e_k|\,\langle v_k - p_*, \nu_k^{\mathrm{out}} \rangle > 0,
$$
where $\nu_k^{\mathrm{out}} = -\nu_k^{\mathrm{in}}$ and $\langle x - p_*, \nu_k^{\mathrm{out}} \rangle$ is constant along each straight edge $e_k$. (If $Q$ contains slits, the two opposite banks of each slit share the same supporting line and length while carrying opposite outward normals, so their contributions cancel pairwise and the divergence theorem on $Q$, obtained by excising arbitrarily thin $\delta$-strips around each slit and letting $\delta \to 0$, gives the identical boundary sum.) Since $\operatorname{Area}(Q) > 0$, at least one side $e_k$ has $\langle v_k - p_*, \nu_k^{\mathrm{out}} \rangle \neq 0$, hence $d_k = -2\langle v_k - p_*, \nu_k^{\mathrm{out}} \rangle \nu_k^{\mathrm{out}} \neq 0$. If $c_0 \neq 0$, the side relation for that $e_k$ gives $e^{-i\lambda d_k \cdot v} = 1$ a.e. on $S^1$, forcing $\lambda = 0$ and $F \equiv c_0$ a.e. $\square$

# 4. Auxiliary verification of Appendix A and Proposition 10

The proofs of Theorem 1 and Corollary 2 in Section 3 are purely analytic on paper and do **not** depend on computer code. To stress-test the standalone planar Euclidean smoothing construction in Appendix A (Theorem 12 and Proposition 13) and the planar Green's theorem identity in Proposition 10, the archive ships two standalone Python scripts (`verify/verify.py` and `verify/stress.py`, requiring Python 3.9+ and `numpy`, with assertions enabled). These scripts are auxiliary sanity and boundary stress tests for Appendix A and Proposition 10; they are **not** evidence for Theorem 1 or Corollary 2.

**Computational result 11 (Auxiliary numerical sanity, exact rational Green checks, hole-domain checks, and adversarial stress suite for Appendix A and Proposition 10).** The standalone Python programs `verify/verify.py` and `verify/stress.py` (neither a formal proof of Theorem 1, Corollary 2, Theorem 12, or Proposition 13) assert and confirm all of the following:

1. Across all 11 simple test polygons (`5` core polygons `P1`--`P4` and `6` adversarial polygons `Adv1`--`Adv6`, $4 \le N \le 11$, spanning a $355.82^\circ$ reflex spike, a $0.05$ interior waist, a $0.04$ exterior channel, an $11.67^\circ$ acute corner, a $179.50^\circ$ convex corner, and a $181.80^\circ$ near-straight reflex corner), under $0 < \varepsilon < \frac{1}{2}\eta_{\min}$ every polygon satisfies Theorem 12 `(P1) = (0, 0, 0, 0)` violations, `(P2)` endpoint-clearance isolation `min_d/eps` in `[2.22, 2.76] > 2.0`, `(P3)` worst-case seam gluing residual `< 1e-11` at $q = v_i + (K_{\mathrm{loz}} + 0.02)\varepsilon t_i$, `(P4)` `T1 - Tsym = 0` on safe and vertex-vanishing inputs, `(P5)` `Tsym` symmetry residual `< 1e-12` on unsupported $h$ and `X`/`Y` skew-adjointness `< 1e-11` against vertex-vanishing $g$ (with local patch resolution `dx <= eps / 3` and nonzero kernel-pair counts `nz` in `[720, 1180]`, all `>= 200`), while `T1` is confirmed genuinely non-self-adjoint and non-$X$-skew-adjoint on unsupported $h$ near the reflex vertex of `P3b`.
2. Annular cutoff $O(1)$ energy scaling ($\lambda = 2.5$, $R \in \{0.06, 0.03, 0.015\}$) holds across `P1`--`P4`, Proposition 10 Green's theorem affine-offset non-vanishing and rotational holonomy hold to `< 1e-12` on all 11 polygons plus $(0, 3)^2$ minus a $\sqrt{2}$-rotated square hole (`max |d_k| = 16.8723`), and angular Fourier Cauchy--Riemann cancellation across reflex seam $e_3$ of `P3b` (both analytic mode and genuine $S_\varepsilon^{\mathrm{loz}}$ field) and the spectral telescope ($\lambda \in \{0.0, 2.5\}$) hold within `< 1e-7`.
3. In `verify/stress.py`, exact rational arithmetic (`fractions.Fraction`, zero floating-point operations) confirms $2\operatorname{Area}(Q) = \sum |e_k|\langle v_k - p_*, \nu_k^{\mathrm{out}}\rangle$ with discrepancy `0` across five rational domains (including a 3-4-5 Pythagorean-rotated hole and a slit square with exact pairwise cancellation of opposite slit banks); independent Route-B winding-number containment (`0` mismatches), explicit scalar-loop $T^{\mathrm{sym}}$ symmetry (`nz = 177`, `< 1e-13`), obtuse-angle convex wall isolation $K_{\mathrm{conv}}(Q)$ (`P1`, `P2`, `Adv4`), and multiply-connected hole-domain `(P1)/(P2)` checks on $(0, 3)^2$ minus a $\sqrt{2}$-rotated square at three gaps (`s = 0.8, 1.6, 2.4`; gaps `0.800, 0.585, 0.128`) at tight scale $\varepsilon = 0.499\eta_{\min}$ (`P1 = (0,0,0,0)`, `min_d/eps = 2.004, 2.004, 2.005 > 2.0`) all pass; boundary controls (finite-group invariant $\cos(2\theta)$, disconnected bowtie, `Adv3` at $\varepsilon = 0.45\eta_{\min}$) pass; all 8 adversarial mutations and hypothesis exclusions fail for their predicted reasons (`M1` global reflection on non-convex `P3a`--`P4`, `M2` fixed-width collar on `P3a`, `M3a`/`M3b` `Adv3` at $\varepsilon = 0.6\eta_{\min}$ and $1.2\eta_{\min}$, `M4` slit domain $\alpha = 2\pi$, `M5` naive obtuse convex constant at a $170^\circ$ kite, `M6` dropped Green edge on `P3b`, `M7` widened lozenge angle $\theta_i = 0.60\cdot\text{wedge}$ causing `1955` `D_i cap D_j` overlaps on `P3b`); and `python3 -O` execution is refused on both scripts.

### Commands, runtime, and expected output

From the unpacked archive root:

```bash
shasum -a 256 -c SHA256SUMS
cd verify
python3 verify.py
python3 stress.py
python3 -O verify.py   # expected: exit code 1 (RuntimeError)
python3 -O stress.py   # expected: exit code 1 (RuntimeError)
```

Recorded fresh-unzip runtimes on Apple M5 Max (18 CPU cores, arm64) (archived in `logs/`): `verify.py` under 4 s, `stress.py` under 2 s. Both scripts refuse execution under `python3 -O` (`if not __debug__: raise RuntimeError(...)`), and every summary line is printed only after all assertions succeed. Expected key summary lines:

```text
VERIFICATION_CORE_COMPLETE: 11 polygons (5 core + 6 adversarial) + rotated hole + Fourier/telescope checks satisfied (0 failures)
STRESS_SUITE_COMPLETE: exact rational Green/slit + Route-B + hole P1/P2 + obtuse K_conv + boundary + 8 mutations rejected + -O refusal (0 failures)
```

Table 1 lists the 11 simple test polygons (`5` core plus `6` adversarial) checked by `verify/verify.py` under $0 < \varepsilon < \frac{1}{2}\eta_{\min}$. All numbers are copied directly from `logs/verify.log`.

\begin{center}
\footnotesize
\setlength{\tabcolsep}{4pt}
\begin{tabular}{@{}lrrrrrrr@{}}
\toprule
Polygon (identifier in \texttt{verify.py}) & $N$ & Area & Angles (deg) & $\eta_{\min}$ & $K_{\mathrm{loz}}$ & $\min d/\varepsilon$ & \texttt{nz} \\
\midrule
\texttt{P1\_Convex\_Trapezoid\_ParallelSides} & 4 & 1.9211 & [81.03, 98.97] & 0.25000 & 7.22 & 2.66 & 827 \\
\texttt{P2\_Convex\_5gon\_Generic} & 5 & 2.6650 & [97.41, 119.05] & 0.24559 & 6.06 & 2.68 & 918 \\
\texttt{P3a\_NonConvex\_L6gon\_Reflex3pi2} & 6 & 2.9211 & [81.03, 270.00] & 0.21053 & 7.22 & 2.66 & 830 \\
\texttt{P3b\_NonConvex\_L6gon\_IrrationalReflex} & 6 & 2.9456 & [90.00, 263.79] & 0.22281 & 6.53 & 2.53 & 903 \\
\texttt{P4\_Adversarial\_SharpReflex\_CollinearBottom} & 7 & 3.1114 & [82.41, 334.94] & 0.09762 & 22.91 & 2.60 & 876 \\
\texttt{Adv1\_UltraSharpReflex\_356deg} & 7 & 3.2552 & [87.17, 355.82] & 0.01999 & 136.94 & 2.66 & 720 \\
\texttt{Adv2\_ThinInteriorWaist} & 7 & 3.8374 & [86.63, 334.94] & 0.01250 & 22.91 & 2.22 & 876 \\
\texttt{Adv3\_ThinExteriorChannel} & 8 & 2.0147 & [87.98, 270.00] & 0.01000 & 6.68 & 2.63 & 830 \\
\texttt{Adv4\_Near180\_And\_SharpAcute} & 4 & 0.3779 & [11.67, 179.50] & 0.05058 & 49.10 & 2.76 & 870 \\
\texttt{Adv5\_TwinReflexNotch} & 11 & 2.7253 & [28.17, 336.46] & 0.04544 & 24.39 & 2.60 & 802 \\
\texttt{Adv6\_True180p5\_Reflex} & 6 & 2.4082 & [88.29, 181.80] & 0.25000 & 6.65 & 2.64 & 1180 \\
\bottomrule
\end{tabular}
\end{center}

### What the code does and does not check

The Python scripts check the geometric inequalities of Appendix A (Theorem 12 on 11 simple polygons and 3 hole-domain gap configurations at $\varepsilon = 0.499\eta_{\min}$, plus Proposition 13 on convex polygons), quadrature-discretized adjoint/seam/telescope identities, exact rational Green's theorem identities on five rational test domains (Proposition 10), and all 8 hypothesis exclusions on the tested concrete domains. They do **not** verify Theorem 1 or Corollary 2, do **not** formally verify any paper proof, do **not** cover infinite families of polygons or abstract flat cone surfaces, and (except for `STRESS 1` exact rational Green checks) use IEEE-754 floating-point arithmetic and discrete sampling.

# 5. Scope and limits

- **Dependency on unrefereed work and paper-only status.** The analytic transverse-rigidity engine in Section 3.2 (Lemma 4 and Proposition 5) adapts the unrefereed October 5, 2026 preprint [OAI26b] (and [AIM142] already claimed the $\lambda = 0$ ergodicity of simple irrational polygons on October 15, 2026 via that same unrefereed method). Theorem 1, Corollary 2, and Appendix A are unformalized proofs on paper; they are **not** formalized in Lean 4 or another proof assistant. This preprint has not been peer reviewed by human specialists.
- **Lean formalization status and future work.** No Lean 4 formalization of Theorem 1, Corollary 2, or Appendix A is included in this archive; `lean_audit/` documents only our inspection/audit of OpenAI's upstream Apache-2.0 triangular ($N = 3$) ergodicity formalization (`openai/math`, commit \nolinkurl{0a7d702ba75db81ba09de7600adeefcd637588c1}, `OAI/Dynamics/TriangleBilliards/`, which proves ergodicity for triangles only). As informal future work outside the claims proved here, Theorem 12 and Proposition 13 in Appendix A are designed to support planar Euclidean non-convex and convex-$N$-gon formalizations without abstract manifold atlases; because $S_\varepsilon^{(1)}$ is not self-adjoint on unsupported $L^2$ inputs near vertices, any such formalization would route global $L^2$ self-adjointness through $S_\varepsilon^{\mathrm{sym}}$ and bridge $S_\varepsilon^{(1)} = S_\varepsilon^{\mathrm{sym}}$ on vertex-vanishing inputs.
- **Unread primary sources.** We read the primary sources of [Gut12] (arXiv:1301.2547v1), [FM25] (arXiv:2510.18128v1), [AIM142] (problem page, PR #170, and companion zero-frequency review), and both preprints [OAI26a, OAI26b] (along with the `openai/math` Lean 4 sources at commit \nolinkurl{0a7d702ba}) verbatim. The remaining historical references ([ZK75], [KMS86], [Kat87], [Vor97], [MT02], [Kat04], [CF26], and [For26]) were not read in full text from their primary sources and are cited for background context via bibliographic records, surveys, and [OAI26a, OAI26b]; no theorem numbers from those unread works are asserted beyond what is attributed to [OAI26a, OAI26b] or verified metadata.
- **Dynamical scope.** Theorem 1 and Corollary 2 establish ergodicity and weak mixing for normalized Liouville measure on the full unit-tangent phase space (outside the null set of vertex-hitting trajectories). They do **not** assert strong mixing, quantitative mixing rates, unique ergodicity, or density of any specific individual orbit, and they do **not** address the orbit growth rate question in Katok's Problem 3 [Kat04].
- **Geometric hypotheses.** Theorem 1 requires $(\overline{M}, V)$ to be closed (compact, without boundary), connected, oriented, with finite singular set $V$ and strictly positive cone angles $\Theta_v > 0$; finiteness of $V$ is necessary for Lemma 6. Corollary 2 requires bounded open connected interior $Q \subset \mathbb{R}^2$ and finitely many boundary edges. Appendix A (Theorem 12) excludes slits ($\alpha = 2\pi$) and requires $0 < \varepsilon < \frac{1}{2}\eta_{\min}$; slits are covered by Theorem 1 and Corollary 2 via abstract flat-double charts. Live online prior-work registry searches conducted on 2026-12-13 are not offline-reproducible from this archive.

# 6. AI disclosure

Text and code were produced with substantial help from AI systems; the author directed the work.

# Appendix A. Standalone planar Euclidean regularization (Symmetric Lozenge Dual-Kernel and convex wall isolation)

This appendix presents a standalone planar Euclidean smoothing construction for simple polygons and domains with disjoint closed polygonal holes (Theorem 12), together with an obtuse-angle-corrected convex wall-isolation bound (Proposition 13). **Neither Theorem 12 nor Proposition 13 is used in the proofs of Theorem 1 or Corollary 2**, which smooth intrinsically on embedded flat disks of $M$ via Lemma 4(2). They are recorded here as self-contained Euclidean tools for planar non-convex and convex-$N$-gon analysis that avoids abstract manifold atlases.

## A.1 Symmetric Lozenge Dual-Kernel

Let $Q \subset \mathbb{R}^2$ be either the open Jordan interior of a simple closed polygonal curve ($N \ge 3$, convex or non-convex) or a bounded open connected polygonal domain obtained by removing finitely many pairwise disjoint closed simple polygonal holes strictly inside that interior (no self-intersections and no slits $\alpha = 2\pi$). Let $e_1, \dots, e_m$ be the open boundary edges, oriented so that $Q$ lies to the left of each edge with unit tangent $t_i$, inward unit normal $n_i^{\mathrm{in}}$, length $|e_i| > 0$, endpoints $v_i, v_{i+1} = v_i + |e_i| t_i$, and interior corner angles $\alpha_i, \alpha_{i+1} \in (0, 2\pi) \setminus \{\pi\}$. Write $s_i(x) := \langle x - v_i, t_i \rangle$, $h_i(x) := \langle x - v_i, n_i^{\mathrm{in}} \rangle$, $R_i(x) := x - 2 h_i(x) n_i^{\mathrm{in}}$ (affine reflection across the supporting line of $e_i$), $r_i$ for the linear part of $R_i$, and $\operatorname{clearance}(x) := \min_{v \in V} \|x - v\|$. Let $d_{\mathrm{non\text{-}adj}} > 0$ be the minimum Euclidean distance between non-adjacent closed edges $\overline{e_i}, \overline{e_j}$, and let $d_{v, \mathrm{non\text{-}inc}} > 0$ be the minimum Euclidean distance from any vertex $v \in V$ to any closed edge not incident to $v$. Define for each edge $e_i$:
$$
\theta_i := \frac{1}{4}\min(\alpha_i, 2\pi - \alpha_i, \alpha_{i+1}, 2\pi - \alpha_{i+1}) \in \left(0, \frac{\pi}{4}\right], \qquad \eta_i := \frac{1}{4}\min(d_{\mathrm{non\text{-}adj}}, d_{v,\mathrm{non\text{-}inc}}, |e_i|) > 0,
$$
and set $\eta_{\min} := \min_{1 \le i \le m} \eta_i > 0$. Define the fixed ($\varepsilon$-independent) open symmetric lozenge
$$
D_i := \Bigl\{x \in \mathbb{R}^2 : 0 < s_i(x) < |e_i|,\; |h_i(x)| < \min\bigl(\eta_i,\; \tan(\theta_i)\min(s_i(x), |e_i| - s_i(x))\bigr)\Bigr\}
$$
and the geometric safety constant
$$
K_{\mathrm{loz}}(Q) := \max\!\left(\frac{2.5}{\min_i \sin\theta_i},\; 2 + \frac{2.5}{\min_i \sin(3\theta_i)},\; 1.25\!\left(1 + \frac{1}{\min_i \tan\theta_i}\right) + 1,\; 4.5\right).
$$
Fix a nonnegative radial bump kernel $\rho \in C_c^\infty(\mathbb{R}^2)$ supported in the open unit disk $B(0, 1)$ with $\int_{\mathbb{R}^2} \rho = 1$, and set $\rho_\varepsilon(z) := \varepsilon^{-2}\rho(z/\varepsilon)$. On $L^2(Q \times S^1 \times \mathbb{Z}_2)$ (with normalized product measure $dA\,d\theta / (4\pi\operatorname{Area}(Q))$ across the two sheets $b \in \mathbb{Z}_2$), define the direct convolution $(\operatorname{directS}_\varepsilon f)(x, v, b) := \int_Q \rho_\varepsilon(x - y) f(y, v, b)\,dy$ and the paired reflected lozenge operators
$$
\begin{aligned}
(T_i^{(1)} f)(x, v, b) &:= \int_{D_i \cap Q} \rho_\varepsilon(x - R_i(y)) f(y, r_i v, b + 1)\,dy, \\
(T_i^{\mathrm{sym}} f)(x, v, b) &:= \mathbf{1}_{D_i}(x)\,(T_i^{(1)} f)(x, v, b),
\end{aligned}
$$
with $S_\varepsilon^{(1)} := \operatorname{directS}_\varepsilon + \sum_{i=1}^m T_i^{(1)}$ and $S_\varepsilon^{\mathrm{sym}} := \operatorname{directS}_\varepsilon + \sum_{i=1}^m T_i^{\mathrm{sym}}$. Let $V_X(v, b) := v$ and $V_Y(v, b) := (-1)^b v^\perp$ (where $(v_1, v_2)^\perp = (-v_2, v_1)$) be the forward and transverse horizontal velocity vectors on the two sheets.

**Theorem 12 (Symmetric Lozenge Dual-Kernel properties (P1)--(P5)).** Let $Q \subset \mathbb{R}^2$ be a simple polygon or a simple polygon minus finitely many pairwise disjoint closed simple polygonal holes strictly in its interior, and suppose the smoothing scale satisfies the mandatory bound
$$
0 < \varepsilon < \frac{1}{2}\eta_{\min}.
$$
Then the operators $T_i^{(1)}, T_i^{\mathrm{sym}}, S_\varepsilon^{(1)}, S_\varepsilon^{\mathrm{sym}}$ satisfy all five properties:

- **(P1) Disjointness, reflection separation, and distance bound:** For all $i \neq j$, $D_i \cap D_j = \emptyset$; for every $i$, $R_i(D_i) = D_i$, $D_i^+ := D_i \cap \{h_i > 0\} \subset Q$, $D_i^- := D_i \cap \{h_i < 0\} = R_i(D_i \cap Q) \subset \mathbb{R}^2 \setminus \overline{Q}$, and $\|x - y\| \le \|x - R_i(y)\|$ for all $x, y \in D_i \cap Q$.
- **(P2) Zero exterior reflex-wedge and flat-roof leakage:** For every $i$ and every $x \in Q \setminus D_i$ satisfying the endpoint clearance bound $\min(\|x - v_i\|, \|x - v_{i+1}\|) > K_{\mathrm{loz}}\varepsilon$, one has $\operatorname{dist}(x, R_i(D_i \cap Q)) > 2\varepsilon > \varepsilon$.
- **(P3) Global $C^\infty(\mathbb{R}^2)$ smoothness and local seam gluing:** For every integrable angular slice, $T_i^{(1)} f(\cdot, v, b) \in C^\infty(\mathbb{R}^2)$. For every seam point $q \in e_i$ satisfying $\min(\|q - v_i\|, \|q - v_{i+1}\|) > K_{\mathrm{loz}}\varepsilon$, one has $B(q, 1.25\varepsilon) \subset D_i$, $T_j^{(1)} f \equiv 0$ on $B(q, 0.25\varepsilon)$ for all $j \neq i$, and $S_\varepsilon^{(1)} f(R_i(x), r_i v, b + 1) = S_\varepsilon^{(1)} f(x, v, b)$ for all $x \in B(q, 0.25\varepsilon)$.
- **(P4) Exact agreement on safe regions and vertex-vanishing inputs:** For every $f \in L^2(Q \times S^1 \times \mathbb{Z}_2)$, $T_i^{(1)} f = T_i^{\mathrm{sym}} f$ and $\nabla T_i^{(1)} f = \nabla T_i^{\mathrm{sym}} f$ on $\{x \in Q : \operatorname{clearance}(x) > (K_{\mathrm{loz}} + 1)\varepsilon\}$. Moreover, if $g \in L^2(Q \times S^1 \times \mathbb{Z}_2)$ vanishes on $\{y \in Q : \operatorname{clearance}(y) < (K_{\mathrm{loz}} + 2)\varepsilon\}$, then $T_i^{(1)} g = T_i^{\mathrm{sym}} g$ and $\nabla T_i^{(1)} g = \nabla T_i^{\mathrm{sym}} g$ everywhere on $Q$.
- **(P5) Global $L^2$ self-adjointness and zero-boundary skew-adjointness:** $T_i^{\mathrm{sym}}$ and $S_\varepsilon^{\mathrm{sym}}$ are self-adjoint on all of $L^2(Q \times S^1 \times \mathbb{Z}_2)$. Furthermore, for every $f \in L^2$ and every $g \in L^2$ vanishing on $\{y \in Q : \operatorname{clearance}(y) < (K_{\mathrm{loz}} + 2)\varepsilon\}$, both directional derivatives $V \in \{V_X, V_Y\}$ satisfy
  $$
  \langle V \cdot \nabla T_i^{(1)} f, g \rangle = \langle V \cdot \nabla T_i^{\mathrm{sym}} f, g \rangle = -\langle f, V \cdot \nabla T_i^{\mathrm{sym}} g \rangle = -\langle f, V \cdot \nabla T_i^{(1)} g \rangle.
  $$

**Remark (Sharpness boundaries of Theorem 12).** On a slit domain ($\alpha = 2\pi$), reflection across a slit bank sends points of $Q$ into $Q$ on the opposite side of the slit, violating (P1) identically (`M4` in `verify/stress.py`). Without $0 < \varepsilon < \frac{1}{2}\eta_{\min}$, (P2) fails across the flat roof $h_i = \eta_i$ (`M3a`, `M3b`). Adjacent lozenges remain disjoint whenever $\theta_i + \theta_j < \beta_v$ (so for a uniform fraction of the vertex wedge, disjointness holds up to $\frac{1}{2}$ and fails above $\frac{1}{2}$, as tested by `M7` at $0.60 \cdot \text{wedge}$ on `P3b`); the stricter $\frac{1}{4}$ factor is used for the $3\theta_i$ angular margin in (P2) Case B and the positive lower bound in $K_{\mathrm{loz}}(Q)$. Finally, $T_i^{(1)}$ is genuinely non-self-adjoint on unsupported inputs near vertices, because the integration domain is $D_i \cap Q$ while evaluation is over all of $Q$.

**Proof of Theorem 12.** Because every vertex angle satisfies $\alpha_v \in (0, 2\pi) \setminus \{\pi\}$ (no cusps and no slits $\alpha = 2\pi$), $\beta_v := \min(\alpha_v, 2\pi - \alpha_v) \in (0, \pi)$, hence $0 < \theta_i \le \pi / 4$ and $0 < 3\theta_i \le 3\pi / 4 < \pi$, so $\min_i \sin\theta_i > 0$, $\min_i \sin(3\theta_i) > 0$, and $K_{\mathrm{loz}}(Q) \in [4.5, \infty)$ is finite.

*Proof of (P1).*

1. *Reflection invariance:* Since $R_i(x) = x - 2 h_i(x) n_i^{\mathrm{in}}$ preserves $s_i(x)$ and negates $h_i(x)$, $|h_i(R_i(x))| = |h_i(x)|$ and hence $R_i(D_i) = D_i$.
2. *Disjointness $D_i \cap D_j = \emptyset$ ($i \neq j$):*
   - If $e_i$ and $e_j$ are non-adjacent, then for any $x \in D_i$ and $y \in D_j$, $\operatorname{dist}(x, e_i) = |h_i(x)| < \eta_i \le \frac{1}{4} d_{\mathrm{non\text{-}adj}}$ and $\operatorname{dist}(y, e_j) < \eta_j \le \frac{1}{4} d_{\mathrm{non\text{-}adj}}$. By the triangle inequality, $\|x - y\| > d_{\mathrm{non\text{-}adj}} - \frac{1}{2} d_{\mathrm{non\text{-}adj}} = \frac{1}{2} d_{\mathrm{non\text{-}adj}} > 0$. In particular, for every $x \in D_i$ and non-adjacent closed edge $\overline{e_j}$, $\operatorname{dist}(x, \overline{e_j}) > d_{\mathrm{non\text{-}adj}} - \eta_i \ge 3\eta_i$.
   - If $e_i$ and $e_j$ are adjacent at a shared vertex $v$, measuring polar angle from $v$, the rays along $e_i$ and $e_j$ have minimum unsigned angular separation $\beta_v = \min(\alpha_v, 2\pi - \alpha_v)$ on $S^1$. Every $x \in D_i$ satisfies $|h_i(x)| < \tan(\theta_i)\operatorname{dist}(\pi_i(x), v)$, so the ray $\overrightarrow{vx}$ lies within unsigned angle strictly less than $\theta_i$ of the ray along $e_i$; likewise every $y \in D_j$ lies within angle $< \theta_j$ of the ray along $e_j$. Since $\theta_i + \theta_j \le \frac{1}{4}\beta_v + \frac{1}{4}\beta_v = \frac{1}{2}\beta_v < \beta_v$, the two open angular sectors are disjoint, so $D_i \cap D_j = \emptyset$.
3. *Interior and exterior separation:* We show $D_i \cap \partial Q = e_i$. Every vertex $v \in \{v_i, v_{i+1}\}$ has $s_i(v) \in \{0, |e_i|\}$ and lies outside $D_i$; every non-incident vertex $v \notin \{v_i, v_{i+1}\}$ has $\operatorname{dist}(v, e_i) \ge d_{v,\mathrm{non\text{-}inc}} \ge 4\eta_i > |h_i(x)|$ for all $x \in D_i$; every non-adjacent closed edge $\overline{e_j}$ has $\operatorname{dist}(D_i, \overline{e_j}) \ge 3\eta_i > 0$; and every adjacent open edge $e_j$ lies at angular separation $\beta_v \ge 4\theta_i > \theta_i$ from $e_i$ at their shared vertex, hence is disjoint from $D_i$. Thus $D_i \cap \partial Q = e_i$. Consequently the two connected open half-lozenges $D_i^+ = D_i \cap \{h_i > 0\}$ and $D_i^- = D_i \cap \{h_i < 0\}$ are disjoint from $\partial Q$. Because $Q$ has no slits, each point of the open edge $e_i$ has an interior half-disk on the $h_i > 0$ side inside $Q$ and an exterior half-disk on the $h_i < 0$ side inside $\mathbb{R}^2 \setminus \overline{Q}$. Connectedness of $D_i^+$ and $D_i^-$ therefore forces $D_i^+ \subset Q$ and $D_i^- \subset \mathbb{R}^2 \setminus \overline{Q}$, giving $D_i \cap Q = D_i^+$ and $R_i(D_i \cap Q) = D_i^- \subset \mathbb{R}^2 \setminus \overline{Q}$.
4. *Reflected distance inequality:* For any $x, y \in D_i \cap Q = D_i^+$, we have $h_i(x) > 0$, $h_i(y) > 0$, $s_i(R_i(y)) = s_i(y)$, and $h_i(R_i(y)) = -h_i(y)$, so
   $$
   \|x - R_i(y)\|^2 - \|x - y\|^2 = \bigl(h_i(x) + h_i(y)\bigr)^2 - \bigl(h_i(x) - h_i(y)\bigr)^2 = 4 h_i(x) h_i(y) > 0,
   $$
   giving $\|x - y\| < \|x - R_i(y)\|$.

*Proof of (P2).* Fix $i$, $0 < \varepsilon < \frac{1}{2}\eta_{\min}$, $x \in Q \setminus D_i$ with $\min(\|x - v_i\|, \|x - v_{i+1}\|) > K_{\mathrm{loz}}\varepsilon$, and $z \in R_i(D_i \cap Q) = D_i^-$. Suppose for contradiction that $\|x - z\| \le 2\varepsilon$. Since $z \in \mathbb{R}^2 \setminus \overline{Q}$ and $x \in Q$, the closed straight segment $[z, x]$ meets $\partial Q$ at some point $p \in [z, x] \cap \partial Q$, with $\|p - z\| \le 2\varepsilon$ and $\|p - x\| \le 2\varepsilon$. We exhaust all possible locations of $p \in \partial Q$:

- *Case A: $p$ lies on a non-adjacent closed edge $\overline{e_j}$.* As proved in (P1), $\operatorname{dist}(z, \overline{e_j}) \ge 3\eta_i \ge 3\eta_{\min} > 6\varepsilon > 2\varepsilon$, contradicting $\|p - z\| \le 2\varepsilon$.
- *Case B: $p$ lies on an adjacent closed edge $\overline{e_j}$ meeting $e_i$ at an endpoint $v \in \{v_i, v_{i+1}\}$.* By the triangle inequality, $\|z - v\| \ge \|x - v\| - \|x - z\| > (K_{\mathrm{loz}} - 2)\varepsilon$. Let $\psi \in (0, \pi]$ be the unsigned angle at $v$ between the ray $\overrightarrow{vz}$ and the ray $\overrightarrow{v e_j}$. Since $\overrightarrow{vz}$ lies within angle $< \theta_i$ of $e_i$ while $e_i, e_j$ are separated by $\beta_v \ge 4\theta_i$, we have $\psi > \beta_v - \theta_i \ge 3\theta_i$. The distance from $z$ to the ray $\overrightarrow{v e_j}$ is $\|z - v\|\sin\psi$ when $\psi \le \pi/2$ and $\|z - v\|$ when $\psi > \pi/2$. Whether $3\theta_i \le \pi/2$ or $3\theta_i \in (\pi/2, 3\pi/4]$ (in which case $\psi > \pi/2$ automatically), we have
  $$
  \|p - z\| \ge \operatorname{dist}(z, \overrightarrow{v e_j}) \ge \|z - v\|\sin(3\theta_i) > (K_{\mathrm{loz}} - 2)\varepsilon \sin(3\theta_i) \ge 2.5\varepsilon > 2\varepsilon,
  $$
  using $K_{\mathrm{loz}} \ge 2 + 2.5 / \min_k \sin(3\theta_k)$. Contradiction.
- *Case C: $p$ lies on the open edge $e_i$.* Since $h_i(z) < 0$, $h_i(p) = 0$, and $p \in [z, x]$, we have $h_i(x) > 0$ and $h_i(x) = h_i(x) - h_i(p) \le \|x - p\| < \|x - z\| \le 2\varepsilon$. Now $x \notin D_i$ can happen only in three ways:
  1. $h_i(x) \ge \eta_i$: impossible because $h_i(x) < 2\varepsilon < \eta_{\min} \le \eta_i$ by the mandatory hypothesis $0 < \varepsilon < \frac{1}{2}\eta_{\min}$.
  2. $s_i(x) \le 0$ or $s_i(x) \ge |e_i|$: if $s_i(x) \le 0$, then since $s_i(p) > 0$, we have $\|x - v_i\|^2 = s_i(x)^2 + h_i(x)^2 \le (s_i(p) - s_i(x))^2 + h_i(x)^2 = \|x - p\|^2 \le (2\varepsilon)^2$, giving $\|x - v_i\| \le 2\varepsilon < 4.5\varepsilon \le K_{\mathrm{loz}}\varepsilon$, a contradiction (similarly if $s_i(x) \ge |e_i|$, $\|x - v_{i+1}\| \le 2\varepsilon < K_{\mathrm{loz}}\varepsilon$).
  3. $0 < s_i(x) < |e_i|$ and $h_i(x) \ge \tan(\theta_i)\min(s_i(x), |e_i| - s_i(x))$: without loss of generality $s_i(x) \le |e_i| - s_i(x)$, so the angle $\varphi \in (0, \pi/2)$ of $x - v_i$ from $e_i$ satisfies $\varphi \ge \theta_i$. Hence $h_i(x) = \|x - v_i\|\sin\varphi \ge \|x - v_i\|\sin\theta_i > K_{\mathrm{loz}}\varepsilon \sin\theta_i \ge 2.5\varepsilon > 2\varepsilon$, contradicting $h_i(x) < 2\varepsilon$.

Thus $\|x - z\| > 2\varepsilon$ for every $z \in R_i(D_i \cap Q)$, proving (P2).

*Proof of (P3).* Because $R_i$ is an orthogonal affine isometry and $\rho_\varepsilon$ is radial, $\rho_\varepsilon(x - R_i(y)) = \rho_\varepsilon(R_i(x) - y)$, so $T_i^{(1)} f(x, v, b) = \bigl(\rho_\varepsilon * (\mathbf{1}_{D_i \cap Q}(\cdot) f(\cdot, r_i v, b + 1))\bigr)(R_i(x))$, which is $C^\infty(\mathbb{R}^2)$ on every integrable angular slice as the convolution of an $L^1_{\mathrm{loc}}$ function with $\rho_\varepsilon \in C_c^\infty(\mathbb{R}^2)$ composed with the smooth affine map $R_i$.

Now let $q \in e_i$ satisfy $\min(\|q - v_i\|, \|q - v_{i+1}\|) > K_{\mathrm{loz}}\varepsilon$. For any $x \in B(q, 1.25\varepsilon)$: $|h_i(x)| \le \|x - q\| < 1.25\varepsilon < 0.625\eta_{\min} < \eta_i$; $\min(s_i(x), |e_i| - s_i(x)) > (K_{\mathrm{loz}} - 1.25)\varepsilon > 0$; and since $K_{\mathrm{loz}} \ge 1.25(1 + 1/\tan\theta_i) + 1$, we have $\tan(\theta_i)(K_{\mathrm{loz}} - 1.25) \ge 1.25 + \tan\theta_i > 1.25$, so $|h_i(x)| < 1.25\varepsilon < \tan(\theta_i)\min(s_i(x), |e_i| - s_i(x))$. Hence $B(q, 1.25\varepsilon) \subset D_i$.

For any $j \neq i$, (P1) gives $R_j(D_j \cap Q) \subset D_j$ disjoint from $D_i \supset B(q, 1.25\varepsilon)$, so every $x \in B(q, 0.25\varepsilon)$ and $y \in D_j \cap Q$ satisfy $\|x - R_j(y)\| \ge 1.25\varepsilon - 0.25\varepsilon = \varepsilon$, where $\rho_\varepsilon$ vanishes. Thus $T_j^{(1)} f \equiv 0$ on $B(q, 0.25\varepsilon)$ for all $j \neq i$. Finally, for $x \in B(q, 0.25\varepsilon)$, both $B(x, \varepsilon)$ and $B(R_i(x), \varepsilon)$ lie inside $B(q, 1.25\varepsilon) \subset D_i$ (as $R_i(q) = q$), so $B(x, \varepsilon) \cap Q = B(x, \varepsilon) \cap (D_i \cap Q)$ and $B(R_i(x), \varepsilon) \cap Q = B(R_i(x), \varepsilon) \cap (D_i \cap Q)$. Therefore, on $B(q, 0.25\varepsilon)$,
$$
S_\varepsilon^{(1)} f(x, v, b) = \int_{D_i \cap Q} \rho_\varepsilon(x - y) f(y, v, b)\,dy + \int_{D_i \cap Q} \rho_\varepsilon(x - R_i(y)) f(y, r_i v, b + 1)\,dy.
$$
Evaluating at $(R_i(x), r_i v, b + 1)$ and using $\rho_\varepsilon(R_i(x) - y) = \rho_\varepsilon(x - R_i(y))$, $r_i^2 = I$, and $(b+1)+1 = b$ interchanges the two integrals identically, proving seam compatibility on $B(q, 0.25\varepsilon)$.

*Proof of (P4).* Let $x \in Q$ satisfy $\operatorname{clearance}(x) > (K_{\mathrm{loz}} + 1)\varepsilon$. If $x \in D_i$, then $T_i^{(1)} f = T_i^{\mathrm{sym}} f$ on the open set $D_i$, so their values and gradients agree at $x$. If $x \in Q \setminus D_i$, then $\min(\|x - v_i\|, \|x - v_{i+1}\|) \ge \operatorname{clearance}(x) > K_{\mathrm{loz}}\varepsilon$, so (P2) yields $\operatorname{dist}(x, R_i(D_i \cap Q)) > 2\varepsilon$. Hence for every $x' \in B(x, \varepsilon)$, $\operatorname{dist}(x', R_i(D_i \cap Q)) > \varepsilon$, so $T_i^{(1)} f \equiv 0$ on the entire open ball $B(x, \varepsilon)$. Consequently $T_i^{\mathrm{sym}} f = \mathbf{1}_{D_i} T_i^{(1)} f \equiv 0 = T_i^{(1)} f$ on $B(x, \varepsilon) \cap Q$, proving equality of both values and gradients on $\{\operatorname{clearance} > (K_{\mathrm{loz}} + 1)\varepsilon\}$.

Next, suppose $g \in L^2$ vanishes on $\{\operatorname{clearance} < (K_{\mathrm{loz}} + 2)\varepsilon\}$. Take any $x \in Q \setminus D_i$, any $x' \in B(x, 0.5\varepsilon)$, and any $y \in D_i \cap Q$ in the support of $g$. Then $\min(\|y - v_i\|, \|y - v_{i+1}\|) \ge \operatorname{clearance}(y) \ge (K_{\mathrm{loz}} + 2)\varepsilon$. Because $R_i$ is an isometry fixing both endpoints $v_i$ and $v_{i+1}$,
$$
\min(\|R_i(y) - v_i\|, \|R_i(y) - v_{i+1}\|) = \min(\|y - v_i\|, \|y - v_{i+1}\|) \ge (K_{\mathrm{loz}} + 2)\varepsilon.
$$
If $\|x' - R_i(y)\| < \varepsilon$, then $\|x - R_i(y)\| \le \|x - x'\| + \|x' - R_i(y)\| < 1.5\varepsilon$, so the triangle inequality gives
$$
\min(\|x - v_i\|, \|x - v_{i+1}\|) > (K_{\mathrm{loz}} + 2 - 1.5)\varepsilon > K_{\mathrm{loz}}\varepsilon,
$$
whereupon (P2) forces $\|x - R_i(y)\| > 2\varepsilon$, a contradiction. Therefore $\|x' - R_i(y)\| \ge \varepsilon$ throughout $B(x, 0.5\varepsilon)$ for all $y \in (D_i \cap Q) \cap \operatorname{supp}(g)$, so $T_i^{(1)} g \equiv 0$ on an open neighborhood of $Q \setminus D_i$. Hence $T_i^{(1)} g = T_i^{\mathrm{sym}} g$ and $\nabla T_i^{(1)} g = \nabla T_i^{\mathrm{sym}} g$ everywhere on $Q$.

*Proof of (P5).* For any $f, h \in L^2(Q \times S^1 \times \mathbb{Z}_2)$, Fubini's theorem (valid since $\rho_\varepsilon \in L^1 \cap L^\infty$) gives
$$
\langle T_i^{\mathrm{sym}} f, h \rangle = \frac{1}{4\pi\operatorname{Area}(Q)} \sum_{b \in \mathbb{Z}_2} \int_{S^1} \int_{D_i \cap Q} \int_{D_i \cap Q} \rho_\varepsilon(x - R_i(y)) f(y, r_i v, b + 1)\,\overline{h(x, v, b)}\,dy\,dx\,dv.
$$
Substituting $(v', b') = (r_i v, b + 1)$ (preserving uniform measure on $S^1 \times \mathbb{Z}_2$), swapping $x \leftrightarrow y$ over the symmetric product domain $(D_i \cap Q) \times (D_i \cap Q)$, and using $\rho_\varepsilon(x - R_i(y)) = \rho_\varepsilon(R_i(x) - y) = \rho_\varepsilon(y - R_i(x))$ yields $\langle T_i^{\mathrm{sym}} f, h \rangle = \langle f, T_i^{\mathrm{sym}} h \rangle$. Since $\operatorname{directS}_\varepsilon$ is likewise self-adjoint, $S_\varepsilon^{\mathrm{sym}}$ is self-adjoint on all of $L^2(Q \times S^1 \times \mathbb{Z}_2)$.

For directional skew-adjointness, let $V \in \{V_X, V_Y\}$. Since $r_i$ is an orientation-reversing orthogonal reflection, $r_i(v^\perp) = -(r_i v)^\perp$, while $b \mapsto b + 1$ flips $(-1)^b$; hence both $V_X$ and $V_Y$ satisfy $V(r_i v, b + 1) = r_i V(v, b)$. By radiality of $\rho_\varepsilon$, $(\nabla\rho_\varepsilon)(r_i z) = r_i (\nabla\rho_\varepsilon)(z)$ and $(\nabla\rho_\varepsilon)(-z) = -(\nabla\rho_\varepsilon)(z)$. Setting $z = x - R_i(y)$ gives $r_i z = -(y - R_i(x))$ and therefore
$$
V(v, b) \cdot (\nabla\rho_\varepsilon)(x - R_i(y)) = \bigl(r_i V(v, b)\bigr) \cdot (\nabla\rho_\varepsilon)\bigl(R_i(x) - y\bigr) = -V(r_i v, b + 1) \cdot (\nabla\rho_\varepsilon)\bigl(y - R_i(x)\bigr).
$$
Now let $f \in L^2$ and let $g \in L^2$ vanish on $\{\operatorname{clearance} < (K_{\mathrm{loz}} + 2)\varepsilon\}$. On $\operatorname{supp}(g) \subset \{\operatorname{clearance} > (K_{\mathrm{loz}} + 1)\varepsilon\}$, the safe-region part of (P4) gives $\nabla T_i^{(1)} f = \nabla T_i^{\mathrm{sym}} f$, so $\langle V \cdot \nabla T_i^{(1)} f, g \rangle = \langle V \cdot \nabla T_i^{\mathrm{sym}} f, g \rangle$. Differentiating under the integral sign on $(D_i \cap Q) \times (D_i \cap Q)$ (with $\nabla\rho_\varepsilon \in C_c^\infty$), applying Fubini, the kernel-derivative identity above, and the change of variables $(x, y, v, b) \mapsto (y, x, r_i v, b + 1)$ yields $\langle V \cdot \nabla T_i^{\mathrm{sym}} f, g \rangle = -\langle f, V \cdot \nabla T_i^{\mathrm{sym}} g \rangle$. Finally, the vertex-vanishing part of (P4) gives $\nabla T_i^{\mathrm{sym}} g = \nabla T_i^{(1)} g$ everywhere on $Q$, completing the chain of equalities in (P5). $\square$

## A.2 Obtuse-angle convex $N$-gon wall-isolation bound

**Proposition 13 (Convex $N$-gon wall-isolation constant $K_{\mathrm{conv}}(Q)$).** Let $Q \subset \mathbb{R}^2$ be a convex $N$-gon ($N \ge 3$) with interior angles $\alpha_1, \dots, \alpha_N \in (0, \pi)$ and inward half-space heights $h_i(x) = \langle x - v_i, n_i^{\mathrm{in}} \rangle$. Define
$$
\begin{aligned}
\gamma_{\min} &:= \min_{1 \le k \le N} \min\!\left(\frac{\alpha_k}{2},\; \pi - \alpha_k\right) \in \left(0, \frac{\pi}{3}\right], \\
\delta_{\min} &:= \begin{cases} +\infty, & N = 3, \\ \displaystyle\min_{\substack{i, j \\ \text{non-adj}}} \min_{x \in \overline{Q}} \max\bigl(h_i(x), h_j(x)\bigr) > 0, & N \ge 4, \end{cases}
\end{aligned}
$$
and set (with the convention $\operatorname{diam}(Q) / (+\infty) = 0$ when $N = 3$)
$$
K_{\mathrm{conv}}(Q) := \max\!\left(\frac{1}{\sin\gamma_{\min}},\; \frac{\operatorname{diam}(Q)}{\delta_{\min}}\right) + 1.
$$
Then for every $\varepsilon > 0$, every $x \in \overline{Q}$ with $\operatorname{clearance}(x) > K_{\mathrm{conv}}(Q)\,\varepsilon$, and any two edges $e_i, e_j$ ($i, j \in \{1, \dots, N\}$), if $\max(h_i(x), h_j(x)) \le \varepsilon$ (in particular, if there exist $y, z \in Q$ with $\|x - R_i(y)\| \le \varepsilon$ and $\|x - R_j(z)\| \le \varepsilon$), then $i = j$.

**Proof.** Note that for any $y \in Q$, $h_i(y) > 0$ implies $h_i(R_i(y)) = -h_i(y) < 0$, so $h_i(x) \le h_i(x) - h_i(R_i(y)) = \langle x - R_i(y), n_i^{\mathrm{in}} \rangle \le \|x - R_i(y)\|$. Thus $\|x - R_i(y)\| \le \varepsilon$ and $\|x - R_j(z)\| \le \varepsilon$ imply $\max(h_i(x), h_j(x)) \le \varepsilon$.

Suppose for contradiction that $i \neq j$ and $\max(h_i(x), h_j(x)) \le \varepsilon$ at some $x \in \overline{Q}$ with $\operatorname{clearance}(x) > K_{\mathrm{conv}}(Q)\,\varepsilon$. Because $x \in \overline{Q}$ and vertices lie in $\overline{Q}$, $\operatorname{clearance}(x) \le \operatorname{diam}(Q)$, whence when $N \ge 4$ we have $\varepsilon < \operatorname{diam}(Q) / K_{\mathrm{conv}}(Q) < \delta_{\min}$.

- If $e_i$ and $e_j$ are non-adjacent (which can occur only for $N \ge 4$), the definition of $\delta_{\min}$ gives $\max(h_i(x), h_j(x)) \ge \delta_{\min} > \varepsilon$, a contradiction. (Note $\delta_{\min} > 0$ for $N \ge 4$ because non-adjacent closed edges of a convex polygon are disjoint, so the continuous positive function $\max(h_i, h_j)$ attains a positive minimum on compact $\overline{Q}$.)
- If $e_i$ and $e_j$ are adjacent at a convex vertex $v_k$ with interior angle $\alpha_k \in (0, \pi)$, let $\theta \in [0, \alpha_k]$ be the angle of $x - v_k$ measured from $e_i$ toward $e_j$. Then $h_i(x) = \|x - v_k\|\sin\theta$ and $h_j(x) = \|x - v_k\|\sin(\alpha_k - \theta)$. Put $\gamma_k := \min(\alpha_k / 2, \pi - \alpha_k) \ge \gamma_{\min}$. If $\theta \le \alpha_k / 2$, then $\alpha_k - \theta \in [\alpha_k / 2, \alpha_k] \subset [\gamma_k, \pi - \gamma_k]$, so $\sin(\alpha_k - \theta) \ge \sin\gamma_k$; if $\theta \ge \alpha_k / 2$, then $\theta \in [\alpha_k / 2, \alpha_k] \subset [\gamma_k, \pi - \gamma_k]$, so $\sin\theta \ge \sin\gamma_k$. In either case $\max(h_i(x), h_j(x)) \ge \|x - v_k\|\sin\gamma_k \ge \operatorname{clearance}(x)\sin\gamma_{\min} > K_{\mathrm{conv}}(Q)\varepsilon \sin\gamma_{\min} > \varepsilon$, contradicting $\max(h_i(x), h_j(x)) \le \varepsilon$.

*(Remark: omitting $\pi - \alpha_k$ from $\gamma_{\min}$ fails on obtuse convex vertices $\alpha_k \in (2\pi/3, \pi)$, as verified explicitly by mutation `M5` in `verify/stress.py` on a $170^\circ$ convex kite.)* $\square$

# References

- **[AIM142]** AIM Problem Catalogue (`MColbrook/AIM`), Problem 142: *An irrational polygon with nonergodic billiard flow* (closed as answered October 15, 2026 via PR #170, with companion independent AI review *AIM142: independent zero-frequency proof audit*), \nolinkurl{https://github.com/MColbrook/AIM/blob/main/problems/142-irrational-nonergodic-polygon.md}, \nolinkurl{https://github.com/MColbrook/AIM/pull/170}, and \nolinkurl{https://github.com/MColbrook/AIM/blob/main/research/solution_reviews/2026-10-15-active-prs/142-independent-zero-frequency-review.md}.
- **[CF26]** J. Chaika and G. Forni, *Weakly mixing polygonal billiards*, Annals of Mathematics (2) **203** (2026), no. 3, 695--735, doi:10.4007/annals.2026.203.3.1, arXiv:2003.00890.
- **[FM25]** G. Forni and N. Moll, *Cohomological equation for geodesic flows on flat surfaces*, preprint (October 20, 2025), arXiv:2510.18128v1.
- **[For26]** G. Forni, *Existence of a Periodic Orbit for Billiards in Polygons*, preprint (June 2026), arXiv:2606.10102.
- **[Gut12]** E. Gutkin, *Billiard dynamics: An updated survey with the emphasis on open problems*, Chaos **22** (2012), no. 2, 026116, doi:10.1063/1.4729307, arXiv:1301.2547v1.
- **[Kat87]** A. Katok, *The growth rate for the number of singular and periodic orbits for a polygonal billiard*, Communications in Mathematical Physics **111** (1987), no. 1, 151--160, doi:10.1007/BF01239021.
- **[Kat04]** A. Katok, *Five Most Resistant Problems in Dynamics*, Clay Mathematics Institute / MSRI Conference on Recent Progress in Dynamics (September 27, 2004), \nolinkurl{https://www.slmath.org/workshops/267/schedules/1789}.
- **[KMS86]** S. Kerckhoff, H. Masur, and J. Smillie, *Ergodicity of billiard flows and quadratic differentials*, Annals of Mathematics (2) **124** (1986), no. 2, 293--311, doi:10.2307/1971280.
- **[MT02]** H. Masur and S. Tabachnikov, *Rational billiards and flat structures*, in *Handbook of Dynamical Systems*, Vol. 1A, North-Holland, Amsterdam, 2002, pp. 1015--1089, doi:10.1016/S1874-575X(02)80015-7.
- **[OAI26a]** OpenAI, *Ergodicity of triangular billiards with an irrational angle*, unrefereed preprint (September 25, 2026) and Apache-2.0 Lean 4 formalization (\nolinkurl{OAI/Dynamics/TriangleBilliards/}), GitHub repository `openai/math`, commit \nolinkurl{0a7d702ba75db81ba09de7600adeefcd637588c1}, \nolinkurl{https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Ergodicity-of-triangular-billiards-with-an-irrational-angle-September-25-2026/Ergodicity-of-triangular-billiards-with-an-irrational-angle-September-25-2026.pdf}.
- **[OAI26b]** OpenAI, *Weak mixing of triangular billiards with an irrational angle*, unrefereed preprint (October 5, 2026; 13-page PDF, `build/sections/*.tex`), GitHub repository `openai/math`, commit \nolinkurl{0a7d702ba75db81ba09de7600adeefcd637588c1}, \nolinkurl{https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Weak-mixing-of-triangular-billiards-with-an-irrational-angle-October-5-2026/weak-mixing-triangular-billiards.pdf}.
- **[Vor97]** Ya. B. Vorobets, *Ergodicity of billiards in polygons*, Sbornik: Mathematics **188** (1997), no. 3, 389--434, doi:10.1070/SM1997v188n03ABEH000211.
- **[ZK75]** A. N. Zemlyakov and A. B. Katok, *Topological transitivity of billiards in polygons*, Mathematical Notes **18** (1975), no. 2, 760--764, doi:10.1007/BF01818045.
