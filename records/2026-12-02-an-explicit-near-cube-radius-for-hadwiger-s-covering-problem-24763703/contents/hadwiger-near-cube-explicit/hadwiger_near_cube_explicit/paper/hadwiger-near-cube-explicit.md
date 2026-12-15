---
title: "An explicit near-cube radius for Hadwiger's covering problem: $c(K) \\le 2^n-1$ when $(1-\\frac{1}{8n})[-1,1]^n \\subseteq T(K) \\subseteq [-1,1]^n$ and $K$ is not a parallelotope (Lean 4 verified)"
author: "Aditya Reddy Pullagurla (decomposition.ai)"
date: "3 December 2026"
geometry: margin=2.5cm
fontsize: 11pt
header-includes:
  - \usepackage{amsmath,amssymb}
  - \AtBeginDocument{\renewcommand{\setminus}{\mathbin{\backslash}}}
---

# Abstract

Let $Q_n=[-1,1]^n$ and let $K\subset\mathbb{R}^n$, $n\ge 2$, be a convex body (compact, convex, nonempty interior) that is not a parallelotope. We prove that if $(1-\frac{1}{8n})\,Q_n \subseteq T(K) \subseteq Q_n$ for some invertible affine map $T$, then the boundary of $K$ is illuminated by $2^n-1$ directions, so $K$ is covered by $2^n-1$ smaller positive homothets of itself: $I(K)=c(K)\le 2^n-1$. In terms of the Banach–Mazur distance (non-symmetric definition), this holds whenever $d_{BM}(K,Q_n) < 1+\frac{1}{16n-1}$. Livshyts and Tikhomirov (Discrete Comput. Geom. 2020) proved this statement for $n\ge 3$ with a radius $\delta(n)>0$ that their paper does not make explicit; the present note gives an explicit radius, and its construction follows theirs. We also prove: if $(1-\frac{1}{16n})Q_n \subseteq A(\frac12(K-K)) \subseteq Q_n$ for an invertible linear $A$, then $c(K)\le 2^n-1$. In $\mathbb{R}^3$ a separate argument gives the larger neighbourhood $\frac{19}{20}Q_3\subseteq T(K)\subseteq Q_3$ (difference-body form $\frac{39}{40}$), and, as a corollary with a very small constant, $c(K)\le 7$ when $\frac12(K-K)$ is in John's position with mean half-width above $\frac32-10^{-12}$. All statements are proved in Lean 4 with Mathlib (no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound` only). The $\mathbb{R}^3$ formalization builds on the Lean formalization of Aiger, Har-Peled and Žužić (arXiv:2611.32334). Specialists have not reviewed this note.

# 1. Statements

Throughout, a *convex body* is a compact convex set with nonempty interior, $Q_n=[-1,1]^n$, and a *parallelotope* is an invertible affine image of $Q_n$. A nonzero direction $u$ *illuminates* $x\in\partial K$ if $x+tu\in\operatorname{int}K$ for some $t>0$. $I(K)$ is the least number of directions illuminating all of $\partial K$, and $c(K)$ is the least number of translates $rK+v_i$, $0<r<1$, covering $K$. Boltyanski showed $I(K)=c(K)$ [Bo]. Hadwiger [Ha] (see also Levi [Le] in the plane) asked whether $c(K)\le 2^n$ for every convex body in $\mathbb{R}^n$, with equality only for parallelotopes. For background see [BK].

**Theorem A (explicit near-cube radius, every $n\ge 2$).** Let $K\subset\mathbb{R}^n$, $n\ge2$, be a convex body that is not a parallelotope. If there are an invertible linear map $A$ and $b\in\mathbb{R}^n$ with
$$\Big(1-\frac{1}{8n}\Big)Q_n \;\subseteq\; A(K)+b \;\subseteq\; Q_n,$$
then $\partial K$ is illuminated by $2^n-1$ nonzero directions, and $K\subseteq\bigcup_{i=1}^{2^n-1}(rK+v_i)$ for some $r\in(0,1)$ and $v_i\in\mathbb{R}^n$. Hence $I(K)=c(K)\le 2^n-1$.

The inner and outer cubes in Theorem A are concentric. We use the Banach–Mazur distance as defined in [LT] for bodies that need not be symmetric: $d_{BM}(K,L)$ is the infimum of $\lambda\ge1$ for which there are an invertible linear $T$ and vectors $x,y$ with $K\subseteq T(L)+x\subseteq \lambda K+y$.

**Corollary A$'$ (Banach–Mazur form).** If $K$ is not a parallelotope and $d_{BM}(K,Q_n) < 1+\frac{1}{16n-1}$, then $c(K)\le 2^n-1$.

*Proof.* Pick $\lambda<\frac{16n}{16n-1}$ and an affine $T_0$ with $Q_n\subseteq T_0(K)\subseteq \lambda Q_n + y$. From $Q_n\subseteq\lambda Q_n+y$ we get $|y_i|\le\lambda-1$ for every $i$. Put $T=\lambda^{-1}(T_0-y)$. Then $T(K)\subseteq Q_n$ and $T(K)\supseteq\lambda^{-1}(Q_n-y)\supseteq \frac{2-\lambda}{\lambda}Q_n$. Since $\lambda<\frac{16n}{16n-1}$ gives $\frac{2-\lambda}{\lambda} > 1-\frac{1}{8n}$, Theorem A applies. $\square$

Conversely, the hypothesis of Theorem A implies $d_{BM}(K,Q_n)\le 1+\frac{1}{8n-1}$. We do not claim Theorem A for all bodies with $d_{BM}(K,Q_n)\le 1+\frac{1}{8n-1}$. Those bodies need only satisfy the non-concentric containment, and our proof uses the concentric one.

**Theorem B (difference-body form, every $n\ge2$).** Let $K\subset\mathbb{R}^n$ be a convex body that is not a parallelotope and let $S=\frac12(K-K)$. If $(1-\frac{1}{16n})Q_n\subseteq A(S)\subseteq Q_n$ for an invertible linear map $A$, then $c(K)\le 2^n-1$. This follows from Theorem A and the stability lemma below.

**Lemma B$'$ (difference-body cube stability, every $n\ge1$).** If $0\le\alpha\le\frac12$ and $(1-\alpha)Q_n\subseteq \frac12(K-K)\subseteq Q_n$, then $(1-2\alpha)Q_n\subseteq K+t\subseteq Q_n$ for some $t\in\mathbb{R}^n$.

**Theorem C (sharper constant in $\mathbb{R}^3$).** Let $K\subset\mathbb{R}^3$ be a convex body that is not a parallelepiped. If $\frac{19}{20}Q_3\subseteq A(K)+b\subseteq Q_3$ for an invertible linear $A$ and $b\in\mathbb{R}^3$, then $\partial K$ is illuminated by $7$ directions and $c(K)\le7$. If $\frac{39}{40}Q_3\subseteq A(\frac12(K-K))\subseteq Q_3$, the same conclusion holds.

For $n=3$, Theorem A requires the ratio $1-\frac1{24}=\frac{23}{24}$, and Theorem C requires only $\frac{19}{20}<\frac{23}{24}$. By the argument of Corollary A$'$, Theorem C applies whenever $d_{BM}(K,Q_3)<\frac{40}{39}$. Theorem A alone gives $\frac{48}{47}$.

**Corollary D (a consequence of Theorem C).** Let $K\subset\mathbb{R}^3$ be a convex body that is not a parallelepiped and let $S=\frac12(K-K)$. Suppose $S$ contains the unit ball $B^3$ and has a John decomposition: unit vectors $v_1,\dots,v_r$ ($r\ge3$) with $|\langle v_s,x\rangle|\le1$ for all $x\in S$, and weights $c_s>0$ with $\sum_s c_s=3$ and $\sum_s c_s\langle v_s,x\rangle\langle v_s,y\rangle=\langle x,y\rangle$. If $I_S:=\int_{S^2}h_S\,d\tilde\sigma>\frac32-10^{-12}$, where $\tilde\sigma$ is the normalized surface measure, then $\frac{39}{40}Q_3\subseteq A(S)\subseteq Q_3$ for some invertible linear $A$, and hence $c(K)\le7$.

Aiger, Har-Peled and Žužić [AHZ] proved that $I_S\le\frac32$ in this position, with equality only for parallelepipeds, and used a bound on $I_S$ to show $c(K)\le 8$ for every convex body in $\mathbb{R}^3$. Corollary D says only that bodies with $I_S$ within $10^{-12}$ of the extreme value are close to a cube, so Theorem C applies. It is a stability statement with a very small constant. It does not cover the range of $I_S$ that a full proof of $c(K)\le7$ in $\mathbb{R}^3$ would need.

## 1.1 Which statements are formally audited

Each Lean project has a *challenge* file. It states the theorems with Mathlib definitions only, and its proofs are left as `sorry`. A matching *solution* file proves the same statements. A type-comparison check, described in Section 7, confirms that the two statements are identical. A reader auditing the result therefore needs to read only the challenge file. The internal lemmas are proved in the same build, but they are stated with the project's own definitions, so a reader must also check those definitions.

*Audited interface* (statements in the challenge files; proofs in the solution files):

- Theorem A, covering and illumination forms: `hadwiger_nd_near_cube_covering`, `hadwiger_nd_near_cube_illumination` in `NearCubeNdChallenge.lean`.
- Theorem B, covering and illumination forms: `hadwiger_nd_near_cube_diff_body_covering`, `hadwiger_nd_near_cube_diff_body_illumination` in `NearCubeNdChallenge.lean`.
- Theorem C, all four forms: `hadwiger_3d_near_cube_c7`, `hadwiger_3d_near_cube_illumination`, `hadwiger_3d_near_cube_diff_body_c7`, `hadwiger_3d_near_cube_diff_body_illumination` in `NearCubeChallenge.lean`.

*Internal Lean lemmas* (proved in the same builds, stated with project definitions):

- Lemma B$'$: `HadwigerNd.diff_body_cube_stability` (`Solution/Nd/Basic.lean`) and, for $n=3$, `Hadwiger3D.NearCube.diff_body_cube_stability`.
- Corollary D: `john_near_cube_of_high_mean_width` and `hadwiger_3d_high_mean_width_c7`, namespace `Hadwiger3D.NearCube`, file `Solution/NearCube/HighMeanWidthJohn.lean`. These use the definitions `supportFn`, $\sigma$`Sphere` (normalized surface measure), `halvedDiff` and `IsParallelepiped` from the [AHZ] formalization.

*Not formalized:* Corollary A$'$ (proved on paper above).

In the challenge files, "not a parallelotope" is written out as: there are no invertible continuous linear $A$ and $b$ with $K=A(Q_n)+b$. The covering conclusion uses a single ratio $r\in(0,1)$ for all $2^n-1$ translates.

# 2. Relation to prior work

**Livshyts–Tikhomirov.** Theorem 1 of [LT] states the following. For every $n\ge3$ there is $\delta(n)>0$ such that every convex body $B\subset\mathbb{R}^n$ with $1\ne d_{BM}(B,Q_n)\le1+\delta(n)$ can be illuminated by $2^n-1$ directions. The authors state that $\delta(n)$ is not explicit, because parts of the argument use continuity, and they add that the arguments could in principle be reworked to give an explicit $\delta(n)$. They give no value, not even for $n=3$. Theorem A gives the explicit radius $\frac{1}{16n-1}$ in their distance (Corollary A$'$), or the concentric ratio $1-\frac{1}{8n}$. Theorem C gives $\frac{40}{39}$ in $\mathbb{R}^3$. The case $n=2$ of Theorem A is not new: Levi [Le] proved that every planar convex body other than a parallelogram satisfies $c(K)=3$.

**The construction follows [LT].** In [LT] the illuminating set starts from the $2^n$ sign vectors, which illuminate the cube. Two adjacent sign vectors are "glued together" into one direction, and the directions next to the glued pair are moved by a factor $\theta$ in one coordinate (their class $C_n(\varepsilon,\theta)$). Our directions have the same shape. For a cube edge $e$ we take $2^n-2$ directions in which the coordinates agreeing with $e$'s sign pattern are scaled by $\theta=\frac14$, plus one direction $d_e(t)$ replacing the two sign vectors at the ends of $e$. Our contribution is a proof in which every constant is explicit:

- the localization of the unlit set (Step 1);
- a coercivity estimate on the cube $\{\pm1\}^{n-1}$ that replaces the continuity arguments (Step 2);
- a contraction argument showing that the body is a parallelotope if no edge works (Step 3).

Our family differs from [LT] in detail: we scale every coordinate that agrees with the sign pattern of $e$ (Section 3), and the last direction $d_e(t)$ is chosen from a one-parameter family.

**Other prior work.** In $\mathbb{R}^3$, Aiger, Har-Peled and Žužić [AHZ] proved $c(K)\le8$ for all convex bodies, with a Lean 4 formalization. For centrally symmetric bodies in $\mathbb{R}^3$ that are not parallelepipeds, the bound $c(K)\le6$ is in our earlier record [P1].

**Literature search (3 December 2026).** We looked for explicit radii in the Livshyts–Tikhomirov theorem that appeared after [LT].

- **OpenAlex:** we listed the 7 works citing [LT]. They are Huang–Slomka–Tkocz–Vritsiou (JEMS 2021), Sun–Vritsiou (2024 and 2025), Fejes Tóth–Kuperberg (2023), Rotem–Schejter–Slomka (2026), our record [P1], and a 2026 University of Calgary thesis by I. Ivanov. None of the titles or abstracts we could read mentions an explicit neighbourhood of the cube. The Ivanov thesis page was not accessible, so we did not read it.
- **Keyword searches:** we searched arXiv, OpenAlex and the web for explicit near-cube illumination bounds, including names such as Naszódi and Bezdek. They found no explicit $\delta(n)$. The search turned up Gorodzha (arXiv:2609.23913, 2026) on fractional illumination, which does not address this question.

This is a report of our search, not a claim of priority.

# 3. Proof of Theorem A

This section condenses the argument; the full write-up with every inequality is `paper/PROOF_nd.md` in the attached archive.

By affine invariance we may assume $(1-\varepsilon)Q_n\subseteq K\subseteq Q_n$ with $\varepsilon=\varepsilon_n=\frac1{8n}$, so $0\in\operatorname{int}K$. Put $r_n=\frac{3}{10n}$ and $\tau_n=\frac{5}{80n-17}$. Let $K^\circ=\{y:\langle y,z\rangle\le1\ \forall z\in K\}$, and for $x\in\partial K$ let $F_x=\{y\in K^\circ:\langle y,x\rangle=1\}$.

**Lemma 3.1 (polar criterion).** $u$ illuminates $x\in\partial K$ if and only if $\langle y,u\rangle<0$ for all $y\in F_x$.

*Proof.* If $x+tu\in\operatorname{int}K$, test $y\in F_x$ against a point $x+tu+\rho y/(2\|y\|)\in K$. For the converse, separate $x+u/(k+1)$ from $\operatorname{int}K$ to get $y_k\in K^\circ$, and pass to a limit in the compact set $K^\circ$. $\square$

**Lemma 3.2 (polar $\ell_1$ bound).** For $y\in K^\circ$, $(1-\varepsilon)\|y\|_1\le1$. (Test $y$ against $(1-\varepsilon)\operatorname{sgn}(y)\in K$.)

**Directions.** Fix an axis $d$ and a sign vector $\sigma\in\{\pm1\}^{[n]\setminus\{d\}}$. Together these index an edge $e=(d,\sigma)$ of $Q_n$. For $\tau\in\{\pm1\}^{[n]\setminus\{d\}}$ with $\tau\ne-\sigma$ and $\tau_d\in\{\pm1\}$, define $u(\tau,\tau_d)$ by
$$u_d=\tau_d,\qquad u_j=\tfrac14\sigma_j \text{ if } \tau_j=\sigma_j,\qquad u_j=-\sigma_j \text{ if }\tau_j=-\sigma_j\quad(j\ne d).$$
This gives $2^n-2$ directions $D(e)$. Add the one-parameter direction $d_e(t)=te_d-\sum_{j\ne d}\sigma_je_j$. Let $R(e)\subseteq\partial K$ be the set of boundary points that no direction of $D(e)$ illuminates. We show that for some edge $e$ and some $t$, the direction $d_e(t)$ illuminates all of $R(e)$. Then $D(e)\cup\{d_e(t)\}$ illuminates $\partial K$.

**Step 1 (localization).** Every $x\in R(e)$ satisfies $\sigma_jx_j>1-r_n$ for all $j\ne d$.

*Proof sketch.* Suppose $\sigma_{j_0}x_{j_0}\le1-r_n$. Choose $\tau_{j_0}=\sigma_{j_0}$. For the other coordinates choose $\tau_j$ and $\tau_d$ with $\tau_jx_j\le0$ and $\tau_dx_d\le0$. For $y\in F_x$, split $\|y\|_1=p_0+G+B$ into the parts that help and hurt $\langle y,u\rangle$. From $\langle y,x\rangle=1$ and Lemma 3.2 one gets $(r_n-\varepsilon)p_0+(1-\varepsilon)B\le\varepsilon G$ with $G>0$. Because $r_n-\varepsilon>\varepsilon$ and $1-\varepsilon>4\varepsilon$, this gives $\langle y,u\rangle\le\frac14p_0+B-\frac14G<0$. By Lemma 3.1, $u$ illuminates $x$, a contradiction. $\square$

Consequently, for $x\in R(e)$ and $y\in F_x$, we have $\sum_{j\ne d}\sigma_jy_j\ge\frac{1-2\varepsilon}{1-\varepsilon}-|y_d|$. Suppose no $d_e(t)$ illuminates $R(e)$. A compactness argument on $\{(x,y):x\in R(e),y\in F_x\}$ then gives points $p^\pm\in R(e)$ with functionals $y^\pm\in F_{p^\pm}$ such that $y^+_d>0>y^-_d$ and
$$\textstyle\sum_{j\ne d}\sigma_j\big(y^+_j/y^+_d+y^-_j/(-y^-_d)\big)\le0. \tag{1}$$

**Step 2 (coercivity on the cube $\{\pm1\}^m$, $m=n-1$).** Fix the axis $d$ and suppose (1) holds for all $2^m$ edges parallel to $e_d$. Normalize slopes $a^\pm(\sigma)=y^\pm_{\ne d}/|y^\pm_d|$ and horizontal positions $x^\pm(\sigma)$. Supporting-hyperplane inequalities between the points for different $\sigma$ give cyclic monotonicity: $\langle a(\sigma),x(\sigma)-x(\tau)\rangle+z(\sigma)-z(\tau)\ge0$. By Step 1, $|x_j(\sigma)-\sigma_j|\le r$.

*Proposition 3.3.* Let $m\ge1$, and let $r\in[0,1)$ satisfy $1-(3m-1)r-(m-2)r^2>0$ when $m\ge2$. Suppose cyclic monotonicity holds and $|x_j(\sigma)-\sigma_j|\le r$. Then $S=\sum_\sigma\sum_j\sigma_ja_j(\sigma)\ge0$, and $S=0$ forces $a$ to be constant.

The proof sums two kinds of inequality over the cube. The edge inequalities give $|s_e|\le s_e+\frac{r}{1-r}\mathrm{tr}_e$. On every 2-face there are inequalities from the two diagonals and the two 4-cycles, the latter obtained by summation by parts. Exact double-counting identities over all $(\sigma,j,k)$ combine these into
$$(1-\theta_m)E_{\rm trans}\le(4+2r)(m-1)\cdot 2S,\qquad (1-r)(1-\theta_m)=1-(3m-1)r-(m-2)r^2 .$$
At $r=r_n$ the right-hand factor equals $\frac{10n^2+111n+27}{100n^2}>\frac1{10}$. Applying the proposition to $a^+$ and $a^-$ and using (1) forces $a^+\equiv a_c$ and $a^-\equiv-a_c$. So $K$ lies in a slab $c_{\rm lo}\le\langle n_d,x\rangle\le c_{\rm hi}$ with normal $n_d=e_d+\sum_{j\ne d}a_{c,j}e_j$, and both faces of the slab are touched inside every $R(d,\sigma)$. Comparing with a corner point of $(1-\varepsilon)Q_n$ bounds the slope: $\sum_{j\ne d}|a_{c,j}|\le\frac{\varepsilon}{2-\varepsilon-r_n}=\tau_n$.

**Step 3 (contraction).** Suppose no edge works for any axis. Then Step 2 gives $n$ slabs with normals $n_i$, where $n_{i,i}=1$ and $\sum_{k\ne i}|n_{i,k}|\le\tau_n$. Because the normal matrix is diagonally dominant, every $y$ expands as $y=\sum\beta_in_i$ with $\|\beta-y\|_1\le\frac{\tau_n}{1-\tau_n}\|y\|_1$. Fix a corner $\omega$ of the slab parallelotope, and let $q_i\in K$ be the touching points from Step 2. Some direction of $D(e)$ fails to illuminate each $q_i$, which gives an active functional with $\frac14y_j\ge\sum_{k\ne j}y_k$. In the slab basis this yields $\sum_{k\ne j}|\beta_k|\le\frac12\beta_j$; the exact rational margin is $-\frac{76}{5175}$, checked in Lean and in `verify_nd_near_cube.py`. Then the largest slack $M$ of the $q_i$ against the other slabs satisfies $M\le\frac12M$, so $M=0$. Hence every corner of the slab parallelotope lies in $K$. By convex interpolation one coordinate at a time, $K$ equals that parallelotope, which contradicts the hypothesis. Theorem A follows, and Boltyanski's reduction from illumination to covering, proved in `Solution/Nd/Basic.lean`, gives the covering form. $\square$

# 4. Proof of Lemma B$'$ and Theorem B

For each coordinate $i$, translate $K$ so that $\max_K x_i=-\min_K x_i$. Since $\frac12(x^{\max}-x^{\min})\in S\subseteq Q_n$, we get $K+t\subseteq Q_n$. For each $\sigma\in\{\pm1\}^n$ we have $(1-\alpha)\sigma\in S$, so $(1-\alpha)\sigma=\frac12(a-b)$ with $a,b\in K+t\subseteq Q_n$. Then $\sigma_ia_i=2(1-\alpha)+\sigma_ib_i\ge1-2\alpha$. Convex interpolation one coordinate at a time gives $(1-2\alpha)Q_n\subseteq K+t$. With $\alpha=\frac1{16n}$ this is the hypothesis of Theorem A. $\square$

# 5. Proof outline of Theorem C ($\mathbb{R}^3$, ratio $\frac{19}{20}$)

The same three steps are run with $\varepsilon=\frac1{20}$ and different estimates.

- *Localization* (radius $\frac{3}{20}$) is proved by checking four sign cases directly.
- *Coercivity.* Step 2 is replaced by an estimate on the 4 vertical edges of the cube: $\frac{7}{40}M\le S$, where $M$ is the largest coordinate difference between the slopes. It is applied to every 4-tuple of a product measure built from the finite convex combinations that witness unilluminability.
- *Slope bound.* The slab slopes satisfy $|a_1|+|a_2|\le\frac1{36}$.
- *Contraction.* The contraction step uses the bound $\frac{54}{121}<\frac12$.

The difference-body form uses Lemma B$'$ with $\alpha=\frac1{40}$. The full argument is `paper/PROOF_3d.md` in the attached archive, and the Lean proof is `Solution/NearCube/EdgeMergeRigidity.lean` (2,901 lines).

# 6. Proof outline of Corollary D

Let $F(u)=\sum_sc_s|\langle v_s,u\rangle|$. Then $h_S\le F$ and $\int F\,d\tilde\sigma=\frac32$ [AHZ], so $\int(F-h_S)\,d\tilde\sigma<10^{-12}$. The function $F-h_S$ is $5$-Lipschitz on $S^2$. If it reached $\frac1{1040}$ at some point, it would exceed $\frac1{2080}$ on a cap of normalized area $\frac{1}{4\cdot10400^2}$, which would force the integral to be at least $\frac{1}{899{,}891{,}200{,}000}>10^{-12}$. Hence $F-h_S\le\frac{1}{1040}$ everywhere.

Evaluated at the contact points, this bound shows that the contact vectors cluster around three nearly orthogonal directions $v_{t_1},v_{t_2},v_{t_3}$. With $A(x)=(\langle v_{t_k},x\rangle)_{k}$ we get $A(S)\subseteq Q_3$, and each corner value is $h_S(\sum s_kv_{t_k})\ge3-\frac1{40}$. Together these give $\frac{39}{40}Q_3\subseteq A(S)$, and Theorem C applies. The Lean proof is `Solution/NearCube/HighMeanWidthJohn.lean` (735 lines). $\square$

# 7. Formal verification and provenance

**Toolchain.** Both projects use Lean `v4.33.1` and Mathlib `v4.33.1`, built on an Apple Silicon Mac on 3 December 2026 from source copies of the project files, with no reused project build outputs.

**$n$-dimensional project (`lean_nd/`).** This is the lab's own code and imports only Mathlib. It has three files: `Solution/Nd/Basic.lean` (685 lines), `Step2Coercivity.lean` (1,103 lines) and `NearCubeNd.lean` (1,677 lines).

- `lake build NearCubeNdChallenge NearCubeNdSolution` completes 3,099 jobs in 35 s. The only `sorry` warnings come from the challenge file, whose proofs are deliberately left as `sorry`.
- `#print axioms` reports `[propext, Classical.choice, Quot.sound]` for the 4 audited theorems and for the internal lemmas `HadwigerNd.diff_body_cube_stability` and `HadwigerNd.NearCube.near_cube_standard_illumination`.

**$\mathbb{R}^3$ project (`lean_3d/`).** The project has three layers:

- 33 `Solution/*` modules and `Challenge.lean`, `ChallengeAudit.lean` and `Solution.lean`. These are byte-identical to the Lean formalization shipped as an ancillary file with [AHZ]. Only `lakefile.lean` differs, because it adds the new targets.
- `Solution/Lassak/*`, which is from our earlier record [P1]. The new proof imports only `DualIllum.lean` from it (the polar illumination criteria). One file there differs from [P1] in three doc-comment lines.
- The new files `Solution/NearCube/EdgeMergeRigidity.lean` and `HighMeanWidthJohn.lean`, together with `NearCubeChallenge.lean` and `NearCubeSolution.lean`.

`lake build NearCubeChallenge NearCubeSolution` completes 8,728 jobs in 132 s, compiling the 19 project modules these targets import. The only `sorry` warnings come from the challenge file. `#print axioms` reports `[propext, Classical.choice, Quot.sound]` for the 4 audited theorems and for the internal lemmas listed in Section 1.1. The $n$-dimensional project does not depend on [AHZ].

**Statement identity.** `audit/CompareTypes.lean` contains a copy of each challenge file with every theorem renamed to `chk.<name>`. It checks in the Lean kernel that each solution theorem has exactly the type of its challenge statement (`typesEqual=true`, no universe parameters). All 8 checks pass. Logs are in `logs/`.

# 8. Numerical checks (not part of the proof)

These scripts are sanity checks only. The proofs are the Lean files.

- `verify/verify_nd_near_cube.py` checks the rational inequalities of Section 3 exactly, for $n\in\{2,\dots,20,50,100,1000,10000\}$. It also tests the Step 2 identities on 1,040 random instances for $n=2,\dots,6$, and tests illumination by the constructed directions on perturbed cubes for $n=2,3,4$ and on $\ell_p$ balls for $n=2,\dots,5$. Runtime is 0.8 s.
- `verify/verify_near_cube_7.py` performs the analogous checks for Theorem C and the constants of Corollary D. Runtime is 4.3 s.

Both use Python 3.9 with NumPy 2.0 and SciPy 1.13.

# 9. Scope and limits

- We do not know the largest radius for which the statement holds. We have no example showing that the ratio $1-\frac1{8n}$, or $\frac{19}{20}$ in $\mathbb{R}^3$, cannot be improved. Remark 1 of [LT] shows that bodies arbitrarily close to the cube can have $I(K)=2^n-1$ exactly, so near the cube $2^n-1$ is the right count.
- In Banach–Mazur terms, the radius proved is $\frac{1}{16n-1}$ (Corollary A$'$), not $\frac{1}{8n-1}$. The latter corresponds to the concentric form only.
- For $n=2$ the statement is a weak case of Levi's theorem [Le].
- Hadwiger's conjecture itself, and the bound $c(K)\le 2^n-1$ for non-parallelotopes far from the cube, are not addressed. Corollary D covers only bodies with $I_S>\frac32-10^{-12}$.
- Corollary A$'$ and the outlines in Sections 5 and 6 are not themselves formalized. The formal statements are those listed in Section 1.1.
- Specialists have not reviewed this note. The text and the Lean code were produced with substantial help from AI systems; the author directed the work. Correctness of the formal statements rests on the Lean kernel and on reading the challenge files.

# References

- [AHZ] D. Aiger, S. Har-Peled, G. Žužić, *Hadwiger's covering conjecture in three dimensions*, arXiv:2611.32334 (2026), with Lean 4 ancillary files.
- [BK] K. Bezdek, M. A. Khan, *The geometry of homothetic covering and illumination*, arXiv:1602.06040 (2016).
- [Bo] V. G. Boltyanski, *The problem of illuminating the boundary of a convex body*, Izv. Mold. Fil. Akad. Nauk SSSR 10 (76) (1960), 77–84.
- [Ha] H. Hadwiger, *Ungelöste Probleme Nr. 20*, Elem. Math. 12 (1957), 121.
- [Le] F. W. Levi, *Überdeckung eines Eibereiches durch Parallelverschiebung seines offenen Kerns*, Arch. Math. 6 (1955), 369–370, doi:10.1007/BF01900507.
- [LT] G. Livshyts, K. Tikhomirov, *Cube is a strict local maximizer for the illumination number*, Discrete Comput. Geom. 63 (2020), 209–228, doi:10.1007/s00454-019-00115-9, arXiv:1710.05070.
- [P1] A. R. Pullagurla, *Hadwiger's covering problem for centrally symmetric bodies in $\mathbb{R}^3$: parallelepipeds need 8 smaller homothets, every other body needs at most 6 (Lean 4 verified)*, Zenodo (2026), doi:10.5281/zenodo.24734429.
