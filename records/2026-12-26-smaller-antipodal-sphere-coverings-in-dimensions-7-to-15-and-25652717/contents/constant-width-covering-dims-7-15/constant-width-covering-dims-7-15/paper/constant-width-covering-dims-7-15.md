---
title: "Smaller antipodal sphere coverings in dimensions 7 to 15, and fewer fixed lines that X-ray every body of constant width (computer-assisted)"
subtitle: "Origin-symmetric point sets on the sphere in $\\mathbb{R}^d$ whose caps of angular radius $\\arccos\\,((d-1)/(2d))^{1/2}$ cover the sphere, with exact rational certificates, improving the nine sizes of Bondarenko, Prymak and Radchenko"
author: "Aditya Reddy Pullagurla (decomposition.ai)"
date: "26 December 2026 · Preprint, not peer reviewed"
geometry: margin=0.8in
fontsize: 10pt
colorlinks: true
linkcolor: blue
urlcolor: blue
header-includes:
  - \usepackage{amsmath,amssymb,booktabs,graphicx,xurl,etoolbox,microtype}
  - \setlength{\emergencystretch}{4em}
  - \sloppy
  - \hbadness=10000
  - \AtBeginEnvironment{longtable}{\footnotesize\setlength{\tabcolsep}{3pt}\renewcommand{\arraystretch}{1.15}}
  - \renewcommand{\setminus}{\mathbin{\backslash}}
  - \let\origtextunderscore\textunderscore
  - \renewcommand{\textunderscore}{\origtextunderscore\allowbreak}
---

## Abstract

Let $w_d$ be the smallest size of an origin-symmetric finite set $A \subset \mathbb{S}^{d-1}$ whose spherical covering radius is at most $\arccos\,((d-1)/(2d))^{1/2}$. By Lemma 3.1 of Bezdek and Kiss (2009), such a set gives $X(W) \le |A|/2$ for the X-ray number of every convex body $W \subset \mathbb{R}^d$ of constant width, hence $I(W) \le |A|$ for its illumination number. Bondarenko, Prymak and Radchenko (Canad. Math. Bull. 2022, Theorem 1) proved $w_d \le$ $112, 240, 470, 692, 2024, 3832, 7074, 11132, 16442$ for $d = 7, \dots, 15$. We prove

$w_7 \le 98$, $w_8 \le 200$, $w_9 \le 330$, $w_{10} \le 524$, $w_{11} \le 990$, $w_{12} \le 2094$, $w_{13} \le 3510$, $w_{14} \le 8556$, $w_{15} \le 14620$,

improving all nine. Consequently every convex body of constant width in $\mathbb{R}^d$, $7 \le d \le 15$, has X-ray number at most $49, 100, 165, 262, 495, 1047, 1755, 4278, 7310$ and illumination number (equivalently, covering number by smaller homothets) at most $98, 200, 330, 524, 990, 2094, 3510, 8556, 14620$, respectively. Because our coverings have covering radius strictly below the threshold, one fixed set of lines works for all bodies of constant width at once (Lemma 6). For $d = 8, \dots, 13$ these bounds are smaller than every upper bound on these two numbers that we found in the literature, including bounds where the directions may depend on the body; for $d = 7$, $14$, $15$ smaller body-dependent bounds are known, and our improvement there concerns $w_d$ and fixed line sets. Each covering is the union of a few orbits of integer vectors under coordinate permutations and sign change. The covering radius is bounded through the polar body, following Bondarenko, Prymak and Radchenko; a rearrangement argument reduces each orbit to two linear inequalities on a Weyl chamber, rounding norms up gives a rational outer polytope with at most $27$ inequalities, and a vertex list with a self-checking completeness certificate gives an exact rational bound. Two separately written exact verifiers, one of them also enumerating vertices with the programs `lrs` and `normaliz`, and a stress file check all nine certificates and reject 22 corrupted inputs.

## 1. Introduction and prior work

A *convex body* is a compact convex set with nonempty interior. A boundary point $p$ of a convex body $W \subset \mathbb{R}^d$ is *illuminated* by a direction $u \in \mathbb{S}^{d-1}$ if the ray $\{p + tu : t > 0\}$ meets the interior of $W$, and *X-rayed* along the line $\mathbb{R}u$ if the line $\{p + tu : t \in \mathbb{R}\}$ meets the interior. The illumination number $I(W)$ and the X-ray number $X(W)$ are the least numbers of directions, respectively lines through the origin, that illuminate, respectively X-ray, every boundary point. One always has $X(W) \le I(W) \le 2X(W)$ [BPR, §1]. The illumination number equals the least number $c(W)$ of smaller positive homothetic copies of $W$ that cover $W$ ([BK18, §1], citing Boltyanski, Martini and Soltan). For bodies of constant width let $X_d^w$, $I_d^w$ and $c_d^w = I_d^w$ be the largest values over all convex bodies of constant width in $\mathbb{R}^d$.

For a finite $A \subset \mathbb{S}^{d-1}$ the *covering radius* $r(A)$ is the least $r$ such that the closed spherical caps of radius $r$ centred at the points of $A$ cover $\mathbb{S}^{d-1}$. Following [BPR, §1], let $w_d$ be the least size of an origin-symmetric ($A = -A$) finite set $A \subset \mathbb{S}^{d-1}$ with
$$r(A) \le \arccos\sqrt{\tfrac{d-1}{2d}} .$$
Since $A = -A$, $\max_{a \in A}\langle u, a\rangle \ge 0$ for every unit $u$, so $\cos^2 r(A) = \min_{u}\max_{a \in A}\langle u, a\rangle^2$ and the condition reads $\cos^2 r(A) \ge (d-1)/(2d)$.

Bezdek and Kiss [BK09, Lemma 3.1] proved that $2m$ pairwise antipodal points on $\mathbb{S}^{d-1}$ with covering radius at most $\pi/2 - \arccos\sqrt{(d+1)/(2d)} = \arccos\sqrt{(d-1)/(2d)}$ give $X(W) \le m$ for every body $W$ of constant width in $\mathbb{R}^d$; in [BPR] this is Lemma 1, $X_d^w \le \tfrac12 w_d$. They constructed such sets for $4 \le d \le 6$ and asked whether this can be done with at most $2^d$ points for $7 \le d \le 15$ [BPR, §1]. Bondarenko, Prymak and Radchenko [BPR, Theorem 1] answered this with permutation-invariant constructions, proving $w_5 \le 30$, $w_6 \le 44$ and the nine bounds in the second column of Table 1. They compute covering radii through the polar polytope [BPR, Lemma 2] restricted to a Weyl chamber [BPR, Lemma 3]. Their §3 states that the computations behind their table used double-precision floating point, and that for $5 \le n \le 10$ the covering radii were also computed exactly, over $\mathbb{Q}$ or a quadratic field [BPR, §3]; so for $11 \le d \le 15$ only floating-point values are reported. (Their SageMath code is in the appendix of arXiv:2011.06398v2; we read the copy kept, commented out, in the TeX source of v3, which uses `QuadraticField(2)` for $d = 9$, `QuadraticField(5)` for $d = 10$ and `RDF` for $d \ge 11$.) For $d \ge 16$ the explicit estimate of Schramm, $I_d^w < 1 + 4d\sqrt{\pi d/3}\,\ln(13 + 16d)\,(3/2)^{d/2}$ (Schramm 1988, p. 188, as cited in [BPR, eq. (1)]; Schramm's paper was not read), is below $3 \cdot 2^{d-2}$ [BPR, §1]. For $7 \le d \le 15$ it gives values between $1513$ and $27537$, all larger than the bounds of [BPR].

**This paper.** We prove the nine bounds in the third column of Table 1 (Theorem 2). The method is that of [BPR]: bound the covering radius through the polar body on a Weyl chamber. The tools we add are standard: the classical rearrangement inequality reduces each orbit to two inequalities (Lemma 2), norms are rounded outward to rationals (Lemma 3), and the vertex list is certified by the usual adjacency argument of vertex enumeration (Lemma 4) with one step of the double-description method for degenerate vertices (Lemma 5), so no vertex-enumeration program has to be trusted. What is new is the point sets and the certificates. The certificates are exact rational in all nine dimensions. Lemma 6 records that, because every covering radius is strictly below the threshold, the antipodal pairs of $A_d$ give one fixed line set that X-rays every body of constant width.

**Strongest prior bounds and search.** On 26 December 2026 we searched arXiv, OpenAlex (including all works citing [BPR] and the later works of its first author), TheoremSearch, zbMATH Open, Zenodo, DataCite, Hexagon, GitHub and the web for the objects in words ("X-ray number", "illumination number", "constant width", "origin-symmetric spherical covering") and read the relevant hits (`PRIOR_WORK_SWEEP_2026-12-26.md` in the archive). This is not a claim of priority. We found no bound on $w_d$ below [BPR, Theorem 1] for $7 \le d \le 15$. For $X_d^w$ and $I_d^w$ we found the following smaller bounds, both of them our own earlier preprints, in which the directions depend on the body: $X_7^w \le 45$, $I_7^w \le 90$, $X_8^w \le 106$, $I_8^w \le 212$ [Pul26a], and $I_{14}^w \le 4067$, $I_{15}^w \le 5671$ [Pul26b] (which give $X_{14}^w \le 4067$, $X_{15}^w \le 5671$ through $X \le I$). Tolmachev [Tol26] bounds Borsuk numbers through sphere coverings of a different kind; its abstract states no bound on $X_d^w$, $I_d^w$ or $w_d$. Glazyrin [Gla23] gives lower bounds on $I_d^w$.

![(a) Size $|A_d|$ of the origin-symmetric coverings of Bondarenko, Prymak and Radchenko (squares, dashed) and of Theorem 2 (circles, solid), log scale; labels give $|A_d|$ for this paper. (b) For the sets of Theorem 2, the certified exact lower bound $s_{0,\mathbb{Q}} = 1/\max_{v \in V_d}\|v\|^2$ on $\cos^2 r(A_d)$ (circles) and the required value $(d-1)/(2d)$ (triangles). Exact values from `verify/certificates_d7_d15.json`, drawn by `paper/figures/make_figures.py`.](figures/fig1_covering_sizes.pdf){width=100%}

| $d$ | $w_d$: BPR | $w_d$: here | $X_d^w$: BPR | $X_d^w$: other | $X_d^w$: here | $I_d^w$: BPR | $I_d^w$: other | $I_d^w$: here |
|--:|-------------:|------:|------:|-------------:|------:|------:|-------------:|------:|
| 7 | 112 [$\mathbb{Q}$] | **98** | 56 | **45** [Pul26a] | 49 | 112 | **90** [Pul26a] | 98 |
| 8 | 240 [$\mathbb{Q}$] | **200** | 120 | 106 [Pul26a] | **100** | 240 | 212 [Pul26a] | **200** |
| 9 | 470 [$\mathbb{Q}(\sqrt2)$] | **330** | 235 | – | **165** | 470 | – | **330** |
| 10 | 692 [$\mathbb{Q}(\sqrt5)$] | **524** | 346 | – | **262** | 692 | – | **524** |
| 11 | 2024 [double] | **990** | 1012 | – | **495** | 2024 | – | **990** |
| 12 | 3832 [double] | **2094** | 1916 | – | **1047** | 3832 | – | **2094** |
| 13 | 7074 [double] | **3510** | 3537 | – | **1755** | 7074 | – | **3510** |
| 14 | 11132 [double] | **8556** | 5566 | **4067** [Pul26b] | 4278 | 11132 | **4067** [Pul26b] | 8556 |
| 15 | 16442 [double] | **14620** | 8221 | **5671** [Pul26b] | 7310 | 16442 | **5671** [Pul26b] | 14620 |

: Upper bounds for $7 \le d \le 15$. "BPR" is [BPR, Theorem 1] (arithmetic used there in brackets); $X \le w_d/2$ and $I \le w_d$ follow from [BK09, Lemma 3.1] and $I \le 2X$. "Other" lists the smallest other published bounds we found; they are body-dependent (the directions depend on $W$). Bold: smallest known bound in that column group.

## 2. Results

Throughout, $S_d$ acts on $\mathbb{R}^d$ by permuting coordinates. For $v \in \mathbb{Z}^d \setminus \{0\}$ write $v^{\downarrow}$ for $v$ with its coordinates sorted in nonincreasing order. For integer vectors $v^{(1)}, \dots, v^{(M)}$ let
$$A = \bigcup_{j=1}^{M} \Big\{ \pm \frac{\pi(v^{(j)})}{\|v^{(j)}\|} : \pi \in S_d \Big\} \subset \mathbb{S}^{d-1}, \qquad K = \operatorname{conv}(A), \qquad K^\circ = \{x : \langle x, y\rangle \le 1 \ \forall y \in K\}.$$
Let $C = \{x \in \mathbb{R}^d : x_1 \ge x_2 \ge \dots \ge x_d,\ x_1 + \dots + x_d \ge 0\}$. Fix integers $S \ge 1$ and $R_j \ge 1$ with $R_j^2 \ge S^2\|v^{(j)}\|^2$ and let
$$P_{\mathbb{Q}} = \big\{ x \in C : S\langle x, (v^{(j)})^{\downarrow}\rangle \le R_j \text{ and } S\langle x, (-v^{(j)})^{\downarrow}\rangle \le R_j \text{ for } 1 \le j \le M \big\} = \{x : A_{\mathrm H}x \le b_{\mathrm H}\},$$
a polyhedron with at most $d + 2M$ integer inequalities.

**Theorem 1.** In this setting, suppose there are rational vectors $\lambda^+, \lambda^- \ge 0$ with $A_{\mathrm H}^{\top}\lambda^+ = e_1$ and $A_{\mathrm H}^{\top}\lambda^- = -e_d$, and a nonempty finite set $V \subset P_{\mathbb{Q}}$ that satisfies the two conditions of Lemma 4 for $P = P_{\mathbb{Q}}$. Then $P_{\mathbb{Q}}$ is a polytope, $0$ is an interior point of $K$, $V$ is the vertex set of $P_{\mathbb{Q}}$, and
$$\cos^2 r(A) \ge \Big(\max_{v \in V}\|v\|^2\Big)^{-1}.$$
In particular, if $\max_{v \in V}\|v\|^2 < 2d/(d-1)$, then $r(A) < \arccos\sqrt{(d-1)/(2d)}$ and $w_d \le |A|$.

**Theorem 2** (computer-assisted). For each $d \in \{7, \dots, 15\}$ the set $A_d$ generated as above by the integer vectors of Table 2 satisfies the hypotheses of Theorem 1 with $S = 2^{14}$ and $R_j = \lceil S\|v^{(j)}\| \rceil$, with $\max_{v \in V_d}\|v\|^2 < 2d/(d-1)$. Hence $r(A_d) < \arccos\sqrt{(d-1)/(2d)}$, and

$w_7 \le 98$, $w_8 \le 200$, $w_9 \le 330$, $w_{10} \le 524$, $w_{11} \le 990$, $w_{12} \le 2094$, $w_{13} \le 3510$, $w_{14} \le 8556$, $w_{15} \le 14620$.

**Corollary 3.** For $7 \le d \le 15$ let $L_d$ be the set of $|A_d|/2$ lines through the antipodal pairs of $A_d$. For every convex body $W \subset \mathbb{R}^d$ of constant width, the lines $L_d$ X-ray $W$ and the directions $A_d$ illuminate $W$. Hence, for $d = 7, \dots, 15$,
$$X_d^w \le 49, 100, 165, 262, 495, 1047, 1755, 4278, 7310, \qquad I_d^w = c_d^w \le 98, 200, 330, 524, 990, 2094, 3510, 8556, 14620.$$

The cone generators and the vertex criterion used in Theorem 1 are Lemmas 4 and 5; the passage from coverings to bodies of constant width is Lemma 6.

| $d$ | generators [lines] | $\lvert A_d\rvert$ | $m$ | vertices | $s_{0,\mathbb{Q}} \le \cos^2 r(A_d) \le$ | $\frac{d-1}{2d}$ |
|--:|:--------------------------------------------------|-----:|---:|-----:|:--------------------------|----:|
| 7 | $(6,1^6)$ [7], $(-5,2^6)$ [7], $(-6^3,5^4)$ [35] | 98 | 13 | 76 | $0.43636848$, $0.43637296$ | $3/7$ |
| 8 | $(1,-1,0^6)$ [28], $(14^2,-1^6)$ [28], $(-9,8^7)$ [8], $(-1^4,1^4)$ [35], $(1^8)$ [1] | 200 | 16 | 139 | $0.43850911$, $0.43852899$ | $7/16$ |
| 9 | $(1,-1,0^7)$ [36], $(6^2,1^7)$ [36], $(-8,5^8)$ [9], $(-19^3,10^6)$ [84] | 330 | 16 | 168 | $0.44876794$, $0.44877302$ | $4/9$ |
| 10 | $(1,-1,0^8)$ [45], $(1^2,0^8)$ [45], $(-29^2,20^8)$ [45], $(-1^5,1^5)$ [126], $(1^{10})$ [1] | 524 | 18 | 221 | $0.45394127$, $0.45396185$ | $9/20$ |
| 11 | $(1,-1,0^9)$ [55], $(20^2,1^9)$ [55], $(-13^2,15^9)$ [55], $(-8^4,3^7)$ [330] | 990 | 18 | 416 | $0.45650105$, $0.45650143$ | $5/11$ |
| 12 | $(7,1^{11})$ [12], $(1,-1,0^{10})$ [66], $(1^3,0^9)$ [220], $(1^{12})$ [1], $(-2^2,1^{10})$ [66], $(-3^3,2^9)$ [220], $(-1^6,1^6)$ [462] | 2094 | 24 | 1237 | $0.46762997$, $0.46763772$ | $11/24$ |
| 13 | $(12,1^{12})$ [13], $(1,-1,0^{11})$ [78], $(60^3,-1^{10})$ [286], $(-9,5^{12})$ [13], $(-19^2,4^{11})$ [78], $(-29^5,30^8)$ [1287] | 3510 | 24 | 1972 | $0.46576781$, $0.46576831$ | $6/13$ |
| 14 | $(69,1^{13})$ [14], $(12^3,-1^{11})$ [364], $(1^2,-1,0^{11})$ [1092], $(-29^2,10^{12})$ [91], $(-9^4,40^{10})$ [1001], $(-1^7,1^7)$ [1716] | 8556 | 25 | 2876 | $0.46522326$, $0.46523367$ | $13/28$ |
| 15 | $(19,1^{14})$ [15], $(1^2,-1,0^{12})$ [1365], $(9^3,1^{12})$ [455], $(-3,2^{14})$ [15], $(-10^3,7^{12})$ [455], $(-6^6,5^9)$ [5005] | 14620 | 27 | 3600 | $0.47955193$, $0.47955463$ | $7/15$ |

: The generating vectors ($a^m$ means $m$ coordinates equal to $a$; the number of lines in each orbit in brackets), the number $m$ of inequalities of $P_{\mathbb{Q}}$, the number of vertices, and the certified bracket for $\cos^2 r(A_d)$. The lower end is $s_{0,\mathbb{Q}} = 1/\max_{v \in V_d}\|v\|^2$ (exact rational, Theorem 1); the upper end is $\min_v \max_{a \in A_d}\langle v/\|v\|, a\rangle^2$ over the 25 vertices $v$ of largest norm (exact, `verify/stress.py`). The lower end is rounded down and the upper end rounded up to 8 decimal places.

The bracket shows that the rational rounding of Lemma 3 loses at most $2.1 \cdot 10^{-5}$ in $\cos^2 r(A_d)$ in every dimension. As a calibration, the same programs certify the sets of [BPR] for $d = 7$ ($|A| = 112$) and $d = 8$ (the $240$ minimal vectors of $E_8$, where the outer polytope gives $s_{0,\mathbb{Q}} = 0.499977$ against the exact value $\cos^2(\pi/4) = 1/2$ [BPR, Table 1]).

| Statement | Uses | Proved in |
|---|---|---|
| Lemma 1 (chamber covers $\mathbb{R}^d$) | – | §3 |
| Lemma 2 (one inequality per orbit and sign) | – | §3 |
| Lemma 3 (outer polytope, boundedness, $0 \in \operatorname{int} K$) | Lemmas 1, 2 | §3 |
| Lemma 4 (vertex set from a closed neighbour list) | – | §3 |
| Lemma 5 (cone generators for vertices of excess 0 or 1) | – | §3 |
| Theorem 1 | Lemmas 1–4, [BPR, Lemma 2] | §3 |
| Theorem 2 | Theorem 1, Lemma 5, certificates checked by the programs in §4 | §3, §4 |
| Lemma 6 (one fixed line set for all bodies of constant width) | [BK09, Lemmas 2.2, 2.4 and §3] | §3 |
| Corollary 3 | Theorem 2, Lemma 6, [BK18, §1] | §3 |

: Proof map: which statement uses which, and where it is proved.

## 3. Proofs

**Lemma 1.** Let $\mathcal{T}$ be the group generated by $S_d$ and $-I$. Then $\bigcup_{T \in \mathcal{T}} T(C) = \mathbb{R}^d$, and every $T \in \mathcal{T}$ maps $A$, $K$ and $K^\circ$ onto themselves and preserves the Euclidean norm.

*Proof.* Given $y$, choose $\varepsilon \in \{\pm1\}$ with $\sum_i \varepsilon y_i \ge 0$ and a permutation $\pi$ that sorts $\varepsilon y$ into nonincreasing order. Then $x = \pi(\varepsilon y) \in C$ and $y = (\varepsilon\pi^{-1})(x)$. $A$ is invariant under $S_d$ and $-I$ by construction; each $T$ is orthogonal, so $T(K) = K$, $T(K^\circ) = K^\circ$ and $\|Tx\| = \|x\|$. $\square$

**Lemma 2.** For $x$ with $x_1 \ge \dots \ge x_d$ and any $w \in \mathbb{R}^d$, $\max_{\pi \in S_d}\langle x, \pi(w)\rangle = \langle x, w^{\downarrow}\rangle$. Consequently, $x \in C$ lies in $K^\circ$ if and only if $\langle x, (v^{(j)})^{\downarrow}\rangle \le \|v^{(j)}\|$ and $\langle x, (-v^{(j)})^{\downarrow}\rangle \le \|v^{(j)}\|$ for all $j$.

*Proof.* Let $u = \pi(w)$ attain the maximum. If $u_p < u_q$ for some $p < q$, swapping $u_p$ and $u_q$ changes the inner product by $(x_p - x_q)(u_q - u_p) \ge 0$. Removing all inversions in this way reaches $w^{\downarrow}$ without decreasing the inner product, so $\langle x, w^{\downarrow}\rangle$ is the maximum. For the second statement, $x \in K^\circ$ if and only if $\langle x, a\rangle \le 1$ for all $a \in A$, and the points of $A$ are $\pm\pi(v^{(j)})/\|v^{(j)}\|$. $\square$

**Lemma 3.** $C \cap K^\circ \subseteq P_{\mathbb{Q}}$. If, moreover, $\lambda^\pm \ge 0$ satisfy $A_{\mathrm H}^{\top}\lambda^+ = e_1$ and $A_{\mathrm H}^{\top}\lambda^- = -e_d$, then $P_{\mathbb{Q}}$ is a nonempty polytope, $K^\circ$ is bounded and $0$ is an interior point of $K$.

*Proof.* $R_j^2 \ge S^2\|v^{(j)}\|^2$ with $R_j, S > 0$ gives $S\|v^{(j)}\| \le R_j$, so the inclusion follows from Lemma 2. $0 \in P_{\mathbb{Q}}$ because $R_j \ge 1$. For $x \in P_{\mathbb{Q}}$, $x_1 = (\lambda^+)^{\top}A_{\mathrm H}x \le (\lambda^+)^{\top}b_{\mathrm H}$ and $-x_d = (\lambda^-)^{\top}A_{\mathrm H}x \le (\lambda^-)^{\top}b_{\mathrm H}$; since $x_1 \ge x_k \ge x_d$, every coordinate is bounded, so $P_{\mathbb{Q}}$ is a polytope. By Lemma 1, every $x \in K^\circ$ equals $T(y)$ with $y = T^{-1}x \in C \cap K^\circ \subseteq P_{\mathbb{Q}}$, so $K^\circ$ is bounded. If $0$ were not an interior point of the compact convex set $K$, a separating hyperplane would give $u \ne 0$ with $\langle u, y\rangle \le 0$ for all $y \in K$; then $tu \in K^\circ$ for all $t > 0$, a contradiction. $\square$

*Remark.* Lemmas 1–3 extend to Young subgroups $S_{d_1} \times \dots \times S_{d_r}$ with blockwise sorting, but then two Farkas vectors no longer suffice for boundedness: for $d = 4$, $G = S_2 \times S_2$, $v^{(1)} = (1,0,0,0)$, $v^{(2)} = (0,0,1,-1)$, $S = 1$, $R = (1, 2)$, both identities hold while $t(0,0,1,1) \in P_{\mathbb{Q}}$ for all $t \ge 0$ (checked in `verify/verify_cleanroom.py`). We use only $G = S_d$.

**Lemma 4.** Let $P = \{x : a_i^{\top}x \le b_i,\ i = 1, \dots, m\}$ be a polytope. For $v \in P$ let $I(v) = \{i : a_i^{\top}v = b_i\}$ and $K_v = \{u : a_i^{\top}u \le 0 \ \forall i \in I(v)\}$. Let $V \subseteq P$ be nonempty and finite, and suppose that for every $v \in V$: (1) the rows $a_i$, $i \in I(v)$, have rank $d$; (2) there is a finite set $R_v \subset K_v$ whose nonnegative combinations are all of $K_v$, such that for each $u \in R_v$ the number $t^*(v,u) = \min\{(b_j - a_j^{\top}v)/(a_j^{\top}u) : j \notin I(v),\ a_j^{\top}u > 0\}$ exists, is positive, and $v + t^*(v,u)u \in V$. Then $V$ is the set of vertices of $P$.

*Proof.* If $v \in V$ and $v = \frac12(y + z)$ with $y, z \in P$, then $a_i^{\top}y = a_i^{\top}z = b_i$ for $i \in I(v)$, and (1) gives $y = z = v$; so every point of $V$ is a vertex. Suppose a vertex $w \notin V$. Its active rows have rank $d$, so with $c = \sum_{i \in I(w)} a_i$ we get $c^{\top}x \le c^{\top}w$ on $P$ with equality only at $x = w$. Take $v_0 \in V$ maximizing $c^{\top}v$ over $V$; then $c^{\top}(w - v_0) > 0$, and $w - v_0 \in K_{v_0}$ because $a_i^{\top}(w - v_0) = a_i^{\top}w - b_i \le 0$ for $i \in I(v_0)$. Writing $w - v_0$ as a nonnegative combination of $R_{v_0}$, some $u \in R_{v_0}$ has $c^{\top}u > 0$, and $v_1 = v_0 + t^*(v_0, u)u \in V$ has $c^{\top}v_1 > c^{\top}v_0$, a contradiction. $\square$

**Lemma 5.** Let $K = \{u : Bu \le 0,\ c^{\top}u \le 0\}$ with $B \in \mathbb{Z}^{d \times d}$ invertible and $c \in \mathbb{Z}^d$ (take $c = 0$ for a vertex with exactly $d$ active rows). Let $u^{(k)}$ be the columns of $-B^{-1}$ and $s_k = c^{\top}u^{(k)}$. Then the nonnegative combinations of
$$R = \{u^{(k)} : s_k \le 0\} \cup \{(-s_n)u^{(p)} + s_p u^{(n)} : s_p > 0 > s_n\}$$
are exactly $K$.

*Proof.* Each element of $R$ lies in $K$: $Bu^{(k)} = -e_k \le 0$, and the mixed vectors have $B$-image $\le 0$ and $c^{\top}$-value $(-s_n)s_p + s_p s_n = 0$. Conversely let $u \in K$ and $\alpha = -Bu \ge 0$, so $u = \sum_k \alpha_k u^{(k)}$ and $c^{\top}u = P_+ - N_- \le 0$ with $P_+ = \sum_{s_p > 0}\alpha_p s_p$ and $N_- = \sum_{s_n < 0}\alpha_n(-s_n)$. If $P_+ = 0$, then $\alpha_p = 0$ whenever $s_p > 0$ and $u$ is a combination of the first kind. Otherwise $N_- \ge P_+ > 0$ and
$$u = \sum_{s_z = 0}\alpha_z u^{(z)} + \Big(1 - \frac{P_+}{N_-}\Big)\sum_{s_n < 0}\alpha_n u^{(n)} + \frac{1}{N_-}\sum_{s_p > 0}\sum_{s_n < 0}\alpha_p\alpha_n\big((-s_n)u^{(p)} + s_p u^{(n)}\big),$$
as one checks coefficient by coefficient; all coefficients are nonnegative. $\square$

*Proof of Theorem 1.* By Lemma 3, $P_{\mathbb{Q}}$ is a polytope, $K^\circ$ is bounded and $0 \in \operatorname{int} K$; by Lemma 4, $V$ is the vertex set of $P_{\mathbb{Q}}$. The squared norm is convex, so its maximum over $P_{\mathbb{Q}}$ is attained at a vertex. By Lemma 1 and Lemma 3,
$$\max_{x \in K^\circ}\|x\|^2 = \max_{x \in C \cap K^\circ}\|x\|^2 \le \max_{x \in P_{\mathbb{Q}}}\|x\|^2 = \max_{v \in V}\|v\|^2 .$$
Since $0 \in \operatorname{int} K$, [BPR, Lemma 2] gives $\cos r(A) = (\max\{\|x\| : x \in \operatorname{ext} K^\circ\})^{-1} = (\max_{x \in K^\circ}\|x\|)^{-1}$, which proves the inequality. If $\max_{v}\|v\|^2 < 2d/(d-1)$, then $\cos^2 r(A) > (d-1)/(2d)$, so $r(A) < \arccos\sqrt{(d-1)/(2d)}$; as $A = -A$, $w_d \le |A|$. $\square$

*Proof of Theorem 2.* The file `verify/certificates_d7_d15.json` contains, for each $d$, the generators, $S = 2^{14}$, the rational vectors $\lambda^\pm$ and the vertex list $V_d$ with common denominators. The programs of §4 check, in exact integer and rational arithmetic: that the generators lie in distinct $\pm S_d$-orbits whose sizes add up to $|A_d|$ (and, by listing all $30{,}922$ points, that $A_d$ is antipodal and permutation invariant); that $R_j = \lceil S\|v^{(j)}\| \rceil$; the identities $A_{\mathrm H}^{\top}\lambda^+ = e_1$, $A_{\mathrm H}^{\top}\lambda^- = -e_d$ with $\lambda^\pm \ge 0$; for each $v \in V_d$, feasibility, active rank $d$, the cone generators of Lemma 5 (every vertex has $d$ or $d+1$ active rows) and that every step $v + t^*u$ of Lemma 4 lands in $V_d$; and $\max_{v \in V_d}\|v\|^2 < 2d/(d-1)$. Theorem 1 then gives the claim. $\square$

**Lemma 6.** Let $d \ge 3$ and let $A \subset \mathbb{S}^{d-1}$ be finite with $A = -A$ and $r(A) < \arccos\sqrt{(d-1)/(2d)}$. Then for every convex body $W \subset \mathbb{R}^d$ of constant width, the $|A|/2$ lines $\mathbb{R}a$, $a \in A$, X-ray $W$, and the directions in $A$ illuminate $W$.

*Proof.* Put $\rho = \arccos\sqrt{(d+1)/(2d)}$. Since $\sin^2\rho = (d-1)/(2d)$, we have $\arccos\sqrt{(d-1)/(2d)} = \pi/2 - \rho$, so $r(A) + \rho < \pi/2$. Bezdek and Kiss show that the outer unit normals of $W$ at a boundary point make pairwise angles at most $\pi/3$ [BK09, §3] (see also the summary in [BPR, §1]), and their Lemma 3.1 is derived from their Lemma 2.4 with $r = \rho$, the circumradius of a regular spherical simplex of edge $\pi/3$, i.e. the Gauss image $\nu(F)$ of every face $F$ of $W$ lies in a closed spherical cap $B(f, \rho)$ (this step uses the spherical Jung theorem, which [BK09] cite in §2, to Dekster [Dek95], for the analogous step for almost smooth bodies). Let $b$ be a boundary point of $W$ and $F$ a face of smallest dimension containing $b$, with $\nu(F) \subseteq B(f, \rho)$. Choose $a \in A$ with angle $\angle(f, a) \le r(A)$. For every $n \in \nu(F)$, $\angle(n, a) \le \rho + r(A) < \pi/2$, so $\langle n, a\rangle > 0$ and $n$ is not in the hyperplane $a^{\perp}$. Thus $a^{\perp} \cap \nu(F) = \emptyset$, and by [BK09, Lemma 2.2] (due to Bezdek and Zamfirescu) $b$ is X-rayed along $\mathbb{R}a$. Interior points are X-rayed by every line. For illumination, the line $b + \mathbb{R}a$ meets the interior at some $b + ta$ with $t \ne 0$, so $b$ is illuminated by $a$ (if $t > 0$) or by $-a \in A$ (if $t < 0$). $\square$

In the proof of [BK09, Lemma 2.4] the equality case $r + R = \pi/2$ is handled by moving the line set to avoid finitely many positions, which depend on the body; the strict inequality in Lemma 6 avoids this, so the same lines serve every body.

*Proof of Corollary 3.* By Theorem 2, $A_d = -A_d$ and $r(A_d) < \arccos\sqrt{(d-1)/(2d)}$; apply Lemma 6. This gives $X(W) \le |A_d|/2$ and $I(W) \le |A_d|$ for every $W$, and $c(W) = I(W)$ [BK18, §1]. The numbers are $|A_d|$ from Table 2. $\square$

## 4. Verification

All runs are from a fresh unzip of the archive on an Apple M5 Max (macOS, Python 3.15.3, `lrs` 7.3 with GMP, Normaliz 3.11.1), single thread. Commands, from `verify/`:

```
python3 verifier_exact.py --stress
python3 verifier_exact.py --base
python3 verifier_independent.py
python3 verify_cleanroom.py
python3 stress.py
```

- `verifier_exact.py` (Python standard library only, `int` and `Fraction`): all checks listed in the proof of Theorem 2, computing the tangent-cone generators itself (Lemma 5 for the vertices that occur, a double-description step otherwise); 10,705 vertices and 144,770 directed edges; rejects 8 corrupted inputs, among them a dropped vertex, a weakened norm ceiling, a corrupted or negative Farkas multiplier, a duplicated orbit, and a valid certificate for the cross-polytope (which must fail only the threshold test), and refuses `python3 -O`. `--base` certifies the two sets of [BPR] for $d = 7, 8$.
- `verifier_independent.py`: rebuilds the inequalities from the generators alone and enumerates the vertices of $P_{\mathbb{Q}}$ with `lrs` and with `normaliz -B` (both exact); asserts that both lists equal the certificate's vertex list and checks the threshold.
- `verify_cleanroom.py`: written separately, sharing no code with the first verifier; fraction-free integer (Bareiss) elimination, Lemma 5's generators, symmetry, minimum degree and connectivity of the 1-skeleton, explicit enumeration of all 30,922 points of $A_7, \dots, A_{15}$, `lrs` comparison, and direct evaluation of $\langle x, a\rangle$ over all points at the worst vertex and at 25 unsorted probes per dimension (no use of Lemma 2); the example of the Remark; 10 corrupted inputs rejected.
- `stress.py`: the upper end of the bracket in Table 2 (exact), $5000$ or $2000$ random directions per dimension (floating point, a sanity check only), orbit counts by a second formula, the threshold identity, a check that each of the 46 orbits is needed (dropping any one makes the outer polytope fail the threshold), 4 corrupted inputs rejected, and the `-O` refusal of all six scripts.
- `build_certificates.py` (optional; needs NumPy, SciPy, `lrs`, `normaliz`) regenerated both certificate files byte for byte (SHA-256 `b329951e21838928600aebcdd09bc93cf74bef552f47a58e3ecbf163dd0543ad` and `609422033ed144de0c4dbc3202d8cf5808a436e49c576625d7c85c1dc475b725`).

Runtime: under 2 minutes per replay line and under 5 minutes in total on Apple Silicon (Python 3.15, single thread; observed about 1 s for the lrs/normaliz check, 13 s for the second verifier, 24 s for the first verifier with its mutation tests and 37 s for the stress file, varying with machine load; exact times are the `real` lines of the replay logs in `logs/`).

The programs check every finite statement of Theorem 2 in exact arithmetic. They do not check the prose proofs of Lemmas 1–6, Theorem 1 or Corollary 3, nor the cited results [BPR, Lemma 2], [BK09, Lemmas 2.2, 2.4, §3] and [BK18, §1].

## 5. Scope and limits

- Only $7 \le d \le 15$ is treated; $d \le 6$ and $d \ge 16$ are not improved. The bounds are upper bounds; we make no optimality claim, and Figure 1(b) and Table 2 show that our sets have some slack.
- For $d = 7$ (both $X$ and $I$) and $d = 14, 15$ (both), smaller bounds are known when the directions may depend on the body ([Pul26a], [Pul26b], our own earlier preprints). In these dimensions our improvement is in $w_d$ and in line sets that work for all bodies at once.
- The proofs of Lemmas 1–6, Theorem 1 and Corollary 3 are on paper, checked by AI referees, not peer reviewed. Lemma 6 and Corollary 3 rely on the facts from [BK09] stated in the proof of Lemma 6; the spherical Jung theorem [Dek95] and the Bezdek–Zamfirescu lemma are used as cited in [BK09], and the equality $I = c$ as stated in [BK18, §1]; these original sources were not read. Schramm (1988) was read only as cited in [BPR].
- The statement about the arithmetic of [BPR] for $d \ge 11$ is taken from their text and code; their results are not in doubt here.

## 6. AI disclosure

Text and code were produced with substantial help from AI systems; the author directed the work.

## References

- [BK09] K. Bezdek and Gy. Kiss, *On the X-ray number of almost smooth convex bodies and of convex bodies of constant width*, Canad. Math. Bull. 52(3) (2009), 342–348. doi:10.4153/CMB-2009-037-0; arXiv:0903.4830v1 (read; lemma numbers cited from this version).
- [BK18] K. Bezdek and M. A. Khan, *The geometry of homothetic covering and illumination*, in: Discrete Geometry and Symmetry, Springer Proc. Math. Stat. 234 (2018), 1–30. doi:10.1007/978-3-319-78434-2_1; arXiv:1602.06040v2 (§1 read).
- [BPR] A. Bondarenko, A. Prymak and D. Radchenko, *Spherical coverings and X-raying convex bodies of constant width*, Canad. Math. Bull. 65(4) (2022), 860–866. doi:10.4153/S0008439521001016; arXiv:2011.06398v3 (read; Theorem 1, Lemmas 1–3, eq. (1), §3 and Table 1 cited from v3).
- [Dek95] B. V. Dekster, *The Jung theorem for spherical and hyperbolic spaces*, Acta Math. Hungar. 67(4) (1995), 315–331. doi:10.1007/BF01874495 (not read; cited as listed in [BK09]).
- [Gla23] A. Glazyrin, *Note on illuminating constant width bodies*, arXiv:2305.04485 (abstract read).
- [Pul26a] A. R. Pullagurla, *Constant-width bodies in dimensions 7 and 8 are X-rayed by 45 and 106 lines and illuminated by 90 and 212 directions (computer-assisted)*, Zenodo preprint (2026). doi:10.5281/zenodo.25544766.
- [Pul26b] A. R. Pullagurla, *Explicit upper bounds for Borsuk numbers: $b(6) \le 28$, $b(11) \le 551$, $b(12) \le 1105$, $b(13) \le 2137$, and $b(n)$ for $14 \le n \le 24$*, Zenodo preprint, version 2 (2026). doi:10.5281/zenodo.24877819.
- [Sch88] O. Schramm, *Illuminating sets of constant width*, Mathematika 35(2) (1988), 180–189. doi:10.1112/S0025579300015175 (not read; cited as in [BPR]).
- [Tol26] A. Tolmachev, *Novel upper bounds for Borsuk numbers from contact points and spherical partitions*, arXiv:2611.16775v1 (abstract read).
