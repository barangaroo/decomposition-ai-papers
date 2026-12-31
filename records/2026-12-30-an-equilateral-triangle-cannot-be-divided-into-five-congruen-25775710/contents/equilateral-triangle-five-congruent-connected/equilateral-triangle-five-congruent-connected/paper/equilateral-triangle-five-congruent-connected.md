---
title: "An equilateral triangle cannot be divided into five congruent connected open sets (computer-assisted)"
subtitle: "No closed equilateral triangle is the union of the closures of five pairwise disjoint, congruent, connected open sets"
author: "Aditya Reddy Pullagurla (decomposition.ai)"
date: "30 December 2026 · Preprint, not peer reviewed"
geometry: margin=2.3cm
fontsize: 10pt
header-includes:
  - \usepackage{amssymb}
  - \usepackage{xurl}
abstract: |
  We prove that a closed equilateral triangle is not the union of the closures of five pairwise disjoint, congruent, connected open subsets of the plane. Congruences of both orientations are allowed, and no regularity, polygonality or area condition is imposed on the boundaries. This answers Problem 2 of M. A. Patrakeev (Amer. Math. Monthly 124 (2017), p. 547) in the negative for connected open pieces. Patrakeev's own five-piece example has pieces whose interiors are disconnected. Pieces that are connected only through point contacts (closed connected pieces with disconnected interiors) are not covered by our theorem, and neither is Patrakeev's Problem 3. The proof has three parts. A topological argument about the pieces at the three corners reduces every hypothetical dissection to four families of placements of three corner pieces, with the other two pieces placed arbitrarily. A limiting measure on the prototype, dominated by area, gives bounds on centroids and a displacement bound for any two pieces related by a translation or rotation; the latter uses a translation case of Franks's disk chain lemma, which we prove directly. Finally, each family is excluded over its whole continuous parameter space by finite certificates: trees of polytope subdivisions in the translation parameters and of interval subdivisions in the angles, whose leaves carry strict local contradictions. At fixed angles every test is affine in the parameters, so it suffices to check the vertices of each cell, with a uniform remainder for the angular error; near configurations of five triangle symmetries a rescaling argument replaces the absolute error bound. Each certificate is checked by two independently written programs in exact integer arithmetic. The proof is computer-assisted and has not been peer reviewed.
---

# 1. Introduction and prior work

Let $T$ be a closed equilateral triangle in the Euclidean plane. Patrakeev's construction first appeared in a note in *Kvantik* [Kv16]. In [Pa17, p. 547] Patrakeev gives a dissection of $T$ into five congruent open sets (pairwise disjoint congruent open sets whose closures have union exactly $T$), in which the pieces are disconnected, and asks, as the second of three open questions (Problem 2), whether there is such a dissection with connected open sets. A reconstruction of the coordinates of his example is part of the polygon-dissection atlas [At26b]; in it one closed piece has two components, and the interior of a piece has six. The atlas lists the connected question among its open problems [At26a].

We answer Problem 2 negatively.

**Theorem 1.** *Let $T$ be a closed equilateral triangle of positive side length. There is no nonempty connected open set $D\subset\mathbb R^2$ together with five isometries $f_0,\dots,f_4$ of the plane such that*
$$f_iD\cap f_jD=\varnothing\quad(i\neq j),\qquad T=\bigcup_{i=0}^{4}f_i\overline D .$$

The isometries may preserve or reverse orientation independently. Nothing is assumed about $\partial D$: it may be fractal, of positive area, or meet $T$ in any way. Section 2 records two equivalent formulations and the closed-piece consequence (Corollary 2).

**What is not covered.** A closed connected set can consist of regions joined at single points; its interior is then disconnected. Theorem 1 does not decide whether $T$ is the union of five congruent closed connected sets with pairwise disjoint interiors when those interiors may be disconnected. It also does not address Patrakeev's Problem 3, which asks for a partition of $T$ into five congruent subsets.

**Related work.** Table 1 places the result among the statements we know. The manuscript of yingqi-z20 on seven congruent pieces of the triangle [YZ26a] uses endpoint sums, projected determinants and a derivative method; it concerns seven pieces and is listed because it uses related tools. Our corner argument (Section 4) adapts the ray-marking argument of [YZ26b] from polygons to arbitrary open sets; [YZ26b] in turn credits the corner-marking idea to dtq1997's analysis of corner owners in the polygon-dissection repository. The displacement bound (Section 7) rests on the disk chain lemma, which Bonino [Bo, Proposition 1.9, p. 7] attributes to Franks; we prove the translation case needed here directly (Lemma 13).

**Search.** On 29 and 30 December 2026 we searched arXiv, OpenAlex (including the works citing [Pa17]), Crossref, zbMATH, Zenodo, DataCite, Hexagon, GitHub (including pull requests, issues and forks) and the web for the queries "Patrakeev triangle dissection", "five congruent connected open sets", "equilateral triangle five congruent pieces", "equilateral triangle five congruent parts" and "monohedral tiling equilateral triangle", and read the matching records. On 30 December we also read the latest versions of the two repositories cited as [At26a] and [YZ26a] (commits 3a07868ab314 and ac8c6c5121e1; the specific files we cite are given at the commits listed in the references); the atlas still lists the connected question as open, and the later commit of the second repository does not treat the five-piece triangle. We found no proof or disproof of the connected version of Problem 2. This is a statement about our search, not a claim of priority.

![Schematic. The parent triangle $T=ABC$ with centre $O$ and the three corner placements in the four families of Proposition 9. The shaded prototype $Q$ holds $A$ with a full $60^\circ$ tip. In G and E the same tip of $Q$ is placed at all three corners; in H and I a point $Y\neq A$ of $Q$ is sent to $C$ by a third motion $f_2$ of unrestricted angle and parity. The dash-dotted lines show the regions to which mirror separations confine $Q$ (the kite $V$ in E, the half-triangle $2x+y\le 1$ in H). The two remaining placements are arbitrary and not drawn. The shape of $Q$ is invented for illustration; it is not part of any dissection, and the third holder in H and I is drawn only to show which point goes to $C$. Drawn by `paper/figures/fig1.py`.](figures/fig1.pdf){width=16cm}

| Source | Setting | Statement |
|---|---|---|
| Patrakeev [Pa17], coordinates in [At26b] | five congruent open sets, closures cover $T$, pieces may be disconnected | exists (example; a closed piece has 2 components, an interior has 6) |
| Patrakeev [Pa17], Problem 2; listed open in [At26a] | same, pieces connected | open question |
| yingqi-z20 [YZ26a] (unrefereed manuscript) | seven congruent pieces of the triangle | methods: endpoint sums, projected determinants, derivative method; a different number of pieces |
| This paper, Theorem 1 | five congruent connected open sets, arbitrary boundaries, both orientations | impossible (computer-assisted) |
| This paper, Corollary 2 | five congruent closed sets with connected, pairwise disjoint interiors (e.g. simple polygons) | impossible |
| Not covered | five congruent closed connected sets whose interiors may be disconnected; Patrakeev's Problem 3 | not decided here |

: The result among known statements on dissecting an equilateral triangle into congruent pieces.

**Plan.** Section 2 states the results. Section 3 gives an overview and the proof map (Table 2). Sections 4–5 contain the corner reduction and the limiting measure. Section 6 describes the point-exclusion tests and Section 7 proves the displacement bounds. Section 8 describes the continuous covering method. Section 9 treats configurations near five triangle symmetries. Section 10 assembles the proof. Sections 11–12 describe verification and limits. Appendices A–F contain the family-specific rules, error estimates and a worked example.

# 2. Results

**Corollary 2 (closed pieces).** *No closed equilateral triangle is the union of five congruent closed sets whose interiors are connected and pairwise disjoint. In particular it is not the union of five congruent closed regions bounded by simple polygons with disjoint interiors.*

*Proof.* Suppose $T=\bigcup_iP_i$ with $P_i=f_iP$ closed and $\operatorname{int}P_i$ connected and pairwise disjoint. A finite union of closed sets with empty interior has empty interior, so $\operatorname{int}P\neq\varnothing$. The set $T\smallsetminus\bigcup_i\operatorname{int}P_i$ is contained in $\bigcup_i\partial P_i$, a finite union of closed nowhere dense sets, so it has empty interior; hence $\bigcup_i\operatorname{int}P_i$ is dense in $T$ (which is the closure of its interior), and $\bigcup_i\overline{\operatorname{int}P_i}=T$ since closure commutes with finite unions and each $\overline{\operatorname{int}P_i}\subseteq P_i\subseteq T$. Thus $D=\operatorname{int}P$ contradicts Theorem 1. $\square$

**Remark 3 (equivalent formulations).** (a) If the five open pieces are only assumed congruent by distance-preserving bijections between them, each bijection extends to a plane isometry: choose three noncollinear points of a piece; the plane isometry taking them to their images agrees with the bijection everywhere, because distances to three noncollinear points determine a point. (b) Open sets relative to $T$ give the same problem. If $V$ is connected and relatively open in $T$, then $V\cap\operatorname{int}T$ is dense in $V$ and connected: each $p\in V$ has a disk neighbourhood $N$ with $N\cap T\subseteq V$, and $N\cap\operatorname{int}T$ is nonempty and convex; its component in $V\cap\operatorname{int}T$ does not depend on $N$ (pass to a smaller disk), is locally constant in $p$, hence constant.

The remaining labelled statements of the paper are lemmas in the proof of Theorem 1. Five of them are **computational results**: their proofs consist of a finite certificate checked by computer under the rules proved in the text (Computational results 21–25 below; the verification is described in Section 11).

# 3. Overview and proof map

Suppose a dissection exists. Rescale $T$ to side one and write $Q=\overline D$, $U=\operatorname{int}Q$.

1. **Corners (Section 4).** Some vertex of $T$ lies in only one closed piece, which gives $Q$ a *full tip*: a point at which $Q$ fills a $60^\circ$ sector. A supporting-line argument, the Jordan curve theorem and a measure argument show that one can choose a holder at each vertex so that two of them place the same point of $Q$ and differ by a symmetry of $T$. Normalising, the three corner placements belong to one of four families, G, E, H, I (Figure 1, Proposition 9). The other two placements are unrestricted.
2. **Measure (Section 5).** Averages over finite grids give a measure $\mu$ on $Q$, dominated by area, whose five images sum to area on $T$. Its centroid $m$ gives five centres $c_i=f_i(m)$ with $\sum_ic_i=5O$ and explicit bounds.
3. **Displacements (Section 7).** If two pieces differ by a translation or rotation, they cannot be too close to each other (Theorem 14, "F1"); in the cyclic family a further obstruction "F2" excludes certain relative rotations (Lemma 16).
4. **Point tests (Section 6).** A point $x\in T$ belongs to $f_iQ$ only if $f_jf_i^{-1}x\in T$ for all $j$. If at some interior point only one closed piece remains possible, that piece contains a neighbourhood there; this gives recursive contradictions with disjointness.
5. **Continuous cover (Section 8).** For fixed angles, every test is a strict affine inequality in the translation parameters and in a free test point. A contradiction checked at the vertices of a polytope of parameters, with different test points at different vertices, holds on the whole polytope by interpolation. Angular intervals are handled by a uniform second-order remainder.
6. **Small turns (Section 9).** Near configurations in which five placements are distinct symmetries of $T$, absolute error bounds are too weak; dividing all shifts and turns by their total size gives a compact simplex on which the tests close.

| Statement | Content | Used in | Proved in |
|---|---|---|---|
| Lemma 4 | regularisation $U=\operatorname{int}Q$ | everything | §4 |
| Lemma 5 | diameter $<1$; unique holder; full tip | L6, L8, P9, CR21–22 | §4 |
| Lemma 6 | at most two tips used at corners | P9 | §4 |
| Lemma 7 | limiting measure $\mu$; effective lengths | L8, L10, T14, L15, CR23–25 | §5 |
| Lemma 8 | exclusion of opposite half-sector markings | P9 | §5 |
| Proposition 9 | four placement families G, E, H, I | Theorem 1 | §5 |
| Lemma 10 | centroid and variance bounds | CR24, CR25 | §5 |
| Lemma 11 | complementary unions | L12, L16, L17 | §6 |
| Lemma 12 | point-exclusion rules | CR21–25 | §6 |
| Lemma 13 | chain lemma for translations | T14 | §7 |
| Theorem 14 (F1) | displacement bound | L15, CR24–25 | §7 |
| Lemma 15 | repeated motions; interval bound; tests D, Y, G | L12, CR24–25 | §7 |
| Lemma 16 (F2) | rotations of the last pair in G | CR24 | App. B |
| Lemma 17 | reflection, glide and moment tests in G | CR24 | App. B |
| Lemma 18 | angular boxes and uniform remainder | CR24–25 | §8 |
| Lemma 19 | vertex interpolation | CR21–25 | §8 |
| Lemma 20 | exact polytope clipping | CR21–25 | §8 |
| Comp. results 21, 22 | near five triangle symmetries | CR25 (rule `L`) | §9, App. D |
| Comp. result 23 | family E impossible | Theorem 1 | App. C |
| Comp. result 24 | families G and H impossible | Theorem 1 | §10, App. B |
| Comp. result 25 | family I impossible | Theorem 1 | §10, App. E |

: Proof map: which statement feeds which. "L", "P", "T" and "CR" abbreviate Lemma, Proposition, Theorem and Computational result.

**Notation.** $T=ABC$ has side one and centre $O$; $V_0=A$, $V_1=B$, $V_2=C$. Points are written $A+x(B-A)+y(C-A)$; the barycentric coordinates are $\lambda=(\lambda_0,\lambda_1,\lambda_2)=(1-x-y,x,y)$, and $|(x,y)|^2=x^2+xy+y^2$. $R$ is the rotation of $T$ with $A\mapsto B\mapsto C\mapsto A$, $S$ the reflection exchanging $B,C$, and $F=RS$ the reflection exchanging $A,B$. Maps compose from right to left. We write $H_{ji}=f_jf_i^{-1}$ for the relative motions, $L_i$ for the linear part of $f_i$, and use the same letter for a symmetry and its linear part when acting on vectors.

# 4. The corners

**Lemma 4 (regularisation).** *$U=\operatorname{int}Q$ is connected, $\overline U=Q$, and $f_iU\cap f_jQ=\varnothing$ for $i\neq j$.*

*Proof.* $D\subseteq U\subseteq\overline D$ and $D$ is connected and dense in $U$, so $U$ is connected and $\overline U=Q$. If a point of $f_iU$ lay in $f_jQ$, a small disk around it inside $f_iU\subseteq f_iQ$ would meet the dense subset $f_jD$ of $f_jQ$; this disk lies in $f_iQ$, in which $f_iD$ is dense, and $f_iD$ is open, so $f_iD$ meets $f_jD$, a contradiction. $\square$

From now on the five open pieces are $f_iU$. The convex hull of $Q$ is $H$.

**Lemma 5 (diameter and full tip).** *The diameter of $Q$ is less than one. Consequently no closed piece contains two vertices of $T$, some vertex of $T$ lies in exactly one closed piece, and $Q$ has a* full tip: *a point $X\in Q$ such that $Q$ lies in a closed $60^\circ$ sector with apex $X$ and contains the intersection of that sector with a small disk about $X$.*

*Proof.* The only pairs of points of $T$ at distance one are pairs of distinct vertices, by strict convexity of the squared distance in each argument. Suppose $\operatorname{diam}Q=1$. A relative motion between two placements maps a unit pair to a unit pair and the occupied side of its line to the occupied side (the piece has interior), hence maps the third vertex to the third vertex. Taking one placement as prototype, the five maps form a set $M$ of five of the six symmetries of $T$. For every nonidentity symmetry $g$ the sets $M$ and $Mg$ meet, so $g=f_i^{-1}f_j$ with $i\neq j$ and $U\cap gQ=\varnothing$ (Lemma 4). Applied to the relative motions from the missing sixth symmetry, the nonempty open set it carries misses all five closed pieces, contradicting coverage. Hence $\operatorname{diam}Q<1$, and no piece holds two vertices. Five pieces and three vertices, each held at least once: if every vertex had two holders, six would be needed. A singly held vertex is, near the vertex, filled by its holder (the others are compact and miss it); pulling back gives the full tip. $\square$

Call a point of $Q$ *sharp* if it is the preimage of a parent vertex under some placement; then the directions from it into $H$ lie in a sector of aperture at most $60^\circ$.

**Lemma 6 (at most two tips).** *At most three points of $Q$ are sharp. The corner placements do not use three distinct sharp points.*

*Proof.* At a sharp point the outward unit normals of supporting lines of $H$ form an arc of length at least $120^\circ$. Interiors of these arcs at distinct points are disjoint, since a normal in the interior of the arc has a unique maximiser on $H$. Hence there are at most three sharp points, and if there are three, each arc has length exactly $120^\circ$, the three points span a triangle with all angles at most $60^\circ$, hence equilateral, and $H$ is that triangle.

No two placements have identical convex hulls: a full tip of one is an extreme point of its hull, every extreme point of the hull of a compact planar set belongs to the set, and the tip fills a relative neighbourhood inside the hull, which the other piece (with dense interior) cannot share. Since congruent convex sets with interior have equal area, no hull of a placement contains another. Hence every other piece has an interior point outside a given closed hull.

Suppose the three corners use three distinct sharp points, so $H$ is an equilateral triangle of side $\operatorname{diam}Q$. A copy holding a parent vertex has its hull homothetic at that vertex, so all three vertex holders are unique and all three tips are full. Each side of $H$ is placed on a side of $T$ at least once. In that placement join the endpoints of the side by a simple polygonal arc lying otherwise in the open piece; this is possible by the full tips, polygonal connectedness of connected open sets, and erasing loops. Arc and side bound a Jordan region inside the hull. No other open piece meets this region: it has a point outside the hull and cannot cross the arc or the side. Near every interior point of the side the region contains a relative half-disk (the rest of the Jordan curve is away from the point and the curve lies in $T$), and coverage gives this half-disk to the piece. Pulling back, $Q$ contains a relative neighbourhood of all of $\partial H$, and by the same connectedness argument no other open piece enters the hull in any placement; hence $Q=H$. Five equilateral triangles cannot tile $T$ this way: by area their side would be $1/\sqrt5$, whereas each side of $T$ is, up to finitely many points, a union of whole edges of the tiles. $\square$

# 5. The limiting measure, and the four families

**Lemma 7 (measure).** *There is a positive measure $\mu$ on $Q$ with $\mu\le$ area, $\mu=$ area on $U$, total mass $M=\sqrt3/20$, and*
$$\sum_{i=0}^4(f_i)_*\mu=\mathbf 1_T\,dA .$$
*The same construction can include any finite list of further isometries generated by the $f_i$ as generators; for any fixed word $w$ in the generators, the averages below restricted to a fixed bounded set change by $o(1)$ when the sampling grid is moved by $w$. Restrictions to disks, annuli, strips and polygons pass to the limit, since their boundaries have $\mu$-measure zero.*

*Proof.* Write $f_i(z)=A_iz+t_i$ and $A_i=R_{\theta_i}J^{\epsilon_i}$ with $R_\theta$ the rotation by $\theta$ and $J$ a fixed reflection. At stage $n$ consider the index box of matrices $L=R_{\sum_ik_i\theta_i}J^b$ with $|k_i|\le n$, $b\in\{0,1\}$, and independently translations $s$ given by sums of integer multiples, with coefficients in $[-n,n]$, of all vectors $L't_i$ for the finitely many matrices $L'$ in the box and all $i$; multiplicities are kept. Right multiplication of $h=(L,s)$ by $f_i$ adds $(-1)^b$ to $k_i$, toggles $b$ when $\epsilon_i=1$, and increments one coefficient of $s$. Away from the ends of the integer ranges this is an injection of the box into itself, so averages over the box of uniformly bounded test quantities at $h$ and at $hf_i$ differ by $O(1/n)$.

For each $h$ place sample points $h^{-1}((\mathbb Z^2+\omega_n)/n)$ with mass $1/n^2$ each. Choose a common offset $\omega_n$ in the open unit square avoiding the boundaries of $T$ and of all pieces at every sample point: only finitely many lattice indices are relevant, and each forbidden set of offsets is closed and nowhere dense. The mass on any fixed compact set is bounded uniformly, and Riemann sums of continuous compactly supported functions converge uniformly to integrals, also after restriction to $T$ (squares meeting $\partial T$ lie in a shrinking neighbourhood of three segments).

Average the samples lying in $U$ and take a weakly convergent subsequence; call the limit $\mu$. Comparison with nonnegative continuous functions gives $\mu\le$ area. The averages restricted to $f_iU$ converge along the same subsequence to $(f_i)_*\mu$, because pulling back replaces $h$ by $hf_i$. Since the sampled indicators of the five open pieces sum to the indicator of $T$ at every sample point, the identity follows. On $U$, the pullbacks of the other four pieces vanish, so $\mu=$ area there. The total mass is $\frac15$ of the area $\sqrt3/4$ of $T$. $\square$

**Effective lengths.** For a supporting line $\ell$ of $H$ which some placement takes to a side line of $T$, divide by $\delta$ the $\mu$-mass of the strip of points at distance less than $\delta$ from $\ell$, and pass to a sequence $\delta\downarrow0$ along which all these finitely many quantities converge. Each limit is nonnegative and at most the length of the face $H\cap\ell$ (the strip lies over a segment whose length tends to that face length, and $\mu\le$ area). If $Q$ fills a relative half-disk on the inner side at every point of the open face, the limit equals the face length. A line missing $H$ contributes zero. On each side of $T$ the five contributions sum to one, and a face used in several placements contributes the same *effective length* each time.

**Lemma 8 (opposite half-sector markings).** *The following configuration is impossible: vertex $A$ has a single holder, with full tip $X$; each of $B$ and $C$ has exactly two holders, all four using a second sharp point $Y$, each filling and lying in a $30^\circ$ half-sector at $Y$; and of the two extremal rays of $H$ at $Y$, one lies along both parent edges at $B$ and the other along both parent edges at $C$.*

*Proof.* Let $a,b$ be the effective lengths of the two rays at $Y$, marked on the outer edges at $B$ and at $C$ respectively, and $c,d$ those of the rays at $X$ placed along $AB$ and $AC$. Let $B_1$ be the holder meeting the ray of $BC$ at $B$, $B_2$ its mate, and $C_1,C_2$ similarly with $C_1$ along $CB$.

Write $Z=Y+ue+vf$ for $Z\in Q$, with unit vectors $e,f$ along the two marked rays at $Y$. Then $u,v\ge0$, and the distance to the far side in placements $B_1,C_1$ gives $u+2v/\sqrt3\le1$ and $v+2u/\sqrt3\le1$ (project onto the median and divide by $\cos30^\circ$). The convex function $u^2+v^2+\sqrt3uv$ is maximised on this quadrilateral, with vertices $(0,0),(\sqrt3/2,0),(0,\sqrt3/2),(2\sqrt3-3,2\sqrt3-3)$, at a vertex; hence $D_0=|X-Y|$ satisfies $D_0^2\le6-3\sqrt3$, so $D_0<9/10$.

*Case 1: $XY$ is not on a supporting line of $H$.* The normal arcs at $X,Y$ have lengths exactly $120^\circ$ and $150^\circ$ (the filled angles) and no common endpoint. In the placement at $A$, the outward normal of the opposite side bisects the complementary arc of length $240^\circ$ at $X$ and lies strictly inside the normal arc at $Y$. In a placement at $B$ or $C$ the complementary arc at $Y$ has length $210^\circ$, and the opposite-side normal is $90^\circ$ from one end and $120^\circ$ from the other, hence strictly inside the $120^\circ$ arc at $X$. So opposite contacts have effective length zero; also each half-sector holder meets the other incident parent edge only at its vertex. The three side sums give $a+b=1$, $a+c=1$, $b+d=1$.

The two boundary paths of $H$ from $Y$ to $X$ have gaps $\eta_1,\eta_2>0$ between the normal arcs, with $\eta_1+\eta_2=90^\circ$. On a path with gap $\eta$, with initial and final support segments of effective lengths $l_Y,l_X$,
$$(l_Y+l_X)\cos(\eta/2)\le D_0,\qquad l_X\sin\eta\le D_0\sin30^\circ .$$
For the left inequality, the vector between the points at distances $l_Y,l_X$ from $Y,X$ along the two faces lies between the two face directions, so has nonnegative projection on their bisector; project the displacement $X-Y$ on the bisector. For the second, the distance of $X$ from the initial support line is at most $D_0\sin30^\circ$, and the final face traced backwards uses $l_X\sin\eta$ of it. The effective lengths at $X$ are $b,a$. If both path sums equal one, the smaller gap gives $D_0\ge\cos22.5^\circ>9/10$, impossible. Otherwise the pairs are $(a,a)$ and $(b,b)$; with $\eta=\max(\eta_1,\eta_2)$,
$$1\le\frac{D_0}{2}\Bigl(\min(\sec(\eta/2),\csc\eta)+\sec\bigl((90^\circ-\eta)/2\bigr)\Bigr)\le\frac{D_0}{2}\Bigl(\frac2{\sqrt3}+\sec15^\circ\Bigr)<1,$$
using monotonicity of the sum of secants for $45^\circ\le\eta\le60^\circ$ and the cosecant on the larger gap for $60^\circ\le\eta\le90^\circ$, together with $D_0<9/10$, $2/\sqrt3<7/6$, $\sec15^\circ<21/20$.

*Case 2: $XY$ lies on a supporting line.* Relabel $B,C$ so that this common ray is marked at $B$. In placement $B_1$, $X$ lies on $BC$ at distance $D_0$ from $B$, and the hull lies in the right triangle with angles $30^\circ,60^\circ$ at $B,X$ and hypotenuse $BX$; it misses $AC$, since its projection from $B$ on the median is at most $D_0\cos30^\circ<\cos30^\circ$. The same holds for $B_2$. The $A$ holder meets the opposite side in at most its $Y$, by the strict normal-arc argument above. At $C$ the common ray is on the median and the opposite normal is interior to the normal arc at $X$ (in coordinates $Y=(0,0)$, $X=(D_0,0)$, other ray at $30^\circ$, the normal is $(1,0)$ while the arc at $X$ runs from $-90^\circ$ to $30^\circ$). So the three side sums apply again. The segment $XY$ is filled on its inner side away from its endpoints, by the Jordan-region argument from the proof of Lemma 6, applied in placement $B_1$; hence $a=D_0$, and one of $c,d$ equals $D_0$. The right triangle has area $\sqrt3D_0^2/8\ge\mu(Q)=\sqrt3/20$, so $D_0^2\ge2/5$, $D_0>1/2$, and $a+c=1$ forces $d=D_0$. The $A$ holder then places $Y$ on $AC$ at distance $1-D_0$ from $C$ and misses $BC$.

At the point of $CB$ at distance $1-D_0$ from $C$ only $C_1$ and $B_1$ occur nearby. $B_1$ has its full $60^\circ$ tip there, so $C_1$ fills exactly the complementary $120^\circ$ sector there. At the point of $CA$ at the same distance from $C$ only $C_2$ and the $A$ holder occur, and the latter has its filled $30^\circ$ tip there; so $C_2$ fills exactly a $150^\circ$ sector. But $C_1,C_2$ are reflections of each other in the median through $C$, which exchanges the two points. This contradiction finishes the proof. $\square$

**Proposition 9 (four placement families).** *After relabelling the vertices and replacing the prototype by one of its placements, $f_0=I$, $A\in Q$, and the corner placements $(f_0,f_1,f_2)$ at $(A,B,C)$ are one of*

| Family | $f_0$ | $f_1$ | $f_2$ | tip information |
|---|---|---|---|---|
| G | $I$ | $R$ | $R^2$ | $A$ a full tip of $Q$ |
| E | $I$ | $R$ | $R^2S$ | $A$ a full tip of $Q$ |
| H | $I$ | $F$ | arbitrary isometry | $A\in Q$, $Y=f_2^{-1}C\in Q\smallsetminus\{A\}$ |
| I | $I$ | $R$ | arbitrary isometry | $A\in Q$, $Y=f_2^{-1}C\in Q\smallsetminus\{A\}$ |

*In E, $Q\subseteq V=\{x,y\ge0,\ 2x+y\le1,\ x+2y\le1\}$. In H, $Q\subseteq\{2x+y\le1\}$. The placements $f_3,f_4$ are arbitrary in all four families. If $p$ is the centre $f_3(m)$ of the fourth placement, where $m$ is the $\mu$-centroid of $Q$, then $f_3(z)=p+L_3(z-m)$ and $f_4(z)=5O-\sum_{j\le2}f_j(m)-p+L_4(z-m)$.*

*Proof.* By Lemma 6 the corners use at most two sharp points. We seek holders, one per corner, two of which place the same sharp point and differ by a symmetry of $T$ (a ray at a sharp point together with its origin and occupied half-plane determines the pulled-back unit triangle). If two singly held vertices use the same sharp point, the filled sectors give this. Otherwise, if some vertex is held twice, the full tip $X$ cannot be used there; if $X$ is used at two vertices we are done. The remaining possibility is that each of the other two vertices uses only a second sharp point $Y$. Mark each of the two side rays at each of these vertices by a holder reaching points of that side arbitrarily close to the vertex (take a sequence and a constant subsequence of labels); the pullback of a mark is one of the two extremal rays of $H$ at $Y$. A common marked ray at the two vertices gives the pair. A singly held vertex at $Y$ would make $Y$ full, forcing both vertices using it to be singly held and already paired; so, with at most four placements for the two vertices, each has exactly two holders. If the two rays at one vertex pull back to the same extremal ray, the two placements have the same pulled-back triangle and differ by the reflection exchanging those rays; each of the two connected interiors lies in one of the two open half-triangles cut by the median (a connected open set disjoint from its mirror image lies on one side of the mirror), the marked holder is on the side of its ray, and since only two pieces occur there it fills a $30^\circ$ half-sector near the vertex. Thus $Q$ fills a $30^\circ$ sector at $Y$ and lies in it; at the other vertex the two sectors cover a $60^\circ$ sector split down the middle. If the markings at the two vertices are opposite, we are in the configuration of Lemma 8, which is impossible. So a pair exists.

Label the paired vertices $A,B$ and replace the prototype by the copy at $A$, composing each motion on the right with the inverse of that placement; this leaves the five images unchanged and gives $f_0=I$, $A\in Q$. If all three chosen preimages coincide, this point is a full tip (one vertex is singly held), so all three maps preserve $T$; choose two of equal parity as the pair; then $f_1=R$, the only proper symmetry with $A\mapsto B$, and $f_2\in\{R^2,R^2S\}$ (the symmetries with $A\mapsto C$): families G and E. Otherwise $f_1\in\{R,F\}$ (the two symmetries with $A\mapsto B$) and $Y=f_2^{-1}C\neq A$: families H and I.

In E both a reflection of $Q$ in the median exchanging $A,C$ and a reflection of the holder at $B$ in the median exchanging $B,C$ occur among the placements; a connected open set disjoint from a reflected copy lies on one side of the mirror, and the corner at $A$ decides which. Pulling back gives $Q\subseteq V$. In H the reflection $F$ gives $2x+y\le1$ in the same way. The formulas for $f_3,f_4$ follow by integrating the position against the identity of Lemma 7, which gives $\sum_if_i(m)=5O$. $\square$

**Lemma 10 (centres).** *Write $c_i=f_i(m)$. Each barycentric coordinate of each $c_i$ lies in $[1/20,351/500]$. If $\sigma^2$ is the $\mu$-variance of $Q$ (normalised), then $5\sigma^2+\sum_i|c_i-O|^2=5/12$, $\sigma^2\ge\sqrt3/(40\pi)$, and $4\sum_i|c_i-O|^2<1393/1000$. In H, each of the coordinates $1-2x-y,\,2x,\,y$ of $m$ (barycentric coordinates in the half-triangle $W=\{2x+y\le1\}\cap T$) lies in $[1/10,29/50]$.*

*Proof.* The normalised measure of a placement is a probability distribution dominated by five times the normalised area of $T$. For a barycentric coordinate $s$ its distribution function is at most $10s$ on $[0,1]$, so its mean is at least $\int_0^{1/10}(1-10s)\,ds=1/20$; and $\Pr(s>t)\le\min(1,5(1-t)^2)$, so the mean is at most $1-2/(3\sqrt5)<351/500$. Integrating $|z-O|^2$ against Lemma 7 gives the identity, since the mean of $|z-O|^2$ over the unit triangle is $1/12$. The probability within squared radius $t$ of the centroid is at most $20\pi t/\sqrt3$, and integrating the resulting lower tail bound gives $\sigma^2\ge\sqrt3/(40\pi)$; hence $4\sum_i|c_i-O|^2\le4(5/12-5\sqrt3/(40\pi))<1393/1000$. In H the normalised measure is dominated by $5/2$ times uniform probability on $W$, and the same tail integrals give the bounds $1/10$ and $1-2/(3\sqrt{5/2})<29/50$. $\square$

# 6. Point-exclusion tests

Call an assertion $x\notin f_iQ$ an *exclusion*. If $x\in f_iQ$ then $H_{ji}x\in T$ for every $j$, since $f_jQ\subseteq T$.

**Lemma 11 (complementary unions).** *If a symmetry $\Sigma$ of $T$ maps the union of the closed pieces with indices in $I$ onto the union with indices in $J$, $|I|=|J|$, then it maps the union of the remaining closed pieces onto the union of the pieces not in $J$. In family G, $f_3Q\cup f_4Q$ is invariant under $R$.*

*Proof.* The union of the pieces outside $I$ is the closure in $T$ of $T\smallsetminus\bigcup_{i\in I}f_iQ$: this complement contains the open interiors of the unmatched pieces (Lemma 4) and is contained in their closed union, whose open interiors are dense in it. Apply $\Sigma$. In G the three corner pieces form an $R$-invariant union. $\square$

**Lemma 12 (exclusion rules).** *Each of the following lists of strict inequalities implies the stated exclusion; a terminal contradiction follows when the list excludes a point that must be covered.*

1. *Direct letter: some barycentric coordinate of $H_{ji}x$ is negative. Then $x\notin f_iQ$.*
2. *Rule `X` with $h\neq k$ and index $s$: assuming $x\in f_iQ$, put $y=f_i^{-1}x$, $z=f_k^{-1}f_hy$, $w=f_sz$. If $w\in\operatorname{int}T$ and all indices other than $s$ are excluded at $w$ (recursively), then $w\in f_sU$; hence $f_hy=f_kz\in f_kU\cap f_hQ$, contradicting Lemma 4. So $x\notin f_iQ$.*
3. *Rule `P`: as `X`, with $z=(f_k^{-1}f_h)^ny$, $1\le n\le8$, valid for $n>1$ when $f_hf_k^{-1}$ is proper with $\|L_hL_k^{-1}-I\|\le1/6$, by Lemma 15(b) in Section 7.*
4. *Rule `M`: with $\Sigma,I,J$ as in Lemma 11 and $t\in I$, exclude all indices of $J$ at $\Sigma H_{ti}x$. Then $x\notin f_iQ$.*
5. *Terminal `W`: a point of $\operatorname{int}T$ excluded from all five pieces. Terminal `T0`/`T2`: index $0$ excluded at $A$ or index $2$ excluded at $C$, contradicting $A\in Q$, $C\in f_2Q$.*

*Proof.* Items 1–3 and 5 were argued in their statements; in item 2, every other closed piece misses a neighbourhood of $w$ (each is compact and excluded at $w$, and the exclusion conditions are strict), so a neighbourhood of $w$ in $T$ lies in $f_sQ$, giving $w\in f_sU$. In item 4, if $x\in f_iQ$ then $H_{ti}x\in f_tQ$, so $\Sigma H_{ti}x$ lies in the union of the pieces in $J$; all are excluded. $\square$

Strict inequalities make the rules valid even when piece boundaries overlap on sets of positive area. A worked example with one point excluded from all five pieces is in Appendix F.

# 7. Displacement bounds

**Lemma 13 (chain lemma for translations).** *Let $\tau$ be a nonzero translation of the plane and $D_1,\dots,D_k$ pairwise disjoint connected open sets with $D_i\cap\tau D_i=\varnothing$ for every $i$. Draw an arrow $i\to j$ when $\tau^nD_i\cap D_j\neq\varnothing$ for some integer $n\ge1$. Then the arrows contain no directed cycle, and in particular no loop.*

This is the translation case of the disk chain lemma, attributed to Franks in [Bo, Proposition 1.9, p. 7], where it is stated for closed topological disks and arbitrary fixed-point-free orientation-preserving homeomorphisms. We give a direct argument.

*Proof.* Choose coordinates with $\tau(x,y)=(x+1,y)$ and project to the punctured plane by $p(x,y)=\exp(y+2\pi\mathrm ix)$. Lifts of a point differ by integer horizontal translations, and the change of horizontal coordinate of a lift of a closed path is its winding number about $0$. For a simple closed curve this number has absolute value at most one: by the Jordan–Schoenflies theorem a simple closed curve is the image of the unit circle under a homeomorphism of the plane, so its winding number about a point off it is $0$ or $\pm1$.

*One set.* $p$ is injective on each $D_i$. Otherwise join two distinct lifts of one point in $D_i$ by a simple polygonal arc in $D_i$ parametrised on $[0,1]$, and among its subarcs whose endpoints differ by a nonzero integer translation choose one of least parameter length; it exists (the condition is closed and such endpoints are at distance at least one) and is positive. Its projection is a simple closed curve (another coincidence would give a shorter subarc), with horizontal displacement a nonzero integer, hence $\pm1$, contradicting $D_i\cap\tau D_i=\varnothing$. This also excludes loops.

*Several sets.* Suppose a shortest directed cycle uses distinct sets $D_0,\dots,D_{m-1}$, $m\ge2$, indices mod $m$. For each arrow choose an outgoing point of $D_i$ and the corresponding incoming point of $D_{i+1}$, differing by a positive integer translation, and join the incoming point of $D_i$ to its outgoing point by a simple polygonal arc $\alpha_i$ in $D_i$, parametrised on $[0,1]$. The two points differ, since otherwise adjacent jumps add and give a shorter cycle. Choose $0\le a_i\le b_i\le1$ with $\alpha_{i+1}(a_{i+1})-\alpha_i(b_i)\in\{(n,0):n\in\mathbb Z,\,n\ge1\}$ for every $i$, minimising $\sum_i(b_i-a_i)$; this exists by compactness, and no retained interval has length zero. The projections of the retained arcs form a simple closed curve: each projection is simple by injectivity; if two distinct arcs meet in projection, the two original points differ by a nonzero integer translation (the sets are disjoint); naming them in the order of the positive translation gives an arrow, which must go to the immediate successor on the cycle (any other arrow gives a shorter cycle), say from $\alpha_i(u)$ to $\alpha_{i+1}(v)$; replacing $b_i,a_{i+1}$ by $u,v$ keeps the jump conditions, so minimality forces $u=b_i$, $v=a_{i+1}$, and the meeting is a prescribed junction. With final jumps $n_i\ge1$, the total horizontal displacement along the arcs is $-\sum_in_i$, which is the winding number of the projected simple closed curve, of absolute value at least $m\ge2$. Contradiction. $\square$

**Theorem 14 (F1: displacement bound).** *Let $D=f_iU$ and $gD=f_jU$ be two distinct pieces with $g=H_{ji}$ proper. If $g$ is a translation of length $l$, then $\sqrt3/20\le l$. If $g$ is a rotation by an angle of magnitude $\alpha\in(0,\pi]$ about $P$, and $r_\pm$ are the infimum and supremum of $|x-P|$ on $D$, then*
$$\frac{\sqrt3}{20}\le\frac\alpha2\,(r_+^2-r_-^2).$$
*Consequently, if $\delta=\|L_jL_i^{-1}-I\|\le1/6$ (operator norm), then $|gZ-Z|+\delta/2>857/10000$ for every $Z\in T$.*

*Proof.* *Translations.* Cut $D$ into finitely many half-open slabs perpendicular to the direction of $g$ and translate them by integer multiples of the translation vector into one slab of length $l$. By Lemma 13 (one set) the images are disjoint. The transverse width is at most one, so the sampled masses of Lemma 7 (with $g$ as a word in the generators) give $\sqrt3/20\le l$.

*Rotations.* $P$ is fixed by $g$, so $P\notin D$. On the plane with coordinates (log-radius, angle) about $P$, let $\tilde g$ add $\alpha$ to the angle and $K$ add $2\pi$. Choose a component $W$ of the preimage of $D$; it is open, connected, and maps onto $D$. $W\cap\tilde gW=\varnothing$. The sets $K^jW$ are pairwise disjoint: otherwise $K^bW=W$ for some $b\ge1$; choosing $n>0$ with $n\alpha$ close to a multiple of $2\pi b$ makes $\tilde g^nW$ meet $W$, contradicting Lemma 13. Any arrow $\tilde g^nW\cap K^jW\neq\varnothing$ with $n>0$ has $j>0$: $j=0$ is excluded by Lemma 13; some positive $j_0$ occurs (take $n\alpha$ close to $2\pi j_0$); and if some $j<0$ occurred, then, since $\tilde g$ and $K$ commute, $j_0$ jumps of size $j$ and $-j$ jumps of size $j_0$ would form a cycle. Hence, along the forward orbit of a point, the indices $j$ of the lifted visits to $D$ strictly increase. If $\alpha/2\pi=p/q$ in lowest terms, the index advances by $p$ in $q$ steps, so there are at most $p$ visits per period. For irrational $\alpha/2\pi$, fix $r_-<u<v<r_+$ with $u>0$. Exhaust $W$ by its intersections with increasing open squares; their projections are nested open subsets of $D$ with union $D$, and every intermediate radius occurs in $D$ by connectedness. Forward orbits on each circle are dense, so the inverse iterates of the projected sets cover the closed annulus $u\le|x-P|\le v$, and by compactness a single bounded part of $W$ suffices with waiting time at most some $m$. Comparing visits to its projection in the time windows $[0,m]$ and $[N,N+m]$ and using strict increase of the indices bounds the number of visits during $N$ consecutive steps by $N\alpha/2\pi+C$ for a constant $C$.

Sum the visit counts over the samples of Lemma 7 lying in the annulus, with $g$ included as a generator. Each of the $N$ terms has the same limiting mass as $D$ restricted to the annulus (the annulus is $g$-invariant and $g$ is a word in the motions), and circles have $\mu$-measure zero. Dividing by $N$ and letting $N\to\infty$ gives $\mu$-mass of $D$ in the annulus at most $\alpha/2\pi$ times its area; letting $u\downarrow r_-$, $v\uparrow r_+$ gives the bound.

*Pointwise form.* For $Z\in T$ and $x,y\in D$, $|x-P|^2-|y-P|^2\le1+2|P-Z|$ since $|x-y|,|x-Z|\le1$. Now $\delta=2\sin(\alpha/2)$ and $|gZ-Z|=\delta|P-Z|$. If $\delta\le1/6$ then $\alpha/2<1/10$ and $\alpha/\delta<101/100$ (from $\sin z\ge z-z^3/6$), so $\sqrt3/20\le(\alpha/\delta)(\delta/2+|gZ-Z|)$. Since $(101/100)(857/10000)<\sqrt3/20$, the claim follows; for translations it follows from the translation bound. $\square$

**Lemma 15 (repeated motions and transverse spreading).** *Let $D=f_iU$, $gD=f_jU$ be distinct pieces with $g=H_{ji}$ proper and $\delta=\|L_jL_i^{-1}-I\|$.*

*(a) If $\delta\le1/2$ then $|gO-O|+\delta/6>85/1000$.*

*(b) If $\delta\le1/6$ then $D\cap g^nD=\varnothing$ for $1\le n\le8$, and each of the open sets $D$, $g^nD$ misses the closure of the other.*

*(c) Let $X$ have the normalised distribution of $\mu$ transported to $f_iQ$. For a rotation of angle $\alpha$ about $P$ put $Z=\frac\alpha2|X-P|^2$; for a translation of length $d$ put $Z=d\,e\cdot X$ with $e$ a unit vector perpendicular to the translation. Then $\Pr(Z\in I)\le|I|/M$ for every bounded interval $I$, and $\operatorname{Var}Z\ge M^2/12=1/1600$.*

*(d) For $a=c_i$, $D'=c_j-a$ and $\delta\le0.039$, both signs satisfy $\sup_{x\in T}\pm(2/\sqrt3)\det(D',x-a)>0.049-1.2\delta$, the determinant taken in orthonormal coordinates.*

*Proof.* (a) $|x-O|\le1/\sqrt3$ on $T$, so differences of squared radii about $P$ on $T$ are at most $1/3+2|P-O|$; apply Theorem 14 with $\alpha/\delta<1.012$ (from $\alpha/2<0.26$). (b) By Theorem 14 at $Z=P$ a rotation centre in $T$ is impossible, since $\delta/2\le1/12<857/10000$. From a centre outside $T$ all directions to $D$ lie in an interval of width less than $\pi$ (strict separation); the lift of $D$ in that angular interval misses all its translates by nonzero multiples of $\alpha$ up to $8\alpha<\pi$, so no deck shift can create an intersection. Translations are covered by Lemma 13. (c) This is the annulus (respectively slab) estimate in the proof of Theorem 14, applied to subannuli (respectively transverse subintervals $I/d$). For $r\le M/2$ at least $1-2r/M$ of the distribution lies at distance more than $r$ from the mean; integrate against $2r\,dr$. (d) By (c) the mean of $Z$ is at least $M/2$ from either end of its range on $T$ (integrate $1-t/M$ from $0$ to $M$). For a rotation, $\frac\delta\alpha(Z-\mathbb EZ)=\delta(a-P)\cdot(X-a)+\frac\delta2(|X-a|^2-\mathbb E|X-a|^2)$. Factoring a turn minus the identity, $\delta(a-P)$ differs from a quarter turn of $D'$ by at most $2\sin(\alpha/4)|D'|\le0.51\delta$, using $|D'|\le1$, $\alpha/2<0.02$ and $\alpha/\delta<1.01$; the quadratic part contributes at most $\delta/2$. Since $(2/\sqrt3)(M/(2\cdot1.01)-1.01\delta)>0.049-1.2\delta$, (d) follows. For a translation it is immediate. $\square$

# 8. Covering the continuous parameter space

**Parameters.** By Proposition 9 and Lemma 10, $c_0=m$, $c_1=f_1(m)$, $c_3=p$, $c_4=5O-\sum_{i<4}c_i$, and in G also $c_2=R^2m$; in H and I, $c_2=q$ is a further free *centre* (not the tip $Y$, which is $Y=m+L_2^{-1}(C-q)$). Then
$$f_i(z)=c_i+L_i(z-m),\qquad H_{ji}x=c_j+L_jL_i^{-1}(x-c_i).$$
The translation parameter $v$ consists of the oblique coordinates of $m,p$ and, in H and I, $q$: four or six real numbers. Write $L_i=\operatorname{Rot}(\theta_i)S^{e_i}$, $e_i\in\{0,1\}$.

**Range of $\theta_2$ in H and I.** Since $Y\in T$, the direction of $S^{e_2}(A-Y)$ lies in $[180^\circ,240^\circ]$; its image under $\operatorname{Rot}(\theta_2)$ is $f_2(A)-C$, whose direction lies in $[240^\circ,300^\circ]$; so $\theta_2\in[0^\circ,120^\circ]$. Reflecting the whole configuration by $F$, exchanging the two corner holders and taking the holder at $A$ as prototype again, the prototype becomes $FRQ=SQ$ and $L_2$ becomes $FL_2S$ when $f_1=R$, and $L_2$ becomes $FL_2$ when $f_1=F$; both send $\theta_2$ to $120^\circ-\theta_2$ with an allowed parity. Hence $\theta_2\in[0^\circ,60^\circ]$, both parities. $\theta_3,\theta_4$ range over full circles, both parities. In G and E there is no third angle.

**Lemma 18 (angular boxes and uniform remainder).** *(a) Divide each parity of the circle into six $60^\circ$ sectors. Within a sector, the rotation relative to the sector start takes $(1,0)$ (oblique coordinates) to $(a,b)=\frac{(1-r^2,\,2r+r^2)}{1+r+r^2}$, $0\le r\le1$, with matrix $\begin{pmatrix}a&-b\\b&a+b\end{pmatrix}$. Splitting at $r\in(0,107,227,367,533,738,1000)/1000$ gives $72$ closed intervals, indexed $36e+6s+l$ (parity $e$, sector $s$, subinterval $l$). On an interval $[a',b']$ with midpoint $r_0$, the angle differs from the angle at $r_0$ by at most $\sqrt3h$ with $h=\frac14(b'-a')(u(a')+u(r_0))$, $u(r)=1/(1+r+r^2)$.*

*(b) Let a test be a barycentric coordinate (or $(4/7)(2x+y-1)$) of a word in the relative motions and symmetries, evaluated at angles $\theta_i=\theta_i^0+\sqrt3z_i$ with $|z_i|\le h_i$. Expand the word as a current centre plus a sum of* terms, *each an orthogonal matrix applied to a difference of two points of $T$; each such vector has norm at most one. If a term's angle changes by $\sqrt3\sum_ik_iz_i$ (its* frequency *$k\in\mathbb Z^3$), then a lower bound for the test $D$ on the whole box is*
$$D(0)-\sum_ih_i|\partial_iD(0)|-1.733\sum_{\text{terms}}\Bigl(\sum_i|k_i|h_i\Bigr)^2. \tag{4}$$

*Proof.* (a) The half-angle tangent is $\sqrt3r/(2+r)$, so the angle has derivative $\sqrt3u(r)$; $u$ is decreasing and convex on $[0,1]$, so the integral over the left half of the interval dominates the right half and the trapezoid bound applies. Multiplication by $a+b\,e^{i\pi/3}$ gives the matrix. (b) Applying $H_{ji}$ replaces the current centre $c$ by $c_j$, adds the term $L_jL_i^{-1}(c-c_i)$, and multiplies the previous terms by $L_jL_i^{-1}$; a symmetry of $T$ acts on the centre and on the terms by its linear part. In a product $AB$ the frequency is $k_A+\det(A)k_B$, and for an inverse $-\det(A)k_A$. Differentiation at the midpoint uses $k_iJ$ on each term with $J=\begin{pmatrix}-1&-2\\2&1\end{pmatrix}$. A vector of length at most one rotated by angle $\sqrt3w$ has second-order Taylor remainder of norm at most $\frac32w^2$; each barycentric test has gradient norm $2/\sqrt3$ (the special test has $8/7<2/\sqrt3$), and $\sqrt3<1.733$. In every use the five centres and the test points lie in $T$: the initial cells impose barycentric coordinates at least $1/20$ on all centres, and every point rule includes the rows $\lambda(x)>0$. $\square$

The chord between two rotations of equal parity is the distance between the images of $(1,0)$; an upper bound at the midpoints plus $1.733(h_i+h_j)$ bounds $\delta=\|L_jL_i^{-1}-I\|$ on the whole box.

**Lemma 19 (vertex interpolation).** *Fix the actual angles anywhere in an angular box, and let $K$ be a polytope of translation parameters. Suppose a word supplies a list of strict inequalities, each jointly affine in $v$ and a test point $x$ at these fixed angles, and that at every vertex $v_r$ of $K$ there is a point $x_r$ satisfying the whole list (the points may differ between vertices). Then for every $v\in K$ some point satisfies the whole list.*

*Proof.* Write $v=\sum_rt_rv_r$ as a convex combination and put $x=\sum_rt_rx_r$. Each inequality is jointly affine in $(v,x)$, so it holds strictly at $(v,x)$. $\square$

Because (4) is a valid lower bound throughout the box, checking (4) at the vertices proves the inequalities at every actual angle, and Lemma 19 applies angle by angle. No convexity of the piece is assumed and no boundary is discretised; only the parameters and the test points are interpolated.

**Lemma 20 (exact clipping).** *Let $K$ be a polytope given by linear inequalities, and $P$ an affine function. The vertices of $K\cap\{P\ge0\}$ are the vertices of $K$ with $P\ge0$ together with the points where $P=0$ on edges of $K$ whose endpoints have opposite strict signs. Two vertices span an edge exactly when the rows active at both have rank $d-1$ in homogeneous coordinates; this holds exactly when no third vertex satisfies all those rows with equality.*

*Proof.* An extreme point of the clipped polytope that is not a vertex of $K$ lies in the relative interior of a face of $K$ of dimension at most one, since a single hyperplane through a relative interior point lowers local dimension by at most one. The smallest face containing two vertices is cut out by their common active rows, as every other row is strict at their midpoint; it is an edge iff it is one-dimensional, iff it has no third vertex. The same holds for lower-dimensional cells. $\square$

**Certificates.** A certificate is a tree. Its roots are the angular boxes (one per admissible tuple of interval indices, with unordered pairs for the two free placements, since they can be exchanged; equal indices keep the whole square including both diagonals). Internal nodes are plane splits `H` (both closed half-spaces are kept as children), angular splits (both closed halves in $r$), the three-way glide/reflection split `Z` of Appendix B, and one-sided restrictions `A`, `D`, `Q`, which keep $P\ge0$ only after proving $D\le0$ is necessary while $D+P/8192>0$ holds by (4) at every vertex of the current cell. Leaves are `E` (empty polytope), a point word (`W`, `T0`, `T2`), or a terminal test (`B`, `C`, `F`, `G`, `L`, `V`, `Y`). Each rule is a necessary condition or a contradiction proved in Sections 5–7 or Appendices B–E. By induction from the leaves, a tree accepted at every leaf excludes the whole initial domain. The search programs that build the trees use floating point; the trees are then checked independently, and the search plays no role in the proof.

# 9. Near five triangle symmetries

In family I the configuration in which $f_2=S$ and the two free placements are distinct symmetries of $T$ is a limit of admissible parameters at which the tests of Section 8 lose their margin. It is excluded separately by rescaling.

Assume $f_0=I$, $f_1=R$, $A\in Q$ and $C\in f_2Q$. Encode a symmetry $P=R^rS^e$ by $r+3e$, so $P_0,P_1,P_2$ have codes $0,1,3$; choose two of the codes $2,4,5$, in increasing order, for $P_3,P_4$. Let $d_i=(-1)^e$ be the sign of $P_i$ as a permutation and $L(b)$ the rotation through $\sqrt3b$ radians in the sense $A\to B\to C$. For $i=2,3,4$ write
$$f_i(x)=P_i\bigl(A+T_i+L(d_i\eta_ib_i)(x-A)\bigr),\qquad b_i\ge0,\quad\eta_2=1,\ \eta_3,\eta_4\in\{\pm1\},$$
so that the increment after $P_i$ is $\sqrt3\eta_ib_i$, and $T_i=P_i^{-1}f_i(A)-A$ has nonnegative oblique components. Put
$$s=\sum_{i=2}^4\bigl(1-\lambda_{P_i(0)}(f_i(A))+b_i\bigr),$$
the sum of the three turns and the six nonnegative translation components.

**Computational result 21 (small turns).** *For each of the twelve choices of $(P_3,P_4,\eta_3,\eta_4)$ there is no dissection with $s\le9/50$ and $b_i\le\gamma$ ($i=2,3,4$), where $\gamma=7/1000$ for codes $(2,5)$ with signs $(-1,1)$ and $\gamma=27/2000$ for the other eleven choices.*

**Computational result 22 (coupled turns).** *For $(P_0,\dots,P_4)=(I,R,S,R^2,R^2S)$ and $(\eta_2,\eta_3,\eta_4)=(1,-1,1)$ there is no dissection with $s\le143/1000$ and $b_i\le14/1000$.*

*Proof of both.* If $s=0$ then $f_2=S$ and $B=S^{-1}C\in Q$, contradicting Lemma 5. Otherwise divide all shifts and turns by $s$: $t_i=T_i/s=(-u_i-v_i,u_i,v_i)$ (barycentric differences), $a_i=b_i/s$, $A_i=d_i\eta_ia_i$; the nine numbers $(u_i,v_i,a_i)_{i=2}^4$ are nonnegative with sum one, a compact simplex. Near vertex $V_k$ write points as $V_k+sz$. Applying $H_{ji}$, with $h=P_i^{-1}(k)$ and $z$ pulled back by $P_i$, the resulting displacement in the frame of $P_j$ at anchor $V_h$ is exactly
$$t_j+L(b)(z-t_i)+\Delta\int_0^1L(\tau b)Jw_h\,d\tau,\qquad\Delta=A_j-A_i,\ b=s\Delta,\ w_h=V_h-A, \tag{5}$$
where $(Jz)_k=z_{k-1}-z_{k+1}$ (indices mod 3) is the derivative of $L$ at $0$, with $J^2=-3I$ on displacements. Fix the actual $s$ and turns; then (5) is affine in the simplex variables, with the angle $b$ frozen at its actual value. Strict signs of words built from (5) by the rules of Lemma 12, with the error bounds of Appendix D, are checked at the vertices of a subdivision of the simplex, and Lemma 19 interpolates them. For Computational result 22 the bound on each relative angle uses bounds on differences of turns, $b_i-b_j\le\sigma\max(0,\max_K(a_i-a_j))$, which hold at every vertex because the actual turns are fixed. The rules, error estimates and certificate format are in Appendix D; the counts are in Table 3. $\square$

# 10. Exclusion of the four families and proof of Theorem 1

**Computational result 23 (family E).** *Family E is impossible for all placements of $f_3,f_4$.*

The certificate covers all $120^2$ ordered pairs of linear parts of $f_3,f_4$, reduced by two symmetries to 3,660 representative pairs; three of these were split once in angle at the root, giving 3,663 angular boxes. The rules, the comparison-motion error bounds and the certificate format are in Appendix C.

**Computational result 24 (families G and H).** *Families G and H are impossible for all placements of $f_3,f_4$.*

The certificate for G has $72\cdot73/2=2{,}628$ roots (unordered pairs of the 72 angular intervals for $L_3,L_4$); the one for H has $12\cdot2{,}628=31{,}536$ roots (twelve intervals for $\theta_2\in[0^\circ,60^\circ]$ in two parities). The family-specific rules (the half-triangle letter `m` and the bounds of Lemma 10 for H; F2, the glide and reflection alternatives, tip separation and moment tests in G) are in Appendix B.

**Computational result 25 (family I).** *Family I is impossible for all placements of $f_3,f_4$.*

The certificate has twelve groups, one for each interval index $0,\dots,5,36,\dots,41$ of $L_2$, each with 2,628 roots. Near five symmetries the terminal rule `L` invokes Computational result 21 or 22; Appendix E gives the instantiation.

*Proof of Theorem 1.* Suppose a dissection exists. Lemma 4 replaces the pieces by the interiors of their closures. Proposition 9 puts the corner placements in one of the families G, E, H, I, with $f_3,f_4$ arbitrary, and gives the centroid parametrisation and region bounds. Computational results 23, 24 and 25 exclude every angle and translation in each family. $\square$

# 11. Verification

**Arithmetic.** All proof-relevant arithmetic is exact: integers, rationals, homogeneous integer coordinates, and dyadic intervals with outward rounding. Floating point is used only to propose cuts, words and candidate test points; a candidate point is accepted only after an integer test of every strict inequality, including the three positive parent coordinates.

**Two programs per certificate.** For G, H and I, the forward checker builds forward images with dyadic interval matrices (denominator $2^{39}$) and enumerates vertices by maximal minors; the reverse checker represents midpoint isometries by multiplication by rational combinations of $1$ and $\omega=e^{i\pi/3}$ with optional conjugation, pulls each scalar functional back through the word, and finds edge crossings by face incidence with integer homogeneous coordinates. For E the primary checker uses interval rows and a cone elimination for the free test point, and the second checker enumerates all ordered sectors, reconstructs motions directly in the $60^\circ$ basis, and determines adjacency by rank. For the small-turn lemmas one program tests adjacency by the absence of a third vertex on the common face and the other by exterior products, with different orders of restrictions and different slot conventions. Integer size bounds are in Appendix E.3; each program checks them at run time. A run succeeds only if it reads exactly the prescribed ordered list of roots and reaches the end of the stream.

**Commands.** The archive's `verify/` directory has one subdirectory per part. With Python 3.10 or later (assertions enabled), `zstd`, Boost headers and a C++20 compiler with 128-bit integers (the reference build used Apple Clang 21 on arm64), the complete check is, from `verify/solution`,

```
python3 -B full_replay.py --jobs N --logs ../../logs/full
python3 -B check_logs.py ../../logs/full
```

The first command runs, as independent jobs on $N$ cores, both programs on every certificate and every additional check listed below, writing one log per job; the second checks those logs against the manifests and the expected counts. (`python3 -B verify.py --full` runs the same two-program checks one after another, with fewer of the additional checks.) The parts can be run separately:

| Part | Command (from `verify/solution`) |
|---|---|
| geometric constants | `python3 -B ../angles/constants.py` |
| displacement identities | `python3 -B ../rotation/identities.py` |
| orbit and moment identities | `python3 -B ../cyclic/verify.py` |
| E | `python3 -B ../mirror/replay.py`, `python3 -B ../mirror/replay.py --second` |
| small turns (CR 21) | `python3 -B ../tangent/verify.py --full` |
| coupled turns (CR 22) | `python3 -B ../coupled/verify.py --full` |
| G and H | `python3 -B ../cover/verify.py --full` |
| I | `python3 -B ../turn/verify.py --full` (or `--group N`, $N\in\{0..5,36..41\}$) |

The streams for G, H and I are identified by the SHA-256 digests of the decompressed streams in the manifests `cover/streams.json` and `turn/streams.json`. When a cached stream is absent, the program regenerates it from a compact construction plan; regeneration uses floating point and may produce a different stream on another platform, in which case the `--alternate` option accepts it only if both programs check it with matching counts over the full list of roots. A failed construction is inconclusive. The archive contains the logs of a complete check run on a fresh unpacking of the `verify/` tree. Runtime: with 12 parallel jobs on an Apple M5 Max, the complete check took 2.6 hours of wall time and 9.1 hours of summed job time; the short checks (`stress.py`, `verify.py --short`) take a few minutes.

**Counts.** A vertex test counts one vertex of a terminal cell, however many inequalities are tested there. Restrictions count `A`, `D`, `Q`.

| Family / lemma | Roots | Terminal nodes | Vertex tests | Plane splits | Restrictions | Angle splits |
|---|---:|---:|---:|---:|---:|---:|
| E | 3,660 (3,663 boxes) | 263,399 | see text | 259,736 | – | 3 |
| G | 2,628 | 1,287,464 | 18,746,433 | 1,252,967 | 99,977 | 31,797 |
| H | 31,536 | 11,964,036 | 631,233,801 | 11,843,985 | 829,896 | 88,515 |
| I (twelve groups) | 31,536 | 111,131,461 | 5,554,101,402 | 105,859,683 | 9,120,692 | 5,240,242 |
| CR 21 (twelve choices) | 12 | 253,082 | 54,685,387 | 253,070 | – | – |
| CR 22 | 1 | 271,885 | 61,135,538 | 271,884 | – | – |

: Certificate counts, as reported identically by both programs. For E the primary checker compares 12,822,498 strict conditions against vertices and the second checker tests 3,472,384 rational witnesses against 24,631,054 inequalities; the maximum tree depth is 24. The four families together have 124,646,360 terminal nodes. Table 4 gives family I by group.

| Group of I | Roots | Terminal nodes | Vertex tests | Plane splits | Restrictions | Angle splits |
|---|---:|---:|---:|---:|---:|---:|
| 0 | 2,628 | 22,912,956 | 1,125,063,929 | 22,087,814 | 1,426,904 | 822,514 |
| 1 | 2,628 | 8,160,983 | 421,264,677 | 8,073,874 | 340,327 | 84,481 |
| 2 | 2,628 | 4,011,750 | 212,575,508 | 3,995,459 | 170,217 | 13,663 |
| 3 | 2,628 | 2,458,353 | 129,428,591 | 2,447,181 | 119,516 | 8,544 |
| 4 | 2,628 | 1,675,005 | 83,070,169 | 1,666,739 | 84,878 | 5,638 |
| 5 | 2,628 | 1,416,748 | 68,986,478 | 1,409,050 | 61,715 | 5,070 |
| 36 | 2,628 | 52,479,517 | 2,561,684,096 | 48,296,905 | 6,159,645 | 4,179,984 |
| 37 | 2,628 | 9,753,634 | 514,995,957 | 9,661,138 | 359,218 | 89,868 |
| 38 | 2,628 | 3,782,395 | 203,921,595 | 3,765,897 | 166,467 | 13,870 |
| 39 | 2,628 | 1,949,517 | 103,625,844 | 1,939,144 | 103,556 | 7,745 |
| 40 | 2,628 | 1,369,995 | 70,233,890 | 1,362,204 | 75,517 | 5,163 |
| 41 | 2,628 | 1,160,608 | 59,250,668 | 1,154,278 | 52,732 | 3,702 |

: Family I by group (interval index of $L_2$), as reported identically by both programs. Group 36 contains every use of the rule `L` (52,766 uses). The changed small-turn constants of Computational result 22 occur only in group 36.

**Additional checks.** These are separate from the two complete checks and do not replace them.

* *Endpoint and polynomial checks of sample paths.* A rational program follows 33 selected paths through G, H and I, evaluates actual rotations at every combination of angular endpoints and checks each vertex of the resulting cells (9,624 terminal tests). A second program checks the *whole* angular interval on the same 33 paths, by substituting $r=(as+bt)/(d(s+t))$ and requiring positive coefficients of the resulting homogeneous polynomials (1,313 terminal vertices; 253,983 coefficient-vertex tests on restrictions and 109,188 at terminal steps); on 31 further long paths, including one with 121 steps and words with sixth powers, it makes 209,988 and 1,364,746 such tests at 1,340 terminal vertices.
* *Discarded half-spaces.* A program computes, for every one-sided cut `A`, `D`, `Q` of G, H and I, the vertices of the *discarded* region $\{P\le0\}$ within the current cell and checks the required strict contradiction there, minimising each sinusoidal term exactly over the angular interval; it also checks the terminal tests `B`, `C`, `E`, `F`, `G`, `V`, `Y`.
* *Point-word coefficients.* A program recomputes, in arbitrary-precision integers, the affine coefficients and angular derivatives of every point word in G, H and I and checks that they lie in the intervals of the forward checker, and that the Taylor charges are within its allowance.
* *Angle hypotheses.* A program reads the complete trees for G, H and I, reconstructs the angular intervals, and checks all chord bounds, the trigonometric conditions in `B`, and the signs and angular caps in `L`, comparing the step counts with the manifests.
* *Extreme turns.* A third evaluation of all 524,967 terminal cells of Computational results 21 and 22 enumerates the vertices of the polytope of turns cut out by the difference bounds and propagates corrections at its vertices: 632,882,887 and 834,526,704 vertex pairs, with least signed margins $507\cdot10^{-12}$ and $3{,}748\cdot10^{-12}$ against a required $80\cdot10^{-12}$.
* *Direct tests at positive scale.* 23,244 tests in the twelve small-turn trees and 1,802 in the coupled tree, at $s=10^{-6}$ and at the largest admissible $s$ along integer directions, applying the physical isometries with a fifth-order rational Taylor rotation and error below $10^{-12}$.
* *Controls.* Exact checks of the four-piece midpoint dissection, the six-piece median dissection, and Patrakeev's disconnected five-piece example (reconstructed exactly from [At26b], parent side 30): the program verifies that the 45 triangles of the example cover the parent with disjoint interiors, that the strip $6<c<12$ separates the prototype, and that the mirror separation used in Proposition 9 fails for this example at two interior points off the mirror. This shows where connectedness enters. An exact enumeration of the 448 assignments of tip and ray labels at the corners finds 424 with a shared tip and ray and 24 with opposite markings, the configuration of Lemma 8.

**Mutation tests.** Each must make the checks fail, and each does: removing the angular root $(36,23,60)$ of family I; replacing a terminal word by the false exclusion of $A$ from $Q$ under the identity (`T0a`) in the sample-path, polynomial, direct and extreme-turn checks; shrinking a chord bound to $10^{-6}$; replacing a one-sided cut by one discarding the whole domain; removing one iterate from a power; replacing the total-scale cap by zero; changing a translation in the five-piece control from 6 to 5; and, for each of the G/H programs, 16 corruptions of two sample roots, and for each family-I program, eleven alterations of a sample root (understated angular distance, invalid transverse bound in `G`, zero chord argument, false one-sided plane, invalid split, impossible point exclusion, invalid angular split index, wrong root, false emptiness, truncation, trailing input). For E, the primary checker rejects a test with incompatible inequalities and the second checker rejects a deleted ordered pair. Every Python driver refuses to run under `python3 -O`.

**What the programs do not check.** They check the finite certificates against the rules of Sections 6, 8 and 9 and Appendices B–E. They do not check the topological and measure-theoretic arguments of Sections 4, 5 and 7, which are proved in the text; the scalar identity scripts only evaluate constants used there.

# 12. Scope and limits

* The theorem concerns connected *open* pieces and, by Corollary 2, closed pieces with connected interiors. Closed connected pieces whose interiors are disconnected, joined only at points, are not covered. Patrakeev's Problem 3 is not addressed.
* The proof is computer-assisted. Its finite part consists of certificates with 124,646,360 terminal nodes in the four families, each checked by two independently written programs; the proof has not been formalised in a proof assistant. The mathematical arguments of Sections 4–9 and the appendices were checked by the author and by independent AI referees (Claude), with each of Lemma 8, Proposition 9, Theorem 14 and Lemmas 15–20 followed line by line, and its constants recomputed, by a referee asked to check only that part; they have not been peer reviewed.
* The certificates for G, H and I are regenerated from construction plans when no cached stream is present. A regeneration on a different compiler or architecture may produce a different stream; the proof refers to the streams with the recorded digests, and an alternative stream is acceptable only after both programs check it in full.
* We read Bonino's notes [Bo] for Proposition 1.9; we did not read Franks's original paper and rely on [Bo] for the attribution. Lemma 13, the only case used, is proved here.
* The manuscripts [YZ26a, YZ26b] and the atlas [At26a, At26b] are unrefereed online sources, cited at fixed commits. Patrakeev's example is checked from the reconstructed coordinates of [At26b].

# 13. AI disclosure

Text and code were produced with substantial help from AI systems; the author directed the work.

# References

[At26a] dtq1997, *polygon-dissection* (atlas of congruent polygon dissections), list of open problems, GitHub repository, commit 8e810ecad860, <https://github.com/dtq1997/polygon-dissection/blob/8e810ecad860ca72449ed6d233bb2cb40adda761/site/data/open_problems.json>

[At26b] dtq1997, *polygon-dissection*, geometry of Patrakeev's five-piece dissection, GitHub repository, commit 8e810ecad860, <https://github.com/dtq1997/polygon-dissection/blob/8e810ecad860ca72449ed6d233bb2cb40adda761/site/data/geometry/triangle-5-patrakeev.json>

[Bo] M. Bonino, *Around Brouwer's theory of fixed point free planar homeomorphisms*, lecture notes, <https://www.math.univ-paris13.fr/~bonino/Grenoble06.pdf> (Proposition 1.9, p. 7).

[Kv16] *Kak razrezat' ravnostoronnii treugol'nik na 5 ravnykh chastei?* (How to cut an equilateral triangle into 5 equal parts?), *Kvantik* 2016, No. 5, p. 7 (in Russian), <https://kvantik.com/issue/pdf/2016-05.pdf>

[Pa17] M. A. Patrakeev, Dissection of an equilateral triangle into five congruent open sets, *Amer. Math. Monthly* 124(6) (2017), 547. doi:10.4169/amer.math.monthly.124.6.547

[YZ26a] yingqi-z20, *congruent-polygon-dissections*, seven-piece triangle manuscript, GitHub repository, commit 20c253e6f6d4, <https://github.com/yingqi-z20/congruent-polygon-dissections/blob/20c253e6f6d43e15033f322436378116d00da147/triangle7/d3.md>

[YZ26b] yingqi-z20, *congruent-polygon-dissections*, ray-marking argument for corner holders, GitHub repository, commit 20c253e6f6d4, <https://github.com/yingqi-z20/congruent-polygon-dissections/blob/20c253e6f6d43e15033f322436378116d00da147/triangle_more/result/partners.md>

# Appendix A. Common certificate conventions

Plane instructions carry $d+1$ integers giving an affine functional $P(v)$ in the order $(1,v)$, with $d=4$ (G) or $6$ (H, I); the coefficient vector has Euclidean norm in $(0,65536]$. `H` sends the closed parts $P\le0$ and $P\ge0$ to its two children, in this order. `Si` subdivides the angular interval of $L_{i+2}$, keeping the whole polytope in each child; a path starts at $1$ and its children are $2p,2p+1$. Root paths are $1$. The initial polytope for each free centre is the triangle $\lambda_l\ge1/20$, with vertices the permutations of $(18,1,1)/20$; the product of two or three such triangles is then clipped by the fixed restrictions. `E` asserts an empty polytope. `C` followed by $3i+j$ asserts $\lambda_j(c_i)>351/500$. `V` gives a point $v_*$ in millionths and checks, with $w_i=c_i(v_*)-O$,
$$4\sum_i\bigl(2\langle w_i,c_i(v)-O\rangle-|w_i|^2\bigr)>1393/1000,$$
which contradicts Lemma 10 because $|c_i-O|^2\ge2\langle w_i,c_i-O\rangle-|w_i|^2$. A root begins with the type (0 for G, 3 for H, 2 for I) and the angle index and path of each variable angle.

# Appendix B. Families G and H

**Letters.** A letter tests a strictly negative barycentric coordinate of $H_{ji}x$; the letters from `a` enumerate the three coordinates for $j=0,3,4$ in G and $j=0,2,3,4$ otherwise (the omitted tests duplicate $j=0$ up to a permutation). In H the extra letter `m` tests $H_{0i}x\notin W$ by strict violation of $2x+y\le1$. The rule `M` uses the following complementary unions (Lemma 11):

| Case | $t$ | $\Sigma$ | $I$ | $J$ |
|---|---|---|---|---|
| G | 0 or 1 | $R$ or $R^2$ | $\{3,4\}$ | $\{3,4\}$ |
| H | 0 | $F$ | $\{2,3,4\}$ | $\{2,3,4\}$ |
| I | 0 | $R$ | $\{1,2,3,4\}$ | $\{0,2,3,4\}$ |
| I | 1 | $R^2$ | $\{0,2,3,4\}$ | $\{1,2,3,4\}$ |

**Pairwise tests.** For proper $H_{ji}$ and a checked bound $d=k/10^6\ge\delta$:

* `Dij` ($i\le2$, $d\le1/6$): since $V_i\in f_iQ$, $H_{ji}V_i\in T$ and $|H_{ji}V_i-V_i|\le1-\lambda_i(H_{ji}V_i)$; Theorem 14 makes $\lambda_i(H_{ji}V_i)-9143/10000-d/2\le0$ necessary.
* `Yij` ($d\le1/2$): checks $|\lambda_l(H_{ji}O)-1/3|<85/1000-d/6$ for every $l$; a vector's norm is at most its largest absolute barycentric difference (Lemma 17(f)), contradicting Lemma 15(a).
* `Gijs` (I only, $d\le0.039$): in two cyclically consecutive coordinates $s$, $l=s+1\bmod3$, the scaled determinant of Lemma 15(d) is an ordinary determinant, and with $D'$ the barycentric differences of $c_j-c_i$ the supremum for the sign with nonpositive coefficient on $\lambda_s(x)$ is at most $\lambda_s(a)|D'_l|+|D'_s|\le(\lambda_s(a)+|D'_l|)^2/4+|D'_s|$. Arguments $k,t$ give a contradiction if $\lambda_s(a)+|D'_l|<t/1000$ and $|D'_s|<0.049-1.2d-t^2/(4\cdot10^6)$.

**Lemma 16 (F2).** *In family G, if $f_4f_3^{-1}$ is a rotation, its smaller angle does not lie strictly between $90^\circ$ and $180^\circ$.*

*Proof.* Let $B'=f_3Q$, $C'=f_4Q$, $E=B'\cup C'$ (invariant under $R$ by Lemma 11). Each piece has a distinguished full tip, from which it lies in a $60^\circ$ sector; $g=f_4f_3^{-1}$ maps tip to tip. Scale so that the maximal radius of $E$ about $O$ is one. *Angle comparison:* if two points of a $120^\circ$-orbit at radius $\rho>0$ lie in one piece, its tip has radius at least $\rho$, since from any point strictly inside the circle the chord between them subtends more than $60^\circ$ (for a noncollinear viewpoint, extend the ray from one endpoint through it; the angle is an exterior angle exceeding an inscribed angle of $60^\circ$ or $120^\circ$; a collinear viewpoint lies between the endpoints). So an outer triple places a tip on the outer circle. Choose the $120^\circ$-orbit of such an outer tip; exchange the pieces if needed so that $B'$ holds two of its points and $C'=gB'$. Orient so that $g$ has positive angle $\theta$, $90^\circ<\theta<180^\circ$, and let $R$ be the positive $120^\circ$ turn.

*Case $gO\neq O$.* Write $gx=Lx+v$, $u=g^{-1}O$, so $v=-Lu$, $|u|=|v|=t>0$, $B'\subseteq\{|x-u|\le1\}$, $C'\subseteq\{|x-v|\le1\}$. Neither piece holds an entire outer triple (the three scalar products with a fixed vector sum to zero, while membership needs scalar product at least $t^2/2$). Label the triple $p$, $q=Rp$, $s=Rq$ with $p,q\in B'$, $s\in C'$, $p$ at angle $0$; one of the three points is a tip. Then $\arg u=30^\circ+\beta$, $\arg v=-30^\circ-\lambda$, $\epsilon=120^\circ-\theta=\beta+\lambda$, with $\beta,\lambda>0$ (from $q\cdot u>0$ and $s\cdot v>0$, which also give $\theta<120^\circ$) and $\epsilon<30^\circ$. Moreover $q\notin C'$, since $q\cdot v=t\cos(150^\circ+\lambda)<0$, and $s\notin B'$ by the labelling. Put $z_1=R^{-1}gq$, $z_2=g^{-1}s\in E$. Then $|z_1|^2=1+t^2-2t\sin\beta$, $|z_2|^2=1+t^2-2t\sin\lambda$, and
$$\begin{array}{c|cc}&z\cdot v&Rz\cdot u\\\hline z_1&-t\sin(60^\circ-\beta)-t^2/2&t\cos(210^\circ-2\beta-\lambda)+t^2\cos(60^\circ+\epsilon)\\ z_2&t\cos(150^\circ+\beta+2\lambda)+t^2\cos(60^\circ+\epsilon)&-t\sin(60^\circ-\lambda)-t^2/2\end{array}$$
Both cosines multiplying $t$ are at most $-\sqrt3/2$, both sines exceed $1/2$, and $\cos(60^\circ+\epsilon)\le1/2$; so $|z-v|^2,|Rz-u|^2>1$, i.e. $z_1,z_2\notin C'$ and $Rz_1,Rz_2\notin B'$. Hence $z_1,z_2\in B'$, $Rz_1,Rz_2\in C'$. They lie in one $60^\circ$ sector with vertex $q$: if $q$ is the tip of $B'$ or $s$ the tip of $C'$, use that sector (pulled back by $R$ in the latter case); otherwise $p$ is a tip, and the inequalities $p\cdot u=t\cos(30^\circ+\beta)>t/2$ (respectively $p\cdot v>t/2$) show the other tip has smaller radius than both $z_i$, so the other piece cannot hold two points of a triple through $z_i$, giving $R^{-1}z_i$ in the piece whose tip is $p$; rotate that sector by $R$. With $h=R^{-1}g$, $z_1=hq$ and $z_2=h^{-1}q$; nonzero displacements from $q$ would subtend $180^\circ-\epsilon>60^\circ$. So $gq=s$. Near $q$ and $s$ only $B'$ and $C'$ respectively occur, so both $R$ and $g$ map the germ of $E$ at $q$ onto its germ at $s$, and $E$ is invariant near $q$ under the nonidentity turn $h$ about $q$. A point $q+w\neq q$ of $E$ near $q$ exists; each iterate $w'$ of $w$ satisfies $q\cdot w'\le-|w|^2/2$ (it stays in the unit disk), but the average of the rotated vectors tends to zero. Contradiction.

*Case $gO=O$.* At most twelve points of $E$ lie on the outer circle (each piece has at most two outer triples: either its tip is in the triple, or the two points are the other intersections of its sector rays with the circle). Let $\phi$ be the indicator of $\operatorname{int}B'$ and $\Delta(x)=\phi(x)-\phi(Rx)$. At points avoiding the boundaries of $B',C'$ and their images under the countable group generated by $R,g$ (a dense set, by Baire), $\Delta(gx)=-\Delta(x)$, by subtracting the covering equations of $E$ at $gx$ and $gRx$. If $\Delta\neq0$ at such a point, its whole orbit lies in $E$. For $g$ of odd order the sign rule is impossible; if the order is divisible by three, a power of $g^2$ is $R$, forcing $\Delta$ constant on a triple, hence zero. Otherwise the order $m$ is even, prime to three and greater than four, giving $3m>12$ distinct angles, and infinite order gives arbitrarily many; so such points cannot accumulate at the outer circle (thirteen distinct limit points of $E$ there would arise). Hence $\Delta=0$ on a dense set in an outer annulus, and $B'$ agrees with $RB'$ there, as does $C'$. Both tips lie on the circle, so each piece has three rotated tip contacts there, accessible through its interior. If $\theta=120^\circ$ then $g=R$ and the two pieces agree in the annulus, impossible. Otherwise the two triples alternate on the circle; joining two contacts of each piece, in alternating order, by polygonal arcs in the corresponding connected open interiors inside the open unit disk, the arcs must cross by the Jordan curve theorem, contradicting disjointness. $\square$

**Lemma 17 (orbit and moment tests in G).** *In family G let $p$ and $2O-p$ be the centres of $f_3Q,f_4Q$, $v_p=p-O$, $b=f_3A$, $c=f_4A$, $g=f_4f_3^{-1}$ and $\sigma^2=\frac1{12}-\frac35|m-O|^2-\frac25|v_p|^2$.*

*(a) If $g$ reverses orientation, then $v_p\neq0$ and either $g$ is the reflection in a line through $O$ with $L v_p=-v_p$ (reflection branch), or $g$ is a glide reflection along a line through $O$ with $gO-O=-2v_p$ (glide branch). In the reflection branch the two connected interiors lie in opposite open half-planes, $|v_p|\ge M/2>43/1000$, and for every affine $\ell$ with $\ell(p)\ge\ell(O)$, $\ell(f_3y)\ge\ell(f_4y)$ for $y\in Q$ (reversed if $\ell(p)\le\ell(O)$).*

*(b) In the glide branch $|b-c|>r=\max(|b-O|,|c-O|)$.*

*(c) In the glide branch, for every proper relative motion between distinct placements with $\delta\le1/20$ and centroid distance $d$, $\frac1{1600}\le(1.001)^2\bigl(d^2\frac{\sigma^2+|v_p|^2}2+\frac{\delta^2}4\sigma^2\bigr)$; consequently, if $|v_p|<0.040$, none of the following holds simultaneously: $(\delta\le0.015,d\le0.120)$, $(\delta\le0.015,d\le0.124,|m-O|\ge0.090)$, $(\delta\le0.030,d\le0.116)$, $(\delta\le0.030,d\le0.121,|m-O|\ge0.090)$, $(\delta\le0.050,d\le0.115)$.*

*(d) If some barycentric coordinate is at least $a\in[0,1/3)$ on $f_3Q\cup f_4Q$, then with $s=1-3a$: $s^2\ge2/5$ and $\frac1{12}-\frac35|m-O|^2\le\sigma^2+|v_p|^2\le\frac52\bigl(\frac{s^4}{12}-0.068(s^2-\frac25)^2\bigr)$.*

*(e) If $g$ is a rotation by $\theta$, $|v_p|^2\le|\cos\theta|\sigma^2$; the outer radius $r$ of $E$ satisfies $\operatorname{diam}Q\ge\sqrt3r$ and is attained at $b$ or $c$.*

*(f) For an oblique displacement $(x,y)$, $\frac{\sqrt3}2\max(|x|,|y|,|x+y|)\le\|(x,y)\|\le\max(|x|,|y|,|x+y|)$; and $\|(x,y)\|<r$ if $\max(|x-y|,|2x+y|,|x+2y|)<1.93r$ and $\max(|x|,|y|,|x+y|)<1.114r$.*

*Proof.* (e) and the complex-moment identity: in complex coordinates centred at $O$, the parent and the three corner pieces have zero mean complex square by rotation, so $2v_p^2+\tau+\tau'=0$ with $\tau,\tau'$ the centred complex second moments of the last two pieces, $|\tau|\le\sigma^2$. A rotation gives $\tau'=e^{2i\theta}\tau$, hence $|v_p|^2\le|\cos\theta|\sigma^2$; a reflection $z\mapsto u\bar z$ gives $\tau'=u^2\bar\tau$, hence $v_p=\pm u\bar v_p$. The radius statement: the orbit of a farthest point gives three points at $120^\circ$; two lie in one piece, giving $\operatorname{diam}Q\ge\sqrt3r$, and the angle comparison of Lemma 16 puts a tip on the outer circle. (a) $gO-O=-v_p-Lv_p$ and $Lv_p=\pm v_p$. If $Lv_p=-v_p$, $g$ is a reflection through $O$ and the connected interiors lie in opposite half-planes; $v_p=0$ is impossible since the centroids are strictly on opposite sides. The probability within distance $h$ of the axis is at most $h/M$ (a parallel section of $T$ has length at most one), giving $|v_p|\ge M/2$. If $Lv_p=v_p$ it is the glide case. (b) In coordinates with $g(x,y)=(x+t,-y)$, $t>0$, outer points of $B'$ have $x\le-t/2$ and of $C'$ have $x\ge t/2$. At least one tip is outer. If both are, $c=-b$. Otherwise suppose $b$ is the only outer tip; $B'$ holds a second point of its triple, and the formula for the $x$-coordinate under a $120^\circ$ turn gives $-b_x/2-\sqrt3|b_y|/2\le-t/2<0$, so $2|b_y|>r$, and the displacement $c-b$ has transverse component $2|b_y|$. (c) With $W$ the centred distribution, the two copies are $W+v_p$ and $\bar W-v_p$ (real axis along the glide). With $m_{jk}=\mathbb E[W^j\bar W^k]$, vanishing of the summed moments $z^j\bar z^k$ for $j-k\not\equiv0\pmod3$ (degrees two and three, and the imaginary parts of the degree-four moments $(4,0)$ and $(3,1)$ for the last two identities) gives $2\Re m_{20}+2v_p^2=0$, $\Re m_{21}=0$, $v_p\Im m_{20}=0$, $v_p\Im m_{30}=0$, $v_p(\Im m_{30}+3\Im m_{21})=0$, so $m_{21}=0$, $m_{20}=-v_p^2$: $W$ is uncorrelated with $|W|^2$ and its largest directional variance is $(\sigma^2+|v_p|^2)/2$. Expanding $Z$ of Lemma 15(c) about the centroid gives a linear term with coefficient norm $(\alpha/\delta)d$ and a quadratic term $\alpha|X-a|^2/2$, uncorrelated, with $\operatorname{Var}|X-a|^2\le\mathbb E|X-a|^2\le\sigma^2$ (as $|X-a|\le\operatorname{diam}Q<1$), and $\alpha/\delta<1.001$; substitute $\sigma^2+|v_p|^2=\frac1{12}+\frac35(|v_p|^2-|m-O|^2)$ and $\sigma^2\le\frac1{12}$. (d) $E$ lies in a concentric triangle $K$ of side $s$, of area $A_0s^2$ ($A_0=\sqrt3/4$); mass $2M$ requires $s^2\ge2/5$. The integral of squared radius over $K$ is $A_0s^4/12$; area on $K$ minus the summed measure is a positive measure of mass $A_0(s^2-2/5)$ and density at most one, whose squared-radius integral is at least (mass)$^2/(2\pi)$; subtract, divide by $2M$, and use $\sqrt3/(8\pi)>0.068$. (f) Expand $x^2+xy+y^2$ separately for $xy\ge0$ and $xy\le0$, and complete squares. For the sufficient condition, the six quantities ($|x-y|,|2x+y|,|x+2y|$ halved, and $|x|,|y|,|x+y|$ times $\sqrt3/2$) are absolute projections on six lines spaced by $30^\circ$, one of which is at least $\cos15^\circ\|(x,y)\|$. $\square$

**G-specific rules.** `B` (proper $g$) verifies $\cos\theta<0$ and $\sin\theta\neq0$ on the whole box, contradicting Lemma 16. `Zl` (opposite parities) branches into the glide, the reflection with $\lambda_l(p)\ge1/3$, and the reflection with $\lambda_l(p)\le1/3$ (exhaustive by Lemma 17(a)). In the reflection branches the letter `j` tests strict positivity of $\frac e2(\lambda_l(H_{4i}x)-\lambda_l(H_{3i}x))$, $e=\pm1$, which is nonpositive on $f_iQ$. `Qk` restricts by expressions that must vanish: $(-1)^k\bigl(\lambda_{\lfloor k/2\rfloor}(gO)-\frac13+2\cdot\mathbf 1_{\rm glide}(\lambda_{\lfloor k/2\rfloor}(p)-\frac13)\bigr)$ for $0\le k<6$, and $-e(\lambda_l(p)-\frac13)$ for $k=6$. Terminal `F` with arguments $t,j,k,n$: $t=0$ (reflection) checks $|\lambda_h(p)-1/3|<0.043$ for all $h$, contradicting $|v_p|>0.043$; $t=1$ (glide) checks that all absolute barycentric differences of $b,c$ are below $0.86(-1)^k(\lambda_{\lfloor k/2\rfloor}(f_jA)-\frac13)$, so $|b-c|<|f_jA-O|$ (as $0.86<\sqrt3/2$), contradicting Lemma 17(b); $t=2$ checks $\lambda_j(f_iV_h)>k/1000$ for $i=3,4$ and all vertices, $|m-O|<n/1000$, and $\frac1{12}-\frac35(n/1000)^2>\frac52(s^4/12-0.068(s^2-2/5)^2)$ with $s=1-3k/1000$, contradicting Lemma 17(d); $t=3,4,5$ (glide, proper motion from $j\in\{0,1,2\}$ to 3, $|v_p|<0.040$) use the five rows of Lemma 17(c), with distances certified by Lemma 17(f).

# Appendix C. Family E

**Coordinates and comparison motions.** $A=(0,0)$, $B=(1,0)$, $C=(0,1)$ in the oblique basis; $f_0=I$, $f_1(x,y)=(1-x-y,x)$, $f_2(x,y)=(x,1-x-y)$, and $Q\subseteq V$ (Proposition 9). The vertices $(0,0),(1/2,0),(1/3,1/3),(0,1/2)$ of $V$ lie on the circle of centre $b_V=(1/6,1/6)$ and radius $1/(2\sqrt3)$. Let $\rho(x,y)=2|x-y|/\sqrt3$. Each barycentric coordinate is 1-Lipschitz for $\rho$, and so are $D_1(z)=\frac47(1-2z_1-z_2)$ and $D_2(z)=\frac47(1-z_1-2z_2)$. For $j=3,4$ choose a comparison motion $g_j$ with a nearby linear part (below) and $g_j(b_V)=f_j(b_V)$; then $\rho(g_jy,f_jy)\le e_j$ on $V$ and $\le\frac54e_j$ on $b_V+\frac54(V-b_V)$, since a change of angle $\gamma$ moves a vector of length $d$ by $2d|\sin(\gamma/2)|$. For $j\le2$, $g_j=f_j$ and $e_j=0$. Since $A\in Q$, $g_jA=(1+3e_j)u_j-e_j(1,1)$ with $u_j\in T$; the four parameters $u_3,u_4$ range over $T\times T$, with no relation between the two translations.

**Angles.** In a $60^\circ$ sector use $U(r)=\begin{pmatrix}a&-b'\\b'&a+b'\end{pmatrix}$ with $a=(1-r^2)/d(r)$, $b'=(2r+r^2)/d(r)$, $d(r)=1+r+r^2$. The absolute half-angle sine between $U(r)$ and $U(t)$ is $\sqrt3|r-t|/(2\sqrt{d(r)d(t)})$, so an error $e$ in $\rho$ suffices if $3e^2d(r)d(t)\ge(r-t)^2$, tested at both endpoints. The intervals have endpoints $0,64,131,202,283,367$ thousandths and representatives $1/33,2/21,8/49,6/25,9/28$, covering up to $30^\circ$ (at the last endpoint $b'\ge a$); the five images $ZU(r)^{-1}$, with $Z(x,y)=(-y,x+y)$ the $60^\circ$ rotation, cover the other half. Multiplying by $Z^s$ on the left and $S^{d}$ on the right ($S(x,y)=(y,x)$) gives indices $60d+10s+k$ covering every orthogonal map. Each $e_j$ is the least positive multiple of $1/1000$ meeting the endpoint inequality; all are at most $19/1000$. Exchanging $f_3,f_4$, and reflecting by $F$ and renormalising (which restores the three corner maps, since $Ff_1=S$, $FS=f_1$, $Ff_2S=f_2$, and sends $\theta\mapsto120^\circ-\theta$, i.e. $k\mapsto9-k$, $s\mapsto1-s$ mod 6), reduce the ordered pairs to the 3,660 lexicographically least representatives; the second checker expands them to all $120^2$ ordered pairs.

**Strict tests.** For a point $y$ let $K(y)$ be the eleven scalars $T(y)$, $T(g_3y)+e_3\mathbf 1$, $T(g_4y)+e_4\mathbf 1$, $D_1(y)$, $D_2(y)$ (letters `a`–`k`), nonnegative on $Q$, and $H_i(x)=K(g_i^{-1}x)+e_i\mathbf 1$, nonnegative on $f_iQ$. *Mirror rule `M`:* mirror $0$ is $f_2$ (exchanging placements 0 and 2) and mirror $1$ is $S$ (exchanging 1 and 2); mirror $d$ preserves the union of the pieces $J_d=\{1-d,3,4\}$ (Lemma 11). At $x=Lg_iA$, with $L$ the mirror and $i\in J_d$, the specified entries of $H_j(x)$ for $j\in J_d$ must each be below $-e_i$; this excludes $Lf_iA$ from all three pieces though $f_iA$ lies in their union. *Point rule `W`:* $T(x)>0$ and one exclusion per $i$. A single letter requires an entry of $H_i(x)$ to be negative; `X` with $h\neq k$, $s$ and four letters sets $Z'=g_k^{-1}g_hg_i^{-1}x$, $X'=g_sZ'$, $m'=e_i+e_h+\frac54(e_k+e_s)$, requires $Z'$ strictly inside $b_V+\frac54(V-b_V)$ when $k$ or $s$ is $3$ or $4$, all entries of $T(X')$ above $m'$, and the indicated entry of $H_j(X')$ below $-m'$ for the four $j\neq s$. If $x=f_iy$, $y\in Q$, and $z=f_k^{-1}f_hy$, then $\rho(z,Z')\le e_i+e_h+\frac54e_k$ and $\rho(f_sz,X')\le m'$, so $f_sz$ is interior and covered only by $f_sQ$ near it, a contradiction as in Lemma 12.

**Replay.** At fixed comparison angles all requirements are strict affine inequalities in $u_3,u_4$ and $x$, so Lemma 19 applies. The free point is eliminated by cone duality: for rows $n_j\cdot x+c_j>0$ ($n_j\in\mathbb R^2$, $c_j$ affine in the parameters), it suffices that $\sum\lambda_jc_j>0$ for each extreme nonnegative dependence $\sum\lambda_jn_j=0$ normalised to sum one; these are single zero normals, opposite pairs, and triples whose cyclic determinants have one strict sign, with the absolute cyclic determinants as coefficients. The primary checker uses intervals with endpoints in multiples of $2^{-32}$, rounds final coefficients down to multiples of $2^{-14}$, and keeps all integers within signed 128 bits (split coefficients of norm at most $2^{13}$; homogeneous vertices bounded by $2^{52}$; crossing numerators below $2^{122}$; triple coefficients below $2^{69}$; dot products below $2^{124}$; angular denominators at most 4,000). The second checker uses integer units of $1/M'$ with $M'=21000\cdot2^{36}$, subtracts 128 units from each coefficient estimate to cover evaluation errors, rounds to multiples of $2^{-25}$, and accepts a floating-point proposed point only after rounding it to denominator $2^{36}$ and checking every inequality in integers.

# Appendix D. Error estimates near five symmetries

**Initial cuts.** At the root use caps $c_i=\gamma$. Apply (5) to $C$ with $i=2$, $h=1$, $z=0$; its images under all $H_{j2}$ lie in $T$. Replacing $L(b)$ by $I$ and the integral by $Jw_1$ costs at most $\sqrt3|b|\|t_2\|+\frac32|b||\Delta|$ in Euclidean norm, with $\|L(b)-I\|\le\sqrt3|b|$. On zero-sum triples $\|z\|^2=\frac12\sum_kz_k^2$ and $\|z\|\le|z|_\infty\le\frac2{\sqrt3}\|z\|$. Hence for $j\neq2$ each component $k=0,2$ of $t_j-t_2+(A_j-A_2)Jw_1$ is at least $-2D_{j2}(u_2+v_2+a_2+a_j)$, where $D_{ji}$ is the largest absolute difference of numbers in the signed intervals $d_j\eta_j[0,c_j]$ and $d_i\eta_i[0,c_i]$. These eight weak inequalities cut the simplex at the start.

**Propagation.** Along a word store a nominal displacement $z_0$, linear coefficients $G_l$ in the unsigned turns $b_l$ and a bound $E$ on $\frac2{\sqrt3}$ times the norm of the remainder; start with the test displacement, $G=0$, $E=0$, signs $q_l=d_l\eta_l$. For $H_{ji}$ set $z_0'=t_j+z_0-t_i+\Delta Jw_h$, $G_l'=G_l+q_l(\mathbf 1_{l=j}-\mathbf 1_{l=i})(J(z_0-t_i)-\frac32\Delta w_h)$, and increase $E$ by
$$2D\sum_lc_l|G_l|_\infty+D^2\bigl(1.734\,|z_0-t_i|_\infty+|\Delta|\mathbf 1_{h\neq0}\bigr),\qquad D=D_{ji}, \tag{6}$$
since the remainder of $L(b)$ through degree one has norm at most $\frac32b^2$, and under the integral it costs at most $\frac{\sqrt3}2b^2|\Delta|\|w_h\|$. Parent turns in `M` permute components. For a required sign $r$ in component $k$ the lower bound is $r(z_0)_k-\sum_lc_l\max(0,-r(G_l)_k)-E$; inside tests require strict positivity of both non-anchor components; for the anchor add $1/\sigma\le1/s$ (that is $50/9$, or $1000/143$ in Computational result 22).

**Rules.** Direct exclusions, `X` (with $x'=H_{lk}H_{hi}x$) and `M` (with $G\in\{R,R^2\}$, $t\in\{0,1\}$, $Gf_tQ=f_{1-t}Q$, and $G\bigcup_{j\neq t}f_jQ=\bigcup_{j\neq1-t}f_jQ$ by Lemma 11) are those of Lemma 12; `T` excludes index $0$ at $A$ or $2$ at $C$; `W` excludes all five indices at a point $V_k+sz$ in $\operatorname{int}T$. At most two nested `X` or `M` instructions occur on a path, so at most five relative motions.

**Coupled turns.** In Computational result 22 all three signs $d_i\eta_i$ are $-1$. In a cell $K$ put $c_i=\min(\gamma,\sigma\max_Ka_i)$ and $d_{ij}=\min(c_i,\sigma\max(0,\max_K(a_i-a_j)))$; then $b_i-b_j\le d_{ij}$ and the relative angle parameter is bounded by $D_{ji}=\max(d_{ij},d_{ji})$. For the adverse linear contribution $\sum_iw_ib_i$, pairing part $h\le\min(w_i,-w_j)$ of a positive with a negative coefficient gives $w_ib_i+w_jb_j\le hd_{ij}+(w_i-h)c_i$, saving $h(c_i-d_{ij})$ against $\sum c_i\max(w_i,0)$. One program pairs greedily by largest saving per unit; the other splits the single member of the smaller sign group between the other two in either order; the minimum with the unpaired bound is valid. Because the actual turns are fixed, the difference bounds hold at every vertex of the affine extension, and Lemma 19 applies.

**Exact verification.** Both programs start with the nine unit vectors and keep all incidences and rational vertices (Lemma 20; homogeneous edge rank seven). For the terminal test they round the vertex coordinates down on grids of denominator $10^{12}$ and $2^{42}$ respectively; caps are rounded up on grids $10^9$ and $2^{31}$; replacing a vertex by its rounded vector changes each of at most five steps by less than $8/B$, so $47/B$ bounds the extra component error, and the programs require a strict excess of $200/B$ and $128/B$. Integer sizes: rows of norm at most $2^{15}$ (resp. $2^{14}$), reduced vertex entries below $2^{101}$ (resp. minors at most $2^{112}$), displacement components at most 40 initially, growing by at most six per step, doubled derivative components below 1600, and all products for (6) below $10^{36}$ in signed 128-bit arithmetic.

# Appendix E. Family I, and the arithmetic of the covering programs

**E.1 Instantiation.** $c_0=m$, $c_1=Rm$, $c_2=q$, $c_3=p$, $c_4=5O-m-Rm-q-p$; each centre has barycentric coordinates at least $1/20$; $\theta_2\in[0^\circ,60^\circ]$ with both parities (indices $0,\dots,5$ and $36,\dots,41$), and unordered pairs of the 72 indices for $L_3,L_4$. The rules are those of Sections 6–8 and Appendix B (direct letters, `X`, `P`, `M`, `W`, `T0`, `T2`, `A`, `D`, `Y`, `G`, `C`, `V`); the half-triangle, threefold-union and glide alternatives are not used.

**E.2 The rule `L`.** Require initial index 36 (the positive side of $S$, $P_2=S$) and the last two indices from two different pairs, in order, among $\{23,24\}$, $\{47,48\}$, $\{59,60\}$, the negative and positive sides of the symmetries with codes $2,4,5$. Let $b_i^+$ be trapezoidal upper bounds on the unsigned increments divided by $\sqrt3$ (on $[0,b']$ for an even sector, $[a',1]$ for an odd sector). Require
$$b_i^+\le\gamma,\qquad\sigma-3+\sum_{i=2}^4\bigl(\lambda_{P_i(0)}(f_iA)-b_i^+\bigr)>0,$$
which give $b_i\le\gamma$ and $s<\sigma$. For indices $(23,60)$, $\gamma=0.014$ and $\sigma=0.143$ (Computational result 22, so $\sigma-3=-2857/1000$); for the other eleven choices $\gamma=0.0135=27/2000$ and $\sigma=0.18=9/50$ (Computational result 21). The changed constants occur only in group 36.

**E.3 Arithmetic of the G/H/I programs.** The forward program uses dyadic intervals with denominator $2^{39}$ and outward rounding for midpoint matrices, angle bounds and coefficients; for the nominal row and the three scaled derivative rows it uses lower endpoints and allows for the interval widths; vertex coordinates are rounded down with denominator $2^{31}$ and the corresponding coefficient sums divided by $2^{31}$ are added to the allowance; it subtracts the remainder in (4) and requires strict positivity. The reverse program truncates the pulled-back scalar on a grid of $1/B_*$, $B_*=3\cdot2^{43}$, with bounds $h_i$ rounded up to multiples of $1/Q_*$, $Q_*=2^{39}$, each below $1/10$. A word path has at most 13 links, hence at most 26 orthogonal factors and 27 evaluations on points of $T$; covector truncation costs at most $2/B_*$ per step in dual norm, so at most $52/B_*$, and including scaled derivatives at most $\frac{27}{B_*}(53+52\sqrt3\cdot2.6+0.3)$ since $\sum|k_i|h_i\le2.6$. The program allows $200000/B_*$ in addition to the rounded-up Taylor remainders, $40/B_*$ per combination operation, and the parameter rounding with denominator $2^{38}$. Chord tests reserve at least $6/Q_*$ and `B` reserves $10/Q_*$ for rounding. Vertex enumeration: by the coefficient norm bound all minors are at most $2^{96}$, sums fit in signed 128 bits, reduced homogeneous denominators are checked to be at most $2^{96}$, row evaluations are below $2^{115}$, and crossings use a guarded 128-bit or a 256-bit computation. Angular denominators in $r$ are at most $1000\cdot2^{15}$, midpoint matrix denominators below $2^{54}$, forward interval endpoints below $2^{59}$ grid units, reverse pulled-back coefficients below $16B_*$ (checked at each step), and the full sum over 27 evaluations below $2^{63}$.

# Appendix F. A worked example (illustrative)

Write points of $T$ in barycentric coordinates $(a,b,c)$. Consider the five isometries

| Copy | image of $(a,b,c)$ |
|---|---|
| 0 | $(a,b,c)$ |
| 1 | $(c,a,b)$ |
| 2 | $(a-1/2,\,c,\,b+1/2)$ |
| 3 | $(b+1/3,\,c,\,a-1/3)$ |
| 4 | $(c,\,b+1/3,\,a-1/3)$ |

(each permutes coordinates and adds a zero-sum triple). Copies 0 and 1 differ by a $120^\circ$ rotation, and copy 2 sends the midpoint of $AB$ to $C$, as in family I. At $z=(2/7,2/7,3/7)$ every proposed holder $i$ has a test copy $j$ for which $H_{ji}z$ has a negative coordinate:

| holder $i$ | test copy $j$ | negative coordinate of $H_{ji}z$ |
|---:|---:|---|
| 0 | 2 | $a=-3/14$ |
| 1 | 2 | $a=-3/14$ |
| 2 | 0 | $b=-1/14$ |
| 3 | 0 | $b=-1/21$ |
| 4 | 0 | $b=-1/21$ |

So $z$ lies in no piece: the word `Wddbbb`. With reference point $m=(2/3,1/6,1/6)$, if each centre $c_i=f_i(m)$ moves by at most $1/100$ and each $L_i$ by at most $1/100$ in operator norm, $H_{ji}z=c_j+L_jL_i^{-1}(z-c_i)$ moves by at most $4/100$, and each barycentric coordinate (gradient norm $2/\sqrt3$) by at most $8/(100\sqrt3)<1/21$; so the same five negative coordinates exclude a whole neighbourhood of placements. This example illustrates the tests and is not used in the proof.
