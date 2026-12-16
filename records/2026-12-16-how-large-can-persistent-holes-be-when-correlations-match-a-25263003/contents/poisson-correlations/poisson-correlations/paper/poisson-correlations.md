---
title: "How large can persistent holes be when correlations match a Poisson process through fixed order?"
author: "Aditya Reddy Pullagurla · decomposition.ai"
date: "16 December 2026 · Preprint, not peer reviewed"
geometry: "margin=1in"
fontsize: 11pt
header-includes: |
  \usepackage{microtype}
  \usepackage{mathtools}
  \usepackage{float}
  \floatplacement{figure}{H}
  \floatplacement{table}{H}
  \setlength{\emergencystretch}{2em}
  \newcommand{\R}{\mathbb R}
  \newcommand{\E}{\mathbb E}
  \newcommand{\PP}{\mathbb P}
  \newcommand{\Cech}{\mathcal C}
  \newcommand{\VR}{\mathcal R}
  \newcommand{\dd}{\,{\rm d}}
  \newcommand{\dist}{\operatorname{dist}}
  \newcommand{\diam}{\operatorname{diam}}
  \newcommand{\vol}{\operatorname{vol}}
  \newcommand{\eps}{\varepsilon}
  \newcommand{\Z}{\mathbb Z}
---

# Abstract

Consider the largest death-to-birth ratio of a hole in a stationary point pattern. In a cube of volume $n$, with finite range of dependence and Poisson correlations through any fixed order $k\ge2$, the sharp scale in homology degree $1\le j<d$ is $n^{1/(d(k-1)+j)}$. For Poisson points themselves, Bobrowski, Kahle and Skraba found the smaller order $(\log n/\log\log n)^{1/j}$. We characterize the possible joint laws at the sharp scales, simultaneously for Čech and Vietoris--Rips persistence. After taking the corresponding powers, the laws are asymptotically those of independent vector maxima divided by $n$. The admissible vectors satisfy a tail bound and two geometric inequalities per degree. Conversely every such law is realizable, even with isotropy. The proof localizes deaths that may have distant fillings, prescribes birth and death by separate convex shapes, and compensates the change in correlations. The arguments are analytic. Exact finite checks illustrate the construction.

# 1. Holes and spatial correlations

A ring in a particle image can be large compared with the gaps between successive particles. As equal balls grow around the points, the ring closes early and fills late. The ratio of the two radii measures its prominence without choosing units. If the image agrees with a homogeneous Poisson process in its density and all pair statistics, how large could such a ratio be?

In the plane, even assuming independence beyond a fixed distance, the largest ratio can grow on the scale $n^{1/3}$ in an area $n$. Matching triples as well lowers the sharp scale to $n^{1/5}$. In three dimensions there is a further question. Do the largest loops and the largest voids tend to occur together? At the sharp scales every dependence allowed by a multivariate extreme-value law can occur between the two Čech maxima. This remains true for any fixed finite number of matched correlations.

![Schematic construction for Theorem 1. A small opening controls when a loop is born. The large body controls when it dies. The script shows a coarse planar sample of the shape in Section 5 at two radii, omitting random motion, and the continuous body with its unit inball.](figures/patch.pdf){width=98%}

There is a restriction when the *same* hole measurement is made by two methods. A Čech simplex records a common intersection of balls. A Vietoris--Rips simplex, called Rips below, needs only pairwise intersections. Even taking the largest ratio separately for each method, geometry places the two maxima in a specific interval relative to each other. The shapes in Figure 1 can vary the birth and death scales separately and realize the entire interval.

## 1.1. Relation to earlier work

Bobrowski, Kahle and Skraba [1, Theorem 3.1] obtained the Poisson order in Table 1. They related long persistence to component size [1, Lemma 4.1] and used a discretized cube boundary to produce large ratios [1, Section 5]. We use both ideas. Bobrowski and Skraba [2, Theorem 3.1] obtain a limiting constant for Čech extremes, including the homogeneous cube with binary coefficients. Scaling the unit cube of mean count $n$ to volume $n$ leaves all ratios unchanged. Chenavier and Hirsch [5] studied extremes of lifetimes, and Hirsch, Lundbye and Otto [6] developed Poisson approximations for long-lived cycles in Poisson input. We change the input law subject to prescribed moment measures.

\begingroup\small

| Source | Setting | Extreme persistence |
|:-------|:---------------------|:----------------------|
| [1] | Homogeneous Poisson cube, both filtrations | Order $(\log n/\log\log n)^{1/j}$ for ratios |
| [2] | Includes the homogeneous Poisson cube, Čech, binary coefficients | Limit after division by this scale |
| [6] | Includes Poisson on a flat two-dimensional torus | Poisson approximation for centres of long-lived features |
| Theorem 1 | Finite dependence range, bounded order-$k$ density | Upper scale $n^{1/h_j}$ and reduction to independent maxima |
| Theorem 1 | Isotropy and Poisson correlations through $k$ can both be imposed | Attainment and characterization of joint laws at that scale |

Table: Earlier problems and the two directions of Theorem 1. Here $h_j=d(k-1)+j$. The last row is an existence statement under the range condition.

\endgroup

The realizability of prescribed correlations is a truncated moment problem [3]. A related question asks which events in a discrete system are determined by limited independence [4]. Our local change of law controls densities even very near the diagonal, where the extreme configurations are concentrated.

The reduction to independent maxima is related to phantom distribution functions for stationary fields [7]. We use weak approximation at stated scales, allow atoms, and approximate a vector of topological observables. The spectral description of max-stable laws is classical [8]. Our question is which laws are realized by spatial patterns with the specified correlations. The regular simplex threshold on a sphere also has a history in Rips theory [9, Section 2.9]. We give the geometric argument needed here in the Euclidean distance convention.

A search dated 16 December 2026 covered extreme cycles, spatial correlations, realizability, and approximation of dependent maxima. The accompanying note lists sources and access limits. We make no priority claim.

# 2. Statements and examples

Let $X$ be a stationary simple locally finite point process on $\R^d$, $d\ge2$. Finite range means that restrictions to Borel sets at distance greater than some fixed $L<\infty$ are independent. This implies independence for any finite collection of mutually separated sets, by grouping them. The factorial moment measures are given, for nonnegative Borel functions, by
$$
 \int f\dd\alpha_r=\E\sum_{x_1,\ldots,x_r\in X}^{\ne} f(x_1,\ldots,x_r)
$$
with ordered distinct entries. Write $dx^r$ for product Lebesgue measure. Matching Poisson correlations through $k$ means $\alpha_r=dx^r$ for $1\le r\le k$.

Fix a coefficient field. Use the sample in $W_n=[0,n^{1/d}]^d$. Write $\Cech_b$ for the nerve of the closed radius-$b$ balls, and $\VR_b$ for the clique complex on edges of length at most $2b$. Use $F$ for either filtration. Let $M_j^F(n)$ be the largest death/birth ratio of a positive-length interval in degree $j$, zero if there are none. By interval decomposition it is also the supremum of $D/b$ for $0<b<D$ such that the homology map from $F_b$ to $F_D$ has nonzero image. For any such map it suffices to take a single contributing component at birth.

Put $p=d-1$, fix an integer $k\ge2$, and write
$$
 h_j=d(k-1)+j,\quad u_j=\sqrt{\frac{2j}{j+1}},\quad
 Y_n=\left(\frac{M_j^{\Cech}(n)^{h_j}}n,\frac{M_j^{\VR}(n)^{h_j}}n\right)_{j=1}^p.
$$
Let $K$ be the cone of nonnegative vectors $z=(c_j,r_j)_{j=1}^p$ with
$$
 c_j/u_{j+1}^{h_j}\le r_j\le u_j^{h_j}c_j .
$$
Write $|z|$ for maximum coordinate on this vector space. For vectors in Euclidean geometry we use the Euclidean norm. Say that a law on $K$ is admissible if its vector $Z$ satisfies
$$
 \sup_{s>0} s\,\PP\{|Z|>s\}<\infty .
$$
Let $\vee$ denote coordinatewise maximum. Two sequences of laws are called asymptotically equal here if their integrals against every bounded Lipschitz function differ by $o(1)$. All sequences in the comparison are tight.

**Theorem 1 (characterization at the sharp scales).** Suppose $X$ has finite range and $\alpha_k\le C\,dx^k$ for some finite $C$. There exists an admissible law, independent of $n$, such that the laws of $Y_n$ and
$$
 \frac{1}{n}\bigvee_{i=1}^{\lfloor n\rfloor} Z_i
$$
are asymptotically equal for independent copies $Z_i$ of that law. Conversely, for every admissible law there is a stationary simple locally finite isotropic process of finite range, matching Poisson correlations through $k$, for which this comparison holds.

The first direction permits a different comparison law for each coefficient field. The construction in the converse works with a fixed field throughout. The scales and cone are the same over every field.

**Corollary 2 (full and subsequential limits).** Across the class of processes in Theorem 1 the possible subsequential weak limits have distribution functions, for all coordinates of $x$ positive,
$$
 F(x)=\exp[-\mu\{z:z\not\le x\}],
$$
where $\mu$ ranges over Borel measures on $K\mathbin{\backslash}\{0\}$ with $\sup_{s>0}s\mu\{|z|>s\}<\infty$. The possible full limits are precisely those with $\mu(aB)=a^{-1}\mu(B)$ for $a>0$. Both conclusions remain true if isotropy and exact Poisson correlations through $k$ are required.

For instance, concentrate the homogeneous measure on one ray per degree with $c_j=r_j$ on that ray and the other coordinates zero. With positive radial weights $A_j$, the unpowered Čech ratios divided by $n^{1/h_j}$ then have independent Fréchet limits with distribution functions $\exp(-A_j x^{-h_j})$. Concentrating on one ray with all coordinates positive instead gives complete dependence after powering and rescaling. More generally, taking $r_j=c_j$ lifts any homogeneous measure on the nonnegative Čech coordinates obeying the tail condition. In the plane the unpowered Rips-to-Čech ratio in nonzero limits ranges from $\sqrt3/2$ to one. Table 2 lists the steps in the proof.

\begingroup\small

| Section | Ingredient | Role |
|:-------|:---------------------|:----------------------|
| 3 | Geometry and localization at birth | Tail bound and cone |
| 4 | Finite approximations of fillings and spatial blocks | Independent maxima for any input |
| 5 | Two convex bodies in different dimensions | All ratios permitted by the cone |
| 6 | Tuple densities and a local change of law | Exact moment matching |
| 7 | Placement, isolation and boundary control | Realization of each admissible law |
| 8 | Limits of independent maxima | Corollary 2 |

Table: Proof map. Sections 3 and 4 prove necessity. Sections 5 through 7 give the converse.

\endgroup

# 3. The cost of a large ratio

For a finite set $P$ write $U_b(P)$ for its union of balls. We use the natural homology equivalence of this offset and $\Cech_b(P)$ at regular radii. Indeed use open balls and the nerve lemma, with the map to the nerve given by a partition of unity. The maps into a later nerve commute up to homotopy by interpolating barycentric coordinates, since both supports together index balls meeting at the point. For a finite set, taking regular radii in arbitrarily small gaps between successive changes gives the same suprema as the closed filtration. One can use open offsets throughout the argument at a slightly larger radius.

**Lemma 3 (a grid obstruction).** Let $P\subset\R^d$ be finite. If $H_j(U_b(P))\to H_j(U_D(P))$ has nonzero image, some component of the graph on edges of length at most $2b$ has at least $c_d(D/b)^j$ points. The diameter of that component's vertex set is greater than $D-b$.

*Proof.* The source splits over graph components. Take one with nonzero image and call its vertex set $V$. If $\diam V\le D-b$, the entire source component lies in one ball of radius $D$ about a point of $V$, a contradiction. For the count set $s=(D-b)/(2\sqrt d)$. We can suppose $s>4b$ by choosing a small constant for bounded ratios.

Translate a cubical grid of mesh $s$ uniformly modulo a period in each coordinate. For any fixed point of $V$ the probability of being within $2b$ of a grid hyperplane in each of some $j$ coordinate directions is at most $\binom dj(4b/s)^j$. If the product of that bound and $|V|$ is below one, take a translate avoiding all such events.

In each coordinate map a grid interval to its midpoint except on the strips of width $b$ on both sides of its endpoints. Interpolate linearly between adjacent midpoint values across each strip. The resulting continuous product map moves points by at most $\sqrt d\,s$. On $U_b(V)$ at most $j-1$ coordinates can be in interpolating strips. Its image therefore lies in the $(j-1)$-skeleton of the grid whose vertices are the cell centres. The homotopy by straight segments remains in $U_D(V)$. For precision, the union of the closed faces of dimension at most $j-1$ meeting the image also lies in $U_D(V)$, since this adds at most $\sqrt d\,s$ to the displacement. The homology map factors through a finite complex of dimension at most $j-1$, a contradiction. This gives the count. $\square$


The following comparison also applies to maps from a finite set $A$ to any larger point set $P$. Define $M_j^F(A;P)$ by the nonzero maps $H_j(F_b(A))\to H_j(F_D(P))$ as above. The target can be infinite. Simplicial chains are always finite. One may take rational $b,D$ in the supremum by increasing $b$ and decreasing $D$ slightly. Measurability follows by exhaustion of the target, since bounding a given chain uses finitely many points and kernels on the finite source stabilize. On finite sets all ranks are measurable by the finitely many incidences. In particular this applies also over an infinite field.

A simplex of dimension $i$ in $\VR_b$ belongs to $\Cech_{u_i b}$. To see the enclosing-ball bound, take a minimal ball and express its centre as a convex combination of boundary points. Such a combination exists by separation, since otherwise moving the centre towards the active points reduces the radius. For weights $\lambda_l$ with sum one the squared radius is
$$
 \tfrac12\sum_{l,m}\lambda_l\lambda_m |x_l-x_m|^2
 \le 2b^2(1-\sum_l\lambda_l^2)\le u_i^2 b^2.
$$
Also $\Cech_b\subseteq\VR_b$. A Čech $j$-cycle surviving to $D$ survives in Rips to $D/u_{j+1}$ whenever this exceeds $b$, since a Rips filling uses only simplices through dimension $j+1$. A surviving Rips $j$-cycle is a Čech cycle at $u_j b$ and survives to $D$ when $D>u_j b$. Thus
$$
 M_j^{\Cech}\le u_{j+1}\max(1,M_j^{\VR}),\qquad
 M_j^{\VR}\le u_j\max(1,M_j^{\Cech}).
$$
Replacing both powered coordinates by zero when both original values are at most two, and keeping both otherwise, gives a vector in $K$ within a bounded distance of the original. Indeed if one value exceeds two then the other exceeds one.

In either filtration a component supporting a ratio $D/b>2$ has at least $c_d(D/b)^j$ vertices. For Rips apply Lemma 3 inside the component to the Čech cycle just obtained, restricting the target to that same vertex set. It must survive internally if it survives in $P$. In either filtration $D$ is at most the diameter of the vertex set of the component, since at that radius the internal complex is a simplex.

**Lemma 4 (localization at birth).** Fix $\xi>0$. For $t=x n^\xi$ with $x>0$ fixed, under the hypotheses of Theorem 1 and outside an event of probability tending to zero, every contributing birth component for a ratio above $t$ in either filtration has diameter at most $B$ and $b\le B/t$. Here $B$ can be chosen independently of $x$.

*Proof.* The empty process can be omitted. A cube of some fixed side length has a positive probability of containing a point. Partition $W_n$ into subcubes of side between $s$ and $2s$, with $s=C_0(\log n)^{1/d}$. Inside each fit at least $c s^d$ translates of the fixed cube separated by more than the dependence range. The probability any subcube is empty tends to zero by a union bound for $C_0$ sufficiently large. On the complementary event the sample covers $W_n$ at radius $R_n=2\sqrt d\,s$. For radii above $R_n$ the offset retracts onto $W_n$ by nearest-point projection and straight segments, since projection cannot increase distance to a centre in $W_n$. Thus for the ratios in question $D\le R_n$ by the comparison through Čech, so $b\le R_n/t$.
Put $a=2R_n/t$. For a fixed unit box the probability of an ordered $k$-tuple with initial point in the box and the remaining points within $(k-1)a$ of that point is $O(a^{d(k-1)})$ by the moment hypothesis. Any vertex in a component of at least $k$ vertices with edge lengths at most $a$ starts such a tuple, by growing a tree one vertex at a time.

Choose an integer $m$ with $m\xi d(k-1)>1$. A component with diameter above a sufficiently large constant $B$ contains vertices in $m$ separated unit boxes of the integer grid, with the enlarged boxes (enlargement by $(k-1)a$) mutually farther apart than $L$. Indeed, follow a path between distant vertices and take the earliest vertex reaching each of the distances $iH$ from its start, $1\le i\le m$, with $H>L+4\sqrt d+4$. The overshoots are at most $a=o(1)$. Take $B$ larger than $mH+k$. Such a component has at least $k$ vertices for large $n$. There are $O(n)$ choices of the starting box and a bounded number of choices of these $m$ boxes relative to it. Independence gives an upper probability $O(n a^{md(k-1)})=o(1)$. Since we used the graph of largest relevant edge length, this holds at once for every smaller threshold. The internal diameter bound gives the assertion about $b$. $\square$


Here is the counting estimate used throughout. On the localization event take $t=x n^{1/h_j}$. A contributing component for a ratio above $t$ has at least $c_d t^j$ distinct initial vertices of ordered $k$-tuples with all other vertices within $2(k-1)B/t$. For initial points in a measurable region $E$ the expected count of such tuples is at most $C_1|E|t^{-d(k-1)}$, where $|E|$ is volume. Thus the probability of such a component wholly in $E$ on this event is at most
$$
 C_2 |E| t^{-h_j}.
 \tag{1}
$$
If $D<\delta$, one can replace $B$ by $\delta$ in the distance condition. The estimate gains the factor $(\delta/B)^{d(k-1)}$. For a bounded source $A$ of diameter at most $B$, no localization event is necessary, even for arbitrary targets containing $A$. Here $A$ is a subset of $X$, and it suffices that the source vertices lie in a fixed region. We will also use (1) with a higher tuple order when all the vertices belong to a part of the sample with that higher density bound. Taking $E=W_n$ proves tightness of $Y_n$.

# 4. Reduction to independent maxima

A class supported near one point can bound by a chain reaching far away. We first control this effect without assuming a bound on the diameter of the filling.

Choose $B$ as in Lemma 4 for all the finitely many powers $1/h_j$. For $v\in\Z^d$ write
$$
 A_v=X\cap B(v,R),\qquad R=B+2\sqrt d.
$$
Form $V_v$ from the powered ratios $M_j^F(A_v;X)^{h_j}$ with the bounded adjustment to $K$ in Section 3. Let $V_v^H$ use target $X\cap B(v,H)$ for $H>R$. The adjustment is monotone under coordinatewise increase. By (1), for all large $s$, an event $G_v(s)$ determined by $A_v$ contains $\{|V_v^H|>s\}$ and $\{|V_v|>s\}$, with
$$
 \PP(G_v(s))\le C/s.
 \tag{2}
$$
Indeed take the union over $j$ of the tuple-count events with thresholds $t=s^{1/h_j}$ and diameter bound $2R$. This works for every target containing $A_v$.

**Lemma 5 (comparison of fillings).** For any deterministic sets $I_n$ of $O(n)$ lattice sites and any $\epsilon>0$,
$$
 \lim_{H\to\infty}\limsup_{n\to\infty}
 \PP\left\{\max_{v\in I_n}|V_v^H-V_v|>\epsilon n\right\}=0.
$$
The norm of a difference means the maximum absolute coordinate. Also, with $I_n=W_n\cap\Z^d$,
$$
 \left|Y_n-n^{-1}\bigvee_{v\in I_n} V_v\right|\longrightarrow0
 \qquad\text{in probability}.
$$

*Proof.* By (2) we may bound all the relevant powered coordinates by $An$ at probability cost $O(1/A)$. We may ignore comparisons below $\epsilon n/2$ and the bounded adjustment, allowing a smaller tolerance. By (1), at probability cost $O_\epsilon(\delta^{d(k-1)})$ we may also exclude all contributing ratios at this level whose testing radius $D$ is less than $\delta$. Thus $D$ lies in $[\delta,2R]$.

Fix $R'>R+L+1$. In $B(v,R')$ round points to a fixed translated finite grid within distance $\eta$, with coincident images identified. Leave all exterior points unchanged. For each possible rounded subset $P$ and each of a finite grid of radii $q$ of spacing $\eta$ covering $[\delta-4\eta,2R+3\eta]$, take the homology kernel from $F_q(P)$ into
$$
 F_q\big(P\cup (X\cap(B(v,H)\mathbin{\backslash} B(v,R')))\big).
$$
Here the radius grid extends just past the interval if needed. For each exterior realization the kernels increase to the kernel for the entire exterior. They stabilize since the domain is finite dimensional and every bounding chain is finite. This holds simultaneously for all rounded subsets, both filtrations, radii in the grid and the required degrees. Failure of simultaneous stabilization by $H$ therefore has probability $p_H\to0$. This event uses **only the exterior**. By finite range it is independent of $G_v(\epsilon n/2)$. The probability of any large score at a site with failed stabilization is at most $O_\epsilon(p_H)$ by the union bound.

When stabilization holds, every cycle supported in $A_v$ bounding in the infinite target at radius $D-4\eta$ bounds already in the truncated target at $D$. Indeed round its chain, using a grid radius $q$ in $[D-3\eta,D-2\eta]$. The bounding relation holds after truncation by kernel equality. Select an original point above each rounded vertex and map back, at cost at most $\eta$ in radius. The rounded and returned cycle is homologous to the original at $D$. On every original simplex the returned labels together with the original labels form a simplex at $D$, since each label moved by at most $2\eta$. This is the usual contiguous-map homotopy, valid also for repeated labels. Both distance thresholds for Rips and ball intersections for Čech have the stated movement property. The argument applies for $\eta<\delta/8$ and for the large ratios, where $b<D-4\eta$.

By contraposition, survival in the truncation through $D$ gives survival in the infinite target through $D-4\eta$. The relative loss on powering is at most $4h_j\eta/\delta$. Choose $A$ large, $\delta$ small, then $\eta$ small enough compared with $\epsilon\delta/A$, and finally $H$ large. This proves the first assertion, taking ratios arbitrarily close to a supremum.

For the second assertion ignore the sites within $H+2R$ of the boundary at cost $o(1)$ for fixed $H$, by (2). For the sample maxima use (1) on a strip widened by $2R$, and Lemma 4. Every remaining large ratio has a supporting component inside some $A_v$ with $B(v,H)\subset W_n$. For these $v$, survival from $A_v$ to the window lies between survival to the infinite and truncated targets. A nonzero map to the infinite target from $A_v$ also factors through the window at birth. The two bounds and the first assertion give the result. $\square$

We next collect nearby high scores. Choose an integer $r>2R+L$ and use maximum distance on $\Z^d$. Beyond $r$ the events (2) are independent in pairs. Call $v$ a root if $|V_v|$ is largest within distance $r$, breaking ties by the lexicographically first site. Set
$$
 Z_v'=\begin{cases}
 \bigvee_{|w-v|_\infty\le r} V_w &\text{at a root},\\
 0&\text{otherwise}.
 \end{cases}
$$
These scores are stationary under integer shifts. Since $K$ is closed under coordinatewise maxima and $|Z_v'|\le |V_v|$, the law of $Z_0'$ is admissible.

*Proof of the first assertion of Theorem 1.* Fix $\epsilon>0$ and call a score high if its norm exceeds $s=\epsilon n$. By Lemma 5 we need only compare maxima of $V_v$ with independent draws of $Z_0'$. We give the block comparison including the effect of ties.


Apply the coordinate mask $m_s(z)_i=z_i{\bf1}\{z_i>s\}$ to each vector. It commutes with maxima and changes a vector by at most $s$. For a block $D$ of $\ell^d$ consecutive lattice sites put $T_D=m_s(\bigvee_{v\in D} V_v)$. For any Borel set $A$ excluding zero, uniformly in $A$,
$$
 \left|\PP\{T_D\in A\}-\ell^d\PP\{m_s(Z_0')\in A\}\right|
 \le C\left(\ell^{d-1}/s+\ell^{2d}/s^2\right).
 \tag{3}
$$
Indeed compare the indicator on the left with the count of roots in the block whose masked vectors belong to $A$. They agree unless a high site occurs within $r$ of the block boundary or two high sites in the block are farther than $r$ apart. Otherwise, if any are high, they all lie in one another's neighbourhoods and precisely their first maximizer is a high root there. Masking removes all smaller coordinates supplied by low sites. The expected boundary count is $O(\ell^{d-1}/s)$. The expected number of far pairs is $O(\ell^{2d}/s^2)$ by (2) and independence of the corresponding events. The number of high roots is at most one plus twice the number of such pairs. This proves (3). With independent draws of $Z_0'$ in the block the analogous comparison has error $O(\ell^{2d}/s^2)$ by counting pairs. The two masked block maxima therefore differ in total variation by at most the right side of (3) up to a constant.

Partition the lattice sites in the window into such blocks separated by gaps wider than $2H+L$, discarding any remainder at the boundary. For fixed $H$ and $\ell$ large compared with it, discarded sites have a high score with probability at most $O_\epsilon((H+L+1)/\ell)+o(1)$ for either input. Replace $V_v$ on the retained sites by $V_v^H$. By Lemma 5 this alters the normalized maximum by at most $\epsilon$ except with probability arbitrarily small for large $H$ and then large $n$. The blocks of truncated scores are independent. Within each, restore the full scores by taking independent copies of the joint pair of full and truncated blocks. The same replacement estimate holds by the proof of Lemma 5, which used only a union bound over sites. This step avoids any assumption about the dependence of untruncated fillings.

Now mask the independent full block maxima. Summing the total variation errors in (3) over blocks gives $O_\epsilon(1/\ell+\ell^d/n)$. Unmasking for the independent sample again costs at most $\epsilon$ in normalized coordinates. The difference between the total number of grid sites and $\lfloor n\rfloor$ is $o(n)$ and irrelevant by (2). For each tolerance take $H$ large, then $\ell$ large and finally $n$ large. The resulting comparison against bounded Lipschitz functions proves the assertion. $\square$

# 5. Controlling the birth and death of one class

We give the geometric part of the converse. One convex body prescribes how a cavity fills. A second body, one dimension lower, prescribes how an opening in its wall closes.

## 5.1. Sampling and fundamental classes

For a compact set $S$ in Euclidean space consider a filtration on a set $P$ that can be infinite. At radius $b$, a finite cover of $S$ by open balls of radius less than $b$ centred at points of $P$ gives a continuous map into $|F_b(P)|$ by a partition of unity. Call this a sampling map. Two choices are homotopic by linear interpolation on the union of their supports. We use reduced homology throughout this section. When $P=S$ compact, sampling maps exist with arbitrarily small covering radius. Their images in homology are compatible as $b$ increases. A chain in an abstract complex uses only finitely many simplices, so any filling in these arguments is available on finitely many vertices.

We use two further elementary comparisons. Moving labels by at most $\epsilon$ gives a simplicial map at radius increased by $\epsilon$, since diameters increase by at most $2\epsilon$ and a common ball centre can be kept. Different choices are contiguous with the same increase. The affine map of a geometric realization into Euclidean space sends barycentric coordinates to the corresponding convex combination of the vertices. At radius $b$ every point of the resulting simplex is within $2b$ of each of its vertices. Thus, if the affine image can be projected to $S$ with movement at most $e$, and then sampled back on $P$ with covering radius $e'$, the resulting map is homotopic to inclusion at every radius greater than $2b+e+e'$. Indeed on each simplex both supports at each point lie in a common ball of that radius. The statement holds also when sampling in a different target and comparing with labels moved by a further bounded amount, with that amount added to the radius. These arguments use only finite subcomplexes at a time.

For an integer $q\ge1$ let
$$
 K_q(t)=B^q(0,1)+([-t,t]^{q-1}\times\{0\}),\quad
 S_q(t)=\partial K_q(t),\qquad 0\le t\le4.
$$
The sum is the Minkowski sum with the closed unit ball, in $\R^q$. For $q=1$ the body is $[-1,1]$. Each body contains the unit ball, lies in a fixed ball depending only on $q$ and has thickness two in the last coordinate. Its boundary is radially homeomorphic to a sphere. Let $D_F(q,t)$ be the infimum of the positive radii where the image of the fundamental class of $S_q(t)$ under sampling on itself vanishes. For $q=1$ the class is the difference of the two endpoints.

**Lemma 6 (convex bodies).** We have $D_{\Cech}(q,t)=1$, and $D_{\VR}(q,t)$ varies continuously with $t$ with range $[1/u_q,1]$. The values at zero and four are the respective endpoints.

*Proof.* For a Čech simplex of radius less than one the convex hull of its vertices misses zero. Otherwise weights with barycentre zero give mean squared distance to any point $y$ equal to the mean squared norm of the vertices plus $|y|^2$, hence at least one. The affine map therefore detects the fundamental class in the punctured space, since a sufficiently fine sampling followed by this map is homotopic there to inclusion. For Rips the same argument applies to the $q$-skeleton below $1/u_q$ by the enclosing-ball bound. A filling of a simplicial $(q-1)$-cycle uses only this skeleton. One may represent the sampled class by a sufficiently fine triangulation of the sphere labelled by points on it, homotopic to sampling by the common-ball argument.

Every point of $K_q(t)$ lies within one of its boundary, by intersecting with a line parallel to the last axis. Sampling the whole body at any radius above one gives the upper bound in both filtrations. At $t=4$, if vertices of diameter below two have zero in their convex hull, each has norm below two. In this region every boundary point lies in one of the two planes at last coordinate $\pm1$. Both planes must be used, contradicting the diameter restriction. This proves the upper endpoint.

For $t=0$ take the regular $q$-simplex inscribed in the unit sphere. Its edges have length $2/u_q$ and it fills its boundary in Rips at radius $1/u_q$. We explain why that boundary gives the sampled fundamental class. For $q=1$ this is immediate. For every nonempty proper face $A$ let $v_A$ be its barycentre normalized to unit length. If $A\subseteq B$ then $v_A\cdot v_B>0$, since the original unit vertices have pairwise dot products $-1/q$ and $B$ is proper. Subdivide the boundary by labelling barycentric flags with these $v_A$. The new chain is homologous to the old one. Inductively on faces, the difference on a face, corrected by the homotopies on its boundary, is a cycle on labels for subfaces of that face, including the original vertices. Cone it to the normalized barycentre of the face, which is adjacent to all those labels at this radius. This constructs the chain homotopy.

Radially projecting the ordinary barycentric subdivision gives spherical cells covering the sphere once. The vertices of each flag have positive mutual dot products, so all points of its spherical cell, normalized positive combinations, are within $\sqrt2$ of one another. Refining these cells and labelling at their spherical positions therefore preserves the homology class by a common-simplex homotopy. Arbitrarily fine such labellings agree with sampling. This proves the lower endpoint.

Finally the radial homeomorphisms between $S_q(t)$ and $S_q(t')$ move points uniformly by $o(1)$ as $t'\to t$. For example, a Hausdorff error $\epsilon$ between the bodies gives both inclusions into $1+\epsilon$ times the other body by the unit inball. These homeomorphisms carry the sampled classes to one another with a radius increase tending to zero, by using arbitrarily fine covers and moving labels. Comparing in both directions proves continuity. $\square$

## 5.2. A surface with one opening

Fix $1\le j\le p$. Choose $t,s\in[0,4]$. Put $E=\R^{j+1}\subset\R^d$ in coordinate position. For a large integer $m$ set
$$
 a=L_0/m,\qquad L_0=100,\qquad t_m=\max(t,m^{-1/2}).
$$
Let $S=S_{j+1}(t_m)\subset E$ and let $e$ be the point with last coordinate one in $E$ and all others zero. In its flat face remove the relative interior of the body
$$
 B_* = e + a(K_j(s)\times\{0\}),\qquad T=\partial_{\rm face} B_* .
$$
Call the remaining closed surface $S_0$. Write $C_0=1+4\sqrt d$ and $R_0=100 C_0$. For all sufficiently large $m$, uniformly in $t,s$, the surface within $2R_0 a$ of $e$ is flat, since the face has half-width at least $m^{-1/2}$. The rim $T$ lies within $C_0a$ of $e$.

Choose $\gamma>0$ so small that
$$
 2dk\gamma<1,\qquad \gamma\max_i h_i<\min_i h_i .
$$
Use spacing $\lambda=m^{-1-\gamma}$ near the opening. First take a maximal $\lambda$-separated net of $S_0$ within $R_0a$ of $e$, called the special sites. Extend it on the rest of $S_0$ by ordinary sites at distance at least $1/m$ from all previous sites. Take a maximal such extension. These choices can be made measurably. For example one may greedily accept sites at strict separation from countable dense sequences, giving covering radii at most the stated spacings by continuity. Use radial images of a countable dense set of directions in the relatively open regions, taking closures at the rim and the outer cut. These regions are dense up to their indicated boundaries. Compactness and separation make the number accepted finite.

Move each site by at most one tenth of its own spacing in ambient $\R^d$ to obtain $Q$. The resulting set covers $S_0$ at radius $2/m$, and covers its part within $R_0a$ of $e$ at radius $2\lambda$. All sites of $Q$ are within $1/(10m)$ of $S$. Its minimum separation is at least $4\lambda/5$. In particular, the Hausdorff distance from $Q$ to $S$ is $O(a)$.

**Lemma 7 (two scales).** Uniformly over $t,s$, the indicated nets and the allowed displacements,
$$
 a M_j^F(Q;Q)-
 \frac{D_F(j+1,t)}{D_F(j,s)}\ \longrightarrow\ 0.
$$
For all other positive degrees $i$ under consideration, $M_i^F(Q;Q)=O(m^\gamma)$.

*Proof.* We separate the scale of the whole surface from the opening.

**The large scale.** Orthogonally project to $E$ and then radially to $S$. Denote this map by $P$. On a sufficiently small fixed neighbourhood of $S$ it moves each point by at most a constant times its distance to $S$, uniformly in the parameters. Indeed the gauge of the body, the norm with that body as unit ball, is 1-Lipschitz and at least the Euclidean norm divided by $C_0$. The radial map divides by this gauge. For small $b$ the affine map on $F_b(Q)$ followed by $P$ is therefore defined and uses a projection movement of $O(b+a)$. Call the resulting map to $S$ the shadow.

A cycle with zero image in the homology of $S$ dies by radius $C(b+a)$ by sampling back and the comparison in Section 5.1. Its ratio is $O(m^\gamma)$ by minimum separation. The same bound holds in all degrees for $b$ above a small fixed constant by bounded diameter. In the remaining degrees $i\ne j$ this proves the assertion since the reduced homology of $S$ vanishes there.

For $b=o(1)$ and a cycle of nonzero degree on $S$, its death radius differs from $D_F(j+1,t_m)$ by $o(1)$ uniformly as $b+a\to0$. Here and below the degree means the scalar multiplying the fundamental class over the chosen field. To see the upper estimate, at radius $O(b+a)$ the cycle agrees in homology with a sampling of its shadow on $Q$. Choose the sampling by first taking a fine sample on $S$ and then moving its labels to points of $Q$ within $O(a)$. At any radius above $D_F(j+1,t_m)$ a finite filling exists on $S$ and can be moved to $Q$ at cost $O(a)$. For the lower estimate, if the cycle bounds on $Q$, send its filling to $S$ by nearest labels at cost $O(a)$. At any fixed small positive radius the image of the original cycle then agrees with the sampled shadow, by the same common-ball comparison. Since $D_F(j+1,t_m)\ge1/\sqrt2$, using such a comparison radius below $1/2$ proves the lower estimate even if the proposed filling was earlier. Continuity in Lemma 6 allows $t_m$ to be replaced by $t$.

**The opening gives a lower bound on birth.** Suppose $b\le 2a$ and a simplicial $j$-cycle $c$ has nonzero shadow degree. Take the subchain $c_0$ made of those simplices with some vertex within $R_0a/2$ of $e$. All vertices used are displaced special sites. Every face remaining in $\partial c_0$ has its vertices at distances between $R_0a/2$ and $(R_0/2+4)a$ from $e$. Indeed it also belongs to an omitted simplex by cancellation, and the diameter of each simplex is at most $4a$.

Under the affine shadow, omitted simplices miss $e$. If a simplex hits $e$, an affine point projects in $E$ to the positive last axis. The vertices lie within $4a$ of that point, up to the small normal displacement from $E$. Since the underlying sites are on $S$ and the face is flat near the axis, the point in $E$ has last coordinate within $4a+1/(10m)$ of one. In detail, at tangential distance at most $5a<t_m$ a surface point has last coordinate $\pm1$, and the negative sign is impossible here. Thus this simplex is selected. The annular faces of $\partial c_0$ miss $e$ also under the affine shadow.

In the chart near $e$ the shadow has tangential coordinates given by the first $j$ affine coordinates divided by the positive last coordinate in $E$. Consequently the affine tangential projection of $c_0$ has nonzero local degree at zero. Indeed passage to $H_j(S,S\mathbin{\backslash}\{e\})$ removes exactly the contribution of the omitted chain, and in the chart the positive rescaling is homotopic to the identity on the pair with its punctured chart. By the boundary isomorphism for $(\R^j,\R^j\mathbin{\backslash}\{0\})$ the projected boundary has nonzero class in the punctured space. This uses reduced $H_0$ if $j=1$.

Undo the tiny displacements of the selected vertices. The boundary still has this class since the annulus is far from the origin compared with the motion. The radius increases by at most $\lambda$. In the face, apply nearest-point projection onto the convex body $B_*$. The vertices are outside its relative interior and land on $T$. Projection is nonexpanding, so it sends $c_0$ to a chain in $F_{b+\lambda}(T)$. For Čech one projects a common ball centre as well, first to the face if necessary.

The boundary of this chain represents a nonzero multiple of the sampled rim class at radius $b+2\lambda$, in the sense of the scalar *before* mapping into the complex. To check this, project each entire affine boundary simplex continuously onto $B_*$. The affine faces lie outside $B_*$ by the annulus bounds, hence project into $T$. Their continuous map has nonzero degree there, since nearest projection retracts the exterior to the boundary by straight segments. Each projected face, including its vertices, has diameter at most $2(b+\lambda)$ for Rips. For Čech it lies in a ball of radius $b+\lambda$ about the projected centre. Thus after sampling the continuous map with covering radius below $\lambda$, its supports and the original projected labels on every face give a common simplex at $b+2\lambda$. Interpolation gives the asserted homology comparison on the boundary chain. The projected $c_0$ fills that cycle. By scaling,
$$
 a D_F(j,s)\le b+2\lambda .
 \tag{4}
$$

**The rim suffices for birth.** Fix $\epsilon>0$ small and take $b=a(D_F(j,s)+\epsilon)$. The oriented surface $S_0$ has a relative fundamental class with boundary a generator on $T$. For example by the radial homeomorphism it is a sphere with an open disk removed, and the rim is a sphere of dimension $j-1$. For $j=1$ use the signed endpoint difference.

Sample $S_0$ on $Q$ at radius $b$. Use covering radius at most $3/m$ and require the labels near the rim on the rim itself to be within $3\lambda$ of the sampled point. This is possible by the fine cover there, restricting the other open sets to the complement of $T$. The sampled boundary bounds on $Q$ inside the neighbourhood of the opening. In fact, sample on $T$ at a covering radius smaller than $\lambda$. At radius $a(D_F(j,s)+\epsilon/2)$ the sampled class bounds by definition. Move the finitely many rim labels of a filling to special points of $Q$ at distance at most $2\lambda$. At radius $b$ this is a filling for large $m$. Its boundary is homologous to the original boundary sampling by common simplices on the rim. All these chains and the comparison homotopy use vertices within $O(a)$ of $e$.

Capping the sampled relative class gives a cycle of nonzero shadow degree. More explicitly take the image of the relative fundamental chain, apply the comparison homotopy on its boundary and subtract the cap. These operations can be made in singular chains on the finite complex, with the same homology as simplicial chains. After taking the shadow, the cap and comparison chains avoid the south pole $-e$. The shadow of the sampled surface is homotopic to inclusion by straight interpolation followed by radial projection, keeping the rim away from $-e$ throughout. In $H_j(S,S\mathbin{\backslash}\{-e\})$ this gives the generator. This also justifies the assertion over any field.

The large-scale estimate for this witness and (4) give the claimed limit. For clarity, ratios at births $b>2a$ with $b\to0$ and nonzero degree have $a$ times their value at most $(D_F(j+1,t_m)+o(1))/2$, below the target. Births bounded away from zero and zero-degree cycles have negligible scaled ratios. All estimates are uniform, since $\lambda/a\to0$, the geometric constants are uniform, and the filling argument uses only the positive slack $\epsilon a$, independently of the number of simplices. Let $\epsilon$ decrease to zero. $\square$

Thus the Čech limit in this lemma is one, and the Rips limit ranges over $[1/u_{j+1},u_j]$. For a target at most one set $s=4$ and vary $t$. For a target above one set $t=4$ and vary $s$. The choices can be Borel, by taking the first parameter giving the required value of a continuous function on a compact interval.

# 6. Preserving correlations exactly

First we give a local change of law. A direct correction on configurations of counts $0,\ldots,k$ can be expensive in a large ball, because those Poisson probabilities are small. To permit arbitrary tail amplitudes, we first remove the required density of close tuples using configurations with unrestricted background counts.

**Lemma 8 (local compensation).** In a fixed finite ball $B$ let $\nu_T$ be positive finite measures on finite simple configurations. Suppose their factorial densities $f_r$ through $k$, including $f_0=\nu_T(1)$, satisfy

* $\|f_k\|_\infty\le 1/4$ for all sufficiently large $T$,
* $\|f_r\|_\infty\to0$ for $0\le r<k$,
* for every $\epsilon>0$, $f_k\to0$ uniformly in essential supremum on tuples of diameter greater than $\epsilon$.

For all large $T$ one can add a positive measure dominated by twice the unit Poisson law on $B$ to $\nu_T$ to obtain a probability law with Poisson factorial measures through $k$. Invariance under rotations of the ball can be preserved.

*Proof.* Write $\Pi$ for the Poisson law and $V=|B|$. Call an unordered $k$-tuple tight if its diameter is at most $\epsilon$. In a Poisson configuration with a specified tight tuple $x$ inserted, require all pairs involving any extra point to have distance greater than $\epsilon$. The probability $p(x)$ of this event is at least $1/2$ uniformly on tight tuples for small $\epsilon$. The expected number of offending pairs is $O_{V,k}(\epsilon^d)$ by direct integration.

On configurations with a tight tuple $x$ satisfying this requirement, it is unique. Remove from $\Pi$ the measure $\xi$ of density $f_k(x)/p(x)$ on this event and zero elsewhere. Use symmetric versions of the densities. The removed density is at most $1/2$, and its order-$k$ factorial density on tight tuples is exactly $f_k$. Indeed in an integral against ordered $r$-tuples under $\Pi$, condition on the total count and sum over the choices of distinct indices. This gives integration over the $r$ specified positions with an independent Poisson remainder, since the factor $i!/(i-r)!$ cancels the corresponding count factorial. There is no extra permutation factor.

For $r<k$, or $r=k$ with specified tuple not tight, at least one extra point is needed to make a tight tuple. Either an extra point comes within $\epsilon$ of a specified point or two extra points come within $\epsilon$ of one another. The same integration bounds the factorial density of $\xi$ here by $O_{V,k}(\epsilon^d)$, also for $r=0$. Thus all signed factorial densities $b_r$ of $\nu_T-\xi$ through $k$ are as small in uniform norm as desired by taking first $\epsilon$ small and then $T$ large.

Use symmetric Janossy densities with integration convention $J_i\,dx^i/i!$ for $i$ points. Under $\Pi$ these are $e^{-V}$. Recursively for $r=k,k-1,\ldots,0$ put
$$
 g_r(x)=-b_r(x)-\sum_{i=r+1}^k\frac1{(i-r)!}
 \int_{B^{i-r}}g_i(x,y)\,dy .
 \tag{5}
$$
All $g_r$ can be made smaller in absolute value than $e^{-V}/2$, since $B$ is fixed. Add these signed densities to $\Pi-\xi$ for counts up to $k$. This leaves a positive measure dominated by $2\Pi$. Adding $\nu_T$ now restores the factorial measures and normalization by (5). For an invariant input one can average the correction over rotations. $\square$

## 6.1. The rare configurations

Let $Z=(c_j,r_j)$ have the prescribed admissible law. Write $U=|Z|$. In unscaled coordinates choose $p$ fixed centres in $\R^d$, for example on a line, and one ball about the origin of radius $G$. Allow one copy of the configuration in Lemma 7 near each centre. Include independent uniform displacements in balls of radius one tenth of the site spacing, followed by an independent Haar orthogonal map, a dilation uniform on $[1,2]$, and a translation uniform in the unit ball about the assigned centre. These randomizations are independent between copies, conditionally on $Z$. Each copy lies within a fixed radius $J=4(C_0+1)$ of its centre. Choose separations and distances from the outer boundary greater than $10J$, increasing $G$ as necessary. Apply a common independent uniform rotation about the origin.

For copy $j$ use
$$
 m_j=\lfloor L_0 c_j^{1/h_j}\rfloor.
$$
Omit the copy if $m_j$ is below a fixed threshold ensuring the geometry in Section 5. Otherwise choose its parameters for Rips limit $(r_j/c_j)^{1/h_j}$, permitted by $K$. All the randomizations after displacement are similarities on each copy.

Dilate the whole configuration by a fixed factor $A\ge1$ to work in $B=B(0,AG)$. Define
$$
 \rho=A^{-d}\exp(-|B(0,3G)|),\qquad
 \nu_T=\rho^{-1}\operatorname{Law}(\text{configuration},\ U>T).
$$
The last expression means restriction to the event, without conditional renormalization. Section 7 explains the factor $\rho$.

**Lemma 9 (tuple densities).** One can take $A$ large enough, then $T$ large enough, for Lemma 8 to apply to these measures.

*Proof.* First work before the dilation by $A$ and before multiplication by $\rho^{-1}$. The final common rotation can be fixed throughout the estimates. We show boundedness at order $k$ independently of $T$, and the stated vanishing conditions.

For one copy of index $j$ and size parameter $m$, its ordinary sites have separation at least $1/m$ before displacement. There are $O((1+mD)^j)$ in any ball of radius $D$. Indeed the radial parametrizations of the surfaces from the unit sphere and their inverses are uniformly Lipschitz by the gauge bounds in Section 5. A separated set on the sphere has this estimate by disjoint small caps, or by covering it by the finitely many coordinate charts where some absolute coordinate is at least $1/\sqrt{j+1}$. The special sites on a flat face have cardinality $O(m^{\gamma j})$ by their finer spacing in a ball of radius $R_0a$.

Condition on $Z$ and consider $i$ ordered targets in this copy. The density contribution from ordinary sites alone is at most
$$
 C m^{j+d(i-1)} .
 \tag{6}
$$
In fact there are $O(m^j)$ choices for the first site. Given orientation and dilation the translations permitting its match have volume $O(m^{-d})$. For fixed translation the remaining targets have $O(1)$ choices each by separation. The independent displacement densities cost at most $C m^{di}$. For tuples involving a special site, designate one first. The same argument uses $O(m^{\gamma j})$ choices there, at most $O(m^{\gamma j})$ for each remaining target, translation volume at most $O(m^{-d})$ and density at most $C m^{di(1+\gamma)}$. The bound is
$$
 C m^{d(i-1)+\gamma i(d+j)}.
$$
Its exponent is strictly smaller than in (6) by the choice of $\gamma$.

For $r$ targets assigned to $l$ nonempty copies with $i$ in one such copy,
$$
 \frac{j+d(i-1)}{h_j}\le\frac{di-1}{dk-1}.
$$
Multiplication of (6) over copies costs at most $C(1+U)^{(dr-l)/(dk-1)}$. For $r<k$ or $l\ge2$ this exponent is below one. The bound is integrable by the tail of $U$, so the contribution on $U>T$ tends to zero uniformly. The strict improvement for a special site gives the same conclusion if all $k$ targets use one copy and any special site. The order zero claim follows at once.

It remains to consider $k$ ordinary targets in one copy. Let $D>0$ be their greatest mutual distance. Matching requires $mD\ge 4/5$. For a pair realizing $D$ their sites must have separation comparable to $D$. The number of ordered site pairs is $O(m^j(1+mD)^j)$. For each, the difference after independent random orientation and dilation has density at most $C D^{-d}$ by polar coordinates. Matching the specified difference to within $O(1/m)$ costs at most $C(1+mD)^{-d}$. Use the translation and remaining-site estimates of (6). The conditional density is bounded by
$$
 C m^{h_j}(1+mD)^{j-d}{\bf1}\{mD\ge4/5\}.
 \tag{7}
$$
Since $\PP(m_j\ge b)\le C b^{-h_j}$ for $b\ge1$, grouping $mD$ in doubling intervals starting at $4/5$ gives a convergent geometric series with ratio $2^{j-d}$. This also holds when the first intervals correspond to $m<1$ by using the trivial probability bound there. Coincident targets form a null set. For $D$ bounded below, the part $m\ge b$ tends to zero uniformly as $b\to\infty$, and the bounded part tends to zero on $U>T$ as $T\to\infty$. There are only finitely many assignments to copies.

Finally rescaling multiplies the density at order $r$ by $A^{-dr}\rho^{-1}$. At $r=k$ this is a fixed constant times $A^{-d(k-1)}$. Choose $A$ to get the required bound. For this fixed $A$ the other vanishing conditions are unchanged. $\square$

# 7. Realization in a stationary process

*Proof of the converse in Theorem 1.* Use a Poisson process of candidate centres of intensity $A^{-d}$, retaining a centre if there is no other candidate within $3AG$. At each retained centre replace the contents of its ball of radius $AG$ in an independent unit Poisson background by an independent sample from Lemmas 8 and 9. The balls are disjoint. Call the submeasure $\nu_T$ rare and the remaining submeasure ordinary. In the rare case retain the underlying mark $Z$ as a label. The random patches can be attached independently to the candidates before testing for isolation.

This is a stationary, isotropic, simple locally finite process. Its restriction to any region uses only the background and marked candidates within $4AG$, giving a dependence range of at most $8AG$. Conditional on the retained centres, split an ordered tuple by membership in the distinct balls and their complement. For total order at most $k$ every group contributes density one on its region, and groups in different regions are independent. Summing over the disjoint membership alternatives gives exactly the required factorial measures. If all rare contents are removed entirely, the remaining process has bounded factorial densities of every fixed order $i$, at most $2^i$ by the domination in Lemma 8. Each nonempty group from a ball costs at most a factor two, including the probability of the ordinary label.

Write $N_n$ for the number of retained balls entirely in the window. Then $N_n/n\to\rho$ in probability. Indeed integration over one specified candidate position as in Lemma 8 gives retention probability $\exp(-|B(0,3G)|)$ and hence the expected count $\rho$ times the volume available for the centre. Counts in unit boxes are bounded by separation and independent beyond a fixed distance, giving variance $O(n)$ by summing covariances. Also $N_n=O(n)$ deterministically.

First compare the maxima of the full marks, assigning zero to ordinary balls, with independent draws of $Z$. For a fixed vector $x$ with positive entries, write $p_n=\PP\{Z\not\le nx\}=O_x(1/n)$. For large $n$ every exceedance has $U>T$. The probability of no exceedance among the full marks is
$$
 \E[(1-p_n/\rho)^{N_n}]=(1-p_n)^{\lfloor n\rfloor}+o(1)
$$
by taking logarithms inside the expectation and using the count estimate. This gives asymptotic equality in our weak sense even with atoms. Both sequences are tight by the tail bound. On any joint subsequence of weak convergence the display identifies the two limits on a dense set of simultaneous continuity rectangles, hence everywhere by right continuity. Here and in Section 8 rectangles have lower endpoint zero in the nonnegative orthant.

In each rare ball the copies are separated from one another and all exterior points by more than twice their diameters. Each therefore contributes separately up to its diameter, by which radius all intrinsic positive-degree classes have died. By Lemma 7, for the $j$th copy its two powered maxima in degree $j$ differ from $(c_j,r_j)$ by $o(c_j)$ as $c_j\to\infty$, uniformly over marks and displacements. At bounded $c_j$ they are bounded, including when the copy is omitted. The powered maxima in any other degree $i$ are $O(1+c_j^{\gamma h_i/h_j})$. This exponent is strictly below one. Thus up to any bound $U\le Cn$ the coordinate errors, after taking maxima over these separate contributions and dividing by $n$, vanish uniformly. Marks beyond $Cn$ in the full balls cost probability $O(1/C)$. This proves the comparison for contributions internal to the full rare balls.

To finish, fix a degree $j$ and $t=x n^{1/h_j}$ with $x>0$. By Lemma 4 on an event of probability tending to one, all birth components contributing ratios above $t$ have radii tending to zero. Such a component is wholly ordinary, including the background, or in one rare copy, possibly clipped. Ratios from an ordinary component cost probability $O(n t^{-dk-j})=o(1)$ on this event by (1) with order $k+1$. A copy in a ball meeting the boundary has its observed vertices in a strip of width $2AG$, giving $O(n^{1-1/d} t^{-h_j})=o(1)$ by (1). Finally, an internal filling is also a filling in the whole window. Thus full copies supply all remaining large ratios, and their own witnesses survive by separation. This holds in both filtrations and every indicated degree, so taking a finite union and then arbitrarily small $x$ proves the converse. $\square$

# 8. Which limits occur?

*Proof of Corollary 2.* By Theorem 1 it suffices to consider independent copies of an admissible $Z$. On $K\mathbin{\backslash}\{0\}$ set $\mu_n=n\operatorname{Law}(Z/n)$, ignoring mass at zero. Then $\mu_n\{|z|>s\}\le C/s$. Every sequence tending to infinity has a vaguely convergent subsequence on this space, by weak compactness on compact annuli and diagonal extraction, or by testing on continuous functions of compact support. Any limit $\mu$ obeys the same bound by approximation from inside. There is no lost mass at infinity in sets bounded away from zero.

For each positive vector $x$ with $\mu$-null threshold boundary, put $B_x=\{z:z\not\le x\}$. Along such a subsequence,
$$
 \PP\left\{\bigvee_{i=1}^{\lfloor n\rfloor}Z_i\le nx\right\}
 =\left(1-\mu_n(B_x)/n\right)^{\lfloor n\rfloor}
 \longrightarrow e^{-\mu(B_x)}.
$$
The right side is a distribution function, that of the coordinatewise supremum of a Poisson process with measure $\mu$, assigning zero to empty suprema. It suffices to construct this process on disjoint annuli of finite mass. The tail bound makes the supremum finite almost surely. The displayed formula identifies the weak limit by tightness and the dense set of continuity rectangles. It also determines $\mu$. Send unused thresholds to infinity to get measures of finite unions of upper coordinate events. Inclusion and exclusion then give all finite intersections, and differences recover rectangles bounded away from zero, including those meeting coordinate planes. Thus a full weak limit forces vague convergence of the entire sequence. Comparing $n$ and $an$ for every fixed $a>0$ gives $\mu(aB)=a^{-1}\mu(B)$ by scaling continuous test functions. Conversely for a homogeneous $\mu$ use its restriction to $|z|>T$ for sufficiently large $T$ as the nonzero part of a probability law, putting the remaining mass at zero. Then $\mu_n$ agrees with $\mu$ on any compact annulus for all large $n$.

For a general allowed $\mu$, choose positive integers $n_i$ increasing so fast that $a_i=n_i/i$, $b_i=i n_i$ satisfy $a_{i+1}>2b_i$ and $a_{i+1}/b_i\to\infty$. For each $i$ take the restriction to $1/i\le |z|\le i$, dilate it by $n_i$ and multiply its mass by $1/n_i$. The resulting measure has mass at most $2C/a_i$ if $C/s$ bounds the tail of $\mu$. Take $a_1$ sufficiently large that the sum is a subprobability. Add the remaining mass at zero. This law is admissible. Above any threshold $s$ the first contributing annulus has tail at most $C/s$, and the later masses sum to at most $4C/s$ by separation. On each compact annulus away from zero, $\mu_{n_i}$ agrees with $\mu$ for large $i$, as all other annuli leave it. This proves the subsequential assertion. $\square$

# 9. Verification

The theorem and corollary use the paper arguments. The archive contains small exact examples. In the directory `verify` run

```
python3 check.py
python3 stress.py
```

The expected final lines are

```
Matched three count laws and checked six planar configurations.
Independent checks agree. Five mutations and optimized execution rejected.
```

The main program uses the recursion analogous to (5) for counts in three cells with specified Poisson factorial moments through orders two, three and four. It inserts a prescribed high-count atom and checks positivity, normalization, each required moment and disagreement in the next order. The second program independently expands the probability generating polynomial about one. This is a finite illustration of the compensation step. It does not test the density bound in the continuum.

For five rational polygons on the circle and one rectangular ring the programs compare exact squared maxima. They use boundary reduction over the binary field and reverse coboundary reduction over the ternary field with different enclosing-disk formulas. The rectangle illustrates a discretization effect. With width eight, height two and spacing one half, both squared maxima are $17$. Substitution of the continuous inradius for the discrete death radius would give $16$. The scripts also exercise ties, degenerate geometry, changes of scale, damaged inputs and refusal of optimized execution. On an Apple M5 Max with Python 3.9.6 a local run took under one second and about three seconds respectively. Both scripts use the standard library. The optional figure script uses Matplotlib. Neither program checks the general proofs.

# 10. Scope and limits

The characterization concerns a fixed finite order, finite dependence range, Euclidean distance, and the indicated powers of volume. It says nothing about lower-order fluctuations when the normalized limit is zero. In particular it does not determine the finer Poisson maxima. Full and subsequential limits differ. No assertion about equality in distribution at finite volume follows from the comparison. The construction may need extremely large volumes before the rare configurations become visible.

The prescribed correlations concern distinct tuples. Information about particle counts of all orders or a specific physical mechanism can impose additional restrictions. For example a fixed positive minimum separation rules out the close tuples used here at the relevant birth radii. The examples do not model the interaction law of any measured material. This is a mathematical limit on inference from correlations. The arguments are on paper, have not been formalized, and require independent scrutiny, in particular the comparison of fillings in Section 4 and the opening argument in Section 5. The preprint has not been peer reviewed.

# AI disclosure

Text and code were produced with substantial help from AI systems. The author directed the work.

# References

[1] O. Bobrowski, M. Kahle and P. Skraba. *Maximally Persistent Cycles in Random Geometric Complexes*. [arXiv:1509.04347v2](https://arxiv.org/abs/1509.04347v2).

[2] O. Bobrowski and P. Skraba. *A Universal Law of Large Numbers for Extreme Cycles in Random Čech Complexes*. [arXiv:2609.19474v2](https://arxiv.org/abs/2609.19474v2).

[3] T. Kuna, J. L. Lebowitz and E. R. Speer. *Necessary and sufficient conditions for realizability of point processes*. [arXiv:0910.1710v2](https://arxiv.org/abs/0910.1710v2).

[4] I. Benjamini, O. Gurel-Gurevich and R. Peled. *On K-wise Independent Distributions and Boolean Functions*. [arXiv:1201.3261v1](https://arxiv.org/abs/1201.3261v1).

[5] Nicolas Chenavier and Christian Hirsch. *Extremal life times of persistent loops and holes*. [arXiv:2009.13202v1](https://arxiv.org/abs/2009.13202v1).

[6] C. Hirsch, N. N. Lundbye and M. Otto. *Poisson approximation of large-lifetime cycles*. [arXiv:2412.17482v1](https://arxiv.org/abs/2412.17482v1).

[7] A. Jakubowski, I. Rodionov and N. Soja-Kukieła. *Directional phantom distribution functions for stationary random fields*. [arXiv:2004.06767v1](https://arxiv.org/abs/2004.06767v1).

[8] J. Segers. *Max-stable models for multivariate extremes*. [arXiv:1204.0332v1](https://arxiv.org/abs/1204.0332v1).

[9] H. Adams, J. Bush and Ž. Virk. *The connectivity of Vietoris--Rips complexes of spheres*. [arXiv:2407.15818v2](https://arxiv.org/abs/2407.15818v2).
