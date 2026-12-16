---
title: "Why the shortest persistent holes in a random point cloud can come in groups"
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

Two cavities can appear together and disappear together, even when all pairwise distances are distinct. We determine the joint limit of the shortest positive Čech and Vietoris--Rips intervals for independent samples with a positive continuous density on a convex body. Distinct endpoint pairs converge to Poisson events. Čech gives a single interval at each event. Rips gives a vector of multiplicities, whose possible values we characterize. In three-dimensional space a degree-two event can carry one, two, three or four intervals. In every degree from three on the multiplicity is unbounded even in a plane. The two filtrations have independent limiting events. Their marked laws give both additive and multiplicative minima, with an explicit mixture of gamma distributions for the local birth scales. For stationary Poisson input with the component and scale restrictions of Chenavier and Hirsch, we obtain a compound Poisson limit in place of their simple Poisson conclusion for Rips in degrees two through $d-1$. The minimum exponents are unchanged.

# 1. A pair of cavities in seven points

A point sample from a particle system can acquire a hole for just a short time as the connection radius grows. Consider the rule that connects sites up to a fixed distance and fills every complete subgraph by a simplex. This is the Vietoris--Rips filtration. One might expect that, with all pair distances different, two distinct persistent cavities could share a birth time or a death time only by exceptional coincidence. A configuration of seven sites shows otherwise.

Work with distance threshold $b$, twice the ball radius. An interval with endpoints $b<D$ is written $[b,D)$. We count intervals with their usual homological multiplicities over a field, and exclude zero-length intervals. In the plane $z=0$ put
$$
 A=(0,0),\quad B=(24/25,-7/25),\quad
 C=(1+h,0),\quad D_0=(1/25,1/5).
$$
For small $h>0$ the side $AB$ has length one. The diagonal $AC$ has length $1+h$, the other diagonal $BD_0$ is longer, and the remaining sides are shorter than one. Add three sites
$$
 (1/2,-1/25,0)+\tfrac35(0,y,z),
 \qquad
 (y,z)\in\{(1,0),\,(-8/17,15/17),\,(-8/17,-15/17)\}.
$$
All connections from these three to the quadrilateral are shorter than one, and all distances among the three are strictly greater than one, by squaring. Figure 1 shows the change.

![The graphs on the quadrilateral just before, during and just after the two intervals. Each extra site is joined to all four displayed vertices. The right panel shows those three sites in their transverse plane. The graph diagrams are schematic. The transverse coordinates are drawn to scale.](figures/pair.pdf){width=100%}

Around the indicated levels, the full complex is the simplicial join of the quadrilateral complex with three isolated vertices. By join we mean that simplices from the two factors can be united in every way. Just below one the quadrilateral complex is a path. At one it becomes a circle, and at $1+h$ a disk. The join in the middle consists of three cones on the same circle. Each pair of cones forms a sphere and the reduced homology has rank two in degree two and vanishes in all other degrees. The complexes immediately before and after are contractible. Thus two degree-two intervals have **exactly the same** endpoints $[1,1+h)$.

Only the comparison of $AB$ and $AC$ is an equality at $h=0$ that matters to this argument. Specify the length of $AC$ by polar coordinates about $A$. A small open set of the other variables preserves every required strict margin. For all sufficiently small $u>0$ the set with $0<|AC|-|AB|<u$ has product volume at least $c u$, even after dropping every configuration with a repeated distance. An empty guard around the configuration makes the example valid within a larger sample.

## 1.1. What is counted

Chenavier and Hirsch [1, Theorems 2 and 3 and Corollary 2, pp. 305--306] analyze short **additive** lifetimes for the homogeneous Poisson process in $\R^d$. They count positive intervals dying in bounded components with death radius outside a fixed interval about a percolation threshold. For an observation window of volume $n$ the minimum has logarithmic exponent $-2$ for Čech and $-1$ for Rips in degrees $1,\ldots,d-1$. They give Poisson limits of the spatial counts for Čech loops and for all those Rips degrees. Their Remark 3 explains the obstacle to extending the Čech argument to higher degrees.

The example concerns exactly this distinction between exponents and counts. In the Rips proof of Proposition 1(ii) [1, p. 323], distinct cycles are taken to require different pairs of sites for birth and different pairs for death. A single edge can bring in many simplices simultaneously. The seven sites give two distinct positive intervals using the same pair for each operation. There are enough such events to change the limit in Theorem 3 of [1]. We prove this with the stated restrictions in Section 8, taking the spatial centres to be barycentres of the killing simplices as permitted there. Collapsing all intervals with the same endpoint pair to a single event gives a different statistic.

For **multiplicative** persistence the ratio is death divided by birth. Heo [2, Theorems 1.2 and 1.3] computes the first two short-ratio coefficients for Čech loops in the plane and three-space with a normalization given in that paper. His local method examines the first cofacet of a Gabriel edge. He gives the normalized intensity of these cofacets and the total loop intensity for general dimension [2, Section 9, p. 19]. The former counts cofacets even for Gabriel edges that merge components [2, p. 11]. The geometric description of short Čech intervals below works in every degree and yields the leading term together with a point process limit. It does not supply his second coefficient. Edelsbrunner, Nikitenko and Reitzner [3, Theorem 1] give the gamma law of scaled ball volume at a typical critical simplex in the Poisson--Delaunay mosaic. Weighting by the extra point needed for a short interval increases the gamma shape by one.

\begingroup\small

| Source | Setting | Conclusion |
|:------|:----------------------|:------------------------|
| [1] | Restricted stationary Poisson, $1\le j<d$ | Minimum exponents, Poisson assertion for Rips and for Čech loops |
| [2] | Čech loops in $d=2,3$ | Two terms near ratio one |
| [3] | Typical Poisson--Delaunay critical simplex | Gamma volume law |
| [4] | Finite Rips complexes | Constructions with large Betti numbers |
| This paper | Independent samples and restricted Poisson | Poisson events, exact multiplicity possibilities, birth scales and minimum laws |

Table: Questions related to short intervals. The restriction for the stationary version is in Section 8.

\endgroup

Table 1 separates the different counting problems. Our finite constructions use the two clusters of points and geometric joins studied by Goff [4, Lemmas 3.3 and 5.2]. The probabilistic approach is related to Poisson limits for rare tuples as in Schulte and Thäle [5, Theorem 1.1]. We give a direct argument to handle nearby random sites, several tuple sizes and marks that count all positive homology degrees. A search dated 16 December 2026 covered these subjects and possible corrections to [1]. The accompanying note records the search limits. We make no priority claim.

# 2. Joint law for a finite sample

Let $d\ge2$. On a compact convex body $W\subset\R^d$ with nonempty interior let $f$ be a strictly positive continuous probability density, extended by zero outside. Take $n$ independent draws or an independent Poisson number of mean $n$ of such draws. Multiply coordinates by $n^{1/d}$ and call the resulting coordinates physical. Write $W_n=n^{1/d}W$. The local intensity at a physical point $y$ is $f(y/n^{1/d})$.

The Čech filtration $\Cech_b$ is the nerve of closed balls of diameter $b$ and $\VR_b$ denotes the Rips filtration at distance $b$. Use ordinary homology in every positive degree over a fixed field. Homology of finite filtrations over a field decomposes into intervals, with multiplicities determined by the ranks of the maps between all pairs of stages. The Čech groups vanish in degrees $j\ge d$ by the nerve description as a union of balls. No such restriction is placed on Rips.

## 2.1. Events

Call each distinct positive pair of physical endpoints $(b,D)$ an event. Mark it by $m=(m_1,m_2,\ldots)$, where $m_j$ is the number of intervals in degree $j$ with those endpoints. Thus $m$ belongs to the countable discrete space $\mathcal M$ of nonzero sequences of nonnegative integers with finite support. Locate the event at $x=y/n^{1/d}$ using the lexicographically least site $y$ of the birth edge for Rips or the critical birth simplex for Čech. These are unique almost surely as shown in Section 3. Write
$$
 \alpha_{\Cech}=1/2,\qquad \alpha_{\VR}=1,\qquad
 z=n(D/b-1)^{\alpha_F},\qquad r=f(x)^{1/d} b
$$
for filtration $F$. A mark of one in degree $j$ and zero elsewhere is written $\mathbf e_j$.

**Theorem 1 (joint limit).** The two counting measures of $(x,z,r,m)$ converge jointly to independent Poisson random measures with intensities
$$
 f(x)\dd x\,\dd z\,\Lambda_F(\dd r,\dd m).
 \tag{1}
$$
Here $\Lambda_F$ is a finite measure depending on $d$, filtration and possibly field, specified in Sections 5 and 6. Convergence holds weakly in distribution for the finite point measures restricted to $0\le z\le T$, for each $T<\infty$. It includes the full mark sequence. Each fixed coordinate has finite moments of every positive integer order under $\Lambda_F$. For Čech the only marks are $\mathbf e_j$, $1\le j<d$, and conditional on this mark the variable $\kappa_d(r/2)^d$ has gamma distribution of shape $j+1$ and rate one. Here $\kappa_d$ is the unit ball volume.

The corresponding assertion holds jointly for the additive coordinate
$$
 w=n\big((D-b)/2\big)^{\alpha_F}
    =z\left(\frac{r}{2f(x)^{1/d}}\right)^{\alpha_F},
$$
using the **same** limit events and restricting to bounded $w$. In particular, for $t>0$ and a fixed degree $j$ the limiting probability of no interval with $z\le t$ is
$$
 \exp\{-t\Lambda_F(m_j>0)\}.
 \tag{2}
$$
For $w\le t$ replace $\Lambda_F(m_j>0)$ in (2) by
$$
 \left(\int_W f^{1+\alpha_F/d}\dd x\right)
 \int_{\{m_j>0\}} (2/r)^{\alpha_F}\dd\Lambda_F .
$$
For each fixed degree, expected counts of **intervals** on these bounded ranges converge as well. Their rate uses $m_j$ in the integrand in place of the indicator.

The independence in Theorem 1 is between the filtrations computed on the same sites. Marks within the Rips filtration need not give independence across degrees. In (2), counting one event per interval would in general give the wrong exponent. One may record the vectors jointly for fields of **all** characteristics on the same sample, omitting the event only when every recorded vector is zero. It suffices to use the rationals and the prime fields since extension of fields preserves ranks. Use the discrete space of arrays arising from finite complexes with a specified order of insertions. This is a countable set and with any bound on the site count it is finite. The proof uses identical geometric events, with all kernels taken over the respective fields.

## 2.2. Which intervals can occur together?

Let $A_d$ be the largest size of a set of unit vectors in $\R^{d-1}$ with pairwise inner products strictly less than $1/3$. The strict inequality matters. Finiteness follows by packing disjoint balls. In dimension two $A_2=2$. In dimension three $A_3=5$, since a regular pentagon works and among six directions two are at most $60$ degrees apart.

**Theorem 2 (complete support of Rips multiplicities).** For one field, $\Lambda_{\VR}$ gives positive mass to a vector $m\in\mathcal M$ exactly in the following cases.
 
* $m=\mathbf e_1$.
* $m=(A_d-1)\mathbf e_2$.
* $m_1=0$ and $0\le m_2\le A_d-2$, with arbitrary higher entries of finite support.

These are also the exact possibilities for the multiplicity vector of a single positive endpoint pair in a finite Euclidean configuration with distinct interpoint distances. Every allowed vector occurs with death arbitrarily close to birth. The realizations in the proof work simultaneously over all fields.

**Theorem 3 (coefficient dependence).** Let $K$ be a finite simplicial complex with at least one vertex and dimension $k$. In $d\ge 2k+2$, a pair of Rips edge insertions can have
$$
 m_1=m_2=0,\qquad m_{i+3}=\dim\widetilde H_i(K)\quad (i\ge0)
$$
simultaneously over any prescribed finite list of fields, with positive limiting rate if at least one listed vector is nonzero. In particular in dimension six one can have exactly one degree-four and one degree-five interval together for every listed field of characteristic in a given nonempty finite set of primes, and no interval at this pair for the other listed fields, provided the list meets the given set.

This last result concerns a joint observation. It does not assert that the separately averaged rates in different fields differ.

## 2.3. The stationary restriction

Consider a unit Poisson process in $\R^d$. At the death radius $D/2$ keep only intervals dying in a bounded component and with that radius outside a fixed bounded closed interval $J$. The component is taken in the graph at diameter $D$, including edges at equality. It is finite almost surely when bounded. Use the diagram of this component, tracking its earlier stages internally. A given death is counted just once. This agrees with restricting a later finite component since components at the death time are disjoint. For a spatial observation window $n^{1/d}W_0$ use $W_0=[-1/2,1/2]^d$ and locate each interval by the barycentre of its killing simplex, using a translation-invariant simplex order refining the filtration with faces before cofaces. Only the position must lie in the window. Denote by $H_{F,j}(\ell)$ the expected number per unit volume with additive radius lifetime strictly below $\ell$. Here and below we use only degrees that occur, so $1\le j<d$ for Čech and $j\ge1$ for Rips.

**Theorem 4 (short lifetimes in bounded components).** There are finite nonnegative weights $a_k$, $k=1,2,\ldots$, depending on $F,d,j,J$ and possibly the field, such that
$$
 H_{F,j}(\ell)\sim A\ell^{\alpha_F},\qquad
 A=\sum_{k\ge1} k a_k\in(0,\infty).
$$
For $\tau>0$ use thresholds $\ell_n$ with $n H_{F,j}(\ell_n)\to \tau$. The point measure of surviving selections below the threshold, counting each interval once and scaling positions by $n^{-1/d}$, converges to the sum over $k$ of independent homogeneous Poisson processes of intensities $\tau a_k/A$ on $W_0$, each point of the $k$-th process counted $k$ times. The weights are given in Section 8.

For Čech only $a_1$ is positive. For Rips, $a_k>0$ exactly when $k$ is a positive value of $m_j$ allowed by Theorem 2. In particular the limit in [1, Theorem 3] is simple Poisson for $j=1$ and fails to be simple for every $2\le j<d$ at their exclusion interval. For example the limiting probability of an empty selection is $\exp(-\tau\sum_k a_k/A)$, strictly greater than $\exp(-\tau)$ in the latter cases.

# 3. A local calculation for births and deaths

Write $F_{b-}$ for the complex just before a jump. All statements about relative chains below use simplicial chains over the chosen field. For augmented chains use the empty simplex in dimension $-1$. In particular a link with no vertices has reduced homology of rank one in dimension $-1$.

**Lemma 5 (relative kernel).** The number of intervals in degree $j$ born at $b$ and dead by $v\ge b$ is
$$
 \dim\ker\left\{H_j(F_b,F_{b-})\longrightarrow H_j(F_v,F_{b-})\right\}.
 \tag{3}
$$

*Proof.* By interval decomposition this number is the kernel dimension on the corresponding absolute groups modulo the images of $H_j(F_{b-})$. Each quotient injects into the relative group by exactness. Conversely a relative class killed by the map in (3) has zero connecting image in $H_{j-1}(F_{b-})$ by naturality, hence comes from an absolute class. $\square$

At a Rips jump $b>0$, almost surely a unique edge $e$ has length $b$. The relative chains are spanned by the arriving simplices. Each contains $e$, and the remaining vertices form a clique in the strict common neighbourhood of its endpoints. Write $L_e$ for this clique complex. In the relative boundary the faces dropping an endpoint vanish. Thus the relative complex is the augmented chain complex of $L_e$ shifted up by two, after ordering the endpoints first. In particular the number of births is bounded by $\dim\widetilde H_{j-2}(L_e)$.

At a Čech jump group the arriving simplices by their minimum enclosing ball. This ball is unique by strict convexity of squared distance. Its centre belongs to the convex hull of the boundary sites by separation, and a minimal such support is affinely independent with the centre in its relative interior. An arriving face and coface have the same ball by uniqueness, so the relative complex is the direct sum over groups.

Any group with an interior site is contractible on relative chains by coning to the site. Adjoining it preserves each arriving simplex's entry time or leaves the simplex unchanged. For an older face interpolate the centre slightly towards one giving a smaller radius for that face. The added site is strictly interior, so the enlarged face is still older. This verifies the relative contraction identity. Almost surely no extra site lies on the sphere fixed by a minimal support, by conditioning on that support. Therefore a group with empty open ball consists of just one simplex. Distinct minimal supports of positive radius have different radii almost surely. One can vary a site that is in one support only, whose removal leaves the other fixed. The squared circumradius is rational in the coordinates on affine independence, and nonconstant in that site since the radius is unbounded as the site recedes. These general-position arguments hold simultaneously for all finite subsets of the Poisson process by countable exhaustion.

A nonzero Rips change also requires an empty region. Every site in the closed lens of $e$ lies at distance at most $\sqrt3 b/2$ from its midpoint, by the parallelogram identity. Any site within $b/10$ of the midpoint is therefore a cone vertex of $L_e$. The only remaining possibility for a birth is that this ball is empty.

## 3.1. How two Rips edges interact

Consider a jump at $b$ and the relative complex up to $v$ modulo $F_{b-}$. Make a graph on all edges of lengths in $[b,v]$, joining two when they lie in a common simplex at scale $v$. Every surviving relative simplex belongs to a single graph component, as do all its surviving faces. The relative complexes split by components, also at intermediate stages. This splitting is about edges in a short time range. It needs no spatial component restriction.

In particular if the birth edge has no neighbour the kernel in (3) is zero. If its component has only one other edge $g$, of length $D$, all deaths counted by (3) occur at $D$. There is an exact rule for this pair. Take the graph of edges shorter than $b$, then insert $e$, then $g$, forming clique complexes $K_0,K_e,K_{eg}$ respectively. Compute the vector
$$
 m_j=\dim\ker\{H_j(K_e,K_0)\longrightarrow H_j(K_{eg},K_0)\}.
 \tag{4}
$$
Any omitted edge that could enter a simplex containing $e$ or $g$ would be a neighbour. Thus (4) is valid even in the presence of other jumps elsewhere. All vertices needed for (4) are within $2v$ of a fixed endpoint of $e$, since both edges are in a common simplex.

We also use (4) as a deterministic rule when the two edges tie at a common length, making the two insertions in the specified order. This defines the mark of the limiting geometry. If they cannot lie together in a simplex the rule gives zero. For later use we unpack it for edges sharing an endpoint.

Suppose $e=AB$, $g=AC$, and $BC$ is shorter. Write $L_e,L_g$ for the strict links computed from $K_0$, and $Z$ for the clique complex on vertices strictly adjacent to all three endpoints. Modulo $K_0$, simplices containing just one of the distinguished edges form a subcomplex of chains, the direct sum for the two edges. The quotient by that subcomplex is the augmented complex of $Z$ shifted up by three. Its connecting map in degree $j+1$ has two components, up to signs the maps
$$
 P_i:\widetilde H_{j-2}(Z)\longrightarrow
     \widetilde H_{j-2}(L_i),\qquad i=e,g,
$$
induced by inclusion. Indeed dropping $B$ or $C$ leaves a face with just the other distinguished edge, and dropping $A$ gives an older face. Exactness identifies (4) with the dimension of the intersection of the connecting image with the first summand. Thus
$$
 m_j=\operatorname{rank}(P_e,P_g)-\operatorname{rank}P_g.
 \tag{5}
$$
In degree two this counts the mergers of components of $L_e$ if common sites in the same component of $L_g$ are identified. This follows because differences of those sites generate the kernel on reduced degree zero. In degree one it gives a single interval precisely if $L_e$ has no vertices and $L_g$ does. Disjoint edges cannot give a degree-one interval via (4), since no triangle contains both edges.

## 3.2. Uniform control of remote scales

On inserting an ordered tuple of $k$ sites into an expectation, the factorial density on $W_n$ is the product of their intensities, multiplied in the binomial case by $(n)_k/n^k$, where $(n)_k$ is a falling factorial. The remaining process is an independent Poisson sample of the original intensity or $n-k$ independent draws. These identities follow by summing over ordered choices, and in the Poisson case conditioning on the total. They also give the homogeneous identities in bounded regions of infinite space.

Both void tests above cost at most $C\exp(-c b^d)$ in probability, even after the specification of any fixed number of sites, when the respective void is required of the remaining sample. Indeed a ball of radius $s\le\diam W_n$ about a point of $W_n$ contains the homothetic copy of $W_n$ about that point of ratio $s/\diam W_n$. Its volume in the window is thus at least $c s^d$. The centres in the void tests lie in the window by convexity. The binomial estimate uses the positive lower bound on $f$ and holds for all sufficiently large $n$. For unit Poisson input in the whole space use the full ball volume.

**Lemma 6 (discarding large and small birth diameters).** Fix $T<\infty$. For either $z\le T$ or $w\le T$, the probability of any event with birth outside $[\eta,R]$ tends to zero as $\eta\downarrow0$ and $R\to\infty$, taking the upper limit in $n$ first. The expected number of discarded intervals in any fixed positive degree satisfies the same vanishing estimate. Both statements hold also for stationary Poisson input with the restriction in Theorem 4 and a window of volume $n$.

*Proof.* On a shell $s\le b<2s$, use a relative excess bound $x$, meaning $v\le b(1+x)$ in (3), initially $x\le1$. For Čech, a death by $v$ requires a coface entering strictly later than the critical birth simplex but no later than $v$. In fact any chain killing the generator of the relative group must use a column incident to its row. Write $o$ for the birth centre and $a=b/2$ for its radius. The extra vertex must lie outside the closed ball. Any enclosing centre $o'$ at the larger scale satisfies
$$
 |o'-o|^2+a^2\le (1+x)^2a^2
$$
by averaging squared distances with the barycentric weights of $o$. Hence the extra site is within radius $a(1+x+\sqrt{2x+x^2})$ of $o$. Its available volume is $O(\sqrt{x}\,s^d)$.

Anchor one site of the critical simplex and integrate the remaining $j$ sites within $2s$ of it, then the extra point and the void test. This gives the bound
$$
 C n \sqrt{x}\,s^{d(j+1)}e^{-c s^d}.
 \tag{6}
$$
It controls both the expected interval count and the probability of any such pair in that degree.

For Rips a contributing birth edge must have a neighbour as in Section 3.1. Name that pair in order, with $q=3$ or $4$ distinct sites. Anchor one endpoint of the birth edge. All its tuple sites are within $4s$ of the anchor. One endpoint of the later edge, distinct from both birth endpoints, must lie in a shell of volume $O(x s^d)$ about its other endpoint. Counting tuples with the birth void therefore gives
$$
 C n x\,s^{d(q-1)}e^{-c s^d}.
 \tag{7}
$$
This bounds the probability for any degree simultaneously after summing over $q$. To count actual intervals in a fixed degree, multiply inside the expectation by a polynomial in the number of additional sites within $4s$ of the anchor. This bounds the dimension of the relative source. All fixed moments of this local count are at most polynomial in $1+s$ by the factorial integrals. By Cauchy--Schwarz and a decrease in $c$ the order of (7) is unchanged.

For the $z$ restriction take $x=(T/n)^{1/\alpha_F}$. For $w$ take $x=2(T/n)^{1/\alpha_F}/s$. When this exceeds one, discard the smallest scales by counting all births there. With a birth bound $u\le1$ the expected count is at most $C n u^{dj}$ for Čech in degree $j$ and $C_j n u^d$ for Rips in fixed degree, by the same simplex or edge integrals. The Rips probability across all degrees is bounded by the expected number of edges. For $u=2(T/n)^{1/\alpha_F}$ these tend to zero. Summing (6) and (7) over the remaining dyadic shells proves both assertions. In (6) the sum over all possible degrees is finite.

For infinite input, a bounded component at death contains all its contributing earlier components. The coface, edge and void conditions therefore hold in the entire sample. For example a point in the birth void would have joined that bounded component by death. For every birth the earlier diagrams of its successive finite components are consistent through their corresponding stages, so the fixed-degree bound on the number of intervals still applies. To transfer an intensity from a birth to a death location use translation invariance. The expected measure of the ordered pair (birth location, displacement to death location) factors into Lebesgue measure on the first coordinate times a measure on displacements. Integrating the indicator that the sum belongs to a given window yields exactly the same intensity. This follows by restricting to bounded displacement sets and using monotone convergence. It applies to any translation-equivariant selection of the intervals and requires no distance bound on the displacements. For the simultaneous probability assertion on Rips in this setting one can first fix any degree as in Theorem 4. To obtain a bound uniform over all degrees for spatial windows centred at deaths, use the following observation.

If a Rips interval with $b\in[s,2s)$ dies at $D\le b+u$, its death edge must interact with another edge of length in $[b,D)$ through a simplex at $D$. Otherwise the direct summand at that edge cannot kill the relative class in (3). The death edge itself satisfies the Rips void test by the same relative coning, since deaths are bounded by relative homology one degree higher. For $u\le 2s$ we can therefore count the two edges starting at the death edge, with the shorter in a shell of thickness $u$ about its length. For $z$ use $u=2s(T/n)$, and for $w$ use $u=2T/n$. The barycentres are within $4s$ of the death anchor. Enlarging the window costs a factor at most $C(1+s)^d$, absorbed by the exponential. At the smallest additive scales count all edges of length at most twice the additive diameter bound in the slightly enlarged window. This proves the stated simultaneous estimate also there. $\square$

# 4. Geometry of multiplicities

We first determine the deterministic possibilities. Positivity of the corresponding intensities will follow in Section 6.

**Lemma 7 (packing in a lens).** In the open intersection of two unit balls with centres at distance one, the maximum size of a set with all mutual distances strictly greater than one is $A_d$.

*Proof.* Put the centres at axial coordinates $\pm1/2$. A site with axial coordinate $x$ and transverse norm $r$ satisfies $r^2<1-X^2$ where $X=1/2+|x|$. An axial site is at distance less than one from every other site in the lens by convexity along the axis. For two nonaxial sites use $X,Y$ and $r,s$. If their transverse unit directions have inner product at least $1/3$, their squared distance is at most
$$
 (X+Y-1)^2+r^2+s^2-2rs/3.
$$
By separate convexity use the endpoints of $0\le r\le\sqrt{1-X^2}$ and $0\le s\le\sqrt{1-Y^2}$. If either norm is zero the bound is at most one, since $X+Y-1\le\min(X,Y)$. With both norms at their upper bounds the expression is
$$
 1+2(1-X)(1-Y)-\tfrac23\sqrt{(1-X^2)(1-Y^2)}\le1,
$$
because $(1-X)/(1+X)\le1/3$ and likewise for $Y$. This proves the upper bound. For the reverse place the directions in the transverse plane at a common radius just below $\sqrt3/2$. All the required inequalities are strict. $\square$

In a configuration with distinct distances take the link $L_e$ at the birth edge, rescaling its length to one. An empty link allows only a single degree-one birth. A nonempty link precludes any degree-one birth. Representatives of distinct connected components of $L_e$ are more than one apart, so $m_2\le A_d-1$. If equality holds, every component is a simplex. Otherwise two nonadjacent vertices in one component, together with representatives of all the others, would contradict Lemma 7. Thus no higher entry is then possible. For an ordered tie with all other distances different, the same argument applies. If the second edge is disjoint and both its endpoints lie in the link, they are artificially nonadjacent at distance exactly one. In the proof of Lemma 7 the bounds are strict for points of the open lens when the directional inner product is at least $1/3$. Indeed increasing an interior radius to a suitable endpoint strictly increases the separately strictly convex expression. Consequently the upper bound also holds for distances at least one inside the open lens.

## 4.1. A geometric realization in two small balls

**Lemma 8.** Given two points at distance one in $\R^d$, $d\ge2$, and arbitrarily small open balls about them, there is a finite sample inside those balls whose Rips complex at scale one is connected and has any prescribed finite sequence of positive-degree Betti numbers. The same sample works over every field, with no interpoint distance equal to one.

*Proof.* Use a plane containing the segment of centres. Make each cluster a clique, possible since the balls may be arbitrarily small. A single short edge between the clusters realizes the zero sequence. For a desired sequence $(p,b_2,\ldots,b_k)$ first make a connected core with Betti numbers $(0,b_2,\ldots,b_k)$ in arbitrarily small balls. To do this, if there is a tail, use induction to realize $(b_2,\ldots,b_k)$ and suspend the result. The suspension uses a pair of sites obtained by a small rotation of the unit segment about its midpoint followed by a sufficiently small increase in its length. Every distance from these sites to either original centre is strictly less than one. Now take the inductive realization in balls small enough that all connections to the rotated sites remain shorter than one. The two new sites are unconnected to each other, so the join is the suspension. With no tail take the core to be a short edge.

To add $p$ independent loops reserve $p$ parallel translates of the original unit segment by small, distinct nonzero transverse vectors. Every distance from one end of a translate to the opposite end of any other, including the central segment, exceeds one. Shorten the translates slightly about their midpoints. Choose the core sufficiently close to the original centres so that the only new edges across the two clusters are the $p$ shortened segments themselves. No triangle uses a new cross edge. Before adding those edges, enlarging the two same-side simplices retracts to the core, since the extra vertices have no cross edges. Each added segment now contributes just one independent loop. This proves the induction. $\square$

## 4.2. A single pair of endpoints

Let $L$ be any clique complex at scale one on sites strictly inside the open lens of $A=0,B=e_1$, with no pair at distance one. Include the possibility of no sites. Put
$$
 C=(\cos\theta,\sin\theta),\qquad D_0=(0,\sin\theta)
$$
in a coordinate plane, with $\theta>0$ small. All four sites connect strictly to every site in $L$, since $C,D_0$ approach $B,A$. We have $|AB|=|AC|=1$, $|BD_0|>1$ and the other three distances shorter than one. As in Section 1, the ordered insertion of $AB$ then $AC$ gives a path, a circle and a filled disk, each joined to $L$. With no sites use just the first factor. Thus
$$
 m_j=\dim\widetilde H_{j-2}(L),\qquad j\ge1.
 \tag{8}
$$
For nonempty $L$ this uses the double suspension by the circle. Perturb $C$ slightly outward along its ray to obtain a positive interval. All other strict margins persist and we can avoid repeated pairwise distances on an open set. In particular each pattern is realized on a relatively open set of the ordered tie with $C$ as one free angular coordinate.

*Deterministic part of Theorem 2.* For $\mathbf e_1$ take no lens sites. For $(A_d-1)\mathbf e_2$ take $A_d$ separated sites. Otherwise put $p=m_2\le A_d-2$. We require $p$ isolated points and a connected component that realizes $(m_3,m_4,\ldots)$ as its positive-degree Betti numbers.

Start with $p+2$ unit directions as in Lemma 7, at common transverse radius $R$ just below $\sqrt3/2$. We can arrange for two of the sites to be exactly one apart while all other distances remain strictly greater than one. For $p=0$ simply take any unit pair inside the lens. For $p>0$ choose a closest pair on the transverse sphere and move one of them along a shortest arc towards the other until their distance is one. The angular triangle inequality keeps all other angular distances from the moving point at least the new angle. Equality would require another closest point reached at the same angle along the same initial shortest arc. Since the original closest angle is less than $\pi$, this is impossible. The arc stays in the open lens. Apply Lemma 8 in arbitrarily small balls at this pair, keeping the other sites isolated, and use (8). $\square$

## 4.3. Encoding coefficients

*Geometric part of Theorem 3.* Use the same unit pair in the open lens, and take small balls about its endpoints. In affine orthonormal coordinates put their centres at $(\pm 1/2,0)$ in $\R\times\R^{2k+1}$. We realize a graph with two cliques, one indexed by vertices $i$ of $K$, the other by facets $J$. An edge between the cliques is present exactly when $i\in J$. This is the complement of the bipartite graph of Jonsson in [6, Theorem 3.7]. We use Barmak’s argument there for the homology shift. The geometric step is to put this graph in the two specified balls in dimension $2k+2$.

Assign distinct real numbers $t_i$ and put $X_i=(t_i,t_i^2,\ldots,t_i^{2k+1})$. For each $J$ choose $\lambda_J>0$ sufficiently small that
$$
 P_J(t)=\lambda_J-(1+t^2)^{k+1-|J|}\prod_{i\in J}(t-t_i)^2
$$
is positive on the specified $t_i$ of $J$ and negative on every other $t_i$. This polynomial has leading term $-t^{2k+2}$. Write the remaining terms as $2\langle(t,t^2,\ldots,t^{2k+1}),Y_J\rangle+c_J$. Define
$$
 2a_i=|X_i|^2-t_i^{2k+2},\qquad 2s_J=|Y_J|^2+c_J .
$$
Use sites
$$
 (-1/2+\eps^2a_i,\eps X_i),\qquad
 (1/2-\eps^2s_J,\eps Y_J).
$$
The squared cross distance minus one is $-\eps^2 P_J(t_i)+\eps^4(a_i+s_J)^2$. For small positive $\eps$ all required inequalities are strict.

In the resulting clique complex $L$, the union of the closed stars of the facet sites is contractible. Every nonempty subcollection of these stars intersects in the closed star of its simplex, by the clique property. The nerve is a full simplex. The intersection of this union with the simplex of vertex sites is exactly $K$, since a set of vertex sites is in some such star just when it lies in a common facet. The two contractible subcomplexes cover $L$. Hence $\widetilde H_{i+1}(L)\cong\widetilde H_i(K)$ by Mayer--Vietoris, and $L$ is connected. Apply (8).

For the prime assertion let $p$ be the product of the given primes. Attach a disk to a circle by a map of degree $p$. This has a finite two-dimensional simplicial model. For instance use a simplicial covering of a polygonal circle by a polygon with $p$ times as many edges, triangulate the mapping cylinder by splitting the edge rectangles consistently, and cone off the source circle. Its positive-dimensional cellular boundary in degrees two to one in the disk-attachment model is multiplication by $p$. Thus the only possible positive Betti numbers are in degrees one and two, each one precisely in characteristics dividing $p$. The shift just proved gives the assertion. $\square$

# 5. The Čech intensity

We give the measures in (1) by finite-dimensional integrals. Write $\sigma$ for the usual surface measure on $S^{d-1}$, so $\sigma(S^{d-1})=d\kappa_d$.

Use an ordered base of $j+1$ sites, the first at zero and the others at $Y=(y_1,\ldots,y_j)\in(\R^d)^j$. For affine independence write $o$ and $a$ for their circumcentre in their affine span and their circumradius. Let $I(Y)$ indicate that $o$ lies in the relative interior of their simplex, with value zero on dependence. Put
$$
 C_{d,j}=\frac1{(j+1)!}\int I(Y)e^{-\kappa_d a^d}\dd Y.
 \tag{9}
$$
The integral is positive by a neighbourhood of a regular simplex. It is finite because every $|y_i|\le 2a$. This is the familiar critical-simplex intensity for unit Poisson input, since the exponential is the empty-ball probability.

**Lemma 9 (Čech measure).** In (1) the mass of $\Lambda_{\Cech}$ at $\mathbf e_j$ after integration over $r$ is
$$
 A_{\Cech,j}=\sqrt2\, d j\, C_{d,j}
 \frac{\Gamma((d-j+1)/2)\Gamma(d/2)}
      {\Gamma((d-j)/2)\Gamma((d+1)/2)} .
 \tag{10}
$$
Given this mark the scaled ball volume in Theorem 1 has the stated gamma law.

*Proof of the local formula.* Work initially at fixed physical diameter $b=2a$ in a compact subset of $(0,\infty)$. A tip in (6) at bounded $z$ has the form
$$
 o+a(1+h)v,\qquad v\in S^{d-1},\qquad 0<h\le C_T/n .
$$
For a given base and almost every direction let $\beta>0$ be the length of the component of $v$ normal to the affine span, and let $u$ be the unit direction of that component. The circumcentre in the enlarged affine span is $o+\ell u$ where
$$
 \ell=\frac{a((1+h)^2-1)}{2(1+h)\beta}.
$$
For small $h>0$ it lies in the interior of the enlarged simplex. Its tip coefficient is $\ell/(a(1+h)\beta)$, positive and tending to zero. The remaining normalized barycentre tends to the interior centre of the base. The minimal enclosing radius is consequently $\sqrt{a^2+\ell^2}$.

At $h=0$ all facets except the base have convex hull missing the centre, since the tip projects nontrivially onto the normal space and the base centre has strictly positive weights. They fit in strictly smaller balls, by moving the centre towards their convex hulls. They remain earlier for small $h>0$. With an empty base ball the base is the sole arrival at $b$. The coface boundary gives a cycle in which this base appears, yielding a birth that dies no later than coface entry. It cannot die earlier without a second tip in the shell, since the base row would then be zero in every available boundary column. Thus with one candidate and the void,
$$
 \frac{D}{b}=\sqrt{1+(\ell/a)^2},
 \qquad z=\frac{n h}{\sqrt2\,\beta}+o(1)
 \tag{11}
$$
for fixed $nh$ and generic base and direction. The short-interval process will ignore the occurrence of two candidates in the same neighbourhood by Section 7.

Integrate by factorial densities and distinguish the tip, dividing only by $(j+1)!$ for the base. In unit intensity the physical volume of the tip element is $a^d(1+h)^{d-1}\dd h\,\dd\sigma(v)$. The anchor volume contributes $n\dd x$, so (11) supplies the extra factor $\sqrt2\,\beta a^d$ times $\dd z\,\dd\sigma(v)$ in (9). This computation follows by changing variable to $nh$ and using bounded convergence on compact diameter ranges. Other sites avoid the base ball with probability $e^{-\kappa_d a^d}$ in the limiting unit Poisson environment.

By homogeneity the mass of $\{I=1,\kappa_d a^d\le t\}$ before the exponential weight is proportional to $t^j$. The exponential weight gives a gamma distribution of shape $j$ on this volume, and the extra $a^d$ raises its shape to $j+1$, multiplying the total mass by $j/\kappa_d$. The mean of $\beta$ under uniform direction is the quotient of gamma functions in (10). Indeed the squared normal component is a beta variable with parameters $(d-j)/2,j/2$, by normalizing a standard Gaussian vector. Integrating $\sqrt2\,\beta$ over the unit directions proves (10).

At local intensity $\lambda=f(x)$ rescale all displacements by $\lambda^{1/d}$. The $j+1$ displacement elements cancel all but one of the $j+2$ intensity factors, leaving $\lambda\dd x$ and replacing $b$ by $r=\lambda^{1/d} b$. The normalized ratio is unchanged. This gives (1) for these local configurations. $\square$

# 6. The Rips intensity

With the earlier edge scaled to unit length, there are two types of ordered tie. In the type with $q=3$ sites use endpoints $(0,a)$ and $(0,u)$, with $a,u\in S^{d-1}$. For $q=4$ sites use $(0,a)$ and $(v,v+u)$ with $v\in\R^d$. In either case require every other distance among these sites to be less than one. Let $\theta_q$ denote the measure on such configurations given by
$$
 \dd\theta_3=\dd\sigma(a)\dd\sigma(u),\qquad
 \dd\theta_4=\tfrac14\dd\sigma(a)\dd v\,\dd\sigma(u).
$$
The first type fixes the common endpoint as anchor and specifies the earlier edge. The second permits either orientation on each edge, hence the divisor four. Both measures are finite by the cross-distance restriction.

For a tie configuration $y$ add $k$ independent uniform points in the ball $B(0,3)$. Use (4) at length one with the designated order, returning a discrete mark $M(y,k)$, possibly zero. Its randomness is solely in these $k$ sites. Let $V=3^d\kappa_d$.

**Lemma 10 (Rips measure).** For each nonzero mark $m$ the measure in (1) is
$$
 \Lambda_{\VR}(\dd r,\{m\})=
 \sum_{q=3,4}\sum_{k\ge0}
 \left(\int \PP\{M(y,k)=m\}\dd\theta_q(y)\right)
 r^{d(q-1)-1}e^{-V r^d}\frac{(V r^d)^k}{k!}\dd r .
 \tag{12}
$$
In particular $V r^d$ has a mixture of unit-rate gamma laws of shapes $q-1+k$, with unnormalized weights given by the parenthesis times
$$
 \frac{\Gamma(q-1+k)}{d V^{q-1} k!}.
$$

*Proof of the local formula.* With birth diameter $b$ and excess $s=z/n$ take the two directed edge displacements $b a$ and $b(1+s)u$. In the disjoint case take first endpoint $b v$ of the later edge. The Jacobian for these displacements, apart from the angular factors and $\dd v$ when present, is
$$
 b^{d(q-1)-1}(1+s)^{d-1}\dd b\,\dd z/n.
$$
The orientations count each ordered pair exactly once with the indicated factors. After multiplying by $n\dd x$ for the anchor and by the limiting factorial density $\lambda^q$, $r=\lambda^{1/d}b$ leaves the factor $\lambda\dd x$. The other sites in the ball of radius $3b$ have limiting Poisson count of mean $V r^d$. Conditional on the count they have limiting uniform positions after normalization. The ball contains all sites needed for the two edge stars when $s$ is small. With probability one at the tie there is no other equality at the threshold. Thus the local graph and (4) stabilize as $s\downarrow0$ for the indicated endpoint order. The restriction on cross distances likewise holds in the limit whenever the two edges interact. These calculations give (12) for the isolated pairs. Section 7 justifies neglecting other cases.

The midpoint void in Section 3 is necessary for any nonzero mark. In unit coordinates its volume is fixed and positive inside the sampling ball. For the ordered tie it suffices to exclude other random sites in that void. A closer point would also connect strictly to every site of the earlier link. Therefore the probability of a nonzero mark, conditional on $k$, is at most $(1-c_d)^k$. A fixed mark coordinate is bounded by a polynomial in $q+k$. On integrating in $r$ the weights have at most polynomial growth in $k$, proving finiteness and all the stated moment bounds. The integrals weighted by $1/r$ are also finite, as the shape and $d\ge2$ show. $\square$

*Completion of Theorems 2 and 3.* Every ordered tie constructed in Section 4 survives a relatively open set of variations of its directions and of the other locations at fixed unit birth length. All other inequalities with one are strict. All needed auxiliary points lie in the radius-three ball, with a positive probability of finding exactly those numbers of points in the chosen neighbourhoods and none elsewhere in the ball. Formula (12) therefore assigns positive mass to each stated mark. The relative link argument and Lemma 7 exclude all other single-field marks. $\square$

# 7. From local pairs to a joint Poisson law

Fix $0<\eta<R<\infty$ and restrict $b$ to $[\eta,R]$. A bounded range of either $w$ or $z$ can then be included in $z\le T$ by increasing $T$. We use the following list before applying any void or homology test.

* For Čech list every base with $I=1$ and a distinguished tip in the shell $0<h\le C_T/n$ of Section 5. Take $C_T$ large enough for (6), in all $1\le j<d$.
* For Rips list every ordered pair of edges of lengths $b$ and $b(1+s)$ with $0<s\le T/n$ whose sites are all within $b(1+T/n)$ of one another.

The sites of such an object form its support. Base permutations, and choices of orientations of a disjoint edge pair, count only once. An anchor can be any site of the support for tests of spatial proximity, up to a bounded enlargement of the test region.

**Lemma 11 (separation).** For any fixed $L<\infty$, the expected number of distinct listed objects in ordered pairs with anchors at distance at most $L$ tends to zero. The statement also holds for unit Poisson input in the whole space with the initial anchor in a window of volume $n$.

*Proof.* The integrated cost of the first object is bounded uniformly. Ignore voids, use its free anchor volume of order $n$, and change variables to $nh$ or $ns$ as in Sections 5 and 6. The other variables lie in bounded sets with bounded integration weights. Additional sites for a neighbouring second object lie within bounded distance of the anchor. Their factorial densities are bounded above by a constant. There are only finitely many patterns of shared labels. We show that the indicator of the second constraint tends to zero almost everywhere for these integrals.

We can first impose compact regularity restrictions on both objects. For a Čech object keep the base away from affine dependence, its centre weights away from zero and $\beta$ away from zero. For Rips keep all sites distinct and all cross distances away from the tied length. At the limiting configurations excluded equalities have measure zero in the parameter integrals. For example fixing a direction in a shared-edge configuration leaves a spherical section for the other at a prescribed cross distance. Disjoint edges have a free displacement $v$. In an ordered pair integral the cost of dropping an irregular object is bounded by taking that object first and integrating all free extra sites over a bounded set. Thus these costs tend to zero as the margins decrease, uniformly in the upper limit in $n$, by dominated convergence.

On this regular part a limiting tie is a smooth hypersurface, with the measures in Sections 5 and 6 locally absolutely continuous with respect to surface measure, including translation of the anchor. This follows directly from their polar coordinates with nonzero radial derivative of the tie constraint. For Rips take the difference of squared edge lengths. Its gradient in each participating site is nonzero, including a common endpoint since the other endpoints are distinct. For Čech use the constraint $|y-o|^2-a^2=0$ for tip $y$. The tip derivative is nonzero. Move one base vertex of centre weight $p>0$ in the normal direction $u$ of Section 5. The centre moves to first order by $p u$ per unit displacement and the radius has zero derivative. Indeed the Gram matrix of base differences is stationary to first order, so the barycentric weights have zero derivatives. The constraint derivative is therefore $-2a\beta p$.

The implicit function theorem applied to one coordinate of any removed site shows that projection of either tie measure onto any proper subset of the sites is absolutely continuous. If the second support omits a site of the first, the second tie is null by this projection and the free additional variables. If the second support strictly contains the first, apply the same theorem to a coordinate of an extra site in the second constraint. Holding the first configuration fixed gives a null section. These arguments may integrate the anchor over a unit cube by translation whenever just the relative positions are used.

On identical supports a Čech tie determines its distinguished tip by the sole zero barycentric coefficient of the common centre in the enlarged simplex. The base distances are pairwise different almost everywhere. Distances involving the tip give no further equalities almost everywhere, since each equality cuts a proper hyperplane section out of its sphere. This also separates the two filtrations. In a Rips triple another tie would require an equilateral triangle. In a disjoint pair the alternative matchings compare $|v|$ with $|v+u-a|$ or $|v+u|$ with $|v-a|$. Each equality cuts a hyperplane in $v$ except at $a=u$ or $a=-u$, null direction sets. Reversing the very same pair of edges is impossible at positive gap. This exhausts the cases, so dominated convergence proves the lemma. $\square$

*Proof of Theorem 1.* Give each listed object a local test and a mark. For Čech check the empty base ball, interior coface centre and earlier remaining facets as in Section 5, and keep the exact coface time when in range. Use the unit mark in the base degree. For Rips use (4) and discard the zero result. Require all remaining cross distances to be shorter than the earlier edge. The tests use fixed-radius neighbourhoods on the compact diameter range.

We check that these tests recover the actual events with probability tending to one. Discard any listed object with a listed neighbour in a sufficiently large fixed ball. For a Rips object discard also if **any** other edge in the local ball has length in $[b,b(1+T/n)]$. The extra cost tends to zero. In the single-object integral, almost every limiting tie has no such further equality at its threshold among the prescribed sites or any fixed number of other sites of continuous density. Integrate over up to two additional endpoints or condition on the local count. The same argument with (11) excludes failures of the Čech centre and facet conditions. All these negligible first moments stay negligible with any fixed polynomial weight in the number of local sites, by bounded local moments of all orders after the first tuple has been specified and Cauchy--Schwarz in the resulting finite measures.

Every actual Čech event must use a listed tip by (6), and the isolated tip gives exactly its coface time by Section 5. For Rips a birth with any death in range must have a listed neighbour edge by Section 3.1. If the interaction component of entering edges contained a third edge, one would be adjacent to one of the first two. Its endpoints would be in the local ball, a discarded case. Thus (4) gives the entire sequence of actual interval multiplicities with this birth and death. Discarding costs at most the relative source dimension for any fixed degree per birth, bounded by just such a polynomial. This proves agreement for the whole sequence in probability and for counts in each fixed degree in mean absolute error.

For clarity, consider mixed factorial moments of local event counts in disjoint continuity sets, allowing both types. In a moment of fixed order, group the tuple anchors into components by connecting anchors at distance at most a sufficiently large fixed constant, so that different components have disjoint test regions and no shared sites. Each component has bounded diameter depending on the moment order. Its first object costs a bounded integral as in Lemma 11, and its freely added sites cost at most a bounded factor, ignoring all further tests. A component of size at least two contributes $o(1)$ by applying Lemma 11 to a neighbouring pair and integrating the remaining free sites. These upper bounds multiply across components by the uniform bound on factorial densities.

Only the separated singletons remain. In their disjoint neighbourhoods the remaining Poisson sample is independent. For the fixed-size sample, conditional on the specified tuples, counts in the finitely many bounded neighbourhoods have multinomial law with cell probabilities of order $1/n$. For distinct interior macroscopic anchors they converge to independent Poisson counts with the corresponding local means, by the multinomial formula. The conditional positions converge in density to uniform positions within each ball, by continuity of $f$. Coincident macroscopic anchors and the boundary of $W$ have zero measure. Changing each anchor to its specified birth site shifts its rescaled position by $O(n^{-1/d})$ and changes the density factor by $o(1)$. Thus the bounded parameter integrals and the almost sure stability of each test yield the product of (1) for the moment. In particular, mixed moments factor also between the two filtrations.

These factorial moments determine the Poisson limit. For instance independently retain a point in each of finitely many disjoint sets with a prescribed probability for its set. The alternating finite inclusion-exclusion bounds for no retained point converge, as their order grows, to the exponential series with the summed thinned means. This determines the joint generating functions. On the compact scale range the first moments bound the total counts, and marks outside finite subsets can be discarded at arbitrarily small cost by truncating the local site count. With a bounded number of sites only finitely many vectors occur. This yields convergence for the stated finite measures, including the discrete marks. Moment bounds on the local counts also prove convergence of the fixed-degree expectations by the single-tuple computation.

Finally $w$ is a continuous function of $(x,z,r)$ on this scale range, with no mass on any fixed level. Lemma 6 removes the two diameter cutoffs for both types of thresholds, and the limiting measures have the corresponding integrable tails by (10) and (12). Formula (2) is the probability of no retained Poisson event. This completes the proof. $\square$

# 8. Intervals dying in bounded components

*Proof of Theorem 4.* We specify the weights by the same integrals as in the finite-sample theorem. In unit intensity restore the actual tie configurations and their environments before averaging the marks. More precisely write $\widehat\Lambda_F$ for the following measure.

* In (9) use weight $\sqrt2\,\beta a^d\dd\sigma(v)$ for the distinguished tip at $o+a v$. Keep the mark $\mathbf e_j$. Include an independent unit Poisson process outside the base ball, which is empty of other points as already accounted for by the exponential. Use $b=2a$.
* In (12) use $b=r$ and keep the locations inside the ball, dilated by $b$, with the specified sites and a nonzero mark. Add the independent unit Poisson process outside the ball.

On this full configuration, let $Q$ mean that $b/2\notin J$ and the graph component at diameter $b$ containing the prescribed sites is bounded. The graph includes all equality edges **after** the two operations. The prescribed sites lie in one component. Set
$$
 a_k=\int (2/b)^{\alpha_F}\,{\bf 1}_Q\,{\bf 1}_{\{m_j=k\}}\,
                   \dd\widehat\Lambda_F,\qquad k\ge1 .
 \tag{13}
$$
These weights have finite first moment in $k$ by Sections 5 and 6. Each positive value of $m_j$ in the support still has positive rate. We can dilate a strict example into an open range with $b/2$ above $J$, and require the absence of other sites in a bounded guard region. This works also for Čech with a regular base, a generic tip and an otherwise empty neighbourhood. The possible marks now follow from Theorems 1 and 2.

First consider $w\le t$ in the stationary process with births located in the observation window and $\eta\le b\le R$. The argument of Section 7 applies with constant density one and unrestricted surrounding sites. When the death component is finite, the relative calculation is valid within it. Every vertex in an incident simplex at a threshold up to death belongs to that component. In the exceptional-pair estimates one can work throughout with the larger list on the full sample. At an isolated pair the candidate death for Čech is the coface entry and for Rips the later edge. Thus we can apply the local tests and then require the restriction at that precise candidate time.

Initially replace boundedness by absence of a graph path from the tuple to distance $H$ from its anchor, for $H>10R$. This is determined by the points up to $H+2R$ for large $n$, by the first edge crossing the indicated radius. The extra test stabilizes in the single-tuple limit almost everywhere. Indeed the tuple and the graph threshold converge to the tie, the tuple is connected throughout, and all other relevant edges have strict inequalities almost surely. No other site lies exactly on the test sphere and the endpoints of $J$ are null for the diameter integration. The factorial moment proof therefore applies with this fixed larger test radius.

The cost of replacing the boundedness test tends to zero as $H\to\infty$ after taking the upper limit in $n$. To see this, in the anchored integral fix the base or the earlier edge, the limiting direction parameters and the entire background Poisson process. If the limiting component is bounded it is finite, with a positive gap in distance to every exterior connection at threshold $b$, by local finiteness. It remains bounded with the same sites for small perturbations. If unbounded, after deleting the finitely many prescribed sites an infinite background component is adjacent to one of them by a strict edge. This follows from local finiteness of the graph and the absence of ties involving the background. The edge remains present, and the background path stays available since the perturbed death diameter is at least $b$. Thus the exact boundedness indicator also converges almost surely. Dominated convergence in the anchored integrals, with the same local moment bounds, proves the asserted cost estimate. This uses no tail estimate on finite percolation components.

For an isolated pair a killing simplex contains the Rips death edge or the critical Čech coface, respectively. Its barycentre is within $O(R)$ of the anchor. In the Čech case the coface is critical on an isolated contributing tuple for all sufficiently small gaps almost surely in the limiting parametrization. At the tie all other local sites are strictly outside the base ball, so for a small perturbation its slightly enlarged circumball is still empty of them. Failures have vanishing cost by the single-tuple integral. For Rips any killing simplex at the later edge contains that edge. Rescaled displacements therefore vanish and the expected number lost at the boundary tends to zero by stationarity on an $O(R)$ strip. For all exceptional intervals use the intensity transfer of Lemma 6 before discarding them. It also removes the compact diameter cutoffs.

Consequently with $w\le t$ the limiting spatial processes of events with $m_j=k$ are independent Poisson processes of intensities $t a_k$. The factor $(2/b)^{\alpha_F}$ in (13) is precisely the change from $\dd z$ to $\dd w$. The convergence of expected interval counts gives
$$
 n H_{F,j}\big((t/n)^{1/\alpha_F}\big)\longrightarrow t A .
$$
There is no atom at a positive lifetime. For a specified finite set and fixed endpoint supports the positive lifetime is homogeneous of degree one, so any fixed positive level has zero volume by radial integration. Countable exhaustion suffices. Taking $t=1$ and squeezing between consecutive integers proves $H_{F,j}(\ell)\sim A\ell^{\alpha_F}$. Thus $n\ell_n^{\alpha_F}\to\tau/A$. The limit is diffuse in the threshold coordinate, so the asserted convergence follows.

For the definition by distinct spatial centres in [1], the barycentres of distinct killing simplices are distinct almost surely, by absolute continuity and countable exhaustion. Hence this convention counts each contributing interval, even though the rescaled centres within an event coalesce in the limit. For Rips with $2\le j<d$, some $a_k$ with $k\ge2$ is positive, giving $\sum_k a_k<A$. This proves the stated strict inequality of empty probabilities. $\square$

# 9. Rates for loops

For the finite samples of Theorem 1 let $N_{F,j}(u)$ count positive intervals of degree $j$ with $D/b-1\le u$. Let $L(a)$ be the intersection of the open unit balls at $0$ and a unit vector $a$, and $\lambda_d$ its volume.

**Proposition 12.** For every sequence $u_n>0$ tending to zero,
$$
 \frac{\E N_{F,j}(u_n)}{n u_n^{\alpha_F}}\ \longrightarrow\
 \int m_j\,\dd\Lambda_F .
 \tag{14}
$$
For Rips and $j=1$ this limit is
$$
 A_{\VR,1}=\frac1d\int_{|a-v|<1}
 \left(\lambda_d^{-2}-|L(a)\cup L(v)|^{-2}\right)
 \dd\sigma(a)\dd\sigma(v).
 \tag{15}
$$
Here $|\cdot|$ on sets denotes volume. In the plane, with $\lambda=2\pi/3-\sqrt3/2$,
$$
 A_{\VR,1}=\frac{\pi^3}{9\lambda^2(\lambda+\pi/6)} .
 \tag{16}
$$
The expected number of loops of all positive lifetimes divided by $n$ converges to $\kappa_d/(2\lambda_d)-1$ for Rips and $2^{d-1}-1$ for Čech.

*Proof.* For (14) repeat the single-tuple integrals with $h/u_n^{1/2}$ for Čech and $s/u_n$ for Rips, dividing the anchor volume and shell width by $n u_n^{\alpha_F}$. The proof of Lemma 11 uses only one shell width before taking a limit in the second indicator. It gives $o(nu_n^{\alpha_F})$ for the expected number of close pairs, regardless of whether this normalizing factor diverges or vanishes. The same holds for the other local errors in Section 7, including their polynomial weights. Bounds (6) and (7) with $x=u_n$ give summable tails after division. This proves (14).

By (5) only edges sharing an endpoint can contribute to (15). At the ordered unit tie the environmental sites must avoid $L(a)$ and have at least one point in $L(v)$. Neither of the nonshared prescribed endpoints is in the opposite strict link. For birth length $b$ and unit intensity the required probability is
$$
 e^{-b^d\lambda_d}-e^{-b^d |L(a)\cup L(v)|}.
$$
The radial integral against $b^{2d-1}\dd b$ gives (15).

In the plane a unit lens has area $\lambda$ by subtracting the two triangles from the two circular sectors. In polar coordinates about the common endpoint its radial length at angle $t$ from its axis is $\min(1,\max(0,2\cos t))$. For each $0<r<1$ the lens cuts out an angular interval of length $2\arccos(r/2)$ between $2\pi/3$ and $\pi$. A second axis at angle $\theta\le\pi/3$ increases the union length by precisely $\theta$ at each such radius. Thus the union area is $\lambda+\theta/2$. Formula (15) reduces to
$$
 2\pi\int_0^{\pi/3}
    \big(\lambda^{-2}-(\lambda+\theta/2)^{-2}\big)\dd\theta ,
$$
giving (16).

At each Rips edge with empty strict link or each Čech edge with empty open diameter ball, the relative homology is one-dimensional in degree one alone. Such an edge either gives a positive loop or merges two components. No other step does either, by Section 3. The total number of mergers is the number of sites minus one for a nonempty sample. The mean numbers of eligible edges per input site have the respective limits
$$
 \frac{d\kappa_d}2\int_0^\infty b^{d-1} e^{-c b^d}\dd b
 =\frac{\kappa_d}{2c},\qquad
 c=\lambda_d\ \text{or}\ \kappa_d/2^d.
$$
This uses the same local rescaling and void domination as before. Subtracting the mergers gives the stated limits. $\square$

For example (9) gives $C_{d,1}=2^{d-1}$. The total loop intensity is $2^{d-1}-1$. Dividing the coefficient of (10) for loops by this quantity gives the leading coefficient of the normalized cofacet intensity in [2, Section 9] in every dimension. Formula (10) for loops in dimensions two and three gives $8\sqrt2/\pi$ and $3\pi\sqrt2$ per site. Dividing by the respective limiting mean loop counts gives $8\sqrt2/\pi$ and $\pi\sqrt2$, agreeing with the linear coefficients in [2, Theorems 1.2 and 1.3] since $\sqrt{\log(D/b)}\sim\sqrt{D/b-1}$. The comparison here uses a ratio of expectations. The planar Rips value (16) is $1.3032346915122784367242446401730347751650\ldots$ per site. For a coefficient per loop divide it by $\pi/(2\lambda)-1$.

# 10. Checks and limitations

The proofs do not rely on numerical experiments. The accompanying programs test the local predictions exactly. A rational perturbation of the seven sites leaves $AB$ and $AC$ fixed and separates all other distances. The two endpoint insertions are consecutive. One program reduces the entire binary filtration up to the death edge. A separate computation clears coordinate denominators, constructs the two adjacent relative chain complexes and uses ternary ranks. For consecutive levels the kernel rank in (3) equals the dimension of the later boundary space intersected with the earlier relative chain space, less the earlier boundary rank. This follows since every later boundary supported in the earlier complex is already a cycle there.

\begingroup\small

| Input | Predicted entries at the pair | Check |
|:------------------|:------------------------------|:---------------------|
| Seven sites in three-space | $m_2=2$ at two gaps | Binary and ternary |
| Subsets of five transverse sites | $m_2=1,2,3,4$ | Binary and ternary |
| Nested pairs in a plane | Includes $m_3=m_4=1$ and a separate $m_5=1$ | Binary and ternary |
| Incidence construction in six-space | $m_4=m_5=1$ in characteristic two, zero in characteristic three | Full stage ranks and binary intervals |

Table: Selected exact checks. Each row records the entries at the designated pair, without constraining other endpoint pairs.

\endgroup

For the last row the finite complex has six vertices and ten triangular facets listed in the program. Its Betti numbers and the ranks immediately before, between and after the two insertions are recomputed separately. In this example the two outer stages have no positive homology in the tested degrees. Two rational interval calculations for (16) use the closed formula and an angular integral with the lens area obtained from its circular slices. They agree on the displayed truncation. The stress tests include removing a site, changing the gap and letting the gap grow past intervening edges. In a deeply nested construction a gap of $10^{-9}$ already includes three unwanted edges. Smallness depends on the other margins.

Theorems 1 and 4 describe rare short intervals. The support calculation does not estimate the sample size needed to see a given multiplicity. It allows sets of directions and other sites of very small volume. Theorem 1 uses an independent sampling model with continuous coordinates. Spatial dependence, measurement rounding or a hard minimum separation may change both the tie geometry and the probabilities. A comparison on particle data would need to distinguish shared endpoint pairs from different endpoints rounded into a common bin. A separate question is whether the marginal intensities in (12) depend on the characteristic for a fixed degree.

# Acknowledgement and disclosure

Text and code were produced with substantial help from AI systems. The author directed the work.

# References

[1] N. Chenavier and C. Hirsch. *Extremal lifetimes of persistent cycles*. Extremes **25**, 299--330 (2022). [doi:10.1007/s10687-021-00430-6](https://doi.org/10.1007/s10687-021-00430-6).

[2] E. Heo. *Near-diagonal asymptotics and the failure of strong universality in random Čech persistence*. [arXiv:2610.08257v1](https://arxiv.org/abs/2610.08257v1).

[3] H. Edelsbrunner, A. Nikitenko and M. Reitzner. *Expected Sizes of Poisson--Delaunay Mosaics and Their Discrete Morse Functions*. [arXiv:1607.05915v1](https://arxiv.org/abs/1607.05915v1).

[4] M. Goff. *Extremal Betti numbers of Rips complexes*. [arXiv:0910.0040v1](https://arxiv.org/abs/0910.0040v1).

[5] M. Schulte and C. Thäle. *The scaling limit of Poisson-driven order statistics with applications in geometric probability*. [arXiv:1201.5282v1](https://arxiv.org/abs/1201.5282v1).

[6] J. A. Barmak. *Star clusters in independence complexes of graphs*. [arXiv:1007.0418v1](https://arxiv.org/abs/1007.0418v1).
