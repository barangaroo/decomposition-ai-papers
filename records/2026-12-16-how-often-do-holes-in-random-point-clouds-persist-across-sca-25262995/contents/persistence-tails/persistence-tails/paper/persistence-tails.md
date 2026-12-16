---
title: "How often do holes in random point clouds persist across scales?"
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

For every positive interval of persistent homology, divide its death scale by its birth scale. We determine the orders of both tails of the limiting distribution of these ratios in random geometric complexes. For independent sampling with a positive continuous density on a compact convex body in $\R^d$, and $1\le j<d$, the limiting probability of a degree-$j$ ratio above $t$ is $\exp\{-\Theta(t^j\log t)\}$ for both Čech and Vietoris--Rips persistence. The probability of a ratio at most $1+x$ is of order $\sqrt{x}$ for Čech and $x$ for Rips. No positive affine change of the log-log ratio gives a common law across these filtrations or a left-skewed Gumbel law in either. Heo previously excluded the Gumbel law for Čech loops in dimensions two and three. Our argument counts late cofaces for short bars and large connected components for long bars. We give a proof without a death cutoff, including the convergence of empirical centering constants. The limiting ratio density is bounded above and away from zero on compact subintervals of $(1,\infty)$. For Čech with binary coefficients the leading logarithmic right-tail coefficient follows using the sharp vertex bound of Bobrowski and Skraba.

# 1. What the two ends of a persistence diagram measure

When balls grow around particles, some openings close almost immediately and others remain visible over many scales. A statistical model for the ratios of those scales has to account for both effects. Here the short lifetimes distinguish two commonly used constructions. The long lifetimes impose a different restriction on any proposed distribution.

A simplex in the Čech filtration requires a common intersection of balls. The Vietoris--Rips filtration requires pairwise intersections only. Figure 1 shows how the difference affects a short interval. The long-interval estimate will instead use the number of sites needed to carry a class over many scales.

The lower tail also matters in data analysis. For example, consider rounding the two scales until any relative difference of less than a fixed tolerance is invisible. The powers below predict how quickly the fraction of lost intervals falls as this tolerance decreases, after taking the large-sample limit.

![The two mechanisms in degree one, shown with enlarged gaps using the configurations in Section 4. Left, the height of the tip above the diametric circle of a segment changes the Čech ratio quadratically. Right, separating the closer pair of opposite vertices changes the Rips ratio linearly. The arrows indicate the perturbation direction.](figures/gaps.pdf){width=93%}

## 1.1. Background and scope of the question

For a ratio $u>1$ write $l(u)=\log\log u$. Bobrowski and Skraba [1, equations (1) and (2), pp. 3--4] proposed the transformation
$$
 A(l(u)-\bar l)-\gamma,
$$
where $\bar l$ is the empirical mean over the positive bars, $\gamma$ is Euler's constant, and $A=1/2$ for Čech and $A=1$ for Rips. Their Conjecture 2 proposes a common limiting distribution in a class of models. Their Conjecture 3 specifies the left-skewed Gumbel distribution with cumulative distribution function $1-\exp(-e^x)$ [1, pp. 4--5]. These are claims about the ensemble of bars. A result about the largest ratio alone would leave this question open.

Heo [2, Theorem 1.1 and Corollary 1.4] shows that for Čech loops in uniform binomial samples in the square and cube, the two centered limits differ and neither belongs to the indicated Gumbel family. His proof computes precise near-diagonal coefficients. Lemmas D.9 and D.10 there bound large ratios exponentially and remove the scale cutoff in those models. Remark 7.2 there considers random affine normalizations for those two Čech models. We do not claim the original disproof. Here we seek tail orders across filtrations and homology degrees. In particular, even if the scale and shift could be chosen freely for each law, the right and left tails together prevent an affine match between the two filtrations.

Bobrowski and Skraba [3, Theorems 3.1 and 3.2] establish limiting measures independent of the sampling density in their setting. Their convention [3, equation (3.1)] imposes a death cutoff tending to zero in the original coordinates while retaining the thermodynamic range. Lim, Bobrowski and Skraba [6] treat expected measures for triangulable spaces with a regularity condition and a curtailed filtration. We give a self-contained argument on convex bodies, including convergence for the unbounded centering statistic. For related work, Duy, Hiraoka and Shirai [8, Theorems 1.5 and 1.9] give convergence and support results in a stationary setting. Chazal and Divol [9, Theorem 3.3 and Section 5] give absolute continuity of expected diagrams for finite samples under their geometric hypotheses. We obtain uniform control of ratio intervals in Lemma 7, allowing passage to a density for the limiting ratio measure.

Bobrowski, Kahle and Skraba [4, Lemma 4.1 and Section 5] use component size and discretized cube boundaries to analyze extreme ratios. Those two ideas are central to our right-tail proof. For Čech over the binary field, Bobrowski and Skraba [7, Theorem 3.1 and Proposition 4.3] give a law of large numbers for the maximum and an asymptotically sharp lower bound on the required vertex count. We apply their geometric result in Proposition 8.

Chenavier and Hirsch [5, Theorems 2 and 3 and Corollary 2, pp. 305--306] identified different exponents for the shortest additive lifetimes in the two filtrations, restricting to bounded components and excluding a neighbourhood of a percolation threshold. Their examples in Section 4 and the first-cofacet method in [2, Section 3] are closely related to our short-interval argument. We make no use of claims on Poisson approximation of the shortest intervals. Our estimates concern the entire limiting ratio law and work over any fixed field.

\begingroup\small

| Source | Setting | Conclusion |
|:-------|:---------------------|:----------------------|
| [1] | Empirical transformed ratios | Conjectures 2 and 3 on a common limiting law and its form |
| [2] | Čech, degree one, dimensions two and three | Different limits, neither Gumbel |
| [3] | Poisson and binomial, with a cutoff | Limiting measures for fixed dimension, degree and filtration |
| [4] | Poisson cube, $1\le j<d$ | Maximum of order $(\log n/\log\log n)^{1/j}$ |
| [5] | Short additive lifetimes with restrictions | Distinct minimum exponents for the two filtrations |
| [7] | Poisson, Čech, binary field, their density class | Limiting constant for the maximum and a sharp vertex requirement |
| This paper | Convex body, both filtrations, $1\le j<d$ | Two tails, failure of Gumbel form and cross-filtration separation |

Table: The distributional questions and the comparison with extreme persistence. The hypotheses for this paper are in Section 2.

\endgroup

Table 1 separates the underlying questions. A search dated 16 December 2026 covered persistence ratios, null laws and strong universality, including later work on the conjectures. The search note records access limits. We make no priority claim.

# 2. Results

Let $d\ge2$ and let $W$ be a compact convex body with nonempty interior in $\R^d$. Take a probability density $f$ continuous and strictly positive on $W$ and zero off $W$. Continuity is required on $W$ in its relative topology. Take either $n$ independent points with density $f$ or an independent Poisson number of mean $n$ of such points.

Write $\Cech_b$ for the nerve of closed balls of **diameter** $b$ and $\VR_b$ for the clique complex on distances at most $b$. Fix a coefficient field. Use all positive-length intervals in degree $j$, $1\le j<d$, with no death cutoff. They have $0<b<D<\infty$ as endpoints since the sample has distinct sites almost surely and each filtration ends in a simplex. Write $U=D/b$ and let $P_n$ be the empirical probability measure of these ratios. On an empty list take a point mass at $e$, so that $\bar l=0$. Here $\Theta$ means bounded above and below by fixed positive multiples in the indicated limit.

**Theorem 1 (empirical laws and their tails).** For either filtration the number of positive bars divided by $n$ converges in $L^1$ to a finite positive constant. The measures $P_n$ converge weakly in probability to a deterministic law $P$ on $(1,\infty)$, and their mean measures converge weakly to $P$. The constant and $P$ depend only on $d,j$, the filtration and possibly the field. The law $P$ has a Lebesgue density bounded above and away from zero on every compact subinterval of $(1,\infty)$, up to null sets. For $U$ of law $P$,
$$
 \begin{aligned}
 \PP\{U\le 1+x\}&=\Theta(x^\alpha) &&(x\downarrow0),\\
 -\log\PP\{U>t\}&=\Theta(t^j\log t) &&(t\to\infty),\\
 \alpha&=\begin{cases}1/2&\text{Čech},\\1&\text{Rips}.\end{cases}
 \end{aligned}
$$
Moreover $\bar l\to\E l(U)$ in probability. For all fixed $A>0$ and $B\in\R$, the empirical laws of $A(l(U)-\bar l)+B$, with the transform applied to each bar, converge weakly in probability and in mean measure to the law of $A(l(U)-\E l(U))+B$.

**Corollary 2 (separation).** No two limiting laws of $l(U)$, one from Čech and one from Rips, are related by a positive affine map, even with different dimensions, degrees or coefficient fields in the stated range. None of the laws in Theorem 1 after any positive affine transformation of $l(U)$ is a left-skewed Gumbel distribution. The same exclusions hold for nondegenerate deterministic weak limits in probability under sample-dependent positive affine maps of the log-log ratios.

*Proof of Corollary 2.* Put $V=l(U)$. At $z\to\infty$ the two estimates give
$$
 \log\PP\{V\le -z\}=-\alpha z+O(1),
 \qquad
 \log[-\log\PP\{V>z\}]=j e^z+z+O(1).
$$
The second expression would be affine in $z$ for a left-skewed Gumbel law with arbitrary location and positive scale. If $V'$ has the same law as $aV+b$, $a>0$, the second expression forces $a=1$ by comparison at $(z-b)/a$. The first then forces equal values of $\alpha$.

For the last assertion suppose both the untransformed and the randomly transformed empirical laws converge weakly in probability to nondegenerate deterministic laws. Pass to a subsequence with simultaneous almost sure convergence and fix a realization there. Choose two levels in $(0,1)$ at continuity points of both limiting quantile functions, sufficiently far apart that both pairs of quantiles are distinct. This is possible by nondegeneracy and monotonicity. The sample quantiles converge at these levels by bracketing between nearby continuity points of the distribution functions. Positive affine maps carry the quantiles exactly, so the ratio of their two differences and then either level determine limiting affine parameters with strictly positive finite scale. The second limiting law is thus a fixed positive affine image of the first. $\square$

Table 2 gives the structure of the argument. All counting estimates will be made before dividing by the random number of intervals.

\begingroup\small

| Section | Main step | Purpose |
|:-------|:---------------------|:----------------------|
| 3 | Entry groups and empty regions | Control all large geometric scales |
| 4 | Timing of incident cofaces | Short lifetimes and integrability |
| 5 | Connected witnesses and moving sites | Right tail and density |
| 6 | Block approximation of ranks | Existence, normalization and centering |

Table: Proof map for Theorem 1. Finite-sample counts in Sections 3 through 5 are estimated in expectation per input point.

\endgroup

# 3. Counting changes at one scale

Rescale coordinates by $n^{1/d}$ without changing ratios. Write $W_n=n^{1/d}W$, $f_n(x)=f(x/n^{1/d})$ on $W_n$. The intensity $f_n$ is bounded between two positive constants. In factorial integrals the density for ordered distinct $m$-tuples is $\prod f_n(x_i)$ in the Poisson case. In the binomial case multiply by $(n)_m/n^m\le1$, with $(n)_m$ the falling factorial. The remaining process is respectively an independent process of the same intensity or $n-m$ independent draws of density $f_n/n$. These facts follow by summing over ordered choices of indices and, for Poisson, over the total count.

For any $y\in W_n$ a ball of radius $s\le\diam W_n$ centred at $y$ contains at least $c s^d$ volume in $W_n$. Indeed the homothetic copy of $W_n$ about $y$ of ratio $s/\diam W_n$ lies inside it. Hence after specifying a bounded number of points, emptiness for the remaining sample in such a ball costs probability at most $\exp(-c' s^d)$ for all sufficiently large $n$. Constants can change between displays.

For either filtration $F$ write $F_{b-}$ for the complex just before an entry time $b$. The relative chain complex of $(F_b,F_{b-})$ is spanned by the simplices arriving at $b$, with only faces arriving at the same time retained in their boundaries. By interval decomposition, births in degree $j$ at $b$ count the dimension of
$$
 H_j(F_b)/\operatorname{im} H_j(F_{b-}).
$$
This space injects into relative homology in degree $j$. Deaths count the dimension of the kernel of the map from the preceding homology, bounded by relative homology in degree $j+1$ by the exact sequence of the pair. This treats all simultaneous arrivals as one change.

**Lemma 3 (empty regions at changes).** For $R\ge1$ the expected number of positive bars with birth or death at least $R$ in the rescaled coordinates is at most $Cn\exp(-cR^d)$. The total expected count is $O(n)$, and the expected count born at diameter at most $u\le1$ is $O(nu^{dj})$.

*Proof.* In Rips all arriving simplices at $b>0$ contain the edge of length $b$, almost surely unique by absolute continuity. Every vertex in them lies within $\sqrt3\,b/2$ of the edge midpoint, by the parallelogram identity. If a sample point lies within $b/10$ of that midpoint, adjoining it to any arriving simplex stays in the complex and keeps the arrival edge. Coning to the point contracts the relative chains. Indeed an older face of an arriving simplex stays older on adjoining the point. Therefore a change requires an empty open ball of radius $b/10$ there.

For Čech, group all arriving simplices by the centre of the smallest enclosing ball, of radius $b/2$. Its centre is unique by strict convexity of squared distance, and lies in the convex hull of the boundary sites by separation. An arriving face and an arriving coface have the same centre, so the relative complex is the direct sum of the groups. A group with an interior sample point in its enclosing ball is contractible at the chain level by coning to that point. Indeed any earlier face can still be covered at smaller radius together with the interior point. Interpolate slightly from the present centre towards a centre giving a smaller radius for the face, keeping the strict slack at the interior point. Thus only groups with empty open ball can contribute a change.

In either filtration, for a simplex of dimension $i$ charged to an entry in $[s,2s)$, choose one vertex and integrate the other $i$ vertices within $2s$ of it. The void just found depends on the simplex alone and is centred in $W_n$. The expected number with the required void is at most $C n s^{di}\exp(-c s^d)$, using the factorial integral for $i+1$ points. A Čech diameter can be as large as twice the window diameter, but its required radius is within the window diameter. Sum over dyadic scales with $i=j,j+1$ for the large and total estimates, and $i=j$ for small births. $\square$

# 4. How close can a positive interval be to the diagonal?

**Lemma 4 (short intervals).** For $0<x<x_0$ the expected number of bars with $1<U\le1+x$ is between $c n x^\alpha$ and $C n x^\alpha$, for all sufficiently large $n$ with constants independent of $x$.

*Proof of the upper estimate.* Fix an entry $b$ and put $B=(1+x)b$. Among the classes born at $b$, the number dead by $B$ is the kernel dimension of the induced map
$$
 H_j(F_b)/\operatorname{im}H_j(F_{b-})\ \longrightarrow\
 H_j(F_B)/\operatorname{im}H_j(F_{b-}).
$$
Use the injection of the source into relative homology from Section 3 and then into the vector space of arriving $j$-chains modulo boundaries of arriving $(j+1)$-chains. The second injection just forgets the cycle condition. For Čech project away the summands contracted in Lemma 3, which have zero homology. For Rips discard the whole group if contracted there.

A representative of a kernel element agrees at $B$ with an earlier cycle modulo a boundary. Project this chain identity onto the remaining arriving $j$-simplices at $b$. The earlier cycle vanishes. Boundaries at or before $b$ give zero in the quotient. The other columns used are boundaries of $(j+1)$-simplices arriving in $(b,B]$. Therefore the kernel dimension is bounded by the number of remaining $j$-simplices $\sigma$ with **some** incident coface entering strictly later but no later than $B$. This only counts rows where those projected columns can be nonzero. No particular pairing between an interval and a coface is asserted.

For Rips the extra vertex of such a coface must lie at distance in $(b,B]$ from at least one vertex of $\sigma$. The available volume is $O(x b^d)$. For Čech write $z$ for the centre of $\sigma$ and $r=b/2$. The extra vertex is outside its closed ball. An enclosing centre $z'$ for the coface at radius $(1+x)r$ satisfies
$$
 |z'-z|^2+r^2\le (1+x)^2r^2.
$$
Indeed take the weighted average of squared distances to the active sites with barycentre $z$. The extra vertex must consequently lie within $r(1+x+\sqrt{2x+x^2})$ of $z$. Its shell has volume $O(\sqrt{x}\,b^d)$.

Integrate over the simplex and this extra vertex. Keep the emptiness requirement of Lemma 3 for all other sites. The expected count with $s\le b<2s$ is bounded by $C n x^\alpha s^{d(j+1)}\exp(-c s^d)$. Summing over all dyadic scales proves the upper estimate. $\square$

*Proof of the lower estimate.* We give configurations in a fixed bounded room. Each has diameter bounded above and below, and is protected by a fixed empty region so that no other point joins the component through the indicated death. In the scaled window one can put at least $c n$ disjoint translates of the room for large $n$. If a configuration of a fixed number $m$ of labelled sites occupies a set of product volume $v$ in a room, its probability with no other points in the room is at least $c_m v$. Integrate over the labelled sites, use the intensity lower bound, divide by at most $m!$ for choices of labelling and use the positive lower bound on the probability of avoiding the remaining room. This argument uses neither independence of rooms nor any restriction on observations outside them.

For Čech choose $j+1$ sites near the vertices of a regular $j$-simplex of circumradius one. Work in their affine span with circumcentre $z$ and circumradius $r$. The centre is in the relative interior of this base, uniformly so in small fixed neighbourhoods. Take an additional site $z+r(1+h)v$ where $v$ is a unit vector in a small fixed cone about a normal to the base and $0<h<c_0\sqrt x$. The cone may be taken measurably by using the normalized projection of a fixed normal. Write $u$ for the unit direction of the normal component of $v$, and $\beta=v\cdot u$, bounded below by a positive constant. In the affine span of all the sites the circumsphere has centre $z+\tau u$ and radius $(r^2+\tau^2)^{1/2}$, with
$$
 \tau=\frac{r((1+h)^2-1)}{2(1+h)\beta}.
$$
For small positive $h$ this centre is interior to the full simplex. The coefficient of the tip is $\tau/(r(1+h)\beta)$, and after subtracting that contribution the remaining normalized barycentre lies within $O(h)$ of $z$ on the base. Thus the circumsphere is the minimal enclosing sphere.

At the regular configuration with $h=0$, every facet except the base fits in a ball of strictly smaller radius than $r$. Its vertices on the sphere have convex hull missing the centre, so one can move the centre slightly towards them. This persists in small fixed neighbourhoods. Hence the last facet appears at diameter $2r$, the full simplex later, giving one interval of ratio $\sqrt{1+\tau^2/r^2}$. This is in $(1,1+x]$ for $c_0$ sufficiently small. The set of allowed configurations has volume at least $c\sqrt{x}$ by radial integration. The estimates are uniform over the base neighbourhoods and the chosen directions.

For Rips start with the $j+1$ pairs $\pm r_i e_i$ on orthogonal axes. Take $r_i=1$ except for one pair of radius $r$. For $j\ge2$ the largest cross distance, meaning a distance between different pairs, is $\sqrt2$ near $r=1/\sqrt2$. For $j=1$ it is $\sqrt{1+r^2}$ near $r=1/\sqrt3$. In either case the shortest within-pair distance $2r$ crosses the largest cross distance at the indicated value. The other within-pair distances remain strictly larger.

This crossing gives product volume of order at least $x$. For precision, vary one site of the short pair along its axial direction, keeping its other coordinates and all coordinates of the other sites in small fixed open neighbourhoods. At the indicated configuration the derivative of the short-pair distance is one. The derivatives of cross distances involving the moving site are bounded strictly below one in absolute value, and the other cross distances are constant in this parameter. On a fixed interval about the crossing these inequalities persist with a fixed gap, even for the maximum of the cross distances by the Lipschitz bound. Shrink the other neighbourhoods so the endpoint signs of the difference remain opposite. The parameter set with positive difference at most $c_1x$ then has length at least $c_2 x$, by the upper Lipschitz bound.

Between the last cross edge and the short-pair edge the complex is the join of $j+1$ pairs of points, the boundary of a crosspolytope. It has one degree-$j$ class. A proper subcomplex omitting a facet has no such class since an oriented top cycle must use all facets, by adjacency across their common codimension-one faces. After the short-pair edge enters, its endpoints are cone vertices. This gives a ratio in $(1,1+x]$ for small enough $c_1$. The room estimate proves the lower bounds. $\square$

# 5. Long-lived intervals

We include a geometric count for use over any field. It is an alternative proof of the scale in [4, Lemma 4.1] for the present purpose.

**Lemma 5 (birth component).** If a nonzero homology map in degree $j$ goes from $b$ to $D>b$, some connected component at birth supporting that map contains at least $c_d(D/b)^j$ points. The same estimate holds for each component contributing a nonzero image.

*Proof.* Consider Čech and one contributing component with vertex set $V$. Write $U_a$ for the union of radius-$a$ balls around $V$. Survival in the full sample implies survival internally. By the nerve lemma the map can be tested using offsets at radii $a=b/2$ and $A=D/2$. One can use regular radii slightly inside the interval and open balls. The partition-of-unity maps to the nerves are compatible up to homotopy since the two supports at any point give a simplex in the later nerve. Passing to the endpoints of the estimates gives the stated bound.

Set $s=(A-a)/(2\sqrt d)$ and suppose $s>4a$, since a bounded ratio costs only a change of constant. Translate a cubical grid of mesh $s$ uniformly modulo a period. For each point of $V$ the probability of lying within $2a$ of grid hyperplanes in at least $j$ coordinate directions is at most $\binom dj(4a/s)^j$. If $|V|$ times this bound is below one, choose a translate where no such point exists.

In each coordinate send intervals to their midpoints, interpolating continuously between successive values over the strips of width $a$ on each side of a grid point. In $U_a$ at most $j-1$ coordinates can be in the interpolating strips. Thus the resulting product map has image in the $(j-1)$-skeleton of the grid on cell centres. It moves points by at most $\sqrt d\,s$, and all closed faces of that skeleton meeting the image also lie within $U_A$, since this adds at most $\sqrt d\,s$. The straight homotopy to inclusion stays in $U_A$. Factoring through the finite union of those faces contradicts survival. This proves the count.

For Rips use $\Cech_b\subseteq\VR_b\subseteq\Cech_{2b}$. A surviving Rips cycle in the component at $b$ survives internally in Čech from $2b$ to $D$ when $D>2b$. Apply the count there. Smaller ratios require only one point for the estimate. $\square$

**Lemma 6 (long intervals).** For all sufficiently large $t$, the expected number $N_n(t)$ of positive bars with ratio above $t$ satisfies
$$
 e^{-C t^j\log t}\ \le\ \liminf_{n\to\infty}\frac{N_n(t)}n
 \ \le\ \limsup_{n\to\infty}\frac{N_n(t)}n
 \ \le\ e^{-c t^j\log t}.
$$
The upper bound with possibly different $c$ holds uniformly for all sufficiently large $n$ and $t$.

*Proof.* Choose $R$ by $R^d=t^j\log t$. Lemma 3 handles all deaths above $R$. Other qualifying bars have birth at most $a=R/t$, tending to zero since $j<d$. By Lemma 5 any contributing component at birth has at least $m=\lfloor c_0 t^j\rfloor$ vertices for a fixed sufficiently small $c_0>0$.

For a fixed birth $b$ the number of bars surviving beyond $tb$ at that birth is bounded by the number of arriving $j$-simplices in such components. Indeed the map to $tb$ is a sum over components, and modulo the images of older classes each component contributes at most its number of new $j$-simplices. Each such simplex extends to a connected set of $m$ vertices using edges of length at most $a$, by adding adjacent vertices. Take $t$ large so $m>j+1$. Over all births the number is at most $\binom{m}{j+1}$ times the number of connected $m$-subsets at this scale, since each simplex arrives once.

Count the subsets by a spanning tree. On $m$ named vertices there are at most $m^{m-1}$ trees, by specifying each non-root parent with a fixed root. Integrate the root over the window and each child within $a$ of its parent, bounding densities from above. Divide by $m!$ since a subset admits every ordering. The resulting expectation is at most
$$
 C n \frac{m^{m-1}}{m!}(C a^d)^{m-1}
 \le C' n (C' a^d)^{m-1}.
$$
Now $a^d=t^{j-d}\log t$. Together with the polynomial factor for the simplex this proves the upper estimate.

For the lower bound start with the boundary $S$ of $[-1,1]^{j+1}$ in a coordinate plane and all grid sites of spacing $1/M$ on it, $M=\lceil C_1 t\rceil$. Their number $m=(2M+1)^{j+1}-(2M-1)^{j+1}$ is of order $t^j$. Perturb each by less than $1/(10M)$ in the ambient space. The balls of radius $(1+\sqrt j)/M$ cover $S$. Up to radius $1/2$ their union projects onto the coordinate plane avoiding zero, so the fundamental class of $S$ persists from this covering radius to radius $1/2$ by the nerve comparison. The nonzero Čech map from diameter $2(1+\sqrt j)/M$ to diameter one factors through the Rips map from the same initial diameter to $1/2$. Thus both ratios exceed $t$ for sufficiently large $C_1$.

For each fixed $t$ put copies in disjoint rooms of a fixed large side depending only on $d$, as in Section 4. Require one point in each indicated small ball and none elsewhere in the room, with enough empty space to prevent contact with any external point through the tested scales. The Poisson probability is at least $e^{-C}(c M^{-d})^m$. For binomial points the additional factorial factor $(n)_m/n^m$ tends to one for fixed $t$, and the probability of avoiding the rest of the room is bounded below. The small balls are disjoint, so the $m!$ possible assignments cancel the count factorial. Contributions in successful rooms are independent summands in the homology map through the same two thresholds. At least $c n$ rooms fit for large $n$. Taking expectations gives the lower bound. $\square$

## 5.1. Varying the sites responsible for a birth

Weak convergence alone would not control the fraction of intervals above a specified ratio. We give a uniform bound for intervals of ratios away from one. The argument allows a distant killing simplex.

**Lemma 7 (interval probabilities).** Let $I$ be a compact subinterval of $(1,\infty)$. There are constants $0<c_I<C_I<\infty$ such that for all sufficiently large $n$, and $(a,a+h]\subset I$,
$$
 c_I h\le \frac1n\E\#\{a<U\le a+h\}\le C_I h .
$$

*Proof of the upper bound.* Fix a birth level $b$. For $v\ge b$ use the relative kernel
$$
 E(b,v)=\ker\{H_j(F_b,F_{b-})\longrightarrow H_j(F_v,F_{b-})\}.
$$
Its dimension equals the number of intervals born at $b$ and dead by $v$. Indeed the connecting homomorphism to $H_{j-1}(F_{b-})$ vanishes on this kernel by naturality. Thus every kernel element comes from an absolute class. The injection and quotient description in Section 4 now give the equality.

Use as birth tuple the two ends of an entering edge for Rips. For Čech use the $j+1$ sites of a $j$-simplex entering in an empty group of Lemma 3. For absolutely continuous inputs there is almost surely no additional site on the sphere determined by an affinely independent support of a minimal ball. This follows by conditioning on the support and using finiteness. Hence an empty group consists of just the supporting simplex, since its centre lies in the relative interior of a minimal support. These choices cover every birth of positive length. An upper count may overcount a level.

Let $m$ be the tuple size. Anchor one tuple site and write the other displacements as $b y_i$, where the normalized tuple, including zero, has entry diameter one. This decomposes displacement volume as $b^{d(m-1)}\dd b/b$ times a finite shape measure, by ordinary polar coordinates and homogeneity. The entry diameter on the unit sphere of displacement space is bounded above and away from zero. Hold the anchor, shape and all other sites fixed, treating $b$ as the variable. Densities for the specified tuple can be bounded from above throughout this integration.

For $b'\ge b$ the entry diameter of every simplex increases by **at most** $b'-b$. Its displacement vectors, with repetitions allowed, are a subset of the normalized tuple times $b'-b$. For Rips apply the triangle inequality. For Čech add the two enclosing balls by adding their centres and radii. Thus the identity on labels gives inclusions of the old and current complexes at the two births. It also gives an inclusion of complexes at target diameters $v,v'$ whenever $v'-b'\ge v-b$. Here a subscript such as $F_{b'}$ refers to the configuration at parameter $b'$.

Restrict $s\le b<2s$. Except on finitely many endpoints, the relative chain groups at birth in dimensions $j-1,j,j+1$ are constant on at most $C(1+N)^{j+2}$ successive subintervals, where $N$ counts the other points within $5s$ of the anchor. In fact membership of each simplex both before and at birth is monotone in this parameter. An arriving simplex incident to a moving site uses only the indicated local sites. A simplex entirely fixed can be an arriving simplex only at an isolated parameter. Drop those finitely many values without splitting the intervals at them, since elsewhere the fixed simplices contribute no relative coordinates. The resulting identifications on each interval preserve boundaries and are induced by inclusions. The common relative homology group has dimension at most $C(1+N)^{j+1}$.

Within such an interval put $Q=1+h/(a-1)$. When $b'\ge Qb$ the inclusions of pairs give
$$
 E(b,(a+h)b)\ \subseteq\ E(b',ab')
$$
under this identification, since $(a+h-1)b\le(a-1)b'$. Consequently on any geometric progression of ratio $Q$ the sum of the dimension differences
$$
 \dim E(b,(a+h)b)-\dim E(b,ab)
$$
is at most the common dimension. Integrate these progressions over their initial log-coordinate modulo $\log Q$. Ignoring exceptional tuples and parameters is valid by Fubini. The integral of the count on the shell with respect to $\dd b/b$ is bounded by $C(1+N)^{2j+3}\log Q$.

When integrating, keep a level only when the chosen tuple is a birth tuple as specified above. This can only decrease the preceding estimate. There is a uniform void cost for any retained nonzero count. The required empty region from Lemma 3 has radius at least $s/10$ and centre in $W_n$ within $2s$ of the anchor. Cover the possible centres by a fixed bounded number of balls of radius $s/40$, centred in this intersection, using a maximal separated set. At least one concentric ball of radius $s/20$ contains no other sample site. This event for the remaining sample, independent of the integration variable, has probability at most $C e^{-c s^d}$ by Section 3 for any feasible shell. The moment of any fixed power of $1+N$ grows at most polynomially in $1+s$, by factorial moments. Cauchy--Schwarz absorbs this polynomial into the exponential after decreasing $c$.

Restoring the displacement volume and integrating the anchor and shape gives at most
$$
 C n s^{d(m-1)} e^{-c s^d}\log Q
$$
per dyadic shell. Summation and $\log Q\le h/(a-1)$ prove the upper bound. $\square$

*Proof of the lower bound.* Take an isolated configuration from Lemma 6 whose maximum ratio exceeds $\sup I$. Orthogonally project it onto a generic line so all projections are distinct. Interpolate linearly between the projected and original configurations, preserving distinctness. On the line the complexes have no positive-degree bars, by the nerve of intervals and the common-intersection property of pairwise intersecting intervals. Give an empty maximum value one.

The maximum ratio along this segment in configuration space is uniformly Lipschitz, even on a sufficiently thin closed tube of parallel segments. The minimum pair distance stays positive and all scales are bounded. When sites move by at most $\delta$, a map surviving from $b$ to $D$ factors through the new map from $b+2\delta$ to $D-2\delta$ if these scales are ordered. Otherwise $D/b\le1+4\delta/b$. Interchange the configurations and approach each endpoint from inside a bar. This gives the asserted Lipschitz bound.

Choose a small cross section transverse to the segment so that each translated path starts with maximum below $I$ and ends above $I$. The one-dimensional measure of parameters taking that maximum into $(a,a+h]$ is at least a constant times $h$, by continuity and the Lipschitz bound. Fubini gives the same product-volume lower bound for the configurations. Use the room estimate from Section 4, with space to avoid contact through all internal scales. $\square$

## 5.2. A sharper comparison in the binary Čech case

**Proposition 8 (logarithmic coefficient).** For Čech with binary coefficients put
$$
 \lambda_j=\lim_{\delta\downarrow0}\delta^j N_\delta(S^j),
$$
where $N_\delta$ counts the smallest number of ambient balls of radius $\delta$ centred on the unit sphere needed to cover it. Then the law of Theorem 1 satisfies
$$
 \lim_{t\to\infty}\frac{-\log\PP\{U>t\}}{t^j\log t}=(d-j)\lambda_j .
$$

*Proof.* The covering limit is due to Anderson, Reznikov, Vlasiuk and White [10, Theorem 4], as credited in [7, Theorem 4.2]. Their result applies to the smooth unit sphere, whose normalized Minkowski content is its area by the tube formula. Their optimal radius for $N$ centres is asymptotic to a positive constant times $N^{-1/j}$. Inverting the two inequalities with fixed arbitrarily small relative slack gives the displayed covering limit. By [7, Proposition 4.3], for any fixed $0<\delta<1/10$ the vertex count in the upper estimate of Lemma 6 can be taken to be $\lfloor(1-\delta)\lambda_j t^j\rfloor$ for large $t$. Use $R^d=K t^j\log t$ with a fixed sufficiently large $K$ to make the contribution from late deaths negligible at the displayed rate. The tree estimate has exponent at most
$$
 -(1-\delta)(d-j)\lambda_j t^j\log t+o(t^j\log t).
$$

For the other direction take a minimal net on the unit $j$-sphere of covering radius $(1-4\delta)/t$, as in the efficient covering method of [7, Section 5]. Keep a maximal $\delta/t$-separated subset of the net. Perturb each retained site in a disjoint ambient ball of radius $\delta/(4t)$. The perturbed sites cover the sphere by balls of radius $(1-2\delta)/t$. Projection onto its $(j+1)$-plane avoids the origin through radius $1-\delta$ for large $t$. Hence the fundamental class gives a ratio above $t$. Now multiply all lengths by $t^{j/d}$. A protected room has volume $O(t^j)$, and the prescribed small balls have individual volume $c_\delta t^{j-d}$. There are at most $(\lambda_j+o(1))t^j/(1-4\delta)^j$ of them. The Poisson room probability is at least the product of these volumes times the corresponding lower density powers and $e^{-C t^j}$. For fixed $t$ the binomial factorial factor tends to one. There are at least $c n/t^j$ rooms as $n\to\infty$.

Both expected counts per point pass to the limiting law after dividing by the limiting mass, by the convergence proved below and Lemma 7. The room count gives the reverse bound on the exponent with factor $(1-4\delta)^{-j}$ in place of $1-\delta$. Let $\delta$ decrease to zero. $\square$

# 6. Convergence of the whole sample

*Proof of Theorem 1.* Work in the scaled coordinates. Let $\xi_n$ be the random measure putting mass $1/n$ at each endpoint pair $(b,D)$ in the open set $T=\{0<b<D<\infty\}$. We need control near the boundary of $T$, including points that could otherwise disappear into the diagonal.

## 6.1. Ranks at fixed scales

For $0<u<v$, the mass of $Q_{u,v}=\{b\le u,\ D>v\}$ equals $1/n$ times the rank of the map from $u$ to $v$. Partition space into half-open cubes of side $L>4v$ and retain only cubes contained in $W_n$. Replace the complex at each scale by the disjoint union of the corresponding complexes within retained cubes.

The absolute change in rank is at most the number of omitted $j$-simplices at $u$ plus omitted $(j+1)$-simplices at $v$. Indeed in the square of homology maps the left vertical inclusion has cokernel bounded by the former count, and the right has kernel bounded by the latter, by the relative sequence. The rank of the composite along the square gives both inequalities.

An omitted simplex has a vertex in the discarded region or within $v$ of a grid plane. The discarded volume is $o(n)$ for fixed $L$ since $\partial W$ has volume zero. The grid strips in retained cubes have volume at most $C n v/L$. Integrating the other vertices within distance $v$ of the designated one bounds the expected absolute change divided by $n$ by $C_v/L+o(1)$. This argument also applies to cubes growing at constant intensity.

For a homogeneous Poisson process of intensity $\lambda$ write $r_{\lambda,L}(u,v)$ for the expected rank per unit volume in a cube of side $L$. The block comparison on a cube of side $H\to\infty$ gives
$$
 \limsup_{H\to\infty}|r_{\lambda,H}(u,v)-r_{\lambda,L}(u,v)|\le C_v/L.
$$
Hence a limit $r_\lambda(u,v)$ exists by the Cauchy criterion. The estimates are uniform for $\lambda$ between the bounds on $f$ and also hold at $\lambda=1$. Scaling coordinates gives
$$
 r_\lambda(u,v)=\lambda\,r_1(\lambda^{1/d}u,\lambda^{1/d}v).
$$

For fixed $L$ the sum of the retained block ranks divided by $n$ converges in $L^1$ to
$$
 \int_W r_{f(x),L}(u,v)\dd x.
$$
Here are details for dependence in the binomial case. In any one or two specified distinct blocks, counts have binomial or multinomial law with individual cell probabilities of order $1/n$. Their joint probabilities for each fixed choice of counts differ by $o(1)$ uniformly from those of independent Poisson variables with the corresponding means. This follows by expanding the factorials and the probability of avoiding the blocks. For Poisson input this comparison is exact. By uniform continuity and the positive lower bound, the means differ uniformly by $o(1)$ from $L^d f(y/n^{1/d})$ at block centres $y$. Conditional on the counts, the point densities on each block differ by a factor $1+o(1)$ from uniform. Block ranks are bounded by a fixed power of the counts, which have uniformly bounded moments of every order by factorial moments. Truncation therefore gives the single-block expectation approximation and pairwise covariances $o(1)$ uniformly. The homogeneous expectation is continuous in intensity by the same truncation. A Riemann sum and the variance bound give the stated convergence.

The omitted-simplex estimate followed by $L\to\infty$ now proves $L^1$ convergence of $\xi_n(Q_{u,v})$ to $\int_W r_{f(x)}(u,v)\dd x$. Domination in this last integral follows from the expected count of $j$-simplices per unit volume.

## 6.2. Endpoint and ratio measures

The measures $\E\xi_n$ have bounded mass and are tight on $T$ by Lemmas 3 and 4. Indeed one may restrict first to $b\ge\delta$ and $D\le R$, and then to $D/b\ge1+\eta$. Every weak subsequential limit has atomless endpoint marginals. To see this, count all $i$-simplices entering in $[a,a+h]$, with $i=j,j+1$ and $a>0$. Anchor one vertex and integrate the $i$ displacements. The sublevel set for entry at most one is bounded, and the entry functional is homogeneous of degree one. Thus the expected count divided by $n$ is at most
$$
 C_i\big((a+h)^{di}-a^{di}\big).
$$
A slightly enlarged open interval and passage to the limit give the assertion.

Consequently every such limit takes the prescribed rank values on all $Q_{u,v}$. Differences of these values determine the mass of any rectangle separated from the diagonal. These rectangles determine a finite measure on $T$. Write $\mu$ for the resulting limit for unit intensity on the growing cube, and $S_a(b,D)=(ab,aD)$. By the scaling of ranks the limit for the general input is
$$
 \nu=\int_W f(x)(S_{f(x)^{-1/d}})_*\mu\dd x.
$$
The same convergence holds for the random measures against bounded continuous tests in $L^1$. In fact convergence on the separated rectangles holds in $L^1$ by the rank calculation. Cover a tight compact subset by finitely many small disjoint grid rectangles, with half-open edges and closures in $T$, using a common fine grid. Uniform continuity on a compact neighbourhood controls the error there. The expected mass outside is as small as desired by tightness. The same proof includes the constant test one.

Since $\int_W f=1$, the total mass $\rho$ and the ratio image of $\nu$ coincide with those of $\mu$. Also $\rho>0$ by the lower estimate in Lemma 4. Division by the random total mass gives the probability limit $P$ of the statement. Bounded tests give convergence of mean probability measures as well. For subintervals of a compact interval inside $(1,\infty)$, the upper bound in Lemma 7 passes to open intervals by weak convergence of the expected measures. This implies absolute continuity and a locally bounded density. All finite ratio levels are therefore continuity points, so both bounds in Lemma 7 transfer to $P$ after division by $\rho$. Lebesgue differentiation gives the lower density bound. Lemmas 4 and 6 transfer in the same way.

## 6.3. The empirical shift

The same tail bounds before division show uniform integrability of $l(D/b)$ against $\E\xi_n$ for all sufficiently large $n$. In the negative tail the level $-z$ corresponds to excess at most $2e^{-z}$ for large $z$, and in the positive tail the level $z$ corresponds to ratio $\exp(e^z)$. The resulting tail integrals, including the level times the tail probability, vanish uniformly. Truncating the test and then removing the truncation proves convergence of $\int l(D/b)\dd\xi_n$ in $L^1$. Division by $\xi_n(T)$ proves convergence of $\bar l$ in probability, since the limiting mass is positive. For a bounded continuous test of the shifted variable, restrict $l$ to a compact interval of arbitrarily high limiting probability. Uniform continuity on a slightly enlarged transformed interval absorbs the shift error in probability. Boundedness then gives convergence in expectation. This completes the proof. $\square$

# 7. Exact checks on small configurations

In the extracted archive run

```
cd verify
python3 check.py
python3 stress.py
```

The final lines are

```
Exact endpoint pairs agree in all 20 configurations.
46 comparisons agree. Five mutations and optimized execution rejected.
```

Both programs use the standard library and exact arithmetic. On an Apple M5 Max with Python 3.9.6 each took under two seconds in a timed run. The optional figure script uses Matplotlib.

For each degree $j=1,\dots,5$ use $h=2^{-10},2^{-18}$. For the Čech example of Section 4 with $r=\beta=1$, the squared birth and death diameters are
$$
 \left(4,\ 4+\left(1+h-\frac1{1+h}\right)^2\right).
$$
For Rips in degree one put $r^2=1/3+h$. The pair is $(4/3+h,4/3+4h)$. As an additional test for higher degrees the programs place $m=j+1$ pairs on axes in a single plane. Consecutive axes make angle $2\arccos c$ for $c=(16m^2-1)/(16m^2+1)$. One end axis has radius $c+h$ and all others have radius one. The pair is $(4c^2,4(c+h)^2)$ in the tested cases. The exact comparisons include all cross edges. These planar configurations can also be embedded in the dimensions of Theorem 1.

The main program determines the smallest enclosing balls from their supporting sites and reduces boundary columns over the binary field. The second computes the unperturbed filtration values by separate formulas, and reduces reverse coboundaries over the ternary field. It includes ten zero-gap cases and sixteen perturbed configurations, with a common input filtration for the two reductions in the perturbation tests. Both reductions use Euclidean inputs. An exact check of the anchored Gram matrix rejects non-Euclidean distances in the main filtration routine. The second script tests damaged inputs and both scripts reject execution with assertions disabled. The checks concern finite examples only. The tail estimates and convergence are proved on paper.

# 8. Scope and implications

In the setting of Theorem 1, a Gumbel approximation to the centre of a transformed histogram must eventually overestimate the upper-tail probability. The two powers at the origin predict different sensitivity to the resolution at which short intervals are recorded. For example, the probability under the limiting law of discarding a bar by excluding ratios at most $1+x$ decays as a square root for Čech and linearly for Rips, up to constant factors. This is a statement about taking the large-sample limit first. It gives no calibration at a varying finite-sample threshold.

Theorem 1 gives orders, with the sharper logarithmic coefficient in Proposition 8 restricted to binary Čech persistence. For this last statement we rely on the geometric results in the cited preprint [7]. It concerns independent locations with the stated density bounds. Hard-core constraints, lattice ties, lower-dimensional support and correlated sampling can alter the argument. The comparison in this paper does not distinguish all pairs of degrees or dimensions for the same filtration. There is no claim that an observed physical or biological sample meets these hypotheses. The proofs have not been formalized or peer reviewed.

# AI disclosure

Text and code were produced with substantial help from AI systems. The author directed the work.

# References

[1] O. Bobrowski and P. Skraba. *A universal null-distribution for topological data analysis*. Scientific Reports **13**, 12274 (2023). [doi:10.1038/s41598-023-37842-2](https://doi.org/10.1038/s41598-023-37842-2).

[2] E. Heo. *Near-diagonal asymptotics and the failure of strong universality in random Čech persistence*. [arXiv:2610.08257v1](https://arxiv.org/abs/2610.08257v1).

[3] O. Bobrowski and P. Skraba. *Universality in Random Persistent Homology and Scale-Invariant Functionals*. [arXiv:2406.05553v3](https://arxiv.org/abs/2406.05553v3).

[4] O. Bobrowski, M. Kahle and P. Skraba. *Maximally Persistent Cycles in Random Geometric Complexes*. [arXiv:1509.04347v2](https://arxiv.org/abs/1509.04347v2).

[5] N. Chenavier and C. Hirsch. *Extremal lifetimes of persistent cycles*. Extremes **25**, 299--330 (2022). [doi:10.1007/s10687-021-00430-6](https://doi.org/10.1007/s10687-021-00430-6).

[6] U. Lim, O. Bobrowski and P. Skraba. *Universal topological statistics on triangulated singular spaces*. [arXiv:2607.27535v1](https://arxiv.org/abs/2607.27535v1).

[7] O. Bobrowski and P. Skraba. *A Universal Law of Large Numbers for Extreme Cycles in Random Čech Complexes*. [arXiv:2609.19474v2](https://arxiv.org/abs/2609.19474v2).

[8] Trinh Khanh Duy, Yasuaki Hiraoka and Tomoyuki Shirai. *Limit theorems for persistence diagrams*. [arXiv:1612.08371v1](https://arxiv.org/abs/1612.08371v1).

[9] F. Chazal and V. Divol. *The density of expected persistence diagrams and its kernel based estimation*. [arXiv:1802.10457v2](https://arxiv.org/abs/1802.10457v2).

[10] A. Anderson, A. Reznikov, O. Vlasiuk and E. White. *Polarization and covering on sets of low smoothness*. [arXiv:2106.11956v2](https://arxiv.org/abs/2106.11956v2).
