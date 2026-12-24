---
title: 'How many compact windows of diameter below 1 determine component density for Poisson convex grains of diameter $\le 1$? The Borsuk number'
title-meta: "How many compact windows of diameter below 1 determine component density for Poisson convex grains of diameter ≤ 1? The Borsuk number"
author: "Aditya Reddy Pullagurla · decomposition.ai"
date: "24 December 2026 · Preprint, not peer reviewed · DOI 10.5281/zenodo.25596810"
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
  \newcommand{\Bcal}{\mathcal B}
  \newcommand{\Dcal}{\mathcal D}
  \newcommand{\Qcal}{\mathcal Q}
  \newcommand{\Tcal}{\mathcal T}
  \newcommand{\Ncal}{\mathcal N}
  \newcommand{\intt}{\operatorname{int}}
  \newcommand{\VR}{\mathcal R}
  \newcommand{\dd}{\,{\rm d}}
  \newcommand{\dist}{\operatorname{dist}}
  \newcommand{\diam}{\operatorname{diam}}
  \newcommand{\vol}{\operatorname{vol}}
  \newcommand{\eps}{\varepsilon}
  \newcommand{\Z}{\mathbb Z}
---

# Abstract

In a material modelled by overlapping grains, suppose we know the exact joint law of the images in any $k$ small windows, at arbitrary separations. How many windows determine the mean number of connected components per unit volume? For stationary Poisson unions of smooth positively curved convex grains of diameter at most one, the least $k$ allowing a uniform window diameter strictly below one, for windows of arbitrary compact shape, is the Borsuk number. At this threshold we can recover the entire model. For a specified container the exact test is coverage of its boundary. Without a size bound, for every finite $k$, the identifiable functions of the vector of mean Betti numbers per volume are exactly the functions of its alternating sum. Every positive vector occurs. We impose no continuity or additivity on the function. The counterexamples can agree throughout smooth growth. The result depends on boundary regularity. In quasianalytic classes a single arbitrarily small image law determines the model. In the other classes considered here both obstructions hold.

# 1. How many views suffice?

A section of a porous material may show isolated islands of one phase. Two islands can join outside the field of view. Even exact image statistics across many widely separated sites might miss that connection. We ask what follows from *all* such statistics when the number and diameter of the windows in any joint observation are fixed.

The Borsuk number $f(d)$ is the least number of parts of strictly smaller diameter into which every set of diameter one in $\R^d$ can be divided [1]. It enters our question because an image tests many points at once. For one convex particle to contain a given set of points, it has to contain just the extreme ones. In the other direction, a failure of coverage allows a particle to hide a dependence among its protrusions. Figure 1 illustrates both arguments.

![At left, the three closed discs for equal arcs at the threshold of Proposition 5. The four right panels show the exact rectangle example in Section 8 with every probe present. The chain above the base meets either side extension, so the odd masks always connect to it.](figures/windows.pdf){width=98%}

Our windows are arbitrary compact sets of the stated diameter or less. They can be taken convex by forming their convex hulls. We also give a separate criterion for round windows. For the Borsuk correspondence it is essential that one diameter below one must work for *all* the models. The largest grains of a particular model may fit much smaller windows.

## Related work

Identifiability from all compact void tests is classical. Last and Penrose [2, Theorem 17.10] recover the intensity and centred grain law. They trace this argument to Matheron in their notes on Chapter 17. The Poisson formula behind it is also given by Hug, Last and Weil [3, (2.3)]. We restrict the test sets and seek the precise geometric condition under which the missing information can be recovered.

Much less information is present in a two-point correlation. Skolnick and Torquato [4] compare reconstructions and sphere models with the Debye correlation as target. Our ambiguities concern exact joint laws, including tests with arbitrarily many points per window. On the square lattice, Benjamini, Gurel-Gurevich and Peled [5, Theorem 19] give $k$-wise independent site processes with opposite percolation behaviour. Our constructions use the elementary parity mechanism of limited independence within the mark of each particle. The connectivity statistic here counts all components per volume.

Levitt [6, Theorem A] proved that real homotopy invariants of finite simplicial complexes expressible as a sum over vertex links are multiples of Euler characteristic. Forman [7] only needs constancy on cones in place of homotopy invariance. The observation problem here allows arbitrary processing of joint laws. It assumes no formula summing local contributions. Even a discontinuous function of the limiting ranks is allowed. The distinction matters. Every function of Euler density can be recovered, and on a class of more regular grains so can all the individual ranks. That the Euler-characteristic density of a Boolean model is accessible locally is classical: by additivity, the mean of an additive functional in a convex window is an alternating series of integrals over intersections of grains, and in the stationary isotropic case this gives Miles' formulas for the densities of intrinsic volumes [3, Theorem 3.2 and Corollary 3.26]; Hug, Last and Weil attribute special cases to Miles and to Davy. Hörrmann and Svane [15] study estimators of these densities built from counts of local pixel configurations. Section 3.3 records the version of this locality used here, for windows of diameter $D$ and without isotropy.

Table 1 gives the comparisons. The geometric question about strictly smaller diameters has a long history. Kahn and Kalai [1] showed that $d+1$ parts do not suffice in general. The compactness step below is related to Zong's continuity of optimal subdivision diameters [8, Lemma 4]. Chalmers [9, Theorem 1] and Tolmachev [10, Theorem 1] give six parts in dimension four. The regular simplex requires at least five. Our equivalence transfers that question to images and gives no smaller interval for $f(4)$.

| Source | Setting | Conclusion or comparison |
|:----------|:---------------------|:-----------------------------------|
| [1] | All unit diameter sets | Counterexamples to the $d+1$ rule |
| [2, 3] | All compact void tests | Poisson inversion and model parameters |
| [4] | Debye two-point data | Different structures with the same target correlation |
| [5] | $k$-wise independent sites | Opposite infinite-cluster behaviour |
| [6, 7] | Sums of functions of vertex links | Uniqueness of Euler up to scale under the respective invariance assumptions |
| [8] | Compact convex bodies | Continuity of subdivision diameters |
| [9, 10] | Dimension four | Six smaller parts suffice |
| This paper | Joint laws in $k$ windows | Borsuk threshold with a size bound, Euler classification without one |

Table: Comparison of the observations and targets in Section 1. The image test allows arbitrary numbers of sample locations in each of the $k$ windows.

Searches dated 16 and 24 December 2026 covered arXiv, OpenAlex, zbMATH Open, a theorem-statement index, Zenodo, GitHub code and repositories, and the web, using the problem in words as well as the names above. They found no statement of the boundary criterion of Theorem 1 or of the classification in Theorem 3. Márquez and Silva-Toro [14] study which information about a Boolean random closed set survives when part of the configuration is hidden before observation, a different question. The archived search log gives the queries and the failed channels. We make no priority claim.

# 2. Results

## 2.1. Grains, images and ranks

Fix $d\ge2$ and a field of coefficients. Take a finite nonempty list of compact convex bodies $K_i\subset\R^d$ with interior. The copies of each $K_i$ are translated by the points of a homogeneous Poisson process of intensity $\lambda_i>0$. The processes for distinct types are independent. Denote by $X$ the union of all the copies. The base class has $C^\infty$ boundaries of positive principal curvatures. Orientations can be included as separate types. Isotropy is not assumed. By the parameters we mean the measure
$$
        \sum_i \lambda_i\,\delta_{K_i-c(K_i)}
$$
where $c$ is the volume centroid. This convention combines equivalent types and removes the irrelevant choice of origin within each type. It gives both the total intensity and the law of the centred typical grain.

Fix an integer $k\ge1$ and $D>0$. A window is a compact set of diameter at most $D$. Under the *round convention* it is a closed ball of radius at most $D/2$. The data are the laws of the random closed sets
$$
           X\cap(W_1\cup\cdots\cup W_k)                         \tag{1}
$$
for every fixed choice of at most $k$ windows. There is no bound on their mutual separation. The whole list of laws is available. One does not get additional joint laws across the different choices. Identification means that any two models giving identical data have the same target value.

With $Q_T=[0,T]^d$, put
$$
 b_j(X)=\lim_{T\to\infty}T^{-d}\E\beta_j(X\cap Q_T),\qquad
 b=(b_0,\ldots,b_{d-1}),\qquad
 e(b)=\sum_{j=0}^{d-1}(-1)^j b_j .                               \tag{2}
$$
These are ordinary Betti numbers. In particular, $b_0$ counts connected components per volume and $e$ gives Euler characteristic per volume. Section 3 proves existence. A large window clips the union, including pieces of grains centred outside. Pabst [11, §8] studies fluctuations in a related convention retaining whole grains with centres in the window.

One may give the observer more information. Begin with Poisson points at time zero. Every mark prescribes a nested family $K_i(t)$ starting at the origin and expanding to exhaust space. At each $t>0$ its boundary is smooth with positive curvature and varies smoothly with strictly positive normal speed. The shapes at time one are the given $K_i$. We require the size and boundary class restrictions below at time one. The *history data* give (1) for these same fixed windows jointly for all times, including time one. A record of the time of arrival at every point of these windows also gives these images. Our negative examples agree as whole histories under a coupling for each choice of windows. In particular a complete time series at the chosen sites is allowed.

## 2.2. Two observation regimes

A container is a compact convex body with interior. Let $\Tcal$ be a nonempty collection of containers. Each grain must fit in some translate of a member of $\Tcal$, chosen separately for each grain. We impose no other shape restriction beyond the base class for now.

**Theorem 1 (boundary test).** Under either window convention the following are equivalent.

1. For every $P\in\Tcal$, the boundary $\partial P$ is covered by at most $k$ windows.
2. The data identify the parameters.
3. The data identify $b_0$.

The equivalence holds also with history data. Sufficiency of the cover for the static parameters holds even for general distributions of convex bodies with interior and finite intensity of grains hitting each compact set.

**Corollary 2 (Borsuk number).** For the class with all grain diameters at most one, the least $k$ for which there is a common $D<1$ identifying $b_0$ is $f(d)$. The same answer holds for parameter recovery at time one and for either observation time convention. Here windows of arbitrary shape are allowed.

Theorems 1 and 3 describe different classes. In the next result each model still has bounded grains, but we impose no common bound over the class.

**Theorem 3 (Euler classification).** For every fixed $k,D$ and either window convention, the attainable set of vectors (2) is $(0,\infty)^d$. Let $F$ be any function from this orthant into an arbitrary set. The following are equivalent.

1. The static data identify $F(b)$.
2. The history data identify $F(b)$.
3. There is a function $g$ with $F(x)=g(e(x))$ throughout $(0,\infty)^d$.

More precisely, in any open subset of this orthant the equivalence relation on vectors generated by pairs with equal observations connects any two points in the same connected component of a level set of $e$ in the subset. The intermediate vectors can all be taken in the subset. Only on the full orthant do we use convexity of the level sets to get the global classification.

For example, in the plane the component density and the hole density can move together while every image law in (1) stays unchanged. In three dimensions the only information about the three densities that is always recoverable is their signed sum and functions of it. There can still be other information in the images, such as volume fraction. The theorem concerns functions of $b$ alone.

## 2.3. The regularity threshold

Take positive $m_n$, $m_0=m_1=1$, with $m_n/m_{n-1}$ nondecreasing. Set $M_n=n!m_n$. Say a function is of class $\mathcal E^{\{M\}}$ when it is smooth and on each compact subset of its open domain there are $A,B>0$ with
$$
           |\partial^\alpha f|\le A B^{|\alpha|} M_{|\alpha|}.  \tag{3}
$$
We apply this Roumieu condition in local graph charts of the boundary. Constants can depend on the chart and the grain. All grains retain positive curvature.

**Theorem 4 (regularity).** If
$$
                 \sum_{n=1}^\infty\frac{M_{n-1}}{M_n}
                     =\infty,                                \tag{4}
$$
the law in one ball of any positive diameter identifies the parameters without a size bound. If the series converges, Theorems 1 and 3 and Corollary 2 hold inside this boundary class. In particular, for $M_n=(n!)^s$, $s\ge1$, a real analytic boundary suffices for recovery in one ball, whereas every fixed Gevrey order $s>1$ admits both obstructions.

In the divergent case one observes a probability law at infinite spatial precision. Section 7 shows why recovery need not be stable under finite sampling. Table 2 gives the proof structure.

| Step | Argument | Use |
|:-----------|:--------------------------|:-----------------------------|
| Section 3 | Finite convex covers and uniform tiling | Limits in (2) and the Euler observation |
| Section 4 | Single-grain measures, projection and continuation | Sufficiency in Theorems 1 and 4 |
| Section 5 | Hidden parity and a chain of balls | Necessity in Theorem 1 and a change of $b_0$ |
| Section 6 | Columns, planes and point grains | Move that change to every required degree |
| Section 7 | Exact matching by a fixed point theorem | Theorem 3 and the remaining part of Theorem 4 |

Table: Proof map for the classification results. Section 5 also derives the Borsuk correspondence and explicit thresholds for round containers.

# 3. Locality of Euler density and control of spatial limits

We use a few facts for stationary covers by closed convex sets. In this section we allow unbounded pieces of a locally finite cover and pieces of lower dimension. Assume that the number meeting any fixed unit cube has finite moments of all orders. The Poisson covers used here satisfy this condition. Uniform assertions on a family require uniform moment bounds.

## 3.1. Clipping and finite covers

For a finite family of compact convex sets, the nerve has one face for every nonempty intersection. We use the closed convex nerve theorem in the natural form of Bauer, Kerber, Roll and Rolle [12, Theorem 3.9]. In particular, replacing the members by smaller compact convex sets while keeping the nerve fixed induces homology isomorphisms on the unions by inclusion.

Here is a way to justify cutting such sets without any triangulation hypothesis on their boundaries. In a bounded box include in a finite list all necessary convex pieces, clipping boxes and cutting faces. For every nonempty intersection of a sublist choose a point in it. Inside each member take the convex hull of the chosen points it contains. Every intersection test is preserved. For any expression made by unions and intersections, distribute intersections over unions to obtain a cover by intersections. Its nerve is also preserved. The inclusions of the resulting polyhedral sets into the original sets give isomorphisms on homology simultaneously, including for their inclusion maps. One may therefore use the Mayer–Vietoris sequence on two closed pieces of a cut. Indeed the corresponding polyhedra admit a common triangulation and the three sets and their union have the required homology and maps. A compact union here has no homology in degrees $d$ and higher, by the same reduction and triangulation in an ambient box.

These ranks are measurable functions of the observed compact union. In a fixed compact convex window and for a fixed number of pieces, a tuple of nonempty compact convex sets lies in a compact metric space under the Hausdorff distance. Each nonempty-intersection test is closed. Each given nerve thus specifies a countable union of compact sets. Its image under the continuous union map has the same property. Take the union over all nerves and counts with a given rank, and handle the empty set separately. This suffices for the convex windows and their faces used below.

## 3.2. Uniform error for tiling

*Moments.* For a unit cube $Q$ write $N(Q)$ for the number of pieces of the cover meeting $Q$. For a finite list of bounded types with rates $\lambda_i\le\Lambda$ and all grains inside a ball of radius $\rho$ about their centroid, $N(Q)$ is Poisson with mean $\sum_i\lambda_i\vol(K_i+(-Q))\le m\Lambda\kappa_d(\rho+\sqrt d)^d$, where $m$ is the number of types and $\kappa_d$ the volume of the unit ball. Hence for every $r$ there is $C_r$ with $\E N(Q)^r\le C_r$ uniformly over a parameter set on which $m,\Lambda,\rho$ are bounded. For the columns and planes of Section 6.1 the same holds: columns over a type $K_i$ meeting $Q$ form a Poisson number with mean at most $\lambda_i\vol_p(K_i+(-Q'))$, with $Q'$ the projection of $Q$, and planes meeting $Q$ form a Poisson number with mean one. This is the uniform moment bound used below.

*Rank bound.* Let $U$ be the union of the pieces clipped to a compact convex set $C$. By the nerve theorem of Section 3.1, $\beta_j(U)$ is at most the number of $j$-faces of the nerve, that is, of $(j+1)$-element subfamilies with a common point in $C$. Such a point lies in a unit cube $Q$ of the standard grid that meets $C$, and then all $j+1$ members meet $Q$. So
$$
\beta_j(U)\le\sum_{Q\cap C\ne\varnothing}N(Q)^{j+1},\qquad
\E\beta_j(U)\le C_{j+1}\,\#\{Q:Q\cap C\ne\varnothing\}.
$$
The same bound holds in a coordinate hyperplane $H$, with the grid cubes meeting $C\cap H$; there are at most $2^d(T+1)^{d-1}$ of them when $C\subset Q_T$.

*Cuts.* If a clipped union $U$ is cut by a coordinate hyperplane $H$ into the closed pieces $A=U\cap H^-$ and $B=U\cap H^+$, then $A\cap B=U\cap H$ and the Mayer–Vietoris sequence of Section 3.1 gives
$$
|\beta_j(U)-\beta_j(A)-\beta_j(B)|\le\beta_j(U\cap H)+\beta_{j-1}(U\cap H),
$$
with $\beta_{-1}=0$. Cut $Q_T$, $T\ge L\ge1$, successively along the $d$ coordinate directions at the multiples of $L$, into $\lfloor T/L\rfloor^d$ cubes of side $L$ and remaining strips of width less than $L$. There are at most $d\,T/L$ cutting hyperplanes. Each cut of a current piece is charged, by the rank bound, to the grid cubes meeting the cutting face. In each direction the cells are intervals of length $L\ge1$ together with at most one final shorter interval, so a unit interval meets at most three of them. Hence a grid cube meets at most $3^d$ cells and at most $3^{d-1}$ cutting faces inside one hyperplane, and the total expected charge for one hyperplane is at most $C(T+1)^{d-1}$. The strips lie within distance $L$ of $d$ faces of $Q_T$ and meet at most $C(L+1)(T+1)^{d-1}$ grid cubes counted with multiplicity, so their expected ranks total at most $C(L+1)(T+1)^{d-1}$. Stationarity makes the expected rank of every full cube equal to $\E\beta_j(X\cap Q_L)$. Hence
$$
\Big|\E\beta_j(X\cap Q_T)-\lfloor T/L\rfloor^d\,\E\beta_j(X\cap Q_L)\Big|
\le C\Big(\frac{T}{L}+1\Big)(T+1)^{d-1}+C(L+1)(T+1)^{d-1},
$$
with $C$ depending only on $d$, $j$ and the moment constants. Divide by $T^d$ and let $T\to\infty$; since $\lfloor T/L\rfloor^dT^{-d}\to L^{-d}$,
$$
 \limsup_{T\to\infty}\left|
       T^{-d}\E\beta_j(X\cap Q_T)-L^{-d}\E\beta_j(X\cap Q_L)
          \right|\le C/L.                                      \tag{5}
$$
Applying (5) with two side lengths $L,L'$ shows $|L^{-d}\E\beta_j(X\cap Q_L)-L'^{-d}\E\beta_j(X\cap Q_{L'})|\le C/L+C/L'$, so these numbers converge as $L\to\infty$, and by (5) the limit in (2) exists and equals theirs, within $C/L$ of each finite clip. The same estimates hold in every dimension used in the proof. Because $C$ depends only on the moment constants, convergence of expected ranks for fixed clips, uniform over auxiliary parameters, implies uniform convergence of the densities.

*Continuity in the rates.* Fix a finite list and a compact set of rate vectors with $\lambda_i\le\Lambda$, rates equal to zero allowed. Realize all of them on one probability space: take independent Poisson processes of rate $\Lambda$ for each type, give each point an independent uniform mark $V\in[0,1]$, and keep a point of type $i$ for the rate vector $\lambda$ when $V\le\lambda_i/\Lambda$. This gives the right law for each $\lambda$. In a fixed clip $Q_L$ the clipped covers for $\lambda$ and $\lambda'$ differ only if some point of the dominating processes whose grain meets $Q_L$ has its mark between $\lambda_i/\Lambda$ and $\lambda'_i/\Lambda$. This has probability at most $\sum_i|\lambda_i-\lambda'_i|\vol(Q_L+(-K_i))$. On that event the difference of ranks is at most $2\sum_{Q}N_\Lambda(Q)^{j+1}$, summed over the grid cubes meeting $Q_L$, where $N_\Lambda$ counts the dominating pieces; its second moment is bounded. By the Cauchy–Schwarz inequality $|\E\beta_j^{\lambda}(X\cap Q_L)-\E\beta_j^{\lambda'}(X\cap Q_L)|$ is at most a constant depending on $L$ times $(\sum_i|\lambda_i-\lambda'_i|)^{1/2}$. Together with (5), uniform in $\lambda$, this gives continuity of each $b_j$ in the rates. We use these facts even for parameters that may put the model on different sides of a percolation transition.

## 3.3. Euler and positivity

Tile a large cube by small closed cubes fitting in balls of diameter $D$. Euler characteristic satisfies inclusion-exclusion for this subdivision by Section 3.1. Expectation of each term is determined by a single image law, since the intersections are small faces. Dividing by volume and taking limits gives precisely $e(b)$. This proves sufficiency in Theorem 3. The same additivity underlies the classical density formulas for Boolean models [3, Theorem 3.2 and Corollary 3.26]; here it is written for windows of diameter at most $D$ and without isotropy.

Every coordinate of (2) is strictly positive in our base class. Fix one positive-rate type $K$. For degree $j$ let $u_0,\ldots,u_{j+1}$ be unit vectors to the vertices of a centred regular simplex of dimension $j+1$. Translate copies of $K$ so their supporting points with these outward normals are at $-\eps u_i$. All points of the $i$th copy satisfy $u_i\cdot x\le-\eps$. The full intersection is empty since the normals sum to zero. After omitting index $h$, the point $C\eps u_h$ belongs to the interiors of all remaining copies for any fixed $C>j+1$ and small enough $\eps>0$. Indeed the displacement from each supporting point points strictly into its tangent half-space, since $u_h\cdot u_i=-1/(j+1)$ for $i\ne h$. Differentiability suffices. The strict conditions survive a small perturbation. For positive $j$ the nerve is a simplex boundary, and for $j=0$ there are two components.

An isolated instance of this pattern has positive probability in a sufficiently large box. Specify one centre in each of the required small neighbourhoods and forbid additional centres in a surrounding bounded region wide enough to prevent contact. Disjoint boxes with their protective regions inside $Q_T$ give a positive expected count per volume. Homology adds over these separated subunions. This proves the stated positivity without an assumption on the field or on the intensity being small.

# 4. When the parameters can be recovered

## 4.1. A projection argument

Write $\Lambda$ for the intensity measure of translated individual grains $G$. In our finite case this is the sum, over types, of Lebesgue measure on translates multiplied by $\lambda_i$. For a compact test $A$,
$$
        -\log\PP(X\cap A=\varnothing)
                =\Lambda\{G:G\cap A\ne\varnothing\}.            \tag{6}
$$
This is the Poisson probability of no hits, written in logarithmic form. When a finite set $S$ fits in the observed windows we can apply (6) to every nonempty subset of it. Inclusion-exclusion gives
$$
  \Lambda\{G:S\subset G\}
   = \sum_{\varnothing\ne J\subset S}(-1)^{|J|+1}
                   [-\log\PP(X\cap J=\varnothing)] .             \tag{7}
$$
The measure on the left asks that **one** grain contain all the points.

Assume the boundary condition in Theorem 1. Take *any* nonempty finite $S$ and let $H$ be its convex hull. If $H$ fits no translated container the left side of (7) vanishes. Otherwise fix a translated container $P$ containing $H$. Only the vertices of $H$ have to be tested. Nearest-point projection onto $H$ maps $\partial P$ onto a set containing these vertices. From a vertex follow an outward supporting ray to the last point of $P$ on it. The nearest point of $H$ there is the vertex. This works also for a single point or a lower dimensional hull.

Projection onto a closed convex set is nonexpansive. This follows by adding the two projection inequalities $(x-\pi x)\cdot(\pi y-\pi x)\le0$ and its counterpart with $x,y$ reversed. Thus each projecting window still has diameter at most $D$. In the round convention its projection lies inside the ball of the old radius about the projected centre. All vertices can be tested together, giving the desired mass by (7). Equality in the covering condition causes no loss.

We now have that mass for every $S$. Restrict $\Lambda$ to grains containing the origin. This is a finite measure whose total mass is known by (6). For every finite list of rational points, (7) with the origin included gives all joint containment probabilities after normalization. Equivalently it gives the cylinder masses directly. A full-dimensional compact convex set is the closure of the rational points it contains. The reconstruction from these indicators is measurable since hitting an open set is determined by a countable union of the indicators. Hence the restricted measure is known. Its pushforward to centred shapes is the desired parameter measure multiplied by the volume of each shape, the volume of the translations that cover zero. Dividing by this strictly positive weight recovers the parameters. This argument works for a general stationary Poisson process of such grains with a distribution of shapes, assuming finite hit intensity on compact sets. This proves the implication from coverage to recovery in Theorem 1.

## 4.2. Boundary classes

We record the function theory used for both sides of Theorem 4. Rainer [13, Definition 2.2 and Theorem 3.6] gives the Denjoy–Carleman criterion for (3). Here $M$ is a weight sequence in that convention, since $m_n$ is log-convex and normalized and $M_n^{1/n}\to\infty$. Under (4) a zero Taylor series at a point forces the function to vanish on a connected domain. When (4) fails there are nonzero smooth compactly supported functions of the class, already on the line [13, §3]. By squaring, multiplying in different variables, and rescaling, one can put a nonnegative bump with a positive value at any prescribed point inside any given neighbourhood.

For clarity we justify the closure properties needed for graph charts. The product property follows from log-convexity and Leibniz's rule. Use operator norms of the $n$th derivatives, divided by $n!$. Then (3) is the bound $A B^n m_n$, with a possible change of $B$ in finite dimension. For positive $a_i$ with sum $n$,
$$
              m_\ell\prod_{i=1}^\ell m_{a_i}\le m_n .            \tag{8}
$$
Indeed $m_i m_j\le m_1 m_{i+j-1}$ for $i,j\ge1$, by increasing ratios. Apply this repeatedly to the $\ell+1$ factors. In the composition of Taylor polynomials each term of total degree $n$ obeys (8). Thus, after division by $m_n$, the norms are bounded by coefficients of the composition of ordinary convergent geometric majorants with the inner constant term removed. Products of symmetric multilinear maps here can be symmetrized by averaging, which does not increase the norm. This proves the closure under composition.

For a smooth local inverse of $f$, take a compact subchart on which $\|(Df)^{-1}\|\le C$ and the normalized derivatives of $f$ have the bound above. In the identity $f\circ g=\mathrm{id}$, isolate the term $Df\,D^ng/n!$ for $n\ge2$. Using (8) on the other terms gives a bound for $\|D^ng\|/(n!m_n)$ by the coefficient of $z^n$ of the solution near zero of
$$
          U=Cz+CA\sum_{\ell\ge2}B^\ell U^\ell,\qquad U(0)=0.
$$
Indeed the coefficients are nonnegative, the degree-one bound is $C$, and each higher bound follows inductively. The majorant is analytic by the ordinary analytic implicit function theorem. This proves the local inverse property, hence also the implicit graph property by adjoining the other coordinates to a defining function. We use finite Taylor polynomials at each order, without assuming convergence of a smooth function's Taylor series.

## 4.3. Recovery from a patch

Take a closed ball $W$ of positive radius. The law of $X\cap W$ gives the finite measure of nonempty *individual* crops $G\cap W$. In fact (6) gives the mass of crops hitting any compact $A\subset W$. The total is the value at $W$. Inclusion-exclusion for hits of unions gives finite joint hit masses. These determine the measure since compact hits generate the Borel sets on the hyperspace of nonempty compact subsets of $W$. For instance, relative open hits are countable unions of compact hits.

Keep only partial crops, those with interior and with a point of $\intt W$ outside the crop. These are measurable conditions using rational subballs and points. Each such crop gives a relatively open boundary patch of $G$. Under (4) two bodies with the same patch must coincide. To see this, choose a point inside both bodies. In directions from that point the boundary distances are functions in class (3) in analytic charts of the sphere. At every intersection with a ray the radial derivative of a local defining equation is nonzero, since the tangent plane separates the interior point strictly. Use Section 4.2 for the implicit functions. The two radial functions agree on a nonempty open set. Uniqueness on connected charts propagates along the connected sphere, since $d\ge2$.

For a comparison of two finite lists this gives a measurable recovery of the translated grains. For each centred shape the translations giving partial crops form a bounded open set. On this set the crop varies continuously in the Hausdorff metric. For the inner approximation of an intersection one can move each point slightly towards a common interior point. The outer approximation follows from compactness. Exhaust the open set by compact subsets. The continuous injections on these compact subsets have continuous inverses on their images. The patch argument makes them consistent across both lists. Consequently equality of partial crop measures gives equality of the measures of full grains restricted to partial translations.

For each centred shape, the volume of its partial translations is finite and positive. Placing a boundary point at the centre of $W$ gives such a translation in an open set. Divide the recovered centred shape measure by this volume. This proves the positive side of Theorem 4. The dimension hypothesis matters. On a line, intervals with lengths all larger than the window give the same single-window laws at a common rate and common mean length. The partial crops at the two ends then depend only on rate, and the cover of the entire window has intensity equal to the rate times the mean excess length.

# 5. When coverage fails

## 5.1. A dependence hidden from the windows

Suppose some $\partial P$ fails the cover test. There are finitely many distinct points $p_1,\ldots,p_L$ on it and disjoint open neighbourhoods $V_i$ of them such that no union of $k$ windows meets every $V_i$. To prove it, take increasing finite nets on the compact boundary with mesh tending to zero. If each net were coverable, take a subsequential Hausdorff limit of the windows after removing unused ones or repeating a used one. A window used on a net lies in a fixed bounded region. The limiting compact sets have diameter at most $D$ and cover the boundary. For round windows one can instead extract the limits of their centres and radii. The same argument for a fixed noncoverable net shows that sufficiently small neighbourhoods have the desired property. Necessarily $L>k$.

Translate $P$ to have zero in its interior. Inside $\intt P$ choose a compact convex body $B=\{F\le1\}$ close enough to $P$ that $\partial B$ meets each $V_i$. We can take $F$ real analytic, coercive, with uniformly positive Hessian, minimum zero at an interior point and no other critical point. Here are details. Approximate a slightly contracted copy of $P$ from outside by a bounded polytope still inside $\intt P$, using finitely many supporting inequalities $\ell_h(x)\le1$ with linear $\ell_h$. Such approximations follow by taking increasing finite dense sets of unit normals, starting with a bounding box. Replace the maximum of the $\ell_h$ by
$$
        N^{-1}\log\sum_h\exp(N\ell_h(x))+ N^{-1}|x|^2 .
$$
It decreases to the maximum as $N\to\infty$, with uniform convergence on compact sets. The level-one bodies converge to the polytope, as is seen on strict interior and exterior points. Their boundaries approach all points of its boundary by taking radial segments. Subtract the minimum and rescale the function to preserve its level-one set. Recenter its minimizer at zero, translating the whole construction if needed.

Take nonnegative smooth bumps $h_i$ supported on compact subsets of $V_i$ away from zero and positive at a point of $\partial B$. Use Section 4.2 in the prescribed class whenever (4) fails. In the unrestricted smooth case one can use, for example, $M_n=(n!)^2$. For a bit string $\sigma\in\{0,1\}^L$ put
$$
          F_\sigma=F-\eps\sum_i \sigma_i h_i,\qquad
          B_\sigma=\{F_\sigma\le1\}.                            \tag{9}
$$
For small fixed $\eps>0$ all these functions retain uniformly positive Hessian, minimum zero at zero, and their level-one sets lie in $\intt P$. This follows from the bounded derivatives and compact supports, and the strict containment of the original sublevel set. They give smooth positive curvature by restriction of the Hessian to the tangent space. Each bit adds a region containing an open set outside $B$. The disjoint supports imply that $B_\sigma$ is exactly $B$ together with the individual additions for its active bits.

Use these bodies as a single type with an extra random mark, at rate $\lambda>0$. Let its mark law be the uniform law on even masks with probability $u$ and the uniform law on odd masks with probability $1-u$, $0\le u\le1$. Each proper subset of the bits has the uniform distribution, independent of $u$. Conditional on a centre, the entire crop in the specified $k$ windows uses only a proper subset. The omitted bit may depend on the centre and windows. Couple the visible bits, independently from grain to grain, and then complete the masks with their prescribed conditional laws. Conditional on the unmarked process, all the observed pieces coincide. Further independent common Poisson types preserve this equality.

This argument extends to the histories of Section 2.1. In (9) interpolate the coefficients of each bump from zero to $\sigma_i$ on $[1-\tau,1]$ and then to one on $[1,1+\tau]$ by smooth nondecreasing steps flat at the endpoints. Keep the coefficients constant before and after. At time $t>0$ dilate the resulting body by $t$ about zero. The profiles remain nested. Dilation supplies strictly positive normal speed because the supporting hyperplanes have positive distance from the interior point zero. Take $\tau>0$ so small that the supports during the only time when the bits matter, after dilation, stay in $V_i$. The entire history in the given windows still uses only a proper subset of the bits for each centre. All auxiliary grains can simply dilate by $t$.

## 5.2. A strict change in component density

Add an independent process of ordinary balls of small positive radius and positive rate. The balls fit inside $P$ up to translation. We prove that $b_0$ increases strictly with $u$, even in the presence of any further common finite background of bounded grains independent of the two processes.

In a large clip $Q_T$ hold all other grains fixed and let $A$ be their clipped union. For one switched grain lying wholly inside $Q_T$, the change on inserting it is
$$
                1-\#\{\text{components of }A
                                   \text{ met by the grain}\}. \tag{10}
$$
A component meeting the base is always counted. For every other component the hit is the logical OR of a certain subset of the bits. Its expectation is unchanged by parity unless the subset contains all $L$ indices. In this case the odd law guarantees a hit and the even law misses with probability $2^{1-L}$. Thus the even choice always has at least as large an expected component count. Its advantage equals $2^{1-L}$ times the number of components missing the base and meeting every individual addition.

This event has positive probability uniformly over $u$. Choose an exterior point in each open addition and connect the points by paths in the open exterior of $B$, which is path connected for $d\ge2$. The paths form a compact set at positive distance from $B$. Take the probe radius sufficiently small and place finitely many of these balls in a connected chain along the paths, with overlaps in their interiors. The chain misses $B$ and hits all the additions. The tests survive small perturbations of the centres. Require one probe in each of disjoint small placement regions and forbid any other grain whose centre could allow contact with the chain. A bounded protective region suffices. This event for the background has probability bounded below by some $p>0$, since the probe rate is fixed and the other rates and radii are bounded. The same $p$ works for any compact family varying only the bounded rates of finitely many common types with the probe rate held fixed.

For completeness, differentiate the expected clipped count in $u$. The derivative is $\lambda$ times the integral over possible centres of the expected difference between inserting one even and one odd grain into the current random background. To see this, condition on the number of centres of this type in an enlarged box containing all possible hits. Differentiate the finite product of mark probabilities, singling out one of the centres, and sum using $n\PP(N=n)=(\E N)\PP(N=n-1)$ for Poisson $N$. Polynomial moment bounds justify differentiation. For centres in the interior away from a fixed boundary strip the integrand is at least $2^{1-L}p$. For all other relevant centres the total error is $O(T^{d-1})$, since (10) for a nonempty clipped grain costs at most one plus the number of other grains intersecting its bounded neighbourhood. For an empty clip the change is zero. Integrate from $u$ to $v>u$, divide by volume and pass to the limit. This gives
$$
           b_0(v)-b_0(u)\ \ge\ \lambda p\,2^{1-L}(v-u)>0 .       \tag{11}
$$
No requirement on the absence of an unbounded component was used. Equal image laws need not give equal $b_0$ when the cover fails. Together with Section 4.1 this proves Theorem 1.

## 5.3. Diameter as the only size restriction

Use as containers all convex bodies of diameter at most one. To show that $k=f(d)$ suffices for a common $D<1$, take the compact family of all nonempty compact convex sets containing zero with diameter at most one, including lower dimensional ones. Compactness follows from compactness of the hyperspace of the closed unit ball, since convexity and the other constraints pass to limits. Each such set is covered by at most $f(d)$ closed pieces of diameter less than one. Thicken those pieces slightly, still keeping diameter strictly below one. The same thickened pieces cover all sufficiently close sets in the Hausdorff metric. A finite subcover gives a common $D<1$. Translate as needed and apply Theorem 1.

Conversely suppose $k$ works for some $D<1$. By Theorem 1 the boundary of every unit diameter convex body has a cover by $k$ compact pieces of diameter at most $D$. Thicken them slightly to cover a shell, using diameters still strictly below one. The remaining points lie in a compact subset of the interior. Distances from that compact subset to the entire body have maximum strictly below one, since a diametral pair has both endpoints on the boundary. Thus the remaining points may all be assigned to a single part. For a lower dimensional compact convex hull of diameter one, approximate by full-dimensional unit diameter bodies by adding a small ball and rescaling. Their boundaries converge to the entire hull. Indeed one can reach the boundary from each point of the rescaled hull by moving at most the added radius in a fixed perpendicular direction. Take limits of the boundary covers, retaining diameters at most $D$. Finally take the closed convex hull of any unit diameter set, restrict the resulting cover, and break ties. This proves Corollary 2. The reduction from covers of the boundary to partitions of the body is elementary and is included for completeness; we make no claim that it is new.

## 5.4. Examples for a ball of radius $R$

**Proposition 5 (explicit diameters).** For grains fitting in balls of radius $R$, in the plane the smallest sufficient $D$ for $b_0$ in Theorem 1 is $2R$ for one window and
$$
                   D=2R\sin(\pi/k)\quad (k\ge2)                 \tag{12}
$$
under either window convention. In every $d\ge2$ with round windows, it is $2R$ for $k\le d$ and $2R\sqrt{1-d^{-2}}$ for $k=d+1$.

*Proof.* In the plane let $D<2R$ and $\theta=2\arcsin(D/(2R))<\pi$. On the circle, the part of any compact window subtends total angular measure at most $\theta$. Indeed for a nonempty such part $A$ in angle coordinates, the open $(\pi-\theta)$-neighbourhood of its antipodal image is disjoint from $A$. An open enlargement of a compact set by angular radius $h$ has measure at least $\min(2\pi,|A|+2h)$, since a complementary arc of length $\ell$ loses $\min(\ell,2h)$. The disjointness then gives $|A|\le\theta$. Hence $k\theta\ge2\pi$. For $k\ge2$ divide the circumference into $k$ equal closed arcs with shared endpoints. Each arc lies in the disc with its chord as diameter. This proves (12), including the limiting case of two semicircles.

In any of these dimensions a ball of radius $a<R$ intersected with the sphere of radius $R$ gives a cap. In unit direction coordinates it is contained in
$$
           \{x\in S^{d-1}:u\cdot x\ge\sqrt{1-(a/R)^2}\}
$$
for some unit $u$. This follows by minimizing $(R^2+s^2-a^2)/(2Rs)$ over centre distances $s>0$, with equality for $s=\sqrt{R^2-a^2}$. Thus the convex hull of the unit directions of a covering family must contain a centred ball of radius $\sqrt{1-(a/R)^2}$, by support functions. This requires at least $d+1$ points. With $d+1$ points write the origin with positive barycentric weights $\lambda_i$. Some weight is at most $1/(d+1)$. The opposite facet contains the point $-\lambda_i u_i/(1-\lambda_i)$, at distance at most $1/d$. The regular simplex attains this inradius, since its pairwise inner products are $-1/d$. This proves the formula. $\square$

# 6. Shifting the degrees of the ambiguity

We now drop the common size restriction. The construction in Section 5 gives a controlled change of $b_0$. To characterize *all* functions of $b$ we need corresponding changes beginning at higher coordinates. We obtain them by an operation that adds a coordinate in front of the vector.

## 6.1. An exact limit with one extra coordinate

Let $Y$ be a finite-list model in $\R^p$, allowing $p=1$ with intervals. Form $Y\times\R$, and independently add entire hyperplanes perpendicular to the new axis at points of a rate-one Poisson process on that axis. Denote this union by $Z$. It is stationary and has finite local count moments. Write $q$ for the probability that the origin is outside $Y$. Then
$$
                 b(Z)=(0,b(Y)),\qquad
                 \PP(0\notin Z)=q .                             \tag{13}
$$
To see the degree shift, clip by $[0,T]^{p+1}$ and condition on the number $m$ of planes in the clip. Let $K$ be the nerve of the clipped base in $[0,T]^p$. For $K$ nonempty and $m\ge1$, the new nerve consists of $m$ cones on $K$ joined along their common base. Any family of columns meeting in the clip still meets on any one of the planes. Two planes never meet. Adding one cone after the initial cone increases the reduced rank in degree $j\ge1$ by $\widetilde\beta_{j-1}(K)$, by Mayer–Vietoris since the inclusion of $K$ in the preceding union factors through a cone. The result is connected. Thus
$$
           \widetilde\beta_j=(m-1)\widetilde\beta_{j-1}(K),
                             \qquad j\ge1 .
$$
If $K$ is empty the planes contribute only components. If $m=0$ we have just the base ranks. Since $\E(m-1)_+=T-1+e^{-T}$, independence and division by $T^{p+1}$ give (13). The adjustment from reduced to ordinary degree zero costs at most $O(1+T)$ in expectation, and the no-plane term is $O(e^{-T}(T+1)^p)$. Here $p\ge1$. A fixed point almost surely misses all the planes.

Add an independent Poisson process of single points of rate $u/q$ in $\R^{p+1}$, where $u>0$ and $q>0$. Points already covered do nothing. All others are isolated components in the clip. Their expected count is $u T^{p+1}$ by independence. The resulting vector is exactly
$$
                            (u,b(Y)).                            \tag{14}
$$
Equations (13) and (14) concern ideal infinite columns, planes and points. The models in our final pairs will have only bounded positively curved grains.

## 6.2. Uniform approximation by allowed grains

Use a compact parameter box, fixed finite lists and continuous bounded nonnegative rates. We allow one family of masks as in Section 5, with the same total mask rate and possibly different mixing probabilities on the two sides. Its defining functions $F_\sigma$ are smooth, nonnegative, coercive, with positive definite Hessian, minimum zero at zero and level one as boundary. The functions decrease pointwise when bits are turned on. There are compact regions separated by distances greater than $D$, one for each bit. On each such region the function values depend only on its bit. Outside their union the values either agree or are all strictly above one, point by point. We will use only this separated case, achieved by placing $k+1$ bumps far apart on a large sphere. For histories in this section it suffices that the supports, during a sufficiently short interpolation about time one, remain separated across different bits even at different times. Compact supports and strict separation ensure this.

**Lemma 6 (approximate lift).** With this input and any continuous positive $u$ on the parameter box, continuous finite families of admissible models in dimension $p+1$ can approximate (14) uniformly, to any prescribed positive accuracy. The statement holds on both sides of the pair at once. They still agree in all the observations, including histories, and the separated mask construction is retained for iteration. It also holds for a single family without masks. One may use any of the classes for which (4) fails, starting with defining functions of that class.

*Proof.* The vacancy probability $q=\exp(-\sum_i\lambda_i\vol K_i)$ is positive, continuous and bounded below on the box. It agrees on the two sides by the one-point observation. Thus the added point rate is common and bounded.

*Step 1: truncated columns and plates.* Replace the infinite columns by $K_i\times[-M,M]$ with centres of rate $\lambda_i/(2M)$ in $\R^{p+1}$. Replace planes by translates of the plates $[-M,M]^p\times\{0\}$ with centres of rate $(2M)^{-p}$. Retain the points. Fix a clipping cube $Q_T^{p+1}$ and take $2M>T$. A column over $K_i$ with centre $(x,z)$ spans the clip in the last coordinate exactly when $z\in[T-M,M]$, a set of length $2M-T$. So the spanning columns meeting the clip project to a Poisson process in $\R^p$ with rate $\lambda_i(1-T/(2M))$, a thinning of the ideal one. The columns that meet the clip without spanning it have centres with $z$ in a set of length at most $2T$, so their expected number is at most $\lambda_i\vol_p(Q_T^p+(-K_i))\,T/M=O_T(1/M)$. Plates with centre $(x,z)$ span the base exactly when $x\in[T-M,M]^p$, so the spanning plates form a plane process of rate $(1-T/(2M))^p$ on the axis. The partial plates meeting the cube have mean
$$
          T\,\frac{(2M+T)^p-(2M-T)^p}{(2M)^p}=O_T(1/M).
$$
Couple the truncated model with the ideal one by thinning, as in Section 3.2. Then the clipped covers agree outside an event whose probability is $O_T(1/M)$, uniformly over the parameter box because all rates are bounded.

The counts of pieces meeting a unit cube $Q$ have moments bounded uniformly in $M\ge1$. Truncated columns over $K_i$ meeting $Q$ form a Poisson number with mean at most $\lambda_i\vol_p(Q'+(-K_i))(2M+1)/(2M)$. Truncated plates meeting $Q$ form a Poisson number with mean at most $(2M+1)^p(2M)^{-p}\le(3/2)^p$. The points have rate $u/q$, which is bounded. On the exceptional event the rank difference is at most twice the rank bound of Section 3.2 for the union of both covers, whose second moment is bounded uniformly in $M$. By the Cauchy–Schwarz inequality the expected clipped ranks of the truncated model converge to those of the ideal model as $M\to\infty$, uniformly on the box. By (5) with its uniform constant, so do the rank densities. Fix $M$ so that they are within a third of the prescribed accuracy.

*Step 2: smooth grains.* With $M$ fixed, the following smooth sublevel sets approximate the indicated columns, plates and points. Use positive integers $n\to\infty$ and $\eta_n>0$ tending to zero. The coordinates are $(x,z)\in\R^p\times\R$.
$$
\begin{aligned}
  F_\sigma(x)^n+(z/M)^{2n}+\eta_n (|x|^2+z^2)&\le1,\\
  \sum_{i=1}^p(x_i/M)^{2n}+n^2 z^2+\eta_n (|x|^2+z^2)&\le1,\\
                         n^2 (|x|^2+z^2)&\le1 .
\end{aligned}\tag{15}
$$
For an ordinary grain use its defining function in the column formula. We need only inputs with the indicated defining functions, including quadratic functions for balls. Each left side has positive definite Hessian, since powers of nonnegative convex functions are convex and there is a positive quadratic term. Its minimum is zero, its gradient does not vanish on the level set one, and so the boundary is smooth with positive curvature. Hausdorff convergence as $n\to\infty$: each summand is at most one on the sublevel set, which bounds the sets from outside by the limit body plus a margin tending to zero; a strict interior point of the product, or a relative interior point of the plate, satisfies the inequality for all large $n$, which bounds them from inside. The same formulas preserve (3) and the graph property by Section 4.2.

*Step 3: convergence of ranks with flat and point limits.* For any finite tuple of compact convex sets $A_1,\ldots,A_s$ and a fixed compact convex clip $Q$, the set of translation tuples giving a common point in $Q$ is
$$
       \{(y-a_1,\ldots,y-a_s): y\in Q,\ a_i\in A_i\}.          \tag{16}
$$
This compact convex set depends continuously, in Hausdorff distance, on the $A_i$. Off its boundary, which is Lebesgue-null, membership stabilizes when the $A_i$ converge. A point outside has positive distance from the limit set. A point with an inner ball in the limit set stays inside by the support inequalities. When the limit set is lower dimensional it has measure zero. For bounded grains and a fixed clip, take all candidate centres in one bounded box, with an independent dominating Poisson process of rate $\Lambda$ for every type of the finite list, and select points by independent uniform marks as in Section 3.2. Centres have absolutely continuous law, so almost surely no tuple of dominating centres lies on the boundary of a limit set (16). Then all intersection tests of the dominating list stabilize as $n\to\infty$, and since every parameter selects a sublist they stabilize simultaneously for all parameters. Hence the nerve of the clipped cover, and so its Betti numbers, are eventually constant in $n$ for all parameters at once. The rank bound of Section 3.2 in terms of the dominating counts is integrable. Dominated convergence applied to the supremum over the parameter box gives uniform convergence of the expected clipped ranks, and (5) gives uniform convergence of the densities. Fix $n$ so that they are within a third of the accuracy. The same argument applies to a fixed number of types when the bodies and rates converge.

*Step 4: equal observations and continuity.* All rates are continuous in the parameters, so the resulting families are continuous by Section 3.2. The two sides use the same types and rates except for the mixing probabilities of one family of masked grains. The separation property of Step 5 below shows that every window meets the region of at most one bit of each masked grain, so $k$ windows see at most $k$ of the $k+1$ bits. The coupling of Section 5.1 therefore gives identical laws for (1), and for histories, on the two sides in dimension $p+1$. Together with Steps 1–3 the vectors are within the prescribed accuracy of (14) on both sides.

*Step 5: separation is retained.* The new bit regions are the old regions times $[-M,M]$. At points in such a product the values in (15) depend only on the indicated bit. Outside these products either $|z|>M$, giving values strictly above one, or the old values agree or are all strictly above one. Hence the same property holds for the new defining functions. Distances between different regions stay greater than $D$. For the history use a smooth convex interpolation of the all-off and chosen defining functions followed by interpolation of the chosen and all-on functions, then dilate as in Section 5.1. Values above one throughout the family stay above one during interpolation. The required nesting follows from pointwise monotonicity in the bits. Compactness permits the time interval of interpolation to be taken short enough that each window sees at most one bit per grain throughout its history. The same construction can thus be iterated. $\square$

## 6.3. Moving one coordinate at a time

For later use, on every compact box of positive parameters $z\in(0,\infty)^d$ there is a fixed finite list with continuously varying rates for which $b$ approximates $z$ uniformly to any desired accuracy. In dimension one use tiny intervals with centres of rate $z_0$. Their rank density tends to $z_0$ by (16) and (5), or by counting isolated Poisson points in the limit. In higher dimension approximate $(z_1,\ldots,z_{d-1})$ in one lower dimension and apply Lemma 6 with $u=z_0$. This finite induction requires no common bound on sizes.

Use the sup norm for vectors throughout the remaining argument.

**Lemma 7 (controlled pairs).** Fix a compact box of strictly positive $z\in\R^d$, an index $0\le r\le d-2$ and a tolerance $\delta>0$. There exists $c>0$ such that for every $\eta>0$ there are continuous families of pairs indexed by $(z,s)$, $-1\le s\le1$, with identical history data within each pair. Their vectors $a(z,s)$ and $b(z,s)$ and difference $\Delta=b-a$ satisfy
$$
 \begin{gathered}
        \|a-z\|,\ \|b-z\|<\delta,\qquad
        |\Delta_i|<\eta\quad(i<r),\\
        \Delta_r(z,1)>c,\qquad \Delta_r(z,-1)<-c .
 \end{gathered}\tag{17}
$$
In particular the positive margin $c$ can be fixed *before* the accuracy on earlier coordinates is specified.

*Proof.* Start in dimension $p=d-r\ge2$ with a common family approximating the last $p$ entries of $z$ to within $\delta/4$. Add switches on a sphere large enough to give $k+1$ regions with mutual distances greater than $D$ and add chain probes as in Section 5.2. Take the two rates small and strictly positive. They can be fixed so that the new vectors stay within $\delta/2$ of the target throughout. This follows from uniform continuity of the ranks per volume on the compact rate box including zero rates. Set the respective even mixture probabilities to $(1-s)/2$ and $(1+s)/2$. At the extremes (11) gives a fixed strictly positive margin $c_*$ for the signed difference of the component densities, uniformly in $z$.

Take $c=c_*/2$. Use $r$ applications of Lemma 6, inserting $z_{r-1},\ldots,z_0$ in that order. Make the sum of the approximation errors on either side smaller than $\min(\delta/2,c_*/4,\eta/2)$. The target operation (14) preserves existing discrepancies and has zero discrepancy in its added coordinate. This proves (17). When $r=0$ no lift is needed. $\square$

# 7. Exact matching of the pairs

The limiting operation (14) by itself would leave a problem for discontinuous observables. We now match *actual* pairs of bounded smooth models, using closeness only to control signs.

## 7.1. A neighbourhood on each level set

Fix $x$ in the positive orthant and work inside any open neighbourhood of it there. Choose $R>0$ so that the closed box of radius $2R$ about $x$ lies inside the neighbourhood. Use the box of radius $R$ as the parameter box in Lemma 7. Write $m=d-1$ for the number of indices $r=0,\ldots,d-2$. For each choose a tolerance $\delta_r$ and corresponding margin $c_r$. Choose in **decreasing** order of $r$, requiring
$$
    \delta_r<\frac{R}{16m},\qquad
    \delta_r<\frac{c_i}{16m}\quad(i>r).
$$
All margins are now fixed. Use Lemma 7 with $\eta<\min_i c_i/(8m)$ for every pair. Denote their vectors by $a_r,b_r$ and the differences by $\Delta_r$. Each has its own independent parameters $z_r,s_r$. Write $\Delta_{r,i}$ for coordinate $i$ of $\Delta_r$.

Let $x',y'$ be within $\min(R/4,\min_i c_i/8)$ of $x$ with $e(x')=e(y')$. We seek a zero of the following square system on the product of the parameter boxes and control intervals.
$$
\begin{aligned}
 a_r(z_r,s_r)-x'-\sum_{q<r}\Delta_q(z_q,s_q)&=0
                         &&(0\le r<m),\\
 \sum_{q=0}^{m-1}\Delta_{q,i}(z_q,s_q)-(y'_i-x'_i)&=0
                         &&(0\le i<m).
\end{aligned}\tag{18}
$$
Each residual is continuous. The coordinate equations of the upper line have strict opposite signs at the corresponding lower and upper faces of $z_r$. Indeed $\|a_r-z_r\|<\delta_r$ and $\sum_q\|\Delta_q\|<R/8$. For the lower line consider the endpoints of $s_i$. Its own summand has the sign of $s_i$ there and magnitude exceeding $c_i$. The total from $q<i$ has magnitude at most $\sum_{q<i}2\delta_q<c_i/8$ when the sum is nonempty. For $q>i$ it is at most $m\eta<c_i/8$. The target difference has magnitude at most $c_i/4$. These are again strict opposite signs.

For clarity the box form of the intermediate value argument follows at once from Brouwer's fixed point theorem. Subtract the vector of residuals from the vector of variables and project coordinatewise back to the box. No boundary point can be fixed, by the strict inward signs. An interior fixed point has all residuals zero.

At such a solution the first pair starts at $x'$, and the last vector of each pair equals the starting vector of the next. The final vector has the prescribed coordinates $0,\ldots,d-2$ of $y'$. Every step preserves Euler density by Section 3.3. Therefore its last coordinate also agrees with $y'$. All pair vectors lie in the chosen neighbourhood. This is an exact chain of $d-1$ pairs. The laws in (1) may change **between** links. Only the two vector values joined by any one link come from models with equal observations.

## 7.2. Consequences

Setting $x'=y'=x$ shows that every positive vector is attained, complementing Section 3.3. On any relatively connected part of an Euler level inside an open set, the classes generated by such links are relatively open by Section 7.1. Their complements are unions of open classes. Hence a connected component belongs to just one class. In the whole orthant each level is convex. Any observable identified even by the history data is constant on every link, so it factors through $e$. The converse follows from Section 3.3. This proves Theorem 3.

The same proof used only operations of Section 4.2 and compact bumps when (4) fails. Together with the one-ball argument, this proves Theorem 4. In particular, no smoothness, measurability or limiting interpretation of $F$ was needed. For a rational function used only where its denominator is nonzero, constancy along local level sets on that open domain implies the formal identity $F\in\R(e)$. Indeed change coordinates to $(e,x_1,\ldots,x_{d-1})$. The partial derivatives in the last $d-1$ variables vanish on an open set, so their numerators vanish identically. A rational function in one variable over a field of characteristic zero with zero derivative is constant, by reducing its numerator and denominator to coprime polynomials. Apply this successively.

## 7.3. Finite sampling does not give a stable inverse

Fix a base-class indistinguishable pair constructed above with a nonzero gap in a specified coordinate. One exists for each coordinate by Theorem 3. For any fixed positive integer $N$ we can approximate both models by real analytic ones while retaining at least half that gap and making the laws of occupancy on any $N$ points in $k$ windows arbitrarily close in total variation, uniformly over the points.

To see this, each constructed grain contains zero in its interior after a choice of centre. Use analytic approximations as in Section 5.1 with Hausdorff errors tending to zero. Equation (16) and (5) give convergence of the rank densities. For each side couple to its approximant by keeping the same centres and marks. At any one point the probability of a discrepancy is at most $\sum_i\lambda_i\vol(K_i\mathbin{\triangle}K_i')$, by counting the grains with different membership. This tends to zero by convergence of convex bodies with interior. Sum the bound over the $N$ locations and use equality of the original data and the triangle inequality. The argument is for fixed-time point samples. A finite sample size chosen uniformly over this unrestricted analytic class cannot turn the exact uniqueness statement into uniform statistical separation.

# 8. Exact finite checks and limitations

**Computational result 8 (finite images).** The following example in Figure 1 exhibits the parity mechanism. It uses polygonal shapes at fixed positions to expose the calculation. The general proof above uses smooth grains at Poisson positions.

Start with $[-4,4]\times[-4,4]$. Independently of the probes below, choose either both side extensions or neither with equal probabilities for the even law. Choose just the left or just the right with equal probabilities for the odd law. The extensions fill to $x=-8$ and $x=8$ respectively, at the height of the original square. Include each of three probe rectangles independently with probability $1/2$:
$$
 [-7,-5]\times[1,8],\qquad [-6,6]\times[7,9],\qquad
 [5,7]\times[1,8].
$$
The two extensions are at distance 8, so a window of diameter less than 8 meets at most one of them and can detect only one bit. Its image law agrees exactly. The programs test this exhaustively for integer point sets on the horizontal line through the centre in windows of width at most $2$, and show that a test at both ends separates the laws. With all probes present, the pairs of ranks $(\beta_0,\beta_1)$ for neither, both, left alone and right alone are respectively
$$
               (2,0),\quad(1,1),\quad(1,0),\quad(1,0).
$$
If any probe is absent the conditional expectations agree between the laws. Thus both the mean component count and the mean hole count have even-minus-odd difference $1/16$. The Euler difference is zero.

The accompanying programs check all $32$ choices of mask and probes. They also extrude each choice and attach from one through 4 complete parallel sheets, testing the finite cone formula of Section 6.1. One calculation uses cubical chains over the field with two elements. The other uses the nerve with boundary matrices over the rationals. They agree in these examples. For masks of two through 10 bits the programs compare all proper projections by enumeration and separately by flipping an omitted bit. These computations test finite claims only. The stress tests include breaking the chain and observing both ends at once.

The observation criteria presuppose an exact Poisson model. A statistic of a single specimen, a percolation probability and a mean number of components per volume answer different questions. The conclusions do not classify percolation probabilities or quantify reconstruction error for a particular material. Two further questions concern isotropic ensembles in which every grain rotates independently, and the attainable pairs on one Euler level *without* passing through a chain.

## Reproducibility and disclosure

The archive includes the source, the figure script, the finite tests and their run logs. Text and code were produced with substantial help from AI systems. The author directed the work. The mathematical arguments are given in the text. No result depends on empirical data.

# References

\small

[1] J. Kahn and G. Kalai. *A counterexample to Borsuk's conjecture*. Bulletin of the American Mathematical Society **29**, 60–62 (1993). [doi:10.1090/S0273-0979-1993-00398-7](https://doi.org/10.1090/S0273-0979-1993-00398-7).

[2] G. Last and M. Penrose. *Lectures on the Poisson Process*. [Version of 21 August 2017](https://stoch.math.kit.edu/img/Last/lastpenrose2017.pdf), §17.3, pp. 183–185. Book [doi:10.1017/9781316104477](https://doi.org/10.1017/9781316104477).

[3] D. Hug, G. Last and W. Weil. *Boolean models*. [arXiv:2308.05861v1](https://arxiv.org/abs/2308.05861v1).

[4] M. Skolnick and S. Torquato. *Understanding degeneracy of two-point correlation functions via Debye random media*. [arXiv:2107.12856v2](https://arxiv.org/abs/2107.12856v2).

[5] I. Benjamini, O. Gurel-Gurevich and R. Peled. *On k-wise independent distributions and Boolean functions*. [arXiv:1201.3261v1](https://arxiv.org/abs/1201.3261v1).

[6] N. Levitt. *The Euler characteristic is the unique locally determined numerical homotopy invariant of finite complexes*. Discrete & Computational Geometry **7**, 59–67 (1992). [doi:10.1007/BF02187824](https://doi.org/10.1007/BF02187824).

[7] R. Forman. *The Euler characteristic is the unique locally determined numerical invariant of finite simplicial complexes which assigns the same number to every cone*. Discrete & Computational Geometry **23**, 485–488 (2000). [doi:10.1007/s004540010016](https://doi.org/10.1007/s004540010016).

[8] C. Zong. *A computer program for Borsuk's conjecture*. [arXiv:2001.03720v1](https://arxiv.org/abs/2001.03720v1).

[9] L. R. Chalmers. *The four-dimensional Borsuk number is five or six*. [arXiv:2611.17375v1](https://arxiv.org/abs/2611.17375v1).

[10] A. Tolmachev. *Novel upper bounds for Borsuk numbers from contact points and spherical partitions*. [arXiv:2611.16775v1](https://arxiv.org/abs/2611.16775v1).

[11] D. Pabst. *Betti numbers in the random connection model for higher-dimensional simplicial complexes and the Boolean model*. [arXiv:2506.13429v2](https://arxiv.org/abs/2506.13429v2).

[12] U. Bauer, M. Kerber, F. Roll and A. Rolle. *A unified view on the functorial nerve theorem and its variations*. [arXiv:2203.03571v6](https://arxiv.org/abs/2203.03571v6).

[13] A. Rainer. *Ultradifferentiable extension theorems: a survey*. [arXiv:2107.01061v2](https://arxiv.org/abs/2107.01061v2).

[14] D. A. Márquez and F. Silva-Toro. *Generator-level dispersion laws for Boolean random closed sets under partial observation*. Zenodo, 22 September 2026. [doi:10.5281/zenodo.22884521](https://doi.org/10.5281/zenodo.22884521).

[15] J. Hörrmann and A. M. Svane. *Local digital algorithms applied to Boolean models*. [arXiv:1511.00820v1](https://arxiv.org/abs/1511.00820v1).
