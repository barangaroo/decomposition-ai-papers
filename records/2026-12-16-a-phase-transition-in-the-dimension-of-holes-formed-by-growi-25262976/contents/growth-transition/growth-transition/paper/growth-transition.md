---
title: "A phase transition in the dimension of holes formed by growing Poisson balls"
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

Which dimensions carry the holes made by overlapping expanding balls? Take Poisson births with constant radial speed in $\R^d$ and mean covering multiplicity $(-t)^{-N}$ at time $t<0$. Count persistence intervals of positive length, giving each equal weight per unit volume. As $d$ increases, the typical homology degree changes from a tight discrete law to a fraction $\alpha_*$ of $d$. The threshold for $N/\sqrt d$ is the mode $x_*$ of the larger of two independent standard normals, and $\alpha_*=(1+2x_*^2)^{-1}$. We give the Gaussian fluctuations, the centre and width of the transition, and the limiting mixing weights. Independent random speeds can separate the transition for holes from the one that includes components. A thinning identity recovers the mean number of intervals in every degree from frozen Boolean models. This uses the classical Miles and Davy formulas for balls. We give an inverse for speed moments and examples where even all snapshot laws lose the pairings. The proofs are analytic. Independent arithmetic checks compare the coefficient and collision formulas in dimensions one through twelve.

# 1. What changes as the dimension grows?

A union of grains can acquire and lose connections many times during growth. Record every connected component in degree zero, every independent loop in degree one, and the analogous homology classes in higher degrees. An interval records when one such class was born and when it disappeared. We ask for the degree of an interval chosen in proportion to the *number* formed. A long lifetime gives no extra weight.

![For common speed the limiting fraction in Theorem 1 jumps at the normal mode, with open endpoints for the window in Theorem 6. The squares use the finite values of Table 3, calculated by two series methods. Both panels include components.](figures/phase.pdf){width=99%}

Take an inverse power for the mean number of balls covering a point. This choice gives the usual Fréchet form $\exp(-u^{-N})$ for the distribution of the negative arrival time, $u>0$. The exponent $N$ can be read from that one-point law. Changing the units of distance, time or speed leaves the degree probabilities unchanged. Figure 1 shows a danger in extrapolating from one range of dimensions. Even with the same $N$, a large apparent fraction can collapse over a short range.

## Related results

Poisson birth and growth with random speeds occurs in models of expanding signals. Bhattacharjee, Molchanov and Turin [1, pp. 1–2] study exposed seeds. They describe why a hidden seed can affect the future if its speed is higher. We too allow every seed to grow. For a common speed a seed born inside another grain stays inside it. This distinction matters for interpreting nucleation in real materials.

For a fixed time, the mean Euler characteristic of a Boolean union is classical [2]. Bobrowski and Skraba [3, §3.2] explain how critical point counts lead to an Euler polynomial for a common-radius model. We use a polynomial in the retention probability to go in the reverse direction, even when the balls have different ages and growth histories. Its coefficients give separately the rates of events in each dimension. Integration gives the counts of intervals. The aggregate factor of two between critical simplices and persistence pairs for Poisson mosaics is described in [9, pp. 22–23 of the authors' version].

The asymptotic analysis has relatives in the theory of random partitions. Both an extensive number of parts and a single very large part can occur in one limiting mixture [4]. Composition schemes also give transitions between discrete and Gaussian regimes [5]. Here both the inner coefficients and the outer exponent vary with the target size. At common speed the discrete limit below threshold uses a Mittag-Leffler function as its probability generating function. The continuous Mittag-Leffler limit at criticality in [5] concerns a different scaling.

Table 1 distinguishes these inputs and comparisons. The scalar saddle is known [6]. Our question is why it determines a threshold and a jump in a growth model. The prior-work search of 16 December 2026 covered the geometry, growth, random partitions and the saddle. The accompanying search note records sources and limits. No priority is asserted.

| Source | Setting | Result used or compared |
|:--|:--|:--|
| [1] | Poisson arrivals and random speeds | Normal approximation for exposed seed statistics |
| [2] | Stationary isotropic Boolean union | Mean intrinsic volume formulas at fixed intensity |
| [3] | Equal balls on a flat torus | Euler curve from critical points |
| [4] | Fixed Gibbs weights with matching tails | Mixture of dense and convergent cases |
| [5] | Fixed sequence-like composition scheme | Change of limit law under a weight per part |
| [6] | Graphs with bounded maximum degree | Normal saddle and edge variance |
| This paper | Growing Poisson balls with inverse-power covering mass | Interval counts, speed inversion, threshold and two possible windows |

Table: Settings and results compared in Section 1. The mean-value input is [2, Corollary 3.26]. The mixture and composition comparisons are [4, Theorem 3.12] and [5, Theorem 6].

# 2. Model and main conclusions

Use ordinary homology with coefficients in any field. In a closed observation ball $Q$ keep all grains intersecting $Q$, including those centred outside, and intersect each with $Q$. At each time form the nerve, with one simplex for each nonempty intersection. These finite complexes increase by inclusion. We use their persistence intervals, omitting intervals of length zero. Convexity also gives the usual interpretation by the union. A final component contributes one interval. Its contribution per volume tends to zero. All spatial limits below are for the radius of $Q$ tending to infinity at fixed $d$, before taking $d$ large.

Write $\kappa_d=\pi^{d/2}/\Gamma(1+d/2)$, and $(r)_k=\Gamma(r+k)/\Gamma(r)$. A seed with centre $y$, birth time $h<0$ and speed $L>0$ occupies the closed ball with centre $y$ and radius $L(t-h)$ at $h\le t<0$. Use the Poisson intensity
$$
 \dd y\;\frac{(N)_{d+1}}{\kappa_d\,d!\,m_d}
       (-h)^{-1-d-N}\dd h\;\PP_L(\dd L),
 \qquad N>0,\quad m_i=\E L^i,\quad m_d<\infty.                    \tag{1}
$$
The beta integral gives $V(t)=(-t)^{-N}$ for the expected number covering the origin. We call $V$ the covering mass. Denote by $B_j$ the limiting number of degree $j$ intervals per volume. Set
$$
 Z_d(a)=\sum_{j=0}^{d-1} a^{-j} B_j/B_0,\qquad
 \PP_a(J_d=j)=a^{-j}B_j/(B_0 Z_d(a)),\qquad a>0.                 \tag{2}
$$
Thus $a=1$ gives equal weight to all intervals. The optional parameter $a$ describes the generating function. Conditioning on $J_d>0$ keeps only holes.

## 2.1. Common speed

For the standard normal density and distribution function $\phi,\Phi$, put
$$
 S(x)=\frac{x\Phi(x)}{\phi(x)}
     =x\int_0^\infty e^{xy-y^2/2}\dd y,\qquad
 S(x_*)=1,\quad x_*>0,\quad \alpha_*=\frac1{1+2x_*^2}.
$$
There is a unique positive root because $S$ increases from zero to infinity. The density of the maximum of two independent standard normals is $2\phi\Phi$. Its derivative has the sign of $\phi-x\Phi$, so its mode is $x_*$. Write
$$
 E(z)=\sum_{j\ge0}\frac{z^j}{\Gamma(1+j/2)}
     = e^{z^2}(1+\operatorname{erf} z),\qquad z_*=\sqrt\pi/2 .
$$
The equality follows from $E'=2zE+2/\sqrt\pi$ and $E(0)=1$.

**Theorem 1 (common speed).** Suppose $L$ is constant, $a=1$, $N=N_d\ge\nu>0$, and $N/\sqrt d\to c<\infty$. Then the following hold.

* If $c<x_*$, $Z_d(1)\to E(z_*)$ and the limiting degree law, with convergence of all moments, is
$$
 p_j=\frac{z_*^j}{E(z_*)\Gamma(1+j/2)},\qquad j\ge0.
$$
Its mean is $\pi/2+1/E(z_*)$.
* If $c>x_*$, $d^{-1}\log Z_d(1)\to\log(c/x_*)$ and $J_d/d\to\alpha_*$ in probability. The variable $(J_d-\E J_d)/\sqrt d$ has a normal limit with variance
$$
 \sigma_*^2=\frac{x_*^2(3-2x_*^2)}{(1+2x_*^2)^3}.
$$
In particular $\operatorname{Var}(J_d)/d\to\sigma_*^2$ in this case.
* There are centres
$$
 N_d^*=x_*\sqrt d-\tfrac12(1-x_*^2)\log d+O(1).
$$
For fixed $s\in\R$, at $N=N_d^*+s x_*/\sqrt d$ the limit of $J_d/d$ has masses $1/(1+e^s)$ at zero and $1/(1+e^{-s})$ at $\alpha_*$. Conditional on the lower branch $J_d/d<\alpha_*/2$, $J_d$ still has limiting probabilities $p_j$. At $N=x_*\sqrt d$ the upper branch prevails.

The proof is given by Theorems 5 and 6. For orientation, the values below are truncations, with arithmetic described in Section 8.
$$
\begin{aligned}
 x_* &= 0.5060544689891807\ldots, & \alpha_* &= 0.6612959510850691\ldots,\\
 \sigma_*^2 &= 0.1842471088749314\ldots, & E(z_*) &= 3.9257708130843311\ldots .
\end{aligned}
$$
The limiting mean below threshold is $1.8255233721606288\ldots$. These statements concern counts. Neither the volume fraction covered nor the longest-lived hole is the statistic in (2).

## 2.2. General growth and what a snapshot determines

Here is the geometric principle behind the calculation. Allow any translation-invariant Poisson birth process with independent spatial translations, of intensity $\dd y\,I(\dd m)$, where the mark $m$ gives the whole path of one grain relative to its seed. At activation a grain is a point. Subsequently it is a strictly convex compact body with interior. The sets vary continuously in Hausdorff distance from activation and each earlier active set lies in the interior of every later one. All paths are measurable. Use an open time range starting from zero activity, allowing simultaneous activations inside it. At each interior time $t$ the measure $\Lambda(t)$ of active marks is finite, as is the integral over them of the $d$th power of the enclosing radius about the seed. The covering mass $V(t)$ is the integral of grain volume. It is continuous by domination on compact time intervals. Take both $V,\Lambda$ to vanish at the lower end.

Freeze at $t$. Sweep a closed half-space through the union in a fixed direction. For any minimally supporting tuple of $j+1$ grains, count its unique lowest common point if no other grain contains that point. Minimal means that dropping any grain lowers the minimum, with the empty family unconstrained. Denote this mean count per volume by $H_j(t)$. For the time evolution use the earliest common point instead, and write $C_j(\dd t)$ for the intensity by time of those exposed supports. A singleton contributes at its activation. These definitions use free space. For a quantity per volume one can count points in any region of volume one. Put $H_{-1}=H_d=0$.

**Theorem 2 (snapshot identity).** Under these hypotheses $H_j$ is independent of direction, even for anisotropic grains. As Stieltjes measures, for $0\le j\le d$,
$$
 \boxed{\displaystyle C_j=\dd H_j+(H_{j-1}+H_j)\dd V.}         \tag{3}
$$
The intensity $C_j$ counts births of degree $j$ and deaths of degree $j-1$ together. If observation balls become fully covered almost surely before the upper end, $H_j$ vanishes at both ends, the integrals below are finite, and exposed event counts per volume in clips have uniformly vanishing expected tails at the two ends, then
$$
 \boxed{\displaystyle B_j=\int H_j(t)\dd V(t),\quad 0\le j<d.} \tag{4}
$$
Here the limits of counts per volume hold in $L^1$. These hypotheses on the full sweep hold in (1). At every interior time the separate birth and death intensities through that time can also be recovered by including the instantaneous Betti densities. The required snapshot data are the covering mass and expected Euler density at each retention probability, and, for that separation, the unthinned Betti densities.

**Theorem 3 (degree counts and speeds).** In (1) define
$$
\begin{aligned}
 h_d&=1+d/N,\qquad M_d=m_d^{1/d},\qquad F_i=m_{d-i}/M_d^{d-i},\\
 q_i&=\frac{\sqrt\pi\,\Gamma((d+1-i)/2)(N)_i}
 {2^i\Gamma((d+1)/2)\Gamma((i+1)/2)},\quad 0\le i\le d,\\
 U(z)&=\sum_{i=1}^d q_i F_i z^i .
\end{aligned}
$$
Thus $q_0=F_0=F_d=1$. For $1\le k\le d$,
$$
\begin{aligned}
 B_0&=\frac{\Gamma(h_d)(N+1)_d}{\kappa_d\,d!\,m_d},\\
 \frac{B_{k-1}}{B_0}
   &=\frac{(h_d)_k}{h_d\, k!\, q_d}[z^d]U(z)^k,\qquad
 Z_d(a)=\frac{a}{h_d q_d}[z^d](1-U(z)/a)^{-h_d}.
\end{aligned}\tag{5}
$$
At fixed $N,d$ every positive-degree ratio is strictly maximized by constant speed, up to its arbitrary scale. Two laws give the same list of ratios if and only if $L/\E L$ has the same moments through order $d$ for both. Across all dimensions this identifies bounded speeds up to scale. For general unbounded speeds different laws can agree in every dimension.

**Theorem 4 (loss of pairings).** In every fixed $d\ge1$ there are two growth processes satisfying Theorem 2, with the same law of the unlabelled grains at each time, even under homogeneous thinning, whose limiting mean persistent ranks between two given times differ simultaneously in all degrees $0,\ldots,d-1$.

Here a persistent rank is the dimension of the image from the earlier homology group into the later one. It counts intervals spanning both observations. Theorem 4 separates the marginal endpoints of intervals from their joint law.

## 2.3. The speed parameter

Keep the speed law fixed as $d$ varies and assume all its positive integer moments are finite. Suppose
$$
  \tau_d=F_1=\frac{m_{d-1}}{m_d^{1-1/d}}\longrightarrow \tau .
$$
Then $0\le\tau\le1$. A finite essential supremum gives $\tau=1$. For a tail $\PP(L>y)=e^{-y^p}$, $p>0$, substitution of $m_i=\Gamma(1+i/p)$ and Stirling's formula give $\tau=e^{-1/p}$. A nonconstant lognormal speed has $\tau=0$. Write $R=\|L\|_\infty$, allowing infinity, and $K_d=F_1F_{d-1}=\tau_d m_1/M_d$. Set
$$
 S(x)=a,\quad x=x(a)>0,\quad
 \alpha=\frac1{1+x^2(1+1/a)},\quad
 \sigma^2=-\frac{\dd\alpha}{\dd\log a},\qquad z_a=z_*/a .
$$
Use the following constants for the lower branch,
$$
 D=\E E(z_a L/R),\qquad
 D_+=\begin{cases}
    (D-1)R/m_1,& R<\infty,\\
    1/a,& R=\infty.
 \end{cases}                                                   \tag{6}
$$
Take $L/R=0$ for $R=\infty$. In particular $D=1$ in that case.

**Theorem 5 (two regimes).** For fixed $a>0$, $N\ge\nu>0$ and $N/\sqrt d\to c<\infty$,
$$
 d^{-1}\log Z_d(a)\longrightarrow\max(0,\log(c\tau/x))
$$
with $\log0=-\infty$.

* If $c\tau<x$, $Z_d(a)\to D$ and $(Z_d(a)-1)/K_d\to D_+$. The limiting probabilities are
$$
 \PP_a(J_d=j)\longrightarrow
 \frac{z_a^j\,\E (L/R)^j}{D\,\Gamma(1+j/2)},\qquad j\ge0,
$$
where the zeroth power is one. Given positive degree the limit is this law conditioned to be positive for bounded speeds, and point mass at one for unbounded speeds. All these limits include convergence of moments.
* If $c\tau>x$, $J_d/d\to\alpha$ in probability, with the same conclusions on conditioning to be positive. The centred degree divided by $\sqrt d$ tends to $\mathcal N(0,\sigma^2)$ with convergence of all moments.

**Theorem 6 (transition windows).** Suppose $\tau>0$, $c_0=x/\tau$. There are explicitly computable centres $N_d^*,N_d^+$, both asymptotic to $c_0\sqrt d$, for the two sampling laws in Table 2 below. In either case take $N$ equal to the corresponding centre plus $s c_0/\sqrt d$. The probability of $J_d/d\ge\alpha/2$ tends to $1/(1+e^{-s})$. On this event the fraction converges to $\alpha$ and the conditional centred fluctuations are as in Theorem 5. On the complement the degree has the corresponding limiting lower law of Theorem 5. These conditional assertions hold throughout $N/\sqrt d\to c_0$. They use centring within the upper branch. For offsets tending to either infinity in units of the width, still with $N/\sqrt d\to c_0$, the upper-branch probability tends to one or zero, respectively.

For unbounded speeds the positive-degree centre is earlier as $N$ increases. In units $c_0/\sqrt d$ the separation is asymptotic to $\log M_d\to\infty$. If $0<\tau<1$ this is asymptotic to $(-\log\tau)\log d$. For a common speed we give a sharper expansion in Section 7.

| Step | Calculation | Used for |
|:--|:--|:--|
| Section 3 | Spatial and temporal sweeps, then thinning | Theorem 2 |
| Section 4 | Static mean values and recovery of moments | Theorem 3 |
| Section 4 | Interchange of two growth paths | Theorem 4 |
| Section 5 | One large part or only small parts | Lower branch of Theorem 5 |
| Section 6 | Renewal coefficient near its pole | Upper branch and fluctuations |
| Section 7 | Upper weight equal to $D$ | All intervals, centre $N_d^*$ |
| Section 7 | Upper weight equal to $K_d D_+$ | Positive degrees, centre $N_d^+$ |

Table: The proof of Theorems 5 and 6 uses (5). The last two rows give the choices of sampling law. Together they imply the common-speed conclusions of Theorem 1.

# 3. From two sweeps to the snapshot identity

We give details of Theorem 2. In this section $r\ge1$ denotes the radius of the observation ball $Q$. Expectations of sums over unordered $k$-tuples of distinct Poisson sites are computed by inserting $k$ specified sites into an independent copy, integrating against their product intensity and dividing by $k!$. This follows on a finite intensity set by conditioning on its Poisson count and cancelling the falling factorial. Increasing such sets gives the formula for nonnegative summands.

## 3.1. A single contact

Only finitely many active grains meet the clip through any interior $t$ almost surely. Indeed the volume of possible translations for one of them is bounded by a constant times $r^d$ plus a constant times its enclosing radius to power $d$. For the moment work with this finite list.

Every simplex in the time sweep enters at a unique point. If the intersection at entry contained two distinct points, their midpoint would lie in the interior of all the grains and of $Q$. Such an intersection persists a little earlier by convexity and Hausdorff continuity, for example by the support function inequalities. An activating point already gives uniqueness. The lowest point in the frozen sweep is likewise unique by strict convexity. In time take a minimal supporting subfamily, retaining $Q$ as a constraint. Its size is at most $d+1$ by Helly's theorem applied just before entry and passage to a repeated subfamily. In the frozen sweep at most $d$ grains suffice because the moving half-space has to participate in the infeasibility certificate. In the latter argument the bottom of $Q$ itself is a special case treated below.

For either sweep the point and value for a specified support are determined by that tuple. Almost surely any extra active grain through that point contains it in its interior. Conditional on the tuple and the extra mark, boundary contact requires a spatial translate from a set of Lebesgue measure zero, also for a point grain. This argument applies simultaneously to all the relevant tuples by factorial integration. All members of a minimal support have the point on their boundaries. Indeed, if one held it in its interior, move a short distance towards a feasible point for the remaining constraints at an earlier value. In a height sweep this immediately lowers the height. In time, at the contact time the other grains contain that earlier point in their interiors by strict nesting. A short segment thus gives a point feasible slightly earlier, still in the omitted grain. If needed perturb into the interior of $Q$. This contradicts minimality of the entry value.

It follows that the simplices assigned to the same contact point and value are exactly a support with arbitrary subsets of its extra grains attached. To see uniqueness, any second minimal support for the same contact could contain no grain outside the original support by the boundary argument. If a face enters at the same value its entry point must also agree, by uniqueness for that face. Consequently the relative chain groups split over these contacts. With at least one extra grain the summand is an augmented simplex complex with a degree shift and is acyclic. With no extras it has just one generator in degree $k-1$ for a support of size $k$.

Non-singleton minimal supports in time almost surely have distinct times, also distinct from singleton activations. Nested supports cannot both be minimal at the same value. For two incomparable supports, condition on all but the position of a member of the non-singleton absent from the other. At the prescribed time a minimal contact requires intersection with the other constraints but no common interior. All involved grains must then have been active strictly earlier, since otherwise a singleton suffices. The intersection of the other constraints has interior at this time, by minimality and strict nesting. The omitted translate must be on the boundary of the Minkowski difference of two convex bodies, a null set. For a clipped singleton entering after activation use the same argument with $Q$. Simultaneous exposed singleton activations merely add components.

Thus the long exact sequence of a pair shows that every exposed support of index $j=k-1$ either creates a degree $j$ interval or ends a degree $j-1$ interval, with exactly one such change at an isolated contact. We take each tied step at once. Zero-length intervals that could arise on refining the step simplex by simplex are discarded. The Euler increment is $(-1)^j$. For height we need only this Euler calculation, so distinct heights are unnecessary. At the very bottom of $Q$ the incident grains, if any, enter as a full simplex with Euler increment one. This term is bounded by one.

## 3.2. Boundary and spatial limits

At fixed $t$ let $R_i$ be the enclosing radii of a collection of active grains. Anchor a tuple at one of smallest radius $R_1$. To have a common point in $Q$, its seed must lie within distance $R_1$ of $Q$. Each other centre lies within $2R_i$ of the anchor. After division by $\vol Q$, the bound on the translation integral is
$$
 C_{d,k}(1+R_1^d/r^d)\prod_{i=2}^k R_i^d .
$$
There are at most $k$ choices of anchor. For a contact on the boundary of $Q$, replace the anchor region by the $R_1$-neighbourhood of that boundary. For each fixed set of marks the resulting ratio tends to zero, so the integrable bound gives a vanishing mean error. The same bound holds when the intersection occurred earlier since grains are nested. A clipped contact in the interior is precisely a free contact there. An earlier feasible point outside the clip would give an earlier point inside by the segment argument. Thus boundary terms do not change densities.

For clarity, the unbounded-space counts of exposed supports through $t$ per volume converge in $L^1$ to their intensities. Retain only grains of enclosing radius at most $A$ at $t$. Counts in unit cubes are then independent at distances exceeding $4A+2\sqrt d$ and have bounded second moments by finite local Poisson counts. A variance estimate and the negligible fraction of partial cubes give the claim for this truncation. The expected density of supports with omitted members tends to zero by the tuple bound. For a retained support the probability of an omitted blocker at its entry is bounded by the integral of grain volumes at $t$ over omitted marks, by independence. This too tends to zero. This proves the assertion without moment assumptions of order higher than $d$.

We will also use existence of the spatial limit for Betti numbers and ranks at two fixed times. One proof is to truncate as above and tile by cubes of side $b\gg A$. A finite union of these clipped complexes can be compared with the direct sum of the separate cube complexes by removing the grains that meet any cut. For a rank in degree $j$, removing simplices from both ends affects it by at most the number of removed $j$- and $(j+1)$-simplices at the two times. Indeed the cokernel of the map at the earlier time costs at most the removed $j$-faces and the kernel at the later time at most the removed $(j+1)$-faces, by the relative chain groups. Apply this separately to the large clip and to the pieces. For fixed truncation the expected error per volume is $O_A(1/b)$ plus a term tending to zero with $r$, since an affected simplex meets a boundary layer of thickness $O(A)$. Cube averages converge in $L^1$ at fixed $b$ by the same variance bound. Letting $b\to\infty$ gives a Cauchy criterion in $L^1$, then the tuple estimate removes truncation. Use the later time to truncate at both ends. Taking the two times equal gives the Betti assertion.

## 3.3. Recovering each index

Retain each mark independently with probability $u\in(0,1]$. Let $\chi(u,t)$ be the expected Euler characteristic per volume in the spatial limit, which exists by the contact count. A support of size $k$ is retained with probability $u^k$. At its point the rest of the retained process misses it with probability $e^{-uV(t)}$, by independent Poisson insertion. In particular the ratio of this probability to that at $u=1$ is independent of the support. The frozen sweep therefore gives
$$
 \chi(u,t)=e^{(1-u)V(t)}
   \sum_{j=0}^{d-1}(-1)^j u^{j+1} H_j(t).                      \tag{7}
$$
The same count in time gives, including possible atoms,
$$
 \dd_t\chi(u,t)=e^{(1-u)V(t)}
   \sum_{j=0}^{d}(-1)^j u^{j+1} C_j(\dd t).                     \tag{8}
$$
This follows first on half-open time intervals by taking differences of Euler characteristics. The tuple bound ensures local finiteness. In particular the left side of (7) is right-continuous and locally of bounded variation. Inversion at $d$ distinct retention probabilities gives these properties for all the $H_j$. It shows also that $H_j$ is independent of the direction, since the left side is. The product rule in (7), using continuous $V$, now gives (3) by comparison of the coefficients in (8).

Let $G_j(t)=\int^t H_j\dd V$ from the lower end and let $\beta_j(t)$ denote the limiting Betti density. Use zeros for indices outside the range. The total through $t$ of the index $j$ events is $H_j(t)+G_j(t)+G_{j-1}(t)$. The lower endpoint term is zero by the tuple bound. Given this total, the birth count is obtained by subtracting the death count in the preceding degree. The death count in the current degree is in turn its birth count less $\beta_j(t)$. Start at zero with no preceding deaths. This proves the claim on endpoint intensities. For the full sweep, the difference of births and deaths per volume vanishes since the terminal clip is contractible. Uniform tail control permits passage from interior times to the full counts in $L^1$. Integration of (3) and induction over $j$ give (4).

## 3.4. Endpoint control for (1)

For balls, the estimate in Section 3.2 bounds possible support counts of size $k$ per volume through $t$ by
$$
 C_{d,k}\big(\Lambda(t)+V(t)/r^d\big)V(t)^{k-1}.                \tag{9}
$$
Here $\Lambda$ is proportional to $V^{1+d/N}$. For exposed time contacts with $w<V\le 2w$, use (9) at the upper endpoint and insert the factor $e^{-w}$ at contact. This bound is summable over all dyadic $w=2^\ell$, $\ell\in\Z$, uniformly for $r\ge1$. For frozen contacts the corresponding spatial limit is bounded by $C_{d,k}e^{-V}\Lambda V^{k-1}$, which gives the required endpoint limits and integrals.

For a fixed clip take a bounded speed interval bounded away from zero having positive probability. At $t=-u$ use births with $-3u\le h\le-2u$ and speeds in this interval. Their radii are at least a positive constant times $u$ and the centre intensity is a positive constant times $u^{-d-N}$. A net in the clip with mesh sufficiently small compared to $u$ has $O_Q(u^{-d})$ points. Requiring one such centre within half the minimum radius of each net point suffices for coverage. Failure has probability at most $O_Q(u^{-d})\exp(-c_1u^{-N})$ for some $c_1>0$. This tends to zero, proving eventual full coverage by monotonicity. This completes Theorem 2.

# 4. Exact counts and a missing joint law

## 4.1. Coefficients for balls

At a fixed time put $M^{(i)}=\int R_m^i\dd I$ over active marks, with $R_m$ the radius. Thus $V=\kappa_d M^{(d)}$. Set
$$
 g_d=\frac{d!\kappa_d}{(2\pi)^d},\qquad
 b_{d,i}=\frac{\sqrt\pi\Gamma(1+d/2)}
               {\Gamma((i+1)/2)\Gamma(1+(d-i)/2)} .
$$
The static input is the classical Boolean mean-value formula in [2, Remark 3.24 and Corollary 3.26, pp. 17–18] applied to the Euler characteristic. Its hypotheses hold here. The grains are isotropic, their intensity is finite and the mean volume after adding a unit ball is finite. For Euler characteristic, the value on a nonempty convex intersection is one, so the local integrability also follows by the Poisson bound on grains meeting a compact set. The $d-i$ intrinsic volume of a ball is $\binom di\kappa_d R_m^{d-i}/\kappa_i$ by the parallel-volume polynomial. Multiplication by $(d-i)!\kappa_{d-i}/(d!\kappa_d)$ in [2] gives $\kappa_d b_{d,i} R_m^{d-i}/(2\pi)^i$ by gamma duplication. In the term with $k$ factors the sum of the $i$'s is $d$. Comparing the coefficient of $u^k$ after removing the exponential in (7) gives
$$
 H_{k-1}(t)=\frac{e^{-V}g_d}{k!}[z^d]
       \left(\sum_{i=1}^d b_{d,i}\kappa_d M^{(d-i)}z^i\right)^k. \tag{10}
$$

In (1) the age integral for index $i$ is
$$
 \int_0^\infty v^{d-i}(|t|+v)^{-1-d-N}\dd v
   =|t|^{-N-i}\frac{\Gamma(d-i+1)\Gamma(N+i)}{\Gamma(d+N+1)}.
$$
Consequently $b_{d,i}\kappa_d M^{(d-i)}=V q_i F_i/(|t|M_d)^i$. Substitution into (4) gives
$$
 B_{k-1}=\frac{g_d}{m_d\, k!}\Gamma(k+1+d/N)[z^d]U(z)^k.
$$
In particular $g_d q_d=(N)_d/(\kappa_d d!)$. This proves (5). The case $k=1$ also follows by counting exposed activations directly.

## 4.2. Which speed laws give these counts?

For $0<i<d$, Hölder gives $F_i\le1$ with equality possible only for constant speed. If $k\ge2$, every part in the coefficient of $U^k$ lies in this strict range and every term is positive. This proves the maximization assertion.

Conversely the $k=d$ row determines $(q_1F_1)^d$, hence $F_1$. For $2\le i<d$ take $k=d-i+1$. The only term involving a part of size at least $i$ is
$$
 k q_iF_i(q_1 F_1)^{k-1}.
$$
Subtract the already known terms to recover $F_i$. Thus the observations give all moments of $L/M_d$ through order $d$, including its known $d$th moment one. Changing to mean one or back uses only those moments. In dimension one the claim reduces to the zeroth and normalized first moments. This proves the equivalence.

For bounded normalized speeds the moments determine the law by polynomial approximation on a compact interval. Even a competitor of unknown support must have the same finite upper endpoint by the limit of its moment norms. For a counterexample without boundedness use the classical perturbation of Heyde [7], displayed in [8, §4, p. 10]. Let $\log L$ have density $\phi(y)(1+\theta\sin(2\pi y))$ for $|\theta|<1$. Its integer exponential moments are unchanged since multiplying by $e^{jy}$ shifts a Gaussian by the integer $j$ up to a constant, preserving the zero sine integral. Distinct $\theta$ give different densities and the same mean speed, completing Theorem 3.

## 4.3. Keeping all snapshots while changing the pairings

To prove Theorem 4 take two independent homogeneous Poisson processes, old and young, each of intensity $\mu$. Activate the old points before $s$ and the young points after $s$. Give the old balls radius one at $s$. At some later $u$ give both types radius $1+\eps$. At $t>u$ the two radii are $1+2\eps$ and $3$. Swap the paths after $u$ to obtain a second process. Use strictly increasing piecewise linear interpolation from birth and continue increasing without bound. Each time gives identical laws upon forgetting the type and birth labels, since the two processes have equal intensity. The hypotheses on full sweeps follow as in (9), using bounded $\Lambda$ and accounting separately for the finite number of activation times. Either population by itself eventually covers each clip.

In degree zero the image counts final components containing an old point. Let $r_o$ denote the old radius at $t$. The density of this rank, as $\mu\downarrow0$, is
$$
  \mu-\tfrac12\mu^2\kappa_d(2r_o)^d+O_d(\mu^3),                  \tag{11}
$$
where $O_d(\cdot)$ denotes an error bound. Indeed count old vertices and subtract the edges of adjacent old pairs at $t$. This is exact on each final component of at most two sites. The total error on larger components is bounded by charging each vertex and each such edge to a connected triple containing it. All adjacency distances are at most six. The expected density of these triples is $O_d(\mu^3)$ by factorial integration. One can work with centres in the clip and whole balls for this count, since all changes from clipping or admitting outside centres are in a boundary layer of fixed width at the specified times. Section 3.2 gives the resulting negligible error. The second order terms in (11) differ.

For $1\le j<d$, choose a regular $(j+1)$-simplex with facet circumradius strictly below one and circumradius strictly above $1+2\eps$. This is possible simultaneously in the sense of a common sufficiently small $\eps$ for the finite list of dimensions, since a regular simplex has strictly smaller facet circumradius. Its minimum enclosing radius equals its circumradius by averaging squared distances to its vertices. In disjoint boxes require one old site near each vertex and no other site within the box, leaving a buffer wider than six. Perturbations in sufficiently small open sets preserve the two inequalities. With the smaller old radius the boundary class survives in that isolated component. The mean rank per volume is at least a positive constant times $\mu^{j+2}$ for small $\mu$.

With the larger old radius, any final component of at most $j+2$ sites gives zero image. A nonzero $j$-cycle on this many vertices at $s$ needs all $j+2$ old vertices and all facets of the simplex. Indeed each codimension-one face of a participating facet must cancel against the unique other possible facet. Every distance is then at most two. The whole simplex is present at $t$, since any one vertex is a common point of the radius-three balls. In larger components charge each early $j$-face to a connected tuple of $j+3$ sites extending it in the final adjacency graph. The same bounded-distance integral costs $O_d(\mu^{j+3})$ per volume. Section 3.2 gives the limits again. Taking $\mu$ small proves strict differences over every field in every degree.

# 5. Why two contributions survive

Put $b=N/\sqrt d$, $h=h_d$ and keep $a$ in a compact subinterval of $(0,\infty)$ in the estimates below. We decompose the positive sum (5) according to the ordered parts $i_1,\ldots,i_k$ of $d$. The degree is $k-1$. All decompositions here are of a counting formula. No geometrically canonical partition of the coordinates is required.

## 5.1. Speed estimates

Write $\Delta_i=\log m_i-\log m_{i-1}$, $t_d=-\log\tau_d$. Log convexity of moments makes the $\Delta_i$ nondecreasing and gives
$$
 d\,t_d=\sum_{i=1}^{d-1}(\Delta_d-\Delta_i),\qquad
 \log M_d=\log m_1+\sum_{i=2}^d \frac{t_i}{i-1}.               \tag{12}
$$
Here $d\,t_d$ denotes multiplication by $d$. The limit of $M_d$ is $R$, by the lower bound from any interval of positive probability near the upper endpoint. If $R<\infty$, then $\Delta_i\to\log R$ by monotonicity and averaging, giving $\tau=1$. If $\tau>0$, then $\log M_d=O(\log d)$ and
$$
 F_i=\prod_{s=0}^{i-1} M_d e^{-\Delta_{d-s}}\longrightarrow \tau^i
$$
at each fixed $i$, since $M_d/M_{d-s}\to1$ by (12). For $\tau=0$ use log convexity between $1$ and $d$ to get $F_i\le F_1^{(d-i)/(d-1)}$ for $i\ge1$.

For $d\ge3$ put
$$
 w_d=(F_1^{d-1}/F_{d-1})^{1/(d-2)}.
$$
Log convexity now between $1$ and $d-1$, summed over parts of a composition, yields
$$
 \frac{\prod_{r=1}^k F_{i_r}}{K_d}\le w_d^{k-2}\le1,\qquad k\ge2. \tag{13}
$$
The last inequality follows from $F_1^{d-1}\le F_{d-1}$ by interpolation from $0$. Moreover $w_d\to\tau$. This is immediate from (12) if $\tau>0$. Otherwise
$$
 (d-2)(-\log w_d)=d t_d-(\Delta_d-\Delta_1).
$$
Here $\Delta_d\to\infty$, and for every fixed $r$ the sum in (12) is at least $r(\Delta_d-\Delta_r)$ eventually. Thus the subtracted term is $o(d t_d)$ and $w_d\to0$. This estimate will keep the conditional law meaningful even when positive-degree intervals are very rare.

## 5.2. Part sizes

The exact relations are
$$
 q_1=\frac{\sqrt\pi\,\Gamma(d/2)N}{2\Gamma((d+1)/2)},\quad
 \frac{q_{i+2}}{q_i}=\frac{(N+i)(N+i+1)}{(i+1)(d-i-1)},\quad
 q_d=\frac{\sqrt\pi\,\Gamma(d/2)}{2\Gamma((d+1)/2)}
       \frac{\Gamma(d+N)}{\Gamma(d)\Gamma(N)}.                  \tag{14}
$$
For fixed $i\ge1$ and $b\to c$, $q_i$ tends to the coefficient of $z^i$ in $S(cz)$. Indeed the coefficients of $S$ start with $\sqrt{\pi/2}$ and $1$ in degrees one and two, then have step-two ratio $1/(i+1)$ by its integral. For a small fixed $\delta>0$ let
$$
 T(z)=\sum_{1\le i\le\delta d}q_i F_i z^i .
$$
On any prescribed disk $|z|\le A$, by choosing $\delta$ sufficiently small we have
$$
 T(z)\ \longrightarrow\ S(c\tau z),\qquad |T(z)|\le C_A b|z|.   \tag{15}
$$
Convergence holds also for all fixed-order derivatives there. In fact the ratio in (14) up to $\delta d$ is bounded by $C(1/(i+1)+\delta)$ for bounded $b$. After a fixed initial segment this gives geometric decay even on a slightly larger disk. The initial coefficients are $O(b^i)$ at fixed $i$, using $N\ge\nu$. The same estimates hold locally uniformly for complex $b$ near any fixed positive $c$, replacing $N$ by $\sqrt d\,b$ in (14) and using absolute values. This observation will justify derivatives in the window calculation.

Uniformly for $\delta\le u=i/d\le1-\delta$, Stirling's formula gives
$$
 \log q_i=-\tfrac d2\{-u\log u-(1-u)\log(1-u)\}+o(d),
 \qquad \log q_d=o(d).                                         \tag{16}
$$
For example replacing $\log (N)_i$ by $\log\Gamma(i)$ in the interior costs $O((1+N)\log d)$, and the remaining gamma terms give (16). At the right endpoint (14) suffices.

## 5.3. Excluding intermediate parts

Let $p=\max(0,\log(c\tau/x))$. Every composition belongs to exactly one of the following groups, taking $\delta<1/2$.

1. All parts are at most $\delta d$.
2. One part exceeds $(1-\delta)d$.
3. There is a part in $(\delta d,(1-\delta)d]$.

In group 3 there are at most $1/\delta$ parts larger than $\delta d$. If their number is $r$, expand $(1-U/a)^{-h}$ in powers of $(U-T)/a$. The term is
$$
 \frac{(h)_r}{r!}\left(\frac{U-T}{a}\right)^r(1-T/a)^{-h-r}.
$$
The choices of the large sizes and the prefactor cost only a polynomial in $d$. At least one part gives a factor $e^{-\eta d}$ for some $\eta>0$ by (16), all the other large parts being in the same range. Bound the remaining coefficient by evaluating its positive series at a fixed $z$ just below $\min(1,x/(c\tau))$, interpreting division by zero as infinity. Then $T(z)<a$ with a uniform margin by (15), and the coefficient costs at most
$$
 z^{-d}(1-T(z)/a)^{-h-r}\le \exp((p+\eta/3)d+o(d)).
$$
If $c>0$ use $h=O(\sqrt d)$, and if $c=0$ use $h b=O(\sqrt d)$ and (15). Including the normalization in (5), group 3 contributes at most $e^{(p-\eta/2)d}$ for all large $d$. In the strict lower regime $c\tau<x$ group 1 is exponentially small too, by taking some $z>1$ with $T(z)<a$ by a fixed margin. Choose the disk in (15) to include these points before fixing $\delta$.

For positive degrees in that regime we need the stronger conclusion after division by $K_d$. If $\tau>0$, (12) gives $|\log K_d|=O(\log d)$ throughout, so the exponential bounds suffice. If $\tau=0$, choose a fixed $w>0$ so small that $wS(c)<a$. Then $w_d\le w$ eventually by Section 5.1. By (13) the corresponding sum divided by $K_d$ is bounded by $1/w$ times the constant-speed sum at tilt $a/w$, since the degree is $k-1$. Its threshold $x(a/w)$ exceeds $c$ by the choice of $w$. The preceding exponential bounds apply, on decreasing $\delta$ as needed.

## 5.4. One very large part

For group 2 write the large size as $d-l$. It occurs once. The remaining parts have total $l$ and all lie in $T$. Its contribution to $Z_d(a)$ at this $l$ is exactly
$$
 \frac{q_{d-l}}{q_d} F_{d-l} [z^l](1-T(z)/a)^{-h-1},
                 \qquad 0\le l<\delta d.                        \tag{17}
$$
The $l=0$ term is one. For fixed positive $l$,
$$
 \frac{q_{d-l}}{q_d}\sim
 (2/d)^{l/2}\,\frac{\Gamma((l+1)/2)}{\sqrt\pi},\qquad
 h q_1\sim\sqrt{\pi d/2}.
$$
The leading constant-speed term in the coefficient uses $l$ singleton parts, giving $(h+1)_l(q_1/a)^l/l!$. Any term with $s<l$ parts is $O_l(h^s b^l)$, negligible on the scale $(h b)^l$ since $h\to\infty$. The same errors tend to zero after restoring speed factors and dividing by $K_d$ by (13). By duplication, the limit of the leading constant-speed term in (17), including the ratio, is $z_a^l/\Gamma(1+l/2)$. Its degree is $l$. Its speed multiplier is $F_1^l m_l/M_d^l$, or after division by $K_d$,
$$
 F_1^{l-1}\frac{m_l}{M_d^{l-1}m_1}.
$$
This gives the claimed fixed-$l$ limits, including the special term $l=1$.

To justify summation it suffices by (13) to bound the constant-speed expression. From (14), or directly from its gamma factors,
$$
 \frac{q_{d-l}}{q_d}
 =\frac{2^l\Gamma((l+1)/2)}{\sqrt\pi}
   \frac{\Gamma((d+1)/2)}{\Gamma((d+1-l)/2)}
   \frac1{(N+d-l)_l}
 \le (C\sqrt{l/d})^l.                                           \tag{18}
$$
Here the middle ratio is at most $d^{l/2}$ by the recurrence and log convexity of gamma and $d-l\ge d/2$. Take $0<r\le r_0$ with $T(r)/a\le1/2$ for the constant-speed polynomial. By (15) the coefficient is at most $r^{-l}\exp(C'\sqrt d\,r)$. Taking $r=\min(l/\sqrt d,r_0)$ bounds (17) by $(C''/\sqrt l)^l$ for $l\le r_0\sqrt d$. Above it, the bound is $(C'''\sqrt\delta)^l$ since $\sqrt d<l/r_0$. The constants can be taken independent of decreasing $\delta$. This gives a summable bound even with a fixed small exponential weight in $l$. It also controls every degree moment since $k-1\le l$ in this group.

It follows that group 2 alone gives $D+o(1)$ for all degrees and $K_d(D_++o(1))$ for positive degrees, including the asserted lower distributions. Together with Section 5.3 this proves the strict lower case of Theorem 5.

# 6. Many small parts and a Gaussian law

Suppose $c\tau\ge x$. In particular $c,\tau>0$. Let $\rho$ be the positive root of $T(\rho)=a$, and let $Y_d$ have probabilities
$$
 \PP(Y_d=i)=q_iF_i\rho^i/a,\qquad 1\le i\le\delta d.
$$
Use the notation
$$
 P_d(z)=T(\rho z)/a,\qquad
 \mu_d=\E Y_d,\qquad \alpha_d=1/\mu_d,\qquad
 \sigma_d^2=\operatorname{Var}(Y_d)/\mu_d^3,\qquad k_0=\alpha_d d .
$$
By (15) the root converges to $x/(c\tau)$, and $P_d(z)$ converges on a disk of radius larger than one to $P(z)=S(xz)/a$. Its first two probabilities are positive. The limiting mean is
$$
 \mu=\frac{xS'(x)}{S(x)}=1+x^2(1+1/a).
$$
Taking the log derivative of a mean in this power series family gives the variance $x\,\dd\mu/\dd x$. Since $\dd\log a/\dd\log x=\mu$, the limits of $\alpha_d,\sigma_d^2$ are exactly $\alpha,\sigma^2$ of Section 2. Substitution at $a=1$ gives $\sigma_*^2$.

## 6.1. A renewal coefficient

Let $p_{d,k}$ be the probability that $k$ independent copies of $Y_d$ sum to $d$. Write $R_d(s)=\sum_k e^{s k}p_{d,k}$. For complex $s$ in a fixed neighbourhood of zero,
$$
 R_d(s)=[z^d]\frac1{1-e^sP_d(z)}
 =\frac{\zeta_d(s)^{-d}}{e^s\zeta_d(s)P'_d(\zeta_d(s))}
    +O((1+\eps)^{-d}),                                         \tag{19}
$$
where $e^sP_d(\zeta_d(s))=1$ and $\zeta_d(0)=1$. Indeed $1-P$ has no zero on $|z|\le1$ except the simple one at one, by positivity and the two consecutive step sizes. Choose a slightly larger circle still enclosing just that zero. Uniform analytic convergence and a small perturbation of $s$ give a single simple zero inside with the denominator bounded away from zero on the circle. Subtracting the pole or moving the integration contour proves (19). The prefactor is analytic and uniformly bounded near zero. Implicit differentiation gives
$$
 -\log\zeta_d(s)=\alpha_d s+\tfrac12\sigma_d^2 s^2+O(|s|^3),
$$
uniformly by analyticity on a fixed neighbourhood.

Consequently $\sum p_{d,k}=\alpha_d+o(1)$, and after normalization
$$
 X_d=(k-k_0)/\sqrt d\ \Longrightarrow\ \mathcal N(0,\sigma^2)
$$
with convergence of all fixed exponential moments. This follows by taking $s$ of order $1/\sqrt d$ in (19). In particular exponential moments of $|X_d|$ of any fixed order are uniformly bounded for large $d$. Taking small fixed real $s$ of either sign also gives exponentially small probabilities of $|k-k_0|\ge\eps' d$ for each fixed $\eps'>0$.

## 6.2. Restoring the outer weights

Put
$$
 W(k)=\frac{\Gamma(k+h)}{\Gamma(h)\Gamma(k+1)},\qquad
 \lambda_d=\log\frac{k_0+h}{k_0+1}.
$$
The contribution with all parts small is exactly
$$
 \frac{a\rho^{-d}}{h q_d}\sum_k p_{d,k} W(k).
$$
Its leading equivalent is the positive number
$$
 \boxed{\displaystyle
 A_d(N)=\frac{a\alpha_d}{h q_d}\rho^{-d}W(k_0)
         \exp\big(\tfrac12\sigma_d^2 d\,\lambda_d^2\big).}       \tag{20}
$$
To prove this, $W(k+1)/W(k)=(k+h)/(k+1)$ is decreasing and exceeds one. The continuous extension $W$ also increases by convexity of $\log\Gamma$. For bounded $X_d$,
$$
 \log(W(k)/W(k_0))=\sqrt d\,\lambda_d X_d+o(1),\qquad
 \sqrt d\,\lambda_d\longrightarrow 1/(c\alpha).
$$
Indeed on a fixed linear neighbourhood of $k_0$ the derivative of the log ratio of successive terms is $O(d^{-3/2})$, and rounding $k_0$ costs $O(d^{-1/2})$. Globally the ratio $W(k)/W(k_0)$ is at most $\exp(C(1+|X_d|))$ by monotonicity and the successive ratios on the upper side. The exponential moment bounds in Section 6.1 give (20) with relative error $o(1)$ and a normal law under the weighted probabilities,
$$
 \frac{J_d+1-k_0}{\sqrt d}
     \ \Longrightarrow\ \mathcal N\left(\frac{\sigma^2}{c\alpha},\sigma^2\right)
       \quad\text{within group 1}.                              \tag{21}
$$
This step uses exponential tilting of a normal density. It preserves moment convergence. Deviations by a fixed fraction of $d$ are still exponentially rare.

In particular $d^{-1}\log A_d\to\log(c\tau/x)$ by (14), (15) and $\log W(k_0)=O(\sqrt d\log d)$ from Stirling. Above threshold group 1 dominates exponentially, even when divided by $K_d$ for positive degrees. Equation (21) gives the centred assertion of Theorem 5. At equality it gives the pressure limit zero together with the other groups.

For use right at the transition take $\delta<\alpha/4$. When $N/\sqrt d\to c_0=x/\tau$, group 2 has only degrees below $\alpha d/2$. The high-degree part of the sum is $A_d(1+o(1))$ by (19)–(21) and the exponential error for group 3. The low-degree part is $D+o(1)$ or $K_d(D_++o(1))$ according to the sampling law. Indeed $A_d=e^{o(d)}$, so the exceptional lower tail from group 1 remains exponentially small. These relative estimates hold for *every* sequence with $N/\sqrt d\to c_0$, including sequences where one contribution is much larger than the other.

## 6.3. Why normal integrals occur twice

One can describe both laws at common speed with the same family of integer random variables. For $y>0$ take a normal of mean $y$ and variance one conditioned to be positive, denoted $H_y$. Given $H_y$, take a Poisson variable $D_y$ of mean $yH_y$. Completing the square gives
$$
 \E t^{D_y}=\frac{E(yt/\sqrt2)}{E(y/\sqrt2)},\qquad
 \E t^{1+D_y}=\frac{S(yt)}{S(y)} .
$$
Thus $D_{\sqrt2 z_a}$ is the lower limiting degree. The step in the upper renewal calculation has law $1+D_x$. The change of argument is essential.

There is also a variance interpretation independent of ball growth. Let $G$ be a common normal signal of variance $a/n$ and mean zero and let $Z_1,\ldots,Z_n$ be independent standard normals independent of $G$. Then
$$
 \lim_{n\to\infty}
 \frac{\operatorname{Var}(G\mid G+Z_i>0\text{ for all }i)}
      {\operatorname{Var}(G)}=\alpha(a).                       \tag{22}
$$
Indeed the conditional density is proportional to $\exp(n f(g))$ for $f(g)=\log\Phi(g)-g^2/(2a)$. With $r=\phi/\Phi$ one has $r'=-r(g+r)$ and $g+r>0$ by the integral of $(g-u)\phi(u)$ over $u<g$. Thus $f''\le-1/a$. The maximum is at $S(x)=a$ and $-a f''(x)=1/\alpha$. Substitution $g=x+v/\sqrt n$ and domination by $e^{-v^2/(2a)}$ prove the variance limit.

At $a=1$ a related saddle already appears in [6]. For uniform labelled graphs on even $n$ vertices subject to maximum degree at most $n/2-1$, the edge-count variance divided by its unrestricted counterpart tends to $(1-2x_*^2)/(1+2x_*^2)=2\alpha_*-1$, by [6, Theorem 2, authors' version, p. 3] at $T=0$. The unrestricted variance is $\binom n2/4$. The two limiting variance ratios thus differ. They are linked by the same saddle through the affine map $v\mapsto 2v-1$.

# 7. Locating the transition

We now specify the centres from Theorem 6 and prove their asymptotics. Keep $\delta$ as in Sections 5–6. Alternatively, in computing (20) one can stop the polynomial at $\lfloor\log^2 d\rfloor$ for all sufficiently large $d$. The geometric tail estimate in (15), also for derivatives, then makes the difference smaller than every inverse power of $d$ in the root and its first two step moments. The change in $\log A_d$ is $o(1)$.

## 7.1. The two centres

With $N=b\sqrt d$ consider (20) on a fixed small real neighbourhood of $c_0$. There
$$
 \frac1d\log A_d\ \longrightarrow\ \log(b\tau/x),\qquad
 \frac1d\,\partial_b\log A_d\ \longrightarrow\ \frac1b          \tag{23}
$$
locally uniformly. For the root term this follows by (15) and the simple-root argument, also in a complex neighbourhood of $c_0$ for derivative convergence. The other terms are negligible. More explicitly, $\alpha_d,\sigma_d^2$ and their $b$-derivatives are bounded by the same argument, with $\alpha_d$ bounded away from zero. In $\log q_d$ the derivative of $\log(N)_d$ is $O(\sqrt d\log d)$, by summing reciprocals. For $\log W(k_0)$, the contribution of varying $h$ is $O(\sqrt d\log d)$. The coefficient of $\partial_b k_0$ is $O(d^{-1/2})$. Both estimates follow from $\psi(v)=\log v+O(1/v)$, where $\psi$ is the log derivative of gamma. This last estimate follows also by bounding the derivative between the two adjacent unit differences of $\log\Gamma$ by convexity. Finally $\lambda_d$ and its derivative are $O(d^{-1/2})$. The undifferentiated estimates follow as in Section 6.

Define $N_d^*$ and $N_d^+$ by the respective equations
$$
 A_d(N_d^*)=D,\qquad A_d(N_d^+)=K_d D_+.                        \tag{24}
$$
The roots exist and are unique in this neighbourhood for all large $d$ by (23) and $|\log K_d|=O(\log d)$. Both have $b\to c_0$. Since $\partial_N\log A_d\sim\sqrt d/c_0$ along any such sequence, displacement by $s c_0/\sqrt d$ changes either log weight by $s+o(1)$ for fixed $s$. The two sums at the end of Section 6.2 give the asserted logistic probabilities, conditional laws and the limits at diverging offsets. For unbounded speeds $\log(D/(K_dD_+))=\log M_d+O(1)$. Another application of the derivative estimate proves the stated separation. If $0<\tau<1$, (12) gives $\log M_d\sim(-\log\tau)\log d$. For bounded speeds the separation in units of width tends to $\log(D/(D-1))$.

## 7.2. A common speed

Here $\tau=1$ and $F_i=1$. For $b$ near $x$ there is a locally uniform expansion on the disks used above,
$$
 T(z)=S(bz)+\frac{(bz)^2 S''(bz)}{2b\sqrt d}+O(d^{-1}).         \tag{25}
$$
For details first truncate at $\log^2 d$. Relative to the limiting coefficient of $S(bz)$ the factor $(N)_i/N^i$ expands as
$1+i(i-1)/(2b\sqrt d)+O((1+i)^4/d)$ by summing logarithms. The remaining gamma quotient gives $1+O((1+i)^2/d)$ by (14), starting with $q_0$ or $q_1$ and multiplying the factors $d/(d-r-1)$ at successive indices $r$. Polynomially weighted coefficient sums are bounded on fixed disks. The rest is negligible by (15). This proves (25), also for derivatives on smaller disks.

In particular $\alpha_d=\alpha+O(d^{-1/2})$ and
$$
 -d\log\rho=d\log(b/x)+\sqrt d\,\frac{x S''(x)}{2b S'(x)}+O(1).
$$
Writing $h=1+\sqrt d/b$ in (20), Stirling's formula gives
$$
\begin{aligned}
 \log W(k_0)
    &=\frac{\sqrt d}{b}\{\tfrac12\log d+\log(\alpha b)+1\}
       +O(\log d),\\
 \log q_d
    &= b\sqrt d\{\tfrac12\log d-\log b+1\}+O(\log d).
\end{aligned}
$$
For example, for $v$ proportional to $d$ and $w=O(\sqrt d)$ the error in $\log\Gamma(v+w)-\log\Gamma(v)-w\log v$ is bounded. The exponential correction in (20) contributes $O(1)$ to the logarithm. With $N=x\sqrt d+y$, $|y|=O(\log d)$, we obtain
$$
 \begin{aligned}
 \log A_d&=\frac{\sqrt d}{x}
 \left\{ y+\frac{1-x^2}{2}\log d+B(x)\right\}+O(\log^2 d),\\
 B(x)&=\frac{x S''(x)}{2 S'(x)}+\log(\alpha x)+1-x^2(1-\log x).
\end{aligned}
$$
Thus either centre in (24) equals
$$
 x\sqrt d-\frac{1-x^2}{2}\log d-B(x)+O(\log^2 d/\sqrt d).       \tag{26}
$$
For the actual mixing weights use (24), since the error in (26) can exceed one width. At $a=1$ we have $0<x_*<1$, so $N=x_*\sqrt d$ is eventually many widths above the centre. This proves Theorem 6 and completes Theorem 1.

# 8. Independent calculations

## 8.1. Integrating contacts directly

For a separate check on (5) we compute the time-contact intensities without (7) or (10). Write $C_j^{\rm tot}$ for the mass of $C_j$, and set
$$
 k=j+1,\quad D'=d-j+1,\quad s_r=2\pi^{r/2}/\Gamma(r/2),\quad
 g_{d,j}=\prod_{r=1}^j s_{d-j+r}/s_r .
$$
For $j\ge1$ take independent uniform directions $u_1,\ldots,u_k$ on the unit sphere in $\R^j$, and let $c_i$ be the absolute determinant omitting column $i$. For a list $\ell_i\ge0$ of integers with sum $d-j$, put $e_i=1$ for $i=1$ and zero otherwise, and $p_i=\ell_i+e_i$. The formula tested is
$$
\begin{aligned}
 C_j^{\rm tot}
 &=\frac{g_{d,j}s_j^k\Gamma(k+d/N)}{2^j j! N}
   \sum_{|\ell|=d-j}\binom{d-j}{\ell}
   \left(\E\prod_i c_i^{p_i}\right)\\
 &\hspace{2cm}{}\times\prod_i\frac{(d-1-\ell_i)!(N)_{1+\ell_i}\,
       m_{d-1-\ell_i+e_i}}{\kappa_d\,d!\,m_d},\\
 \E\prod_i c_i^{p_i}
 &=\prod_{r=2}^j\frac{\Gamma((D'+r)/2)}{\Gamma(r/2)}
   \prod_{i=1}^k
    \frac{\Gamma((p_i+1)/2)\Gamma(j/2)}
         {\sqrt\pi\,\Gamma((j+D'-p_i)/2)}.
\end{aligned}\tag{27}
$$

Here are details of the geometric integral. At contact the arrival time is the minimum over points $z$ of the maximum of $h_i+|z-y_i|/L_i$. For a minimal support of size $k\ge2$ the radii are positive. The gradients must have zero in their convex hull, since a separating direction would decrease all the active functions. Conversely this condition proves optimality by convexity. It puts the contact in the affine $j$-plane of the centres. Almost surely these centres are affinely independent. Minimality requires strictly positive barycentric weights, since a zero would certify optimality for a proper subset. Conversely strict positivity suffices by independence in the affine plane. Thus with $y_i=z+r_i u_i$ we require zero in the relative interior of the direction simplex. Independent sign changes of the columns put the kernel vector in the desired pair of orthants with probability $2^{-j}$, leaving the absolute minors unchanged.

For the affine change of variables in the centre integral one uses the factor $g_{d,j}\Delta^{d-j}$ with $\Delta$ the absolute determinant of the $j$ differences from one vertex in the plane. This is the affine Blaschke-Petkantschin factor with normalized plane directions. To see the normalization, keep one vertex as anchor and apply Gram-Schmidt to the $j$ successive difference columns. The projections on earlier directions use ordinary Lebesgue coordinates. The positive perpendicular lengths $v_r$ contribute $s_{d-r+1}v_r^{d-r}\dd v_r$ with uniform directions in the orthogonal complement. Compare the same calculation in dimension $j$, then average the plane by rotations. The factor is the ratio of the sphere areas times $(\prod v_r)^{d-j}$, as claimed. Splitting the anchor into its plane and perpendicular coordinates gives ordinary translation measure.

For fixed sites and plane, change the $k$ birth times to the $j$ coordinates of $z$ in the plane and time $t$, via $h_i=t-r_i/L_i$. On the positive support region this is one-to-one by the contact characterization and uniqueness. The absolute Jacobian is $(\sum_i c_iL_i)/\prod_i L_i$, by expanding the rows $(u_i/L_i,1)$. Also $\Delta=(\prod r_i)\sum_i c_i/r_i$, with common cofactor signs in both expansions. Translation of $z$ in space yields the unit-volume factor. Integrate the sites in plane polar coordinates, use symmetry to distinguish the summand $c_1 L_1$, and expand $\Delta^{d-j}$ by the multinomial formula. Radius $r_i$ then has power $d-1-\ell_i$. Substitution $r_i=L_i v_i$ cancels the Jacobian denominator and the beta integrals in Section 4 give the factors in (27). The remaining time integral is
$$
 \int_0^\infty u^{-kN-d-1}e^{-u^{-N}}\dd u=\Gamma(k+d/N)/N.
$$
The exponential is the probability of exposure at the contact point. Distinguishing a column multiplies the unordered factor $1/k!$ by $k$.

For the angular moment multiply the directions by independent chi radii of dimension $j$. The resulting Gaussian matrix has a cofactor vector whose length is the row volume by Cauchy-Binet. By orthogonal invariance its absolute direction has the law of the absolute coordinates of a uniform point on the unit sphere in $\R^k$, independently of the length. The latter length is a product of independent chi variables of dimensions $k,k-1,\ldots,2$ by successive orthogonal projection of the Gaussian rows. Each column radius entered to power $D'-p_i$. Divide out their moments using $\E\chi_r^v=2^{v/2}\Gamma((r+v)/2)/\Gamma(r/2)$. The uniform direction moment is the product of the corresponding one-dimensional absolute normal moments divided by $\E\chi_k^{D'}$, cancelling the length factor for $k$. This proves the second line of (27).

## 8.2. Exact checks

For $d=1,\ldots,12$, $N\in\{1,7/3,8\}$ and speeds uniform on one of $\{1\}$, $\{1,2\}$, $\{1,3,8\}$, the two formulas agree on all 702 positive-index comparisons
$$
 C_j^{\rm tot}/C_0^{\rm tot}=(B_{j-1}+B_j)/B_0,\qquad B_d=0 .
$$
The program removes the common factor $\Gamma(1+d/N)$ and uses rational arithmetic with formal powers of $\sqrt\pi$ and $\sqrt2$. One calculation expands (5) with a common scale per part size so that no $d$th root is needed. The other convolves the angular and radial terms in (27). Further tests recover speed moments from the ratios and enumerate the compositions in (13) in even dimensions through ten.

Table 3 gives the finite example from Figure 1. At these even dimensions the coefficients are rational. To evaluate the mean, one method marks the number of parts in the following positive recurrence, obtained by differentiating $P=(1-U)^{-h}$ in $z$,
$$
 P_0=1,\qquad P_n=\sum_{i=1}^n (1+(h-1)i/n)q_i P_{n-i},
 \qquad P_n=[z^n]P.
$$
For common speed all $F_i=1$. A separate method constructs $Q=(1-U)^{-1}$ by convolution, raises it to the integer $h$ by squaring and uses
$\E J_d=h[z^d]Q^{h+1}/[z^d]Q^h-h-1$.
The two arithmetic scales are $2^{235}$ and $10^{78}$, each with outward rounding at every step.

Two rational enclosures give the same 100-place truncations of $x_*,\alpha_*,\sigma_*^2$. One bounds the positive series for $S$ by parity and a geometric remainder. The other brackets $\alpha_*$ by the defining normal integral, using alternating sums. The lower total and mean are checked both by summing the positive series with its derivative and by the exponential and error function expression. The computations use independent arctangent identities for $\pi$. The auxiliary outputs include $2\alpha_*-1$, $2\alpha_*\sqrt{1-\alpha_*}$ and $e^{-x_*^2}/(\sqrt{2\pi}x_*)$.

\newpage

| $d$ | $\E J_d$ | $d$ | $\E J_d$ |
|---:|---:|---:|---:|
| 64 | 40.8441281881937379 | 472 | 2.2457987216114864 |
| 256 | 166.1450997497012662 | 512 | 2.1398773972450367 |
| 448 | 253.2215440335666772 | 1024 | 1.9689565800786866 |
| 456 | 57.9194239264695596 | | |

Table: Mean interval degree for a common speed at $N=8$, $a=1$, including components. Each number is truncated to 16 decimal places certified by both recurrences in Section 8.2.

From the extracted directory change to `verify`. With ordinary Python 3.9 or later run

```
python3 geometry.py
python3 check.py
python3 independent.py
python3 low.py
python3 finite.py
python3 powers.py
python3 stress.py
```

The scripts use only the standard library. The replay runs the commands serially on Apple silicon, with measured times in the included logs. Expect 702 comparisons, the decimal prefixes above and the rows of Table 3. The stress program checks agreement and rejects altered inputs, altered numerical claims and optimization that disables assertions. These are checks of consequences. They do not certify the proofs or establish convergence.

# 9. Scope

The order of limits is important. We take a large spatial observation at fixed dimension and then increase the dimension. The results give no guarantee for a fixed volume in a very high dimension. The potential physical use is a test of an explicit growth model. The transformed uncovered fraction specifies $N$ in (1). Measured counts can then be tested against (5), including the inequalities and recovered moments in Section 4. Site correlations, accelerating fronts, rounding, finite windows and suppression of hidden seeds can all affect this test. The pairing counterexample limits what time-independent sampling alone can identify. No empirical law for a particular material or claim of a new elementary constant is made. The mathematical proofs have not been formalized.

# Acknowledgement and disclosure

Text and code were produced with substantial help from AI systems. The author directed the work.

\newpage

# References

[1] C. Bhattacharjee, I. Molchanov and R. Turin. *Central limit theorem for a birth-growth model with Poisson arrivals and random growth speed*. [arXiv:2107.06792v4](https://arxiv.org/abs/2107.06792v4).

[2] D. Hug, G. Last and W. Weil. *Boolean models*. [arXiv:2308.05861v1](https://arxiv.org/abs/2308.05861v1).

[3] O. Bobrowski and P. Skraba. *Homological percolation and the Euler characteristic*. [arXiv:1910.10146v1](https://arxiv.org/abs/1910.10146v1).

[4] B. Stufler. *Gibbs partitions: a comprehensive phase diagram*. [arXiv:2204.06982v2](https://arxiv.org/abs/2204.06982v2).

[5] C. Banderier, M. Kuba, S. Wagner and M. Wallner. *Composition schemes: q-enumerations and phase transitions in Gibbs models*. [arXiv:2311.17226v2](https://arxiv.org/abs/2311.17226v2).

[6] B. D. McKay, I. M. Wanless and N. C. Wormald. *Asymptotic enumeration of graphs with a given upper bound on the maximum degree*. Combinatorics, Probability and Computing **11**, 373–392 (2002). [doi:10.1017/S0963548302005229](https://doi.org/10.1017/S0963548302005229). [Authors' version](https://users.cecs.anu.edu.au/~bdm/papers/deghalfn_final.pdf).

[7] C. C. Heyde. *On a property of the lognormal distribution*. Journal of the Royal Statistical Society, Series B **25**, 392–393 (1963). [doi:10.1111/j.2517-6161.1963.tb00521.x](https://doi.org/10.1111/j.2517-6161.1963.tb00521.x).

[8] G. D. Lin. *Recent developments on the moment problem*. Journal of Statistical Distributions and Applications **4**, article 5 (2017). [doi:10.1186/s40488-017-0059-2](https://doi.org/10.1186/s40488-017-0059-2).

[9] H. Edelsbrunner, A. Nikitenko, K. Ölsböck and P. Synak. *Radius functions on Poisson–Delaunay mosaics and related complexes experimentally*. In *Topological Data Analysis*, Springer (2020). [doi:10.1007/978-3-030-43408-3_8](https://doi.org/10.1007/978-3-030-43408-3_8). [Authors' version](https://pub.ista.ac.at/~edels/Papers/2020-04-PoissonExperimentalSurvey.pdf).
