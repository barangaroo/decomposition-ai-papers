# Abstract {-}

A set of vertices of a graph dominates if every vertex is in the set or has a neighbour in it. Let $d_j$ be the number of dominating sets of size $j$. We prove that for every finite forest the sequence $d_0,d_1,\ldots,d_n$ is unimodal. More precisely, from the domination number onward the counts increase strictly to a maximum attained at one index or at two consecutive indices, and then decrease strictly. This proves the case of trees, of arbitrary order and domination gap, of a conjecture of Alikhani and Peng for all graphs, which is reported to fail for some graphs with cycles; Schaller writes that the tree case remains open "to our knowledge" [Sch26, introduction]. The proof tilts the counts so that a possible dip sits at the mean of a random dominating set, writes the size of that set as a mixture of shifted binomial laws, and bounds the variance of the mixture by an induction over rooted trees. A weighted combination of the two comparisons at the dip then contradicts these bounds. The tilt, the exponential estimate, the variance induction and the exclusion for orders 25 to 799 rest on finite rational certificates, each checked by two independent programs in exact arithmetic. Trees with at most 24 vertices are enumerated twice. No earlier enumeration is used. Preprint, not peer reviewed.

# Introduction and prior work {#sec-intro}

For a finite simple graph $G$ on $n$ vertices let $d_j(G)$ be the number of dominating sets with $j$ vertices, and let
$$
 D_G(x)=\sum_{j=0}^n d_j(G)\,x^j
$$
be the domination polynomial. Alikhani and Peng introduced it and conjectured that the domination polynomial of every graph is unimodal [AP09, Section 3]. Counterexamples among bipartite graphs with cycles have been reported [Anon26, title and abstract; Hei26, Sections 3 and 4]. Burcroff and O'Brien [BO21, abstract] proved unimodality for several families, among them spiders with at most 400 legs, and Omar [Om26, abstract] proved log-concavity for threshold graphs and sharpened what Omar calls the coefficient-ratio method of Beaton and Brown.

For trees the question stayed open. Beaton and Schoonhoven [BS24, abstract] showed that trees need not have log-concave domination polynomials, so log-concavity cannot be the route, and proved unimodality when the gap between the largest and smallest sizes of minimal dominating sets is less than three. Du, Heilman and Panova [DHP26, abstract] found infinite families of trees that are not log-concave and proved log-concavity for a large class of caterpillars. Hong [Hon26, README] reports a proof of unimodality for forests with gap at most four and reports that every tree with at most 26 vertices is log-concave, with exactly one exception among trees with 27 vertices. Schaller [Sch26, abstract and introduction] proved unimodality for gap at most eight and bounded the order of any counterexample in terms of its gap. Schaller writes that the question for all trees remains open "to our knowledge". Schaller's enumeration through order 28 also finds that the smallest tree with a domination polynomial that is not log-concave has order 27. Kim [Kim26, page 1] extended the gap result to nine and proved that a counterexample of gap $g$ has order at most $\min(g^2-g/2,63g^2/64)$; Imanov [Ima26] reports an enumeration of all trees with at most 39 vertices, all unimodal. A report prepared for Heilman [Hei26, Section 5] describes a proof for all trees above a computable order far beyond enumeration. Nikula-Gill's public notes [NG26, README] present a similar eventual result and a proof of unimodality for trees with at most six leaves. None of these covers all trees.

Our main result covers every tree and every forest.

**Theorem 1.** Let $G$ be a finite simple forest on $n$ vertices. On their positive support the coefficients $d_0(G),\ldots,d_n(G)$ increase strictly up to a maximum attained at one index or at two consecutive indices, and then decrease strictly. In particular $D_G$ is unimodal.

The two-peak allowance is needed: the star on six vertices has $D(x)=x(1+x)^5+x^5=x+5x^2+10x^3+10x^4+6x^5+x^6$. Either strict part may be empty. Isolated vertices contribute only a factor $x$ each, so the statement for forests reduces to forests without isolated vertices.

The method is adapted from the proof of Li, Vallier and Zhang [LVZ26, Sections 3 and 5] that independence polynomials of forests are unimodal, which in turn builds on Zhang and Li, as those authors explain. They write the size of a random independent set as a mixture of binomial laws and exclude a valley by a moment inequality. We carry this out for dominating sets. The marked recurrence for free choices, the quantitative estimates for domination, the variance induction and the parameters of the exclusion are developed here. Their theorem on independent sets does not imply ours. The possible dip is located with tools from the literature on trees: the deletion identity of Beaton [BS24, Lemma 3], the lower bound on critical members [BS24, Lemma 5; Sch26, Lemma 2.1], and the split of critical members by outside witnesses [Sch26, proof of Lemma 2.2], which Schaller attributes to Beaton and Brown [BB21].

We found no earlier proof of Theorem 1 for trees of every order (arXiv, OpenAlex with Semantic Scholar and Crossref, zbMATH Open, Zenodo, DataCite, GitHub repositories, issues and pull requests, and the web, searched on 29 and 30 December 2026; the search log is in the archive). This is not a claim of priority.

![The six-vertex star (left) has two equal adjacent peaks, the reason Theorem 1 allows them. Right: the coefficients of the domination polynomials of all 3,159 trees on 14 vertices, each divided by its largest coefficient and plotted against $j/n$ (grey), with the two extreme trees, the path and the star, marked. All data are exact counts computed by the script in the archive. The figure illustrates the shape asserted in Theorem 1; it proves nothing beyond order 14.](figures/figure1.pdf){width=100%}

: Known results on unimodality of domination polynomials, in the order discussed above. The gap $g$ is the difference between the largest and smallest sizes of inclusion-minimal dominating sets. "Reported" marks results stated by their authors whose proofs we did not check.

| Source | Graphs covered | Statement |
|---|---|---|
| Alikhani and Peng [AP09] | all graphs | introduce $D_G$; conjecture unimodality |
| [Anon26; Hei26, Sections 3–4] | some bipartite graphs with cycles | not unimodal (reported) |
| Burcroff and O'Brien [BO21] | spiders with at most 400 legs, other families | unimodal |
| Omar [Om26] | threshold graphs | log-concave |
| Beaton and Schoonhoven [BS24] | trees with $g<3$ | unimodal; trees need not be log-concave |
| Du, Heilman and Panova [DHP26] | a large class of caterpillars | log-concave; infinitely many trees are not |
| Hong [Hon26] | forests with $g\le4$ | unimodal (reported) |
| Schaller [Sch26] | trees with $g\le8$; trees of order $\le28$ | unimodal |
| Kim [Kim26] | trees with $g=9$; any counterexample | unimodal; $n\le\min(g^2-g/2,63g^2/64)$ |
| Imanov [Ima26] | trees of order $\le39$ | unimodal (reported) |
| Nikula-Gill [NG26] | trees with at most six leaves | unimodal (reported) |
| [Hei26, Section 5; NG26] | trees of sufficiently large order | unimodal (reported) |
| **This paper, Theorem 1** | **all finite forests** | **unimodal, strict except for one tie at the top** |

# Outline of the proof {#sec-outline}

Suppose there is a dip at size $k$. We reweight a dominating set of size $j$ by $x^j$ so that the expected size is exactly $k$. Some of the vertex choices can be left free. Conditional on a pair of counts $H,M$, the size has distribution $H+\operatorname{Bin}(M,q)$ with $q=x/(1+x)$. At a dip, suitable weighted differences between three adjacent binomial probabilities have nonpositive averages.

To contradict these signs, we need to know how many choices are free and how far the conditional means can move. Two estimates do the work. Small $M$ is exponentially unlikely. The variance of the conditional means is controlled by the average variance of the free choices, with a factor below one in the most sensitive range of $q$. In this range we also control the variance of $M$. We use an induction with quadratic forms to get the required constants. An explicit inequality for each binomial distribution then excludes the dip after averaging.

Table 2 shows which statement feeds which. Numbering of displayed equations is continuous across the paper. Program and data file names refer to the folder `verify/` of the archive. Sections 3 to 7 work with a single tree; Section 8 assembles them for forests.

: How the propositions combine. "Two programs" means two independent implementations in exact arithmetic, run on every case; the counts are from the run recorded in the archive.

| Statement | Content | Used for | Checked by |
|---|---|---|---|
| Proposition 1 (Section \ref{sec-tilt}) | a dip lies at the mean for some activity $1/3<x<3$ | all orders | proof; two programs for the tilt certificate |
| Proposition 2 (Section \ref{sec-tilt}) | binomial mixture, $\mathbb E3^{-M}\le h^n$ | all orders | proof; two programs, 13,742 tests |
| Proposition 3 (Section \ref{sec-variance}) | $\operatorname{Var}(H+qM)\le\theta\sigma\mu$, $\operatorname{Var}M\le Dn$ | all orders | induction; two programs, 144 transitions |
| Proposition 4 (Section \ref{sec-large}) | no dip, $n\ge800$ | $n\ge800$ | proof; polynomial inequalities checked twice |
| Proposition 5 (Section \ref{sec-finite}) | no dip, $40\le n\le799$ | $40\le n\le799$ | 1,487 certificates, two programs |
| Proposition 6 (Section \ref{sec-small}) | no dip, $25\le n\le39$, a nonstar component | $25\le n\le39$ | 771 certificates, two programs |
| Proposition 7 (Section \ref{sec-small}) | strict log-concavity of every tree with $n\le24$ | $n\le24$ and stars | two enumerations of 63,242,256 trees |
| Theorem 1 (Section \ref{sec-proof}) | all finite forests | — | assembles the above |

# Tilting and free choices {#sec-tilt}

A set dominates if it meets every closed neighbourhood. Let $T$ be a tree with $n\ge2$ vertices, domination number $\gamma$ and $d_j$ dominating sets of size $j$. Give each set of size $j$ weight $x^j$, normalise and denote the random size by $K$.

**Proposition 1.** At $x=1/3$ we have $\mathbb E K\le(n+2\gamma)/3$. If the coefficients fail to be unimodal, some integer $k$ with $0<d_k<d_{k-1}$ and $d_k\le d_{k+1}$ is the mean at an activity $1/3<x<3$.

**Proposition 2.** For every $x\in[1/3,3]$, there is a mixture of shifted binomial laws
$$
 K \mid (H,M)\sim H+\operatorname{Bin}(M,x/(1+x)),\qquad
 0\le H,\quad 0\le M,\quad H+M\le n,
$$
with integer $H,M$ and $\mathbb E 3^{-M}\le h^n$. The construction below works with the following rational values of $h$ on the indicated closed intervals. Both estimates hold at a shared endpoint.

| $x$ | $h$ |
|---|---|
| $[1/3,1/2]$ | $33/40$ |
| $[1/2,7/10]$ | $4/5$ |
| $[7/10,22/25]$ | $39/50$ |
| $[22/25,6/5]$ | $153/200$ |
| $[6/5,9/5]$ | $19/25$ |
| $[9/5,23/10]$ | $39/50$ |
| $[23/10,3]$ | $4/5$ |

In particular $\mathbb E M \ge n\log(1/h)/\log 3$ by convexity. The mixture approach is motivated by the argument for independent sets in [LVZ26, Sections 3 and 5]. We prove these two propositions directly.

## Rooted forests

Use an ordered list of rooted trees. Configurations must dominate every nonroot. Class $b$ has all roots dominated and at least one selected, class $c$ has all roots dominated and none selected, class $e$ has some root undominated. Use lower-case letters for their total weights and write $p=b+c,\ r=p+e$. For the empty list $(b,c,e)=(0,1,0)$. Concatenation and forming a new tree by adding a parent to the entire list have the following rules.

$$
 (b,c,e)_{12}=(b_1p_2+c_1 b_2,\ c_1c_2,\ e_1r_2+p_1e_2),
 \qquad (b,c,e)_{\rm new}=(xr,b,c). \tag{1}
$$

For concatenation the first component splits according to whether the first list supplies a selection. The third splits according to whether the first list contains a failure. At a new parent, selection allows arbitrary root statuses of the children. Absence requires all child roots dominated and a selected child is then necessary and sufficient to dominate the parent.

## The low activity

Greedily build a dominating set on subtrees. A vertex is selected when some child is still undominated. Otherwise it is covered if there is a selected child and uncovered if there is none. Assign states $1,0,2$, respectively, to these three cases. A nonempty list uses the maximum of its states. Adding a parent to a list of state $t$ produces state $t-1$ modulo three. A single vertex has state 2. At the very end select the root if it remains uncovered.

Each selection caused by a child marks one uncovered child. The final root selection, if needed, marks the root. All marks have mutual distance at least three. Indeed, before the final step the nearest mark below a root of state $1,0,2$ is respectively at distance at least $1,2,3$ by induction. In different child trees old marks are at distance at least four. A newly marked uncovered child is at distance at least three from the marks in its own subtree and at least three from every other old mark. Thus the closed neighbourhoods of all marks are disjoint, requiring at least one vertex each. This proves the greedy size is $\gamma$.

At $x=1/3$ carry an additional triple $(d,f,g)$ of signed masses in classes $b,c,e$. Each configuration of size $j$ contributes its weight times $(N+2s)/3-j$, where $N$ is the current order and $s$ counts greedy selections before the final step. The one-vertex vector, up to multiplication by a positive constant, is
$$
 (3,0,9,-2,0,3).
$$
Extend the product rule in (1) by the Leibniz rule on these signed masses, since the scores add. At a new parent let $w=1+2[t=2]$. Multiplying every entry by nine for convenience gives
$$
 (3r,9b,9c,\ 3(d+f+g)+(w-3)r,\ 9d+3wb,\ 9f+3wc).
$$
To finish at a tree of state $t$ we need
$$
 3(d+f)+2[t=2](b+c)\ge0. \tag{2}
$$

Here is the finite certificate. For each state take the nonnegative span of the corresponding array in the "rays" field of `tilt.json` and the three vectors with zero mass and signed parts $(1,-1,0),(0,1,-1),(-1,0,4)$. There are $9,8,18$ generators. The checks are as follows.

* The single vertex and every tree obtained by adding a parent to one generator satisfy (2) and belong to their indicated cones.
* Concatenating any of these 36 tree vectors with any one of the 35 list generators gives a vector in the cone of the maximum state.

Every nonempty list is a tree followed by a possibly empty list. Bilinearity, linearity and induction therefore give (2) for every tree. This proves the mean bound. For the 1,296 inclusions `tilt.py` uses elimination on the indicated six-column systems over the rationals, checks all coefficients are nonnegative and checks each resulting equality. An index past the last generator denotes their sum. The independent `facets.py` enumerates all supporting hyperplanes through five independent generators, obtaining $25,13,55$ facets. The cones span six dimensions and admit a strictly positive functional, as checked there. Hence every facet is found this way. The two checks use different implementations of both rules.

## The window {#sec-window}

Let $X$ count members of a dominating $j$-set whose deletion destroys domination. Its uniform average on that level satisfies
$$
 (j-\overline X_j)d_j=(n-j+1)d_{j-1},
 \qquad 2\gamma-j\le\overline X_j\le 2(n-j).
$$
The identity counts deletions, as in [Sch26, Section 3]. The disjoint neighbourhoods above give at least $2\gamma-j$ singleton intersections, as in [Sch26, Lemma 2.1]. For the upper estimate we split critical members by whether they have a witness outside the set, as in [Sch26, proof of Lemma 2.2]. At most $n-j$ critical members can have such a witness, meaning a vertex whose closed neighbourhood meets the set just at that member. Any remaining critical member $v$ is isolated within the set. Exchange $v$ for one fixed neighbour. The new set dominates because only $v$ could lose domination. From the new set together with the now absent vertex $v$, recover its former replacement as the unique selected neighbour. This injection bounds the average number of remaining critical members by $n-j$.

After a strict drop followed eventually by a rise, choose the first nondrop. Positivity from $\gamma$ onward follows by closure under supersets. The comparisons at $k,k+1$ now give $3k>n+1+2\gamma$ and $4k\le3n-3$. At $x=3$ each vertex has selection probability at least $3/4$ by adjoining that vertex to sets omitting it. Continuity and the first part give Proposition 1.

## Marking free choices {#sec-marking}

Root at a vertex adjacent to a leaf and separate the direct leaf children at each vertex. Use lists consisting only of trees whose root has children, and in every list put trees having a direct leaf child last. Within each of the two groups any order works. Concatenate from the right, prepending one tree at a time. Introduce $y$ and abbreviate $w=(1+x)y$. Keep five polynomials $B,C,E,P,R$ specialising at $y=1$ to $b,c,e,p,r$. At the empty list take $(0,1,0,1,1)$. Concatenate by
$$
 (B,C,E,P,R)_{12}=(B_1P_2+C_1B_2,\ C_1C_2,\ E_1R_2+P_1E_2,\ P_1P_2,\ R_1R_2). \tag{3}
$$
A parent with no direct leaf child, above a nonempty list, gives
$$
 (B',C',E',P',R')=(xR,B,C,\ wB+x(C+E),\ w(B+C)+xE). \tag{4}
$$
For a parent with $\ell\ge1$ direct leaf children above a possibly empty list, use
$$
 B'=xw^\ell R,\qquad C'=x^\ell P,\qquad E'=0,\qquad P'=R'=B'+C'. \tag{5}
$$
Indeed a selected parent frees all direct leaves and an absent parent requires all of them. At $y=1$ the rules reduce to (1). At all $y$ the identity $R=P+(w-x)E$ holds by (3)–(5). All five polynomials are sums of monomials $x^H w^M$ with nonnegative integer multiplicities and $H+M\le N$. Sampling a monomial of the final $P$ in proportion to its value at $y=1$, including multiplicity, gives the asserted mixture by expanding $(1+x)^M$. In particular the probability generating function of $M$ is $P(x,y)/P(x,1)$.

## The exponential estimate

For one interval in `laplace.json` write $l$ for its left endpoint, $q_0=l/(1+l)$ and $q=x/(1+x)$. In a vector of length eight use $(b,c,e)$ followed by $(B,C,E,P,R)$ evaluated at $y=1/3$ and divided by $h^N$. We may replace a vector by a nonnegative proxy if the marked coordinates increase weakly and the three functionals
$$
 b+q_0(c+e),\quad b+c+q_0 e,\quad b+c+e \tag{6}
$$
decrease weakly. Their nonnegative span consists of coefficient triples $(i,j,k)$ with $i\ge j\ge k\ge q_0 i$. All marked operations are monotone. For the ordinary side, fixing the other list with weights $(b,c,e)$ in a concatenation pulls the functional back to
$$
 (ip+ke,\ ib+jc+ke,\ kr).
$$
Adding a parent pulls it back to $(xi+j,xi+k,xi)$ in (4), or $(x(1+x)^\ell i+x^\ell j,x(1+x)^\ell i+x^\ell j,x(1+x)^\ell i)$ in (5). All three triples obey the same inequalities. Thus replacing either input by a proxy is valid. At the final parent in (5) the desired unmarked total $b'+c'$ has this same pullback property by using $i=j=1$. We test $P'\le b'+c'$ directly on that output before replacing it.

For each subinterval, use the cone generated by the corresponding nonnegative rays in the data. Test every ordered concatenation of two rays, every ordinary parent on a ray and every one-leaf parent on a ray or the empty list. Each output has a proxy in the cone. The final inequality is checked as well for every one-leaf parent. For the parent operations only the two endpoints need testing. After dividing (5) for $\ell=1$ by $x$, each output is affine in $x$ throughout the subinterval, and the order (6) is fixed. Convex interpolation gives the result.

For the other leaf multiplicities divide (5) by $(1+x)^\ell$. The first two ordinary coordinates become $xr,q^\ell p$. The first two scaled marked coordinates are $x(1/(3h))^\ell R/h$ and $(q/h)^\ell P/h$. Increasing $\ell$ by one reduces each marked coordinate to at most $\rho=\max(1/3,q)/h$ times its previous value. Each functional in (6) and the terminal total retain at least the fraction
$$
 \frac{x+q^2}{x+q}=\frac{1+q-q^2}{2-q}=:f(q)
$$
of their previous value, since $p\le r$. This fraction is at least $\rho$ on every interval. The functions $f(q)$ and $q/f(q)$ are increasing on $[1/4,3/4]$ by differentiation, so two rational endpoint tests suffice. Hence the same proxies scaled by $\rho$ work at successive multiplicities. Induction proves Proposition 2.

For reproducibility `laplace.py` uses a list of generator indices and nonnegative weights for each of the 13,742 tests. It divides the output by its unmarked total $r$ and checks the inequalities strictly against the weighted sum of rays, dividing the stored rays by $10^7$ and weights by $10^8$. `laplace_second.py` discards those weights, generates fresh ones by nonnegative least squares, rounds them and asserts every estimate over the rationals.

# Two variance estimates {#sec-variance}

We use the random variables of the marking construction in Section \ref{sec-marking}. Write $q=x/(1+x)$, $a=1-q$, $\sigma=qa$, $\mu=\mathbb E M$. Conditional on $H,M$ we have $K=H+\operatorname{Bin}(M,q)$. All variables here are taken at the chosen activity.

**Proposition 3.** For every tree of order $n\ge2$, rooted and ordered as in that construction,
$$
 \operatorname{Var}(H+qM)\le\theta\sigma\mu,
 \qquad \operatorname{Var}M\le D n
$$
on the closed intervals below. A blank cell imposes no condition. Use either adjacent row at an endpoint. Every decimal is exact.

| $q$ | $\theta$ | $D$ |
|---|---:|---:|
| .250 to .280 | 1.750 | |
| .280 to .300 | 1.550 | |
| .300 to .330 | 1.230 | |
| .330 to .375 | 1.140 | |
| .375 to .400 | .960 | 1 |
| .400 to .440 | .940 | .820 |
| .440 to .470 | .840 | .620 |
| .470 to .490 | .785 | .540 |
| .490 to .510 | .785 | .520 |
| .510 to .530 | .785 | .520 |
| .530 to .560 | .860 | .600 |
| .560 to .600 | .940 | .780 |
| .600 to .625 | .960 | 1 |
| .625 to .680 | 1.140 | |
| .680 to .750 | 1.180 | |

The first estimate is equivalent to $\operatorname{Var}K\le(1+\theta)\sigma\mu$ by conditional variance. We give a finite rational certificate for both estimates. The two checkers use different recurrences for the second moments.

## Coordinates {#sec-coords}

Divide all five unmarked masses of a list by its total $r$. We write
$$
 (b,c,e,p,r)=((1-u)v,uv,1-v,v,1),\qquad u=c/p,\quad v=p/r.
$$
In a product of lists $u$ and $v$ each multiply. The empty list has $(u,v)=(1,1)$. Call a tree whose root has a direct leaf child a support tree. No singleton vertex occurs as a tree in these lists. Every nonempty list has positive $b,c,p,r$. For a single tree, $b\ge q$ by (4) or (5) of the construction. Hence $u\le a$ and $u/v=u(1-u)/b\le\kappa(q)$, where
$$
 \kappa(q)=\begin{cases}1/(4q)&q\le1/2,\\1-q&q\ge1/2.\end{cases}
$$
For the second branch use $u\le a\le1/2$. Both bounds hold for a nonempty product since $\kappa\le1$. For a support tree with $\ell$ direct leaves set $\rho=a q^{\ell-1}$. Its new $u$ is $\rho v/(1+\rho v)$ in terms of the input $v$. Thus a nonempty list of support trees has $v=1,\ u\le a/(1+a)$.

Take a mode $i\in\{1,0\}$, put $d=1-i$, and compute means $m_s$ and variances for a score $Y$ on each of $B,C,E,P,R$. These are the marked polynomials in the construction. Use the same monomial sampling and binomial expansion separately on each of them. For a list with $N$ vertices the score and budget are
$$
\begin{array}{c|cc}
i&Y&\text{budget in state }s\\\hline
1&K&(1+\theta)\sigma\mathbb E_s M\\
0&a M&D a^2 N .
\end{array}
$$
Let $h_s$ be the normalized mass times the budget less the variance, zero for an absent state. Signals are
$$
 X=m_B-m_C,\qquad W=m_E+d-m_P,\qquad
 J=(1-u)m_B+u m_C-m_P .
$$
Set $W=0$ if $e=0$. All signals vanish on the empty list. Always $J=0$ in mode 1 by the unmarked polynomial identity $P(x,1)=B(x,1)+C(x,1)$. For lists consisting of support trees the identity holds at all markers, so $J=0$ in both modes.

The marked identity $R=P+((1+x)y-x)E$ gives
$$
 m_R=m_P+(1-v)W,\qquad
 h_R=h_P+h_E+(1-v)\beta-v(1-v)W^2,\quad
 \beta=\begin{cases}(1+\theta)q&i=1,\\ q&i=0.\end{cases} \tag{7}
$$
Indeed the signed factor of mass 1 is constant in $x$ at $y=1$, and has signed mean $1/a$ for its mark exponent. For $a M$ it contributes mean 1 and second moment $a$, so its signed variance is $-q$. These are identities of derivatives, independent of positivity of the factor.

## Induction in five directions

Use four quadratic polynomials $\Phi_s(u,v;1,X,W,J)$ for $s=B,C,E,P$. The inductive assertion on nonempty lists is
$$
 \lambda\cdot(h-\Phi)\ge0
 \quad\text{for}\quad
 \lambda=(0,0,q,1),(0,0,1,1),(1,q(1+a),q,0),(1,1,q,0),(a,qa,q,q). \tag{8}
$$
For an empty input use the exact zero vector. The convex hull in (8) consists of $(B_0,C_0,E_0,P_0)$ with
$$
 B_0+P_0=1,\quad 0\le P_0\le1,\quad q\le E_0\le q+aP_0,\quad
 q+a\max(P_0,E_0)\le z=C_0+P_0\le1 .
$$
Indeed $(P_0,E_0)$ lies in the triangle with vertices $(0,q),(1,q),(1,1)$, cut along $P_0=E_0$ from $(q,q)$ to $(1,1)$. The lower graph of $z$ is affine on each piece. At $(1,q),(1,1)$ there is no height, and on the upper graph $(q,q)$ gives no additional vertex.

The step takes a possibly empty list of children, adds one parent and then prepends this tree to a possibly empty list on the right. An ordinary parent ($\ell=0$) requires nonempty input. When $\ell>0$, the right list consists entirely of support trees because these come last. This accounts for the six triples (ordinary or support, left present, right present) in the checker. In each step work at the true unmarked masses and signals. Slacks enter affinely, as shown below. Their linear coefficients must pull every direction back to a nonnegative multiple of a direction in the hull.

* At an ordinary parent the pulled coefficients are proportional to
  $(aC_0+P_0,aE_0+qP_0,q,qB_0)$. Normalize by $q+a z$. Then $P'_0\le E'_0=q/(q+az)$ and $z'=(q+aE_0)/(q+az)$. We have $q\le E'_0$, $E'_0\le q+aP'_0$ because $z+B_0\ge1$, and $0\le1-z'\le a(1-E'_0)$ since $z\ge E_0\ge qz$.
* At a support parent they are proportional to $(0,0,1,1+\rho z)$. Normalization gives $P'_0=z'=1,\ E'_0\ge1/(1+a)\ge q$. This also holds for the final test on $h_P$ alone.
* At a concatenation let $b,c,e,v$ be the normalized masses on the opposite side. The pullbacks to the left and right, respectively, are proportional to
$$
 (v B_0,bB_0+cC_0,E_0,e E_0+vP_0),\qquad
 (c B_0,cC_0,E_0,e E_0+b B_0+vP_0).
$$
  Normalize each by $L=v+eE_0\le1$. Now $1-z'=c(1-z)/L$, $1-E'_0=v(1-E_0)/L$, and $1-P'_0$ is $v(1-P_0)/L$ or $c(1-P_0)/L$. The conditions follow from $c\le v$ and $E'_0\ge E_0$.

Thus, in the composed step, replacing both incoming slack vectors by their potentials gives a lower bound in each tested direction. It is essential to propagate the $E$ **coordinate of the potential** even at $e=0$. Dropping this coordinate would change the pullback to the right.

## Exact step and coefficients

Here are full instructions to form the polynomials tested. Centre input scores separately at their $P$ means, so their relative means are $J+uX,J-(1-u)X,W-d,0$ for $B,C,E,P$. Subtracting a common constant has no effect on any output variance or signal, since every product uses the same input lists once. Use triples
$$
 (p,s,t)=(\text{mass},\ p\,m,\ h-pm^2).
$$
For each incoming state take $h=\Phi_s$ on nonempty lists. For a missing $E$ the triple is $(0,0,\Phi_E)$. Add triples componentwise. Multiply by the rule
$$
 (p,s,t)(p',s',t')=(pp',sp'+ps',tp'+pt'-2ss').
$$
This follows by addition of budgets and expansion of the square of a sum of scores. It proves the affine dependence used in (8). Recover $R$ by adding $P$ to the product of $E$ with $(1,d,\beta-d^2)$, as in (7). For the empty list take the ordinary unit triple $(1,0,0)$ for $C,P,R$ and zero for $B,E$.

Let $[p,m,h]$ denote the triple $(p,pm,p(h-m^2))$, and set $f=dDa^2$ in mode 0 (zero in mode 1), $g=i\theta\sigma$ in mode 1 (zero in mode 0). Write $s=[q,i,f], o=[a,0,f], t=[1,iq+da,f+g]$. For an ordinary parent use
$$
 B'=sR,\quad C'=o B,\quad E'=o C,\quad P'=tB+s(C+E).
$$
This is (4) multiplied by $a$. The extra free choice has variance $\sigma$ in mode 1, accounting for $g$. For a support parent use
$$
 B'=[1,i+\ell(iq+da),(\ell+1)f+\ell g]R,\qquad
 C'=[\rho,\ell i,(\ell+1)f]P,\qquad E'=0,\qquad P'=B'+C'.
$$
This divides (5) by $x(1+x)^\ell$. Use (3) for prepending to the right list if present, using $R$ of that right list. Compute the output signals from the resulting means. For a triple $(p,s,t)$ the output slack is $(t+s^2/p)/H$ where $H$ is total output mass, or $t/H$ at mass zero. Subtract the corresponding output potential. Test the five combinations in (8). For support parents with empty right list also test the output $P$ slack directly, without subtracting a potential. This final test suffices at the root because it is adjacent to a leaf.

For clarity, `variance/potentials.json` has one row per mode and interval, in the order
$$
 (i,1000q_0,1000q_1,1000\,\text{price},L,\text{cut},\text{coefficients}).
$$
Here price is $\theta$ for mode 1 and $D$ for mode 0. Divide the last array by $10^8$ and use four consecutive blocks for $B,C,E,P$. The basis is as follows. Homogenize with a scalar $m$ in place of 1. Write $z=(m,X,W,J)$, omitting $J$ in mode 1. Take the upper triangular entries in row order of
$$
 \begin{pmatrix}
 1 & uv & v(1-v)&v\\
 & uv(1-u)&uv(1-v)&uv\\
 &&v(1-v)&uv(1-v)\\
 &&&v
 \end{pmatrix}.
$$
For each entry $(j,k)$ multiply it by $z_j z_k$ and by $T_{r-s}(6uv-1)T_s(2v-1)$, where $T_j$ is the first-kind Chebyshev polynomial. Order first by $r=0,\ldots,R$ then $s=0,\ldots,r$. In mode 0 take $R=1$. In mode 1 take $R=3$ on the first entry and 2 elsewhere. Append one term $uv(1-v)W^2$. Thus each block has 31 or 41 terms respectively.

## The induction step in detail {#sec-step}

This subsection derives the facts used above: the slacks enter affinely, the pulled coefficients lie in the hull, and the step therefore reduces to the forms checked in Section \ref{sec-nonneg}.

**The invariant on a cone.** The set of $\lambda\in\mathbb R^4$ with $\lambda\cdot(h-\Phi)\ge0$ is a convex cone. If (8) holds for the five listed vectors, it therefore holds for every $\lambda$ in the cone they generate. Normalize $\lambda=(B_0,C_0,E_0,P_0)$ by $B_0+P_0=1$ and write $z=C_0+P_0$. Over the triangle $0\le P_0\le1$, $q\le E_0\le q+aP_0$ the function $q+a\max(P_0,E_0)$ is convex and at most 1, since $q+a=1$. The region between its graph and the plane $z=1$ is a bounded convex polytope. Its vertices lie over the vertices of the triangle and over the end $(q,q)$ of the kink $P_0=E_0$. In coordinates $(P_0,E_0,z)$ they are $(1,q,1)$, $(1,1,1)$, $(0,q,q(1+a))$, $(0,q,1)$ and $(q,q,q(1+a))$. These are the five vectors in (8), in that order, so the description of the hull above is exact. In terms of the deficits $\delta_P=1-P_0$, $\delta_E=1-E_0$, $\delta_z=1-z$ the hull is
$$
 0\le\delta_P\le1,\qquad a\,\delta_P\le\delta_E\le a,\qquad 0\le\delta_z\le a\min(\delta_P,\delta_E).
$$

**Slacks enter affinely.** A triple is $(p,s,t)=(p,pm,h-pm^2)$, so the slack $h$ enters $t$ with coefficient one and does not enter $p$ or $s$. The product rule gives $t''=tp'+pt'-2ss'$. Thus the slack of each input enters the output $t$ linearly, multiplied by the mass of the factor it is paired with. The recovery of $R$ in (7) adds $h_P$ and $h_E$ with coefficient one each. The output slack is $(t+s^2/p)/H$, where $s$, $p$ and $H$ do not depend on any slack. Hence, at fixed true masses and signals, every output slack is an affine function of the input slacks with nonnegative coefficients. Write $\mu$ for the coefficient vector of one input in a tested output direction $\lambda'$, and $F(\Phi)$ for the output slacks computed with every input slack replaced by its potential. Then
$$
 \lambda'\cdot(h'-\Phi')=\sum_{\text{inputs}}\mu\cdot(h-\Phi)+\lambda'\cdot\bigl(F(\Phi)-\Phi'\bigr).
$$
The programs check that the last term is nonnegative. The induction hypothesis makes each term of the sum nonnegative once $\mu$ is a nonnegative multiple of a point of the hull. For an absent state $h=0$, and the step uses the triple $(0,0,\Phi_E)$, so the term $\mu_E(h_E-\Phi_E)$ is included in the sum like any other. This is why the $E$ coordinate of the potential must be propagated at $e=0$.

**Ordinary parent.** From $B'=sR$, $C'=oB$, $E'=oC$, $P'=tB+s(C+E)$, whose constant factors have masses $q,a,a,1,q$, the input slacks enter $h_{B'},h_{C'},h_{E'},h_{P'}$ as $q(h_P+h_E)$, $ah_B$, $ah_C$ and $h_B+q(h_C+h_E)$. In the direction $\lambda'=(B_0,C_0,E_0,P_0)$ the pulled vector is therefore
$$
 \mu=(aC_0+P_0,\ aE_0+qP_0,\ q(B_0+P_0),\ qB_0)=(aC_0+P_0,\ aE_0+qP_0,\ q,\ qB_0).
$$
Its first and last coordinates sum to $q+az$. After dividing by this, $P'_0=qB_0/(q+az)$, $E'_0=q/(q+az)$ and $z'=(q+aE_0)/(q+az)$. Now $E'_0\ge q$ because $z\le1$. Next $E'_0\le q+aP'_0$ is equivalent to $z+B_0\ge1$, which holds since $z+B_0=C_0+1$ and $C_0\ge0$. As $B_0\le1$ we have $P'_0\le E'_0$, and $q+aE'_0\le z'$ is equivalent to $E_0\ge qz$, true as $E_0\ge q$. Finally $z'\le1$ is equivalent to $E_0\le z$, true as $z\ge q+aE_0\ge E_0$ because $E_0\le1$.

**Support parent.** From $B'=[\cdot]R$ with mass factor 1, $C'=[\rho,\cdot]P$, $E'=0$ and $P'=B'+C'$, the input slacks enter as $h_P+h_E$, $\rho h_P$, $0$ and $(1+\rho)h_P+h_E$. The pulled vector is $(0,0,B_0+P_0,B_0+P_0+\rho(C_0+P_0))=(0,0,1,1+\rho z)$. After division, $P'_0=z'=1$ and $E'_0=1/(1+\rho z)$. Since $\rho z\le\rho\le a$ we get $E'_0\ge1/(1+a)\ge q$, because $q(1+a)=1-a^2\le1$. All hull conditions hold with $P'_0=1$. The direct terminal test on $h_P$ alone pulls back to the same vector with $z=1$.

**Concatenation.** Write $b,c,e,v$ for the normalized masses of the other list, so $b+c=v$ and $e=1-v$. From (3), the slacks of the left list enter $h_{B''},h_{C''},h_{E''},h_{P''}$ as $vh_B+bh_C$, $ch_C$, $h_E+eh_P$ and $vh_P$. Those of the right list enter as $ch_B+bh_P$, $ch_C$, $(e+v)h_E+eh_P$ and $vh_P$. The pulled vectors are
$$
 \mu_{\rm left}=(vB_0,\ bB_0+cC_0,\ E_0,\ eE_0+vP_0),\qquad
 \mu_{\rm right}=(cB_0,\ cC_0,\ E_0,\ eE_0+bB_0+vP_0).
$$
In both the first and last coordinates sum to $L=v+eE_0\in(0,1]$. After division, the left deficits are $(v\delta_P,\ v\delta_E,\ c\delta_z)/L$ and the right deficits are $(c\delta_P,\ v\delta_E,\ c\delta_z)/L$. Indeed, for example, $1-z'=(vB_0-bB_0-cC_0)/L=c(B_0-C_0)/L$ and $B_0-C_0=1-z$. Since $0\le c\le v$ and $E'_0=E_0/L\ge E_0\ge q$, every hull inequality passes from the input to the output.

**Clearing.** Apart from the slacks, the output slack is a rational function of the masses and a quadratic form in the homogenizing variable and the input signals. Its denominators are $H$, the masses of the mixed classes, and, after a join, the total mass of the joined list. The factors listed in Section \ref{sec-nonneg} contain all of them. They are positive on actual inputs. At an ordinary parent $H=q+av>0$, $G=q+a(1-u)v>0$, $I=G-jA\ge G-j=q>0$ and $Z=H-GV\ge H-G=auv>0$, using $A,V\le1$ and $u,v>0$ for a nonempty list. At a support parent $H=G=1+\rho v\ge1$ and $I\ge G-j=1$. Multiplying a test by a positive factor does not change its sign. The constraints $u\le a$ and $u/v\le\kappa(q)$ of Section \ref{sec-coords}, and the stated domain of the right input, describe all actual inputs. So nonnegativity of the cleared forms on the boxes, which the programs certify, gives the step.

## Verifying nonnegativity {#sec-nonneg}

For the right list use $A,V$ in place of $u,v$, both 1 when absent. Write $G$ for the mass of $P'$ of the new tree before prepending. For an ordinary parent
$$
 H=q+a v,\quad G=q+a(1-u)v,\quad j=a(1-u)v.
$$
For a support parent $H=G=1+\rho v,\ j=\rho v$. With a right list put $I=G-jA$ and $Z=H-GV$. Clear the ordinary tests by $G^2 H^{3+i} I Z$, omitting $I Z$ without a right list. Clear the support tests by $H^5 I$, omitting $I$ without a right list. These factors are positive on actual inputs. In particular $H-G=a u v>0$ at an ordinary step. All divisions to form the cleared tests are exact polynomial divisions in the two programs. Homogenize constants and mean offsets with $m$. What remains is a quadratic form in $m$ and the free signals of the two inputs.

For $q_0\le q\le q_1$, use $0\le v\le1,\ u=t v$ with $0\le t\le\kappa(q_0)$. When the cut flag is set, use this up to $v=(1-q_0)/\kappa(q_0)$, and above that threshold take $u\in[0,1-q_0]$ independently. The right input has the same domain in an ordinary step. In a support step it has $V=1,\ A\in[0,(1-q_0)/(2-q_0)]$ with $W$ and $J$ both zero. Empty lists use their fixed parameters. Artificial boundaries of the boxes are checked after clearing, so no division there is needed.

For $1\le\ell<L$ substitute $\rho=(1-q)q^{\ell-1}$. For the infinite tail put
$$
 z=L/\ell,\qquad \alpha=(1-q_1)q_1^{L-1},\qquad y=\rho/(\alpha z^2).
$$
Both variables are in $(0,1]$. Indeed $q_1\le(L-1)/L$ makes $(1-q)q^{L-1}$ increasing up to $q_1$, and $q_1(L+1)^2\le L^2$ makes $\ell^2 q^{\ell-1}$ nonincreasing from $L$. After multiplying by $z$, a term $\rho^j\ell^h$ becomes $\alpha^j L^h y^j z^{1+2j-h}$. The code checks $0\le h\le2$ and $1+2j-h\ge0$. Order the terms by increasing $j$, then decreasing $h$. The factors $y^j z^{1+2j-h}$ are nonincreasing. It suffices to test every prefix sum of the matrix coefficients with weights $\alpha^jL^h$, by summation by parts.

On each resulting box expand the matrix in a tensor product of Bernstein bases. These are nonnegative and sum to 1. Positive semidefiniteness of every coefficient matrix suffices. The programs can further subdivide a spatial box separately for each coefficient in the $q$ basis, since each such coefficient is itself a matrix polynomial in the spatial variables.

* `variance/residual.py` computes centred quadratic losses at each mixture, using the between-class variance and (7). `variance/check.cpp` changes basis by the coefficients of $(l+hX)^i(1+X)^{n-i}$ divided by $\binom{n}{j}$ at $X^j$ for the monomial of degree $i$ on $[l,h]$. It checks the symmetric matrices by fraction-free elimination. A zero pivot must have zero residual row.
* `variance/moments.py` starts from the raw triples above. `variance/second.cpp` shifts powers, uses repeated Pascal additions, and bisects by de Casteljau recursion. It checks zero rows and uses integer Schur complements with conservative rounding, falling back to rational elimination. An entrywise error of magnitude at most 1 in dimension $d$ costs at most $d$ times the identity in quadratic form by Cauchy–Schwarz. This justifies subtracting $d$ from each diagonal after truncation. The fast path scales entries to at most 57 bits and checks each new magnitude before retaining it. Its products fit in signed 128 bits.

Both use integer multiples of the symmetric matrices, with diagonal entries doubled when a mixed coefficient is placed in the two corresponding off-diagonal positions. They test 24 rows, each with six transitions. Together the induction (8) and the direct final tests give the two estimates.

# Excluding a valley at orders at least 800 {#sec-large}

We give the mixture argument in full. We adapt the specific weights and shifted second moment of [LVZ26, Sections 5.3.1–5.3.2 and Lemma 5.9]. They trace the underlying rational mixture certificates to Zhang and Li [LVZ26, Section 3.3]. We need different parameter ranges for domination. The estimates below use the order of the tree in addition to the mean number of free choices.

## Kernel and hypotheses

Take a mixture $K=H+\operatorname{Bin}(M,q)$ of the form in Proposition 2, with $\mathbb E K=k$ an integer. Write $a=1-q,\ v=qa,\ \mu=\mathbb E M$ and
$$
 j=k-H,\quad \delta=j-qM,\qquad
 \mathbb E\delta=0,\quad \mathbb E\delta^2\le\theta v\mu .
$$
The inequality follows from Proposition 3. Let $b_M(j)=\binom Mj q^j a^{M-j}$, zero outside $0\le j\le M$. At a valley $d_k\le d_{k-1},d_{k+1}$, both
$$
 \mathbb E L\le0,\quad \mathbb E R\le0,\qquad
 L=\frac{a}{q}b_M(j)-b_M(j-1),\quad
 R=\frac{q}{a}b_M(j)-b_M(j+1)                                      \tag{9}
$$
hold because the weights of the three levels include the factors $x^{k-1},x^k,x^{k+1}$ with $x=q/a$. Reflection $(q,k,H)\mapsto(1-q,n-k,n-H-M)$ preserves the hypotheses, interchanges $L,R$ and negates $\delta$.

Put $N=M+2,\ J=j+1,\ d=2J-N$. For $P\ge |Q|$,
$$
 q^2(P+Q)L+a^2(P-Q)R
 =b_N(J)\frac{P(N-d^2)-Qd(N-1)}{N(N-1)}.                         \tag{10}
$$
This follows by the ratios of neighbouring binomial coefficients. For $0\le j\le M$ the numerator also equals
$(P+Q)(M+1-2j)(j+1)+(P-Q)(2j+1-M)(M-j+1)$. At $j=-1,M+1$ the two expressions in (10) give $-(P-Q)a^N,-(P+Q)q^N$ respectively. Both vanish for other indices outside the support.

Use $r=2q-1$ and take $P=1,Q=-2r$, possible throughout $1/4\le q\le3/4$. Denote the resulting combination by $\kappa$. Each weight is between zero and one, so $\kappa\ge-1$. Put
$$
 u=\delta-r/2=J-qN+r/2,\quad z=\frac{u^2}{vN},\quad
 \gamma=1+\frac{r^2(N-1+1/N)}{1-r^2}.
$$
The numerator in (10) is $N+r^2(N-1)^2-4u^2=4vN(\gamma-z)$.

**Proposition 4.** Suppose $n\ge800$, $0\le H,M$, $H+M\le n$, and $\mathbb E 3^{-M}\le h^n$. Suppose the mean and offset bounds above hold, with $\operatorname{Var}M\le Dn$ where specified. The following rows exclude (9). At a shared endpoint take the row for which the stated hypotheses are used.

| $\lvert r\rvert$ | $\theta$ | $D$ | $h$ | $c$ | $b$ |
|---|---:|---:|---:|---:|---:|
| $[0,.06]$ | .785 | .54 | .765 | .22 | 1 |
| $[.06,.12]$ | .86 | .62 | .78 | .20 | 1.2 |
| $[.12,.25]$ | .96 | 1 | .80 | .18 | 1.5 |
| $[.25,.50]$ | 1.75 | | .825 | .15 | 1.8 |

All terminating decimals are exact. The first three rows are called central. These parameters follow on both sides of $q=1/2$ by using $x=q/(1-q)$ in Proposition 2 and the table of Proposition 3, weakening estimates where necessary.

## Proof of Proposition 4

For integers $s\ge1$ put $g(s)=\log(s!)-(s+1/2)\log s+s$. The difference $g(s)-g(s+1)$ equals
$\sum_{i\ge1}(2s+1)^{-2i}/(2i+1)$ by the log series, and is in $(0,1/(12s(s+1))]$ by a geometric sum. Hence $g(s)=C+\epsilon_s$ with $\epsilon_s$ decreasing, $0<\epsilon_s\le1/(12s)$ and $C\le1$. Write $A=e^{-C-1/2}$, so $1/A<4.5$. We will not need the value of $C$.

Take $s=\mu+2$ in the central rows and $s=n+2$ in the last row. Write $t=N/s$ and define
$$
 F=\frac{u^2}{vs}+\frac{s^{3/2}}{4\sqrt v A}\kappa
   =t z+t^{-3/2} B(\gamma-z),\qquad
 B=\frac{N}{N-1}\frac{\sqrt{Nv}}A b_N(J).
$$
If (9) holds then
$$
 \mathbb E F\le\frac{\theta\mu+r^2/(4v)}s\le\theta\,\mathbb E t,         \tag{11}
$$
since $r^2/(4v)\le1/3\le 2\theta$.

The event $M<cn$ has probability at most $(h\,3^c)^n<e^{-n/40}$. Also $\mu\ge cn$ by Jensen's inequality. In what follows a regular pair means $M\ge cn$. We then have $N\ge cn+2$, $t\ge c$, and $N\ge146$ in the central rows, $N\ge122$ in the last. We prove, with $b$ as in the table,
$$
 \begin{array}{ll}
 \displaystyle F\ge b\left(t-.09-\frac{6(t-1)^2}{\min(t,1)^2}\right)
       &\text{in the central rows},\\[4pt]
 F\ge b t&\text{in the last row}.
 \end{array}                                                       \tag{12}
$$

### Reduction to local binomial estimates

Here and below $B=0$ outside $0\le J\le N$. In that case $|u|\ge (N+1)/4$, so $z\ge N/4>b$. Inside, let $p=J/N,\ w=p(1-p)$ and
$$
 I=p\log(p/q)+(1-p)\log((1-p)/a)
$$
with the continuous endpoint convention. Taylor's theorem in $p$, with second derivative $1/w$, gives $I\ge2(p-q)^2$ and in the interior $I\le(p-q)^2/(2\min(v,w))$. Comparing the mass at $q$ with that at $p$ gives $b_N(J)\le e^{-NI}$. For $0<p<1$, the formula for $g$ gives
$$
 \sqrt{v/w}\ e^{1/2-NI-1/(12Nw)}
 \le B\le \frac{N}{N-1}\sqrt{v/w}\ e^{1/2-NI}.                       \tag{13}
$$
The upper bound uses $\epsilon_N\le\epsilon_J+\epsilon_{N-J}$.

For a regular pair, $\gamma\ge1,1.57,3,9$ respectively in the four rows by their lower bounds on $N$ and $|r|$. In particular $\gamma\ge b$. For $b\le z\le\gamma$, (12) follows from $F\ge tz$.

### Positive term, $0\le z\le b$

In a central row, $|p-q|\le\sqrt{v z/N}+|r|/(2N)<.052$, hence $w>.218$. Also $|r|/(2\sqrt{Nv})<.0214$, so $N(p-q)^2\le v(z+.055)$. Thus $NI\le .575z+.032$, $1/(12Nw)<.003$ and $\sqrt{v/w}>.96$. By (13), for $y=z/b\le1$,
$$
 B(\gamma-z)/b\ \ge\ .96\,e^{.465-.575 b}(\gamma/b)(1-y)
       (1+(1-y)/2)\ \ge\ .8(1-y)(1+(1-y)/2).
$$
Here $\gamma-z\ge\gamma(1-y)$ and $.575b\ge1/2$.

In the last row $|p-q|<.063,\ w>.147,\ N(p-q)^2<.49$ by $z\le1.8$ and $N\ge122$. Then (13) gives $B>.26$ since $\sqrt{v/w}>.86$. We have $t\le1$, and $B(\gamma-z)>.26(9-1.8)>1.8$. This proves (12) in this case.

### Negative term, $z>\gamma$

From $z>\gamma$ we get
$$
 \frac{|r|}{2\sqrt{Nv z}}\le\frac1{\sqrt{N^2-N+1}}<.009,
 \qquad NI\ge 2(.991)^2 v z.
$$
Thus $NI\ge .46z$ in the central rows and $NI\ge .36z$ in all rows. For $z\ge25$, $B<.001$. Indeed on $[.03,.97]$ for $p$ the upper prefactor in (13) is at most 3. Outside this interval $|p-q|\ge.22$, so $B\le 2.3\sqrt{N}\exp(-2N(.22)^2)$, decreasing for $N\ge122$. Hence $F/t\ge z(1-115\cdot.001)>1.8$ as $t^{-5/2}<115$.

In the central rows and $1\le z\le 6$, $p\in[.272,.728]$, giving upper prefactor at most 1.14. For $6\le z\le25$ use $p\in[.166,.834]$ and prefactor 1.37. Both follow from $|p-q|\le\sqrt{v z/N}+|r|/(2N)$. Consequently
$$
 B\le1.2 e^{-.4(z-1)}\le1.2 e^{-.4(y-1)},\qquad y=z/b>1 .
$$
Indeed $1.14 e^{.04}<1.2$ and $1.37 e^{-.26}<1.2$. Thus $B(z-\gamma)/b\le1.2(y-1)e^{-.4(y-1)}$.

In the last row use $r^2\le (z-1)/(N+z-2)$. If $9\le z\le18$ this bounds $|r|$ by $.352$, so $p\in[.129,.871]$, the upper prefactor is at most $1.55$ and $NI\ge .42z$. We have
$$
 B\frac{z-\gamma}{z-1.8}\le
 \frac{1.55 e^{.5-.42\cdot9}}{9-1.8}
 \max_{s'\ge0}s'e^{-.42s'}<.008 .
$$
For $18\le z\le25$ we have $|r|\le.41$, $p\in[.065,.935]$, prefactor at most $2.1$ and $B\le2.1e^{.5-.36\cdot18}<.008$. Since $115\cdot .008<1$, this establishes the last row of (12).

### The two scalar losses in the central rows

Write $E(t)=.09+6(t-1)^2/\min(t,1)^2$. In the positive case, complete the square in $1-y$ in the bound already obtained. With $\lambda=.8t^{-5/2}$,
$$
 t-F/b\le t\min\left(1,\frac{(1-\lambda)_+^2}{2\lambda}\right).
$$
This is at most $E(t)$. To see it put $x=\sqrt t$. For $x\le .9$ the positive part is zero, and for $x\ge1.25$ we have $E(t)\ge t$. Between these values check
$$
 E(x^2)\ge(x^5-.8)^2/(1.6x^3).
$$

In the negative case put $d'=y-1\ge0$, $\lambda=1.2t^{-5/2}$. Using $e^{-.4d'}\le1/(1+.4d')$ and maximizing a rational function of $d'$ gives
$$
 t-F/b\le t\left(\frac{\lambda d'}{1+.4d'}-d'\right)
       \le \frac{t}{.4}(\sqrt{\lambda}-1)_+^2 .
$$
With $x=t^{1/4}$ and $\sqrt{1.2}<1.10$ it suffices to check
$$
 E(x^4)\ge (1.10-x^5)^2/(.4x^6),\qquad 0<x\le1.03,
$$
since $1.03^5>1.10$. Splitting both scalar comparisons at $x=1$ and clearing powers of $x$ gives four polynomial inequalities. `large.py` checks them by nonnegative Bernstein coefficients on 7 pieces and checks the constant comparisons by rational bounds, including Taylor series with a geometric remainder. `large_second.py` counts roots of the four reduced polynomials separately by Sturm's theorem, checks signs and the numerical estimates with ball arithmetic, and tests (10) symbolically and on 6,930 rational examples. This proves (12).

### Averaging

For the central rows, in the regular event $\min(t,1)\ge cn/s$. Use the weaker bound $F\ge b(t-.09-6(N-s)^2/(cn)^2)$. In the exceptional event, $t\le1$ and $F\ge-3(n+2)^{3/2}$ in every row. Charging the exceptional event costs less than $(3(n+2)^{3/2}+2)e^{-n/40}<.0002$ for $n\ge800$, by monotonicity. Thus $\mathbb E t=1$ gives
$$
 \mathbb E F\ge b(.91-6D/(c^2 n))-.0002>\theta
$$
in the central rows. In the last row $\mathbb E F\ge1.8\mathbb E t-.0002>1.75\mathbb E t$ because $\mathbb E t\ge.15$. Both contradict (11), proving Proposition 4.

# Excluding a valley at orders 40 to 799 {#sec-finite}

**Proposition 5.** For integers $40\le n\le799$, the hypotheses of Propositions 1 to 3 exclude the two valley inequalities (9) of Section \ref{sec-large}. This is a finite rational calculation. It does not enumerate trees.

Use reflection as in (9) to put $1/4\le q\le1/2$. Put $v=q(1-q)$, $\mu=\mathbb E M$, $j=k-H$, $\delta=j-qM$. In particular $0\le M\le n$,
$$
 \mathbb E\delta=0,\qquad \mathbb E\delta^2\le\theta v\mu,\qquad
 \mathbb E3^{-M}\le h^n.
$$
Where used, $\operatorname{Var}M\le Dn$. These estimates apply with the following exact decimals. Each row takes upper bounds valid in both orientations from Proposition 2 and Proposition 3, using $x=q/(1-q)$ before reflection or $x=(1-q)/q$ on the reflected side. A dash means the variance estimate on $M$ is unused. We have $\mu\ge cn$ by Jensen's inequality and $3^c h<1$.

| $q$ | $\theta$ | $D$ | $h$ | $c$ |
|---|---:|---:|---:|---:|
| .250 to .280 | 1.750 | – | .825 | .15 |
| .280 to .300 | 1.550 | – | .825 | .15 |
| .300 to .330 | 1.230 | – | .825 | .15 |
| .330 to .334 | 1.140 | – | .825 | .15 |
| .334 to .375 | 1.140 | – | .800 | .18 |
| .375 to .400 | .960 | 1 | .800 | .18 |
| .400 to .412 | .940 | .820 | .800 | .18 |
| .412 to .440 | .940 | .820 | .780 | .20 |
| .440 to .470 | .860 | .620 | .780 | .20 |
| .470 to .490 | .785 | .540 | .765 | .22 |
| .490 to .500 | .785 | .520 | .765 | .22 |

## The separating inequality

A certificate covers a rectangular box in $(q,n,\mu)$ with order endpoints $n_0,n_1$ and mean endpoints $l,r$. Set $m=(l+r)/2,\ \rho=(r-l)/2$. Use the kernel
$$
 \mathcal K=q^2(P+Q)L+(1-q)^2(P-Q)R
$$
of (10) with $P\ge |Q|$. The certificate supplies $P,Q,\xi,\eta,Z,\beta$ with $|\xi|\le4,\ \eta,Z\ge0$. Take $\eta=0$ if $D$ is unused and read $\eta D=0$ there.

For every $q$ in the box, $0\le M\le n_1$ integral and $j\in\mathbb Z$, the check is
$$
\begin{split}
 \mathcal K+\delta^2+\xi\delta-\theta vM
 &+\eta((M-m)^2-\rho^2)-\beta(M-m)-|\beta|\rho
       +Z h^{-n_0}3^{-M}\\
 &>\max_{u\in\{n_0,n_1\}}\left(\eta Du+Z h^{u-n_0}\right).
\end{split}\tag{14}
$$
It suffices to check $-2\le j\le M+2$. The kernel vanishes for $j\le-2$ or $j\ge M+2$. On either ray the quadratic $\delta^2+\xi\delta$ is minimal at the endpoint since $|\xi|\le4$.

Under (9) the kernel has nonpositive expectation. Taking expectations in the first line, the offset terms through $-\theta v M$ have sum at most zero. Use $|\mu-m|\le\rho$ to bound the next three terms by $\eta Dn$ in expectation. The final term costs at most $Z h^{n-n_0}$. By convexity in $n$ the sum is at most the right side, a contradiction. In particular there is no need to assume independence between $j$ and $M$.

## Data and arithmetic

Each line of `finite/boxes.txt` contains the index from zero, followed by
$$
 10^3(\theta,D,h),\quad 10^6(q_0,q_1),\quad n_0,n_1,\quad
 10^3(l,r),\quad 10^9(P,Q,\xi,\eta,Z,\beta).
$$
Zero in the $D$ column denotes a dash. All boxes are closed. A floating point linear program helped find coefficients. Verification uses only the integers in this file.

`finite/cover.py` checks both source tables and the union by slicing at every $q$ endpoint at each integer $n$. `finite/area.py` independently checks both orientations, disjoint interiors at fixed $n$, and equality of the clipped total area to the required area. On each closed strip the target rectangle is the closure of its interior. A finite union of closed boxes missing any point would miss positive area in that strip. The two checks cover 1,487 boxes and 760 orders. Deleting the initial certificates at order 40 breaks coverage.

For the arithmetic put $N=M+2,\ J=j+1,\ d=2J-N$. Use (10) to write $\mathcal K=C b_N(J)$, with
$$
 C=\frac{P(N-d^2)-Qd(N-1)}{N(N-1)} .
$$
Outside the support take $C=0$. Each checker bisects an interval $[a,b]$ if necessary. All rounding is outward for a lower bound on the difference in (14).

* `finite/interval.cpp` rounds $C$ down at scale $10^9$. The mass at either endpoint is rounded down at scale $10^{15}$ by Pascal recursion. The error is at most $N$ units because each update is a convex combination followed by rounding. The minimum mass is at an endpoint. For an upper bound use the larger endpoint upper bound unless the peak $p=J/N$ is internal. In that case, at the nearer endpoint $x$ the ratio to the peak is $\exp(-NI(p,x))$, using the divergence in (13). Applying $\log t\le t-1$ to the two terms gives $I(p,x)\le (p-x)^2/(x(1-x))$. Thus the ratio is at least $1-N(b-a)^2/(4a(1-b))$. Divide the endpoint upper bound by this number when positive, or use 1 as an upper bound.

  The quadratic in $q$ has leading coefficient $M(M+\theta)\le M(M+2)$, so its minimum is bounded below by its smaller endpoint less $M(M+2)(b-a)^2/4$. The checker also uses an endpoint test for the whole expression with a curvature loss. For a function whose second derivative is at most $B\ge0$, the smaller endpoint less $B(b-a)^2/8$ is a lower bound by concavity after subtracting a quadratic. For the mass $f=b_N(J)$ we have
  $$
   f''/f=(J-Nq)^2/v^2-J/q^2-(N-J)/(1-q)^2 .
  $$
  Thus $f''\le36\max_{x\in\{a,b\}} |J-Nx|^2 f$ and $-f''\le16Nf$ on this range. The test uses the appropriate sign, rounding the absolute offset upwards.

  The common integer scale is $10^{24}$. The positive exponential term can safely be truncated from above to $10^{34}$ scaled units when forming a lower bound. The floor plus one used for the endpoint cost is never truncated, since $Z\le20000$ and $h^{n_1-n_0}\le1$. Signed integer operations are compiled with overflow trapping.
* `finite/recheck.cpp` uses exact rational costs at **every** order in the box. It bounds $(\delta+\xi/2)^2$ by its exact minimum and $-\theta v M$ by its value at $b$. It computes the kernel multiplier from the separate neighbour contributions in (10). For each endpoint it starts at a binomial mode $\lfloor (N+1)q\rfloor$ by integer powers and division, then moves in both directions by probability ratios at most 1. The downward error at scale $2^{62}$ is at most $N+1$ units. An internal peak when needed is computed directly at $J/N$. The scale for the other terms is $4(10^9)^2(10^6\,2^{24})^2$. Subdivision is limited to 24 steps, with failure if inconclusive.

Run `finite/run.sh` with a C++17 compiler supporting signed 128-bit integers, GMP and Python 3. The first calculation makes 97,332,513 interval tests including 64 subdivisions. The second makes 97,336,863 tests including 2,239 subdivisions. Every lower bound is strictly positive.

# The two ranges below 40 vertices {#sec-small}

Here we give the checks needed to dispense with external enumeration. Propositions 6 and 7 use the same definition of domination as Proposition 1.

## The last step of the variance proof

**Proposition 6.** Use the hypotheses in Proposition 5 on the mixture, with $25\le n\le39$ in place of the order range there. In addition, assume (15) below in the indicated range. These hypotheses exclude (9). Every nonstar tree satisfies the extra hypothesis, as does every forest without isolated vertices having at least one nonstar component.

Write $v=q(1-q)$ and $\mu=\mathbb E M$. In the next table, before reflection, use
$$
 \operatorname{Var}(H+qM)\le\theta v\mu-\frac3{25},\qquad
 \operatorname{Var}M\le Dn-\frac9{10}.                               \tag{15}
$$

| $q$ | $\theta$ | $D$ |
|---|---:|---:|
| .455 to .470 | .800 | .560 |
| .470 to .490 | .785 | .540 |
| .490 to .510 | .785 | .520 |
| .510 to .530 | .785 | .520 |
| .530 to .545 | .800 | .560 |

Every tree, including a star, satisfies these estimates with the two subtractions omitted. At a shared endpoint each incident row applies.

To see this, repeat the induction of Proposition 3. For the two outside rows use the four sets of coefficients in `small/extra.json`, with precisely the basis and data format of Proposition 3. The inside rows retain the existing potentials. No change is made to (8), the five inductive tests or the terminal inequality at a vertex with only leaf children.

A nonstar tree rooted at a neighbour of a leaf has at least one child which is not a leaf. Thus its final parent has a positive leaf count, a nonempty input list of nonleaf children, and empty right list. Only for this case strengthen the direct terminal $h_P$ test. In mode 1 subtract $3/25$ from the tested slack and in mode 0 subtract $(9/10)(1-q)^2$. In the homogeneous quadratic forms multiply each subtraction by the square of the homogenizing variable and by the same positive multiplier as before. At the root the normalized mass of $P$ equals one. Removing the conditional binomial variance $v\mu$ in mode 1, and dividing by $(1-q)^2$ in mode 0, now gives (15). Independent components add variances, so even one nonstar component supplies the two subtractions. The lower-order cases in the recurrence need only the unchanged inductive bounds.

`small/root_check.py` constructs the centred tests on the four additional rows and repeats the six changed final transitions on the inside rows. `small/root_raw.py` independently uses raw moments on every transition of all ten rows. Both use the integer matrix checks of Proposition 3.

## Pricing the two subtractions {#sec-pricing}

After reflection, use the rows of Proposition 5 up to $.455$. In $[.455,.470]$ take $\theta=.800,D=.560,h=.780,c=.20$. Above that use the rows of Proposition 5. Apply (15) on $[.455,.500]$ only. These choices take the larger of the two variance bounds in each reflected pair. Reflection preserves both variances.

On a box with $n\le n_1$ and $\mu\le r$, the subtractions in (15) permit replacing $\theta,D$ in (14) by
$$
 \theta'=\theta-10^{-3}\left\lfloor\frac{480}{r}\right\rfloor,\qquad
 D'=D - 10^{-3}\left\lfloor\frac{900}{n_1}\right\rfloor .
$$
Indeed $(\theta-\theta')v\mu\le .480/4=.120$ and $(D-D')n\le.900$. We have $r>0$ on all boxes. The data file `small/boxes.txt` stores these adjusted prices in the same format as (14), and stores unadjusted prices below $.455$.

`small/mesh.py` checks these formulas and covers $q$ on every slice at fixed order and mean interval. `small/tiles.py` checks the possible losses directly in both orientations and compares areas of clipped rectangles. The 771 boxes pass both checks, covering 832 mean slices. The two programs of Proposition 5 certify strict inequality (14) on them by 556,639 and 558,009 interval tests. Taking expectations proves Proposition 6.

## Direct calculation through 24 {#sec-direct}

**Proposition 7.** For every tree with at most 24 vertices the coefficients of its domination polynomial are strictly log-concave on their positive support.

The test for each tree of order $n$ is $d_j^2\ge d_{j-1}d_{j+1}$ for $1\le j<n$. The inequality is required to be strict when $d_j>0$. Both calculations also test unimodality and compare all coefficient sums by order. The adjacent coefficient comparisons are applied before summation, separately for every tree.

### Splitting by component size

In a tree one can move from a vertex into a component of size greater than $n/2$ until no such component exists. The component left behind has size below $n/2$, so moving back is impossible. If there is a component of size $n/2$ at the stopping point, the corresponding edge splits the tree into equal halves. Otherwise every component is strictly smaller than $n/2$. In the latter case at any other vertex the branch leading back contains more than half the vertices, giving uniqueness. In the former case only the endpoints of the splitting edge can be stopping points by the same argument inside each half.

`small/centroid.cpp` builds rooted trees of orders 1 to 12 by taking every multiset of smaller rooted trees as branches at a new root. This construction is unique because deleting the root and distinguishing the attachment points recovers the multiset. Multisets are listed in nonincreasing order of size and then catalogue index, with repetition allowed. For a single stopping point use the same procedure but allow branches only up to $\lfloor(n-1)/2\rfloor$. For two stopping points join an unordered pair of rooted trees of order $n/2$, allowing identical halves.

For a rooted tree use the polynomials $R,P,C$ from (1) without marking free choices. Thus $R$ allows the root to be undominated, $P$ requires domination throughout and $C$ also requires the root absent. With child products $X=\prod R_i,Y=\prod P_i,Z=\prod C_i$ the three outputs are $xX+Y,\ xX+Y-Z,\ Y-Z$. For two equal halves use
$$
 P_1P_2+(R_1-P_1)(P_2-C_2)+(P_1-C_1)(R_2-P_2).
$$
Indeed a failing root needs selection of the other one. Both cannot fail. Polynomial multiplication is ordinary integer convolution. All subset counts and partial sums of nonnegative disjoint terms on $s$ vertices are at most $2^s$. A 32-bit unsigned integer suffices here and 64 bits suffice for the products in the tests.

### Splitting by longest path

`small/center.cpp` uses heights measured in edges. The middle of a longest path is intrinsic. For a path of length $d$ and a vertex attaching at position $i$ on it, the distance to the path is at most $\min(i,d-i)$ by maximality. Thus the midpoint in the geometric tree with unit edges has distance at most $d/2$ to all vertices. Every point with this property must be that midpoint, by the two endpoints.

With a single central vertex and at least two vertices in the tree, the largest child height $h$ occurs at least twice, and this condition also suffices. With a central edge, removing it gives an unordered pair of rooted trees of equal height $h$, again a necessary and sufficient condition. Handle the singleton separately.

Generate rooted trees of height $h$ only through order $24-h-1$. Indeed the opposite side of a central edge needs at least $h+1$ vertices, and the opposite branch at a single centre needs at least this many besides the centre. All subtrees needed to generate these rooted trees have smaller height and order and hence fit their limits. At a given $h$, choose one child of maximum height $h$ and continue with a multiset in nonincreasing order of (height, order, index). Save the rooted output of height $h+1$ within its order limit. Independently count it as a tree with one centre when the maximum is tied and the total order is at most 24. Once a smaller height is used without a tie no later child can create a tie, which justifies the order pruning in the program. The edge step takes all unordered equal-height pairs within the total order limit.

The polynomial calculation here uses inclusion-exclusion. Mark a set $S$ of vertices required to be undominated. Its signed contribution is $(-1)^{|S|}(1+x)^{n-|N[S]|}$, with $N[S]$ the union of closed neighbourhoods. The sum is the domination polynomial. In a rooted tree let $D$ be this sum, $E$ the sum restricted to the root unmarked and $F$ the sum when the parent is marked (including no weight for that parent). With child products $d,e,f$ respectively,
$$
 E=d+xe,\qquad D=E-f,\qquad F=d-f .
$$
Indeed the root may be selected with an unmarked parent only if neither it nor any child is marked. Marking it contributes $-f$. At an edge with endpoints 1 and 2 put $u_i=D_i-E_i$, the term with root marked. The four possibilities for the endpoints give
$$
 E_1 E_2+u_1(F_2-u_2)+(F_1-u_1)u_2+u_1u_2 .
$$
The program evaluates these identities at $x=2^{64}$ with arbitrary precision. All final coefficients are nonnegative and below this base, so the 64-bit digits are the required coefficients.

### Count checks

`small/compare.py` independently computes the rooted counts $r_i$ from $R(x)=\sum r_i x^i=x\prod_{i\ge1}(1-x^i)^{-r_i}$ by the multiset rule. Unrooted counts have series $R(x)-(R(x)^2-R(x^2))/2$. To see this, vertex-rooted plus unoriented-edge-rooted trees count unrooted plus oriented-edge-rooted trees. A distinguished central vertex or central edge gives the unrooted tree. From any other distinguished vertex orient its first edge toward the centre. From a noncentral distinguished edge orient it away from the centre. This is reversible, treating either orientation of a central edge as coming from its initial vertex. The oriented and unoriented edge series are $R(x)^2$ and $(R(x)^2+R(x^2))/2$.

The predicted total is 63,242,256 nonempty trees, with 39,299,897 of order 24. The coefficients summed at each order are bounded by $2^{24}$ times the number of trees, hence fit in 64 bits. Both enumerations are checked against this recurrence and against direct subset counts through order 10. `small/run.sh` runs both enumerations and the checks of (15) and (14). The option `--base` stops after the two enumerations and direct subset checks through order 10.

# Proof of Theorem 1 {#sec-proof}

We now prove Theorem 1 for a forest $G$ from Propositions 1 to 7.

## Locating a possible dip

Remove isolated vertices. Each must belong to every dominating set, so this only removes a monomial factor. The empty forest has polynomial 1. Henceforth $n$ denotes the remaining order, with $n\ge2$. Let $\gamma$ be the minimum size of a dominating set. The positive support is $[\gamma,n]$ on the integers by closure under supersets.

It suffices to exclude an interior index $k$ of this interval satisfying
$$
 d_{k-1}\ge d_k\le d_{k+1}.                                      \tag{A}
$$
Indeed a weak decrease anywhere on the positive support then forces every subsequent comparison to be a strict decrease. This gives the asserted shape even when the support has only one or two terms.

Apply Proposition 1 and its proof in Section \ref{sec-window}. We spell out the extension to forests and non-strict (A). The minimum sizes and the tilted means add across components. The greedy packing of $\gamma$ disjoint closed neighbourhoods is the union of the component packings. The deletion identity and exchange bound hold without connectedness because every vertex still has a neighbour. Thus, writing $\bar X_j$ for the average number of indispensable members of a dominating $j$-set,
$$
 (j-\bar X_j)d_j=(n-j+1)d_{j-1},\qquad
 2\gamma-j\le\bar X_j\le2(n-j).
$$
At $k$ we obtain $n-k+1\le k-\bar X_k\le2k-2\gamma$, while at $k+1$ we obtain $3k+3-2n\le k+1-\bar X_{k+1}\le n-k$. In particular,
$$
 \mathbb E_{1/3} K\le\frac{n+2\gamma}{3}< k
       \le\frac{3n-3}4<\frac{3n}4\le\mathbb E_3 K .
$$
Here $K$ is the size of a random dominating set with probability proportional to $x^K$. Its mean is continuous in $x>0$, so some $1/3<x<3$ has mean $k$.

## Independent components

Use Proposition 2 and Proposition 3 separately in each tree at that same $x$. Write $H_i,M_i$ for the shift and the free count, and set $H=\sum H_i,\ M=\sum M_i$. The components are independent because both the class of dominating sets and its weights factor. Given all pairs the binomial contributions sum to $\operatorname{Bin}(M,q)$, with $q=x/(1+x)$. The law of the sum depends on these pairs only through $(H,M)$, giving the same conditional formula given the totals alone.

Thus $0\le H,M$, $H+M\le n$, and
$$
 \mathbb E 3^{-M}=\prod_i\mathbb E 3^{-M_i}\le h^n,\qquad
 \operatorname{Var}(H+qM)\le\theta q(1-q)\mathbb E M.
$$
The variance inequality follows by addition, as does $\operatorname{Var}M\le Dn$ on each interval with a bound on this variance. All random variables have finite support. When a component is a nonstar, the stronger terminal estimates (15) of Proposition 6 also apply on their stated range. The other components use the same prices without subtracting the terminal constants.

## Excluding (A)

Put $a=1-q$ and $j=k-H$. If $b_M(j)=\Pr(\operatorname{Bin}(M,q)=j)$, with the usual zero extension, (A) gives
$$
 \mathbb E\left[\frac{a}{q}b_M(j)-b_M(j-1)\right]\le0,\qquad
 \mathbb E\left[\frac{q}{a}b_M(j)-b_M(j+1)\right]\le0.
$$
For example the left expression is $x^{k-1}(d_k-d_{k-1})/D_G(x)$. The offset $\delta=k-H-qM$ has mean zero and second moment $\operatorname{Var}(H+qM)$. Thus these are exactly the hypotheses for the following exclusions.

* For $n\ge800$, Proposition 4 uses binomial mass bounds on the typical event and the exponential estimate on its complement.
* For $40\le n\le799$, Proposition 5 uses the strict inequality (14) throughout the closed range of $q$, for every admissible mean and every discrete atom of the mixture.
* For $25\le n\le39$ with at least one nonstar component, Proposition 6 uses the same inequality with the improvement at the final parent.

Each gives a contradiction.

## The remaining cases

At orders at most 24, Proposition 7 gives strict log-concavity on the positive support of every component. A star of any order $s\ge2$ has polynomial $x(1+x)^{s-1}+x^{s-1}$ by separating selection and omission of its centre. This too has strictly log-concave positive coefficients. Raising the penultimate coefficient of the shifted binomial by one can harm only the inequality at $s-2$. For $s\ge4$ this inequality follows from
$$
 \binom{s-1}{2}^{\!2}>s\binom{s-1}{3},
 \quad\text{since }3(s-1)(s-2)>2s(s-3).
$$
The two smaller orders give $2x+x^2$ and $x+3x^2+x^3$.

For completeness, strict log-concavity is preserved by products here. For a nonnegative finite sequence $p$ with interval support, extend by zero and use the matrix $A_{ij}=p_{j-i}$ on integer indices. All its order-two minors are nonnegative if $p$ is log-concave. The two indices in the diagonal product are between the indices in the other product and have the same sum. Compare successive ratios on the support if the outer product is positive. Matrix multiplication represents convolution. Each order-two minor of a product is the sum over pairs of intermediate indices of products of minors, by expanding the determinant and pairing terms. These sums are finite.

If $p,q$ are strictly log-concave at all positive terms, for a positive convolution term at $j$ choose any $r$ with $p_r q_{j-r}>0$. The minor on rows $0,1$ and columns $j,j+1$ has a strictly positive contribution from the intermediate columns $r,r+1$, namely
$$
 (p_r^2-p_{r-1}p_{r+1})(q_{j-r}^2-q_{j-r-1}q_{j-r+1}).
$$
Endpoint factors are positive by zero extension. This proves the product assertion. It excludes (A) in all remaining cases. Restoring the isolated vertices completes the proof.

# Verification {#sec-verification}

The archive contains every program and data file named above under `verify/`. From a fresh unzip run

```
shasum -a 256 -c SHA256SUMS
cd verify
sh run.sh
```

It needs Python 3.10 or later with python-flint, SymPy, NumPy, SciPy and NetworkX, a C++17 compiler with signed 128-bit integers, and GMP with its C++ interface (set `GMP_PREFIX` if it is not found, and `PYTHON` for another interpreter). Assertions must stay enabled: every Python program refuses to run under `python -O`. On one core of an Apple M5 Max the full run took 634 seconds. The option `--short` stops after the tilt, the exponential estimate, the inequalities of Section \ref{sec-large}, the stress file and both enumerations through order 10.

: What each pair of programs computes. Every optimizer used during the search (a floating point conic solver, a linear program, nonnegative least squares) only proposes coefficients; no proposal is accepted without the exact checks listed.

| Statement | First program | Independent second program |
|---|---|---|
| Proposition 1 | `tilt.py`: each output in a cone by rational elimination | `facets.py`: enumerate all facets and test each output |
| Proposition 2 | `laplace.py`: the 13,742 stored combinations | `laplace_second.py`: discard the weights, find fresh ones, check exactly |
| Proposition 3 | `variance/check.py`: centred losses, fraction-free elimination | `variance/second.py`: raw moments, Pascal basis change, Schur complements |
| Proposition 4 | `large.py`: rational Taylor bounds, Bernstein coefficients | `large_second.py`: Sturm counts, ball arithmetic, kernel identities |
| Proposition 5 | `finite/cover.py`, `finite/interval.cpp`: slices, Pascal masses | `finite/area.py`, `finite/recheck.cpp`: areas, ratios from a mode |
| Proposition 6 | `small/mesh.py`, `small/root_check.py` | `small/tiles.py`, `small/root_raw.py` |
| Proposition 7 | `small/centroid.cpp`: split by size, convolution | `small/center.cpp`: split by height, inclusion-exclusion at $2^{64}$ |

The recorded run reported: the tilt certificate (1,296 inclusions; 25, 13 and 55 facets), the 13,742 exponential tests twice, all 144 variance transitions on 24 rows (30,948,446 and 30,745,449 matrix tests), the 1,487 certificates of Proposition 5 (97,332,513 and 97,336,863 interval tests), the 771 certificates of Proposition 6 (556,639 and 558,009 interval tests) with the strengthened final step (4,618,443 and 10,215,383 matrix tests), and 63,242,256 trees enumerated twice with no equality in a strict log-concavity test and equal coefficient sums at every order. Its full output is in `logs/`.

`mixtures.py` compares the marked construction of Section \ref{sec-tilt} with literal subsets on all 200 nontrivial trees through order 10, varying the root and the order of lists, and on disjoint unions, paths, stars and binary trees up to order 80: 1,364 mixtures at 78 choices of activity and prices. `stress.py` tries to break the proof: it checks that every Python entry point refuses `-O`, corrupts stored data, enlarges the terminal subtraction a hundredfold, and invalidates both kernels and both enumerations on small controls. Each corruption must be detected, and is.

# Scope and limits {#sec-limits}

- The theorem is proved by a combination of written argument and finite exact computation (Propositions 1 to 3, 5, 6 and 7, and the scalar inequalities in Proposition 4). The computations are deterministic and were run twice by independent implementations. Nothing is formalized in a proof assistant.
- No theorem or enumeration of [Sch26; Kim26; Ima26; Hon26; Hei26; NG26] is used as a premise. The deletion identity and the bounds on critical members from [BS24; Sch26] are reproved in Section \ref{sec-window}. As a cross-check outside the proof, we re-evaluated with our own script (not part of this archive) the polynomials that Imanov's archive stores for trees through order 39 that are not log-concave: all 61,425 representatives we read from it are unimodal. This does not check the completeness of Imanov's enumeration.
- The tree counts used to check the enumeration agree with OEIS A000055 [OEIS] and are also derived independently in Section \ref{sec-small}.
- The mathematics and the programs were reviewed independently before release. There has been no peer review.

# AI disclosure {-}

Text and code were produced with substantial help from AI systems; the author directed the work. Floating point searches proposed the certificate coefficients; the proofs and exact checks do not depend on how they were found.

# References {-}

- [Anon26] Anonymous, Domination polynomials with many peaks: counterexamples to the Alikhani–Peng conjecture and the minimum-degree scale for a central mode, Zenodo record (24 November 2026), version 0.1.0-candidate, doi:10.5281/zenodo.24511988. Not refereed.
- [AP09] S. Alikhani and Y.-H. Peng, Introduction to domination polynomial of a graph, arXiv:0905.2251v1 (14 May 2009).
- [BB21] I. Beaton and J. I. Brown, The average order of dominating sets of a graph, Discrete Mathematics 344, 112595 (2021), doi:10.1016/j.disc.2021.112595.
- [BO21] A. Burcroff and G. O'Brien, Unimodality and monotonic portions of certain domination polynomials, arXiv:2110.00709v1 (2 October 2021).
- [BS24] I. Beaton and S. Schoonhoven, On the unimodality of nearly well-dominated trees, arXiv:2411.02288v1 (4 November 2024).
- [DHP26] A. Du, S. Heilman and G. Panova, Trees and graphs with non log-concave dominating set sequence via AI tools, arXiv:2605.02193v1 (4 May 2026).
- [Hei26] Research report prepared for S. Heilman, Large trees have unimodal dominating polynomial (listed as Domination polynomials: finite counterexamples and eventual tree unimodality), Hexagon report hexagon:2612.00651v1 (December 2026), <https://hexagonmath.org/pdf/2612.00651v1>. Not refereed. Section numbers refer to this version.
- [Hon26] C. Hong, Unimodality of domination polynomials of forests with upper domination gap at most four, manuscript and verification record in the GitHub repository ARTHONG1/domination-polynomial-verification, commit ab6b949e (2026), <https://github.com/ARTHONG1/domination-polynomial-verification/tree/ab6b949e0c583f846fe375e118d9a7a6d921e1a7>. Not refereed; results as stated in its README.
- [Ima26] Y. Imanov, Domination polynomials of all trees with at most 39 vertices: programs and complete results, Zenodo record (26 November 2026), doi:10.5281/zenodo.24569605.
- [Kim26] K. Kim, Domination polynomials of trees: gap nine and a new order bound, Zenodo preprint (27 December 2026), version 1.0.0, doi:10.5281/zenodo.25678139. Not refereed. Page numbers refer to the manuscript in this record.
- [LVZ26] W. Li, K. Vallier and T. Zhang, Unimodality of forest independence polynomials, arXiv:2610.07943v1 (6 October 2026). Section and lemma numbers refer to this version.
- [NG26] K. Nikula-Gill, alikhani-peng-few-leaf-trees, public working notes in the GitHub repository KalleNikula-Gill/math-results, commit 65bcfa0e (2026), <https://github.com/KalleNikula-Gill/math-results/tree/65bcfa0ee3241fa2b6bf49f91cb9e7cecf21534b/results/alikhani-peng-few-leaf-trees>. Not refereed.
- [OEIS] OEIS Foundation, Number of trees with n unlabeled nodes, sequence A000055 in The On-Line Encyclopedia of Integer Sequences, <https://oeis.org/A000055>.
- [Om26] M. Omar, New perspectives on the unimodality of domination polynomials, arXiv:2601.14494v1 (20 January 2026).
- [Sch26] M. Schaller, Unimodality of domination polynomials of trees with small domination gaps, arXiv:2612.35698v1 (21 December 2026). Section and theorem numbers refer to this version.
