---
title: "At Which Sample Sizes Can One Two-State Statistical Experiment Be More Informative Than Another? All Possible Patterns for Finite and Bounded Observations"
subtitle: "For two binary experiments compared in Blackwell's sense with $n$ independent repetitions, the sets of successful $n$ are exactly the empty set and the cofinite sets closed under addition when signals are finite, and every set closed under addition when log likelihood ratios are bounded. The same holds for stochastic and convex order of sums of independent copies, and the finite description holds for tensor powers of probability vectors under majorization"
author: "Aditya Reddy Pullagurla (decomposition.ai)"
date: "28 December 2026 · doi:10.5281/zenodo.25707161 · Preprint, not peer reviewed"
geometry: margin=1in
fontsize: 11pt
colorlinks: true
linkcolor: blue
urlcolor: blue
header-includes:
  - \usepackage{amsmath,amssymb,booktabs,graphicx,xurl,etoolbox,microtype,float}
  - \floatplacement{figure}{!htbp}
  - \setlength{\emergencystretch}{4em}
  - \hbadness=10000
  - \AtBeginEnvironment{longtable}{\footnotesize\setlength{\tabcolsep}{4pt}\renewcommand{\arraystretch}{1.15}}
---

# Abstract {-}

Two binary statistical experiments $P$ and $Q$ observe the same unknown state, one of two. At sample size $n$ we ask whether $n$ conditionally independent observations from $P$ are at least as valuable as $n$ from $Q$ for every finite decision problem and every prior (Blackwell dominance). The set $S$ of successful sizes is always closed under addition. Mu, Pomatto, Strack and Tamuz characterized dominance in all large samples for generic bounded pairs, which implies that for such pairs success at one size gives success at all large sizes; they noted that their characterization does not remain true without genericity, and gave an example that succeeds at size two and fails at size three. We determine every set $S$ that can occur. With finitely many possible signals the possible sets are the empty set and the sets closed under addition that omit only finitely many sizes; the restriction is a known theorem of Zeng, reproved here. With bounded log likelihood ratios every set closed under addition occurs, including the even sizes alone, already with smooth densities that are positive inside a common bounded interval of arbitrarily small length, or with countably many signal values. The same classification holds, separately, for the sets of $n$ at which a sum of $n$ independent copies is smaller in stochastic order, or more dispersed in convex order, than another such sum. For probability vectors under tensor-power majorization the possible sets over all dimensions are exactly the finite-signal sets, and success at the sizes in a finite list forces success at a further size $k$ for every pair exactly when $k$ is a nonnegative integer combination of the list. The constructions put probability weight $t^{g}$ at offset $1-g$ for each generator $g$, so that a sum of $n$ offsets vanishes exactly when $n$ is a sum of generators (the same sumset encoding drives Zeng's quantum construction), and they keep infinitely many failures alive by placing successive blocks at separated scales, as Aubrun and Nechita did to defeat every size at once. A further criterion restores the one-size versus all-large-sizes equivalence for continuous laws whose first gains and losses near a tied extreme begin at different places. Two independently written standard-library Python programs confirm 300 exact comparisons of the finite construction and the explicit three-versus-two-signal example, whose successful sizes are 2, 4 and every $n\ge6$. The general proofs are on paper and were checked by AI referees. Preprint, not peer reviewed.

# 1. Introduction and prior work

Blackwell [1] compared statistical experiments by the decisions they support: $P$ dominates $Q$ if every decision maker, whatever the payoffs and the prior, does at least as well observing $P$ as observing $Q$. With $n$ conditionally independent repetitions one obtains the experiments $P^{\otimes n}$ and $Q^{\otimes n}$, and the question becomes at which sample sizes $P^{\otimes n}$ dominates $Q^{\otimes n}$. Adjoining the same independent repetition to both sides preserves dominance, so the set $S(P,Q)$ of successful sizes is closed under addition.

Mu, Pomatto, Strack and Tamuz [2, Theorem 1, p. 7] characterized dominance in all sufficiently large samples for generic pairs of bounded binary experiments, those whose essential maxima of the log likelihood ratios differ and whose essential minima also differ. They observe [2, p. 8] that requiring dominance at some single size instead is equivalent under genericity, give in a footnote an example that succeeds at size two and fails at size three, and note that their theorem does not remain true without genericity. The question taken up here is what can happen in general: which sets of sample sizes can be the successful sizes of some pair?

Theorem 1 answers this for finite signal sets and for bounded log likelihood ratios. For finite experiments the answer depends on a known theorem: Zeng [5, Theorems 1–2] proved that for finite binary experiments with arbitrary supports success at one positive size is equivalent to success at every sufficiently large size, and gave an exact membership criterion for tensor powers of probability vectors. Earlier, Badalov [3, Theorem 1] proved this equivalence for likelihood ratios on a common geometric grid, and Zhang and Zhao [4] treated finite positive likelihood ratios, including coincident extreme ratios. Zeng [6, Proposition 5.2] realized every additive submonoid of the nonnegative integers containing a positive integer by rational faithful binary quantum experiments with noncommuting states. Its proof encodes a size $n$ as a sum of $n$ elements of the generators together with zero, which is the encoding behind our Lemma 2; there it is carried by spectral positions of noncommuting matrices, here by probability weights. A finite classical pair cannot realize an infinite set with infinitely many gaps, by the finite theorem; we realize these sets with bounded classical observations by placing probability weights at separated scales. For sums of independent copies, Aubrun and Nechita [7, Example 1.4, p. 2] gave two finitely supported laws whose successful sizes in stochastic order are the even numbers and all numbers from 9 on, and noted that the least successful size can be arbitrarily large [7, p. 3]. In their Proposition 3.6 [7, p. 7] they sum rescaled copies of failing pairs at the separated scales $(k+2)!$ to obtain a pair that fails at every size; Section 3.3 uses separated scales in the same way, but to keep a prescribed set of failures while preserving every success. For tensor-power majorization, Leung and Smolin [8, pp. 1–2] gave counterexamples to the conjecture that conversion of $k$ copies implies conversion of every larger number of copies. Farooq, Fritz, Haapasalo and Tomamichel [9, Corollary 46, p. 57] showed that strict moment inequalities together with strict comparisons of the extreme entries imply majorization of all large tensor powers. By [2, Theorem 1], a bounded pair whose successful set has infinitely many gaps cannot be generic; accordingly our constructions of such sets give both laws the same least and the same greatest log likelihood ratio (Section 3.3). The finite constructions, such as Proposition 9, need no such tie.

We found no earlier classification of the possible sets of successful sample sizes for classical binary experiments or for the two orders on independent sums (arXiv, OpenAlex, Semantic Scholar citers of [2], Crossref, zbMATH Open, TheoremSearch, Zenodo, DataCite, GitHub including pull requests and issues, and the web, searched 28 December 2026). This is not a claim of priority.

![The pair of Proposition 9, computed exactly. (a) For $n=1,\dots,12$, the least value of the lower hinge difference between $P^{\otimes n}$ and $Q^{\otimes n}$ over the interior support knots, multiplied by $45^n$, drawn as its sign times its number of decimal digits: negative (red, failure) exactly at $n=1,3,5$ and positive (blue, success) otherwise, the values for $n\le7$ being those of the table in Section 3.9. (b) The normalized hinge difference at every support knot $k$ (threshold $2^k$, in units of $\log 2$) for $n=3$ (solid) and $n=4$ (dashed), on a symmetric logarithmic scale; at $n=3$ the knot $k=2n=6$ (dotted line) is negative and witnesses failure. Drawn by `paper/figures/make_figures.py`, which recomputes every value by integer polynomial arithmetic and asserts the tabulated minima, the failure pattern through 12, the witness knot $k=2n$ at each failure and the zero values at both outermost knots.](figures/fig1_example.pdf){width=100%}

Figure 1 shows the smallest example. Table 1 compares the results with earlier work.

| Source | Setting | Statement |
|:--|:--|:--|
| Blackwell [1] | experiments | dominance defined through all decision problems |
| Mu, Pomatto, Strack, Tamuz [2, Thm. 1, p. 7; p. 8] | bounded generic binary pairs | large-sample dominance characterized; hence one size iff all large sizes; the characterization fails without genericity; success at 2, failure at 3 (footnote 5) |
| Aubrun, Nechita [7, Ex. 1.4, p. 2] | sums of two-point laws, stochastic order | successful sizes: even numbers and all $n\ge9$ |
| Leung, Smolin [8, pp. 1–2] | tensor-power majorization | conversion of $k$ copies need not give conversion of more copies |
| Badalov [3, Thm. 1] | finite, ratios on a common geometric grid | one size iff all large sizes |
| Zhang, Zhao [4] | finite positive ratios, coincident extremes allowed | criterion by moments and a translation test |
| Zeng [5, Thms. 1–2] | finite binary experiments, any supports; probability vectors | one size iff all large sizes; exact membership criterion |
| Zeng [6, Prop. 5.2] | finite-dimensional noncommuting quantum experiments | every additive submonoid with a positive element occurs |
| Farooq, Fritz, Haapasalo, Tomamichel [9, Cor. 46, p. 57] | strict moment and extreme inequalities | all large tensor powers majorize |
| This paper, Theorem 1 | finite signals | empty or cofinite additive sets, all occur (restriction by [5]) |
| This paper, Theorem 1 | bounded log likelihood ratios; compact support for sums | every additive set, smooth or countable laws |
| This paper, Corollaries 7–8 | tensor powers; three versus two signals | finite classification; universal implications; minimal alphabets |

: Earlier results and the results of this paper. "Additive" means closed under addition; "cofinite" means omitting finitely many positive integers.

# 2. Results

A binary experiment $P=(p,q)$ consists of a probability measure $p$ of signals in the first state and $q$ in the second. Write $P\succeq Q$ if for every prior and every finite menu of actions the optimal expected payoff using $P$ is at least that using $Q$, and put
$$
 S(P,Q)=\{n\ge1:P^{\otimes n}\succeq Q^{\otimes n}\}.
$$
For two compactly supported probability laws $\mu,\nu$ on the line we also consider the sets of $n\ge1$ for which the sum of $n$ independent copies from $\mu$ is stochastically smaller than the sum from $\nu$ (its cumulative distribution function is at least as large at every threshold), and for which it is larger in convex order (equal means, and the expectation of every convex function is at least as large). These sets also use the notation $S$, with the comparison named. A set of positive integers is additive if it is closed under addition; the empty set is allowed. It is cofinite if its complement in the positive integers is finite.

**Theorem 1 (possible sample sizes).** In each of the three comparisons the following hold.

1. With finite signal or outcome sets the possible $S$ are exactly the empty set and the cofinite additive sets. Rational probabilities suffice for realization. For experiments the realizations can have all probabilities positive. The restriction on $S$ holds with arbitrary zero probabilities.
2. With bounded log likelihood ratios in the experimental comparison, or compact support for the two orders on sums, the possible $S$ are all additive sets. One may require either countable supports with at most one accumulation point per law, or smooth densities supported on a common compact interval and strictly positive in its interior. For experiments the observation can be the log likelihood ratio itself. The length of the common interval can be made arbitrarily small.

For example, every even size can succeed while every odd size fails, with smooth densities. This shows that without genericity, dominance at some size and dominance at all large sizes are different orders on bounded binary experiments. The realizations for different comparisons may use different weights. The finite restriction for experiments is Theorem 3 below, due to Zeng [5]; Section 3.4 states it and Sections 3.4–3.6 give a proof, which the continuous criterion of Section 3.8 and the two orders on sums reuse.

**Corollary 7 (prescribed copy counts).** For finite probability vectors $x,y$ of the same length, let $S=\{n\ge1:x^{\otimes n}\prec y^{\otimes n}\}$, where $\prec$ compares descending partial sums using $\le$. The possible sets, over all finite dimensions, are exactly the empty set and the cofinite additive sets. Strictly positive rational vectors suffice. In particular, for a nonempty finite list $G$ of positive integers and a positive integer $k$, success at every $g\in G$ forces success at $k$ for all such pairs if and only if $k$ is a nonnegative integer combination of members of $G$.

**Corollary 8 (three reports versus two).** For any integers $g\ge2$ and $N\ge g$, a pair of positive rational experiments on three and two reports, respectively, can have exactly the multiples of $g$ as successful sizes through $N$. All sufficiently large sizes still succeed. These report counts are minimal for success at some size together with failure at size one among positive finite experiments.

**Proposition 9 (an explicit pair).** The experiments
$$
 P=\begin{pmatrix}8/45&32/45&5/45\\1/27&16/27&10/27\end{pmatrix},
 \qquad Q=\begin{pmatrix}8/15&7/15\\2/9&7/9\end{pmatrix}
$$
(rows are the two states) have successful set $\{2,4\}\cup\{n\ge6\}$, the positive sums of 2 and 7.

Theorem 6 in Section 3.8 gives a further criterion for continuous laws. Table 2 shows how the statements depend on one another.

| Statement | Proved in | Uses |
|:--|:--|:--|
| Threshold criteria, additivity | 3.1 | — |
| Lemma 2 (finite construction) | 3.2 | 3.1 |
| Separated scales, countable rounding | 3.3 | Lemma 2 |
| Theorem 3 (finite experiments, Zeng [5]) | 3.4–3.6 | Lemmas 4, 5 |
| Lemma 4 (finite endpoint) | 3.5 | — |
| Lemma 5 (rates) | 3.6 | — |
| Finite restriction for sums | 3.7 | Lemmas 4, 5 |
| Theorem 1 | 3.2, 3.3, 3.6, 3.7 | all of the above |
| Theorem 6 (separated first signs) | 3.8 | 3.4–3.6 |
| Corollaries 7, 8; Proposition 9 | 3.9 | Theorem 1, Lemma 2, Theorem 3 |

: Proof map.

# 3. Proofs

## 3.1 Thresholds and additivity

Sections 3.2 and 3.3 prove realization. Sections 3.4–3.7 prove the restriction in the finite case and give a test for a prescribed pair of finite experiments. Section 3.8 gives an additional sufficient regularity condition in the continuous case. Section 3.9 treats finite probability vectors under tensor powers.

Use densities with respect to $p+q$ in the next formula, or individual probability masses for discrete experiments. Define
$$
 R_P(t)=\int\min(p,tq),\qquad t>0 .
$$
Then $P\succeq Q$ exactly when $R_P\le R_Q$ pointwise. Indeed, after absorbing prior weights into payoffs the optimal pointwise value is a maximum of linear functions of $p,q$. On $q>0$, divide by $q$ and decompose the resulting convex piecewise linear function of $p/q$ into an affine term and positive multiples of $(p/q-t)_+$, using the jumps of slope. The final slope gives the right value also for $q=0$ after multiplying back. The integrals of the hinges are $1-R_P(t)$. Conversely each hinge is a two-action payoff. For finite output alphabets this order is equivalent to a single stochastic kernel simulating $Q$ from $P$. If the target pair lies outside the compact convex set of pairs obtained by such kernels, a separating linear functional gives a decision problem with output symbols as actions in which reporting the target symbol beats every rule based on $P$.

An analogous hinge criterion for convex order uses the functions $(s-x)_+$ and equality of means. This follows first for piecewise linear convex functions by slope jumps, then for continuous convex functions on the supporting interval by linear interpolation. All finite real-valued convex functions on the line are continuous.

Each order is preserved by adjoining an independent common factor. For experiments condition on the extra signal and use the threshold inequality with a rescaled threshold, with zero-density cases contributing zero. For sums condition on the independent summand. Applying this twice proves additivity of $S$.

Here is a convenient encoding for the construction. Let $D$ have law $\mu$ in state one and law $e^D\mu/M$ in state two, with $M=\int e^D\,d\mu$. Use $\nu$ with the same $M$ for the other experiment. If $Z$ is the sum of $n$ observations, then
$$
 1-R_{P^{\otimes n}}(M^ne^{-s})=\mathbb E_\mu (1-e^{Z-s})_+ .
$$
Throughout, a subscript on this expectation specifies the one-observation law. Success means the left experiment has the larger expectation for every $s$. Equivalently, $e^Z$ for the left experiment is larger in convex order. Hence all three comparisons can use small values of the same sum $Z$ to witness failure.

## 3.2 Prescribing the answers through any finite horizon

Every nonempty additive set $S$ has a finite generating set. Take the least member $a$ and the least positive member in each occupied residue class modulo $a$. Every member is one of these plus a nonnegative multiple of $a$. For $S$ equal to all positive integers use identical laws. Otherwise write $G$ for the finite set of generators, each at least two. Allow $G=\varnothing$ when $S$ is empty.

**Lemma 2 (finite construction).** Given $G$, $N\ge1$ and a spacing $\delta>0$, there is a pair for which every $g\in G$ succeeds and every $n\le N$ outside $S$ fails. It has a common atom at its smallest value, which may also be omitted. Its support locations, in units of $\delta$, depend only on $G,N$ and on which order is used. The loss at each specified failure can be protected against a small independent perturbation as quantified below.

**Proof.** Put
$$
 H=\max(\{2\}\cup G),\quad
 w=(H+1)\max(H,N)+1,\quad R=(H+1)w,\quad K=(H+1)^2.
$$
Let $0<t\le[8(4NH+2)(H+2)^N]^{-1}$ and let $m=t^K$ or $0$. The table gives unnormalized masses at integer locations $j$. The actual value is $\delta j$. Here $\beta=1+\sum_{g\in G}t^g$.

| Law | Location | Mass |
|---|---|---|
| $\mu$ | $0$ | $m$ |
| $\mu$ | $H+1-g$ for each $g\in G\cup\{0\}$ | $t^g$ |
| $\mu$ | $R$ | $d$ |
| $\nu$ | $0$ | $m$ |
| $\nu$ | $H$ | $t$ |
| $\nu$ | $w$ | $d+\beta-t$ |

The common mass is $B=m+\beta+d$. Divide both rows of masses by $B$. For stochastic order put $d=0$. For convex order take $v(j)=j$, and for experiments take $v(j)=e^{\delta j}$. In these two cases set
$$
 d=\frac{\sum_{g\in G\cup\{0\}}t^g[v(w)-v(H+1-g)]-t[v(w)-v(H)]}
 {v(R)-v(w)} .
$$
This is positive. Indeed $v(w)-v(H+1)\ge [v(w)-v(H)]/2$ by convexity and $w\ge H+2$. The formula gives equal expectations of $v$. All masses for experiments are rational if $t$ and $e^\delta$ are rational. For sums one may take integer spacing and rational $t$.

**A generator succeeds.** Fix $g\in G$. Work with unnormalized products since the factor $B^{-g}$ is common. Call the locations below $w$ the early locations. All sums of $g$ early locations are below $w$. The early terms from $\nu$ have sums $jH$ and masses $\binom gj m^{g-j}t^j$ for $0\le j\le g$, with $0^0=1$. We can pay for each by disjoint terms of $\mu$ at no greater sum.

* At zero the masses agree.
* For $1\le j<g$ and $m>0$, take a single ordered word with $j+1$ letters at location $1$ (the generator $H$ supplies it) and the rest at zero. Its sum is $j+1\le jH$. Its mass divided by $m^{g-j}t^j$ is $t^{(H-1)j+H-K}\ge 2^H\ge\binom gj$. If $m=0$ the requested mass is zero.
* At $gH$ take one letter at $H+1-g$ and the other $g-1$ letters at $H+1$. Its mass is $t^g$.

Thus the difference of the two cumulative masses is nonnegative below $w$. In stochastic order all the mass of $\mu$ has already arrived there. Otherwise the difference is nonincreasing from $w$ to just before $R$, because only $\nu$ adds mass. At $R$ and later it is nonpositive since all $\nu$ sums are at most $gw<R$. It therefore has at most one change from positive to negative. Passing from an integer sum $k$ to the increasing coordinate $v(k)$ preserves this sign pattern. In that coordinate the means of the sums after transformation agree, by additivity for $v(k)=k$ and independence for $v(k)=e^{\delta k}$. Integrating the cumulative difference gives the difference of the lower hinges. It starts at zero, increases and then decreases back to zero. This proves success.

**A missing length fails.** Fix $n\le N$ outside $S$. Consider the threshold $(nH+1/2)\delta$. The single word consisting of $n$ copies of location $H$ in $\nu$ has mass $t^n$ before normalization. No late letter can enter a contributing word of $\mu$. For a word using only $H+1-g_i$, its sum is
$$
 n(H+1)-\sum_{i=1}^n g_i .
$$
Equality to $nH$ would express $n$ as a sum of generators. If the word contributes, $\sum_i g_i\ge n+1$, so its mass is at most $t^{n+1}$. For a zero letter its distance below $H+1$ is $H+1$, while its exponent in the mass is $K>H+1$. Hence the same bound applies to words with zero letters. The total contributing mass of $\mu$ is at most
$$
 (H+2)^n t^{n+1}.
 \tag{1}
$$

These estimates also cover an independent nonnegative addition to the sum. Suppose for $\nu$ it is at most $\delta/4$ with probability at least $q>0$. In stochastic order the indicated word then gives at least $qt^n$ in unnormalized units. In convex order its hinge is at least $\delta/4$ on that event, while every hinge from $\mu$ is at most $(nH+1/2)\delta$. In the experimental comparison these bounds are $1-e^{-\delta/4}$ and $1-e^{-(nH+1/2)\delta}$. Their ratio, larger to smaller, is at most $4nH+2$ by concavity. Thus failure is strict whenever
$$
 (4nH+2)(H+2)^nt<q .
 \tag{2}
$$
This holds with $q=1$ for the unperturbed block. It continues to hold for any specified positive $q$ by taking $t$ smaller. This proves the lemma.

For cofinite $S$ with gaps, choose $N$ at least the last gap. Additivity supplies all successes beyond the generators. For the empty set in the finite case take a point mass versus a genuinely dispersed law of the same mean in the relevant coordinate for convex order and experiments. Repeated sums or products keep the strict difference in variance. In stochastic order take two point masses in the wrong order. These observations prove the finite realization assertion.

## 3.3 Keeping every gap on a bounded interval

We now construct the smooth and the countable examples in Theorem 1. Use the same $G$ at every step. If the complement of $S$ is nonempty, list its elements $n_1,n_2,\ldots$, repeating a finite list periodically if needed. Use Lemma 2 with $N_i=n_i$, upper index $R_i$ and $m_i=t_i^K>0$.

### Coincident ends of the supports

We may include a further common unnormalized mass $e_i>0$ at the largest location of either law. It leaves the moment equality intact and adds to the common normalization. In the two convex comparisons the location is $R_i$. At a generator $g$, cumulative differences below $R_i$ in unnormalized units are unchanged. From $R_i$ through $gR_i-1$ they were strictly negative because all right mass had arrived and the word consisting entirely of $R_i$ on the left had yet to arrive. They remain negative for sufficiently small $e_i$ by continuity of finitely many polynomials. At $gR_i$ the difference is zero. In stochastic order add the mass at $w_i$ instead. The differences from $w_i$ to $gw_i-1$ were strictly positive by the same argument with the sides exchanged. Thus all generator comparisons survive, and (1)–(2) still apply because the added location is too late. In particular the two supports now have identical minima and maxima. This adjustment is optional until smoothness on a common interval is requested.

### Separated scales

Fix $u>0$. Independently of all the blocks, add the same noise law on both sides with smooth density supported on $[0,u]$, positive in its interior. For example use a constant multiple of $\exp[-1/(x(u-x))]$ on the interior, extended by zero. Choose the spacings $\delta_i>0$ in sequence so that
$$
 n_1R_1\delta_1<u/16,\qquad
 n_iR_i\delta_i<\delta_{i-1}/(16n_{i-1})\quad(i\ge2).
$$
In particular $\sum_i R_i\delta_i<u$ and
$$
 n_i\sum_{j>i}R_j\delta_j<\delta_i/8
 \tag{3}
$$
by the geometric series bound. At digit $i$, put $q_i=\Pr\{U\le\delta_i/(8n_i)\}^{n_i}>0$, with $U$ distributed as the noise. Choose $t_i$ to satisfy (2) at $n_i$ with $q=q_i$. Now choose the additional mass at the far end as described above.

Let the observation be $X=U+\sum_i\delta_i J_i$, with independent integer digits of the indicated laws, using all left laws or all right laws. For experiments use the two laws of $X$ as the first-state laws and tilt each by $e^X/M$ for the second. The common exponential expectation follows from independence and bounded convergence. For convex order the ordinary means agree.

Every generator comparison survives finite independent sums by conditioning on the other digits. For the experimental comparison, convex order of products of nonnegative variables is preserved by multiplying by a common independent nonnegative factor, again by conditioning. Taking limits preserves the hinge comparisons by bounded convergence. For stochastic order one can first compare expectations of bounded continuous decreasing functions and then approximate each lower half-line indicator from above. This proves success on all of $S$.

At size $n_i$ use the threshold $(n_iH+1/2)\delta_i$. Any positive digit from an earlier block in any of the observations exceeds this threshold on its own. The event that all earlier digits are zero has the same strictly positive probability on both sides, a finite product. Conditional on this event, all later digits together contribute less than $\delta_i/8$ by (3). The sum of the noises is at most $\delta_i/8$ with probability at least $q_i$. Inequality (2) therefore proves failure at $n_i$ for the full pair.

Write $D$ for the sum of the upper endpoints of the digits in actual units. The digit sum has both $0$ and $D$ in its support, by fixing any finite prefix at an extreme and using the bound on the tail. Convolving with the noise gives smooth densities by differentiation under the integral. They are positive throughout $(0,D+u)$ because $D<u$ and the translates of $(0,u)$ by $0,D$ cover this interval. Tilting preserves smoothness and positivity. The log likelihood ratio is $\log M-X$, a common reflected and translated coordinate. We may make $2u$ arbitrarily small. For $S$ all positive integers one can use identical smooth laws.

### Countably many values

Here is a separate reduction that keeps all successes and all prescribed failures. The thresholds $s_i=(n_iH+1/2)\delta_i$ decrease strictly to zero, since $n_iH+1/2<R_i n_i$ and the spacings satisfy the displayed inequalities. Partition the supporting interval at these thresholds, and then into finitely many cells in each successive band. For stochastic order round the left observation down and the right observation up to cell endpoints. In the two convex comparisons use the coordinate $x$ or $e^x$ respectively. Randomize a left observation to its two cell endpoints with its conditional mean equal to the original value in that coordinate. Replace each right cell by its conditional mean in that coordinate. Convert back to $x$ where necessary. Values of zero mass can be ignored.

For sums in stochastic order the changes are favorable pointwise. In the convex comparisons the left law increases and the right law decreases in convex order by Jensen's inequality, with each relevant mean unchanged. Sums, or products in the exponential coordinate, preserve these changes. Hence no successful size is lost.

At $s_i$ only observations in $[0,s_i]$ can affect the test, apart from rounding an observation down to $s_i$ itself. Such an endpoint contributes zero to either hinge. For stochastic order use the event that the sum is **strictly** below $s_i$, which has the same original probability since the laws have densities. This also excludes rounding from above to $s_i$. The strict failure persists if the mesh on $[0,s_i]$ in the $x$ coordinate is sufficiently small. For the hinges use uniform continuity on the compact interval of possible sums. For the indicators, a change requires an original sum within $n_i$ times the mesh of $s_i$, whose probability tends to zero. In the band $[s_{j+1},s_j]$ impose the finitely many mesh bounds for $i\le j$. This meets every requirement at once. There are only countably many resulting values and their only possible accumulation point is zero, or its image under reflection and translation for the log likelihood. Identical discrete laws handle the case without gaps.

## 3.4 A test for a given finite binary pair

For $E=(p,q)$ use only the overlap $I_E=\{p>0,\ q>0\}$. Define
$$
 M_E(a)=\int_{I_E} q(p/q)^a,\qquad
 A_E=M_E(1),\qquad B_E=M_E(0).
$$
The definition at zero uses only the overlap. In particular $1-A_E$ and $1-B_E$ are probabilities of signals that reveal a state with certainty. The risk of a product also uses only the product overlap, so its corresponding moment is $M_E(a)^n$. In each orientation let $b_E$ be the greatest overlap ratio $p/q$, and $m_E$ the total $p$ mass there. Swapping the states in **both** experiments replaces $M_E(a)$ by $M_E(1-a)$.

If $I_P$ is null, every size succeeds. If only $I_Q$ is null, no size succeeds. With nonempty overlaps, equal measures of ratios weighted by $q$ give equivalence and hence success at every size. Conversely these measures are determined by the risks, whose right derivatives at positive prices give their open upper tails. In the remaining cases apply the next theorem.

**Theorem 3 (finite experiments, Zeng [5, Theorem 1]).** For inequivalent finite binary experiments with nonempty overlaps the following are equivalent.

* Some positive sample size succeeds.
* All sufficiently large sample sizes succeed.
* The following moment and endpoint conditions hold.

First require
$$
 M_P(a)<M_Q(a)\qquad(0<a<1).
 \tag{4}
$$
Then in **each** orientation require $A_P\le A_Q$. When $A_P<A_Q$ this completes the requirements in that orientation. When $A_P=A_Q$ additionally require
$$
 M'_P(1)>M'_Q(1),\qquad M_P(a)>M_Q(a)\quad(a>1).
 \tag{5}
$$
In this latter case (5) forces $b_P\ge b_Q$ and, if they coincide, $m_P\ge m_Q$. When both of these are equalities, write $b=b_P=b_Q$ and define
$$
 f(s)=R_Q(be^{-s})-R_P(be^{-s}).
$$
List all strictly positive distances $\log(bq/p)$ from the overlap letters of either experiment, and let $L$ be their maximum. Let $\mathcal D$ be the positive sums of listed distances, with repetitions, that are at most $L$. The endpoint requirement is
$$
 f(s)<0\quad\Longrightarrow\quad f(s-d)>0
 \ \text{for some }d\in\mathcal D,\qquad 0\le s\le L.
 \tag{6}
$$
With no positive distance this requirement is vacuous.

For rational probabilities (6) is a finite rational test. In $u=e^{-s}$ all the translated functions are piecewise affine, with rational coefficients since $e^d$ is a product of rational numbers. Split at every breakpoint and isolated zero on a piece. Test the endpoints and one interior point per remaining interval. The comparisons in (4)–(5) still quantify over real orders. This is a mathematical criterion without a general decision algorithm for those comparisons.

When the states have common support, the moment inequalities and (6) are the criterion of Zhang and Zhao [4]. The change for arbitrary zeros is directional. For example, if $A_P<A_Q$, then a test with very large $t$ already favors $P$ because it gives the smaller overlap risk. Comparing every high moment of the finite ratios in that direction would impose an unwarranted restriction.

### Necessity of the moment conditions

For any successful $n$ put $G(t)=R_{Q^{\otimes n}}(t)-R_{P^{\otimes n}}(t)\ge0$. It is positive on some interval. Otherwise the product ratio measures are identical and their moments coincide. Taking positive $n$th roots identifies all one-copy moments, and hence both ratio measures. For finite support this follows by polynomial interpolation. The same conclusion for support in a compact subinterval of $(0,\infty)$ follows by uniform polynomial approximation.

Letting $t$ grow gives $A_P^n\le A_Q^n$. Apply this also after swapping states. Direct integration for $x>0$ gives
$$
 x^a=a(1-a)\int_0^\infty t^{a-2}\min(x,t)\,dt\qquad(0<a<1).
$$
Thus $M_Q(a)^n-M_P(a)^n$ is strictly positive on this interval. If $A_P=A_Q$, form the overlap call $C_E(t)=A_E-R_E(t)=\int_{I_E}(p-tq)_+$. The product call difference in the direction $P$ minus $Q$ is $G$. Using
$$
 x^a=a(a-1)\int_0^\infty t^{a-2}(x-t)_+\,dt\qquad(a>1)
$$
gives the second inequality of (5). Divide the moment difference by $a-1$ and take $a\downarrow1$. The integral tends to $\int G(t)\,dt/t>0$, since $G(t)=O(t)$ at zero and vanishes for large $t$. The left limit is $n A_P^{n-1}(M'_P(1)-M'_Q(1))$. This proves the first inequality. Finally $M_E(a)=\int_{I_E} p(p/q)^{a-1}$, so first taking $(a-1)$th roots as $a\to\infty$, then dividing by the common maximum to the power $a-1$ in case of equality, proves the endpoint comparisons.

## 3.5 The endpoint calculation

In an orientation with $A_P=A_Q$ and common largest overlap ratio $b$, put the overlap $p$ masses of each experiment at the distances $\log(bq/p)\ge0$. Denote the resulting measures by $U,V$ respectively. At price $b^ne^{-s}$ the difference of product calls is
$$
 F_n(s)=h*(U^{*n}-V^{*n})(s),\qquad h(s)=(1-e^{-s})_+,
 \tag{7}
$$
where $(h*U)(s)=\int h(s-d)\,dU(d)$. Thus $F_1=f$ and $f(s)=0$ for $s\le0$. For $s\ge L$ we have $f(s)=be^{-s}(B_Q-B_P)\ge0$. Swapping states preserves the comparison since $R_{(p,q)}(t)=tR_{(q,p)}(1/t)$.

**Lemma 4 (finite endpoint).** For finitely supported nonnegative measures $U,V$ on $[0,L]$ with atoms at zero, use (7) with any of the three kernels
$$
 (1-e^{-s})_+,\quad s_+,\quad {\bf1}_{s\ge0}.
$$
Assume $f=F_1$ is nonnegative for $s\ge L$ and zero for $s<0$.

* If $U(\{0\})>V(\{0\})$, then $F_n(s)\ge0$ for $s\le\epsilon n$ for some $\epsilon>0$ and all sufficiently large $n$.
* If the two masses there are equal, condition (6) with shifts from the union of the two positive supports is necessary for success at any size. It suffices for the same conclusion on $s\le\epsilon n$.

**Proof.** Write $\eta$ for the smallest positive distance. If there are none, the claims follow by inspection. In the first case the term from the all-zero word of $U$ alone gives $U(\{0\})^n h(s)$. For $s\le\epsilon n$, nonzero contributions of $V$ use at most $\epsilon n/\eta$ positive letters. Their total mass is at most
$$
 e^{\lambda\epsilon n}\left(\int e^{-\lambda d}\,dV(d)\right)^n.
$$
Take $\lambda>0$ large and then $\epsilon>0$ small to make the base less than $U(\{0\})$. Each contribution is multiplied by at most $h(s)$.

In the tied case let $U=m\delta_0+X$ and $V=m\delta_0+Y$. Here $\delta_0$ denotes a unit mass. Factoring the difference of powers and expanding gives
$$
 F_n(s)=\sum_{k=1}^n \binom nk m^{n-k}
 \sum_{p+q=k-1} (X^{*p}*Y^{*q}*f)(s).
 \tag{8}
$$
A zeroth power is a unit mass at zero. If (6) fails at $s$, all shifted terms there are nonpositive, and the first term $nm^{n-1}f(s)$ is negative for every $n$.

Conversely, (6) implies a uniform bound for the positive and negative parts of $f$,
$$
 f_-(r)\le C\sum_{d\in\mathcal D} f_+(r-d) \quad(r\in\mathbb R).
 \tag{9}
$$
For the two continuous kernels, subdivide $[0,L]$ so both sides without $C$ are affine in $e^{-r}$ or $r$ on each piece. A positive numerator requires a positive denominator at each vertex. The maximum of the vertex ratios over positive denominators, enlarged to at least one, suffices by interpolation. For the step kernel there are only finitely many pairs of values. If there are no losses the conclusion is immediate.

To see why (9) suffices, expand $X^{*p}*Y^{*q}$ into ordered words with a marked split, first $p$ letters from $X$ then $q$ from $Y$. Choose one fixed representation of each $d$ by $j_d\ge1$ such positive letters, of weight $w_d>0$ equal to the product of their masses. Prepend its $X$ letters and append its $Y$ letters. For fixed $d$ this map is injective because the new split is recorded. It increases $k$ by $j_d$ and multiplies the coefficient of the word, excluding the final value of $f$, by
$$
 w_d m^{-j_d}\prod_{\ell=1}^{j_d}\frac{n-k-\ell+1}{k+\ell}.
 \tag{10}
$$
At a loss with $s\le\epsilon n$ we have $k\le1+\epsilon n/\eta$. For the finite list of representations choose $\epsilon$ small and then $n$ large so all extensions fit and every ratio (10) is at least $C|\mathcal D|$. This is possible since the lower bound for every factor grows without bound as $\epsilon$ decreases and then $n$ grows. Apply (9) at the residual argument of each losing word. Its loss is at most $1/|\mathcal D|$ times the sum of the extended positive contributions. A positive word is used at most once for each $d$. Summing proves the claim.

For the first kernel the binomial expansion and extension of words follow the finite-ratio arguments of Zhang and Zhao and of Zeng [5, Lemma 4.1]. The other two kernels will control the two orders on sums.

## 3.6 Interior thresholds for binary experiments

We give the argument also for overlap ratios in a compact subset of $(0,\infty)$, using essential extrema. Let $\lambda_E$ be the overlap measure of $x=\log(p/q)$ weighted by $q$. Let $\ell_E,u_E$ be its least and greatest support points, and $\phi_E(a)=\log M_E(a)$. For $t_n=e^{nz_n}$ and $z_n\to z$ define
$$
 K_n=R_{E^{\otimes n}}(t_n),\qquad
 C_n=A_E^n-K_n,\qquad D_n=t_n B_E^n-K_n.
$$
The dependence on $E$ is implicit.

**Lemma 5 (rates).** For each row the upper limit of the logarithm of the quantity divided by $n$ is bounded above by
$$
 \inf_{a\in J}\{\phi_E(a)+(1-a)z\}.
 \tag{11}
$$
It is a limit with equality in the range indicated. We set $\log0=-\infty$.

| Quantity | $J$ | Equality range |
|---|---|---|
| $K_n$ | $[0,1]$ | every finite $z$ |
| $C_n$ | $[1,\infty)$ | $z<u_E$ |
| $D_n$ | $(-\infty,0]$ | $z>\ell_E$ |

**Proof.** Write $S_n$ for the sum of the $n$ log ratios. Against the product of $\lambda_E$, the three integrands are $\min(e^{S_n},t_n)$, $(e^{S_n}-t_n)_+$ and $(t_n-e^{S_n})_+$. Each is at most $e^{aS_n}t_n^{1-a}$ on the indicated interval. This gives (11).

Under the probability measure $e^{ax-\phi_E(a)}d\lambda_E(x)$ the average converges in probability to $v=\phi'_E(a)$ by the variance bound. Restriction to $|S_n/n-v|<\rho$ and then $\rho\downarrow0$ gives a lower exponential rate for $K_n$ of $\phi_E(a)-av+\min(v,z)$. At an interior minimum of (11) we have $v=z$. At $a=0$ a minimizing endpoint gives $v\ge z$, and at $a=1$ it gives $v\le z$. This proves the first row.

For $C_n$ use $v>z$ to get the lower rate $\phi_E(a)+(1-a)v$. Indeed on a sufficiently small neighborhood the integrand is at least $e^{S_n}/2$ for large $n$. A minimum exists at finite $a$ when $z<u_E$, since positive mass above some $z'>z$ gives divergence of the objective at infinity. If the minimum is at $1$ with $v>z$ we are done. If $v=z$, approach the minimizer from larger $a$. The derivative is strictly increasing for a nonconstant law, as its derivative is the tilted variance. A constant law with $z<u_E$ already has $v>z$. For $D_n$ use $v<z$, the bound $t_n/2$ and the rate $\phi_E(a)-av+z$, approaching a minimizer with $v=z$ from smaller $a$. This proves all three rows.

### Completing Theorem 3

Suppose the conditions hold and take a sequence of failures with $n\to\infty$. Pass to a subsequence on which $\log(t_n)/n$ tends to $z$ in the extended real line. For $z=+\infty$ or $-\infty$ the risks are eventually exactly $A_E^n$ or $t_n B_E^n$ respectively, excluding failure.

Write $v_E(a)=\phi'_E(a)$. Consider three cases for finite $z$.

1. If $A_P=A_Q$ and $z>v_Q(1)$, we need $C_{n,P}\ge C_{n,Q}$. For $z<u_P$, minimize (11) for $P$ on $[1,\infty)$. At any minimizer above 1 the objective for $Q$ is strictly smaller by (5). If the minimum is at 1, the values agree there but the derivative for $Q$ is $v_Q(1)-z<0$. Moving right gives a strict advantage again. The rate lower bound for $P$ and upper bound for $Q$ exclude failure. For $z>u_Q$ the right call is eventually zero. The only remaining possibility is $z=u_P=u_Q$. Then $s=n(u_P-z_n)=o(n)$ in (7), and Lemma 4 applies.
2. If $B_P=B_Q$ and $z<v_Q(0)$, exchange states and apply case 1 at $-z$. The swapped log moment is $\phi_E(1-a)$.
3. In all remaining cases minimize (11) for $Q$ on $[0,1]$. An interior minimizer gives a strictly smaller value for $P$ by (4). If the minimum is at 1, either $A_P<A_Q$ or $z\le v_Q(1)<v_P(1)$ by (5) and the exclusion of case 1. In the latter situation move left from 1 for $P$. If the minimum is at 0, either $B_P<B_Q$ or $z\ge v_Q(0)>v_P(0)$, and we can move right for $P$. In every case $K_{n,P}<K_{n,Q}$ eventually.

Thus the assumptions imply eventual success. Necessity of (6) follows from (8), and the other necessary conditions were proved in Section 3.4. This completes the equivalence.

## 3.7 Why finite laws on the line also have only finitely many gaps after any success

Assume one size succeeds. If the two laws differ, their convolution powers at that size differ, since positive roots of moment generating functions recover the one-copy transforms, and compactly supported laws are determined by their moments. In stochastic order we have $m_\mu<m_\nu$ for the means and
$$
 \psi_\mu(a)>\psi_\nu(a)\quad(a<0),\qquad
 \psi_E(a)=\log\mathbb E_E e^{aX}.
 \tag{12}
$$
Indeed the two cumulative functions at the successful size have a strict interval of inequality, so integrating against the derivatives of $x$ and $e^{ax}$ gives the strict comparisons, which pass to one copy. In convex order the means agree, the variances satisfy $\sigma_\mu^2>\sigma_\nu^2$ and (12) holds for every $a\ne0$. Integrate the hinge difference at the successful size against the strictly positive second derivatives of $x^2$ and $e^{ax}$ on the common bounded range and use additivity of variance. The integral representation follows by two integrations of the second derivative, with the affine part cancelling.

Consider an infinite sequence of failures, at thresholds $nz_n$ with $z_n\to z$ passing to a subsequence. The supporting interval bounds the possible $z_n$. Write $\ell_E$ for the lower endpoint of law $E$. We first treat $z<m_\nu$. The relevant quantity is the lower cumulative probability in stochastic order or the lower hinge expectation $\mathbb E(nz_n-S_n)_+$ in convex order. Its upper exponential rate is at most
$$
 \inf_{a\le0}\{\psi_E(a)-az\},
 \tag{13}
$$
with equality as a limit if $z>\ell_E$. To see this, use $e^{a(S_n-nz_n)}$ on the event $S_n\le nz_n$ and allow a factor $O(n)$ for the hinge. Tilt as in Lemma 5. At a tilted mean $v<z$ a fixed small neighborhood contributes a lower rate $\psi_E(a)-av$ for either quantity, since the hinge there is bounded below by a positive multiple of $n$. Use a minimizer at zero or approach a minimizer with $v=z$ from below, exactly as for $D_n$.

Inequality (12) implies $\ell_\mu\le\ell_\nu$ and, if they tie, at least as much mass there for $\mu$. For $z>\ell_\mu$, a minimizing $a<0$ for $\mu$ gives the smaller upper rate for $\nu$ by (12). If the minimizer is zero, move left for $\nu$ since $m_\nu-z>0$. Thus failures are impossible in this range. If $z<\ell_\nu$ the right quantity vanishes eventually. At $z=\ell_\mu=\ell_\nu$ subtract this common endpoint from the observations. Lemma 4 applies to the indicator or linear hinge. The one-copy difference is zero beyond the last distance, and the tied-mass requirement (6) follows from the given successful size by (8).

Reflecting $X$ to $-X$ and interchanging the laws handles $z>m_\mu$ for stochastic order. A strict lower cumulative failure gives a strict reversed upper-tail failure, and one can place the reflected closed threshold just below $-nz_n$ within a gap of the finite product supports, with displacement at most $1/n$. The two ranges cover every $z$ since $m_\mu<m_\nu$. In convex order reflection alone preserves both the order and a hinge failure, because the means agree. Only the common mean remains.

### Convex order near the common mean

Center the laws and reflect on a subsequence if necessary so that $z_n=-b_n$ with $b_n\ge0$, $b_n\to0$. A constant right law is handled by Jensen's inequality. Otherwise $0<\sigma_\nu<\sigma_\mu$. Pass to a subsequence with $\sqrt n b_n$ converging in $[0,\infty]$.

If the limit is finite, say $c$, the lower hinge divided by $\sqrt n$ converges to $\mathbb E(-c-\sigma_E Z)_+$ for a standard normal $Z$. For completeness, the normalized sum has characteristic function
$$
 \left(1-\frac{t^2\sigma_E^2}{2n}+O_t(n^{-3/2})\right)^n\ \longrightarrow\ e^{-t^2\sigma_E^2/2}
$$
by boundedness. Hinge convergence follows directly from $x_+=(|x|+x)/2$ and
$$
 |x|=\frac{\int_0^\infty (1-\cos(tx))t^{-2}\,dt}
 {\int_0^\infty (1-\cos t)t^{-2}\,dt}.
$$
The identity follows by rescaling. The denominator is positive and finite. The expected integrands are bounded by a common constant near zero by bounded second moments, and by $2/t^2$ at infinity. Thus dominated convergence applies, using the Gaussian characteristic function (obtained by integration by parts). The limiting hinge is strictly increasing in $\sigma>0$ since its derivative is the standard normal density at $c/\sigma$.

If $\sqrt n b_n\to\infty$, take $a=-b_n/\sigma_\nu^2$ for the right law. The inequality $y_+\le e^{|a|y}/|a|$ gives
$$
 \mathbb E_\nu(-nb_n-S_n)_+
 \le \frac{\sigma_\nu^2}{b_n}
 \exp\left[-nb_n^2\left(\frac1{2\sigma_\nu^2}+o(1)\right)\right].
$$
For the left law choose a fixed small $\rho>0$ and tilt at $a=-(1+\rho)b_n/\sigma_\mu^2$. Its tilted mean is $-(1+\rho)b_n+O(b_n^2)$ and its variance stays bounded. With tilted probability tending to one, $S_n/n$ lies between $-(1+2\rho)b_n$ and $-(1+\rho/2)b_n$ by the variance bound. The hinge is at least $n\rho b_n/2$ on this event. Undoing the tilt with $e^{n\psi_\mu(a)-aS_n}$ gives a lower bound
$$
 (1-o(1))\,\frac{n\rho b_n}{2}
 \exp\left[-nb_n^2\left(
 \frac{(1+\rho)(1+2\rho)-(1+\rho)^2/2}{\sigma_\mu^2}+o(1)\right)\right].
$$
Both estimates use $\psi_E(a)=\sigma_E^2 a^2/2+O(|a|^3)$. For sufficiently small $\rho$ the displayed left cost is strictly less than $1/(2\sigma_\nu^2)$. The ratio of the lower bound to the upper bound tends to infinity. This excludes the last possible sequence of failures and finishes Theorem 1.

## 3.8 A condition restoring eventual success on a continuum

The following separates the role of an initial sign from that of smoothness. Continue to assume nonempty overlaps and inequivalent binary experiments. Allow the overlap log ratios to range over compact sets. In an orientation with equal $A$ and equal greatest ratio, let $U,V,f$ be as in Section 3.5, using support extrema. Define
$$
 a_+=\inf\{s>0:f(s)>0\},\qquad
 a_-=\inf\{s>0:f(s)<0\},\qquad \inf\varnothing=\infty.
$$

**Theorem 6 (separated first signs).** Suppose in each such tied orientation both distance measures have strictly positive support points arbitrarily close to zero and $a_+\ne a_-$. Then success at one size is equivalent to eventual success. The exact criterion is (4), the two overlap comparisons, (5) whenever the corresponding overlap masses agree, and $a_+<a_-$ in every tied orientation described here.

**Proof.** Section 3.4 proves necessity of the moment conditions. If $a_-<a_+$, choose $s<a_+$ with $f(s)<0$. Factor the difference in (7) as
$$
 F_n(s)=\sum_{p+q=n-1} (U^{*p}*V^{*q}*f)(s).
 \tag{14}
$$
All contributions are nonpositive and there is a strictly negative contribution from sufficiently small shifts by continuity and the support condition. This excludes every size.

Suppose $a_+<a_-$. We prove $F_n(s)\ge0$ for $s\le\epsilon n$ and large $n$ as required by Section 3.6. If there is no loss we are done. Otherwise choose a closed interval $I$ of positive length inside $(0,a_-)$ with $f\ge c>0$ there. All negative residual arguments lie in the compact range $[a_-,L]$, where $L$ is the maximum support point of $U,V$.

Fix one of the two measures $\lambda=U$ or $V$. For each $r\in[a_-,L]$ there is a positive support point $d$ of $\lambda$ and an integer $j\ge1$ such that $r-jd$ belongs to the interior of $I$. Indeed choose $d$ smaller than the length of $I$ and sufficiently small relative to the distance from $I$ to $a_-$. Take an open neighborhood $J$ of $r$, a band $B$ about $d$ of positive $\lambda$ mass, and $\eta>0$ small enough that $B\subset(\eta,\infty)$ and
$$
 r'+\sum_{l=1}^j x_l-\sum_{l=1}^j y_l\in I
 \quad\text{for }r'\in J,\quad 0\le x_l\le\eta,\quad y_l\in B.
 \tag{15}
$$
Use finite covers for both choices of $\lambda$, with a common smaller $\eta$.

In any summand of (14), choose as $\lambda$ the measure occurring in $k\ge(n-1)/2$ positions. Use the product measure for its $n-1$ positions and write $r'=s-\sum d_i$. Let $T_+$ denote the integral of $f_+(r')$ for that summand. Set $D=\lfloor s/\eta\rfloor$ for $s\ge0$. At a loss at least $k-D$ of the chosen positions have values at most $\eta$. For a fixed member $(J,B,j)$ of the cover write $T_J$ for the integral of $f_-(r'){\bf1}_{r'\in J}$.

Mark $j$ of these small positions and replace their values by entries of $B$. Then
$$
 \binom{k-D}{j} T_J
 \le
 \frac{\|f_-\|_\infty\,\lambda([0,\eta])^j}{c\,\lambda(B)^j}
 \binom{D}{j} T_+ .
 \tag{16}
$$
Indeed, for a fixed subset and fixed other positions, if a marked loss is possible then all replacement tuples give $f\ge c$ by (15). Integrating the old and new tuples gives the prefactor. Sum over the subsets. Each loss is counted at least the number of times on the left, and any positive tuple has at most $D$ positions in $B$ since its total distance is at most $s$. This proves (16). Use zero for a binomial coefficient with upper entry smaller than the lower entry.

For $0\le s\le\epsilon n$, choose $\epsilon$ small and then $n$ large. The sum over the finite cover of the right multipliers after division by $\binom{k-D}{j}$ is less than one, since $D\le\epsilon n/\eta$ and every $j\ge1$. Thus each summand of (14) is nonnegative. Negative $s$ give zero. This supplies the endpoint step in Section 3.6 and proves the theorem.

For example, suppose both overlap log-ratio measures have densities real analytic on a neighborhood of the same closed interval, supported on that interval after restriction and positive in the interior. In a tied orientation $f$ is analytic from the right at zero, by integrating its analytic density difference against $1-e^{d-s}$ from $0$ to $s$. If it vanishes on a neighborhood, differentiating twice gives the vanishing of the density difference there ($f''+f'$ is that difference), hence everywhere on the interval by analyticity. That would give equivalence. Otherwise its first nonzero power gives a definite initial sign. Thus success at one size forces eventual success in this analytic class. The smooth examples of Section 3.3 need no such sign.

## 3.9 Tensor powers and the small example

**Proof of Corollary 7.** Use $P=(y,u)$ and $Q=(x,u)$ with the uniform reference vector $u$. A vector $v$ satisfies
$$
 \sum_{i\le j}v_i^\downarrow=\min_{t\ge0}\left(jt+\sum_i(v_i-t)_+\right),\qquad
 \sum_i(v_i-t)_+=\max_j\left(\sum_{i\le j}v_i^\downarrow-jt\right),
$$
where the maximum allows $j=0$. Both identities follow by splitting the list at $t$. Thus the risk comparison is precisely the descending partial-sum test, also after taking powers. Conversely, for the finite rational full-support realizations of Section 3.2, split each signal into equally likely sublabels in the reference state so that the reference law on each side is uniform on the same number of labels. A common denominator of both reference laws suffices. Give each sublabel the same proportion of the original first-state mass. This preserves all ratios and risks at every size. For the empty set one can take a uniform $y$ and a nonuniform positive rational $x$. Theorem 1 proves the classification. For the implication, additivity suffices in one direction. In the other, use Lemma 2 with $N=k$ to force the specified failure.

Leung and Smolin [8, pp. 1–2] already gave a failure at three after success at two. Corollary 7 determines all universal implications between a finite list of successes and one further size. In particular a single success at $g$ forces a given $k$ in all dimensions exactly when $g$ divides $k$. For each fixed pair there is nevertheless a tail of successes once there is one.

**Proof of Corollary 8.** Use $G=\{g\}$, $m=0$ and $e^\delta=2$ in Lemma 2. The left locations are $1,g+1,R$ and the right locations are $g,w$. Eventual success follows from Theorem 3. For minimality, a single report on the right would make every comparison succeed. If the left experiment has at most two reports, a successful power forces the right likelihood-ratio interval inside the left one. Indeed the two endpoint inequalities follow by testing at product extrema in both orientations, then taking $n$th roots. Under the second state the ratios have mean one. A law supported on the two endpoints maximizes every convex expectation at this fixed mean, by the chord inequality. The singleton case gives equal laws. Thus one copy already works.

**Proof of Proposition 9.** In units of $\log 2$ use locations $0,2,4$ for $P$ and $1,3$ for $Q$. Their unnormalized first rows give
$$
 A(z)=8+32z^2+5z^4,\quad B(z)=24z+21z^3,
 \qquad A(1)=B(1)=45,\quad A(2)=B(2)=216 .
$$
At each interior support knot $k$ of the combined powers the relevant lower hinge difference multiplied by $45^n$ is
$$
 \sum_{j<k}(2^k-2^j)[z^j](A(z)^n-B(z)^n).
$$
Between knots the hinge is affine in the cutoff $2^k$. At both outermost knots the difference is zero. The minima over the interior knots are as follows.

| $n$ | Least interior value |
|---:|---:|
| 1 | $-24$ |
| 2 | $192$ |
| 3 | $-308736$ |
| 4 | $12288$ |
| 5 | $-2670034944$ |
| 6 | $786432$ |
| 7 | $6291456$ |

At each failed size the knot $k=2n$ witnesses failure. Success at 2 and 7 gives every remaining size by addition. The program `check.py` expands the two polynomials. The independently written `verify.py` sorts tensor entries by multinomial counts after splitting the reference rows into 27 labels. In units of $1/90$, $x$ has six 8s and twenty-one 2s, while $y$ has one 16, sixteen 4s and ten 1s. These lists have sum 90 before division.

# 4. Verification

The archive contains five standard-library Python programs in `verify/` (Python 3.10 or later). They use exact integer and rational arithmetic and refuse to run under `python3 -O`, since their checks are assertions. Run in `verify/`; total time under 60 seconds on an Apple Silicon Mac (single thread; observed times are in `logs/`).

| Command | Line printed after its checks pass |
|:--|:--|
| `python3 check.py` | `All 300 comparisons and strict gap estimates confirmed.` |
| `python3 verify.py` | `Interior minima [-24, 192, -308736, 12288, -2670034944, 786432, 6291456]` |
| `python3 stress.py` | `Two rational scales, a shared end atom and common noise preserve both strict losses.` |
| `python3 diagnostics.py` | `All 27 patterns through seven match. The four formats and two atom settings give 1512 checks.` |

`check.py` builds the block of Lemma 2 for seven choices of generators and horizons (50 sizes), for each of the three comparisons, with and without the shared initial atom, and decides every size by expanding the integer location polynomials and testing the cumulative or integrated differences at every knot: 300 comparisons, each asserted to agree with membership in the additive set generated, together with the strict margin (2) at each failure. It also checks Proposition 9 through size 7. `verify.py`, written separately, enumerates unordered words with their multinomial counts and compares sorted lists, or integrated sorted lists, by walking both lists through every change of value; it repeats the 300 comparisons and recomputes Proposition 9 from the two probability vectors of 27 entries described in Section 3.9, including the seven tabulated minima. Neither program reads results of the other. `stress.py` checks that deliberately wrong runs fail (four programs under `python3 -O`, and a false prediction of success at size three), that dropping the small weights from a stochastic pair makes size one succeed, that without the earlier shared atom the finer witness at size three of a two-scale instance disappears, five divisibility patterns of Corollary 8 with three and two reports, Proposition 9 recomputed directly from the two probability matrices by the threshold criterion through size 8 (with a corrupted matrix rejected), the output formats of the constructor, and a two-scale exact instance of the construction of Section 3.3 with a shared end atom and common noise, in which both strict losses survive. `diagnostics.py` compares all 128 subsets of $\{1,\dots,7\}$ with the 27 additive patterns they generate and realizes each pattern with the constructor, checked by both implementations in four output formats and two atom settings (1,512 checks). The constructor `realize.py` produces rational examples for given generators and a horizon, for example `python3 realize.py 2 7 --through 7`.

What the code does not check: the finite programs confirm the constructions and examples at the stated sizes. Every general statement, in particular Theorem 1 for all sizes, the infinite constructions of Section 3.3 and Theorems 3 and 6, rests on the proofs in Section 3. The logs in `logs/` come from a fresh unzip of the archive.

# 5. Scope and limits

- The classification concerns which sets of sizes can occur. A complete test of an arbitrary given pair of continuous laws whose gains and losses oscillate near a tied extreme is not given; Theorem 6 covers separated first signs.
- The comparisons (4)–(5) quantify over real orders; no general decision algorithm for them is claimed, even for rational data.
- Theorem 3 is a known theorem of Zeng [5]; its proof is included because the finite restriction, the orders on sums and Theorem 6 reuse its steps.
- The proofs were checked by AI referees and by the author, not by peer review, and are not formalized. Publication priority is not claimed.

# 6. AI disclosure

Text, proofs and code were produced with substantial help from AI systems; the author directed the work.

# References

[1] D. Blackwell, Equivalent comparisons of experiments, *The Annals of Mathematical Statistics* 24 (1953), no. 2, 265–272. doi:10.1214/aoms/1177729032.

[2] X. Mu, L. Pomatto, P. Strack and O. Tamuz, From Blackwell dominance in large samples to Rényi divergences and back again, *Econometrica* 89 (2021), no. 1, 475–506. doi:10.3982/ECTA17548; arXiv:1906.02838v5; page numbers refer to this version.

[3] E. Badalov, Blackwell dominance on a common likelihood-ratio grid, version 1 (2026). doi:10.6084/m9.figshare.35184256.v1.

[4] K. Zhang and M. Zhao, Exact simulation of repeated binary experiments with bounded log likelihood ratios, manuscript (2026), section "When the extreme likelihood ratios agree". <https://github.com/xarryzero/information-retention/blob/f3b8dc6908cab5516b6f4e1185364300005ee6dd/papers/28-BinarySimulation/main.tex>.

[5] C. Zeng, Exact membership and convexity for multiple-copy majorization, manuscript (2026). <https://github.com/Changjian-Zeng/quantum-statistical-experiments-lean4/blob/ca102c797d16d3c5376eb95239b74cff4bc07aae/papers/Paper1.pdf>; also doi:10.5281/zenodo.25693226.

[6] C. Zeng, A unified theory of finite-dimensional quantum statistical experiment conversion, manuscript (2026). <https://github.com/Changjian-Zeng/quantum-statistical-experiments-lean4/blob/ca102c797d16d3c5376eb95239b74cff4bc07aae/papers/Paper3.pdf>; also doi:10.5281/zenodo.25693247.

[7] G. Aubrun and I. Nechita, Stochastic domination for iterated convolutions and catalytic majorization, *Annales de l'Institut Henri Poincaré, Probabilités et Statistiques* 45 (2009), no. 3, 611–625. doi:10.1214/08-AIHP175; arXiv:0707.0211v2; page and example numbers refer to this version.

[8] D. W. Leung and J. A. Smolin, More is not necessarily easier, arXiv:quant-ph/0103158v3 (2001).

[9] M. U. Farooq, T. Fritz, E. Haapasalo and M. Tomamichel, Matrix majorization in large samples, *IEEE Transactions on Information Theory* 70 (2024), no. 5, 3118–3144. doi:10.1109/TIT.2024.3352088; arXiv:2301.07353v2; corollary and page numbers refer to this version.
