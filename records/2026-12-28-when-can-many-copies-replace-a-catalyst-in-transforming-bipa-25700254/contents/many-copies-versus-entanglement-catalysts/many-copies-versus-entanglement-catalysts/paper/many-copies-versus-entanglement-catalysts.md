---
title: "When Can Many Copies Replace a Catalyst in Transforming Bipartite Pure Entangled States? An Exact Criterion for Every Finite-Dimensional Target"
subtitle: "For each bipartite pure target state with $d$ Schmidt coefficients, zeros allowed, a condition on these coefficients characterizes when every input of the same dimension $d$ that can be converted exactly into it with an entanglement catalyst can also be converted by processing enough copies together. This answers a question of Duan, Feng, Li and Ying (2005)"
author: "Aditya Reddy Pullagurla (decomposition.ai)"
date: "28 December 2026 · doi:10.5281/zenodo.25700254 · Preprint, not peer reviewed"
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

By Nielsen's theorem, a bipartite pure state with Schmidt probabilities $x$ can be converted exactly and deterministically into one with Schmidt probabilities $y$ by local operations and classical communication if and only if $x$ is majorized by $y$. Two ways to extend this are to borrow a catalyst $c$ that is returned unchanged ($x\otimes c\prec y\otimes c$) and to convert $n$ copies together ($x^{\otimes n}\prec y^{\otimes n}$). Duan, Feng, Li and Ying showed in 2005 that every input reachable with $n$ copies is reachable with a catalyst, and asked for which targets $y$ the two sets of inputs coincide. We answer this for every probability vector $y$ of every finite length $d$, with repeated entries and zeros allowed. The criterion (Theorem 1) builds at most $d(d-1)$ pairs of lists directly from $y$ and asks whether one of them passes a test made of two strict comparisons of extreme entries and strict sign conditions on a difference of power sums in one real exponent. The two sets coincide exactly when no pair passes. When they coincide, every catalytically reachable input is reachable with every sufficiently large number of copies. When they differ, an input witnessing the difference is obtained by replacing one block of $y$ with a list of two distinct values. The proof separates the dominant growth of the tensor powers, governed by strict moment inequalities, from the boundary thresholds near a tied largest or smallest entry, where an exact convolution identity and a counting argument decide the sign. For the five-dimensional family $y_a\propto(a,50,25,25,1)$ with $a\ge50$, the two sets coincide for integers $50\le a\le71$ and differ for $a\ge72$, and for the input $x_a\propto(a,39,39,12,11)$ with real $a\ge50$ three copies suffice up to $a=625/7$ while no finite number does beyond it. The dimension $d$ is part of the question: appending a zero to the target can change the answer, and the example showing this also contradicts an equivalence stated in a 2025 paper of Lipka-Bartosik and Korzekwa (Section 3.8). Standard-library Python programs check the finite arithmetic of these examples in exact integer and rational arithmetic. The general proof is on paper and was checked by AI referees. Preprint, not peer reviewed.

# 1. Introduction and prior work

For two nonnegative lists of equal length and equal sum, write $x\prec y$ ($x$ is majorized by $y$) if, after sorting both in decreasing order, the sum of the $k$ largest entries of $x$ is at most the sum of the $k$ largest entries of $y$ for every $k$. Nielsen [1] proved that a bipartite pure state with Schmidt probabilities $x$ can be transformed into one with Schmidt probabilities $y$ by local operations and classical communication, exactly and with certainty, if and only if $x\prec y$. Jonathan and Plenio [2] showed that borrowing a further entangled state, the catalyst, and returning it unchanged can make possible a conversion that is otherwise impossible.

![(a) The function $G(t)=C_v(t)-C_u(t)$, where $C_z(t)=\sum_i(z_i-t)_+$, for the blocks $u=(39,39,12,11)$ and $v=(50,25,25,1)$ of Proposition 6, in unnormalized weights; it is negative exactly on $(22,28)$ (hatched). The bars are the threshold windows $[2500/a,50]$ of Lemma 4 for the input $x_a$ at $a=89$ (solid) and $a=90$ (dashed); the inset shows that only the second meets the negative part, which is why three copies work at 89 and no number of copies works at 90. (b) The exact parameter ranges of Corollary 5 and Proposition 6: the catalyst $(3,2)/5$ works for all $a\ge50$, two copies exactly on $[1167/22,2500/31]$, each $n\ge3$ copies exactly for $a\le625/7$, and $T(y_a)=M(y_a)$ for the integers $50\le a\le71$ (filled dots) but not for $a\ge72$ (open dots). Both panels are drawn from exact formulas by `paper/figures/make_figures.py`, which asserts the negative set and peaks of $G$, the window ends $50\cdot50/a$, and the defining equation of each cutoff.](figures/fig1_mechanism.pdf){width=100%}

Fix a probability vector $y$ of length $d$. Sort all lists in decreasing order, allowing ties. The product $x\otimes c$ lists all $x_ic_j$ with multiplicities. Let
$$
\begin{aligned}
 T(y)&=\{x:\ x\otimes c\prec y\otimes c
              \text{ for some finite probability vector }c\},\\
 M(y)&=\{x:\ x^{\otimes n}\prec y^{\otimes n}
              \text{ for some integer }n\ge1\},
\end{aligned}
$$
where $x$ ranges over probability vectors of length $d$. These are the inputs from which $y$ can be reached exactly with a catalyst, and by processing $n$ copies of the input together into $n$ copies of $y$. Duan, Feng, Li and Ying [3, Theorem 1, p. 3] proved that $M(y)\subseteq T(y)$. In Section V of their paper [3, p. 10] they ask for a characterization of the targets $y$ with $T(y)=M(y)$. Feng, Duan and Ying [4, Lemma 2 and Theorem 3, pp. 2–3] gave sufficient conditions under which $M(y)\ne T(y)$. Turgut [5, Theorem 1, p. 2] and Klimesh [6, Theorem 2, p. 4] characterized catalytic majorization of distinct vectors by strict inequalities for power sums and the Shannon entropy, with the nonpositive powers used only after common zeros are removed and the supports have equal size. Farooq, Fritz, Haapasalo and Tomamichel [7, Corollary 46, p. 57] showed that strict versions of these inequalities, together with strict comparisons of the largest and, for equal supports, the smallest entries, imply $x^{\otimes n}\prec y^{\otimes n}$ for all large $n$.

The question is about the remaining cases: inputs that share the largest entry of $y$, or the smallest when the supports have the same size. There the strict comparisons at the extremes fail, catalysis may still work, and the tensor powers may or may not catch up. Theorem 1 below decides, for each $y$, whether some catalytically reachable input is never reachable with copies.

We found no earlier characterization of the targets with $T(y)=M(y)$ (arXiv, OpenAlex, Semantic Scholar and OpenCitations including the works citing [3] and [4], the later papers of the authors of [3], Crossref, zbMATH Open, TheoremSearch, Zenodo, DataCite, GitHub and the web, searched 28 December 2026). This is not a claim of priority.


Figure 1 shows the mechanism of the proof on the example of Section 3.6.

| Source | Setting | Statement |
|:--|:--|:--|
| Nielsen [1] | one copy, no catalyst | exact conversion $x\to y$ if and only if $x\prec y$ |
| Duan, Feng, Li, Ying [3, Thm. 1, p. 3] | all $y$ | $M(y)\subseteq T(y)$; characterization of $T(y)=M(y)$ asked [3, Sec. V, p. 10] |
| Feng, Duan, Ying [4, Lemma 2, Thm. 3, pp. 2–3] | sufficient conditions on $y$ | $M(y)\ne T(y)$ under the stated product inequalities |
| Turgut [5]; Klimesh [6] | catalysis, distinct vectors | $T(y)$ described by strict power-sum and entropy inequalities (nonpositive powers for equal supports, after removing common zeros) |
| Farooq et al. [7, Cor. 46, p. 57] | strict extreme comparisons | strict moment conditions imply $x^{\otimes n}\prec y^{\otimes n}$ for large $n$ |
| Lipka-Bartosik, Korzekwa [8, Sec. III.A, p. 3] | catalysis with input rank larger than target rank | stated: multiple-copy conversion follows; Section 3.8 gives a pair where it does not |
| This paper, Theorem 1 | every $y$ of length $d$, inputs of length $d$, ties and zeros | $T(y)=M(y)$ if and only if no list in (3) passes the test (1)–(2) |
| This paper, Corollary 5 | $y_a\propto(a,50,25,25,1)$, integer $a\ge50$ | $T(y_a)=M(y_a)$ exactly for $a\le71$ |

Table: Known results on catalytic and multiple-copy majorization and the results of this paper.

# 2. Results

## 2.1 The power comparisons

For decreasing nonnegative lists $w,v$ of length $m$ and equal positive sum, write $w\triangleleft v$ if both endpoint inequalities
$$
 w_1<v_1,\qquad w_m>v_m
 \tag{1}
$$
hold and the following signs hold for $F(p)=\sum_{v_i>0}v_i^p-\sum_{w_i>0}w_i^p$:
$$
\begin{array}{lll}
 F(p)>0 & (p>1), & F'(1)>0,\\
 F(p)<0 & (0<p<1),\\
 F(p)>0 & (p<0), & F'(0)<0\quad\text{if }v_m>0.
\end{array} \tag{2}
$$
The entire last line is required only when $v_m>0$. In (1) every entry of $w$ is positive. A common positive scaling preserves the test. The signs in (2) are the strict power and entropy conditions for catalysis, as in [5, Theorem 1, p. 2] and [6, Theorem 2, p. 4]. Every implication used below is proved in Section 3.

## 2.2 Which lists to compare

Write $r$ for the number of positive entries of $y$. If all positive entries are equal, the test list is empty. Otherwise let $l$ be the first index with $y_l<y_1$, and $h$ the last index with $y_h>y_r$. Thus $y_l$ is the second largest distinct positive value and $y_h$ the second smallest. Form the following pairs of a block $v$ and a closed interval $I$.

| End | Indices | Block $v$ | Interval $I$ |
|:--|:--|:--|:--|
| Largest | $l\le i\le r$ | $(y_i,\ldots,y_d)$ | $[y_i y_l/y_1,\ y_i]$ |
| Smallest | $1\le j\le h$ | $(y_1,\ldots,y_j)$ | $[y_j,\ y_j y_h/y_r]$ |

Table: The blocks and intervals tested in (3).

For each such block of length $m$ and sum $S$, and each $1\le k<m$, put
$$
 \begin{aligned}
 C_v(t)&=\sum_i(v_i-t)_+,\quad a_+=\max(a,0),\\
 B&=\min_{t\in I}\{kt+C_v(t)\},\\
 w&=(\underbrace{B/k,\ldots,B/k}_{k},
       \underbrace{(S-B)/(m-k),\ldots,(S-B)/(m-k)}_{m-k}).
 \end{aligned} \tag{3}
$$
The minimum is attained by moving $v_k$ to the closest point of $I$. Discard $B\ge S$. In all remaining tests $w$ is decreasing, since $B$ is at least the sum of the $k$ largest entries of $v$.

## 2.3 Statements

**Theorem 1.** $T(y)=M(y)$ if and only if none of the lists in (3) satisfies $w\triangleleft v$. If the sets coincide, then for every $x\in T(y)$ the conversion $x^{\otimes n}\prec y^{\otimes n}$ holds for all sufficiently large $n$, with the threshold allowed to depend on $x$. Whenever the sets differ, a witness $x\in T(y)$ with $x\notin M(y)$ is obtained by replacing just one block of $y$ with a list having two distinct entries.

The criterion quantifies over neither inputs nor catalysts nor unbounded integers. The open-interval signs in (2) may be checked at the real critical points of $F$ in the indicated intervals, using the endpoint signs and limits. Indeed $F(1)=0$, $F(0)$ is zero or negative, and (1) gives the signs for sufficiently large positive and, when needed, negative exponents. After equal terms are collected, $F'$ is a nonzero sum of at most $m+2$ real exponentials, and a nonzero sum of $s$ exponentials with distinct real exponents has at most $s-1$ distinct real zeros (divide by one exponential, differentiate and apply Rolle's theorem inductively). We make no assertion of a uniform algorithm for exact comparisons at transcendental roots.

For $a\ge50$ put, in weights before normalization,
$$
 u=(39,39,12,11),\qquad v=(50,25,25,1),\qquad
 x_a=(a,u)/(a+101),\qquad y_a=(a,v)/(a+101).
$$

**Corollary 5.** For integers $a\ge50$, $T(y_a)=M(y_a)$ precisely when $a\le71$.

**Proposition 6.** For every real $a\ge50$, the catalyst $(3,2)/5$ enables $x_a\to y_a$, and one copy alone fails. Unaided conversion of $n$ copies works exactly under the following conditions.
$$
\begin{array}{c|c}
 \text{number of copies} & \text{necessary and sufficient condition}\\ \hline
 2 & 1167/22\le a\le 2500/31\\
 \text{each }n\ge3 & a\le625/7 .
\end{array}
$$

Thus three copies work at $a=89$, and at $a=90$ every finite number of copies fails. The two statements have different quantifiers: at $a=72$ some input to $y_{72}$ needs a catalyst whatever the number of copies, while the particular $x_{72}$ works with two copies.

# 3. Proofs

| Statement | Role | Proved in |
|:--|:--|:--|
| Lemma 2 | catalysis gives the strict signs (2), the rank and the extreme comparisons | Section 3.1 |
| Lemma 3 | strict moments give (5) at thresholds away from tied extremes | Section 3.2 |
| Lemma 4 | exact identity (8) at a tied extreme and positivity near it | Section 3.3 |
| Theorem 1 | witness direction: test passes $\Rightarrow$ Lemmas 3, 4 give a witness; converse: Lemmas 2, 3, 4 and the multiplicity count | Section 3.4 |
| Corollary 5 | Theorem 1 applied to $y_a$, integer power table | Section 3.5 |
| Proposition 6 | direct product counts and the expansion (12) | Section 3.6 |

Table: Proof map.

## 3.1 Majorization and strict moments

Let $P_k(z)$ sum the $k$ largest entries, with $P_0=0$. Then
$$
 C_z(t)=\max_k(P_k(z)-kt),\qquad
 P_k(z)=\min_{t\ge0}(kt+C_z(t)).
 \tag{4}
$$
The first maximum includes precisely the positive contributions. In the second formula any $t$ between successive ordered entries $z_{k+1}$ and $z_k$ attains the minimum for $1\le k<m$. Convexity in $t$ proves the rule stated after (3). Thus $x\prec y$ is equivalent to $C_x\le C_y$ on $[0,\infty)$ for equal sums. The same comparison holds using $D_z(t)=\sum_i(t-z_i)_+$ in place of $C_z$, since $D_z(t)-C_z(t)=mt-\sum_i z_i$. This also proves cancellation of a common sublist, and preservation under adjoining a common list or multiplying by a common tensor factor.

For completeness, $M(y)\subseteq T(y)$ follows by taking, for any successful $n$, the concatenation
$$
 c=\bigoplus_{j=0}^{n-1}x^{\otimes j}\otimes y^{\otimes(n-1-j)}
$$
normalized by its sum, where an empty product is $(1)$. The two products with $c$ have common blocks, leaving the comparison at $n$. This is the construction of [3, Theorem 1, p. 3].

**Lemma 2.** Suppose $x\in T(y)$ with $x\ne y$ after sorting. The support size of $x$ is at least that of $y$. The signs in (2) hold for $F(p)=\sum_{y_i>0}y_i^p-\sum_{x_i>0}x_i^p$, using the last line exactly when the support sizes are equal. These conclusions persist on deleting matching entries from both lists. At the first differing entry $x_i<y_i$, and at the last differing entry $x_j>y_j$.

*Proof.* Remove zeros of the catalyst and cancel any identical entries together with their catalyst factors. Majorization of the products gives the support claim by taking the prefix as long as the smaller support. It also compares their largest and smallest entries. After deleting common initial and final segments this gives the two strict endpoint comparisons. The products cannot be permutations of each other, since equality of their power sums for all positive integer powers would give equality of those of the factors after cancelling the catalyst; letting the power grow recovers the largest entry and its multiplicity, then every entry by deletion.

For two distinct ordered lists related by majorization, the sum of a strictly convex function is strictly larger on the majorizing list. To see this, interpolate the function linearly on the distinct entries of both lists. Its successive slope increases are positive, so the interpolant is affine plus a positive combination of $(z-t)_+$ at the interior knots. At least one knot inequality must be strict by (4) and piecewise linearity. Use $z^p$ for $p>1$, $-z^p$ for $0<p<1$, and $z\log z$ with value zero at zero. For equal supports first omit common zeros and also use $z^p$ for $p<0$ and $-\log z$. Power sums multiply under tensor products. The sum of $z\log z$ on products of equal-mass lists with the same normalized catalyst has the same difference as on the lists. The difference of log sums is multiplied by the catalyst length on equal positive supports. This gives every strict sign. $\square$

Products at thresholds separated from the two ends are governed by strict moments (Section 3.2). Thresholds approaching an end may need an additional comparison, even when every strict moment holds (Section 3.3).

## 3.2 Thresholds in the interior

For a probability vector $z$ use only its positive coordinates in
$$
 \phi_z(p)=\log\sum z_i^p,\quad
 L_z=-\log\max z_i,\quad U_z=-\log\min_{z_i>0}z_i,\quad
 H_z=-\phi_z'(1),\quad J_z=-\phi_z'(0).
$$
Write $r_z$ for its support size. Thus $H_z$ is the Shannon entropy and $J_z$ averages the numbers $-\log z_i$ uniformly over the support. The second derivative of $\phi_z$ is their variance under the probabilities proportional to $z_i^p$, so $H_z\le J_z$.

**Lemma 3.** Suppose $r_x\ge r_y$, $\max x\le\max y$, and the signs of Lemma 2 hold, including those at nonpositive exponents when $r_x=r_y$. For any fixed $\epsilon>0$ and all sufficiently large $n$,
$$
 C_{x^{\otimes n}}(e^{-nt})\le C_{y^{\otimes n}}(e^{-nt})
 \tag{5}
$$
throughout $t\ge L_y+\epsilon$, subject also to $t\le U_y-\epsilon$ if $r_x=r_y$.

*Proof.* For $z^{\otimes n}$ restricted to its positive entries $a$ consider three sums at $\tau=e^{-nt}$:
$$
 C=\sum (a-\tau)_+,\qquad
 K=\sum\min(a,\tau),\qquad D=\sum(\tau-a)_+ .
$$
We have $C+K=1$ and $D+K=r_z^n\tau$. If $t_n\to t$ is finite, the limits of $n^{-1}\log$ of these sums, evaluated at $t_n$, are given by
$$
\begin{array}{c|c|c}
\text{sum} & \text{limit, with } f_z(p,t)=\phi_z(p)+(p-1)t
                         &\text{domain}\\ \hline
 C & \inf_{p\ge1}f_z(p,t) & t>L_z\\
 K & \min_{0\le p\le1}f_z(p,t) & \text{all }t\\
 D & \inf_{p\le0}f_z(p,t) & t<U_z .
\end{array} \tag{6}
$$
The right sides always give upper bounds for the corresponding limit superiors, taking $\log 0=-\infty$, since each summand is at most $a^p\tau^{1-p}$ in its indicated range.

For the lower bounds, take any distribution $q$ on the positive coordinates and integer counts adding to $n$ with frequencies tending to $q$. The multinomial coefficient is $\exp(n(H(q)+o(1)))$, where $H(q)=-\sum q_i\log q_i$, by $\log N!=N\log N-N+O(\log(N+2))$ from integral comparison. Each resulting product is $\exp(-n(s(q)+o(1)))$, with $s(q)=-\sum q_i\log z_i$. This gives rates at least $H(q)-s(q)$ for $C$ if $s(q)<t$, $H(q)-t$ for $D$ if $s(q)>t$, and $H(q)-\max(s(q),t)$ for $K$. For $C$ or $D$, equality $s(q)=t$ is allowed by continuity, mixing first with a point mass strictly on the needed side, which is available on the stated domain.

The infimum in each stated domain is attained at a finite $p$ because $f_z$ tends to infinity at any unbounded end of the indicated range. Take $q_i=z_i^p/\sum z_j^p$ at a minimizer. Then $H(q)=\phi_z(p)+p\,s(q)$ and $\partial_p f_z=t-s(q)$. At an interior minimum $s(q)=t$. At a boundary, $p=1$ for $C$ gives $s(q)\le t$, and $p=0$ for $D$ gives $s(q)\ge t$. For $K$, $p=0$ gives $s(q)\le t$ and $p=1$ gives $s(q)\ge t$. Substitution gives (6).

Now $H_x>H_y$, and if the ranks agree $J_x<J_y$. Compare limits along any sequence of thresholds in the stated range with $t_n\to t$.

* If $t<H_x$, compare $C$. At a minimizing $p$ for $y$, an exponent above 1 gives a strictly smaller upper bound for $x$. If $p=1$, then $\partial_p f_x(1,t)=t-H_x<0$, so moving right from 1 gives a strict improvement for $x$.
* If the ranks agree and $t>J_x$, compare $D$. At a minimizing $p$ for $y$, a negative exponent gives a strictly smaller upper bound for $x$. If $p=0$, then $\phi_x(0)=\phi_y(0)$ and $\partial_p f_x(0,t)=t-J_x>0$, so moving left gives the strict comparison.
* In the remaining range $t\ge H_x$ and, for equal ranks, $t\le J_x$. Compare $K$ at a minimizer for $x$. An interior exponent gives a strictly smaller upper bound for $y$. At 1 use $t>H_y$ and move left for $y$. At 0 either $r_y<r_x$ gives strictness directly, or $t<J_y$ permits a move right for $y$.

In each case the strict rate gap implies (5) eventually along that sequence. If there were infinitely many violations, a bounded subsequence of their $t_n$ would have a convergent subsequence. Unbounded $t_n$ can matter only for $r_x>r_y$, and then $K_x=r_x^n\tau>r_y^n\tau\ge K_y$ as soon as $t_n>U_x$. This proves the uniform assertion. $\square$

The strict-endpoint consequence is already in [7, Corollary 46, p. 57]: in our notation, (1) and (2) imply $w^{\otimes n}\prec v^{\otimes n}$ for every sufficiently large $n$ after normalizing both lists by their common sum. Indeed the upper end omitted from (5) has $C_w=0$ at the product threshold for small enough $\epsilon$, and the lower end in the equal-rank case has $D_w=0$. Here and below such equalities at a product threshold refer to the sums on the corresponding tensor powers.

*Openness.* The conditions (1) and (2) for $w$ with $v$ fixed persist under sufficiently small equal-sum perturbations of $w$. The strict extremal comparisons give the required signs uniformly for $p$ sufficiently large in magnitude, on the negative side only if $v_m>0$. For instance $\sum w_i^p\le m w_1^p<v_1^p$ for all sufficiently large positive $p$, uniformly in a small neighbourhood. Near 1 use the strict derivative and the fixed sum. Near 0 use the strict derivative if $v_m>0$ and the strict rank difference otherwise. On the remaining compact sets use continuity.

## 3.3 What survives at a tied extreme

Consider a pair $x,y$ with first and last changes $x_i<y_i$ and $x_j>y_j$. Define
$$
 A=y_i,\qquad B_0=y_j,\qquad G(t)=C_y(t)-C_x(t)=D_y(t)-D_x(t).
$$
Then $B_0<A$, and $G$ vanishes outside $(B_0,A)$. If $G(t)\le0$ with $B_0<t<A$, then necessarily
$$
 x_j<t<x_i. \tag{7}
$$
Indeed, cancel all matching outer entries. If $t\le x_j$, the changed block contributes nothing to $D_x$ and a positive term to $D_y$. If $t\ge x_i$, use $C_y$ and $C_x$ in the same way.

**Lemma 4.** Suppose the largest entries are equal with the same multiplicity $m_0$; let $b=y_1$ and $q=y_l/b$ be the ratio to the next distinct value. At the other end suppose instead that the ranks agree, the smallest positive entries are equal with the same multiplicity $m_0$ and common zeros have been deleted; in this case put $b=y_r$ and $q=y_h/b$. Consider either case separately. For a nonidentical pair with the stated first and last changes, $q$ exists. Let $I$ be $[Aq,A]$ at the upper end or $[B_0,B_0q]$ at the lower end. Then
$$
 C_{y^{\otimes n}}(b^{n-1}t)-C_{x^{\otimes n}}(b^{n-1}t)
     = n(m_0 b)^{n-1}G(t)
     \qquad (t\in I,\ n\ge1). \tag{8}
$$
If $G>0$ throughout $I\cap(B_0,A)$, then for some $\epsilon>0$ and all sufficiently large $n$ the left side is nonnegative at every product threshold $b^n e^{-s}$ at the upper end, or $b^n e^s$ at the lower end, for $0\le s\le\epsilon n$.

*Proof.* Use $\sigma=-1$ for the upper end and $+1$ for the lower. Divide all coordinates by $b$. For each positive entry $z$ of either scaled list put mass $z$ at the distance $\sigma\log z$. Denote these two finite measures by $\mu_x,\mu_y$. Both have mass $m_0$ at zero. Write $\mu_x=m_0\delta_0+X$ and $\mu_y=m_0\delta_0+Y$. All atoms of $X,Y$ are at least $\delta=|\log q|>0$ away from zero and $Y$ has an atom at $\delta$; this follows from the directions of the first and last changes. The next distinct value exists since there is a first change past the tied top, or a last change before the tied bottom.

Let $g(s)=G(b e^{\sigma s})/b$. Let $a$ be $\log(b/A)$ at the upper end or $\log(B_0/b)$ at the lower. Thus $g=0$ on $(-\infty,a]$. Product distributions convolve in these coordinates: when a list is multiplied by $z>0$, the contribution at threshold $\tau$ is $z$ times its contribution at $\tau/z$, using $C$ above and $D$ below. Zero coordinates contribute nothing to $C$ and have already been removed when using $D$. Expanding by the number of nonextreme letters, then telescoping the difference of convolution powers, gives the following exact difference at threshold $b^n e^{\sigma s}$, divided by $b^n$:
$$
 \sum_{k=1}^n {n\choose k} m_0^{n-k}
 \sum_{p=0}^{k-1} \big(Y^{*p}*X^{*(k-1-p)}*g\big)(s).
 \tag{9}
$$
Here $(\nu*g)(s)=\int g(s-u)\,d\nu(u)$ and a zeroth convolution power is $\delta_0$. To see the telescoping directly, replace each of the $k$ nonextreme factors in turn; a replacement contributes $g$ because the removed extreme letters were identical. For $a\le s\le a+\delta$, every summand with $k\ge2$ vanishes. Restoring the scale gives (8).

If $g$ never takes negative values, (9) proves the remaining assertion. Otherwise the arguments where $g$ is negative are bounded above. At the upper end, below every positive coordinate $G(t)=(r_x-r_y)t\ge0$ if $r_x\ge r_y$; this rank inequality follows from the last change $x_j>y_j$ and agreement thereafter. At the lower end $G(t)=0$ past the largest coordinate. A negative value must occur strictly after $a+\delta$ under the positivity hypothesis, because $G$ vanishes once the opposite end of its active interval is reached. Choose $\eta>0$ so small that
$$
 g\ge c>0\text{ on }[a+\eta,a+\delta+\eta],\qquad
 g\ge0\text{ on }(-\infty,a+\delta+\eta].
 \tag{10}
$$
This uses continuity. Let $M_0$ bound $|g|$ on its negative set.

Expand (9) as a sum over ordered letters, counting repeated entries separately. A negative contribution has a word of $p$ letters from $Y$ followed by $k-1-p$ from $X$, of total distance $u$, with $g(s-u)<0$. Choose a positive integer $j'$ so that $s-u-j'\delta$ lies in the interval in (10). A uniform bound $j'\le J$ exists by the upper bound on arguments where $g$ is negative. Prepend $j'$ copies of a specified letter of $Y$ at distance $\delta$, of mass $q$. This gives a positive contribution with indices $(k+j',p+j')$. For fixed $j'$ this assignment is injective, by deleting those letters, so any positive contribution is used at most $J$ times.

For $s\le\epsilon n$ the negative terms satisfy $(k-1)\delta\le u\le s$, hence $k\le1+\epsilon n/\delta$. The ratio of the positive contribution to the absolute value of the negative one is at least
$$
 \frac{c}{M_0}
 \left(\frac{q}{m_0}\right)^{j'}
 \prod_{h'=1}^{j'}\frac{n-k-h'+1}{k+h'} .
 \tag{11}
$$
For each $1\le j'\le J$ this exceeds $J$ uniformly if $\epsilon$ is small enough and then $n$ large enough. Indeed every quotient is at least $(n-k-J)/(k+J)$, and this bound can be made arbitrarily large, also ensuring $k+J\le n$. Summing with the multiplicity bound proves nonnegativity. $\square$

If the extreme value ties but its multiplicity differs, no extra interval test is needed for $x\in T(y)$. The multiplicity $m_x$ of that value in $x$ is smaller than the multiplicity $m_y$ in $y$ by Lemma 2. At the upper end, for $\tau=b^n e^{-s}$ the $m_y^n$ extreme products alone give $C_{y^{\otimes n}}\ge m_y^n(b^n-\tau)$, while each contributing product of $x$ gives at most $b^n-\tau$. At the lower end with equal ranks use $D$ instead and replace the difference by $\tau-b^n$. If $x$ has any nonextreme positive letter, let $\delta_x$ be its least positive log distance. The number of contributing products of $x$ at $0\le s\le\epsilon n$ is bounded by
$$
 \sum_{k\le\epsilon n/\delta_x} {n\choose k} m_x^{n-k} d^k
 \ \le\ \big[z^{-\epsilon/\delta_x}(m_x+dz)\big]^n
 \quad (0<z<1).
$$
Choose $z$ small, then $\epsilon$ small, making the bracket less than $m_y$. If no such nonextreme letter exists, $m_x^n$ already bounds the count. Beyond the extreme the comparison is automatic. Strictly different extreme values are covered directly as after Lemma 3.

## 3.4 Proof of Theorem 1

*A passing test gives a witness.* Suppose that one of the tests gives $w\triangleleft v$. Increase $B$ in the formula for $w$ by a sufficiently small positive amount, and call the new list $w'$. By openness, $w'\triangleleft v$. Lemma 3 and the strict endpoints imply multiple-copy majorization on this block, and hence a catalyst by Section 3.1. Set $x$ equal to $y$ outside the block and to $w'$ inside it. The same catalyst works for $x,y$. The blocks stay in sorted order by (1).

Let $t$ minimize (3). By (4), $C_{w'}(t)\ge P_k(w')-kt>B-kt=C_v(t)$. Thus $G(t)<0$. In an upper test all maximal entries of $y$ remain fixed, the first change is at $i$ and $A=y_i$. In a lower test all zeros and all smallest positive entries stay fixed, the ranks agree, the last change is at $j$ and $B_0=y_j$. The interval in (8) is exactly the tested interval. Consequently $x\notin M(y)$, since every tensor power violates the threshold inequality. This proves the witness assertion.

*No passing test gives equality.* Suppose none of the tests gives $w\triangleleft v$. Take $x\in T(y)$ different from $y$, and let $i,j,A,B_0$ be as in Section 3.3. In each tied case of Lemma 4, use the corresponding block in the table of Section 2.2, and write $u$ for the same block of $x$. In an upper test the removed prefix matches; in a lower test the removed suffix matches. Thus the sums on $u,v$ agree, the catalyst still works by cancellation, and the difference $G=C_v-C_u$ is unchanged.

If $G(t)\le0$ for some $t\in I\cap(B_0,A)$, let $k$ count the entries of $u$ strictly above $t$. Both groups are nonempty by (7). In particular
$$
 B\le kt+C_v(t)\le kt+C_u(t)=P_k(u).
$$
The first group contains $x_i<y_i$ and the last contains $x_j>y_j$. Their means are therefore strictly below $v_1$ and strictly above $v_m$, respectively. In particular $B<S$. The list $w$ in (3) satisfies (1) and $w\prec u$. For the latter, the graph of the ordered prefix sums of $u$ is concave; its value at $k$ is at least $B$, so it lies above the two segments joining $(0,0),(k,B),(m,S)$. Thus $w$ is catalytically majorized by $v$ with the same catalyst. The strict signs (2) follow from Lemma 2, giving a passing test, a contradiction.

This proves strict positivity of $G$ on every required interval inside $(B_0,A)$. Lemma 4 and the multiplicity argument after it supply both end comparisons, with the lower end needed only for equal ranks. If the positive entries of $y$ are all equal, a nonidentical pair cannot have either tied case with equal multiplicities, and the test list is indeed empty. Choose a common sufficiently small $\epsilon$ in the two end arguments. Lemma 3 covers every remaining threshold. Thus $x^{\otimes n}\prec y^{\otimes n}$ for all sufficiently large $n$. This proves Theorem 1. $\square$

The universal quantifier over $x$ matters. A zero of $G$ inside the interval may be harmless for one particular input. The replacement in (3) and the small increase of $B$ produce a possibly different input with a strict obstruction. The theorem classifies targets; deciding multiple-copy conversion for an arbitrary prescribed pair is a separate question outside its scope.

## 3.5 Proof of Corollary 5

For any test, $B\ge P_k(v)$ for the block $v$ implies that (1) requires the $k$th entry of the block to be below its largest entry and the $(k+1)$st to be above its smallest. This requires a block of length at least four and $2\le k\le m-2$. The lower block of length four ends in two copies of 25, so it is excluded. For $a=50$ the tied maxima preclude a four-entry upper block. For $a>50$ the sole remaining possibility is the block $v=(50,25,25,1)$ with $k=2$. Formula (3) gives
$$
 B=50+\max(25,2500/a),\qquad w=(B/2,B/2,(101-B)/2,(101-B)/2).
$$
For $50<a\le71$, the sum of squares of $w$ is at least its value at $a=71$, which is greater than $3751=\sum v_i^2$, so the sign of $F(2)$ in (2) fails. For $a\ge72$, $B$ is nonincreasing and at least 75, so $w$ is majorized by its value at 72 and (1) continues to hold once it holds at 72. It therefore suffices to check $a=72$ by the strict convex inequalities of Section 3.1.

At $a=72$ divide both lists by 50. The two entries of the flattened list are $61/72$ and $293/1800$, each twice; they satisfy (1). Write
$$
 f(p)=1+2(1/2)^p+(1/50)^p-2(61/72)^p-2(293/1800)^p.
$$
Its derivative has at most three real zeros by the exponential argument after Theorem 1. We have $f(0)=f(1)=0$, $f(0.5)<0$, and
$$
 f(1.5)>f(2.28)>f(2.30)<f(2.31).
$$
The mean value theorem therefore gives derivative signs $-,+,+,-,-,+$ at points in the successive intervals cut out by $0,0.5,1,1.5,2.28,2.30,2.31$. Thus the derivative has exactly one zero in each of $(0,1)$, $(1,2.28)$, $(2.28,2.31)$ and none elsewhere. On the last interval
$$
 f(p)\ge 1+2(1/2)^{2.31}-2(61/72)^{2.28}-2(293/1800)^{2.28}>0 .
$$
This proves all signs (2), including the derivatives at 0 and 1.

The entries of Table 4 are the floors of $10^8 z^{k/100}$. Each integer $N$ in the table is certified by $N^{100}\le 10^{800}z^k<(N+1)^{100}$. Substituting these rational bounds gives the strict signs above. The programs `check.py` (integer bisection) and `verify.py` (direct inequalities) check the table independently. $\square$

| $k$ | $1/2$ | $1/50$ | $61/72$ | $293/1800$ |
|---:|---:|---:|---:|---:|
| 50 | 70710678 | 14142135 | 92044675 | 40345728 |
| 150 | 35355339 | 282842 | 77982294 | 6567387 |
| 228 | 20589775 | 13376 | 68522615 | 1593811 |
| 230 | 20306309 | 12369 | 68295781 | 1536981 |
| 231 | 20166043 | 11895 | 68182646 | 1509331 |

Table: Floors of $10^8z^{k/100}$ used in the proof of Corollary 5, each certified by integer powers.

## 3.6 Proof of Proposition 6

The common entry $a$ cancels from the catalyst comparison. The successive prefix differences of $v\otimes(3,2)$ minus $u\otimes(3,2)$ are $33,16,13,10,24,41,20,0$, all nonnegative. Without the catalyst, $39+39=78>75=50+25$ gives the one-copy failure.

Put $g_l(t)=C_{v^{\otimes l}}(t)-C_{u^{\otimes l}}(t)$. The only negative interval of $g_1$ is $(22,28)$, where $g_1(t)=-\min(t-22,28-t)$ (Figure 1a). For $l=2,3$ one has $g_l\ge0$ by direct comparison of the sorted lists of 16 and 64 products, respectively; both programs check this. Writing each integer $l\ge2$ as a sum of twos and threes and tensoring the inequalities gives $g_l\ge0$ for every $l\ge2$.

For the unnormalized full lists at threshold $a^{n-1}t$, grouping by the $l$ entries other than the distinguished common letter $a$ gives the difference
$$
 \sum_{l=1}^n {n\choose l}a^{n-l} g_l(a^{l-1}t).
 \tag{12}
$$
Only the $l=1$ term can be negative, so it suffices to consider $22<t<28$. Put $s=at$ and $D=\min(s-22a,28a-s)>0$. The sum of the first two terms of (12) is
$$
 n a^{n-2}\big((n-1)g_2(s)/2-D\big).
$$
Here $s>1100$, and counting products above $s$ gives
$$
 g_2(s)=
 \begin{cases}
 1416-s &1100\le s\le1250,\\
 3s-3584 &1250\le s\le1521,\\
 2500-s &1521\le s\le2500,\\
 0 &s\ge2500.
 \end{cases}
$$

For $a\le625/7$ and $s\le1521$, $g_2(s)\ge 3s/25\ge D$. The first comparison follows from the two linear pieces and the second from $D=s\min(1-22/t,28/t-1)$. For $s\ge1521$ use $D\le28a-s\le2500-s$. This proves success for every $n\ge3$. If $a>625/7$, take $\max(22,2500/a)<t<28$. Then $a^{l-1}t>50^l$ for $l\ge2$, so the negative term in (12) stands alone for every $n$.

For two copies we need $g_2(s)\ge2D$. Up to $1521$ the difference is at least $g_2(s)-2s+44a\ge44a-2334$, with the last minimum at $1250$. Above $1521$ use $s+2D\le31a$ and $g_2(s)\ge2500-s$. This gives both sufficient bounds. For $50\le a<1167/22$ take $s=1250$, giving difference $44a-2334<0$. For $a>2500/31$ take $s=25a$, giving $\max(2500-25a,0)-6a<0$. $\square$

In the language of Lemma 4: at the threshold window $[2500/a,50]$, only products with at most one weight other than $a$ contribute, and their deficit is the positive multiple $n a^{n-1}$ of the one-copy deficit $g_1$. The window meets the negative part $(22,28)$ exactly when $2500/a<28$, that is $a>625/7$ (Figure 1a).

## 3.7 Relation to the cited results

Feng, Duan and Ying [4, Lemma 2 and Theorem 3, pp. 2–3] give sufficient conditions for $M(y)\ne T(y)$. Their obstruction already uses the product of an extreme coordinate with another large coordinate against the square of the next distinct value. For $a>50$ their displayed upper-end condition in [4, Theorem 3] on $y_a$ requires $25a\ge50^2$, so it applies from $a=100$, while Corollary 5 gives $M(y_a)\ne T(y_a)$ from $a=72$. The interval in (8) tracks the first changed coordinate, and the counting argument of Section 3.3 controls the other product thresholds by their multiplicities. The reduction in Section 3.4 then decides equality through (3).

Farooq, Fritz, Haapasalo and Tomamichel [7, Appendix B.1, pp. 50–51] distinguish the sets of achievable distributions from their closures. Their [7, Corollary 46, p. 57] implies eventual majorization under the strict endpoint and moment conditions, in both support cases; its strict comparisons at infinite order exclude a tied maximum and, for equal supports, a tied minimum. Lemma 3 keeps the interior estimate when these endpoints tie, and Lemma 4 treats the omitted thresholds. Here the input and output have the same fixed length, and Theorem 1 concerns equality of the exact sets.

## 3.8 The dimension is part of the question

In unnormalized weights let $y=(20,10,5,5)$, of length $d=4$. Here $r=4$, $y_l=10$ and $y_h=10$, so the blocks of Section 2.2 are $(10,5,5)$, $(5,5)$ and $(5)$ at the upper end and $(20)$ and $(20,10)$ at the lower end. For $(10,5,5)$ with $I=[5,10]$, $k=1$ gives $B=10$ and $w=v$, and $k=2$ gives $B=15$ and $w=(15/2,15/2,5)$, whose last entry is not above $5$. The block $(5,5)$ has equal entries, and for $(20,10)$ with $I=[10,20]$ and $k=1$ one gets $B=20$ and $w=v$. No test satisfies (1), so $T(y)=M(y)$ by Theorem 1.

Now append a zero: $y'=(20,10,5,5,0)$, $d=5$, and $x=(20,8,8,2,2)$. With the catalyst $(3,2)$ the prefix sums of $x\otimes c$ never exceed those of $y'\otimes c$ (they tie at lengths 1, 2, 6 and 10; checked by `stress.py`), so $x\in T(y')$. At the upper end the first change is at the second entry, $A=10$, $b=20$, $q=1/2$ and $I=[5,10]$, and $G(5)=C_{y'}(5)-C_x(5)=20-21=-1$. By (8), the difference at the threshold $5\cdot20^{n-1}$ equals $-n\,20^{n-1}<0$ for every $n$, so $x\notin M(y')$. Thus $T(y')\ne M(y')$ although $T(y)=M(y)$.

Lipka-Bartosik and Korzekwa [8, Section III.A, p. 3] state that catalytic conversion implies the strict Rényi entropy inequalities $H_\alpha(\psi)>H_\alpha(\phi)$ for $\alpha\in[-\infty,0)\cup(0,\infty]$ [8, Eq. (17)], and conclude that whenever a catalytic transformation exists with $H_0(\psi)>H_0(\phi)$, that is, with input Schmidt rank larger than target Schmidt rank, an exact multiple-copy transformation also exists. The pair $x,y'$ above has ranks $5>4$, a catalytic transformation, and no multiple-copy transformation. For this pair the largest Schmidt coefficients are equal, so $H_\infty(\psi)=H_\infty(\phi)$ and the strict inequality of [8, Eq. (17)] fails at $\alpha=\infty$. When the largest coefficients differ, catalysis does give the strict inequality at $\alpha=\infty$ by Lemma 2, and then, under the rank hypothesis $H_0(\psi)>H_0(\phi)$, the conclusion of [8] agrees with [7, Corollary 46] and Lemma 3.

# 4. Verification

The archive's `verify/` folder holds three Python programs (Python 3.10 or later, standard library only, exact integer and rational arithmetic). Each refuses to run under `python3 -O`. Total time: under 30 seconds on an Apple Silicon Mac (single thread; observed times are in `logs/`).

- `check.py` builds tensor powers as multisets of integer products. It checks the identity (8) through 9 copies on six pairs, with a tied largest entry (single and repeated) and a tied smallest entry, at one threshold in each window, checks the copy tests of Proposition 6 for 60 exact parameter values through 8 copies, and recomputes Table 4 by integer bisection. The parameter values are the integers $50,\ldots,100$ together with the three stated cutoffs and the points $1/1000$ on either side of each; the cutoffs themselves come from the proof, and the program confirms that the conversions switch exactly there on this grid and that each cutoff is the root of its defining equation. Its output includes `Exact thresholds 1167/22 2500/31 625/7`
- `verify.py` is written separately and shares no code with `check.py`. It enumerates and sorts the product lists explicitly, compares all prefix sums of the two- and three-fold powers of the blocks $u,v$, checks the catalyst and the copy counts on both sides of each cutoff, scans all twelve candidate block and $k$ choices of (3) for $a=71$ and $a=72$ (asserting that all twelve are examined) with the necessary condition $F(2)>0$, and checks each entry of Table 4 by the integer inequalities $N^{100}\le 10^{800}z^k<(N+1)^{100}$. Last line: `Both target scans and the 20 separate power enclosures agree.`
- `stress.py` checks that a wider window, a shifted cutoff, a missing multiplicity factor $m_0$, an altered table entry and a changed ratio each make `check.py` or `verify.py` fail, and that all three programs refuse `-O` (8 rejected runs in all: five corruptions and three optimized runs). It also checks the identity (8), at two and three copies, for every pair of ordered lists of length five with entries $0,\ldots,5$, equal sums and opposite first and last changes that has a tied end of equal multiplicity, at two thresholds in the window of each eligible end (268 tied largest and 94 tied smallest ends, six pairs having both; 536 and 188 tests, both counts asserted); these test the identity, not its sign. Finally it checks the example of Section 3.8: the catalyst works and the deficit at threshold $5\cdot20^{n-1}$ is $-n\,20^{n-1}$ for $n=1,\ldots,6$. Last line: `Padded target (20,10,5,5,0): catalyst (3,2) works; deficit -n*20^(n-1) at threshold 5*20^(n-1) for n = 1..6.`

The programs check the finite arithmetic of Corollary 5 and Proposition 6 and test the identity (8) on small cases. They do not check Lemmas 2–4 or Theorem 1 in general; those rest on the proofs in Section 3. Logs from a fresh unzip are in `logs/`.

# 5. Scope and limits

- Theorem 1 concerns exact, deterministic conversion of pure states with input and output of the same length $d$, catalysts returned unchanged and uncorrelated, and finitely many copies. Approximate or correlated catalysis and asymptotic rates are not treated.
- The answer depends on the fixed dimension $d$ (Section 3.8).
- The criterion is analytic: the signs in (2) depend on one real exponent. We give no algorithm for deciding them exactly in general.
- Deciding whether $x^{\otimes n}\prec y^{\otimes n}$ for some $n$, for one given pair $x,y$, is not addressed.
- The proofs are written on paper and were checked by AI referees. They have not been peer reviewed or formalised.

# 6. AI disclosure

Text, proofs and code were produced with substantial help from AI systems; the author directed the work.

# References

[1] M. A. Nielsen, Conditions for a class of entanglement transformations, *Physical Review Letters* 83 (1999) 436. doi:10.1103/PhysRevLett.83.436.

[2] D. Jonathan and M. B. Plenio, Entanglement-assisted local manipulation of pure quantum states, *Physical Review Letters* 83 (1999) 3566. doi:10.1103/PhysRevLett.83.3566.

[3] R. Duan, Y. Feng, X. Li and M. Ying, Multiple-copy entanglement transformation and entanglement catalysis, *Physical Review A* 71 (2005) 042319. doi:10.1103/PhysRevA.71.042319; arXiv:quant-ph/0404148v3.

[4] Y. Feng, R. Duan and M. Ying, Relation between catalyst-assisted transformation and multiple-copy transformation for bipartite pure states, *Physical Review A* 74 (2006) 042312. doi:10.1103/PhysRevA.74.042312; arXiv:quant-ph/0312110v2.

[5] S. Turgut, Catalytic transformations for bipartite pure states, *Journal of Physics A: Mathematical and Theoretical* 40 (2007), no. 40, 12185–12212. doi:10.1088/1751-8113/40/40/012. Preprint: Necessary and sufficient conditions for the trumping relation, arXiv:0707.0444v1; theorem and page numbers refer to this version.

[6] M. Klimesh, Inequalities that collectively completely characterize the catalytic majorization relation, arXiv:0709.3680v1 (2007).

[7] M. U. Farooq, T. Fritz, E. Haapasalo and M. Tomamichel, Matrix majorization in large samples, *IEEE Transactions on Information Theory* 70 (2024), no. 5, 3118–3144. doi:10.1109/TIT.2024.3352088; arXiv:2301.07353v2.

[8] P. Lipka-Bartosik and K. Korzekwa, Finite-size catalysis in quantum resource theories, *Physical Review A* 111 (2025) 022440. doi:10.1103/PhysRevA.111.022440; arXiv:2405.08914v2.
