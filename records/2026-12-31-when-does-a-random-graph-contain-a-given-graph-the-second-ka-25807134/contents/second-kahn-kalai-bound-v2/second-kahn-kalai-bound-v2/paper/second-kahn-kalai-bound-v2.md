---
title: "When does a random graph contain a given graph? The second Kahn--Kalai bound with coefficient 51.4"
author: "Aditya Reddy Pullagurla (decomposition.ai)"
date: "31 December 2026 · doi:10.5281/zenodo.25807134 · Preprint, not peer reviewed"
header-includes:
  - \usepackage{amsmath,amssymb,booktabs,graphicx,xurl,etoolbox,microtype,float}
  - \floatplacement{figure}{!htbp}
  - \setlength{\emergencystretch}{4em}
  - \hbadness=10000
  - \AtBeginEnvironment{longtable}{\small\setlength{\tabcolsep}{4pt}\renewcommand{\arraystretch}{1.15}}
  - \AtBeginEnvironment{verbatim}{\footnotesize}
  - \AtBeginDocument{\renewcommand{\setminus}{\mathbin{\backslash}}}
  - \AtBeginDocument{\hypersetup{pdftitle={The second Kahn–Kalai bound with coefficient 51.4}}}
---

## Abstract

Let $H$ be a finite simple graph with $h=e(H)\ge 1$ edges and at most $n$ vertices, $n\ge2$. Let $p_E=p_E(n,H)$ be the least edge density at which every subgraph of $H$ has at least one half copy in expectation in the random graph $G(n,p)$, and let $p_c=p_c(n,H)$ be the least density at which $G(n,p)$ contains a copy of $H$ with probability at least one half. We prove
$$
p_c\le\min\{1,\;60\,p_E\max(1,\lfloor\log_2 h\rfloor)\}.
$$
For $h\ge2$ we also prove
$$
p_c\le p_E\Big(49\log_2h+\sqrt{363.3\log_2h+87}+11.72\Big),
$$
and hence $p_c\le51.4\,p_E(1+\log_2h)$ for every $h\ge1$. The second bound is smaller than $60\,p_E\lfloor\log_2h\rfloor$ for every $h\ge4096$.

The first bound gives $p_c\le 60\,p_E(1+\log_2 h)$ and $p_c\le 120\,p_E\log_2|V(H)|\le120\,p_E\log_2 n$. The coefficient of $p_E(1+\log_2 h)$ in OpenAI's theorem [4, Theorem 1.1] is $2048e^{50}\approx 1.062\times10^{25}$, and a later public draft [5] reports $99\,379$. The proof of the first bound refines the tree of graph extensions of [4]. It pairs consecutive extension steps, bounds the mass of failed starting choices by a single second-moment estimate before any child is selected, and lets each round end as soon as its reduction succeeds, so that the samples it saves are reused. The written proof reduces to finitely many rational inequalities, 26 rows of a table, an estimate valid for all larger sizes, and a recurrence for 99 distribution functions. The second bound replaces the good or bad marking of tree nodes by a deficit and bounds only its increase in each round. Its constants rest on a table of 372 rational rows. Separate programs check the finite inequalities of both proofs rigorously. Preprint, not peer reviewed.

*Version 2 adds Theorem 2 with its proof (Section 4), Figure 2 and three programs. Theorem 1 and its proof are unchanged.*

## 1. Introduction and prior work

Write $N(G,F)$ for the number of subgraphs of a finite simple graph $G$ isomorphic to $F$. Each copy is counted once. Additional edges between its vertices are allowed. In $G(n,p)$ the possible edges on $[n]$ occur independently with probability $p$. For $n\ge2$ and a graph $H$ with $h\ge1$ edges and at most $n$ vertices, define
$$
\begin{aligned}
p_c(n,H)&=\min\{p\in[0,1]:\Pr(N(G(n,p),H)>0)\ge1/2\},\\
q=p_E(n,H)&=\min\{p\in[0,1]:\mathbb E N(G(n,p),F)\ge1/2
                   \text{ for every }F\subseteq H\}.
\end{aligned}
$$
The minima exist by continuity and finiteness. The single-edge constraint gives $q>0$, and $q\le p_c$.

Kahn and Kalai [1, Conjecture 2] conjectured that $p_c(H)<Kp_E(H)\log|V(H)|$ for every graph $H$, with a universal constant $K$; they normalize $p_E$ with expected count one. This is the second Kahn–Kalai conjecture. OpenAI [4, Theorem 1.1] proved it with the half-count normalization above, in the form $p_c\le\min\{1,2048e^{50}p_E(1+\log_2 h)\}$; the same theorem gives $p_c\le 6144e^{50}p_E\log_2 n$. A later public draft [5] redoes the parameter calculation of [4] and reports the coefficient $99\,379$ for $p_E(1+\log_2 h)$. We use the copy-count identity in [2, equation (5)], the maximization argument of Tran [3, Section 3] and the tree of disjoint extensions of [4]. All arguments needed here are given in full.

Earlier partial results concern variants. Mossel, Niles-Weed, Sun and Zadik [2] prove $p_c\lesssim p_{E,\mathrm{new}}\log e(H)$ for a modified expectation threshold $p_{E,\mathrm{new}}$ lying between $p_E$ and $p_c$. Dubroff, Kahn and Park [6] prove $p_c(H)=O(p_E(H)\log^3 n)$, and in [7] prove simple cases, for cliques, cycles and trees of bounded degree, of a random graph statement that would imply the conjecture. Tran [3] shows that the uniform measure on copies of $H$ is $Cq_H\log(2e(H))$-spread, where $q_H$ is the graphic expectation threshold, and removes the logarithm for trees and for graphs whose average degree is at least the logarithm of their maximum degree, proving the conjecture for these classes. As stated in their abstracts, these results concern a modified or fractional threshold, special classes or a higher power of the logarithm, and their constants are not given numerically. The work [5] analyses [4] at commit adc7f124; the manuscript directory of [4] is identical at that commit and at 0364b3e0.

The proof runs a sequence of $s\le\lfloor\log_2 h\rfloor$ reductions of a tree of graph extensions, each paid for with fresh random edges. The new ingredient that matters most is in the time accounting: a round stops at the first checkpoint where its reduction succeeds, and a round starting at index 1 is always followed by one starting at index at least 2, which succeeds much faster. Figure 1 shows the two resulting waiting-time laws and the probability of finishing all $s$ reductions within $30s$ samples, each of density $2q$.

![Exact data. (a) The failure bounds $v_1(i/4)$ and $v_2(i/4)$ from the Appendix (also `verify/checkpoints.txt`): the probability that a block of a round has not succeeded after $i$ samples, for a round starting at index 1 (circles, solid) and at index at least 2 (squares, dashed); a block that fails through $i=94$ restarts. (b) For $s=1,\ldots,99$, the lower bound on $\Pr(S_s\le30s)$ from the integer recurrence (16), computed by `paper/figures/fig1.py` at scale $10^{30}$ with rounding down; its least value is 0.66416, at $s=5$. Lemma 8 needs the value $1/2$ (dotted); for $s\ge100$ a variance bound is used instead.](figures/fig1.pdf){ width=100% }

The calculation in [5] can itself be tightened slightly. For a level still of positive size in that calculation, each earlier size before halving was at least two; in reverse order the earlier sizes were at least $2,4,8,\ldots$. Thus the product in [5, Spread inflation] can omit the factor $(1-e^{-2/5})^{-1}$. Taking the rest of that calculation as given would yield a coefficient at most
$$
99\,379(1-e^{-2/5})<32\,764.
$$
For the last inequality one can bound $e^{-2/5}$ below by its Taylor sum through degree seven. This conditional comparison is ours. The proof below uses neither estimate.

Table 1 compares the bounds. The single-edge graph shows that no coefficient below $2\log 2$ works for $p_E(1+\log_2 h)$ (Section 3.6).

Table 1: bounds of the form $p_c\le C\,p_E(1+\log_2 h)$, with ordinary copies and both cutoffs equal to $1/2$ (expected count one for $p_E$ in the first row).

| Source | Status | Coefficient $C$ |
| :--- | :--- | :--- |
| Kahn–Kalai [1, Conjecture 2] | conjecture, with $\log\lvert V(H)\rvert$ in place of $1+\log_2 h$ | a universal constant |
| OpenAI [4, Theorem 1.1], 24 September 2026 | proved | $2048e^{50}\approx1.062\times10^{25}$ |
| acprk [5], draft of 9 October 2026 (on [4] at commit adc7f124) | reported in a draft | $99\,379$ |
| [5] with the product factor above omitted (ours) | conditional on the rest of [5] | below $32\,764$ |
| This paper, Theorem 1 | proved | $60$ (and $60\max(1,\lfloor\log_2 h\rfloor)$ in place of $60(1+\log_2 h)$) |
| This paper, Theorem 2 | proved | $51.4$ (leading coefficient $49$ of $\log_2h$ for large $h$) |
| Single edge, $n\to\infty$ (Section 3.6) | lower bound for $C$ | $2\log 2\approx1.386$ |

We searched arXiv, OpenAlex, Semantic Scholar, Crossref, zbMATH Open, Zenodo, DataCite, GitHub (repositories, code, issues and pull requests) and the web on 30–31 December 2026, by the name of the conjecture and by the object in words (log: `PRIOR_WORK_SWEEP_2026-12-31.md` in the archive). We found no earlier bound for the second Kahn–Kalai conjecture with a coefficient as small as those below. This is not a claim of priority.

## 2. Result

**Theorem 1.** For every $n\ge2$ and every finite simple graph $H$ with $h\ge1$ edges and at most $n$ vertices,
$$
 p_c(n,H)\le \min\{1,60q\max(1,\lfloor\log_2 h\rfloor)\}.
 \tag{1}
$$
In particular, $p_c(n,H)\le 60q(1+\log_2 h)$, $p_c(n,H)\le120q\log_2|V(H)|$ and $p_c(n,H)\le120q\log_2 n$. For $h\ge2$ also
$$
p_c(n,H)\le q\left(57.6\log_2 h+8\sqrt{7.75\log_2 h+5.7}+8.48\right);
$$
see (17).

**Theorem 2.** For every $n\ge2$ and every finite simple graph $H$ with $h\ge2$ edges and at most $n$ vertices,
$$
p_c(n,H)\le q\Big(49\log_2h+\sqrt{363.3\log_2h+87}+11.72\Big).
$$

Consequently, for every $h\ge1$,
$$
p_c(n,H)\le51.4\,q(1+\log_2h),\qquad p_c(n,H)\le102.8\,q\log_2|V(H)|.
$$
Indeed, with $x=\log_2h\ge1$ we have $(2.4x+39.68)^2-(363.3x+87)=5.76x^2-172.836x+1487.5024$, which is positive for all real $x$ because its discriminant is negative. So the square root is less than $51.4(1+x)-49x-11.72$. For $h=1$, $p_c\le2\log2\cdot q$ (Section 3.6). The second bound follows from $2h\le v(v-1)<v^2$ for $v=|V(H)|$.

For every $h\ge2$ the bound of Theorem 2 is smaller than (17): with $x=\log_2h\ge1$ the difference of the linear parts is at least $8.6x-3.24>0$, and $363.3x+87<64(7.75x+5.7)$. It is smaller than $60q\lfloor\log_2h\rfloor$ for every $h\ge4096$. For small $h$ it can be larger: at $h=2$ it is about $81.9q$, against $60q$ from Theorem 1. Figure 2 compares the three bounds.

![Exact formulas, drawn by `paper/figures/fig2.py`. The upper bounds (1), (17) and Theorem 2 for $p_c$, each divided by $q\log_2h$, without the cap at density one. The jumps in the grey curve come from the integer part in (1). The dotted line marks the leading coefficient 49 of Theorem 2.](figures/fig2.pdf){ width=82% }

Theorem 1 is proved in Section 3 and Theorem 2 in Section 4. Table 2 shows how the lemmas combine.

Table 2: structure of the proof.

| Step | Statement | Uses |
| :--- | :--- | :--- |
| Lemma 2 (Section 3.1) | spread $4q$ of one extension step; predecessor sizes below one half | definition of $q$ |
| Pairing, (4)–(5) | spread $\sigma=8q$ of grouped steps; level indices $1\le j\le s\le\lfloor\log_2 h\rfloor$, gaps at least 2 | Lemma 2 |
| Lemma 3 (Section 3.2) | a good root gives a reduced tree with the same properties and path recovery | (6)–(8) |
| Lemma 4 (Section 3.3) | second-moment bound (10) on failed starting choices, index $j\ge2$ | (6), (9), monotonicity, disjointness |
| Lemma 5 (Section 3.3) | condition (12) for index 1 | (6), (9), positive association |
| Lemma 6 (Section 3.4) | failure bounds $v_j(t)$ at sample density $t\sigma$ for every index | Lemmas 4, 5, Appendix, (14) |
| Lemma 7 (Section 3.5) | total time dominated by a sum $S_s$ of independent round times | Lemmas 3, 6 |
| Lemma 8 (Section 3.6) | $\Pr(S_s\le30s)\ge1/2$ for every $s\ge1$ | Lemma 7, (15), (16) |
| Theorem 1 (Section 3.6) | the bound (1) | Lemmas 3, 7, 8; single edge for $h=1$ |
| Lemma 9 (Section 4.2) | a reduction preserves (18) and path recovery | definition of the deficit |
| Lemma 10 (Section 4.2) | expected increase of a deficit in one round | (18), Lemma 9, positive association |
| Lemma 11 (Section 4.3) | condition (19) for ending a round at the root | Lemma 10, argument of Lemma 5 |
| Lemma 12 (Section 4.4) | bounds for the increase at all large indices | growth of the level sizes, (20) |
| Theorem 2 (Section 4.5) | the bound with leading coefficient 49 | Lemmas 9–12, time bound of Lemma 7 |

## 3. Proofs

**Where the saving comes from.** We group two graph extensions at a time. During a round, we keep a starting choice whenever at least one admissible child works. We can then estimate failure by counting ordered pairs. On pairs with a large intersection, forcing extra coordinates to be present can only decrease failure. On the other pairs, the continuation uses coordinates outside its incoming label. Finally we account for the time taken by successful reductions, including the cost of restarting a failed block.

### 3.1 Two extensions at a time

The case $h=1$ will be treated at the end. Assume $h\ge2$. Delete isolated vertices and continue to write $H$ for the resulting graph. Keep $q$ as originally defined. Any copy of the remaining graph extends by choosing unused vertices. Identify each nonempty edge set with the graph on its incident vertices.

Write $M(F)=N(K_n,F)$ and let $\widehat I$ be a uniform copy on $[n]$ of a nonempty edge subset $I$ of $H$. For any fixed image $F_0$ of $F\subseteq I$, symmetry and counting inside $\widehat I$ give
$$
 \Pr(F_0\subseteq\widehat I)
 =\frac{N(I,F)}{M(F)}
 \le 2\binom{|I|}{|F|}q^{|F|}.
 \tag{2}
$$
Here and below $|I|$ counts edges. The inequality uses $M(F)q^{|F|}\ge1/2$ and the fact that a copy without isolates is specified by its edges.

Choose $S\subseteq I$ maximizing $(4q)^{-|S|}\Pr(S_0\subseteq\widehat I)$. Include the empty set with score one. The maximization can equivalently be taken over all edge sets on $[n]$, since positive scores come from subsets of a copy of $I$.

**Lemma 2.** We have $|S|<|I|/2$, and $|S|\ne 1$. Given $S_0\subseteq\widehat I$, the added set $A=\widehat I\setminus S_0$ satisfies
$$
 \Pr(J\subseteq A\mid S_0\subseteq\widehat I)\le (4q)^{|J|}
 \quad(J\ne\varnothing).
 \tag{3}
$$

**Proof.** Put $M=\binom n2$. Since $1/2\le M(H)q^h\le (Mq)^h/h!$ and $\log(h!)\ge\int_1^h\log x\,dx$, we have $Mq>h/4$. Here $\log$ without a base is natural. A singleton scores $|I|/(4Mq)<1$. If $r=|S|\ge2$ and $|I|\le2r$, (2) bounds its score by $2\binom{2r}r/4^r<1$. This expression equals one at $r=1$ and the ratio of successive terms is $(2r+1)/(2r+2)$. This proves both size assertions. If $J$ meets $S_0$ the probability in (3) vanishes. Otherwise compare the scores of $S_0\cup J$ and $S_0$, then divide by the positive probability of $S_0$. $\square$

Iterate the choice of $S$ down to the empty set and reverse the resulting chain. Starting from the empty set, at a copy of each member choose uniformly a copy of the next member containing it. Such copies exist by symmetry. Keep separate histories as separate nodes of a finite rooted tree. An arc carries as label its added edges. On each root-to-leaf path the labels are disjoint and their union is a copy of $H$ with isolates removed.

Group consecutive steps in pairs, working back from the last step. A single step may remain at the beginning. A grouped arc records both choices with their joint probability and carries the union of the two labels. For a fixed nonempty set $J$, sum over the subsets of $J$ supplied by the first choice, applying (3) conditionally to the second choice. The probability that the union contains $J$ is at most
$$
 \sum_{B\subseteq J}(4q)^{|B|}(4q)^{|J|-|B|}=\sigma^{|J|},
 \qquad \sigma=8q .
 \tag{4}
$$
This holds for a single step as well.

For each grouped level let $l$ be the **total** number of edges reached by that level. It bounds the size of its label. Consecutive totals satisfy $l'>4l$ because the later group has two steps. Every total is at least two by Lemma 2. Assign the least index $j\ge1$ with $l\le m_j$, where
$$
 m_0=1,\quad m_1=3,\quad m_2=7,\qquad m_j=2^{j+1}\quad(j\ge3).
 \tag{5}
$$
The value $m_0$ is only a boundary. Since $m_{j+1}\le4(m_{j-1}+1)$, successive indices differ by at least two. The largest index $s$ satisfies $1\le s\le \lfloor\log_2 h\rfloor$, since the least total at index $j$ is at least $2^j$.

### 3.2 One reduction of the tree

Consider a current finite tree with these level indices, still separated by at least two. All paths have the same levels. Labels lie in a finite set $X$ and are disjoint along each path. At each node the children have positive probabilities summing to one. Repeated and empty labels are allowed. At index $j$ require that each label has size at most $m_j$ and that a random outgoing label satisfies
$$
 \Pr(J\subseteq A)\le a_j\sigma^{|J|}\quad(\varnothing\ne J\subseteq X).
 \tag{6}
$$
We will give numbers $a_j\ge1$ and $0<\epsilon_j<1$ for $j\ge2$, with $a_1\ge1$ and
$$
 a_j\le(1-\epsilon_j)a_{j-1}\qquad(j\ge2).
 \tag{7}
$$
A single factor $a_j$ covers all nonempty $J$, independently of their size. The initial tree satisfies (6) by (4).

Use **one** product set $W\subseteq X$ with inclusion probability $\rho$ for the entire tree. First keep the tree fixed and declare nodes good from the leaves up. Leaves are good. At a node let $\nu_b$ be the child weights and $A_b$ their incoming labels.

* At index 1 the node is good if a good child $b$ has $A_b\subseteq W$.
* At index $j\ge2$ put $m=m_j$ and $k=m_{j-1}$. A starting child $c$ succeeds if there exists a good child $b$ with
  $$
       A_b\subseteq W\cup A_c,\qquad |A_b\setminus W|\le k .
       \tag{8}
  $$
  Put $F_c=\{c\text{ fails}\}$ and $d(W)=\sum_c\nu_c\mathbf 1_{F_c}$. The node is good if $d(W)\le\epsilon_j$.

Every good-node event is increasing in $W$ by induction. In particular each $F_c$ is decreasing. The status of child $b$ only inspects labels strictly below it, all disjoint from $A_b$. Thus its status is independent of the bits on $A_b$. We do not need independence across children.

**Lemma 3 (recovery).** When the root is good, a reduction removes index 1 if present and subtracts one from each other index. It preserves (6) and path disjointness. For every output path $Q$ there is an input path $P$ whose labels are covered by $W$ and the labels of $Q$.

**Proof.** At a retained node of index $j\ge2$, condition the starting child on success and map each successful $c$ to one admissible $b$ in (8), using any fixed tie rule. Give the retained $b$'s the resulting probabilities, remove zero weights and change their incoming labels to $A_b\setminus W$. These have size at most $k$ and are subsets of $A_c$. Thus a nonempty $J$ is contained in a random output label with probability at most $a_j\sigma^{|J|}/(1-\epsilon_j)$, which suffices by (7). Continue in the retained good subtrees, keeping distinct children distinct even if their labels agree.

Index 1 can occur only at the root. In that case choose one witnessing child and make it the new root. This discards an arc already covered by $W$. Every other retained arc has only lost elements in $W$, so the original path through those children has the stated coverage. A tree consisting of just a leaf has one path with empty union. $\square$

### 3.3 The failure estimate

Fix a node above level $j$. Write $m=m_j$, $a=a_j$, assume $0<\rho<1$ and $\rho\ge t\sigma$ for $t>0$, and define
$$
 K=a\big((1+1/t)^m-1\big).
$$
Let $V$ bound the probability that any *fixed* child is bad. For any fixed set $B$ of size at most $m$ and a random label $A$, the union bound on the $r$-subsets of $B$ gives
$$
 \Pr(|A\cap B|=r)\le a\binom mr\sigma^r \quad(r\ge1).
 \tag{9}
$$
In particular the expected value of $\rho^{-|A\cap B|}$ restricted to positive intersections is at most $K$.

**Lemma 4 (failed choices).** At $j\ge2$ set $k=m_{j-1}$,
$$
 T=a\sum_{r=k+1}^m\binom mr t^{-r},\qquad D_0=\mathbb E d(W).
$$
Then
$$
 D_0^2\le T D_0+(1+K)V .
 \tag{10}
$$

**Proof.** Choose $c$ with law $\nu$ independently of $W$ and form $Y=W\cup A_c$. With respect to the product law $\mu_\rho$ the density of $Y$ is
$$
 Z(y)=\sum_b\nu_b\rho^{-|A_b|}\mathbf 1_{\{A_b\subseteq y\}}.
$$
Indeed, forcing a fixed label has the same distribution as conditioning on its inclusion. Write $D(y)=\Pr(Y=y,F_c)/\mu_\rho(y)$, with the random choice $c$ included in the joint probability. Then $0\le D\le Z$ and $\mathbb E_{\mu_\rho}D=D_0$. Consequently
$$
\begin{aligned}
 D_0^2&\le\mathbb E_{\mu_\rho}D^2
 \le\mathbb E_{\mu_\rho}DZ\\
 &=\sum_{c,b}\nu_c\nu_b\rho^{-|A_b|}
             \Pr(F_c,\ A_b\setminus A_c\subseteq W).
\end{aligned}
$$

Put $r=|A_b\cap A_c|$. When $r>k$, forcing $A_b\setminus A_c$ into $W$ can only decrease the probability of $F_c$. Hence the term without the weights is at most $\rho^{-r}\Pr(F_c)$. Fixing $c$ and summing over $b$ by (9) bounds this part by $T D_0$ after averaging over $c$.

When $r\le k$, the forced inclusion implies both set conditions of (8). Failure then implies $b$ is bad. Its bad event is independent of the forced bits, so the term without the weights is at most $\rho^{-r}V$. Now **fix $b$** and sum over $c$, using (9) and an additional one for $r=0$. This gives the second term of (10). $\square$

In particular, to bound the node's bad probability by $v>0$ it suffices to have
$$
  (\epsilon_j v)^2\ge T\epsilon_j v+(1+K)V .
  \tag{11}
$$
Indeed the positive test value then bounds $D_0$ by (10), and Markov's inequality applies to $d(W)$.

**Lemma 5 (covering the first level).** At index 1 a sufficient condition for bad probability at most $v\in(0,1)$ is that some $b_0>0$ satisfies
$$
 K\log(1/v)+b_0 V/v\le 1-e^{-b_0}.
 \tag{12}
$$

**Proof.** For this node use $Z=Z(W)$ as above, $I_b=\{A_b\subseteq W\}$ and $L(z)=\mathbb E e^{-zZ}$. If the node is bad, every present label has a bad child. Independence from its own incoming bits gives
$$
   \mathbb E[Z\mathbf 1_{\{\text{node bad}\}}]
   \le\sum_b\nu_b\Pr(b\text{ bad}\mid I_b)\le V .
   \tag{13}
$$
For a fixed $b$, split $Z=Z_++Z_0$ into terms with labels intersecting $A_b$ and terms disjoint from it. Then $Z_0$ is independent of $I_b$ and
$$
 \mathbb E[Z_+\mid I_b]
 =\sum_{c:A_c\cap A_b\ne\varnothing}\nu_c\rho^{-|A_c\cap A_b|}\le K .
$$
Under $I_b$ the remaining coordinates are independent. Two decreasing functions on a product of bits have nonnegative covariance. For one bit this is the product of their differences times its variance, and induction follows by conditioning on one bit and applying the same fact to the conditional means. Thus, for $z\ge0$, positive association and Jensen's inequality give
$$
 \mathbb E[e^{-zZ}\mid I_b]
 \ge \mathbb E[e^{-zZ_0}]\, \exp(-z\mathbb E[Z_+\mid I_b])
 \ge L(z)e^{-zK}.
$$
This also holds for an empty incoming label. Multiplying by $\nu_b$ and summing gives $-L'(z)\ge L(z)e^{-zK}$. Since $L(0)=1$, integration yields
$$
 L(z)\le\exp\big(-(1-e^{-zK})/K\big).
$$
If $u>0$ is the node's bad probability, (13) and Jensen's inequality restricted to that event give $L(z)\ge u e^{-zV/u}$. Take $z=b_0/K$. The lower expression is strictly increasing in $u$, so (12) implies $u\le v$. The case $u=0$ is immediate. $\square$

### 3.4 Parameters at all sizes

The numbers in this section are exact. For the first seven indices take
$$
\begin{array}{c|rrrrrrr}
j&1&2&3&4&5&6&7\\ \hline
m_j&3&7&16&32&64&128&256\\
10^4 a_j&15032&11875&10841&10244&10151&10008&10002\\
10^4\epsilon_j&\text{--}&2100&870&550&90&140&5
\end{array}
$$
The table in the appendix has rows $(i,b_0,v_1,\ldots,v_7)$ with $t=i/4$. For $j\ge8$ put $m=m_j$ and use
$$
 \epsilon_j=10^{-4m/512},\qquad
 a_j=1+2\epsilon_j^2,\qquad
 v_j(t)=\left(\frac{25}{6t}\right)^{m/2}.
 \tag{14}
$$
The displayed values satisfy (7) for $2\le j\le7$ by multiplication. From $j=8$ onward, $a_{j-1}=1+2\epsilon_j$ including $a_7$. Thus (7) follows from $4\epsilon_j^2\le\epsilon_j$.

**Lemma 6 (one sample).** For each row, if $\rho\ge t\sigma$ then the probability that any fixed node with outgoing index $j$ is bad is at most $v_j(t)$. These bounds decrease with $j$.

**Proof.** At $\rho=1$ all nodes are good. Otherwise work upward from the leaves. For an internal child the next index is at least $j+2$, so we may use $V=v_{j+2}$ once the monotonicity of the bounds is checked. A leaf has failure probability zero. We give the checks, including the two indices where a finite row first meets the formula (14).

For $j\ge8$, write $\epsilon=\epsilon_j$ and $v=v_j$. Then $k=m/2$, $v_{j+2}=v^4$ and $t\ge23/4$. Bounding the binomial sum by $2^m$ after extracting $t^{-m/2-1}$ gives
$$
 \frac{T}{v}\le\frac{a_j}{t}\left(\frac{24}{25}\right)^{m/2}\le\frac{\epsilon}{2},
 \qquad
 (1+K)v^2\le2\left(\frac{27}{23}\frac{50}{69}\right)^m\le\frac{\epsilon^2}{2}.
$$
Indeed $a_j\le2$, $(24/25)^{256}\le10^{-4}$ and $(1350/1587)^{512}\le10^{-8}/4$. Raise the latter two inequalities to $m/512$. These estimates imply (11) and $v_{j+1}=v_j^2<v_j$.

For each finite row append $v_8=(25/(6t))^{256}$ and $v_9=v_8^2$. The following finite inequalities hold for every row.

1. $1>v_1\ge\cdots\ge v_9>0$.
2. At $2\le j\le7$, (11) holds with $v=v_j$, $V=v_{j+2}$ and $k=m_{j-1}$.
3. At $j=1$ use $K=a_1((1+1/t)^3-1)$ and set
   $$
    P(x)=\sum_{r=0}^{30}\frac{x^r}{r!},
    \qquad z=\frac{1-1/P(b_0)-b_0v_3/v_1}{K}.
   $$
   Then $z>0$ and $v_1P(z)\ge1$. Since $P(x)\le e^x$ for $x\ge0$, this implies (12) with $V=v_3$.

These are rational comparisons, reproduced by `verify.py`. The separate check in `audit.py` uses direct polynomial multiplication for (11), and bounds the logarithm in (12) by a series with a geometric remainder. Both use the table in the Appendix, and `recheck.py` (Section 5) checks the same inequalities a third way. Lemmas 4 and 5 now give the induction. $\square$

### 3.5 Reusing the time saved by a round

Write $s$ for the initial largest index. A successful reduction determines the next list of indices regardless of the labels retained. There are exactly $s$ reductions until no levels remain. Call a round type A if the smallest index at its start is 1, and type B otherwise. A type A round removes that index, and any remaining index after the reduction is at least 2. Thus at most $\lceil s/2\rceil$ rounds have type A.

**Sampling schedule.** Put $\delta=\sigma/4=2q$. For any positive integer $N$ with $N\delta<1$, draw independent product samples $U_1,\ldots,U_N$, with inclusion probability
$$
 \frac{\delta}{1-(r-1)\delta}\qquad\text{in } U_r .
$$
The union has independent coordinates with density $N\delta$, by telescoping the absence probabilities. For analysis only, set $U_r=X$ deterministically for $r>N$. The union of any $i$ successive samples beginning just after sample $l$ is a product set of density $i\delta/(1-l\delta)$ if $l+i\le N$, and is $X$ otherwise. These assertions also hold conditionally on the history up to a stopping time $l$, by conditioning on its value and the samples so far.

Start a round with the current tree. In each block inspect the union of samples taken **within this block**, at the successive sample counts $i$ in the appendix. At the first good root apply Lemma 3, end the round and start the next one with unused samples. If all checks through $R=94$ fail, keep the tree unchanged and start a fresh block. At a checkpoint reached only after the horizon, the full set guarantees success.

For either type let $f_i$ be $v_1(i/4)$ in type A and $v_2(i/4)$ in type B. Add $f_0=1$. Given the history at the start of a block, the probability that the block has not succeeded by checkpoint $i$ is at most $f_i$. To see this, consider the hypothetical union of the first $i$ samples starting there, on the unchanged input tree. Failure through $i$ implies a bad root at that union. Its density is at least $(i/4)\sigma$ if the union is within the horizon, so Lemma 6 applies. This argument makes no independence assumption about successive checks inside a block.

**Lemma 7 (time bound).** Let $T_A,T_B$ be waiting times in sample counts defined by the two respective columns. A block ends successfully at checkpoint $i$ with probability $f_{i^-}-f_i$, where $i^-$ is the preceding checkpoint. With probability $f_R$ it instead spends $R$ samples and repeats independently. The total time to finish the tree is stochastically bounded above by a sum $S_s$ of $\lceil s/2\rceil$ independent copies of $T_A$ and $\lfloor s/2\rfloor$ independent copies of $T_B$, all independent of one another.

**Proof.** The columns are decreasing in time and have $f_R<1$. At the start of a round, condition on the entire history. The probability of taking more than $kR+i$ samples, for a checkpoint $i$ including zero, is at most $f_R^k f_i$ by conditioning successively at restarts. This is precisely the comparison law's tail. Between checkpoints the times take no values. The type sequence is deterministic. Conditional tail bounds therefore give domination by the sum of independent comparison times of the prescribed types. Explicitly, conditioning on the past, the expectation of any bounded increasing function of the accumulated time plus the next duration only increases if the next duration is replaced by a fresh comparison time. Apply this from the last round back to the first. Finally $T_A$ dominates $T_B$ by the pointwise column ordering, and type A never occurs twice in succession. $\square$

### 3.6 The median and the end of the proof

**Lemma 8.** For every integer $s\ge1$, $\Pr(S_s\le30s)\ge1/2$.

**Proof.** Measure time temporarily in units of four samples. Write $\mu=\mathbb E(T/4)$ and $Q=\mathbb E((T/4)^2)$ for either law. Put $d_i=f_{i^-}-f_i$, $r=f_R$ and $L=R/4$. Conditioning on the first block gives
$$
 \mu=\frac{\sum_i d_i(i/4)+rL}{1-r},
 \qquad Q=\frac{\sum_i d_i(i/4)^2+r(L^2+2L\mu)}{1-r}.
$$
Substitution gives
$$
\begin{array}{c|cc}
 &\mu&Q-\mu^2\\ \hline
 A&31763/3972&35237863/2629464\\
 B&12770955/1998668&1022636769765/499334221778 .
\end{array}
$$
In particular the means are below $8,6.39$ and the variances below $13.41,2.05$, respectively. Summing the bounds gives
$$
 \mathbb E(S_s/4)\le 7.2s+0.81,\qquad
 \operatorname{Var}(S_s/4)\le 7.75s+5.7 .
 \tag{15}
$$
For $s\ge100$ the gap to $7.5s$ is at least $0.29s$, whose square exceeds the variance. The one-sided variance bound $\Pr(Z-\mathbb EZ\ge u)\le V/(V+u^2)$ for variance $V$ and $u>0$ follows by applying Markov's inequality to $(Z-\mathbb EZ+V/u)^2$. It proves the claim in this range.

For $1\le s\le99$ the following recurrence checks the claim using integer operations. Return to sample counts. Let $F_0(l)=1$ for $l\ge0$ and set all $F_j(l)=0$ for $l<0$. For $j=1,\dots,99$ use the A column for odd $j$, the B column for even $j$. In increasing order $l=0,\ldots,2970$ compute
$$
 F_j(l)=\sum_i d_i F_{j-1}(l-i)+r F_j(l-R).
 \tag{16}
$$
Conditioning on the first block of the added comparison time proves $F_j(l)=\Pr(S_j\le l)$. Only smaller arguments are used. Starting with $10^8 F_0$, taking the floor of the right side at every update yields integer lower bounds on $10^8 F_j(l)$ by nonnegativity. The least value at $l=30j$ is $66\,416\,018$. The independent calculation by counting the placements of failed blocks gives $\lfloor10^8\min_{1\le j\le99} F_j(30j)\rfloor=66\,416\,019$. Both exceed $50\,000\,000$. $\square$

**Completion of Theorem 1.** Take $N=30s$. If $N\delta\ge1$, then $60qs\ge1$ and the bound is immediate. Otherwise the probability of finishing by $N$ is at least one half by Lemmas 7 and 8. On that event no artificial sample was used. Applying recovery backward from the empty path finds an original path covered by the union of the first $N$ samples. This union has law $G(n,60qs)$ on the edge set, giving (1) for $h\ge2$.

If $h=1$, let $M=\binom n2$. The single-edge condition gives $q=1/(2M)$ since any extra isolated vertices only increase the number of copies and edgeless constraints are automatic. Thus
$$
 p_c=1-2^{-1/M}\le(\log 2)/M,\qquad p_c/q\longrightarrow 2\log 2 .
$$
This proves the remaining case. Since $h\le\binom v2$ for $v=|V(H)|$, and $2\le v\le n$, $\max(1,\lfloor\log_2 h\rfloor)\le2\log_2 v\le2\log_2 n$. $\square$

**Two consequences of the moment computation.** If only the original factor $1+\log_2 h$ is desired, (16) can be omitted. With $N=30(s+1)$ the gap to the bound in (15) is at least $0.3s+6.69$. Its square exceeds $7.75s+5.7$ for all real $s$ by the negative discriminant of the difference. Also, taking $N$ to be the ceiling of four times the sum of the mean bound and the square root of the variance bound in (15) gives, for $h\ge2$,
$$
 p_c\le q\left(57.6\log_2 h+8\sqrt{7.75\log_2 h+5.7}+8.48\right).
 \tag{17}
$$
Here one extra sample costs $2q$, and the same truncation at density one applies.


## 4. A smaller leading coefficient

Section 3 marks each node as good or bad and pays for the threshold $\epsilon_j$ at every index. Here each node instead carries a deficit, which measures how much of its subtree has been lost so far. Only the increase of the deficit during a round has to be bounded, and a threshold is used only at the root. This allows single extension steps with spread $5q$ in place of pairs with spread $8q$. The symbols $\lambda,\sigma,\theta,u,c,g,m_j,T_j,K_j,K,V,N,R,f,\delta$ are redefined in this section, and results of Section 3 are used through their arguments with these new meanings.

Throughout this section $\lambda=5$, $\sigma=\lambda q$, $\theta=5$, $u=0.26$, $c=2.361$. These choices came from a floating-point search. If the bound in Theorem 2 is at least one there is nothing to prove.

### 4.1 Tree with one step per index

Delete isolated vertices as in Section 3.1. For a nonempty edge set $I$ of $H$ and uniform copy $\widehat I$ choose $S\subseteq I$ maximizing $(\lambda q)^{-|S|}\Pr(S_0\subseteq\widehat I)$. A singleton has score $|I|/(\lambda Mq)<e/\lambda<1$, since $Mq>h/e$ (the integral bound for $\log h!$ in the proof of Lemma 2 gives this, although only $h/4$ is stated there). A nonempty $S$ of size $l$ has score at least one, so (2) gives $2\binom{l'}{l}\ge\lambda^l$ with $l'=|I|$. As in (3), $\Pr(J\subseteq\widehat I\setminus S_0\mid S_0\subseteq\widehat I)\le\sigma^{|J|}$ for $J\neq\varnothing$. ($S=I$ is impossible: the score is at most $2\lambda^{-l}<1$.)

Let $g(l)$ be the least $n$ with $2\binom nl\ge\lambda^l$. It is nondecreasing: if $2\binom n{l+1}\ge\lambda^{l+1}$ and $2\binom nl<\lambda^l$, then $(n-l)/(l+1)>\lambda$, so $\binom nl\ge(n/l)^l>\lambda^l$, a contradiction. Put $m_0=0,m_1=4,m_2=13$ and $m_j=g(m_{j-1}+1)-1$ for $j\ge3$; also $m_1\le g(2)-1$, $m_2\le g(5)-1$. Give a member of the chain with $l$ edges the least index $j$ with $l\le m_j$. Successive members have different indices, because $l>m_{j-1}$ gives $l'\ge g(l)\ge g(m_{j-1}+1)>m_j$ (for $j=1$ use $l\ge2$). Build the random tree of Section 3.1 without pairing. At each unused index below the top index $s$ insert a level where each node has one child, with empty label and probability one. Thus all indices $1,\dots,s$ occur in order from the root, labels at index $j$ have at most $m_j$ elements, and labels are disjoint along paths.

**Number of levels.** Write $l_1=2$, $l_j=m_{j-1}+1$ for $j\ge2$. An occupied index $j$ has total at least $l_j$, so $h\ge l_s$. For $l\ge L_0=6820$ we have $g(l)\ge cl$: for $l<n<cl$, $\binom nl\le2^{n\,\mathrm{ent}(l/n)}$ with $\mathrm{ent}(x)=-x\log_2x-(1-x)\log_2(1-x)$, the exponent increases in $n$, and at $n=cl$ it equals $l\log_2(c^c/(c-1)^{c-1})$; the program checks $L_0\,(\ln5-c\ln c+(c-1)\ln(c-1))>\ln2$. Hence $l_{j+1}\ge cl_j$ for $l_j\ge L_0$, and
$$s\le\log_ch+d_0,\qquad d_0=\max_{j\le10}(j-\log_cl_j)<0.194 .$$

### 4.2 Deficits

Allow child weights $\nu_b\ge0$ with $|\nu|=\sum\nu_b\le1$, and at every node require
$$\sum_b\nu_b\mathbf 1\{J\subseteq A_b\}\le\sigma^{|J|}\qquad(J\ne\varnothing).\tag{18}$$
Let $\eta(x)=\min(1,\theta x)$. A leaf is a node at the final level, and it has deficit $0$. For any other node, including one left without children, $\delta_x=(1-|\nu|)+\sum_b\nu_b\eta(\delta_b)\in[0,1]$. A node with $\delta_x<1$ has a child with $\delta_b<1/\theta$, hence a path to a leaf. Initially all deficits are $0$.

**Reduction with a set $W$**, from the leaves up. Let $g_b$ be the deficit of the output at $b$. At a node $x$ of index $j\ge2$ let $m=m_j,k=m_{j-1}$, and call $b$ admissible for $c$ if $A_b\subseteq W\cup A_c$ and $|A_b\setminus W|\le k$. Let $G_c$ be the least $g_b$ over admissible $b$, or $1$ if there is none. If $\eta(G_c)<1$ map $c$ to a fixed minimizer $b(c)$, otherwise drop $c$. Each retained $b$ gets the total weight mapped to it and label $A_b\setminus W$.

**Lemma 9.** The output satisfies (18), has labels of size at most $k$ at that level and disjoint along paths, and $g_x=(1-|\nu|)+\sum_c\nu_c\eta(G_c)$. It is decreasing in $W$ and reads only labels strictly below $x$. Each output path $Q$ has an input path covered by $W$ and the labels of $Q$.

*Proof.* A dropped $c$ adds $\nu_c=\nu_c\eta(G_c)$ to the missing mass and a mapped one contributes $\nu_c\eta(g_{b(c)})$. New labels are subsets of the old ones on the same arcs, so they stay disjoint along paths. They also lie in $A_c$, so for $J\ne\varnothing$ the new weight of $\{J\subseteq\text{label}\}$ is at most $\sum_c\nu_c\mathbf 1\{J\subseteq A_c\}$. As $W$ grows the admissible sets grow and by induction the $g_b$ decrease. Coverage follows by keeping the original arcs. $\square$

**Lemma 10 (loss of a round).** Fix the tree, and let $W$ be a product set of density $\rho\ge t\sigma$, $0<\rho<1$. Put
$$\begin{gathered}T_j=\sum_{r=k+1}^m\binom mrt^{-r},\qquad K_j=\sum_{r=1}^k\binom mrt^{-r},\\ \varphi_j(V)=\tfrac12\Big(T_j+\sqrt{T_j^2+4(1+K_j)V}\Big).\end{gathered}$$
If $\mathbb E(g_b-\delta_b)^+\le I$ for each fixed child $b$ of a node $x$ of index $j\ge2$, then $\mathbb E(g_x-\delta_x)^+\le\varphi_j(\theta I)$.

*Proof.* Let $a_c=\eta(\delta_c)$. Then $(g_x-\delta_x)^+\le\sum_c\nu_c(\eta(G_c)-a_c)^+=\int_0^1\sum_c\nu_c\mathbf 1\{a_c\le z<\eta(G_c)\}dz$. Fix $z$, and let $S=\{c:a_c\le z\}$, a set not depending on $W$, $F_c=\{\eta(G_c)>z\}$, a decreasing event, and $D_z=\sum_{c\in S}\nu_c\Pr(F_c)$. With $\mu$ the law of $W$ let
$$D(y)=\sum_{c\in S}\nu_c\Pr(W\cup A_c=y,F_c)/\mu(y)\le Z_S(y)=\sum_{b\in S}\nu_b\rho^{-|A_b|}\mathbf 1\{A_b\subseteq y\}.$$
Since $\mathbb E_\mu D=D_z$, Cauchy–Schwarz gives
$$D_z^2\le\mathbb E_\mu DZ_S=\sum_{b,c\in S}\nu_b\nu_c\rho^{-|A_b|}\Pr(F_c,A_b\setminus A_c\subseteq W).$$
Let $r=|A_b\cap A_c|$. If $r>k$, positive association bounds the term by $\nu_b\nu_c\rho^{-r}\Pr(F_c)$; summing over $b$ for fixed $c$ by (18) and the union bound over $r$-subsets of $A_c$ gives at most $T_jD_z$. If $r\le k$, then $A_b\setminus A_c\subseteq W$ makes $b$ admissible, so $F_c$ implies $\eta(g_b)>z$. This event ignores the bits of $A_b$, so the term is at most $\nu_b\nu_c\rho^{-r}\Pr(\eta(g_b)>z)$; summing over $c$ for fixed $b$ gives at most $(1+K_j)V_z$, $V_z=\sum_{b\in S}\nu_b\Pr(\eta(g_b)>z)$. Hence $D_z\le\varphi_j(V_z)$. As $b\in S$ means $a_b\le z$,
$$\int_0^1V_zdz=\sum_b\nu_b\mathbb E(\eta(g_b)-\eta(\delta_b))^+\le\theta I .$$
$\varphi_j$ is concave and increasing, so $\int_0^1D_zdz\le\varphi_j(\theta I)$. $\square$

So with $I_{s+1}=0$ and $I_j=\varphi_j(\theta I_{j+1})$, the expected increase at each fixed node of index $j$ is at most $I_j=I_j(t)$, for every history.

### 4.3 The root

A round may end when a child $b$ of the root has $A_b\subseteq W$ and $g_b\le u$. That $b$ becomes the root and all indices drop by one.

**Lemma 11.** Let the root have deficit at most $u$, let $I\ge I_2(t)$, $K=(1+1/t)^4-1$, $0<v<1$, $\beta>0$, and suppose
$$\begin{gathered}p=1-e^{-\beta}-\frac{\beta I}{vu}>0,\qquad p\Big(1-\frac uw\Big)\ge K\log\frac1v,\\ w=\min\Big(1,\theta\Big(u-\frac{\beta I}{v(1-e^{-\beta})}\Big)\Big)>u.\end{gathered}\tag{19}$$
Then the probability that the round cannot end at $W$ is at most $v$.

*Proof.* Let $w_b=\eta(\delta_b)$ and $S=\{b:w_b<w\}$. For $b\in S$, $\delta_b=w_b/\theta<u$ and $\Pr(g_b>u)\le I/(u-\delta_b)$ by Lemma 10 and Markov. Let $Z=\sum_{b\in S}\nu_b\rho^{-|A_b|}\mathbf 1\{A_b\subseteq W\}$, $N=\nu(S)$, $L(z)=\mathbb Ee^{-zZ}$. As in the proof of Lemma 5, with $N$ the total weight, $-L'(z)\ge Ne^{-zK}L(z)$, so $L(z)\le\exp(-N(1-e^{-zK})/K)$. On the failure event each present $b\in S$ has $g_b>u$, an event ignoring $A_b$. So $\mathbb E[Z;\text{fail}]\le V_S=\sum_S\nu_bI/(u-\delta_b)$, and $L(z)\ge\pi e^{-zV_S/\pi}$ for the failure probability $\pi>0$. If $\pi>v$, then $z=\beta/K$ gives $N(1-e^{-\beta})-\beta V_S/v<K\log(1/v)$. The left side is $\sum_S\nu_b\psi(w_b)$ with $\psi(x)=1-e^{-\beta}-\beta I/(v(u-x/\theta))$, which is concave on $[0,w)$, equals $p$ at $0$ and has limit at least $0$ at $w$. Hence $\psi(x)\ge p(1-x/w)$. For $b\notin S$, $1-w_b/w\le0$. So the left side is at least $p\sum_b\nu_b(1-w_b/w)\ge p(1-u/w)$, because $w\le1$ and $(1-|\nu|)+\sum\nu_bw_b\le u$. This contradicts (19). $\square$

At density one the failure probability is $0$: each $c$ whose subtree is kept is admissible for itself, so $g_b\le\delta_b$ for all $b$ by induction, and $(1-|\nu|)+\sum\nu_b\eta(\delta_b)\le u<1$ forces a child with $\eta(\delta_b)\le u$, hence $\delta_b\le u/\theta\le u$.

### 4.4 Levels of every size

**Lemma 12.** Let $\lambda/t<y<1$ and $(1+1/t)y<1$. Suppose that at $l=L_0$
$$\frac{(\lambda/(ty))^l}{2(1-\lambda/t)}+\sqrt\theta\left(\frac{((1+1/t)y)^{c/2}}{y}\right)^l\le1,\tag{20}$$
with both bases below one. Then $I_j\le y^{m_{j-1}+1}$ for every $j$ with $m_{j-1}+1\ge L_0$ and every $s$.

*Proof.* (20) then holds for all $l\ge L_0$. Let $l=m_{j-1}+1$, $m=m_j=g(l)-1$. Then $2\binom ml<\lambda^l$, and $(m/l)^l\le\binom ml$ gives $m<\lambda l$. Successive terms of $T_j$ have ratio $(m-r)/((r+1)t)<\lambda/t$, so $T_j<(\lambda/t)^l/(2(1-\lambda/t))$. Inductively $I_{j+1}\le y^{m+1}$ (it is $0$ at the top). As $1+K_j\le(1+1/t)^{m}$ and $m+1\ge cl$, $\sqrt{(1+K_j)\theta I_{j+1}}\le\sqrt\theta((1+1/t)y)^{cl/2}$. Finally $\varphi_j(V)\le T_j+\sqrt{(1+K_j)V}$. $\square$

For each $t$ the program takes $y$ to be $\big((\lambda/t)(1+1/t)^{-c/(c-2)}\big)^{1/2}$ rounded to six decimals, and checks the hypotheses of Lemma 12 and (20) for that rational number. It starts from $I_{10}\le y^{L_0}$ and applies $I_j=\varphi_j(\theta I_{j+1})$ down to $j=2$. By monotonicity this bounds $I_2(t)$ for every $s$. For $s=1$ the root's children are leaves and $I=0$ is allowed.

### 4.5 Time

Let $\delta=\sigma/8$ and use the sampling schedule of Section 3.5, so $i$ fresh samples have density at least $(i/8)\sigma$. Checkpoints are $t=i/8$ for $i=77,\dots,448$, restarting after $R=56$ (that is, 448 samples). `verify/rows.json` gives for each $t$ a rational $f(t)$ and $\beta$ satisfying (19) with $v=f(t)$; the $f(t)$ decrease. Every round starts and ends with root deficit at most $u$, so for every history a block has not ended by $t$ with probability at most $f(t)$. As in Lemma 7, the total time is stochastically at most a sum of $s$ independent copies of one law, with mean $\mu<12.129$ and variance $V<18.01$ (exact fractions in the program). By the one-sided variance bound, with probability at least $1/2$ all $s$ rounds end by time $\mu s+\sqrt{Vs}$. After $s$ rounds the root is a leaf, and applying Lemma 9 backwards finds a copy of $H$ in the union of the samples used, which has density at most $\lambda q(\mu s+\sqrt{Vs})$ (when this is at least $1$ there is nothing to prove). Therefore
$$p_c\le5q(\mu s+\sqrt{Vs}),\qquad s\le\log_ch+d_0,$$
and the unrounded values give $5\mu/\log_2c<49$, $25V/\log_2c<363.3$, $25Vd_0<87$, $5\mu d_0<11.72$. $\square$

This proves Theorem 2.

## 5. Verification

The archive contains `verify/checkpoints.txt` (the Appendix in plain text), `verify/rows.json` (the 372 rows for Theorem 2) and nine Python programs that use only the standard library. They refuse to run under `python -O`, since they rely on assertions. From `verify/` run

```text
python3 -B verify.py
python3 -B audit.py
python3 -B recheck.py
python3 -B micro_test.py
python3 -B stress.py
python3 -B certify49.py
python3 -B recheck49.py
python3 -B tree_test.py
```

- `verify.py` checks (7), (11) and the polynomial test for (12) in all 26 rows, reduces all larger sizes to two integer comparisons at $512$, computes both moments in (15) as fractions, and runs the recurrence (16) with rounding down at scale $10^8$. The least value at $l=30j$ is $66\,416\,018$.
- `audit.py` is a second program for the same inequalities. It computes the binomial sums by polynomial multiplication. To check (12) it bounds $e^{-b_0}$ by $(46/125)^{b_0}$ and $\log(1/v_1)$ by the series for $\log((1+x)/(1-x))$ with a geometric bound on the remainder. It obtains the moments from survival probabilities and computes $\Pr(S_j\le30j)$ exactly by distributing the failed blocks among the rounds of each type. It reports $\lfloor10^8\min_{1\le j\le99}\Pr(S_j\le30j)\rfloor=66\,416\,019$.
- `recheck.py` was written from the text of this paper without reading the other two programs. It checks (7), the monotonicity of the bounds, (11) for $2\le j\le7$, (12) at $j=1$ (with the logarithm and exponential evaluated to 80 significant digits plus a margin of $10^{-70}$), the two constants of the tail estimate, the moments, the variance argument for $100\le s<5000$, and the recurrence (16) at scale $10^{30}$. With `--mutate` it halves one table entry and must stop with an assertion error.
- `micro_test.py` enumerates small trees exactly: a single-arc control, 1,458 ordered two-arc instances and nine four-arc examples, testing both intersection regimes of Lemma 4. With `--mutate` it lets a child read its incoming label (and makes the bad events increasing), and must exit with an error.
- `stress.py` checks (2) on all graphs with four vertices, the capacity boundaries in (5), a tree with repeated labels, the sampling schedule of Section 3.5, and runs the programs above with internal mutations and four damaged tables (11 expected rejections) and under `python -O` (4 refusals).
- `certify49.py` checks the constants of Theorem 2: the level sizes and their growth, (20) at all 372 checkpoints, the recursion for $I_2$, (19) in every row, the final constants and the discriminant for the coefficient $51.4$. Upper bounds use 50-digit decimals rounded up, with a margin of $10^{-40}$ on logarithms. With `--mutate` it lowers one table entry and must stop with an assertion error. The option `--make` recreates `rows.json` by search and is not part of the proof.
- `recheck49.py` checks the same constants with integers and fractions only. It was written from the text of Section 4 without using `certify49.py`, and uses another admissible choice of $y$ in Lemma 12.
- `tree_test.py` enumerates 4000 random small trees exactly and tests the inequality for $D_z$ in the proof of Lemma 10, with labels that share coordinates and arbitrary earlier deficits. Leaving out the term $T_jD_z$ must fail.
- `make_table.py` (optional) regenerates the Appendix from the capacities, losses, sample counts and tilts; `python3 -B make_table.py --emit` reproduces `checkpoints.txt` byte for byte.

The logs in `logs/` come from a fresh unpacking of the archive on an Apple M5 Max with Python 3.12.13 (recorded at the head of each log), one process at a time; each program finishes within a minute. Parameters were found by a floating-point search; only the rational values in the text and the two tables enter the proofs.

## 6. Scope and limits

- The programs check the finite inequalities only. The graph reduction, the probabilistic inequalities, the induction and the time domination are written arguments. They were checked by the author and by independent AI referees, not by peer review or in a proof assistant.
- Theorem 2 has the smaller leading coefficient. For small $h$ Theorem 1 can be the better bound.
- None of these coefficients is claimed to be optimal. For $p_E(1+\log_2 h)$ the least admissible coefficient lies in $[2\log2,51.4]$.
- The comparison figure below $32\,764$ for [5] assumes the remainder of the calculation in [5], which we did not check line by line; it is not used in the proof.
- The normalization is that of [4]: ordinary (not induced) copies and both cutoffs at $1/2$. With expected count one, as in [1], $p_E$ changes by a factor between one and two [4, Section 1].

## 7. AI disclosure

Text and code were produced with substantial help from AI systems; the author directed the work and selected the problem.

## References

[1] J. Kahn and G. Kalai, *Thresholds and expectation thresholds*, Combin. Probab. Comput. 16 (2007), no. 3, 495–502, doi:10.1017/S0963548307008474. Conjecture 2 is read in arXiv:math/0603218v2.

[2] E. Mossel, J. Niles-Weed, N. Sun and I. Zadik, *On the second Kahn–Kalai conjecture*, 2022. arXiv:2209.03326v1.

[3] T. Tran, *Fractional expectation thresholds and the "second" Kahn–Kalai conjecture*, 2026. arXiv:2609.20546v2.

[4] OpenAI, *The second Kahn–Kalai conjecture*, manuscript dated 24 September 2026, GitHub repository openai/math, commit 0364b3e0, directory `preprints/The-second-Kahn-Kalai-conjecture-September-24-2026/build/source`. <https://github.com/openai/math/tree/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-second-Kahn-Kalai-conjecture-September-24-2026/build/source>

[5] acprk (GitHub account), *A remark on OpenAI family 176: the constant in the second Kahn–Kalai bound*, draft dated 9 October 2026, GitHub repository acprk/openai-math-remarks, commit 5d85bdd9, file `remarks/R13-kahn-kalai-constant/note.tex`. <https://github.com/acprk/openai-math-remarks/blob/5d85bdd9e13f4ba837e72f295f78a9300c9e835b/remarks/R13-kahn-kalai-constant/note.tex>

[6] Q. Dubroff, J. Kahn and J. Park, *On the "second" Kahn–Kalai conjecture*, 2025. arXiv:2508.14269v1.

[7] Q. Dubroff, J. Kahn and J. Park, *On the "second" Kahn–Kalai conjecture: cliques, cycles, and trees*, 2025. arXiv:2510.02005v2.

\newpage

## Appendix. Checkpoints for one block

The columns are the number of samples $i$, the parameter $b_0$ of (12) and the seven failure bounds. Each row uses $t=i/4$. Decimal entries are exact, with `e-` indicating a negative power of ten. A failed block costs 94 samples. The last two bounds needed for (11) follow from (14). The same data are in `verify/checkpoints.txt`.

```text
 i  b    v1      v2       v3       v4       v5       v6       v7
23  1 0.769   0.603    0.298  0.00308  2.25e-5 8.46e-11 1.39e-19
24  1  0.65   0.368    0.163 0.000975  4.97e-6 5.27e-12 5.68e-22
25  2 0.551   0.255   0.0996 0.000395  1.28e-6 3.69e-13 2.91e-24
26  2 0.481    0.19   0.0655 0.000188  3.48e-7 2.86e-14 1.84e-26
27  2  0.43   0.148   0.0455  9.64e-5  9.94e-8 2.45e-15 1.41e-28
28  2 0.391   0.118   0.0329  5.15e-5  2.98e-8 2.29e-16 1.28e-30
29  3 0.353  0.0962   0.0243  2.82e-5  9.31e-9 2.33e-17 1.38e-32
30  3 0.321  0.0798   0.0183  1.58e-5  3.03e-9 2.56e-18 1.73e-34
31  3 0.295  0.0672    0.014  8.99e-6  1.03e-9 3.02e-19  2.5e-36
32  3 0.272  0.0574   0.0108  5.22e-6 3.57e-10 3.81e-20 4.14e-38
34  4 0.233  0.0431  0.00657  1.85e-6 4.79e-11 7.35e-22 1.65e-41
36  4 0.201  0.0334  0.00413  6.96e-7 7.22e-12 1.78e-23 1.03e-44
38  4 0.175  0.0265  0.00267  2.76e-7 1.21e-12 5.26e-25 9.54e-48
40  4 0.153  0.0213  0.00176  1.15e-7 2.21e-13 1.87e-26 1.27e-50
42  5 0.134  0.0174  0.00119  4.99e-8 4.39e-14 7.78e-28 2.34e-53
44  5 0.118  0.0144 0.000813  2.26e-8 9.41e-15 3.77e-29 5.75e-56
48  5 0.093  0.0101 0.000403  5.11e-9 5.29e-16 1.31e-31 7.61e-61
52  6 0.073 0.00727 0.000211  1.31e-9 3.75e-17 7.14e-34 2.48e-65
56  6 0.058 0.00539 0.000116 3.68e-10 3.23e-18 5.75e-36 1.74e-69
59  6 0.049 0.00436  7.62e-5 1.51e-10 5.75e-19 1.93e-37 2.07e-72
63  7 0.039 0.00335  4.49e-5 4.93e-11 6.57e-20  2.7e-39 4.34e-76
69  7 0.028 0.00232  2.16e-5 1.05e-11 3.25e-21 7.25e-42 3.46e-81
74  7 0.021 0.00175  1.23e-5 3.17e-12 3.22e-22 7.65e-44 4.15e-85
80  8 0.015 0.00128  6.56e-6 8.39e-13 2.45e-23  4.8e-46 1.77e-89
84  8 0.012 0.00105  4.43e-6 3.66e-13 4.88e-24 2.01e-47 3.26e-92
94  8 0.007 0.000666   1.8e-6 5.38e-14 1.19e-25 1.34e-50 1.62e-98
```

For example, eight units of time correspond to $i=32$ samples. Starting that block with index 1 gives a failure bound of $0.272$, whereas starting with index at least 2 gives $0.0574$. A round beginning at index 1 guarantees that the next round, if needed, starts at index 2 or higher.
