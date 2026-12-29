---
title: 'Acyclic products $P_1\cdots P_t=\lambda$ of values of $t\ge3$ independent permutations: distinct-value solutions number at least $(1-o(1))$ times the average when $\sum_jn_j^2=o(N)$'
subtitle: "(proofs on paper, finite cases checked by computer)"
author: "Aditya Reddy Pullagurla (decomposition.ai)"
date: "29 December 2026 · Zenodo DOI assigned at upload · Preprint, not peer reviewed"
geometry: margin=1in
fontsize: 11pt
colorlinks: true
linkcolor: blue
urlcolor: blue
header-includes:
  - \usepackage{amsmath,amssymb,booktabs,graphicx,xurl,etoolbox,microtype,float,fvextra,adjustbox}
  - \floatplacement{figure}{!htbp}
  - \setlength{\emergencystretch}{4em}
  - \hbadness=10000
  - \hfuzz=1pt
  - \renewcommand{\setminus}{\mathbin{\backslash}}
  - \AtBeginEnvironment{longtable}{\footnotesize\setlength{\tabcolsep}{4pt}\renewcommand{\arraystretch}{1.15}}
---

# Abstract {-}

Let $G$ be a finite group of order $N$ and let $\pi_1,\dots,\pi_t$ be independent uniform permutations of $G$. Outputs of constructions such as sums of permutations lead to systems of $e$ equations $P_1^{(m)}\cdots P_t^{(m)}=\lambda_m$, in which the $a$-th unknown of every equation is a value of $\pi_a$ and an unknown may occur in several equations. If no cycle of equations closes, Patarin's "mirror" heuristic says that the number of solutions whose values of each permutation are pairwise distinct ("valid" solutions) is at least about the average $\prod_{a}(N)_{p_a}/N^e$ over the constants $\lambda_m$, where $p_a$ unknowns are values of $\pi_a$ and $(N)_p=N(N-1)\cdots(N-p+1)$. For equations $P_a=P_b\lambda$ in two unknowns of one permutation, Note 000108 of anthropics/crypto-notes proves that every non-degenerate system has at least the average when the cubes of the component sizes sum to at most $N/8$ (with several permutations it gives a factor that can be below 1), and shows that a condition linear in the size $\xi_{\max}$ of the largest component, $\xi_{\max}p=o(N)$ for $p$ unknowns, does not make the count approach the average up to a factor tending to 1. Equations in more than two unknowns are an open problem of Cogliati, Dutta, Nandi, Patarin and Saha (EUROCRYPT 2023).

We prove that for $t\ge3$ the linear condition is enough, as a one-sided bound. If $n_1,\dots,n_k$ are the sizes of the components with at least one equation (unknowns occurring in no equation are not counted) and $q=\frac1N\sum_jn_j^2\le\frac1{17}$, the number of valid solutions is at least $\exp(-3.6q^2)\prod_a(N)_{p_a}/N^e$; since $q\le\xi_{\max}p/N$, the factor tends to 1 whenever $\xi_{\max}p=o(N)$. The key fact is that, under the uniform distribution on all solutions (no distinctness required) of such a system of equations in at least three unknowns, any two unknowns are exactly independent and uniform (Theorem 1; this is known: it follows from results of Kothari, Mori, O'Donnell and Witmer on planted distributions, and for linear equations over finite fields from results of Cogliati, Jha, Naccache, Nandi and Saha, ASIACRYPT 2025; we include a short direct proof). This removes the codegree term that forces cubes in the two-unknown case. The general form (Theorem 3) allows arbitrary forbidden sets of values and uses no symmetry; it needs $\sum_jn_j^2/(\alpha_jN)\le1/16$ and $\sigma_{i-1}\hat u_i\le1/16$ over the components with at least one equation, and keeps an exact factor for each unknown that occurs in no equation. We also give exact counts showing that the factor cannot be 1 for any $t\ge3$, a two-permutation version of the known failure of the linear condition for two unknowns, a bound $1-(t-2)p^3/N^2$ for components of every size (when each equation has its unknowns in distinct classes and every class has at most $N/(2(t-1))$ unknowns), and the consequence for products of $t$ independent permutations evaluated on a fixed hypertree of distinct inputs. The proofs are written in full. Two exact-arithmetic programs, written separately, and a stress file check finite cases. We found no earlier proof of Theorem 2 and of the other statements beyond those credited (dated search, 29 December 2026); this is not a claim of priority.

# 1. Introduction and prior work

## 1.1 Systems of equations and the main term

Let $G$ be a finite group of order $N$ with identity $1$, written multiplicatively (the results hold for non-abelian $G$). Fix $t\ge2$ and *classes* $1,\dots,t$; an unknown of class $a$ stands for a value of a permutation $\pi_a$ of $G$. A *position-aligned system* consists of finite sets $V_1,\dots,V_t$ of unknowns, $|V_a|=p_a$, $p=\sum_ap_a$, signs $\varepsilon_1,\dots,\varepsilon_t\in\{\pm1\}$ and $e$ equations
$$P_{v_{m,1}}^{\varepsilon_1}P_{v_{m,2}}^{\varepsilon_2}\cdots P_{v_{m,t}}^{\varepsilon_t}=\lambda_m\qquad(1\le m\le e,\ v_{m,a}\in V_a,\ \lambda_m\in G).\tag{1.1}$$
We regard each equation as the hyperedge $\{v_{m,1},\dots,v_{m,t}\}$ on the vertex set $V=V_1\sqcup\dots\sqcup V_t$, and we assume that this hypergraph is *Berge-acyclic*: its bipartite vertex–edge incidence graph is a forest. (Equivalently, no cyclic sequence of at least two distinct equations links distinct unknowns, and in particular two equations share at most one unknown.) A *solution* is an assignment $V\to G$ satisfying (1.1); it is *valid* if unknowns of the same class get pairwise distinct values. Write $\mathcal N$ for the number of valid solutions.

The values of $\pi_a$ on $p_a$ distinct inputs form a uniform tuple among the $(N)_{p_a}$ injective tuples, independently for different $a$. Each assignment with pairwise distinct values in every class satisfies (1.1) for exactly one choice of $(\lambda_1,\dots,\lambda_e)$, so the average of $\mathcal N$ over the $N^e$ choices of constants is
$$\overline{\mathcal N}=\frac{\prod_{a=1}^t(N)_{p_a}}{N^e},$$
and, when $p_a\le N$ for all $a$, $\mathcal N/\overline{\mathcal N}$ is the ratio of the probability of the output $(\lambda_m)_m$ under the construction to its probability under a uniform random function. A lower bound $\mathcal N\ge(1-\delta)\overline{\mathcal N}$ for all constants bounds a distinguishing advantage by $\delta$ (Corollary 7). Patarin's mirror theory asks for such bounds far beyond the birthday bound $\sqrt N$.

The components of the hypergraph are *linear hypertrees*. Let $n_1\ge\dots\ge n_k$ be the numbers of unknowns of the components with at least one equation (so $n_j\ge t$), and $\xi_{\max}$ the largest component size. A component with $e_j$ equations has $n_j=(t-1)e_j+1$ unknowns.

## 1.2 What was known

For $t=2$, equations $P_a\pm P_b=\lambda$ over bit strings and more generally $P_a=P_b\lambda$ in any group, Note 000108 of the public repository anthropics/crypto-notes [Cl26] proves the exact bound $\mathcal N\ge\overline{\mathcal N}$ for every non-degenerate system (one that implies no equality $P_a=P_b$, $a\ne b$) of one class with $p\le N$ unknowns whenever $\sum_jn_j^3\le N/8$ [Cl26, Theorem 1.2], with versions for forbidden values [Cl26, Corollary 3.2] and for several permutations [Cl26, Corollary 6.1]; with several classes the bound has a factor $\exp(m'/2-4sm)$, which can be below 1 (two equations $P_i=Q_i\lambda_i$ with $\lambda_1\ne\lambda_2$ have $N(N-2)<(N-1)^2$ solutions [Cl26, Section 6.1]). The proof places the components greedily and controls all correlations with one trace inequality; its core is a theorem on independent random sets with a common symmetry [Cl26, Theorem 3.1] under two hypotheses, *Intersection* ($|B_i\cap B_j|\le w_i$ almost surely) and *Codegree* ($\Pr[x,y\in B_i]\le w_i/N$), with weights $w_i\ge2$. For $t=2$ a component's solutions are the translates of one set, so the probability that a component covers two given points can be as large as order $n_i/N$, and the cubes come from $\sum_jw_jn_j^2$ with $w_j=n_j$.

Over bit strings the cube is necessary: lines in affine planes give systems that violate the exact bound although $\xi_{\max}p\le N/68$ [Cl26, Example 5.2], and there is no $c>0$ for which $\xi_{\max}p\le cN$ implies it [Cl26, Remark 5.5]. The archive of open problems at aicr.info states a conjecture for pairwise XOR systems over bit strings [AICR]: its main statement assumes that the number of unknowns and $\xi_{\max}$ are $o(N^{1/2})$, and a form for forests asks that the bound hold up to a factor tending to 1 whenever $\xi_{\max}p=o(N)$; [Cl26, Section 5.2] calls this an approximate form of the linear condition. For $t=2$ this fails for larger $p$: with $N=2^{12k}$, $k\ge3$, $\xi=N^{1/4}$ and $p=N^{2/3}$, [Cl26, Theorem 5.3] gives a system whose factor is at most $\exp(-N^{1/4}/50)$ [Cl26, Section 5.2].

Equations in more than two unknowns are Open Problem 5 of Cogliati, Dutta, Nandi, Patarin and Saha [CDNPS23] (as cited in [Cl26, Section 6.4]; we have read only the abstract of [CDNPS23]). [Cl26, Remark 6.5(b)] observes that its Theorem 3.1 applies to equations in more than two unknowns when no two equations share an unknown, each equation has at most one unknown in each class, and the solution sets have a common symmetry group transitive on the values of each class. For position-aligned systems the group $G^{t-1}$ acting as in Section 3.3 is such a symmetry also when equations share unknowns, so after conditioning each component on its valid solutions [Cl26, Theorem 3.1] with $w_j=n_j$ applies to them as well, under the cubic condition $\sum_jn_j^3\le N/8$ and the capacity condition $p_c\le N$ in every class (unknowns occurring in no equation included). For acyclic non-degenerate systems of XOR equations $P_a\oplus P_b=\lambda$ over bit strings with all unknowns distinct and $p\le N$, a union bound gives $\mathcal N\ge(1-\xi_{\max}p^3/N^2)\overline{\mathcal N}$ [CLLL21, Lemma 3] (as cited in [Cl26, Remark 5.4]; we have not read [CLLL21]). It does not hold for sums in other groups: in $\mathbb Z/32$ the single equation $P_1+P_2=0$ has 30 solutions with distinct entries, fewer than $(1-2\cdot2^3/32^2)(32)_2/32$. Pairwise equations among three secret permutations over bit strings are treated by Chakraborty and Saha [CS25], and outputs built from pairwise differences of masked permutation values over abelian groups by Bhaumik [Bha26]; we have read only the abstracts of these two works, which concern equations in two unknowns. For sums of permutations with no shared inputs over abelian groups (vertex-disjoint equations), Fourier-analytic bounds stronger than Corollary 7 below are given in [BGGJ26].

Closest to this paper is the work of Cogliati, Jha, Naccache, Nandi and Saha [CJNNS25] (we read the full version, version captured 14 November 2026). They study acyclic linear systems over a finite field $\mathbb F_N$ of $Q$ equations in $r$ unknowns, each equation with $k$ non-zero coefficients, with $t$ classes of unknowns ($0<Q$ and $Q,t<r$), distinctness within classes and forbidden sets (column-uniform: each unknown has one coefficient in all its equations, and for $k\ge2$ unknowns of the same class have the same coefficient [CJNNS25, Definition 8]). Their Propositions 1 and 3 show that an acyclic $k$-regular coefficient matrix ($k\ge2$) keeps full row rank after deleting any $k-1$ columns; for $k\ge3$ this gives the case of linear equations over $\mathbb F_N$ of Theorem 1(1)–(3) below. Their Theorem 1 (Partite Bound) gives, for such partite systems with $k=t\ge3$ with forbidden sets $R_j$ of sizes $s_j\le s$ and $\xi_S(s+Q)\le N/2$, where $\xi_S$ is the largest number of unknowns in a component, that the number of solutions is at least $(1-\varepsilon)\prod_j(N-s_j)_{r_j}/N^Q$ [CJNNS25, equation (7)], where $r_j$ is the number of unknowns of class $j$ and $\varepsilon$ is bounded above by a sum of terms including the first-order term $\sum_i2tQ_i^2/N$ over the non-isolated components ($Q_i\ge2$ their numbers of equations) and $6Q(s+Q)^t/N^t$; for $t=3$ the latter limits the bound to about $N^{3/4}$ equations, and they apply it to constructions up to that range. Theorem 2 has a second-order error $3.6q^2$ with $q=\sum_jn_j^2/N$, holds in every finite group, and allows $p$ of order $N$ when the components are small; it has no forbidden sets. A referee also pointed out that Theorem 1(1)–(3) follows in general from the planted-distribution results of Kothari, Mori, O'Donnell and Witmer [KMOW17, Theorem 5.12 and equation (8)]: their constraint distributions are assumed $(\tau-1)$-wise uniform, and with $\tau=3$ and the (pairwise uniform) uniform distributions on the solutions of single equations of arity at least 3, every pair of unknowns has empty closure, because a non-empty forest of constraints of degree at least 3 has at least three leaves (padding with isolated unknowns if necessary). We have read these statements of [KMOW17] but give our own direct proof; we do not claim Theorem 1 as new.

## 1.3 What this paper proves

**Pairwise independence (Theorem 1).** In a Berge-acyclic system whose equations each have at least three unknowns, over any finite group, the solutions with no distinctness condition form a set of size $N^{n-e}$ on each component, and under the uniform distribution on this set any two distinct unknowns of a component are independent and uniform on $G\times G$. For an equation in two unknowns, one is a function of the other. This is known ([KMOW17]; for linear equations over finite fields [CJNNS25]); we include a direct proof.

**Linear condition for $t\ge3$ (Theorem 2, Corollary 2.1).** For position-aligned systems with $t\ge3$ and $q=\frac1N\sum_jn_j^2\le\frac1{17}$ (sum over the components with at least one equation), $\mathcal N\ge\exp(-3.6q^2)\,\overline{\mathcal N}$. In particular $\mathcal N\ge(1-3.6(\xi_{\max}p/N)^2)\overline{\mathcal N}$ when $\xi_{\max}p\le N/17$, which is the analogue for $t\ge3$ of the forest form of the conjecture of [AICR] (that conjecture itself concerns pairwise XOR systems). Proposition 2.2 shows that for $t=2$ it fails also for two classes. Figure 1(b) compares the range with the cubic condition.

**Forbidden values, no symmetry (Theorem 3).** A lower bound for the number of valid solutions avoiding arbitrary forbidden sets $F_c$, relative to the product of the numbers $M_j(F)$ of valid component solutions and greedy-process avoidance factors $b_i^\#(F)$, times an exact factor $\max(0,N-|F_{c(i)}|-\sigma_{i-1,c(i)})$ for each unknown $T_i$ that occurs in no equation ($\sigma_{i-1,c}$ the number of earlier unknowns of its class $c(i)$), under the two load conditions $\sum_jn_j^2/(\alpha_jN)\le1/16$, where $\alpha_j=M_j(F)/N^{n_j-e_j}$, and $\sigma_{i-1}\hat u_i\le1/16$, both taken over the components with at least one equation. It follows the greedy process of [Cl26] without its symmetry and Intersection hypotheses; the new step is the trace bound of Lemma 3.4, which uses Theorem 1.

**Other statements.** Proposition 4: for systems in which every equation has $t\ge3$ unknowns in $t$ distinct classes, $\mathcal N\ge(1-(t-1)(t-2)e\max_cp_c^2/N^2)\overline{\mathcal N}\ge(1-(t-2)p^3/N^2)\overline{\mathcal N}$ when $\max_cp_c\le N/(2(t-1))$, for components of every size (no factor $\xi_{\max}$), and $\mathcal N_F>0$ when $|F_c|+p_c-1<N/(t-1)$. Proposition 5: exact counts for two equations, showing that the factor 1 fails for every $t\ge3$ (for two disjoint equations, the counts per solution of the first equation equal the numbers of walks of length $t$ in the complete graph on $N$ vertices from a fixed vertex to itself, for equal constants, or to another fixed vertex, for distinct constants [Sta12, Example 4.7.5]; for the star the length is $t-1$; as a referee noted, the ratios $B_iA_i^{-1}$ of the partial products $A_i=P_1\cdots P_i$ and $B_i=P'_1\cdots P'_i$ of the two solutions, which run from $1$ to $\lambda_2\lambda_1^{-1}$, give the bijection, with the repeated initial vertex dropped for the star). Proposition 6: for one permutation (over $\mathbb F_2^n$, $N=2^n\ge8$, all unknowns values of one permutation) two equations on disjoint triples with equal constants already give fewer than $(N)_6/N^2$ solutions, so the exact bound fails there too (after translating by $\lambda$, this count is 72 times the number $a_1$ of pairs of disjoint blocks in the Steiner triple system of lines of the projective space over $\mathbb F_2$ [GGM95], as a referee noted); this does not contradict an approximate bound like Theorem 2, which we do not treat for one permutation. Corollary 7: for $t\ge3$ and a fixed hypertree of distinct inputs, the total variation distance between products of $t$ independent permutations and uniform outputs is at most $3.6q^2$ when $q\le1/17$, and at most $(t-1)(t-2)e\max_ap_a^2/N^2$ when $\max_ap_a\le N/(2(t-1))$.

![(a) A 3-partite Berge-acyclic system (schematic): each grey triangle is one equation $P_aQ_bR_c=\lambda$, and the colour of an unknown says which permutation it is a value of. The four components have $n_j=7,5,3,1$ unknowns. (b) The largest $p/N$ covered when all components have size $\xi$, from the exact conditions: Theorem 2 needs $\sum_jn_j^2=\xi p\le N/17$ (solid), while the cubic condition $\sum_jn_j^3=\xi^2p\le N/8$ under which [Cl26, Theorem 3.1] applies (dashed) allows a factor $8\xi/17$ fewer unknowns. Drawn by `paper/figures/make_figure1.py`.](figures/figure1_hyperforest.pdf){width=100%}

| Source | Equations | Condition | Bound on $\mathcal N/\overline{\mathcal N}$ |
|---|---|---|---|
| [Cl26, Thm. 1.2, Cor. 6.1] | $t=2$, difference equations $P_a=P_b\lambda$, any group, non-degenerate | $\sum_jn_j^3\le N/8$ | $\ge1$ (one class); $\ge\exp(m'/2-4sm)$ (several classes) |
| [Cl26, Rem. 5.5, Sec. 5.2] (examples) | $t=2$, $\mathbb F_2^n$, one class | $\xi_{\max}p\le cN$, or $\xi_{\max}p=o(N)$ | some system $<1$; some system $\to0$ |
| [CLLL21, Lemma 3] (as cited in [Cl26]) | $t=2$, XOR over bit strings, all unknowns distinct, non-degenerate | $p\le N$ | $\ge1-\xi_{\max}p^3/N^2$ |
| [CJNNS25, Thm. 1] | $t\ge3$ classes, $k=t$ unknowns per equation, partite, column-uniform linear over $\mathbb F_N$, $0<Q$, $Q,t<r$, forbidden sets of size $\le s$ | $\xi_S(s+Q)\le N/2$, $Q$ equations | $\ge1-\varepsilon$ relative to the forbidden-set mean [CJNNS25, (7)]; $\varepsilon$ bounded by terms including $\sum_i2tQ_i^2/N$ (non-isolated components, $Q_i\ge2$ equations) $+\,6Q(s+Q)^t/N^t$ |
| [Cl26, Rem. 6.5(b)] | $t\ge3$, no shared unknowns, at most one unknown per class in each equation, common transitive symmetry | as Thm. 3.1 | as Thm. 3.1 |
| Theorem 2 (here) | $t\ge3$, position-aligned, any group | $q=\sum_jn_j^2/N\le1/17$ | $\ge\exp(-3.6q^2)$ |
| Proposition 4 (here) | $t\ge3$, distinct classes in each equation, any component sizes | $\max_cp_c\le N/(2(t-1))$ | $\ge1-(t-2)p^3/N^2$ |
| Proposition 5 (here, example) | $t\ge3$, $e=2$ | exact | $<1$ for suitable constants |
| Proposition 2.2 (here, example) | $t=2$, two classes, $\mathbb F_2^n$, $n=12m$, $m\ge3$ | $\xi_{\max}p\le4N^{11/12}$ | some system $\le\exp(-N^{1/4}/50+2N^{-1/6})$ |

Table: Lower bounds for the number of valid solutions of Berge-acyclic systems, relative to the average $\overline{\mathcal N}$; rows marked "example" give systems showing that a bound fails; ratios are for $p_c\le N$ in every class (otherwise $\overline{\mathcal N}=0$). For [Cl26], $s=\frac1N\sum_jn_j^3$, $m=\frac1N\sum_jn_j(n_j-1)$ and $m'=\frac1N\sum_{j,c}n_{jc}(n_{jc}-1)$ [Cl26, Corollary 6.1]; for [CJNNS25] only two of the terms bounding $\varepsilon$ are shown.

## 1.4 Search

On 29 December 2026 we searched arXiv, OpenAlex (and the works citing [CDNPS23] and [Cl26]'s sources), Crossref, zbMATH Open, TheoremSearch, Zenodo (also sorted by date for "mirror theory" and "mirror theorem" Patarin), DataCite, the Hexagon preprint server, GitHub (repositories, issues and pull requests, including the repository of the aicr.info archive and anthropics/crypto-notes, whose public history has not changed since the cited commit) and about 230 public proof repositories, for the labels and for the objects in words ("mirror theory more than two unknowns hypergraph", "sum of three permutations beyond birthday", "mirror theory linear condition", "equations in more than two unknowns permutations"); the sweep returned 729 hits and we read the plausible ones (log in the archive). The automated sweep missed [CJNNS25] and [KMOW17], which a referee pointed out. We found no earlier proof of Theorem 2, Corollaries 2.1 and 7, Theorem 3, Propositions 2.2 and 4–6; Theorem 1 is known (see Section 1.2); Proposition 2.2 is a direct transfer of [Cl26, Theorem 5.3], Propositions 5 and 6 are elementary counts that also follow from known enumerations ([Sta12, Example 4.7.5] and [GGM95], pointed out by a referee), and the lemmas behind Theorem 3 other than Lemma 3.4 are those of [Cl26, Section 4] with the changes stated there. This is not a claim of priority.

# 2. Results

Throughout, $G$ is a finite group of order $N\ge2$. More generally than (1.1), an *equation of arity $s\ge2$* on distinct unknowns $v_1,\dots,v_s$ is
$$c_0P_{v_1}^{\varepsilon_1}c_1P_{v_2}^{\varepsilon_2}c_2\cdots P_{v_s}^{\varepsilon_s}c_s=1\qquad(c_i\in G,\ \varepsilon_i\in\{\pm1\}).\tag{2.1}$$
A *system* is a finite set $V$ of unknowns (for Proposition 2.2 we also allow equations of arity 2), a partition $V=V_1\sqcup\dots\sqcup V_r$ into classes (class of $u$: $c(u)$), and equations of the form (2.1) whose hypergraph is Berge-acyclic. For forbidden sets $F_1,\dots,F_r\subseteq G$, a solution is *valid* if $P_u\notin F_{c(u)}$ for all $u$ and $P_u\ne P_v$ whenever $u\ne v$ and $c(u)=c(v)$; $\mathcal N_F$ is the number of valid solutions, $\mathcal N=\mathcal N_\emptyset$. The components $T_1,\dots,T_{k'}$ are ordered so that $n_1\ge\dots\ge n_k\ge2$ (components with equations; $n_k\ge3$ when all equations have arity at least 3) and $n_{k+1}=\dots=n_{k'}=1$; $e_j$ is the number of equations of $T_j$, $n_{jc}=|V(T_j)\cap V_c|$, $\sigma_{j,c}=\sum_{l\le j}n_{lc}$, $\sigma_j=\sum_{l\le j}n_l$.

**Theorem 1 (pairwise independence).** *Let $T$ be a connected system whose equations all have arity at least 3, with $n$ unknowns and $e$ equations, and let $\mu^0$ be the uniform distribution on its set $\mathcal S^0(T)\subseteq G^{V(T)}$ of solutions (no distinctness or forbidden values). Then*

1. *$|\mathcal S^0(T)|=N^{n-e}$;*
2. *$\Pr_{\mu^0}[P_u=x]=1/N$ for every unknown $u$ and $x\in G$;*
3. *$\Pr_{\mu^0}[P_u=x,\,P_v=y]=1/N^2$ for all distinct unknowns $u,v$ and $x,y\in G$;*
4. *for forbidden sets $F_c$, the fraction $\alpha(F)=M(F)/N^{n-e}$ of valid solutions among all solutions, $M(F)$ the number of valid solutions of $T$, satisfies $\alpha(F)\ge1-\frac1N\sum_cn_c|F_c|-\frac1N\sum_c\binom{n_c}2$, where $n_c=|V(T)\cap V_c|$; and if $M(F)>0$ and $\mu$ is the uniform distribution on the valid solutions, then $\Pr_\mu[P_u=x]\le\frac1{\alpha(F)N}$ and $\Pr_\mu[P_u=x,P_v=y]\le\frac1{\alpha(F)N^2}$ for $u\ne v$.*

*For an equation $P_uP_v^{-1}=\lambda$ of arity 2, (3) fails: $\Pr[P_u=x,P_v=y]=\frac1N\mathbf 1[x=\lambda y]$.*

**Theorem 2 (linear condition for $t\ge3$).** *Let $t\ge3$ and consider a position-aligned system (1.1) over $G$ with Berge-acyclic hypergraph, and let $q=\frac1N\sum_{j=1}^kn_j^2$. If $q\le\frac1{17}$, then*
$$\mathcal N\;\ge\;\exp(-3.6\,q^2)\,\frac{\prod_{a=1}^t(N)_{p_a}}{N^e}.$$

**Corollary 2.1.** *Under the assumptions of Theorem 2, if $\xi_{\max}p\le N/17$, then $\mathcal N\ge(1-3.6\,\xi_{\max}^2p^2/N^2)\,\overline{\mathcal N}$. Consequently, for every sequence of such systems with $t\ge3$ and $\xi_{\max}p/N\to0$, $\mathcal N\ge(1-o(1))\overline{\mathcal N}$ uniformly in the constants.*

**Proposition 2.2 (two classes, $t=2$).** *Let $m\ge3$, $N=2^{12m}$ and $G=\mathbb F_2^{12m}$. There is a Berge-acyclic system of equations $P\oplus Q=\lambda$, with $P$ in class 1 and $Q$ in class 2, that implies no equality between two unknowns of the same class, with $\xi_{\max}p\le4N^{11/12}$ and*
$$\mathcal N\le\exp\bigl(-N^{1/4}/50+2N^{-1/6}\bigr)\,\overline{\mathcal N}.$$

**Theorem 3 (forbidden values, no symmetry).** *Consider a system whose equations all have arity at least 3, with classes $V_1,\dots,V_r$ and forbidden sets $F_1,\dots,F_r$, and assume $M_j=M_j(F)>0$ for $j\le k$. Let $\Omega=\bigsqcup_c(G\setminus F_c)\times\{c\}$, let $\mu_j$ be the distribution of the set $B_j=\{(P_u,c(u)):u\in V(T_j)\}\subseteq\Omega$ for a uniform valid solution of $T_j$, and put*
$$u_j(z)=\Pr[z\in B_j],\quad\hat u_j=\max_zu_j(z),\quad\alpha_j=\frac{M_j}{N^{n_j-e_j}},\quad\tilde\kappa_F=\sum_{j=1}^k\frac{n_j^2}{\alpha_jN},\quad\gamma_F=\sum_{1\le j<i\le k}\mathbb E\,(|B_i\cap B_j|-1)_+,$$
*with $B_1,\dots,B_k$ independent. Let $U_0=\emptyset$ and $U_j=U_{j-1}\cup B'_j$, where $B'_j$ has the law $\mu_j$ conditioned on $B'_j\cap U_{j-1}=\emptyset$, let $q_{i-1}(z)=\Pr[z\in U_{i-1}]$ and $b_i^\#(F)=\mathbb E_{S\sim\mu_i}\prod_{z\in S}(1-q_{i-1}(z))$. If $\tilde\kappa_F\le\frac1{16}$ and $\sigma_{i-1}\hat u_i\le\frac1{16}$ for $1\le i\le k$, then*
$$\mathcal N_F\;\ge\;\Bigl(\prod_{j=1}^kM_j\Bigr)\prod_{i=k+1}^{k'}\max\bigl(0,N-|F_{c(i)}|-\sigma_{i-1,c(i)}\bigr)\cdot\exp\Bigl(\tfrac{13}{15}\gamma_F-3.13\,\tilde\kappa_F^2\Bigr)\prod_{i=1}^kb_i^\#(F),$$
*where $c(i)$ is the class of the unknown of the singleton component $T_i$.*

The hypotheses hold whenever $\sum_jn_j^2\le\alpha_*N/16$ with $\alpha_*=\min_{1\le j\le k}\alpha_j$ (Section 3.2; $k\ge1$). Theorem 3 is not a closed formula: $b_i^\#(F)$ depends on the greedy process. Under a transitive symmetry, as in Theorem 2, it is explicit.

**Proposition 4 (components of every size).** *Let $t\ge3$ and consider a system in which every equation has arity $t$ and its $t$ unknowns lie in $t$ distinct classes, with forbidden sets $F_c$. Root each component, order all equations from the roots outwards, and let $u_{\mathrm{root},j}$ and $u_{s,1},\dots,u_{s,t-1}$ be the numbers of values already excluded ($|F_c|$ plus the unknowns of the same class placed earlier) in the class of the root of $T_j$ and in the classes of the $t-1$ new unknowns of equation $s$, at the moment they are placed. Then*
$$\mathcal N_F\;\ge\;\prod_{j=1}^{k'}\max(0,N-u_{\mathrm{root},j})\cdot\prod_{s=1}^eN^{t-2}\max\Bigl(0,1-\sum_{a=1}^{t-1}\frac{u_{s,a}}N\Bigr).$$
*In particular (i) $\mathcal N_F>0$ if $|F_c|+p_c-1<N/(t-1)$ for every class $c$; and (ii) if $F=\emptyset$ and $\max_cp_c\le\frac N{2(t-1)}$, then*
$$\mathcal N\;\ge\;\Bigl(1-\frac{(t-1)(t-2)\,e\,\max_cp_c^2}{N^2}\Bigr)\overline{\mathcal N}\;\ge\;\Bigl(1-\frac{(t-2)p^3}{N^2}\Bigr)\overline{\mathcal N},\qquad\overline{\mathcal N}=\frac{\prod_c(N)_{p_c}}{N^e}.$$

For $t=2$ and one class, two components of size about $\sqrt N$ can leave a system with no valid solution ([Pat17, Example 5] as cited in [Cl26, Section 7]), so (i) has no analogue there.

**Proposition 5 (two equations).** *Let $t\ge3$, classes $1,\dots,t$ and $\lambda_1,\lambda_2\in G$. The system $P_1\cdots P_t=\lambda_1$, $P'_1\cdots P'_t=\lambda_2$ ($P_a,P'_a$ of class $a$) has*
$$\mathcal N=N^{t-2}\bigl((N-1)^t-(-1)^t\bigr)\ \ (\lambda_1\ne\lambda_2),\qquad\mathcal N=N^{t-2}\bigl((N-1)^t+(-1)^t(N-1)\bigr)\ \ (\lambda_1=\lambda_2),$$
*against $\overline{\mathcal N}=N^{t-2}(N-1)^t$, and the system $P_0P_2\cdots P_t=\lambda_1$, $P_0P'_2\cdots P'_t=\lambda_2$ with $\lambda_1\ne\lambda_2$ has $\mathcal N=N^{t-2}((N-1)^{t-1}-(-1)^{t-1})$ against $\overline{\mathcal N}=N^{t-2}(N-1)^{t-1}$. In particular, for every $t\ge3$ and $N\ge3$ some choice of constants gives $\mathcal N<\overline{\mathcal N}$.*

**Proposition 6 (one permutation).** *Let $G=\mathbb F_2^n$, $N=2^n\ge8$ and $\lambda\in G$. The number of $(P_1,\dots,P_6)\in G^6$ with pairwise distinct entries, $P_1\oplus P_2\oplus P_3=\lambda$ and $P_4\oplus P_5\oplus P_6=\lambda$ is $(N-1)(N-2)(N-4)(N-8)<(N)_6/N^2$.*

So if all unknowns are values of one permutation, the exact bound fails already for two equations with $\xi_{\max}=3$ (and the count is 0 for $N=8$); [Cl26, Remark 6.5] gives a one-equation example with four unknowns. The ratio here is $1-15/((N-3)(N-5))$, which is above the factor $\exp(-3.6q^2)$ of Theorem 2 when $q=18/N\le1/17$, so Proposition 6 does not show that an approximate bound fails for one permutation. Our proof of Theorem 2 uses $t$ different permutations (through the symmetry of Section 3.3), and we do not treat one permutation.

**Corollary 7 (products of permutations on a hypertree of inputs).** *Let $t\ge3$, let $\pi_1,\dots,\pi_t$ be independent uniform permutations of $G$, and let a position-aligned Berge-acyclic hypergraph with equations $m=1,\dots,e$ have distinct inputs $x_v\in G$ for the unknowns $v\in V_a$ of each class. Let $Y=(\pi_1(x_{v_{m,1}})\cdots\pi_t(x_{v_{m,t}}))_{m=1}^e\in G^e$. Then*
$$\mathrm{TV}\bigl(Y,\mathrm{Unif}(G^e)\bigr)\le3.6\,q^2\quad\text{if }q=\tfrac1N\textstyle\sum_jn_j^2\le\tfrac1{17},\qquad\mathrm{TV}\bigl(Y,\mathrm{Unif}(G^e)\bigr)\le\frac{(t-1)(t-2)e\max_ap_a^2}{N^2}\quad\text{if }\max_ap_a\le\tfrac N{2(t-1)}.$$

**Computational result 8.** *The programs in `verify/` confirm, in exact integer and rational arithmetic:*

- *Theorem 1(1)–(3) for 49 hypertrees ($602$ pairs of unknowns) by Method A and 32 hypertrees ($312$ pairs) by Method B (backtracking over $G^n$), over $\mathbb Z/5,\mathbb Z/6,\mathbb F_2^3,S_3$, the dihedral group of order 8 and $A_4$ (Method A also over $\mathbb Z/7$); the arity-2 statement for every $\lambda$ in $S_3$ and $\mathbb Z/5$;*
- *Theorem 1(4), for every unknown and every ordered pair of unknowns, on 25 systems with forbidden sets, one of them with a positive union lower bound (Method A; 6 of the 7 over cyclic groups also by Method B);*
- *Proposition 5 in 21 cases ($t=3,4$, including $S_3$ and the dihedral group of order 8), each count by both programs (with the same formula case, not always the same constants);*
- *Proposition 4: the product bound on 60 instances and bound (ii) on 6 of them (Method A; 12 of the 28 over cyclic groups also by Method B);*
- *Proposition 6 for $N=8,16$ and three values of $\lambda$ each, by both programs;*
- *the exact total variation in Corollary 7 for a two-equation star with $t=3$ on four groups of order 8 and 9 (values $1/56$ and $1/72$; this exercises only the second bound), by both programs;*
- *Theorem 2 with $t=3$ on two-component systems (a two-equation star and one equation) over $\mathbb Z/578$, the dihedral group of order 578 and $\mathbb Z/601$ (with $q=1/17$ for $N=578$), and on two single equations over $\mathbb Z/307$, by both programs;*
- *Theorem 3 on three two-component systems over $\mathbb Z/401$ with forbidden sets of up to 50 values per class and no symmetry, including its hypotheses, by both programs, and the exact singleton factors of its reduction in four cases (one with an exhausted class), by both programs.*

*`stress.py` compares the exact values of the two programs (66 comparisons).*

These checks test the statements on finite cases; they do not check the proofs.

\newpage

# 3. Proofs

**Proof map.**

| Statement | Uses |
|---|---|
| Theorem 1 | Latin property of one equation (Section 3.1) |
| Lemmas 3.1–3.3 | greedy process of [Cl26, Section 4], without symmetry |
| Lemma 3.4 (trace bound) | Theorem 1(4) |
| Theorem 3 | Lemmas 3.1–3.4 |
| Theorem 2 | Theorem 3, symmetry $G^{t-1}$, Theorem 1(4) |
| Corollaries 2.1, 7 | Theorem 2, Proposition 4 |
| Propositions 2.2, 4, 5, 6 | direct counting; Proposition 2.2 also [Cl26, Theorem 5.3] |

## 3.1 Proof of Theorem 1

*Latin property.* If all unknowns of (2.1) but $P_{v_r}$ are fixed, the equation reads $AP_{v_r}^{\varepsilon_r}B=1$ for fixed $A,B\in G$, which holds for exactly one value $P_{v_r}=(A^{-1}B^{-1})^{\varepsilon_r}$. Hence the solutions of one equation of arity $s$ in $G^s$ number $N^{s-1}$, and fixing $j\le s-1$ of its unknowns to any values leaves $N^{s-1-j}$ solutions.

We prove (1)–(3) by induction on $e$. For $e=0$, $T$ is a single unknown and (1), (2) hold, (3) is void. For $e=1$, $n=s\ge3$ and (1)–(3) follow from the Latin property with $j=0,1,2$. Let $e\ge2$. Root the incidence tree at an unknown $r_0$ and let $E_*$ be an equation at maximal distance from $r_0$. Its parent unknown $w$ is the only unknown of $E_*$ closer to $r_0$; every other unknown of $E_*$ lies in no other equation (otherwise that equation would be farther from $r_0$). So $L_*=E_*\setminus\{w\}$ has $|E_*|-1\ge2$ unknowns, each in no other equation, and deleting $E_*$ and $L_*$ leaves a connected system $T'$ with $e-1$ equations of arity $\ge3$. For each solution of $T'$, the equation $E_*$ with $P_w$ fixed has $N^{|L_*|-1}$ solutions in $G^{L_*}$, so $|\mathcal S^0(T)|=N^{(n-|L_*|)-(e-1)}N^{|L_*|-1}=N^{n-e}$, which is (1). Under $\mu^0$, $\mathbf P|_{V(T')}$ has law $\mu^0_{T'}$, and given it, $\mathbf P|_{L_*}$ is uniform on the solutions of $E_*$ with $P_w$ fixed; in particular every $u\in L_*$ is uniform given $\mathbf P|_{V(T')}$ (Latin property with one more unknown fixed, using $|L_*|\ge2$). This gives (2). For (3), if $u,v\in V(T')$ use induction; if $u\in L_*$ and $v\in V(T')$, then $\Pr[P_u=x\mid\mathbf P|_{V(T')}]=1/N$ and $\Pr[P_v=y]=1/N$ give $1/N^2$. If $u,v\in L_*$, fix $P_u=x$, $P_v=y$ and the other $|L_*|-2$ unknowns of $L_*$ arbitrarily ($N^{|L_*|-2}$ ways); each choice determines one value $w_*$ of $P_w$, and by (2) for $T'$ exactly $|\mathcal S^0(T')|/N$ solutions of $T'$ have $P_w=w_*$. The number of solutions with $P_u=x,P_v=y$ is $N^{|L_*|-2}|\mathcal S^0(T')|/N=|\mathcal S^0(T)|/N^2$.

For (4), a solution is invalid if some $P_u\in F_{c(u)}$ (probability $|F_{c(u)}|/N$ by (2)) or some $P_u=P_v$ with $u\ne v$ of the same class (probability $\sum_x1/N^2=1/N$ by (3)); the union bound gives the bound on $\alpha(F)$. Further $\Pr_\mu[P_u=x]\le\Pr_{\mu^0}[P_u=x]/\alpha(F)$, and likewise for pairs. For arity 2, $P_uP_v^{-1}=\lambda$ means $P_u=\lambda P_v$, so $P_u$ is determined by $P_v$. $\square$

## 3.2 Proof of Theorem 3

We follow the greedy process of [Cl26, Section 4]. The differences are: the process starts at $U_0=\emptyset$, so no symmetry is needed and $b_i$ is replaced by $b_i^\#(F)$; caps are $\hat u_j$ for each set; and the Intersection hypothesis is not used, the trace being bounded through Theorem 1 instead (Lemma 3.4).

*Reduction.* A valid solution restricts to a valid solution of each component, and conversely valid component solutions combine to a valid solution exactly when the corresponding sets in $\Omega$ are pairwise disjoint. Count the valid solutions by first choosing the values of the components $T_1,\dots,T_k$ and then those of the singletons $T_{k+1},\dots,T_{k'}$ in order. Once the earlier components have pairwise disjoint sets, they occupy exactly $\sigma_{i-1,c}$ values of class $c$ outside $F_c$, so the singleton $T_i$ has exactly $\max(0,N-|F_{c(i)}|-\sigma_{i-1,c(i)})$ admissible values, whatever the earlier choices were. Hence $\mathcal N_F=\prod_{j\le k}M_j\cdot Z_F\cdot\prod_{i>k}\max(0,N-|F_{c(i)}|-\sigma_{i-1,c(i)})$, where $Z_F$ is the probability that independent $B_1\sim\mu_1,\dots,B_k\sim\mu_k$ are pairwise disjoint (if $k=0$, $Z_F=1$). It remains to bound $Z_F$, and we may assume $k\ge1$.

*Caps.* By Theorem 1(4), $u_j(z)\le\frac{n_{jc}}{\alpha_jN}\le\frac{n_j}{\alpha_jN}$ for $z$ of class $c$, and the matrix $K_j(z_1,z_2)=\mathbf 1[z_1\ne z_2]\Pr[z_1,z_2\in B_j]$ satisfies
$$K_j(z_1,z_2)\le\frac{n_j(n_j-1)}{\alpha_jN^2},\tag{3.1}$$
because a valid solution covering $z_1\ne z_2$ does so at two distinct unknowns $u,v$ of the right classes, there are at most $n_j(n_j-1)$ ordered such pairs (at most $n_{jc_1}n_{jc_2}\le n_j^2/4$ if the classes differ), and each pair contributes at most $1/(\alpha_jN^2)$ by Theorem 1(4). Put $\kappa_F=\sum_jn_j\hat u_j$ and $m_F=\sum_j(n_j-1)\hat u_j$; then $m_F\le\kappa_F\le\tilde\kappa_F\le\frac1{16}$. If $\sum_jn_j^2\le\alpha_*N/16$, then $\tilde\kappa_F\le\frac1{16}$ and $\sigma_{i-1}\hat u_i\le\sum_{j<i}n_jn_i/(\alpha_*N)\le\sum_{j<i}n_j^2/(\alpha_*N)\le\frac1{16}$, since $n_i\le n_j$ for $j<i$.

*The process.* Let $\mathcal U_j$ be the family of subsets of $\Omega$ with at most $\sigma_j$ points and $a_i(U)=\Pr[B_i\cap U=\emptyset]$. For $U\in\mathcal U_{i-1}$, $1-a_i(U)\le\sigma_{i-1}\hat u_i\le\frac1{16}$, so $a_i(U)\ge1/\theta$ with $\theta=\frac{16}{15}$, and the conditioned law $\mu_i^U$ satisfies $\mu_i^U\le\theta\mu_i$. The chain of Theorem 3 produces a tuple of pairwise disjoint sets $(S_1,\dots,S_k)$ with probability $\prod_i\mu_i(S_i)/a_i(S_1\cup\dots\cup S_{i-1})$, so $Z_F=\mathbb E\prod_ia_i$ with $a_i=a_i(U_{i-1})$, and by Jensen $\ln Z_F\ge\sum_i\mathbb E\ln a_i$. Since $|U_{i-1}|=\sigma_{i-1}$, also $1-b_i^\#(F)\le\sum_zu_i(z)q_{i-1}(z)\le\sigma_{i-1}\hat u_i$, so $\mathbb Ea_i$ and $b_i^\#(F)$ lie in $[1/\theta,1]$.

Index vectors and matrices by $\Omega$; inequalities are entrywise. Let $Q_j(z_1,z_2)=\Pr[z_1,z_2\in B_j]$, $L_j=\theta K_j+\theta^2u_ju_j^\top$, $K_{>j}=\sum_{i>j}K_i$, $L_{>j}=\sum_{i>j}L_i$, $Q_{>0}=\sum_jQ_j$ and $\Gamma_j=\sum_{s\ge1}L_{>j}^s$. Since $|B_j|=n_j$, the row sums of $Q_j$, $u_ju_j^\top$ and $K_j$ are at most $n_j\hat u_j$, $n_j\hat u_j$ and $(n_j-1)\hat u_j$, and $\|u_j\|_2^2\le n_j\hat u_j$. Symmetric non-negative matrices have operator norm at most their largest row sum, so $\|Q_{>0}\|\le\kappa_F$, $\|K_{>j}\|\le m_F$, the rows of $L_{>0}$ sum to at most $(\theta+\theta^2)\kappa_F\le\frac{31}{225}$, the rows of $\Gamma_j\le\Gamma_0$ sum to at most $\frac{31/225}{1-31/225}=\frac{31}{194}$, $\|I+\Gamma_0\|\le\frac{225}{194}<1.16$ and $\|I+\frac12\Gamma_0\|\le\frac{419}{388}<1.08$. A function $f$ on $\mathcal U_j$ is *$\ell$-Lipschitz* ($\ell\ge0$) if $|f(U\cup\{z\})-f(U)|\le\ell(z)$ whenever $U\cup\{z\}\in\mathcal U_j$; let $(T_jf)(U)=\mathbb E_{B\sim\mu_j^U}f(U\cup B)$.

**Lemma 3.1** ([Cl26, Lemma 4.2]). *If $f$ on $\mathcal U_i$ is $\ell$-Lipschitz and $j\le i$, then $T_{j+1}\cdots T_if$ is $(I+\Gamma_j)\ell$-Lipschitz.*

*Proof.* As $(I+L_{j+1})\cdots(I+L_i)\le I+\Gamma_j$, it suffices to show that $T_if$ is $(I+L_i)\ell$-Lipschitz. Let $U'=U\cup\{z\}\in\mathcal U_{i-1}$, $z\notin U$. Draw $B\sim\mu_i^U$ and independently $B'\sim\mu_i^{U'}$, and let $B''=B$ if $z\notin B$, $B''=B'$ otherwise; then $B''\sim\mu_i^{U'}$ (for $S\cap U'=\emptyset$, $\Pr[B''=S]=\mu_i(S)/a_i(U)+(1-a_i(U')/a_i(U))\mu_i(S)/a_i(U')=\mu_i(S)/a_i(U')$). If $z\notin B$ the difference $|f(U'\cup B'')-f(U\cup B)|$ is at most $\ell(z)$; if $z\in B$ both sets contain $U'$, and comparing with $f(U')$ bounds it by $\langle\mathbf 1_{B\setminus\{z\}},\ell\rangle+\langle\mathbf 1_{B'},\ell\rangle$. Taking expectations with $\mu_i^U,\mu_i^{U'}\le\theta\mu_i$ gives at most $\ell(z)+\theta(K_i\ell)(z)+\theta^2u_i(z)\langle u_i,\ell\rangle$. $\square$

**Lemma 3.2** (cf. [Cl26, Lemma 4.3]). *$\sum_{i=1}^k(\ln\mathbb Ea_i-\mathbb E\ln a_i)\le0.41\,\kappa_F^2$.*

*Proof.* $a_i$ is $u_i$-Lipschitz on $\mathcal U_{i-1}$. Let $\psi_j=T_{j+1}\cdots T_{i-1}a_i$ ($0\le j<i$); $\psi_j(U_j)=\mathbb E[a_i\mid U_j]$ is a martingale and $\psi_0(U_0)=\mathbb Ea_i$ because $U_0=\emptyset$ is fixed. By Lemma 3.1, $\psi_j$ is $\ell$-Lipschitz with $\ell=(I+\Gamma_j)u_i$, $\|\ell\|_\infty\le1.16\hat u_i$, $\|\ell\|_1\le1.16n_i$. So
$$\mathrm{Var}(\psi_j(U_j)\mid U_{j-1})\le\mathbb E[(\psi_j(U_{j-1}\cup B'_j)-\psi_j(U_{j-1}))^2\mid U_{j-1}]\le\theta\langle\ell,Q_j\ell\rangle\le\theta\|\ell\|_\infty\|\ell\|_1\max_z(Q_j\mathbf 1)(z)\le\theta\cdot1.16^2\,n_i\hat u_i\,n_j\hat u_j.$$
Summing over $j<i$, $\sum_i\mathrm{Var}\,a_i\le\theta\cdot1.16^2\kappa_F^2/2$. On $[1/\theta,1]$, $(\ln)''\ge-\theta^2$, so $\ln\mathbb Ea_i-\mathbb E\ln a_i\le\frac{\theta^2}2\mathrm{Var}\,a_i$, and $\theta^3\cdot1.16^2/4<0.41$. $\square$

**Lemma 3.3** (cf. [Cl26, Lemma 4.4]). *There are $g_i,h_i\ge0$ with $\mathbb Ea_i\ge b_i^\#(F)+g_i-h_i$, $\sum_ig_i\ge\frac{13}{15}\gamma_F$ and, with $v_j=(I+\Gamma_j)u_j$,*
$$\sum_ih_i\le\theta\sum_{j=1}^{k-1}\Bigl(\mathrm{tr}\bigl(Q_j(I+\tfrac12\Gamma_j)K_{>j}\Gamma_j\bigr)+(\theta+\tfrac12\theta^2)\langle v_j,K_{>j}v_j\rangle\Bigr).$$

*Proof.* Fix a linear order on $\Omega$, $i$, and $S$ with $\mu_i(S)>0$. Let $M_j(z)=\Pr[z\notin U_{i-1}\mid U_j]$ ($0\le j\le i-1$) and $\Pi_j=\prod_{z\in S}M_j(z)$. Since $U_0=\emptyset$, $M_0(z)=1-q_{i-1}(z)$, so the mean of $\Pi_0$ over $S\sim\mu_i$ is $b_i^\#(F)$; and $\Pi_{i-1}=\mathbf 1[S\cap U_{i-1}=\emptyset]$, whose mean over the chain and $S$ is $\mathbb Ea_i$. For $1\le j<i$ write $B=B'_j$ and $D=M_j-M_{j-1}$. Replacing $M_{j-1}$ by $M_j$ one factor at a time, twice,
$$\Pi_j-\Pi_{j-1}=\sum_{y\in S}D(y)\prod_{w\in S\setminus\{y\}}M_{j-1}(w)+\sum_{x<y\in S}D(x)D(y)\prod_{w<x}M_j(w)\prod_{w>x,\,w\ne y}M_{j-1}(w).$$
The first sum has conditional mean 0 given $U_{j-1}$. Let $g_i$ be the expectation (summed over $j<i$, averaged over $S$) of the terms of the second sum with $x,y\in B$, and $h_i$ that of the absolute values of the other terms; then $\mathbb Ea_i\ge b_i^\#(F)+g_i-h_i$.

*Terms with $x,y\in B$.* Here $M_j(x)=M_j(y)=0$ and the term equals $\prod_{w<x}M_j(w)\prod_{w\ge x}M_{j-1}(w)\ge0$. Keep only the $(|S\cap B|-1)_+$ terms with $x=\min(S\cap B)$, and only the event $S\cap U_{j-1}=\emptyset$. Then $w\notin U_j$ for $w<x$ and $w\notin U_{j-1}$ for $w\ge x$; a step $l$ covers a given point with conditional probability at most $\theta\hat u_l$, so each of the $n_i$ factors is at least $1-\theta\sum_{l=j}^{i-1}\hat u_l$ and the term is at least $1-\theta n_i\sum_{l=j}^{i-1}\hat u_l$. For fixed $B^*$ with $\mu_j(B^*)>0$, $\Pr[B=B^*,S\cap U_{j-1}=\emptyset]\ge\mu_j(B^*)(1-\theta(n_i+n_j)\sum_{l<j}\hat u_l)$ (using $\mu_j^{U}(B^*)\ge\mu_j(B^*)$ when $B^*\cap U=\emptyset$ and $q_{j-1}(z)\le\theta\sum_{l<j}\hat u_l$). With $n_i\le n_l$ and $n_j\le n_l$ for $l<j$, the product of the two bounds is at least $\mu_j(B^*)(1-2\theta\kappa_F)\ge\frac{13}{15}\mu_j(B^*)$. Hence $g_i\ge\frac{13}{15}\sum_{j<i}\mathbb E(|B_i\cap B_j|-1)_+$.

*Other terms.* Their absolute value is at most $|D(x)||D(y)|$ and $|D|\le1$. For $w\notin B$, $M_j(w)=\phi(U_{j-1}\cup B)$ and $M_{j-1}(w)=(T_j\phi)(U_{j-1})$ for $\phi=T_{j+1}\cdots T_{i-1}\mathbf 1[w\notin\cdot]$, which is $(I+\Gamma_j)\mathbf 1_{\{w\}}$-Lipschitz by Lemma 3.1; comparing both with $\phi(U_{j-1})$ and using the symmetry of $\Gamma_j$ gives $|D(w)|\le\zeta(w)$ with $\zeta=\Gamma_j\mathbf 1_B+\theta v_j$. Averaged over $S\sim\mu_i$, pairs with one point in $B$ contribute at most $\langle\mathbf 1_B,K_i\zeta\rangle$ and pairs with none at most $\frac12\langle\zeta,K_i\zeta\rangle$. Summing over $i>j$ and using that $B$ has law at most $\theta\mu_j$ gives, exactly as in [Cl26, Lemma 4.4], the stated bound. $\square$

**Lemma 3.4 (trace bound).** *The right-hand side of Lemma 3.3 is at most $\theta(2.21\,\kappa_Fm_F+2.77\,\kappa_F\tilde\kappa_F^2)\le2.39\,\theta\,\tilde\kappa_F^2$.*

*Proof.* $\langle v_j,K_{>j}v_j\rangle\le m_F\|v_j\|_2^2\le m_F\cdot1.16^2n_j\hat u_j$ and $(\theta+\frac12\theta^2)\cdot1.16^2=\frac{368}{225}\cdot1.3456<2.21$, so the second terms sum to at most $2.21\,\kappa_Fm_F$. For the traces, (3.1) and $\sum_{z_1\ne z_2}K_j(z_1,z_2)=n_j(n_j-1)$ give
$$\|K_{>0}\|_F^2=\sum_{i,j}\sum_{z_1\ne z_2}K_i(z_1,z_2)K_j(z_1,z_2)\le\sum_{i,j}\frac{n_i(n_i-1)}{\alpha_iN^2}n_j(n_j-1)\le\tilde\kappa_F^2,$$
using $\alpha_j\le1$. This is the step where Theorem 1 replaces the Intersection hypothesis of [Cl26]: for $t=2$ entries of $K_j$ can be of order $n_j/N$ and no such bound holds, whereas (3.1) bounds every entry by $n_j(n_j-1)/(\alpha_jN^2)$. Then
$$\|L_{>0}\|_F\le\theta\|K_{>0}\|_F+\theta^2\sum_j\|u_j\|_2^2\le\theta\tilde\kappa_F+\theta^2\kappa_F\le\tfrac{496}{225}\tilde\kappa_F.$$
All matrices are non-negative, $K_{>j}\le K_{>0}$, $I+\frac12\Gamma_j\le I+\frac12\Gamma_0$ and $\Gamma_j=L_{>j}(I+\Gamma_j)\le L_{>0}(I+\Gamma_0)$, so with $\mathrm{tr}(XY)\le\|X\|_F\|Y\|_F$ and $\|AX\|_F\le\|A\|\|X\|_F$,
$$\sum_j\mathrm{tr}\bigl(Q_j(I+\tfrac12\Gamma_j)K_{>j}\Gamma_j\bigr)\le\mathrm{tr}\bigl((I+\Gamma_0)Q_{>0}(I+\tfrac12\Gamma_0)K_{>0}L_{>0}\bigr)\le1.16\cdot1.08\cdot\kappa_F\cdot\tilde\kappa_F\cdot\tfrac{496}{225}\tilde\kappa_F<2.77\,\kappa_F\tilde\kappa_F^2.$$
Finally $m_F\le\kappa_F\le\tilde\kappa_F\le\frac1{16}$ gives $2.21\kappa_Fm_F+2.77\kappa_F\tilde\kappa_F^2\le(2.21+\frac{2.77}{16})\tilde\kappa_F^2<2.39\,\tilde\kappa_F^2$. $\square$

*End of the proof of Theorem 3.* Let $a=\mathbb Ea_i$ and $b=b_i^\#(F)$, both in $[1/\theta,1]$, where $(\ln)'\in[1,\theta]$. If $a\ge b$ and $g_i\ge h_i$, then $\ln a-\ln b\ge a-b\ge g_i-h_i\ge g_i-\theta h_i$. If $a\ge b$ and $g_i<h_i$, then $\ln a-\ln b\ge0>g_i-\theta h_i$. If $a<b$, then $b-a\le h_i-g_i$ by Lemma 3.3 and $\ln b-\ln a\le\theta(b-a)$, so $\ln a-\ln b\ge\theta g_i-\theta h_i\ge g_i-\theta h_i$. In all cases $\ln\mathbb Ea_i\ge\ln b_i^\#(F)+g_i-\theta h_i$. With Lemmas 3.2–3.4, $\theta^2\cdot2.39+0.41=\frac{70409}{22500}<3.13$ and $\kappa_F\le\tilde\kappa_F$,
$$\ln Z_F\ge\sum_i\mathbb E\ln a_i\ge\sum_i\ln b_i^\#(F)+\tfrac{13}{15}\gamma_F-3.13\,\tilde\kappa_F^2.\qquad\square$$

## 3.3 Proof of Theorem 2 and Corollary 2.1

Replacing every unknown $P_u$ of class $a$ by $P_u^{\varepsilon_a}$ preserves distinctness within classes and turns (1.1) into $P_{v_{m,1}}\cdots P_{v_{m,t}}=\lambda_m$, so let all signs be $+1$. Let $H=G^{t-1}$ act on $\Omega=G\times\{1,\dots,t\}$ by
$$(g_1,\dots,g_{t-1})\cdot(x,a)=(g_{a-1}xg_a^{-1},a),\qquad g_0=g_t=1.$$
This is an action, it is transitive on each class (for $a\ge2$ choose $g_{a-1}=yx^{-1}$ and the other $g_b=1$; for $a=1$ choose $g_1=y^{-1}x$), it preserves distinctness within classes, and it preserves every product: $(P_1g_1^{-1})(g_1P_2g_2^{-1})\cdots(g_{t-1}P_t)=P_1\cdots P_t$. Hence each $\mu_j$ ($F=\emptyset$) and the law of each $U_j$ are $H$-invariant, so $u_j(x,a)=n_{ja}/N$, $q_{i-1}(x,a)=\sigma_{i-1,a}/N$, and since every set in the support of $\mu_i$ has $n_{ia}$ points of class $a$,
$$b_i^\#(\emptyset)=\prod_{a=1}^t\Bigl(1-\frac{\sigma_{i-1,a}}N\Bigr)^{n_{ia}}\ \ge\ \prod_{a=1}^t\frac{(N-\sigma_{i-1,a})_{n_{ia}}}{(N)_{n_{ia}}},$$
using $\frac{N-\sigma-r}{N-r}\le\frac{N-\sigma}N$ for $0\le r<N$. The singleton factors are $\max(0,N-\sigma_{i-1,c(i)})=N\cdot\frac{(N-\sigma_{i-1,c(i)})_1}{(N)_1}$ as long as $\sigma_{i-1,c(i)}\le N$; if some $\sigma_{i-1,c(i)}\ge N$ then $p_{c(i)}>N$, so $(N)_{p_{c(i)}}=0$ and Theorem 2 holds trivially, and we exclude this case. Multiplying over $i$, the products telescope to $\prod_a(N)_{p_a}$ divided by $\prod_{j,a}(N)_{n_{ja}}$.

Now let $q\le\frac1{17}$ and $D_j=\sum_a\binom{n_{ja}}2<\frac{n_j^2}2$, so $D_j/N<\frac1{34}$. By Theorem 1(4), $\alpha_j\ge1-D_j/N>\frac{33}{34}$; hence $\tilde\kappa_\emptyset\le\frac{34}{33}q\le\frac{34}{561}<\frac1{16}$, and $\sigma_{i-1}\hat u_i\le\frac1N\sum_{j<i}n_jn_i\le q<\frac1{16}$. Theorem 3 applies (we drop $\gamma_\emptyset\ge0$):
$$\mathcal N\ge\prod_{j\le k}\Bigl(\alpha_jN^{n_j-e_j}\Bigr)\prod_{i>k}N\cdot\exp(-3.13\,\tilde\kappa_\emptyset^2)\cdot\frac{\prod_a(N)_{p_a}}{\prod_{j\le k,a}(N)_{n_{ja}}\prod_{i>k}N}.$$
For each $j\le k$, $\prod_a(N)_{n_{ja}}/N^{n_j}=\prod_a\prod_{r<n_{ja}}(1-r/N)\le\exp(-D_j/N)$, and $\ln(1-x)\ge-x-x^2$ for $0\le x\le\frac12$, so
$$\frac{\alpha_jN^{n_j}}{\prod_a(N)_{n_{ja}}}\ge\frac{1-D_j/N}{\exp(-D_j/N)}\ge\exp\Bigl(-\frac{D_j^2}{N^2}\Bigr)\ge\exp\Bigl(-\frac{n_j^4}{4N^2}\Bigr).$$
Since $\sum_jn_j^4/(4N^2)\le q^2/4$, $N^{\sum_j(n_j-e_j)}\cdot N^{k'-k}=N^{p-e}$, and $3.13(\frac{34}{33})^2+\frac14<3.6$, we get $\mathcal N\ge\exp(-3.6q^2)\prod_a(N)_{p_a}/N^e$.

For Corollary 2.1, $\sum_jn_j^2\le\xi_{\max}\sum_jn_j\le\xi_{\max}p$, so $q\le\xi_{\max}p/N$, and $\exp(-x)\ge1-x$. $\square$

## 3.4 Proof of Proposition 2.2

Let $\xi=2^{3m}=N^{1/4}$, $p_2=N^{2/3}=2^{8m}$ and $k=p_2/\xi=2^{5m}$. Then $\xi\ge512$ is a power of 2, $p_2$ is a multiple of $\xi$, and $\max(20N/\xi^2,4\sqrt N)=20\sqrt N\le p_2\le N/(2\xi)$ (as $N^{1/6}\ge2^6>20$). The proof of [Cl26, Theorem 5.3] takes $k$ independent random lines $g_j\oplus\ell$, with directions $\ell$ among the $\xi+1$ lines through 0 of a subgroup $W\cong\mathbb F_\xi^2$ and translates $g_j$ uniform in all of $G$, and shows that the probability that they are pairwise disjoint is at most $\exp(-\xi p_2^3/(50N^2))(N)_{p_2}/N^{p_2}$ on average over the tuple of directions; fix directions $\ell_{i_1},\dots,\ell_{i_k}$ (lines through 0) attaining at most the average. Thus the number of $(g_1,\dots,g_k)\in G^k$ for which the translates $g_j\oplus\ell_{i_j}$ are pairwise disjoint is at most $N^k\exp(-\xi p_2^3/(50N^2))(N)_{p_2}/N^{p_2}$, where $\xi p_2^3/N^2=N^{1/4}$.

Consider the system with unknowns $P_1,\dots,P_k$ of class 1 and $Q_{j,v}$ ($1\le j\le k$, $v\in\ell_{i_j}$) of class 2 and equations $P_j\oplus Q_{j,v}=v$. Its components are $k$ stars with $\xi+1$ unknowns, $p_1=k$, $p_2=k\xi$, $e=k\xi$, and it implies no equality within a class. A valid solution has $Q_{j,v}=P_j\oplus v$, so it is determined by $(P_1,\dots,P_k)$, and it is valid exactly when the lines $P_j\oplus\ell_{i_j}$ are pairwise disjoint (which forces the $P_j$ to be distinct, since every line $P_j\oplus\ell$ contains $P_j$). Hence
$$\frac{\mathcal N}{\overline{\mathcal N}}\le\frac{N^k\exp(-N^{1/4}/50)(N)_{p_2}/N^{p_2}}{(N)_k(N)_{p_2}/N^{k\xi}}=\frac{N^k}{(N)_k}\exp(-N^{1/4}/50)\le\exp(-N^{1/4}/50+2N^{-1/6}),$$
since $(N)_k/N^k\ge\prod_{r<k}e^{-2r/N}\ge e^{-k^2/N}$ and $k^2/N=N^{-1/6}$. Finally $\xi_{\max}p=(\xi+1)k(\xi+1)\le4\xi^2k=4N^{11/12}$. $\square$

## 3.5 Proofs of Propositions 4, 5, 6 and Corollary 7

*Proposition 4.* Place the components one after another; in each, place the root and then the equations from the root outwards. The root of $T_j$ has $N-u_{\mathrm{root},j}$ admissible values. At equation $s$, the parent unknown is already placed, and the equation in the remaining $t-1\ge2$ unknowns has $N^{t-2}$ solutions in which each unknown takes each value exactly $N^{t-3}$ times (Latin property). Removing the solutions in which the new unknown of class slot $a$ hits one of the $u_{s,a}$ excluded values leaves at least $N^{t-2}(1-\sum_au_{s,a}/N)$ admissible extensions; distinctness between the $t-1$ new unknowns holds automatically because their classes are distinct. This gives the product. For (i), $u_{\mathrm{root},j}$ and $u_{s,a}$ are at most $|F_c|+p_c-1$ in the relevant class, so every factor is positive. For (ii), with $F=\emptyset$ the same placement shows
$$\overline{\mathcal N}=\prod_j(N-u_{\mathrm{root},j})\prod_sJ_s,\qquad J_s=N^{t-2}\prod_{a=1}^{t-1}(1-x_{s,a}),\ x_{s,a}=u_{s,a}/N,$$
since $\prod_c(N)_{p_c}$ is the product, over the unknowns in this order, of $N$ minus the number of earlier unknowns of the same class. By induction, $\prod_a(1-x_a)\le1-S+P$ with $S=\sum_ax_a$, $P=\sum_{a<b}x_ax_b$ (for $x_a\in[0,1]$: $(1-S+P)(1-y)=1-(S+y)+(P+Sy)-Py$). Here $S_s\le(t-1)\max_cp_c/N\le\frac12$ and $P_s\le\binom{t-1}2\max_cp_c^2/N^2$, so the ratio of the factor of equation $s$ in the lower bound to $J_s$ is at least $\frac{1-S_s}{1-S_s+P_s}\ge1-\frac{P_s}{1-S_s}\ge1-2P_s$, and $\prod_s(1-2P_s)\ge1-2\sum_sP_s\ge1-(t-1)(t-2)e\max_cp_c^2/N^2$. Finally $e\le p/(t-1)$ and $\max_cp_c\le p$. $\square$

*Proposition 5.* Choose $(P_1,\dots,P_t)$ with product $\lambda_1$ ($N^{t-1}$ ways). Let $A_a$ be the set of solutions $(P'_1,\dots,P'_t)$ of the second equation with $P'_a=P_a$. For $I\subseteq\{1,\dots,t\}$ with $|I|=s\le t-1$, $|\bigcap_{a\in I}A_a|=N^{t-1-s}$ by the Latin property, and $|A_1\cap\dots\cap A_t|=\mathbf 1[\lambda_1=\lambda_2]$. By inclusion–exclusion the number of valid second solutions is
$$\sum_{s=0}^{t-1}(-1)^s\binom tsN^{t-1-s}+(-1)^t\mathbf 1[\lambda_1=\lambda_2]=\frac{(N-1)^t-(-1)^t}N+(-1)^t\mathbf 1[\lambda_1=\lambda_2],$$
and multiplying by $N^{t-1}$ gives both counts. For the star, fix $P_0$ ($N$ ways); the remaining equations $P_2\cdots P_t=P_0^{-1}\lambda_1$ and $P'_2\cdots P'_t=P_0^{-1}\lambda_2$ have distinct constants and $t-1\ge2$ unknowns, and the count just proved (valid also for $t-1=2$) gives $N\cdot N^{t-3}((N-1)^{t-1}-(-1)^{t-1})$. For odd $t$ the equal-constant count is below $\overline{\mathcal N}$ and for even $t$ the distinct-constant count is. $\square$

*Proposition 6.* Distinct $(P_1,P_2,P_3)$ with $P_1\oplus P_2\oplus P_3=\lambda$: $(P_1,P_2)$ distinct determines $P_3$, which fails distinctness iff $P_3=P_1$ (iff $P_2=\lambda$) or $P_3=P_2$ (iff $P_1=\lambda$), giving $N(N-1)-2(N-1)=(N-1)(N-2)$. No $P_a$ equals $\lambda$, since then the other two would be equal. Given the first triple, choose $P_4\notin\{P_1,P_2,P_3,\lambda\}$ ($N-4$ ways); then $d=\lambda\oplus P_4\ne0$ and $(P_5,P_6)$ must be an ordered pair $\{x,x\oplus d\}$ avoiding $P_1,\dots,P_4$. The pair containing $P_4$ is $\{P_4,\lambda\}$; no $P_a$ ($a\le3$) lies in it, and no two of $P_1,P_2,P_3$ lie in one pair, since $P_a\oplus P_b=\lambda\oplus P_c\ne d$. So exactly 4 of the $N/2$ pairs are blocked, leaving $N-8$ ordered choices. The total is $(N-1)(N-2)(N-4)(N-8)$, and $N(N-8)<(N-3)(N-5)$ gives the comparison with $(N)_6/N^2=(N-1)(N-2)(N-3)(N-4)(N-5)/N$. $\square$

*Corollary 7.* The values of $\pi_a$ on the $p_a$ distinct inputs of class $a$ form a uniform injective tuple, independently over $a$, so $\Pr[Y=\boldsymbol\lambda]=\mathcal N(\boldsymbol\lambda)/\prod_a(N)_{p_a}$ and $\Pr[Y=\boldsymbol\lambda]/N^{-e}=\mathcal N(\boldsymbol\lambda)/\overline{\mathcal N}$. Hence
$$\mathrm{TV}=\sum_{\boldsymbol\lambda}N^{-e}\bigl(1-\mathcal N(\boldsymbol\lambda)/\overline{\mathcal N}\bigr)_+\le\max_{\boldsymbol\lambda}\bigl(1-\mathcal N(\boldsymbol\lambda)/\overline{\mathcal N}\bigr)_+,$$
and Theorem 2 (with $\exp(-x)\ge1-x$) and Proposition 4(ii) give the two bounds. $\square$

# 4. Verification

The archive contains three programs in `verify/` (Python 3.10 or later, standard library only; exact `int` and `fractions.Fraction` arithmetic, no floating point; each refuses to run under `python3 -O`):

- `micro_test.py` (Method A): solutions by propagation along the incidence tree; Theorem 2 by an orbit reduction ($G^{2}$ acts freely on the solutions of the first component, which leaves $N$ representatives for the two-equation star and one for a single equation) and direct summation; Theorem 3 by enumerating the valid solutions of each component and counting disjoint pairs by inclusion–exclusion over the points of the second set; logarithms bounded by rational truncations of the series of $2\,\mathrm{artanh}$. `python3 micro_test.py --base` runs five base cases (a single equation; the case $t=2$ of Proposition 5, which is [Cl26]'s $N(N-2)$; Proposition 6 at $N=8$; the triple count $(N-1)(N-2)$; a main term). `python3 micro_test.py --mutate` asserts the exact bound $\mathcal N\ge\overline{\mathcal N}$ for two equations with $t=3$ over $\mathbb Z/5$ and must fail.
- `verify_independent.py` (Method B, no shared code): groups implemented separately; counts by backtracking over all of $G^n$; Theorem 2 by a closed-form inclusion–exclusion per representative, with the bound asserted; Theorem 3 by inclusion–exclusion over the coinciding classes and $\gamma_F=\mathbb E|B_1\cap B_2|-1+Z_F$, with its hypotheses and conclusion asserted.
- `stress.py`: compares the values of Method A with Method B (66 comparisons: Theorem 2 ratios, Theorem 3 quantities, Proposition 5 and 6 counts, total variations, 6 of the 7 Theorem 1(4) and 12 of the 28 Proposition 4 instances over cyclic groups, and the 4 singleton counts), five boundary cases ($q=1/17$ exactly; $\max_cp_c=N/(2(t-1))$ exactly; $N=8$ in Proposition 6; $t=2$ in Proposition 5; one equation), 12 mutated statements, each of which must be refuted by the exact computation it targets (the program checks the failure message) (among them: pairwise independence at arity 2 and on a Berge 2-cycle, the exact bound for $t=3$ and $t=4$, Theorem 2 with $\exp(+3.6q^2)$, Theorem 3 without its loss term, Proposition 4 ignoring forbidden values), and the refusal of `-O` by all programs including the figure script.

Expected last lines (logs from a fresh unzip are in `logs/`):

- `MICRO_TEST_OK: hypertrees=49 pairs=602 forbidden=25 prop5=21 prop4=60+6 prop6=0,0,0,20160,20160,20160 cor7=4 thm2=10 thm3=3 singletons=4`
- `VERIFY_INDEPENDENT_OK: hypertrees=32 pairs=312 prop5=21 thm2=10 thm3=3 prop6=0,0,0,20160,20160,20160 cor7=4`
- `STRESS_OK: 66 exact cross-checks (Method A = Method B; Theorem 1(4) 6 of 7 cyclic cases, Proposition 4 12 of 28 cyclic cases, 4 singleton counts), 5 boundary cases, 12 mutations rejected, -O refused by 4 scripts.`
- `BASE_CASE_OK: 5/5 base-case controls verified in exact integer/rational arithmetic.`

Running time: under one minute for all programs together (each under 30 seconds) on one core of an Apple-silicon laptop.

What the code does not check: the proofs of Section 3, the constants of Lemmas 3.2–3.4 beyond the finite instances, any instance with more than two components with equations in Theorems 2 and 3, and Theorem 2 for $t\ge4$. The instances of Theorem 2 satisfy $q\le1/17$ and are far from the bound (ratios between 0.99998932 and 0.99999723 in the logs, against $\exp(-3.6/289)\approx0.988$); they are sanity checks.

# 5. Scope and limits

- Theorem 2 needs position-aligned equations: every equation has one unknown of each of the $t$ classes, in the same order, with signs that depend only on the class. Other systems with $t\ge3$ (several unknowns of one class in an equation, constants between the unknowns, more than $t$ classes) are covered only by Theorem 3, whose main term $\prod_jM_j\prod_ib_i^\#(F)$ (with its singleton factors) is not explicit and which needs its two load conditions over the components with at least one equation, and by Proposition 4 when every equation has its unknowns in distinct classes. For one permutation Proposition 6 refutes only the exact bound.
- The bound of Theorem 2 is not exact: the factor $\exp(-3.6q^2)$ cannot be replaced by 1 (Proposition 5), and we do not claim that the constants 17 and 3.6 are optimal.
- Corollary 7 is a statement about a fixed hypergraph of inputs; we do not analyse specific constructions or adaptive query strategies.
- We read [Cl26] (notes, proofs and Lean statements at the cited commit), the statement page of [AICR] and the full version of [CJNNS25]; of [KMOW17] we read Section 5.2, which contains Theorem 5.12 and equation (8). Of [CDNPS23], [CS25], [Bha26] and [BGGJ26] we rely on the abstracts (and, for [BGGJ26], its main theorems), and [CLLL21] and [Pat17] are cited as in [Cl26]; numbered statements of these works are given as cited there.
- The lemmas of Section 3.2 other than Lemma 3.4 follow [Cl26, Section 4]; the Lean formalization of [Cl26] (files `Greedy/*.lean` at the cited commit) already runs that process without symmetry, with caps $n_j/N$ for a real parameter $N$, but keeps the Intersection and Codegree hypotheses with weights $w_j\ge2$ and the condition $\sum_jw_jn_j^2\le N/8$.
- The proofs are on paper; nothing is formalized. The programs check finite cases only.
- This release does not cover the other questions taken up in the same project (equations mixing $\pi$ and $\pi^{-1}$ queries to one public permutation, non-equations with many forbidden values, groups of the form $(\mathbb Z/m^2\mathbb Z)^r$); no results on them are claimed.

# 6. AI disclosure

Text, proofs and code were produced with substantial help from AI systems; the author directed the work.

# References

[AICR] AICR archive of open problems. Generalized mirror theory conjecture. Statement c/0002, <https://aicr.info/c/0002/index.html>, accessed 29 December 2026.

[BGGJ26] R. Bhaumik, C. Guo, X. Guo and A. Jha. Indistinguishability of sum of permutations: a Fourier analytic route to classical and quantum security. arXiv:2609.35421v1, 2026.

[Bha26] R. Bhaumik. Short-input random oracles (and PRFs) over abelian groups: new generalisations and better bounds. Cryptology ePrint Archive, Report 2026/2940, <https://eprint.iacr.org/2026/2940>.

[CDNPS23] B. Cogliati, A. Dutta, M. Nandi, J. Patarin and A. Saha. Proof of mirror theory for a wide range of $\xi_{\max}$. EUROCRYPT 2023, LNCS, Springer. doi:10.1007/978-3-031-30634-1_16. ePrint 2022/686.

[Cl26] Claude. A short proof of Patarin's mirror theorem. Note 000108, anthropics/crypto-notes, December 2026, commit a9d52cd52f439085d5bcb306a8c318cd258878e9, <https://github.com/anthropics/crypto-notes/tree/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000108-short-proof-mirror-theorem>.

[CJNNS25] B. Cogliati, A. Jha, J. Naccache, M. Nandi and A. Saha. On the number of restricted solutions to constrained systems and their applications. ASIACRYPT 2025, LNCS, Springer. doi:10.1007/978-981-95-5018-0_18. Full version: <https://opencryptology.org/2024/1163/versions/20261114T035835Z.pdf> (version captured 14 November 2026; the title page lists J. Ethan, the running head J. Naccache).

[CLLL21] W. Choi, B. Lee, J. Lee and Y. Lee. Toward a fully secure authenticated encryption scheme from a pseudorandom permutation. ASIACRYPT 2021, LNCS, Springer. doi:10.1007/978-3-030-92078-4_14.

[CS25] B. Chakraborty and A. Saha. Tweakable permutation-based Luby–Rackoff constructions. CRYPTO 2025, LNCS, Springer. doi:10.1007/978-3-032-01901-1_14. ePrint 2025/914.

[GGM95] M. J. Grannell, T. S. Griggs and E. Mendelsohn. A small basis for four-line configurations in Steiner triple systems. Journal of Combinatorial Designs, 1995. doi:10.1002/jcd.3180030107.

[KMOW17] P. K. Kothari, R. Mori, R. O'Donnell and D. Witmer. Sum of squares lower bounds for refuting any CSP. arXiv:1701.04521v1, 2017.

[Sta12] R. P. Stanley. Enumerative Combinatorics, Volume 1, second edition. Cambridge University Press, 2012. doi:10.1017/CBO9781139058520. (Example 4.7.5 read in the author's manuscript version of 15 July 2011, not in the published book.)

[Pat17] J. Patarin. Mirror theory and cryptography. Applicable Algebra in Engineering, Communication and Computing, 2017. doi:10.1007/s00200-017-0326-y.
