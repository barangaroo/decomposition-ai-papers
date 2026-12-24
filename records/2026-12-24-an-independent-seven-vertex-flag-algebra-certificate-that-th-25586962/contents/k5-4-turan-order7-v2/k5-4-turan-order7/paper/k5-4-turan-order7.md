---
title: "An independent seven-vertex flag-algebra certificate that the Turán density of the complete 4-graph on five vertices is below 0.69888 (computer-assisted)"
title-meta: "An independent seven-vertex flag-algebra certificate that the Turán density of the complete 4-graph on five vertices is below 0.69888 (computer-assisted)"
author-meta: "Aditya Reddy Pullagurla"
author: "Aditya Reddy Pullagurla (decomposition.ai)"
date: "24 December 2026 · Version 2 · Zenodo preprint, DOI 10.5281/zenodo.25586962 (version 1: 10.5281/zenodo.24832680) · Preprint, not peer reviewed"
geometry: margin=2.5cm
fontsize: 11pt
colorlinks: true
linkcolor: black
urlcolor: blue
header-includes:
 - \usepackage{tikz}
 - \usepackage{microtype}
 - \usepackage{xurl}
 - \setlength{\emergencystretch}{3em}
---

**Version 2** (24 December 2026) corrects version 1. Version 1 stated that the strongest upper bound we had found in the literature was $751/1020 \approx 0.736275$, described $0.69888$ as an improvement on it, and gave the interval $[11/16, 0.69888]$ for $\pi(K_5^{(4)})$. Its prior-work search missed Mérola Corrêa's record, and those statements are withdrawn. The abstract and Sections 1, 2 and 5 are rewritten; Figure 1, Tables 1 and 2, a fresh replay (Section 4.2) and a stress file (Section 4.3) are added; and each Python verifier gained a two-line guard that refuses to run with assertions disabled. Theorem 1, its proof, the certificate and the logic of the verifiers are unchanged.

## Abstract

We prove the computer-assisted upper bound
$$\pi(K_5^{(4)}) \le \frac{880\,588\,589\,950\,229}{1\,260\,000\,000\,000\,000} < \frac{2184}{3125} = 0.69888$$
on the Turán density of the complete 4-uniform hypergraph $K_5^{(4)}$ on five vertices; equivalently $t(5,4) = 1 - \pi(K_5^{(4)}) \ge 941/3125$. The proof uses Razborov's flag-algebra semidefinite method on seven vertices, with types of sizes 1, 3 and 5 and no further constraints. The certificate is a list of 162 integer vectors that define seven positive semidefinite matrices. Two separately written C++17 programs evaluate the resulting function in exact 128-bit integer arithmetic on all 3,908,438 isomorphism classes of $K_5^{(4)}$-free 4-graphs on seven vertices. The averaging lemma that turns this finite check into a density bound is proved on paper.

Position of this result. This bound is not the best known upper bound, and it was not the best known bound when version 1 of this record appeared on 4 December 2026. On 8 October 2026, B. Mérola Corrêa posted on Zenodo a seven-vertex flag-algebra certificate with exact rational entries, together with separately written checking programs, for $\pi(K_5^{(4)}) < 0.691600$ (doi:10.5281/zenodo.23245169). That bound is smaller than ours by $0.00728$. The preprint in that record also proves that no plain seven-vertex flag-algebra certificate, a class that contains ours, can prove a bound below $0.6915987$. We have not rerun the record's checking programs. Version 1 of this record was prepared without knowledge of that record. We keep this record as a second, weaker certificate of the same kind, found and checked separately. The value of $\pi(K_5^{(4)})$ remains open; Giraud's construction gives $\pi(K_5^{(4)}) \ge 11/16$. Figure 1 and Tables 1 and 2 place the result among the known bounds.

## 1. Statement

A 4-graph $H = (V,E)$ has $E \subseteq \binom{V}{4}$. Let $K_5^{(4)}$ be the complete 4-graph on 5 vertices (5 edges). Let $\operatorname{ex}(n, K_5^{(4)})$ be the largest number of edges of a $K_5^{(4)}$-free 4-graph on $n$ vertices, and let
$$\pi(K_5^{(4)}) = \lim_{n\to\infty} \operatorname{ex}(n, K_5^{(4)})\Big/\binom{n}{4}$$
be its Turán density; the limit exists because $\operatorname{ex}(n, K_5^{(4)})/\binom{n}{4}$ is non-increasing in $n$, by the averaging argument of Katona, Nemetz and Simonovits (1964; as cited in Sidorenko 2021, Section 1). Taking complements, the Turán number $T(n,5,4) = \binom{n}{4} - \operatorname{ex}(n,K_5^{(4)})$ is the smallest number of 4-sets of an $n$-set such that every 5-set contains one of them, and $t(5,4) = \lim_n T(n,5,4)/\binom{n}{4} = 1 - \pi(K_5^{(4)})$.

**Theorem 1 (computer-assisted).**
$$\pi(K_5^{(4)}) \le \frac{880\,588\,589\,950\,229}{1\,260\,000\,000\,000\,000} \approx 0.6988798333 < \frac{2184}{3125} = 0.69888 .$$
Consequently $t(5,4) = 1 - \pi(K_5^{(4)}) \ge 941/3125 = 0.30112$.

Figure 1 shows where this bound lies among the bounds known to us.

\begin{figure}[!ht]
\centering
\begin{tikzpicture}[font=\footnotesize]
\input{figures/fig1.tex}
\end{tikzpicture}
\caption{Bounds on $\pi(K_5^{(4)})$ known to us, drawn to scale on one exact axis by \texttt{paper/figures/make\_fig1.py} from the fractions of Tables 1 and 2. Filled discs: proved upper bounds, with the date of the source. Filled triangle: Giraud's lower bound $11/16$. Open squares: limits of a method (no certificate of that kind can prove a smaller upper bound); these are not bounds on $\pi(K_5^{(4)})$. The grey bar is the interval $[11/16,\ 0.691600]$ that contains $\pi(K_5^{(4)})$ by the bounds of Table 1. The two method limits near $0.6916$ and Mérola Corrêa's bound are less than $0.00002$ apart and share one position at this scale; so do Sidorenko's $751/1020$ and Markström's $1753/2380$, which differ by about $0.0003$.}
\end{figure}

The proof combines Lemma 1 (Section 3, proved on paper) with Computational result 2.

**Computational result 2 (exact integer arithmetic, two independent programs).** Let $\mathcal{F}_7$ be the set of isomorphism classes of $K_5^{(4)}$-free 4-graphs on 7 vertices. Then $|\mathcal{F}_7| = 3{,}908{,}438$, these classes contain $19{,}199{,}206{,}747$ labelled 4-graphs on $[7]$, and for the function $\Phi$ defined in Section 3 by the certificate,
$$\max_{H \in \mathcal{F}_7} 2520 \cdot 10^{12} \cdot \Phi(H) = 1{,}761{,}177{,}179{,}900{,}458, \qquad\text{so}\qquad \max_{H} \Phi(H) = \frac{880\,588\,589\,950\,229}{1\,260\,000\,000\,000\,000}.$$


## 2. Prior work and the position of this result

Table 1 lists the bounds on $\pi(K_5^{(4)})$ that we found, in order of date. Dates are those printed on the work or, for Zenodo records, the publication date of the record.

| Bound on $\pi(K_5^{(4)})$ | Source | Date | Status |
|:------------------------|:-----------------------------------------|:-------------|:---------------------|
| $\ge 11/16 = 0.6875$ | Giraud (construction), as cited in Sidorenko (2021, Section 1) | 1990 | peer reviewed; not read by us |
| $\le 1753/2380 \approx 0.736555$ | Markström, from $T(17,5,4) \ge 627$, as stated in Sidorenko (2021, Section 2) | 2009 | peer reviewed; not read by us |
| $\le 751/1020 \approx 0.736275$ | Sidorenko, arXiv:2009.12955v2, Section 2, stated there as $t(5,4) \ge 807/\binom{18}{4} > 0.2637$ | 2021 | peer reviewed |
| $< 0.691600$ | Mérola Corrêa, Zenodo record, Theorem 2(a) of the edition of 8 October 2026; Theorems 1.1 and 3.5(a) of the edition of 23 October 2026 | 8 October 2026 | preprint; not rerun by us |
| $< 0.69888$ | this record, version 1 (Theorem 1) | 4 December 2026 | preprint |
| $\le 0.70702648$ | Eriksson, Zenodo record, Theorem 1.1 | 4 December 2026 | preprint; not checked by us |

Table: Bounds on the Turán density of $K_5^{(4)}$. The first row is a lower bound, the others are upper bounds. Mérola Corrêa's exact bound is $\pi(K_5^{(4)}) \le 79844220976433/115448720916480$; ours is that of Theorem 1; Eriksson's is $8837831/12500000$. Full references are at the end.

| No certificate of this kind proves an upper bound below | Kind of certificate | Source |
|:-----------------|:------------------------------------------------|:-------------------------------|
| $0.6915987$ | plain flag-algebra certificate on seven vertices (Definition 3.1 there) | Mérola Corrêa, edition of 23 October 2026, Theorem 1.5(b) |
| $0.69159$ | seven-vertex flag squares together with a first-order vertex-stationarity condition | Correia, Zenodo record, Theorem 2 (Table 2, last row) |
| $0.7183554$ | plain on seven vertices, without the blocks of the pair $(5,6)$ | Mérola Corrêa, edition of 23 October 2026, Section 5.2 |

Table: Limits of seven-vertex flag-algebra certificates for $\pi(K_5^{(4)})$, proved by exhibiting exact dual (moment) solutions. They are limits of a method, not bounds on $\pi(K_5^{(4)})$. Our certificate is of the first kind and uses the pair $(5,6)$, so it is subject to the first two rows; the third row shows that it could not reach $0.69888$ without the $(5,6)$ blocks.

*Mérola Corrêa's record.* B. Mérola Corrêa, *Turán densities of complete 4-graphs: certificates, checkers and preprint*, Zenodo, concept doi:10.5281/zenodo.23245169, with the repository <https://github.com/brunomerola/turan4-certificates>. Version 1.0.1 (doi:10.5281/zenodo.23245170, 8 October 2026) contains the preprint *Turán densities of complete 4-graphs via flag algebras on seven vertices*, dated 8 October 2026. Its Theorem 2(a) states $t(5,4) \ge 35604499940047/115448720916480 > 0.308400990997$, hence $\pi(K_5^{(4)}) < 0.691599009003$. Version 1.1.0 (doi:10.5281/zenodo.23605788, 23 October 2026) contains a rewritten edition, *Turán densities of complete 4-graphs and the codegree-squared density of $K_5^{(4)}$* (October 2026). There the same bound is Theorem 3.5(a), and Theorem 1.1 states $\pi(K_5^{(4)}) < 0.6916$. Every version of the record from 1.0.1 to 1.1.0 states $\pi(K_5^{(4)}) < 0.69160$ in its description. The bound is proved by a plain flag-algebra certificate on seven vertices with exact rational entries; its value is computed by programs written separately from the search code, which scan all admissible seven-vertex graphs in integer arithmetic (the data package's verification guide). The preprint states that the certificates have not been checked by a proof assistant. We have read the two editions and the package's description of its checks, but we have not run its programs. We therefore describe the bound as a claimed exact certificate with independent checkers.

*Limits of the method.* A *plain* certificate on $N$ vertices (Mérola Corrêa, edition of 23 October 2026, Definition 3.1) is a list of blocks $(s, m, \tau, \mathcal{F}^\tau_m, Q)$ with $2m - s \le N$ and $Q$ positive semidefinite, evaluated by the quadratic forms $c_Q(H)$ of the flag densities; it is stated for the complements, the 4-graphs in which every five vertices span an edge. Our certificate has blocks $(s,m) = (1,4), (3,5), (5,6)$ with $2m - s = 7$, and our $M_b(H)$ of Section 3 is the distribution of the same triple (labelled root, two disjoint flag sets) that defines $c_Q$. Passing to complements and re-indexing each $Q_b$ by the complemented flags therefore turns it into a plain certificate on seven vertices with value $1 - \max_H \Phi(H)$. By Theorem 1.5(b) of that edition, which exhibits an exact dual point, no plain seven-vertex certificate proves $\pi(K_5^{(4)}) < 1 - b^*$, where $b^* = 1336237682928914994292138923/(7\cdot 2^{89})$ and $1 - b^* > 0.6915987$. Our bound $0.6988798\ldots$ is consistent with this. Mérola Corrêa's certificate is within $2.2 \cdot 10^{-7}$ of that limit (Section 5.2 there), so for certificates of this kind that bound is close to the best possible and ours is $0.00728$ above it. Section 5.2 there also shows that without the pair $(5,6)$ no plain seven-vertex certificate proves $\pi(K_5^{(4)}) < 0.7183554$; our $(5,6)$ blocks are those of dimensions 1024, 960, 904, 854 and 809.

*Eriksson's record.* L. Eriksson's Zenodo record (doi:10.5281/zenodo.24841251, published 4 December 2026) states in its Theorem 1.1 that $\pi(K_5^{(4)}) \le 8837831/12500000 = 0.70702648$, by a seven-vertex flag-algebra certificate with additional case analysis. The Zenodo API gives its creation time as 17:57 UTC on 4 December 2026, about four hours after version 1 of this record (13:45 UTC). Its bound is weaker than both Mérola Corrêa's and ours. We have not checked it.

*Correia's record.* T. Correia's Zenodo record (doi:10.5281/zenodo.25276366, 16 December 2026) proves in its Theorem 1 upper bounds on the minimum-codegree Turán densities, $\gamma(K_5^{(3)}) \le 1467/2000 = 0.7335$ and $\gamma(K_5^{(4)}) \le 429/625 = 0.6864$. The minimum-codegree density $\gamma$ is a different quantity from the Turán density $\pi$; Correia states that it makes no claim of an improved bound on $\pi(K_5^{(4)})$, and notes that Mérola Corrêa's bound gives $\gamma(K_5^{(4)}) < 0.691600$ by averaging. Its Theorem 2 gives, in the last row of its Table 2, an exact rational exchangeable distribution on 169 $K_5^{(4)}$-free 4-graphs on seven vertices that satisfies every positive semidefinite moment condition of seven-vertex flag squares and a first-order vertex-stationarity condition, at edge density $69159/100000$. So no seven-vertex certificate built from flag squares, even with that stationarity condition added, proves $\pi(K_5^{(4)}) < 0.69159$ (Table 2). This also covers certificates of our kind; for plain certificates Mérola Corrêa's limit $0.6915987$ is the sharper one. We have not checked Correia's record.

*Older bounds.* Sidorenko (arXiv:2009.12955v2, Section 1) notes that no value $t(k,r)$ with $k > r > 2$ is known and that Giraud's construction gives $t(5,4) \le 5/16$, that is $\pi(K_5^{(4)}) \ge 11/16$ (Giraud 1990, as cited there). In Section 2 Sidorenko states that Markström (2009) determined $T(n,5,4)$ for $n \le 16$ and proved $T(17,5,4) \ge 627$, which gives $\pi(K_5^{(4)}) \le 1 - 627/\binom{17}{4} = 1753/2380$; one averaging step gives $T(18,5,4) \ge \lceil 18 \cdot 627/14 \rceil = 807$, hence $t(5,4) \ge 807/\binom{18}{4} > 0.2637$ (as stated there); equivalently, since $\binom{18}{4} = 3060$, $\pi(K_5^{(4)}) \le 1 - 807/3060 = 751/1020$. Mérola Corrêa (edition of 23 October 2026, Sections 1 and 2.1) also records the earlier bounds $3/4$, $0.74912$ and $0.74439$, and computes that iterating the averaging step from Markström's bound gives $0.735614$. These are larger than the bounds above and are not listed in Table 1.

*A related class.* J. Mackey (arXiv:2611.32833v2, version 1 of 24 November 2026) proves that the maximum density of a simplicial 3-cocycle over the field of two elements tends to $11/16$, the density of Giraud's construction. Viewed as a 4-graph, a 3-cocycle has an even number of edges in every 5-set, so it is $K_5^{(4)}$-free; this determines the largest density within that subclass and is not a bound on $\pi(K_5^{(4)})$. We have read only the abstract of that preprint.

*What version 1 said, and why it was wrong.* Version 1 of this record (doi:10.5281/zenodo.24832680) stated that the strongest upper bound we had found in the literature was $751/1020 \approx 0.736275$, that our bound was lower by $23839/637500 \approx 0.037395$, and that the interval for $\pi(K_5^{(4)})$ became $[0.6875, 0.69888]$. It reported a search dated 4 December 2026 whose Zenodo queries found no record bounding $\pi(K_5^{(4)})$. Those queries ("Turán", "K_5^4", "flag algebra", "complete 4-graph" and others) returned the most recent Turán records first, and Mérola Corrêa's record, two months older, was not among the hits we read. With that record, the interval known to us is $[11/16, 0.691600]$, and $0.69888$ improves on none of the earlier bounds.

*Searches for this version.* On 24 December 2026 we searched arXiv (the API and the listing search), OpenAlex (with its Semantic Scholar and Crossref fallbacks; the works citing Sidorenko (2021), Markström (2009) and Mérola Corrêa's record), TheoremSearch, zbMATH Open, Zenodo (sorted both by relevance and by date, including the queries "complete 4-graphs", "K_5^(4)", "t(5,4)" and searches of titles and descriptions), public GitHub repositories, and the catalogue of the Hexagon preprint server. The queries and the relevant hits are listed in the archive file `PRIOR_WORK_SWEEP_2026-12-24.md`. We found no upper bound on $\pi(K_5^{(4)})$ below Mérola Corrêa's $0.691600$. This is a report of our searches, not a claim of priority.

## 3. Proof

**Setting.** Let $H_n$ be a $K_5^{(4)}$-free 4-graph on $n \ge 7$ vertices. For a 7-vertex 4-graph $H$ let $\rho(H) = |E(H)|/35$. Averaging over all $\binom{n}{7}$ induced 7-vertex subgraphs $H \subset H_n$ gives $\mathbb{E}_H[\rho(H)] = |E(H_n)|/\binom{n}{4}$ by double counting. Every induced subgraph is $K_5^{(4)}$-free, so it lies in $\mathcal{F}_7$.

**Blocks.** For a type $\sigma$ (a $K_5^{(4)}$-free 4-graph on the labelled set $[k]$) and flag size $m$ with $2m - k = 7$ we use:

- $b = 0$: $(k,m) = (1,4)$. One type; $d_0 = 2$ flags (the 4-set is an edge or not); automorphism group of order 1.
- $b = 1$: $(k,m) = (3,5)$. One type (3 vertices carry no 4-edge); $d_1 = 23$ flags (the 31 $K_5^{(4)}$-free edge patterns on 5 vertices up to swapping the two unlabelled vertices: 15 fixed patterns and 8 swapped pairs); automorphism group $S_3$.
- $b = 2,\dots,6$: $(k,m) = (5,6)$. The $K_5^{(4)}$-free 4-graphs on 5 vertices are determined up to isomorphism by their number of edges $t \in \{0,1,2,3,4\}$; type $\sigma_t$ has automorphism group of order $120, 24, 12, 12, 24$. The flag dimensions are $d_2,\dots,d_6 = 1024, 960, 904, 854, 809$.

For each block $b$ and each 7-vertex 4-graph $H$ let $M_b(H)$ be the $d_b \times d_b$ matrix whose $(F, F')$ entry is the probability, over a uniformly random ordering $(v_1,\dots,v_7)$ of $V(H)$, that $H[v_1..v_k]$ is the type $\sigma$ of block $b$ (as a labelled graph), $H[v_1..v_k, v_{k+1}..v_m]$ is the flag $F$, and $H[v_1..v_k, v_{m+1}..v_7]$ is the flag $F'$. For symmetric positive semidefinite matrices $Q_b$ put
$$\Phi(H) = \rho(H) + \sum_{b=0}^{6} \langle Q_b, M_b(H) \rangle .$$

**Lemma 1.** For every $b$ and every positive semidefinite $Q_b$, $\mathbb{E}_{H \subset H_n}\langle Q_b, M_b(H)\rangle \ge -O_b(1/n)$, where the average is over induced 7-vertex subgraphs.

*Proof.* For an injective map $\theta: [k] \to V(H_n)$ whose image induces $\sigma$, let $X_\theta \in \mathbb{R}^{d_b}$ have entries $(X_\theta)_F$ = the fraction of $(m-k)$-sets $A \subseteq V(H_n) \mathbin{\backslash} \theta([k])$ for which $H_n[\theta, A]$ is the flag $F$. Since $Q_b$ is positive semidefinite, $X_\theta^{\top} Q_b X_\theta \ge 0$. Expand $X_\theta^{\top} Q_b X_\theta$ as an average over ordered pairs $(A,B)$ of such sets. Pairs with $A \cap B \ne \emptyset$ form a fraction $O(1/n)$ of all pairs and contribute $O_b(1/n)$ in absolute value. For disjoint pairs, $\theta([k]) \cup A \cup B$ is a uniformly random 7-set together with a uniformly random ordering of it, so averaging over all injective $\theta$ (with weight 0 when $\theta$ does not induce $\sigma$) gives exactly $\mathbb{E}_{H}\langle Q_b, M_b(H)\rangle$. Hence
$$\mathbb{E}_{H}\langle Q_b, M_b(H)\rangle = \frac{1}{n(n-1)\cdots(n-k+1)} \sum_{\theta} X_\theta^{\top} Q_b X_\theta + O_b(1/n) \ge -O_b(1/n). \qquad\square$$

**Proof of Theorem 1.** By the setting and Lemma 1,
$$\frac{|E(H_n)|}{\binom{n}{4}} = \mathbb{E}_H[\rho(H)] \le \mathbb{E}_H[\Phi(H)] + O(1/n) \le \max_{H \in \mathcal{F}_7} \Phi(H) + O(1/n).$$
Take $H_n$ extremal and let $n \to \infty$; Computational result 2 gives the bound. $\square$

**The certificate and integer form.** Let $S = 10^6$. The certificate stores integer vectors $u_{b,r} \in \mathbb{Z}^{d_b}$ (162 vectors in total) and sets $Q_b = S^{-2}\sum_r u_{b,r}u_{b,r}^{\top}$, which is positive semidefinite by construction; no eigenvalue computation is needed. Let $\widetilde{Q}_b = \sum_{g \in \operatorname{Aut}(\sigma_b)} g\, Q^{\mathbb{Z}}_b\, g^{\top}$ with $Q^{\mathbb{Z}}_b = S^2 Q_b$. Grouping the $5040$ orderings of $[7]$ by the unordered split (type vertices, first flag set, second flag set) gives
$$\Phi^{\mathbb{Z}}(H) := 2520\, S^2\, \Phi(H) = 72 S^2 |E(H)| + 36 \sum_{70\ \text{splits}} (\widetilde{Q}_0)_{F,F'} + 4 \sum_{105\ \text{splits}} (\widetilde{Q}_1)_{F,F'} + \sum_{21\ \text{splits}} (\widetilde{Q}_{2+t})_{F,F'},$$
where the weights come from $72/5040 = 36/2520$ for $b = 0$ ($2 \cdot 3! \cdot 3!$ orderings per split), $8/5040 = 4/2520$ per root ordering for $b = 1$, and $2/5040 = 1/2520$ per root automorphism for $b = 2,\dots,6$; the $|E(H)|/35 = 72|E(H)|/2520$ term gives the first summand. Each split contributes only when the type vertices induce the block's type. $\Phi^{\mathbb{Z}}(H)$ is an integer, and $\Phi(H) \le p/q$ is checked as $q\,\Phi^{\mathbb{Z}}(H) \le 2520\, S^2 p$. The certificate states the bound $698880/1000000 = 2184/3125$; the verifiers also report the exact maximum.

## 4. Verification

### 4.1 What is in the archive and how to run it

Archive layout: `data/K54_turan_order7_certificate.json` (the certificate, integers only), `verify/` (sources), `run_all.sh`, `logs/`, `paper/`, `PRIOR_WORK_SWEEP_2026-12-24.md` (the dated search log of Section 2). Requirements: `clang++` with C++17 and `__int128`, `nm`, and Python 3.9 or later (standard library only). Command, from the unpacked archive:

```
bash run_all.sh
```

It runs four stages and stops at the first non-zero exit status.

1. `verify/independent_cleanroom_verifier.py` (the author's harness; the file name is historical) checks that `verify/verify_k54_exact.cpp` contains no floating-point types or literals, compiles it with `-Wall -Wextra -Werror` and checks with `nm -u` that no `libm` symbol is linked; parses the certificate with a parser that rejects any non-integer number; runs the C++ program, which enumerates the 122 isomorphism classes of $K_5^{(4)}$-free 4-graphs on 6 vertices and the 3,908,438 classes on 7 vertices from scratch, checks $\sum_{H} 5040/|\operatorname{Aut}(H)| = 19{,}199{,}206{,}747$ against a direct count of one-vertex extensions, and evaluates $\Phi^{\mathbb{Z}}$ on every class (exit status non-zero if any class exceeds the bound); recomputes $\Phi$ on 8 test graphs by summing over all 5040 orderings with Python `fractions.Fraction` and requires exact agreement; and requires that 6 corrupted certificates are rejected (bound $11/16$; bound $698879/10^6$; a dropped $(5,6)$ block; a dropped $(3,5)$ block; one altered factor entry; a float literal). Its code and printed messages are those of version 1: the heading "INDEPENDENT CLEAN-ROOM VERIFIER", the comparison "< 751/1020" in its Stage 2 line, and an assertion, with the message "Bound does not improve Sidorenko/Markstrom 751/1020!", that the certificate's bound is below $751/1020$. That arithmetic is correct, but the comparison with $751/1020$ is superseded by Section 2: $751/1020$ is not the best known bound. The code is kept unchanged so that it matches version 1.
2. `verify/cleanroom_verify_k54.cpp` was written separately, sharing no code with the program above. It counts the $K_5^{(4)}$-free labelled 4-graphs on $[7]$ by brute force over all $2^{35}$ edge sets (result $19{,}199{,}206{,}747$), enumerates the isomorphism classes with a different extension order and a different canonical form, recomputes every flag index and group action from the definitions, evaluates $\Phi^{\mathbb{Z}}$ on all classes, and evaluates $\Phi$ literally over 5040 orderings with the unsymmetrised $Q_b$ on 120 graphs. Its exit status is 0 only if all counts and comparisons hold.
3. `verify/cleanroom_tamper_k54.py` builds 10 corrupted certificates (including the exact maximum with numerator decreased by 1, $880588589950228/1260000000000000$) and requires that both C++ programs reject each one. It also prints the difference between the exact maximum and $751/1020$; that number is arithmetic only and, as Section 2 explains, is not a comparison with the best known bound.
4. `verify/stress.py` (Section 4.3).

### 4.2 Fresh replay of 24 December 2026

The archive was unpacked into an empty directory, its checksums were verified, and the four stages were run one after another (12 threads for the C++ programs, on an Apple M5 Max (macOS 27.2.1) with 18 cores and 128 GiB of memory, Apple clang 21.0.0, Python 3.15.3). Stage 1 took 16.6 s, stage 2 took 12.5 s including compilation, stage 3 took 42.0 s and stage 4 took 27.7 s. Both C++ programs report `n_violators=0` and `max_phi_int=1761177179900458` (the stress file asserts that the two values agree, part (H) of Section 4.3); all 6 and all 10 corrupted certificates were rejected. The logs are in `logs/`; in them, run times given in milliseconds by the C++ programs are replaced by `<ms>`, so that a rerun can be compared with the archived log line by line. Version 1 reported the same counts and maximum from a run of 4 December 2026 (total 91 s).

### 4.3 Stress file

`verify/stress.py` (Python standard library, exact arithmetic, every check asserts) tries to break the result by routes that differ from the two C++ programs. (A) It recomputes the block structure from the definitions by brute force: the five isomorphism classes of $K_5^{(4)}$-free 4-graphs on five vertices with automorphism orders $120, 24, 12, 12, 24$, and the flag counts $2, 23, 1024, 960, 904, 854, 809$, which it compares with the lengths of the certificate's vectors. (B) It counts the $K_5^{(4)}$-free 4-graphs on six vertices by Burnside's lemma over $S_6$: $27{,}449$ labelled graphs in $122$ classes, the values the C++ programs obtain with canonical forms. (C) It reads the certificate with a parser that rejects non-integers and bounds $|\Phi^{\mathbb{Z}}(H)|$ a priori by $2^{55}$ from the certificate's vectors; for the certificate's bound $p/q = 698880/10^6$ the two sides of the tested comparison $q\,\Phi^{\mathbb{Z}}(H) \le 2520\,S^2 p$ are then below $2^{74}$ and $2^{71}$, far below the $2^{127}$ limit of `__int128`. Both C++ programs also stop with an error if an intermediate value exceeds $10^{34}$ (about $2^{113}$); the stress file does not recheck those internal values. (D) It recomputes the stated fractions. (E) It checks with exact fractions the order of all values in Tables 1 and 2 and Figure 1, including that our value lies above both limits of Table 2, and recomputes the decimals printed in this paper. (F) On random 4-graphs with $n = 8$ and $9$ vertices it checks the double-counting identity of the setting, and, for one block of each of the kinds $(1,4)$, $(3,5)$ and $(5,6)$ with a random positive semidefinite $Q$, the identities in the proof of Lemma 1: the average over orderings equals the average over disjoint flag pairs, the average over independent pairs is nonnegative, and the two differ by at most $2p\max|Q|$, where $p$ is the probability that two random flag sets meet. (G) It applies 12 mutations, one for each kind of check, and requires every one to be rejected. (H) It compiles both C++ programs again and runs them with the brute-force count skipped: both must report `max_phi_int=1761177179900458` on the certificate, and the two values must agree; with the bound set to the exact maximum both must pass, and with the bound $(1761177179900458 - 1)/(2520 \cdot 10^{12})$ both must fail, which fixes each program's maximum at exactly $1761177179900458$. Last line printed: `stress checks done: 12 mutations rejected`.

### 4.4 What the code checks and what it does not

The code checks the finite statement of Computational result 2: completeness of the enumeration of $\mathcal{F}_7$, and $\Phi(H) \le 2184/3125$ (with the exact maximum) for every $H \in \mathcal{F}_7$, in exact integer arithmetic. It does not check Lemma 1 or the passage from the finite inequality to the density bound (Section 3); the stress file tests the identities used in that proof on small host graphs only. It does not check that the definition of $M_b$ used in the code matches the flag-algebra convention beyond the literal 5040-ordering cross-checks. The certificate was found with a numerical semidefinite-programming search; only the final integer certificate is checked, and the search code is not part of the archive.

## 5. Scope and limits

- Theorem 1 is an upper bound, and it is not the best known one: Mérola Corrêa's bound $0.691600$ of 8 October 2026 is smaller (Section 2). The value of $\pi(K_5^{(4)})$ is open; by the bounds known to us it lies in $[11/16,\ 0.691600]$.
- We have not run Mérola Corrêa's checking programs, and we have not checked the records of Eriksson and Correia. Their results are stated as the sources state them.
- The statement is asymptotic. We give no explicit $n_0$ beyond which $\operatorname{ex}(n,K_5^{(4)})/\binom{n}{4} < 0.69888$.
- Lemma 1 is proved on paper and has not been formalised. It is the standard averaging argument of Razborov's method. Version 1 was checked by an independent referee pass carried out with an AI system; the result has not been peer reviewed.
- The certificate uses types of sizes 1, 3 and 5 only, with no further constraints. By Mérola Corrêa's Theorem 1.5(b) no plain seven-vertex certificate goes below $0.6915987$ (Table 2).
- Unread sources: Giraud (1990), Markström (2009) and Katona, Nemetz and Simonovits (1964) were not read; their results are stated as given in Sidorenko (arXiv:2009.12955v2, Sections 1–2). Of Mackey's preprint we read only the abstract. Razborov (2007) is cited for the method without theorem numbers.
- The two C++ programs and the tamper script were written for this project. Changes since version 1: the two Python scripts gained the two-line assertion guard, `run_all.sh` gained the fourth stage, and `verify/stress.py` is new; the C++ sources and the certificate are byte-identical to version 1.

## 6. AI disclosure

Text and code were produced with substantial help from AI systems; the author directed the work.

## References

1. L. Eriksson, *Breaking the 17-Year Barrier on Turán's 4-Uniform Problem: Certified N=7 Flag-Algebra Bound pi(K_5^(4)) < 1/sqrt(2) and New Finite-n Covering Bounds for All n >= 44*, Zenodo, version v1, 4 December 2026. doi:10.5281/zenodo.24841251.
2. T. Correia, *Seven-Vertex Codegree Turán Bounds for Five-Cliques in 3-Graphs and 4-Graphs*, Zenodo, version 1.0, 16 December 2026. doi:10.5281/zenodo.25276366.
3. G. R. Giraud, *Remarques sur deux problèmes extrémaux*, Discrete Mathematics 84 (1990) 319–321. doi:10.1016/0012-365X(90)90138-8 (as cited in Sidorenko 2021).
4. G. Katona, T. Nemetz, M. Simonovits, *On a graph problem of Turán* (in Hungarian), Matematikai Lapok 15 (1964) 228–238 (as cited in Sidorenko 2021).
5. J. Mackey, *Even Quartets and the Maximum Density of a Simplicial 3-Cocycle*, arXiv:2611.32833v2 (2026).
6. K. Markström, *Extremal hypergraphs and bounds for the Turán density of the 4-uniform $K_5$*, Discrete Mathematics 309 (2009) 5231–5234. doi:10.1016/j.disc.2009.03.035 (as cited in Sidorenko 2021).
7. B. Mérola Corrêa, *Turán densities of complete 4-graphs: certificates, checkers and preprint*, Zenodo, concept doi:10.5281/zenodo.23245169; version 1.0.1, 8 October 2026, doi:10.5281/zenodo.23245170, with the preprint *Turán densities of complete 4-graphs via flag algebras on seven vertices* (8 October 2026); version 1.1.0, 23 October 2026, doi:10.5281/zenodo.23605788, with the preprint *Turán densities of complete 4-graphs and the codegree-squared density of $K_5^{(4)}$* (October 2026). Repository <https://github.com/brunomerola/turan4-certificates>.
8. A. R. Pullagurla, *An order-7 flag-algebra upper bound on the Turán density of $K_5^{(4)}$: $\pi(K_5^{(4)}) < 0.69888$ (computer-assisted)*, Zenodo, version 1, 4 December 2026. doi:10.5281/zenodo.24832680 (version 1 of this record).
9. A. A. Razborov, *Flag algebras*, Journal of Symbolic Logic 72 (2007) 1239–1282. doi:10.2178/jsl/1203350785.
10. A. Sidorenko, *On Turán numbers of the complete 4-graphs*, Discrete Mathematics 344 (2021) 112544. doi:10.1016/j.disc.2021.112544; arXiv:2009.12955v2.
