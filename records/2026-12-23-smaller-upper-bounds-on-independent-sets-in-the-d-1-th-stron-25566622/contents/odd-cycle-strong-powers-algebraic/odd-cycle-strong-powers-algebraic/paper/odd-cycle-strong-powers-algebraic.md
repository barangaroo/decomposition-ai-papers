---
title: 'Smaller upper bounds on independent sets in the $(d+1)$-th strong power of the cycle of length $k\cdot 2^d+1$, $k$ odd'
author: "Aditya Reddy Pullagurla (decomposition.ai)"
date: "23 December 2026 · doi: 10.5281/zenodo.25566622 · Preprint, not peer reviewed"
geometry: margin=2cm
fontsize: 10pt
colorlinks: true
linkcolor: black
urlcolor: blue
header-includes:
  - \usepackage{amsmath,amssymb}
  - \usepackage{tikz}
  - \setlength{\emergencystretch}{3em}
  - \AtBeginDocument{\renewcommand{\setminus}{\mathbin{\backslash}}}
---

# Abstract

Let $d \ge 3$, let $k \ge 1$ be odd and let $p = k \cdot 2^d + 1$. We prove that every independent set in the strong power $C_p^{\boxtimes (d+1)}$ of the $p$-cycle has at most $\frac{k p^d}{2} - \frac{11}{32}\,\frac{p^{d-1}}{18^{d-2}}$ vertices, and fewer than $\frac{k p^3}{2} - \frac{11}{192}\,p^2$ when $d = 3$. Equivalently, these are upper bounds on the size of zero-error codes of length $d+1$ for the channel whose confusability graph is $C_p$. The pairs $(p, d+1)$ covered are the pairs with power $D = d + 1 \ge 4$ in the one parity family, $\ell = (p-1)/2 \equiv 2^{D-2} \pmod{2^{D-1}}$, for which Bohman, Holzman and Natarajan (2013) report a known upper bound better than the Lovász bound and the fractional bound $\frac{k p^d - 1}{2}$, namely the bound $\frac{k p^d - 3}{2}$ that they attribute to Baumert, McEliece, Rodemich, Rumsey, Stanley and Taylor (1971). Our bound is smaller than $\frac{k p^d - 3}{2}$ for every such pair, and an exact integer form of the argument gives, for example, $\alpha(C_{17}^{\boxtimes 5}) \le 41{,}731$ ($41{,}759$ by the bound of Baumert et al., $41{,}752$ by the author's companion record) and $\alpha(C_{25}^{\boxtimes 4}) \le 23{,}381$ (previously $23{,}436$). For $k = 1$ it implies the bound $\frac{p^d - p}{2}$ of the author's companion record. For $C_9^{\boxtimes 4}$ the method gives $358$, weaker than the computer-assisted $352$ of the companion record and than the bound $350$ that Bohman, Holzman and Natarajan report from unpublished work.

The method is a stability theorem proved by induction on the dimension: an independent set in $C_p^{\boxtimes m}$ ($p = k' 2^m + 1$) whose size is within an explicit threshold $\tau_m \ge (p/18)^{m-2} - 1$ of the maximum determines a unique affine hyperplane $H^*$ from the Bohman–Holzman–Natarajan classification of maximum independent sets: every nearly maximum slice (deficit at most $\tau_{m-1}$) has the hole hyperplane cut out of $H^*$, and on every full slice the holes are exactly those of $H^*$. For odd $k$, a $2$-adic valuation argument shows that no independent set in $C_p^{\boxtimes(d+1)}$ has nearly maximum slices on three axes at once, and a counting argument turns this into the bound. The proofs are on paper and have not been formalised. Three standard-library Python scripts, written separately, check the lemmas on finite ranges, the even-$k$ examples that show where odd $k$ is needed, random near-maximum independent sets, and every number in the tables. Preprint, not peer reviewed.

# 1. Introduction and prior work

For an odd integer $p \ge 5$, let $C_p$ be the $p$-cycle on $\mathbb{Z}_p$. The strong power $C_p^{\boxtimes m}$ has vertex set $\mathbb{Z}_p^m$, two distinct vertices being adjacent when every coordinate differs by $-1$, $0$ or $1$ modulo $p$. Independent sets in $C_p^{\boxtimes m}$ are the zero-error codes of length $m$ for a channel with confusability graph $C_p$, and also packings of cubes of side $2$ in the discrete torus of side $p$; $\alpha(C_p^{\boxtimes m})^{1/m}$ tends to the Shannon capacity $\Theta(C_p)$ [1].

**General upper bounds.** Two general bounds are available for $\alpha(C_{2\ell+1}^{\boxtimes D})$ [6, Eqs. (1)–(2)]: the Lovász bound $\alpha(C_p^{\boxtimes D}) \le \vartheta(C_p)^D$ [4], where, for odd $p$, $\vartheta(C_p) = \frac{p\cos(\pi/p)}{1+\cos(\pi/p)}$ (the standard formula attributed to [4], which we did not read; Section 5), and the bound $\alpha(G \boxtimes H) \le \alpha(G)\alpha^*(H)$, which gives $\alpha(C_p^{\boxtimes D}) \le \lfloor \frac{p}{2}\alpha(C_p^{\boxtimes (D-1)}) \rfloor$. Bohman, Holzman and Natarajan [6, pp. 2–3] write that the only parameters for which a better upper bound is known (apart from two specific small examples) are $D \ge 3$ and $\ell \equiv 2^{D-2} \pmod{2^{D-1}}$, where Baumert et al. [2] proved the fractional bound minus $1$ (in the words of [6]; the companion record [9], which read [2], says that [2] states this bound and gives the argument for $C_{13}^{\boxtimes 3}$). Writing $D = d + 1$, these parameters are $p = k \cdot 2^d + 1$ with $k$ odd. Baumert et al. [2] and Hales [3] proved $\alpha(C_{k 2^m + 1}^{\boxtimes m}) = k (k 2^m + 1)^{m-1}$ (as cited in [5, 6]), so the fractional bound is $\frac{k p^d - 1}{2}$ and the bound of Baumert et al. is
$$\alpha\!\left(C_{k \cdot 2^d + 1}^{\boxtimes (d+1)}\right) \le \frac{k p^d - 3}{2}. \tag{0}$$
For $D = 3$ ($d = 2$, $p = 8n + 5$), Bohman, Holzman and Natarajan [6, Theorems 1–2] determined $\alpha(C_{8n+5}^{\boxtimes 3})$ when $8n + 5$ is prime and within $2$ in general. They state that the dimension-reduction technique is available in all dimensions but the structural information about lower-dimensional sets is not, and that it could possibly be obtained inductively [6, p. 4]. Their classification of all maximum independent sets in $C_{k 2^m + 1}^{\boxtimes m}$ [5, Lemma 1 and Theorem 2] is the starting point of our induction. For $C_9^{\boxtimes 4}$ they report the bound $\alpha(C_9^{\boxtimes 4}) \le 350$ from unpublished work [5, p. 2; 6, p. 4].

**Earlier stability results.** Stability arguments for these graphs go back to Bohman, Holzman and Natarajan. They characterise the almost maximum independent sets of $C_{8n+5}^{\boxtimes 2}$ and describe this as a stability result, used in the proof of their Theorem 2 and given in full in a longer version of their paper [6, p. 4]; and the unpublished bound $350$ rests on structural properties of near maximum independent sets in $C_9^{\boxtimes 2}$ and $C_9^{\boxtimes 3}$ [5, p. 2], described as stability results for large independent sets [6, p. 4]. Theorem 1 below is a stability theorem in every dimension $m \ge 3$ for the family $C_{k 2^m + 1}^{\boxtimes m}$; as far as our search found (below), no such statement for $m \ge 3$ has been published, but we have not seen the unpublished results behind the bound $350$.

**The companion record.** The author's record [9], published together with this one, proves $\alpha(C_p^{\boxtimes (d+1)}) \le \frac{p^d - p}{2}$ for $p = 2^d + 1$ and every $d \ge 3$ [9, Theorem 1] from the rigidity of maximum slices alone, and $\alpha(C_9^{\boxtimes 4}) \le 352$, $\alpha(C_9^{\boxtimes 5}) \le 1547$, $\alpha(C_9^{\boxtimes 6}) \le 6784$ with computer assistance [9, Theorem 2]. Our Theorem 2 implies [9, Theorem 1] for every $d \ge 3$ (it gives $\Delta(S) > p$ when $k = 1$; Section 3.2), and extends the slice-rigidity argument to near-maximum slices and to odd $k \ge 3$. At $C_9^{\boxtimes 4}$ the computer-assisted bound $352$ of [9] is stronger than our $358$.

**This note.** We treat the case $D \ge 4$ of the family above. Theorem 2 gives a bound below (0) by an amount of order $p^{d-1}$ for fixed $d$ (with constant $\frac{11}{32 \cdot 18^{d-2}}$). The trivial gap between $\frac{k p^d}{2}$ and the product lower bound $\alpha(C_p^{\boxtimes d})\,\alpha(C_p) = \frac{k p^{d-1}(p-1)}{2}$ is $\frac{k p^{d-1}}{2}$, so the improvement is a fraction at least $\frac{11}{16 k \cdot 18^{d-2}}$ of this gap; we do not determine $\alpha(C_p^{\boxtimes (d+1)})$ for any $p$ in the family. Within this family the Lovász bound is not stronger than the fractional bound except at $C_9^{\boxtimes 4}$: Proposition 3 shows $\vartheta(C_p)^{d+1} > \frac{k p^d}{2}$ for all $(d,k) \neq (3,1)$, and $\lfloor \vartheta(C_9)^4 \rfloor = 361$.

**Search for prior work.** On 23 December 2026 we searched arXiv, OpenAlex, TheoremSearch, zbMATH Open, Zenodo, GitHub and the Hexagon preprint server for upper bounds on these independence numbers and for stability results on near-maximum independent sets in powers of odd cycles, and listed the works citing [5] and [6] (log `PRIOR_WORK_SEARCH_2026-12-23.md` in the archive; OpenAlex was partly rate-limited and zbMATH Open partly failed, and the citing works were listed through Semantic Scholar instead). The citing works give lower bounds on Shannon capacities of odd cycles, treat other graphs, or concern third powers of cycle powers [8]; other work on odd cycles, such as the bound of Polak and Schrijver for $C_7$ [7], also concerns lower bounds. Apart from [9] and the unpublished $350$ for $C_9^{\boxtimes 4}$, we found no upper bound on $\alpha(C_{k \cdot 2^d + 1}^{\boxtimes (d+1)})$, $d \ge 3$, below (0). This is a report of our search, not a claim of priority.

Figure 1 shows the gain of our bounds over (0) for the $17$ graphs of Table 2, and Table 1 places the result among the known upper bounds.

\begin{figure}[htbp]
\centering
\begin{tikzpicture}[font=\footnotesize]
\input{figures/fig1.tex}
\end{tikzpicture}
\caption{Gain $\frac{kp^d-3}{2} - (\text{bound})$ of three upper bounds on $\alpha(C_p^{\boxtimes(d+1)})$ over the bound (0), logarithmic scale, for the $17$ graphs of Table 2. Discs: the exact form (14) of Theorem 2(3). Squares: the closed forms (11)–(12) of Theorem 2(2), rounded to an odd deficit. Triangles ($k = 1$ only): the bound $(p^d - p)/2$ of [9, Theorem 1]. Exact values from \texttt{data/benchmark\_tables.md}, drawn by \texttt{paper/figures/make\_fig1.py}.}
\end{figure}

Table: Upper bounds on $\alpha(C_p^{\boxtimes (d+1)})$ for $p = k \cdot 2^d + 1$, $k$ odd, $d \ge 3$ (the case $D = d+1 \ge 4$ of the parity family of [6, p. 2]). The row for [6, Theorems 1–2] concerns the case $D = 3$, which this paper does not treat.

| Source | Setting | Upper bound |
|------------|-------|-------------|
| Lovász [4] | every graph | $\lfloor \vartheta(C_p)^{d+1} \rfloor$; above $\frac{kp^d}{2}$ unless $(d,k) = (3,1)$ (Prop. 3), $361$ for $C_9^{\boxtimes 4}$ |
| fractional bound [6, Eq. (2)] | every graph | $\frac{kp^d - 1}{2}$ |
| Baumert et al. [2], as described in [6, p. 2] | the parity family | $\frac{kp^d - 3}{2}$, i.e. (0) |
| Bohman, Holzman, Natarajan [6, Theorems 1–2] | $D = 3$, $p = 8n + 5$ | exact when $p$ is prime, within $2$ otherwise |
| Bohman, Holzman, Natarajan, unpublished [5, p. 2; 6, p. 4] | $C_9^{\boxtimes 4}$ | $350$ |
| companion record [9, Theorem 1] | $k = 1$, $d \ge 3$ | $\frac{p^d - p}{2}$ |
| companion record [9, Theorem 2], computer-assisted | $C_9^{\boxtimes 4}$ | $352$ |
| **this paper, Theorem 2(2)** | $k$ odd, $d \ge 3$ | $\frac{kp^d}{2} - \frac{11}{32}\frac{p^{d-1}}{18^{d-2}}$ ($d \ge 4$); $< \frac{kp^3}{2} - \frac{11}{192}p^2$ ($d = 3$) |
| **this paper, Theorem 2(3)** | $k$ odd, $d \ge 3$ | $\frac{kp^d - \Delta^*(p,d)}{2}$; values in Table 2, e.g. $358$ for $C_9^{\boxtimes 4}$ |

## Notation

Following [5, p. 3; 6]:

- For an independent set $S \subseteq C_p^{\boxtimes m}$, a maximal clique $K_v := v + \{0, 1\}^m$ ($v \in \mathbb{Z}_p^m$) is a **hole** of $S$ if $K_v \cap S = \emptyset$. We identify $K_v$ with $v$ and write $H(S) \subseteq \mathbb{Z}_p^m$ for the set of holes. The hole set determines $S$ [5, p. 3].
- For an axis $u \in \{1, \dots, m\}$ and $i \in \mathbb{Z}_p$, the **slice** $W_i^{(u)}(S) := S \cap \{x : x_u \in \{i, i+1\}\}$ projects injectively (drop coordinate $u$) onto an independent set $\widetilde{W}_i^{(u)}(S) \subseteq C_p^{\boxtimes (m-1)}$, and $H(\widetilde{W}_i^{(u)}(S)) = \{\pi_u(v) : v \in H(S),\ v_u = i\}$, where $\pi_u$ omits coordinate $u$. For distinct axes $u, v$, $\widetilde{W}_{i,j}^{(u,v)}(S) \subseteq C_p^{\boxtimes (m-2)}$ is defined in the same way from $x_u \in \{i,i+1\}$, $x_v \in \{j, j+1\}$.
- $\operatorname{bal}_p(x)$ is the representative of $x \in \mathbb{Z}_p$ in $[-(p-1)/2, (p-1)/2]$; $v_2(n)$ is the $2$-adic valuation and $\tau(n)$ the number of positive divisors of $n$.
- For $p = k \cdot 2^m + 1$ and an independent set $A \subseteq C_p^{\boxtimes m}$, the **deficit** is $\delta(A) := k p^{m-1} - |A| \ge 0$. Each vertex of $A$ lies in exactly two slices along a fixed axis $u$, and $\alpha(C_p^{\boxtimes (m-1)}) = 2k p^{m-2}$, so the slice deficits $\delta_i^{(u)} := 2kp^{m-2} - |W_i^{(u)}(A)|$ satisfy
  $$\sum_{i \in \mathbb{Z}_p} \delta_i^{(u)} = 2\,\delta(A). \tag{1}$$
- For $S \subseteq C_p^{\boxtimes (d+1)}$ with $p = k \cdot 2^d + 1$, the **total deficit** is
  $$\Delta(S) := k p^d - 2|S| = \sum_{i \in \mathbb{Z}_p} \delta\!\left(\widetilde{W}_i^{(u)}(S)\right) \qquad \text{for every axis } u. \tag{2}$$
  When $k$ is odd, $\Delta(S)$ is odd and $|S| = \frac{k p^d - \Delta(S)}{2}$.
- A **BHN hyperplane** in $\mathbb{Z}_p^m$ ($p = k' 2^m + 1$) is the hole set $H(T)$ of a maximum independent set $T \subseteq C_p^{\boxtimes m}$. By the classification of Bohman, Holzman and Natarajan [5, Lemma 1 and Theorem 2] these are affine hyperplanes; their coefficients are described in Section 3.1.

# 2. Results

For $p = 4\ell + 1 \ge 9$, let
$$E(p) := \bigl\{\pm 2t \bmod p : t \mid \ell,\; t > 0\bigr\} \subseteq \mathbb{Z}_p$$
be the set of signed even divisors of $2\ell = (p - 1)/2$ modulo $p$, so $|E(p)| = 2\tau(\ell)$. Let $q_{\min}(p)$ be the smallest prime factor of $p$, and define two integer invariants:
$$M_{\mathrm{lb}}(p) := \begin{cases} p - 2\tau(\ell) & \text{if } p \text{ is prime,} \\ \min\!\left(p - 2\tau(\ell),\; \dfrac{p\bigl(q_{\min}(p) - 1\bigr)}{2\,q_{\min}(p)}\right) & \text{if } p \text{ is composite,} \end{cases} \tag{4}$$
$$M_{\mathrm{exact}}(p) := \min_{\substack{g \mid p \\ g < p}} \left(p - g \max_{r \in \mathbb{Z}_g} \bigl|E(p) \cap (r + g\mathbb{Z}_p)\bigr|\right). \tag{5}$$
In Lemma 2 we prove that $M_{\mathrm{exact}}(p)$ equals $\min_{\mu \in \mathbb{Z}_p \setminus \{0\},\, \nu \in \mathbb{Z}_p} \#\{z \in \mathbb{Z}_p : \mu z + \nu \notin E(p)\}$ and satisfies $M_{\mathrm{exact}}(p) \ge M_{\mathrm{lb}}(p) \ge p/3$ for every $p = 4\ell + 1 \ge 9$.

For any $M \in \{M_{\mathrm{lb}}(p), M_{\mathrm{exact}}(p)\}$:

- At dimension $d = 3$ ($p = 8k + 1 \ge 9$), define the base threshold
  $$\tau_3^{\mathrm{base}}(p; M) := \begin{cases} \left\lfloor \dfrac{M - 1}{2} \right\rfloor & \text{if } p \text{ is prime,} \\[8pt] \min\!\left(\left\lfloor \dfrac{M - 1}{2} \right\rfloor,\; \dfrac{p - 1}{4}\right) & \text{if } p \text{ is composite.} \end{cases} \tag{6}$$
- For $p \equiv 1 \pmod{16}$ ($d \ge 4$, hence $p \ge 17$), define the cap
  $$L(p; M) := \begin{cases} \min\!\left(\left\lfloor \dfrac{M - 1}{3} \right\rfloor,\; \left\lfloor \dfrac{p - 2}{4} \right\rfloor\right) & \text{if } p \text{ is prime,} \\[8pt] \min\!\left(\left\lfloor \dfrac{M - 1}{3} \right\rfloor,\; \dfrac{p - 1}{8}\right) & \text{if } p \text{ is composite,} \end{cases} \tag{7}$$
  and define the thresholds $\tau_2, \tau_3, \dots, \tau_d$ by
  $$\tau_2 := 0, \qquad \tau_m := \left\lfloor \frac{(L + 1)(\tau_{m-1} + 1) - 1}{2} \right\rfloor \qquad (m = 3, \dots, d). \tag{8}$$

**Theorem 1 (stability of the hole hyperplane).** Let $p = k \cdot 2^d + 1$ with $d \ge 3$ and $k \ge 1$ (odd or even), and let $M \in \{M_{\mathrm{lb}}(p), M_{\mathrm{exact}}(p)\}$. Define $\tau_2 = 0$; if $d = 3$ set $\tau_3 = \tau_3^{\mathrm{base}}(p; M)$, and if $d \ge 4$ define $L = L(p; M)$ and $\tau_3, \dots, \tau_d$ by (7)–(8). Then:

1. For every $d \ge 4$, $L(p; M) \ge 3$ and $L(p; M) + 1 \ge p/9$, whence
   $$\tau_m + 1 \ge \left(\frac{L(p; M) + 1}{2}\right)^{m-2} \ge \left(\frac{p}{18}\right)^{m-2} \qquad \text{for all } m \in \{2, \dots, d\}. \tag{9}$$
2. For every $m \in \{2, \dots, d\}$ (setting $k_m := k \cdot 2^{d-m}$, so $p = k_m \cdot 2^m + 1$) and every independent set $A \subseteq C_p^{\boxtimes m}$ with deficit $\delta(A) = k_m p^{m-1} - |A| \le \tau_m$, there exists a **unique** affine hyperplane $H^*(A) \subset \mathbb{Z}_p^m$ such that:
   - $H^*(A) = H(T)$ for a maximum independent set $T \subseteq C_p^{\boxtimes m}$ from the Bohman–Holzman–Natarajan classification [5, Lemma 1 and Theorem 2];
   - for $m = 2$, $H^*(A) = H(A)$;
   - for $m \ge 3$, for **every** coordinate axis $u \in \{1, \dots, m\}$ and **every** index $i \in \mathbb{Z}_p$ whose $(m-1)$-dimensional slice satisfies $\delta(\widetilde{W}_i^{(u)}(A)) \le \tau_{m-1}$,
     $$H^*\!\left(\widetilde{W}_i^{(u)}(A)\right) = \bigl\{\pi_u(v) : v \in H^*(A),\; v_u = i\bigr\}. \tag{10}$$

**Theorem 2 (upper bounds for all $d \ge 3$ and all odd $k \ge 1$).** Let $d \ge 3$ and let $k \ge 1$ be an **odd** integer, with $p = k \cdot 2^d + 1$. Let $S \subseteq C_p^{\boxtimes (d+1)}$ be any independent set and $\Delta(S) := k p^d - 2|S|$.

1. (*No three nearly maximum slices.*) With $\tau_{d-1}, \tau_d$ as in Theorem 1, there is no triple of distinct axes $u_1, u_2, u_3 \in \{1, \dots, d+1\}$ and indices $i_1, i_2, i_3 \in \mathbb{Z}_p$ such that each $d$-dimensional slice $\widetilde{W}_{i_a}^{(u_a)}(S)$ has deficit at most $\tau_d$ and each pairwise $(d-1)$-dimensional intersection $\widetilde{W}_{i_a, i_b}^{(u_a, u_b)}(S)$ ($a < b$) has deficit at most $\tau_{d-1}$. In particular, no independent set in $C_p^{\boxtimes (d+1)}$ has maximum $d$-dimensional slices on three distinct axes simultaneously. (By contrast, for every even $k \ge 2$, every maximum independent set of $C_p^{\boxtimes (d+1)}$, of size $\frac{k}{2} p^d$, has maximum $d$-dimensional slices on all $d + 1$ axes.)
2. (*Closed forms.*)
   - For $d = 3$ and every odd $k \ge 1$ ($p = 8k + 1$):
     $$\Delta(S) \ge \frac{11}{96}\, p^2, \qquad \alpha\!\left(C_{8k+1}^{\boxtimes 4}\right) \le \left\lfloor \frac{k p^3 - \lceil 11 p^2 / 96 \rceil}{2} \right\rfloor < \frac{k p^3}{2} - \frac{11}{192}\, p^2. \tag{11}$$
   - For every $d \ge 4$ and every odd $k \ge 1$ ($p = k \cdot 2^d + 1 \ge 17$), with $M \in \{M_{\mathrm{lb}}(p), M_{\mathrm{exact}}(p)\}$:
     $$\Delta(S) \ge \frac{11}{16}\, p\,(\tau_d + 1) \ge \frac{11}{16}\, \frac{p^{d-1}}{18^{d-2}}, \qquad \alpha\!\left(C_{k \cdot 2^d + 1}^{\boxtimes (d+1)}\right) \le \frac{k p^d}{2} - \frac{11}{32}\, \frac{p^{d-1}}{18^{d-2}}. \tag{12}$$
3. (*Exact integer form.*) Setting $A := \tau_d + 1$ and $B := \tau_{d-1} + 1$, let $\Delta^*(p, d)$ be the smallest positive odd integer $\Delta$ such that either $\Delta \ge A p$, or there exist integers $0 \le e_2 \le e_3 \le \min(p - 1, \lfloor \Delta / A \rfloor)$ satisfying
   $$\bigl(\max(0,\; p - e_2 - r_3)\bigr)^2 \le \left\lfloor \frac{2(\Delta - A e_2)}{B} \right\rfloor, \qquad r_3 := \left\lfloor \frac{2 \min\!\left(A - 1,\, \lfloor (\Delta - A e_3)/(p - e_3) \rfloor\right)}{B} \right\rfloor. \tag{13}$$
   Then $\Delta(S) \ge \Delta^*(p, d)$, and hence
   $$\alpha\!\left(C_{k \cdot 2^d + 1}^{\boxtimes (d+1)}\right) \le \frac{k p^d - \Delta^*(p, d)}{2}. \tag{14}$$

**Proposition 3 (comparison with (0), the Lovász bound, and higher powers).** For every $d \ge 3$ and every odd $k \ge 1$ ($p = k \cdot 2^d + 1$):

1. Both the closed-form bounds (11)–(12) and the exact bound (14) are strictly smaller than the bound $\frac{k p^d - 3}{2}$ of (0) and strictly smaller than Lovász's bound $\lfloor \vartheta(C_p)^{d+1} \rfloor$.
2. For all higher powers $m \ge d + 1$, iterating $\alpha(C_p^{\boxtimes m}) \le \lfloor \frac{p}{2}\alpha(C_p^{\boxtimes (m-1)}) \rfloor$ from (14) gives a strictly smaller bound than iterating from (0).

**Computational result 4 (values of the bounds for 17 graphs).** Table 2 evaluates Theorem 2(3) with $M = M_{\mathrm{exact}}(p)$ in exact integer and rational arithmetic, for the $17$ graphs listed; Table 3 iterates the fractional bound to two higher powers. The values are computed by `verify/algebra_exact.py` (Check 5) and recomputed by `verify/cleanroom_check.py` and `verify/stress.py`.

Here $\Delta^* = \Delta^*(p,d)$ is defined in (13), the bound is $(k p^d - \Delta^*)/2$, and the Lovász column is $\lfloor \vartheta(C_p)^{d+1} \rfloor$, computed from rational enclosures of $\pi$ (the lower and upper enclosure give the same integer part). The file `data/benchmark_tables.md` gives the full table, with the intermediate quantities $M_{\mathrm{exact}}(p)$, $L$, $\tau_d$, the closed-form value and the product lower bound $\frac{k p^{d-1}(p-1)}{2}$.

\begingroup\scriptsize\setlength{\tabcolsep}{3pt}

Table: Upper bounds from Theorem 2(3) for $17$ graphs $C_p^{\boxtimes (d+1)}$, $p = k \cdot 2^d + 1$, compared with (0) and with the Lovász bound. Exact arithmetic; values from `data/benchmark_tables.md`.

| Graph | $(d,k)$ | $\Delta^*$ | this note | (0) | Lovász | gain |
|---|---:|---:|---:|---:|---:|---:|
| $C_9^{\boxtimes 4}$ | $(3, 1)$ | $13$ | $358$ | $363$ | $361$ | $5$ |
| $C_{17}^{\boxtimes 5}$ | $(4, 1)$ | $59$ | $41{,}731$ | $41{,}759$ | $42{,}498$ | $28$ |
| $C_{25}^{\boxtimes 4}$ | $(3, 3)$ | $113$ | $23{,}381$ | $23{,}436$ | $24{,}029$ | $55$ |
| $C_{33}^{\boxtimes 6}$ | $(5, 1)$ | $601$ | $19{,}567{,}396$ | $19{,}567{,}695$ | $19{,}906{,}000$ | $299$ |
| $C_{41}^{\boxtimes 4}$ | $(3, 5)$ | $329$ | $172{,}138$ | $172{,}301$ | $175{,}574$ | $163$ |
| $C_{49}^{\boxtimes 5}$ | $(4, 3)$ | $625$ | $8{,}646{,}889$ | $8{,}647{,}200$ | $8{,}782{,}056$ | $311$ |
| $C_{57}^{\boxtimes 4}$ | $(3, 7)$ | $563$ | $647{,}894$ | $648{,}174$ | $657{,}747$ | $280$ |
| $C_{65}^{\boxtimes 7}$ | $(6, 1)$ | $27{,}717$ | $37{,}709{,}431{,}454$ | $37{,}709{,}445{,}311$ | $38{,}142{,}303{,}694$ | $13{,}857$ |
| $C_{73}^{\boxtimes 4}$ | $(3, 9)$ | $1{,}023$ | $1{,}750{,}065$ | $1{,}750{,}575$ | $1{,}771{,}604$ | $510$ |
| $C_{81}^{\boxtimes 5}$ | $(4, 5)$ | $2{,}439$ | $107{,}615{,}583$ | $107{,}616{,}801$ | $108{,}757{,}228$ | $1{,}218$ |
| $C_{89}^{\boxtimes 4}$ | $(3, 11)$ | $1{,}513$ | $3{,}876{,}573$ | $3{,}877{,}328$ | $3{,}916{,}505$ | $755$ |
| $C_{97}^{\boxtimes 6}$ | $(5, 3)$ | $140{,}689$ | $12{,}880{,}940{,}041$ | $12{,}881{,}010{,}384$ | $12{,}994{,}718{,}930$ | $70{,}343$ |
| $C_{113}^{\boxtimes 5}$ | $(4, 7)$ | $18{,}579$ | $570{,}656{,}474$ | $570{,}665{,}762$ | $575{,}204{,}854$ | $9{,}288$ |
| $C_{129}^{\boxtimes 8}$ | $(7, 1)$ | $5{,}581{,}921$ | $297{,}233{,}648{,}454{,}544$ | $297{,}233{,}651{,}245{,}503$ | $299{,}200{,}611{,}539{,}768$ | $2{,}790{,}959$ |
| $C_{145}^{\boxtimes 5}$ | $(4, 9)$ | $12{,}605$ | $1{,}989{,}221{,}510$ | $1{,}989{,}227{,}811$ | $2{,}001{,}866{,}737$ | $6{,}301$ |
| $C_{161}^{\boxtimes 6}$ | $(5, 5)$ | $179{,}511$ | $270{,}438{,}952{,}247$ | $270{,}439{,}042{,}001$ | $271{,}973{,}890{,}407$ | $89{,}754$ |
| $C_{193}^{\boxtimes 7}$ | $(6, 3)$ | $53{,}644{,}033$ | $77{,}523{,}784{,}001{,}857$ | $77{,}523{,}810{,}823{,}872$ | $77{,}891{,}452{,}395{,}616$ | $26{,}822{,}015$ |

\endgroup

For $C_9^{\boxtimes 4}$ the bound $358$ is below $363$ and $361$ but above the computer-assisted $352$ of [9] and the bound $350$ reported from unpublished work in [5, p. 2; 6, p. 4]. For $C_{17}^{\boxtimes 5}$ and $C_{33}^{\boxtimes 6}$ (the other rows with $k = 1$), the bound $\frac{p^d-p}{2}$ of [9] is $41{,}752$ and $19{,}567{,}680$.

Table: Iterating $\alpha(C_p^{\boxtimes m}) \le \lfloor \frac{p}{2}\alpha(C_p^{\boxtimes (m-1)}) \rfloor$ from the bound of Table 2 and from (0), for powers $m = d+2, d+3$; Lovász column $\lfloor \vartheta(C_p)^m \rfloor$. Same scripts.

| Graph | **this note, iterated** | (0), iterated | Lovász $\lfloor \vartheta(C_p)^m \rfloor$ | gain |
|---|---:|---:|---:|---:|
| $C_{17}^{\boxtimes 6}$ | **$354{,}713$** | $354{,}951$ | $358{,}131$ | $238$ |
| $C_{17}^{\boxtimes 7}$ | **$3{,}015{,}060$** | $3{,}017{,}083$ | $3{,}017{,}978$ | $2{,}023$ |
| $C_{25}^{\boxtimes 5}$ | **$292{,}262$** | $292{,}950$ | $299{,}183$ | $688$ |
| $C_{25}^{\boxtimes 6}$ | **$3{,}653{,}275$** | $3{,}661{,}875$ | $3{,}724{,}991$ | $8{,}600$ |
| $C_{33}^{\boxtimes 7}$ | **$322{,}862{,}034$** | $322{,}866{,}967$ | $327{,}703{,}693$ | $4{,}933$ |
| $C_{33}^{\boxtimes 8}$ | **$5{,}327{,}223{,}561$** | $5{,}327{,}304{,}955$ | $5{,}394{,}841{,}249$ | $81{,}394$ |
| $C_{41}^{\boxtimes 5}$ | **$3{,}528{,}829$** | $3{,}532{,}170$ | $3{,}593{,}987$ | $3{,}341$ |
| $C_{41}^{\boxtimes 6}$ | **$72{,}340{,}994$** | $72{,}409{,}485$ | $73{,}568{,}485$ | $68{,}491$ |
| $C_{49}^{\boxtimes 6}$ | **$211{,}848{,}780$** | $211{,}856{,}400$ | $214{,}939{,}117$ | $7{,}620$ |
| $C_{49}^{\boxtimes 7}$ | **$5{,}190{,}295{,}110$** | $5{,}190{,}481{,}800$ | $5{,}260{,}593{,}018$ | $186{,}690$ |

# 3. Proofs

Table: Map of the proof.

| Statement | Uses | Proved in |
|---|---|---|
| Lemma 1 (ratios of even divisors) | elementary | Section 3.1 |
| Lemma 2 (affine maps into $E(p)$) | elementary | Section 3.1 |
| Corollary 1 (realizing hyperplanes) | Lemma 1; [5, Lemma 1] | Section 3.1 |
| Theorem 1(1) (size of $L$, $\tau_m$) | Lemma 2(1) | Section 3.1 |
| Theorem 1(2) (stability, induction on $m$) | [5, Lemma 3]; Lemma 2; Corollary 1; (1); (15) | Section 3.1 |
| Lemma 3 ($2$-adic valuations) | [5, Lemma 1 and Theorem 2] | Section 3.2 |
| Theorem 2(1) (no three nearly maximum slices) | Theorem 1(2) at $m = d, d-1$; Lemma 3 | Section 3.2 |
| Theorem 2(3) (exact form) | Theorem 2(1); (1); (2) | Section 3.2 |
| Theorem 2(2) (closed forms) | Theorem 2(3); Theorem 1(1); Lemma 2(1); (15) | Section 3.2 |
| Proposition 3 | Theorem 2; Theorem 1(1) | Section 3.2 |

## 3.1 Proof of Theorem 1

### Two arithmetic lemmas

**Lemma 1 (ratios of even divisors).** *Let $M \ge 2$ be an even integer and $p = 2M + 1$. If $a, b, c$ are positive even divisors of $M$ with $a < b$ such that $b \equiv \pm a c \pmod p$, then $b = a c$, and in particular $2a \mid b$.*

*Proof.* We split according to the size of $a c$:

- **Case 1 ($a c \le M$).** Since $1 \le b \le M$ and $1 \le a c \le M$, we have $0 < b + a c \le 2M < p$, so $b \equiv -a c \pmod p$ is impossible. Likewise $|b - a c| < M < p$, so $b \equiv a c \pmod p$ forces $b = a c$. Since $c$ is a positive even integer, $2a \mid b$.
- **Case 2 ($a c > M$).** Set $a' := M/a$, $b' := M/b$, and $c' := M/c$. These are positive integers dividing $M$, with $b' < a'$ (since $a < b$) and $a' c' = M^2 / (a c) < M$ (since $a c > M$). Using $2M \equiv -1 \pmod p$, multiply $b \equiv \pm a c \pmod p$ by $8 a' b' c'$:
  $$(2 b b')(4 a' c') \equiv \pm (2 a a')(2 c c')(2 b') \pmod p \;\Longrightarrow\; -4 a' c' \equiv \pm 2 b' \pmod p.$$
  Since $p$ is odd, dividing by $-2$ gives $2 a' c' \equiv \mp b' \pmod p$.
  - If $2 a' c' \equiv b' \pmod p$: since $1 \le b' < a' \le a' c' < M$, we have $0 < 2 a' c' - b' < 2M < p$, impossible.
  - If $2 a' c' \equiv -b' \pmod p$: because $a' \mid M$ and $a' c' < M = a' a$, we have $c' \le a - 1$, so $M - a' c' = a'(a - c') \ge a'$. Hence
    $$0 < 2 a' c' + b' < 2 a' c' + a' \le 2 a' c' + (M - a' c') = M + a' c' < 2M < p,$$
    again impossible. Thus Case 2 cannot occur. $\square$

**Lemma 2 (affine maps into $E(p)$).** *Let $p = 4\ell + 1 \ge 9$, let $E(p) = \{\pm 2t \bmod p : t \mid \ell,\, t > 0\}$, and let $M_{\mathrm{lb}}(p)$ and $M_{\mathrm{exact}}(p)$ be defined by (4)–(5). Then:*

1. $\min_{\mu \in \mathbb{Z}_p \setminus \{0\},\, \nu \in \mathbb{Z}_p} \#\{z \in \mathbb{Z}_p : \mu z + \nu \notin E(p)\} = M_{\mathrm{exact}}(p) \ge M_{\mathrm{lb}}(p) \ge p/3$.
2. *If $F \subseteq \mathbb{Z}_p$ satisfies $|F| > p - M_{\mathrm{exact}}(p)$ and there exist $\mu, \nu \in \mathbb{Z}_p$ such that $\mu z + \nu \in E(p)$ for all $z \in F$, then $\mu \equiv 0 \pmod p$.*
3. *A subset $F \subseteq \mathbb{Z}_p$ contains two elements $y_1, y_2$ with $\gcd(y_2 - y_1, p) = 1$ whenever $|F| \ge 2$ (if $p$ is prime) or $|F| \ge (p + 1)/2$ (if $p$ is composite).*

*Proof.*

1. For any $\mu \in \mathbb{Z}_p \setminus \{0\}$ and $\nu \in \mathbb{Z}_p$, set $g := \gcd(\mu, p)$. Then $g$ is a proper divisor of $p$, $q := p/g \ge q_{\min}(p) \ge 3$ is odd, and as $z$ runs over $\mathbb{Z}_p$ the map $z \mapsto \mu z + \nu \pmod p$ hits every element of the coset $C := \nu + g\mathbb{Z}_p$ exactly $g$ times. Therefore
   $$\#\{z \in \mathbb{Z}_p : \mu z + \nu \notin E(p)\} = p - g\,|E(p) \cap (\nu + g\mathbb{Z}_p)|.$$
   Taking the minimum over all proper divisors $g \mid p$ and all residues $r = \nu \bmod g \in \mathbb{Z}_g$ yields the exact identity with $M_{\mathrm{exact}}(p)$.

   To bound $M_{\mathrm{exact}}(p)$ from below by $M_{\mathrm{lb}}(p)$:
   - If $g = 1$, then $C = \mathbb{Z}_p$ and $p - g|E(p) \cap C| = p - |E(p)| = p - 2\tau(\ell)$. Notice that every element of $E(p)$ has an even balanced representative in $[-(p-1)/2, (p-1)/2] \setminus \{0\}$, and there are exactly $2\ell = (p-1)/2$ nonzero even integers in this interval; hence $2\tau(\ell) \le (p-1)/2$, giving $p - 2\tau(\ell) \ge (p+1)/2 > p/3$.
   - If $g > 1$ (only possible when $p$ is composite), the $q$ balanced representatives of $C = \nu + g\mathbb{Z}_p$ in $(-p/2, p/2)$ form an arithmetic progression $a_1 < a_2 < \dots < a_q$ with common difference $g$ (because $(-p/2, p/2) \cap \mathbb{Z}$ is a block of $p = q g$ consecutive integers). Since $g$ is odd, consecutive terms $a_m, a_{m+1}$ have opposite parity. Hence at least $\lfloor q/2 \rfloor = (q - 1)/2$ elements of $C$ have odd balanced representative and therefore lie outside $E(p)$. Thus
     $$p - g|E(p) \cap C| \ge g \cdot \frac{q - 1}{2} = \frac{p - g}{2} \ge \frac{p - p/q_{\min}(p)}{2} = \frac{p\bigl(q_{\min}(p) - 1\bigr)}{2\,q_{\min}(p)} \ge \frac{p}{3},$$
     where the last inequality uses $q_{\min}(p) \ge 3$. Combining both cases gives $M_{\mathrm{exact}}(p) \ge M_{\mathrm{lb}}(p) \ge p/3$.
2. If $\mu \not\equiv 0 \pmod p$, part 1 yields at least $M_{\mathrm{exact}}(p)$ values of $z \in \mathbb{Z}_p$ with $\mu z + \nu \notin E(p)$, forcing $|F| \le p - M_{\mathrm{exact}}(p)$, contradiction.
3. For prime $p$, any two distinct elements $y_1, y_2 \in F$ satisfy $\gcd(y_2 - y_1, p) = 1$. For composite odd $p$, $\alpha(C_p) = (p-1)/2$, so any subset $F \subseteq \mathbb{Z}_p$ of size at least $(p+1)/2$ contains an adjacent pair $(y_0, y_0 + 1)$, which satisfies $\gcd((y_0+1) - y_0, p) = 1$. $\square$

### Hole hyperplanes of maximum independent sets

By [5, Lemma 1 & Theorem 2, pp. 3–4; Lemma 3, p. 5; Lemma 5 & pp. 6–7], a subset $H_0 \subset \mathbb{Z}_p^m$ ($m \ge 2$, $p = k_m \cdot 2^m + 1$) is the hole set $H(T)$ of a maximum independent set $T \subseteq C_p^{\boxtimes m}$ if and only if $H_0$ is a translate of a hyperplane $\sum_{j=1}^m c_j x_j \equiv 0 \pmod p$ whose pairwise generators $\Delta_{j, \ell} := -c_j c_\ell^{-1} \pmod p$ ($j \neq \ell$) lie in $E(p)$ and satisfy the divisibility chain of [5, p. 7]. Lemma 1 shows that membership of all pairwise ratios in $E(p)$ *alone* suffices to guarantee that $H_0 = H(T)$ for a valid BHN maximum independent set $T$:

**Corollary 1 (realizing hyperplanes).** *Let $m \ge 2$ and $p = k_m \cdot 2^m + 1$ ($M_0 := k_m \cdot 2^{m-1} = (p-1)/2$). If $H_0 = \{x \in \mathbb{Z}_p^m : x_1 + \sum_{j=2}^m c_j x_j \equiv \gamma_0 \pmod p\}$ satisfies $-c_j c_\ell^{-1} \bmod p \in E(p)$ for all distinct $j, \ell \in \{1, \dots, m\}$ (setting $c_1 = 1$), then there exists a maximum independent set $T \subseteq C_p^{\boxtimes m}$ with $H(T) = H_0$.*

*Proof.* Every element of $E(p)$ is invertible modulo $p$ (since $2t \mid 2\ell$ and $\gcd(2\ell, 4\ell+1) = 1$), so each $c_j$ is a unit modulo $p$. For $j \in \{2, \dots, m\}$, set $a_j := |\operatorname{bal}_p(c_j)|$; because $-c_j \in E(p)$, each $a_j$ is a positive even divisor of $M_0$. For distinct $j, \ell \in \{2, \dots, m\}$, $-c_\ell c_j^{-1} \in E(p)$ gives a positive even divisor $c \mid M_0$ with $a_\ell \equiv \pm a_j c \pmod p$. We cannot have $a_\ell = a_j$, because $\gcd(a_j, p) = 1$ would force $c \equiv \pm 1 \pmod p$, impossible since $c \in [2, M_0]$ is even. Permute $\{2, \dots, m\}$ so that $0 < a_2 < a_3 < \dots < a_m \le M_0$. By Lemma 1 applied to each pair $(a_j, a_{j+1})$, $2 a_j \mid a_{j+1}$ for $j = 2, \dots, m - 1$. Define
$$p_1 := \frac{a_2}{2}, \qquad p_j := \frac{a_{j+1}}{2 a_j} \;\;(2 \le j \le m - 1), \qquad p_m := \frac{M_0}{a_m}.$$
Each $p_j$ is a positive integer, and their product is
$$\prod_{j=1}^m p_j = \frac{a_2}{2} \cdot \frac{a_3}{2 a_2} \cdots \frac{a_m}{2 a_{m-1}} \cdot \frac{k_m \cdot 2^{m-1}}{a_m} = k_m.$$
Thus $\mathbf{p} = (p_1, \dots, p_m)$ is a cyclic factorization of $k_m$ of length $m$ with BHN coefficients $s_1 = 1$ and $s_j = \prod_{t=1}^{j-1} 2 p_t = a_j$ ($2 \le j \le m$). Let $J_- := \{j \in \{2, \dots, m\} : \operatorname{bal}_p(c_j) < 0\}$. Negating coordinate $x_j \mapsto -x_j$ for each $j \in J_-$ sends each maximal clique $K_v = v + \{0, 1\}^m$ to the clique with base vertex $v'_j = -v_j - 1$ for $j \in J_-$ and $v'_j = v_j$ for $j \notin J_-$, transforming $H(S_{\mathbf{p}}) = \{v : v_1 + \sum_{j=2}^m a_j v_j \equiv 0 \pmod p\}$ into $\{v' : v'_1 + \sum_{j=2}^m \operatorname{bal}_p(c_j) v'_j \equiv \sum_{j \in J_-} a_j \pmod p\}$. Undoing the permutation of $\{2, \dots, m\}$ (which leaves coordinate $1$ fixed) and translating by $(\gamma_0 - \sum_{j \in J_-} a_j) e_1$ therefore transforms the maximum independent set $S_{\mathbf{p}}$ of [5, Lemma 1, p. 3] into a maximum independent set $T \subseteq C_p^{\boxtimes m}$ with $H(T) = H_0$. $\square$

### Proof of Theorem 1

**Part 1 (Bounds on $L$ and $\tau_m$).** Suppose $d \ge 4$, so $p = k \cdot 2^d + 1 \ge 17$. By Lemma 2(1), $M \ge M_{\mathrm{lb}}(p) \ge p/3$. For any positive integer $n$, $\lfloor (n-1)/3 \rfloor + 1 = \lceil n/3 \rceil \ge n/3$, so $\lfloor (M - 1)/3 \rfloor + 1 \ge M/3 \ge p/9$. If $p$ is prime, $p \equiv 1 \pmod{16}$ gives $\lfloor (p-2)/4 \rfloor + 1 = (p-1)/4 > p/9$ (as $p \ge 17$); if $p$ is composite, $p \equiv 1 \pmod{16}$ gives $(p-1)/8 + 1 = (p+7)/8 > p/9$. Hence $L(p; M) + 1 \ge p/9$. Moreover, if $p \ge 33$ then $M \ge 11$ implies $\lfloor (M-1)/3 \rfloor \ge 3$ and $(p-1)/8 \ge 4$, while the sole integer $p \in [17, 32]$ with $p \equiv 1 \pmod{16}$ is prime $p = 17$, where $\ell = 4$, $\tau(4) = 3$, $M = 17 - 6 = 11$, and $L(17; 11) = \min(\lfloor 10/3 \rfloor, \lfloor 15/4 \rfloor) = 3$. Thus $L(p; M) \ge 3$ for every $d \ge 4, k \ge 1$.

For the recurrence (8), put $x = (L + 1)(\tau_{m-1} + 1) \in \mathbb{Z}_{\ge 1}$. If $x = 2t$ is even then $\tau_m = \lfloor (2t - 1)/2 \rfloor = t - 1$, so $\tau_m + 1 = t = x/2$; if $x = 2t + 1$ is odd then $\tau_m = t$, so $\tau_m + 1 = t + 1 > x/2$. In both cases $\tau_m + 1 \ge \frac{L + 1}{2}(\tau_{m-1} + 1)$. Inducting from $\tau_2 + 1 = 1$ gives (9).

Note also the exact bad-degree property of (8): for every $m \in \{3, \dots, d\}$,
$$2 \tau_m \le (L + 1)(\tau_{m-1} + 1) - 1 \;\Longleftrightarrow\; \left\lfloor \frac{2 \tau_m}{\tau_{m-1} + 1} \right\rfloor \le L. \tag{15}$$

**Part 2 (Proof of Consistency Property (10) by Induction on $m$).**

**Base Case $m = 2$.** Since $\tau_2 = 0$, $\delta(A) = 0$, so $A$ is a maximum independent set in $C_p^{\boxtimes 2}$. By [5, Lemma 3, p. 5] (and [6, Lemma 9, p. 8]), $H^*(A) := H(A)$ is a line in $\mathbb{Z}_p^2$ with slope in $E(p)$.

**Case $m = 3$.** Let $A \subseteq C_p^{\boxtimes 3}$ satisfy $\delta(A) \le \tau_3$. Whether $\tau_3 = \tau_3^{\mathrm{base}}(p; M)$ (when $d = 3$) or $\tau_3 = \lfloor L/2 \rfloor$ (when $d \ge 4$, where $L \le (M-1)/3 < M - 1$ implies $\lfloor L/2 \rfloor \le \tau_3^{\mathrm{base}}(p; M)$), we have both $2\tau_3 < M \le M_{\mathrm{exact}}(p)$ and, when $p$ is composite, $2\tau_3 \le (p-1)/2$.

For each axis $u \in \{1, 2, 3\}$, let $F_u := \{i \in \mathbb{Z}_p : \delta(\widetilde{W}_i^{(u)}(A)) = 0\}$ be the set of full $2$-dimensional slices. By (1), $|\mathbb{Z}_p \setminus F_u| \le 2\delta(A) \le 2\tau_3$, so $|F_u| \ge p - 2\tau_3 > p - M_{\mathrm{exact}}(p)$, and by Lemma 2(3) each $F_u$ contains two elements with invertible difference modulo $p$ (when $p$ is prime, $|F_u| > 2\tau(\ell) \ge 4 \ge 2$; when $p$ is composite, $|F_u| \ge p - (p-1)/2 = (p+1)/2$).

By the $m = 2$ base case, for each $z \in F_3$, $y \in F_2$, and $x \in F_1$:

- $H(A) \cap \{x_3 = z\} = \{(x, y, z) : x + \alpha(z) y \equiv \beta(z) \pmod p\}$ with $\alpha(z) \in E(p)$;
- $H(A) \cap \{x_2 = y\} = \{(x, y, z) : x + \gamma(y) z \equiv \delta(y) \pmod p\}$ with $\gamma(y) \in E(p)$;
- $H(A) \cap \{x_1 = x\} = \{(x, y, z) : y + \eta(x) z \equiv \zeta(x) \pmod p\}$ with $\eta(x) \in E(p)$.

For every $(y, z) \in F_2 \times F_3$, the $1$-dimensional slice $\{x_2 = y, x_3 = z\}$ contains a unique hole in $H(A) \cap \{x_3 = z\}$ and a unique hole in $H(A) \cap \{x_2 = y\}$, so their $x_1$-coordinates must coincide:
$$\beta(z) - \alpha(z) y \equiv \delta(y) - \gamma(y) z \pmod p \qquad \forall (y, z) \in F_2 \times F_3. \tag{16}$$
Choose $y_1, y_2 \in F_2$ with $\gcd(y_2 - y_1, p) = 1$. Subtracting (16) at $y_2$ and $y_1$ and multiplying by $(y_2 - y_1)^{-1} \pmod p$ gives $\alpha(z) \equiv \mu z + \nu \pmod p$ for all $z \in F_3$, where $\mu := (y_2 - y_1)^{-1}(\gamma(y_2) - \gamma(y_1))$. Since $\alpha(z) \in E(p)$ for all $z \in F_3$ and $|F_3| > p - M_{\mathrm{exact}}(p)$, Lemma 2(2) forces $\mu \equiv 0 \pmod p$, so $\alpha(z) \equiv \alpha_0 \in E(p)$ is constant on $F_3$.

Substituting $\alpha(z) = \alpha_0$ into (16) and subtracting at two elements $z_1, z_2 \in F_3$ with $\gcd(z_2 - z_1, p) = 1$ yields $\gamma(y) \equiv \gamma_0 \in E(p)$ constant on $F_2$. Rearranging (16) gives $\beta(z) + \gamma_0 z \equiv \delta(y) + \alpha_0 y \pmod p$ for all $(y, z) \in F_2 \times F_3$, so both sides equal a single constant $c_0 \in \mathbb{Z}_p$. Define the global affine hyperplane
$$H_0 := \bigl\{(x, y, z) \in \mathbb{Z}_p^3 : x + \alpha_0 y + \gamma_0 z \equiv c_0 \pmod p\bigr\}.$$
Then $H(A) \cap \{x_3 = z\} = H_0 \cap \{x_3 = z\}$ for every $z \in F_3$ and $H(A) \cap \{x_2 = y\} = H_0 \cap \{x_2 = y\}$ for every $y \in F_2$. Finally, fix any $x \in F_1$. Because $\alpha_0 \in E(p)$ is a unit modulo $p$, for every $z \in F_3$ the unique point $(x, y, z) \in H_0$ has $y \equiv \alpha_0^{-1}(c_0 - x - \gamma_0 z)$ and lies in $H(A) \cap \{x_1 = x\}$; hence $\alpha_0^{-1}(c_0 - x - \gamma_0 z) + \eta(x) z \equiv \zeta(x) \pmod p$ for all $z \in F_3$. Subtracting at $z_1, z_2 \in F_3$ ($\gcd(z_2 - z_1, p) = 1$) forces $\eta(x) \equiv \alpha_0^{-1}\gamma_0 \pmod p$ and $\zeta(x) \equiv \alpha_0^{-1}(c_0 - x) \pmod p$. Thus $H(A) \cap \{x_1 = x\} = H_0 \cap \{x_1 = x\}$ for every $x \in F_1$, and all three pairwise ratios $\alpha_0, \gamma_0, \alpha_0^{-1}\gamma_0$ belong to $E(p)$. Because $E(p)$ is closed under negation and modular inversion modulo $p$ (as $(2t)(2\ell/t) = 4\ell \equiv -1 \pmod p$ for every $t \mid \ell$), all six ordered pairwise ratios $-c_j c_\ell^{-1}$ ($j \neq \ell$) lie in $E(p)$. By Corollary 1, $H_0 = H(T)$ for a valid BHN maximum independent set $T \subseteq C_p^{\boxtimes 3}$. Uniqueness of $H_0$ follows by evaluating on $\{x_3 = z_1\}$ and $\{x_3 = z_2\}$ with $\gcd(z_2 - z_1, p) = 1$.

**Induction Step $m - 1 \to m$ ($4 \le m \le d$).** Assume Theorem 1(2) holds for dimensions $m - 2$ and $m - 1$, and let $A \subseteq C_p^{\boxtimes m}$ satisfy $\delta(A) \le \tau_m$. Put $L := L(p; M)$. By (7), we have:

- $3 L < M \le M_{\mathrm{exact}}(p)$ (so $p - 3L > p - M_{\mathrm{exact}}(p)$);
- $p - 4L \ge 2$ when $p$ is prime, and $p - 4L \ge (p+1)/2$ when $p$ is composite (so by Lemma 2(3), every subset of $\mathbb{Z}_p$ of size at least $p - 4L$ contains two elements with invertible difference modulo $p$).

For each axis $u \in \{1, \dots, m\}$, define the set of $(m-1)$-rigid slices
$$G_u := \bigl\{i \in \mathbb{Z}_p : \delta\!\left(\widetilde{W}_i^{(u)}(A)\right) \le \tau_{m-1}\bigr\}.$$
By (1) and (15), the number of non-rigid indices on axis $u$ satisfies
$$|\mathbb{Z}_p \setminus G_u| \le \left\lfloor \frac{2\,\delta(A)}{\tau_{m-1} + 1} \right\rfloor \le \left\lfloor \frac{2 \tau_m}{\tau_{m-1} + 1} \right\rfloor \le L, \qquad \text{so } |G_u| \ge p - L.$$
For every $u \in \{1, \dots, m\}$ and every $i \in G_u$, the induction hypothesis at $m - 1$ assigns a unique BHN hyperplane $H_{u, i} := H^*(\widetilde{W}_i^{(u)}(A)) \subset \mathbb{Z}_p^{m-1}$. Call a pair $(i, j) \in G_u \times G_v$ ($u \neq v$) **good** if $\delta(\widetilde{W}_{i, j}^{(u, v)}(A)) \le \tau_{m-2}$. By (1) and (15) at level $m - 1$, for each fixed $i \in G_u$ and any $v \neq u$, the number of $j \in \mathbb{Z}_p$ with $\delta(\widetilde{W}_{i, j}^{(u, v)}(A)) \ge \tau_{m-2} + 1$ is at most $\lfloor 2 \tau_{m-1} / (\tau_{m-2} + 1) \rfloor \le L$. For every good pair $(i, j) \in G_u \times G_v$, applying the induction hypothesis (10) at level $m - 1$ to both $\widetilde{W}_i^{(u)}(A)$ and $\widetilde{W}_j^{(v)}(A)$ gives
$$H_{u, i} \cap \{x_v = j\} = H^*\!\left(\widetilde{W}_{i, j}^{(u, v)}(A)\right) = H_{v, j} \cap \{x_u = i\} \qquad \text{in } \mathbb{Z}_p^{m-2}. \tag{17}$$

We now lock all $H_{u, i}$ to a single global hyperplane $H_0$ in four steps:

- **Step A (Locking common slopes on axes $m$ and $m - 1$).** Because $m \ge 4$, coordinate $1 \notin \{m - 1, m\}$. Normalize each $H_{m, i_m}$ ($i_m \in G_m$) and $H_{m-1, i_{m-1}}$ ($i_{m-1} \in G_{m-1}$) so that coordinate $x_1$ has coefficient $1$:
  $$H_{m, i_m} : \; x_1 + \sum_{j=2}^{m-1} c_{m, j}(i_m) x_j \equiv \gamma_m(i_m) \pmod p,$$ $$H_{m-1, i_{m-1}} : \; x_1 + \sum_{j=2}^{m-2} c_{m-1, j}(i_{m-1}) x_j + c_{m-1, m}(i_{m-1}) x_m \equiv \gamma_{m-1}(i_{m-1}) \pmod p.$$
  For every good pair $(i_{m-1}, i_m) \in G_{m-1} \times G_m$, equating the two affine hyperplanes in $\mathbb{Z}_p^{m-2}$ (variables $x_1, \dots, x_{m-2}$, coefficient $1$ on $x_1$) in (17) forces:
  $$c_{m, j}(i_m) = c_{m-1, j}(i_{m-1}) \quad \forall j \in \{2, \dots, m - 2\}, \tag{18}$$
  $$\gamma_m(i_m) - c_{m, m-1}(i_m)\, i_{m-1} \equiv \gamma_{m-1}(i_{m-1}) - c_{m-1, m}(i_{m-1})\, i_m \pmod p. \tag{19}$$
  For any two $i_m, i_m' \in G_m$, the number of $i_{m-1} \in G_{m-1}$ forming a good pair with both is at least $|G_{m-1}| - 2L \ge p - 3L > 0$; likewise every $i_{m-1} \in G_{m-1}$ has at least $|G_m| - L \ge p - 2L > 0$ good neighbors in $G_m$. Hence (18) forces constants $c_2, \dots, c_{m-2} \in E(p)$ such that $c_{m, j}(i_m) = c_{m-1, j}(i_{m-1}) = c_j$ for all $j \in \{2, \dots, m-2\}$, all $i_m \in G_m$, and all $i_{m-1} \in G_{m-1}$.

- **Step B (Locking $c_{m-1}, c_m$, and $\gamma_0$ across all of $G_{m-1}$ and $G_m$).** Since $|G_{m-1}| \ge p - L \ge p - 4L$, choose $y_1, y_2 \in G_{m-1}$ with $\gcd(y_2 - y_1, p) = 1$, and let $S_{12} \subseteq G_m$ be the set of indices $i_m \in G_m$ forming a good pair with both $y_1$ and $y_2$. Then $|S_{12}| \ge |G_m| - 2L \ge p - 3L > p - M_{\mathrm{exact}}(p)$. Subtracting (19) at $y_2$ and $y_1$ and dividing by $(y_2 - y_1)$ gives $c_{m, m-1}(i_m) \equiv \mu\, i_m + \nu \pmod p$ for all $i_m \in S_{12}$. Since $c_{m, m-1}(i_m) \in E(p)$ (because $H_{m, i_m}$ is a BHN hyperplane with $c_1 = 1$), Lemma 2(2) forces $\mu \equiv 0 \pmod p$, so $c_{m, m-1}(i_m) \equiv c_{m-1} \in E(p)$ is constant on $S_{12}$.

  Set $c_m := c_{m-1, m}(y_1) \in E(p)$ and $\gamma_0 := \gamma_{m-1}(y_1) + c_{m-1} y_1$. Evaluating (19) at $i_{m-1} = y_1$ gives $\gamma_m(i_m) \equiv \gamma_0 - c_m i_m \pmod p$ for all $i_m \in S_{12}$. Now let $i_{m-1} \in G_{m-1}$ be **arbitrary**. The set $N(i_{m-1}) \cap S_{12}$ of $i_m \in S_{12}$ forming a good pair with $i_{m-1}$ has size at least $|S_{12}| - L \ge p - 4L$, so by Lemma 2(3) it contains two elements $z_1, z_2$ with $\gcd(z_2 - z_1, p) = 1$. Substituting $\gamma_m(i_m) = \gamma_0 - c_m i_m$ and $c_{m, m-1}(i_m) = c_{m-1}$ into (19) yields
  $$\bigl(c_{m-1, m}(i_{m-1}) - c_m\bigr)\, i_m \equiv \gamma_{m-1}(i_{m-1}) + c_{m-1} i_{m-1} - \gamma_0 \pmod p \qquad \forall i_m \in N(i_{m-1}) \cap S_{12}.$$
  Subtracting at $z_1, z_2$ gives $c_{m-1, m}(i_{m-1}) = c_m$, and then $\gamma_{m-1}(i_{m-1}) = \gamma_0 - c_{m-1} i_{m-1}$, for **every** $i_{m-1} \in G_{m-1}$. Next, let $i_m \in G_m$ be **arbitrary**. The set $N(i_m) \cap G_{m-1}$ has size at least $|G_{m-1}| - L \ge p - 2L \ge p - 4L$, so it contains two elements $y_1', y_2'$ with $\gcd(y_2' - y_1', p) = 1$. Substituting $c_{m-1, m}(i_{m-1}) = c_m$ and $\gamma_{m-1}(i_{m-1}) = \gamma_0 - c_{m-1} i_{m-1}$ into (19) and subtracting at $y_1', y_2'$ yields $c_{m, m-1}(i_m) = c_{m-1}$ and $\gamma_m(i_m) = \gamma_0 - c_m i_m$ for **every** $i_m \in G_m$.

  Setting $H_0 := \{x \in \mathbb{Z}_p^m : x_1 + \sum_{j=2}^m c_j x_j \equiv \gamma_0 \pmod p\}$ (writing $c_1 = 1$), we have proved $H_{u, i} = H_0 \cap \{x_u = i\}$ for $u \in \{m - 1, m\}$ and all $i \in G_u$.

- **Step C (Locking every remaining axis $w \in \{1, \dots, m - 2\}$).** Fix any $w \in \{1, \dots, m - 2\}$ and any $i_w \in G_w$. The set $N(i_w) \cap G_m$ of good neighbors of $i_w$ in $G_m$ has size at least $|G_m| - L \ge p - 2L \ge p - 4L$, so it contains two elements $z_1, z_2$ with $\gcd(z_2 - z_1, p) = 1$. Choose any pivot index $r \in \{1, \dots, m\} \setminus \{w, m\}$ and normalize $H_{w, i_w} = \{x_r + \sum_{j \notin \{w, r\}} a_j x_j \equiv b \pmod p\}$; likewise rewrite $H_0 \cap \{x_w = i_w\}$ as $\{x_r + \sum_{j \notin \{w, r\}} (c_j c_r^{-1}) x_j \equiv c_r^{-1}(\gamma_0 - c_w i_w) \pmod p\}$. For $t \in \{1, 2\}$, (17) and Step B give $H_{w, i_w} \cap \{x_m = z_t\} = H_{m, z_t} \cap \{x_w = i_w\} = H_0 \cap \{x_w = i_w, x_m = z_t\}$. Equating these affine hyperplanes in $\mathbb{Z}_p^{m-2}$ (coefficient $1$ on $x_r$) forces $a_j = c_j c_r^{-1}$ for all $j \notin \{w, r, m\}$ and $b - a_m z_t \equiv c_r^{-1}(\gamma_0 - c_w i_w - c_m z_t) \pmod p$ for $t = 1, 2$. Subtracting $t = 2$ and $t = 1$ (since $\gcd(z_2 - z_1, p) = 1$) gives $a_m = c_m c_r^{-1}$ and $b = c_r^{-1}(\gamma_0 - c_w i_w)$. Thus $H_{w, i_w} = H_0 \cap \{x_w = i_w\}$ for every $w \in \{1, \dots, m\}$ and every $i_w \in G_w$.

- **Step D (BHN realizability and uniqueness of $H_0$).** For any distinct coordinates $j, \ell \in \{1, \dots, m\}$, since $m \ge 4$ there exists an axis $w \notin \{j, \ell\}$, and $|G_w| \ge p - L > 0$ supplies some $i_w \in G_w$. Because $H_{w, i_w} = H_0 \cap \{x_w = i_w\}$ is a valid BHN hyperplane in $\mathbb{Z}_p^{m-1}$, its pairwise ratio $-c_j c_\ell^{-1}$ belongs to $E(p)$. By Corollary 1, $H_0 = H(T)$ for a maximum independent set $T \subseteq C_p^{\boxtimes m}$. Finally, any hyperplane $H_0'$ satisfying (10) agrees with $H_0$ on $\{x_m = z_1\}$ and $\{x_m = z_2\}$ for two elements $z_1, z_2 \in G_m$ with $\gcd(z_2 - z_1, p) = 1$, forcing $H_0' = H_0$. This completes the induction and the proof of Theorem 1. $\square$

**Remark (hole hyperplanes versus containment).** In $C_9^{\boxtimes 3}$ every vertex outside a maximum independent set $T$ has at least $3$ neighbours in $T$ (checked by computer, Check 4 of `verify/algebra_exact.py`). By contrast, for $k \ge 2$ (e.g., $C_{25}^{\boxtimes 3}$ with cyclic factorization $(3, 1, 1)$), $T$ contains $1$-dimensional threads of spacing $2$, so vertices outside $T$ can have degree $2$ into $T$. Deleting the two neighbors of such a vertex and inserting it produces an independent set $A$ with $\delta(A) = 1$ and $A \not\subseteq T$ (and similarly $6$ disjoint swaps yield $|A| = 1869 = |T| - 6$, $|A \setminus T| = 6$, verified in `verify/algebra_exact.py`, Check 4). Theorem 1 still determines the hole hyperplane: for every $A$ with $\delta(A) \le \tau_m$ the full slices of $A$ carry the holes of one BHN hyperplane, and random examples of this kind are checked in S3 of `verify/stress.py`.


## 3.2 Proof of Theorem 2 and Proposition 3

### The $2$-adic valuation bijection and Theorem 2(1)

**Lemma 3 ($2$-adic valuations for odd $k$).** *Let $d \ge 3$, let $k \ge 1$ be odd, and let $p = k \cdot 2^d + 1$. Let $T \subseteq C_p^{\boxtimes d}$ be any maximum independent set with hole hyperplane $H(T) = \{x \in \mathbb{Z}_p^d : \sum_{j=1}^d c_j x_j \equiv \gamma \pmod p\}$, and fix any reference coordinate $r \in \{1, \dots, d\}$. Then the $d - 1$ integers*
$$\bigl\{v_2\bigl(|\operatorname{bal}_p(c_j c_r^{-1})|\bigr) : j \in \{1, \dots, d\} \setminus \{r\}\bigr\}$$
*form a bijection onto $\{1, 2, \dots, d - 1\}$.*

*Proof.* By [5, Lemma 1 & Theorem 2, pp. 3–4], up to coordinate permutation and sign flips on the coordinates, $(c_1, \dots, c_d)$ is proportional modulo $p$ to $(s_1, \dots, s_d)$, where $s_1 = 1$ and $s_a = 2^{a-1} \prod_{t=1}^{a-1} p_t$ ($2 \le a \le d$) for some cyclic factorization $(p_1, \dots, p_d)$ with $\prod_{t=1}^d p_t = k$. Because $k$ is odd, every $p_t$ is odd. Let the permutation send coordinate $r$ to position $b \in \{1, \dots, d\}$ and coordinate $j \neq r$ to position $a \in \{1, \dots, d\} \setminus \{b\}$. Then $c_j c_r^{-1} \equiv \pm s_a s_b^{-1} \pmod p$.

- **If $a > b$:** $s_a / s_b = 2^{a - b} \prod_{t=b}^{a-1} p_t$ is a positive integer bounded above by $2^{d-1} k = (p-1)/2$. Hence $|\operatorname{bal}_p(c_j c_r^{-1})| = 2^{a - b} \prod_{t=b}^{a-1} p_t$. Because every $p_t$ is odd, $v_2(|\operatorname{bal}_p(c_j c_r^{-1})|) = a - b \in \{1, \dots, d - b\}$.
- **If $a < b$:** using $2^d k = p - 1 \equiv -1 \pmod p$,
  $$s_a s_b^{-1} \equiv -\frac{2^d k}{2^{b - a} \prod_{t=a}^{b-1} p_t} = -2^{d + a - b} \frac{k}{\prod_{t=a}^{b-1} p_t} \pmod p.$$
  Since $a < b$ implies $d + a - b \le d - 1$ and $\frac{k}{\prod_{t=a}^{b-1} p_t} \le k$ is an odd positive integer, the magnitude $2^{d + a - b} \frac{k}{\prod_{t=a}^{b-1} p_t}$ lies in $[2, 2^{d-1} k] = [2, (p-1)/2]$. Hence $|\operatorname{bal}_p(c_j c_r^{-1})| = 2^{d + a - b} \frac{k}{\prod_{t=a}^{b-1} p_t}$, whose $2$-adic valuation is $d + a - b \in \{d - b + 1, \dots, d - 1\}$.

As $a$ ranges over $\{1, \dots, d\} \setminus \{b\}$, $(a - b) \bmod d$ ranges bijectively over $\{1, 2, \dots, d - 1\}$. $\square$

*Proof of Theorem 2(1).* Assume for contradiction that three distinct axes—without loss of generality axes $1, 2, 3$—have indices $i_1, i_2, i_3 \in \mathbb{Z}_p$ such that $\delta(\widetilde{W}_{i_u}^{(u)}(S)) \le \tau_d$ for $u \in \{1, 2, 3\}$ and $\delta(\widetilde{W}_{i_u, i_v}^{(u, v)}(S)) \le \tau_{d-1}$ for all $1 \le u < v \le 3$. By Theorem 1, each $\widetilde{W}_{i_u}^{(u)}(S)$ has a unique BHN hole hyperplane $H_u := H^*(\widetilde{W}_{i_u}^{(u)}(S)) \subset \mathbb{Z}_p^d$ (in the coordinates $\{1, \dots, d+1\} \setminus \{u\}$), and applying (10) to each pair $(u, v)$ gives three exact hyperplane equalities in $\mathbb{Z}_p^{d-1}$:
$$H_1 \cap \{x_2 = i_2\} = H_2 \cap \{x_1 = i_1\}, \qquad H_1 \cap \{x_3 = i_3\} = H_3 \cap \{x_1 = i_1\}, \qquad H_2 \cap \{x_3 = i_3\} = H_3 \cap \{x_2 = i_2\}. \tag{20}$$
Because $d + 1 \ge 4$, coordinate $x_4$ appears in all three hyperplanes $H_1, H_2, H_3$. Write $c_j^{(u)}$ for the coefficient of $x_j$ in $H_u$ ($j \neq u$), and set $v^{(u)}(j) := v_2(|\operatorname{bal}_p(c_j^{(u)} (c_4^{(u)})^{-1})|)$. By Lemma 3, for each $u \in \{1, 2, 3\}$ the map $j \mapsto v^{(u)}(j)$ is a bijection from $\{1, \dots, d+1\} \setminus \{u, 4\}$ onto $\{1, \dots, d - 1\}$.

- From $H_1 \cap \{x_2 = i_2\} = H_2 \cap \{x_1 = i_1\}$, we have $c_j^{(1)} (c_4^{(1)})^{-1} = c_j^{(2)} (c_4^{(2)})^{-1}$ for every $j \notin \{1, 2, 4\}$. Removing the same $d - 2$ valuations $\{v^{(1)}(j) : j \notin \{1, 2, 4\}\}$ from $\{1, \dots, d - 1\}$ forces the unique remaining valuations to agree: $v^{(1)}(2) = v^{(2)}(1)$.
- Symmetrically, $H_1 \cap \{x_3 = i_3\} = H_3 \cap \{x_1 = i_1\}$ forces $v^{(1)}(3) = v^{(3)}(1)$.
- From $H_2 \cap \{x_3 = i_3\} = H_3 \cap \{x_2 = i_2\}$, coordinate $1 \notin \{2, 3, 4\}$ lies in the common hyperplane, so $c_1^{(2)} (c_4^{(2)})^{-1} = c_1^{(3)} (c_4^{(3)})^{-1}$ and therefore $v^{(2)}(1) = v^{(3)}(1)$.

Chaining these three equalities yields $v^{(1)}(2) = v^{(2)}(1) = v^{(3)}(1) = v^{(1)}(3)$, contradicting the injectivity of $j \mapsto v^{(1)}(j)$ on $\{2, 3, 5, \dots, d+1\}$.

For even $k = 2k' \ge 2$ we have $p = k' \cdot 2^{d+1} + 1$ and $\alpha(C_p^{\boxtimes (d+1)}) = k' p^d$ [2, 3] (as cited in [5, 6]). If $S$ is a maximum independent set, the $p$ slices along any axis $u$ have sizes summing to $2|S| = k p^d = p \cdot k p^{d-1}$, and each has at most $\alpha(C_p^{\boxtimes d}) = k p^{d-1}$ vertices; so every $d$-dimensional slice on every axis is a maximum independent set of $C_p^{\boxtimes d}$. The proof above breaks at Lemma 3: for even $k$ some $p_t$ is even and the valuations are no longer distinct (compatible triples are listed by Check 3 of `verify/algebra_exact.py` and by S4 of `verify/stress.py`). At $d = 2$ there is no fourth coordinate $x_4$. $\square$

### Theorem 2(2) and 2(3): a counting argument around one slice

Let $S \subseteq C_p^{\boxtimes (d+1)}$ ($d \ge 3$, $k \ge 1$ odd, $p = k \cdot 2^d + 1$) be an independent set with total deficit $\Delta := \Delta(S) = k p^d - 2|S|$. Set $A := \tau_d + 1$ and $B := \tau_{d-1} + 1$. For each axis $u \in \{1, 2, 3\}$, define
$$G_u := \bigl\{i \in \mathbb{Z}_p : \delta_i^{(u)} \le \tau_d\bigr\}, \qquad m_u := |G_u|, \qquad e_u := p - m_u,$$
where $\delta_i^{(u)} := \delta(\widetilde{W}_i^{(u)}(S))$. By (2), $\sum_{i \in \mathbb{Z}_p} \delta_i^{(u)} = \Delta$, and every $i \notin G_u$ has $\delta_i^{(u)} \ge A$, so
$$A e_u \le \Delta \qquad \text{and} \qquad \sum_{i \in G_u} \delta_i^{(u)} \le \Delta - A e_u. \tag{21}$$
Relabel axes $1, 2, 3$ so that $0 \le e_1 \le e_2 \le e_3 \le p$ (keeping axis $4$ untouched).

If $e_3 = p$, then (21) gives $\Delta \ge A p$. Assume now that $e_3 \le p - 1$, so $m_3 = p - e_3 \ge 1$ and $G_3 \neq \emptyset$. Choose $i_3 \in G_3$ minimizing $\delta_3 := \delta_{i_3}^{(3)}$ over $G_3$. Then $\delta_3 \le \tau_d = A - 1$, and by averaging (21) over $G_3$,
$$\delta_3 \le \min\!\left(A - 1,\; \left\lfloor \frac{\Delta - A e_3}{p - e_3} \right\rfloor\right).$$
Inside the $d$-dimensional slice $\widetilde{W}_{i_3}^{(3)}(S)$, (1) gives $\sum_{i_1 \in \mathbb{Z}_p} \delta(\widetilde{W}_{i_1, i_3}^{(1, 3)}(S)) = 2 \delta_3$, so at most $r_3 := \lfloor 2 \delta_3 / B \rfloor$ indices $i_1 \in \mathbb{Z}_p$ satisfy $\delta(\widetilde{W}_{i_1, i_3}^{(1, 3)}(S)) \ge B$; the same upper bound $r_3$ holds along axis $2$. Define the good neighborhoods
$$N_1(i_3) := \bigl\{i_1 \in G_1 : \delta(\widetilde{W}_{i_1, i_3}^{(1, 3)}(S)) \le \tau_{d-1}\bigr\}, \qquad N_2(i_3) := \bigl\{i_2 \in G_2 : \delta(\widetilde{W}_{i_2, i_3}^{(2, 3)}(S)) \le \tau_{d-1}\bigr\}.$$
Since $m_1 = p - e_1 \ge p - e_2 = m_2$, both sets have size at least $\max(0, p - e_2 - r_3)$.

By Theorem 2(1), **no** pair $(i_1, i_2) \in N_1(i_3) \times N_2(i_3)$ can satisfy $\delta(\widetilde{W}_{i_1, i_2}^{(1, 2)}(S)) \le \tau_{d-1}$. Hence every pair in $N_1(i_3) \times N_2(i_3) \subseteq G_1 \times G_2$ has $(d-1)$-slice deficit at least $B$. Summing (1) over all $i_2 \in G_2$ bounds the total number $B_{1, 2}$ of such bad pairs in $G_1 \times G_2$:
$$B \cdot B_{1, 2} \le \sum_{i_2 \in G_2} \sum_{i_1 \in \mathbb{Z}_p} \delta\!\left(\widetilde{W}_{i_1, i_2}^{(1, 2)}(S)\right) = \sum_{i_2 \in G_2} 2 \delta_{i_2}^{(2)} \le 2(\Delta - A e_2) \;\Longrightarrow\; B_{1, 2} \le \left\lfloor \frac{2(\Delta - A e_2)}{B} \right\rfloor.$$
Because $|N_1(i_3) \times N_2(i_3)| \le B_{1, 2}$, we obtain (13), proving Theorem 2(3). Condition (13) is monotone in $\Delta$: if it holds for $\Delta$ with some $(e_2, e_3)$, the same pair works for every larger $\Delta$ (the range of $e_3$ grows, $r_3$ does not decrease and the right-hand side does not decrease). So $\Delta^*(p, d)$ can be found by bisection over odd $\Delta$, which is how the scripts compute it; `verify/stress.py` also finds it by a linear scan for the rows with $A p \le 5000$.

To deduce the closed forms in Theorem 2(2), assume $\Delta < A p$ (otherwise $\Delta \ge A p$, which exceeds both bounds below).

- **Case $d = 3$ ($B = 1$, $p = 8k + 1 \ge 9$).** Here $A = \tau_3 + 1$. By Lemma 2(1), $M \ge p/3$, so $\lfloor (M - 1)/2 \rfloor + 1 = \lceil M/2 \rceil \ge p/6$; for composite $p$, $(p - 1)/4 + 1 > p/4 > p/6$. Also $M \le p - 2\tau(2k) \le p - 4$ implies $A \le (p - 3)/2 < p/2$. Hence $t := A/p \in [1/6, 1/2]$. Note that if $\Delta \ge A p$ then $\Delta \ge p^2/6 > \frac{11}{96} p^2$. Otherwise, since $\Delta < A p$, we have $\frac{\Delta - A e_3}{p - e_3} \le \frac{\Delta}{p}$ (as $(\Delta - A p) e_3 \le 0$), giving $r_3 \le 2\Delta / p$. Set $y := p - r_3 - e_2$.
  - If $y \le 0$: then $e_2 \ge p - r_3 \ge p - 2\Delta/p$, so $\Delta \ge A e_2 \ge A(p - 2\Delta/p)$, whence $\Delta \ge \frac{A p^2}{p + 2A} = p^2 \frac{t}{1 + 2t} \ge p^2 \frac{1/6}{4/3} = \frac{1}{8} p^2 > \frac{11}{96} p^2$.
  - If $y > 0$: then (13) gives $y^2 \le 2(\Delta - A(p - r_3 - y))$, i.e., $\Delta \ge A(p - r_3) - A y + \frac{1}{2} y^2$.
    - *Subcase $A \le p - r_3$:* Completing the square gives $\Delta \ge A(p - r_3) - \frac{1}{2} A^2 \ge A(p - 2\Delta/p) - \frac{1}{2} A^2$, so
      $$\Delta \ge \frac{A p (2p - A)}{2(p + 2A)} = p^2 \cdot \frac{t(2 - t)}{2(1 + 2t)}.$$
      Because $48 t(2 - t) - 11(1 + 2t) = -48 t^2 + 74 t - 11 = (6t - 1)(11 - 8t) \ge 0$ for all $t \in [1/6, 1/2]$, we get $\Delta \ge \frac{11}{96} p^2$.
    - *Subcase $A > p - r_3$:* For $0 < y \le p - r_3 < A$, $(-A y + \frac{1}{2} y^2) - (-A(p - r_3) + \frac{1}{2}(p - r_3)^2) = (p - r_3 - y)(A - \frac{y + p - r_3}{2}) \ge 0$, so the minimum occurs at $y = p - r_3$, giving $2\Delta \ge (p - r_3)^2 \ge (p - 2\Delta/p)^2$ (since $\Delta < A p$ and $A < p/2$, we have $u := 2\Delta/p^2 < 2A/p < 1$, so $p - 2\Delta/p > 0$ and $u \in (0, 1)$). The function $h(u) := (1 - u)^2 - u$ is strictly decreasing on $(0, 1)$ with $h(11/48) = (37/48)^2 - 11/48 = 841/2304 > 0$, so $h(u) \le 0$ forces $u > 11/48$, i.e., $\Delta > \frac{11}{96} p^2$.
  This proves (11).

- **Case $d \ge 4$ ($p = k \cdot 2^d + 1 \ge 17$, $L = L(p; M) \ge 3$).** Here $\delta_3 \le \tau_d$ implies $r_3 = \lfloor 2\delta_3 / B \rfloor \le L$ by (15). Also $B = \tau_{d-1} + 1 \ge \tau_3 + 1 = \lfloor L/2 \rfloor + 1 \ge 2$, and (15) gives $2A = 2\tau_d + 2 \le (L + 1) B + 1$, so
  $$\frac{A}{2B} \le \frac{L + 1}{4} + \frac{1}{4B} \le \frac{L + 1}{4} + \frac{1}{8}.$$
  If $p$ is prime then $L \le (p - 2)/4$, giving $L + \frac{A}{2B} \le \frac{5(p - 2)}{16} + \frac{6}{16} = \frac{5p - 4}{16} < \frac{5}{16} p$; if $p$ is composite then $L \le (p - 1)/8$, giving $L + \frac{A}{2B} \le \frac{5(p - 1)}{32} + \frac{12}{32} = \frac{5p + 7}{32} < \frac{5}{16} p$ (as $7 < 5p$). Hence $p - L - \frac{A}{2B} > \frac{11}{16} p$.
  Now put $y := p - L - e_2$:
  - If $y \le 0$: then $e_2 \ge p - L$, so $\Delta \ge A(p - L) > \frac{11}{16} p A$.
  - If $y > 0$: since $r_3 \le L$, $p - e_2 - r_3 \ge y > 0$, so (13) yields $\frac{B}{2} y^2 \le \Delta - A(p - L - y)$, whence completing the square gives
    $$\Delta \ge A(p - L) - A y + \frac{B}{2} y^2 = A(p - L) + \frac{B}{2}\!\left(y - \frac{A}{B}\right)^2 - \frac{A^2}{2B} \ge A\!\left(p - L - \frac{A}{2B}\right) > \frac{11}{16}\, p\, A.$$
  Combining with Theorem 1(1), $A = \tau_d + 1 \ge (p/18)^{d-2}$, yields (12). $\square$

### Proof of Proposition 3

For the bound (0), note that $\frac{11}{96} p^2 \ge \frac{891}{96} > 9 > 3$ at $d = 3$ ($p \ge 9$), and $\frac{11}{16} p (\tau_d + 1) \ge \frac{11}{16} \cdot 17 \cdot 4 > 46 > 3$ for all $d \ge 4$ ($p \ge 17$, $\tau_d \ge \tau_4 \ge 3$). Hence both (11)–(12) and (14) satisfy $\Delta > 3$ and are smaller than $\frac{k p^d - 3}{2}$. For $k = 1$ they also give $\Delta > p$, so they imply the bound $\frac{p^d - p}{2}$ of [9, Theorem 1] with strict inequality: at $d = 3$ ($p = 9$), (11) gives $\Delta \ge \lceil 891/96 \rceil = 10$, hence $\Delta \ge 11 > 9$ as $\Delta$ is odd; for $d \ge 4$, (12) gives $\Delta \ge \frac{11}{16}\, p\,(\tau_d + 1) \ge \frac{11}{4}\, p > p$.

For Lovász's bound $\lfloor \vartheta(C_p)^{d+1} \rfloor$:

- At $(d, k) = (3, 1)$ ($p = 9$): exact `Fraction` Machin-$\pi$ interval arithmetic (`verify/algebra_exact.py`, Check 5) certifies $\lfloor \vartheta(C_9)^4 \rfloor = 361$, while (11) gives $\Delta \ge 11 \implies \alpha(C_9^{\boxtimes 4}) \le 359 < 361$ and (14) gives $358 < 361$.
- For every $(d, k) \neq (3, 1)$ with $d \ge 3$ and $k \ge 1$ odd, we have $p = k \cdot 2^d + 1 \ge 17$. Write $u := \frac{\pi}{2p}$. Because $\frac{p^{d+1}}{2^{d+1}} = \frac{k p^d}{2} \cdot \frac{p}{p - 1}$, Bernoulli's inequality $(1 - x)^{d+1} \ge 1 - (d+1)x$ (for $x = \tan^2 u \in (0, 1)$) gives
  $$\vartheta(C_p)^{d+1} = \frac{k p^d}{2} \cdot \frac{p}{p - 1}\bigl(1 - \tan^2 u\bigr)^{d+1} \ge \frac{k p^d}{2} \cdot \frac{p}{p - 1}\bigl(1 - (d+1)\tan^2 u\bigr).$$
  For $p \ge 17$, $0 < u \le \frac{\pi}{34}$, so $\sin u < u$ and $\cos u > 1 - u^2/2$ yield $\tan u < \frac{u}{1 - u^2/2}$, and exact `Fraction` arithmetic verifies $\left(\frac{\pi/(34)}{1 - (\pi/34)^2/2}\right)^2 < \frac{3}{17^2}$; since $p \tan(\pi/(2p))$ decreases with $p$, we have $\tan^2 u < \frac{3}{p^2}$ for all $p \ge 17$. Thus
  $$p(d + 1)\tan^2 u < \frac{3(d + 1)}{p}.$$
  At $d = 3, k \ge 3$ ($p \ge 25$), $3(d+1) = 12 < 25 \le p$; for all $d \ge 4, k \ge 1$ ($p \ge 2^d + 1$), $3(d+1) < 2^d + 1 \le p$ by induction from $15 < 17$ (each step $d \to d+1$ increases the right-hand side by $2^d \ge 16 > 3$). Therefore $p(d+1)\tan^2 u < 1$, which implies $\frac{p}{p-1}(1 - (d+1)\tan^2 u) > 1$ and hence
  $$\vartheta(C_p)^{d+1} > \frac{k p^d}{2} > \frac{k p^d - 3}{2} > \text{Theorem 2 bound}.$$

Finally, for $m > d + 1$, if $a < b$ are positive integers then $\lfloor p a / 2 \rfloor \le \lfloor p(b - 1)/2 \rfloor \le \lfloor p b / 2 \rfloor - \lfloor p/2 \rfloor < \lfloor p b / 2 \rfloor$ because $p \ge 9$, so the strict improvement over the iterated bound (0) is preserved at every subsequent power $m \ge d + 1$. $\square$


# 4. Verification

The theorems are proved in Section 3 on paper. The code in the archive checks finite instances of the lemmas, random instances of Theorem 1, and every number in the tables; it does not check the general proofs.

**Commands** (from the unpacked archive; Python 3 standard library only; do not pass `-O`, which the scripts refuse):

    cd verify
    bash reproduce.sh                # static scan + algebra_exact.py
    python3 cleanroom_check.py       # separately written recomputation
    python3 stress.py                # stress tests and mutations

Expected last lines: `ALL 6 VERIFICATION CHECKS PASSED (0 FLOATS, 0 FAILURES).`, then `Clean-room audit completed in ... s.`, then `stress.py: all assertions held (7 mutations caught) in ...s`. Each printed "PASS"/"[OK]" line follows `assert` statements that can fail; a failed assertion stops the script with a non-zero exit code. Runtimes on an Apple M5 Max with Python 3.15.3 (one thread), from a fresh unpacking of the archive: about 6 s, 2 s and 6 s (logs in `logs/`).

**What `verify/algebra_exact.py` checks** (integers and `fractions.Fraction` only; `reproduce.sh` first confirms by a syntax-tree scan that the file contains no floating-point literals, no `float`/trigonometric names and only standard-library imports):

1. Lemma 1 for all ordered pairs of even divisors with $M \in \{4, 8, \dots, 400\}$ ($3{,}029$ pairs).
2. Lemma 2: the identity $\min_{\mu \ne 0, \nu} \#\{z : \mu z + \nu \notin E(p)\} = M_{\mathrm{exact}}(p) \ge M_{\mathrm{lb}}(p) \ge p/3$ by exhaustive search for all $49$ moduli $p = 4\ell + 1 \in [9, 201]$.
3. Lemma 3 and Theorem 2(1) on all hole hyperplanes of maximum independent sets (all cyclic factorizations, coordinate permutations and sign changes) for $(d,k) \in \{(3,1),(3,3),(3,5),(3,9),(3,15),(4,1),(4,3),(5,1)\}$; and, for even $k$, explicit maximum independent sets in $C_{17}^{\boxtimes 4}$ ($4{,}913$ vertices) and $C_{33}^{\boxtimes 4}$ ($71{,}874$ vertices) with maximum slices on all four axes.
4. The remark after Theorem 1: minimum degree $3$ from outside a maximum set in $C_9^{\boxtimes 3}$, and an independent set $A \subset C_{25}^{\boxtimes 3}$ with $|A| = |T| - 6$ and $|A \setminus T| = 6$ whose full $2$-dimensional slices ($23$, $19$, $14$ on the three axes) all have the hole lines of $H(T)$.
5. The closed forms (11)–(12) against the exact minimum (13) for $60$ pairs ($d = 3, \dots, 8$; odd $k \le 19$), the fast evaluation of (13) against brute force for $p \le 150$, all rows of Tables 2 and 3, the Lovász integer parts from rational enclosures of $\pi$, and the inequality $\tan^2(\pi/34) < 3/17^2$ used in Proposition 3.
6. Four non-vacuity checks: Lemma 1 fails for a modulus $p \ne 2M + 1$; the miss count of Lemma 2 cannot be raised by $1$ at $p = 9$; three-axis compatibility occurs for even $k$ ($48$ compatible triples at $d = 3$, $k = 2$); the independence checker detects an inserted conflict.

**The script `cleanroom_check.py`** was written separately and shares no code with `algebra_exact.py`. It checks Lemma 1 for all even $M \le 500$ (including $M \equiv 2 \pmod 4$), Lemma 2 and the closure of $E(p)$ under negation and inversion for the $63$ moduli $p = 4\ell + 1 \in [9, 257]$ (exhaustive search for $p \le 161$), the constant term in the proof of Corollary 1 on $C_9^{\boxtimes 3}$ (with the base-vertex shift $v'_j = -v_j - 1$), an instance of Theorem 1 with $\delta = 5 = \tau_3(17)$ in $C_{17}^{\boxtimes 3}$, Lemma 3 for seven odd $(d,k)$ including the composite $p = 57$, and every row of Tables 2 and 3, recomputing (13) by brute force over $(e_2, e_3)$ for all rows and the Lovász integer parts with $50$-digit decimal interval arithmetic. It reads Tables 2 and 3 from `data/benchmark_tables.md` and checks that the headline values appear in the paper source. Its last section has five asserted non-vacuity checks. One of them compares a constant with a floating-point value of $\tan(\pi/34)$, as a sanity check only; a sixth item, the case $d = 2$ (where no fourth coordinate exists), is a comment without an assertion.

**What `verify/stress.py` checks.** It was written separately from both scripts above and shares no code with them. (S1) It recomputes $M_{\mathrm{exact}}(p)$ by brute force over all $(\mu, \nu)$, the thresholds $\tau_m$, and $\Delta^*(p,d)$ by a direct scan over $(e_2, e_3)$, for all $17$ rows of Table 2: by a full linear scan over odd $\Delta$ where $A p \le 5000$, and otherwise by bisection with the predecessor $\Delta^* - 2$ and $50$ random smaller odd values checked to be excluded. (S2) Each bound lies between the product lower bound and (0); (9), (15) and "closed form $\le \Delta^*$" hold on $24$ pairs with $p \le 200$. (S3) Theorem 1 on random independent sets: starting from maximum independent sets of $C_{17}^{\boxtimes 3}$ and $C_{25}^{\boxtimes 3}$ built as in the proof of [5, Lemma 1], and of $C_{17}^{\boxtimes 4}$, random swaps give independent sets with deficit at most $\tau$ (most of them not contained in the maximum set), and on every full slice the holes lie on one hyperplane whose pairwise ratios are in $E(p)$. (S4) Theorem 2(1): for seven odd $(d,k)$ there is no linearly compatible triple of slice hyperplanes; for three even $(d,k)$ there are. (S5) 7 mutations are caught: a changed table value; removing the hypothesis "$k$ odd" (for $(d,k) = (3,2)$ condition (13) would exclude $\Delta = 0$, but the explicit independent set $\{x : x_1 + 2x_2 + 4x_3 + 8x_4 \equiv 0\}$ of $C_{17}^{\boxtimes 4}$ has $\Delta = 0$); a corrupted hyperplane; the strict inequality in Lemma 2(2) (it is sharp for all $17$ moduli); and the three even-$k$ cases of S4.

# 5. Scope and limits

- **Proved on paper only.** Theorems 1–2 and Proposition 3 are proved in Section 3. They have not been formalised, and the scripts check finite instances only. An earlier version of the proofs was read by an AI reviewer, whose four corrections (the constant term in Corollary 1, the inequality $(p-1)/4 > p/9$ in Theorem 1(1), the closure of $E(p)$ under negation and inversion, and the domain of $h(u)$ in Theorem 2(2)) are included; the present text was read by an AI referee; the proofs have not been reviewed by human specialists.
- **Range.** The bounds apply to the power $d + 1$ of $C_{k 2^d + 1}$ with $k$ odd and $d \ge 3$, and to higher powers by the fractional bound (Proposition 3(2)). They say nothing about the case $D = 3$ ($p = 8n + 5$), which is treated in [6], or about other cycle lengths. For even $k$ the method fails (Theorem 2(1), Check 3 and S4).
- **Size of the gain.** The gain over (0) is of order $p^{d-1}$ for fixed $d$, with constant $\frac{11}{32 \cdot 18^{d-2}}$ in the closed form; the exact form (14) gives the larger values in Table 2. The gap between $\frac{kp^d}{2}$ and the product lower bound is $\frac{kp^{d-1}}{2}$, and we do not know where $\alpha(C_p^{\boxtimes (d+1)})$ lies in this gap for any $p$ in the family.
- **Shannon capacity.** For powers $m > d + 1$ the bound is iterated by the fractional bound; it does not improve the Lovász bound $\Theta(C_p) \le \vartheta(C_p)$ on the Shannon capacity.
- **$C_9^{\boxtimes 4}$.** The bound $358$ is weaker than the computer-assisted $352$ of [9] and than $350$, reported from unpublished work in [5, 6].
- **Unread sources.** [1]–[4] were not read; apart from the standard formula $\vartheta(C_p) = \frac{p\cos(\pi/p)}{1+\cos(\pi/p)}$ for odd $p$, their content is cited as stated in [5] and [6], which were read in full, and, for the scope of [2], as described in [9].

# 6. AI disclosure

Text and code were produced with substantial help from AI systems; the author directed the work.

# References

[1] C. E. Shannon, The zero error capacity of a noisy channel, *IRE Trans. Inform. Theory* IT-2(3) (1956), 8–19. doi:10.1109/TIT.1956.1056798. (As cited in [5, 6]; not read.)

[2] L. D. Baumert, R. J. McEliece, E. Rodemich, H. C. Rumsey Jr., R. Stanley, H. Taylor, A combinatorial packing problem, in *Computers in Algebra and Number Theory*, SIAM–AMS Proc. IV, Amer. Math. Soc., 1971, 97–108. (As cited in [5, 6, 9]; not read.)

[3] R. S. Hales, Numerical invariants and the strong product of graphs, *J. Combin. Theory Ser. B* 15 (1973), 146–155. doi:10.1016/0095-8956(73)90014-2. (As cited in [5, 6]; not read.)

[4] L. Lovász, On the Shannon capacity of a graph, *IEEE Trans. Inform. Theory* 25(1) (1979), 1–7. doi:10.1109/TIT.1979.1055985. (Not read; the bound as cited in [5, 6], and the standard formula for $\vartheta(C_p)$, $p$ odd.)

[5] T. Bohman, R. Holzman, V. Natarajan, Maximum independent sets in certain powers of odd cycles, *Electron. J. Combin.* 16(1) (2009), #N26. doi:10.37236/264.

[6] T. Bohman, R. Holzman, V. Natarajan, On the independence numbers of the cubes of odd cycles, *Electron. J. Combin.* 20(3) (2013), #P10. doi:10.37236/2598.

[7] S. Polak, A. Schrijver, New lower bound on the Shannon capacity of $C_7$ from circular graphs, *Inform. Process. Lett.* 143 (2019), 37–40. doi:10.1016/j.ipl.2018.11.006. arXiv:1808.07438v2.

[8] M. Jurkiewicz, M. Kubale, K. Ocetkiewicz, On the independence number of some strong products of cycle-powers, *Found. Comput. Decis. Sci.* 40(2) (2015), 133–141. doi:10.1515/fcds-2015-0009.

[9] A. R. Pullagurla, Zero-error codes for odd-cycle channels: smaller upper bounds for cycles of length $2^d+1$ and for powers of the nine-cycle, Zenodo preprint (2026), doi:10.5281/zenodo.25557889. (Companion record, published together with this one.)
