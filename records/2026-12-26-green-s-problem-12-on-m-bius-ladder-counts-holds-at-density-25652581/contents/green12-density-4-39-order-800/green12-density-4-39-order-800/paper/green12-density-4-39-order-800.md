---
title: "Green's Problem 12 on Möbius-ladder counts holds at density at least $4/39$ and in all abelian groups of order $\\le 800$ (computer-assisted)"
title-meta: "Green's Problem 12 on Möbius-ladder counts holds at density at least 4/39 and in all abelian groups of order ≤ 800 (computer-assisted)"
subtitle: "For every finite abelian group $G$ and $A \\subseteq G$ with $39|A| \\ge 4|G|$, and for every $A$ when $|G| \\le 800$, the number $L$ of Möbius-ladder configurations satisfies $|A|^{15} \\le |G|^5 L$"
author: "Aditya Reddy Pullagurla (decomposition.ai)"
date: "26 December 2026 · Preprint, not peer reviewed · DOI: assigned by Zenodo on publication"
geometry: margin=0.85in
fontsize: 10pt
colorlinks: true
linkcolor: blue
urlcolor: blue
header-includes:
  - \usepackage{amsmath,amssymb,booktabs,graphicx,xurl,etoolbox,microtype}
  - \setlength{\emergencystretch}{4em}
  - \sloppy
  - \hbadness=10000
  - \AtBeginEnvironment{longtable}{\scriptsize\setlength{\tabcolsep}{3pt}\renewcommand{\arraystretch}{1.15}}
  - \renewcommand{\setminus}{\mathbin{\backslash}}
  - \allowdisplaybreaks
---

## Abstract

Let $G$ be a finite abelian group of order $N$, let $A \subseteq G$ have $m$ elements, and let $L$ count the pairs $(x, y) \in G^5 \times G^5$ with $x_i + y_{i+d} \in A$ for all $i \in \mathbb{Z}/5$ and $d \in \{0, 1, 2\}$. Problem 12 of Green's list of open problems asks whether $m^{15} \le N^5 L$ always. We prove two results. (i) For every finite abelian group $G$ and every $f : G \to [0, 39/4]$ of mean one, the normalized Möbius-ladder density satisfies $t(f) \ge 1$ (Theorem 1); hence $m^{15} \le N^5 L$ whenever $39m \ge 4N$, that is, at every density at least $4/39 \approx 0.102564$ (Corollary 2). The strongest universal density threshold we found earlier is $2/19 \approx 0.105263$, a Lean theorem of G. H. Liu. (ii) For every simple bipartite graph with two parts of size $N \le 800$ in which every vertex has degree $m$, with $1 \le m$ and $39m < 4N$, the same count inequality holds (Theorem 3). Together with (i) and the empty set this gives $m^{15} \le N^5 L$ for every subset of every abelian group of order at most $800$ (Corollary 4), with no further assumption. The largest order covered before was $788$, in the author's earlier record (doi:10.5281/zenodo.25425806), whose conclusion for all densities assumed Liu's $2/19$ theorem.

The proof of (i) follows Liu's method for $2/19$ (rung operator and rectangle positivity of Peng and Wu, a quadratic test adapted from C. Davis's project, Liu's four-step fold, positive spectral tests and two-sided shift). New here are a tilted zero-mode trial vector, a third-moment term in the shifted test, a symmetrized bound on the four-frequency correlation, an exact expansion of the fifth trace in each momentum block, and a rational parametrization that removes all square roots; the remaining inequalities are finite polynomial positivity statements, certified by an exact rational certificate (14 intervals, 460 + 14 three-variable Bernstein boxes) and accepted by three independent exact programs (Python, C++ with GMP, and a separately written Python program). The proof of (ii) specializes the earlier order-$788$ method to shift zero, adds an integer bound on codegrees valid for every regular bipartite graph, and needs only three fixed parameter rows; two independent exact programs (integer Bernstein, rational Sturm) prove the resulting 6361 polynomial inequalities. The proofs are on paper, checked by AI referees, not peer reviewed.

## 1. Introduction

Let $G$ be a finite abelian group with $N = |G|$, and let $A \subseteq G$ with $m = |A|$. Put
$$L = L(A) = \#\{(x, y) \in G^5 \times G^5 :\ x_i + y_{i+d} \in A \text{ for all } i \in \mathbb{Z}/5,\ d \in \{0, 1, 2\}\}.$$
Green [Gre, Problem 12, p. 9] asks whether there are at least $\alpha^{15} N^{10}$ such tuples, $\alpha = m/N$; that is, whether
$$m^{15} \le N^5 L. \tag{1.1}$$
He comments that this is closely related to the Cayley-graph case of the simplest unknown instance of Sidorenko's conjecture, that of the Möbius ladder $K_{5,5} \setminus C_{10}$. (Sidorenko's conjecture [Sid93] is cited as in [PW, §1]; we have not read the original.) The graph $x \sim y \iff x + y \in A$ on two copies of $G$ is bipartite, and every vertex has degree $m$. For any such graph $H$ write $L(H)$ for the same count with $x_i \sim y_{i+d}$ in place of $x_i + y_{i+d} \in A$.

### 1.1 Results

**Theorem 1 (Density theorem, weighted form).** *Let $G$ be a finite abelian group and let $f : G \to [0, 39/4]$ satisfy $\mathbb{E}_{s \in G} f(s) = 1$. Then*
$$t(f) := \mathbb{E}_{a, b \in G^5} \prod_{i \in \mathbb{Z}/5} \prod_{d \in \{-1, 0, 1\}} f(a_i + b_{i+d}) \ \ge\ 1.$$

**Corollary 2 (Density at least $4/39$).** *Let $G$ be a finite abelian group of order $N$ and $A \subseteq G$ with $m = |A|$ and $39m \ge 4N$. Then $m^{15} \le N^5 L(A)$.*

*Proof of Corollary 2.* Since $N \ge 1$, $m \ge 1$. Put $f = (N/m)\mathbf{1}_A$. Then $0 \le f \le N/m \le 39/4$ and $\mathbb{E} f = 1$. Reindexing $b_i = y_{i+1}$ (a bijection of $G^5$) turns the offsets $d \in \{-1, 0, 1\}$ into $\{0, 1, 2\}$, so $t(f) = N^{-10}(N/m)^{15} L = N^5 L / m^{15}$. Theorem 1 gives $t(f) \ge 1$. $\square$

**Theorem 3 (Sparse regular graphs up to $N = 800$).** *Let $H$ be a simple bipartite graph with parts of size $N$ in which every vertex has degree $m$, where $1 \le m$, $N \le 800$ and $39m < 4N$. Then $m^{15} \le N^5 L(H)$. If moreover $m^5 > N^3$, then $N^5 L(H)/m^{15} > 1081/1080$.*

**Corollary 4 (All subsets in groups of order at most $800$).** *Let $G$ be a finite abelian group of order $N \le 800$ and $A \subseteq G$. Then $m^{15} \le N^5 L(A)$.*

*Proof of Corollary 4.* If $A = \emptyset$ both sides vanish. If $39m \ge 4N$, apply Corollary 2. Otherwise apply Theorem 3 to the graph $a \sim b \iff a + b \in A$ on two copies of $G$; it is simple, every vertex has degree $m$, and $L(H) = L(A)$. $\square$

Corollary 4 rests only on Theorem 1 and Theorem 3, both proved here; it uses no theorem of another work as an assumption. Theorem 1 is needed for the pairs with $4/39 \le m/N < 2/19$: at the orders $789 \le N \le 800$ the parameter rows of Theorem 3 do not cover $14$ such pairs (Section 3.1), so the earlier threshold $2/19$ would not suffice for Corollary 4 with this sparse method. The first pair beyond the earlier record is $(N, m) = (789, 83)$: there $19m = 1577 < 1578 = 2N$, so the earlier record did not reach it, while $39m = 3237 \ge 3156 = 4N$, so Corollary 2 covers it.

![The pairs $(N, m) = (|G|, |A|)$. Panel (a): above the solid line $m = 4N/39$ Theorem 1 applies (Corollary 2); the dashed line $m = 2N/19$ is the earlier threshold of Liu; below the dotted curve $m = N^{3/5}$ the star count (Lemma 16) applies; the grey band holds the 6361 integer pairs with $N \le 800$, $39m < 4N$, $m^5 > N^3$ proved by Proposition 17. Panel (b): every integer pair of the corner $776 \le N \le 804$, $76 \le m \le 86$, marked by the case that covers it: circles, the three-row test of Theorem 3; filled triangles, the pairs with $4/39 \le m/N < 2/19$, covered by Theorem 1 only; grey squares, $m/N \ge 2/19$; crosses, sparse pairs with $N > 800$, not covered here; the diamond marks $(801, 80)$, where the three rows fail. Exact: drawn by `paper/figures/make_fig1.py` from the integer definitions of the ranges.](figures/fig1_pairs.pdf){width=100%}

Figure 1 shows the ranges, Table 1 places the results among the known ones, Table 2 lists the certificate of Theorem 1, Table 3 the parameters of Theorem 3, and Table 4 (Section 4) is the map of the proof.

| Source | Setting | Range proved |
|:---|:---|:---|
| Green [Gre, Problem 12] | abelian groups | question stated |
| Yu [Yu1], [Yu2] (titles) | abelian groups | density $\ge 10/17$; density $\ge 9/20$ or a Fourier condition |
| Peng–Wu [PW, Thm. 4.4] | mean-one biregular kernels | $W \le 13/5$; for biregular simple graphs density $\ge 5/13$ |
| Peng–Wu [PW, Thm. 5.1] | uniform biregular simple graphs | density $p \le (n_X n_Y)^{-1/4}$; square regular $C_4$-free graphs |
| C. Davis's project [Dav, `QUARTER.md`] | biregular kernels | $W \le 4$, density $\ge 1/4$ |
| Liu [Liu, README], Lean | abelian groups | density $\ge 2/19$ (after $1/7$, $10/77$, $1/8$, $16/129$, $4/33$, $3/25$, $5/43$, $4/35$, $1/9$); every $A$ when $N \le 640$ |
| Pullagurla [Pul, Thms. 1, 2, Cor. 3] | abelian groups; regular bipartite graphs | $19m < 2N$ and $N \le 788$; regular graphs $N \le 779$; every $A$ for $N \le 788$ assuming Liu's $2/19$ theorem |
| **Theorem 1, Corollary 2** | **abelian groups, $f \le 39/4$** | **density $\ge 4/39$** |
| **Theorem 3** | **regular bipartite graphs, parts of size $N$** | **$39m < 4N$, $N \le 800$** |
| **Corollary 4** | **abelian groups** | **every $A$, $N \le 800$** |

: Results on (1.1) and on the Möbius-ladder inequality for regular hosts. Statements were read at the versions cited in the references; none of the earlier items is peer reviewed. For Yu we give what the record titles state. "Biregular" means every vertex in each part has the same degree.

### 1.2 Where the proof comes from

*Sources for Theorem 1.* The method is Liu's proof of the threshold $2/19$, written out in the note `research/green-2of19.md` of [Liu] at commit `44746c0` (the *$2/19$ note*); that note says the rung and rectangle methods have antecedents in Peng and Wu [PW] and that its quadratic test adapts the quarter-density argument of C. Davis's project [Dav, `QUARTER.md`]. From the $2/19$ note we take: the rung operator and the local bounds (2) of its §1 (our Lemma 2), the four-step fold $\operatorname{tr} T^4 \le \operatorname{tr} DT^3$ (§1), the shifted test operator $J = T^2 - DT/6 + rT$, its trace identity and the shifted tests with a variance term (§2; our Lemma 3 without its third-moment term), the positive spectral tests $\sum_k \langle v_k, T v_k\rangle_+^5 \le t + \operatorname{tr} M^5$ and the trial vectors $v_h$ with the identity $(1+u_h)q_h = u_h(1+u_h)^2 + P_h + R_h$ and the variance identity (5) (§3; our Lemma 4 and Lemma 6(1)), the Young-type bound with $s$ proportional to $u_h$ (§3; our Mode U), the bound $2E_h^2 + 4E_hP_h \le r_hP_h$ (§4; our Lemma 8(1)), and the estimate of the second diagonal block with its two-sided shift at $(d, \eta) = (11/15, 3/4)$ (§5; our Lemma 9, here with general parameters). Rectangle positivity is [PW, Thm. 3.1]. What is new here: the tilted zero-mode trial vector and its orthogonality to every $v_h$ (Lemma 5); the third-moment term in the shifted test (Lemma 3(2)); the symmetrized bound on $|R_h|$ (Lemma 6(2)) and Mode C (Lemma 6(4)), which takes the tangent to $q \mapsto q_+^5$ at $\eta_0u_h$ in place of the tangent at $u_h(1 + u_h)$ used for every momentum in Liu's $4/35$ note (`research/green-4of35.md`, §4); the exact expansion of $\operatorname{tr}(M^{(h)})^5$ in each momentum block (Lemma 7), which replaces the Schatten–Hölder bound (7) of the $2/19$ note; the rational parametrization of Lemma 8(2), (3); and the certificate. Apart from the tangent behind Mode C, we did not find these steps in Liu's notes that we read (the README and the research notes at commit `44746c0`).

*Sources for Theorem 3.* The trace bound (3.1) and the local four-cycle bound (3.2) specialize the operator chain of the order-$788$ record [Pul, §§2–3] to shift $r = 0$; the bound (3.2) is [Pul, Lemma 10(ii)], with the added observation that $F > 0$ for every $m \ge 3$. The integer bound (3.3) on the mean rung degree holds for every simple regular bipartite graph; [Pul, Lemma 11(ii)] proved the analogous integer bound for Cayley graphs through additive energy. In place of the per-pair interval certificates of [Pul], three fixed parameter rows suffice.

### 1.3 Prior work

We searched arXiv, OpenAlex (including works citing [PW]), TheoremSearch, zbMATH Open, Zenodo, DataCite (Figshare and others), the Palomar registry, Hexagon, GitHub repositories, code, issues and pull requests (including `google-deepmind/formal-conjectures`, `lefttosolve2/open-math-agents` and `1337isnot1337/solved-conjectures`) on 2026-12-26, for the problem's label and for the object in words ("Mobius ladder density 4/39 abelian group", "Mobius ladder Sidorenko abelian group order 800", "$K_{5,5}$ minus $C_{10}$ Sidorenko Cayley sum graph"); 423 hits, no channel error. We also read the README and research notes of [Liu] at commit `44746c0` (its latest commit on that date). The summary is `PRIOR_WORK_SWEEP_2026-12-26.md` in the archive. We found no earlier proof of (1.1) for all finite abelian groups at a density threshold below $2/19$, and none for every subset of every abelian group of some order larger than $788$. This is not a claim of priority.

## 2. The density theorem

Throughout this section fix a finite abelian group $G$ of order $N$, the ceiling $C_* = 39/4$, $K := C_* - 1 = 35/4$, and $f : G \to [0, C_*]$ with $\mathbb{E}_{s \in G} f(s) = 1$. Let $\widehat{G}$ be the dual group, $\chi_j$ its characters ($\chi_0 = 1$), and
$$\widehat{f}(j) := \mathbb{E}_{s}\, f(s)\overline{\chi_j(s)} = s_j\alpha_j, \qquad s_j \ge 0,\ |\alpha_j| = 1,$$
with $\alpha_j = 1$ when $s_j = 0$. Put $F_0 := 0$, $F_j := \widehat{f}(j)$ and $u_0 := 0$, $u_j := s_j$ for $j \ne 0$. Since $f$ is real, $F_{-j} = \overline{F_j}$ and $u_{-j} = u_j$. Frequency sums are unnormalized sums over $\widehat{G}$. Define
$$x := \sum_j u_j^4,\quad w := \sum_j u_j^6,\quad P_h := \sum_j u_j^2u_{h-j}^2,\quad r_h := x - u_h^4 - P_h,\quad e := \sum_j u_j^4(x - P_j).$$

### 2.1 Operator setup, fold and shifted tests

**Lemma 1 (Rung operator).** *Put $W(a, b) := f(a + b)$, $\pi(a, b) := W(a, b)/N^2$ on $G^2$ and $\mathcal{S} := \operatorname{supp}\pi$. Let $T$ act on $L^2(\mathcal{S}, \pi)$ by $(Tg)(a, b) = \sum_{(c,d) \in \mathcal{S}} \pi(c, d)W(a, d)W(c, b)g(c, d)$. Put $h := T\mathbf{1}$, $D := \operatorname{diag}(h)$, $m_k := \mathbb{E}_\pi h^k$, $V := m_2 - m_1^2$ and $M_3 := \mathbb{E}_\pi h(h - m_1)^2$. Then: (1) $t(f) = \operatorname{tr}T^5$. (2) $h(a, b) = 1 + y(a + b)$ with $y(s) := \sum_{j \ne 0} u_j^2F_j\chi_j(s)$. (3) $m_1 = 1 + x$, $\sum_{j \ne 0} u_j^2 \le K$, $u_h \le x^{1/4}$, and $r_h \ge 0$ for all $h$; hence $0 \le P_h \le x - u_h^4$ and $0 \le e \le x^2$. (4) If $x = 0$ then $f \equiv 1$ and $t(f) = 1$.*

*Proof.* (1) Since $W = 0$ off $\mathcal{S}$, summing over $\mathcal{S}^5$ equals summing over $(G^2)^5$:
$$\operatorname{tr}T^5 = \sum_{i_0, \dots, i_4 \in G^2}\prod_{k \in \mathbb{Z}/5}\frac{W(a_k, b_k)}{N^2}W(a_k, b_{k+1})W(a_{k+1}, b_k) = \mathbb{E}_{a, b \in G^5}\prod_k f(a_k + b_k)f(a_k + b_{k+1})f(a_{k+1} + b_k),$$
and $f(a_{k+1} + b_k)$ becomes $f(a_k + b_{k-1})$ after shifting $k$. (2) With $s = a + b$ and the substitution $x_1 = c + d$, $x_2 = a + d$, $h(a, b) = \mathbb{E}_{c,d}W(c, d)W(a, d)W(c, b) = \mathbb{E}_{x_1, x_2}f(x_1)f(x_2)f(s + x_1 - x_2)$, whose Fourier transform in $s$ is $\widehat{f}(j)\overline{\widehat{f}(j)}\widehat{f}(j) = |\widehat{f}(j)|^2\widehat{f}(j)$; since $\widehat{f}(0) = 1$, inversion gives the claim. (3) By Parseval, $m_1 = \mathbb{E}_s f(s)h(s) = \sum_j |\widehat{f}(j)|^4 = 1 + x$. From $f^2 \le C_* f$, $1 + \sum_{j \ne 0} u_j^2 = \mathbb{E} f^2 \le C_*$. Trivially $u_h^4 \le x$. $r_0 = 0$, and for $h \ne 0$, using $u_0 = 0$, $2(x - P_h) = \sum_j(u_j^2 - u_{j-h}^2)^2 \ge (u_0^2 - u_{-h}^2)^2 + (u_h^2 - u_0^2)^2 = 2u_h^4$. (4) If $x = 0$ all $u_j$ vanish, so $f \equiv \widehat{f}(0) = 1$. $\square$

**Lemma 2 (Fold and local bounds; Liu).** *Write $T^k(i, i)$ for the diagonal kernel of $T^k$ relative to $\pi$. Then (1) $\operatorname{tr}T^4 \le \operatorname{tr}DT^3$, and (2) for every $i \in \mathcal{S}$, $T^2(i, i) \le C_*^2h(i)$ and $h(i)^4 \le T^3(i, i) \le C_*^2h(i)^2$.*

*Proof.* (1) This is the four-step fold of [Liu, $2/19$ note, §1], valid for any $W \ge 0$; the bounds (2) are also in that section, stated there for $C_* = 19/2$, and their proof uses only $0 \le W \le C_*$. Put $H(a, c, b) := \mathbb{E}_yW(a, y)W(c, y)W(b, y)$, $B_b(y, z) := W(b, y)W(b, z)\mathbb{E}_dW(d, y)W(d, z)$ and $U_b(y, z) := \mathbb{E}_{a,c}W(a, y)W(c, z)H(a, c, b)^2$. Expanding over the cube graph, $\operatorname{tr}T^4 = \mathbb{E}_{a,c,b,d}H(a, c, b)H(a, c, d)H(b, d, a)H(b, d, c)$. By $2H(a,c,b)H(a,c,d) \le H(a,c,b)^2 + H(a,c,d)^2$ and the swap $b \leftrightarrow d$, $\operatorname{tr}T^4 \le \mathbb{E}_{b,y,z}B_b(y, z)U_b(y, z)$. Expanding $H(a, c, b)^2$ over two columns $l, k$ writes $U_b$ as a nonnegative mixture, with weights $W(b, l)W(b, k)$, of the rank-one kernels $\Phi_{lk}(y)\Phi_{lk}(z)$, $\Phi_{lk}(y) = \mathbb{E}_aW(a, y)W(a, l)W(a, k)$; so $U_b \succeq 0$ and $2U_b(y, z) \le U_b(y, y) + U_b(z, z)$. As $B_b$ is symmetric and nonnegative, $\operatorname{tr}T^4 \le \mathbb{E}_{b,y,z}B_b(y, z)U_b(y, y)$. Finally $\mathbb{E}_zB_b(y, z) = W(b, y)h(b, y)$ and $U_b(y, y) = T^3((b, y), (b, y))$, which gives $\operatorname{tr}DT^3$.

(2) Fix $i = (a, b)$. Since $0 \le W \le C_*$, $T^2(i, i) = \mathbb{E}_{c,d}W(c, d)W(a, d)^2W(c, b)^2 \le C_*^2h(i)$. Expanding $T^3(i, i) = \mathbb{E}_{c,d,e,g}W(a,d)W(c,b)W(c,d)\,W(c,g)W(e,d)\,W(e,g)W(a,g)W(e,b)$ and bounding $W(c, g)W(e, d) \le C_*^2$ gives $T^3(i, i) \le C_*^2h(i)^2$. For the lower bound, $\nu_b(c) := W(c, b)/N$ and $\nu_a(d) := W(a, d)/N$ are probability measures; $h(i)$ is the mean of $W(c, d)$ under $\nu_b \otimes \nu_a$ and $T^3(i, i) = \mathbb{E}_{d,g \sim \nu_a}(\mathbb{E}_{c \sim \nu_b}W(c,d)W(c,g))^2$. Two applications of Cauchy–Schwarz give $T^3(i, i) \ge h(i)^4$. $\square$

**Lemma 3 (Rectangle positivity and shifted tests).** *Put $S := T + D/3$.*

1. *(Peng–Wu [PW, Thm. 3.1].) $S \succeq 0$.*
2. *Let $r \ge 0$, $b \ge 0$, $a \in \mathbb{R}$, $\theta_V \ge 0$, $\theta_{M_3} \ge 0$, $m, n \in \mathbb{R}$ and $0 \le x_L \le x_R$. Put $R_r(h) := h^2/12 - 7rh/3 - r^2$ and*
$$B(h; x) := \Bigl(\tfrac{64ab}{9} + \tfrac{8br}{3} + \theta_V\Bigr)h^2 - \tfrac{4b}{3}h^3 - \tfrac{C_*^2h^2(h - 6r)^2}{108} - \Bigl(\tfrac{32ba^2}{9} + \tfrac{4b^2}{3} + n + 2\theta_V\Bigr)h + (n + \theta_V - m) - \theta_{M_3}h(h - 1 - x)^2.$$
*Suppose that for each $x_\bullet \in \{x_L, x_R\}$ (only $x_L$ if $\theta_{M_3} = 0$ or $x_L = x_R$) both $P_{\mathrm{lo}}(h; x_\bullet) := B(h; x_\bullet) + R_r(h)h^4$ and $P_{\mathrm{hi}}(h; x_\bullet) := B(h; x_\bullet) + R_r(h)C_*^2h^2$ are nonnegative for all $h \ge 0$. Then for every $f$ as above with $x \in [x_L, x_R]$ (any $x \ge 0$ if $\theta_{M_3} = 0$)*
$$t(f) + \theta_VV - \theta_{M_3}M_3 \ \ge\ m + nx - \theta_Vx^2. \tag{2.1}$$

*Proof.* (1) For real $v$ on $\mathcal{S}$, extended by zero, let $d\rho(a, b, c, d) := W(a, b)W(a, d)W(c, b)W(c, d)\,d\mu^4$ and $M := \int v(a,b)^2d\rho$, $O := \int v(a,b)v(c,d)d\rho$, $R := \int v(a,b)v(a,d)d\rho$, $R' := \int v(a,b)v(c,b)d\rho$. By the symmetries of the rectangle $M = \langle v, Dv\rangle$ and $O = \langle v, Tv\rangle$, and $0 \le \int(v(a,b) - v(a,d) - v(c,b) + v(c,d))^2d\rho = 4(M + O - R - R')$. With $X(a, c) := \mathbb{E}_bW(a, b)W(c, b)v(a, b)$, $R = \mathbb{E}_{a,c}X(a,c)^2$ and $O = \mathbb{E}_{a,c}X(a,c)X(c,a)$, so $|O| \le R$; likewise $|O| \le R'$. Hence $M + 3O \ge 0$.

(2) Let $J := T^2 - DT/6 + rT$. Expanding by cyclicity of the trace (checked symbolically in exact arithmetic by `verify/density_check.py`),
$$\operatorname{tr}(J^*SJ) = \operatorname{tr}T^5 + \tfrac{1}{36}\operatorname{tr}(DTDT^2) - \tfrac19\operatorname{tr}(D^2T^3) + 2r\operatorname{tr}T^4 + \tfrac r3\operatorname{tr}(DT^3) + r^2\operatorname{tr}T^3 + \tfrac{1}{108}\operatorname{tr}\bigl(D(D - 6r)^2T^2\bigr).$$
Since $T$ and $T^2$ have nonnegative kernels, $2h(i)h(j) \le h(i)^2 + h(j)^2$ gives $\operatorname{tr}(DTDT^2) \le \operatorname{tr}(D^2T^3)$. With Lemma 2(1) on $2r\operatorname{tr}T^4$ ($r \ge 0$) and Lemma 2(2) on the last term,
$$t(f) \ge \operatorname{tr}(J^*SJ) + \mathbb{E}_\pi\Bigl[R_r(h)T^3(i, i) - \tfrac{C_*^2h^2(h - 6r)^2}{108}\Bigr]. \tag{2.2}$$
As $S \succeq 0$ and $\mathbf{1}$ is a unit vector, $\operatorname{tr}(J^*SJ) \ge \langle J\mathbf{1}, SJ\mathbf{1}\rangle$. Positivity of $S$ on $J\mathbf{1} - b\mathbf{1}$, with $S\mathbf{1} = \frac43h$ and $J\mathbf{1} = Th - \frac16h^2 + rh$, gives $\operatorname{tr}(J^*SJ) \ge \frac{8b}{3}(\langle h, Th\rangle - \frac16m_3 + rm_2) - \frac{4b^2}{3}m_1$, and positivity on $h - a\mathbf{1}$ gives $\langle h, Th\rangle + \frac13m_3 \ge \frac{8a}{3}m_2 - \frac{4a^2}{3}m_1$. As $b \ge 0$,
$$\operatorname{tr}(J^*SJ) \ge \Bigl(\tfrac{64ab}{9} + \tfrac{8br}{3}\Bigr)m_2 - \tfrac{4b}{3}m_3 - \Bigl(\tfrac{32ba^2}{9} + \tfrac{4b^2}{3}\Bigr)m_1. \tag{2.3}$$
Fix $x \in [x_L, x_R]$ and $h \ge 0$. Since $\theta_{M_3} \ge 0$ and $h \ge 0$, $x \mapsto -\theta_{M_3}h(h - 1 - x)^2$ is concave, so its minimum over $[x_L, x_R]$ is at an endpoint; hence $B(h; x) + R_r(h)y' \ge 0$ for $y' \in \{h^4, C_*^2h^2\}$, and, being affine in $y'$, for every $y' \in [h^4, C_*^2h^2]$. By Lemma 2(2), $B(h(i); x) + R_r(h(i))T^3(i, i) \ge 0$ for every $i \in \mathcal{S}$. Averaging over $\pi$, combining with (2.2)–(2.3) and using $\mathbb{E}_\pi(h - 1)^2 = V + x^2$, $\mathbb{E}_\pi(h - 1) = x$ and $\mathbb{E}_\pi h(h - 1 - x)^2 = M_3$ gives (2.1). $\square$

### 2.2 Spectral mass, tilted zero mode and momentum tests

Pass to counting coordinates through the isometry $g \mapsto (w_{ab}g(a, b))_{(a,b)}$, $w_{ab} := \sqrt{f(a + b)}/N$. Then $T$ is the real symmetric matrix $T_{(a,b),(c,d)} = w_{ab}w_{cd}W(a, d)W(c, b)$. For $(i, j) \in \widehat{G}^2$ let $V_{ij}(a, b) := w_{ab}\sqrt{s_is_j}\,\alpha_i\chi_i(a)\overline{\chi_j(b)}$. Fix a total order on $\widehat{G}$ with $0$ first, let $U$ have the columns $U_{\{i,j\}} := (V_{ij} - V_{ji})/\sqrt2$ over unordered pairs $i \prec j$, and put $M := U^*U \succeq 0$. As in [Liu], a subscript $h$ ($v_h$, $u_h$, $P_h$, $q_h$, $R_h$, $E_h$) denotes a frequency $h \in \widehat{G}$, while $h(a, b)$ and $h(i)$ denote the rung degree $T\mathbf{1}$.

**Lemma 4 (Positive spectral tests; Liu).** *$T = \sum_{i,j}V_{ij}V_{ji}^*$ and $-T \preceq UU^*$. For every orthonormal family $(v_k)$,*
$$\sum_k \langle v_k, Tv_k\rangle_+^5 \le t(f) + \operatorname{tr}M^5, \qquad y_+ := \max(y, 0). \tag{2.4}$$

*Proof.* This is [Liu, $2/19$ note, §3]. Fourier inversion gives $W(a, d) = \sum_is_i\alpha_i\chi_i(a)\chi_i(d)$ and $W(c, b) = \sum_js_j\overline{\alpha_j}\,\overline{\chi_j(c)}\,\overline{\chi_j(b)}$, so $T = \sum_{i,j}V_{ij}V_{ji}^*$, and $T + UU^* = \sum_iV_{ii}V_{ii}^* + \sum_{i \prec j}\frac12(V_{ij} + V_{ji})(V_{ij} + V_{ji})^* \succeq 0$. In an eigenbasis $(e_r, \lambda_r)$ of $T$, Jensen for the convex nondecreasing $y \mapsto y_+^5$ and Bessel give $\sum_k\langle v_k, Tv_k\rangle_+^5 \le \sum_{\lambda_r > 0}\lambda_r^5 = t(f) + \sum_{\lambda_r < 0}(-\lambda_r)^5$. For $\lambda_r < 0$, $0 < -\lambda_r \le \langle e_r, UU^*e_r\rangle$ and Jensen gives $(-\lambda_r)^5 \le \langle e_r, (UU^*)^5e_r\rangle$; summing, $\sum_{\lambda_r < 0}(-\lambda_r)^5 \le \operatorname{tr}(UU^*)^5 = \operatorname{tr}M^5$. $\square$

**Lemma 5 (Tilted zero mode).** *For $h \in \widehat{G}\setminus\{0\}$ let $v_h(a, b) := w_{ab}\bigl(\alpha_h\chi_h(a) + \overline{\chi_h(b)}\bigr)/\sqrt{2(1 + u_h)}$, and for $\tau \in \mathbb{R}$ let $u_\tau(a, b) := w_{ab}\bigl(1 + \tau(h(a, b) - m_1)\bigr)/\sqrt{1 + \tau^2V}$. Then:*

1. *$\{u_\tau\} \cup \{v_h : h \ne 0\}$ is an orthonormal family.*
2. *$\langle u_\tau, Tu_\tau\rangle \ge m_1 + \bigl[(2\tau - \tau^2m_1)V + \frac43\tau^2V^2/m_1 - \frac{\tau^2}{3}M_3\bigr]/(1 + \tau^2V)$.*
3. *For $m_1 > 0$, $\tau \in \mathbb{R}$ and $V \ge V_0 \ge 0$,*
$$\frac{(2\tau - \tau^2m_1) + \frac{4\tau^2V}{3m_1}}{1 + \tau^2V} - \frac{(2\tau - \tau^2m_1) + \frac{4\tau^2V_0}{3m_1}}{1 + \tau^2V_0} = \frac{\tau^2(V - V_0)\bigl(\frac{1}{3m_1} + m_1(\tau - 1/m_1)^2\bigr)}{(1 + \tau^2V)(1 + \tau^2V_0)} \ \ge\ 0.$$
4. *Let $0 \le x_L \le x \le x_R$, $V \ge V_0 \ge 0$, $\tau \ge 0$ with $2\tau - \tau^2(1 + x_R) > 0$, and $q_{\mathrm{ref}} > 0$. With $m_{1,R} := 1 + x_R$ and $\alpha_V := \bigl[(2\tau - \tau^2m_{1,R}) + \frac{4\tau^2V_0}{3m_{1,R}}\bigr]/(1 + \tau^2V_0)$,*
$$\langle u_\tau, Tu_\tau\rangle_+^5 \ \ge\ q_{\mathrm{ref}}^5 + 5q_{\mathrm{ref}}^4(1 + x - q_{\mathrm{ref}}) + 5q_{\mathrm{ref}}^4\Bigl(\alpha_VV - \tfrac{\tau^2}{3}M_3\Bigr). \tag{2.5}$$

*Proof.* (1) $\|u_\tau\|^2 = \mathbb{E}_\pi(1 + \tau(h - m_1))^2/(1 + \tau^2V) = 1$. Write $b = s - a$. For $h, h' \ne 0$ each product of a character of $v_h$ with the conjugate of one of $v_{h'}$ carries the factor $\chi_{h - h'}(a)$ times a function of $s$, so averaging over $a$ gives $\langle v_{h'}, v_h\rangle = 0$ for $h \ne h'$, and $2(1 + u_h)\|v_h\|^2 = \mathbb{E}_sf(s)(2 + \alpha_h\chi_h(s) + \overline{\alpha_h\chi_h(s)}) = 2 + 2\operatorname{Re}(\overline{\alpha_h}\widehat{f}(h)) = 2(1 + u_h)$. By Lemma 1(2) the function $1 + \tau(h(a, b) - m_1)$ depends only on $s = a + b$, while $\mathbb{E}_a\chi_h(a) = \mathbb{E}_a\overline{\chi_h(s - a)} = 0$; hence $\langle u_\tau, v_h\rangle = 0$.

(2) In $L^2(\pi)$ let $g = 1 + \tau(h - m_1)$ and $c := 1 + \tau V/m_1$. Since $\langle \mathbf{1}, S\mathbf{1}\rangle = \frac43m_1$ and $\langle\mathbf{1}, Sg\rangle = \frac43(m_1 + \tau V)$, positivity of $S$ on $g - c\mathbf{1}$ gives $\langle g, Sg\rangle \ge \frac43(m_1 + \tau V)^2/m_1$. With $\langle g, Dg\rangle = m_1 + 2\tau V + \tau^2M_3$, $\langle g, Tg\rangle = \langle g, Sg\rangle - \frac13\langle g, Dg\rangle \ge m_1 + 2\tau V + \frac43\tau^2V^2/m_1 - \frac{\tau^2}{3}M_3$; divide by $\|g\|^2 = 1 + \tau^2V$.

(3) Direct subtraction (checked symbolically by `verify/density_check.py`).

(4) $M_3 \ge 0$ and $1 + \tau^2V \ge 1$ give $-\tau^2M_3/(3(1 + \tau^2V)) \ge -\tau^2M_3/3$. By (3) we may replace $V$ by $V_0$ in the coefficient of $V$; that coefficient is nonincreasing in $m_1$ and $m_1 = 1 + x \le m_{1,R}$; so $\langle u_\tau, Tu_\tau\rangle \ge 1 + x + \alpha_VV - \frac{\tau^2}{3}M_3$. Finally $q_+^5 \ge q_{\mathrm{ref}}^5 + 5q_{\mathrm{ref}}^4(q - q_{\mathrm{ref}})$ by convexity. $\square$

**Lemma 6 (Momentum quotients).** *For $h \ne 0$ put $q_h := \langle v_h, Tv_h\rangle$ and $R_h := \sum_iu_i^2\operatorname{Re}(\overline{\alpha_h}F_iF_{h-i})$.*

1. *(Liu [Liu, $2/19$ note, §3].) $(1 + u_h)q_h = u_h(1 + u_h)^2 + P_h + R_h$, and $w + \sum_{h \ne 0}u_h^3R_h = x^2 + V$.*
2. *$|R_h| \le M_R(u_h, P_h) := \sqrt{(x - u_h^4 + P_h)P_h/2}$.*
3. *(Mode U.) For $\delta \ge 0$ and $\sigma > 0$,*
$$(q_h)_+^5 - 5\delta u_h^3R_h - 5\delta u_h^6 \ge 5\delta u_h^4 + 10\delta u_h^5 + 5\delta u_h^3P_h - 3\sigma\delta u_h^3(1 + u_h) - \delta^2u_h^6(1 + u_h)^2/\sigma^3.$$
4. *(Mode C.) For $\delta \ge 0$ and $\eta_0 \ge 0$ with $\delta(1 + u_h) \ge \eta_0^4u_h$,*
$$(q_h)_+^5 - 5\delta u_h^3R_h - 5\delta u_h^6 \ge 5\eta_0^4u_h^4\Bigl(u_h(1 + u_h) + \tfrac{P_h}{1 + u_h}\Bigr) - 4\eta_0^5u_h^5 - 5\delta u_h^6 - 5u_h^3\Bigl(\delta - \tfrac{\eta_0^4u_h}{1 + u_h}\Bigr)M_R(u_h, P_h).$$

*Proof.* (1) In $(a, s)$ coordinates, $\langle v_h, V_{ij}\rangle = 0$ unless $i + j = h$, and then $\sqrt{2(1 + u_h)}\langle v_h, V_{ij}\rangle = \sqrt{s_is_j}(\overline{\alpha_h}\alpha_i\alpha_js_j + s_i)$. Summing over $i + j = h$ with $\beta := \overline{\alpha_h}\alpha_i\alpha_j$ gives $2(1 + s_h)q_h = \sum_{i+j=h}s_is_j[2s_is_j + (s_i^2 + s_j^2)\operatorname{Re}\beta]$; the pairs $(0, h)$, $(h, 0)$ contribute $2u_h(1 + u_h)^2$ and the others $2P_h + 2R_h$. For the second identity, $x^2 + V = \mathbb{E}_\pi(h - 1)^2 = \mathbb{E}_sf(s)|y(s)|^2 = \sum_{i, h \ne 0}u_i^2u_h^2F_i\overline{F_h}\widehat{f}(h - i)$; the terms $i = h$ give $w$ and the others give $\sum_{h \ne 0}u_h^3R_h$ after taking real parts.

(2) $F_0 = 0$ kills the terms $i = 0, h$. Symmetrizing $i \leftrightarrow h - i$ and applying Cauchy–Schwarz,
$|R_h| \le \sum_{i \ne 0,h}\frac{u_i^2 + u_{h-i}^2}{2}u_iu_{h-i} \le \bigl(\sum(\frac{u_i^2 + u_{h-i}^2}{2})^2\bigr)^{1/2}\bigl(\sum u_i^2u_{h-i}^2\bigr)^{1/2}$; the second sum is $P_h$ and the first is $(2(x - u_h^4) + 2P_h)/4$.

(3) For real $q$, $D' \ge 0$, $\sigma > 0$: $q_+^5 + 4D'^{5/4} \ge 5D'q$ (Young) and $3\sigma D' + D'^2/\sigma^3 \ge 4D'^{5/4}$ (AM–GM), so $q_+^5 \ge 5D'q - 3\sigma D' - D'^2/\sigma^3$. Take $D' = \delta u_h^3(1 + u_h)$ and substitute (1).

(4) Convexity at $\eta_0u_h \ge 0$ gives $(q_h)_+^5 \ge 5\eta_0^4u_h^4q_h - 4\eta_0^5u_h^5$. Substituting (1), the coefficient of $R_h$ is $-5u_h^3(\delta - \eta_0^4u_h/(1 + u_h)) \le 0$; bound $R_h \le M_R$ by (2). $\square$

### 2.3 Momentum blocks, rational parametrization and the second block

**Lemma 7 (Momentum blocks).** *(1) $U_{\{i,j\}} \perp U_{\{k,l\}}$ whenever $i + j \ne k + l$, so $M = \bigoplus_hM^{(h)}$. (2) $M^{(0)} = Q^{(0)}$; for $h \ne 0$, splitting off the pair $\{0, h\}$, $M^{(h)} = \begin{pmatrix}a_h & b_h^*\\ b_h & Q^{(h)}\end{pmatrix}$ with $a_h = u_h(1 - u_h)$; put $d_h := \|b_h\|$ and $c_h^5 := \operatorname{tr}(Q^{(h)})^5$. (3) Let $c^5 := \sum_hc_h^5 = \operatorname{tr}Q^5$, $Q := \bigoplus_hQ^{(h)}$. For $h \ne 0$ and $t_c, \lambda_0 > 0$ with*
$$d_h^2\bigl(a_h^2 + d_h^2 + 2a_h\lambda_0 + 3\lambda_0^2\bigr) \le t_c\lambda_0^4, \tag{2.6}$$
$$\operatorname{tr}(M^{(h)})^5 \le (1 + t_c)c_h^5 + a_h^5 + 5a_h^3d_h^2 + 5a_hd_h^4 + d_h^2\bigl(4(a_h^2 + d_h^2)\lambda_0 + 3a_h\lambda_0^2 + 2\lambda_0^3\bigr). \tag{2.7}$$

*Proof.* (1) $V_{ij}(a, s - a) = N^{-1}\sqrt{f(s)}\sqrt{s_is_j}\,\alpha_i\chi_{i+j}(a)\overline{\chi_j(s)}$ carries the character $\chi_{i+j}(a)$; average over $a$. (2) Only $\{0, h\}$ involves $0$ in block $h$, and $\|U_{\{0,h\}}\|^2 = \frac{u_h}{2}\mathbb{E}_sf(s)(2 - \alpha_h\chi_h(s) - \overline{\alpha_h\chi_h(s)}) = u_h(1 - u_h)$. (3) Grouping the $32$ words of length five by cyclic rotation (checked by `verify/density_check.py`),
$$\operatorname{tr}(M^{(h)})^5 = a_h^5 + c_h^5 + 5a_h^3d_h^2 + 5a_hd_h^4 + 5(a_h^2 + d_h^2)\langle b_h, Q^{(h)}b_h\rangle + 5a_h\langle b_h, (Q^{(h)})^2b_h\rangle + 5\langle b_h, (Q^{(h)})^3b_h\rangle.$$
With $\lambda := \|Q^{(h)}\| \le c_h$ we have $\langle b_h, (Q^{(h)})^kb_h\rangle \le d_h^2\lambda^k$, and the identities $3u^5 + 2 - 5u^3 = (u - 1)^2(3u^3 + 6u^2 + 4u + 2)$, $2u^5 + 3 - 5u^2 = (u - 1)^2(2u^3 + 4u^2 + 6u + 3)$, $u^5 + 4 - 5u = (u - 1)^2(u^3 + 2u^2 + 3u + 4)$ at $u = \lambda/\lambda_0$ bound $5\lambda^k$ ($k = 3, 2, 1$) by multiples of $\lambda^5$ plus constants. Under (2.6) the total coefficient of $\lambda^5$ is at most $t_c$. $\square$

**Lemma 8 (Rational parametrization).** *For $h \ne 0$ put $E_h := d_h^2/u_h$ if $u_h > 0$ and $E_h := 0$ otherwise.*

1. *(Liu [Liu, $2/19$ note, §4].) $2E_h^2 + 4E_hP_h \le r_hP_h$.*
2. *Let $D(v) := 1 + 2v - v^2$. For every $h \ne 0$ there is $v \in [0, 1]$ with*
$$P_h = \frac{(1 - v)^2}{D(v)}(x - u_h^4),\qquad E_h \le E_{\max} := \frac{v(1 - v)}{D(v)}(x - u_h^4),\qquad M_R(u_h, P_h) = \frac{1 - v}{D(v)}(x - u_h^4) = P_h + E_{\max}. \tag{2.8}$$
3. *$E_h \le \frac{3}{20}(x - u_h^4) \le \frac{3}{20}x$.*

*Proof.* (1) This is [Liu, $2/19$ note, §4], which works with $C_* = 19/2$; the argument uses only the definitions of $u$, $P_h$, $r_h$ and $E_h$, not the value of $C_*$. Assume $u_h > 0$. For $i + j = h$, $i, j \ne 0$, one computes $2\langle U_{\{0,h\}}, U_{\{i,j\}}\rangle = \sqrt{u_hu_iu_j}(u_i - u_j)(1 + \beta)$, $\beta = \overline{\alpha_h}\alpha_i\alpha_j$, so $4d_h^2 = u_h\sum_{i+j=h}u_iu_j(u_i - u_j)^2(1 + \operatorname{Re}\beta) \le 4u_hD_h$ with $D_h := \frac12\sum_{i+j=h,\,i,j \ne 0}u_iu_j(u_i - u_j)^2$; thus $E_h \le D_h$. For $\theta \ge 0$, $0 \le \sum_{i+j=h,\,i,j \ne 0}((u_i - u_j)^2 - \theta u_iu_j)^2 = 2r_h - (8 + 4\theta)D_h + \theta^2P_h$. If $P_h > 0$ take $\theta = 2E_h/P_h$; if $P_h = 0$ let $\theta \to \infty$.

(2) Put $L_h := x - u_h^4 \ge 0$; if $L_h = 0$ all three quantities vanish. Otherwise $v \mapsto (1 - v)^2/D(v)$ decreases from $1$ to $0$ on $[0, 1]$ and $0 \le P_h/L_h \le 1$, so $v$ exists. One checks $2E_{\max}^2 + 4E_{\max}P_h + P_h^2 = L_hP_h$, i.e. $2E_{\max}^2 + 4E_{\max}P_h = r_hP_h$; as $E \mapsto 2E^2 + 4EP_h$ increases on $[0, \infty)$, (1) gives $E_h \le E_{\max}$; and $(L_h + P_h)P_h/2 = (P_h + E_{\max})^2$.

(3) $3D(v) - 20v(1 - v) = 17(v - 7/17)^2 + 2/17 > 0$. $\square$

**Lemma 9 (Second diagonal block; Liu, with general shift parameters).** *Write $Q = D_0 + R$ with $D_0$ diagonal, entries $\lambda_{\{i,j\}} = u_iu_j$ on pairs of nonzero frequencies, and put $S_0 := \operatorname{tr}(D_0^3R^2)$. Let $u_m \ge \max_ju_j$.*

1. *Since $C_* \ge 2$, $0 \preceq Q \preceq C_*D_0$, hence $-KD_0 \preceq R \preceq KD_0$, and*
$$c^5 \le \tfrac{1 + 5u_m}{2}xw + (10 + 10K + 5K^2 + K^3)S_0. \tag{2.9}$$
2. *$4S_0 \le x(x^2 - e) - T_0$, where $T_0 := \sum_{i,j,k}u_i^4u_j^4\operatorname{Re}(C_i(k)\overline{C_i(k - j)})$, $C_i(k) := F_kF_{i-k}$.*
3. *Let $0 < d < 1$, $\eta > 0$ with $c := d + 4\eta > 1$; put $\gamma := d + 2\eta$, $L_b := \max\bigl(\frac{c}{c - 1}, \frac{d}{1 - d}, \frac{(1 + d)(1 + c)}{c - d}\bigr)$, $A_b := 1 + \eta^2/\gamma$, $B_b := L_b/\gamma$. Then $\gamma xT_0 \ge -(\eta^2x^2 + L_be)(x^2 - e)$, and for every $\bar u \in [0, 1]$*
$$4S_0 \le (A_b + B_b\bar u^2)x^3 - (A_b - B_b + 2B_b\bar u)xe; \tag{2.10}$$
*if $B_b \ge A_b$, also $4S_0 \le \frac{(A_b + B_b)^2}{4B_b}x^3$.*

*Proof.* These are the estimates of [Liu, $2/19$ note, §5], which fixes $K = 17/2$ ($C_* = 19/2$) and $(d, \eta) = (11/15, 3/4)$. Part (1) uses only $C_* \ge 2$ and part (3) only the stated conditions on $(d, \eta)$; we record the argument with general $K$ and $(d, \eta)$.

(1) The vectors $\phi_{\{i,j\}}(a, b) := (\alpha_i\chi_i(a)\overline{\chi_j(b)} - \alpha_j\chi_j(a)\overline{\chi_i(b)})/(N\sqrt2)$ are orthonormal, and $z^*Qz = \sum_{a,b}f(a + b)|\sum z_{\{i,j\}}\sqrt{u_iu_j}\phi_{\{i,j\}}(a, b)|^2$; replacing $f$ by $1$ gives $z^*D_0z$, so $0 \preceq Q \preceq C_*D_0$ and $-D_0 \preceq R \preceq KD_0$. Expand $\operatorname{tr}(D_0 + R)^5$ by the number $j$ of factors $R$. For $j = 0$, $\operatorname{tr}D_0^5 \le \frac12\sum_{i,j}u_i^5u_j^5 \le \frac12xw$. For $j = 1$, $|R_{pp}| \le u_iu_ju_{j-i} \le u_m\lambda_p$, giving $5\operatorname{tr}(D_0^4R) \le \frac52u_mxw$. For $j = 2$ there are five words $\operatorname{tr}(D_0^3R^2) = S_0$ and five words $\operatorname{tr}(D_0^2RD_0R) \le S_0$ (by $\lambda_p^2\lambda_q + \lambda_p\lambda_q^2 \le \lambda_p^3 + \lambda_q^3$). For $j \ge 3$ take an orthonormal eigenbasis $Rw_r = \rho_rw_r$ and put $d_r := \langle w_r, D_0w_r\rangle$, $e_r := \langle w_r, D_0^2w_r\rangle$, $g_r := \langle w_r, D_0^3w_r\rangle$. From $-KD_0 \preceq R \preceq KD_0$, $|\rho_r| = |\langle w_r, Rw_r\rangle| \le Kd_r$. Since $D_0 \succeq 0$, the spectral measure of $D_0$ at the unit vector $w_r$ gives $d_r^3 \le g_r$ (Jensen) and $d_re_r \le g_r$ (Cauchy–Schwarz for moments), and $S_0 = \operatorname{tr}(D_0^3R^2) = \sum_r\rho_r^2g_r$. Hence $\operatorname{tr}R^5 = \sum_r\rho_r^5 \le K^3\sum_r\rho_r^2d_r^3 \le K^3S_0$; each of the five words $\operatorname{tr}(D_0R^4) = \sum_r\rho_r^4d_r \le K^2\sum_r\rho_r^2d_r^3 \le K^2S_0$; each of the five words $\operatorname{tr}(D_0^2R^3) = \sum_r\rho_r^3e_r \le K\sum_r\rho_r^2d_re_r \le KS_0$; and each of the five words $\operatorname{tr}(D_0RD_0R^2) = \sum_{r,s}\rho_r^2\rho_s|\langle w_r, D_0w_s\rangle|^2$ is, after pairing $(r, s)$ with $(s, r)$ and using $|\rho_r|^2|\rho_s| + |\rho_r||\rho_s|^2 \le |\rho_r|^3 + |\rho_s|^3$, at most $\sum_r|\rho_r|^3e_r \le KS_0$. Summing, $\operatorname{tr}Q^5 - \operatorname{tr}D_0^5 - 5\operatorname{tr}(D_0^4R)$ is at most $(10 + 10K + 5K^2 + K^3)S_0$.

(2) For pairs with $i + j = k + l$, with $A_{ik} := \overline{\alpha_i}F_{i-k}$ and $\Delta_{ijk} := A_{ik} - A_{jk}$, $R_{\{i,j\},\{k,l\}} = \frac12\sqrt{u_iu_ju_ku_l}(\alpha_k\Delta_{ijk} - \alpha_l\Delta_{ijl})$ and $\overline{\Delta_{ijl}} = -\alpha_i\alpha_j\Delta_{ijk}$. Expanding $|R_{\{i,j\},\{k,l\}}|^2$, using $2u_ku_l \le u_k^2 + u_l^2$ on the squared moduli only, and passing to ordered pairs (columns with a zero index add only nonnegative terms, since $F_0 = 0$ kills the phase term) gives $8S_0 \le \sum_{i,j,k}u_i^4u_j^4[u_k^2|\Delta_{ijk}|^2 + \operatorname{Re}(\alpha_i\alpha_jF_kF_{k-i-j}\Delta_{ijk}^2)]$. The first sum is $2x(x^2 - e) - 2J_0$ with $J_0 := \sum_ku_k^2|\sum_iu_i^4A_{ik}|^2$. In the phase term the two square terms each have real part at most $J_0$ (substitute $d = i - k$ and $j \mapsto -j$), and the cross term equals $-2\sum u_i^4u_j^4\operatorname{Re}(C_i(k)\overline{C_i(k - j)})$. Hence $8S_0 \le 2x(x^2 - e) - 2T_0$.

(3) Put $b_i := u_i^2$, $a_i := b_i^2$, $S := \sum_ia_iP_i = x^2 - e$, $H_{ij} := \operatorname{Re}\sum_kC_i(k)\overline{C_i(k - j)}$ (symmetric in $i, j$, with $|H_{ij}| \le \min(P_i, P_j)$), $Q_i := \sum_ja_jH_{ij}$, so $T_0 = \sum_ia_iQ_i$ and $|Q_i| \le S$. Let $\mathcal{M}$ be convolution with $a$. Expanding the smaller of $\|\mathcal{M}C_i \pm \eta xC_i\|^2 \ge 0$ gives $2\eta x|Q_i| \le \sum_j(a * a)_jH_{ij} + \eta^2x^2P_i$; multiplying by $a_i$ and summing, $2\eta x\sum_ia_i|Q_i| \le R_{\mathrm{sh}} + \eta^2x^2S$ with $R_{\mathrm{sh}} := \sum_i(a * a)_iQ_i$. Next, for $p, q \ge 0$ and $|v|, |w| \le S$,
$$(q^2 - \gamma p^2)v + (p^2 - \gamma q^2)w \le 2\eta(p^2|v| + q^2|w|) + L_bS(q - p)^2: \tag{2.11}$$
assume $p \le q$; splitting by the signs of $v, w$ and using $\gamma - 2\eta = d < 1 < c = \gamma + 2\eta$, the left side minus $2\eta(\dots)$ is at most $(q^2 - cp^2)_+S + (dq^2 - p^2)_+S$, and $(\ell - k)(kq^2 - \ell p^2) = k\ell(q - p)^2 - (\ell p - kq)^2$ for $(k, \ell) \in \{(1, c), (d, 1), (1 + d, 1 + c)\}$ bounds each case by $L_bS(q - p)^2$. Apply (2.11) to $(b_i, b_{i-j}, Q_i, Q_{i-j})$, multiply by $a_j$ and sum: $R_{\mathrm{sh}} - \gamma xT_0 \le 2\eta x\sum_ia_i|Q_i| + L_bSe$. Adding the previous inequality cancels $R_{\mathrm{sh}}$. Substituting into (2) with $u := e/x^2 \in [0, 1]$ gives $4S_0 \le x^3(A_b + B_bu)(1 - u) = x^3[(A_b + B_b\bar u^2) - (A_b - B_b + 2B_b\bar u)u - B_b(u - \bar u)^2]$. $\square$

### 2.4 Proof of Theorem 1

Fix $C_* = 39/4$, $K = 35/4$ and $P_K := 10 + 10K + 5K^2 + K^3 = 73615/64$. By Lemma 1(4) we may assume $x > 0$. All rational parameters below are stored in `verify/cert_green12_4of39.json` (62,280 bytes, SHA-256 `e8451a3961d9d014cb6aea7ee7bb373e52707de94ea843c2978eab6addf2bdaf`) as integer pairs.

**Lemma 10 (Large $x$).** *If $x \ge 27/125$, then $t(f) \ge 1$.*

*Proof.* Apply Lemma 3(2) with $\theta_V = \theta_{M_3} = 0$ and $(a, b, r, m, n) = (13833/10000,\ 3651/2500,\ 783/25000,\ -133/160,\ 8509/1000)$. The certificate expands $P_{\mathrm{lo}}$ (degree $6$) and $P_{\mathrm{hi}}$ (degree $4$, written in the degree-$6$ Bernstein basis) on the pieces of a partition of $[0, 3]$ with nonnegative exact Bernstein coefficients, and at $h = 3$ with nonnegative Taylor coefficients; so both are nonnegative on $[0, \infty)$. Hence $t(f) \ge m + nx \ge m + 27n/125 = 503347/500000 > 1$. $\square$

**Lemma 11 (Small $x$).** *If $0 < x \le 11/100$, then $t(f) \ge 1$.*

*Proof.* Lemma 4 with the single vector $u_\tau$ with $\tau = 0$ gives $t(f) + \operatorname{tr}M^5 \ge (1 + x)^5$. Fix $\gamma_s = 13/10$ and, for each $h \ne 0$ with $u_h > 0$, $\lambda_0 := \gamma_s u_h^{1/2}x^{1/4}$. With $a_h = u_h(1 - u_h)$, $d_h^2 = u_hE_h$ and $E_h \le \frac3{20}x$ (Lemma 8(3)), condition (2.6) divided by $\lambda_0^4$ is at most
$$t_{c,\mathrm{sm}} := \tfrac{3}{20}\Bigl(\tfrac{4/27 + 3x_0/20}{\gamma_s^4} + \tfrac{4q_3q_1}{3\gamma_s^3} + \tfrac{3q_2}{\gamma_s^2}\Bigr),$$
using $\max_{[0,1]}u(1 - u)^2 = 4/27$, $\max_{[0,1]}u^{1/2}(1 - u) = 2/(3\sqrt3)$, $x_0 = 11/100$, and the rational bounds $x_0^{1/4} \le q_1 = 3/5$, $x_0^{1/2} \le q_2 = 1/3$, $1/\sqrt3 \le q_3 = 58/100$ (checked through integer powers). Summing (2.7) over $h \ne 0$, using Hölder with $\sum u_h^2 \le K$, $\sum u_h^4 = x$, $\max_{[0,1]}u(1 - u)^5 = 3125/46656$, $u_h(1 - u_h) \le 1/4$, $w \le x_0^{1/2}x$, Lemma 9(1), and Lemma 9(3) with $(d, \eta) = (3/4, 1/2)$ (here $d + 2\eta = 7/4$; so $A_b = 8/7$, $B_b = 15/8$, $\max_u(A_b + B_bu)(1 - u) = 28561/23520$), and the rational bounds $K^{1/4} \le 7/4$, $K^{1/2} \le 3$, $K^{3/4} \le 51/10$, gives $\operatorname{tr}M^5 \le C_1x + C_2x^2 + C_3x^3$ with $k_{c,\mathrm{sm}} := 1 + t_{c,\mathrm{sm}}$,
$$C_1 = \tfrac{3125}{46656},\quad C_2 = \tfrac34 + \tfrac{9K}{320} + \tfrac35\gamma_s\cdot\tfrac74 + \tfrac{9}{100}\gamma_s\cdot\tfrac{51}{10}\cdot\tfrac13 + \tfrac{9}{20}\gamma_s^2\cdot 3 + \tfrac{3}{10}\gamma_s^3\cdot\tfrac{51}{10} + k_{c,\mathrm{sm}}\tfrac{1 + 5q_1}{2}(q_1)^2,\quad C_3 = k_{c,\mathrm{sm}}\tfrac{P_K}{4}\cdot\tfrac{28561}{23520}.$$
Hence $(t(f) - 1)/x \ge (5 - C_1) + (10 - C_2)x + (10 - C_3)x^2 + 5x^3 + x^4$. Every Bernstein coefficient of this quartic on $[0, 11/100]$ is positive; the least is $83256655160911823453/208942588108800000000 \approx 0.398$. $\square$

**Lemma 12 (Middle range).** *If $11/100 \le x \le 27/125$, then $t(f) \ge 1$.*

*Proof.* Suppose $t(f) < 1$. The certificate partitions $[11/100, 27/125]$ into 14 intervals $[x_L, x_R]$ (Table 2). Fix the one containing $x$, with its rationals $\delta \ge 0$, $\tau \ge 0$, $q_{\mathrm{ref}} > 0$, $t_c > 0$, $\bar u \in [0, 1]$ (the parameter of (2.10)), $\xi$, the shift parameters $(d, \eta) = (13/20, 4/5)$, and $u_m, z_{\mathrm{cut}}, z_{\max}$ with $u_m^4 \ge x_R$, $0 < z_{\mathrm{cut}} \le z_{\max} < 1$, $z_{\mathrm{cut}}^8 \le x_L$, $z_{\max}^8 \ge x_R$. Put $k_c := 1 + t_c$, $C_{x3} := k_c\frac{P_K}{4}(A_b + B_b\bar u^2)$, $C_{xe} := k_c\frac{P_K}{4}(A_b - B_b + 2B_b\bar u) \ge 0$, $C_{xw} := k_c\frac{1 + 5u_m}{2}$.

Apply Lemma 4 to the family of Lemma 5(1): $t(f) + \operatorname{tr}M^5 \ge \langle u_\tau, Tu_\tau\rangle_+^5 + \sum_{h \ne 0}(q_h)_+^5$. By Lemma 6(1), $\sum_{h \ne 0}(q_h)_+^5 = \sum_{h \ne 0}[(q_h)_+^5 - 5\delta u_h^3R_h - 5\delta u_h^6] + 5\delta(x^2 + V)$. Bound $\operatorname{tr}M^5$ by Lemma 7(3) and Lemma 9 (with $e = \sum_{h\ne0}u_h^4(x - P_h)$, $w = \sum_{h\ne0}u_h^6$), and add $\xi(x - \sum_{h \ne 0}u_h^4) = 0$. The zero mode together with $5\delta V$ is bounded below as follows.

* If $\tau = 0$: $\langle u_\tau, Tu_\tau\rangle_+^5 + 5\delta V \ge (1 + x)^5$. Put $c_*(x) := [5x + (10 + 5\delta)x^2 + (10 - C_{x3})x^3 + 5x^4 + x^5 + \xi x]/K$.
* If $\tau > 0$: a certificate `sec2_V0` for Lemma 3(2) gives $t(f) + \theta_{V,0}V \ge m_0 + n_0x - \theta_{V,0}x^2$; as $t(f) < 1$ and the right side is concave in $x$, checking $m_0 + n_0x_\bullet - \theta_{V,0}x_\bullet^2 - 1 \ge \theta_{V,0}V_0$ at $x_\bullet \in \{x_L, x_R\}$ gives $V \ge V_0$. Lemma 5(4) then gives $\langle u_\tau, Tu_\tau\rangle_+^5 + 5\delta V \ge q_{\mathrm{ref}}^5 + 5q_{\mathrm{ref}}^4(1 + x - q_{\mathrm{ref}}) + w_VV - w_{M_3}M_3$ with $w_V := 5\delta + 5q_{\mathrm{ref}}^4\alpha_V$, $w_{M_3} := 5q_{\mathrm{ref}}^4\tau^2/3$. A certificate `sec2_coupled` for Lemma 3(2) at both anchors, with $\theta_V := s_cw_V$, $\theta_{M_3} := s_cw_{M_3}$, $s_c > 0$, gives $w_VV - w_{M_3}M_3 \ge (m_c + n_cx - \theta_Vx^2 - 1)/s_c$. Put $c_*(x) := [q_{\mathrm{ref}}^5 + 5q_{\mathrm{ref}}^4(1 + x - q_{\mathrm{ref}}) - 1 + (m_c + n_cx - \theta_Vx^2 - 1)/s_c + 5\delta x^2 + \xi x - C_{x3}x^3]/K$.

In both cases the certificate shows $c_*(x) \ge 0$ on $[x_L, x_R]$ by Bernstein coefficients. Adding $c_*(x)(K - \sum_{h \ne 0}u_h^2) \ge 0$,
$$t(f) - 1 \ \ge\ c_*(x)\Bigl(K - \sum_{h \ne 0}u_h^2\Bigr) + \sum_{h \ne 0,\ u_h > 0}u_h^2\,\mathcal{H}_h, \tag{2.12}$$
where, writing $u_h = z^2$ ($0 < z \le z_{\max}$), taking $v$ from Lemma 8(2) and $\lambda_0 := c_{\mathrm{lam}}z$ in Lemma 7(3), condition (2.6) divided by $z^4$ reads
$$E_h\bigl(z^2(1 - z^2)^2 + E_h + 2c_{\mathrm{lam}}z(1 - z^2) + 3c_{\mathrm{lam}}^2\bigr) \le t_cc_{\mathrm{lam}}^4, \tag{2.13}$$
and when (2.13) holds
$$\begin{aligned}\mathcal{H}_h \ \ge\ & c_*(x) - \xi z^4 - C_{xw}xz^8 + C_{xe}xz^4(x - P_h) + \Phi(z, P_h, M_R) - z^6(1 - z^2)^5 - 5z^4(1 - z^2)^3E_h - 5z^2(1 - z^2)E_h^2\\ & - E_h\bigl(4c_{\mathrm{lam}}z^3(1 - z^2)^2 + 4c_{\mathrm{lam}}zE_h + 3c_{\mathrm{lam}}^2z^2(1 - z^2) + 2c_{\mathrm{lam}}^3z\bigr).\end{aligned} \tag{2.14}$$
Here $\Phi$ is the bound of Lemma 6(3) or (4) divided by $u_h^2 = z^4$, in one of three modes: U with constant $\sigma = \sigma_0$, U with $\sigma = \tau_0z^2$, or C with $\eta_0$ (valid on a box $[z_a, z_b]$ when $\delta(1 + z_b^2) \ge \eta_0^4z_b^2$, since $z^2/(1 + z^2)$ increases). The left side of (2.13) and the terms of (2.14) containing $E_h$ increase with $E_h$ (as $z^2 < 1$), so $E_h$ may be replaced by $E_{\max}$ of (2.8). Split $(z, v) \in [0, z_{\max}] \times [0, 1]$:

* *Region A, $z \le z_{\mathrm{cut}}$:* here $x - z^8 \ge 0$, and substituting (2.8) and $x - P_h = [(1 - v)^2z^8 + (4v - 2v^2)x]/D(v)$ and clearing the positive denominators $D(v)^2$ (and $1 + z^2$ in Mode C) turns (2.13) and (2.14) into polynomials in $\mathbb{Q}[x, z, v]$.
* *Region B, $z_{\mathrm{cut}} \le z \le z_{\max}$:* here $0 \le x - z^8 \le L_{\mathrm{hi}} := x_R - z_{\mathrm{cut}}^8$; replacing $P_h$ by $0$ where it has a positive coefficient, $E_h$ by $\frac{v(1 - v)}{D(v)}L_{\mathrm{hi}}$, $M_R$ by $\frac{1 - v}{D(v)}L_{\mathrm{hi}}$ and $x - P_h$ by $x - \frac{(1 - v)^2}{D(v)}L_{\mathrm{hi}}$ (valid as $C_{xe} \ge 0$) again gives polynomials in $\mathbb{Q}[x, z, v]$.

For each interval the certificate lists rational boxes $[z_a, z_b] \times [v_a, v_b]$ covering both regions (460 boxes in Region A, 255 in Mode C and 205 in Mode U, and 14 in Region B, one per interval); on each box all tensor-product Bernstein coefficients on $[x_L, x_R] \times [z_a, z_b] \times [v_a, v_b]$ of both polynomials are nonnegative. Hence $\mathcal{H}_h \ge 0$ for every $h$, and (2.12) gives $t(f) \ge 1$, a contradiction. $\square$

*Proof of Theorem 1.* Lemmas 10, 11 and 12 cover $x > 0$, and Lemma 1(4) covers $x = 0$. $\square$

| # | $[x_L, x_R]$ | $\delta$ | $\tau$ | $q_{\mathrm{ref}}$ | $t_c$ | $\xi$ | $V_0$ | Region A (C/U) | B |
|--:|:-----------------|:------|:------|:-------|:-------|:--------|:----------|:-----------|--:|
| 1 | $[11/100, 13/100]$ | $1$ | $0$ | $28/25$ | $57/500$ | $519/200$ | $0$ | $24$ ($12/12$) | $1$ |
| 2 | $[13/100, 18/125]$ | $23/20$ | $0$ | $57/50$ | $1/10$ | $157/50$ | $0$ | $24$ ($12/12$) | $1$ |
| 3 | $[18/125, 151/1000]$ | $5/4$ | $0$ | $23/20$ | $11/100$ | $683/200$ | $0$ | $24$ ($10/14$) | $1$ |
| 4 | $[151/1000, 31/200]$ | $5/4$ | $13/20$ | $29/25$ | $27/250$ | $87/25$ | $13/10000$ | $26$ ($12/14$) | $1$ |
| 5 | $[31/200, 79/500]$ | $7/5$ | $13/20$ | $29/25$ | $11/100$ | $183/50$ | $2/625$ | $37$ ($20/17$) | $1$ |
| 6 | $[79/500, 161/1000]$ | $7/5$ | $13/20$ | $117/100$ | $53/500$ | $93/25$ | $51/10000$ | $41$ ($23/18$) | $1$ |
| 7 | $[161/1000, 41/250]$ | $31/20$ | $13/20$ | $117/100$ | $11/100$ | $193/50$ | $81/10000$ | $41$ ($24/17$) | $1$ |
| 8 | $[41/250, 21/125]$ | $33/20$ | $13/20$ | $59/50$ | $27/250$ | $399/100$ | $113/10000$ | $45$ ($32/13$) | $1$ |
| 9 | $[21/125, 17/100]$ | $37/20$ | $13/20$ | $59/50$ | $11/100$ | $413/100$ | $43/2500$ | $39$ ($24/15$) | $1$ |
| 10 | $[17/100, 43/250]$ | $37/20$ | $13/20$ | $59/50$ | $27/250$ | $839/200$ | $211/10000$ | $32$ ($18/14$) | $1$ |
| 11 | $[43/250, 177/1000]$ | $41/20$ | $9/20$ | $59/50$ | $14/125$ | $843/200$ | $1/40$ | $35$ ($20/15$) | $1$ |
| 12 | $[177/1000, 93/500]$ | $11/5$ | $2/5$ | $6/5$ | $14/125$ | $217/50$ | $87/2500$ | $24$ ($12/12$) | $1$ |
| 13 | $[93/500, 199/1000]$ | $3$ | $1/2$ | $121/100$ | $57/500$ | $102/25$ | $53/1000$ | $29$ ($15/14$) | $1$ |
| 14 | $[199/1000, 27/125]$ | $4$ | $9/20$ | $5/4$ | $29/250$ | $627/200$ | $809/10000$ | $39$ ($21/18$) | $1$ |

: The 14 intervals of Lemma 12, copied from `verify/cert_green12_4of39.json`. All use $(d, \eta) = (13/20, 4/5)$, so $c = 77/20$, $\gamma = 9/4$, $L_b = 3201/1280$, $A_b = 289/225$, $B_b = 1067/960$. Columns: Region-A boxes (Mode C / Mode U) and Region-B boxes. In total 460 Region-A boxes (255 C, 205 U), 14 Region-B boxes and 649 one-variable Bernstein pieces for the instances of Lemma 3(2).

## 3. The sparse range: proof of Theorem 3

Throughout this section $H$ is a simple bipartite graph with parts $X, Y$ of size $N$ in which every vertex has degree $m \ge 1$. Put $C := N/m$ and $W(a, b) := C\cdot\mathbf{1}[a \sim b]$, so all row and column means of $W$ are one. Let $\pi(a, b) := W(a, b)/N^2$, the uniform law on the $Nm$ edges (*rungs*), and let $T$ have kernel $T((a, b), (c, d)) = W(a, d)W(c, b)$ on $L^2(\pi)$; put $h := T\mathbf{1}$, $D := \operatorname{diag}(h)$, $m_k := \mathbb{E}_\pi h^k$, $y := \mathbb{E}_\pi h$, $t := \operatorname{tr}T^5$, $K_i := T^3(i, i)$.

**Lemma 13 (Count and trace bound).** *(1) $t = N^5L(H)/m^{15}$. (2) For every rung $i$, $0 \le h(i) \le C$ and $T^2(i, i) = C^2h(i)$. (3) For $a \in \mathbb{R}$ and $b \ge 0$, with $\beta(h) := 768abh^2 - 144bh^3 - (384a^2b + 144b^2)h - C^2h^4$,*
$$108\,t \ \ge\ \mathbb{E}_\pi\bigl[\beta(h(i)) + 9h(i)^2K_i\bigr]. \tag{3.1}$$

*Proof.* (1) Expanding the trace with $i_k = (a_k, b_k)$ gives $t = N^{-10}\sum_{a \in X^5, b \in Y^5}\prod_kW(a_k, b_k)W(a_k, b_{k+1})W(a_{k+1}, b_k)$; each of the $15$ factors is $C$ on edges and $0$ otherwise, and with $x_i = a_i$, $y_j = b_{j-1}$ the conditions become $x_i \sim y_{i+d}$, $d \in \{0, 1, 2\}$. So $t = C^{15}N^{-10}L(H)$. (2) $h(i)$ is the mean of the local matrix in Lemma 14, whose entries lie in $\{0, C\}$. For $i = (a_0, b_0)$, $T^2(i, i) = \mathbb{E}_{c,d}W(c, d)W(a_0, d)^2W(c, b_0)^2 = C^2h(i)$ since $W^2 = CW$; here simplicity is used. (3) Lemma 3(1) holds for every nonnegative $W$ (its proof uses only the rectangle measure), so $S = T + D/3 \succeq 0$. Take $r = 0$, $J = T^2 - DT/6$. The trace identity of Lemma 3(2) at $r = 0$ and $\operatorname{tr}(DTDT^2) \le \operatorname{tr}(D^2T^3)$ give $t \ge \operatorname{tr}(J^*SJ) + \frac1{12}\operatorname{tr}(D^2T^3) - \frac1{108}\operatorname{tr}(D^3T^2)$, and (2.3) at $r = 0$ gives $\operatorname{tr}(J^*SJ) \ge \frac{64ab}{9}m_2 - \frac{4b}{3}m_3 - (\frac{32a^2b}{9} + \frac{4b^2}{3})y$. With $\operatorname{tr}(D^kT^j) = \mathbb{E}_\pi h^kT^j(i, i)$ and (2), multiplying by $108$ gives (3.1). $\square$

**Lemma 14 (Local four-cycle bound).** *Let $m \ge 3$. For a rung $i$, with $h = h(i)$, put $P := C^2/m + (h - C/m)^2/(1 - 1/m)$ and $F := m^2P - 3Cmh + 2C^2$. Then $F > 0$ and*
$$K_i \ \ge\ \kappa(h) := \frac{3mC^2P - 2C^4 + F^2/((m - 1)(m - 2))}{m^2}. \tag{3.2}$$

*Proof.* Let $i = (a_0, b_0)$ and restrict $W$ to the rows adjacent to $b_0$ and the columns adjacent to $a_0$, an $m \times m$ matrix $\Lambda$ with entries in $\{0, C\}$. For uniform local indices, $h = \mathbb{E}_{c,d}\Lambda(c, d)$ and $K_i = \mathbb{E}_{c,e}g(c, e)^2$ with $g(c, e) := \mathbb{E}_d\Lambda(c, d)\Lambda(e, d)$: in $T^3(i, i)$ the four factors incident with $a_0, b_0$ restrict the indices and contribute $C^4$, and $C^4m^4/N^4 = 1$. The row $a_0$ and the column $b_0$ of $\Lambda$ are constant $C$. By Cauchy–Schwarz on the other $m - 1$ rows, the mean square of the row means is at least $P$, and likewise for the column means. Since $\Lambda^2 = C\Lambda$ entrywise, the diagonal, the row $a_0$ and the column $a_0$ of $g$ have the matching entries $C\rho(c)$ ($\rho$ the row means) and meet only at $(a_0, a_0)$, where $g = C^2$; these $3m - 2$ entries have sum $3Cmh - 2C^2$ and sum of squares at least $3mC^2P - 2C^4$. All $m^2$ entries of $g$ sum to $m^2$ times the mean square of the column means, so the other $(m - 1)(m - 2)$ entries have sum $F_* \ge F$. With $w := mh/C - 1$, $F/C^2 = (m - 1) - 3w + \frac{m}{m - 1}w^2 \ge (m - 1)(1 - \frac{9}{4m}) > 0$. Cauchy–Schwarz on the remaining entries gives their sum of squares at least $F_*^2/((m - 1)(m - 2)) \ge F^2/((m - 1)(m - 2))$, and $K_i = m^{-2}\sum_{c,e}g(c, e)^2$. $\square$

**Lemma 15 (Integer codegree bound).** *Let $N > 1$ and write $m(m - 1) = q(N - 1) + d$ with integers $q \ge 0$, $0 \le d < N - 1$. Then*
$$y \ \ge\ Y := \frac{N}{m^4}\bigl[m^2 + (N - 1 - d)q^2 + d(q + 1)^2\bigr] = 1 + \frac{(C - 1)^2}{N - 1} + \frac{N\,d(N - 1 - d)}{(N - 1)m^4}. \tag{3.3}$$

*Proof.* Let $r_{ac}$ be the number of common neighbours of $a, c \in X$. Expanding, $y = \mathbb{E}_{a,c}(\mathbb{E}_bW(a, b)W(c, b))^2 = m^{-4}\sum_{a,c}r_{ac}^2$. For fixed $a$, $r_{aa} = m$ (simplicity) and $\sum_cr_{ac} = m^2$ (column regularity). The $N - 1$ off-diagonal counts are nonnegative integers with sum $m(m - 1)$; if two differ by at least two, moving one unit from the larger to the smaller decreases the sum of squares, so the sum of squares is least when they differ by at most one, which gives the bracket. The second form follows by expanding. $\square$

**Lemma 16 (Star count).** *$L(H) \ge Nm^5$. Hence $m^{15} \le N^5L(H)$ whenever $m^5 \le N^3$.*

*Proof.* The tuples with $x_1 = \dots = x_5$ and each $y_j$ a neighbour of that vertex satisfy all conditions; there are $Nm^5$ of them, and $N^5\cdot Nm^5 \ge m^{15}$ when $m^{10} \le N^6$. $\square$

| Range of $C = N/m$ | $a$ | $b$ | $s$ | Pairs |
|:---|---:|---:|---:|---:|
| $39/4 < C \le 10$ | $11/10$ | $1$ | $515$ | 719 |
| $10 < C \le 11$ | $23/20$ | $11/10$ | $585$ | 2325 |
| $11 < C$ | $13/10$ | $5/4$ | $825$ | 3317 |

: The three parameter rows of Proposition 17 and the number of sparse pairs in each.

**Proposition 17 (Three rows).** *For every pair of integers with $1 \le m \le N \le 800$, $39m < 4N$ and $m^5 > N^3$ (there are 6361 such pairs, all with $31 \le m \le 82$ and $N \ge 303$), the row of Table 3 for $C = N/m$ satisfies*
$$B(h) := \beta(h) + 9h^2\kappa(h) - \tfrac{1081}{10} - s(h - Y) \ >\ 0 \qquad (0 \le h \le C). \tag{3.4}$$

*Proof (computer-assisted).* Two independent exact programs prove (3.4) for each pair. `verify/sparse_bernstein.py` substitutes $h = Cz$, writes $B$ in the degree-six Bernstein basis on $[0, 1]$ with integer coefficients (after clearing a common positive denominator), and bisects at midpoints by the de Casteljau scheme until every coefficient is positive; the 6361 tests end in 26031 positive pieces, of depth at most 7. Since the Bernstein basis functions are nonnegative and sum to one, positive coefficients prove positivity. `verify/sparse_sturm.py` forms $B(h)/108$ in $\mathbb{Q}[h]$ from (3.1)–(3.3), with $Y$ in its second form in (3.3), checks that it is positive at $0$ and at $C$, and checks that the Sturm sequence has the same number of sign changes at both ends (refusing a common factor), so that $B$ has no root in $[0, C]$; it also checks $F > 0$ on $[0, C]$. Both programs use exact integer or rational arithmetic only. $\square$

*Proof of Theorem 3.* If $m^5 \le N^3$, Lemma 16 applies. Otherwise $(N, m)$ is one of the pairs of Proposition 17, so $m \ge 31 \ge 3$ and $N > 1$. By Lemmas 13–15, every rung has $0 \le h(i) \le C$ and $K_i \ge \kappa(h(i))$, and $9h^2 \ge 0$, so (3.1) and (3.4) give
$$108\,t \ \ge\ \mathbb{E}_\pi\bigl[\beta(h(i)) + 9h(i)^2\kappa(h(i))\bigr] \ >\ \tfrac{1081}{10} + s(y - Y) \ \ge\ \tfrac{1081}{10},$$
since $s > 0$ and $y \ge Y$. Hence $t > 1081/1080$, and Lemma 13(1) gives the claim. $\square$

### 3.1 Limits of the sparse method

The program `verify/sparse_limits.py` records three limits of this particular test; none of them is a counterexample to (1.1).

* *The density threshold matters.* At the orders $789 \le N \le 800$ the cutoff $2/19$ would leave $345$ pairs with $19m < 2N$ and $m^5 > N^3$; the three rows fail at exactly $14$ of them, namely $(N, 83)$ for $789 \le N \le 800$ and $(799, 84)$, $(800, 84)$, each with an explicit rational point where $B < 0$. All $14$ have $39m \ge 4N$ and are covered by Theorem 1. Over all $N \le 800$, 854 pairs have $4/39 \le m/N < 2/19$.
* *The integer bound matters.* At $(800, 82)$, replacing $Y$ of (3.3) by the continuous bound $1 + (C - 1)^2/(N - 1)$ ([Pul, Lemma 11(i)]) makes $B$ negative at $h/C = 7/64$.
* *The order $800$ is where these rows stop.* At $(801, 80)$, which has $39m < 4N$ and $m^5 > N^3$, the first row gives $B < 0$ at $h/C = 13/128$. Other parameters, a positive shift $r$, or per-interval certificates as in [Pul] may reach further; we have not tried.

## 4. Map of the proof

| Step | Feeds | Source |
|:---|:---|:---|
| Lemma 1: rung operator, $m_1 = 1 + x$, $r_h \ge 0$ | all of §2 | Fourier analysis; as in [Liu, $2/19$ note, §§1, 3, 4] |
| Lemma 2: fold, local bounds | Lemma 3 | [Liu, $2/19$ note, §1] |
| Lemma 3(1): $T + D/3 \succeq 0$ | Lemmas 3, 5, 13 | [PW, Thm. 3.1] |
| Lemma 3(2): shifted test with variance and third moment | Lemmas 10, 12 | [Liu, $2/19$ note, §2] (variance term); third-moment term new here |
| Lemma 4: positive spectral tests | Lemmas 11, 12 | [Liu, $2/19$ note, §3] |
| Lemma 5: tilted zero mode | Lemma 12 | new here |
| Lemma 6(1); (3): identities; Mode U | Lemma 12 | [Liu, $2/19$ note, §3] |
| Lemma 6(2), (4): symmetrized $\lvert R_h\rvert$, Mode C | Lemma 12 | (2) new here; (4) tangent at $\eta_0u_h$ in place of the tangent at $u_h(1 + u_h)$ of [Liu, $4/35$ note, §4] |
| Lemma 7: momentum blocks, eq. (2.7) | Lemmas 11, 12 | block structure as in [Liu, $2/19$ note, §4]; expansion (2.7) new here |
| Lemma 8(1); (2)–(3) | Lemmas 11, 12 | [Liu, $2/19$ note, §4]; parametrization new here |
| Lemma 9: second block, two-sided shift | Lemmas 11, 12 | [Liu, $2/19$ note, §5], general parameters here |
| Lemmas 10–12 and the certificate | Theorem 1 | new here; three exact programs |
| Lemma 13: count, trace bound at $r = 0$ | Theorem 3 | [Pul, §2] at shift zero |
| Lemma 14: local bound (3.2) | Theorem 3 | [Pul, Lemma 10(ii)]; $F > 0$ shown here |
| Lemma 15: integer codegree bound | Theorem 3 | new here (Cayley case: [Pul, Lemma 11(ii)]) |
| Lemma 16: star count | Theorem 3 | elementary ([Pul, Lemma 12]) |
| Proposition 17: three rows | Theorem 3 | new here; two exact programs |
| Corollaries 2, 4 | — | Theorems 1, 3 |

: Map of the proof: each step, what it feeds, and its source.

## 5. Verification

The archive contains the certificate `verify/cert_green12_4of39.json` and seven programs in `verify/`. All Python programs use the standard library only and refuse to run under `python -O` (their checks are assertions). Every certificate check and every check of Proposition 17 is in exact integer or rational arithmetic; the numerical tests of Lemmas 1–9 on small groups in `density_cleanroom.py` use floating point with tolerances and are sanity checks only.

* `density_check.py` (program 1) checks the algebraic identities used in Lemmas 3, 5, 7, 8 and 9 in exact rational arithmetic, the count $L$ against $\operatorname{tr}T^5$ and the orthogonality of Lemma 5 on small groups, and every part of the certificate: Lemma 10 (the 649 one-variable Bernstein pieces of all instances of Lemma 3(2) are counted together), Lemma 11, and for Lemma 12 the tiling of $[11/100, 27/125]$, the instances `sec2_V0` and `sec2_coupled` at both anchors, $c_* \ge 0$, the cover of both regions by the boxes (exact sweep line), and the three-variable Bernstein coefficients of both polynomials on every box. It rejects 11 corrupted certificates, each with its expected error.
* `run_cpp.sh` compiles `density_check.cpp` (program 2, C++17 with GMP rationals, `-O3 -Wall -Wextra -Werror`) and runs it on the certificate; it parses the file with an integer-only parser and repeats all certificate checks independently; 3 corrupted certificates are rejected with exit code 1.
* `density_cleanroom.py` (program 3) was written separately from the prose of Section 2 and shares no code with programs 1, 2 or the generator; it rechecks the certificate (with a grid-cell cover check in place of the sweep line), tests Lemmas 1–9 numerically on non-symmetric functions on $\mathbb{Z}_5$, $\mathbb{Z}_7$, $\mathbb{Z}_9$, $\mathbb{Z}_2^3$, and rejects 11 corruptions.
* `sparse_bernstein.py` and `sparse_sturm.py` are the two programs of Proposition 17. The first also checks the partition of all 321200 pairs $(N, m)$, $1 \le N \le 800$, $0 \le m \le N$, into 800 with $m = 0$, 287948 with $39m \ge 4N$, 26091 with $0 < 39m < 4N$ and $m^5 \le N^3$, and the 6361 sparse pairs (319 of them with $789 \le N \le 800$).
* `sparse_limits.py` checks the statements of Section 3.1.
* `stress.py` tries to break the results: it recomputes $L$ from its definition by a transfer count and checks (1.1) on 231 subsets (all subsets of all abelian groups of order at most $6$, and seeded random subsets of the groups of order $7$ to $10$); it checks Lemma 13(1), (2), the trace bound (3.1), (3.2) and (3.3) exactly on 13 hosts, 8 of them regular bipartite graphs that are not Cayley sum graphs; it checks $t(f) \ge 1$ exactly for 12 random rational $f : \mathbb{Z}_n \to [0, 39/4]$ of mean one, $n \le 5$; it recounts the pairs by a second route; and it rejects 6 further mutations (three density certificates; $1081/10$ raised to $1082/10$ at $(800, 80)$; (3.2) without its $F^2$ term at $(800, 82)$; the row of $C \le 10$ used at $(800, 72)$).

In total 31 corrupted inputs are rejected. From a fresh unzip, in `verify/`:

```
python3 density_check.py
bash run_cpp.sh
python3 density_cleanroom.py
python3 sparse_bernstein.py && python3 sparse_bernstein.py --base
python3 sparse_sturm.py
python3 sparse_limits.py
python3 stress.py
```

Each run takes under one minute (observed 0.2–6 s each) on an Apple M5 Max laptop (arm64, macOS), Python 3.15.3, Apple clang 21.0.0, GMP 6. The expected key lines are listed in the archive README and the logs of these runs are in `logs/`. The program that produced the certificate is `generator/generate_cert.py`; it uses numpy and scipy only as a search oracle and is not needed for checking. Rerun with Python 3.12.13, numpy 2.5.5, scipy 1.18.1 it reproduced the certificate byte for byte in 166 s (`logs/generator_run.log`).

What the programs do not check: the operator inequalities and reductions of Lemmas 1–9 and 13–16 are proved on paper; the programs test them numerically or symbolically on small cases only. The programs verify the finite polynomial and covering statements of Lemmas 10–12 and Proposition 17 exactly.

## 6. Scope and limits

* Corollary 2 covers densities at least $4/39$ in every finite abelian group; Corollary 4 covers every subset when $|G| \le 800$. Problem 12 remains open for sets of density below $4/39$ in groups of order larger than $800$. At $(801, 80)$ the method of Section 3 with the same rows fails (Section 3.1); we do not know whether (1.1) holds for all abelian groups of order $801$ by other means.
* Theorem 1 uses Fourier analysis on $G$ (Lemmas 1 and 5–9) and does not apply to general bipartite graphs. Theorem 3 needs every vertex of both parts to have degree $m$ and both parts to have size $N$.
* No equality case is classified, except that $t(1) = 1$.
* The proofs of Sections 2 and 3 are on paper. They were checked by AI referees, not by a human expert, and are not formalized. The finite certificates are checked by three (Theorem 1) and two (Theorem 3) independent exact programs.
* Liu's results are cited from the README and notes of [Liu] at commit `44746c0`; we did not build Liu's Lean projects. Yu's thresholds [Yu1], [Yu2] are given as stated in the record titles; those papers were not read. Sidorenko's paper [Sid93] was not read; it is cited as in [PW].

## AI disclosure

Text and code were produced with substantial help from AI systems; the author directed the work. Program 3 (`density_cleanroom.py`) and an independent reading of the proofs were produced by separate AI agents that did not write the main proof.

## References

[Dav] Cinna Davis and contributors, *Green 12 and the ten-vertex Möbius ladder*, GitHub repository `1337isnot1337/solved-conjectures`, directory `results/green-12-abelian-mobius-ladder`, commit `8effb73c18aeef122c8f6f7c22dc1aed16ffa7bd` (12 December 2026); file cited: `QUARTER.md`. <https://github.com/1337isnot1337/solved-conjectures/tree/8effb73c18aeef122c8f6f7c22dc1aed16ffa7bd/results/green-12-abelian-mobius-ladder>

[Gre] Ben Green, *100 open problems*, manuscript, version of 30 January 2026, Problem 12, p. 9. <https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf>

[Liu] Gary Haoyu Liu, *Green #12: machine-checked partial results*, GitHub repository `GaryHaoyuLiu/green-12`, commit `44746c01779e37bc6073c5ad88e73d5c6dc2fb18` (17 December 2026); files cited: `README.md`, `research/green-2of19.md` (the $2/19$ note), `research/green-4of35.md` (the $4/35$ note). <https://github.com/GaryHaoyuLiu/green-12/tree/44746c01779e37bc6073c5ad88e73d5c6dc2fb18>

[PW] Qian Peng and Peiwei Wu, *Operator positivity, fourth-moment and density bounds, and bridge inequalities for Sidorenko's conjecture on odd Möbius ladders*, Zenodo preprint, version 1.0.0, 10 December 2026. doi:10.5281/zenodo.25032663

[Pul] Aditya Reddy Pullagurla, *Green's Problem 12 on Möbius-ladder counts holds for sets of density below 2/19 in abelian groups of order at most 788 (computer-assisted)*, Zenodo preprint, version 1, 20 December 2026. doi:10.5281/zenodo.25425806

[Sid93] Alexander Sidorenko, *A correlation inequality for bipartite graphs*, Graphs and Combinatorics 9 (1993), 201–204. doi:10.1007/BF02988307 (cited as in [PW]; not read)

[Yu1] Yi Yu, *Green's Problem 12 Holds for Densities at Least 10/17: Green's Problem 12: A Four-Cycle Remainder for the Möbius Ladder at Density at Least 10/17*, Zenodo preprint, 2 December 2026. doi:10.5281/zenodo.24740272

[Yu2] Yi Yu, *Ben Green's Open Problem 12 Holds When $\alpha \ge 9/20$ or $(1+Q)^7 \ge \alpha^{-4}$: Green's Open Problem 12: A Density Threshold and a Fourier Criterion for the Möbius Ladder*, Zenodo preprint, 6 December 2026. doi:10.5281/zenodo.24894846
