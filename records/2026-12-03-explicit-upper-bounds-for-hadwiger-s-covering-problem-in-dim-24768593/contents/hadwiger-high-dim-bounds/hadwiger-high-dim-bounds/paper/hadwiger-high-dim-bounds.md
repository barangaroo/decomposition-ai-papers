---
title: "Explicit upper bounds for Hadwiger's covering problem in dimensions $5$ to $15$ and $20$ (Lean 4 verified)"
author: "Aditya Reddy Pullagurla (decomposition.ai)"
date: "3 December 2026, version 2 · Zenodo record 24768593 · Preprint, not peer reviewed"
geometry: margin=2.6cm
fontsize: 11pt
header-includes:
  - \usepackage{amsmath,amssymb}
  - \newcommand{\ind}{\mathbf{1}}
  - \newcommand{\intr}{\operatorname{int}}
  - \newcommand{\cl}{\operatorname{cl}}
  - \AtBeginDocument{\renewcommand{\setminus}{\mathbin{\backslash}}}
---

# Abstract

Let $H_d$ be the largest number of smaller positive homothets needed to cover a convex body in $\mathbb{R}^d$, and $H_d^s$ the same quantity for centrally symmetric bodies. We prove three results.
(i) For centrally symmetric bodies, a random-covering argument with opposite pairs of light sources (in the line of Rogers' random covering method) gives $H_n^s \le 15{,}762$, $36{,}632$, $83{,}756$, $188{,}998$, $421{,}880$, $933{,}202$, $2{,}048{,}398$ for $n = 9, \dots, 15$ and $H_{20}^s \le 95{,}933{,}710$, and asymptotically $H_n^s \le 2^n\big(n\ln n + n\ln\ln n + (1-\ln 2)n + O(n\ln\ln n/\ln n)\big)$.
(ii) For general convex bodies we give a sharpened constant in Gorodzha's method (arXiv:2609.23913): using his overlap-energy covering measure together with a thin-shell packing step, we obtain $H_5 \le 614$, $H_6 \le 1{,}570$, $H_7 \le 3{,}849$, $H_8 \le 9{,}156$, $H_9 \le 21{,}302$, $H_{10} \le 48{,}714$ (values up to $d = 15$ and $d = 20$ in Table 2), and asymptotically $H_d \le 2^d(d\ln d + d\ln\ln d + d + O(d\ln\ln d/\ln d))$; the rate $2^d d\ln d$ is Gorodzha's.
(iii) For every $n \ge 2$ and every centrally symmetric convex body $K \subset \mathbb{R}^n$, $c_\pm(K) \le 3^n - 3$ (Theorem 1), by a packing and parity argument; this is only $2$ below the known bound $3^n - 1$, and gives $H_n^s \le 240$, $726$, $2{,}184$, $6{,}558$ for $n = 5, \dots, 8$.
The proofs are given by hand and are formally verified in Lean 4 (v4.33.1, with Mathlib v4.33.1): Theorems 1, 2' and 3', Corollaries 2A and 3A (each with an explicit constant chosen in the proof) and all $24$ explicit values (Section 6). The formal statements use only standard Mathlib definitions, and the proofs depend only on the axioms `propext`, `Classical.choice` and `Quot.sound`. The formal proof of Theorem 3 uses a finite-set version of Gorodzha's overlap-energy lemma that is proved in the Lean files. A Python script (standard library only) also evaluates the theorem formulas at the stated parameters in exact rational arithmetic with outward rounding. Specialists have not reviewed this note.

*Version 2.* Adds the Lean 4 formalization (Section 6); Remark 1 of version 1 (stated for non-parallelotopes) becomes Theorem 1 for all centrally symmetric bodies, with a proof route that does not use Groemer's theorem; adds the finite-set Lemma 5.2'; updates the Scope section. The numerical bounds are the same as in version 1 (doi:10.5281/zenodo.24763658).

# 1. Definitions and results

A convex body is a compact convex set $K \subset \mathbb{R}^d$ with nonempty interior. Let $c(K)$ be the least $m$ such that $K$ is covered by $m$ translates of $\lambda K$ for some $\lambda \in (0,1)$. By Boltyanski (1960) and Gohberg–Markus (1960), $c(K)$ equals the illumination number: the least number of directions $v_1, \dots, v_m$ such that every $x \in \partial K$ satisfies $x + t v_i \in \intr K$ for some $i$ and some $t > 0$. Put $H_d = \max_K c(K)$ and $H_d^s = \max_{K=-K} c(K)$. Hadwiger's covering conjecture states $H_d = 2^d$; it is open for $d \ge 4$.

For $K = -K$, let $c_\pm(K)$ be the least $2m$ such that $m$ opposite pairs $\pm v_1, \dots, \pm v_m$ illuminate $\partial K$. Then $c(K) \le c_\pm(K)$. We write $\|\cdot\|_K$ for the norm with unit ball $K$, and $|\cdot|$ for volume.

**Theorem 1** (centrally symmetric bodies, all dimensions). *For every $n \ge 2$ and every centrally symmetric convex body $K \subset \mathbb{R}^n$, $c(K) \le c_\pm(K) \le 3^n - 3$.* This lowers the bound $3^n - 1$ (Section 2) by only $2$ and gives $H_n^s \le 240, 726, 2{,}184, 6{,}558$ for $n = 5, 6, 7, 8$.

**Theorem 2** (centrally symmetric bodies). *For $n \in \{9, \dots, 15, 20\}$ and every centrally symmetric convex body $K \subset \mathbb{R}^n$, $c(K) \le c_\pm(K) \le B_n$ with $B_n$ given in Table 1.* The general statement is Theorem 2' in Section 4, and the asymptotic form is Corollary 2A.

**Theorem 3** (general bodies). *For $d \in \{5, \dots, 15, 20\}$, $H_d \le B_d$ with $B_d$ given in Table 2.* The general statement is Theorem 3' in Section 5, and the asymptotic form is Corollary 3A.

**Table 1.** Upper bounds on $H_n^s$. Zong: $3^n - 1$. ABP: Table 2 of Arman–Bondarenko–Prymak [ABP] for $n \le 14$; for $n = 15, 20$ (not tabulated there) our numerical evaluation of their optimised Rogers bound $H_n^s \le 2^n \min_{x \in (0,1/n)} (1+x)^n(1 - n\ln x)$ (Proposition 7 of arXiv:2404.00547 v1).

| $n$ | $3^n-1$ | ABP | strongest of these | this note | difference | source |
|---:|---:|---:|---:|---:|---:|:---|
| 5 | 242 | 305 | 242 | 240 | $-2$ | Thm 1 |
| 6 | 728 | 1,292 | 728 | 726 | $-2$ | Thm 1 |
| 7 | 2,186 | 3,954 | 2,186 | 2,184 | $-2$ | Thm 1 |
| 8 | 6,560 | 9,370 | 6,560 | 6,558 | $-2$ | Thm 1 |
| 9 | 19,682 | 21,738 | 19,682 | 15,762 | $-3{,}920$ | Thm 2 |
| 10 | 59,048 | 49,608 | 49,608 | 36,632 | $-12{,}976$ | Thm 2 |
| 11 | 177,146 | 111,721 | 111,721 | 83,756 | $-27{,}965$ | Thm 2 |
| 12 | 531,440 | 248,895 | 248,895 | 188,998 | $-59{,}897$ | Thm 2 |
| 13 | 1,594,322 | 549,506 | 549,506 | 421,880 | $-127{,}626$ | Thm 2 |
| 14 | 4,782,968 | 1,203,936 | 1,203,936 | 933,202 | $-270{,}734$ | Thm 2 |
| 15 | 14,348,906 | 2,620,485 | 2,620,485 | 2,048,398 | $-572{,}087$ | Thm 2 |
| 20 | 3,486,784,400 | 119,014,751 | 119,014,751 | 95,933,710 | $-23{,}081{,}041$ | Thm 2 |

**Table 2.** Upper bounds on $H_d$. ABP: Table 1 of [ABP]. Column G3: our optimisation of Gorodzha's Prop. 3 over $\delta$, that is $1 + \lceil \min_{\delta} d((2-2\delta)/(1-2\delta))^d \ln(4/\delta + 2) \rceil$, computed by us (Gorodzha gives no numerical table; 50-digit decimal golden-section search, confirmed by a grid scan for $d = 5, 6, 10, 20$; not a certified minimum).

| $d$ | ABP | G3 (our optimisation of Gorodzha's Prop. 3 over $\delta$) | Theorem 3 | difference to G3 |
|---:|---:|---:|---:|---:|
| 5 | 933 | 917 | 614 | $-303$ |
| 6 | 6,137 | 2,277 | 1,570 | $-707$ |
| 7 | 41,377 | 5,469 | 3,849 | $-1{,}620$ |
| 8 | 284,096 | 12,811 | 9,156 | $-3{,}655$ |
| 9 | 2,064,332 | 29,448 | 21,302 | $-8{,}146$ |
| 10 | 8,950,599 | 66,680 | 48,714 | $-17{,}966$ |
| 11 | 38,482,394 | 149,171 | 109,892 | $-39{,}279$ |
| 12 | 164,319,569 | 330,399 | 245,151 | $-85{,}248$ |
| 13 | 697,656,132 | 725,703 | 541,853 | $-183{,}850$ |
| 14 | 2,947,865,482 | 1,582,675 | 1,188,317 | $-394{,}358$ |
| 15 | — | 3,430,594 | 2,588,662 | $-841{,}932$ |
| 20 | — | 153,331,884 | 117,919,709 | $-35{,}412{,}175$ |

In $d = 4$ the formula of Theorem 3' gives $225$, larger than $H_4 \le 96$ of Prymak–Shepelska [PS]; in $d = 3$, $H_3 = 8$ was proved by Aiger, Har-Peled and Žužić [AHZ] (preprint). For $5 \le n \le 8$ the formula of Theorem 2' gives values above $3^n - 3$, so Theorem 1 is the smaller bound there.

# 2. Prior work

*General bounds.* Rogers [R57] bounded the translative covering density, $\theta(L) \le n\ln n + n\ln\ln n + 5n$, by a random-covering argument; G. Fejes Tóth [FT09] improved the last term to $n + o(n)$. Rogers and Zong [RZ97] proved $N(K, L) \le \frac{|K-L|}{|L|}\theta(L)$. Taking $L = (1-\varepsilon)K$ gives $H_n^s \le 2^n n(\ln n + \ln\ln n + 5)$ (as stated in [ABP]); combining [RZ97] with [FT09] in the same way gives $H_n^s \le 2^n(n\ln n + n\ln\ln n + n + o(n))$. Livshyts and Tikhomirov [LT18] gave a random model for illumination that recovers Rogers' bounds. For general bodies, Huang, Slomka, Tkocz and Vritsiou [HSTV22] and Campos, van Hintum, Morris and Tiba [CHMT24] obtained bounds of the form $4^d e^{-o(d)}$. Gorodzha [G26] (unrefereed preprint, September 2026) proved $H_d \le 2^d(d\ln d + d\ln\ln d + O(d))$ (his Theorem 2) via an overlap-energy covering measure (his Proposition 1), and the explicit bound $N(K,(1-\delta)K) \le 1 + \lceil d((2-2\delta)/(1-2\delta))^d \ln(4/\delta+2)\rceil$ (his Proposition 3, obtained with a greedy covering argument on a finite net). He gives no numerical table and no explicit constant in the $O(d)$ term.

*Small dimensions.* Arman, Bondarenko and Prymak [ABP] (arXiv 2024; Canad. Math. Bull. 2025) gave $H_5 \le 933$, $H_6 \le 6137$, $H_7 \le 41377$, $H_8 \le 284096$, $H_4^s \le 72$, $H_5^s \le 305$, $H_6^s \le 1292$, and Tables 1–2 of best known bounds for $n \le 14$. For centrally symmetric $K$, the chain $c(K) \le \beta(K)$ (Zong [Z95], blocking number; stated in the survey of Bezdek and Khan [BK], Section 3.3) together with $\beta(K) \le \tau(K) \le 3^n - 1$ (Hadwiger's bound on the translative kissing number $\tau$) gives $c(K) \le 3^n - 1$, which is smaller than the entries of Table 2 of [ABP] for $5 \le n \le 9$. Groemer [Gr61] showed that $\tau(K) = 3^n - 1$ only for parallelotopes. Lassak [L84] proved $H_3^s = 8$.

*Lineage of Theorem 2.* Theorem 2' uses Rogers' random-covering idea [R57]: random translates cover most of a thin shell, and the uncovered part is handled by a maximal packing. Similar random arguments appear in Naszódi [N16] (covering via fractional covers) and Livshyts–Tikhomirov [LT18]. Our change is to sample light sources in opposite pairs, which doubles the hit probability per pair in the shell (the two events are disjoint, Step 3 below), and to count only the shell. We checked whether the coefficient $1 - \ln 2$ in Corollary 2A is already implied in G. Fejes Tóth [FT09] (main theorem: $\theta(K) \le n\ln n + n\ln\ln n + n + o(n)$, which yields coefficient $1$ through [RZ97]), Naszódi [N16] (arXiv source read; Rogers-type density bounds with coefficient $5$), Livshyts–Tikhomirov [LT18] (coefficient $5$ for symmetric bodies) and [ABP] (Proposition 7, coefficient $1$). We found no earlier bound of the form $2^n(n\ln n + n\ln\ln n + cn)$ with $c < 1$ for $H_n^s$ in these sources, nor in an arXiv listing search for "Hadwiger" with "covering" or "illumination" and an OpenAlex title search (searched 2026-12-03). We could read only the bibliographic record of Naszódi's Positivity paper [N10], not its text. This is not a claim of priority.

*Theorem 3 and Gorodzha's method.* Theorem 3' is a sharpened constant in Gorodzha's method. It uses his covering measure (Proposition 1 of [G26], Lemma 5.2 here) and replaces his net-and-greedy step by random sampling from that measure plus a packing of the uncovered part of a thin shell by translates of the symmetric core $K \cap (-K)$ (Stein [St56]). The rate $2^d d\ln d$ is Gorodzha's; our contribution is the explicit values in Table 2 and the linear coefficient $1$ in Corollary 3A. Gorodzha's Theorem 2 has an unspecified $O(d)$ term; inserting $\delta$ into his Proposition 3 and optimising (our analysis, Section 5) gives linear coefficient at least $1 + 2\ln 2$ for that explicit bound, a constant that does not appear in [G26].

# 3. Theorem 1

We first give a short proof that uses Groemer's theorem [Gr61], and then the proof that is formalized, which does not use it.

**Lemma 3.1.** *Let $K = \operatorname{conv} E$ with $E$ finite, $E = -E$, $0 \in \intr K$ and $0 \notin E$. Then the $|E|/2$ opposite pairs $\pm e$ ($e \in E$) illuminate $\partial K$.*

*Proof.* For $x \in \partial K$ write $x = \sum_{e} \lambda_e e$ as a convex combination and pick $e$ with $\lambda_e > 0$. Then $x - \lambda_e e = \sum_{e' \ne e} \lambda_{e'} e' \in (1 - \lambda_e)K \subseteq \intr K$ (for $\lambda_e = 1$ this point is $0$), so the direction $-e$ illuminates $x$. $\square$

*Proof of Theorem 1 using Groemer.* If $K$ is a parallelotope, Lemma 3.1 applied to its $2^n$ vertices gives $c_\pm(K) \le 2^n \le 3^n - 3$ for $n \ge 2$. Otherwise let $K = -K$ be a non-parallelotope. Consider centrally symmetric sets $X = -X \subseteq \partial K$ that are $1$-separated: $\|x - y\|_K \ge 1$ for distinct $x, y \in X$. The open sets $x + \frac12\intr K$, $x \in X$, are pairwise disjoint and lie in $\frac32 K \setminus \frac12 K$, so $|X| \le 3^n - 1$; hence a maximal such $X = \{\pm z_1, \dots, \pm z_m\}$ exists. For $u \in \partial K$, maximality (with $X = -X$ and $\|u - (-u)\|_K = 2$) gives $x \in X$ with $u - x \in \intr K$; then $u + s(-x) = (1-s)u + s(u-x) \in \intr K$ for $s \in (0,1)$, so $-x$ illuminates $u$. The directions $\{-x : x \in X\}$ form $m$ opposite pairs, so $c_\pm(K) \le 2m$. The translates $x + \frac12 K$ ($x \in X$) touch $\frac12 K$ and have pairwise disjoint interiors, so $2m \le \tau(K)$. By Groemer [Gr61], $\tau(K) \le 3^n - 2$ for non-parallelotopes. Since $2m$ is even and $3^n - 2$ is odd, $c_\pm(K) \le 3^n - 3$. $\square$

*Proof of Theorem 1 without Groemer (the formalized proof).* Take a maximal $X$ as above, so $c_\pm(K) \le |X| \le 3^n - 1$ and $|X|$ is even. If $|X| < 3^n - 1$, then $|X| \le 3^n - 3$. Suppose $|X| = 3^n - 1$. The $3^n$ sets $x + \frac12 K$, $x \in \{0\} \cup X$, lie in $\frac32 K$, have pairwise disjoint interiors and total volume $3^n|\tfrac12 K| = |\tfrac32 K|$; since they are closed, they cover $\frac32 K$.

(a) *Every exposed point of $K$ lies in $X$.* Let $e$ be exposed, with $\langle u, z\rangle < \langle u, e\rangle$ for $z \in K \setminus \{e\}$. Write $\frac32 e = x + \frac12 k$ with $x \in \{0\} \cup X \subseteq K$, $k \in K$. Applying $u$ forces $x = k = e$; as $e \ne 0$, $e \in X$.

(b) *$K = \operatorname{conv} E$, where $E \subseteq X$ is the set of exposed points.* If $y \in K \setminus \operatorname{conv} E$, choose $u$ with $\langle u, y\rangle > \max_{e \in E}\langle u, e\rangle$. A point $z$ of $K$ farthest from $y - Ru$ is exposed (the vector $z - (y - Ru)$ exposes it), and $|z - y|^2 + 2R\langle u, z - y\rangle \ge 0$ gives $\langle u, z\rangle \ge \langle u, y\rangle - \operatorname{diam}(K)^2/(2R)$, which exceeds $\max_E \langle u, \cdot\rangle$ for large $R$; so $z \notin E$, a contradiction.

(c) *Some point of $X$ is not exposed.* Since $n \ge 2$, the polytope $K$ has an edge $[e_0, e_1]$, exposed by a functional $u$ with $\langle u, \cdot\rangle \le h$ on $K$ and equality exactly on the edge. Write $\frac32\cdot\frac{e_0 + e_1}{2} = x + \frac12 k$ with $x \in \{0\} \cup X$, $k \in K$. Applying $u$ gives $\langle u, x\rangle = \langle u, k\rangle = h$, so $x, k \in [e_0, e_1]$ (in particular $x \ne 0$). With $x = e_0 + s(e_1 - e_0)$ and $k = e_0 + t(e_1 - e_0)$, $s, t \in [0,1]$, we get $2s + t = \frac32$, so $s \in [\frac14, \frac34]$ and $x$ lies in the relative interior of the edge; it is not exposed. (The Lean proof of this step, `exists_non_exposed_of_tiling` in `Solution/Theorem1.lean`, uses a different construction on an exposed edge.)

By (a)–(c), $E = -E \subseteq X \setminus \{x, -x\}$, so $|E| \le 3^n - 3$, and Lemma 3.1 gives $c_\pm(K) \le |E| \le 3^n - 3$. $\square$

# 4. Centrally symmetric bodies

**Lemma 4.1.** *Let $K = -K$ with $|K| = 1$, $\alpha > 0$, $R > \alpha$, and $w$ with $0 < \rho := \|w\|_K < R + \alpha$. Put $s_\alpha(\rho) = \min(\alpha, (R + \alpha - \rho)/2)$. Then $|(w + \alpha K) \cap RK| \ge s_\alpha(\rho)^n$.*

*Proof.* If $\rho + \alpha \le R$, then $w + \alpha K \subseteq RK$. Otherwise let $c = \frac{R - \alpha + \rho}{2\rho} w$, so $\|c\|_K = \frac{R-\alpha+\rho}{2}$ and $\|c - w\|_K = \frac{\rho + \alpha - R}{2}$. The triangle inequality gives $c + s_\alpha(\rho) K \subseteq RK \cap (w + \alpha K)$. $\square$

**Theorem 2'.** *Let $n \ge 3$, $K = -K \subset \mathbb{R}^n$ a convex body, $\gamma \in (0, \frac12)$, $R \in (1-\gamma, 2]$ with $R + 1 - \gamma > 1 + \gamma$ and $2((1-\gamma)/R)^n < 1$, and $M_p \ge 0$ an integer. Let*
$$I_n(\gamma, R, M_p) = 2M_p + \frac{1}{\gamma^n}\int_{1-\gamma}^{1+\gamma} n\rho^{n-1}\Big(1 - 2\Big(\frac{\min(1-\gamma, \frac{R + 1 - \gamma - \rho}{2})}{R}\Big)^n\Big)^{M_p} d\rho .$$
*If $B$ is a positive even integer with $I_n(\gamma, R, M_p) < B + 2$, then $c(K) \le c_\pm(K) \le B$.*

*Proof.* Normalise $|K| = 1$. Fix small $\varepsilon \in (0, 1 - 2\gamma)$ with $\alpha := 1 - \varepsilon - \gamma$ satisfying $R > \alpha$ and $R + \alpha > 1 + \gamma$. Sample $t_1, \dots, t_{M_p}$ independently and uniformly from $RK$; almost surely all $t_i \ne 0$. Let
$$U = \partial K \setminus \bigcup_i \big((t_i + (1-\varepsilon)\intr K) \cup (-t_i + (1-\varepsilon)\intr K)\big),$$
so $U = -U$, and let $Z = -Z \subseteq U$, $|Z| = 2N_p$, be maximal such that the sets $z + \gamma\intr K$ ($z \in Z$) are pairwise disjoint. (Such $Z$ exists since these sets lie in the bounded shell $W_0$ below.)

*Step 1 (illumination).* Let $u \in \partial K$. If $u \notin U$, then $u - \sigma t_i \in \intr K$ for some $i$ and sign $\sigma$, and $-\sigma t_i$ illuminates $u$. If $u \in U$, the sets $u + \gamma\intr K$ and $-u + \gamma\intr K$ are disjoint (as $2 > 2\gamma$), so by maximality and $Z = -Z$ there is $z \in Z$ with $u - z \in 2\gamma\intr K \subseteq \intr K$, and $-z$ illuminates $u$. Hence $c_\pm(K) \le 2M_p + 2N_p$.

*Step 2 (shell).* Let $W_0 = \{w : 1 - \gamma < \|w\|_K < 1 + \gamma\}$ and $V = W_0 \setminus \bigcup_i ((t_i + \alpha K) \cup (-t_i + \alpha K))$. For $z \in Z$ and $k \in \intr K$, $w = z + \gamma k \in W_0$; and if $w \in \sigma t_i + \alpha K$ then $\|z - \sigma t_i\|_K < \alpha + \gamma = 1 - \varepsilon$, contradicting $z \in U$. So the $2N_p$ disjoint sets $z + \gamma \intr K$ lie in $V$, and $2N_p \le |V|/\gamma^n$ for every realisation.

*Step 3 (expectation).* Fix $w \in W_0$, $\rho = \|w\|_K$. The events $w \in t_i + \alpha K$ and $w \in -t_i + \alpha K$ are disjoint: otherwise $w = \frac12(w - t_i) + \frac12(w + t_i) \in \alpha K$, contradicting $\rho > 1 - \gamma > \alpha$. Since $t_i$ and $-t_i$ have the same law, Lemma 4.1 gives $\Pr[w \in \pm t_i + \alpha K] \ge 2(s_\alpha(\rho)/R)^n$. By Tonelli and independence,
$$\mathbb{E}|V| \le \int_{W_0}\Big(1 - 2\Big(\frac{s_\alpha(\|w\|_K)}{R}\Big)^n\Big)^{M_p} dw = \int_{1-\gamma}^{1+\gamma} n\rho^{n-1}\Big(1 - 2\Big(\frac{s_\alpha(\rho)}{R}\Big)^n\Big)^{M_p} d\rho,$$
using that $w \mapsto \|w\|_K$ pushes Lebesgue measure on $W_0$ to $n\rho^{n-1}d\rho$.

*Step 4.* As $\varepsilon \downarrow 0$ the bound tends to $I_n(\gamma, R, M_p)$ (dominated convergence), so for small $\varepsilon$ some realisation has $2M_p + 2N_p < B + 2$. Both sides are even, so $c_\pm(K) \le B$. $\square$

**Lemma 4.2** (evaluation). *Let $\rho_* = \min(1+\gamma, \max(1-\gamma, R - 1 + \gamma))$. On $[1-\gamma, \rho_*]$ the integrand of Theorem 2' equals $n\rho^{n-1}(1 - 2((1-\gamma)/R)^n)^{M_p}$. On $[\rho_*, 1+\gamma]$, with $u(\rho) = \frac{R + 1 - \gamma - \rho}{2R}$, the function $\psi = \ln\big(n\rho^{n-1}(1 - 2u^n)^{M_p}\big)$ satisfies*
$$\psi'' = -\frac{n-1}{\rho^2} - M_p\frac{n}{2R^2}\frac{u^{n-2}((n-1) + 2u^n)}{(1 - 2u^n)^2} < 0,$$
*so on an interval of midpoint $m$ and half-width $\Delta$ the integral is at most $h(m)\cdot 2\Delta\cdot \sinh(\Lambda\Delta)/(\Lambda\Delta)$ with $\Lambda = \psi'(m)$; and $\sinh x/x \le 1 + x^2/6 + x^4/120 + x^6/(5040(1 - x^2/72))$ for $0 < x < 1$.*

*Proof.* Concavity of $\psi$ gives $h(\rho) \le h(m)e^{\Lambda(\rho - m)}$; integrate. The series bound uses $(2k+1)! \ge 5040\cdot 72^{k-3}$ for $k \ge 3$. $\square$

The values in Table 1 for $n \ge 9$ come from Theorem 2' with the rational parameters $(\gamma, R, M_p)$ listed in the verifier output (Section 7), evaluated through Lemma 4.2 with $100$–$200$ subintervals.

**Corollary 2A.** *As $n \to \infty$, $\max_{K=-K} c_\pm(K) \le 2^n\big(n\ln n + n\ln\ln n + (1-\ln 2)n + O(n\ln\ln n/\ln n)\big)$.*

*Proof.* Take $R = 2$, $\gamma = 1/(n\ln n)$. Then $\rho_* = 1 + \gamma$ and Theorem 2' reads $c_\pm(K) < 2M_p + A(1-p)^{M_p} + 2$ with $A = ((1+\gamma)^n - (1-\gamma)^n)/\gamma^n$ and $p = 2((1-\gamma)/2)^n$. The mean value theorem gives $Ap/2 > 1$ and $Ap/2 \le 2n\gamma/(2\gamma)^n$. With $M_p = \lceil \ln(Ap/2)/p \rceil$ and $1 - p \le e^{-p}$, $c_\pm(K) \le 2 + \frac{2}{p}(1 + \ln(Ap/2))$. Here $\frac2p = 2^n(1-\gamma)^{-n} = 2^n(1 + \frac{1}{\ln n} + O(\frac{1}{\ln^2 n}))$ and $1 + \ln(Ap/2) \le n\ln n + n\ln\ln n - (\ln 2)n + O(\ln\ln n)$. Multiply. $\square$

In the formal statement the $O(\cdot)$ term is written as $C\,n\ln\ln n/\ln n$ with an existentially quantified constant $C$, for all $n \ge 4$; the explicit constant $C = 35$ is chosen in the formal proof.

Through [RZ97] and [FT09] the linear coefficient is $1$ (Section 2); Corollary 2A lowers it to $1 - \ln 2 \approx 0.3069$.

# 5. General bodies

**Lemma 5.1** (Stein [St56]). *Every convex body $K$ has a translate $K'$ with $|K'| = 1$ whose core $S = K' \cap (-K')$ satisfies $|S| \ge 2^{-d}$ and $0 \in \intr S$.*

*Proof.* With $|K| = 1$, $\int |K \cap (x - K)|\,dx = 1$ and the integrand vanishes outside $2K$, $|2K| = 2^d$; take $x^* = 2c^*$ maximising it and $K' = K - c^*$. $\square$

**Lemma 5.2** (Gorodzha [G26], Proposition 1). *Let $A, T \subset \mathbb{R}^d$ be compact, $A \ne \emptyset$, $|T| > 0$. There is an absolutely continuous finite measure $\nu$ with $\int \ind_T(a - y)\,d\nu(y) \ge 1$ for all $a \in A$ and $\nu(\mathbb{R}^d) \le |A + T|/|T|$.*

*Proof (following [G26], included for the reader).* Let $g_T(z) = |T \cap (T + z)|$ and let $\mu_*$ minimise $E(\mu) = \iint g_T(a - b)\,d\mu(a)d\mu(b)$ over probability measures on $A$, with minimum $e$. With $f = \mu_* * \ind_T$, supported in $A + T$, $\int f = |T|$ and $\int f^2 = e$, so Cauchy–Schwarz gives $e \ge |T|^2/|A + T|$. Comparing $\mu_*$ with $(1-t)\mu_* + t\delta_a$ gives $\int g_T(a - b)\,d\mu_*(b) \ge e$ for all $a \in A$. The measure with density $(\mu_* * \ind_{-T})/e$ has mass $|T|/e \le |A + T|/|T|$ and covers each $a \in A$ with weight $e^{-1}\int g_T(a-b)\,d\mu_*(b) \ge 1$. $\square$

**Lemma 5.2'** (finite version; this is the version that is formalized). *Let $F \subset \mathbb{R}^d$ be finite and nonempty, $T$ compact with $|T| > 0$, and $C$ compact with $a + T \subseteq C$ for every $a \in F$. Then there is an integrable function $h \ge 0$ with $0 < \int h \le |C|/|T|$ and $\int \ind_T(a - y)\,h(y)\,dy \ge 1$ for every $a \in F$.*

*Proof.* As for Lemma 5.2, with $\mu_*$ a minimiser of the energy over the probability vectors on $F$ (a compact simplex, so a minimiser exists) and $f = \mu_* * \ind_T$ supported in $C$. $\square$

*Use in Theorem 3'.* Instead of Lemma 5.2 one may take a finite set $F \subseteq W_\varepsilon$ with $W_\varepsilon \subseteq F + \eta K$ and apply Lemma 5.2' with $T = (\alpha - \eta)K$ and $C = (2 - \varepsilon - \eta)K$. If $a - y \in (\alpha - \eta)K$ and $w - a \in \eta K$ then $w - y \in \alpha K$, so the covering property passes from $F$ to all of $W_\varepsilon$, with mass at most $((2 - \varepsilon - \eta)/(\alpha - \eta))^d$; letting $\eta \downarrow 0$ gives the same bound $\Phi_d$. The Lean proof of Theorem 3' follows this route (with its own choice of parameters), so it does not use Lemma 5.2.

**Theorem 3'.** *Let $d \ge 3$, $K \subset \mathbb{R}^d$ a convex body, $\gamma \in (0, \frac12)$, $M \ge 0$ an integer, and*
$$\Phi_d(\gamma, M) = M + \Big(\frac{2}{\gamma}\Big)^d\big((1+\gamma)^d - (1-\gamma)^d\big)\Big(1 - \Big(\frac{1-\gamma}{2}\Big)^d\Big)^M.$$
*If $B$ is a positive integer with $\Phi_d(\gamma, M) < B + 1$, then $c(K) \le B$.*

*Proof.* By Lemma 5.1 assume $|K| = 1$, $S = K \cap (-K)$, $|S| \ge 2^{-d}$, $0 \in \intr S$. We use $aK + b\intr K = (a+b)\intr K$ for $a \ge 0$, $b > 0$. Let $\varepsilon \in (0, 1 - 2\gamma)$, $\alpha = 1 - \varepsilon - \gamma$ and $W_\varepsilon = \cl((1+\gamma)K \setminus \alpha K)$, so $|W_\varepsilon| = (1+\gamma)^d - \alpha^d$. Lemma 5.2 with $A = W_\varepsilon$, $T = \alpha K$ gives $\nu$ of mass $F \le |(2-\varepsilon)K|/|\alpha K| = ((2-\varepsilon)/\alpha)^d$. Sample $t_1, \dots, t_M$ independently from $\nu/F$; almost surely all $t_i \ne 0$, and for $w \in W_\varepsilon$, $\Pr[w \in t_i + \alpha K] \ge 1/F \ge p_\varepsilon := (\alpha/(2-\varepsilon))^d$.

Let $U = \partial K \setminus \bigcup_i (t_i + (1-\varepsilon)\intr K)$ and $Z = \{z_1, \dots, z_N\} \subseteq U$ maximal with the sets $z_j + \gamma\intr S$ pairwise disjoint. If $u \in \partial K \setminus U$, some $-t_i$ illuminates $u$. If $u \in U$, maximality gives $j$ with $u - z_j \in 2\gamma\intr S \subseteq \intr K$, and $-z_j$ illuminates $u$. So $c(K) \le M + N$.

For $w = z_j + \gamma s$, $s \in \intr S$: $w \in (1+\gamma)K$; if $w \in \alpha K$ then $z_j = w - \gamma s \in (1-\varepsilon)\intr K$, impossible; if $w \in t_i + \alpha K$ then $z_j - t_i \in (1-\varepsilon)\intr K$, contradicting $z_j \in U$. So the disjoint sets $z_j + \gamma\intr S$ lie in $V = W_\varepsilon \setminus \bigcup_i(t_i + \alpha K)$ and $N \le |V|/(\gamma^d|S|) \le (2/\gamma)^d|V|$. By Tonelli, $\mathbb{E}|V| \le ((1+\gamma)^d - \alpha^d)(1 - p_\varepsilon)^M$. Letting $\varepsilon \downarrow 0$, some realisation has $M + N < B + 1$. $\square$

**Corollary 3A.** *As $d \to \infty$, $H_d \le 2^d\big(d\ln d + d\ln\ln d + d + O(d\ln\ln d/\ln d)\big)$.*

*Proof.* Take $\gamma = 1/(d\ln d)$, $A = (2/\gamma)^d((1+\gamma)^d - (1-\gamma)^d)$, $p = ((1-\gamma)/2)^d$. Then $1 < Ap \le 2d\gamma/\gamma^d$, and $M = \lceil \ln(Ap)/p\rceil$ gives $H_d \le 1 + (1 + \ln(Ap))/p$, with $1/p = 2^d(1 + \frac{1}{\ln d} + O(\frac{1}{\ln^2 d}))$ and $1 + \ln(Ap) \le d\ln d + d\ln\ln d + O(\ln\ln d)$. $\square$

In the formal statement the $O(\cdot)$ term is written as $C\,d\ln\ln d/\ln d$ with an existentially quantified constant $C$, for all $d \ge 3$; the explicit constant $C = 170$ is chosen in the formal proof.

*Our analysis of Gorodzha's Proposition 3.* Since $\ln\frac{1-\delta}{1-2\delta} > \delta$, his bound exceeds $2^d d\,e^t\ln(4d/t)$ with $t = d\delta$. The minimum over $t$ of $e^t\ln(4d/t)$ is $e^{t_*}/t_* = \ln d + \ln\ln d + 1 + 2\ln 2 + O(\ln\ln d/\ln d)$, where $t_*\ln(4d/t_*) = 1$. So for every $\delta$ his explicit bound is at least $2^d(d\ln d + d\ln\ln d + (1 + 2\ln 2)d + o(d))$. This statement concerns his explicit Proposition 3 only, not the $O(d)$ in his Theorem 2.

# 6. Formal verification (Lean 4)

The folder `lean/` of the package contains a Lean 4 formalization (Lean v4.33.1, Mathlib v4.33.1 and the packages Mathlib itself requires). The file `HighDimHadwigerChallenge.lean` states $29$ theorems; it imports only standard Mathlib modules and defines nothing. `HighDimHadwigerSolution.lean` proves the same $29$ statements using the files in `Solution/`.

*Formal reading of the definitions.* A convex body is a set $K$ in Mathlib's Euclidean space $\mathbb{R}^n$ (`EuclideanSpace` over the reals indexed by `Fin n`) that is compact, convex and has nonempty interior; $K$ is centrally symmetric if $-x \in K$ for every $x \in K$. Illumination by unit vectors $u_1, \dots, u_m$ means: for every $x$ in the frontier of $K$ there are $i$ and $t > 0$ with $x + t u_i$ in the interior of $K$ (for opposite pairs: $x + t u_i$ or $x - t u_i$). Covering by $m$ smaller positive homothets means: there are one ratio $r$ with $0 < r < 1$ and translations $v_1, \dots, v_m$ with $K \subseteq \bigcup_i (rK + v_i)$. Each formal theorem asserts both the illumination and the covering conclusion.

*What is machine-checked.*

- Theorem 1 (`theorem_1_symm_kissing_parity`): for every $n \ge 2$ and every centrally symmetric convex body, illumination by $(3^n - 3)/2$ opposite pairs and a covering by $3^n - 3$ homothets. There is no non-parallelotope hypothesis, and the proof does not use Groemer's theorem (the case $|X| = 3^n - 1$ is handled through exposed points, Section 3).
- Theorem 2' (`theorem_2_symm_radial_shell`) for $n \ge 3$ and Theorem 3' (`theorem_3_asym_thin_shell`) for $d \ge 3$, with exactly the parametric hypotheses of Sections 4 and 5 ($B$ positive, and even in Theorem 2'). Their proofs include Lemma 4.1, the radial-shell volume formula, Stein's symmetry bound (Lemma 5.1) and the finite-set Lemma 5.2'. Gorodzha's Proposition 1 for compact sets (Lemma 5.2) is not formalized and not used.
- Corollaries 2A and 3A (`corollary_2a_symm_asymptotic`, `corollary_3a_asym_asymptotic`): the statements are of the form $\exists C \in \mathbb{R}$ such that for all $n \ge 4$ (respectively $d \ge 3$) the bound with error term $C\,n\ln\ln n/\ln n$ holds; the explicit constants $35$ and $170$ are chosen in the proofs.
- All $24$ explicit values of Tables 1 and 2 (`certified_symm_n5` … `certified_symm_n20`, `certified_asym_d5` … `certified_asym_d20`). For $n = 5, \dots, 8$ they are instances of Theorem 1. The other $20$ are obtained from natural-number checkers in `Solution/Certify.lean` (fixed-point arithmetic at scale $10^{60}$ with outward rounding), evaluated by the kernel with `rfl` (kernel natural-number arithmetic; no `native_decide`), together with soundness theorems that turn a successful check into Theorem 2' or 3' (`thm3CertCheck_sound`, line 244, and `thm2CertCheck_sound`, line 773). The soundness proof for Theorem 2 includes the subinterval bound and the bound on $\sinh x/x$ of Lemma 4.2.

*Audit.* `scripts/audit.sh` enumerates every constant declared in the challenge module (no hard-coded list) and checks that it is a theorem, that the solution has a theorem of the same name whose statement is the identical kernel expression (no universe parameters), and that the solution proof uses no axioms other than `propext`, `Classical.choice` and `Quot.sound`; it exits with an error otherwise. On the challenge file itself the same axiom collection reports `sorryAx`, so the check is not vacuous. `scripts/check_clean.py` scans the sources (comments removed) for `sorry`, `admit`, `axiom`, `native_decide`, `set_option`, `#eval` and similar tokens; the challenge file is allowed its `sorry` placeholders. `scripts/mutation.sh` checks with `rfl` that the certificate for $d = 5$ is accepted with $B = 614$ and rejected with $B = 613$, and that the certificate for $n = 9$ is accepted with $B = 15{,}762$ and rejected with $B = 15{,}760$.

*What is not machine-checked.* That the formal definitions above express the notions in the text has to be read off the challenge file; the statements of internal lemmas in `Solution/` are not audited against the prose (they are used only through the audited theorems). The comparison columns of Tables 1 and 2 and Gorodzha's constant $1 + 2\ln 2$ are not formalized. The docstrings of the Lean files mention a file `PROOF.md`; that was an earlier draft of this note and is not included.

# 7. How to verify

*Lean.* From the folder `lean/`:

    lake exe cache get        # Mathlib build files, or reuse a local Mathlib v4.33.1 checkout
    lake build HighDimHadwigerChallenge Solution HighDimHadwigerSolution
    python3 scripts/check_clean.py .
    bash scripts/audit.sh
    bash scripts/mutation.sh

Expected output: `Build completed successfully (2718 jobs)`, with warnings only for the $29$ `sorry` placeholders of the challenge file; `CLEAN: 8 files, 7392 total lines, 6825 non-comment lines.`; `AUDIT OK: 29 challenge theorems, ...` with the axiom list `[propext, Classical.choice, Quot.sound]` for each theorem; `MUTATION TEST OK`. We unzipped the package into an empty folder and ran these commands on an Apple M5 Max (18 cores, 128 GB): build $45$ s, audit $39$ s, mutation test $3.4$ s (wall-clock). For this run the Mathlib build files were reused from a local checkout of the same Mathlib revision (linked as `.lake/packages`), so the timing covers only the files of this package. The logs are in `logs/`.

*Python.* `verify/verify_high_dim.py` (Python 3, standard library only):

    python3 verify/verify_high_dim.py

Expected runtime: about $0.4$ s on an Apple Silicon Mac (Python 3.9.6). The script evaluates the right-hand sides of Theorems 2' and 3' at the stated rational parameters using integer and `Fraction` arithmetic with outward rounding at scale $10^{60}$, and asserts that the result is below $B + 2$ (Theorem 2') or $B + 1$ (Theorem 3'). Smallest margins: $0.0232$ ($n = 14$, Theorem 2') and $0.1877$ ($d = 10$, Theorem 3'). It also checks the arithmetic of Theorem 1 (labelled Remark 1 in its output, the name used in version 1) and prints the comparison tables; the columns derived from [ABP] Proposition 7 ($n = 15, 20$) and from Gorodzha's Proposition 3 are our floating-decimal evaluations, not certified values. Its last table (CHECK 5) is an illustrative printout of the normalised linear coefficient at $\gamma = 1/(d\ln d)$ for $d \le 1000$; convergence is slow (at $d = 1000$ the printed values are $0.576$ and $1.377$ against limits $0.307$ and $1$) and the table checks nothing.

This script evaluates the theorem formulas only; it does not check the proofs (the Lean files do). The log of a run is in `logs/`.

# 8. Scope and limits

- Theorems 1, 2' and 3', Corollaries 2A and 3A and the $24$ explicit values are proved by hand in this note and formally verified in Lean 4 (Section 6). Specialists have not reviewed the note. One step of the hand proof of Theorem 1 without Groemer, step (c), differs from the Lean construction; the Lean proof is complete on its own.
- Theorem 3 is machine-checked using a finite-set version of the overlap-energy lemma (Lemma 5.2'), so its correctness does not depend on the unrefereed preprint [G26]. The method is Gorodzha's: the overlap-energy covering measure is his (Proposition 1 of [G26]), and Lemma 5.2 is included as we read it, without formalization.
- Theorem 3 is a sharpened constant in Gorodzha's method rather than a different method; the rate $2^d d\ln d$ is his. The comparison column G3 is our evaluation of his Proposition 3, and the constant $1 + 2\ln 2$ is our analysis; neither appears in [G26].
- Theorem 2's method follows Rogers' random covering. We found no earlier bound with linear coefficient below $1$ in the sources listed in Section 2 (searched 2026-12-03), but we did not read every paper citing [R57], and could not read [N10].
- Theorem 1 improves $3^n - 1$ only by $2$.
- Explicit values are evaluated for $n \in \{9, \dots, 15, 20\}$ (Theorem 2) and $d \in \{5, \dots, 15, 20\}$ (Theorem 3). Dimensions $16$–$19$ and above $20$ were not evaluated, although the formulas apply there.
- Hadwiger's conjecture itself is not addressed; all bounds are of order $2^d d\ln d$.

# 9. Author's note

Text and code, including the Lean formalization, were produced with substantial help from AI systems; the author directed the work and is responsible for its content. An internal referee pass corrected the attribution of Gorodzha's bound (Proposition 3) and the labelling of comparison values. For version 2 an independent referee rebuilt the Lean project and checked the audit results listed in Section 6.

# References

- [AHZ] D. Aiger, S. Har-Peled, G. Žužić, Hadwiger's covering conjecture in three dimensions, arXiv:2611.32334 (2026), preprint.
- [ABP] A. Arman, A. Bondarenko, A. Prymak, On Hadwiger's covering problem in small dimensions, arXiv:2404.00547 (2024); Canad. Math. Bull. 68(4) (2025), doi:10.4153/S0008439525000384.
- [BK] K. Bezdek, M. A. Khan, The geometry of homothetic covering and illumination, in Discrete Geometry and Symmetry, Springer Proc. Math. Stat. 234 (2018), 1–30; arXiv:1602.06040.
- [Bo60] V. G. Boltyanski, The problem of illuminating the boundary of a convex body, Izv. Mold. Fil. Akad. Nauk SSSR 10(76) (1960), 77–84.
- [CHMT24] M. Campos, P. van Hintum, R. Morris, M. Tiba, Towards Hadwiger's conjecture via Bourgain slicing, Int. Math. Res. Not. IMRN 2024; arXiv:2206.11227.
- [FT09] G. Fejes Tóth, A note on covering by convex bodies, Canad. Math. Bull. 52(3) (2009), 361–365, doi:10.4153/CMB-2009-039-x.
- [GM60] I. C. Gohberg, A. S. Markus, A certain problem about the covering of convex sets with homothetic ones, Izv. Mold. Fil. Akad. Nauk SSSR 10(76) (1960), 87–90.
- [G26] Y. Gorodzha, Fractional illumination and the optimal exponential rate in Hadwiger's covering conjecture, arXiv:2609.23913 (2026), preprint.
- [Gr61] H. Groemer, Abschätzungen für die Anzahl der konvexen Körper, die einen konvexen Körper berühren, Monatsh. Math. 65 (1961), 74–81, doi:10.1007/BF01322659.
- [HSTV22] H. Huang, B. A. Slomka, T. Tkocz, B.-H. Vritsiou, Improved bounds for Hadwiger's covering problem via thin-shell estimates, J. Eur. Math. Soc. 24 (2022), 1431–1448; arXiv:1811.12548.
- [L84] M. Lassak, Solution of Hadwiger's covering problem for centrally symmetric convex bodies in $E^3$, J. London Math. Soc. (2) 30 (1984), 501–511, doi:10.1112/jlms/s2-30.3.501.
- [LT18] G. Livshyts, K. Tikhomirov, Randomized coverings of a convex body with its homothetic copies, and illumination, Proc. Amer. Math. Soc. (2018), doi:10.1090/proc/14126; arXiv:1606.08876.
- [N10] M. Naszódi, Covering a set with homothets of a convex body, Positivity 14 (2010), doi:10.1007/s11117-009-0005-8.
- [N16] M. Naszódi, On some covering problems in geometry, Proc. Amer. Math. Soc. 144 (2016), 3555–3562, doi:10.1090/proc/12992; arXiv:1404.1691.
- [PS] A. Prymak, V. Shepelska, On the Hadwiger covering problem in low dimensions, J. Geom. 111 (2020), Art. 42, doi:10.1007/s00022-020-00554-3; arXiv:1811.08962.
- [R57] C. A. Rogers, A note on coverings, Mathematika 4 (1957), 1–6, doi:10.1112/S0025579300001030.
- [RZ97] C. A. Rogers, C. Zong, Covering convex bodies by translates of convex bodies, Mathematika 44 (1997), 215–218, doi:10.1112/S0025579300012079.
- [St56] S. K. Stein, The symmetry function in a convex body, Pacific J. Math. 6 (1956), 145–148, doi:10.2140/pjm.1956.6.145.
- [Z95] C. Zong, Some remarks concerning kissing numbers, blocking numbers and covering numbers, Period. Math. Hungar. 30 (1995), 233–238, doi:10.1007/BF01876622.
