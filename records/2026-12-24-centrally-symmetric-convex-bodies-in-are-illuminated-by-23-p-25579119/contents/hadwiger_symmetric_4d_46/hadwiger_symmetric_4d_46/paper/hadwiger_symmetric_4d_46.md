---
title: "Centrally symmetric convex bodies in $\\mathbb{R}^4$ are illuminated by $23$ pairs of opposite directions (Lean 4 verified)"
title-meta: "Centrally symmetric convex bodies in ℝ⁴ are illuminated by 23 pairs of opposite directions (Lean 4 verified)"
author-meta: "Aditya Reddy Pullagurla"
author: "Aditya Reddy Pullagurla (decomposition.ai)"
date: "24 December 2026 · Version 3 · Zenodo preprint, DOI 10.5281/zenodo.25579119 (versions 1 and 2: 10.5281/zenodo.24763572, 10.5281/zenodo.24768640) · Preprint, not peer reviewed"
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
 - \sloppy
---

## Abstract

We prove that every centrally symmetric convex body $K \subset \mathbb{R}^4$ is illuminated by $23$ pairs of opposite directions $\{\pm d_1, \dots, \pm d_{23}\}$. Consequently $K$ is covered by $46$ smaller positive homothetic copies $\lambda K \pm v_i$ ($i = 1, \dots, 23$) with one ratio $\lambda \in (0,1)$, so $c(K) \le c_\pm(K) \le 46$ and $H_4^s \le 46$.

Method. After an affine normalisation (John position followed by a rotation that puts a longest vector of $K$ on the first axis), $K$ lies between the spindle $S_R = \operatorname{conv}(B_2^4 \cup \{\pm R e_1\})$ and an outer body $\Omega_R$, where $R \in [1,2]$ is the circumradius. The outer body uses an inequality derived from John's contact-point decomposition (Lemma 3, a short quadratic-form argument). One fixed set $U_{46}$ of $46$ unit vectors, built from a regular icosahedron and dodecahedron in $e_1^\perp$ and invariant under their symmetry group $I_h$ of order $120$, then illuminates every such $K$.

Verification. Using $I_h$, illumination reduces to an explicit inequality on the box $[1,2] \times [0,1]^3$ of four real parameters. A Python script that uses only integer arithmetic (`verify_hadwiger_4d.py`, standard library only) certifies this inequality with directed rounding on $63{,}750$ boxes whose volumes sum exactly to that of the domain, in 4.3 s on an Apple M5 Max (macOS 27.2.1). A stress file recomputes the finite step with a separately written certifier and rejects 10 corrupted inputs. The covering and illumination statements, with every step of their proof (John's theorem for symmetric bodies, Lemma 3 and the finite step included), are also formalised in Lean 4 (v4.33.1, Mathlib v4.33.1). The Lean proof checks the finite step with its own certificate, a tree of $231$ boxes checked by the Lean kernel. The four formal statements match the challenge file exactly at the kernel level and depend only on the axioms `propext`, `Classical.choice` and `Quot.sound` (Section 8).

Position of this result. The bound $46$ is not the best known bound for $H_4^s$, and it was not the best known bound when version 1 of this record appeared on Zenodo on 2 December 2026. A. Prymak's preprint, published on the Hexagon server the same day, about five hours earlier (UTC), proves that $32$ directions in at most sixteen opposite pairs suffice (hexagon:2612.00234v1, Theorem 1). Later preprints give $30$ (C. Xiang, 13 December 2026), $28$ (Q. Peng and P. Wu, 13 December 2026) and $22$ (a note dated 16 December 2026, listed on Hexagon under A. Prymak; its title page states that OpenAI's ChatGPT generated it and that Prymak curates it and claims no authorship). None of these preprints has been peer reviewed. The bound in the peer-reviewed literature known to us is $H_4^s \le 72$ (Arman, Bondarenko and Prymak, 2025). We keep this record for its method (John position, one fixed $I_h$-invariant set of $46$ directions, and a Lean 4 proof checked by the kernel), not as a best bound. Table 1 lists the bounds with their dates.

*Version 3* (24 December 2026) corrects the prior-work statements of versions 1 and 2, which reported that a search dated 3 December 2026 found no bound below $60$; that search missed Prymak's preprint, which appeared on 2 December 2026, the same day as version 1. Section 2, the abstract and the scope section are rewritten; Figure 1, Table 1, a proof map (Table 2) and a stress file (Section 9) are added. The theorem and its proof are unchanged, apart from one added sentence in the proof of Lemma 1 (the maximal-volume ellipsoid is centred at $0$). The verifier logic is unchanged; each Python script gained a two-line guard that refuses to run with assertions disabled, and the main verifier's Check 2 is relabelled. The Lean statements and proofs are unchanged; only docstrings changed.

## 1. Statement

Let $\mathcal{K}_n^s$ be the family of compact convex sets $K \subset \mathbb{R}^n$ with nonempty interior and $K = -K$. A direction $d \ne 0$ *illuminates* $x \in \partial K$ if $x + \tau d \in \operatorname{int} K$ for some $\tau > 0$. Let $c(K)$ be the least number of smaller positive homothets $\lambda_i K + t_i$ ($0 < \lambda_i < 1$) covering $K$; by Boltyanski's theorem this equals the least number of directions illuminating $\partial K$. Let $c_\pm(K)$ be the least $2m$ such that some set $\{\pm d_1, \dots, \pm d_m\}$ illuminates $\partial K$. Write $H_n^s := \max_{K \in \mathcal{K}_n^s} c(K)$. Hadwiger's covering conjecture predicts $H_n^s = 2^n$, which is $16$ for $n = 4$.

**Theorem 1.** *Let $K \in \mathcal{K}_4^s$. There is an invertible linear map $T$ such that the fixed set $U_{46} \subset S^3$ of Section 6 ($46$ unit vectors, $23$ antipodal pairs) illuminates $\partial(TK)$. Consequently there are $\lambda \in (0,1)$ and $v_1, \dots, v_{23} \in \mathbb{R}^4$ with*
$$K \subseteq \bigcup_{i=1}^{23} \big( (\lambda K + v_i) \cup (\lambda K - v_i) \big),$$
*and $c(K) \le c_\pm(K) \le 46$. In particular $H_4^s \le 46$.*

Theorem 1 is proved in Section 7. The proof is analytic except for one finite step: an explicit inequality on a compact parameter box, certified by exact integer interval arithmetic (Section 7.2). Section 8 describes a Lean 4 formalisation of the covering and illumination statements of Theorem 1. Figure 1 shows the two bodies between which the normalised $K$ lies, and the set $U_{46}$.

\begin{figure}[htbp]
\centering
\begin{tikzpicture}[font=\footnotesize]
\input{figures/fig1.tex}
\end{tikzpicture}
\caption{Exact drawing in the half-plane of the coordinates $(x_1, \|x_\perp\|_2)$, generated by \texttt{paper/figures/make\_fig1.py} from the definitions of Sections 4 to 6. (a) For $R = 2$: the unit ball $B$ (thin), the spindle $S_R$ (thick), the ball $RB_2^4$ (dashed) and the cone $|x_1| + k(R)\|x_\perp\|_2 = R$ of Lemma 3 (dash-dot), with $k(2) = 1/\sqrt3$. Boundary points of $K$ with $\|x_\perp\|_2 \ge 1$ lie in the shaded set. The cube $[-1,1]^4$, with $e_1$ along a main diagonal, has a vertex at $(1, \sqrt3)$, where Lemma 3 holds with equality. (b) The $46$ directions of $U_{46}$ in the same coordinates, with their multiplicities: $\pm e_1$ (solid), $(\pm c_0, s_0 v)$ with $v$ in the icosahedron (dashed), $(0, w)$ with $w$ in the dodecahedron (dotted).}
\end{figure}

## 2. Prior work and the position of this result

Table 1 lists every bound for all of $\mathcal{K}_4^s$ that we found, in order of date. Dates are those printed on the work or, for Zenodo records, the publication date of the record.

| Bound | Pairs | Source | Date | Status |
|--------:|--------:|--------------------------------------|----------------|-----------------------|
| $72$ | | Arman, Bondarenko and Prymak, *Canad. Math. Bull.* (2025); arXiv:2404.00547v1, Theorem 1 | 31 March 2024 (arXiv) | peer reviewed |
| $60$ | | Pieck, Zenodo record | 28 November 2026 | preprint; not checked by us |
| $32$ | $16$ | Prymak, hexagon:2612.00234v1, Theorem 1 | 2 December 2026 | preprint; not checked by us |
| $46$ | $23$ | this record, version 1 | 2 December 2026 (Zenodo; PDF dated 3 December) | preprint |
| $30$ | $15$ | Xiang, hexagon:2612.01867v1, Theorem 1 (also a Zenodo record) | 13 December 2026 | preprint; not checked by us |
| $28$ | $14$ | Peng and Wu, Zenodo record, Theorem 1 | 13 December 2026 | preprint; not checked by us |
| $22$ | $11$ | hexagon:2612.03105v1 (listed under A. Prymak; the title page names no author), Theorem 1 | 16 December 2026 | preprint; not checked by us; the note claims no human verification |

Table: Upper bounds on $H_4^s$, the largest number of smaller homothets needed to cover a centrally symmetric convex body in $\mathbb{R}^4$, with the number of opposite pairs of directions where the source states one. The lower bound is $16$ (the cube). Full references, with DOIs, are at the end.

*Peer-reviewed bound.* Arman, Bondarenko and Prymak (arXiv:2404.00547v1, Theorem 1; *Canad. Math. Bull.* 68(4) (2025)) prove $H_4^s \le 72$ using lattice coverings by translates of the maximum-volume inscribed ellipsoid. An erratum (*Canad. Math. Bull.*, 2026, doi:10.4153/S0008439526101957) corrects the first author's name and the corresponding author's e-mail address on the article; it does not change the mathematics or the bound $72$.

*Pieck's record.* The Zenodo record of C. Pieck (concept doi:10.5281/zenodo.24619922; version v1.0 doi:10.5281/zenodo.24619923 and version v1.1 doi:10.5281/zenodo.24620286, both of 28 November 2026) states $H_4^s \le 60$. Its description reduces illumination in John position to covering $S^3$ by spherical caps of angular radius below $30^\circ$ and gives an explicit $60$-point configuration with covering radius about $29.994^\circ$. We have not checked that record.

*Prymak's bound $32$.* A. Prymak, *Thirty-two illuminating directions for centrally symmetric convex bodies in $\mathbb{R}^4$*, Hexagon preprint hexagon:2612.00234v1, dated 2 December 2026. Its Theorem 1 states that every centrally symmetric convex body $K \subset \mathbb{R}^4$ satisfies $I(K) \le 32$, with the illuminating directions in at most sixteen opposite pairs. The body is placed between the crosspolytope $\{\|x\|_1 \le 1\}$ and the cube $[-1,1]^4$ by varying a minimum-volume circumscribed parallelotope, and the directions come from the $32$ edge midpoints of the cube. Hexagon lists it as published at 18:15 UTC on 2 December 2026; version 1 of this record was published on Zenodo the same day, at 23:01 UTC, about five hours later. Its bound is smaller than ours.

*Later bounds.* C. Xiang (hexagon:2612.01867v1, dated 13 December 2026; Zenodo doi:10.5281/zenodo.25138401, version 1.0.0 of 13 December 2026) proves $I(K) \le 30$ with at most fifteen opposite pairs (Theorem 1), refining Prymak's construction. Q. Peng and P. Wu (Zenodo doi:10.5281/zenodo.25142738, version 1.1.0 of 13 December 2026; version 1.0.0 is doi:10.5281/zenodo.25139110; repository <https://github.com/zxcipo753/hadwiger-covering-4d-symmetric-28>) prove that fourteen opposite pairs suffice, so $H_4^s \le 28$ (Theorem 1), working in John position with an exact rational certificate. An earlier Zenodo record of the same authors (doi:10.5281/zenodo.24898215, version 3.0.0 of 6 December 2026) proves bounds of $30$, $28$ and $26$ under additional hypotheses, and states (p. 2) that the general bound given by these results and Prymak's is still thirty-two. The note *Twenty-two illuminating directions for centrally symmetric convex bodies in $\mathbb{R}^4$* (hexagon:2612.03105v1, dated 16 December 2026; repository <https://github.com/andriyprm/illumination22>) states in its Theorem 1 that eleven pairs of opposite directions suffice and that $K$ is covered by $22$ translates of $(1 - 1/300000)K$. Hexagon's record lists Andriy Prymak as its contributor and, in its citation data, as its author. The title page names no author; it states that OpenAI's ChatGPT generated the argument, exposition, programs and certificates, that Andriy Prymak curates the note and claims no authorship, and that no human verification, formal verification or peer review is claimed. Like this record, the notes giving $28$ and $22$ place $K$ in John position and use its contact decomposition; Prymak and Xiang use a circumscribed parallelotope instead. We have checked none of these preprints; our Theorem 1 does not depend on any of them.

*All convex bodies in $\mathbb{R}^4$.* Prymak and Shepelska (*J. Geom.* 111 (2020); arXiv:1811.08962) proved $H_4 \le 96$ for all convex bodies in $\mathbb{R}^4$. A Zenodo preprint of A. Uyar (doi:10.5281/zenodo.24852143, 5 December 2026, Theorem 1.1) states $H_4 \le 92$; we have not checked it.

*Special classes.* Hadwiger's conjecture ($c(K) \le 16$) is known for some classes that include four-dimensional bodies. Sun and Vritsiou (arXiv:2407.11331) prove it for all 1-unconditional bodies in $\mathbb{R}^3$ and $\mathbb{R}^4$. Arman, Kaire and Prymak (arXiv:2510.25968) prove it for cap bodies in every dimension. In dimension three, Lassak (1984) proved $c(K) \le 8$ for centrally symmetric $K$ (as stated in Bezdek and Khan, arXiv:1602.06040, Theorem 2.4), and Aiger, Har-Peled and Žužić (arXiv:2611.32334) proved $c(K) \le 8$ for every convex body in $\mathbb{R}^3$.

*Searches.* Versions 1 and 2 of this record reported a search dated 3 December 2026 (the arXiv API, the works OpenAlex listed as citing Arman, Bondarenko and Prymak, and Zenodo titles containing "Hadwiger") that found no bound below $60$. That search did not cover the Hexagon preprint server, where Prymak's preprint had appeared. On 24 December 2026 we searched again: arXiv, OpenAlex (including the works citing Arman, Bondarenko and Prymak and the works citing Pieck's record), TheoremSearch, zbMATH Open, Zenodo and GitHub, with the queries listed in the archive file `PRIOR_WORK_SWEEP_2026-12-24.md`. The automated queries did not return Prymak's preprint or the record of Peng and Wu. We found these by searching the Hexagon catalogue and Zenodo titles directly and by reading the reference lists of the later preprints. We found no bound below $22$. This is a report of our searches, not a claim of priority.

## 3. Opposite-pair illumination gives a covering

**Proposition 1.** *Let $K \in \mathcal{K}_n^s$. If $D = \{\pm d_1, \dots, \pm d_m\}$ illuminates every point of $\partial K$, then there are $\lambda \in (0,1)$ and $v_1, \dots, v_m$ with $K \subseteq \bigcup_{i=1}^m \big((\lambda K + v_i) \cup (\lambda K - v_i)\big)$. Hence $c(K) \le c_\pm(K) \le 2m$.*

*Proof.* First, $K \subseteq \bigcup_{d \in D} \bigcup_{k \ge 1} (\operatorname{int}K - \tfrac1k d)$. For $x \in \operatorname{int}K$ this holds because $\operatorname{int} K$ is open. For $x \in \partial K$ pick $d \in D$ and $\tau > 0$ with $x + \tau d \in \operatorname{int}K$. For $1/k \le \tau$, the point $x + \tfrac1k d = (1 - \tfrac{1}{k\tau})x + \tfrac{1}{k\tau}(x + \tau d)$ lies in $\operatorname{int}K$, because a convex combination of a point of $K$ and an interior point, with positive weight on the interior point, is interior.

By compactness finitely many of these open sets cover $K$; let $N$ be the largest $k$ used. If $x + \tfrac1k d \in \operatorname{int}K$ with $k \le N$, then $x + \tfrac1N d = (1 - \tfrac kN)x + \tfrac kN(x + \tfrac1k d) \in \operatorname{int}K$. Hence $K \subseteq \bigcup_{d \in D}(\operatorname{int}K - \tfrac1N d)$.

Since $0 \in \operatorname{int}K$, the open sets $(1-\tfrac1j)\operatorname{int}K$ increase with $j$ and their union is $\operatorname{int}K$. So the open sets $\bigcup_{d \in D}\big((1-\tfrac1j)\operatorname{int}K - \tfrac1N d\big)$ increase and cover $K$. By compactness one of them covers $K$. Set $\lambda = 1 - 1/j$ and $v_i = d_i/N$. $\square$

## 4. Normalisation, the spindle, and its gauge

**Lemma 1.** *Every $K \in \mathcal{K}_4^s$ has an invertible linear image, again called $K$, such that:*

1. *$B_2^4 \subseteq K \subseteq 2 B_2^4$;*
2. *there are contact points $v_1, \dots, v_m \in \partial K \cap S^3$ and weights $c_s > 0$ with $\sum_s c_s v_s v_s^\top = I_4$ and $\sum_s c_s = 4$, and $|\langle v_s, x\rangle| \le 1$ for all $x \in K$ and all $s$;*
3. *with $R := \max_{x \in K}\|x\|_2 \in [1,2]$ we have $\pm R e_1 \in \partial K$ and $S_R := \operatorname{conv}(B_2^4 \cup \{\pm R e_1\}) \subseteq K \subseteq R B_2^4$.*

*Proof.* Every convex body contains a unique ellipsoid of maximal volume (John 1948, as stated in Ball 1992). Since $K = -K$, the image of that ellipsoid under $x \mapsto -x$ is again a maximal-volume ellipsoid in $K$, so by uniqueness it is symmetric about $0$, that is, centred at $0$. Hence a linear (not only affine) image of $K$ has $B_2^4$ as its maximal-volume inscribed ellipsoid, and John's theorem for symmetric bodies applies. Then $K \subseteq \sqrt4\, B_2^4$, and there are contact points and weights with $\sum c_s v_s v_s^\top = I_4$; the trace gives $\sum c_s = 4$. At a contact point $v_s$ the only supporting hyperplane of $K$ is the one tangent to $B_2^4$, namely $\{\langle v_s, x\rangle = 1\}$, because $B_2^4 \subseteq K$. So $\langle v_s, x\rangle \le 1$ on $K$, and by symmetry $|\langle v_s, x\rangle| \le 1$. The maximum $R$ of $\|x\|_2$ on $K$ is attained. An orthogonal map, which preserves $B_2^4$ and the decomposition, moves a maximiser to $Re_1$. Symmetry and convexity give the rest. $\square$

**Lemma 2 (gauge of $S_R$).** *Let $R \in [1,2]$, $s_R := \sqrt{R^2-1}$, and write $p = (p_1, p_\perp) \in \mathbb{R} \times \mathbb{R}^3$. The gauge $\mu_{S_R}(p) = \inf\{\lambda > 0 : p \in \lambda S_R\}$ is*
$$\mu_{S_R}(p) = \begin{cases} \|p\|_2 & \text{if } s_R|p_1| \le \|p_\perp\|_2, \\[2pt] \big(|p_1| + s_R\|p_\perp\|_2\big)/R & \text{if } s_R|p_1| \ge \|p_\perp\|_2. \end{cases}$$
*In all cases $\mu_{S_R}(p) \le \|p\|_2$; $\mu_{S_R}$ is positively homogeneous; and $p \in \operatorname{int} S_R$ if and only if $\mu_{S_R}(p) < 1$.*

*Proof.* For $R = 1$, $S_1 = B_2^4$ and both formulas give $\|p\|_2$. Let $R > 1$. The polar body is $S_R^\circ = \{z : \|z\|_2 \le 1,\ |z_1| \le 1/R\}$, and $\mu_{S_R}(p) = \max_{z \in S_R^\circ}\langle p, z\rangle = \max_{t \in [0,1/R]} f(t)$, where $f(t) = |p_1| t + \|p_\perp\|_2\sqrt{1-t^2}$. The function $f$ is concave on $[0,1]$, and by Cauchy–Schwarz $f(t) \le \|p\|_2$, with equality only at $t_* = |p_1|/\|p\|_2$. If $s_R|p_1| \le \|p_\perp\|_2$ then $t_* \le 1/R$ and the maximum is $\|p\|_2$. Otherwise $t_* \ge 1/R$, so $f$ is nondecreasing on $[0,1/R]$ and the maximum is $f(1/R) = (|p_1| + s_R\|p_\perp\|_2)/R$. The last two properties hold for the gauge of any convex body with $0$ in its interior. $\square$

## 5. The quadratic John-cone inequality

The ball $RB_2^4$ is a poor outer bound near the "shoulders" of $K$ when $R$ is close to $2$. The following lemma uses the contact decomposition to cut it down. It is the main analytic step of the proof.

**Lemma 3.** *Let $K$ be as in Lemma 1 with $R \in (\sqrt3, 2]$, and put*
$$k(R) := \frac{R^2 - 3}{\sqrt{R^2-1}} > 0.$$
*Then every $x = (x_1, x_\perp) \in K$ with $\|x_\perp\|_2 \ge 1$ satisfies $|x_1| + k(R)\|x_\perp\|_2 \le R$.*

*Proof.* By symmetry assume $t := x_1 \ge 0$ and write $x = (t, r u)$ with $u \in S^2 \subset e_1^\perp$ and $r := \|x_\perp\|_2 \ge 1$. Suppose, for a contradiction, that
$$t + k(R)\, r > R. \tag{$*$}$$
Replacing $v_s$ by $-v_s$ where needed (this changes neither $v_s v_s^\top$ nor $|\langle v_s, \cdot\rangle| \le 1$), assume $\alpha_s := \langle v_s, e_1\rangle \ge 0$. Put $a_s := \langle v_s, (0,u)\rangle$. Then for every $s$:

1. $0 \le \alpha_s \le 1/R$, since $R e_1 \in K$;
2. $\alpha_s^2 + a_s^2 \le 1$, since $e_1, (0,u)$ are orthonormal and $\|v_s\|_2 = 1$;
3. $\alpha_s t + a_s r \le 1$, since $x \in K$;
4. testing $\sum_s c_s v_s v_s^\top = I_4$ against $e_1$ and $(0,u)$ gives
$$\sum_s c_s = 4, \quad \sum_s c_s \alpha_s^2 = 1, \quad \sum_s c_s \alpha_s a_s = 0, \quad \sum_s c_s a_s^2 = 1.$$

Let
$$Q(\alpha, a) := 3\alpha^2 + \frac{2}{\sqrt{R^2-1}}\,\alpha a + a^2.$$
By item 4, $\sum_s c_s Q(\alpha_s, a_s) = 3 + 0 + 1 = 4 = \sum_s c_s$. We show $Q \le 1$ on the set $\mathcal{F}$ of pairs satisfying items 1–3, and determine where $Q = 1$.

*Step 1: the upper constraint.* We claim $(1 - \alpha t)/r \le \sqrt{1-\alpha^2}$ for $\alpha \in [0, 1/R]$. At $\alpha = 0$ this is $1/r \le 1$. At $\alpha = 1/R$, $(*)$ gives
$$\frac{1 - t/R}{r} < \frac{k(R)}{R} = \frac{R^2-3}{R\sqrt{R^2-1}} < \frac{R^2-1}{R\sqrt{R^2-1}} = \sqrt{1 - \frac{1}{R^2}}.$$
The left side is affine in $\alpha$ and the right side is concave, so the inequality holds on the whole interval. Hence
$$\mathcal{F} = \Big\{(\alpha, a) : 0 \le \alpha \le \tfrac1R,\ -\sqrt{1-\alpha^2} \le a \le \tfrac{1-\alpha t}{r}\Big\}.$$

*Step 2: the range of $\alpha$.* Let $h(\alpha) := \frac{1 - \alpha t}{r} + \sqrt{1-\alpha^2}$. Then $h(0) > 0$ and $h$ is strictly decreasing on $[0,1/R]$, so the set of $\alpha$ with nonempty fibre is $[0, \alpha_{\max}]$, where either $\alpha_{\max} = 1/R$ and $h(1/R) \ge 0$, or $\alpha_{\max} \in (0, 1/R)$ and $h(\alpha_{\max}) = 0$.

*Step 3: maximising over $a$.* For fixed $\alpha$, $a \mapsto Q(\alpha, a)$ is strictly convex, so on the fibre it is at most its value at one of the two endpoints, and strictly less in the interior of the fibre.

*Lower endpoint $a = -\sqrt{1-\alpha^2}$.* Here
$$Q = 1 + 2\alpha\Big(\alpha - \frac{\sqrt{1-\alpha^2}}{\sqrt{R^2-1}}\Big).$$
For $\alpha \in [0,1/R]$ we have $R^2\alpha^2 \le 1$, i.e. $(R^2-1)\alpha^2 \le 1 - \alpha^2$, so the bracket is $\le 0$, with equality only at $\alpha = 1/R$. Thus $Q \le 1$, with equality only at $(0,-1)$ and at $P_* := \big(\tfrac1R, -\tfrac{\sqrt{R^2-1}}{R}\big)$.

*Upper endpoint $a = (1-\alpha t)/r$.* Let $g(\alpha) := Q\big(\alpha, \frac{1-\alpha t}{r}\big)$. Its leading coefficient is
$$3 - \frac{2t}{r\sqrt{R^2-1}} + \frac{t^2}{r^2} = \Big(\frac tr - \frac{1}{\sqrt{R^2-1}}\Big)^2 + 3 - \frac{1}{R^2-1} > \frac52,$$
because $R^2 - 1 > 2$. So $g$ is strictly convex, and $g(\alpha) \le \max(g(0), g(\alpha_{\max}))$, strictly for $0 < \alpha < \alpha_{\max}$. Now $g(0) = 1/r^2 \le 1$, with equality only if $r = 1$, at the point $(0, 1)$. If $\alpha_{\max} < 1/R$, then $h(\alpha_{\max}) = 0$ means the upper endpoint equals the lower one, so $g(\alpha_{\max}) < 1$ by the lower-endpoint case. If $\alpha_{\max} = 1/R$, put $w := (1 - t/R)/r$, $u_- := -\sqrt{R^2-1}/R$ and $u_+ := k(R)/R$. A direct expansion gives
$$Q\big(\tfrac1R, w\big) - 1 = w^2 + \frac{2}{R\sqrt{R^2-1}}\,w + \frac{3}{R^2} - 1 = (w - u_-)(w - u_+),$$
since $u_- + u_+ = -\frac{2}{R\sqrt{R^2-1}}$ and $u_- u_+ = \frac{3}{R^2} - 1$. Here $h(1/R) \ge 0$ gives $w \ge u_-$ and $(*)$ gives $w < u_+$, so $g(1/R) \le 1$, with equality only when $w = u_-$, that is at the point $P_*$.

*Step 4: conclusion.* On $\mathcal{F}$ we have $Q \le 1$, and $Q = 1$ only at $(0,-1)$, $(0,1)$ and $P_*$. Since $\sum_s c_s\big(1 - Q(\alpha_s, a_s)\big) = 0$ with every term $\ge 0$ and $c_s > 0$, every $(\alpha_s, a_s)$ is one of these three points. Then $\alpha_s a_s = 0$ or $\alpha_s a_s = -\sqrt{R^2-1}/R^2 < 0$. Because $\sum c_s\alpha_s^2 = 1$, some $s_0$ has $\alpha_{s_0} > 0$, so $(\alpha_{s_0}, a_{s_0}) = P_*$ and $\sum_s c_s \alpha_s a_s \le -c_{s_0}\sqrt{R^2-1}/R^2 < 0$. This contradicts item 4. $\square$

*Remark (equality cases).* At $R = 2$, $k(2) = 1/\sqrt3$, and equality holds for the cube $[-1,1]^4$ with $e_1 = \tfrac12(1,1,1,1)$ and the vertex $x = (1,1,1,-1)$: there $t = 1$, $r = \sqrt3$ and $t + k r = 2$ (Figure 1a). So the constant $k(R)$ cannot be increased at $R = 2$.

## 6. The set $U_{46}$ and the reduction by $I_h$

Let $\phi = (1+\sqrt5)/2$. In $e_1^\perp \cong \mathbb{R}^3$ let $V_{\mathrm{ico}}$ be the $12$ unit vectors $\sigma(0, \pm1, \pm\phi)/\sqrt{\phi+2}$ and $V_{\mathrm{dod}}$ the $20$ unit vectors $(\pm1,\pm1,\pm1)/\sqrt3$ and $\sigma(0, \pm\phi, \pm\phi^{-1})/\sqrt3$, where $\sigma$ runs over cyclic permutations. Put $c_0 := 161/289$ and $s_0 := 240/289$, so that $c_0^2 + s_0^2 = 1$. Define
$$U_{46} := \{\pm e_1\} \cup \{\pm(c_0, s_0 v) : v \in V_{\mathrm{ico}}\} \cup \{(0, w) : w \in V_{\mathrm{dod}}\}.$$
The first coordinates lie in the disjoint sets $\{\pm1\}$, $\{\pm c_0\}$ and $\{0\}$, so $U_{46}$ has $2 + 24 + 20 = 46$ elements, and $U_{46} = -U_{46}$ (Figure 1b).

**Lemma 4.** *Let $\hat v_5 := (0,1,\phi)/\sqrt{\phi+2} \in V_{\mathrm{ico}}$, $\hat v_3 := (1,1,1)/\sqrt3 \in V_{\mathrm{dod}}$, $e_x := \tfrac12(\phi^{-1}, \phi, 1)$, and $a := \phi/\sqrt{\phi+2}$, $a' := 1/\sqrt{\phi+2}$, $b := \phi/\sqrt3$, $b' := \phi^{-1}/\sqrt3$.*

1. *With $e_y := (\hat v_5 - a e_x)/a'$ and $e_z := (\hat v_3 - b e_x)/b'$, the triple $(e_x, e_y, e_z)$ is an orthonormal basis, and $\hat v_5 = a e_x + a' e_y$, $\hat v_3 = b e_x + b' e_z$.*
2. *The icosahedral group $I_h \subset O(3)$ (order $120$) preserves $V_{\mathrm{ico}}$ and $V_{\mathrm{dod}}$. For every $u \in S^2$ some $g \in I_h$ maps $u$ into the spherical triangle $\Delta := \{x e_x + y e_y + z e_z \in S^2 : y \ge 0,\ z \ge 0,\ \phi y + \phi^2 z \le x\}$.*
3. *Every point of $\Delta$ has parameters $(p,q) \in [0,1]^2$ such that, with $y_0 = \phi^{-1}p$, $z_0 = \phi^{-2}(1-p)q$ and $N = \sqrt{1 + y_0^2 + z_0^2}$,*
$$\alpha := \langle u', \hat v_5\rangle = \frac{a + a' y_0}{N}, \qquad \beta := \langle u', \hat v_3\rangle = \frac{b + b' z_0}{N}.$$

*Proof.* (1) With $v_5 = (0,1,\phi)$, $v_5' = (1,\phi,0)$, $v_3 = (1,1,1)$, $v_3' = (0,\phi,\phi^{-1})$, and using $\phi^2 = \phi + 1$: $\|e_x\|_2 = 1$; $v_5 + v_5' = v_3 + v_3' = 2\phi e_x$; and $e_y = \tfrac12(v_5 - v_5')$, $e_z = \tfrac\phi2(v_3 - v_3')$ are unit vectors orthogonal to $e_x$ and to each other, with $v_5 = \phi e_x + e_y$ and $v_3 = \phi e_x + \phi^{-1}e_z$.

(2) Let $n_3 := e_x - \phi e_y - \phi^2 e_z$. The reflections in $e_y^\perp$, $e_z^\perp$ and $n_3^\perp$ preserve $V_{\mathrm{ico}}$ and $V_{\mathrm{dod}}$ and generate a group of order $120$; this is checked in exact $\mathbb{Q}(\sqrt5)$ arithmetic by Check 1 of the verifier. Given $u$, first apply $g_1 \in I_h$ so that among $V_{\mathrm{ico}}$ the vertex $\hat v_5$ has the largest inner product with $g_1 u$ ($I_h$ is transitive on $V_{\mathrm{ico}}$). Among the five vertices $W_5 \subset V_{\mathrm{dod}}$ nearest to $\hat v_5$, the stabiliser of $\hat v_5$ acts transitively; apply $g_2$ in that stabiliser so that $\hat v_3$ is the best vertex of $W_5$. If the result has negative inner product with $n_3$, apply the reflection in $n_3^\perp$, which fixes $\hat v_5$ and $\hat v_3$ and preserves $V_{\mathrm{ico}}$ and $W_5$. Since $v_5'/\sqrt{\phi+2} \in V_{\mathrm{ico}}$ and $v_3'/\sqrt3 \in W_5$, the final point $u'$ has $y = \tfrac{\sqrt{\phi+2}}{2}\langle u', \hat v_5 - v_5'/\sqrt{\phi+2}\rangle \ge 0$, $z = \tfrac{\phi\sqrt3}{2}\langle u', \hat v_3 - v_3'/\sqrt3\rangle \ge 0$, and $x - \phi y - \phi^2 z = \langle u', n_3\rangle \ge 0$.

(3) On $\Delta$, $x > 0$. Put $y_0 = y/x$, $z_0 = z/x$, $p = \phi y_0 \in [0,1]$, and $q = \phi^2 z_0/(1-p)$ if $p < 1$ ($q = 0$ if $p = 1$, which forces $z_0 = 0$). Then $u' = (1, y_0, z_0)/N$, and the inner products with $\hat v_5 = (a, a', 0)$ and $\hat v_3 = (b, 0, b')$ give the formulas. $\square$

## 7. Proof of Theorem 1

The proof has six steps. Table 2 shows where each is proved and how it is checked.

| Step | Statement | Used for | Proved in | Checked by |
|---|---|---|---|---|
| Covering from illumination | Proposition 1 | final step | Section 3 | Lean (internal lemma) |
| Normalisation | Lemma 1 | $B_2^4 \subseteq K$, contact decomposition, $\pm Re_1 \in \partial K$ | Section 4 | Lean (John's theorem, internal) |
| Gauge of the spindle | Lemma 2 | the test $\mu_{S_R} < 1$ | Section 4 | Lean (proved, not needed there); stress file |
| Outer body | Lemma 3 | $K \cap \{\|x_\perp\|_2 \ge 1\} \subseteq \Omega_R$ | Section 5 | Lean (audited statement); stress file (equality case) |
| Reduction by $I_h$ | Lemma 4 | four parameters $(R, \eta, p, q)$ | Section 6 | Python Check 1; stress file; Lean (internal) |
| Finite step | Computational result 1 | reduced statement | Section 7.2 | Python verifier; stress file; separate Lean certificate |

Table: Proof map of Theorem 1. "Internal" Lean lemmas are proved in the Lean project but their statements are not part of the audited interface (Section 8.2).

### 7.1 Reduction to a parameter box

Normalise $K$ as in Lemma 1. By Proposition 1 it suffices to find, for every $x \in \partial K$, some $q \in U_{46}$ and $\tau > 0$ with $x - \tau q \in \operatorname{int} S_R \subseteq \operatorname{int} K$; then $-q \in U_{46}$ illuminates $x$. Since $K$ and $U_{46}$ are symmetric we may assume $t := x_1 \ge 0$. Let $r := \|x_\perp\|_2$.

*Case $r < 1$.* Since $\|x\|_2 \ge 1$, $t > 0$. Take $q = e_1$ and $\tau = t$: then $x - \tau e_1 = (0, x_\perp)$ has norm $r < 1$, so it lies in $\operatorname{int} B_2^4 \subseteq \operatorname{int} S_R$.

*Case $r \ge 1$.* Write $x = (t, ru)$ with $u \in S^2$ and define
$$\Omega_R := \begin{cases} R B_2^4, & R \in [1, 37/20],\\ \{y : \|y\|_2 \le R,\ |y_1| + k(R)\|y_\perp\|_2 \le R\}, & R \in (37/20, 2].\end{cases}$$
Since $(37/20)^2 > 3$, Lemma 3 applies when $R > 37/20$, so $x \in \Omega_R$ in both cases. (For $R \in (\sqrt3, 37/20]$ the cone does not cut $RB_2^4 \cap \{\|y_\perp\|_2 \ge 1\}$, because $3R^4 - 15R^2 + 16 < 0$ there; Check 2 of the verifier checks the endpoint values exactly. Splitting at $37/20$ therefore loses nothing.)

Let $\lambda \ge 1$ be such that $x' := \lambda x = (t', r'u) \in \partial\Omega_R$. Then $r' \ge 1$. The slope $s := t'/r'$ satisfies $0 \le s \le s_R$, so $s = \eta s_R$ with $\eta \in [0,1]$, and
$$r' = \frac{R}{\sqrt{1+s^2}} \ \ (R \le 37/20), \qquad r' = \min\Big(\frac{R}{\sqrt{1+s^2}}, \frac{R}{s + k(R)}\Big) \ \ (R > 37/20), \qquad t' = s r'.$$
Choose $g \in I_h$ with $u' := gu \in \Delta$ (Lemma 4). The map $1 \oplus g$ preserves $S_R$, $\mu_{S_R}$ and $U_{46}$, so we may replace $x'$ by $\tilde x' := (t', r'u')$. We test two directions of $U_{46}$, $q_{\mathrm{dod}} := (0, \hat v_3)$ and $q_{\mathrm{ico}} := (c_0, s_0\hat v_5)$, with three step sizes. Put $D := s_0 t' - c_0 r'\alpha$.

1. $q_{\mathrm{dod}}$, $\tau_1 = r'\beta > 0$: $\tilde x' - \tau_1 q_{\mathrm{dod}}$ has first coordinate $t'$ and perpendicular norm $r'\sqrt{1-\beta^2}$.
2. $q_{\mathrm{ico}}$, $\tau_2 = c_0 t' + s_0 r'\alpha > 0$: first coordinate $s_0 D$, perpendicular norm $\sqrt{c_0^2 D^2 + r'^2(1-\alpha^2)}$.
3. $q_{\mathrm{ico}}$, $\tau_3 = r'\alpha/s_0 > 0$: first coordinate $D/s_0$, perpendicular norm $r'\sqrt{1-\alpha^2}$.

Let $\mu_j(R, \eta, p, q)$ be $\mu_{S_R}$ of the $j$-th point, computed by Lemma 2. All of these are explicit functions of $(R, \eta, p, q) \in [1,2] \times [0,1]^3$.

*Reduced statement.* For every $(R, \eta, p, q) \in [1,2] \times [0,1]^3$ with $r' \ge 1$, $\min(\mu_1, \mu_2, \mu_3) < 1$.

Given the reduced statement, some $j$ gives $\mu_{S_R}(\tilde x' - \tau_j q_*) < 1$ with $q_* \in U_{46}$. Pull back by $(1 \oplus g)^{-1}$ to get $q \in U_{46}$ with $\mu_{S_R}(x' - \tau_j q) < 1$. Dividing by $\lambda \ge 1$ and using homogeneity gives $\mu_{S_R}(x - (\tau_j/\lambda)q) < 1/\lambda \le 1$. So $x - (\tau_j/\lambda) q \in \operatorname{int} S_R$, and Theorem 1 follows from Proposition 1. $\square$

### 7.2 Certification of the reduced statement

**Computational result 1.** *The reduced statement holds, with $\min(\mu_1, \mu_2, \mu_3) \le 0.984999963193163 \le 985/1000$.*

`verify_hadwiger_4d.py` proves this with integer interval arithmetic at fixed-point scale $10^{15}$, using only Python integers and `math.isqrt`, with outward rounding at every operation and no floating-point numbers. It splits $[1,2] \times [0,1]^3$ at $R = 37/20$ and subdivides adaptively. On each box it encloses $k(R)$ using the monotonicity of $k$, encloses $r'$, and discards the box if $r' < 1$ throughout. Otherwise it clamps $r'$ to $[1, \infty)$, encloses $\alpha$, $\beta$ and the coordinates of the three test points, and asserts $\alpha, \beta > 0$ (so $\tau_j > 0$). It then bounds each $\mu_j$ from above, by $\|p\|_2$ in general and by the cone formula of Lemma 2 where $s_R p_1 \ge \|p_\perp\|_2$ holds on the whole box. A box is accepted when one of the three bounds is at most $985/1000$. The script also checks that the volumes of the accepted boxes sum exactly to the volume of the domain, so the boxes cover it.

Output (Apple M5 Max (macOS 27.2.1), Python 3.15.3): $63{,}750$ boxes; $1{,}897$ discarded with $r' < 1$; $18{,}890$, $40{,}234$ and $2{,}729$ accepted by test points $1$, $2$ and $3$; largest certified bound $0.984999963193163$; volume sum exact. A coarser run at target $0.990$ uses $38{,}869$ boxes. The whole script took 4.3 s. Check 1 verifies in exact $\mathbb{Q}(\sqrt5)$ arithmetic the group of order $120$, the sets $V_{\mathrm{ico}}$, $V_{\mathrm{dod}}$ and $U_{46}$, and the facts about $\Delta$ used in Lemma 4. Check 2 verifies the exact numbers used for the split at $37/20$. The script does not check Lemma 3 or Lemmas 1 and 2; these are proved in Lean (Section 8).

A separate floating-point script, `test_polytopes_4d.py` (needs `numpy` and `scipy`), is a sanity check and not part of the proof. It recomputes the value $72.078584$ behind the bound of Arman, Bondarenko and Prymak. It also checks Lemma 3 and vertex illumination by $U_{46}$ on $9$ structured polytopes in John position (the cube, the 16-cell, the 24-cell, and some prisms and products) in random rotations fixing $e_1$, and on $200$ random symmetric polytopes in John position ($10{,}736$ vertices). It found no violation.

## 8. Lean 4 formalisation

The archive folder `lean/` contains a Lean 4 formalisation (Lean v4.33.1, Mathlib v4.33.1, revision pinned in `lake-manifest.json`). All Lean files were written for this record. They differ from those of version 2 only in docstrings, where references to unpublished notes were replaced by references to this paper.

### 8.1 The audited statements

`Hadwiger4DChallenge.lean` imports only `Mathlib.Analysis.InnerProductSpace.PiL2`, makes no definitions, and states four theorems with proof `sorry`. `Hadwiger4DSolution.lean` proves the same four statements. A script checks that each solution statement has the same kernel type as the challenge statement. In the first three theorems $K$ is a subset of $\mathbb{R}^4$ (Mathlib's `EuclideanSpace` on `Fin 4`) that is compact (`IsCompact K`), convex over $\mathbb{R}$ (`Convex`) and has nonempty interior (`(interior K).Nonempty`).

1. `hadwiger_4d_origin_symmetric_covering`. If $x \in K \Leftrightarrow -x \in K$, there are $0 < r < 1$ and $v_1, \dots, v_{23}$ with $K \subseteq \bigcup_{i=1}^{23}\big((rK + v_i) \cup (rK - v_i)\big)$.
2. `hadwiger_4d_centrally_symmetric_covering`. If $c + x \in K \Leftrightarrow c - x \in K$ for some centre $c$, there are $0 < r < 1$ and $v_1, \dots, v_{46}$ with $K \subseteq \bigcup_{i=1}^{46}(rK + v_i)$.
3. `hadwiger_4d_opposite_pairs_illumination`. Under the same hypothesis there are nonzero $d_1, \dots, d_{23}$ such that every $x$ in the frontier of $K$ has some $i$ and $t > 0$ with $x + t d_i \in \operatorname{int} K$ or $x - t d_i \in \operatorname{int} K$. This is the definition of illumination in Section 1.
4. `quadratic_john_cone_bound_nd`. A lemma about isotropic decompositions in $\mathbb{R}^n$, $n \ge 3$. The hypotheses are unit vectors $v_s$ and weights $c_s > 0$ with $\sum_s c_s = n$ and $\langle x, y\rangle = \sum_s c_s \langle v_s, x\rangle\langle v_s, y\rangle$ for all $x, y$; a unit vector $e$ and $R > \sqrt{n-1}$ with $|\langle v_s, Re\rangle| \le 1$ for all $s$; and a point $x$ with $|\langle v_s, x\rangle| \le 1$ for all $s$ and $\|x - \langle e, x\rangle e\|_2 \ge 1$. The conclusion is $|\langle e, x\rangle| + \frac{R^2-(n-1)}{\sqrt{R^2-1}}\|x - \langle e, x\rangle e\|_2 \le R$. The decomposition is a hypothesis, so this statement is not John's theorem. For $n = 4$ it is Lemma 3.

Statements 1 to 3 give $c_\pm(K) \le 46$ and $H_4^s \le 46$. They assert that suitable $r$, $v_i$ and $d_i$ exist. The stronger form of Theorem 1, in which one fixed set $U_{46}$ works after a linear map, is what the Lean proof constructs, but it is not part of the audited statements.

### 8.2 What is proved inside the project

The following are proved in Lean and used by the four theorems. Their statements are internal and were not audited line by line against the prose.

- John's theorem for origin-symmetric convex bodies in $\mathbb{R}^n$: a linear image contains $B_2^n$, lies in $\sqrt n\, B_2^n$, and has contact points and weights with $\sum c_s v_s v_s^\top = I_n$ and $|\langle v_s, x\rangle| \le 1$ on the body (`john_decomposition_symm_nd`, `Solution/JohnNd.lean`, line 657).
- The aligned position of Lemma 1, with $R \in [1, \sqrt n]$ and $\pm Re_1$ in the body (`exists_john_aligned_max`, `Solution/JohnNd.lean`, line 925).
- Proposition 1: opposite-pair illumination gives a covering by pairs of homothets (`covering_of_opposite_pairs_illumination`, `Solution/Basic.lean`).
- The gauge of $S_R$ (Lemma 2, `spindle_gauge_explicit`, `Solution/Spindle.lean`; proved, but not needed by the main proof), and the interior test used below (`mem_interior_spindle_of_theta`).
- The $I_h$ folding of Lemma 4 with the parameters $(p, q) \in [0,1]^2$ (`exists_ih_fold`, `Solution/Icosahedral.lean`, line 735). The reflection facts are checked in exact arithmetic in $\mathbb{Z}[\phi]$.
- Soundness of the box checker (`checkTree_sound`, `Solution/BoxCert.lean`, line 1270).

### 8.3 The Lean box certificate

The Lean proof does not formalise the Python run of Section 7.2. It uses a separate, much smaller certificate with its own parametrisation and its own checker.

*Polar cap.* As in Section 7.1, a boundary point $x$ with $x_1 \ge 0$ and $\|x_\perp\|_2 < 1$ is handled by the direction $e_1$, outside the certificate.

*Remaining points.* For $\|x_\perp\|_2 \ge 1$ the proof scales $x$ to $x' = (t', r'u) \in \partial\Omega_R$ as in Section 7.1, but parametrises it by the perpendicular radius $r' = 1 + \eta(R-1)$ with $\eta \in [0,1]$, so that $t' = \sqrt{R^2 - r'^2}$ for $R \le 37/20$ and $t' = \min\big(\sqrt{R^2 - r'^2},\ R - k(R)\, r'\big)$ for $R > 37/20$, where Lemma 3 is applied. After the $I_h$ folding the parameters are $(R, \eta, p, q) \in [1,2] \times [0,1]^3$.

*Certificate.* A binary tree of boxes splits $[1, 37/20] \times [0,1]^3$ into $51$ leaves and $[37/20, 2] \times [0,1]^3$ into $180$ leaves, $231$ leaves in all. Each leaf names one of the two test directions of Section 7.1, $q_{\mathrm{dod}} = (0, \hat v_3)$ ($60$ leaves) or $q_{\mathrm{ico}} = (c_0, s_0\hat v_5)$ ($171$ leaves), together with integer data at scale $10^4$: an enclosure of $t'$ on the box, a lower bound for $\beta$ (for $q_{\mathrm{dod}}$) or $\alpha$ (for $q_{\mathrm{ico}}$), a step size, and a number $\theta \in (-1, 1)$. The leaf test is the sufficient condition
$$\|y - \theta R e_1\|_2^2 < (1 - |\theta|)^2 \ \Longrightarrow\ y \in \operatorname{int} S_R,$$
which holds because $y$ is then a convex combination, with weight $|\theta| < 1$ on the pole, of the pole $\operatorname{sign}(\theta) R e_1$ and a point of the open unit ball. The checker `checkTree` evaluates these tests in integer arithmetic, with $\phi$ enclosed between $161803/10^5$ and $161804/10^5$. Lower bounds for $\alpha$ and $\beta$ on a box are taken from corner values; the Lean proof justifies this by a quasiconcavity lemma. The theorems `cert_lo_valid` and `cert_hi_valid` state that `checkTree` returns `true` on the two trees. They are proved by `decide`, so the Lean kernel evaluates the checker. `native_decide` is not used, and these two theorems depend only on the axiom `propext`.

*Relation to the Python verifier.* The two certificates share the reduction of Section 7.1 but differ in parametrisation ($\eta$ instead of the slope), in the interior test, in arithmetic (scale $10^4$ in Lean, $10^{15}$ in Python) and in size ($231$ leaves against $63{,}750$ boxes). The Python verifier therefore remains an independent second check of the finite step.

### 8.4 Build and audit

From `lean/` of the unpacked archive:

```
lake build Hadwiger4DChallenge Solution Hadwiger4DSolution
python3 scripts/check_clean.py .
bash scripts/audit.sh
```

Results of a fresh run from the unpacked version 3 archive (Apple M5 Max (macOS 27.2.1); logs in `logs/lean_*.log` and `logs/axioms.log`):

- The build succeeds in 41 s wall time with Lean 4.33.1. The only warnings are `declaration uses 'sorry'` for the four statements in the challenge file. Mathlib was not rebuilt: its build files were reused from an existing local build of the same Mathlib revision, so the time covers only the $12$ files of this project.
- `check_clean.py`, a text scan of the Lean sources outside comments, reports no `sorry` outside the challenge file and no `admit`, `axiom`, `native_decide`, `set_option`, `#eval`, `unsafe` or similar tokens ($12$ files, $6{,}646$ lines).
- `audit.sh` reports that all four solution statements have the same kernel type as the challenge statements, with no universe parameters. `#print axioms` gives `[propext, Classical.choice, Quot.sound]` for each of the four theorems and `[propext]` for `cert_lo_valid` and `cert_hi_valid`.
- Mutation tests: weakening $r < 1$ to $r \le 1$ in the first challenge statement makes `audit.sh` fail with a mismatch, and changing one integer in a certificate leaf makes `decide` fail.

For version 2, an independent referee pass carried out with an AI system rebuilt the project, repeated these checks and ran its own mutation tests. We have not replayed the proof through the kernel of a later Lean release.

## 9. How to verify

From the unpacked archive:

```
shasum -a 256 -c SHA256SUMS
cd verify
python3 verify_hadwiger_4d.py   # exact certificate of the reduced statement
python3 stress.py               # independent recomputation and mutation tests
python3 test_polytopes_4d.py    # optional float audit (numpy, scipy)
cd ../lean
lake build Hadwiger4DChallenge Solution Hadwiger4DSolution
bash scripts/audit.sh
```

The first Python command should end with `ALL EXACT CHECKS PASSED`. Its Check 3b line should read `boxes=63750, max_mu=0.984999963193163 < 1, witnesses={0: 1897, 1: 18890, 2: 40234, 3: 2729}, vol==S^4`. It took 4.3 s on an Apple M5 Max (macOS 27.2.1). Both Python scripts refuse to run under `python3 -O`, which would remove their assertions.

`stress.py` (Python standard library only; 5.3 s) tries to break the finite step and the exact facts around it. Every check in it asserts. (A) It rebuilds the symmetry group of $V_{\mathrm{ico}}$ and $V_{\mathrm{dod}}$ in exact $\mathbb{Q}(\sqrt5)$ arithmetic by a different route (each map is determined by the image of one edge of the icosahedron) and finds order 120; the three reflections of Lemma 4 lie in it. (B) A separately written box certifier, with integer interval arithmetic at the binary scale $5 \cdot 2^{50}$ and plain interval evaluation of $k(R)$, covers $[1,2] \times [0,1]^3$ at target $99/100$ with $42{,}781$ boxes whose volumes sum exactly to that of the domain. (C) At $14{,}985$ grid points with $r' \ge 1$ it builds the test points of Section 7.1 as explicit vectors in $\mathbb{R}^4$ with $50$-digit decimal arithmetic, compares them with the closed forms of Section 7.1 and Lemma 4(3), compares Lemma 2 with a direct maximisation over the polar body, and asserts $\min(\mu_1, \mu_2, \mu_3) < 985/1000$; the largest value found is $0.977926$, at $(R, \eta, p, q) = (2, 0, 0.625, 0)$. This part is a floating-point sanity check, not a proof. (D) It checks the equality case of Lemma 3 on the cube and the signs of $3R^4 - 15R^2 + 16$ at $R = 37/20$ and $R = 19/10$. (E) 10 mutations are rejected: two invalid direction data and a reflected test direction given to the main verifier, the main verifier's split check run at $R = 19/10$, a perturbed icosahedron, a dropped box and a target below the sampled maximum given to the second certifier, a raised constant in Lemma 3, a gauge formula without the factor $1/R$, and a halved step size.

The expected Lean output is listed in Section 8.4. Full logs of a fresh run from the unpacked archive are in `logs/`.

## 10. Scope and limits

- **What is proved.** $c(K) \le c_\pm(K) \le 46$ for every centrally symmetric convex body $K \subset \mathbb{R}^4$. The covering and illumination statements are formalised in Lean 4 as stated in Section 8.1; the form with one fixed set $U_{46}$ is proved in the text and constructed inside the Lean proof, but is not an audited Lean statement. Non-symmetric bodies are not covered (their John position only gives $K \subseteq 4B_2^4$).
- **Position.** The bound $46$ is not the best known. Prymak's preprint of 2 December 2026, published the same day as version 1 of this record and about five hours earlier (UTC), gives $32$, and later preprints give $30$, $28$ and $22$ (Section 2, Table 1). We have not checked any of them. The conjectured value is $16$, and we make no claim about the true value of $H_4^s$.
- **What the computer checks.** The Lean project checks the whole argument, from the hypotheses of Section 8.1 to the conclusions, including John's theorem, Proposition 1, Lemmas 1, 3 and 4 and the finite step (with its own $231$-leaf certificate); Lemma 2 is proved separately and not needed. Trust rests on the Lean kernel of version 4.33.1, on Mathlib, and on the reader's check that the four challenge statements say what Section 8.1 says. The Python certificate covers only the reduced statement of Section 7.1, together with the group facts in Lemma 4 and the numbers behind the split at $37/20$; it is an independent check of the finite step, not of the reduction.
- **Status of Lemma 3.** Lemma 3, the quadratic-form inequality from John's contact decomposition, is the step of the argument that is specific to this note. Its proof is given in full in Section 5. It is checked in Lean as `quadratic_john_cone_bound_nd`, for all $n \ge 3$, as a lemma whose hypothesis is an isotropic decomposition; in the 4D proof that decomposition comes from the Lean proof of John's theorem. The Python scripts do not check Lemma 3 (the floating-point audit tests it on sample polytopes, and the stress file tests its equality case).
- **Sources not read.** We did not read John (1948) or Lassak (1984); we cite them as stated in Ball (1992) and in Bezdek and Khan (2016, Theorem 2.4). For the preprints of Pieck, Prymak, Xiang, Peng and Wu, Uyar and the 22-direction note we read the statements cited here, not the proofs.
- **Review status.** Specialists in convex geometry have not reviewed this note. Version 1 and the Lean formalisation were each checked by an independent referee pass carried out with an AI system; this is not a substitute for specialist review.

## 11. AI disclosure

Text and code were produced with substantial help from AI systems; the author directed the work and is responsible for its content.

## References

- D. Aiger, S. Har-Peled, G. Žužić, *Hadwiger's covering conjecture in three dimensions*, arXiv:2611.32334 (2026).
- A. Arman, A. Bondarenko, A. Prymak, *On Hadwiger's covering problem in small dimensions*, Canad. Math. Bull. 68(4) (2025) 1239–1250, doi:10.4153/S0008439525000384, arXiv:2404.00547v1. Erratum: Canad. Math. Bull. (2026), doi:10.4153/S0008439526101957.
- A. Arman, J. S. Kaire, A. Prymak, *Hadwiger's conjecture for cap bodies*, arXiv:2510.25968 (2025).
- K. Ball, *Ellipsoids of maximal volume in convex bodies*, Geom. Dedicata 41(2) (1992), doi:10.1007/BF00182424.
- K. Bezdek, M. A. Khan, *The geometry of homothetic covering and illumination*, arXiv:1602.06040 (2016), Theorem 2.4.
- F. John, *Extremum problems with inequalities as subsidiary conditions*, in: Studies and Essays Presented to R. Courant, Interscience, New York, 1948, 187–204 (not read; as stated in Ball 1992).
- M. Lassak, *Solution of Hadwiger's covering problem for centrally symmetric convex bodies in $E^3$*, J. London Math. Soc. (2) 30(3) (1984) 501–511, doi:10.1112/jlms/s2-30.3.501 (not read; as stated in Bezdek and Khan, Theorem 2.4).
- Q. Peng, P. Wu, *Twenty-Eight Illuminating Directions for Centrally Symmetric Convex Bodies in Dimension Four*, Zenodo preprint, version 1.1.0 (13 December 2026), doi:10.5281/zenodo.25142738; version 1.0.0 doi:10.5281/zenodo.25139110; repository https://github.com/zxcipo753/hadwiger-covering-4d-symmetric-28.
- Q. Peng, P. Wu, *Illumination near the half-cube and beyond in dimension four*, Zenodo preprint, version 3.0.0 (6 December 2026), doi:10.5281/zenodo.24898215.
- C. Pieck, *A New Upper Bound $H_4^s \le 60$ for Hadwiger's Covering Problem on Centrally Symmetric Convex Bodies in $\mathbb{R}^4$*, Zenodo preprint (28 November 2026), doi:10.5281/zenodo.24619922 (concept DOI; version v1.0 doi:10.5281/zenodo.24619923, version v1.1 doi:10.5281/zenodo.24620286).
- A. Prymak, *Thirty-two illuminating directions for centrally symmetric convex bodies in $\mathbb{R}^4$*, Hexagon preprint hexagon:2612.00234v1 (dated 2 December 2026), https://hexagonmath.org/2612.00234v1.
- A. Prymak (as listed by Hexagon), *Twenty-two illuminating directions for centrally symmetric convex bodies in $\mathbb{R}^4$*, Hexagon preprint hexagon:2612.03105v1 (dated 16 December 2026), https://hexagonmath.org/2612.03105v1; repository https://github.com/andriyprm/illumination22. The title page names no author: it states that the text was generated by OpenAI's ChatGPT, that Andriy Prymak curates it and claims no authorship, and that no human verification is claimed.
- A. Prymak, V. Shepelska, *On the Hadwiger covering problem in low dimensions*, J. Geom. 111(3) (2020), article 42, doi:10.1007/s00022-020-00554-3, arXiv:1811.08962.
- A. R. Pullagurla, *Centrally symmetric convex bodies in $\mathbb{R}^4$ are illuminated by $23$ pairs of opposite directions*, Zenodo, version 1 (2 December 2026), doi:10.5281/zenodo.24763572; version 2, *Centrally symmetric convex bodies in $\mathbb{R}^4$ are illuminated by $23$ pairs of opposite directions (Lean 4 verified)* (3 December 2026), doi:10.5281/zenodo.24768640.
- W. R. Sun, B.-H. Vritsiou, *Illuminating 1-unconditional convex bodies in $\mathbb{R}^3$ and $\mathbb{R}^4$, and certain cases in higher dimensions*, Canad. J. Math. (2025), doi:10.4153/S0008414X25101260, arXiv:2407.11331.
- A. Uyar, *Improved Hadwiger Covering and Illumination Bounds in Dimensions Four through Eight, with a Lean 4 Proof of $H_4 \le 92$*, Zenodo preprint (5 December 2026), doi:10.5281/zenodo.24852143.
- C. Xiang, *Thirty illuminating directions for centrally symmetric convex bodies in dimension four*, Hexagon preprint hexagon:2612.01867v1 (dated 13 December 2026), https://hexagonmath.org/2612.01867v1; Zenodo version 1.0.0, doi:10.5281/zenodo.25138401.
