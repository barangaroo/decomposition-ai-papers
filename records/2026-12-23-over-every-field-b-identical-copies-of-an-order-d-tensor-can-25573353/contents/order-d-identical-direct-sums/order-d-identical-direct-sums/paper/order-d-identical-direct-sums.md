---
title: "Over every field, b identical copies of an order-d tensor can have rank about the (d−1)th root of b times one copy"
subtitle: "Unconditional for every tensor order from three on; at order three it also follows from an earlier record and Coppersmith's thin matrix multiplication bound"
author: "Aditya Reddy Pullagurla (decomposition.ai)"
date: "23 December 2026 · doi: 10.5281/zenodo.25573353 · Preprint, not peer reviewed"
fontsize: 11pt
geometry: margin=1in
colorlinks: true
linkcolor: black
urlcolor: blue
header-includes:
 - \usepackage{microtype}
 - \usepackage{booktabs}
 - \usepackage{array}
 - \usepackage{graphicx}
 - \renewcommand{\setminus}{\mathbin{\backslash}}
 - \setlength{\emergencystretch}{3em}
 - \sloppy
---

## Abstract

Let $R(T)$ be the rank of an order-$d$ tensor $T$ over a field $\mathbb{K}$, and let $T^{\oplus b}$ be the direct sum of $b$ copies of $T$ in disjoint coordinates. Chen and Friedland state the conjecture $R(T^{\oplus b})=bR(T)$ for identical copies of complex tensors. For every field $\mathbb{K}$, every order $d\ge3$, every $B\ge2$ and every $\varepsilon>0$ we prove, without unproved hypotheses, that there are order-$d$ tensors of arbitrarily large rank with
$$R(T^{\oplus b})\le b^{\frac1{d-1}+\varepsilon}R(T)\qquad(1\le b\le B),$$
and likewise for symmetric tensors under ordinary rank and under weighted symmetric rank. Hence the infimum of $R(T^{\oplus b})/(bR(T))$ over order-$d$ tensors lies in $[1/b,\,b^{-(d-2)/(d-1)}]$, and its infimum over all orders $d\ge3$ equals $1/b$ ($1/2$ for two copies). At order $3$ this is Theorem 1 of our earlier record doi:10.5281/zenodo.25555845, which assumed Keewoo Lee's unrefereed bound for thin matrix multiplication. That record's argument also works with Coppersmith's 1982 bound $O(N^2\log^2N)$, as stated by Lee, because polylogarithmic factors are absorbed into $b^{\varepsilon}$; over a finite field one applies that bound over an extension field and restricts scalars. So at order $3$ the result follows over every field from earlier work, the range for two identical order-$3$ copies is $[1/2,\,1/\sqrt2]$ over every field, and what is new is the case $d\ge4$. We also obtain concise symmetric tensors in prescribed dimension $n$ whose two-copy saving has the largest possible order $n^{d-1}$. The proof has two parts. The first generalizes the subset identity of the earlier record to an identity over nested flags of copy labels, which splits $b$ copies along $d-1$ mode cuts. The second is a self-contained estimate, valid over every field, for a thin order-$d$ star-contraction tensor: its rank is $L^{d-1}$ up to a polylogarithmic factor. At order $3$ such a bound over every field follows from Coppersmith's bound, and at order $4$ the exponent $d-1$ was known over $\mathbb{C}$, for a much larger thin dimension, from a lemma of Christandl and Zuiddam on their dome tensor. The estimate comes from a border-rank identity on a grid of side $2d-1$ or $2d$, an all-orders variant of constructions of Schönhage and of Christandl, Gesmundo, Michałek and Zuiddam, followed by Kronecker powering, Lagrange interpolation and restriction of scalars. All proofs are written out in full. Three exact Python programs check finite instances of the identities and constants, and they reject 5 mutations. This preprint has not been peer reviewed.

## 1. Introduction and prior work

Throughout, $\mathbb{K}$ is a field and $d\ge3$. The **rank** $R(T)=R_{\mathbb{K}}(T)$ of $T\in V_1\otimes\dots\otimes V_d$ is the least number of rank-one tensors $v_1\otimes\dots\otimes v_d$ summing to $T$. In a direct sum $T_1\oplus T_2$ all $d$ factor spaces split, and $T^{\oplus b}$ denotes $b$ copies of $T$ in disjoint coordinates on every mode. Always $R(T)\le R(T^{\oplus b})\le bR(T)$, the first inequality by projection onto one copy. Equivalently, $T^{\oplus b}$ is the Kronecker product of $T$ with the unit tensor $G(b,d)=\sum_{i=1}^be_i^{\otimes d}$, of rank $b$.

**Prior work.** Strassen's direct sum conjecture, as stated by Chen and Friedland (arXiv:1708.08578v2, equation (4)), asserts $R(T_1\oplus T_2)=R(T_1)+R(T_2)$. Shitov (arXiv:1712.08660v1, Theorem 4) disproved it over every infinite field with two different summands, and Siyuan Li (Hexagon preprint 2612.04423v1) gave two different binary tensors with the same property. Chen and Friedland (arXiv:1708.08578v2, equations (5)–(6) and Lemma 2) state the restricted conjecture $R(T^{\oplus k})=kR(T)$ for identical copies of complex tensors of any order and note its equivalence with multiplicativity of rank under Kronecker product with $G(k,d)$. On MathOverflow, Nick Chen (question 444412) asked whether $R(T_1\oplus T_2)\ge c\,(R(T_1)+R(T_2))$ for some uniform $c>1/2$. Shitov's answer (9 December 2026, order four, every field) and Jin Xie's answer (14 December 2026, order three, over $\mathbb{C}$) give pairs of *different* tensors whose joint rank over the sum of ranks tends to $1/2$; neither answer is refereed. Jianze Li (arXiv:2611.04502v1, Open Problem 8.1) asks, over $\mathbb{R}$ and $\mathbb{C}$, how sharply direct-sum savings of order-$3$ tensors can be bounded.

For border rank, Schönhage's construction for partial matrix multiplication gives two order-$3$ tensors whose direct sum has border rank smaller than the sum of their border ranks (as reviewed by Christandl, Gesmundo, Michałek and Zuiddam, arXiv:2007.05458v2, Section 2.4, and by Lee, arXiv:2612.07975v2, Section 3). Christandl, Gesmundo, Michałek and Zuiddam give such examples for order four and higher. Their Construction 4 and Theorem 3.5 show, over $\mathbb{C}$, that the order-$4$ star tensor $P_3(n+1)$ of Section 3 plus the unit tensor $U_3(M(n,n,n))$ on its three leaves, where $M(n,n,n)=n^3/4$ for even $n$ (their Lemma 3.4), has border rank $(n+1)^3+1$. The decomposition is a sum over a grid minus the all-ones term, which is the template of our Proposition 5. Proposition 5 at $d=4$ adds only the rank-$2$ unit tensor $U_3(2)$, so it is weaker than their Theorem 3.5. Their Section 4.3 bounds the exponent of the Kronecker product of these two summands, the dome tensor, which is exactly our $S_3(L;u)$. The dome tensor was introduced by Christandl and Zuiddam (arXiv:1606.04085v3), whose Lemma 4.2 states $\omega(T(\mathrm{dome}_{1,4}))=12$: in our notation, $S_3(L;L^{1/4})$ has rank $L^{3+o(1)}$ over $\mathbb{C}$. This is the case $d=4$ of (8) over $\mathbb{C}$ with $\alpha=1/4$, a much larger exponent than $\alpha_4(7)\approx1.0\times10^{-3}$.

For identical copies, our earlier record (doi:10.5281/zenodo.25555845) treats order $3$. Assuming Keewoo Lee's theorem that $\langle N,N,\lfloor N^{1/10}\rfloor\rangle$ has rank $O(N^2)$ over every field (arXiv:2612.07975v2, Theorem 1.1; not refereed), its Theorem 1 gives order-$3$ tensors of arbitrarily large rank with $R(T^{\oplus b})\le b^{1/2+\varepsilon}R(T)$ for $1\le b\le B$, and its Corollary 2 sharpens this to $(1+\delta)\sqrt b$. Unconditionally, its Theorem 6 gives tensors of every rank $r\ge 992\,000$ with $R(T\oplus T)\le2r-g$, where $n$ is the largest even integer with $155n^2\le r$ and $g=n(n-78)/4+2\ge\max\{42,\lceil r/25\,000\rceil\}$. At $r=155n^2$ this gives $R(T\oplus T)/(2R(T))\le1-g/(310n^2)$, and $g/(310n^2)$ increases to $1/1240$; so the record states the unconditional two-copy range as $[1/2,\,1-1/1240]$ (its Section 10). For thin matrix multiplication, Lee (Section 4, Theorem 4.1) states Coppersmith's 1982 bound, doi:10.1137/0211037, namely rank $O(N^2\log^2N)$ for $\langle N,N,\lfloor N^{\alpha_0}\rfloor\rangle$, $\alpha_0=2/(5\log5)$, over fields with at least $N$ elements. Lee removes the logarithmic factor and the field-size condition for each fixed $\alpha<\alpha_0$. As the Remark after Theorem 1 explains, Coppersmith's bound already makes the record's Theorem 1 unconditional over every field (with restriction of scalars for finite fields); the record did not note this.

**Results.** Theorem 1 gives identical-copy savings $R(T^{\oplus b})\le b^{1/(d-1)+\varepsilon}R(T)$ for every order $d\ge3$ over every field, in ordinary rank and in both symmetric rank models, with no unproved hypothesis. At $d=3$ it is Theorem 1 of doi:10.5281/zenodo.25555845 without Lee's hypothesis; this case also follows over every field from that record's argument, Coppersmith's bound and restriction of scalars (Remark after Theorem 1), so at $d=3$ our proof is a self-contained alternative, not a new result. For $d\ge4$ the bound is below $1/\sqrt b$, and as $d\to\infty$ it tends to the projection floor $1/b$. Theorem 2 is the ingredient that replaces Lee's theorem: over every field, the thin order-$d$ star-contraction tensor $S_{d-1}(L;u)$ with $u\le\frac12L^{\alpha_d}$ has rank between $L^{d-1}$ and $L^{d-1}$ times a polylogarithmic factor, with the explicit bound (6) along a sequence of sides. At $d=3$, $S_2(L;u)$ is the matrix multiplication tensor $\langle L,u,L\rangle$, and Theorem 2 recovers the exponent of Coppersmith's bound over every field, with a smaller exponent range. At $d=4$, $S_3(L;u)$ is the dome tensor, and the exponent statement (8) is known over $\mathbb{C}$ with $\alpha=1/4$ (Christandl and Zuiddam, Lemma 4.2). What Theorem 2 adds is a rank bound with a polylogarithmic factor that holds over every field, including small finite fields, for every order $d\ge4$; at $d=3$ such a bound follows from Coppersmith's bound and restriction of scalars (Remark after Theorem 1). Theorem 3 bounds $R(T^{\oplus k})$ for every order-$d$ cube of large side. Theorem 4 gives concise symmetric tensors in prescribed dimension $n$ with two-copy saving of order $n^{d-1}$, the largest possible order.

**Methods and credit.** Proposition 8 generalizes the subset identity of doi:10.5281/zenodo.25555845 (Lemma 14) from subsets to nested flags of copy labels; for $d=3$ the two identities coincide. The deduction of Theorems 1 and 4 from Theorem 3 (Sections 5 and 6, Step 1) follows the proofs of Theorem 1 and Corollary 3 of that record and its Lemma 13 (high-rank inputs and the inclusion–exclusion symmetrization), here written for order $d$. Proposition 5 is a border-rank identity of the kind of Schönhage's construction for partial matrix multiplication (doi:10.1137/0210032), as reviewed by Lee (Section 3) and by Christandl, Gesmundo, Michałek and Zuiddam (Section 2.4). Its template, a sum of rank-one terms over a grid minus the all-ones term, is that of their Construction 4 (Theorem 3.5) at order $4$, which absorbs a much larger second summand. The passage from Proposition 5 to Theorem 2 follows the outline of Coppersmith's argument (doi:10.1137/0211037) as reviewed by Lee (Section 4): Kronecker powering, keeping one binomial class, and interpolation; the binomial expansion of Kronecker powers of a direct sum is also Proposition 2.6 of Christandl, Gesmundo, Michałek and Zuiddam. We did not read Schönhage's or Coppersmith's papers and cite them only through these reviews. What we add is the order-$d$ flag identity; a grid identity for every order $d\ge3$ whose frequencies make every proper partial sum nonzero modulo $m$; and the field-independent bookkeeping (choice of $m\in\{2d-1,2d\}$ coprime to the characteristic, interpolation over an extension, restriction of scalars) that turns it into a rank bound with a polylogarithmic factor over every field, including $\mathbb{F}_2$, which is new for $d\ge4$.

**Prior-work search.** On 23 December 2026 we searched arXiv, OpenAlex, TheoremSearch, zbMATH Open, Zenodo, GitHub (repositories and code), MathOverflow and the web for direct sums of identical tensors, the restricted and weak forms of Strassen's conjecture, savings for higher-order tensors and thin rectangular matrix multiplication over every field, and we listed the works citing Chen and Friedland, Shitov, Jianze Li and Lee. The arXiv interface refused four of our automated queries, which we repeated by web search. This search missed the two papers of Christandl, Gesmundo, Michałek and Zuiddam and of Christandl and Zuiddam discussed above; a referee pointed them out, and on 24 December 2026 we read both at source. They concern border-rank non-additivity and the exponent of the dome tensor, not identical copies. We found no earlier proof of Theorems 1, 3 and 4 for $d\ge4$, of the flag identity (Proposition 8), or of a rank bound for $S_{d-1}(L;u)$ with a polylogarithmic factor over every field for $d\ge4$. At $d=3$ such a bound follows over every field from Coppersmith's bound and restriction of scalars, and with it Theorem 1 follows from our earlier record; at $d=4$ the exponent (8) was known over $\mathbb{C}$ (Christandl and Zuiddam). The public search log is in the archive. This is not a claim of priority.

Figure 1 shows the bounds of Theorem 1, Table 1 compares the results with earlier ones, and Table 2 lists the parameters for small orders.

\begin{figure}[htbp]
\centering
\includegraphics[width=\textwidth]{figures/fig1_order_d_ratios.pdf}
\caption{(a) The upper bound $b^{-(d-2)/(d-1)}$ of Theorem 1 on $\inf_T R(T^{\oplus b})/(bR(T))$ for $b=2,3,4$ and $3\le d\le12$ (solid lines with markers), and the projection floor $1/b$ (dashed lines). (b) The two-copy saving fraction $1-2^{-(d-2)/(d-1)}$ guaranteed by Theorem 1 up to any $\varepsilon>0$, the order-$3$ value $1-1/\sqrt2$ (dotted) and the ceiling $1/2$ (dashed). Both panels plot the exact formulas; drawn by \texttt{paper/figures/make\_fig1.py}.}
\end{figure}

\begin{table}[tbp]
\centering
\footnotesize
\renewcommand{\arraystretch}{1.15}
\caption{Direct sums with rank or border-rank savings, and bounds for thin contraction tensors ($P_r$, $U_r$, $S_r$ as in Section 3; $\underline{R}$ is border rank). ``Not refereed'' marks preprints and forum answers.}
\begin{tabular}{@{}>{\raggedright\arraybackslash}p{3.9cm}>{\raggedright\arraybackslash}p{4.6cm}>{\raggedright\arraybackslash}p{6.3cm}@{}}
\toprule
\textbf{Source} & \textbf{Setting} & \textbf{Statement} \\
\midrule
Shitov, arXiv:1712.08660v1, Thm.~4 & Two different order-3 tensors, every infinite field & $R(T_1\oplus T_2)<R(T_1)+R(T_2)$ \\
Siyuan Li, Hexagon 2612.04423v1 (not refereed) & Two different binary order-3 tensors & Ranks $2\,960\,893$ each, joint rank $\le5\,921\,784$ \\
Shitov, MathOverflow 518543 (not refereed) & Different order-4 tensors, every field & Joint rank over sum of ranks tends to $1/2$ \\
Xie, MathOverflow 519681 (not refereed) & Different order-3 tensors over $\mathbb{C}$ & Joint rank over sum of ranks tends to $1/2$ \\
Our earlier record [9], Thm.~1 and Cor.~2 (not refereed) & Identical order-3 copies, every field, assuming Lee's theorem & $R(T^{\oplus b})\le b^{1/2+\varepsilon}R(T)$; $(1+\delta)\sqrt b\,R(T)$ \\
Our earlier record [9], Thm.~6 (not refereed) & Identical order-3 copies, every field, unconditional & $R(T\oplus T)\le2r-\max\{42,\lceil r/25\,000\rceil\}$ for every rank $r\ge 992\,000$ \\
Coppersmith (1982), as stated by Lee, Thm.~4.1 & $\langle N,N,\lfloor N^{\alpha_0}\rfloor\rangle$, fields with $\ge N$ elements & Rank $O(N^2\log^2N)$ \\
Lee, arXiv:2612.07975v2, Thm.~1.1 (not refereed) & $\langle N,N,\lfloor N^{\alpha}\rfloor\rangle$, $\alpha<\alpha_0$, every field & Rank $\Theta_\alpha(N^2)$ \\
Christandl, Gesmundo, Michałek, Zuiddam, arXiv:2007.05458v2, Thm.~3.5 & Order 4, border rank, over $\mathbb{C}$; $n$ even & $\underline{R}(P_3(n+1)\oplus U_3(n^3/4))=(n+1)^3+1$ \\
Christandl, Zuiddam, arXiv:1606.04085v3, Lemma~4.2 & Dome tensor $S_3(L;u)$, $u=L^{1/4}$, over $\mathbb{C}$ & Rank $L^{3+o(1)}$ \\
\textbf{This paper, Theorem 1} & \textbf{Identical order-$d$ copies, every $d\ge3$, every field, unconditional} (at $d=3$ also from [9] with Coppersmith's bound and restriction of scalars) & $R(T^{\oplus b})\le b^{1/(d-1)+\varepsilon}R(T)$; infimum over all orders $=1/b$ \\
\textbf{This paper, Theorem 2} & \textbf{Thin order-$d$ star contraction, every $d\ge3$, every field} (at $d=3$ also from Coppersmith's bound and restriction of scalars) & $L^{d-1}\le R(S_{d-1}(L;u))\le L^{d-1}\,\mathrm{polylog}(L)$ for $u\le\frac12L^{\alpha_d}$ \\
\textbf{This paper, Theorem 4} & \textbf{Concise symmetric order-$d$ tensors in dimension $n$} & Two-copy saving of exact order $n^{d-1}$ in both symmetric models \\
\bottomrule
\end{tabular}
\end{table}

## 2. Results

For symmetric order-$d$ tensors in $V^{\otimes d}$ let $\mathcal{P}_d(V):=\operatorname{span}_{\mathbb{K}}\{u^{\otimes d}:u\in V\}$. For $T\in\mathcal{P}_d(V)$ the **weighted symmetric rank** $R_{s,\mathbb{K}}(T)$ is the least $r$ with $T=\sum_{\nu=1}^rc_\nu u_\nu^{\otimes d}$, $c_\nu\in\mathbb{K}$, $u_\nu\in V$. When $\operatorname{char}\mathbb{K}=0$ or $\operatorname{char}\mathbb{K}>d$, $\mathcal{P}_d(V)$ is the space of all symmetric tensors and is identified with homogeneous polynomials of degree $d$; then $R_{s,\mathbb{K}}$ is the Waring rank over an algebraically closed field (and over $\mathbb{R}$ for odd $d$), and the signed real Waring rank over $\mathbb{R}$ for even $d$.

**Theorem 1 (Identical copies in every order).** *Let $\mathbb{K}$ be any field, $d\ge3$, $B\ge2$ and $\varepsilon>0$. There exist nonzero order-$d$ tensors $T$ over $\mathbb{K}$ of arbitrarily large rank such that*
$$
R_{\mathbb{K}}(T^{\oplus b}) \;\le\; b^{\frac{1}{d-1} + \varepsilon}\, R_{\mathbb{K}}(T) \qquad (1 \le b \le B).
\tag{1}
$$
*The same holds separately for symmetric tensors $T\in\mathcal{P}_d(V)$ under $R_{\mathbb{K}}$ and under $R_{s,\mathbb{K}}$. Consequently, for every $d\ge3$ and $b\ge2$,*
$$
\frac{1}{b} \;\le\; \inf_{T \neq 0} \frac{R_{\mathbb{K}}(T^{\oplus b})}{b\,R_{\mathbb{K}}(T)} \;\le\; b^{-\frac{d-2}{d-1}},
\qquad
\frac{1}{b} \;\le\; \inf_{T \in \mathcal{P}_d \setminus \{0\}} \frac{R_{s,\mathbb{K}}(T^{\oplus b})}{b\,R_{s,\mathbb{K}}(T)} \;\le\; b^{-\frac{d-2}{d-1}},
\tag{2}
$$
*where the first infimum is over nonzero order-$d$ tensors, and over all orders*
$$
\inf_{d \ge 3}\; \inf_{T \neq 0} \frac{R_{\mathbb{K}}(T^{\oplus b})}{b\,R_{\mathbb{K}}(T)}
\;=\;
\inf_{d \ge 3}\; \inf_{T \in \mathcal{P}_d \setminus \{0\}} \frac{R_{s,\mathbb{K}}(T^{\oplus b})}{b\,R_{s,\mathbb{K}}(T)}
\;=\; \frac{1}{b}.
\tag{3}
$$
*In terms of Kronecker products, $R_{\mathbb{K}}(G(b,d)\boxtimes T)/(R_{\mathbb{K}}(G(b,d))R_{\mathbb{K}}(T))=R_{\mathbb{K}}(T^{\oplus b})/(bR_{\mathbb{K}}(T))$, so the same bounds hold for this ratio.*

**Remark (order 3 from Coppersmith's bound).** Over every field, the case $d=3$ of Theorem 1 also follows from Coppersmith's bound. Lee (arXiv:2612.07975v2, Theorem 4.1) states it as $R(\langle N,N,\lfloor N^{\alpha_0}\rfloor\rangle)=O(N^2\log^2N)$ over every field with at least $N$ elements, $\alpha_0=2/(5\log5)$, with a constant independent of the field. Since the rank of a matrix multiplication tensor $\langle a,b,c\rangle$ does not change when $a,b,c$ are permuted, and $S_2(L;u)=\langle L,u,L\rangle$, this gives $R(S_2(L;u))=O(L^2\log^2L)$ for $u\le L^{\alpha_0}$ over every field with at least $L$ elements. Over a field $\mathbb{K}$ with fewer than $L$ elements, apply it over the extension of degree $e=\lceil\log_{|\mathbb{K}|}L\rceil\le\log_2L+1$ and use Lemma 7(c), which costs a factor $e^2$: $R_{\mathbb{K}}(S_2(L;u))=O(L^2\log^4L)$. This is the polylogarithmic bound of Theorem 2 at $d=3$ over every field, with the larger range $u\le L^{\alpha_0}$. Using it in place of Theorem 2 in Section 4.1, with a block side $L$ that depends only on $k$ and satisfies $L^{\alpha_0}\ge2^{b_k}$, gives (11) at $d=3$ with a factor polylogarithmic in $k$, and Section 5 absorbs such factors into $b^{\varepsilon}$. The proof of Theorem 1 of doi:10.5281/zenodo.25555845 uses Lee's bound in the same place, through its Lemma 15. There Lemma 15 is applied, in the proof of its bound (4.3), with $L=\lceil d/n\rceil$, where $d$ denotes the side of the cube in that record, so with Coppersmith's factor $\log^2L$ the bound would depend on the cube side; the argument goes through only after first tiling into blocks whose side depends only on $k$, as Sections 3.1 and 4.1 do. So at $d=3$ the result follows from earlier work over every field, and the proof given here is a self-contained alternative that does not use Coppersmith's paper.

**Theorem 2 (Thin star contraction over every field).** *For integers $d \ge 3$, $L \ge 1$ and $u \ge 1$, define the order-$d$ thin $(d-1)$-way star-contraction tensor over $\mathbb{K}$ by*
$$
S_{d-1}(L;\, u) \;:=\; \sum_{s=1}^{u} \sum_{x \in [L]^{d-1}} e_{x_1, s} \otimes e_{x_2, s} \otimes \dots \otimes e_{x_{d-1}, s} \otimes e_{x_1, \dots, x_{d-1}}
\;\in\; (\mathbb{K}^{uL})^{\otimes (d-1)} \otimes \mathbb{K}^{L^{d-1}}.
\tag{4}
$$
*(For $d = 3$, $S_2(L; u) = \langle L, u, L \rangle$ is the tensor of multiplying an $L \times u$ by a $u \times L$ matrix.) Let $m \in \{2d-1, 2d\}$ with $\operatorname{char}\mathbb{K} \nmid m$ ($m = 2d - 1$ if $\operatorname{char}\mathbb{K} \nmid (2d - 1)$, and $m = 2d$ otherwise), put $M := m^{d-1} + 1$ and*
$$
\alpha_d(m) \;:=\; \frac{d - 1}{M \log_2 M} \;>\; 0.
\tag{5}
$$
*Let $E_1 := \mathbb{K}(\zeta_m)$ with $\zeta_m$ a primitive $m$-th root of unity in $\overline{\mathbb{K}}$, so $[E_1 : \mathbb{K}] \le \varphi(m) < m$. For every integer $b \ge 1$, put $N := M b - 1$ and $L_N := \lfloor \binom{N}{b}^{1/(d-1)} \rfloor m^{N-b}$. Then:*

1. *(Size)* $\frac{M^N}{2^{d-1}(N + 1)} \;\le\; L_N^{d-1} \;\le\; M^N$;
2. *(Border rank over $E_1$)* $\underline{R}_{E_1}\bigl(S_{d-1}(L_N;\, 2^b)\bigr) \;\le\; M^N \;\le\; 2^{d-1}(N + 1)\, L_N^{d-1}$, via an $E_1[\varepsilon]$-polynomial decomposition of total $\varepsilon$-degree at most $E = 2(d - 1) N$ whose coefficient of $\varepsilon^{(d-1)N}$ is $S_{d-1}(L_N; 2^b)$ and whose lower coefficients vanish;
3. *(Rank over $\mathbb{K}$)* with $e_N := [E_1 : \mathbb{K}]$ if $\mathbb{K}$ is infinite and $e_N := [E_1 : \mathbb{K}] \lceil \log_{|E_1|}(2(d-1)N + 1) \rceil \le \varphi(m)\lceil \log_2(2(d-1)N + 1) \rceil$ if $\mathbb{K}$ is finite,
$$
R_{\mathbb{K}}\bigl(S_{d-1}(L_N;\, 2^b)\bigr) \;\le\; e_N^{d-1}\,\bigl(2(d - 1) N + 1\bigr)\, 2^{d-1}(N + 1)\, L_N^{d-1}.
\tag{6}
$$
*Moreover, for every integer $L \ge M^{M/(d-1)}$ and every $1 \le u \le \frac{1}{2} L^{\alpha_d(m)}$ (in this range $\frac{1}{2} L^{\alpha_d(m)} \ge 1$),*
$$
L^{d-1} \;\le\; R_{\mathbb{K}}\bigl(S_{d-1}(L;\, u)\bigr) \;\le\;
\begin{cases}
C_d^{\infty}\, L^{d-1} (\log_2 L)^2 & (\mathbb{K}\text{ infinite}), \\
C_d^{\mathrm{fin}}\, L^{d-1} (\log_2 L)^2 (\log_2 \log_2 L)^{d-1} & (\mathbb{K}\text{ finite}),
\end{cases}
\tag{7}
$$
*for constants $C_d^{\infty}, C_d^{\mathrm{fin}}$ depending only on $d$. In particular, over every field and for every $0 \le \alpha \le \alpha_d(m)$,*
$$
\lim_{L \to \infty} \frac{\log R_{\mathbb{K}}\bigl(S_{d-1}(L;\, \lfloor L^\alpha \rfloor)\bigr)}{\log L} \;=\; d - 1.
\tag{8}
$$

**Theorem 3 (Flag identity and a bound for many copies of a cube).** *Let $d \ge 3$, $r := d - 1$, $k \ge 2$, and let $p_1 + \dots + p_r = k$ be a composition of $k$ into positive integers, with $n := \binom{k}{p_1, \dots, p_r}$. There is an explicit identity with integer coefficients (Proposition 8) that writes the $k$-copy diagonal tensor on $n$ nested flags as a sum over $r$ mode cuts of*
$$
n\left(p_1 + \sum_{t=2}^{r} \frac{p_t}{p_{t-1} + 1}\right)
\tag{9}
$$
*order-$r$ tensors, each of rank at most $(d - 1) k^{d - 2}$. Consequently, for every field $\mathbb{K}$ and every $k \ge k_0(d) := \max(3, d - 1)^{d - 1}$, setting $s := \lfloor k^{1/r} \rfloor$, $p_t := s^t$ ($1 \le t \le r - 1$), $p_r := k - \sum_{t=1}^{r-1} p_t$, $u_{\max} := (d - 1) k^{d - 2}$, $b_k := \lceil \log_2 u_{\max} \rceil$, $N_k := M b_k - 1$ and $L_k := L_{N_k}$, every order-$d$ tensor $T \in (\mathbb{K}^D)^{\otimes d}$ of side $D \ge n L_k$ satisfies*
$$
R_{\mathbb{K}}(T^{\oplus k}) \;\le\; (d + 1)\, 4^{d-1}\, e_{N_k}^{d-1}\, (N_k + 1)\bigl(2(d - 1) N_k + 1\bigr)\, k^{\frac{1}{d-1}}\, D^{d-1}.
\tag{10}
$$
*In particular, there is a constant $A_d$ depending only on $d$ such that for every field $\mathbb{K}$, every $k \ge 1$ and every $D \ge D_0(d, k)$, with $D_0(d,k)$ independent of $\mathbb{K}$,*
$$
R_{\mathbb{K}}(T^{\oplus k}) \;\le\; A_d\, k^{\frac{1}{d-1}} \bigl(\log_2(k + 2)\bigr)^2 \bigl(\log_2 \log_2(k + 4)\bigr)^{d-1}\, D^{d-1}
\tag{11}
$$
*(without the factor $(\log_2 \log_2(k + 4))^{d-1}$ when $\mathbb{K}$ is infinite).*

**Theorem 4 (Concise symmetric tensors in prescribed dimension).** *Let $\mathbb{K}$ be any field, $d \ge 3$, $B \ge 2$ and $\varepsilon > 0$. For every sufficiently large $n$ there is a concise symmetric tensor $T \in \mathcal{P}_d(\mathbb{K}^n)$ (every flattening along one mode has rank $n$) of rank $\Omega_{d,B,\varepsilon}(n^{d-1})$ satisfying (1) in ordinary rank, and separately a concise $T \in \mathcal{P}_d(\mathbb{K}^n)$ of weighted symmetric rank $\Omega_{d,B,\varepsilon}(n^{d-1})$ satisfying (1) in weighted symmetric rank. Moreover, over every field,*
$$
\max_{T \in \mathcal{P}_d(\mathbb{K}^n)} R_{s,\mathbb{K}}(T) \;\le\; (2^d - 1)\binom{n}{d - 1} + \sum_{s=1}^{d-1}\binom{n}{s}\binom{s + d - 1}{d} \;=\; O_d(n^{d-1}).
\tag{12}
$$
*Therefore the largest two-copy saving $2\mathcal{R}(T)-\mathcal{R}(T\oplus T)$ among concise $T \in \mathcal{P}_d(\mathbb{K}^n)$ has order exactly $n^{d-1}$ for $\mathcal{R} \in \{R_{\mathbb{K}}, R_{s,\mathbb{K}}\}$, and it is at least a fraction $1 - 2^{-(d-2)/(d-1)} - \varepsilon$ of $2 \mathcal{R}(T)$.*

**Computational result 9 (finite checks).** *The following hold exactly. Proposition 8 holds as an identity of integer coefficients for 12 compositions with $d\in\{3,4,5,6\}$ (2\,421 flags), with the counts (9) and the term bound $(d-1)k^{d-2}$. Over $\mathbb{F}_{101}$, for random tensors with $d=3,4,5$, the identity (17) with the mode-$t$ vectors of all flags sharing a key bundled into one vector reproduces $T^{\oplus k}$ entry by entry (1\,500\,704 entries; here mode $d$ carries only the flag); and the whole construction of Section 4.1, with block coordinates of side $2$ on every mode and an explicit decomposition of $S_{d-1}(2;u)$ (Strassen's for $d=3$, the defining one for $d=4,5$), reproduces $T^{\oplus k}$ entry by entry (988\,480 entries). For $3\le d\le8$ and $m\in\{2d-1,2d\}$, the frequency conditions in the proof of Proposition 5 (Properties (1) and (2)) hold modulo $m$, and the character sums in that proof are $0$ or $m^{d-1}$ as stated, computed in $\mathbb{Z}[z]/(\Phi_m(z))$ (by enumeration for $d=3,4$, by counting exponents for $5\le d\le8$). For $(d,m)=(3,5)$ and $(4,7)$ over $\mathbb{F}_{16}$ and $\mathbb{F}_8$, and $(3,6)$ over $\mathbb{F}_{25}$, the coefficients of $\varepsilon^0,\dots,\varepsilon^{d-2}$ in (14) vanish and the coefficient of $\varepsilon^{d-1}$ is as stated; Lemma 7 then yields explicit decompositions over the prime field of $P_2(5)\oplus U_2(2)$ and $P_3(7)\oplus U_3(2)$ over $\mathbb{F}_2$ and of $P_2(6)\oplus U_2(2)$ over $\mathbb{F}_5$. The elimination of Theorem 4, Step 2 runs over $\mathbb{F}_2$ for $(d,n)=(3,5),(4,4)$ and over $\mathbb{F}_3$ for $(d,n)=(4,3)$ within the bound (12). Every entry of Table 2, and $\alpha_3(6)$, is confirmed by exact integer-power bracketing and by 60-digit decimal arithmetic.*

\begin{table}[tbp]
\centering
\footnotesize
\renewcommand{\arraystretch}{1.15}
\caption{Parameters of Theorems 1 and 2 for small orders, with $m=2d-1$, which Theorem 2 uses when $\operatorname{char}\mathbb{K}\nmid 2d-1$. Otherwise $m=2d$, which changes $M$ and $\alpha_d(m)$ (for example $M=37$ and $\alpha_3(6)=1.0376\times10^{-2}$) but not the ratios of the last three columns. Values rounded to the digits shown; the roundings are checked by exact integer-power brackets in \texttt{verify/micro\_test.py} and by 60-digit decimals in \texttt{verify/independent\_check.py}.}
\begin{tabular}{@{}rrrrrrr@{}}
\toprule
$d$ & $m$ & $M=m^{d-1}+1$ & $\alpha_d(m)$ & $2^{-(d-2)/(d-1)}$ & $3^{-(d-2)/(d-1)}$ & $1-2^{-(d-2)/(d-1)}$ \\
\midrule
3 & 5 & 26 & $1.6365\times10^{-2}$ & 0.707107 & 0.577350 & 0.292893 \\
4 & 7 & 344 & $1.0350\times10^{-3}$ & 0.629961 & 0.480750 & 0.370039 \\
5 & 9 & 6\,562 & $4.8074\times10^{-5}$ & 0.594604 & 0.438691 & 0.405396 \\
6 & 11 & 161\,052 & $1.7949\times10^{-6}$ & 0.574349 & 0.415244 & 0.425651 \\
7 & 13 & 4\,826\,810 & $5.5987\times10^{-8}$ & 0.561231 & 0.400312 & 0.438769 \\
8 & 15 & 170\,859\,376 & $1.4981\times10^{-9}$ & 0.552045 & 0.389977 & 0.447955 \\
$\infty$ & & & & 0.5 & 0.333333 & 0.5 \\
\bottomrule
\end{tabular}
\end{table}

**Proof map.** Theorem 2 rests on Proposition 5, Lemma 6 and Lemma 7 (Section 3). Theorem 3 combines Proposition 8 with Theorem 2 (Section 4). Theorem 1 combines Theorem 3 with a counting lower bound and the symmetrization identity (22) (Section 5). Theorem 4 combines Theorem 1 with compression, padding and the elimination bound (12) (Section 6).

| Statement | Uses | Section |
|---|---|---|
| Proposition 5 (grid identity) | Character orthogonality on $\mathbb{Z}_m^{d-1}$ | 3 |
| Lemma 6 (block coalescing) | Linear maps do not increase rank | 3 |
| Lemma 7 (binomial maximum, interpolation, scalars) | Binomial expansion, Lagrange interpolation, projection $E_2\to\mathbb{K}$ | 3 |
| Theorem 2 | Proposition 5, Lemmas 6–7, tiling of $[L]^{d-1}$ | 3.1 |
| Proposition 8 (flag identity) | Telescoping over nested flags | 4 |
| Theorem 3 | Proposition 8, Theorem 2, balanced composition, padding | 4.1 |
| Theorem 1 | Theorem 3, counting bound (20), symmetrization (22)–(23) | 5 |
| Theorem 4 | Theorem 1, compression and padding, elimination (12) | 6 |

## 3. Proof of Theorem 2

Fix an order $d \ge 3$, put $r := d - 1 \ge 2$, and let $\mathbb{K}$ be any field. Since $\gcd(2d - 1, 2d) = 1$, at least one integer $m \in \{2d - 1, 2d\}$ is not divisible by $\operatorname{char}\mathbb{K}$; fix $m := 2d - 1$ if $\operatorname{char}\mathbb{K} \nmid (2d - 1)$ and $m := 2d$ otherwise. Let $\zeta_m \in \overline{\mathbb{K}}$ be a primitive $m$-th root of unity (which exists because $x^m - 1$ is separable over $\mathbb{K}$ as $\operatorname{char}\mathbb{K} \nmid m$), and set $E_1 := \mathbb{K}(\zeta_m)$. Then $[E_1 : \mathbb{K}] \le \varphi(m) < m$, and in $E_1$ we have the exact character orthogonality relation
$$
\sum_{x \in \mathbb{Z}_m} \zeta_m^{a x} \;=\;
\begin{cases}
m & \text{if } m \mid a, \\
0 & \text{if } m \nmid a,
\end{cases}
\qquad \text{with } m \neq 0 \text{ in } E_1.
\tag{13}
$$

Define the two building-block order-$d$ tensors:
$$
P_r(m) \;:=\; \sum_{x \in \mathbb{Z}_m^r} e_{x_1}^{(1)} \otimes e_{x_2}^{(2)} \otimes \dots \otimes e_{x_r}^{(r)} \otimes e_x^{(d)} \;\in\; (\mathbb{K}^m)^{\otimes r} \otimes \mathbb{K}^{m^r},
$$
$$
U_r(u) \;:=\; \sum_{s=1}^{u} f_s^{(1)} \otimes f_s^{(2)} \otimes \dots \otimes f_s^{(r)} \otimes f_0^{(d)} \;\in\; (\mathbb{K}^u)^{\otimes r} \otimes \mathbb{K}^1.
$$
Observe that $S_r(L; u) = P_r(L) \boxtimes U_r(u)$ is their Kronecker product.

**Proposition 5 (Linear-grid border identity).** *With $r = d - 1$ and $m \in \{2d - 1, 2d\}$ coprime to $\operatorname{char}\mathbb{K}$, the direct sum $P_r(m) \oplus U_r(2)$ admits a polynomial decomposition over $E_1[\varepsilon]$ of rank at most $M := m^r + 1$ and total $\varepsilon$-degree at most $2r$ whose coefficients of $\varepsilon^0, \varepsilon^1, \dots, \varepsilon^{r-1}$ vanish identically and whose coefficient of $\varepsilon^r$ equals $P_r(m) \oplus U_r(2)$.*

**Proof.** Define frequency vectors $v_1^{(j)}, w^{(j)} \in \mathbb{Z}^r$ for $j \in \{1, \dots, r\}$ by
$$
v_1^{(j)} := (2, 2, \dots, 2) \quad (1 \le j \le r - 1), \qquad v_1^{(r)} := (-2(r - 1), -2(r - 1), \dots, -2(r - 1)),
$$
and $w^{(j)} := \mathbf{e}_j - \mathbf{e}_{j+1} \in \mathbb{Z}^r$ (indices modulo $r$, where $\mathbf{e}_q$ is the $q$-th standard unit vector in $\mathbb{Z}^r$). Set $v_2^{(j)} := v_1^{(j)} + w^{(j)}$. We verify two modular nonvanishing properties:

1. *Proper nonempty subsets:* Let $\varnothing \neq S \subsetneq \{1, \dots, r\}$, let $\delta \in \{0, 1\}^S$, and choose any coordinate $q \in S$. The $q$-th coordinate of $\sum_{j \in S} (v_1^{(j)} + \delta_j w^{(j)})$ equals
   $$
   \sum_{j \in S} (v_1^{(j)})_q \;+\; \delta_q \mathbf{1}_{q \in S} - \delta_{q-1} \mathbf{1}_{q-1 \in S}.
   $$
   Since $\delta_q \mathbf{1}_{q \in S} - \delta_{q-1} \mathbf{1}_{q-1 \in S} \in \{-1, 0, 1\}$, we consider two cases:

   - If $r \notin S$, then $\sum_{j \in S} (v_1^{(j)})_q = 2|S| \in \{2, 4, \dots, 2(r - 1)\}$, so the $q$-th coordinate lies in $\{1, 2, \dots, 2r - 1\} = \{1, 2, \dots, 2d - 3\}$.
   - If $r \in S$, then $\sum_{j \in S} (v_1^{(j)})_q = 2(|S| - 1) - 2(r - 1) = -2(r - |S|) \in \{-2(r - 1), \dots, -2\}$, so the $q$-th coordinate lies in $\{-(2d - 3), \dots, -1\}$.
   Because $m \ge 2d - 1 > 2d - 3$, in both cases the $q$-th coordinate is strictly between $-m$ and $m$ and nonzero, hence $\not\equiv 0 \pmod{m}$.

2. *Full set:* For $S = \{1, \dots, r\}$ and $\delta \in \{0, 1\}^r$, we have $\sum_{j=1}^r v_1^{(j)} = \mathbf{0}$, so
   $$
   \sum_{j=1}^r \bigl(v_1^{(j)} + \delta_j w^{(j)}\bigr) \;=\; \sum_{j=1}^r (\delta_j - \delta_{j-1})\,\mathbf{e}_j.
   $$
   Each coordinate $\delta_j - \delta_{j-1}$ lies in $\{-1, 0, 1\}$. Since $m \ge 2d - 1 \ge 5 > 2$, this vector is $\equiv \mathbf{0} \pmod{m}$ if and only if $\delta_j = \delta_{j-1}$ for all $j$, i.e. $\delta = (0, \dots, 0)$ or $\delta = (1, \dots, 1)$.

Now work in the direct-sum ambient space $(\mathbb{K}^m \oplus \mathbb{K}^2)^{\otimes r} \otimes (\mathbb{K}^{m^r} \oplus \mathbb{K}^1)$ with basis vectors $A_a^{(j)}$ ($a \in \mathbb{Z}_m$) and $X_1^{(j)}, X_2^{(j)}$ on mode $j \in \{1, \dots, r\}$, and $D_x$ ($x \in \mathbb{Z}_m^r$) and $D_0$ on mode $d$. For each $j \in \{1, \dots, r\}$ and $x = (x_1, \dots, x_r) \in \mathbb{Z}_m^r$, define
$$
U^{(j)}(x) \;:=\; \zeta_m^{\langle v_1^{(j)}, x \rangle} X_1^{(j)} + \zeta_m^{\langle v_2^{(j)}, x \rangle} X_2^{(j)},
$$
where $\langle v, x \rangle = \sum_{q=1}^r v_q x_q \in \mathbb{Z}_m$. Consider the $M = m^r + 1$ rank-$1$ terms over $E_1[\varepsilon]$ given by
$$
\mathcal{T}(\varepsilon) \;:=\; \sum_{x \in \mathbb{Z}_m^r} \left[\bigotimes_{j=1}^r \bigl(A_{x_j}^{(j)} + \varepsilon U^{(j)}(x)\bigr)\right] \otimes \bigl(D_0 + \varepsilon^r D_x\bigr)
\;-\; \left[\bigotimes_{j=1}^r \left(\sum_{a \in \mathbb{Z}_m} A_a^{(j)}\right)\right] \otimes D_0.
\tag{14}
$$
By construction, $\mathcal{T}(\varepsilon)$ is a polynomial in $\varepsilon$ of total degree at most $2r$ (degree $r$ from the first $r$ factors plus degree $r$ from $D_0 + \varepsilon^r D_x$) and rank at most $m^r + 1$ over $E_1[\varepsilon]$. We compute $[\varepsilon^t]\mathcal{T}(\varepsilon)$ for $0 \le t \le r$:

- At $t = 0$: $\sum_{x \in \mathbb{Z}_m^r} (\bigotimes_{j=1}^r A_{x_j}^{(j)}) \otimes D_0$ cancels the subtracted rank-$1$ term identically, leaving $0$.
- At $1 \le t \le r - 1$: $D_x$ carries $\varepsilon^r$, so only $D_0$ contributes. The coefficient splits over subsets $S \subseteq \{1, \dots, r\}$ of size $|S| = t$ (selecting $\varepsilon U^{(j)}(x)$ for $j \in S$ and $A_{x_j}^{(j)}$ for $j \notin S$). For fixed $x_i$ ($i \notin S$) and fixed choice $\delta \in \{0, 1\}^S$ (picking $X_{1+\delta_j}^{(j)}$ for $j \in S$), the coordinates $x_q$ ($q \in S$) are summed freely over $\mathbb{Z}_m$, yielding the factor
  $$
  \prod_{q \in S} \left(\sum_{x_q \in \mathbb{Z}_m} \zeta_m^{\bigl(\sum_{j \in S} (v_1^{(j)} + \delta_j w^{(j)})_q\bigr) x_q}\right) \;=\; 0
  $$
  by Property (1) and character orthogonality (13). Thus $[\varepsilon^t]\mathcal{T}(\varepsilon) = 0$ for every $1 \le t \le r - 1$.

- At $t = r$: $D_x$ pairs with $\varepsilon^0$ from the first $r$ slots to produce $\sum_{x \in \mathbb{Z}_m^r} (\bigotimes_{j=1}^r A_{x_j}^{(j)}) \otimes D_x = P_r(m)$. Meanwhile, $D_0$ pairs with $\varepsilon^r$ from the first $r$ slots to give
  $$
  \begin{aligned}
  &\sum_{\delta \in \{0, 1\}^r} \left(\prod_{q=1}^r \sum_{x_q \in \mathbb{Z}_m} \zeta_m^{\bigl(\sum_{j=1}^r (v_1^{(j)} + \delta_j w^{(j)})_q\bigr) x_q}\right) \left(\bigotimes_{j=1}^r X_{1+\delta_j}^{(j)}\right) \otimes D_0
  \\ &\qquad =\; m^r \left(\bigotimes_{j=1}^r X_1^{(j)} + \bigotimes_{j=1}^r X_2^{(j)}\right) \otimes D_0
  \end{aligned}
  $$
  by Property (2) and (13). Since $m \neq 0$ in $E_1$, rescaling the basis vector $D_0 \mapsto m^{-r} D_0$ (a local invertible map on mode $d$) yields $[\varepsilon^r]\mathcal{T}(\varepsilon) = P_r(m) \oplus U_r(2)$. $\square$

**Lemma 6 (Block-coalescing restriction).** *For all positive integers $L_0, u_0$ and $M_1, \dots, M_r$, the tensor $S_r(M_1 L_0, \dots, M_r L_0;\, u_0) := \sum_{s=1}^{u_0} \sum_{y \in [M_1 L_0] \times \dots \times [M_r L_0]} (\bigotimes_{j=1}^r e_{y_j, s}) \otimes e_y$ is a linear restriction (image under a product of linear maps) of the direct sum $S_r(L_0; u_0)^{\oplus (M_1 \cdots M_r)}$.*

**Proof.** Index the $M_1 \cdots M_r$ disjoint direct-sum copies by $R = (R_1, \dots, R_r) \in [M_1] \times \dots \times [M_r]$. In the direct sum $S_r(L_0; u_0)^{\oplus (M_1 \cdots M_r)}$, the basis vectors are $e_{x_j, s}^{(R)}$ on mode $j \in \{1, \dots, r\}$ and $e_x^{(R)}$ on mode $d$, and the tensor is
$$
\sum_{R \in [M_1] \times \dots \times [M_r]} \sum_{x \in [L_0]^r} \sum_{s=1}^{u_0} \left(\bigotimes_{j=1}^r e_{x_j, s}^{(R)}\right) \otimes e_x^{(R)}.
$$
Apply the linear map $\phi_j$ on mode $j \in \{1, \dots, r\}$ sending $e_{x_j, s}^{(R)} \mapsto e_{(R_j, x_j), s}$ (forgetting all coordinates of $R$ other than $R_j$), and the bijection $\phi_d$ on mode $d$ sending $e_x^{(R)} \mapsto e_{(R_1, x_1), \dots, (R_r, x_r)}$. Under $\phi_1 \otimes \dots \otimes \phi_r \otimes \phi_d$, the direct sum maps identically to
$$
\sum_{s=1}^{u_0} \sum_{(R_1, x_1) \in [M_1] \times [L_0]} \dots \sum_{(R_r, x_r) \in [M_r] \times [L_0]} \left(\bigotimes_{j=1}^r e_{(R_j, x_j), s}\right) \otimes e_{(R_1, x_1), \dots, (R_r, x_r)},
$$
which is $S_r(M_1 L_0, \dots, M_r L_0;\, u_0)$ under the natural product bijections $[M_j] \times [L_0] \cong [M_j L_0]$. $\square$

**Lemma 7 (Binomial maximum, Lagrange extraction and restriction of scalars).** *(a) For every integer $b \ge 1$, let $N := M b - 1$ (where $M = m^r + 1$) and $L_N := \lfloor \binom{N}{b}^{1/r} \rfloor m^{N-b}$. Then*
$$
\frac{M^N}{2^r (N + 1)} \;\le\; L_N^r \;\le\; M^N.
\tag{15}
$$
*(b) Let $F$ be a field and $\mathcal{T}(\varepsilon) = \sum_{j=0}^{E} \varepsilon^j T_j$ an order-$d$ tensor polynomial over $F[\varepsilon]$ of total degree at most $E$ and rank at most $R$ over $F[\varepsilon]$. For any field extension $F' \supseteq F$ with $|F'| \ge E + 1$ and every $0 \le k \le E$, $R_{F'}(T_k) \le (E + 1) R$.*  
*(c) If $T \in V_1 \otimes_{\mathbb{K}} \dots \otimes_{\mathbb{K}} V_d$ and $E_2 / \mathbb{K}$ is a finite field extension of degree $e = [E_2 : \mathbb{K}]$, then $R_{\mathbb{K}}(T) \le e^{d-1}\, R_{E_2}(T)$.*

**Proof.**  
*(a)* Write $M^N = (m^r + 1)^N = \sum_{j=0}^N a_j$ with $a_j := \binom{N}{j} m^{r(N - j)}$. For $0 \le j < N$,
$$
\frac{a_{j+1}}{a_j} \;=\; \frac{N - j}{(j + 1) m^r} \;\ge\; 1 \iff N - j \ge (j + 1)(M - 1) \iff j \le \frac{N + 1}{M} - 1 \;=\; b - 1.
$$
Hence $a_0 \le a_1 \le \dots \le a_b$ and $a_b \ge a_{b+1} \ge \dots \ge a_N$, so $a_b$ is the global maximum among the $N + 1$ positive summands of $M^N$, giving $M^N / (N + 1) \le a_b \le M^N$. Let $Q := \lfloor \binom{N}{b}^{1/r} \rfloor$. Since $\binom{N}{b} \ge 1$, every real $x \ge 1$ satisfies $\lfloor x \rfloor \ge x / 2$ (for $1 \le x < 2$, $\lfloor x \rfloor = 1 > x/2$; for $x \ge 2$, $\lfloor x \rfloor > x - 1 \ge x/2$). Thus $2^{-r} \binom{N}{b} \le Q^r \le \binom{N}{b}$. Multiplying by $m^{r(N-b)}$ gives $2^{-r} a_b \le L_N^r \le a_b$, which combines with $M^N/(N+1) \le a_b \le M^N$ to establish (15).

*(b)* Choose $E + 1$ distinct elements $\lambda_0, \dots, \lambda_E \in F'$. By Lagrange interpolation, $P(\varepsilon) = \sum_{a=0}^E P(\lambda_a) \prod_{c \neq a} \frac{\varepsilon - \lambda_c}{\lambda_a - \lambda_c}$ for every polynomial $P$ of degree $\le E$. Taking the coefficient of $\varepsilon^k$ defines explicit scalars $c_{a,k} := [\varepsilon^k]\prod_{c \neq a} \frac{\varepsilon - \lambda_c}{\lambda_a - \lambda_c} \in F'$ such that $T_k = \sum_{a=0}^E c_{a,k} \mathcal{T}(\lambda_a)$. Each evaluation $\mathcal{T}(\lambda_a)$ has rank $\le R$ over $F'$, so $R_{F'}(T_k) \le (E + 1) R$.

*(c)* Let $\alpha_1 = 1, \alpha_2, \dots, \alpha_e$ be a $\mathbb{K}$-basis of $E_2$, and let $\pi : E_2 \to \mathbb{K}$ be the $\mathbb{K}$-linear projection onto the $\alpha_1$-coordinate, so $\pi(1) = 1$ and $\pi(c) = c$ for $c \in \mathbb{K}$. Given $T = \sum_{\nu=1}^{R'} v_{1,\nu} \otimes_{E_2} \dots \otimes_{E_2} v_{d,\nu}$, write each $v_{j,\nu} = \sum_{s=1}^e \alpha_s w_{j,\nu,s}$ with $w_{j,\nu,s} \in V_j$. Because $T$ has entries in $\mathbb{K}$, applying $\pi$ entrywise fixes $T$ and yields
$$
T \;=\; \sum_{\nu=1}^{R'} \sum_{s_1, \dots, s_{d-1} = 1}^{e} w_{1,\nu,s_1} \otimes \dots \otimes w_{d-1,\nu,s_{d-1}} \otimes \left(\sum_{s_d = 1}^{e} \pi(\alpha_{s_1} \cdots \alpha_{s_d})\, w_{d,\nu,s_d}\right),
$$
a decomposition of $T$ into at most $e^{d-1} R'$ rank-$1$ tensors over $\mathbb{K}$. $\square$

### 3.1. Completion of the proof of Theorem 2
Take the $N$-th Kronecker power of the rank-$M$ polynomial decomposition $\mathcal{T}(\varepsilon)$ from Proposition 5 over $E_1[\varepsilon]$. This yields a polynomial $\mathcal{T}(\varepsilon)^{\boxtimes N}$ of rank at most $M^N$ and total $\varepsilon$-degree at most $E = 2r N$ whose coefficients of $\varepsilon^0, \dots, \varepsilon^{rN - 1}$ vanish identically and whose coefficient of $\varepsilon^{rN}$ is
$$
\bigl(P_r(m) \oplus U_r(2)\bigr)^{\boxtimes N} \;=\; \bigoplus_{j=0}^{N} \Bigl(P_r(m^{N - j}) \boxtimes U_r(2^j)\Bigr)^{\oplus \binom{N}{j}} \;=\; \bigoplus_{j=0}^{N} S_r(m^{N - j};\, 2^j)^{\oplus \binom{N}{j}}.
$$
Set $N = M b - 1$ for any integer $b \ge 1$, and apply coordinate projection onto the $j = b$ direct summand, keeping $Q^r \le \binom{N}{b}$ copies where $Q = \lfloor \binom{N}{b}^{1/r} \rfloor$, followed by the linear block-coalescing restriction of Lemma 6 with $M_1 = \dots = M_r = Q$. Since linear maps commute with $\varepsilon$-coefficients and preserve polynomial rank and total $\varepsilon$-degree, this yields an $E_1[\varepsilon]$-decomposition of rank $\le M^N$ and total $\varepsilon$-degree $\le 2 r N$ whose $\varepsilon^{rN}$-coefficient is $S_r(Q m^{N - b};\, 2^b) = S_r(L_N;\, 2^b)$ (with all lower $\varepsilon$-degrees vanishing). Parts (1) and (2) now follow directly from Lemma 7(a).

For Part (3), choose $E_2 \supseteq E_1$ as $E_2 := E_1$ if $\mathbb{K}$ is infinite (then $|E_2| = \infty \ge 2rN + 1$ and $[E_2 : \mathbb{K}] = [E_1 : \mathbb{K}] \le \varphi(m)$), or as the unique extension of $E_1$ of degree $\lceil \log_{|E_1|}(2rN + 1) \rceil$ if $\mathbb{K}$ is finite (then $|E_2| \ge 2rN + 1$ and $e_N = [E_2 : \mathbb{K}] \le \varphi(m)\lceil \log_2(2rN + 1) \rceil$). Applying Lemma 7(b) with $k = rN, E = 2rN$ gives $R_{E_2}(S_r(L_N; 2^b)) \le (2rN + 1) M^N$. Applying Lemma 7(c) and (15) proves (6).

Finally, let $L \ge M^{M/r}$ and $1 \le u \le \frac{1}{2} L^{\alpha_d(m)}$ (here $L^{\alpha_d(m)} \ge (M^{M/r})^{r/(M\log_2 M)} = 2$, so $\frac{1}{2} L^{\alpha_d(m)} \ge 1$). If $u = 1$, $R_{\mathbb{K}}(S_r(L; 1)) = L^r$. If $u \ge 2$, let $b := \lceil \log_2 u \rceil \ge 1$ and $N := M b - 1$. Because $u \le \frac{1}{2} L^{r/(M \log_2 M)}$, we have $2^b < 2u \le L^{r/(M \log_2 M)}$, hence $b \le \frac{r \log_2 L}{M \log_2 M} = \frac{r \log_M L}{M}$ and $N = M b - 1 < r \log_M L$. By (15), $L_N \le M^{N/r} < L$. Partitioning $[L]$ into $q := \lceil L / L_N \rceil$ blocks of size $\le L_N$ partitions $[L]^r$ into $q^r$ subcubes, expressing $S_r(L; u)$ as a sum of $q^r$ tensors each of which is a coordinate projection of $S_r(L_N; 2^b)$. Since $L_N < L$, we have $q L_N \le 2L$, so $q^r L_N^r \le 2^r L^r$. Combining with (6) and $N < r \log_M L = \frac{r}{\log_2 M} \log_2 L$ gives (7); the lower bound $R_{\mathbb{K}}(S_r(L; u)) \ge L^r$ holds by flattening mode $d$ (whose image has dimension $L^r$ since the slices $e_{x_1, \dots, x_r}$ for $x \in [L]^r$ are linearly independent).

To deduce (8) for every $0 \le \alpha \le \alpha_d(m)$—including the exact endpoint $\alpha = \alpha_d(m)$—let $L \ge M^{2M/r}$, so $L^{\alpha_d(m)} \ge 4$ and $u_0 := \lfloor \frac{1}{2} L^{\alpha_d(m)} \rfloor \ge 2$. For $u := \lfloor L^\alpha \rfloor \le L^{\alpha_d(m)}$, we have $L^{\alpha_d(m)} < 2 u_0 + 2 \le 3 u_0$, whence $u \le 3 u_0$. Partitioning $[u]$ into at most three subsets of sizes $u_1, u_2, u_3 \in [0, u_0]$ decomposes $S_r(L; u) = S_r(L; u_1) + S_r(L; u_2) + S_r(L; u_3)$ as a sum of at most three tensors each satisfying $u_i \le \frac{1}{2} L^{\alpha_d(m)}$. By subadditivity and (7), $L^r \le R_{\mathbb{K}}(S_r(L; \lfloor L^\alpha \rfloor)) \le 3 R_{\mathbb{K}}(S_r(L; u_0))$, which multiplies the upper bound in (7) by at most $3$. Taking logarithms and dividing by $\log L$ yields (8). $\square$


## 4. Proof of Theorem 3

**Proposition 8 (Flag-cancellation identity).** *Let $d \ge 3$, $r := d - 1 \ge 2$, $k \ge 2$, and let $p_1, \dots, p_r \ge 1$ satisfy $p_1 + \dots + p_r = k$. Let $\mathcal{F}$ denote the set of all nested $(r-1)$-flags $\mathbf{I} = (I_1 \subset I_2 \subset \dots \subset I_{r-1} \subset [k])$ with block sizes $|B_t(\mathbf{I})| = p_t$, where $I_0 := \varnothing$, $I_r := [k]$, and $B_t(\mathbf{I}) := I_t \setminus I_{t-1}$ ($1 \le t \le r$). By multinomial counting, $n := |\mathcal{F}| = \binom{k}{p_1, \dots, p_r}$. For formal indeterminates (or basis vectors) $a_i^{(1)}, \dots, a_i^{(r)}$ ($i \in [k]$) and $c_{i, \mathbf{I}}$ ($i \in [k], \mathbf{I} \in \mathcal{F}$), define recursively for $t = r, r - 1, \dots, 1$, every $\mathbf{I} \in \mathcal{F}$, and every $\ell \in B_t(\mathbf{I})$ an order-$(r - t + 1)$ tensor $E_t(\ell;\, \mathbf{I})$ on modes $(t+1, \dots, r, d)$ by*
$$
E_r(\ell;\, \mathbf{I}) \;:=\; c_{\ell, \mathbf{I}},
$$
$$
E_t(\ell;\, \mathbf{I}) \;:=\; \left(\bigotimes_{s=t+1}^{r} a_\ell^{(s)}\right) \otimes c_{\ell, \mathbf{I}}
\;-\; \sum_{u \in B_{t+1}(\mathbf{I})} a_u^{(t+1)} \otimes E_{t+1}\!\left(\ell;\, \mathbf{I}[I_t \leftarrow I_t - \ell + u]\right)
\qquad (1 \le t \le r - 1),
\tag{16}
$$
*where $\mathbf{I}[I_t \leftarrow I_t - \ell + u]$ replaces only the $t$-th set $I_t$ by $(I_t \setminus \{\ell\}) \cup \{u\}$. Note that since $\ell \in I_t \setminus I_{t-1}$ and $u \in I_{t+1} \setminus I_t$, the modified tuple belongs to $\mathcal{F}$ and satisfies $\ell \in B_{t+1}(\mathbf{I}[I_t \leftarrow I_t - \ell + u])$. Define the $r$ families of order-$r$ cut-tensors:*

- *For $t = 1$ and $(i, \mathbf{I})$ with $i \in B_1(\mathbf{I})$ (key set $\mathcal{K}_1$, $|\mathcal{K}_1| = p_1 n$):*
  $$
  M_1(i, \mathbf{I}) \;:=\; E_1(i;\, \mathbf{I}) \qquad \text{(on modes } 2, \dots, r, d\text{)}.
  $$

- *For $2 \le t \le r$ and modified flag $\mathbf{I}' = (I_1, \dots, I_{t-2}, I'_{t-1}, I_t, \dots, I_{r-1})$ with $I_{t-2} \subsetneq I'_{t-1} \subseteq I_t$ and $|I'_{t-1} \setminus I_{t-2}| = p_{t-1} + 1$ (key set $\mathcal{K}_t$, $|\mathcal{K}_t| = \frac{p_t}{p_{t-1} + 1} n$):*
  $$
  M_t(\mathbf{I}') \;:=\; \sum_{\ell \in I'_{t-1} \setminus I_{t-2}} \left(\bigotimes_{s=1}^{t-1} a_\ell^{(s)}\right) \otimes E_t\!\left(\ell;\, \mathbf{I}'[I'_{t-1} \leftarrow I'_{t-1} - \ell]\right)
  $$
  *on the modes $1, \dots, t-1, t+1, \dots, r, d$.*
*Then for every $\mathbf{I} \in \mathcal{F}$, the following identity holds identically over $\mathbb{Z}$ (with mode $t$ placed in slot $t$):*
$$
\sum_{i=1}^{k} \left(\bigotimes_{s=1}^{r} a_i^{(s)}\right) \otimes c_{i, \mathbf{I}}
\;=\;
\sum_{i \in B_1(\mathbf{I})} a_i^{(1)} \otimes M_1(i, \mathbf{I})
\;+\;
\sum_{t=2}^{r} \sum_{u \in B_t(\mathbf{I})} a_u^{(t)} \otimes M_t\!\left(\mathbf{I}[I_{t-1} \leftarrow I_{t-1} + u]\right).
\tag{17}
$$
*Moreover, every cut-tensor $M_t$ is a sum of at most $(d - 1) k^{d - 2}$ rank-$1$ order-$r$ tensors.*

**Proof.** For each $t \in \{1, \dots, r\}$, denote the partial diagonal sum by
$$
\Sigma_t(\mathbf{I}) \;:=\; \sum_{\ell \in B_t(\mathbf{I})} \left(\bigotimes_{s=1}^{t} a_\ell^{(s)}\right) \otimes E_t(\ell;\, \mathbf{I}),
$$
and for $t \in \{1, \dots, r - 1\}$, denote the off-diagonal swap sum by
$$
\Delta_t(\mathbf{I}) \;:=\; \sum_{\ell \in B_t(\mathbf{I})} \sum_{u \in B_{t+1}(\mathbf{I})} \left(\bigotimes_{s=1}^{t} a_\ell^{(s)}\right) \otimes a_u^{(t+1)} \otimes E_{t+1}\!\left(\ell;\, \mathbf{I}[I_t \leftarrow I_t - \ell + u]\right).
$$
By definition (16), for every $1 \le t \le r - 1$,
$$
\Sigma_t(\mathbf{I}) \;=\; \sum_{\ell \in B_t(\mathbf{I})} \left(\bigotimes_{s=1}^{r} a_\ell^{(s)}\right) \otimes c_{\ell, \mathbf{I}} \;-\; \Delta_t(\mathbf{I}),
\tag{18}
$$
while for $t = r$, $\Sigma_r(\mathbf{I}) = \sum_{\ell \in B_r(\mathbf{I})} (\bigotimes_{s=1}^r a_\ell^{(s)}) \otimes c_{\ell, \mathbf{I}}$.

Now evaluate the $t$-th term on the right-hand side of (17):

- For $t = 1$, $\sum_{i \in B_1(\mathbf{I})} a_i^{(1)} \otimes M_1(i, \mathbf{I}) = \Sigma_1(\mathbf{I})$.
- For $2 \le t \le r$ and $u \in B_t(\mathbf{I})$, put $\mathbf{I}' := \mathbf{I}[I_{t-1} \leftarrow I_{t-1} + u]$. Then $I'_{t-1} \setminus I_{t-2} = B_{t-1}(\mathbf{I}) \sqcup \{u\}$. Splitting the sum defining $M_t(\mathbf{I}')$ into $\ell = u$ (where $I'_{t-1} - u = I_{t-1}$) and $\ell \in B_{t-1}(\mathbf{I})$ (where $I'_{t-1} - \ell = I_{t-1} - \ell + u$) gives
  $$
  \sum_{u \in B_t(\mathbf{I})} a_u^{(t)} \otimes M_t\!\left(\mathbf{I}[I_{t-1} \leftarrow I_{t-1} + u]\right) \;=\; \Sigma_t(\mathbf{I}) + \Delta_{t-1}(\mathbf{I}).
  $$

Summing over $t = 1, \dots, r$ and substituting (18), every pair $-\Delta_t(\mathbf{I}) + \Delta_t(\mathbf{I})$ cancels identically ($1 \le t \le r - 1$), leaving
$$
\Sigma_1(\mathbf{I}) + \sum_{t=2}^{r} \bigl(\Sigma_t(\mathbf{I}) + \Delta_{t-1}(\mathbf{I})\bigr)
\;=\; \sum_{t=1}^{r} \sum_{\ell \in B_t(\mathbf{I})} \left(\bigotimes_{s=1}^{r} a_\ell^{(s)}\right) \otimes c_{\ell, \mathbf{I}}
\;=\; \sum_{i=1}^{k} \left(\bigotimes_{s=1}^{r} a_i^{(s)}\right) \otimes c_{i, \mathbf{I}},
$$
since $[k] = \bigsqcup_{t=1}^r B_t(\mathbf{I})$. This proves (17).

For the key counts, $|\mathcal{K}_1| = p_1 n$ immediately, and for $2 \le t \le r$, double-counting pairs $(\mathbf{I}, u)$ with $\mathbf{I} \in \mathcal{F}$ and $u \in B_t(\mathbf{I})$ against pairs $(\mathbf{I}', u)$ with $\mathbf{I}' \in \mathcal{K}_t$ and $u \in I'_{t-1} \setminus I_{t-2}$ gives $n p_t = |\mathcal{K}_t|(p_{t-1} + 1)$, verifying (9).

For the rank-1 term count, let $T_t$ denote the number of rank-$1$ terms in the expansion of $E_t(\ell; \mathbf{I})$. By (16), $T_r = 1$ and $T_t = 1 + p_{t+1} T_{t+1}$, so
$$
T_t \;=\; 1 + p_{t+1} + p_{t+1} p_{t+2} + \dots + p_{t+1} \cdots p_r \;\le\; \sum_{j=0}^{r - t} k^j \;\le\; (r - t + 1) k^{r - t}.
$$
Hence $M_1(i, \mathbf{I})$ has $T_1 \le r k^{r - 1} = (d - 1) k^{d - 2}$ rank-$1$ terms. For $2 \le t \le r$, since $p_{t-1} + p_r \le k$ and $p_r \ge 1$, we have $p_{t-1} + 1 \le k$, so $M_t(\mathbf{I}')$ has $(p_{t-1} + 1) T_t \le k \cdot (r - t + 1) k^{r - t} \le (r - 1) k^{r - 1} = (d - 2) k^{d - 2}$ rank-$1$ terms. $\square$

### 4.1. Proof of Theorem 3
Let $k \ge k_0(d) := \max(3, r)^{r}$ (where $r = d - 1$), and set $s := \lfloor k^{1/r} \rfloor \ge \max(3, r)$. Define $p_t := s^t$ for $1 \le t \le r - 1$. Then
$$
\sum_{t=1}^{r-1} p_t \;=\; \frac{s^r - s}{s - 1} \;\le\; \frac{s^r - 3}{2} \;\le\; \frac{k - 3}{2} \;<\; k,
$$
so $p_r := k - \sum_{t=1}^{r-1} p_t \ge 1$ defines a valid composition of $k$ into positive integers. We bound each cut ratio in (9):

- $p_1 = s \le k^{1/r}$;
- For $2 \le t \le r - 1$, $\frac{p_t}{p_{t-1} + 1} = \frac{s^t}{s^{t-1} + 1} < s \le k^{1/r}$;
- For $t = r$, since $k < (s + 1)^r$ and $s \ge r$,
  $$
  \frac{p_r}{p_{r-1} + 1} \;<\; \frac{k}{s^{r - 1}} \;<\; s \left(1 + \frac{1}{s}\right)^r \;\le\; s \left(1 + \frac{1}{r}\right)^r \;<\; 3 s \;\le\; 3 k^{1/r}.
  $$
Summing over all $r$ cuts, the total number of cut-tensors satisfies
$$
\sum_{t=1}^{r} |\mathcal{K}_t| \;=\; n\left(p_1 + \sum_{t=2}^{r} \frac{p_t}{p_{t-1} + 1}\right) \;\le\; (r + 2) k^{1/r}\, n \;=\; (d + 1) k^{\frac{1}{d-1}}\, n.
\tag{19}
$$

Now let $u_{\max} := (d - 1) k^{d - 2}$, $b_k := \lceil \log_2 u_{\max} \rceil \ge 1$, $N_k := M b_k - 1$, and $L_k := L_{N_k}$ from Theorem 2, so $2^{b_k} \ge u_{\max}$. Let $T \in (\mathbb{K}^D)^{\otimes d}$ be any order-$d$ tensor of side $D \ge n L_k$. Set $g := \lceil D / L_k \rceil$ and $h := \lceil D / (n L_k) \rceil$, and embed $T$ by zero-padding into the space
$$
(\mathbb{K}^g \otimes \mathbb{K}^{L_k})^{\otimes r} \otimes (\mathbb{K}^h \otimes \mathbb{K}^{\mathcal{F}} \otimes \mathbb{K}^{L_k})
$$
of dimensions $(g L_k)^r \times (h n L_k)$. Since $D \ge n L_k \ge L_k$, we have $g L_k \le 2D$ and $h n L_k \le 2D$.

Expand $T^{\oplus k}$ in the padded basis using Proposition 8 on the tag and flag coordinates for every choice of chunk indices $(y_1, \dots, y_r) \in [g]^r$, $z \in [h]$, and inner block coordinates $(x_1, \dots, x_d) \in [L_k]^d$:

- Consider a fixed cut $t \in \{1, \dots, r\}$, a fixed key $\kappa \in \mathcal{K}_t$, a fixed mode-$d$ chunk $z \in [h]$, and fixed block indices $y_{\hat t} \in [g]^{r - 1}$ on the $r - 1$ modes $\{1, \dots, r\} \setminus \{t\}$.
- The cut-tensor $M_t(\kappa)$ is an order-$r$ tensor on the $r$ modes $[d] \setminus \{t\}$ of rank $u \le u_{\max} \le 2^{b_k}$; write $M_t(\kappa) = \sum_{s=1}^{u} \bigotimes_{j \neq t} v_{j, s}$.
- Attaching the $L_k$-coordinates $x_{\hat t} = (x_j)_{j \neq t} \in [L_k]^r$ yields $L_k^r$ order-$r$ tensors
  $$
  \sum_{s=1}^{u} \bigotimes_{j \neq t} (v_{j, s} \otimes e_{x_j}) \qquad \bigl(x_{\hat t} \in [L_k]^r\bigr).
  $$
  These $L_k^r$ tensors are the images of the output slices of $S_r(L_k; u)$ under the linear maps $e_{x_j, s} \mapsto v_{j, s} \otimes e_{x_j}$ ($j \neq t$). Hence they are all spanned by at most $R_{\mathbb{K}}(S_r(L_k; 2^{b_k}))$ fixed rank-$1$ order-$r$ tensors on the $r$ modes $[d] \setminus \{t\}$.

- In a sum of order-$d$ tensors sharing one fixed rank-$1$ order-$r$ tensor on $[d] \setminus \{t\}$, all coefficient vectors on the remaining free mode $t$ (across all $y_t \in [g]$, $x_t \in [L_k]$, and all flags invoking key $\kappa$) sum into a single vector on mode $t$ at zero additional rank cost.

Summing over all $t \in \{1, \dots, r\}$, $\kappa \in \mathcal{K}_t$, $z \in [h]$, and $y_{\hat t} \in [g]^{r - 1}$, the total number of $(t, \kappa, z, y_{\hat t})$ blocks is $h g^{r - 1} \sum_{t=1}^r |\mathcal{K}_t| \le (d + 1) k^{1/r} (h n) g^{r - 1}$ by (19). Multiplying by $R_{\mathbb{K}}(S_r(L_k; 2^{b_k}))$ from Theorem 2(3) (equation (6)) and using $g L_k \le 2D$, $h n L_k \le 2D$ gives
$$
R_{\mathbb{K}}(T^{\oplus k}) \;\le\; (d + 1) k^{\frac{1}{d-1}}\, (h n L_k)(g L_k)^{d-2}\, 2^{d-1} e_{N_k}^{d-1} (N_k + 1)\bigl(2(d-1)N_k + 1\bigr),
$$
which simplifies directly to (10), and descends to the unpadded tensor $T$ by coordinate projection.

Since $m \in \{2d - 1, 2d\}$, $N_k(m) = M(m) \lceil \log_2((d - 1) k^{d - 2}) \rceil - 1 = O_d(\log_2(k + 2))$, and $e_{N_k(m)} \le \varphi(m)\lceil \log_2(2(d-1)N_k(m) + 1) \rceil = O_d(\log_2 \log_2(k + 4))$ (with $e_{N_k(m)} \le \varphi(m) = O_d(1)$ for infinite $\mathbb{K}$), equation (10) implies (11) for all $k \ge k_0(d)$ once we set the field-independent threshold $D_0(d, k) := n \max_{m \in \{2d - 1, 2d\}} L_{N_k(m)}$ and take the maximum constant over $m \in \{2d - 1, 2d\}$. For $1 \le k < k_0(d)$, setting $D_0(d, k) := 1$ and expanding $T^{\oplus k}$ trivially along modes $1, \dots, d - 1$ gives $R_{\mathbb{K}}(T^{\oplus k}) \le k D^{d - 1} \le k_0(d) k^{1/(d-1)} D^{d-1}$, establishing (11) for all $k \ge 1$ with a field-independent constant $A_d$ depending only on $d$. $\square$


## 5. Proof of Theorem 1

We combine Theorem 3 with an elementary rank lower bound, integral inclusion-exclusion symmetrization, and a maximization argument. These three steps are the order-$d$ versions of Lemma 13 and of the proof of Theorem 1 in doi:10.5281/zenodo.25555845, where Hypothesis (L) (Lee's theorem) entered only through the order-$3$ case of Theorem 3.

**Step 1 (high-rank cubes over every field).**
For every field $\mathbb{K}$ and every integer $D \ge 1$, there exists a tensor $X \in (\mathbb{K}^D)^{\otimes d}$ with
$$
R_{\mathbb{K}}(X) \;\ge\; \frac{D^{d - 1}}{d}.
\tag{20}
$$
**Proof.** Let $r_0 := \lceil D^{d-1}/d \rceil - 1 < D^{d-1}/d$.

- If $\mathbb{K}$ is finite of size $q$, the map $(\mathbb{K}^D)^{d r_0} \to (\mathbb{K}^D)^{\otimes d}$ sending $(v_{j,\nu})$ to $\sum_{\nu=1}^{r_0} \bigotimes_{j=1}^d v_{j,\nu}$ has domain cardinality $q^{d D r_0} < q^{D^d} = |(\mathbb{K}^D)^{\otimes d}|$, so it is not surjective.
- If $\mathbb{K}$ is infinite, the same polynomial map $\Phi : \mathbb{K}^{d D r_0} \to \mathbb{K}^{D^d}$ has $d D r_0 < D^d$, so its coordinate polynomials are algebraically dependent over $\mathbb{K}$: there exists a nonzero polynomial $P \in \mathbb{K}[z_1, \dots, z_{D^d}]$ vanishing identically on $\operatorname{im}\Phi$. Because $\mathbb{K}$ is infinite, $P$ does not vanish on all of $\mathbb{K}^{D^d}$, and any $X$ with $P(X) \neq 0$ satisfies $R_{\mathbb{K}}(X) \ge r_0 + 1 \ge D^{d-1}/d$. $\square$

**Step 2 (symmetrization in every characteristic).**
Given $X \in (\mathbb{K}^D)^{\otimes d}$, let $V := (\mathbb{K}^D)^{\oplus d} = \mathbb{K}^{d D}$ with canonical inclusions $\iota_1, \dots, \iota_d : \mathbb{K}^D \to V$ and projections $\pi_1, \dots, \pi_d : V \to \mathbb{K}^D$ satisfying $\pi_j \circ \iota_i = \delta_{i, j}\mathrm{id}$. Define the linear symmetrization map $S : (\mathbb{K}^D)^{\otimes d} \to V^{\otimes d}$ on rank-$1$ tensors by
$$
S(u_1 \otimes \dots \otimes u_d) \;:=\; \sum_{\sigma \in S_d} \iota_{\sigma(1)}(u_{\sigma(1)}) \otimes \dots \otimes \iota_{\sigma(d)}(u_{\sigma(d)}).
\tag{21}
$$
By summing over all $\sigma \in S_d$, the tensor $S(X)$ is symmetric under all $S_d$ slot permutations, and $(\pi_1 \otimes \dots \otimes \pi_d)(S(X)) = X$ identically because only $\sigma = \mathrm{id}$ survives the projection. Moreover, over $\mathbb{Z}$ (hence over every field $\mathbb{K}$ of any characteristic, with zero division by $d!$),
$$
S(u_1 \otimes \dots \otimes u_d) \;=\; \sum_{\varnothing \neq I \subseteq [d]} (-1)^{d - |I|} \left(\sum_{i \in I} \iota_i(u_i)\right)^{\otimes d}.
\tag{22}
$$
Indeed, expanding the right-hand side into words $(i_1, \dots, i_d) \in [d]^d$ with support $A := \{i_1, \dots, i_d\}$, the coefficient of $\iota_{i_1}(u_{i_1}) \otimes \dots \otimes \iota_{i_d}(u_{i_d})$ is $\sum_{A \subseteq I \subseteq [d]} (-1)^{d - |I|} = (1 - 1)^{d - |A|} = \mathbf{1}_{A = [d]}$, which equals $1$ precisely when $(i_1, \dots, i_d)$ is a permutation of $[d]$ and $0$ otherwise. Thus $S(X) \in \mathcal{P}_d(V)$, and by reordering direct summands, $S(X^{\oplus j}) \cong S(X)^{\oplus j}$ for every $j \ge 1$. Applying (22) to an optimal decomposition of $X^{\oplus j}$ and projecting back via $(\pi_1^{\oplus j} \otimes \dots \otimes \pi_d^{\oplus j})$ yields, over every field $\mathbb{K}$ and every $j \ge 1$,
$$
R_{\mathbb{K}}(X^{\oplus j}) \;\le\; R_{\mathbb{K}}\bigl(S(X)^{\oplus j}\bigr) \;\le\; R_{s,\mathbb{K}}\bigl(S(X)^{\oplus j}\bigr) \;\le\; (2^d - 1)\, R_{\mathbb{K}}(X^{\oplus j}).
\tag{23}
$$

**Step 3 (choice of the number of copies).**
Fix $d \ge 3$, $B \ge 2$, and $\varepsilon > 0$. Let $F(j)$ denote one of the three rank functions $R_{\mathbb{K}}(X^{\oplus j})$, $R_{\mathbb{K}}(S(X)^{\oplus j})$, or $R_{s,\mathbb{K}}(S(X)^{\oplus j})$, where $X \in (\mathbb{K}^D)^{\otimes d}$ satisfies (20). By Theorem 3 (equation (11)), (20), and (23), for any integer $K_0 \ge 1$ and any $D \ge \max_{1 \le j \le K_0} D_0(d, j)$, we have simultaneously for all $1 \le j \le K_0$:
$$
F(j) \;\le\; (2^d - 1) d A_d\, j^{\frac{1}{d-1}} \bigl(\log_2(j + 2)\bigr)^2 \bigl(\log_2 \log_2(j + 4)\bigr)^{d-1}\, F(1).
$$
Since $(\log_2(j + 2))^2 (\log_2 \log_2(j + 4))^{d-1} = o_d(j^{\varepsilon / 2})$ as $j \to \infty$, there exists a finite constant $C_{d, \varepsilon} \ge 1$ depending only on $d$ and $\varepsilon$ (completely independent of $K_0$, $D$, and $\mathbb{K}$) such that
$$
F(j) \;\le\; C_{d, \varepsilon}\, j^{\frac{1}{d-1} + \frac{\varepsilon}{2}}\, F(1) \qquad (1 \le j \le K_0).
\tag{24}
$$
Fix $K_0 := \lfloor B\, C_{d, \varepsilon}^{2/\varepsilon} \rfloor + 1 > B\, C_{d, \varepsilon}^{2/\varepsilon}$, and let $D \ge \max_{1 \le j \le K_0} D_0(d, j)$ be arbitrarily large. Choose $j^* \in \{1, \dots, K_0\}$ maximizing $g(j) := F(j) / j^{\frac{1}{d-1} + \varepsilon}$. Comparing $j^*$ with $j = 1$ using (24) gives
$$
F(1) \;=\; g(1) \;\le\; g(j^*) \;\le\; \frac{C_{d, \varepsilon} F(1)}{(j^*)^{\varepsilon / 2}},
$$
whence $j^* \le C_{d, \varepsilon}^{2 / \varepsilon}$ (since $F(1) \ge D^{d-1}/d > 0$). Therefore $b j^* \le B\, C_{d, \varepsilon}^{2/\varepsilon} < K_0$ for every integer $1 \le b \le B$, so maximality of $g(j^*)$ implies $g(b j^*) \le g(j^*)$, i.e.
$$
F(b j^*) \;\le\; b^{\frac{1}{d-1} + \varepsilon}\, F(j^*) \qquad (1 \le b \le B).
$$
Setting $T := X^{\oplus j^*}$ (or $S(X)^{\oplus j^*}$) gives $T^{\oplus b} \cong X^{\oplus (b j^*)}$ (or $S(X)^{\oplus (b j^*)}$), proving (1) with rank $F(j^*) \ge F(1) \ge D^{d-1}/d$, which grows without bound as $D \to \infty$.

Dividing (1) by $b R(T)$ and letting $\varepsilon \to 0^+$ yields the upper bounds in (2); the lower bound $1/b$ holds for every nonzero tensor $T$ because projecting $T^{\oplus b}$ onto its initial direct summand recovers $T$, so $R(T^{\oplus b}) \ge R(T)$ (and similarly $R_s(T^{\oplus b}) \ge R_s(T)$ since linear projections preserve symmetric $d$-th powers). Furthermore, for the $d$-partite GHZ tensor $G(b, d) = \sum_{i=1}^b e_i^{\otimes d}$, the defining sum gives $R_{\mathbb{K}}(G(b, d)) \le b$ while the mode-$1$ flattening has rank $b$ (its $b$ slices $e_i^{\otimes(d-1)}$ are linearly independent), so $R_{\mathbb{K}}(G(b, d)) = b$ over every field $\mathbb{K}$ and $R_{\mathbb{K}}(G(b, d) \boxtimes T)/(R_{\mathbb{K}}(G(b, d))\,R_{\mathbb{K}}(T)) = R_{\mathbb{K}}(T^{\oplus b})/(b R_{\mathbb{K}}(T))$. Finally, $\lim_{d \to \infty} b^{-(d-2)/(d-1)} = 1/b$ proves (3). $\square$


## 6. Proof of Theorem 4

**Step 1 (concise symmetric tensors in prescribed dimension).**
This step follows the proof of Corollary 3 in doi:10.5281/zenodo.25555845. Fix $d \ge 3$, $B \ge 2$, $\varepsilon > 0$, and select the rank model $\mathcal{R} \in \{R_{\mathbb{K}}, R_{s,\mathbb{K}}\}$. Run Section 5 with tolerance $\varepsilon / 2$ in place of $\varepsilon$, obtaining a fixed upper bound $J_0 := \lceil C_{d, \varepsilon/2}^{4/\varepsilon} \rceil$ on the maximizing copy index $j^*$, independent of $D$ and $\mathbb{K}$. Given any sufficiently large integer $n$, set $D_* := \lfloor n / (d J_0) \rfloor$ (large enough that $D_* \ge \max_{1 \le j \le K_0} D_0(d, j)$). Then $T_0 := S(X)^{\oplus j^*} \in \mathcal{P}_d(\mathbb{K}^{d j^* D_*})$ lives in ambient dimension $d j^* D_* \le d J_0 D_* \le n$, satisfies $\mathcal{R}(T_0) \ge D_*^{d-1}/d = \Omega_{d, B, \varepsilon}(n^{d-1})$, and satisfies
$$
\mathcal{R}(T_0^{\oplus b}) \;\le\; b^{\frac{1}{d-1} + \frac{\varepsilon}{2}}\, \mathcal{R}(T_0) \qquad (1 \le b \le B).
$$
Let $U \subseteq \mathbb{K}^{d j^* D_*}$ be the common mode-$1$ flattening image of $T_0$ (all $d$ mode flattenings coincide by $S_d$-symmetry), and let $n' := \dim U \le n$. Choosing a linear projection $\pi_U : \mathbb{K}^{d j^* D_*} \to U$ with $\pi_U|_U = \mathrm{id}_U$ and inclusion $\iota_U : U \hookrightarrow \mathbb{K}^{d j^* D_*}$, every fiber of $T_0$ lies in $U$, so $(\iota_U \circ \pi_U)^{\otimes d}(T_0) = T_0$. Setting $T'_0 := \pi_U^{\otimes d}(T_0) \in \mathcal{P}_d(U)$, both $T'_0 = \pi_U^{\otimes d}(T_0)$ and $T_0 = \iota_U^{\otimes d}(T'_0)$ hold (and identically on $b$-fold direct sums via $\pi_U^{\oplus b}$ and $\iota_U^{\oplus b}$). Because $\phi^{\otimes d}$ preserves both rank-$1$ tensors and weighted $d$-th powers $c u^{\otimes d}$, compression preserves $\mathcal{R}((T'_0)^{\oplus b}) = \mathcal{R}(T_0^{\oplus b})$ for every $b \ge 1$, and $T'_0$ is concise in dimension $n'$.

Adjoin $n - n'$ disjoint diagonal powers $e_i^{\otimes d}$ ($i = n' + 1, \dots, n$) to form $T := T'_0 \oplus \sum_{i=n'+1}^n e_i^{\otimes d} \in \mathcal{P}_d(\mathbb{K}^n)$. Then $T$ is concise of exact dimension $n$. Projecting onto $U$ gives $\mathcal{R}(T) \ge \mathcal{R}(T'_0) = \Omega_{d, B, \varepsilon}(n^{d-1})$. For $b = 1$, (1) is trivial; for $2 \le b \le B$, subadditivity gives
$$
\mathcal{R}(T^{\oplus b}) \;\le\; \mathcal{R}((T'_0)^{\oplus b}) + b(n - n') \;\le\; b^{\frac{1}{d-1} + \frac{\varepsilon}{2}}\, \mathcal{R}(T) + b n \;\le\; b^{\frac{1}{d-1} + \varepsilon}\, \mathcal{R}(T)
$$
for all sufficiently large $n$, because $b^{\varepsilon/2} - 1 \ge 2^{\varepsilon/2} - 1 > 0$ while $b n = O(n) = o(n^{d-1})$ as $d \ge 3$.

**Step 2 (upper bound (12) in every characteristic).**
Over $\mathbb{C}$ and $\mathbb{R}$ the upper order $\max R_s = O_d(n^{d-1})$ is classical (Blekherman and Teitler, doi:10.1007/s00208-014-1150-3, Theorem 1 and Corollary 9, bound maximum rank by twice generic rank). The elementary elimination below establishes an explicit upper bound of order $O_d(n^{d-1})$ over *every* field $\mathbb{K}$, including small positive characteristics $\operatorname{char}\mathbb{K} \le d$ where division by $d!$ is unavailable.

Let $T \in \mathcal{P}_d(\mathbb{K}^n)$ be any symmetric tensor in the span of $d$-th powers over an arbitrary field $\mathbb{K}$.

1. *Entries with $d$ distinct indices:* For each strictly increasing $(d - 1)$-tuple $1 \le i_1 < \dots < i_{d-1} \le n$, form the vector $w := \sum_{\ell = i_{d-1} + 1}^{n} T_{i_1, \dots, i_{d-1}, \ell}\, e_\ell$ and apply the integral inclusion-exclusion identity (22) to $u_1 = e_{i_1}, \dots, u_{d-1} = e_{i_{d-1}}, u_d = w$. This uses at most $2^d - 1$ weighted $d$-th powers per tuple—at most $(2^d - 1)\binom{n}{d-1}$ in total—and produces a tensor $T_{\mathrm{dist}} \in \mathcal{P}_d(\mathbb{K}^n)$ agreeing with $T$ on every coordinate $(j_1, \dots, j_d)$ having $d$ distinct indices (since every such tuple is a unique permutation of a strictly increasing $d$-tuple $i_1 < \dots < i_{d-1} < \ell$).
2. *Decreasing-support elimination for fewer than $d$ distinct indices:* Set $T^{(d-1)} := T - T_{\mathrm{dist}} \in \mathcal{P}_d(\mathbb{K}^n)$. Every nonzero entry of $T^{(d-1)}$ has coordinate support $A(j_1, \dots, j_d) := \{j_1, \dots, j_d\}$ of size $\le d - 1$. Process $s = d - 1, d - 2, \dots, 1$ in decreasing order: suppose $T^{(s)} \in \mathcal{P}_d(\mathbb{K}^n)$ vanishes on every coordinate tuple with support size $> s$. For each subset $A \subseteq [n]$ of size $|A| = s$, let $\pi_A : \mathbb{K}^n \to \mathbb{K}^A$ be coordinate projection onto $A$. Then $\pi_A^{\otimes d}(T^{(s)}) \in \mathcal{P}_d(\mathbb{K}^A) \subseteq \operatorname{Sym}^d(\mathbb{K}^A)$. Because $\dim \operatorname{Sym}^d(\mathbb{K}^A) = \binom{s + d - 1}{d}$, the subspace $\mathcal{P}_d(\mathbb{K}^A)$ has a basis of at most $\binom{s + d - 1}{d}$ symmetric $d$-th powers $u^{\otimes d}$ ($u \in \mathbb{K}^A$). Realize $\pi_A^{\otimes d}(T^{(s)})$ as a $\mathbb{K}$-linear combination $P_A$ of those basis powers inside $\mathbb{K}^A \subseteq \mathbb{K}^n$, and subtract $P_A$ from $T^{(s)}$. Subtracting $P_A$ kills every entry of $T^{(s)}$ whose coordinate support is exactly $A$, creates no entry with support outside $A$ (hence preserves zero on all supports of size $> s$ and all other size-$s$ supports $A' \neq A$), and keeps the remainder in $\mathcal{P}_d(\mathbb{K}^n)$. After processing all $\binom{n}{s}$ subsets $A$ of size $s$, the remainder $T^{(s-1)}$ vanishes on all supports of size $\ge s$. At $s = 1$, $T^{(0)} = 0$.

Counting the weighted $d$-th powers subtracted in Steps 1 and 2 proves (12). For any $0 < \varepsilon \le 1$, convexity of $t \mapsto 2^t$ on $[0, 1]$ gives $2^\varepsilon \le 1 + \varepsilon$, hence $2^{-(d-2)/(d-1) + \varepsilon} \le 2^{-(d-2)/(d-1)}(1 + \varepsilon) < 2^{-(d-2)/(d-1)} + \varepsilon$ (while for $\varepsilon > 1$, the lower bound $1 - 2^{-(d-2)/(d-1)} - \varepsilon < 0$ is vacuous). Combining Step 1 (with $B = 2$ and $\varepsilon$ small enough that $2^{1/(d-1) + \varepsilon} < 2$) with (12) therefore shows that the maximum two-copy direct-sum saving $2 \mathcal{R}(T) - \mathcal{R}(T \oplus T)$ among concise $T \in \mathcal{P}_d(\mathbb{K}^n)$ has exact order $\Theta_d(n^{d-1})$ and attains a fractional saving at least $1 - 2^{-(d-2)/(d-1)} - \varepsilon$ of $2 \mathcal{R}(T)$ in both rank models $\mathcal{R} \in \{R_{\mathbb{K}}, R_{s,\mathbb{K}}\}$. $\square$

## 7. Verification

The archive contains three Python programs in `verify/`. They use the standard library only, run with Python 3.9 or later (tested with 3.9.6 and 3.15.3), and refuse to run under `python3 -O`, because every check is an `assert`. From the unpacked archive run:

```
shasum -a 256 -c SHA256SUMS
cd verify
python3 micro_test.py
python3 micro_test.py --base
python3 micro_test.py --mutate   # kills 4/4 mutants, exit code 1
python3 independent_check.py
python3 stress.py                # includes a fifth mutation, rejected twice
python3 -O micro_test.py         # must refuse
```

Each program finished in under 1 second on an Apple M5 Max (one thread). The logs of a run from a fresh unpacking of the archive are in `logs/`.

* `verify/micro_test.py` checks, in exact integer and rational arithmetic, the identity (17) of Proposition 8 for 12 compositions with $d\in\{3,4,5,6\}$ (2\,421 flags, including the all-ones compositions), the counts (9) and the term bound $(d-1)k^{d-2}$; the balanced-composition bound (19); for Proposition 5, the frequency conditions modulo $m$ for $3\le d\le 8$ and $m\in\{2d-1,2d\}$, and the character sums of its proof in $\mathbb{Z}[z]/(\Phi_m(z))$ by enumeration for $d=3,4$; Lemma 6 symbolically; the sandwich (15) and the tiling threshold; Lagrange extraction over $\mathbb{Q}$; the symmetrization identity (22) for $d\in\{3,4,5,6\}$; and Table 2 and $\alpha_3(6)$ by integer-power bracketing. `--base` runs the case $d=3$ only. `--mutate` applies 4 mutations (a flipped sign in the recursion (16), a zeroed frequency vector, a dropped factor $2^{-r}$ in (15), a deleted term of (22)); each must fail an assertion, and the program exits with code 1 only if all of them do.
* `verify/independent_check.py` shares no code with `micro_test.py`. Over $\mathbb{F}_{101}$ and for random tensors with $d=3,4,5$ it rebuilds $T^{\oplus k}$ entry by entry in two ways: from the identity (17) with bundled mode-$t$ vectors, mode $d$ carrying only the flag (1\,500\,704 entries); and from rank-one terms exactly as in Section 4.1, with block coordinates of side $2$ on every mode, the slices of each cut tensor written through an explicit decomposition of $S_{d-1}(2;u)$ (Strassen's seven products on each $2\times2$ block for $d=3$, the defining decomposition for $d=4,5$), and the mode-$t$ vectors bundled (988\,480 entries). It expands (14) coefficient by coefficient for $(d,m)=(3,5),(4,7)$ over $\mathbb{F}_{16},\mathbb{F}_8$ and $(3,6)$ over $\mathbb{F}_{25}$ and asserts that the coefficients of $\varepsilon^0,\dots,\varepsilon^{d-2}$ vanish and that the coefficient of $\varepsilon^{d-1}$ is $P_{d-1}(m)\oplus m^{d-1}U_{d-1}(2)$; it then constructs decompositions over the prime field of $P_2(5)\oplus U_2(2)$ and $P_3(7)\oplus U_3(2)$ over $\mathbb{F}_2$ and of $P_2(6)\oplus U_2(2)$ over $\mathbb{F}_5$ (the case $m=2d$), by Lagrange extraction and restriction of scalars, and compares every entry. It also runs the elimination of Section 6, Step 2 over $\mathbb{F}_2$ and $\mathbb{F}_3$, and recomputes Table 2 and $\alpha_3(6)$ with 60-digit decimals.
* `verify/stress.py` checks the choice of $m$ for 728 pairs of order and characteristic; the frequency conditions of Proposition 5 exhaustively for $d\le8$ (proper subsets, every coordinate in the subset) and $d\le9$ (full set); the character sums of Proposition 5 in $\mathbb{Z}[z]/(\Phi_m(z))$ for $5\le d\le8$ and $m\in\{2d-1,2d\}$, computed by counting how often each exponent occurs (iterated convolution) rather than by enumeration; 96 adversarial profiles for the choice of $j^*$ in Section 5; the tiling thresholds and the three-way split at $\alpha=\alpha_d(m)$; and three controls showing that the coordinate bound used for Property (1) fails for the smaller grid $m=2d-3$. As a fifth mutation it replaces $v_1$ by $0$ in (14) and checks that both the coefficient expansion of `independent_check.py` and the character sums reject it.

The programs check finite instances of the identities and the numerical constants. They do not check the arguments for general $d$, $k$ and $L$, which are proved on paper.

## 8. Scope and limits

* For each fixed order $d\ge3$ the identical-copy infimum is only located in $[1/b,\,b^{-(d-2)/(d-1)}]$; for two copies $[1/2,\,1/\sqrt2]$ at $d=3$ and $[1/2,\,2^{-2/3}]$ at $d=4$. The value $1/b$ in (3) is an infimum over all orders, and it is not attained at any fixed order by our construction.
* The tensors in Theorems 1 and 4 come from a counting argument (Section 5, Step 1). We give no explicit family.
* At $d=3$, Theorem 1 and the polylogarithmic bound of Theorem 2 also follow over every field from Coppersmith's bound with restriction of scalars and, for Theorem 1, our earlier record (Remark after Theorem 1); there the proof given here is a self-contained alternative. The new cases are $d\ge4$.
* Theorem 2 carries a polylogarithmic factor, and its exponent range $\alpha\le\alpha_d(m)$ is much smaller than Coppersmith's at $d=3$ and than the value $\alpha=1/4$ of Christandl and Zuiddam at $d=4$ over $\mathbb{C}$. At $d=3$ Lee's theorem, if correct, removes the factor; we do not use it.
* We did not read Coppersmith (1982) or Schönhage (1981). We cite them for the origin of the method only through the reviews by Lee (Sections 3 and 4, Theorem 4.1) and by Christandl, Gesmundo, Michałek and Zuiddam (Section 2.4). Theorems 1–4 do not depend on either paper, on Lee's preprint, or on any other unrefereed result: all steps are proved here.
* The check of the construction of Section 4.1 uses blocks of side $2$ and, for $d=4,5$, the defining decomposition of $S_{d-1}(2;u)$; it checks the bookkeeping of that construction, not a rank saving.
* The MathOverflow answers and the Hexagon preprint are not refereed; we cite them only to describe what was known.
* All proofs are on paper. They have been checked by the author and by AI referees, not by peer review, and they are not formalized.
* The code in `verify/` and `paper/figures/` was written for this work and is MIT licensed; the text and figure are licensed CC BY 4.0.

## 9. AI disclosure

Text and code were produced with substantial help from AI systems; the author directed the work.

## References

1. L. Chen and S. Friedland, *The tensor rank of tensor product of two three-qubit W states is eight*, arXiv:1708.08578v2 (equations (4)–(6), Lemma 2).
2. Y. Shitov, *A counterexample to Strassen's direct sum conjecture*, arXiv:1712.08660v1 (Theorem 4).
3. Siyuan Li, *A Counterexample to Strassen's Direct Sum Conjecture over the Binary Field*, Hexagon preprint 2612.04423v1, <https://hexagonmath.org/pdf/2612.04423v1> (not refereed).
4. N. Chen, *Is 'weak' Strassen Conjecture true?*, MathOverflow question 444412, <https://mathoverflow.net/questions/444412> (2023).
5. Y. Shitov, answer to [4], MathOverflow answer 518543, <https://mathoverflow.net/a/518543> (9 December 2026).
6. J. Xie, answer to [4], MathOverflow answer 519681, <https://mathoverflow.net/a/519681> (14 December 2026).
7. J. Li, *Upper bounds on the Strassen CP rank gap and symmetric rank gap of third-order tensors*, arXiv:2611.04502v1 (Open Problem 8.1).
8. K. Lee, *Optimal bilinear complexity for thin rectangular matrix multiplication*, arXiv:2612.07975v2 (Theorem 1.1; Sections 3–4 and Theorem 4.1; not refereed).
9. A. R. Pullagurla, *Conditional on Lee's thin matrix multiplication bound, b identical tensor copies can have rank at most about √b times one copy*, Zenodo (2026), doi:10.5281/zenodo.25555845 (Lemmas 13 and 14, Theorems 1 and 6, Corollaries 2 and 3; not refereed).
10. D. Coppersmith, *Rapid multiplication of rectangular matrices*, SIAM J. Comput. 11(3) (1982), 467–471, doi:10.1137/0211037 (not read; cited as reviewed in [8, Section 4]; see Section 8).
11. A. Schönhage, *Partial and total matrix multiplication*, SIAM J. Comput. 10(3) (1981), 434–455, doi:10.1137/0210032 (not read; cited as reviewed in [8, Section 3] and [13, Section 2.4]; see Section 8).
12. G. Blekherman and Z. Teitler, *On maximum, typical and generic ranks*, Math. Ann. 362(3–4) (2015), 1021–1031, doi:10.1007/s00208-014-1150-3 (arXiv:1402.2371; Thm. 1, Cor. 9).
13. M. Christandl, F. Gesmundo, M. Michałek and J. Zuiddam, *Border rank non-additivity for higher order tensors*, arXiv:2007.05458v2 (Constr. 4, Lemma 3.4, Thm. 3.5, Prop. 2.6, §§2.4, 4.3); SIAM J. Matrix Anal. Appl. 42(2) (2021), 503–527, doi:10.1137/20M1357366.
14. M. Christandl and J. Zuiddam, *Tensor surgery and tensor rank*, arXiv:1606.04085v3 (Section 4.1, Lemma 4.2); Comput. Complexity 28(1) (2019), 27–56, doi:10.1007/s00037-018-0164-8.
