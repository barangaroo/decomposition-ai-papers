---
title: 'Assuming OpenAI preprints, splitting the swap of $k^N\otimes k^N$ across two cuts needs total border rank above $2N$ for $N\ge 1{,}765{,}918$'
title-meta: 'Assuming OpenAI preprints, splitting the swap of kᴺ⊗kᴺ across two cuts needs total border rank above 2N for N ≥ 1,765,918'
author: "Aditya Reddy Pullagurla (decomposition.ai)"
date: "23 December 2026 · DOI: 10.5281/zenodo.25571086 · Preprint, not peer reviewed"
fontsize: 11pt
geometry: margin=1in
colorlinks: true
linkcolor: black
urlcolor: blue
header-includes:
 - \usepackage{microtype}
 - \usepackage{tikz}
 - \setlength{\emergencystretch}{3em}
 - \newcommand{\SWAP}{\mathrm{SWAP}}
 - \newcommand{\Pb}{\underline{P}}
 - \newcommand{\rk}{\operatorname{rank}}
 - \newcommand{\oprk}{\operatorname{op\text{-}rank}}
 - \newcommand{\Gr}{\operatorname{Gr}}
 - \newcommand{\End}{\operatorname{End}}
---

## Abstract

**This is a conditional record.** Except for Theorem 5 and Proposition 4, every result assumes statements from two unrefereed OpenAI preprints of 24 November and 19 December 2026, taken as three hypotheses. They are stated as Hypotheses O1, O2 and O3 in Section 2, with version, status and the places where they are used.

For a field $k$, write $\Pb_k(N)$ for the least $r+R$ such that the swap $\SWAP_N$ of $k^N\otimes k^N$ lies in the Zariski closure of the sums $P+E$ in which $P$ is a sum of $r$ Kronecker products and $\rk E\le R$. This is the border form of the rank in Naslund's crossing problem. **Assuming O1** (Theorem 3), for every field $k$ and every integer $N\ge 6$,
$$\Pb_k(N)\ \ge\ 2N^{\mu^*(N)},\qquad \mu^*(N)=\sqrt2-\frac{1}{\log_2 N}-\sqrt{\frac{2\sqrt2}{\log_2 N}-\frac{1}{(\log_2 N)^2}} .$$
Consequently $\Pb_k(N)>2N$ for every integer $N\ge 1{,}765{,}918$. The threshold is certified in exact rational arithmetic. The best lower bound valid for all $N$ in the border setting known to us is $2N-2$ (Green over $\mathbb C$; Bulgaru over every field). Growth $N^{\sqrt2+o(1)}$ was already known as a consequence of OpenAI's sharp crossing exponent (stated by Peng). Assuming OpenAI's spectral plane book, Bulgaru proved the analogous finite bound for a common bound on both ranks. Our step is a concavity argument that bounds the sum $r+R$ directly, which gains a factor 2.

Further conditional results: the region of achievable exponent pairs for two crossing wires of arbitrary dimension sequences, with matching integral constructions (Lemma 1, Theorem 2); exact minimax exponents for several multi-wire cut families, with matching constructions (Theorem 7, using Peng's vector bound, Proposition 6); and explicit characteristic-free constants in OpenAI's quantitative obstruction to exchanging two registers by block operators (Theorem 8, Corollary 9).

**Unconditional result** (Theorem 5). Over every field, if $\SWAP_N\otimes I_{a'}\otimes I_{b'}$ lies in the Zariski closure of sums $P+E$ with $\oprk P\le r$ ($1\le r\le N-1$) and $\rk E\le R$, then $R\ge \max_{1\le d\le\lfloor N/r\rfloor} d(N-rd)\,a'b'$, for all ancilla dimensions $a',b'\ge1$. For exact splittings without ancillas this bound is Bulgaru's [Bulgaru 2026, Lemma 3.1]; the passage to the Zariski closure and the ancillas are new. Proposition 4 recovers $P_k(N)\le2N$ for $N\in\{1,2,4,8\}$ (char $k\ne2$) from Rossman and Zhu's polarization and Hurwitz's theorem.

The proofs are on paper. Two programs that share no code check every finite identity and inequality in exact arithmetic. This preprint has not been peer reviewed.

## 1. Introduction and prior work

The swap $\SWAP_N:k^N\otimes k^N\to k^N\otimes k^N$, $x\otimes y\mapsto y\otimes x$, is a four-index tensor $\SWAP_N[i,j,k,l]=\delta_{il}\delta_{jk}$ made of two crossing wires. It has two matrix flattenings of full rank $N^2$: the ordinary matrix rank, and the operator rank, the least $r$ with $\SWAP_N=\sum_{i=1}^r X_i\otimes Y_i$. Naslund asked for a superlinear lower bound on the total size of any splitting of this tensor into a part of small operator rank and a part of small matrix rank [Naslund 2020]. We did not read the source; we use the formulation in Peng [Peng 2026, Section 3], which identifies the rank in question with $P_k(N)=\min(r+R)$ over exact splittings $\SWAP_N=P+E$, $\oprk P\le r$, $\rk E\le R$. We study its border version $\Pb_k(N)$ (Section 2).

**Known results.** Green proved $P_K(N)\ge 2N$ for $N\ge5$ over every field $K$, hence $P(8)=16$ [Green 2026c], determined $P(5)=11$ in characteristic $0$ [Green 2026a], and gave constructions with $P(N)\le 2N$ for $N\in\{2,4,8\}$ and trade-off curves [Green 2026b]. For the border version Green proved $\Pb(N)\ge 2N-2$ for every $N$, by a top Chern class argument over $\mathbb C$ (Bulgaru proved $p+q\ge2N-2$ for exact and geometric border pairs in every characteristic, by Chern classes in the Chow ring [Bulgaru 2026, Proposition 3.4]), together with $\binom N2$ and $\lfloor N^2/4\rfloor$ singular values at least one when $P$ has one or two Kronecker terms [Green 2026d]; further records treat $N=5$ [Green 2026e, 2026f, 2026g]. Bulgaru proved, over every field, the exact values $f_N(1)=f_N(2)=\binom N2$ of the least matrix rank left after subtracting one or two Kronecker products, and the border bounds $\underline f_N(p)\ge p_+\lfloor N/p_+\rfloor^2$ with $p_+=2\lceil p/2\rceil+1$ and $\underline f_N(2a)\ge 2N-1-2a$ [Bulgaru 2026, Theorem 1.2]. For exact splittings he also proved $r(T)\ge(m-a)b$ when the first factors map a $b$-dimensional subspace into an $a$-dimensional one [Bulgaru 2026, Lemma 3.1]. Rossman and Zhu proved that the partial-transpose rank of a fully symmetric matrix is at most $2^{d-1}$ times the sum-of-squares length of the associated $d$-multiquadratic form, in characteristic $\ne2$ [Rossman–Zhu 2025, Lemma 3.15 and Proposition 3.16].

OpenAI introduced Euclidean spectral prices of tensors placed in a real Hilbert space [OpenAI Nov 2026, Theorem 1.1] and proved, using integral crossing decompositions that originate with Anthropic and Khoruzhii (as cited in [OpenAI Nov 2026, Section 4.1]), that the common exponent of the two flattening ranks for two wires of dimensions $2^{nt+o(n)}$ and $2^{nu+o(n)}$ (for the dimension sequences of their Theorem 4.1) is $\sqrt{t^2+u^2}$, also for Zariski closure [OpenAI Nov 2026, Corollary 6.2]. Peng deduced $P_F(n)=n^{\sqrt2+o(1)}$ over every field, which answers Naslund's question asymptotically assuming the OpenAI preprint [Peng 2026, Corollary 2]. Eriksson, taking the preprint's statements as inputs, determined the obstruction region $R(t,u)$ for two wires with a shift and the Gram geometry for three wires [Eriksson 2026, Theorems 3.1 and 3.2]. Assuming a spectral plane book (the five OpenAI SpectralBooks inputs of [Bulgaru 2026, §19.1]), Bulgaru proved $N^{\sqrt2}\le\underline D_K(N)$ for every $N$, where $\underline D_K(N)$ is the least sum of geometric means $\sum_i\sqrt{r_is_i}$ of the two ranks over border decompositions of the identity [Bulgaru 2026, Theorems 1.1 and 19.1]. Step 1 of the proof of [Bulgaru 2026, Theorem 19.1] places the four legs at the corners of a square with two interior hubs, exactly as we do, and gives, for a two-term border decomposition whose two cut ranks are both at most $C$, the explicit bound $\log_2 C\ge\sqrt2L-2^{3/4}\sqrt L-1$ with $L=\log_2N$. A lower bound on $\underline D_K(N)$ does not by itself bound $\Pb_k(N)$, because one summand may have a large rank on the cut where it is not counted.

OpenAI's December preprint shows that the exchange of two registers does not admit approximation by a bounded number of block operators and a perturbation of small relative rank [OpenAI Dec 2026, Lemma 2.12], and deduces by compactness the existence of constants $c(p,s,\alpha)$ and $c(p,B_0),m_0(p,B_0)$ in two quantitative forms [OpenAI Dec 2026, Corollaries 2.22 and 2.14]. Its Section "Tensors at points of the plane" opens with a dimension argument for exact products.

**What is new here.** (i) Theorem 3: a bound on the sum $r+R$ for every $N\ge6$ that exceeds $2N$ from an explicit integer onward. The placement is Bulgaru's; the new step is the concavity of the price envelope (Lemma 3.1 in Section 4), which lets Jensen's inequality bound $r+R$ rather than $\max(r,R)$. (ii) Theorem 2: the frontier for arbitrary dimension sequences, by restriction of wires (Lemma 1; for equal exponents and unshifted decompositions this restriction step appears in [Peng 2026, proof of Corollary 2]). (iii) Theorem 5: for exact splittings without ancillas its bound is Bulgaru's [Bulgaru 2026, Lemma 3.1]; new are the passage to the Zariski closure (by properness of the Grassmannian) and arbitrary ancillas. (iv) Theorem 7: exact minimax exponents with matching integral constructions. (v) Theorem 8 and Corollary 9: explicit constants, obtained by tracking the constants in OpenAI's proof of [OpenAI Dec 2026, Lemma 2.12].

**Search.** On 23 December 2026 we searched arXiv (by hand through its API, since the automated queries were rate limited), OpenAlex with Crossref fallback, TheoremSearch, Zenodo (records of Green, Eriksson and Bulgaru, and keyword queries), Hexagon (the records of Bulgaru and Peng, read in full at source), GitHub (repositories, and pull requests and issues of google-deepmind/formal-conjectures) and the pinned OpenAI sources. The dated log is in the archive. Accounting for the works above, we found no earlier proof of Theorems 2, 3, 5 (in its border form with ancillas), 7, 8 (as an explicit form of OpenAI's argument) or Corollary 9 as stated; Proposition 4 is known (Rossman–Zhu with Hurwitz). This is not a claim of priority.

Figure 1 shows the region of Theorem 2 and the exponent of Theorem 3. Table 1 compares the results with the strongest prior statements known to us.

\begin{figure}[htbp]
\centering
\begin{tikzpicture}[font=\scriptsize]
\input{figures/fig1.tex}
\end{tikzpicture}
\caption{(a) The region $R(t,u)$ of Theorem 2. Shaded: $R(1,1)$; solid curve: its boundary $\alpha^2+\beta^2=4$; dashed: the boundary of $R(2,1)$, the arc $\alpha^2+\beta^2=10$ for $1\le\alpha\le3$ and the segments at $\alpha=3$ and $\beta=3$. Dots: the unshifted points of [OpenAI Nov 2026, Corollary 6.2]. (b) The exponent $\mu^*(N)$ of Theorem 3 against $m=\log_2N$, with the level $\mu=1$ (bound $2N$) and the limit $\sqrt2$. Exact curves from the formulas, drawn by \texttt{paper/figures/make\_fig1.py}; the threshold is certified by the programs of Section 5.}
\end{figure}

\footnotesize

**Table 1.** Prior results and this paper. "Cond." marks results that assume the unrefereed OpenAI preprints (directly, or as stated inputs).

| Question | Strongest prior statement | Setting | This paper |
|:-----------|:---------------------------|:-----------|:---------------------------|
| Border $\Pb(N)$, all $N$ | $\Pb(N)\ge 2N-2$ [Green 2026d; Bulgaru 2026, Prop. 3.4]; exact $P_K(N)\ge 2N$, $N\ge5$ [Green 2026c] | $\mathbb C$ (Green), every field (Bulgaru); exact, every field | $\Pb_k(N)\ge 2N^{\mu^*(N)}$, $N\ge6$; $>2N$ for $N\ge 1{,}765{,}918$ (Thm. 3, cond.) |
| Growth of $P(N)$ | exponent $\sqrt2$ [OpenAI Nov 2026, Cor. 6.2]; $P_F(n)=n^{\sqrt2+o(1)}$ [Peng 2026, Cor. 2] | asymptotic, cond. | explicit for every $N\ge6$ (Thm. 3, cond.) |
| Finite $N$, two-term decompositions | common bound $C$ on both ranks: $\log_2C\ge\sqrt2L-2^{3/4}\sqrt L-1$ [Bulgaru 2026, proof of Thm. 19.1] | every field, cond. | bound on $r+R$; gains a factor 2 (Thm. 3) |
| Two wires, shifted | region $R(t,u)$ as an obstruction [Eriksson 2026, Thm. 3.1]; constructions for special dimensions [OpenAI Nov 2026, Thm. 4.1] | cond. | iff for all dimension sequences, integral constructions (Lem. 1, Thm. 2, cond.) |
| $\SWAP_N-P$, $\oprk P\le r$ | $\binom N2$ ($r=1$), $\lfloor N^2/4\rfloor$ ($r=2$) [Green 2026d]; $p_+\lfloor N/p_+\rfloor^2$, $2N-1-r$ ($r$ even) [Bulgaru 2026, Thm. 1.2]; exact $d(N-rd)$ [Bulgaru 2026, Lem. 3.1] | no ancillas; $\mathbb C$; every field | $R\ge\max_d d(N-rd)\,a'b'$ on the border, all ancillas, every field (Thm. 5, unconditional) |
| $k$ wires, $k\ge3$ | Gram geometry for $k=3$ [Eriksson 2026, Thm. 3.2]; vector bound [Peng 2026, Lem. A.1] | lower bounds, cond. | exact values with constructions (Thm. 7, cond.) |
| Exchange by block operators | constants $c(p,s,\alpha)$, $c(p,B_0)$, $m_0(p,B_0)$ exist [OpenAI Dec 2026, Cors. 2.22, 2.14] | compactness | explicit and free of $p$; $S_0^s\ge N$ without error, sharp (Thm. 8, Cor. 9, cond.) |

\normalsize

## 2. Setting and inputs from unrefereed preprints

**Notation.** Let $k$ be a field and $\bar k$ an algebraic closure. A *wire* of dimension $d$ between sites $U,V$ is $E_{UV}(d)=\sum_{i=1}^d e_i\otimes e_i$. For a bipartition $I\mid J$ of the legs of a tensor, $\rk_{I\mid J}$ is the rank of the corresponding flattening. Write $\SWAP_N[i,j,k,l]=\delta_{il}\delta_{jk}$ with legs $X_+=i$, $Y_+=j$, $Y_-=k$, $X_-=l$, so the wires join $X_+$ to $X_-$ and $Y_+$ to $Y_-$. The cut $(X_+,Y_+)\mid(X_-,Y_-)$ gives the matrix rank $\rk$; the cut $(X_+,Y_-)\mid(X_-,Y_+)$ gives the operator rank $\oprk$. Set
$$\mathcal A_{r,R}=\{P+E:\oprk P\le r,\ \rk E\le R\},\qquad \Pb_k(N)=\min\{r+R:\SWAP_N\in\overline{\mathcal A_{r,R}}\},$$
where the bar is Zariski closure over $\bar k$. A closure over $k$ is contained in the closure over $\bar k$, so lower bounds proved over $\bar k$ hold over $k$. A *price* is $H(T)=\log_2F(T)$ for a spectral point $F$ in the sense of [OpenAI Nov 2026, Section 2.1]: $F$ is multiplicative under tensor products, additive under direct sums and monotone under restriction, so prices add under tensor products and do not increase under local linear maps and contractions. For a finite $S\subset\mathbb R^D$, $W(S)=\sqrt{2\pi}\,\mathbb E\max_{x\in S}\langle G,x\rangle$ with $G$ standard Gaussian, normalized so that a segment has width equal to its length. Since support functions add under Minkowski sums, $W([0,1]\times[0,h])=1+h$; in particular $W(\{0,1\}^2)=2$.

The following statements are used as hypotheses. All three are taken from [OpenAI Nov 2026] and [OpenAI Dec 2026], preprints of the OpenAI Math Release at github.com/openai/math, commit `25d68c071b4859f800ddbe07a3d51f37830104d2`, read in the LaTeX sources at that commit. Both are preprints and, as far as we know, have not been peer reviewed. Eriksson's record [Eriksson 2026] takes statements of [OpenAI Nov 2026] as inputs; we do not use any statement of Eriksson as an input, and we prove the necessity half of Theorem 2 from O1.

**Hypothesis O1** (Euclidean prices; [OpenAI Nov 2026, Theorems 1.1, 1.2, 5.3, Equation (2.3), Lemma 2.1]). For every field $k$ and every real Hilbert space $K$ there is a compatible assignment $H(T;x)$ of prices to tensors over $k$ with indices placed at points $x$ of $K$ such that: (a) a wire of dimension $q$ between $u$ and $v$ costs $\|u-v\|\log_2q$, and the diagonal $\Delta_S(q)$ sharing one $q$-valued label among the sites of a finite set $S$ costs $W(S)\log_2q$ (Theorem 1.1(1); for sets in a Euclidean flat also Theorem 5.3, with Theorem 1.2 giving flats of every finite dimension); (b) for each finite $S$ of positive diameter the prices of tensors placed in $S$ are $W(S)\log_2F_S$ for a spectral point $F_S$ (Theorem 1.1(2)); (c) if tensors $T_i$ are produced with the same output spaces on a finite set $S$ of positive diameter, possibly with different auxiliary sites, then
$$H\Big(\sum_iT_i\Big)\le W(S)\log_2\sum_i2^{H(T_i)/W(S)}\le\max_iH(T_i)+W(S)\log_2\#\{i\}$$
(Equation (2.3), with $\delta(S)=W(S)$ by (a)); (d) in a fixed format and at a fixed placement $x$, if $H(U;x)\le B$ for every nonzero $U$ in a set $\mathcal A$, then $H(T;x)\le B$ for every nonzero $T$ in the Zariski closure of $\mathcal A$, the closure being geometric when the tensors and prices are taken over $\bar k$ (Lemma 2.1).

**Hypothesis O2** (shifted crossing; [OpenAI Nov 2026, Theorem 4.1]). Let $t,u>0$, $S=t^2+u^2$ and $-S<\delta<S$. There are integers $d_X,d_Y$ depending on $n$, with $\log_2d_X=nt+o(n)$ and $\log_2d_Y=nu+o(n)$, and a decomposition $E_{X_+X_-}(d_X)\otimes E_{Y_+Y_-}(d_Y)=T_++T_-$ such that $T_+$ and $T_-$ have flattening ranks at most $2^{n\sqrt{S+\delta}+o(n)}$ and $2^{n\sqrt{S-\delta}+o(n)}$ on the cuts $X_+Y_+\mid X_-Y_-$ and $X_+Y_-\mid X_-Y_+$ respectively. The tensors and both matrix factorizations can be chosen over $\mathbb Z$.

**Hypothesis O3** (the reduction in the proof of [OpenAI Dec 2026, Corollary 2.14]). Let $p$ be a prime and $k=\overline{\mathbb F}_p$, the field over which that section of [OpenAI Dec 2026] works. In the setting of [OpenAI Dec 2026, Definitions 2.3, 2.5 and Corollary 2.14] (symbols in an abelian group with a finite quotient $Q$ of order $q_0\ge2$), with messages in $G=(\mathbb Z/r)^\Pi$, $\Pi=\mathbb F_s^2$, $r\in\{q_0,q_0+1\}$ prime to the characteristic, registers $A=k[G]\otimes M^{\otimes 2C}$, $B=k[G]\otimes\bigotimes_{v,b}(W\otimes M^{\otimes h})^{\otimes a}$ and $C=2(s^2+s(s+1))$, a test as in that corollary yields operators $\Phi,\Psi$ and correct-guess parts $\Phi_0,\Psi_0$ with $\Psi_0=\mathrm{Add}\,\Phi_0$, deletion errors of rank fraction at most $s^2r(1-\delta)^a$, a completion $P$ of $\Phi_0$ with $\rho(P-\Phi_0)\le 2s^2af$, a common block decomposition of both products with at most $L^{2C}$ types of first-register dimension at most $D_0^{2C}$ and kernel errors at most $2s^2C\eta$, and the inversion step bounding the error of $V\widetilde U^{-1}$ by $2\rho(\mathcal R)+\rho(\mathcal R')$. The Fourier change of basis in the proof of [OpenAI Dec 2026, Theorem 2.7] and three shears then turn block approximation of addition into block approximation of the exchange with three times the error fraction.

The following table lists the hypotheses used by each statement.

\small

| Statement | Uses | Status |
|:------|:------------------|:--------|
| Lemma 1 | O2 | conditional |
| Theorem 2 | O1 (necessity), O2 via Lemma 1 (sufficiency) | conditional |
| Theorem 3 | O1 | conditional |
| Proposition 4 | Hurwitz composition algebras | unconditional |
| Theorem 5 | projective elimination | unconditional |
| Proposition 6 | O1 | conditional |
| Theorem 7 | O1, O2, Lemma 1, Theorem 2, Proposition 6 | conditional |
| Theorem 8 | O1 | conditional |
| Corollary 9 | O1, O3, Theorem 8 | conditional |

\normalsize

## 3. Results

**Lemma 1** (restriction of wires). *Assume Hypothesis O2.* Let $t,u>0$, $S=t^2+u^2$ and $-S<\delta<S$. For every pair of integer sequences $d_X(n),d_Y(n)\ge1$ with $\log_2d_X(n)=nt+o(n)$ and $\log_2d_Y(n)=nu+o(n)$ there are decompositions over $\mathbb Z$
$$E_{X_+X_-}(d_X(n))\otimes E_{Y_+Y_-}(d_Y(n))=T_+(n)+T_-(n)$$
with integral factorizations across $X_+Y_+\mid X_-Y_-$ and $X_+Y_-\mid X_-Y_+$ of inner dimensions at most $2^{n\sqrt{S+\delta}+o(n)}$ and $2^{n\sqrt{S-\delta}+o(n)}$. The same rank bounds hold over every field.

**Theorem 2** (two crossing wires). *Assume Hypotheses O1 and O2.* Let $k$ be a field, $t,u>0$, $S=t^2+u^2$, and let $d_X(n),d_Y(n)\ge1$ be integer sequences with $\log_2d_X(n)=nt+o(n)$, $\log_2d_Y(n)=nu+o(n)$. For $\alpha,\beta\ge0$ put
$$\mathcal S_n(r_+,r_-)=\{T_++T_-:\rk_{X_+Y_+\mid X_-Y_-}T_+\le r_+(n),\ \rk_{X_+Y_-\mid X_-Y_+}T_-\le r_-(n)\}.$$
There are sequences $r_+(n)\le2^{n\alpha+o(n)}$ and $r_-(n)\le2^{n\beta+o(n)}$ with $E_{X_+X_-}(d_X(n))\otimes E_{Y_+Y_-}(d_Y(n))\in\overline{\mathcal S_n(r_+,r_-)}$ for all $n$ (Zariski closure over $\bar k$) if and only if $(\alpha,\beta)\in R(t,u)$, where
$$R(t,u)=\{(\alpha,\beta)\in\mathbb R_{\ge0}^2:\max(\alpha,\beta)\ge t+u\ \text{ or }\ \alpha^2+\beta^2\ge2S\}.$$
When $(\alpha,\beta)\in R(t,u)$ the decompositions exist over $\mathbb Z$ without closure. For $d_X=d_Y=N$ and $r,R\ge1$, every border decomposition $\SWAP_N\in\overline{\mathcal A_{r,R}}$ satisfies $(\log_Nr)^2+(\log_NR)^2\ge4-o(1)$ as $N\to\infty$, and this is attained.

*Remark.* The necessity half is the obstruction region of [Eriksson 2026, Theorem 3.1], obtained there by taking OpenAI's statements as inputs; we include a proof from O1. The region can also be written with the additional condition $\min(\alpha,\beta)\ge|t-u|$, which is implied by the others: if $\max(\alpha,\beta)<t+u$ and $\alpha^2+\beta^2\ge2S$, then $\min(\alpha,\beta)^2\ge2S-\max(\alpha,\beta)^2>2S-(t+u)^2=(t-u)^2$. The circle $\alpha^2+\beta^2=2S$ meets the line $\alpha=t+u$ at $\beta=|t-u|$, which is the jump in Figure 1(a).

**Theorem 3** (finite-$N$ bound on the crossing rank). *Assume Hypothesis O1.* For every field $k$ and every integer $N\ge6$,
$$\Pb_k(N)\ \ge\ 2N^{\mu^*(N)},\qquad \mu^*(N)=\sqrt2-\frac1{\log_2N}-\sqrt{\frac{2\sqrt2}{\log_2N}-\frac1{(\log_2N)^2}}>0 .$$
The number $m^*=2/(2\sqrt2-1-\sqrt3)$ satisfies $20.751986<m^*<20.751987$, and $1{,}765{,}917<2^{m^*}<1{,}765{,}918$. Hence $\mu^*(N)>1$ and $\Pb_k(N)>2N$ for every integer $N\ge 1{,}765{,}918$, and $\mu^*(N)<1$ for $6\le N\le1{,}765{,}917$. As $N\to\infty$, $\mu^*(N)=\sqrt2-(2\sqrt2/\log_2N)^{1/2}-O(1/\log_2N)$.

**Proposition 4** (Hurwitz splittings; unconditional). For $N\in\{1,2,4,8\}$ let $\mu^u_{i,j}$ be the integral structure constants of the real composition algebra of dimension $N$ in its standard basis $e_0=1,\dots,e_{N-1}$. The integer tensors $P[i,j,k,l]=\sum_u\mu^u_{i,k}\mu^u_{l,j}$ and $E[i,j,k,l]=\sum_u\mu^u_{i,j}\mu^u_{l,k}$ satisfy $P+E=2\,\SWAP_N$, and $\oprk_kP=\rk_kE=N$ over every field $k$. Hence $\Pb_k(N)\le P_k(N)\le2N$ when $\operatorname{char}k\ne2$. The identity fails for $N=16$, and $P+E\equiv0\pmod2$.

Proposition 4 is known. Rossman and Zhu's polarization [Rossman–Zhu 2025, Lemma 3.15 and Proposition 3.16, case $d=2$] bounds the partial-transpose rank by twice the sum-of-squares length, and Hurwitz's theorem gives sum-of-squares length $N$ for $N\in\{1,2,4,8\}$ (as recalled in [Rossman–Zhu 2025]); this yields $P(N)\le2N$ in characteristic $\ne2$. The bound for $N\in\{2,4,8\}$ also follows from Green's constructions [Green 2026b]. We include the statement for the integral form and the rank-$N$ check over every field.

**Theorem 5** (unconditional bound with ancillas). Let $k$ be a field, $N\ge2$, $a',b'\ge1$, $A=k^N\otimes k^{a'}$, $B=k^N\otimes k^{b'}$ and $T=\SWAP_N\otimes I_{a'}\otimes I_{b'}\in\End(A\otimes B)$. For $1\le r\le N-1$ and $R\ge0$ let $\mathcal X_{r,R}=\{P+E:\oprk_{A\mid B}P\le r,\ \rk E\le R\}$. If $T\in\overline{\mathcal X_{r,R}}$ (Zariski closure over $\bar k$), then
$$R\ \ge\ \max_{1\le d\le\lfloor N/r\rfloor}d(N-rd)\,a'b' .$$
For $N=2$, $r=1$ the bound $a'b'$ is attained by $P=I_A\otimes I_B$.

For exact splittings with $a'=b'=1$ the bound is [Bulgaru 2026, Lemma 3.1] with $b=d$ and $a=rd$; Theorem 5 adds the Zariski closure and the ancillas. For $a'=b'=1$ the bound is about $N^2/(4r)$, weaker than Bulgaru's all-field border bound of about $N^2/(r+1)$ or $N^2/(r+2)$ [Bulgaru 2026, Theorem 1.2] for large $N$. Among the $780$ pairs $(N,r)$ with $2\le N\le40$ and $1\le r\le N-1$ it exceeds the border bounds of [Bulgaru 2026, Theorem 1.2] (the two general formulas, the values $\underline f_5(1)=10$ and $\underline f_4(2)=5$, and $\underline f_4(1)\ge\underline f_4(2)$) in $31$ cells: the $20$ cells $r=N-1$ with $N$ even, where it gives $R\ge1$, and $(N,r)=(8,1),(11,1),(14,1)$ and $(4j+1,2j-1)$ for $2\le j\le9$ (computed in `verify/stress.py`). For $r=1,2$ over $\mathbb C$ Green's bounds $\binom N2$ and $\lfloor N^2/4\rfloor$ are at least as strong. The point of Theorem 5 is that it holds for every field with arbitrary ancillas, the setting of [OpenAI Dec 2026, Lemma 2.12].

**Proposition 6** (vector bound, per-cut form [Peng 2026, Lemma A.1]). *Assume Hypothesis O1.* Fix $k\ge2$, weights $\mathbf t\in\mathbb R_{>0}^k$, wire dimensions $d_j(n)$ with $\log_2d_j(n)=nt_j+o(n)$, and $T_k(n)=\bigotimes_jE_{X_j^+X_j^-}(d_j(n))$. A sign vector $\sigma\in\{+1\}\times\{\pm1\}^{k-1}$ defines the cut $A_\sigma\mid B_\sigma$ with $A_\sigma=\{X_j^{\sigma_j}\}$. Let $\mathcal E_k$ be the set of real symmetric positive semidefinite $k\times k$ matrices with unit diagonal and $D_{\mathbf t}=\operatorname{diag}(\mathbf t)$. If, for a nonempty family $\mathcal C$ of such cuts and exponents $\alpha_\sigma\ge0$, there are sequences $r_\sigma(n)\le2^{n\alpha_\sigma+o(n)}$ with $T_k(n)$ in the Zariski closure over $\bar k$ of sums $\sum_{\sigma\in\mathcal C}T_\sigma$, $\rk_{A_\sigma\mid B_\sigma}T_\sigma\le r_\sigma(n)$, for all $n$, then for every $G\in\mathcal E_k$ some $\sigma\in\mathcal C$ has $\alpha_\sigma^2\ge\sigma^{\mathsf T}D_{\mathbf t}GD_{\mathbf t}\sigma$. In particular the common exponent $\alpha^*(\mathcal C;\mathbf t)$ (the infimum of $\alpha$ admitting $r_\sigma(n)\le2^{n\alpha+o(n)}$ for all $\sigma$) satisfies
$$\alpha^*(\mathcal C;\mathbf t)^2\ \ge\ \lambda(\mathcal C;\mathbf t):=\max_{G\in\mathcal E_k}\min_{\sigma\in\mathcal C}\sigma^{\mathsf T}D_{\mathbf t}GD_{\mathbf t}\sigma=\min_{\nu\in\Delta(\mathcal C)}\ \min\{\operatorname{tr}D:\ D\text{ diagonal},\ D\succeq D_{\mathbf t}M_\nu D_{\mathbf t}\},$$
where $M_\nu=\sum_\sigma\nu_\sigma\sigma\sigma^{\mathsf T}$ and $\Delta(\mathcal C)$ is the simplex of weights on $\mathcal C$.

Peng states the common-exponent form, with the same proof, for products of diagonal tensors; for $k=3$ the Gram geometry is in [Eriksson 2026, Theorem 3.2]. We record the per-cut form and the dual expression, which give the certificates used in Theorem 7.

**Theorem 7** (exact multi-wire exponents). *Assume Hypotheses O1 and O2.* Over every field, with all upper bounds realized by decompositions over $\mathbb Z$:

1. For all $2^{k-1}$ cuts, $\alpha^*=\sqrt{\sum_jt_j^2}$.
2. For two distinct cuts $\sigma^{(1)},\sigma^{(2)}$, with $J=\{j:\sigma^{(1)}_j=\sigma^{(2)}_j\}$, $T_J=\sum_{j\in J}t_j$ and $T_{J^c}=\sum_{j\notin J}t_j$, a pair of exponents is achievable if and only if it lies in $R(T_J,T_{J^c})$; the common exponent is $\sqrt{T_J^2+T_{J^c}^2}$.
3. For $k=3$ and $\mathbf t=(1,1,1)$, every nonempty family $\mathcal C$ of $M$ cuts (all $15$ families) has $\alpha^*=3,\sqrt5,2,\sqrt3$ for $M=1,2,3,4$.
4. For $k=4$, $\mathbf t=\mathbf 1$: the even family $\mathcal C_{4,3}=\{(++++),(++--),(+-+-)\}$ has $4/\sqrt3\le\alpha^*\le1+\sqrt3$, and $\mathcal C_{4,4}=\mathcal C_{4,3}\cup\{(+--+)\}$ has $2\le\alpha^*\le\sqrt6$.
5. For $k\ge3$, $\mathbf t=\mathbf 1$ and any nonempty family $\mathcal C_r$ of cuts with exactly $r$ entries $+1$, $\alpha^*(\mathcal C_r)\ge2\sqrt{r(k-r)/(k-1)}$.

\small

**Table 2.** Gram matrices and dual certificates for $\mathbf t=\mathbf 1$ (checked by both programs).

| $k$ | family ($M$) | $G$ attaining $\lambda$ | dual $(\nu,\operatorname{diag}D)$ | $\lambda$ | upper bound for $\alpha^2$ |
|:--|:----------|:-----------|:-----------|:--|:-----------|
| 3 | any, $M=1$ | $\sigma\sigma^{\mathsf T}$ | $(1)$, $(3,3,3)$ | 9 | 9 |
| 3 | any, $M=2$ | $\operatorname{diag}(J_2,1)$ up to signs | $(\frac12,\frac12)$, $(2,2,1)$ | 5 | 5 |
| 3 | any, $M=3$ | off-diagonal $\pm\frac12$ | $(\frac13)^3$, $(\frac43)^3$ | 4 | 4 |
| 3 | $M=4$ | $I_3$ | $(\frac14)^4$, $(1,1,1)$ | 3 | 3 |
| 4 | $\mathcal C_{4,3}$ | off-diagonal $\pm\frac13$ | $(\frac13)^3$, $(\frac43)^4$ | $16/3$ | $(1+\sqrt3)^2$ |
| 4 | $\{(++\pm\pm)\}$ | $\operatorname{diag}(J_2,I_2)$ | $(\frac14)^4$, $(2,2,1,1)$ | 6 | 6 |
| 4 | $\mathcal C_{4,4}$ | $I_4$ | $(\frac14)^4$, $(1,1,1,1)$ | 4 | 6 |
| 4 | all $8$ | $I_4$ | $(\frac18)^8$, $(1,1,1,1)$ | 4 | 4 |

\normalsize

**Theorem 8** (block operators and exchange). *Assume Hypothesis O1.* Let $k$ be any field, $N\ge2$ an integer, $m=\log_2N$, $A=k^N\otimes A'$ with $\dim A=a=2^{\alpha m}$ ($\alpha\ge1$), $B=k^N\otimes B'$ with $\dim B=b\ge N$, and $T=\SWAP_N\otimes I_{A'}\otimes I_{B'}$. A *block operator* [OpenAI Dec 2026, Definition 2.9] decomposes $A=\bigoplus_i(k^{u_i}\otimes V_i)$ and acts as $\bigoplus_i(I_{u_i}\otimes U_i)$ with $U_i\in\End(V_i\otimes B)$; its total listed block dimension is $\sum_i\dim V_i$. For integers $s,S_0\ge1$ let $\mathcal P_{s,S_0}$ be the set of products of at most $s$ block operators of total listed block dimension at most $S_0$, interleaved with local operators (cf. [OpenAI Dec 2026, Definition 2.11]), and $\mathcal R_\rho=\{\mathcal R:\rk\mathcal R\le\rho ab\}$.

1. If $T\in\overline{\mathcal P_{s,S_0}+\mathcal R_\rho}$, then for every $h>0$, $t_0\in(0,\frac12)$ and integer $J$ with $1\le J\le a$, writing $w=2J+S_0$, at least one of
$$\log_2\Big(1+\frac{S_0+1}J\Big)+\big(\sqrt{1+4s^2h^2}-1\big)\log_2w\ \ge\ 2m\big(\sqrt{1+h^2}-1\big)-(1+h)\qquad(3.1)$$
$$\frac{h^2}{t_0}\alpha m-(1-2t_0)\log_2\frac1\rho\ \ge\ 2m\big(\sqrt{1+h^2}-1\big)-(1+h)\qquad(3.2)$$
holds; for $t_0=0$, (3.2) holds with its left side replaced by $2h\alpha m-\log_2(1/\rho)$.
2. Under the hypothesis of part 1, if $m\ge16$ and $a\ge8(S_0+1)$, then $\log_2(33S_0)\ge m/(10s^2)$ or $\rho\ge2^{-(16\alpha-1)}$. Hence no approximation as in part 1 exists with list lengths and block dimensions at most $2^{cm}$ and $\rho\le c$ whenever $m\ge\max(16,360s^2)$ and $c\le\min(1/(24s^2),2^{-16\alpha})$; both constants are independent of $k$ and of $b$. If $\rho\le2^{-2h\alpha m}$ for some $h>0$ with $2m(\sqrt{1+h^2}-1)>1+h$ and $a\ge8(S_0+1)$, then $s\log_2(33S_0)\ge\frac{\sqrt{1+h^2}-1}hm-\frac{1+h+\log_2(9/8)}{2h}$.
3. If $T\in\overline{\mathcal P_{s,S_0}}$, then $S_0^s\ge N$. Equality is attained, with $T\in\mathcal P_{s,S_0}$, whenever $N=S_0^s$.

**Corollary 9** (constants free of the characteristic). *Assume Hypotheses O1 and O3.* Let $p$ be any prime. In the setting of [OpenAI Dec 2026, Corollary 2.14] over $k=\overline{\mathbb F}_p$ (symbols in an abelian group with a finite quotient $Q$ of order $q_0\ge2$), put $m_0=1000$ and $c(B_0)=2^{-(22+192B_0)}$. If $s^2\log_2q_0\ge m_0$ and $\dim M\le q_0^{B_0}$, no test has zero-sum corank fraction at most $f$ and charged rank fraction at most $1-\delta$ ($0<\delta<1$) under the bounds $\max(L,D_0)\le q_0^{c(B_0)}$ and $s^4\eta+s^2af+s^2q_0(1-\delta)^a\le c(B_0)$. The constants $m_0$ and $c(B_0)$ do not depend on $p$.

## 4. Proofs

The proof map below shows which inputs each step uses and where it is proved.

\small

**Proof map.**

| Step | Inputs | Where |
|:------|:--------------------|:------|
| Lemma 1 | O2, restriction to coordinate subspaces | §4.1 |
| Theorem 2, sufficiency | Lemma 1 with a chosen shift | §4.2 |
| Theorem 2, necessity | O1(a),(c),(d), identity (4.1), placements on a circle | §4.2 |
| Lemma 3.1 (concave envelope) | O1(a), two hubs in the unit square | §4.3 |
| Theorem 3 | Lemma 3.1, O1(c),(d), Jensen, exact threshold | §4.3 |
| Proposition 4 | polarized composition identity | §4.4 |
| Theorem 5 | Grassmannian incidence, properness | §4.5 |
| Proposition 6 | O1, identity (4.1), Sion's theorem, SDP duality | §4.6 |
| Theorem 7 | Proposition 6 (lower), Lemma 1 iterated (upper) | §4.6 |
| Theorem 8 | O1 on a rectangle of height $h$ | §4.7 |
| Corollary 9 | O3, Theorem 8(2) with $s=3$ | §4.7 |

\normalsize

We use repeatedly the identity, valid for real $u$ and $\varepsilon$,
$$\Big(1-u+\tfrac12\varepsilon^2\Big)^2-(1-2u+\varepsilon^2)=\Big(u-\tfrac12\varepsilon^2\Big)^2\ge0,\qquad(4.1)$$
so $\sqrt{1-2u+\varepsilon^2}\le1-u+\frac12\varepsilon^2$ for $u\in[-1,1]$, $\varepsilon\in(0,1]$: the distance from a unit vector $x$ to $\varepsilon z$ ($\|z\|=1$, $\langle x,z\rangle=u$) is at most $1-\varepsilon u+\varepsilon^2/2$.

### 4.1 Proof of Lemma 1

Let $(d_X^\circ(m),d_Y^\circ(m))$ be the sequences of O2 at $(t,u,\delta)$, so $\log_2d_X^\circ(m)/m\to t$ and $\log_2d_Y^\circ(m)/m\to u$. Put $m(n)=\min\{m\ge1:d_X^\circ(m)\ge d_X(n),\ d_Y^\circ(m)\ge d_Y(n)\}$. Fix $\eta\in(0,\frac12)$. For large $n$, $m_1=\lceil(1+\eta)n\rceil$ has $\log_2d_X^\circ(m_1)\ge(1+\eta/2)nt\ge\log_2d_X(n)$ and likewise for $Y$, so $m(n)\le(1+\eta)n+1$. For the lower bound choose $M_0$ with $\log_2d_X^\circ(m)\le(1+\eta/2)tm$ for $m\ge M_0$ and let $C_0=\max_{m<M_0}\log_2d_X^\circ(m)$. For $1\le m\le(1-\eta)n$, $\log_2d_X^\circ(m)\le\max(C_0,(1-\eta/2)tn)<\log_2d_X(n)$ for large $n$, so $m(n)>(1-\eta)n$. Hence $m(n)=n+o(n)$; no monotonicity of $d_X^\circ$ is needed.

Take the integral decomposition of O2 at size $m(n)$ with its integral factorizations, and apply the coordinate projections $\mathbb Z^{d_X^\circ(m(n))}\to\mathbb Z^{d_X(n)}$ on the legs $X_\pm$ and $\mathbb Z^{d_Y^\circ(m(n))}\to\mathbb Z^{d_Y(n)}$ on $Y_\pm$. They map each wire to the wire of the smaller dimension, and the inner dimensions of the factorizations do not change: they are at most $2^{m(n)\sqrt{S\pm\delta}+o(m(n))}=2^{n\sqrt{S\pm\delta}+o(n)}$. Reducing modulo any characteristic gives the bounds over every field. $\square$

### 4.2 Proof of Theorem 2

*Sufficiency.* If $\alpha\ge t+u$ take $T_+=E_X\otimes E_Y$, $T_-=0$ (flattening rank $d_Xd_Y=2^{n(t+u)+o(n)}$); symmetrically if $\beta\ge t+u$. Otherwise $\max(\alpha,\beta)<t+u$ and $\alpha^2+\beta^2\ge2S$. Then $\alpha^2<(t+u)^2\le2S$ and $\beta^2<2S$, and $\alpha,\beta>0$ (if $\alpha=0$ then $\beta^2\ge2S\ge(t+u)^2$). Hence $-S<S-\beta^2\le\alpha^2-S<S$. Choose $\delta\in[S-\beta^2,\alpha^2-S]$, so $\sqrt{S+\delta}\le\alpha$ and $\sqrt{S-\delta}\le\beta$, and apply Lemma 1.

*Necessity.* Suppose $(\alpha,\beta)\notin R(t,u)$, so $\max(\alpha,\beta)<t+u$ and $\alpha^2+\beta^2<2S$. Work with the prices of O1 over $\bar k$ in $\mathbb R^2$. In every placement below the target $E_X\otimes E_Y$ has price $2n(t+u)+o(n)$, since its two wires have length $2$.

*Case A: $\min(\alpha,\beta)<|t-u|$.* By symmetry $\alpha<|t-u|$. Place $X_+=Y_-=e_1$ and $X_-=Y_+=-e_1$. Every $T_-$ factors through one wire of length $2$ and dimension $r_-(n)$, so $H(T_-)/(2n)\le\beta+o(1)<t+u$. With $s=\operatorname{sgn}(t-u)$ and centers $\pm\frac12se_1$ for the two sides of $T_+$, $H(T_+)/(2n)\le t(1-\frac s2)+u(1+\frac s2)+\frac\alpha2+o(1)=t+u-\frac12(|t-u|-\alpha)+o(1)$. So every element of $\mathcal S_n$ has price at most $2n(t+u-\eta)+o(n)$ with $\eta=\min(\frac12(|t-u|-\alpha),t+u-\beta)>0$. O1(c) at the two sites $\pm e_1$ adds $W\log_22=2$, and O1(d) passes to the closure, a contradiction for large $n$.

*Case B: $\min(\alpha,\beta)\ge|t-u|$.* Then $|\alpha^2-\beta^2|<(t+u)^2-(t-u)^2=4tu$, so $c=(\alpha^2-\beta^2)/(4tu)\in(-1,1)$. Take unit vectors $x,y$ with $\langle x,y\rangle=c$ and place $X_\pm=\pm x$, $Y_\pm=\pm y$. Then
$$\|tx+uy\|^2=\alpha^2+\tfrac12\big(2S-\alpha^2-\beta^2\big)>\alpha^2,\qquad \|tx-uy\|^2=\beta^2+\tfrac12\big(2S-\alpha^2-\beta^2\big)>\beta^2 .$$
Put $z_\pm=(tx\pm uy)/\|tx\pm uy\|$ and factor $T_\pm$ through centers $\pm\varepsilon z_\pm$ joined by a wire of length $2\varepsilon$ and dimension $r_\pm(n)$. By (4.1), $H(T_+)/(2n)\le t+u-\varepsilon(\|tx+uy\|-\alpha)+\frac{t+u}2\varepsilon^2+o(1)$, and likewise for $T_-$ with $\beta$. With $\Delta=\min(\|tx+uy\|-\alpha,\|tx-uy\|-\beta)>0$ and $\varepsilon=\min(1,\Delta/(t+u))$, every element of $\mathcal S_n$ has price at most $2n(t+u-\varepsilon\Delta/2)+o(n)$; O1(c) adds $W(\{\pm x,\pm y\})\le4$, and O1(d) gives a contradiction.

For $d_X=d_Y=N$ ($t=u=1$, $n=\lceil\log_2N\rceil$), every point of $R(1,1)$ satisfies $\alpha^2+\beta^2\ge4$, since $\max(\alpha,\beta)\ge2$ or $\alpha^2+\beta^2\ge4$. If border decompositions with $(\log_Nr)^2+(\log_NR)^2\le4-\epsilon$ existed for infinitely many $N$, a subsequence of the bounded exponent pairs would converge to a pair outside $R(1,1)$ (we may assume $r,R\le N^2$). The necessity argument above works for each $n$ separately (the price bound and the contradiction hold at every large $n$), so it applies along this subsequence, a contradiction. Sufficiency shows that the bound is attained. $\square$

### 4.3 Proof of Theorem 3

Fix $N\ge6$ and suppose $\SWAP_N\in\overline{\mathcal A_{r,R}}$. If $r=0$ then $R\ge\rk\SWAP_N=N^2$ by lower semicontinuity of rank, and symmetrically if $R=0$; in both cases $r+R\ge N^2>2N^{\sqrt2}>2N^{\mu^*(N)}$ since $N^{2-\sqrt2}\ge\sqrt6>2$ for $N\ge6$. Assume $r,R\ge1$.

Place the legs at the corners of the unit square $S=\{0,1\}^2$: $X_+=(0,1)$, $Y_+=(0,0)$, $X_-=(1,0)$, $Y_-=(1,1)$. Both wires are diagonals of length $\sqrt2$, so $H(\SWAP_N)=2\sqrt2\log_2N$, and $W(S)=2$.

**Lemma 3.1** (concave envelope). Assume Hypothesis O1. For $v\ge1$ put $\phi(x)=\frac12\big(x+\sqrt{4-x^2}\big)$ and $\tilde g(v)=N^{\phi(\min(\log_Nv,\sqrt2))}$. Every $P$ with $\oprk P\le r$ and every $E$ with $\rk E\le R$ satisfy $2^{H(P)/2}\le\tilde g(r)$ and $2^{H(E)/2}\le\tilde g(R)$ at this placement, and $\tilde g$ is concave on $[1,\infty)$ for $N\ge 2$.

*Proof.* Factor $P$ across $(X_+,Y_-)\mid(X_-,Y_+)$ through centers $(\frac12,1-t)$ and $(\frac12,t)$, $t\in[0,\frac12]$; each of the four outer wires (dimension $N$) has length $\sqrt{t^2+1/4}$ and the inner wire (dimension $r$) has length $1-2t$. With $x=\log_Nr$, O1(a) and restriction give $H(P)\le\big(2\sqrt{4t^2+1}+(1-2t)x\big)\log_2N$. For $x\le\sqrt2$ take $t^*=x/(2\sqrt{4-x^2})\in[0,\frac12]$; then $\sqrt{4t^{*2}+1}=2/\sqrt{4-x^2}$ and the bracket equals $x+\sqrt{4-x^2}=2\phi(x)$. For $x>\sqrt2$ take $t=\frac12$, giving $2\sqrt2=2\phi(\sqrt2)$. The same holds for $E$ after a rotation by $90^\circ$. On $[0,\sqrt2]$, $\phi'(x)=\frac12\big(1-x/\sqrt{4-x^2}\big)\in[0,\frac12]$, $\phi'(\sqrt2)=0$ and $\phi''(x)=-2/(4-x^2)^{3/2}<0$. With $x=\ln v/\ln N$, $\tilde g'(v)=\tilde g(v)\phi'(x)/v$ vanishes at $v=N^{\sqrt2}$, matching the constant tail, so $\tilde g\in C^1$; and on $(1,N^{\sqrt2})$,
$$\tilde g''(v)=\frac{\tilde g(v)}{v^2}\Big(\phi'(x)\big(\phi'(x)-1\big)+\frac{\phi''(x)}{\ln N}\Big)<0 .$$
Hence $\tilde g'$ is nonincreasing and $\tilde g$ is concave. $\square$

By O1(c) at $S$ (with $W(S)=2$), O1(d) for the closure (the bound $2\log_2(\tilde g(r)+\tilde g(R))$ holds for every nonzero element of $\mathcal A_{r,R}$), and Jensen's inequality,
$$N^{\sqrt2}=2^{H(\SWAP_N)/2}\le\tilde g(r)+\tilde g(R)\le2\,\tilde g\Big(\frac{r+R}2\Big).$$
Put $u=(r+R)/2$ and $y=\sqrt2-1/\log_2N$. Since $\log_2N\ge\log_26>\sqrt2+1$ (certified by $6^{100}>2^{242}$ and $142^2>2\cdot100^2$), $1<y<\sqrt2$, and $\phi(\min(\log_Nu,\sqrt2))\ge y$. On $[0,\sqrt2]$, $\phi$ increases, and $\phi(x)=y$ means $2x^2-4xy+4(y^2-1)=0$ with $x\le y$, so $x=y-\sqrt{2-y^2}$. Therefore
$$\log_Nu\ \ge\ y-\sqrt{2-y^2}=\sqrt2-\frac1{\log_2N}-\sqrt{\frac{2\sqrt2}{\log_2N}-\frac1{(\log_2N)^2}}=\mu^*(N),$$
and $r+R=2u\ge2N^{\mu^*(N)}$. Positivity of $\mu^*$ is $y^2>2-y^2$, that is $y>1$.

*Threshold.* As $\phi$ increases, $\mu^*(N)>1$ if and only if $y>\phi(1)=\frac{1+\sqrt3}2$, that is $\log_2N>m^*=2/(2\sqrt2-1-\sqrt3)$. The integer square roots $28284271247^2<8\cdot10^{20}<28284271248^2$ and $17320508075^2<3\cdot10^{20}<17320508076^2$ give $20.751986<m^*<20.751987$. The exact rational certificate in `verify/stress.py` bounds $\sqrt2,\sqrt3$ by integer square roots at scale $10^{30}$ and $\ln2$, $\ln(N/2^{20})$ by the series $\ln y=2\sum_{j\ge0}z^{2j+1}/(2j+1)$, $z=(y-1)/(y+1)$, with a geometric tail bound; it proves $\log_2(1{,}765{,}917)<m^*<\log_2(1{,}765{,}918)$. Since $\mu^*$ increases with $N$, the claims follow. A 60-digit decimal computation confirms $\mu^*(1{,}765{,}917)<1<\mu^*(1{,}765{,}918)$. $\square$

### 4.4 Proof of Proposition 4

Polarizing $\|xy\|^2=\|x\|^2\|y\|^2$ in the composition algebra gives $\langle xy,zw\rangle+\langle zy,xw\rangle=2\langle x,z\rangle\langle y,w\rangle$. At $(x,y,z,w)=(e_i,e_k,e_l,e_j)$ this reads $P[i,j,k,l]+E[i,j,k,l]=2\delta_{il}\delta_{jk}$. The index $u$ exhibits $P$ as a sum of $N$ terms across $(X_+,Y_-)\mid(X_-,Y_+)$ and $E$ across $(X_+,Y_+)\mid(X_-,Y_-)$. Since $e_0$ is a two-sided unit, $\mu^u_{i,0}=\delta_{iu}$, so at $j=k=0$ both flattenings contain the identity matrix $I_N$ over $\mathbb Z$; hence both ranks equal $N$ over every field. Dividing by $2$ when $\operatorname{char}k\ne2$ gives $\SWAP_N=\frac12P+\frac12E$. Both programs check the identity for $N\in\{1,2,4,8\}$, its failure for $N=16$ (largest entry discrepancy $2$) and the reduction modulo $2$. $\square$

### 4.5 Proof of Theorem 5

Work over $\bar k$. Fix $1\le r\le N-1$ and $1\le d\le\lfloor N/r\rfloor$. If $rd=N$ the bound is $0$; assume $rd<N$ and put $m_0=rda'<\dim A$. Fix a $d$-dimensional $U\subset\bar k^N$ and $W_U=(U\otimes\bar k^{a'})\otimes B$. For $S\in\Gr(m_0,A)$ let $\Pi_S:A\to A/S$ be the quotient map and
$$\mathcal I=\big\{(M,S)\in\End(A\otimes B)\times\Gr(m_0,A):\ \rk\big((\Pi_S\otimes I_B)\circ M|_{W_U}\big)\le R\big\}.$$
On a standard affine chart of the Grassmannian the matrix of $\Pi_S$ is polynomial in the chart coordinates, so $\mathcal I$ is cut out by $(R+1)$-minors and is Zariski closed. If $M=P+E$ with $P=\sum_{i=1}^rX_i\otimes Y_i$ and $\rk E\le R$, the space $S_0=\sum_iX_i(U\otimes\bar k^{a'})$ has dimension at most $m_0$; any $S\supseteq S_0$ of dimension $m_0$ kills $P$ on $W_U$, so $(M,S)\in\mathcal I$. Thus $\mathcal X_{r,R}\subseteq\pi_1(\mathcal I)$, which is closed because the Grassmannian is complete. So $T\in\pi_1(\mathcal I)$: some $S$ has $\rk((\Pi_S\otimes I_B)\circ T|_{W_U})\le R$. But $T(W_U)=A\otimes(U\otimes\bar k^{b'})$, whose image under $\Pi_S\otimes I_B$ is $(A/S)\otimes(U\otimes\bar k^{b'})$, of dimension $(N-rd)a'\cdot db'$. Maximize over $d$. For $N=2$, $r=1$, $(\SWAP_2-I_4)\otimes I_{a'}\otimes I_{b'}$ has rank $a'b'$. $\square$

### 4.6 Proofs of Proposition 6 and Theorem 7

*Proposition 6.* Given $G\in\mathcal E_k$, choose unit vectors $v_j\in\mathbb R^k$ with Gram matrix $G$ and place $X_j^\pm=\pm v_j$. The target has price $2nS_1+o(n)$, $S_1=\sum_jt_j$. Put $w_\sigma=\sum_j\sigma_jt_jv_j$, so $\|w_\sigma\|^2=\sigma^{\mathsf T}D_{\mathbf t}GD_{\mathbf t}\sigma$. Suppose $\alpha_\sigma<\|w_\sigma\|$ for all $\sigma\in\mathcal C$, put $z_\sigma=w_\sigma/\|w_\sigma\|$, and factor each $T_\sigma$ through centers $\pm\varepsilon z_\sigma$. By (4.1),
$$\frac{H(T_\sigma)}{2n}\le\sum_jt_j\Big(1-\varepsilon\langle\sigma_jv_j,z_\sigma\rangle+\frac{\varepsilon^2}2\Big)+\varepsilon\alpha_\sigma+o(1)=S_1-\varepsilon(\|w_\sigma\|-\alpha_\sigma)+\frac{S_1}2\varepsilon^2+o(1).$$
With $\Delta=\min_\sigma(\|w_\sigma\|-\alpha_\sigma)$ and $\varepsilon=\min(1,\Delta/S_1)$, all summands cost at most $2n(S_1-\varepsilon\Delta/2)+o(n)$; O1(c) adds an amount independent of $n$, and O1(d) passes to the closure, a contradiction. For the dual form, $\mathcal E_k$ and $\Delta(\mathcal C)$ are compact and convex and the objective is bilinear, so Sion's theorem gives $\max_G\min_\nu=\min_\nu\max_G\langle D_{\mathbf t}M_\nu D_{\mathbf t},G\rangle$; weak duality gives $\langle D_{\mathbf t}M_\nu D_{\mathbf t},G\rangle\le\operatorname{tr}D$ when $D\succeq D_{\mathbf t}M_\nu D_{\mathbf t}$ is diagonal, and Slater's condition ($G=I_k$) gives equality. $\square$

*Theorem 7, part 1.* Lower bound: $G=I_k$ gives $\sum_jt_j^2$ for every $\sigma$. Upper bound by induction on $k$: $k=2$ is Lemma 1 with $\delta=0$. Given the decomposition for wires $1,\dots,k-1$ with integral factorizations of inner dimension $r_\tau\le2^{n\sqrt{\sum_{j<k}t_j^2}+o(n)}$ (padded with zero rows and columns to this exact growth), apply Lemma 1 with $\delta=0$ to $E_{U_+U_-}(r_\tau)\otimes E_{X_k^+X_k^-}(d_k)$ and contract back: each $T_\tau\otimes E_k$ splits into two tensors on the cuts $(\tau,+1)$ and $(\tau,-1)$ of inner dimension at most $2^{n\sqrt{\sum_jt_j^2}+o(n)}$.

*Part 2.* Flipping the ends of wires reduces to $\sigma^{(1)}=(+,\dots,+)$ and $\sigma^{(2)}_j=+1$ exactly for $j\in J$; both $J$ and $J^c$ are nonempty. Merging the wires in $J$ and in $J^c$ into two wires of dimensions $2^{nT_J+o(n)}$ and $2^{nT_{J^c}+o(n)}$ identifies the two cuts with the two crossing cuts of Theorem 2.

*Part 3.* $M=1$: $G=\sigma\sigma^{\mathsf T}$ gives $9$, and $9$ is trivial. $M=2$: part 2 with $\{|J|,|J^c|\}=\{1,2\}$ gives $\sqrt5$. $M=4$: part 1 gives $\sqrt3$. $M=3$: by sign symmetry $\mathcal C=\{(+++),(++-),(+-+)\}$. The matrix with off-diagonal entries $(\frac12,\frac12,-\frac12)$ in positions $(12),(13),(23)$ lies in $\mathcal E_3$ and gives $\sigma^{\mathsf T}G\sigma=4$ on $\mathcal C$ (and $0$ on $(+--)$), so $\alpha^*\ge2$. For the upper bound apply Lemma 1 to wires $1,2$ with $\delta_0=1\in(-2,2)$: $T_+$ has inner dimension $2^{n\sqrt3+o(n)}$ and $T_-$ has $2^{n+o(n)}$. Leave $T_-\otimes E_3$ unsplit, of rank at most $2^{2n+o(n)}$ on $(+-+)$. Apply Lemma 1 with $\delta=0$ to $E_{U_+U_-}(r_+)\otimes E_3$ ($S=3+1=4$) and contract, giving two tensors on $(+++)$ and $(++-)$ of rank at most $2^{2n+o(n)}$.

*Part 4.* Lower bounds: the matrices of Table 2 (checked exactly). For $\mathcal C_{4,3}$: Lemma 1 on wires $1,2$ with $\delta_0=2\sqrt3-2\in(0,2)$; merge wires $3,4$ into one wire $E_{34}$ of dimension $2^{2n+o(n)}$ and apply Lemma 1 with $\delta=0$ to $E_{U_+U_-}(r_+)\otimes E_{34}$, where $S=(2+\delta_0)+4=(1+\sqrt3)^2$; this covers $(++++)$ and $(++--)$. Leave $T_-\otimes E_3\otimes E_4$ unsplit on $(+-+-)$: since $2-\delta_0=(\sqrt3-1)^2$, its rank is at most $2^{n(\sqrt3-1+2)+o(n)}=2^{n(1+\sqrt3)+o(n)}$. For $\mathcal C_{4,4}$: Lemma 1 on wires $1,2$ with $\delta_0=0$; on $T_+\otimes E_3\otimes E_4$ merge $(E_3,E_4)$ into $E_{34}$ joining $(X_3^+,X_4^+)$ to $(X_3^-,X_4^-)$, and on $T_-\otimes E_3\otimes E_4$ into $\widetilde E_{34}$ joining $(X_3^+,X_4^-)$ to $(X_3^-,X_4^+)$ (a wire is symmetric in its two ends); Lemma 1 with $\delta=0$ and $S=2+4=6$ splits each into the four cuts of $\mathcal C_{4,4}$ with rank at most $2^{n\sqrt6+o(n)}$.

*Part 5.* $G=\frac k{k-1}I_k-\frac1{k-1}J_k$ has eigenvalues $0$ and $\frac k{k-1}$ and unit diagonal, and for $\sigma$ with $r$ entries $+1$, $\sigma^{\mathsf T}G\sigma=\frac{k^2-(2r-k)^2}{k-1}=\frac{4r(k-r)}{k-1}$. $\square$

### 4.7 Proofs of Theorem 8 and Corollary 9

*Part 1.* The argument is OpenAI's proof of [OpenAI Dec 2026, Lemma 2.12] (rectangle placement, packing into rows of a fixed width, routing of the width factor through the middle of each interval, and an error factored through a middle segment), with the constants tracked. Place the terminals at the corners of $\{0,1\}\times\{0,h\}$: $B_{\rm in}=(0,0)$, $B_{\rm out}=(1,0)$, $A_{\rm in}=(0,h)$, $A_{\rm out}=(1,h)$, and write $C_0=\log_2a+\log_2b$. The exchange consists of two diagonal wires of dimension $N$ and two horizontal ancilla wires of dimensions $a/N$ and $b/N$, so $H(T)=C_0+2m(\sqrt{1+h^2}-1)$; and $W=1+h$.

Product. Let $r=\lfloor a/J\rfloor\ge1$ and $w_0=\lceil a/r+S_0\rceil$. Writing $a=rJ+q$ with $0\le q<J$ gives $a/r\le2J-1$, so $w_0<w$, and $rw_0/a<1+r(S_0+1)/a\le1+(S_0+1)/J$. As in the proof of [OpenAI Dec 2026, Lemma 2.12], a block operator with block dimensions $d_i$ and multiplicities $u_i$ ($\sum_id_iu_i=a$, $\sum_id_i\le S_0$) fits into $r$ identical rows of width $\sum_id_i\lceil u_i/r\rceil\le a/r+S_0\le w_0$, through a local embedding $A\hookrightarrow\bar k^r\otimes\bar k^{w_0}$ and a local projection back. Pad to exactly $s$ block factors and divide $[0,1]$ into $s$ intervals of length $1/s$. Route the $B$-wire and the row-index wire (dimension $r$) horizontally, and the width-$w_0$ factor from $(t_j,h)$ to $(t_j+\frac1{2s},0)$ and back to $(t_j+\frac1s,h)$, a path of length $\frac1s\sqrt{1+4s^2h^2}$. Summing over intervals,
$$H(P)\le C_0+\log_2\Big(1+\frac{S_0+1}J\Big)+\big(\sqrt{1+4s^2h^2}-1\big)\log_2w .$$
Error. Route $B_{\rm in}$ and $A_{\rm in}$ to $(t_0,0)$, factor $\mathcal R$ through a horizontal wire of dimension $\rk\mathcal R\le\rho ab$ from $(t_0,0)$ to $(1-t_0,0)$, and route out. Then
$$H(\mathcal R)\le2t_0\log_2b+2\sqrt{t_0^2+h^2}\log_2a+(1-2t_0)\big(C_0-\log_2(1/\rho)\big)<C_0+\frac{h^2}{t_0}\alpha m-(1-2t_0)\log_2\frac1\rho,$$
using $2\sqrt{t_0^2+h^2}-2t_0=2h^2/(\sqrt{t_0^2+h^2}+t_0)<h^2/t_0$; at $t_0=0$, $H(\mathcal R)\le C_0+2h\alpha m-\log_2(1/\rho)$. By O1(c) with two summands and O1(d), $H(T)\le\max(H(P),H(\mathcal R))+(1+h)$, which gives (3.1) or (3.2).

*Part 2.* Take $h=\sqrt{2/m}$, $t_0=\frac14$, $J=8(S_0+1)$, so $w=17S_0+16\le33S_0$ and $1+(S_0+1)/J=\frac98$. For $m\ge16$: $2m(\sqrt{1+2/m}-1)=4/(\sqrt{1+2/m}+1)>400/207$ (from $9\cdot100^2<8\cdot107^2$); $1+h<1.36$ (from $100^2<8\cdot36^2$); $\log_2(9/8)<0.17$ (from $9^{100}<2^{317}$). The right sides of (3.1) and (3.2) exceed $\frac12$, and after subtracting $\log_2\frac98$ the margin exceeds $\frac25$. In (3.1), $\sqrt{1+4s^2h^2}-1<2s^2h^2=4s^2/m$, so $\log_2(33S_0)>m/(10s^2)$; in (3.2), $h^2/t_0=8/m$ and $1-2t_0=\frac12$ give $\rho>2^{-(16\alpha-1)}$. If $L,D_0\le2^{cm}$ (so $S_0\le2^{2cm}$), $m\ge\max(16,360s^2)$ and $c\le\min(1/(24s^2),2^{-16\alpha})$, then $16S_0\le2^{4+2cm}<2^m\le a$, $\log_2(33S_0)<2cm+6\le m/(10s^2)$, and $\rho\le c<2^{-(16\alpha-1)}$, so both alternatives fail. In the small-error regime the $t_0=0$ bound gives $H(\mathcal R)\le C_0<H(T)-(1+h)$, ruling out the error branch, and $\sqrt{1+4s^2h^2}-1<2sh$ in (3.1) gives the stated inequality.

*Part 3.* With $\mathcal R=0$ no sum is formed and O1(d) applies directly to $\mathcal P_{s,S_0}$. Take $J=1$, so $r=a$; every multiplicity satisfies $1\le u_i\le a$, hence $\lceil u_i/a\rceil=1$ and each row has width $\sum_id_i\le S_0$. Thus $H(P)\le C_0+\sqrt{1+4s^2h^2}\log_2S_0$ for every $h>0$. Comparing with $H(T)$, dividing by $2h$ and letting $h\to\infty$ gives $m\le s\log_2S_0$. If $N=q^s$ with $q=S_0$, write $k^N=(k^q)^{\otimes s}$ in both registers; in round $j$ a local permutation of $A$ brings its $j$-th factor to a fixed slot, one block operator with a single block $V_1=k^q$ swaps that slot with the $j$-th factor of $B$, and a local permutation moves it back. This realizes $T\in\mathcal P_{s,q}$ exactly ($s=2$, $q=2$ is checked by `verify/stress.py`). The dimension argument for exact products at the start of the section "Tensors at points of the plane" of [OpenAI Dec 2026] bounds the span reached by $s$ block operators by $(\sum_j(\dim V_j)^2)^s\le S_0^{2s}$; part 3 improves this to $S_0^s$ and allows closure.

*Corollary 9.* Suppose a test exists with $c=c(B_0)$ and $s^2\log_2q_0\ge1000$. Here $k=\overline{\mathbb F}_p$ and $Q$ is the finite quotient of order $q_0$ of the symbol group. Take $r\in\{q_0,q_0+1\}$ prime to $p$; since $q_0^2\ge q_0+2>r$, an injection of sets $\mathbb Z/r\hookrightarrow Q^2$ exists. Then $N=|G|=r^{s^2}$ has $m=s^2\log_2r\ge1000$, and $\alpha=\log_2\dim A/m\le1+12B_0$ because $C=4s^2+2s\le6s^2$ and $\dim M\le r^{B_0}$. By O3 the products are block operators for one decomposition with total listed block dimension $S_0\le L^{2C}D_0^{2C}\le q_0^{4cC}\le2^{24cs^2\log_2q_0}\le2^{24cm}$, and $(P,\Psi_0)$ lies in the closure of pairs $(U+\mathcal R,V+\mathcal R')$ with $\rho(\mathcal R)\le2s^2C\eta+2s^2af+s^2r(1-\delta)^a$ and $\rho(\mathcal R')\le2s^2C\eta+s^2r(1-\delta)^a$. The inversion step and the fixed correction $\mathrm{Add}-\Psi_0P^{-1}$ (rank fraction at most $2s^2af$) put addition in the closure of a single block operator plus an error of rank fraction at most
$$2\rho(\mathcal R)+\rho(\mathcal R')+2s^2af\le6s^2C\eta+6s^2af+3s^2r(1-\delta)^a\le36s^4\eta+6s^2af+\tfrac92s^2q_0(1-\delta)^a\le36c,$$
using $r\le q_0+1\le\frac32q_0$. The Fourier change of basis and three shears (O3) give the exchange in the closure of products of $3$ block operators and local operators plus an error of rank fraction $\rho\le108c$. Apply Theorem 8(2) with $s=3$: (i) $\log_2(16S_0)\le4+24cm<m\le\log_2\dim A$ since $c<1/5000$; (ii) $\log_2(33S_0)<24cm+6<\frac{27}{2500}m<\frac m{90}$; (iii) $\rho\le108c<2^7\cdot2^{-(22+192B_0)}=2^{-(16(1+12B_0)-1)}\le2^{-(16\alpha-1)}$. Both alternatives fail. $\square$

## 5. Verification

From the unpacked archive, with Python 3.8 or later and assertions enabled (standard library only):

    shasum -a 256 -c SHA256SUMS
    python3 verify/check.py
    python3 verify/check.py --base
    python3 verify/check.py --mutate
    python3 verify/stress.py

Expected output:

    Exact checks hold for Theorems 2, 3, 5, 7, 8, Proposition 4
    and Corollary 9 (integer and rational arithmetic only).
    Base cases hold: N = 2 bound 1/4 attained, two wires with
    G = I_2, N = 2 Hurwitz identity.
    rejected: Proposition 4: N = 16 identity (sedenions: max_diff = 2)
    rejected: Theorem 7: Gram matrix beating alpha* = 2, k = 3, M = 3 (not PSD)
    rejected: Theorem 8: product margin above 1/2 at m = 16
    All 3 corrupted claims were rejected.
    Theorem 5 instances: 175 F_5 trials, 240 F_2 trials and the
    divergent family over Q respect the bound.
    Hurwitz ranks equal N over F_2, F_3, F_5, F_7.
    Theorem 7: primal and dual certificates agree for all 15 k = 3
    cut families and the k = 4 cases.
    60-digit check of N* = 1,765,918; S_0^s = N witness at N = 4;
    case m = 1024 log2(3); concavity grid; 5 corrupted claims rejected.
    Exact check 1,765,917 < 2^(m*) < 1,765,918 (one negative control).
    Region R(t, u) checked at 141 grid points.
    Theorem 5 exceeds the border bounds of Bulgaru's Theorem 1.2 in
    31 of the 780 cells with N <= 40.
    All stress checks hold.

Each run took under 0.2 s on an Apple M5 Max with one process; the logs record the timings. `python3 -O` is refused by both programs.

`verify/check.py` uses integers and `fractions.Fraction` only. It checks the Hurwitz identities and ranks of Proposition 4 and the failure at $N=16$; the integer certificates of Theorem 3 ($N\ge6$, $m^*$ bracket, $m=21$ versus $m=20$); identity (4.1) and the angle choice of Theorem 2; exact ranks of the quotient map of Theorem 5 on five instances; the Gram matrices, the shifts $\delta_0=1$ and $\delta_0=2\sqrt3-2$ (in $\mathbb Q(\sqrt3)$) and the simplex formula for $3\le k\le7$ of Theorem 7; and the rational inequalities of Theorem 8 and Corollary 9. With `--mutate` it confirms that 3 corrupted claims are rejected.

`verify/stress.py` shares no code with it. It tests Theorem 5 on $175$ random perturbations over $\mathbb F_5$, $240$ over $\mathbb F_2$ and a divergent family over $\mathbb Q$; recomputes the Hurwitz ranks over $\mathbb F_2,\mathbb F_3,\mathbb F_5,\mathbb F_7$; checks primal and dual certificates for all $15$ families of Theorem 7(3) and the $k=4$ cases with an $LDL^{\mathsf T}$ test; proves $1{,}765{,}917<2^{m^*}<1{,}765{,}918$ in exact rational arithmetic; checks the region $R(t,u)$ and the shift interval on a rational grid; checks the witness for $S_0^s=N$ at $N=4$ and the case $m=1024\log_23$ of Corollary 9; computes the comparison of Theorem 5 with Bulgaru's bounds; and rejects 6 corrupted claims. A concavity grid and the 60-digit decimal values are sanity checks.

The programs do not check the prose proofs, the hypotheses O1–O3, or the limiting arguments.

## 6. Scope and limits

- **Conditional results.** Lemma 1, Theorems 2, 3, 7, 8, Proposition 6 and Corollary 9 assume Hypotheses O1–O3 (three hypotheses taken from two unrefereed preprints). Corollary 9 is stated over $\overline{\mathbb F}_p$, the field of its source. If those statements fail, these results are unproved. Theorem 5 and Proposition 4 are unconditional.
- **Novelty is narrow.** The asymptotic growth $N^{\sqrt2+o(1)}$ is due to OpenAI's crossing exponent as stated by Peng, the square placement is Bulgaru's, and the lower-bound half of Proposition 6 is Peng's. Theorem 3 improves the finite form by a factor $2$ through concavity and gives the explicit threshold. Proposition 4 is Rossman and Zhu's polarization with Hurwitz's theorem; the exact case of Theorem 5 is Bulgaru's Lemma 3.1; Theorem 8 follows OpenAI's proof of their Lemma 2.12.
- **Gaps.** Theorem 3 says nothing below $N=1{,}765{,}918$; whether $\Pb_k(N)>2N$ is not decided for $N=6,7$ (only $\Pb(6)\ge10$ [Green 2026d] and $P(6)\le14$ [Green 2026b] are known to us) or for $9\le N\le1{,}765{,}917$. Theorem 7 leaves $4/\sqrt3\le\alpha^*(\mathcal C_{4,3})\le1+\sqrt3$ and $2\le\alpha^*(\mathcal C_{4,4})\le\sqrt6$ open.
- **Sources not read.** Naslund's paper is cited through [Peng 2026]; the Anthropic and Khoruzhii constructions through [OpenAI Nov 2026, Section 4.1]. Green's records were read through their Zenodo descriptions only. The OpenAI preprints were read in their pinned LaTeX sources; Bulgaru's and Peng's manuscripts were read in their Hexagon sources (version 4 and version 1).
- **Checks.** The proofs are on paper. They were read by AI referees and have not been peer reviewed or formalized.

## 7. AI disclosure

Text and code were produced with substantial help from AI systems; the author directed the work.

## References

- [Bulgaru 2026] C. Bulgaru, *Rank Costs of the Tensor Swap and Its Secant Loci*, Hexagon preprint hexagon:2612.00814v4 (22 December 2026), https://hexagonmath.org/2612.00814v4. Verification archive: doi:10.5281/zenodo.25471508 (concept doi:10.5281/zenodo.24976756).
- [Eriksson 2026] L. Eriksson, *Sharpness, Quantitative Quadratic Stability, 2D/3D Crossing-Rank Obstruction Geometry, 6x/12x Lazy-Walk Amplification, and Exact-$\mathbb Z$/$\mathbb F_2$ Audit of Euclidean Geometry in the Asymptotic Spectrum of Tensors*, Zenodo preprint (1 December 2026), doi:10.5281/zenodo.24731850.
- [Green 2026a] E. Green, *Splitting the swap: structural lower bounds for Naslund's crossing problem, and P(5) = 11*, Zenodo (24 November 2026), doi:10.5281/zenodo.24490592.
- [Green 2026b] E. Green, *Splitting the swap, II: rank trade-off curves, explicit constructions, and P(6)<=14*, Zenodo (24 November 2026), doi:10.5281/zenodo.24515800.
- [Green 2026c] E. Green, *A uniform lower bound for Naslund's crossing problem via coupled coefficient identities*, Zenodo (25 November 2026), doi:10.5281/zenodo.24524131.
- [Green 2026d] E. Green, *Singular-value bounds for the swap minus Kronecker products, and border crossing rank: $\underline{P}(N)\ge 2N-2$*, Zenodo (27 November 2026), doi:10.5281/zenodo.24583539.
- [Green 2026e] E. Green, *An inverse-core theorem for border crossing decompositions of the 5×5 swap tensor (Paper 7, version 1.2), with companion technical record*, Zenodo (4 December 2026), doi:10.5281/zenodo.24847772.
- [Green 2026f] E. Green, *Algebraic Barriers to Border Crossing Rank: Structural Obstructions and the Dimension-Five Conjecture*, Zenodo (1 December 2026), doi:10.5281/zenodo.24733069.
- [Green 2026g] E. Green, *Rate-uniform obstructions for mixed-flattening border decompositions, with applications to Naslund's crossing problem*, Zenodo (8 December 2026), doi:10.5281/zenodo.24988778.
- [Naslund 2020] E. Naslund, *The partition rank of a tensor and k-right corners in $\mathbb F_q^n$*, J. Combin. Theory Ser. A 174 (2020), 105190; arXiv:1701.04475.
- [OpenAI Nov 2026] OpenAI, *Euclidean geometry in the asymptotic spectrum of tensors*, OpenAI Math Release preprint (24 November 2026), github.com/openai/math, commit `25d68c071b4859f800ddbe07a3d51f37830104d2`.
- [OpenAI Dec 2026] OpenAI, *The Tate conjecture for divisors in positive characteristic*, OpenAI Math Release preprint (19 December 2026), github.com/openai/math, commit `25d68c071b4859f800ddbe07a3d51f37830104d2`.
- [Peng 2026] X. Peng, *Restricted partition rank of products of diagonal tensors*, Hexagon preprint hexagon:2611.01470v1 (30 November 2026), https://hexagonmath.org/2611.01470v1.
- [Rossman–Zhu 2025] B. Rossman and D. Zhu, *Multiquadratic sum-of-squares lower bounds imply $\mathrm{VNC}^1\ne\mathrm{VNP}$*, 17th Innovations in Theoretical Computer Science Conference (ITCS 2026), LIPIcs 362 (2026), 113:1–113:22; arXiv:2512.01227v1.
