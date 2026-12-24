---
title: 'The chromatic number of $\mathbb{R}^{28}$ is at most $529\cdot 7^{12}$'
author: "Aditya Reddy Pullagurla (decomposition.ai)"
date: "24 December 2026 · doi: 10.5281/zenodo.25601811 · Preprint, not peer reviewed"
fontsize: 11pt
geometry: margin=1in
colorlinks: true
linkcolor: black
urlcolor: blue
header-includes:
 - \usepackage{microtype}
 - \usepackage{tikz}
 - \setlength{\emergencystretch}{2em}
 - \AtBeginDocument{\renewcommand{\setminus}{\mathbin{\backslash}}}
 - \newcommand{\R}{\mathbb R}
 - \newcommand{\Z}{\mathbb Z}
 - \newcommand{\F}{\mathbb F}
 - \newcommand{\dist}{\operatorname{dist}}
 - \newcommand{\diam}{\operatorname{diam}}
---

## Abstract

We prove $\chi(\R^{28})\le 529\cdot 7^{12}=7{,}322{,}040{,}929{,}329$, where $\chi(\R^n)$ is the least number of colours of $\R^n$ with no two points at distance $1$ of the same colour. The strongest bound we found is $560\cdot 7^{12}$, from an unreviewed preprint of Cibanal (Zenodo, 29 November 2026), and the strongest refereed bound is $3^{28}$ (Arman, Bondarenko, Prymak and Radchenko). The colouring is Cibanal's staggered product: the Leech lattice modulo a norm-$7$ similarity, shifted by deep holes according to the parity of the cell of a four-dimensional base lattice. Our change is the base: the Hurwitz quaternions $L$ modulo the sublattice $qL$ with $q=1+2i+3j+3k$, of norm $23$ and index $23^2=529$, in place of Cibanal's sublattice of index $560$ of $A_4^*$. A projection argument shows that every vector of $qL\setminus 2qL$ has squared distance at least $13$ from the doubled Voronoi cell of $L$. That is enough for the criterion, and, with the Leech data of Lemma 3 and the outer body $P$ of Lemma 4, $|q|^2=23$ is the least norm for which a sublattice of this form works. All steps are proved here, including Cibanal's criterion and the two Leech lemmas we use, so the result does not depend on the unreviewed preprint. Two independently written programs in exact arithmetic recheck the finite facts: the Golay code, the Leech similarity, the deep-hole shifts, the Hurwitz gaps and the inequalities. Preprint, not peer reviewed.

## 1. Introduction and prior work

The chromatic number $\chi(\R^n)$ of Euclidean space is the least number of colours needed to colour $\R^n$ so that no two points at distance exactly $1$ receive the same colour. In dimensions $25\le n\le 38$, Arman, Bondarenko, Prymak and Radchenko proved $\chi(\R^n)\le 3^n$ [ABPR, Theorem 2]. Lattice colourings give better bounds near dimension $24$. Colour the Voronoi cells of a lattice by the cosets of a sublattice, and make the colour classes far apart compared with the cell diameter. Ivanov and Glushkova [IG] gave the exact width $\sqrt{7/6}$ of the Eisenstein colourings of the Leech lattice with $7^{12}$ colours (Corollary 4.5 there) and a product rule for orthogonal sums (Proposition 4.6 there). From these they obtained $\chi(\R^{26})\le 19\cdot 7^{12}$ (Theorem 4.7 there). In that rule the Leech block uses $6/7$ of the budget, so a base block must have squared width above $7$. An earlier record of the author [P1] used the same rule to show $\chi(\R^{29})\le 3125\cdot 7^{12}$; in dimension $28$ the product blocks used there give only $567\cdot 7^{12}$.

Cibanal [Cib] relaxed the budget by staggering. The Leech fibre over a base cell is shifted by a deep hole that depends on the parity of the base cell's coordinates. When the parity changes, the Leech block itself contributes a positive distance, so the base needs squared width above about $6.375$ only for odd vectors [Cib, Section 1]. With base sublattices of $A_2$, $A_3^*$, $A_4^*$, $A_5^*$ and a scaled $E_6^*$, he obtained $\chi(\R^n)\le K_n\cdot 7^{12}$ with $K_n=16,88,560,4220,11907$ for $n=26,\dots,30$ [Cib, Theorem 1.1]. His preprint is not peer reviewed.

This note keeps Cibanal's Leech fibre and replaces the four-dimensional base. We use the Hurwitz order $L=\Z^4\cup(\Z+\tfrac12)^4$ and its sublattice $qL$ with $q=1+2i+3j+3k$, of index $529$. Theorem 1 follows. The construction follows [Cib]. We prove his criterion (Lemma 2) and the two Leech lemmas we need (Lemma 3, after [Cib, Lemmas 3.1 and 3.2]) in full, so that the bound depends only on the classical facts named in Section 5. Figure 1 shows how little room the criterion leaves and why index $484$ ($|q|^2=22$) fails with these data (the Leech data of Lemma 3 and the outer body $P$ of Lemma 4). Table 1 lists the bounds in dimensions $26$ to $30$.

**Search statement.** On 24 December 2026 we searched arXiv (API listings of recent papers on the chromatic number of Euclidean space), OpenAlex with Crossref and Semantic Scholar fallbacks (including works citing [Cib] and [IG] and later works of their first authors), a theorem-statement index, zbMATH Open, Zenodo, the Hexagon preprint catalogue, GitHub (repositories, code, issues and pull requests, including the public issue tracker where Cibanal reported his bounds and the repository of Ryan Ding), and the web. The only bounds in dimension $28$ we found are $3^{28}$ [ABPR] and $560\cdot 7^{12}$ [Cib]. The archive contains the dated log. This is not a claim of priority.

\begin{figure}[ht]
\centering
% BEGIN fig1.tex (generated by figures/make_fig1.py; build_pkg.sh checks equality)
\begin{tikzpicture}[scale=0.9]
\draw[->] (0,0) -- (10.300,0) node[right] {$x$};
\draw[->] (0,0) -- (0,6.300) node[above] {$y$};
\draw (0.000,0) -- (0.000,-0.1) node[below] {\scriptsize 0.1066};
\draw (2.857,0) -- (2.857,-0.1) node[below] {\scriptsize 0.1070};
\draw (5.714,0) -- (5.714,-0.1) node[below] {\scriptsize 0.1074};
\draw (8.571,0) -- (8.571,-0.1) node[below] {\scriptsize 0.1078};
\draw (0,0.429) -- (-0.1,0.429) node[left] {\scriptsize 0.0700};
\draw (0,2.143) -- (-0.1,2.143) node[left] {\scriptsize 0.0720};
\draw (0,3.857) -- (-0.1,3.857) node[left] {\scriptsize 0.0740};
\draw (0,5.571) -- (-0.1,5.571) node[left] {\scriptsize 0.0760};
\fill[gray!35] (3.878,0.471) -- (3.878,1.653) -- (6.380,0.452) -- cycle;
\draw[thick] (0.000,3.514) -- (7.321,0.000) node[pos=0.08,right] {\scriptsize $8x+2y=1$};
\draw[thick] (3.878,0) -- (3.878,6.000) node[pos=0.72,left] {\scriptsize $x=3/28$};
\draw[thick] (0.000,0.501) -- (10.000,0.424) node[pos=0.97,above] {\scriptsize $\Delta x+13y=1$};
\draw[dashed] (0.000,5.507) -- (10.000,5.424) node[pos=0.8,above] {\scriptsize $\Delta x+12y=1$ (index 484)};
\fill (4.286,1.371) circle (2pt);
\draw[->] (5.586,2.371) -- (4.406,1.451);
\node[right] at (5.586,2.371) {\scriptsize $(67/625,\ 711/10000)$};
\end{tikzpicture}
% END fig1.tex
\caption{The four inequalities (1)--(4) of Lemma 2 for this construction, in the plane of the scales $(x,y)$ (exact lines; $\Delta=22-8\sqrt7$, the Leech gap for a change of parity). Inequality (4), $49y>1$, holds everywhere in the window. The shaded triangle is the feasible region: right of $x=3/28$, below $8x+2y=1$ and above $\Delta x+13y=1$. The dot is the point used in the proof. The dashed line is the odd-gap condition for the best sublattice $q'L$ with $|q'|^2=22$ (index $484$), $\Delta x+12y>1$; it lies above $8x+2y=1$ on the whole window, so that index fails with the Leech data of Lemma 3 and the outer body $P$ of Lemma 4. Generated by \texttt{paper/figures/make\_fig1.py}.}
\end{figure}

| $n$ | refereed bound | best bound we found before this note (preprints) | this note |
|---|---|---|---|
| 26 | $3^{26}$ [ABPR] | $16\cdot 7^{12}$ [Cib] ($19\cdot 7^{12}$ in [IG, Thm 4.7]) | — |
| 27 | $3^{27}$ [ABPR] | $88\cdot 7^{12}$ [Cib] | — |
| 28 | $3^{28}=22{,}876{,}792{,}454{,}961$ [ABPR] | $560\cdot 7^{12}=7{,}751{,}120{,}832{,}560$ [Cib] | $529\cdot 7^{12}=7{,}322{,}040{,}929{,}329$ |
| 29 | $3^{29}$ [ABPR] | $3125\cdot 7^{12}$ [P1] ($4220\cdot7^{12}$ in [Cib]) | — |
| 30 | $3^{30}$ [ABPR] | $11907\cdot 7^{12}$ [Cib] | — |

: Upper bounds on $\chi(\R^n)$ for $26\le n\le 30$. [IG] is an arXiv preprint (September 2026); [Cib] and [P1] are Zenodo preprints (November and December 2026). None of them has been peer reviewed. Only $n=28$ is treated here.

## 2. Results

**Theorem 1.** $\chi(\R^{28})\le 529\cdot 7^{12}=7{,}322{,}040{,}929{,}329$. More precisely, for every $\ell$ with $\ell^2<15008/14997$ there is a colouring of $\R^{28}$ with $529\cdot 7^{12}$ colours and no two points of the same colour at distance in $[1,\ell]$.

**Lemma 2** (staggered product criterion; Cibanal [Cib, Theorem 2.1 and Remark 2.2]). Let $\Lambda_1\subset\R^{n_1}$ and $\Lambda_2\subset\R^{n_2}$ be lattices with Voronoi cells $V_1,V_2$ and full-rank sublattices $M_1\subseteq\Lambda_1$, $M_2=\Z g_1\oplus\dots\oplus\Z g_{n_2}\subseteq\Lambda_2$ of indices $K_1,K_2$. Let $h_1,\dots,h_{n_2}\in\R^{n_1}$ with $2h_k\in M_1$, and let $P_2\supseteq V_2$ be a centrally symmetric convex body. Write $\dist(w,2V)=\min_{y\in 2V}|w-y|$, where $2V=V-V$. Suppose that

(a) $\dist(w,2V_1)\ge D_1$ for $w\in M_1\setminus\{0\}$;

(b) $\dist\big(\sum_k c_kh_k+w,\,2V_1\big)\ge\Delta_1$ for $c\in\{0,1\}^{n_2}\setminus\{0\}$ and $w\in M_1$;

(c) $\dist(w,2P_2)\ge D_{\rm odd}$ for $w\in M_2\setminus 2M_2$;

(d) $\dist(w,2P_2)\ge D_{\rm even}$ for $w\in 2M_2\setminus\{0\}$;

and that $x,y>0$ satisfy
$$(1)\ \diam(V_1)^2x+\diam(P_2)^2y<1,\quad (2)\ D_1^2x>1,\quad (3)\ \Delta_1^2x+D_{\rm odd}^2y>1,\quad (4)\ D_{\rm even}^2y>1.$$
Then $\R^{n_1+n_2}$ has a colouring with $K_1K_2$ colours in which the squared distance of two points of the same colour is at most $c_1$ or at least $\min(c_2,c_3,c_4)$, where $c_1,\dots,c_4$ are the left sides of (1)--(4). In particular $\chi(\R^{n_1+n_2})\le K_1K_2$.

**Lemma 3** (Leech block; after [Cib, Lemmas 3.1 and 3.2]). Let $\Lambda$ be the Leech lattice in the coordinates of Section 3.2 (minimum norm $4$, determinant $1$), $V$ its Voronoi cell, $W=I_6\otimes\frac12H_4$ and $M=3I+W$. Then:

(a) $W\Lambda=\Lambda$, $M^{\mathsf T}M=7I$, $[\Lambda:M\Lambda]=7^{12}$, and $\dist(w,2V)^2\ge 28/3$ for $w\in M\Lambda\setminus\{0\}$;

(b) $\diam(V)^2=8$;

(c) for the four vectors $h_k=\frac12Mv_k$ of Section 3.2, $2h_k\in M\Lambda$ and $\dist\big(\sum_kc_kh_k+w,\,2V\big)^2\ge 22-8\sqrt7>8339/10000$ for all $c\in\{0,1\}^4\setminus\{0\}$ and $w\in M\Lambda$.

**Lemma 4** (Hurwitz block). Let $L=\Z^4\cup(\Z+\frac12)^4\subset\R^4=\mathbb H$ be the Hurwitz order, $V_L$ its Voronoi cell, $q=1+2i+3j+3k$ and $M_2=qL$. Then $[L:qL]=529$, $2V_L\subseteq P:=\{y:|y_i|\le1,\ \sum_i|y_i|\le2\}$, $\diam(V_L)^2\le2$, and
$$\dist(w,P)^2\ge 13\ \ (w\in qL\setminus 2qL),\qquad \dist(w,P)^2>49\ \ (w\in 2qL\setminus\{0\}).$$
In Lemma 2 we take $P_2=\frac12P$, which contains $V_L$ and has $2P_2=P$ and $\diam(P_2)^2=2$.

**Computational result 5** (smaller ideals). For every Hurwitz integer $q'$ with $|q'|^2\le 22$, $\dist(q',P)^2\le 37/3$, while the criterion of Lemma 2 with the Leech data of Lemma 3 needs $D_{\rm odd}^2>12\sqrt7-19\approx12.749$. Hence no sublattice $q'L$ of index below $529$ satisfies the hypotheses of Lemma 2 with these data and $P$; the value $13$ at $|q|^2=23$ is the first that does.

Computational result 5 concerns only this family of base sublattices and this Leech data; it says nothing about other bases, other shifts or other constructions.

## 3. Proofs

The proof of Theorem 1 combines Lemma 2 with Lemmas 3 and 4 and the choice $x=67/625$, $y=711/10000$:

| step | statement | input |
|---|---|---|
| Lemma 2 | staggered colouring, four cases | convexity and central symmetry of Voronoi cells |
| Lemma 3(a) | $D_1^2=28/3$ | Cauchy–Schwarz; $W\Lambda=\Lambda$ (checked); minimum norm $4$ |
| Lemma 3(b) | $\diam(V_1)^2=8$ | covering radius $\sqrt2$ [CPS] |
| Lemma 3(c) | $\Delta_1^2\ge 22-8\sqrt7$ | parity argument; 15 coset weights (checked) |
| Lemma 4 | $D_{\rm odd}^2\ge13$, $D_{\rm even}^2>49$, $\diam^2\le2$, index $529$ | projection on $g=(1,2,2,2)$; quaternion units |
| Theorem 1 | $(1)$–$(4)$ hold | exact rational arithmetic |

### 3.1 Proof of Lemma 2

The argument is Cibanal's [Cib, proof of Theorem 2.1 and Remark 2.2, which allows an outer body $P_2\supseteq V_2$]; we repeat it and add the margin statement. Put $s_1=\sqrt x$, $s_2=\sqrt y$. Fix half-open fundamental domains $V_i^\circ\subseteq V_i$, so that $\R^{n_i}=\bigsqcup_{\ell\in\Lambda_i}(\ell+V_i^\circ)$. Fix coset representatives $\mathcal R$ of $\Lambda_2/M_2$; every $\ell_2\in\Lambda_2$ is uniquely $\ell_2=r(\ell_2)+\sum_km_k(\ell_2)g_k$ with $r(\ell_2)\in\mathcal R$ and $m(\ell_2)\in\Z^{n_2}$. For $m\in\Z^{n_2}$ put $h(m)=\sum_km_kh_k$. A point $p=(p_1,p_2)$ gets its colour as follows. Let $\ell_2$ be the lattice point with $p_2\in s_2(\ell_2+V_2^\circ)$, and $\ell_1$ the one with $p_1\in s_1(h(m(\ell_2))+\ell_1+V_1^\circ)$. The colour is $(\ell_1+M_1,\ r(\ell_2))$, so there are $K_1K_2$ colours.

Let $p,p'$ have the same colour, with data $(\ell_1,\ell_2,m)$ and $(\ell_1',\ell_2',m')$ and residues $x_i,y_i\in V_i^\circ$. Then $r(\ell_2)=r(\ell_2')$ and $w_1:=\ell_1'-\ell_1\in M_1$. With $\delta=m'-m$ and $w_2=\sum_k\delta_kg_k\in M_2$,
$$|p'-p|^2=x\,|h(\delta)+w_1+(y_1-x_1)|^2+y\,|w_2+(y_2-x_2)|^2 .$$
Since $V_i$ is convex and centrally symmetric, $x_i-y_i\in V_i-V_i=2V_i$, and $2V_2\subseteq 2P_2$. If $\delta=0$ and $w_1=0$, then $|p'-p|^2\le x\diam(V_1)^2+y\diam(V_2)^2\le c_1$. If $\delta=0$ and $w_1\ne0$, then $|p'-p|^2\ge xD_1^2=c_2$ by (a). If $\delta\notin 2\Z^{n_2}$, write $\delta=c+2t$ with $c\in\{0,1\}^{n_2}\setminus\{0\}$. Then $h(2t)=\sum_kt_k(2h_k)\in M_1$, so $h(\delta)+w_1=\sum_kc_kh_k+w_1'$ with $w_1'\in M_1$, while $w_2\in M_2\setminus 2M_2$ because the $g_k$ are a basis. By (b) and (c), $|p'-p|^2\ge c_3$. If $\delta\in2\Z^{n_2}\setminus\{0\}$, then $w_2\in2M_2\setminus\{0\}$ and $|p'-p|^2\ge c_4$ by (d). Every pair of points of the same colour thus has squared distance at most $c_1<1$ or at least $\min(c_2,c_3,c_4)>1$. $\square$

### 3.2 The Leech block: proof of Lemma 3

*Coordinates.* We use the coordinates of [Cib, Section 3]. Let $\F_4=\{0,1,\omega,\omega^2\}$ with $\omega^2=1+\omega$. The hexacode $\mathcal H\subset\F_4^6$ is spanned by $(1,0,0,1,\omega,\omega)$, $(0,1,0,\omega,1,\omega)$ and $(0,0,1,\omega,\omega,1)$. Arrange $24$ bits as six columns of four, with coordinate $4j+r$ in column $j$ and row $r$. Give each column $(a_0,a_1,a_2,a_3)$ the score $a_1+a_2\omega+a_3\omega^2$. The code $\mathcal G\subset\F_2^{24}$ consists of the arrays whose six columns and top row all have the same parity and whose six scores form a hexacode word. It has $4096$ words, weight distribution $\{0{:}1,8{:}759,12{:}2576,16{:}759,24{:}1\}$ and is self-dual (checked), so it is a binary Golay code. The lattice $\widetilde\Lambda\subset\Z^{24}$ consists of the $v$ with (L1) all $v_i\equiv m \pmod 2$ for some $m\in\{0,1\}$; (L2) $((v_i-m)/2 \bmod 2)_i\in\mathcal G$; (L3) $\sum_iv_i\equiv4m\pmod 8$. Then $\Lambda=\widetilde\Lambda/\sqrt8$ is the Leech lattice in the standard construction from the Golay code [CS]. The even vectors of $\widetilde\Lambda$ form $S_0=\{2a: a\bmod 2\in\mathcal G,\ \sum_ia_i\equiv0\pmod4\}$, of index $2^{24}\cdot2^{12}\cdot2=2^{37}$ in $\Z^{24}$ (passing to $2\Z^{24}$, then to $a\bmod2\in\mathcal G$, of codimension $12$, then to the sum condition, of index $2$ because words of $\mathcal G$ have even weight). If $v,v'$ are odd vectors satisfying (L1)–(L3), then $v-v'\in S_0$, and conversely $v'+S_0$ consists of odd vectors satisfying (L1)–(L3). So $\widetilde\Lambda=S_0\sqcup(v_0+S_0)$ with $v_0=(-3,1,\dots,1)$ is a lattice with $[\Z^{24}:\widetilde\Lambda]=2^{36}=8^{12}$. The programs check that $37$ explicit vectors of $\widetilde\Lambda$ span a lattice of covolume $8^{12}$, so they span $\widetilde\Lambda$, and that the scaled Gram matrix is even, so $\Lambda$ is even unimodular.

*Minimum norm.* Let $0\ne v\in\widetilde\Lambda$. If $m=0$ and some $v_i\equiv2\pmod4$, the set of such $i$ is a nonzero word of $\mathcal G$, of weight at least $8$, so $|v|^2\ge32$. If $m=0$ and all $v_i\equiv0\pmod4$, then (L3) excludes a single entry $\pm4$, so $|v|^2\ge32$. If $m=1$ and all $v_i=\pm1$, the set where $v_i=-1$ is a word of weight $w\in\{0,8,12,16,24\}$ and $\sum_iv_i=24-2w\equiv0\pmod8$, against (L3). So some $|v_i|\ge3$ and $|v|^2\ge23+9=32$. Hence $|v|^2\ge32$ and $\Lambda$ has minimum norm $4$.

*(a)* Let $H_4$ be the $4\times4$ matrix with rows $(-1,-1,-1,-1)$, $(1,-1,-1,1)$, $(1,1,-1,-1)$ and $(1,-1,1,-1)$. Put $W=I_6\otimes\frac12H_4$ (one block per column) and $M=3I+W$. Direct multiplication gives $W^{\mathsf T}W=I$, $W^2+W+I=0$, $M^{\mathsf T}M=7I$, $\det W=1$ and $\det M=49^6=7^{12}$. The programs check that $W$ maps the $37$ generators into $\widetilde\Lambda$. Since $W$ is orthogonal, $W\Lambda=\Lambda$, so $M\Lambda\subseteq\Lambda$ with index $7^{12}$. Let $w=Mv$ with $0\ne v\in\Lambda$, and put $u=(5I+W)v=4v+(I+W)v$. Here $(I+W)v=-W^2v\in\Lambda$ has norm $|v|^2$, and $v\cdot Wv=-\frac12|v|^2$. For $y\in2V$, the Voronoi inequalities $\lambda\cdot y\le|\lambda|^2$ ($\lambda\in\Lambda$) applied to $v$ and $(I+W)v$ give $u\cdot y\le4|v|^2+|v|^2=5|v|^2$. Also $u\cdot w=(15+1-4)|v|^2=12|v|^2$ and $|u|^2=(25+1-5)|v|^2=21|v|^2$. Hence $u\cdot(w-y)\ge7|v|^2$ and, by Cauchy–Schwarz, $|w-y|^2\ge49|v|^4/(21|v|^2)=\frac73|v|^2\ge\frac{28}3$.

*(b)* The covering radius of the Leech lattice is $\sqrt2$ [CPS], so $V$ lies in the ball of radius $\sqrt2$ and $\diam(V)\le2\sqrt2$. Equality holds because $V$ contains a deep hole $z$ and its image $-z$, at distance $2\sqrt2$. Only the upper bound is used.

*(c)* Let $u_1,\dots,u_4\in\{0,1\}^{24}$ have supports $\{0,10,17,18\}$, $\{0,6,7,16\}$, $\{0,10,11,21\}$ and $\{0,11,13,22\}$, the first four of the six in [Cib, Lemma 3.2]. Then $4u_k\in\widetilde\Lambda$ by (L1)–(L3). Put $v_k=4u_k/\sqrt8\in\Lambda$ and $h_k=\frac12Mv_k$, so $2h_k=Mv_k\in M\Lambda$. For $c\ne0$, let $u_c\in\F_2^{24}$ be the sum of the $u_k$ with $c_k=1$. The programs check that each of the $15$ words $u_c$ has even weight and that $\min_{g\in\mathcal G}\mathrm{wt}(u_c+g)=4$. Let $w=Mz$ with $z\in\Lambda$, and write $\tilde z=\sqrt8z\in\widetilde\Lambda$. Then $\sum_kc_kh_k+w=M\big(\tfrac12\sum_kc_kv_k+z\big)$ and $2\sqrt8\big(\tfrac12\sum_kc_kv_k+z\big)=4u_c+8e+2\tilde z$ for an integer vector $e$. If $\tilde z$ has even coordinates ($m=0$), then $2\tilde z\equiv4g\pmod8$ with $g\in\mathcal G$ by (L2). So the vector is $\equiv4(u_c+g)\pmod8$ and has at least four coordinates of absolute value at least $4$, hence norm at least $64$. If $\tilde z$ has odd coordinates, all coordinates of the vector are $\equiv2\pmod4$, hence its norm is at least $96$. Dividing by $32$ gives $|\tfrac12\sum c_kv_k+z|^2\ge2$, so $|\sum c_kh_k+w|\ge\sqrt{14}$. Since $2V$ lies in the ball of radius $\diam(V)=\sqrt8$, $\dist(\sum c_kh_k+w,\,2V)\ge\sqrt{14}-\sqrt8$, and $(\sqrt{14}-\sqrt8)^2=22-8\sqrt7$. Finally $22-8339/10000>0$ and $(211661/10000)^2>448$, so $22-8\sqrt7>8339/10000$. $\square$

### 3.3 The Hurwitz block: proof of Lemma 4

$L$ is the ring of Hurwitz quaternions, with the Hamilton product in the coordinates $(1,i,j,k)$. Every nonzero element has integer norm at least $1$; the $24$ elements of norm $1$ (the units) are $\pm1,\pm i,\pm j,\pm k$ and $\frac12(\pm1\pm i\pm j\pm k)$. Since $L$ is a ring, $qL\subseteq L$. Left multiplication by $q$ is the linear map $\sqrt{23}$ times an orthogonal map, with determinant $|q|^4=529$, so $[L:qL]=529$. The basis $q\cdot b$ for a basis $b$ of $L$ gives $M_2$ the form required in Lemma 2.

*Outer body.* For $y\in2V_L$ and $\lambda\in L$ we have $\lambda\cdot y\le|\lambda|^2$. Taking $\lambda=\pm e_i$ gives $|y_i|\le1$, and $\lambda=\frac12(\pm1,\pm1,\pm1,\pm1)$ gives $\sum_i\pm y_i\le2$. So $2V_L\subseteq P$. The body $P$ is the $24$-cell with vertices the $24$ permutations of $(\pm1,\pm1,0,0)$ (checked by exact vertex enumeration). Hence $\diam(V_L)^2=\max_{y\in 2V_L}|y|^2\le\max_P|y|^2=2$. With $P_2=\frac12P$ in Lemma 2, $2P_2=P$ and $\diam(P_2)^2=2$.

*Odd vectors.* Let $w=qu$ with $u\in L\setminus2L$. If $u$ is a unit, right multiplication $R_u$ is an orthogonal map with $R_u(L)=L$, so it permutes the facets of $P$ (they come from the units of $L$) and $R_u(P)=P$. Put $g=(1,2,2,2)$, with $|g|^2=13$, $g\cdot q=17$ and $\max_{y\in P}g\cdot y=4$. Then $f=gu$ satisfies $f\cdot w=g\cdot q=17$, $|f|^2=13$ and $\max_Pf\cdot y=4$, so $\dist(w,P)\ge(17-4)/\sqrt{13}=\sqrt{13}$. If $u$ is not a unit, then $|u|^2\ge2$ and $|w|^2=23|u|^2\ge46$. Since $P$ lies in the ball of radius $\sqrt2$, $\dist(w,P)\ge\sqrt{46}-\sqrt2$, and $(\sqrt{46}-\sqrt2)^2=48-4\sqrt{23}>13$ because $35^2>16\cdot23$.

*Even vectors.* For $0\ne w\in2qL$, $|w|^2\ge4\cdot23$, so $\dist(w,P)\ge\sqrt{92}-\sqrt2$, and $(\sqrt{92}-\sqrt2)^2=94-4\sqrt{46}>49$ because $45^2>16\cdot46$. $\square$

The second program computes the exact distances, without the projection bound. They are $\dist(qu,P)^2=13$ for all $24$ units $u$, at least $30$ for the $24$ elements of norm $2$, and $70$ for $2u$.

### 3.4 Proof of Theorem 1

Apply Lemma 2 with $\Lambda_1=\Lambda$, $M_1=M\Lambda$, $K_1=7^{12}$, the shifts of Lemma 3(c), and $\Lambda_2=L$, $M_2=qL$, $K_2=529$, $P_2=\frac12P$. By Lemmas 3 and 4 the hypotheses hold with $\diam(V_1)^2=8$, $D_1^2=28/3$, $\Delta_1^2=8339/10000$, $\diam(P_2)^2=2$, $D_{\rm odd}^2=13$ and $D_{\rm even}^2=49$. With $x=67/625$ and $y=711/10000$:
$$c_1=8x+2y=\tfrac{4999}{5000}<1,\quad c_2=\tfrac{28}3x=\tfrac{1876}{1875},\quad c_3=\tfrac{8339}{10000}x+13y=\tfrac{1583897}{1562500},\quad c_4=49y=\tfrac{34839}{10000}.$$
Since $c_2<c_3<c_4$, same-coloured points have squared distance at most $c_1$ or at least $c_2$. Scale the colouring by $t>0$. Same-coloured points then have squared distance at most $t^2c_1$ or at least $t^2c_2$. Given $\ell^2<c_2/c_1=15008/14997$, choose $t^2$ with $\ell^2/c_2<t^2<1/c_1$. No two points of the same colour then lie at distance in $[1,\ell]$. $\square$

The value $15008/14997$ comes from the chosen $x,y$; it is valid but not optimal, and other admissible scales give a slightly larger $\ell$.

**Proof of Computational result 5.** The program \texttt{verify/screen\_norms.py} computes, for each norm $N\le23$ and each Hurwitz integer of norm $N$ up to signs and order of coordinates, the exact squared distance to $P$. It computes the nearest point of the affine hull of every face of $P$ in rational arithmetic and keeps the points that lie in $P$. Signed permutations of coordinates preserve $L$, the norm and $P$, so this covers every $q'$. Since $q'\in q'L\setminus 2q'L$, any constant in hypothesis (c) satisfies $D_{\rm odd}\le\dist(q',P)$. The maximum is $37/3$ for $N\le22$, attained at $N=21$, and $13$ at $N=23$. Feasibility of (1)–(4) for some $x,y$ is equivalent to $D_{\rm odd}^2>14-\frac32\Delta_1^2$ together with $D_{\rm even}^2>14$. Indeed, the supremum of the left side of (3) under (1) and (2) is approached as $x\downarrow3/28$ and $y\uparrow(1-8x)/2$, since that left side decreases in $x$ along the line of (1). With $\Delta_1^2=22-8\sqrt7$, the value Lemma 3 provides, the threshold is $12\sqrt7-19$, and $(37/3+19)^2<1008<(13+19)^2$. $\square$

## 4. Verification

The archive's \texttt{verify/} folder contains three programs (Python 3 standard library, integers and \texttt{fractions.Fraction} only, no floating point). Each prints its verdicts only after assertions and refuses to run under \texttt{python -O}.

- \texttt{check.py} (about 1 s) works from the definitions above. It builds the hexacode and the Golay code by enumeration and checks their weight distributions and self-duality. It checks that the $37$ generators satisfy (L1)–(L3) and span covolume $8^{12}$ (integer row reduction), and that the scaled Gram matrix is even. It checks the matrix identities for $W$ and $M$, that $W$ maps the generators into $\widetilde\Lambda$, and the $15\times4096$ coset distances of Lemma 3(c). For the Hurwitz block it checks the index $529$, the vertices of $P$, the projection bound for all $24$ units and the closing inequalities, then the values $c_1,\dots,c_4$ and the colour count. Last line: `chi(R^28) <= 529 * 7^12 = 7322040929329 (all finite checks passed)`.
- \texttt{stress.py} (about 175 s) is written separately and shares no code with \texttt{check.py}. It obtains the Golay code as the null space of the linear conditions, finds coset minimum weights by syndromes, and tests Leech membership in the mod-$4$ form of the definition. It checks $W$ on a different generating family ($1312$ vectors, spanning covolume $8^{12}$ by a different reduction routine), the identities for $M$ on $500$ lattice vectors, and the exact distances of the Hurwitz block. Twelve mutations must be rejected: perturbed scales; a smaller odd gap; zero Leech gap; the ideal of $q'=1+2i+3j+2k$; a support set with a weight-$2$ combination; a bound above $22-8\sqrt7$; a sign change in $H_4$; and three edited copies of \texttt{check.py}. It also checks that \texttt{check.py} refuses \texttt{-O}. Last line: `stress: independent recomputation agrees and all false inputs rejected`.
- \texttt{screen\_norms.py} (about 100 s) checks Computational result 5. Last line: `smallest index of a Hurwitz similarity sublattice satisfying the criterion: 529 (|q|^2 = 23, dist^2 = 13); |q|^2 <= 22 gives dist^2 <= 37/3 (maximum at |q|^2 = 21)`.

The programs do not check the covering radius of the Leech lattice [CPS], the fact that the construction gives the Leech lattice [CS], or the arguments of Section 3 beyond their finite inputs. The times are for one core of an Apple-silicon laptop.

## 5. Scope and limits

- The bound rests on the written proofs of Section 3 and on two classical facts: the construction of the Leech lattice from the Golay code [CS] and its covering radius $\sqrt2$ [CPS]. The finite inputs are checked by two programs.
- The construction and the criterion are Cibanal's [Cib]. The new ingredient is the base sublattice $qL$ and its gap estimate. We have not checked the other dimensions of [Cib]. Our proofs of the parts we use do not rely on his programs, which we did not run.
- Computational result 5 covers only sublattices of the form $q'L$, with the Leech data of Lemma 3 and the outer body $P$. Better shifts, other base lattices or other constructions may give smaller bounds. We make no claim of optimality.
- The proofs have had no external peer review.

## 6. AI disclosure

Text and code were produced with substantial help from AI systems; the author directed the work.

## References

[ABPR] A. Arman, A. Bondarenko, A. Prymak, D. Radchenko, Upper bounds on chromatic number of $\mathbb E^n$ in low dimensions, Electron. J. Combin. 31(2) (2024), P2.35; doi:10.37236/11794; arXiv:2112.13438v2 (Theorem 2 read in v2).

[Cib] J. E. Cibanal, New upper bounds for the chromatic numbers of $\R^{26}$, $\R^{27}$, $\R^{28}$, $\R^{29}$, and $\R^{30}$ via deep-hole staggered Leech lattice fibrations, Zenodo preprint (29 November 2026), doi:10.5281/zenodo.24661958 (not peer reviewed; Theorem 1.1, Theorem 2.1, Lemmas 3.1 and 3.2 read in the LaTeX source of the record).

[CPS] J. H. Conway, R. A. Parker, N. J. A. Sloane, The covering radius of the Leech lattice, Proc. R. Soc. Lond. A 380 (1982), 261–290; doi:10.1098/rspa.1982.0042.

[CS] J. H. Conway, N. J. A. Sloane, Sphere Packings, Lattices and Groups, 3rd ed., Springer, 1999; doi:10.1007/978-1-4757-6568-7.

[IG] L. L. Ivanov, N. V. Glushkova, New upper bounds for the chromatic numbers of Euclidean spaces, arXiv:2609.20436v1 (2026) (Corollary 4.5, Proposition 4.6 and Theorem 4.7 read in v1).

[P1] A. R. Pullagurla, Sublattice colourings of the Leech and $E_8$ Voronoi cells avoiding one distance need $7^{12}$ and $7^4$ colours, and $\chi(\R^{29})\le3125\cdot7^{12}$, Zenodo preprint (2026), doi:10.5281/zenodo.24864359.
