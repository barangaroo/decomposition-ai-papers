---
title: "The Rankin constant $\\gamma_{6,3}$ equals $4/\\sqrt{3}$, with $E_6$ and $E_6^*$ the only extremal lattices, conditional on Li's value of $\\gamma_{5,2}$"
title-meta: "The Rankin constant γ₆,₃ equals 4/√3, with E₆ and E₆* the only extremal lattices, conditional on Li's value of γ₅,₂"
author: "Aditya Reddy Pullagurla (decomposition.ai)"
date: "23 December 2026 · DOI: 10.5281/zenodo.25573868 · Preprint, not peer reviewed"
fontsize: 11pt
geometry: margin=1in
colorlinks: true
linkcolor: black
urlcolor: blue
header-includes:
 - \usepackage{microtype}
 - \usepackage{tikz}
 - \usetikzlibrary{patterns}
 - \usepackage{xurl}
 - \setlength{\emergencystretch}{3em}
 - \renewcommand{\setminus}{\mathbin{\backslash}}
 - \newcommand{\R}{\mathbb R}
 - \newcommand{\Z}{\mathbb Z}
 - \newcommand{\tr}{\operatorname{tr}}
 - \newcommand{\Min}{\operatorname{Min}}
 - \newcommand{\Sym}{\operatorname{Sym}}
 - \newcommand{\Aut}{\operatorname{Aut}}
---

## Abstract

For a lattice $\Lambda\subset\R^6$ let $d_3(\Lambda)$ be the smallest determinant of a $3$-dimensional sublattice, and let $\gamma_{6,3}=\sup_\Lambda d_3(\Lambda)^2/\det(\Lambda)$ be the Rankin constant. **This is a conditional result.** Assuming the value $\gamma_{5,2}=16^{1/5}$ proved in the unrefereed preprint of Zhixing Li [5, Theorem 1.6], we prove
$$\gamma_{6,3}=\frac{4}{\sqrt3},$$
and that a $6$-dimensional lattice attains this value if and only if it is similar to $E_6$ or to its dual $E_6^*$. The strongest unconditional bounds in the literature are $4/\sqrt3\le\gamma_{6,3}\le\sqrt6$ (Sawatani, Watanabe and Okuda [13, Proposition 3.2]). Corollaries, under the same hypothesis, give the Bergé–Martinet constant $\gamma'_{6,3}=4/\sqrt3$ and the constant $c_{6,3}=81/2$ of [13, Section 2]. The proof follows the perfect-cone method of Li [5, Section 2]: Rankin-type inequalities from the value of $\gamma_{5,2}$ exclude five of the seven perfect cones in dimension six, the $E_6^*$ cone gives only $E_6$, and in the $E_6$ cone two exact identities among minimal vectors of $E_6^*$ show that every densest $3$-dimensional sublattice comes from a densest sublattice of $E_6^*$. A convexity argument then bounds $\gamma_{6,3}$, and a second-variation argument gives uniqueness. The finite inputs (the seven perfect forms, the shells and minimal vectors of $E_6^*$, the identities and the numerical inequalities) are checked by two programs in exact rational arithmetic that share no code. The analytic steps are proved on paper. This preprint has not been peer reviewed.

## 1. Introduction and prior work

Let $\Lambda=B\Z^n\subset\R^n$ be a lattice with basis matrix $B\in\mathrm{GL}_n(\R)$, Gram matrix $P=B^TB$ in the cone $\mathcal P_n$ of positive definite symmetric matrices, and determinant $\det\Lambda=\sqrt{\det P}$. For $1\le k<n$ put
$$d_k(\Lambda)=\min\{\det M:\ M\subseteq\Lambda,\ \dim M=k\},\qquad \det M=\sqrt{\det(X^TX)}\ \text{for a basis } X \text{ of } M .$$
The Rankin invariant and the Rankin constant are
$$\gamma_{n,k}(\Lambda)=\frac{d_k(\Lambda)^2}{(\det\Lambda)^{2k/n}},\qquad \gamma_{n,k}=\sup_{\dim\Lambda=n}\gamma_{n,k}(\Lambda).$$
We follow the notation of Li [5, Section 1]. Sawatani, Watanabe and Okuda [13] write $\det\Lambda$ for the squared covolume; the numerical values of $\gamma_{n,k}$ agree. For $k=1$ this is the Hermite constant $\gamma_n$. For the dual lattice $\Lambda^*$ one has $d_k(\Lambda)=d_{n-k}(\Lambda^*)\det\Lambda$ [5, Remark 1.5], so $\gamma_{n,k}(\Lambda)=\gamma_{n,n-k}(\Lambda^*)$ and $\gamma_{n,k}=\gamma_{n,n-k}$. In particular $\gamma_{6,3}(\Lambda^*)=\gamma_{6,3}(\Lambda)$ for every $6$-dimensional $\Lambda$. The Bergé–Martinet invariant is $\gamma'_{n,k}(\Lambda)=\sqrt{\gamma_{n,k}(\Lambda)\gamma_{n,k}(\Lambda^*)}$ and $\gamma'_{n,k}=\sup_\Lambda\gamma'_{n,k}(\Lambda)$ [13, p. 215].

**Prior work.** Sawatani, Watanabe and Okuda [13, Corollary 3.1 and Proposition 3.1] determined $\gamma_{6,2}=3^{2/3}$, attained on $E_6$, and proved
$$\frac4{\sqrt3}\le\gamma_{6,3}\le\sqrt6\qquad(2.309401\ldots\le\gamma_{6,3}\le2.449489\ldots)$$
[13, Proposition 3.2, (3.6)], with $\gamma_{6,3}(E_6)=4/\sqrt3$ attained by a sublattice $A_3\subset E_6$. A direct proof that $d_3(E_6)=4$ is in Chew and Oggier [3, Proposition 4.5]. The table of known values in Oggier, Liu and Liu [11, Table 1] lists no value for $\gamma_{5,2}$ or $\gamma_{6,3}$. On 23 November 2026 Li [5, Theorem 1.6] posted a proof that $\gamma_{5,2}=16^{1/5}$, the value conjectured in [3, Conjecture 6.1]. Since $\gamma_{5,3}=\gamma_{5,2}$ by duality, Rankin's inequality $\gamma_{6,3}\le\gamma_{5,2}\,\gamma_6^{3/5}$ (the case $n=6$, $h=5$, $k=3$ of [13, (3.1)], applied with $\gamma_{6,5}=\gamma_6$) together with $\gamma_6=(64/3)^{1/6}$ gives, conditionally on [5],
$$\gamma_{6,3}\le 16^{1/5}\Bigl(\frac{64}{3}\Bigr)^{1/10}=\Bigl(\frac{128}{\sqrt3}\Bigr)^{1/5}\approx2.364449,$$
which still leaves a gap of $0.055047$ above $4/\sqrt3$.

Our argument follows Li's method [5, Section 2]: a short-vector bound from Rankin's inequality [5, Lemma 2.1], Voronoi's covering of $\mathcal P_n$ by perfect cones [5, Theorem 2.4], the trace bound in a perfect cone [5, Proposition 2.5] and the comparison lemma [5, Lemma 2.2]. What is specific to dimension six is the elimination of the cones (Proposition 3.4), two identities among minimal vectors of $E_6^*$ (Lemma 3.2), the classification of the densest $3$-dimensional sublattices in the $E_6$ cone (Proposition 3.6) and the uniqueness argument in the proof of Theorem 1.

**Search for prior work.** On 23 December 2026 we searched arXiv (recent listings and full-text queries for "Rankin constant", "Rankin number", "Rankin invariant", "Bergé–Martinet", the author names), OpenAlex and Semantic Scholar (works citing [3] and [13]), zbMATH Open, Zenodo, GitHub (including pull requests of google-deepmind/formal-conjectures), the Hexagon repository and the web. The OpenAlex and Semantic Scholar queries for works citing [5] were rate limited and never returned, so the citation list of [5] was not obtained; the date-sorted arXiv queries above, which cover arXiv preprints through 23 December 2026, stand in for it. The most recent related preprints we found are [3], [5], Mehra [6] on local maxima of $\gamma_{4,2}(\cdot)$, and Mehra [7] on the rank-one Bergé–Martinet constants $\gamma'_n$, which does not treat $\gamma_{6,3}$. We found no earlier proof of $\gamma_{6,3}=4/\sqrt3$ or of the uniqueness statement. This is not a claim of priority.

Table 1 places the result among the known values in dimensions at most six. Figure 1 shows the step that removes five of the seven perfect cones.

| $(n,k)$ | value or bounds | source |
|---|---|---|
| $(4,2)$ | $3/2$ | Rankin [12, Thm. 5], as cited in [5, proof of Lemma 2.1]; [11, Table 1] |
| $(5,2)=(5,3)$ | $16^{1/5}$ | Li [5, Thm. 1.6], unrefereed |
| $(6,1)=(6,5)$ | $(64/3)^{1/6}$ | Hermite constant [11, Table 1] |
| $(6,2)=(6,4)$ | $3^{2/3}$ | [13, Cor. 3.1] |
| $(6,3)$, unconditional | $4/\sqrt3\le\gamma_{6,3}\le\sqrt6$ | [13, Prop. 3.2] |
| $(6,3)$, conditional on [5] | $\gamma_{6,3}\le(128/\sqrt3)^{1/5}\approx2.364449$ | Rankin's inequality and [5] |
| $(6,3)$, conditional on [5] | $\gamma_{6,3}=4/\sqrt3$, attained only by $E_6$, $E_6^*$ | **this paper**, Theorem 1 |

: Rankin constants $\gamma_{n,k}$ in dimensions $4$ to $6$ ($\gamma_{n,k}=\gamma_{n,n-k}$, and $\gamma_{n,1}$ is the Hermite constant).

\begin{figure}[htbp]
\centering
\begin{tikzpicture}[font=\footnotesize,x=1cm,y=1cm]
\input{figures/fig1.tex}
\end{tikzpicture}
\caption{Exact values of $\gamma_6(\Lambda_0)^6=m(P_0)^6/\det P_0$ for the seven perfect forms in dimension six, drawn to scale from the values checked by \texttt{verify/check.py} and \texttt{verify/stress.py} (generated by \texttt{paper/figures/make\_fig1.py}); kissing numbers below the names. Under the hypothesis (L), a lattice $\Lambda$ with $\gamma_{6,3}(\Lambda)\ge4/\sqrt3$ in the cone of $\Lambda_0$ needs $\gamma_6(\Lambda_0)^6\ge4096/243$ (dashed line, Proposition 3.4). Only $E_6$ (hatched) and $E_6^*$ (dark, equality) remain.}
\end{figure}

## 2. Results

Throughout we write

> **(L)** $\gamma_{5,2}=16^{1/5}$.

This is Theorem 1.6 of Li [5]. Section 2.1 gives the exact statement and its status. Every statement below that uses (L) says so.

**Theorem 1 (conditional on (L)).** *Assume (L). Then*
$$\gamma_{6,3}=\frac{4}{\sqrt3}\approx2.3094010768.$$
*A $6$-dimensional lattice $\Lambda$ satisfies $\gamma_{6,3}(\Lambda)=4/\sqrt3$ if and only if $\Lambda$ is similar to $E_6$ or to $E_6^*$.*

Without (L), the lower bound $\gamma_{6,3}\ge4/\sqrt3$ and the statement that $E_6$ and $E_6^*$ attain $4/\sqrt3$ hold unconditionally (Lemma 3.1).

**Corollary 2 (conditional on (L)).** *Assume (L).*

1. *The Bergé–Martinet constant is $\gamma'_{6,3}=4/\sqrt3$, attained exactly by the lattices similar to $E_6$ or $E_6^*$.*
2. *For $S\in\mathcal P_6$ let $m_3(S)=\min\{\det(X^TSX):X\in\Z^{6\times3},\ \operatorname{rank}X=3\}$. The constant $c_{6,3}=\inf_{(S,T)\in\mathcal P_6\times\mathcal P_6}\tr(ST)^3/(m_3(S)m_3(T))$ of [13, Section 2] equals $81/2$.*

*Proof.* Since $\gamma_{6,3}(\Lambda^*)=\gamma_{6,3}(\Lambda)$, we have $\gamma'_{6,3}(\Lambda)=\gamma_{6,3}(\Lambda)$ for every $\Lambda$, and part 1 follows from Theorem 1. (The equality $\gamma'_{n,n/2}=\gamma_{n,n/2}$ for even $n$ is known; see [13, p. 213], which cites Martinet's book, Corollary 2.8.8.) By [13, Theorem 2.1],
$$\frac{1}{\gamma_{6,3}^2}\le\frac{c_{6,3}}{6^3}\le\frac{1}{(\gamma'_{6,3})^2}.$$
Both outer terms equal $3/16$, so $c_{6,3}=216\cdot3/16=81/2$. $\square$

**Computational result 3.** *The programs* `verify/check.py` *and* `verify/stress.py` *check in exact rational arithmetic: the seven perfect forms of Table 2 (determinant, minimum, kissing number, perfection, $\gamma_6^6$, pairwise non-similarity); the shells of $E_6^*$ of squared norms $4/3$, $2$ and $10/3$ ($54$, $72$ and $432$ vectors) and the $27$ pairs of minimal vectors of Lemma 3.1; the identities of Lemma 3.2 for all $36$ pairs $\pm s$ of roots and all $216$ pairs of minimal vectors with inner product $\pm1/3$; the Gram determinants of all $2925$ triples of minimal vectors; and every numerical inequality in Propositions 3.4(4) and 3.6 and Corollary 2. The two programs share no code and use different enumeration methods.*

### 2.1 The conditional input

- **Statement used.** Li [5], arXiv:2611.30885v1, Theorem 1.6 reads: "$\gamma_{5,2}=16^{1/5}$." Here $\gamma_{5,2}$ is the supremum over $5$-dimensional lattices of $d_2(\Lambda)^2/\det(\Lambda)^{4/5}$, in the notation above [5, Definition 1.4]. The lower bound $\gamma_{5,2}\ge16^{1/5}$, attained by $D_5^*$, is [5, Lemma 1.9]; we use only the upper bound $\gamma_{5,2}\le16^{1/5}$.
- **Version and status.** Version 1, posted 23 November 2026. It is a preprint that has not been peer reviewed. We read the full source. We did not check its proof and we make no claim about it.
- **Where it is used.** Only in Lemma 3.3. Lemma 3.3 feeds Proposition 3.4(2)–(4) and Proposition 3.6, and through them Theorem 1 and Corollary 2. Lemmas 3.1, 3.2, 3.5, 3.7, Proposition 3.4(1) and Computational result 3 do not use (L).
- **If (L) fails.** If $\gamma_{5,2}>16^{1/5}$, the argument below gives nothing about $\gamma_{6,3}$ beyond the unconditional bounds of [13].

The proof also uses three published facts, cited and not reproved: Voronoi's covering of $\mathcal P_n$ by the cones of perfect forms, as stated in [5, Theorem 2.4(iii)] with reference to [2]; the count of $7$ similarity classes of perfect forms in dimension six, due to Barnes [1], as recorded in [4, Table 1]; and the attainment of $\gamma_{n,k}$ by some lattice, due to Rankin [12], as stated in [5, Theorem 1.7]. We have not read [1], [2] or [12] directly.

## 3. Proofs

Write $\lambda_1(\Lambda)$ for the length of a shortest nonzero vector of $\Lambda$ and $\Min(\Lambda)$ for the set of shortest vectors. Let $\mathcal M(\Lambda)$ be the set of $3$-dimensional sublattices $M\subseteq\Lambda$ with $\det M=d_3(\Lambda)$; each is primitive in $\Lambda$, and $\mathcal M(\Lambda)$ is finite. For $P\in\mathcal P_6$ let $m(P)=\min\{z^TPz:0\ne z\in\Z^6\}$, $\Min(P)=\{z\in\Z^6:z^TPz=m(P)\}$ and $\mathcal V(P)=\{\sum_{z\in\Min(P)}c_zzz^T:\ c_z\ge0\}$. A form $P$ is perfect if the matrices $zz^T$, $z\in\Min(P)$, span $\Sym_6(\R)$.

### 3.1 A model of $E_6$ and $E_6^*$; the lower bound

Let $H=\{(x;y)\in\R^6\times\R:\ x_1+\dots+x_6=0\}$ with the standard inner product, so $H\cong\R^6$. Put $\mathbf 1=(1,\dots,1)^T$ and $d_i=e_i-\frac16\mathbf1$, so that $\sum_id_i=0$, $\langle d_i,d_j\rangle=\delta_{ij}-\frac16$ and $\sum_id_id_i^T$ is the identity on $\mathbf1^\perp$. Define
$$\alpha_i=(e_i-e_{i+1};0)\ (1\le i\le5),\qquad \alpha_6=\Bigl(-\tfrac12,-\tfrac12,-\tfrac12,\tfrac12,\tfrac12,\tfrac12;\tfrac1{\sqrt2}\Bigr).$$
Then $\|\alpha_i\|^2=2$, $\langle\alpha_i,\alpha_{i+1}\rangle=-1$ for $1\le i\le4$, $\langle\alpha_3,\alpha_6\rangle=-1$, and all other inner products vanish. So $E_6=\bigoplus_i\Z\alpha_i$ has the Cartan matrix of type $E_6$ as Gram matrix, of determinant $3$; hence $\det E_6=\sqrt3$ and $\det E_6^*=1/\sqrt3$.

**Lemma 3.1 (shells and minimal vectors of $E_6^*$; the lower bound).**

1. *$E_6$ is even, $\lambda_1(E_6)^2=2$, $d_3(E_6)^2=4$, $d_3(E_6^*)^2=4/3$, and $\gamma_{6,3}(E_6)=\gamma_{6,3}(E_6^*)=4/\sqrt3$.*
2. *Every nonzero $u\in E_6^*$ has $\|u\|^2\in\{\frac43,2\}\cup[\frac{10}3,\infty)$. The vectors of squared norm $2$ are the $72$ roots of $E_6$: $(\pm(e_i-e_j);0)$ ($30$ vectors), $(\frac12\sigma;\pm\frac1{\sqrt2})$ with $\sigma\in\{\pm1\}^6$ and $\sum\sigma_i=0$ ($40$), and $(0;\pm\sqrt2)$ ($2$). The vectors of squared norm $4/3$ are the $54$ vectors $\pm w_i$, $\pm w'_i$ ($1\le i\le6$) and $\pm z_{ij}$ ($1\le i<j\le6$), where*
$$w_i=\Bigl(d_i;\tfrac1{\sqrt2}\Bigr),\qquad w'_i=\Bigl(d_i;-\tfrac1{\sqrt2}\Bigr),\qquad z_{ij}=(d_i+d_j;0).$$
3. *Two distinct, non-antipodal minimal vectors $u,v$ of $E_6^*$ have $|\langle u,v\rangle|\in\{\frac13,\frac23\}$.*
4. *$\Aut(E_6)=\Aut(E_6^*)$ acts transitively on the roots and on the ordered pairs $(u,v)$ of minimal vectors of $E_6^*$ with $\langle u,v\rangle=\frac13$.*

*Proof.* (1) The Gram matrix has even diagonal and integer entries, so $E_6$ is even and $\lambda_1(E_6)^2=2$. Let $M\subseteq E_6$ have dimension $3$. By Lemma 3.5 below, which does not depend on this lemma, $M$ has a basis with $\|v_1\|^2\|v_2\|^2\|v_3\|^2\le2\det(M)^2$. Since $\|v_i\|^2\ge2$, $\det(M)^2\ge4$, with equality for $\Z\alpha_1+\Z\alpha_2+\Z\alpha_3$, whose Gram matrix has determinant $4$. So $d_3(E_6)^2=4$ and $\gamma_{6,3}(E_6)=4/\sqrt3$. Duality gives $d_3(E_6^*)^2=d_3(E_6)^2/\det(E_6)^2=4/3$ and $\gamma_{6,3}(E_6^*)=4/\sqrt3$.

(2) Each $\alpha_i$ lies in $L=\{(x;k/\sqrt2)\in H:\ k\in\Z,\ x\in(\Z+k/2)^6\}$. Conversely, for $(x;k/\sqrt2)\in L$, subtracting $k\alpha_6$ leaves $(x';0)$ with $x'\in\Z^6$ and $\sum x'_i=0$, which lies in $\bigoplus_{i\le5}\Z\alpha_i$. So $E_6=L$. Since $E_6$ is integral of determinant $3$, $E_6^*/E_6$ has order $3$. The vector $w_1$ has inner products $1,0,0,0,0,0$ with $\alpha_1,\dots,\alpha_6$, so $w_1\in E_6^*\setminus E_6$, and $\|w_1\|^2=\frac56+\frac12=\frac43$. Hence $E_6^*=E_6\sqcup(w_1+E_6)\sqcup(-w_1+E_6)$. Nonzero vectors of $E_6$ have squared norms in $2\Z_{>0}$. For $u=\pm w_1+x$ with $x\in E_6$, $\|u\|^2=\frac43\pm2\langle w_1,x\rangle+\|x\|^2\equiv\frac43\pmod2$, so $\|u\|^2\in\{\frac43,\frac{10}3,\dots\}$. This gives the first claim, and the vectors of squared norm $2$ are the roots of $E_6$.

Roots: let $(x;k/\sqrt2)\in L$ with $\|x\|^2+k^2/2=2$. Then $|k|\le2$. If $|k|=2$ then $x=0$. If $|k|=1$ then $x\in(\Z+\frac12)^6$ with $\|x\|^2=\frac32$, so all $x_i=\pm\frac12$, three of each sign. If $k=0$ then $x=e_i-e_j$. Minimal vectors: as $-w_1+E_6=-(w_1+E_6)$, it suffices to find $u=(d_1+x';(k+1)/\sqrt2)$ with $(x';k/\sqrt2)\in L$ and $\|u\|^2=\frac43$. Then $(k+1)^2/2<2$, so $k\in\{-2,-1,0\}$. For $k\in\{0,-2\}$, $x=d_1+x'\in(\Z-\frac16)^6$, $\sum x_i=0$ and $\|x\|^2=\frac56$. Each coordinate has $x_i^2\ge\frac1{36}$, and $x_i^2\ge\frac{25}{36}$ unless $x_i=-\frac16$; so five coordinates are $-\frac16$ and one is $\frac56$. This gives the $12$ vectors $w_i,w'_i$. For $k=-1$, $x\in(\Z+\frac13)^6$, $\sum x_i=0$, $\|x\|^2=\frac43$; a coordinate outside $\{-\frac23,\frac13\}$ has square at least $\frac{16}9$, so two coordinates are $-\frac23$ and four are $\frac13$, giving the $15$ vectors $-z_{ij}$. With negatives, these are the $54$ vectors listed.

(3) From $\langle d_i,d_j\rangle=\delta_{ij}-\frac16$: $\langle w_i,w_j\rangle=\langle w'_i,w'_j\rangle=\frac13$ ($i\ne j$), $\langle w_i,w'_i\rangle=\frac13$, $\langle w_i,w'_j\rangle=-\frac23$ ($i\ne j$); $\langle w_i,z_{jk}\rangle=\langle w'_i,z_{jk}\rangle$ is $\frac23$ if $i\in\{j,k\}$ and $-\frac13$ otherwise; $\langle z_{ij},z_{kl}\rangle=|\{i,j\}\cap\{k,l\}|-\frac23$.

(4) Reflections in roots preserve $E_6$, so the Weyl group lies in $\Aut(E_6)=\Aut(E_6^*)$, and it acts transitively on the roots because the Dynkin diagram is connected and simply laced. Let $\langle u,v\rangle=\frac13$ for minimal $u,v$. Then $s=u-v$ has $\|s\|^2=2$, so $s$ is a root by (2). Choose $g$ in the Weyl group with $g(s)=s_0=(0;\sqrt2)$. Then $\langle gu,s_0\rangle=\frac12(\|gu\|^2-\|gv\|^2+\|s_0\|^2)=1$, so by (2) $gu=w_i$ and $gv=w'_i$, or $gu=-w'_i$ and $gv=-w_i$. Permutations of the first six coordinates lie in the Weyl group of $A_5$, fix $s_0$ and move $i$ to $1$. The isometry $\tau(x;y)=(-x;y)$ preserves the root set of (2), hence lies in $\Aut(E_6)$, fixes $s_0$ and maps $(-w'_1,-w_1)$ to $(w_1,w'_1)$. $\square$

### 3.2 Two identities among minimal vectors of $E_6^*$

**Lemma 3.2 (identities in $E_6^*$).**

1. *For every root $s$ of $E_6$ there are six minimal vectors $S_6(s)$ of $E_6^*$ with $\sum_{w\in S_6(s)}ww^T=I_H+ss^T$.*
2. *For all minimal vectors $u,v$ of $E_6^*$ with $\langle u,v\rangle=\frac13$ there are seven minimal vectors $S_7(u,v)$ with $\sum_{w\in S_7(u,v)}ww^T=I_H+(u+v)(u+v)^T$.*

*Hence, for every symmetric operator $K$ on $H$, $s^TKs=\sum_{w\in S_6(s)}w^TKw-\tr K$ and $(u+v)^TK(u+v)=\sum_{w\in S_7(u,v)}w^TKw-\tr K$.*

*Proof.* Conjugation by an isometry preserves $I_H$, so by Lemma 3.1(4) it suffices to take $s=s_0=(0;\sqrt2)$ and $(u,v)=(w_1,w'_1)$. For (1) take $S_6=\{w_1,\dots,w_6\}$. Using $\sum_id_i=0$ and $\sum_id_id_i^T=I_{\mathbf1^\perp}$,
$$\sum_{i=1}^6w_iw_i^T=\begin{pmatrix}\sum_id_id_i^T&\frac1{\sqrt2}\sum_id_i\\ \frac1{\sqrt2}\sum_id_i^T&3\end{pmatrix}=\begin{pmatrix}I_{\mathbf1^\perp}&0\\0&3\end{pmatrix}=I_H+s_0s_0^T.$$
For (2), $w_1+w'_1=(2d_1;0)$; take $S_7=\{w_1,w'_1,z_{12},\dots,z_{16}\}$. Then $w_1w_1^T+w'_1w_1'^T=\begin{pmatrix}2d_1d_1^T&0\\0&1\end{pmatrix}$, and since $\sum_{k\ge2}d_k=-d_1$ and $\sum_{k\ge2}d_kd_k^T=I_{\mathbf1^\perp}-d_1d_1^T$,
$$\sum_{k=2}^6(d_1+d_k)(d_1+d_k)^T=5d_1d_1^T-2d_1d_1^T+I_{\mathbf1^\perp}-d_1d_1^T=I_{\mathbf1^\perp}+2d_1d_1^T .$$
The sum is $\begin{pmatrix}I_{\mathbf1^\perp}+4d_1d_1^T&0\\0&1\end{pmatrix}=I_H+(w_1+w'_1)(w_1+w'_1)^T$. The last assertion follows by taking the trace against $K$. $\square$

Both programs also check the identities directly for every root and every pair, without using transitivity (Computational result 3).

### 3.3 Short vectors and the perfect cones

**Lemma 3.3 (conditional on (L)).** *Assume (L). Every $6$-dimensional lattice $\Lambda$ satisfies*
$$d_3(\Lambda)^2\le16^{1/5}\lambda_1(\Lambda)^{6/5}\det(\Lambda)^{4/5},\qquad d_3(\Lambda)^2\le16^{1/5}\lambda_1(\Lambda^*)^{6/5}\det(\Lambda)^{6/5}.$$
*Equivalently $\gamma_{6,3}(\Lambda)\le16^{1/5}\gamma_6(\Lambda)^{3/5}$ and $\gamma_{6,3}(\Lambda)\le16^{1/5}\gamma_6(\Lambda^*)^{3/5}$. In particular, if $\gamma_{6,3}(\Lambda)\ge4/\sqrt3$ then $\gamma_6(\Lambda)\ge4/3^{5/6}=\gamma_6(E_6^*)$ and $\gamma_6(\Lambda^*)\ge\gamma_6(E_6^*)$, strictly if $\gamma_{6,3}(\Lambda)>4/\sqrt3$.*

*Proof.* This is the argument of [5, Lemma 2.1] one dimension higher. Let $v\in\Lambda$ with $\|v\|=\lambda_1(\Lambda)$ and let $Q$ be the projection of $\Lambda$ to $v^\perp$, a $5$-dimensional lattice with $\det\Lambda=\lambda_1(\Lambda)\det Q$. Let $N\subseteq Q$ be $2$-dimensional with $\det N=d_2(Q)$, spanned by projections of $u_1,u_2\in\Lambda$. Then $M=\Z v+\Z u_1+\Z u_2$ has $\det M=\lambda_1(\Lambda)\det N$, so by (L)
$$d_3(\Lambda)^2\le\lambda_1(\Lambda)^2d_2(Q)^2\le\lambda_1(\Lambda)^2\,16^{1/5}(\det Q)^{4/5}=16^{1/5}\lambda_1(\Lambda)^{6/5}\det(\Lambda)^{4/5}.$$
Dividing by $\det\Lambda$ gives $\gamma_{6,3}(\Lambda)\le16^{1/5}\gamma_6(\Lambda)^{3/5}$. Applying this to $\Lambda^*$ and using $\gamma_{6,3}(\Lambda^*)=\gamma_{6,3}(\Lambda)$, $d_3(\Lambda^*)=d_3(\Lambda)/\det\Lambda$ and $\det\Lambda^*=1/\det\Lambda$ gives the second inequality. Finally, if $\gamma_{6,3}(\Lambda)\ge4/\sqrt3$ then $\gamma_6(\Lambda)\ge(4/(\sqrt3\cdot16^{1/5}))^{5/3}=4/3^{5/6}$, and $\gamma_6(E_6^*)=(4/3)/(1/\sqrt3)^{1/3}=4/3^{5/6}$. The same holds for $\Lambda^*$. $\square$

By Voronoi's theorem [5, Theorem 2.4(iii)], $\mathcal P_6\subseteq\bigcup_{P_0\text{ perfect}}\mathcal V(P_0)$. There are exactly $7$ perfect forms in dimension six up to similarity and change of basis, by Barnes [1] as recorded in [4, Table 1]. The seven forms of Table 2 are perfect and pairwise non-similar, because their values of $\gamma_6^6$, a similarity invariant, are distinct (Computational result 3). So every perfect form in dimension six is similar to one of them. The forms $P_6^4,P_6^5,P_6^6$ are the entries P6.4, P6.5 and P6.6 of the catalogue [8], whose Gram matrices are in `verify/check.py`; the argument uses only the invariants listed in Table 2.

| $\Lambda_0$ | $m(P_0)$ | $\det P_0$ | kissing | $\gamma_6(\Lambda_0)^6$ | vs. threshold |
|-----|----:|-----:|-----:|-------------:|---------|
| $E_6$ | $2$ | $3$ | $72$ | $64/3\approx21.333$ | larger |
| $\sqrt3\,E_6^*$ | $4$ | $243$ | $54$ | $4096/243\approx16.856$ | equal |
| $D_6$ | $2$ | $4$ | $60$ | $16$ | smaller |
| $P_6^4$ | $4$ | $324$ | $44$ | $1024/81\approx12.642$ | smaller |
| $P_6^5$ | $4$ | $343$ | $42$ | $4096/343\approx11.942$ | smaller |
| $P_6^6$ | $4$ | $351$ | $42$ | $4096/351\approx11.670$ | smaller |
| $A_6$ | $2$ | $7$ | $42$ | $64/7\approx9.143$ | smaller |

: The seven perfect forms in dimension six with $\gamma_6(\Lambda_0)^6=m(P_0)^6/\det P_0$, checked exactly by both programs (Figure 1).

**Proposition 3.4 (the perfect cones; items 2–4 conditional on (L)).** *Let $\Lambda$ be a $6$-dimensional lattice. Choose a perfect lattice $\Lambda_0$ from Table 2 and bases $B$ of $\Lambda$ and $B_0$ of $\Lambda_0$ with $P=B^TB\in\mathcal V(P_0)$, $P_0=B_0^TB_0$, and put $K=B_0PB_0^T$. Then $\Lambda$ is isometric to $K^{1/2}\Lambda_0^*$ and $\Lambda^*$ to $K^{-1/2}\Lambda_0$, and:*

1. *$\gamma_6(\Lambda^*)\le\gamma_6(\Lambda_0)$, with equality only if $K$ is a scalar multiple of the identity.*

*Assume (L), and assume $\gamma_{6,3}(\Lambda)\ge4/\sqrt3$, scaled so that $d_3(\Lambda)^2=4/3$ (hence $\det\Lambda\le1/\sqrt3$). Then:*

2. *$\Lambda_0$ is neither $D_6$, $P_6^4$, $P_6^5$, $P_6^6$ nor $A_6$.*
3. *If $\Lambda_0=E_6^*$, then $\gamma_{6,3}(\Lambda)=4/\sqrt3$ and $\Lambda$ is similar to $E_6$.*
4. *If $\Lambda_0=E_6$, then $D:=\det K=3(\det\Lambda)^2\in[(8/9)^{2/5},1]$, $\tr K\le3^{5/3}D<25/4$, and every eigenvalue of $K$ exceeds $9/20$.*

*Proof.* The Gram matrix of $K^{1/2}B_0^{-T}$ is $B_0^{-1}KB_0^{-T}=P$, which gives the two isometries. (1) This is the trace argument of [5, Proposition 2.5]. Write $P=\sum_zc_zzz^T$ with $z\in\Min(P_0)$, $c_z\ge0$. Then $K=\sum_zc_z(B_0z)(B_0z)^T$, so $\det K=(\det\Lambda_0)^2(\det\Lambda)^2$ and $\tr K=\lambda_1(\Lambda_0)^2\sum_zc_z$. Since $P^{-1}$ is the Gram matrix of the dual basis, $z^TP^{-1}z\ge\lambda_1(\Lambda^*)^2$ for $z\ne0$, and
$$6=\tr(PP^{-1})=\sum_zc_z\,z^TP^{-1}z\ge\lambda_1(\Lambda^*)^2\sum_zc_z=\frac{\lambda_1(\Lambda^*)^2}{\lambda_1(\Lambda_0)^2}\tr K .$$
By the inequality of arithmetic and geometric means on the eigenvalues of $K$,
$$(\det\Lambda_0\det\Lambda)^{1/3}=(\det K)^{1/6}\le\frac{\tr K}6\le\frac{\lambda_1(\Lambda_0)^2}{\lambda_1(\Lambda^*)^2},$$
that is, $\gamma_6(\Lambda^*)=\lambda_1(\Lambda^*)^2(\det\Lambda)^{1/3}\le\lambda_1(\Lambda_0)^2/(\det\Lambda_0)^{1/3}=\gamma_6(\Lambda_0)$, with equality only when all eigenvalues of $K$ are equal.

(2), (3) By Lemma 3.3 and (1), $\gamma_6(E_6^*)\le\gamma_6(\Lambda^*)\le\gamma_6(\Lambda_0)$. Table 2 excludes the five forms with $\gamma_6(\Lambda_0)^6<4096/243$. If $\Lambda_0=E_6^*$, equality holds throughout. Then $\gamma_{6,3}(\Lambda)=4/\sqrt3$ by the strict part of Lemma 3.3, and $K=cI$ by (1), so $\Lambda\cong c^{1/2}E_6$.

(4) Now $\lambda_1(E_6)^2=2$ and $(\det E_6)^2=3$, so $D=3(\det\Lambda)^2\le1$. The second inequality of Lemma 3.3 with $d_3(\Lambda)^2=4/3$ gives
$$\lambda_1(\Lambda^*)^2\ge\Bigl(\frac{4/3}{16^{1/5}(\det\Lambda)^{6/5}}\Bigr)^{5/3}=\frac{4}{3^{5/3}(\det\Lambda)^2}=\frac{4}{3^{2/3}D}.$$
With $\tr K\le12/\lambda_1(\Lambda^*)^2$ from the proof of (1), $\tr K\le3^{5/3}D\le3^{5/3}<25/4$; the last step is $64\cdot3^5=15552<15625=25^3$. The arithmetic-geometric mean inequality gives $6D^{1/6}\le\tr K\le3^{5/3}D$, so $D^{5/6}\ge2/3^{2/3}=(8/9)^{1/3}$ and $D\ge(8/9)^{2/5}$.

Let $0<\lambda_1\le\dots\le\lambda_6$ be the eigenvalues of $K$ and suppose $\lambda_1\le9/20$. By the arithmetic-geometric mean inequality on $\lambda_2,\dots,\lambda_6$,
$$3^{5/3}D\ge\tr K\ge g(\lambda_1),\qquad g(\lambda)=\lambda+5(D/\lambda)^{1/5}.$$
Since $g'(\lambda)=1-D^{1/5}\lambda^{-6/5}<0$ for $0<\lambda<D^{1/6}$, and $9/20<D^{1/6}$ because $(9/20)^6<(8/9)^{2/5}\le D$ (as $(9/20)^{30}<(8/9)^2$), we get $g(\lambda_1)\ge g(9/20)$. Put
$$h(D)=\frac9{20}+5\Bigl(\frac{20}9\Bigr)^{1/5}D^{1/5}-3^{5/3}D,\qquad D\in(0,1].$$
Then $h''(D)=-\frac45(20/9)^{1/5}D^{-9/5}<0$, so $h$ is concave, and $h(D)\to9/20>0$ as $D\to0^+$. Since $9\cdot29^5=184{,}600{,}341<195{,}312{,}500=20\cdot25^5$, we have $(20/9)^{1/5}>29/25$, and so $h(1)>\frac9{20}+\frac{29}5-\frac{25}4=0$. Hence $h>0$ on $(0,1]$, which contradicts $3^{5/3}D\ge g(9/20)$. So $\lambda_1>9/20$. $\square$

### 3.4 A basis bound in dimension three, and the densest sublattices in the $E_6$ cone

**Lemma 3.5 (a basis bound in dimension three).** *Every $3$-dimensional lattice $M$ has a basis $(v_1,v_2,v_3)$ with $\|v_1\|^2\|v_2\|^2\|v_3\|^2\le2\det(M)^2$.*

This is classical: in dimension at most $4$ a Minkowski-reduced basis attains the successive minima [10, Section 2.2, p. 7], and Minkowski's second theorem in the form $(\lambda_1\cdots\lambda_d)^{1/d}\le\sqrt{\gamma_d}\,\det(L)^{1/d}$ [9, Section 1.3.2, Theorem 5], with $\gamma_3^3=2$ [9, Section 1.3.2, table of known values], gives the bound. We include a self-contained proof.

*Proof.* Choose a basis minimizing $(\|v_1\|,\|v_2\|,\|v_3\|)$ lexicographically; after changing signs, $x=\langle v_1,v_2\rangle\ge0$ and $y=\langle v_1,v_3\rangle\ge0$. Put $a=\|v_1\|^2\le b=\|v_2\|^2\le c=\|v_3\|^2$ and $z=\langle v_2,v_3\rangle$. Minimality gives
$$\begin{aligned}&\|v_2-v_1\|^2\ge b\Rightarrow 2x\le a,&&\|v_3-v_1\|^2\ge c\Rightarrow 2y\le a,\\ &\|v_3\pm v_2\|^2\ge c\Rightarrow|2z|\le b,&&\|v_3+v_2-v_1\|^2\ge c\Rightarrow2(x+y-z)\le a+b .\end{aligned}$$
Let $s=a/b$, $t=b/c\in(0,1]$, $\alpha=2x/a$, $\beta=2y/a\in[0,1]$ and $\gamma=2z/b\in[-1,1]$. Expanding the Gram determinant,
$$\frac{\det(M)^2}{abc}=1-\frac14\bigl(s\alpha^2+t(\gamma^2+s\beta^2-s\alpha\beta\gamma)\bigr).$$
Since $\gamma^2+s\beta^2-s\alpha\beta\gamma=(\gamma-\frac12s\alpha\beta)^2+s\beta^2(1-\frac14s\alpha^2)\ge0$ and $t\le1$, it suffices to show $H:=s\alpha^2+\gamma^2+s\beta^2-s\alpha\beta\gamma\le2$.

If $\gamma\ge0$: $H$ is convex in each of $\alpha,\beta,\gamma\in[0,1]$ separately, so its maximum is at a vertex of $[0,1]^3$. At $(1,1,1)$, $H=1+s\le2$; at every other vertex $H\le\max(2s,1+s)\le2$.

If $\gamma=-g\le0$ with $g\in[0,1]$: the fourth inequality reads $s(\alpha+\beta)+g\le s+1$, and $H=s(\alpha^2+\beta^2+g\alpha\beta)+g^2$. If $\alpha+\beta\le1$, then $\alpha^2+\beta^2+g\alpha\beta\le(\alpha+\beta)^2\le1$ and $H\le s+g^2\le2$. If $u=\alpha+\beta\in(1,2]$, then $\alpha^2+\beta^2+g\alpha\beta=u^2-(2-g)\alpha\beta$ is largest, for fixed $u$, when $\alpha\beta$ is smallest on $[0,1]^2$, at $\{\alpha,\beta\}=\{1,u-1\}$. With $\tilde\beta=u-1\in(0,1]$ the constraint is $g\le1-s\tilde\beta$, and $H$ increases with $g\ge0$, so
$$H\le s\bigl(1+\tilde\beta^2+\tilde\beta(1-s\tilde\beta)\bigr)+(1-s\tilde\beta)^2=1+s\bigl(1-\tilde\beta(1-\tilde\beta)\bigr)\le1+s\le2 .$$
Hence $\det(M)^2/(abc)\ge\frac12$. $\square$

**Proposition 3.6 (conditional on (L)).** *Assume (L). Let $\Lambda=K^{1/2}E_6^*$ with $\gamma_{6,3}(\Lambda)\ge4/\sqrt3$, $d_3(\Lambda)^2=4/3$ and $\det\Lambda\le1/\sqrt3$, where $K$ satisfies Proposition 3.4(4). Then every $M\in\mathcal M(\Lambda)$ satisfies $\det(K^{-1/2}M)^2=4/3$.*

*Proof.* The first inequality of Lemma 3.3 with $d_3(\Lambda)^2=4/3$ and $\det\Lambda\le1/\sqrt3$ gives $\lambda_1(\Lambda)^2\ge4/3$. Let $M\in\mathcal M(\Lambda)$. By Lemma 3.5, $M$ has a basis $(v_1,v_2,v_3)$ with $abc\le2\det(M)^2=8/3$, where $a,b,c$ are the squared lengths. Since $a,b,c\ge4/3$, each lies in $[\frac43,\frac32]$, and each product of two is at most $2$. From $(a-\frac43)(b-\frac43)\ge0$ we get $\frac43(a+b)\le ab+\frac{16}9\le\frac{34}9$, so
$$\|v_i\|^2+\|v_j\|^2\le\frac{17}6\qquad(i\ne j).$$
Write $v_i=K^{1/2}u_i$ with $0\ne u_i\in E_6^*$. If $\|u\|^2\ge\frac{10}3$ then $\|K^{1/2}u\|^2>\frac9{20}\cdot\frac{10}3=\frac32$ by Proposition 3.4(4). If $\|u\|^2=2$ then $u$ is a root (Lemma 3.1(2)), and since $w^TKw=\|K^{1/2}w\|^2\ge\lambda_1(\Lambda)^2\ge\frac43$ for each minimal $w$, Lemma 3.2(1) and $\tr K<25/4$ give
$$\|K^{1/2}u\|^2=\sum_{w\in S_6(u)}w^TKw-\tr K>6\cdot\frac43-\frac{25}4=\frac74>\frac32 .$$
As $\|v_i\|^2\le\frac32$, Lemma 3.1(2) leaves only $u_1,u_2,u_3\in\Min(E_6^*)$.

Let $N=K^{-1/2}M=\Z u_1+\Z u_2+\Z u_3$, a primitive sublattice of $E_6^*$. By Lemma 3.1(3),
$$3G_N=\begin{pmatrix}4&p&q\\p&4&r\\q&r&4\end{pmatrix},\quad p,q,r\in\{\pm1,\pm2\},$$
$$\det(3G_N)=27\det(N)^2=64+2pqr-4(p^2+q^2+r^2)>0 .$$
Since $N$ is primitive in $E_6^*$, the lattice $N^\perp\cap E_6$ is $3$-dimensional with $\det(N^\perp\cap E_6)=\det N/\det E_6^*=\sqrt3\det N$. To see this, extend a basis $b_1,b_2,b_3$ of $N$ to a basis $b_1,\dots,b_6$ of $E_6^*$ (possible since $N$ is primitive) with Gram matrix $P$, and let $b_1^*,\dots,b_6^*$ be the dual basis of $E_6$, with Gram matrix $P^{-1}$. A vector of $E_6$ orthogonal to $N$ has zero coefficients on $b_1^*,b_2^*,b_3^*$, so $N^\perp\cap E_6=\Z b_4^*+\Z b_5^*+\Z b_6^*$, and by Jacobi's identity for complementary minors of an inverse matrix its squared determinant is $\det\bigl((P^{-1})_{\{4,5,6\}}\bigr)=\det P_{\{1,2,3\}}/\det P=\det(N)^2/\det(E_6^*)^2$. It is a sublattice of the even lattice $E_6$, so its Gram matrix is an integer matrix with even diagonal, whose determinant $8m_1m_2m_3+2\alpha\beta\gamma-2m_1\gamma^2-2m_2\beta^2-2m_3\alpha^2$ is even. Hence $\det(3G_N)=9\det(N^\perp\cap E_6)^2$ is a positive multiple of $18$. By the multiset $\{|p|,|q|,|r|\}$: $\{1,1,1\}$ gives $52\pm2$, so $54$ with $pqr=1$ and $\det(N)^2=2$; $\{1,1,2\}$ gives $40\pm4$, so $36$; $\{1,2,2\}$ gives $28\pm8$, so $36$; $\{2,2,2\}$ gives $0$ or $32$, neither allowed. So $\det(N)^2\in\{\frac43,2\}$.

Suppose $\det(N)^2=2$. Replacing $u_2,u_3$ by $pu_2,qu_3$ (and $v_2,v_3$ accordingly) we may assume $\langle u_i,u_j\rangle=\frac13$ for all $i\ne j$. Then $u_i-u_j$ is a root, and Lemma 3.2(1) gives $\|v_i-v_j\|^2>\frac74$; Lemma 3.2(2) gives $\|v_i+v_j\|^2>7\cdot\frac43-\frac{25}4=\frac{37}{12}>3$. With $\|v_i\|^2+\|v_j\|^2\le\frac{17}6$, each $x_{ij}=\langle v_i,v_j\rangle$ satisfies
$$2x_{ij}<\frac{17}6-\frac74=\frac{13}{12},\qquad 2x_{ij}>3-\frac{17}6=\frac16,\qquad\text{so}\quad\frac1{12}<x_{ij}<\frac{13}{24}.$$
The Gram matrix $G_M$ of $(v_1,v_2,v_3)$ has $\partial\det G_M/\partial a=bc-x_{23}^2$, and similarly for $b,c$. Along the segment that lowers $a,b,c$ to $\frac43$, these derivatives stay at least $(\frac43)^2-(\frac{13}{24})^2=\frac{855}{576}>0$, so
$$\det G_M\ge g(x_{12},x_{13},x_{23}),\qquad g(x,y,z)=\Bigl(\frac43\Bigr)^3+2xyz-\frac43(x^2+y^2+z^2).$$
Each $\partial^2g/\partial x_{ij}^2=-\frac83<0$, so $g$ is concave in each variable separately and its minimum on $[0,\frac{13}{24}]^3$ is at a vertex. Up to symmetry the vertex values are $g(0,0,0)=\frac{64}{27}$, $g(\frac{13}{24},0,0)=\frac{95}{48}$, $g(\frac{13}{24},\frac{13}{24},0)=\frac{343}{216}$ and $g(\frac{13}{24},\frac{13}{24},\frac{13}{24})=\frac{10469}{6912}$, all larger than $\frac43=\frac{9216}{6912}$. So $\det(M)^2>\frac43$, a contradiction. Hence $\det(N)^2=\frac43$. $\square$

### 3.5 Proof of Theorem 1

**Lemma 3.7 (convexity along a one-parameter group).** *Let $X\in\Sym_n(\R)$, let $V\subseteq\R^n$ be a subspace of dimension $k$, $1\le k<n$, with orthonormal basis matrix $Q$, and put $f_V(t)=\det(Q^Te^{2tX}Q)$. Then $f_V$ is convex, and the following are equivalent: (1) $f_V$ is not strictly convex; (2) $f_V\equiv1$; (3) $X(V)\subseteq V$ and $\tr(X|_V)=0$.*

*Proof.* In an orthonormal eigenbasis of $X$ with eigenvalues $\mu_1,\dots,\mu_n$, the Cauchy–Binet formula gives $f_V(t)=\sum_{|\alpha|=k}(\det Q_\alpha)^2e^{2t\lambda_\alpha}$ with $\lambda_\alpha=\sum_{i\in\alpha}\mu_i$, where $Q_\alpha$ is the $k\times k$ submatrix on the rows $\alpha$; also $\sum_\alpha(\det Q_\alpha)^2=\det(Q^TQ)=1$. So $f''_V=4\sum_\alpha(\det Q_\alpha)^2\lambda_\alpha^2e^{2t\lambda_\alpha}\ge0$. If $f_V$ is not strictly convex it is affine on an interval, so $f_V''$ vanishes there, so $\lambda_\alpha=0$ whenever $\det Q_\alpha\ne0$, and then $f_V\equiv1$. Conversely (2) implies (1). (3) implies (2): $e^{tX}V=V$ and $\det(e^{tX}|_V)=e^{t\tr(X|_V)}=1$. (1) implies (3): fix $\alpha=\{i_1,\dots,i_k\}$ with $\det Q_\alpha\ne0$ and put $\tilde Q=QQ_\alpha^{-1}$, a basis matrix of $V$ equal to $I_k$ on the rows $\alpha$. For a row $j\notin\alpha$ and a column $m$, the minor of $\tilde Q$ on the rows $(\alpha\setminus\{i_m\})\cup\{j\}$ is $\pm\tilde Q_{j,m}$. If $\tilde Q_{j,m}\ne0$, the corresponding minor of $Q$ is nonzero, so $\lambda_{(\alpha\setminus\{i_m\})\cup\{j\}}=0=\lambda_\alpha$ and $\mu_j=\mu_{i_m}$. So the $m$-th column of $\tilde Q$ is an eigenvector for $\mu_{i_m}$, $V$ is spanned by eigenvectors, and $\tr(X|_V)=\lambda_\alpha=0$. $\square$

*Proof of Theorem 1 (assuming (L)).* **Upper bound.** By Lemma 3.1(1), $\gamma_{6,3}\ge4/\sqrt3$. Suppose $\gamma_{6,3}>4/\sqrt3$. Some lattice $\Lambda$ attains $\gamma_{6,3}$ [5, Theorem 1.7]; scale it so that $d_3(\Lambda)^2=4/3$, so $\det\Lambda<1/\sqrt3$. By Proposition 3.4(2)–(4), applied to a perfect cone containing the Gram matrix of $\Lambda$, we have $\Lambda_0=E_6$ (the case $\Lambda_0=E_6^*$ would force $\gamma_{6,3}(\Lambda)=4/\sqrt3$), so $\Lambda=K^{1/2}E_6^*$ with $D=\det K<1$. Write $K^{-1/2}=D^{-1/12}e^X$ with $\tr X=0$, and $T_t=e^{tX}$, $\det T_t=1$. For $M\in\mathcal M(\Lambda)$, Proposition 3.6 gives
$$\det(T_1M)^2=D^{1/2}\det(K^{-1/2}M)^2=\frac43D^{1/2}<\frac43=\det(M)^2 .$$
By Lemma 3.7, $f_M(t)=\det(T_tM)^2$ is convex with $f_M(0)=\frac43>f_M(1)$, so $f_M(t)\ge(1-t)f_M(0)+tf_M(1)>\frac43$ for every $t<0$. The norms of the wedges of bases of $3$-dimensional sublattices form a discrete set, so there is $\delta>0$ with $\det(M')^2\ge\frac43+\delta$ for every $3$-dimensional $M'\subseteq\Lambda$ outside $\mathcal M(\Lambda)$. For $t<0$ close to $0$, the smallest singular value of $T_t$ satisfies $\sigma_{\min}(T_t)^6(\frac43+\delta)>\frac43$, so all such $M'$ have $\det(T_tM')^2>\frac43$, while the finitely many $M\in\mathcal M(\Lambda)$ have $f_M(t)>\frac43$. Then $d_3(T_t\Lambda)^2>\frac43$ and $\det T_t\Lambda=\det\Lambda$, contradicting maximality. This is the argument of the comparison lemma [5, Lemma 2.2]. So $\gamma_{6,3}=4/\sqrt3$.

**Uniqueness.** Let $\gamma_{6,3}(\Lambda)=4/\sqrt3$, scaled so that $d_3(\Lambda)^2=4/3$ and $\det\Lambda=1/\sqrt3$. By Proposition 3.4, either $\Lambda_0=E_6^*$, and then $\Lambda$ is similar to $E_6$, or $\Lambda_0=E_6$ and $\Lambda=K^{1/2}E_6^*$ with $\det K=1$. In the second case write $K=e^{2X}$ with $\tr X=0$; we show $X=0$. Suppose $X\ne0$. By Proposition 3.6 each $M\in\mathcal M(\Lambda)$ is $e^XN$ with $N\in\mathcal M(E_6^*)$. Let
$$\mathcal S_0=\{N\in\mathcal M(E_6^*):\ e^XN\in\mathcal M(\Lambda),\ X(\operatorname{span}N)\subseteq\operatorname{span}N,\ \tr(X|_{\operatorname{span}N})=0\}.$$
For $N\notin\mathcal S_0$ with $e^XN\in\mathcal M(\Lambda)$, Lemma 3.7 shows that $f_N(t)=\det(e^{tX}N)^2$ is strictly convex with $f_N(0)=f_N(1)=\frac43$, so $f_N(t)>\frac43$ for $t>1$. For $N\in\mathcal S_0$, $f_N\equiv\frac43$ and $e^{tX}\operatorname{span}N=\operatorname{span}N$. By discreteness there is $\delta>0$ with $\det(e^XN')^2\ge\frac43+\delta$ for every $3$-dimensional $N'\subseteq E_6^*$ with $e^XN'\notin\mathcal M(\Lambda)$. Choose $\varepsilon>0$ with $\sigma_{\min}(e^{\varepsilon X})^6(\frac43+\delta)>\frac43$, and put $\Lambda'=e^{(1+\varepsilon)X}E_6^*$, of determinant $1/\sqrt3$. Then $\det(e^{(1+\varepsilon)X}N')^2>\frac43$ for every $N'\notin\mathcal S_0$. Since $\gamma_{6,3}(\Lambda')\le4/\sqrt3$ by the first part, $\mathcal S_0\ne\emptyset$ and $\mathcal M(\Lambda')=\{e^{(1+\varepsilon)X}N:N\in\mathcal S_0\}$, each with ambient subspace $V_N=\operatorname{span}N$.

Let $\R^6=E_1\oplus\dots\oplus E_r$ be the orthogonal eigenspace decomposition of $X$; $r\ge2$ since $X\ne0$ and $\tr X=0$. Let $\Pi_a$ be the projection onto $E_a$ and $\mathcal Y=\{Y\in\Sym_6(\R):\Pi_aY\Pi_a=0\text{ for all }a\}$. Each $Y\in\mathcal Y$ has $\tr Y=0$. Each $V_N$, $N\in\mathcal S_0$, is $X$-invariant, so $V_N=\bigoplus_a(V_N\cap E_a)$ and its projection $P_N$ satisfies $\tr(YP_N)=0$. The subspace $\mathcal Z_N=\{Y\in\mathcal Y:YV_N\subseteq V_N\}$ is proper: otherwise pick $a$ and $0\ne u\in V_N\cap E_a$; for $b\ne a$ and $v\in E_b$ the matrix $uv^T+vu^T\in\mathcal Y$ maps $u$ to $\|u\|^2v$, so $E_b\subseteq V_N$; with a nonzero $v\in E_b$ the same argument gives $E_a\subseteq V_N$, so $V_N=\R^6$, a contradiction. As $\mathcal S_0$ is finite, there is $Y\in\mathcal Y$ with $(I-P_N)YP_N\ne0$ for every $N\in\mathcal S_0$. Let $Q_N$ and $Q_N^\perp$ be orthonormal bases of $V_N$ and $V_N^\perp$, $A_N=Q_N^TYQ_N$ and $B_N=Q_N^{\perp T}YQ_N$. Then $\tr A_N=\tr(YP_N)=0$, $Q_N^TY^2Q_N=A_N^2+B_N^TB_N$, and
$$\begin{aligned}\log\frac{\det(e^{sY}e^{(1+\varepsilon)X}N)^2}{4/3}&=\log\det(Q_N^Te^{2sY}Q_N)=2s\tr A_N+2s^2\tr(B_N^TB_N)+O(s^3)\\&=2s^2\|(I-P_N)YP_N\|_F^2+O(s^3).\end{aligned}$$
So every $M\in\mathcal M(\Lambda')$ has $\det(e^{sY}M)^2>\frac43$ for small $s>0$. By discreteness the other $3$-dimensional sublattices of $\Lambda'$ have squared determinant at least $\frac43+\delta'$, which stays above $\frac43$ after applying $e^{sY}$ for small $s$. Since $\det e^{sY}=e^{s\tr Y}=1$, we get $\gamma_{6,3}(e^{sY}\Lambda')>4/\sqrt3$, contradicting the first part. So $X=0$ and $\Lambda=E_6^*$. Conversely $E_6$ and $E_6^*$ attain $4/\sqrt3$ by Lemma 3.1(1). $\square$

Table 3 records which statement feeds which.

| Statement | Uses | Uses (L) |
|---|---|---|
| Lemma 3.1 (shells, lower bound) | Lemma 3.5 | no |
| Lemma 3.2 (identities) | Lemma 3.1 | no |
| Lemma 3.3 (short vectors) | (L) | yes |
| Proposition 3.4 (cones) | Lemma 3.3, Voronoi [5, Thm. 2.4], count of perfect forms [4, Table 1], Table 2 | items 2–4 |
| Lemma 3.5 (basis bound) | — | no |
| Proposition 3.6 (densest sublattices) | Lemmas 3.1, 3.2, 3.3, 3.5, Proposition 3.4(4) | yes |
| Lemma 3.7 (convexity) | — | no |
| Theorem 1 | Lemma 3.1, Propositions 3.4, 3.6, Lemma 3.7, attainment [5, Thm. 1.7] | yes |
| Corollary 2 | Theorem 1, [13, Thm. 2.1] | yes |

: Proof map. Computational result 3 checks the finite inputs of Lemmas 3.1 and 3.2, Table 2 and the numerical inequalities.

## 4. Verification

From the unpacked archive run, with Python 3.8 or later and assertions enabled (standard library only):

    shasum -a 256 -c SHA256SUMS
    python3 verify/check.py
    python3 verify/stress.py

The last lines printed are

    All 8 check groups succeeded in exact arithmetic.
    All stress checks succeeded.

respectively; the full expected output is in the archive README and in `logs/`. Each run took under two seconds on an Apple M5 Max with one process; the logs in `logs/` record the timings of the fresh-unzip replay. `check.py` enumerates lattice vectors by exact Fincke–Pohst recursion in the explicit model of Section 3.1. `stress.py` uses a box from the Cauchy–Schwarz bound $z_i^2\le(z^TPz)(P^{-1})_{ii}$, integer root coordinates for Lemma 3.2, and integer Gram matrices for the triples. The two programs reject $4$ and $6$ mutated inputs respectively, and both refuse to run under `python3 -O`. The programs do not check the analytic steps (Lemmas 3.3, 3.5, 3.7, the cone arguments and the proof of Theorem 1), Li's theorem, Voronoi's theorem, the count of perfect forms, or Rankin's attainment theorem. The grid test of Lemma 3.5 in `stress.py` is a sanity check, not part of the proof.

## 5. Scope and limits

- **Conditional result.** Theorem 1 and Corollary 2 hold if (L) holds. (L) is Theorem 1.6 of an unrefereed preprint [5] (version 1, 23 November 2026), which we read but did not check. The unconditional statements here are Lemmas 3.1, 3.2, 3.5, 3.7, Proposition 3.4(1) and Computational result 3.
- **Sources not read directly.** Barnes [1] (the count of perfect forms, used through [4, Table 1]), Chan, Melo and Viviani [2] (Voronoi's covering, used through [5, Theorem 2.4]) Rankin [12] (attainment and $\gamma_{4,2}=3/2$, used through [5, Theorem 1.7 and the proof of Lemma 2.1]), and Martinet's book (the equality $\gamma'_{n,n/2}=\gamma_{n,n/2}$, used through [13, p. 213]).
- **Checking.** The proofs are on paper and have been checked by AI referees, not by peer review. Nothing is formalized in a proof assistant. The programs cover only the finite computations listed in Section 4.
- **Scope.** Only $(n,k)=(6,3)$. In dimension $7$, $\gamma_{7,2}$ and $\gamma_{7,3}$ remain open.

## 6. AI disclosure

Text and code were produced with substantial help from AI systems; the author directed the work.

## References

1. E. S. Barnes, The complete enumeration of extreme senary forms, *Phil. Trans. Roy. Soc. London Ser. A* **249** (1957), 461–506. doi:10.1098/rsta.1957.0005. (Not read; cited through [4, Table 1].)
2. M. Chan, M. Melo and F. Viviani, Tropical Teichmüller and Siegel spaces, in *Algebraic and Combinatorial Aspects of Tropical Geometry*, Contemp. Math. **589** (2013), 45–85. doi:10.1090/conm/589/11742. arXiv:1207.2443v2. (Not read; cited through [5, Theorem 2.4].)
3. Y. X. Chew and F. Oggier, On Rankin invariants of ideal lattices, preprint (2026). arXiv:2611.11190v2.
4. M. Dutour Sikirić, A. Schürmann and F. Vallentin, Classification of eight-dimensional perfect forms, *Electron. Res. Announc. Amer. Math. Soc.* **13** (2007), 21–32. doi:10.1090/S1079-6762-07-00171-0. arXiv:math/0609388v2.
5. Z. Li, The exact value of the Rankin number $\gamma_{5,2}$, preprint (2026), not peer reviewed. arXiv:2611.30885v1.
6. A. Mehra, Local maxima of the rank-two Rankin invariant in dimension four, preprint (2026). arXiv:2611.38482v1.
7. A. Mehra, Extremal geometry of Narain lattices, preprint (2026). arXiv:2612.03720v1.
8. G. Nebe and N. J. A. Sloane, A catalogue of lattices, entries P6.4, P6.5, P6.6, <https://www.math.rwth-aachen.de/~Gabriele.Nebe/LATTICES/> (accessed 6 December 2026).
9. P. Q. Nguyen, Hermite's constant and lattice algorithms, in P. Q. Nguyen and B. Vallée (eds.), *The LLL Algorithm*, Springer, 2009, 19–69. doi:10.1007/978-3-642-02295-1_2. (Theorem and section numbers refer to the author's version at <https://www.di.ens.fr/~pnguyen/Nguyen_HermiteConstant.pdf>.)
10. P. Q. Nguyen and D. Stehlé, Low-dimensional lattice basis reduction revisited, *ACM Trans. Algorithms* **5** (2009), no. 4, 1–48. doi:10.1145/1597036.1597050.
11. F. Oggier, S. Liu and H. Liu, About the Rankin and Bergé–Martinet constants from a coding theory view point, *Des. Codes Cryptogr.* **93** (2025), 3619–3640. doi:10.1007/s10623-025-01654-4. arXiv:2501.08105v1.
12. R. A. Rankin, On positive definite quadratic forms, *J. London Math. Soc.* **28** (1953), 309–314. doi:10.1112/jlms/s1-28.3.309. (Not read; cited through [5, Theorem 1.7].)
13. K. Sawatani, T. Watanabe and K. Okuda, A note on the Hermite–Rankin constant, *J. Théor. Nombres Bordeaux* **22** (2010), 209–217. doi:10.5802/jtnb.712.
