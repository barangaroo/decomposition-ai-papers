---
title: "Removing a rank-one slice along a minimum cover need not lower the rank of a tensor direct sum; deletion-free bounds on savings"
subtitle: 'Over every field: failure of the one-element digestion formula, and the bound $e-\sqrt e-\Omega(e^{1/4})$ on the rank saved at smaller rank excess $e$'
author: "Aditya Reddy Pullagurla (decomposition.ai)"
date: "23 December 2026 · v2 · doi: 10.5281/zenodo.25571820 · Preprint, not peer reviewed"
fontsize: 11pt
geometry: margin=1in
colorlinks: true
linkcolor: black
urlcolor: blue
header-includes:
 - \usepackage{microtype}
 - \usepackage{tikz}
 - \setlength{\emergencystretch}{3em}
 - \newcommand{\K}{\mathbb K}
 - \newcommand{\rk}{\operatorname{rank}}
 - \newcommand{\col}{\operatorname{col}}
---

## Abstract

For a space $W$ of matrices over a field $\K$, let $R(W)$ be the least dimension of a space spanned by rank-one matrices that contains $W$. This is the rank of any three-tensor whose slices span $W$. Fix a minimum such cover of a direct sum $W=W_L\oplus W_R$ and a basis of rank-one matrices adapted to the two blocks, as in Buczyński, Postinghel and Rupniewski. Deleting a basis element $v\in W_L$ that lies in the diagonal block of $W_L$ (one-element digestion) removes one dimension from $W_L$. The joint rank can then fall by at most one. We prove that over every field it can stay the same (Theorem 1). For every $b$ there is one pair, with all such basis elements already in their own summands, for which at least $b$ separate deletions leave the joint rank unchanged. The same pair has rank gap at least $b$. In the simultaneous version, which removes every such element at once, the rank formula fails by at least $b$ for every minimum cover and every adapted basis (Corollary 2). These statements contradict the rank formulas in Lemma 6.3.3(i) and Corollary 6.3.5(iv) of arXiv:2209.11040v1 and Lemma 4.15(i) of arXiv:1902.06582v2, as written there. The step that fails is the inclusion of the digested pair in the span of the remaining basis; in the one-element version it is the unchanged opposite summand that leaves that span. The one-element formula was used in the proofs of the excess bound of Li (arXiv:2611.04502v1, Theorem 3.1) and of its all-field extension in our earlier record. We give a proof without deletion. Let $e$ be the smaller of the two rank excesses, where the rank excess is the rank minus the largest flattening rank. Over every field the rank saved by the direct sum is at most $\max\{0,e-1-\lceil\sqrt{e+1}\rceil\}$ (Theorem 3). This improves Li's control function for every $e\ge9$ and keeps additivity through excess four and rank eight. We also show that the largest value of $R(U)-\dim U$ over subspaces $U$ of $n\times n$ matrices is $n^2-\Theta(n^{3/2})$, with constants independent of the field (Theorem 4). Consequently the saving is at most $e-\lceil\sqrt e+e^{1/4}/(2\sqrt2)-1\rceil$ when it is positive (Corollary 5). At $e=10^6$ the three bounds are $999{,}000$, $998{,}998$ and $998{,}989$. The construction for Theorem 1 combines a shifted grid with parameter counting and auxiliary private spaces. The upper bounds use two projection kernels and a reflexivity criterion due essentially to Azoff, in the form given by Meshulam and Šemrl. All proofs are on paper. Two programs check small models and the integer arithmetic exactly. This preprint has not been peer reviewed.

## 1. Introduction and prior work

A three-tensor $T\in A\otimes B\otimes C$ over a field $\K$ has rank $R(T)$, the least number of products $a\otimes b\otimes c$ with sum $T$. Strassen asked whether rank is additive on direct sums with disjoint factor spaces; Shitov showed that it is not (both as described in [1, §1], which cites [6, p. 194, §4] and [5]). The quantity
$$
 \Delta(T_1,T_2)=R(T_1)+R(T_2)-R(T_1\oplus T_2)
$$
is the number of products saved by computing the two tensors together. We call it the gap.

**Slice spaces and covers.** Slicing $T$ along $A$ gives a space $W=T(A^*)\subseteq B\otimes C$ of matrices. For a space $W$ of matrices let $R(W)$ be the least dimension of a space spanned by rank-one matrices that contains $W$; such a space of that dimension is a *minimum cover*. Then $R(T)=R(T(A^*))$: a product decomposition gives a cover spanned by its matrix parts, and expressing the slices in a basis of rank-one matrices of a cover gives a decomposition [1, Lemma 2.9]. This works for dependent slices as well. A direct sum of tensors gives the direct sum $W_L\oplus W_R\subseteq(X_L\oplus X_R)\otimes(Y_L\oplus Y_R)$ of slice spaces, with disjoint copies of both matrix factors.

**Repletion and digestion.** Buczyński, Postinghel and Rupniewski [1, §4] fix a minimum cover $V$ of $W=W_L\oplus W_R$ and a basis $\mathcal B$ of $V$ of rank-one matrices. They sort a rank-one matrix $(x_L+x_R)\otimes(y_L+y_R)$ into seven classes according to which components vanish. Two classes consist of the *pure* matrices, those in the diagonal blocks $X_L\otimes Y_L$ or $X_R\otimes Y_R$, called Prime and Bis there. The basis is chosen with as many pure elements as possible, and then as many elements as possible of the four classes that leave the diagonal blocks in only one direction [1, Notation 4.3]. A pair is *replete* if each pure basis element lies in the summand of its own block [1, Definition 4.8]. *Digestion* replaces each summand by its intersection with the span of the basis elements other than its own pure class [1, Definition 4.13]. Rupniewski [2, §6.3] introduced the one-element version, which removes a single pure element $v$ from its own summand and keeps the other summand unchanged [2, Definition 6.3.1]. He states that the joint rank then falls by exactly one and that the remaining basis gives a minimum cover [2, Lemma 6.3.3(i) and Corollary 6.3.5(iv)]. The simultaneous statement is [1, Lemma 4.15(i)]. Both proofs use that the digested pair lies in the span of the remaining basis. In the one-element version [2] this inclusion needs the unchanged opposite summand to have zero coordinate on the deleted element. In the simultaneous version [1] it needs the left digested space to have zero coordinates on the right pure class Bis and the right digested space to have zero coordinates on the left pure class Prime; the definition imposes only zero coordinates on each summand's own pure class.

**What we prove.** Theorem 1 shows that the inclusion and the rank formula can both fail for a single deletion, over every field, even for a fully replete pair and for many deletions at once in a single basis. Corollary 2 shows that in the simultaneous version the formula can fail by any prescribed amount, for every minimum cover and every adapted basis of one pair. We do not decide whether digestion preserves failure of additivity, which is part (ii) of the cited lemmas. The proofs of part (ii) given in [1, 2] use the rank formula of part (i).

**Rank excess.** Write $d(T)$ for the largest of the three flattening ranks of $T$ and $e(T)=R(T)-d(T)$ for its rank excess. Li [3, Theorem 3.1] bounds the gap over $\mathbb R$ and $\mathbb C$ by a control function $c_{re}$ of the smaller excess $e$ [3, (3.2)]: $c_{re}(e)=0$ for $e\le4$, $e-4$ for $5\le e\le20$ and $e-\lceil(\sqrt{4e+1}-1)/2\rceil$ for $e\ge21$. Open Problem 8.1 of [3] asks whether the bounds in terms of excess can be improved. The proof of the constraint $\Delta\le e-4$ in [3, §4.2] reduces the pure terms by the one-element formula, cited there as Corollary 6.3.5 of Rupniewski's journal article [10]; we compare with the statement of the same number in [2]. Our earlier record [4, Theorem 9] extends Li's bound and the resulting additivity criteria to every field, and its proof (step 3) uses the same formula. Theorem 3 gives an argument that avoids deletion, over every field, with the stronger bound $\Delta\le\max\{0,e-1-\lceil\sqrt{e+1}\rceil\}$. It keeps all statements of [4, Theorem 9]. Theorem 4 determines the order of the auxiliary extremal function $F_{\K}(n)=\max_U(R(U)-\dim U)$ on $n\times n$ matrix spaces, and Corollary 5 deduces a correction of order $e^{1/4}$ beyond $\sqrt e$.

**Related work and methods.** Buczyński and Michałek [8, Theorem 1.1] determine the maximal rank of $n\times n\times n$ tensors up to $O(n^{3/2})$ over $\mathbb R$ and algebraically closed fields. Theorem 4 concerns a different quantity, rank minus dimension of the slice space, over every field. Its lower bound on $n^2-F_{\K}(n)$ uses the criterion, due essentially to Azoff [11] and stated in this form by Meshulam and Šemrl [7, Claim 3.1] as a variant of [11, Proposition 2.2], that a space of operators is reflexive if and only if its annihilator is spanned by rank-one matrices. The construction for Theorem 1 follows the framework of Shitov [5] of correcting a core tensor and adjoining rank-one slices on private auxiliary spaces, and the transposed grid of S. Li [9]; we replace the transposition by a shift. The projection inequalities of Section 7 rework the leakage estimates of [3, Proposition 4.2] and [1, Lemma 3.5].

**Search.** A dated search on 23 December 2026 covered arXiv, OpenAlex (including the works citing [1], [2] and [3], and the later works of their first authors), TheoremSearch, Zenodo, GitHub and the web, with the objects described in words as well as by name. The zbMATH Open interface was unavailable on that date. We found no statement of the failure in Theorem 1 or Corollary 2 and no bound equal to or stronger than Theorems 3 and 4 or Corollary 5. We have read the arXiv versions [1, 2] only; the journal version of [1] and the journal article [10] of Rupniewski, which has a different title, were not checked. This is not a claim of priority.

Figure 1 shows the mechanism of Theorem 1. Table 1 compares the statements with the cited results.

\begin{figure}[htbp]
\centering
\begin{tikzpicture}[font=\scriptsize]
\input{figures/fig1.tex}
\end{tikzpicture}
\caption{Schematic, not to scale (generated by \texttt{paper/figures/make\_figs.py}). (a) The slice spaces $W_L,W_R$ sit in the diagonal blocks. A pure basis element $v$ of the cover lies in the block of $W_L$, but a matrix $w\in W_R$ may need $v$ in its expansion. Deleting $v$ from $W_L$ then leaves a pair that the remaining basis does not cover. (b) In the proof of Theorem 1 the joint rank with all $D$ generators is at most $2D+N+2n$, and with none of them on the left it is at least $D+2(q+1)$. Each deletion lowers the rank by $0$ or $1$, so at least $B=2(q+1)-N-2n$ deletions leave it unchanged (Section 6).}
\end{figure}

| Source | Setting | Statement about the gap or the deletion step |
|---|---|---|
| [1, Lemma 4.15(i)], arXiv v2 | replete pair, all pure elements removed | $R(S)=R(W)-\mathrm{prime}-\mathrm{bis}$ |
| [2, Lemma 6.3.3(i), Cor. 6.3.5(iv)], arXiv v1 | one pure element removed | $R(S)=R(W)-1$ |
| Li [3, Theorem 3.1, (3.2)] | $\mathbb R$, $\mathbb C$; smaller excess $e$ | $\Delta\le c_{re}(e)$; at $e=21$: $16$; at $e=10^6$: $999{,}000$ |
| [4, Theorem 9] (our earlier record) | every field | $\Delta\le c_{re}(e)$; additive if $e\le4$, $\min\{d(T_1),d(T_2)\}\le3$, a rank $\le8$ or ranks sum $\le17$ |
| This paper, Theorem 1 | every field, fully replete pair | $R(S)=R(W)$ for $\ge b$ separate deletions; gap $\ge b$ |
| This paper, Corollary 2 | every field, all covers and bases | $R(S)\ge R(W)-\mathrm{prime}-\mathrm{bis}+b$ |
| This paper, Theorem 3 | every field | $\Delta\le\max\{0,e-1-\lceil\sqrt{e+1}\rceil\}$; at $e=21$: $15$; at $e=10^6$: $998{,}998$ |
| This paper, Theorem 4 | every field, $n\times n$ matrices | $n\sqrt{2h}-\tfrac n2-h\le n^2-F_{\K}(n)\le 2\sqrt2\,n^{3/2}+1$, $h=\lfloor\tfrac{n-1}4\rfloor$ |
| This paper, Corollary 5 | every field | $\Delta\le e-\lceil\sqrt e+\tfrac{e^{1/4}}{2\sqrt2}-1\rceil$ if $\Delta>0$; at $e=10^6$: $998{,}989$ |

Table: The cited statements on digestion and on the gap at prescribed excess, and the statements of this paper. The numerical values are exact integers printed by \texttt{verify/check.py}.

## 2. Setting and results

Throughout, $\K$ is an arbitrary field, all spaces are finite dimensional and $R$ denotes rank over $\K$. For $W=W_L\oplus W_R$ fix a minimum cover $V$ and a basis $\mathcal B$ of rank-one matrices in $V$. We call $\mathcal B$ *adapted* if it first maximizes the number of pure elements and then the number of elements in the four one-sided classes, as in [1, Notation 4.3] and [2, Notation 6.1.2]. The pure matrices in $V$ of each block span a space determined by $V$. Any independent pure rank-one matrices of one block lying in $V$ extend to a basis of rank-one matrices of that span. Extending next by a maximal independent list from the four one-sided classes modulo both pure spans, and then by rank-one matrices of $V$, realizes both maxima. Thus an adapted basis may be required to contain any prescribed independent pure elements of $V$ in either block.

For a left pure $v\in\mathcal B$ with $v\in W_L$ (the pair is *replete with respect to* $v$), the *digested pair* is
$$
 S_L=W_L\cap\langle\mathcal B\mathbin{\backslash}\{v\}\rangle,\qquad S_R=W_R,\qquad S=S_L\oplus S_R,
$$
as in [2, Definition 6.3.1]. Then $S_L$ is a complement of $\K v$ in $W_L$, so
$$
 R(W)-1\le R(S)\le R(W).
$$
The remaining $R(W)-1$ basis elements span a space containing $S$ exactly when every element of $W_R$ has zero $v$-coordinate in $\mathcal B$. In that case $R(S)=R(W)-1$, as claimed in [2].

**Theorem 1.** Over every field $\K$ and for every integer $b\ge1$ there are a pair $W=W_L\oplus W_R$, a minimum cover and an adapted basis $\mathcal B$ such that every pure element of $\mathcal B$ lies in the summand of its block (full repletion), and at least $b$ distinct left pure elements $v\in\mathcal B$ satisfy, each separately,
$$
 R(S)=R(W),\qquad S\not\subseteq\langle\mathcal B\mathbin{\backslash}\{v\}\rangle .
 \tag{1}
$$
The pair can be chosen with $R(W_L)+R(W_R)-R(W)\ge b$. There are also identical summands $A\oplus A$ such that every minimum cover has an adapted basis in which at least $b$ left pure elements in the left copy of $A$ have nonzero coordinate on the right summand, and at least $b$ right pure elements have nonzero coordinate on the left summand. For such an element the remaining basis does not cover the digested pair. For identical summands we make no claim about the rank after one deletion.

**Corollary 2.** Over every field $\K$ and for every integer $b\ge1$ there is a pair $W=W_L\oplus W_R$ such that, for every minimum cover of $W$ in the given ambient blocks and every adapted basis, $W$ is replete and the digested pair $S$ of [1, Definition 4.13] satisfies
$$
 R(S)\ \ge\ R(W)-\mathrm{prime}-\mathrm{bis}+b ,
$$
where $\mathrm{prime}$ and $\mathrm{bis}$ are the numbers of left and right pure basis elements.

**Theorem 3.** For three-tensors $T_1,T_2$ over any field let $e=\min\{e(T_1),e(T_2)\}$ and $\Delta=R(T_1)+R(T_2)-R(T_1\oplus T_2)$. Then
$$
 \Delta\le\max\{0,\ e-1-\lceil\sqrt{e+1}\rceil\}.
 \tag{2}
$$
If $\Delta>0$ then $k=e-\Delta$ satisfies $k\ge4$ and $\Delta\le k(k-3)$. In particular the rank is additive if $e\le4$, if one of the tensors has all three flattening ranks at most three, if one of the tensors has rank at most eight, or if the two ranks sum to at most seventeen.

For a field $\K$ and $n\ge1$ put
$$
 F_{\K}(n)=\max_{U\subseteq\K^{n\times n}}\bigl(R(U)-\dim U\bigr),
$$
the maximum over linear subspaces. It exists since the values are integers between $0$ and $n^2$.

**Theorem 4.** For every field $\K$ and $n\ge1$, with $h=\lfloor(n-1)/4\rfloor$,
$$
 n\sqrt{2h}-\frac n2-h\ \le\ n^2-F_{\K}(n)\ \le\ 2\sqrt2\,n^{3/2}+1 .
 \tag{3}
$$
In particular $n^2-F_{\K}(n)$ has order $n^{3/2}$ with constants independent of $\K$.

**Corollary 5.** In the setting of Theorem 3, if $\Delta>0$ then
$$
 e-\Delta\ \ge\ \max\left\{1+\lceil\sqrt{e+1}\rceil,\ \left\lceil\sqrt e+\frac{e^{1/4}}{2\sqrt2}-1\right\rceil\right\}.
 \tag{4}
$$
Thus $\Delta\le e-\sqrt e-e^{1/4}/(2\sqrt2)+1$ whenever $\Delta>0$.

**Consequences for earlier proofs.** Theorem 1 shows that the one-element formula cannot be used as stated in [3, §4.2] or in step 3 of the proof of [4, Theorem 9]. Theorem 3 gives the conclusions of [3, Theorem 3.1] over $\mathbb R$ and $\mathbb C$ in a stronger form, and all conclusions of [4, Theorem 9] over every field, without that step. The bound (2) is strictly smaller than $c_{re}(e)$ for every $e\ge9$: for $9\le e\le20$ it is at most $e-5$, and for $e\ge21$, $\lceil(\sqrt{4e+1}-1)/2\rceil\le\lceil\sqrt{e+1}\rceil$. For example it is $15$ against $16$ at $e=21$. The difference between Corollary 5 and [3, (3.2)] grows without bound, since $\lceil(\sqrt{4e+1}-1)/2\rceil\le\sqrt e+1$. Figure 2 shows the three bounds.

\begin{figure}[htbp]
\centering
\begin{tikzpicture}[font=\scriptsize]
\input{figures/fig2.tex}
\end{tikzpicture}
\caption{The least unsaved part $k_{\min}(e)=e-(\text{bound on }\Delta)$ minus $\sqrt e$, for sample values of the smaller excess $e$ on a logarithmic axis: Li's control function [3, (3.2)] (dashed, circles), Theorem 3 (dotted, squares) and Corollary 5 (solid, triangles). The values of $k_{\min}$ are exact integers computed by \texttt{paper/figures/make\_figs.py}; only the subtraction of $\sqrt e$ is in floating point. Larger is a stronger bound. At $e=10^6$ the values of $k_{\min}$ are $1000$, $1002$ and $1011$.}
\end{figure}

**Map of the proofs.** Table 2 lists the lemmas and where they are used.

| Statement | Content | Proved in | Used for |
|---|---|---|---|
| Lemma 6 | a core resisting corrections on four spaces | §4 | Lemma 7 |
| Lemma 7 | triangular lower bound $2(q+1)$ | §4 | Lemma 9 |
| Lemma 8 | auxiliary matrices with a label property | Appendix A | Lemma 9 |
| Lemma 9 | rank-one generators preserve the triangular bound | §5 | Lemma 10 |
| Lemma 10 | the two endpoint inequalities (9), (10) | §6 | Theorem 1, Corollary 2 |
| Lemma 11 | two projection kernels and inequality (12) | §7 | Theorem 3, Corollary 5 |
| Lemma 12 | rectangle bound (13) | §7 | Theorem 3 |
| Lemma 13 | reflexivity criterion [7, Claim 3.1] | §8 | Lemma 14 |
| Lemma 14 | many simultaneous constraints | §8 | Theorem 4 |

Table: Proof map. Theorem 4 and Theorem 3 together give Corollary 5.

## 3. Two elementary tools

**Elimination (E).** Let a tensor $P$ have a factor $X\oplus U$ and suppose that the projection of $P$ to $U$ has flattening rank $t$ on that factor. In any decomposition of $P$ with $r$ products the $U$-components of the products in that factor span a space of dimension at least $t$. Choose $t$ products whose $U$-components are independent and a linear map $X\oplus U\to X$ that fixes $X$ and sends each chosen $U$-component to the negative of the $X$-component of the same product. It kills the chosen products, so the image of $P$ has rank at most $r-t$. Inclusion of factor spaces preserves rank, since the projection back is a left inverse.

**Parameter count over infinite fields (P).** A finite union of images of rational maps $\K^{c}\dashrightarrow\K^{d}$ with $c<d$ does not cover $\K^d$ when $\K$ is infinite. Indeed write the coordinates of one map over a common denominator $g$. The products of at most $D$ coordinates, multiplied by $g^D$, lie in the space of polynomials of degree at most $c_0D$ in $c$ variables for a fixed $c_0$. Their number $\binom{D+d}{d}$ exceeds $\binom{c_0D+c}{c}$ for large $D$, so a nonzero polynomial vanishes on the image. The product of these polynomials over the finitely many maps is nonzero, and a nonzero polynomial does not vanish identically on $\K^d$. Further proper zero sets may be excluded in the same way.

## 4. A core that resists triangular corrections

Fix an even integer $m\ge64$ and put
$$
 n=m^2,\quad N=n^2,\quad p=m^3,\quad h=p/2,\quad q=N-20p,\quad B=2(q+1)-N-2n .
 \tag{5}
$$
Then $B=N-40p-2n+2$ is positive and unbounded in $m$; at $m=64$, $B=6{,}283{,}266$. Let $X=Y=\K^n$, $Z=\K^p$ and $M=X\otimes Y$, with matrix units $E_i$ indexed by $i=(a,b)$ modulo $n$. Put
$$
 \pi(a,b)=(b,a+1),\qquad PE_i=E_{\pi i}.
$$
Since $\pi^2$ adds one to both indices and $n$ is even, $\pi$ has $n/2$ cycles of length $2n$. A core is an $N\times p$ array $C$ whose columns are matrices in $M$ and whose rows are vectors $c_i\in Z$. Put
$$
 W_0=\col(PC)+\col(P^{-1}C),\qquad D(C,H,G)=C+PCH+P^{-1}CG\quad(H,G\in\K^{p\times p}).
$$
These are exactly the arrays obtained from $C$ by adding columns from $W_0$. For two copies let $E$ be the span of at most $2N$ rank-one matrices in $(X_L\oplus X_R)\otimes(Y_L\oplus Y_R)$, and write $\rho_L,\rho_R$ for the projections to the diagonal blocks $M_L,M_R$, each identified with $M$.

**Lemma 6.** One can choose $C$ such that for every such $E$ and all $H,G$, each of the four spaces
$$
 E\cap M_L,\quad E\cap M_R,\quad\rho_L E,\quad\rho_R E
$$
that contains the columns of $D(C,H,G)$ has dimension at least $q+1$.

*Proof.* Given $H,G$ choose $U\in\K^{p\times h}$ of column rank $h$ as follows: if $\rk H\ge h$, choose it so that $HU$ has column rank $h$; otherwise choose its columns in $\ker H$, which is possible since $p=2h$. The linear map
$$
 C\longmapsto D(C,H,G)\,U=CU+PC(HU)+P^{-1}C(GU)
$$
has rank at least $h(N-n)$. To see this, number the sites of each cycle $0,\dots,2n-1$ in the forward direction of $\pi$ and keep only the output rows at sites $1,\dots,2n-2$. The output at site $i$ involves the rows of $C$ at sites $i-1,i,i+1$. Its earliest input is at site $i-1$ with coefficient $HU$ if $HU$ has full column rank, and at site $i$ with coefficient $U$ otherwise ($HU=0$ in that case). The earliest site strictly increases along the kept equations, and its coefficient matrix gives $h$ independent linear forms. In a linear relation among the kept forms, the equation with the earliest site carrying a nonzero coefficient gives a contradiction. Different cycles involve disjoint rows.

Suppose some choice of $E$ and $H,G$ violates the lemma for one of the four spaces, call it $A_0$, with $\dim A_0\le q$. List $2N$ rank-one matrices spanning $E$, padding with zeros; this uses at most $2N\cdot4n=8nN$ scalar entries, and $A_0$ is determined by the list. Add the three $p\times h$ matrices $U,V_1=HU,V_2=GU$, using $3ph$ parameters. We let the triple $(U,V_1,V_2)$ range over all triples of the selected type, that is, $U$ of full column rank and $V_1$ either of full column rank or zero; there are at most $f^{3ph}$ of them over a field with $f$ elements, and the fibre bound below is used only for these triples (for an arbitrary triple, such as $U=0$, it can fail). The $h$ columns of $DU$ lie in $A_0$ and cost at most $qh$ parameters in a basis of $A_0$. Given them, the linear system for $C$, whose rank is at least $h(N-n)$ by the previous paragraph, leaves at most $Np-h(N-n)$ free entries. The deficit against $Np$ is
$$
 h(N-n-q-3p)-8nN=\frac{p(p-n)}2>2.
 \tag{6}
$$
Over a finite field with $f$ elements the bad cores therefore form a proportion at most $4f^{-p(p-n)/2}<1$ of all cores. Over an infinite field use the same parametrizations, with the same restriction to triples of the selected type, in finitely many rational charts. A basis of a projection or of an intersection of spans is obtained by choosing nonzero pivot minors; for the intersection with a diagonal block, take the kernel of the list projected to the other blocks and map it back. The linear system for $C$ is inverted on a nonsingular minor. Each chart has fewer than $Np$ parameters, so (P) gives a core outside all bad sets. $\square$

Use the core of Lemma 6. Take two diagonal copies $C_L,C_R$ with outputs in $Z_L,Z_R$ and add arbitrary corrections in
$$
 \bigl(W_{0,L}\otimes(Z_L\oplus Z_R)\bigr)+\bigl(W_{0,R}\otimes Z_R\bigr).
 \tag{7}
$$
We call such a tensor a *triangular correction* of the two copies.

**Lemma 7.** Every triangular correction of the two copies has rank at least $2(q+1)$, and so does every correction with $L$ and $R$ exchanged. Every correction of one copy by $W_0$ has rank at least $q+1$.

*Proof.* Take a decomposition of length $r\le2N$, and let $E$ be the span of its matrix parts. The slices on the output $Z_L$ lie in $M_L$ and have the form $D_L$, so $\dim(E\cap M_L)\ge q+1$ by Lemma 6. The slices on $Z_R$ project under $\rho_R$ to a $D_R$, so $\dim\rho_R E\ge q+1$. The first space lies in the kernel of $\rho_R$ restricted to $E$, so $r\ge\dim E\ge2(q+1)$. A decomposition longer than $2N$ already satisfies the bound. The exchanged case is symmetric. For one copy corrected by $W_0$, place it in the left block; the span $E$ of the matrix parts of a decomposition of length at most $2N$ satisfies $\dim(E\cap M_L)\ge q+1$ by Lemma 6. $\square$

## 5. Adjoining rank-one generators

We use auxiliary matrices from the following lemma, proved in Appendix A. A flattening of a tensor on one factor is the matrix with that factor as row index and the other two combined as column index.

**Lemma 8.** Let $n\ge80$ be even and $a=5n$. Over every field there are vectors $b_1,\dots,b_{2a}$ and $d_1,\dots,d_{2a}$ in $\K^a$ with $\sum_ib_i\otimes d_i=0$ and $\langle d_i\rangle=\K^a$, such that the following holds. For any vectors $w_i$ in a finite-dimensional space $Z$, if the flattening on the first factor of $\sum_ib_i\otimes d_i\otimes w_i$ has rank $t<n$, then all but at most $t$ of the $w_i$ are equal.

For each matrix $M_0$ in a basis of $W_0$ choose a decomposition $M_0=\sum_{j=1}^lx_j\otimes y_j$ with $l\le n$. Give $M_0$ two private input spaces $U_{M_0}\subseteq\widehat X$ and $V_{M_0}\subseteq\widehat Y$ of dimension $a=5n$, place the vectors of Lemma 8 there, and choose independent $r_j=\sum_i\lambda_{ji}d_i\in V_{M_0}$, which is possible because the $d_i$ span. Let $J$ be the span, over the basis of $W_0$, of the rank-one matrices
$$
 x_j\otimes(y_j+r_j),\qquad\Bigl(b_i-\sum_j\lambda_{ji}x_j\Bigr)\otimes d_i .
 \tag{8}
$$
Their sum is $M_0$, since $\sum_ib_i\otimes d_i=0$. Hence $J\supseteq W_0$, and $J$ has a basis $F_1,\dots,F_D$ of rank-one matrices with $D\le11n\dim W_0\le22np$. All original spaces are embedded by zero padding, which preserves rank. Use disjoint copies of this construction in the two blocks.

**Lemma 9.** Lemma 7 holds with $J$ in place of $W_0$, in both orientations.

*Proof.* Take a correction of rank $r$ of the two copies with corrections in $J$ of the triangular type (7). Express every correction through (8) with labels $\alpha_j,w_i$ in the output space allowed in its block. The flattening on the first input projected to the sum of all private spaces $U_{M_0}$, over both blocks, has rank $\sum t_{M_0}$, where $t_{M_0}$ is the first-factor flattening rank of $\sum_ib_i\otimes d_i\otimes w_i$ for that matrix. This holds because the corresponding row spaces lie in the disjoint subspaces $V_{M_0}\otimes(Z_L\oplus Z_R)$. Apply (E) on the first input, fixing $X_L\oplus X_R$; the rank becomes at most $r-\sum t_{M_0}$. The images $\tilde b_i$ of the $b_i$ may meet both blocks, but $\sum_i\tilde b_i\otimes d_i=0$ still holds for each matrix.

On the second input fix $Y_L\oplus Y_R$ and act separately on each private space. If $t_{M_0}\ge n$, send $V_{M_0}$ to zero; what remains of (8) for this matrix has at most $l\le t_{M_0}$ products. If $t_{M_0}<n$, send $r_j$ to $-y_j$ and extend linearly; this kills the first group in (8). By Lemma 8 all but at most $t_{M_0}$ labels $w_i$ equal one value $w$, which is one of the labels and hence lies in the allowed output space. The constant part of the second group then becomes $M_0\otimes w$, since the terms with $\tilde b_i$ sum to zero and $-\sum_jx_j\otimes r_j$ is sent to $M_0$. The exceptions contribute at most $t_{M_0}$ products. Subtract all these remainder products, even those meeting both blocks. At total cost at most $r$ we obtain the original cores with corrections of type (7) in $W_0$, and Lemma 7 applies. Either orientation and the single copy work the same way. $\square$

## 6. The two endpoints and the proofs of Theorem 1 and Corollary 2

Let $A=J+\col(C)$ and let $\eta:A\to A/J$ be the quotient map. A *section space* is the image of a linear right inverse of $\eta$.

**Lemma 10.** We have
$$
 D+q+1\le R(A)\le D+N,\qquad R(A\oplus A)\le 2D+N+2n,
 \tag{9}
$$
and for every section space $S_0$,
$$
 R(S_0\oplus A)\ \ge\ D+2(q+1).
 \tag{10}
$$

*Proof.* The upper bound for $R(A)$ uses the $D$ generators and the $N$ matrix units. For the lower bound, take the tensor whose slices are the columns of $C$ and the $D$ matrices $F_j$ on fresh outputs. Projection to the fresh outputs has flattening rank $D$ by independence, so (E) leaves a correction of $C$ by $J$ at cost $D$, and Lemma 9 gives rank at least $q+1$ for it.

For the joint bound put $z_i=(c_i,c_{\pi i})\in Z_L\oplus Z_R$ and use
$$
\begin{aligned}
 &\sum_{a,b}(e_a^L+e_b^R)\otimes(e_b^L+e_{a+1}^R)\otimes z_{ab}\\
 &\quad-\sum_ae_a^L\otimes e_{a+1}^R\otimes\Bigl(\sum_bz_{ab}\Bigr)
 -\sum_be_b^R\otimes e_b^L\otimes\Bigl(\sum_az_{ab}\Bigr),
\end{aligned}
$$
where $e_a$ are standard basis vectors. Both mixed input blocks cancel. The left diagonal block has outputs $(C,P^{-1}C)$ and the right one $(PC,C)$, since output row $i$ on the right comes from $\pi^{-1}i$. The two unwanted arrays $P^{-1}C$ on $Z_R$ and $PC$ on $Z_L$ have their columns in $W_0\subseteq J$. Hence the $N+2n$ products above together with the $2D$ generators span a space containing both copies of $A$.

For (10), on the left use the columns of $C$ projected to $S_0$ along $J$. They span $S_0$ and differ from $C$ by columns of $J_L$, with outputs on $Z_L$ only. On the right use $C$ and the $D$ extra slices $F_j$ on fresh outputs, and eliminate the latter by (E). This can create right-input corrections with outputs on $Z_L$ or $Z_R$, while left-input corrections still have outputs on $Z_L$ only. This is the reversed orientation of Lemma 9, which gives $2(q+1)$ after the $D$ eliminated products. No independence of the columns of $C$ modulo $J$ is needed. $\square$

*Proof of Theorem 1.* For $I\subseteq\{1,\dots,D\}$ put $J_I=\langle F_i:i\in I\rangle$. Among all $I$ and subspaces $A_I\subseteq A$ with
$$
 A_I\cap J=J_I,\qquad\eta(A_I)=A/J,\qquad R(A_I\oplus A)\le|I|+D+N+2n,
 \tag{11}
$$
choose one with $|I|$ least; $A_I=A$ with $I$ everything is feasible by (9). Any such $A_I$ contains a section space, obtained by lifting a basis of $A/J$ into $A_I$. Hence (10) and (11) give $|I|\ge B$. Moreover $R(A_I)\ge|I|+q+1$: represent $A_I$ by the section lifts and the $|I|$ independent extra generators, eliminate the latter by (E), and apply Lemma 9 to the remaining correction of $C$. With (9) the gap of the pair $(A_I,A)$ is at least $|I|+q+1+D+q+1-(|I|+D+N+2n)=B$.

Fix a minimum cover of $A_I\oplus A$ and an adapted basis containing the $|I|$ retained left generators and the $D$ right generators. For $i\in I$ digest $v=F_i$ on the left. The new left space is a complement of $\K v$ in $A_I$ that contains the other retained generators. Its intersection with $J$ is $J_{I\mathbin{\backslash}\{i\}}$, and its image under $\eta$ is unchanged. If the joint rank fell by one, (11) would hold with one fewer index, contradicting minimality. So the joint rank stays the same, for each $i\in I$, in one fixed pair and basis.

Now enlarge both summands by all pure elements of this basis lying in their own blocks. The fixed minimum cover still contains the enlarged pair, so the joint rank is unchanged, and the basis stays adapted because the classes are determined by the cover and the blocks. The separate ranks cannot decrease, so the gap is still at least $B$. For each retained $v$ the new digested pair contains the old one, so its joint rank is still $R(W)$. In particular the remaining $R(W)-1$ basis elements do not span a space containing it. This proves (1) for a fully replete pair, for at least $B$ elements at once.

For identical summands take $A\oplus A$ and any minimum cover, with an adapted basis containing all $2D$ generators. Expand the two diagonal cores in this basis and remove the contributions of the $2D$ generators. By (9) the remainder has rank at most $N+2n$. Add back only the terms from the right generators whose output is projected to $Z_L$; let $a_R$ be the number of such nonzero terms. The result differs from the two cores by left corrections on either output and right corrections on the right output, so Lemma 9 gives $N+2n+a_R\ge2(q+1)$. Thus at least $B$ right generators have nonzero coordinate on the left core slices, and by symmetry at least $B$ left generators have nonzero coordinate on the right. Choosing $m$ with $B\ge b$ completes the proof. $\square$

Starting from $A\oplus A$ and digesting the $D$ left generators one at a time, each time choosing an adapted basis of a minimum cover that contains the remaining left generators, each step keeps the quotient image and lowers the intersection with $J$ by one dimension. After $D$ steps the left space is a section space, so by (9) and (10) the total drop is at most $D-B$. Since each drop is $0$ or $1$, at least $B$ steps preserve the rank; at $m=64$ this is $6{,}283{,}266$ steps. This is the count shown in Figure 1(b).

*Proof of Corollary 2.* Take $m$ with $B\ge b$ and $A$, $F_1,\dots,F_D$ as above. In the fixed ambient blocks choose a pair $W_L\supseteq A_L$, $W_R\supseteq A_R$ with $R(W_L\oplus W_R)=R(A\oplus A)$ and $\dim W_L+\dim W_R$ as large as possible; the dimensions are bounded, and $A\oplus A$ is allowed. For any minimum cover of $W$, every pure element of the cover in either block lies in the summand of its block; otherwise adjoining it would keep the joint rank and increase the dimension sum. So $W$ is replete for every minimum cover.

Fix a minimum cover and an adapted basis. By maximality in the choice of basis the two pure sublists span all pure matrices of the cover in their blocks; call these spans $P_L,P_R$, of dimensions $p_L=\mathrm{prime}$ and $p_R=\mathrm{bis}$. Replace the two pure sublists by bases of rank-one matrices of the same spaces that contain the $D$ generators of $J$ in each block; this is possible since $J_L\subseteq A_L\subseteq W_L$ and the generators are pure. The basis stays adapted, and both digested spaces are unchanged because the spans of the other elements are unchanged. Now $W_i=S_i\oplus P_i$ by coordinates. Let $P_L^0$ be the span of the left pure basis elements other than the $D$ generators. Restore $P_L^0$ on the left and all of $P_R$ on the right, using at most $p_L-D+p_R$ further rank-one matrices. The restored right space is $W_R\supseteq A_R$. The restored left space is the subspace of $W_L$ with zero coordinates on the $D$ designated generators; its intersection with $A_L$ is a section space for $A_L/J_L$, because subtracting the designated coordinates from an element of $A_L$ stays in $A_L$, represents the same class and vanishes on $J_L$ only at zero. By monotonicity under inclusion, (10) and (9),
$$
 R(S)+p_L-D+p_R\ \ge\ D+2(q+1),\qquad R(W)=R(A\oplus A)\le2D+N+2n .
$$
Subtracting gives $R(S)\ge R(W)-p_L-p_R+B$. $\square$

The assertion in [1, Lemma 4.15(i)] that $S_L$ and $S_R$ contain no rank-one matrices does hold here: such a matrix would be a pure element of the cover in its own block, hence in $P_i$, while $P_i\cap S_i=0$.

## 7. A bound without deletion

We now prove Theorem 3. Let $T_1,T_2$ be nonzero (otherwise $\Delta=0$) and order them so that $e=e(T_1)$. Slice both tensors along a mode in which $T_1$ attains $d_1=d(T_1)$, obtaining $W_1\subseteq B_1\otimes C_1$ and $W_2\subseteq B_2\otimes C_2$ with $w=\dim W_1=d_1$. Let $r_2=R(T_2)$ and choose a minimum cover $V$ of $W_1\oplus W_2$. Its dimension is
$$
 r=r_2+w+k,\qquad k=e-\Delta,
$$
since $r=R(T_1)+r_2-\Delta=w+e+r_2-\Delta$. Fix a basis of $V$ of rank-one matrices $(x_1+x_2)\otimes(y_1+y_2)$, the indices marking the two blocks, and put
$$
 E=\langle x_1:y_2\ne0\rangle\subseteq B_1,\quad F=\langle y_1:x_2\ne0\rangle\subseteq C_1,\quad l=\dim E,\ u=\dim F .
$$
Let $K_C\subseteq V$ be the kernel of the projection to $(B_1\oplus B_2)\otimes C_2$ and $K_B\subseteq V$ the kernel of the projection to $B_2\otimes(C_1\oplus C_2)$. Write $\rho$ for the projection to $B_1\otimes C_1$.

**Lemma 11.** We have $W_1\subseteq K_C\cap K_B$, $\dim K_C\le w+k-l$ and $\dim K_B\le w+k-u$; in particular $l,u\le k$. Let $P$ be the span of $\rho(\beta)$ over the basis elements $\beta$ lying in $K_C$ or $K_B$. There is a space $U\subseteq E\otimes F$ with
$$
 e\ \le\ 2k-l-u+R(U)-\dim U .
 \tag{12}
$$
If $l\le1$ or $u\le1$ then $\Delta=0$.

*Proof.* The image of $V$ under the projection to $(B_1\oplus B_2)\otimes C_2$ has a basis chosen among the projected basis elements, which are rank-one. Contracting the $C_2$ factor shows that the $B_1$-components of this basis span $E$. Choose $l$ of its elements with independent $B_1$-components and retract the first factor onto $B_2$ by a map fixing $B_2$ that kills them, as in (E). The remaining elements still span a space containing $W_2$, which is fixed, so the image has dimension at least $r_2+l$. Hence $\dim K_C\le r-r_2-l=w+k-l$. The bound for $K_B$ is the transpose. Both kernels contain $W_1$, so $w\le w+k-l$.

The basis elements outside $K_C\cup K_B$ have $y_2\ne0$ and $x_2\ne0$, so their images under $\rho$ lie in $E\otimes F$. Choose elements of $W_1$ representing a basis of $(W_1+P)/P$ and subtract from each the contributions of the basis elements in $K_C\cup K_B$; what remains lies in $E\otimes F$, and we let $U$ be the span of these remainders. Then $W_1+P=P\oplus U$ as vector spaces (internal sum). Since $W_1+P\subseteq\rho(K_C+K_B)$ and $P$ is spanned by rank-one matrices,
$$
\begin{aligned}
 w+e=R(T_1)=R(W_1)&\le\dim P+R(U)\le\dim(K_C+K_B)-\dim U+R(U)\\
 &\le w+2k-l-u-\dim U+R(U),
\end{aligned}
$$
using $\dim(K_C+K_B)\le\dim K_C+\dim K_B-\dim(K_C\cap K_B)\le 2(w+k)-l-u-w$. This is (12).

If $l\le1$, let $P_C$ be the span of $\rho(\beta)$ over the basis elements in $K_C$. All other images under $\rho$ lie in $E\otimes C_1$, a space of matrices of rank at most one. Subtracting from generators of $W_1$ the contributions of the elements of $K_C$ shows that $W_1+P_C$ is spanned by $P_C$ and matrices of rank at most one in $W_1+P_C$. So $R(W_1)\le\dim(W_1+P_C)\le\dim\rho K_C\le w+k$, that is $e\le k$ and $\Delta=0$. The case $u\le1$ is the transpose. $\square$

**Lemma 12.** For an $l\times u$ matrix space $U$ with $s=\dim U$,
$$
 R(U)-s\le(l-1)(u-1),
 \tag{13}
$$
and the right side can be lowered by one if $l=u=3$ or $\min(l,u)\ge4$.

*Proof.* The zero space is immediate. Otherwise permute rows and columns so that some element of $U$ has a nonzero top-left entry, normalize it to one, and add it to a basis of the kernel of that entry, so that every basis element has top-left entry one. Subtract from each basis element the outer product of its first column and first row. The remainders lie in the $(l-1)\times(u-1)$ rectangle, which is spanned by $(l-1)(u-1)$ matrix units, and the $s$ outer products have rank one. This gives (13).

Let $l,u\ge4$. If $s\ge(l-1)(u-1)$ then $R(U)-s\le lu-s\le l+u-1\le(l-1)(u-1)-1$. Otherwise the $s$ remainders lie in a proper subspace of the rectangle, hence in a hyperplane, and every hyperplane of a matrix space is spanned by rank-one matrices. For the latter, bring the normal by row and column operations to diagonal form with ones in the first $t$ diagonal places and zeros elsewhere. The off-diagonal units and the diagonal units beyond $t$ lie in the hyperplane, and so do $(e_1+e_j)\otimes(e_1-e_j)$ for $2\le j\le t$; together with the off-diagonal units these give the diagonal differences $E_{11}-E_{jj}$, in every characteristic. For $l=u=3$, apply [4, Theorem 6], which gives $R\le a+3$ for every $a\times3\times3$ tensor over every field, to the tensor whose $s$ slices are a basis of $U$: $R(U)\le s+3$. $\square$

*Proof of Theorem 3.* Suppose $\Delta>0$. By Lemma 11, $l,u\ge2$, and (12) with Lemma 12 gives
$$
 \Delta=e-k\le k-l-u+R(U)-\dim U\le k-3+(l-2)(u-2),
$$
with the right side lowered by one if $l=u=3$ or $\min(l,u)\ge4$. If $k=2$ then $l=u=2$ and $\Delta\le-1$. If $k=3$ the right side is at most $0$ except at $l=u=3$, where it is $1$ before the lowering and $0$ after it. So $k\ge4$. For $k\ge4$ the largest unlowered value is $k^2-3k+1$, attained only at $l=u=k$, where the lowering applies; every other pair gives at most $(k-1)(k-3)$. Hence $\Delta\le k(k-3)$, and $e=\Delta+k\le(k-1)^2-1$, so $k\ge1+\sqrt{e+1}$ and $k\ge1+\lceil\sqrt{e+1}\rceil$. This is (2). When $e\le4$ the right side of (2) is zero. A tensor with all flattening ranks at most three is a $d\times3\times3$ tensor in its actual supports, so $R\le d+3$ by [4, Theorem 6] and its excess is at most three. A tensor of rank at most eight either has $d\ge4$, so excess at most four, or has all flattening ranks at most three; in the latter case it is a $d\times3\times3$ tensor in its actual supports, so $R\le d+3$ by [4, Theorem 6] and again $e\le4$. Ranks summing to at most seventeen force one rank to be at most eight. $\square$

At $e=21$ the bound (2) is $15$, against $16$ from [3, (3.2)]. The proof uses neither repletion nor digestion, nor additivity for a reduced pair. The quadratic constraint $\Delta\le(e-\Delta)^2$ of [3, (3.4)] is also recovered: $\Delta\le k(k-3)<k^2$.

## 8. The largest matrix-space excess

Pair $A\otimes B$ with $\operatorname{Hom}(A,B^*)$ by $\langle N,x\otimes y\rangle=(Nx)(y)$.

**Lemma 13.** A subspace $H\subseteq\operatorname{Hom}(A,B^*)$ has annihilator $H^\perp\subseteq A\otimes B$ spanned by rank-one tensors if and only if every linear $N:A\to B^*$ with $Nx\in Hx$ for all $x\in A$ lies in $H$.

This is the reflexivity criterion due essentially to Azoff [11], in the form of Meshulam and Šemrl [7, Claim 3.1], restated as we need it; we include the argument to make the field hypotheses explicit. *Proof.* A product $x\otimes y$ lies in $H^\perp$ exactly when $y$ annihilates $Hx$. A linear map $N$ annihilates all such products exactly when $Nx$ lies in the double annihilator of $Hx$, which is $Hx$, for every $x$. So the maps satisfying the local condition form the annihilator of the span of the rank-one elements of $H^\perp$. This equals $H$ exactly when that span is $H^\perp$, by finite dimensionality. $\square$

**Lemma 14.** Let $\dim A=r\ge1$, $\dim B=n\ge1$ and let $\mathcal L\subseteq\operatorname{Hom}(A,B^*)$ have dimension at least $rn/2$. Then $\mathcal L$ contains a subspace $H$ of dimension $h=\lfloor(n-1)/4\rfloor$ whose annihilator is spanned by rank-one tensors.

*Proof.* For $h=0$ take $H=0$. Otherwise put $d=\lceil n/2\rceil$, so $2h\le d-1$. If some nonzero $x$ has $\dim\mathcal Lx<d$, restrict to the maps vanishing at $x$ and factor them through $A/\K x$. The dimension drops by less than $n/2$, so the hypothesis holds with $r-1$. Dimension one is never removed, since evaluation at a generator would then be injective. Iterating gives a nonzero quotient $Q$ of $A$ and a space $L$ of maps on $Q$, all pulling back into $\mathcal L$, with $\dim Lx\ge d$ for all $0\ne x\in Q$. If a subspace of $L$ satisfies the condition of Lemma 13 on $Q$, its pullback satisfies it on $A$: a locally compatible map vanishes on the kernel of $A\to Q$ and descends.

If $\dim Q=1$ every subspace satisfies the condition, and $\dim L\ge d\ge h$. Otherwise fix $0\ne u\in Q$. We find $M_1,\dots,M_h\in L$ and a basis of $Q$ consisting of $u$ and further vectors $v$ such that for each such $v$ the $2h$ vectors
$$
 M_1u,\dots,M_hu,\ M_1v,\dots,M_hv
 \tag{14}
$$
are independent. Over a field with $f$ elements take the $M_i$ independent and uniform in $L$. For $v\notin\K u$ a fixed nonzero relation reads $\sum_iM_i(a_iu+b_iv)=0$; conditioning on all maps but one with a nonzero argument, its value is uniform on a space of dimension at least $d$, so the relation has probability at most $f^{-d}$. Hence (14) fails with probability at most $(f^{2h}-1)f^{-d}<1/2$. Some tuple is good for more than half of $Q\mathbin{\backslash}\K u$. These vectors and $u$ span $Q$, since a hyperplane through $u$ contains at most $f^{\dim Q-1}-f$ vectors outside $\K u$, at most half of them. Over an infinite field fix a basis extending $u$. For a fixed basis vector $v$ normalize one of the $2h$ coefficients of a relation to one; for fixed coefficients the system on $L^h$ has rank at least $d$. Choosing pivot minors, the bad tuples lie in finitely many rational images with at most $h\dim L-d+2h-1<h\dim L$ parameters, and (P) gives a tuple good for every basis vector.

Let $H=\langle M_1,\dots,M_h\rangle$; the list at $u$ shows $\dim H=h$. If $Nx\in Hx$ for all $x$, write $Nu$, $Nv$ and $N(u+v)$ as evaluations of combinations of the $M_i$. By linearity and (14) the three coefficient lists agree. As $u$ is fixed, one list works for the whole basis, so $N\in H$. $\square$

*Proof of Theorem 4.* Let $U\subseteq\K^{n\times n}$ have dimension $s$ and put $r=\max(1,\lceil2s/n\rceil)$. Divide the rows into $\lfloor n/r\rfloor$ blocks of $r$ rows and a remainder. In each block the projection of $U$ has dimension at most $s\le rn/2$, so its annihilator in $\operatorname{Hom}$ of the block has dimension at least $rn/2$. Lemma 14 gives $h$ independent constraints in that annihilator whose common kernel is spanned by rank-one matrices; so $rn-h$ rank-one matrices cover the projection. Use matrix units in the remaining rows and extend all rank-one matrices by zero. This gives $R(U)\le n^2-\lfloor n/r\rfloor h$, also when $r>n$. With $r\le(2s+n)/n$,
$$
\begin{aligned}
 n^2-R(U)+s&\ge s+\lfloor n/r\rfloor h\ge\Bigl(s+\frac n2\Bigr)+\frac{n^2h}{2(s+n/2)}-\frac n2-h\\
 &\ge n\sqrt{2h}-\frac n2-h ,
\end{aligned}
$$
using $\lfloor n/r\rfloor\ge n/r-1\ge n^2/(2s+n)-1$ and the arithmetic–geometric mean inequality. This is the lower bound in (3); it does not use additivity over blocks.

For the upper bound let $p=\lceil\sqrt2\,n^{3/2}\rceil$. Some $n\times n\times p$ tensor has rank at least $n^2p/(2n+p)$: a sum of $j$ products has at most $j(2n+p)$ free entries, so if $j(2n+p)<n^2p$ these sums do not cover all tensors, by counting over a finite field and by (P) over an infinite field. Its slice space $U$ along the last factor has dimension at most $p$, so
$$
 n^2-F_{\K}(n)\le n^2-R(U)+\dim U\le n^2-\frac{n^2p}{2n+p}+p=\frac{2n^3}{2n+p}+p\le\frac{2n^3}{p}+p\le2\sqrt2\,n^{3/2}+1. \qquad\square
$$

*Proof of Corollary 5.* Suppose $\Delta>0$ and put $k=e-\Delta$. Theorem 3 gives $k\ge4$ and the first term of (4). Lemma 11 gives (12) with $l,u\le k$. Put $t=2k-l-u$. Padding $U$ to a $k\times k$ space preserves $R(U)-\dim U$, and also $R(U)-\dim U\le lu\le(k-t/2)^2$. Hence
$$
 e\le t+\min\{F_{\K}(k),(k-t/2)^2\}.
 \tag{15}
$$
We show
$$
 e\le k^2-k\sqrt{k/2}+2k .
 \tag{16}
$$
If $t>k/2$, then $t\le2k$ and $(k-t/2)^2\le9k^2/16$, and $7k^2/16\ge k\sqrt{k/2}$ for $k\ge4$. If $k=4$ then Theorem 3 gives $e\le8$, which suffices. Otherwise $k\ge5$ and $t\le k/2$. With $h=\lfloor(k-1)/4\rfloor$ one has $0\le\sqrt{k/2}-\sqrt{2h}\le3/4$: for $5\le k\le7$, $h=1$, and for $k\ge8$ the radicands differ by at most $2$ while the roots sum to at least $2+\sqrt2$. By (3) and (15), using $h\le k/4$,
$$
 e\le\frac k2+k^2-k\sqrt{2h}+\frac k2+h\le k^2-k\sqrt{k/2}+2k .
$$
By concavity $\sqrt e\le k+(e-k^2)/(2k)$. Substituting (16) and using $\sqrt k\ge e^{1/4}$ (from $k\ge\sqrt e$, which follows from the first term of (4)) gives $k\ge\sqrt e+e^{1/4}/(2\sqrt2)-1$. Taking the ceiling proves (4). $\square$

Theorem 4 gives the order of $n^2-F_{\K}(n)$, an auxiliary matrix-space quantity. Corollary 5 is an upper bound on the gap; we do not determine the true second-order term of the largest gap at prescribed excess.

## 9. Verification

**Computational result 15.** The following exact checks pass. (i) In the model $p=2$, $h=1$ over $\mathbb F_2$ with $n\in\{2,4,6,8\}$, for all $256$ pairs $H,G$ per size, the interior equations in the proof of Lemma 6 are independent; and in a toy triangular model with $q=1$ (two clean diagonal blocks of dimension two, with all one-sided corrections over $\mathbb F_2$, $65{,}536$ cases) the corrected slices always span a space of dimension at least $4$, which bounds the rank below by $4$. This toy model illustrates the triangular structure of Lemma 7; it does not instantiate the parameters (5). (ii) For every even $m$ with $64\le m\le4096$ the deficit (6) equals $p(p-n)/2>2$ and $B>0$; at $m=64$ the deficit is $33{,}822{,}867{,}456$ and $B=6{,}283{,}266$. (iii) The three probability bounds of Appendix A hold exactly for every even $n$ with $80\le n\le300$ and for $n=4096$. (iv) In $\mathbb F_2^5$ the restoration identity of the proof of Corollary 2 holds in all $1{,}200$ cases. (v) Over $\mathbb F_2$ the largest $R(U)-\dim U$ is $1$ on $2\times2$ and $2$ on $2\times3$ matrix spaces, as in (13); every hyperplane of $2\times2$, $2\times3$, $3\times3$ and $3\times4$ binary matrices is spanned by rank-one matrices; the case analysis of the proof of Theorem 3 holds for $k\le100$. (vi) In the binary model of Lemma 14 with $A=\mathbb F_2^2$, all $20{,}160$ jointly independent pairs of maps to $\mathbb F_2^4$ give a rank-one-spanned annihilator of dimension $6$, and for each of the $715$ spaces of maps to $\mathbb F_2^3$ of dimension at least $4$, after at most one pruning step some nonzero map has a rank-one-spanned annihilator of dimension $5$. (vii) The block inequality of the proof of Theorem 4 holds for all $n<150$ and all $s$, inequality (16) follows from (15) and (3) for $5\le k\le1024$ and every $t$, and the inversion to (4) holds for every $e\le10^6$. (viii) For every $e\le20{,}000$ the bound of Corollary 5 is at most that of Theorem 3, which is at most $c_{re}(e)$, strictly for $e\ge9$; at $e=21$ the values are $16$, $15$, $15$ and at $e=10^6$ they are $999{,}000$, $998{,}998$, $998{,}989$.

*Proof.* The program `verify/check.py` performs these checks with integers and bit vectors and asserts each one. Square roots in (vii) and (viii) are bracketed by integer square roots of scaled integers, and the ceiling is decided exactly; the quantity in (4) is an integer only for $e=64j^4$, which is treated separately. $\square$

These checks test small instances and the arithmetic of the proofs. They do not compute any rank at the size of the construction of Theorem 1, and they do not replace the proofs for arbitrary fields. The program `verify/stress.py` recomputes the checks by other methods: determinants for the triangular model, shift operators over $\mathbb F_2$ and $\mathbb F_3$, the parameter counts without cancellation, ordered generators for the restoration, local assignments for the pair model, a ternary model, and the excess bounds by a separate exact test. It checks boundary cases, rejects 14 mutations of the main program and its own models, and checks that both programs refuse to run with Python optimization, which removes assertions.

To reproduce, unpack the archive and run from its top directory, with Python 3.10 or later and assertions enabled (standard library only):

    python3 verify/check.py
    python3 verify/stress.py

On an Apple M5 Max the recorded runs used about 3–5 s and 3–5 s of CPU (user) time, the latter including its subprocesses; the wall-clock (real) times in the logs depend on machine load. The logs are in `logs/`. The expected output of the first program ends with

\begingroup\scriptsize

    e=5: Li (3.2) 1, Theorem 3 1, Corollary 5 1
    e=9: Li (3.2) 5, Theorem 3 4, Corollary 5 4
    e=21: Li (3.2) 16, Theorem 3 15, Corollary 5 15
    e=100: Li (3.2) 90, Theorem 3 88, Corollary 5 88
    e=10000: Li (3.2) 9900, Theorem 3 9898, Corollary 5 9897
    e=1000000: Li (3.2) 999000, Theorem 3 998998, Corollary 5 998989
    All assertions passed.

\endgroup

and the second prints

\begingroup\scriptsize

    Independent recomputations agree: 65536 triangular minors, 256 and 6561 shift operators,
    4608 ordered restorations, 20160 local pair tests, 30000 excess bounds.
    Boundary cases checked; 2 out-of-range parameter choices fail as expected.
    Rejected 14 mutations; optimized execution refused.

\endgroup

## 10. Scope and limits

All theorems are proved on paper; there is no formal proof. The proofs were checked by AI referees and have not been peer reviewed. The weakest points for an outside reader are the parameter counts over infinite fields in Lemmas 6, 8 and 14 and the elimination argument of Lemma 9.

Theorem 1 and Corollary 2 are existence statements. The tensors are very large; at $m=64$ the core alone has $N=16{,}777{,}216$ rows, and no explicit coefficients are given. They contradict the rank formulas of the cited lemmas as stated in arXiv:2209.11040v1 and arXiv:1902.06582v2. We have not read the journal versions, including the Corollary 6.3.5 of [10] that [3] cites, and we do not decide whether the further results of [1] and [2] that use those lemmas hold. Theorem 1 does not decide part (ii) of the cited lemmas, Rupniewski's statement that repletion followed by digestion does not decrease the gap, or the rank after one deletion from identical summands.

Theorem 3 and Corollary 5 are upper bounds. We do not determine the largest gap at a given excess. The comparison with [3] concerns version 1 of that preprint. For $l=u=3$ the proof uses [4, Theorem 6], our earlier record, whose small-format arguments do not use deletion. The prose justification of [4, Lemma 4a] names the inverse transpose where the map $X\mapsto M^{\mathsf T}X$ is meant; the statement of that lemma holds, and Lemma 12 above proves the hyperplane fact it records in every format.

Theorem 4 concerns a different quantity from the maximal rank studied in [8]. The criterion of Azoff [11], in the form of [7], is used as Lemma 13, which we prove; we cite the author's version of [7] for the claim number. We have not read [11]; its proposition number and the attribution are taken from [7, §3]. The archive contains only original code, under the MIT license.

## 11. AI disclosure

Text and code were produced with substantial help from AI systems; the author directed the work.

## References

\raggedright

1. Jarosław Buczyński, Elisa Postinghel and Filip Rupniewski. *On Strassen's rank additivity for small three-way tensors*. 2019. [arXiv:1902.06582v2](https://arxiv.org/abs/1902.06582v2). Published in SIAM J. Matrix Anal. Appl., 2020, [doi:10.1137/19m1243099](https://doi.org/10.1137/19m1243099) (journal text not checked).
2. Filip Rupniewski. *Tensor rank of the direct sum of two copies of 2×2 matrix multiplication tensor is 14*. 2022. [arXiv:2209.11040v1](https://arxiv.org/abs/2209.11040v1).
3. Jianze Li. *Upper bounds on the Strassen CP rank gap and symmetric rank gap of third-order tensors*. 2026. [arXiv:2611.04502v1](https://arxiv.org/abs/2611.04502v1).
4. Aditya Reddy Pullagurla. *All-Field Strassen Rank Additivity through Excess 4 and Rank 8, Exact Binary Rank of* $\mathbb F_2[x]/(x^4)\times\mathbb F_2[x]/(x^4)$, *and Sharp Binary Waring Thresholds*. Zenodo, 2026. [doi:10.5281/zenodo.25188925](https://doi.org/10.5281/zenodo.25188925).
5. Yaroslav Shitov. *Counterexamples to Strassen's direct sum conjecture*. Acta Mathematica 222 (2019). [doi:10.4310/acta.2019.v222.n2.a3](https://doi.org/10.4310/acta.2019.v222.n2.a3). Preprint version, titled *A counterexample to Strassen's direct sum conjecture*: [arXiv:1712.08660v1](https://arxiv.org/abs/1712.08660v1).
6. Volker Strassen. *Vermeidung von Divisionen*. J. Reine Angew. Math. 264 (1973). [doi:10.1515/crll.1973.264.184](https://doi.org/10.1515/crll.1973.264.184). Cited as in [1, §1]; not read.
7. Roy Meshulam and Peter Šemrl. *Minimal rank and reflexivity of operator spaces*. Proc. Amer. Math. Soc. 135 (2007), 1839–1842, [doi:10.1090/s0002-9939-06-08671-0](https://doi.org/10.1090/s0002-9939-06-08671-0). Claim 3.1 read in the author's version, <https://users.fmf.uni-lj.si/semrl/zapiski/ms_revised1.pdf>.
8. Jarosław Buczyński and Mateusz Michałek. *The asymptotics of maximal rank of three-way tensors*. 2026. [arXiv:2611.34052v1](https://arxiv.org/abs/2611.34052v1).
9. Siyuan Li. *A counterexample to Strassen's direct sum conjecture over the binary field*. Preprint hexagonmath.org 2612.04423v1, <https://hexagonmath.org/pdf/2612.04423v1>.
10. Filip Rupniewski. *Strassen's rank additivity for small tensors, including tensors of rank less or equal 7*. Linear Algebra Appl. 698 (2024), [doi:10.1016/j.laa.2024.06.016](https://doi.org/10.1016/j.laa.2024.06.016). Not read; its numbering is taken from [3].
11. Edward A. Azoff. *On finite rank operators and preannihilators*. Mem. Amer. Math. Soc. 64 (1986), no. 357, [doi:10.1090/memo/0357](https://doi.org/10.1090/memo/0357). Not read; cited as in [7, §3].

## Appendix A. Proof of Lemma 8

The construction is the author's; it is included here so that the paper is self-contained. Let $s=\lfloor7n/5\rfloor$. For an $a\times a$ matrix $\mathsf A$ put
$$
 \mathsf B=[\,I\ \ \mathsf A\,],\qquad\mathsf D=[\,-\mathsf A^{\mathsf T}\ \ I\,],\qquad\mathsf B\mathsf D^{\mathsf T}=0,
$$
and let $b_i,d_i$ be the columns of $\mathsf B,\mathsf D$. Then $\sum_ib_i\otimes d_i=\mathsf B\mathsf D^{\mathsf T}=0$ and the $d_i$ span. We impose:

1. in $\mathsf B$ and in $\mathsf D$, any at most $n+7$ columns are independent;
2. in either matrix, any $k\le2s$ columns have rank at least $k-4$;
3. for scalar lists $u,v$ of length $a$, if $s$ rows and $s$ columns have $u_i\ne v_j$ throughout their rectangle, then the full matrix $(\mathsf A_{ij}(v_j-u_i))_{ij}$ has rank at least $n$.

*Finite fields.* Let $\K$ have $f$ elements and choose the entries of $\mathsf A$ independently and uniformly. For condition 1, a fixed nonzero relation among at most $n+7$ columns has nonzero coefficients on the random block (a relation supported on the identity block is trivial), so it holds with probability at most $f^{-a}$. With $f-1\le(f/2)^2$ and $2(n+7)\le a$, the failure probability for both matrices is at most
$$
 2f^{-a}\sum_{j=1}^{n+7}\binom{2a}{j}(f-1)^j\le2^{1-a}\sum_{j=0}^{n+7}\binom{2a}{j}<\frac14 .
 \tag{A.1}
$$
For the last inequality weight the binomial expansion by $8^{-j}$: the sum is at most $(9/8)^{10n}8^{n+7}$, and $n+7\le87n/80$ together with $9^{800}<2^{2536}$ makes this less than $2^{397n/80}\le2^{a-3}$. A failure of condition 2 gives five independent relations supported on one index set of size at most $2s$, whose restrictions to the random block are independent; each fixed list holds with probability $f^{-5a}$. Counting at most $2^{2a}$ supports and $f^{10s}$ lists, the failure probability for both matrices is at most
$$
 2\cdot2^{2a}f^{-5(a-2s)}\le2^{1-n}<\frac14 .
 \tag{A.2}
$$
For condition 3 fix the two lists and choose a qualifying rectangle, if any, without looking at $\mathsf A$. After scaling, its entries are independent and uniform. Rank below $n$ gives an $\epsilon$-dimensional subspace of the right kernel of the rectangle, $\epsilon=s-n+1$, with a basis normalized to the identity in $\epsilon$ pivot rows; there are at most $2^sf^{\epsilon(s-\epsilon)}$ choices, each imposing $s\epsilon$ independent equations. Including the $f^{2a}$ choices of lists, the failure probability is at most
$$
 2^sf^{2a-\epsilon^2}<\frac14 ,
 \tag{A.3}
$$
since $2a+s-\epsilon^2\le57n/5-4n^2/25\le-7n/5$ for $n\ge80$. The three bounds sum to less than one.

*Infinite fields.* Choose $\mathsf A$ with all square minors nonzero, finitely many nonzero polynomial conditions. Any $a$ columns of $\mathsf B$ or $\mathsf D$ then have nonzero determinant, by expansion along the identity columns, which gives conditions 1 and 2. For condition 3 fix a rectangle and kernel pivots as above. If the scaled rectangle has rank below $n$ with all differences nonzero, the kernel equations determine its $s\epsilon$ entries in the pivot columns from the other entries and the normalized kernel basis, and division by the differences recovers those entries of $\mathsf A$. With all $2a$ labels this uses at most $a^2-s\epsilon+\epsilon(s-\epsilon)+2a=a^2-\epsilon^2+2a<a^2$ parameters, so (P) applies.

*Scalar labels.* The flattening is $\mathsf B\operatorname{diag}(u,v)\mathsf D^{\mathsf T}=(\mathsf A_{ij}(v_j-u_i))_{ij}$. If its rank is below $n$, condition 3 excludes a rectangle of unequal labels. Some value occurs at least $s$ times among the $u_i$: otherwise take whole value classes on the left until at least $s$ entries are taken. They occupy at most $2s-2$ entries, leaving at least $s$ others since $a\ge3s$. Of the two disjoint sets of values so obtained, one occurs at most $a/2$ times on the right, and it yields a forbidden rectangle. A value occurring at least $s$ times on the left leaves at most $s-1$ exceptions on the right, and then at most $s-1$ on the left. Subtract that value from all labels, which does not change the matrix since $\mathsf B\mathsf D^{\mathsf T}=0$. Let $I$ be the support of the differences, $k=|I|\le2s-2$. The rank of $\mathsf B_I\operatorname{diag}\mathsf D_I^{\mathsf T}$ with nonzero diagonal is at least $\rk\mathsf B_I+\rk\mathsf D_I-k\ge k-8$ by condition 2. As it is at most $n-1$, $k\le n+7$, and condition 1 gives rank exactly $k$.

*Vector labels.* Every scalar contraction $\ell\in Z^*$ gives rank at most $t$, so by the scalar case $\ell(w_i)$ equals a majority value $c(\ell)$ for all but at most $t$ indices. For $\ell_1,\ell_2$ and $\ell_1+\ell_2$ there is a common index outside all three exception sets since $3t<2a$, so $c$ is additive; it is homogeneous by scaling. Hence $c(\ell)=\ell(w)$ for some $w\in Z$. Over a finite field a uniform functional detects each nonzero $w_i-w$ with probability $1-1/f\ge1/2$, and over an infinite field one can avoid the finitely many relevant hyperplanes, so at most $2t$ of the $w_i$ differ from $w$. Subtract $w$ and let $I$ be the set of exceptions, $k=|I|\le2t\le2s$. The flattening is $\mathsf B_I$ times the transpose of the matrix with columns $d_i\otimes(w_i-w)$, $i\in I$, which has rank at least $\rk\mathsf D_I$. As before $t\ge k-8$ gives $k\le n+7$, and then $t\ge k$ by condition 1. $\square$

## Changes in version 2

Version 1 (doi:10.5281/zenodo.25556156) stated that the verification programs run with Python 3.8 or later. They use `int.bit_count`, which was added in Python 3.10, so on Python 3.8 and 3.9 they stop with an error. Version 2 corrects the stated minimum in Section 9 to Python 3.10. The mathematics, the programs and the results they print are unchanged. The logs come from a fresh run, so the run times recorded in them differ slightly, and the CPU times quoted in Section 9 now read about 3–5 s instead of 4–5 s; nothing else differs apart from the version number, the DOI and this note.
