---
title: "A real tensor whose border rank stays unchanged after adding a rank-one summand"
author: "Aditya Reddy Pullagurla (decomposition.ai)"
date: "14 December 2026 · DOI 10.5281/zenodo.25573114 · Preprint, not peer reviewed"
fontsize: 11pt
geometry: margin=1in
colorlinks: true
linkcolor: black
urlcolor: blue
header-includes:
 - \usepackage{microtype}
 - \usepackage{tikz}
 - \setlength{\emergencystretch}{2em}
 - \newcommand{\R}{\mathbb R}
 - \newcommand{\C}{\mathbb C}
 - \newcommand{\F}{\mathbb F}
 - \newcommand{\br}{\underline{\mathrm R}}
 - \newcommand{\rank}{\mathrm R}
 - \newcommand{\one}{\mathbf 1}
 - \newcommand{\Span}{\operatorname{span}}
 - \newcommand{\diag}{\operatorname{diag}}
 - \newcommand{\cB}{\mathcal B}
 - \newcommand{\cC}{\mathcal C}
 - \newcommand{\cH}{\mathcal H}
 - \newcommand{\cD}{\mathcal D}
---

## Abstract

There is an integer tensor $T$ of format $20\times9\times9$ for which
$$
  \rank(T)=\br(T)=\br(T\oplus\one)=21
$$
over both $\R$ and $\C$. Here $\rank$ is tensor rank, $\br$ is border rank in the usual topology and $\one$ is a scalar summand. The construction uses polynomial interpolation at any $21$ distinct positive real nodes. It gives equivalent tensors under changes of bases exactly when the node sets differ by scaling. A direct sum of $k$ members of the family, possibly with different nodes, has ordinary rank $21k$ and border rank $20k+1$ for every $k\ge1$. The lower bound uses a classification of rank-one matrices by moments and an analysis of multiplication of functions after deleting a node. All proofs are on paper. The archive includes independent exact checks for the integer example. This preprint has not been peer reviewed.

## 1. The question and the results

Let $\F$ be $\R$ or $\C$. A product is an element $a\otimes b\otimes c$. The rank of a tensor is the least number of products summing to it. Its border rank is the least number of products whose sums approximate it arbitrarily well, using factors over $\F$. We use finite-dimensional spaces. A direct sum uses separate summands in each of the three slots. Write $\one$ for the tensor with single entry 1 in format $1\times1\times1$.

Projection shows that $\br(T\oplus\one)\ge\br(T)$. Adding one product gives an upper bound of $\br(T)+1$. The question attributed to Landsberg in Buczyński, Postinghel and Rupniewski [1, Problem 2] asks whether the increase by one is necessary. In Li [2, §2.3 and Open Problem 11.1] the complex question appears as a special case of additivity with an arbitrary Hankel summand. We will give examples valid simultaneously for real and complex border rank.

For a set $E$ of $21$ distinct positive real numbers let $T(E)$ be the tensor defined in Section 2.

**Theorem 1.** Over either $\R$ or $\C$,
$$
 \rank(T(E))=\br(T(E))=\br(T(E)\oplus\one)=21,\qquad
 \rank(T(E)\oplus\one)=21+1.
 \tag{1}
$$
The format of $T(E)$ is $20\times9\times9$. Integer nodes give integer coefficients. Rational nodes give an approximation in (1) by products with rational factors.

**Theorem 2.** For $k\ge1$ take any $k$ such sets $E_1,\dots,E_k$, allowing repetitions, and put $V=T(E_1)\oplus\cdots\oplus T(E_k)$. Then
$$
 \rank(V)=21k,\qquad \br(V)=20k+1.
 \tag{2}
$$
For every nonzero three-tensor $S$ over the same field,
$$
 \br(V\oplus S)\le 20k+\br(S)<\br(V)+\br(S).
 \tag{3}
$$
The left inequality is an equality if the first flattening rank of $S$ equals $\br(S)$. In particular $\br(V\oplus \one^{\oplus s})=20k+s$ for every integer $s\ge1$.

**Theorem 3.** Two tensors $T(E)$ and $T(E')$ are equivalent by invertible changes of bases in the three slots over $\F$ if and only if $E'=u E$ for some $u>0$.

Schönhage [4], as reviewed in [5, §2.4], constructed direct sums of border ranks $(n_1+1)(n_2+1)$ and $n_1n_2$ with joint border rank one above the former. The smaller summand can have border rank two. Our earlier paper [3] gives a complex tensor of format $27\times12\times12$, with rank $29$ and border rank $28$, whose border rank stays $28$ after the scalar extension. That construction uses complex characters. Here evaluation and coefficient extraction replace the two uses of the character table. The smaller format also allows the initial rank to equal border rank. For the proof of (2) we extend the argument of [3, §7] to different rectangular spaces with different left and right factors. We include the argument so that the present proofs can be checked independently.

The searches on 14 and 23 December 2026 included the two questions, real border rank, direct sums, rank-one and Hankel summands, and sums of copies. We checked arXiv, Zenodo, GitHub and the web. OpenAlex returned individual records and rate limited the initial citation queries. We make no claim of priority.

Figure 1 shows the exponent sets and the block layout of the slices of $T(E)\oplus\one$ defined in Section 2. Table 1 places Theorems 1 and 2 next to the direct-sum examples cited above.

\begin{figure}[htbp]
\centering
\begin{tikzpicture}[font=\scriptsize]
\input{figures/fig1.tex}
\end{tikzpicture}
\caption{Exact layout of $T(E)\oplus\one$ from (4) and (5), drawn by \texttt{paper/figures/make\_fig1.py} from the sets $B,C,K,H$. Top: the first-slot indices $0,\dots,20$. The $18$ indices in $H$ carry the old block, $0$ and $1$ carry the pencil $N$, and the index $6$ is free and carries the scalar $\one$. Bottom: every slice is block diagonal with an old $7\times6$ block, a $2\times3$ pencil block and a $1\times1$ scalar block. The entries of the old block depend on the nodes $E$; the picture does not.}
\end{figure}

| Source | Field | Summands | Border rank of the direct sum |
|:-------------|:------|:----------------|:--------------|
| Schönhage [4], as reviewed in [5, §2.4] | $\C$ | border ranks $(n_1+1)(n_2+1)$ and $n_1n_2$; smallest case $6$ and $2$ | $(n_1+1)(n_2+1)+1$; smallest case $7$ |
| Earlier paper [3, Theorem 1, Proposition 11] | $\C$ | $27\times12\times12$, rank $29$, border rank $28$; and $\one$ | $28$ |
| Theorem 1 | $\R$ and $\C$ | $T(E)$, $20\times9\times9$, rank and border rank $21$; and $\one$ | $21$; rank $22$ |
| Theorem 2 | $\R$ and $\C$ | $k$ blocks $T(E_i)$, any node sets; optional nonzero $S$ | $20k+1$ without $S$; at most $20k+\br(S)$ with $S$ |

Table: Direct sums with strictly subadditive border rank. The first two rows are the examples discussed in this section; the last two are the results of this paper. Rank means ordinary tensor rank.

## 2. An integer formula and an approximation

Write $E=\{x_1,\ldots,x_{21}\}$ and
$$
 P(X)=\prod_{x\in E}(X-x)=\sum_{i=0}^{21}p_i X^{21-i},
 \qquad p_0=1.
$$
Let $[X^j]_P f$ denote the coefficient of $X^j$ in the remainder of $f$ on division by $P$. Define
$$
 \begin{split}
 B&=\{0,1,3,6,9,10,11\},\qquad C=\{5,13,14,18,19,20\},\\
 K&=\{0,1,6\}, \qquad H=\{0,\ldots,20\}\mathbin{\backslash} K,\\
 M_g&=\big([X^c]_P X^{g+b}\big)_{b\in B,\,c\in C}\qquad(0\le g\le20).
 \end{split}
 \tag{4}
$$
For $g\in K$ these matrices are zero since $K+B$ is disjoint from $C$ and has maximum 17. Put
$$
 N_0=\begin{pmatrix}1&0&0\\0&1&0\end{pmatrix},\qquad
 N_1=\begin{pmatrix}0&1&0\\0&0&1\end{pmatrix}.
$$
Define $T(E)$ by the following $20$ first-mode slices with rectangular diagonal blocks of sizes $7\times6$ and $2\times3$.
$$
  \diag(M_g,0)\quad(g\in H),\qquad
  \diag(0,N_g)\quad(g=0,1).
  \tag{5}
$$
The slice at index 6 is absent. It will be used for $\one$ in the extension. Monic polynomial division proves the integrality assertion. Each nonzero matrix in $N=\Span(N_0,N_1)$ has rank two, by the minors in the initial and final pairs of columns.

Regard $x^a$ as the vector of evaluations of $X^a$ at $E$. Define the vector $L_c$ by
$$
 L_c(x)=[X^c]\frac{P(X)}{(X-x)P'(x)}\qquad (x\in E).
$$
Thus $L_c$ applied to the values of a polynomial gives the coefficient of $X^c$ in its remainder. In particular
$$
 [X^c]_P X^{g+b}=\sum_{x\in E}x^{g+b} L_c(x).
 \tag{6}
$$
All pairings of functions used for coefficient extraction are bilinear.

**Lemma 4.** The extension $T(E)\oplus\one$ has border rank at most $21$.

*Proof.* Take a nonzero real parameter $t$. For each node $x$ take one product. Its three vectors are
$$
 \begin{split}
 &\big(t^{-d_g}x^g\big)_{g=0}^{20},
 \qquad d_g=\begin{cases}6&g=0,1,\\2&g=6,\\0&g\in H,\end{cases}\\
 &\big((x^b)_{b\in B},\ t^3 x^{15},\,t^3 x^{16},\,t x^2\big),\\
 &\big((L_c(x))_{c\in C},\ t^3 L_{15}(x),\,t^3 L_{16}(x),\,
 t^3 L_{17}(x),\,t L_8(x)\big).
 \end{split}
 \tag{7}
$$
Sum over the nodes. For $g\in H$ only the old blocks survive at $t=0$, giving (4) by (6). At $g=6$ the old block vanishes, as do the cross terms of the old and scalar blocks, since $6+B$ misses 8 and $6+2$ misses $C$. The scalar block gives 1. All terms involving the pencil blocks have positive exponents there.

At $g=0,1$ the old and scalar pairings vanish in all four combinations. In fact adding $g$ to $B\cup\{2\}$ misses $C\cup\{8\}$. These same shifted exponents miss $15,16,17$. Also $g+15,g+16$ miss $C\cup\{8\}$. This leaves precisely $N_g$ in the limit. All exponents of $X$ in these vanishing tests are at most 20. For rational nodes one can take rational $t$ tending to zero. $\square$

The weights in (7) are an instance of the method of Alman and Baitian Li [6, Theorem 17], used twice. Take the tensor of (6) on the full sets of exponents, with $g$ in their third slot. Retain $B\cup\{2\}$ and $C\cup\{8\}$. Separate the pencil on $g=0,1$ using rows $15,16$ and columns $15,16,17$. In the retained block separate the scalar on $g=6$ using row 2 and column 8. The zero conditions of that theorem are the vanishing pairings just checked. Taking parameters $t^3,t$ gives (7).

Write $M=\Span(M_g:g\in H)$. Its rank-one matrices will control the lower bound.

## 3. A classification by moments

For a node $x$ let
$$
  u(x)=(x^b)_{b\in B},\qquad v(x)=(L_c(x))_{c\in C}.
$$

**Lemma 5.** The space $M$ has dimension $18$. Its projective rank-one points are the $21$ distinct lines of $u(x)v(x)^{\mathsf T}$. At each such matrix the tangent space of the rank-one cone meets $M$ only in the scaling line. These assertions hold over $\C$.

*Proof.* By (6) and invertibility of the Vandermonde matrix, $M$ consists of all matrices
$$
 \sum_{x\in E} f_x u(x)v(x)^{\mathsf T},\qquad f\in\C^E.
 \tag{8}
$$
We have used $M_g=0$ for $g\in K$. Write
$$
 r_i(X)=X^i+p_1X^{i-1}+\cdots+p_i,\qquad
 m_j=\sum_{x\in E}\frac{f_x x^j}{P'(x)} .
$$
Synthetic division gives $L_c(x)=r_{20-c}(x)/P'(x)$. Reorder the columns and replace $r_0,r_1,r_2$ by $1,X,X^2$, an invertible triangular change. Label the six columns by $0,1,2,6,7,15$. The first three entries of row $b$ are $m_b,m_{b+1},m_{b+2}$. For the three other columns the entry is
$$
 A_{b,i}=\sum_{j=0}^i p_j m_{b+i-j},\qquad i=6,7,15 .
 \tag{9}
$$

### The kernel

Adding $x^6,x^1,x^0$, in this order, to the weights with suitable coefficients permits us to prescribe $m_{14},m_{19},m_{20}$ at will. Each addition has coefficient one at its indicated position and has no effect at lower indices. Indeed $\sum_x x^a/P'(x)=[X^{20}]_P X^a$. None of these additions changes (8).

If (8) vanishes, its first three columns give $m_0,\ldots,m_{13}=0$. Set the three free moments to zero. Use column 6 in rows 9, 10, 11 and column 7 in row 11. Equation (9) gives $m_{15},m_{16},m_{17},m_{18}=0$ in order. The moments through 20 determine the weights by Vandermonde inversion. Thus the kernel before adjustment is exactly $\Span(1,x,x^6)$, proving the dimension claim.

### The chart at the first column

Suppose that the matrix in the changed coordinates is nonzero of rank one, say $a c^{\mathsf T}$ with column labels as in (9). Suppose first that $c_0\ne0$ and set $c_0=1$. Then $a_b=m_b$. If $a_0=0$, the initial three columns in rows 0, 1, 3 give zero moments through 5. Column 6 in rows 0 and 3 successively gives $a_6=0$ and $a_9=0$, using $m_7=m_8=0$ from row 6. Rows 9 and 10 then give $a_{10}=a_{11}=0$, a contradiction.

Normalize $a_0=1$ in projective space. Put $z=c_1$. From rows 0 and 1 we get $c_2=z^2$. Thus $m_i=z^i$ through index 5. Now $A_{1,6}=z A_{0,6}$. Subtracting and using $m_7=z m_6$ leaves
$$
 p_1(m_6-z^6)=0.
$$
Since $p_1=-\sum_{x\in E}x\ne0$, this gives $m_6=z^6$, hence the powers through index 8. We know $c_6=r_6(z)$, so $A_{3,6}=z^3 r_6(z)$ gives $m_9=z^9$. The first three columns now give the powers through 13.

Prescribe $m_i=z^i$ for the three free moments. The same four entries as in the kernel calculation give $m_i=z^i$ for $15\le i\le18$, using $c_7=r_7(z)$ from row 0. Now $c_{15}=r_{15}(z)$. The equality $A_{6,15}=z^6 r_{15}(z)$ gives $m_{21}=z^{21}$. Since $P$ vanishes at the nodes, $\sum_{i=0}^{21}p_i m_{21-i}=0$. We obtain $P(z)=0$.

For this $z$ the moments through 20 are those of a single node with weight $P'(z)$. This gives precisely the points claimed. The ratio of the first two entries in row 0 separates them. All steps in the normalized chart work over the dual numbers $\C[\epsilon]/(\epsilon^2)$ at such a point. The column and row can be read off using the entry equal to 1, even for an infinitesimal variation. Since $P'(z)\ne0$, an infinitesimal variation of the parameter vanishes. The moment calculation then forces the entire variation to vanish in the chart. Restoring scale gives the tangent assertion.

### Excluding a zero first column

Suppose $c_0=0$. If $c_1\ne0$, take $c_1=1$. Only rows 3 and 6 can be nonzero. Indeed the initial three columns satisfy $a_b c_1=a_{b+1}c_0$ and $a_b c_2=a_{b+1}c_1$ for consecutive labels $b,b+1$. If $a_3=0$ then $A_{0,7}=0$ gives $a_6=0$ as well. Take $a_3=1$ and write $w=c_2$, $u=a_6$. Vanishing at $(0,6),(0,7),(1,7)$ gives
$$
 p_1w+p_2=0,\qquad u+p_2w+p_3=0,\qquad
 u(w+p_1)+p_3w+p_4=0.
$$
Write $s_j=\sum_{x\in E} x^j$. Substituting the first two equalities into the last left side gives
$$
 8p_1^2\big(u(w+p_1)+p_3w+p_4\big)
 =s_2(s_1^2-s_2)^2+2s_1^2(s_2^2-s_4)>0.
 \tag{10}
$$
For example, substitution gives $8(p_1^3(-p_3)+p_1^2p_2^2+p_1^2p_4-p_2^3)$ before expansion of the elementary symmetric functions. The strict inequality uses positivity and at least two nodes. This contradiction excludes this case.

If $c_0=c_1=0$ and $c_2=1$, only rows 3, 6, 11 can be nonzero by the overlaps of the three initial columns. Entry $(0,6)$ gives $p_1 m_5=0$, killing row 3. Entries $(1,7)$ and $(6,7)$ successively give $m_8=m_{13}=0$, killing the other two.

Finally assume $c_0=c_1=c_2=0$. All moments through 13 vanish. Set $m_{14}=0$ by the kernel adjustment. If $c_6\ne0$, only rows 9, 10, 11 can remain. Entries $(0,15),(1,15)$ give $m_{15}=m_{16}=0$, so rows 9 and 10 vanish. Entry $(10,7)$ now gives $m_{17}=0$, excluding row 11. If $c_6=0$, all three moments $m_{15},m_{16},m_{17}$ vanish by column 6. For $c_7\ne0$ only row 11 remains, but entry $(3,15)$ forces $m_{18}=0$. For $c_7=0$ entry $(11,7)$ forces the same equality. The kernel computation finishes the proof. $\square$

## 4. Products after deleting a node

Use the normalizations
$$
 \widehat u(x)=u(x)/x^2,\qquad \widehat v(x)=v(x)/L_8(x).
$$
These make sense since all coefficients of $\prod_{y\ne x}(X-y)$ are nonzero for positive nodes. For $I=E$ or $I=E\mathbin{\backslash}\{t\}$ let $\cB,\cC$ be the spans of the rows of the arrays with columns $\widehat u(x),\widehat v(x)$ for $x\in I$. Put $\cH=\Span(\cB\cC)$ using pointwise products. For spaces of functions write
$$
  (J:D)=\{f:fD\subseteq J\}.
$$

**Lemma 6.** The two arrays have independent rows. We have $\dim\cH=18$, and $\cH$ contains neither 1 nor any coordinate indicator. Moreover
$$
 \cB+\cC\subseteq\cH,\qquad
 (\cH:\cC)=\cB+\C 1,\qquad
 (\cH:\cB)=\cC+\C 1 .
 \tag{11}
$$

*Proof.* Work first before the two normalizations. Write $B_0,C_0,H_0$ for the unscaled row spaces and their product span. By the kernel calculation the full $H_0$ has annihilator $\Span(1,x,x^6)$. After deleting $t$ the annihilator has basis
$$
          x-t,\qquad x^6-t^6.
 \tag{12}
$$
Indeed, extend a weight by zero at $t$. In particular the product span keeps dimension $18$ and has no coordinate indicator. Before deletion independence of both arrays follows by interpolation. Left row independence persists after deletion by the degree bound 11. Right row independence persists because every right row annihilates the all-ones vector before deletion.

The entries $x^2$ and $L_8$ are additional multipliers on the left and right. Indeed $x^2 C_0$ and $B_0 L_8$ belong to $H_0$ by the exponent tests in Lemma 4, first on the full set, hence on deletion too. Their product does not belong to $H_0$. It pairs to 1 with $x^6$ on the full set and with $x^6-t^6$ after deletion.

To prove that these are all the extra directions we compute the dimensions of the spans obtained by multiplying the rows of $B_0$ and $C_0$ by both functions in (12). The required dimensions are 13 and 12, respectively, on the 20 retained samples. We can extend the resulting rows by zero at $t$.

For $B_0$ divide out the common factor $X-t$ and write
$$
 q_t(X)=\frac{X^6-t^6}{X-t}=X^5+tX^4+\cdots+t^5.
$$
Evaluation on the remaining nodes is injective in degrees through 16. It suffices to see that $q_t$ maps exactly one dimension of the polynomial span of $B$ into that span. Change $X$ to $tX$ and omit a nonzero scalar, so $q_t$ becomes $1+X+\cdots+X^5$. For a polynomial with coefficients $a_b$ supported in $B$, the vanishing of the coefficients outside $B$ in its product gives
$$
 a_0+a_1=0,\qquad
 a_3=a_6=a_9=a_{10}=a_{11}=0 .
$$
In fact degrees 2, 4 and 7 give the initial three equations and degrees 16, 15 and 14 determine the last three coefficients in reverse order. The remaining line works since $(1-X)q_1=1-X^6$. Thus the combined dimension is $7+7-1=13$.

For $C_0$ use all 21 nodes for the moment and let $\cD=C_0^\perp$, with the bilinear pairing. It is spanned by the monomials of degrees in $\{0,\ldots,20\}\mathbin{\backslash} C$. We show $\cD+q_t\cD=\C^E$. Modulo $\cD$, the products of $q_t$ with $1,X^8,X^9$ supply the missing degrees $5,13,14$ in triangular order. The products with $X^{15},X^{16},X^{17}$ can be replaced, for the three top coefficients, by
$$
          q_t X^{15},\quad X^{21},\quad X^{22}.
$$
Indeed subtract $t$ times the preceding product and use $(X-t)q_t=X^6-t^6$. Write $e_j=(-1)^j p_j$. In degrees $18,19,20$, after reduction modulo $P$ and subtracting $e_1$ times the second column from the third, these columns give
$$
 \begin{pmatrix}
 t^2&e_3&-e_4\\ t&-e_2&e_3\\ 1&e_1&-e_2
 \end{pmatrix}.
$$
The determinant is
$$
 e_3^2-e_2 e_4+t(e_2 e_3-e_1 e_4)+t^2(e_2^2-e_1 e_3)>0.
 \tag{13}
$$
Each difference is positive. For $1\le i\le j$, compare $e_i e_j$ and $e_{i-1}e_{j+1}$ on a monomial with $l$ squared variables. The two coefficients are $\binom{i+j-2l}{i-l}$ and $\binom{i+j-2l}{i-1-l}$, with zero understood outside range. The former is larger wherever it is positive.

This proves the span assertion. If $c\in C_0$ and $q_tc\in C_0$, then $c$ annihilates $\cD+q_t\cD$, so $c=0$. Hence $C_0+q_t C_0$ has dimension 12. It contains no function supported only at the deleted node since $x^6$ annihilates it, by $x^6,x^6 q_t\in\cD$. Multiplication by $x-t$ preserves the dimension.

For a multiplier on the left the constraints are precisely orthogonality to the products of $C_0$ with (12). Thus the multiplier space has dimension $20-12=8$. On the right the dimension is $20-13=7$. On the full set each system gains at least one independent constraint by multiplying by the function 1, since the old rows do not all vanish at $t$. The additional multipliers exhibited above give the opposite bound. Finally divide the left rows by $x^2$, the right rows by $L_8$ and products by $x^2 L_8$. This proves (11) and all the stated exclusions. $\square$

## 5. One tensor

We first give the lower bound for a single member. This also explains why the extra term in (2) is needed.

The rank of the first flattening is the dimension of the slice space. It is a lower bound on border rank, by closedness of a matrix rank condition. For $T(E)$ it is $20$ by Lemma 5 and independence of the two pencil slices. For the extension it is $21$. Thus Lemma 4 already determines the border rank of the extension.

If a tensor with $m$ independent slices is a limit of sums of $m$ products, the slice spaces in sufficiently close approximations have dimension $m$. The matrices from the last two factors of the products then form bases of these spaces. The spaces converge to the slice space of the given tensor, by convergence of the independent slices.

**Lemma 7.** A space $M\oplus N$ as in (5) cannot be a limit of spaces with bases of $20$ rank-one matrices over $\C$.

*Proof.* Suppose such spaces approach $M\oplus N$. Pass to a subsequence so the matrix lines have limits. The limits are rank-one points of $M\oplus N$. All are in $M$ since the rank of a block diagonal matrix is the sum of the ranks of its blocks and $N$ has no rank-one point. They are distinct. Indeed for two with the same limit take a chart with a common nonzero entry normalized to one. A subsequential unit limit of their normalized difference lies in $M\oplus N$ and is tangent to the rank-one cone. This follows by subtracting corresponding two-by-two minors and dividing by the norm of the difference. The tangent vector has zero mixed blocks, forcing both factor variations outside $M$ to vanish. Lemma 5 then permits only scaling, excluded by the fixed entry.

Thus the labels of the limits form a set $I$ with one node omitted. Factor each matrix into a column and a row so the factors converge to $\widehat u(x),\widehat v(x)$ on the old coordinates, with zeros elsewhere. This can be done using a nonzero pivot entry, with rescaling of each basis element. Write the two arrays, with columns indexed by $I$, as
$$
 \begin{pmatrix}A_\nu\\ X_\nu\end{pmatrix},\quad
 \begin{pmatrix}D_\nu\\ Y_\nu\end{pmatrix},\qquad X_\nu,Y_\nu\to0.
$$
Here $\nu$ indexes the approximations. On each side subtract from the bottom rows their orthogonal projections onto the top rows, using the usual Hermitian inner product. These row operations tend to the identity since the limiting top rows are independent. Keep the notation for the resulting arrays. Let $\epsilon_\nu,\eta_\nu$ be the norms of $X_\nu,Y_\nu$ respectively, using the Euclidean norm on all entries. Neither can vanish on a subsequence since $N\ne0$. Pass to limits $X,Y$ of the two arrays divided by their respective norms.

Select $18$ entries giving coordinates on $M$. Their row products in the limiting arrays are a basis of $\cH$ since the retained matrices span $M$ by Lemma 6. For each $d$ annihilating $\cH$, choose weights $d_\nu\to d$ annihilating these selected entries of the moving products. This is possible by correcting the weights on a fixed invertible minor. In the combination with weights $d_\nu$ the lower right block is
$$
             X_\nu\diag(d_\nu)Y_\nu^{\mathsf T}.
$$
Its norm is $O(\epsilon_\nu\eta_\nu)$. The same estimate holds for the whole combination. Indeed on the limiting space the selected entries and the lower right block together are injective. Uniform boundedness of the inverse on its image follows by compactness of the unit sphere, also on the approaching spaces.

Divide each mixed block by the normalizing factor on its bottom side. It tends to zero. Thus the rows of $X$ times the limiting right top rows are killed by every $d$, and likewise with left and right exchanged. By (11) the rows of $X$ are multiples of 1 modulo $\cB$, with coefficient column $a\ne0$ by orthogonality and unit norm. Those of $Y$ are similarly multiples of 1 modulo $\cC$, with coefficient column $b\ne0$.

Since $1\notin\cH$ choose $d$ with $\sum d_x=1$. Divide the combination by $\epsilon_\nu\eta_\nu$ and take a bounded subsequential limit. The lower right block is
$$
 X\diag(d)Y^{\mathsf T}=a b^{\mathsf T},
$$
because all other terms come from rows in $\cH$. This is a nonzero rank-one matrix in $N$, a contradiction. $\square$

*Proof of Theorem 1.* The lemma excludes $20$ products, even over $\C$. The real upper bound in Lemma 4 proves both border rank equalities.

For ordinary rank, $M$ is spanned by $18$ of the node products by (8). The pencil has rank three. Indeed the two slices, viewed as a bilinear map from the two-dimensional slice and row variables to the three column outputs, multiply two polynomials of degree at most one. Evaluation at $t=0,1,2$ followed by interpolation gives three products. More explicitly the column-output vectors are the coefficient vectors of the three Lagrange polynomials at these points. The three column outputs are independent as bilinear forms, giving the lower bound three.

Ordinary rank additivity here also follows from [1, Theorem 4.17] applied successively to concise summands, since each rank is at most two above its slice dimension. We give a direct argument. For a direct sum of $k$ of our tensors and $s$ scalars, project the span of matrix factors in an exact expression to the submatrix on all pencil rows and all pencil columns, retaining cross terms. At least $18k+s$ dimensions are killed, coming from the other slices. The projected span is generated by matrices of rank at most one and contains the pencil slices with column-output span of dimension $3k$. Choosing a rank-one basis of the projected span shows that its dimension is at least $3k$. Thus the exact rank is $21k+s$, matching the separate expressions. This gives (1) and the ordinary rank in (2). $\square$

For (3), pair one of the products in an approximation of $S$ by $\br(S)$ products with $T(E_1)$. By (1) this pair has border rank at most $21$, by linear maps sending the added scalar to that product. This works also for a zero term. Add back the other products and use closedness of the set of tensors of border rank at most $20+\br(S)$. In particular the individual products need not be bounded. Iterate over the $k$ members, each time with a nonzero partner. The first flattening gives the equality assertion in (3). Taking $S=\one$ and projecting it away gives the upper bound in (2).

## 6. A lower bound for different sets of nodes

For several old blocks the nonzero matrix produced at the end of Lemma 7 might occur in another old block. We give a version of that argument which keeps the original products available after this happens.

**Proposition 8.** Let $M_i$ be the spaces from (4) for $k\ge1$ possibly different sets of nodes. Let $D$ be any complex rectangular matrix space with no complex rank-one point and $\dim D\ge2k$. Then
$$
        W=M_1\oplus\cdots\oplus M_k\oplus D
$$
is not a limit of spaces with bases consisting of $m=\dim W$ rank-one matrices over $\C$.

Assume otherwise. Let $W_\nu\to W$ have bases $x_l y_l^{\mathsf T}$ for $1\le l\le m$, with the index $\nu$ suppressed. As in Lemma 7, we may assume each product has a limiting label, consisting of an old block and a node in it, and that its factors tend to the specified normalized columns there. All these labels are distinct. Call the matrices the original products. We take further subsequences and make changes of bases tending to the identity in the two factors.

### Rescaling

Choose some old blocks to be internal. We sometimes include just a pair of factor lines in one additional old block, using bases starting with $\widehat u(x)$ and $\widehat v(x)$ for a specified label there. All other coordinates are exterior. Select entries giving coordinates on each full internal matrix space and the single entry at the pair of lines if used. Let $h$ be the number selected. On $W$ these entries and the entire exterior-by-exterior block give an injective projection. In the extra old block a matrix vanishing modulo the two lines lies in
$$
       \widehat u(x)\otimes\C^6+\C^7\otimes\widehat v(x),
$$
the tangent to the rank-one cone. Lemma 5 reduces the kernel in that block to the scaling line, detected by the selected entry. As in Lemma 7 the projection controls the norm uniformly on the approaching spaces.

A list consists of a nonempty subset $I$ of original indices, with the chosen internal coordinates and the weights below. Use nonzero bounded scalars $a_l,b_l$ for the terms, $A_i,B_i$ for the internal blocks, with separate weights allowed for the pair of lines. They can vary with $\nu$ and tend to zero. Consider the arrays with columns indexed by $l\in I$ given by
$$
\begin{array}{c|cc}
 & \text{left} & \text{right}\\ \hline
 \text{internal, block }i & A_i x_{l,i}/a_l & B_i y_{l,i}/b_l\\
 \text{exterior} & x_{l,\mathrm{out}}/a_l & y_{l,\mathrm{out}}/b_l
\end{array}
\tag{14}
$$
where subscripts mean coordinate projections. Require that the internal arrays converge with independent rows on each side. Denote the two limiting row spaces by $U,V'$ and the span of their products by $J$. Require that the $h$ selected limiting products form a basis of $J$, and $|I|>h$. Initially the exterior arrays of a list must tend to zero.

**Lemma 9.** For such a list, $(J:V')=U$ is impossible. If the internal blocks are all full and
$$
 U+V'\subseteq J,\quad 1\notin J,\quad
 (J:V')=U+\C1,\quad (J:U)=V'+\C1,
 \tag{15}
$$
then, after shears tending to the identity and a change of weights, the internal limits stay the same and the exterior arrays in (14) converge to repetitions of the two columns of a single label in an exterior old block.

*Proof.* As in Lemma 7, subtract from the scaled exterior rows their respective projections to the internal rows. These are actual ambient shears tending to the identity. Indeed a projection coefficient tends to zero, and implementing it in the original coordinates only multiplies it by the bounded internal weight $A_i$ or $B_i$. If either exterior array vanishes, some nonzero combination of products kills all selected entries and the exterior block, contradicting injectivity since $|I|>h$. Let $\epsilon,\eta$ be the two exterior norms, positive eventually and tending to zero.

For any $d$ annihilating $J$, take $d_\nu\to d$ killing the moving selected products in (14). Form
$$
       \sum_{l\in I}\frac{d_{\nu,l}}{a_l b_l}\,x_l y_l^{\mathsf T}.
 \tag{16}
$$
All selected entries vanish since the scaling on an entry of block $i$ has the same extra factor $A_iB_i$ for every term. The exterior block, and hence (16), is $O(\epsilon\eta)$. For a mixed block multiply by its bounded internal weight and divide by the corresponding exterior norm. The result tends to zero. Thus, after normalizing the two exterior arrays separately, subsequential limiting rows are in $(J:V')$ and $(J:U)$ respectively, orthogonal to $U$ and $V'$ on their own sides. This proves the impossibility statement.

Under (15) the two normalized limits have nonzero column coefficients $w,z$ of the constant function modulo the internal rows. Taking $d$ with sum 1 and dividing (16) by $\epsilon\eta$ gives an exterior block tending to $wz^{\mathsf T}$. Since the internal blocks are full, this exterior matrix occurs in the direct sum of the exterior old spaces and $D$. It has rank one, hence lies in one old block and has a label there.

Remove the internal parts of the two normalized limits by further projection along the internal rows, using shears with coefficients $O(\epsilon),O(\eta)$ in the scaled bases. Thus the new limits after division by the original norms are repetitions of $w,z$. Write $w=\lambda\widehat u(x)$ and $z=\mu\widehat v(x)$ at the label. Multiply every $a_l,A_i$ by $\lambda\epsilon$ and every $b_l,B_i$ by $\mu\eta$. The internal arrays are unchanged and the unnormalized exterior arrays now have the stated limits. $\square$

We say that this list supplies the label at its destination. Keep its internal blocks and the new weights with it.

### Combining lists

At a destination, take labels coming either from original products there or from lists supplying them. Assume that the underlying terms are disjoint, that the lists have disjoint internal blocks, and that the destination is outside those blocks. Assume each incoming list was obtained using (15).

**Lemma 10.** Two equal labels at this destination are impossible. Any $20$ or $21$ distinct labels there can be combined, including their underlying terms, into one list satisfying (15) with only full internal blocks.

*Proof.* In the second case add the whole destination block to the internal blocks of the incoming lists. For the duplicate test use just the two labels and add only the two lines at their common point. Use unit weights on the added block or pair of lines and on any original terms taken directly at this destination. Keep the incoming weights on each list and its internal blocks.

On the terms of an incoming list the new internal rows from the destination repeat the two vectors of its label. Rows internal to another list have zero limit there, since the scaled exterior limits are supported at the destination and the block weights are bounded. The remaining exterior rows tend to zero.

Let $U_0,V_0,J_0$ be the two row spaces and product span on the labels before expanding the lists. In the distinct case Lemma 6 gives (15) for these spaces. In the duplicate case $U_0=V_0=J_0=\C(1,1)$ in the chosen bases. In either case $J_0$ contains no coordinate indicator. Use a tilde for repeating a function on the terms of each label. With $i$ indexing the incoming lists, the combined spaces are
$$
 \begin{split}
 U&=\left(\bigoplus_i U_i\right)\oplus\widetilde U_0,\quad
 V'=\left(\bigoplus_i V_i\right)\oplus\widetilde V_0,\\
 J&=\left(\bigoplus_i J_i\right)\oplus\widetilde J_0 .
 \end{split}
 \tag{17}
$$
Indeed a repeated function times an internal row on a list belongs to that list's internal row space, hence to its product span. The sums are direct by $U_i+V_i\subseteq J_i$ and $1\notin J_i$. Thus the two internal arrays have independent limiting rows and the selected products give a basis. The number of terms exceeds the number of selected entries, since this holds on the destination alone and each incoming list replaces one label by at least one more term than its number of selected entries.

If $f V'\subseteq J$, multiplication by $V_i$ gives functions in $J$ supported on list $i$, hence in $J_i$ since $J_0$ contains no coordinate indicator. By (15) on the incoming lists, subtracting elements of the $U_i$ from $f$ leaves a repeated function. Its multiplier condition on the destination is exactly that of $(J_0:V_0)$ by (17). The same argument applies with the two sides exchanged. For the duplicate test this gives $(J:V')=U$, contradicting Lemma 9. For distinct labels it gives the two required multiplier formulas. The other requirements of (15) follow from (17), in particular $1\notin J$ since $1\notin J_0$. $\square$

### The finite count

*Proof of Proposition 8.* Start with all $k$ old blocks active. While a block has $21$ labels, combine them by Lemma 10 and apply Lemma 9. Remove that block from the active set, replacing its $21$ labels by the one supplied elsewhere. The current lists remain disjoint.

We need to retain the earlier labels at removed blocks for duplicate tests. Keep the constituent lists inside each combination, including their weights at the time of use. A later shear on a combination preserves these earlier limits. Indeed on the terms of a constituent divide the change by its old term weight, as in (14). The scaled source rows for the combination are bounded and the shear coefficients in those coordinates tend to zero. The ratio of the combined term weight to the constituent's old weight stays bounded on each side, since combination keeps term weights and rescaling only introduces bounded factors. The changes therefore tend to zero, also after multiplication by any old bounded block weight. For a disjoint list the source block is exterior to that list, so its entries divided by the list's own term weights are bounded too. These arguments apply to the additional shears in Lemma 9. Only finitely many such steps will be used.

The destination must be active. A removed block in the current combination is internal. Any other removed block had all $21$ labels when processed. Its matching label is still available in a disjoint branch for a duplicate test by Lemma 10. This excludes such a destination. The same duplicate test excludes every label already at the active destination.

Each removal reduces the number of active labels by $20$. The initial number is $m\ge 20k$. The last active block cannot be removed, since it would have no possible destination. Thus unless we already have a contradiction, a positive number of active blocks remain, each with exactly $20$ labels.

Combine the $20$ labels at any one of them. Lemma 9 again gives a label in an exterior old block. Blocks removed earlier are still excluded as above. The destination had $20$ labels, so it now has $21$. Combine them all, retaining the incoming list. Continue at each successive destination. Every block used since the start of this chain is internal to the current combination, including the initial one with a missing label. Thus each step requires a further active destination outside the chain. This is impossible in a finite set, proving the proposition. $\square$

*Conclusion of Theorem 2.* Take $D$ to be the direct sum of the $k$ pencils. It has dimension $2k$ and no complex rank-one point. The first flattening has rank $20k$, and equality of border rank with this number would give precisely the limit excluded by Proposition 8. Together with the upper bound at the end of Section 5 this proves (2), and hence the strict part of (3). $\square$

## 7. Recovering the node set

*Proof of Theorem 3.* An equivalence sends the slice space to the slice space by left and right changes of bases. Its rank-one points, and thus their left factors in their own projective span, are intrinsic. By Lemma 5 they recover the projective configuration
$$
             [1:x:x^3:x^6:x^9:x^{10}:x^{11}],\qquad x\in E .
 \tag{18}
$$
We show that the scaling freedom in this configuration is the only one.

Use complex projective space, also when testing a real equivalence. The sum set $B+B$ consists of the integers from 0 through 22 except 5 and 8. These 21 monomials are linearly independent on $E$. Indeed a real polynomial with $l$ nonzero terms has at most $l-1$ distinct positive zeros by dividing out its lowest power and using Rolle's theorem inductively on the derivative. Apply this to real and imaginary parts.

It follows that the quadrics through the configuration are exactly the quadrics of the whole parametrized curve, generated as a vector space by differences of products with equal exponent sums. With coordinates $a,b,c,d,e,f,g$ in the order of (18), these are spanned by the equations
$$
 \begin{gathered}
 ad=c^2,\quad ae=cd,\quad af=be,\quad ag=bf,\\
 bg=ce=d^2,\qquad eg=f^2 .
 \end{gathered}
$$
For $a=1$ we get $d=c^2,e=c^3,f=b c^3,g=b^2c^3$ and $c^3(b^3-c)=0$. For $a=0$ we get $c=d=0$, $be=bf=bg=0$ and $eg=f^2$. Thus the common zero set is the union of the closure of the curve (18), the line on coordinates $a,b$ and the conic on coordinates $e,f,g$ given by $eg=f^2$.

These are three irreducible components with distinct dimensions of their linear spans. A projective equivalence must preserve the curve, the line and the conic. The latter two meet the curve respectively at parameters 0 and $\infty$. To see the induced change of parameter, homogenize (18) to degree 11 on the projective line. It has no common zero and on the finite chart the inverse is $b/a$. Consequently the induced rational function of the parameter has a rational inverse. It has degree one, since degrees of nonconstant rational functions multiply under composition, as seen by composing relatively prime homogeneous pairs. It fixes 0 and $\infty$ separately by the two intersections. Hence it is multiplication by a scalar $u$, which must be positive real since it carries one nonempty positive set to another.

Conversely $P_{uE}(X)=u^{21}P_E(X/u)$. Upon replacing $E$ by $uE$ in (4), the entry $(g,b,c)$ is multiplied by $u^{g+b-c}$. This is achieved by three diagonal changes of bases, acting identically on the pencil coordinates. $\square$

One can therefore choose the least parameter equal to one and arrange the others in increasing order. This gives a family with 20 free real parameters and no equivalences between distinct choices.

## 8. How to verify the integer example

Take $E=\{1,2,\ldots,21\}$. The proofs above do not require a search or a computer calculation. The following finite tests give separate checks on the identities and on the geometry used in the lower bound.

**Computational result 11.** The constant part of (7) agrees with $T(E)\oplus\one$ on all $2100$ entries, with $283$ nonzero entries and no surviving negative powers. The $315$ quadratic equations obtained from the two-by-two minors in $M$ have coefficient rank $150$ over each of the fields of orders $101$ and $1009$.

The program `verify/check.py` generates the $20$ integer slices by the function `concrete()`. It reduces powers modulo the monic polynomial using integer arithmetic and checks the orders in (7) and identities (10), (13). For each prime it expands each minor of a linear combination of the 18 slices $M_g$ on the 171 quadratic monomials and eliminates over that field.

**Computational result 12.** For each of the $21$ deletions over each of the same two fields the two products with the annihilating functions (12) give combined ranks 13 on the unscaled left rows and 12 on the unscaled right rows. The restricted row products span a space of dimension $18$ in all $42$ cases.

The program `verify/stress.py` constructs the Lagrange polynomials separately with denominator $20!$ and sums directly over nodes. For the minor calculation it uses all pairs of distinct nodes. The coefficient of a cross term in the minors of (8) is the tensor product of the two exterior products of the corresponding columns. The square terms are zero. This change from 18 variables to 21 preserves the coefficient rank since the map onto the matrix space is surjective, checked in both fields. The program also tests a zero node with that node deleted, when the left rank drops to 12 in these fields, checks pencil ranks, rejects $15$ corrupted inputs and tests refusal of optimized execution and imports.

From the unpacked directory run with Python 3.8 or later and assertions enabled

    python3 verify/check.py
    python3 verify/stress.py

The expected output is

\begingroup\scriptsize

    Checked 2100 entries, 283 nonzero, and both coefficient identities.
    The 315 minor equations have rank 150 over F_101 and F_1009.
    Lagrange sums agree. Exterior rank 150. Checked 42 deletions in two fields.
    Rejected 15 corruptions and checked boundaries and optimized refusal.

\endgroup

Both use only the standard library. Each took about a second or less on an Apple M5 Max using single-process arithmetic. Individual timings are in `logs/`.

## 9. Scope and limits

The result uses the usual topology over $\R$ and $\C$. It does not identify a least possible format for the phenomenon. The equivalence in Theorem 3 allows separate linear changes of bases in the three ordered slots. The arbitrary-partner conclusion is an inequality unless another argument, such as the stated flattening condition, gives equality. The two finite-field checks concern the indicated integer example. No finite-field assertion about Euclidean border rank is intended.

All mathematical proofs here are on paper. The Lean verification in [3] concerns its complex example. It has not been extended to the present interpolation family. The full original text of [4] was not consulted. Its construction is cited through [5, §2.4]. The Python programs are original to this work and released under the MIT license. The paper has undergone AI checks and has not been peer reviewed.

## 10. AI disclosure

Text and code were produced with substantial help from AI systems. The author directed the work. OpenAI Codex was used to search for the construction, develop and test the proofs, and prepare the manuscript and code.

## References

\raggedright

1. Jarosław Buczyński, Elisa Postinghel and Filip Rupniewski. *On Strassen's rank additivity for small three-way tensors*. 2019. [arXiv:1902.06582v2](https://arxiv.org/abs/1902.06582v2).
2. Jianze Li. *Rank and Border Rank Additivity of Complex Tensors with a Hankel Summand*. 2026. [arXiv:2610.24982v1](https://arxiv.org/abs/2610.24982v1).
3. Aditya Reddy Pullagurla. *Border rank can stay unchanged after adjoining a rank-one tensor (Lean 4 verified)*. Zenodo, 2026, v1. [doi:10.5281/zenodo.25544784](https://doi.org/10.5281/zenodo.25544784).
4. Arnold Schönhage. *Partial and Total Matrix Multiplication*. SIAM Journal on Computing, 1981. [doi:10.1137/0210032](https://doi.org/10.1137/0210032).
5. Matthias Christandl, Fulvio Gesmundo, Mateusz Michałek and Jeroen Zuiddam. *Border rank non-additivity for higher order tensors*. 2021. [arXiv:2007.05458v2](https://arxiv.org/abs/2007.05458v2).
6. Josh Alman and Baitian Li. *Asymptotic Rank Speedup Theorems, Revisited*. CCC 2026, LIPIcs 383, article 36. [doi:10.4230/LIPIcs.CCC.2026.36](https://doi.org/10.4230/LIPIcs.CCC.2026.36).
