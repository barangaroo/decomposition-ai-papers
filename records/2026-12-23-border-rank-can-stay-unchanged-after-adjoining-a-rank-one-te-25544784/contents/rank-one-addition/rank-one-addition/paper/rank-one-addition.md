---
title: "Border rank can stay unchanged after adjoining a rank-one tensor (Lean 4 verified)"
author: "Aditya Reddy Pullagurla (decomposition.ai)"
date: "14 December 2026 · doi:10.5281/zenodo.25544784 · Preprint, not peer reviewed"
fontsize: 11pt
geometry: margin=1in
colorlinks: true
linkcolor: black
urlcolor: blue
header-includes:
 - \usepackage{microtype}
 - \usepackage{tikz}
 - \setlength{\emergencystretch}{2em}
 - \newcommand{\C}{\mathbb C}
 - \newcommand{\Z}{\mathbb Z}
 - \newcommand{\br}{\underline{\mathrm R}}
 - \newcommand{\one}{\mathbf 1}
 - \newcommand{\Span}{\operatorname{span}}
 - \newcommand{\Mat}{\operatorname{Mat}}
 - \newcommand{\diag}{\operatorname{diag}}
 - \newcommand{\im}{\operatorname{im}}
 - \newcommand{\cH}{\mathcal H}
 - \newcommand{\cB}{\mathcal B}
---

## Abstract

There is a zero-one tensor $T$ of format $27\times12\times12$ over $\C$ with
$$
  \br(T)=\br(T\oplus\one)=28,
$$
where $\one$ is a nonzero tensor of format $1\times1\times1$. This gives a negative answer to Landsberg's question in [1, Problem 2]. In fact, border rank is strictly subadditive for $T$ paired with **every** nonzero complex three-tensor, including every nonzero Hankel tensor. The direct sum of $k\ge1$ copies of $T$ has border rank $27k+1$ and ordinary rank $29k$. General subadditivity can already be strict by Schönhage's construction, where the smaller summand can have border rank two. Here the upper bound uses a Fourier sum on a cyclic group. For the lower bound we classify the rank-one points in a space of matrices. An approximation with $27$ products would omit one point and force a rank-one matrix in a pencil containing none. Lean 4 verifies the rank-one counterexample and the arbitrary-partner result. The exact finite formula for copies without a partner and the ordinary rank calculation are proved on paper. Two programs independently check the finite calculations. This preprint has not been peer reviewed.

## 1. Introduction and prior work

A **product** is a tensor $a\otimes b\otimes c$. The border rank $\br(T)$ is the least number of products whose sums approximate $T$ arbitrarily well. We work throughout with finite-dimensional complex vector spaces and the usual topology. In border rank we allow arbitrary factors in the approximating products. Direct sums use disjoint spaces in each of the three factors.

The question in [1, Problem 2] asks whether the direct sum with $\one$ always increases border rank. It is attributed there to Landsberg. Since projection cannot increase border rank, and a product can be added at cost one, the two possibilities are equality and an increase of one. Schönhage [3], as described in [1, §1], gave examples of strict subadditivity for general direct sums, including summands of border ranks six and two with joint border rank seven. This still gives an increase from six. More generally, the construction as reviewed in [4, §2.4] takes summands of border ranks $(n_1+1)(n_2+1)$ and $n_1n_2$ and gives a joint border rank one larger than the former. Here $n_1,n_2$ are positive integers. Buczyński, Postinghel and Rupniewski [1, Theorem 1.4] prove additivity when each dimension of the whole direct sum is at most four.

Li [2, §2.3 and Open Problem 11.1] asks about additivity for a complex Hankel tensor paired with an arbitrary tensor. The question includes the one-dimensional case. His Theorems 2.4 and 2.7 cover pairs of Hankel tensors and certain third-order partners, including symmetric partners with at most five essential variables. Our example is symmetric only in the last two slots. It gives failure for any nonzero Hankel summand of order three. This has no bearing on exact rank additivity for a Hankel summand in [2, Theorem 2.1].

The passage to a space of slices is classical, see Buczyński and Landsberg [5, Theorem 2.5]. We give the needed argument directly. The starting point is a space spanned by squares of character vectors. Its frequencies omit exactly three residues. We use two of them for a pencil of matrices and the third for the rank-one summand. In the upper bound all three are available. In the lower bound, a hypothetical shorter approximation would have to use all but one of the character vectors in the limit. On that punctured set a system of linear equations leaves just one direction for the rows in the pencil block. We use the same equations on the columns, without assuming any symmetry of the approximation.

Section 7 determines the border rank of every direct sum of copies by keeping track of distinct limiting points across the old blocks. Section 8 compares this with exact rank and gives a sharp threshold for a one-slice summand of arbitrary matrix rank.

Searches on 13–14 December 2026 covered arXiv, Zenodo, GitHub and the web, including the question in [1], rank-one summands and repeated direct sums. OpenAlex returned individual records but rate limited the initial citation queries. We have not located the equality below in those searches. We make no claim of priority. Figure 1 shows the exact frequency partition of $G=\Z/28\Z$ and the block structure of $T\oplus\one$, and Table 1 compares our theorems with the prior direct-sum results cited above.

\begin{figure}[htbp]
\centering
\begin{tikzpicture}[font=\scriptsize]
\input{figures/fig1.tex}
\end{tikzpicture}
\caption{Exact structure of the counterexample $T$ and $T\oplus\one$ (generated by \texttt{paper/figures/make\_fig1.py}). Left: partition of $G=\Z/28\Z$ into $H=B+B$ ($25$ frequencies, open circles), the pencil frequencies $Z=\{7,10\}$ (shaded circles) and the single remaining frequency $0$ (filled square) used by $\one$. Right: block-diagonal slice layout of $T\oplus\one$ ($28\times 13\times 13$), showing the $9\times 9$ block $M_h$ ($h\in H$), the $3\times 3$ pencil $N_z$ ($z\in Z$) and the $1\times 1$ summand $\one$.}
\end{figure}

| Source | Setting and summands | Direct-sum conclusion |
|---|---|---|
| Schönhage [3] (as in [1, §1]; [4, §2.4]) | Complex tensors of border ranks $6$ and $2$ (general: $(n_1+1)(n_2+1)$ and $n_1n_2$, $n_1,n_2\ge 1$) | Joint border rank $7$ (general: $(n_1+1)(n_2+1)+1$; strictly subadditive for $n_1n_2\ge 2$, strict increase) |
| Buczyński–Postinghel–Rupniewski [1, Thm. 1.4] | Complex direct sums with each total dimension $\le 4$ | Border rank additivity holds |
| Li [2, Thm. 2.1, Thm. 2.4, Thm. 2.7] | Complex Hankel tensors paired with arbitrary (exact rank) or restricted partners (border rank) | Exact-rank additivity (Thm. 2.1); border-rank additivity in stated cases |
| This paper (Theorem 1, Lean 4 verified) | $T$ ($27\times 12\times 12$) and rank-one $\one$ over $\C$ | $\br(T)=\br(T\oplus\one)=28$ (no increase; negative answer to [1, Problem 2]) |
| This paper (Corollary 2, Lean 4 verified) | $T^{\oplus k}\oplus S$ for $k\ge 1$ and any nonzero complex 3-tensor $S$ | $\br(T^{\oplus k}\oplus S)\le 27k+\br(S) < k\,\br(T)+\br(S)$ (negative answer to [2, Open Problem 11.1]) |
| This paper (Theorem 8, Propositions 11–12; proved on paper) | $T^{\oplus k}$ ($k\ge 1$); exact rank and single-matrix partner $E_q$ | $\br(T^{\oplus k})=27k+1$, $\mathrm{R}(T^{\oplus k})=29k$; sharp single-matrix threshold $\br(A\oplus E_q)$ (Prop. 12) |

Table: Summary of prior border-rank direct-sum results cited in Section 1 alongside the main theorems of this paper.

## 2. The tensor and its ranks

Use the additive group $G=\Z/28\Z$, with residues represented by $0,\ldots,27$. Put
$$
 \begin{aligned}
 B&=\{1,4,11,16,20,21,23,25,26\}, & U&=\{2,5,8\},\\
 H&=B+B=G\mathbin{\backslash}\{0,7,10\}, & Z&=\{7,10\}.
 \end{aligned}
$$
The sets $B$ and $U$ index the two diagonal blocks of a $12$-by-$12$ matrix. For $h\in H$ and $z\in Z$ set
$$
 M_h=\big[\,\one_{i+j=h}\,\big]_{i,j\in B},\qquad
 N_z=\big[\,\one_{i+j=z}\,\big]_{i,j\in U}.
$$
In particular
$$
 a N_7+b N_{10}=
 \begin{pmatrix}
 0&a&b\\
 a&b&0\\
 b&0&0
 \end{pmatrix}.
 \tag{1}
$$
Write $M=\Span\{M_h:h\in H\}$ and $N=\Span\{N_7,N_{10}\}$. The two blocks are independent, so $M\oplus N$ denotes all block diagonal matrices with blocks drawn separately from $M,N$. Define the tensor by its slices
$$
 T_h=\diag(M_h,0)\quad(h\in H),\qquad
 T_z=\diag(0,N_z)\quad(z\in Z).
 \tag{2}
$$
The slices are nonzero with disjoint supports. Thus their span $W=M\oplus N$ has dimension $27$. A nonzero matrix in $N$ has rank three if $b\ne0$ and two otherwise.

**Theorem 1.** For $T$ in (2),
$$
 \br(T)=\br(T\oplus\one)=28 .
 \tag{3}
$$
The larger tensor has format $28\times13\times13$. In both cases the upper bound can use products symmetric in the last two factors.

**Corollary 2.** For every nonzero complex three-tensor $S$ and every $k\ge1$,
$$
 \br\left(T^{\oplus k}\oplus S\right)
 \ \le\ 27 k+\br(S)
 \ <\ k\,\br(T)+\br(S).
 \tag{4}
$$
The left inequality is an equality if the dimension of the span of the first-mode slices of $S$ equals $\br(S)$. In particular,
$$
 \br\left(T^{\oplus k}\oplus\one^{\oplus s}\right)=27 k+s
 \qquad(k,s\ge1).
$$
Also $\lim_{k\to\infty}\br(T^{\oplus k})/k=27$.

*Proof from Theorem 1.* Let $h=\br(S)$. Approximate $S$ by sums of $h$ products. Pair one product in each approximation with $T$. This costs at most $28$ by (3) and linear maps on the three factors sending the added scalar product to the chosen product. Adding back the other $h-1$ products costs at most $h-1$. Tensors of border rank at most $28+h-1$ form a closed set by definition, so there is no boundedness assumption on the individual products. This proves the first inequality for $k=1$. Iteration proves it for all $k$. The strict inequality follows from (3).

The dimension of the slice span is the rank of the first flattening. It is a lower bound on border rank since matrix rank at most a fixed number is a closed condition. It adds on these direct sums, proving the equality assertion. Taking the scalar direct sum with $s=1$ and projecting it away bounds the border rank of $T^{\oplus k}$ between $27 k$ and $27 k+1$, giving the limit. $\square$

## 3. The Fourier sum

Write $\zeta=\exp(2\pi i/28)$ and $\chi_a(j)=\zeta^{aj}$ for $a,j\in G$. Use the order $B,U,\{0\}$ in the last two factors. For a nonzero parameter $t$ put
$$
 q_j(t)=\big((\chi_b(j))_{b\in B},\ (t^3\chi_u(j))_{u\in U},\ t\big).
$$
Let $e_g$ be the coordinate vectors of $\C^G$ for the first factor. Use the function
$$
 \delta(h)=0\ (h\in H),\qquad
 \delta(0)=2,\qquad
 \delta(z)=6\ (z\in Z).
$$

**Lemma 3.** As $t\to0$ the sum
$$
 \sum_{j\in G}
 \left(\frac{1}{28}\sum_{g\in G}t^{-\delta(g)}\chi_{-g}(j)e_g\right)
 \otimes q_j(t)\otimes q_j(t)
 \tag{5}
$$
converges to $T\oplus\one$, with the scalar summand at frequency zero.

*Proof.* Orthogonality of characters selects the entries whose two labels sum to $g$. Here are the possible powers of $t$ before subtracting $\delta(g)$.
$$
\begin{array}{c|c|l}
 \text{pair of blocks}&\text{exponent}&\text{sum set}\\ \hline
 B,B&0&H\\
 B,\{0\}&1&B\subset H\\
 \{0\},\{0\}&2&\{0\}\\
 B,U&3&B+U\subset H\cup\{0\}\\
 U,\{0\}&4&U\subset H\\
 U,U&6&\{4,7,10,13,16\}
\end{array}
$$
In particular $B$ contains none of $7-u,10-u$ for $u\in U$. All remaining exponents are nonnegative. The constant coefficients are exactly (2) and the scalar. $\square$

The weights in (5) implement two instances of the degeneration of Alman and Baitian Li [6, Theorem 17]. Apply it to the pair-sum tensor on $G$, with the frequency factor in their third slot. Retain $B\cup\{0\}$ on both sides and separate frequencies $7,10$ on $U$. In the retained block separate frequency zero on $\{0\}$. The disjointness conditions are the vanishing mixed entries in the table. The two parameters are $t^3,t$.

By projection, both border ranks in (3) are at most $28$. The first flattening gives equality for $T\oplus\one$. For $T$ it gives only $27$.

## 4. Rank-one points and their tangent spaces

A rank-one point of a matrix space is a nonzero rank-one matrix in that space, up to scale. For a column $p$ put $p^2=pp^{\mathsf T}$, with no complex conjugation. Write
$$
 p_j=(\chi_b(j))_{b\in B},\qquad j\in G.
$$

**Lemma 4.** The rank-one points of $W$ are precisely the $28$ distinct points $\diag(p_j^2,0)$. At each of these the tangent space of the affine cone of rank-one matrices meets $W$ only in the line of the point.

*Proof.* By (1) any rank-one matrix in $W$ lies entirely in $M$. Symmetry gives a square $v^2$ up to scale. Its entries satisfy
$$
 v_i v_j=v_k v_l \qquad (i+j=k+l\text{ in }G).
 \tag{6}
$$
All coordinates are nonzero. For clarity the table gives, for each $b$, a pair $(i,j)$ with $2b=i+j$. A nonzero $v_b$ forces both indicated coordinates to be nonzero.
$$
\begin{array}{c|ccccccccc}
 b&1&4&11&16&20&21&23&25&26\\ \hline
 i&4&11&1&11&1&16&20&1&1\\
 j&26&25&21&21&11&26&26&21&23
\end{array}
\tag{7}
$$
Every column leads to 1, and from 1 one reaches all columns.

Set $v_1=1$ and $v_{26}=s$. The equalities in the columns $1,26,23,20,11,21,4$ give successively
$$
 v_4=s^{-1},\quad v_{23}=s^2,\quad v_{20}=s^3,\quad
 v_{11}=s^6,\quad v_{21}=s^{12},\quad v_{16}=s^{23},\quad v_{25}=s^{-8}.
 \tag{8}
$$
Column 25 now gives $s^{-16}=s^{12}$, hence $s^{28}=1$. Every $p_j^2$ lies in $M$, and the normalized parameter $s=\chi_{25}(j)$ runs over all $28$ roots since 25 is coprime to $28$. This proves the list.

For the tangent claim take the affine chart with matrix entry $(1,1)$ equal to one. A rank-one matrix there is a column times a row with both leading entries one. If its tangent vector belongs to $W$, the variations outside $B$ vanish by the mixed entries against coordinate 1. The two variations on $B$ agree by symmetry of the first row and column. Thus (6) holds over the dual numbers for this variation. The divisions in (8) are still by units. Differentiating $s^{28}=1$ forces zero variation of $s$, hence of every coordinate by (8). The only affine cone tangent left before normalization is scaling. $\square$

Suppose now that $\br(T)\le27$. In each sufficiently close approximation by $27$ products the $27$ slices are independent. The matrix factors obtained from the last two slots are therefore independent and span the entire slice space of that approximation. It follows that $W$ is a limit of spaces spanned by $27$ rank-one matrices.

**Lemma 5.** After passage to a subsequence and relabelling, these matrices can be scaled so that their limits are $\diag(p_j^2,0)$ for all $j$ in $I=G$ with one index deleted.

*Proof.* Pass to limits in each projective matrix space by compactness. All limits belong to $W$ and are rank-one points. If two coincide, normalize in the chart of Lemma 4, take their nonzero difference and divide by its norm. A subsequential unit limit belongs to $W$ by convergence of the spaces. It is tangent to the rank-one locus since each two-by-two minor vanishes at both matrices. Indeed subtracting the two values and dividing by the norm of the difference gives the linearization at the common limit. Its $(1,1)$ entry is zero, contradicting Lemma 4. Thus we obtain $27$ distinct points of the list. $\square$

Multiplying the coordinates on $B$ on both sides of the matrices by $\chi_b(-j_0)$ for the missing $j_0$ translates the indices by $-j_0$ and preserves $W$, since it scales each $M_h$. Hence take $I=G$ with 0 deleted.

## 5. Products of functions on the punctured group

Let $\cB,\cH\subset\C^I$ be the spans of $\chi_b|_I$ and $\chi_h|_I$ respectively for $b\in B$ and $h\in H$. We omit restriction signs below. Write $1$ for the constant function. Every proper subset of the $28$ characters restricts to an independent set. Indeed a relation on $I$ extends to a function on $G$ supported at zero, whose Fourier coefficients would all be equal. One omitted character makes them all zero. In particular $1\notin\cH$.

**Lemma 6.** With pointwise multiplication,
$$
 \{f\in\C^I:f\,\cB\subset\cH\}=\cB+\C\,1 .
 \tag{9}
$$

*Proof.* The right hand side works since $B+B=H$ and $B\subset H$. Extend $f$ to $G$ in any way and write the extension as $\sum_a c_a\chi_a$. A function restricts into $\cH$ exactly when its three Fourier coefficients at $0,7,10$ are equal, by the observation above. Thus for each $b\in B$ the three coefficients at the following indices must be equal.
$$
\begin{array}{c|ccccccccc}
 b&1&4&11&16&20&21&23&25&26\\ \hline
 -b&27&24&17&12&8&7&5&3&2\\
 7-b&6&3&24&19&15&14&12&10&9\\
 10-b&9&6&27&22&18&17&15&13&12
\end{array}
\tag{10}
$$
The columns meet in a connected pattern. For example, from the column of 1 one reaches 4, 11 and 26 directly, then 25, 21, 16 and 23, then 20. The entries cover precisely the complement of $B\cup\{0\}$. Subtracting their common coefficient from every $c_a$ leaves the restriction unchanged and proves (9). $\square$

## 6. The obstruction to a shorter approximation

We give the linear algebra step separately. It allows the two sides of each product to converge at unrelated rates.

**Lemma 7.** Let $M,N$ be spaces of square matrices of sizes $p,q$, with $N\ne0$. Write $m=\dim M+\dim N$. Suppose that $m$ independent products of columns and rows span spaces tending to $M\oplus N$. Suppose the factors converge, with the two factors of term $j$ both tending to the column $a_j$ extended by $q$ zeros, using transpose on the row side. Let $\cB\subset\C^m$ be the span of the rows of the array with columns $a_j$. Assume these rows are independent, put $\cH=\Span(\cB\,\cB)$, and suppose that

* $\dim\cH=\dim M$,
* $1\notin\cH$ and (9) holds on the set of $m$ terms.

Then $N$ contains a rank-one matrix.

*Proof.* Use an index $\nu$ for the approximations. Collect the left and right columns into arrays
$$
 \begin{pmatrix}A_\nu\\ X_\nu\end{pmatrix},\qquad
 \begin{pmatrix}D_\nu\\ Y_\nu\end{pmatrix},
$$
with the terms indexing the columns. Thus $A_\nu,D_\nu$ approach the same matrix of row rank $p$, and $X_\nu,Y_\nu$ approach zero. Subtract from each row of $X_\nu$ its orthogonal projection onto the rows of $A_\nu$ for the usual Hermitian inner product. Do the same for $Y_\nu$ using $D_\nu$. Each operation is a linear shear in the corresponding factor tending to the identity, since the limiting rows are independent. The limit space is unchanged. We keep the notation for the modified arrays.

Let $\epsilon_\nu,\eta_\nu$ be the Euclidean norms of the full arrays $X_\nu,Y_\nu$. Both are positive eventually, since if either array vanished along a subsequence the lower right block of the limit space would vanish. After taking a subsequence suppose
$$
 X_\nu/\epsilon_\nu\longrightarrow X,\qquad
 Y_\nu/\eta_\nu\longrightarrow Y .
$$
Both limits have norm one, with rows orthogonal to $\cB$.

For weights $c=(c_j)\in\C^m$ let $P_\nu(c)$ be the corresponding linear combination of the products. The entry in row $i$ and column $l$ is the bilinear pairing of $c$ with the pointwise product of row $i$ of the left array and row $l$ of the right array. We use no conjugation in this pairing. Select $\dim M$ entries of the upper left block whose limiting row products give a basis of $\cH$. These entries are coordinates on $M$. Indeed the limiting products $a_j a_j^{\mathsf T}$ lie in $M$ and the selected entries on them have rank $\dim M$.

Let $K_\nu$ be the space of weights giving zero on those selected entries. By the fixed rank of these tests for large $\nu$, $K_\nu$ tends to the annihilator $K$ of $\cH$ under the bilinear pairing. Also
$$
 P_\nu(K_\nu)\ \longrightarrow\ 0\oplus N .
 \tag{11}
$$
In fact the spaces on the left have dimension $\dim N$ by independence. Every limiting space is in $M\oplus N$ and has zero selected entries, so must be $0\oplus N$.

For every $c\in K$ take $c_\nu\in K_\nu$ tending to $c$. The lower right block of $P_\nu(c_\nu)$ is
$$
 X_\nu\diag(c_\nu)Y_\nu^{\mathsf T},
$$
of norm $O(\epsilon_\nu\eta_\nu)$. The same bound holds for the entire matrix by (11). Indeed the projection to that block is uniformly bounded below on the unit spheres of the approaching spaces, as is seen by taking a subsequential unit limit if the bound fails. The two mixed blocks divided respectively by $\epsilon_\nu$ and $\eta_\nu$ therefore tend to zero. In particular
$$
 X\diag(c)D^{\mathsf T}=0,\qquad A\diag(c)Y^{\mathsf T}=0 ,
$$
where $A,D$ are the limits of $A_\nu,D_\nu$. This holds for every $c\in K$. Thus the product of each row of $X$ or $Y$ with every row of $A=D$ belongs to $\cH$, by double annihilation.

By (9) write the rows of $X$ as $x_i\,1+f_i$, with $f_i\in\cB$, and those of $Y$ as $y_l\,1+g_l$, with $g_l\in\cB$. Both coefficient vectors $x,y$ are nonzero since $X,Y$ have norm one and their rows are orthogonal to $\cB$. Equation (9) also gives $\cB\subset\cH$ by using the constant function. Hence modulo $\cH$ each row product is $x_i y_l\,1$.

Choose $c\in K$ with $\sum_j c_j=1$, possible since $1\notin\cH$. Divide $P_\nu(c_\nu)$ by $\epsilon_\nu\eta_\nu$. These matrices are bounded, and any subsequential limit lies in $0\oplus N$ by (11). Its lower right block is
$$
 X\diag(c)Y^{\mathsf T}=xy^{\mathsf T}.
$$
This is nonzero and has rank one. $\square$

*Proof of Theorem 1.* Under the assumption $\br(T)\le27$, use the spaces and the $27$ limits in Lemma 5. The factors can be chosen to converge individually to the indicated vectors, using a nonzero entry as in the chart of Lemma 4 and rescaling. In Lemma 7 the limiting rows are the restrictions of the nine characters indexed by $B$. They are independent, and their products span the $25$-dimensional space $\cH$ of Section 5. All hypotheses hold by Lemma 6. We obtain a rank-one matrix in $N$, contradicting (1). With Lemma 3 this proves (3). $\square$

## 7. Border rank of every sum of copies

The two border rank bounds at the end of Section 2 differ by one. We now determine which is attained.

**Theorem 8.** For every positive integer $k$,
$$
  \br(T^{\oplus k})=27 k+1.
  \tag{12}
$$
More generally, let $D$ be any space of square matrices containing no rank-one matrix, with $\dim D\ge 2k$. Then
$$
  W_* = M^{\oplus k}\oplus D
  \tag{13}
$$
is not a limit of spaces spanned by $m_* = 25 k+\dim D$ rank-one matrices.

In fact $N^{\oplus k}$ contains no rank-one matrix, so the assertion about spaces gives the lower bound in (12) by the slice argument preceding Lemma 5. The upper bound is Corollary 2.

Here is the problem with applying Lemma 7 one block at a time. A rank-one point forced outside one copy of $M$ could belong to another copy. We will keep track of such points. When a group of approaching products forces a point, the original products in that group are kept with rescaled factors. This lets the point be used in a later application of the same argument.

Suppose to the contrary that $W_\nu\to W_*$ with a basis of $m_*$ products $x_l y_l^{\mathsf T}$ at each stage. We suppress the dependence of the vectors on $\nu$. Refer to the copies of $M$ as the old blocks. Each limiting product line must lie in just one old block. At such a point the mixed entries of a tangent vector force the variations outside that block to vanish if the tangent belongs to $W_*$. Hence the argument of Lemmas 4 and 5 applies. We may suppose that both vectors of each product tend to the same $p_j$ in one block, extended by zero elsewhere, with no repetition of the pair (block, index). Call the basis elements the original products. We will take subsequences and apply linear changes tending to the identity, acting on all original products in each factor.

### Scaled rows

Take some old blocks as internal. In one application we also take a line in one further old block as internal, using a basis there starting with a specified $p_j$. All remaining coordinates are called exterior. Select one entry per $h\in H$ in each full internal block, as in Section 6, and the single entry on the line if present. Let $m$ be their total number. On $W_*$, projection to the selected entries together with the square block on the exterior coordinates is injective. In the case of the line, a matrix in the further block vanishing after projection modulo the line on both sides is tangent to the rank-one cone at $p_j^2$. Lemma 4 reduces this kernel to the scaling line, detected by the selected entry. Thus, also on $W_\nu$ for large $\nu$, the norm of a matrix is at most a fixed constant times the norm of these projections.

Take a set $I$ of indices of original products. Assign nonzero bounded complex weights $a_l,b_l$ to the terms $l\in I$, and $A_i,B_i$ to the internal blocks $i$, including the line when used. These weights may vary with $\nu$ and need not be bounded away from zero. Use the following arrays, with columns indexed by $l$.
$$
\begin{array}{c|cc}
&\text{left}&\text{right}\\\hline
\text{internal, block }i&A_i x_{l,i}/a_l&B_i y_{l,i}/b_l\\
\text{exterior}&x_{l,\mathrm{out}}/a_l&y_{l,\mathrm{out}}/b_l
\end{array}
\tag{14}
$$
The subscripts denote the indicated coordinate projections. Require that the two internal arrays converge to the same matrix with independent rows, and the exterior arrays converge to zero. Write $C\subseteq\C^I$ for the span of the limiting internal rows and $J=\Span(CC)$ for the span of their pointwise products. Require that the limiting row products corresponding to the $m$ selected entries form a basis of $J$. For function spaces put
$$
 (J:C)=\{f\in\C^I:f C\subseteq J\}.
$$

**Lemma 9.** Suppose the requirements on (14) hold and $|I|>m$. Subtract from each exterior row its orthogonal projection onto the internal rows on the same side, using the scaled arrays. The two resulting exterior arrays have positive norms $\epsilon,\eta$ eventually. Divide them by these norms and pass to limits. The limiting rows belong to $(J:C)$ and are orthogonal to $C$.

In particular $(J:C)=C$ is impossible. Suppose instead that
$$
 C\subseteq J,\qquad 1\notin J,\qquad (J:C)=C+\C\,1 .
 \tag{15}
$$
Then the two normalized limits have the form $u\,1^{\mathsf T}$ and $v\,1^{\mathsf T}$ modulo rows in $C$, with $u,v\ne0$. If all internal blocks are full, $uv^{\mathsf T}$ is a rank-one matrix in a single exterior old block.

*Proof.* The projection subtractions are ambient shears tending to the identity. Indeed their coefficients in the scaled internal bases tend to zero, and to perform a subtraction in the original coordinates one multiplies those coefficients by the bounded $A_i$ or $B_i$. The injectivity estimate persists. Vanishing of one exterior array would give a nonzero combination of the $|I|$ independent products killing both the $m$ selected entries and the entire exterior block.

For any $d$ annihilating $J$ under the bilinear pairing choose $d_\nu\to d$ killing the moving selected row products in (14). This is possible by independence. Put
$$
 P_\nu=\sum_{l\in I} \frac{d_{\nu,l}}{a_l b_l}\,x_l y_l^{\mathsf T}.
 \tag{16}
$$
The selected entries vanish since the common multiplier on a selected entry of block $i$ is $A_i B_i\ne0$. The exterior square block is $O(\epsilon\eta)$, hence so is the whole matrix. Multiply each mixed block by its internal weight $A_i$ or $B_i$. Dividing by the norm of the corresponding exterior array gives a limit of zero. As in Lemma 7, this puts the normalized limiting rows in $(J:C)$.

Under (15) the constant parts are nonzero by orthogonality and normalization. Choose $d$ with $\sum d_l=1$. In the exterior block of $P_\nu/(\epsilon\eta)$ the limit is $uv^{\mathsf T}$ because all products involving an internal row are killed by $d$. The matrices are bounded and every subsequential limit belongs to $W_*$. For full internal blocks the exterior projection is a direct sum of old blocks and $D$, giving the last assertion. $\square$

In this last situation we can arrange that the two scaled exterior arrays **without** division by $\epsilon,\eta$ converge to the same nonzero column $p_j$ repeated at every index in $I$, supported in the exterior old block just obtained. Indeed first subtract the internal parts of the normalized limits by further shears with coefficients of size $O(\epsilon)$ and $O(\eta)$ in the scaled bases. Write $u=\lambda p_j,\ v=\mu p_j$ by Lemma 4. Multiply all $a_l,A_i$ by $\lambda\epsilon$ and all $b_l,B_i$ by $\mu\eta$. This leaves the scaled internal arrays unchanged. We say that this list of products with these weights supplies the label $j$ at that exterior block. The internal blocks used for it stay with the list.

### Combining lists

On either $27$ or $28$ distinct labels in one old block, the nine character rows are independent. Their span $C_0$ and product span $J_0$ satisfy (15) and $\dim J_0=25$. For $27$ labels use translation and Lemma 6. For all $28$ labels the coefficients in each column of (10) must vanish, giving the same multiplier space. Neither choice of $J_0$ contains a coordinate indicator. Indeed, a function supported on at most two points of the full group, with Fourier coefficients zero at $0,7,10$, is zero. The coefficients of a two-point function would have to be opposite and the characters of indices 7 and 10 separate points jointly.

At a block being considered, a label can come from an original product there or from a list already supplying it. Require all the underlying terms to be distinct, the internal blocks of the lists to be disjoint and the destination to be outside those blocks. Each such list has the internal row and selected-entry properties of (14), satisfies (15), and has more terms than selected entries.

**Lemma 10.** With these requirements, two equal labels at the destination are impossible. Given $27$ or $28$ distinct labels, the underlying products can be combined with the destination block to satisfy the hypotheses of Lemma 9 with (15) and full internal blocks.

*Proof.* For the distinct labels take the whole destination as an additional internal block. For the duplicate test, take only the two purportedly equal labels and use the line of their common $p_j$ as the additional internal block. The limiting row at the line in the two-label test is $(1,1)$, so $C_0=J_0=\C(1,1)$ in this case. Again there is no coordinate indicator in $J_0$.

Use the existing weights of each list and unit weights for the additional internal block and any original products used directly at the destination. In (14), rows internal to a list extend by zero off its terms in the limit. Indeed the other lists have scaled exterior limits supported at the destination, and the internal block weights stay bounded. The destination rows simply repeat their value on each list. The remaining exterior arrays tend to zero.

For a function $f$ on the chosen labels write $\widetilde f$ for this repetition. With $h$ indexing the incoming lists, the resulting spaces are
$$
 C=\left(\bigoplus_h C_h\right)\oplus\widetilde C_0,\qquad
 J=\left(\bigoplus_h J_h\right)\oplus\widetilde J_0 .
 \tag{17}
$$
The sums are direct since $1\notin J_h$ and $C_h\subseteq J_h$. Products of a row on a list with a repeated row belong to $C_h$, proving the product formula. Hence the internal rows are independent and the selected products form a basis of $J$. The number of terms exceeds the number of selected entries, since even before expanding the lists there are more labels than selected entries in the additional block.

If $f C\subseteq J$, multiplication by $C_h$ gives a function supported on the terms of list $h$. By (17) it lies in $J_h$, since $J_0$ contains no coordinate indicator. Thus the restriction of $f$ there is in $C_h+\C 1$. Subtracting internal functions leaves a repeated function. Its multiplier test is exactly that for $(J_0:C_0)$ by (17). For the duplicate test this gives $(J:C)=C$, impossible by Lemma 9. For the distinct labels it proves (15), since $1\notin J_0$ gives $1\notin J$. $\square$

### Counting the labels

Start with all $k$ old blocks active. Each original product gives its label at the block of its limit. While an active block has $28$ labels, combine all of them by Lemma 10 and use Lemma 9 to supply one label elsewhere. Remove the processed block from the active set. A label used in this combination is replaced, together with all other labels there, by this single supplied label. Thus the current lists stay disjoint.

For the duplicate test, we retain also the data of the earlier lists inside a combination. Their limiting properties are preserved. In fact, on the terms of any constituent list, divide a shear performed for the combination by the constituent term weights as in (14). The changes tend to zero since the scaled internal rows of the combination are bounded, the coefficients tend to zero and the ratio of combined to constituent term weights stays bounded. On a disjoint list, the columns in the source blocks of the shear divided by that list's term weights are bounded as well. The same estimates apply to shears using a union of disjoint combinations. These observations include the extra shears after Lemma 9. There are only finitely many steps.

The supplied label must go to an active block. A removed block in the combination is internal, hence cannot be the destination. Any other removed block had all $28$ labels when processed. Its matching label came from an original product or a list disjoint from the combination. This would give the duplicate excluded by Lemma 10. For the same reason the supplied label is distinct from every label at its active destination.

Each step removes one block and decreases the number of active labels by $27$. Initially there were $m_*\ge 27 k$ labels. The last active block cannot be processed with $28$ labels since there would be no exterior old block. Thus, in the absence of a contradiction so far, a positive number of active blocks remain with exactly $27$ labels each.

### A chain of blocks

Choose one of the remaining active blocks and combine its $27$ labels by Lemma 10. Lemma 9 requires an exterior label. It cannot go to a previously removed block. Such a block is either internal to the combination or has all $28$ labels on record in a disjoint branch. In the latter case the matching label gives the duplicate test, as before.

The destination must therefore be another active block. Before receiving the label it had $27$ labels. By the duplicate test it now has $28$. Combine all of them, retaining the incoming list, and again use Lemma 9.

Continue by processing the destination of the preceding step. Every block of this chain is internal to the growing combination, including the initial block where one label was missing. All blocks removed **before** the chain had every label and the same duplicate test still applies. Thus each step requires another active block outside the chain. This is impossible in a finite set. If only one active block remained at the start, the contradiction already occurs at the first step. This proves Theorem 8. $\square$

## 8. The two pieces separately

Write $A$ and $B'$ for the tensors with slices $M_h$ and $N_z$ respectively, so that $T=A\oplus B'$. For nonnegative $a,b$ put $S_{a,b}=A^{\oplus a}\oplus (B')^{\oplus b}$. The ordinary tensor rank, denoted by $\mathrm R$, is the least number of products in an exact expression.

**Proposition 11.** We have
$$
 \br(S_{a,b})=
 \begin{cases}
 25 a+2b& a>b,\\
 25 a+2b+1 & 1\le a=b\ \text{or}\ b=a+1 .
 \end{cases}
$$
For all $a,b$ and integers $s\ge0$ the ordinary rank is
$$
 \mathrm R(S_{a,b}\oplus\one^{\oplus s})=25 a+4b+s.
$$

*Proof.* The rank of $A$ equals its first flattening rank $25$, since the squares $p_j^2$ span $M$ by the character calculation. For $B'$ the invertible slice gives border rank at least three. Multiply the two slices on the right by $N_{10}^{-1}$. They become the identity and a single nilpotent Jordan block of size three. A perturbation of the latter to distinct eigenvalues gives simultaneous diagonalization, hence border rank three.

For $a>b$ apply Corollary 2 to $b$ copies of $T$ with the remaining copies of $A$ as partner, or use the calculation for $A$ alone if $b=0$. For $b=a+1$ use the partner $B'$ for the upper bound and Theorem 8 with $D=N^{\oplus b}$ for the lower bound when $a\ge1$. The other cases have already been proved.

For exact rank the additivity for a two-slice summand is classical, by Ja'Ja' and Takche as discussed in [1, §1]. It also follows here from [1, Theorem 4.17] since the concise pencil has rank at most four. Here is a direct verification for these tensors. Four squares span a space containing the pencil (1). Take the columns $(1,t,t^2)^{\mathsf T}$ for the four fourth roots of unity and extract coefficients of exponents 1 and 2 modulo four. This proves the upper bound.

Suppose $r$ products give an exact expression. Their matrix factors span a space containing the slices. Projection to the full $3b$-by-$3b$ submatrix on the $B'$ coordinates, including the entries between different blocks, kills at least $25 a+s$ dimensions from the other slices. For $b>0$ its image is spanned by rank-one matrices and contains the two simultaneous sums of the pencil slices. As above, up to a right multiplication these sums are $I_n$ and $J$, the sum on disjoint blocks of $b$ nilpotent Jordan blocks of size three, where $n=3b$.

Let the image have dimension $n+e$. Choose a rank-one basis from the projected products. For generic $z$ the coefficients of $I_n+zJ$ on the used products are nonzero, discarding products unused by either matrix. Right multiply by $(I_n+zJ)^{-1}$ and absorb these coefficients on the left. Thus
$$
 I_n=U V^{\mathsf T},\qquad J'=J(I_n+zJ)^{-1}=U\Lambda V^{\mathsf T}
$$
with at most $n+e$ columns and $\Lambda$ diagonal. Take any $n$ independent columns of $U$ and let $F$ be diagonal in that basis with the corresponding diagonal entries of $\Lambda$. Then $K=J'-F$ has rank at most $e$ by subtraction. The space $Z'=\ker J'$ has dimension $b$ and is contained in $\im J'$. For $\pi$ the quotient by $\im F$, the map
$$
 Z'\longrightarrow(\im F\cap\im K)\oplus\pi(\im K),\qquad
 w\longmapsto(Fw,\pi w)
$$
is well defined since $J'w=0$ and $w\in\im J'$. It is injective since $\ker F\cap\im F=0$. The target has dimension $\mathrm{rank}(K)$, giving $e\ge b$. Consequently $r\ge 25 a+s+4b$, as required. $\square$

### Adding a single matrix

For $q\ge1$, write $E_q$ for the tensor with one slice $I_q$. By restricting and changing bases, a single matrix of rank $q$ in a separate summand gives the same rank questions.

**Proposition 12.** The border rank of $A\oplus E_q$ equals its first flattening rank exactly when $q\le8$. More precisely,
$$
  \br(A\oplus E_q)=26\quad(1\le q\le8),\qquad
  \br(A\oplus E_9)=27.
$$
For each $k\ge1$, the cutoff $2k$ on $\dim D$ in Theorem 8 is sharp. For every integer $0\le d<2k$ there is a space $D$ of dimension $d$ without rank-one points for which the space in (13) is a limit of spans of $25k+d$ products.

*Proof.* Delete two labels from $G$ and let $C$ be the $9$-by-$26$ matrix of the remaining columns $p_j$. The restricted characters of $H$ are independent. As in Section 7, a relation would extend to a function supported on the two missing points, with coefficients zero at $0,7,10$. Thus the columns squared span $M$ and have just one relation
$$
 C\diag(\lambda)C^{\mathsf T}=0,\qquad \lambda\ne0.
$$
Extend $\lambda$ by zero at the two deleted points. Its Fourier expansion is
$$
 \lambda_j=a+b'\chi_{-7}(j)+c\chi_{-10}(j).
$$

We need two properties. The columns on the support of $\lambda$ always span $\C^9$, and for some deletions all $26$ weights are nonzero. Indeed, when all three coefficients are nonzero, the circle $|a+b'w|=|c|$ meets $|w|=1$ in at most two points. For each such $w=\chi_{-7}(j)$ the value of $\chi_{-10}(j)$ is determined, and the pair determines $j$. When $a=0$ there is at most one zero, since $3$ is coprime to $28$. When $b'=0$ there are at most two. A single nonzero coefficient gives no zeros. The remaining case $c=0$ gives seven zeros in one residue class modulo four. A function supported on this class has Fourier support invariant under addition of $7$, by multiplying by $\chi_7$. No orbit of this shift is contained in $B$. Thus the nine rows remain independent on the support in this case too. Deleting $0,1$ excludes the seven-zero case.

For this last deletion the rows of $C$ span a totally isotropic space $V$ for the nondegenerate bilinear form with matrix $\diag(\lambda)$. The form on $V^\perp/V$ is nondegenerate of dimension $26-2\cdot9=8$. Take lifts of two dual bases and retain the first $q\le8$ rows in each, making arrays $X,Y$. Append $tX,tY$ below $C$ on the left and right respectively. The products of corresponding columns tend to the squares spanning $M$. Their combination with coefficients $\lambda_j/t^2$ gives exactly $I_q$ in the new block and zero elsewhere. This proves the upper bound of $26$, matching the first flattening.

Conversely suppose $q>8$ and $26$ terms suffice in the limit. The argument of Lemmas 4 and 5 applies with $\C I_q$ in place of $N$, since this line contains no rank-one point. After taking limits in the charts, the columns of the two arrays have the form
$$
 \begin{pmatrix}A_\nu\\ X_\nu\end{pmatrix},
 \quad\begin{pmatrix}D_\nu\\ Y_\nu\end{pmatrix},
 \qquad A_\nu,D_\nu\to C,\quad X_\nu,Y_\nu\to0
$$
for some deletion of two labels. Take diagonal weights $\Delta_\nu$ whose combination tends to $\diag(0,I_q)$. Then $s_\nu=\|\Delta_\nu\|\to\infty$ by the lower right block. Pass to a limit $\Delta_\nu/s_\nu\to\diag(\lambda)$, necessarily a nonzero relation as above. Choose fixed matrices $F,L$ with
$$
 C\diag(\lambda)F=I_9,\qquad LC^{\mathsf T}=I_9.
$$
These exist by the support calculation. Now
$$
 \begin{pmatrix}
 A_\nu\Delta_\nu\\ L\\ X_\nu\Delta_\nu
 \end{pmatrix}
 \begin{pmatrix}
 F/s_\nu & D_\nu^{\mathsf T}&Y_\nu^{\mathsf T}
 \end{pmatrix}
 \ \longrightarrow\ I_{18+q}.
$$
The four blocks involving $\Delta_\nu$ without the divisor $s_\nu$ are exactly the blocks of the chosen combination. The other five limits follow from the displayed normalizations. The product factors through dimension $26$, impossible. Adding a single product to the case $q=8$ gives the matching upper bound at $q=9$.

Finally if $d=2b<2k$, take $D=N^{\oplus b}$ and use Proposition 11. If $d=2b+1<2k$, take $D=N^{\oplus b}\oplus\C I_2$. Use one old block with $E_2$ at cost $26$ in border rank, and the remaining $k-b-1$ unpaired old blocks at cost $25$ each. Pair this nonzero partner with $b$ copies of $T$ by Corollary 2 if $b>0$. The total is at most $26+25(k-b-1)+27b=25k+d$, as required by the first flattening. The resulting approximations give convergence of the spaces since the slices stay independent. Every nonzero element of either choice of $D$ has rank at least two. $\square$

## 9. Verification

**Computational result 13.** The constant part of (5) agrees with $T\oplus\one$ on all $4732$ coordinates, with $87$ nonzero entries and no negative powers. In the chart of (8), the absolute determinant of the exponent relations from (7) with column 16 omitted is $28$, and (10) links $18$ indices.

*Proof.* The program `verify/check.py` recomputes the sums of labels and exponents, tests (7) and (8), uses integer elimination on the relations and takes the transitive closure of the triples in (10). The row of the exponent matrix indexed by $b$ represents $2e_b-e_i-e_j$ with the coordinate of 1 omitted. These checks are redundant to the hand proof. $\square$

**Computational result 14.** Testing (9) over the fields of orders $29$ and $113$ gives dimension ten on the left for every deleted sample. Both fields have primitive $28$th roots of unity.

*Proof.* For each field, `verify/stress.py` checks the root order and constructs two independent linear equations annihilating the restricted frequency space. It multiplies them by each of the nine character rows and checks that the resulting system has rank seventeen on $27$ samples. It checks all ten proposed basis vectors and their independence. $\square$

The second program also computes all the Fourier sums by polynomial remainders modulo
$$
 \Phi_{28}(X)=X^{12}-X^{10}+X^8-X^6+X^4-X^2+1,
$$
checks all $510$ nonempty proper supports of $v$ against (6) and expands another exponent minor by permutations. It tests the pencil in both finite fields, tries $11$ corrupted inputs and checks refusal under Python optimization. Neither program reads saved results.

To reproduce, unpack the archive and run the following from its top directory with Python 3.8 or later and assertions enabled. The scripts use only the standard library. In the recorded runs each took less than one second on an Apple M5 Max with single-process matrix arithmetic. See `logs/` for individual timings.

    python3 verify/check.py
    python3 verify/stress.py

The expected lines are

\begingroup\scriptsize

    All 4732 coordinates agree, with 87 nonzero entries.
    The relation determinant has absolute value 28 and 18 coefficients are linked.
    Checked the cyclotomic sums, 510 proper nonempty supports and all 56 puncture systems.
    Rejected 11 mutations and checked optimized execution and import refusal.

\endgroup

### Formal proof

Lean 4.34.1 with mathlib at the revision in the archive checks Theorem 1 and Corollary 2. In particular it checks the obstruction to *all* unrestricted shorter approximations over $\C$. The formal definition uses the closure of sums of products for the usual topology on the entries. The proof establishes membership at $28$ and excludes every smaller number of products. The two vector factors of a proposed approximation are separate variables.

Here is the change of language from the proof in Sections 3–6. Instead of choosing simultaneous subsequences, use the field of germs of complex sequences along a fixed free ultrafilter on the natural numbers. Equality means equality on a set belonging to the ultrafilter. Write $x\to z$ when the germ has the finite limit $z$ along this filter. For every nonzero finite family of germs, division by a suitable member gives finite limits, with that member reducing to one. To see this choose an index of maximum modulus on a set in the filter and use compactness of the closed unit disk. This also gives a matrix argument. If a system has independent columns in the limit, its columns are independent over the field of germs. Moreover, if a linear combination tends to zero, so do its coefficients. Divide by a maximal coefficient and examine an entry with nonzero normalized limit.

Apply this argument to the square system of selected entries of the approaching slices. The limits of those entries determine the limit of a combination whenever they are finite. The formal proof uses fixed dual Fourier tests in place of orthogonal projection in Lemma 7. After an infinitesimal shear the exterior rows vanish on the tests for $\cB$. Normalize the left and right arrays separately. Choose weights converging to the chosen dual Fourier test and annihilating the 25 selected moving entries of the old block. Divide the resulting combination by the product of the two normalizing factors. All selected entries now have finite limits, so every mixed entry has a finite limit too. Multiplying back by one normalizing factor forces the corresponding normalized mixed condition of (9). The tests leave only constant rows. The bottom block then gives the forbidden rank-one matrix.

The file `lean/Challenge.lean` checks the solution declarations against the stated types. Its interface includes both rank equalities using the masks in (2), the zero-one entries, the last-two-slot symmetry, the upper bounds using equal factors, the failure of the scalar assertion, the partner inequality for arbitrary finite formats, the equality for a sharp first flattening, the diagonal partners and the limit in Corollary 2. The individual internal lemmas are not asserted to have the same generality as the paper lemmas. In particular the formal proof uses the actual pencil (1).

Use an already built mathlib checkout at the following commit.

    d13f23b723b8a846827a245b89c10fc7d3f11612

Set `PACKAGE` to the absolute path of the unpacked directory and run in that checkout

    lake env sh "$PACKAGE/lean/check.sh"

The build took about 38 seconds with three threads per invocation on the same machine. The full outputs of `#print axioms` are in `lean/axioms.log`. Each listed declaration uses only `propext`, `Classical.choice` and `Quot.sound`. The optional fresh replay uses the Lean kernel again.

## 10. Scope and limits

The main result concerns complex border rank. The entries are integers, but (5) uses complex roots of unity. We do not infer a statement about real rank. The ordinary rank calculation in Section 8 has its own proof. We do not assert minimality of the format. The results for an arbitrary partner in (4) give an inequality in general. We do not address the general case $b\ge a+2$ of the border rank calculation in Proposition 11.

Theorem 8 and Propositions 11 and 12 are proved on paper and have not been formalized. In particular, the list combinations and the final chain in Section 7 require assessment from the paper. The modular tests alone do not prove (9) over $\C$. The formal proof handles the complex case of the main counterexample independently. The manuscript has been checked with AI assistance and has not been peer reviewed. The historical examples of [3] are cited through [1, §1] and [4, §2.4]. We did not consult the full text of [3] or the original paper of Ja'Ja' and Takche. The historical comment on two-slice summands follows [1, §1]. The two programs and the supplied Lean sources are original to this paper and are included under the MIT license. Lean and mathlib are separate dependencies.

## 11. AI disclosure

Text and code were produced with substantial help from AI systems. The author directed the work. OpenAI Codex was used in finding the example, developing and testing the proofs, writing the formalization and preparing the manuscript.

## References

\raggedright

1. Jarosław Buczyński, Elisa Postinghel and Filip Rupniewski. *On Strassen's rank additivity for small three-way tensors*. 2019. [arXiv:1902.06582v2](https://arxiv.org/abs/1902.06582v2).
2. Jianze Li. *Rank and Border Rank Additivity of Complex Tensors with a Hankel Summand*. 2026. [arXiv:2610.24982v1](https://arxiv.org/abs/2610.24982v1).
3. Arnold Schönhage. *Partial and Total Matrix Multiplication*. SIAM Journal on Computing, 1981. [doi:10.1137/0210032](https://doi.org/10.1137/0210032).
4. Matthias Christandl, Fulvio Gesmundo, Mateusz Michałek and Jeroen Zuiddam. *Border rank non-additivity for higher order tensors*. 2021. [arXiv:2007.05458v2](https://arxiv.org/abs/2007.05458v2).
5. Jarosław Buczyński and J. M. Landsberg. *Ranks of tensors and a generalization of secant varieties*. 2012. [arXiv:0909.4262v5](https://arxiv.org/abs/0909.4262v5).
6. Josh Alman and Baitian Li. *Asymptotic Rank Speedup Theorems, Revisited*. CCC 2026, LIPIcs 383, article 36. [doi:10.4230/LIPIcs.CCC.2026.36](https://doi.org/10.4230/LIPIcs.CCC.2026.36).
