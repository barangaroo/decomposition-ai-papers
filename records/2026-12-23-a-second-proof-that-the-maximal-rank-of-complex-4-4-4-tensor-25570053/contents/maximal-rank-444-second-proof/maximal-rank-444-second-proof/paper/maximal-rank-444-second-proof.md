---
title: 'A second proof that the maximal rank of complex 4 × 4 × 4 tensors is eight'
author: "Aditya Reddy Pullagurla (decomposition.ai)"
date: "23 December 2026 · Preprint, not peer reviewed · DOI 10.5281/zenodo.25570053"
geometry: margin=0.95in
fontsize: 11pt
header-includes:
  - \usepackage{amsmath,amssymb}
  - \usepackage{tikz}
  - \usetikzlibrary{arrows.meta,positioning}
  - \setlength{\emergencystretch}{2em}
---

# Abstract

Every tensor in $\mathbb C^4\otimes\mathbb C^4\otimes\mathbb C^4$ is a sum of at most eight simple tensors, and multiplication in the exterior algebra on two generators needs eight, so the maximal rank in this format is eight. **This result is not new.** Atkinson and Lloyd reported in 1980 that the maximum is eight or nine [4, p. 21], citing unpublished work of Lloyd. A proof of that interval, with the same exterior-algebra example, was posted by Open Math Results on 7 December 2026 [9]. K. Josefsson's manuscript in the GitHub repository `kejace/maxrank-444`, dated 13 December 2026 [8], proves that the maximum is eight over every algebraically closed field of characteristic zero, and the Lean formalization in the same repository checks the complex case. We give a second proof over $\mathbb C$ that takes a different route to the upper bound. Assuming rank above eight, we test whether four rank-one matrices covering a pencil of slices can adjust the complementary pencil so that its determinant becomes squarefree, which by the criterion of Atkinson and Lloyd gives eight terms. Failure of the test in all directions forces a common block form. A quadratic matrix identity reduces the last case to a single tensor, for which we give an explicit rational decomposition into eight terms. Section 11 states what the proofs share and where they differ. The proof is on paper; exact computer checks cover its finite identities only. We claim no priority.

# 1. The question

How many product vectors are needed to express an arbitrary pure state of three four-level systems as a complex linear combination? In tensor language, let $A,B,C$ have dimension four over $\mathbb C$. The ordinary rank $R(T)$ of $T\in A\otimes B\otimes C$ is the least $r$ for which
$$T=\sum_{i=1}^r a_i\otimes b_i\otimes c_i.$$
Scalar coefficients can be absorbed into the vectors. Normalizing a nonzero state therefore has no effect on its rank.

**Theorem 1.** The maximum of $R(T)$ on $A\otimes B\otimes C$ is eight.

**Earlier work.** Theorem 1 is not new, and this paper is a second proof of it. Atkinson and Lloyd [4, p. 21, between Theorems 1 and 2] write that $8\le r(4,4,4)\le9$ over the complex field is known from unpublished work of Lloyd. We have not seen Lloyd's argument. Their Theorem 2 [4] bounds the rank of an $n\times n\times p$ tensor by $\lceil p/2\rceil n$ when the slice determinant is nonzero and has no repeated factor; for $p=4$ this is $2n$. This squarefree criterion drives our upper bound. Open Math Results [9] posted on 7 December 2026 a proof of $8\le r(4,4,4)\le9$, with the exterior-algebra example of Proposition 2 and a lower bound by substitution.

The exact value was first stated and proved by K. Josefsson in the public GitHub repository `github.com/kejace/maxrank-444` [8]. Its manuscript is dated 13 December 2026. The first commit, `1c26e55` of 13 December 2026, 10:33 UTC, already contains that manuscript and a Lean 4 formalization of the complex statement, which the repository reports as checked using only the standard axioms. Theorem 1.1 of [8] asserts the value for every algebraically closed field of characteristic zero, deducing it from the complex case by a transfer argument. Its lower bound adapts the example and substitution argument of [9]. The manuscript states that its upper bound is independent of [9]. We cite [8] at revision `643804e` of 14 December 2026, 17:00 UTC. We have not rebuilt its Lean files.

By the author's account the argument below was completed before the author read [8]. The earliest dated record of it is from 16 December 2026, three days after [8], and nothing in this archive establishes the order. We claim no priority for the value, for the example or for the squarefree criterion. Section 11 lists what the two proofs share and what differs.

| Field | Assertion | Source |
|:--|:--|:--|
| $\mathbb C$ | $8\le\max\le9$ | Lloyd, unpublished, reported in [4] (1980) |
| $\mathbb C$ | Generic rank $7$, $\max\le10$ | [1] |
| $\mathbb C$, format $4\times4\times3$ | $\max\le7$ | [3, Proposition 4.9(2)] |
| $\mathbb C$ | $8\le\max\le9$, with proof | [9] (7 December 2026) |
| Algebraically closed, characteristic zero | $\max=8$; Lean check over $\mathbb C$ | [8] (13 December 2026) |
| $\mathbb C$ | $\max=8$, second proof | Theorem 1 |
| $\mathbb F_2$ | $\max=9$ | [10, Table 3] |

Table 1. Maximal ranks for the format $4\times4\times4$, unless another format is named, and the three-slice estimate used in the proof. Dates are those of the public records.

Our task is to exclude rank nine. We apply the squarefree test after adjoining rank-one terms to the slice space. The pre-existing bound for three slices [3] is used in Section 3 and rederived in Section 10. Bruzda, Friedland and Życzkowski [1, Section 4.6, display (4.25) of the arXiv PDF] record generic rank seven and an upper bound of ten. The Formal Conjectures project [2] asks for the maximum in each cube. For large cubes Buczyński and Michałek [11] show that the maximal rank of $n\times n\times n$ tensors is $n^2/3+O(n^{3/2})$. Section 9 applies Theorem 1 to unambiguous local state discrimination.

There is an independent reason to expect the exterior-algebra lower bound. The Alder–Strassen inequality and Bläser's classification [7], as stated by Pospelov [6, Theorems 2 and 3], exclude minimal rank seven for this local algebra. Its radical is spanned by $e_1,e_2,e_{12}$ and both annihilators within the radical are spanned by $e_{12}$. Every radical element squares to zero, so the required generators with nonzero squares cannot exist. We give a direct tensor proof. We make no priority claim for either the lower bound or the interval.

The literature search on 23 December 2026 covered arXiv (by hand, after the automated queries were refused), OpenAlex with its fallbacks, a theorem-statement search engine, Zenodo, GitHub repositories, code, and the pull requests and issues of the formal problem repository, and the web. zbMATH Open did not respond. The archived search log lists the queries and verdicts. We have not seen the full text of [7].

For $\alpha\in A^*$ write $T(\alpha)\in B\otimes C$ as a matrix $C^*\to B$. We use analogous notation in the other two factors. A *slice space* is an image such as $W_A=T(A^*)$. A *pencil* is a two-dimensional subspace. Statements about the ranks of its members refer to nonzero members. Its two supports are the spans of all columns and of all rows, viewed in their respective vector spaces. We write $bc^t$ for a rank-one matrix. Transposes are algebraic, without complex conjugation. A *contraction* below always uses a nonzero covector.

The least number of rank-one matrices whose span contains $W_A$ equals $R(T)$. In one direction contract a tensor decomposition. In the other expand the slices of a basis in the given matrices and collect the coefficients of each matrix as a vector in $A$. We call such a spanning list a cover. Invertible basis changes and permutations of factors preserve rank.

# 2. A tensor requiring eight terms

**Proposition 2.** Multiplication in $\Lambda(\mathbb C^2)$ has rank eight.

*Proof.* Use the basis $1,e_1,e_2,e_{12}=e_1e_2$, with $e_1^2=e_2^2=0$ and $e_2e_1=-e_{12}$. The four coordinates of the product of $a$ and $b$ are
$$
 a_0b_0,\quad a_0b_1+a_1b_0,\quad a_0b_2+a_2b_0,\quad
 a_0b_3+a_3b_0+a_1b_2-a_2b_1 .
$$
Use eight products
$$
\begin{gathered}
 m_1=a_0b_0,\qquad m_{2,3}=(a_0\pm a_1)(b_0\pm b_1),\qquad
 m_{4,5}=(a_0\pm a_2)(b_0\pm b_2),\\
 m_6=a_0b_3,\qquad m_7=a_3b_0,\qquad
 m_8=(a_1+a_2)(b_1-b_2).
\end{gathered}
$$
The output is
$$
\left(m_1,\ \frac{m_2-m_3}{2},\ \frac{m_4-m_5}{2},\
m_6+m_7+\frac{m_2+m_3-m_4-m_5}{2}-m_8\right).
$$

We first show that $I_4,N$ need at least six rank-one matrices if $N^2=0$ and $\operatorname{rank}N=2$. Suppose they have a cover of length $r\le5$. Discard unused terms. Replace $I$ by $I+\lambda N$ so that each of its coefficients in the cover is nonzero. Left multiplication by $(I+\lambda N)^{-1}=I-\lambda N$ restores $I$ and leaves $N$ fixed. Scaling the terms now gives
$$
 UV=I_4,\qquad UDV=N
$$
for $U$ of size $4\times r$, $V$ of size $r\times4$ and $D$ diagonal. Set $K=V(\ker N)=V(\operatorname{im}N)$, $K_0=K\cap\ker D$. The space $E=V(N^{-1}(V^{-1}K_0))$ has dimension $2+\dim K_0$, and $E\cap\ker D=K_0$ since $DVx=0$ implies $Nx=0$. Thus $\dim DE=2$. But $DE\subset K_0+\ker U$ by $UDV=N$, and $DE\cap K_0=0$ since $\operatorname{im}D\cap\ker D=0$. This would give $2\le\dim\ker U=r-4\le1$.

To eliminate a nonzero matrix from a list with a cover, choose a cover term with nonzero coefficient in that matrix. Subtract multiples of the matrix from the other members to remove the chosen term from all of them. The modified list has a cover shorter by one. Apply this twice to the left multiplications
$$
 L_{e_{12}},\ L_{e_1},\ L_1,\ L_{e_2}
$$
in the order displayed. The first two eliminations are possible since $L_x(1)=x$. The remaining pair is $L_g,L_h$ with
$$
 g\in1+\langle e_1,e_{12}\rangle,\qquad h\in e_2+\langle e_1,e_{12}\rangle.
$$
The element $g$ is invertible and $g^{-1}h=e_2+\mu e_1+\nu e_{12}$ for some scalars. Its left multiplication $N$ squares to zero and has image spanned by $g^{-1}h$ and $e_{12}$. Multiplying the pair on the left by $L_g^{-1}$ gives $I,N$. This costs at least six terms after the two eliminations, as required. $\square$

# 3. The method for the upper bound

We assume for contradiction that $R(T)>8$. If a contraction has rank at most one, subtract a single simple tensor, or zero, to kill that contraction. The remaining tensor has format at most $3\times4\times4$ in some order, hence rank at most seven by [3, Proposition 4.9(2)] or Lemma 17 below. The proof of Lemma 17 uses only arguments that do not require this bound. Thus every contraction has rank at least two. In particular all three slice maps are injective.

\begin{center}
\begin{tikzpicture}[node distance=4mm and 16mm,
 box/.style={draw=black!55,rounded corners=2pt,inner sep=4pt,align=center,font=\small},
 edge/.style={-{Latex[length=2mm]},thick}]
\node[box] (x) {A rank-two slice $X$\\(Section 4)};
\node[box,right=of x] (k) {Two pencils from\\$\ker X,\ker X^t$};
\node[box,right=of k] (s) {One scalar block\\$S=tI_2$ (Section 6)};
\node[box,below=4mm of k] (l) {Four terms for a pencil\\and four for the adjusted pencil\\(Sections 3 and 5)};
\node[box,below=4mm of s] (c) {One matrix family\\up to basis changes\\(Section 7)};
\node[box,below=4mm of c] (e) {Eight explicit terms\\(Section 8)};
\draw[edge] (x)--(k);
\draw[edge] (k)--(s);
\draw[edge] (k)--(l);
\draw[edge] (s)--(c);
\draw[edge] (c)--(e);
\end{tikzpicture}
\end{center}

Figure 1. Schematic of the main branches. Lemma 8 also gives a separate $1+1+6$ cover when three slices have a common supporting row and column.

**Lemma 3.** Let $W$ be a four-dimensional space of $4\times4$ matrices. Suppose a pencil $P\subset W$ has a cover of at most four terms $R_i=b_i c_i^t$. Unused positions in the list may be filled by arbitrary rank-one matrices. Choose $M,N$ spanning a complement of $P$ in $W$. If the polynomial
$$
 F(s,t,z)=\det\left(sM+tN+\sum_i z_i R_i\right)
 \tag{1}
$$
is nonzero and squarefree, then $W$ has a cover of length at most eight.

*Proof.* A nonzero squarefree homogeneous polynomial over $\mathbb C$ restricts to a nonzero squarefree binary form on a general line. To see this, choose a direction $v$ with $F(v)\ne0$. In coordinates with first direction $v$, the leading coefficient in that variable is a nonzero constant. The polynomial is squarefree over the fraction field of the other variables by Gauss's lemma. Its discriminant in the first variable is therefore nonzero. A general parallel affine line has distinct roots with no root at infinity. The condition on pairs of spanning vectors is open, so we can also require that projection to $(s,t)$ be invertible. Thus we can take $z_i$ to be linear forms in $s,t$.

For the resulting pencil choose an invertible member $G$ and a second generator $H$. The four eigenvalues of $G^{-1}H$ are distinct. If $G^{-1}H=L\Delta L^{-1}$ with $\Delta$ diagonal, the four outer products of matching columns of $GL$ and rows of $L^{-1}$ cover $G,H$. Adding the $R_i$ covers $W$. $\square$

Here and below *general* means outside a proper algebraic subset of the parameter space. We will use the following consequences.

* Each $z_i$ has degree at most one in (1), by multilinearity of the determinant. Every repeated irreducible factor must therefore depend only on $s,t$, and its square must divide every coefficient in $z$. One nonzero squarefree coefficient suffices, including a nonzero constant.
* For a subset $J$ with independent $b_j$ and independent $c_j$, the coefficient of $\prod_{j\in J}z_j$ is, up to a nonzero constant, the determinant of the map induced by $sM+tN$ from $\bigcap_{j\in J}\ker c_j^t$ to the quotient by $\langle b_j:j\in J\rangle$. This follows by extending each list to a basis and expanding along the selected diagonal entries. In particular a triple works if the corresponding entry of $sM+tN$ is nonzero.
* The same method works whenever $W$ contains a pencil $\langle G,H\rangle$ with $G$ invertible and $G^{-1}H$ diagonalizable, even with repeated eigenvalues. Its four covering terms have both lists of vectors independent, so their product has a nonzero constant coefficient in (1). In particular a nonzero squarefree determinant on $W$ suffices by the general-line argument above.

In using the triple test, $M,N$ are representatives modulo $P$. If the indicated entry vanishes on $P$, we may test it on all of $W$.

# 4. There must be a contraction of rank two

**Lemma 4.** If every contraction has rank at least three, then the determinant on $W_A$ is nonzero and squarefree.

*Proof.* Put $f(\alpha)=\det T(\alpha)$. If $f$ is zero or has a repeated factor, there is a projective line on which $f$ and all its first derivatives vanish. Indeed, any line works when $f=0$. Otherwise a repeated irreducible factor has degree at most two. Its zero set contains a line. For a quadratic form choose a nonzero isotropic vector and a second isotropic vector independent of the first in its orthogonal hyperplane. Such a choice is possible over $\mathbb C$ by restricting to a two-dimensional complement of the first vector inside a three-dimensional subspace of that hyperplane.

Parametrize the line by $\alpha=s\alpha_1+t\alpha_2$ with $\alpha_1,\alpha_2$ independent. Then $X=T(\alpha)$ has rank exactly three for every projective $[s:t]$. Write
$$
 \operatorname{adj}X=\gamma(s,t)\beta(s,t)^t
$$
with polynomial columns homogeneous of degrees $d,e$ respectively and $d+e=3$. Indeed, over $\mathbb C[s,t]$ divide a nonzero column by the greatest common divisor of its entries. Every other column is a polynomial multiple of this primitive vector by unique factorization, since the adjugate has rank one over the fraction field. Both vectors are nonzero at every projective point. Their entries in each vector are therefore relatively prime.

Differentiating the determinant and using the left and right kernels gives the three identities
$$
 T(\alpha,\gamma)=0,\qquad T(\alpha,\beta)=0,\qquad T(\beta,\gamma)=0.
$$
The matrix $T(\gamma):A^*\to B$ kills $\alpha$ and has left kernel containing $\beta$. Its rank is exactly three by hypothesis. Thus its adjugate is pointwise proportional to $\alpha\beta^t$, and neither matrix ever vanishes on the projective line. The proportionality factor is a polynomial, since the entries of $\alpha\beta^t$ are relatively prime. It must be a nonzero constant, as a homogeneous binary form of positive degree has a projective zero. Comparing degrees gives $3d=1+e$. Interchanging $\gamma$ and $\beta$ gives $3e=1+d$. Together these imply $d+e=1$, contrary to $d+e=3$. $\square$

By Lemmas 3 and 4, the assumption $R(T)>8$ now gives a contraction of rank two.

# 5. Pencils with small supports

In this section all contractions have rank at least two. The aim is to show that a pencil with either support smaller than four can survive the assumption $R(T)>8$ only with supports of dimensions four and three, in some order.

**Lemma 5.** If $L(x,y)$ is a bilinear map from two finite-dimensional complex vector spaces to binary quadratics and no value of $L$ is nonzero and squarefree, then all values lie in the span of a single square.

*Proof.* For fixed $x$ the values are a linear subspace in the cone of squares. Its dimension is at most one, since the sum of squares of two independent forms has distinct roots. The same holds for fixed $y$. Given two nonzero values, choose a common second argument giving nonzero values with both of their first arguments. This is possible outside the union of two proper subspaces. The preceding one-dimensionality shows that the original values are proportional. $\square$

**Lemma 6.** If a slice space contains a pencil with a support of dimension at most two, then $R(T)\le8$.

*Proof.* Take the pencil in $W_A$ with row support $F\subset C$ of dimension two. Its column support has dimension at least three, since every complex $2\times2$ pencil has a singular member. In a basis $c_1,c_2$ of $F$ write the two matrices as $a c_1^t+b c_2^t$ and $d c_1^t+e c_2^t$.

If the column support has dimension three, the unique relation up to scale on $a,b,d,e$ has an invertible $2\times2$ coefficient matrix. A rank-one relation would give a pencil member of rank at most one. By basis changes in the parameters and $F$ arrange $d=b$. A cover consists of
$$
 (a-b)c_1^t,\qquad (e-b)c_2^t,\qquad b(c_1+c_2)^t .
$$
Every pair is independent on both sides. For some pair the restriction of $W_A$ to $F^\perp\subset C^*$ is nonzero modulo their column span. Otherwise all images would be in the intersection of the three pair spans, which is zero. That would give zero contractions. For the chosen pair take a fourth term, outside the three listed, so that the triple test of Lemma 3 holds. Explicitly in the two-dimensional quotient on the left choose a line missing a nonzero restricted image. On the right take a functional annihilating its preimage in $F^\perp$ but nonzero on that plane. Lift these to a column and row. The resulting triple leaves a nonzero entry.

Suppose next that $a,b,d,e$ are independent. Set $U_1=\langle a,d\rangle$ and $U_2=\langle b,e\rangle$. A cover can use any two basis vectors of $U_1$ paired with $c_1$ and any two of $U_2$ paired with $c_2$. For a basis $\gamma_1,\gamma_2$ of $F^\perp$, put $q_i(s,t)=(sM+tN)\gamma_i$ using the complementary slices of Lemma 3. The four vectors $q_i(1,0),q_i(0,1)$ for $i=1,2$ may be taken independent. Otherwise the pencil of contractions on $F^\perp$ has supports at most three and two and the previous case applies.

For $b_1\in U_1,b_2\in U_2$ consider
$$
 \det(b_1,b_2,q_1(s,t),q_2(s,t)).
$$
If any such quadratic is nonzero and squarefree, Lemma 3 applies to the corresponding pair. Otherwise by Lemma 5 change $s,t$ so all these quadratics are multiples of $s^2$. Then $q_1(0,1),q_2(0,1)$ span $U_1$ or $U_2$. Indeed in the quotient by their plane the images of every $b_1,b_2$ are dependent. The two images together span the two-dimensional quotient, so one image space must be zero. Suppose the plane is $U_1$ and take $b_1=q_1(0,1)$. Choose $b_2$ in $U_2$ independent of $q_1(1,0)$ modulo $U_1$. The coefficient of $st$ is now $\det(b_1,b_2,q_1(1,0),q_2(0,1))\ne0$, a contradiction. Interchange the two spaces for the other case. $\square$

**Lemma 7.** If a slice space contains a pencil with both supports of dimension three and with some member of rank three, then $R(T)\le8$.

*Proof.* Work on the supports and write the pencil as $\langle I_3,D\rangle$. Each eigenspace of $D$ has dimension one since no member has rank one or zero. Thus $D$ is cyclic, by its Jordan form. Take a cyclic vector $b$ and three distinct scalars $\lambda_i$ outside its spectrum. The vectors
$$
 v_i=(D-\lambda_i I)^{-1}b
$$
are independent. Multiply any relation by $\prod_i(D-\lambda_i I)$ and use independence of $b,Db,D^2b$ and of the three polynomials $\prod_{j\ne i}(z-\lambda_j)$. For the dual rows $w_i^t$ we have
$$
 I=\sum_i v_iw_i^t,\qquad D=\sum_i\lambda_i v_iw_i^t+b\sum_i w_i^t.
$$
These are four covering terms. In bases extending the supports, write the complement $sM+tN$ in blocks
$$
 \begin{pmatrix}H&q\\ r^t&h\end{pmatrix}
$$
of sizes $3,1$. If $h$ is nonzero the first three terms suffice for the triple test. Otherwise $q,r$ are injective linear maps of the two parameters, by the rank condition on the last column and row contractions. The coefficient from terms two and three in Lemma 3 is a nonzero constant times
$$
 (w_1^t q)(r^t v_1).
$$
Fix $\lambda_1$ and choose the cyclic vector so that $r^t v_1$ is a nonzero linear form. This excludes only a proper linear subspace from the nonempty open set of cyclic vectors. At its projective root $q$ gives a nonzero vector $q_*$. As $\lambda$ varies away from the spectrum and $\lambda_1$, the vectors $(D-\lambda I)^{-1}b$ span the space by the independence just proved. Choose two of them independent modulo $q_*$. This makes $w_1^t q_*\ne0$ and gives two distinct roots. $\square$

**Lemma 8.** Suppose a three-dimensional subspace of a slice space consists of matrices supported on the union of one row and one column in common bases. Then $R(T)\le8$.

*Proof.* Write the distinguished row and column first. The remaining parts of that row and column each give an isomorphism from the three-dimensional subspace to a three-dimensional space, since a kernel would give rank at most one. By independent changes of bases the subspace is
$$
 \left\{\begin{pmatrix}\ell(y)&y^t\\ y&0\end{pmatrix}:y\in\mathbb C^3\right\}.
$$
Let $H$ be the lower $3\times3$ block of the remaining slice. We can make $H$ symmetric by subtracting at most one rank-one matrix supported there. Indeed $H-H^t=uv^t-vu^t$ for some vectors $u,v$, since any alternating form in three variables is zero or has one alternating block. Subtract $uv^t$. A congruence on the last three coordinates diagonalizes the symmetric part so obtained and preserves the displayed shape.

Include the top left matrix unit in the cover. For each $i$ among the last three coordinates add two terms supported on the distinguished coordinate and $i$. If the remaining slice on these two indices has form $\left(\begin{smallmatrix}*&p\\q&d\end{smallmatrix}\right)$ with $d\ne0$, use
$$
 \binom{p/d}{1}\begin{pmatrix}q/d&1\end{pmatrix},
 \qquad
 \binom{p/d+1}{1}\begin{pmatrix}q/d+1&1\end{pmatrix}.
$$
Their difference gives the two equal off-diagonal entries modulo the top left unit. The first term scaled by $d$ gives the required $p,q,d$. When $d=0$ use the two off-diagonal units. The count is at most $1+1+6=8$. $\square$


**Lemma 9.** A pencil with both supports of dimension three and all members of rank two also gives $R(T)\le8$.

*Proof.* On the two supports the adjugate of the $3\times3$ pencil has rank one at every projective parameter. As in Lemma 4 its two factors have degrees adding to two. Neither is constant by the support dimensions. Their entries are linear with no common projective zero. Choose bases so that the two kernel vectors both have coordinates $(0,-y,x)^t$ for parameters $x,y$. The last two columns on the support are then $x,y$ times a fixed vector, and likewise for the last two rows. Their common $2\times2$ block must vanish by comparison of coefficients. Both fixed vectors are nonzero. Scale the rows and columns and remove the upper left linear entry by adding multiples of the other rows. Extending by one zero row and column, we obtain the pencil
$$
 \begin{pmatrix}
 0&x&y&0\\ x&0&0&0\\ y&0&0&0\\0&0&0&0
 \end{pmatrix}.
$$
Its four off-diagonal units span the space of terms with an arbitrary middle row vector in the first row and an independent middle column vector in the first column. In (1) we can absorb the corresponding entries of $sM+tN$ into these variables. Thus (1) becomes
$$
 \det\begin{pmatrix}
 a&z^t&b\\
 w&H&q\\
 c&r^t&h
 \end{pmatrix},
 \qquad
 G=\begin{pmatrix}H&q\\r^t&h\end{pmatrix},
 \tag{2}
$$
where $z,w$ are independent pairs of variables, $H$ is $2\times2$, and the other entries are linear in $s,t$. There is no nonzero constant left or right kernel of $G(s,t)$. Such a vector extended by zero in the first position would give a contraction of rank at most one.

The four coefficients bilinear in $z,w$ are, up to a permutation and signs, the entries of
$$
 D=hH-qr^t .
$$
More precisely, expanding (2) gives
$$
 a\det G-(z^t,b)\operatorname{adj}(G)\binom{w}{c},
$$
and the top $2\times2$ block of $\operatorname{adj}(G)$ is $\operatorname{adj}(D)$. If $D\ne0$ and (2) is not squarefree, Lemma 3 forces every entry of $D$ to be a multiple of the same squared linear form. This also explains why the coefficients of lower degree in $z,w$ must be examined.

*Case $h\ne0$.* Put $h=s$. Add multiples of the last row and column to the middle rows and columns to make $q=tq_0,\ r=tr_0$. These operations fix the pencil. Write $H=sH_1+tH_2$. If $q_0,r_0$ are both nonzero then $D=s^2H_1+stH_2-t^2q_0r_0^t$ is nonzero. Failure of the squarefree test would make both $H_i$ proportional to $q_0r_0^t$, giving a constant left kernel of $G$. We may now assume $q_0=0$ by transposition. Then $H_1,H_2$ cannot both vanish. Since $D$ is divisible by $s$, the common square would have to be $s^2$. Thus $H_2=0$ and $H_1$ is invertible, by absence of a constant left kernel. If $r_0\ne0$, the coefficient vector linear in $w$ alone is
$$
 b\,s t\, r_0^t\operatorname{adj}(H_1).
$$
Here $b(0,1)\ne0$ since the last column contraction has rank at least two. The vector is not divisible by $s^2$, so Lemma 3 applies. If $r_0=0$ then $G(0,1)=0$ and the pencil together with the $t$-slice satisfies Lemma 8.

*Case $h=0$.* Neither $q$ nor $r$ is identically zero by the rank condition on the last column and row. Thus $D=-qr^t\ne0$. Failure of the test forces $q=tq_0,\ r=tr_0$ in suitable parameters, since each nonzero product of entries must be a multiple of $t^2$. By changes of bases on the middle rows and columns arrange $q_0=r_0=(1,0)^t$. The two independent variable lists $z,w$ still range freely and the original pencil is still covered by their four units. The rank conditions give $b(1,0)c(1,0)\ne0$. Put $H=sH_1+tH_2$. The coefficients linear in $z$ or in $w$ alone are given by
$$
 c\,t\,\operatorname{adj}(H)q_0,\qquad
 b\,t\, r_0^t\operatorname{adj}(H).
$$
Divisibility by $t^2$ forces $H_1=\left(\begin{smallmatrix}d&0\\0&0\end{smallmatrix}\right)$. At $z=w=0$ the determinant is $a\det G-bc\det H$, with $t^2\mid\det G$. Hence $d(H_2)_{22}=0$. If $d\ne0$, rows two and three of the $3\times3$ matrix $G$ are both constant multiples of $(t,0,0)$, giving a common left kernel. If $d=0$, $G(1,0)=0$ and Lemma 8 applies. This proves the assertion in every case. $\square$


# 6. Two pencils force a scalar block

Let $X=T(\alpha_0)$ have rank two. Use bases in which $X=\operatorname{diag}(I_2,0_2)$. Denote its image by $F$, its kernel in $C^*$ by $K$, and $F^\perp\subset B^*$ by $K'$. With $y$ in a three-dimensional complement of $\langle\alpha_0\rangle$, write
$$
 T(x\alpha_0+y)=xX+Y(y)=
 \begin{pmatrix}xI_2+P(y)&Q(y)\\ R(y)&S(y)\end{pmatrix}.
 \tag{3}
$$
Both $\{T(\gamma):\gamma\in K\}$ and $\{T(\beta):\beta\in K'\}$ are pencils. Each kills $\alpha_0$, so the support on the $A$ side has dimension at most three. By Lemmas 6, 7 and 9 both pencils have support dimensions exactly four and three. This holds in any permutation of the factors at every rank-two contraction.

**Lemma 10.** Under $R(T)>8$, each of the two pencils has a rank-two member.

*Proof.* Consider $K$. If every member has rank three, we get an everywhere injective pencil $L(s,t)$ from $A^*/\langle\alpha_0\rangle$ to $B$. The lines of left kernels span $B^*$. Indeed, a vector $b$ annihilated by all these lines lies in the image at every parameter. The unique vector $v(z)$ with $L(1,z)v(z)=b$ has rational coordinates by solving on a nonzero maximal minor. It has no finite pole because some maximal minor is nonzero near each point. It tends to zero at infinity since $L(1,z)=zL(1/z,1)$ and $L(0,1)$ is injective. A polynomial with this property vanishes, so $b=0$.

Choose four independent left kernel vectors $\beta_i$ from distinct parameters, with dual basis $b_i$. Then $\beta_i^t L(s,t)=\ell_i(s,t)\epsilon_i^t$ for a linear form $\ell_i$ vanishing at that parameter and a fixed nonzero row $\epsilon_i^t$ on the quotient. In fact the row cannot be identically zero since the pencil has full $B$ support. At parameter $i$ the other three rows $\epsilon_j^t$ are independent by injectivity. The four terms $b_i\epsilon_i^t$ cover the pencil in $W_C$. Choose $i$ with $\beta_i$ nonzero on $F$. The other three terms have common right kernel $\langle\alpha_0\rangle$ and their columns are annihilated by $\beta_i$. The remaining entry in Lemma 3 is nonzero for some slice because $\beta_i^t X$ is nonzero. This contradicts $R(T)>8$. For $K'$ transpose (3). $\square$

**Lemma 11.** Assume $R(T)>8$. Let $\gamma\in K$ have $\operatorname{rank}T(\gamma)=2$, and let $y\ne0$ be such that $Y(y)\gamma=0$. Then
$$
 S(y)=0,\qquad \operatorname{rank}Q(y)=1,\qquad \operatorname{rank}R(y)=2 .
 \tag{4}
$$

*Proof.* The kernel of $T(\gamma)$ has basis $\alpha_0,y$. Consequently the pencil $\langle X,Y(y)\rangle$ has full column support $B$ and row support of dimension three, by the observation after (3). In particular the two bottom rows of $Y(y)$ are independent, and its restriction to $K$ has rank one. Write $G=\operatorname{im}T(\gamma)\subset B$. We have $G\ne F$. Otherwise the pencil of contractions on $K'$ would kill both $\alpha_0$ and $\gamma$ in its two factors, so both supports would have dimension at most three.

Suppose $S(y)\ne0$. Choose the last coordinate of $C^*$ to be $\gamma$, and choose bases in the last two rows and columns so that
$$
 Y(y)=\begin{pmatrix}P&q&0\\ r^t&1&0\\ w^t&0&0\end{pmatrix},\qquad w\ne0 .
$$
For a column $m\in\mathbb C^2$ put
$$
 D=q r^t +m w^t-P,\qquad
 Z=Y(y)+(D\oplus0).
$$
The matrix $D$ has distinct eigenvalues for general $m$, because the degree-two part in $m$ of its discriminant is $(w^t m)^2$. The two terms obtained by diagonalizing $D$ cover $X$ and $D\oplus0$. The matrix $Z$ has rank two, with image $J$ spanned by $(q,1,0)^t$ and $(m,0,1)^t$ in block notation. This plane is complementary to $F$, and $Z|_K$ has nonzero image a line.

Choose a basis $b_3,b_4$ of $J$ so that $G$ is not contained in $F+\langle b_3\rangle$ and $b_4$ does not span $Z(K)$. This is possible since $G\ne F$ and projection identifies $J$ with $B/F$. Expand $Z=b_3 c_3^t+b_4 c_4^t$. Then $c_3^t$ is nonzero on $K$. The first two terms and $b_3 c_3^t$ form an independent triple on both sides. Their surviving right kernel is $\langle\gamma\rangle$, and $W_A\gamma=G$ is not contained in their column span. Since $X,Y(y)$ both kill $\gamma$, the triple test applies to the complementary slices. This contradicts $R(T)>8$. We have $S(y)=0$ and the two support statements give (4). $\square$

**Proposition 12.** Under $R(T)>8$, the four-dimensional slice space has a presentation
$$
 \begin{pmatrix}
 xI_2+P(u,v,t)&Q(u,v)\\
 R(u,v)&tI_2
 \end{pmatrix}
 \tag{5}
$$
in which the binary quadratics $\det Q,\det R$ are nonzero and have no common projective root.

*Proof.* The two restrictions in Lemma 10 each give a nonzero vector in the kernel of the linear map $y\mapsto S(y)$. For the first vector $(Q,R)$ have ranks $(1,2)$ by Lemma 11. For the second they have ranks $(2,1)$ by the transposed lemma. The vectors are independent. Thus $S(y)$ spans at most a line of matrices. The $K$ pencil has full $B$ support, so the images of the $S(y)$ span the two-dimensional quotient $B/F$. This forces $S(y)=tI_2$ after basis changes. Here $t$ is one of the three coordinates on the complement.

Subtract a fixed matrix times the bottom block row from the top block row to remove the $t$ term in $Q$. Subtract the last block column times a fixed matrix from the first to do the same for $R$. Both operations preserve $X$ and the lower right block. Set the remaining coordinates to $u,v$.

Whenever $\det Q(u,v)=0$ at a projective point, choose $\gamma\ne0$ in its kernel, considered in $K$. Then $X$ and $Y(u,v,0)$ kill $\gamma$, so $T(\gamma)$ has rank two. Lemma 11 makes $R(u,v)$ invertible. The transposed argument gives the converse restriction. Since every binary quadratic has a projective zero over $\mathbb C$, neither can vanish identically. $\square$


# 7. The last possible form

For $2\times2$ matrices write $Z_0=Z-\frac12\operatorname{tr}(Z)I_2$ and $N=E_{12}$. These subscripts denote the traceless part only in this section.

**Lemma 13.** Let $D$ be a traceless $2\times2$ matrix of ternary homogeneous quadratics in $u,v,t$ with $\det D=0$ identically. Suppose $D$ is nonzero at every point with $t\ne0$ and at $(1,0,0),(0,1,0)$. If the image of $D(0,1,0)$ is spanned by the first basis vector, then
$$
 D=-m\binom{u+cv+dt}{kt}\begin{pmatrix}-kt&u+cv+dt\end{pmatrix}
 \tag{6}
$$
for some $m,c,k\ne0$ and some $d$.

*Proof.* Factor a primitive polynomial column out of $D$ as in Lemma 4. The trace condition makes the remaining row orthogonal to the column. Since the entries $p,q$ of the column are coprime, the row is a polynomial multiple of $(-q,p)$. The entries of the column have the same homogeneous degree, at most one. If the direction is constant, $D$ is a fixed matrix times a quadratic. This quadratic is nonconstant on $t=1$ because its $u^2$ and $v^2$ terms are nonzero, so it has a zero there. Thus $p,q$ are independent linear forms and the multiplier is constant. Their common projective zero must lie on $t=0$. Consequently their restrictions to $t=0$ are proportional. The image at $(0,1,0)$ implies $q(0,1,0)=0$ and $p(0,1,0)\ne0$. Thus $q=kt$ up to scaling, and $p$ has nonzero coefficients at both $u$ and $v$. Normalize the coefficient of $u$ to one. $\square$

**Proposition 14.** Under $R(T)>8$, some bases give the following matrix for the slices of $T$:
$$
 L(x,u,v,t)=\begin{pmatrix}
 x+u+v&0&u&v\\
 t&x-u-v&0&u\\
 v&u+2v&t&0\\
 0&v&0&t
 \end{pmatrix}.
 \tag{7}
$$

*Proof.* In (5) absorb the scalar part of $P$ into $x$. For $t\ne0$ the pencil spanned by $X$ and the given slice is equivalent by block row and column elimination to the pencil spanned by $X$ and
$$
 \operatorname{diag}(xI_2+P-t^{-1}QR,\ tI_2).
$$
These operations preserve $X$. If the top block is diagonalizable, the pencil has a cover by the four diagonal units in suitable bases, contradicting $R(T)>8$ by Lemma 3. Thus its traceless part is a nonzero nilpotent. It follows that
$$
 D=tP-(QR)_0
$$
has determinant identically zero, and is nonzero for $t\ne0$. In particular at $t=0$,
$$
 4\det Q\det R=(\operatorname{tr}(QR))^2.
$$
The two nonzero coprime binary quadratics in Proposition 12 must therefore be scalar multiples of squares of distinct linear forms. Choose $u,v$ so they are proportional to $u^2,v^2$, respectively.

We may take $Q=uI_2+vN$. Indeed, write $Q=uQ_1+vQ_2$. The matrix $Q_1$ is invertible and $Q_2$ has rank one by Lemma 11. Thus $Q_2 Q_1^{-1}$ is a nonzero nilpotent by the determinant identity for $Q$. Conjugate the full matrix by $\operatorname{diag}(U,UQ_1)$ with $UQ_2Q_1^{-1}U^{-1}=N$. Write $R=uJ+vB$ in these new bases. Then $B$ is invertible and $J$ has rank one, by the transposed Lemma 11. At both points $(1,0,0)$ and $(0,1,0)$, $QR$ has rank one and trace zero. At the second point its image is $\operatorname{im}N$. Thus Lemma 13 applies to $D$.

Conjugate the two blocks simultaneously by $I_2-(d/k)N$. This preserves $Q$ and replaces $d$ by zero in (6), since the matrix has determinant one and sends the column in (6) to $(u+cv,kt)^t$. Relabel $P,J,B$ after this change. Comparing the $u^2$, $uv$ and $v^2$ coefficients at $t=0$ gives
$$
 J=mN,\qquad (B+NJ)_0=2mcN,\qquad NB=mc^2N .
$$
Indeed $J$ and $NB$ already have trace zero by the calculation at the two points. Since $NJ=0$, this determines $B=mc^2 I_2+2mcN$. The terms involving $t$ in (6) then give
$$
 \begin{aligned}
 P&=mk(u+cv)\operatorname{diag}(1,-1)+mk^2t E_{21},\\
 R&=mc^2 v I_2+m(u+2cv)N .
 \end{aligned}
$$
Finally multiply the rows of (5) by $c/k,1/k,1,1/c$ and its columns by $1/(km),c/(km),1,c$. With new coordinates
$$
 x'=\frac{c}{k^2m}x,\qquad u'=\frac{c}{k}u,\qquad v'=\frac{c^2}{k}v,\qquad t'=t
$$
we obtain (7). All these operations are invertible. $\square$

# 8. An eight-term decomposition

**Proposition 15.** The tensor of (7) has rank at most eight over $\mathbb Q$, hence over $\mathbb C$.

*Proof.* Subtract $(x+2u)E_{11}+(x-2u)E_{22}$ from $L$, leaving
$$
 H=\begin{pmatrix}
 -u+v&0&u&v\\
 t&u-v&0&u\\
 v&u+2v&t&0\\
 0&v&0&t
 \end{pmatrix}.
$$
The following table gives $24H$ as the sum of the six matrices $f\,b c^t$ in its rows. Vectors in the table are written horizontally.

\begin{center}
\begin{tabular}{rrr}
$f$ & $b$ & $c$\\ \hline
$-3(u+2v+2t)$ & $(0,1,-2,-1)$ & $(1,2,2,-3)$\\
$3(u-2v+2t)$ & $(0,2,-1,-1)$ & $(5,2,-2,5)$\\
$3(3u+2v-2t)$ & $(0,1,1,0)$ & $(1,2,-2,1)$\\
$-8(u+v+3t)$ & $(0,1,-1,-1)$ & $(1,0,-1,3)$\\
$3v$ & $(2,5,-2,-3)$ & $(5,0,-1,4)$\\
$-(4u+v)$ & $(6,7,2,-1)$ & $(1,0,-1,0)$
\end{tabular}
\end{center}

Multiplying out the entries gives the identity. Here is another way to check the construction and see how to obtain the six terms. Separate the row contractions of $H$ into two pencils with coefficient vectors
$$
 s(-3,2,2,0)^t+l(-1,1,0,1)^t,\qquad
 s(1,0,0,0)^t+l(0,1,-1,3)^t .
$$
The four vectors have determinant $-2$ as columns in this order. The pencils annihilate $(-1,1,1,1)^t$ and $(0,1,0,0)^t$, respectively. Omit the first entry in the first row contraction and the second in the second. Read the coefficients of $u,v,t$ as columns to get
$$
 \begin{pmatrix}
 l+4s&2s&0\\ -l-3s&0&2s\\ l+2s&-l-3s&l
 \end{pmatrix},
 \qquad
 \begin{pmatrix}
 -s&s-l&l\\ s&0&-l\\ l&s&3l
 \end{pmatrix}.
$$
Their determinants are $4s(l+2s)(l+4s)$ and $-l(s-l)(l+3s)$. Each pencil is therefore covered by three rational rank-one terms by the eigenvector argument in Lemma 3, in dimension three. The omitted entry in each case is recovered by a fixed linear map, which preserves the upper bound on rank. $\square$

*Conclusion of Theorem 1.* Assuming rank greater than eight led to (7), contrary to Proposition 15. Hence all tensors in the stated format have rank at most eight. Proposition 2 attains it. $\square$


# 9. Consequence for three four-level quantum systems

Let $\mathrm{GHZ}_r=r^{-1/2}\sum_{j=1}^r |j\rangle^{\otimes3}$. Bandyopadhyay, Halder and Nathanson [5, Example 2] relate its use in local discrimination to the maximum tensor rank. We spell out the specialization because the threshold between eight and nine changes an integer number of entangled resources.

**Corollary 16.** For an arbitrary known basis of pure states in $(\mathbb C^4)^{\otimes3}$, with one unknown basis member supplied, the least $r$ for which a shared $\mathrm{GHZ}_r$ allows unambiguous discrimination for every such basis by local operations and classical communication is eight. Equivalently, the minimum number of shared three-qubit GHZ states sufficient for every basis is three.

*Proof.* Unambiguous discrimination permits inconclusive outcomes, requires positive probability of identifying each possible input and forbids errors. Given a basis, each reciprocal linear functional has rank at most eight by Theorem 1 applied to the dual spaces. Choose an index at random with positive probability and write its reciprocal functional as $\sum_{j=1}^8 a_j^*\otimes b_j^*\otimes c_j^*$. Each party applies a local test to the input and their part of the resource. For the first party the successful outcome has linear functional proportional to $\sum_j a_j^*\otimes\langle j|$, scaled to have norm at most one, and likewise at the other parties. Joint success contracts against $\mathrm{GHZ}_8$ to give a nonzero scalar multiple of the desired functional. Report that index on success and declare an inconclusive outcome otherwise.

Conversely choose an orthonormal basis containing the normalized tensor of Proposition 2. A conclusive measurement effect for this member must have positive probability on it and zero probability on all other members. A local protocol has separable effects, since a branch has product operators, summing outcomes adds positive effects, and the cone of separable positive operators is closed in finite dimension. Decompose the effect as a sum of projectors on product vectors with nonnegative coefficients, grouping each input with its local resource register. At least one product bra after contraction with $\mathrm{GHZ}_r$ is nonzero on the selected state. It must vanish on every other member by nonnegativity. It is therefore proportional to the selected state's adjoint and has rank eight. The contraction is a sum of at most $r$ product bras, so $r\ge8$. Finally, grouping each party's registers identifies $k$ copies of $\mathrm{GHZ}_2$ with $\mathrm{GHZ}_{2^k}$. $\square$

# 10. An independent derivation of the three-slice estimate

We include the short argument for the particular dimensions used in Section 3. This avoids assuming the general three-slice result of [3]. Lemma 3 and its coefficient argument can be used for a single slice covered by $n-1$ terms in an $n\times n\times3$ tensor. If the remaining pencil, adjusted by these terms, has a nonzero squarefree determinant it costs at most $n$ terms. The proof of Lemma 3 applies without change to the determinant of size $n$. The same proof covers a diagonalizable regular pencil and a complementary pencil in an $n\times n\times4$ tensor with $2n$ terms.

**Lemma 17.** The respective upper bounds for complex tensors of formats $3\times3\times3$, $3\times3\times4$ and $3\times4\times4$ are five, six and seven.

*Proof.* We start with pencils. Two square matrices of size $n=3,4$ need at most $4,6$ terms respectively. If every linear combination is singular, add the ranks of the two matrices. Otherwise reduce to $I,D$ with $D$ in Jordan form. For each Jordan block of size $d>1$ add one matrix unit in its lower left corner. The nilpotent shift becomes a cyclic permutation with distinct eigenvalues. The modified matrix is diagonalizable and we used at most $\lfloor n/2\rfloor$ extra terms. A $3\times4$ pencil needs at most five terms. A member of rank at most two allows the sum $2+3$. If every member has rank three, the first two paragraphs of the proof of Lemma 10, up to the four covering terms, apply to the transpose. Dependent pairs cost at most one matrix rank.

Consider a three-slice space of square matrices of size $n=3$ or $4$, with all contractions in all three factors of rank at least two. There is a singular slice by homogeneity over $\mathbb C$. If some slice has rank $n-1$, write it as $\operatorname{diag}(I_{n-1},0)$ and the other two as a pencil
$$
 \begin{pmatrix}H&q\\r^t&h\end{pmatrix}.
$$
If $h\ne0$, use the $n-1$ diagonal units and the linear coefficient test as in Lemma 3. If $h=0$, the maps $q,r$ are injective on the two parameters since both last-coordinate contractions have rank at least two. Choose a vector $v$ such that $r^t v$ is nonzero and a row $w^t$ with $w^tv=1$ and $w^tq$ nonzero at its projective root. Such a row exists since $q$ is nonzero at that root. Extend $v$ to a basis with the remaining vectors in $\ker w^t$. Use the $n-1$ rank-one terms of the identity given by that basis and its dual. The coefficient selecting all but the $vw^t$ term is a nonzero constant times $(w^t q)(r^t v)$, a squarefree quadratic. This gives $2n-1$ terms in either case.

The only smaller possible nonzero singular rank here is two for $n=4$. For such a slice in the form $\operatorname{diag}(I_2,0_2)$, take the other two slices in $2\times2$ blocks. Their lower right blocks cannot both vanish. Otherwise, contracting on any vector in the last two columns gives only two potentially nonzero columns in a common two-dimensional image. Their determinant is a binary quadratic in the contracting vector and has a projective zero, contradicting the rank assumption. Thus the two diagonal units may be augmented by one rank-one term in the last block leaving a nonzero complementary entry. The triple test of Lemma 3 gives seven.

This proves the first format when all contractions have rank at least two. If a contraction has rank at most one, subtract at most one term and apply the $3\times3$ pencil bound to get five.

Next consider $3\times3\times4$. A contraction of rank at most one gives either $1+5$ by the preceding result or $1+5$ by the $3\times4$ pencil bound. Otherwise the four-dimensional slice space of $3\times3$ matrices has nonzero squarefree determinant. To see this, failure would give a plane on which the determinant and all its first derivatives vanish, since a repeated factor of a cubic is linear. Every matrix on the plane has rank two. As in Lemma 4 the adjugate factors into a column and a row of positive degrees adding to two. A constant factor would give a contraction killing three independent parameters, and hence of rank at most one. Each factor is thus a linear isomorphism in the three plane coordinates $x$, since it is nowhere zero on the projective plane. After basis changes the right and left kernels are both spanned by $x$. The derivative condition then gives $x^tYx=0$ for every matrix $Y$ in the full slice space and every $x$. This would put a four-dimensional space in the three-dimensional space of skew-symmetric matrices. The squarefree determinant now gives a cover of length six by the size-three version of Lemma 3.

For $3\times4\times4$ we have already proved the bound when all contractions have rank at least two. A contraction of rank at most one gives $1+6$ by the $4\times4$ pencil bound or the preceding $3\times3\times4$ estimate. $\square$

# 11. Comparison with the earlier proofs

Theorem 1 was first proved in [8]. This section states what our proof shares with [8] and [9] and where it differs. It compares methods only; we have not refereed [8] or [9].

*Shared with the earlier work.* The rank-eight example is the multiplication tensor of $\Lambda(\mathbb C^2)$, as in [9] and [8]. [8, Proposition 2.6] and Proposition 2 both eliminate two terms by substitution and then show that a pencil $\langle I,N\rangle$ with $N^2=0$ and $\operatorname{rank}N=2$ needs six rank-one matrices; the two arguments for this last bound differ in detail. [8] states that it adapts this lower-bound argument from [9]. Like [8, Section 2] we work with covers of the slice space by rank-one matrices. A contraction of rank at most one is removed by the three-slice bound in both proofs; [8, Proposition 2.3] proves that bound, and we cite [3] and rederive it in Section 10. The device of covering a diagonalizable pencil by four terms and then adjusting the complementary pencil also appears in [8, Lemma 2.2]. Both proofs factor adjugates of singular pencils into a polynomial column and row: [8, Proposition 2.3] writes $\operatorname{adj}P=hvw^T$ for a singular pencil of maximal rank three, with a scalar polynomial factor $h$, and Lemmas 4 and 9 factor the adjugate of a pencil whose members all have the same rank.

*Different in the upper bound.* After its reductions, [8] works with a cyclic slice $M$ beside the identity. It makes $M$ self-adjoint for a suitable symmetric form and subtracts a general self-adjoint rank-one matrix to obtain simple spectrum. The four diagonal units and the subtracted matrix are five terms covering $I$ and $M$. A kernel plane selected by a binary Pfaffian gives the remaining slices common null lines, which leaves a $3\times3$ pencil with simple spectrum and three more terms. Degenerate Pfaffians, repeated eigenvalues of the residual pencil, kernel planes without cyclic vectors and spaces of derogatory matrices are treated separately. We use no cyclic $4\times4$ slice made self-adjoint, no self-adjoint rank-one perturbation and no Pfaffian. (A cyclic $3\times3$ matrix does occur in the small-support case of Lemma 7.) Any four rank-one terms covering a pencil are adjoined to the complementary pencil, and the squarefree criterion of Atkinson and Lloyd is tested on the resulting determinant (Lemma 3). Failure of this test in every direction forces a contraction of rank two (Lemma 4). The two kernel pencils of that contraction then force a scalar block (Proposition 12). A matrix of quadratic forms with vanishing determinant leaves the single tensor (7) up to changes of bases (Proposition 14). That tensor receives eight explicit rational terms (Proposition 15). The split is four plus four terms, against five plus three in [8], and the last case is closed by one explicit decomposition instead of a further case analysis.

*Scope and checking.* [8] states the theorem over every algebraically closed field of characteristic zero and reports a Lean check of the complex statement. It also proves real-rank bounds for realified $2\times2$ complex slice spaces. Our proof is written over $\mathbb C$ only and has not been formalized. The archive checks its finite identities exactly but not the case analysis. We have not examined which steps would extend to other fields.

*What this note adds.* It gives a second, different route to the upper bound, which corroborates [8] by another method. It records the 1980 report of the interval $8\le r(4,4,4)\le9$ in [4], which [8] cites only for the upper bound of ten. It spells out the consequence of Theorem 1 for unambiguous local discrimination in Corollary 16, a direct specialization of [5, Example 2].

# 12. Verification and limits

The proofs above do not depend on computer search. In the accompanying directory for verification, run the two commands below using Python 3 with SymPy. The first checks the exterior multiplication and substitutions, coefficients in (2), the companion in Lemma 11, the normalization in Proposition 14, the table of terms and the two cubic determinants. The second reconstructs the tensor independently by taking null vectors at the six roots, recomputes the exterior products from the alternating sign rule, tests boundary cases and changes individual terms.

~~~sh
python3 check.py
python3 stress.py
~~~

On an Apple M5 Max with Python 3.9.6 and SymPy 1.14.0 each ran in under one second in a single process apart from the tests of optimization flags. The first ends with "Eight rational terms and the two squarefree cubic pencils checked". The second reports independent recomputation, rejection of 60 mutations and refusal of optimized Python. These finite checks do not certify the exhaustive case argument or decide any rank by numerical approximation.

Theorem 1 is about ordinary rank over $\mathbb C$. It gives no determination of the maximum over $\mathbb R$ or over a finite field, of border rank, or of the maximum for larger cubes. Corollary 16 does not give deterministic discrimination. This is a preprint. It has not been peer reviewed, and the proof has been checked by automated referees rather than by specialists.

# 13. Acknowledgment of assistance

AI systems helped develop the argument, check the calculations and prepare the text and code. The author directed the work.

# References

\raggedright

1. W. Bruzda, S. Friedland and K. Życzkowski. *Tensor rank and entanglement of pure quantum states*. [arXiv:1912.06854v4](https://arxiv.org/abs/1912.06854v4), 2022. Display (4.25) of the PDF is numbered (4.28) in the HTML version.
2. Google DeepMind, Formal Conjectures. [Generic and maximal rank of 3-tensors](https://google-deepmind.github.io/formal-conjectures/src/FormalConjectures/Arxiv/%C2%AB0805.3777%C2%BB/TensorRank/), declaration `isMaxRank_cube`, consulted 16 December 2026.
3. T. Sumi, M. Miyazaki and T. Sakata. *About the maximal rank of 3-tensors over the real and the complex number field*. [arXiv:0806.4048v2](https://arxiv.org/abs/0806.4048v2), 2008.
4. M. D. Atkinson and S. Lloyd. Bounds on the ranks of some 3-tensors. *Linear Algebra and its Applications* **31** (1980), 19–31. [DOI 10.1016/0024-3795(80)90202-5](https://doi.org/10.1016/0024-3795(80)90202-5). Read in the [authors' copy](https://www.cs.otago.ac.nz/staffpriv/mike/Papers/Matrices/BoundsTensorRank.pdf).
5. S. Bandyopadhyay, S. Halder and M. Nathanson. *Entanglement as a resource for local state discrimination in multipartite systems*. [arXiv:1510.02443v3](https://arxiv.org/abs/1510.02443v3), 2016.
6. A. Pospelov. *Bounds for bilinear complexity of noncommutative group algebras*. [arXiv:1003.4679v1](https://arxiv.org/abs/1003.4679v1), 2010.
7. M. Bläser. *A complete characterization of the algebras of minimal bilinear complexity*. *SIAM Journal on Computing* **34** (2005), 277–298. [DOI 10.1137/S0097539703438277](https://doi.org/10.1137/S0097539703438277). Classification as stated in [6, Theorem 3].
8. K. Josefsson. *The maximal rank of a 4 × 4 × 4 tensor is eight*. Manuscript dated 13 December 2026 with a Lean 4 formalization, public GitHub repository [`kejace/maxrank-444`](https://github.com/kejace/maxrank-444), first commit `1c26e55` of 13 December 2026, 10:33 UTC; cited at [revision `643804e`](https://github.com/kejace/maxrank-444/blob/643804ec9ae3136c63b6525d4fce11b7891b1d3c/paper/maxrank444.tex) of 14 December 2026, 17:00 UTC. The manuscript has no author line; the author is named in the repository's metadata file.
9. Open Math Results. [Improved bounds $8\le\operatorname{MaxR}_{\mathbb C}(4,4,4)\le9$ and complete singular-slice classification for 4 × 4 × 4 complex tensors](https://github.com/kolinhuang0427/open-math-results/blob/d57949770b7b283708b2437e6e854948f690a72b/targets/atkinson-1980-max-rank-4x4x4-c/PROOF.md). Public GitHub repository, revision `d579497`, 7 December 2026.
10. J. Yang. *Maximal rank of 4 × 4 × 4 and k × 4 × 3 tensors over $\mathbb F_2$*. [arXiv:2609.05648v1](https://arxiv.org/abs/2609.05648v1), 2026.
11. J. Buczyński and M. Michałek. *The asymptotics of maximal rank of three-way tensors*. [arXiv:2611.34052v1](https://arxiv.org/abs/2611.34052v1), 2026.
