# Abstract {-}

Let $D=\{t_1,t_2,t_3,t_4\}\subset\mathbb Z^2\setminus\{0\}$ generate $\mathbb Z^2$, and let $\delta(D)$ be the largest upper density of a set $A\subset\mathbb Z^2$ with no two elements differing by an element of $\pm D$ (the Motzkin density). Every character gives the lower bound $\kappa(D)=\max_{\theta}\min_i\|\theta\cdot t_i\|$, where $\|\cdot\|$ is the distance to the nearest integer. We prove that $\delta(D)=\kappa(D)$ whenever $\kappa(D)\le 3/8$ and no three elements of $D$ are parallel, with no bound on the coordinates of $D$ (Theorem 1). In these cases a periodic set attains the density, which answers Questions 2.8 and 2.10 of Candela, Chamizo and Córdoba positively for the corresponding relation lattices of rank two in $\mathbb Z^4$. Through their reduction, it also gives equality in their lower bound $\operatorname{Md}_{\mathbb T}\ge\kappa_{\mathbb T}$ for the four-element sets in the circle group with the same relation lattices (Corollary 11). The proof has three parts. Sets with a repeated difference reduce to the rank-one formula. Sets with a relation of length three are handled on paper, with the exact value $t/(3t+1)$ or $1/3$. Otherwise a short relation and the character bound confine the relation lattice to a finite list. An exact enumeration of 1,568,906 relation bases leaves 198 classes, and an integer-weighted window certifies each (Computational result 2). Two independently written programs check the enumeration and the certificates in exact arithmetic. Preprint, not peer reviewed.

# Introduction

For a finite set $D$ in an abelian group, Motzkin's problem asks for the largest density of a set whose difference set misses $D$. Candela, Chamizo and Córdoba [CCC] reduce the problem in compact abelian groups to quotients $\mathbb Z^r/\Lambda$ by lattices $\Lambda$, with the images of the unit vectors as forbidden differences [CCC, Theorem 2.5]. They ask whether the density is always rational and whether it is attained by a periodic set [CCC, Questions 2.8 and 2.10]. They treat relation lattices of rank one, with the value $\lfloor k/2\rfloor/k$ for a generator of one-norm $k$ [CCC, Theorem 4.1], and of rank $r-1$, hence all cases with $r\le3$.

Four elements of $D$ generating $\mathbb Z^2$ give a relation lattice of rank two in $\mathbb Z^4$, the smallest case not covered by these results. Every character $\theta$ gives the lower bound $\min_i\|\theta\cdot t_i\|$ (Lemma 3), so $\delta(D)\ge\kappa(D)$. For three differences generating an infinite subgroup of a compact abelian group, equality was shown in an earlier preprint of the author [P120, Theorem 2], building on an unrefereed proof for three integers cited there. For four differences in $\mathbb Z^2$, earlier preprints of the author give exact values for several infinite families and for every generating set in the box $[-3,3]^2$ [P122], and equality for all but a vanishing proportion of $(d+2)$-tuples in $[-B,B]^d$ [P123]. The last result permits infinitely many exceptions.

**Theorem 1.** *Let $D=\{t_1,t_2,t_3,t_4\}\subset\mathbb Z^2\setminus\{0\}$ generate $\mathbb Z^2$, with no three elements parallel. If $\kappa(D)\le3/8$, then $\delta(D)=\kappa(D)$, and a periodic $D$-avoiding set has density $\kappa(D)$.*

Repetitions up to sign are allowed. The hypothesis on parallel elements excludes three differences on one line through the origin. In that case $\delta(D)$ and $\kappa(D)$ both equal the corresponding values for three integer differences (Remark 10), and the statement becomes the three-integer case of [P120, Theorem 1].

The proof has three parts (Figure 2). A repeated difference reduces to at most three differences (Proposition 6). A relation of length three is handled on paper (Proposition 7). Otherwise a shortest relation has length $k\ge4$, and the hypothesis $\kappa(D)\le 3/8$ bounds both $k$ and a second basis vector of the relation lattice (Lemma 8). This leaves finitely many lattices up to relabelling. An exact enumeration finds 198 classes, each certified by a weighted window whose maximum independent weight matches the character bound (Computational result 2). Table 2 lists the classes by density. Propositions 6 and 7 do not use the hypothesis $\kappa(D)\le3/8$.

We searched arXiv, OpenAlex, zbMATH Open, TheoremSearch, Zenodo (by title and by relevance), GitHub (repositories, code and pull requests, including google-deepmind/formal-conjectures), the Hexagon catalogue and the web on 24 December 2026. We found no earlier proof of Theorem 1. This is not a claim of priority. The search log is in the archive; some OpenAlex queries failed with rate limits and were replaced by arXiv, Zenodo and web searches.

| Source | Setting | Statement |
|---|---|---|
| [CCC, Theorem 4.1] | relation lattice of rank one, any $r$ | $\delta=\lfloor k/2\rfloor/k$ (equal to $\kappa$; for three planar differences see Proposition 6; for $G=\mathbb T$ also [CCC, Section 6]) |
| [CCC, Theorem 5.1] | relation lattice of rank $r-1$ | periodic optimum exists, value rational |
| [P120, Theorems 1 and 2] | at most three differences generating an infinite subgroup of a finitely generated (Theorem 1) or compact (Theorem 2) abelian group | $\delta=\kappa$ (preprint; relies on an unrefereed input) |
| [P122] | four differences in $[-3,3]^2$; families such as $\{(1,0),(0,1),(a,a),(a,-a)\}$ | $\delta=\kappa$ for 1,437 classes; exact formulas (preprint) |
| [P123] | $d+2$ differences in $[-B,B]^d$ | $\delta=\kappa$ for all but $O_d(B^{d(d+2)-1/20})$ tuples (preprint) |
| Theorem 1 | four differences generating $\mathbb Z^2$, no three parallel, any coordinates | $\delta=\kappa$ whenever $\kappa\le3/8$ |

Table: Known exact results for missing differences with relation rank at most two, and the result of this note.

| $\kappa(D)$ | 1/3 | 6/17 | 5/14 | 4/11 | 7/19 | 10/27 | 3/8 | total |
|---|---|---|---|---|---|---|---|---|
| classes | 4 | 4 | 5 | 36 | 19 | 9 | 121 | 198 |
| window sizes | 12–16 | 18–22 | 16–28 | 12–38 | 20–56 | 28–52 | 8–64 | |

Table: The 198 classes of Computational result 2 by density, with the range of window sizes (number of points). Counts from `logs/enumerate.log`; window sizes from the certificate file.

```{=latex}
\begin{figure}[ht]
\centering
\begin{tikzpicture}
% left: the window (unit = 1cm)
\begin{scope}
\foreach \x in {0,1} \foreach \y in {-1,0,1,2} { \fill[black!15] (\x,\y) circle (0.2); }
\draw[gray] (0,-1)--(1,-1) (0,0)--(1,0) (0,1)--(1,1) (0,2)--(1,2);
\draw[gray] (0,0)--(1,-1) (0,1)--(1,0) (0,2)--(1,1) (1,0)--(0,-1) (1,1)--(0,0) (1,2)--(0,1);
\draw[gray] (0,-1) to[bend left=35] (0,2); \draw[gray] (1,-1) to[bend right=35] (1,2);
\foreach \p in {(0,-1),(0,0),(0,1)} \fill[black] \p circle (0.14);
\node[align=center] at (0.5,-2.0) {\small window: 8 points,\\ \small at most 3 avoid $\pm D$};
\end{scope}
% right: the periodic set
\begin{scope}[xshift=4.5cm,yshift=-1.2cm]
\foreach \x in {0,...,7} \foreach \y in {0,...,7} {
  \pgfmathtruncatemacro{\r}{mod(4*\x+\y,8)}
  \ifnum\r<3 \fill[black] (\x*0.45,\y*0.45) circle (0.09); \else \fill[black!20] (\x*0.45,\y*0.45) circle (0.05); \fi }
\node[align=center] at (1.6,-0.8) {\small $\{x: 4x_1+x_2 \bmod 8\in\{0,1,2\}\}$};
\end{scope}
\end{tikzpicture}
\caption{Exact. The class of $\kappa=3/8$ with $D=\{(0,3),(-1,1),(-1,-1),(1,0)\}$. Left: the certificate window, eight points with unit weights; grey segments join points differing by an element of $\pm D$; at most three points avoid all of them (black: one maximum set). Lemma 4 gives $\delta(D)\le 3/8$. Right: an $8\times8$ patch of the periodic set from the character $\theta=(4,1)/8$, of density $3/8$ (Lemma 3).}
\end{figure}

\begin{figure}[ht]
\centering
\begin{tikzpicture}[node distance=6mm and 4mm, every node/.style={draw, rounded corners, align=center, font=\small, inner sep=3pt}]
\node (T) {Theorem 1: $\kappa(D)\le 3/8$, no three parallel};
\node (A) [below left=8mm and -6mm of T] {repeated difference\\Proposition 6\\(rank $\le 1$)};
\node (B) [below=8mm of T] {relation of length 3\\Proposition 7\\($\delta=\kappa\in\{\tfrac13,\tfrac{t}{3t+1}\}$)};
\node (C) [below right=8mm and -6mm of T] {shortest relation $k\ge4$\\Lemma 8: $k\le 11$, $\|c\|_1\le R_k$};
\node (E) [below=8mm of C] {Computational result 2\\198 classes, windows};
\node (L) [below=8mm of B] {Lemmas 3, 4: character\\and window bounds};
\draw[->] (T)--(A); \draw[->] (T)--(B); \draw[->] (T)--(C); \draw[->] (C)--(E);
\draw[->] (L)--(A); \draw[->] (L)--(B); \draw[->] (L)--(E);
\end{tikzpicture}
\caption{Schematic. Map of the proof.}
\end{figure}
```

# Definitions and three lemmas

Throughout, $D=\{t_1,\dots,t_n\}\subset\mathbb Z^2\setminus\{0\}$ generates $\mathbb Z^2$ as a group. A set $A\subset\mathbb Z^2$ is *$D$-avoiding* if $(A-A)\cap(\pm D)=\emptyset$. A set is *periodic* if $A+P=A$ for a sublattice $P\subset\mathbb Z^2$ of finite index; its density is $|A\cap T|/|T|$ for any set $T$ of representatives of $\mathbb Z^2/P$. Put
$$
\delta(D)=\sup\{\operatorname{dens}A:\ A\text{ periodic and }D\text{-avoiding}\},\qquad
\kappa(D)=\sup_{\theta\in\mathbb R^2}\ \min_i\|\theta\cdot t_i\|.
$$
The relation lattice is $\Lambda=\{m\in\mathbb Z^n:\sum m_it_i=0\}$. It is saturated ($\mathbb Z^n/\Lambda\cong\mathbb Z^2$) and has rank $n-2$. The *length* of $m\in\mathbb Z^n$ is $|m|=\sum|m_i|$, and $m$ is *odd* if $|m|$ is odd.

*Comparison with the definition of [CCC].* Write $s=\max_i\|t_i\|_\infty$ and $F_N=[0,N)^2$. A periodic $D$-avoiding set has upper density along $(F_N)$ equal to its density, so $\delta(D)$ is at most $\operatorname{Md}_{\mathbb Z^2}(D)=\lim_N\phi_D(F_N)/N^2$ of [CCC, Definition 2.1, (2.4)], where $\phi_D(F)$ is the largest size of a $D$-avoiding subset of $F$. Conversely, a largest $D$-avoiding subset of $F_N$, cut to $[0,N-s)^2$ and repeated with period $N\mathbb Z^2$, is $D$-avoiding and periodic of density at least $(\phi_D(F_N)-2sN)/N^2$. Hence $\delta(D)=\operatorname{Md}_{\mathbb Z^2}(D)$, which equals the density $\operatorname{Md}_{\mathbb Z^n/\Lambda}(B_\Lambda)$ studied in [CCC] through the isomorphism $\mathbb Z^n/\Lambda\to\mathbb Z^2$, $e_i\mapsto t_i$.

**Lemma 3 (characters).** *(a) Let $b^{(1)},\dots,b^{(n-2)}$ be a basis of $\Lambda$. If $z\in\mathbb R^n$ satisfies $b^{(j)}\cdot z\equiv\sum_ib^{(j)}_i\pmod 2$ for every $j$, then $\kappa(D)\ge(1-\|z\|_\infty)/2$. (b) Conversely $\kappa(D)=(1-\rho)/2$, where $\rho$ is the minimum of $\|z\|_\infty$ over such $z$; the minimum is attained at a rational $z$. (c) If $\theta=a/N$ with $a\in\mathbb Z^2$, $N\ge1$ and $\gcd(a_1,a_2,N)=1$, and every residue $a\cdot t_i\bmod N$ lies in $[M,N-M]$, then $\{x: a\cdot x\bmod N\in\{0,\dots,M-1\}\}$ is a periodic $D$-avoiding set of density $M/N$. In particular $\delta(D)\ge\kappa(D)$, and $\kappa(D)$ is attained by a rational $\theta$ and by a periodic set.*

*Proof.* Values $x_i\in\mathbb R/\mathbb Z$ are of the form $x_i=\theta\cdot t_i$ for some $\theta\in\mathbb R^2$ exactly when $\sum m_ix_i\equiv0\pmod1$ for all $m\in\Lambda$, since $\mathbb Z^n/\Lambda\cong\mathbb Z^2$ by $e_i\mapsto t_i$ and every character of $\mathbb Z^2$ is $x\mapsto\theta\cdot x$. Write $x_i=(1-z_i)/2$ with $z_i\in(-1,1]$; then $\|x_i\|=(1-|z_i|)/2$, and $\sum m_ix_i\in\mathbb Z$ if and only if $m\cdot z\equiv\sum_im_i\pmod2$. It suffices to impose this on a basis. For (a), a feasible $z$ with $\|z\|_\infty\le 1$ gives a character with $\min_i\|x_i\|=(1-\|z\|_\infty)/2$; if $\|z\|_\infty>1$ the bound is negative. This also gives $\kappa=(1-\rho)/2$ with $\rho$ the infimum. For (b), the constraints say that $(b^{(j)}\cdot z)_j$ lies in a coset $w_0+2\mathbb Z^{n-2}$. For fixed $w$ in the coset, $\min\{\|z\|_\infty: (b^{(j)}\cdot z)_j=w\}$ is a linear program with rational data, attained at a rational vertex. It is at least $\|w\|_\infty/\max_j|b^{(j)}|$, so only finitely many $w$ can beat $z=(1,\dots,1)$, which is feasible. Hence the minimum exists and is rational. For (c), the map $x\mapsto a\cdot x\bmod N$ is onto $\mathbb Z/N$, so the set has density $M/N$. Two of its elements differ by a vector whose residue lies in $\{-(M-1),\dots,M-1\}$, which never contains $\pm(a\cdot t_i)\bmod N$. Finally, take a rational optimal $z$ from (b) and the corresponding rational $\theta$ (its coordinates are integer combinations of the $x_i$, because the $t_i$ generate $\mathbb Z^2$). Write $\theta=a/N$ with $\gcd(a_1,a_2,N)=1$. Each $\|a\cdot t_i/N\|\ge\kappa$ and equality holds for some $i$, so $M=\kappa N$ is an integer and (c) applies. $\square$

For $n=4$ and a basis $b,c$ of $\Lambda$, put $m_i=(b_i,c_i)\in\mathbb Z^2$ (the columns of the $2\times4$ matrix with rows $b,c$). The set $Z=\{\sum_iz_im_i:\|z\|_\infty\le1\}$ is a centrally symmetric polygon whose edges are parallel to the nonzero $m_i$, with support function $h(u)=\sum_k|u\cdot m_k|$. Hence the gauge of $Z$ is
$$
\gamma(w)=\max_{i:\,m_i\ne0}\frac{|\det(m_i,w)|}{\sum_k|\det(m_i,m_k)|},
\qquad
\rho=\min\{\gamma(w): w\in(\textstyle\sum_ib_i,\sum_ic_i)+2\mathbb Z^2\}. \tag{2.1}
$$
The programs compute $\rho$ by (2.1). The second program does not rely on (2.1) for the cases it discards: it builds an explicit rational $z$ with $\|z\|_\infty<1/4$ and checks the two congruences exactly, which by Lemma 3(a) proves $\kappa>3/8$.

**Lemma 4 (windows).** *Let $F\subset\mathbb Z^2$ be finite with weights $w:F\to\mathbb Z_{>0}$, and let $W^*$ be the largest total weight of a $D$-avoiding subset of $F$. Then $\delta(D)\le W^*/\sum_{x\in F}w(x)$. The same holds if $F$ is a finite sequence of points with repetitions, counted with multiplicity.*

*Proof.* Let $A$ be periodic and $D$-avoiding with period lattice $P$ and representatives $T$. For every $x$, $x+T$ is again a set of representatives, so $\sum_{y\in T}\sum_{x\in F}w(x)1_A(x+y)=\sum_xw(x)|A\cap(x+T)|=\operatorname{dens}(A)\,|T|\sum_xw(x)$. For each $y$ the set $\{x\in F:x+y\in A\}$ is $D$-avoiding, so the left side is at most $|T|\,W^*$. $\square$

*Two consequences.* If $\Lambda$ contains an odd relation of length $L$, the corresponding closed walk $0=v_0,v_1,\dots,v_{L-1}$ (each step one of $\pm t_i$, using $|m_i|$ steps of sign $\operatorname{sgn}m_i$ along $t_i$) gives $\delta(D)\le(L-1)/(2L)$: consecutive points (cyclically) differ by an element of $\pm D$, so a $D$-avoiding subset contains at most $(L-1)/2$ of the $L$ terms. The window $\{0,t_1\}$ gives $\delta(D)\le1/2$.

We also use translation-invariant random sets. If $A$ is periodic with representatives $T$ and $U$ is uniform on $T$, then $f(x)=1_A(x+U)$ satisfies $\Pr(f(x)=1)=\operatorname{dens}A$ for every $x$, and $\Pr(f(x)\ne f(x+v))$ does not depend on $x$.

**Lemma 5 (relabelling).** *Let $D=\{t_i\}$ and $D'=\{t'_i\}$ be generating four-element sets with relation lattices $\Lambda,\Lambda'$. If $\Lambda'=\sigma\Lambda$ for a signed permutation $\sigma$ of the coordinates of $\mathbb Z^4$, then $\delta(D)=\delta(D')$ and $\kappa(D)=\kappa(D')$.*

*Proof.* Reordering $D$ and replacing some $t_i$ by $-t_i$ changes neither $\pm D$ nor the two quantities, and it changes $\Lambda$ by the corresponding signed permutation. So we may assume $\Lambda'=\Lambda$. Then $t_i\mapsto t'_i$ defines an isomorphism $\varphi$ of $\mathbb Z^2$ (both are $\mathbb Z^4/\Lambda$), i.e. $\varphi\in GL_2(\mathbb Z)$. It maps periodic $D$-avoiding sets to periodic $D'$-avoiding sets of the same density, and $\theta\mapsto\theta\circ\varphi^{-1}$ matches the character values. $\square$

# Results

Throughout, "$D$ as in Theorem 1" means four nonzero vectors generating $\mathbb Z^2$ with no three parallel; the condition $\kappa(D)\le3/8$ is stated separately wherever it is used.

**Proposition 6 (at most three distinct differences).** *Let $E\subset\mathbb Z^2\setminus\{0\}$ generate $\mathbb Z^2$, with $|E|\le3$ and no two elements equal up to sign. If $|E|=2$, then $\delta(E)=\kappa(E)=1/2$. If $|E|=3$, the relation lattice is generated by one primitive vector $m$, and $\delta(E)=\kappa(E)=\lfloor|m|/2\rfloor/|m|$.*

This is consistent with [CCC, Theorem 4.1]; we give the short argument because both sides are needed.

**Proposition 7 (relations of length three).** *Let $D$ be as in Theorem 1, with no two elements equal up to sign, and suppose $\Lambda$ contains a relation of length three. Then $\delta(D)=\kappa(D)$, and this value is $1/3$ or $t/(3t+1)$ for a positive integer $t$, with $t$ given in (4.2).*

**Computational result 2.** *Consider the pairs $(b,c)\in\mathbb Z^4\times\mathbb Z^4$ with $b$ nonnegative, nondecreasing, $\gcd(b_1,\dots,b_4)=1$, $|b|=k$ for $k\in\{4,5,6,7,8,9,11\}$, and $|c|\le R_k$, where $(R_4,R_5,R_6,R_7,R_8,R_9,R_{11})=(6,22,7,12,8,11,11)$. Among the 1,568,906 such pairs, those whose $2\times2$ minors have greatest common divisor 1, whose matrix has no zero column, whose row lattice has no nonzero vector of length at most 3, and whose defect (2.1) satisfies $\rho\ge1/4$ fall into exactly 198 classes under signed permutations of coordinates. For each class the archive holds a generating set $D$ with that relation lattice, a character $\theta=a/N$ and a weighted window that together give $\delta(D)=\kappa(D)=M/N$ by Lemmas 3(c) and 4. The values are in Table 2.*

*Proof of Theorem 1.* If two elements of $D$ are equal up to sign, remove repetitions. The remaining set $E$ generates $\mathbb Z^2$, has the same Cayley graph and the same $\kappa$, and has two or three elements; Proposition 6 applies. Otherwise, a relation of length 1 would be a zero element and a relation of length 2 would be $2t_i=0$ or $t_i=\pm t_j$, so the shortest nonzero relation has length $k\ge3$. If $k=3$, Proposition 7 applies. If $k\ge4$, Lemma 8 gives a signed permutation $\sigma$ and a basis $b,c$ of $\sigma\Lambda$ among the pairs of Computational result 2, and the pair passes all four filters: the minors have greatest common divisor 1 because $\sigma\Lambda$ is saturated; a zero column would make three elements of $D$ parallel (Lemma 8(i)); the shortest length is $k\ge4$; and $\rho\ge1/4$ is the hypothesis $\kappa(D)\le3/8$ by Lemma 3(b). Hence $\sigma\Lambda$ is in one of the 198 classes, and Lemma 5 transfers $\delta=\kappa$ from the certified generating set. The periodic set comes from Lemma 3(c). $\square$

**Corollary 9.** *For every saturated rank-two lattice $\Lambda\subset\mathbb Z^4$ arising as the relation lattice of a set $D$ as in Theorem 1 with $\kappa(D)\le3/8$, $\operatorname{Md}_{\mathbb Z^4/\Lambda}(B_\Lambda)=\kappa(D)$ is rational and attained by a periodic set.* This is a positive answer to [CCC, Questions 2.8 and 2.10] for these lattices. We make no claim about [CCC, Question 2.9] (whether the infimum over finite tiling sets in [CCC, Lemma 2.3] is attained); the window bounds of Lemma 4 use weights and need not come from a tiling set. Right after Question 2.10, [CCC] remark that a positive answer to Question 2.10 would also answer Question 2.9 positively. A recent unrefereed preprint [B26] gives an example in $\mathbb Z$ that it presents as a negative answer to Question 2.9 for which Question 2.10 has a positive answer. The two statements conflict; we do not decide between them, and nothing in this note depends on either.

**Remark 10 (three parallel differences).** Suppose $t_i=a_iu$ for $i=1,2,3$ with $u$ primitive and $a_i\in\mathbb Z\setminus\{0\}$, and $t_4$ not parallel to $u$. Write $\delta_{\mathbb Z}$ and $\kappa_{\mathbb Z}$ for the two quantities for $\{a_1,a_2,a_3\}\subset\mathbb Z$. A periodic $D$-avoiding set meets each line $x+\mathbb Zu$ in a periodic set avoiding $\{a_i\}$; averaging over the finitely many classes of lines gives $\delta(D)\le\delta_{\mathbb Z}$. If $\alpha\in\mathbb R$ attains $\kappa_{\mathbb Z}$, the real solution $\theta$ of $\theta\cdot u=\alpha$, $\theta\cdot t_4=1/2$ gives $\kappa(D)\ge\kappa_{\mathbb Z}$. With Lemma 3(c), $\kappa_{\mathbb Z}\le\kappa(D)\le\delta(D)\le\delta_{\mathbb Z}$, so $\delta(D)=\kappa(D)$ whenever $\delta_{\mathbb Z}=\kappa_{\mathbb Z}$. For three nonzero integers this equality is the case $\Gamma=\mathbb Z$ of [P120, Theorem 1], a preprint whose proof relies on an unrefereed input cited there. We do not include this case in Theorem 1.

**Corollary 11 (the circle group).** *Let $D'=\{\alpha_1,\dots,\alpha_4\}\subset\mathbb T\setminus\{0\}$ with no two elements equal up to sign, put $\alpha=(\alpha_1,\dots,\alpha_4)$ and $\Lambda(\alpha)=\{n\in\mathbb Z^4:n\cdot\alpha=0\text{ in }\mathbb T\}$, and suppose that $\Lambda(\alpha)$ equals the relation lattice $\Lambda$ of a set $D$ of four generating differences in $\mathbb Z^2$, no three parallel, with $\kappa(D)\le3/8$. Then $\operatorname{Md}_{\mathbb T}(D')=\kappa_{\mathbb T}(D')=\kappa(D)$; in particular the inequality (6.1) of [CCC] holds with equality for $D'$.*

Here $\kappa_{\mathbb T}(D')$ is the maximum of $\min_i\|\beta_i\|$ over $\beta$ in the closure of $\mathbb Z\alpha$ in $\mathbb T^4$, as in [CCC, Theorem 6.2, (6.1)], which gives $\operatorname{Md}_{\mathbb T}(D')\ge\kappa_{\mathbb T}(D')$; in [CCC, Section 6] the authors write that it is natural to wonder whether this inequality is always an equality. The condition that no two elements are equal up to sign is the convention of [CCC, Section 1] under which their Theorem 2.5 is stated. Such sets $D'$ exist for every $D$ as in Theorem 1 with no two elements equal up to sign: take $\alpha_i=\theta\cdot t_i\bmod1$ with $1,\theta_1,\theta_2$ linearly independent over $\mathbb Q$; then $n\cdot\alpha=(\sum_in_it_i)\cdot\theta$ is an integer only if $\sum_in_it_i=0$, so $\Lambda(\alpha)=\Lambda$, and the $\alpha_i$ are nonzero and pairwise not equal up to sign because the $t_i$ are.

*Proof.* In the proof of [CCC, Lemma 6.1] the closure of $\mathbb Z\alpha$ is identified with $\{\beta\in\mathbb T^4:\Lambda(\alpha)\subset\Lambda(\beta)\}$. By the first step of the proof of Lemma 3, these $\beta$ are exactly the vectors $(\theta'\cdot t_i)_i$ for $\theta'\in\mathbb R^2$, so $\kappa_{\mathbb T}(D')=\kappa(D)$. By [CCC, Theorem 2.5], $\operatorname{Md}_{\mathbb T}(D')=\operatorname{Md}_{\mathbb Z^4/\Lambda}(B_\Lambda)$, which equals $\delta(D)$ by the comparison in Section 2, and $\delta(D)=\kappa(D)$ by Theorem 1. $\square$

# Proofs

## Proof of Proposition 6

If $|E|=2$, $E$ is a basis of $\mathbb Z^2$, $\Lambda=0$, $z=0$ is feasible in Lemma 3(a), and the window $\{0,t_1\}$ gives $\delta\le1/2$. If $|E|=3$, $\Lambda$ has rank one and is saturated, so it is generated by a primitive $m$; put $L=|m|$. If $L$ is even, $z=0$ is feasible ($m\cdot0=0\equiv L$), so $\kappa\ge1/2\ge\delta$. If $L$ is odd, $z_i=\operatorname{sgn}(m_i)/L$ gives $m\cdot z=1\equiv\sum m_i\pmod2$, so $\kappa\ge(L-1)/(2L)$, and the odd closed walk of length $L$ gives $\delta\le(L-1)/(2L)$. $\square$

## Proof of Proposition 7

Let $r$ be a relation of length three. Replacing some $t_i$ by $-t_i$ and reordering, $r=(1,1,1,0)$ or $r=(2,1,0,0)$; $(3,0,0,0)$ would give $t_1=0$. In both cases $r$ is primitive, so it extends to a basis $r,s$ of $\Lambda$. The three points $0,t_1,t_1+t_2$ (respectively $0,t_1,2t_1$) pairwise differ by elements of $\pm D$, so Lemma 4 gives
$$
\delta(D)\le1/3. \tag{4.1}
$$
Call $i$ *active* if $r_i\ne0$ and put $J=\sum_{r_i=0}|s_i|$, which does not depend on the choice of $s$ (it is unchanged by $s\mapsto\pm s+jr$).

*(i) A zero column means three parallel elements.* If $r_i=s_i=0$, then $t_i$ occurs in no relation, so the other three elements satisfy two independent relations and span a group of rank one. This is excluded. Hence $J\ge1$, and for $r=(2,1,0,0)$ both inactive entries of $s$ are nonzero, so $J\ge2$.

*(ii) $J\ge2$.* Take $z_i=1/3$ for active $i$; then $r\cdot z=1\equiv3=\sum r_i$. For inactive $i$ let $z_i$ range over $[-1/3,1/3]$; then $s\cdot z$ ranges over the interval of center $\sigma=\frac13\sum_{\text{active}}s_i$ and radius $J/3$. If $J\ge3$ this interval has length at least two and contains a number $\equiv\sum_is_i\pmod2$. If $J=2$, then $\sum_{\text{inactive}}s_i\equiv J\equiv0$, so $\sum_is_i-\sigma\equiv\frac23\sum_{\text{active}}s_i\pmod 2$, whose distance to $2\mathbb Z$ is $0$ or $2/3=J/3$. In both cases Lemma 3(a) gives $\kappa\ge1/3$, and (4.1) gives $\delta=\kappa=1/3$.

*(iii) $J=1$.* Then $r=(1,1,1,0)$ and $s_4=\pm1$. Subtract $(\min_{i\le3}s_i)\,r$ from $s$, permute the first three coordinates so that $0=s_1\le s_2\le s_3$, and replace $t_4$ by $-t_4$ if needed, so that $s=(0,b,c,1)$ with $0\le b\le c$. If $2b>c$, replace $s$ by $cr-s=(c,c-b,0,-1)$, change the sign of $t_4$ and exchange the first and third coordinates; this gives $s=(0,c-b,c,1)$ with $2(c-b)<c$. So we may assume $0\le2b\le c$, and $c\ge1$ because $c=0$ would give $t_4=0$. All these operations are changes of basis of $\Lambda$ or the operations of Lemma 5. Now $t_1+t_2+t_3=0$ and $t_4=-(bt_2+ct_3)$.

If $3\nmid b+c$, take $z=(\frac13,\frac13,\frac13,z_4)$: we need $z_4\equiv b+c+1-\frac{b+c}3=\frac{2(b+c)+3}{3}\pmod 2$, and this residue is $5/3$ or $1/3$ modulo 2 when $b+c\equiv1$ or $2\pmod 3$, so $|z_4|=1/3$ suffices. Then $\kappa\ge1/3$ and $\delta=\kappa=1/3$ by (4.1).

If $3\mid b+c$, put
$$
t=\frac{2c-b}{3}, \tag{4.2}
$$
a positive integer since $2c-b=3c-(b+c)$ and $2c-b\ge 3c/2>0$. We show $\delta(D)=\kappa(D)=t/(3t+1)$.

*Upper bound.* Let $A$ be periodic and $D$-avoiding, $f$ the random translate above, $p=\operatorname{dens}A$, and $q(v)=\Pr(f(0)\ne f(v))$. By translation invariance, $q(u+v)\le q(u)+q(v)$. For $j\in\{1,2\}$ put $y_j=t_3-t_j$. The points $0,t_3,-t_j$ pairwise differ by $t_3$, $t_j$ and $t_3+t_j=-t_{3-j}$, so they form a triangle of the Cayley graph, and so do $y_j,t_3,-t_j$ (differences $t_j$, $t_3$, $t_3+t_j$). If $f(0)=1$ and $f(y_j)=0$, then $t_3$ and $-t_j$ are adjacent to $0$, hence vacant, so the triangle $\{y_j,t_3,-t_j\}$ is empty; symmetrically if $f(0)=0$ and $f(y_j)=1$. A triangle contains at most one point of $A$, so it is empty with probability $1-3p$. Hence $q(y_j)\le2(1-3p)$. Next,
$$
-t_4=bt_2+ct_3=\frac{c+b}{3}\,y_1+\frac{c-2b}{3}\,y_2,
$$
with nonnegative integer coefficients summing to $t$ (expand with $t_1=-t_2-t_3$). Since $0$ and $-t_4$ cannot both be in $A$, $q(-t_4)=2p$. Subadditivity gives $2p\le t\cdot2(1-3p)$, i.e. $p\le t/(3t+1)$.

*Lower bound.* Assign residues $t,t,t+1,-t$ modulo $3t+1$ to $t_1,\dots,t_4$. The relation $r$ gives $3t+1\equiv0$. The relation $s$ gives $bt+c(t+1)-t$, and $3(bt+ct+c-t)=(b+c)\,3t+3c-3t\equiv-(b+c)+3c+1=3t+1\equiv0$ (using $3t\equiv-1$), so $bt+ct+c-t\equiv0$ because $\gcd(3,3t+1)=1$. These residues therefore define a character of $\mathbb Z^4/\Lambda\cong\mathbb Z^2$, which is onto $\mathbb Z/(3t+1)$ since $\gcd(t,t+1)=1$. All four residues lie in $[t,2t+1]$, so Lemma 3(c) with $M=t$, $N=3t+1$ gives a periodic $D$-avoiding set of density $t/(3t+1)$. $\square$

## The finite reduction

**Lemma 8.** *Let $D$ be as in Theorem 1, with no two elements equal up to sign, shortest nonzero relation length $k\ge4$, and $\kappa(D)\le3/8$. (i) The matrix of any basis of $\Lambda$ has no zero column. (ii) There are a signed permutation $\sigma$ and a basis $b,c$ of $\sigma\Lambda$ with $b\ge0$ nondecreasing, $|b|=k$, $k\le8$ if $k$ is even, $k\le11$ if $k$ is odd, and $|c|\le R_k=\lfloor d_k+k/2\rfloor$, where $d_k=4$ for even $k$ and $d_k=4k/(k-4)$ for odd $k$.*

*Proof.* (i) is the argument of Section 4.2(i). (ii) Let $b'$ be a shortest nonzero relation; it is primitive (a proper divisor would be shorter), so it extends to a basis $b',c'$. A signed permutation makes $b=\sigma b'$ nonnegative and nondecreasing with $\gcd(b_i)=1$. Put $c_0=\sigma c'$ and $\varphi(x)=|c_0-xb|$ for real $x$, a convex piecewise linear function with minimum $d>0$ at some $x^*$. Take $c=c_0-\operatorname{round}(x^*)\,b$; then $\varphi_c(x)=|c-xb|$ attains its minimum $d$ at some $|x|\le1/2$, so
$$
k\le|c|\le d+k/2 \tag{4.3}
$$
(the first inequality because $c\neq0$ is a relation and $k$ is the shortest length). In particular $d\ge k/2$.

By linear programming duality, $d=\min_x|c-xb|=\max\{c\cdot v:\ \|v\|_\infty\le1,\ b\cdot v=0\}$; take such a $v$. Put $z^0=0$ if $k$ is even and $z^0=(1/k,\dots,1/k)$ if $k$ is odd; then $b\cdot z^0\equiv k=\sum b_i\pmod2$ (for odd $k$, $b\cdot z^0=1$). Choose $\lambda\in[-1/d,1/d]$ with $c\cdot(z^0+\lambda v)=c\cdot z^0+\lambda d\equiv\sum c_i\pmod2$, possible because $\lambda d$ ranges over an interval of length two. Since $b\cdot v=0$, $z=z^0+\lambda v$ satisfies both congruences, and Lemma 3 gives
$$
\tfrac14\le\rho\le\|z\|_\infty\le\frac{k\bmod 2}{k}+\frac1d. \tag{4.4}
$$
For even $k$ this gives $d\le4$, hence $k\le2d\le8$. For odd $k$, $d\ge k/2$ gives $1/4\le3/k$, so $k\le11$, and $d\le1/(1/4-1/k)=4k/(k-4)$. With (4.3), $|c|\le R_k$. $\square$

The radii are $R_4=6$, $R_5=22$, $R_6=7$, $R_7=12$, $R_8=8$, $R_9=11$ and $R_{11}=11$.

# Verification

The archive contains the certificate file `verify/certificates_38.jsonl` (198 lines: a generating set $D$, a character $a$ modulo $N$, the value $M$, window points and positive integer weights) and two independently written checkers. Both use only the Python standard library and exact integer or rational arithmetic, refuse to run under `python -O`, and print their final line only after all assertions hold.

`verify/check_three_eighths.py` reads every certificate, computes the relation lattice of $D$ by unimodular column operations, computes $\kappa$ by (2.1), checks that $\kappa=M/N$, that $\gcd(a_1,a_2,N)=1$ and every residue $a\cdot t_i\bmod N$ lies in $[M,N-M]$, and computes the largest independent weight in the window by branch and bound with an edge-cover bound, asserting $W^*N\le M\sum w$. It then enumerates the 1,568,906 pairs of Computational result 2, applies the four filters, computes the exact shortest length of the row lattice, reduces the survivors to classes by the lexicographically least normalized Plücker vector over the 384 signed permutations, and asserts that the classes and the certificates match one to one. Output: `logs/enumerate.log` (41 s).

`verify/check_witness.py` repeats the enumeration with separately written code: short relations are detected by testing all 128 vectors of length at most 3 for membership by Cramer's rule; every basis discarded because $\kappa>3/8$ is discarded only after an explicit rational $z$ with $\|z\|_\infty<1/4$ satisfying both congruences has been built and checked; classes are keyed by the Hermite normal form; window maxima are recomputed by a memoized recursion over connected components; and the character bound is recomputed by trying all $N^2$ characters modulo $N$. Output: `logs/witness.log` (335 s).

`verify/stress.py` checks that every checker refuses `-O`, recomputes the defect (2.1) against brute-force character searches on random lattices, checks Lemma 8's inequality (4.4) and the bound $d\ge k/2$ on random lattices, checks the residues of Proposition 7 (case $J=1$) for all $0\le 2b\le c\le 60$ with $3\mid b+c$ and the identity for $-t_4$, and runs mutation tests: raising or lowering $M$, a zero character, a moved difference, a deleted certificate, radii $R_k$ replaced by $k$, and the weaker threshold $2/5$ in place of $3/8$ must all be rejected. Output: `logs/stress.log` (700 s). Timings are on one core of an Apple silicon laptop.

The programs check the finite statement of Computational result 2. They do not check Lemmas 3–5, Propositions 6 and 7 or Lemma 8, which are proved above.

# Scope and limits

- Theorem 1 assumes $\kappa(D)\le3/8$ and no three parallel elements. The case of three parallel elements is reduced to three integer differences in Remark 10 and is not claimed here.
- Above $3/8$ the method of Section 4.3 still bounds $k$, but for thresholds $\kappa\ge2/5$ (that is, $\rho\le1/5$) the bound (4.4) no longer bounds $d$ when $k=5$, so a different argument is needed there. We make no claim above $3/8$.
- The finite part is computer-assisted. Correctness rests on the two checkers and on the reduction in Lemma 8; the checkers were written independently of each other but by the same author with AI assistance.
- The certificate windows were found by a search not included in the archive; only the exact replay is used.

# AI disclosure

Text and code were produced with substantial help from AI systems. The author directed the work.

# References {-}

- [B26] Dominik M. B., Periodic optima without exact finite bounds for sets with missing differences, Zenodo preprint (14 December 2026), doi:10.5281/zenodo.25189814. Not refereed.
- [CCC] P. Candela, F. Chamizo and A. Córdoba, On sets with missing differences in compact abelian groups, Acta Mathematica Hungarica 177 (2025), 297–325, doi:10.1007/s10474-025-01574-8; arXiv:2408.09301v4. Theorem, question and equation numbers refer to arXiv v4.
- [P120] A. R. Pullagurla, The Motzkin density of at most three missing differences generating an infinite subgroup of a compact abelian group equals the character bound $\kappa$ (discrete core formalized in Lean 4), Zenodo preprint (11 December 2026), doi:10.5281/zenodo.25078174. Not refereed.
- [P122] A. R. Pullagurla, Exact Motzkin densities for four missing differences in $\mathbb{Z}^2$: the set $\{(1,0), (0,1), (a,a), (a,-a)\}$ gives $a/(2a+2)$, every generating set in $[-3,3]^2$ attains the character bound (computer-assisted), and odd dilations of rank-two relation lattices, Zenodo preprint (12 December 2026), doi:10.5281/zenodo.25118332. Not refereed.
- [P123] A. R. Pullagurla, Exact Motzkin density for almost all sets of $d+2$ missing differences in $\mathbb{Z}^d$, Zenodo preprint (12 December 2026), doi:10.5281/zenodo.25127751. Not refereed.
