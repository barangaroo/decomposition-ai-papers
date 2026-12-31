**Abstract.** Run $N$ steps of gradient descent $x_{k+1}=x_k-h_k\nabla f(x_k)$, with step sizes $h=(h_0,\dots,h_{N-1})$ fixed in advance, on a convex function $f$ on $\mathbb{R}^d$ whose gradient is $1$-Lipschitz. Let $\Psi_N^{(d)}(h)$ be the worst case of $\|\nabla f(x_N)\|^2/\big(2(f(x_0)-\min f)\big)$. Grimmer, Shu and Wang build schedules for this criterion by joining shorter ones, and conjecture that every optimal schedule is of this kind. We prove, with computer assistance, that for every $N\ge1$ at least one of the best schedules of their family is a strict local minimizer of $\Psi_N^{(d)}$ for all $d\ge N+1$: every other schedule close enough to it has a larger worst case, by an amount at least proportional to the distance. This was known for $N\le25$, there for all best schedules. The proof gives, for each $N$, the Gram matrix of a function for which the upper bound is attained and stationary in $h$, by a recursion that follows the construction of the schedule. The computer part consists of finitely many inequalities, checked in ball arithmetic in about 11 seconds. The statement is local, so the conjecture stays open for $N\ge6$. Preprint, not peer reviewed.

# Introduction and prior work {#sec-intro}

Let $\mathcal F(\mathbb{R}^d)$ be the set of convex differentiable functions $f:\mathbb{R}^d\to\mathbb{R}$ with $\|\nabla f(x)-\nabla f(y)\|\le\|x-y\|$ that attain their minimum. For $h\in\mathbb{R}^N$ gradient descent computes $x_{k+1}=x_k-h_k\nabla f(x_k)$, $k=0,\dots,N-1$. Put
$$
\Psi_N^{(d)}(h)=\sup\Big\{\frac{\|\nabla f(x_N)\|^2}{2\,(f(x_0)-\min f)}:\ f\in\mathcal F(\mathbb{R}^d),\ x_0\in\mathbb{R}^d,\ f(x_0)>\min f\Big\}.
$$
Which $h$ makes this worst case smallest? For fixed $h$ and large $d$ the worst case is the value of a semidefinite program, by the interpolation theorem of Taylor, Hendrickx and Glineur [THG17, Theorem 4]. The choice of $h$ is a nonconvex problem. Among methods whose steps combine all earlier gradients with coefficients fixed in advance, the optimal one for this criterion is known and unique if $d\ge N+2$ [GJP26, Theorem 1.2].

Grimmer, Shu and Wang [GSW25], and Zhang and Jiang [ZJ26], construct schedules for every $N$ by joining shorter ones and prove their worst-case values. Grimmer, Shu and Wang call a schedule basic if their joins build it from the empty schedule, and conjecture that for each $N$ every minimax optimal schedule for the final gradient is basic and $g$-composable [GSW25, Conjecture 2]. For $N\le5$ and $d\ge N+1$ this is proved in [Pul26a]; for $N\le2$ and nonnegative steps an earlier proof is due to Agrawal [Agr26, Theorem 4(i)]. If the conjecture holds and an optimal schedule exists, no small change of the steps improves a best schedule of the family. This local statement was proved for all best schedules with $N\le25$ in [Pul26b], by a criterion valid for every $N$ whose hypotheses were checked by computer one schedule at a time. Here we show that the hypotheses hold for every $N$, for one best schedule of each length. Table 1 places this among the known results. Figure 1 shows one of the schedules and one of the matrices that the proof constructs.

| Source | Steps | Statement on the final gradient | Status |
|---------------------|--------|---------------------------------------|----------------|
| Zhang–Jiang [ZJ26], Grimmer–Shu–Wang [GSW25] | all $N$ | constructed schedules with their worst case; [GSW25] conjectures that all optimal schedules are of this kind | worst case proved |
| Agrawal [Agr26, Theorem 4(i)] | $N\le2$ | the constructed schedule is the only global minimizer among $h\ge0$ | proof, not refereed |
| [Pul26a, Theorem 1] | $N\le5$ | all global minimizers among $h\in\mathbb{R}^N$, $d\ge N+1$ | computer-assisted, not refereed |
| [Pul26b, Theorem 1] | $N\le25$ | every best basic schedule is a strict local minimizer, $d\ge N+1$ | computer-assisted, not refereed |
| This note, Theorem 1 | all $N$ | a best basic schedule is a strict local minimizer, $d\ge N+1$ | computer-assisted |

Table: Results on fixed step sizes of gradient descent for a small final gradient, given $f(x_0)-\min f$.

*What is not new.* Section \ref{sec-best} uses that a best $s$-schedule can be split evenly. Liu, Chen, Jiang and Wang [LCJW26, Theorems 3.1 and 3.2] proved this, with a full description of ties, and with it Conjecture 4.17 of [ZJ26]; the bound $A(L)\le L^p$ in Lemma 4 is their Proposition D.2. We include short proofs so that this note does not depend on that preprint. The schedules, their rates and the multipliers are from [GSW25]; the criterion is from [Pul26b]. We found no earlier proof that schedules of this family are local minimizers for $N\ge26$ (arXiv, Zenodo, GitHub, the works listed by Semantic Scholar as citing [GSW25], web; searched 30 December 2026, log in the archive). This is not a claim of priority.

```{=latex}
\par\medskip\noindent\begin{minipage}{\linewidth}\centering
\includegraphics[width=\linewidth]{figure1.pdf}
\captionof{figure}{Left: the schedule $h_{100}$ of Theorem 1, on a logarithmic scale; dashed lines separate the blocks $c(1),c(2),c(8),c(25),c(64)$. Right: the correlations $P_{ij}/\sqrt{P_{ii}P_{jj}}$ of the gradients $g_0,\dots,g_{50}$ in the matrix built in Section \ref{sec-chains} for $N=50$. Its blocks repeat those of the schedule. Both panels are computed by the second program.}
\end{minipage}\par\medskip
```

# The schedules and the result {#sec-results}

We describe schedules by *inverse rates*. All schedules in this section have positive steps. The empty schedule $[\,]$ has inverse rate $1$. Put
$$
J(x,y)=\tfrac12\big(x+y+\sqrt{x^2+6xy+y^2}\big),\qquad G(B,A)=B+2A+\tfrac12\big(-B+\sqrt{B^2+8AB}\big).
$$

- *$s$-join* [GSW25, Definition 6]. If $a$, $b$ have inverse $s$-rates $A_a$, $A_b$, then $a\bowtie b=[a,1+z,b]$, where $z>0$ and $z^2+(A_a+A_b)z=A_aA_b$. Its inverse $s$-rate is $A=A_a+A_b+z=J(A_a,A_b)=A_aA_b/z$, that is, $1$ plus the sum of its steps.
- *$g$-join* [GSW25, Definition 5]. If $b$ has inverse $g$-rate $B_b$ and $a$ has inverse $s$-rate $A$, then $b\lhd a=[b,1+y,a]$, where $y>0$ and $2y^2+B_by=AB_b$. Its inverse $g$-rate is $B=B_b+2A+2y=G(B_b,A)$, that is, $1$ plus twice the sum of its steps.

*Basic $s$-schedules* are $[\,]$ and all $a\bowtie b$ with basic $s$-schedules $a,b$. *Basic $g$-schedules* are $[\,]$ and all $b\lhd a$ with a basic $g$-schedule $b$ and a basic $s$-schedule $a$. A basic $g$-schedule $h$ of length $N$ with inverse $g$-rate $B$ has $\Psi_N^{(d)}(h)=1/B$ for every $d\ge1$ [GSW25, Theorems 2 and 3 and Lemma 2]. The *best basic schedules* of length $N$ are the basic $g$-schedules with the largest $B$.

A basic $s$-schedule with $L-1$ steps is a binary tree with $L$ leaves. Let $c(1)=[\,]$ and $c(L)=c(\lfloor L/2\rfloor)\bowtie c(\lceil L/2\rceil)$, with the smaller part first. Let $A(L)$ be the inverse rate of $c(L)$ and, for $L\ge2$, $1+z_L$ the step of its last join. The schedule $[\,]\lhd c(L_1)\lhd\cdots\lhd c(L_m)$, joined from the left, has $L_1+\dots+L_m$ steps.

**Theorem 1.** For every $N\ge1$ there is a best basic schedule of the form $h_N=[\,]\lhd c(L_1)\lhd\cdots\lhd c(L_m)$. For every best basic schedule $h_N$ of this form there are $\kappa,\varepsilon>0$ such that for all $d\ge N+1$ and all $h'\in\mathbb{R}^N$ with $\|h'-h_N\|<\varepsilon$
$$
\Psi_N^{(d)}(h')\ \ge\ \big(1+\kappa\|h'-h_N\|\big)\,\Psi_N^{(d)}(h_N).
$$

In particular $h_N$ is a strict local minimizer of $\Psi_N^{(d)}$. The constants depend on $N$, and we give no values. Other best basic schedules exist for some $N$: the two parts of an $s$-join can be exchanged, and for some $L$ other splits tie. For them the statement is proved in [Pul26b] for $N\le25$ only. Table 2 gives examples of $h_N$, and Table 3 is a map of the proof.

| $N$ | $L_1,\dots,L_m$ | Worst case | $N$ | $L_1,\dots,L_m$ | Worst case |
|----:|:-------------------|:------------|----:|:------------------------------|:-------------|
| $1$ | $1$ | $0.250000$ | $50$ | $1, 4, 13, 32$ | $0.002880$ |
| $2$ | $2$ | $0.131892$ | $100$ | $1, 2, 8, 25, 64$ | $0.001200$ |
| $5$ | $1, 4$ | $0.048141$ | $500$ | $1, 4, 12, 32, 128, 323$ | $1.5631\cdot10^{-4}$ |
| $10$ | $1, 2, 7$ | $0.021245$ | $1000$ | $1, 2, 8, 24, 64, 256, 645$ | $6.4789\cdot10^{-5}$ |
| $25$ | $2, 7, 16$ | $0.006872$ | $8000$ | $2, 6, 16, 64, 189, 512, 2048, 5163$ | $4.6070\cdot10^{-6}$ |

Table: Examples. The blocks $L_1,\dots,L_m$ of $h_N$ and its worst case $1/B$, from the first program. For $N\le8000$ the numbers $L_j$ are unique (Proposition 15).

| Step | Statement | Used in |
|----------------|------------------------------------------|----------------------|
| Lemma 2, Proposition 3 | even splitting is best | Theorem 1, Section \ref{sec-chains} |
| Lemmas 4, 5 | growth of $A(L)$; formulas for chains of blocks | Sections \ref{sec-blocks}, \ref{sec-chains} |
| Proposition 6 | criterion for one schedule, from [Pul26b] | Proposition 11 |
| Lemmas 7 to 10 | matrices with stationary bound; independence for every basic schedule | Proposition 11 |
| Proposition 11 | an admissible matrix is enough | Theorem 1 |
| Lemma 12 | positivity of the joint matrix | Theorem 1 |
| Proposition 13, Corollary 14 | all inequalities inside $c(L)$ | Theorem 1, Proposition 16 |
| Propositions 15, 16 | shape of best chains; all inequalities along them | Theorem 1 |

Table: Map of the proof.

# Best schedules {#sec-best}

Let $s=1+\sqrt2$, $\theta=\sqrt2-1=1/s$ and $p=\log_2s$. So $\theta^2+2\theta=1$ and $(1-\theta)/(1+\theta^2)=\frac12$. The functions $J$ and $G$ are homogeneous of degree $1$ and strictly increasing in both arguments. Moreover
$$
J(x,y)=C\iff(1+x/C)(1+y/C)=2,\qquad s\sqrt{xy}\le J(x,y)\le\tfrac s2(x+y). \tag{1}
$$
The first part is a computation; it also shows $J(x,y)\ge t\iff(t+x)(t+y)\ge2t^2$. For the second, $x^2+6xy+y^2=(x+y)^2+4xy$ lies between $8xy$ and $2(x+y)^2$.

**Lemma 2.** Let $x,y,z,v>0$. (i) $J(x,J(y,z))-J(J(x,y),z)$ has the sign of $x-z$. (ii) If $x\ge z$ and $y\ge v$ then $J(J(x,v),J(y,z))\ge J(J(x,y),J(z,v))$.

*Proof.* (i) Scale so that $J(J(x,y),z)=1$. With $X=J(x,y)<1$ and $w=x/X\in(0,1)$, (1) gives $y=X\frac{1-w}{1+w}$ and $z=\frac{1-X}{1+X}$. Put $t=\frac{1-x}{1+x}$. By (1), $J(x,J(y,z))\ge1$ is $J(y,z)\ge t$, that is $(t+y)(t+z)\ge2t^2$, with the same equality case, and
$$
(t+y)(t+z)-2t^2=\frac{2Xw(1-X)(1-w)}{(1+w)(1+Xw)^2}\,(x-z).
$$
(ii) By continuity let $x>z$, $y>v$. Scale the right side to $1$. With $X=J(x,y)$, $Y=J(z,v)=\frac{1-X}{1+X}$, $x=Xw$, $z=Y\mu$ we have $y=X\frac{1-w}{1+w}$, $v=Y\frac{1-\mu}{1+\mu}$. Put $U=J(x,v)$; then $U<J(X,Y)=1$, since $x<X$ and $v<Y$. By (1) the claim is $J(y,z)\ge\frac{1-U}{1+U}$, that is $E(U)\ge0$ with $E(U)=(y+z)(1-U^2)+yz(1+U)^2-(1-U)^2$. From $U^2=(x+v)U+xv$ we get $E(U)=PU+Q$ with $P=2+2yz-(1+y+z-yz)(x+v)$ and some $Q$ free of $U$. As $J(x,y)\ge x+y$, we have $x+y+z+v\le X+Y\le J(X,Y)=1$, so $P\ge2-\big(\frac{1+x+y+z+v}2\big)^2\ge1$. The polynomial $q(T)=T^2-(x+v)T-xv$ has exactly one positive root, $U$, and is negative on $[0,U)$. So $PU+Q\ge0$, that is $-Q/P\le U$, follows from $P^2q(-Q/P)\le0$. And
$$
P^2q(-Q/P)=Q^2+(x+v)PQ-xvP^2=-\frac{4X(1-X)(x-z)(y-v)\,(\mu w+\mu+w-1)^2}{(1+X)(1+\mu)(1+w)}\le0.
$$
The two identities are checked symbolically by the stress file. $\square$

**Proposition 3** (Liu, Chen, Jiang and Wang [LCJW26, Theorem 3.1]). For every $L$, $c(L)$ has the largest inverse rate among all basic $s$-schedules with $L-1$ steps.

*Proof.* Let $D(L)$ be the largest inverse rate. By monotonicity of $J$ the parts of a best tree are best, and $D$ is strictly increasing (replace a leaf by a pair). Induction on $L$; $L\le3$ is clear. Among the best trees with $L$ leaves take one whose parts have $i\le j$ leaves with $j-i$ smallest, and suppose $j-i\ge2$. By induction we may take $c(i)$ and $c(j)$ as parts. If $i=1$, the part $c(j)$ has a part with $j_1\ge2$ leaves, and Lemma 2(i) with $x=D(j_1)>z=D(1)$ gives a better tree. So $i\ge2$. Let $j_1\ge j_2$ and $i_1\ge i_2$ be the leaf numbers of the parts of $c(j)$ and $c(i)$. Then $j_2\ge\frac{j-1}2\ge\frac{i+1}2\ge i_1$. Lemma 2(ii) with $(x,y,z,v)=(D(j_1),D(j_2),D(i_1),D(i_2))$ shows that the tree with parts of $j_1+i_2$ and $j_2+i_1$ leaves is at least as good. These numbers differ by at most $1$, a contradiction. So a best tree with an even split exists, and by induction $c(L)$ is best. $\square$

**Lemma 4.** (i) $\Delta(L)=A(L+1)/A(L)-1$ satisfies $\Delta(2l),\Delta(2l+1)\le\frac12\Delta(l)$. (ii) $0.9928\,L^p\le A(L)\le L^p$ for all $L\ge1$.

*Proof.* (i) Let $\rho=1+\Delta(l)$. By (1), $A(2l+1)/A(2l)=J(1,\rho)/s\le\frac{1+\rho}2$, and $A(2l+2)/A(2l+1)=s\rho/J(1,\rho)\le\sqrt\rho$.
(ii) $A(2l)=sA(l)$, and $L^p$ is multiplied by $s$ in the same way. Let $L$ be odd, $t=1/L$; the parts have $L(1\mp t)/2$ leaves. *Lower bound.* Let $\varphi(L)=A(L)/L^p$. By (1), $\varphi(L)\ge(1-t^2)^{p/2}\min\varphi\ge(1-L^{-2})\min\varphi$, the minimum over the two parts. For $L<2048$ the first program finds $\varphi>0.99281$. For $L\in[2^{11+i},2^{12+i})$, $i\ge0$, the parts lie in the octave before, or one of them is a power of $2$, where $\varphi=1$. So each octave loses at most the factor $1-4^{-11-i}$, and all of them together less than $4\cdot10^{-7}$. *Upper bound.* By (1) it is enough that $\phi(t)+\phi(-t)\le2\phi(0)=\ln2$ for $\phi(t)=\ln\big(1+(\frac{1+t}2)^p\big)$. The function $\phi$ is concave where $(\frac{1+t}2)^p\ge p-1$, that is where $\frac{1+t}2\ge0.3587\ldots$, and this covers $|t|\le\frac15$. The case $L=3$ is computed. $\square$

**Lemma 5.** (i) Let $h=b\lhd a$ with step $1+y$ and $u=y/A$. Then $B=B_b/u^2$, $B_b/A=2u^2/(1-u)$, $B/A=2/(1-u)$ and $yB=AB-2A^2$. (ii) If $x\le y$ then $G(G(B,x),y)\ge G(G(B,y),x)$, strictly for $x<y$. So the blocks of a best basic schedule $[\,]\lhd c(L_1)\lhd\cdots\lhd c(L_m)$ satisfy $L_1\le\dots\le L_m$.

*Proof.* (i) From $2y^2+B_by=AB_b$ we get $B=B_b+2A+2y=(B_b+2y)^2/B_b$. With $q=1+2y/B_b$ this is $B=q^2B_b$, and $A=\frac12q(q-1)B_b$, so $u=1/q$. (ii) Let $B=2$. Then $G(2,x)=2q(x)^2$ with $q(x)\ge1$, $q(x)^2-q(x)=x$, and $G(G(2,x),y)=2Q^2$ with $Q^2-q(x)Q=y$. Let $Q'$ belong to the other order, $Q'^2-q(y)Q'=x$. We need $Q'^2-q(x)Q'\le y$, that is $(q(y)-q(x))Q'\le y-x=(q(y)-q(x))(q(x)+q(y)-1)$. So let $T=q(x)+q(y)-1$; $Q'\le T$ holds because $T^2-q(y)T-x=(q(x)-1)(q(y)-1)>0$. $\square$

# Reduction to an admissible matrix {#sec-criterion}

**Notation.** Let $a$ be a schedule with $n$ steps and points $0,\dots,n$. Let $P$ be a real symmetric matrix with rows and columns $0,\dots,n$. It defines a symmetric bilinear form $\langle\cdot,\cdot\rangle$, $|\cdot|^2$ on formal combinations of symbols $g_0,\dots,g_n$ with $\langle g_i,g_j\rangle=P_{ij}$; $P$ need not be positive semidefinite. Put $x_n=g_n$, $x_i=x_{i+1}+a_ig_i$, $w_i=x_i-g_i$; so $w_n=0$. The coefficient sum of $x_i$ is $1+\sum_{j\ge i}a_j$, and we write $\omega_i=\sum_{j\ge i}a_j$ for that of $w_i$. Put
$$
t_{ij}=\langle g_i-g_j,w_i\rangle,\qquad m_i=\langle g_i,w_i\rangle .
$$
For a basic schedule every point $e$ except the last one is the last point of the first part in exactly one join. Let $R(e)$ be the set of the other points of the two parts of this join.

*Forms.* For $z=(P,f)$, $f\in\mathbb{R}^{N+1}$, let $s_{ij}=f_i-f_j-\langle g_j,x_i-x_j\rangle-\frac12|g_i-g_j|^2$ for $i\ne j$ and $s_{i\star}=f_i-\frac12|g_i|^2$. These are the interpolation inequalities of [THG17] for a function with minimal value $0$. If $f_i=m_i+\frac12|g_i|^2$ for all $i$, then
$$
s_{ij}=t_{ij},\qquad s_{i\star}=m_i. \tag{2}
$$

*Multipliers* [Pul26b, Lemma 3], after [GSW25, Appendix A]. Weights $\Lambda_{ij}\ge0$ are defined along the joins, starting from none. Let $e$ be the last point of the first part and $n$ the last point of the second.

- For $a\bowtie b$ let $\sigma=\frac{A_a+z}{A_b-z}$. Take $\Lambda^a+(1+2\sigma)\Lambda^b$ and add $\sigma b_i$ on $(e,i)$ and on $(n,i)$ for each point $i\ne n$ of $b$, where $b_i$ is the step taken there, $\sigma$ on $(e,n)$ and $\sigma z$ on $(n,e)$.
- For $b\lhd a$ take $\frac{B_b}B\Lambda^b+A^{-2}\Lambda^a$ and add $\frac12A^{-2}a_i$ on $(e,i)$ and on $(n,i)$ for each point $i\ne n$ of $a$, $\frac12A^{-2}$ on $(e,n)$ and $\frac12A^{-2}y$ on $(n,e)$.

(The last weight is $\frac1{2A}-\frac1B$ in [Pul26b], the same by Lemma 5(i).) As $A_a(A_b-z)=z(A_b+z)$, one finds $1+2\sigma=(A_a/z)^2$. Let $J$ be the set of pairs with $\Lambda_{ij}>0$. Every weight on a pair with first index $e$ has its second index in $R(e)$. A weight $(n,\cdot)$ of a join points into the joined schedule, and $n$ either is the last point of all or is the first index $e$ of a later join, whose set $R(n)$ contains the joined schedule. So
$$
(i,j)\in J\ \Rightarrow\ j\in R(i)\ \text{or}\ i=N . \tag{3}
$$
For a basic $g$-schedule $h$ with $N\ge1$ steps, [Pul26b, Lemma 3] says that, for all $z=(P,f)$,
$$
\tfrac1Bf_0-\tfrac12|g_N|^2=\sum_{(i,j)\in J}\Lambda_{ij}s_{ij}+\tfrac1Bs_{N\star}. \tag{4}
$$
Put $S_k=\sum_{i\le k<j}\Lambda_{ij}g_j-\sum_{j\le k<i}\Lambda_{ij}g_j$ and $D_k=\langle g_k,S_k\rangle$ for $k<N$. Since $\partial s_{ij}/\partial h_k$ is $-\langle g_j,g_k\rangle$ for $i\le k<j$, $+\langle g_j,g_k\rangle$ for $j\le k<i$ and $0$ otherwise, the derivative of the right side of (4) in $h_k$, times $B$, is $u_k=-BD_k$.

**Proposition 6** [Pul26b, Proposition 4 and Corollary 5]. Let $h$ be a basic $g$-schedule with $N\ge1$ steps. Suppose there is $z_0=(P_0,f)$ with $P_0$ positive definite, $f_0>0$, $s_{ij}=0$ for $(i,j)\in J$, $s_{N\star}=0$, all other $s_{ij}>0$ and $s_{i\star}>0$, and $u_k=0$ for all $k<N$. Suppose also that the linear forms $s_{ij}$ $((i,j)\in J)$, $s_{N\star}$, $f_0$ and $u_0,\dots,u_{N-1}$ on the space of all $(P,f)$ are linearly independent. Then there are $\kappa,\varepsilon>0$ with $\Psi_N^{(d)}(h')\ge(1+\kappa\|h'-h\|)\Psi_N^{(d)}(h)$ for all $d\ge N+1$ and $\|h'-h\|<\varepsilon$.

The idea is this. By independence one can move $z_0$ so that the equalities persist at $h'$ and $u$ becomes a small multiple of $h'-h$. Then (4) shows that the value $\frac12|g_N|^2/f_0$ grows at first order, and the vectors of a factorization of the matrix are interpolated by a function, by [THG17, Theorem 4].

For an $s$-schedule $a$ with $n$ steps define $S_k$ by the same formula from its weights and put $C_k=\langle g_k,S_k+x_{k+1}\rangle$, $k<n$.

**Lemma 7.** (i) Let $a\bowtie b$ be an $s$-join with first part $a$ and last point $e$ of $a$. Then $w_e=x_{e+1}+zg_e$, and
$$
\begin{gathered}
C_k=C_k^a+\langle g_k,w_e\rangle\ (k<e),\qquad C_k=(1+2\sigma)C_k^b-\sigma\langle g_k,w_e\rangle\ (k>e),\\
C_e=(1+\sigma)\langle g_e,w_e\rangle-(1+2\sigma)z|g_e|^2 .
\end{gathered}
$$
(ii) Let $h=b\lhd a$ be a $g$-join with last point $e$ of $b$. Then $w_e=x_{e+1}+yg_e$, and
$$
D_k=\tfrac{B_b}BD_k^b\ (k<e),\quad D_e=\tfrac1{2A^2}\langle g_e,w_e\rangle-\tfrac y{A^2}|g_e|^2,\quad D_k=\tfrac1{A^2}C_k^a-\tfrac1{2A^2}\langle g_k,w_e\rangle\ (k>e).
$$

*Proof.* (i) $x_e=x_{e+1}+(1+z)g_e$. For $k<e$ only weights inside $a$ have $k$ between their indices, and $x_{k+1}$ is the point of $a$ alone, plus $w_e$. For $k=e$ we get $S_e=\sigma\big(\sum_{i>e}b_ig_i+g_n\big)-\sigma zg_e=\sigma(x_{e+1}-zg_e)$, so $S_e+x_{e+1}=(1+\sigma)w_e-(1+2\sigma)zg_e$. For $k>e$ the new weights contribute $\sigma\big(\sum_{i>k}b_ig_i+g_n\big)-\sigma\sum_{e<i\le k}b_ig_i-\sigma zg_e=\sigma(2x_{k+1}-x_{e+1}-zg_e)=2\sigma x_{k+1}-\sigma w_e$, so $S_k+x_{k+1}=(1+2\sigma)(S_k^b+x_{k+1})-\sigma w_e$. (ii) In the same way $S_e=\frac1{2A^2}(x_{e+1}-yg_e)$ and $S_k=\frac1{A^2}S_k^a+\frac1{2A^2}(2x_{k+1}-x_{e+1}-yg_e)$ for $k>e$. $\square$

**Lemma 8.** Let all entries of $P$ be $1$. Then all $t_{ij}=0$, $C_k=A$ for all $k$ for a basic $s$-schedule with inverse rate $A$, and $D_k=1/B$ for all $k$ for a basic $g$-schedule with inverse rate $B$.

*Proof.* Now $\langle g_k,v\rangle$ is the coefficient sum of $v$; for $w_e$ it is $A_b+z$ in (i) and $A+y$ in (ii). Induction. (i) From $\sigma(A_b-z)=A_a+z$ the three values are $A_a+A_b+z$, $(1+\sigma)(A_b+z)-(1+2\sigma)z=A_b+\sigma(A_b-z)$ and $(1+2\sigma)A_b-\sigma(A_b+z)=A_b+\sigma(A_b-z)$, all equal to $A$. (ii) The first value is $\frac{B_b}B\cdot\frac1{B_b}$, the other two are equal to $\frac{A-y}{2A^2}$, and this is $\frac1B$ by Lemma 5(i). $\square$

**Definition.** Let $c\in\mathbb{R}$. A symmetric matrix $P$ is *$c$-balanced* for a basic $s$-schedule with $n$ steps if $|g_n|^2=1$, $|x_0|^2=A^2$, $t_{ej}=0$ for all $e<n$ and $j\in R(e)$, and $C_k=-cA^2$ for all $k<n$. It is $c$-balanced for a basic $g$-schedule with $N$ steps if $|g_N|^2=1$, $t_{ej}=0$ for all $e<N$ and $j\in R(e)$, and $D_k=-c/2$ for all $k<N$.

These conditions are linear in $P$. By Lemma 8 the matrix $H$ with all entries $1$ is $c$-balanced with $c=-1/A$ and $c=-2/B$, respectively.

**Lemma 9.** (i) For $a\bowtie b$ with step $1+z$ let $P^a$, $P^b$ be $\frac1z$-balanced for $a$, $b$. If $w_e$ is orthogonal to all $g_j$ in $P$, and $P$ restricts to $(A_b/z)^2P^a$ on $a$ and to $P^b$ on $b$, then $P$ is $\frac1z$-balanced. (ii) For $b\lhd a$ with step $1+y$ let $P^b$ be $\frac2y$-balanced and $P^a$ $\frac1y$-balanced. If $w_e$ is orthogonal to all $g_j$ in $P$, and $P$ restricts to $(A/y)^2P^b$ on $b$ and to $P^a$ on $a$, then $P$ is $\frac2y$-balanced. (iii) Every basic schedule has a $c$-balanced matrix for every $c\in\mathbb{R}$.

*Proof.* In all products $w_e$ can be dropped, so $x_i$, $w_i$ for $i\le e$ act as in the first part alone. Hence $t_{ij}$ with $i,j$ in one part are those of the part, up to the factor, and $t_{ej}=0$ for $j\in R(e)$ in the new join. Use Lemma 7 with $w_e$ dropped. (i) $|x_0|^2=(A_b/z)^2A_a^2=A^2$. For $k<e$, $C_k=-(A_b/z)^2A_a^2/z=-A^2/z$. Next $C_e=-(A_a/z)^2z(A_b/z)^2=-A^2/z$, and for $k>e$, $C_k=-(A_a/z)^2A_b^2/z=-A^2/z$. (ii) By Lemma 5(i), $B_b/B=y^2/A^2$. So $D_k=-\frac{y^2}{A^2}\cdot\frac1y\cdot\frac{A^2}{y^2}=-\frac1y$ for $k<e$, $D_e=-\frac y{A^2}\cdot\frac{A^2}{y^2}=-\frac1y$, and $D_k=-\frac1{A^2}\cdot\frac{A^2}y=-\frac1y$ for $k>e$.
(iii) For $[\,]$ take $P=(1)$. A matrix as in (i) or (ii) exists: such a matrix is given by (5) below. Mixtures $\lambda H+(1-\lambda)P$ are $c$-balanced with
$$
c=\tfrac{1-\lambda}z-\tfrac\lambda A,\ \ \lambda=\frac{1/z-c}{1/z+1/A}\quad(s\text{-join});\qquad c=\tfrac{2(1-\lambda)}y-\tfrac{2\lambda}B,\ \ \lambda=\frac{2/y-c}{2/y+2/B}\quad(g\text{-join}),
$$
and $\lambda\in\mathbb{R}$ is arbitrary. $\square$

*The joint matrix.* Let $\nu$ be $z$ or $y$, let $A'$ be the inverse rate of the second part, and $\varphi=A'/\nu$. For $i$ in the first part let $\gamma_i=\langle g_i,g_e\rangle$ in $P^a$ (or $P^b$ in (ii)), for $j$ in the second let $\xi_j=\langle g_j,x_0\rangle/A'$ in its own matrix, with its own first point $x_0$. For $\chi\in\mathbb{R}$ put
$$
\langle g_i,g_j\rangle=-\varphi\,\big[\gamma_i\xi_j+\chi(1-\gamma_i)(1-\xi_j)\big]\qquad(i\text{ in the first part},\ j\text{ in the second}). \tag{5}
$$
Then $w_e=x_{e+1}+\nu g_e$ is orthogonal to all $g_j$. For $j$ in the second part this is $\varphi\cdot(-\xi_j)\nu+A'\xi_j=0$, as $\gamma_e=1$. For $i$ in the first part, $\langle g_i,x_{e+1}\rangle=-\varphi\gamma_iA'$, because $\xi$ and $1-\xi$ have products $A'$ and $0$ with the coefficients of $x_{e+1}$, and $\nu\langle g_i,g_e\rangle=\nu\varphi^2\gamma_i=\varphi A'\gamma_i$.

**Lemma 10.** (i) For every basic $s$-schedule the forms $t_{ej}$ ($e<n$, $j\in R(e)$), $C_k$ ($k<n$) and $|x_0|^2$ on symmetric matrices are linearly independent. (ii) For every basic $g$-schedule the forms $t_{ej}$ ($e<N$, $j\in R(e)$), $D_k$ ($k<N$) and $F_0=\langle g_0,w_0\rangle+\frac12|g_0|^2$ are linearly independent. (iii) For every basic $g$-schedule the forms $s_{ej}$ ($e<N$, $j\in R(e)$), $s_{Nj}$ ($j<N$), $s_{N\star}$, $f_0$ and $u_k$ ($k<N$) on the space of all $(P,f)$ are linearly independent.

*Proof.* (i) Induction; for $[\,]$ the only form is $|g_0|^2$. For $a\bowtie b$ let
$$
\Phi=\sum c_{ij}t_{ij}+\sum_kv_kC_k+\kappa|x_0|^2=0 .
$$
Restrict $\Phi$ to the matrices with $w_e$ orthogonal to everything. Their restrictions to the parts are exactly the pairs $(P_1,P_2)$ of symmetric matrices with $|x_{e+1}|^2=z^2|g_e|^2$: for such a pair the off-diagonal block has to satisfy one linear system in its rows and one in its columns, and these are compatible. By Lemma 7, $\Phi$ becomes $\Phi_1(P_1)+\Phi_2(P_2)$, where $\Phi_2$ is a combination of forms $t_{ij}$, $C_k$ of $b$. Taking $P_1=0$ we see that $\Phi_2=0$ whenever $|x_{e+1}|^2=0$. So $\Phi_2$ is a multiple of $|x_{e+1}|^2$, the form $|x_0|^2$ of $b$, and by induction all coefficients of $\Phi_2$ are $0$ and $\Phi_2=0$. Hence $\Phi_1=0$ for all $P_1$, that is, in terms of $a$,
$$
\sum c_{ij}t^a_{ij}+\sum_{k<e}v_kC^a_k+\kappa|x_0|^2-v_e(1+2\sigma)z|g_e|^2=0 .
$$
Evaluate this at a $c$-balanced matrix of $a$: $-cA_a^2\sum_{k<e}v_k+\kappa A_a^2-v_eA_a^2/z=0$ for all $c\in\mathbb{R}$. So $\sum_{k<e}v_k=0$ and $v_e=\kappa z$. Evaluate $\Phi$ at $H$: by Lemma 8, $0=Av_e+\kappa A^2=\kappa A(z+A)$. So $\kappa=v_e=0$, and by induction for $a$ all other $c_{ij}$ and $v_k$ with $i,j,k$ in $a$ vanish. What is left is $\langle\sum_jc_{ej}(g_e-g_j),w_e\rangle=0$ for all $P$. A symmetric product of two vectors is zero only if one of them is; $w_e\ne0$ and the $g_e-g_j$ are independent, so $c_{ej}=0$.
(ii) The same argument for $b\lhd a$; for $[\,]$ the only form is $\frac12|g_0|^2$. On the restricted matrices $F_0$ is that of $b$. The part of $a$ vanishes by (i). In terms of $b$ there remains
$$
\sum c_{ij}t^b_{ij}+\tfrac{B_b}B\sum_{k<e}v_kD^b_k+\kappa F_0-v_e\tfrac y{A^2}|g_e|^2=0 .
$$
A $c$-balanced matrix of $b$ has $F_0=\frac12B_b$, by (4) and (2) with $f_i=m_i+\frac12|g_i|^2$, since $t_{ij}=0$ on $J$ by (3) (note $w_N=0$); for $b=[\,]$ this is clear. So for all $c$: $-\frac{cB_b}{2B}\sum_{k<e}v_k+\frac12\kappa B_b-v_e\frac y{A^2}=0$. Hence $\sum_{k<e}v_k=0$, and $\kappa$ and $v_e$ have the same sign or are both $0$. At $H$, $0=\frac{v_e}B+\frac12\kappa B$. So $\kappa=v_e=0$, and we finish as in (i).
(iii) Put $\rho_j=\langle g_j,w_j\rangle-f_j+\frac12|g_j|^2$. Then $s_{ij}=t_{ij}-\rho_i+\rho_j$, $s_{Nj}=\rho_j-\rho_N$, $s_{N\star}=-\rho_N$, $f_0=F_0-\rho_0$. As the $f_j$ are free, $(P,\rho)$ are coordinates. In a linear relation the part in $P$ is a relation as in (ii), so the coefficients of $s_{ej}$, $f_0$, $u_k$ vanish; then those of $s_{Nj}$ and $s_{N\star}$ vanish too. $\square$

**Definition.** A positive definite matrix $P$ is *admissible* for a basic $g$-schedule $h$ with $N\ge1$ steps if it is $0$-balanced and $m_i>0$ and $t_{ij}>0$ for all $i<N$, $j\ne i$, $j\notin R(i)$.

**Proposition 11.** If $h$ has an admissible matrix, the conclusion of Proposition 6 holds for $h$.

*Proof.* Let $f_i=m_i+\frac12|g_i|^2$. By (2), $s_{ij}=t_{ij}$, $s_{i\star}=m_i$. So $s_{Nj}=s_{N\star}=0$, $s_{ej}=0$ for $j\in R(e)$, all other $s_{ij}$ and $s_{i\star}$ are positive, $u=0$ and $f_0>0$. By (3) all $s_{ij}$ with $(i,j)\in J$ vanish. By Lemma 10(iii) there is a direction $(P',f')$ on which $s_{ij}$ for $(i,j)\in J$, $s_{N\star}$, $f_0$ and all $u_k$ vanish, while $s_{ej}$ ($j\in R(e)$) and $s_{Nj}$ outside $J$ are $1$. A small step along it gives $z_0$ as in Proposition 6. The independence asked for there is part of Lemma 10(iii). $\square$

So we need, for $h_N$, a positive definite $0$-balanced matrix with the right signs. We build it by (5) and mixing with $H$: with $\chi=\frac12$ at all $s$-joins and $\chi=0$ at all $g$-joins.

**Lemma 12** (positivity). Let $P^1=\lambda_1H+(1-\lambda_1)T_1$ and $P^2=\lambda_2H+(1-\lambda_2)T_2$ be the matrices of the two parts of a join, with $0<\lambda_i<1$, $T_i$ positive semidefinite and balanced, $P^i$ positive definite, or one part or both a single point with matrix $(1)$. Let $\chi\ge0$ and, if no part is a single point, $\chi^2<\frac{\lambda_1\lambda_2}{(1-\lambda_1)(1-\lambda_2)}$. Then the joint matrix $T$ with (5) is positive semidefinite with kernel spanned by $w_e$, and $\lambda H+(1-\lambda)T$ is positive definite for $0<\lambda<1$.

*Proof.* Let $\gamma=P^1e_e$ and $\xi=P^2x_0/A'$ be the vectors of the $\gamma_i$ and $\xi_j$, $U=P^1-\gamma\gamma^\top$, $V=P^2-\xi\xi^\top$. As $|g_e|=1$ and $|x_0/A'|=1$, $U$ and $V$ are positive semidefinite of corank $1$. Let $\gamma_T$ be the vector for $T_1$. Then $1-\gamma=(1-\lambda_1)(1-\gamma_T)$, and
$$
U=(1-\lambda_1)(T_1-\gamma_T\gamma_T^\top)+\lambda_1(1-\lambda_1)(1-\gamma_T)(1-\gamma_T)^\top\succeq\tfrac{\lambda_1}{1-\lambda_1}(1-\gamma)(1-\gamma)^\top ,
$$
and in the same way $V\succeq\frac{\lambda_2}{1-\lambda_2}(1-\xi)(1-\xi)^\top$. The joint matrix is the rank-one matrix of the vector $(\varphi\gamma,-\xi)$ plus the block matrix with diagonal blocks $\varphi^2U$, $V$ and off-diagonal block $-\varphi\chi(1-\gamma)(1-\xi)^\top$. By the two bounds and the condition on $\chi$, the second matrix is at least a positive multiple of its diagonal part. (If a part is a single point, $1-\gamma$ or $1-\xi$ is $0$.) So $T$ is positive semidefinite, and its rank is at least $\operatorname{rank}U+\operatorname{rank}V+1$, one less than its size, since $U$ kills the $e$-th unit vector and $V$ the coefficients of $x_0$, and $(\varphi\gamma,-\xi)$ does not vanish on their span. The vector $w_e\ne0$ is in the kernel. Its coefficient sum $A'+\nu$ is not $0$, so $H$ is positive on it. $\square$

*Signs.* For a part with its own matrix let $\alpha_i=\langle w_i,g_e\rangle$ (first part, $e$ its last point) and $\tau_i=\langle w_i,x_0\rangle/A'$ (second part). For $H$ all of $m_i,\alpha_i,\tau_i$ equal $\omega_i$, and $\gamma=\xi=1$. In the joint matrix, for $i\neq e$ in the first part and $j$ in the second,
$$
t_{ij}=\varphi^2m_i+\varphi\big[\alpha_i\xi_j+\chi(\omega_i-\alpha_i)(1-\xi_j)\big], \tag{6}
$$
and for $i$ in the second part, not its last point, and $j$ in the first,
$$
t_{ij}=m_i+\varphi\big[\gamma_j\tau_i+\chi(1-\gamma_j)(\omega_i-\tau_i)\big]. \tag{7}
$$
Pairs inside a part keep their sign. The rows $e$ are $0$; for $j\notin R(e)$ the pair $(e,j)$ appears in (6) or (7) at a later join. Mixing with $H$ multiplies $t_{ij}$ by $1-\lambda$. So every pair $i<N$, $j\notin R(i)$, $j\neq i$ appears in (6) or (7) at exactly one join, and it is enough that these expressions are positive.

# The blocks {#sec-blocks}

Let $T_1=(1)$. For $L\ge2$ let $l=\lfloor L/2\rfloor$, $r=\lceil L/2\rceil$, and let $T_L$ be the joint matrix (5) for $c(L)=c(l)\bowtie c(r)$ with $\chi=\frac12$, built from the $1/z_L$-balanced matrices $M_l(z_L)$ and $M_r(z_L)$, where $M_1(y)=(1)$ and
$$
M_L(y)=\lambda H+(1-\lambda)T_L,\qquad \lambda=\lambda_L(y)=\frac{1/z_L-1/y}{1/z_L+1/A(L)}\qquad(L\ge2) \tag{8}
$$
is the $1/y$-balanced matrix from Lemma 9. Here $z_L=A(l)A(r)/A(L)$ and $\varphi=A(r)/z_L=A(L)/A(l)$. For a matrix of $c(L)$ we use the values $\xi$ (as second part) and $\gamma$ (as first part) of all points, and $\omega,m,\alpha,\tau$ of the points except the last. Let $\epsilon=3\xi_n-1$ for the last point $n$, and $\epsilon_l$, $\epsilon_r$ this number for the two parts. Table 4 gives the values in $T_L$ from those of $M_l(z_L)$ and $M_r(z_L)$.

| | points $i<e$ of $c(l)$ | join point $e$ | points of $c(r)$ |
|---|-----------------|-----------------|--------------------|
| $\xi$ | $\varphi\xi$ | $\varphi\xi_e$ | $-\frac16\big(2+\epsilon_l(3\xi-1)\big)$ |
| $\gamma$ | $-\frac\varphi6\big(2+\epsilon_r(3\gamma-1)\big)$ | the same with $\gamma=1$ | $\gamma$ |
| $\omega$ | $\omega+A(L)-A(l)$ | $A(L)-A(l)$ | $\omega$ |
| $m$ | $\varphi^2m$ | $0$ | $m$ |
| $\alpha$ | $-\frac\varphi6\big(2\omega+\epsilon_r(3\alpha-\omega)\big)$ | $0$ | $\alpha$ |
| $\tau$ | $\varphi\tau$ | $0$ | $-\frac16\big(2\omega+\epsilon_l(3\tau-\omega)\big)$ |

Table: Recursion for the matrix $T_L$. The entries on the right are values of the parts.

*Derivation.* As $w_e$ is orthogonal to everything, $x_0$ is that of $c(l)$. For $j$ in $c(l)$, $\langle g_j,x_0\rangle/A(L)=\varphi^2A(l)\xi_j/A(L)=\varphi\xi_j$. For $j$ in $c(r)$, (5) summed over the coefficients of $x_0$ gives $-\varphi A(l)\big[\xi_e\xi_j+\frac12(1-\xi_e)(1-\xi_j)\big]/A(L)$, and the bracket is $\frac16(2+\epsilon_l(3\xi_j-1))$. The other lines are the same computation, and $\omega_e=A(L)-A(l)$ is the coefficient sum $A(r)+z_L$ of $w_e$. As $\omega_i\le A(l)-1$ in $c(l)$,
$$
\varphi\,\omega_i\le\omega_i+A(L)-A(l)\qquad(i<e). \tag{9}
$$

**Proposition 13.** (a) For every $L\ge2$, in the construction of $T_L$: the weights in (8) of the parts with at least two leaves are in $(0,1)$; if both parts have at least two leaves, their weights satisfy $\frac14<\frac{\lambda\lambda'}{(1-\lambda)(1-\lambda')}$; and (6), (7) are positive. (b) Let $k\ge5$, $\eta=2^{-k}$, $2^k\le L\le2^{k+1}$ and $K\in\{2L-1,2L,2L+1\}$. In $M_L(z_K)$, with weight $\lambda$,
$$
\begin{gathered}
|\lambda-\tfrac12|\le0.28\,\eta,\quad|\epsilon|\le1.2\,\eta,\quad0<\xi\le8.9\cdot2^{k-5},\quad0.03\le\gamma\le1.04,\\
0<\alpha,\tau\le\omega,\quad3\alpha-\omega,\ 3\tau-\omega\ge-2.4\,\eta\,\omega,\quad m\ge0.49\,\omega .
\end{gathered} \tag{10}
$$

Here the bounds on $\gamma$, $\alpha$, $\tau$, $m$ are for all points except the last one, where $\gamma=1$ and the others are $0$. The numbers $K$ are those for which $c(L)$ is a part of $c(K)$.

*Proof.* For $L\le64$ the first program checks (a), and it checks (b) for $k=5$ (part `tree`). Let $k\ge6$, so $\eta\le\frac1{64}$, and let (b) hold for $k-1$. We show (b) for $k$, and (a) for these $L$. The parts have $l,r\in[2^{k-1},2^k]$ leaves, $L\in\{2l-1,2l,2l+1\}$ and the same for $r$, so (10) holds for them with $2\eta$ in place of $\eta$.

*Weight.* By Lemma 4(i), $\Delta(q)\le1.4\cdot2^{-k}$ for $k\ge5$ and $2^k-1\le q\le2^{k+1}$: for $k=5$ this is computed, and if $q$ is in the range for $k+1$, then $\lfloor q/2\rfloor$ is in the range for $k$. Let $\nu=z_K=A(L)A(K-L)/A(K)$. By (1) with $x=A(L)$ and $y=A(K-L)$, $\nu/x=y/J(x,y)$ lies between $\frac{2\theta y}{x+y}$ and $\theta\sqrt{y/x}$, so $\theta(1-0.7\eta)\le\nu/A(L)\le\theta(1+0.7\eta)$. In the same way $\delta=z_L/A(L)=A(l)A(r)/A(L)^2$ satisfies $\theta^2(1-\kappa)\le\delta\le\theta^2$ with $\kappa=\frac14\Delta(l)^2\le1.96\,\eta^2$. Now $\lambda=(1-\delta A(L)/\nu)/(1+\delta)$, which is $\frac12$ for $\delta=\theta^2$, $\nu=\theta A(L)$. Therefore
$$
\lambda-\tfrac12\le\frac{\theta(0.7\eta+\kappa)+\frac12\theta^2\kappa}{1+\theta^2-\theta^2\kappa}\le0.28\,\eta,\qquad\tfrac12-\lambda\le\frac{0.7\,\theta\,\eta}{(1-0.7\eta)(1+\theta^2)}\le0.28\,\eta .
$$
In particular $0.4956\le\lambda\le0.5044$.

*Mixing.* Primes denote values in $M_L(z_K)$. By Table 4, for points of $c(r)$
$$
3\xi'-1=4(\lambda-\tfrac12)-\tfrac{1-\lambda}2\epsilon_l(3\xi-1),\qquad3\tau'-\omega=4(\lambda-\tfrac12)\omega-\tfrac{1-\lambda}2\epsilon_l(3\tau-\omega), \tag{11}
$$
and $\epsilon'=4(\lambda-\frac12)-\frac{1-\lambda}2\epsilon_l\epsilon_r$. So $|\epsilon'|\le1.12\eta+\frac12\cdot0.5044\cdot(2.4\eta)^2\le1.2\eta$.

*$\tau$.* Points of $c(r)$: $|3\tau-\omega|\le2\omega$, so $3\tau'-\omega\ge-(1.12+\frac12\cdot0.5044\cdot2.4\cdot2)\eta\omega\ge-2.4\eta\omega$; so $\tau'>0$; and $\tau'\le\lambda\omega$, as $2\omega+\epsilon_l(3\tau-\omega)\ge0$. Points $i<e$: $\lambda\omega'\le\tau'\le\lambda\omega'+(1-\lambda)\varphi\omega\le\omega'$ by (9), and $3\lambda>1$. Join point: $\tau'=\alpha'=m'=\lambda\omega'$.

*$\alpha$.* Points $i<e$: by (9), $3\alpha'-\omega'\ge(3\lambda-1)\omega'-\frac{1-\lambda}2(2+2|\epsilon_r|)\omega'=\big[4(\lambda-\frac12)-(1-\lambda)|\epsilon_r|\big]\omega'\ge-2.4\eta\omega'$, so $\alpha'>0$; and $\alpha'\le\lambda\omega'$. Points of $c(r)$: $\alpha'=\lambda\omega+(1-\lambda)\alpha\in(0,\omega]$, and $3\alpha'-\omega=2\lambda\omega+(1-\lambda)(3\alpha-\omega)>0$.

*$m$.* $m'\ge\lambda\omega'$ everywhere.

*$\xi$.* By (1), $\varphi=J(1,A(r)/A(l))\le s(1+\frac12\Delta(l))\le s(1+1.4\eta)\le2.4671$, and $\varphi\ge s$. Points of $c(l)$: $0<\xi'\le0.5044+0.5044\cdot2.4671\,\xi$ and $\xi\le8.9\cdot2^{k-6}$, so $\xi'\le8.9\cdot2^{k-5}$. Points of $c(r)$: $3|\epsilon_l|\xi\le3\cdot2.4\eta\cdot8.9\cdot2^{k-6}\le1.0013$, so $3\xi'\ge1-1.12\eta-\frac12\cdot0.5044\cdot(1.0013+2.4\eta)>0$, and $3\xi'<3$.

*$\gamma$.* Points of $c(l)$, $e$ included: $|3\gamma-1|\le2.12$, so the bracket $2+\epsilon_r(3\gamma-1)$ is in $(0,2.0795]$ and $\lambda\ge\gamma'\ge0.4956-0.5044\cdot\frac{2.4671}6\cdot2.0795>0.03$. Points of $c(r)$: $\gamma'=\lambda+(1-\lambda)\gamma\in[0.03,1.04]$.

*(6).* Twice (6), divided by $\varphi$, is $2\varphi m_i+(\omega_i-\alpha_i)+(3\alpha_i-\omega_i)\xi_j\ge\big[2s\cdot0.49-2.4\cdot2\eta\cdot8.9\cdot2^{k-6}\big]\omega_i>0$, since the first term is $>2.36$ and the second $<0.67$. *(7).* Twice (7), divided by $\varphi$, is $2m_i/\varphi+(\omega_i-\tau_i)+(3\tau_i-\omega_i)\gamma_j$. Here $2m_i/\varphi\ge0.39\omega_i$. The rest is affine in $\gamma_j\in[0,1.04]$, it is $\ge0$ at $0$, and at $1.04$ it is $2\tau_i+0.04(3\tau_i-\omega_i)\ge-0.04\omega_i$. *Weights:* those of the parts differ from $\frac12$ by at most $0.56\eta<0.01$, and $(0.49/0.51)^2>\frac14$. $\square$

**Corollary 14.** For $L\ge64$ the matrix $T_L$ has $\xi\ge-0.51$, $|\xi_n+\frac13|\le0.001$, $-0.88\le\gamma\le1.08$, $-0.36\,\omega\le\alpha,\tau\le\omega$ and $m\ge0$ (for $\gamma$, $\alpha$, $\tau$, $m$: all points but the last).

*Proof.* The parts satisfy (10) with some $k\ge5$. Insert this into Table 4 and use (9) for $\alpha$. For example $\xi\ge-\frac16(2+1.0013+0.0375)$ and $|\xi_n+\frac13|=\frac16|\epsilon_l\epsilon_r|\le\frac16\cdot0.0375^2$. The first program evaluates all these bounds (part `hand`). $\square$

# The chains {#sec-chains}

By monotonicity of $G$ and Proposition 3 there is a best basic schedule $[\,]\lhd c(L_1)\lhd\cdots\lhd c(L_m)$, and for each best basic schedule of this form every initial part is best for its length. Let $n_j=L_1+\dots+L_j$, let $B_j$ be the inverse rate after $j$ blocks ($B_0=1$), $1+y_j$ the step before block $j$ and $u_j=y_j/A(L_j)$. By Lemma 5(i),
$$
B_{j-1}/A(L_j)=2u_j^2/(1-u_j),\qquad B_j/A(L_j)=2/(1-u_j),\qquad B_{j-1}/B_j=u_j^2 . \tag{12}
$$

**Proposition 15** (computer-assisted). Let $h$ be a best basic schedule of this form. (i) If $N\le8000$, the numbers $L_j$ are determined by $N$, $L_1\in\{1,2\}$ and $0.33<u_j<0.68$ for all $j$. (ii) If $n_{j+1}>8000$, then $j\ge2$, $L_{j+1}>2000$, $L_j\ge64$, $u_j,u_{j+1}\in(0.33,0.68)$ and
$$
\lambda=\frac{1/y_j-1/y_{j+1}}{1/y_j+1/B_j}\in(0.44,1).
$$

*Proof.* (i) is a dynamic program over the last block (part `chain` of the first program). Floating-point numbers discard only candidates below $1-10^{-11}$ times the maximum; the others are compared in ball arithmetic.
(ii) Induction on $j\ge0$. Write $r=L_{j+1}$ and $l=L_j$ if $j\ge1$.

*Size of $r$.* If $j=0$, $r=n_1>8000$. Let $j\ge1$. Then $u_j<0.68$, by (i) if $n_j\le8000$ and by induction if not. By (12) and Lemma 4, $B_{j-1}<2.89\,l^p$. If $j\ge2$, then, as the first $j-1$ blocks are best for $n_{j-1}$ steps, $B_{j-1}\ge G(1,A(n_{j-1}))\ge2\cdot0.9928\,n_{j-1}^p$. So $n_{j-1}\le1.344\,l$, which also holds for $j=1$. With $l\le r$ (Lemma 5(ii)) we get $8000<n_{j+1}\le3.344\,r$ and $r>2392$.

*$u_{j+1}>0.33$.* Put $v=u_{j+1}$, so $B_j=\frac{2v^2}{1-v}A(r)$. Replace $c(r)$ by two blocks with $r_1+r_2=r$. This gives another basic schedule of the same length. By Lemma 4 and homogeneity its inverse rate, divided by $A(r)$, is at least $0.9928\,G\big(G(\frac{2v^2}{1-v},(r_1/r)^p),(r_2/r)^p\big)$, and that of $h$ up to block $j+1$ is $G(\frac{2v^2}{1-v},1)$. For every $v\in[0,0.33]$ the program (part `region`, (i)) finds a ratio $r_1/r$ for which the first is larger, also after a change of the ratio by $\frac1{4000}$, which allows for rounding $r_1$. So $v>0.33$. For $j=0$ we have $B_0=1$ and $r>8000$, so $v<0.33$. Hence $j=0$ cannot occur.

*Size of $l$.* By (12), $\frac{A(r)}{A(l)}=\frac{1-v}{v^2(1-u_j)}<\frac{0.67}{0.33^2\cdot0.32}$, so $r/l<10.3$ by Lemma 4 and $l>64$. A first block is itself a best basic schedule; with at most $8000$ steps it has $L_1\le2$ by (i), and more steps are excluded by the case $j=0$. So $j\ge2$. And $u_j>0.33$ by (i) or by induction.

*The rest.* Let $u=u_j\in(0.33,0.68)$ and $t=\frac l{l+r}\in(0,\frac12]$. By (12), $\frac{v^2}{1-v}=\frac{A(l)}{A(r)(1-u)}$, where $\frac{A(r)}{A(l)}\ge0.9928\big(\frac{1-t}t\big)^p$ by Lemma 4, and
$$
\lambda=\Big(\frac1u-\frac{v(1-u)}{1-v}\Big)\Big/\Big(\frac1u+\frac{1-u}2\Big),
$$
which decreases in $v$. The program (part `region`, (ii)) covers the rectangle of all $(u,t)$ by boxes. In each box either these bounds give $v<0.68$ and $\lambda>0.44$, or replacing the blocks $c(l)$, $c(r)$ by two other blocks or by one block with the same number of steps gives a larger inverse rate, by Lemma 4 as before. The second case contradicts that $h$ up to block $j+1$ is best. And $\lambda<1$, because $1/y_{j+1}$ and $1/B_j$ are positive. $\square$

Now build the chain. Let $Q_0(c)=(1)$. For $j\ge1$ let $T^{(j)}$ be the joint matrix (5) with $\chi=0$ of $Q_{j-1}(2/y_j)$ and $M_{L_j}(y_j)$, and
$$
Q_j(c)=\lambda H+(1-\lambda)T^{(j)},\qquad\lambda=\frac{2/y_j-c}{2/y_j+2/B_j}. \tag{13}
$$
By Lemma 9, $Q_j(c)$ is $c$-balanced for the first $j$ blocks. We use $c=2/y_{j+1}$ for $j<m$, where $\lambda$ is the number in Proposition 15(ii), and $c=0$ for $j=m$.

*Recursion.* Let $\xi_n$ be the value of the last point of $M_{L_j}(y_j)$, $x=\xi_n/u_j$, $\lambda_a=\lambda_{L_j}(y_j)$, and let $\gamma^T,\alpha^T$ be values in $T_{L_j}$. As in Section \ref{sec-blocks} one finds in $Q_j(c)$, with primes for new values:

- points before the join point: $\gamma'=\lambda-(1-\lambda)x\gamma$, $\alpha'=\lambda\omega'-(1-\lambda)x\alpha$, with $\omega'=\omega+A(L_j)+y_j$;
- the join point: $\gamma'=\lambda-(1-\lambda)x$, $\alpha'=\lambda\omega'$;
- points of the block except the last: $\gamma'=1-(1-\lambda)(1-\lambda_a)(1-\gamma^T)$ and $\alpha'=\lambda\omega+(1-\lambda)(\lambda_a\omega+(1-\lambda_a)\alpha^T)$;
- $m'\ge\lambda\omega'$ for all points except the last.

**Proposition 16** (computer-assisted). Let $h$ be a best basic schedule $[\,]\lhd c(L_1)\lhd\cdots\lhd c(L_m)$. For every $j$ the weight $\lambda_{L_j}(y_j)$ is in $(0,1)$ if $L_j\ge2$, the weight in (13) at $c=2/y_{j+1}$ is in $(0,1)$ if $j<m$, and (6), (7) with $\chi=0$ are positive in $T^{(j)}$. In $Q_j(2/y_{j+1})$, $j<m$, we have $-0.3<\gamma<1.15$ and $0\le\alpha\le\omega$.

*Proof.* The first program (part `chain`) checks, for all $N\le8000$, the statements on $T^{(j)}$ and on $\lambda_{L_j}(y_j)$ with $n_j\le8000$ and those on $Q_j(2/y_{j+1})$ with $n_{j+1}\le8000$. It uses the values of $T_L$ for $L<64$ and the bounds of Corollary 14 for $L\ge64$. Now let $n_{j+1}>8000$. By Proposition 15, $u=u_j$ and $v=u_{j+1}$ are in $(0.33,0.68)$, $\lambda>0.44$, and $L_j,L_{j+1}\ge64$. The bounds for $Q_{j-1}(2/y_j)$ are known, from the program or from the step before.

*Block weight and $x$.* Let $\delta=z_{L_j}/A(L_j)$; as in Proposition 13, $\theta^2(1-\kappa)\le\delta\le\theta^2$ with $\kappa\le1.96/64^2$. So $\lambda_a=(1-\delta/u)/(1+\delta)$ satisfies $0.409<\lambda_a<0.64$. By Corollary 14, $\xi_n=\lambda_a+(1-\lambda_a)\xi_n^T>0$. For $\xi_n^T=-\frac13$ and $\delta=\theta^2$ we would have
$$
x=\frac{4\lambda_a-1}{3u}=\frac13\Big(\frac su-\frac{2-\sqrt2}{u^2}\Big)\le\frac{s^2}{12(2-\sqrt2)}<0.8292 .
$$
The two deviations change $x$ by less than $0.01$ in total (part `hand`). So $0<x<0.84$.

*$\gamma$ in $Q_j(2/y_{j+1})$.* Before the join point: $\gamma'\ge0.44-0.56\cdot0.84\cdot1.15>-0.11$, and $\gamma'\le\lambda+(1-\lambda)\cdot0.84\cdot0.3<1$. Join point: $\gamma'\ge0.44-0.56\cdot0.84>-0.04$ and $\gamma'<1$. Block: $\gamma'\in[1-0.56\cdot0.591\cdot1.88,\ 1+0.56\cdot0.591\cdot0.08]\subset[0.37,1.04]$. So $-0.11<\gamma'<1.15$.

*$\alpha$.* Before the join point $\omega\le\frac12(B_{j-1}-1)$, so by (12) $\frac\omega{\omega'}\le\frac{B_{j-1}}{B_{j-1}+2A(L_j)+2y_j}=u^2<0.47$. As $0\le\alpha\le\omega$, $\omega'\ge\alpha'\ge(0.44-0.56\cdot0.84\cdot0.47)\omega'>0$. Join point: clear. Block: $\lambda_a\omega+(1-\lambda_a)\alpha^T\in[0,\omega]$ by Corollary 14, as $\lambda_a>0.36(1-\lambda_a)$.

*$T^{(j+1)}$.* Here $\varphi=1/v$, $\lambda_a=\lambda_{L_{j+1}}(y_{j+1})\in(0.409,0.64)$ as before. (6) is $\varphi(m_i/v+\alpha_i\xi_l)$ with $m_i>0$, $\alpha_i\ge0$ and $\xi_l\ge\lambda_a-0.51(1-\lambda_a)>0$. (7) is $m_i+\gamma_l\tau_i/v$ with $m_i\ge\lambda_a\omega_i$, $0\le\tau_i\le\omega_i$ and $\gamma_l>-0.11$. It is positive if $v\lambda_a>0.11$, and indeed $v\lambda_a\ge\frac{v-\theta^2}{1+\theta^2}>0.135$. $\square$

*Proof of Theorem 1.* The first sentence was shown at the start of this section. Let $h_N$ be a best basic schedule of the stated form and $P=Q_m(0)$. By Lemma 9, $P$ is $0$-balanced. In (13) with $c=0$ the weight $\lambda$ is in $(0,1)$. By Lemma 12 with Proposition 13(a) at the $s$-joins and Proposition 16 at the $g$-joins, where $\chi=0$, all joint matrices are positive semidefinite and all mixtures positive definite; so $P$ is positive definite. By Propositions 13(a) and 16, (6) and (7) are positive at every join, so $t_{ij}>0$ for all $i<N$, $j\ne i$, $j\notin R(i)$. Finally $m_i\ge\lambda\omega_i>0$ for $i<N$, because $m\ge0$ in every joint matrix. So $P$ is admissible, and Proposition 11 gives the claim. $\square$

# Verification {#sec-verif}

Run from `verify/` in a fresh unzip of the archive (times on an Apple M5 Max; logs in `logs/`):

- `python3 first.py`: 11 s. Last line `FIRST PROGRAM: tree, rate, chain, region and hand all hold`.
- `python3 second.py`: 7 s. Last line `SECOND PROGRAM: the matrix is admissible for all 67 values of N`.
- `python3 crosscheck.py`: 8 s. Last line `CROSS-CHECK: blocks, chains and region agree with the paper (double precision)`.
- `python3 stress.py`: 4 s. Last line `stress: all checks passed`.

**First program.** This is the computer part of the proof: the finite checks in Lemma 4 and Propositions 13, 15, 16 and the two covers in Proposition 15(ii), in ball arithmetic with 200 bits (Arb, through python-flint). A comparison that the balls do not decide counts as a failure. The part `hand` re-evaluates the constants in the proofs.

**Second program.** It checks the theorem from the definitions for 67 values of $N$, all $N\le60$ and seven more up to $300$. It builds the full matrix $P$ and tests in ball arithmetic that it is admissible. Steps, rate and multipliers come from the joins, without use of the recursion for $P$.

**Cross-check.** An AI agent that had only the statements and proofs, not the first program, wrote its own version of the finite checks. It works in double precision, so it proves nothing, but it covers more: (10) for $2^5\le L\le2100$ and some $L$ up to $32769$, all chains with $N\le40000$, and its own covers for Proposition 15(ii).

**Stress file.** It compares $c(L)$ with all splits for $L\le300$ and $h_N$ with basic schedules of up to $8$ steps (all of them for $N\le7$). It tests Lemmas 7 to 9 on random basic schedules with random real $c$ and Lemma 10 by numerical rank, and checks the identities in Lemma 2 symbolically. At $30$ random schedules near $h_N$, $N\le34$, it finds in floating point a feasible matrix with a larger value. Five corrupted versions of the programs are rejected. All programs refuse to run under `python -O`.

# Scope and limits {#sec-scope}

- The theorem compares $h_N$ with nearby schedules only. It gives no radius, and it does not show that $h_N$ is a global minimizer for $N\ge6$.
- For $N\ge26$ nothing is claimed for best basic schedules of another form, such as those with the two parts of an $s$-join exchanged.
- For $d\le N$ nothing is claimed, because the functions use $N+1$ linearly independent gradients.
- Nothing is claimed for the objective gap $f(x_N)-\min f$ given $\|x_0-x_\star\|$.
- Used without proof here: Proposition 6 and the identity (4), which are proved in [Pul26b]; the worst-case values of basic schedules [GSW25, Theorems 2 and 3 and Lemma 2]; and, inside Proposition 6, the interpolation theorem [THG17, Theorem 4]. The correctness of the ball arithmetic library is assumed.
- Nothing here is formalized in a proof assistant. The proofs and programs were reviewed by AI referees only; there has been no human peer review.
- Sources read: in [GSW25] (arXiv:2410.16249v2) Sections 2 to 4 and Appendix A; in [THG17] (arXiv:1502.05666v6) Theorem 4; in [Agr26] Theorem 4; in [GJP26] (arXiv:2609.07671v1) the abstract and Theorem 1.2; in [ZJ26] (arXiv:2410.12395v2) Conjecture 4.17 and Sections 5 and 6; in [LCJW26] (arXiv:2609.11788v2) the abstract, the introduction and the statements of Theorems 3.1, 3.2 and 4.1, Corollary C.2 and Proposition D.2; [Pul26a] and [Pul26b].

# AI disclosure

Text and code were produced with substantial help from AI systems; the author directed the work.

# References

- [Agr26] S. Agrawal, The Zhang–Jiang stepsize schedules for strongly convex functions are not optimal, Zenodo preprint (24 December 2026), doi:10.5281/zenodo.25598403. Not refereed.
- [GJP26] B. Grimmer, S. Jo and C. Park, On minimax optimality and uniqueness of fixed-step first-order methods for smooth convex optimization, arXiv:2609.07671v1 (7 September 2026).
- [GSW25] B. Grimmer, K. Shu and A. L. Wang, Composing optimized stepsize schedules for gradient descent, arXiv:2410.16249v2 (15 September 2025). All statement and section numbers refer to this version.
- [LCJW26] Y. Liu, K. Chen, R. Jiang and T. Wang, Optimal recursive composition and dyadic phase laws for gradient descent with predetermined stepsizes, arXiv:2609.11788v2 (12 October 2026). All statement numbers refer to this version.
- [Pul26a] A. R. Pullagurla, Gradient descent on smooth convex functions: all worst-case optimal step sizes for a small final gradient, up to five steps (computer-assisted), Zenodo preprint (29 December 2026), doi:10.5281/zenodo.25759359. Not refereed.
- [Pul26b] A. R. Pullagurla, Gradient descent with up to 25 steps: no small change improves the best Grimmer–Shu–Wang step sizes for the final gradient (computer-assisted), Zenodo preprint (30 December 2026), doi:10.5281/zenodo.25767043. Not refereed.
- [THG17] A. B. Taylor, J. M. Hendrickx and F. Glineur, Smooth strongly convex interpolation and exact worst-case performance of first-order methods, Mathematical Programming 161, 307–345 (2017), doi:10.1007/s10107-016-1009-3; arXiv:1502.05666v6. Theorem numbers refer to the arXiv version.
- [ZJ26] Z. Zhang and R. Jiang, Accelerated gradient descent by concatenation of stepsize schedules, SIAM Journal on Optimization 36(2), 1182–1210 (2026), doi:10.1137/25M173898X; arXiv:2410.12395v2 (first version 16 October 2024). Statement numbers refer to arXiv version 2.
