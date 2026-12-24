---
title: "Infinite average condition number of tensor rank decomposition for binary tensors and three-way tensors with a side at most three (partial results)"
author: "Aditya Reddy Pullagurla (decomposition.ai)"
date: "23 December 2026 · DOI: 10.5281/zenodo.25571839 · Preprint, not peer reviewed"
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
 - \newcommand{\R}{\mathbb R}
 - \newcommand{\E}{\mathbb E}
 - \newcommand{\That}{\widehat T}
---

## Abstract

Beltrán, Breiding and Vannieuwenhoven conjectured that the average condition number of the tensor rank decomposition problem is infinite for random tensors of every rank $r\ge2$ in every format where a general complex tensor of rank $r$ has a unique decomposition. The random tensor has density proportional to $e^{-\|A\|^2/2}$ with respect to volume on the set of tensors of rank at most $r$. They proved the conjecture at rank two and, at higher ranks, under an additional identifiability hypothesis on a smaller format. We prove it for three further families, under their identifiability hypothesis on the format itself: (i) every format with a side of length at least $r$, (ii) every binary format $2\times\cdots\times2$ of order $d\ge3$, and (iii) every three-way format with a side of length two or three. The method is a criterion (Theorem 1): the mean is infinite as soon as the join of the tangential variety of the Segre variety with $r-2$ copies of the Segre variety has its expected dimension, one less than that of the $r$-th secant variety. The proof follows a pair of rank-one terms that cancel. Families (i)–(iii) are obtained by proving this dimension statement. For binary formats this uses a transfer argument between two coefficient slots for orders $d\ge13$ and exact rank certificates for $3\le d\le12$. For three-way formats it uses a reduction to interpolation by matrices of quadrics on a plane, a dimension count with semistable bundles on a smooth plane cubic, and exact certificates in 34 formats. Each certificate is checked by two independent programs. Theorem 1 can also give the conclusion for a single format and rank through one exact rank computation; in this way we show $\E\kappa=\infty$ for $4\times4\times4$ tensors of rank five and $5\times5\times5$ tensors of rank six. We know of no generically identifiable format and rank where the dimension statement fails, but the conjecture for all formats, and the infinite families beyond those above (for example all cubic formats $n\times n\times n$), remain open. The proofs were checked by AI referees and have not been peer reviewed.

## 1. Introduction and prior work

Let $d\ge3$ and $n_1,\ldots,n_d\ge2$. Write $V=\R^{n_1}\otimes\cdots\otimes\R^{n_d}$ with the Frobenius norm, $\mathcal S\subset V$ for the set of nonzero rank-one tensors, and
$$
m=\sum_{k=1}^d (n_k-1),\qquad D=r(m+1),\qquad \Pi=n_1\cdots n_d .
$$
The addition map $\Phi:\mathcal S^{\times r}\to V$, $\Phi(a_1,\ldots,a_r)=a_1+\cdots+a_r$, has source of dimension $D$. Beltrán, Breiding and Vannieuwenhoven [1, Assumption 1] assume generic complex $r$-identifiability: outside a proper Zariski closed subset of the complex $r$-th secant variety, a complex tensor of rank $r$ has a unique unordered set of $r$ rank-one summands. We call this hypothesis $(\mathrm A_r)$. It implies $D\le\Pi$. Under $(\mathrm A_r)$ they define a Gaussian identifiable tensor of rank $r$ [1, Definition 1.3]: a random tensor on the real tensors of rank at most $r$ with density proportional to $e^{-\|A\|^2/2}$ with respect to $D$-dimensional volume. The condition number $\kappa(A)$ of the decomposition problem is the norm of the derivative of a local inverse of $\Phi$ [1, equation (1.5)], with the product of Frobenius norms on the summands. Section 3 restates these definitions in the form we use.

Beltrán, Breiding and Vannieuwenhoven proved $\E\kappa=\infty$ at rank two [1, Theorem 1.5], and at ranks $r\ge3$ when all $n_k\ge3$ and in addition the format $(n_1-2)\times\cdots\times(n_d-2)$ is generically complex $(r-2)$-identifiable [1, Theorem 1.6]. Their Corollary 1.7 shows that this covers all ranks up to $(1-\epsilon)$ times the largest possible rank as all $n_k\to\infty$. They conjectured $\E\kappa=\infty$ for every $r\ge2$ under $(\mathrm A_r)$ alone [1, Conjecture 1.8]. The question is problem TR-05 in a public collection of open problems in numerical linear algebra [4], where rank two and the range of [1, Theorem 1.6] are recorded as proved and the remaining cases as open. Earlier, Breiding and Vannieuwenhoven [2, Corollary 1.1] proved that the expected condition number is infinite for $n_1\times n_2\times 2$ tensors when the rank-one summands have independent standard Gaussian factor vectors. That is a different probability model, so it does not decide the conjecture.

We prove the conjecture in three families of formats (Theorems 2, 3 and 4 below), each under $(\mathrm A_r)$. The common tool is Theorem 1, which derives infinite mean from a dimension statement about a join of varieties. For the higher ranks in these families the smaller-format hypothesis of [1, Theorem 1.6] fails: it requires all $n_k\ge3$, which excludes every format with a side of length two, and for a side of length three it needs $(r-2)$-identifiability of $(q-2)\times(n-2)$ matrices, which holds only for $r\le3$.

By Lemma 5 below, the hypothesis of Theorem 1 says that the join of the tangential variety of the Segre variety with $r-2$ copies of the Segre variety has dimension one less than the expected dimension of the $r$-th secant variety. Ballico [3, Theorem 1.3] proved exactly this dimension statement for Segre varieties with at least four factors that admit a partition of the factors into two groups satisfying a numerical inequality (we read the second inequality of [3, Theorem 1.3] with the product over $F$, as the remark after that theorem and step (a3) of its proof require; as printed, both products are over $E$), and studied the ranks of points on this join. Combined with Theorem 1, his theorem gives $\E\kappa=\infty$ in those formats whenever $(\mathrm A_r)$ holds. We do not use this. His condition excludes three factors, and for binary formats it holds only for ranks far below the maximum.

Two steps of Section 5 adapt published arguments. The replacement argument in Lemma 6 is a variant, for sums of translates of several subspaces, of the stationarity lemma of Taveira Blomenhofer and Casarotti [5, Lemma 3.2]. The same authors prove a stationarity lemma for vector bundles and reducible varieties [7, Lemma 3.1]; we give the estimate we need directly. The use of pairs of points placed in a small common subspace to balance an odd count, here pairs of points that differ in two factors, is adapted from the specialization in the proof of Catalisano, Geramita and Gimigliano [6, Theorem 4.2].

**Search statement.** On 23 December 2026 we searched arXiv, OpenAlex (with Semantic Scholar and Crossref fallbacks), TheoremSearch, zbMATH Open, Zenodo, GitHub repositories and the web for the average or expected condition number of tensor rank decompositions and canonical polyadic decompositions, for Gaussian identifiable tensors, and for the joins of tangential varieties of Segre varieties. We listed the works that cite [1] (eight in OpenAlex) and [2]. Several arXiv and zbMATH queries and the OpenAlex citation queries were rate limited or failed on that date; the citing works of [1] were obtained through a separate OpenAlex lookup. None of the works found proves infinite mean beyond [1, Theorems 1.5 and 1.6]. We found no earlier proof of Theorems 1–4. This is not a claim of priority.

Figure 1 shows the mechanism of Theorem 1 and the route of the proof of Theorem 4 across three-way formats. Table 1 compares the results with earlier ones. Table 2 maps the proof.

\begin{figure}[htbp]
\centering
\begin{tikzpicture}[font=\scriptsize]
\input{figures/fig1.tex}
\end{tikzpicture}
\caption{(a) Schematic, not to scale: two rank-one terms $\pm\frac1{2t}X(x\pm tv)$ of size about $1/(2t)$ whose sum tends to a tangent vector of the Segre variety $\mathcal S$; along this family the condition number is at least of order $t^{-2}$ (Theorem 1). (b) Exact case split: for each $3\times q\times n$ with $3\le q\le n\le20$, the marker gives the argument used in the proof of Theorem 4 at the largest rank $r^\ast=\lfloor3qn/(q+n+1)\rfloor$ allowed by the parameter count (generated by \texttt{paper/figures/make\_fig1.py}). Smaller ranks are treated in the same way.}
\end{figure}

| Source | Setting | Statement |
|:---|:---|:---|
| [1, Thm 1.5] | Gaussian identifiable tensors, $r=2$, any format | $\E\kappa=\infty$ |
| [1, Thm 1.6] | all $n_k\ge3$, $(\mathrm A_r)$, and $(n_1-2)\times\cdots\times(n_d-2)$ is $(r-2)$-identifiable | $\E\kappa=\infty$ |
| [1, Cor. 1.7] | $n_k\to\infty$ | covers $r<(1-\epsilon)\Pi/(1+m)$ with $\epsilon\to0$ |
| [2, Cor. 1.1] | $n_1\times n_2\times n_3$, $n_1\ge n_2\ge n_3$, i.i.d. Gaussian factor vectors (different model) | $\E\kappa^c=\infty$ for $c\ge n_3-1$; so $\E\kappa=\infty$ when $n_3=2$ |
| [3, Thm 1.3] | Segre with $\ge4$ factors, a partition inequality | join of tangential variety and $r-2$ copies has dimension $D-1$ |
| Theorem 1 | $(\mathrm A_r)$ | that dimension statement implies $\E\kappa=\infty$ |
| Theorem 2 | $(\mathrm A_r)$, some $n_k\ge r$ | $\E\kappa=\infty$ |
| Theorem 3 | $(\mathrm A_r)$, all $n_k=2$, every $d\ge3$ | $\E\kappa=\infty$ |
| Theorem 4 | $(\mathrm A_r)$, $d=3$, $\min n_k\le3$ | $\E\kappa=\infty$ |
| Comp. result 15 | $4\times4\times4$, $r=5$, and $5\times5\times5$, $r=6$ (identifiable by Kruskal) | $\E\kappa=\infty$ |

: Results on the expected condition number of tensor rank decomposition. Here $\Pi=n_1\cdots n_d$ and $m=\sum(n_k-1)$. All results except [2] use the Gaussian identifiable model of [1].

## 2. Results

Throughout, $(\mathrm A_r)$ is assumed and $\E$ is the expectation for a Gaussian identifiable tensor of rank $r$ (Section 3). For $P=w_1\otimes\cdots\otimes w_d\in\mathcal S$ (real or complex) and a tuple $v=(v_1,\ldots,v_d)$ with $v_k\in\C^{n_k}$, put
$$
\That_P=\sum_{k=1}^d w_1\otimes\cdots\otimes w_{k-1}\otimes\C^{n_k}\otimes w_{k+1}\otimes\cdots\otimes w_d ,
$$
the affine tangent space, of dimension $m+1$, and let $N_v(P)$ be the span of the vectors
$$
f_{l}(e)=\sum_{k\ne l} w_1\otimes\cdots\otimes \underbrace{v_k}_{k}\otimes\cdots\otimes\underbrace{e}_{l}\otimes\cdots\otimes w_d,\qquad 1\le l\le d,\ e\in\C^{n_l},
$$
where all factors other than $k$ and $l$ are $w$'s. These are the mixed second derivatives $\partial_s\partial_\sigma\bigotimes_k(w_k+sv_k+\sigma e_k)$ at $0$. For $P,P_3,\ldots,P_r\in\mathcal S$ put
$$
W(P,v;P_3,\ldots,P_r)=\That_P+N_v(P)+\That_{P_3}+\cdots+\That_{P_r}.
$$
Its dimension is at most $D-1$ (Lemma 5). The set $Z_r$ of Lemma 5(d), the closure of the sums of a tangent vector to the cone of rank-one tensors and $r-2$ rank-one tensors, is the affine cone over the join of the tangential variety with $r-2$ copies of the Segre variety.

**Theorem 1.** Let $r\ge2$ and assume $(\mathrm A_r)$. If $\dim W(P,v;P_3,\ldots,P_r)=D-1$ for some complex $P,P_3,\ldots,P_r\in\mathcal S$ and some $v$, then $\E\kappa=\infty$.

**Theorem 2.** Let $d\ge3$, $r\ge2$, assume $(\mathrm A_r)$, and suppose $n_k\ge r$ for some $k$. Then $\E\kappa=\infty$. In particular this holds for every format $2\times p\times q$.

**Theorem 3.** Let $d\ge3$, $n_1=\cdots=n_d=2$, $r\ge2$, and assume $(\mathrm A_r)$. Then $\E\kappa=\infty$.

**Theorem 4.** Let $d=3$, $r\ge2$, assume $(\mathrm A_r)$, and suppose $\min(n_1,n_2,n_3)\le3$. Then $\E\kappa=\infty$.

The proofs of Theorems 2–4 exhibit configurations with $\dim W=D-1$ and apply Theorem 1. In each family the conclusion holds for every rank allowed by $(\mathrm A_r)$. Two parts are computer-assisted: the binary orders $3\le d\le12$ (Computational result 8) and 34 three-way formats (Computational result 14).

Theorem 1 can also give the conclusion for a single format and rank through one exact rank computation: it suffices to exhibit integer points with $\dim W=D-1$. (A shortfall at the chosen points decides nothing.) We record two instances outside the families above.

**Computational result 15.** For $4\times4\times4$ at rank $5$ and for $5\times5\times5$ at rank $6$ there are integer points $P,P_3,\ldots,P_r$ and an integer velocity $v$ with $\dim W(P,v;P_3,\ldots,P_r)=D-1$, that is $49$ and $77$. This is computed exactly over $\mathbb Q$ (program `cube_exact.py`) and checked again through the annihilator modulo $101$ and $127$ (program `cube_dual.py`). Both are generically identifiable by Kruskal's criterion as stated in [1, Lemma 1.1], since $5\le(4+4+4-2)/2$ and $6\le(5+5+5-2)/2$. So Theorem 1 gives $\E\kappa=\infty$ in both cases. Neither is covered by [1, Theorem 1.6], since $2\times2\times2$ is not generically $3$-identifiable and $3\times3\times3$ at rank $4$ exceeds its largest identifiable rank, nor by Theorems 2–4. We do not treat $4\times4\times4$ at rank $6$: it is not generically identifiable [8, Theorem 1.1], so the conjecture says nothing there.

The conjecture of [1] remains open for the other formats, see Section 8.

The proof of Theorem 1 applies without change to any density with respect to the same volume that has a positive lower bound on each bounded set. This includes the densities comparable to the Gaussian one considered in [1, Theorem 1.11]. The positive lower bound on $J_{D-1}D_uF$ near $t=0$ in our proof plays the role of the uniform Jacobian bound of [1, Lemma 4.3 and Remark 4.4]; that lemma is where the smaller-format hypothesis of [1, Theorem 1.6] enters.

| Statement | Content | Uses | Section |
|:---|:---|:---|:--|
| Theorem 1 | dimension $D-1$ of $W$ implies $\E\kappa=\infty$ | Lemma 5 | 3 |
| Lemma 5 | chart formula for the boundary differential | – | 3 |
| Theorem 2 | a side of length $\ge r$ | Theorem 1 | 4 |
| Lemma 6 | replacement argument for general translates | – | 5 |
| Lemma 7 | two coefficient slots, large formats | Lemma 6 | 5 |
| Computational result 8 | binary witnesses, $3\le d\le12$ | code | 5 |
| Theorem 3 | binary formats | Theorem 1, Lemma 7, Computational result 8 | 5 |
| Lemma 9 | three slices: commutators and an annihilator | Lemma 5 | 6 |
| Lemma 10 | the case $3b\le r$ | Lemma 9 | 6 |
| Lemma 11 | the case $3b>r$: reduction to a plane cubic | Lemma 9 | 6 |
| Lemma 12 | semistable modifications on the cubic | – | 6 |
| Proposition 13 | interpolation on the cubic | Lemma 12 | 6 |
| Computational result 14 | direct witnesses in 34 formats | code | 6 |
| Computational result 15 | $4\times4\times4$ at rank $5$, $5\times5\times5$ at rank $6$ | code, Theorem 1 | 2 |
| Theorem 4 | three-way formats with a side $\le3$ | Theorems 1, 2, Lemmas 10, 11, Prop. 13, Comp. result 14 | 6 |

: Proof map. Here $a=r-n$ and $b=r-q$ for a format $3\times q\times n$, $q\le n<r$.

## 3. The criterion

**Model.** Let $U\subset\mathcal S^{\times r}$ be the set of ordered tuples $a$ such that the derivative $d\Phi_a$ is injective and every complex decomposition of $\Phi(a)$ into $r$ rank-one terms is a permutation of $a$. Under $(\mathrm A_r)$ the complex tuples failing either condition lie in a proper Zariski closed subset of the complex product of Segre cones. The first condition fails on a closed set that is proper because $\Phi$ is generically finite. The second fails on the preimage under $\Phi$ of the exceptional set of $(\mathrm A_r)$, which is closed and proper because $\Phi$ is dominant onto the secant variety. Real points are Zariski dense in the complex product, so $\mathcal S^{\times r}\backslash  U$ is contained in a proper real algebraic subset and is null. Put $N_r=\Phi(U)$. For $A\in N_r$ the fibre $\Phi^{-1}(A)$ consists of the $r!$ permutations of one tuple $a\in U$, and we set
$$
\kappa(A)=\big\|(d\Phi_a)^{-1}\big\|=\max_{0\ne\dot a\in T_a\mathcal S^{\times r}}\frac{\|\dot a\|}{\|d\Phi_a\dot a\|},
$$
with the product Frobenius norm on $T_a\mathcal S^{\times r}\subset V^r$. This is independent of the permutation and is the right side of [1, (1.5)]. Every real tensor of rank at most $r$ outside $N_r$ is either of rank less than $r$ or has a real decomposition outside $U$, so it lies in a semialgebraic set of dimension less than $D$. Thus the random tensor of [1, Definition 1.3] has the law $\mu=Z^{-1}e^{-\|A\|^2/2}\,\mathcal H^D|_{N_r}$, where $\mathcal H^D$ is $D$-dimensional Hausdorff measure and $Z$ is the normalizing constant. Because $\Phi|_U$ is an $r!$-to-one immersion onto $N_r$, the area formula gives
$$
\E\kappa=\frac1{Z\,r!}\int_U \kappa(\Phi(a))\,e^{-\|\Phi(a)\|^2/2}\,J_D\Phi(a)\,da. \tag{3.1}
$$

**Chart.** For $x=(x_1,\ldots,x_d)$ with $x_k\in\R^{n_k-1}$ put $X(x)=\bigotimes_k(1,x_k)$. Write $u$ for the tuple $(x,v',a,b_3,\ldots,b_r,x_3,\ldots,x_r)$ with $x,v',x_j\in\R^{m}$ and $a,b_j\in\R$. It has $D-1$ coordinates. Define
$$
F(t,u)=\frac{X(x+tv')-X(x-tv')}{2t}+a\,\frac{X(x+tv')+X(x-tv')}2+\sum_{j=3}^r b_jX(x_j). \tag{3.2}
$$
The first term is a polynomial in $t$, so $F$ is a polynomial map on $\R\times\R^{D-1}$.

**Lemma 5.** (a) For $b_3,\ldots,b_r\ne0$ the columns of $D_uF(0,u)$ span $W(X(x),v;X(x_3),\ldots,X(x_r))$ with $v_k=(0,v'_k)$. (b) For any $P=\bigotimes w_k$, $v$ and $P_j$, the space $W(P,v;P_3,\ldots,P_r)$ is spanned by at most $D-1$ vectors. (c) If all factors of $P,P_j$ (real or complex) have nonzero first coordinate, then $W(P,v;P_3,\ldots,P_r)=W(X(x),(0,v'_k)_k;X(x_3),\ldots,X(x_r))$ for suitable chart data, real when $P,P_j,v$ are real. (d) Let $Z_r$ be the Zariski closure of the set of tensors $\dot P+P_3+\cdots+P_r$ with $P_j\in\mathcal S$ and $\dot P\in\That_P$, $P\in\mathcal S$ (complex). Then $\dim Z_r$ equals the largest value of $\dim W$.

*Proof.* (a) At $t=0$, $F(0,u)=DX(x)[v']+aX(x)+\sum_j b_jX(x_j)$. The derivatives in $v'$ and $a$ give $DX(x)[\,\cdot\,]$ and $X(x)$. Since $(1,x_k)$ and the vectors $(0,e)$ span $\R^{n_k}$, they span $\That_{X(x)}$. The derivative in $x$ in a direction $\dot x$ supported in factor $l$ is $D^2X(x)[v',\dot x]+a\,DX(x)[\dot x]$, and $D^2X(x)[v',\dot x]=f_l((0,\dot x_l))$ for $w_k=(1,x_k)$, $v_k=(0,v'_k)$. For $e=w_l$ one has $f_l(w_l)\in\That_P$, so $N_v(P)+\That_P$ is spanned by $\That_P$ and the $f_l((0,\dot x_l))$. The derivatives in $b_j$ and $x_j$ give $X(x_j)$ and $b_jDX(x_j)[\,\cdot\,]$, which span $\That_{X(x_j)}$. (b) $\That_P+N_v(P)$ is spanned by $\That_P$ and $f_l(e)$ for $e$ in a complement of $w_l$ in each factor, that is by $(m+1)+m$ vectors, and each $\That_{P_j}$ by $m+1$. (c) Let $\lambda_k\ne0$ be the first coordinate of $w_k$. Replacing $w_k,v_k$ by $w_k/\lambda_k,v_k/\lambda_k$ multiplies every term of $f_l(e)$ by the same scalar $\lambda_l/\prod_i\lambda_i$, so $N_v(P)$ is unchanged and $P$ is rescaled. Replacing $v_k$ by $v_k+\alpha w_k$ adds to $f_l(e)$ a multiple of a vector of $\That_P$. Thus we may take $w_k=(1,x_k)$ and $v_k=(0,v'_k)$, and the $P_j$ are multiples of $X(x_j)$. (d) The complex points with nonzero first coordinates are dense, so by (c) and (a) $Z_r$ is the closure of the image of the complexified map $u\mapsto F(0,u)$ (rescaling absorbed by $a$ and the $b_j$), whose generic rank is $\dim Z_r$ and equals $\max\dim W$ by (a) and (c). $\square$

*Proof of Theorem 1.* The condition $\dim W\ge D-1$ is the nonvanishing of a $(D-1)$-minor whose entries are polynomials in the factors of $P,P_j$ and in $v$. A nonzero complex polynomial is nonzero at some real point where all first coordinates are nonzero. By Lemma 5(c) and (a) there are chart data $u_0$ with $b_j=1$ and $\operatorname{rank}D_uF(0,u_0)=D-1$.

For $t>0$ consider the ordered tuple
$$
\sigma(t,u)=\big(s_1X(x+tv'),\ s_2X(x-tv'),\ b_3X(x_3),\ldots,b_rX(x_r)\big),\qquad s_{1,2}=\frac{\pm1+at}{2t}.
$$
Then $\Phi(\sigma(t,u))=F(t,u)$. Fix a compact box $K\ni u_0$ on which $b_j\ne0$ and $a$ is bounded, and $\epsilon>0$ so small that $s_1,s_2\ne0$ on $R_0=(0,\epsilon)\times K$. The all-first entry of $X(\cdot)$ is $1$. So the difference of the all-first entries of the first two summands of $\sigma(t,u)$ is $s_1-s_2=1/t$. From the summands one recovers $t$, then $x\pm tv'$, $a$, $b_j$ and $x_j$. Hence $\sigma$ is a diffeomorphism of $R_0$ onto an open subset of $\mathcal S^{\times r}$. The set $\sigma^{-1}(U)$ has full measure in $R_0$. Each $A\in N_r$ has at most $r!$ preimages under $F=\Phi\circ\sigma$ in $\sigma^{-1}(U)$. By the area formula and (3.1),
$$
\E\kappa\ \ge\ \frac1{Z\,r!}\int_{R_0\cap\sigma^{-1}(U)}\kappa(F)\,e^{-\|F\|^2/2}\,J_DF\,dt\,du. \tag{3.3}
$$

At a point of $R_0\cap\sigma^{-1}(U)$ with $a=\sigma(t,u)$, the columns $F_t,F_{u_i}$ are the images under $d\Phi_a$ of $d\sigma(\partial_t),d\sigma(\partial_{u_i})$. Let $p$ be the component of $F_t$ orthogonal to the span of the $F_{u_i}$, so $J_DF=\|p\|\,J_{D-1}D_uF$, and write $p=F_t-\sum c_iF_{u_i}$. Then $(d\Phi_a)^{-1}p=d\sigma(\partial_t)-\sum c_i\,d\sigma(\partial_{u_i})$. Let $\ell$ be the linear functional on $V^r$ that takes the difference of the all-first entries of the first two components. It has norm $\sqrt2$, and $\ell\circ\sigma=1/t$. So $\ell(d\sigma(\partial_{u_i}))=0$ and $\ell(d\sigma(\partial_t))=-1/t^2$. Therefore
$$
\kappa(F)\ \ge\ \frac{|\ell((d\Phi_a)^{-1}p)|}{\sqrt2\,\|p\|}=\frac1{\sqrt2\,t^2\|p\|},
\qquad
\kappa(F)\,J_DF\ \ge\ \frac{J_{D-1}D_uF(t,u)}{\sqrt2\,t^2}. \tag{3.4}
$$
Since $F$ is polynomial and $J_{D-1}D_uF(0,u_0)>0$, after shrinking $K$ and $\epsilon$ we have $J_{D-1}D_uF\ge c>0$ and $\|F\|\le C$ on $[0,\epsilon]\times K$. By (3.3) and (3.4), $\E\kappa\ge c\,e^{-C^2/2}(\sqrt2 Zr!)^{-1}\operatorname{vol}(K)\int_0^\epsilon t^{-2}\,dt=\infty$. $\square$

Lemma 5(d) shows that the hypothesis of Theorem 1 holds if and only if $\dim Z_r=D-1$. In that case the condition holds for general $P,P_j,v$.

## 4. A side of length at least the rank

*Proof of Theorem 2.* Order the factors so that $n=n_1\ge r$. Write $A=\C^n$ with basis $e_1,\ldots,e_n$, $B=\C^{n_2}\otimes\cdots\otimes\C^{n_d}$ of dimension $M$, and $Y\subset B$ for the cone of rank-one tensors in $B$. It has $d-1\ge2$ factors and dimension $b+1$, where $b=\sum_{k\ge2}(n_k-1)$. Then $m=n-1+b$ and $D=r(n+b)$. For $y\in Y$ write $\That_y$ for its affine tangent space in $B$. For $z=(z_2,\ldots,z_d)$ put $Dy(z)=\sum_k(\text{$z_k$ in factor $k$, $y$ elsewhere})$ and $D^2y(u,z)=\sum_{k\ne l}(\text{$u_k$ in $k$, $z_l$ in $l$, $y$ elsewhere})$. Note $\That_y=\{Dy(z)\}$.

*(i) $r\le M-b$.* By $(\mathrm A_r)$ the affine tangent spaces $A\otimes y_i+\alpha_i\otimes\That_{y_i}$ of $\mathcal S$ at a general tuple $(\alpha_i\otimes y_i)_{i\le r}$ are independent. Hence the $y_i$ span an $r$-dimensional space $S_0$, and $\alpha_1\otimes\That_{y_1}$ meets $A\otimes S_0$ only in $\alpha_1\otimes y_1$. So $\dim B/S_0\ge b$.

*(ii) The configuration.* Take $P=e_1\otimes y$, $v=(e_2,u)$ and $P_j=e_j\otimes y_j$ for $3\le j\le r$ (possible since $n\ge r$). A direct computation from the definition gives $f_1(e)=e\otimes y'$ with $y'=Dy(u)$, and $f_l(z_l)=e_2\otimes Dy(z)+e_1\otimes D^2y(u,z)$ for $z$ supported in factor $l\ge2$. Hence
$$
W=A\otimes y+A\otimes y'+e_1\otimes\That_y+\{e_2\otimes Dy(z)+e_1\otimes D^2y(u,z)\}+\sum_{j\ge3}\big(A\otimes y_j+e_j\otimes\That_{y_j}\big).
$$
Put $S=\langle y,y',y_3,\ldots,y_r\rangle$ and $y''=D^2y(u,u)$. We use two conditions.

(O1) $\dim S=r$, $S\cap\That_y=\langle y,y'\rangle$ and $y''\notin S+\That_y$.

(O2) $S\cap\That_{y_j}=\langle y_j\rangle$ for $3\le j\le r$.

Assume (O1) and (O2). Then $W\supseteq A\otimes S$, of dimension $nr$, and we compute the image of $W$ in $A\otimes(B/S)=\bigoplus_i e_i\otimes(B/S)$. In slot $j\ge3$ it is $e_j\otimes(\That_{y_j}+S)/S$, of dimension $b$ by (O2). Slots $1$ and $2$ receive $e_1\otimes\mathcal U$ with $\mathcal U=(\That_y+S)/S$, of dimension $b-1$ by (O1), and the vectors $(e_1\otimes[D^2y(u,z)],e_2\otimes[Dy(z)])$. The projection of this part to slot 2 is $e_2\otimes\mathcal U$, of dimension $b-1$. Its kernel consists of slot-1 vectors $e_1\otimes\mathcal U$ together with $e_1\otimes[D^2y(u,z)]$ for $z$ with $Dy(z)\in S\cap\That_y=\langle y,y'\rangle$. Such $z$ lie in the span of $u$, of $(y_k)_k$ and of the kernel $\{(\lambda_ky_k):\sum\lambda_k=0\}$ of $Dy$. For the last two, $D^2y(u,z)\in\That_y$ (it is $(d-2)y'$, respectively $-\sum_k\lambda_k(u_k$ in $k)$), and for $z=u$ it is $y''$. So the kernel is $e_1\otimes(\mathcal U+\langle[y'']\rangle)$, of dimension $b$ by (O1). In total
$$
\dim W=nr+(r-2)b+(b-1)+b=r(n+b)-1=D-1 .
$$

*(iii) (O1) and (O2) hold for general $y,u,y_3,\ldots,y_r$.* We use: if $L\subset B$ is a subspace and $s\le M-\dim L$, then $s$ general points of $Y$ are independent modulo $L$, since $Y$ spans $B$. Choose $u$ whose components are not proportional to the corresponding factors of $y$ in at least two factors. In a basis adapted to $y$, $\That_y$ consists of the components with at most one factor off $y$. The vector $y''$ has a nonzero component with two such factors, so $y''\notin\That_y$, and $y'\notin\langle y\rangle$. Since $r-2\le M-(b+2)$ by (i), the points $y_3,\ldots,y_r$ are independent modulo $\That_y+\langle y''\rangle$. This gives (O1). For (O2) fix $j$ and $L_j=\That_{y_j}+\langle y_i:i\ge3,i\ne j\rangle$. By (i) and the remark, $\dim L_j=b+r-2$ and $\dim B/L_j\ge2$. The image of $Y$ spans $B/L_j$, so the induced rational map from $Y$ to the projective space of $B/L_j$ is not constant. In characteristic zero its differential at a general point is nonzero, so for general $y$ and $u$ the images of $y$ and $y'$ in $B/L_j$ are independent. If $\alpha y+\beta y'+\sum\gamma_iy_i\in\That_{y_j}$, reducing modulo $L_j$ gives $\alpha=\beta=0$, and independence of the $y_i$ ($i\ne j$) modulo $\That_{y_j}$ gives $\gamma_i=0$. All conditions are nonempty and open on an irreducible parameter space, so they hold together. Theorem 1 applies.

For the format $2\times p\times q$ with $2\le p\le q$, step (i) did not use $n\ge r$. Applied with the side of length $q$ as $A$, it gives $M=2p$, $b=p$ and $r\le M-b=p\le q$. So the first part applies. $\square$

## 5. Binary formats

Here $A=\C^2$ is the first factor with basis $e_1,e_2$, and $B$, $Y$, $M$, $b$ are as in Section 4 for the remaining $d-1\ge2$ factors, so $D=r(b+2)$. Let $G=\prod_{k\ge2}GL(n_k)$. It acts irreducibly on $B$ and preserves $Y$, and the pairs $(y,u)$ with $y\in Y$ and $u$ not proportional to $y$ in any factor form one dense orbit.

**Lemma 6.** Let a connected algebraic group $G$ act linearly and irreducibly on $B$, $\dim B=M$. Let $W_1,\ldots,W_p\subset B$ be fixed subspaces of dimension at most $q$, let $s$ be the dimension of $\sum_ig_iW_i$ for general $(g_i)\in G^p$, and let $L\subset B$ be a fixed subspace of dimension $l\ge1$. If $s+(l-1)q<M$, then $L\cap\sum_ig_iW_i=0$ for general $(g_i)$.

*Proof.* For a finite list of types $W_i$ (with repetitions) let $h$ be the dimension of $L\cap\sum g_iW_i$ for general translates. Suppose $h>0$ and the general sum is not $B$. We claim that appending a general translate of some type already in the list increases $h$. Otherwise, for general independent $g,g'\in G^p$ and each $i$, the intersections $L\cap S(g)$ and $L\cap S(g_1,\ldots,g'_i,\ldots,g_p)$ are contained in $L\cap(S(g)+g'_iW_i)$ and all three have dimension $h$, so they coincide. Replacing the translates one at a time gives $L\cap S(g)=L\cap S(g')$. Thus the nonzero space $L\cap S(g)$ lies in $S(g')$ for all $g'$ in a dense open set. The vectors lying in $S(g')$ for all $g'$ in some dense open set form a $G$-invariant subspace, because $hS(g')=S(hg')$. It is nonzero, so it is $B$, and the general sum is $B$, a contradiction. Now start with $h>0$ and append types increasing $h$ while the sum is not $B$. Since $h\le l$, the sum becomes $B$ after at most $l-1$ appends. If $h$ reaches $l$ first, the claim fails, so the sum is already $B$. Each append adds at most $q$ dimensions, so $M\le s+(l-1)q$. $\square$

By equivariance, Lemma 6 also shows that a further general translate $gL$ meets a sum of independent general translates only in $0$ under the same inequality.

**Lemma 7.** In the setting above with $n_1=2$, suppose $b\ge3$ and $h:=\lfloor M/(b+2)\rfloor\ge2b^2$. Put $r_0=\lfloor2M/(b+2)\rfloor$. Then for every $2\le r\le r_0$ there are $P,v,P_3,\ldots,P_r$ with $\dim W=r(b+2)-1$.

*Proof.* *Slots.* Take $P=\alpha_a\otimes y$, $v=(\alpha_c,u)$ and $P_j=\alpha_j\otimes y_j$. The computation in Section 4 gives
$$
W=A\otimes\langle y,y'\rangle+\alpha_a\otimes\That_y+\{\alpha_c\otimes Dy(z)+\alpha_a\otimes D^2y(u,z)\}+\sum_j\big(A\otimes y_j+\alpha_j\otimes\That_{y_j}\big).
$$
Call $e_1,e_2$ the two slots. Put the special label $a$ (the coefficient $\alpha_a$) and the special label $c$ (the coefficient $\alpha_c$) into different slots, and each ordinary label $j$ into one slot, $\alpha_j=e_{\text{slot}}$. For a slot let its *list* consist of: the special space ($\That_y$ in the slot of $c$, $\That_y+\langle y''\rangle$ in the slot of $a$), the spaces $\That_{y_j}$ of its ordinary labels, and the lines $\langle y_i\rangle$ of the ordinary labels of the other slot. If in each slot the sum of the list is direct, then $\dim S=r$ for $S=\langle y,y',y_3,\ldots,y_r\rangle$, and the spaces of the slot are independent modulo $S$. Then the argument of Section 4, with $e_1,e_2$ replaced by the slots of $a$ and $c$, gives
$$
\dim W=2r+(r-2)b+(b-1)+b=r(b+2)-1. \tag{5.1}
$$
The load of a slot beyond $S$ is $b$ per ordinary label, $b-1$ for $c$ and $b$ for $a$. Its list has total dimension $r$ plus its load, which must be at most $M$.

*Transfers.* Let two ordinary labels $i,j$ of a donor slot $\delta$ be placed at $y_i=g\,p_{00}$, $y_j=g\,p_{11}$, where $g\in G$ and, in two chosen factors of $Y$ with basis vectors $f_0,f_1$ and fixed vectors elsewhere, $p_{st}=f_s\otimes f_t\otimes(\text{rest})$. In a basis extending these vectors, $\That$ at a basis tensor is spanned by the basis tensors differing from it in at most one factor. So $\That_{y_i}\cap\That_{y_j}=g\langle p_{01},p_{10}\rangle$. Take $\alpha_i=e_\delta$ and $\alpha_j=e_\delta+te_\rho$ with receiver $\rho\ne\delta$. For $t\ne0$, $W$ contains $e_\delta\otimes\That_{y_i}$, $(e_\delta+te_\rho)\otimes\That_{y_j}$, and, for $z\in g\langle p_{01},p_{10}\rangle$, $t^{-1}\big((e_\delta+te_\rho)\otimes z-e_\delta\otimes z\big)=e_\rho\otimes z$. Choose a complement $C_j$ of $g\langle p_{01},p_{10}\rangle$ in $\That_{y_j}$. The vectors $e_\delta\otimes\That_{y_i}$, $(e_\delta+te_\rho)\otimes C_j$ and $e_\rho\otimes g\langle p_{01},p_{10}\rangle$ lie in $W$ and depend polynomially on $t$. If at $t=0$ they and the other spanning vectors of $W$ are independent, they remain independent for small $t\ne0$. At $t=0$ the pair contributes the space $\That_{y_i}+\That_{y_j}$ of dimension $2b$ to the donor list, and the space $g\langle p_{00},p_{01},p_{10},p_{11}\rangle$ of dimension $4$, in place of the lines $\langle y_i\rangle,\langle y_j\rangle$, to the receiver list. Thus a pair moves two units of load from donor to receiver, and (5.1) holds at $t=0$, hence for small $t\ne0$, if both lists are direct.

*Loads at $r=r_0$.* Note $h=\lfloor r_0/2\rfloor$ and $r_0\le M-b$. If $r_0=2h$, give each slot $h$ labels counting its special label. The loads are $hb$ and $hb-1$, and $hb\le M-r_0$ because $h(b+2)\le M$. If $r_0=2h+1$, give the donor $h+1$ labels and the receiver $h$. Write $2k+\varepsilon=\lceil b/2\rceil$ with $\varepsilon\in\{0,1\}$, put $c$ in the donor exactly when $\varepsilon=1$, and use $k$ disjoint pairs of ordinary donor labels. The loads are
$$
(h+1)b-\varepsilon-2k\quad\text{and}\quad hb-(1-\varepsilon)+2k .
$$
They differ by $b+1-2\lceil b/2\rceil\in\{0,1\}$ and add up to $r_0b-1\le2(M-r_0)-1$, so both are at most $M-r_0$.

*Directness in a slot.* All spaces are translates by independent general elements of $G$: one for $(y,u)$, one for each pair, one for each single label. Add the spaces in three steps. First the pair spaces and the special space. They have dimension at most $2b$ and total dimension at most $2bk+b+2$, with $k\le(b+1)/4$. This plus $(2b-1)\cdot2b$ is less than $M$, because $M\ge(b+2)h\ge2b^2(b+2)$. So Lemma 6 (with $q=2b$, $l\le2b$) gives directness at each addition. Second, the spaces $\That_{y_j}$ of the single ordinary labels of the slot, one at a time ($l=b+1$, $q=2b$). The other slot has at least $h-1-2k$ single ordinary labels whose lines are not yet added. So before each addition the sum has dimension at most $M-(b+1)-(h-1-2k)$, and adding $b\cdot2b$ stays below $M$ because $h\ge2b^2$ and $2k<b$. Third, the lines, which are general points of $Y$ and are independent modulo the previous sum up to dimension $M$. The conditions for the two slots are open on the same irreducible parameter space, so they hold together.

*Smaller ranks.* When $\dim W=D-1$, the spaces $\That_P+N_v(P)$, $\That_{P_3},\ldots$ are independent, by Lemma 5(b). Deleting ordinary labels therefore gives $\dim W=r(b+2)-1$ for every $2\le r\le r_0$. $\square$

**Computational result 8.** For each $d=3,\ldots,12$ let $r=\lfloor2^d/(d+1)\rfloor$. The witness file `binary_witnesses.txt` in `verify/` lists $r-1$ points $P,P_3,\ldots,P_r$ of the binary Segre cone and a velocity $v$ with $\dim W(P,v;P_3,\ldots,P_r)=r(d+1)-1$ over $\mathbb Q$. The tensor ranks are $r=2,3,5,9,16,28,51,93,170,315$ and the values of $\dim W$ are 7, 14, 29, 62, 127, 251, 509, 1022, 2039, 4094 for $d=3,\ldots,12$. In each factor the digits $0,1,2,3$ stand for the point vectors $(1,0),(1,1),(1,-1),(0,1)$ with tangent vectors $(0,1),(0,1),(0,1),(1,0)$; the velocity at the first point is $\pm$ the tangent vector in each factor, with the listed signs. Full rank of these integer vectors modulo $3$ (program `binary_primal.py`) and modulo $101$ (program `binary_dual.py`) each give a nonzero integer minor.

*Proof of Theorem 3.* By $(\mathrm A_r)$, $D=r(d+1)\le2^d$, so $r\le r_0=\lfloor2^d/(d+1)\rfloor$. For $d\ge13$ apply Lemma 7 with $b=d-1\ge12$ and $M=2^{b}$. Its hypothesis holds: $2^{12}=4096\ge(2\cdot12^2+1)\cdot14=4046$, and for $b\ge12$ the ratio of consecutive values of $(2b^2+1)(b+2)$ is less than $2$, because $2(2b^2+1)(b+2)-(2(b+1)^2+1)(b+3)=2b^3-2b^2-13b-5>0$. So $h=\lfloor2^b/(b+2)\rfloor\ge2b^2+1$, and $r_0=\lfloor2M/(b+2)\rfloor=\lfloor2^d/(d+1)\rfloor$. For $3\le d\le12$, Computational result 8 gives $\dim W=D-1$ at $r_0$, and deleting points as at the end of the proof of Lemma 7 gives every $2\le r\le r_0$. Theorem 1 applies. $\square$

## 6. Three-way formats with a side of length three

Let $3\le q\le n<r$ and $D=r(q+n+1)\le3qn$. Put
$$
a=r-n,\qquad b=r-q,\qquad e=3qn-r(q+n+1)\ge0 ,
$$
so $0<a\le b$. We work over $\C$; a nonvanishing minor at a complex point is also nonzero at real points.

**Algebraic model.** Let $\Xi\subset\C^2$ be a curvilinear scheme of length $r$: $r-2$ distinct points $p_1,\ldots,p_{r-2}$ and a length-two scheme at $p_0$ with tangent direction $\omega$. Let $R=\mathcal O(\Xi)\cong\C^{r-2}\times\C[z]/(z^2)$, with the symmetric bilinear form $\langle f,g\rangle=\sum_{i\ge1}f(p_i)g(p_i)+\partial_\omega(fg)(p_0)$, which is nondegenerate. Multiplication operators are self-adjoint. Let $x,y\in R$ be the coordinate functions and $X,Y$ multiplication by them. For general $\Xi$, $x$ separates the points and $\partial_\omega x(p_0)\ne0$, so $R=\C[x]$ and the centralizer of $X$ is $\C[X]$. For injective linear maps $\mathsf A:\C^n\to R$ and $\mathsf B:\C^q\to R$ let $T(\Xi,\mathsf A,\mathsf B)$ be the tensor with slices
$$
\big(\langle\mathsf B\beta,\mathsf A\alpha\rangle\big),\quad\big(\langle\mathsf B\beta,X\mathsf A\alpha\rangle\big),\quad\big(\langle\mathsf B\beta,Y\mathsf A\alpha\rangle\big).
$$
Expanding the form,
$$
T=\sum_{i\ge1}(1,x_i,y_i)\otimes b_i\otimes a_i+(1,x_0,y_0)\otimes(b'_0\otimes a_0+b_0\otimes a'_0)+(0,x'_0,y'_0)\otimes b_0\otimes a_0,
$$
where $a_i,b_i$ are the values at $p_i$ and the primes are derivatives along $\omega$ at $p_0$. This is a tangent vector at $(1,x_0,y_0)\otimes b_0\otimes a_0$ plus $r-2$ rank-one terms. As $(\Xi,\mathsf A,\mathsf B)$ vary, the tensors $T$ form a dense subset of $Z_r$. So the rank of the differential of this parametrization is at most $\dim Z_r$. Choose injective $\mathsf U:\C^a\to R$ and $\mathsf V:\C^b\to R$ whose images are the orthogonal complements of $\mathsf A(\C^n)$ and $\mathsf B(\C^q)$. We write $U_i,V_j\in R$ for their columns and identify $\mathsf U,\mathsf V$ with general full-rank tuples.

**Lemma 9.** Let $\mathcal H=\{H\in\operatorname{End}(R):[X,H]V_j=[Y,H]V_j=0\ \forall j,\ \langle U_i,[X,H]g\rangle=\langle U_i,[Y,H]g\rangle=0\ \forall i,g\}$. Then $\dim\mathcal H\ge r$, and if $\dim\mathcal H=r+e$ for some data then $\dim Z_r=D-1$.

*Proof.* Enlarge the parametrization: let $X$ vary over all of $\operatorname{End}(R)$, put $Y=f(X)$ for a polynomial $f$ of degree less than $r$ with free coefficients, and keep the slice formulas. At the point where $X$ is multiplication by $x$ and $f(x)=y$, write $\operatorname{End}(R)=[X,\operatorname{End}R]+\C[X]+\C E$. In a basis of idempotents and of the Jordan block, $[X,\cdot]$ gives all off-block entries and, in the Jordan block, the nilpotent entry and the traceless diagonal. Together with $\C[X]$ only one entry $E$ is missing. A variation $[X,K]$ of $X$, with $Y$ moving to $Y+[Y,K]$, changes $T$ to first order as the variation $(\mathsf A,\mathsf B)\mapsto(\mathsf A+K\mathsf A,\mathsf B-K^*\mathsf B)$ does, which leaves the first slice unchanged. A variation in $\C[X]$ together with variations of $f$ moves $x$ and $y$ in $R$, that is, moves $\Xi$. So the enlarged differential has rank at most one more than the boundary differential, and $\dim Z_r\ge\operatorname{rank}(\text{enlarged})-1$.

A linear functional on triples of $q\times n$ matrices can be written $\sum_k\operatorname{tr}(\Lambda_kG_k)$ with $\Lambda_0=1,\Lambda_1=X,\Lambda_2=Y$, where $G_k=\sum_{\alpha\beta}D_k[\beta,\alpha]\,\mathsf A\alpha\otimes\langle\mathsf B\beta,\cdot\rangle$. The maps of this form are exactly those $G$ with image in $\mathsf A(\C^n)$ (that is, $\langle U_i,G\,\cdot\rangle=0$) and with $G V_j=0$. The functional annihilates the enlarged differential if and only if the following hold. Variations of $\mathsf A$ and of $\mathsf B$ give $G_0+G_1X+G_2Y=0$ and $G_0+XG_1+YG_2=0$. Variations of $f$ give $\operatorname{tr}(p(X)G_2)=0$ for all polynomials $p$, so $G_2$ is trace-orthogonal to the centralizer $\C[X]$, hence $G_2=[X,H]$ for some $H$, unique modulo $\C[X]$. Variations $\delta X$ give $\operatorname{tr}(\delta X\,G_1)+\operatorname{tr}(Df_X[\delta X]\,[X,H])=0$. Differentiating $[X,f(X)]=0$ gives $[Df_X[\delta X],X]=[\delta X,Y]$, so the second term is $\operatorname{tr}(\delta X[Y,H])$ and $G_1=-[Y,H]$. Then both equations give $G_0=YHX-XHY$. The form conditions on $G_1,G_2$ are those defining $\mathcal H$. They imply the form conditions on $G_0$; for instance $G_0V_j=YHXV_j-XHYV_j=YXHV_j-XYHV_j=0$, and the condition with $U_i$ follows in the same way using self-adjointness. The functional determines $H$ modulo $\C[X]\subset\mathcal H$. Hence the annihilator has dimension $\dim\mathcal H-r$, the enlarged rank is $3qn-\dim\mathcal H+r$, and $\dim\mathcal H=r+e$ gives enlarged rank $D$. $\square$

For $H\in\operatorname{End}R$ put $F_j=HV_j$ and $J_i=H^*U_i$, where $^*$ is the adjoint for $\langle\,,\rangle$. Since $X,Y$ are self-adjoint, $H\in\mathcal H$ if and only if
$$
H(pV_j)=pF_j\quad\text{and}\quad H^*(pU_i)=pJ_i\qquad\text{for } p\in P_1=\langle1,x,y\rangle. \tag{6.1}
$$
Write $P_2$ for the six-dimensional space of formal quadrics in $x,y$, evaluated in $R$ when multiplied with elements of $R$.

**Lemma 10.** Suppose $3b\le r$, and either $r-3a\ge3$, or $r=3a+2$ and $a=b\ge3$. Then for suitable data $\dim\mathcal H=r+e$, hence $\dim Z_r=D-1$.

*Proof.* For the data below, the $3b$ elements $pV_j$ and the $3a$ elements $pU_i$ ($p\in\{1,x,y\}$) are each independent in $R$. Then (6.1) prescribes the bilinear form $\langle g,Hf\rangle$ on $R\times\langle pV_j\rangle$ through $F$ and on $\langle pU_i\rangle\times R$ through $J$. These prescriptions agree on the overlap exactly when
$$
\langle U_i,hF_j\rangle=\langle J_i,hV_j\rangle\qquad(h\in P_2), \tag{6.2}
$$
and the form is free on complements, which have dimensions $r-3a$ and $r-3b$. So $\dim\mathcal H=r(a+b)-\operatorname{rank}(6.2)+(r-3a)(r-3b)$. If the $6ab$ equations (6.2) are independent, this equals $r^2-2r(a+b)+3ab=r+e$. A linear dependence among them is a nonzero $a\times b$ matrix $S$ of formal quadrics with
$$
\textstyle\sum_iU_iS_{ij}=0\ \ (\forall j),\qquad\sum_jS_{ij}V_j=0\ \ (\forall i)\qquad\text{in }R, \tag{6.3}
$$
by perfectness of the pairing. Here a quadric is evaluated on $\Xi$, including its derivative along $\omega$ at $p_0$. We show (6.3) forces $S=0$.

*Case $r-3a\ge3$.* Let $\Xi$ be general and let each $V_j$ be the indicator of a "triple" $T'_j$: three general points, or the double point and one point off its tangent. The triples are disjoint, using $3b\le r$ of the length. Then $V_j,xV_j,yV_j$ are independent. The second equation of (6.3) says $S_{ij}$ vanishes on $T'_j$ for all $i$. So for fixed $j$ the column $(S_{ij})_i$ lies in the $3a$-dimensional space of $a$-tuples of quadrics vanishing on $T'_j$. The first equation gives $\sum_iU_i(p)S_{ij}(p)=0$ on the remaining length $r-3\ge3a$. Choose $a$ further disjoint triples $T_1,\ldots,T_a$ off $T'_j$ and $U$ with $U(p)=e_i$ on $T_i$ (zero derivative at $p_0$). Then $S_{ij}$ vanishes on $T'_j\cup T_i$, six conditions with at most one directional derivative. They are independent on quadrics, since a nonzero value and one derivative at a point give two independent conditions and general points then cut a linear system by one each. Hence the column vanishes. For fixed $V$ and $\Xi$, this column test and the independence of the $pU_i$ are open conditions on $U$, nonempty for each $j$, so one general $U$ satisfies all of them.

*Case $r=3a+2$, $a=b\ge3$.* Let $\Gamma$ be the bipartite graph on rows $i\in\mathbb Z/a$ and columns $j\in\mathbb Z/a$ with edges $(i,i),(i,i+1),(i,i+2)$. It is simple and $3$-regular, and it stays connected after deleting any row vertex. Take $3a$ general points $p_\epsilon$, one per edge $\epsilon=(i,j)$, with $U(p_\epsilon)=e_i$ and $V(p_\epsilon)=e_j$. At the general double point $(p,\omega)$ take $U=\mathbf 1+z\,\mathsf u$ and $V=\mathbf 1+z\,\mathsf v$, with $\mathbf 1$ the all-ones vector and $\mathsf u,\mathsf v$ free. If $\sum_j\ell_jV_j=0$ with $\ell_j\in P_1$, then $\ell_j$ vanishes at the three points of column $j$, so $\ell_j=0$; thus the $pV_j$, and likewise the $pU_i$, are independent. By (6.3) at the points $p_\epsilon$, $S_{kl}$ vanishes at the points of all edges at row $k$ and at column $l$. For a non-edge these are six general points, so $S_{kl}=0$. For an edge they are five points, so $S_{kl}=c_{kl}Q_{kl}$ with $Q_{kl}$ the conic through them. For general points these conics are irreducible and distinct, and $Q_{kl}(p)\ne0$. Put $c'_{kl}=c_{kl}Q_{kl}(p)$ and $d_{kl}=\partial_\omega Q_{kl}(p)/Q_{kl}(p)$. The value and the derivative of (6.3) at $p$ say: at each vertex the three incident $c'$ sum to zero, and they also sum to zero with weights $d_{kl}+\mathsf v_l$ (rows) or $d_{kl}+\mathsf u_k$ (columns). If the three weights at a vertex are distinct, the incident $c'$ are a multiple of a vector with no zero entry. Choose $\mathsf v$ so that in one row $i_0$ two weights coincide while all other comparisons at all vertices are unequal. This is possible because for two rows sharing columns $j,l$ the difference $(d_{kj}-d_{kl})-(d_{i_0j}-d_{i_0l})$ is the logarithmic derivative along $\omega$ at $p$ of a nonconstant ratio of products of four distinct irreducible conics, hence nonzero for general $(p,\omega)$. Then the third edge at $i_0$ has $c'=0$. At every other vertex one zero forces all three to vanish. Since $\Gamma$ minus $i_0$ is connected, all $c'$ vanish, so $S=0$. $\square$

**Lemma 11.** Suppose $3b>r$. Put $c=3b-r$, $v=2q-r$, $w=c+3v$, so $r=2c+3v$, $b=c+v$ and $e=r(v-1)-aw$. Then $c\ge1$ and $v\ge2$. If the conclusion of Proposition 13 holds for $(v,c)$, then for suitable data $\dim\mathcal H=r+e$, hence $\dim Z_r=D-1$.

*Proof.* The parameter count gives $r<2q$, so $v\ge1$, and $v=1$ would make $e=-aw<0$; the identity for $e$ is direct algebra. Write $c=mv+f$ with $0\le f<v$, and let $d_1,\ldots,d_v$ be $m+1$ ($f$ times) and $m$ (otherwise), so $\sum d_j=c$ and $\sum(d_j+1)=b$.

*The matrix $K$.* Let $C\subset\mathbb P^2$ be a smooth cubic with equation $\phi$, $L=\mathcal O_C(1)$, and $l,l'$ independent linear forms meeting at a point $\mathrm P\notin C$. Let $K_j$ be the $(d_j+1)\times d_j$ matrix with $l$ on the diagonal and $-l'$ just below, and $K=\bigoplus K_j$, a $b\times c$ matrix of linear forms. The signed maximal minors of $K_j$ are $g^{(j)}_i=l^i(l')^{d_j-i}$. (K1) $K$ has rank $c$ away from $\mathrm P$, and its columns are independent over the function field. (K2) If $\sum_ip_ig_i=0$ with forms $p_i$ of degree $h$, then $(p_i)$ is a combination of the columns of $K_j$ with coefficients of degree $h-1$: reducing modulo $l$ gives $l\mid p_0$, subtracting the corresponding multiple of the first column leaves a relation divisible by $l$, and induction finishes. (K3) For $h\in\{1,2\}$ the map $P_h^{d_j+1}/K_jP_{h-1}^{d_j}\to H^0(C,L^{d_j+h})$, $(p_i)\mapsto\sum p_ig_i|_C$, is injective. A sum vanishing on $C$ equals $\phi Q$ with $\deg Q=d_j+h-3$. It lies in $(l,l')^{d_j}$, so it vanishes to order $d_j$ at $\mathrm P$. As $\phi(\mathrm P)\ne0$, $Q$ vanishes to order $d_j>\deg Q$ there, so $Q=0$, and (K2) applies. For $h=2$ the dimensions are $6(d_j+1)-3d_j=3(d_j+2)=h^0(L^{d_j+2})$, so the map is an isomorphism. For $h=1$ the source has dimension $2d_j+3$. (K4) On $C$ the cokernel of $K$ is $\mathcal E_0=\bigoplus_jL^{d_j}$, with the map from $\mathcal O_C^b$ given by the rows $g^{(j)}$.

*Reduction.* Take $\Xi\subset C$ ($r-2$ general points and the length-two subscheme of $C$ at a general point) and labels $V(p)$ with $V(p)K(p)=0$, that is, functionals on the fibres of $\mathcal E_0$ (with first jets at $p_0$). Let $\mathrm{ev}_h:P_h^b\to R$, $(p_j)\mapsto\sum_jp_jV_j$. Then $\mathrm{ev}_1$ kills $K\C^c$. Suppose (D1) $\mathrm{ev}_1$ is onto with kernel $K\C^c$. Then $V$ is injective, and (6.1) determines $H$ from $F$ by $H(\mathrm{ev}_1(\mathsf p))=\sum_j\mathsf p_jF_j$, which is well defined if and only if $FK=0$ in $R$. Since $K$ has rank $c$ on $\Xi$, the space $\mathcal F=\{F\in R^b:FK=0\}$ has dimension $r(b-c)=rv$. For $F\in\mathcal F$ define $\varphi_i(\mathsf h)=\langle U_i,\sum_j\mathsf h_jF_j\rangle$ on $P_2^b$. Then $H$ satisfies the second half of (6.1) if and only if each $\varphi_i$ vanishes on $\ker\mathrm{ev}_2$. If so, then $\varphi_i=\langle J_i,\mathrm{ev}_2(\cdot)\rangle$ for a unique $J_i$, and taking $\mathsf h=p\,\mathsf h'$ with $p\in P_1$, $\mathsf h'\in P_1^b$ gives $H^*U_i=J_i$ and $H^*(pU_i)=pJ_i$. Conversely, (6.1) gives $\varphi_i(p\mathsf h')=\langle pJ_i,\mathrm{ev}_1\mathsf h'\rangle$, and such products span $P_2^b$. The $\varphi_i$ vanish on $KP_1^c$ because $FK=0$. By (K1), $\dim KP_1^c=3c$, so the conditions factor through the kernel $N$ of $W_2=P_2^b/KP_1^c\to R$, of dimension $6b-3c-r=w$. Hence $\dim\mathcal H=rv-\operatorname{rank}=r+e$ if the $aw$ conditions are independent on $\mathcal F$. A dependence is a nonzero $(\eta_1,\ldots,\eta_a)\in N^a$ with $\sum_i\varphi_i(\eta_i)=0$ on $\mathcal F$. That is, $\sum_iU_i\eta_i$ lies in the annihilator $K R^c$ of $\mathcal F$, while $\sum_jV_j\eta_{ij}=0$ in $R$. By (K3) and (K4), $W_2\cong H^0(C,\mathcal E)$ with $\mathcal E=\bigoplus L^{d_j+2}$, $K(p)R^c$ is the kernel of $\C^b\to\mathcal E_p$, and $V(p)$ is a functional on $\mathcal E_p$. So a dependence is a nonzero $S=(s_i):\mathcal O_C^a\to\mathcal E$ with $S_pU(p)=0$ and $V(p)S_p=0$ on $\Xi$. This is the interpolation problem of Proposition 13 with $A_p=U(p)$ and $B_p=V(p)$, but with the actual $a$ in place of $\lfloor r(v-1)/w\rfloor$. Since $e\ge0$, $a\le\lfloor r(v-1)/w\rfloor=:a_{\max}$. A solution for general labels in $\C^a$ extends by zero columns to a solution for labels in $\C^{a_{\max}}$ whose first $a$ coordinates are those labels and whose others are general. So Proposition 13 for $a_{\max}$ excludes it.

*(D1) holds for some labels.* Assign to block $j$ a set of positions of $\Xi$ of total length $2d_j+3$, both positions of $p_0$ in one block, with $\sum_j(2d_j+3)=r$. At positions of block $j$ let $V(p)$ be the functional projecting $\mathcal E_{0,p}$ onto the summand $L^{d_j}$. Then $\mathrm{ev}_1$ is block diagonal. On block $j$ it is evaluation, at its positions, of the $(2d_j+3)$-dimensional space of sections in (K3) with $h=1$. Some $g^{(j)}_i$ is a unit at $p_0$, and the products of $g^{(j)}_i$ with linear forms separate value and derivative along $C$ there, so the double point imposes two conditions. Each further general point of $C$ imposes one condition on a nonzero space of sections, which has finitely many common zeros. So each block evaluation is an isomorphism. The label space is irreducible, (D1) is open and nonempty, and the conclusion of Proposition 13 holds on a dense open set of labels. So suitable labels exist, $\mathsf A,\mathsf B$ are the orthogonal complements, and $x$ generates $R$ for general affine coordinates. $\square$

**Lemma 12.** Let $C$ be a smooth plane cubic and $\mathcal E$, $\Xi$, $a$ be as in Proposition 13. For general positions and labels the following hold. (S1) The lower modification $\mathcal E'=\ker(\mathcal E\to\bigoplus_{p\in\Xi}\mathcal O_p)$ defined by the covectors $B_p$ is semistable of slope $\nu=w/v$. (S2) The upper modification $\mathcal P_A$ of $\mathcal O_C^a$ by the labels $A_p$ at all of $\Xi$ (the dual of the lower modification of $\mathcal O_C^a$ by the rows $A_p^{\mathsf T}$) is semistable of slope $r/a$. (S3) The same with the ordinary points only is semistable of slope $(r-2)/a$.

*Proof.* Semistability of the modification is an open condition on the labels. Subsheaves of the modifications are subsheaves of the fixed bundle $\mathcal E$ (respectively of $\mathcal O_C^a$ after dualizing), so their degrees are bounded above, and only finitely many ranks and degrees can destabilize. For each of these, the set of labels admitting such a subsheaf is closed by properness of the relative Quot scheme. So it suffices to find one choice. For (S1) let $M_\star=\lceil w/v\rceil$. First give coordinate covectors (projections onto one line summand) to marks distributed so that every summand of $\mathcal E$ reaches degree $M_\star$, putting the double point in one summand. Each summand needs at least $3(m+2)-M_\star\ge2$ marks, and $l=vM_\star-w<v$ marks remain. General positions make the resulting line bundles of degree $M_\star$ pairwise non-isomorphic, so their sum $\mathcal P$ has only diagonal endomorphisms. Let $G\subset\mathcal P$ be a subbundle of rank $s<v$ and degree $g$, with quotient $Q$. Then $\operatorname{Hom}(Q,G)=0$, since a nonzero map would give a nonzero nilpotent endomorphism of $\mathcal P$. Hence the family of such subbundles has dimension at most $h^0(G^*\otimes Q)=v(sM_\star-g)$ (Riemann–Roch on a curve of genus one). If exactly $j$ of the $l$ general covectors vanish on $G$ at their points, this costs $js$ conditions on the covectors, so $js\le v(sM_\star-g)$. The intersection of $G$ with the modification has degree $g-l+j$. With $x=sM_\star-g\ge0$ and $j\le\min(l,vx/s)$ we get $j\le\frac sv\cdot\frac{vx}s+\frac{v-s}v\,l=x+\frac{v-s}vl$, so $g-l+j\le s(M_\star-l/v)$, the slope bound. Every subsheaf of the modification lies in such an intersection by saturation. The same argument on the dual of $\mathcal O_C^a$ gives (S2) and (S3); each summand needs at least $\lfloor(r-2)/a\rfloor\ge2$ marks there, since $r/a\ge w/(v-1)>3$ and $r-2\ge2a+1$. $\square$

**Proposition 13.** Let $C$ be a smooth plane cubic, $L=\mathcal O_C(1)$, $v\ge2$, $c\ge1$, $c=mv+f$ with $0\le f<v$, $r=3v+2c$, $w=3v+c$, $a=\lfloor r(v-1)/w\rfloor$, and $\mathcal E=(L^{m+2})^{v-f}\oplus(L^{m+3})^f$, of degree $w+r$. Let $\Xi\subset C$ consist of $r-2$ general points and a general length-two subscheme. Take general labels $A_p\in\C^a$ and covectors $B_p$ on $\mathcal E_p$ (with first jets at the double point). Suppose $(v,c)\notin\{(2,1)\}\cup\{(3,c):c\le8\}\cup\{(4,c):c\le5\}$. Then the only $S\in\operatorname{Hom}(\mathcal O_C^a,\mathcal E)$ with $S_pA_p=0$ and $B_pS_p=0$ on $\Xi$ is $S=0$.

*Proof.* Since $r>w$ and $r<2w$, we have $v-1\le a<2(v-1)$. Moreover $a\le v-1$ if and only if $c(v-2)<3v$. So the cases are: $v=2$ (then $a=1$); $a\ge v$; and $a=v-1$ with $v\ge5$, which forces $c\le4$. For $v=2$ and $c\ge2$: (with $a=1$) the conditions force every component of $S$, a section of $L^{d+2}$ with $d\le\lceil c/2\rceil$, to vanish on $\Xi$, of degree $r=2c+6$. This kills it if $3(\lceil c/2\rceil+2)<r$, which holds unless $c=3$. For $c=3$ the degrees are equal, and a nonzero section would make $\mathcal O_C(\Xi)\cong L^4$, which fails for general $\Xi$.

Now let $v\ge3$. Suppose that for general data a nonzero solution exists. Let $\mathcal B$ be the irreducible space of positions and labels. Over the dense open subset where the solution space has its minimal dimension $\ge1$, the solutions form a vector bundle $\mathcal V$ with irreducible total space. Permuting the ordinary points together with their labels acts on $\mathcal V$. Let $S$ be a general point of $\mathcal V$, of generic rank $s\ge1$. Let $G$ be the saturation of its image, of rank $s$ and degree $g$, with $Q=\mathcal E/G$. At an ordinary point let $s_p=\operatorname{rank}S_p$ and $d_p=s-s_p$. By the symmetry all ordinary $d_p$ are equal to some $d$. At the double point use the Smith form of $S$ over $\C[t]/(t^2)$ and count the point twice, with $s_0$ the number of unit entries and $s_1$ the number of unit or $t$ entries, and deficits $d_0\ge d_1$. At each counted position the conditions $S_pA_p=0$ and $B_pS_p=0$ cost $s_p$ each on the labels. Since the labels are nonzero, $s_p\le\min(a,v)-1$. Write $D=\sum d_p$ over all $r$ positions.

*$d\ge1$.* If $d=0$, then $B_p$ kills $G_p$ at every ordinary point. So $S$ maps $\mathcal O_C^a$ into $\mathcal E'$ and extends to the upper modification by the ordinary $A_p$: near such $p$, $S(A_p)$ is a section of $G$ vanishing at $p$, so $S(A_p)/t$ is a section of $G$, and it lies in $\mathcal E'$. By (S1) and (S3) this is a nonzero map from a semistable bundle of slope $(r-2)/a$ to one of slope $\nu$. But $(r-2)/a>\nu$ because $r+e>2v$, a contradiction.

*The bundle $F$.* Let $F\subset G$ be the subsheaf of sections whose values on $\Xi$ lie in the image modules of $S$. It is locally free of rank $s$ and degree $g-D$, contains the image of $S$, and lies in $\mathcal E'$. Let $h=h^0(F^*)$. Composition with $S$ embeds $H^0(F^*)$ in the constant rows, so $h\le s$, and the resulting map $F\to\mathcal O_C^h$ is onto. Its kernel lies in $\mathcal E'$, so by (S1)
$$
0\le g-D\le(s-h)\nu ; \tag{6.4}
$$
the lower bound holds because $\det F$ has a nonzero section.

*Counting.* The subbundles $G$ of type $(s,g)$ form a family of dimension at most $s(w+r)-vg+H$, with $H=\dim\operatorname{Hom}(Q,G)\le(v-s)(v+2f)$. Indeed $\mathcal E\otimes L^{-m-2}$ is globally generated, so $v-s$ sections of $Q\otimes L^{-m-2}$ generate $Q$ generically, and $\operatorname{Hom}(Q,G)$ embeds in $v-s$ copies of $H^0(\mathcal E\otimes L^{-m-2})$, of dimension $v+2f$. For fixed $G$ the local modules defining $F$ vary in dimension $\sum_pd_p(s-d_p)$: a Grassmannian at each ordinary point, and a flag of dimensions $s-d_0\le s-d_1$ with a lift of dimension $(s-d_0)d_1$ at the double point. For fixed $F$ the maps $S$ form $H^0(F)^a$, of dimension $a(g-D+h)$. In the combined count $ah$ may be replaced by a number $J$ with
$$
J=0\ (h=0),\qquad J\le h(a-s+d),\qquad J\le h(a-s)+1\ \ (d=1). \tag{6.5}
$$
To see this, fix $G$. A first-order movement $\eta_p:W_p\to G_p/W_p$ of the image $W_p=\operatorname{im}S_p$ at the ordinary points requires a change of $S$ with principal part $\eta_pS_p$. The obstruction lies in $H^1(F)^a$, whose dual is $\operatorname{Hom}(F,\mathcal O_C^a)$. Restricting to ordinary movements can only lower the rank of the obstruction map, so the tangent-space count improves by this rank. In a local frame where $F$ is spanned by the first $s_p$ vectors of $G$ and $t$ times the others, the residue pairing of the obstruction with $T\in\operatorname{Hom}(F,\mathcal O_C^a)$ is $\operatorname{tr}(T_{p,2}\eta_pS_p)$ up to a nonzero factor. Here $T_{p,2}$ is the value of $T$ on the second group of generators. So $T$ annihilates all movements if and only if $S_pT_{p,2}=0$ for all ordinary $p$, and $J$ is the dimension of this space of $T$. For such $T$, the constant matrix $\mathcal R=TS$ maps $\ker S_p$ into itself, and $T\mapsto\mathcal R$ is injective. Write $\mathcal R=\mathcal I\mathcal P$, where the rows of $\mathcal P:\C^a\to\C^h$ are a basis of $H^0(F^*)$ composed with $S$. Then $\dim\mathcal P(\ker S_p)\le d$. The general $A_p$ lie in $\ker S_p$, and $h$ of them have images spanning $\C^h$. As $\mathcal I(\mathcal PA_p)\in\ker S_p$, of dimension $a-s+d$, we get $J\le h(a-s+d)$. If $d=1$, $\mathcal P\mathcal I$ preserves every line $\langle\mathcal PA_p\rangle$. If it were not scalar, all $A_p$ would lie in two proper subspaces, impossible for $r-2>2(a-1)$ vectors in general position. So $\mathcal P\mathcal I$ is scalar, and the lifts give at most $a-s$ parameters per image, hence $J\le h(a-s)+1$. The tangent bound is applied at maps $S$ admitting general labels, and the admissible labels have the codimension computed above, so the bounds add. Subtracting the label costs $2\sum_ps_p$, the excess of the incidence dimension over the dimension of the label space is at most
$$
\Delta=s(w-r)+(a-v)g+H+J-\sum_pd_p(a-s+d_p-2). \tag{6.6}
$$
Since solutions can be rescaled, a dominant family needs $\Delta\ge1$ on the stratum of the general solution. The strata are finitely many by (6.4). We show $\Delta\le0$.

*Case $a\ge v$.* Put $k=v-s\ge0$. By (6.4) and $a\ge v$,
$$
\Delta\le s(a\nu-r)-(a-v)h\nu+H+J-\sum_pd_p(k+d_p-2).
$$
If every $d_p=1$, the first and last terms give $-ka\nu-e$. For $k\ge1$ the double point can raise this by at most $2(k-1)$. At the ordinary points, $d>1$ lowers it by $(r-2)(d-1)(k+d-1)$. If $k=0$, then $H=0$ and all $d_p\ge1$. When $d=1$ and $d_0=d_1=1$, $F=\mathcal E'$ and $h=0$, because $\mathcal E'$ is semistable of positive slope. A larger jet deficit lowers the bound by at least $1$, which covers the $+1$ in (6.5). For $d\ge2$, the decrease $(r-2)(d-1)^2$ covers $hd$, since $h\le v$ and $r-2\ge2v$. The term $h(a-v)$ is covered by $(a-v)h\nu$. So $\Delta\le-e\le0$. If $k\ge1$, then after the same coverings (6.5) costs at most $sk+1$, and it remains to show
$$
ka\nu+e\ \ge\ k(v+2f+s)+2(k-1)+1 .
$$
The left side is at least $kr(v-1)/v$, since $a w=r(v-1)-e$ and $k<v$. Substituting $r=3v+2mv+2f$ and $s=v-k$, the difference is $k\big[v+k-5-2f/v+2m(v-1)\big]+1$. This is nonnegative for $v\ge6$. For $3\le v\le5$, $a\ge v$ means $c(v-2)\ge3v$, so $m\ge1$, and it is again nonnegative.

*Case $a=v-1$, $v\ge5$.* Then $1\le c\le4$, $m=0$, $f=c$ and $e=c(v-1)$. Use $g\ge D$ in (6.6) and put $k=v-s\ge1$. For $d=1$,
$$
-\Delta\ \ge\ sc+(r-2)(k-1)-k(v+2f)-s(k-1)-1=(s-2)c+(k-2)v+(k-2)(k-1)-1 .
$$
For $d\ge2$, add at least $(r-2)(d-1)(k+d-1)-sd+1\ge0$. For $k\ge2$ the right side is nonnegative: if $k=2$ use $s=v-2\ge3$, and if $s=1$ use $k\ge4$ and $c\le4$. For $k=1$ it is at least $-4$, and the extra term exceeds $4$ when $d\ge2$. It remains to treat $s=a=v-1$, $d=1$. Impose first only the conditions $S_pA_p=0$. They say that $S$ extends to $\mathcal P_A$. Since $r/a<6$, (S2) gives $\operatorname{Hom}(\mathcal E,\mathcal P_A)=0$, so these $S$ form a space of dimension $a(w+r)-vr$. Each ordinary $B_p$ costs $a-1$, and the jet costs $s_0+s_1=2a-d_0-d_1$. This leaves $\Delta\le-e+(d_0+d_1-2)$. For $c\ge2$, $e=ca\ge2a>d_0+d_1-2+1$. For $c=1$, $r/a+1<6$. So, by (S2) and duality, maps $\mathcal P_A\to\mathcal E$ evaluate onto $\operatorname{Hom}(\mathcal P_{A,p_0},\mathcal E_{p_0})$. The image of $\mathcal O_C^a$ in $\mathcal P_{A,p_0}$ has dimension $a-1$, because the quotient is cyclic of length two. Requiring the fibre map to have rank $a-d_0$ on it costs $(d_0-1)(d_0+1)\ge d_0+d_1-2$. So $\Delta\le-e<1$. $\square$

**Computational result 14.** For the 34 formats $3\times q\times n$ consisting of $3\times4\times4$ at rank $5$, $3\times6\times6$ at rank $8$, and $q=c+2v$, $r=2c+3v$, $n=r-a$ for $(v,c)\in\{(2,1)\}\cup\{(3,c):c\le8\}\cup\{(4,c):c\le5\}$ and $1\le a\le\lfloor r(v-1)/(c+3v)\rfloor$, there are integer points $P,P_3,\ldots,P_r$ and an integer velocity $v$ with $\dim W(P,v;P_3,\ldots,P_r)=r(q+n+1)-1$. The points are described in Section 7. Full rank modulo $101$ (program `three_primal.py`) and the dimension of the annihilator modulo $127$ (program `three_dual.py`) each give a nonzero integer minor. Two of these instances are vacuous, because the format is not generically identifiable at that rank by [8, Theorem 1.1]: $3\times4\times4$ at rank $5$ (defective; a computation at random points gives secant dimension $44$ instead of $45$) and $3\times6\times6$ at rank $8$. The same holds for two instances of Computational result 8: $2\times2\times2\times2$ at rank $3$ (defective, see also [6]) and $2\times2\times2\times2\times2$ at rank $5$. These certificates are kept because the case splits list these formats; Theorems 3 and 4 remain true, since $(\mathrm A_r)$ is part of their hypotheses.

*Proof of Theorem 4.* Order the sides as $n_1\le n_2\le n_3$. If $n_1=2$, step (i) of Section 4 gives $r\le n_2\le n_3$, and Theorem 2 applies. Let $n_1=3$, $q=n_2$, $n=n_3$. If $n\ge r$, Theorem 2 applies, so let $n<r$; then $q\ge3$ and $D\le3qn$ by $(\mathrm A_r)$. If $3b\le r$ and $r-3a\ge3$, use Lemma 10. If $3b\le r$ and $r-3a\le2$, then $3b\le r\le3a+2$ and $a\le b$ give $a=b$. Moreover $r=3a$ or $3a+1$ would give $e=-3a$ or $-a$, so $r=3a+2$ and $n=q=2a+2$. Use Lemma 10 if $a\ge3$, and Computational result 14 for $a\in\{1,2\}$, the formats $3\times4\times4$ and $3\times6\times6$. If $3b>r$, Lemma 11 applies with $v\ge2$, $c\ge1$ and $a\le\lfloor r(v-1)/w\rfloor$. If $(v,c)$ is not one of the excluded pairs of Proposition 13, use Lemma 11 and Proposition 13. Otherwise the format is one of those in Computational result 14. In every case $\dim Z_r=D-1$, so by Lemma 5(d) some $W$ has dimension $D-1$, and Theorem 1 gives $\E\kappa=\infty$. $\square$

## 7. Verification

The archive contains eight programs in `verify/`, each using only the Python standard library. From the unpacked directory run

    shasum -a 256 -c SHA256SUMS
    cd verify
    python3 binary_primal.py
    python3 binary_dual.py
    python3 three_primal.py
    python3 three_dual.py
    python3 cube_exact.py
    python3 cube_dual.py
    python3 arithmetic.py
    python3 stress.py

Each program asserts its claims. Each prints its final line only after all its assertions pass, and refuses to run under `python3 -O`. On an Apple M5 Max with Python 3.15.3 and one process, the runs took about 4, 45, 10, 7, 1, 1, 1 and 1 seconds; the logs in `logs/` record the exact output and times.

*Binary witnesses.* `binary_primal.py` builds the $d+1$ spanning vectors of each affine tangent space and the $d$ vectors $f_l(\cdot)$ at the first point over $\mathbb F_3$. It stores a vector as two bit sets and eliminates on the highest coordinate. `binary_dual.py` builds the same integer vectors by explicit Kronecker products of byte strings, works modulo $101$ and eliminates on the lowest coordinate. Both assert rank $r(d+1)-1$ for $d=3,\ldots,12$.

*Three-way witnesses.* The witness for $3\times q\times n$ at rank $r$ has the marked point with first coordinate $1$ and all other coordinates $0$ in each factor, velocity $1$ in every free coordinate, and $r-2$ further points whose free coordinates are the bytes of SHAKE128 on the five octets $(3,q,n,r,1)$, reduced modulo $101$ and read by point, then factor, then coordinate. `three_primal.py` computes the spanning vectors, the vectors $f_l$ by exact central differences, and the rank modulo $101$. `three_dual.py` writes the linear conditions on a trilinear form that annihilate these spaces (first partials at every point, mixed second partials at the marked point) and asserts that their solution space has dimension $3qn-r(q+n+1)+1$ modulo $127$.

*Cubic formats.* For $n\times n\times n$ at rank $r$ ($(n,r)=(4,5)$ and $(5,6)$) the $r-1$ points and the velocity have coordinates in $\{-3,\ldots,3\}$, read from SHAKE128 on the octets $(n,n,n,r,2)$ (point $P$, then $v$, then $P_3,\ldots,P_r$). `cube_exact.py` computes the rank of the spanning vectors of $W$ over $\mathbb Q$ with exact fractions. `cube_dual.py` computes the dimension of the annihilating trilinear forms modulo $101$ and $127$.

*Arithmetic.* `arithmetic.py` replays, in exact integers on finite ranges, the inequalities used in the proofs of Lemma 7, Lemma 12, Proposition 13 and Theorem 3. These are the thresholds for $b=12,\ldots,2999$ and the slot loads for $b\le60$. It also replays the case split of the proof of Theorem 4 for all $3\le q\le n<120$, asserting that every format sent to a direct witness is in the list of Computational result 14. These are checks of the algebra, which the paper proves for all parameters.

*Stress tests.* `stress.py` checks the bit-set and byte-lane arithmetic exhaustively and the agreement of the two programs' inputs in all 34 three-way formats. Both binary programs reject 12 malformed inputs, and of the 11 single-digit changes of the last point at order 4, the same 4 lose rank in both. Both three-way programs reject 8 corrupted witnesses, including an earlier seed in which two points share a factor. A third, dense eliminator recomputes $\dim W=D-1$ for the configurations of Theorem 2 with pseudo-random points in 6 formats, and confirms that the rank falls short in two control cases: a parameter count $D$ beyond the ambient dimension ($2\times2\times2$ at rank $3$) and a zero velocity ($3\times3\times5$ at rank $4$). Both cubic-format programs reject 6 corrupted witnesses (zero velocity, a repeated point, a velocity proportional to the point in one factor).

The programs certify Computational results 8, 14 and 15 only. They do not check Theorems 1–4 or the lemmas, whose proofs are on paper.

## 8. Scope and limits

- **What remains open.** The conjecture of [1] is open as a statement about all formats. By Theorem 1 it would follow from $\dim Z_r=D-1$ in every generically identifiable format and rank. We do not know whether that holds, and when it fails Theorem 1 says nothing. For a single format and rank, an exact rank computation at integer points decides the question whenever $\dim Z_r=D-1$; a shortfall at the chosen points decides nothing. We ran it only for the formats of Computational results 8, 14 and 15. We know of no generically identifiable format and rank with $\dim Z_r<D-1$. No argument here covers the infinite families of three-way formats with all sides at least four, such as all cubic formats $n\times n\times n$, or of formats of order at least four that are neither binary nor have a side of length at least $r$, beyond the range of [1, Theorem 1.6]; the conjecture for all formats remains open.
- All results assume $(\mathrm A_r)$. We do not decide which ranks are generically identifiable.
- The proofs of Theorems 1–4, Lemmas 5–7 and 9–12 and Proposition 13 are on paper. They were checked by AI referees, not by peer review, and they are not formalized. The most intricate step is the dimension count in Proposition 13. It uses semistability on the cubic, the obstruction bound (6.5) and a case analysis.
- Computational results 8, 14 and 15 rest on finite rank computations with fixed integer witnesses. They are checked by two programs that use different primes and code; both programs were written for this work.
- The journal version of [1] (Foundations of Computational Mathematics 23 (2023)) numbers its results differently. Theorem numbers here refer to the arXiv version 2. The statement of problem TR-05 in [4] was read as posted at the time of the search.

## 9. AI disclosure

Text and code were produced with substantial help from AI systems; the author directed the work.

## References

[1] C. Beltrán, P. Breiding and N. Vannieuwenhoven, The average condition number of most tensor rank decomposition problems is infinite, arXiv:1903.05527v2; Foundations of Computational Mathematics 23 (2023) 433–491, doi:10.1007/s10208-022-09551-1.

[2] P. Breiding and N. Vannieuwenhoven, On the average condition number of tensor rank decompositions, arXiv:1801.01673v2; IMA Journal of Numerical Analysis 40 (2020) 1908–1936, doi:10.1093/imanum/drz026.

[3] E. Ballico, Ranks on the boundaries of secant varieties, arXiv:1708.01029v1 (2017).

[4] Open problems in numerical linear algebra, problem TR-05, "Infinite mean condition number in every identifiable tensor format", [github.com/ajt60gaibb/OpenProblemsInNLA, file tensor-computations/TR-05/README.md](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/tensor-computations/TR-05/README.md) (status line dated 2026-09-10).

[5] A. Taveira Blomenhofer and A. Casarotti, Nondefectivity of invariant secant varieties, arXiv:2312.12335v2 (2024).

[6] M. V. Catalisano, A. V. Geramita and A. Gimigliano, Secant varieties of $\mathbb P^1\times\cdots\times\mathbb P^1$ ($n$-times) are not defective for $n\ge5$, arXiv:0809.1701v1 (2008).

[7] A. Taveira Blomenhofer and A. Casarotti, On defectivity of joins, reducible secants and Fröberg's conjecture, arXiv:2509.10443v1 (2025).

[8] L. Chiantini, G. Ottaviani and N. Vannieuwenhoven, An algorithm for generic and low-rank specific identifiability of complex tensors, arXiv:1403.4157v1 (2014).
