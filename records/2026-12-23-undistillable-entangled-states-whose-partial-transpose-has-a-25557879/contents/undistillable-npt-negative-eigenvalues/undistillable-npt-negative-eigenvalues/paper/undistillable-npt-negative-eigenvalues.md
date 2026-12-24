---
title: "Undistillable entangled states whose partial transpose has a fraction of negative eigenvalues tending to one, conditional on Faisal’s two-qutrit theorem"
author: "Aditya Reddy Pullagurla (decomposition.ai)"
date: "23 December 2026 · doi: 10.5281/zenodo.25557879 · Preprint, not peer reviewed"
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
 - \newcommand{\tr}{\operatorname{Tr}}
 - \newcommand{\rk}{\operatorname{rank}}
---

## Abstract

**This is a conditional record.** Its undistillability conclusions assume the statement of Theorem 2(c), and the zero-key statement of Section IX, of I. Faisal, *Bound Entanglement with Negative Partial Transpose Exists in Every Local Dimension at Least Three*, arXiv:2611.34921v2 (1 December 2026), an unrefereed preprint. Call this input (H). The matrix and eigenvalue statements below do not depend on it.

Unconditionally, we construct for every $n\ge1$ a positive definite state $\rho_n$ on $\C^{3^n}\otimes\C^{3^n}$, obtained from $n$ copies of Faisal's two-qutrit Werner state $\tau=(1579\,I-543\,F)/12582$ by local operations and shared randomness, whose partial transpose has exactly $9^n-8^n$ negative eigenvalues among its $9^n$ eigenvalues. The construction mixes $\tau$ with the maximally mixed state so as to reproduce the separable Werner state $\pi=(3I-F)/24$, takes the $n$-th tensor power and removes the term with no copy of $\tau$. The kernel of the partial transpose of $\pi^{\otimes n}$ then becomes a negative eigenspace. The same holds for every Werner seed $(I-tF)/(d_0^2-td_0)$ with $1/d_0<t<1$ in any local dimension $d_0$, with $d_0^{2n}-(d_0^2-1)^n$ negative eigenvalues. Mixtures with $\tau^{\otimes k}\otimes\pi^{\otimes(n-k)}$ keep a fraction at least $1-(8/9)^{n-k}$ of negative eigenvalues and have logarithmic negativity at least $k\log_2(1+50/6291)-1$. Local compression gives at least $d^2-8^{\lceil\log_3 d\rceil}$ negative eigenvalues in every local dimension $d$. For comparison, a known bound of Johnston and Kribs, combined with the distillability criterion, shows unconditionally that a state undistillable from one copy has at most $(d-2)^2$ negative eigenvalues.

Conditionally on (H), all these states are NPT, undistillable and have zero distillable secret key. So the largest number of negative partial-transpose eigenvalues of an undistillable state on $\C^d\otimes\C^d$ lies between $d^2-8^{\lceil\log_3 d\rceil}$ and $(d-2)^2$, and its ratio to $d^2$ tends to one. The NPT bound entangled states given by Faisal are Werner states, or are obtained from one copy of a Werner state by a local filter and separable noise; each has at most one negative eigenvalue. Two independent exact programs (eigenvalue formulas; characteristic polynomials with exact root location) and a third recomputation check the finite cases. This preprint has not been peer reviewed.

## 1. Introduction and prior work

For a state $\rho$ on $\C^{d_A}\otimes\C^{d_B}$ let $\rho^\Gamma$ be its partial transpose on the second factor. The state is NPT if $\rho^\Gamma$ has a negative eigenvalue. Rana proved that $\rho^\Gamma$ has at most $(d_A-1)(d_B-1)$ negative eigenvalues [2, Theorem 1], and Johnston proved that this number is attained [3, Theorem 2]. An entangled state is bound entangled if its distillable entanglement is zero. In the preprint [1], Faisal proves, by a one-copy certificate method, that NPT bound entangled states exist in every local dimension $d\ge3$. All the bound entangled states in [1] are Werner states or are obtained from one copy of a Werner state by a local filter and the addition of separable noise. A Werner state $(I-tF)/(d^2-td)$, where $F$ is the swap, has a partial transpose with a single negative eigenvalue [1, Sec. III]. So each of these states has at most one: a local filter acts on the partial transpose by a congruence, which does not increase the number of negative eigenvalues, and adding a matrix with positive semidefinite partial transpose does not increase it either (Weyl's inequality).

This note asks how many negative eigenvalues the partial transpose of an undistillable state can have. We show that, conditionally on [1], the answer is $d^2-o(d^2)$, in contrast with the single negative eigenvalue of a Werner state. The upper bound $(d-2)^2$ is known: it follows from a corollary of Johnston and Kribs [12, Corollary 5.4] (Proposition 5).

**The input and its status.** Write (H) for the following two statements of [1], read in arXiv:2611.34921v2.

* (H1) [1, Theorem 2(c)]: the two-qutrit state $\tau=(1579\,I-543\,F)/12582$ is NPT, and for every $m$ every two-qubit state that a separable operation produces from $\tau^{\otimes m}$ with nonzero probability is separable. Its proof in [1] uses Lemmas 1, 2 and 3 of [1] and a certificate checked in exact arithmetic by a program that accompanies [1] (Sec. VII A of [1]).
* (H2) [1, Sec. IX, first paragraph, using Proposition 6 and the remark after it]: the Werner states of [1, Theorem 1], which include $\tau$, have zero distillable secret key under two-way LOCC.

The preprint [1] is unrefereed and states that it "is under continuous revision". We have not rerun the program of [1]. An earlier record of ours [10] checks in exact arithmetic the one-copy conditions of the dimension-eight certificate of the first version of [1]; it does not cover the qutrit certificate or the lemmas. Section 5 lists where (H) is used. Our constructions work with any Werner seed with $1/d_0<t<1$, so (H1) can be replaced by undistillability of the dimension-eight state of [1, Theorem 2(b)], whose proof in [1] is checked by hand (Corollary 9).

**Related work.** Johnston and Lovitz [8] extend [1] to states that remain undistillable under every global unitary; Blakaj, Horodecki, Poszwa, Theurer and Winczewski [9] study zero-key states including an NPT Werner state. Chen and Đoković [5, Theorem 4] show that a two-qutrit NPT state whose partial transpose has at least two non-positive eigenvalues is distillable from one copy, and conjecture that a member of a rank-five two-qutrit family, for a small constant value of its parameter, is undistillable [5, Conjecture 9]. We have not found a count of the negative eigenvalues of undistillable states beyond these.

**Search.** A dated search on 23 December 2026 covered arXiv (including the works on arXiv citing [1] that we could identify: [8], [9]), OpenAlex with Semantic Scholar and Crossref fallbacks for citers of [1], [5] and [2], TheoremSearch, Zenodo, GitHub and the web, with the objects described in words ("number of negative eigenvalues of the partial transpose", "undistillable", "logarithmic negativity", "rank five two qutrits") as well as by name. The zbMATH Open interface timed out and the author-works queries were rate limited; we searched arXiv by author name by hand instead. We found no earlier construction of undistillable NPT states with a fraction of negative partial-transpose eigenvalues tending to one. This is not a claim of priority.

Figure 1 compares the counts, and Table 1 lists the known results next to ours.

\begin{figure}[htbp]
\centering
\begin{tikzpicture}[font=\scriptsize]
\input{figures/fig1.tex}
\end{tikzpicture}
\caption{Fraction of negative eigenvalues of $\rho^\Gamma$ in local dimension $d=3^n$, $n=1,\dots,20$, from exact values (generated by \texttt{paper/figures/make\_fig1.py}; markers at odd $n$). Dotted, circles: the bound $(d-1)^2/d^2$ for all states [2], attained [3]. Dashed, squares: the bound $(d-2)^2/d^2$ for states undistillable from one copy (Proposition 5, from [12, Cor.~5.4]). Solid, discs: the states $\rho_n$ of Theorem 2, fraction $1-(8/9)^n$; they are undistillable if (H) holds (Theorem 7). Thin, crosses: NPT Werner states, one negative eigenvalue.}
\end{figure}

| Source | States on $\C^d\otimes\C^d$ | Negative eigenvalues of $\rho^\Gamma$ |
|---|---|---|
| Rana [2, Thm. 1]; Johnston [3, Thm. 2] | all states | at most $(d-1)^2$, attained |
| Chen–Đoković [5, Thm. 4, Cor. 6] | two-qutrit states, $d=3$, one-copy undistillable and NPT | exactly one (no zero eigenvalue) |
| Faisal [1, Thms. 1, 2] (unrefereed) | NPT bound entangled Werner states, every $d\ge3$ | exactly one |
| Johnston–Kribs [12, Cor. 5.4] with [6, Sec. II B] (Proposition 5) | undistillable from one copy, every $d$ | at most $(d-2)^2$ |
| Theorems 2 and 7 (here, under (H)) | undistillable, $d=3^n$ | exactly $9^n-8^n$ |
| Proposition 4 and Theorem 7 (here, under (H)) | undistillable, every $d$ | at least $d^2-8^{\lceil\log_3 d\rceil}$ |

: Counts of negative partial-transpose eigenvalues. The last two rows are conditional on input (H) of Section 1; the matrix statements behind them are unconditional.

## 2. Results

**Notation.** Fix $d_0\ge3$. On $\C^{d_0}\otimes\C^{d_0}$ let $F$ be the swap, $u=\sum_i|i,i\rangle$, $\Phi=u/\sqrt{d_0}$ and $P=I-|\Phi\rangle\langle\Phi|$, a projection of rank $d_0^2-1$. For $1/d_0<t<1$ let
$$
\omega=\frac{I-tF}{d_0^2-td_0},\qquad p=-\tr(F\omega)=\frac{td_0-1}{d_0-t},\qquad \eta=\frac p{d_0},\qquad b=\frac{d_0p}{1+d_0p},
$$
and let $\pi=(d_0I-F)/(d_0(d_0^2-1))$, the Werner state with $t=1/d_0$. For $n$ copies, Alice holds the first factor of each pair, and $\Gamma$ transposes all of Bob's factors. For Faisal's qutrit state $\tau$ [1, Theorem 2(c)] we have $d_0=3$, $t=543/1579$, $p=25/2097$, $\eta=25/6291$, $b=25/724$ and $\pi=(3I-F)/24$.

**Lemma 1 (one-copy algebra).** (a) $\omega^\Gamma=\frac{1+\eta}{d_0^2-1}P-\eta\,|\Phi\rangle\langle\Phi|$ and $\pi^\Gamma=\frac1{d_0^2-1}P$. (b) $0<b<1$ and $\pi=(1-b)\,\omega+b\,I/d_0^2$. (c) $\omega$ is positive definite.

For $n\ge1$ define
$$
\rho_n=\frac{\pi^{\otimes n}-b^n I/d_0^{2n}}{1-b^n}\quad\text{on }(\C^{d_0})^{\otimes n}\otimes(\C^{d_0})^{\otimes n}.
$$

**Theorem 2 (many negative eigenvalues).** (a) $\rho_n=\sum_{\emptyset\ne S\subseteq\{1,\dots,n\}}w_S\,\omega^{\otimes S}\otimes(I/d_0^2)^{\otimes S^c}$ with $w_S=(1-b)^{|S|}b^{n-|S|}/(1-b^n)>0$ and $\sum_Sw_S=1$. Hence $\rho_n$ is a positive definite state, and Alice and Bob can prepare it from $\omega^{\otimes n}$ by local operations and shared randomness, with probability one. (b) $\rho_n^\Gamma$ has the eigenvalue $-b^n/(d_0^{2n}(1-b^n))$ with multiplicity $d_0^{2n}-(d_0^2-1)^n$ and the positive eigenvalue $\big((d_0^2-1)^{-n}-b^nd_0^{-2n}\big)/(1-b^n)$ with multiplicity $(d_0^2-1)^n$. For the seed $\tau$: $9^n-8^n$ negative and $8^n$ positive eigenvalues, so the fraction of negative eigenvalues is $1-(8/9)^n$.

The total weight of the negative eigenvalues, $b^n\big(1-(1-d_0^{-2})^n\big)/(1-b^n)$, tends to zero. The next theorem keeps most of the negative eigenvalues and makes their weight large. For $1\le k\le n$ let
$$
\sigma_{n,k}=\tfrac12\rho_n+\tfrac12\,\omega^{\otimes k}\otimes\pi^{\otimes(n-k)} .
$$

**Theorem 3 (many negative eigenvalues and large negativity).** $\sigma_{n,k}$ is a state that Alice and Bob can prepare from $\omega^{\otimes n}$ by local operations and shared randomness. Its partial transpose has at least $d_0^{2n}-d_0^{2k}(d_0^2-1)^{n-k}$ negative eigenvalues, exactly $d_0^{2n}-(d_0^2-1)^n$ when $k=1$, and
$$
\big\|\sigma_{n,k}^\Gamma\big\|_1\ \ge\ \frac{1+(1+2\eta)^k}2,\qquad\text{so}\qquad \log_2\big\|\sigma_{n,k}^\Gamma\big\|_1\ \ge\ k\log_2(1+2\eta)-1 .
$$
For $k=1$ the negative eigenvalues have total weight at least $\eta/2$. For $n\ge2$ and $k=\lfloor n/2\rfloor$ the fraction of negative eigenvalues is at least $1-(1-d_0^{-2})^{\lceil n/2\rceil}$ and the logarithmic negativity $\log_2\|\sigma^\Gamma\|_1$ [7] tends to infinity.

**Proposition 4 (every local dimension).** Let $d\ge2$, let $n$ be least with $d_0^n\ge d$, let $\Pi$ be the projection onto a $d$-dimensional subspace of $\C^{d_0^n}$, and let $\rho_{n,d}=(\Pi\otimes\Pi)\rho_n(\Pi\otimes\Pi)/\tr\big((\Pi\otimes\Pi)\rho_n\big)$. Then $\rho_{n,d}$ is a state on $\C^d\otimes\C^d$ obtained from $\rho_n$ by local filtering with positive probability, and $\rho_{n,d}^\Gamma$ has at least $d^2-(d_0^2-1)^n$ negative eigenvalues. The fraction of negative eigenvalues is at least $1-d_0^2(1-d_0^{-2})^n$, which tends to one as $d\to\infty$. For the seed $\tau$ the count is at least $d^2-8^{\lceil\log_3d\rceil}$.

**Proposition 5 (upper bound; Johnston–Kribs [12]).** Let $\rho$ be a state on $\C^{d_A}\otimes\C^{d_B}$ with $\langle\psi|\rho^\Gamma|\psi\rangle\ge0$ for every vector $\psi$ of Schmidt rank at most two. Then $\rho^\Gamma$ has at most $(d_A-2)(d_B-2)$ negative eigenvalues, counted with multiplicity. Every undistillable state satisfies the hypothesis.

**Proposition 6 (rank of exact outputs).** Let $\omega'$ be a positive definite bipartite state that is undistillable. If a separable operation applied to $\omega'^{\otimes m}$, for some $m\ge1$, has an NPT output, then this output has rank at least $9$.

**Theorem 7 (conditional on (H)).** Assume (H1) and (H2) of Section 1. Then, for the seed $\tau$, every state $\rho_n$ ($n\ge1$) and $\sigma_{n,k}$ ($1\le k\le n$), and every $\rho_{n,d}$ with $d^2>8^n$, is NPT, has zero distillable entanglement and zero distillable secret key under two-way LOCC, and has the property that every two-qubit state that a separable operation produces from its copies with nonzero probability is separable. The same holds for any Werner seed $\omega$ with $1/d_0<t<1$ for which (H1) and (H2) hold with $\omega$ in place of $\tau$, with $d^2>(d_0^2-1)^n$ in place of $d^2>8^n$.

**Corollary 8 (conditional on (H)).** Let $N(d)$ be the largest number of negative eigenvalues of $\rho^\Gamma$ over undistillable states $\rho$ on $\C^d\otimes\C^d$. Unconditionally $N(d)\le(d-2)^2$. Under (H), $N(3)=1$, $N(3^n)\ge9^n-8^n$, $N(d)\ge\max\{1,\,d^2-8^{\lceil\log_3d\rceil}\}$ for every $d\ge3$, and $N(d)/d^2\to1$.

**Corollary 9 (other seeds).** Theorems 2 and 3 and Proposition 4 hold for every Werner seed with $1/d_0<t<1$. If (H1) and (H2) are replaced by the same statements for the state $(47\,I-6\,F)/2960$ on $\C^8\otimes\C^8$ of [1, Theorem 2(b)] (proof by hand in [1, Sec. VI]), with $t=6/47$, $p=1/370$, Theorem 7 gives undistillable states on $\C^{8^n}\otimes\C^{8^n}$ with $64^n-63^n$ negative eigenvalues, and the lower bound $N(d)\ge d^2-63^{\lceil\log_8d\rceil}$ of Corollary 8 for $d\ge8$.

**Computational result 10.** The program `verify/check.py` confirms, in exact rational arithmetic, Lemma 1 for six Werner seeds taken from [1]: $\tau$ [1, Theorem 2(c)] ($d_0=3$), $(23I-6F)/344$ [1, Sec. VII] ($d_0=4$), the states of [1, Table I] with $d_0=5,7,8$, and $(47I-6F)/2960$ [1, Theorem 2(b)] ($d_0=8$); the entrywise identity between the mixture of Theorem 2(a) and the closed form of Theorem 2(b) for $(d_0,n)=(3,1),(3,2),(4,1),(4,2),(8,1)$; the eigenvalue formulas, multiplicities and traces of Theorem 2(b) for $n\le30$ and all six seeds; the eigenvalue patterns and inequalities of Theorem 3 for $1\le k\le n\le6$ (for $d_0=3$, $n\le8$); it evaluates $n(d)$ and the bound $d^2-8^{n(d)}$ of Proposition 4 for $d_0=3$ and $3\le d\le3^7$ (an evaluation of the formula, not a count) and lists the $d\le81$ where the bound is positive; and $9^n-8^n\le(3^n-2)^2$ with equality only at $n=1$, for $n\le60$.

**Computational result 11.** The program `verify/spectrum.py` builds $\rho_n$, $\sigma_{n,k}$ and $\rho_{n,d}$ entry by entry from their definitions as mixtures of tensor products, takes the partial transpose by exchanging indices and computes the exact spectra from characteristic polynomials. For the seed $\tau$ it finds that $\rho_n$ is positive definite and that $\rho_n^\Gamma$ has exactly the two eigenvalues of Theorem 2(b), with 1, 17 and 217 negative eigenvalues for $n=1,2,3$; that $\sigma_{n,k}$ satisfies Theorem 3 for $1\le k\le n\le3$; and that the coordinate compressions $\rho_{n,d}^\Gamma$ have 1, 1, 4, 5, 8 and 17 negative eigenvalues for $d=4,\dots,9$ ($n=2$) and 180 for $d=26$ ($n=3$; the bound of Proposition 4 is 164). It also confirms Theorem 2(b) for the seeds $(23I-6F)/344$ ($d_0=4$, $n=2$), $(23I-5F)/550$, $(17I-3F)/812$ and $(47I-6F)/2960$ ($n=1$).

The unbounded logarithmic negativity alone is not new information: the logarithmic negativity of $\omega^{\otimes k}$ is $k\log_2(1+2\eta)$, because the trace norm is multiplicative. But $\omega^{\otimes k}$ has a fraction of negative eigenvalues that tends to $1/2$: its partial transpose $(\omega^\Gamma)^{\otimes k}$ has $\big(d_0^{2k}-(d_0^2-2)^k\big)/2$ negative eigenvalues (the same count appears in [12, Remark 6.2] for the Werner state with $t=2/d_0$). Theorem 3 combines both properties.

A constant fraction is easy to reach. Let $\C^d$ with $d=3m$ split into $m$ orthogonal three-dimensional subspaces, with isometries $V_1,\dots,V_m$ from $\C^3$ onto them. With shared randomness, Alice and Bob choose a pair $(i,j)$ uniformly and apply $V_i$ and $V_j$ to one copy of $\tau$. The partial transpose of the resulting state is a direct sum of $m^2$ blocks $(V_i\otimes\bar V_j)\tau^\Gamma(V_i\otimes\bar V_j)^\dagger/m^2$ on orthogonal subspaces, so it has $m^2=d^2/9$ negative eigenvalues. Plain tensor powers reach a fraction tending to $1/2$, as computed above. The construction of Theorem 2 reaches a fraction tending to one.

## 3. Proofs

| Statement | Uses | Where |
|---|---|---|
| Lemma 1 | $F^\Gamma=|u\rangle\langle u|$ | Section 3 |
| Theorem 2 | Lemma 1 | Section 3 |
| Theorem 3 | Lemma 1, Theorem 2 | Section 3 |
| Proposition 4 | Theorem 2 | Section 3 |
| Proposition 5 | [12, Corollary 5.4]; [6, Sec. II B] | Section 3 |
| Proposition 6 | [6, Sec. II C] | Section 3 |
| Theorem 7 | Theorems 2, 3, Proposition 4, input (H), [1, remark after Proposition 6] | Section 3 |
| Corollary 8 | Theorems 2, 7, Propositions 4, 5, [1, Lemma 1] | Section 3 |
| Corollary 9 | Lemma 1 to Proposition 4, Theorem 7, [1, Theorem 2(b)] | Section 3 |

: Proof map.

*Proof of Lemma 1.* Since $F=\sum_{i,j}|j\rangle\langle i|\otimes|i\rangle\langle j|$, transposing the second factor gives $F^\Gamma=|u\rangle\langle u|=d_0|\Phi\rangle\langle\Phi|$ (as in [1, Sec. III]). So $\omega^\Gamma=(I-td_0|\Phi\rangle\langle\Phi|)/(d_0(d_0-t))$. On $\Phi$ its value is $(1-td_0)/(d_0(d_0-t))=-p/d_0=-\eta$, and on $\Phi^\perp$ it is $1/(d_0(d_0-t))$, which equals $(1+\eta)/(d_0^2-1)$ because $d_0(d_0-t)+td_0-1=d_0^2-1$. For $t=1/d_0$ we get $\eta=0$ and $\pi^\Gamma=P/(d_0^2-1)$. This is (a). Since $p>0$, $0<b<1$. The $F$-coefficients of $(1-b)\omega$ and of $\pi$ are both $-1/(d_0(d_0^2-1))$, because $1-b=(d_0-t)/(t(d_0^2-1))$. The $I$-coefficients are $1/(td_0(d_0^2-1))+b/d_0^2=1/(d_0^2-1)$, because $b=d_0(td_0-1)/(t(d_0^2-1))$. This is (b). The eigenvalues of $I-tF$ are $1-t$ and $1+t$, both positive for $|t|<1$, which gives (c). $\square$

*Proof of Theorem 2.* (a) By Lemma 1(b), $\pi^{\otimes n}=\sum_{S}(1-b)^{|S|}b^{n-|S|}\omega^{\otimes S}\otimes(I/d_0^2)^{\otimes S^c}$, where $S$ runs over all subsets. The term $S=\emptyset$ is $b^nI/d_0^{2n}$, so $\rho_n$ is the stated convex combination; the weights sum to $(1-b^n)/(1-b^n)=1$. The term $S=\{1,\dots,n\}$ is positive definite by Lemma 1(c), and the others are positive semidefinite, so $\rho_n$ is positive definite. To prepare $\rho_n$ from $\omega^{\otimes n}$, the parties draw $S$ with probability $w_S$ from shared randomness, and each party replaces its share of every copy outside $S$ by the maximally mixed state of $\C^{d_0}$; the product $I/d_0\otimes I/d_0=I/d_0^2$ is the replaced pair. No outcome is discarded.

For part (b), the partial transpose on Bob's $n$ factors is the tensor product of the partial transposes of the pairs, so by Lemma 1(a), $\rho_n^\Gamma=\big(P^{\otimes n}/(d_0^2-1)^n-b^nI/d_0^{2n}\big)/(1-b^n)$. The projection $P^{\otimes n}$ has rank $(d_0^2-1)^n$. On its kernel, of dimension $d_0^{2n}-(d_0^2-1)^n$, the operator equals $-b^n/(d_0^{2n}(1-b^n))<0$. On its range it equals $\big((d_0^2-1)^{-n}-b^nd_0^{-2n}\big)/(1-b^n)$, which is positive since $b<1$ and $d_0^2-1<d_0^2$. For $\tau$, $d_0^2=9$. $\square$

*Proof of Theorem 3.* The state $\omega^{\otimes k}\otimes\pi^{\otimes(n-k)}$ is prepared from $\omega^{\otimes n}$ by replacing copies $k+1,\dots,n$ with $\pi$, which is separable [1, Lemma 1, Step 3] and so can be prepared locally with shared randomness. A fair shared coin chooses between this and the preparation of Theorem 2(a).

For each pair choose an orthonormal basis consisting of $\Phi$ and a basis of $\Phi^\perp$, and take the product basis. Label a basis vector by its pattern $s\in\{\Phi,\perp\}^n$; the number of basis vectors with pattern $s$ is $(d_0^2-1)^{\#\{i:s_i=\perp\}}$. By Lemma 1(a), $P^{\otimes n}$, $\omega^\Gamma$ on each pair and $\pi^\Gamma$ on each pair are diagonal in this basis, so both terms of $\sigma_{n,k}^\Gamma$ are diagonal. On pattern $s$:

* $\rho_n^\Gamma$ has the negative value $\lambda_-=-b^n/(d_0^{2n}(1-b^n))$ if some $s_i=\Phi$, and a positive value if all $s_i=\perp$ (Theorem 2(b)).
* $(\omega^\Gamma)^{\otimes k}\otimes(\pi^\Gamma)^{\otimes(n-k)}$ has the value $0$ if $s_i=\Phi$ for some $i>k$; otherwise it has the value $(-\eta)^{j}\big(\frac{1+\eta}{d_0^2-1}\big)^{k-j}(d_0^2-1)^{-(n-k)}$, where $j$ is the number of $i\le k$ with $s_i=\Phi$.

If $s_i=\Phi$ for some $i>k$, the value of $\sigma_{n,k}^\Gamma$ is $\lambda_-/2<0$. These basis vectors number $d_0^{2n}-d_0^{2k}(d_0^2-1)^{n-k}$, which is the first bound. If $s_i=\perp$ for all $i>k$ and $j$ is odd, both terms are negative, since $j\ge1$. For $k=1$ these two cases cover every pattern except the all-$\perp$ pattern, where both terms are positive; this gives the exact count $d_0^{2n}-(d_0^2-1)^n$.

The second term has trace one and trace norm $\|\omega^\Gamma\|_1^k\,\|\pi^\Gamma\|_1^{n-k}=(1+2\eta)^k$, since $\omega^\Gamma$ has trace one and the single negative eigenvalue $-\eta$. So the sum of the absolute values of its negative eigenvalues is $\big((1+2\eta)^k-1\big)/2$. Every basis vector on which it is negative is a basis vector on which $\rho_n^\Gamma$ is negative, so on these vectors the value of $\sigma_{n,k}^\Gamma$ is at most half the value of the second term. Hence the negative eigenvalues of $\sigma_{n,k}^\Gamma$ have total weight $N\ge\big((1+2\eta)^k-1\big)/4$, and $\|\sigma_{n,k}^\Gamma\|_1=1+2N\ge\big(1+(1+2\eta)^k\big)/2\ge(1+2\eta)^k/2$. For $k=1$, $N\ge\eta/2$. The statements for $k=\lfloor n/2\rfloor$ follow, since $n-k=\lceil n/2\rceil$. $\square$

*Proof of Proposition 4.* Let $V$ be the range of $\Pi$. Since $\rho_n$ is positive definite, $\tr\big((\Pi\otimes\Pi)\rho_n\big)>0$; this is the probability that both parties obtain the outcome $\Pi$ of the local measurements $\{\Pi,I-\Pi\}$. For local operators, $\big((A\otimes B)X(A\otimes B)^\dagger\big)^\Gamma=(A\otimes\bar B)X^\Gamma(A\otimes\bar B)^\dagger$, and $\bar\Pi$ is the projection onto $\bar V$. So, up to the positive normalization, $\rho_{n,d}^\Gamma$ is the compression of $\rho_n^\Gamma=c_1P^{\otimes n}-c_2I$ ($c_1,c_2>0$) to $W=V\otimes\bar V$, of dimension $d^2$. The compression of $P^{\otimes n}$ to $W$ is positive semidefinite of rank at most $(d_0^2-1)^n$, so its kernel in $W$ has dimension at least $d^2-(d_0^2-1)^n$. On this kernel the quadratic form of $\rho_{n,d}^\Gamma$ is negative definite, so by the minimax principle $\rho_{n,d}^\Gamma$ has at least that many negative eigenvalues. Since $d>d_0^{n-1}$, $(d_0^2-1)^n/d^2<(d_0^2-1)^n/d_0^{2n-2}=d_0^2(1-d_0^{-2})^n$, and $n\to\infty$ as $d\to\infty$. $\square$

*Proof of Proposition 5.* The hypothesis says that $\rho^\Gamma$ is $2$-block positive in the sense of Johnston and Kribs, and [12, Corollary 5.4] (arXiv v4) states that a $k$-block positive Hermitian operator on $\C^{n}\otimes\C^{m}$ has at most $(n-k)(m-k)$ negative eigenvalues; take $k=2$. For completeness we repeat the argument, which is the one of [12]. Let $E$ be the span of the eigenvectors of $\rho^\Gamma$ with negative eigenvalues. Every nonzero $\psi\in E$ has $\langle\psi|\rho^\Gamma|\psi\rangle<0$, so by hypothesis $\psi$ has Schmidt rank at least three. By Cubitt, Montanaro and Winter [4, Proposition 6] (arXiv v1), a subspace of $\C^{d_A}\otimes\C^{d_B}$ of dimension greater than $(d_A-r+1)(d_B-r+1)$ contains a nonzero vector of Schmidt rank less than $r$. With $r=3$, $\dim E\le(d_A-2)(d_B-2)$. This follows the argument of Rana [2, Theorem 1], with [4] in place of the product-vector bound used there. For the last sentence: by Dür, Cirac, Lewenstein and Bruß [6, Sec. II B], a state is distillable if, for some number $N$ of copies, $\langle\Psi|(\rho^{\otimes N})^{T_A}|\Psi\rangle<0$ for a vector $\Psi$ of Schmidt rank two, and an undistillable state is in particular not distillable with $N=1$. Since $\rho^{T_A}=(\rho^\Gamma)^T$ and complex conjugation preserves Schmidt rank, the hypothesis follows. For $d_A=d_B=3$ the conclusion is contained in [5, Corollary 6]. $\square$

*Proof of Proposition 6.* A separable operation has the form $X\mapsto\sum_i(A_i\otimes B_i)X(A_i\otimes B_i)^\dagger$ with finitely many terms. A sum of operators with positive semidefinite partial transpose has positive semidefinite partial transpose, so if the output is NPT, some term $Y=(A_i\otimes B_i)\omega'^{\otimes m}(A_i\otimes B_i)^\dagger$ is NPT. Normalized, $Y$ is obtained from $\omega'^{\otimes m}$ by local filtering with positive probability, and it is supported on $\operatorname{ran}A_i\otimes\operatorname{ran}B_i$. If $\rk A_i\le2$ or $\rk B_i\le2$, an NPT state on such a support is distillable from one copy [6, Sec. II C]; repeating the filtering on blocks of $m$ copies would then distill $\omega'$, a contradiction. So $\rk A_i,\rk B_i\ge3$. Since $\omega'^{\otimes m}$ is positive definite, $\rk Y=\rk(A_i\otimes B_i)=\rk A_i\cdot\rk B_i\ge9$. Adding the other positive semidefinite terms does not lower the rank. $\square$

Under (H1), $\tau$ is positive definite and undistillable, and so are the states of Theorems 2 and 3 (Theorem 7). By Proposition 6, no NPT state of rank at most eight, in particular none of the rank-five two-qutrit states of [5], is an exact output of a separable operation on finitely many copies of them. Proposition 6 says nothing about limits of such outputs.

*Proof of Theorem 7.* NPT: Theorems 2(b) and 3, and for $\rho_{n,d}$ Proposition 4 with $d^2>8^n$. In each case, Alice and Bob obtain the state $\xi$ from $\tau^{\otimes n}$ by a separable operation applied with positive probability: the preparations of Theorems 2(a) and 3 are LOCC, and the filter of Proposition 4 is one product Kraus operator. Every LOCC operation is a separable operation [11], and compositions of separable operations are separable.

*Separable outputs and distillable entanglement.* Let a separable operation produce a two-qubit state from $\xi^{\otimes m}$ with nonzero probability. Composing it with $m$ independent preparations gives a separable operation on $\tau^{\otimes nm}$ that produces the same two-qubit state with nonzero probability. By (H1) it is separable. A separable two-qubit state has fidelity at most $1/2$ with a Bell state [1, proof of Lemma 3, Step 5]. If $E_D(\xi)>0$, an LOCC protocol on many copies of $\xi$ would output, with nonzero probability, a two-qubit state of Bell fidelity greater than $1/2$ (as in [1, proof of Lemma 3, Step 4]); this contradicts what was just shown. So $E_D(\xi)=0$.

*Secret key.* By (H2), $K_D(\tau)=0$. Copies of $\tau^{\otimes n}$ are copies of $\tau$, so $K_D(\tau^{\otimes n})\le nK_D(\tau)=0$. The remark after [1, Proposition 6] shows that if $\omega'$ can be prepared from a state $\rho'$ by LOCC with positive probability, then $K_D(\rho')=0$ implies $K_D(\omega')=0$: a key protocol for $\omega'$ stays secure when Eve holds a purification of the copies of $\rho'$ and the transcript of the preparation. Its argument uses only $K_D(\rho')=0$. Applied with $\rho'=\tau^{\otimes n}$ and $\omega'=\xi$, it gives $K_D(\xi)=0$. The proof for another seed is the same. $\square$

*Proof of Corollary 8.* The upper bound is Proposition 5. Under (H), $\tau$ itself gives $N(3)\ge1$, so $N(3)=1$; Theorems 2 and 7 give $N(3^n)\ge9^n-8^n$; Proposition 4 and Theorem 7 give $N(d)\ge d^2-8^n$ when this is positive, with $n=\lceil\log_3d\rceil$. Under (H1), the Werner states on $\C^d\otimes\C^d$ with $0<p\le25/2097=p(\tau)$ give $N(d)\ge1$ for every $d\ge3$: [1, Lemma 1] prepares each of them from $\tau$ by LOCC (embedding, twirling and mixing), the argument of Theorem 7 applies, and each has one negative eigenvalue. Finally $8^n/d^2<9(8/9)^n\to0$. $\square$

*Proof of Corollary 9.* Lemma 1 to Proposition 4 were proved for every Werner seed with $1/d_0<t<1$. For $(47I-6F)/2960$ we have $t=6/47$, $d_0=8$ and $p=(48/47-1)/(8-6/47)=1/370$. $\square$

## 4. Verification

From the unpacked archive run, with Python 3.8 or later and assertions enabled (standard library only):

    shasum -a 256 -c SHA256SUMS
    python3 verify/check.py
    python3 verify/spectrum.py
    python3 verify/stress.py

The expected output is

    Lemma 1 holds for 6 Werner seeds.
    Closed form of rho_n agrees entrywise on 9, 81, 16, 256, 64 basis vectors.
    Qutrit seed: 1, 17, 217, 2465 negative eigenvalues for n = 1..4.
    The sigma_(n,k) inequalities hold for all seeds; corner bound 164 at d = 26.
    rho_n^Gamma: 1, 17, 217 negative eigenvalues for n = 1, 2, 3.
    rho_n positive definite; sigma_(3,1)^Gamma: 217 negative eigenvalues.
    Other seeds: 31 (d0=4, n=2); 1 (d0=5, n=1); 1 (d0=7, n=1); 1 (d0=8, n=1).
    Corners d = 4..9: 1, 1, 4, 5, 8, 17 negative eigenvalues.
    Corner d = 26: 180 negative eigenvalues (bound 164).
    Third recomputation (Sylvester inertia) agrees for n = 1, 2.
    Corners d = 4..9 by Sylvester inertia: 1, 1, 4, 5, 8, 17.
    Boundary cases hold; rejected 10 mutations; python -O refused.

On an Apple M5 Max with one process the three programs took about 2, 14 and 4 seconds; the logs record the timings of the archived run.

**What the programs check.** `check.py` evaluates the formulas of Lemma 1 and of the proofs of Theorems 2 and 3, the bound of Proposition 4 and the comparison with Proposition 5 in exact rational arithmetic (Computational result 10). Its entrywise check of Theorem 2 compares two descriptions of the same matrix: the LOCC mixture of Theorem 2(a), and the closed form of Theorem 2(b), whose projection is checked to be idempotent with the stated trace. `spectrum.py` is independent of these formulas (Computational result 11). It builds each matrix from the definitions, splits it into connected components of its nonzero pattern, scales each component to an integer matrix and computes the characteristic polynomial by Berkowitz's division-free algorithm. A real symmetric matrix has only real eigenvalues, so Descartes' rule of signs applied to $p(x+c)$ counts exactly the eigenvalues greater than $c$. Bisection over the integers then finds every eigenvalue; an eigenvalue that is not an integer after scaling makes an assertion fail. The spectra are checked against the trace and the trace of the square. For the compressions, whose eigenvalues are not all rational, only the signs are counted, by the same rule at $c=0$. `stress.py` recomputes the cases $n=1,2$ and the compressions $d=4,\dots,9$ a third way, from dense Kronecker products and Sylvester inertia by exact symmetric elimination with $1\times1$ and $2\times2$ pivots. It checks boundary cases ($\rho_1=\tau$; equality $1=(3-2)^2$ in Proposition 5 at $n=1$; $\pi$ is PPT; the range of $d$ where the bound of Proposition 4 is positive) and rejects 10 mutations: a wrong mixing weight, a wrong seed coefficient, an enlarged $\eta$, a PPT seed, an off-by-one count, a perturbed matrix entry, $\pi$ in place of $\tau$ in $\sigma_{2,1}$, a non-symmetric input, a matrix with irrational eigenvalues, and an overstated corner bound. Every verifier refuses to run under `python -O`.

**What they do not check.** The programs check finite cases; the statements for all $n$ and all $d$ rest on the proofs in Section 3. No program checks input (H), the certificate of [1], or Propositions 5 and 6, which are proofs on paper.

## 5. Scope and limits

* **Conditional statements.** Theorem 7 and the lower bounds in Corollary 8 assume (H1) and (H2), taken from the unrefereed preprint arXiv:2611.34921v2 [1]. They are used exactly in the proofs of Theorem 7 and Corollary 8; Lemma 1, Theorems 2 and 3, Propositions 4, 5 and 6 and the first sentence of Corollary 9 do not use them. We have not rerun the certificate program of [1] and have not refereed its proofs. If (H1) fails for $\tau$, Theorem 7 still applies to any Werner seed for which it holds (Corollary 9).
* **Scope of the counts.** Proposition 4 gives NPT states only when $d^2>8^{\lceil\log_3d\rceil}$: for $d\le81$ exactly when $d\in\{3,9\}$, $23\le d\le27$ or $65\le d\le81$, and for every $d>3^{18}$. For the other $d$ its bound is vacuous, and Corollary 8 uses the single negative eigenvalue of a Werner state. The lower and upper bounds on $N(d)$ differ; we do not know $N(d)$ for any $d\ge4$.
* **Negative weight.** In Theorem 2 the many negative eigenvalues are tiny; their total weight tends to zero. Theorem 3 trades part of the count for weight.
* **Proposition 6** concerns exact outputs of separable operations on finitely many copies. It does not exclude rank-five states as limits of such outputs, and it does not decide [5, Conjecture 9].
* **Sources.** Theorem, proposition and section numbers of [1] are those of arXiv:2611.34921v2; those of [4], [5] and [12] are those of their arXiv versions cited below; the journal versions were not checked. Works [8] and [9] were read only in part (abstract and a search of the source).
* **Review.** The proofs are on paper and have been checked by AI referees only; this preprint has not been peer reviewed.

## 6. AI disclosure

Text and code were produced with substantial help from AI systems; the author directed the work.

## References

1. Islam Faisal. *Bound Entanglement with Negative Partial Transpose Exists in Every Local Dimension at Least Three*. Preprint, version 2, 1 December 2026, unrefereed. [arXiv:2611.34921v2](https://arxiv.org/abs/2611.34921v2).
2. Swapan Rana. *Negative eigenvalues of partial transposition of arbitrary bipartite states*. Phys. Rev. A 87, 054301 (2013). [doi:10.1103/PhysRevA.87.054301](https://doi.org/10.1103/PhysRevA.87.054301); [arXiv:1304.6775v2](https://arxiv.org/abs/1304.6775v2).
3. Nathaniel Johnston. *Non-positive-partial-transpose subspaces can be as large as any entangled subspace*. Phys. Rev. A 87, 064302 (2013). [doi:10.1103/PhysRevA.87.064302](https://doi.org/10.1103/PhysRevA.87.064302); [arXiv:1305.0257v2](https://arxiv.org/abs/1305.0257v2).
4. Toby S. Cubitt, Ashley Montanaro and Andreas Winter. *On the dimension of subspaces with bounded Schmidt rank*. J. Math. Phys. 49, 022107 (2008). [doi:10.1063/1.2862998](https://doi.org/10.1063/1.2862998); [arXiv:0706.0705v1](https://arxiv.org/abs/0706.0705v1).
5. Lin Chen and Dragomir Ž. Đoković. *Non-positive-partial-transpose quantum states of rank four are distillable*. Preprint, [arXiv:1602.04416v1](https://arxiv.org/abs/1602.04416v1); statement numbers are from this version. Published with the title *Distillability of non-positive-partial-transpose bipartite quantum states of rank four*, Phys. Rev. A 94, 052318 (2016), [doi:10.1103/PhysRevA.94.052318](https://doi.org/10.1103/PhysRevA.94.052318).
6. Wolfgang Dür, J. Ignacio Cirac, Maciej Lewenstein and Dagmar Bruß. *Distillability and partial transposition in bipartite systems*. Phys. Rev. A 61, 062313 (2000). [doi:10.1103/PhysRevA.61.062313](https://doi.org/10.1103/PhysRevA.61.062313); [arXiv:quant-ph/9910022v1](https://arxiv.org/abs/quant-ph/9910022v1).
7. Guifré Vidal and Reinhard F. Werner. *Computable measure of entanglement*. Phys. Rev. A 65, 032314 (2002). [doi:10.1103/PhysRevA.65.032314](https://doi.org/10.1103/PhysRevA.65.032314). Preprint version, titled *A computable measure of entanglement*: [arXiv:quant-ph/0102117v1](https://arxiv.org/abs/quant-ph/0102117v1).
8. Nathaniel Johnston and Benjamin Lovitz. *Entangled states that remain undistillable under every global unitary*. Preprint (2026). [arXiv:2612.34897v1](https://arxiv.org/abs/2612.34897v1).
9. Vjosa Blakaj, Karol Horodecki, Szymon Poszwa, Thomas Theurer and Marek Winczewski. *NPT states with zero distillable secret key and the relative entropy of secrecy*. Preprint (2026). [arXiv:2611.37775v2](https://arxiv.org/abs/2611.37775v2).
10. Aditya Reddy Pullagurla. *Faisal's one-copy certificate for NPT bound entanglement: an exact check, a further Werner state in dimension 8, and no covariant certificate in dimensions 3 to 7*. Zenodo (2026). [doi:10.5281/zenodo.24610109](https://doi.org/10.5281/zenodo.24610109).
11. Eric Chitambar, Debbie Leung, Laura Mančinska, Maris Ozols and Andreas Winter. *Everything you always wanted to know about LOCC (but were afraid to ask)*. Commun. Math. Phys. 328, 303–326 (2014). [doi:10.1007/s00220-014-1953-9](https://doi.org/10.1007/s00220-014-1953-9); [arXiv:1210.4583v2](https://arxiv.org/abs/1210.4583v2).
12. Nathaniel Johnston and David W. Kribs. *A family of norms with applications in quantum information theory*. J. Math. Phys. 51, 082202 (2010). [doi:10.1063/1.3459068](https://doi.org/10.1063/1.3459068); [arXiv:0909.3907v4](https://arxiv.org/abs/0909.3907v4); statement numbers are from this version.
