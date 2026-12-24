---
title: "Every sequence of length $4k+8$ in $C_4^3$ has $k$ disjoint nonempty zero-sum subsequences, sharp for all $k\\ge 2$ (Lean 4 verified)"
title-meta: "Every sequence of length 4k+8 in C₄³ has k disjoint nonempty zero-sum subsequences, sharp for all k ≥ 2 (Lean 4 verified)"
author: "Aditya Reddy Pullagurla (decomposition.ai)"
date: "23 December 2026 · DOI: 10.5281/zenodo.25573870 · Preprint, not peer reviewed"
fontsize: 11pt
geometry: margin=1in
colorlinks: true
linkcolor: black
urlcolor: blue
header-includes:
 - \usepackage{microtype}
 - \usepackage{tikz}
 - \usepackage{xurl}
 - \sloppy
 - \setlength{\emergencystretch}{3em}
 - \renewcommand{\setminus}{\mathbin{\backslash}}
 - \newcommand{\D}{\mathsf D}
 - \newcommand{\Z}{\mathbb Z}
 - \newcommand{\supp}{\operatorname{supp}}
---

## Abstract

For a finite abelian group $G$ and $k\ge1$, the generalized Davenport constant $\D_k(G)$ is the least $\ell$ such that every sequence of $\ell$ elements of $G$ contains $k$ pairwise disjoint nonempty zero-sum subsequences. We prove
$$\D_k(C_4^3)=4k+8\qquad\text{for every }k\ge2,$$
so that $\D_0(C_4^3)=8$ and $k_{\D}(C_4^3)=2$ in the notation of Freeze and Schmid. The lower bound is a theorem of Freeze and Schmid. For the upper bound we reduce modulo $2$ and use the Fano plane: a zero-sum sequence of length $4k+9$ without $k+1$ disjoint zero-sum subsequences must meet all seven nonzero classes modulo $2$ an odd number of times, and the halves of the sums of pairs inside these classes must take every nonzero value of $C_2^3$ an odd number of times. This is impossible for $k=2$, and for $k=3$ it forces a configuration that a second Fano-plane lemma breaks. A recursion of Freeze and Schmid gives all $k\ge4$. The upper bound that follows from earlier results is $4k+9$, so the improvement is by exactly one. With a quotient inequality of Delorme, Ordaz and Quiroz (as stated by Freeze and Schmid) and the known values for groups of rank two, we also obtain $\D_k(C_4\oplus C_{4n}\oplus C_{4n})=4(k+1)n+4$ for all $n\ge1$ and $k\ge2$; this is the argument Girard and Schmid used for $C_2\oplus C_{2n}\oplus C_{2n}$. Both theorems and the matching lower bound are verified in standalone Lean 4 (version 4.36.0, no external libraries; the case of general $n$ takes the rank-two value as an explicit hypothesis). Two programs check the finite lemmas exhaustively. This preprint has not been peer reviewed.

## 1. Introduction and prior work

Let $G$ be a finite abelian group. A *sequence* over $G$ is a finite multiset of elements of $G$; $|S|$ is its length and $\sigma(S)$ the sum of its terms. Subsequences $A_1,\dots,A_k$ of $S$ are *disjoint* if together they use each term of $S$ at most once. For $k\ge1$, $\D_k(G)$ is the least $\ell$ such that every sequence over $G$ of length at least $\ell$ has $k$ disjoint nonempty zero-sum subsequences [2, Definition 2.1], and $\D_1(G)=\D(G)$ is the Davenport constant. For $G\cong C_{n_1}\oplus\dots\oplus C_{n_r}$ with $n_1\mid\dots\mid n_r$ put $\D^*(G)=1+\sum_i(n_i-1)$; Olson [5] proved $\D(G)=\D^*(G)$ for $p$-groups (as credited in [8, Section 1]; [2, Section 2] records the equality), so $\D(C_4^3)=10$. The constants $\D_k$ were introduced by Halter-Koch [4] (as stated in [8, Section 1]). Freeze and Schmid [2, Lemma 5.1 and Definition 5.2] showed that $\D_k(G)=\D_0(G)+k\exp(G)$ for all large $k$ and named the least such $k$ as $k_{\D}(G)$.

**Known values.** For groups of rank at most two, $\D_k(G)=\D(G)+(k-1)\exp(G)$ for all $k\ge1$, due to Halter-Koch [4] (as credited in [8, Section 1]; see also [2, Remark 5.3(2)]); in the parametrization of [3, Theorem 2.3], $\D_k(C_m\oplus C_{mn})=m+kmn-1$. In rank three, $\D_k(C_2^3)=2k+3$ for $k\ge2$, due to Delorme, Ordaz and Quiroz [1] as recorded in [2, Remark 5.3(3)]; Girard and Schmid [3, Theorem 3.4] determined $\D_0$ and $k_{\D}$ for $C_2\oplus C_{2m}\oplus C_{2mn}$. Freeze and Schmid [2, Theorem 4.1] proved a lower bound which for $C_4^3$ reads $\D_k(C_4^3)\ge4k+8$ ($k\ge2$).

**The earlier upper bound.** The quotient inequality $\D_k(G)\le\D_{\D_k(H)}(G/H)$ of Delorme, Ordaz and Quiroz [1, Proposition 2.6], as stated in [2, Theorem 3.6], with $H=2C_4^3\cong C_2^3$ and $\D_j(C_2^3)=2j+3$ for $j\ge2$, gives
$$\D_k(C_4^3)\le\D_{2k+3}(C_2^3)=4k+9\qquad(k\ge2).$$
This is also the case $m=q=2$ of Yiu's Lemmas 9.2 and 9.3 [8]; by Lemma 9.3 there, for even $q$ this transfer exceeds the bound of [2, Theorem 4.1] by $\lfloor m/2\rfloor$. Theorem 1 below improves $4k+9$ by exactly one.

**Recent preprints.** In 2026, Yiu posted a computer-assisted proof of $\D_k(C_5^3)=5k+10$ [7, Theorem 1.1(b)] and a proof of $\D_k(C_3^3)=3k+5$ [8, Theorem A], both for $k\ge2$, the latter correcting a value recorded in [2, Remark 5.3(4)]; both preprints are unrefereed. From these values and the quotient inequality, Yiu [8, Theorem 9.5(2)] obtains $\D_k(C_{3^b}^3)=3^bk+\frac52(3^b-1)$ and $\D_k(C_{2\cdot3^b}^3)=2\cdot3^bk+5\cdot3^b-2$ for $b\ge1$ and $k\ge2$, the value of $\D_2(C_n^3)$ for further $n$ [8, Theorem 9.5(3)], and $\D_k(C_{n_1}\oplus C_{n_1s}\oplus C_{n_1s})=(k+1)n_1s+n_1-2+\lfloor n_1/2\rfloor$ for $s\ge1$, $k\ge2$ and $n_1\in\{2,3^b,2\cdot3^b\}$ [8, Theorem 9.6] (the case $n_1=2$ is [3, Theorem 3.4]). Before these, [8, Section 1] lists $C_2^3$, $C_3^3$ and $C_5^3$ as the groups $C_n^3$ with $\D_k$ known in print for all $k\ge2$; $C_4^3$ is not treated in [7] or [8]. Pop, Rad and Ţurcaş [6] determine the Davenport constant $\D(C_{mp^a}\oplus C_{mp^b}\oplus C_{mp^c})$ for $m\in\{2,3,4\}$ and primes $p\nmid m$; they treat $\D=\D_1$ only. Table 1 summarizes.

**This paper.** Theorem 1 determines $\D_k(C_4^3)$ and Theorem 3 the groups $C_4\oplus C_{4n}\oplus C_{4n}$. Theorem 3 follows from Theorem 1 by the quotient argument of Girard and Schmid [3, proof of Theorem 3.4]. In the language of Yiu [8, Section 9], Theorem 1 says that $4$ lies in the set $\mathcal N$ of $n$ with $\D_j(C_n^3)$ equal to the Freeze–Schmid bound for all $j\ge2$, and Theorem 3 is then the case $n_1=4$ of [8, Theorem 9.6]. The lower bound of Theorem 3 is the case $n_1=4$, $n_2=4n$ of Yiu's Lemma 9.1 [8]; Proposition 4 gives it with a different sequence.

**Search for prior work.** On 23 December 2026 we searched arXiv (full text and recent listings for "generalized Davenport constant", "disjoint zero-sum subsequences", "multiwise Davenport", "k-wise Davenport", and Davenport constants of groups of rank three), OpenAlex and Semantic Scholar (works citing [2], [3] and [7]), TheoremSearch, zbMATH Open, Zenodo, GitHub (including pull requests and code of google-deepmind/formal-conjectures), the Hexagon repository, OEIS and the web. Some OpenAlex citation queries were rate limited; the citing works of [2] and [3] were then listed through Semantic Scholar. A Zenodo record found treats only $\D(C_4^3)=10$. The most recent work found, Yiu [8] (19 December 2026), does not treat $C_4^3$. We found no earlier determination of $\D_k(C_4^3)$ for $k\ge2$ or of $\D_k(C_4\oplus C_{4n}\oplus C_{4n})$. This is not a claim of priority.

| Group $G$ | $\D_k(G)$ for $k\ge2$ | Source and status |
|---|---|---|
| $C_2^3$ | $2k+3$ | [1], recorded in [2, Rem. 5.3(3)] |
| $C_2\oplus C_{2m}\oplus C_{2mn}$ | $\D_0$ and $k_{\D}$ determined | Girard–Schmid [3, Thm. 3.4] |
| $C_3^3$ | $3k+5$ | Yiu [8, Thm. A], unrefereed |
| $C_5^3$ | $5k+10$ | Yiu [7, Thm. 1.1(b)], unrefereed, computer-assisted |
| $C_{3^b}^3$, $b\ge1$ | $3^bk+\frac52(3^b-1)$ | Yiu [8, Thm. 9.5(2)], unrefereed |
| $C_{2\cdot3^b}^3$, $b\ge1$ | $2\cdot3^bk+5\cdot3^b-2$ | Yiu [8, Thm. 9.5(2)], unrefereed |
| $C_{n_1}\oplus C_{n_1s}\oplus C_{n_1s}$, $n_1\in\{3^b,2\cdot3^b\}$ | $(k+1)n_1s+n_1-2+\lfloor n_1/2\rfloor$ | Yiu [8, Thm. 9.6], unrefereed |
| $C_4^3$ | $\ge4k+8$ | Freeze–Schmid [2, Thm. 4.1] |
| $C_4^3$ | $\le4k+9$ | [1, Prop. 2.6] as in [2, Thm. 3.6], with $\D_j(C_2^3)$; [8, Lemmas 9.2–9.3] |
| $C_4^3$ | $=4k+8$ | **Theorem 1** (paper and Lean) |
| $C_4\oplus C_{4n}\oplus C_{4n}$, $n\ge1$ | $=4(k+1)n+4$ | **Theorem 3** (paper; Lean for $n=2^a$, and for general $n$ with the rank-two value as hypothesis) |

: Known values of $\D_k$ for groups of rank three related to this paper.

Figure 1 shows the Fano plane on which the proof of the upper bound in Theorem 1 runs.

\begin{figure}[htbp]
\centering
\begin{tikzpicture}[x=1cm,y=1cm]
\input{figures/fig1.tex}
\end{tikzpicture}
\caption{The seven nonzero classes of $C_4^3$ modulo $2$, labelled by their coordinates in $C_2^3$, form the Fano plane; its seven lines are the triples $\{a,b,a+b\}$ (six segments and the circle). Drawn by \texttt{paper/figures/make\_fig1.py}, which checks the lines. One line $L$ is thick, with its points as dots, and the four other points $Q$ are squares; Lemma 8 splits the transversal $X$ as $X_L\cup X_Q$ for each of the seven lines. Schematic: the positions of the points carry no meaning.}
\end{figure}

## 2. Results

**Theorem 1.** *$\D_k(C_4^3)=4k+8$ for every $k\ge2$.*

**Corollary 2.** *$\D_0(C_4^3)=8$ and $k_{\D}(C_4^3)=2$.*

*Proof.* By Theorem 1, $\D_k(C_4^3)=8+4k$ for $k\ge2$, and $\D_1(C_4^3)=\D(C_4^3)=10\ne8+4$ [5]. $\square$

**Theorem 3.** *For all $n\ge1$ and $k\ge2$, $\D_k(C_4\oplus C_{4n}\oplus C_{4n})=4(k+1)n+4$.*

**Proposition 4 (lower bound).** *Let $m\ge2$, $n\ge1$, $k\ge2$, $t=\lfloor m/2\rfloor$, $r=m-2t$, and let $e_1,e_2,e_3$ be a basis of $G=C_m\oplus C_{mn}\oplus C_{mn}$ with $\operatorname{ord}e_1=m$. The sequence*
$$S_{m,n,k}=e_1^{\,m-1}\,e_2^{\,mn-1}\,e_3^{\,mn-1}\,(e_1+e_2)^{t+r}\,(e_1+e_3)^{t}\,(e_2+e_3)^{(k-1)mn-t-r}$$
*has length $(k+1)mn+3t+r-3$ and no $k$ disjoint nonempty zero-sum subsequences. Hence $\D_k(G)\ge(k+1)mn+3\lfloor m/2\rfloor+(m\bmod2)-2$.*

For $n=1$ this is the bound of [2, Theorem 4.1] for $C_m^3$, and the same bound for all $n$ is [8, Lemma 9.1] with $n_1=m$, $n_2=mn$, proved there with a different sequence. For $m=4$ it reads $\D_k(C_4\oplus C_{4n}\oplus C_{4n})\ge4(k+1)n+4$.

**Computational result 5.** *The programs* `verify/check.py` *and* `verify/stress.py` *check exhaustively: Lemma 6 for all zero-sum sequences over $C_2^3$ of length at most $13$ (and, by a second method, at most $11$); Lemma 7 for all $u,h\in C_2^3$ ($8192$ candidate maps); Lemma 9 for all $204$ admissible maps, by enumeration of all $7^7$ maps and, independently, by solving the linear system over $\mathbb F_2$; Proposition 4 for $2\le m\le4$, $1\le n\le2$, $2\le k\le3$; and, for $k=2$, that $S_{4,1,2}$ has no two disjoint nonempty zero-sum subsequences while each of its $64$ one-term extensions has two.*

The proofs are in Section 3. Lemmas 6–11 below are the steps of the upper bound in Theorem 1; Table 2 shows how they fit together.

| Step | Statement | Uses |
|---|---|---|
| Lemma 6 | zero-sum sequences over $C_2^3$: count and extremal structure | — |
| Lemma 7 | no two-valued map on the lines of the Fano plane with the incidence sums | — |
| Lemma 8 | structure of an extremal zero-sum sequence over $C_4^3$ modulo $2$ | Lemmas 6, 7 |
| Lemma 9 | a pair of lines for the case $k=3$ | — |
| Proposition 10 | $\D_2(C_4^3)\le16$, $\D_3(C_4^3)\le20$ | Lemmas 8, 9, $\D(C_4^3)=10$ [5] |
| Lemma 11 | $\eta(C_4^3)\le25$ | — |
| Theorem 1 | all $k\ge2$ | Prop. 10, Lemma 11, [2, Prop. 3.1(3), Thm. 4.1] |
| Theorem 3 | $C_4\oplus C_{4n}\oplus C_{4n}$ | Theorem 1, Prop. 4, [2, Thm. 3.6], [3, Thm. 2.3] |

: Proof map.

## 3. Proofs

Throughout, $\varphi:C_4^3\to C_2^3$ is reduction modulo $2$, with kernel $K=2C_4^3$, and $\iota:C_2^3\to K$ is the isomorphism $\iota(\varphi(x))=2x$. For a sequence $A$ over $C_4^3$ with $\sigma(A)\in K$ we write $\frac12\sigma(A)=\iota^{-1}(\sigma(A))\in C_2^3$. A *block* is a nonempty subsequence. The nonzero elements of $C_2^3$ are the points of the Fano plane, and its lines are the seven triples $\{a,b,a+b\}$; each point lies on three lines, two lines meet in one point, and the seven nonzero elements sum to $0$.

### 3.1 The lower bounds

*Proof of Proposition 4.* The length is $(m-1)+2(mn-1)+(t+r)+t+(k-1)mn-t-r=(k+1)mn+m+t-3=(k+1)mn+3t+r-3$; the last exponent is nonnegative since $mn\ge m\ge t+r$. Every term has coordinates in $\{0,1\}$ in the basis $e_1,e_2,e_3$. For a subsequence $U$ let $w_i(U)$ be the number of terms of $U$ with $i$-th coordinate $1$; then $U$ is zero-sum if and only if $m\mid w_1(U)$, $mn\mid w_2(U)$ and $mn\mid w_3(U)$. We have $w_1(S)=2m-1$, $w_2(S)=kmn-1$ and $w_3(S)=kmn-1-r$.

Suppose $U_1,\dots,U_k$ are disjoint nonempty zero-sum subsequences. Since $\sum_jw_2(U_j)\le kmn-1$ and each $w_2(U_j)$ is a multiple of $mn$, some $U_a$ has $w_2(U_a)=0$; likewise some $U_b$ has $w_3(U_b)=0$. The block $U_a$ uses only $e_1$, $e_3$ and $e_1+e_3$. If it contains no $e_1+e_3$, then $w_1(U_a)\le m-1$ and $w_3(U_a)\le mn-1$ force both to be $0$ and $U_a$ to be empty. So $w_1(U_a)\ge1$ and $w_3(U_a)\ge1$, hence $w_1(U_a)\ge m$ and $w_3(U_a)\ge mn$. In the same way $w_1(U_b)\ge m$ and $w_2(U_b)\ge mn$. Since $w_3(U_a)>0=w_3(U_b)$, $a\ne b$, and $w_1(S)\ge w_1(U_a)+w_1(U_b)\ge2m$, a contradiction. Hence $\D_k(G)\ge|S_{m,n,k}|+1$. $\square$

The lower bound $\D_k(C_4^3)\ge4k+8$ in Theorem 1 is [2, Theorem 4.1] with $r=s=3$, $t=1$: $\D^*(C_4^3)+3\cdot2+0+(k-2)\cdot4=4k+8$. It is also Proposition 4 with $m=4$, $n=1$.

### 3.2 Zero-sum sequences over $C_2^3$ and the Fano plane

**Lemma 6.** *Let $T$ be a zero-sum sequence over $C_2^3$ of length $n$, and let $N(T)$ be the largest number of disjoint nonempty zero-sum subsequences of $T$. Then $N(T)\ge(n-3)/2$. If $n=2k+3$ and $N(T)\le k$, then $0$ does not occur in $T$ and each of the seven nonzero elements occurs an odd number of times.*

*Proof.* Let $m_0$ be the multiplicity of $0$, let $p=\sum_{v\ne0}\lfloor m_v/2\rfloor$, and let $R$ be the set of nonzero $v$ with $m_v$ odd, $r=|R|$, so $n=m_0+2p+r$. Each $0$ and each pair $v,v$ is a zero-sum block, and $\sigma(R)=\sigma(T)=0$. A set of distinct nonzero elements with sum $0$ has size $0$, $3$, $4$ or $7$: size $1$ or $2$ is impossible, and so are $5$ and $6$, because the complementary set of nonzero elements also has sum $0$. If $r\in\{3,4\}$, $R$ is one more zero-sum block; if $r=7$, $R$ splits into a line and its four complementary points, two zero-sum blocks. With $c(0)=0$, $c(3)=c(4)=1$, $c(7)=2$ we get $N(T)\ge m_0+p+c(r)$, and $m_0+p+c(r)\ge(n-3)/2$ in each case, with equality only for $(m_0,r)=(0,7)$. If $n=2k+3$ and $N(T)\le k$, then $m_0+p+c(r)\le(m_0+2p+r-3)/2$, that is $m_0+2c(r)+3\le r$, which holds only for $m_0=0$ and $r=7$. $\square$

**Lemma 7.** *For $u,h\in C_2^3$ there is no map $g$ from the lines of the Fano plane to $\{u,u+h\}$ with $\sum_{L\ni p}g(L)=p+h$ for every point $p$.*

*Proof.* For a point $p$ let $a_p$ be the number of lines $L\ni p$ with $g(L)=u+h$. Then $\sum_{L\ni p}g(L)=3u+a_ph=u+a_ph$, so $p=u+(a_p+1)h\in\{u,u+h\}$ for all seven points $p$, which is impossible. $\square$

**Lemma 8.** *Let $k\ge1$ and let $B$ be a zero-sum sequence over $C_4^3$ of length $4k+9$ without $k+1$ disjoint nonempty zero-sum subsequences. For $v\in C_2^3$ let $F_v$ be the subsequence of terms $x$ with $\varphi(x)=v$.*

1. *$F_0$ is empty and $|F_v|$ is odd for every $v\ne0$.*
2. *Split $B$ into $2k+1$ pairs $P_1,\dots,P_{2k+1}$, each inside one $F_v$, and a transversal $X=(x_v)_{v\ne0}$ with $x_v\in F_v$. Then every nonzero $u\in C_2^3$ occurs an odd number of times among $\frac12\sigma(P_1),\dots,\frac12\sigma(P_{2k+1})$, $\sigma(X)=0$, and $\frac12\sigma(X_L)\ne0$ for every line $L$, where $X_L=(x_v)_{v\in L}$.*

*Proof.* (1) The sequence $\varphi(B)$ is zero-sum of length $2(2k+3)+3$. If the conclusion fails, Lemma 6 (with $2k+3$ in place of $k$) gives $2k+4$ disjoint nonempty subsequences $A_1,\dots,A_{2k+4}$ of $B$ with $\sigma(A_i)\in K$. Let $R$ be the rest of $B$; then $\sigma(R)\in K$. The elements $\frac12\sigma(A_1),\dots,\frac12\sigma(A_{2k+4})$, together with $\frac12\sigma(R)$ if $R$ is nonempty, form a zero-sum sequence over $C_2^3$ of length $2k+4$ or $2k+5$. By Lemma 6 it has at least $k+1$ disjoint nonempty zero-sum subsequences. Each of them gives a union of blocks of $B$ that is nonempty and zero-sum, and these unions are disjoint: $B$ has $k+1$ disjoint nonempty zero-sum subsequences, a contradiction.

(2) By (1), $\sum_{v\ne0}(|F_v|-1)/2=(4k+9-7)/2=2k+1$, so such splittings exist. For a pair $P$ inside $F_v$, $\varphi(\sigma(P))=0$. For each line $L$ let $Q=\{v\ne0\}\setminus L$; both $X_L$ and $X_Q$ have sums in $K$. The sequence
$$\Sigma_L=\Bigl(\tfrac12\sigma(P_1),\dots,\tfrac12\sigma(P_{2k+1}),\tfrac12\sigma(X_L),\tfrac12\sigma(X_Q)\Bigr)$$
over $C_2^3$ has length $2k+3$ and sum $\frac12\sigma(B)=0$, and $k+1$ disjoint zero-sum subsequences of $\Sigma_L$ would give $k+1$ disjoint ones of $B$. By Lemma 6, $0$ does not occur in $\Sigma_L$ and each nonzero value occurs an odd number of times. In particular $\frac12\sigma(X_L)\ne0$.

Suppose some $u\ne0$ occurs an even number of times among the $\frac12\sigma(P_i)$. Then for every line $L$ exactly one of $\frac12\sigma(X_L)$, $\frac12\sigma(X_Q)$ equals $u$, and since they add up to $h:=\frac12\sigma(X)$, we get $g(L):=\frac12\sigma(X_L)\in\{u,u+h\}$. For a point $p$, the three lines through $p$ cover $p$ three times and every other point once, so $\sum_{L\ni p}\sigma(X_L)=\sigma(X)+2x_p$ and $\sum_{L\ni p}g(L)=h+p$, since $\frac12(2x_p)=\varphi(x_p)=p$. This contradicts Lemma 7. So every $u\ne0$ occurs an odd number of times among the $\frac12\sigma(P_i)$. Then for every $u$ the number of $\frac12\sigma(X_L)$, $\frac12\sigma(X_Q)$ equal to $u$ is even, and as both are nonzero, $\frac12\sigma(X_L)=\frac12\sigma(X_Q)$, so $\frac12\sigma(X)=0$ and $\sigma(X)=0$. $\square$

**Lemma 9.** *Let $f$ map the lines of the Fano plane to nonzero points with $\sum_{L\ni p}f(L)=p$ for every point $p$. Then there are lines $L_1\ne L_2$ with $f(L_1)\ne f(L_2)$, $f(L_1)\ne L_1\cap L_2$ and $f(L_2)\ne L_1\cap L_2$.*

*Proof.* Suppose not: for all lines $L_1\ne L_2$, either $f(L_1)=f(L_2)$ or $L_1\cap L_2\in\{f(L_1),f(L_2)\}$.

First, $f(L)\in L$ for every line $L$. Indeed, let $a=f(L)\notin L$ and let $q\in L$, with $M_1,M_2$ the other two lines through $q$. If $f(M_i)\ne a$, then $q=L\cap M_i\in\{a,f(M_i)\}$, and $q\ne a$, so $f(M_i)=q$. So $f(M_i)\in\{a,q\}$, and the identity at $q$, $a+f(M_1)+f(M_2)=q$, leaves exactly one of $f(M_1),f(M_2)$ equal to $a$ and the other equal to $q$. Doing this for two points $q\ne q'$ of $L$ gives lines $M\ni q$ and $M'\ni q'$ with $f(M)=q$, $f(M')=q'$. The point $M\cap M'$ is not on $L$ (otherwise $M$ and $M'$ would both meet $L$ in it, giving $q=q'$), so $M\cap M'\notin\{q,q'\}$ and $f(M)\ne f(M')$, contradicting the assumption.

Now let $p$ be a point and $L,M$ two lines through $p$ with $f(L)\ne p$ and $f(M)\ne p$. If $f(L)\ne f(M)$, the assumption gives $p=L\cap M\in\{f(L),f(M)\}$, which is false. If $f(L)=f(M)$, this point lies on $L$ and on $M$, so it is $p$, which is false. So at most one line through each point $p$ has $f(L)\ne p$, and at least two have $f(L)=p$. Counting pairs $(p,L)$ with $f(L)=p$ gives at least $14$, but each line contributes exactly one, so there are $7$. This contradiction proves the lemma. $\square$

### 3.3 The upper bound in Theorem 1

We use the standard reduction: if $\D_k(C_4^3)>4k+8$, there is a sequence $S$ of length $4k+8$ without $k$ disjoint nonempty zero-sum subsequences. Then $B=S\cdot(-\sigma(S))$ is a zero-sum sequence of length $4k+9$ without $k+1$ of them, since at most one of $k+1$ disjoint subsequences of $B$ contains the added term. So it suffices to show that no such $B$ exists.

**Proposition 10.** *$\D_2(C_4^3)\le16$ and $\D_3(C_4^3)\le20$.*

*Proof.* Let $k\in\{2,3\}$ and let $B$ be as in Lemma 8. By Lemma 8(2), each of the seven nonzero elements occurs at least once among the $2k+1$ values $\frac12\sigma(P_i)$, so $2k+1\ge7$ and $k=3$.

Let $k=3$. Lemma 8(2) holds for every splitting. If some $F_v$ contained two different terms $a\ne b$, two splittings that differ only in the choice of $x_v\in\{a,b\}$ would give transversals with sums differing by $a-b\ne0$, while both sums are $0$. So $F_v=x_v^{|F_v|}$ for each $v\ne0$. A pair inside $F_v$ then has $\frac12\sigma=\frac12(2x_v)=v$, so $v$ occurs $(|F_v|-1)/2$ times among the $\frac12\sigma(P_i)$. This number is odd for each of the seven $v$, and the seven numbers add up to $7$, so each is $1$ and $|F_v|=3$. Hence $B=X^3$, where $X=(x_v)_{v\ne0}$, $\varphi(x_v)=v$ and $\sigma(X)=0$.

Put $f(L)=\frac12\sigma(X_L)$. By Lemma 8(2) $f(L)\ne0$, and as in the proof of Lemma 8, $\sum_{L\ni p}f(L)=\frac12\sigma(X)+p=p$. Lemma 9 gives lines $L_1\ne L_2$ with $f(L_1)\ne f(L_2)$ and $f(L_1),f(L_2)\ne L_1\cap L_2$. Put $U_i=X_{L_i}\cdot x_{f(L_i)}^2$ for $i=1,2$. Then $\sigma(U_i)=\iota(f(L_i))+2x_{f(L_i)}=2\,\iota(f(L_i))=0$. A term $x_w$ is used by $U_1$ and $U_2$ together $[w\in L_1]+[w\in L_2]+2[w=f(L_1)]+2[w=f(L_2)]$ times. This is at most $3$: for $w=f(L_1)$ it is $2+[w\in L_1]+[w\in L_2]\le3$ because $w\ne L_1\cap L_2$, similarly for $w=f(L_2)$, and otherwise it is at most $2$. So $U_1,U_2$ are disjoint subsequences of $X^3$ of length $5$. The rest $C$ of $B$ has length $21-10=11$ and sum $0$. Removing one term $c$ of $C$ leaves $10=\D(C_4^3)$ terms [5], which contain a nonempty zero-sum $U_3$; then $U_4=C\setminus U_3$ contains $c$ and is zero-sum. So $B$ has $4=k+1$ disjoint nonempty zero-sum subsequences, a contradiction. $\square$

**Lemma 11.** *$\eta(C_4^3)\le25$, that is, every sequence of $25$ elements of $C_4^3$ has a nonempty zero-sum subsequence of length at most $4$.*

*Proof.* Among any $8$ elements of $C_2^3$ either $0$ occurs or two are equal, since there are only $7$ nonzero elements. So from any $8$ or more terms of a sequence over $C_4^3$ one can remove a block of length at most $2$ with sum in $K$. Starting from $25$ terms, after removing $j\le8$ such blocks at least $25-2j\ge9$ terms remain, so $9$ disjoint blocks $A_1,\dots,A_9$ of length at most $2$ with $\sigma(A_i)\in K$ exist. Among $\frac12\sigma(A_1),\dots,\frac12\sigma(A_9)$ either $0$ occurs or two are equal, which gives a nonempty zero-sum union of at most two blocks, of length at most $4$. $\square$

The exact value is $\eta(C_4^3)=22$ (the Lean development proves it); the bound $25$ suffices here.

*Proof of Theorem 1.* The lower bound is in Section 3.1, and Proposition 10 gives $\D_2(C_4^3)\le16$ and $\D_3(C_4^3)\le20$. Let $k\ge3$ and suppose $\D_k(C_4^3)\le4k+8$. By [2, Proposition 3.1(3)] with $\ell=\exp(C_4^3)=4$, where $\mathsf s_{\le4}=\eta$, and Lemma 11,
$$\D_{k+1}(C_4^3)\le\max\{\D_k(C_4^3)+4,\ \eta(C_4^3)-1\}\le\max\{4k+12,\ 24\}=4(k+1)+8 .$$
By induction $\D_k(C_4^3)\le4k+8$ for all $k\ge2$. $\square$

### 3.4 Proof of Theorem 3

Let $G=C_4\oplus C_{4n}\oplus C_{4n}$ and $H=4G\cong C_n\oplus C_n$, so $G/H\cong C_4^3$. By [2, Theorem 3.6], $\D_k(G)\le\D_{\D_k(H)}(G/H)$. For $n\ge2$, $\D_k(H)=(k+1)n-1$ by [3, Theorem 2.3] (with $m=n$ and $n=1$ there); for $n=1$, $H$ is trivial and $\D_k(H)=k$, which is the same number. As $j=(k+1)n-1\ge k\ge2$, Theorem 1 gives
$$\D_k(G)\le\D_j(C_4^3)=4j+8=4(k+1)n+4 .$$
Proposition 4 with $m=4$ gives the matching lower bound. $\square$

## 4. Verification

**Formal proof.** The directory `lean/` contains a standalone Lean 4 development (`DavenportC4CubeSolution.lean`, no external libraries) and `Audit.lean`, which restates the main results as `example` declarations so that Lean checks the exact types, and prints their axioms. The definitions follow [2, Definition 2.1] literally: `HasKDisjointZeroSums S k` says that $k$ nonempty zero-sum lists together with a remainder form a permutation of $S$, and `IsDavenportK G k L` says that every sequence of length at least $L$ has $k$ disjoint nonempty zero-sum subsequences and some sequence of length $L-1$ has not. The groups are products of `Fin` types with componentwise addition modulo the orders. The correspondence is:

- Theorem 1: `davenport_k_c4_cube`, which states `IsDavenportK (ZMod3 4 4 4) k (4 * k + 8)` for every $k\ge2$;
- Theorem 3: `davenport_k_c4_pow2` for $n=2^a$ ($a\ge0$), with no hypothesis, and
  `davenport_k_c4_general_n` for all $n\ge1$ under the hypothesis `hrank2` that every sequence of length at least $(k+1)n-1$ over $C_n\oplus C_n$ has $k$ disjoint nonempty zero-sum subsequences, which is the upper half of [3, Theorem 2.3];
- Proposition 4: `davenport_k_lower_general`.

The file also proves $\D(C_4^3)=10$ and $\eta(C_4^3)=22$ (used inside the formal proof) and two upper bounds for $C_{4^a}^3$ and $C_{2\cdot4^a}^3$; these are not claims of this paper. The Lean proofs follow the argument of Section 3, but the intermediate lemmas of the file are not audited against the lemmas of this paper; only the statements listed above are. With elan installed, run `sh lean/check.sh`. It compiles both files with Lean 4.36.0 in a temporary directory and checks that each of the eight main declarations depends only on the axioms `propext`, `Classical.choice` and `Quot.sound`; it ends with

    Lean check finished: 8 declarations, standard axioms only.

Compilation took about 10 seconds on an Apple M5 Max. The sources contain no `sorry`, `admit`, `axiom` or `native_decide`.

**Programs.** With Python 3.8 or later and assertions enabled (standard library only), run `python3 verify/check.py` and `python3 verify/stress.py` from the unpacked archive. They end with

    All finite checks succeeded.
    All stress checks succeeded.

and took about 1 and 30 seconds on an Apple M5 Max. The full expected output is in the archive README and in `logs/`. The two programs share no code: `check.py` uses exact packing searches over multiplicity vectors and enumerates all $7^7$ maps for Lemma 9, while `stress.py` uses the closed form of Lemma 6 against an exact search over subsets, computes all solutions of the incidence system over $\mathbb F_2$ for Lemma 9, and searches all subsets for the boundary case of Theorem 1 at $k=2$. `stress.py` rejects $4$ mutated inputs, and both programs refuse to run under `python3 -O`. The programs check the finite lemmas and small cases only; the general arguments are on paper and in Lean.

## 5. Scope and limits

- The proofs of Theorems 1 and 3 and Proposition 4 are on paper and are formally verified in Lean, for Theorem 3 with $n$ a power of $2$ unconditionally and for general $n$ under the rank-two value of [3, Theorem 2.3], a published theorem. The paper lemmas 6–11 are not individually formalized as stated here.
- Cited results: [2, Proposition 3.1(3), Theorem 3.6, Theorem 4.1], [3, Theorem 2.3] and Olson's theorem [5], which we cite through [8, Section 1] and [2, Section 2] without having read [5]. Halter-Koch [4] is cited for history only and was not read. We did not read [1]. The preprints [7] and [8] are cited only for context and are not used in any proof.
- Scope: only the groups $C_4^3$ and $C_4\oplus C_{4n}\oplus C_{4n}$. For $C_8^3$, Proposition 4 and [2, Theorem 4.1] give $\D_k(C_8^3)\ge8k+18$; we do not determine $\D_k(C_8^3)$.
- The paper was checked by AI referees, not by peer review.

## 6. AI disclosure

Text and code were produced with substantial help from AI systems; the author directed the work.

## References

1. C. Delorme, O. Ordaz and D. Quiroz, Some remarks on Davenport constant, *Discrete Math.* **237** (2001), 119–128. doi:10.1016/S0012-365X(00)00365-4. (Not read; cited through [2, Theorem 3.6 and Remark 5.3].)
2. M. Freeze and W. A. Schmid, Remarks on a generalization of the Davenport constant, *Discrete Math.* **310** (2010), 3373–3389. doi:10.1016/j.disc.2010.07.028. arXiv:0905.4248v2.
3. B. Girard and W. A. Schmid, Direct zero-sum problems for certain groups of rank three, *J. Number Theory* **197** (2019), 297–316. doi:10.1016/j.jnt.2018.08.016. arXiv:1806.07636v2.
4. F. Halter-Koch, A generalization of Davenport's constant and its arithmetical applications, *Colloq. Math.* **63** (1992), 203–210. doi:10.4064/cm-63-2-203-210. (Not read; cited through [8, Section 1].)
5. J. E. Olson, A combinatorial problem on finite abelian groups, I, *J. Number Theory* **1** (1969), 8–10. doi:10.1016/0022-314X(69)90021-3. (Not read; cited through [8, Section 1].)
6. C. G. Pop, G. C. Rad and G. C. Ţurcaş, Integral zero-sum incidence identities and Davenport constants in rank three, preprint (2026). arXiv:2611.20197v1.
7. S. C. Yiu, The fourth generalized Davenport constant of $C_5^3$, preprint (2026), not peer reviewed. arXiv:2609.04950v1.
8. S. C. Yiu, Generalized Davenport constants of $C_3^3$, $C_{p^a}^3$ and related groups of rank three, preprint (2026), not peer reviewed. arXiv:2612.32250v1.
