---
title: "Weight-enumerator bounds giving unique subset sums for prime-field matrices of large dual distance, with a first-moment method for odd-cycle strong powers (computer-assisted)"
author: "Aditya Reddy Pullagurla (decomposition.ai)"
date: "23 December 2026 · DOI: 10.5281/zenodo.25567104 · Preprint, not peer reviewed"
fontsize: 11pt
geometry: margin=1in
colorlinks: true
linkcolor: black
urlcolor: blue
header-includes:
 - \usepackage{microtype}
 - \usepackage{tikz}
 - \setlength{\emergencystretch}{3em}
 - \newcommand{\F}{\mathbb F}
 - \newcommand{\wt}{\mathrm{wt}}
 - \newcommand{\dmin}{d_{\min}}
 - \newcommand{\GL}{\mathrm{GL}}
---

## Abstract

For a prime $p$ and $M\in\GL_n(\F_p)$ with rows $a_1,\dots,a_n$, consider the codes $K^\perp(M)=\{(x,Mx)\}$ and $K(M)=\{(-M^{\top}v,v)\}$ in $\F_p^{2n}$, and the element $P(M)=\prod_i(1-g^{e_i})\prod_i(1-g^{a_i})$ of the group ring $\F_p[\F_p^n]$. Nagy and Pach showed that $P(M)\ne0$ implies the Alon–Jaeger–Tarsi property for $M$ when $p>3$, and an earlier record of ours showed that $W_{K(M)}(1/(p-1))<2$ forces a unique subset sum, hence $P(M)\neq 0$. We bound this weight-enumerator value from above. **Theorem 4:** every $[2n,n]_p$ code $K$ with dual distance at least $p$ satisfies $W_K(1/(p-1))<2$ when $p\ge5$ and either $n\in\{p,p+1\}$ and $\dmin(K)\ge3$, or $p\le n\le\lfloor 3p/2\rfloor$ and $\dmin(K)\ge p$. The proof uses a degree-$(p-1)$ binomial majorant and the MacWilliams identities. Exact Delsarte–Krawtchouk dual certificates reach $n=8$ for $p=5$ and $n=12$ for $p=7$ under stronger distance hypotheses, and all $31$ monomial classes of $[12,6,6]_5$ codes satisfy the criterion. We also give a short proof, by a splitting lemma in the group ring, that a minimal-dimension matrix with $P(M)=0$ has $\dmin(K^\perp(M))\ge p$. Together these recover $P(M)\neq0$ for $n\le p+1$; this is much weaker than what follows from Yu's permanent-rank theorem ($n<2^{p-2}$), an unrefereed preprint of Zeng, Liu and Ratnavelu claims a proof of the conjecture for every $n\le2^{p-2}$, and we claim no new case of the Alon–Jaeger–Tarsi conjecture. A second part treats independent sets in strong powers of odd cycles: an exact first-moment identity over monomial scalings of a linear code, a parity version of Markov's inequality, and a lower bound $W_C(x)\ge W_{\mathrm{MDS}}(x)$ of a known type, which we expect is contained in the undetected-error literature [AG97, AB99], with an exhaustive check that $1008$ of the $1296$ scalings of a $[5,2,4]_7$ code meet the parity bound $7/9$ exactly. None of the explicit independent sets improves a known lower bound. Two independent exact programs (Python and C++) check every finite claim, and a stress file rejects 18 corrupted certificate sets.

## 1. Introduction and prior work

**The Alon–Jaeger–Tarsi setting.** The Alon–Jaeger–Tarsi conjecture, as stated by Nagy and Pach [NP21, Conjecture 1] and by Yu [Yu99, Conjecture 2.1], asserts that for every field $\F$ with $|\F|\ge4$ and every nonsingular matrix $M$ over $\F$ there is a vector $x$ such that $x$ and $Mx$ have only nonzero entries. Alon and Tarsi proved it when $|\F|\ge4$ is a proper prime power (as stated in [NP21, §1] and [Yu99, §2]). For $\F=\F_p$ Yu proved it for $n<2^{p-2}$ [Yu99, Proposition 2.4], from the bound $\mathrm{perrank}(A_1\mid\cdots\mid A_l)\ge(1-2^{-l})n$ for the juxtaposition of nonsingular $n\times n$ matrices $A_1,\dots,A_l$ [Yu99, Theorem 2.3], with $l=p-2$ copies of $M$. Zeng, Liu and Ratnavelu [ZLR26], in an unrefereed preprint, claim a proof for every $n\le2^{p-2}$ when $p\ge5$ (we read the abstract). Nagy and Pach proved it for every prime $61<p\ne79$ [NP21, Theorem A], using group-ring identities. Their Proposition 1 [NP21] shows that if $M$ violates the conjecture over $\F_p$ ($p>3$), then
$$P(M):=\prod_{i=1}^n(1-g^{e_i})\prod_{i=1}^n(1-g^{a_i})=0\quad\text{in }\F_p[\F_p^n],$$
where $a_1,\dots,a_n$ are the rows of $M$. In a later note they formulate a conjecture about two group-ring identities that would imply the conjecture [NP26].

**Codes and unique sums.** Attach to $M$ the two dual $[2n,n]_p$ codes $K^\perp(M)=\{(x,Mx)\}$ and $K(M)=\{(-M^\top v,v)\}$. In an earlier record [P26b, Theorem 4] we proved that a minimal-dimension matrix with $P(M)=0$ has $\dmin(K^\perp(M))\ge p$, and that $W_{K(M)}(1/(p-1))<2$ implies that some rescaled subset-sum multiset $S(\lambda)+T(\mu)$ (defined in §2) has an element of multiplicity one, which in turn gives $P(M)\ne0$. The present paper supplies upper bounds on $W_K(1/(p-1))$.

**Results.** Theorem 4 bounds $W_K(1/(p-1))$ by $U(p,n,d)$, an explicit expression, for every $[2n,n]_p$ code with $\dmin(K^\perp)\ge p$ and $\dmin(K)\ge d$, and shows $U<2$ in three regimes valid for all primes $p\ge5$. Figure 1 shows the majorant behind it. Theorem 6 gives seven exact Delsarte–Krawtchouk certificates, of the linear-programming type surveyed in [DL98], and checks all $[12,6,6]_5$ codes. Lemma 2 is a splitting lemma for products $\prod(1-g^{v})$; it gives a short proof of the bound $\dmin(K^\perp)\ge p$ of [P26b] (Lemma 1). Theorem 7 shows that $P_{k_1,k_2}(M)$ and $P_{k_1,k_2}(M^\top)$ coincide when $k_1+k_2=p-1$, and gives small examples where transpose symmetry fails for the Alon–Jaeger–Tarsi property and for supports below that degree.

What this does **not** give: Lemma 1, Theorem 4 and Proposition 3 together exclude $P(M)=0$ only for $n\le p+1$ (Corollary 5). The leading form of $P(M)$ in the truncated polynomial ring is nonzero whenever $M$ with $p-2$ repeated copies has full permanent rank, so Yu's Theorem 2.3 already excludes $P(M)=0$ for $n<2^{p-2}$ (Remark after Corollary 5), and the conjecture itself is known for $n<2^{p-2}$ [Yu99], while an unrefereed preprint [ZLR26] claims a proof for every $n\le2^{p-2}$. The certificates of Theorem 6 at $n=7,8$ ($p=5$) and $n=12$ ($p=7$) need distance hypotheses that Lemma 1 does not supply. The value of the coding bounds lies in the stronger conclusion (a unique sum, not only non-vanishing) and in the method; we do not claim new cases of the conjecture.

**Strong powers of odd cycles.** For $1\le t\le(p-1)/2$ let $C_p^t$ be the graph on $\F_p$ with $u\sim v$ iff $u-v\in\{\pm1,\dots,\pm t\}$, and let $(C_p^t)^{\boxtimes d}$ be its $d$-th strong power. A coset union of a linear code is a standard source of independent sets. Theorem 8 is an exact first-moment identity over monomial scalings, with a parity version of Markov's inequality and a zonotope reformulation. Proposition 9 is the lower bound $W_C(x)\ge W_{\mathrm{MDS}}(x)$ for linear codes. Since the probability of undetected error of a code on the $p$-ary symmetric channel with symbol error probability $\varepsilon$ equals $(1-\varepsilon)^d(W_C(x)-1)$ with $x=\varepsilon/((p-1)(1-\varepsilon))$, Proposition 9 is a lower bound on that probability. Abdel-Ghaffar [AG97] proved a lower bound on the undetected-error probability of $q$-ary codes in terms of $q$, the length and the size, and Ashikhmin and Barg [AB99] studied binomial-moment lower bounds; we have read only their abstracts, expect that Proposition 9 is contained in this literature, and make no novelty claim for it. Theorem 10 records an exhaustive computation (Markov's parity bound is attained with equality for a $[5,2,4]_7$ code) and eleven coset unions. Table 4 compares them with explicit product sets and with the bound $\alpha(C_7^{\boxtimes5})\ge367$ of Polak and Schrijver [PS19]: none is new.

**Search for prior work.** On 23 December 2026 we searched arXiv, OpenAlex (with Crossref and Semantic Scholar fallbacks), TheoremSearch, zbMATH Open, Zenodo and GitHub (repositories, pull requests and issues) for unique sums and weight enumerators in the Alon–Jaeger–Tarsi setting, group-ring identities, Krawtchouk bounds with dual distance, MDS codes and undetected error, and independent sets of strong powers of odd cycles from linear codes, and for works citing [NP21], [AG97] and [Yu99]. Some channels failed and are listed in the search log in the archive; we repeated the arXiv searches by hand. We found no earlier statement of Theorems 4 or 6 or of Lemma 2. This is not a claim of priority. Table 1 places the results among the cited ones.

\begin{figure}[htbp]
\centering
\begin{tikzpicture}
\input{figures/fig1.tex}
\end{tikzpicture}
\caption{The binomial majorant of Theorem 4 for $(p,n,d)=(5,5,3)$, drawn on a logarithmic scale from exact values (\texttt{paper/figures/make\_fig1.py}). $F^*_{5,5,3}$ has degree $4=p-1$ and lies on or above $4^{-w}$ for every $w\ge d=3$; for $1\le w<d$ the code has no words, so the majorant may lie below there. Its average against the weight distribution is computed exactly by the MacWilliams identities, giving $W_K(1/4)\le U(5,5,3)=6413/4096$.}
\end{figure}

Table 1. Known results and this paper. Statement numbers were read in the sources ([Yu99] in DIMACS TR 98-42, [NP21] in arXiv v1, [P26b] in its Zenodo version).

| Source | Setting | Statement |
|:----------------------|:-------------------|:-------------------------------------------|
| Yu [Yu99, Thm. 2.3, Prop. 2.4] | $\F_p$, $n<2^{p-2}$ | permanent rank of $p-2$ copies of $M$ is $n$; Alon–Jaeger–Tarsi holds |
| Zeng–Liu–Ratnavelu [ZLR26] (unrefereed; abstract read) | $\F_p$, $p\ge5$, $n\le2^{p-2}$ | Alon–Jaeger–Tarsi holds (claimed) |
| Nagy–Pach [NP21, Thm. A] | $61<p\ne79$, all $n$ | Alon–Jaeger–Tarsi holds |
| Nagy–Pach [NP21, Prop. 1] | $p>3$ | Alon–Jaeger–Tarsi fails for $M$ $\Rightarrow$ $P(M)=0$ |
| [P26b, Thm. 4] | $p\ge3$ | minimal $P(M)=0$ $\Rightarrow$ $\dmin(K^\perp)\ge p$; $W_K(\tfrac{1}{p-1})<2\Rightarrow$ unique sum |
| This paper, Lemma 2, Lemma 1 | $p\ge3$ | splitting lemma; new proof of $\dmin(K^\perp)\ge p$ |
| This paper, Theorem 4 | $p\ge5$, $\dmin(K^\perp)\ge p$ | $W_K(\tfrac1{p-1})<2$ for $n\in\{p,p+1\}$, $\dmin(K)\ge3$, and for $p\le n\le\lfloor\tfrac{3p}2\rfloor$, $\dmin(K)\ge p$ |
| This paper, Theorem 6 | $p\in\{5,7\}$; $[12,6,6]_5$ | seven exact dual certificates; all $31$ classes |
| Abdel-Ghaffar [AG97] | $q$-ary codes | lower bound on undetected-error probability (abstract read) |
| This paper, Proposition 9 | linear $[d,d-m]_p$ codes | $W_C(x)\ge W_{\mathrm{MDS}}(x)$, equality iff MDS (no novelty claim) |
| Polak–Schrijver [PS19] | $C_7^{\boxtimes5}$ | $\alpha\ge367$ |
| This paper, Theorem 10 | eleven strong powers | coset unions; none exceeds a known bound |

## 2. Notation

Throughout $p$ is an odd prime, $\F_p[\F_p^n]$ is the group ring with basis $\{g^v:v\in\F_p^n\}$, and $e_1,\dots,e_n$ is the standard basis. For a code $C\subseteq\F_p^N$ let $A_w$ be the number of words of Hamming weight $w$ and $W_C(z)=\sum_wA_wz^w$. For $M\in\GL_n(\F_p)$ with rows $a_1,\dots,a_n$ set
$$K^\perp(M):=\{(x,Mx):x\in\F_p^n\},\qquad K(M):=\{(-M^\top v,v):v\in\F_p^n\},$$
two mutually dual $[2n,n]_p$ codes. For $\lambda,\mu\in(\F_p^*)^n$ let $S(\lambda)+T(\mu)$ be the multiset of the $4^n$ sums $\sum_{i\in I}\lambda_ie_i+\sum_{j\in J}\mu_ja_j$ ($I,J\subseteq[n]$), let $r_{\lambda,\mu}(w)$ be the multiplicity of $w\in\F_p^n$, and $E(\lambda,\mu)=\sum_wr_{\lambda,\mu}(w)^2$. We say $M$ has the **unique-sum property** if $r_{\lambda,\mu}(w)=1$ for some $\lambda,\mu,w$. For integers $k_1,k_2\ge0$ put $P_{k_1,k_2}(M)=\prod_i(1-g^{e_i})^{k_1}\prod_i(1-g^{a_i})^{k_2}$ and $P(M)=P_{1,1}(M)$. We call $M$ a **minimal zero** if $P(M)=0$ and $P(B)\ne0$ for every $B\in\GL_{n-1}(\F_p)$. The Krawtchouk polynomials are $K_w(k;N,p)=\sum_j(-1)^j(p-1)^{w-j}\binom kj\binom{N-k}{w-j}$; for a linear code $C$ of dimension $k$ with dual distribution $B$, the MacWilliams identities read $\sum_kB_kK_w(k;N,p)=|C^\perp|\,A_w$ [Mac63].

## 3. Results

**Lemma 1 (distances of a minimal zero).** Let $M\in\GL_n(\F_p)$ be a minimal zero, $p\ge3$. Then (a) $\dmin(K(M))\ge3$; (b) $\dmin(K^\perp(M))\ge p$; (c) if $p\ge5$, then $n\ge p$.

Part (b) is [P26b, Theorem 4(a)], stated there for a matrix of least dimension with $P(M)=0$; its proof, by rescaling and a count of residues, uses only that $P(B)\ne0$ for $B\in\GL_{n-1}(\F_p)$. We give a proof through the following lemma.

**Lemma 2 (splitting lemma).** Let $\varphi:\F_p^n\to\F_p$ be a nonzero linear form, $H=\ker\varphi$, and $v_1,\dots,v_k\in\F_p^n$. If the number $w$ of indices with $\varphi(v_i)\ne0$ satisfies $1\le w\le p-1$, then
$$\prod_{i=1}^k(1-g^{v_i})=0\iff\prod_{i:\,v_i\in H}(1-g^{v_i})=0\qquad\text{in }\F_p[\F_p^n].$$
The hypothesis $w\le p-1$ cannot be dropped: $(1-g^{e_1})^{p}=0$ while $(1-g^{e_1})^{p-1}\neq0$.

**Proposition 3 (energy criterion, [P26b, Theorem 4(c)]).** (a) $\mathbb E_{\lambda,\mu}[E(\lambda,\mu)]=4^n\,W_{K(M)}\big(\tfrac1{p-1}\big)=4^n\big(\tfrac4p\big)^nW_{K^\perp(M)}\big(\tfrac{p-2}{2(p-1)}\big)$ for uniform $(\lambda,\mu)\in(\F_p^*)^{2n}$; hence $W_{K(M)}(1/(p-1))<2$ implies the unique-sum property. (b) The unique-sum property implies $P(M)\ne0$, and for $p>3$ this implies the Alon–Jaeger–Tarsi property for $M$ [NP21, Proposition 1].

**Theorem 4 (binomial majorant).** Let $p\ge5$, $n\ge p$, $3\le d\le p$ with $2n-p+2>d$, and let $K$ be a $[2n,n]_p$ code with $\dmin(K^\perp)\ge p$ and $\dmin(K)\ge d$. Put
$$F^*_{p,n,d}(w)=\frac{1}{(p-1)^d}\frac{\binom{2n-w}{p-1}}{\binom{2n-d}{p-1}}+\frac1{(p-1)^{2n-p+2}},$$
$$U(p,n,d)=1+\frac{p^{n-p+1}-1}{(p-1)^d}\frac{\binom{2n}{p-1}}{\binom{2n-d}{p-1}}+\frac{p^n-1}{(p-1)^{2n-p+2}}.$$
If $(p-1)^{2n-p+1-d}\ge\binom{2n-d}{p-1}$ or $n=d=p$, then $F^*_{p,n,d}(w)\ge(p-1)^{-w}$ for all integers $d\le w\le 2n$ and $W_K(1/(p-1))\le U(p,n,d)$. Moreover $W_K(1/(p-1))<2$ in each of the regimes

- (a) $n=p$, $d=3$: $U(p,p,3)<1+\frac{47}{4(p-1)^2}$, for every prime $p\ge5$;
- (b) $n=p+1$, $d=3$: $U(p,p+1,3)<1+\frac{8}{p-1}+\frac{12}{(p-1)^2}+\frac{4}{(p-1)^3}<2$ for every prime $p\ge11$; for $p=5$ and $p=7$ the exact Newton majorants of degree $p-1$ in §4 give $W_K(1/4)\le1029269/524288$ and $W_K(1/6)\le523669504331/323252176896$;
- (c) $p\le n\le\lfloor3p/2\rfloor$, $d=p$: $U(p,n,p)<2$ for every prime $p\ge5$.

Table 3 lists the values for the seventeen primes $p\le79$ for which the Alon–Jaeger–Tarsi conjecture is open over $\F_p$ for general $n$ by [NP21, Theorem A], [Yu99] and [ZLR26], and the largest $n_{\max}(p)$ such that the binomial majorant gives $U(p,n',p)<2$ for every $p\le n'\le n_{\max}(p)$ (at $n_{\max}(p)+1$ it does not).

**Corollary 5 (known).** For every prime $p\ge5$ and $n\le p+1$, $P(M)\ne0$ for all $M\in\GL_n(\F_p)$.

*Remark.* Corollary 5 is weaker than what follows from [Yu99, Theorem 2.3]. Write $t_j=1-g^{e_j}$, so that $\F_p[\F_p^n]=\F_p[t_1,\dots,t_n]/(t_1^p,\dots,t_n^p)$, graded by degree. The degree-$2n$ component of $P(M)$ is $t_1\cdots t_n\prod_i\big(\sum_jM_{ij}t_j\big)$. If $M$ with $p-2$ copies has full permanent rank, some product $\prod_i(\sum_jM_{ij}t_j)$ has a monomial with all exponents at most $p-2$ and coefficient a nonzero permanent divided by a product of factorials below $p$; multiplied by $t_1\cdots t_n$ it survives modulo $(t_j^p)$. So $P(M)\ne0$ for $n<2^{p-2}$. We include Corollary 5 only to show how Lemma 1, Proposition 3 and Theorem 4 combine.

**Theorem 6 (exact certificates; computer-assisted).** (a) For each $(p,n,d_\perp,d)$ in Table 2 there is an explicit rational vector $\lambda\in\mathbb Q^{2n+1}$ with $\lambda_w\le0$ for $w\ge d$ and $\sum_w\lambda_wK_w(k;2n,p)\ge(4/p)^n\big(\tfrac{p-2}{2(p-1)}\big)^k$ for $k\ge d_\perp$, and every $[2n,n]_p$ code $K$ with $\dmin(K^\perp)\ge d_\perp$ and $\dmin(K)\ge d$ satisfies $W_K(1/(p-1))\le$ the value in Table 2, which is below $2$.
(b) Every $[12,6,6]_5$ code $C$ satisfies $W_{C^\perp}(1/4)\in[625403/524288,\,2508173/2097152]$ and $W_C(1/4)<2$. Consequently every $M\in\GL_6(\F_5)$ for which $\{(x,Mx)\}$ has minimum distance $6$ has the unique-sum property. Part (b) uses the classification of $[12,6,\ge6]_5$ codes into $31$ monomial classes in [P26a, §4].

Table 2. Exact upper bounds on $W_K(1/(p-1))$ from Delsarte–Krawtchouk dual certificates (Theorem 6(a); for the linear-programming method see [DL98]).

| $(p,n,d_\perp,d)$ | numerator | denominator | decimal |
|---|---:|---:|---:|
| $(5,5,5,3)$ | 353789 | 262144 | 1.349598 |
| $(5,6,5,3)$ | 1875559 | 1048576 | 1.788672 |
| $(5,7,5,4)$ | 621461131 | 335544320 | 1.852098 |
| $(5,8,5,5)$ | 250270379 | 134217728 | 1.864660 |
| $(7,7,7,3)$ | 785531381 | 725594112 | 1.082604 |
| $(7,8,7,3)$ | 42572241871 | 29386561536 | 1.448698 |
| $(7,12,7,7)$ | 931277016362365549 | 691013945171902464 | 1.347696 |

Table 3. Values of the bound of Theorem 4, as decimals of exact rationals: (a) $U(p,p,3)$; (b) $U(p,p+1,3)$, where $^*$ marks the Newton majorant of §4 (for $(5,6)$ and $(7,8)$ Table 2 gives $1.788672$ and $1.448698$); (c) $U(p,\lfloor 3p/2\rfloor,p)-1$; then $n_{\max}(p)$ and $U(p,n_{\max}(p),p)$.

| $p$ | (a) | (b) | (c) | $n_{\max}$ | $U(p,n_{\max},p)$ |
|---:|---:|---:|---:|---:|---:|
| 5 | 1.565674 | 1.963175$^*$ | $9.81\cdot 10^{-1}$ | 7 | 1.980649 |
| 7 | 1.262275 | 1.620003$^*$ | $1.94\cdot 10^{-1}$ | 11 | 1.895102 |
| 11 | 1.098531 | 1.670391 | $3.24\cdot 10^{-3}$ | 18 | 1.166691 |
| 13 | 1.069261 | 1.570525 | $3.05\cdot 10^{-4}$ | 22 | 1.192565 |
| 17 | 1.039594 | 1.441105 | $1.70\cdot 10^{-6}$ | 30 | 1.321852 |
| 19 | 1.031461 | 1.396529 | $1.04\cdot 10^{-7}$ | 34 | 1.448931 |
| 23 | 1.021239 | 1.330139 | $2.84\cdot 10^{-10}$ | 42 | 1.966948 |
| 29 | 1.013223 | 1.264130 | $2.09\cdot 10^{-14}$ | 53 | 1.165896 |
| 31 | 1.011543 | 1.247664 | $7.54\cdot 10^{-16}$ | 57 | 1.248819 |
| 37 | 1.008056 | 1.208691 | $2.41\cdot 10^{-20}$ | 69 | 1.925788 |
| 41 | 1.006542 | 1.188900 | $1.83\cdot 10^{-23}$ | 76 | 1.076109 |
| 43 | 1.005940 | 1.180353 | $4.68\cdot 10^{-25}$ | 80 | 1.117679 |
| 47 | 1.004961 | 1.165393 | $2.65\cdot 10^{-28}$ | 88 | 1.290808 |
| 53 | 1.003891 | 1.147101 | $2.59\cdot 10^{-33}$ | 99 | 1.030014 |
| 59 | 1.003134 | 1.132458 | $1.79\cdot 10^{-38}$ | 111 | 1.119534 |
| 61 | 1.002930 | 1.128206 | $3.17\cdot 10^{-40}$ | 115 | 1.192357 |
| 79 | 1.001740 | 1.099474 | $1.39\cdot 10^{-56}$ | 150 | 1.297137 |

**Theorem 7 (transposes).** (a) Let $p\ge3$, $M\in\GL_n(\F_p)$ and $k_1,k_2\ge0$ with $k_1+k_2=p-1$. Then
$$P_{k_1,k_2}(M)=\frac{\mathrm{per}(J_{k_2}\otimes M)}{(k_2!)^n}\sum_{h\in\F_p^n}g^h,$$
where $J_{k_2}$ is the $k_2\times k_2$ all-ones matrix; in particular $P_{k_1,k_2}(M)=P_{k_1,k_2}(M^\top)$. (b) (Computational.) Over $\F_3$, $M=\begin{pmatrix}0&2&1\\2&0&2\\2&0&1\end{pmatrix}$ is invertible, no $x\in(\F_3^*)^3$ has $Mx\in(\F_3^*)^3$, while $M^\top(1,1,1)^\top=(1,2,1)^\top$; both $P(M)$ and $P(M^\top)$ vanish. Over $\F_5$, $M=\begin{pmatrix}0&1\\2&1\end{pmatrix}$ has $|\mathrm{supp}\,P_{1,1}(M)|=12\ne11=|\mathrm{supp}\,P_{1,1}(M^\top)|$ and $|\mathrm{supp}\,P_{1,2}(M)|=21\ne16=|\mathrm{supp}\,P_{1,2}(M^\top)|$.

We make no novelty claim for (a), which is the top-degree computation of the Combinatorial Nullstellensatz type in the truncated polynomial ring.

**Theorem 8 (first moment over scalings).** Let $p$ be an odd prime, $1\le t\le(p-1)/2$, $1\le m<d$, and $P\in\F_p^{m\times d}$ of rank $m$ with $C=\ker P$. For $\lambda\in(\F_p^*)^d$ let $P_\lambda=P\,\mathrm{diag}(\lambda)$, $C_\lambda=\ker P_\lambda$, and $X(\lambda)=|(C_\lambda\smallsetminus\{0\})\cap[-t,t]^d|$.

- (a) $\mathbb E_\lambda X(\lambda)=W_C\big(\tfrac{2t}{p-1}\big)-1=\frac{(2t+1)^d}{p^m}W_{C^\perp}\big(\tfrac{p-1-2t}{(2t+1)(p-1)}\big)-1$ for uniform $\lambda$.
- (b) $X(\lambda)$ is even, so $\Pr_\lambda[X(\lambda)=0]\ge1-\tfrac12\big(W_C(\tfrac{2t}{p-1})-1\big)$; if $W_C(\tfrac{2t}{p-1})<3$, some $C_\lambda$ is an independent set of $(C_p^t)^{\boxtimes d}$.
- (c) The set $\Sigma_t(P_\lambda)=P_\lambda(\{0,\dots,t\}^d)$ has $(t+1)^d$ elements iff $X(\lambda)=0$. In that case, for $x^{(1)},\dots,x^{(K)}\in\F_p^d$ with syndromes $s_i=P_\lambda x^{(i)}$, the union $\bigcup_i(x^{(i)}+C_\lambda)$ is an independent set of size $Kp^{d-m}$ iff the translates $s_i+\Sigma_t(P_\lambda)$ are pairwise disjoint.

**Proposition 9 (MDS lower bound; no novelty claim).** For every linear $[d,d-m]_p$ code $C$ and real $0<x<1$,
$$W_C(x)\ge W_{\mathrm{MDS}}(x):=1+\sum_{r=0}^{d-m}\binom dr(1-x)^rx^{d-r}\big(p^{d-m-r}-1\big),$$
with equality iff $C$ is MDS. (For $d>p+1$ and $2\le d-m\le p$ no MDS code exists by Ball's theorem [Bal12], and the bound is strict.) At $(p,d,m,x)=(7,5,2,1/3)$ the right side is $145/27>3$, so no $[5,3]_7$ code satisfies the hypothesis $W_C(1/3)<3$ of Theorem 8(b).

**Theorem 10 (computational).** (a) For the $[5,2,4]_7$ code with parity-check matrix $(a^r)_{0\le r\le2,\,a\in\{0,1,2,3,4\}}$, exactly $1008$ of the $6^4=1296$ scalings $\lambda=(1,\lambda_1,\dots,\lambda_4)$ give $X(\lambda)=0$; the fraction $7/9$ equals the bound of Theorem 8(b), $1-\tfrac12(13/9-1)$. Hence every other scaling has $X(\lambda)=2$. (b) The eleven scaled Vandermonde codes and translate sets in Table 4 give independent sets of the stated sizes, checked by both programs and, in the stress file, directly in the graphs. For $C_7^{\boxtimes5}$ the seven translates $\{k(1,3,1):k\in\F_7\}$ form a line, so the $343$-element set is itself a linear $[5,3]_7$ code, although Proposition 9 shows that the first-moment criterion cannot apply to any $[5,3]_7$ code.

Table 4. The coset unions of Theorem 10(b). $W$ is $W_C(2t/(p-1))$; "product" is the largest product of explicit independent sets of dimensions one and two built in \texttt{verify/stress.py}. For $C_7^{\boxtimes5}$ and $C_7^{\boxtimes6}$ larger sets are known: $367$ [PS19] and $1101$.

| graph | $\lambda$ | $W$ | $K$ | size | product |
|:-------------|:------------------|-------:|----:|------:|--------:|
| $C_5^{\boxtimes3}$ | $(1,4,4)$ | $3/2$ | 2 | 10 | 10 |
| $C_5^{\boxtimes4}$ | $(1,3,4,3)$ | $5/4$ | 5 | 25 | 25 |
| $C_7^{\boxtimes4}$ | $(1,3,6,6)$ | $59/27$ | 2 | 98 | 100 |
| $C_7^{\boxtimes5}$ | $(1,1,1,1,2)$ | $13/9$ | 7 | 343 | 300 |
| $C_7^{\boxtimes6}$ | $(1,2,2,3,3,4)$ | $223/81$ | 3 | 1029 | 1000 |
| $C_{11}^{\boxtimes4}$ | $(1,2,5,1)$ | $181/125$ | 6 | 726 | 729 |
| $C_{13}^{\boxtimes4}$ | $(1,1,5,2)$ | $71/54$ | 8 | 1352 | 1521 |
| $(C_7^2)^{\boxtimes3}$ | $(1,6,5)$ | $25/9$ | 1 | 7 | 8 |
| $(C_{11}^2)^{\boxtimes3}$ | $(1,8,5)$ | $41/25$ | 3 | 33 | 33 |
| $(C_{13}^2)^{\boxtimes3}$ | $(1,3,10)$ | $13/9$ | 4 | 52 | 68 |
| $(C_{13}^2)^{\boxtimes5}$ | $(1,2,8,12,10)$ | $59/27$ | 4 | 676 | 1156 |

In each row $C_\lambda=\ker P\,\mathrm{diag}(\lambda)$, where $P$ is the $m\times d$ Vandermonde matrix on the points $0,\dots,d-1$; $m=3$ for $C_5^{\boxtimes4}$, $C_7^{\boxtimes5}$, $C_7^{\boxtimes6}$ and $(C_{13}^2)^{\boxtimes5}$, and $m=2$ otherwise. The bound $1101=3\cdot367$ uses $\alpha(G\boxtimes H)\ge\alpha(G)\alpha(H)$ and $\alpha(C_7)=3$.

## 4. Proofs

**Proof of Lemma 2.** If the product over $H$ vanishes, so does the full product. Conversely, assume $Y:=\prod_{v_i\in H}(1-g^{v_i})\ne0$. Choose $u$ with $\varphi(u)=1$. Then $\F_p^n=H\oplus\F_pu$, so $A:=\F_p[\F_p^n]=\F_p[H]\otimes\F_p[\langle u\rangle]$. Put $s=1-g^u$; then $s^p=1-g^{pu}=0$, and $1,s,\dots,s^{p-1}$ is a basis of $\F_p[\langle u\rangle]$ (the change of basis from $1,g^u,\dots,g^{(p-1)u}$ is triangular with unit diagonal up to sign). Hence every $z\in A$ is uniquely $z=\sum_{j=0}^{p-1}y_js^j$ with $y_j\in\F_p[H]$. Let $I\subset\F_p[H]$ be the augmentation ideal; it is generated by the elements $1-g^h$, which satisfy $(1-g^h)^p=0$, so $I$ is nilpotent. Let $k\ge0$ be largest with $Y\in I^k$; it exists because $Y\ne0$ and $I^m=0$ for large $m$.

For $v_i\notin H$ write $v_i=h_i+c_iu$ with $h_i\in H$ and $c_i\in\{1,\dots,p-1\}$. Then
$$1-g^{v_i}=\big(1-(1-s)^{c_i}\big)+(1-g^{h_i})(1-s)^{c_i}=s\,\varepsilon_i(s)+R_i,$$
where $\varepsilon_i$ is a polynomial with $\varepsilon_i(0)=c_i\ne0$ in $\F_p$ and $R_i\in IA=\bigoplus_jIs^j$. Multiplying the $w$ factors with $v_i\notin H$ gives $s^w\varepsilon(s)+R$ with $\varepsilon(0)=\prod c_i\ne0$ and $R\in IA$. Hence
$$\prod_{i=1}^k(1-g^{v_i})=Y\,s^w\varepsilon(s)+YR,\qquad YR\in I^{k+1}A.$$
Since $w\le p-1$, the coefficient of $s^w$ in $Ys^w\varepsilon(s)$ is $\varepsilon(0)Y$, so the coefficient $y_w$ of $s^w$ in the product is $\varepsilon(0)Y$ plus an element of $I^{k+1}$. If $y_w=0$ then $Y\in I^{k+1}$, contrary to the choice of $k$. So the product is nonzero. $\square$

**Proof of Lemma 1.** (a) A nonzero word $(-M^\top v,v)$ has $v\ne0\ne M^\top v$, so weight at least $2$; weight $2$ means that $v=ce_i$ and $M^\top e_i$, the $i$-th row of $M$, has weight $1$. Permuting rows and columns (which permutes the factors and applies a coordinate permutation) we may write $M=\begin{pmatrix}a&0\\c&B\end{pmatrix}$ with $a\in\F_p^*$ and $B\in\GL_{n-1}(\F_p)$. With $t_1=1-g^{e_1}$ we have $A=\F_p[t_1]/(t_1^p)\otimes\F_p[\F_p^{n-1}]$, $1-g^{ae_1}=at_1+t_1^2(\cdots)$, and for the other rows $1-g^{c_re_1+b_r}\equiv1-g^{b_r}\pmod{t_1}$, where $b_r$ is the corresponding row of $B$. Hence $P(M)=a\,t_1^2\otimes P(B)+t_1^3(\cdots)$. As $p\ge3$, $t_1^2\ne0$, and $P(B)\ne0$ by minimality, so $P(M)\ne0$, a contradiction. (For $n=1$ the same computation gives $P(M)=at_1^2+\dots\ne0$, so a minimal zero has $n\ge2$.)

(b) Suppose $x\ne0$ and $w=\wt(x)+\wt(Mx)\le p-1$. Apply Lemma 2 to $\varphi(v)=\langle x,v\rangle$ and the list $e_1,\dots,e_n,a_1,\dots,a_n$: since $\varphi(e_i)=x_i$ and $\varphi(a_i)=(Mx)_i$, exactly $w$ vectors lie off $H$, and $1\le w\le p-1$. As $P(M)=0$, Lemma 2 gives
$$Y_H:=\prod_{i:\,x_i=0}(1-g^{e_i})\prod_{i:\,(Mx)_i=0}(1-g^{a_i})=0.$$
Since $x=M^{-1}(Mx)$, for $c$ with $x_c\ne0$ there is $r$ with $(Mx)_r\ne0$ and $(M^{-1})_{c,r}\ne0$. The matrix $M_{r,c}$ obtained by deleting row $r$ and column $c$ has determinant $\pm\det M\cdot(M^{-1})_{c,r}\ne0$. The product $\prod_{i\ne c}(1-g^{e_i})\prod_{i\ne r}(1-g^{a_i})$ contains every factor of $Y_H$ (because $x_c\ne0$ and $(Mx)_r\ne0$), so it vanishes. Its image under the ring map induced by $\F_p^n\to\F_p^n/\F_pe_c\cong\F_p^{n-1}$ (deleting coordinate $c$) is $P(M_{r,c})$, which therefore vanishes, contradicting minimality.

(c) By (b) and the Singleton bound $\dmin(K^\perp)\le n+1$, $n\ge p-1$. If $n=p-1$, then $K^\perp(M)$ is a $[2p-2,p-1,p]_p$ MDS code with dimension $p-1\le p$ and length $2p-2>p+1$ (as $p\ge5$), which contradicts Ball's theorem that MDS codes over $\F_p$ of dimension at most $p$ have length at most $p+1$ [Bal12]. $\square$

**Proof of Proposition 3.** (a) $E(\lambda,\mu)$ counts pairs of index pairs $(I,J),(I',J')$ with equal sums. Put $\epsilon=\mathbf 1_I-\mathbf 1_{I'}$, $\delta=\mathbf 1_J-\mathbf 1_{J'}\in\{0,\pm1\}^n$; equality of the sums says $(\epsilon\circ\lambda)+M^\top(\delta\circ\mu)=0$, that is $c:=(\epsilon\circ\lambda,\delta\circ\mu)\in K(M)$. Fix $c\in K(M)$ of weight $w$. A coordinate where $c$ vanishes forces $\epsilon_i=0$ (two choices of the pair of indicators); a coordinate where $c_i\ne0$ forces $\epsilon_i\lambda_i=c_i$ with $\epsilon_i=\pm1$, which for uniform $\lambda_i\in\F_p^*$ has expected number of solutions $2/(p-1)$ (here $c_i\ne-c_i$ as $p$ is odd). So $\mathbb E\,E=\sum_{c\in K(M)}2^{2n-w(c)}(2/(p-1))^{w(c)}=4^nW_{K(M)}(1/(p-1))$. The second form is the MacWilliams identity [Mac63] at $z=1/(p-1)$. If $W_{K(M)}(1/(p-1))<2$, some $(\lambda,\mu)$ has $E<2\cdot4^n$; since $\sum_wr(w)=4^n$ and $r(r-2)\ge0$ for integers $r\ne1$, the number of $w$ with $r(w)=1$ is at least $2\cdot4^n-E>0$.

(b) For $c\in\{1,\dots,p-1\}$, $1-g^{cv}=(1-g^v)(1+g^v+\dots+g^{(c-1)v})$, and the second factor has augmentation $c\ne0$, hence is a unit of the local ring $A$. So $P(M)$ is a unit times $\prod_i(1-g^{\lambda_ie_i})\prod_j(1-g^{\mu_ja_j})$, whose coefficient at $g^w$ is $\sum(-1)^{|I|+|J|}$ over the representations of $w$; at a unique sum it is $\pm1$. The last claim is the implication (P1)$\Rightarrow$(P4) of [NP21, Proposition 1] with $t_i=t_i'=1$ and all forbidden values $0$. $\square$

**Proof of Theorem 4.** Put $N=2n$, $A(w)=(p-1)^{-d}\binom{N-w}{p-1}/\binom{N-d}{p-1}$ and $c=(p-1)^{-(N-p+2)}$, so $F^*=A+c$.

*Majorization.* For $w\ge N-p+2$, $A(w)=0$ and $F^*(w)=c\ge(p-1)^{-w}$. On $d\le w\le N-p+1$ let $R(w)=(p-1)^wA(w)>0$. For $d\le w\le N-p$,
$$\frac{R(w+1)}{R(w)}=(p-1)\Big(1-\frac{p-1}{N-w}\Big),$$
which decreases in $w$; so $R$ first increases and then decreases, and its minimum on $\{d,\dots,N-p+1\}$ is at an endpoint. $R(d)=1$ and $R(N-p+1)=(p-1)^{N-p+1-d}/\binom{N-d}{p-1}$, so the first hypothesis gives $F^*(w)>A(w)\ge(p-1)^{-w}$. If $n=d=p$, the interval is $\{p,p+1\}$, $F^*(p)>(p-1)^{-p}$, and $F^*(p+1)=\frac1{p(p-1)^p}+\frac1{(p-1)^{p+2}}=\frac{(p-1)^2+p}{p(p-1)^{p+2}}>\frac1{(p-1)^{p+1}}$ since $(p-1)^2+p>p(p-1)$.

*Average.* Let $B$ be the distribution of $K^\perp$. For $0\le r\le p-1<\dmin(K^\perp)$ we have $B_j=0$ for $1\le j\le r$, so Pless's identities [Ple63], in the binomial form of [Mac63, Lemma 2.9(i)] (as in the proof of Proposition 9, now for the $n$-dimensional code $K$), give $\sum_wA_w\binom{N-w}r=p^{n-r}\sum_{j\le r}B_j\binom{N-j}{r-j}=p^{n-r}\binom Nr=p^n\,\mathbb E\binom{N-X}r$ with $X\sim\mathrm{Bin}(N,1-1/p)$, the weight of a uniform vector (here $N-X\sim\mathrm{Bin}(N,1/p)$). (The first equality follows by counting pairs $(c,S)$ with $c\in K$, $|S|=r$ and $c|_S=0$: for fixed $S$ the words of $K$ vanishing on $S$ form a subspace of dimension $n-r+\dim\{b\in K^\perp:\mathrm{supp}\,b\subseteq S\}$, so their number is $p^{n-r}\,\#\{b\in K^\perp:\mathrm{supp}\,b\subseteq S\}$; sum over $S$.) The polynomials $\binom{N-w}r$, $0\le r\le p-1$, span the polynomials of degree at most $p-1$ in $w$, so $\sum_wA_wF^*(w)=|K|\,\mathbb E F^*(X)$. With $Y=N-X\sim\mathrm{Bin}(N,1/p)$, $\mathbb E\binom Y{p-1}=\binom N{p-1}p^{-(p-1)}$. Hence
$$\sum_wA_wF^*(w)=\frac{p^{n-p+1}}{(p-1)^d}\frac{\binom N{p-1}}{\binom{N-d}{p-1}}+\frac{p^n}{(p-1)^{N-p+2}}.$$
As $A_0=1$, $A_w=0$ for $1\le w<d$ and $A_w\ge0$, $W_K(\tfrac1{p-1})=1+\sum_{w\ge d}A_w(p-1)^{-w}\le1+\sum_wA_wF^*(w)-F^*(0)=U(p,n,d)$.

*Regime (a).* For $p=5$, $4^3=64\ge35=\binom74$. For $p\ge7$, $\binom{2p-3}{p-1}=\tfrac12\binom{2p-2}{p-1}<2\cdot4^{p-2}<6^{p-2}\le(p-1)^{p-2}$, as $(3/2)^{p-2}\ge(3/2)^5>2$. So the majorization holds. Using $\binom{2p}{p-1}/\binom{2p-3}{p-1}=4(2p-1)/(p+1)$,
$$\begin{aligned}U(p,p,3)-1&=\frac{4(2p-1)}{(p-1)^2(p+1)}+\frac{p^p-1}{(p-1)^{p+2}}<\frac{8}{(p-1)^2}+\frac{\frac p{p-1}\big(1+\frac1{p-1}\big)^{p-1}}{(p-1)^2}\\&<\frac{8+\frac54\cdot3}{(p-1)^2}=\frac{47}{4(p-1)^2}<1.\end{aligned}$$

*Regime (b).* For $p\ge5$, $\binom{2p-1}{p-1}=\tfrac12\binom{2p}p<\tfrac12\cdot4^p<(p-1)^p$, so the majorization holds. With $\binom{2p+2}{p-1}/\binom{2p-1}{p-1}=4p(2p+1)/((p+2)(p+3))$ and $p(p+1)<(p+2)(p+3)$,
$$U(p,p+1,3)-1=\frac{4p(p+1)(2p+1)}{(p-1)^2(p+2)(p+3)}+\frac{p^{p+1}-1}{(p-1)^{p+4}}<\frac{8(p-1)+12}{(p-1)^2}+\frac{4}{(p-1)^3},$$
using $\big(1+\frac1{p-1}\big)^{p+1}<\big(\frac{11}{10}\big)^2\cdot3<4$ for $p\ge11$. At $p=11$ the right side is $0.924$, and it decreases in $p$. For $p\in\{5,7\}$ the binomial majorant does not give a bound below $2$ (it gives $2.53$ and $2.05$); instead we use the unique polynomial $F$ of degree $p-1$ interpolating $(p-1)^{-w}$ at the nodes $\{3,8,9,10,11\}$ ($p=5$, $n=6$) and $\{3,10,11,13,14,15,16\}$ ($p=7$, $n=8$). Both programs check $F(w)\ge(p-1)^{-w}$ for every integer $3\le w\le 2n$ in exact arithmetic, and the average step above (which only needs $\deg F\le p-1$) gives the stated rationals.

*Regime (c).* For $n=p$ use the case $n=d=p$. For $n=p+k$, $1\le k\le(p-1)/2$, we show $(p-1)^{2k+1}\ge\binom{p+2k}{2k+1}$ by induction on $k$: at $k=1$, $\binom{p+2}3<(p-1)^3$ for $p\ge5$; from $k$ to $k+1$ ($k\le(p-3)/2$, so $p+2k+2\le2p-1$) the right side is multiplied by $\frac{(p+2k+2)(p+2k+1)}{(2k+3)(2k+2)}\le\frac{(2p-1)(2p-2)}{20}<(p-1)^2$. For the bound, $\binom{2n}{p-1}/\binom{2n-p}{p-1}=\prod_{j=0}^{p-2}\big(1+\frac p{2n-p-j}\big)$ decreases in $n$, so it is at most its value $\frac1p\binom{2p}{p-1}<\frac{4^p}{2p}$ at $n=p$. Since $n-p+1\le(p+1)/2$ and $2n-p+2\ge n+2$, for $p\ge19$ (where $16p<(p-1)^2$, i.e. $4\sqrt p<p-1$)
$$U(p,n,p)-1<\frac{p^{(p+1)/2}}{(p-1)^p}\cdot\frac{4^p}{2p}+\Big(1+\frac1{p-1}\Big)^{(3p-1)/2}\frac1{(p-1)^2}<\frac1{2\sqrt p}\Big(\frac{4\sqrt p}{p-1}\Big)^p+\frac6{(p-1)^2}<1,$$
where the second term uses $p^n/(p-1)^{2n-p+2}=(1+\frac1{p-1})^n(p-1)^{p-n-2}$ with $p\le n\le(3p-1)/2$, and $(1+\frac1{p-1})^{(3p-1)/2}<e^{14/9}<6$ for $p\ge19$.
The remaining $29$ pairs $(p,n)$ with $p\in\{5,7,11,13,17\}$ and $p\le n\le\lfloor3p/2\rfloor$ are checked exactly by both programs (largest value $U(5,7,5)=1.980649$). $\square$

**Proof of Corollary 5.** Let $n_0$ be the least dimension of a matrix with $P(M)=0$, and $M$ such a matrix; it is a minimal zero. By Lemma 1, $n_0\ge p$, $\dmin(K(M))\ge3$ and $\dmin(K^\perp(M))\ge p$. If $n_0\in\{p,p+1\}$, Theorem 4(a),(b) gives $W_{K(M)}(1/(p-1))<2$, and Proposition 3 gives $P(M)\ne0$, a contradiction. So $n_0\ge p+2$. $\square$

**Proof of Theorem 6.** (a) Let $z=\frac{p-2}{2(p-1)}$ and $G(k)=\sum_w\lambda_wK_w(k;2n,p)$. By MacWilliams at $1/(p-1)$, $W_K(\tfrac1{p-1})=(\tfrac4p)^n\sum_kB_kz^k$ where $B$ is the distribution of $K^\perp$. Since $B_0=1$, $B_k=0$ for $1\le k<d_\perp$, $B_k\ge0$ and $G(k)\ge(\frac4p)^nz^k$ for $k\ge d_\perp$,
$$W_K(\tfrac1{p-1})\le(\tfrac4p)^n-G(0)+\sum_kB_kG(k)=(\tfrac4p)^n-G(0)+p^n\sum_w\lambda_wA_w\le(\tfrac4p)^n-G(0)+p^n\lambda_0,$$
using $\sum_kB_kK_w(k)=p^nA_w$, $A_0=1$, $A_w=0$ for $1\le w<d$ and $\lambda_w\le0$ for $w\ge d$. The programs check every sign and inequality for the seven stored vectors and recompute the bound. (b) Weight enumerators are invariant under monomial equivalence. By [P26a, §4], every $[12,6,\ge6]_5$ code has $d=d^\perp=6$ and is monomially equivalent to one of $31$ representatives, the classification being shown complete there by a mass formula. The stored generator matrices are those representatives (file \texttt{data/f5\_6/classes\_31.txt} of the archive of [P26a]; we compared them entry by entry). The programs enumerate all $5^6$ words of each code and compute $A$, $B$ and both values at $1/4$. The dual of a $[12,6,6]_5$ code is again one, and $K(M)$ is the dual of $\{(x,Mx)\}$, so Proposition 3 applies. Of the $31$ stored systematic matrices $[I\mid M]$, $29$ have $M$ invertible; the statement concerns codes, so this does not matter. $\square$

**Proof of Theorem 7.** (a) With $t_j=1-g^{e_j}$, $A=\F_p[t_1,\dots,t_n]/(t_j^p)$ and $1-g^{a_i}=\sum_jM_{ij}t_j+(\text{terms of degree}\ge2)$. The product $P_{k_1,k_2}(M)$ has $n(k_1+k_2)=n(p-1)$ factors in the maximal ideal, so it lies in its $n(p-1)$-th power, which is spanned by $t_1^{p-1}\cdots t_n^{p-1}$, and only the product of the linear parts contributes. The coefficient of $t_1^{p-1}\cdots t_n^{p-1}$ in $\prod_it_i^{k_1}\prod_i(\sum_jM_{ij}t_j)^{k_2}$ is that of $\prod_jt_j^{k_2}$ in $\prod_i(\sum_jM_{ij}t_j)^{k_2}$, which is $\mathrm{per}(J_{k_2}\otimes M)/(k_2!)^n$ (expand the product of $nk_2$ linear forms; each column index occurs $k_2$ times; $k_2!$ is invertible as $k_2\le p-1$). Finally $(1-g)^{p-1}=\sum_{i=0}^{p-1}g^i$ in $\F_p[\langle g\rangle]$ since $\binom{p-1}i(-1)^i\equiv1$, so $t_1^{p-1}\cdots t_n^{p-1}=\sum_hg^h$; and $\mathrm{per}(J_{k_2}\otimes M^\top)=\mathrm{per}((J_{k_2}\otimes M)^\top)=\mathrm{per}(J_{k_2}\otimes M)$. (b) Exhaustive evaluation and exact group-ring multiplication in both programs. $\square$

**Proof of Theorem 8.** (a) $C_\lambda=\{\lambda^{-1}\circ c:c\in C\}$. For $c\ne0$ of weight $w$, $\lambda^{-1}\circ c$ is uniform on vectors with the same support and entries in $\F_p^*$, and $[-t,t]\smallsetminus\{0\}$ has $2t$ of the $p-1$ elements of $\F_p^*$; so $\Pr[\lambda^{-1}\circ c\in[-t,t]^d]=(2t/(p-1))^w$. Summing gives $W_C(2t/(p-1))-1$, and the MacWilliams identity at $x=2t/(p-1)$ ($1+(p-1)x=2t+1$) gives the second form. (b) $v$ and $-v\ne v$ lie in $(C_\lambda\smallsetminus0)\cap[-t,t]^d$ together, so $X$ is even and $\mathbf 1_{X>0}\le X/2$; take expectations. If $X(\lambda)=0$, distinct elements of $C_\lambda$ differ by a nonzero codeword outside $[-t,t]^d$, so they are not adjacent. (c) With $B=\{0,\dots,t\}^d$, $B-B=[-t,t]^d$; $P_\lambda$ is injective on $B$ iff no nonzero codeword lies in $B-B$. Translates $s_i+\Sigma_t$ and $s_j+\Sigma_t$ meet iff $P_\lambda(x^{(i)}+b)=P_\lambda(x^{(j)}+b')$ for some $b,b'\in B$, iff some element of $x^{(i)}+C_\lambda$ minus some element of $x^{(j)}+C_\lambda$ equals $b'-b\in[-t,t]^d$, i.e. iff the two cosets are joined by an edge. $\square$

**Proof of Proposition 9.** Let $\alpha=x^{-1}-1>0$, so $x^w=x^d(1+\alpha)^{d-w}=x^d\sum_{r\ge0}\binom{d-w}r\alpha^r$. Put $F(w)=x^d\sum_{r=0}^{d-m}\binom{d-w}r\alpha^r$; then $x^w-F(w)=x^d\sum_{r>d-m}\binom{d-w}r\alpha^r\ge0$, with equality for $w\ge m$ and strict inequality for $0\le w\le m-1$. Pless's identities [Ple63], in the binomial form of [Mac63, Lemma 2.9(i)], state $\sum_wA_w\binom{d-w}r=p^{d-m-r}\sum_{j\le r}B_j\binom{d-j}{r-j}$ for $0\le r\le d-m$, where $B$ is the distribution of $C^\perp$. Keeping the term $w=0$ ($A_0=1$) and dropping the nonnegative terms $1\le w\le m-1$,
$$\begin{aligned}W_C(x)&\ge\big(1-F(0)\big)+\sum_wA_wF(w)=1-F(0)+x^d\sum_{r=0}^{d-m}\alpha^rp^{d-m-r}\sum_{j\le r}B_j\binom{d-j}{r-j}\\&\ge1-F(0)+x^d\sum_{r=0}^{d-m}\binom dr\alpha^rp^{d-m-r},\end{aligned}$$
keeping only $j=0$ in the last step. With $F(0)=x^d\sum_{r\le d-m}\binom dr\alpha^r$ and $x^d\alpha^r=(1-x)^rx^{d-r}$ this is the stated bound. Equality forces $A_w=0$ for $1\le w\le m-1$ and $B_j=0$ for $1\le j\le d-m$ (the coefficient of $B_j$ at $r=d-m$ is positive). The latter says $\dmin(C^\perp)\ge d-m+1$, which is the Singleton bound for the $[d,m]_p$ code $C^\perp$; so $C^\perp$ is MDS, and so is its dual $C$. Conversely, if $C$ is MDS then $\dmin(C)=m+1$ and $\dmin(C^\perp)=d-m+1$, and both conditions hold. At $(7,5,2,1/3)$: $1+\frac1{243}(342+480+240+0)=\frac{145}{27}$. $\square$

**Proof of Theorem 10.** Exhaustive enumeration in both programs (zonotope collisions over all $1296$ scalings, all $(t+1)^d$ points and all $K(t+1)^d$ translate points), and an independent recount from codewords and direct independence checks in the stress file. The last sentence of (a) follows because $\mathbb EX=2\Pr[X>0]$ with $X$ even forces $X\in\{0,2\}$. $\square$

## 5. Verification

The archive contains the four certificate files in `certs/`, two independent exact verifiers and a stress file. From `verify/`:

    clang++ -O2 -std=c++17 -Wall -Wextra -Werror check_cpp.cpp -o check_cpp
    ./check_cpp ../certs
    python3 check.py
    python3 stress.py

`check.py` (Python standard library) and `check_cpp.cpp` (C++17 with its own arbitrary-precision integers) were written separately and use only exact integer and rational arithmetic. Both reject floating-point literals, duplicate JSON keys and booleans in integer fields. They check the $89$ binomial-majorant bounds pointwise and in closed form, the maximality of $n_{\max}(p)$ in Table 3 (every $n$ from $p$ to $n_{\max}$ certified, $n_{\max}+1$ not), the two Newton majorants, the seven dual certificates (signs, every Krawtchouk inequality, bound), the $31$ codes of Theorem 6(b) by full enumeration, the eleven packings of Table 4 with their parameters bound to the labels, the value $145/27$, the count $1008$ of $1296$, and the examples of Theorem 7(b). The Python program ends with the line “All assertions of check.py hold.” and the C++ program with the line “All checks of check_cpp hold.”

`stress.py` tries to break the statements by other routes: Lemma 2 on 470 random vector lists over $\F_3,\F_5,\F_7$ and the reduction of Lemma 1(b) on all $3312$ matrices in $\GL_3(\F_3)$ with $P(M)=0$; $U(p,n,d)$ by summation over the binomial distribution for all primes up to $61$; $W_K(1/4)$ by brute force on random codes $K(M)$ with $p=n=5$, and the binomial-moment identity of the averaging step on these codes and on the $31$ codes of Theorem 6(b) (where it fails at $r=\dmin(C^\perp)$, as it must); Proposition 3 by enumerating all scalings for one matrix; Krawtchouk values from generating polynomials and dual distributions by enumerating the dual codes; Theorem 7(a) against permanents; Theorem 8 by enumerating codewords over all scalings; Proposition 9 on random codes; independence of every set in Table 4 checked in the graph, with the product baselines. It also runs both verifiers on 18 corrupted certificate sets (among them a non-maximal $n_{\max}$, a spoofed packing label, a reduced number of translates, a boolean in an integer field and a duplicate key) and requires both to fail, and checks that the Python programs refuse to run under `python -O`. On an Apple M5 Max the C++ check takes about 6 s (including compilation), `check.py` about 1 s and `stress.py` about 50 s; the logs in `logs/` come from a fresh unzip of the archive.

The programs do not check the proofs on paper, the completeness or pairwise inequivalence of the $31$ classes of [P26a], or the analytic inequalities for primes beyond those listed.

## 6. Scope and limits

- The proofs of Lemmas 1–2, Proposition 3, Theorems 4, 7(a), 8 and Proposition 9 are on paper. They were checked by the author and by AI referees, not by a human specialist; the text has not been peer reviewed.
- No new case of the Alon–Jaeger–Tarsi conjecture is claimed (Remark after Corollary 5). Theorems 4(c) and 6(a) at $n>p+1$ need distance hypotheses that are not known to hold for a minimal zero.
- Theorem 6(b) depends on the classification in [P26a], an unrefereed record of ours whose completeness rests on a mass formula checked there.
- We read [Mac63] in a scan of the journal version: the MacWilliams identities are its Theorem 1 (p. 81) and the binomial form of the Pless identities used in Theorem 4 and Proposition 9 is its Lemma 2.9(i) (p. 89). We could not open [Ple63] and cite it for the Pless identities without having read it; the binomial form is also proved in the proof of Theorem 4.
- We read [AG97] and [AB99] only in their abstracts and make no novelty claim for Proposition 9. We read [Yu99] in its technical-report version, [NP21] and [NP26] in arXiv v1 (the latter only its abstract), [ZLR26] and [DL98] only in their abstracts, [Bal12] and [PS19] in their abstracts; the results quoted from [Bal12] and [PS19] are stated in those abstracts.
- None of the independent sets in Table 4 improves a known lower bound.

## 7. AI disclosure

Text and code were produced with substantial help from AI systems; the author directed the work.

## References

- [AB99] A. Ashikhmin and A. Barg, Binomial moments of the distance distribution: bounds and applications, *IEEE Trans. Inform. Theory* 45 (1999). doi:10.1109/18.748994.
- [AG97] K. A. S. Abdel-Ghaffar, A lower bound on the undetected error probability and strictly optimal codes, *IEEE Trans. Inform. Theory* 43 (1997). doi:10.1109/18.623147.
- [Bal12] S. Ball, On sets of vectors of a finite vector space in which every subset of basis size is a basis, *J. Eur. Math. Soc.* 14 (2012), 733–748. doi:10.4171/jems/316.
- [DL98] P. Delsarte and V. I. Levenshtein, Association schemes and coding theory, *IEEE Trans. Inform. Theory* 44(6) (1998), 2477–2504. doi:10.1109/18.720545.
- [Mac63] F. J. MacWilliams, A theorem on the distribution of weights in a systematic code, *Bell System Tech. J.* 42 (1963), 79–94. doi:10.1002/j.1538-7305.1963.tb04003.x.
- [NP21] J. Nagy and P. P. Pach, The Alon–Jaeger–Tarsi conjecture via group ring identities, arXiv:2107.03956v1 (2021); *J. Eur. Math. Soc.* (2025), doi:10.4171/jems/1640.
- [NP26] J. Nagy and P. P. Pach, On a group ring identity related to the Alon-Jaeger-Tarsi conjecture, arXiv:2604.26320v1 (2026).
- [P26a] A. R. Pullagurla, Exact and improved bilinear ranks of small finite-field extensions: $\mu_4(5)=11$, $\mu_5(6)=13$, $\mu_2(7)\ge19$, $\mu_4(7)\ge16$, $\mu_2(8)\ge22$,\
  Zenodo (2026), v1. doi:10.5281/zenodo.24553239.
- [P26b] A. R. Pullagurla, Polynomial prime thresholds for generalized Alon–Jaeger–Tarsi matrix choosability via elimination of $N_k$-type sets,\
  Zenodo (2026), v1. doi:10.5281/zenodo.24887229.
- [Ple63] V. Pless, Power moment identities on weight distributions in error correcting codes, *Inform. Control* 6 (1963), 147–152. doi:10.1016/s0019-9958(63)90189-x.
- [PS19] S. C. Polak and A. Schrijver, New lower bound on the Shannon capacity of $C_7$ from circular graphs, *Inform. Process. Lett.* 143 (2019), 37–40. doi:10.1016/j.ipl.2018.11.006; arXiv:1808.07438v2.
- [Yu99] Y. Yu, The permanent rank of a matrix, *J. Combin. Theory Ser. A* 85 (1999), 237–242. doi:10.1006/jcta.1998.2904. Read in the version Note on the permanent rank of a matrix, DIMACS Technical Report 98-42 (1998); statement numbers refer to that version.
- [ZLR26] Z. Zeng, H. Liu and K. Ratnavelu, Closing the permanent-rank boundary for the Alon–Jaeger–Tarsi conjecture, Preprints.org (2026), unrefereed.\
  doi:10.20944/preprints202608.1194.v1.
