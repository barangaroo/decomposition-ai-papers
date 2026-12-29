---
title: 'A pseudorandom function from one public permutation and three keys over any finite group, with advantage $O((q_\pi^2q_c/\alpha+q_c^2)/N^2)$'
subtitle: "(proofs on paper, finite cases checked by computer)"
author: "Aditya Reddy Pullagurla (decomposition.ai)"
date: "30 December 2026 · Zenodo DOI assigned at upload · Preprint, not peer reviewed"
geometry: margin=1in
fontsize: 11pt
colorlinks: true
linkcolor: blue
urlcolor: blue
header-includes:
  - \usepackage{amsmath,amssymb,booktabs,graphicx,xurl,etoolbox,microtype,float,fvextra,adjustbox}
  - \floatplacement{figure}{!htbp}
  - \setlength{\emergencystretch}{4em}
  - \hbadness=10000
  - \hfuzz=1pt
  - \renewcommand{\setminus}{\mathbin{\backslash}}
  - \AtBeginEnvironment{longtable}{\footnotesize\setlength{\tabcolsep}{4pt}\renewcommand{\arraystretch}{1.15}}
---

# Abstract {-}

Let $G$ be a finite group of order $N$ and $\pi$ a uniformly random permutation of $G$ that everyone can evaluate in both directions. For a subset $D\subseteq G$ of size $M$ listed as $d_1,\dots,d_M$ and keys $K_0,K_1,K_2\in G$ with $K_0D\cap K_1D=\emptyset$, consider
$$F_K(x)=K_2\cdot\pi(K_0d_x)^{-1}\cdot\pi(K_1d_x)\qquad(1\le x\le M).$$
We prove that every adaptive distinguisher making $q_\pi\le N/6$ queries to $\pi$ and $\pi^{-1}$ and $q_c\le N/192$ queries to $F_K$ or to a random function has advantage at most $36q_\pi^2q_c/(\alpha N^2)+175q_c^2/N^2$, where $\alpha$ is the fraction of key pairs $(K_0,K_1)$ that separate the two input sets. In every group a subgroup $D$ of index $r\ge2$ gives $\alpha=1-1/r\ge1/2$ and $M=N/r$; an interval of length $\lfloor N/4\rfloor$ in $\mathbb Z/N$ ($N\ge8$) gives $\alpha>1/2$ and $M=\lfloor N/4\rfloor$, and a union of cosets of a normal subgroup of prime index $r\ge5$ gives $\alpha>1/2$ and $M\ge N/5$. For $N\ge1024$, $9\le q_\pi\le N/2$ and $4\le q_c\le M$, a distinguisher with $9N^2\le q_\pi^2q_c\le10N^2$ has advantage at least $1/12$, so the bound is tight up to a constant factor in the product $q_\pi^2q_c$ (the two regions meet inside the range of the upper bound when $N\ge62208$). Comparable keyed constructions from public permutations over bit strings with $N=2^n$, from the sum of Even–Mansour ciphers of Chen, Lambooij and Mennink (CRYPTO 2019) to the single-permutation constructions of Mennink (ToSC 2025), are proved secure with bounds of order $(q_\pi^2q_c+q_\pi q_c^2+q_c^3)/N^2$; the terms $q_\pi q_c^2$ and $q_c^3$ stop such bounds at $q_c\approx N^{2/3}$ even with few primitive queries. Here $q_c$ may be of order $N$ when $q_\pi$ is of order $\sqrt N$ or smaller; with $q_\pi=q_c=q$ the bound is still of order $q^3/N^2$. The proof uses the coefficient-H technique, a bad-event analysis that pins the values of $\pi$ forced by primitive queries, and a version of the greedy placement inequality of Note 000108 of anthropics/crypto-notes for pairs of points with a forbidden set of size up to $33N/192$, proved directly with explicit constants. We also give exact identities for one construction query and one primitive query, and a baseline construction with secret injections whose advantage does not depend on primitive queries. Proofs are written in full; two exact-arithmetic programs, written separately, check finite cases. We found no earlier proof of a bound of this form in the works we read (dated search, 29–30 December 2026); one closely related paper could not be accessed. This is not a claim of priority.

# 1. Introduction and prior work

## 1.1 Pseudorandom functions from public permutations

A *pseudorandom function* (PRF) built from a public permutation must look like a uniformly random function to a distinguisher that also queries the permutation in both directions. Write $q_c$ for the number of construction queries and $q_\pi$ for the number of permutation queries (forward and inverse together). The *advantage* $\mathrm{Adv}(q_\pi,q_c)$ is the largest difference, over adaptive distinguishers with these budgets, between the probabilities of outputting 1 in the real world ($\pi$ and the construction with a uniformly random key) and in the ideal world ($\pi$ and an independent uniformly random function); distinguishers are computationally unbounded.

Chen, Lambooij and Mennink [CLM19] introduced the sum of Even–Mansour ciphers over $n$-bit strings ($N=2^n$) and proved for its two-key, two-permutation version SoEM22 the bound $4q(p+q)^2/2^{2n}+3qp^2/2^{2n}$ with $q$ construction and $p$ primitive queries [CLM19, Theorem 1], with a matching attack at $q=p=2^{2n/3}$ [CLM19, Proposition 4]. Mennink [Men25] studies constructions with fewer keys or permutations; his comparison table [Men25, Table 1] lists bounds that contain the terms $p^2q$, $pq^2$ and $q^3$ over $2^{2n}$ (constants and logarithmic terms hidden; the sirP, sirK and sirX rows also have terms with the key length $k$) for SoEM [CLM19], the keyed sum of permutations KSoP [ST23], the single-permutation construction pEDM of Dutta, Nandi and Talnikar [DNT21] (with an extra $p^3$), and his constructions sirP, sirK and sirX. In all of them the terms $pq^2$ and $q^3$ limit the bound to $q\le2^{2n/3}$ even when $p$ is small. Guo, Guo, Li and Nan [GGLN26, Theorem 1] give a generic distinguisher for constructions making $t$ calls to public permutations that succeeds when $Q_fQ_p^t$ exceeds about $N^t$ (up to factors depending on $t$ and logarithmic factors), under the condition $Q_f\le Q_p$, where $Q_f$ counts construction queries and $Q_p$ queries to each permutation.

In models without a key the same building block has been studied: Bhaumik [Bha26] (keyless indifferentiability of masked differences of permutation outputs over abelian groups, and pseudorandomness when the permutation is secret) and Wang and Tan [WT26] (indifferentiability of permutation sums and masked differences over $N=2^n$ letters, with single-label advantage of order $\min\{q,\sqrt{qh}\}/N$ for a masked difference, where $h\ge2$ is the largest kernel size among differences of masks on the same permutation at that label and at least $q$ inputs are available there for $q=o(N)$ total queries). These are not keyed PRF bounds with primitive queries, and [Bha26] says so explicitly for its setting.

## 1.2 What this paper proves

The construction of the abstract (we call it the three-key construction) takes one public permutation, two input keys that separate the two input sets, and an output key. Over bit strings, the same formula with $D$ the whole space and $K_2$ omitted is Mennink's sirK with $k=m=n$, $P(K\oplus X)\oplus P(L\oplus X)$ [Men25, eq. (10), Section 4.5], whose bound [Men25, Theorem 2] contains the terms $6p^2q/2^{2n}$, $7pq^2/2^{2n}$ and $6q^3/2^{2n}$. Our construction restricts the inputs to separated translates of $D$ and adds the output key $K_2$; without $K_2$ an output equal to the identity never occurs, which alone gives a distinguisher with advantage about $q_c/N$. Our main result (Theorem 1) is
$$\mathrm{Adv}(q_\pi,q_c)\le\frac{36\,q_\pi^2q_c}{\alpha N^2}+\frac{175\,q_c^2}{N^2}\qquad(N\ge192,\ q_\pi\le N/6,\ q_c\le\min(M,N/192)),$$
in every finite group, with exact identities $\mathrm{Adv}(q_\pi,1)=0$ and $\mathrm{Adv}(1,q_c)=\mathrm{Adv}(0,q_c)$, and a distinguisher with advantage at least $1/2-417/N$ when $9N^2\le q_\pi^2q_c\le10N^2$. So the advantage is of order $q_\pi^2q_c/N^2$ up to the additive term $q_c^2/N^2$, and no term $q_\pi q_c^2$ or $q_c^3$ appears. Figure 1 shows the region of $(q_\pi,q_c)$ covered. In terms of the total number of queries the construction is still secure only up to order $N^{2/3}$ (take $q_\pi=q_c$); the gain is in the unbalanced regime with many construction queries and few primitive queries, which is outside the condition $Q_f\le Q_p$ of the generic distinguisher of [GGLN26].

Proposition 3 constructs separated domains with $\alpha\ge1/2$: a subgroup of any index $r\ge2$, an interval of length $\lfloor N/4\rfloor$ in $\mathbb Z/N$, and a union of $\lfloor(r+2)/4\rfloor$ cosets of a normal subgroup of prime index $r$ (in particular in every solvable group). Proposition 4 treats a baseline construction whose key is a pair of secret injections (the group analogue of the example $\pi(0\|x)\oplus\pi(1\|x)$ with a secret permutation that opens [Cl26]): its advantage does not depend on primitive queries, it equals an explicit sum for two queries (at most $3/(N(N-3))$, with equality over $\mathbb F_2^n$ and $2/(N(N-2))$ for odd $N$), and it is at most $65q_c^2/N^2$.

The technical core is Lemma 5: for $k\le N/192$ pairs of points with prescribed quotients $\lambda_j\ne1$ and a forbidden set $\widetilde F$ of size $\tilde f\le33N/192$, the number of placements with $2k$ distinct points outside $\widetilde F$ is at least $N^k\prod_i(1-(\tilde f+2i-2)/N)^2$ times $\exp(-19.65\tilde f^2k/N^2-170.4k^2/N^2-\dots)$. It is a version of the greedy placement theorem of Note 000108 of anthropics/crypto-notes [Cl26, Theorem 3.1], which handles forbidden sets of size $O(\sqrt N)$ (its $s\le1/8$ includes the term $w_1\tilde f^2/N$); the Note also places the forbidden set first, but $\tilde f^2/N$ enters its condition $s\le1/8$ and its condition (4.1). Here, unlike the Note's bound (4.4), the factor $\theta$ is not applied at step 0, the later steps use $\theta_0=8/5$, and in the error terms $\tilde f$ enters only through the step-0 quantities $Q_0$ and $u_0$; this allows $\tilde f$ of order $N$ for pairs of points. Note 000108 asks what should replace its forbidden-value bound when there are many more than $\sqrt N$ forbidden values and the number of unknowns is a constant fraction of $N$ [Cl26, Section 7], a case it ties to Open Problem 4 of Cogliati, Dutta, Nandi, Patarin and Saha [CDNPS23] on solutions chosen from a proper subset, as needed for constructions from a public permutation. The companion record [Pul26] answers this for general forest systems: its Corollary 3.6 bounds the number of solutions with many forbidden values relative to a main term defined by the greedy process, and its Theorem 3(3) gives closed-form lower bounds for that main term; for pairs of points the range of Lemma 5 lies within the hypotheses of [Pul26, Corollary 3.6]. Lemma 5 treats the setting of [Pul26, Corollary 3.6] for pairs of points with a different, explicit main term $N^k\prod_i(1-(\tilde f+2i-2)/N)^2$ (the forbidden set enters through a random translate), proved directly with the constants that Theorem 1 uses; we do not claim it as new beyond that form.

![(a) The three-key construction: the construction input $x$ is sent to $K_0d_x$ and $K_1d_x$ in two disjoint translates of $D$, and the output is $K_2\pi(K_0d_x)^{-1}\pi(K_1d_x)$ (schematic). (b) Region of exponents $(\log_Nq_\pi,\log_Nq_c)$ in which the advantage bounds are small (schematic: constants and lower-order terms ignored), for Theorem 1(2) (solid: $q_\pi^2q_c<N^2$ and $q_c<N$) against the bound $(q_\pi^2q_c+q_\pi q_c^2+q_c^3)/N^2$ of the constructions in [Men25, Table 1] (dashed), which needs $q_c\le N^{2/3}$. Drawn by `paper/figures/make_figure1.py`.](figures/figure1_three_key.pdf){width=100%}

| Source | Construction | Model | Advantage bound (simplified) | Range of $q_c$ for small $q_\pi$ |
|---|---|---|---|---|
| [CLM19, Thm. 1] | SoEM22: two permutations, two keys, bit strings | keyed, $p$ primitive queries | $(4q(p+q)^2+3qp^2)/2^{2n}$ | $2^{2n/3}$ |
| [Men25, Table 1, Thm. 2] | KSoP, pEDM, sirP, sirK (one permutation, two keys), sirX | keyed, primitive queries | $(p^2q+pq^2+q^3)/2^{2n}$ (pEDM $+p^3$) | $2^{2n/3}$ |
| [GGLN26, Thm. 1] | any $t$-call construction (attack) | keyed, $Q_f\le Q_p$ | constant advantage when $Q_fQ_p^t\gtrsim N^t$ | (attack) |
| [Bha26], [WT26] | sums and masked differences of one or several permutations | keyless indifferentiability; [Bha26] also secret permutation | see Section 1.1 | (other notion) |
| Theorem 1 (here) | three-key construction, one permutation, any group | keyed, forward and inverse queries | $36q_\pi^2q_c/(\alpha N^2)+175q_c^2/N^2$ | order $N$ |
| Theorem 1(3) (here) | three-key construction | keyed | $\ge1/12$ when $9N^2\le q_\pi^2q_c\le10N^2$, $N\ge1024$, $9\le q_\pi\le N/2$, $4\le q_c\le M$ | (attack) |

Table: Keyed PRFs from public permutations and the closest keyless results. "Simplified" bounds hide constants and logarithmic terms as in [Men25, Table 1], and here also the terms with key length $k$ in the sirP, sirK and sirX rows; $p,q$ there are our $q_\pi,q_c$, and $N=2^n$.

## 1.3 Search

On 29 and 30 December 2026 we searched arXiv, OpenAlex and Semantic Scholar (including the works citing [CLM19] and [Men25]), Crossref, zbMATH Open, Zenodo, DataCite, GitHub and the Cryptology ePrint Archive (through the mirror at opencryptology.org) for the objects in words ("public permutation PRF beyond birthday inverse queries", "sum of Even-Mansour tight security primitive queries", "keyed sum of permutations single public permutation output key", "PRF from one public random permutation two keys"), and read the closest results: at full text [CLM19], [ST23], [DNT21], [Men25] (Table 1, equation (10) and Theorem 2), [GGLN26], [Bha26] and [WT26], and for their stated bounds the single-permutation constructions of Guo, Shen, Wang and Gu (DCC 2019, doi:10.1007/s10623-018-0528-8) and of Nan, Zhang and Hu (Entropy 2021), Chen's modular analysis of two-permutation constructions (ASIACRYPT 2022, doi:10.1007/978-3-031-22963-3_13), and [CJNNS25] (sums of $r$ Even–Mansour ciphers; Theorem 4 read in the full version). Every bound among them for a keyed construction with two permutation calls and primitive queries has a term $q^3$ or $pq^2$ (in the notation of the source); for the sum of $r\ge3$ Even–Mansour ciphers [CJNNS25, Theorem 4] the corresponding terms are of order $\sqrt{nq}\,(p+q)^{r-1}/N^{r-1}$ and $q(p+q)^r/N^r$. We could not access the paper of Zhang, Hu, Wang, Luo and Wu [ZHWLW26] (closed access, no preprint found; its title concerns minimizing beyond-birthday-secure permutation-based PRFs); its contents are unknown to us. We found no earlier proof of Theorem 1; for Lemma 5 see the comparison with [Pul26] in Section 1.2. This is not a claim of priority.

# 2. Results

Throughout, $G$ is a finite group of order $N$ with identity $1$, and $\pi$ is a uniformly random permutation of $G$. A distinguisher may query $\pi(u)$ and $\pi^{-1}(v)$ for $u,v\in G$ and the construction oracle in any adaptive order; it makes at most $q_\pi$ permutation queries in total and at most $q_c$ distinct construction queries. In the real world the construction oracle is $F_K$ with a uniformly random key $K$ independent of $\pi$; in the ideal world it is a uniformly random function $R$, independent of $\pi$.

**The three-key construction.** Fix $D\subseteq G$ with $|D|=M\ge1$ listed as $d_1,\dots,d_M$, put $\Delta=DD^{-1}=\{ab^{-1}:a,b\in D\}$, $\alpha=1-|\Delta|/N$, and let the key $K=(K_0,K_1,K_2)$ be uniform on $\mathcal K=\{(K_0,K_1,K_2):K_1^{-1}K_0\notin\Delta\}$ ($|\mathcal K|=\alpha N^3$; the condition is equivalent to $K_0D\cap K_1D=\emptyset$). Then $F_K(x)=K_2\,\pi(K_0d_x)^{-1}\,\pi(K_1d_x)$ for $1\le x\le M$.

**Theorem 1.** *Let $\mathrm{Adv}$ denote the advantage against the three-key construction.*

1. *(Exact identities.) For all $q_\pi\ge0$, $\mathrm{Adv}(q_\pi,1)=0$. For all $1\le q_c\le M$, $\mathrm{Adv}(1,q_c)=\mathrm{Adv}(0,q_c)=\mathrm{Adv}^{\mathrm{base}}(0,q_c)$, the advantage of the baseline construction of Proposition 4 with no primitive queries.*
2. *(Upper bound.) If $N\ge192$, $q_\pi\le N/6$ and $q_c\le\min(M,\lfloor N/192\rfloor)$, then*
$$\mathrm{Adv}(q_\pi,q_c)\;\le\;\frac{36\,q_\pi^2q_c}{\alpha N^2}+\frac{175\,q_c^2}{N^2}.$$
3. *(Lower bounds.) If $M\ge4$, then $\mathrm{Adv}(N,4)\ge1-\alpha/N$. If $N\ge1024$ and $9\le q_\pi\le N/2$, $4\le q_c\le M$ with $9N^2\le q_\pi^2q_c\le10N^2$, a non-adaptive distinguisher has advantage at least $1/2-417/N>1/12$.*

**Proposition 3 (separated domains).** *(i) If $H\le G$ has index $r\ge2$, $D=H$ gives $M=N/r$ and $\alpha=1-1/r\ge1/2$. (ii) In $\mathbb Z/N$, $N\ge8$, $D=\{0,\dots,\lfloor N/4\rfloor-1\}$ gives $M=\lfloor N/4\rfloor$ and $\alpha>1/2$. (iii) If $G$ has a normal subgroup $H$ of prime index $r\ge5$ and $g\notin H$, then $D=\bigcup_{t=0}^{m-1}g^tH$ with $m=\lfloor(r+2)/4\rfloor$ gives $M\ge N/5$ and $\alpha>1/2$. Every nontrivial solvable group has a normal subgroup of prime index, so it has a separated domain with $M\ge N/5$ and $\alpha\ge1/2$ (by (i) for index 2 or 3, by (iii) otherwise).*

**Proposition 4 (baseline with secret injections).** *For $1\le M\le N/2$ let the key be $(\iota_0,\iota_1,K)$, uniform over pairs of injections $\iota_0,\iota_1:[M]\to G$ with disjoint images and $K\in G$, and $F(x)=K\,\pi(\iota_0(x))^{-1}\pi(\iota_1(x))$. Then:*

1. *$\mathrm{Adv}^{\mathrm{base}}(q_\pi,q_c)=\mathrm{Adv}^{\mathrm{base}}(0,q_c)$ for all $q_\pi$, and $\mathrm{Adv}^{\mathrm{base}}(0,1)=0$;*
2. *for $N\ge4$, $M\ge2$, with $r_G(y_1,y_2)=\#\{k\in G\setminus\{y_1,y_2\}:k^{-1}y_1k^{-1}y_2=1\}$,*
$$\mathrm{Adv}^{\mathrm{base}}(0,2)=\frac{1}{N^2(N-1)(N-2)(N-3)}\sum_{y_1\ne y_2}\bigl(3(N-2)-N\,r_G(y_1,y_2)\bigr)_+\le\frac{3}{N(N-3)},$$
*with equality $3/(N(N-3))$ for $G=\mathbb F_2^n$ and value $2/(N(N-2))$ for odd $N$;*

3. *for $N\ge64$ and $q_c\le\min(M,N/64)$, $\mathrm{Adv}^{\mathrm{base}}(0,q_c)\le65q_c^2/N^2$.*

**Lemma 5 (pairs of points and a large forbidden set).** *Let $N\ge192$, $\widetilde F\subseteq G$ with $\tilde f=|\widetilde F|\le33N/192$, $1\le k\le N/192$ and $\lambda_1,\dots,\lambda_k\in G\setminus\{1\}$. Let $\mathcal S$ be the number of $(P_1,Q_1,\dots,P_k,Q_k)\in(G\setminus\widetilde F)^{2k}$ with $2k$ distinct entries and $P_j^{-1}Q_j=\lambda_j$, and $\gamma'=\frac1N\sum_{j<i}(\mathbf 1[\lambda_i=\lambda_j]+\mathbf 1[\lambda_i=\lambda_j^{-1}])$. Then*
$$\mathcal S\ge N^k\prod_{i=1}^k\Bigl(1-\frac{\tilde f+2(i-1)}N\Bigr)^2\exp\Bigl(-19.65\frac{\tilde f^2k}{N^2}-170.4\frac{k^2}{N^2}-\Bigl(14.09\frac{\tilde f^2}N+90.2\frac kN\Bigr)\gamma'\Bigr).$$

**Computational result 6.** *The programs in `verify/` confirm in exact arithmetic: the formula and the equality cases of Proposition 4(2) on 10 groups of order 4 to 8 (cyclic, $\mathbb F_2^2$, $\mathbb F_2^3$, $S_3$, the dihedral group of order 8, the quaternion group), by enumeration and by rod counts; Theorem 1(1) for the three-key construction over $\mathbb Z/4$ and $\mathbb F_2^2$ (with $D$ a subgroup of index 2) by computing the optimal adaptive advantage over every interleaving of forward, inverse and construction queries, for budgets $(q_\pi,q_c)$ with $q_\pi\le2$, $q_c\le2$; identity (3.2) of the proof of Theorem 1(2) against direct enumeration of the values of $\pi$ at the construction inputs, for 1880 pairs of a transcript and a key over three groups of order 8; Lemma 5 on 65 instances with $N\in\{192,384\}$, $\tilde f$ up to $33N/192$ and $k\le2$ over cyclic and dihedral groups; the bound $\alpha/N$ on the ideal acceptance probability in Theorem 1(3) for 9 permutations over three groups of order 8; Proposition 3(ii) for $8\le N<400$ and the inequalities of Proposition 3(iii) for primes $r<20000$; and the numerical constants of the proofs. Each value is computed by both programs except identity (3.2) and the constants (Method A only).*

These checks test the statements on finite cases; for Theorem 1(2) and Lemma 5 they cover only small parameters and do not check the proofs.

\newpage

# 3. Proofs

**Proof map.**

| Statement | Uses |
|---|---|
| Lemma 7 (coefficient H) | standard |
| Lemma 5 | greedy placement of [Cl26, Section 4] with the forbidden set placed first |
| Proposition 4 | Lemma 7, [Cl26, Theorem 3.1] |
| Theorem 1(1) | Lemma 7, translation invariance |
| Theorem 1(2) | Lemma 7, bad events (Step 1), Lemma 5 (Step 2) |
| Theorem 1(3) | union bound, Chebyshev's inequality |
| Proposition 3 | counting cosets |

## 3.1 The coefficient-H technique

**Lemma 7.** *Consider a construction $F_K[\pi]$ with key $K$ uniform on $\mathcal K$ and independent of $\pi$. For a deterministic distinguisher, let $\mathcal T$ be the set of attainable transcripts (all query–answer pairs) and $p_{\mathrm{re}},p_{\mathrm{id}}$ their probabilities in the two worlds. Then (i) the advantage is at most $\mathbb E_{\tau\sim p_{\mathrm{id}}}\bigl(1-\mathbb E_K\rho(\tau,K)\bigr)_+$ with $\rho(\tau,K)=p_{\mathrm{re}}(\tau\mid K)/p_{\mathrm{id}}(\tau)$; (ii) a transcript with $f$ permutation pairs (forming a partial injection) and $q_c$ construction pairs has $p_{\mathrm{id}}(\tau)=1/((N)_fN^{q_c})$.*

*Proof.* Distinguishers may be taken deterministic and non-redundant. The advantage is $\sum_{\tau\in\mathcal T_1}(p_{\mathrm{re}}-p_{\mathrm{id}})\le\sum_\tau(p_{\mathrm{id}}-p_{\mathrm{re}})_+$ up to exchanging the roles of the outputs 0 and 1, and $p_{\mathrm{re}}(\tau)=\mathbb E_Kp_{\mathrm{re}}(\tau\mid K)$. In the ideal world $\tau$ occurs exactly when $\pi$ agrees with its $f$ pairs ($(N-f)!$ of $N!$ permutations) and $R$ with its $q_c$ pairs. $\square$

## 3.2 Proof of Lemma 5

Draw $g_0,\dots,g_k$ independently and uniformly from $G$, and put $B_0=g_0\widetilde F$ and $B_j=g_j\{1,\lambda_j\}$ ($1\le j\le k$). Left multiplication by $g_0^{-1}$ shows that $Z=\Pr[B_0,\dots,B_k\text{ pairwise disjoint}]=\mathcal S/N^k$. For $j<i$, $|B_i\cap B_j|\le2$ and $|B_i\cap B_j|=2$ exactly when $B_i=B_j$, so
$$\mathbb E(|B_i\cap B_j|-1)_+=\Pr[B_i=B_j]=\tfrac1N\bigl(\mathbf 1[\lambda_i=\lambda_j]+\mathbf 1[\lambda_i=\lambda_j^{-1}]\bigr).$$


We run the greedy process of [Cl26, Section 4]: $U_0=B_0$, and for $j=1,\dots,k$ the set $B'_j$ has the law $\mu_j$ of $B_j$ conditioned to avoid $U_{j-1}$, and $U_j=U_{j-1}\cup B'_j$. With $a_i(U)=\Pr[B_i\cap U=\emptyset]$, $Z=\mathbb E\prod_ia_i(U_{i-1})$ and $\ln Z\ge\sum_i\mathbb E\ln a_i$ by Jensen. Put $\sigma_j=\tilde f+2j$ and $\theta_0=8/5$. Since $|U_{i-1}|=\sigma_{i-1}<35N/192$, $a_i(U_{i-1})\ge1-2|U_{i-1}|/N>61/96>5/8=1/\theta_0$, so conditioned laws are at most $\theta_0$ times the unconditioned ones. All laws are invariant under left multiplication, so $\Pr[x\in U_{i-1}]=\sigma_{i-1}/N$ for every $x$ and the forecast of [Cl26] is $b_i=(1-\sigma_{i-1}/N)^2>1/\theta_0$.

Let $u_0\equiv\tilde f/N$ and $u_j\equiv2/N$ be the point marginals, $Q_j(x,y)=\Pr[x,y\in B_j]$, $K_j$ the matrix $Q_j$ with zero diagonal, $L_j=\theta_0K_j+\theta_0^2u_ju_j^\top$ for $j\ge1$, $K_{>j}=\sum_{i>j}K_i$, $L_{>j}=\sum_{i>j}L_i$ and $\Gamma_j=\sum_{t\ge1}L_{>j}^t$ ($j\ge0$; $B_0$ does not enter $K_{>0},L_{>0},\Gamma_0$), and $v_j=(I+\Gamma_j)u_j$. The rows of $K_j$ ($j\ge1$) sum to $2/N$ and those of $u_ju_j^\top$ to $4/N$, so the rows of $L_{>0}$ sum to at most $k(2\theta_0+4\theta_0^2)/N=336k/(25N)\le7/100$, those of $\Gamma_j\le\Gamma_0$ to at most $7/93$, and $\|I+\Gamma_0\|<1.076$, $\|I+\frac12\Gamma_0\|<1.038$; the rows of $Q_0$ sum to $\tilde f^2/N$ and those of $Q_{>0}=\sum_{j\ge1}Q_j$ to $4k/N$, and $\|K_{>j}\|\le2k/N$. Put $m=2k/N\le1/96$.

*Concentration.* As in [Cl26, Lemma 4.3], $\psi_j=T_{j+1}\cdots T_{i-1}a_i$ gives the martingale $\mathbb E[a_i\mid U_j]$. At $j=0$ it is constant, because $\psi_0$ is invariant and $U_0=g_0\widetilde F$; for $j\ge1$, $\psi_j$ is $(I+\Gamma_j)u_i$-Lipschitz (with $\theta_0$ in place of $\theta$ in [Cl26, Lemma 4.2]), each entry of $(I+\Gamma_j)u_i$ is at most $1.076\cdot2/N$, and $|B'_j|=2$, so the increments are at most $1.076\cdot4/N$. Summing the conditional variances over $1\le j<i\le k$ gives $\sum_i\mathrm{Var}\,a_i\le8\cdot1.076^2k^2/N^2$, and $\sum_i(\ln\mathbb Ea_i-\mathbb E\ln a_i)\le\frac{\theta_0^2}2\sum_i\mathrm{Var}\,a_i<11.86\,k^2/N^2$.

*Forecasts.* As in [Cl26, Lemma 4.4], $\mathbb Ea_i\ge b_i+g_i-h_i$ with $g_i\ge0$, so $\ln\mathbb Ea_i\ge\ln b_i-\theta_0h_i$ (the slope of $\ln$ on $[1/\theta_0,1]$ is at most $\theta_0$). The step $j=0$ is not conditioned, so its contribution carries the factor 1 in place of $\theta_0$, and the steps $j\ge1$ carry $\theta_0$:
$$\sum_ih_i\le\mathrm{tr}\bigl(Q_0(I+\tfrac12\Gamma_0)K_{>0}\Gamma_0\bigr)+\tfrac32\langle v_0,K_{>0}v_0\rangle+\theta_0\sum_{j=1}^{k-1}\Bigl(\mathrm{tr}\bigl(Q_j(I+\tfrac12\Gamma_j)K_{>j}\Gamma_j\bigr)+(\theta_0+\tfrac12\theta_0^2)\langle v_j,K_{>j}v_j\rangle\Bigr).$$

*Traces.* We have $\mathrm{tr}(K_i^2)\le4/N$ and $\mathrm{tr}(K_iK_j)=2\Pr[B_i=B_j]$, so $\|K_{>0}\|_F^2\le2m+4\gamma'$. Also $\|\sum_{i\ge1}u_iu_i^\top\|_F=2m\le\sqrt{2m}/\sqrt{48}<0.1444\sqrt{2m+4\gamma'}$, hence $\|L_{>0}\|_F\le(\theta_0+0.1444\,\theta_0^2)\sqrt{2m+4\gamma'}<1.97\sqrt{2m+4\gamma'}$ and $\|\Gamma_0\|_F\le\|I+\Gamma_0\|\,\|L_{>0}\|_F<2.12\sqrt{2m+4\gamma'}$. With $\mathrm{tr}(XY)\le\|X\|_F\|Y\|_F$:

$$T_0:=\mathrm{tr}(Q_0(I+\frac12\Gamma_0)K_{>0}\Gamma_0)\le\frac{\tilde f^2}N\cdot1.038\cdot2.12\,(2m+4\gamma')<8.803\Bigl(\frac{\tilde f^2k}{N^2}+\frac{\tilde f^2}N\gamma'\Bigr),$$

$$T'_0:=\frac32\langle v_0,K_{>0}v_0\rangle\le\frac32\cdot\frac{2k}N\cdot1.076^2\frac{\tilde f^2}N<3.474\,\frac{\tilde f^2k}{N^2},$$

$$T_1:=\sum_{j\ge1}\mathrm{tr}\bigl(Q_j(I+\tfrac12\Gamma_j)K_{>j}\Gamma_j\bigr)\le\mathrm{tr}\bigl((I+\Gamma_0)Q_{>0}(I+\tfrac12\Gamma_0)K_{>0}L_{>0}\bigr),$$
and the right-hand side is at most
$$1.076\cdot1.038\cdot1.97\cdot\frac{4k}N\,(2m+4\gamma')<35.21\Bigl(\frac{k^2}{N^2}+\frac kN\gamma'\Bigr),$$

$$T'_1:=(\theta_0+\frac12\theta_0^2)\sum_{j\ge1}\langle v_j,K_{>j}v_j\rangle\le2.88\cdot\frac{2k}N\cdot k\cdot1.076^2\frac4N<26.68\,\frac{k^2}{N^2}.$$


So $\sum_ih_i\le T_0+T'_0+\theta_0(T_1+T'_1)$, and with the concentration bound
$$\sum_i(\ln b_i-\mathbb E\ln a_i)\le\theta_0(T_0+T'_0)+\theta_0^2(T_1+T'_1)+11.86\frac{k^2}{N^2}.$$
Collecting coefficients: $1.6(8.803+3.474)<19.65$ for $\tilde f^2k/N^2$; $1.6\cdot8.803<14.09$ for $\tilde f^2\gamma'/N$; $2.56(35.21+26.68)+11.86<170.4$ for $k^2/N^2$; and $2.56\cdot35.21<90.2$ for $k\gamma'/N$. Since $\ln Z\ge\sum_i\mathbb E\ln a_i$ and $\prod_ib_i=\prod_i(1-\frac{\tilde f+2(i-1)}N)^2$, this is the lemma. $\square$

## 3.3 Proof of Proposition 4

(1) For fixed $\pi$, $(\iota_0,\iota_1)\mapsto(\pi\circ\iota_0,\pi\circ\iota_1)$ permutes the pairs of injections with disjoint images, so the construction has the same law as $x\mapsto KU(x)^{-1}V(x)$ with $(U,V)$ uniform and independent of $\pi$; permutation queries can be simulated by the distinguisher. One output is uniform because $K$ is.

(2) For $q_c$ distinct queries with outputs $y_1,\dots,y_{q_c}$ (set $Y$), the real probability is $\frac1N\sum_{k\in G\setminus Y}\mathcal S_\emptyset(k^{-1}y_1,\dots,k^{-1}y_{q_c})/(N)_{2q_c}$, where $\mathcal S_\emptyset$ is the count of Lemma 5 with $\widetilde F=\emptyset$ (for $k\in Y$ some quotient is 1 and the count is 0), so
$$\frac{p_{\mathrm{re}}}{p_{\mathrm{id}}}=\frac{N^{q_c}}{N(N)_{2q_c}}\sum_{k\in G\setminus Y}\mathcal S_\emptyset(k^{-1}y_1,\dots,k^{-1}y_{q_c}).\tag{3.1}$$
For $q_c=2$ and $y_1\ne y_2$, $\lambda_i=k^{-1}y_i$ are distinct and non-trivial; after choosing $P_1$ ($N$ ways), $P_2$ must avoid $\{P_1,P_1\lambda_1,P_1\lambda_2^{-1},P_1\lambda_1\lambda_2^{-1}\}$, which has 3 elements if $\lambda_1\lambda_2=1$ and 4 otherwise. Hence $\sum_k\mathcal S_\emptyset=N(N-2)(N-4)+Nr_G(y_1,y_2)$ and $1-p_{\mathrm{re}}/p_{\mathrm{id}}=\frac{3(N-2)-Nr_G(y_1,y_2)}{(N-1)(N-2)(N-3)}$; for $y_1=y_2$, $\mathcal S_\emptyset(\lambda,\lambda)\ge N(N-3)$ and the ratio exceeds 1. The advantage of a non-adaptive distinguisher with two queries is the total variation distance $\sum_{y_1,y_2}N^{-2}(1-p_{\mathrm{re}}/p_{\mathrm{id}})_+$, and adaptivity does not help without primitive queries (the second query is just another construction input). This is the formula; $r_G\ge0$ gives the bound, $r_G=0$ on $\mathbb F_2^n$ (where $k^{-1}y_1k^{-1}y_2=y_1+y_2\ne0$) gives equality, and for odd $N$ squaring is a bijection of $G$, so $r_G(y_1,y_2)=1$ for $y_1\ne y_2$, which gives $2/(N(N-2))$.

(3) By [Cl26, Theorem 3.1] applied to $q_c$ independent uniformly translated pairs $\{g,g\lambda_j\}$ in $\Omega=G$ (left-invariant, $n_j=w_j=2$, $s=8q_c/N\le1/8$, $m=2q_c/N$, forecasts $b_i=(1-2(i-1)/N)^2$), $\mathcal S_\emptyset\ge N^{q_c}e^{-64q_c^2/N^2}\prod_i(1-2(i-1)/N)^2$. With $|G\setminus Y|\ge N-q_c$ and $N^{2q_c}\prod_i(1-\frac{2(i-1)}N)^2/(N)_{2q_c}=\prod_i(1+\frac1{N-2i+1})\ge1+\frac{q_c}N$, (3.1) is at least $(1-q_c^2/N^2)e^{-64q_c^2/N^2}\ge1-65q_c^2/N^2$, and Lemma 7 gives the bound. $\square$

## 3.4 Proof of Theorem 1

**(1)** One output is masked by the uniform $K_2$, independent of $\pi$. For $q_\pi=0$, the $2q_c$ inputs $K_0d_{x_i},K_1d_{x_i}$ are distinct for every key in $\mathcal K$, so $\rho(\tau,K)=\frac{N^{q_c}}{(N)_{2q_c}}\mathcal S_\emptyset((K_2^{-1}y_i)_i)$, whose average over $K_2$ is (3.1). For one permutation pair $(u^*,v^*)$, left translation acts freely on the solutions counted by $\mathcal S_\emptyset$ (orbits of size $N$): if $u^*$ is none of the construction inputs, a fraction $(N-2q_c)/N$ of them avoid $v^*$; if $u^*$ is an input of query $i_0$, the value at the other input of that query is forced and exactly a fraction $1/N$ of the solutions match. In both cases $\rho(\tau,K)$ equals its value for $q_\pi=0$, so $\mathrm{Adv}(1,q_c)=\mathrm{Adv}(0,q_c)$.

**(2)** Let $f=q_\pi$; by (1) we may assume $f\ge2$ and $q_c\ge2$. Fix an attainable transcript $\tau$ with permutation pairs $v^*:F_{\mathrm{in}}\to F_{\mathrm{out}}$ ($|F_{\mathrm{in}}|=f$) and construction pairs $(x_i,y_i)$, and a key $K\in\mathcal K$. Put $u_i=K_0d_{x_i}$, $w_i=K_1d_{x_i}$, and split the queries into $I_{11},I_{10},I_{01},I_{00}$ according to whether $u_i$ and $w_i$ lie in $F_{\mathrm{in}}$. For $i\in I_{10}$ the value $\pi(w_i)=v^*(u_i)K_2^{-1}y_i$ is forced, and for $i\in I_{01}$ the value $\pi(u_i)=v^*(w_i)y_i^{-1}K_2$; call these the *pinned values* $Z_{\mathrm{pin}}$, $h=|I_{10}|+|I_{01}|$ and $k=|I_{00}|$. The key is *bad* if $I_{11}\ne\emptyset$ ($\mathcal B_{11}$), or a pinned value lies in $F_{\mathrm{out}}$ ($\mathcal B_{\mathrm P1}$), or two pinned values coincide ($\mathcal B_{\mathrm P2}$). For a good key with $K_2\notin\{y_i:i\in I_{00}\}$, $\widetilde F=F_{\mathrm{out}}\sqcup Z_{\mathrm{pin}}$ has size $\tilde f=f+h\le N/6+N/192=33N/192$, and counting the values of $\pi$ at the remaining $2k$ inputs gives
$$\rho(\tau,K)=\frac{N^h}{(N-f)_h}\cdot\frac{N^k}{(N-\tilde f)_{2k}}\cdot\mathcal S_{\widetilde F}\bigl((K_2^{-1}y_i)_{i\in I_{00}}\bigr).\tag{3.2}$$

*Step 1 (bad keys).* For fixed $\tau$, $(K_0,K_1)$ is uniform on a set of size $\alpha N^2$ with uniform marginals. $\Pr_K[\mathcal B_{11}]\le q_cf^2/(\alpha N^2)$ (both inputs of one query in $F_{\mathrm{in}}$), and $\Pr_K[\mathcal B_{\mathrm P1}]\le2q_cf^2/N^2$ (one input in $F_{\mathrm{in}}$, $K_2$ forced into $f$ values). Let $\tilde h$ be the number of construction inputs in $F_{\mathrm{in}}$ ($h\le\tilde h$). Then $\mathbb E_K\tilde h=2fq_c/N$ and
$$\mathbb E_K\binom{\tilde h}2\le\frac{f^2q_c}N+\frac{f^2q_c^2}{\alpha N^2},\qquad\mathbb E_Kh^2\le\frac{2fq_c}N+\frac{2f^2q_c}N+\frac{2f^2q_c^2}{\alpha N^2}.\tag{3.3}$$
For $\mathcal B_{\mathrm P2}$ fix $K$ and follow the $T=f+q_c$ rounds of the interaction in the ideal world, with $\mathcal F_{t-1}$ the history before round $t$. Let $E_t$ be the event that a new pinned value created in round $t$ coincides with an earlier one, $h_{t-1}$ the number of pinned values before round $t$, and $\tilde h_{t-1}\ge h_{t-1}$ the number of construction inputs in $F_{\mathrm{in}}$ before round $t$. Then $\Pr[\mathcal B_{\mathrm P2}]\le\sum_t\mathbb E\,\Pr[E_t\mid\mathcal F_{t-1}]$. In a construction round the number $\Delta_t$ of new pinned values is fixed by $K$ and the query, and each involves the fresh uniform output, so $\Pr[E_t\mid\mathcal F_{t-1}]\le\Delta_th_{t-1}/N$; in a forward round each new pinned value involves the fresh answer, uniform over at least $N-f$ values, so $\Pr[E_t\mid\mathcal F_{t-1}]\le\Delta_th_{t-1}/(N-f)$. Since $\Delta_t\le\tilde h_t-\tilde h_{t-1}$, $\sum_t\Delta_th_{t-1}\le\sum_t(\tilde h_t-\tilde h_{t-1})\tilde h_{t-1}\le\binom{\tilde h}2$ for the final value $\tilde h$, which depends only on $K$ and the inputs of the transcript; by (3.3), these rounds contribute at most $\frac1{N-f}\mathbb E_K\binom{\tilde h}2\le\frac65(1+\frac1{192})\frac{f^2q_c}{\alpha N^2}$ for every transcript. In an inverse round $\pi^{-1}(v)$ the answer $u$ is uniform over the $N-f_{t-1}\ge N-f$ unused inputs. A new pinned value arises only if $u$ is a construction input, and it coincides with an earlier pinned value at an input $u'\in F_{\mathrm{in}}$ only if $y_x=\phi(y_{x'})$, where $x$ is the query with input $u$, $x'$ the query with input $u'$, and $\phi$ is a bijection of $G$ determined by $K_2$, $v$ and $v^*(u')$ (four combinations of sides). For fixed $u'$ ($\le f$ choices) and $K_2$ ($N$ choices), Cauchy–Schwarz bounds the number of pairs $(x',x)$ with $y_x=\phi(y_{x'})$ by $\sum_zd(z)^2$, $d(z)=\#\{i:y_i=z\}$; each pair fixes the input key of $x'$ (so that $u'$ is an input of $x'$), leaves $\alpha N$ choices of the other input key, and requires $u$ to be one given input. Averaging over $K$ and $u$, the conditional probability in this round is at most $4fN\cdot\alpha N\sum_zd(z)^2/(\alpha N^3(N-f))$, and $\mathbb E_{\mathrm{id}}\sum_zd(z)^2\le q_c+q_c(q_c-1)/N\le2q_c$. Over at most $f$ inverse rounds this is at most $4f^2\cdot2q_c/(N(N-f))\le9.6f^2q_c/N^2$, using $N-f\ge5N/6$. 
Altogether
$$\mathbb E_\tau\Pr_K[\text{bad}]\le\Bigl(1+2+\frac{193}{160}+\frac{48}5\Bigr)\frac{f^2q_c}{\alpha N^2}<13.81\frac{f^2q_c}{\alpha N^2}.$$


*Step 2 (good keys).* Let $\Gamma(Y,K_2)=\frac1N\sum_{i<j}(\mathbf 1[y_i=y_j]+\mathbf 1[K_2^{-1}y_iK_2^{-1}y_j=1])$ (this is $\gamma'$ of Lemma 5 for the quotients $K_2^{-1}y_i$, up to restricting to $I_{00}$) and $\mathcal L=19.65\frac{\tilde f^2k}{N^2}+170.4\frac{k^2}{N^2}+(14.09\frac{\tilde f^2}N+90.2\frac kN)\Gamma$. If $k=0$, (3.2) gives $\rho\ge1$. If $k\ge1$, Lemma 5 in (3.2) and $N^{2k}\prod_i(1-\frac{\tilde f+2i-2}N)^2/(N-\tilde f)_{2k}=\prod_i(1+\frac1{N-\tilde f-2i+1})\ge1+\frac kN$ give $\rho\ge(1+\frac kN)(1-\mathcal L)$ for good keys with $K_2\notin Y_{00}$. Averaging over $K_2$ (a fraction at most $k/N$ lies in $Y_{00}$, and $(1+\frac kN)(1-\frac kN)\ge1-\frac{q_c^2}{N^2}$) and over $(K_0,K_1)$,
$$\bigl(1-\mathbb E_K\rho(\tau,K)\bigr)_+\le1.006\Pr_K[\text{bad}]+\frac{q_c^2}{N^2}+1.006\,\mathbb E_K\mathcal L.$$
By (3.3), $f\ge2$ and $q_c\le N/192$, $\mathbb E_K\tilde f^2=f^2+2f\mathbb Eh+\mathbb Eh^2<1.037f^2/\alpha$ for every $\tau$; $(K_0,K_1)$ and $K_2$ are independent, and under the ideal world $\mathbb E\,\Gamma=q_c(q_c-1)/N^2$ (both indicators have probability $1/N$ for uniform independent outputs). Hence
$$\mathbb E_\tau(1-\mathbb E_K\rho)_+\le1.006\Bigl(13.81+19.65\cdot1.037+\frac{14.09\cdot1.037}{192}\Bigr)\frac{f^2q_c}{\alpha N^2}+\Bigl(1+1.006\bigl(170.4+\tfrac{90.2}{192}\bigr)\Bigr)\frac{q_c^2}{N^2},$$
where the coefficients are below $34.48<36$ and $172.90<175$. Lemma 7 completes the proof.

**(3)** With $q_\pi=N$ the distinguisher learns $\pi$; after four construction queries it accepts if some key in $\mathcal K$ is consistent with the outputs. The real world is always accepted. In the ideal world, for fixed $\pi$ each key is consistent with probability $N^{-4}$, so acceptance has probability at most $|\mathcal K|/N^4=\alpha/N$.

For the second statement, the distinguisher queries $\pi$ on a uniformly random set $F_{\mathrm{in}}$ of $q_\pi$ inputs and the construction on $q_c$ inputs, and accepts if some key in $\mathcal K$ has at least four queries with both inputs in $F_{\mathrm{in}}$, all consistent. In the ideal world, for each of the $\alpha N^2$ pairs $(K_0,K_1)$ and each of the $\binom{q_c}4\le q_c^4/24$ quadruples, the eight inputs lie in $F_{\mathrm{in}}$ with probability at most $(q_\pi/N)^8$, and for each of the $N$ values of $K_2$ the four outputs agree with probability $N^{-4}$; so acceptance has probability at most $\frac{\alpha}{24N}(q_\pi^2q_c/N^2)^4\le\frac{10^4}{24N}<\frac{417}N$. In the real world the true key has $d^*$ such queries, with mean $\mu=q_c\frac{q_\pi(q_\pi-1)}{N(N-1)}\ge\frac89\cdot9=8$ and pairwise non-positive covariances (sampling without replacement), so $\mathrm{Var}\,d^*\le\mu$ and Chebyshev's inequality gives $\Pr[d^*<4]\le\mu/(\mu-4)^2\le1/2$. $\square$

## 3.5 Proof of Proposition 3

(i) $HH^{-1}=H$. (ii) $D-D=\{-(m-1),\dots,m-1\}$ with $m=\lfloor N/4\rfloor$ has $2m-1<N/2$ elements. (iii) $G/H$ is cyclic of order $r$, generated by $gH$, and $DD^{-1}=\bigcup_{|u|\le m-1}g^uH$ consists of $2m-1$ cosets. For $r=4a+1$, $m=a$, $m/r\ge1/5$ and $2m-1<r/2$; for $r=4a+3$, $m=a+1$, $m/r>1/4$ and $2m-1=2a+1<r/2$. So $M=mN/r\ge N/5$ and $\alpha=1-(2m-1)/r>1/2$. A nontrivial solvable group has a nontrivial abelian quotient $G/[G,G]$, which has a quotient of prime order, giving a normal subgroup of prime index. $\square$

# 4. Verification

The archive contains three programs in `verify/` (Python 3.10 or later, standard library only; exact `int` and `fractions.Fraction` arithmetic; each refuses to run under `python3 -O`):

- `micro_test.py` (Method A): enumeration for Proposition 4(2); optimal adaptive advantages of the three-key construction by dynamic programming over transcripts with the list of consistent worlds $(\pi,K)$ passed down; identity (3.2) against enumeration of the values of $\pi$ at the construction inputs; exact counts for Lemma 5 with $e^{-x}$ bounded above by a Taylor partial sum; the ideal acceptance probability of Theorem 1(3) by enumerating the image of the key map; Proposition 3; the constants. `--base` runs five base cases, and `--mutate` asserts the false identity $\mathrm{Adv}(2,2)=\mathrm{Adv}(0,2)$ over $\mathbb Z/4$ (the true values are $7/12$ and $1/2$) and must fail.
- `verify_independent.py` (Method B, no shared code): Proposition 4(2) by rod counts; the adaptive advantages with real-world probabilities recomputed from scratch for every transcript; Lemma 5 counts by inclusion–exclusion over the forbidden set and its translates; the ideal acceptance probability by normalising output tuples; Proposition 3(iii) by closed forms.
- `stress.py`: compares Method A with Method B (90 values), six boundary cases ($\tilde f=33N/192$ and $k=N/192$ at $N=384$; $N=192$; $q_c=M$; $N=8$ in Proposition 3(ii)), and 12 mutated statements, each of which must be refuted by its own assertion (among them: primitive queries never help, Lemma 5 without its loss factor or beyond its range, identity (3.2) without its pinned factor or with the factors of a pinned value in the wrong order, the wrong number of cosets in Proposition 3(iii)).

Expected last lines (logs from a fresh unzip in `logs/`):

- `MICRO_TEST_OK: baseline=10 threekey=2 lemma5=65 consistency=9 primes=2260 identity2=1880 constants=ok`
- `VERIFY_INDEPENDENT_OK: baseline=10 threekey=2 lemma5_counts=65 consistency=9 prime_cases=9998`
- `STRESS_OK: 90 exact cross-checks (Method A = Method B), 6 boundary cases, 12 mutations rejected, -O refused by 4 scripts.`
- `BASE_CASE_OK: 5/5 base-case controls verified in exact integer/rational arithmetic.`

Running time: under 10 seconds for all programs together on one core of an Apple-silicon laptop.

What the code does not check: the proofs of Section 3; Theorem 1(2) itself, which concerns $N\ge192$, beyond identity (3.2) and Lemma 5 at small parameters; the second part of Theorem 1(3).

# 5. Scope and limits

- The bound of Theorem 1(2) concerns the regime $q_\pi\le N/6$, $q_c\le N/192$; with equal budgets $q_\pi=q_c=q$ it gives security up to order $N^{2/3}$ total queries, like the constructions in Table 1. The improvement is the absence of the terms $q_\pi q_c^2/N^2$ and $q_c^3/N^2$, not a better total-query threshold. The constants 36, 175, 192 and $33/192$ are not optimized.
- In a group whose smallest proper subgroup index is $r$, Proposition 3(i) gives $M=N/r$ (every group of composite order has a proper non-trivial subgroup; groups of prime order are cyclic, where (ii) applies). The bound of Theorem 1(2) carries the factor $1/\alpha\le2$.
- The construction uses three group elements of key with the constraint $K_1^{-1}K_0\notin DD^{-1}$; for bit strings with $D$ a subgroup of index 2 this means $K_0\oplus K_1$ lies outside a hyperplane. We do not analyse multi-user security, quantum attacks or related keys.
- We read at full text [CLM19], [ST23], [DNT21], [GGLN26], [WT26], [Bha26] and Table 1, equation (10) and Theorem 2 of [Men25]; the other works in Section 1.3 were read for their stated bounds only. [ZHWLW26] could not be accessed.
- The proofs are on paper; nothing is formalized. The programs check finite cases only.
- This record covers one part of a larger project; the related questions on non-equations with many forbidden values and on groups of the form $(\mathbb Z/\ell^2\mathbb Z)^r$ are not treated here.

# 6. AI disclosure

Text, proofs and code were produced with substantial help from AI systems; the author directed the work.

# References

[Bha26] R. Bhaumik. Short-input random oracles (and PRFs) over abelian groups: new generalisations and better bounds. Cryptology ePrint Archive, Report 2026/2940, <https://eprint.iacr.org/2026/2940>.

[CJNNS25] B. Cogliati, A. Jha, J. Naccache, M. Nandi and A. Saha. On the number of restricted solutions to constrained systems and their applications. ASIACRYPT 2025, LNCS, Springer. doi:10.1007/978-981-95-5018-0_18. Full version: Cryptology ePrint Archive, Report 2024/1163 (Theorem 4 read there).

[CDNPS23] B. Cogliati, A. Dutta, M. Nandi, J. Patarin and A. Saha. Proof of mirror theory for a wide range of $\xi_{\max}$. EUROCRYPT 2023, LNCS, Springer. doi:10.1007/978-3-031-30634-1_16. Full version: Cryptology ePrint Archive, Report 2022/686 (Open Problem 4 read there).

[Cl26] Claude. A short proof of Patarin's mirror theorem. Note 000108, anthropics/crypto-notes, December 2026, commit a9d52cd52f439085d5bcb306a8c318cd258878e9, <https://github.com/anthropics/crypto-notes/tree/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000108-short-proof-mirror-theorem>.

[CLM19] Y. L. Chen, E. Lambooij and B. Mennink. How to build pseudorandom functions from public random permutations. CRYPTO 2019, LNCS, Springer. doi:10.1007/978-3-030-26948-7_10.

[DNT21] A. Dutta, M. Nandi and S. Talnikar. Permutation based EDM: an inverse free BBB secure PRF. IACR Transactions on Symmetric Cryptology 2021(2). doi:10.46586/tosc.v2021.i2.31-70.

[GGLN26] C. Guo, J. Guo, X. Li and W. Nan. Upper bound on information-theoretic security of permutation-based pseudorandom functions. Cryptology ePrint Archive, Report 2026/286, <https://eprint.iacr.org/2026/286>.

[Men25] B. Mennink. Minimized PRFs from public permutations. IACR Transactions on Symmetric Cryptology 2025(3), 230–260. doi:10.46586/tosc.v2025.i3.230-260.

[Pul26] A. R. Pullagurla. Patarin's mirror inequality for distinct solutions of group equations: where it fails in cyclic and abelian groups, and many forbidden values. Zenodo, 2026. doi:10.5281/zenodo.25763152.

[ST23] F. Sibleyras and Y. Todo. Keyed sum of permutations: a simpler RP-based PRF. CT-RSA 2023, LNCS, Springer. doi:10.1007/978-3-031-30872-7_22.

[WT26] X. Wang and H. Tan. Optimal indifferentiability of permutation sums and masked differences. Cryptology ePrint Archive, Report 2026/3436, <https://eprint.iacr.org/2026/3436>.

[ZHWLW26] P. Zhang, H. Hu, P. Wang, Y. Luo and L. Wu. Minimizing beyond-birthday-bound secure permutation-based pseudorandom function. Discrete Mathematics 349(4) (2026), 114903. doi:10.1016/j.disc.2025.114903.
