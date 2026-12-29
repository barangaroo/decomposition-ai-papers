# Abstract {-}

A linear code $C=\ker H\le\mathbb{F}_p^N$ covers $\mathbb{F}_p^N$ at Lee radius $R$ if every syndrome in $\mathbb{F}_p^s$ is $He$ for some $e$ of Lee weight at most $R$; its density is $|C|\,V^{\mathrm{Lee}}_p(N,R)/p^N\ge1$. **Theorem 1:** for every odd prime $p$ and every $R\ge2$, the shortest such codes of codimension $s$ have density at most $2^{R-1}+o(1)$ as $s\to\infty$ through all integers. The bound does not depend on $p$. Direct sums of the $1$-perfect Golomb–Welch codes have asymptotic density $(R+\gamma(p-1))^R/(R!\,p^\gamma)$ at codimension $s\equiv\gamma \pmod R$, larger than $2^{R-1}$ except at $R=2$, $\gamma=0$, where both equal $2$ (Proposition 5); difference bases in $\mathbb{F}_p^s$ (Li–Yip; Kozma–Lev) give Lee radius-$2$ codes of density $2$ in even codimension and at most $32/3$ in every codimension, and direct sums of all these blocks stay above $2^{R-1}$ in every case we computed (Computational result 8). **Theorem 2:** for $p=5$, $R=2$ two explicit seeds give density at most $242/125=1.936$ in every large codimension and $1058/625=1.6928$ in even codimensions. **Theorem 3:** for $q$-ary Hamming coverings ($q\ge3$ a prime power) the same construction gives density at most $(q-1)^{R-1}$ in every large codimension, and hence $(R-1)$-saturating sets in $\mathrm{PG}(s-1,q)$ of size $(1+o(1))(R!\,q^s/(q-1))^{1/R}$. We claim no improvement for $q\ge4$: at $R=2$ the families tabulated by Davydov, Giulietti, Marcugini and Pambianco are better for every $q\le16$, and at $q=3$ known families are better for $R\le10$. For $q=3$ and $R\ge11$ the bound is below every direct sum of the ternary families we compare with (Computational result 6). **Theorem 4** is a counting inequality; for $\Gamma=\{\pm1\}$ (every odd $q$) and for $R=2$ it indicates, heuristically, why the method loses the factor $\gamma_0^{R-1}$; it is not a lower bound on covering density. The construction follows Jian's proof that binary linear codes reach density $1$ (random columns with many disjoint representations, a simultaneous lift by hyperplanes, field-extension replication), with the nonzero columns grouped into orbits under a group $\Gamma$ of scalars: $\Gamma=\{\pm1\}$ for the Lee metric, $\Gamma=\mathbb{F}_q^\times$ for the Hamming metric. The proofs are on paper; two separate exact programs check six parity-check matrices (up to $390{,}625$ syndromes each), and the seeds of Theorem 2 are checked by two separately written checkers. Preprint, not peer reviewed.

# Introduction and prior work

Let $q$ be a prime power, $R\ge1$, and $H\in\mathbb{F}_q^{s\times N}$ a parity-check matrix of rank $s$. The code $\ker H$ has covering radius at most $R$ in a metric $w$ when every vector of $\mathbb{F}_q^s$ equals $He$ with $w(e)\le R$, and its covering density is $V(N,R)/q^s$, where $V(N,R)$ is the size of the ball of radius $R$ in $\mathbb{F}_q^N$. For fixed $q$ and $R$, the question is how small this density can be as $s\to\infty$.

*Binary codes.* Green asked whether the least asymptotic density $f(R)$ of binary linear codes tends to infinity with $R$ [Gre, Problem 40, pp. 20–21]; direct sums of $R$ Hamming codes give $f(R)\le R^R/R!$. Jian proved $f(R)=1$ for every $R$, with the minimum length $\ell_2(r,R)\sim(R!\,2^r)^{1/R}$ in every redundancy class [Jia26, Theorem 1.1]. His proof combines a random list of columns in which every syndrome has $Q+1$ pairwise disjoint representations by $R$ columns [Jia26, Lemma 3.1], a lift that assigns to each column a block of columns so that the $Q+1$ representations of a syndrome cover the $Q+1$ hyperplanes through a common subspace of codimension two over $\mathbb{F}_Q$ [Jia26, Lemma 4.1], and field-extension replication of a seed [Jia26, Lemma 2.1]. Norm90732 gave a Lean 4 proof that $f(R)=1$ for every $R$, built from exact-weight templates, finite-field interpolation, independent planes at the heads and a reserve that covers the remaining syndromes [Nor26]. Neither work is refereed.

*Nonbinary Hamming codes.* For $q\ge3$, Davydov, Giulietti, Marcugini and Pambianco survey the linear covering codes known in 2009 and the $q^m$-concatenating constructions, and pose the problem of families whose density is bounded independently of $q$ as $q\to\infty$ in every codimension class [DGMP11, Section I, Open Problems 1 and 2]. Davydov, Marcugini and Pambianco record that this is open for general $q$ when $s\not\equiv0\pmod R$ [DMP24, Section 1] and give, for $s=tR+1$ and large $q$, lengths $\sqrt[R]{R!/R^{R-2}}\,q^{(s-R)/R}\sqrt[R]{\ln q}\,(1+o(1))$ [DMP24, Theorem 1.1]. That regime ($q\to\infty$) is not the one studied here: our bounds grow with $q$ and say nothing about it. For fixed $q=3$, the survey lists radius-$2$ families of density about $25/18$ (even codimension) and $25/24$ (odd codimension), due to Cock–Östergård and Davydov–Östergård [DGMP11, Section V, eqs. (5.4) and (5.8), Table VI], and radius-$3$ direct sums [DGMP11, Section VI, eqs. (6.3) and (6.6)]. The families of [DMP19, Theorems 1 and 2] need $q\ge4$, and those of [DGMP11, Section VII] need $q\ge4$. For arbitrary (nonlinear) codes, Tanaka's preprint states that the minimum density tends to $1$ for every prime-power alphabet and every fixed radius [Tan26]; linear codes are not covered by that statement.

*Lee codes.* For an odd prime $p$ the Lee weight of $x\in\mathbb{F}_p=\mathbb{Z}/p\mathbb{Z}$ is $|x|_L=\min(\tilde x,p-\tilde x)$, $\tilde x\in\{0,\dots,p-1\}$, and $w_L(e)=\sum_j|e_j|_L$. For $p=3$ the Lee and Hamming weights coincide. Golomb and Welch studied perfect Lee codes [GW70]; the $1$-perfect linear codes used here are the kernels of the $t\times\frac{p^t-1}{2}$ matrices that contain one vector from each pair $\{v,-v\}$ of nonzero vectors (Section 5.4 proves the property we use). Their direct sums give radius-$R$ codes in every codimension (Proposition 5). For $R=2$ a second source is difference bases: if $D\subseteq\mathbb{F}_p^s$ satisfies $D-D=\mathbb{F}_p^s$, the matrix with columns $D$ has Lee covering radius at most $2$ and density $V^{\mathrm{Lee}}_p(|D|,2)/p^s\approx2|D|^2/p^s$. Li and Yip prove that the least such $D$ in $\mathbb{F}_p^{2n}$ has size $(1+o(1))p^n$ [LY26, Theorem 1.8], extending Schmutz and Tait [ST25] (as cited in [LY26]); this gives density $2$ in even codimension, the Golomb–Welch value. In every finite group a difference basis of size at most $\frac4{\sqrt3}|G|^{1/2}$ exists, by a theorem of Kozma and Lev [KL92, Theorem 1] as derived in [LY26, Remark 1.2] (Finkelstein, Kleitman and Leighton give the bound $3|G|^{1/2}$ [FKL88], as cited in [LY26, Result 1.1]); this gives density at most $32/3$ in every codimension, which is below the Golomb–Welch value at odd codimension for $p\ge23$. Computational result 8 combines these blocks. We found no other bound on the asymptotic density of linear Lee coverings at fixed radius; the search is not exhaustive.

![Asymptotic covering densities against the radius $R$, on a logarithmic scale; exact values computed by `verify/tables.py`. Blue circles: the bound $2^{R-1}$ of Theorem 1 (Lee metric, every odd prime $p$), which is also Theorem 3 at $q=3$. Red, grey and orange: direct sums of Golomb–Welch codes in the Lee metric, at the worst codimension class for $p=5$ and $p=7$, and at $s\equiv0 \pmod R$ ($R^R/R!$, any $p$); for $p\le13$ adding difference bases does not lower the red and grey curves ($R\le10$). Purple: $p=29$, direct sums of Golomb–Welch codes and difference bases, worst class ($R\le10$; Computational result 8). Green: least density of direct sums of the ternary families of Section 2.3, at the worst and at the best codimension class (Computational result 6). The blue curve lies below green diamonds only from $R=11$ on.](figure1.pdf){width=96%}

*Search.* We found no earlier proof of Theorems 1–4 (arXiv, OpenAlex with Crossref and Semantic Scholar fallbacks, works citing [DGMP11] and [DMP24], zbMATH Open, Zenodo, DataCite, GitHub, open-problem trackers; searched 29–30 December 2026; the dated log ships in the archive). This is not a claim of priority. Several Zenodo records of December 2026 treat Green's binary problem (mostly lower bounds for restricted codes); none treats $q\ge3$ or the Lee metric.

Figure 1 compares Theorems 1 and 3 with these baselines, Table 1 lists them, and Section 7 lists what was checked by computer.


Table 1. Bounds on the asymptotic density of linear coverings at fixed radius $R$ as the codimension $s\to\infty$ ("all $s$": the bound holds in every large codimension, i.e. for $\widetilde\mu$ defined in Section 3).

| Metric, alphabet | Source | Scope | Asymptotic density |
|---|---|---|---|
| Lee, odd prime $p$ | Golomb–Welch codes, direct sums (Prop. 5) | $s=Rt+\gamma$ | $\dfrac{(R+\gamma(p-1))^R}{R!\,p^\gamma}$; $R^R/R!$ at $\gamma=0$; $3.6$ at $p=5$, $R=2$, $\gamma=1$ |
| Lee, odd prime $p$ | **Theorem 1** | all $s$, every $R\ge2$ | $2^{R-1}$ |
| Lee, odd prime $p$, $R=2$ | difference bases [LY26, Thm 1.8]; [KL92] via [LY26, Rem. 1.2] | even $s$; all $s$ | $2$; at most $32/3$ |
| Lee, odd prime $p$ | direct sums of the blocks above (Comp. result 8) | all $s$ | $3.6$ ($p=5$, $R=2$), $34.56$ ($p=5$, $R=4$); above $2^{R-1}$ |
| Lee, $p=5$, $R=2$ | **Theorem 2** | all $s$; even $s$ | $242/125=1.936$; $1058/625=1.6928$ |
| Hamming, $q=3$, $R=2$ | [DGMP11, eqs. (5.4), (5.8), Table VI] | even; odd $s$ | $25/18\approx1.389$; $25/24\approx1.042$ |
| Hamming, $q=3$, $R\ge2$ | direct sums of the families of Section 2.3 (Comp. result 6) | all $s$ | $237.535$ ($R=9$), $465.555$ ($R=10$), $1114.932$ ($R=11$), $2204.558$ ($R=12$) |
| Hamming, $q\ge3$ | **Theorem 3** | all $s$ | $(q-1)^{R-1}$ ($1024$ at $q=3$, $R=11$) |
| Hamming, $3\le q\le16$, $R=2$ | [DGMP11, Table VI] | $\gamma=0,1$ | e.g. $1.504$, $1.587$ ($q=4$); $1.606$, $1.600$ ($q=5$); all below $2.3$, smaller than $q-1$ for $q\ge4$ |
| Hamming, $q\to\infty$ | [DMP24, Theorem 1.1] | $R\ge3$, $s=tR+1$, $c_R=(R!/R^{R-2})^{1/R}$ | length $\sim c_R\,q^{(s-R)/R}(\ln q)^{1/R}$ |
| Hamming, any $q$, nonlinear | [Tan26] (preprint) | all lengths | $1$ |
| Hamming, $q=2$, linear | [Jia26, Theorem 1.1]; [Nor26] | all $s$ | $1$ |

# Results

All four theorems concern fixed $q$ (or $p$) and $R$, with $s\to\infty$. The densities $\underline\mu$, $\widetilde\mu$, $\mu^*$ are defined in Section 3: $\widetilde\mu$ is the $\limsup$ over all codimensions of the least density, $\underline\mu$ the $\liminf$ over lengths, $\mu^*$ the $\limsup$ over lengths.

**Theorem 1 (Lee metric, every odd prime).** For every odd prime $p$ and every integer $R\ge2$,
$$1\le\underline\mu^{\mathrm{Lee}}_p(R)\le\widetilde\mu^{\mathrm{Lee}}_p(R)\le2^{R-1},\qquad \mu^{\mathrm{Lee},*}_p(R)\le2^{R-1}p,$$
and the least length $L^{\mathrm{Lee}}_p(s,R)$ of a linear code of codimension $s$ and Lee covering radius at most $R$ satisfies $L^{\mathrm{Lee}}_p(s,R)\le(1+o(1))(R!\,p^s/2)^{1/R}$ as $s\to\infty$ through all integers.

**Theorem 2 (Lee metric, $p=5$, $R=2$).** $L^{\mathrm{Lee}}_5(2t+1,2)\le11\cdot5^{t-1}$ for $t\ge3$ and $L^{\mathrm{Lee}}_5(2t,2)\le23\cdot5^{t-2}$ for $t\ge4$. Hence $\widetilde\mu^{\mathrm{Lee}}_5(2)\le242/125=1.936$ and $\underline\mu^{\mathrm{Lee}}_5(2)\le1058/625=1.6928$; along even codimensions the least density has $\limsup$ at most $1058/625$.

**Theorem 3 (Hamming metric).** For every prime power $q\ge3$ and every integer $R\ge2$,
$$1\le\underline\mu^{H}_q(R)\le\widetilde\mu^{H}_q(R)\le(q-1)^{R-1},\qquad \mu^{H,*}_q(R)\le q(q-1)^{R-1},$$
and for all sufficiently large $s$ the length function satisfies $\ell_q(s,R)=s_q(s-1,R-1)\le(1+o(1))\bigl(R!\,q^s/(q-1)\bigr)^{1/R}$, where $s_q(s-1,R-1)$ is the least size of an $(R-1)$-saturating set in $\mathrm{PG}(s-1,q)$.

**Theorem 4 (scalar rays through one tuple of fibres).** Let $q\ge3$ be a prime power, $V$ and $K$ finite $\mathbb{F}_q$-vector spaces with $Q=|K|\ge2$, and $\phi_1,\dots,\phi_M:V\to K$ linear maps such that $(\phi_l,\phi_m):V\to K^2$ is onto for all $l<m$. For subsets $T_1,\dots,T_R\subseteq V$ (not necessarily subspaces) put $\kappa=|T_1|\cdots|T_R|\,Q/|V|$.

(a) Let $R=2$, $M=q-1$, $\mathbb{F}_q^\times=\{\alpha_1,\dots,\alpha_{q-1}\}$, $c_m\in K$ and $\theta_m=|(T_1+\alpha_mT_2)\cap\phi_m^{-1}(c_m)|\,Q/|V|$. Then $\theta_l+\theta_m\le\kappa+\sqrt{\kappa/Q}$ for $l\ne m$, and $\sum_{m=1}^{q-1}\theta_m\le\kappa+\binom{q-1}{2}\sqrt{\kappa/Q}$.

(b) Let $q$ be odd, $R\ge2$, $M=2^{R-1}$, let $\alpha^{(1)},\dots,\alpha^{(M)}$ enumerate $\{1\}\times\{\pm1\}^{R-1}\subseteq(\mathbb{F}_q^\times)^R$, $c_m\in K$, and $\theta_m=|(\sum_t\alpha^{(m)}_tT_t)\cap\phi_m^{-1}(c_m)|\,Q/|V|$. Then $\sum_{m=1}^{M}\theta_m\le\kappa+\binom{M}{2}\sqrt{\kappa/Q}$.

**Proposition 5 (direct sums of Golomb–Welch codes).** Let $p$ be an odd prime, $R\ge2$, $0\le\gamma<R$. The direct sum of $R-\gamma$ of the $1$-perfect codes of codimension $t$ and $\gamma$ of codimension $t+1$ has Lee covering radius at most $R$, codimension $s=Rt+\gamma$, and density tending to $D_\gamma=(R+\gamma(p-1))^R/(R!\,p^\gamma)$ as $t\to\infty$. Moreover $D_\gamma\ge R^R/R!\ge2^{R-1}$, with $D_\gamma>2^{R-1}$ unless $\gamma=0$ and $R=2$.

**Computational result 6 (ternary direct sums).** Take the ternary blocks of Section 2.3 (Hamming codes; the radius-$2$ families of [DGMP11, eqs. (5.4), (5.8)]; the radius-$3$ families of [DGMP11, eqs. (6.3), (6.6)] and the family obtained from [DGMP11, Corollary 2.4] with a $[14,7]_33$ code). For $2\le R\le14$ the least asymptotic density of a direct sum of such blocks of total radius $R$, at the worst codimension class, is smaller than $2^{R-1}$ for $R\le10$ and larger for $11\le R\le14$ (for example $237.535<256$ at $R=9$ and $1114.932>1024$ at $R=11$). For every $R\ge12$ it is at least $(5R/6)^R/R!>2^{R-1}$ (Section 5.5).

**Computational result 7 (witnesses).** The six parity-check matrices of Table 3 have full rank and the covering radius stated there: every syndrome ($243$, $729$, $177{,}147$, $390{,}625$, $78{,}125$ and $625$ of them) is $He$ with $e$ of weight at most $2$ in the stated metric, and not every syndrome has weight at most $1$. Their densities are the exact fractions in Table 3. The seed $\mathcal G_{23}$ of Theorem 2 is checked by two separately written checkers, and its replication over $\mathbb{F}_{25}$ (an $8\times575$ matrix, all $390{,}625$ syndromes) by the routines of the second program (Section 7).

**Computational result 8 (Lee direct sums).** Take as blocks the Golomb–Welch codes (radius $1$) and the difference bases of [LY26, Theorem 1.8] (radius $2$, even codimension, length $(1+o(1))p^{s/2}$) and of [KL92] (radius $2$, every codimension, length at most $\frac4{\sqrt3}p^{s/2}$). For $p\in\{5,7,11,13,29\}$ and $2\le R\le10$, every direct sum of such blocks of total radius $R$ has, at the worst codimension class, asymptotic density above $2^{R-1}$ (double-precision minimisation over all decompositions with offsets in a window; that no block outside the window can occur in a minimiser follows from the lower bound $f_r(\delta)\ge\frac r2p^{\delta/r}$ on the length coefficient of each block and the weighted AM–GM inequality, which give total cost at least $\frac{R'}2p^{D/R'}$ for blocks of total radius $R'$ and total offset $D$; the program asserts it).

## What is new and what is not

Theorems 1–3 adapt Jian's construction [Jia26]. The new steps are the grouping of columns into $\Gamma$-orbits (Lemma 7), a lift that works in every characteristic and treats a whole orbit at once by rescaling (Lemma 8), and the observation that $\Gamma=\{\pm1\}$ suffices for the Lee metric, because a vector of Lee weight $R$ and Hamming support $R$ has entries $\pm1$ only (Lemma 2). Theorem 4 is a counting inequality, and its link to the construction is heuristic. In the lift, the $R$ columns chosen for one syndrome are combined with scalars from $\Gamma$. If one tuple of prefix sets must serve all $M=\gamma_0^{R-1}$ normalised scalar patterns, each pattern has to cover its hyperplane class, i.e. $\theta_m=1$ for all $m$, and Theorem 4 then forces $\kappa\ge M-\binom M2\sqrt{\kappa/Q}$; as $Q\to\infty$ this is the factor $\gamma_0^{R-1}$ lost in Theorems 1 and 3. Theorem 4 covers $\Gamma=\{\pm1\}$ over every odd $q$ (part (b), so all of Theorem 1 and Theorem 3 at $q=3$) and $R=2$ for every $q$ (part (a)); for $\Gamma=\mathbb{F}_q^\times$ with $q\ge4$ and $R\ge3$ it says nothing. It is not a lower bound on covering density: Theorem 2 beats $2^{R-1}$ at $R=2$ with fixed seeds, to which Theorem 4 does not apply, and for $p=5$, $R=4$ the direct sum of two codes of Theorem 2 has asymptotic density $\frac83(1058/625)^2\approx7.642<8=2^{R-1}$ at $s\equiv0 \pmod 4$. Theorem 1 is therefore not the best bound for every $p$, $R$ and codimension class.

For $q=3$, $R=2$ the bound $2$ of Theorem 3 is weaker than the known $25/18$ and $25/24$; a $13$-column seed from the ternary Golay code (Table 3) gives $338/243\approx1.391$, also weaker than $25/24$, and is included only as a check of the replication step.

## Proof map

Table 2. Which statement feeds which.

| Statement | Content | Used for | Section |
|---|---|---|---|
| Lemma 1 | parity-check form of covering; length function equals saturating-set size | Thm 3 | 3 |
| Lemma 2 | Lee ball volume; leading term $2^R\binom NR$ for every odd $p$ | Thms 1, 2, Prop 5 | 3 |
| Lemma 3 | codimension sequences versus length sequences | Thms 1–3 | 3 |
| Lemma 4 | replication of a seed over $\mathbb{F}_{q^e}$ | Thms 1–3 | 3 |
| Lemma 5 | the scaled volume equals the seed ratio $A$ | Thms 1–3 | 3 |
| Lemma 6 | bounded differences (McDiarmid) | Lemma 7 | 4 |
| Lemma 7 | random prefixes with $Q+1$ disjoint representations per $\Gamma$-orbit | Lemma 8 | 4 |
| Lemma 8 | simultaneous hyperplane lift, any characteristic, $\Gamma$-equivariant | Thms 1, 3 | 4 |

## The ternary blocks

The length coefficient of a family of ternary codes of radius $r$ and codimension $rt+\delta$ is $f_r(\delta)=\lim_t n/3^t$; the asymptotic density is $2^r r!^{-1} f_r(\delta)^r3^{-\delta}$, and $f_r(\delta+r)=3f_r(\delta)$. The blocks are: Hamming codes, $f_1(0)=1/2$; [DGMP11, eq. (5.4)], $f_2(0)=5/6$ (density $25/18$); [DGMP11, eq. (5.8)], $f_2(1)=5/4$ (density $25/24$); [DGMP11, eq. (6.3)], $f_3(1)=7/4$ (density $343/144$); [DGMP11, eq. (6.6)], $f_3(2)=11/4$ (density $1331/432$); and [DGMP11, Corollary 2.4, eq. (2.11)] applied to the $[14,7]_33$ code of Baicheva and Velikova [BV97] (as cited in [DGMP11, Section VI-B]) with $\ell_3(2m,2)$ from eq. (5.4), which gives length $14\cdot3^m+\tfrac{3^m-1}2+\tfrac52 3^{m-1}+O(3^{m/2})=\tfrac{46}3 3^m+O(3^{m/2})$ at codimension $7+3m$, so $f_3(1)=46/27$ (density $389344/177147\approx2.198$). A direct sum of blocks $(r_i,\delta_i)$ with $\sum r_i=R$, $\sum\delta_i=\gamma$ has radius at most $R$, codimension $Rt+\gamma$ and asymptotic density $2^R(\sum_if_{r_i}(\delta_i))^R/(R!\,3^\gamma)$. Computational result 6 minimises this over all decompositions. Ternary families published after the survey [DGMP11] other than [DMP19] were not included; a better family of radius $2$ or $3$ could lower the green curves of Figure 1.

# Definitions and preliminary lemmas

For $x\in\mathbb{F}_q^N$, $\mathrm{wt}_H(x)$ is the number of nonzero entries. $V^H_q(N,R)=\sum_{k\le R}\binom Nk(q-1)^k$, and $V^{\mathrm{Lee}}_p(N,R)$ is the number of $e\in\mathbb{F}_p^N$ with $w_L(e)\le R$. In either metric, with ball volume $V(N,R)$: a linear code $C\le\mathbb{F}_q^N$ covers at radius $R$ if $C+B(N,R)=\mathbb{F}_q^N$, and its density is $|C|V(N,R)/q^N\ge1$ (the map $C\times B\to\mathbb{F}_q^N$ is onto). Let $m(N)$ be the least density of such a code of length $N$, $\underline\mu(R)=\liminf_N m(N)$, $\mu^*(R)=\limsup_N m(N)$; let $L(s,R)$ be the least $N$ for which some $H\in\mathbb{F}_q^{s\times N}$ has $\{He:e\in B(N,R)\}=\mathbb{F}_q^s$, and $\widetilde\mu(R)=\limsup_{s\to\infty}V(L(s,R),R)/q^s$. In Green's notation $f(R)=\underline\mu^H_2(R)$ [Gre, Problem 40]. The length function $\ell_q(s,R)$ is the least length of a code of codimension $s$ and covering radius exactly $R$ [DGMP11, Section I], and a set of points of $\mathrm{PG}(s-1,q)$ is $(R-1)$-saturating if every point lies in a subspace spanned by $R$ of its points and $R-1$ is the least such number [DGMP11, Section I].

**Lemma 1.** (i) For $H\in\mathbb{F}_q^{s\times N}$, $\ker H+B(N,R)=\mathbb{F}_q^N$ if and only if $\{He:e\in B(N,R)\}=H\mathbb{F}_q^N$; if this set is all of $\mathbb{F}_q^s$ then $H$ has rank $s$ and $\ker H$ has density $V(N,R)/q^s$. (ii) (Hamming metric.) If $s\ge R+1$ and $V^H_q(L^H_q(s,R),R-1)<q^s$, then $L^H_q(s,R)=\ell_q(s,R)=s_q(s-1,R-1)$.

*Proof.* (i) $x\in\ker H+B$ iff $Hx=He$ for some $e\in B$; $|\ker H|=q^{N-\mathrm{rank}H}$. (ii) Let $N=L^H_q(s,R)$ and $H$ a covering matrix of length $N$ (rank $s$ by (i)). Sums of at most $R-1$ columns give at most $V^H_q(N,R-1)<q^s$ syndromes, so the radius is exactly $R$ and $\ell_q(s,R)=N$. A zero column, or a column proportional to another, can be deleted without losing any syndrome (merge $c_1h+c_2\alpha h=(c_1+c_2\alpha)h$), which contradicts minimality; so the columns are $N$ distinct points of $\mathrm{PG}(s-1,q)$. Every point is in the span of at most $R$ of them, and some point is not in the span of $R-1$ of them; so they form an $(R-1)$-saturating set and $s_q(s-1,R-1)\le N$. Conversely, representatives of an $(R-1)$-saturating set of size $s_q(s-1,R-1)$ form a matrix whose code has radius exactly $R$, so $\ell_q(s,R)\le s_q(s-1,R-1)$. $\square$

The identity $\ell_q(r,R)=s_q(r-1,R-1)$ is the standard correspondence [DGMP11, Section I], [DMP24, eq. (1.1)]; we include the proof because Theorem 3 uses it with $L^H_q$.

**Lemma 2.** (i) If $p\ge2R+1$, then $V^{\mathrm{Lee}}_p(N,R)=\sum_{k=0}^{\min(R,N)}2^k\binom Nk\binom Rk$. (ii) For every odd prime $p$, $V^{\mathrm{Lee}}_p(N,R)=2^R\binom NR+O_{p,R}(N^{R-1})=\frac{2^R}{R!}N^R(1+O_{p,R}(N^{-1}))$.

*Proof.* (i) Group vectors by support size $k$. On a fixed support, the absolute values $m_1,\dots,m_k\ge1$ with $\sum m_j\le R$ are in bijection (add $m_{k+1}=R+1-\sum m_j$) with compositions of $R+1$ into $k+1$ parts, $\binom Rk$ of them; each $m_j\le R<p/2$ has the two values $\pm m_j$. (ii) A vector of support size $R$ and Lee weight at most $R$ has all entries of Lee norm $1$, i.e. in $\{1,-1\}$ ($1\ne-1$ as $p$ is odd): $2^R\binom NR$ vectors. The others have Hamming weight at most $R-1$: at most $V^H_p(N,R-1)=O_{p,R}(N^{R-1})$. $\square$

**Lemma 3.** In either metric, assume $\widetilde\mu(R)<\infty$. Then $L(s,R)\le L(s+1,R)$, $L(s,R)\to\infty$, $\underline\mu(R)=\liminf_{s}V(L(s,R),R)/q^s$ and $\mu^*(R)\le q\,\widetilde\mu(R)$.

*Proof.* Deleting a row of a covering $(s+1)\times N$ matrix gives a covering $s\times N$ matrix; $V(L(s,R),R)\ge q^s\to\infty$. Codes of length $L(s,R)$ give $\underline\mu\le\liminf_s$. Conversely take $N_k\to\infty$ with $m(N_k)\to\underline\mu$ and a full-rank matrix of $s_k$ rows attaining $m(N_k)=V(N_k,R)/q^{s_k}$; boundedness forces $s_k\to\infty$, and $N_k\ge L(s_k,R)$ gives $m(N_k)\ge V(L(s_k,R),R)/q^{s_k}$. For $\mu^*$: given $N$, let $s$ be largest with $L(s,R)\le N$; pad an optimal $s\times L(s,R)$ matrix with zero columns, so $m(N)\le V(L(s+1,R)-1,R)/q^s\le q\cdot V(L(s+1,R),R)/q^{s+1}$. $\square$

**Definition.** Let $\Gamma\le\mathbb{F}_q^\times$ be a subgroup of order $\gamma_0\ge2$ and $R\ge2$. A list $h_1,\dots,h_L\in\mathbb{F}_q^d$ (repetitions allowed) is a *$(R,\Gamma)$-seed* if every $y\in\mathbb{F}_q^d$, including $0$, equals $\sum_{t=1}^R\alpha_th_{i_t}$ with distinct positions $i_1<\dots<i_R$ and $\alpha_t\in\Gamma$. Its ratio is $A_{R,\Gamma}(L,d)=\gamma_0^RL^R/(R!\,q^d)$.

**Lemma 4 (replication).** Let $h_1,\dots,h_{N_0}$ be a $(R,\Gamma)$-seed in $\mathbb{F}_q^{r_0}$, $e\ge1$ with $q^e\ge N_0$, $F=\mathbb{F}_{q^e}$ and $u_1,\dots,u_{N_0}\in F$ distinct. The $N_0q^e$ vectors $(h_i,x,xu_i,\dots,xu_i^{R-1})\in\mathbb{F}_q^{r_0}\oplus F^R\cong\mathbb{F}_q^{r_0+Re}$ ($i\le N_0$, $x\in F$) form a $(R,\Gamma)$-seed with the same ratio $A$.

*Proof.* For a target $(y_0,z_0,\dots,z_{R-1})$ write $y_0=\sum_t\alpha_th_{i_t}$. The Vandermonde matrix $(u_{i_t}^\ell)$ is invertible, so $\sum_tc_tu_{i_t}^\ell=z_\ell$ ($0\le\ell<R$) for some $c_t\in F$; take $x_t=\alpha_t^{-1}c_t$ in block $i_t$. The positions $(i_t,x_t)$ are distinct, and $\sum_t\alpha_t(h_{i_t},x_t,\dots)$ is the target. $A$ is unchanged since $L$ grows by $q^e$ and $q^d$ by $q^{Re}$. $\square$

This is Jian's Lemma 2.1 [Jia26] with scalars from $\Gamma$; it is Construction QM$_3$ of [DGMP11, eq. (2.5)] for the trivial partition.

**Lemma 5.** Let $h_1,\dots,h_N$ be a $(R,\Gamma)$-seed in $\mathbb{F}_q^s$ and $H$ the matrix with these columns. (i) If $\Gamma\subseteq\mathbb{F}_q^\times$, $\ker H$ covers at Hamming radius $R$ and $V^H_q(N,R)/q^s=A_{R,\mathbb{F}_q^\times}(N,s)(1+O(N^{-1}))$ when $\Gamma=\mathbb{F}_q^\times$. (ii) If $q=p$ is an odd prime and $\Gamma=\{\pm1\}$, $\ker H$ covers at Lee radius $R$ and $V^{\mathrm{Lee}}_p(N,R)/p^s=A_{R,\{\pm1\}}(N,s)(1+O_{p,R}(N^{-1}))$.

*Proof.* For a syndrome $y=\sum_t\alpha_th_{i_t}$ put $e_{i_t}=\alpha_t$ and $e_i=0$ elsewhere: $He=y$, $\mathrm{wt}_H(e)=R$, and in (ii) $w_L(e)=R$ since $|\pm1|_L=1$. The volumes are $\frac{(q-1)^R}{R!}N^R(1+O(N^{-1}))$ and, by Lemma 2(ii), $\frac{2^R}{R!}N^R(1+O(N^{-1}))$. $\square$

# The construction

Fix $q\ge3$, $\Gamma\le\mathbb{F}_q^\times$ of order $\gamma_0\ge2$, $R\ge2$. The group $\Gamma$ acts on $G=\mathbb{F}_q^d$ by scalars; the orbit of $y\ne0$ has $\gamma_0$ elements (if $\gamma_1y=\gamma_2y$ then $\gamma_1=\gamma_2$), and $\{0\}$ is an orbit. Choose representatives $\mathcal R_\Gamma=\{0\}\cup\mathcal R^*_\Gamma$, so $N_{\mathrm{orb}}=|\mathcal R_\Gamma|=1+(q^d-1)/\gamma_0$.

**Lemma 6 (bounded differences [McD89]).** Let $X_1,\dots,X_{L_0}$ be independent with finite ranges and $\Phi$ change by at most $1$ when one coordinate changes. Then $\Pr(\Phi\le\mathbb E\Phi-u)\le\exp(-2u^2/L_0)$ for $u>0$.

*Proof.* With $Z_i=\mathbb E[\Phi\mid X_1,\dots,X_i]$, the increment $Z_i-Z_{i-1}$ has conditional mean $0$ and lies in an interval of length at most $1$ (couple $X_{i+1},\dots$ across two values of $X_i$). Hoeffding's lemma gives $\mathbb E[e^{-\theta(Z_i-Z_{i-1})}\mid X_{<i}]\le e^{\theta^2/8}$, hence $\mathbb E e^{-\theta(\Phi-\mathbb E\Phi)}\le e^{L_0\theta^2/8}$; Markov's inequality with $\theta=4u/L_0$ gives the bound. $\square$ (Jian includes the same proof [Jia26, Lemma 2.4].)

**Lemma 7 (prefixes).** There is $a_0(q,R)$ such that for every $a\ge a_0$ and $0\le v<R$, with
$$Q=q^a,\quad d=Ra+v,\quad M=q^d,\quad \varepsilon=Q^{-1/(3R)},$$ $$L_0=\Bigl\lceil\bigl(R!\,MQ(1+2\varepsilon)/\gamma_0\bigr)^{1/R}\Bigr\rceil+R,\qquad L=L_0+R(Q+1),$$
there are $g_1,\dots,g_L\in G$ and, for each $y\in\mathcal R_\Gamma$, pairwise disjoint $R$-subsets $I_{y,\lambda}\subseteq[L]$, $\lambda\in\mathbb{F}_Q\cup\{\infty\}$, with $\sum_{i\in I_{y,\lambda}}g_i\in\Gamma y$.

*Proof.* Choose $g_1,\dots,g_{L_0}$ independently and uniformly. Since $M\ge Q^R$ and $\gamma_0<q$, $L_0\ge X:=(R!\,MQ(1+2\varepsilon)/\gamma_0)^{1/R}\ge(R!/q)^{1/R}Q^{1+1/R}$, and $\binom{L_0}R\ge(L_0-R)^R/R!\ge MQ(1+2\varepsilon)/\gamma_0$. Fix $y\in\mathcal R^*_\Gamma$ and let $\mathcal E_y$ be the set of $R$-subsets $I\subseteq[L_0]$ with $\sum_Ig_i\in\Gamma y$. Each sum is uniform, so $\mu:=\mathbb E|\mathcal E_y|=\binom{L_0}R\gamma_0/M\ge(1+2\varepsilon)Q$; also $\mu\le L_0^R\gamma_0/(R!M)\le Q(1+2\varepsilon)(1+(R+1)/X)^R$, so $\mu/Q\to1$ and $\mu\le2Q$ for large $a$. If $1\le|I\cap J|\le R-1$, pick $i_1\in I\setminus J$, $j_1\in J\setminus I$; conditioned on the other columns the two sums are independent and uniform, so both events have probability $(\gamma_0/M)^2$. There are at most $\frac12\binom{L_0}R\cdot R\binom{L_0-1}{R-1}=\frac{R^2}{2L_0}\binom{L_0}R^2$ such pairs, so the number $Y_y$ of intersecting pairs in $\mathcal E_y$ has $\mathbb EY_y\le R^2\mu^2/(2L_0)\le C_{q,R}Q^{1-1/R}$ with $C_{q,R}=2R^2(q/R!)^{1/R}$. The largest number $\nu_y$ of pairwise disjoint members of $\mathcal E_y$ satisfies $\nu_y\ge|\mathcal E_y|-Y_y$, so $\mathbb E\nu_y\ge(1+2\varepsilon)Q-C_{q,R}Q^{1-1/R}\ge Q+1+\varepsilon Q$ for large $a$, because $\varepsilon Q=Q^{1-1/(3R)}$ and $1-\frac1{3R}>1-\frac1R$. Changing one column changes $\nu_y$ by at most $1$ (a disjoint family has at most one member through that position). Since $M\le q^{R-1}Q^R$ and $(1+2\varepsilon)/\gamma_0\le3/2$, $L_0\le C'_{q,R}Q^{1+1/R}$ with $C'_{q,R}=(2R!\,q^{R-1})^{1/R}+R+1$. Lemma 6 with $u=\varepsilon Q$ gives
$$\Pr(\nu_y<Q+1)\le\exp(-2\varepsilon^2Q^2/L_0)\le\exp\bigl(-c_{q,R}Q^{1-5/(3R)}\bigr)\le\exp(-c_{q,R}q^{a/6}),\qquad c_{q,R}=2/C'_{q,R},$$
using $1-\frac5{3R}\ge\frac16$ for $R\ge2$. As $|\mathcal R^*_\Gamma|<M\le q^{R(a+1)}$, for $a$ large enough that $R(a+1)\ln q<c_{q,R}q^{a/6}$ a union bound gives a choice with $\nu_y\ge Q+1$ for every $y\in\mathcal R^*_\Gamma$. Finally put $g_{L_0+1}=\dots=g_L=0$ and split these $R(Q+1)$ positions into $Q+1$ blocks $I_{0,\lambda}$. $\square$

This adapts Jian's Lemma 3.1 [Jia26]: the events are now "the sum lies in the orbit $\Gamma y$", which have probability $\gamma_0/M$, and the zero orbit is served by $R(Q+1)$ zero columns, a lower-order cost.

**Lemma 8 (lift).** Let $Q=q^a$ ($a\ge1$), and let $g_1,\dots,g_L$ and $I_{y,\lambda}$ be as in the conclusion of Lemma 7. Let $m,u\ge1$, $D=Rm+1$, $h=Ru+1$, $S=Q^{mh+u}$, and assume
$$D\ge2N_{\mathrm{orb}},\qquad m+1\ge N_{\mathrm{orb}},\qquad Q^h-1>(2^R-1)N_{\mathrm{orb}}(Q+1).$$
Then there is an $\mathbb{F}_q$-space $V$ with $|V|=QS^R$ and a $(R,\Gamma)$-seed of length $LS$ in $G\oplus V$; its ratio is $A_{R,\Gamma}(LS,d+\dim V)=A_{R,\Gamma}(L,d)/Q$.

*Proof.* Let $K=\mathbb{F}_Q$, $E=\mathbb{F}_{Q^h}\supset K\supseteq\mathbb{F}_q$, $V=E^D$. Since $hD=R(mh+u)+1$, $|V|=QS^R$.

*Step 1.* Reserve two distinct $E$-coordinates $s_y,t_y$ for each $y\in\mathcal R_\Gamma$ (possible as $D\ge2N_{\mathrm{orb}}$). Put $\ell_{y,\lambda}=s_y+\lambda t_y$ ($\lambda\in K$), $\ell_{y,\infty}=t_y$, $H_{y,\lambda}=\ker\ell_{y,\lambda}$, and $V_i=\bigcap\{H_{y,\lambda}:i\in I_{y,\lambda}\}$. For fixed $y$ the sets $I_{y,\lambda}$ are disjoint, so $i$ meets at most one constraint per orbit and $\dim_EV_i\ge D-N_{\mathrm{orb}}\ge(R-1)m$. Each $V_i$ is a product of subspaces of the coordinate pairs $(s_{y'},t_{y'})$ and of the free coordinates, so for $I=I_{y,\lambda}$ the sum $\sum_{i\in I}V_i$ is the product of the pairwise sums. On the pair of $y$ every $V_i$ ($i\in I$) imposes the line $\ker\ell_{y,\lambda}$. On the pair of $y'\ne y$ the sum is $E^2$ unless all $i\in I$ impose the same line, i.e. $I\subseteq I_{y',\lambda'}$, hence $I=I_{y',\lambda'}$; this is impossible because $\sum_Ig_i\in\Gamma y$ and $\Gamma y\cap\Gamma y'=\emptyset$. So $\sum_{i\in I}V_i=H_{y,\lambda}$.

*Step 2.* Choose $E$-linear $A_i:E^m\to V_i$ with independent uniform columns. For $I=I_{y,\lambda}$, $A_I:(x_i)_{i\in I}\mapsto\sum_IA_ix_i$ maps $E^{Rm}$ to $H_{y,\lambda}$ (both of dimension $Rm$). For a nonzero tuple with support $J$, $\sum_JA_ix_i$ is uniform on $\sum_JV_i$, which has dimension $Rm$ if $J=I$ and at least $\dim V_i\ge(R-1)m\ge m|J|$ otherwise; so it vanishes with probability at most $|E|^{-m|J|}$. Counting tuples up to $E^\times$-scaling, $\Pr(\ker A_I\ne0)\le\sum_{\emptyset\ne J\subseteq I}\frac{(|E|^m-1)^{|J|}}{|E|-1}|E|^{-m|J|}<\frac{2^R-1}{Q^h-1}$. A union bound over the $N_{\mathrm{orb}}(Q+1)$ sets gives maps with every $A_I$ bijective.

*Step 3.* Fix a $K$-linear onto map $\tau:E\to K$; $\ker\tau$ has $K$-dimension $h-1=Ru$, so $\ker\tau=W_1\oplus\dots\oplus W_R$ with $K$-isomorphisms $B_b:K^u\to W_b$. Order each $I_{y,\lambda}$ into slots $1,\dots,R$. Define $C_i:K^u\to V$: on the pair of $y$, $C_iw=(B_bw,0)$ if $i$ is in slot $b$ of $I_{y,\lambda}$ with $\lambda\in K$, $(0,B_bw)$ if $i$ is in slot $b$ of $I_{y,\infty}$, and $0$ otherwise; $0$ on free coordinates. This is well defined by disjointness. Then $\ell_{y,\lambda}(C_{i}w)=B_bw$ for $i$ in slot $b$ of $I_{y,\lambda}$, and $\ell_{y,\lambda}(A_ix)=0$ for $i\in I_{y,\lambda}$. Given $z'\in\ker(\tau\circ\ell_{y,\lambda})$, decompose $\ell_{y,\lambda}(z')=\sum_bB_bw_{i_b}$; then $z'-\sum_IC_iw_i\in H_{y,\lambda}$, and bijectivity of $A_I$ gives $x_i$ with $\sum_I(A_ix_i+C_iw_i)=z'$.

*Step 4.* The columns are $h_{i,x,w}=(g_i,A_ix+C_iw)$ for $i\in[L]$, $(x,w)\in E^m\times K^u$: $LS$ of them. Let $(y_{\mathrm{full}},z)\in G\oplus V$, write $y_{\mathrm{full}}=\sigma_1y$ with $y\in\mathcal R_\Gamma$, $\sigma_1\in\Gamma$, and put $s=\tau(s_y(z))$, $t=\tau(t_y(z))$. Take $\lambda=\infty$ if $t=0$ and $\lambda=-s/t$ otherwise; in both cases $\tau(\ell_{y,\lambda}(z))=0$ (this choice of sign works in every characteristic). Let $\sum_{I_{y,\lambda}}g_i=\sigma_2y$ ($\sigma_2\in\Gamma$; $\sigma_2=1$ if $y=0$) and $\gamma=\sigma_1\sigma_2^{-1}\in\Gamma$. As $\gamma\in K$ and $\ell_{y,\lambda}$, $\tau$ are $K$-linear, $z'=\gamma^{-1}z\in\ker(\tau\circ\ell_{y,\lambda})$. Step 3 gives $R$ columns at distinct positions $(i,x_i,w_i)$, $i\in I_{y,\lambda}$, with $\sum\gamma h_{i,x_i,w_i}=(\gamma\sigma_2y,\gamma z')=(y_{\mathrm{full}},z)$, all coefficients equal to $\gamma\in\Gamma$. The ratio is $\gamma_0^R(LS)^R/(R!\,M\,QS^R)=A_{R,\Gamma}(L,d)/Q$. $\square$

Steps 1–3 follow Jian's Lemma 4.1 [Jia26]; the new parts are the orbit representatives in place of all syndromes, the choice $\lambda=-s/t$, and the rescaling by $\gamma$ in Step 4.

# Proofs of Theorems 1–3, Proposition 5 and the bound in Computational result 6

## A seed of ratio close to $\gamma_0^{R-1}$ in each class

Fix $a\ge a_0(q,R)$ large enough that $(2^R-1)q^{R(a+1)}(q^a+1)<q^{a(2R+1)}-1$, and a residue $j\in\{0,\dots,R-1\}$. Put $v=(j-a)\bmod R$ and apply Lemma 7, then Lemma 8 with $m=M$, $u=2$ ($D=RM+1$, $h=2R+1$). The hypotheses hold: $N_{\mathrm{orb}}\le M$ gives $D\ge2N_{\mathrm{orb}}$ and $m+1>N_{\mathrm{orb}}$, and $N_{\mathrm{orb}}\le M\le q^{R(a+1)}$ gives the third. We get a $(R,\Gamma)$-seed of length $N_0=LS$ in dimension $r_0=d+a(2R+1)(RM+1)\equiv Ra+v+a\equiv j\pmod R$, with
$$A=\frac{\gamma_0^RL^R}{R!\,MQ}=\gamma_0^{R-1}(1+2\varepsilon)\Bigl(1+O_{q,R}\bigl(Q^{-1/R}\bigr)\Bigr)=\gamma_0^{R-1}\bigl(1+O_{q,R}(q^{-a/(3R)})\bigr),$$
since $L^R=\bigl(R!\,MQ(1+2\varepsilon)/\gamma_0\bigr)(1+O(Q^{-1/R}))$ (the added $R(Q+1)+R+1$ is $O(Q)$ against $L_0\asymp Q^{1+1/R}$).

## Theorems 1 and 3

For every $s\equiv j\pmod R$ with $e=(s-r_0)/R\ge\lceil\log_qN_0\rceil$, Lemma 4 gives a $(R,\Gamma)$-seed of length $N_s=N_0q^e$ in $\mathbb{F}_q^s$ with the same ratio $A$. By Lemma 5, $L(s,R)\le N_s$ and $V(L(s,R),R)/q^s\le A(1+O(N_s^{-1}))$. Taking $\limsup$ over $s\equiv j$, then $a\to\infty$, and then the maximum over $j$ gives $\widetilde\mu(R)\le\gamma_0^{R-1}$. Lemma 3 gives $\underline\mu\le\widetilde\mu$ and $\mu^*\le q\widetilde\mu$, and the length bound follows from $V(N,R)\sim\gamma_0^RN^R/R!$ in both cases below.

*Theorem 1:* $q=p$ odd prime, $\Gamma=\{\pm1\}$ ($\gamma_0=2$), Lemma 5(ii): $\widetilde\mu^{\mathrm{Lee}}_p(R)\le2^{R-1}$.

*Theorem 3:* $\Gamma=\mathbb{F}_q^\times$ ($\gamma_0=q-1$), Lemma 5(i): $\widetilde\mu^H_q(R)\le(q-1)^{R-1}$. Then $L^H_q(s,R)=O(q^{s/R})$, so $V^H_q(L^H_q(s,R),R-1)=O(q^{s(R-1)/R})<q^s$ for large $s$, and Lemma 1(ii) gives $\ell_q(s,R)=s_q(s-1,R-1)=L^H_q(s,R)$. $\square$

## Theorem 2

By exhaustive evaluation of the $4\binom{11}2=220$, $4\binom{24}2=1104$ and $4\binom{23}2=1012$ signed pairs (Section 7), the lists
$$\begin{aligned}\mathcal G_{11}=[&(1,0,1),(1,1,4),(3,1,3),(0,1,0),(2,3,3),(1,3,4),\\&(1,4,4),(3,0,2),(1,3,4),(0,1,3),(0,4,4)]\subset\mathbb{F}_5^3,\end{aligned}$$
$$\begin{aligned}\mathcal G_{24}=[&(1,2,3,0),(3,0,0,0),(1,3,2,2),(1,1,0,0),(0,4,1,1),(1,1,0,3),(2,0,1,2),(4,1,4,4),\\&(2,1,4,4),(2,3,4,1),(1,2,1,3),(1,4,1,2),(1,0,0,0),(2,4,1,1),(4,3,2,2),(2,3,2,2),\\&(0,2,4,3),(4,4,4,4),(0,4,0,3),(3,4,0,2),(4,2,1,2),(3,1,4,4),(0,2,1,0),(0,3,2,2)]\subset\mathbb{F}_5^4,\end{aligned}$$ and $\mathcal G_{23}$, which is $\mathcal G_{24}$ without its sixth vector $(1,1,0,3)$,
are $(2,\{\pm1\})$-seeds: every vector of $\mathbb{F}_5^3$ (resp. $\mathbb{F}_5^4$) is $\pm g_i\pm g_j$ with $i<j$. ($\mathcal G_{11}$ repeats $(1,3,4)$ at positions $6$ and $9$; positions, not values, must be distinct.) Deleting any one vector of $\mathcal G_{11}$ or of $\mathcal G_{23}$ destroys the property; we do not claim that $11$ and $23$ are the least possible lengths. The ratios are $4\cdot11^2/(2\cdot125)=242/125$, $4\cdot23^2/(2\cdot625)=1058/625$ and, for $\mathcal G_{24}$ (Table 3), $1152/625$. For $e\ge2$ ($5^e>23$), Lemma 4 gives seeds of length $11\cdot5^e$ in codimension $3+2e$ and $23\cdot5^e$ in codimension $4+2e$, so by Lemma 5(ii) and Lemma 2(i) ($p=5\ge2R+1$), $V^{\mathrm{Lee}}_5(N,2)=1+2N+2N^2$ and
$$\frac{V^{\mathrm{Lee}}_5(11\cdot5^e,2)}{5^{3+2e}}=\frac{242}{125}+O(5^{-e}),\qquad \frac{V^{\mathrm{Lee}}_5(23\cdot5^e,2)}{5^{4+2e}}=\frac{1058}{625}+O(5^{-e}).$$
With $t=e+1$ and $t=e+2$ these are the stated length bounds. Every large $s$ is of one of the two forms, so $\widetilde\mu^{\mathrm{Lee}}_5(2)\le\max(242/125,1058/625)=242/125$, and Lemma 3 gives $\underline\mu^{\mathrm{Lee}}_5(2)\le1058/625$. $\square$

## Proposition 5

Let $H_t$ contain one vector from each pair $\{v,-v\}$ of nonzero vectors of $\mathbb{F}_p^t$ ($\frac{p^t-1}2$ columns). The vectors of Lee weight at most $1$ give the syndromes $0$ and $\pm h$, i.e. every vector of $\mathbb{F}_p^t$ exactly once; so $\ker H_t$ is $1$-perfect (density $1$) [GW70]. A block-diagonal matrix with $R-\gamma$ blocks $H_t$ and $\gamma$ blocks $H_{t+1}$ covers at Lee radius $R$ (cover each block's part of the syndrome with weight at most $1$), has codimension $Rt+\gamma$ and length $N=\frac{(R-\gamma)+\gamma p}2p^t+O(1)$. By Lemma 2(ii) the density is $\frac{2^R}{R!}N^R p^{-Rt-\gamma}(1+o(1))\to(R+\gamma(p-1))^R/(R!\,p^\gamma)=D_\gamma$. By the weighted AM–GM inequality $R+\gamma(p-1)=(R-\gamma)\cdot1+\gamma\cdot p\ge R\,p^{\gamma/R}$, strictly if $\gamma\ge1$; so $D_\gamma\ge R^R/R!$, strictly for $\gamma\ge1$. Finally $b_R=R^R/(R!\,2^{R-1})$ has $b_1=b_2=1$ and $b_{R+1}/b_R=(1+1/R)^R/2\ge1$, with strict inequality for $R\ge2$; so $R^R/R!\ge2^{R-1}$, strictly for $R\ge3$. $\square$

At $\gamma=0$ and $R=2$ Theorem 1 does not improve the direct sum (both give $2$); Theorem 2 does at $p=5$.

## The bound for $R\ge12$ in Computational result 6

Every block of Section 2.3 satisfies $f_r(\delta)\ge\frac5{12}(r+\delta)$ for every integer $\delta$ in its class. Indeed, with $k\in\mathbb Z$: for $r=1$, $3^\delta/2\ge\frac5{12}(1+\delta)$ (for $\delta\ge0$ by $3^\delta\ge1+2\delta$; for $\delta\le-1$ the right side is at most $0$); for $r=2$, $\delta=2k$: $\frac56 3^k\ge\frac5{12}(2+2k)\iff3^k\ge1+k$; $\delta=2k+1$: $\frac54 3^k\ge\frac5{12}(3+2k)\iff3^{k+1}\ge1+2(k+1)$; for $r=3$, $\delta=3k+1$: $\frac{46}{27}3^k\ge\frac5{12}(4+3k)$ and $\delta=3k+2$: $\frac{11}4 3^k\ge\frac5{12}(5+3k)$, which hold for $k\ge0$ (use $3^k\ge1+2k$), for $k=-1$ ($0.568\ge0.417$ and $0.917\ge0.833$), and for $k\le-2$ (right side negative); $f_3(1)=7/4>46/27$ changes nothing. Summing over the blocks of a direct sum at codimension $Rt$ ($\gamma=0$) gives $\sum f\ge\frac5{12}R$ and density at least $2^R(5R/12)^R/R!=(5R/6)^R/R!$. With $c_R=(5R/6)^R/(R!\,2^{R-1})$, $c_{12}=10^{12}/(12!\cdot2^{11})>1$ and $c_{R+1}/c_R=\frac5{12}(1+1/R)^R>1$ for $R\ge4$. So for $R\ge12$ the worst class has density above $2^{R-1}$. For $R=11$ this bound gives only $(55/6)^{11}/11!<2^{10}$, and the exact minimisation of Section 7 is needed. That minimisation also checks the inequality $f_r(\delta)\ge\frac5{12}(r+\delta)$ for $|\delta|\le40$ and uses it to prove that its search window contains every optimal decomposition.

# Proof of Theorem 4

(a) Let $\pi=(\phi_1,\phi_2):V\to K^2$, onto, so its fibres have $C=|V|/Q^2$ elements and each $\phi_m^{-1}(c)$ has $QC$. Let $P_m=\{(t_1,t_2)\in T_1\times T_2:\phi_m(t_1+\alpha_mt_2)=c_m\}$ and $P_{12}=P_1\cap P_2$. The disjoint sets $P_1\setminus P_{12}$, $P_2\setminus P_{12}$, $P_{12}$ lie in $T_1\times T_2$, which has $\kappa QC$ elements. The set counted by $\theta_1$ has at most $|P_1|$ elements; the set counted by $\theta_2$ has at most $|P_2\setminus P_{12}|+D_2$, where $D_2$ is the number of distinct sums $t_1+\alpha_2t_2$ over $P_{12}$. Hence $(\theta_1+\theta_2)QC\le\kappa QC+D_2$. Put $\beta=\alpha_2\alpha_1^{-1}\ne1$ and $T_2'=\alpha_1T_2$; it suffices to treat $\alpha_1=1$, $\alpha_2=\beta$. For $(t_1,t_2)\in P_{12}$ let $x=\phi_1(t_1)$; then $\phi_1(t_2)=c_1-x$ and $\phi_1(t_1+\beta t_2)=(1-\beta)x+\beta c_1$, while $\phi_2(t_1+\beta t_2)=c_2$. So the sums with a given $x$ lie in the single fibre $\pi^{-1}((1-\beta)x+\beta c_1,c_2)$, and different $x$ give different fibres because $1-\beta\ne0$. With $A_x=|\{t_1\in T_1:\phi_1(t_1)=x\}|$ and $B_y=|\{t_2\in T_2:\phi_1(t_2)=y\}|$,
$$D_2\le\sum_{x\in K}\min(C,A_xB_{c_1-x})\le\sqrt C\sum_x\sqrt{A_xB_{c_1-x}}\le\sqrt C\sqrt{|T_1||T_2|}=C\sqrt{\kappa Q}.$$
Dividing by $QC$ gives $\theta_1+\theta_2\le\kappa+\sqrt{\kappa/Q}$. For all $q-1$ rays, let $P_m^{\mathrm{first}}=P_m\setminus\bigcup_{l<m}P_l$; these sets are disjoint, so $\sum_m|P_m^{\mathrm{first}}|\le\kappa QC$, and the set counted by $\theta_m$ has at most $|P_m^{\mathrm{first}}|+\sum_{l<m}D_{l,m}$ elements, where $D_{l,m}$, the number of distinct sums $t_1+\alpha_mt_2$ over $P_l\cap P_m$, is at most $C\sqrt{\kappa Q}$ by the argument above applied to $(\phi_l,\phi_m)$. Summing gives the second inequality.

(b) Let $\Omega=T_1\times\dots\times T_R$ ($\kappa QC$ elements) and define $P_m$, $P_m^{\mathrm{first}}$ as before. For $l<m$ let $A=\{t:\alpha^{(l)}_t=\alpha^{(m)}_t\}\ni1$ and $B$ its complement (nonempty); since all entries are $\pm1$, $\alpha^{(m)}_t=-\alpha^{(l)}_t$ on $B$. Writing $u=\sum_{t\in A}\alpha^{(l)}_t\tau_t$ and $w=\sum_{t\in B}\alpha^{(l)}_t\tau_t$ for $(\tau_t)\in\Omega$, the two sums are $u+w$ and $u-w$. If $\phi_l(u+w)=c_l$ and $x=\phi_l(u)$, then $\phi_l(u-w)=2x-c_l$, injective in $x$ because $2\ne0$ in odd characteristic. Counting as in (a), with the index sets $\prod_{t\in A}T_t$ and $\prod_{t\in B}T_t$ in place of $T_1$ and $T_2$, the number of distinct $u-w$ over $P_l\cap P_m$ is at most $C\sqrt{\kappa Q}$, and summing over the $\binom M2$ pairs proves (b). $\square$

The open case is $q\ge4$, $R\ge3$: two scalar patterns such as $(1,1,1)$ and $(1,\omega,\omega^2)$ over $\mathbb{F}_4$ do not differ by one scalar on a block, and the argument does not apply.

# Verification

The archive's folder `verify/` holds four programs, standard library only, exact integer and rational arithmetic (except the double-precision minimisation of Computational result 8). Each refuses to run under `python3 -O`, and each final line is printed only after its assertions pass.

- `construct_qary_lee.py` builds the six witnesses of Table 3, checks rank and coverage of every syndrome, the exact densities, the base cases (ternary Golay $[11,6,5]_3$, ternary Hamming $[4,2,3]_3$, Lee $[12,10]_5$ and $[2,1]_{13}$, all of density $1$), and the rigidity examples of Theorem 4, and asserts that its output equals the stored file `data/qary_lee_witnesses.json`.
- `verify_qary_lee.py`, written separately, reads that file and recomputes ranks by two eliminations, ball volumes by dynamic programming, and the number of representations of every syndrome by up to four routes (exact discrete Fourier transform over $\mathbb Z[X]/(X^p-1)$, breadth-first search over syndromes, direct enumeration, and a literal coset check when $q^N\le60{,}000$); it also rebuilds the $11\times351$ matrix and checks the seeds $\mathcal G_{11}$ and $\mathcal G_{24}$ (two distinct positions, signs $\pm1$).
- `stress_qary_lee.py` compares the routes on $48$ random, rank-deficient and repeated-column matrices over $q\in\{3,4,5,7\}$, tests boundary cases, and rejects $14$ corrupted inputs (a changed or dropped Golay column, a zero row, Lee weight confused with Hamming weight, zeroed lift maps, the bound of Theorem 4 without the term $\sqrt{\kappa/Q}$, which an explicit pair in $\mathbb{F}_4^3$ with $\theta_1+\theta_\omega=9/8>\kappa=1$ violates, and malformed witness files).
- `tables.py` checks $\mathcal G_{11}$, $\mathcal G_{23}$ and $\mathcal G_{24}$ by its own enumeration and with the checker of `verify_qary_lee.py`, compares $\mathcal G_{11}$ and $\mathcal G_{24}$ with the stored file, checks that every one-vector deletion of $\mathcal G_{11}$ and $\mathcal G_{23}$ fails and that in $\mathcal G_{24}$ only the sixth vector can be deleted ($35$ corrupted copies rejected), checks the $8\times575$ replication of $\mathcal G_{23}$ on all $5^8$ syndromes, and computes Computational result 8; Lemma 2 against a dynamic program ($225$ cases), Proposition 5 against exact densities at codimension $Rt+\gamma$, $3\le t\le6$, and computes Computational result 6 and the data of Figure 1.

```
python3 construct_qary_lee.py
python3 verify_qary_lee.py
python3 stress_qary_lee.py
python3 tables.py
```

Each finishes in under 60 s; observed about 1, 12, 1 and 5 s, one thread, on an Apple M5 Max. Their last lines begin:

```
CONSTRUCT_QARY_LEE_OK: rebuilt witnesses equal qary_lee_witnesses.json | ...
VERIFY_QARY_LEE_OK: independent 11x351 ternary GF(27) lift ...
STRESS_OK: independent 4-engine q-ary & Lee checks passed; 14 mutations rejected; ...
TABLES: all checks passed (35 corrupted seeds rejected)
```

Table 3. The witnesses, in the order of `data/qary_lee_witnesses.json` ($R=2$ in every case). "Lift" rows are finite instances of Lemma 8 with explicitly chosen maps ($E=K$); they show the ratio $A$ divided by exactly $Q$ and are not used in any proof.

| No. | Field, metric | $s\times N$ | Content | Exact density |
|---|---|---|---|---|
| 1 | $\mathbb{F}_3$, Hamming | $5\times11$ | ternary Golay code (perfect) | $1$ |
| 2 | $\mathbb{F}_3$, Hamming | $6\times72$ | lift, $L=8$, $Q=3$; $A$: $128/3\to128/9$ | $10369/729$ |
| 3 | $\mathbb{F}_3$, Hamming | $11\times351$ | Golay columns and two zero columns, replicated over $\mathbb{F}_{27}$ (Lemma 4); $A=338/243$ | $246403/177147$ |
| 4 | $\mathbb{F}_5$, Lee | $8\times1750$ | lift with orbits $\{\pm y\}$, $L=14$, $Q=5$; $A$: $392/5\to392/25$ | $6128501/390625$ |
| 5 | $\mathbb{F}_5$, Lee | $7\times275$ | $\mathcal G_{11}$ replicated over $\mathbb{F}_{25}$; $A=242/125$ | $151801/78125$ |
| 6 | $\mathbb{F}_5$, Lee | $4\times24$ | the seed $\mathcal G_{24}$; $A=1152/625$ (Theorem 2 uses $\mathcal G_{23}$) | $1201/625$ |

What the code does not check: the probabilistic Lemma 7 for large $a$, the general Lemmas 4 and 8, the asymptotic statements of Theorems 1–3, and Theorem 4 beyond the examples. These are proved in Sections 3–6. The finite checks that Theorem 2 needs (the seeds $\mathcal G_{11}$ and $\mathcal G_{23}$) are done by two separately written checkers; $\mathcal G_{11}$ also by the two witness programs.

# Scope and limits

- Theorems 1, 3 and 4 and Proposition 5 are proved on paper only; they have been checked by AI referees, not peer reviewed, and are not formalised. Theorem 2 rests on the paper proof and on the finite seed checks.
- All bounds are asymptotic, for fixed $q$ and $R$ as $s\to\infty$; no explicit threshold on $s$ is given for Theorems 1 and 3. They do not address families with density bounded independently of $q$ as $q\to\infty$ [DGMP11, Open Problems 1 and 2], [DMP24, Section 1].
- Whether $\underline\mu^{\mathrm{Lee}}_p(R)=1$ ($p\ge5$, $R\ge2$) or $\underline\mu^H_q(R)=1$ ($q\ge3$, $R\ge2$) is open here.
- The comparisons are with direct sums of Golomb–Welch codes and difference bases (Lee; Computational result 8 covers only the primes and radii listed there) and with the ternary families named in Section 2.3. Our search is not exhaustive, and ternary families published after [DGMP11] other than [DMP19] were not compared.
- Sources not read in full: [GW70] (we use only the $1$-perfect property, proved in Section 5.4), [McD89] (proof included), and the papers of Cock–Östergård [CO97], Davydov–Östergård [DO99] and Baicheva–Velikova [BV97], which we cite as cited in [DGMP11]. Jian's manuscript [Jia26] and the Lean files of Norm90732 [Nor26] are unrefereed; we read the cited lemmas and file headers at the stated commits. For [Tan26] we read the abstract and statement, not the proof. From [LY26] we read Result 1.1, Remark 1.2 and Theorem 1.8; [KL92], [FKL88] and [ST25] are cited as in [LY26].
- The programs in `verify/` were written for this work and are released under the MIT licence.

# AI disclosure {-}

Text and code were produced with substantial help from AI systems; the author directed the work.

# References {-}

- [BV97] T. S. Baicheva and E. D. Velikova, Covering radii of ternary linear codes of small dimensions and codimensions, IEEE Transactions on Information Theory 43(6), 2057–2061 (1997), doi:10.1109/18.641577. Not read; cited as in [DGMP11, Section VI-B].
- [CO97] J. C. Cock and P. R. J. Östergård, Ternary covering codes derived from BCH codes, Journal of Combinatorial Theory, Series A 80(2), 283–289 (1997), doi:10.1006/jcta.1997.2825. Not read; cited as in [DGMP11, Section V].
- [DGMP11] A. A. Davydov, M. Giulietti, S. Marcugini and F. Pambianco, Linear nonbinary covering codes and saturating sets in projective spaces, Advances in Mathematics of Communications 5(1), 119–147 (2011), doi:10.3934/amc.2011.5.119; arXiv:0904.3835v1. Section, equation and corollary numbers refer to arXiv version 1.
- [DMP19] A. A. Davydov, S. Marcugini and F. Pambianco, New covering codes of radius $R$, codimension $tR$ and $tR+R/2$, and saturating sets in projective spaces, Designs, Codes and Cryptography 87(12), 2771–2792 (2019), doi:10.1007/s10623-019-00649-2; arXiv:1808.09301v2. Theorem numbers refer to arXiv version 2.
- [DMP24] A. A. Davydov, S. Marcugini and F. Pambianco, Further results on covering codes with radius $R$ and codimension $tR+1$, Designs, Codes and Cryptography 92(9), 2527–2548 (2024), doi:10.1007/s10623-024-01402-0; arXiv:2310.02715v2. Numbers refer to arXiv version 2.
- [DO99] A. A. Davydov and P. R. J. Östergård, New linear codes with covering radius 2 and odd basis, Designs, Codes and Cryptography 16(1), 29–39 (1999), doi:10.1023/A:1008370224461. Not read; cited as in [DGMP11, Section V].
- [FKL88] L. Finkelstein, D. Kleitman and T. Leighton, Applying the classification theorem for finite simple groups to minimize pin count in uniform permutation architectures, in VLSI Algorithms and Architectures (Corfu, 1988), Lecture Notes in Computer Science 319, Springer, 247–256 (1988). Not read; cited as in [LY26, Result 1.1].
- [Gre] B. Green, 100 open problems, manuscript, Problem 40, pp. 20–21, <https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf> (accessed 30 December 2026).
- [GW70] S. W. Golomb and L. R. Welch, Perfect codes in the Lee metric and the packing of polyominoes, SIAM Journal on Applied Mathematics 18(2), 302–317 (1970), doi:10.1137/0118025. Not read in full.
- [Jia26] Z. Jian, Asymptotically optimal binary linear coverings, manuscript main.tex at commit \url{70429e51c999e4ff53cbb5b2d77eb17bac3b8809} (13 December 2026), <https://github.com/Jz-zzz123/Green-open-problem-40>. Not refereed.
- [KL92] G. Kozma and A. Lev, Bases and decomposition numbers of finite groups, Archiv der Mathematik 58(5), 417–424 (1992), doi:10.1007/BF01190111. Not read; cited as in [LY26, Result 1.1, Remark 1.2].
- [LY26] S. Li and C. H. Yip, Generalized additive bases and difference bases for Cartesian product of finite abelian groups, arXiv:2509.24034v2 (22 December 2026). Theorem numbers refer to version 2.
- [McD89] C. McDiarmid, On the method of bounded differences, in Surveys in Combinatorics 1989, London Mathematical Society Lecture Note Series 141, Cambridge University Press, 148–188 (1989), doi:10.1017/CBO9781107359949.008. Not read; the proof used is given in Lemma 6.
- [Nor26] Norm90732, Lean 4 files \url{proofs/Green40.green_40.lean} and \url{proofs/Green40.green_40.f_eq_one_for_all.lean}, pull requests 290501 and 290700 (opened 14 December 2026, merged 16 December 2026), repository snapshot at commit \url{84cb2dae964ed1dc2ec15751fc66c02cb14cee41}, <https://github.com/lefttosolve2/open-math-agents>. Not refereed.
- [ST25] E. Schmutz and M. Tait, Cardinalities of $g$-difference sets, Integers 25, Paper A77 (2025); arXiv:2501.11736. Not read; cited as in [LY26].
- [Tan26] T. Tanaka (contributor), Asymptotically optimal covering codes and exact-distance partitions for every prime-power alphabet at all lengths, Hexagon preprint 2612.04931v1 (20 December 2026), <https://hexagonmath.org/abs/2612.04931v1>. Not refereed.
