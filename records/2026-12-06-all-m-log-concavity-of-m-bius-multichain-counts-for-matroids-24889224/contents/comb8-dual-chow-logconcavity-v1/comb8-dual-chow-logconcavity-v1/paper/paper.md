# All-$m$ Log-Concavity of Möbius Multichain Counts for Matroids of Rank at Most 8, with a Sharp Rank-9 Barrier for Convex-Hull Methods (Computer-Assisted)

**Author:** Aditya Reddy Pullagurla  
**Affiliation:** decomposition.ai  
**Date:** 2026-12-06  
**DOI (reserved):** 10.5281/zenodo.24889224  
**Status:** Preprint, not peer reviewed

---

## Abstract

For a loopless matroid $M$ of rank $r \ge 1$ with lattice of flats $\mathcal{L}(M)$, let $Z_M(m) := \zeta^m(\hat{0}, \hat{1})$ denote its multichain count and let $M_M(m) := |\mu_M|^m(\hat{0}, \hat{1})$ denote its unsigned Möbius-weighted multichain count. Bérczi, Coron, Eur, and Li (`arXiv:2610.17135v1`) showed that any failure $Z_M(m)^2 < Z_M(m-1)Z_M(m+1)$ forces failure of log-concavity (and real-rootedness) for the ordinary Chow and augmented Chow polynomials of $M^{\oplus n}$ for large $n$, and constructed rank-$4$ and rank-$7$ matroids violating $Z_M(3)^2 \ge Z_M(2)Z_M(4)$.

We analyze the dual counterpart for the dual Chow polynomial $H^*_M(x)$ and dual right augmented Chow polynomial $F^*_M(x)$ introduced by Caiolo, Ferroni, and Hoster (`arXiv:2605.28474v1`). We establish five results:

1. **Vandermonde Identity, Reciprocity, and Dual-Chow Amplification (Theorem 1):** For every loopless matroid $M$ of rank $r \ge 1$ with order-complex $h$-vector $\beta_d(M) = \sum_{|S|=d}\beta_M(S)$,
   $$M_M(m) = \sum_{d=0}^{r-1} \beta_d(M)\binom{m+d}{r} = (-1)^r Z_M(-m)$$
   (a classical consequence of Stanley's zeta-polynomial reciprocity, *Enumerative Combinatorics*, Vol. 1, §3.12, Rota's sign theorem, and standard $h$-vector expansion, proved here alongside an explicit unsigned flag-weighted inversion identity), and for every fixed $j \ge 0$, $\lim_{n\to\infty} [t^j]H^*_{M^{\oplus n}}(t)/M_M(j+1)^n = \lim_{n\to\infty} [t^j]F^*_{M^{\oplus n}}(t)/M_M(j+1)^n = 1$. Thus any matroid violating $M_M(m)^2 \ge M_M(m-1)M_M(m+1)$ would refute Conjecture 7.3 of Caiolo–Ferroni–Hoster (`arXiv:2605.28474v1`) via $M^{\oplus n}$.
2. **Weak-Bruhat Polytope Containment and Exact Flow Duality (Theorem 2):** Using the switching lemma of Nyman and Swartz (`arXiv:math/0405535v2`, Lemma 4.3 and Proposition 4.4), the normalized flag $h$-vector $\bar{\beta}_M := \beta_M / |\mu_M(\hat{0},\hat{1})|$ of every loopless rank-$r$ matroid lies in the projection of the totally unimodular right Weak-Bruhat filter polytope $\mathcal{Q}_r \subset [0,1]^{S_r}$. Because the projective image $\{(M(m-1)/M(m), M(m+1)/M(m)) : x \in \mathcal{Q}_r\}$ is convex, strict log-concavity $M(m)^2 \ge c\, M(m-1)M(m+1)$ on $\mathcal{Q}_r$ (for $c > 0$) is equivalent to the existence of positive integers $A, B, E$ with $4BE/A^2 > c$ and a nonnegative integer cover-edge flow on $(S_r, \le_w)$.
3. **Unconditional All-$m$ Log-Concavity for Rank $r \le 8$ (Theorem 3, computer-assisted):** For every loopless matroid $M$ of rank $r \in \{1,2,3,4,5,6,7,8\}$ (paving or non-paving, representable or non-representable) and every integer $m \ge 2$,
   $$M_M(m)^2 > M_M(m-1)M_M(m+1).$$
   The proof combines exact integer Taylor positivity for all $m \ge m_0(r)$ (with $(m_0(3),\dots,m_0(8)) = (3,5,7,9,12,14)$) with $38$ explicit pure-integer Weak-Bruhat cover-edge flow certificates covering all $2 \le m < m_0(r)$. Every certificate is verified without floating-point arithmetic by two independent verifiers (Python standard library; C++17 with `__int128_t` and a `BigInt` class), which were also run on $12$ corrupted certificates (all $12$ rejected by both verifiers).
4. **Sharp Convex-Hull Phase Transition at Rank $r = 9$ (Theorem 4):** For every rank $r \ge 9$, the exact convex hull $\operatorname{conv}\{\bar{\beta}_M : \operatorname{rk}(M)=r\} \subset \mathcal{Q}_r$ of actual realizable matroids violates $M(2)^2 \ge M(1)M(3)$. Explicitly, $\frac{61}{62}\bar{\beta}_{\mathrm{PG}(8,7)} + \frac{1}{62}\bar{\beta}_{B_9}$ satisfies $M(2)^2 / (M(1)M(3)) \approx 0.989322 < 1$, and at $r=12$ even the binary pair $B_{12}$ and $\mathrm{PG}(11,2)$ violates log-concavity. Hence $r=8$ is the exact maximum rank provable by any linear or convex-hull inequality on normalized flag $h$-vectors.
5. **General Non-Paving Coalescence and Universal Truncation Identities (Theorem 5):** Extending Theorem 3.2 and Lemma 3.3 of Liu, Wang, and Xiao (`arXiv:2611.40956v1`) from paving matroids to all loopless matroids of rank $r \ge 2$, we prove $F^*_M(x) = (1+x)H^*_M(x) + xH^*_{\operatorname{Tr}(M)}(x)$ for every loopless matroid $M$, and $H^*_{M'}(x) = H^*_M(x) - \sum_{H \in \mathcal{H}} H^*_{M|H}(x)$ and $F^*_{M'}(x) = F^*_M(x) - (1+x)\sum_{H \in \mathcal{H}} H^*_{M|H}(x)$ for every Crapo-valid hyperplane coalescence $M'$ of $M$ along rank-$r$ subsets $\mathcal{H}$. We also derive the exact rank-$4$ incidence identity $\beta_M(\{1,2,3\}) + \beta_M(\{1,3\}) = \sum_{L \in \mathcal{L}_2}(s_L - 1)(d_L - 1)$ governing interlacing $H^*_M \preceq F^*_M$.

---

## 1. Background and Prior Work

Let $M$ be a loopless matroid of rank $r \ge 1$ on a finite ground set $E$, and let $\mathcal{L}(M)$ be its geometric lattice of flats with bottom $\hat{0}$, top $\hat{1}$, rank function $\rho$, and Möbius function $\mu_M$. By Rota's sign theorem, $(-1)^{\rho(x,y)}\mu_M(x,y) > 0$ for all $x \le y$ in $\mathcal{L}(M)$, where $\rho(x,y) = \rho(y) - \rho(x)$.

For $S \subseteq [r-1] := \{1,\dots,r-1\}$, let $\alpha_M(S)$ be the number of chains $\hat{0} < F_1 < \cdots < F_k < \hat{1}$ in $\mathcal{L}(M)$ whose rank set $\{\rho(F_1),\dots,\rho(F_k)\}$ equals $S$, and let
$$\beta_M(S) := \sum_{T \subseteq S} (-1)^{|S \setminus T|} \alpha_M(T)$$
be the flag $h$-vector of $\mathcal{L}(M)$ (Stanley, *Enumerative Combinatorics*, Vol. 1, §3.13; Nyman–Swartz `arXiv:math/0405535v2`, §3). The $h$-vector of the order complex $\Delta(\overline{\mathcal{L}(M)})$ is given by $\beta_d(M) := \sum_{|S|=d} \beta_M(S)$ for $0 \le d \le r-1$, with $\beta_0(M) = 1$ and $\beta_{r-1}(M) = \beta_M([r-1]) = |\mu_M(\hat{0},\hat{1})|$.

Caiolo, Ferroni, and Hoster (`arXiv:2605.28474v1`) introduced the dual Chow polynomial $H^*_M(x)$ and dual right augmented Chow polynomial $F^*_M(x)$ as the Chow and right augmented Chow polynomials of the sign-twisted reverse characteristic kernel $\kappa^* := (\chi^{\mathrm{rev}})^{\mathrm{sgn}}$ in the incidence algebra of $\mathcal{L}(M)$. By their Theorem 4.9 (`thm:gamma exp`), $H^*_M(x)$ and $F^*_M(x)$ are palindromic and $\gamma$-positive with $\gamma$-polynomials (see also Liu–Wang–Xiao `arXiv:2611.40956v1`, eqs. (3.7)–(3.8)):
$$\Gamma_M(z) := \sum_{\substack{S \subseteq [r-1]\text{ stable}\\ r-1 \notin S}} \beta_M([r-1]\setminus S)\, z^{|S|}, \qquad \widetilde{\Gamma}_M(z) := \sum_{\substack{S \subseteq [r-1]\text{ stable}}} \beta_M([r-1]\setminus S)\, z^{|S|},$$
where a subset $S \subseteq [r-1]$ is *stable* if it contains no two consecutive integers, and
$$H^*_M(x) = (1+x)^{r-1}\,\Gamma_M\!\left(\frac{x}{(1+x)^2}\right), \qquad F^*_M(x) = (1+x)^r\,\widetilde{\Gamma}_M\!\left(\frac{x}{(1+x)^2}\right).$$
Caiolo, Ferroni, and Hoster (`arXiv:2605.28474v1`, Conjecture 7.3) conjectured that $H^*_M(x)$ and $F^*_M(x)$ have only nonpositive real roots and that the roots of $H^*_M(x)$ interlace those of $F^*_M(x)$.

For *ordinary* Chow polynomials, Bérczi, Coron, Eur, and Li (`arXiv:2610.17135v1`, updated as `v2` on 2026-11-30; Theorem A / `thm:zeta-intro`, Proposition 2.4 / `prop:zeta-chow`, Lemma 2.5 / `lem:constant-terms-multichain`, Proposition 2.6 / `prop:zeta-amplification`) proved that if $Z_M(m)^2 < Z_M(m-1)Z_M(m+1)$ for some $m \ge 2$, then the chain, Chow, and augmented Chow polynomials of $M^{\oplus n}$ fail to be log-concave for sufficiently large $n$. They exhibited explicit paving/coalesced matroids violating $Z_M(3)^2 \ge Z_M(2)Z_M(4)$ already in rank $r=4$ (e.g., the affine Klein family $M_q$ for $q \ge 97$ and Gabidulin-type constructions in rank $4$) and rank $r=7$. In closely related recent work, Faustini and Nepal (`arXiv:2611.37780v1`, 27 Nov 2026) established deletion formulas under incidence-algebra convolution and inversion, including direct-sum amplification results for the right augmented Chow polynomial $F_M$ and the $Z$-polynomial (§4) and deletion formulas for the dual left augmented Chow polynomial $G^*_M$, rather than $H^*_M$, $F^*_M$, or $M_M(m)$.

For *dual* Chow polynomials, Liu, Wang, and Xiao (`arXiv:2611.40956v1`, 30 Nov 2026, Theorem 1.2 / `thm:main`) proved that Conjecture 7.3 of Caiolo–Ferroni–Hoster holds for all **paving** matroids. Their proof uses a paving correction formula (Theorem 3.2 / `thm:correction`), a paving augmentation identity (Lemma 3.3 / `lem:augmented`), and $\gamma$-polynomial interlacing (Theorem 4.7 / `thm:gamma-interlacing`).

**Prior-work check (dated 2026-12-06):** We checked `arXiv:2605.28474v1` (May 2026), `arXiv:2610.17135v1`/`v2` (Oct/Nov 2026), `arXiv:2611.37780v1` (Faustini–Nepal, Nov 2026), `arXiv:2611.40956v1` (Liu–Wang–Xiao, Nov 2026), `arXiv:math/0405535v2` (Nyman–Swartz 2004), and searched arXiv, OpenAlex, Zenodo, and the web on 2026-12-06 for prior results on log-concavity of $M_M(m) = |\mu_M|^m(\hat{0},\hat{1})$, Weak-Bruhat flow bounds on $M_M(m)$, or general non-paving coalescence formulas for $H^*_M$ and $F^*_M$. Beyond the classical reciprocity and $h$-vector identity recorded in Theorem 1(2) (which follows directly from Stanley, *Enumerative Combinatorics*, Vol. 1, §3.12 and Rota's sign theorem), we found no earlier proof of Theorem 1(3) or Theorems 2–5; this is not a claim of priority.

---

## 2. Main Results

### Theorem 1 (Vandermonde Identity, Reciprocity, and Dual-Chow Direct-Sum Amplification)

Let $M$ be a loopless matroid of rank $r \ge 1$ with lattice of flats $\mathcal{L}(M)$. For every integer $m \ge 1$, define the unsigned Möbius multichain count
$$M_M(m) := |\mu_M|^m(\hat{0}, \hat{1}) = \sum_{\hat{0} = F_0 \le F_1 \le \cdots \le F_m = \hat{1}} \prod_{i=1}^m |\mu_M(F_{i-1}, F_i)|,$$
and for $S \subseteq [r-1]$ define the Möbius-weighted flag count
$$\alpha_M^\mu(S) := \sum_{\substack{\hat{0} = F_0 < F_1 < \cdots < F_k < F_{k+1} = \hat{1}\\ \{\rho(F_1),\dots,\rho(F_k)\} = S}} \prod_{i=1}^{k+1} |\mu_M(F_{i-1}, F_i)|.$$
Then:

1. *(Flag-weighted inversion)* For every $S \subseteq [r-1]$,
   $$\alpha_M^\mu(S) = \sum_{T \supseteq [r-1] \setminus S} \beta_M(T).$$
2. *(Vandermonde graded-$\beta_d$ identity and Ehrhart reciprocity; classical via Stanley EC1 §3.12 and Rota's sign theorem)* For every integer $m \ge 1$,
   $$M_M(m) = \sum_{d=0}^{r-1} \beta_d(M)\binom{m+d}{r} = (-1)^r Z_M(-m),$$
   with generating function
   $$\sum_{m \ge 1} M_M(m)\, t^{m-1} = \frac{\sum_{d=0}^{r-1} \beta_{r-1-d}(M)\, t^d}{(1-t)^{r+1}},$$
   dual to $\sum_{m \ge 1} Z_M(m)\, t^{m-1} = \frac{\sum_{d=0}^{r-1} \beta_d(M)\, t^d}{(1-t)^{r+1}}$.
3. *(Dual-Chow direct-sum amplification)* For every fixed integer $j \ge 0$, as $n \to \infty$,
   $$[t^j]\, H^*_{M^{\oplus n}}(t) = M_M(j+1)^n + O\!\left(n^j M_M(j)^n\right), \qquad [t^j]\, F^*_{M^{\oplus n}}(t) = M_M(j+1)^n + O\!\left(n^j M_M(j)^n\right)$$
   (where $M_M(0) := 0$ for $j=0$), and hence
   $$\lim_{n \to \infty} \frac{[t^j]\, H^*_{M^{\oplus n}}(t)}{M_M(j+1)^n} = \lim_{n \to \infty} \frac{[t^j]\, F^*_{M^{\oplus n}}(t)}{M_M(j+1)^n} = 1.$$
   In particular, if $M_M(m)^2 < M_M(m-1)M_M(m+1)$ for some $m \ge 2$, then both $H^*_{M^{\oplus n}}(t)$ and $F^*_{M^{\oplus n}}(t)$ fail to be log-concave (and hence fail to be real-rooted) for all sufficiently large $n$.

---

### Theorem 2 (Weak-Bruhat Filter Polytope Containment and Exact Flow Duality)

Let $(S_r, \le_w)$ be the right weak Bruhat order on the symmetric group $S_r$, whose cover relations are $\pi \lessdot_w \pi s_i$ whenever $\pi(i) < \pi(i+1)$ ($1 \le i \le r-1$), and let $w_0 = (r, r-1, \dots, 1)$ be its unique maximum element. Define the compact totally unimodular filter polytope
$$\mathcal{Q}_r := \Big\{ x \in [0, 1]^{S_r} : x_{w_0} = 1,\;\; x_\pi \le x_{\pi'} \text{ for all } \pi \lessdot_w \pi' \Big\}.$$

1. *(Matroid containment)* For every loopless matroid $M$ of rank $r \ge 1$, there exists $x \in \mathcal{Q}_r$ such that the normalized flag $h$-vector $\bar{\beta}_M(S) := \beta_M(S) / |\mu_M(\hat{0}, \hat{1})|$ satisfies
   $$\bar{\beta}_M(S) = \sum_{\substack{\pi \in S_r\\ \operatorname{Des}(\pi) = S}} x_\pi \qquad (\forall\, S \subseteq [r-1]),$$
   where $\operatorname{Des}(\pi) = \{i \in [r-1] : \pi(i) > \pi(i+1)\}$. In particular, for all $r \ge 1$ and $m \ge 1$:
   $$\begin{gathered}\beta_M(S) \le \beta_{B_r}(S)\,|\mu_M(\hat{0},\hat{1})|, \qquad \beta_d(M) \le A(r,d)\,|\mu_M(\hat{0},\hat{1})|,\\ \binom{m+r-1}{r}\,|\mu_M(\hat{0},\hat{1})| \le M_M(m) \le m^r\,|\mu_M(\hat{0},\hat{1})|,\end{gathered}$$
   where $A(r, d)$ are the Eulerian numbers.
2. *(Exact single-tangent cover-edge flow duality)* For $r \ge 2$ and $m \ge 2$, extend $M(k; x) := \sum_{\pi \in S_r} \binom{k + \operatorname{des}(\pi)}{r} x_\pi$ to $\mathcal{Q}_r$. For any positive integers $A, B, E$ with $4BE > A^2$, set
   $$w_\pi := A\binom{m + \operatorname{des}(\pi)}{r} - B\binom{m - 1 + \operatorname{des}(\pi)}{r} - E\binom{m + 1 + \operatorname{des}(\pi)}{r} \qquad (\pi \in S_r).$$
   If there exists a nonnegative integer cover-edge flow $f : E(S_r) \to \mathbb{Z}_{\ge 0}$ such that
   $$r_\pi := w_\pi + \sum_{\pi \lessdot_w \pi'} f(\pi, \pi') - \sum_{\tau \lessdot_w \pi} f(\tau, \pi) \;\ge\; 0 \qquad (\forall\, \pi \in S_r),$$
   then for every $x \in \mathcal{Q}_r$ (and hence every loopless rank-$r$ matroid $M$),
   $$M(m; x)^2 \;\ge\; \frac{4BE}{A^2}\, M(m-1; x)\, M(m+1; x) \;>\; M(m-1; x)\, M(m+1; x).$$
   Conversely, for any $c > 0$, by convexity of the projective image $\{(M(m-1;x)/M(m;x), M(m+1;x)/M(m;x)) : x \in \mathcal{Q}_r\}$, if $\min_{x \in \mathcal{Q}_r} M(m;x)^2 / (M(m-1;x)M(m+1;x)) > c$, then there exist positive integers $A, B, E$ with $4BE/A^2 > c$ admitting such a nonnegative integer flow.

---

### Theorem 3 (Unconditional All-$m$ Log-Concavity of $M_M(m)$ for Rank $r \le 8$, Computer-Assisted)

For every loopless matroid $M$ of rank $r \in \{1, 2, 3, 4, 5, 6, 7, 8\}$ and every integer $m \ge 2$,
$$M_M(m)^2 \;>\; M_M(m-1)\, M_M(m+1).$$
In particular, no matroid of rank at most $8$ (paving or non-paving, representable or non-representable) can trigger failure of log-concavity for $H^*_{M^{\oplus n}}$ or $F^*_{M^{\oplus n}}$ via the direct-sum amplification mechanism of Theorem 1.

The proof splits at the exact minimal Taylor-positivity thresholds
$$m_0(2) = 2,\quad m_0(3) = 3,\quad m_0(4) = 5,\quad m_0(5) = 7,\quad m_0(6) = 9,\quad m_0(7) = 12,\quad m_0(8) = 14:$$

- For every $r \in \{2,\dots,8\}$ and every $m \ge m_0(r)$, the symmetric quadratic form
  $$Q_{a,b}^{(r)}(m) := \binom{m+a}{r}\binom{m+b}{r} - \frac{1}{2}\binom{m-1+a}{r}\binom{m+1+b}{r} - \frac{1}{2}\binom{m+1+a}{r}\binom{m-1+b}{r}$$
  has nonnegative Taylor coefficients at $t = m - m_0(r) \ge 0$ for every $0 \le a, b \le r-1$, and strictly positive constant term for $a = b = r-1$.

- For all $38$ remaining finite pairs $(r, m)$ with $3 \le r \le 8$ and $2 \le m < m_0(r)$, explicit pure-integer cover-edge flow certificates in `data/certs/flow_r{r}_m{m}.txt` establish the strict lower bounds $c_{\mathrm{cert}} = 4BE/A^2 > 1$ listed in Table 1.

#### Table 1: Certified Lower Bounds $M_M(m)^2 / (M_M(m-1)M_M(m+1)) \ge 4BE/A^2$ for All 38 Finite Cases ($r = 3,\dots,8$, $2 \le m < m_0(r)$)

| $r$ | $m$ | $A$ | $B$ | $E$ | Certified $4BE/A^2$ (rounded down to 6 dec.) | Nonzero flow edges / $\lvert E(S_r)\rvert$ |
|---:|---:|---:|---:|---:|---:|---:|
| 3 | 2 | 2000000 | 3999649 | 400032 | 1.599987 | 2/6 |
| 4 | 2 | 2000000 | 5001708 | 333217 | 1.666654 | 24/36 |
| 4 | 3 | 2000000 | 3000353 | 428518 | 1.285705 | 13/36 |
| 4 | 4 | 2000000 | 2334609 | 499724 | 1.166660 | 3/36 |
| 5 | 2 | 2000000 | 7081111 | 234230 | 1.658608 | 123/240 |
| 5 | 3 | 2000000 | 3628675 | 361211 | 1.310717 | 150/240 |
| 5 | 4 | 2000000 | 2666642 | 444446 | 1.185178 | 122/240 |
| 5 | 5 | 2000000 | 2251231 | 499724 | 1.124994 | 60/240 |
| 5 | 6 | 2000000 | 1999705 | 545532 | 1.090903 | 29/240 |
| 6 | 2 | 2000000 | 9446495 | 162622 | 1.536207 | 498/1800 |
| 6 | 3 | 2000000 | 4588969 | 284250 | 1.304414 | 872/1800 |
| 6 | 4 | 2000000 | 3180905 | 375877 | 1.195629 | 939/1800 |
| 6 | 5 | 2000000 | 2545061 | 446350 | 1.135987 | 989/1800 |
| 6 | 6 | 2000000 | 2201203 | 499724 | 1.099993 | 893/1800 |
| 6 | 7 | 2000000 | 1998943 | 538743 | 1.076916 | 533/1800 |
| 6 | 8 | 2000000 | 1856834 | 571521 | 1.061219 | 381/1800 |
| 7 | 2 | 2000000 | 11983236 | 111573 | 1.337005 | 2016/15120 |
| 7 | 3 | 2000000 | 5658597 | 222757 | 1.260492 | 5328/15120 |
| 7 | 4 | 2000000 | 3795950 | 313166 | 1.188762 | 7120/15120 |
| 7 | 5 | 2000000 | 2959242 | 384961 | 1.139192 | 7469/15120 |
| 7 | 6 | 2000000 | 2496281 | 443020 | 1.105902 | 7414/15120 |
| 7 | 7 | 2000000 | 2205995 | 490922 | 1.082971 | 7254/15120 |
| 7 | 8 | 2000000 | 2008210 | 531141 | 1.066642 | 7227/15120 |
| 7 | 9 | 2000000 | 1874983 | 562503 | 1.054683 | 5655/15120 |
| 7 | 10 | 2000000 | 1777728 | 588249 | 1.045746 | 3826/15120 |
| 7 | 11 | 2000000 | 1700016 | 611103 | 1.038884 | 2352/15120 |
| 8 | 2 | 2000000 | 14588315 | 75811 | 1.105954 | 7287/141120 |
| 8 | 3 | 2000000 | 6817428 | 173592 | 1.183450 | 30297/141120 |
| 8 | 4 | 2000000 | 4467809 | 260500 | 1.163864 | 53013/141120 |
| 8 | 5 | 2000000 | 3409646 | 332094 | 1.132322 | 58908/141120 |
| 8 | 6 | 2000000 | 2826981 | 391154 | 1.105784 | 59161/141120 |
| 8 | 7 | 2000000 | 2463931 | 440544 | 1.085470 | 58867/141120 |
| 8 | 8 | 2000000 | 2218117 | 482437 | 1.070101 | 58883/141120 |
| 8 | 9 | 2000000 | 2041523 | 518418 | 1.058362 | 59278/141120 |
| 8 | 10 | 2000000 | 1908830 | 549688 | 1.049260 | 59987/141120 |
| 8 | 11 | 2000000 | 1805736 | 577100 | 1.042090 | 60541/141120 |
| 8 | 12 | 2000000 | 1727289 | 599992 | 1.036359 | 53436/141120 |
| 8 | 13 | 2000000 | 1666651 | 619051 | 1.031741 | 36688/141120 |

---

### Theorem 4 (Exact Convex-Hull Phase Transition at Rank $r = 9$)

For every integer $r \ge 9$, the convex hull $\operatorname{conv}\{\bar{\beta}_M : \operatorname{rk}(M) = r\} \subset \mathcal{Q}_r$ of normalized flag $h$-vectors of actual realizable rank-$r$ matroids contains vectors violating $M(2)^2 \ge M(1)M(3)$. Specifically:

1. *(Asymptotic chord criterion)* The chord $(1-\lambda)e_{r-1} + \lambda\bar{\beta}_{B_r}$ ($\lambda \in (0,1)$), joining $\lim_{q\to\infty}\bar{\beta}_{\mathrm{PG}(r-1,q)} = e_{r-1}$ and the Boolean lattice $B_r$, violates $M(2)^2 \ge M(1)M(3)$ if and only if
   $$3^r - \binom{r+2}{2} \;>\; 2\big(2^r - r - 1\big)\!\left(r + 1 + \sqrt{\frac{r(r+1)}{2}}\right).$$
   This inequality fails for all $1 \le r \le 8$ (at $r=8$: $6516 < 7410$) and holds for every $r \ge 9$ (at $r=9$: $19628 > 16775.04\dots$, achieving exact minimum ratio $\frac{21168085}{24078649} \approx 0.879123$ at $\lambda^* = \frac{141060}{9853256} = \frac{35265}{2463314}$, and ratio $\frac{23222761}{26215936} \approx 0.885826$ at the Lean witness $\lambda = \frac{9}{512}$).
2. *(Explicit finite realizable witnesses)* For each $(r, q, \lambda) \in \{(9, 7, \frac{1}{62}), (10, 4, \frac{1}{70}), (11, 3, \frac{1}{82}), (12, 2, \frac{1}{129})\}$, the convex combination $(1-\lambda)\bar{\beta}_{\mathrm{PG}(r-1,q)} + \lambda\bar{\beta}_{B_r}$ of two finite realizable rank-$r$ matroids satisfies $M(2)^2 < M(1)M(3)$ (exact ratios rounded to 6 decimals: $0.989322$, $0.892033$, $0.818552$, and $0.926694$, verified in exact rational arithmetic). For every $r \ge 13$, continuity from $q \to \infty$ in Part 1 likewise yields finite prime powers $q$ for which $(1-\lambda)\bar{\beta}_{\mathrm{PG}(r-1,q)} + \lambda\bar{\beta}_{B_r}$ strictly violates $M(2)^2 \ge M(1)M(3)$.

Consequently, no linear or convex-hull inequality valid on all normalized flag $h$-vectors of rank-$r$ matroids can prove $M_M(2)^2 \ge M_M(1)M_M(3)$ for any $r \ge 9$; Theorem 3 attains the exact maximum rank achievable by any convex relaxation in normalized flag-$h$ space.

---

### Theorem 5 (General Non-Paving Coalescence, Universal Truncation, and Rank-4 Incidence Identity)

1. *(Universal Truncation Identity — all loopless matroids)* For every loopless matroid $M$ of rank $r \ge 2$ with rank-$(r-1)$ truncation $\operatorname{Tr}(M)$,
   $$\widetilde{\Gamma}_M(z) = \Gamma_M(z) + z\,\Gamma_{\operatorname{Tr}(M)}(z), \qquad F^*_M(x) = (1 + x)\, H^*_M(x) + x\, H^*_{\operatorname{Tr}(M)}(x).$$
2. *(General Non-Paving Hyperplane-Coalescence Formula)* Let $M$ be any loopless matroid of rank $r \ge 2$ on $E$, and let $M'$ be a rank-$r$ matroid obtained from $M$ by coalescing a family $\mathcal{H}$ of proper rank-$r$ subsets $H \subsetneq E$ into hyperplanes such that $\mathcal{L}_{\le r-2}(M') = \mathcal{L}_{\le r-2}(M)$ and every hyperplane of $M$ contained in some $H \in \mathcal{H}$ is replaced by $H$ (Crapo-valid coalescence; cf. Bérczi–Coron–Eur–Li `arXiv:2610.17135v1`, Lemma 3.7(a)–(b) / `lem:coalescence` and Lemma 3.9 / `lem:coalescence-flags`). Then for every $S \subseteq [r-1]$,
   $$\beta_{M'}(S) = \begin{cases} \beta_M(S) & \text{if } r-1 \notin S, \\[4pt] \displaystyle \beta_M(S) - \sum_{H \in \mathcal{H}} \beta_{M|H}(S) & \text{if } r-1 \in S, \end{cases}$$
   where $M|H$ is the rank-$r$ restriction of $M$ to $H$. Consequently,
   $$\Gamma_{M'}(z) = \Gamma_M(z) - \sum_{H \in \mathcal{H}} \Gamma_{M|H}(z), \qquad \widetilde{\Gamma}_{M'}(z) = \widetilde{\Gamma}_M(z) - \sum_{H \in \mathcal{H}} \Gamma_{M|H}(z),$$
   $$H^*_{M'}(x) = H^*_M(x) - \sum_{H \in \mathcal{H}} H^*_{M|H}(x), \qquad F^*_{M'}(x) = F^*_M(x) - (1 + x)\sum_{H \in \mathcal{H}} H^*_{M|H}(x).$$
   When $M = U_{r,n}$ and $M'$ is paving, $M|H = U_{r,|H|}$ and $\operatorname{Tr}(M) = U_{r-1,n}$, recovering Theorem 3.2 and Lemma 3.3 of Liu–Wang–Xiao (`arXiv:2611.40956v1`).
3. *(Rank-4 Interlacing Criterion and Incidence Identity)* For every loopless simple matroid $M$ of rank $4$, $H^*_M(x)$ has degree $3$ and is always real-rooted (since $\Gamma_M(z) = \beta_M(\{1,2,3\}) + (\beta_M(\{2,3\})+\beta_M(\{1,3\}))z$ has degree $1$ with positive coefficients). By Part 1, $H^*_M(x) \preceq F^*_M(x)$ (which implies real-rootedness of $F^*_M(x)$) holds if and only if
   $$\beta_M(\{1,2\})\big(\beta_M(\{2,3\}) + \beta_M(\{1,3\})\big) \;\ge\; \beta_M(\{1,2,3\})\,\beta_M(\{2\}).$$
   Moreover, if each rank-$2$ flat (line) $L \in \mathcal{L}_2(M)$ contains $s_L$ atoms and lies in $d_L$ hyperplanes (planes), then
   $$\beta_M(\{1,2,3\}) + \beta_M(\{1,3\}) = \sum_{L \in \mathcal{L}_2(M)} (s_L - 1)(d_L - 1).$$

---

## 3. Proofs

### Proof of Theorem 1

**Part 1.** Let $\mathcal{L} = \mathcal{L}(M)$ have rank $r$. By Björner's EL-labeling of geometric lattices (see Nyman–Swartz `arXiv:math/0405535v2`, Proposition 3.1 / `combinatorial h_S`), for every interval $[x, y]$ in $\mathcal{L}$, $|\mu_M(x, y)|$ equals the number of strictly falling (all-descent) maximal chains in $[x, y]$. Therefore, for any $S \subseteq [r-1]$, a chain $\hat{0} = F_0 < F_1 < \cdots < F_k < F_{k+1} = \hat{1}$ of rank set $S$ weighted by $\prod_{i=1}^{k+1} |\mu_M(F_{i-1}, F_i)|$ counts pairs consisting of that chain together with a strictly falling refinement inside every open interval $(F_{i-1}, F_i)$. Concatenating these refinements yields a bijection between such weighted chains and maximal chains $C$ of $\mathcal{L}$ whose descent set satisfies $\operatorname{Des}(C) \supseteq [r-1] \setminus S$. Since $\beta_M(T)$ counts maximal chains with descent set exactly $T$ (`arXiv:math/0405535v2`, Proposition 3.1), summing over all $T \supseteq [r-1] \setminus S$ yields $\alpha_M^\mu(S) = \sum_{T \supseteq [r-1]\setminus S} \beta_M(T)$.

**Part 2.** Grouping each $m$-step multichain $\hat{0} = F_0 \le F_1 \le \cdots \le F_m = \hat{1}$ by its underlying strict proper chain $G_1 < \cdots < G_k$ (with rank set $S \subseteq [r-1]$, $|S| = k$), repeated elements contribute factor $|\mu_M(x, x)| = 1$ and the $k+1$ strict jumps occur at $k+1$ chosen positions among the $m$ steps, giving $\binom{m}{k+1}$ ways:
$$M_M(m) = \sum_{S \subseteq [r-1]} \binom{m}{|S| + 1}\,\alpha_M^\mu(S) = \sum_{S \subseteq [r-1]} \binom{m}{|S|+1} \sum_{T \supseteq [r-1]\setminus S} \beta_M(T).$$
Interchanging the order of summation, for a fixed $T \subseteq [r-1]$ of cardinality $d = |T|$, writing $U = S \cap T$ (so $S = ([r-1]\setminus T) \sqcup U$, $|S| = r - 1 - d + |U|$):
$$\sum_{S \supseteq [r-1]\setminus T} \binom{m}{|S|+1} = \sum_{u=0}^{d} \binom{d}{u}\binom{m}{r - d + u} = \sum_{u=0}^{d} \binom{d}{d-u}\binom{m}{r - d + u} = \binom{m + d}{r}$$
by Chu–Vandermonde. Summing over all $T \subseteq [r-1]$ gives $M_M(m) = \sum_{d=0}^{r-1} \beta_d(M)\binom{m+d}{r}$.

For $Z_M(m)$, the classical identity $Z_M(m) = \sum_{S \subseteq [r-1]} \binom{m}{|S|+1}\alpha_M(S) = \sum_{T \subseteq [r-1]} \beta_M(T) \sum_{S \supseteq T} \binom{m}{|S|+1} = \sum_{d=0}^{r-1} \beta_d(M)\binom{m + r - 1 - d}{r}$ holds as a polynomial in $m$ of degree $r$. Substituting $-m$ and using $\binom{-m + r - 1 - d}{r} = (-1)^r \binom{m + d}{r}$ yields $(-1)^r Z_M(-m) = \sum_{d=0}^{r-1} \beta_d(M)\binom{m+d}{r} = M_M(m)$. Finally, $\sum_{m \ge 1} \binom{m+d}{r} t^{m-1} = \frac{t^{r-1-d}}{(1-t)^{r+1}}$ yields $\sum_{m \ge 1} M_M(m) t^{m-1} = \frac{\sum_{d=0}^{r-1} \beta_{r-1-d}(M) t^d}{(1-t)^{r+1}}$.

**Part 3.** Following Caiolo–Ferroni–Hoster (`arXiv:2605.28474v1`, §3, Proposition 3.4 / `prop:augmented-chow-of-rev-kernel`) and Bérczi–Coron–Eur–Li (`arXiv:2610.17135v1`, eq. (7), Proposition 2.4 / `prop:zeta-chow`, Lemma 2.5 / `lem:constant-terms-multichain`, Proposition 2.6 / `prop:zeta-amplification`), let $\kappa^* := (\chi^{\mathrm{rev}})^{\mathrm{sgn}}$ be the sign-twisted reverse characteristic kernel in the incidence algebra of $\mathcal{L}(M)$. Then
$$H^* = (1-t)\sum_{m \ge 1} t^{m-1} (\kappa^*)^{-m}, \qquad F^* = H^* \cdot \big((\zeta^{\mathrm{rev}})^{-1}\big)^{\mathrm{sgn}} = (1-t)\sum_{m \ge 1} t^{m-1}\Big((\kappa^*)^{-m}\cdot \big((\zeta^{\mathrm{rev}})^{-1}\big)^{\mathrm{sgn}}\Big),$$
using $g = \zeta$ for $\kappa = \chi$ (`arXiv:2605.28474v1`, §2.2 and Proposition 3.4). Since $\mathcal{L}(M^{\oplus n}) \cong \mathcal{L}(M)^n$, the incidence functions $\kappa^*$ and $((\zeta^{\mathrm{rev}})^{-1})^{\mathrm{sgn}}$ factor componentwise over the direct sum, so evaluating at $(\hat{0}, \hat{1})$ gives
$$H^*_{M^{\oplus n}}(t) = (1-t)\sum_{m \ge 1} t^{m-1} \big(Q_m^*(M; t)\big)^n, \qquad F^*_{M^{\oplus n}}(t) = (1-t)\sum_{m \ge 1} t^{m-1} \big(\widetilde{Q}_m^*(M; t)\big)^n,$$
where $Q_m^*(M; t) := (\kappa^*)^{-m}(\hat{0}, \hat{1}; t)$ and $\widetilde{Q}_m^*(M; t) := ((\kappa^*)^{-m}\cdot ((\zeta^{\mathrm{rev}})^{-1})^{\mathrm{sgn}})(\hat{0}, \hat{1}; t)$.

At $t = 0$: $\chi^{\mathrm{rev}}(x, y; 0) = [t^{\rho(x,y)}]\chi(x, y; t) = \zeta(x, y)$, so $\kappa^*(x, y; 0) = (-1)^{\rho(x,y)}\zeta(x, y)$, whose incidence inverse is $((\kappa^*)^{-1})(x, y; 0) = (-1)^{\rho(x,y)}\mu_M(x, y) = |\mu_M(x, y)|$. Moreover $\zeta^{\mathrm{rev}}(x, y; 0) = \delta(x, y)$, so $((\zeta^{\mathrm{rev}})^{-1})^{\mathrm{sgn}}(x, y; 0) = \delta(x, y)$. Since evaluation at $t=0$ is an algebra homomorphism on the incidence algebra,
$$Q_m^*(M; 0) = \widetilde{Q}_m^*(M; 0) = |\mu_M|^m(\hat{0}, \hat{1}) = M_M(m).$$
Because $\beta_{r-1}(M) = |\mu_M(\hat{0},\hat{1})| \ge 1$ and $\beta_d(M) \ge 0$, the sequence $M_M(m)$ is strictly increasing in $m \ge 1$. Expanding $(Q_m^*(M; t))^n = \sum_{k \ge 0} \binom{n}{k} M_M(m)^{n-k} (Q_m^*(M;t) - M_M(m))^k$ (and identically for $\widetilde{Q}_m^*$), for fixed $j \ge 0$ the $[t^j]$ coefficient comes from terms $1 \le m \le j+1$: the term $m = j+1$ contributes $M_M(j+1)^n$, while each term $1 \le m \le j$ contributes $O(n^{j+1-m} M_M(m)^n) = O(n^j M_M(j)^n)$. Dividing by $M_M(j+1)^n$ gives limit $1$. $\square$

---

### Proof of Theorem 2

**Part 1.** Fix a linear ordering on the atoms of $\mathcal{L}(M)$ and endow $\mathcal{L}(M)$ with Björner's minimal EL-labeling $\lambda$ (Nyman–Swartz `arXiv:math/0405535v2`, §2–§4). By Nyman–Swartz Lemma 4.2, the set of edge labels of the minimal labeling of any maximal chain $C$ is an NBC-basis $B_j$ of $M$. Let $B_1, \dots, B_\mu$ be the NBC-bases of $M$, where $\mu = |\mu_M(\hat{0},\hat{1})|$. Order the elements of each $B_j$ increasingly as $a_{j,1} < a_{j,2} < \cdots < a_{j,r}$, and let $U_j \subseteq S_r$ be the set of permutations $\pi \in S_r$ such that $(a_{j,\pi(1)}, \dots, a_{j,\pi(r)})$ is the minimal labeling of its associated maximal chain.

By Nyman–Swartz Lemma 4.3 (`switching lemma`), if $\pi \in U_j$ and $\pi(i) < \pi(i+1)$, then $\pi s_i \in U_j$; hence each $U_j$ is an upper order ideal (filter) in right weak Bruhat order $(S_r, \le_w)$. By the proof of Nyman–Swartz Proposition 4.4 (`arXiv:math/0405535v2`), the reverse-ordered sequence $(a_{j,r}, \dots, a_{j,1})$ is always a minimal labeling of its chain because $B_j$ is an NBC-basis; hence $w_0 \in U_j$ for every $j = 1, \dots, \mu$.

Since distinct maximal chains have distinct minimal labelings and the minimal labelings partition across $B_1, \dots, B_\mu$, Nyman–Swartz Proposition 3.1 (`combinatorial h_S`) yields
$$\beta_M(S) = \sum_{j=1}^{\mu} \#\{\pi \in U_j : \operatorname{Des}(\pi) = S\} = \mu \sum_{\substack{\pi \in S_r\\ \operatorname{Des}(\pi) = S}} x_\pi, \qquad x := \frac{1}{\mu}\sum_{j=1}^{\mu} \mathbf{1}_{U_j}.$$
Because each $\mathbf{1}_{U_j} \in \mathcal{Q}_r$ and $\mathcal{Q}_r$ is convex, $x \in \mathcal{Q}_r$. The corollaries follow immediately from $\mathbf{1}_{\{w_0\}} \le x \le \mathbf{1}_{S_r}$ componentwise, using $\sum_{\pi \in S_r} \binom{m + \operatorname{des}(\pi)}{r} = \sum_{d=0}^{r-1} A(r,d)\binom{m+d}{r} = m^r$ (Worpitzky's identity).

**Part 2.** Since $\mathcal{Q}_r$ is defined by difference constraints $x_\pi - x_{\pi'} \le 0$ and box bounds $0 \le x_\pi \le 1$, its constraint matrix is a transposed node–arc incidence matrix (totally unimodular), so its extreme points are precisely the indicator vectors $\mathbf{1}_U$ of upper order ideals $U \subseteq (S_r, \le_w)$ with $w_0 \in U$. For any nonnegative cover-edge flow $f : E(S_r) \to \mathbb{Z}_{\ge 0}$ and any upper order ideal $U \ni w_0$, no cover edge $(\pi, \pi')$ can leave $U$ (i.e., $\pi \in U$ and $\pi' \notin U$ is impossible since $U$ is upward-closed). Summing $r_\pi = w_\pi + \sum_{\pi \lessdot_w \pi'} f(\pi,\pi') - \sum_{\tau \lessdot_w \pi} f(\tau,\pi)$ over $\pi \in U$ therefore telescopes to
$$\sum_{\pi \in U} w_\pi = \sum_{\pi \in U} r_\pi + \sum_{\substack{\pi \notin U,\; \pi' \in U\\ \pi \lessdot_w \pi'}} f(\pi, \pi') \;\ge\; 0.$$
By convexity of $\mathcal{Q}_r$, $A\,M(m; x) \ge B\,M(m-1; x) + E\,M(m+1; x)$ for all $x \in \mathcal{Q}_r$. Since $M(m-1; x) > 0$ and $M(m+1; x) > 0$ (as $x_{w_0} = 1$ and $\binom{m-1+r-1}{r} \ge 1$ for $m \ge 2$), the AM-GM inequality yields
$$A\,M(m; x) \ge B\,M(m-1; x) + E\,M(m+1; x) \ge 2\sqrt{BE\,M(m-1;x)M(m+1;x)},$$
whence $M(m; x)^2 \ge \frac{4BE}{A^2} M(m-1; x) M(m+1; x) > M(m-1; x)M(m+1; x)$.

For the converse, $L_0(x) = M(m;x) > 0$ on the compact convex polytope $\mathcal{Q}_r$, so the projective map $x \mapsto (M(m-1;x)/M(m;x), M(m+1;x)/M(m;x))$ maps $\mathcal{Q}_r$ onto a compact convex polygon $P_{r,m} \subset \mathbb{R}_{>0}^2$. If $P_{r,m}$ is disjoint from the closed convex epigraph $\{(u, v) \in \mathbb{R}_{>0}^2 : uv \ge 1/c\}$, the separating hyperplane theorem gives a tangent line $\lambda u + (c'/\lambda)v \le 2$ with $c' > c$ separating $P_{r,m}$ from $\{(u,v): uv \ge 1/c'\}$. Approximating $\lambda, c'/\lambda$ by rationals yields integers $A, B, E > 0$ with $4BE/A^2 > c$ and $\min_{U \ni w_0} \sum_{\pi \in U} w_\pi \ge 0$; by Picard's max-flow/min-cut characterization of minimum-weight order ideals (Picard 1976), a feasible integral cover-edge flow $f \ge 0$ exists. $\square$

---

### Proof of Theorem 3

**Ranks $r = 1, 2$.** For $r = 1$, $\beta_0 = 1$ and $M_M(m) = m$, so $M_M(m)^2 - M_M(m-1)M_M(m+1) = 1 > 0$. For $r = 2$, $M_M(m) = \beta_0 \binom{m}{2} + \beta_1 \binom{m+1}{2}$ with $\beta_0 = 1, \beta_1 \ge 1$, and direct expansion gives $M_M(m)^2 - M_M(m-1)M_M(m+1) = \sum_{a,b \in \{0,1\}} \beta_a \beta_b Q_{a,b}^{(2)}(m)$ with $2(2!)^2 Q_{a,b}^{(2)}(2 + t) \in \mathbb{Z}_{\ge 0}[t]$ for all $a, b \in \{0,1\}$ and strictly positive for $a = b = 1$ (verified directly by both verifiers).

**Ranks $r \in \{3, 4, 5, 6, 7, 8\}$, regime $m \ge m_0(r)$.** Expanding $M_M(m) = \sum_{d=0}^{r-1} \beta_d(M)\binom{m+d}{r}$ yields
$$M_M(m)^2 - M_M(m-1)M_M(m+1) = \sum_{a=0}^{r-1} \sum_{b=0}^{r-1} \beta_a(M)\beta_b(M)\, Q_{a,b}^{(r)}(m).$$
Writing $m = m_0(r) + t$ with $t \ge 0$, the scaled polynomial $2(r!)^2 Q_{a,b}^{(r)}(m_0(r) + t) \in \mathbb{Z}[t]$ is computed exactly in integer arithmetic (without rounding) for all $0 \le a \le b \le r-1$. Both independent verifiers confirm that every coefficient of $t^k$ ($0 \le k \le 2r$) is $\ge 0$ at $(m_0(3),\dots,m_0(8)) = (3,5,7,9,12,14)$, and that the constant term for $a = b = r-1$ is strictly positive. Since $\beta_d(M) \ge 0$ and $\beta_{r-1}(M) = |\mu_M(\hat{0},\hat{1})| \ge 1$, it follows that $M_M(m)^2 > M_M(m-1)M_M(m+1)$ for every integer $m \ge m_0(r)$. (Both verifiers also confirm that $m_0(r) - 1$ has at least one strictly negative Taylor coefficient for each $r \in \{3,\dots,8\}$.)

**Ranks $r \in \{3, 4, 5, 6, 7, 8\}$, finite regime $2 \le m < m_0(r)$.** For each of the $38$ pairs $(r, m)$ listed in Table 1, the certificate file `data/certs/flow_r{r}_m{m}.txt` supplies positive integers $(A, B, E)$ satisfying $4BE > A^2$ and an explicit sparse map $f : E(S_r) \to \mathbb{Z}_{\ge 0}$ whose local residual $r_\pi \ge 0$ holds at every $\pi \in S_r$. Both independent verifiers confirm all $38$ certificates in exact integer arithmetic. Applying Theorem 2 completes the proof. $\square$

---

### Proof of Theorem 4

**Part 1.** For the Boolean lattice $B_r$, $\bar{\beta}_d(B_r) = A(r,d)$, giving $M(1)=1$, $M(2) = 2^r$, $M(3) = 3^r$. For $\mathrm{PG}(r-1, q)$, $\alpha_{\mathrm{PG}(r-1,q)}(S)$ is the $q$-multinomial coefficient of degree $\binom{r}{2} - \sum \binom{r_i}{2}$, which achieves its unique maximum degree $\binom{r}{2}$ at $S = [r-1]$, while $|\mu_{\mathrm{PG}(r-1,q)}(\hat{0},\hat{1})| = q^{\binom{r}{2}}$; hence $\lim_{q\to\infty} \bar{\beta}_{\mathrm{PG}(r-1,q)} = e_{r-1}$, which has $M(1)=1$, $a_1 := M(2) = r+1$, $b_1 := M(3) = \binom{r+2}{2}$.

Along the chord $v(\lambda) = (1-\lambda)e_{r-1} + \lambda\bar{\beta}_{B_r}$ ($\lambda \in (0,1)$), setting $a_2 = 2^r$ and $b_2 = 3^r$, the defect is the convex quadratic
$$f(\lambda) := M(2; v(\lambda))^2 - M(3; v(\lambda)) = (a_2 - a_1)^2 \lambda^2 + \big(2a_1(a_2 - a_1) - (b_2 - b_1)\big)\lambda + (a_1^2 - b_1).$$
Since $f(0) = a_1^2 - b_1 = \frac{r(r+1)}{2} > 0$, $f(1) = 4^r - 3^r > 0$, and $a_2 > a_1$ for all $r \ge 2$, the unique global minimizer $\lambda^* = \frac{(b_2 - b_1) - 2a_1(a_2 - a_1)}{2(a_2 - a_1)^2}$ of the convex quadratic $f$ always satisfies $\lambda^* < 1$: indeed $f'(1) = 2a_2(a_2 - a_1) - (b_2 - b_1) > 0$ for every $r \ge 2$ (for $r = 2$, $2\cdot 4\cdot 1 - 3 = 5 > 0$; for $r \ge 3$, $2^r \ge 2(r+1)$ implies $2^r - r - 1 \ge 2^{r-1}$, whence $2a_2(a_2 - a_1) \ge 4^r > 3^r > b_2 - b_1$). Therefore $\min_{\lambda \in (0,1)} f(\lambda) < 0$ if and only if $\lambda^* > 0$ (negative linear coefficient) and the discriminant is strictly positive, i.e.,
$$b_2 - b_1 > 2a_1(a_2 - a_1) + 2(a_2 - a_1)\sqrt{a_1^2 - b_1} = 2(2^r - r - 1)\!\left(r + 1 + \sqrt{\frac{r(r+1)}{2}}\right).$$
For $1 \le r \le 8$, direct integer evaluation of the squared inequality shows no crossing (at $r=8$: $6516 < 7410$). At $r = 9$, $3^9 - \binom{11}{2} = 19628 > 1004(10 + \sqrt{45}) = 16775.04\dots$ (squaring: $(19628 - 10040)^2 = 91929744 > 45 \cdot 1004^2 = 45360720$). For all $r \ge 9$, let $L(r) = 3^r - \binom{r+2}{2}$ and $R(r) = 2(2^r - r - 1)(r+1+\sqrt{r(r+1)/2})$. Since $3\binom{r+2}{2} - \binom{r+3}{2} = r(r+2) > 0$ for $r \ge 2$, we have
$$\frac{L(r+1)}{L(r)} = 3 + \frac{r(r+2)}{3^r - \binom{r+2}{2}} > 3 \qquad (\forall\, r \ge 2).$$
Meanwhile, for all $r \ge 9$, $\frac{2^{r+1}-r-2}{2^r-r-1} = 2 + \frac{r}{2^r-r-1} \le 2 + \frac{9}{502}$, while $\frac{r+2}{r+1} < \frac{r+1}{r}$ and $\sqrt{\frac{r+2}{r}} = \sqrt{1 + \frac{2}{r}} < 1 + \frac{1}{r} = \frac{r+1}{r} \le \frac{10}{9}$, whence
$$\frac{R(r+1)}{R(r)} = \frac{2^{r+1}-r-2}{2^r-r-1}\cdot\frac{r+2+\sqrt{(r+1)(r+2)/2}}{r+1+\sqrt{r(r+1)/2}} < \left(2 + \frac{9}{502}\right)\cdot\frac{10}{9} = \frac{5065}{2259} < \frac{9}{4} < 3 < \frac{L(r+1)}{L(r)}.$$
By induction, $L(r) > R(r)$ for every $r \ge 9$.

**Part 2.** For each finite witness $(r, q, \lambda) \in \{(9,7,\frac{1}{62}), (10,4,\frac{1}{70}), (11,3,\frac{1}{82}), (12,2,\frac{1}{129})\}$, exact evaluation of $M_{\mathrm{PG}(r-1,q)}(1, 2, 3)$ via the $q$-binomial transition matrix $T_{ij} = \binom{r-i}{j-i}_q q^{\binom{j-i}{2}}$ and exact rational (or arbitrary-precision integer) comparison of $M(2)^2$ against $M(3)$ is performed by both verifiers (yielding ratios $0.989322$, $0.892033$, $0.818552$, and $0.926694$). For every $r \ge 13$ (indeed every $r \ge 9$), pick $\lambda_r \in (0, 1)$ with $f(\lambda_r) < 0$ by Part 1; because $\lim_{q \to \infty} \bar{\beta}_{\mathrm{PG}(r-1,q)} = e_{r-1}$ in $\mathbb{R}^{2^{r-1}}$ and $M(k; v)$ is continuous in $v$, the defect $M(2; (1-\lambda_r)\bar{\beta}_{\mathrm{PG}(r-1,q)} + \lambda_r\bar{\beta}_{B_r})^2 - M(3; (1-\lambda_r)\bar{\beta}_{\mathrm{PG}(r-1,q)} + \lambda_r\bar{\beta}_{B_r})$ converges to $f(\lambda_r) < 0$ as $q \to \infty$, and is therefore strictly negative for all sufficiently large prime powers $q$. $\square$

---

### Proof of Theorem 5

**Part 1 (Universal Truncation Identity).** By the definitions of $\Gamma_M(z)$ and $\widetilde{\Gamma}_M(z)$ (`arXiv:2611.40956v1`, eqs. (3.7)–(3.8)),
$$\widetilde{\Gamma}_M(z) - \Gamma_M(z) = \sum_{\substack{S \subseteq [r-1]\text{ stable}\\ r-1 \in S}} \beta_M([r-1]\setminus S)\, z^{|S|}.$$
For $r = 2$, the only stable set containing $1$ is $\{1\}$, giving $\beta_M(\emptyset) z = z = z\,\Gamma_{\operatorname{Tr}(M)}(z)$. For $r \ge 3$, a stable subset $S \subseteq [r-1]$ containing $r-1$ cannot contain $r-2$, so $T := S \setminus \{r-1\}$ ranges over all stable subsets of $[r-3]$, with $[r-1]\setminus S = [r-2]\setminus T$ and $|S| = |T| + 1$. Since the flats of rank $\le r-2$ in $\mathcal{L}(M)$ and $\mathcal{L}(\operatorname{Tr}(M))$ coincide as graded posets, $\beta_M(A) = \beta_{\operatorname{Tr}(M)}(A)$ for every $A \subseteq [r-2]$. Hence
$$\widetilde{\Gamma}_M(z) - \Gamma_M(z) = z\sum_{\substack{T \subseteq [r-3]\text{ stable}}} \beta_{\operatorname{Tr}(M)}([r-2]\setminus T)\, z^{|T|} = z\,\Gamma_{\operatorname{Tr}(M)}(z).$$
Substituting $z = x/(1+x)^2$ and multiplying by $(1+x)^r$ yields $F^*_M(x) = (1+x)H^*_M(x) + xH^*_{\operatorname{Tr}(M)}(x)$.

**Part 2 (General Non-Paving Coalescence).** Because $\mathcal{L}_{\le r-2}(M') = \mathcal{L}_{\le r-2}(M)$, for every $A \subseteq [r-2]$ we have $\alpha_{M'}(A) = \alpha_M(A)$ and therefore $\beta_{M'}(A) = \beta_M(A)$. Now let $S = A \cup \{r-1\}$ with $A \subseteq [r-2]$. Under a Crapo-valid coalescence along $\mathcal{H}$, every chain of rank set $T \cup \{r-1\}$ ($T \subseteq A$) in $M$ whose hyperplane $K$ does not lie in any $H \in \mathcal{H}$ survives unchanged in $M'$; meanwhile, for each $H \in \mathcal{H}$, all chains of rank set $T \cup \{r-1\}$ ending at a hyperplane $K \subset H$ in $M$ (counted by $\alpha_{M|H}(T \cup \{r-1\})$) are replaced by the chains of rank set $T$ inside $H$ extended by the single coalesced hyperplane $H$ (counted by $\alpha_{M|H}(T)$). Hence
$$\alpha_M(T \cup \{r-1\}) - \alpha_{M'}(T \cup \{r-1\}) = \sum_{H \in \mathcal{H}} \big(\alpha_{M|H}(T \cup \{r-1\}) - \alpha_{M|H}(T)\big)$$
(cf. `arXiv:2610.17135v1`, Lemma 3.9 / `lem:coalescence-flags`). Applying Möbius inversion over $T \subseteq A$ and using $\alpha_M(T) - \alpha_{M'}(T) = 0$ gives
$$\begin{aligned}
\beta_M(A \cup \{r-1\}) - \beta_{M'}(A \cup \{r-1\}) &= \sum_{T \subseteq A} (-1)^{|A \setminus T|} \big(\alpha_M(T \cup \{r-1\}) - \alpha_{M'}(T \cup \{r-1\})\big)\\
&= \sum_{H \in \mathcal{H}} \sum_{T \subseteq A} (-1)^{|A \setminus T|} \big(\alpha_{M|H}(T \cup \{r-1\}) - \alpha_{M|H}(T)\big)\\
&= \sum_{H \in \mathcal{H}} \beta_{M|H}(A \cup \{r-1\}).
\end{aligned}$$
In $\Gamma_N(z) = \sum_{T \subseteq [r-2]\text{ stable}} \beta_N([r-1]\setminus T) z^{|T|}$, every index set $[r-1]\setminus T$ contains $r-1$, so $\Gamma_{M'}(z) = \Gamma_M(z) - \sum_{H \in \mathcal{H}} \Gamma_{M|H}(z)$ and hence $H^*_{M'}(x) = H^*_M(x) - \sum_{H \in \mathcal{H}} H^*_{M|H}(x)$. Since $\operatorname{Tr}(M') = \operatorname{Tr}(M)$, Part 1 immediately yields $\widetilde{\Gamma}_{M'}(z) = \widetilde{\Gamma}_M(z) - \sum_{H \in \mathcal{H}} \Gamma_{M|H}(z)$ and $F^*_{M'}(x) = F^*_M(x) - (1+x)\sum_{H \in \mathcal{H}} H^*_{M|H}(x)$.

**Part 3 (Rank-4 Interlacing and Incidence Identity).** For every simple rank-$4$ matroid $M$, $\Gamma_M(z) = \gamma_0 + \gamma_1 z$ with $\gamma_0 = \beta_M(\{1,2,3\}) > 0$ and $\gamma_1 = \beta_M(\{2,3\}) + \beta_M(\{1,3\}) > 0$, while $\Gamma_{\operatorname{Tr}(M)}(z) = \beta_M(\{1,2\}) + \beta_M(\{2\}) z$ with $\beta_M(\{2\}) = W_2 - 1 \ge 5 > 0$. By Part 1, $\widetilde{\Gamma}_M(z) = \Gamma_M(z) + z\,\Gamma_{\operatorname{Tr}(M)}(z)$ is a quadratic with positive coefficients (leading coefficient $\beta_M(\{2\}) > 0$, constant term $\gamma_0 > 0$). At the unique root $r_1 = -\gamma_0/\gamma_1 < 0$ of $\Gamma_M(z)$, we have $\widetilde{\Gamma}_M(r_1) = r_1 \Gamma_{\operatorname{Tr}(M)}(r_1)$. Thus $\widetilde{\Gamma}_M(z)$ has two negative real roots $z_1 \le r_1 \le z_2 < 0$ interlaced by $r_1$ if and only if $\widetilde{\Gamma}_M(r_1) \le 0 \iff \Gamma_{\operatorname{Tr}(M)}(r_1) \ge 0 \iff \beta_M(\{1,2\})\gamma_1 \ge \gamma_0 \beta_M(\{2\})$.

We verify that $\widetilde{\Gamma}_M(r_1) \le 0 \iff H^*_M(x) \preceq F^*_M(x)$:

- $(\Rightarrow)$ If $\widetilde{\Gamma}_M(r_1) \le 0$, then $\Gamma_M \preceq \widetilde{\Gamma}_M$ on $(-\infty, 0)$, so Proposition 2.4 (`prop:gamma-zeros`) of Liu–Wang–Xiao (`arXiv:2611.40956v1`) implies $H^*_M(x) \preceq F^*_M(x)$.
- $(\Leftarrow)$ Let $\phi(x) := x/(1+x)^2$, which maps $(-\infty, -1)$ strictly decreasingly onto $(-\infty, 0)$ and $(-1, 0)$ strictly increasingly onto $(-\infty, 0)$. Hence the three roots of $H^*_M(x) = (1+x)^3 \Gamma_M(\phi(x))$ are $\alpha_1 < -1 < \alpha_3 < 0$ with $\phi(\alpha_1) = \phi(\alpha_3) = r_1$ together with $\alpha_2 = -1$. If $H^*_M \preceq F^*_M$, then $F^*_M(x) = (1+x)^4 \widetilde{\Gamma}_M(\phi(x))$ (which has degree $4$ and positive leading coefficient $[x^4]F^*_M(x) = \gamma_0 > 0$) has four real roots $\xi_1 \le \alpha_1 \le \xi_2 \le -1 \le \xi_3 \le \alpha_3 \le \xi_4 \le 0$, so $F^*_M(\alpha_3) = \gamma_0 \prod_{k=1}^4 (\alpha_3 - \xi_k) \le 0$. Since $(1+\alpha_3)^4 > 0$, it follows that $\widetilde{\Gamma}_M(r_1) = F^*_M(\alpha_3)/(1+\alpha_3)^4 \le 0$.

Finally, for any simple rank-$4$ matroid $M$ with $W_1 = n$ atoms, lines $L \in \mathcal{L}_2$ of size $s_L$ in $d_L$ planes, and planes $H \in \mathcal{L}_3$ of size $n_H$:

- $\beta_M(\{1,2\}) = \alpha_M(\{1,2\}) - W_1 - W_2 + 1 = \sum_{L \in \mathcal{L}_2}(s_L - 1) - (n - 1)$,
- $\beta_M(\{1,3\}) = \sum_{H \in \mathcal{L}_3}(n_H - 1) - (n - 1)$,
- For each plane $H$, $|\mu_M(\hat{0}, H)| = \sum_{L \subset H}(s_L - 1) - (n_H - 1)$.

By the Möbius recurrence at $\hat{1}$,
$$\begin{aligned}
\beta_M(\{1,2,3\}) &= |\mu_M(\hat{0},\hat{1})| = \sum_{H \in \mathcal{L}_3} |\mu_M(\hat{0}, H)| - \beta_M(\{1,2\})\\
&= \sum_{H \in \mathcal{L}_3}\sum_{L \subset H}(s_L - 1) - \sum_{H \in \mathcal{L}_3}(n_H - 1) - \sum_{L \in \mathcal{L}_2}(s_L - 1) + (n - 1)\\
&= \sum_{L \in \mathcal{L}_2} (d_L - 1)(s_L - 1) - \beta_M(\{1,3\}). \qquad \square
\end{aligned}$$

---

## 4. Computational Observations on Non-Paving Matroids (Not Proofs)

Alongside Theorems 1–5, we ran targeted exact-arithmetic sweeps searching for non-paving counterexamples to either $M_M(m)^2 \ge M_M(m-1)M_M(m+1)$ (especially at rank $r \ge 9$, beyond the Theorem 4 barrier) or real-rootedness/interlacing of $H^*_M$ and $F^*_M$. No counterexample was found in any tested family. The sweep scripts depend on lab-internal modules and are not included in the archive, so the numbers in this section are not reproducible from the archive and were not independently re-run:

- **BCEL ordinary-Chow counterexample families** ($M_{47}, M_{97}, \mathrm{Gab}_{4,81}$ in rank $4$; $C(512, 512^3)$ in rank $7$): all fail $Z_M(3)^2 \ge Z_M(2)Z_M(4)$ while satisfying $M_M(m)^2 > M_M(m-1)M_M(m+1)$ for all $m \ge 2$ (now explained unconditionally by Theorem 3).
- **High-rank symmetric matroid families tested up to $r = 25$** (exact matrix DP for $M_M(m)$):
  - Uniform matroids $U_{r,n}$ ($2 \le r \le 25$, $n - r \le 5000$): minimum ratio $1.071433$ at $(r,n,m)=(2,5002,5)$.
  - Projective geometries $\mathrm{PG}(r-1,q)$ ($3 \le r \le 14$, $q \le 101$): minimum ratio $1.094138$ at $(3,101,5)$.
  - Affine geometries $\mathrm{AG}(r-1,q)$ ($3 \le r \le 14$, $q \le 50$): minimum ratio $1.094544$ at $(3,50,5)$.
  - Dowling lattices $Q_r(g)$ including partition lattices $\Pi_{r+1} = M(K_{r+1})$ ($3 \le r \le 18$, $g \in \{1,2,3,5,20,100\}$): minimum ratio $1.102352$ at $(3,100,5)$.
  - Paving matroids with one stressed hyperplane ($r \le 14$): minimum ratio $1.306711$.
  - Non-paving direct-sum truncations $\operatorname{Tr}^r(\mathrm{PG}(d-1,q) \oplus U_{r,N})$ ($r \le 12$) and Crapo–Schmitt free products $\mathrm{PG}(r_1-1,q) \Box U_{r_2,N}$ and $U_{r_1,N} \Box U_{r_2,K}$ ($5 \le r \le 14$): $0$ violations of $M_M(m)$ log-concavity and $0$ non-real-rooted $H^*_M$ hits (exact Sturm checks for $r \le 8$).
- **Random non-paving representable matroids:** $400$ rank-$5$ representable matroids over $\mathbb{F}_2, \mathbb{F}_3, \mathbb{F}_5$ gave $0/400$ violations of $H^*_M$ real-rootedness ($\min \gamma_1^2 / (4\gamma_0\gamma_2) = 5.468$).
- **Rank-4 interlacing criterion $I_4 := \frac{\beta(\{1,2\})(\beta(\{2,3\})+\beta(\{1,3\}))}{\beta(\{1,2,3\})\beta(\{2\})} \ge 1$:** Across $\mathrm{PG}(3,q)$, $\mathrm{AG}(3,q)$, $\operatorname{Tr}^4(\mathrm{PG}(d,q))$ ($d \le 20$), $U_{2,a}\oplus U_{2,b}$, $e \oplus M_3$, $\operatorname{Tr}^4(U_{2,s}^{\oplus k})$, plane books hinged on a common line, $\Pi_5$, inversive planes $S(3, q+1, q^2+1)$, and diverse $\mathbb{F}_2/\mathbb{F}_3/\mathbb{F}_5/\mathbb{F}_7$ subsets, we found $0$ violations. The ratio approaches $1^+$ on $S(3,q+1,q^2+1)$ ($1.0404$ at $q=100$, already covered by Liu–Wang–Xiao `arXiv:2611.40956v1` since inversive planes are paving) and approaches $2^+$ on $\mathrm{PG}(3,q)$, $\mathrm{AG}(3,q)$, and $\operatorname{Tr}^4(\mathrm{PG}(d,q))$ (with the stronger ratio $\beta(\{1,2\})\beta(\{2,3\})/(\beta(\{1,2,3\})\beta(\{2\}))$ approaching $1^+$).

---

## 5. Verification and Reproducibility

### Pipeline Architecture

- **Certificate generator:** `verify/generate_certificates.cpp` executes Dinic's max-flow algorithm on $(S_r, \le_w)$ in exact 64-bit integer arithmetic and writes the $38$ sparse flow files `data/certs/flow_r{r}_m{m}.txt` ($657{,}638$ total nonzero cover edges, $12\text{ MB}$ on disk) plus `data/certs/manifest.txt`.
- **Verifier 1 (Python standard library, no floating point):** `verify/verify_py.py` uses only Python arbitrary-precision `int` and `fractions.Fraction` (no `numpy`, no `scipy`, no `float`). It independently enumerates $S_r$ via `itertools.permutations`, checks all $38$ flow certificates (exact positivity of $A, B, E$, $4BE > A^2$, valid right Weak-Bruhat cover edges, no duplicates, nonnegative flow, and $r_\pi \ge 0$ at every $\pi \in S_r$), verifies exact Taylor positivity and minimality of $m_0(r)$ for $r=2,\dots,8$, checks Theorem 4 (both asymptotic $r \le 20$ and finite $q$-binomial witnesses $(9,7),(10,4),(11,3),(12,2)$), and checks Theorems 1 and 5 directly on explicit flat lattices (including the non-paving rank-$4$ coalescence $\operatorname{Tr}^4(U_{2,3}\oplus U_{2,3}\oplus U_{1,1}) \to M'$).
- **Verifier 2 (C++17, no floating point):** `verify/verify_cpp.cpp` is compiled with `-O3 -std=c++17 -Wall -Wextra -Werror` and shares no code with the generator or the Python verifier, and uses pure overflow-checked `__int128_t` (strict line-by-line token parsing, pre-narrowing index and $m \le 100$ bounds, and overflow-checked multiplication/addition in `binom128` and `wd[d]` rejecting $> 2^{120}$ inputs and partial trailing lines) together with exact base-$10^9$ `BigInt` arithmetic. Rather than enumerating the Bruhat graph via `std::next_permutation`, it decodes every vertex index $u$ independently by factorial-base unranking into an explicit permutation $p(u)$ and checks directly that each edge $(u, v)$ swaps a single adjacent ascent $p_u[i] < p_u[i+1]$.
- **Mutation tests:** `verify/test_tamper.py` runs $12$ concrete certificate mutations (decrementing one flow by $1$; flipping one cover edge orientation; setting one flow to $-1$; duplicating an edge; replacing a cover edge with a non-cover jump $0 \to 719$; violating $4BE > A^2$; tightening $E$ on $r=8, m=2$ by $+10000$; dropping one edge on $r=8, m=2$; appending trailing partial edge tokens `999 888`; injecting 32-bit narrowing wraparound $u + 2^{32}$; injecting 128-bit overflow wraparound $f + 2^{128}$; and supplying the large-$m$ overflow exploit `5 1000000 30625719278 30625719278 30625719278 0`) and asserts that **both** `verify_py.py` and `verify_cpp` reject every mutation with nonzero exit status.
- **Core Lean 4 formalization (`Lean 4.36.0`, zero Mathlib, zero `sorry`, zero `native_decide`):** `lean/DualChowLogConcavity.lean` formally proves in Lean's kernel six theorems with `#print axioms` audited to standard axioms only (`propext`, `Classical.choice`, `Quot.sound`, or none): `amgm_lc_from_linear` (AM-GM step of Theorem 2(2)), `telescoping_flow_nonneg` (general poset-filter telescoping duality of Theorem 2(2)), `rank2_all_m_lc` (unconditional all-$m$ log-concavity at rank $2$), `rank3_m2_sharp_8_over_5` (instantiation of `telescoping_flow_nonneg` on the hardcoded 6-vertex list `[0,1,2,3,4,5]`, hardcoded weights `w_r3_m2`, and single edge `[(0, 1, 1)]` under `U 0 = true → U 1 = true` on `Nat → Bool`, without formalizing $S_3$ or Weak-Bruhat order inside Lean), `rank8_chord_no_cross` (exact sum-of-squares positivity of the rank-$8$ chord for all rational $\lambda = p/q$), and `rank9_chord_crosses` (strict violation at rank $9$, $\lambda = 9/512$).

### Exact Replay Commands, Hardware, and Observed Runtime

Executed from the package root on an Apple M5 Max (macOS, single-threaded):

```bash
# Run all 4 verification layers in one command (about 4 s total):
bash run_all.sh

# Optional: regenerate all 38 exact flow certificates (~10s):
c++ -O3 -std=c++17 -Wall -Wextra -Werror verify/generate_certificates.cpp \
  -o gen_certs && ./gen_certs data/certs
```

**Observed output summary (2026-12-06, fresh unzip of the published archive; per-layer logs in `logs/`):**

- `verify_py.py`: exit code `0` (`5/5` sections; all `38/38` flow certificates verified; minimum certified lower bound `1031741968201/1000000000000` at $r=8, m=13$).
- `verify_cpp.cpp`: compiled cleanly with `-Wall -Wextra -Werror`, exit code `0` (`4/4` sections; all `38/38` flow certificates, Taylor polynomials, finite `BigInt` witnesses, and Theorems 1 & 5 poset identities verified).
- `test_tamper.py`: exit code `0` (`12/12` corrupted certificates rejected by both verifiers; unmodified certificates accepted by both).
- `lean/DualChowLogConcavity.lean` (`Lean 4.36.0`): exit code `0` (`6/6` theorems compiled; `#print axioms` shows only standard axioms, zero `sorryAx`, zero `Lean.ofReduceBool`).

### What the Verifiers Check and Do Not Check

The Python and C++17 verifiers check all $38$ finite flow certificates (including the exact right Weak-Bruhat cover-edge relations on $S_r$), all $r \le 8$ Taylor polynomials, all Theorem 4 finite witnesses and $r \le 20$ asymptotic bounds, and Theorems 1 and 5 on explicit finite matroids. The Lean 4 file formally proves the general AM-GM and poset-filter telescoping duality steps, rank-$2$ all-$m$ log-concavity, the 6-vertex hardcoded instantiation `rank3_m2_sharp_8_over_5` (where the bijection to $S_3$ and Weak-Bruhat cover structure are checked in Python/C++17 rather than in Lean), and the exact rank-$8$ vs. rank-$9$ chord phase transition. The verifiers do **not** formally check the paper proofs of Theorem 1 (general Vandermonde/reciprocity/amplification), the Nyman–Swartz containment $\bar{\beta}_M \in \mathcal{Q}_r$ in Theorem 2(1), the $r \ge 21$ inductive tail of Theorem 4(1), or the general algebraic proofs of Theorem 5; those steps are proved on paper in Section 3.

---

## 6. Scope and Limits

1. **Rank threshold $r \ge 9$ for $M_M(m)$:** Theorem 3 establishes $M_M(m)^2 > M_M(m-1)M_M(m+1)$ for all loopless matroids of rank $r \le 8$ and all $m \ge 2$. Whether $M_M(m)^2 \ge M_M(m-1)M_M(m+1)$ holds for all matroids of rank $r \ge 9$ remains open; Theorem 4 proves that no linear/convex-hull method on normalized flag $h$-vectors can establish $r \ge 9$.
2. **Real-rootedness of $H^*_M$ and $F^*_M$ for non-paving matroids:** Theorem 3 rules out BCEL-type direct-sum counterexamples of rank $\le 8$ via $M_M(m)$, and Theorem 5 extends the paving coalescence and truncation formulas to all matroids, but Conjecture 7.3 of Caiolo–Ferroni–Hoster (`arXiv:2605.28474v1`) remains open for general non-paving matroids (including the rank-$4$ interlacing inequality $I_4 \ge 1$ for $F^*_M$, which is verified computationally across tested families in Section 4 but not yet proved for all non-paving rank-$4$ matroids).
3. **Unread secondary references:** Picard (1976) is cited for the classical max-flow/min-cut equivalence for minimum-weight order ideals (the sufficiency direction used in Theorem 3 is proved self-containedly by direct telescoping in Theorem 2 and does not depend on Picard's converse). Stanley (*Enumerative Combinatorics*, Vol. 1, §3.12–§3.13) is cited as the classical reference for zeta-polynomial reciprocity and flag $h$-vectors via Nyman–Swartz (`arXiv:math/0405535v2`, Proposition 3.1) and Bérczi–Coron–Eur–Li (`arXiv:2610.17135v1`, §2).

---

## 7. AI Disclosure

Text and code were produced with substantial help from AI systems; the author directed the work.

---

## 8. References

1. G. Bérczi, B. Coron, C. Eur, and S. Li, *Chow polynomials and chain polynomials of matroids are not log-concave*, `arXiv:2610.17135v1` (2026; updated as `arXiv:2610.17135v2`, 2026-11-30). (Read in full from LaTeX source; cited for Theorem A / `thm:zeta-intro`, eq. (7), Proposition 2.4 / `prop:zeta-chow`, Lemma 2.5 / `lem:constant-terms-multichain`, Proposition 2.6 / `prop:zeta-amplification`, Lemma 3.7(a)–(b) / `lem:coalescence`, Lemma 3.9 / `lem:coalescence-flags`.)
2. G. Caiolo, L. Ferroni, and E. Hoster, *Dual Chow polynomials of matroids and posets*, `arXiv:2605.28474v1` (2026). (Read in full from LaTeX source; cited for §2–§3, Proposition 3.4 / `prop:augmented-chow-of-rev-kernel`, Theorem 4.9 / `thm:gamma exp`, Conjecture 7.3.)
3. T. Faustini and N. Nepal, *Deletion formulas for matroid invariants under convolution and inversion*, `arXiv:2611.37780v1` (2026). (Checked for overlap with direct-sum amplification and deletion formulas.)
4. Y. Liu, L. Wang, and Q. Xiao, *Real-rootedness of dual Chow polynomials of paving matroids*, `arXiv:2611.40956v1` (2026). (Read in full from LaTeX source; cited for Theorem 1.2 / `thm:main`, Proposition 2.4 / `prop:gamma-zeros`, Theorem 3.2 / `thm:correction`, Lemma 3.3 / `lem:augmented`, eqs. (3.7)–(3.8), Theorem 4.7 / `thm:gamma-interlacing`.)
5. K. Nyman and E. Swartz, *Inequalities for the $h$- and flag $h$-vectors of geometric lattices*, Discrete Comput. Geom. 32(4) (2004), 533–548, `arXiv:math/0405535v2`, DOI 10.1007/s00454-004-1137-z. (Read in full from LaTeX source; cited for Proposition 3.1 / `combinatorial h_S`, Lemma 4.2, Lemma 4.3 / `switching lemma`, Proposition 4.4.)
6. J.-C. Picard, *Maximal closure of a graph and applications to combinatorial problems*, Management Science 22(11) (1976), 1268–1272. (Cited for the classical converse direction of Theorem 2(2); not read from original PDF.)
7. R. P. Stanley, *Enumerative Combinatorics*, Vol. 1, 2nd ed., Cambridge Studies in Advanced Mathematics 49, Cambridge University Press (2012), §3.12–§3.13. (Classical reference for zeta-polynomial reciprocity $Z(P,-m) = \mu^m(\hat{0},\hat{1})$ and flag $h$-vectors; cited via [1] and [5].)
