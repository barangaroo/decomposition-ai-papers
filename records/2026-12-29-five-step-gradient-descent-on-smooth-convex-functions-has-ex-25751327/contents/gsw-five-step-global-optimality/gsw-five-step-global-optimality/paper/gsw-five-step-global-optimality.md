**Abstract.** Run five steps of gradient descent $x_{k+1}=x_k-h_k\nabla f(x_k)$ with a fixed schedule $h=(h_0,\dots,h_4)\in\mathbb{R}^5$ on a convex function $f$ on $\mathbb{R}^d$ whose gradient is $1$-Lipschitz, and let $\Phi_5^{(d)}(h)$ be the worst case of $(f(x_5)-\min f)/\|x_0-x_\star\|^2$. We prove that for every $d\ge6$ the minimum of $\Phi_5^{(d)}$ over all of $\mathbb{R}^5$, negative steps included, is $C=1/(16+8\sqrt2+4\sqrt{7+4\sqrt2})\approx0.0240706922$ and is attained only at $h^\star=(\sqrt2,\,2,\,\sqrt2,\,\sqrt{7+4\sqrt2},\,3/2)$. Das Gupta, Van Parys and Ryu computed this schedule and its value to about six decimals with a numerical branch-and-bound solver and reported them as globally optimal. Grimmer, Shu and Wang gave an exact construction of the schedule and proved its worst case; they conjectured that for each number of steps every minimax optimal schedule is of the kind they construct. We add an exact proof of optimality and uniqueness, so their conjecture holds for five steps. We also show that a schedule of four steps with a nonpositive step is not optimal. With an earlier theorem of the author for nonnegative schedules, this gives the conjecture for four steps without a sign condition. The proof is computer-assisted. One-dimensional test functions exclude most schedules, $27{,}952$ boxes in the remaining region carry seven-point Gram certificates, and $2{,}095$ cone certificates over a number field of degree four cover a ball around $h^\star$. The interpolation theorem of Taylor, Hendrickx and Glineur turns each certificate into a function. Two programs with different formulas check every certificate in exact arithmetic. Preprint, not peer reviewed.

# Introduction and prior work {#sec-intro}

Let $\mathcal F_1(\mathbb{R}^d)$ be the set of convex differentiable functions $f:\mathbb{R}^d\to\mathbb{R}$ with $\|\nabla f(x)-\nabla f(y)\|\le\|x-y\|$ that attain their minimum. For a schedule $h\in\mathbb{R}^N$, gradient descent computes $x_{k+1}=x_k-h_k\nabla f(x_k)$, $k=0,\dots,N-1$. Put
$$
\Phi_N^{(d)}(h)=\sup\Big\{\frac{f(x_N)-f(x_\star)}{\|x_0-x_\star\|^2}:\ f\in\mathcal F_1(\mathbb{R}^d),\ x_\star\in\arg\min f,\ x_0\ne x_\star\Big\}.
$$
Which $h$ makes this worst case smallest? Drori and Teboulle introduced the performance-estimation approach to such worst cases [DT14]. Taylor, Hendrickx and Glineur showed that finitely many points, gradients and values extend to a smooth convex function exactly when the pairwise inequalities (2.1) below hold [THG17, Theorem 4 with $\mu=0$, $L=1$]. For fixed $h$ and large $d$ the worst case is then a semidefinite program; the choice of $h$ is a nonconvex problem.

Das Gupta, Van Parys and Ryu computed worst-case optimal schedules numerically for $N\le25$ with a branch-and-bound solver [DVR24, Section 6.1]. For $N=5$ their Table 12 lists $(1.414214,\,2.0,\,1.414214,\,3.557647,\,1.5)$, which is $h^\star$ to the digits given, and their Table 11 the value $0.024071$; they report these steps as certified globally optimal by a branch-and-bound algorithm that customizes the numerical solver Gurobi. 

Grimmer, Shu and Wang [GSW25] defined composable schedules and operations (joins) that combine them. They call a schedule basic if the joins build it from the empty schedule, and they conjectured that for each $n$ every minimax optimal fixed-step schedule is basic and $f$-composable [GSW25, Conjecture 1]. Their problem (1) minimizes over all $h\in\mathbb{R}^n$, and the dimension is not fixed. For $n=5$ their table of constructions [GSW25, Section 3.2.2], which matches the numerical schedules of [DVR24], lists one, and it is $h^\star$. An earlier record of the author [Pul26a] proved that $h^\star$ is a strict local minimizer on an $\ell_\infty$ ball of radius $1/512$ and supplied the dual certificate used in Lemma 2. A second record [Pul26b] proved the conjecture for $n=4$ among nonnegative schedules. The present proof has the same structure as the proof for four steps in [Pul26b]. New are the treatment of long steps (Lemma 5) and of nonpositive steps (Lemma 6), and all certificates except the one of Lemma 2.

Table 1 lists results on optimal schedules for a fixed small number of steps. What Theorem 1 adds for $N=5$ is an exact proof, valid on all of $\mathbb{R}^5$, in place of a numerical computation, and uniqueness.

| Source | Steps | Statement | Status |
|-----------------|------|------------------------------|-----------------|
| Das Gupta–Van Parys–Ryu [DVR24] | $\le25$ | numerically optimal schedules, for $N=5$ equal to $h^\star$ to six decimals | numerical branch and bound |
| [Ano26, Proposition 4] | $2$ | the best schedule in $[0,2]^2$ | proof, not refereed |
| Grimmer–Shu–Wang [GSW25] | all $N$ | constructed schedules with proved worst case; conjecture that all minimax optimal schedules are of this kind | upper bound proved |
| Pullagurla [Pul26a] | $3,4,5$ | the constructed schedules are strict local minimizers | computer-assisted |
| Pullagurla [Pul26b] | $4$ | exactly two minimizers among $h\ge0$, $d\ge5$ | computer-assisted |
| This note, Theorem 1 | $5$ | exactly one minimizer $h^\star$ among all $h\in\mathbb{R}^5$, $d\ge6$ | computer-assisted |
| This note, Corollary 2 | $4$ | exactly the same two minimizers among all $h\in\mathbb{R}^4$, $d\ge5$ | computer-assisted, uses [Pul26b] |

Table: Results on optimal schedules for a fixed number of steps.

Jeong and Hong proved a lower bound for every $N$ that matches the silver schedule up to a constant factor [JH26, abstract]; it does not determine the best schedule for a given $N$. Grimmer, Shu and Wang showed recently that randomized schedules have a better order than any fixed schedule [GSW26, abstract]; here schedules are fixed. We found no earlier proof of Theorem 1 (arXiv, Zenodo, GitHub, OpenAlex through fallback indexes, a theorem-statement index and zbMATH Open; searched 29 December 2026, log in the archive). This is not a claim of priority.

```{=latex}
\par\medskip\noindent\begin{minipage}{\linewidth}\centering
\includegraphics[width=0.76\linewidth]{figure1.pdf}
\captionof{figure}{Exact slice of the subdivision of $[0,4096]^5$ (Lemma 10) through the plane $h_1=2$, $h_2=\sqrt2$, $h_4=3/2$, which contains $h^\star$. Each rectangle is the section of one box, coloured by the argument that excludes it. Every schedule outside the dashed ball has worst case at least $q>C$; the ball is covered by cones (Lemma 9). Drawn by a script from the certificate files.}
\end{minipage}\par\medskip
```

# Results {#sec-results}

$$
h^\star=\Big(\sqrt2,\ 2,\ \sqrt2,\ \sqrt{7+4\sqrt2},\ \tfrac32\Big),\qquad C=\frac1{2+4\sum_mh^\star_m}=\frac1{16+8\sqrt2+4\sqrt{7+4\sqrt2}}\approx0.024070692158 .
$$

**Theorem 1.** For every $d\ge6$ and every $h\in\mathbb{R}^5$, $\Phi_5^{(d)}(h)\ge C$, with equality only for $h=h^\star$. Moreover $\Phi_5^{(d)}(h^\star)=C$ for every $d\ge1$.

**Corollary 1.** The conjecture of Grimmer, Shu and Wang [GSW25, Conjecture 1] holds for $n=5$, and the minimax optimal schedule is unique.

**Corollary 2.** Let $d\ge5$. The minimizers of $\Phi_4^{(d)}$ over $\mathbb{R}^4$ are exactly the two schedules $h_A,h_B$ that [Pul26b, Theorem 1] shows to be the minimizers over nonnegative schedules. So the conjecture also holds for $n=4$.

Corollary 2 uses the theorem of [Pul26b], a computer-assisted preprint of the same author that has not been peer reviewed.

# Proofs {#sec-proofs}

## Certificates

Index a run of five steps by $z_0=x_\star$, $z_{k+1}=x_k$ ($k=0,\dots,5$), $g_i=\nabla f(z_i)$, $f_i=f(z_i)-f(x_\star)$, so $g_0=0$. Put $b_0=x_0-x_\star$ and $b_i=g_i$ for $1\le i\le6$. With $x_\star$ as origin,
$$
z_0=0,\qquad z_{k+1}=b_0-\sum_{m<k}h_mb_{m+1}. \tag{2.0}
$$
Let $P=(\langle b_a,b_c\rangle)$ be the $7\times7$ Gram matrix. For $i\ne j$ the inequality
$$
s_{ij}:=f_i-f_j-\langle g_j,z_i-z_j\rangle-\tfrac12\|g_i-g_j\|^2\ge0 \tag{2.1}
$$
reads $f_i-f_j-\langle M_{ij}(h),P\rangle\ge0$ with a symmetric matrix $M_{ij}(h)$ that is affine in $h$. By [THG17, Theorem 4], triples $(z_i,g_i,f_i)$ come from a convex differentiable function on $\mathbb{R}^d$ with $1$-Lipschitz gradient if and only if (2.1) holds for all $i\ne j$.

A *certificate at $h$* is a pair $(P,f)$ with $P$ a positive semidefinite $7\times7$ matrix of rank at most $6$, $P_{00}=1$, $f\in\mathbb{R}^7$, $f_0=0$, and (2.1) for all $42$ ordered pairs.

**Lemma 1.** (a) If $(P,f)$ is a certificate at $h$, then $\Phi_5^{(d)}(h)\ge f_6$ for $d\ge6$. (b) Let $\phi\in\mathcal F_1(\mathbb{R})$ have minimizer $0$, and let $x_5$ be the last iterate of gradient descent on $\phi$ from $x_0=1$. Then $\Phi_5^{(d)}(h)\ge\phi(x_5)-\phi(0)$ for $d\ge1$.

*Proof.* (a) As $\operatorname{rank}P\le6$, there are $b_0,\dots,b_6\in\mathbb{R}^6\subset\mathbb{R}^d$ with Gram matrix $P$. Define $z_i$ by (2.0), $g_0=0$ and $g_i=b_i$. The interpolation theorem gives $f$ with these data. Since $\nabla f(z_0)=0$ and $f$ is convex, $z_0$ is a minimizer. By (2.0), $z_{k+2}=z_{k+1}-h_kg_{k+1}$, so gradient descent from $z_1$ visits $z_2,\dots,z_6$. The ratio is $f_6/\|b_0\|^2=f_6$. (b) Take $f(x)=\phi(\langle e_1,x\rangle)$, $x_\star=0$, $x_0=e_1$. $\square$

## The value at $h^\star$

**Lemma 2.** $\Phi_5^{(d)}(h^\star)\le C$ for every $d\ge1$.

*Proof.* There are $\lambda_p>0$ on $16$ ordered pairs $(i_p,j_p)$ and $w\in\mathbb{R}^7$ with
$$
\sum_{p:\,i_p=v}\lambda_p-\sum_{p:\,j_p=v}\lambda_p=\begin{cases}1&v=0\\-1&v=6\\0&\text{otherwise,}\end{cases}\qquad
C\,e_0e_0^\top+\sum_p\lambda_pM_{i_pj_p}(h^\star)=\tfrac12ww^\top .
$$
All entries lie in $K=\mathbb{Q}(\theta)$, where $\theta\in(0.61039577,\,0.61039578)$ and $\theta^4-46\theta^2+17=0$. The data are the entry for five steps in the certificate file of [Pul26a]; both programs check the identities by polynomial reduction. Since (2.1) holds for every $f\in\mathcal F_1(\mathbb{R}^d)$,
$$
0\le\sum_p\lambda_ps_{i_pj_p}=-f_6+C\|b_0\|^2-\tfrac12\Big\|\sum_aw_ab_a\Big\|^2 .\qquad\square
$$

In $K$ one has $\sqrt2=(23-\theta^2)/16$, $h^\star_3=(47\theta-\theta^3)/8$ and $C=(-1-\theta+7\theta^2-\theta^3)/32$. The C++ program and the stress file check $h_3^{\star2}=7+4\sqrt2$, the signs, and $C(2+4\sum_mh^\star_m)=1$.

**Lemma 3.** If $h\ge0$, then $\Phi_5^{(d)}(h)\ge1/\big(2(1+2\sum_mh_m)\big)$ for every $d\ge1$. In particular $\Phi_5^{(d)}(h^\star)\ge C$.

*Proof.* Let $s=\sum_mh_m$, $\delta=1/(1+2s)$, and let $\phi(x)=x^2/2$ for $|x|\le\delta$, $\phi(x)=\delta|x|-\delta^2/2$ otherwise. While $x_k\ge\delta$, $x_{k+1}=x_k-h_k\delta$. As $h\ge0$ and $1-\delta s=\delta(1+s)\ge\delta$, all iterates lie in $[\delta,1]$. So $\phi(x_5)=\delta(1-\delta s)-\delta^2/2=\delta/2$. Use Lemma 1(b). $\square$

## One-dimensional exclusions

Fix $q=2407109/10^8$. Then $q>C$ (checked exactly; $q-C\approx3.98\cdot10^{-7}$).

**Lemma 4.** Let $B=\prod_m[l_m,u_m]\subset\mathbb{R}^5$. Each of the following implies $\Phi_5^{(d)}(h)\ge q$ for all $h\in B$ and $d\ge1$.

(a) Quadratic: $0<\mu\le1$, no $[l_m,u_m]$ contains $1/\mu$, and $\frac\mu2\prod_m\min(|1-\mu l_m|,|1-\mu u_m|)^2\ge q$.

(b) Two thresholds: $a,b>0$, $g(x)=\min(\max(x,-b),a)$, $\phi(x)=\int_0^xg$. Let $I_0=[1,1]$, and let $I_{k+1}$ be the smallest interval containing $x-tg(x)$ for $t\in\{l_k,u_k\}$ and $x$ an endpoint of $I_k$ or one of the points $-b,a$ that lies in $I_k$. The condition is $\min_{I_5}\phi\ge q$.

(c) Huber: $l\ge0$ and $1/\big(2(1+2\sum_mu_m)\big)\ge q$.

(d) Overshoot at $m$: $l\ge0$, $l_m>1$ and
$$
\frac{(l_m-1)^2}{2\,(1+\sum_{k<m}u_k)^2\,(1+2\sum_{k>m}u_k)}\ge q .
$$

*Proof.* The test functions are convex with minimizer $0$ and $1$-Lipschitz derivative, because their derivatives are nondecreasing, $1$-Lipschitz and vanish at $0$. (a) For $\phi=\mu x^2/2$, $\phi(x_5)=\frac\mu2\prod_m(1-\mu h_m)^2$. The affine function $1-\mu h_m$ has no zero on $[l_m,u_m]$, so its absolute value is at least the smaller endpoint value. (b) $x-tg(x)$ is affine in $t$ for fixed $x$, and for fixed $t$ it is affine in $x$ between consecutive points of $\{-b,a\}$. So its extrema over $I_k\times[l_k,u_k]$ are among the listed values, whatever the sign of $t$, and $x_k\in I_k$ by induction. (c) Lemma 3. (d) Let $s=\sum_{k<m}h_k$, $r=\sum_{k>m}h_k$, $a=1/(1+s)$, $b=a(h_m-1)/(1+2r)$, and $g,\phi$ as in (b). For $k\le m$, $x_k=1-a\sum_{j<k}h_j\ge1-as=a$. So the first $m+1$ gradients equal $a$, $x_m=a$ and $x_{m+1}=-a(h_m-1)=-b(1+2r)$. From here each step adds $bh_k$ as long as $x_k\le-b$. Since $-b(1+2r)+br=-b(1+r)\le-b$, this holds to the end, $x_5=-b(1+r)$, and
$$
\phi(x_5)=b^2(1+r)-\tfrac12b^2=\tfrac12b^2(1+2r)=\frac{(h_m-1)^2}{2(1+s)^2(1+2r)} .
$$
This increases in $h_m>1$ and decreases in $s$ and $r$. $\square$

**Lemma 5 (long steps).** If $|h_m|\ge4096$ for some $m$, then $\Phi_5^{(d)}(h)>0.059>q$ for every $d\ge1$.

*Proof.* Let $r_k=(5/3)^k$ and $\mu_k=1/r_k\le1$ for $k=0,\dots,5$. The open intervals $(\frac34r_k,\frac54r_k)$ are disjoint, because $\frac54r_k=\frac34r_{k+1}$. There are six intervals and five steps, so some interval contains no $h_m$. For that $k$, $|1-\mu_kh_m|\ge\frac14$ for every $m$, and $|1-\mu_kh_m|\ge4096/r_k-1$ for the long step. So $\phi=\mu_kx^2/2$ has $\phi(x_5)\ge\frac1{2r_k}(4096/r_k-1)^24^{-8}$. This is smallest for $k=5$, where $r_5=3125/243$ and the value exceeds $0.059$. $\square$

**Lemma 6 (nonpositive steps).** If $h_m\le0$ for some $m$, then $\Phi_5^{(d)}(h)\ge q$ for every $d\ge1$.

*Proof.* By Lemma 5 assume $|h_m|<4096$ for all $m$. The part of $[-4096,4096]^5$ with some $h_m\le0$ is the union of the $31$ closed cubes that the coordinate hyperplanes cut out, other than $[0,4096]^5$. Recursive splitting covers them by boxes that satisfy Lemma 4(a) or 4(b). The two programs find different covers, with $30{,}739+21{,}384=52{,}123$ and $28{,}994+21{,}025=50{,}019$ boxes (quadratic plus two-threshold), and check every inequality exactly. $\square$

## Gram boxes

**Lemma 7.** Let $B$ be a box with centre $c$, $P$ a positive semidefinite $7\times7$ matrix of rank at most $6$ with $P_{00}=1$, $f^0\in\mathbb{R}^7$ with $f^0_0=0$, $G\in\mathbb{R}^{7\times5}$ with zero first row, and $f(h)=f^0+G(h-c)$. If (2.1) holds for $(P,f(h))$ and $f_6(h)\ge q$ at the $32$ corners $h$ of $B$, then $\Phi_5^{(d)}(h)\ge q$ for all $h\in B$ and $d\ge6$.

*Proof.* For fixed $P$, $s_{ij}$ and $f_6$ are affine in $h$, so on $B$ they are at least their smallest corner value. So $(P,f(h))$ is a certificate at every $h\in B$; use Lemma 1(a). $\square$

The stored data give $P=UQU^\top$ with $Q$ rational positive definite of size $6$, $Q_{00}=1$, and $U$ the $7\times6$ matrix whose rows are those of the identity and one more row, which is not row $0$. The Python program checks the equivalent centre form $s_{ij}(c)-\sum_mw_m|G_{im}-G_{jm}-\langle\partial_mM_{ij},P\rangle|\ge0$ with the half-widths $w$. The C++ program evaluates (2.0) and (2.1) at all $32$ corners.

## The ball around $h^\star$

Let $\rho=5/64$. Each $h$ with $0<\|h-h^\star\|_\infty\le\rho$ is $h^\star+\tau\rho v$ with $\tau=\|h-h^\star\|_\infty/\rho\in(0,1]$ and $v$ in one of the ten faces $\{v_r=\pm1\}$ of $[-1,1]^5$. Let $w$ be the vector of Lemma 2, which has $w_6=-1$, and let $U_w$ be the $7\times6$ matrix with rows $e_0,\dots,e_5$ and $(w_0,\dots,w_5)$.

**Lemma 8.** Let $u$ be a point of the face $\{v_r=\pm1\}$, $\alpha>0$ and $E=\{\eta:\eta_r=0,\ \|\eta\|_\infty\le\alpha\}$. Let $Q_0,Q_1$ be positive definite $6\times6$ matrices with $(0,0)$ entry $1$, let $f^0,f^1,\varphi\in\mathbb{R}^7$ have zero $0$-th entry, $f^0_6=C$, and let $G\in\mathbb{R}^{7\times5}$ have zero $0$-th row and zero column $r$. For $\tau\in[0,1]$ and $\eta\in E$ put $h=h^\star+\tau\rho(u+\eta)$, $P(\tau)=U_w((1-\tau)Q_0+\tau Q_1)U_w^\top$ and
$$
f(\tau,\eta)=(1-\tau)f^0+\tau(f^1+G\eta)+\tau(1-\tau)\varphi .
$$
Let $p_{ij}(\tau,\eta)$ be the left side of (2.1) for these data and $e(\tau,\eta)=f_6(\tau,\eta)-C$. Suppose that for all $i\ne j$ and every vertex $\eta$ of $E$
$$
p_{ij}(0,\eta)\ge0,\quad p_{ij}(1,\eta)\ge0,\quad 4p_{ij}(\tfrac12,\eta)-p_{ij}(0,\eta)-p_{ij}(1,\eta)\ge0,
$$
and $e(1,\eta)>0$, $4e(\frac12,\eta)-e(1,\eta)>0$. Then $\Phi_5^{(d)}(h)>C$ for all $h=h^\star+\tau\rho(u+\eta)$ with $\tau\in(0,1]$, $\eta\in E$, and all $d\ge6$.

*Proof.* $P(\tau)$ is affine in $\tau$, $M_{ij}(h)$ is affine in $\tau$ with derivative $\rho\sum_m(u_m+\eta_m)\partial_mM_{ij}$, and $f$ is quadratic in $\tau$. So $p_{ij}$ is a polynomial of degree at most $2$ in $\tau$, and for fixed $\tau$ it is affine in $\eta$. Hence $p_{ij}=B_0(1-\tau)^2+B_1\tau(1-\tau)+B_2\tau^2$ with $B_0=p_{ij}(0,\cdot)$, $B_2=p_{ij}(1,\cdot)$ and $B_1=4p_{ij}(\frac12,\cdot)-p_{ij}(0,\cdot)-p_{ij}(1,\cdot)$, all affine in $\eta$. They are nonnegative at the vertices of $E$, so on $E$, and $p_{ij}\ge0$. Next, $e=\tau L(\tau,\eta)$ with $L=f^1_6+(G\eta)_6-C+(1-\tau)\varphi_6$, which is affine in $\tau$. As $L(1,\cdot)=e(1,\cdot)$ and $L(\frac12,\cdot)=2e(\frac12,\cdot)$, $L(0,\cdot)=4e(\frac12,\cdot)-e(1,\cdot)$. So $L>0$ at $\tau\in\{0,1\}$ and the vertices of $E$, hence on $[0,1]\times E$, and $e>0$ for $\tau>0$. $P(\tau)$ is positive semidefinite of rank at most $6$ with $(0,0)$ entry $1$, because row $0$ of $U_w$ is $e_0$. So $(P,f)$ is a certificate at $h$ with $f_6>C$; use Lemma 1(a). $\square$

At $h^\star$ itself, Lemma 2 forces equality in (2.1) on its $16$ pairs. So $Q_0$ and $f^0$ are taken in $K$: they are the solution of the linear equations $s_{ij}=0$ on these pairs with rational values prescribed for $10$ entries of $Q_0$. The other data are rational. The Python program checks $B_0,B_1,B_2$ through formulas for $\partial_mM_{ij}$; the C++ program evaluates (2.0) and (2.1) at $\tau=0,\frac12,1$ and the $16$ vertices of $E$. Signs in $K$ are decided by rational enclosures of $\theta$.

**Lemma 9.** Each of the ten faces is a union of cubes $u+E$, $\alpha\in\{\frac12,\frac14,\frac18,\frac1{16}\}$, that satisfy Lemma 8. There are $2{,}095$ cubes, with $106$, $211$, $526$, $46$, $61$, $91$, $781$, $136$, $121$, $16$ on the faces $v_0=-1$, $v_0=1$, $v_1=-1$, …, $v_4=1$. So $\Phi_5^{(d)}(h)>C$ for $0<\|h-h^\star\|_\infty\le\rho$ and $d\ge6$.

*Proof.* Exact check by both programs. The Python program finds the partition by recursive halving. The C++ program checks that the interiors are disjoint and that the volumes add up to the volume of the face; the complement of the cubes is open in the face and has measure $0$, so it is empty. $\square$

## The cube $[0,4096]^5$

**Lemma 10.** Every $h\in[0,4096]^5$ lies in a box satisfying Lemma 4, or in a stored box satisfying Lemma 7, or in a stored box contained in $\{\|h-h^\star\|_\infty\le\rho\}$.

*Proof.* Exact computation. Starting from the cube, a box that is neither excluded by Lemma 4 nor stored is halved along its first longest side. The recursion ends, and the volumes of the final boxes add up exactly to $4096^5$. Table 2 gives the counts; the programs use different lists of test functions. All $27{,}952$ stored Gram boxes satisfy Lemma 7 and all $108$ stored ball boxes lie in the ball, whether used or not. $\square$

```{=latex}
\Needspace{13\baselineskip}
```

| Argument | Python | C++ |
|---|---:|---:|
| Huber, Lemma 4(c) | $5{,}135$ | $6{,}877$ |
| overshoot, Lemma 4(d) | $93{,}271$ | $93{,}328$ |
| quadratic, Lemma 4(a) | $62{,}833$ | $64{,}130$ |
| two thresholds, Lemma 4(b) | $11{,}824$ | $12{,}665$ |
| Gram box, Lemma 7 | $22{,}197$ | $17{,}503$ |
| box inside the ball | $90$ | $84$ |

Table: Number of boxes in the two covers of $[0,4096]^5$ (Lemma 10), by the argument used.

## Proof of Theorem 1

$\Phi_5^{(d)}(h^\star)=C$ for every $d\ge1$ by Lemmas 2 and 3. Let $d\ge6$ and $h\ne h^\star$. Table 3 lists the cases; they cover $\mathbb{R}^5$. In the last case $h$ is not in a stored box inside the ball, so by Lemma 10 it lies in a box of Lemma 4 or Lemma 7. $\square$

| Case | Used | Conclusion |
|---|---|---|
| some $h_m\le0$ | Lemma 6 (with 4, 5) | $\Phi\ge q>C$ |
| all $h_m>0$, some $h_m\ge4096$ | Lemma 5 | $\Phi>0.059>C$ |
| $h\in[0,4096]^5$, $0<\lVert h-h^\star\rVert_\infty\le\rho$ | Lemma 9 (with 8) | $\Phi>C$ |
| $h\in[0,4096]^5$, $\lVert h-h^\star\rVert_\infty>\rho$ | Lemma 10 (with 4, 7) | $\Phi\ge q>C$ |

Table: The case analysis for Theorem 1.

## Proof of Corollary 1

Up to a constant factor, the worst case in problem (1) of [GSW25] is $\sup_d\Phi_5^{(d)}(h)$. By Theorem 1 it equals $C$ at $h^\star$ and exceeds $C$ elsewhere, so $h^\star$ is the only minimizer. It is basic and $f$-composable by the following construction. For schedules $a$ and $b$ of rates $\alpha$ and $\beta$, the joins of [GSW25, Definitions 4 and 6] insert one step $\mu$ between $a$ and $b$:
$$
a\triangleright b:\ \mu=1+\frac{\sqrt{\alpha^2+8\alpha\beta}-\alpha}{4\alpha\beta},\ \text{rate }\frac{2\alpha\beta}{\alpha+4\beta+\sqrt{\alpha^2+8\alpha\beta}},
$$
$$
a\bowtie b:\ \mu=1+\frac{\sqrt{\alpha^2+6\alpha\beta+\beta^2}-\alpha-\beta}{2\alpha\beta},\ \text{rate }\frac{2\alpha\beta}{\alpha+\beta+\sqrt{\alpha^2+6\alpha\beta+\beta^2}} .
$$
The empty schedule $\varnothing$ has rate $1$. So $\varnothing\bowtie\varnothing=(\sqrt2)$ has rate $\sqrt2-1$; $(\sqrt2)\bowtie(\sqrt2)=(\sqrt2,2,\sqrt2)$ has rate $(\sqrt2-1)^2=3-2\sqrt2$; and $\varnothing\triangleright\varnothing=(3/2)$ has rate $1/4$. For $\alpha=3-2\sqrt2$, $\beta=1/4$ the step of the $f$-join is
$$
\mu=1+\frac{\sqrt{\alpha^2+2\alpha}-\alpha}{\alpha}=\sqrt{1+\tfrac2\alpha}=\sqrt{1+2(3+2\sqrt2)}=\sqrt{7+4\sqrt2} .
$$
So $h^\star=((\varnothing\bowtie\varnothing)\bowtie(\varnothing\bowtie\varnothing))\triangleright(\varnothing\triangleright\varnothing)$, the construction listed for $n=5$ in [GSW25], and it is $f$-composable by [GSW25, Theorems 1 and 3]. $\square$

## Proof of Corollary 2

Lemma 4(a), (b) and their proofs hold for any number of steps. For four steps let $q_4=155851/5000000$. It exceeds the minimum $C_4\approx0.0311697790$ of [Pul26b, Theorem 1] over nonnegative schedules (checked exactly by the stress file). The argument of Lemma 5 with $r_k$, $k=0,\dots,4$, gives $\Phi_4^{(d)}(h)>q_4$ if some $|h_m|\ge4096$. Both programs cover the $15$ cubes of $[-4096,4096]^4$ other than $[0,4096]^4$ by boxes of Lemma 4(a), (b) with $q_4$ in place of $q$ ($3{,}030$ and $2{,}881$ boxes). So a schedule with a nonpositive step has $\Phi_4^{(d)}\ge q_4>C_4$. For the other schedules use [Pul26b, Theorem 1], and [Pul26b, Corollary 1] for the statement that $h_A,h_B$ are basic and $f$-composable. $\square$

# Verification {#sec-verif}

Run from `verify/` in a fresh unzip of the archive (times on an Apple M5 Max; logs in `logs/`):

- `python3 verify_py.py`: Python with exact integers, rationals and elements of $K$, 39 s with four worker processes. Last line `PYTHON VERIFIER: ALL CHECKS PASSED`.
- `bash verify_cpp.sh`: C++20 with the GMP library, 46 s. Last line `C++ VERIFIER: ALL CHECKS PASSED`.
- `python3 stress.py` (after the C++ program is built): 68 s. Last line `stress: all checks passed`.

Each verifier checks the dual certificate of Lemma 2, all stored boxes and cones, the numbers of Lemma 5, and the covers of Lemmas 6, 9, 10 and Corollary 2. Each requires all ten faces, and a missing box file makes both fail. Floating-point numbers only suggest which test to try and where to cut; a box counts only when an exact inequality holds. The certificates were proposed by a floating-point semidefinite solver and rounded; neither verifier uses the solver. The verifiers use different formulas, test functions and partition checks. They share the certificate files, the halving rule of Lemma 10 and their author, so they are not independent in every respect.

The stress file recomputes the claims at points. It runs gradient descent exactly on the test functions of Lemma 4 at $3{,}000$ random schedules, half of them drawn with negative steps allowed. It evaluates (2.1) from its definition at $900$ points of $300$ Gram boxes and, in exact arithmetic over $K$, at $120$ points of $40$ cones with $\tau$ down to $10^{-6}$. It checks the closed forms and joins above. It also corrupts certificates: the Python program rejects all $57$ corrupted inputs and the C++ program all $25$, and with $40$ stored boxes removed both cover checks reject. All Python programs refuse to run under `python -O`.

# Scope and limits {#sec-scope}

- Optimality is proved for $d\ge6$, because the certificates have rank at most $6$. For $d\le5$ only the value $\Phi_5^{(d)}(h^\star)=C$ is proved; whether $h^\star$ is optimal there is not decided. For four steps and $d=1$ the optimal value is smaller than in high dimension [Pul26b, Theorem 2].
- Schedules are fixed in advance. Adaptive and randomized steps, other performance measures and other numbers of steps are not treated.
- The interpolation theorem [THG17, Theorem 4] is cited. Corollary 1 uses Theorems 1 and 3 of [GSW25]. Corollary 2 uses [Pul26b].
- Nothing here is formalized in a proof assistant. The proofs and programs were reviewed by AI referees only; there has been no human peer review.
- Sources read: in [GSW25] (arXiv:2410.16249v2) problem (1), Conjecture 1, Definitions 1, 4 and 6, Theorems 1 and 3 and the table of constructions; in [THG17] (arXiv:1502.05666v6) Theorem 4; in [DVR24] (arXiv:2203.07305v5) Section 6.1 with Tables 11 and 12; in [Ano26] the introduction and Proposition 4; [Pul26a] and [Pul26b]. For [DT14], [JH26] and [GSW26] we used the abstracts.
- Provenance: `obsf_exact_gram_certificates.json` comes from the archive of [Pul26a] (same author), and `number_field.py` is an extract of the program `verify_obsf_py.py` in that archive. The other certificates and programs were written for this result.

# AI disclosure

Text and code were produced with substantial help from AI systems; the author directed the work.

# References

- [Ano26] Anonymous, Short gradient-descent schedules: the exact worst case of two steps, the order of the steps, and the dimension of worst cases, version 0.1.0-candidate, Zenodo (20 December 2026), doi:10.5281/zenodo.25459838. Not refereed.
- [DT14] Y. Drori and M. Teboulle, Performance of first-order methods for smooth convex minimization: a novel approach, Mathematical Programming 145, 451–482 (2014), doi:10.1007/s10107-013-0653-0.
- [DVR24] S. Das Gupta, B. P. G. Van Parys and E. K. Ryu, Branch-and-bound performance estimation programming: a unified methodology for constructing optimal optimization methods, Mathematical Programming 204, 567–639 (2024), doi:10.1007/s10107-023-01973-1; arXiv:2203.07305v5. Section and table numbers refer to the arXiv version.
- [GSW25] B. Grimmer, K. Shu and A. L. Wang, Composing optimized stepsize schedules for gradient descent, arXiv:2410.16249v2 (15 September 2025). Theorem, conjecture and section numbers refer to this version.
- [GSW26] B. Grimmer, K. Shu and A. L. Wang, On randomization in smooth convex optimization and beating the silver exponent, arXiv:2612.42935v1 (26 December 2026). Not refereed.
- [JH26] Y. Jeong and Y. Hong, Silver rate is sharp for gradient descent, arXiv:2611.30100v2 (2026). Not refereed.
- [Pul26a] A. R. Pullagurla, Strict local optimality of the Grimmer–Shu–Wang stepsize schedules for gradient descent with N = 3, 4, 5 steps: a computer-assisted proof, Zenodo preprint (2026), doi:10.5281/zenodo.24586801. Not refereed.
- [Pul26b] A. R. Pullagurla, Four-step gradient descent on smooth convex functions: the two Grimmer–Shu–Wang schedules are the only worst-case optimal nonnegative step sizes (computer-assisted), Zenodo preprint (24 December 2026), doi:10.5281/zenodo.25593072. Not refereed.
- [THG17] A. B. Taylor, J. M. Hendrickx and F. Glineur, Smooth strongly convex interpolation and exact worst-case performance of first-order methods, Mathematical Programming 161, 307–345 (2017), doi:10.1007/s10107-016-1009-3; arXiv:1502.05666v6. Theorem numbers refer to the arXiv version.
