**Abstract.** Run $N$ steps of gradient descent $x_{k+1}=x_k-h_k\nabla f(x_k)$ with step sizes $h=(h_0,\dots,h_{N-1})\in\mathbb{R}^N$ fixed in advance, on a convex function $f$ on $\mathbb{R}^d$ whose gradient is $1$-Lipschitz. Let $\Psi_N^{(d)}(h)$ be the worst case of $\|\nabla f(x_N)\|^2/\big(2(f(x_0)-\min f)\big)$. For $1\le N\le5$ and $d\ge N+1$ we determine all $h\in\mathbb{R}^N$, negative steps included, for which this worst case is smallest. There is exactly one for $N=1,2,3,5$, and there are exactly two for $N=4$. For $N=5$ it is $(\tfrac32,\sqrt{7+4\sqrt2},\sqrt2,2,\sqrt2)$, with worst case $1/(8+4\sqrt2+2\sqrt{7+4\sqrt2})\approx0.0481413843$. These schedules and their worst-case values are due to Grimmer, Shu and Wang and to Zhang and Jiang. Grimmer, Shu and Wang conjectured that for every $N$ each optimal schedule is of the kind they construct; our theorem proves this for $N\le5$ and $d\ge N+1$. For $N\le2$ and nonnegative steps the result was known. The proof is computer-assisted. We first eliminate the minimizer of $f$, which leaves Gram matrices of the $N+1$ gradients. One-dimensional test functions exclude most schedules, boxes with stored Gram matrices ($29{,}246$ of them for $N=5$) exclude the rest outside small balls around the optimal schedules, and cone certificates over number fields cover the balls. Two programs, in Python and C++, check every certificate in exact arithmetic. Preprint, not peer reviewed.

# Introduction and prior work {#sec-intro}

Let $\mathcal F(\mathbb{R}^d)$ be the set of convex differentiable functions $f:\mathbb{R}^d\to\mathbb{R}$ with $\|\nabla f(x)-\nabla f(y)\|\le\|x-y\|$ that attain their minimum. For $h\in\mathbb{R}^N$ gradient descent computes $x_{k+1}=x_k-h_k\nabla f(x_k)$, $k=0,\dots,N-1$. Put
$$
\Psi_N^{(d)}(h)=\sup\Big\{\frac{\|\nabla f(x_N)\|^2}{2\,(f(x_0)-\min f)}:\ f\in\mathcal F(\mathbb{R}^d),\ x_0\in\mathbb{R}^d,\ f(x_0)>\min f\Big\}.
$$
A small value means that $N$ steps are certain to reach a point with a small gradient, given how far $f(x_0)$ is above the minimum. Which $h$ makes $\Psi_N^{(d)}(h)$ smallest? Drori and Teboulle introduced the performance-estimation approach to such worst cases [DT14]. Taylor, Hendrickx and Glineur showed that finitely many points, gradients and values extend to a smooth convex function exactly when certain pairwise inequalities hold [THG17, Theorem 4]. For fixed $h$ and large $d$ the worst case is then the value of a semidefinite program; the choice of $h$ is a nonconvex problem.

For $N=2^k-1$ Grimmer, Shu and Wang constructed schedules for the final gradient and proved their worst-case values [GSW24, Theorem 1 and Remark 2]; for $N=1$ and $N=3$ these are $h^\star_1$ and $h^\star_3$ below. Zhang and Jiang [ZJ26, Propositions 5.5 and 5.6] and Grimmer, Shu and Wang [GSW25] did this for every $N$ by joining shorter schedules. Up to six decimals, the reversals of the entries for four and five steps in [ZJ26, Table 1] are the schedules $h^\star_{4B}$ and $h^\star_5$ below. Grimmer, Shu and Wang call a schedule basic if their joins build it from the empty schedule. They conjectured that for each $N$ every minimax optimal schedule for the final gradient is basic and $g$-composable [GSW25, Conjecture 2]. For $N\le2$ and nonnegative steps, Agrawal proved that the constructed schedule is the only optimal one, in a more general setting with strong convexity [Agr26, Theorem 4(i)].

The same question for the objective gap $f(x_N)-\min f$, given $\|x_0-x_\star\|$, was answered in dimension at least $N+1$ for $N=4$ among nonnegative steps in [Pul26a], and for $N=5$ among all real steps in [Pul26b]. The optimal schedules there are the reversals of the ones here. Reversing the order of the steps often exchanges the two worst cases, and Shu and Wang give explanations of this [SW26, abstract]. We know of no theorem that gives it for every schedule, so we do not derive optimality from [Pul26a; Pul26b]. The present proof follows the same plan as [Pul26b]: test functions, boxes, cones. New are the elimination of the minimizer (Lemma 1), the treatment of $N=2,\dots,5$ by the same programs, and all certificates.

Table 1 lists results on fixed steps for the final gradient, given $f(x_0)-\min f$.

| Source | Steps | Statement | Status |
|---------------------|------|----------------------------------------|---------------|
| Grimmer–Shu–Wang [GSW24, Theorem 1] | $2^k-1$ | constructed schedules with proved worst case, among them $h^\star_1$ and $h^\star_3$ | worst case proved |
| Zhang–Jiang [ZJ26], Grimmer–Shu–Wang [GSW25] | all $N$ | constructed schedules with proved worst case; [GSW25] conjectures that all optimal schedules are of this kind | worst case proved |
| Agrawal [Agr26, Theorem 4(i)] | $N\le2$ | the constructed schedule is the only optimal one among $h\ge0$, also with strong convexity | proof, not refereed |
| Grimmer–Jo–Park [GJP26, Theorem 1.2] | all $N$ | OGM-G is the unique optimal method among all fixed-step first-order methods, $d\ge N+2$; these may combine all earlier gradients | proof, not refereed |
| This note, Theorem 1 | $N\le5$ | all optimal schedules of gradient descent among all $h\in\mathbb{R}^N$, $d\ge N+1$ | computer-assisted |

Table: Results on fixed step sizes for a small final gradient.

We found no earlier proof of Theorem 1 for $N=3,4,5$ (arXiv, Zenodo, GitHub, OpenAlex through fallback indexes, a theorem-statement index and zbMATH Open; searched 29 December 2026, log in the archive). This is not a claim of priority.

```{=latex}
\par\medskip\noindent\begin{minipage}{\linewidth}\centering
\includegraphics[width=\linewidth]{figure1.pdf}
\captionof{figure}{Exact slices of the subdivisions of Lemma 10. Left: three steps, plane $h_0=3/2$. Right: four steps, plane $h_0=3/2$, $h_1=c$, which contains both optimal schedules. Stars: optimal schedules; dashed: the balls of radius $5/64$ covered by cones (Lemma 9). Each rectangle is the section of one box, coloured by the argument that excludes it. Every schedule outside the balls has worst case at least $q_N>D_N$.}
\end{minipage}\par\medskip
```

# Results {#sec-results}

Let $b=1+y$, where $y>0$ and $\alpha y^2+(\alpha+1)y=1$ with $\alpha=\sqrt2-1$; let $c=1+y$, where $y>0$ and $\frac12\alpha y^2+\alpha y=1$ with $\alpha=1/(1+\sqrt2+b)$. So $b\approx1.601232$ and $c\approx3.005144$. Put
$$
\begin{aligned}
h^\star_1&=\big(\tfrac32\big),& h^\star_2&=\big(\tfrac14\big(3+\sqrt{9+8\sqrt2}\big),\sqrt2\big),& h^\star_3&=\big(\tfrac32,1+\sqrt2,\sqrt2\big),\\
h^\star_{4A}&=\big(\tfrac32,c,\sqrt2,b\big),& h^\star_{4B}&=\big(\tfrac32,c,b,\sqrt2\big),& h^\star_5&=\big(\tfrac32,\sqrt{7+4\sqrt2},\sqrt2,2,\sqrt2\big),
\end{aligned}
$$
and $D_N=1/(1+2\sum_mh_m)$ for the listed schedule or schedules $h$ of length $N$; the two for $N=4$ have the same sum.

| $N$ | 1 | 2 | 3 | 4 | 5 |
|----|--------|----------------|----------------|----------------|----------------|
| $D_N$ | $1/4$ | $0.1318919529$ | $0.0857864376$ | $0.0623395579$ | $0.0481413843$ |

Table: The optimal worst cases, rounded to ten decimals.

**Theorem 1.** Let $1\le N\le5$ and $d\ge N+1$. For every $h\in\mathbb{R}^N$, $\Psi_N^{(d)}(h)\ge D_N$, with equality exactly at the listed schedules of length $N$. Moreover $\Psi_N^{(d)}(h)=D_N$ at these schedules for every $d\ge1$.

**Corollary 1.** Let $1\le n\le5$. If the dimension $d$ is at least $n+1$, or if the worst case is taken over all dimensions, then Conjecture 2 of Grimmer, Shu and Wang [GSW25] holds for $n$ steps: every minimax optimal schedule is basic and $g$-composable. It is unique for $n=1,2,3,5$, and there are exactly two for $n=4$.

Table 3 shows how the proof is put together. From Lemma 4 on, $2\le N\le5$.

| Region of $h\in\mathbb{R}^N$ | Conclusion | Proved in |
|------------------------------|----------------------|----------------------------|
| $h$ a listed schedule | $\Psi_N^{(d)}(h)=D_N$ | Lemma 2 (upper bound), Lemma 3 |
| some $\lvert h_m\rvert\ge4096$ | $\Psi_N^{(d)}(h)>q_N$ | Lemma 5 |
| some $h_m\le0$ | $\Psi_N^{(d)}(h)\ge q_N$ | Lemma 6, from Lemmas 4 and 5 |
| $h\in[0,4096]^N$, outside the balls | $\Psi_N^{(d)}(h)\ge q_N$ | Lemma 10, from Lemmas 4 and 7 |
| in a ball of radius $5/64$, not its centre | $\Psi_N^{(d)}(h)>D_N$ | Lemma 9, from Lemma 8 |

Table: Map of the proof for $2\le N\le5$; $q_N>D_N$ is a rational threshold. Lemma 1 turns Gram matrices into functions.

# Proofs {#sec-proofs}

## Reduction to the gradients

For a run of $N$ steps write $g_i=\nabla f(x_i)$ and $f_i=f(x_i)-\min f$, $i=0,\dots,N$, and let $P=(\langle g_i,g_j\rangle)$, an $(N+1)\times(N+1)$ Gram matrix. For $i\ne j$ put
$$
s_{ij}=f_i-f_j-\langle g_j,x_i-x_j\rangle-\tfrac12\|g_i-g_j\|^2,\qquad s_{i\star}=f_i-\tfrac12\|g_i\|^2. \tag{1}
$$
As $x_i-x_0=-\sum_{m<i}h_mg_m$, each of these is linear in $(f,P)$ for fixed $h$ and affine in $h$ for fixed $(f,P)$. We use the interpolation theorem [THG17, Theorem 4 with $\mu=0$, $L=1$]: for finitely many triples $(z_i,g_i,f_i)\in\mathbb{R}^d\times\mathbb{R}^d\times\mathbb{R}$ there is a convex differentiable $f$ on $\mathbb{R}^d$ with $1$-Lipschitz gradient, $f(z_i)=f_i$ and $\nabla f(z_i)=g_i$ for all $i$, if and only if $f_i-f_j-\langle g_j,z_i-z_j\rangle-\frac12\|g_i-g_j\|^2\ge0$ for all $i\ne j$.

A *certificate at $h$* is a pair $(P,f)$ with $P$ a positive definite $(N+1)\times(N+1)$ matrix, $f\in\mathbb{R}^{N+1}$, $f_0=1$, and all quantities (1) nonnegative. Its *value* is $\frac12P_{NN}$.

**Lemma 1.** (a) If there is a certificate at $h$ with value $v$, then $\Psi_N^{(d)}(h)\ge v$ for $d\ge N+1$. (b) Let $\phi\in\mathcal F(\mathbb{R})$, and let $x_N$ be the last iterate of gradient descent on $\phi$ from some $x_0$ with $\phi(x_0)>\min\phi$. Then $\Psi_N^{(d)}(h)\ge\phi'(x_N)^2/\big(2(\phi(x_0)-\min\phi)\big)$ for $d\ge1$.

*Proof.* (a) Take linearly independent $g_0,\dots,g_N\in\mathbb{R}^{N+1}\subset\mathbb{R}^d$ with Gram matrix $P$. Let $x_0=0$ and $x_{i+1}=x_i-h_ig_i$. As the $g_i$ are independent, there is $x_\star$ with
$$
\langle g_i,x_i-x_\star\rangle=f_i+\tfrac12\|g_i\|^2,\qquad i=0,\dots,N .
$$
Consider the triples $(x_i,g_i,f_i)$ and $(x_\star,0,0)$. For the ordered pair $(x_i,x_\star)$ the left side in the interpolation theorem is $f_i-\frac12\|g_i\|^2=s_{i\star}\ge0$. For $(x_\star,x_i)$ it is $-f_i+\langle g_i,x_i-x_\star\rangle-\frac12\|g_i\|^2=0$. For $(x_i,x_j)$ it is $s_{ij}\ge0$. So some $f$ has these data. As $\nabla f(x_\star)=0$ and $f$ is convex, $\min f=f(x_\star)=0$. Gradient descent from $x_0$ visits $x_1,\dots,x_N$, $f(x_0)-\min f=1$, and $\frac12\|\nabla f(x_N)\|^2=\frac12P_{NN}$. (b) Take $f(x)=\phi(\langle e_1,x\rangle)$. $\square$

## The value at the listed schedules, and one step

**Lemma 2.** If $h$ is a listed schedule of length $N$, then $\Psi_N^{(d)}(h)\le D_N$ for every $d\ge1$.

*Proof.* There are $\lambda_p>0$ on some of the pairs $p$ in (1), with
$$
D_Nf_0-\tfrac12P_{NN}=\sum_p\lambda_ps_p\qquad\text{at this }h,\ \text{identically in }f\in\mathbb{R}^{N+1}\text{ and symmetric }P. \tag{2}
$$
For $f\in\mathcal F(\mathbb{R}^d)$ all $s_p$ are nonnegative, by the interpolation theorem applied to the iterates and a minimizer. For $N=1$ the identity is $\frac14f_0-\frac12\|g_1\|^2=\frac12s_{01}+\frac14s_{10}+\frac14s_{1\star}$ at $h_0=\frac32$, where $s_{01}=f_0-f_1-\frac32\langle g_0,g_1\rangle-\frac12\|g_0-g_1\|^2$ and $s_{10}=f_1-f_0+\frac32\|g_0\|^2-\frac12\|g_0-g_1\|^2$. For $h^\star_2,h^\star_3,h^\star_{4A},h^\star_{4B},h^\star_5$ there are $6,8,12,12,16$ pairs. The schedule, $D_N$ and the $\lambda_p$ lie in a number field $K=\mathbb{Q}(\theta)$ of degree $4,2,8,8,4$ and are stored in `data/fields.json`. Both programs check (2) on a basis of the space of $(f,P)$, the signs, and $D_N(1+2\sum_mh_m)=1$. $\square$

**Lemma 3.** If $h\ge0$, then $\Psi_N^{(d)}(h)\ge1/(1+2\sum_mh_m)$ for every $d\ge1$. In particular $\Psi_N^{(d)}(h)\ge D_N$ at the listed schedules.

*Proof.* Let $s=\sum_mh_m$, $a=1/(1+s)$, $\phi(x)=x^2/2$ for $|x|\le a$, $\phi(x)=a|x|-a^2/2$ otherwise, and $x_0=1$. While $x_k\ge a$ the step is $x_{k+1}=x_k-h_ka$. As $h\ge0$ and $1-as=a$, all iterates lie in $[a,1]$. So $\phi'(x_N)=a$, and $a^2/\big(2(a-a^2/2)\big)=a/(2-a)=1/(1+2s)$. Use Lemma 1(b). $\square$

**The case $N=1$.** For $h_0<0$, $\phi=x^2/2$ gives $(1-h_0)^2>1$. For $0\le h_0<\frac32$ Lemma 3 gives $1/(1+2h_0)>\frac14$. For $h_0>\frac32$, $\phi=x^2/2$ gives $(h_0-1)^2>\frac14$. With Lemmas 2 and 3 this proves Theorem 1 for $N=1$, for all $d\ge1$. From here on $2\le N\le5$.

## One-dimensional exclusions

Fix $q_2=1318928/10^7$, $q_3=857872/10^7$, $q_4=623404/10^7$ and $q_5=481422/10^7$. Then $0<q_N-D_N<10^{-6}$. We write $q$ for $q_N$.

**Lemma 4.** Let $B=\prod_m[l_m,u_m]\subset\mathbb{R}^N$. Each of the following implies $\Psi_N^{(d)}(h)\ge q$ for all $h\in B$ and $d\ge1$.

(a) Quadratic: $0<\mu\le1$, no $[l_m,u_m]$ contains $1/\mu$, and $\mu\prod_m\min(|1-\mu l_m|,|1-\mu u_m|)^2\ge q$.

(b) Two thresholds: $0<a\le1$, $b>0$, $g(x)=\min(\max(x,-b),a)$. Let $I_0=[1,1]$, and let $I_{k+1}$ be the smallest interval containing $x-tg(x)$ for $t\in\{l_k,u_k\}$ and $x$ an endpoint of $I_k$ or one of the points $-b,a$ that lies in $I_k$. The condition is $0\notin I_N$ and $\min_{I_N}g^2\ge q\,(2a-a^2)$.

(c) Huber: $l\ge0$ and $1/(1+2\sum_mu_m)\ge q$.

(d) Overshoot at $m$: $l\ge0$, $l_m>1$ and
$$
\frac{(l_m-1)^2}{(1+\sum_{k>m}u_k)^2\,(1+2\sum_{k<m}u_k)}\ge q .
$$

*Proof.* The test functions are convex with minimizer $0$ and $1$-Lipschitz derivative, because their derivatives are nondecreasing, $1$-Lipschitz and vanish at $0$. Use Lemma 1(b). (a) For $\phi=\mu x^2/2$ and $x_0=1$ the ratio is $\mu\prod_m(1-\mu h_m)^2$. The affine function $1-\mu h_m$ has no zero on $[l_m,u_m]$, so its absolute value is at least the smaller endpoint value. (b) Let $\phi(x)=\int_0^xg$ and $x_0=1$; as $a\le1$, $2\phi(1)=2a-a^2$. The expression $x-tg(x)$ is affine in $t$ for fixed $x$, and for fixed $t$ it is affine in $x$ between consecutive points of $\{-b,a\}$. So its extrema over $I_k\times[l_k,u_k]$ are among the listed values, whatever the sign of $t$, and $x_k\in I_k$ by induction. As $g$ is nondecreasing and vanishes only at $0$, $g^2$ is smallest on $I_N$ at the endpoint nearest $0$. (c) Lemma 3. (d) Let $r=\sum_{k<m}h_k$, $s=\sum_{k>m}h_k$, $b=(h_m-1)/(1+s)>0$, $g(x)=\min(\max(x,-b),1)$, $\phi(x)=\int_0^xg$ and $x_0=1+r$. For $k\le m$, $x_k=x_0-\sum_{j<k}h_j\ge1$. So the gradients at $x_0,\dots,x_m$ equal $1$, $x_m=1$ and $x_{m+1}=-(h_m-1)=-b(1+s)$. While an iterate is at most $-b$, the next one is larger by $bh_k$. Since $-b(1+s)+bs=-b$, all later iterates are at most $-b$, and $x_N=-b$. The ratio is
$$
\frac{b^2}{2\phi(1+r)}=\frac{b^2}{1+2r}=\frac{(h_m-1)^2}{(1+s)^2(1+2r)} .
$$
This increases in $h_m>1$ and decreases in $s$ and $r$. $\square$

**Lemma 5 (long steps).** If $|h_m|\ge4096$ for some $m$, then $\Psi_N^{(d)}(h)>0.119$ for every $d\ge1$, and for $N=2$ even $\Psi_2^{(d)}(h)>48000$. In particular $\Psi_N^{(d)}(h)>q$.

*Proof.* Let $r_k=(5/3)^k$ and $\mu_k=1/r_k\le1$ for $k=0,\dots,N$. The open intervals $(\frac34r_k,\frac54r_k)$ are disjoint, because $\frac54r_k=\frac34r_{k+1}$. There are $N+1$ intervals and $N$ steps, so some interval contains no $h_m$. For that $k$, $|1-\mu_kh_m|\ge\frac14$ for every $m$, and $|1-\mu_kh_m|\ge4096/r_k-1>0$ for the long step. So $\phi=\mu_kx^2/2$ gives at least $\frac1{r_k}(4096/r_k-1)^24^{-2(N-1)}$. This decreases in $k$ and in $N$. At $k=N=5$, $r_5=3125/243$ and the value exceeds $0.119$; at $k=N=2$ it exceeds $48000$. $\square$

**Lemma 6 (nonpositive steps).** If $h_m\le0$ for some $m$, then $\Psi_N^{(d)}(h)\ge q$ for every $d\ge1$.

*Proof.* By Lemma 5 assume $|h_m|<4096$ for all $m$. The part of $[-4096,4096]^N$ with some $h_m\le0$ is the union of the $2^N-1$ closed cubes that the coordinate hyperplanes cut out, other than $[0,4096]^N$. Recursive splitting covers them by boxes that satisfy Lemma 4(a) or 4(b). The two programs find different covers, with the numbers of boxes in Table 4, and check every inequality exactly. $\square$

## Gram boxes

**Lemma 7.** Let $B$ be a box with centre $\bar h$, $P$ a positive definite $(N+1)\times(N+1)$ matrix with $\frac12P_{NN}\ge q$, $f^0\in\mathbb{R}^{N+1}$ with $f^0_0=1$, and $G\in\mathbb{R}^{(N+1)\times N}$ with zero $0$-th row. Put $f(h)=f^0+G(h-\bar h)$. If the quantities (1) are nonnegative for $(P,f(h))$ at the $2^N$ corners $h$ of $B$, then $\Psi_N^{(d)}(h)\ge q$ for all $h\in B$ and $d\ge N+1$.

*Proof.* With $P$ fixed, the quantities (1) are affine in $h$, so on $B$ they are at least their smallest corner value. So $(P,f(h))$ is a certificate at every $h\in B$ with value at least $q$. Use Lemma 1(a). $\square$

## The balls around the listed schedules

Let $h^\star$ be a listed schedule, $K$ its number field and $\rho=5/64$. Each $h$ with $0<\|h-h^\star\|_\infty\le\rho$ is $h^\star+\tau\rho v$ with $\tau=\|h-h^\star\|_\infty/\rho\in(0,1]$ and $v$ in one of the $2N$ faces $\{v_r=\pm1\}$ of $[-1,1]^N$.

**Lemma 8.** Let $u$ be a point of the face $\{v_r=\sigma\}$, $\alpha>0$ and $E=\{\eta\in\mathbb{R}^N:\eta_r=0,\ \|\eta\|_\infty\le\alpha\}$. Let $P_0,P_1$ be positive definite with $(P_0)_{NN}=2D_N<(P_1)_{NN}$. Let $f^0,f^1,\varphi\in\mathbb{R}^{N+1}$ with $f^0_0=f^1_0=1$ and $\varphi_0=0$, and let $G\in\mathbb{R}^{(N+1)\times N}$ have zero $0$-th row and zero $r$-th column. For $\tau\in[0,1]$ and $\eta\in E$ put $h=h^\star+\tau\rho(u+\eta)$, $P(\tau)=(1-\tau)P_0+\tau P_1$ and
$$
f(\tau,\eta)=(1-\tau)f^0+\tau(f^1+G\eta)+\tau(1-\tau)\varphi .
$$
Suppose that each of the quantities (1) for these data, written $p(\tau,\eta)$, satisfies at every vertex $\eta$ of $E$
$$
p(0,\eta)\ge0,\qquad p(1,\eta)\ge0,\qquad 4p(\tfrac12,\eta)-p(0,\eta)-p(1,\eta)\ge0 .
$$
Then $\Psi_N^{(d)}(h)>D_N$ for all $h=h^\star+\tau\rho(u+\eta)$ with $\tau\in(0,1]$, $\eta\in E$, and all $d\ge N+1$.

*Proof.* $P(\tau)$ and $h$ are affine in $\tau$ and $f$ is quadratic in $\tau$, so $p$ is a polynomial of degree at most $2$ in $\tau$; for fixed $\tau$ it is affine in $\eta$. Hence $p=B_0(1-\tau)^2+B_1\tau(1-\tau)+B_2\tau^2$ with $B_0=p(0,\cdot)$, $B_2=p(1,\cdot)$ and $B_1=4p(\frac12,\cdot)-p(0,\cdot)-p(1,\cdot)$, all affine in $\eta$. They are nonnegative at the vertices of $E$, hence on $E$, and $p\ge0$. The matrix $P(\tau)$ is positive definite, $f_0=1$, and $\frac12P(\tau)_{NN}=(1-\tau)D_N+\frac\tau2(P_1)_{NN}>D_N$ for $\tau>0$. So $(P(\tau),f(\tau,\eta))$ is a certificate at $h$ with value above $D_N$. Use Lemma 1(a). $\square$

At $\tau=0$ the quantities $s_p$ of the pairs in (2) must vanish, because $\lambda_p>0$ and the value is $D_N$. So $P_0$ and $f^0$ are taken with entries in $K$: they satisfy $s_p=0$ on these pairs at $h^\star$, $(P_0)_{NN}=2D_N$ and $f^0_0=1$, and the remaining $2,5,7,7,10$ free unknowns have stored rational values. $P_1,f^1,\varphi,G$ are rational. Signs in $K$ are decided by rational enclosures of $\theta$.

**Lemma 9.** Each of the $2N$ faces at each listed $h^\star$ is a union of cubes $u+E$ that satisfy Lemma 8. So $\Psi_N^{(d)}(h)>D_N$ for $0<\|h-h^\star\|_\infty\le\rho$ and $d\ge N+1$.

*Proof.* Exact check by both programs; Table 4 gives the numbers of cubes. The first program verifies the partition of a face by recursive halving. The second verifies that the cubes have pairwise disjoint interiors and that their volumes add up to the volume of the face; then the complement of their union is open in the face and has measure $0$, so it is empty. $\square$

## The cube $[0,4096]^N$

**Lemma 10.** Every $h\in[0,4096]^N$ lies in a box that satisfies Lemma 4, or in a stored box that satisfies Lemma 7, or in a stored box contained in $\{h:\|h-h^\star\|_\infty\le\rho\}$ for a listed $h^\star$.

*Proof.* Exact computation. Starting from the cube, a box that is neither excluded by Lemma 4 nor stored is halved along its first longest side. The recursion ends, and the volumes of the final boxes add up exactly to $4096^N$. The two programs use different, partly overlapping lists of test functions. Both check the condition for every stored box, whether the cover uses it or not. $\square$

| Statement | Kind | $N=2$ | $N=3$ | $N=4$ | $N=5$ |
|----------------------------------|----------|--------|--------|--------|--------|
| Lemma 6, first program | Q | $16$ | $207$ | $2{,}698$ | $49{,}945$ |
|  | T | $5$ | $89$ | $1{,}286$ | $35{,}902$ |
| Lemma 6, second program | Q | $17$ | $168$ | $2{,}057$ | $35{,}297$ |
|  | T | $4$ | $73$ | $1{,}206$ | $24{,}840$ |
| Lemma 7, stored boxes | G | $0$ | $57$ | $1{,}372$ | $29{,}246$ |
| Lemma 9, stored cubes, all faces | cone | $8$ | $33$ | $884$ | $3{,}310$ |
| Lemma 10, stored boxes in a ball | B | $3$ | $5$ | $86$ | $202$ |
| Lemma 10, first program | H | $19$ | $154$ | $1{,}321$ | $14{,}769$ |
|  | O | $29$ | $161$ | $2{,}910$ | $65{,}461$ |
|  | Q | $15$ | $104$ | $1{,}638$ | $41{,}168$ |
|  | T | $0$ | $59$ | $1{,}153$ | $22{,}623$ |
|  | G | $0$ | $57$ | $1{,}372$ | $29{,}246$ |
| Lemma 10, second program | H | $19$ | $154$ | $1{,}342$ | $14{,}620$ |
|  | O | $29$ | $161$ | $2{,}880$ | $64{,}150$ |
|  | Q | $15$ | $104$ | $1{,}645$ | $40{,}305$ |
|  | T | $0$ | $60$ | $1{,}208$ | $23{,}171$ |
|  | G | $0$ | $56$ | $1{,}302$ | $27{,}277$ |

Table: Numbers of boxes and cubes, from the logs of the two programs. In Lemma 10: H Huber, O overshoot, Q quadratic, T two-threshold, G stored Gram box, B stored box inside a ball.

## Proof of Theorem 1

The case $N=1$ is done. Let $2\le N\le5$. At the listed schedules $\Psi_N^{(d)}=D_N$ for every $d\ge1$ by Lemmas 2 and 3. Let $d\ge N+1$ and let $h$ be none of them. If some $h_m\le0$, Lemma 6 gives $\Psi_N^{(d)}(h)\ge q>D_N$. If some $h_m\ge4096$, use Lemma 5. Otherwise $h\in[0,4096]^N$. If $\|h-h^\star\|_\infty\le\rho$ for a listed $h^\star$, Lemma 9 gives $\Psi_N^{(d)}(h)>D_N$. If not, $h$ is in no stored box inside a ball. By Lemma 10 it lies in a box that satisfies Lemma 4 or Lemma 7, and $\Psi_N^{(d)}(h)\ge q>D_N$. $\square$

## Proof of Corollary 1

The conjecture concerns the minimizers over $h\in\mathbb{R}^n$ of the largest $\frac12\|\nabla f(x_n)\|^2$ over all $1$-smooth convex $f$ and $x_0$ with $f(x_0)-\min f\le\delta$. Replacing $f$ by $t^2f(\cdot/t)$ multiplies both quantities by $t^2$. So the largest value is $\delta\,\Psi_n^{(d)}(h)$ in dimension $d$, and $\delta\sup_d\Psi_n^{(d)}(h)$ if the dimension is not fixed. By Theorem 1 the minimizers are the listed schedules of length $n$ in both cases.

They are basic and $g$-composable. The empty schedule $[\,]$ is $s$-composable and $g$-composable with rate $1$. If $b$ is $g$-composable with rate $\beta$ and $a$ is $s$-composable with rate $\alpha$, the $g$-join $b\lhd a=[b,\mu,a]$ is $g$-composable, where $\mu=1+\big(\sqrt{\alpha^2+8\alpha\beta}-\alpha\big)/(4\alpha\beta)$ [GSW25, Definition 5 and Theorem 2]. If $a$ and $b$ are $s$-composable with rates $\alpha$ and $\beta$, the $s$-join $a\bowtie b=[a,\mu,b]$ is $s$-composable, where $\mu=1+\big(\sqrt{\alpha^2+6\alpha\beta+\beta^2}-\alpha-\beta\big)/(2\alpha\beta)$ [GSW25, Definition 6 and Theorem 3]. Write $e=[\,]\bowtie[\,]=(\sqrt2)$ and $t=[\,]\lhd[\,]=(\frac32)$. Then
$$
h^\star_1=t,\quad h^\star_2=[\,]\lhd e,\quad h^\star_3=t\lhd e,\quad h^\star_{4A}=t\lhd(e\bowtie[\,]),\quad h^\star_{4B}=t\lhd([\,]\bowtie e),\quad h^\star_5=t\lhd(e\bowtie e).
$$
To check this, note that $y=\mu-1$ is the positive root of $2\alpha\beta y^2+\alpha y=1$ for the $g$-join and of $\alpha\beta y^2+(\alpha+\beta)y=1$ for the $s$-join, and that the rates are $1/(1+\sum_ma_m)$ for an $s$-composable $a$ and $1/(1+2\sum_mb_m)$ for a $g$-composable $b$. For $n=1$, $\alpha=\beta=1$ and $y=\frac12$. For $n\ge2$ both programs check these equations in $K$, and also the closed forms of Section \ref{sec-results}. $\square$

# Verification {#sec-verif}

Run from `verify/` in a fresh unzip of the archive (times on an Apple M5 Max; logs in `logs/`):

- `python3 verify_py.py`: Python with exact integers, rationals and elements of $K$, 70 s with four worker processes. Last line `PYTHON VERIFIER: ALL CHECKS PASSED`.
- `bash verify_cpp.sh`: C++20 with the GMP library, 62 s. Last line `C++ VERIFIER: ALL CHECKS PASSED`.
- `python3 stress.py` (after the C++ programs are built): 28 s. Last line `stress: all checks passed`.

Each verifier checks the identities (2) for $N\ge2$, all stored boxes and cones, that the bound in the proof of Lemma 5 exceeds $q$, and the covers of Lemmas 6, 9 and 10. Floating-point numbers only suggest which test to try and where to cut; a box counts only when an exact inequality holds. The certificates were proposed by a floating-point semidefinite solver and rounded; neither verifier uses the solver. The first program checks Lemma 7 at the centre of a box, with the derivatives in $h$, and the second at all corners. They share the stored data, the halving rule of Lemma 10 and their author, so they are not independent in every respect.

The stress file recomputes the claims at points. It runs gradient descent exactly on the test functions of Lemma 4 at $6{,}000$ random schedules, half of them drawn with negative steps allowed. At a random point of each of $857$ Gram boxes (exactly) and $841$ cones (in floating point) it rebuilds the minimizer $x_\star$ of Lemma 1, runs the method and evaluates all interpolation inequalities, including those of $x_\star$. It recomputes the decimals of Section \ref{sec-results} from the closed forms and checks the numbers $0.119$ and $48000$ of Lemma 5 and the identity for $N=1$. It also corrupts the stored data: both programs reject all $136$ corruptions, and with $40$ stored boxes for $N=4$ removed both cover checks reject: the C++ program reports an uncovered box, the Python program stops at its limit on the number of open boxes. All Python programs refuse to run under `python -O`.

# Scope and limits {#sec-scope}

- For $2\le N\le5$ optimality is proved for $d\ge N+1$, because the certificates use $N+1$ independent gradients. For smaller $d$ only the value at the listed schedules is proved; whether they are optimal there is not decided. For $N=1$ the proof covers every $d$.
- Steps are fixed in advance. Adaptive and randomized steps, methods that combine earlier gradients, other performance measures and more than five steps are not treated.
- The interpolation theorem [THG17, Theorem 4] is cited. Corollary 1 uses Theorems 2 and 3 of [GSW25].
- Nothing here is formalized in a proof assistant. The proofs and programs were reviewed by AI referees only; there has been no human peer review.
- Sources read: in [GSW24] (arXiv:2403.14045v4) Sections 1 and 2; in [GSW25] (arXiv:2410.16249v2) Conjecture 2, Definitions 2, 3, 5, 6 and 7, and Theorems 2 and 3; in [ZJ26] (arXiv:2410.12395v2) Section 5 and Tables 1 and 2; in [THG17] (arXiv:1502.05666v6) Theorem 4; in [Agr26] Theorem 4; in [GJP26] the introduction; [Pul26a] and [Pul26b]. For [DT14] and [SW26] we used the abstracts.
- Provenance: the program `number_field.py`, and for $N\ge2$ the number fields and the coordinates of the schedules in them, come from the author's earlier record (doi:\hspace{0pt}10.5281/zenodo.24586801). The multipliers and all other certificates and programs were written for this result.

# AI disclosure

Text and code were produced with substantial help from AI systems; the author directed the work.

# References

- [Agr26] S. Agrawal, The Zhang–Jiang stepsize schedules for strongly convex functions are not optimal, Zenodo preprint (24 December 2026), doi:10.5281/zenodo.25598403. Not refereed.
- [DT14] Y. Drori and M. Teboulle, Performance of first-order methods for smooth convex minimization: a novel approach, Mathematical Programming 145, 451–482 (2014), doi:10.1007/s10107-013-0653-0.
- [GJP26] B. Grimmer, S. Jo and C. Park, On minimax optimality and uniqueness of fixed-step first-order methods for smooth convex optimization, arXiv:2609.07671v1 (7 September 2026). Not refereed.
- [GSW24] B. Grimmer, K. Shu and A. L. Wang, Accelerated objective gap and gradient norm convergence for gradient descent via long steps, INFORMS Journal on Optimization 7(2), 156–169 (2025), doi:10.1287/ijoo.2024.0057; arXiv:2403.14045v4 (2024). Theorem and remark numbers refer to the arXiv version.
- [GSW25] B. Grimmer, K. Shu and A. L. Wang, Composing optimized stepsize schedules for gradient descent, arXiv:2410.16249v2 (15 September 2025). Theorem, conjecture and section numbers refer to this version.
- [Pul26a] A. R. Pullagurla, Four-step gradient descent on smooth convex functions: the two Grimmer–Shu–Wang schedules are the only worst-case optimal nonnegative step sizes (computer-assisted), Zenodo preprint (24 December 2026), doi:10.5281/zenodo.25593072. Not refereed.
- [Pul26b] A. R. Pullagurla, Five-step gradient descent on smooth convex functions has exactly one worst-case optimal choice of step sizes, the Grimmer–Shu–Wang schedule (computer-assisted), Zenodo preprint (29 December 2026), doi:10.5281/zenodo.25751327. Not refereed.
- [SW26] K. Shu and A. L. Wang, A unified theory of H-duality in first-order methods, arXiv:2609.03281v1 (3 September 2026). Not refereed.
- [THG17] A. B. Taylor, J. M. Hendrickx and F. Glineur, Smooth strongly convex interpolation and exact worst-case performance of first-order methods, Mathematical Programming 161, 307–345 (2017), doi:10.1007/s10107-016-1009-3; arXiv:1502.05666v6. Theorem numbers refer to the arXiv version.
- [ZJ26] Z. Zhang and R. Jiang, Accelerated gradient descent by concatenation of stepsize schedules, SIAM Journal on Optimization 36(2), 1182–1210 (2026), doi:10.1137/25M173898X; arXiv:2410.12395v2 (first version 16 October 2024). Section, proposition and table references are to arXiv version 2.
