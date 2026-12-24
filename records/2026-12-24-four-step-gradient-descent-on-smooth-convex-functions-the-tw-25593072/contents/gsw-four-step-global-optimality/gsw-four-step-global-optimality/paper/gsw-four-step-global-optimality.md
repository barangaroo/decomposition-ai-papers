**Abstract.** Consider four steps of gradient descent $x_{k+1}=x_k-h_k\nabla f(x_k)$ with a fixed schedule $h=(h_0,h_1,h_2,h_3)$ of nonnegative step sizes, applied to a convex function $f$ on $\mathbb{R}^d$ whose gradient is $1$-Lipschitz, and let $\Phi_4^{(d)}(h)$ be the worst case of $(f(x_4)-\min f)/\|x_0-x_\star\|^2$. Grimmer, Shu and Wang constructed optimized schedules of every length and conjectured that every minimax optimal schedule is of their kind; for four steps their construction gives two schedules $h_A,h_B$ with the same worst case $C_4\approx0.0311697790$. We prove that for every $d\ge5$ the minimum of $\Phi_4^{(d)}$ over $\mathbb{R}_{\ge0}^4$ equals $C_4$ and is attained only at $h_A$ and $h_B$ (Theorem 1). So the conjecture holds for four steps when the step sizes are restricted to be nonnegative; negative step sizes are not treated. The proof is computer-assisted: elementary one-dimensional test functions and a quadratic bound exclude all schedules outside a region of volume $1115/2048$ around $h_A,h_B$ (this cover is taken from an earlier record of the author), and $3{,}592$ six-point Gram certificates and $884$ cone certificates in the number field $\mathbb{Q}(\theta_4)$, $\theta_4^8+22\theta_4^4=7$, exclude the rest; the interpolation theorem of Taylor, Hendrickx and Glineur turns each certificate into a function. All certificates are checked in exact arithmetic by two programs that follow the same stages (Python with rational arithmetic, C++ with integers), and a separately written stress file recomputes the certificates at sample points. We also prove that in dimension one the explicit rational schedule $h_{1D}=(1.60277,1.41421,3.00522,1.49869)$ has worst case at most $62339/2000000<C_4$ (Theorem 2), so one-dimensional functions cannot certify Theorem 1; Theorem 2 is proved in the Lean 4 kernel without any hypothesis, and the logical assembly of Theorem 1 is also checked in Lean with the interpolation theorem and the certificate covers as explicit hypotheses. Preprint, not peer reviewed.

# Introduction and prior work {#sec-intro}

Let $\mathcal F_1(\mathbb{R}^d)$ be the set of differentiable convex functions $f:\mathbb{R}^d\to\mathbb{R}$ with $\|\nabla f(x)-\nabla f(y)\|\le\|x-y\|$ that attain their minimum. For a schedule $h\in\mathbb{R}^N$, gradient descent from $x_0$ computes $x_{k+1}=x_k-h_k\nabla f(x_k)$, $k=0,\dots,N-1$. The worst case of $N$ steps is
$$
\Phi_N^{(d)}(h)=\sup\Big\{\frac{f(x_N)-f(x_\star)}{\|x_0-x_\star\|^2}:\ f\in\mathcal F_1(\mathbb{R}^d),\ x_\star\in\arg\min f,\ x_0\ne x_\star\Big\}.
$$
Drori and Teboulle introduced the performance-estimation approach to such worst cases [DT14], and Taylor, Hendrickx and Glineur showed that a finite set of points, gradients and values extends to a function in $\mathcal F_1(\mathbb{R}^d)$ exactly when all pairwise inequalities (2.1) below hold [THG17, Theorem 4 with $\mu=0$, $L=1$]. This makes $\Phi_N^{(d)}(h)$, for $d\ge N+2$, the value of a semidefinite program in a Gram matrix of size $N+2$, and the choice of $h$ a nonconvex problem.

Das Gupta, Van Parys and Ryu computed numerically, by branch and bound, schedules minimizing the worst case for $N\le25$ [DVR24], as reported in [GSW25, Section 1]. Altschuler and Parrilo gave the silver schedule with worst case $O(N^{-\log_2(1+\sqrt2)})$ for $N=2^k-1$ [AP24, Theorem 1.1]. For nonnegative schedules, Ye and Liu proved a lower bound $\Omega(N^{-\log_2(1+\sqrt2)-o(1)})$ [YL26, abstract], and Jeong and Hong a lower bound of order $N^{-\log_2(1+\sqrt2)}$ for every schedule [JH26, abstract]; earlier lower bounds with smaller exponents are due to Ma and Chen [MC26, abstract] and to Jung, Cho and Yun [JCY26, abstract]. These results determine the exponent, not the optimal schedule for a fixed $N$; none of them decides $N=4$. Grimmer, Shu and Wang defined composable schedules and operations that combine them, called a schedule basic if it is built by these operations from the empty schedule, and computed the optimized basic $f$-composable schedules (OBS-F) of every length by dynamic programming [GSW25]. They stated the conjecture that for each $n$ every minimax optimal fixed-step schedule is basic and $f$-composable [GSW25, Conjecture 1 in arXiv:2410.16249v2]; their minimization is over all $h\in\mathbb{R}^n$ and over smooth convex functions in any dimension. In their normalization an $f$-composable schedule of rate $\eta$ satisfies $f(x_n)-f(x_\star)\le\eta\|x_0-x_\star\|^2/2$ with $\eta=1/(1+2\sum_ih_i)$, so $C_N=\eta/2$ in ours.

For $N=4$ the construction listed in [GSW25, table in Section 3.2.2] gives the schedule $h_B$; the same construction with the two factors of its first join exchanged gives $h_A$, which differs from $h_B$ by the order of its first two steps and has the same rate. Both are given exactly in Section \ref{sec-results}. An earlier record of the author [Pul26] proved in exact arithmetic, with the upper bounds also in Lean, that $\Phi_4^{(d)}(h_A)=\Phi_4^{(d)}(h_B)=C_4$ for every $d\ge1$, proved that $h_A$ and $h_B$ are strict local minimizers on $\ell_\infty$ balls of radius $1/512$, and published, without a written proof of the per-box bounds, a certificate file excluding all of $\mathbb{R}_{\ge0}^4$ except $2230$ boxes of side $1/8$ (total volume $1115/2048$) around $h_A,h_B$. Global optimality was left open there for every $N$.

This note closes the remaining region for $N=4$ and writes out the per-box bounds of that cover (Lemma 5). Section \ref{sec-proofs} gives the proofs, Section \ref{sec-verif} the checks. We found no earlier proof that $h_A,h_B$ minimize $\Phi_4^{(d)}$ over $\mathbb{R}_{\ge0}^4$, or of the one-dimensional separation of Theorem 2 (arXiv, OpenAlex, zbMATH Open, TheoremSearch, Zenodo by title and by relevance, the Hexagon repository, GitHub, and the later papers of Grimmer; searched 24 December 2026, log in the archive); this is not a claim of priority.

```{=latex}
\par\medskip\noindent\begin{minipage}{\linewidth}\centering
\includegraphics[width=\linewidth]{figure1.pdf}
\captionof{figure}{Exact slice of the certified partition of $[0,4096]^4$ through the plane $h_2=h_2^A\approx3.00514$, $h_3=3/2$, which contains both $h_A$ and $h_B$. Each rectangle is the section of one box of the partition, coloured by the argument that excludes it: one-dimensional quadratic, Huber, overshoot or two-threshold Huber function (Lemma 5), rank-5 Gram certificate (Lemma 6), or collar box inside the ball of radius $5/64$ around a schedule (dashed), where cone certificates apply (Lemma 7). Drawn by a script from the certificate files; no box is sampled.}
\end{minipage}\par\medskip
```

Table 1 lists the results on this question for $N=4$.

| Source | Statement for $N=4$ | Status |
|---|---|---|
| Das Gupta–Van Parys–Ryu [DVR24] | numerically minimizing schedules for $N\le25$ | floating point, no proof |
| Grimmer–Shu–Wang [GSW25] | $\Phi_4(h_B)\le C_4$; conjecture that minimizers are basic $f$-composable | upper bound proved; conjecture |
| Pullagurla [Pul26] | $\Phi_4(h_A)=\Phi_4(h_B)=C_4$; strict local minima, radius $1/512$; cover of $\mathbb{R}_{\ge0}^4$ minus volume $1115/2048$ | exact arithmetic and Lean (the cover without written per-box proofs) |
| This note, Theorem 1 | $\min_{\mathbb{R}_{\ge0}^4}\Phi_4^{(d)}=C_4$ for $d\ge5$, attained only at $h_A,h_B$ | proof with certificates checked by two exact programs |
| This note, Theorem 2 | $\Phi_4^{(1)}(h_{1D})\le 62339/2000000<C_4$ | Lean 4 kernel, no hypotheses |

Table: Results on the four-step schedule problem. $\Phi_4$ without superscript means $\Phi_4^{(d)}$ for $d$ large; the upper bounds hold in every dimension.

# Results {#sec-results}

Let $\theta_4>0$ be the positive root of $\theta^8+22\theta^4-7$; it is unique and lies in $[0.74839619,\,0.74839620]$, and $\theta_4^4=8\sqrt2-11$. Put
$$
C_4=\tfrac{1}{64}\left(11+11\theta_4-11\theta_4^2-27\theta_4^3+\theta_4^4+\theta_4^5-\theta_4^6-\theta_4^7\right)\approx0.031169778960345,
$$
$$
\begin{aligned}
h_A&=\tfrac1{64}\big(-44+260\theta_4^2-4\theta_4^4+12\theta_4^6,\ \ 88+8\theta_4^4,\\
&\qquad\quad 108\theta_4+260\theta_4^3+4\theta_4^5+12\theta_4^7,\ \ 96\big),\qquad h_B=(h_{A,1},h_{A,0},h_{A,2},h_{A,3}),
\end{aligned}
$$
so $h_A\approx(1.601231825852,\ 1.414213562373,\ 3.005144052529,\ 1.5)$, $h_{A,1}=\sqrt2$, and $C_4=1/(2+4\sum_m h_{A,m})$ (an identity in $\mathbb{Q}(\theta_4)$; see the proof of Corollary 1). The two schedules are at $\ell_\infty$ distance $h_{A,0}-\sqrt2\approx0.187018>5/32$.

**Theorem 1.** For every integer $d\ge5$,
$$
\min_{h\in\mathbb{R}_{\ge0}^4}\Phi_4^{(d)}(h)=C_4,
$$
with $\Phi_4^{(d)}(h_A)=\Phi_4^{(d)}(h_B)=C_4$ and $\Phi_4^{(d)}(h)>C_4$ for every other $h\in\mathbb{R}_{\ge0}^4$.

**Corollary 1.** If the minimization in the conjecture of Grimmer, Shu and Wang is restricted to nonnegative schedules, the conjecture holds for $n=4$: the minimizers are exactly $h_A$ and $h_B$, and both are basic and $f$-composable.

*Proof.* The worst case in [GSW25] is $\sup_d\Phi_4^{(d)}(h)$. By Lemma 2 it is at most $C_4$ at $h_A,h_B$, and by Theorem 1 with $d=5$ it exceeds $C_4$ at every other $h\in\mathbb{R}_{\ge0}^4$; so the minimizers over $\mathbb{R}_{\ge0}^4$ are exactly $h_A,h_B$. Both are basic. In [GSW25] the empty schedule is $f$-, $g$- and $s$-composable with rate $1$ (Section 2.3); the s-join and f-join and their middle steps $\mu$ are Definitions 6 and 4 of Section 2.2, and the joined schedules are composable with the joined rates by Theorems 3 and 1 [GSW25, Definitions 4, 6 and Theorems 1, 3 in arXiv:2410.16249v2]. So $\varnothing\bowtie\varnothing=(\sqrt2)$ has rate $\alpha=\sqrt2-1$ and $\varnothing\triangleright\varnothing=(3/2)$ has rate $1/4$. The s-join of $(\sqrt2)$ and $\varnothing$, in either order, inserts the middle step $\mu_1=1+(\sqrt{\alpha^2+6\alpha+1}-\alpha-1)/(2\alpha)$ (the formula is symmetric), with rate $\alpha_2=\alpha/(1+\alpha\mu_1)$; the f-join of the result with $(3/2)$ inserts $\mu_2=1+(\sqrt{\alpha_2^2+2\alpha_2}-\alpha_2)/\alpha_2$ and has rate $(\alpha_2/2)/(\alpha_2+1+\alpha_2\mu_2)$. The identities $(2\alpha(h_{A,0}-1)+\alpha+1)^2=\alpha^2+6\alpha+1$, $\alpha h_{A,2}^2-\alpha-2(1+\alpha h_{A,0})=0$ and $\alpha/2=2C_4(\alpha+1+\alpha h_{A,0}+\alpha h_{A,2})$ hold in $\mathbb{Q}(\theta_4)$ (with $\sqrt2=(\theta_4^4+11)/8$), and the bases of the square roots are positive; so $\mu_1=h_{A,0}$, $\mu_2=h_{A,2}$, $h_B=((\varnothing\bowtie\varnothing)\bowtie\varnothing)\triangleright(\varnothing\triangleright\varnothing)$ (the construction listed for $n=4$ in [GSW25, table in Section 3.2.2], rate $0.06234$) and $h_A=(\varnothing\bowtie(\varnothing\bowtie\varnothing))\triangleright(\varnothing\triangleright\varnothing)$, both of rate $2C_4$. Both are $f$-composable: the defining inequality is Lemma 2, and the identities $2C_4=1/(1+2\sum_mh_{A,m})=\prod_m(h_{A,m}-1)^2$ hold in $\mathbb{Q}(\theta_4)$ (the sums and products are the same for $h_B$). These identities are checked by polynomial reduction modulo $\theta^8+22\theta^4-7$ in the stress file. $\square$

**Theorem 2.** Let $h_{1D}=(160277,\,141421,\,300522,\,149869)/100000$ and $U_{1D}=62339/2000000$. For every $f\in\mathcal F_1(\mathbb{R})$, every minimizer $x_\star$ and every $x_0\in\mathbb{R}$, gradient descent with schedule $h_{1D}$ satisfies $f(x_4)-f(x_\star)\le U_{1D}(x_0-x_\star)^2$. Hence $\min_{\mathbb{R}_{\ge0}^4}\Phi_4^{(1)}\le U_{1D}<C_4=\min_{\mathbb{R}_{\ge0}^4}\Phi_4^{(d)}$ for $d\ge5$ (the difference is $\approx-2.79\cdot10^{-7}$).

Theorem 2 explains why the one-dimensional cover of [Pul26] could not reach the two schedules: at every schedule near $h_{1D}$ one-dimensional test functions give less than $C_4$, so any proof of Theorem 1 needs test functions of dimension at least two near the minimizers. Theorem 1 uses six-point configurations of rank five. Whether $\min\Phi_4^{(d)}=C_4$ for $d=2,3,4$ is not decided here.

**Computational result 1.** The five certificate files of the archive pass both verifiers: the dual certificates of Lemma 2, the $360$ order cells of Theorem 2, the partition of $[0,4096]^4$ into $9{,}383$ boxes with the bounds of Lemmas 5 and 6, and the $884$ cone certificates of Lemma 7 with the face covers of Lemma 9.

# Proofs {#sec-proofs}

**Notation.** For a schedule $h$ index the six points of a run as $z_0=x_\star$, $z_{k+1}=x_k$ ($k=0,\dots,4$), with gradients $g_i$ ($g_0=0$) and values $f_i=f(z_i)-f(x_\star)$. Writing $b_0=x_0-x_\star$ and $b_k=g_k$ ($k=1,\dots,5$), every $z_i-x_\star$ and $g_i$ is a fixed linear combination of $b_0,\dots,b_5$: $z_0-x_\star=0$, $z_{k+1}-x_\star=b_0-\sum_{m<k}h_mb_{m+1}$, $g_i=b_i$. With $P=(\langle b_a,b_c\rangle)_{a,c}$ the Gram matrix, the interpolation inequality for the pair $(i,j)$,
$$
f_i-f_j-\langle g_j,z_i-z_j\rangle-\tfrac12\|g_i-g_j\|^2\ \ge\ 0, \tag{2.1}
$$
reads $f_i-f_j-\langle M_{ij}(h),P\rangle\ge0$ with a symmetric $6\times6$ matrix $M_{ij}(h)$ that is affine in $h$. A *certificate at $h$* is a pair $(P,f)$ with $P\succeq0$ of rank at most $5$, $P_{00}=1$, $f_0=0$, satisfying (2.1) for all $30$ ordered pairs $i\ne j$.

**Lemma 1 (from certificates to functions).** If $(P,f)$ is a certificate at $h\in\mathbb{R}^4$ and $d\ge5$, then $\Phi_4^{(d)}(h)\ge f_5$. If $f_1\in\mathcal F_1(\mathbb{R})$ has minimizer $0$, then $\Phi_4^{(d)}(h)\ge\Phi_4^{(1)}(h)\ge f_1(x_4)-f_1(0)$ for the run started at $x_0=1$.

*Proof.* Factor $P=B^\top B$ with $B\in\mathbb{R}^{5\times6}$; the columns are vectors $b_0,\dots,b_5\in\mathbb{R}^5\subset\mathbb{R}^d$ with Gram matrix $P$ and $\|b_0\|=1$. Define $z_i,g_i$ from them as above. By (2.1) and [THG17, Theorem 4 with $\mu=0$, $L=1$] there is a convex function $f$ on $\mathbb{R}^d$ with $1$-Lipschitz gradient, $\nabla f(z_i)=g_i$ and $f(z_i)=f_i$ (the theorem is stated for this class $\mathcal F_{0,1}$; our $\mathcal F_1$ also asks that the minimum be attained, which holds here because $\nabla f(z_0)=0$). Since $\nabla f(z_0)=0$, $z_0$ is a minimizer; gradient descent from $x_0=z_1$ visits $z_2,\dots,z_5$ because $z_{k+2}=z_{k+1}-h_kg_{k+1}$; so the ratio is $f_5/\|b_0\|^2=f_5$. For the second claim put $f(x)=f_1(x_1)$ on $\mathbb{R}^d$. $\square$

## The two schedules

**Lemma 2 (upper bound; [Pul26]).** For every $d\ge1$, $\Phi_4^{(d)}(h_A)\le C_4$ and $\Phi_4^{(d)}(h_B)\le C_4$.

*Proof.* For $h^\star\in\{h_A,h_B\}$ the archive stores multipliers $\lambda_p>0$ on $13$ (for $h_A$) or $12$ (for $h_B$) pairs $(i_p,j_p)$ and a vector $w\in\mathbb{Q}(\theta_4)^6$ with $2C_4e_0e_0^\top+\sum_p\lambda_p\,2M_{i_pj_p}(h^\star)=ww^\top$ and $\sum_{p:i_p=v}\lambda_p-\sum_{p:j_p=v}\lambda_p=\delta_{v,0}-\delta_{v,5}$, identities of polynomials in $\theta_4$ reduced modulo its minimal polynomial; the multipliers are shown positive by exact interval evaluation on the root bracket. Summing $\lambda_p$ times (2.1) gives $f(x_4)-f(x_\star)\le C_4\|x_0-x_\star\|^2-\tfrac12\|\sum_aw_ab_a\|^2$. The same certificates appear in [Pul26]; here both verifiers recheck them and the Lean theorem `obsf_n4_twin_upper_bounds` proves the bound from them. $\square$

**Lemma 3 (attainment).** For every $d\ge1$, $\Phi_4^{(d)}(h_A)\ge C_4$ and $\Phi_4^{(d)}(h_B)\ge C_4$.

*Proof.* Lemma 5(b) below with the one-point box $\{h^\star\}$ gives $\Phi_4^{(1)}(h^\star)\ge1/(2(1+2\sum_mh^\star_m))=C_4$ (the identity of Section \ref{sec-results}), and Lemma 1 lifts this to every $d$. The collar file also stores, for each twin, a certificate $(P_0,f^0)$ at $h^\star$ of rank $5$ with $f^0_5=C_4$ (the value at $\tau=0$ in Lemma 7), which gives the same bound for $d\ge5$. $\square$

Lemmas 2 and 3 give $\Phi_4^{(d)}(h_A)=\Phi_4^{(d)}(h_B)=C_4$ for every $d$, as in [Pul26].

## Schedules with a large step

**Lemma 4 (exterior).** If $h\in\mathbb{R}^4$ and $\max_mh_m\ge4096$ (no sign condition on the other steps is needed), then $\Phi_4^{(1)}(h)\ge1/10$.

*Proof.* Use $f_\mu(x)=\mu x^2/2$ with $\mu\in\{1,\tfrac23,\tfrac12,\tfrac25,\tfrac13\}$; from $x_0=1$, $f_\mu(x_4)=\tfrac\mu2\prod_m(1-\mu h_m)^2$. The open intervals $(1/\mu-\tfrac14,1/\mu+\tfrac14)$ around $1,\tfrac32,2,\tfrac52,3$ are disjoint, so one of them contains none of the four $h_m$; for that $\mu$, $|1-\mu h_m|=\mu|1/\mu-h_m|\ge\mu/4\ge\tfrac1{12}$ for all $m$, and $|1-\mu h_{m_0}|\ge4096/3-1$ for the large step. Hence $f_\mu(x_4)\ge\tfrac16(4093/3)^2(1/12)^6>\tfrac1{10}$. This is the Lean theorem `exterior_4096_excluded`. $\square$

## The bulk cover of the cube

The archive partitions $[0,4096]^4$ into $9{,}383$ closed boxes with dyadic corners: $5{,}679$ *bulk* boxes (denominator $8$), $3{,}592$ *Gram* boxes and $112$ *collar* boxes (denominator $256$). The bulk boxes and the $2230$ boxes they leave are the cover of [Pul26], copied unchanged; the Gram and collar boxes subdivide those $2230$ boxes. Let $q^\star=155851/5000000$; then $C_4<q^\star$. Each bulk box $[l,u]=\prod_m[l_m,u_m]$ carries one of four labels; Lemma 5 shows that the stored inequality implies $\Phi_4^{(1)}(h)\ge q^\star$ for every $h$ in the box. Write $S=\sum_mu_m$. All test functions below are $1$-smooth and convex because their derivative $g$ is nondecreasing and $1$-Lipschitz; their minimum value is $f(0)=0$; runs start at $x_0=1$.

**Lemma 5 (one-dimensional bounds).** For $h\in[l,u]\subset\mathbb{R}_{\ge0}^4$:

(a) *Quadratic.* If $1/\mu\notin[l_m,u_m]$ for every $m$ ($0<\mu\le1$), then $\Phi_4^{(1)}(h)\ge\tfrac\mu2\prod_m\min\{|1-\mu l_m|,|1-\mu u_m|\}^2$.

(b) *Huber.* $\Phi_4^{(1)}(h)\ge1/(2(1+2S))$; so the label holds when $S\le(1/(2q^\star)-1)/2$.

(c) *Overshoot at step $m$.* If $l_m>1$, then $\Phi_4^{(1)}(h)\ge(l_m-1)^2/\big(2(1+s_-)^2(1+2s_+)\big)$, where $s_-=\sum_{k<m}u_k$, $s_+=\sum_{k>m}u_k$.

(d) *Two-threshold Huber.* For $a,b>0$ let $g(x)=\min\{\max\{x,-b\},a\}$ and $f$ its primitive with $f(0)=0$. Put $I_0=[1,1]$ and, for $k=0,\dots,3$, let $I_{k+1}$ be the smallest interval containing $\{x-t\,g(x)\}$ for $x$ in the finite set $E_k=\{\text{endpoints of }I_k\}\cup(\{-b,a\}\cap I_k)$ and $t\in\{l_k,u_k\}$. Then $\Phi_4^{(1)}(h)\ge\min_{x\in I_4}f(x)$.

*Proof.* (a) The ratio of $f_\mu$ is $\tfrac\mu2\prod(1-\mu h_m)^2$; on $[l_m,u_m]$ the affine function $1-\mu h_m$ has no zero, so $|1-\mu h_m|$ is at least its smaller endpoint value.

(b) Let $s=\sum_mh_m\le S$, $\delta=1/(1+2s)$, and $f(x)=\delta|x|-\delta^2/2$ for $|x|\ge\delta$, $x^2/2$ otherwise. While $x_k\ge\delta$ the gradient is $\delta$, and $x_4=1-\delta s=(1+s)/(1+2s)\ge\delta$, so all iterates stay in $[\delta,1]$ and $f(x_4)=\delta(1-\delta s)-\delta^2/2=\delta/2=1/(2(1+2s))\ge1/(2(1+2S))$.

(c) Let $\sigma_-=\sum_{k<m}h_k\le s_-$, $\sigma_+=\sum_{k>m}h_k\le s_+$, $a=1/(1+\sigma_-)$, $b=a(h_m-1)/(1+2\sigma_+)$, and take $g,f$ as in (d). For $k\le m$, $x_k=1-a\sum_{j<k}h_j\ge1-a\sigma_-=a$, so $g(x_k)=a$ for $k<m$, and $x_m=1-a\sigma_-=a$. Then $x_{m+1}=a-h_ma=-a(h_m-1)$. For $k>m$ the iterates increase by $bh_k$ while they stay $\le-b$; indeed $x_4=-a(h_m-1)+b\sigma_+\le-b$ because $b(1+\sigma_+)\le b(1+2\sigma_+)=a(h_m-1)$. Hence $f(x_4)=b(a(h_m-1)-b\sigma_+)-b^2/2=a^2(h_m-1)^2/(2(1+2\sigma_+))=(h_m-1)^2/(2(1+\sigma_-)^2(1+2\sigma_+))$, which is increasing in $h_m>1$ and decreasing in $\sigma_\pm$, so at least the stated bound.

(d) For fixed $t$ the map $x\mapsto x-t\,g(x)$ is piecewise affine with breakpoints $-b,a$; for fixed $x$ it is affine in $t$. So on $I_k\times[l_k,u_k]$ its extreme values are attained at the points $E_k\times\{l_k,u_k\}$, and $x_{k+1}\in I_{k+1}$ whenever $x_k\in I_k$ and $h_k\in[l_k,u_k]$. By induction $x_4\in I_4$, and $f(x_4)\ge\min_{I_4}f$. $\square$

The verifiers evaluate exactly these expressions (the minimum in (d) is at the point of $I_4$ nearest to $0$, since $f$ is convex with minimum at $0$) and assert that each is at least $q^\star$. The quadratic labels use $37$ values of $\mu$ and the two-threshold labels $625$ pairs $(a,b)$ stored in the file.

## Gram boxes

**Lemma 6 (box certificate).** Let $[c-w,c+w]\subset\mathbb{R}_{\ge0}^4$ be a box. Let $Q\in\mathbb{Q}^{5\times5}$ be positive definite with $Q_{00}=1$, $U\in\mathbb{Q}^{6\times5}$ with first row $e_0^\top$, $P=UQU^\top$, $f^0\in\mathbb{Q}^6$ with $f^0_0=0$ and $\Gamma\in\mathbb{Q}^{6\times4}$ with zero first row. Write $\partial_mM_{ij}$ for the (constant) derivative of $M_{ij}(h)$ in $h_m$, $s_{ij}=f^0_i-f^0_j-\langle M_{ij}(c),P\rangle$ and $\gamma_{ijm}=\Gamma_{im}-\Gamma_{jm}-\langle\partial_mM_{ij},P\rangle$. If $f^0_5-\sum_m|\Gamma_{5m}|w_m\ge q^\star$ and $s_{ij}-\sum_m|\gamma_{ijm}|w_m\ge0$ for all $i\ne j$, then $\Phi_4^{(d)}(h)\ge q^\star$ for all $h$ in the box and $d\ge5$.

*Proof.* For $h=c+\delta$, $|\delta_m|\le w_m$, put $f=f^0+\Gamma\delta$. Since $M_{ij}$ is affine in $h$, the left side of (2.1) equals $s_{ij}+\sum_m\gamma_{ijm}\delta_m\ge0$, and $f_5\ge f^0_5-\sum_m|\Gamma_{5m}|w_m\ge q^\star$. $P\succeq0$ has rank at most $5$ and $P_{00}=Q_{00}=1$, so $(P,f)$ is a certificate at $h$ and Lemma 1 applies. $\square$

In the archive $U$ is the identity on five rows and the sixth row (index $\mathtt{piv}$) is $-v$ for a stored rational vector $v$. The verifiers check $Q\succ0$ by exact $LDL^\top$ (Python) and leading principal minors (C++), recompute every $M_{ij}$ and both inequalities, and check that the Gram boxes, the collar boxes and the bulk boxes form a partition of $[0,4096]^4$ by recursive dyadic splitting (and, in C++, also by volume). The Lean theorem `rank5_box_cert_sound` proves Lemma 6 with the interpolation step stated as the conclusion "there is a cocoercive six-point configuration".

## The collars

Fix $h^\star\in\{h_A,h_B\}$ and $\rho=5/64$. Each $h$ with $0<\|h-h^\star\|_\infty\le\rho$ is $h=h^\star+\tau\rho v$ with $\tau=\|h-h^\star\|_\infty/\rho\in(0,1]$ and $v$ in a face $F_{r\sigma}=\{v\in[-1,1]^4:v_r=\sigma\}$ of the cube, $r\in\{0,1,2,3\}$, $\sigma=\pm1$ (Lean: `collar_covered_by_8_faces`). The archive partitions each face by cubes $u+[-\alpha,\alpha]^3$ in the three free coordinates of half-width $\alpha\in\{1,2,4,8,16\}/32$; each cube $D$ defines the cone $K=\{h^\star+\tau\rho(u+\eta):\tau\in(0,1],\ \eta_r=0,\ \|\eta\|_\infty\le\alpha\}$.

Let $w$ be the vector of Lemma 2 normalized to $w_5=-1$ and $U_w\in\mathbb{Q}(\theta_4)^{6\times5}$ the matrix with rows $e_0^\top,\dots,e_4^\top,(w_0,\dots,w_4)$; then $w^\top U_w=0$ and $U_wQU_w^\top$ has rank at most $5$ and $(0,0)$ entry $Q_{00}$. For $u$ as above write $\partial_uM_{ij}=\sum_mu_m\partial_mM_{ij}$.

**Lemma 7 (cone certificate).** Let $Q_0,Q_1\in\mathbb{Q}(\theta_4)^{5\times5}$ be positive definite with $(Q_0)_{00}=(Q_1)_{00}=1$, $P_k=U_wQ_kU_w^\top$, $f^0,f^1,\varphi\in\mathbb{Q}(\theta_4)^6$ with $f^0_0=f^1_0=\varphi_0=0$, $f^0_5=C_4$, and $\Gamma\in\mathbb{Q}(\theta_4)^{6\times4}$ with zero first row and zero column $r$. Define, for each pair $i\ne j$,
$$
c_{ij}=f^0_i-f^0_j-\langle M_{ij}(h^\star),P_0\rangle,\qquad
b^{(1)}_{ij}=f^0_i-f^0_j+f^1_i-f^1_j+\varphi_i-\varphi_j-\langle M_{ij}(h^\star),P_0+P_1\rangle-\rho\langle\partial_uM_{ij},P_0\rangle,
$$
$$
b^{(2)}_{ij}=f^1_i-f^1_j-\langle M_{ij}(h^\star),P_1\rangle-\rho\langle\partial_uM_{ij},P_1\rangle,\qquad
\beta^{(k)}_{ijm}=\Gamma_{im}-\Gamma_{jm}-\rho\langle\partial_mM_{ij},P_{k-1}\rangle\ (k=1,2).
$$
If $c_{ij}\ge0$, $b^{(k)}_{ij}-\alpha\sum_{m\ne r}|\beta^{(k)}_{ijm}|\ge0$ ($k=1,2$) for all pairs, and both $f^1_5-\alpha\sum_{m\ne r}|\Gamma_{5m}|>C_4$ and $f^1_5+\varphi_5-\alpha\sum_{m\ne r}|\Gamma_{5m}|>C_4$, then $\Phi_4^{(d)}(h)>C_4$ for every $h\in K$ and $d\ge5$.

*Proof.* For $h=h^\star+\tau\rho(u+\eta)\in K$ let $Q(\tau)=(1-\tau)Q_0+\tau Q_1\succ0$, $P(\tau)=U_wQ(\tau)U_w^\top$ and $f(\tau)=(1-\tau)f^0+\tau(f^1+\Gamma\eta)+\tau(1-\tau)\varphi$. Since $M_{ij}(h)=M_{ij}(h^\star)+\tau\rho(\partial_uM_{ij}+\sum_m\eta_m\partial_mM_{ij})$, the left side of (2.1) is a quadratic polynomial in $\tau$, and expanding $1-\tau=(1-\tau)^2+\tau(1-\tau)$, $\tau=\tau(1-\tau)+\tau^2$ gives
$$
(1-\tau)^2c_{ij}+\tau(1-\tau)\Big(b^{(1)}_{ij}+\sum_{m\ne r}\beta^{(1)}_{ijm}\eta_m\Big)+\tau^2\Big(b^{(2)}_{ij}+\sum_{m\ne r}\beta^{(2)}_{ijm}\eta_m\Big)\ \ge\ 0
$$
for $\tau\in[0,1]$ and $|\eta_m|\le\alpha$. Also $f_5(\tau)-C_4=\tau\big(f^1_5+\sum_m\Gamma_{5m}\eta_m-C_4+(1-\tau)\varphi_5\big)$, and the bracket is affine in $\tau$ and positive at $\tau=0$ and $\tau=1$ by the last two hypotheses, so $f_5(\tau)>C_4$ for $\tau\in(0,1]$. So $(P(\tau),f(\tau))$ is a certificate at $h$ with $f_5>C_4$, and Lemma 1 applies. $\square$

**Lemma 8 (positive definiteness over $\mathbb{Q}(\theta_4)$).** Let $M$ be a real symmetric $5\times5$ matrix and $\underline m_{ab}\le M_{ab}\le\overline m_{ab}$ rational bounds. With $C_{ab}=(\underline m_{ab}+\overline m_{ab})/2$, $e_{ab}=(\overline m_{ab}-\underline m_{ab})/2$ and $R_a=\sum_be_{ab}$, if $C-\mathrm{diag}(R)$ is positive definite then so is $M$.

*Proof.* With $\Delta=M-C$, $|x^\top\Delta x|\le\sum_{a,b}e_{ab}|x_a||x_b|\le\sum_{a,b}e_{ab}(x_a^2+x_b^2)/2=\sum_aR_ax_a^2$, using $e_{ab}=e_{ba}$. So $x^\top Mx\ge x^\top(C-\mathrm{diag}(R))x>0$ for $x\ne0$. $\square$

**Lemma 9 (collar cover).** The stored cubes partition each of the $8$ faces, for $h_A$ ($491$ cones) and for $h_B$ ($393$ cones), and each cone satisfies the hypotheses of Lemma 7.

This is the content of the collar check in both verifiers. The matrices $Q_0$ are given as points $Q_{\mathrm{part}}+\sum_k\beta_kQ^{(k)}$ of the optimal face at $h^\star$ (a rational parametrization by exact elimination over $\mathbb{Q}(\theta_4)$ with $6$ parameters for $h_A$ and $7$ for $h_B$); entries of $\mathbb{Q}(\theta_4)$ are compared with $0$ by exact interval evaluation on the root bracket, positive definiteness is shown with Lemma 8, and the faces are checked to be partitioned by recursive splitting and by volume. The Lean theorem `bernstein_cone_cert_sound` proves Lemma 7 only in the case $\varphi=0$; $706$ of the $884$ stored cones use a nonzero $\varphi$, so for them Lemma 7 rests on the proof above (and on the pointwise recomputation in the stress file, Section \ref{sec-verif}).

## Proof of Theorem 1

Let $d\ge5$ and $h\in\mathbb{R}_{\ge0}^4\setminus\{h_A,h_B\}$. If $\max_mh_m\ge4096$, Lemmas 4 and 1 give $\Phi_4^{(d)}(h)\ge1/10>C_4$. Otherwise $h\in[0,4096]^4$. If $\|h-h^\star\|_\infty\le\rho$ for a twin $h^\star$, then $h$ lies in one of the cones of Lemma 9 and Lemma 7 gives $\Phi_4^{(d)}(h)>C_4$. If $h$ is outside both closed balls, it lies in a box of the partition that is not a collar box (collar boxes lie inside the balls, which the verifiers check in exact arithmetic); this box is a bulk box, and then Lemmas 5 and 1 give $\Phi_4^{(d)}(h)\ge q^\star>C_4$, or a Gram box, and then Lemma 6 gives the same. With Lemmas 2 and 3 this proves Theorem 1. The two balls are disjoint because $\|h_A-h_B\|_\infty>2\rho$. $\square$

The Lean theorem `theorem_a_global_optimality_assembly` proves this case analysis: from Lemma 2, Lemma 4, the lifting of Lemma 1, and four hypotheses (interpolation in $\mathbb{R}^d$, the bulk and Gram cover, and the two collar covers) it derives the upper bound at the twins and the strict lower bound at every other nonnegative schedule. The hypotheses are discharged outside Lean by the cited theorem and Computational result 1.

## Proof of Theorem 2

Let $f\in\mathcal F_1(\mathbb{R})$ with minimizer $x_\star$, $x_0\in\mathbb{R}$, and run gradient descent with $h=h_{1D}$. If $x_0=x_\star$ there is nothing to prove; replacing $f(x)$ by $f(2x_\star-x)$ we may assume $x_0>x_\star$. Let $y=(x_0-x_\star,g_1,\dots,g_5)\in\mathbb{R}^6$ with $g_k=f'(x_{k-1})$; all six nodes $z_i-x_\star$ and gradients are linear forms in $y$ with rational coefficients. Order the nodes, $z_{\pi(0)}\le\dots\le z_{\pi(5)}$; since $z_0<z_1$ only the $360$ permutations with $\pi^{-1}(0)<\pi^{-1}(1)$ occur. For adjacent nodes $a=\pi(k)$, $b=\pi(k+1)$, convexity and $1$-smoothness on $\mathbb{R}$ give $g_b-g_a\ge0$, $(z_b-z_a)-(g_b-g_a)\ge0$ and
$$
f(z_b)-f(z_a)\le g_b(z_b-z_a)-\tfrac12(g_b-g_a)^2,\qquad f(z_a)-f(z_b)\le-g_a(z_b-z_a)-\tfrac12(g_b-g_a)^2 .
$$
Together with $L_0(y)=y_0>0$ this gives linear forms $L_0,\dots,L_{10}$ with $L_0>0$, $L_a\ge0$, and telescoping the function bounds between the positions of $z_0$ and $z_5$ gives a rational symmetric matrix $Q_\pi$ with $f(x_4)-f(x_\star)\le y^\top Q_\pi y$. For $144$ permutations the archive gives integers $c_0>0$, $\alpha_a\ge0$ with $c_0L_0+\sum_a\alpha_aL_a\equiv0$, so the order cannot occur. For the other $216$ it gives integers $c>0$ and $c_{ab}\ge0$ such that $2c(U_{1D}e_0e_0^\top-Q_\pi)-\sum_{a\le b}c_{ab}(L_aL_b^\top+L_bL_a^\top)$ (with the forms scaled to integers) is positive definite; then $y^\top Q_\pi y\le U_{1D}y_0^2$. No interpolation theorem is used. The Lean theorem `theorem_b_1d_separation` proves Theorem 2 from these data inside the kernel (division-free Schur complements for positive definiteness, and a proof that the $360$ listed permutations are all permutations with $\pi^{-1}(0)<\pi^{-1}(1)$). Its formal statement says that there exist a positive schedule and a constant $U<C_4$ with the property; the proof uses $h_{1D}$ and $U_{1D}$, which are definitions in the Lean files. $\square$

# Verification {#sec-verif}

All runs below were on one core of an Apple M5 Max from a fresh unzip of the archive; logs are in `logs/`.

The checks, run from `verify/` (times on the development machine):

- Python verifier (exact rationals, standard library): `python3 verify_global_py.py`, 53 s; last line contains `COMPLETE EXACT VERIFICATION SUCCEEDED`.
- C++20 verifier (exact integers): `clang++ -O2 -std=c++20 verify_global_cpp.cpp -o v`, then `./v ../certificates`, 56 s; last line contains `COMPLETE EXACT VERIFICATION SUCCEEDED`.
- Stress tests: `python3 stress.py`, 98 s; last line `stress: all checks passed`.
- Lean (in `lean/`): `lake build ObsfN4Global`, then `lake env lean ObsfN4Global.lean`, 128 s for the five project modules with Mathlib prebuilt.

Neither verifier reads stored margins or flags: every matrix $M_{ij}$, Gram matrix, Bernstein coefficient, interval enclosure, factorization and partition is recomputed from the integer data. Each runs twelve built-in corrupted inputs (perturbed dual weight, missing order cell, enlarged $U_{1D}$, corrupted Farkas weight or multiplier, missing box, collar box moved outside its ball, $Q_{00}\ne1$, corrupted box values, missing cone, corrupted face parameters, negated cone slope) and rejects all twelve. The Python programs refuse to run under `python -O`.

The stress file (independent of both verifiers) isolates $\theta_4$ by bisection, checks $U_{1D}<C_4<q^\star$ and the disjointness of the balls, evaluates the bound of Lemma 4 at $1516$ schedules with a step $\ge4096$ (including boundary cases), and at $5,200$ schedules in $[0,4096]^4$ (uniform, concentrated in $[0,8]^4$, near and on the collar spheres, and on box corners and faces) finds the containing boxes and recomputes the bound at the point: by running gradient descent exactly on the test function of Lemma 5 (the Huber and overshoot functions with the parameters of the proof), or by rebuilding the Gram certificate and checking all $30$ inequalities (2.1) at the point. At 90 points $h^\star+\tau\rho(u+\eta)$ of randomly chosen cones ($\tau$ down to $10^{-6}$, $\eta$ also on the faces of its cube) it rebuilds the cone certificate of Lemma 7, including the term $\varphi$, in exact arithmetic over $\mathbb{Q}(\theta_4)$, checks $Q_0,Q_1\succ0$ with Lemma 8, and checks that all $30$ inequalities (2.1) hold strictly and that the value exceeds $C_4$. The smallest margins above $q^\star$ were $8.0\cdot10^{-5}$ (bulk) and $2.0\cdot10^{-6}$ (Gram). It evaluates $3,000$ random piecewise-quadratic functions in $\mathcal F_1(\mathbb{R})$ at $h_{1D}$ (largest ratio $0.0311683984\le U_{1D}$), computes the performance-estimation semidefinite program numerically (floating point, a sanity check only) at the twins (value $C_4$ to $10^{-8}$) and at $240$ other schedules (all above $C_4$), and confirms that the C++ verifier rejects four corrupted certificate files.

**Lean.** The Lean project (`lean/`, Lean 4.34.1, Mathlib commit `d13f23b7`) has five modules and no `sorry`, `admit`, `native_decide` or added axioms. The audit file prints the axioms of $12$ theorems (the twin upper bounds, the root bracket and the two comparisons $U_{1D}<C_4<q^\star$, Lemma 4, Theorem 2, the soundness of Gram boxes and cones, the face cover, the lifting of Lemma 1, and the assembly of Theorem 1; names in `logs/lean_axioms.log`); each depends only on `propext`, `Classical.choice` and `Quot.sound`. Changing one multiplier of the Theorem 2 data makes the build fail (`logs/lean_mutation.log`). All $195$ theorems of the project were exported and replayed through the Lean 4.37.0 kernel and the independent checkers nanoda, con-ron and con-leche, which accepted them (the checker lean4lean could not load a library of the older version).

**What is checked where.** Table 2 lists, for each step of the argument, whether it is checked in the Lean kernel, by the two programs, or on paper.

| Statement | Lean kernel | Two exact programs | Paper |
|---|---|---|---|
| Lemma 2 (twin upper bound) | yes | yes | proof from the certificate |
| Lemma 4 (exterior) | yes | stress file only | yes |
| Lemma 5 (bulk bounds) | 1-smoothness of the test functions only | the stored inequalities, every box | yes |
| Lemma 6 (box soundness) | yes, up to interpolation | not applicable | yes |
| Lemma 7 (cone soundness) | only the case $\varphi=0$ | stress file recomputes cones pointwise | yes |
| Gram and collar certificates, partition | no | yes | not applicable |
| Lemma 1 (interpolation) | stated as a hypothesis | assumed | [THG17, Theorem 4] |
| Theorem 1 (assembly) | yes, from the hypotheses above | not applicable | yes |
| Theorem 2 | yes, no hypotheses | yes | yes |

Table: Which part of the argument is checked by which means.

# Scope and limits {#sec-scope}

- Theorem 1 is about nonnegative schedules. The conjecture of [GSW25] minimizes over all of $\mathbb{R}^4$; a schedule with a negative step and worst case at most $C_4$ is not excluded here, so Corollary 1 is the nonnegative case only. Lemma 4 itself needs no sign condition.
- Theorem 1 is for $d\ge5$ (our certificates have rank at most $5$). For $d=1$ Theorem 2 shows that the minimum is smaller; $d=2,3,4$ are open here. An unrefereed Zenodo preprint [Ano26, Theorem 6] states that for steps in $(0,2]$ some worst case is attained in dimension at most $N$; it does not apply here, since $h_A$ and $h_B$ have a step $h_{A,2}\approx3.005>2$, so it does not give $d=4$ for Theorem 1. Lengths $N\ne4$ are not treated.
- The finite certificate collections are checked by the two programs, not in Lean, and the interpolation theorem [THG17, Theorem 4] is cited, not formalized. Lemma 5 is proved on paper; Lean checks only that the quadratic and clamped test functions are $1$-smooth and convex.
- The correspondence between the data formats read by the programs and the matrices of Lemmas 6 and 7 is written out in the verifier sources; it would benefit from checking by a specialist in performance estimation.
- Sources read: Conjecture 1, Definitions 4 and 6, Theorems 1 and 3, Section 2.3 and the table of Section 3.2.2 in [GSW25] (arXiv:2410.16249v2, source files); Theorem 4 and its corollary in [THG17] (arXiv:1502.05666v6, source files); Theorem 1.1 of [AP24] (arXiv:2309.16530v1); Theorem 6 of [Ano26] (PDF of version 0.1.0-candidate); [Pul26]. For [DT14], [DVR24], [JH26], [YL26], [MC26] and [JCY26] we used the abstracts and, for [DVR24], the description in [GSW25].
- Provenance: the files `obsf_exact_gram_certificates.json` and `obsf_n4_compact_cover.json` are byte-identical to the files of the same names in the archive of [Pul26] (CC BY 4.0, same author; their internal schema tags are kept unchanged so that the checksums match). All other files are new.

# AI disclosure

Text and code were produced with substantial help from AI systems; the author directed the work.

# References

- [Ano26] Anonymous, Short gradient-descent schedules: the exact worst case of two steps, the order of the steps, and the dimension of worst cases, version 0.1.0-candidate, Zenodo (20 December 2026), doi:10.5281/zenodo.25459838. Not refereed.
- [AP24] J. M. Altschuler and P. A. Parrilo, Acceleration by stepsize hedging: Silver Stepsize Schedule for smooth convex optimization, Mathematical Programming 213(1–2), 1105–1118 (2025; published online 2024), doi:10.1007/s10107-024-02164-2; arXiv:2309.16530v1. Theorem numbers refer to the arXiv version.
- [DT14] Y. Drori and M. Teboulle, Performance of first-order methods for smooth convex minimization: a novel approach, Mathematical Programming 145, 451–482 (2014), doi:10.1007/s10107-013-0653-0.
- [DVR24] S. Das Gupta, B. P. G. Van Parys and E. K. Ryu, Branch-and-bound performance estimation programming: a unified methodology for constructing optimal optimization methods, Mathematical Programming 204, 567–639 (2024), doi:10.1007/s10107-023-01973-1.
- [GSW25] B. Grimmer, K. Shu and A. L. Wang, Composing optimized stepsize schedules for gradient descent, arXiv:2410.16249v2 (15 September 2025). Theorem, conjecture and section numbers refer to this version.
- [JCY26] M. Jung, H. Cho and C. Yun, Stronger lower bounds for (non-)anytime acceleration of gradient descent, arXiv:2609.04032v2 (2026). Not refereed.
- [JH26] Y. Jeong and Y. Hong, Silver rate is sharp for gradient descent, arXiv:2611.30100v2 (2026). Not refereed.
- [MC26] J. Ma and Y. Chen, A lower bound for stepsize-based acceleration of gradient descent, arXiv:2608.10418v1 (2026). Not refereed.
- [Pul26] A. R. Pullagurla, Strict local optimality of the Grimmer–Shu–Wang stepsize schedules for gradient descent with N = 3, 4, 5 steps: a computer-assisted proof, Zenodo preprint (2026), doi:10.5281/zenodo.24586801.
- [THG17] A. B. Taylor, J. M. Hendrickx and F. Glineur, Smooth strongly convex interpolation and exact worst-case performance of first-order methods, Mathematical Programming 161, 307–345 (2017), doi:10.1007/s10107-016-1009-3; arXiv:1502.05666v6. Theorem numbers refer to the arXiv version.
- [YL26] Y. Ye and K. Liu, Silver rate is (almost) optimal for gradient descent, arXiv:2609.09152v3 (2026). Not refereed.
