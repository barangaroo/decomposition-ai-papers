**Abstract.** Run $N$ steps of gradient descent $x_{k+1}=x_k-h_k\nabla f(x_k)$, with step sizes $h=(h_0,\dots,h_{N-1})$ fixed in advance, on a convex function $f$ on $\mathbb{R}^d$ whose gradient is $1$-Lipschitz. Let $\Psi_N^{(d)}(h)$ be the worst case of $\|\nabla f(x_N)\|^2/\big(2(f(x_0)-\min f)\big)$. Grimmer, Shu and Wang build schedules for this criterion by joining shorter ones, starting from the empty schedule, and conjecture that every optimal schedule is of this kind. Consider the best schedules of their family for each length, that is, those with the smallest worst case. We prove, with computer assistance, that for $1\le N\le25$ and $d\ge N+1$ each of them is a strict local minimizer of $\Psi_N^{(d)}$: every other schedule close enough to it has a larger worst case, by an amount at least proportional to the distance. For $N\le5$ this follows from an earlier result on global minimizers; for $6\le N\le25$ we know of no earlier proof. The statement is local, so the conjecture stays open for $N\ge6$. The proof has two parts. A criterion, valid for every $N$, reduces the claim for one schedule to finitely many strict inequalities and a rank condition. Two programs then check these conditions in ball arithmetic for all $251$ schedules concerned. Preprint, not peer reviewed.

# Introduction and prior work {#sec-intro}

Let $\mathcal F(\mathbb{R}^d)$ be the set of convex differentiable functions $f:\mathbb{R}^d\to\mathbb{R}$ with $\|\nabla f(x)-\nabla f(y)\|\le\|x-y\|$ that attain their minimum. For $h\in\mathbb{R}^N$ gradient descent computes $x_{k+1}=x_k-h_k\nabla f(x_k)$, $k=0,\dots,N-1$. Put
$$
\Psi_N^{(d)}(h)=\sup\Big\{\frac{\|\nabla f(x_N)\|^2}{2\,(f(x_0)-\min f)}:\ f\in\mathcal F(\mathbb{R}^d),\ x_0\in\mathbb{R}^d,\ f(x_0)>\min f\Big\}.
$$
Which $h$ makes this worst case smallest? Drori and Teboulle introduced the performance-estimation approach to such questions [DT14], and Taylor, Hendrickx and Glineur showed that finitely many points, gradients and values extend to a smooth convex function exactly when certain pairwise inequalities hold [THG17, Theorem 4]. For fixed $h$ and large $d$ the worst case is then the value of a semidefinite program. The choice of $h$ is a nonconvex problem, so a schedule that looks optimal may be only locally optimal, and a schedule from an explicit construction need not even be that.

Grimmer, Shu and Wang [GSW25], and Zhang and Jiang [ZJ26], construct schedules for every $N$ by joining shorter ones and prove their worst-case values. Grimmer, Shu and Wang call a schedule basic if their joins build it from the empty schedule. Their optimal basic $g$-composable schedules (OBS-G) are the best basic ones for the final gradient; dynamic programming finds them [GSW25, Section 4]. They conjecture that for each $N$ every minimax optimal schedule for the final gradient is basic and $g$-composable [GSW25, Conjecture 2]. If this holds and an optimal schedule exists, the optimal schedules are exactly the best basic ones. For $N\le5$ and $d\ge N+1$ the conjecture is proved in [Pul26d]; for $N\le2$ and nonnegative steps an earlier proof is due to Agrawal [Agr26, Theorem 4(i)].

If the best basic schedules are optimal, then no small change of the steps improves them. We prove this last statement for $N\le25$, in a strict form. For the other standard criterion, the objective gap $f(x_N)-\min f$ given $\|x_0-x_\star\|$, strict local optimality of the corresponding schedules was proved in [Pul26a] for $N=3,4,5$, with explicit neighbourhoods. Global results for that criterion followed for $N=4$ among nonnegative steps [Pul26b] and for $N=4,5$ among all real steps [Pul26c]. The proof in [Pul26a] used stored certificates for each cone of directions. The present criterion needs one test function for each schedule and uses the exact multipliers that come with the construction of [GSW25].

| Source | Steps | Statement on the final gradient | Status |
|----------------------|--------|--------------------------------------|----------------|
| Zhang–Jiang [ZJ26], Grimmer–Shu–Wang [GSW25] | all $N$ | constructed schedules with their worst case; [GSW25] conjectures that all optimal schedules are of this kind | worst case proved |
| Agrawal [Agr26, Theorem 4(i)] | $N\le2$ | the constructed schedule is the only global minimizer among $h\ge0$ | proof, not refereed |
| [Pul26d, Theorem 1] | $N\le5$ | all global minimizers among $h\in\mathbb{R}^N$, $d\ge N+1$ | computer-assisted, not refereed |
| This note, Theorem 1 | $N\le25$ | every best basic schedule is a strict local minimizer, $d\ge N+1$ | computer-assisted |

Table: Results on fixed step sizes of gradient descent for a small final gradient, given $f(x_0)-\min f$.

For the objective gap, Das Gupta, Van Parys and Ryu computed schedules for $N\le25$ by numerical branch and bound and report them as globally optimal [DVR24, Table 12 and the text after it]. Grimmer, Shu and Wang match them with basic schedules [GSW25, Section 3.2.2]. Zhang and Jiang showed that their own schedules are better for several $N$, among them $N=6,8,9$ with $0.039086$, $0.027869$ and $0.024182$ against $0.040197$, $0.028109$ and $0.024565$. They noted that the numerical schedules may not be optimal, and conjectured that theirs are, for the objective gap [ZJ26, Section 6.1 and Table 2]. Their values agree with Table 2 below. Reversing a basic schedule keeps the rate and exchanges the two criteria [GSW25, Proposition 3]. We found no earlier proof of Theorem 1 for $N\ge6$ (arXiv, Zenodo, GitHub, OpenAlex and Semantic Scholar through fallback indexes, zbMATH Open, web; searched 30 December 2026, log in the archive). This is not a claim of priority.

```{=latex}
\par\medskip\noindent\begin{minipage}{\linewidth}\centering
\includegraphics[width=\linewidth]{figure1.pdf}
\captionof{figure}{Left: one of the four best basic schedules with $25$ steps; $h_k$ is the size of step $k$, on a logarithmic scale. Right: for each $N$, the smallest certified value $t$ in the first program over all best basic schedules (Section \ref{sec-verif}). Theorem 1 for length $N$ needs $t>Nd$, where the error term $d$ is at most $4\cdot10^{-9}$. Both panels are drawn from the output of the programs.}
\end{minipage}\par\medskip
```

# The schedules and the result {#sec-results}

We recall the joins of [GSW25]. All schedules in this section have positive steps. The empty schedule $[\,]$ has $s$-rate $1$ and $g$-rate $1$.

- *$s$-join* [GSW25, Definition 6]. If $a$ and $b$ have $s$-rates $\alpha$ and $\beta$, then $a\bowtie b=[a,\mu,b]$ with $\mu=1+\big(\sqrt{\alpha^2+6\alpha\beta+\beta^2}-\alpha-\beta\big)/(2\alpha\beta)$. Its $s$-rate is $1/(1+\sum_ih_i)$, the sum being over all its steps.
- *$g$-join* [GSW25, Definition 5]. If $b$ has $g$-rate $\beta$ and $a$ has $s$-rate $\alpha$, then $b\lhd a=[b,\mu,a]$ with $\mu=1+\big(\sqrt{\alpha^2+8\alpha\beta}-\alpha\big)/(4\alpha\beta)$. Its $g$-rate is $1/(1+2\sum_ih_i)$.

*Basic $s$-schedules* are $[\,]$ and all $a\bowtie b$ with basic $s$-schedules $a,b$. *Basic $g$-schedules* are $[\,]$ and all $b\lhd a$ with a basic $g$-schedule $b$ and a basic $s$-schedule $a$; these are the basic $g$-composable schedules of [GSW25]. A basic $g$-schedule $h$ with $g$-rate $\eta$ has $\Psi_N^{(d)}(h)=\eta$ for every $d\ge1$ [GSW25, Theorem 2 and Lemma 2]. So the best ones of length $N$ are those with the largest sum of steps. We call them the *best basic schedules* of length $N$.

**Theorem 1.** Let $1\le N\le25$ and let $h$ be a best basic schedule of length $N$. There are $\kappa,\varepsilon>0$ such that for every $d\ge N+1$ and every $h'\in\mathbb{R}^N$ with $\|h'-h\|<\varepsilon$
$$
\Psi_N^{(d)}(h')\ \ge\ \big(1+\kappa\|h'-h\|\big)\,\Psi_N^{(d)}(h).
$$

In particular $h$ is a strict local minimizer of $\Psi_N^{(d)}$. The constants depend on $h$ only. We do not give $\varepsilon$. Table 2 lists the number of schedules treated and their worst case; all maximizers of the sum are among them (Section \ref{sec-verif}).

| $N$ | Number | Worst case | $t$ | $N$ | Number | Worst case | $t$ |
|---:|----:|--------:|-------:|---:|----:|--------:|-------:|
| $1$ | $1$ | $0.25000000$ | $0.4950$ | $14$ | $8$ | $0.01409826$ | $0.0119$ |
| $2$ | $1$ | $0.13189195$ | $0.1289$ | $15$ | $28$ | $0.01295862$ | $0.0104$ |
| $3$ | $1$ | $0.08578644$ | $0.1021$ | $16$ | $48$ | $0.01196940$ | $0.0097$ |
| $4$ | $2$ | $0.06233956$ | $0.0439$ | $17$ | $38$ | $0.01110379$ | $0.0080$ |
| $5$ | $1$ | $0.04814138$ | $0.0552$ | $18$ | $48$ | $0.01034247$ | $0.0087$ |
| $6$ | $1$ | $0.03908606$ | $0.0486$ | $19$ | $28$ | $0.00966722$ | $0.0082$ |
| $7$ | $4$ | $0.03266228$ | $0.0250$ | $20$ | $8$ | $0.00906496$ | $0.0078$ |
| $8$ | $6$ | $0.02786872$ | $0.0196$ | $21$ | $1$ | $0.00852489$ | $0.0095$ |
| $9$ | $4$ | $0.02418158$ | $0.0194$ | $22$ | $1$ | $0.00804220$ | $0.0095$ |
| $10$ | $4$ | $0.02124451$ | $0.0177$ | $23$ | $4$ | $0.00761278$ | $0.0082$ |
| $11$ | $1$ | $0.01886886$ | $0.0227$ | $24$ | $6$ | $0.00722459$ | $0.0068$ |
| $12$ | $2$ | $0.01698567$ | $0.0158$ | $25$ | $4$ | $0.00687219$ | $0.0074$ |
| $13$ | $1$ | $0.01542198$ | $0.0200$ |  | | |  |

Table: The schedules of Theorem 1. "Number" counts the schedules treated for each $N$; "worst case" is $\eta$, rounded to eight decimals; "$t$" is the smallest certified value over these schedules, rounded to four decimals (Section \ref{sec-verif}).

Not every basic schedule passes the test. For $N=1,\dots,5$ the criterion below holds for $1$, $2$, $4$, $9$ and $22$ of the $1$, $2$, $5$, $14$ and $42$ basic $g$-schedules. The one that fails for $N=3$ is $([\,]\lhd([\,]\bowtie[\,]))\lhd[\,]\approx(1.8768,1.4142,1.8218)$. A failure of our test does not prove that a schedule is not a local minimizer.

| Step | Statement | Used in |
|---------------|------------------------------------------|----------------------|
| Lemma 2 | finitely many inequalities give a function, hence a lower bound for $\Psi_N^{(d)}$ | Proposition 4 |
| Lemma 3 | at a basic $g$-schedule, $\eta f_0-\frac12P_{NN}$ is a positive combination of the inequalities | Proposition 4 |
| Proposition 4 | criterion for one schedule, any $N$ | Theorem 1 |
| Corollary 5 | a form of the criterion with one point | Theorem 1, second program |
| Section \ref{sec-verif} | the criterion holds for each best basic schedule, $N\le25$ | Theorem 1 |

Table: Map of the proof.

# The criterion {#sec-proofs}

Fix $N$. Let $P$ be a real symmetric $(N+1)\times(N+1)$ matrix with rows and columns $0,\dots,N$, and $f\in\mathbb{R}^{N+1}$; write $z=(P,f)$. Think of $P_{ij}=\langle g_i,g_j\rangle$ with $g_i=\nabla f(x_i)$ and of $f_i=f(x_i)-\min f$. As $x_i-x_j=\sum_{m=i}^{j-1}h_mg_m$ for $i<j$, put, for $i\ne j$,
$$
s_{ij}(h;z)=f_i-f_j-\langle g_j,x_i-x_j\rangle-\tfrac12\|g_i-g_j\|^2,\qquad s_{i\star}(z)=f_i-\tfrac12\|g_i\|^2, \tag{1}
$$
written out in the entries of $P$. These are linear in $z$ for fixed $h$ and affine in $h$ for fixed $z$, and $\partial s_{ij}/\partial h_m$ is linear in $P$ and does not depend on $h$.

**Lemma 2.** Let $h\in\mathbb{R}^N$ and let $P$ be positive semidefinite, $f_0>0$, $s_{ij}(h;z)\ge0$ for all $i\ne j$, $s_{i\star}(z)\ge0$ for all $i$, and $s_{N\star}(z)=0$. Then $\Psi_N^{(d)}(h)\ge P_{NN}/(2f_0)$ for every $d\ge N+1$.

*Proof.* Choose $g_0,\dots,g_N\in\mathbb{R}^d$ with Gram matrix $P$, put $x_0=0$, $x_{k+1}=x_k-h_kg_k$, and add the point $x_\star=x_N-g_N$ with gradient $0$ and value $0$. By [THG17, Theorem 4 with $\mu=0$, $L=1$] there is a function in $\mathcal F(\mathbb{R}^d)$ with these points, gradients and values if $f_i-f_j-\langle g_j,x_i-x_j\rangle-\frac12\|g_i-g_j\|^2\ge0$ for all ordered pairs, including those with $\star$. For $i,j\le N$ this is $s_{ij}\ge0$. For $(i,\star)$ it is $s_{i\star}\ge0$. For $(\star,i)$ it reads $\langle g_i,x_i-x_N+g_N\rangle\ge f_i+\frac12\|g_i\|^2$. For $i=N$ this is an equality, because $f_N=\frac12\|g_N\|^2$. For $i<N$, the inequality $s_{Ni}\ge0$ says $\langle g_i,x_i-x_N\rangle\ge f_i-f_N+\frac12\|g_N\|^2+\frac12\|g_i\|^2-\langle g_i,g_N\rangle$, which is the same by $f_N=\frac12\|g_N\|^2$. The function has gradient $0$ at $x_\star$, so its minimum is $0$. Gradient descent from $x_0$ with steps $h$ visits $x_0,\dots,x_N$, and the quotient in the definition of $\Psi_N^{(d)}$ is $P_{NN}/(2f_0)$. $\square$

**Lemma 3** (after Grimmer, Shu and Wang). Let $h$ be a basic $g$-schedule of length $N\ge1$ with $g$-rate $\eta$. There are a set $J$ of pairs $(i,j)$, $i\neq j$, and $(N,\star)$, and numbers $\lambda_p>0$, $p\in J$, such that
$$
\eta f_0-\tfrac12P_{NN}=\sum_{p\in J}\lambda_p\,s_p(h;z)\qquad\text{for all }z=(P,f). \tag{2}
$$

*Proof.* In [GSW25] the composition theorems for the two joins are proved by writing the inequality of the joined schedule as a sum, with positive weights, of the inequalities of the two parts and of terms $Q_{ij}=2s_{ij}$; see equations (25)–(28) there for the $g$-join and (29)–(32) for the $s$-join. These are identities in the entries of $P$ and $f$, and for the empty schedule both sides are zero. So by induction the inequalities of [GSW25, Propositions 5 and 6] hold as identities. For a basic $g$-schedule with $g$-rate $\eta$ and last point $N$,
$$
\eta(f_0-f_N)-\tfrac{1-\eta}2\|g_N\|^2=\sum_{(i,j)}\Lambda_{ij}\,s_{ij},
$$
and for a basic $s$-schedule $a$ with $s$-rate $\alpha$ and last point $n$,
$$
\sum_{i<n}a_i\big(2(f_i-f_n)+\|g_i\|^2+2\langle g_i,x_0-x_i\rangle\big)-\|x_n-x_0\|^2-\tfrac{1-\alpha}{\alpha^2}\|g_n\|^2=\sum_{(i,j)}\Lambda_{ij}\,Q_{ij}.
$$
So $\Lambda$ consists of weights on $s_{ij}$ for $g$-schedules and of weights on $Q_{ij}=2s_{ij}$ for $s$-schedules. Adding $\eta s_{N\star}$ to the first identity gives (2). The multipliers follow the recursion of the schedule. Write $\Lambda^a,\Lambda^b$ for the multipliers of the parts, moved to the positions of the parts in the joined schedule, $e$ for the last point of the first part and $N'$ for the last point of the second.

- For $a\bowtie b$ let $\sigma=\frac{\beta+\alpha\beta(\mu-1)}{\alpha-\alpha\beta(\mu-1)}$. The multipliers are $\Lambda^a+(1+2\sigma)\Lambda^b$, plus $\sigma b_i$ on $(e,i)$ and on $(N',i)$ for each point $i\ne N'$ of $b$, where $b_i$ is the step taken there, plus $\sigma$ on $(e,N')$ and $\sigma(\mu-1)$ on $(N',e)$.
- For $b\lhd a$ with $g$-rate $\eta$ they are $\frac\eta\beta\Lambda^b+\alpha^2\Lambda^a$, plus $\frac12\alpha^2a_i$ on $(e,i)$ and on $(N',i)$ for each point $i\ne N'$ of $a$, plus $\frac12\alpha^2$ on $(e,N')$ and $\frac\alpha2-\eta$ on $(N',e)$.

They are positive. For the $s$-join, $y=\mu-1>0$ is a root of $\alpha\beta y^2+(\alpha+\beta)y=1$, so $\beta y<1$ and $\sigma>0$. For the $g$-join, $y=\mu-1>0$ and $\eta=1/(\frac1\beta+2y+\frac2\alpha)<\frac\alpha2$. $\square$

The second program also checks (2) for each schedule of Theorem 1, coefficient by coefficient, up to an error below $10^{-40}$. The first program does not check (2); it computes the multipliers from the recursion above.

For $p\in J$ and $m=0,\dots,N-1$ let $u(z)\in\mathbb{R}^N$ be the vector with entries $u_m(z)=\eta^{-1}\sum_{p\in J}\lambda_p\,\partial s_p/\partial h_m(z)$. It is linear in $z$.

**Proposition 4.** Let $h$ be a basic $g$-schedule of length $N\ge1$, with $\eta$, $J$, $\lambda$ as in Lemma 3. Suppose that

(a) the linear forms $s_p(h;\cdot)$, $p\in J$, and $z\mapsto f_0$ are linearly independent;

(b) there are $z_k=(P_k,f_k)$, $k=1,\dots,K$, with $P_k$ positive definite, $f_0=1$, $s_p(h;z_k)=0$ for $p\in J$, and $s_p(h;z_k)>0$ for all other pairs $p$;

(c) $0$ is an interior point of the convex hull of $u(z_1),\dots,u(z_K)$ in $\mathbb{R}^N$.

Then there are $\kappa,\varepsilon>0$ with $\Psi_N^{(d)}(h')\ge\big(1+\kappa\|h'-h\|\big)\Psi_N^{(d)}(h)$ for all $d\ge N+1$ and all $h'\in\mathbb{R}^N$ with $\|h'-h\|<\varepsilon$.

*Proof.* Consider the linear system $s_p(h';z)=0$ $(p\in J)$, $f_0=1$ for $z$. By (a) its matrix at $h'=h$ has an invertible square block of full row size, and the block stays invertible for $h'$ near $h$. Give the other coordinates of $z$ their values in $z_k$ and compute the block coordinates from the system. This gives a solution $z_k(h')$ that depends continuously on $h'$, with $z_k(h)=z_k$. For $h'$ near $h$ its matrix is still positive definite and $s_p(h';z_k(h'))>0$ for $p\notin J$. As $(N,\star)\in J$, Lemma 2 gives $\Psi_N^{(d)}(h')\ge\frac12P_{NN}(z_k(h'))$.

Let $\delta=h'-h$. For $p\in J$, $s_p$ is affine in $h$, so $0=s_p(h';z_k(h'))=s_p(h;z_k(h'))+\sum_m\delta_m\,\partial s_p/\partial h_m(z_k(h'))$. Insert this into (2) at $z=z_k(h')$, where $f_0=1$:
$$
\tfrac12P_{NN}(z_k(h'))=\eta-\sum_{p\in J}\lambda_p\,s_p(h;z_k(h'))=\eta\,\big(1+\langle\delta,u(z_k(h'))\rangle\big). \tag{3}
$$
By (c) there is $\kappa>0$ with $\max_k\langle\delta,u(z_k)\rangle\ge2\kappa\|\delta\|$ for all $\delta$. Since $u(z_k(h'))\to u(z_k)$ as $h'\to h$, for $\delta$ small enough $\max_k\langle\delta,u(z_k(h'))\rangle\ge\kappa\|\delta\|$. So $\Psi_N^{(d)}(h')\ge\eta(1+\kappa\|\delta\|)$, and $\eta=\Psi_N^{(d)}(h)$. $\square$

**Corollary 5** (one point is enough). Suppose there is one $z_0=(P_0,f)$ with the properties in (b) and $u(z_0)=0$, and that the forms $s_p(h;\cdot)$ $(p\in J)$, $f_0$ and the $N$ components of $u$ are linearly independent. Then (a), (b) and (c) hold. Indeed (a) is clear. By independence there are $w_m$ with $s_p(h;w_m)=0$ for $p\in J$, $f_0(w_m)=0$ and $u(w_m)$ equal to the $m$-th unit vector. For small $\tau>0$ the $2N$ points $z_0\pm\tau w_m$ satisfy (b), and their vectors $\pm\tau$ times the unit vectors have $0$ in the interior of their convex hull.

# Verification and proof of Theorem 1 {#sec-verif}

**All best schedules are treated.** Put $A=1/\alpha$, $B=1/\beta$. In terms of the inverse rates the joins are $(A,B)\mapsto\frac12\big(A+B+\sqrt{A^2+6AB+B^2}\big)$ for the $s$-join and $(B,A)\mapsto2A+\frac12\big(B+\sqrt{B^2+8AB}\big)$ for the $g$-join. Both increase strictly in both arguments, so the parts of a best basic schedule are best for their lengths: basic $s$-schedules with the largest sum and basic $g$-schedules with the largest sum. The best schedules can therefore be built up length by length. The second program does this in ball arithmetic. It drops a split only when its value is proved smaller than another value for the same length, so every maximizer is kept. The first program uses floating-point numbers and keeps all splits within a relative $10^{-11}$ of the largest value. Both give the same $251$ schedules for $N=1,\dots,25$. In case some ties are not exact, the list contains further schedules, and the conclusion is proved for these too.

**First program** (`first.py`). For each schedule it computes $h$, $\eta$, $\lambda$ in ball arithmetic with 80 digits (Arb, through python-flint). A floating-point semidefinite solver proposes $2N$ points aimed at $u=\pm t e_m$. From each proposal only the coordinates outside a square block are kept, as exact numbers; the others are computed from the linear system in (b) in ball arithmetic. This succeeds only if the block is proved invertible, which gives (a). The strict inequalities in (b) are checked, and $P\succ0$ by elimination with positive pivots. Finally $u$ is computed at the $2N$ points. If the entries aimed at are at least $t$ in absolute value with the right sign, and all others at most $d$, then for every $v\in\mathbb{R}^N$ some point has $\langle v,u\rangle\ge(t/N-d)\|v\|_1$: take $m$ with $|v_m|$ largest and the point aimed at $\operatorname{sign}(v_m)e_m$. So $t>Nd$ gives (c). In the runs $d\le$ $4\cdot10^{-9}$; $t$ is in Table 2.

**Second program** (`second.py`). An AI agent that had not seen the first program wrote it from a draft of Section \ref{sec-proofs}; it was later changed to read stored points. It uses Corollary 5: one stored point for each schedule, the linear system extended by $u=0$, no solver. It has its own formulas for the forms (1), its own recursion for the multipliers, and it checks (2).

*Proof of Theorem 1.* For every best basic schedule with $1\le N\le25$ the programs check the hypotheses of Proposition 4, the second one through Corollary 5. $\square$

Run from `verify/` in a fresh unzip of the archive (times on an Apple M5 Max; logs in `logs/`):

- `python3 first.py`: 226 s with four worker processes. Last line `FIRST VERIFIER: all 251 schedules pass`.
- `python3 second.py`: 13 s. Last line `SECOND VERIFIER: all 251 schedules pass`.
- `python3 stress.py`: 8 s. Last line `stress: all checks passed`.

The stress file compares the two programs (same schedules, same multipliers), checks (2) with the formulas of the first program for all $196$ basic $g$-schedules with at most six steps, and compares the enumeration with an exhaustive one for $N\le7$. It changes one multiplier by a relative $10^{-20}$, one step by $10^{-12}$, or the stored points, and each change is detected. It also tests the conclusion itself: at 88 random schedules $h'$ near best ones it computes $z_k(h')$ in ball arithmetic, confirms a worst case above $\eta(1+\kappa\|h'-h\|_1)$ with $\kappa=t/(2N)$, then rebuilds the function data, runs the method and evaluates all interpolation inequalities in floating point. All programs refuse to run under `python -O`. The programs share the software library for ball arithmetic and the formulas of Section \ref{sec-results}, so they are not independent in every respect.

# Scope and limits {#sec-scope}

- The theorem compares a best basic schedule with nearby schedules only. It does not show that these schedules are global minimizers for $N\ge6$, and it gives no radius $\varepsilon$.
- Proposition 4 holds for every $N$, but its hypotheses are checked only for $N\le25$. We have no proof that they hold for all $N$.
- For $d\le N$ nothing is claimed, because the test functions use $N+1$ linearly independent gradients.
- The interpolation theorem [THG17, Theorem 4] and the composition theory of [GSW25] are cited. The correctness of the ball arithmetic library is assumed.
- Nothing here is formalized in a proof assistant. The proofs and programs were reviewed by AI referees only; there has been no human peer review.
- Sources read: in [GSW25] (arXiv:2410.16249v2) Sections 2 to 4, Propositions 5 and 6 and the proofs of Theorems 2 and 3; in [THG17] (arXiv:1502.05666v6) Theorem 4; in [ZJ26] (arXiv:2410.12395v2) Sections 5 and 6; in [Agr26] Theorem 4; in [DVR24] (arXiv:2203.07305v5) Table 12 and its discussion; [Pul26a], [Pul26b], [Pul26c] and [Pul26d]. For [DT14] we used the abstract.

# AI disclosure

Text and code were produced with substantial help from AI systems; the author directed the work.

# References

- [Agr26] S. Agrawal, The Zhang–Jiang stepsize schedules for strongly convex functions are not optimal, Zenodo preprint (24 December 2026), doi:10.5281/zenodo.25598403. Not refereed.
- [DT14] Y. Drori and M. Teboulle, Performance of first-order methods for smooth convex minimization: a novel approach, Mathematical Programming 145, 451–482 (2014), doi:10.1007/s10107-013-0653-0.
- [DVR24] S. Das Gupta, B. P. G. Van Parys and E. K. Ryu, Branch-and-bound performance estimation programming: a unified methodology for constructing optimal optimization methods, Mathematical Programming 204, 567–639 (2024), doi:10.1007/s10107-023-01973-1; arXiv:2203.07305v5. Table numbers refer to the arXiv version.
- [GSW25] B. Grimmer, K. Shu and A. L. Wang, Composing optimized stepsize schedules for gradient descent, arXiv:2410.16249v2 (15 September 2025). All statement, equation and section numbers refer to this version.
- [Pul26a] A. R. Pullagurla, Strict local optimality of the Grimmer–Shu–Wang stepsize schedules for gradient descent with N = 3, 4, 5 steps: a computer-assisted proof, Zenodo preprint (27 November 2026), doi:10.5281/zenodo.24586801. Not refereed.
- [Pul26b] A. R. Pullagurla, Four-step gradient descent on smooth convex functions: the two Grimmer–Shu–Wang schedules are the only worst-case optimal nonnegative step sizes (computer-assisted), Zenodo preprint (24 December 2026), doi:10.5281/zenodo.25593072. Not refereed.
- [Pul26c] A. R. Pullagurla, Five-step gradient descent on smooth convex functions has exactly one worst-case optimal choice of step sizes, the Grimmer–Shu–Wang schedule (computer-assisted), Zenodo preprint (29 December 2026), doi:10.5281/zenodo.25751327. Not refereed.
- [Pul26d] A. R. Pullagurla, Gradient descent on smooth convex functions: all worst-case optimal step sizes for a small final gradient, up to five steps (computer-assisted), Zenodo preprint (29 December 2026), doi:10.5281/zenodo.25759359. Not refereed.
- [THG17] A. B. Taylor, J. M. Hendrickx and F. Glineur, Smooth strongly convex interpolation and exact worst-case performance of first-order methods, Mathematical Programming 161, 307–345 (2017), doi:10.1007/s10107-016-1009-3; arXiv:1502.05666v6. Theorem numbers refer to the arXiv version.
- [ZJ26] Z. Zhang and R. Jiang, Accelerated gradient descent by concatenation of stepsize schedules, SIAM Journal on Optimization 36(2), 1182–1210 (2026), doi:10.1137/25M173898X; arXiv:2410.12395v2 (first version 16 October 2024). Section, proposition and table references are to arXiv version 2.
