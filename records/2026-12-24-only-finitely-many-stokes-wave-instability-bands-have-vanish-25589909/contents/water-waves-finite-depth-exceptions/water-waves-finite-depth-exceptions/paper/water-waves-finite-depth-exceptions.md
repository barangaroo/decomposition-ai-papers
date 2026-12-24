**Abstract.** Small-amplitude Stokes waves of pure gravity on water of finite depth $h$ are spectrally unstable to longitudinal perturbations near infinitely many collisions of eigenvalues, indexed by an integer $p\ge 2$. Berti, Corsi, Maspero and Ventura showed that the $p$-th unstable isola has horizontal semiaxis $|\beta_1^{(p)}(h)|\varepsilon^p+O(\varepsilon^{p+2})$, where $\beta_1^{(p)}$ is a nonzero real-analytic function of the depth. A depth with $\beta_1^{(p)}(h)=0$ is called degenerate for the order $p$: there the $p$-th instability band (isola) has vanishing leading-order size. Finiteness of the degenerate depths for each fixed order was conjectured by those authors and has been claimed in a preprint of Z. He. We study the transposed question: at a fixed depth, how many orders degenerate? We prove that if $e^{2h}$ is an algebraic number, only finitely many orders $p$ are degenerate at depth $h$ (Theorem A). Conditionally on Schanuel's conjecture, which is claimed to be proved in an unrefereed OpenAI preprint (Theorem 1.1 of the edition dated 9 December 2026), the same holds at every depth $h>0$ (Theorem B), and no order at all is degenerate at an algebraic depth (Proposition C); only instances of Schanuel's statement with two or three real numbers are used. The proof shows that a cancellation forces the collision point to be algebraic over $\mathbb{Q}(e^{2h})$, and then excludes infinitely many such points by a norm argument (algebraic case) or by a saturation argument on real-analytic algebraic branches (general case). As consequences, at every depth covered by Theorem A, and at every depth assuming S, all sufficiently high isolas exist for small amplitude, and, conditionally also on the unrefereed preprint arXiv:2612.24996v1 of Rodrigues, Sun and Yang, the exceptional set of wavenumbers in their arbitrary-amplitude instability theorem is empty. Thirteen values of $\beta_1^{(p)}$ for $p\le 4$ are enclosed by two independent programs in interval and ball arithmetic. Every conditional statement names the input it uses.

# Introduction {#sec-intro}

We consider the irrotational two-dimensional gravity water-wave problem over a flat bottom at depth $h>0$, with no surface tension, linearized about a Stokes wave of small amplitude $\varepsilon$, and perturbations that are longitudinal (Bloch–Floquet in the direction of propagation). In the normalization of Berti, Corsi, Maspero and Ventura [BCMV24] the period is $2\pi$. For each integer $p\ge 2$ the unperturbed operator has a double nonzero eigenvalue $i\omega_*^{(p)}(h)$ at the Floquet exponent $\underline\mu=\varphi(p,h)$, and the centers satisfy $0<\omega_*^{(2)}(h)<\omega_*^{(3)}(h)<\cdots\to\infty$ [BCMV24, Theorem 1.1 and (1.2)]. Theorem 1.2 of [BCMV24] gives, for every $p\ge2$ and $h>0$, a nonzero real-analytic function $\beta_1^{(p)}(h)$ with $\beta_1^{(p)}(h)\to-\infty$ as $h\to0^+$ and $\beta_1^{(p)}(h)\to0$ as $h\to\infty$, such that when $\beta_1^{(p)}(h)\neq0$ the spectrum contains, for $0<\varepsilon<\varepsilon_1^{(p)}$, an isola of unstable eigenvalues approximated by an ellipse of horizontal semiaxis $|\beta_1^{(p)}(h)|\varepsilon^p(1+r(\varepsilon^2))$. When $\beta_1^{(p)}(h)=0$ (a degenerate depth) the real part of the unstable eigenvalues near $i\omega_*^{(p)}$, if any, is $O(\varepsilon^{p+2})$. Write
$$
\mathcal Z=\{(p,h):\ p\ge2 \text{ an integer},\ h>0,\ \beta_1^{(p)}(h)=0\}.
$$

**Fixed order.** Item 6(a) of [BCMV24, §1.1] and Conjecture 2.2 of [BCMV25] ask whether for each $p$ only finitely many $h$ satisfy $(p,h)\in\mathcal Z$; [BCMV25, Theorem 2.1] gives the deep-water asymptotics for $p=2,3,4$, from which finiteness follows for these three orders. Z. He [He26] has posted a proof for every $p$, using Wilkie's theorem on the real exponential field. We do not claim this direction.

**Fixed depth.** We prove finiteness in the other variable.

**Theorem A (unconditional).** Let $h>0$ be such that $q=e^{2h}$ is an algebraic number. Then $\beta_1^{(p)}(h)\neq0$ for all but finitely many integers $p\ge2$.

**Theorem B (conditional on input S of Section \ref{sec-inputs}).** Assume Schanuel's statement S for three real numbers. Then for every $h>0$, $\beta_1^{(p)}(h)\ne0$ for all but finitely many integers $p\ge2$.

**Proposition C (conditional on S for two real numbers).** If $h>0$ is an algebraic number, then $\beta_1^{(p)}(h)\neq0$ for every integer $p\ge2$.

Theorem A covers a dense countable set of depths, including $h=\tfrac12\log 2$. Theorem B and Proposition C are conditional on statement S below, which is Schanuel's conjecture restricted to two or three real numbers. OpenAI has posted a preprint claiming a proof of Schanuel's conjecture [OAIS]; it is not refereed and we do not verify it. The quantifiers matter: Theorem B is pointwise in $h$, the bound on $p$ depends on $h$, and we do not claim that $\mathcal Z$ is finite, nor any uniform count.

**Consequences.** Corollary D (Section \ref{sec-cons}) gives, at every depth covered by Theorem A or B, the $p$-th isola of [BCMV24, Theorem 1.2] for every sufficiently large $p$, and any prescribed number of disjoint isolas at once for small enough amplitude. Rodrigues, Sun and Yang [RSY26] prove spectral instability of finite-depth Stokes waves of arbitrary amplitude away from an exceptional set: on each compact rectangle of wavenumbers $\kappa$ and amplitude parameters $s$, a finite set $\mathcal B_{0,*}$ of wavenumbers is excluded entirely [RSY26, Theorem 1.3]. Their proof gives $\mathcal B_{0,*}\subset\bigcap_{\ell\ge\ell_*''}D_\ell$, where $D_\ell$ is the discrete set of wavenumbers in their Theorem 7.10, which asserts only that some discrete exceptional set exists; we read it as the zero set of $\beta_1^{(\ell)}$, as their explanation after that theorem indicates, and this reading is part of input RSY (Section \ref{sec-inputs}). Corollary E shows, conditionally on S and on [RSY26], that $\mathcal B_{0,*}=\emptyset$, and unconditionally given [RSY26] that $\mathcal B_{0,*}$ contains no $\kappa$ with $e^{2\kappa}$ algebraic.

Figure 1 shows how the statements depend on each other and on the inputs. Table 1 lists the known results on $\mathcal Z$ next to ours.

```{=latex}
\par\medskip\noindent\begin{minipage}{\linewidth}\centering
\begin{tikzpicture}[x=1cm,y=1cm,every node/.style={font=\footnotesize},
  box/.style={draw,rounded corners=2pt,align=center,inner sep=2.5pt,minimum height=7mm},
  inp/.style={draw,dashed,align=center,inner sep=2.5pt,minimum height=7mm},
  arr/.style={-latex,thick},
  carr/.style={-latex,thick,dashed}]
\node[inp] (src) at (-6.3,3) {BCMV, Thm 5.3\\formula for $\beta_1^{(p)}$};
\node[box] (L1) at (-3.2,3) {Lemma 1\\matrix form};
\node[box] (P2) at (0.2,3) {Proposition 2\\$\beta_1^{(p)}(h)=0\Rightarrow$\\$x,\ q^{x}$ algebraic over $\mathbb Q(q)$};
\node[box] (L3) at (3.7,3) {Lemma 3\\$x\in\mathbb Q\Rightarrow q\in\overline{\mathbb Q}$};
\node[inp] (S) at (6.5,3) {Input S\\(2 or 3 reals)};
\node[inp] (GS) at (-6.3,1.2) {Gelfond--\\Schneider};
\node[box] (TA) at (-3.2,1.2) {Theorem A\\$q$ algebraic:\\finitely many $p$};
\node[box] (TB) at (0.6,1.2) {Theorem B\\every $h$:\\finitely many $p$};
\node[box] (PC) at (4.6,1.2) {Proposition C\\$h$ algebraic:\\no $p$};
\node[box] (CD) at (-2.6,-0.7) {Corollary D\\high isolas exist};
\node[box] (CE) at (1.6,-0.7) {Corollary E\\$\mathcal B_{0,*}=\emptyset$};
\node[inp] (RSY) at (5.4,-0.7) {Input RSY\\arXiv:2612.24996v1};
\draw[arr] (src)--(L1); \draw[arr] (L1)--(P2);
\draw[arr] (P2)--(TA); \draw[arr] (GS)--(TA);
\draw[arr] (P2)--(TB); \draw[arr] (P2)--(PC);
\draw[arr] (L3)--(TB); \draw[arr] (L3)--(PC);
\draw[carr] (S)--(TB); \draw[carr] (S)--(PC);
\draw[arr] (TA)--(TB);
\draw[arr] (TA)--(CD); \draw[arr] (TB)--(CD);
\draw[arr] (TA)--(CE); \draw[arr] (TB)--(CE); \draw[carr] (RSY)--(CE);
\end{tikzpicture}
\captionof{figure}{Proof map. Boxes with solid outline are proved in this paper; dashed boxes are cited inputs. Dashed arrows mark conditional dependence on an unrefereed preprint (input S, Section~\ref{sec-inputs}; input RSY). The arrow from Theorem~A to Theorem~B indicates that Theorem~B uses Theorem~A for algebraic $q$. Schematic: no numbers are drawn.}
\end{minipage}\par\medskip
```

: Results on the set $\mathcal Z$ of degenerate pairs (order $p$, depth $h$) and on the exceptional wavenumbers of [RSY26]. "Preprint" means not refereed as far as we know at the search date.

| Source | Statement | Hypotheses and status |
|:---|:---|:---|
| [BCMV24], Thm 1.2, 5.3 | each $\beta_1^{(p)}$ is nonzero and real analytic; its zeros are isolated | arXiv preprint, v3 |
| [BCMV25], Thm 2.1 | $p=2,3,4$: finitely many degenerate depths | research article (Boll. Unione Mat. Ital.); arXiv v1 |
| [He26], Thm 1 | each $p$: finitely many degenerate depths | preprint; its Zenodo record was removed on 18 Dec 2026 |
| [RSY26], Thm 1.3 | on each compact rectangle, a finite set $\mathcal B_{0,*}$ of wavenumbers is excluded | preprint, v1 |
| This paper, Thm A | $e^{2h}$ algebraic: finitely many degenerate orders | unconditional |
| This paper, Thm B | every $h>0$: finitely many degenerate orders | conditional on S (3 reals) |
| This paper, Prop C | $h$ algebraic: no degenerate order | conditional on S (2 reals) |
| This paper, Cor E | $\mathcal B_{0,*}=\emptyset$ | conditional on S and on [RSY26] |

**Search for earlier work.** On 24 December 2026 we searched arXiv, OpenAlex (works citing [BCMV24], [BCMV25] and [RSY26], and later works of their first authors), TheoremSearch, zbMATH Open, Zenodo, GitHub and the web for the fixed-depth question, the degenerate-depth question and the exceptional wavenumbers of [RSY26]. Two arXiv queries failed (rate limit, timeout) and were repeated by hand; the citing-works query for [RSY26] returned only unrelated records, and we found no citing work of this recent preprint by hand. The only work found on the finiteness of $\mathcal Z$ beyond [BCMV24; BCMV25] is [He26], which treats the fixed-order direction. We found no statement of Theorem A, Theorem B, Proposition C or Corollary E. The search log is in the archive (`SEARCH_LOG_2026-12-24.md`). Absence of a match is provisional.

# Setting and the coefficient formula {#sec-setting}

Fix $h>0$ and an integer $p\ge2$. Put
$$
q=e^{2h}>1,\qquad c=\sqrt{\tanh h}=\sqrt{\tfrac{q-1}{q+1}}\in(0,1),\qquad \Omega(y)=\sqrt{y\tanh(hy)}\quad(y\ge0).
$$
By [BCMV24, Lemma 2.7(ii)] the collision equation
$$
\Omega(x)+\Omega(x+p)=pc \tag{2.1}
$$
has a unique positive solution $x=\varphi(p,h)$, and $\varphi(p,h)<(p-1)^2/4$ for $p\ge3$, $\varphi(2,h)<1$ [BCMV24, Lemma 2.7(3)]. In this section $x=\varphi(p,h)$. Write
$$
u=q^{x}=e^{2hx},\quad T_j=\tanh(h(x+j))=\frac{q^ju-1}{q^ju+1},\quad n_j=x+j,\quad \Omega_j=\sqrt{n_jT_j},\quad t_j=\frac{n_j}{\Omega_j}, \tag{2.2}
$$
$a=\Omega_0$, $b=\Omega_p=pc-a$ and $d_j=cj-a$. In the notation of [BCMV24, (2.19), (5.7)–(5.8)], $\omega^\sigma_j-\omega_*^{(p)}=d_j-\sigma\Omega_j$. Let $P_\ell=p_\ell^{[\ell]}$ and $A_\ell=a_\ell^{[\ell]}$ be the top Fourier coefficients of [BCMV24, (5.12)]. By [BCMV24, Definition 2.2 and Lemma 2.5(2)], $cP_\ell$ and $A_\ell$ are rational functions of $c^2$ with rational coefficients and no pole for $0<c^2\le1$, and $P_1=-2/c$ [BCMV25, (2.6)].

For a path $0=j_0<j_1<\dots<j_L=p$ and signs $s_0=-1$, $s_L=+1$, $s_1,\dots,s_{L-1}\in\{\pm1\}$, put
$$
\Pi=\prod_{i=1}^{L}\Big[A_{j_i-j_{i-1}}-P_{j_i-j_{i-1}}\big(s_{i-1}t_{j_{i-1}}+s_it_{j_i}\big)\Big]\ \prod_{i=1}^{L-1}\frac{s_i\Omega_{j_i}}{4\,(d_{j_i}-s_i\Omega_{j_i})}. \tag{2.3}
$$
Define the $2\times2$ matrices and vectors
$$
M_\ell=\begin{pmatrix}A_\ell&-P_\ell\\-P_\ell&0\end{pmatrix},\qquad
R_j=\frac{1}{2(d_j^2-n_jT_j)}\begin{pmatrix}n_jT_j&d_jn_j\\ d_jn_j&n_j^2\end{pmatrix},\qquad
v_0=\begin{pmatrix}1\\-x/a\end{pmatrix},\quad v_p=\begin{pmatrix}1\\(x+p)/b\end{pmatrix}. \tag{2.4}
$$

**Lemma 1.** (a) For $0<j<p$, $d_j-\Omega_j<0<d_j+\Omega_j$; in particular $d_j^2\neq n_jT_j$.
(b) $4\beta_1^{(p)}(h)/\sqrt{ab}$ equals the sum of (2.3) over all paths and all interior signs, and also equals
$$\Sigma_p:=\sum_{0=j_0<j_1<\dots<j_L=p} v_0^{\mathsf T}M_{j_1}R_{j_1}M_{j_2-j_1}R_{j_2}\cdots R_{j_{L-1}}M_{p-j_{L-1}}v_p, \tag{2.5}$$
where the direct path contributes $v_0^{\mathsf T}M_pv_p$. In particular $\beta_1^{(p)}(h)=0$ if and only if $\Sigma_p=0$.

*Proof.* (a) Since $\Omega_j>\Omega_0=a$ ($\Omega$ is increasing) and $cj\ge0$, $d_j+\Omega_j>0$. The function $g(y)=cy-\Omega(x+y)$ is convex on $[0,p]$ because $\Omega$ is concave on $(0,\infty)$ [BCMV24, (2.20)]; $g(0)=-a$ and $g(p)=pc-b=a$ by (2.1). By convexity, $g(j)\le(1-j/p)(-a)+(j/p)a<a$ for $0<j<p$, and $g(j)-a=d_j-\Omega_j$.

(b) By [BCMV24, Theorem 5.3, (5.11)–(5.12)], valid for every $h>0$ by continuity [BCMV24, beginning of §5.4],
$$
\beta_1^{(p)}\varepsilon^p=\frac1i\sum \sigma_1\cdots\sigma_k\,\frac{B_{j_1}|^{\sigma_1,-}_{j_1,0}\,B_{j_2-j_1}|^{\sigma_2,\sigma_1}_{j_2,j_1}\cdots B_{p-j_k}|^{+,\sigma_k}_{p,j_k}}{(\omega_{j_1}^{\sigma_1}-\omega_*)\cdots(\omega_{j_k}^{\sigma_k}-\omega_*)},
$$
$$
B_\ell|^{\sigma',\sigma}_{j+\ell,j}=\frac{\varepsilon^\ell}4\sqrt{\sigma}\,\overline{\sqrt{\sigma'}}\sqrt{\Omega_j\Omega_{j+\ell}}\big(A_\ell-P_\ell(\sigma t_j+\sigma't_{j+\ell})\big),
$$
the sum running over $k\ge0$ (the number of interior vertices), $0<j_1<\dots<j_k<p$ and signs (the term $k=0$ is $\frac1iB_p|^{+,-}_{p,0}$). Along a path the phases give $\sqrt{-1}\cdot\prod_i\big(\overline{\sqrt{\sigma_i}}\sqrt{\sigma_i}\big)\cdot\overline{\sqrt{+1}}=i$, which cancels $1/i$. The square roots give $\sqrt{\Omega_0\Omega_p}\prod_i\Omega_{j_i}=\sqrt{ab}\prod_i\Omega_{j_i}$, the $k+1$ factors $1/4$ leave $\tfrac14\cdot 4^{-k}$, and $\omega_{j}^{\sigma}-\omega_*=d_j-\sigma\Omega_j$. With $L=k+1$, $s_i=\sigma_i$ this is $\tfrac{\sqrt{ab}}4\sum\Pi$. For the matrix form, a direct computation gives $A_\ell-P_\ell(\sigma\tau+\sigma'\tau')=(1,\sigma\tau)M_\ell(1,\sigma'\tau')^{\mathsf T}$, and, using $\Omega_j^2=n_jT_j$ and $\Omega_jt_j=n_j$,
$$
\sum_{s=\pm1}\frac{s\Omega_j}{4(d_j-s\Omega_j)}\begin{pmatrix}1\\ st_j\end{pmatrix}\begin{pmatrix}1& st_j\end{pmatrix}=R_j .
$$
Also $(1,s_0t_0)=(1,-x/a)$ and $(1,s_Lt_p)=(1,(x+p)/b)$. Summing over interior signs vertex by vertex turns $\sum\Pi$ into (2.5). $\square$

No square root of an interior frequency survives in (2.5): $\Sigma_p$ is a rational expression in $a$, $x$, $u$, $q$, $c$ over $\mathbb Q$.

# The conditional inputs {#sec-inputs}

**Input S.** For real numbers $z_1,\dots,z_m$ ($m=2$ or $m=3$) that are linearly independent over $\mathbb Q$,
$$
\operatorname{trdeg}_{\mathbb Q}\mathbb Q(z_1,\dots,z_m,e^{z_1},\dots,e^{z_m})\ \ge\ m .
$$
*Source.* This is the case $m\le3$, real arguments, of Theorem 1.1 in OpenAI, *Schanuel's conjecture* [OAIS], which states $\operatorname{trdeg}_{\mathbb Q}\mathbb Q(z,e^{z})\ge\operatorname{rk}_{\mathbb Q}z$ for all $z\in\mathbb C^m$. We read the statement in the LaTeX source at commit `25d68c0` of the repository `openai/math` (edition dated 9 December 2026, directory named for 11 December 2026, added on 12 December 2026). *Status:* not refereed; not verified in this work. *Used in:* Theorem B ($m=3$), Proposition C ($m=2$), and through them Corollaries D and E(ii).

**Input RSY.** The statements of Rodrigues, Sun and Yang [RSY26, arXiv:2612.24996v1, 15 December 2026] that we use are: Theorem 1.3; Propositions 7.2, 7.7 and 7.11; Theorem 7.10 with $D_\ell=\{\kappa>0:\beta_1^{(\ell)}(\kappa)=0\}$; and the definition of $\mathcal B_{0,*}$ in their proof of Theorem 1.3, namely $\mathcal B_{0,*}=\bigcap_{\ell\ge\ell_*''}\{\kappa\in[\kappa_*,\kappa^*]:I_\ell^{\delta_*,\iota_*}(\kappa,\cdot)\equiv0\}$. The choice of $D_\ell$ is the one their explanation after Theorem 7.10 gives: a wave of their parameters $(\kappa,s)$ corresponds to the wave of [BCMV24] at depth $h=\kappa+O(s^2)$, and the instability result of [BCMV24] is locally uniform in $h$ away from the zeros of $\beta_1^{(\ell)}$. *Status:* preprint, not refereed; not verified in this work. *Used in:* Corollary E.

Classical inputs used without condition: the Gelfond–Schneider theorem (if $\alpha\ne0,1$ and $\gamma\notin\mathbb Q$ are algebraic, $\alpha^\gamma$ is transcendental) and the Hermite–Lindemann theorem ($e^{\alpha}$ is transcendental for algebraic $\alpha\ne0$); see [Bak75].

# A cancellation forces an algebraic collision point {#sec-alg}

Let $K\subset\mathbb C$ be the algebraic closure of $\mathbb Q(q)$ in $\mathbb C$; it contains $c$, all $P_\ell$ and $A_\ell$.

**Proposition 2.** If $\beta_1^{(p)}(h)=0$, then $x=\varphi(p,h)$ and $u=e^{2hx}$ are algebraic over $\mathbb Q(e^{2h})$.

*Proof.* Let $U$ be an indeterminate and put $T_j(U)=(q^jU-1)/(q^jU+1)$. Since $x=a^2/T_0$ and $b=pc-a$, the endpoint relation $b^2=(x+p)T_p$ reads
$$
F(a,U):=\Big(1-\frac{T_p}{T_0}\Big)a^2-2pc\,a+p^2c^2-pT_p=0 . \tag{4.1}
$$
This is a quadratic in $a$ over $K(U)$ with nonzero leading coefficient, and a quarter of its discriminant is
$$
p\,\frac{T_p}{T_0}\,\big(pc^2+T_0-T_p\big). \tag{4.2}
$$
At $U=1$, $T_0$ has a simple zero, $T_p(1)=\tanh(ph)\ne0$ and $pc^2-T_p(1)=p\tanh h-\tanh(ph)>0$ (strict concavity of $\tanh$ on $(0,\infty)$). So (4.2) has a simple pole at $U=1$ and is not a square in $K(U)$; $F$ is irreducible over $K(U)$ and $L=K(U)[a]/(F)$ is a field. By Lemma 1(b), substituting $x=a^2/T_0$, $T_j=T_j(U)$, $n_j=x+j$, $d_j=cj-a$, $b=pc-a$ into (2.5) gives an expression $\Sigma_p(a,U)$ built from elements of $L$ by field operations, provided its denominators $a$, $b$, $T_0$, $q^jU+1$ and $d_j^2-n_jT_j$ are nonzero in $L$.

*Claim: these denominators are nonzero and $\Sigma_p(a,U)\ne0$ in $L$.* Put $z=1/a$, $V=1/U$. Dividing (4.1) by $a^2$ gives $G(z,V):=(1-pcz)^2-(1/T_0+pz^2)T_p=0$ with $T_j=(1-q^{-j}V)/(1+q^{-j}V)$. Here $G(0,0)=0$, $\partial_VG(0,0)=-2(1-q^{-p})\ne0$ and $\partial_zG(0,0)=-2pc$, so there is a real-analytic $V(z)$ near $0$ with $G(z,V(z))=0$ and
$$
V(z)=\lambda z+O(z^2),\qquad \lambda=-\frac{pc}{1-q^{-p}} .
$$
Since $V$ is nonconstant, $U\mapsto1/V(z)$, $a\mapsto 1/z$ defines a field homomorphism $L\to K((z))$, which is injective. Along this branch ($a\to+\infty$): $T_j=1+O(z)$, $x/a^2\to1$, $b\to-\infty$, and, from $1-T_j/T_0=-2(1-q^{-j})V+O(V^2)$,
$$
d_j^2-n_jT_j=a^2\Big(1-\frac{T_j}{T_0}\Big)-2cja+O(1)=2c\,\delta_j\,a+O(1),\qquad \delta_j=\frac{p(1-q^{-j})}{1-q^{-p}}-j>0, \tag{4.3}
$$
where $\delta_j>0$ because $y\mapsto1-q^{-y}$ is strictly concave. So no denominator vanishes in $L$. Let $D=\operatorname{diag}(1,a)$ and $e=(1,-1)^{\mathsf T}$. Then $D^{-1}v_0\to e$, $D^{-1}v_p\to e$,
$$
a^{-1}DM_\ell D\to\begin{pmatrix}0&-P_\ell\\-P_\ell&0\end{pmatrix}=:N_\ell,\qquad a^{-1}D^{-1}R_jD^{-1}\to\frac{ee^{\mathsf T}}{4c\,\delta_j}.
$$
Inserting $DD^{-1}$ between the factors, a path with $L$ edges contributes $O(a^{2L-1})$. Only the consecutive path $0<1<\dots<p$ has $L=p$ edges. Since $N_1e=P_1e$ and $e^{\mathsf T}e=2$,
$$
\lim_{a\to\infty}\frac{\Sigma_p}{a^{2p-1}}=\frac{(2P_1)^p}{\prod_{j=1}^{p-1}4c\,\delta_j}=\frac{(-4/c)^p}{\prod_{j=1}^{p-1}4c\,\delta_j}\neq0 . \tag{4.4}
$$
So the image of $\Sigma_p(a,U)$ in $K((z))$ is nonzero, which proves the claim.

Now suppose $u$ were transcendental over $K$. Then $U\mapsto u$ is an isomorphism $K(U)\to K(u)$, the actual $a$ is a root of the image of $F$, and $L\cong K(u)(a)$ by an isomorphism sending $\Sigma_p(a,U)$ to the actual value $\Sigma_p$ (all actual denominators are nonzero by Lemma 1(a), $a,b>0$ and $T_0>0$). Hence $\Sigma_p\ne0$ and $\beta_1^{(p)}(h)\ne0$ by Lemma 1(b). Therefore, if $\beta_1^{(p)}(h)=0$, then $u$ is algebraic over $K$, so $a$ is algebraic (a root of (4.1) with $U=u$, whose leading coefficient $1-T_p/T_0$ is nonzero since $T_p>T_0$), and $x=a^2/T_0$ is algebraic. $\square$

**Lemma 3.** If $\varphi(p,h)\in\mathbb Q$, then $e^{2h}$ is algebraic.

*Proof.* Let $x=\varphi(p,h)=m/n$ and suppose $q=e^{2h}$ is transcendental. For $t>1$ let
$$
f(t)=\sqrt{x\,C(t^{x})}+\sqrt{(x+p)\,C(t^{x+p})}-p\sqrt{C(t)},\qquad C(y)=\frac{y-1}{y+1},
$$
with positive real roots. Since $\tanh(hy)=C(q^y)$, $f(q)=0$ by (2.1). The function $f$ is real-analytic on $(1,\infty)$ and algebraic over $\mathbb Q(t)$ (as $x\in\mathbb Q$). Let $P(t,Y)\in\mathbb Q[t][Y]$ be irreducible with $P(t,f(t))\equiv0$. Then $P(q,0)=0$, and $P(t,0)\in\mathbb Q[t]$ vanishes at the transcendental $q$, so $P(t,0)\equiv0$, $Y\mid P$, and $f\equiv0$ on $(1,\infty)$. With $t=e^{2\eta}$ and $\eta\downarrow0$, $C(t^{y})=\tanh(\eta y)=\eta y+O(\eta^3)$, so $f(t)/\sqrt\eta\to x+(x+p)-p=2x>0$, a contradiction. $\square$

Two size facts are used below. From (2.1) and $\tanh\le1$, $pc\le\sqrt x+\sqrt{x+p}\le2\sqrt{x+p}$, so with [BCMV24, Lemma 2.7(3)]
$$
\frac{p^2c^2}4-p\ \le\ \varphi(p,h)\ \le\ \frac{(p-1)^2}{4}\qquad(p\ge3). \tag{4.5}
$$
Consequently $1-T_0$ and $1-T_p$ are $O(e^{-\delta p^2})$ for some $\delta=\delta(h)>0$.

# Algebraic $e^{2h}$: proof of Theorem A {#sec-thmA}

Let $q=e^{2h}$ be algebraic, $k=\mathbb Q(q)$ (a number field of degree $d$, embedded in $\mathbb R$ by the real $q$), and suppose the set $J$ of $p$ with $\beta_1^{(p)}(h)=0$ is infinite. For $p\in J$ write $x_p=\varphi(p,h)$ and $u_p=q^{x_p}$.

*Step 1: $x_p$ is rational.* By Proposition 2, $x_p$ and $u_p$ are algebraic. If $x_p$ were irrational, $u_p=q^{x_p}$ would be transcendental by the Gelfond–Schneider theorem ($q\ne0,1$).

*Step 2: bounded denominators.* Write $x_p=m_p/n_p$ in lowest terms. Squaring (2.1) twice shows that $u_p$ is a root of
$$
G_p(Y)=\big[p^2c^2LL'-x_pML'-(x_p+p)M'L\big]^2-4x_p(x_p+p)MM'LL', \tag{5.1}
$$
where $L=Y+1$, $L'=q^pY+1$, $M=Y-1$, $M'=q^pY-1$; this is a polynomial over $k$ of degree at most $4$ with $G_p(-1)=4x_p^2(1-q^p)^2\neq0$. Hence $[k(u_p):k]\le4$. Choosing integers $\alpha,\gamma$ with $\alpha m_p+\gamma n_p=1$, the positive root $\zeta_p=q^{1/n_p}=u_p^{\alpha}q^{\gamma}$ lies in $k(u_p)$, so $[\mathbb Q(\zeta_p):\mathbb Q]\le4d$. Fix a positive integer $D_0$ with $D_0q$ an algebraic integer. Then $(D_0\zeta_p)^{n_p}=D_0^{n_p-1}(D_0q)$, so $D_0\zeta_p$ is an algebraic integer, and every conjugate $\zeta'$ of $\zeta_p$ satisfies $\zeta'^{\,n_p}=\tau(q)$ for a conjugate $\tau(q)$, so $|\zeta'|\le H:=\max(1,\max_\tau|\tau(q)|)$. Algebraic integers of degree at most $4d$ with all conjugates bounded by $D_0H$ are finitely many, and $n\mapsto q^{1/n}$ is injective for $q>1$. Hence $n_p$ is bounded on $J$.

*Step 3: a small nonzero algebraic integer.* For $p\in J$ large, $pc^2>1$. Let $x_p^*=(pc-1/c)^2/4=(p^2c^2-2p+c^{-2})/4\in k$, the solution of $\sqrt y+\sqrt{y+p}=pc$. Put $\Gamma(y)=\Omega(y)+\Omega(y+p)$ and $\Gamma_\infty(y)=\sqrt y+\sqrt{y+p}$. Since $\Gamma<\Gamma_\infty$ on $(0,\infty)$ and $\Gamma$ is increasing, $\Gamma(x_p^*)<pc=\Gamma(x_p)$ gives $x_p>x_p^*$. Moreover $\Gamma_\infty'(y)\ge1/\sqrt{y+p}\ge1/p$ for $y\le(p-1)^2/4$, and $\Gamma_\infty(x_p)-pc=\Gamma_\infty(x_p)-\Gamma(x_p)=O(p\,e^{-\delta p^2})$ by (4.5). Hence
$$
0<x_p-x_p^*=O\big(p^2e^{-\delta p^2}\big). \tag{5.2}
$$
Choose a positive integer $M$ such that $Mc^2/4$ and $M/(4c^2)$ are algebraic integers and $Mx_p,\,Mp/2\in\mathbb Z$ for all $p\in J$ (possible by Step 2). Then $\gamma_p=M(x_p-x_p^*)$ is a nonzero algebraic integer of $k$, and its norm $\prod_{\tau}\tau(\gamma_p)$ is a nonzero rational integer. For the real embedding $|\gamma_p|=O(p^2e^{-\delta p^2})$; for every embedding $|\tau(\gamma_p)|=M|x_p-(p^2\tau(c^2)-2p+\tau(c^2)^{-1})/4|=O(p^2)$, since $\tau(c^2)=(\tau q-1)/(\tau q+1)$ is finite and nonzero. So the norm tends to $0$ along $J$, a contradiction. $\square$

# All depths under input S: proofs of Theorem B and Proposition C {#sec-thmB}

*Proof of Theorem B.* If $q=e^{2h}$ is algebraic, apply Theorem A. Let $q$ be transcendental and suppose the set $J$ of $p$ with $\beta_1^{(p)}(h)=0$ is infinite. For $p\in J$, $x_p=\varphi(p,h)$ and $u_p=q^{x_p}$ are algebraic over $\mathbb Q(q)$ (Proposition 2), and squaring (2.1) twice gives, with $C(t)=(t-1)/(t+1)$,
$$
\big[p^2C(q)-x_pT_0-(x_p+p)T_p\big]^2-4x_p(x_p+p)T_0T_p=0,\qquad T_j=C(q^ju_p). \tag{6.1}
$$

*Step 1: rank at most two.* If $1,x_p,x_r$ were linearly independent over $\mathbb Q$ for some $p,r\in J$, input S with $m=3$ applied to $(2h,2hx_p,2hx_r)$ would give transcendence degree at least $3$ for the field generated by these numbers and $q,u_p,u_r$; but all six are algebraic over $\mathbb Q(h,q)$, which has transcendence degree at most $2$. Hence $\dim_{\mathbb Q}\operatorname{span}_{\mathbb Q}(\{1\}\cup\{x_p:p\in J\})\le2$. By Lemma 3 no $x_p$ is rational. Fix $p_0\in J$ and $r=x_{p_0}$; then $x_p=A_p+B_pr$ with $A_p,B_p\in\mathbb Q$ for all $p\in J$.

*Step 2: algebraic branches.* Let $v=q^{r}=u_{p_0}$. Both $r$ and $v$ are algebraic over $\mathbb Q(q)$. Replacing $q$ by an indeterminate $t$ in their minimal polynomials over $\mathbb Q(q)$, the values $r,v$ are simple roots at $t=q$ with nonvanishing leading coefficients ($q$ is transcendental), so there are real-analytic functions $R(t)$, $V(t)>0$ on an open interval $I\ni q$, $I\subset(1,\infty)$, algebraic over $\mathbb Q(t)$, with $R(q)=r$, $V(q)=v$. For $p\in J$ define on $I$
$$
X_p(t)=A_p+B_pR(t),\qquad U_p(t)=t^{A_p}V(t)^{B_p}
$$
(positive real rational powers). They are real-analytic and algebraic over $\mathbb Q(t)$, with $X_p(q)=x_p$ and $U_p(q)=q^{A_p+B_pr}=u_p$. Let $\Phi_p(t)$ be the left side of (6.1) with $q,x_p,u_p$ replaced by $t,X_p(t),U_p(t)$. Then $\Phi_p$ is real-analytic on $I$, algebraic over $\mathbb Q(t)$ and $\Phi_p(q)=0$; the argument in the proof of Lemma 3 shows $\Phi_p\equiv0$ on $I$. (We do not claim $X_p>0$ or $U_p=t^{X_p}$ on $I$.)

*Step 3: saturation.* Let $N_p=\max(|A_p|,|B_p|)$. By (4.5), $x_p\ge c_0p^2$ for large $p$, so $N_p\ge c_1p^2$ with $c_1>0$. Pass to an infinite subsequence of $J$ along which $(A_p,B_p)/N_p\to(A,B)$, $\max(|A|,|B|)=1$. The function $g(t)=A\log t+B\log V(t)$ is not identically zero on $I$: if $B=0$ this is clear; otherwise $V(t)=t^{-A/B}$ on $I$, and a real power $t^{\alpha}$ that is algebraic over $\mathbb Q(t)$ on an interval has $\alpha\in\mathbb Q$ (a nonzero relation $\sum c_{ij}t^{i+\alpha j}=0$ with distinct exponents $i+\alpha j$ for irrational $\alpha$ is impossible), so $v=q^{-A/B}$ and $r=-A/B\in\mathbb Q$, a contradiction. Choose three distinct points $t_1,t_2,t_3\in I$ where $g$ has the same strict sign $\sigma\in\{\pm1\}$ and put $C_i=C(t_i)$. Since $\log U_p(t_i)/N_p\to g(t_i)$ and $p\log t_i/N_p\to0$, for $j\in\{0,p\}$
$$
C(t_i^jU_p(t_i))=\sigma+O(e^{-\delta'N_p})\qquad(\delta'>0). \tag{6.2}
$$
As $X_p(t_i)=O(N_p)$ and $p^2=O(N_p)$, inserting (6.2) in $\Phi_p(t_i)=0$ changes it by $O(N_p^2e^{-\delta'N_p})$, and with both factors equal to $\sigma$ the left side of (6.1) becomes $(p^2C_i-\sigma p)^2-4\sigma p^2C_iX$. Hence
$$
X_p(t_i)=\frac{\sigma p^2C_i}{4}-\frac p2+\frac{\sigma}{4C_i}+o(1)\qquad(i=1,2,3). \tag{6.3}
$$
The vectors $(X_p(t_i))_{i}$ lie in $W=\operatorname{span}_{\mathbb R}\{(1,1,1),(R(t_i))_i\}$, of dimension at most $2$. Dividing (6.3) by $p^2$ and letting $p\to\infty$ gives $(C_i)_i\in W$ ($W$ is closed). Subtracting $\sigma p^2(C_i)_i/4-\tfrac p2(1,1,1)\in W$ from $(X_p(t_i))_i$ and letting $p\to\infty$ gives $(1/C_i)_i\in W$. But $(1,1,1)$, $(C_i)_i$, $(1/C_i)_i$ are linearly independent: $\det[1,C_i,1/C_i]=(C_2-C_1)(C_3-C_1)(C_3-C_2)/(C_1C_2C_3)\neq0$ since $C$ is strictly increasing. This contradiction proves Theorem B. $\square$

The reciprocal term in (6.3) is essential: without it the three vectors $(1,1,1)$, $(C_i)_i$ and $(p^2C_i/4-p/2)_i$ are dependent, and the argument gives nothing.

*Proof of Proposition C.* Let $h>0$ be algebraic. Then $q=e^{2h}$ is transcendental (Hermite–Lindemann). If $\beta_1^{(p)}(h)=0$, then $x_p$ and $u_p$ are algebraic over $\mathbb Q(q)$ (Proposition 2). If $1,x_p$ were linearly independent over $\mathbb Q$, input S with $m=2$ applied to $(2h,2hx_p)$ would give transcendence degree at least $2$, while $2h,2hx_p,q,u_p$ are all algebraic over $\mathbb Q(q)$. So $x_p\in\mathbb Q$, and Lemma 3 makes $q$ algebraic, a contradiction. $\square$

# Consequences for the spectrum {#sec-cons}

**Corollary D.** Let $h>0$ with $e^{2h}$ algebraic (unconditional), or any $h>0$ (conditional on input S). Then there is $p_0(h)$ such that for every $p\ge p_0(h)$ the conclusion of [BCMV24, Theorem 1.2] for $\beta_1^{(p)}(h)\ne0$ holds: for $0<\varepsilon<\varepsilon_1^{(p)}(h)$ the spectrum contains an unstable isola near $i\omega_*^{(p)}(h)$ of horizontal semiaxis $|\beta_1^{(p)}(h)|\varepsilon^p(1+r(\varepsilon^2))$. For every $n\ge1$ there is $\varepsilon_n(h)>0$ such that for $0<\varepsilon<\varepsilon_n(h)$ the spectrum has at least $n$ pairwise disjoint unstable isolas in the upper half-plane. If $h$ is algebraic, then conditionally on S, $\beta_1^{(p)}(h)\ne0$ for all $p\ge2$, so $h\notin S(p)$ for every $p$ in [BCMV24, Theorem 1.1].

*Proof.* The first sentence is Theorem A or B with [BCMV24, Theorem 1.2]. For the second, pick $n$ orders $p_1<\dots<p_n$ at least $p_0(h)$. By [BCMV24, (1.7)–(1.9)] the $p_k$-th isola lies within $O_{p_k}(\varepsilon^2)$ of $i\omega_*^{(p_k)}(h)$, and these centers are distinct [BCMV24, (1.2)]. Take $\varepsilon_n$ below the $n$ thresholds $\varepsilon_1^{(p_k)}$ and small enough that these neighbourhoods are disjoint. The last sentence is Proposition C, with $S(p)=\bigcup_{\ell=2}^p(\beta_1^{(\ell)})^{-1}(0)$ [BCMV24, §1.1, item 5]. $\square$

A single amplitude below infinitely many thresholds does not follow, since the thresholds $\varepsilon_1^{(p)}(h)$ may tend to $0$. Rodrigues, Sun and Yang [RSY26, abstract and the discussion after Theorem 1.4] prove a statement of that simultaneous kind for generic waves: combining their Theorem 1.4 with small-amplitude results including those of [BCMV24] (which they cite as [BCMV25]), for $\kappa$ in a compact interval outside a finite set $F_0$ and the countable set $\widetilde{\mathcal B}_{0,*}=\bigcup_{\ell\ge\ell_*}F_\ell$, and for every sufficiently small nonzero amplitude parameter $s$ outside a countable set $\widetilde{\mathcal B}_{*,\kappa}$, all the instability bubbles are present at once, one for each nonzero collision. Their result gives every bubble at one amplitude but excludes countably many wavenumbers; Corollary D holds at every depth covered by Theorem A (at every depth assuming S) but gives only finitely many isolas at a time, each with its own threshold. We do not claim a combination of the two.

**Corollary E (conditional on input RSY).** Fix $s_*>0$ and $0<\kappa_*<\kappa^*$ as in [RSY26, Theorem 1.3], and let $\mathcal B_{0,*}$ be the set defined in their proof. Then:
(i) $\mathcal B_{0,*}$ contains no $\kappa$ with $e^{2\kappa}$ algebraic.
(ii) If input S also holds, $\mathcal B_{0,*}=\emptyset$. Consequently, for every $\kappa\in[\kappa_*,\kappa^*]$ there is a finite set $\mathcal B_{*,\kappa}\subset[-s_*,s_*]$ such that the spectrum of the linearized operator $\mathcal L_{\kappa,s}$ of [RSY26] meets the open right half-plane, $\sigma(\mathcal L_{\kappa,s})\cap\{\operatorname{Re}z>0\}\neq\emptyset$, for every $s\in[-s_*,s_*]\setminus\mathcal B_{*,\kappa}$.

*Proof.* Put $F_\ell=\{\kappa\in[\kappa_*,\kappa^*]:I_\ell^{\delta_*,\iota_*}(\kappa,\cdot)\equiv0\}$, so $\mathcal B_{0,*}=\bigcap_{\ell\ge\ell_*''}F_\ell$. By [RSY26, Proposition 7.11], for $\ell\ge\ell_*''$ and $\kappa\notin D_\ell$ the function $I_\ell^{\delta_*,\iota_*}(\kappa,\cdot)$ is not identically zero, so $F_\ell\subset D_\ell=\{\kappa:\beta_1^{(\ell)}(\kappa)=0\}$ and $\mathcal B_{0,*}\subset\bigcap_{\ell\ge\ell_*''}D_\ell$. For $\kappa$ as in (i), Theorem A, and for any $\kappa$ under S, Theorem B, give $\beta_1^{(\ell)}(\kappa)\ne0$ for all large $\ell$, so $\kappa\notin\bigcap_{\ell\ge\ell_*''}D_\ell$. For $\kappa\notin\mathcal B_{0,*}$, the proof of [RSY26, Theorem 1.3] (via their Propositions 7.2 and 7.7(ii)) shows that $\mathcal B_{*,\kappa}=\bigcap_{\ell\ge\ell_*''}I_\ell^{\delta_*,\iota_*}(\kappa,\cdot)^{-1}(\{0\})$ is finite and that every $s\notin\mathcal B_{*,\kappa}$ gives spectral instability. $\square$

Corollary E does not give instability for every nonzero $s$, and gives no constant uniform in $\kappa$. Rodrigues, Sun and Yang expect that one can take the exceptional set to be $[\kappa_*,\kappa^*]\times\{0\}$ [RSY26, after Theorem 1.3]; Corollary E removes the first of the two exceptional sets only.

# Computations {#sec-comp}

The proofs above do not depend on computation. The archive contains programs that test the formulas they use; none of them proves an infinite statement.

* `verify/check_paths.py` (exact rationals) checks on rational data that the signed path sum (2.3) equals the matrix contraction (2.5) for $2\le p\le8$ and four values of $c$ (13,116 signed path cases), and for $p=2$ also equals the explicit three-term formula of [BCMV25, (2.4)–(2.5)]. It checks the linear coefficient $2c\delta_j>0$ of (4.3) and the leading coefficient (4.4) for $2\le p\le32$ and four values of $c$ (124 cases). (That (5.1) is a nonzero polynomial is checked symbolically in `check_identities.py`.)
* `verify/check_branch.py` (mpmath, 200 digits) recomputes the whole chain sum (2.5) on the auxiliary branch of Proposition 2, located by a root search rather than by the series of the proof, with arbitrary top coefficients other than $P_1$, and checks that $\Sigma_p/a^{2p-1}$ approaches (4.4) with relative error $O(1/a)$ for $2\le p\le7$ and three values of $q$. It also checks (4.5) and (5.2) for $q=2,3$ and $6\le p\le50$.
* `verify/check_identities.py` (SymPy) checks the polynomial identities behind (4.2), (5.1), (6.1) and (6.3), and the determinant in Step 3 of the proof of Theorem B.
* `verify/check_intervals.py` and `verify/check_determinant.py` enclose $\beta_1^{(p)}(h)$ at the 13 depths of Table 2 (Computational result 1 below). The first evaluates (2.3) with the top coefficients of [BCMV25, §2] in integer interval arithmetic with outward rounding. The second recomputes the top coefficients from the Stokes expansion (in a normalization in which they are half those of [BCMV25], compensated in the final formula) and evaluates a bordered determinant in ball arithmetic (Arb). Both must place each value strictly inside the same interval.

**Computational result 1.** For each row of Table 2, the value $\beta_1^{(p)}(h)$ lies strictly between $k\cdot u$ and $(k+1)\cdot u$, where $k$ is the listed integer and $u$ the listed unit. This is certified by integer interval arithmetic with outward rounding (`check_intervals.py`) and independently by ball arithmetic (`check_determinant.py`).

: Certified values of $\beta_1^{(p)}(h)$: each value lies strictly between $k$ and $k+1$ in the units shown, in both programs. The signs are consistent with [BCMV24, (1.5)] and with the large-depth signs in [BCMV25, Theorem 2.1], and the sign changes bracket the zeros $h\approx1.84940$ ($p=2$), $0.82064$ ($p=3$) and $0.566633$ ($p=4$) reported in [BCMV24, Figure 3]. At $h=1.255969$, the second zero for $p=4$ given there, the value is positive, about $1.18\times10^{-6}$; our enclosures put the sign change between the two 30-digit depths in the eleventh and twelfth rows.

| $p$ | depth $h$ | lower integer $k$ | unit |
|:--:|:--|--:|:--|
| 2 | 1.8493 | −54011 | $10^{-10}$ |
| 2 | 1.8495 | 49758 | $10^{-10}$ |
| 3 | 0.8205 | −3512950 | $10^{-10}$ |
| 3 | 0.8208 | 3841414 | $10^{-10}$ |
| 4 | 0.5665 | −144238933 | $10^{-10}$ |
| 4 | 0.5668 | 180231154 | $10^{-10}$ |
| 4 | 1.2558 | 397161 | $10^{-10}$ |
| 4 | 1.2561 | −286560 | $10^{-10}$ |
| 2 | 1.849404083750567105290924951589 | −8 | $10^{-33}$ |
| 2 | 1.849404083750567105290924951590 | 44 | $10^{-33}$ |
| 4 | 1.255974173322374003745061112024 | 43 | $10^{-33}$ |
| 4 | 1.255974173322374003745061112025 | −185 | $10^{-33}$ |
| 4 | 1.255969 | 117882251 | $10^{-14}$ |

`verify/stress.py` checks that every program refuses `python -O`, runs the base cases, and requires rejection of seven mutated formulas (a wrong sign in $R_j$ in two programs, a negated coefficient, the reciprocal term of (6.3) dropped, and three mutants of the determinant) of 26 damaged entries of Table 2 (each target moved by one unit in each enclosure program), and of two perturbed cited top coefficients ($A_3$ and $A_4$ of [BCMV25, §2], one integer changed by one).

# Verification

From the unzipped archive, with Python 3, SymPy (which includes mpmath) and python-flint installed:

```
shasum -a 256 -c SHA256SUMS
cd verify
python3 check_paths.py
python3 check_branch.py
python3 check_identities.py
python3 check_intervals.py
python3 check_determinant.py
python3 stress.py
```

The last lines printed, only after all assertions hold, are

```{=latex}
\begingroup\footnotesize
```

```
13116 distinct signed path cases and 124 branch coefficients passed
18 branch limits (p=2..7, three depths) and 90 collision-root gaps checked
exact symbolic identities passed (both signs, branch, reciprocal term, controls)
13 direct interval sign and magnitude checks passed
13 independent determinant enclosures match the direct interval coefficients.
stress: all false inputs rejected
```

```{=latex}
\endgroup
```

The replays took about 0.4, 1, 0.4, 1.2, 0.1 and 11 seconds, single process, on an Apple-silicon laptop with Python 3.12, SymPy 1.14 and python-flint 0.9. The logs of a replay from a fresh unzip are in `logs/`. The programs check finitely many instances of the formulas and identities used; they do not check the proofs, the cited theorems or the inputs.

# Scope and limits

* Theorem A is unconditional given the cited results of [BCMV24; BCMV25] and the two classical theorems. Theorem B and Proposition C assume input S, which is claimed in an unrefereed preprint [OAIS]; Corollary E also assumes input RSY [RSY26], an unrefereed preprint, including the choice of $D_\ell$ described in Section \ref{sec-inputs}.
* We do not claim finiteness of $\mathcal Z$, a bound on $p_0(h)$, uniformity in $h$, or anything about orders at depths outside the hypotheses of Theorem A without input S.
* We do not claim the fixed-order finiteness of degenerate depths (item 6(a) of [BCMV24], Conjecture 2.2 of [BCMV25]); see [He26].
* At a degenerate pair, [BCMV24, §1.1, item 6(b)] conjectures that the isola still exists with size of order $\varepsilon^{p+2}$. This is not addressed here and remains open as far as we know.
* Nothing is claimed about nonlinear instability, transverse perturbations, surface tension or vorticity.

**AI disclosure.** Text and code were produced with substantial help from AI systems; the author directed the work.

# References

- [Bak75] A. Baker, Transcendental Number Theory, Cambridge University Press (1975), doi:10.1017/CBO9780511565977.
- [BCMV24] M. Berti, L. Corsi, A. Maspero and P. Ventura, Infinitely many isolas of modulational instability for Stokes waves, arXiv:2405.05854v3 (24 August 2025).
- [BCMV25] M. Berti, L. Corsi, A. Maspero and P. Ventura, On higher order isolas of unstable Stokes waves, arXiv:2501.01390v1 (2 January 2025); Bollettino dell'Unione Matematica Italiana 19, 493–512 (published online 26 August 2025), doi:10.1007/s40574-025-00500-8. Section and equation numbers refer to the arXiv version.
- [He26] Z. He, Finite exceptional depths for every fixed Stokes isola order, version 1.0 (2026), <https://github.com/eli3360593302-hue/published-preprints/blob/d7a01ef07bc634a46f9079b381baaea856dc0d50/papers/d3-9285/v1.0/Finite%20exceptional%20depths%20for%20every%20fixed%20Stokes%20isola%20order.pdf>, consulted 24 December 2026. The Zenodo record of this preprint (doi:10.5281/zenodo.24700908) was removed by Zenodo on 18 December 2026.
- [OAIS] OpenAI, Schanuel's conjecture, preprint dated 9 December 2026, added to the repository on 12 December 2026, <https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Schanuels-conjecture-December-11-2026/build/main.tex>; Theorem 1.1. Not refereed.
- [RSY26] L. M. Rodrigues, C. Sun and Z. Yang, Spectral instability of finite-depth Stokes waves of arbitrary amplitude, arXiv:2612.24996v1 (15 December 2026). Not refereed.
