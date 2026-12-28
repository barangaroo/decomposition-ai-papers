---
title: 'Near-minimizers of the even functional Mahler inequality are linearly $L^1$-close to extremizers, with sharp exponent'
subtitle: 'For an even convex function $f$ on $\mathbb R^n$ with $0<\int e^{-f}<\infty$, the deficit $\delta=1-\sqrt{4^n/(\int e^{-f}\int e^{-f^*})}$ bounds, up to a factor $C_n$, the mean midpoint gaps of $f$ and $f^*$ and the $L^1$ distances of the normalized densities $e^{-f}/\int e^{-f}$ and $e^{-f^*}/\int e^{-f^*}$ to those of one extremizer and its conjugate. This answers a question of W. Aquila'
author: "Aditya Reddy Pullagurla (decomposition.ai)"
date: "28 December 2026 · doi:10.5281/zenodo.25707626 · Preprint, not peer reviewed"
geometry: margin=1in
fontsize: 11pt
colorlinks: true
linkcolor: blue
urlcolor: blue
header-includes:
  - \usepackage{amsmath,amssymb,booktabs,graphicx,xurl,etoolbox,microtype,float}
  - \floatplacement{figure}{!htbp}
  - \setlength{\emergencystretch}{4em}
  - \hbadness=10000
  - \AtBeginEnvironment{longtable}{\small\setlength{\tabcolsep}{4pt}\renewcommand{\arraystretch}{1.15}}
---

# Abstract {-}

Let $f$ be an even convex function on $\mathbb R^n$, possibly taking the value $+\infty$, with $0<\int e^{-f}<\infty$, let $f^*$ be its Legendre transform and $M=\int e^{-f}\int e^{-f^*}$. The inequality $M\ge4^n$ follows from the symmetric Mahler theorem for convex bodies. W. Aquila classified its equality cases and proved that the deficit $\delta=1-\sqrt{4^n/M}$ is at least a dimensional constant times the square of the sum of the mean midpoint gaps of $f$ and $f^*$; Aquila asked whether the first power holds. We prove that it does. For every $n$ there is a finite constant $C_n$ such that, for some extremizer $h$, the sum of the two mean midpoint gaps and of the $L^1$ distances from the normalized densities $e^{-f}/\int e^{-f}$ and $e^{-f^*}/\int e^{-f^*}$ to those of $h$ and $h^*$ is at most $C_n\delta$. The power one cannot be increased, for the gaps (by a variant of Aquila's example) or for the distances taken separately. As a corollary, the sum of the logarithmic inclusion distances of the lifted bodies $\{(x,s):f(x)-f(0)+|s|\le1\}$ of $f$ and $f^*$ from those of $h$ and $h^*$ is at most $C_n\delta$; conversely, if this sum is $r$ for some extremizer $h$, then $\delta\le C_nr$ (neither distance alone controls $\delta$). Potentials are replaced by their lower semicontinuous closures (a change on a null set, with the same $f^*$), and adding a constant to $f$ changes none of these quantities. The proof combines a comparison of lifted bodies in dimension $n+m$ with exact normalizing constants, compactness, Kim's local linear stability theorem for volume products near Hanner polytopes, and an average of the lifting scale over a gamma distribution, which turns concavity in the logarithm of the level into a strict loss. The constant $C_n$ is not evaluated. The proof is written on paper; identities it uses are checked in exact arithmetic by the attached programs. Preprint, not peer reviewed.

# 1. Introduction and prior work

How close must a function be to an extremizer when its functional volume product is near the minimum? Let $f:\mathbb R^n\to\mathbb R\cup\{+\infty\}$ be even and convex with $0<\int e^{-f}<\infty$, and let $f^*(y)=\sup_x\{\langle x,y\rangle-f(x)\}$. The inequality $\int e^{-f}\int e^{-f^*}\ge4^n$ follows from the symmetric Mahler theorem with equality cases [O, Theorem 1.1] by the lifting with a cube, which goes back to Fradelizi and Meyer [FM, p. 1434] (see the discussion after [A, Theorem 1]); Lemma 2 below derives it again. For these exponential weights Aquila [A, Theorems 1 and 2] proves the equality classification and the estimate
$$
 \big(\Delta(f)+\Delta(f^*)\big)^2\le1536(n+4)^4\delta ,
$$
with the notation of Section 2. Aquila shows by an example that the square cannot be replaced by a power smaller than one [A, Remark on p. 3], notes that the estimate does not bound a distance from $f$ to the extremizers [A, p. 3], and asks whether it holds with the first power [A, p. 3].

Table 1 compares Aquila's results with ours (Theorem 1, Corollary 7 and Proposition 8 below), and Figure 1 shows the lifted bodies for the example behind Proposition 8.

![Lifted bodies $\mathcal B(f)=\{(x,s):f(x)-f(0)+|s|\le1\}$ (Section 2) for the example of Proposition 8 with $n=1$ and $\varepsilon=1/4$, drawn exactly from their vertices. (a) $\mathcal B(f)$ for $f(x)=(|x|-\varepsilon)_+$ (hatched), between $\mathcal B(h)$ for the extremizer $h(x)=|x|$ (dashed) and its dilate by $1+\varepsilon$ (dotted). (b) $\mathcal B(f^*)$ for $f^*(y)=\varepsilon|y|+\iota_{[-1,1]}(y)$ (hatched), between $\mathcal B(h^*)=[-1,1]^2$ (dashed) and its dilate by $1/(1+\varepsilon)$ (dotted); both distances in (23) equal $\log(1+\varepsilon)$ for this $h$. (c) The closed forms of Section 3.7 for $n=1$ and $10^{-3}\le\varepsilon\le1$, evaluated in floating point and plotted against $\delta$: the sum of the mean midpoint gaps (solid), the left side of (23) for $h(x)=|x|$ (dashed), and the reference lines $4\delta$ and $\sqrt\delta$.](figures/fig1_lifted_bodies.pdf){width=100%}

| | Aquila [A, Theorems 1 and 2] | This paper |
|:-------------------|:-------------------------|:-------------------------|
| Equality cases | $f=$ (1) $+$ const. a.e. (everywhere if l.s.c.) | derived again (Section 3.3) |
| Mean midpoint gaps $\Delta(f)+\Delta(f^*)$ | at most $(1536(n+4)^4\delta)^{1/2}$ | at most $C_n\delta$ (Theorem 1) |
| $L^1$ distances of $\rho_f,\rho_{f^*}$ to $\rho_h,\rho_{h^*}$, one extremizer $h$ | no distance estimate proved [A, p. 3] | at most $C_n\delta$, same $h$ for both (Theorem 1) |
| Distances of $\mathcal B(f),\mathcal B(f^*)$ to $\mathcal B(h),\mathcal B(h^*)$ | not treated | sum of the two distances at most $C_n\delta$ for that $h$, and at least $c_n\delta$ for every $h$ (Corollary 7) |
| Exponent $p$ of $\delta$ | $p=1/2$ proved; $p>1$ excluded for the gaps [A, Remark on p. 3]; $p=1$ asked | $p=1$, optimal for gaps and distances (Proposition 8) |
| Constant | explicit: $1536(n+4)^4$, in the bound for the squared gap sum | $C_n<\infty$ exists, not evaluated |

: Aquila's estimate and the results of this paper. Here $\delta=1-\sqrt{4^n/M}$, $\rho_f=e^{-f}/\int e^{-f}$, and $h$ ranges over the extremal potentials (1). All quantities are unchanged by adding a constant to $f$ or by passing to its lower semicontinuous (l.s.c.) closure (Section 3.2).

We obtain the linear bound on the mean midpoint gaps asked for by Aquila, and a linear bound in $L^1$ for the two probability densities, using one extremizer and its conjugate (Theorem 1). The constants depend on dimension and are not evaluated. The power one is optimal for both conclusions (Proposition 8). Corollary 7 gives a geometric version for the two lifted bodies: the sum of their two distances is bounded above and below by multiples of $\delta$.

The geometric inputs are the symmetric Mahler theorem with equality cases [O, Theorem 1.1] and the local linear stability theorem [K, Main theorem, p. 2]: for symmetric convex bodies sufficiently close to the Hanner polytopes, the excess of the volume product over its minimum is at least a constant times the least multiplicative Banach–Mazur distance to a Hanner polytope minus one. We use [K] only in dimension $n+1$. For negative powers Chen [C, (3.2) and Remark 4.2] gives a radial comparison and a stability estimate toward indicators. We use Aquila's bound on the polar volume [A, Lemma 3] and choice of center [A, Section 4], and include their derivations as needed below. The new step is an average over the height of the auxiliary lifted body with a gamma distribution, described in Section 3.1.

We found no earlier proof of the linear bound on the gaps, of the $L^1$ bound in Theorem 1, or of Corollary 7. On 28 December 2026 we searched arXiv, OpenAlex (with Crossref and Semantic Scholar where OpenAlex limited requests; the channel for citing works fell back to keyword matching), zbMATH Open, TheoremSearch, Zenodo, DataCite, the Hexagon preprint server, the Palomar registry, GitHub (repositories, code, issues and pull requests, and public trackers of AI-produced mathematics) and a collection of 230 public proof repositories, with the problem's names and with the objects in words ("linear midpoint deficit functional Mahler", "quantitative inverse Santaló inequality log concave", "sharp stability Hanner volume product" and others; the log is in the archive). The automated sweep did not return [A], so [A] and its repository were checked directly: the repository has no later commit to that manuscript. Zenodo searches for "functional Mahler" returned only [C] and an earlier record of the present author on the equality cases of the general functional Mahler inequality [P]. This is not a claim of priority.

# 2. Results

Let $n\ge1$ and let $f:\mathbb R^n\to\mathbb R\cup\{+\infty\}$ be even and convex with $0<I_f=\int e^{-f}<\infty$. Write
$$
 \begin{gathered}
 g=f^*,\qquad f^*(y)=\sup_x\{\langle x,y\rangle-f(x)\},\qquad
 \rho_f=e^{-f}/I_f,\\
 M=I_f I_g,\qquad \delta=1-\sqrt{4^n/M},\\
 d_f(x)=f(x)-2f(x/2)+f(0),\qquad \Delta(f)=\int_{\{f<\infty\}}d_f\,\rho_f .
 \end{gathered}
$$
Use the same conventions for $g$. A Hanner body is an invertible linear image of a polytope built from symmetric intervals by direct products and polars. An extremal potential has the form
$$
 h(T(u,v))=\|u\|_H+\iota_K(v),\qquad
 (u,v)\in\mathbb R^k\times\mathbb R^{n-k},                         \tag{1}
$$
where $T$ is a linear isomorphism, $H,K$ are Hanner bodies in the two factors, $\|\cdot\|_H$ is the gauge with unit ball $H$, and $\iota_K$ is zero on $K$ and infinite elsewhere. Either factor may be absent. Zero dimensional volumes are one.

**Theorem 1.** For every $n$ there is a finite constant $C_n$ such that for every $f$ as above, some $h$ of the form (1) satisfies
$$
 \boxed{\ \Delta(f)+\Delta(g)+
       \|\rho_f-\rho_h\|_1+\|\rho_g-\rho_{h^*}\|_1\le C_n\delta .\ } \tag{2}
$$
In particular the two approximations use mutually dual coordinates. For every fixed $n$ the power of $\delta$ cannot be increased, even for either the sum of the gaps or the sum of the distances taken separately.

The last sentence of Theorem 1 is Proposition 8 below. The proof gives no numerical value for $C_n$.

One can also measure the distance to an extremizer by compact bodies in dimension $n+1$. For a closed potential put
$$
 \mathcal B(f)=\{(x,s): f(x)-f(0)+|s|\le1\}.
$$
Use the lower semicontinuous closure for other potentials. For symmetric convex bodies write
$$
 d(P,Q)=\inf\{r\ge0:e^{-r}Q\subset P\subset e^r Q\}.
$$
There is no change of coordinates in $d$. The freedom to choose coordinates lies in (1).

**Corollary 7.** The same $h$ can be chosen in (2) to satisfy
$$
 d(\mathcal B(f),\mathcal B(h))+
 d(\mathcal B(g),\mathcal B(h^*))\le C_n\delta .                 \tag{23}
$$
Conversely for every $h$ in (1) the left side of (23) is at least $c_n\delta$ for some $c_n>0$. Thus the best simultaneous approximation by these two bodies is comparable to the deficit in every fixed dimension.

The lower bound in Corollary 7 concerns the sum of the two distances; neither distance alone bounds $\delta$ from above. For example, for $n=1$, $h(x)=|x|$ and $f=h+\iota_{[-1,1]}$ one has $\mathcal B(f)=\mathcal B(h)$, while $f^*(y)=(|y|-1)_+$ and $M=2(1-e^{-1})\cdot4=8(1-e^{-1})>4$.

Statements are numbered in one sequence. Lemmas 2–6 are stated and proved in Section 3, and the equations keep their numbers there; (23) is proved in Section 3.8.

**Proposition 8 (sharpness).** Let $n\ge1$ and, for $0<\varepsilon\le1$,
$$
 f_\varepsilon(x)=(|x_1|-\varepsilon)_++\sum_{i=2}^n|x_i|,
 \qquad g_\varepsilon(y)=\varepsilon |y_1|+\iota_{[-1,1]^n}(y).
$$
Then $g_\varepsilon=f_\varepsilon^*$, and with $M$, $\delta$ and $S=\Delta(f_\varepsilon)+\Delta(g_\varepsilon)$ computed for $f_\varepsilon$,
$$
 \frac{M}{4^n}=(1+\varepsilon)\frac{1-e^{-\varepsilon}}{\varepsilon},
 \qquad
 S=\frac{1-e^{-\varepsilon}}{1+\varepsilon},
$$
so that $\delta\sim\varepsilon/4$ and $S\sim\varepsilon$ as $\varepsilon\to0$. Moreover there is $c>0$, independent of $\varepsilon$, such that for small enough $\varepsilon$ the density $\rho_{g_\varepsilon}$ has $L^1$ distance at least $c\varepsilon$ from every extremal density $\rho_h$, $h$ of the form (1). Consequently the power of $\delta$ in (2) cannot be increased, for the sum of the gaps or for the sum of the distances taken separately.

For the gaps this is a one-coordinate variant of the example in [A, Remark on p. 3].

**Computational result 9.** The following identities, which Sections 3.2 and 3.6 prove by beta and gamma integrals, hold for every ordered split $k+l=n$ with $1\le n\le12$ (90 splits, including $k=0$ and $l=0$), and, where $m$ enters, every $1\le m\le8$ (720 cases); each is checked in exact rational arithmetic by two separately written programs.

(a) With $L=m+(n+1)/2$, the normalizers (7) satisfy $d!\,b_k^0a_l^0=m!L^n$.

(b) With $L=m+(n+1)/2$, the first derivatives of $e^tB_r(t)$ and $e^tA_r(t)$ in $1/L$ (first program) or in $1/m$ (second program) at $1/L=0$ are polynomials in $t$ that sum to zero, for $r=k$ and $r=l$; this is the cancellation behind (11).

(c) For $m=1$ and $L$ gamma distributed with shape $k+2$ and rate one, and for $r\in\{-1,0,1\}$ whenever the integrals converge: the mean of $\int B_k(t)\pi_k(t)t^r\,dt$ equals the $r$-th moment of the gamma law of shape $k+1$; the mean of $\int A_l(t)\pi_l(t)t^r\,dt$ equals the $r$-th moment of the gamma law of shape $l+1$, multiplied by $(k+2)/(k+1)$ when $r=\pm1$; and for $l=0$ the mean of $A_0(0)$ is $(k+2)/(k+1)$.

These finite checks are not used in the proof; Section 4 describes them and further exact tests.

# 3. Proofs

Figure 2 shows how the steps depend on each other. Sections 3.2–3.8 follow the order of the argument.

![Schematic map of the proof; the diagram contains no data. An arrow from X to Y means that the proof of Y uses X. The main chain runs down the middle column; the thin lines on the left carry the further uses of Lemma 2 (solid; through (8), (9), (10)), Lemma 3 (dashed) and Lemma 4 (dotted). Dashed boxes are cited results; section numbers say where each statement is proved. Proposition 8, which adapts the example of [A, Remark on p. 3], gives the sharpness sentence of Theorem 1.](figures/fig2_proof_map.pdf){width=100%}

## 3.1 Outline of the proof

An extremizer with a $k$-dimensional norm factor has normalized sublevel volume $t^k/k!$. The conjugate has exponent $n-k$. Dividing the two lifted integrals by their values on these powers makes the comparison exact for every auxiliary dimension. The error in the midpoint estimate is then bounded by a multiple of the deviation of the sublevel volumes from these powers.

If that deviation were much larger than $\delta$, the midpoint gaps would be negligible on its scale. Kim's theorem in dimension $n+1$ then allows us to describe the leading changes of the two types of facets in a product. The relative change of volume is concave as a function of $\log t$. Averaging the one-coordinate lift at a gamma distributed scale tests precisely this concavity. The primal integral is preserved, while the dual integral sees a random translation of $\log t$ with mean zero. The resulting strict loss rules out every nonconstant change. We keep track of possible concentrations at both ends of the scale interval.

## 3.2 Sublevel volumes and the two lifts

Replace $f$ by its lower semicontinuous closure and subtract its value at the origin. Epigraph closure preserves the conjugate and changes the potential only on the boundary of the domain, a null set. Indeed the convex domain has positive measure, so by symmetry it contains a ball about zero, and the function is continuous on the interior. Dilation preserves null sets, which also deals with the argument $x/2$. Adding a constant subtracts it from the conjugate and leaves all terms in (2) unchanged. Hence we use a closed pair $g=f^*$, $f=g^*$ by convex duality, with both minima zero at zero.

For $t>0$ let
$$
 P_f(t)=\{x:f(x)\le t\},\qquad Y_f(t)=\frac{|P_f(t)|}{I_f},\qquad
 \pi_k(t)=\frac{t^k}{k!},\qquad \omega(t)=(1+t)^{-n-3}.
$$
Every positive sublevel is a symmetric convex body. It contains a ball and finite volume excludes unboundedness. For $0<s\le t$,
$$
 P_f(s)\subset P_f(t)\subset(t/s)P_f(s).                         \tag{3}
$$
In particular $f$ has a lower bound $a|x|-b$ with $a>0$, so $g$ is finite near zero. A ball where $f$ is bounded gives a similar lower bound for $g$, whence $0<I_g<\infty$. For both functions,
$$
 0\le Y_f(t)\le e\max(1,t)^n,\qquad
 \int_0^\infty e^{-t}Y_f(t)\,dt=1,\qquad 0\le\Delta(f)\le n.     \tag{4}
$$
The volume bound uses $I_f\ge e^{-1}|P_f(1)|$, and the identity follows by integrating in layers. For the last assertion $0\le d_f\le f$ and $I_{a f}\ge a^{-n} I_f$ for $a\ge1$ by convexity. Differentiate from the right at one, justified by the linear lower bound.

Fix any $k\in\{0,\ldots,n\}$ and put $l=n-k$. Define
$$
 D_f(t)=Y_f(t)-\pi_k(t),\quad D_g(t)=Y_g(t)-\pi_l(t),\quad
 D=\int_0^\infty (|D_f|+|D_g|)\omega\,dt,\quad S=\Delta(f)+\Delta(g).
                                                                    \tag{5}
$$
Thus $\int e^{-t}D_f(t)\,dt=\int e^{-t}D_g(t)\,dt=0$. The profiles $Y$ and the gaps are unchanged by invertible linear substitutions. For (1), the sublevels in product coordinates are $tH\times K$ and $I_h=k!|\det T||H||K|$. The dual is an indicator on $H^\circ$ plus the gauge of $K^\circ$ in the inverse transpose coordinates. Thus $D=0$ for this pair.

### Lifted volume comparison

For an integer $m\ge1$, $d=n+m$ and $L>0$, set
$$
 B_f=\{(x,z)\in\mathbb R^n\times\mathbb R^m:f(x)+L\|z\|_\infty\le L\},
 \qquad R_f=\frac{d!\,|B_f||B_f^\circ|}{4^d}.
$$
We have $R_f\ge1$ by [O]. The polar uses the inequality $\langle X,Y\rangle\le1$. Define
$$
 \begin{aligned}
 b_f&=I_f^{-1}\int(1-f/L)_+^m,\qquad
 a_g=I_g^{-1}\int (1+g/L)^{-d-1},\\
 J_g&= I_g^{-1}\int_{\{g<\infty\}}(1+g/L)^{-d-1}\min(d_g/L,1).
 \end{aligned}
$$
An infinite argument contributes zero in the weights. Cube sections and [A, Lemma 3] give
$$
 |B_f|=2^m I_f b_f,\qquad
 |B_f^\circ|\le\frac{2^m I_g}{m!L^n}(a_g-J_g).                  \tag{6}
$$

For completeness, put $F(y)=\max_{f(x)\le L}(\langle x,y\rangle-f(x))$. The support of $B_f$ at $(r y/L,r w)$ with $\|w\|_1=1$ and $r>0$ is $r(1+F(y)/L)$. Integrating over orthants gives
$$
 \frac{m!L^n}{2^m}|B_f^\circ|=\frac md\int (1+F/L)^{-d}.
$$
Indeed the Jacobian on each orthant is $r^{d-1}/L^n$ in $y,r$ and the $m-1$ free simplex coordinates, whose simplex has volume $1/(m-1)!$. The Lipschitz function $F$ grows at least linearly at infinity because $P_f(L)$ contains a ball. At differentiability points any maximizer equals $x=\nabla F(y)$, and $\langle y,x\rangle=F+f(x)$. Integrating the divergence of $y(1+F/L)^{-d}$ therefore gives
$$
 \frac md\int (1+F/L)^{-d}
   =\int(1+F/L)^{-d-1}\big(1-f(\nabla F)/L\big).
$$
The flux on radius $r$ is $O(r^{n-d})$ and the divergence is bounded in absolute value by $(n+d)(1+F/L)^{-d}$. If $f(x)=L$ the integrand on the right vanishes. Otherwise $x$ is an unrestricted maximizer by moving a small distance toward any purported better point. Thus $F(y)=g(y)$ and $x\in\partial g(y)$. The subgradient inequality at $y/2$ gives $f(x)\ge d_g(y)$, proving (6).

### Exact centering at a split pair

For an integer $0\le r\le n$ define
$$
 \begin{aligned}
 b_r^0&=\frac{m!L^r}{(m+r)!}, & a_r^0&=\frac{(d-r)!L^r}{d!},\\
 B_r(t)&=\frac{m}{L b_r^0}(1-t/L)_+^{m-1},
 & A_r(t)&=\frac{d+1}{L a_r^0}(1+t/L)^{-d-2}.
 \end{aligned}                                                   \tag{7}
$$
At $m=1$ the power with exponent zero means $\mathbf1_{\{t<L\}}$. We distinguish the body $B_f$ from the scalar kernel $B_r$ by its subscript. Integration in layers gives $b_f/b_k^0=\int B_k Y_f$ and $a_g/a_l^0=\int A_l Y_g$. The beta integrals give $\int B_r\pi_r=\int A_r\pi_r=1$ and
$b_k^0a_l^0=m!L^n/d!$. Integrals of the level kernels without limits are over $(0,\infty)$.

**Lemma 2.** For every $m,L$ and either assignment $(f,k),(g,l)$,
$$
 2\big((1-\delta)\sqrt{R_f}-1\big)+J_g/a_l^0
       \le \int B_k D_f+\int A_l D_g.                             \tag{8}
$$
In particular $M\ge4^n$. At $L=m+(n+1)/2$ and all sufficiently large $m$,
$$
 S\le C(n)\big(L\delta+D/L\big).                                 \tag{9}
$$
For every fixed $m,L$ along a sequence with $\delta\to0$, $D\to0$,
$$
 0\le R_f-1\le C(n,m,L)(\delta+D).                                \tag{10}
$$

**Proof.** Equation (6) gives
$(1-\delta)^2 R_f\le (b_f/b_k^0)((a_g-J_g)/a_l^0)$.
Taking square roots and using the arithmetic mean gives (8). For fixed scales both kernels divided by $\omega$ are bounded, giving (10) once nonnegativity of $\delta$ is established.

Put $\kappa=(n+1)/2$ and take $L=m+\kappa$. Then
$$
 |B_r(t)+A_r(t)-2e^{-t}|\le C(n)L^{-2}\omega(t).                 \tag{11}
$$
Indeed $A_r$ and $B_r$ are the values at $z=1/L$ and $z=-1/L$ of
$$
 (1+\kappa z)\prod_{i=n-r+1}^{n}(1+(i-\kappa)z)
               (1+zt)^{-1/z-\kappa-1},
$$
using zero where $1+zt\le0$ and the continuous value at zero. For $z<0$ the product indices reverse by $i\mapsto n+1-i$. The second derivative in $z$ is bounded by $C(n)\omega(t)$ for small enough $|z|$. To see this, use
$\log(1+zt)/z=\int_0^t(1+zv)^{-1}\,dv$.
Its derivatives of orders one and two are bounded by $t^2/b^2$ and $2t^3/b^3$ with $b=\min(1,1+zt)>0$. Differentiating the displayed expression thus costs at most a factor $C(n)(1+t)^4 b^{-4}$ on its last power. For $z<0$ that power times $b^{-4}$ is at most $e^{-t/2}$ when $|z|$ is small, and the zero extension has two continuous derivatives at the cutoff. For $0<z\le z_0$ it is at most $(1+z_0t)^{-1/z_0}$ with $1/z_0>n+8$. Taylor's formula proves (11).

Use (8) twice, interchanging the assignments. Since $1-\delta>0$ and $R_f,R_g\ge1$, equations (4), (5) and (11) give
$$
 -4\delta+J_f/a_k^0+J_g/a_l^0\le C(n)D/L^2 .
$$
Sending $m$ to infinity gives $\delta\ge0$. Also $\min(d_g/L,1)\ge d_g/(L+g)$, and $e^t(1+t/L)^{-L-\kappa-1}$ has its minimum at $t=\kappa+1$, bounded below uniformly for large $L$. As $d+1=L+\kappa$ and $a_l^0\to1$, we get $J_g/a_l^0\ge c(n)\Delta(g)/L$, and likewise for $f$. This proves (9) and completes the proof. $\square$

## 3.3 The limiting pair

We recall why $\delta=0$ forces (1), following [A, Section 2]. By (9), $S=0$. Continuity gives $f(x)=2f(x/2)$ in the interior of its domain. Equality at this midpoint forces affinity on $[0,x]$. A subgradient at $x/2$ then belongs to $Z_g=\{g=0\}$ and its pairing with $x$ is $f(x)$. With $h_Z$ denoting a support function, conjugacy gives $f\ge h_{Z_g}$ everywhere. Lower semicontinuity extends equality from the interior to its closure, since $Z_g$ is compact. The same holds with the roles reversed. Consequently
$$
 f=h_{Z_g}+\iota_P,\qquad g=h_{Z_f}+\iota_Q
$$
with $P,Q$ the closed domains. Let $V=\operatorname{span} Z_f=(\operatorname{span}Z_g)^\perp$ using that $P$ contains a ball and $Z_f=P\cap(\operatorname{span}Z_g)^\perp$. Let $U$ consist of directions of lines through zero in $P$. Each such direction acts by translations on $P$ by taking limits of convex combinations with points far along the line. Thus $U$ is a subspace and $U\cap V=\{0\}$ by boundedness of $Z_f$.

The projection of $P$ onto $U^\perp$ equals $P\cap U^\perp$ and is bounded, since an unbounded sequence would yield a further line by symmetry and compactness of unit directions. Thus $g$ is finite on $U^\perp$. Its formula forces $U^\perp\cap V^\perp=\{0\}$ by compactness of $Z_g$. Hence $U\oplus V=\mathbb R^n$, $P=U+Z_f$, and $h_{Z_g}$ restricts to a norm on $U$. With $H$ its unit ball, $K=Z_f$, and $k=\dim U$, the product is
$k!|H||H^\circ|\,l!|K||K^\circ|$
in product coordinates, since the two Jacobians cancel. By [O, Theorem 1.1] both factors attain their bounds precisely for Hanner bodies. This also proves sufficiency.

**Lemma 3.** From any sequence with $\delta\to0$ one may, by linear changes of variables and passage to a subsequence, obtain convergence of all positive sublevel bodies of the two potentials to those of a fixed complementary pair (1) and its conjugate. For these $k,l$ one has $D\to0$. For fixed $R>0$ the bodies $B_f$ with $m=1,L=R$ converge to the corresponding lift of (1), and similarly for $g$.

**Proof.** In $P_f(1)$ choose $n$ vectors of maximal absolute determinant and send them to the coordinate basis. The transformed set contains the unit cross-polytope and lies in the unit cube by maximality. Also $P_f(1)^\circ\subset P_g(1)\subset 2P_f(1)^\circ$ by (3) and conjugacy. Apply dual coordinate changes throughout. For every fixed $t>0$, (3) bounds these sets between two balls of positive radii uniformly in the sequence. Take Hausdorff limits on the positive rationals by compactness of the uniformly bounded, equicontinuous support functions on the sphere. Equation (3) then gives convergence for every $t>0$ and continuity in $t$. The limiting sets are sublevels of closed even convex functions $f_0,g_0$ by nesting, continuity and the convex inclusion for interpolated levels. Equivalently take the infimum of levels containing each point, with empty infimum infinite.

Along any convergent sequence of points the lower limit of the function values dominates the limiting function there, by containment in every higher sublevel on a realizing subsequence. Each point of finite value can also be approximated with convergent values by approaching it through slightly higher sublevels. These facts give $g_0\ge f_0^*$ by passage in the defining inequality. For $f_0^*(y)<\infty$ and $0<\alpha<1$, take $a$ so large that $\alpha(a+f_0^*(y))<a$. Then $\alpha h_{P_{f_j}(a)}(y)<a$ eventually. By (3) the supremum for $g_j(\alpha y)$ may be taken on $P_{f_j}(a)$, since outside it the value is negative. Taking a convergent subsequence of maximizers gives $g_0(\alpha y)\le f_0^*(\alpha y)$. Let $\alpha\uparrow1$ to get $g_0=f_0^*$.

The uniform volume bounds and layer integration give convergence of $I_f,I_g$. The limiting functions are integrable in the exponential sense and their product attains equality and we can put it in product coordinates by a fixed further change. Now (4) gives $D\to0$ by dominated convergence. Convergence of the lifts follows from the two approximation properties above. Indeed every limit of points in the lifts belongs to the limit lift, and points with strict height inequality admit approximations in the lifts. These points are dense by contraction toward zero. $\square$

## 3.4 Aligning a bounded portion of the epigraph

Work along the subsequence of Lemma 3, with limit
$f_0(u,v)=\|u\|_H+\iota_K(v)$, $\dim H=k$, $\dim K=l$. All estimates on a fixed height interval may depend on its upper endpoint and the limiting bodies. Write $E_j=\delta_j+D_j$, where the subscript on $D$ denotes (5) for this pair of dimensions.

**Lemma 4.** Fix $R>0$. After passage to a subsequence and linear changes in the original $n$ coordinates tending to the identity, for some fixed $C$ and $0<t\le R$,
$$
 \begin{split}
 P_{f_j}(t)&\subset(t+CE_j)H\times(1+CE_j)K,\\
 P_{f_j}(t)&\supset(t-CE_j)H\times(1-CE_j)K\qquad(t\ge CE_j).
 \end{split}                                                      \tag{12}
$$
Moreover $I_{f_j}=I_{f_0}+O(E_j)$ in these coordinates. The lemma applies separately to $g_j$ with dimensions exchanged.

**Proof.** The lift for $m=1,L=R$ tends to the polytope
$$
 P=\{(u,v,s):\|u\|_H+R|s|\le R,\ v\in K\}.
$$
This is a Hanner body, since forming the convex hull of bodies in complementary subspaces is dual to taking products of their polars. By (10) the relative volume product excess is $O(E_j)$. Kim's Main theorem [K] bounds the Banach–Mazur distance to the nearest Hanner polytope minus one by a constant times this excess for bodies sufficiently close to that class. We use this only in dimension $n+1$. There are finitely many linear types in that dimension. Along a subsequence the approximating type is fixed and equivalent to $P$. Indeed the maps giving the inclusions and their inverses are bounded by the uniform inner and outer radii, so a limiting map identifies the two polytopes.

Consequently there are maps $T_j\to I$ such that
$(1-O(E_j))P\subset T_j B_{f_j}\subset(1+O(E_j))P$,
after composing with the inverse of a limiting identification. We justify keeping the auxiliary coordinate fixed. Let $J(u,v,s)=(u,v,-s)$. The matrices $W_j=T_jJT_j^{-1}J$ tend to the identity and map $P$ between the same two dilates up to the constants, by the reflection invariance of both bodies. Then $W_j-I=O(E_j)$. Otherwise divide by $\|W_j-I\|$ along a subsequence with $E_j=o(\|W_j-I\|)$ and take a matrix limit $W$ of norm one for these normalized differences. For each vertex $x$ and incident supporting functional $a$ with $a(x)=1$, applying the upper inclusions for $W_j$ and $W_j^{-1}$ gives $a(Wx)=0$. Incident normals span the dual space at a vertex, and the vertices span the space. This contradicts $\|W\|=1$.

Thus $T_jJ-JT_j=O(E_j)$ and the off-diagonal blocks mixing the two coordinate groups are $O(E_j)$. Dropping them costs $O(E_j)$ in Hausdorff distance, hence also in dilation because $P$ contains a ball. The remaining scalar in the last coordinate is $1+O(E_j)$ since both projections are $[-1,1]$ and the maps tend to the identity. Replace that scalar by one. Apply the resulting original-coordinate transformation to the sublevel sets, so that $f_j$ is composed with its inverse. Sections at $s=1-t/R$ now give (12). On $[R/3,2R/3]$ the volumes differ from $|H||K|t^k$ by $O(E_j)$. Their ratios to $I_{f_j}$ differ from $\pi_k$ in integral by $O(D_j)$ there. Integrating gives the assertion about $I_{f_j}$. $\square$

One useful consequence of (12) for $R=2$ is the global bound
$$
 P_{f_j}(t)\subset
 \big(t+C E_j(1+t)\big)H\times\big(1+C E_j(1+t)\big)K
                  \qquad(t>0).                                  \tag{13}
$$
For $t\ge1$ scale a point $(u,v)$ down by $t$ to estimate $u$. For $v\ne0$, mix the point with $(0,(1-CE_j)v/\|v\|_K)$ at level $1/2$, giving the original point weight $1/(2t-1)$. The combination lies at level at most one. The upper inclusion there gives the asserted estimate for $\|v\|_K$, increasing $C$ if necessary. In particular
$$
 (D_{f_j}(t))_+\le C E_j(1+t)^n .                                \tag{14}
$$
Indeed take volumes in (13), expand the powers, and use Lemma 4 for the denominator. This estimate holds independently of the coordinates.

## 3.5 Shape of a possible leading deviation

We will prove that $D_j=O(\delta_j)$ along the sequence of Lemma 3. If this fails, pass to a subsequence with
$$
 \varepsilon_j=D_j>0,\qquad \delta_j=o(\varepsilon_j).
$$
By (9), dividing by $\varepsilon_j$, taking the upper limit for each fixed large $m$ and then sending $m$ to infinity gives
$$
 \Delta(f_j)+\Delta(g_j)=o(\varepsilon_j).                        \tag{15}
$$
Put $U_j(t)=D_{f_j}(t)/\varepsilon_j$. The corresponding quantity for $g_j$ will be treated in precisely the same way. Here $E_j=(1+o(1))\varepsilon_j$.

**Lemma 5.** After passage to a subsequence, $U_j(t)\to U(t)=\pi_k(t)W_f(t)$ for every $t>0$, with convergence in $L^1$ on compact subintervals of $(0,\infty)$. The function
$$
 s\longmapsto W_f(e^s)
$$
is concave on $\mathbb R$. If it is affine, it is constant. If $k>0$, $U_j$ are uniformly bounded near zero. For all $k$, their positive parts are bounded by $C(1+t)^n$.

**Proof.** Work on $0<t<R$ with the coordinates from Lemma 4. On compact subintervals (12) bounds $U_j$ uniformly. If $k\ge1$ the bound holds also down to zero, since the missed inner volume for $t<C E_j$ is at most $C' t^k=O(\varepsilon_j)$. The positive part bound is (14). After passage to a subsequence suppose that
$$
 (I_{f_j}/I_{f_0}-1)/\varepsilon_j\longrightarrow c.
$$

### The norm factor

When $k>0$ let $u$ vary over the open cone on the relative interior of a facet of $H$, with $0<\|u\|_H<R$, and let $v\in\operatorname{int}K$. The functions
$$
 a_j(u,v)=\big(f_j(u,v)-\|u\|_H\big)/\varepsilon_j
$$
are convex there wherever finite because the subtracted function is linear on the cone. They are eventually uniformly bounded on each compact subset by (12), using levels $\|u\|_H\pm C'\varepsilon_j$. Hence a subsequence converges locally uniformly to a convex function $a$. Here and below local boundedness of convex functions gives local equicontinuity by bounding secant slopes on slightly larger balls. There are only finitely many facets, so use a common subsequence.

By (15) and the local positive lower bound for the densities,
$a(u,v)=2a(u/2,v/2)$ throughout these sets. Indeed their difference is the locally uniform limit of $d_{f_j}/\varepsilon_j\ge0$ and has zero integral on every compact ball. This makes $a$ homogeneous on rays within the indicated range. To see this, on such a ray the values at $r,r/2,r/4$ are proportional to the three radii. Convexity gives linearity on the whole interval between the extremes, and iterating covers all smaller radii.

### The bounded factor

When $l>0$ let $v$ lie in the relative interior of a facet of $K$, written $\lambda(v)=1$ with $\lambda\le1$ on $K$. Choose $e$ on that facet. For $\|u\|_H<t<R$ define the rescaled displacement
$$
 b_j(u,v,t)=\varepsilon_j^{-1}
    \sup\{r:(u,v+r e)\in P_{f_j}(t)\}.
$$
On compact subsets these are eventually finite, concave in $(u,v,t)$ by convexity of the epigraph, and uniformly bounded by (12). Indeed along $v+r e$ the supporting inequalities of the inner and outer dilates give bounds of order $\varepsilon_j$ on the two sides, with all other facet inequalities slack near $v$. Extract locally uniform limits $b$ on all such facets.

Each $b$ is independent of $t$. Otherwise for some $t_2>t_1>\|u\|_H$ there is a strict increase, by nesting. On a small compact patch of positive measure in $(u,v)$ the increase is bounded below and $t_1-\|u\|_H$ stays positive. The layer between the two graphs then has volume at least $c'\varepsilon_j$ for some $c'>0$, by the constant Jacobian of $(v,r)\mapsto v+r e$ in facet coordinates. On this layer $t_1<f_j\le t_2$, except possibly on its boundary. Indeed the sections are intervals and contain the lower graph at level $t_2$. At half the argument, (12) gives
$f_j(u/2,(v+r e)/2)\le\|u\|_H/2+O(\varepsilon_j)$
uniformly. The density and the midpoint gap are therefore bounded below by positive constants on a layer of this volume, contradicting (15). Write the limit as $b(u,v)$. In particular it is concave in $u$ for $\|u\|_H<R$, by taking a common larger level.

### Variation of the sublevel volume

Let $\theta,\zeta$ have cone probability measure on $\partial H,\partial K$ respectively, meaning the radial projection of uniform volume in the body. Let $X,V$ be uniform in $H,K$ respectively. Take all variables independent and omit terms multiplied by a zero dimension. For fixed $0<t<R$ the relative change of sublevel volume gives
$$
 W_f(t)=-c-\frac{k}{t}\,\mathbb E\,a(t\theta,V)
                    +l\,\mathbb E\,b(tX,\zeta).                 \tag{16}
$$
We detail the differentiation because edges can move. By (12) the symmetric difference from $tH\times K$ is confined to the two radial strips
$|\|u\|_H-t|\le C'\varepsilon_j$ and $|\|v\|_K-1|\le C'\varepsilon_j$
inside the outer product, with absent strips omitted. Their intersection has volume $O_t(\varepsilon_j^2)$. In the strip of $H$ we can integrate with $v\in K$ instead of the slightly enlarged body at this cost. For almost every $\theta,v$ in the indicated measures the outer radius in direction $\theta$ equals
$t-\varepsilon_j a(t\theta,v)+o(\varepsilon_j)$
by local uniform convergence, evaluating $f_j=t$ at that endpoint. The endpoint lies in an open set where $f_j$ is finite by (12).

In the other strip integrate over $u\in tH$. For almost every $u,\zeta$ the outer radius in direction $\zeta$ equals $1+\varepsilon_j b(u,\zeta)+o(\varepsilon_j)$. Indeed a radial endpoint $(1+r)\zeta$ has facet coordinate $v=(1+r)\zeta-r e$ and height $r$. The coordinate tends to $\zeta$ and $r=\varepsilon_j b_j(u,v,t)$ since the point is on the upper graph. For this last assertion, along the line in direction $e$ the lower side at distance $C''\varepsilon_j$ is interior by (12) for large $C''$. A point strictly between that interior point and the upper endpoint is interior as well. Facet edges have cone measure zero.

The radial volume elements are $k|H|r^{k-1}\,dr$ and $l|K|r^{l-1}\,dr$ times the cone measures. The signed volume change on each ray within its strip, divided by $\varepsilon_j$, is uniformly bounded for fixed $t$, whether or not the whole ray section meets the inner product. Dominated convergence thus gives the two terms in (16) after division by $|H||K|t^k$. The denominator $I_{f_j}$ contributes $-c$. This proves pointwise convergence, and the local bounds give the asserted integral convergence.

The last term of (16) is concave and nonincreasing in $t$ by concavity of $b$ and symmetry of $X$. The preceding term is concave and nonincreasing in $1/t$. Indeed write $\sigma=1/t$. On any compact interval of allowed $\sigma$ choose $t_0>0$ with $t_0<R$ and $t_0\sigma<1$. Homogeneity gives
$$
 \sigma a(\theta/\sigma,V)=a(t_0\theta,t_0\sigma V)/t_0 .
$$
Its expectation is convex and nondecreasing in $\sigma$ by symmetry of $V$. This proves the claim about the negative term. Both terms are therefore concave after $t=e^s$, since $e^s,e^{-s}$ are convex. A concave nonincreasing function composed with a strictly convex exponential gives a strict midpoint inequality whenever the endpoint values differ. In fact the value at the exponential of the midpoint is at least the value at the arithmetic mean of the two exponential arguments. Equality throughout would imply affinity between those arguments and constancy up to their arithmetic mean, hence equal endpoint values. Thus an affine sum forces both terms to be constant.

Take $R$ through the integers greater than one and use diagonal subsequences, also for $g_j$. The coordinates can change with $R$ since the scalar profiles themselves are invariant. Their limits agree on all overlaps. This proves the lemma. $\square$

## 3.6 Averaging over the height

**Lemma 6.** Along a subsequence converging as in Lemma 3 one has $D_j=O(\delta_j)$ for the dimensions of its limiting pair.

**Proof.** Continue the contradiction assumption of Section 3.5. Use $U_j,U$ as in Lemma 5 and write $V_j,V$ for the corresponding scaled errors for $g_j$, so $V(t)=\pi_l(t) W_g(t)$. In this section $V$ denotes a function, not a random point. Pass to weak limits of the signed measures $\omega U_j\,dt,\omega V_j\,dt$ on the compactification $[0,\infty]$, identified with $[0,1]$ by $t\mapsto t/(1+t)$. Their total variations sum to one. By Lemma 5 the limits have the form
$$
 \omega U\,dt-\alpha_f\,\delta_0-\beta_f\,\delta_\infty,\qquad
 \omega V\,dt-\alpha_g\,\delta_0-\beta_g\,\delta_\infty,           \tag{17}
$$
where $\delta_x$ is unit point mass. The four coefficients are nonnegative since the positive parts are dominated by $C(1+t)^{-3}\,dt$. Moreover $\alpha_f=0$ if $k>0$, and $\alpha_g=0$ if $l>0$. Testing against $e^{-t}/\omega(t)$ yields
$$
 \int e^{-t}U(t)\,dt=\alpha_f,\qquad
 \int e^{-t}V(t)\,dt=\alpha_g .                                  \tag{18}
$$

Take $m=1$. For any fixed $L>0$ the two kernels in (8) are
$$
 B_k(t)=\frac{(k+1)!}{L^{k+1}}\mathbf1_{\{t<L\}},\qquad
 A_l(t)=\frac{(n+2)!}{(k+1)!\,L^{l+1}}(1+t/L)^{-n-3}.
$$
Dividing (8) by $\varepsilon_j$ and passing to the limit gives
$$
 0\le
 \int B_k U-\alpha_f B_k(0)
 +\int A_l V-\alpha_g A_l(0)-\beta_g\,\frac{(n+2)!}{(k+1)!}L^{k+2}.
                                                                    \tag{19}
$$
Here we used $R_{f_j}\ge1$, $J_{g_j}\ge0$ and $\delta_j=o(\varepsilon_j)$. The ratios of the kernels to $\omega$ are bounded for fixed $L$. The jump at $L$ causes no difficulty because of local $L^1$ convergence. The coefficient of $\beta_g$ is the limit of $A_l/\omega$ at infinity.

Average (19) over $L$ with density $e^{-L}L^{k+1}/(k+1)!$, the gamma law of shape $k+2$ and rate one. We do this **after** taking the limit at fixed $L$. The mean of $B_k(t)$ is $e^{-t}$, including at zero. Thus the primal terms cancel by (18). Let $X$ and $Y$ be independent gamma variables of shapes $l+1$ and $k+2$, also of rate one, independent of $L$. For fixed $L$,
$$
 A_l(t)\pi_l(t)\,dt=\operatorname{Law}(LX/Y)(dt).                \tag{20}
$$
This follows by substituting $x=ty/L$ in their joint density and integrating $y$. The variable $Z=L/Y$ has $\mathbb E\log Z=0$ and full support on $(0,\infty)$ since $L,Y$ are identically distributed and independent.

All the averages in (19) exist absolutely. For the primal part this follows from (18) with absolute integrability. For the dual part, $|V(t)|\le C t^{l-1}$ near zero if $l\ge1$ by (12) and the bound on $I_{g_j}$, taking the limit at each fixed $t$. If $l=0$ the same reasoning gives $|V(t)|\le C$ there. Thus near zero $|W_g(t)|$ is bounded by $C/t$ for $l\ge1$ and by $C$ otherwise. In the former case $\mathbb E(XZ)^{-1}<\infty$. For $t\ge1$ the bound $A_l(t)\le C(n)L^{k+2}\omega(t)$ and finite total variation suffice. A nonzero $\alpha_g$ is possible only for $l=0$. In that case $\mathbb E A_0(0)=(k+2)/(k+1)>1$. A zero atom term is omitted before averaging.

By concavity from Lemma 5, conditioning on $X$ gives
$$
 \mathbb E W_g(XZ)\le\mathbb E W_g(X)=\int e^{-t}V(t)\,dt=\alpha_g .
                                                                    \tag{21}
$$
Equality is necessary in (21), since the zero atom subtracts strictly more than $\alpha_g$ when positive and the infinity atom has a strictly positive coefficient in the subtracted term of (19). Thus both atoms for $g$ vanish. Equality in the concavity inequality forces $s\mapsto W_g(e^s)$ to be affine on the real line. Indeed for almost every $X$ any supporting line at $\log X$ must agree with the concave function on the support of $\log X+\log Z$, which is the whole line. By Lemma 5 the function is constant, hence zero by (18).

Interchanging the roles and using the gamma law of shape $l+2$ gives the same conclusions for $f$. The weak limits in (17) are both zero. The positive parts converge in integral to zero by the domination in (17) and pointwise convergence. Testing the signed measures against one shows that their negative parts do also. This contradicts total variation sum one and proves Lemma 6. $\square$

## 3.7 One linear map for both densities

**Proof of Theorem 1.** Suppose no uniform constant works. Take a sequence for which (2) fails for every $h$ with $C_n$ replaced by $j$. By (4) the left side is at most $2n+4$, so $\delta_j\to0$, and we may exclude equality by Section 3.3. Use Lemmas 3 and 6. For the limiting dimensions $D_j=O(\delta_j)$, and (9) at one fixed large $m$ gives $S_j=O(\delta_j)$.

Apply Lemma 4 to $f_j$ at $R=2$ and use only its change of coordinates, with the inverse transpose on $g_j$. Drop $j$ from the notation and write $\eta=C\delta_j$ with $C$ large enough for (13). We have
$$
 I_f=I_{f_0}+O(\eta),\qquad I_g=I_{g_0}+O(\eta),
$$
the latter by $I_f I_g=4^n/(1-\delta_j)^2$. From (13) the excess volume of $P_f(t)$ outside $tH\times K$ is at most $C'\eta(1+t)^n$. Layer integration bounds $\int(e^{-f}-e^{-f_0})_+$ by $O(\eta)$. The integral difference controls the opposite part.

For $(z,w)$ in the dual coordinates put $a=h_H(z)$ and $b=h_K(w)$. By (13) and the definition of the conjugate,
$$
 g(z,w)\le b+\eta(a+b)\qquad\text{if}\qquad
                   (1+\eta)a+\eta b\le1.                         \tag{22}
$$
Indeed for $f(u,v)=t$ the pairing minus $t$ is at most $b+\eta(a+b)+t((1+\eta)a+\eta b-1)$, extending the inclusion to level zero by a limit. The limiting dual density before normalization is $\mathbf1_{\{a\le1\}}e^{-b}$. At fixed $w$ the fraction of $H^\circ$ excluded by the condition in (22) is at most $(k+1)\eta(1+b)$. For $k>0$ use $1-((1-\eta b)_+/(1+\eta))^k$ and for $k=0$ use $\mathbf1_{\{\eta b>1\}}$. Within the condition and $a\le1$, the positive part of $e^{-g_0}-e^{-g}$ is at most $\eta(1+b)e^{-b}$. Since $\int(1+b)e^{-b}\,dw$ is finite, the missing integral is $O(\eta)$. Again the mass difference controls the other part. Normalizing and undoing the coordinate changes proves (2) along this subsequence with a fixed constant, a contradiction. The extremizer is the image of $f_0$ under the inverse changes. This argument proves existence of $C_n$ without a numerical value. $\square$

### Proof of Proposition 8

Use the one-coordinate variant of the example in [A, p. 3]. For $0<\varepsilon\le1$ put
$$
 f_\varepsilon(x)=(|x_1|-\varepsilon)_++\sum_{i=2}^n|x_i|,
 \qquad g_\varepsilon(y)=\varepsilon |y_1|+\iota_{[-1,1]^n}(y).
$$
These are conjugates. The midpoint gap on the primal side is $\min\{(|x_1|-\varepsilon)_+,\varepsilon\}$ and on the dual side is zero. Integration gives
$$
 \frac{M}{4^n}=(1+\varepsilon)\frac{1-e^{-\varepsilon}}{\varepsilon},
 \qquad
 S=\frac{1-e^{-\varepsilon}}{1+\varepsilon}.
$$
Thus $\delta\sim\varepsilon/4$ and $S\sim\varepsilon$.

Even the dual density alone has $L^1$ distance at least $c\varepsilon$ from every extremal density for small enough $\varepsilon$. To see this, suppose that the comparison density is uniform on any body. Translate points on the cube with $0\le y_1\le1/4$ by $3/4$ in the coordinate $y_1$. The paired values of $\rho_{g_\varepsilon}$ differ by at least $c\,2^{-n}\varepsilon$ and each is at least $e^{-1}2^{-n}$. Either both points are in the comparison body, where the approximating values agree, or at least one value is replaced by zero. Integration over the disjoint pairs gives the claim.

For an extremal probability density $\rho$ with a positive dimensional norm factor of dimension $r$, the random variable $-\log\rho$ under $\rho$ is a constant plus a gamma variable of shape $r$ and rate one, by integrating the norm sublevels. Its density is bounded by one, since it is a convolution of $r$ unit exponential densities. Such densities stay a fixed positive $L^1$ distance from the uniform density on the cube. Otherwise take a sequence converging to that uniform density in $L^1$. On the cube the relative density tends to one in uniform probability, hence also in probability under the approximating measures by the $L^1$ bound, and their mass outside tends to zero. The negative logarithm would concentrate near $n\log 2$, impossible for densities bounded by one. As $\rho_{g_\varepsilon}$ tends to the cube density, this proves the other case. Together these examples establish the optimal exponent in (2).

## 3.8 Simultaneous stability of the two lifted bodies

We prove Corollary 7, stated in Section 2 with the definitions of $\mathcal B$ and $d$.

**Proof.** Start with the upper bound. For the compactness argument of Section 3.7 we can include the two distances in the left side of (2). Their sum is uniformly bounded for some choice of $h$. Indeed use the maximal determinant position of Lemma 3, and the estimate
$$
 \tfrac12\big(P_f(1)\times[-1,1]\big)
        \subset\mathcal B(f)\subset P_f(1)\times[-1,1]
$$
and its dual counterpart. Both bodies then lie between balls of radii depending only on $n$. Use a fixed extremizer in these coordinates. Consequently a sequence violating the combined estimate must again have $\delta_j\to0$.

Continue in the primal coordinates and notation of Section 3.7. Lemma 4 at $R=2$ gives (23) for the primal term by taking sections at $t=1-|s|$. On the dual side, (22) gives for $4\eta\le t\le1$
$$
 (1-4\eta)H^\circ\times(t-4\eta)K^\circ\subset P_g(t).
$$
We will show $P_g(t)\subset(1+C\eta)H^\circ\times(t+C\eta)K^\circ$ for $0\le t\le1$, using the zero sublevel at $t=0$. These two inclusions give (23) for the dual term by the same section argument.

For the bound on $b=h_K(w)$, use $u=0$, $v\in(1-C\eta)K$ at primal level $C\eta$ in (12). Conjugacy gives $(1-C\eta)b\le t+C\eta$. For $a=h_H(z)$ it suffices by nesting to work at $t=1$. By Lemma 4 applied separately to the dual along a further subsequence, $Y_g(1)=\pi_l(1)+O(\eta)$. This scalar relation is independent of coordinates. Since $I_g=I_{g_0}+O(\eta)$, the volume of $P_g(1)$ differs by $O(\eta)$ from that of $Q=H^\circ\times K^\circ$, and $P_g(1)$ contains $(1-4\eta)Q$.

A body containing this smaller polytope with volume excess $O(\eta)$ over it lies in $(1+O(\eta))Q$. Indeed a point beyond a facet forms with that facet a pyramid outside the smaller polytope, of volume equal to its height times the facet area divided by $n$. Each area stays bounded below, and the finitely many distances of the facet planes from zero do also. This proves the claimed inclusion for $a$ and finishes the combined upper bound. In dimension one a facet is a point of zero dimensional volume one.

For the converse write $r$ for the left side of (23). It suffices to consider small $r$ since $\delta\le1$. Use the coordinates of $h$. Taking sections in the two defining inclusions for $d$ gives (12) at $R=1$ with errors $O(r)$ for each factor in its own order. Indeed the outer dilation is $e^r$ and the inner one is $e^{-r}$, and the vertical coordinate in a section is $1-t$. The argument of (13), which uses only levels up to one, gives the two global outer inclusions. Taking volumes and integrating in layers yields $I_f\le(1+C_n r)I_h$ and $I_g\le(1+C_n r)I_{h^*}$ for potentials normalized at zero. The relative bounds here use just the binomial expansion and the factorial integrals of powers. As $I_h I_{h^*}=4^n$, this gives $\delta\le C_n r$. $\square$

# 4. Verification

Theorem 1, Corollary 7 and Proposition 8 are proved on paper in Section 3. The archive's `verify/` folder holds three programs that test, in exact rational arithmetic, identities used in the proof. No finite computation is used to justify a universal statement. The programs need Python 3.10 or later and its standard library only.

| File | What it does |
|:---|:---|
| `check.py` | Computational result 9 by factorials and closed beta integrals: the normalizer product (a), the first derivatives in $1/L$ of the paired kernels, compared coefficient by coefficient (b), and the gamma mixtures at $m=1$ (c), including the factor $(k+2)/(k+1)$ for the zero atom when $l=0$ and the positivity of the kernel coefficient at infinity used in (19). |
| `verify.py` | Computational result 9 again, written separately: integrates the polynomial expansions of $(1-x)^a$ term by term after changing variables, compares products of integers, differentiates in $1/m$ and checks the three values of $t$ that identify a quadratic, and computes the gamma moments from sums of exponential variables. |
| `stress.py` | Tries to break the checks and the proof's key steps (below). |

Commands, run in `verify/`, with their last lines of output:

| Command | Last line of output |
|:---|:---|
| `python3 -B check.py` | Centered kernels and gamma mixtures for 90 splits. 720 exact lift products. |
| `python3 -B verify.py` | Polynomial integration and gamma ratios checked for 90 splits and 720 lifts. |
| `python3 -B stress.py` | Checked 10 paired inclusions with sharp dilation for the selected models. |

Runtime: under 5 s in total on one core of an Apple M5 Max with Python 3.15.3 (observed in our runs, depending on machine load: at most 0.1 s each for `check.py` and `verify.py`, and 0.46–1.2 s for `stress.py`).

`stress.py` does the following, each by assertion. (i) It runs both programs in the full size and in the size restricted to the two splits in dimension one (`--base`), and requires each of 8 corrupted runs to fail by an assertion: the gamma shape changed from $k+2$ to $k+1$ (`--mutate`) and the lifting center moved by one half (`--off-center`), in both programs and both sizes. It also requires both programs to refuse to run under `python -O`. (ii) For the two-dimensional potentials $f_e(u,v)=|u|+e|v|+\iota_{\{|v|+e|u|\le1\}}$ with $e=2^{-5},\dots,2^{-11}$ and $e<t<1/e$, the quadrant sublevel has vertices $(0,0)$, $(t,0)$, $((t-e)/(1-e^2),(1-et)/(1-e^2))$ and $(0,1)$, and its area divided by $t$ is $(1-e(t+t^{-1})/2)/(1-e^2)$. The two linear terms are the two strips of (16) before the integral is normalized. The program computes the area by integrating slices and by the shoelace formula after the change of coordinates $(u,v)\mapsto(u+2v,3u+v)$ of determinant $-5$, and tests strict midpoint concavity of the linear coefficient on a logarithmic grid (147 evaluations, counting repetitions). (iii) For $f_e(v)=e|v|+\iota_{[-1,1]}(v)$ the sublevel fraction is $\min(t/e,1)$; the term $(\min(t/e,1)-1)/e$ tends to zero at every $t>0$ but has integral $-1/2$ for every $e>0$. The program checks this mass at zero, which pointwise convergence alone would miss, by 7 exact trapezoid computations; this is the situation of the atom $\alpha$ in (17). (iv) It computes $\int_T^\infty(t^n-T^n)(t+L)^{-n-3}\,dt$ by the two substitutions $v=1/(t+L)$ and $x=(t-T)/(t+L)$, for $1\le n\le10$, nine thresholds $T$ and three scales $L$ (270 cases), and checks that the ratio to the value at $L=1$ lies strictly between $1$ and $((T+1)/(T+L))^{n+3}$; this tests the use of the kernel ratio at infinity in (19). (v) For the example of Proposition 8 in dimension one and 10 dyadic values of $\varepsilon$, it checks the full vertex lists of $\mathcal B(f)$, $\mathcal B(f^*)$, $\mathcal B(h)$ and $\mathcal B(h^*)$ against their defining inequalities (every listed point satisfies all of them, has two independent active ones, and every inequality is attained; 120 vertices of the two lifted bodies), and that the dilation $1+\varepsilon$ is required and suffices for both lifted bodies against the model $h(x)=|x|$ (Figure 1), a test of (23) for one choice of model. (vi) It imports both programs and checks, independently of their own counters, that they ran exactly the 90 ordered splits and the 720 cases with $m=1,\dots,8$, and the expected numbers of tests of inverse moments ($r=-1$): 156 in `check.py` and 234 in `verify.py`. It also recomputes each of these 390 inverse moments and compares it with the value the program computed and tested: 78 (the beta-integral values of `verify.py`) by factorials and the other 312 by closed-form rationals ($1/k$, $(k+2)/(k+1)$ and $(k+2)/(l(k+1))$); it also checks that each lift case $(k,l,m)$ occurs exactly once and that the first-quadrant vertex lists have no repetitions. Vertex lists are checked to be free of repetitions and equal, as sets, to the feasible intersection points of all pairs of defining lines, computed independently in exact arithmetic. The following mutations, run separately on copies of `verify/` (not part of the archive), each make `stress.py` fail: shifting the lift loops to $m=2,\dots,9$ (in both programs, or in `check.py` only); deleting the inverse-moment tests (in both programs, or in `verify.py` only); corrupting, repeating or dropping a vertex of $\mathcal B(f^*)$ in the full list; corrupting a first-quadrant vertex of either body, or repeating one, in the list used for the dilation check; repeating the case $m=8$ in `verify.py`; and removing an inverse-moment assertion of `check.py` together with corrupting its value, or corrupting an inverse-moment value of `verify.py`. Suppressing an inverse-moment assertion while the computed value stays correct is not detected; `stress.py` then still recomputes and checks that value.

The checks in (ii)–(v) concern particular examples; they test the statements, and are not part of the proof.

# 5. Scope and limits

- Theorem 1, Corollary 7 and Proposition 8 are proved for every dimension $n\ge1$, with constants $C_n$ and $c_n$ that depend on $n$. The proof argues by compactness and contradiction and gives no numerical value for $C_n$ or $c_n$.
- The proofs are written on paper. They have been read by AI referees; they have not been peer reviewed or formalized in a proof assistant.
- The proof uses three outside results as stated in their sources: the symmetric Mahler theorem with equality cases [O, Theorem 1.1], a preprint; the local stability theorem [K, Main theorem], read in arXiv version v1 (the excess there differs from the normalized excess used here by the volume product of the cube); and the polar volume bound [A, Lemma 3] from an unreviewed manuscript, whose derivation is included in Section 3.2. The equality classification of [A, Theorem 1] is derived again in Section 3.3, following [A, Section 2].
- The results concern even convex functions and the constant $4^n$. Nothing is claimed for the general functional inequality without symmetry.
- The programs in `verify/` check identities and examples in exact arithmetic. They do not check the proof.

# 6. AI disclosure

Text, proofs and code were produced with substantial help from AI systems; the author directed the work.

# References

[A] W. Aquila, The equality cases of the even functional Mahler inequality, manuscript in the public GitHub repository wrenaquila7-sys/papers, commit a0085552a5614a942a8c3bc10775a4e91c5a45b4 (25 December 2026), not peer reviewed, <https://github.com/wrenaquila7-sys/papers/blob/a0085552a5614a942a8c3bc10775a4e91c5a45b4/papers/new-even-functional-mahler-equality/main.pdf>. Theorems 1 and 2, the Remark and the question on p. 3, Sections 2 and 4, Lemma 3.

[C] J. Chen, The mass of a double polar and the functional Mahler inequality for negative powers, research draft, Zenodo (21 December 2026), doi:10.5281/zenodo.25481790. Equation (3.2) and Remark 4.2.

[FM] M. Fradelizi and M. Meyer, Some functional inverse Santaló inequalities, Adv. Math. 218 (2008), 1430–1452, doi:10.1016/j.aim.2008.03.013. Page 1434.

[K] J. Kim, Minimal volume product near Hanner polytopes, arXiv:1212.2544v1 (2012). Main theorem, p. 2.

[O] OpenAI, The symmetric Mahler conjecture and its equality cases, preprint (22 September 2026), in the GitHub repository openai/math at commit 0364b3e06d1c3b91010358658966a9ae79491f15, <https://raw.githubusercontent.com/openai/math/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-symmetric-Mahler-conjecture-and-its-equality-cases-September-22-2026/paper.pdf>. Theorem 1.1, p. 2.

[P] A. R. Pullagurla, Fixed-Dimension Perspective-Cone Reduction and Equality Cases of the General Functional Mahler Inequality, Zenodo (14 December 2026), doi:10.5281/zenodo.25183924.
