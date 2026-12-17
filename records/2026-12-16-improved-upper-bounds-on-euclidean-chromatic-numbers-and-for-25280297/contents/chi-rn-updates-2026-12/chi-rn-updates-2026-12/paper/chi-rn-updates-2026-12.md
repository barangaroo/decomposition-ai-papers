---
title: 'Improved upper bounds on Euclidean chromatic numbers and forbidden-interval colorings in dimensions 9, 10 and 12 (computer-assisted)'
author: 'Aditya Reddy Pullagurla (decomposition.ai)'
date: '2026-12-16 · doi:pending (draft not yet reserved) · Preprint, not peer reviewed'
geometry: margin=2.3cm
fontsize: 10pt
header-includes:
  - \usepackage{amsmath,amssymb}
  - \usepackage{booktabs}
  - \usepackage{xurl}
  - \usepackage{tikz}
  - \setlength{\emergencystretch}{6em}
  - \sloppy
---

# Abstract

We prove four improved upper bounds on the chromatic numbers of Euclidean spaces avoiding distance $1$ or a forbidden distance interval $[1, \ell]$:
$$\chi(\mathbb{R}^{12}) \le 367,416, \qquad \chi(\mathbb{R}^9, [1, 2]) \le 327,680, \qquad \chi(\mathbb{R}^{10}, [1, 3/2]) \le 331,776, \qquad \chi(\mathbb{R}^{10}, [1, 2]) \le 1,638,400.$$
These tighten the previous best explicit upper bounds known to us ($400,221$, $393,216$, $371,293$, and $2,818,048$, Pullagurla, Zenodo `10.5281/zenodo.24533701`, November 2026) by $32,805$, $65,536$, $39,517$, and $1,179,648$ colors, respectively. All four constructions are sheared lattice colorings over $E_8$ whose covering radii are bounded by methods introduced by Ryan Ding (`10.5281/zenodo.25033718`, December 2026): Ding's two-layer deep-hole displacement bound (Lemma C) in dimension $9$, a five-vertex simplex generalization of Ding's deep-hole displacement bound on the Kuhn triangulation of $A_4^*$ in dimension $12$, and exact symmetry-reduced Delaunay cell enumeration with volume-identity certification ($43$ and $261$ orbits) in dimension $10$. Every finite computation is verified in exact integer and rational arithmetic (zero floating point) by two independently written verifiers: a Python 3 standard-library checker and a C99 checker that independently recomputes forward and reverse placing triangulations. The analytical lemmas are proved on paper and have not been formalized in a proof assistant. Preprint, not peer reviewed.

# 1. Introduction and prior work

For $\ell \ge 1$, the chromatic number $\chi(\mathbb{R}^d, [1, \ell])$ is the smallest number of colors needed to color $\mathbb{R}^d$ so that no two points of the same color lie at Euclidean distance in $[1, \ell]$. When $\ell = 1$, this is the chromatic number $\chi(\mathbb{R}^d) = \chi(\mathbb{R}^d, [1, 1])$ of Euclidean space (the Nelson–Hadwiger problem [ABPR, IG]).

In dimensions $4 \le d \le 14$, the best explicit upper bounds come from *lattice colorings*: partition $\mathbb{R}^d$ into Voronoi cells of a lattice $\Lambda \subset \mathbb{R}^d$ and color each cell by its coset modulo a sublattice $\Gamma \le \Lambda$ of finite index $k = [\Lambda : \Gamma]$. Arman, Bondarenko, Prymak, and Radchenko [ABPR] obtained lattice colorings proving $\chi(\mathbb{R}^d) \le 3^d$ for all $d \le 38$ and $d \in \{48, 49\}$ (in particular $\chi(\mathbb{R}^{12}) \le 531{,}441$), along with sharper bounds in dimensions $4$–$9$. Ivanov and Glushkova [IG] improved dimensions $4, 5, 7, 9, 10$ using deformed lattices, laminations, and Eisenstein products (including $\chi(\mathbb{R}^{10}) \le 45{,}619$, plus a numerical index-$28{,}812$ candidate noted in [IG] and floating-point candidates of indices $28{,}812$ and $21{,}609$ in their open repository `github.com/ivaleo/Chromatic`, referenced in [IG, Section 1] and rationalized by Ding [Ding]), and established exact widths for forbidden intervals $[1, \ell]$ (including $\chi(\mathbb{R}^n, [1, \ell]) \le 7^{n/2}$ for $\ell < \sqrt{7/6}$ in $n \in \{4, 6, 8, 24\}$ and $\chi(\mathbb{R}^{12}, [1, \ell]) \le 3^{12}$ for $\ell < \sqrt{3/2}$, [IG, Corollary 4.5]). Lower bounds for $d \ge 4$ follow from Davies [Davies].

In November 2026, Pullagurla [Z10, Z1114] introduced sheared fibrations $E_8 \rtimes_C B$ and $A_{11}^4 \rtimes_C B$ and proved $\chi(\mathbb{R}^{10}) \le 31{,}213$, $\chi(\mathbb{R}^{11}) \le 137{,}781$, $\chi(\mathbb{R}^{12}) \le 400{,}221$, $\chi(\mathbb{R}^{13}) \le 1{,}240{,}029$, $\chi(\mathbb{R}^{14}) \le 4{,}251{,}528$, together with explicit interval bounds $\chi(\mathbb{R}^9, [1, 3/2]) \le 82{,}944$, $\chi(\mathbb{R}^9, [1, 2]) \le 393{,}216$, $\chi(\mathbb{R}^{10}, [1, 3/2]) \le 371{,}293$, and $\chi(\mathbb{R}^{10}, [1, 2]) \le 2{,}818{,}048$. In [Z1114], the covering radius of every sheared $E_8$ fibration was bounded only by the naive product inequality $R(E_8 \rtimes_C B)^2 \le R(E_8)^2 + R(B)^2$.

In December 2026, **Ryan Ding** [Ding] (repository `math-bounds-2026`, releases `v1.2.0` and `v1.3.0`, unrefereed) superseded the bounds of [Z10, Z1114] in dimensions $10$, $11$, and $14$:

- $\chi(\mathbb{R}^{10}) \le 21{,}609$ (superseding $31{,}213$), obtained by rationalizing Ivanov and Glushkova's candidate lattice and certifying its covering radius via a complete $176{,}746$-orbit Delaunay cell list ($1{,}060{,}476$ classes, volume sum $10!$) in `reviews/review2/delaunay_cells/` together with $189$ dual separation certificates;
- $\chi(\mathbb{R}^{11}) \le 115{,}248$ (superseding $137{,}781$) and $\chi(\mathbb{R}^{14}) \le 3{,}720{,}087 = 7 \cdot 3^{12}$ (superseding $4{,}251{,}528$).

These three bounds are cited as reported in [Ding] and are not re-verified inside this archive.

To prove $\chi(\mathbb{R}^{14}) \le 3{,}720{,}087$ on $K_{12} \rtimes A_2$ without enumerating $14$-dimensional Voronoi vertices, Ding introduced a **two-layer deep-hole displacement bound** (`chromatic/chi14/SPEC14.md`, Lemma C) and combined it with a triangular strip lemma (`SPEC14.md`, Lemma D): whenever the shear vector $c$ stays at distance at least $\delta > 0$ from the deep-hole difference set $\mathrm{DH}(K) - \mathrm{DH}(K)$, two adjacent fibers cannot both achieve their deep-hole radius at the same horizontal coordinate, tightening the naive product bound $R_d^2 + \tau^2/4$.

In this paper we apply and extend Ryan Ding's methods to tighten the four remaining exposed bounds of [Z1114]:

1. In dimension $9$ ($\ell = 2$), we apply Ding's Lemma C directly to a sheared $E_8 \rtimes_c \tau \mathbb{Z}$ lattice (with a two-term closed-form evaluation in Lemma 4), reducing $\chi(\mathbb{R}^9, [1, 2])$ from $393,216$ to $327,680$.
2. In dimension $12$ ($\ell = 1$), we generalize Ding's two-layer deep-hole displacement idea to an arbitrary $m$-vertex Delaunay simplex (Lemma 5) and apply it to the $24$-simplex Kuhn triangulation of $A_4^*$ in a sheared $E_8 \rtimes_C \sqrt{c} A_4^*$ lattice, reducing $\chi(\mathbb{R}^{12})$ from $400,221$ to $367,416$.
3. In dimension $10$ ($\ell = 3/2$ and $\ell = 2$), we use the exact Delaunay-cell enumeration and volume-identity method (used in [Z1114] for $A_{11}^4$ and in [Ding] for $\chi(\mathbb{R}^{10}) \le 21{,}609$), choosing highly symmetric sheared $E_8 \rtimes_C \tau A_2$ lattices ($E_6$-symmetric with $43$ Delaunay orbits, and $(D_4 \oplus A_2)$-symmetric with $261$ Delaunay orbits). This reduces $\chi(\mathbb{R}^{10}, [1, 3/2])$ from $371,293$ to $331,776$ and $\chi(\mathbb{R}^{10}, [1, 2])$ from $2,818,048$ to $1,638,400$.

**Prior-work search statement.** We searched arXiv, OpenAlex, Zenodo, GitHub, Ryan Ding's `v1.3.0` repository (`10.5281/zenodo.25033718`), and the web on 2026-12-16 (logged in `PRIOR_WORK_SWEEP_2026-12-16.md`; direct automated API calls failed due to local TLS proxy errors and were replaced by manual web queries and direct inspection of cited repositories). We found no earlier proof improving $\chi(\mathbb{R}^{12}) \le 400{,}221$, $\chi(\mathbb{R}^9, [1, 2]) \le 393{,}216$, $\chi(\mathbb{R}^{10}, [1, 3/2]) \le 371{,}293$, or $\chi(\mathbb{R}^{10}, [1, 2]) \le 2{,}818{,}048$; this is not a claim of priority.

\begin{figure}[t]
\centering
\begin{tikzpicture}[font=\scriptsize, scale=0.90, transform shape]
\input{figures/fig1.tex}
\end{tikzpicture}
\caption{Exact covering-radius mechanism behind Theorems 1 and 2, generated directly from the certificates by \texttt{paper/figures/make\_fig1.py}. \textbf{(a)} For sheared $E_8 \rtimes_c \tau \mathbb{Z}$ with $\delta = 1/2$, the naive product bound $4(1+\tau^2/4)$ (dashed) exceeds $L_w/4 = 4.50$ everywhere above $\tau^2 = 0.50$, whereas Ryan Ding's Lemma C (solid, Lemma 4) opens a feasible window below $4.50$ containing the certified point $\tau^2 = 69/100$, $U = 2507041/558900 \approx 4.485670$ (Theorem 2). \textbf{(b)} For sheared $E_8 \rtimes_C \sqrt{c} A_4^*$ at $c = 64/25$ and $\delta^2 = 349/2500$, the naive product bound $8.096$ exceeds the horizontal $3E_8$ separation ceiling $D_{\mathrm{horiz}}^2 := D_{L_{12}}(3r, 0)^2 = 8.00$ (for minimal roots $r \in E_8$ of $|r|^2 = 2$; see Section 3.5), whereas the $5$-vertex simplex deep-hole bound (Lemma 5) bounds every subset case below $U = 24602/3125 = 7.872640 < L_w = 793/100$ (Theorem 1).}
\label{fig:mechanism}
\end{figure}

\begin{table}[t]
\centering
\footnotesize
\begin{tabular}{@{}lllll@{}}
\toprule
Problem & Prior best (source) & New bound & Change & Covering-radius method \\
\midrule
$\chi(\mathbb{R}^{12})$ & $400,221 = 61{\cdot}3^8$ [Z1114] & $\mathbf{367,416} = 56{\cdot}3^8$ & $-32,805$ & 5-vertex simplex (Lemma 5) \\
$\chi(\mathbb{R}^9, [1, 2])$ & $393,216 = 6{\cdot}16^4$ [Z1114] & $\mathbf{327,680} = 5{\cdot}16^4$ & $-65,536$ & Ding's Lemma C (Lemma 4) \\
$\chi(\mathbb{R}^{10}, [1, 3/2])$ & $371,293 = 13^5$ [Z1114] & $\mathbf{331,776} = 16{\cdot}12^4$ & $-39,517$ & 10D Delaunay ($43$ orbits) \\
$\chi(\mathbb{R}^{10}, [1, 2])$ & $2,818,048 = 43{\cdot}16^4$ [Z1114] & $\mathbf{1,638,400} = 25{\cdot}16^4$ & $-1,179,648$ & 10D Delaunay ($261$ orbits) \\
\midrule
\multicolumn{5}{@{}l@{}}{\emph{Related bounds from [Z1114] and [Ding] (not improved here):}} \\
$\chi(\mathbb{R}^{10})$ & $31{,}213$ [Z10]; $45{,}619$ [IG] & $21{,}609$ [Ding]$^\dagger$ & --- & 10D Delaunay ($176{,}746$ orbits) \\
$\chi(\mathbb{R}^{11})$ & $137{,}781$ [Z1114] & $115{,}248$ [Ding]$^\dagger$ & --- & 11D Voronoi vertices \\
$\chi(\mathbb{R}^{14})$ & $4{,}251{,}528$ [Z1114] & $3{,}720{,}087$ [Ding]$^\dagger$ & --- & Lemmas C \& D on $K_{12} \rtimes A_2$ \\
$\chi(\mathbb{R}^9, [1, 3/2])$ & $82{,}944 = 4{\cdot}12^4$ [Z1114] & unchanged & --- & --- \\
$\chi(\mathbb{R}^{13})$ & $1{,}240{,}029 = 7{\cdot}3^{11}$ [Z1114] & unchanged & --- & --- \\
\bottomrule
\end{tabular}
\caption{Comparison of the four bounds proved in Theorems 1--4 against the strongest prior explicit bounds known to us as of 2026-12-16. Prior to [Z1114], the strongest published bound for $\chi(\mathbb{R}^{12})$ was $3^{12} = 531{,}441$ [ABPR, IG]. $^\dagger$Reported in Ding [Ding] (\texttt{v1.2.0}/\texttt{v1.3.0}, unrefereed); not re-verified inside this archive.}
\label{tab:comparison}
\end{table}

# 2. Results

All four main results are computer-assisted theorems proved by combining Lemmas 1–5 (Section 3) with exact rational certificates verified by two independent programs (Section 4).

**Theorem 1.** $\chi(\mathbb{R}^{12}) \le 367,416 = 56 \cdot 3^8$. (In fact $\chi(\mathbb{R}^{12}, [1, \ell]) \le 367,416$ for every $1 \le \ell < \sqrt{L_w/U} = \sqrt{99125/98408} \approx 1.0036$, since $L_w = 793/100$ and $U = 24602/3125$ satisfy $L_w > \ell^2 U$ in Lemma 1.)

**Theorem 2.** $\chi(\mathbb{R}^9, [1, 2]) \le 327,680 = 5 \cdot 16^4$.

**Theorem 3.** $\chi(\mathbb{R}^{10}, [1, 3/2]) \le 331,776 = 16 \cdot 12^4$.

**Theorem 4.** $\chi(\mathbb{R}^{10}, [1, 2]) \le 1,638,400 = 25 \cdot 16^4$.

# 3. Proofs

Table 2 maps every lemma and theorem to its dependencies and evidence.

\begin{table}[h]
\centering
\footnotesize
\begin{tabular}{@{}llll@{}}
\toprule
Statement & Depends on & Proved in & Evidence \\
\midrule
Lemma 1 (Coloring \& cutoff; [ABPR, IG, Ding]) & --- & Section 3.1 & Paper \\
Lemma 2 (Dual separation; [IG, Ding]) & --- & Section 3.1 & Paper \\
Lemma 3 (Delaunay tiling \& $E_8$) & --- & Section 3.2 & Paper + \texttt{check.py} / \texttt{verify\_indep.c} \\
Lemma 4 (Ding's Lemma C, closed form) & Lemma 3 ($E_8$) & Section 3.3 & Paper \\
Lemma 5 (5-vertex simplex bound) & Lemma 3 ($E_8$) & Section 3.4 & Paper \\
Theorem 1 ($\chi(\mathbb{R}^{12}) \le 367,416$) & Lemmas 1, 2, 3, 5 & Section 3.5 & Paper + \texttt{cert\_d12\_k367416.json} \\
Theorem 2 ($\chi(\mathbb{R}^9,[1,2]) \le 327,680$) & Lemmas 1, 2, 3, 4 & Section 3.5 & Paper + \texttt{cert\_d9\_ell2\_k327680.json} \\
Theorem 3 ($\chi(\mathbb{R}^{10},[1,3/2]) \le 331,776$) & Lemmas 1, 2, 3 & Section 3.6 & Paper + \texttt{cert\_d10\_ell1p5\_k331776.json} \\
Theorem 4 ($\chi(\mathbb{R}^{10},[1,2]) \le 1,638,400$) & Lemmas 1, 2, 3 & Section 3.6 & Paper + \texttt{cert\_d10\_ell2\_k1638400.json} \\
\bottomrule
\end{tabular}
\caption{Proof map relating Lemmas 1--5 and Theorems 1--4 to their exact verification certificates.}
\label{tab:proofmap}
\end{table}

## 3.1 Lattice coloring criterion and dual separation

Throughout, a lattice $\Lambda \subset \mathbb{R}^d$ with basis matrix $B$ (columns $b_1, \dots, b_d$) has positive definite Gram matrix $G = B^T B$, closed Voronoi cell $V = \{x \in \mathbb{R}^d : |x| \le |x - v|\ \forall v \in \Lambda\}$, covering radius $R(\Lambda) = \max_{x \in V} |x|$, and cell-separation distance $D(z) := \inf_{x \in V,\, y \in z + V} |y - x|$ for $z \in \Lambda$.

We first recall two known criteria from the lattice-coloring literature: Lemma 1 combines the classical Voronoi-coset coloring criterion [ABPR; IG, Prop. 2.1] with the finite window cutoff $W \ge (\sqrt{L_w} + \sqrt{U})^2$ [IG, eq. (3) and Prop. 2.3(iv); Ding, `SPEC14.md` Lemma A and Separation], and Lemma 2 is the dual supporting-hyperplane separation bound of [Ding, `SPEC14.md`, Separation], dual to the KKT projection condition of [IG, Prop. 2.3(v)] (via the midpoint identity [IG, Lemma 2.2]). We include their short self-contained proofs to keep the notation and rational inequalities explicit.

**Lemma 1 (Voronoi-coset coloring criterion and window cutoff; [ABPR], [IG, Prop. 2.1, eq. (3), Prop. 2.3(iv)], [Ding, `SPEC14.md` Lemma A and Separation]).** *Let $\Lambda \subset \mathbb{R}^d$ be a lattice with $4 R(\Lambda)^2 \le U$, and let $\Gamma \le \Lambda$ be a sublattice of index $k = [\Lambda : \Gamma]$. Suppose $\ell \ge 1$ and positive rationals $L_w, W$ satisfy*
$$L_w > \ell^2 U, \qquad W \ge L_w + U, \qquad (W - L_w - U)^2 \ge 4 L_w U,$$
*and suppose $D(z)^2 \ge L_w$ for every nonzero $z \in \Gamma$ with $|z|^2 \le W$. Then $\chi(\mathbb{R}^d, [1, \ell]) \le k$.*

*Proof.* Assign each $x \in \mathbb{R}^d$ to a single nearest point $\pi(x) \in \Lambda$ (breaking Voronoi-boundary ties arbitrarily), so $x - \pi(x) \in V$, and color $x$ by the coset $\pi(x) + \Gamma \in \Lambda/\Gamma$ ($k$ colors). For any nonzero $z \in \Gamma$ with $|z|^2 > W$, the conditions $W \ge L_w + U$ and $(W - L_w - U)^2 \ge 4 L_w U$ are equivalent to $W \ge (\sqrt{L_w} + \sqrt{U})^2$, so $|z| > \sqrt{L_w} + \sqrt{U} \ge \sqrt{L_w} + 2 R(\Lambda)$. By the triangle inequality, for any $x \in V$ and $y \in z + V$,
$$|y - x| \ge |z| - |x| - |y - z| \ge |z| - 2 R(\Lambda) > \sqrt{L_w},$$
hence $D(z)^2 > L_w$. Combining this with the hypothesis on $|z|^2 \le W$ gives $D_{\min} := \inf_{z \in \Gamma \mathbin{\backslash} \{0\}} D(z) \ge \sqrt{L_w} > \ell \sqrt{U} \ge \ell \cdot 2 R(\Lambda)$. Choose any scalar $\alpha$ with $\ell / D_{\min} < \alpha < 1 / (2 R(\Lambda))$, and rescale the coloring by $\alpha$. Two points of the same color in the same rescaled cell have distance at most $\alpha \cdot \operatorname{diam}(V) \le \alpha \cdot 2 R(\Lambda) < 1$; two points of the same color in distinct rescaled cells have distance at least $\alpha \cdot D_{\min} > \ell$. Hence no monochromatic pair has distance in $[1, \ell]$. $\square$

**Lemma 2 (Dual Voronoi separation; [Ding, `SPEC14.md`, Separation], dual to [IG, Prop. 2.3(v)]).** *Let $z \in \Lambda \mathbin{\backslash} \{0\}$, $h_1, \dots, h_m \in \Lambda$, and $\lambda_1, \dots, \lambda_m > 0$. Set $w := \sum_{i=1}^m \lambda_i h_i$ and $\mathrm{gap} := \sum_{i=1}^m \lambda_i (\langle h_i, z \rangle - |h_i|^2)$. If $\mathrm{gap} > 0$, then $|w| > 0$ and $D(z)^2 \ge \mathrm{gap}^2 / |w|^2$.*

*Proof.* Every $x \in V$ satisfies $|x|^2 \le |x - h|^2$, i.e. $2 \langle h, x \rangle \le |h|^2$ for all $h \in \Lambda$. Because $V = -V$, any $y \in z + V$ has the form $y = z - x'$ with $x' \in V$. Hence $\langle h_i, y - x \rangle = \langle h_i, z \rangle - \langle h_i, x' \rangle - \langle h_i, x \rangle \ge \langle h_i, z \rangle - |h_i|^2$. Multiplying by $\lambda_i > 0$ and summing yields $\langle w, y - x \rangle \ge \mathrm{gap} > 0$. This implies $w \neq 0$ (otherwise $0 \ge \mathrm{gap} > 0$), and Cauchy–Schwarz gives $|y - x| \ge \mathrm{gap} / |w|$. Taking the infimum over $x \in V$, $y \in z + V$ gives $D(z)^2 \ge \mathrm{gap}^2 / |w|^2$. $\square$

## 3.2 Exact Delaunay tiling and volume identity (and adaptation of Lemma B to $E_8$)

**Lemma 3.** *Let $\Lambda \subset \mathbb{R}^d$ be a lattice with basis $B$ and Gram matrix $G = B^T B$, and let $H \le \mathrm{Aut}(\Lambda, G)$ be a finite subgroup of integer unimodular matrices satisfying $g^T G g = G$. Suppose $\{(c_a, r_a^2, P_a, o_a)\}_{a=1}^N$ is a finite list such that:*

1. *For each $a$, no $p \in \Lambda$ satisfies $|p - c_a|^2 < r_a^2$, and $P_a = \{p \in \Lambda : |p - c_a|^2 = r_a^2\}$ affinely spans $\mathbb{R}^d$.*
2. *The $H$-orbits of $c_1, \dots, c_N$ in the torus $\mathbb{R}^d / \Lambda$ are pairwise disjoint, with exact cardinalities $o_a = |H \cdot c_a \bmod \Lambda|$.*
3. *$\sum_{a=1}^N o_a \cdot (d!\,\mathrm{vol}(\mathrm{conv}(P_a)) / \mathrm{covol}(\Lambda)) = d!$.*

*Then the $\Lambda$-translates of the $H$-images of $\mathrm{conv}(P_1), \dots, \mathrm{conv}(P_N)$ tile $\mathbb{R}^d$ with pairwise disjoint interiors, $R(\Lambda)^2 = \max_a r_a^2$, and for every $y \in \mathrm{conv}(P_a)$, $\mathrm{dist}(y, \Lambda)^2 \le r_a^2 - |y - c_a|^2$. In particular, for the norm-$2$ lattice $E_8$ (Gram $G_0$), the $2$-orbit certificate `certs/cert_e8_delaunay.json` satisfies (1)–(3) with $135 \cdot 256 + 1920 \cdot 3 = 8!$, giving deep holes $\mathrm{DH}(E_8) \subset \tfrac{1}{2} E_8$ ($R_d^2 = 1$) and shallow holes ($R_s^2 = 8/9$), so every $y \in \mathbb{R}^8$ satisfies*
$$\mathrm{dist}(y, E_8)^2 \le g(\mathrm{dist}(y, \mathrm{DH}(E_8))), \qquad g(r) := \max(1 - r^2, \, 8/9).$$

*Proof.* The general tiling argument follows Conway–Sloane [CS] and Ding [Ding, `SPEC14.md` Lemma B]: for any two distinct spheres $S(c, r)$ and $S(c', r')$ with $c \neq c'$ and empty open balls, the difference of power functions $\mathrm{pow}'(y) - \mathrm{pow}(y) = 2\langle y, c - c'\rangle + \mathrm{const}$ is nonconstant affine, nonnegative on $\mathrm{conv}(P)$ and nonpositive on $\mathrm{conv}(P')$, so the cells have disjoint interiors. Because the family of translates is locally finite, their union is closed; by (2) and (3), the sum of volumes per fundamental period equals $\mathrm{covol}(\Lambda)$, so the complement is an open set of measure zero, hence empty. For any $y = \sum_i \lambda_i p_i \in \mathrm{conv}(P_a)$ ($\lambda_i \ge 0$, $\sum_i \lambda_i = 1$, $|p_i - c_a|^2 = r_a^2$),
$$\mathrm{dist}(y, \Lambda)^2 \le \sum_i \lambda_i |y - p_i|^2 = \sum_i \lambda_i |p_i - c_a|^2 - |y - c_a|^2 = r_a^2 - |y - c_a|^2.$$
Hence $R(\Lambda)^2 \le \max_a r_a^2$, with equality at any circumcenter attaining the maximum because its open ball is empty. For $E_8$, both verifiers check (1)–(3) on `cert_e8_delaunay.json` (generated by the $8$ simple reflections of $W(E_8)$): the deep orbit has $o_1 = 135$, $r_1^2 = 1$, $2 c_1 \in \mathbb{Z}^8$ (so every deep hole lies in $\tfrac{1}{2} E_8$), and normalized volume $256$; the shallow orbit has $o_2 = 1920$, $r_2^2 = 8/9$, and normalized volume $3$; $135 \cdot 256 + 1920 \cdot 3 = 40{,}320 = 8!$. Every $y \in \mathbb{R}^8$ lies either in a shallow cell (giving $\mathrm{dist}(y, E_8)^2 \le 8/9$) or in a deep cell with center $d \in \mathrm{DH}(E_8)$ (giving $\mathrm{dist}(y, E_8)^2 \le 1 - |y - d|^2 \le 1 - \mathrm{dist}(y, \mathrm{DH}(E_8))^2$). $\square$

For a non-simplex cell $\mathrm{conv}(P_a)$ ($|P_a| > d + 1$), the normalized integer volume $d!\,\mathrm{vol}(\mathrm{conv}(P_a))/\mathrm{covol}(\Lambda)$ is certified in exact integer arithmetic by an integral-current check on a triangulation $\{T_1, \dots, T_s\}$ with vertices in $P_a$: every simplex $T_t$ has nonzero integer determinant $\det(T_t)$, every interior $(d-1)$-face appears in exactly two simplices with opposite inward normals, every uncanceled boundary $(d-1)$-face supports all points of $P_a$ on its inward side, and the barycenter of $T_1$ lies strictly outside $T_2, \dots, T_s$ (degree $1$). By Stokes' theorem / degree of integral currents, the cells $T_t$ have pairwise disjoint interiors and union $\mathrm{conv}(P_a)$, so the normalized volume equals $\sum_{t=1}^s |\det(T_t)|$.

## 3.3 Two-layer deep-hole displacement bound (Ryan Ding's Lemma C)

**Lemma 4 (Ding [Ding, `SPEC14.md` Lemma C], closed form for $E_8$).** *Let $L_9 = E_8 \rtimes_c \tau \mathbb{Z} = E_8 \times \{0\} + \mathbb{Z}(c, \tau) \subset \mathbb{R}^9$ with $\tau > 0$ and $\delta > 0$ satisfying $\delta \le \mathrm{dist}(c, \tfrac{1}{2} E_8)$. If $\delta^2 \le \tau^2$ and $1/9 \le \tau^2$, then*
$$R(L_9)^2 \le \max\!\left(\frac{8}{9} + \frac{(\tau^2 + 1/9)^2}{4 \tau^2}, \; 1 + \frac{\tau^2 - \delta^2}{4}\right).$$

*Proof.* Following Ding [Ding, `SPEC14.md` Lemma C], translate any point $(y, h') \in \mathbb{R}^9$ by an integer multiple of $(c, \tau)$ so that $h \in [0, \tau]$. Considering the two adjacent fibers at heights $0$ and $\tau$ gives
$$\mathrm{dist}((y, h), L_9)^2 \le \min\big(\mathrm{dist}(y, E_8)^2 + h^2, \; \mathrm{dist}(y - c, E_8)^2 + (\tau - h)^2\big).$$
Let $r_1 = \mathrm{dist}(y, \mathrm{DH}(E_8))$ and $r_2 = \mathrm{dist}(y - c, \mathrm{DH}(E_8))$. Pick $d_1, d_2 \in \mathrm{DH}(E_8)$ attaining $r_1, r_2$. By Lemma 3, $d_1, d_2 \in \tfrac{1}{2} E_8$, so $d_1 - d_2 \in \tfrac{1}{2} E_8$, and the triangle inequality gives
$$r_1 + r_2 = |y - d_1| + |y - c - d_2| \ge |c - (d_1 - d_2)| \ge \mathrm{dist}(c, \tfrac{1}{2} E_8) \ge \delta.$$
By Lemma 3 ($E_8$), $\mathrm{dist}((y, h), L_9)^2 \le \phi(g(r_1), g(r_2), \tau^2)$, where $\phi(A, B, \tau^2) := \max_{h \in [0, \tau]} \min(A + h^2, B + (\tau - h)^2)$ equals $A + (B - A + \tau^2)^2/(4\tau^2)$ whenever $|B - A| \le \tau^2$. Since $g$ is non-increasing and $\phi$ is non-decreasing in both arguments, we may shrink $r_1, r_2$ to satisfy $r_1, r_2 \ge 0$ and $r_1 + r_2 = \delta$.

Write $r_0 := 1/3$, so $g(r) = 1 - r^2$ on $[0, r_0]$ and $g(r) = 8/9$ on $[r_0, \infty)$.

- If $r_1 \ge r_0$, then $g(r_1) = 8/9$ and $g(\delta - r_1) \le 1$, so $\phi(g(r_1), g(\delta - r_1), \tau^2) \le \phi(8/9, 1, \tau^2) = \frac{8}{9} + \frac{(\tau^2 + 1/9)^2}{4\tau^2}$ (since $|1 - 8/9| = 1/9 \le \tau^2$). By symmetry the same bound holds when $\delta - r_1 \ge r_0$.
- If both $r_1 < r_0$ and $\delta - r_1 < r_0$, then $A = 1 - r_1^2$ and $B = 1 - (\delta - r_1)^2$ satisfy $|B - A| = |\delta(2r_1 - \delta)| \le \delta^2 \le \tau^2$. Substituting $B - A = \delta(2r_1 - \delta)$ into the interior formula gives the algebraic identity
$$A + \frac{(B - A + \tau^2)^2}{4\tau^2} = 1 + \frac{\tau^2 - \delta^2}{4} - \left(1 - \frac{\delta^2}{\tau^2}\right)\!\left(r_1 - \frac{\delta}{2}\right)^2 \le 1 + \frac{\tau^2 - \delta^2}{4},$$
using $\delta^2 \le \tau^2$. Taking the maximum of both cases completes the proof. $\square$

## 3.4 Five-vertex simplex deep-hole bound on $E_8 \rtimes_C \sqrt{c} A_4^*$

Let $u_1, u_2, u_3, u_4 \in \mathbb{R}^5$ be the standard $S_4$-symmetric basis of $A_4^*$ in the hyperplane $\{\sum_{m=1}^5 x_m = 0\}$, with $u_i = e_i - \frac{1}{5}\mathbf{1}$ and Gram matrix $G_{A_4^*} = I_4 - \frac{1}{5} J_4$ (entries $4/5$ on the diagonal, $-1/5$ off-diagonal). For $c > 0$ and a linear shear $C : A_4^* \to \mathbb{R}^8$, define the $12$-dimensional lattice
$$L_{12} = E_8 \rtimes_C \sqrt{c} A_4^* := \{(k + C w, \sqrt{c}\,w) : k \in E_8,\; w \in A_4^*\}.$$
Let $V_5 = \{v_0, v_1, v_2, v_3, v_4\}$ with $v_0 = 0$ and $v_j = u_1 + \dots + u_j$ ($1 \le j \le 4$), centroid $z_5 = \frac{1}{5}\sum_{j=0}^4 v_j$, and vertex Gram matrix $(M_U)_{ij} := \langle v_i - z_5, v_j - z_5 \rangle$.

**Lemma 5.** *Suppose $\delta > 0$ satisfies $\mathrm{dist}(C(\sum_{i \in I} u_i), \tfrac{1}{2} E_8) \ge \delta$ for all $15$ nonempty subsets $I \subseteq \{1, 2, 3, 4\}$, and suppose $q > 0$ satisfies $M_U - q I_5 \succeq 0$ on the zero-sum hyperplane $\{\Delta \in \mathbb{R}^5 : \sum_{j=0}^4 \Delta_j = 0\}$. Set $R_B^2 := \frac{2}{5} c$ and $\alpha_0 := \frac{\delta^2}{2 c q}$. If $0 < \alpha_0 \le 1$, then $R(L_{12})^2 \le \max(F_{\mathrm{low}}, F_1, F_2, F_3, F_4, F_5)$, where*
$$F_{\mathrm{low}} := \frac{8}{9} + R_B^2 + \frac{\alpha_0}{9}, \qquad F_5 := 1 + R_B^2 - \frac{2}{5}\delta^2,$$
*and for each $k \in \{1, 2, 3, 4\}$, with $A_k := \frac{1}{9} - \frac{k - 1}{2k}\delta^2$, $B_k := \frac{c q}{5k(5-k)}$, and $\alpha_k^* := \min\!\big(1, \max\!\big(\alpha_0, \frac{k}{5} + \frac{A_k}{50 B_k}\big)\big)$,*
$$F_k := \frac{8}{9} + R_B^2 + \alpha_k^* A_k - B_k (5 \alpha_k^* - k)^2.$$

*Proof.* Let $(x, \sqrt{c}\,y) \in \mathbb{R}^8 \times \mathbb{R}^4$ be arbitrary (identifying $\mathbb{R}^4$ with $\{\sum x_m = 0\} \subset \mathbb{R}^5$). Translating by an element of $L_{12}$, we may assume $y = \sum_{i=1}^4 t_i u_i$ with $t_1, \dots, t_4 \in [0, 1]$. Choose a permutation $\pi \in S_4$ such that $1 \ge t_{\pi(1)} \ge t_{\pi(2)} \ge t_{\pi(3)} \ge t_{\pi(4)} \ge 0$, and form the Kuhn simplex $\Delta_\pi = \mathrm{conv}(w_0, \dots, w_4)$ with $w_0 = 0$ and $w_j = \sum_{r=1}^j u_{\pi(r)}$. Then $y = \sum_{j=0}^4 \lambda_j w_j$ with $\lambda_0 = 1 - t_{\pi(1)}$, $\lambda_j = t_{\pi(j)} - t_{\pi(j+1)}$ ($1 \le j \le 3$), $\lambda_4 = t_{\pi(4)}$ satisfying $\lambda_j \ge 0$ and $\sum_{j=0}^4 \lambda_j = 1$.

Because $G_{A_4^*} = I_4 - \frac{1}{5} J_4$ is $S_4$-invariant, $\Delta_\pi$ is isometric to $\Delta_{\mathrm{id}} = \mathrm{conv}(V_5)$, so its centroid $z_\pi = \frac{1}{5}\sum_{j=0}^4 w_j$ is its circumcenter with $|w_j - z_\pi|^2 = \frac{2}{5}$ for all $j$, and $|\sqrt{c}(y - z_\pi)|^2 = c (\lambda - \bar\lambda)^T M_U (\lambda - \bar\lambda)$ where $\bar\lambda = (\frac{1}{5}, \dots, \frac{1}{5})$. Moreover, for every $0 \le i < j \le 4$, the edge $w_j - w_i = \sum_{r=i+1}^j u_{\pi(r)}$ is one of the $15$ nonempty subset sums of $\{u_1, \dots, u_4\}$, so $\mathrm{dist}(C(w_j - w_i), \tfrac{1}{2} E_8) \ge \delta$.

Set $f_j := \mathrm{dist}(x - C w_j, E_8)^2$ and $S := \{j \in \{0, \dots, 4\} : f_j > 8/9\}$. Considering the $5$ fibers over $w_0, \dots, w_4$ and averaging with the barycentric weights $\lambda_j$ gives
$$\mathrm{dist}((x, \sqrt{c}\,y), L_{12})^2 \le \min_{0 \le j \le 4} \big(f_j + c |y - w_j|^2\big) \le \sum_{j=0}^4 \lambda_j f_j + c \sum_{j=0}^4 \lambda_j |y - w_j|^2.$$
By the circumsphere identity $\sum_{j=0}^4 \lambda_j |y - w_j|^2 = \sum_{j=0}^4 \lambda_j |w_j - z_\pi|^2 - |y - z_\pi|^2 = \frac{2}{5} - |y - z_\pi|^2$, the second term equals $R_B^2 - c(\lambda - \bar\lambda)^T M_U (\lambda - \bar\lambda)$. Set $\alpha := \sum_{j \in S} \lambda_j \in [0, 1]$.

If $S = \emptyset$ or $\alpha = 0$, then $f_j \le 8/9$ whenever $\lambda_j > 0$, giving $\mathrm{dist}((x, \sqrt{c}\,y), L_{12})^2 \le \frac{8}{9} + R_B^2 \le F_{\mathrm{low}}$.

Assume now that $k := |S| \in \{1, \dots, 5\}$ and $\alpha > 0$. For each $j \in S$, since $f_j > 8/9$, Lemma 3 ($E_8$) supplies a deep hole $d_j \in \mathrm{DH}(E_8) \subset \tfrac{1}{2} E_8$ such that $f_j \le 1 - |a_j|^2$, where $a_j := x - C w_j - d_j$. For every distinct pair $i, j \in S$, since $d_j - d_i \in \tfrac{1}{2} E_8$,
$$|a_i - a_j| = |C(w_j - w_i) + (d_j - d_i)| \ge \mathrm{dist}(C(w_j - w_i), \tfrac{1}{2} E_8) \ge \delta.$$
Using the variance identity for weights $p_j := \lambda_j / \alpha$ on $S$ ($\sum_{j \in S} p_j = 1$),
$$\sum_{j \in S} \lambda_j |a_j|^2 = \alpha \left|\sum_{j \in S} p_j a_j\right|^2 + \frac{1}{2\alpha} \sum_{i, j \in S} \lambda_i \lambda_j |a_i - a_j|^2 \ge \frac{\delta^2}{2\alpha}\!\left(\alpha^2 - \sum_{j \in S} \lambda_j^2\right).$$
Therefore, combining $f_j \le 8/9$ for $j \notin S$ and $f_j \le 1 - |a_j|^2$ for $j \in S$,
$$\mathrm{dist}((x, \sqrt{c}\,y), L_{12})^2 \le \frac{8}{9} + R_B^2 + \frac{\alpha}{9} - \frac{\delta^2}{2\alpha}\!\left(\alpha^2 - \sum_{j \in S} \lambda_j^2\right) - c(\lambda - \bar\lambda)^T M_U (\lambda - \bar\lambda).$$

- **Subcase $\alpha \le \alpha_0$:** Since $\alpha^2 - \sum_{j \in S} \lambda_j^2 \ge 0$ and $(\lambda - \bar\lambda)^T M_U (\lambda - \bar\lambda) \ge 0$, dropping both nonpositive terms yields $\le \frac{8}{9} + R_B^2 + \frac{\alpha_0}{9} = F_{\mathrm{low}}$.
- **Subcase $\alpha \in [\alpha_0, 1]$:** By hypothesis, $M_U - q I_5 \succeq 0$ on $\{\sum \Delta_j = 0\}$, so $c(\lambda - \bar\lambda)^T M_U (\lambda - \bar\lambda) \ge c q \sum_{j=0}^4 (\lambda_j - \frac{1}{5})^2$. Decompose both quadratic sums around their subset means:
$$\sum_{j \in S} \lambda_j^2 = \frac{\alpha^2}{k} + \sum_{j \in S} \!\left(\lambda_j - \frac{\alpha}{k}\right)^2,$$
and (for $1 \le k \le 4$)
$$\sum_{j=0}^4 \!\left(\lambda_j - \frac{1}{5}\right)^2 = \sum_{j \in S} \!\left(\lambda_j - \frac{\alpha}{k}\right)^2 + \sum_{j \notin S} \!\left(\lambda_j - \frac{1-\alpha}{5-k}\right)^2 + \frac{(5\alpha - k)^2}{5k(5-k)}.$$
(For $k = 5$, $\alpha = 1$, and $\sum_{j=0}^4 (\lambda_j - \frac{1}{5})^2 = \sum_{j \in S} (\lambda_j - \frac{\alpha}{5})^2$.) Substituting into the bound gives
$$\mathrm{dist}((x, \sqrt{c}\,y), L_{12})^2 \le \frac{8}{9} + R_B^2 + \alpha A_k - \left(c q - \frac{\delta^2}{2\alpha}\right)\!\sum_{j \in S}\!\left(\lambda_j - \frac{\alpha}{k}\right)^2 - \begin{cases} 0 & (k = 5), \\ B_k (5\alpha - k)^2 & (1 \le k \le 4). \end{cases}$$
Because $\alpha \ge \alpha_0 = \delta^2 / (2 c q)$, the coefficient $c q - \delta^2/(2\alpha)$ is nonnegative, so dropping the sum over $S$ leaves $1 + R_B^2 - \frac{2}{5}\delta^2 = F_5$ when $k = 5$ (since $\alpha = 1$ and $\frac{8}{9} + A_5 = 1 - \frac{2}{5}\delta^2$), and leaves the strictly concave quadratic $\frac{8}{9} + R_B^2 + \alpha A_k - B_k(5\alpha - k)^2$ on $[\alpha_0, 1]$ when $1 \le k \le 4$, whose exact global maximum on $[\alpha_0, 1]$ is attained at $\alpha_k^*$ with value $F_k$. $\square$

## 3.5 Proofs of Theorems 1 and 2

*Proof of Theorem 1 ($\chi(\mathbb{R}^{12}) \le 367,416$).* The certificate `certs/cert_d12_k367416.json` specifies a sheared $E_8 \rtimes_C \sqrt{c} A_4^*$ lattice $L_{12}$ with $c = 64/25$, shear rows $C \in (\frac{1}{100}\mathbb{Z})^{4 \times 8}$, and sublattice $S = \mathrm{diag}(3 I_8, S_4)$ where
$$S_4 = \begin{pmatrix} 1 & 1 & 3 & 0 \\ 1 & -2 & 3 & 1 \\ 1 & 0 & 1 & 3 \\ -2 & -2 & 1 & 0 \end{pmatrix}, \qquad |\det S_4| = 56, \qquad |\det S| = 56 \cdot 3^8 = 367,416.$$
Both verifiers confirm in exact rational arithmetic that: (i) $G$ is positive definite and matches $E_8 \rtimes_C \sqrt{c} A_4^*$; (ii) the restriction of $M_U - \frac{27}{100} I_5$ to $\{\sum \Delta_j = 0\}$ has a positive definite $4 \times 4$ LDL factorization (consistent with the exact smallest nonzero eigenvalue $(5 - \sqrt{5})/10 \approx 0.276393 > 27/100$); (iii) exact Fincke–Pohst enumeration on $E_8$ certifies $\mathrm{dist}(C(\sum_{i \in I} u_i), \tfrac{1}{2} E_8)^2 \ge \delta^2 = 349/2500$ for all $15$ nonempty subsets $I \subseteq \{1,2,3,4\}$; (iv) Lemma 5 gives $4 R(L_{12})^2 \le U = 24602/3125 = 7.872640$ (attained at $F_5$), strictly below the horizontal $3 E_8$ separation ceiling $D_{\mathrm{horiz}}^2 := D_{L_{12}}(3r, 0)^2 = 8$ for any minimal root $r \in E_8$ of $|r|^2 = 2$ (shown in Figure 1b; indeed, Lemma 2 with $h = (r, 0)$ gives $D_{L_{12}}(3r, 0)^2 \ge 8$, while $(r/2, 0) \in V(L_{12})$ because $|r/2 - k|^2 \ge 1/2$ for all $k \in E_8$ and $c|w|^2 \ge \frac{64}{25} \cdot \frac{4}{5} = 2.048 > \frac{1}{2} = |(r/2, 0)|^2$ for every nonzero $w \in A_4^*$, so $|(5r/2, 0) - (r/2, 0)|^2 = 8$ attains equality); (v) $L_w = 793/100 > U$ and cutoff $W = 32$ satisfies Lemma 1; and (vi) exact Fincke–Pohst enumeration of all nonzero $z \in \Gamma$ with $|z|^2 \le 32$ yields $381$ $\pm$-pairs, every one of which has an exact dual certificate (Lemma 2) with $D(z)^2 \ge 27165302761/3420825600 \approx 7.941154 \ge L_w$. By Lemma 1, $\chi(\mathbb{R}^{12}, [1, \ell]) \le 367,416$ for every $1 \le \ell < \sqrt{L_w/U} = \sqrt{99125/98408}$, and in particular $\chi(\mathbb{R}^{12}) \le 367,416$. $\square$

*Proof of Theorem 2 ($\chi(\mathbb{R}^9, [1, 2]) \le 327,680$).* The certificate `certs/cert_d9_ell2_k327680.json` specifies $L_9 = E_8 \rtimes_c \tau \mathbb{Z}$ with quarter-integer shear $c = (0, \frac{1}{4}, -\frac{1}{4}, -\frac{1}{2}, 0, \frac{1}{4}, 0, -\frac{1}{4})$, $\tau^2 = 69/100$, and sublattice $S = \mathrm{diag}(4 I_8, 5)$ of index $5 \cdot 4^8 = 327,680$. Exact Fincke–Pohst on $E_8$ certifies $\mathrm{dist}(c, \tfrac{1}{2} E_8)^2 = \delta^2 = 1/4$. Since $1/9 < 1/4 < 69/100$, Lemma 4 gives $4 R(L_9)^2 \le U = 2507041/558900 \approx 4.485670$, which satisfies $L_w = 18 > 2^2 U$ and cutoff $W = 41 \ge (\sqrt{18} + \sqrt{U})^2$. Exact Fincke–Pohst enumerates all $129$ $\pm$-pairs of nonzero $z \in \Gamma$ with $|z|^2 \le 41$, and every pair has an exact dual certificate (Lemma 2) with $D(z)^2 \ge 18$. By Lemma 1, $\chi(\mathbb{R}^9, [1, 2]) \le 327,680$. $\square$

## 3.6 Proofs of Theorems 3 and 4

Both $10$-dimensional bounds use sheared fibrations $L_{10} = E_8 \rtimes_C \tau A_2$ where $G_{A_2} = \begin{pmatrix} 1 & -1/2 \\ -1/2 & 1 \end{pmatrix}$ and the shear rows $c_1, c_2 \in \mathbb{Q}^8$ are chosen to preserve a large subgroup $H \le \mathrm{Aut}(L_{10}, G)$, compressing the Delaunay tiling to a small number of orbits.

*Proof of Theorem 3 ($\chi(\mathbb{R}^{10}, [1, 3/2]) \le 331,776$).* In `certs/cert_d10_ell1p5_k331776.json`, take
$$c_1 = \left(\tfrac{1}{2}, -\tfrac{1}{4}, -\tfrac{1}{4}, 0, 0, 0, 0, 0\right), \qquad c_2 = \left(-\tfrac{1}{4}, \tfrac{1}{2}, -\tfrac{1}{4}, 0, 0, 0, 0, 0\right), \qquad \tau^2 = \frac{9}{10},$$
and sublattice $S = \mathrm{diag}(S_{0,12}, 4 I_2)$, where $S_{0,12} \subset E_8$ is the index-$12^4$ similarity sublattice of [Z1114], giving $|\det S| = 16 \cdot 12^4 = 331,776$. The $72$ roots of $E_8$ orthogonal to $\mathrm{span}(c_1, c_2)$ form an $E_6$ root system fixing $c_1, c_2$ pointwise; together with simultaneous $D_6$ symmetries on the first three coordinates and $A_2$, we list $9$ explicit unimodular integer matrices generating a finite subgroup $H \le \mathrm{Aut}(L_{10}, G)$ (the verifiers check directly that every listed generator satisfies $g^T G g = G$ and $|\det g| = 1$ and enumerate each cell's orbit by exact BFS; the full order of $H$ is neither needed nor computed by the verifiers). Both verifiers check Lemma 3 on the $43$ Delaunay orbits ($112,746$ classes mod $L_{10}$, exact volume sum $10! = 3{,}628{,}800$), proving $4 R(L_{10})^2 = U = 47/10$. With $L_w = 32/3 > (3/2)^2 \cdot \frac{47}{10} = \frac{423}{40}$ and cutoff $W = 30$, exact Fincke–Pohst finds all $159$ window $\pm$-pairs, every one certified by Lemma 2 with $D(z)^2 \ge 32/3$. Lemma 1 gives $\chi(\mathbb{R}^{10}, [1, 3/2]) \le 331,776$. $\square$

*Proof of Theorem 4 ($\chi(\mathbb{R}^{10}, [1, 2]) \le 1,638,400$).* In `certs/cert_d10_ell2_k1638400.json`, take
$$c_1 = \left(\tfrac{2}{5}, -\tfrac{1}{5}, -\tfrac{1}{5}, \tfrac{2}{5}, -\tfrac{1}{5}, -\tfrac{1}{5}, 0, 0\right), \qquad c_2 = \left(-\tfrac{1}{5}, \tfrac{2}{5}, -\tfrac{1}{5}, -\tfrac{1}{5}, \tfrac{2}{5}, -\tfrac{1}{5}, 0, 0\right), \qquad \tau^2 = \frac{4}{5},$$
and sublattice $S = \mathrm{diag}(4 I_8, 5 I_2)$ of index $25 \cdot 4^8 = 1,638,400$. The $30$ roots of $E_8$ orthogonal to $\mathrm{span}(c_1, c_2)$ form $D_4 \oplus A_2$; together with the block swap and simultaneous $D_6$ action, we list $10$ explicit unimodular integer matrices generating a finite subgroup $H \le \mathrm{Aut}(L_{10}, G)$ (again, the verifiers check each generator's isometry property directly without computing $|H|$). Both verifiers check Lemma 3 on the $261$ Delaunay orbits ($233,652$ classes mod $L_{10}$, exact volume sum $10!$), proving $4 R(L_{10})^2 = U = 332/75 \approx 4.426667$. With $L_w = 18 > 2^2 \cdot \frac{332}{75} = \frac{1328}{75}$ and cutoff $W = 41$, exact Fincke–Pohst finds all $180$ window $\pm$-pairs, every one certified by Lemma 2 with $D(z)^2 \ge 18$. Lemma 1 gives $\chi(\mathbb{R}^{10}, [1, 2]) \le 1,638,400$. $\square$

# 4. Verification

Every finite calculation is checked by two independently written, zero-float exact programs sharing no code, plus a stress and mutation suite. All verification logs in `logs/` were produced from a fresh unzip of the release archive on Apple Silicon (arm64), single thread after checking `shasum -a 256 -c SHA256SUMS`.

**Verifier 1 (`verify/check.py`, runtime approx. 30 s).** Run `cd verify && python3 -I check.py`. Uses only the Python 3 standard library (`json`, `math`, `fractions.Fraction`, `collections.deque`), contains zero floating-point arithmetic, and refuses `python3 -O` (which strips assertions). Checks: (a) symmetry and strict positive definiteness of every Gram matrix via exact rational $LDL^T$ with reconstruction cross-check; (b) the $2$-orbit $E_8$ Delaunay certificate (`cert_e8_delaunay.json`, volume sum $8!$, deep holes in $\tfrac{1}{2} E_8$); (c) for Theorems 1 and 2, exact sheared-Gram structure, $4 \times 4$ rational $LDL^T$ of $M_U - \frac{27}{100} I_5$ on $\{\sum \Delta_j = 0\}$, exact Fincke–Pohst distances $\delta^2$ on $E_8$, and exact formulas of Lemmas 4 and 5; (d) for Theorems 3 and 4, unimodularity and $g^T G g = G$ for every symmetry generator, exact generator-BFS orbit keys and sizes, pairwise orbit disjointness, exact Fincke–Pohst empty-sphere verification on every orbit, exact Bareiss determinants for simplices and exact adjugate-based integral-current verification (boundary cancellation, boundary support, degree-$1$ barycenter separation) on stored triangulations for non-simplices, and exact volume sum $10!$; (e) for all four theorems, explicit binding of the certificate's dimension, index $|\det S|$, target forbidden interval $\ell$, and $L_w$ against the stated theorem, exact rational Fincke–Pohst enumeration of all nonzero window vectors $z \in \Gamma$ with $|z|^2 \le W$, and exact dual separation certificates (Lemma 2) on every enumerated pair.

**Verifier 2 (`verify/verify_indep.c`, runtime approx. 2 s).** Compile and run `d=$(mktemp -d) && cc -O3 -std=c99 -Wall -Wextra -Werror verify_indep.c -o "$d/verify_indep" && "$d/verify_indep" ../certs && rm -rf "$d"`. Pure C99 with zero external libraries, zero floating-point arithmetic in verification, and explicit `__builtin_add_overflow`/`__builtin_sub_overflow`/`__builtin_mul_overflow` guards on every `__int128` operation. Independently re-implements JSON parsing, $LDL^T$, Fincke–Pohst, orbit BFS, $E_8$ distances, Lemmas 4–5 formulas, explicit theorem-parameter assertions (`dim`, `colors`, $\ell$, $L_w$), and dual checks. For all non-simplex Delaunay cells ($E_8$ and both $10$-dimensional lattices), `verify_indep.c` **ignores** the stored `"simplices"` arrays and independently computes exact integer volumes from scratch via **both** forward and reverse placing triangulations, checking agreement and running its own integral-current and degree-$1$ barycenter checks.

**Stress and mutation tests (`verify/stress.py`, runtime approx. 55 s).** Run `cd verify && python3 -I stress.py`. Refuses `python3 -O`, confirms `python3 -O check.py` exits nonzero, compiles and runs `verify_indep.c` against `check.py`, independently verifies all $24$ permutations of the $A_4^*$ Kuhn triangulation, cross-checks Lemma 4 on Theorem 2 against Ding's $100$-interval rational partition bound (`SPEC14.md`), verifies boundary failures ($q = 28/100$ fails $LDL^T$ on $A_4^*$; $\tau^2 = 71/100$ violates $4 R^2 < 9/2$ in dimension $9$), and confirms that 26 deliberate certificate corruptions ($20$ in `check.py` and $6$ end-to-end in `verify_indep.c`, covering inflated $r^2$, dropped vertices, corrupted generators, dropped triangulation simplices, inflated $\delta^2$, lowered $U$, dropped dual certificates, negative multipliers, lowered cutoff $W$, altered $|\det S|$, dropped orbits, weakened $L_w$, and downgraded $\ell$ or $(\ell, L_w)$) are all rejected.

**What the code checks and what it does not.** The verifiers check all finite rational matrix, lattice-enumeration, Delaunay-tiling, triangulation, and dual-separation claims in the certificates. They do not formalize the prose proofs of Lemmas 1–5 (which relate those finite inequalities to $\chi(\mathbb{R}^d, [1, \ell])$).

# 5. Scope and limits

- **Peer review and formalization:** This is an unrefereed preprint. Lemmas 1–5 are proved on paper, not formalized in Lean 4 or another proof assistant, and have not undergone human peer review.
- **Cited results not re-verified inside this archive:** The bounds $\chi(\mathbb{R}^{10}) \le 21{,}609$, $\chi(\mathbb{R}^{11}) \le 115{,}248$, and $\chi(\mathbb{R}^{14}) \le 3{,}720{,}087$ from Ding [Ding] (`v1.2.0`/`v1.3.0`, unrefereed) are cited as reported in Ding's repository and are not re-verified inside this archive. The lower bounds of Davies [Davies] are likewise cited without independent re-verification.
- **Unimproved cases:** Our earlier bounds $\chi(\mathbb{R}^9, [1, 3/2]) \le 82{,}944$ and $\chi(\mathbb{R}^{13}) \le 1{,}240{,}029$ [Z1114] are not improved here; exploratory screens of sheared $E_8$ and $K_{12}$ lattices did not lower them.
- **Provenance and licensing:** All certificate JSON files, verification programs (`check.py`, `verify_indep.c`, `stress.py`), and figure scripts in this archive were written for this work and are released under CC-BY-4.0 / MIT. No code from Ding [Ding] is redistributed in this archive.

# 6. AI disclosure

Text and code were produced with substantial help from AI systems; the author directed the work.

# References

- **[ABPR]** A. Arman, A. Bondarenko, A. Prymak, and D. Radchenko, *Upper bounds on chromatic number of $\mathbb{E}^n$ in low dimensions*, Electron. J. Combin. 31 (2024), no. 2, #P2.35, doi:10.37236/11794.
- **[CS]** J. H. Conway and N. J. A. Sloane, *Sphere Packings, Lattices and Groups*, 3rd ed., Springer, New York, 1999, doi:10.1007/978-1-4757-6568-7.
- **[Davies]** J. Davies, *Measurable obstructions for unmeasurable colourings*, preprint (2026), arXiv:2610.12301.
- **[Ding]** R. Ding, *Improved bounds on four math problems, found by AI search and checked by machine*, Zenodo (December 2026), doi:10.5281/zenodo.25033718 (and GitHub `RyanFDing/math-bounds-2026`, releases `v1.2.0` and `v1.3.0`).
- **[IG]** L. L. Ivanov and N. V. Glushkova, *New upper bounds for the chromatic numbers of Euclidean spaces*, preprint (September 2026), arXiv:2609.20436.
- **[Z10]** A. R. Pullagurla, *The chromatic number of $\mathbb{R}^{10}$ is at most 31213*, Zenodo (November 2026), doi:10.5281/zenodo.24524903.
- **[Z1114]** A. R. Pullagurla, *Chromatic numbers of $\mathbb{R}^{11}, \dots, \mathbb{R}^{14}$ below $3^n$, and colorings of $\mathbb{R}^9$ and $\mathbb{R}^{10}$ avoiding an interval of distances*, Zenodo (November 2026), doi:10.5281/zenodo.24533701.
