---
title: "Simultaneous Composite Two-Error Tensor Cuts via Cyclotomic Companion Factorization and Exact Beyond-Flattening Tensor and Slice Rank Bounds (computer-assisted, Lean 4 core verified)"
author: "Aditya Reddy Pullagurla (decomposition.ai)"
date: "2026-12-14 · Preprint, not peer reviewed"
geometry: margin=1in
fontsize: 11pt
header-includes:
  - |
    ```{=latex}
    \usepackage{amsmath,amssymb}
    \usepackage{xurl}
    \usepackage{microtype}
    \usepackage{fvextra}
    \RecustomVerbatimEnvironment{verbatim}{Verbatim}{breaklines,breakanywhere,fontsize=\small}
    \DefineVerbatimEnvironment{Highlighting}{Verbatim}{breaklines,breakanywhere,commandchars=\\\{\},fontsize=\small}
    \allowdisplaybreaks
    \AtBeginDocument{\renewcommand{\setminus}{\mathbin{\backslash}}}
    \let\oldunderscore\_
    \renewcommand{\_}{\oldunderscore\penalty100\hskip0pt}
    \ExplSyntaxOn
    \RenewDocumentCommand{\texttt}{m}
      {
        \tl_set:Nn \l_tmpa_tl { #1 }
        \tl_replace_all:Nnn \l_tmpa_tl { . } { .\penalty100\hskip0pt }
        \tl_replace_all:Nnn \l_tmpa_tl { / } { /\penalty100\hskip0pt }
        \tl_replace_all:Nnn \l_tmpa_tl { - } { -\penalty100\hskip0pt }
        {\small\ttfamily\l_tmpa_tl}
      }
    \ExplSyntaxOff
    ```
---

# Abstract

We prove two collections of exact theorems in the two-error tensor approximation model $Y = Z + G + E$ ($2^b Z$ integral, $G \in 2^q \mathbb{Z}$ entrywise, $\|E\|_F \le \epsilon \|Y\|_F$, $b, q \ge 1$, $d = \gcd(b, q)$, $\rho = q/(b+q) = a/p$ in lowest terms) introduced in OpenAI's unrefereed preprint *Arithmetic tensor geometry* ([OAI], Theorem 2.1, p. 6) and classified for prime and small denominators in [P26a] (doi:10.5281/zenodo.25135691).

First, for simultaneous saturation of a cut family $\mathcal{F}$ on a shared-index product tensor with total norm squared $N = \prod_e s_e$, maximum cut rank $L = \max_{A \in \mathcal{F}} n_A$, and common-label product $R_{\mathcal{F}}$, we eliminate the $p \le 13$ finite search cutoff of [P26a, Theorem 5] across infinite composite families with zero search. An inductive total-unimodularity (TU) Euclidean construction (Theorem 1) builds explicit $\{-1, 0, 1\}^{s \times s}$ witnesses $M_0^{(r)}$ of every rank $1 \le r < s$ with universal polynomial determinant $\det\bigl((M_0^{(r)})^{\ge} + X (M_0^{(r)})^{<}\bigr) = (1 - X)^{s - r}$. Combined with a Kronecker Flag formula, this yields explicit $\{-1, 0, 1\}^{p \times p}$ witnesses for all $p = 2^e s$ ($e \ge 1, s \ge 2, 1 \le a < p$) attaining exact rank $a$ under all $2^{e+1}$ partial transposes of $(2, \dots, 2, s)$ inside the unmodified sharp error window $(4^d - 1)^{-1/2} \le \epsilon \le (2\sqrt{NL})^{-1}$, which is nonempty if and only if $4NL \le 4^d - 1$ (Theorem 2; unconditional for prime $s$, and for composite $s$ when $s$ is carried by an unsplit common label). A signed-mixed-radix bijection proves partial-transpose rank invariance for arbitrary $Q$-block-circulant matrices and their dyadic scalings (Theorem 3). Factoring $B(X) = \prod_{c \mid Q} A^{(c, d_c)}(X) \pmod{X^Q - 1}$ reduces general composite denominators to $s$-fold unimodular companion-matrix factorizations of $C_{\Phi_c} \otimes I_d$, which we construct in closed form for all $\varphi(c) = 1$, all $d \in \{0, 1, s - 1, s\}$ (via Pascal-triangle Krylov coset-bridging and polynomial-matrix duality), exact stride-$g$ reductions for $\gcd(s, d) = g > 1$, and all $s \ge \varphi(c) d$ via $I_w$ companion factorization and $L_1$-elimination (Theorem 4). This proves sufficiency of $p \mid R_{\mathcal{F}}$ inside $M_B(4^d - 1)^{-1/2} \le \epsilon \le (2\sqrt{NL})^{-1}$ (nonempty if and only if $4 M_B^2 N L \le 4^d - 1$) across all prime-digit partial transposes for all $p = 2^\alpha 3^\beta$ ($\alpha, \beta \ge 0$, $p \ge 2$) and all $p = 2^e \cdot 3 \cdot r$ ($e \ge 0$, prime $r \ge 2$), as well as for any mixed-radix factorization $p = s_1 \cdots s_k$ with $\max_\ell s_\ell \in \{4, 6\}$ keeping the composite trailing digit unsplit, covering every composite $4 \le p \le 24$ with zero search and leaving only the narrow Range-II band ($2 \le d < s/2$, $\gcd(s, d) = 1$, $d < s < \varphi(c) d$) open in general (Theorem 5); four explicit integer Range-II building blocks extend verification to $p \in \{25, 35, 45, 50\}$, covering all composite $4 \le p \le 48$ and $p = 50$ (Computational result 1).

Second, moving beyond flattening ranks on $Y_n = \sum_{i=0}^{n-1} e_i^{\otimes h}$ ($h \ge 3$), we construct an explicit all-$h$ telescoping CP-rank-$1$ family $Z_{h, t}$ at $\rho = 2/(h+2)$ ($b = ht, q = 2t$) with exact squared relative error $\epsilon_{h, t}^2 = ((1 + 4^{-t})^h - 1)/2$ and $\|E\|_\infty = 2^{-t}$ (strictly exceeding the monomial threshold $1/h$ for every $h \ge 3$), yielding $R_{\mathrm{CP}}(Y_n; ht, 2t, \epsilon) \le \lceil n/2 \rceil$ (Theorem 6). Conversely, for every $h \ge 3$ and all $b, q \ge 1$, every real, complex, or rational CP-rank-$1$ approximation to $Y_2$ with $\|E\|_\infty < 1/2$ satisfies $\|E\|_\infty (1 + 2\|E\|_\infty) \ge 2^{q - b}$, proving the exact rigidity wall $R_{\mathrm{CP}}(Y_2; b, q, \epsilon) = 2$ for all $\rho \ge 1/2$ and $\|E\|_\infty < 1/2$ (sharp at $\|E\|_\infty = 1/2$) while matching $Z_{3, t}$'s error exponent $2^{q - b} = 2^{-t}$ at $h = 3$; we also exhibit explicit rational CP-rank-$1$ witnesses above $\rho = 2/5$ at $(b, q) = (11, 8)$ ($\rho = 8/19$, $\epsilon^2 = 47797/1048576 < 1/16$) and $(b, q) = (7, 5)$ ($\rho = 5/12$, $\|E\|_\infty = 63/128 < 1/2$) (Theorem 7). We generalize the cyclic flattening family to all $h \ge 3, n \ge 3$ at $\rho = (n-1)/(n-1+h)$, prove $R_{\mathbb{R}}(Z_{3,3,t}^{\mathrm{cyc}}) = 2 < 3 = R_{\mathbb{Q}}(Z_{3,3,t}^{\mathrm{cyc}})$ for every $t \ge 1$ via a consecutive-square Hessian sandwich, and construct simultaneous $(\lceil hn/(h+1)\rceil, \dots, \lceil hn/(h+1)\rceil)$ witnesses at $\rho = 1/2$ for all $n \ge 1, h \ge 3$ (Theorem 8). Finally, $\mathbf{1}$-contraction yields the exact two-mode slice-rank lower bound $\mathrm{sr}_2(Z) \ge \lceil \rho n \rceil$ for $\epsilon < \min\{n^{-(h-1)/2}, n^{-(h-2)/2}(2^{d/n} - 1)\}$ (Theorem 9; its general-$\epsilon$ counterpart cites [OAI, Theorem 2.1, p. 6]).

All constructive witnesses and finite claims are verified in exact integer and rational arithmetic (zero floating-point operations) by `verify/verify.py` and `verify/stress.py` (22 live mutations rejected, `-O` refused). Four algebraic cores (signed-mixed-radix index invariance for Theorem 3, the all-$h$ telescoping divisibility identities for Theorem 6, the complete 6-line CP-rank-$1$ error lower bound and $\rho \ge 1/2$ rigidity wall for Theorem 7, and the consecutive-square Hessian non-square proof for Theorem 8), together with elementary auxiliary scalar and termination lemmas for Theorems 1, 2, and 4 (21 declarations total), are formalized in standalone Lean 4.36.0 (`lean/TwoErrorCuts.lean`, standard axioms only). Remaining proofs are on paper and are not peer reviewed.

# 1. Introduction and prior work

In the unrefereed December 11, 2026 preprint *Arithmetic tensor geometry* [OAI], OpenAI introduced the two-error approximation model for an order-$h$ tensor $Y \in \mathbb{R}^{n_1 \times \dots \times n_h}$:
$$
Y = Z + G + E, \qquad 2^b Z \in \mathbb{Z}^{n_1 \times \dots \times n_h}, \qquad G \in 2^q \mathbb{Z}^{n_1 \times \dots \times n_h}, \qquad \|E\|_F \le \epsilon \|Y\|_F,
\tag{1}
$$
where $b, q \ge 1$ are integers and $\epsilon \ge 0$. Theorem 2.1 of [OAI] (December 11, 2026 edition, GitHub commit `0a7d702`, p. 6) proves that for any shared-index product tensor and any bipartition (cut) $A$ whose flattening $Y_A$ has rank $n_A$ (citing Zhou, Lemma 2.26, unread here, for the $J \otimes I$ flattening structure), every feasible $Z$ satisfies
$$
\operatorname{rank}(Z_A) \ge (1 - \epsilon^2)\, n_A \, \frac{q - \log_2\!\bigl(1 + \epsilon/\sqrt{1 - \epsilon^2}\bigr)}{b + q} \qquad (0 \le \epsilon < 1).
\tag{2}
$$
In our earlier preprint [P26a] (doi:10.5281/zenodo.25135691, December 13, 2026), we determined the exact minimum single-cut flattening rank $R(n, b, q, \epsilon) = \lceil nq/(b+q) \rceil$ of $I_n$ inside $(4^d - 1)^{-1/2} \le \epsilon < \min\{n^{-1/2}, 2^{d/n} - 1\}$ ($d = \gcd(b, q)$) ([P26a, Theorem 1]; note that nonemptiness of this single-cut window requires both $n < 4^d - 1$ and $(4^d - 1)^{-1/2} < 2^{d/n} - 1$, whereas the simultaneous-cut window below has exact nonemptiness condition $4 M_B^2 N L \le 4^d - 1$), proved the limiting law $R/n \to (1 - \epsilon^2)/(1 + \lambda)$ using [OAI, Theorem 2.1, p. 6] for the general-$\epsilon$ lower bound ([P26a, Theorem 2]), and studied simultaneous saturation of a cut family $\mathcal{F}$ at $\rho = q/(b+q) = a/p$ ($\gcd(a, p) = 1$). Specifically, [P26a, Theorems 4--5] proved that $p \mid R_{\mathcal{F}}$ (where $R_{\mathcal{F}}$ is the product of sizes of labels split identically by every cut in $\mathcal{F}$) is necessary for all $p, a$, and sufficient when $p$ is prime, $p = 2^k$, $a \in \{1, p-1\}$, or $2 \le p \le 13$ (using six computer-searched $\{0, \pm 1\}$ arrays at $p \in \{9, 10\}$; note also that for $p = 9, a \in \{2, 7\}$, scalar circulants $(1 - X)(1 + X^3 + X^6)$ and $1 + X + X^2$ already suffice, so only four arrays required search). For a single shared label on $h \ge 3$ parties, [P26a, Theorem 6 and Proposition 7] (requiring $b, q \ge 1$) showed that saturating one cut forces rank at least $n$ on every other cut, and computed the exact three-cut Pareto frontier $\{(3,3,3)\} \cup S_3 \cdot (2,4,4)$ for $Y_4$ at $b = q = 18$, $\epsilon = 1/32$.

Three parallel external works posted December 12--13, 2026 address single-cut or code-tensor cases of [OAI, Theorem 2.1]:

- `Foundation-0/math0` PR #91 [F0-math0] (December 12, 2026, `dec12_engines/tensor/README.md` read verbatim) provides a C11/Python single-cut dyadic oracle and witnesses $A_{ij} = 2^{q(i-j)}$ matching $\lceil nq/(b+q) \rceil$ at $r = 32, q = 4$ for $b \in \{0, 4, 8, 12, 16\}$ (noting a gap at $b = 6$).
- `Foundation-0/ground0` PR #42 [F0-ground0] (December 12, 2026, `theorems/robust-cut-rank-modular-wrap/README.md` read verbatim) provides a single-cut $I_{12}$ verifier (20/24 exact ceiling hits) and modular-wrap kurtosis thresholds with an iso-moment regrouping counterexample.
- Peiwei Wu and Qian Peng [WP26] (doi:10.5281/zenodo.25145386, December 13, 2026) prove a single-cut dyadic rank phase transition at modulus exponent $k/2$ for the Walsh--Hadamard matrix $H_{2^k}$, multipartite SLOCC strong converses, and Gaussian-cut two-error stability for finite abelian subgroup/coset code tensors.

None of [OAI], [F0-math0], [F0-ground0], or [WP26] treats simultaneous multi-cut saturation for composite denominators or beyond-flattening ordinary CP tensor rank and two-mode slice rank on $Y_n$.

**Methods credited.** The simultaneous-cut necessity proof ($p \mid R_{\mathcal{F}}$), the reduction to a $p \times p$ integer matrix $B$ with dyadic scaling $H_{ij} = 2^{d(i-j)} B_{ij}$, and the three-party cyclic construction follow [P26a, Sections 3.5--3.8]. The general-$\epsilon$ ($0 \le \epsilon < 1$) flattening lower bound cited in Theorem 9(2) is from the unrefereed preprint [OAI, Theorem 2.1, p. 6] and is not reproved here. The matrix-polynomial band framework contrasts with rational quasi-triangularization over arbitrary fields in Anguas, Dopico, Hollister, and Mackey [ADHM23] (doi:10.1016/j.laa.2023.01.023, Theorem 3.1, as cited in [P26a]; journal text not reread here). Classical results used in the paper proofs are Jacobi's complementary minor identity, Gauss's lemma for monic polynomials over $\mathbb{Z}[X]$, and the Hessian/Cayley-hyperdeterminant classification of binary cubics over $\mathbb{R}$ and $\mathbb{Q}$.

**Prior-work search statement.** On 2026-12-14, we searched arXiv, OpenAlex, Zenodo REST API, GitHub (`openai/math`, `Foundation-0/math0`, `Foundation-0/ground0`, `google-deepmind/formal-conjectures`), Hexagon (`hexagonmath.org`), Anonymath (`anonymath.ai`), and Palomar (`palomar-registry.org`, 2,723 Lean entries) for `"two-error"`, `"simultaneous"`, `"cut rank"`, `"composite"`, and `"arithmetic tensor geometry"`. We found no earlier published or external preprint proving Theorems 1--9 or Computational result 1; this is not a claim of priority.

# 2. Results

## Notation and conventions

Throughout, $b, q \ge 1$ are positive integers, $d = \gcd(b, q)$, and $\rho = q/(b+q) = a/p$ in lowest terms ($\gcd(a, p) = 1$, $1 \le a < p$). For a shared-index product tensor $Y$ with label sizes $s_e \ge 2$, $N = \prod_e s_e = \|Y\|_F^2$. For a nonempty collection $\mathcal{F}$ of bipartitions (cuts) of the $h \ge 2$ parties, let $n_A = \prod_{e \text{ split by } A} s_e$, $L = \max_{A \in \mathcal{F}} n_A$, and $R_{\mathcal{F}} = \prod_{e \text{ common}} s_e$, where a label is *common* if every cut in $\mathcal{F}$ splits its support into the same two nonempty subsets (up to reversal). A decomposition (1) is *feasible* for $(Y; b, q, \epsilon)$, and a cut $A \in \mathcal{F}$ is *saturated* when $\operatorname{rank}_{\mathbb{Q}}(Z_A) = \rho n_A$. For a matrix $B \in \mathbb{Z}^{p \times p}$, set $M_B := \max_{0 \le i < j < p} |B_{ij}|$ (with $M_B = 0$ if $B$ is lower triangular).

By [P26a, Section 3.7], given a mixed-radix factorization $p = s_1 s_2 \cdots s_k$ dividing $R_{\mathcal{F}}$ (where each digit $s_\ell$ divides a distinct common-label factor, or multiple prime digits come from a single common label), simultaneous saturation of all $A \in \mathcal{F}$ holds inside the error window
$$
M_B (4^d - 1)^{-1/2} \le \epsilon \le \frac{1}{2\sqrt{NL}}
\tag{3}
$$
(nonempty if and only if $4 M_B^2 N L \le 4^d - 1$) whenever there exists an integer matrix $B \in \mathbb{Z}^{p \times p}$ satisfying:

- **(C1) Band and diagonal condition:** $B_{ii} = 1$ for all $0 \le i < p$, and $B_{ij} = 0$ whenever $(j - i) \bmod p > p - a$ (residues in $\{0, \dots, p - 1\}$).
- **(C2) Partial-transpose rank condition:** $\operatorname{rank}_{\mathbb{Q}}(B^{\mathrm{PT}_S}) = a$ for all $2^k$ subsets $S \subseteq \{1, \dots, k\}$ of digits.

Indeed, setting $H_{ij} = 2^{d(i - j)} B_{ij}$ preserves every partial-transpose rank by digitwise diagonal scaling (Theorem 3), places entries with $i > j$ into $-G \in 2^q \mathbb{Z}$ (since $i - j \ge a \Rightarrow d(i - j) \ge q$), places $2^b H$ in $\mathbb{Z}^{p \times p}$ (since $j - i \le p - a \Rightarrow b + d(i - j) \ge 0$), and produces upper-triangular squared error
$$
\|E_{\mathrm{blk}}\|_F^2 = \sum_{0 \le i < j < p} 4^{-d(j - i)} B_{ij}^2 \le M_B^2 \sum_{t=1}^{p - a} (p - t) 4^{-dt} < \frac{M_B^2\, p}{4^d - 1} \le \epsilon^2 p.
$$
Tensoring with the identity on the remaining $N/p$ index coordinates preserves the relative Frobenius error and multiplies every cut rank by $n_A / p$. Moreover, since $\epsilon \le (2\sqrt{NL})^{-1} \le (2 n_A)^{-1} < \min\{n_A^{-1/2}, 2^{d/n_A} - 1\}$ (using $2^x - 1 > x \ln 2 > x/2$ for all $x > 0$), necessity of $p \mid R_{\mathcal{F}}$ holds across the entire window (3) by [P26a, Theorem 4(i)].

For a single shared label of size $n \ge 2$ across $h \ge 2$ parties, write $Y_n := \sum_{i=0}^{n-1} e_i^{\otimes h} \in \mathbb{R}^{n^{\otimes h}}$ ($\|Y_n\|_F^2 = n$). Let $R_{\mathrm{CP}}(Y_n; b, q, \epsilon)$ (over $\mathbb{Q}$, $\mathbb{R}$, or $\mathbb{C}$ as indicated) denote the minimum ordinary tensor (CP) rank of a feasible $Z$. For an order-$h$ tensor $Z$, its *two-mode slice rank* $\mathrm{sr}_2(Z)$ is the minimum of $r_1 + r_2$ over all decompositions of $Z$ into $r_1$ slices along one mode $m_1$ and $r_2$ slices along a second distinct mode $m_2$ (with no slices along the remaining $h - 2$ modes).

## 2.1 Pillar I: Simultaneous Composite Two-Error Tensor Cuts

**Theorem 1 (Total-Unimodularity Euclidean Construction and Universal Polynomial Determinant).** For every integer $s \ge 2$ and every integer $1 \le r < s$, define $U_{s, r} \in \{-1, 0, 1\}^{r \times s}$ recursively by:

- Base case ($r = s$): $U_{s, s} := I_s$.
- Padding step ($2r \le s$): $U_{s, r} := [I_r \mid U_{s - r, r}]$.
- Duality step ($2r > s$): write $U_{s, s - r} = [I_{s - r} \mid A]$ and set $U_{s, r} := [I_r \mid -A^\top]$.

Then:

1. $U_{s, r}$ is totally unimodular (every square minor lies in $\{-1, 0, 1\}$), and every cyclic $r$-window $W_x := (U_{s, r})_{:, [x, x-1, \dots, x-r+1] \bmod s}$ ($0 \le x < s$) satisfies $\det(W_x) \in \{-1, +1\}$.
2. Defining row $x$ of $M_0^{(r)}$ by $(M_0^{(r)})_{x, :} := e_0^\top W_x^{-1} U_{s, r}$ produces an explicit matrix $M_0^{(r)} \in \{-1, 0, 1\}^{s \times s}$ of exact rational rank $r$, with $(M_0^{(r)})_{x, x} = 1$, $(M_0^{(r)})_{x, y} = 0$ whenever $(y - x) \bmod s > s - r$, and boundary entries $(M_0^{(r)})_{x, (x + s - r) \bmod s} \in \{-1, +1\}$.
3. Splitting $M_0^{(r)} = (M_0^{(r)})^{\ge} + (M_0^{(r)})^{<}$ into upper-triangular (including diagonal) and strictly lower-triangular parts, the polynomial matrix $A^{(1, s, s - r)}(X) := (M_0^{(r)})^{\ge} + X (M_0^{(r)})^{<} \in \mathbb{Z}[X]^{s \times s}$ satisfies the universal determinant identity
   $$
   \det\bigl((M_0^{(r)})^{\ge} + X (M_0^{(r)})^{<}\bigr) = (1 - X)^{s - r}.
   \tag{4}
   $$

**Theorem 2 (Exact Sharp-Window Classification for $p = 2^e s$ in $\{-1, 0, 1\}$).** Let $e \ge 1$, $s \ge 2$, $Q = 2^e$, $p = 2^e s$, and let $1 \le a < p$ be any integer. Write $a = m s + r$ with $0 \le m < Q$ and $0 \le r < s$, expand $Q - 1 - m = \sum_{j \in S} 2^j$ in binary ($S \subseteq \{0, \dots, e - 1\}$), and set $g_{m + 1}(X) := \prod_{j \in S} (1 + X^{2^j})$. Define the $Q$-block-circulant matrix $B \in \mathbb{Z}^{p \times p}$ from the polynomial matrix
$$
B(X) := \begin{cases}
(1 - X)\, g_{m + 1}(X)\, I_s \pmod{X^Q - 1} & \text{if } r = 0, \\[4pt]
g_{m + 1}(X)\bigl((M_0^{(r)})^{\ge} + X (M_0^{(r)})^{<}\bigr) \pmod{X^Q - 1} & \text{if } 1 \le r < s.
\end{cases}
\tag{5}
$$
Then $B \in \{-1, 0, 1\}^{p \times p}$ ($M_B \le 1$), $B$ satisfies (C1), and $\operatorname{rank}_{\mathbb{Q}}(B^{\mathrm{PT}_S}) = a$ for all $2^{e + 1}$ subsets $S \subseteq \{1, \dots, e + 1\}$ in the mixed-radix factorization $(2, \dots, 2, s)$. Consequently, inside the unmodified sharp error window
$$
(4^d - 1)^{-1/2} \le \epsilon \le \frac{1}{2\sqrt{NL}} \qquad (\text{nonempty if and only if } 4NL \le 4^d - 1),
\tag{6}
$$
for every prime $s \ge 2$ and every coprime $1 \le a < 2^e s$, simultaneous saturation of $\mathcal{F}$ holds if and only if $p \mid R_{\mathcal{F}}$. For composite $s$, the same matrix $B \in \{-1, 0, 1\}^{p \times p}$ gives sufficiency whenever a single common label has size divisible by $s$ (or all prime factors of $s$ share orientation across $\mathcal{F}$), though splitting composite $s$ across separate common labels can change rank (verified explicitly at $p = 18 = 2 \cdot 9, a = 5$ under $(2, 3, 3)$, where rank jumps from $5$ to $7$).

**Theorem 3 (Universal Signed-Mixed-Radix Partial-Transpose Invariance).** Let $k \ge 2$, $p = s_1 s_2 \cdots s_k = Q s$ with $Q = s_1 \cdots s_{k - 1}$ and $s = s_k$, and let $W_\ell := \prod_{j = \ell + 1}^{k - 1} s_j$ ($1 \le \ell \le k - 1$, $W_{k - 1} = 1$). Let $B \in \mathbb{F}^{p \times p}$ be any $Q$-block-circulant matrix $B_{(u, x), (v, y)} = (M_{(v - u) \bmod Q})_{x, y}$ over an arbitrary field $\mathbb{F}$. For every subset $S \subseteq \{1, \dots, k\}$:

1. For $T \subseteq \{1, \dots, k - 1\}$, both the digit-reversal involution $J_T(u_1, \dots, u_{k-1}) := (u'_\ell)$ ($u'_\ell = s_\ell - 1 - u_\ell$ for $\ell \in T$, else $u_\ell$) and the signed-mixed-radix carry map $\pi_T(u) := \bigl(\sum_{\ell = 1}^{k - 1} (-1)^{\mathbf{1}_{\ell \in T}} W_\ell u_\ell\bigr) \bmod Q$ are bijections on $\{0, \dots, Q - 1\}$ differing by a constant modulo $Q$, and satisfy
   $$
   B^{\mathrm{PT}_S} = \begin{cases}
   (J_S \otimes I_s) B (J_S \otimes I_s) = (P_S \otimes I_s)^\top B (P_S \otimes I_s) & (k \notin S), \\[4pt]
   \bigl((J_{S^c} \otimes I_s) B (J_{S^c} \otimes I_s)\bigr)^\top = \bigl((P_{S^c} \otimes I_s)^\top B (P_{S^c} \otimes I_s)\bigr)^\top & (k \in S),
   \end{cases}
   \tag{7}
   $$
   where $P_T$ is the permutation matrix of $\pi_T$. In particular, $\operatorname{rank}_{\mathbb{F}}(B^{\mathrm{PT}_S}) = \operatorname{rank}_{\mathbb{F}}(B)$ for all $2^k$ subsets $S$.
2. For any integer $d \ge 1$ and the dyadic scaling $H_{ij} := 2^{d(i - j)} B_{ij}$, there exists an invertible diagonal matrix $D_S$ (with diagonal exponent $d \sum_{\ell=1}^k (-1)^{\mathbf{1}_{\ell \in S}} W_\ell^{\mathrm{full}} u_\ell$) such that $H^{\mathrm{PT}_S} = D_S B^{\mathrm{PT}_S} D_S^{-1}$, so $\operatorname{rank}_{\mathbb{Q}}(H^{\mathrm{PT}_S}) = \operatorname{rank}_{\mathbb{Q}}(B)$ for all $2^k$ subsets $S$.

**Theorem 4 (Multiplicative Cyclotomic Band Factorization and Companion Factorization).** Let $s \ge 2$ and $N \ge 0$, and define the integral band class $\mathcal{R}_s(N) \subseteq \mathbb{Z}[X]^{s \times s}$ to consist of all polynomial matrices $C(X)$ such that $C(0)$ is unit upper triangular and $\deg C_{x, y}(X) \le \lfloor (N + x - y)/s \rfloor$ for all $0 \le x, y < s$ ($\deg 0 = -\infty$).

1. *(Submultiplicativity and multiplicative reduction.)* $\mathcal{R}_s(N_1) \cdot \mathcal{R}_s(N_2) \subseteq \mathcal{R}_s(N_1 + N_2)$. If $Q \ge 1$, $p = Q s$, $1 \le a < p$, and for each $c \mid Q$ we have $0 \le d_c \le s$ with $\sum_{c \mid Q} \varphi(c) d_c = p - a$ together with a building block $A^{(c, s, d_c)}(X) \in \mathcal{R}_s(\varphi(c) d_c)$ satisfying $\det A^{(c, s, d_c)}(X) = \pm \Phi_c(X)^{d_c}$ and $\operatorname{nullity}_{\mathbb{C}}\bigl(A^{(c, s, d_c)}(\zeta_c)\bigr) = d_c$ (where $\Phi_c$ is the $c$-th cyclotomic polynomial and $\zeta_c = e^{2\pi i/c}$), then $B(X) := \prod_{c \mid Q} A^{(c, s, d_c)}(X) \pmod{X^Q - 1}$ defines a $Q$-block-circulant matrix $B \in \mathbb{Z}^{p \times p}$ satisfying both (C1) and (C2) for every mixed-radix factorization of $Q$ together with trailing digit $s$.
2. *(Companion-factorization equivalence.)* Let $f(X) = \Phi_c(X)$ have degree $\phi = \varphi(c)$ and let $w = \phi d$. If $K_0, \dots, K_{s - 1} \in \mathrm{GL}_w(\mathbb{Z})$ are unimodular companion matrices of the form $K_x = \begin{pmatrix} 0 & \varepsilon_x \\ I_{w - 1} & v_x \end{pmatrix}$ ($\varepsilon_x \in \{\pm 1\}$) whose product $P = K_0 \cdots K_{s - 1}$ satisfies $f(P) = 0$, then the $s$-periodic band operator with rows $[1, \varepsilon_x (v_x)_0, \dots, \varepsilon_x (v_x)_{w - 2}, -\varepsilon_x]$ yields a building block $A^{(c, s, d)}(X) \in \mathcal{R}_s(w)$ with $\det A^{(c, s, d)}(X) = \Phi_c(0)^d \Phi_c(X)^d$ and $\operatorname{nullity}_{\mathbb{C}}\bigl(A^{(c, s, d)}(\zeta_c)\bigr) = d$.
3. *(Universal polynomial-matrix duality.)* For all $c \ge 1, s \ge 2, 0 \le d \le s$, a building block $A^{(c, s, d)}(X) \in \mathcal{R}_s(\varphi(c) d)$ exists if and only if $A^{(c, s, s - d)}(X) \in \mathcal{R}_s(\varphi(c)(s - d))$ exists, given explicitly by $A^{(c, s, s - d)}(X) = \Phi_c(0) \Phi_c(X) \bigl(A^{(c, s, d)}(X)\bigr)^{-1} \in \mathbb{Z}[X]^{s \times s}$.
4. *(Closed-form building blocks, zero search.)* A building block $A^{(c, s, d)}(X) \in \mathcal{R}_s(\varphi(c) d)$ exists explicitly in closed form in each of the following regimes:

    - **(a) $\varphi(c) = 1$ ($c \in \{1, 2\}$), all $s \ge 2$, all $0 \le d \le s$:** $A^{(1, s, d)}(X)$ from Theorem 1 (in $\{-1, 0, 1\}$), and $A^{(2, s, d)}(X) = A^{(1, s, d)}(-X)$.
    - **(b) $d \in \{0, 1, s - 1, s\}$, all $c \ge 1$, all $s \ge 2$:** $d = 0$ ($I_s$), $d = s$ ($\Phi_c(0)\Phi_c(X) I_s$), $d = 1$ via Pascal-triangle Krylov coset-bridging, and $d = s - 1$ by Part 3.
    - **(c) Stride-$g$ interleaving reduction ($\gcd(s, d) = g > 1$):** any block $A^{(c, s/g, d/g)}(X)$ lifts to $A^{(c, s, d)}(X) \cong I_g \otimes A^{(c, s/g, d/g)}(X)$ (closing in particular all $d \mid s$ and all $(s - d) \mid s$).
    - **(d) Large block size $s \ge \varphi(c) d$ (and by duality $s \ge \varphi(c)(s - d)$), all $c \ge 1, d \ge 1$:** via block-Kronecker peeling ($s = w$), 3-line $L_1$-elimination ($w < s < w + d$), and $C_{\Phi_c} \otimes I_d = K^d$ combined with exact $I_w$ companion factorization ($s \ge w + d$).

**Theorem 5 (Infinite Closed-Form Composite Denominator Families).** Let $p \ge 2$ be an integer and let $1 \le a < p$ with $\gcd(a, p) = 1$. In each of the following infinite families, there exists an explicit zero-search block-circulant integer matrix $B \in \mathbb{Z}^{p \times p}$ satisfying (C1) and (C2) for all $2^k$ partial transposes in the prime-digit factorization of $p$ (with the trivial single-digit case $k = 1$, $p \in \{2, 3\}$ holding since $\operatorname{rank}(B^\top) = \operatorname{rank}(B)$), so that simultaneous cut saturation of $\mathcal{F}$ holds inside window (3) (nonempty if and only if $4 M_B^2 N L \le 4^d - 1$) if and only if $p \mid R_{\mathcal{F}}$:

1. $p = 2^e r$ for all $e \ge 0$ and prime $r \ge 2$ (with $M_B \le 1$, unmodified window $4NL \le 4^d - 1$, by Theorem 2);
2. $p = 2^\alpha 3^\beta$ for all $\alpha, \beta \ge 0$ with $p \ge 2$; more generally, for any mixed-radix factorization $p = s_1 \cdots s_k$ with $s := \max_\ell s_\ell \in \{4, 6\}$, the same closed-form construction satisfies (C1) and (C2) for all $2^k$ partial transposes of $(s_1, \dots, s_k)$ keeping the composite trailing digit $s$ unsplit (hence suffices whenever a single common label has size divisible by $s$, or the prime factors of $s$ share orientation across $\mathcal{F}$; splitting composite $s \in \{4, 6\}$ across separate common labels can change rank, verified explicitly at $p = 30 = 5 \cdot 6$, $a = 7$ under $(5, 2, 3)$, where rank jumps from $7$ to $19$);
3. $p = 2^e \cdot 3 \cdot r$ for all $e \ge 0$ and prime $r \ge 2$ (in particular all $p = 3r, 6r, 12r, 24r, \dots$; and for composite $r$ whenever $r$ is carried by an unsplit common label).

In particular, closed-form zero-search constructions prove sufficiency of $p \mid R_{\mathcal{F}}$ for every composite $4 \le p \le 24$ (replacing the computer-checked arrays at $p \in \{9, 10\}$ in [P26a, Theorem 5]) and for all composite $p \le 48$ except $p \in \{25, 35, 45\}$ (and e.g. $p = 60 = 2^2 \cdot 3 \cdot 5$). The sole remaining open regime for the multiplicative cyclotomic method is the Range-II band $2 \le d < s/2$, $\gcd(s, d) = 1$, $d < s < \varphi(c) d$ (when no decomposition $\sum_{c \mid Q} \varphi(c) d_c = p - a$ avoids it).

**Computational result 1 (Explicit Range-II Building Blocks for $p \in \{25, 35, 45, 50\}$).** Four explicit integer band operators (stored in `verify/verify.py`, `RANGE_II_ROWS`) for $(c, s, d) \in \{(5, 5, 2), (5, 7, 2), (5, 7, 3), (9, 5, 2)\}$ satisfy $\det A(X) = \Phi_c(X)^d$ and $\operatorname{nullity}_{\mathbb{C}}(A(\zeta_c)) = d$ (verified via exact polynomial-matrix duality and rank). Combined with Theorem 4 (and $X \mapsto -X$ for $\Phi_{10}(X) = \Phi_5(-X)$), these yield verified block-circulant integer matrices $B \in \mathbb{Z}^{p \times p}$ satisfying (C1) and (C2) across all coprime numerators $1 \le a < p$ and all prime-digit partial transposes for $p \in \{25, 35, 45, 50\}$ (88 witnesses, 528 partial transposes, plus 3 explicit dyadic lifts at $p = 25$). Together with Theorem 5, exact sufficiency of $p \mid R_{\mathcal{F}}$ in window (3) is verified for every composite $4 \le p \le 48$ and $p = 50$.

## 2.2 Pillar II: Beyond-Flattening CP Rank, Slice Rank, and Multi-Cut Bounds

**Theorem 6 (Closed-Form All-$h$ Telescoping CP-Rank-$1$ Family at $\rho = 2/(h + 2)$).** For every integer $h \ge 2$ and every integer $t \ge 1$, set $b := ht$, $q := 2t$ (so $\rho = 2/(h + 2)$), and define the rational CP-rank-$1$ tensor
$$
Z_{h, t} := \bigl(e_0 + (2^{(h + 1)t} - 2^t) e_1\bigr)^{\otimes (h - 1)} \otimes \bigl((1 + 2^{-ht}) e_0 + (-1)^{h - 1} 2^{-(h - 1)t} e_1\bigr) \in 2^{-b} \mathbb{Z}^{2^{\otimes h}}.
\tag{8}
$$

1. $Z_{h, t}$ admits a decomposition $Y_2 = Z_{h, t} + G + E$ with $2^b Z_{h, t} \in \mathbb{Z}^{2^{\otimes h}}$, $G \in 2^q \mathbb{Z}^{2^{\otimes h}}$, exact entrywise maximum error $\|E\|_\infty = 2^{-t}$, and exact squared relative Frobenius error
   $$
   \epsilon_{h, t}^2 := \frac{\|E\|_F^2}{2} = \frac{(1 + 4^{-t})^h - 1}{2} \xrightarrow{t \to \infty} 0.
   \tag{9}
   $$
   In particular, $Z_{h, t}$ has CP rank $1$ (hence simultaneous flattening rank $1$ across all $2^{h - 1} - 1$ bipartitions of the $h$ parties) at $\rho = 2/(h + 2) > 1/h$ for every $h \ge 3$.
2. For every integer $n \ge 2$, the direct sum $Z_{h, t}^{\oplus \lfloor n/2 \rfloor}$ (plus $e_{n - 1}^{\otimes h}$ when $n$ is odd) is feasible for $(Y_n; ht, 2t, \epsilon)$ whenever $\epsilon^2 \ge \frac{\lfloor n/2 \rfloor}{n}((1 + 4^{-t})^h - 1)$, has exact CP rank $\lceil n/2 \rceil$ (and rank $\lceil n/2 \rceil$ on every cut), and yields $R_{\mathrm{CP}}(Y_n; ht, 2t, \epsilon) \le \lceil n/2 \rceil$. Whenever both $\frac{\lfloor n/2 \rfloor}{n}((1 + 4^{-t})^h - 1) \le \epsilon^2$ and $\epsilon < \min\{n^{-1/2}, 2^{t/n} - 1\}$ (a nonempty $\epsilon$-window for all sufficiently large $t$) and $\lceil 2n/(h + 2) \rceil = \lceil n/2 \rceil$ (for instance $h = 3, n \in \{2, 3, 4, 6\}$, or $h \in \{4, 5\}, n = 4$), equality holds: $R_{\mathrm{CP}}(Y_n; ht, 2t, \epsilon) = \lceil n/2 \rceil$.

**Theorem 7 (Exact CP-Rank-$1$ Error Lower Bound and $\rho \ge 1/2$ Rigidity Wall).** Let $h \ge 3$ and $b, q \ge 1$ be integers. Suppose $Z \in 2^{-b} \mathbb{Z}^{2^{\otimes h}}$ has CP rank $1$ over $\mathbb{C}$ (in particular over $\mathbb{R}$ or $\mathbb{Q}$) and satisfies $Y_2 = Z + G + E$ with $G \in 2^q \mathbb{Z}^{2^{\otimes h}}$ and $\delta := \|E\|_\infty < 1/2$.

1. *(Exact error lower bound.)* Then
   $$
   \delta(1 + 2\delta) \ge 2^{q - b}, \qquad \text{equivalently} \qquad \|E\|_\infty \ge \frac{2^{q - b}}{1 + 2\|E\|_\infty}.
   \tag{10}
   $$
   At $h = 3$ and $(b, q) = (3t, 2t)$, Theorem 6 attains $\|E\|_\infty = 2^{-t} = 2^{q - b}$, matching the leading exponent and constant $1$ of (10) as $t \to \infty$.
2. *(Exact rigidity wall at $\rho \ge 1/2$.)* Whenever $q \ge b$ (i.e., $\rho \ge 1/2$) and $\|E\|_\infty < 1/2$ (in particular whenever $\epsilon < 1/(2\sqrt{2})$), no CP-rank-$1$ feasible tensor $Z$ exists over $\mathbb{C}$, $\mathbb{R}$, or $\mathbb{Q}$; hence $R_{\mathrm{CP}}(Y_2; b, q, \epsilon) = 2$. The strict bound $\|E\|_\infty < 1/2$ is sharp: at $b = q = 1$, $Z = \frac{1}{2} \mathbf{1}^{\otimes h}$ has CP rank $1$ and $\|E\|_\infty = 1/2$.
3. *(Finite-precision witnesses for $\rho \in (2/5, 1/2)$.)* The bound (10) does not exclude $\rho \in (2/5, 1/2)$ at sufficiently high precision: at $h = 3$, the explicit symmetric rational CP-rank-$1$ tensor $Z = \frac{2019}{2048} (1, 468717)^{\otimes 3}$ is feasible at $(b, q) = (11, 8)$ ($\rho = 8/19 > 2/5$) with exact $\epsilon^2 = 47797/1048576 < 1/16$ ($\|E\|_\infty = 283/2048$), and $Z = \frac{65}{128}(1, 4033)^{\otimes 2} \otimes (1, 63)$ is feasible at $(b, q) = (7, 5)$ ($\rho = 5/12$) with $\|E\|_\infty = 63/128 < 1/2$ ($\epsilon^2 = 1985/4096$). Exhaustive search in `verify/stress.py` confirms that zero symmetric CP-rank-$1$ witnesses exist for $h = 3$ with $\rho > 2/5$, $\epsilon \le 1/4$, and $b + q \le 17$.

**Theorem 8 (All-$h$ Cyclic Family, Real vs. Rational CP-Rank Separation, and All-$n$ Multi-Cut Bound).**

1. *(All-$h$ cyclic family.)* For all integers $h \ge 3$, $n \ge 3$, $t \ge 1$, put $x := 2^{-t}$, $b := ht$, $q := (n - 1)t$ ($\rho = (n - 1)/(n - 1 + h)$), $v_i := e_i - x e_{i + 1}$ ($0 \le i \le n - 2$), and $v_{n - 1} := e_{n - 1} - x^{-(n - 1)} e_0$. Then for every $\epsilon \ge \epsilon_0(n, h, t)$, $Z_{n, h, t}^{\mathrm{cyc}} := \sum_{i = 0}^{n - 1} v_i^{\otimes h}$ is feasible for $(Y_n; ht, (n - 1)t, \epsilon)$ with exact squared relative error
   $$
   \epsilon_0^2(n, h, t) = \frac{n - 1}{n}\bigl((1 + 4^{-t})^h - 1\bigr),
   \tag{11}
   $$
   has exact rank $n - 1$ across all $h$ single-mode ($1$-vs-$(h - 1)$) flattenings, and has exact rank $n$ across every balanced $k$-vs-$(h - k)$ flattening ($2 \le k \le h - 2$).
2. *(Exact real vs. rational CP-rank separation at $n = 3, h = 3$.)* For $n = 3, h = 3$ ($\rho = 2/5$) and every integer $t \ge 1$, the cyclic witness $Z_{3, 3, t}^{\mathrm{cyc}}$ satisfies
   $$
   R_{\mathbb{R}}\bigl(Z_{3, 3, t}^{\mathrm{cyc}}\bigr) = 2 \;<\; 3 = R_{\mathbb{Q}}\bigl(Z_{3, 3, t}^{\mathrm{cyc}}\bigr).
   \tag{12}
   $$
   (By contrast, Theorem 6 yields a feasible witness $Z_{3, t} \oplus e_2^{\otimes 3}$ at the same parameters $(b, q) = (3t, 2t)$ with $R_{\mathbb{Q}} = 2$.)
3. *(All-$n$, all-$h$ simultaneous single-mode flattening bound at $\rho = 1/2$.)* For every $h \ge 3$, $n \ge 1$, and $t \ge 1$ ($b = q = ht$, $\rho = 1/2$), writing $n = m(h + 1) + r$ ($0 \le r \le h$), whenever $\epsilon^2 \ge \frac{m h}{n}((1 + 4^{-t})^h - 1)$ the direct sum $(Z_{h + 1, h, t}^{\mathrm{cyc}})^{\oplus m} \oplus Y_r$ is feasible for $(Y_n; ht, ht, \epsilon)$ with squared relative error $\frac{m h}{n}((1 + 4^{-t})^h - 1)$ and achieves simultaneous rank $\lceil h n / (h + 1) \rceil$ on all $h$ single-mode flattenings. In particular, for $h = 3$ and every $n \ge 1$ (even or odd), all three flattenings simultaneously attain rank $\lceil 3n / 4 \rceil$ at $\rho = 1/2$.

**Theorem 9 (Exact Two-Mode Slice-Rank Lower Bound via $\mathbf{1}$-Contraction).** Let $h \ge 3$, $n \ge 2$, and $b, q \ge 1$ be integers with $d = \gcd(b, q)$ and $\rho = q/(b + q)$. Suppose $Z \in 2^{-b} \mathbb{Z}^{n^{\otimes h}}$ is feasible for $(Y_n; b, q, \epsilon)$.

1. *(Self-contained sharp-window bound.)* If $\epsilon < \min\bigl\{n^{-(h - 1)/2},\; n^{-(h - 2)/2}(2^{d/n} - 1)\bigr\}$, then
   $$
   \mathrm{sr}_2(Z) \ge \left\lceil \frac{n q}{b + q} \right\rceil = \lceil \rho n \rceil.
   \tag{13}
   $$
2. *(General-$\epsilon$ bound, cited from [OAI, Theorem 2.1, p. 6].)* For arbitrary $\epsilon \in [0, n^{-(h - 2)/2})$, setting $\epsilon_{\mathrm{eff}} := n^{(h - 2)/2} \epsilon < 1$, [OAI, Theorem 2.1, p. 6] implies
   $$
   \mathrm{sr}_2(Z) \ge (1 - \epsilon_{\mathrm{eff}}^2)\, n\, \frac{q - \log_2\!\bigl(1 + \epsilon_{\mathrm{eff}}/\sqrt{1 - \epsilon_{\mathrm{eff}}^2}\bigr)}{b + q}.
   \tag{14}
   $$

# 3. Proofs

## 3.1 Proof of Theorem 1 (Total-Unimodularity Euclidean Theorem)

*Termination.* Define the measure $\mu(s, r) := 2s + \mathbf{1}_{2r > s}$. When $r = s$ the recursion terminates. When $2r \le s$ and $1 \le r < s$, the padding step maps $(s, r) \mapsto (s - r, r)$ with $1 \le r \le s - r$ and $\mu(s - r, r) \le 2(s - r) + 1 < 2s = \mu(s, r)$. When $2r > s$ and $r < s$, the duality step maps $(s, r) \mapsto (s, s - r)$ with $1 \le s - r < s/2$ and $\mu(s, s - r) = 2s < 2s + 1 = \mu(s, r)$. (Formalized in `TwoErrorCuts.tu_step_pad` and `TwoErrorCuts.tu_step_dual`.)

*Part 1 (Total unimodularity and cyclic $r$-windows).* We proceed by induction on $\mu(s, r)$. For $r = s$, $U_{s, s} = I_s$ is totally unimodular and every cyclic $s$-window is a cyclic column permutation of $I_s$, with determinant $\pm 1$.

- *Padding step ($2r \le s$):* By induction, $U' := U_{s - r, r} = [I_r \mid A']$ is totally unimodular with all cyclic $r$-window determinants in $\{\pm 1\}$. For $U = [I_r \mid U'] = [I_r \mid I_r \mid A']$, any square submatrix that picks two identical columns from the first $2r$ columns has determinant $0$; otherwise the chosen columns from the first $2r$ columns are distinct standard basis vectors, so cofactor expansion reduces the minor to $\pm$ a minor of $A'$, which lies in $\{-1, 0, 1\}$. Thus $U$ is totally unimodular. Let $u_0, \dots, u_{s - 1}$ be the columns of $U$ (so $u_0, \dots, u_{r - 1} = e_0, \dots, e_{r - 1}$ and $u_r, \dots, u_{s - 1} = u'_0, \dots, u'_{s - r - 1}$ with $u'_0, \dots, u'_{r - 1} = e_0, \dots, e_{r - 1}$). For a cyclic $r$-window $W_x = [u_x, \dots, u_{x + r - 1}]$ (indices mod $s$, reversed order only flips sign):

    - if $0 \le x \le r$, $W_x$ consists of $e_x, \dots, e_{r - 1}, e_0, \dots, e_{x - 1}$ (a permutation of $I_r$, $\det = \pm 1$);
    - if $r \le x \le s - r$, $W_x$ is a contiguous $r$-window of $U'$ ($\det = \pm 1$);
    - if $s - r < x < s$, $W_x$ consists of $u'_{x - r}, \dots, u'_{s - r - 1}$ followed by $u_0, \dots, u_{x + r - s - 1} = u'_0, \dots, u'_{x + r - s - 1}$, which is identically the wrapping cyclic $r$-window of $U'$ starting at $x - r$ ($\det = \pm 1$).
- *Duality step ($2r > s$):* Write $k = s - r < s/2$ and $U' = U_{s, k} = [I_k \mid A]$ ($k \times s$). Because $U'$ is totally unimodular, $A$, $-A^\top$, and $[-A^\top \mid I_r]$ are totally unimodular; cyclically shifting columns left by $k$ gives $U_{s, r} = [I_r \mid -A^\top]$, which preserves total unimodularity and shifts cyclic windows by $k$. For Jacobi duality, consider $P = \begin{pmatrix} I_k & A \\ 0 & I_r \end{pmatrix}$ and $P^{-1} = \begin{pmatrix} I_k & -A \\ 0 & I_r \end{pmatrix}$ ($\det P = 1$). The top $k$ rows of $P$ form $U'$ and the rightmost $r$ columns of $P^{-1}$ form $([-A^\top \mid I_r])^\top$. By Jacobi's complementary minor identity, for any index set $J \subseteq \{0, \dots, s - 1\}$ of size $r$ with complement $J^c$ of size $k$, $\det([-A^\top \mid I_r]_{:, J}) = \pm \det(U'_{:, J^c})$. Since the complement of a cyclic $r$-window is a cyclic $k$-window, every cyclic $r$-window of $U_{s, r}$ has determinant $\pm 1$.

*Part 2 ($M_0^{(r)} \in \{-1, 0, 1\}^{s \times s}$).* For each $0 \le x < s$, $\det(W_x) \in \{\pm 1\}$ so $W_x^{-1}$ is integral. By construction, row $x$ satisfies $(M_0^{(r)})_{x, x} = 1$ and $(M_0^{(r)})_{x, (x - m) \bmod s} = 0$ for $1 \le m \le r - 1$, i.e., $(M_0^{(r)})_{x, y} = 0$ whenever $(y - x) \bmod s > s - r$. By Cramer's rule,
$$
(M_0^{(r)})_{x, y} = \frac{\det\bigl([u_y, u_{x - 1}, \dots, u_{x - r + 1}]\bigr)}{\det\bigl([u_x, u_{x - 1}, \dots, u_{x - r + 1}]\bigr)}.
$$
The denominator is $\pm 1$, and the numerator is either $0$ (repeated column) or $\pm$ an $r \times r$ minor of the totally unimodular matrix $U_{s, r}$, hence lies in $\{-1, 0, 1\}$. For $y = (x + s - r) \bmod s$, the column set $\{x - r + 1, \dots, x - 1, x + s - r\} \bmod s$ is a cyclic $r$-window, so the boundary entry lies in $\{\pm 1\}$. Every row of $M_0^{(r)}$ lies in $\operatorname{rowspan}(U_{s, r})$ (dimension $r$), while the leading $r \times r$ principal submatrix of $M_0^{(r)}$ is unit upper triangular (for $0 \le y < x < r$, $(y - x) \bmod s = s - (x - y) \ge s - r + 1 > s - r$), hence $\operatorname{rank}_{\mathbb{Q}}(M_0^{(r)}) = r$.

*Part 3 (Universal polynomial determinant).* Put $d_0 := s - r$ and $A(X) := (M_0^{(r)})^{\ge} + X (M_0^{(r)})^{<}$. For $0 \le x < r$ and $0 \le y < x$, we already noted $(M_0^{(r)})_{x, y} = 0$, so the first $r$ rows of $(M_0^{(r)})^{<}$ vanish identically; thus $A(X)$ has degree $0$ in $X$ on rows $0, \dots, r - 1$ and degree $\le 1$ on rows $r, \dots, s - 1$, whence $\deg_X \det A(X) \le d_0$. Writing $A(X) = M_0^{(r)} + (X - 1)(M_0^{(r)})^{<}$ and choosing $P, Q \in \mathrm{GL}_s(\mathbb{Q})$ with $P M_0^{(r)} Q = \operatorname{diag}(I_r, 0_{d_0})$, the bottom $d_0$ rows of $P A(X) Q$ are divisible by $X - 1$, so $(1 - X)^{d_0} \mid \det A(X)$ in $\mathbb{Q}[X]$. Comparing degrees yields $\det A(X) = c (1 - X)^{d_0}$ for a constant $c$. At $X = 0$, $A(0) = (M_0^{(r)})^{\ge}$ is unit upper triangular, so $c = \det A(0) = 1$, proving (4). (The auxiliary scalar normalization step is recorded in `TwoErrorCuts.tu_poly_det_identity`; Theorem 1 itself is proved on paper and verified on finite cases by code.)\ $\square$

## 3.2 Proof of Theorem 2 (Exact Sharp-Window Classification for $p = 2^e s$)

Let $Q = 2^e$, $a = ms + r$ ($0 \le m < Q$, $0 \le r < s$), and $g_{m + 1}(X) = \prod_{j \in S} (1 + X^{2^j})$ where $\sum_{j \in S} 2^j = Q - 1 - m$. Uniqueness of binary representations implies every coefficient of $g_{m + 1}(X)$ is in $\{0, 1\}$, $g_{m + 1}(0) = 1$, $\deg(g_{m + 1}) = Q - 1 - m$, and $g_{m + 1}(X) \mid (1 - X^Q)/(1 - X)$.

- *Case $r = 0$ ($m \ge 1$):* Here $g_m(X) := (1 - X) g_{m + 1}(X)$ has degree $Q - m \le Q - 1$, constant term $1$, and coefficients in $\{-1, 0, 1\}$ (differences of $\{0, 1\}$ entries). No wrap-around occurs modulo $X^Q - 1$, so $B(X) = g_m(X) I_s$ gives $B \in \{-1, 0, 1\}^{p \times p}$, $B_{ii} = 1$, and nonzero entries only at $(j - i) \bmod p = t s \le (Q - m) s = p - a$. Since $g_m(X)$ has $Q - m$ distinct roots among $\mu_Q$, $\operatorname{rank}_{\mathbb{Q}}(B) = \sum_{\zeta \in \mu_Q} \operatorname{rank}(g_m(\zeta) I_s) = m s = a$.
- *Case $1 \le r < s$:* Write $A(X) = (M_0^{(r)})^{\ge} + X (M_0^{(r)})^{<}$ from Theorem 1. For $x \le y$, $B_{x, y}(X) = (M_0^{(r)})_{x, y}\, g_{m + 1}(X)$ has degree $\le Q - 1 - m \le Q - 1$ (no wrap-around) and coefficients in $\{-1, 0, 1\}$. For $x > y$, $B_{x, y}(X) = (M_0^{(r)})_{x, y}\, X g_{m + 1}(X) \pmod{X^Q - 1}$. Because $X g_{m + 1}(X)$ has zero constant term and degree $Q - m \le Q$, wrap-around occurs only if $m = 0$ (moving the $X^Q$ term into the empty $X^0$ slot), so every coefficient of $X g_{m + 1}(X) \bmod (X^Q - 1)$ remains in $\{0, 1\}$, and multiplying by $(M_0^{(r)})_{x, y} \in \{-1, 0, 1\}$ yields $B \in \{-1, 0, 1\}^{p \times p}$. (The auxiliary index-wrap and coefficient-bound helper lemmas are recorded in `TwoErrorCuts.wrap_index_unique` and `TwoErrorCuts.kronecker_flag_entries_pm1`; Theorem 2 itself is proved on paper and verified on finite cases by code.)
- *Band condition (C1):* $B_{u s + x, u s + x} = g_{m + 1}(0) (M_0^{(r)})_{x, x} = 1$. For $B_{u s + x, v s + y} \neq 0$ with $t = (v - u) \bmod Q$: if $y \ge x$, then $t \le Q - 1 - m$ and $y - x \le s - r$, so $((vs + y) - (us + x)) \bmod p = ts + y - x \le (Q - 1 - m)s + (s - r) = p - a$; if $y < x$ and $t \ge 1$, then $t - 1 \le Q - 1 - m$ and $s + y - x \le s - r$, giving $(t - 1)s + (s + y - x) \le p - a$; if $y < x$ and $t = 0$, nonzero coefficient requires $m = 0$, giving $(Q - 1)s + (s + y - x) \le (Q - 1)s + (s - r) = p - a$.
- *Rank and partial transposes (C2):* By block DFT on $\mathbb{Z}/Q\mathbb{Z}$,
  $$
  \operatorname{rank}_{\mathbb{Q}}(B) = \sum_{\zeta \in \mu_Q} \operatorname{rank}_{\mathbb{C}}\bigl(g_{m + 1}(\zeta) A(\zeta)\bigr).
  $$
  At the $Q - 1 - m$ roots of $g_{m + 1}$ in $\mu_Q \setminus \{1\}$, the rank is $0$; at the remaining $m$ roots $\zeta \in \mu_Q \setminus \{1\}$, $g_{m + 1}(\zeta) \neq 0$ and $\det A(\zeta) = (1 - \zeta)^{s - r} \neq 0$ by (4), giving rank $s$; at $\zeta = 1$, $g_{m + 1}(1) = 2^{|S|} \neq 0$ and $\operatorname{rank}(A(1)) = \operatorname{rank}(M_0^{(r)}) = r$. Hence $\operatorname{rank}_{\mathbb{Q}}(B) = m s + r = a$. By Theorem 3, all $2^{e + 1}$ partial transposes on $(2, \dots, 2, s)$ have identical rank $a$. Window nonemptiness $(4^d - 1)^{-1/2} \le (2\sqrt{NL})^{-1}$ if and only if $4NL \le 4^d - 1$ is immediate by squaring (formalized in `TwoErrorCuts.simultaneous_window_nonempty`).\ $\square$

## 3.3 Proof of Theorem 3 (Signed-Mixed-Radix Partial-Transpose Invariance)

If $k \in S$, then $B^{\mathrm{PT}_S} = (B^{\mathrm{PT}_{S^c}})^\top$ with $k \notin S^c$, reducing to $k \notin S$. Assume $S \subseteq \{1, \dots, k - 1\}$ and set $\sigma_\ell := (-1)^{\mathbf{1}_{\ell \in S}}$. Under $\mathrm{PT}_S$, the row-column block difference changes from $v - u = \sum_{\ell=1}^{k-1} W_\ell (v_\ell - u_\ell)$ to
$$
v' - u' = \sum_{\ell = 1}^{k - 1} \sigma_\ell W_\ell (v_\ell - u_\ell).
$$
Let $c_S := \sum_{\ell \in S} W_\ell (s_\ell - 1)$. For every valid digit tuple $u = (u_1, \dots, u_{k - 1})$:

1. $J_S(u)$ is valid and satisfies $J_S(J_S(u)) = u$, hence $J_S$ is an involution (bijection) on $\{0, \dots, Q - 1\}$.
2. $J_S(u) = c_S + \sum_{\ell = 1}^{k - 1} \sigma_\ell W_\ell u_\ell$, so $\pi_S(u) \equiv J_S(u) - c_S \pmod Q$; since $J_S$ is a bijection on $\{0, \dots, Q - 1\}$, $\pi_S$ is also a bijection on $\{0, \dots, Q - 1\}$.
3. Consequently, $J_S(v) - J_S(u) = \sum_{\ell = 1}^{k - 1} \sigma_\ell W_\ell (v_\ell - u_\ell) \equiv \pi_S(v) - \pi_S(u) \pmod Q$, giving $(B^{\mathrm{PT}_S})_{(u, x), (v, y)} = B_{(J_S(u), x), (J_S(v), y)} = B_{(\pi_S(u), x), (\pi_S(v), y)}$, which is (7).

For the dyadic scaling $H_{ij} = 2^{d(i - j)} B_{ij}$ with full mixed-radix weights $W_\ell^{\mathrm{full}} = s W_\ell$ ($\ell < k$) and $W_k^{\mathrm{full}} = 1$, swapping digits in $S$ sends $i - j$ to $\sum_{\ell = 1}^k \sigma_\ell W_\ell^{\mathrm{full}}(u_\ell - v_\ell) = e_S(u) - e_S(v)$ where $e_S(u) := \sum_{\ell = 1}^k \sigma_\ell W_\ell^{\mathrm{full}} u_\ell$, yielding $H^{\mathrm{PT}_S} = D_S B^{\mathrm{PT}_S} D_S^{-1}$ with $(D_S)_{u, u} = 2^{d e_S(u)}$. (All index-level and injectivity steps are formalized in `TwoErrorCuts.revDigs_involutive`, `pt_diff_eq_signedSum_diff`, `block_circulant_pt_eq_rev`, and `signedSum_mod_injective`.)\ $\square$

## 3.4 Proof of Theorem 4 (Multiplicative Cyclotomic Band and Companion Factorization)

*Part 1.* View $C(X) \in \mathcal{R}_s(N)$ as an $s$-periodic infinite integer matrix $\widetilde{C}$ on $\mathbb{Z}$ defined by $\widetilde{C}_{us + x, vs + y} = [X^{v - u}] C_{x, y}(X)$. The condition $C \in \mathcal{R}_s(N)$ is identical to $\widetilde{C}_{i, i} = 1$ and $\widetilde{C}_{i, j} = 0$ unless $0 \le j - i \le N$ (since $(v - u)s + y - x \le N \iff v - u \le \lfloor (N + x - y)/s \rfloor$; submultiplicativity follows immediately from $(t_1 + t_2)s + v - u = (t_1 s + w - u) + (t_2 s + v - w) \le N_1 + N_2$, formalized in `TwoErrorCuts.band_class_submultiplicative`). Thus $B_{\mathrm{inf}} = \prod_{c \mid Q} A^{(c, s, d_c)}$ lies in $\mathcal{R}_s(p - a)$. Since $p - a < p = Qs$, folding modulo $X^Q - 1$ ($\sum_{m \in \mathbb{Z}} \widetilde{B}_{i, j + mp}$) has at most one nonzero term per $(i, j)$, yielding $B_{ii} = 1$ and $B_{ij} = 0$ whenever $(j - i) \bmod p > p - a$. At each primitive $c$-th root of unity $\zeta_c$ ($c \mid Q$), every factor $A^{(c', s, d_{c'})}(\zeta_c)$ with $c' \neq c$ has nonzero determinant $\pm \Phi_{c'}(\zeta_c)^{d_{c'}} \neq 0$, so $\operatorname{rank}_{\mathbb{C}}(B(\zeta_c)) = \operatorname{rank}_{\mathbb{C}}(A^{(c, s, d_c)}(\zeta_c)) = s - d_c$. Summing over all $Q$-th roots of unity gives $\operatorname{rank}_{\mathbb{Q}}(B) = \sum_{c \mid Q} \varphi(c)(s - d_c) = p - (p - a) = a$, and Theorem 3 gives (C2).

*Part 2.* Given unimodular companion matrices $K_0, \dots, K_{s - 1} \in \mathrm{GL}_w(\mathbb{Z})$ with $P = K_0 \cdots K_{s - 1}$ satisfying $f(P) = 0$ ($f = \Phi_c$ irreducible of degree $\phi$, $w = \phi d$), the associated band matrix $A(X) \in \mathcal{R}_s(w)$ has row $x$ encoding the recurrence $y_{j + w} = \varepsilon_x y_j + \sum_{m = 1}^{w - 1} (v_x)_{m - 1} y_{j + m}$ for $j \equiv x \pmod s$. For any $\zeta \in \mathbb{C}$, extending $y \in \ker(A(\zeta)) \subseteq \mathbb{C}^s$ quasi-periodically via $y_{j + s} = \zeta y_j$ puts the state vectors $\mathbf{y}_j := (y_j, \dots, y_{j + w - 1})^\top$ in the recurrence $\mathbf{y}_{j + 1} = K_{j \bmod s}^\top \mathbf{y}_j$, so $\mathbf{y}_s = (K_0 \cdots K_{s - 1})^\top \mathbf{y}_0 = P^\top \mathbf{y}_0$. Because each $K_x$ is invertible, $y \mapsto \mathbf{y}_0$ is a linear isomorphism $\ker(A(\zeta)) \cong \ker(P^\top - \zeta I_w)$ for every $\zeta \in \mathbb{C}$. Since $f$ is irreducible and $f(P) = 0$, $P$ is diagonalizable over $\mathbb{C}$ with $\operatorname{nullity}(P - \zeta_c I_w) = d$ at each root $\zeta_c$ of $f$ and $\operatorname{nullity}(P - \zeta I_w) = 0$ elsewhere. Therefore $f(X)^d \mid \det A(X)$ in $\mathbb{Q}[X]$. Meanwhile, every permutation term $\prod_{x = 0}^{s - 1} A_{x, \pi(x)}(X)$ has degree at most $\sum_{x = 0}^{s - 1} \lfloor (w + x - \pi(x))/s \rfloor \le \frac{1}{s}\sum_{x = 0}^{s - 1}(w + x - \pi(x)) = w = \deg(f^d)$. Since $\det A(0) = 1$, we obtain $\det A(X) = f(0)^d f(X)^d$.

*Part 3 (Universal polynomial-matrix duality).* Suppose $A = A^{(c, s, k)}(X) \in \mathcal{R}_s(\phi k)$ ($1 \le k \le s - 1$). Over $\mathbb{Q}[X]$, since $\Phi_c$ is irreducible, $\det A = \pm \Phi_c^k$, and $\operatorname{nullity}(A(\zeta_c)) = k$, the Smith normal form of $A$ over $\mathbb{Q}[X]$ is $\operatorname{diag}(1, \dots, 1, \Phi_c, \dots, \Phi_c)$ ($k$ copies of $\Phi_c$). Hence $B(X) := \Phi_c(0)\Phi_c(X) A(X)^{-1} = \pm \operatorname{adj}(A(X)) / \Phi_c(X)^{k - 1}$ lies in $\mathbb{Q}[X]^{s \times s}$; because $\operatorname{adj}(A(X)) \in \mathbb{Z}[X]^{s \times s}$ and $\Phi_c(X)^{k - 1}$ is monic in $\mathbb{Z}[X]$, Gauss's lemma implies $B(X) \in \mathbb{Z}[X]^{s \times s}$. At $X = 0$, $B(0) = \Phi_c(0)^2 A(0)^{-1} = A(0)^{-1}$ is unit upper triangular. For every entry $(u, v)$, every permutation $\sigma : \{0,\dots,s-1\}\setminus\{v\} \to \{0,\dots,s-1\}\setminus\{u\}$ satisfies $\sum_{x \neq v} \deg A_{x, \sigma(x)} \le \frac{1}{s}\sum_{x \neq v}(\phi k + x - \sigma(x)) = \frac{(s - 1)\phi k + u - v}{s}$, so subtracting $\deg(\Phi_c^{k - 1}) = (k - 1)\phi$ gives
$$
\deg B_{u, v}(X) \le \left\lfloor \frac{(s - 1)\phi k + u - v}{s} \right\rfloor - (k - 1)\phi = \left\lfloor \frac{\phi(s - k) + u - v}{s} \right\rfloor
$$
(exact algebraic identity $(s - 1)\phi k - s(k - 1)\phi = (s - k)\phi$ formalized in `TwoErrorCuts.band_class_duality_degree`). Thus $B \in \mathcal{R}_s(\phi(s - k))$. Finally, $\det B = \pm \Phi_c^{s - k}$, and $A(\zeta_c) B(\zeta_c) = 0$ implies $\operatorname{rank}(B(\zeta_c)) \le \operatorname{nullity}(A(\zeta_c)) = k$, i.e., $\operatorname{nullity}(B(\zeta_c)) \ge s - k$, while simple roots of $\Phi_c$ force $\operatorname{nullity}(B(\zeta_c)) \le s - k$, giving equality.

*Part 4 (Closed-form companion factorizations).*

- *(a) $\varphi(c) = 1$:* Theorem 1 gives $A^{(1, s, d)}(X) \in \mathcal{R}_s(d)$, and substituting $X \mapsto -X$ yields $A^{(2, s, d)}(X) \in \mathcal{R}_s(d)$ with $\det = (1 + X)^d$ and nullity $d$ at $-1$.
- *(b) $d = 1$ (Pascal-triangle Krylov coset-bridging):* First note the general *companion peeling criterion*: a matrix $P = \begin{pmatrix} 0_{r \times (w - r)} & U \\ I_{w - r} & V \end{pmatrix} \in \mathbb{Z}^{w \times w}$ ($1 \le r \le w$) factors as $P = K_0 \cdots K_{r - 1}$ into $r$ unimodular companion matrices if and only if every leading principal minor $\det(U_{0..m-1, 0..m-1}) \in \{\pm 1\}$ ($1 \le m \le r$). Indeed, left-multiplying by $K_0^{-1} = \begin{pmatrix} -\varepsilon_0 v_0 & I_{w - 1} \\ \varepsilon_0 & 0 \end{pmatrix}$ sends column $w - r$ to $e_{w - 1}$ if and only if $\varepsilon_0 = U_{0, 0} \in \{\pm 1\}$ and $v_0 = \varepsilon_0 (P_{1..w-1, w-r})$, while replacing the top $(r - 1) \times (r - 1)$ subblock of the remaining columns by the Schur complement of $U_{0, 0}$; induction on $r$ completes the equivalence.

    Now let $f = \Phi_c$ have degree $\phi$ ($f(0) \in \{\pm 1\}$), and write $s = q \phi + r$ with $q \ge 0$ and $1 \le r \le \phi$. Prepending $q\phi$ copies of the cyclic shift $J_\phi$ ($J_\phi^{q\phi} = I_\phi$) reduces $s$ to $r$. Set $g := \gcd(r, \phi)$ and $L := \phi / g$. Construct $P_0 \in \mathbb{Z}^{\phi \times \phi}$ with columns $0, \dots, \phi - r - 1$ equal to $e_r, \dots, e_{\phi - 1}$, columns $\phi - r + j$ ($0 \le j \le r - 2$) equal to $e_j$ for $0 \le j < r - g$ and $e_j + e_{j + 1}$ for $r - g \le j \le r - 2$, and column $\phi - 1$ initially $0$. Note that the first $r - 1$ columns of the top-right $r \times r$ block $U$ are lower bidiagonal with $1$'s on the diagonal, so $\det(U_{0..m-1, 0..m-1}) = 1$ for $1 \le m \le r - 1$. Let $\tau(i) := (i + r) \bmod \phi$; its orbits are the $g$ residue classes $C_t = \{i : i \equiv t \pmod g\}$ of length $L$, with $\phi - 1 \in C_{g - 1}$ and $\tau^{L - 1}(r - g + t) = \phi - g + t$ for $0 \le t \le g - 1$. Starting at $v_0 := e_{r - g} \in C_0$, an immediate induction using Pascal's identity gives for all $0 \le t \le g - 1$ and $0 \le j \le L - 1$:
    $$
    v_{t L + j} := P_0^{t L + j} e_{r - g} = \sum_{m = 0}^{t} \binom{t}{m} e_{\tau^j(r - g + m)}.
    $$
    In particular, $e_{\phi - 1}$ does not appear in $v_k$ for $0 \le k \le \phi - 2$, appears with coefficient $\binom{g - 1}{g - 1} = 1$ in $v_{\phi - 1}$, and the Krylov matrix $[v_0, \dots, v_{\phi - 1}]$ is permutation-similar to $B_{\mathrm{Pascal}}^{(g)} \otimes I_L$ (unit upper triangular), hence unimodular. Defining the last column of $P$ by $P e_{\phi - 1} := -\sum_{k = 0}^{\phi - 1} f_k v_k - P_0(v_{\phi - 1} - e_{\phi - 1}) \in \mathbb{Z}^\phi$ makes $P$ conjugate in $\mathrm{GL}_\phi(\mathbb{Z})$ to the companion matrix of $f$, so $f(P) = 0$ and $\det(U) = \pm \det(P) = \pm f(0) \in \{\pm 1\}$. By companion peeling, $P = K_0 \cdots K_{r - 1}$, yielding $A^{(c, s, 1)}(X)$; Part 3 yields $A^{(c, s, s - 1)}(X)$.
- *(c) Stride-$g$ interleaving ($g = \gcd(s, d) > 1$):* Write $s = g s'$, $d = g d'$. Given $s'$-periodic band rows $[1, a'_{x', 1}, \dots, a'_{x', w'}]$ for $A^{(c, s', d')}(X)$, define $s$-periodic band rows of width $g w' = \varphi(c) d$ on index $x = g x' + r$ ($0 \le r < g$) by placing $a'_{x', k}$ at offset $g k$ (and $0$ at offsets not divisible by $g$). Grouping coordinates by residue $r \bmod g$ preserves wrap-around shifts $t$ identically, giving $A(X) \cong I_g \otimes A^{(c, s', d')}(X) \in \mathcal{R}_s(\varphi(c) d)$ with $\det A = (\det A')^g$ and $\operatorname{nullity}(A(\zeta_c)) = g d' = d$.
- *(d) All $s \ge w := \phi d$:*

    - *Subcase $s = w$:* Take $P_1 \in \mathrm{GL}_\phi(\mathbb{Z})$ from Part 4(b) at $r = \phi$ ($f(P_1) = 0$ and all $\phi$ leading principal minors $\pm 1$). Then $P := I_d \otimes P_1$ satisfies $f(P) = 0$ and every leading principal minor is $(\det P_1)^q \det((P_1)_{0..j-1,0..j-1}) \in \{\pm 1\}$, so companion peeling at $r = w$ yields $w$ companions.
    - *Lemma ($I_w$ companion factorization for all $w \ge 2, s \ge w$):* Write $s = q w + r$ ($q \ge 1, 0 \le r < w$). If $r = 0$, $J_w^s = I_w$. For $1 \le r < w$, write each companion as $K_t = J_w E_t$ where $E_t$ differs from $I_w$ only in column $w - 1$ (diagonal $\pm 1$). Commuting $J_w$ left yields $K_0 \cdots K_{w + r - 1} = J_w^{w + r} F_0 \cdots F_{w + r - 1}$, where $F_0, \dots, F_{r - 1}$ shear columns $w - r, \dots, w - 1$ and $F_r, \dots, F_{w + r - 1}$ shear columns $0, \dots, w - 1$ in order. A matrix $M$ factors as $F_r \cdots F_{w + r - 1}$ if and only if every leading principal minor of $M$ is $\pm 1$ (since columns $0..j$ of $F_r \cdots F_{r+j}$ equal columns $0..j$ of $M$, giving $F_{r+j} = (M^{(j-1)})^{-1} M^{(j)}$). Taking $F_0 \cdots F_{r - 1} = \begin{pmatrix} I_{w - r} & -R_0 \\ 0 & I_r \end{pmatrix}$ reduces $K_0 \cdots K_{w + r - 1} = I_w$ to $M := \begin{pmatrix} I_{w - r} & R_0 \\ 0 & I_r \end{pmatrix} J_w^{-r} = \begin{pmatrix} R_0 & I_{w - r} \\ I_r & 0 \end{pmatrix}$ having all leading principal minors $\pm 1$. Choose $U_{w, r} = [I_r \mid A]$ from Theorem 1 and set $R_0 := A^\top \in \{-1, 0, 1\}^{(w - r) \times r}$. For every $1 \le m \le w$, cofactor expansion of $M_{0..m-1, 0..m-1}$ along its unit rows from $I_r$ and unit columns from $I_{w - r}$ reduces $\det(M_{0..m-1, 0..m-1})$ up to sign to the determinant of the cyclic $r$-window of $U_{w, r}$ starting at column $m$ (checked in the three ranges $m \le \min(r, w-r)$, $\min < m \le \max$, and $m > \max$), which is $\pm 1$ by Theorem 1. Prepending $(q - 1)w$ copies of $J_w$ gives $s$ companions multiplying to $I_w$.
    - *Subcase $s \ge w + d$:* The companion matrix $K$ of $f(X^d)$ is unimodular and satisfies $K^d = C_f \otimes I_d$ (with $f(K^d) = 0$). Multiplying $K^d$ by the $s - d \ge w$ companions for $I_w$ from the lemma yields $s$ companions with product $C_f \otimes I_d$.
    - *Subcase $w < s < w + d$ ($s = w + k$, $1 \le k < d$, 3-line $L_1$-elimination):* Since $P_1 \in \mathrm{GL}_\phi(\mathbb{Z})$ has all leading principal minors $\pm 1$, it admits an exact pivot-free integer LU factorization $P_1 = L_1 U_1$ ($L_1$ unit lower triangular, $U_1$ upper triangular with diagonal $\pm 1$). Set $P := P_1 \otimes I_d = (L_1 \otimes I_d)(U_1 \otimes I_d)$ ($f(P) = 0$). Because $L_1$ is unit lower triangular and $1 \le k < d$, partitioning $L_1 \otimes I_d$ into $(k, w - k)$ gives $L_1 \otimes I_d = \begin{pmatrix} I_k & 0 \\ A_1 & A_2 \end{pmatrix}$ with $A_2$ unit lower triangular. Let $R_0$ be the $(w - k) \times k$ matrix from the $I_w$ lemma for $(w, k)$, and set $R := A_2 R_0 - A_1$. Then
      $$
      \begin{aligned}
      M &:= \begin{pmatrix} I_{w - k} & R \\ 0 & I_k \end{pmatrix} J_w^{-k} P
        = \begin{pmatrix} I_{w - k} & A_2 R_0 - A_1 \\ 0 & I_k \end{pmatrix} \begin{pmatrix} A_1 & A_2 \\ I_k & 0 \end{pmatrix} (U_1 \otimes I_d) \\
        &= \begin{pmatrix} A_2 & 0 \\ 0 & I_k \end{pmatrix} \begin{pmatrix} R_0 & I_{w - k} \\ I_k & 0 \end{pmatrix} (U_1 \otimes I_d).
      \end{aligned}
      $$
      Left-multiplication by the unit lower-triangular matrix $\operatorname{diag}(A_2, I_k)$ preserves every leading principal minor identically, and right-multiplication by the upper-triangular matrix $U_1 \otimes I_d$ (diagonal $\pm 1$) preserves every leading principal minor up to sign. Hence all $w$ leading principal minors of $M$ lie in $\{\pm 1\}$, yielding $s = w + k$ unimodular companions multiplying to $P$.\ $\square$

## 3.5 Proof of Theorem 5 (Infinite Closed-Form Composite Denominator Families)

1. *$p = 2^e r$:* Proved in Theorem 2 ($M_B \le 1$).
2. *$p = 2^\alpha 3^\beta$ (and unsplit mixed-radix $p = s_1 \cdots s_k$ with $s := \max_\ell s_\ell \in \{4, 6\}$):* For $p = 2^\alpha 3^\beta$ with prime-digit factorization (all digits in $\{2, 3\}$), if $k = 1$ ($p \in \{2, 3\}$) then $Q = 1$ and $\operatorname{rank}(B^\top) = \operatorname{rank}(B)$ trivially; for $k \ge 2$, put $s = \max_\ell s_\ell \in \{2, 3\}$ and $Q = p / s$. More generally, for any mixed-radix factorization $p = s_1 \cdots s_k$ ($k \ge 2$) with $s := \max_\ell s_\ell \in \{2, 3, 4, 6\}$, put $Q = p / s$. By greedy induction on prime factors of $Q$ (since $s \ge q$ for every prime $q \mid Q$), every $w = p - a \in \{1, \dots, p - 1\}$ admits a decomposition $\sum_{c \mid Q} \varphi(c) d_c = p - a$ with $0 \le d_c \le s$. For $s \in \{2, 3, 4, 6\}$, every integer $d \in \{0, \dots, s\}$ either lies in $\{0, 1, s - 1, s\}$ or has $g = \gcd(s, d) > 1$ with $d/g \in \{1, s/g - 1\}$ (specifically: $(s, d) \in \{(4, 2), (6, 2), (6, 3), (6, 4)\}$ reduce to $(2, 1), (3, 1), (2, 1), (3, 2)$). Hence Theorem 4(b)--(c) supply $A^{(c, s, d_c)}(X)$ for every $c \mid Q$ regardless of how large $\varphi(c)$ is, and Theorem 3 yields (C2) for all $2^k$ partial transposes of $(s_1, \dots, s_k)$ (which is the full prime-digit factorization when $p = 2^\alpha 3^\beta$, and keeps composite $s \in \{4, 6\}$ unsplit otherwise).
3. *$p = 2^e \cdot 3 \cdot r$ ($e \ge 0$, $r \ge 2$):* Set $s = r$ and $Q = 2^e \cdot 3$. For $e = 0$ ($Q = 3$) and $e = 1$ ($Q = 6$), every divisor $c \mid Q$ has $\varphi(c) \le 2$; for any $0 \le d \le s$, $d' := \min(d, s - d) \le s/2$ satisfies $s \ge \varphi(c) d'$, so Theorem 4(a),(d) and duality (Theorem 4.3) provide $A^{(c, s, d)}(X)$ for every $c \mid Q$ and every $d \in \{0, \dots, s\}$. For $e \ge 2$, factor $1 - X^{2^e \cdot 3} = (1 - X^6) \prod_{j = 1}^{e - 1} (1 + X^{3 \cdot 2^j})$. Write $p - a = 6 m s + t$ with $0 \le m < 2^{e - 1}$ and $0 \le t < 6s$. Taking the binary expansion of $m$ gives a $\{0, 1\}$-polynomial $h_m(X) \mid \prod_{j = 1}^{e - 1} (1 + X^{3 \cdot 2^j})$ of degree $6 m$ (corresponding to setting $d_c \in \{0, s\}$ for every $c \mid Q$ with $c \nmid 6$). Multiplying $h_m(X) I_s \in \mathcal{R}_s(6ms)$ by the $Q = 6$ construction $B_6(X) \in \mathcal{R}_s(t)$ gives $B(X) = h_m(X) B_6(X) \pmod{X^Q - 1} \in \mathcal{R}_s(p - a)$ of exact rank $a$.\ $\square$

## 3.6 Proof of Theorem 6 (All-$h$ Telescoping CP-Rank-$1$ Family)

Let $x := 2^{-t}$, $A := 2^{ht} = x^{-h}$, and $\alpha := 2^t(A - 1) = 2^{(h + 1)t} - 2^t \in \mathbb{Z}$. By construction, $2^{ht} Z_{h, t} = (1, \alpha)^{\otimes (h - 1)} \otimes (A + 1, (-1)^{h - 1} 2^t) \in \mathbb{Z}^{2^{\otimes h}}$ has CP rank $1$. Index entries by $(i_1, \dots, i_{h - 1}, i_h) \in \{0, 1\}^h$ with $k := i_1 + \dots + i_{h - 1} \in \{0, \dots, h - 1\}$. In scaled units (multiplying $Y_2 - Z_{h, t}$ by $2^{ht}$), $G \in 2^{2t}\mathbb{Z}$ is equivalent to divisibility by $2^{(h + 2)t}$.

- *Case $i_h = 0, k = 0$ (diagonal $(0, \dots, 0)$):* Scaled entry is $A + 1 = A + 1$, giving $G = 0$ and error $E_{0\dots 0} = -2^{-ht} = -x^h$.
- *Case $i_h = 0, k = 1$:* $\alpha(A + 1) = 2^t(A - 1)(A + 1) = 2^t(A^2 - 1) = -2^t + 2^{(2h + 1)t}$. Since $h \ge 2$, $2h + 1 \ge h + 3 > h + 2$, so the integer part lies in $2^{(h + 2)t}\mathbb{Z}$ and the unscaled error is $x^{h - 1}$.
- *Case $i_h = 0, 2 \le k \le h - 1$:* $\alpha^k (A + 1) = 2^{kt}(A - 1)^k (A + 1) = (-1)^k 2^{kt} + 2^{kt}\bigl((A - 1)^k A + ((A - 1)^k - (-1)^k)\bigr)$. Since $A \mid ((A - 1)^k - (-1)^k)$ and $k \ge 2$, the second term is divisible by $2^{kt} A = 2^{(k + h)t}$, which is divisible by $2^{(h + 2)t}$. Thus the unscaled error is $-(-1)^k x^{h - k}$.
- *Case $i_h = 1, 0 \le k \le h - 2$:* $\alpha^k (-1)^{h - 1} 2^t = (-1)^{h - 1} 2^{(k + 1)t} (A - 1)^k = (-1)^{h - 1 + k} 2^{(k + 1)t} + (-1)^{h - 1} 2^{(k + 1)t}((A - 1)^k - (-1)^k)$. For $k = 0$ the second term vanishes; for $k \ge 1$ it is divisible by $2^{(k + 1)t} A = 2^{(h + k + 1)t}$, which is divisible by $2^{(h + 2)t}$. The unscaled error is $-(-1)^{h - 1 + k} x^{h - 1 - k}$.
- *Case $i_h = 1, k = h - 1$ (diagonal $(1, \dots, 1)$):* $\alpha^{h - 1} (-1)^{h - 1} 2^t = A (-1)^{h - 1} (A - 1)^{h - 1} = A + A (-1)^{h - 1}((A - 1)^{h - 1} - (-1)^{h - 1})$. Since $A \mid ((A - 1)^{h - 1} - (-1)^{h - 1})$ and $h \ge 2$, the second term is divisible by $A^2 = 2^{2ht}$, which is divisible by $2^{(h + 2)t}$. Thus $E_{1\dots 1} = 0$.

(All four divisibility cases are formally proved in Lean 4 in `TwoErrorCuts.telescoping_cp1_ih0_k1`, `ih0_kge2`, `ih1_off`, and `ih1_diag`.) Summing squared errors over all tuples gives
$$
\|E\|_F^2 = \sum_{k = 0}^{h - 1} \binom{h - 1}{k} x^{2(h - k)} + \sum_{k = 0}^{h - 2} \binom{h - 1}{k} x^{2(h - 1 - k)} = x^2(1 + x^2)^{h - 1} + (1 + x^2)^{h - 1} - 1 = (1 + x^2)^h - 1,
$$
proving (9), with maximum entrywise error $x = 2^{-t}$ attained at $i_h = 0, k = h - 1$ and $i_h = 1, k = h - 2$. Taking direct sums $Z_{h, t}^{\oplus \lfloor n/2 \rfloor}$ (plus $e_{n - 1}^{\otimes h}$ for odd $n$) yields exact CP rank $\lceil n/2 \rceil$ (since the mode-$1$ flattening is block-diagonal of $\lceil n/2 \rceil$ nonzero rank-$1$ blocks) and matches the one-cut lower bound $\lceil n \rho \rceil$ [P26a, Theorem 1] whenever $\lceil 2n/(h + 2) \rceil = \lceil n/2 \rceil$.\ $\square$

## 3.7 Proof of Theorem 7 (6-Line CP-Rank-$1$ Error Lower Bound and Rigidity Wall)

*Reduction from $h \ge 3$ to $h = 3$.* Given any CP-rank-$1$ tensor $Z = \bigotimes_{m = 1}^h u^{(m)} \in 2^{-b}\mathbb{Z}^{2^{\otimes h}}$, restrict to the $2 \times 2 \times 2$ subtensor $\widetilde{Z}_{i, j, k} := Z_{i, j, k, \dots, k} = u^{(1)}_i u^{(2)}_j \bigl(\prod_{m = 3}^h u^{(m)}_k\bigr)$. Every entry of $\widetilde{Z}$ is an entry of $Z$ with the same target in $Y_2$, the same $b, q$, and $\|\widetilde{E}\|_\infty \le \delta < 1/2$.

*6-line proof for $h = 3$.* Set $M := 2^b \widetilde{Z} \in \mathbb{Z}^{2 \times 2 \times 2}$, $B := 2^b$, $N := 2^{b + q}$, and $D := \lfloor 2^b \delta \rfloor$ (so $2D < B$ because $\delta < 1/2$, and in fact since $2^b \widetilde{E} \in \mathbb{Z}^{2 \times 2 \times 2}$, $D = 2^b \delta$ is an integer). Write $e_I := -2^b \widetilde{E}_I \in \mathbb{Z}$, so $|e_I| \le D$, $M_{000} \equiv B + e_{000} \pmod N$, $M_{111} \equiv B + e_{111} \pmod N$, and $M_I \equiv e_I \pmod N$ for all six off-diagonal triples $I \notin \{(0, 0, 0), (1, 1, 1)\}$. Suppose for contradiction that $D(B + 2D) < N$ (i.e., $\delta(1 + 2\delta) < 2^{q - b}$).

1. Because $M$ has rank $1$, its six $2 \times 2$ slice minors vanish: $M_{000} M_{110} = M_{100} M_{010}$ (and the five symmetric equations). Reducing modulo $N$ gives $(B + e_{000}) e_{110} - e_{100} e_{010} \equiv 0 \pmod N$.
2. By the triangle inequality, $|(B + e_{000}) e_{110} - e_{100} e_{010}| \le B D + D^2 + D^2 = D(B + 2D) < N$, forcing the exact integer equality $(B + e_{000}) e_{110} = e_{100} e_{010}$, and symmetrically all six equations $(B + e_{000}) e_{101} = e_{100} e_{001}$, $(B + e_{000}) e_{011} = e_{010} e_{001}$, $(B + e_{111}) e_{001} = e_{101} e_{011}$, $(B + e_{111}) e_{010} = e_{110} e_{011}$, $(B + e_{111}) e_{100} = e_{110} e_{101}$.
3. Let $M_{\max} := \max_{I \text{ off-diag}} |e_I| \le D$. If $M_{\max} > 0$, choosing the equation whose left-hand side contains the attaining off-diagonal entry yields $|B + e_{\mathrm{diag}}| M_{\max} \ge (B - D) M_{\max} > D M_{\max} \ge |e_{I_1}| |e_{I_2}|$ (since $2D < B$), contradicting equality.
4. Hence $M_{\max} = 0$: all six off-diagonal errors vanish, so $N \mid M_{100}$ and $N \mid M_{011}$.
5. By the diagonal rank-$1$ identity $M_{000} M_{111} = M_{100} M_{011}$, we get $2^{2b + 2q} = N^2 \mid M_{000} M_{111}$, so $2^{2b + 1} \mid M_{000} M_{111}$ (as $q \ge 1$).
6. On the other hand, since $M_{000} \equiv 2^b + e_{000} \pmod{2^{b + q}}$ with $q \ge 1$ and $2|e_{000}| < 2^b$, we have $2^{b + 1} \nmid M_{000}$ (else $2^b \mid e_{000} \Rightarrow e_{000} = 0 \Rightarrow 2^{b + 1} \mid 2^b$, impossible), and similarly $2^{b + 1} \nmid M_{111}$. Thus $v_2(M_{000} M_{111}) \le 2b$, contradicting $2^{2b + 1} \mid M_{000} M_{111}$.

Therefore $D(B + 2D) \ge N$, proving (10). If $q \ge b$ and $2D < B$, then $D(B + 2D) < (B/2)(2B) = B^2 = 2^{2b} \le 2^{b + q}$, impossible; hence $R_{\mathrm{CP}} \ge 2$ (and $Y_2$ itself attains $2$). (The complete 6-line proof and $\rho \ge 1/2$ wall are formally verified in Lean 4 in `TwoErrorCuts.cp1_error_lower_bound`, `cp1_rigidity_wall_rho_half`, and `rank1_projection_minors`.) The two explicit witnesses in Part 3 are verified in exact rational arithmetic in `verify/verify.py`.\ $\square$

## 3.8 Proof of Theorem 8 (All-$h$ Cyclic Family, Real-vs-Rational Separation, and Multi-Cut Bound)

*Part 1.* The relation $\sum_{i = 0}^{n - 2} x^i v_i + x^{n - 1} v_{n - 1} = 0$ and linear independence of $v_0, \dots, v_{n - 2}$ give $\dim \operatorname{span}(v_0, \dots, v_{n - 1}) = n - 1$. For any $k \ge 2$ and $n \ge 3$, the $n$ edge pairs $\{i, (i + 1) \bmod n\}$ are distinct, so the mixed coordinate $(i, (i + 1) \bmod n, \dots, (i + 1) \bmod n)$ is nonzero only in $v_i^{\otimes k}$, proving linear independence of $\{v_i^{\otimes k}\}_{i = 0}^{n - 1}$. Consequently every $1$-vs-$(h - 1)$ flattening has rank $n - 1$, and every $k$-vs-$(h - k)$ flattening ($2 \le k \le h - 2$) has rank $n$. The non-constant tuples in $\{i, (i + 1) \bmod n\}^h$ are pairwise disjoint across $i = 0, \dots, n - 1$ for $n \ge 3$; $v_{n - 1}^{\otimes h}$ puts $1$ at $(n - 1, \dots, n - 1)$ and multiples of $2^{(n - 1)t} = 2^q$ elsewhere (including at $(0, \dots, 0)$, where $v_0^{\otimes h}$ supplies $1$); each $v_i^{\otimes h}$ ($0 \le i \le n - 2$) supplies $1$ at $(i, \dots, i)$ and error terms $(-x)^m$ ($1 \le m \le h$, with $(-x)^h$ landing on diagonal $(i + 1, \dots, i + 1)$ next to the $1$ from $v_{i + 1}^{\otimes h}$) whose squares sum to $(1 + x^2)^h - 1$, giving (11).

*Part 2.* At $n = 3, h = 3$, $v_2 = -x^{-2} v_0 - x^{-1} v_1$, so in the basis $(v_0, v_1)$, $Z_{3, 3, t}^{\mathrm{cyc}}$ is the symmetric binary cubic $f(X, Y) = X^3 + Y^3 - (x^{-2} X + x^{-1} Y)^3 = a X^3 + 3 b X^2 Y + 3 c X Y^2 + d Y^3$ with $a = 1 - x^{-6}$, $b = -x^{-5}$, $c = -x^{-4}$, $d = 1 - x^{-3}$. Its Hessian discriminant (equivalently Cayley hyperdeterminant) is
$$
\Delta_H = (ad - bc)^2 - 4(ac - b^2)(bd - c^2) = (1 - x^{-3} - x^{-6})^2 - 4 x^{-9}.
$$
Put $M := x^{-3} = 2^{3t} \ge 8$. Then $\Delta_H = M^4 - 2 M^3 - M^2 - 2 M + 1 = (M^2 - 3M + 1)(M^2 + M + 1) > 0$. Because $\Delta_H > 0$, the binary quadratic Hessian splits into two distinct real linear forms, so $f$ is a sum of two real cubes; combined with flattening rank $2$, $R_{\mathbb{R}}(Z_{3, 3, t}^{\mathrm{cyc}}) = 2$. Conversely, if $Z_{3, 3, t}^{\mathrm{cyc}}$ had CP rank $2$ over $\mathbb{Q}$, then (since all three flattenings have rank $2$) it would be $(\mathrm{GL}_2(\mathbb{Q}))^{\times 3}$-equivalent to $e_0^{\otimes 3} + e_1^{\otimes 3}$, whose Cayley hyperdeterminant is $1$. Because the Cayley hyperdeterminant transforms by $(\det A \det B \det C)^2$, $\Delta_H$ would have to be a square in $\mathbb{Q}$ (hence in $\mathbb{Z}$). However, for every $M \ge 8$,
$$
(M^2 - M - 2)^2 < M^4 - 2 M^3 - M^2 - 2 M + 1 < (M^2 - M - 1)^2,
$$
since the upper gap is $4M > 0$ and the lower gap is $2M(M - 3) - 3 \ge 77 > 0$. Thus $\Delta_H$ is never a square, forcing $R_{\mathbb{Q}}(Z_{3, 3, t}^{\mathrm{cyc}}) \ge 3$ (and the defining sum of three cubes attains $3$). (Formalized in `TwoErrorCuts.hessian_discriminant_sandwich` and `hessian_discriminant_not_square`.)

*Part 3.* At $n_0 = h + 1$, Part 1 gives $b = q = ht$ ($\rho = 1/2$) and all $h$ single-mode flattening ranks equal to $h$. Writing $n = m(h + 1) + r$ ($0 \le r \le h$), the direct sum $(Z_{h + 1, h, t}^{\mathrm{cyc}})^{\oplus m} \oplus Y_r$ has zero error on the $Y_r$ block, squared relative error $\frac{mh}{n}((1 + 4^{-t})^h - 1)$, and single-mode flattening ranks $mh + r = n - \lfloor n/(h + 1) \rfloor = \lceil hn/(h + 1) \rceil$.\ $\square$

## 3.9 Proof of Theorem 9 (Two-Mode Slice-Rank Lower Bound)

Suppose without loss of generality that $Z$ decomposes using $r_1$ mode-$1$ slices and $r_2$ mode-$2$ slices:
$$
Z_{i_1, i_2, \dots, i_h} = \sum_{\alpha = 1}^{r_1} u_\alpha(i_1)\, A_\alpha(i_2, i_3, \dots, i_h) + \sum_{\beta = 1}^{r_2} v_\beta(i_2)\, B_\beta(i_1, i_3, \dots, i_h),
$$
with $r_1 + r_2 = \mathrm{sr}_2(Z)$. Contract modes $3, \dots, h$ against the all-ones vector $\mathbf{1} \in \mathbb{Z}^n$, setting $M_{i, j} := \sum_{i_3, \dots, i_h = 0}^{n - 1} Z_{i, j, i_3, \dots, i_h}$, $G_M := \sum_{i_3, \dots, i_h} G_{:, :, i_3, \dots, i_h}$, and $E_M := \sum_{i_3, \dots, i_h} E_{:, :, i_3, \dots, i_h}$. Then:

1. $\sum_{i_3, \dots, i_h} (Y_n)_{i, j, i_3, \dots, i_h} = (I_n)_{i, j}$, so $I_n = M + G_M + E_M$ with $2^b M \in \mathbb{Z}^{n \times n}$ and $G_M \in 2^q \mathbb{Z}^{n \times n}$.
2. Contracting each slice term produces a rank-$1$ matrix, so $\operatorname{rank}_{\mathbb{Q}}(M) \le r_1 + r_2 = \mathrm{sr}_2(Z)$.
3. By Cauchy--Schwarz on each $(i, j)$ entry, $|(E_M)_{i, j}|^2 \le n^{h - 2} \sum_{i_3, \dots, i_h} |E_{i, j, i_3, \dots, i_h}|^2$; summing over $i, j$ gives $\|E_M\|_F^2 \le n^{h - 2} \|E\|_F^2 \le (n^{(h - 2)/2} \epsilon)^2 n = \epsilon_{\mathrm{eff}}^2 \|I_n\|_F^2$.

Applying the sharp-window matrix determinant lower bound [P26a, Theorem 1 and Section 3.2] to $I_n = M + G_M + E_M$ gives $\mathrm{sr}_2(Z) \ge \operatorname{rank}_{\mathbb{Q}}(M) \ge \lceil \rho n \rceil$ whenever $\epsilon_{\mathrm{eff}} < \min\{n^{-1/2}, 2^{d/n} - 1\}$, which is (13). For general $\epsilon_{\mathrm{eff}} < 1$, applying [OAI, Theorem 2.1, p. 6] to $M$ gives (14).\ $\square$

# 4. Verification

All computations use pure Python 3.9+ standard library (`int`, `fractions.Fraction`) with zero floating-point operations and refuse `-O`. The Lean 4 formalization compiles standalone with zero external dependencies.

**Hardware and toolchain:** Apple M5 Max (single thread), Python 3.9.6, Lean 4.36.0 (leanprover/lean4:v4.36.0).

**Commands:**
```bash
cd verify
python3 -B -I verify.py
python3 -B -I stress.py
cd ../lean
lean TwoErrorCuts.lean
```

**Recorded output (`logs/verify.log`, 6.64s):**
```text
Theorem 1 (TU Euclidean): 300 M0 matrices in {-1,0,1} checked; 105 polynomial determinants verified
Theorem 2 (p=2^e*s sharp window): 184 {-1,0,1} witnesses, 1708 partial transposes, 17 dyadic lifts verified
Theorem 3 (Mixed-radix PT invariance): 48 exact permutation/dyadic similarity identities verified
Theorems 4-5 (Cyclotomic & companion factorization): 360 d=1 Krylov, 77 I_w, 60 L1-elim, 346 closed-form composite witnesses (3368 PTs, 10 dyadic lifts)
Computational result 1 (Range-II p=25,35,45,50): 88 witnesses (528 PTs, 3 dyadic lifts) verified
Theorems 6-8 (Beyond-flattening CP/cyclic/multi-cut): 20 telescoping CP-1, 2 rho>2/5 CP-1 witnesses, 20 all-h cyclic, 20 Hessian sandwiches, 22 multi-cut checks (+1 contraction check)
ALL EXACT ZERO-FLOAT VERIFICATIONS SUCCEEDED (6.64s)
```

**Recorded stress output (`logs/stress.log`, 0.34s):**
```text
Independent recomputation: 15485 exhaustive TU minors, 220 cross-checked PTs (mod-p & Fraction RREF), 12 direct Fraction telescoping checks, 10 exhaustive rho>2/5 b+q<=17 scans
Boundary & excluded cases: 9 sharpness/exclusion assertions verified
Live mutations rejected: 22/22; python -O refused on verify.py and stress.py
ALL STRESS CHECKS SUCCEEDED (0.34s)
```

**Lean 4 audit (`logs/axioms.log`, ~6 s):** Source grep confirms `0` occurrences of `sorry`, `admit`, `native_decide`, or custom `axiom` in `lean/TwoErrorCuts.lean`. All 21 declarations depend only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- *Substantive core theorems mapped in `claims.json` (Theorems 3, 6, 7, 8):* `revDigs_involutive`, `block_circulant_pt_eq_rev`, `pt_diff_eq_signedSum_diff`, `signedSum_mod_injective` (index-level mixed-radix PT invariance); `telescoping_cp1_ih0_k1`, `telescoping_cp1_ih0_kge2`, `telescoping_cp1_ih1_off`, `telescoping_cp1_ih1_diag` (all-$h$ telescoping divisibility); `cp1_error_lower_bound`, `cp1_rigidity_wall_rho_half`, `rank1_projection_minors` (6-line integer CP-rank-$1$ error lower bound and $\rho \ge 1/2$ wall); `hessian_discriminant_sandwich`, `hessian_discriminant_not_square` (all-$t$ Hessian positivity and non-square proof).
- *Auxiliary scalar and termination helpers (supporting paper proofs of Theorems 1, 2, 4; not counted as Lean evidence in `claims.json`):* `tu_step_pad`, `tu_step_dual`, `tu_poly_det_identity`, `simultaneous_window_nonempty`, `wrap_index_unique`, `kronecker_flag_entries_pm1`, `band_class_submultiplicative`, `band_class_duality_degree`.

**What the code checks and does not check:** `verify.py` constructs and checks finite witness instances (including all 29 closed-form composites $4 \le p \le 48$ plus $p = 60 = 2^2 \cdot 3 \cdot 5$, and Computational result 1's four stored Range-II arrays) using exact integer/rational arithmetic; `stress.py` cross-checks ranks via independent mod-$p$ and `Fraction` RREF algorithms, checks all 15485 square minors of $U_{s, r}$ ($2 \le s \le 8$), tests 9 boundary/excluded cases (including composite-$s$ splitting failures at $p = 18 = 2 \cdot 9$ and $p = 30 = 5 \cdot 6$), and verifies 22/22 live mutations and `-O` refusal. The Python scripts do not check infinite-family proofs or lower bounds on paper (in particular, Theorem 9 is proved on paper / cited from [OAI, Theorem 2.1], with `verify.py` checking only one illustrative contraction inequality on $Z_{3, 2}$). `lean/TwoErrorCuts.lean` formally proves the 13 core lemmas for Theorems 3, 6, 7, 8 and 8 auxiliary helpers listed above, while Theorems 1, 2, 4, 5, 9 and the matrix-rank / complex-field / Frobenius-sum steps are proved on paper.

# 5. Scope and limits

- **Open Range-II band (Theorem 5):** The multiplicative cyclotomic companion-factorization method leaves open the general closed-form construction of $A^{(c, s, d)}(X)$ in the narrow Range-II band $2 \le d < s/2$, $\gcd(s, d) = 1$, $d < s < \varphi(c) d$ (when no choice of $(d_c)_{c \mid Q}$ avoids it). Computational result 1 closes $p \in \{25, 35, 45, 50\}$ explicitly, leaving $p = 49 = 7^2$ as the smallest unverified composite denominator.
- **Unsplit composite trailing digits (Theorems 2 and 5):** When $s$ is composite in $p = 2^e s$ (Theorem 2), $p = s_1 \cdots s_k$ with $\max_\ell s_\ell \in \{4, 6\}$ (Theorem 5.2), or $p = 2^e \cdot 3 \cdot s$ (Theorem 5.3), the block-circulant construction preserves all partial transposes that keep $s$ unsplit; splitting $s$ across separate common labels requires factoring $s$ into $Q$ (demonstrated explicitly at $p = 18 = 2 \cdot 9, a = 5$ and $p = 30 = 5 \cdot 6, a = 7$ in `verify/stress.py`).
- **Full $3$-mode slice rank vs. two-mode slice rank (Theorem 9):** Theorem 9 bounds two-mode slice rank $\mathrm{sr}_2(Z)$ (allowing slices in at most two modes). Extending the sharp lower bound $\lceil \rho n \rceil$ to unrestricted $3$-mode slice rank $\mathrm{sr}(Z) = r_1 + r_2 + r_3$ remains open.
- **Unrefereed citation dependence:** The general-$\epsilon$ bound (14) in Theorem 9(2) (and the limiting law of [P26a, Theorem 2] referenced in Section 1) rests on [OAI, Theorem 2.1, p. 6], which is an unrefereed preprint and is not reproved here. All sharp-window results (Theorems 1--8 and Theorem 9(1)) are self-contained (using only the self-contained determinant lower bound of [P26a, Theorem 1 and Section 3.2]).
- **Unread sources:** Zhou, Lemma 2.26 (cited as in [OAI]), and the full journal text of [ADHM23] (Theorem 3.1 cited as in [P26a]) were not read directly.
- **Formalization boundary and review status:** Only the 21 declarations in `lean/TwoErrorCuts.lean` are mechanically checked by the Lean kernel (and for Theorems 3, 6, 7, 8 they cover the exact index/integer/divisibility cores noted in Section 4 and `claims.json`, not matrix rank over $\mathbb{F}$ or $\mathbb{C}$-factorization); the remaining paper proofs have not undergone human peer review.

# 6. AI disclosure

Text and code were produced with substantial help from AI systems; the author directed the work.

# References

- [ADHM23] L. M. Anguas, F. M. Dopico, R. M. Hollister, and D. S. Mackey, *Quasi-triangularization of matrix polynomials over arbitrary fields*, Linear Algebra and its Applications 665 (2023), 61--106, doi:10.1016/j.laa.2023.01.023.
- [F0-ground0] Foundation-0, *Robust cut rank modular-wrap verification* (`theorems/robust-cut-rank-modular-wrap/README.md`), GitHub Pull Request #42, December 12, 2026, `https://github.com/Foundation-0/ground0/pull/42`.
- [F0-math0] Foundation-0, *Dyadic two-error tensor cut engine* (`dec12_engines/tensor/README.md`), GitHub Pull Request #91, December 12, 2026, `https://github.com/Foundation-0/math0/pull/91`.
- [OAI] OpenAI, *Arithmetic tensor geometry*, December 11, 2026 edition, GitHub repository `https://github.com/openai/math` (commit `0a7d702`, Theorem 2.1, p. 6; unrefereed preprint).
- [P26a] A. R. Pullagurla, *The minimum flattening rank under a small error and a 2-adically divisible error: exact values in an error window, the limiting law, and simultaneous attainment across cuts*, Zenodo preprint, December 13, 2026, doi:10.5281/zenodo.25135691.
- [WP26] P. Wu and Q. Peng, *Two-Error Stability for Abelian Code Tensors, Multipartite SLOCC Strong Converses and Rate Separations, and a Sharp Walsh-Hadamard Rank Phase Transition*, Zenodo preprint, December 13, 2026, doi:10.5281/zenodo.25145386.
