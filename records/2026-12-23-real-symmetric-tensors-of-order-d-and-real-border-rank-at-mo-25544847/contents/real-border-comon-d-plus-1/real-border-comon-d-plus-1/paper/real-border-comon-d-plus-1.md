---
title: "Real symmetric tensors of order $d$ and real border rank at most $d+1$ have equal ordinary and symmetric border rank"
author: "Aditya Reddy Pullagurla (decomposition.ai)"
date: "23 December 2026 · doi:10.5281/zenodo.25544847 · Preprint, not peer reviewed"
geometry: margin=1in
fontsize: 11pt
header-includes:
  - |
    ```{=latex}
    \usepackage{amsmath,amssymb}
    \usepackage{tikz}
    \usepackage{xurl}
    \usepackage{microtype}
    \usepackage{fvextra}
    \RecustomVerbatimEnvironment{verbatim}{Verbatim}{breaklines,breakanywhere,fontsize=\small}
    \DefineVerbatimEnvironment{Highlighting}{Verbatim}{breaklines,breakanywhere,commandchars=\\\{\},fontsize=\small}
    \AtBeginDocument{\renewcommand{\setminus}{\mathbin{\backslash}}}
    \let\oldunderscore\_
    \renewcommand{\_}{\oldunderscore\penalty100\hskip0pt}
    \ExplSyntaxOn
    \RenewDocumentCommand{\texttt}{m}
      {
        \tl_set:Nn \l_tmpa_tl { #1 }
        \tl_replace_all:Nnn \l_tmpa_tl { . } { .\penalty100\hskip0pt }
        \tl_replace_all:Nnn \l_tmpa_tl { / } { /\penalty100\hskip0pt }
        {\small\ttfamily\l_tmpa_tl}
      }
    \ExplSyntaxOff
    \setlength{\emergencystretch}{5em}
    ```
---

# Abstract

Let $T \in \operatorname{Sym}^d(\mathbb{R}^n)$ be a real symmetric tensor of order $d \ge 3$ in $n \ge 1$ variables, let $\underline{R}_{\mathbb{R}}(T)$ denote its ordinary real border rank, and let $\underline{R}_{s,\mathbb{R}}(T)$ denote its real-weighted symmetric border rank (limits of real linear combinations of $d$-th powers of real vectors). We prove that $\underline{R}_{\mathbb{R}}(T) \le d + 1$ implies $\underline{R}_{s,\mathbb{R}}(T) = \underline{R}_{\mathbb{R}}(T)$ for every $d \ge 3$ and every $n \ge 1$. A companion preprint by the same author [1] proves this equality over $\mathbb{R}$ when $\underline{R}_{\mathbb{R}}(T) \le d$, when $n \le 2$, and when $\underline{R}_{\mathbb{R}}(T) \le d + 1$ and $n \ge 4$; the case left is $n = 3$, $\underline{R}_{\mathbb{R}}(T) = d + 1$. For $d = 3$ that case is contained in Seigal's comparison of real border ranks of cubic surfaces (arXiv:1801.05377v1, Proposition 4.6); we give a short independent proof, and we note that her argument uses an entry of Banchi's table of real plane cubics that we correct. For $d \ge 4$ we found no earlier proof.

The proof uses statements of [1], restated in Section 1.2, and four further ingredients: a real 4-cube Weierstrass limit at $d = 3$; the weak Lefschetz theorem of Boij, Migliore, Miró-Roig, and Nagel (arXiv:2406.17943v1) together with a commuting-surjection argument on the slot graph of [1] when $d \ge 5$ and $h_2(T) \ge 5$; a real-smoothability theorem for real-supported zero-dimensional subschemes on all five $\mathrm{GL}_3(\mathbb{R})$-orbits of nonzero real plane conics (closing $d = 4, h_2(T) = 5$ and real-supported length-$4$ complete intersections); and a $\mathrm{GL}_3(\mathbb{R})$ classification of non-real-supported length-$4$ complete intersections into four normal-form families, each proved to have ordinary real border rank at least $d + 2$ for every $d \ge 4$ via the $8 \times 8$ skew-symmetric Koszul–Ottaviani matrix (after Ottaviani, arXiv:0712.2527v1, Theorem 1.2), non-2-colorability of the Petersen graph $KG(5, 2)$, a two-slot Brahmagupta–Fibonacci scheme elimination, and degree induction.

The geometric, Hilbert-scheme, and topological limit arguments are proved on paper. Twenty-three algebraic, combinatorial, linear-algebraic, and topological border-rank cores are formally verified in Lean 4.36.0 (`lean/RealBorderComonCore.lean`, zero `sorry`, zero `native_decide`, standard axioms only), and exact zero-float Python scripts (`verify/verify.py`, `verify/stress.py`) check all polynomial, Pfaffian, Hessian, Sturm, Petersen, and catalecticant identities together with ten adversarial mutations. Without a bound on the border rank, ordinary and symmetric border rank can differ over $\mathbb{R}$ and over $\mathbb{C}$ (the author's computer-assisted record doi:10.5281/zenodo.25287230, a cubic in 90 variables with border ranks 91 and 92). This preprint has not been peer reviewed.

# 1. Introduction and prior work

For a real symmetric tensor $T \in \operatorname{Sym}^d(V) \subset V^{\otimes d}$ with $V = \mathbb{R}^n$, its *ordinary real rank* $R_{\mathbb{R}}(T)$ is the smallest integer $r$ such that $T = \sum_{k=1}^r u_{k,1} \otimes \cdots \otimes u_{k,d}$ with $u_{k,m} \in V$, and its *ordinary real border rank* $\underline{R}_{\mathbb{R}}(T)$ is the smallest $r$ such that $T$ lies in the Euclidean closure of $\{S \in V^{\otimes d} : R_{\mathbb{R}}(S) \le r\}$. Its *real-weighted symmetric rank* $R_{s,\mathbb{R}}(T)$ is the smallest $r$ such that $T = \sum_{k=1}^r c_k v_k^{\otimes d}$ with $c_k \in \mathbb{R}$ and $v_k \in V$, and its *real-weighted symmetric border rank* $\underline{R}_{s,\mathbb{R}}(T)$ is the smallest $r$ such that $T$ lies in the Euclidean closure of $\{S \in \operatorname{Sym}^d(V) : R_{s,\mathbb{R}}(S) \le r\}$. For odd $d$, the scalar $c_k$ may be absorbed into $v_k^{\otimes d}$; for even $d$, signed real weights $c_k \in \mathbb{R}$ are essential because sums of positive $d$-th powers form a closed cone that omits forms such as $x^4 - y^4$. By definition, $\underline{R}_{\mathbb{R}}(T) \le \underline{R}_{s,\mathbb{R}}(T)$. The border version of Comon's question over a field $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ asks whether $\underline{R}_{s,\mathbb{K}}(T) = \underline{R}_{\mathbb{K}}(T)$ for every symmetric tensor $T \in \operatorname{Sym}^d(\mathbb{K}^n)$. Over both fields the answer is negative in general: the author's computer-assisted record [8] (doi:10.5281/zenodo.25287230, Theorem 1) gives a cubic ($d = 3$) with rational coefficients in $90$ essential variables whose ordinary border rank is $91$ and whose symmetric border rank is $92$, over $\mathbb{C}$ and over $\mathbb{R}$. That record is a preprint and has not been peer reviewed. The question is therefore which hypotheses force equality; Theorem 1 below is a hypothesis on the border rank relative to the order.

For $d = 2$ (real symmetric matrices), spectral diagonalization gives $R_{\mathbb{R}}(T) = R_{s,\mathbb{R}}(T) = \underline{R}_{\mathbb{R}}(T) = \underline{R}_{s,\mathbb{R}}(T) = \operatorname{rank}(T)$ unconditionally. For $d \ge 3$, equality of ordinary and symmetric border rank over $\mathbb{C}$ was studied at minimal border rank by Mańdziuk and Ventura (arXiv:2411.05721v2, Conjecture 1.1 and Corollary 5.4, establishing equality for concise complex tensors of minimal border rank $n \le d + 1$), and, over both $\mathbb{R}$ and $\mathbb{C}$, by Friedland (arXiv:1505.00860v4, Conjecture 8.2), under the hypotheses that the border rank is strictly below the rank and at most one above the rank of the unfolding; the record [8] states that its example satisfies both conditions of Friedland's Conjecture 8.2. For concise complex cubics in $n$ variables of border rank $n + 1$, the author's record [10] (doi:10.5281/zenodo.24864382, Theorem 1.1) proves equality when $n \le 7$, and when $n \le 11$ and some polar is nonsingular. The companion preprint [1] (doi:10.5281/zenodo.25544780, by the same author, released on Zenodo together with this paper and not peer reviewed) proves $\underline{R}_{s,\mathbb{C}}(T) = \underline{R}_{\mathbb{C}}(T)$ whenever $\underline{R}_{\mathbb{C}}(T) \le d + 2$, for every $d \ge 3$ and every $n \ge 1$ [1, Theorem 1]. Over $\mathbb{R}$, [1] establishes:

- $\underline{R}_{s,\mathbb{R}}(T) = \underline{R}_{\mathbb{R}}(T)$ for all binary forms ($n \le 2$) regardless of border rank [1, Lemma 9];
- $\underline{R}_{s,\mathbb{R}}(T) = \underline{R}_{\mathbb{R}}(T)$ whenever $\underline{R}_{\mathbb{R}}(T) \le d$, for all $d \ge 3$ and all $n \ge 1$ [1, Theorem 1 and Proposition 10];
- $\underline{R}_{s,\mathbb{R}}(T) = \underline{R}_{\mathbb{R}}(T)$ whenever $\underline{R}_{\mathbb{R}}(T) \le d + 1$ and $n \ge 4$, and whenever $\underline{R}_{\mathbb{R}}(T) \le d + 2$ and $n \ge 5$ [1, Proposition 10], using de Bondt's classification of low-rank Hessians in arXiv:1609.03904v2, Theorem 7.2 and Corollary 7.3(iii).

For rank rather than border rank, Comon's conjecture has real counterexamples. Wang and Seigal (arXiv:2202.11740v2, Theorem 1.9) construct an order-six real tensor whose real rank and real symmetric rank differ (their abstract notes that one real counterexample was known before). Lovitz (arXiv:2609.28292v1, Theorem 1.1) gives a symmetric $27 \times 27 \times 27$ tensor with rational entries whose rank is $55$ and whose symmetric rank is $56$ over each of $\mathbb{Q}$, $\mathbb{R}$ and $\mathbb{C}$. J. Li (arXiv:2611.13823v1, Theorem 2.4) gives a real Hankel tensor of order four in four variables with real rank $10$ and real symmetric rank $11$, whose $k$-fold direct sums have real ranks $10k$ and $11k$. Theorem 1 concerns border rank and says nothing about these rank statements.

After [1], what remained open over $\mathbb{R}$ at the threshold $\underline{R}_{\mathbb{R}}(T) \le d + 1$ was the concise ternary regime $n = 3, \underline{R}_{\mathbb{R}}(T) = d + 1$ for $d \ge 3$. Over $\mathbb{C}$, [1, Lemma 9] bounds every ternary form with a nonzero apolar quadric ($h_2(T) \le 5$) by $\underline{R}_{s,\mathbb{C}}(T) \le d + 1$ using a rational normal curve of degree $2d$ on a smooth complex conic, leaving only $h_2(T) = 6$. Over $\mathbb{R}$ that shortcut is not available: the anisotropic conic $x^2 + y^2 + z^2 = 0$ has no real points, a real pencil of quadrics can cut out non-real conjugate point pairs, and the binary form $\operatorname{Re}(\alpha(x+iy)^d) = \frac{1}{2}\alpha(x+iy)^d + \frac{1}{2}\overline{\alpha}(x-iy)^d$ has complex rank $2$ but real border rank $d$ (Lemma 7(a)).

For $n = 3, d = 3$, Banchi (arXiv:1409.8447v2, Theorem 2.1) and Michałek, Moon, Sturmfels, and Ventura (arXiv:1601.06574v2, Proposition 3.2) show that the general real ternary cubic has real rank $4$. Seigal [9] (arXiv:1801.05377v1, Proposition 4.6, the last proposition of its Section 4; numbering of arXiv version 1) proves that real border rank and real symmetric border rank coincide for all real cubic surfaces of sub-generic real symmetric border rank; her proof treats real border ranks two and three and real symmetric border rank four. Applied to cones over plane cubics, this contains the case $d = 3$, $n = 3$ of Theorem 1; for $n = 4$ it gives equality when $\underline{R}_{s,\mathbb{R}}(T) \le 4$, and the case $d = 3$, $n = 4$, $\underline{R}_{\mathbb{R}}(T) = 4$ of Theorem 1 is [1, Proposition 10]. For real border rank three, her proof reads off from Banchi's Tables 1 and 2 the orbits of real plane cubics whose complex border rank is smaller than their real symmetric border rank, and finds one. Row 10 of Banchi's Table 1 lists the imaginary Fermat cubic $x^3 + y^3 + z^3 + 6xyz$ with real border rank $3$; Remark 1 below shows that its real border rank is $4$, so it is a second such orbit. For that orbit the missing step is that its ordinary real border rank is at least $4$, which is Lemma 9 at $k = 3$, proved below without [1]; so Seigal's conclusion holds. Lemma 2 below gives a direct proof that every real ternary cubic has $\underline{R}_{s,\mathbb{R}}(F) \le 4$.

Our proof uses the slot-graph framework, mixed-polar rank criterion, and length-bound lemma of [1] (Theorems 1 and 2, Lemmas 4, 6, 7, 8, 9 and 11, and Proposition 10, restated in Section 1.2) and the weak Lefschetz theorem for artinian Gorenstein algebras of small Sperner number by Boij, Migliore, Miró-Roig, and Nagel (arXiv:2406.17943v1, Lemma 2.3, Theorem 2.6(i), Theorem 4.1).

For $d \ge 4$ we found no earlier proof of $\underline{R}_{\mathbb{R}}(T) \le d + 1 \implies \underline{R}_{s,\mathbb{R}}(T) = \underline{R}_{\mathbb{R}}(T)$ for ternary forms; for $d = 3$ see Seigal's result above. We searched arXiv, OpenAlex (including works citing Seigal and Banchi), TheoremSearch, Zenodo, GitHub and the web on 2026-12-13, 2026-12-14 and 2026-12-23; zbMATH Open and the works citing Mańdziuk–Ventura and Friedland could not be searched on 2026-12-23 (service errors). The searches are recorded in `PRIOR_WORK_SWEEP_2026-12-23.md`. This is not a claim of priority. Figure 1 maps the case partition closing the ternary regime $n = 3, \underline{R}_{\mathbb{R}}(T) = d + 1$, and Table 1 lists the related results cited above alongside Theorem 1.

\begin{figure}[htbp]
\centering
\begin{tikzpicture}[>=stealth]
\input{figures/fig1.tex}
\end{tikzpicture}
\caption{Exact case partition of the ternary proof of Theorem 1 for concise $T\in\operatorname{Sym}^d(\mathbb{R}^3)$ with $\underline{R}_{\mathbb{R}}(T)=d+1$ (generated by \texttt{paper/figures/make\_fig1.py}). Solid boxes establish $\underline{R}_{s,\mathbb{R}}(T)\le d+1$ directly; the dashed shaded box excludes Category II by proving $\underline{R}_{\mathbb{R}}(T)\ge d+2$ across all four $\mathrm{GL}_3(\mathbb{R})$ normal forms.}
\end{figure}

| Source | Field and setting | Result |
|---|---|---|
| Banchi (arXiv:1409.8447v2, Thm. 2.1); MMSV (arXiv:1601.06574v2, Prop. 3.2) | Real ternary cubics ($n=3, d=3$) | General real rank $4$ |
| Seigal [9] (arXiv:1801.05377v1, Prop. 4.6) | Real cubics ($d=3$, $n\le 4$), sub-generic $\underline{R}_{s,\mathbb{R}}$ | $\underline{R}_{s,\mathbb{R}}(T)=\underline{R}_{\mathbb{R}}(T)$ |
| Mańdziuk–Ventura (arXiv:2411.05721v2, Cor. 5.4) | Concise complex tensors, minimal border rank $n\le d+1$ | $\underline{R}_{s,\mathbb{C}}(T)=\underline{R}_{\mathbb{C}}(T)$ |
| Record [10] (doi:10.5281/zenodo.24864382, Thm. 1.1) | Concise complex cubics, $\underline{R}_{\mathbb{C}}=n+1$, $n\le 7$ (or $n\le 11$ with a nonsingular polar) | $\underline{R}_{s,\mathbb{C}}(T)=\underline{R}_{\mathbb{C}}(T)$ |
| Companion preprint [1] (doi:10.5281/zenodo.25544780, Thm. 1, Lem. 9, Prop. 10) | Complex: $\underline{R}_{\mathbb{C}}\le d+2$; Real: $n\le 2$, or $\underline{R}_{\mathbb{R}}\le d$, or ($n\ge 4, \underline{R}_{\mathbb{R}}\le d+1$) | $\underline{R}_{s,\mathbb{K}}(T)=\underline{R}_{\mathbb{K}}(T)$ |
| Record [8] (doi:10.5281/zenodo.25287230, Thm. 1), computer-assisted | One rational cubic, $d=3$, $n=90$, over $\mathbb{C}$ and $\mathbb{R}$ | $\underline{R}=91$, $\underline{R}_{s}=92$ |
| This paper (Theorem 1) | Real symmetric tensors, all $d\ge 3$ and all $n\ge 1$, $\underline{R}_{\mathbb{R}}(T)\le d+1$ | $\underline{R}_{s,\mathbb{R}}(T)=\underline{R}_{\mathbb{R}}(T)$ (new case $n=3$, $d\ge 4$) |

Table: Related border-rank results cited in Section 1, and Theorem 1. Records [8] and [10] and the companion preprint [1] are by the author of this paper and have not been peer reviewed.

## 1.1 Notation and apolarity conventions

Identify $\operatorname{Sym}^d(\mathbb{R}^3)$ with homogeneous polynomials $\mathbb{R}[x, y, z]_d$, and let the dual polynomial ring $S = \mathbb{R}[X, Y, Z]$ act by partial differentiation ($X = \partial_x, Y = \partial_y, Z = \partial_z$), written $P \lrcorner F$ for $P \in S$ and $F \in \mathbb{R}[x, y, z]_d$. For $v = ax + by + cz$, one has $P \lrcorner v^d = \frac{d!}{(d - \deg P)!} P(a, b, c) v^{d - \deg P}$, so $P \in \operatorname{Ann}(v^d)$ if and only if $P(a, b, c) = 0$. The apolar algebra $A_T = S / \operatorname{Ann}(T)$ is a standard graded artinian Gorenstein algebra of socle degree $d$ with Hilbert function $h_j(T) = \dim_{\mathbb{R}} (A_T)_j = \operatorname{rank} \mathrm{Cat}_{j, d-j}(T)$ satisfying $h_j(T) = h_{d-j}(T)$. For integers $a, b \ge 1$ with $a + b \le d$, let
$$
\rho_{a,b}(T) = \max_{\ell_1, \dots, \ell_{d-a-b} \in (\mathbb{R}^n)^*} \operatorname{rank} \mathrm{Cat}_{a,b}(\ell_1 \cdots \ell_{d-a-b} \lrcorner T).
$$
For a zero-dimensional projective subscheme $X \subset \mathbb{P}^2$ with saturated homogeneous ideal $I(X) \subset S$, let $H_X(j) = \dim_{\mathbb{R}} (S_j / I(X)_j)$ denote its Hilbert function and let $\langle \nu_j(X) \rangle = I(X)_j^\perp \subseteq \mathbb{R}[x, y, z]_j$ denote the linear span of its $j$-th Veronese image; $\operatorname{dim}_{\mathbb{R}} \langle \nu_j(X) \rangle = H_X(j)$. Note that $H_X(j)$ increases strictly from $H_X(0) = 1$ until it stabilizes at $\operatorname{length}(X)$, so $H_X(j) \ge \min(\operatorname{length}(X), j + 1)$ for all $j \ge 0$. For $T \in \operatorname{Sym}^d(\mathbb{R}^3)$, $T \in \langle \nu_d(X) \rangle$ is equivalent to $I(X)_d \subseteq \operatorname{Ann}(T)_d$, which implies $I(X)_j \subseteq \operatorname{Ann}(T)_j$ for every $j \le d$ (by multiplying by arbitrary monomials of degree $d - j$).

## 1.2 Definitions and statements used from the companion preprint [1]

The proofs below use the following definitions and statements of [1] (version 1, doi:10.5281/zenodo.25544780). We restate them in substance as [1] states them, with [1]'s numbering; to avoid confusion with this paper's own numbered statements we always write them as "[1, Lemma 4]" and so on. The ground field is $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ unless stated otherwise, and $V = \mathbb{K}^n$.

*Concision [1, Section 2].* The support of $T$ is the image of its flattening onto a single slot. Inclusion and linear retraction preserve each of the four ranks in both directions, so $V$ may be replaced by the support, of dimension $n = h_1(T) \le \underline{R}_{\mathbb{K}}(T)$; then $T$ is called concise.

*Limiting spaces [1, Section 2].* Let $T_\nu = \sum_{k=1}^{r} u_{k,1}^{(\nu)} \otimes \cdots \otimes u_{k,d}^{(\nu)} \to T$. For a set $I$ of slots, $D_I$ denotes a simultaneous limit, over a subsequence, of the spans of the $r$ partial products on the slot set $I$. Only sets with $n^{|I|} \ge r$ are used; after arbitrarily small perturbations of the factors the $r$ partial products on each such $I$ are linearly independent, so $\dim D_I = r$. Write $U$ for the space on all $d$ slots, $D_{-A}$ when $A$ is the set of omitted slots, and $D_{-j}$ for one omission. Each space contains all contractions of $T$ on the omitted slots, and arbitrary contractions map a larger span into the corresponding smaller span.

*Good and bad slots [1, Section 2].* Write $p_i(x)$ for plugging $x \in V^*$ into slot $i$. Slot $i$ is *good* on a space if $p_i(e)$ is injective there for some $e$, hence for general $e$; otherwise it is *bad* on the space.

*[1, Lemma 4].* Goodness on $D_I$ implies goodness on $D_J$ if $I \subset J$. Badness on any space persists on its image after specializing any other slots at independently general inputs. Each such bad slot lowers the dimension by at least one when specialized.

*Vertices and edges [1, Section 2].* The vertices of the slot graph are the slots good on $U$. Distinct vertices $i, j$ are joined by an edge when simultaneous evaluation at slots $i$ and $j$ at general inputs is injective on $U$. For a good slot $j$, a general evaluation in slot $j$ maps $U$ onto $D_{-j}$ (both have dimension $r$); hence, for a vertex $j$, an edge $\{i, j\}$ means exactly that $i$ is good on $D_{-j}$. The following consequence is derived here from these definitions, not stated in [1]: since the edge condition is symmetric in $i$ and $j$, for two vertices $i \ne j$ the following are equivalent: $i$ is good on $D_{-j}$; $i$ and $j$ are joined; $j$ is good on $D_{-i}$. In particular, if vertices $i$ and $j$ are not joined, then $i$ is bad on $D_{-j}$ and $j$ is bad on $D_{-i}$. The two conditions of [1] are:

- (A) for every slot $j$ there is a slot $i$ good on $D_{-j}$;
- (B) every two distinct vertices are joined or have a common neighbor.

*[1, Lemma 6].* If (A) and (B) hold, the corresponding symmetric rank is at most $r$. (In the border setting used here: $\underline{R}_{s,\mathbb{K}}(T) \le r$, with weights in $\mathbb{K}$.)

*Mixed polar ranks [1, Section 1].* For $a, b, q \ge 1$ with $a + b + q = d$, contract $q$ slots at $q$ independently chosen linear functionals over $\mathbb{K}$ and flatten the remaining slots into two groups of sizes $a, b$; $\rho_{a,b}(T)$ is the maximum rank of the resulting matrix, attained by general choices. This is the quantity $\rho_{a,b}$ of Section 1.1.

*[1, Theorem 1].* Over $\mathbb{C}$, $\underline{R}(T) \le d + 2$ implies $\underline{R}_{s}(T) = \underline{R}(T)$. Over $\mathbb{R}$ the conclusion holds if $\underline{R}(T) \le d$.

*[1, Theorem 2].* Over either field take $a, b, q \ge 1$ with $a + b + q = d$. Let $r$ denote either the border rank $\underline{R}(T)$ or the rank $R(T)$. If $r < \rho_{a,b}(T) + q$, then the symmetric rank of the same kind equals $r$.

*[1, Lemma 7].* (Complex projective schemes.) A scheme $X$ of length at most $2m + 1$ in projective space with $H_X(m) < \operatorname{length}(X)$ meets some line in length at least $m + 2$.

*From the proof of [1, Lemma 8].* Let $X$ be a flat limit, in the Hilbert scheme of the product of projective spaces, of the $r$ reduced points given by the partial products that span a family of approaching spaces with limit $D$. Each linear equation vanishing on $D$ vanishes on $X$ as a scheme. In particular, if $D$ consists of symmetric tensors, the antisymmetry equations on any two slots, times arbitrary linear forms in the other slots, vanish on $X$; since the $2 \times 2$ minors cut out the diagonal scheme-theoretically, $X$ is then a subscheme of the diagonal $\mathbb{P}(V)$.

*[1, Lemma 9].* Over either field the two border ranks agree on binary forms. Over $\mathbb{C}$, a ternary form with a nonzero apolar quadric has symmetric border rank at most $d + 1$. (A third assertion of [1, Lemma 9] is not used here.) The proof of the binary statement, for $r = \underline{R}(T) \le d$, chooses in each approaching sum an input in the $k$-th slot killing the $k$-th term ($1 \le k \le r$) and passes to limits; the product of the limiting inputs is a nonzero binary form of degree $r$ that splits into linear factors over the given field and annihilates $T$.

*[1, Proposition 10].* Over either field the border rank conclusion of [1, Theorem 1] holds through $r = d$ in all dimensions and through $r = d + 1$ when $n \ge 4$. When $n \ge 5$ it holds through $r = d + 2$.

*[1, Lemma 11].* (Over $\mathbb{C}$.) Suppose $G$ has degree $k$ and at most four variables, and write $h_j' = h_j(G_\ell)$ for a general input $\ell$. For $k \ge 6$ and $h_2(G) \ge 6$, a general derivative has $h_2' \ge 6$. This holds also for $k = 5$, $h_2(G) = 6$. (The following is our own remark, not part of [1], which works over $\mathbb{C}$ from its Section 5 on.) For real $G$ the catalecticant ranks are the same over $\mathbb{R}$ and $\mathbb{C}$, and the condition $h_2(G_\ell) \ge 6$ is the nonvanishing of some minor, a polynomial in $\ell$; a polynomial that is not identically zero on $\mathbb{C}^3$ is not identically zero on $\mathbb{R}^3$, so the condition holds for general real $\ell$ as well.

# 2. Results

**Theorem 1.** For every integer $d \ge 3$, every integer $n \ge 1$, and every real symmetric tensor $T \in \operatorname{Sym}^d(\mathbb{R}^n)$,
$$
\underline{R}_{\mathbb{R}}(T) \le d + 1 \implies \underline{R}_{s,\mathbb{R}}(T) = \underline{R}_{\mathbb{R}}(T).
$$

Theorem 1 reduces immediately to concise ternary forms ($n = 3$) of ordinary real border rank $\underline{R}_{\mathbb{R}}(T) = d + 1$ by [1, Lemma 9 and Proposition 10]. The ternary proof splits into the following lemmas and propositions, proved in Section 3.

**Lemma 2.** Every real ternary cubic $F \in \operatorname{Sym}^3(\mathbb{R}^3)$ satisfies $\underline{R}_{s,\mathbb{R}}(F) \le 4$. Together with [1, Proposition 10] for $\underline{R}_{\mathbb{R}}(F) \le 3$, Theorem 1 follows for $n = 3, d = 3$.

**Lemma 3.** Let $k \ge 5$ and let $G \in \operatorname{Sym}^k(\mathbb{R}^3)$ satisfy $h_2(G) \ge 5$. Then for a general linear form $\ell \in (\mathbb{R}^3)^*$, the contraction $G_\ell = \ell \lrcorner G \in \operatorname{Sym}^{k-1}(\mathbb{R}^3)$ satisfies $h_2(G_\ell) \ge 5$ (and $h_2(G_\ell) = 6$ if $h_2(G) = 6$). Consequently, every $T \in \operatorname{Sym}^d(\mathbb{R}^3)$ with $d \ge 4$ and $h_2(T) \ge 5$ satisfies $\rho_{2,2}(T) \ge 5$ over $\mathbb{R}$ (and $\rho_{2,2}(T) = 6$ if $h_2(T) = 6$).

**Proposition 4.** Let $d \ge 5$ and let $T \in \operatorname{Sym}^d(\mathbb{R}^3)$ be concise with $h_2(T) \ge 5$ and $\underline{R}_{\mathbb{R}}(T) = d + 1$. Then $\underline{R}_{s,\mathbb{R}}(T) = d + 1$.

**Theorem 5.** Let $Q \in \mathbb{R}[X, Y, Z]_2 \setminus \{0\}$ be a nonzero real ternary quadratic form, and let $X \subset V(Q) \subset \mathbb{P}^2$ be a real-defined zero-dimensional subscheme of finite length $r \ge 1$ with $\operatorname{Supp}(X) \subset \mathbb{RP}^2$. Then $X$ is real-smoothable in $\mathbb{P}^2$: there exists a sequence $\{X_\nu\}$ of reduced sets of $r$ distinct real points in $\mathbb{RP}^2$ converging to $X$ in $\operatorname{Hilb}_r(\mathbb{P}^2)$. (When $Q$ is definite, $V_{\mathbb{R}}(Q) = \emptyset$ and no such $X$ exists.)

**Corollary 6.** Let $T \in \operatorname{Sym}^4(\mathbb{R}^3)$ be concise with $h_2(T) \ge 5$ and $\underline{R}_{\mathbb{R}}(T) \le 5$. Then $h_2(T) = 5$, $\operatorname{Ann}(T)_2 = \mathbb{R} \cdot Q$ with $V_{\mathbb{R}}(Q) \ne \emptyset$, and $\underline{R}_{s,\mathbb{R}}(T) = \underline{R}_{\mathbb{R}}(T)$.

**Lemma 7.**
(a) Every real binary form $A \in \operatorname{Sym}^d(\mathbb{R}^2)$ ($d \ge 1$) satisfies $\underline{R}_{s,\mathbb{R}}(A) \le d$. For every $\alpha \in \mathbb{C}^\times$ and $d \ge 2$,
$$
R_{s,\mathbb{R}}\big(\operatorname{Re}(\alpha(x+iy)^d)\big) = \underline{R}_{s,\mathbb{R}}\big(\operatorname{Re}(\alpha(x+iy)^d)\big) = \underline{R}_{\mathbb{R}}\big(\operatorname{Re}(\alpha(x+iy)^d)\big) = d.
$$
(b) Let $d \ge 4$ and let $T \in \operatorname{Sym}^d(\mathbb{R}^3)$ be concise with $h_2(T) \le 4$. Then $h_2(T) \in \{3, 4\}$. If $h_2(T) = 3$, or if $h_2(T) = 4$ and the pencil $J = \operatorname{Ann}(T)_2$ has a common linear factor, then $\underline{R}_{s,\mathbb{R}}(T) \le d + 1$. If $h_2(T) = 4$ and $J = \langle Q_1, Q_2 \rangle$ defines a length-$4$ complete intersection $Z = V(Q_1, Q_2) \subset \mathbb{P}^2$ with $\operatorname{Supp}(Z) \subset \mathbb{RP}^2$ (Category I), then $\underline{R}_{s,\mathbb{R}}(T) \le 4 \le d + 1$.

**Lemma 8.** Let $d \ge 4$ and let $T \in \operatorname{Sym}^d(\mathbb{R}^3)$ be concise with $h_2(T) = 4$ such that $J = \operatorname{Ann}(T)_2 = \langle Q_1, Q_2 \rangle$ defines a length-$4$ complete intersection $Z \subset \mathbb{P}^2$ with $\operatorname{Supp}(Z) \not\subset \mathbb{RP}^2$ (Category II). Then up to $\mathrm{GL}_3(\mathbb{R})$, $(J, T)$ belongs to one of four normal-form families:

- **II.2a:** $J = \langle YZ, X^2 + Y^2 - XZ \rangle$ and $T = \operatorname{Re}(\alpha_0(x+iy)^d) + c_1 z^d + c_2 (x+z)^d$ with $\alpha_0 \in \mathbb{C}^\times$ and $c_1, c_2 \in \mathbb{R}^\times$;
- **II.2b:** $J = \langle YZ, X^2 + Y^2 \rangle$ and $T = \operatorname{Re}(\alpha_0(x+iy)^d) + c_1 z^d + c_2 x z^{d-1}$ with $\alpha_0 \in \mathbb{C}^\times$, $c_1 \in \mathbb{R}$, and $c_2 \in \mathbb{R}^\times$;
- **II.3a:** $J = \langle YZ, X^2 + Y^2 + Z^2 \rangle$ and $T = \operatorname{Re}(\alpha_0(x+iy)^d) + \operatorname{Re}(\beta_0(x+iz)^d)$ with $\alpha_0, \beta_0 \in \mathbb{C}^\times$;
- **II.3b:** $J = \langle Z^2, X^2 + Y^2 \rangle$ and $T = \operatorname{Re}(\alpha_0(x+iy)^d + \beta_0(x+iy)^{d-1} z)$ with $\alpha_0 \in \mathbb{C}$ and $\beta_0 \in \mathbb{C}^\times$ (normalized to $\beta_0 = 1$).

**Lemma 9.** For every integer $k \ge 3$, every $\gamma \in \mathbb{C}^\times$, and every $c \in \mathbb{R}^\times$, the real ternary form $F = \operatorname{Re}(\gamma(x+iy)^k) + c z^k \in \operatorname{Sym}^k(\mathbb{R}^3)$ satisfies $\underline{R}_{\mathbb{R}}(F) \ge k + 1$.

**Lemma 10.** Let $B \in \mathbb{Z}^{9 \times 8}$ be the inclusion of the standard basis of $\mathfrak{sl}_3$ into $M_3$, let $K(T)_{(i,a),(j,b)} = \sum_{k=0}^2 \varepsilon_{ijk} T_{kab}$ be the $9 \times 9$ Koszul flattening of a $3 \times 3 \times 3$ tensor $T$, and let $M_8(T) = B^T K(T) B$.
(a) Over any field $\mathbb{K}$, $\operatorname{rank} M_8(u \otimes v \otimes w) \le 2$ for every ordinary rank-$1$ tensor $u \otimes v \otimes w$, so $\operatorname{rank} M_8(T) \le 6$ and $\det M_8(T) = 0$ whenever $R_{\mathbb{K}}(T) \le 3$. Over $\mathbb{R}$, $\det M_8(T) \ne 0$ implies $\underline{R}_{\mathbb{R}}(T) \ge 4$.
(b) For a symmetric ternary cubic $F$ with normalized tensor $T_{ijk} = \frac{1}{6}\partial_i \partial_j \partial_k F$ and integer-scaled tensor $(6T)_{ijk} = \partial_i \partial_j \partial_k F$, $M_8(T)$ is skew-symmetric and satisfies on the four contraction cubic families:

1. $F_{\mathrm{II.3a}} = \operatorname{Re}((u+iv)(x+iy)^3) + \operatorname{Re}((a+ib)(x+iz)^3)$: $\operatorname{Pf}(M_8(T)) = \pm 3(a^2+b^2)(u^2+v^2)$, and there is an integer matrix $N_{\mathrm{II.3a}}$ with $M_8(6T) N_{\mathrm{II.3a}} = 18(a^2+b^2)(u^2+v^2) I_8$;
2. $F_{\mathrm{II.3b}} = \operatorname{Re}((u+iv)(x+iy)^3 + (a+ib)(x+iy)^2 z)$: $\operatorname{Pf}(M_8(T)) = \pm \frac{1}{27}(a^2+b^2)^2$, and there is an integer matrix $N_{\mathrm{II.3b}}$ with $M_8(6T) N_{\mathrm{II.3b}} = 6(a^2+b^2)^2 I_8$;
3. $F_{\mathrm{II.2a}} = \operatorname{Re}((u+iv)(x+iy)^3) + d_1 z^3 + d_2(x+z)^3$: $\operatorname{Pf}(M_8(T)) = \pm 3 d_1 d_2 (u^2+v^2)$, and there is an integer matrix $N_{\mathrm{II.2a}}$ with $M_8(6T) N_{\mathrm{II.2a}} = 18 d_1 d_2 (u^2+v^2) I_8$;
4. $F_{\mathrm{II.2b}} = \operatorname{Re}((u+iv)(x+iy)^3) + d_1 z^3 + d_2 x z^2$: $\operatorname{Pf}(M_8(T)) = \pm \frac{1}{3} d_2^2 (u^2+v^2)$, and there is an integer matrix $N_{\mathrm{II.2b}}$ with $M_8(6T) N_{\mathrm{II.2b}} = 18 d_2^2 (u^2+v^2) I_8$.

We call $M_8$ the Koszul–Ottaviani matrix after Ottaviani [14] (arXiv:0712.2527v1, Theorem 1.2 and Section 2), who restricts a contraction operator of a plane cubic to the trace-free endomorphisms $\mathfrak{sl}_3$, obtains a skew-symmetric matrix of order 8 of rank 2 on cubes ([14, Lemma 2.2]), and shows that its Pfaffian is the Aronhold invariant, the equation of the variety of sums of three cubes. Lemma 10 is proved below directly and does not use [14].

**Proposition 11.** Every real ternary quartic $T \in \operatorname{Sym}^4(\mathbb{R}^3)$ in family II.2a, II.2b, or II.3a satisfies $\underline{R}_{\mathbb{R}}(T) \ge 6$.

**Proposition 12.** Every real ternary quartic $T \in \operatorname{Sym}^4(\mathbb{R}^3)$ in family II.3b satisfies $\underline{R}_{\mathbb{R}}(T) \ge 6$.

**Proposition 13.** For every integer $d \ge 4$, every real ternary $d$-form $T \in \operatorname{Sym}^d(\mathbb{R}^3)$ in any of the four Category II families II.2a, II.2b, II.3a, or II.3b satisfies $\underline{R}_{\mathbb{R}}(T) \ge d + 2$.

**Computational result 14.** The pure-stdlib exact rational/polynomial verifiers `verify/verify.py` (0.07 s) and `verify/stress.py` (0.26 s) check every symbolic identity, Pfaffian, Hessian determinant, Petersen coloring, Brahmagupta–Fibonacci identity, 5-conic smoothability identity (including 64 exact Sturm real-root counts), Macaulay/Sperner bound ($k = 5, \dots, 30$), and catalecticant rank ($d = 4, 5, 6$), pass four independent recomputations and five boundary/excluded checks, reject all ten targeted mutations, and refuse execution under `python3 -O`. The Lean 4.36.0 module `lean/RealBorderComonCore.lean` compiles with zero errors, zero warnings, zero `sorry`, zero `native_decide`, and standard axioms only across 23 checked declarations.

# 3. Proofs

## 3.1 Proof of Theorem 1 from Lemmas 2–10, Proposition 4, Corollary 6, and Propositions 11–13

*Proof of Theorem 1.* Replacing $\mathbb{R}^n$ by the $n'$-dimensional image of the single-slot flattening of $T$ preserves both $\underline{R}_{\mathbb{R}}(T)$ and $\underline{R}_{s,\mathbb{R}}(T)$ via inclusion and linear retraction ([1, Section 2]), so we may assume $T$ is concise in $n$ variables. If $\underline{R}_{\mathbb{R}}(T) \le d$ or $n \ge 4$, then $\underline{R}_{s,\mathbb{R}}(T) = \underline{R}_{\mathbb{R}}(T)$ by [1, Proposition 10]. If $n \le 2$, the equality holds for all border ranks by [1, Lemma 9]. Thus we are reduced to concise ternary forms $T \in \operatorname{Sym}^d(\mathbb{R}^3)$ with $d \ge 3$ and $\underline{R}_{\mathbb{R}}(T) = d + 1$.

If $d = 3$, Lemma 2 gives $\underline{R}_{s,\mathbb{R}}(T) \le 4 = \underline{R}_{\mathbb{R}}(T)$, hence equality. Assume now $d \ge 4$. Because $T$ is concise, $h_1(T) = h_{d-1}(T) = 3$. If $h_2(T) \le 2$, then Macaulay's theorem (arXiv:2406.17943v1, Theorem 2.6(i)) gives $h_j(T) \le 2$ for every $j \ge 2$ (as $2 = \binom{2}{2} + \binom{1}{1}$ yields $2^{\langle 2 \rangle} = \binom{3}{3} + \binom{2}{2} = 2$), contradicting $h_{d-1}(T) = 3$ since $d - 1 \ge 3$. Thus $h_2(T) \in \{3, 4, 5, 6\}$.

- If $h_2(T) \ge 5$ and $d \ge 5$, Proposition 4 gives $\underline{R}_{s,\mathbb{R}}(T) = d + 1$.
- If $h_2(T) \ge 5$ and $d = 4$, Corollary 6 gives $\underline{R}_{s,\mathbb{R}}(T) = \underline{R}_{\mathbb{R}}(T)$.
- If $h_2(T) = 3$, or $h_2(T) = 4$ with a reducible quadric pencil or a real-supported complete intersection (Category I), Lemma 7(b) gives $\underline{R}_{s,\mathbb{R}}(T) \le d + 1 = \underline{R}_{\mathbb{R}}(T)$, hence equality.
- Finally, if $h_2(T) = 4$ and $T$ belongs to Category II, Lemma 8 places $T$ up to $\mathrm{GL}_3(\mathbb{R})$ in one of II.2a, II.2b, II.3a, or II.3b, and Proposition 13 gives $\underline{R}_{\mathbb{R}}(T) \ge d + 2$, contradicting $\underline{R}_{\mathbb{R}}(T) = d + 1$.

Every case is closed, completing the proof of Theorem 1.\ $\square$

## 3.2 Proof of Lemma 2 ($n = 3, d = 3$)

*Proof of Lemma 2.* The set of smooth real plane cubics $F \in \mathbb{R}[x, y, z]_3$ is dense in $\mathbb{R}^{10}$ (its complement is the vanishing locus of the discriminant). Let $F$ define a smooth real cubic curve $C = V(F) \subset \mathbb{P}^2_{\mathbb{C}}$ and let $H = V(\det \operatorname{Hess}(F))$ be its Hessian cubic. Because $C$ is smooth, $C$ and $H$ share no component, so by Bézout's theorem the intersection $C \cdot H$ has total degree $3 \times 3 = 9$, an odd integer. Since $F$ and $\det \operatorname{Hess}(F)$ have real coefficients, complex conjugation permutes the non-real intersection points in conjugate pairs of equal intersection multiplicity. Because $9$ is odd, at least one intersection point $p \in C \cap H$ is real, i.e., $C$ has a real inflection point $p \in \mathbb{RP}^2$.

Apply a real projective transformation $\mathrm{GL}_3(\mathbb{R})$ placing $p = [0:1:0]$ with inflection tangent line $L = \{z = 0\}$. Because $L$ meets $C$ at $p$ with multiplicity $3$, restricting $F$ to $z = 0$ leaves a nonzero scalar multiple of $x^3$; scaling $F$ makes the coefficient of $x^3$ equal to $-1$, and since $p$ is smooth on $C$, the coefficient of $y^2 z$ is nonzero. Scaling $z$ sets the coefficient of $y^2 z$ to $1$:
$$
F(x, y, z) = y^2 z + (c_1 x + c_2 z) y z - x^3 + c_3 x^2 z + c_4 x z^2 + c_5 z^3.
$$
Completing the square in $y$ via the real substitution $y \mapsto y - \frac{1}{2}(c_1 x + c_2 z)$ eliminates the linear $y$-terms, and completing the cube in $x$ via $x \mapsto x + \frac{1}{3} c_3' z$ eliminates $x^2 z$, bringing $F$ over $\mathbb{R}$ to real Weierstrass form
$$
F(x, y, z) = y^2 z - x^3 - a x z^2 - b z^3, \qquad a, b \in \mathbb{R}.
$$
For every $\varepsilon \in \mathbb{R} \setminus \{0\}$, the polynomial identity (formally verified in `RealBorderComonCore.weierstrass_four_cube_identity`)
$$
\begin{aligned}
(z + \varepsilon y)^3 + (z - \varepsilon y)^3 - 2(z + a \varepsilon^2 x + b \varepsilon^2 z)^3 - 6 \varepsilon^2 x^3
&= 6 \varepsilon^2 (y^2 z - x^3 - a x z^2 - b z^3) \\
&\quad - 6 \varepsilon^4 z (ax + bz)^2 - 2 \varepsilon^6 (ax + bz)^3
\end{aligned}
$$
gives, after dividing by $6 \varepsilon^2$, a real sum of four real cubes converging to $F$ as $\varepsilon \to 0$:
$$
F = \lim_{\varepsilon \to 0} \left( \frac{1}{6\varepsilon^2}(z + \varepsilon y)^3 + \frac{1}{6\varepsilon^2}(z - \varepsilon y)^3 - \frac{1}{3\varepsilon^2}(z + a\varepsilon^2 x + b\varepsilon^2 z)^3 - x^3 \right).
$$
Hence $\underline{R}_{s,\mathbb{R}}(F) \le 4$ on a dense subset of $\operatorname{Sym}^3(\mathbb{R}^3)$, and by closedness of $\{F : \underline{R}_{s,\mathbb{R}}(F) \le 4\}$ in the Euclidean topology, $\underline{R}_{s,\mathbb{R}}(F) \le 4$ for every $F \in \operatorname{Sym}^3(\mathbb{R}^3)$. (At the border-rank level this recovers the general real rank $4$ result of Banchi arXiv:1409.8447v2, Theorem 2.1, and Michałek–Moon–Sturmfels–Ventura arXiv:1601.06574v2, Proposition 3.2. Seigal's arXiv:1801.05377v1, Proposition 4.6, already gives $\underline{R}_{s,\mathbb{R}}(F) = \underline{R}_{\mathbb{R}}(F)$ for real ternary cubics; see Section 1.)\ $\square$

## 3.3 Proof of Lemma 3 and Proposition 4 ($n = 3, d \ge 5, h_2 \ge 5$)

*Proof of Lemma 3.* Let $k \ge 5$ and $G \in \operatorname{Sym}^k(\mathbb{R}^3)$. Note that a generic nonvanishing condition for a matrix rank over $\mathbb{C}$ also holds on a nonempty Zariski-open subset of $(\mathbb{R}^3)^*$, so we may check the weak Lefschetz rank bound over $\mathbb{C}$ on the complexified apolar algebra $A_G = \mathbb{C}[X, Y, Z] / \operatorname{Ann}(G)$ and then restrict to general real $\ell \in (\mathbb{R}^3)^*$.

If $h_2(G) = 6$, [1, Lemma 11] gives $h_2(G_\ell) = 6$ directly for every $k \ge 5$. Suppose now $h_2(G) = 5$. We claim that the Sperner number $\max_{0 \le j \le k} h_j(G)$ is at most $k + 1$. By Gorenstein symmetry $h_j(G) = h_{k-j}(G)$, it suffices to bound $h_j(G)$ for $0 \le j \le \lfloor k/2 \rfloor$. We have $h_0(G) = 1 \le k + 1$, $h_1(G) \le 3 \le k + 1$, and $h_2(G) = 5 = \binom{3}{2} + \binom{2}{1}$. By Macaulay's theorem (Boij–Migliore–Miró-Roig–Nagel, arXiv:2406.17943v1, Theorem 2.6(i)), if $h_j(G) \le 2j + 1 = \binom{j+1}{j} + \binom{j}{j-1}$ for some $j \ge 2$, then $h_{j+1}(G) \le \binom{j+2}{j+1} + \binom{j+1}{j} = 2(j+1) + 1$. By induction, $h_j(G) \le 2j + 1$ for all $j \ge 2$. For every $2 \le j \le \lfloor k/2 \rfloor$, we have $2j + 1 \le 2 \lfloor k/2 \rfloor + 1 \le k + 1$ (checked formally for all $k \ge 5$ in `RealBorderComonCore.macaulay_sperner_le_k_add_one`).

Therefore $A_G$ is a standard graded artinian Gorenstein algebra of characteristic zero, socle degree $k$, and Sperner number at most $k + 1$. By Boij–Migliore–Miró-Roig–Nagel (arXiv:2406.17943v1, Theorem 4.1), $A_G$ satisfies the weak Lefschetz property: for a general linear form $\ell$, multiplication $\times \ell : (A_G)_j \to (A_G)_{j+1}$ has maximal rank $\min(h_j(G), h_{j+1}(G))$ in every degree $j$. We claim $h_3(G) \ge h_2(G) = 5$. If $k = 5$, Gorenstein symmetry gives $h_3(G) = h_2(G) = 5$. If $k \ge 6$ and $h_3(G) < h_2(G)$, then $\times \ell : (A_G)_2 \to (A_G)_3$ is surjective; because $A_G$ is standard graded (generated in degree $1$), surjectivity of $\times \ell$ persists to all higher degrees $j \ge 2$, giving $h_2(G) > h_3(G) \ge h_4(G) \ge \cdots \ge h_{k-2}(G)$, contradicting Gorenstein symmetry $h_{k-2}(G) = h_2(G)$. Hence $h_3(G) \ge h_2(G) = 5$, so $\times \ell : (A_G)_2 \to (A_G)_3$ is injective and has rank $5$. By the exact sequence of Boij–Migliore–Miró-Roig–Nagel (arXiv:2406.17943v1, Lemma 2.3), $0 \to A_{G_\ell}(-1) \to A_G \to A_G / (\ell) \to 0$, the degree-$2$ dimension of $A_{G_\ell}$ is precisely $\operatorname{rank}(\times \ell : (A_G)_2 \to (A_G)_3) = 5$, i.e., $h_2(G_\ell) = 5$.

Iterating $d - 4$ general real contractions on $T \in \operatorname{Sym}^d(\mathbb{R}^3)$ preserves $h_2 \ge 5$ (and $h_2 = 6$ if $h_2(T) = 6$) down to degree $4$, yielding $\rho_{2,2}(T) \ge 5$ (respectively $\rho_{2,2}(T) = 6$) over $\mathbb{R}$.\ $\square$

*Proof of Proposition 4.* Let $d \ge 5$ and let $T \in \operatorname{Sym}^d(\mathbb{R}^3)$ be concise with $h_2(T) \ge 5$ and $\underline{R}_{\mathbb{R}}(T) = d + 1$. If $h_2(T) = 6$, Lemma 3 yields $\rho_{2,2}(T) = 6$ over $\mathbb{R}$; since $r = d + 1 < 6 + (d - 4) = \rho_{2,2}(T) + (d - 4)$, [1, Theorem 2 with $a = b = 2, q = d - 4$] immediately gives $\underline{R}_{s,\mathbb{R}}(T) = d + 1$.

Assume now $h_2(T) = 5$, so $\dim \operatorname{Ann}(T)_2 = 1$ and $\rho_{2,2}(T) = 5$ by Lemma 3. Take an approaching real sequence $T_\nu = \sum_{k=1}^{d+1} u_{k,1}^{(\nu)} \otimes \cdots \otimes u_{k,d}^{(\nu)} \to T$. After arbitrarily small real perturbations of the factors (as in [1, Section 2]), for every slot subset $I \subseteq \{1, \dots, d\}$ with $|I| \ge d - 2$ we have $3^{|I|} \ge 3^{d-2} \ge d + 1$ (since $d \ge 5$), so the $d + 1$ partial products on $I$ are linearly independent before the limit. Passing to a simultaneous Grassmann subsequence gives limiting subspaces $U$ (on all $d$ slots), $D_{-j}$ (on $d - 1$ slots), and $D_{-\{i,j\}}$ (on $d - 2$ slots), each of dimension $r = d + 1$. By [1, Lemma 6], it suffices to show that both Conditions (A) and (B) hold on the slot graph of $U$:

- *(A)* For every slot $j \in \{1, \dots, d\}$, there is a slot $i$ good on $D_{-j}$.
- *(B)* Every two distinct vertices (slots good on $U$) are joined by an edge or have a common neighbor.

**Way 1: Suppose Condition (A) fails.** Relabelling slots, assume no slot in $\{1, \dots, d - 1\}$ is good on $D_{-d}$. Fix any $j \in \{1, \dots, d - 1\}$. By [1, Lemma 4], goodness propagates from $D_{-\{j,d\}}$ to $D_{-d}$, so every slot in $\{1, \dots, d\} \setminus \{j, d\}$ is bad on $D_{-\{j,d\}}$. Contracting $D_{-\{j,d\}}$ (which has $d - 2$ slots and dimension $d + 1$) at $d - 4$ independently general real inputs lowers the dimension by at least $d - 4$ by [1, Lemma 4], leaving a $2$-slot subspace $F_{j,d}$ of dimension at most $(d + 1) - (d - 4) = 5$. On the other hand, $D_{-\{j,d\}}$ contains $p_j(e') p_d(e)(T)$ for all $e, e' \in (\mathbb{R}^3)^*$, so $F_{j,d}$ contains the entire image of $\mathrm{Cat}_{2,2}(T_{e_1,\dots,e_{d-4}})$, which has dimension $\rho_{2,2}(T) = 5$ for general $e_1, \dots, e_{d-4}$. Hence $F_{j,d} = \operatorname{im} \mathrm{Cat}_{2,2}(T_{e_1,\dots,e_{d-4}}) \subseteq \operatorname{Sym}^2(\mathbb{R}^3)$. Since this applies to every pair of slots in $\{1, \dots, d\} \setminus \{j, d\}$ (as $d - 2 \ge 3$), closure and multilinearity force $D_{-\{j,d\}} \subseteq \operatorname{Sym}^{d-2}(\mathbb{R}^3)$ for every $j \in \{1, \dots, d - 1\}$. Now take any $w \in D_{-d}$ and any two slots $a, b \in \{1, \dots, d - 1\}$. Since $d - 1 \ge 4$, choose a third slot $j \in \{1, \dots, d - 1\} \setminus \{a, b\}$. For every $e \in (\mathbb{R}^3)^*$, $p_j(e)(w) \in D_{-\{j,d\}} \subseteq \operatorname{Sym}^{d-2}(\mathbb{R}^3)$ is symmetric in $(a, b)$; since functionals separate vectors, $w$ is symmetric in $(a, b)$. Thus $D_{-d} \subseteq \operatorname{Sym}^{d-1}(\mathbb{R}^3)$.

Passing to a subsequence in $\operatorname{Hilb}_{d+1}((\mathbb{P}^2)^{d-1})$, let $X_{d-1}$ be a flat limit of the $d + 1$ reduced partial-product points on $(\mathbb{P}^2)^{d-1}$ spanning $D_{-d}^{(\nu)}$. Because all $2 \times 2$ antisymmetry equations on pairs of slots vanish on $D_{-d}$, they vanish scheme-theoretically on $X_{d-1}$ ([1, proof of Lemma 8]), cutting out the diagonal $\Delta \cong \mathbb{P}^2$ scheme-theoretically. Thus $X_{d-1} \subset \mathbb{P}^2$ is a real-defined zero-dimensional subscheme of length $d + 1$ with $\langle \nu_{d-1}(X_{d-1}) \rangle \subseteq D_{-d}$.

- *Subcase 1a: $H_{X_{d-1}}(d - 1) = d + 1$.* Then $D_{-d} = \langle \nu_{d-1}(X_{d-1}) \rangle$. Every $Q \in I(X_{d-1})_2$ annihilates $D_{-d}$ (since $Q \cdot S_{d-3} \subseteq I(X_{d-1})_{d-1}$), hence kills $T_e \in D_{-d}$ for all $e \in (\mathbb{R}^3)^*$, so $Q \in \operatorname{Ann}(T)_2$ by Euler's identity. Thus $I(X_{d-1})_2 \subseteq \operatorname{Ann}(T)_2$, giving $H_{X_{d-1}}(2) \ge h_2(T) = 5$. By strict growth of the Hilbert function from degree $2$ to degree $d - 2$,
$$
H_{X_{d-1}}(d - 2) \ge \min\big(d + 1, \; H_{X_{d-1}}(2) + (d - 2) - 2\big) = \min(d + 1, \; d + 1) = d + 1.
$$
Hence $H_{X_{d-1}}(d - 2) = H_{X_{d-1}}(d - 1) = d + 1$, so contraction by any linear form $e \in (\mathbb{R}^3)^*$ nonvanishing on $\operatorname{Supp}(X_{d-1})$ is injective on $D_{-d} = \langle \nu_{d-1}(X_{d-1}) \rangle$, contradicting that $D_{-d}$ has no good slot.

- *Subcase 1b: $H_{X_{d-1}}(d - 1) < d + 1$.* Since $\operatorname{length}(X_{d-1}) = d + 1 \le 2(d - 1) + 1$, [1, Lemma 7 with $m = d - 1$] yields a line $L = V(\ell_0) \subset \mathbb{P}^2$ meeting $X_{d-1}$ in length at least $(d - 1) + 2 = d + 1 = \operatorname{length}(X_{d-1})$, so $X_{d-1} \subset L$. Because $X_{d-1}$ is real-defined and has length $d + 1 \ge 6 > 1$, the conjugate line $\overline{L}$ also contains $X_{d-1}$, forcing $L = \overline{L}$ (so $\ell_0 \in (\mathbb{R}^3)^* \setminus \{0\}$ is real). A binary degree-$(d - 1)$ form vanishing on a length-$(d + 1)$ subscheme of $L$ vanishes identically, so $\operatorname{Sym}^{d-1}(L) = \langle \nu_{d-1}(X_{d-1}) \rangle \subseteq D_{-d}$ has dimension $d$ inside the $(d + 1)$-dimensional space $D_{-d}$. Contracting by $\ell_0$ kills $\operatorname{Sym}^{d-1}(L)$, whence $\dim(\ell_0 \lrcorner D_{-d}) \le (d + 1) - d = 1$. Because $T_e \in D_{-d}$ for every $e \in (\mathbb{R}^3)^*$, the linear map $S_1 \to \ell_0 \lrcorner D_{-d}$ sending $e \mapsto (\ell_0 e) \lrcorner T = \ell_0 \lrcorner T_e$ has domain dimension $3$ and image dimension at most $1$, so its kernel has dimension at least $2$. Thus $\dim(\operatorname{Ann}(T)_2 \cap \ell_0 S_1) \ge 2$, contradicting $\dim \operatorname{Ann}(T)_2 = 6 - h_2(T) = 1$.

**Way 2: Suppose Condition (A) holds and Condition (B) fails.** Relabelling slots, let slots $1$ and $2$ be distinct vertices (good on $U$) that are not joined and have no common neighbor. Since $\dim U = \dim D_{-1} = \dim D_{-2} = d + 1$ and slots $1, 2$ are good on $U$, there exist nonempty Zariski-open subsets $\Omega_1, \Omega_2 \subset (\mathbb{R}^3)^*$ such that $p_1(e_1) : U \to D_{-1}$ is surjective for all $e_1 \in \Omega_1$ and $p_2(e_2) : U \to D_{-2}$ is surjective for all $e_2 \in \Omega_2$. Because $p_1(e_1)$ and $p_2(e_2)$ commute into $D_{-\{1,2\}}$, `RealBorderComonCore.way2_constant_space_commuting_surjection` shows that
$$
E := p_2(e_2)(D_{-1}) = p_2(e_2)(p_1(e_1)(U)) = p_1(e_1)(p_2(e_2)(U)) = p_1(e_1)(D_{-2}) \subseteq D_{-\{1,2\}}
$$
is a single fixed subspace independent of $(e_1, e_2) \in \Omega_1 \times \Omega_2$, and satisfies $p_2(e_2)(p_1(e_1)(T)) \in E$ for all $(e_1, e_2) \in \Omega_1 \times \Omega_2$.

Because $1$ and $2$ are vertices that are not joined, slot $2$ is bad on $D_{-1}$ (Section 1.2, vertices and edges), so by the third assertion of [1, Lemma 4], $\dim E \le \dim D_{-1} - 1 = d$. Now let $k \in \{3, \dots, d\}$. If $k$ is bad on $U$, then $k$ is bad on $D_{-1}$, because goodness on $D_{-1}$ would imply goodness on $U$ by the first assertion of [1, Lemma 4]. If $k$ is a vertex, then $k$ is not a common neighbor of $1$ and $2$, so $k$ is not joined to $1$ or not joined to $2$; since $1$ and $2$ are vertices, Section 1.2 shows that $k$ is bad on $D_{-1}$ or bad on $D_{-2}$. Since $E = p_2(e_2)(D_{-1}) = p_1(e_1)(D_{-2})$, the second assertion of [1, Lemma 4] (badness persists on the image after specializing another slot at a general input) shows in every case that $k$ is bad on $E$. Contracting $E$ (which has $d - 2$ slots and dimension at most $d$) at $d - 4$ independently general real inputs therefore yields a $2$-slot subspace $E'$ of dimension at most $d - (d - 4) = 4$. On the other hand, since $\Omega_1 \times \Omega_2$ is Zariski-dense in $(\mathbb{R}^3)^* \times (\mathbb{R}^3)^*$ and $E$ is linear, $p_2(e_2)(p_1(e_1)(T)) \in E$ for all $e_1, e_2 \in (\mathbb{R}^3)^*$, i.e., $\operatorname{im} \mathrm{Cat}_{2, d-2}(T) \subseteq E$. Contracting those same $d - 4$ general slots embeds $\operatorname{im} \mathrm{Cat}_{2,2}(T_{e_3,\dots,e_{d-2}}) \subseteq E'$, yielding $5 = \rho_{2,2}(T) \le \dim E' \le 4$, a contradiction.

Thus both (A) and (B) hold, and [1, Lemma 6] gives $\underline{R}_{s,\mathbb{R}}(T) = d + 1$.\ $\square$

## 3.4 Proof of Theorem 5 and Corollary 6 (Real-smoothability on all 5 real plane conics; $d = 4, h_2 \ge 5$)

*Proof of Theorem 5.* Up to $\mathrm{GL}_3(\mathbb{R})$ and nonzero real scaling, every nonzero real ternary quadratic form $Q \in \mathbb{R}[X, Y, Z]_2$ is equivalent to one of exactly five canonical forms:

1. $Q_1 = X^2 + Y^2 + Z^2$;
2. $Q_2 = Y^2 - XZ$;
3. $Q_3 = X^2 + Y^2$;
4. $Q_4 = XY$;
5. $Q_5 = X^2$.

Since $X$ is a finite disjoint union of local Artinian subschemes $X = \bigsqcup_{p \in \operatorname{Supp}(X)} X_p$ with $\operatorname{Supp}(X) \subset \mathbb{RP}^2$, and small real perturbations around distinct points remain disjoint in $\mathbb{RP}^2$, it suffices to show that each local component $X_p \subset V(Q)$ supported at a real point $p \in V_{\mathbb{R}}(Q)$ is real-smoothable in $\mathbb{P}^2$.

**Case 1 ($Q_1 = X^2 + Y^2 + Z^2$).** Here $V_{\mathbb{R}}(Q_1) = \emptyset$, so no real-supported subscheme $X \subset V(Q_1)$ exists.

**Case 2 ($Q_2 = Y^2 - XZ$).** The curve $V(Q_2)$ is smooth and $V_{\mathbb{R}}(Q_2) \cong \mathbb{RP}^1$ via $[s^2 : st : t^2]$. Every zero-dimensional subscheme $X \subset V(Q_2)$ is an effective Cartier divisor on $V(Q_2)$, and since $\operatorname{Supp}(X) \subset V_{\mathbb{R}}(Q_2)$, $X = \sum_{i} m_i p_i$ with $p_i \in \mathbb{RP}^1$. Replacing each $m_i p_i$ by $m_i$ distinct real points approaching $p_i$ along $\mathbb{RP}^1$ smooths $X$ inside $V_{\mathbb{R}}(Q_2)$.

**Case 3 ($Q_3 = X^2 + Y^2$).** The only real point of $V(Q_3)$ is $p_0 = [0:0:1]$, so $X$ is supported entirely at $p_0$. Work in the affine chart $Z = 1$ with ring $A = \mathbb{R}[X, Y] / (X^2 + Y^2)$ and complexification $A_{\mathbb{C}} = \mathbb{C}[u, v] / (uv)$, where $u = X + i Y$, $v = X - i Y$, and complex conjugation swaps $u \leftrightarrow v$. Every $(u, v)$-primary ideal in $\mathbb{C}[u, v] / (uv)$ has the form either $(u^a, v^b)$ ($a, b \ge 1$) or $(u^a + \lambda v^b)$ ($a, b \ge 1, \lambda \in \mathbb{C}^\times$): indeed, any minimal generator of a non-monomial ideal contains a lowest $u$-power $u^a$ and lowest $v$-power $\lambda v^b$, and multiplying $u^a + \lambda v^b$ by $u$ or $v$ yields $u^{a+1}$ and $v^{b+1}$ modulo $(uv)$, so any additional element reduces to a monomial unless it shrinks $a$ or $b$. Requiring invariance under conjugation ($u \leftrightarrow v$) forces $a = b$ in both cases and $|\lambda| = 1$ in the second case (write $\lambda = -e^{2i k \phi}$ with $k = a \ge 1, \phi \in \mathbb{R}$):

- *Subcase 3a (odd length $r = 2m - 1$, $m \ge 1$):* $I = (X^2 + Y^2, (X, Y)^m) \subset \mathbb{R}[X, Y]$ (in $A_{\mathbb{C}}$, $(u^m, v^m)$). For $\varepsilon > 0$, define the real ideal
$$
I_\varepsilon = \big(X^2 + Y^2 - \varepsilon^2, \; \operatorname{Re}(u^m - \varepsilon v^{m-1}), \; \operatorname{Im}(u^m - \varepsilon v^{m-1})\big) \subset \mathbb{R}[X, Y].
$$
On the real circle $X^2 + Y^2 = \varepsilon^2$ (i.e., $u v = \varepsilon^2$, with $u = \varepsilon e^{i\theta}, v = \varepsilon e^{-i\theta}$), the identity verified in `RealBorderComonCore.q3_regular_polygon_identity` gives
$$
(u^m - \varepsilon v^{m-1}) u^{m-1} = u^{2m-1} - \varepsilon (uv)^{m-1} = \varepsilon^{2m-1}(e^{i(2m-1)\theta} - 1),
$$
so $V(I_\varepsilon)$ consists precisely of the $2m - 1$ distinct real vertices of the regular $(2m - 1)$-gon on the circle of radius $\varepsilon$: $(X, Y) = (\varepsilon \cos \frac{2\pi j}{2m-1}, \varepsilon \sin \frac{2\pi j}{2m-1})$ for $j = 0, \dots, 2m - 2$. As $\varepsilon \to 0$, every generator of $I_\varepsilon$ converges to a generator of $I$ (and in $I_\varepsilon$ the elements $u^m - \varepsilon v^{m-1}$ and $v^m - \varepsilon u^{m-1}$ give $\lim_{\varepsilon \to 0} I_\varepsilon \supseteq (X^2 + Y^2, u^m, v^m) = I$; since both ideals have colength $2m - 1$, $\lim_{\varepsilon \to 0} I_\varepsilon = I$).

- *Subcase 3b (even length $r = 2k$, $k \ge 1$):* $I = (X^2 + Y^2, \operatorname{Im}(e^{-ik\phi}(X + iY)^k)) \subset \mathbb{R}[X, Y]$ (in $A_{\mathbb{C}}$, $(uv, e^{-ik\phi} u^k - e^{ik\phi} v^k)$). For $\varepsilon > 0$, define the real complete intersection
$$
I_\varepsilon = \big(X^2 + Y^2 - \varepsilon^2, \; \operatorname{Im}(e^{-ik\phi}(X + iY)^k)\big).
$$
On $X^2 + Y^2 = \varepsilon^2$, $\operatorname{Im}(e^{-ik\phi}(\varepsilon e^{i\theta})^k) = \varepsilon^k \sin(k(\theta - \phi)) = 0$ cuts out the $2k$ distinct real points $\theta = \phi + \frac{j \pi}{k}$ ($j = 0, \dots, 2k - 1$). Because both $I_\varepsilon$ and $I$ are complete intersections of degrees $(2, k)$ of colength $2k$, $V(I_\varepsilon) \to V(I)$ in $\operatorname{Hilb}_{2k}(\mathbb{P}^2)$ as $\varepsilon \to 0$.

**Case 4 ($Q_4 = XY$).** Smooth real points of $V(XY)$ lie on one of the two real lines $\{X = 0\}$ or $\{Y = 0\}$ and smooth along that line. It remains to smooth a local component $X_0$ supported at the node $[0:0:1]$ (affine coordinates $(X, Y)$ with $Z = 1$). By the same classification of $(X, Y)$-primary ideals in $\mathbb{R}[X, Y] / (XY)$ (now with both branches real), $I(X_0)$ is one of two types:

- *Type (i):* $I = (XY, X^a, Y^b)$ ($a, b \ge 1$, length $a + b - 1$). For $t > 0$, consider the reduced real point set $S_t = \{(0, 0)\} \cup \{(it, 0) : 1 \le i \le a - 1\} \cup \{(0, jt) : 1 \le j \le b - 1\}$ of $a + b - 1$ distinct real points on the axes. Its vanishing ideal is
$$
I_t = \left(XY, \; X \prod_{i=1}^{a-1}(X - it), \; Y \prod_{j=1}^{b-1}(Y - jt)\right),
$$
whose three generators converge to $XY, X^a, Y^b$ as $t \to 0$, and which has constant colength $a + b - 1$, so $S_t \to V(I)$ in $\operatorname{Hilb}_{a+b-1}(\mathbb{P}^2)$.

- *Type (ii):* $I = (XY, X^p + \lambda Y^q)$ ($p, q \ge 1, \lambda \in \mathbb{R}^\times$, complete intersection of length $p + q$). Fix $t > 0$ and put
$$
P_t(X) = X \prod_{i=1}^{p-1}(X - it), \qquad Q_t(Y) = Y \prod_{j=1}^{q-1}(Y - jt),
$$
so $c_1 := P_t'(0) = (-t)^{p-1}(p-1)! \ne 0$ and $c_2 := \lambda Q_t'(0) = \lambda (-t)^{q-1}(q-1)! \ne 0$. Let $\sigma = -\operatorname{sgn}(c_1 c_2) \in \{\pm 1\}$ and set $\varepsilon = \sigma \delta^2$ for small $\delta > 0$. Consider the real complete intersection
$$
I_{t,\delta} = \big(XY - \varepsilon, \; P_t(X) + \lambda Q_t(Y)\big).
$$
Substituting $Y = \varepsilon / X$ (since $\varepsilon \ne 0$ forces $X \ne 0$) converts $P_t(X) + \lambda Q_t(Y) = 0$ into the degree-$(p + q)$ univariate real polynomial equation
$$
F_{t,\delta}(X) := X^q P_t(X) + \lambda \varepsilon \prod_{j=1}^{q-1}(\varepsilon - jt X) = 0.
$$
  As $\delta \to 0$ with $t > 0$ fixed, $F_{t,\delta}(X)$ has $p + q$ simple real roots:

  1. Near each $X = i t$ ($1 \le i \le p - 1$), $P_t(it) = 0$, $P_t'(it) \ne 0$, and $\lambda Q_t(\varepsilon / X) = O(\delta^2)$, so by the implicit function theorem there is a simple real root $X_i(\delta) = it + O(\delta^2)$.
  2. Near each $Y = j t$ ($1 \le j \le q - 1$), rewriting in $Y$ as $P_t(\varepsilon / Y) + \lambda Q_t(Y) = 0$ gives $Q_t(jt) = 0$, $Q_t'(jt) \ne 0$, and $P_t(\varepsilon / Y) = O(\delta^2)$, so by the implicit function theorem there is a simple real root $Y_j(\delta) = jt + O(\delta^2)$ (i.e., $X = \varepsilon / Y_j(\delta) = O(\delta^2)$).
  3. Setting $X = \delta w$, the equation $P_t(\delta w) + \lambda Q_t(\sigma \delta / w) = 0$ divides by $\delta$ to yield
  $$
  c_1 w + \frac{c_2 \sigma}{w} + O(\delta) = 0 \iff w^2 - \left|\frac{c_2}{c_1}\right| + O(\delta) = 0,
  $$
  because $c_2 \sigma / c_1 = -|c_2 / c_1| < 0$ by choice of $\sigma$. Thus the implicit function theorem produces two simple real roots $w_\pm(\delta) = \pm \sqrt{|c_2 / c_1|} + O(\delta)$, i.e., $X_\pm(\delta) = \pm \delta \sqrt{|c_2 / c_1|} + O(\delta^2)$.

  For $0 < \delta \ll t^{p+q}$, these $(p - 1) + (q - 1) + 2 = p + q$ real roots are pairwise distinct, so $V(I_{t,\delta})$ is reduced and consists of $p + q$ distinct real points. Letting $\delta = \delta(t) \to 0$ fast enough as $t \to 0$ sends the complete-intersection generators $(XY - \varepsilon, P_t(X) + \lambda Q_t(Y)) \to (XY, X^p + \lambda Y^q)$, smoothing $V(I)$ in $\operatorname{Hilb}_{p+q}(\mathbb{P}^2)$. (Exact Sturm root counts verify all 64 cases $p, q \in \{1, 2, 3, 4\}, \lambda \in \{1, -1, 2, -3\}$ in `verify/verify.py`.)

**Case 5 ($Q_5 = X^2$).** Work in an affine chart $Z = 1$ with a local component $X_0$ supported at $(0, 0)$ inside $V(X^2)$, so $I = I(X_0) \subset \mathbb{R}[X, Y]$ contains $X^2$ and is $(X, Y)$-primary. Working modulo $X^2$, every element of $I$ has the form $f(Y) + X g(Y)$: the ideal $I_1 = \{g(Y) : X g(Y) \in I\} = (Y^b)$ gives $X Y^b \in I$, and the projection $I_0 = \{f(Y) : \exists g, \, f(Y) + X g(Y) \in I\} = (Y^a)$ has $a \ge b$ (since $f + X g \in I \implies X f \in I \implies f \in I_1 = (Y^b)$). Reducing $g(Y)$ modulo $Y^b$ yields the unique normal form
$$
I = \big(X^2, \; X Y^b, \; Y^a + X h(Y)\big), \qquad 0 \le b \le a, \quad h \in \mathbb{R}[Y], \quad \deg h < b,
$$
of colength $a + b$ (verified by the exact sequence $0 \to \mathbb{R}[Y]/(Y^b) \xrightarrow{\times X} \mathbb{R}[X, Y]/I \to \mathbb{R}[Y]/(Y^a) \to 0$). Choose $a$ distinct real points $y_j(t) = j t$ ($j = 0, \dots, a - 1$, $t > 0$) and factor
$$
P_t(Y) = \prod_{j=0}^{b-1}(Y - j t), \qquad R_t(Y) = \prod_{j=b}^{a-1}(Y - j t).
$$
Define $I_t = (X^2, \; X P_t(Y), \; P_t(Y) R_t(Y) + X h(Y))$. Because $P_t$ and $R_t$ are coprime and each factors into distinct linear factors over $\mathbb{R}$, the Chinese Remainder Theorem splits $\mathbb{R}[X, Y] / I_t$ into:

- $a - b$ simple real points $(0, j t)$ ($j = b, \dots, a - 1$), where $P_t(jt) \ne 0$ forces $X = 0$ and $Y = jt$;
- $b$ length-$2$ real local subschemes at $(0, j t)$ ($j = 0, \dots, b - 1$), where $Y - jt$ and $X$ satisfy $X^2 = 0$ and $c_j(t)(Y - jt) + h(jt) X = 0$ with $c_j(t) = P_t'(jt) R_t(jt) \ne 0$ (i.e., a single real tangent vector $(Y - jt + \mu_j X, X^2)$ with $\mu_j = h(jt)/c_j(t) \in \mathbb{R}$).

Each length-$2$ real tangent vector $(Y - jt + \mu_j X, X^2)$ is immediately smoothed by the two distinct real points $(0, jt)$ and $(\delta, jt - \mu_j \delta)$ as $\delta \to 0$. Thus $V(I_t)$ has length $a + b$, converges to $V(I)$ as $t \to 0$, and is real-smoothable for every $t > 0$; taking a diagonal sequence smooths $V(I)$ in $\operatorname{Hilb}_{a+b}(\mathbb{P}^2)$.\ $\square$

*Proof of Corollary 6.* Let $T \in \operatorname{Sym}^4(\mathbb{R}^3)$ be concise with $h_2(T) \ge 5$ and $\underline{R}_{\mathbb{R}}(T) \le 5$. Since $\operatorname{rank} \mathrm{Cat}_{2,2}(T) = h_2(T) \le \underline{R}_{\mathbb{R}}(T) \le 5$, the case $h_2(T) = 6$ is impossible, so $h_2(T) = 5$, $\underline{R}_{\mathbb{R}}(T) = 5$, and $\operatorname{Ann}(T)_2 = \mathbb{R} \cdot Q$ for a nonzero real quadric $Q$. Take an approaching real sequence $T_\nu = \sum_{k=1}^5 u_{k,1}^{(\nu)} \otimes \cdots \otimes u_{k,4}^{(\nu)} \to T$ (after small real perturbations so every $2$-slot partial span and full span has dimension $5$, since $3^2 = 9 \ge 5$). Pass to a simultaneous subsequence in the Grassmannians and in $\operatorname{Hilb}_5((\mathbb{P}^2)^4)$ so that $U^{(\nu)} \to U$, $D_{ij}^{(\nu)} \to D_{ij}$ ($1 \le i < j \le 4$), and the reduced $5$-point set $X_\nu \subset (\mathbb{RP}^2)^4$ converges to a real-defined length-$5$ subscheme $X \subset (\mathbb{P}^2)^4$.

For every pair $(i, j)$, $D_{ij}$ has dimension $5$ and contains $\operatorname{im} \mathrm{Cat}_{2,2}(T) = Q^\perp \subset \operatorname{Sym}^2(\mathbb{R}^3)$, which also has dimension $5$. Hence $D_{ij} = Q^\perp \subset \operatorname{Sym}^2(\mathbb{R}^3)$ for all $1 \le i < j \le 4$. Therefore all $2 \times 2$ antisymmetry equations on every pair of slots, as well as $Q$, vanish on $D_{ij}$, hence vanish scheme-theoretically on $X$. Consequently $X \subset \Delta \cap V(Q) \subset \mathbb{P}^2$. By continuity of the Hilbert–Chow morphism $\operatorname{Hilb}_5((\mathbb{P}^2)^4) \to \operatorname{Sym}^5((\mathbb{P}^2)^4)$ and Euclidean closedness of $(\mathbb{RP}^2)^4$ inside $(\mathbb{P}^2)^4$, we have $\operatorname{Supp}(X) \subset \mathbb{RP}^2$. In particular $V_{\mathbb{R}}(Q) \ne \emptyset$ (ruling out $Q_1 = X^2 + Y^2 + Z^2$).

By strict growth of the Hilbert function of a length-$5$ subscheme in $\mathbb{P}^2$, $H_X(4) = 5 = \dim U$. Because $\langle \nu_4(X) \rangle \subseteq U$, we get $U = \langle \nu_4(X) \rangle \ni T$. By Theorem 5, there exists a sequence $Y_\mu \subset \mathbb{RP}^2$ of reduced sets of $5$ distinct real points converging to $X$ in $\operatorname{Hilb}_5(\mathbb{P}^2)$. Because $H_Y(4) = 5$ for every length-$5$ subscheme $Y \subset \mathbb{P}^2$ (by strict growth $H_Y(4) \ge \min(5, 4 + 1) = 5$), the map $Y \mapsto \langle \nu_4(Y) \rangle \in \operatorname{Grass}(5, \operatorname{Sym}^4(\mathbb{R}^3))$ is regular on $\operatorname{Hilb}_5(\mathbb{P}^2)$. Thus $\langle \nu_4(Y_\mu) \rangle \to \langle \nu_4(X) \rangle \ni T$, proving $\underline{R}_{s,\mathbb{R}}(T) \le 5 = \underline{R}_{\mathbb{R}}(T)$.\ $\square$

## 3.5 Proof of Lemma 7 and Lemma 8 ($h_2 \le 4$ and Category II classification)

*Proof of Lemma 7.*
(a) Let $A \in \operatorname{Sym}^d(\mathbb{R}^2)$ ($d \ge 1$). Fix $d - 1$ distinct real linear forms $L_1, \dots, L_{d-1} \in \mathbb{R}[X, Y]_1$ and put $h(X, Y) = \prod_{k=1}^{d-1} L_k(X, Y)$. The linear map $\mathbb{R}[X, Y]_1 \to \mathbb{R}$ sending $\ell \mapsto (\ell h) \lrcorner A$ has a nonzero real kernel element $\ell_0 \in \mathbb{R}[X, Y]_1 \setminus \{0\}$. Then $g = \ell_0 h \in \operatorname{Ann}(A)_d$ is a nonzero product of $d$ real linear forms. Perturbing the roots of $g$ slightly within $\mathbb{RP}^1$ produces a sequence $g_\nu \to g$ of degree-$d$ binary forms with $d$ distinct real roots. Because contraction by a nonzero degree-$d$ binary form onto $\mathbb{R}$ is surjective, its kernel varies continuously in $\operatorname{Grass}(d, \operatorname{Sym}^d(\mathbb{R}^2))$, so $A \in \ker(g \lrcorner \cdot)$ is a limit of forms $A_\nu \in \ker(g_\nu \lrcorner \cdot)$, each of which is a real linear combination of the $d$ real $d$-th powers dual to the roots of $g_\nu$. Hence $\underline{R}_{s,\mathbb{R}}(A) \le d$.

Now let $F = \operatorname{Re}(\alpha(x+iy)^d)$ with $\alpha \in \mathbb{C}^\times$ and $d \ge 2$. Choosing $d - 1$ distinct real slopes gives $h(X, Y) = \prod_{k=1}^{d-1}(X - t_k Y)$ with $h(1, i) \ne 0$, and solving $\operatorname{Re}(\alpha \, (a + ib) h(1, i)) = 0$ for $(a, b) \in \mathbb{R}^2 \setminus \{(0,0)\}$ gives a real linear form $\ell_0 = a X + b Y$; perturbing one $t_k$ if $\ell_0$ collides with an $X - t_k Y$ makes $\ell_0 h$ have $d$ distinct real roots and annihilate $F$, proving $R_{s,\mathbb{R}}(F) \le d$ directly (verified explicitly for $d = 3, 4, 5, 6$ in `verify/verify.py`). Conversely, by [1, Lemma 9], $\underline{R}_{\mathbb{R}}(F) = \underline{R}_{s,\mathbb{R}}(F)$. If $\underline{R}_{\mathbb{R}}(F) = r \le d - 1$, the proof of [1, Lemma 9] produces a nonzero real-rooted binary form $g(X, Y) \in \operatorname{Ann}(F)_r$ of degree $r \le d - 1$; then $0 = g \lrcorner F = \frac{d!}{(d-r)!} \operatorname{Re}(\alpha \, g(1, i)(x+iy)^{d-r})$, which forces $g(1, i) = 0$ since $d - r \ge 1$, contradicting that $g$ is a nonzero product of real linear forms. Hence $R_{s,\mathbb{R}}(F) = \underline{R}_{s,\mathbb{R}}(F) = \underline{R}_{\mathbb{R}}(F) = d$.

(b\) Let $d \ge 4$ and let $T \in \operatorname{Sym}^d(\mathbb{R}^3)$ be concise with $h_2(T) \le 4$. As shown in Section 3.1, Macaulay's theorem rules out $h_2(T) \le 2$, so $h_2(T) \in \{3, 4\}$.

*Case $h_2(T) = 3$.* Here $J = \operatorname{Ann}(T)_2 \subset S_2$ has dimension $3$. First, $J$ has no common linear factor $L \in S_1 \setminus \{0\}$: otherwise $\dim J = 3 = \dim(L S_1)$ forces $J = L S_1$, so $X(L \lrcorner T) = Y(L \lrcorner T) = Z(L \lrcorner T) = 0$ in degree $d - 2 \ge 2$, giving $L \lrcorner T = 0$ by Euler's identity and contradicting concision. Second, $J$ contains two coprime real quadrics $Q_1, Q_2$: pick any nonzero $Q_1 \in J$; if $Q_1$ is irreducible over $\mathbb{C}$, any $Q_2 \in J \setminus \mathbb{R} Q_1$ is coprime to $Q_1$; if $Q_1 = L_1 L_2$ with real $L_1, L_2$, then $J \cap L_1 S_1$ and $J \cap L_2 S_1$ are proper subspaces of $J$, so $J \setminus (L_1 S_1 \cup L_2 S_1)$ contains a coprime $Q_2$; if $Q_1 = L_1 \overline{L_1}$ is a non-real conjugate pair, any real $Q_2 \in J$ divisible by $L_1$ is also divisible by $\overline{L_1}$ and hence a scalar multiple of $Q_1$, so any $Q_2 \in J \setminus \mathbb{R} Q_1$ is coprime to $Q_1$.

Let $Z = V(Q_1, Q_2) \subset \mathbb{P}^2$. Because $(Q_1, Q_2)$ is a regular sequence in $S$, it is already saturated ($I(Z) = (Q_1, Q_2)$) and $A_Z = S / (Q_1, Q_2)$ has Hilbert function $(1, 3, 4, 4, \dots)$. Pick $Q_3 \in J \setminus \langle Q_1, Q_2 \rangle$ and put $B = S / (Q_1, Q_2, Q_3)$ and $Z' = V(Q_1, Q_2, Q_3) \subsetneq Z$. Let $I(W) = (I(Z) : Q_3)$ be the saturated ideal of the residual subscheme $W \subseteq Z$, whose length satisfies $\operatorname{length}(W) = 4 - \operatorname{length}(Z')$ (as $\dim(R_Z / q_3 R_Z) = \dim \ker(\times q_3)$ on the $4$-dimensional algebra $R_Z$). The exact sequence
$$
0 \to (I(W) / I(Z))(-2) \to A_Z(-2) \xrightarrow{\times Q_3} A_Z \to B \to 0
$$
gives, for every $j \ge 2$, $\dim B_j = H_Z(j) - H_W(j - 2) = 4 - H_W(j - 2)$. For every $j \ge 4$, $j - 2 \ge 2$; since $W \subseteq Z$ and $H_Z(2) = 4$, we have $H_W(j - 2) = \operatorname{length}(W) = 4 - \operatorname{length}(Z')$ (if $\operatorname{length}(W) \le 3$, strict growth gives $H_W(2) = \operatorname{length}(W)$; if $\operatorname{length}(W) = 4$, then $W = Z$ gives $B_d = 0$, impossible since $T \ne 0$ and $(Q_1, Q_2, Q_3)_d \subseteq \operatorname{Ann}(T)_d$). Hence $\dim B_d = \operatorname{length}(Z') = H_{Z'}(d)$ for every $d \ge 4$. Since $(Q_1, Q_2, Q_3)_d \subseteq I(Z')_d$ and both have codimension $\operatorname{length}(Z')$ in $S_d$, we obtain $I(Z')_d = (Q_1, Q_2, Q_3)_d \subseteq \operatorname{Ann}(T)_d$, so $T \in \langle \nu_d(Z') \rangle$. Because $T$ is concise, $3 = h_1(T) \le H_{Z'}(1) \le \operatorname{length}(Z') \le 3$, so $\operatorname{length}(Z') = 3$ and $Z'$ is non-collinear.

- If $\operatorname{Supp}(Z') \subset \mathbb{RP}^2$, then $Z' \subset V(Q_1)$ is real-smoothable by Theorem 5 into $3$ distinct real points $Z'_\nu \subset \mathbb{RP}^2$; since $H_Y(d) = 3$ for every length-$3$ subscheme $Y$, $\langle \nu_d(Z'_\nu) \rangle \to \langle \nu_d(Z') \rangle \ni T$, giving $\underline{R}_{s,\mathbb{R}}(T) \le 3 \le d + 1$.
- If $\operatorname{Supp}(Z') \not\subset \mathbb{RP}^2$, then because $\operatorname{length}(Z') = 3$ is odd and $Z'$ is conjugation-invariant, $Z'$ consists of one real point $p_0$ and one simple conjugate pair $\{q, \bar{q}\}$ not collinear with $p_0$. Up to $\mathrm{GL}_3(\mathbb{R})$, $p_0 = [0:0:1]$ and $\{q, \bar{q}\} = \{[1:\pm i:0]\}$, so $T = c z^d + \operatorname{Re}(\alpha(x+iy)^d)$, which by part (a) has $R_{s,\mathbb{R}}(T) \le 1 + d$, hence $\underline{R}_{s,\mathbb{R}}(T) \le d + 1$.

*Case $h_2(T) = 4$, reducible pencil.* Suppose $J = \langle L M_1, L M_2 \rangle$ with linearly independent $M_1, M_2 \in S_1$ and $L \in S_1 \setminus \{0\}$. Then $L \lrcorner T \in \operatorname{Sym}^{d-1}(\mathbb{R}^3)$ is annihilated by two independent linear forms $M_1, M_2$, hence is a real $(d - 1)$-th power: $L \lrcorner T = c p^{d-1}$ for some $p \in \mathbb{R}[x, y, z]_1 \setminus \{0\}$ and $c \in \mathbb{R}^\times$ (as $L \lrcorner T \ne 0$ by concision). Choose real coordinates with $L = Z = \partial_z$.

- If $Z \lrcorner p \ne 0$ (rescale $p$ so $Z \lrcorner p = 1$), then $\partial_z(T - \frac{c}{d} p^d) = 0$, so $T = A(x, y) + \frac{c}{d} p^d$ for a real binary $d$-form $A(x, y)$. Part (a) gives $\underline{R}_{s,\mathbb{R}}(T) \le d + 1$.
- If $Z \lrcorner p = 0$, change variables in $(x, y)$ so $p = x$. Then $\partial_z T = c x^{d-1}$ integrates to $T = A(x, y) + c x^{d-1} z$. For every $\varepsilon \ne 0$, the exact limit
$$
T = \lim_{\varepsilon \to 0} \left( \left(A(x, y) - \frac{c}{d \varepsilon} x^d\right) + \frac{c}{d \varepsilon}(x + \varepsilon z)^d \right)
$$
writes $T$ as a limit of a real binary $d$-form plus one real $d$-th power, so part (a) again yields $\underline{R}_{s,\mathbb{R}}(T) \le d + 1$.

*Case $h_2(T) = 4$, Category I.* Suppose $J = \langle Q_1, Q_2 \rangle$ is coprime, defining a length-$4$ complete intersection $Z = V(Q_1, Q_2) \subset V(Q_1)$ with $\operatorname{Supp}(Z) \subset \mathbb{RP}^2$. Since $I(Z) = (Q_1, Q_2) \subseteq \operatorname{Ann}(T)$, we have $T \in \langle \nu_d(Z) \rangle$. By Theorem 5, $Z$ is real-smoothable in $\mathbb{P}^2$ by reduced $4$-point sets $Z_\nu \subset \mathbb{RP}^2$. Because $d \ge 4$, strict growth gives $H_Y(d) = 4$ for every length-$4$ subscheme $Y \subset \mathbb{P}^2$, so $\langle \nu_d(Z_\nu) \rangle \to \langle \nu_d(Z) \rangle \ni T$, proving $\underline{R}_{s,\mathbb{R}}(T) \le 4 \le d + 1$.\ $\square$

*Proof of Lemma 8.* Let $Z = V(Q_1, Q_2)$ be a real-defined length-$4$ complete intersection with $\operatorname{Supp}(Z) \not\subset \mathbb{RP}^2$ and $I(Z) = (Q_1, Q_2) \subseteq \operatorname{Ann}(T)$ where $h_2(T) = 4$. Note that no line $L \subset \mathbb{P}^2_{\mathbb{C}}$ can meet $Z$ in length $\ge 3$, for otherwise Bézout's theorem forces $L$ to divide both $Q_1$ and $Q_2$, contradicting coprimality. Because $Z$ is conjugation-invariant and contains at least one non-real point $q$, its complex support decomposes into either one conjugate pair plus a real length-$2$ subscheme, or two conjugate points with total length $4$:

1. *One simple conjugate pair $\{q, \bar{q}\}$ and a real-supported length-$2$ subscheme $Z_{\mathbb{R}}$.* Let $L = \overline{q \bar{q}}$ be the real line through $q$ and $\bar{q}$; choose real coordinates with $L = \{z = 0\}$ and $\{q, \bar{q}\} = \{[1 : \pm i : 0]\}$. No point of $Z_{\mathbb{R}}$ can lie on $L$ (else $\operatorname{length}(Z \cap L) \ge 3$), so $\operatorname{Supp}(Z_{\mathbb{R}}) \subset \{z \ne 0\}$.
   - *Subcase II.2a ($Z_{\mathbb{R}} = \{p_1, p_2\}$ distinct):* The real line $M = \overline{p_1 p_2}$ meets $L$ at a real point $r \in \mathbb{RP}^1 \subset L$. Rotating $(x, y)$ (which fixes $\{[1 : \pm i : 0]\}$ and acts transitively on $\mathbb{RP}^1 \subset L$) moves $r$ to $[1:0:0]$ so $M = \{y = 0\}$. Applying a real shear $x \mapsto x + a z$ (fixing $L$, $M$, and $q, \bar{q}$) moves $p_1$ to $[0:0:1]$, and scaling $z$ moves $p_2$ to $[1:0:1]$. Then $Z = \{[1:\pm i:0], [0:0:1], [1:0:1]\}$ has $J = I(Z)_2 = \langle YZ, X^2 + Y^2 - XZ \rangle$ and $T \in \langle \nu_d(Z) \rangle$ gives $T = \operatorname{Re}(\alpha_0(x+iy)^d) + c_1 z^d + c_2(x+z)^d$. Since $h_2(T) = 4$, none of $\alpha_0, c_1, c_2$ can vanish (otherwise $T$ is supported on a subscheme of length $\le 3$, forcing $h_2(T) \le 3$).
   - *Subcase II.2b ($Z_{\mathbb{R}}$ supported at one real point $p_1$):* Let $M$ be the unique real Zariski tangent line to the length-$2$ subscheme $Z_{\mathbb{R}}$ at $p_1$. As above, move $M \cap L$ to $[1:0:0]$ (so $M = \{y = 0\}$) and shear $p_1$ to $[0:0:1]$. Then $Z_{\mathbb{R}}$ has affine ideal $(Y, X^2)$ at $[0:0:1]$, giving $J = \langle YZ, X^2 + Y^2 \rangle$ and $T = \operatorname{Re}(\alpha_0(x+iy)^d) + c_1 z^d + c_2 x z^{d-1}$. Since $h_2(T) = 4$, we must have $\alpha_0 \in \mathbb{C}^\times$ and $c_2 \in \mathbb{R}^\times$.
2. *No real points in $\operatorname{Supp}(Z)$.*
   - *Subcase II.3a (two distinct conjugate pairs $\{q_1, \bar{q}_1, q_2, \bar{q}_2\}$):* The two real lines $L_1 = \overline{q_1 \bar{q}_1}$ and $L_2 = \overline{q_2 \bar{q}_2}$ are distinct (else $\operatorname{length}(Z \cap L_1) = 4$) and meet at a real point $p_0 \in \mathbb{RP}^2$. Place $p_0 = [1:0:0]$, $L_1 = \{z = 0\}$, and $L_2 = \{y = 0\}$. On $L_1$, $q_1 = [a + ib : 1 : 0]$ ($b \ne 0$); apply $x \mapsto x - ay$ and scale $y \mapsto by$ to make $\{q_1, \bar{q}_1\} = \{[1:\pm i:0]\}$. On $L_2$, $q_2 = [c + ie : 0 : 1]$ ($e \ne 0$); apply $x \mapsto x - cz$ and scale $z \mapsto ez$ (which fixes $p_0, L_1, L_2$ and fixes $[1:\pm i:0]$ pointwise since $z = 0$ there) to make $\{q_2, \bar{q}_2\} = \{[1:0:\pm i]\}$. Then $J = \langle YZ, X^2 + Y^2 + Z^2 \rangle$ and $T = \operatorname{Re}(\alpha_0(x+iy)^d) + \operatorname{Re}(\beta_0(x+iz)^d)$ with $\alpha_0, \beta_0 \in \mathbb{C}^\times$.
   - *Subcase II.3b (one conjugate pair $\{q, \bar{q}\}$, each component of length $2$):* Place $L = \overline{q \bar{q}} = \{z = 0\}$ with $\{q, \bar{q}\} = \{[1:\pm i:0]\}$. Let $T_q$ be the unique Zariski tangent line to the length-$2$ component $Z_q$ at $q$, and $T_{\bar{q}} = \overline{T_q}$. We cannot have $T_q = L$ (else $T_{\bar{q}} = L$ and $\operatorname{length}(Z \cap L) = 4$); similarly $\bar{q} \notin T_q$. Hence $T_q \ne T_{\bar{q}}$ meet at a unique conjugation-invariant, hence real, point $r \notin L$. Applying a real shear fixing $L$ pointwise moves $r$ to $[0:0:1]$, making $T_q = \{x + iy = 0\}$ (the line through $q = [1:i:0]$ and $[0:0:1]$) and $T_{\bar{q}} = \{x - iy = 0\}$. Thus $Z = V(Z^2, X^2 + Y^2)$, $J = \langle Z^2, X^2 + Y^2 \rangle$, and $T = \operatorname{Re}(\alpha_0(x+iy)^d + \beta_0(x+iy)^{d-1} z)$ with $\beta_0 \in \mathbb{C}^\times$ (by concision). Rotating $(x, y)$ and scaling $z$ fixes $J$ and normalizes $\beta_0 = 1$.\ $\square$

## 3.6 Proof of Lemmas 9–10 and Propositions 11–13 (Category II lower bounds)

*Proof of Lemma 9.* Let $k \ge 3$, $\gamma \in \mathbb{C}^\times$, $c \in \mathbb{R}^\times$, and $F = \operatorname{Re}(\gamma(x+iy)^k) + c z^k$. Suppose for contradiction that $\underline{R}_{\mathbb{R}}(F) \le k$. By [1, Theorem 1 over $\mathbb{R}$], $\underline{R}_{\mathbb{R}}(F) \le k$ implies $\underline{R}_{s,\mathbb{R}}(F) \le k$. Thus there exists a sequence of real-weighted sums $F_\nu = \sum_{j=1}^k \lambda_{j,\nu} L_{j,\nu}^k \to F$; padding with extra distinct real points if needed, let $X_\nu \subset \mathbb{RP}^2$ be a reduced length-$k$ real subscheme with $F_\nu \in \langle \nu_k(X_\nu) \rangle$. By compactness of $\operatorname{Hilb}_k(\mathbb{P}^2)(\mathbb{R})$ and Hilbert–Chow continuity, pass to a subsequence $X_\nu \to X \in \operatorname{Hilb}_k(\mathbb{P}^2)(\mathbb{R})$ with $\operatorname{Supp}(X) \subset \mathbb{RP}^2$. By strict growth of the Hilbert function of any length-$k$ subscheme $Y \subset \mathbb{P}^2$, $H_Y(k - 1) = H_Y(k) = k$, so $Y \mapsto \langle \nu_k(Y) \rangle \in \operatorname{Grass}(k, \operatorname{Sym}^k(\mathbb{R}^3))$ is regular and $F \in \langle \nu_k(X) \rangle$, i.e., $I(X)_j \subseteq \operatorname{Ann}(F)_j$ for every $j \le k$.

We claim that $p_0 = [0:0:1] \in \operatorname{Supp}(X)$. Suppose $p_0 \notin \operatorname{Supp}(X)$, and form the disjoint union $X' = X \sqcup \{p_0\}$ of length $k + 1$. Because $Z \lrcorner F = k c z^{k-1} \in \langle \nu_{k-1}(X) \rangle$, every $g \in I(X)_{k-1}$ satisfies $g(p_0) = 0$, so $I(X')_{k-1} = I(X)_{k-1}$ and $H_{X'}(k - 1) = H_X(k - 1) = k < k + 1 = \operatorname{length}(X')$. Since $k \ge 3$ implies $k + 1 \le 2(k - 1) + 1$, [1, Lemma 7 with $m = k - 1$] yields a line $L = V(\ell_0)$ meeting $X'$ in length at least $(k - 1) + 2 = k + 1$, so $X \subset X' \subset L$. Hence $\ell_0 \in I(X)_1 \subseteq \operatorname{Ann}(F)_1$, contradicting concision of $F$.

Thus $p_0 \in \operatorname{Supp}(X)$. Decompose $X = X_0 \sqcup \bigsqcup_{q \in \operatorname{Supp}(X) \setminus \{p_0\}} X_q$, where $X_0$ is the primary component at $p_0$ of length $s \ge 1$ and each $X_q$ is supported at a real point $q = [a_q : b_q : c_q] \in \mathbb{RP}^2 \setminus \{p_0\}$ of length $m_q \ge 1$, with $\sum_q m_q = k - s$. In any local Artinian ring $(A, \mathfrak{m})$ of vector-space dimension $t$, Nakayama's lemma forces the chain $A \supset \mathfrak{m} \supset \mathfrak{m}^2 \supset \cdots$ to stabilize at $0$ in at most $t$ steps, hence $\mathfrak{m}^t = 0$.

- At $p_0$, $\mathfrak{m}_{p_0} = (X, Y)$, so $(X, Y)^s \subseteq I(X_0)$. If $s = k$, then $(X, Y)^k \subseteq I(X)_k \subseteq \operatorname{Ann}(F)_k$, killing $\operatorname{Re}(\gamma(x+iy)^k)$ identically and contradicting $\gamma \ne 0$.
- If $1 \le s \le k - 1$, then for each $q \in \operatorname{Supp}(X) \setminus \{p_0\}$ we have $(a_q, b_q) \ne (0, 0)$, so the nonzero real binary linear form $\ell_q(X, Y) = b_q X - a_q Y$ lies in $\mathfrak{m}_q$, whence $\ell_q^{m_q} \in I(X_q)$. Set
$$
G(X, Y) = X^{\max(0, 2s - k)} \prod_{q \in \operatorname{Supp}(X) \setminus \{p_0\}} \ell_q(X, Y)^{m_q} \in \mathbb{R}[X, Y]_m, \qquad m = \max(s, k - s) \le k - 1.
$$
Since $m \ge s$, we have $G \in (X, Y)^m \subseteq (X, Y)^s \subseteq I(X_0)$, and since $\ell_q^{m_q} \mid G$ for every $q$, we have $G \in I(X_q)$ as well. Thus $G \in I(X)_m \subseteq \operatorname{Ann}(F)_m$. Because $m \ge 1$ and $G$ is independent of $Z$, we get $0 = G \lrcorner F = \frac{k!}{(k-m)!} \operatorname{Re}(\gamma \, G(1, i)(x+iy)^{k-m})$. Since $k - m \ge 1$ and $\gamma \ne 0$, this forces $G(1, i) = 0$, impossible for a nonzero product of real binary linear forms.

Therefore $\underline{R}_{\mathbb{R}}(F) \ge k + 1$.\ $\square$

*Second proof for $k = 3$, without [1].* Identify linear forms with vectors and cubics with symmetric tensors, so that $(a x + b y + c z)^3$ corresponds to $(a, b, c)^{\otimes 3}$. With $\ell = (1, i, 0)$, $\overline{\ell} = (1, -i, 0)$ and $e_3 = (0, 0, 1)$,
$$
F = \tfrac{\gamma}{2}\, \ell^{\otimes 3} + \tfrac{\overline{\gamma}}{2}\, \overline{\ell}^{\otimes 3} + c\, e_3^{\otimes 3},
$$
with $\ell, \overline{\ell}, e_3$ linearly independent and all three weights nonzero. For a tensor $S \in \mathbb{K}^3 \otimes \mathbb{K}^3 \otimes \mathbb{K}^3$ and $g \in (\mathbb{K}^3)^*$ let $S_g$ be the $3 \times 3$ matrix obtained by contracting the third slot with $g$; if $S = \sum_{s=1}^3 a_s \otimes b_s \otimes c_s$, then $S_g = A \operatorname{diag}(g(c_s)) B^{\mathsf T}$, where $A$ and $B$ have columns $a_s$ and $b_s$. Take $g = (0, 1, 0)$ and $h = (1, 0, 1)$. Then $F_h = A_0 \operatorname{diag}(\tfrac{\gamma}{2}, \tfrac{\overline{\gamma}}{2}, c) A_0^{\mathsf T}$ with $A_0 = (\ell \,|\, \overline{\ell} \,|\, e_3)$ is invertible, and
$$
N := F_g F_h^{-1} = A_0 \operatorname{diag}\Big(\frac{g(\ell)}{h(\ell)}, \frac{g(\overline{\ell})}{h(\overline{\ell})}, \frac{g(e_3)}{h(e_3)}\Big) A_0^{-1} = A_0 \operatorname{diag}(i, -i, 0) A_0^{-1},
$$
whose characteristic polynomial is $t^3 + t$. Suppose $\underline{R}_{\mathbb{R}}(F) \le 3$, and let $T_\nu \to F$ with $T_\nu = \sum_{s=1}^3 a_s^{(\nu)} \otimes b_s^{(\nu)} \otimes c_s^{(\nu)}$ real (zero terms allowed). For large $\nu$, $(T_\nu)_h \to F_h$ is invertible, so $A_\nu$, $B_\nu$ are invertible and $h(c_s^{(\nu)}) \ne 0$ for all $s$; hence $N_\nu := (T_\nu)_g (T_\nu)_h^{-1} = A_\nu \operatorname{diag}\big(g(c_s^{(\nu)}) / h(c_s^{(\nu)})\big) A_\nu^{-1}$ is a real matrix with three real eigenvalues. As $\nu \to \infty$, $N_\nu \to N$, so the characteristic polynomials of $N_\nu$, which are monic real cubics with only real roots, converge to $t^3 + t$. The roots of these cubics are bounded, so along a subsequence they converge to real numbers $\lambda_1, \lambda_2, \lambda_3$ with $t^3 + t = \prod_s (t - \lambda_s)$, which is impossible because $t^3 + t$ has the non-real roots $\pm i$. Hence $\underline{R}_{\mathbb{R}}(F) \ge 4$. This proof uses neither [1] nor the Hilbert-scheme argument above; the value of the characteristic polynomial for $\gamma = c = 1$ is checked in `verify/stress.py` (check 2c).\ $\square$

*Proof of Lemma 10.*
(a) Every step is formally verified in Lean 4 (`RealBorderComonCore.koszulM9_rankOne_rank_le_two`, `aronholdM8_rankOne_rank_le_two`, `aronholdM8_det_eq_zero_of_rank_le_three`, and `not_borderRankLe3_of_aronhold_det_ne_zero`). Briefly, for $T = u \otimes v \otimes w$, the $9 \times 9$ Koszul matrix factors as $K(u \otimes v \otimes w)_{(i,a),(j,b)} = [u]_\times(i, j) \, v_a w_b$, where the cross-product matrix $[u]_\times$ has image orthogonal to $u$, hence rank at most $2$ over any field $\mathbb{K}$. Thus $\operatorname{rank} M_8(u \otimes v \otimes w) \le \operatorname{rank} K(u \otimes v \otimes w) \le 2$. By subadditivity of rank, any sum $T = \sum_{s=1}^3 u_s \otimes v_s \otimes w_s$ satisfies $\operatorname{rank} M_8(T) \le 6 < 8$, hence $\det M_8(T) = 0$. Over $\mathbb{R}$, $T \mapsto \det M_8(T)$ is continuous, so $\det M_8(T) = 0$ on the Euclidean closure $\{T : \underline{R}_{\mathbb{R}}(T) \le 3\}$.

(b\) For any symmetric tensor $T$, $K(T)_{(j,b),(i,a)} = -K(T)_{(i,a),(j,b)}$ by antisymmetry of $\varepsilon_{ijk}$ and symmetry of $T$, so $M_8(T) = B^T K(T) B$ is skew-symmetric (`RealBorderComonCore.aronholdM8_skew`). On each of the four contraction cubic families, the exact polynomial Pfaffians $\operatorname{Pf}(M_8(T))$ are verified symbolically in `verify/verify.py`, and the exact integer adjugate identities $M_8(6T) N = c I_8$ (which immediately yield $\det M_8(6T) \ne 0$ whenever $c \ne 0$) are formally verified in Lean 4 (`aronhold_mul_adjII3a`, `aronhold_mul_adjII3b`, `aronhold_mul_adjII2a`, `aronhold_mul_adjII2b` and the four corollaries `aronhold_*_borderRank_gt_three`).\ $\square$

*Remark 1 (Cubic Hessian real-splitting and Banchi's Table 1).* For the boundary contractions of II.2a and II.2b where $\det M_8(\alpha \lrcorner T) = 0$, Proposition 11 below relies on Lemma 9 at $k = 3$, whose second proof does not use [1]; so Proposition 11 does not depend on [1]. As a further elementary check (verified symbolically in `verify/verify.py` and in Lean via `sum_sq_not_real_product` and `cubic_x_mul_sum_sq_not_real_split`), every concise real-supported length-$3$ ternary cubic has Hessian determinant splitting into three real linear forms ($216 c_1 c_2 c_3 x y z$, $-24 c_1 c_3^2 x y^2$, or $-8 z^3$), whereas $F = \operatorname{Re}((u+iv)(x+iy)^3) + c_1 z^3$ has $\det \operatorname{Hess}(F) = -216 c_1 (u^2 + v^2) z (x^2 + y^2)$ (and $F = \operatorname{Re}((u+iv)(x+iy)^3) + c_2(x+z)^3$ restricts on $z = 0$ to $-216 c_2 (u^2+v^2) x (x^2+y^2)$), which cannot factor into real linear forms. Note that for $u = 1, v = 0, c_1 = 1$, $F = x^3 - 3 x y^2 + z^3$ is $\mathrm{GL}_3(\mathbb{R})$-equivalent to the imaginary Fermat cubic $x^3 + y^3 + z^3 + 6 x y z$ (row 10 of Table 1 in Banchi arXiv:1409.8447v2), which has $\operatorname{Pf}(M_8) = 0$ (complex rank and border rank $3$, since $x^3 + y^3 + z^3 + 6xyz = \frac{1}{3}\sum_{j=0}^{2}(x + \omega^j y + \omega^{2j} z)^3$ with $\omega = e^{2\pi i/3}$: one real cube and one conjugate pair) yet real border rank $\underline{R}_{\mathbb{R}}(F) = 4$ by Lemma 9 at $k = 3$ (second proof, which does not use [1]) and Lemma 2. Indeed, with $u = x + y + z$ and $a + ib = x + \omega y + \omega^2 z$ ($a, b$ real, independent of $u$), $x^3 + y^3 + z^3 + 6xyz = \frac{1}{3}u^3 + \frac{2}{3}\operatorname{Re}((a + ib)^3)$, which is of the form in Lemma 9. The real border-rank column of row 10 in Banchi's Table 1 prints $3$, the complex border rank of the same complex orbit (row 6 of Banchi's Table 2). We therefore cite Banchi arXiv:1409.8447v2 only for Theorem 2.1 (general real rank $4$). Seigal's proof of arXiv:1801.05377v1, Proposition 4.6, reads this table entry; see Section 1.

*Proof of Proposition 11.* Let $T \in \operatorname{Sym}^4(\mathbb{R}^3)$ belong to II.2a, II.2b, or II.3a, and suppose for contradiction that $\underline{R}_{\mathbb{R}}(T) \le 5$, with approaching real sums $T_\nu = \sum_{k=1}^5 \bigotimes_{m=1}^4 u_{k,m}^{(\nu)} \to T$. For each slot $m \in \{1, 2, 3, 4\}$ and each unordered pair $P = \{k_1, k_2\} \subset \{1, 2, 3, 4, 5\}$, pick a unit real functional $\alpha_\nu(m, P) \in (\mathbb{R}^3)^*$ killing both $u_{k_1, m}^{(\nu)}$ and $u_{k_2, m}^{(\nu)}$. Passing to a simultaneous convergent subsequence across all $4 \times \binom{5}{2} = 40$ pairs $(m, P)$, let $\alpha(m, P) = \lim_{\nu \to \infty} \alpha_\nu(m, P) \in S^2$. Contracting slot $m$ by $\alpha_\nu(m, P)$ kills the $k_1$-th and $k_2$-th terms of $T_\nu$, leaving at most $3$ terms converging to $\alpha(m, P) \lrcorner T$; hence $\underline{R}_{\mathbb{R}}(\alpha(m, P) \lrcorner T) \le 3$.

Write $\alpha = \alpha(m, P) = p X + q Y + r Z$ ($p^2 + q^2 + r^2 = 1$). We show in all three families that $\alpha \in \{\pm Y, \pm Z\}$:

- **II.3a:** $\alpha \lrcorner T = \operatorname{Re}(4\alpha_0(p+iq)(x+iy)^3) + \operatorname{Re}(4\beta_0(p+ir)(x+iz)^3)$. By Lemma 10(a)–(b) (`aronhold_II3a_borderRank_gt_three`), $\underline{R}_{\mathbb{R}}(\alpha \lrcorner T) \le 3$ forces $(p^2 + q^2)(p^2 + r^2) = 0$, so either $p = q = 0$ ($\alpha = \pm Z$) or $p = r = 0$ ($\alpha = \pm Y$).
- **II.2a:** $\alpha \lrcorner T = \operatorname{Re}(4\alpha_0(p+iq)(x+iy)^3) + 4 c_1 r z^3 + 4 c_2 (p + r)(x + z)^3$. By Lemma 10(a)–(b) (`aronhold_II2a_borderRank_gt_three`), $\underline{R}_{\mathbb{R}}(\alpha \lrcorner T) \le 3$ forces $r(p + r)(p^2 + q^2) = 0$. If $p = q = 0$, then $\alpha = \pm Z$. If $r = 0$ and $p = 0$, then $\alpha = \pm Y$. If $r = 0$ and $p \ne 0$, then $\alpha \lrcorner T = \operatorname{Re}(4\alpha_0(p+iq)(x+iy)^3) + 4 c_2 p (x + z)^3$, which (setting $z' = x + z$) has $\underline{R}_{\mathbb{R}}(\alpha \lrcorner T) \ge 4$ by Lemma 9 at $k = 3$, contradiction. If $p + r = 0$ and $r \ne 0$, then $\alpha \lrcorner T = \operatorname{Re}(4\alpha_0(p+iq)(x+iy)^3) + 4 c_1 r z^3$, which also has $\underline{R}_{\mathbb{R}}(\alpha \lrcorner T) \ge 4$ by Lemma 9 at $k = 3$, contradiction. Hence $\alpha \in \{\pm Y, \pm Z\}$.
- **II.2b:** $\alpha \lrcorner T = \operatorname{Re}(4\alpha_0(p+iq)(x+iy)^3) + (4 c_1 r + c_2 p) z^3 + 3 c_2 r x z^2$. By Lemma 10(a)–(b) (`aronhold_II2b_borderRank_gt_three`), $\underline{R}_{\mathbb{R}}(\alpha \lrcorner T) \le 3$ forces $r^2(p^2 + q^2) = 0$. If $p = q = 0$, $\alpha = \pm Z$. If $r = 0$ and $p = 0$, $\alpha = \pm Y$. If $r = 0$ and $p \ne 0$, then $\alpha \lrcorner T = \operatorname{Re}(4\alpha_0(p+iq)(x+iy)^3) + c_2 p z^3$, which has $\underline{R}_{\mathbb{R}}(\alpha \lrcorner T) \ge 4$ by Lemma 9 at $k = 3$, contradiction. Hence $\alpha \in \{\pm Y, \pm Z\}$.

Thus every $\alpha(m, P)$ defines a two-valued color $c(m, P) \in \{Y, Z\}$. Now take any two distinct slots $m_1 \ne m_2 \in \{1, 2, 3, 4\}$ and any two disjoint pairs $P, Q \subset \{1, 2, 3, 4, 5\}$ ($P \cap Q = \emptyset$). Simultaneously contracting slot $m_1$ by $\alpha_\nu(m_1, P)$ and slot $m_2$ by $\alpha_\nu(m_2, Q)$ kills the four distinct terms indexed by $P \cup Q$ in $T_\nu$, leaving at most $5 - 4 = 1$ term converging to $(\alpha(m_1, P) \alpha(m_2, Q)) \lrcorner T$. Therefore
$$
\operatorname{rank}\big((\alpha(m_1, P) \alpha(m_2, Q)) \lrcorner T\big) \le 1.
$$
However, direct computation (verified symbolically in `verify/verify.py`) shows that in all three families II.2a, II.2b, II.3a, BOTH $Y^2 \lrcorner T$ and $Z^2 \lrcorner T$ are quadratic forms of matrix rank $2$:

- In all three families, $Y^2 \lrcorner T = -12 \operatorname{Re}(\alpha_0(x+iy)^2)$ has $2 \times 2$ Hessian determinant $-576 |\alpha_0|^2 \ne 0$.
- For II.2a, $Z^2 \lrcorner T = 12 c_1 z^2 + 12 c_2 (x+z)^2$ has $2 \times 2$ Hessian determinant $576 c_1 c_2 \ne 0$.
- For II.2b, $Z^2 \lrcorner T = 12 c_1 z^2 + 6 c_2 x z$ has $2 \times 2$ Hessian determinant $-36 c_2^2 \ne 0$.
- For II.3a, $Z^2 \lrcorner T = -12 \operatorname{Re}(\beta_0(x+iz)^2)$ has $2 \times 2$ Hessian determinant $-576 |\beta_0|^2 \ne 0$.

Consequently $c(m_1, P) \ne c(m_2, Q)$ for all $m_1 \ne m_2 \in \{1, 2, 3, 4\}$ and all disjoint pairs $P \perp Q$ in $\{1, 2, 3, 4, 5\}$. Comparing slots $1, 2, 3$ gives a contradiction via the Petersen graph $KG(5, 2)$ (formally verified in `RealBorderComonCore.two_slot_petersen_obstruction` and `petersen_not_two_colorable`): for every pair $P$, pick any disjoint pair $Q$; then $c(1, P) \ne c(3, Q)$ and $c(2, P) \ne c(3, Q)$ in a $2$-element set force $c(1, P) = c(2, P)$, whence $c(1, P) = c(2, P) \ne c(1, Q)$ for every edge $P \perp Q$ of $KG(5, 2)$. Thus $P \mapsto c(1, P)$ would be a proper $2$-coloring of $KG(5, 2)$, impossible because $KG(5, 2)$ contains the $5$-cycle $\{1,2\} \perp \{3,4\} \perp \{1,5\} \perp \{2,3\} \perp \{4,5\} \perp \{1,2\}$. Hence $\underline{R}_{\mathbb{R}}(T) \ge 6$.\ $\square$

*Proof of Proposition 12.* Let $T = \operatorname{Re}(\alpha_0(x+iy)^4 + (x+iy)^3 z)$ be a normalized quartic in family II.3b, and suppose for contradiction $\underline{R}_{\mathbb{R}}(T) \le 5$. Take an approaching sequence $T_\nu = \sum_{k=1}^5 \bigotimes_{m=1}^4 u_{k,m}^{(\nu)} \to T$ (after arbitrarily small real perturbations so that the $5$ product points in $(\mathbb{RP}^2)^4$ are distinct and their partial spans on every $2$-slot pair and on all $4$ slots have dimension $5$). Pass to a subsequence where every line $[u_{k,m}^{(\nu)}] \to p_{k,m} \in \mathbb{RP}^2$, the Grassmannians $U^{(\nu)} \to U$ and $D_{ij}^{(\nu)} \to D_{ij}$ ($1 \le i < j \le 4$) converge, and the reduced $5$-point set $X_\nu \subset (\mathbb{RP}^2)^4$ converges in $\operatorname{Hilb}_5((\mathbb{P}^2)^4)$ to a real-defined length-$5$ subscheme $X$ supported on $\{(p_{k,1}, p_{k,2}, p_{k,3}, p_{k,4})\}_{k=1}^5$.

For any slot $m$ and any pair $\{k_1, k_2\} \subset \{1, \dots, 5\}$, a unit $2$-term killer $\alpha_\nu \to \alpha = p X + q Y + r Z$ satisfies $\underline{R}_{\mathbb{R}}(\alpha \lrcorner T) \le 3$, where
$$
\alpha \lrcorner T = \operatorname{Re}\big((4\alpha_0(p+iq) + r)(x+iy)^3 + 3(p+iq)(x+iy)^2 z\big).
$$
By Lemma 10(a)–(b) (`aronhold_II3b_borderRank_gt_three`), $\underline{R}_{\mathbb{R}}(\alpha \lrcorner T) \le 3$ forces $p^2 + q^2 = 0$, i.e., $\alpha = \pm Z$. Because every $p_{k,m}$ is annihilated by such a limiting killer, $p_{k,m} \in \{z = 0\} \cong \mathbb{RP}^1$ for all $k \in \{1, \dots, 5\}$ and $m \in \{1, 2, 3, 4\}$. Thus $\operatorname{Supp}(X) \subset \{z_1 = z_2 = z_3 = z_4 = 0\} \cong (\mathbb{RP}^1)^4$.

For each pair $1 \le i < j \le 4$, the $5$-dimensional space $D_{ij} \subset \mathbb{R}^3 \otimes \mathbb{R}^3$ contains the $4$-dimensional image $W = \operatorname{im} \mathrm{Cat}_{2,2}(T) = \operatorname{span}(x^2 - y^2, xy, xz, yz) \subset \operatorname{Sym}^2(\mathbb{R}^3)$. Therefore $H_{ij} := D_{ij}^\perp$ is a $4$-dimensional subspace of the $5$-dimensional orthogonal complement (verified in `verify/verify.py`):
$$
W^\perp = \operatorname{span}\big(X_i Y_j - Y_i X_j, \; X_i Z_j - Z_i X_j, \; Y_i Z_j - Z_i Y_j, \; X_i X_j + Y_i Y_j, \; Z_i Z_j\big).
$$
Every form in $H_{ij}$ vanishes on $D_{ij}$, hence vanishes scheme-theoretically on $X$. Let $K = \operatorname{span}(X_i Z_j - Z_i X_j, Y_i Z_j - Z_i Y_j, Z_i Z_j)$ ($\dim K = 3$) and let $\pi : W^\perp \to \mathbb{R}^2$ project onto the coordinates of $(X_i Y_j - Y_i X_j, X_i X_j + Y_i Y_j)$. Since $\dim H_{ij} = 4$, $\dim \pi(H_{ij}) \in \{1, 2\}$. If $\dim \pi(H_{ij}) = 2$, then $H_{ij}$ contains elements $(X_i Y_j - Y_i X_j) + \kappa_1$ and $(X_i X_j + Y_i Y_j) + \kappa_2$ with $\kappa_1, \kappa_2 \in K$; evaluating at any point $q \in \operatorname{Supp}(X) \subset \{z_i = z_j = 0\}$ kills $\kappa_1, \kappa_2$ and forces both $X_i Y_j - Y_i X_j = 0$ and $X_i X_j + Y_i Y_j = 0$ at $q$, contradicting the Brahmagupta–Fibonacci identity (`RealBorderComonCore.ii3b_brahmagupta_no_real_zero`):
$$
(X_i Y_j - Y_i X_j)^2 + (X_i X_j + Y_i Y_j)^2 = (X_i^2 + Y_i^2)(X_j^2 + Y_j^2) > 0 \quad \text{on } \mathbb{RP}^1 \times \mathbb{RP}^1.
$$
Hence $\dim \pi(H_{ij}) = 1$ and $K \subset H_{ij}$ for every pair $(i, j)$, so there exists a unique angle $\theta_{ij} \in [0, \pi)$ such that
$$
H_{ij} = \operatorname{span}\big(X_i Z_j - Z_i X_j, \; Y_i Z_j - Z_i Y_j, \; Z_i Z_j, \; \cos\theta_{ij}(X_i Y_j - Y_i X_j) + \sin\theta_{ij}(X_i X_j + Y_i Y_j)\big).
$$

- **Case A ($\sin\theta_{ij} = 0$ for all $1 \le i < j \le 4$).** Then every $2 \times 2$ antisymmetry equation $X_i Y_j - Y_i X_j, X_i Z_j - Z_i X_j, Y_i Z_j - Z_i Y_j$ and $Z_i Z_j$ vanishes scheme-theoretically on $X$, so $X \subset \Delta \cap V(Z^2) \subset \mathbb{P}^2$ is a real-defined length-$5$ subscheme inside the double line $V(Z^2)$ with $\operatorname{Supp}(X) \subset \{Z = 0\}$. By strict growth, $H_X(4) = 5 = \dim U$, whence $U = \langle \nu_4(X) \rangle \ni T$ and $I(X)_j \subseteq \operatorname{Ann}(T)_j$ for all $j \le 4$. Because $Z^2 = 0$ on $\mathcal{O}_X$, multiplication by $Z$ on $\mathcal{O}_X$ satisfies $\operatorname{im}(\times Z) \subseteq \ker(\times Z)$. Let $X' = (X : Z) \subset \{Z = 0\} \cong \mathbb{P}^1$ be the residual subscheme, whose coordinate algebra is $\mathcal{O}_X / (0 : Z) \cong \operatorname{im}(\times Z)$; by rank-nullity, $2 \operatorname{length}(X') = 2 \dim \operatorname{im}(\times Z) \le \dim \operatorname{im}(\times Z) + \dim \ker(\times Z) = \operatorname{length}(X) = 5$, so $b := \operatorname{length}(X') \le 2$. Since $X' \subset \{Z = 0\}$ is real-defined and supported on $\mathbb{RP}^1$, it is defined on $\{Z = 0\}$ by a nonzero real-rooted binary form $g(X, Y) \in \mathbb{R}[X, Y]_b$ ($b \le 2$). Then $Z \cdot g(X, Y) \in I(X)_{b+1} \subseteq \operatorname{Ann}(T)_{b+1}$, giving
$$
\begin{aligned}
0 = (Z \cdot g(X, Y)) \lrcorner T &= g(X, Y) \lrcorner (Z \lrcorner T) = g(X, Y) \lrcorner \operatorname{Re}((x+iy)^3) \\
&= \frac{6}{(3-b)!}\operatorname{Re}\big(g(1, i)(x+iy)^{3-b}\big).
\end{aligned}
$$
Since $3 - b \ge 1$, this forces $g(1, i) = 0$, impossible for a nonzero real-rooted binary form.

- **Case B ($\sin\theta_{ij} \ne 0$ for some pair, without loss of generality $\sin\theta_{12} \ne 0$).** Take any point $q = (p_1, p_2, p_3, p_4) \in \operatorname{Supp}(X) \subset (\mathbb{RP}^1)^4$. Because $\cos\theta_{12}(X_1 Y_2 - Y_1 X_2) + \sin\theta_{12}(X_1 X_2 + Y_1 Y_2)$ vanishes at $q$ and $\sin\theta_{12} \ne 0$, we have $p_2 = R_{\theta_{12}}(p_1) \ne p_1$ in $\mathbb{RP}^1$, so $X_1 Y_2 - Y_1 X_2$ does not vanish at $q$ and is therefore a unit in the local Artinian ring $\mathcal{O}_{X,q}$. Because $X_1 Z_2 - Z_1 X_2 = 0$ and $Y_1 Z_2 - Z_1 Y_2 = 0$ in $\mathcal{O}_{X,q}$, the elimination identity formally verified in `RealBorderComonCore.ii3b_scheme_elimination`,
$$
(X_1 Y_2 - Y_1 X_2) Z_1 = Y_1(X_1 Z_2 - Z_1 X_2) - X_1(Y_1 Z_2 - Z_1 Y_2) = 0, \qquad (X_1 Y_2 - Y_1 X_2) Z_2 = 0,
$$
forces $Z_1 = Z_2 = 0$ in $\mathcal{O}_{X,q}$. For each slot $m \in \{3, 4\}$, since $p_1 \ne p_2$, we have $p_m \ne p_1$ or $p_m \ne p_2$, so applying the same identity to $H_{1m}$ or $H_{2m}$ forces $Z_m = 0$ in $\mathcal{O}_{X,q}$. Because this holds at every $q \in \operatorname{Supp}(X)$, we have $Z_1 = Z_2 = Z_3 = Z_4 = 0$ scheme-theoretically on $X$. Inside $(\mathbb{P}^1)^4 = V(Z_1, Z_2, Z_3, Z_4)$, the three bilinear equations $\cos\theta_{1m}(X_1 Y_m - Y_1 X_m) + \sin\theta_{1m}(X_1 X_m + Y_1 Y_m) = 0$ ($m = 2, 3, 4$) cut out scheme-theoretically the graph $C \cong \mathbb{P}^1$ of the rotation map $p \mapsto (p, R_{\theta_{12}}(p), R_{\theta_{13}}(p), R_{\theta_{14}}(p))$. Thus $X$ is a length-$5$ subscheme of $C \cong \mathbb{P}^1$. Restricting $\mathcal{O}_{(\mathbb{P}^2)^4}(1, 1, 1, 1)$ to $C$ gives $\mathcal{O}_{\mathbb{P}^1}(4)$, and multilinear pullbacks span $H^0(\mathbb{P}^1, \mathcal{O}_{\mathbb{P}^1}(4)) \cong \mathbb{R}^5$ because each $R_{\theta_{1m}}$ is an invertible linear map on $\operatorname{span}(X, Y)$. Since a degree-$4$ form on $\mathbb{P}^1$ vanishing on a length-$5$ divisor vanishes identically, $H_X(1, 1, 1, 1) = 5 = \dim U$, whence $U = \langle X \rangle_{(1,1,1,1)} \ni T$. Because $Z_1$ vanishes scheme-theoretically on $X$, every tensor in $U$ is annihilated by $Z_1$, forcing $Z \lrcorner T = 0$, contradicting $Z \lrcorner T = \operatorname{Re}((x+iy)^3) \ne 0$.

In both cases we reach a contradiction, so $\underline{R}_{\mathbb{R}}(T) \ge 6$.\ $\square$

*Proof of Proposition 13.* We proceed by induction on $d \ge 4$. The base case $d = 4$ is Propositions 11 and 12. Let $d \ge 5$, assume the statement holds in degree $d - 1$, let $T \in \operatorname{Sym}^d(\mathbb{R}^3)$ belong to one of II.2a, II.2b, II.3a, II.3b, and suppose for contradiction that $\underline{R}_{\mathbb{R}}(T) \le d + 1$, with approaching real sums $T_\nu = \sum_{k=1}^{d+1} \bigotimes_{m=1}^d u_{k,m}^{(\nu)} \to T$. Pass to a subsequence where $[u_{k,m}^{(\nu)}] \to p_{k,m} \in \mathbb{RP}^2$ for all $k \in \{1, \dots, d + 1\}$ and $m \in \{1, \dots, d\}$. For any fixed $(k, m)$ and any unit functional $\alpha \in p_{k,m}^\perp$, choose unit functionals $\alpha_\nu \to \alpha$ killing $u_{k,m}^{(\nu)}$; then $\alpha_\nu \lrcorner_m T_\nu \to \alpha \lrcorner T$ has at most $d$ terms, so $\underline{R}_{\mathbb{R}}(\alpha \lrcorner T) \le d$. Write $\alpha = p X + q Y + r Z$.

- **II.3a:** $\alpha \lrcorner T = \operatorname{Re}(d\alpha_0(p+iq)(x+iy)^{d-1}) + \operatorname{Re}(d\beta_0(p+ir)(x+iz)^{d-1})$. Whenever $(p, q) \ne (0,0)$ and $(p, r) \ne (0,0)$, $\alpha \lrcorner T$ is a degree-$(d - 1)$ form in II.3a, so the induction hypothesis gives $\underline{R}_{\mathbb{R}}(\alpha \lrcorner T) \ge d + 1 > d$, contradiction. Hence the $2$-dimensional plane $p_{k,m}^\perp$ is contained in $\mathbb{R} Y \cup \mathbb{R} Z$, impossible.
- **II.3b:** $\alpha \lrcorner T = \operatorname{Re}((d\alpha_0(p+iq) + r)(x+iy)^{d-1} + (d - 1)(p+iq)(x+iy)^{d-2} z)$. Whenever $(p, q) \ne (0,0)$, $\alpha \lrcorner T$ is a degree-$(d - 1)$ form in II.3b, giving $\underline{R}_{\mathbb{R}}(\alpha \lrcorner T) \ge d + 1 > d$ by induction, contradiction. Hence $p_{k,m}^\perp \subseteq \mathbb{R} Z$, impossible.
- **II.2a:** $\alpha \lrcorner T = \operatorname{Re}(d\alpha_0(p+iq)(x+iy)^{d-1}) + d c_1 r z^{d-1} + d c_2 (p + r)(x + z)^{d-1}$. Whenever $(p, q) \ne (0,0)$, $r \ne 0$, and $p + r \ne 0$, $\alpha \lrcorner T$ is a degree-$(d - 1)$ form in II.2a, giving $\underline{R}_{\mathbb{R}}(\alpha \lrcorner T) \ge d + 1 > d$ by induction. Thus $p_{k,m}^\perp \subseteq \mathbb{R} Z \cup \{r = 0\} \cup \{p + r = 0\}$, which forces $p_{k,m}^\perp = \{r = 0\}$ ($p_{k,m} = [0:0:1]$) or $p_{k,m}^\perp = \{p + r = 0\}$ ($p_{k,m} = [1:0:1]$). Now apply $2$-term killing to any pair $\{k_1, k_2\} \subset \{1, \dots, d+1\}$ in slot $m$: a limiting unit killer $\alpha = p X + q Y + r Z \in p_{k_1,m}^\perp \cap p_{k_2,m}^\perp$ satisfies $\underline{R}_{\mathbb{R}}(\alpha \lrcorner T) \le d - 1$ and has either $r = 0$ or $p + r = 0$. If $r = 0$ and $p \ne 0$, then $\alpha \lrcorner T = \operatorname{Re}(d\alpha_0(p+iq)(x+iy)^{d-1}) + d c_2 p (x+z)^{d-1}$ has $\underline{R}_{\mathbb{R}} \ge d > d - 1$ by Lemma 9 ($k = d - 1 \ge 4$); if $p + r = 0$ and $r \ne 0$, then $\alpha \lrcorner T = \operatorname{Re}(d\alpha_0(p+iq)(x+iy)^{d-1}) + d c_1 r z^{d-1}$ has $\underline{R}_{\mathbb{R}} \ge d > d - 1$ by Lemma 9 ($k = d - 1$). Thus $p = r = 0$, i.e., $\alpha = \pm Y$. Simultaneously killing $\{1, 2\}$ in slot $1$ and $\{3, 4\}$ in slot $2$ (possible since $d + 1 \ge 6 \ge 4$) leaves at most $(d + 1) - 4 = d - 3$ terms converging to $\pm Y^2 \lrcorner T$, so $\underline{R}_{\mathbb{R}}(Y^2 \lrcorner T) \le d - 3$. Yet $Y^2 \lrcorner T = -d(d - 1)\operatorname{Re}(\alpha_0(x+iy)^{d-2})$ has $\underline{R}_{\mathbb{R}} = d - 2 > d - 3$ by Lemma 7(a), a contradiction.
- **II.2b:** $\alpha \lrcorner T = \operatorname{Re}(d\alpha_0(p+iq)(x+iy)^{d-1}) + (d c_1 r + c_2 p) z^{d-1} + (d - 1) c_2 r x z^{d-2}$. Whenever $(p, q) \ne (0,0)$ and $r \ne 0$, $\alpha \lrcorner T$ is a degree-$(d - 1)$ form in II.2b, giving $\underline{R}_{\mathbb{R}}(\alpha \lrcorner T) \ge d + 1 > d$ by induction. Thus $p_{k,m}^\perp \subseteq \mathbb{R} Z \cup \{r = 0\}$, forcing $p_{k,m}^\perp = \{r = 0\}$ ($p_{k,m} = [0:0:1]$) for all $(k, m)$. A $2$-term killer $\alpha = p X + q Y$ ($r = 0$) satisfies $\underline{R}_{\mathbb{R}}(\alpha \lrcorner T) \le d - 1$. If $p \ne 0$, then $\alpha \lrcorner T = \operatorname{Re}(d\alpha_0(p+iq)(x+iy)^{d-1}) + c_2 p z^{d-1}$ has $\underline{R}_{\mathbb{R}} \ge d > d - 1$ by Lemma 9 ($k = d - 1$), contradiction. Thus $p = r = 0$, i.e., $\alpha = \pm Y$. Killing $\{1, 2\}$ in slot $1$ and $\{3, 4\}$ in slot $2$ again gives $\underline{R}_{\mathbb{R}}(Y^2 \lrcorner T) \le d - 3$, contradicting Lemma 7(a) ($\underline{R}_{\mathbb{R}}(Y^2 \lrcorner T) = d - 2$).

Thus $\underline{R}_{\mathbb{R}}(T) \ge d + 2$ in all four families for every $d \ge 4$.\ $\square$

# 4. Verification

All computational and formal checks were executed on an Apple M5 Max (macOS 27.2.1), using Python 3.15.3 (pure standard library, exact `int`/`Fraction` arithmetic, zero floating-point operations) and Lean 4.36.0 (`arm64-apple-darwin24.6.0`, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, Mathlib rev `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`).

## 4.1 Lean 4 formalization

The file `lean/RealBorderComonCore.lean` formalizes 23 declarations covering the core algebraic, combinatorial, linear-algebraic, and topological border-rank obstructions:

- `weierstrass_four_cube_identity` (Lemma 2);
- `aronholdM8_skew`, `koszulM9_rankOne_rank_le_two`, `aronholdM8_rankOne_rank_le_two`, `aronholdM8_det_eq_zero_of_rank_le_three`, `not_borderRankLe3_of_aronhold_det_ne_zero`, `aronhold_mul_adjII3a`, `aronhold_mul_adjII3b`, `aronhold_mul_adjII2a`, `aronhold_mul_adjII2b`, `aronhold_II3a_borderRank_gt_three`, `aronhold_II3b_borderRank_gt_three`, `aronhold_II2a_borderRank_gt_three`, `aronhold_II2b_borderRank_gt_three` (Lemma 10, including Euclidean-closure border rank `> 3` via continuity of `Matrix.det`);
- `sum_sq_not_real_product`, `cubic_x_mul_sum_sq_not_real_split` (Remark 1);
- `petersen_not_two_colorable`, `two_slot_petersen_obstruction` (Proposition 11);
- `ii3b_brahmagupta_no_real_zero`, `ii3b_scheme_elimination` (Proposition 12);
- `q3_regular_polygon_identity` (Theorem 5, Case 3a);
- `macaulay_sperner_le_k_add_one` (Lemma 3);
- `way2_constant_space_commuting_surjection` (Proposition 4, Way 2).

Build command (from a Lean 4.36.0 + Mathlib v4.36.0 project root):
```sh
lake env lean lean/RealBorderComonCore.lean
```
Observed runtime: 9.78 s wall (23.59 s user), exit code 0, zero warnings, zero `sorry`, zero `admit`, zero `native_decide`. The archived `#print axioms` log (`logs/axioms.log`) records only subsets of `[propext, Classical.choice, Quot.sound]` across all 23 declarations.

## 4.2 Exact zero-float Python verifier and stress suite

Replay commands (run from `verify/`):
```sh
python3 -B -I verify.py
python3 -B -I stress.py
```
Expected outputs (matching `logs/verify.log` and `logs/stress.log` verbatim):

- `verify/verify.py` (0.07 s):

```text
Exact verification complete: Weierstrass limit, Koszul-Ottaviani Pfaffians (4 families + 4 calibrations), cubic Hessians (6 identities), Petersen KG(5,2) (1024 colorings), II.3b 2-slot obstruction, 5-conic smoothability (64 exact Sturm checks), Macaulay-Sperner arithmetic (k=5..30), and 4 normal forms (d=4,5,6) all verified.
```

- `verify/stress.py` (0.26 s):

```text
Stress verification complete: independent recomputations, boundary checks, 10 mutations rejected, and python -O refusal all verified.
```

What `verify/stress.py` checks independently:

1. Four independent recomputations: the $8 \times 8$ matrix $M_8$ rebuilt from its definition in Lemma 10 with no code from `verify.py` (cubic coefficients by Gaussian-integer expansion, fraction-free determinant), whose determinant equals the square of the Pfaffian stated in Lemma 10(b) for all 4 families at 4 parameter tuples and vanishes on two sums of three real cubes and on $x^3 + y^3 + z^3 + 6xyz$; BFS bipartiteness test on $KG(5, 2)$ vs exhaustive $2^{10}$ coloring scan; exact rational intermediate-value sign-change root brackets vs Sturm sequences on $Q_4 = XY$ Type (ii) for $p, q \in \{1, 2, 3\}, \lambda \in \{1, -1, 2, -3\}$; and Gaussian elimination modulo $10007$ vs exact $\mathbb{Q}$ RREF for catalecticant ranks $h_1 = 3, h_2 = 4$ across all 4 normal-form families at $d = 4, 5, 6$.
2. Five boundary and excluded cases: $KG(4, 2)$ has $8$ proper $2$-colorings (confirming the sharp $r = 5$ threshold); II.3b satisfies $Z^2 \lrcorner T = 0, Z \lrcorner T \ne 0$; imaginary Fermat $\operatorname{Re}((x+iy)^3) + z^3$ satisfies $\operatorname{Pf}(M_8) = 0$, its Hessian $-216 z (x^2 + y^2)$ is strictly negative on $z = 1, (x, y) \ne (0, 0)$, and the slice matrix $N$ of the second proof of Lemma 9 has characteristic polynomial $t^3 + t$; equality $2\lfloor k/2 \rfloor + 1 = k + 1$ at even $k = 6$; and positivity of $Q_1 = X^2 + Y^2 + Z^2$ on $[-3, 3]^3 \setminus \{(0, 0, 0)\}$.
3. Ten targeted mutations (wrong Weierstrass coefficient, wrong sign in II.3a Pfaffian, broken skew-symmetry in $M_8$, wrong Hessian coefficient, $n = 4$ Petersen check, wrong sign in Brahmagupta–Fibonacci, wrong sign of $\varepsilon$ in $Q_4$ Type (ii) smoothing, non-squarefree input to Sturm counter, tightened Sperner bound at $k = 6$, and invalid apolar quadric $X^2 + Y^2 - Z^2$ on II.3a): all 10 rejected.
4. Refusal of `python3 -O` on `verify.py`, `stress.py`, and `import verify` (exit code 1 with `RuntimeError: Verification requires assertions. Disable Python optimization.`, archived in `logs/optimized_refused.log`).

## 4.3 Separation of formal, computed, and paper-only steps

The Lean file and Python scripts verify the finite algebraic, polynomial, matrix, Sturm, and combinatorial identities listed above, plus the topological border-rank lower bound `not_borderRankLe3_of_aronhold_det_ne_zero` and the commuting-surjection lemma `way2_constant_space_commuting_surjection`. The following components are proved strictly on paper in Section 3 (and rely on the cited theorems): Hilbert-scheme compactness and Hilbert–Chow support closedness, the implicit-function-theorem real-smoothing limits in Theorem 5 (Cases 4–5), the artinian Gorenstein weak Lefschetz application (arXiv:2406.17943v1, Theorem 4.1) in Lemma 3, the use of the companion preprint [1] (Theorems 1 and 2, Lemmas 4, 6, 7, 8, 9 and 11, and Proposition 10, restated in Section 1.2), the Category II orbit classification (Lemma 8), and the degree induction (Proposition 13).

# 5. Scope and limits

- **Paper-only geometric arguments and review status:** As detailed in Section 4.3, the projective algebraic-geometry steps (Hilbert schemes, Grassmannian limits, weak Lefschetz, and cited dependency theorems) are proved in prose rather than formalized in Lean. The proofs were checked by AI referees, not peer reviewed.
- **Real-weighted convention:** Throughout, $\underline{R}_{s,\mathbb{R}}(T)$ allows arbitrary real scalar weights $c_k \in \mathbb{R}$ in $\sum c_k v_k^{\otimes d}$, matching [1]. For even $d$, unsigned sums of $d$-th powers do not even span $\operatorname{Sym}^d(\mathbb{R}^n)$.
- **Dependence on the companion preprint [1]:** Theorem 1 uses [1] for the reduction to concise ternary forms at $\underline{R}_{\mathbb{R}}(T) = d + 1$ ([1, Section 2, Lemma 9, Proposition 10]), for the case $h_2(T) = 6$ of Lemma 3 ([1, Lemma 11]), for Proposition 4 ([1, Theorem 2, Lemmas 4, 6, 7] and the proof of [1, Lemma 8]), for Lemma 7(a) ([1, Lemma 9] and its proof), and for Lemma 9 with $k \ge 4$ ([1, Theorem 1] over $\mathbb{R}$ and [1, Lemma 7]); through Lemmas 7(a) and 9, the families II.2a and II.2b in Proposition 13 also use [1]. The statements used are restated in Section 1.2. [1] is a preprint by the same author and has not been peer reviewed. Lemma 9 at $k = 3$, and hence Proposition 11, does not use [1].
- **What remains open:** By [1, Proposition 10], the implication $\underline{R}_{\mathbb{R}}(T) \le d + 2 \implies \underline{R}_{s,\mathbb{R}}(T) = \underline{R}_{\mathbb{R}}(T)$ holds over $\mathbb{R}$ for $n \ge 5$ (and for $n \le 2$ by [1, Lemma 9]); for $n \in \{3, 4\}$ at $\underline{R}_{\mathbb{R}}(T) = d + 2$ we do not know whether it holds. Without a bound on the border rank, equality fails over $\mathbb{R}$ and over $\mathbb{C}$: the author's computer-assisted record [8] (doi:10.5281/zenodo.25287230, Theorem 1) gives a cubic in $90$ variables with ordinary border rank $91$ and symmetric border rank $92$ over both fields, and its abstract states the same gap $n + 1$ versus $n + 2$ for cubics using all $n$ variables in every dimension $n \ge 90$. That record is a preprint and has not been peer reviewed; it lies far outside the range of Theorem 1 ($91 > d + 1 = 4$). Between $\underline{R}_{\mathbb{R}}(T) \le d + 1$ and that example, the exact range of border ranks for which equality holds over $\mathbb{R}$ is open.
- **Dependencies:** The theorem, proposition and lemma numbers of other works cited in Sections 1 and 3 were read in the versioned arXiv LaTeX sources listed in the References (Seigal's in arXiv version 1, whose numbering may differ from the journal version; Ottaviani's [14] in the arXiv version 1 PDF), in the companion preprint [1] (version 1), and in the author's records [8] and [10]. No third-party verification code is bundled; `verify/verify.py`, `verify/stress.py`, and `lean/RealBorderComonCore.lean` are original.

# 6. AI disclosure

Text and code were produced with substantial help from AI systems; the author directed the work.

# References

- [1] A. R. Pullagurla, *Symmetric tensors of border rank at most the order plus two*, Zenodo preprint, version 1, 2026, doi:10.5281/zenodo.25544780. Companion preprint by the same author.
- [2] M. Boij, J. C. Migliore, R. M. Miró-Roig, and U. Nagel, *The weak Lefschetz property for artinian Gorenstein algebras of small Sperner number*, 2024, arXiv:2406.17943v1.
- [3] M. Banchi, *Rank and border rank of real ternary cubics*, *Boll. Unione Mat. Ital.* 8 (2015), no. 1, 65–80, doi:10.1007/s40574-015-0027-z, arXiv:1409.8447v2.
- [4] M. Michałek, H. Moon, B. Sturmfels, and E. Ventura, *Real Rank Geometry of Ternary Forms*, 2016, arXiv:1601.06574v2.
- [5] M. de Bondt, *Polynomial Hessians with small rank*, 2022, arXiv:1609.03904v2.
- [6] T. Mańdziuk and E. Ventura, *Symmetrization maps and minimal border rank Comon's conjecture*, *Selecta Math. (N.S.)* 32 (2026), 86, doi:10.1007/s00029-026-01182-6, arXiv:2411.05721v2.
- [7] S. Friedland, *Remarks on the symmetric rank of symmetric tensors*, 2016, arXiv:1505.00860v4.
- [8] A. R. Pullagurla, *A symmetric trilinear form with border rank 91 and symmetric border rank 92*, Zenodo preprint, 2026, doi:10.5281/zenodo.25287230.
- [9] A. Seigal, *Ranks and symmetric ranks of cubic surfaces*, *J. Symbolic Comput.* 101 (2020), 304–317, doi:10.1016/j.jsc.2019.10.001, arXiv:1801.05377v1.
- [10] A. R. Pullagurla, *Ordinary and symmetric border rank of complex cubics one above the flattening bound*, Zenodo preprint, 2026, doi:10.5281/zenodo.24864382.
- [11] B. Lovitz, *A $27 \times 27 \times 27$ counterexample to Comon's conjecture*, 2026, arXiv:2609.28292v1.
- [12] K. Wang and A. Seigal, *Lower bounds on the rank and symmetric rank of real tensors*, arXiv:2202.11740v2 (version 2, 2023).
- [13] J. Li, *Rank Additivity and Comon's Conjecture for Real Hankel Tensors*, 2026, arXiv:2611.13823v1.
- [14] G. Ottaviani, *An invariant regarding Waring's problem for cubic polynomials*, *Nagoya Math. J.* 193 (2009), 95–110, doi:10.1017/S0027763000026040, arXiv:0712.2527v1.
