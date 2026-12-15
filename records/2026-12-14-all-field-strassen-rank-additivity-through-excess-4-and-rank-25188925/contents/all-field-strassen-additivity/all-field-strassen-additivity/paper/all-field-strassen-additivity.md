---
title: "All-Field Strassen Rank Additivity through Excess 4 and Rank 8, Exact Binary Rank of $\\mathbb{F}_2[x]/(x^4) \\times \\mathbb{F}_2[x]/(x^4)$, and Sharp Binary Waring Thresholds"
author: "Aditya Reddy Pullagurla (decomposition.ai)"
date: "14 December 2026 · Preprint, not peer reviewed"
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
    \AtBeginDocument{\renewcommand{\setminus}{\mathbin{\backslash}}}
    \let\oldunderscore\_
    \renewcommand{\_}{\oldunderscore\penalty100\hskip0pt\relax}
    \ExplSyntaxOn
    \RenewDocumentCommand{\texttt}{m}
      {
        \tl_set:Nn \l_tmpa_tl { #1 }
        \tl_replace_all:Nnn \l_tmpa_tl { . } { .\penalty100\hskip0pt\relax }
        \tl_replace_all:Nnn \l_tmpa_tl { / } { /\penalty100\hskip0pt\relax }
        {\small\ttfamily\l_tmpa_tl}
      }
    \ExplSyntaxOff
    \setlength{\emergencystretch}{5em}
    ```
---

# Summary

We establish Strassen's direct-sum rank additivity for small three-way tensors over **every** field $\mathbb{K}$ (all characteristics, finite or infinite, including $\mathbb{F}_2$), removing the $\mathbb{R}/\mathbb{C}$ and field-size hypotheses from the current frontier and determining sharp binary Waring rank thresholds:

1. **All-field maximal rank and additivity for $a \times 3 \times 3$ tensors (closing Remark 1.3 of Buczyński--Postinghel--Rupniewski, `arXiv:1902.06582v2`).** Every $a \times b \times 2$ pencil ($a, b \ge 1$) over any field $\mathbb{K}$ satisfies $R_{\mathbb{K}}(T) \le a + b - 1$ (Proposition 2), giving a short independent proof of Rupniewski's all-field $(1,2)$-hook additivity theorem (Theorem 3). Every $a \times 3 \times 3$ tensor over any field $\mathbb{K}$ satisfies $R_{\mathbb{K}}(T) \le a + 3$, with per-format upper bounds $3, 5, 6, 7, 8, 8, 8, 8, 9$ for $a = 1, \dots, 9$ (Theorem 6). Combining Edmonds' matroid union theorem with two-mode retraction yields $R_{\mathbb{K}}(T \oplus S) = R_{\mathbb{K}}(T) + R_{\mathbb{K}}(S)$ for every $a \times 3 \times 3$ tensor $T$ and every tensor $S$ over every field $\mathbb{K}$, and consequently for every tensor $T$ with $R_{\mathbb{K}}(T) \le 6$ (Theorem 7). Over $\mathbb{F}_2$, we classify all $3 \times 3 \times 3$ rank-$6$ tensors into $3$ orbits under $\mathrm{GL}_3(\mathbb{F}_2)^3 \rtimes S_3$ (zero singular) and all $43{,}435$ codimension-$2$ subspaces of $\mathbb{F}_2^{3 \times 3}$ ($6{,}419$ not spanned by rank-$1$ matrices; maximum all-bad subspace dimension $3$; Computational results 8a--8b).
2. **All-field lift of Li (`arXiv:2611.04502v1`) without maximal-rank bounds for $d \ge 4$.** Replacing the $\mathbb{R}/\mathbb{C}$-only $a \times 3 \times 3$ input by Theorem 7 and eliminating the Sumi--Miyazaki--Sakata bound completely via a direct dimension split at $d = 3$ lifts the excess-gap bound $\Delta_{r,\mathbb{K}}(T_1, T_2) \le c_{re}(\min\{e_r(T_1), e_r(T_2)\})$ to every field $\mathbb{K}$, proving Strassen additivity over every field $\mathbb{K}$ whenever $\min\{e_r(T_1), e_r(T_2)\} \le 4$, $\min\{d(T_1), d(T_2)\} \le 3$, $\min\{R_{\mathbb{K}}(T_1), R_{\mathbb{K}}(T_2)\} \le 8$, or $R_{\mathbb{K}}(T_1) + R_{\mathbb{K}}(T_2) \le 17$ (Theorem 9).
3. **Exact binary algebra ranks.** We prove in Lean 4 (and independently verify by exact enumeration) that $R_{\mathbb{F}_2}(\mathbb{F}_2[x]/(x^4)) = 8$ (Theorem 10), so its excess is $e_r = 8 - 4 = 4$. By Theorem 9, $R_{\mathbb{F}_2}(\mathbb{F}_2[x]/(x^4) \oplus S) = 8 + R_{\mathbb{F}_2}(S)$ for every tensor $S$ over $\mathbb{F}_2$; in particular, $R_{\mathbb{F}_2}(\mathbb{F}_2[x]/(x^4) \times \mathbb{F}_2[x]/(x^4)) = 16$, $R_{\mathbb{F}_2}(\mathbb{F}_2[x]/(x^4) \times M_2(\mathbb{F}_2)) = 15$, and $R_{\mathbb{F}_2}(\mathbb{F}_2[x]/(x^4) \times \mathbb{F}_8) = 14$. Over every field $\mathbb{K}$, $R_{\mathbb{K}}(M_{\langle 2,2,2\rangle} \oplus S) = 7 + R_{\mathbb{K}}(S)$ (Corollary 11).
4. **Sharp binary Waring thresholds via punctured Reed--Muller codes.** In the symmetric tensor space $\mathrm{TS}^3(\mathbb{F}_2^n)$, the kernel of the cube-sum map is the punctured Reed--Muller code $\mathrm{RM}(n-4, n)^*$ of minimum Hamming weight $15$ ($n \ge 4$). Hence symmetric rank over $\mathbb{F}_2$ is additive whenever $n_1 + n_2 \le 3$ or $R_{s,\mathbb{F}_2}(T_1) + R_{s,\mathbb{F}_2}(T_2) \le 7$, and both thresholds are sharp via the failure of rank-$1$ Waring additivity $\det_3 \oplus e_4^{\otimes 3}$ at $n = 4, R_1 + R_2 = 8$ ($7 < 7 + 1$; Theorem 12). While $R_{s,\mathbb{F}_2}(\det_3^{\oplus m}) = 6m + 1$ (giving $13 < 7 + 7$ for $m = 2$) is previously known in quantum $T$-count synthesis (upper bound: Campbell--Howard 2017; lower bound: Mazumder `arXiv:2610.01024v3`), an exhaustive sweep of all $2^{22} = 4{,}194{,}304$ codewords of $\mathrm{RM}(2,6)^*$ independently confirms $R_{s,\mathbb{F}_2}(\det_3 \oplus \det_3) = 13$ and proves uniqueness of $\det_3$ for identical-copy subadditivity on $\mathbb{F}_2^3 \oplus \mathbb{F}_2^3$ (Computational result 13). In the distinct formal cubic polynomial model $\mathbb{F}_2[x_1, \dots, x_n]_3$, the kernel is $\mathrm{RM}(n-3, n)^*$ of minimum weight $7$, shifting the sharp thresholds to $n = 3$ ($3 < 4$) and identical copies at $n = 4$ ($5 < 6$; Proposition 14).


# Scope and Limits

To separate what is machine-checked from what rests on paper proofs or finite computations:

- **Lean 4.36.0 formalization (`lean/AllFieldAdditivity.lean`, zero Mathlib dependencies, zero `sorry`/`admit`/`native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):** proves Lemmas 1a--1c (constrained, two-mode, and hook retraction bounds over any field), Lemma 2a (Karatsuba $3$-term pencil identity over any field), Lemmas 4a--4b ($2 \times 2$ and diagonal $3 \times 3$ hyperplane rank-$1$ spanning over any field), Lemmas 5a--5d ($3 \times 3 \times 3$ and $4 \times 3 \times 3$ border-clearing and hyperplane alignment identities over any field), Lemma 7a ($a \times 3 \times 3$ matroid-union partition inequality), Lemmas 9a--9d ($c_{re}$ arithmetic bound, $e_r \le 4$, $R \le 8$, and $R_1 + R_2 \le 17$ reductions), Lemmas 10a--10c and Theorem 10 (complete formal proof of $R_{\mathbb{F}_2}(\mathbb{F}_2[x]/(x^4)) = 8$, including the all-field upper bound, unit lower-triangular matrix rank bound, and nonexistence of a $7$-functional system over $\mathbb{F}_2$), Lemmas 12a--12d ($\det_3$ exact rank $7$ over $\mathbb{F}_2^3$, $7$-cube witness for $\det_3 \oplus e_4^{\otimes 3}$, $13$-cube witness for $\det_3 \oplus \det_3$), and Lemmas 14a--14b (formal cubic polynomial witnesses at $n = 3, 4$).
- **Exact Python verification (`verify/verify.py` and `verify/stress.py`, Python 3 standard library only, exact integer/finite-field arithmetic, refuses `-O`):** proves Computational results 8a, 8b, and 13, independently verifies the exact lower bound $R_{\mathbb{F}_2}(\mathbb{F}_2[x]/(x^4)) = 8$ over all $\binom{15+7-1}{7} = 116{,}280$ multisets of $7$ nonzero functionals, verifies the exact formal cubic polynomial lower bound $5$ at $n = 4$ (Proposition 14), and checks finite-field instantiations and $14$ corrupted-witness mutation tests.
- **Paper proofs only (not yet formalized end-to-end in Lean 4):** Proposition 2 (induction on $a + b$ using Frobenius normal form), Theorem 3 (combining BPR Lemma 3.16, Edmonds' matroid union theorem, Lemma 1c, and Proposition 2), Theorem 6 (case analysis on $a \in \{1,\dots,9\}$ assembling Lemmas 4a--5d), Theorem 7 (combining Edmonds' matroid union theorem, Lemma 1b, Lemma 7a, Proposition 2, Theorem 6, and Ja'Ja'--Takche 1986), Theorem 9 (field-free audit of Li `2611.04502v1` Section 4 and Rupniewski `2209.11040v1` Section 6 combined with Theorems 3 and 7 and Lemmas 9a--9d), Corollary 11, and the general-$n$ Reed--Muller identification in Theorem 12 and Proposition 14.
- **Prior work credited (not claimed as new):** (i) all-field $(1,2)$-hook additivity was first proved by Rupniewski (`arXiv:2209.11040v1` Theorem 1.0.3(1); *Linear Algebra Appl.* 698, 2024, Theorem 1.0.3(i)); (ii) the binary symmetric rank equality $R_{s,\mathbb{F}_2}(\det_3^{\oplus m}) = 6m + 1$ (including $13 < 7 + 7$ for $m = 2$) is known in quantum $T$-count synthesis (Stavrou `arXiv:1302.5005v2` for $m = 1$; Campbell--Howard, *Phys. Rev. A* 95, 2017, for the $6m + 1$ upper bound; Mazumder `arXiv:2610.01024v3` for the $6m + 1$ lower bound); (iii) the excess-gap framework and control function $c_{re}$ over $\mathbb{R}$ and $\mathbb{C}$ are due to Li (`arXiv:2611.04502v1`).
- **What remains open:** Whether Strassen rank additivity holds over $\mathbb{F}_2$ for $R_{\mathbb{F}_2}(T) = 9$ (e.g., $e_r = 5$) or for $4 \times 4 \times 4$ tensors, and whether the maximal-rank bound $R_{\mathbb{K}}(T) \le d(d+1)/2$ holds over $\mathbb{F}_2$ for $d \ge 4$. (Our proof of Theorem 9 deliberately avoids needing $R_{\mathbb{K}}(T) \le d(d+1)/2$ for $d \ge 4$, so Corollary 3.3 and Theorem 3.5 of Li `2611.04502v1` for $d \ge 4$ or $k \ge 9$ are not lifted here.)


# Definitions and Notation

Let $\mathbb{K}$ be an arbitrary field (finite or infinite, of arbitrary characteristic). A third-order tensor $T \in \mathbb{K}^{a \times b \times c} \cong A \otimes B \otimes C$ has **tensor rank** $R_{\mathbb{K}}(T)$ equal to the minimum integer $r \ge 0$ such that
$$T = \sum_{l=1}^{r} u_l \otimes v_l \otimes w_l, \qquad u_l \in A,\; v_l \in B,\; w_l \in C.$$
Equivalently, viewing $T$ via its slice space $W = T(A^*) \subseteq B \otimes C \cong \mathbb{K}^{b \times c}$, $R_{\mathbb{K}}(T)$ is the minimum number of rank-$1$ matrices in $\mathbb{K}^{b \times c}$ whose linear span contains $W$ (see Buczyński--Postinghel--Rupniewski `1902.06582v2`, Lemma 2.9).

A tensor $T \in A \otimes B \otimes C$ is **concise** (or of **multilinear rank** $(a, b, c)$) if the three flattening maps $A^* \to B \otimes C$, $B^* \to A \otimes C$, $C^* \to A \otimes B$ are injective. For any tensor $T$ of multilinear rank $(a, b, c)$, we set:

- the **maximum mode rank** $d(T) := \max\{a, b, c\}$,
- the **rank excess** $e_r(T) := R_{\mathbb{K}}(T) - d(T) \ge 0$,
- the **direct sum** $T_1 \oplus T_2 \in (A_1 \oplus A_2) \otimes (B_1 \oplus B_2) \otimes (C_1 \oplus C_2)$, and
- the **Strassen direct-sum rank gap** $\Delta_{r,\mathbb{K}}(T_1, T_2) := R_{\mathbb{K}}(T_1) + R_{\mathbb{K}}(T_2) - R_{\mathbb{K}}(T_1 \oplus T_2) \ge 0$.

For a finite-dimensional associative unital $\mathbb{K}$-algebra $\mathcal{A}$, we write $R_{\mathbb{K}}(\mathcal{A})$ for the tensor rank of its multiplication bilinear map $\mathcal{A} \times \mathcal{A} \to \mathcal{A}$ (the bilinear complexity of $\mathcal{A}$). Direct products of algebras correspond to direct sums of multiplication tensors: $M_{\mathcal{A} \times \mathcal{B}} = M_{\mathcal{A}} \oplus M_{\mathcal{B}}$. In particular, $T_4(\mathbb{K})$ denotes the $4 \times 4 \times 4$ multiplication tensor of $\mathbb{K}[x]/(x^4)$ in the monomial basis $\{1, x, x^2, x^3\}$, with entries $T_4(i, j, k) = 1$ if $i + j = k$ and $0$ otherwise ($0 \le i, j, k \le 3$).

A subspace $W \subseteq B \otimes C$ is **$(e, f)$-hook shaped** if $W \subseteq B' \otimes C + B \otimes C'$ for subspaces $B' \subseteq B$, $C' \subseteq C$ with $\dim B' \le e$ and $\dim C' \le f$ (`1902.06582v2`, Definition 3.9).

In Section 5, we distinguish two binary Waring models over $\mathbb{F}_2$:

1. **Totally symmetric $3$-tensors $\mathrm{TS}^3(\mathbb{F}_2^n)$ and their cube-spanned subspace $\mathcal{C}_3(\mathbb{F}_2^n)$:** $\mathrm{TS}^3(\mathbb{F}_2^n)$ denotes the subspace of $(\mathbb{F}_2^n)^{\otimes 3}$ invariant under all $S_3$-permutations of the three modes (dimension $\binom{n+2}{3}$). Because $v_i^2 v_j = v_i v_j = v_i v_j^2$ in $\mathbb{F}_2$, the $2^n - 1$ symmetric cubes $v^{\otimes 3}$ ($v \in \mathbb{F}_2^n \setminus \{0\}$) span the subspace $\mathcal{C}_3(\mathbb{F}_2^n) := \operatorname{span}\{v^{\otimes 3} : v \in \mathbb{F}_2^n \setminus \{0\}\} \subseteq \mathrm{TS}^3(\mathbb{F}_2^n)$ of dimension $\binom{n}{1} + \binom{n}{2} + \binom{n}{3}$ (strictly smaller than $\binom{n+2}{3}$ for every $n \ge 2$). For $T \in \mathcal{C}_3(\mathbb{F}_2^n)$, the **binary symmetric (Waring) rank** $R_{s,\mathbb{F}_2}(T)$ is the minimum integer $r \ge 0$ such that $T = \sum_{l=1}^r v_l^{\otimes 3}$ with $v_l \in \mathbb{F}_2^n$. Note that $\det_3 \in \mathcal{C}_3(\mathbb{F}_2^3) \subset \mathrm{TS}^3(\mathbb{F}_2^3)$ is defined by $(\det_3)_{i,j,k} = 1$ if $\{i, j, k\} = \{0, 1, 2\}$ and $0$ otherwise (symmetric because $+1 = -1$ in $\mathbb{F}_2$).
2. **Formal homogeneous cubic polynomials $\mathbb{F}_2[x_1, \dots, x_n]_3$:** degree-$3$ polynomials in the polynomial ring $\mathbb{F}_2[x_1, \dots, x_n]$, where $(v \cdot x)^3 = \sum_i v_i x_i^3 + \sum_{i < j} v_i v_j (x_i^2 x_j + x_i x_j^2)$ has zero coefficient on all square-free monomials $x_i x_j x_k$ ($6 \equiv 0 \pmod 2$). Its cube-spanned subspace is $P_3(\mathbb{F}_2^n) := \operatorname{span}\{(v \cdot x)^3 : v \in \mathbb{F}_2^n \setminus \{0\}\}$, with polynomial Waring rank $R_{\mathrm{poly},\mathbb{F}_2}(f)$.


# 1. Two-Mode Retraction, Universal Pencil Bound, and All-Field $(1,2)$-Hook Additivity

## 1.1 Retraction identities over arbitrary fields

Let $A = A_1 \oplus A_2$, $B = B_1 \oplus B_2$, $C = C_1 \oplus C_2$ over an arbitrary field $\mathbb{K}$. Given linear maps $\phi_A : A_1 \to A_2$ and $\phi_B : B_1 \to B_2$, define the linear retractions $\pi_A : A \to A_2$ by $\pi_A(x_1, x_2) = x_2 + \phi_A(x_1)$, $\pi_B : B \to B_2$ by $\pi_B(y_1, y_2) = y_2 + \phi_B(y_1)$, and the projection $\pi_C : C \to C_2$ by $\pi_C(z_1, z_2) = z_2$.

**Lemma 1a.** (`AllFieldAdditivity.constrained_retraction_bound`) *Let $P \in (A_1 \oplus A_2) \otimes (B_1 \oplus B_2) \otimes (C_1 \oplus C_2)$ have a rank-$r$ decomposition $P = \sum_{l=1}^r u_l \otimes v_l \otimes w_l$ over a field $\mathbb{K}$, and let $S \in A_2 \otimes B_2 \otimes C_2$. Suppose $P|_{A_2 \otimes B_2 \otimes C_2} = S$, $P|_{A_1 \otimes B_2 \otimes C_2} = 0$, $P|_{A_2 \otimes B_1 \otimes C_2} = 0$, and $(\mathrm{id}_{A_1} \otimes \phi_B \otimes \mathrm{id}_{C_2})(P|_{A_1 \otimes B_1 \otimes C_2}) = 0$. If $\mathrm{killA}, \mathrm{killB} \subseteq \{1, \dots, r\}$ satisfy $\pi_A(u_l) = 0$ for all $l \in \mathrm{killA}$ and $\pi_B(v_l) = 0$ for all $l \in \mathrm{killB}$, then $S$ admits a decomposition of rank $|\{l : l \notin \mathrm{killA} \cup \mathrm{killB}\}|$.*

*Proof.* Machine-checked in Lean 4 (`AllFieldAdditivity.constrained_retraction_bound`). Applying $\pi_A \otimes \pi_B \otimes \pi_C$ to $P$ annihilates every block except $A_2 \otimes B_2 \otimes C_2$ (which maps identically to $S$), while every summand $l \in \mathrm{killA} \cup \mathrm{killB}$ vanishes identically. $\square$

**Lemma 1b.** (`AllFieldAdditivity.two_mode_retraction_bound`) *Specializing Lemma 1a to $P = T \oplus S$ with arbitrary $\phi_A : A_1 \to A_2$ and $\phi_B : B_1 \to B_2$ yields $R_{\mathbb{K}}(S) \le r - |\mathrm{killA} \cup \mathrm{killB}|$.*

*Proof.* Machine-checked in Lean 4 (`AllFieldAdditivity.two_mode_retraction_bound`). For $P = T \oplus S$, the block $P|_{A_1 \otimes B_1 \otimes C_2}$ vanishes identically. $\square$

**Lemma 1c.** (`AllFieldAdditivity.hook_retraction_bound`) *Specializing Lemma 1a to $P = (T \oplus S) + Q$ where $Q \in A_1 \otimes \langle e_0 \rangle \otimes C_2$ ($e_0 \in B_1 \setminus \{0\}$) and $\phi_B(e_0) = 0$ yields $R_{\mathbb{K}}(S) \le r - |\mathrm{killA} \cup \mathrm{killB}|$.*

*Proof.* Machine-checked in Lean 4 (`AllFieldAdditivity.hook_retraction_bound`). Since $Q$ is supported on $j_1 = 0$ and $\phi_B(e_0) = 0$, the cross-contraction $(\mathrm{id}_{A_1} \otimes \phi_B \otimes \mathrm{id}_{C_2})(Q)$ vanishes identically. $\square$

## 1.2 Universal pencil rank bound over every field

**Lemma 2a.** (`AllFieldAdditivity.karatsuba_pencil_3term`) *Over every field $\mathbb{K}$, for every $n \ge 2$ and every vector $u \in \mathbb{K}^n$, the $n \times 2 \times 2$ tensor with slices $e_0 e_0^T + e_1 e_1^T$ and $e_1 e_0^T + u e_1^T$ satisfies the $3$-term identity*
$$\begin{aligned}
&(e_0 - e_1) \otimes c_0 \otimes a_0 + (u - e_1) \otimes c_1 \otimes a_1 + e_1 \otimes (c_0 + c_1) \otimes (a_0 + a_1) \\
&\qquad = (e_0 \otimes c_0 + e_1 \otimes c_1) \otimes a_0 + (e_1 \otimes c_0 + u \otimes c_1) \otimes a_1.
\end{aligned}$$

*Proof.* Machine-checked in Lean 4 (`AllFieldAdditivity.karatsuba_pencil_3term`). $\square$

**Proposition 2.** *Over every field $\mathbb{K}$ (all characteristics, finite or infinite), for all integers $a, b \ge 1$, every $a \times b \times 2$ tensor $T = (A, B)$ satisfies*
$$R_{\mathbb{K}}(T) \le a + b - 1.$$

*Proof.* We proceed by induction on $a + b \ge 2$.

- **Base cases ($a = 1$ or $b = 1$).** If $a = b = 1$, then $T = (A_{00}, B_{00})$ has rank at most $1 = a + b - 1$. If $a = 1$ and $b \ge 2$, the two slices are row vectors $u^T, v^T \in \mathbb{K}^{1 \times b}$, giving $T = e_0 \otimes u \otimes a_0 + e_0 \otimes v \otimes a_1$, of rank at most $2 \le b = a + b - 1$. The case $b = 1, a \ge 2$ is symmetric.
- **Inductive step ($a \ge 2, b \ge 2$).** If $A = 0$, then $R_{\mathbb{K}}(0, B) = \operatorname{rank}(B) \le \min(a, b) \le a + b - 1$; symmetrically if $B = 0$. Otherwise let $r = \operatorname{rank}(A) \ge 1$. Changing bases in $\mathbb{K}^a$ and $\mathbb{K}^b$ puts
$$A = \begin{pmatrix} I_r & 0 \\ 0 & 0 \end{pmatrix}, \qquad B = \begin{pmatrix} B_{11} & B_{12} \\ B_{21} & B_{22} \end{pmatrix}.$$
  1. *Case 1 ($B_{22} \ne 0$).* Permuting and rescaling the last $a - r \ge 1$ rows and last $b - r \ge 1$ columns (leaving $A$ unchanged), arrange $B_{r, r} = 1$ (0-indexed). Let $z = B e_r \in \mathbb{K}^a$ and $w^T = e_r^T B \in \mathbb{K}^{1 \times b}$. Since $z_r = w_r = 1$, the single rank-$1$ matrix $R = z w^T$ matches both row $r$ and column $r$ of $B$. Thus $A$ and $B - R$ both vanish on row $r$ and column $r$, reducing $(A, B - R)$ to an $(a-1) \times (b-1) \times 2$ tensor with $a - 1 \ge 1, b - 1 \ge 1$. By induction, $R_{\mathbb{K}}(A, B) \le 1 + ((a-1) + (b-1) - 1) = a + b - 2 < a + b - 1$.
  2. *Case 2 ($B_{22} = 0$ and $B_{21} \ne 0$, or symmetrically $B_{12} \ne 0$).* Suppose $B_{21} \ne 0$ (if $B_{12} \ne 0$, transpose). Choose a nonzero row of $B_{21}$, say row $r$ of $B$, equal to $(w^T, 0)$ with $w \in \mathbb{K}^r \setminus \{0\}$. Choose $P \in \mathrm{GL}_r(\mathbb{K})$ with $w^T P = e_0^T$ and apply $\operatorname{diag}(P^{-1}, I_{a-r})$ on the left and $\operatorname{diag}(P, I_{b-r})$ on the right. This fixes $A = \operatorname{diag}(I_r, 0)$ and sets row $r$ of $B$ to $e_0^T$. Subtracting the two rank-$1$ terms $e_0 e_0^T \otimes a_0$ from $A \otimes a_0$ and $(B e_0) e_0^T \otimes a_1$ from $B \otimes a_1$ zeroes both column $0$ and row $r$ in both slices (since $B_{r,0} = 1$ and all other entries of row $r$ of $B$ vanish, while row $r$ of $A$ is already $0$). This leaves an $(a-1) \times (b-1) \times 2$ tensor, giving $R_{\mathbb{K}}(A, B) \le 2 + ((a-1) + (b-1) - 1) = a + b - 1$ by induction.
  3. *Case 3 ($B_{22} = 0, B_{21} = 0, B_{12} = 0$).* Both slices lie in the top-left $r \times r$ block $(I_r, B_{11})$ with $1 \le r \le \min(a, b)$. Over any field $\mathbb{K}$, the Frobenius (rational) canonical form gives $B_{11} \sim \bigoplus_{i=1}^t C(p_i)$ with $t \ge 1$ companion matrices of sizes $m_i \ge 1$, $\sum_{i=1}^t m_i = r$, so $(I_r, B_{11}) \sim \bigoplus_{i=1}^t (I_{m_i}, C(p_i))$. On a single companion block $(I_m, C(p))$: if $m = 1$, its rank is $1 = 2m - 1$; if $m \ge 2$, partition the $m$ columns into $\lfloor m/2 \rfloor$ consecutive column pairs plus at most one leftover column. Each pair $(2k, 2k+1)$ has columns $(e_{2k}, e_{2k+1})$ in $I_m$ and $(e_{2k+1}, u_k)$ in $C(p)$ (with $u_k = e_{2k+2}$ if $2k+1 < m-1$, or the last column of $C(p)$ if $2k+1 = m-1$), which has rank at most $3$ by Lemma 2a. Any leftover column has rank at most $2$. Hence
  $$R_{\mathbb{K}}(I_m, C(p)) \le 3 \lfloor m/2 \rfloor + 2 (m \bmod 2) = \left\lfloor \frac{3m + 1}{2} \right\rfloor \le 2m - 1 \qquad (m \ge 2).$$
  Summing over all $t \ge 1$ blocks gives $R_{\mathbb{K}}(I_r, B_{11}) \le \sum_{i=1}^t (2m_i - 1) = 2r - t \le 2r - 1 \le a + b - 1$. $\square$

## 1.3 Independent Matroid-Union proof of all-field $(1,2)$-hook additivity

**Theorem 3.** *(First proved over arbitrary fields by Rupniewski, `arXiv:2209.11040v1` Theorem 1.0.3(1) / Linear Algebra Appl. 698, 2024, Theorem 1.0.3(i); independent proof via matroid union.)* *Let $\mathbb{K}$ be any field. If $T \in A_1 \otimes B_1 \otimes C_1$ has $(1,2)$-hook shaped slice space $T(A_1^*) \subseteq \langle e_0 \rangle \otimes C_1 + B_1 \otimes C'$ (with $e_0 \in B_1 \setminus \{0\}$ and $\dim C' \le 2$), then for every tensor $S \in A_2 \otimes B_2 \otimes C_2$ over $\mathbb{K}$,*
$$R_{\mathbb{K}}(T \oplus S) = R_{\mathbb{K}}(T) + R_{\mathbb{K}}(S).$$

*Proof.* By the field-free rank-$1$ slice substitution of Buczyński--Postinghel--Rupniewski (`1902.06582v2`, Lemma 3.16), there exist an integer $k \ge 0$ and a tensor $P = (T' \oplus S) + Q$ such that $R_{\mathbb{K}}(P) \le R_{\mathbb{K}}(T \oplus S) - k$, $R_{\mathbb{K}}(T') \ge R_{\mathbb{K}}(T) - k$, $T' \in A_1 \otimes B_1 \otimes C'$ ($\dim C' \le 2$), and $Q \in A_1 \otimes \langle e_0 \rangle \otimes C_2$. It suffices to prove $R_{\mathbb{K}}(P) \ge R_{\mathbb{K}}(T') + R_{\mathbb{K}}(S)$.

Let $P = \sum_{l=1}^r u_l \otimes v_l \otimes w_l$ be a minimal decomposition ($r = R_{\mathbb{K}}(P)$), with projections $u_l = (u_l^{(1)}, u_l^{(2)}) \in A_1 \oplus A_2$ and $v_l = (v_l^{(1)}, v_l^{(2)}) \in B_1 \oplus B_2$. Define two linear matroids on the ground set $E = \{1, \dots, r\}$:

- $M_A$: linear independence of $\{u_l^{(1)}\}_{l \in E}$ in $A_1$;
- $\overline{M}_B$: linear independence of the cosets $\{v_l^{(1)} + \langle e_0 \rangle\}_{l \in E}$ in the quotient $B_1 / \langle e_0 \rangle$.

By Edmonds' matroid union theorem (Edmonds 1965), there exist disjoint sets $I_A \in \mathcal{I}(M_A)$ and $I_B \in \mathcal{I}(\overline{M}_B)$ whose union size attains
$$|I_A| + |I_B| = \min_{X \subseteq E} \Big( |X| + \operatorname{rk}_{M_A}(E \setminus X) + \operatorname{rk}_{\overline{M}_B}(E \setminus X) \Big).$$
Let $X \subseteq E$ realize this minimum, and set $Y = E \setminus X$, $x = |X|$, $\alpha = \operatorname{rk}_{M_A}(Y)$, and $\overline{\beta} = \operatorname{rk}_{\overline{M}_B}(Y)$. Projecting $P = (T' \oplus S) + Q$ to $A_1 \otimes B_1 \otimes C'$ annihilates both $S$ and $Q$ (since $Q$ lies in $C_2$), yielding
$$T' = T'_X + T'_Y, \qquad T'_X = \sum_{l \in X} u_l^{(1)} \otimes v_l^{(1)} \otimes w_l^{(1)},\quad T'_Y = \sum_{l \in Y} u_l^{(1)} \otimes v_l^{(1)} \otimes w_l^{(1)}.$$
Since $T'_X$ is a sum of $x$ rank-$1$ tensors, $R_{\mathbb{K}}(T'_X) \le x$, while $T'_Y \in U_Y \otimes V_Y \otimes C'$ with $\dim U_Y = \alpha$, $\dim V_Y \le \overline{\beta} + 1$ (lifting a basis of the quotient image by adding at most $e_0$), and $\dim C' \le 2$. If $\alpha = 0$ or $\dim V_Y = 0$, then $T'_Y = 0$ and $R_{\mathbb{K}}(T'_Y) = 0 \le \alpha + \overline{\beta}$. Otherwise $\alpha \ge 1$ and $\dim V_Y \ge 1$, so Proposition 2 gives
$$R_{\mathbb{K}}(T'_Y) \le \alpha + \dim V_Y - 1 \le \alpha + (\overline{\beta} + 1) - 1 = \alpha + \overline{\beta}.$$
Hence $|I_A| + |I_B| = x + \alpha + \overline{\beta} \ge x + R_{\mathbb{K}}(T'_Y) \ge R_{\mathbb{K}}(T')$.

Because $\{u_l^{(1)} : l \in I_A\}$ is linearly independent in $A_1$, there exists a linear map $\phi_A : A_1 \to A_2$ with $\phi_A(u_l^{(1)}) = -u_l^{(2)}$ for all $l \in I_A$. Because $\{v_l^{(1)} + \langle e_0 \rangle : l \in I_B\}$ is linearly independent in $B_1 / \langle e_0 \rangle$, there exists a linear map $\overline{\phi}_B : B_1 / \langle e_0 \rangle \to B_2$ mapping $v_l^{(1)} + \langle e_0 \rangle \mapsto -v_l^{(2)}$ for all $l \in I_B$; pulling back to $B_1$ yields $\phi_B : B_1 \to B_2$ with $\phi_B(e_0) = 0$ and $\phi_B(v_l^{(1)}) = -v_l^{(2)}$ for all $l \in I_B$. Applying Lemma 1c gives
$$R_{\mathbb{K}}(S) \le r - (|I_A| + |I_B|) \le r - R_{\mathbb{K}}(T'),$$
so $R_{\mathbb{K}}(T \oplus S) \ge R_{\mathbb{K}}(P) + k \ge R_{\mathbb{K}}(T') + R_{\mathbb{K}}(S) + k \ge R_{\mathbb{K}}(T) + R_{\mathbb{K}}(S)$. The reverse inequality is subadditivity of tensor rank. $\square$


# 2. All-Field $a \times 3 \times 3$ Maximal Rank, Additivity, and Resolution of BPR Remark 1.3

Over $\mathbb{R}$ and $\mathbb{C}$, every $a \times 3 \times 3$ tensor has rank at most $a + 2$ (Sumi--Miyazaki--Sakata 2010), which Buczyński--Postinghel--Rupniewski (`1902.06582v2`, Theorem 4.17) combined with their field-free $R \le a + 2$ criterion (Theorem 4.16) to obtain $a \times 3 \times 3$ additivity over $\mathbb{R}$ and $\mathbb{C}$. Over $\mathbb{F}_2$, however, two obstructions appear simultaneously:

1. $R_{\mathbb{F}_2}(M_{\mathbb{F}_8/\mathbb{F}_2}) = 6 = a + 3$ at $a = 3$ (Lempel--Seroussi--Winograd 1983), so $R \le a + 2$ fails;
2. codimension-$2$ subspaces of $\mathbb{F}_2^{3 \times 3}$ are not always spanned by rank-$1$ matrices (Computational result 8b below).

We bypass both obstructions by proving the **universal all-field bound $R_{\mathbb{K}}(T) \le a + 3$** using only hyperplane spanning (which holds over every field) and explicit border-clearing identities, and then showing that $R_{\mathbb{K}}(T) \le a + 3$ suffices directly inside Edmonds' matroid union theorem.

## 2.1 Hyperplane spanning and border-clearing lemmas over every field

Let $\langle M, X \rangle := \sum_{i,j} M_{ij} X_{ij}$ be the nondegenerate trace pairing on $\mathbb{K}^{d \times d}$, and $M^\perp := \{X \in \mathbb{K}^{d \times d} : \langle M, X \rangle = 0\}$.

**Lemma 4a.** (`AllFieldAdditivity.hyperplane_2x2_spanned_by_3_rank1`) *Over every field $\mathbb{K}$ and for every nonzero $M \in \mathbb{K}^{2 \times 2}$, the hyperplane $M^\perp \subset \mathbb{K}^{2 \times 2}$ is spanned by $3$ rank-$1$ matrices in $M^\perp$.*

*Proof.* Machine-checked in Lean 4 (`AllFieldAdditivity.hyperplane_2x2_spanned_by_3_rank1`). If $\det M \ne 0$, the isomorphism $X \mapsto M^{-T} X$ maps $M^\perp$ onto $I_2^\perp = \{X : X_{00} + X_{11} = 0\}$, spanned by $E_{01}$, $E_{10}$, and $(e_0 + e_1)(e_0 - e_1)^T$ over every field $\mathbb{K}$ (including $\operatorname{char} \mathbb{K} = 2$). If $\operatorname{rank} M = 1$, $M = u v^T$, and $M^\perp$ is spanned by $3$ coordinate rank-$1$ matrices in an adapted basis. $\square$

**Lemma 4b.** (`AllFieldAdditivity.hyperplane_3x3_diag_spanned_by_8_rank1`) *Over every field $\mathbb{K}$ and for each $k \in \{1, 2, 3\}$, the hyperplane $D_k^\perp \subset \mathbb{K}^{3 \times 3}$ orthogonal to $D_k = \operatorname{diag}(1, \dots, 1, 0, \dots, 0)$ (with $k$ ones) is spanned by $8$ rank-$1$ matrices in $D_k^\perp$. Consequently, every hyperplane $M^\perp \subset \mathbb{K}^{3 \times 3}$ ($M \ne 0$) is spanned by $8$ rank-$1$ matrices.*

*Proof.* The statement for $D_1, D_2, D_3$ is machine-checked in Lean 4 (`AllFieldAdditivity.hyperplane_3x3_diag_spanned_by_8_rank1`): the six off-diagonal units $E_{ij}$ ($i \ne j$) always lie in $D_k^\perp$, and the remaining $2$-dimensional diagonal trace subspace is spanned by rank-$1$ matrices of the form $(e_i + e_j)(e_i - e_j)^T$ or $E_{ii}$. For arbitrary nonzero $M \in \mathbb{K}^{3 \times 3}$ of rank $k$, write $M = P D_k Q$ with $P, Q \in \mathrm{GL}_3(\mathbb{K})$; then $X \mapsto P^T X Q^T$ is a rank-preserving isomorphism mapping $M^\perp$ onto $D_k^\perp$. $\square$

**Lemma 5a.** (`AllFieldAdditivity.reduction_3x3x3_caseA`) *Over every field $\mathbb{K}$, for any $B, C \in \mathbb{K}^{3 \times 3}$, define the three rank-$1$ matrices $R_1 = (B_{02}, B_{12}, 1)^T (B_{20}, B_{21}, 1)$, $R_2 = (C_{02}, C_{12}, 1)^T (C_{20}, C_{21}, 1)$, and $R_3 = e_2 e_2^T$. Then $B - R_1 + (1 - B_{22}) R_3$ and $C - R_2 + (1 - C_{22}) R_3$ both vanish identically on row $2$ and column $2$ (0-indexed).*

*Proof.* Machine-checked in Lean 4 (`AllFieldAdditivity.reduction_3x3x3_caseA`). Notice that this single formula works simultaneously for all $B_{22}, C_{22} \in \mathbb{K}$ without case splits. $\square$

**Lemma 5b.** (`AllFieldAdditivity.reduction_3x3x3_caseB`) *Over every field $\mathbb{K}$, let $B, C \in \mathbb{K}^{3 \times 3}$ satisfy $B e_0 = e_1$ and $C e_0 = e_2$. Define the three rank-$1$ matrices $R_1 = e_0 e_0^T$, $R_2 = (e_0 + e_1)(1, B_{01}, B_{02})$, and $R_3 = (e_0 + e_2)(1, C_{01}, C_{02})$. Then $I_3 - R_1$, $B - R_2 + R_1$, and $C - R_3 + R_1$ all vanish identically on row $0$ and column $0$.*

*Proof.* Machine-checked in Lean 4 (`AllFieldAdditivity.reduction_3x3x3_caseB`). $\square$

**Lemma 5c.** (`AllFieldAdditivity.reduction_4x3x3_case2`) *Over every field $\mathbb{K}$, let $B, C, D \in \mathbb{K}^{3 \times 3}$ satisfy $B_{22} = 1$, $C_{22} = 0$, $D_{22} = 0$. Define the three rank-$1$ matrices $R_1 = (B_{02}, B_{12}, 1)^T (B_{20}, B_{21}, 1)$, $R_2 = (B_{02}+C_{02}, B_{12}+C_{12}, 1)^T (B_{20}+C_{20}, B_{21}+C_{21}, 1)$, and $R_3 = (B_{02}+D_{02}, B_{12}+D_{12}, 1)^T (B_{20}+D_{20}, B_{21}+D_{21}, 1)$. Then $B - R_1$, $C - (R_2 - R_1)$, and $D - (R_3 - R_1)$ all vanish identically on row $2$ and column $2$.*

*Proof.* Machine-checked in Lean 4 (`AllFieldAdditivity.reduction_4x3x3_case2`). $\square$

**Lemma 5d.** (`AllFieldAdditivity.reduction_4x3x3_case1_hard`) *Over every field $\mathbb{K}$, given any nonzero $A_{11} \in \mathbb{K}^{2 \times 2}$ and arbitrary $B_{11}, C_{11}, D_{11} \in \mathbb{K}^{2 \times 2}$, there exist a nonzero $M \in \mathbb{K}^{2 \times 2}$ and scalars $p_1, p_2, q_1, q_2, r_1, r_2, s_1, s_2 \in \mathbb{K}$ such that all four $2 \times 2$ matrices*
$$A_{11},\quad B_{11} - \begin{pmatrix} p_1 + r_1 & p_2 \\ r_2 & 0 \end{pmatrix},\quad C_{11} - \begin{pmatrix} 0 & 0 \\ q_1 & q_2 \end{pmatrix},\quad D_{11} - \begin{pmatrix} 0 & s_1 \\ 0 & s_2 \end{pmatrix}$$
*lie in the hyperplane $M^\perp$.*

*Proof.* Machine-checked in Lean 4 (`AllFieldAdditivity.reduction_4x3x3_case1_hard`). $\square$

## 2.2 All-field maximal rank of $a \times 3 \times 3$ tensors

**Theorem 6.** *Over every field $\mathbb{K}$ (all characteristics, finite or infinite), every $a \times 3 \times 3$ tensor $T$ satisfies $R_{\mathbb{K}}(T) \le a + 3$. More precisely, the maximal rank of an $a \times 3 \times 3$ tensor over $\mathbb{K}$ satisfies:*

| $a$ | $1$ | $2$ | $3$ | $4$ | $5$ | $6$ | $7$ | $8$ | $9$ |
|---|---|---|---|---|---|---|---|---|---|
| Upper bound on $R_{\mathbb{K}}$ | $3$ | $5$ | $6$ | $7$ | $8$ | $8$ | $8$ | $8$ | $9$ |

*Proof.* Let $W \subseteq \mathbb{K}^{3 \times 3}$ be the slice space of $T$, with $\dim W \le a$.

- **$a = 1$:** A single $3 \times 3$ matrix has rank at most $3 \le 1 + 3$.
- **$a = 2$:** By Proposition 2 applied to the $3 \times 3 \times 2$ pencil $W$, $R_{\mathbb{K}}(W) \le 3 + 3 - 1 = 5 = 2 + 3$.
- **$a = 3$:** Let $W = \operatorname{span}(A, B, C)$ with $\dim W = 3$ (if $\dim W \le 2$, the bound $5 < 6$ applies).
  - *Case A ($W$ contains a singular nonzero matrix $A$).* If $\operatorname{rank}(A) = 1$, subtracting $A$ leaves a $2$-dimensional subspace of rank at most $5$, giving $1 + 5 = 6$. If $\operatorname{rank}(A) = 2$, put $A = \operatorname{diag}(1, 1, 0)$ (zero row $2$ and column $2$). By Lemma 5a, the three rank-$1$ matrices $R_1, R_2, R_3$ clear row $2$ and column $2$ of $B$ and $C$ simultaneously while leaving $A$ untouched. The remaining three top-left $2 \times 2$ blocks span a subspace of dimension at most $3$ in $\mathbb{K}^{2 \times 2}$, hence lie inside a hyperplane $M^\perp \subset \mathbb{K}^{2 \times 2}$, which is spanned by $3$ rank-$1$ matrices by Lemma 4a. Thus $R_{\mathbb{K}}(W) \le 3 + 3 = 6$.
  - *Case B (Every nonzero matrix in $W$ is invertible).* Multiplying $W$ on the left by $A^{-1}$ sets $A = I_3$. The three first columns $e_0, B e_0, C e_0 \in \mathbb{K}^3$ are linearly independent (otherwise a nontrivial combination $\alpha I_3 + \beta B + \gamma C \in W \setminus \{0\}$ would annihilate $e_0$, contradicting invertibility). Conjugating $W \mapsto P^{-1} W P$ with $P = [e_0 \mid B e_0 \mid C e_0] \in \mathrm{GL}_3(\mathbb{K})$ fixes $I_3$ and sets $B e_0 = e_1$, $C e_0 = e_2$. By Lemma 5b, three rank-$1$ matrices clear row $0$ and column $0$ of $I_3, B, C$ simultaneously, and the remaining three $2 \times 2$ blocks lie in a hyperplane $M^\perp \subset \mathbb{K}^{2 \times 2}$, spanned by $3$ rank-$1$ matrices by Lemma 4a. Thus $R_{\mathbb{K}}(W) \le 3 + 3 = 6$.
- **$a = 4$:** Let $\dim W = 4$. The evaluation map $X \mapsto X e_0$ from $W$ to $\mathbb{K}^3$ has nontrivial kernel ($\dim W = 4 > 3$), so $W$ contains a nonzero singular matrix $A$. If $\operatorname{rank}(A) = 1$, subtracting $A$ leaves a $3$-dimensional space of rank at most $6$, giving $1 + 6 = 7$. Otherwise $\operatorname{rank}(A) = 2$; put $A = \operatorname{diag}(1, 1, 0)$ and extend to a basis $\{A, B, C, D\}$ of $W$.
  - *Case 2 (Some matrix in $W$ has nonzero $(2,2)$ entry).* After basis reduction among $B, C, D$, we have $B_{22} = 1$ and $C_{22} = D_{22} = 0$. By Lemma 5c, three rank-$1$ matrices clear row $2$ and column $2$ of $B, C, D$ (and $A$ already vanishes there); the remaining top-left $2 \times 2$ blocks are spanned by the $4$ standard matrix units $E_{ij}$ ($0 \le i, j \le 1$). Thus $R_{\mathbb{K}}(W) \le 3 + 4 = 7$.
  - *Case 1 ($X_{22} = 0$ for all $X \in W$).* Let $U_{\mathrm{col}} = \operatorname{span}\{(X_{02}, X_{12}) : X \in \operatorname{span}(B, C, D)\} \subseteq \mathbb{K}^2$ and $U_{\mathrm{row}} = \operatorname{span}\{(X_{20}, X_{21}) : X \in \operatorname{span}(B, C, D)\} \subseteq \mathbb{K}^2$.
    - *Subcase 1a ($\dim U_{\mathrm{col}} \le 1$ or $\dim U_{\mathrm{row}} \le 1$).* By transposition, assume $\dim U_{\mathrm{col}} \le 1$. Conjugate the top-left $2 \times 2$ block (preserving $A = \operatorname{diag}(1,1,0)$) so that $X_{12} = 0$ for all $X \in W$. Then the three rank-$1$ matrices $E_{02}, E_{20}, E_{21}$ clear row $2$ and column $2$ of all of $W$, and the $4$ top-left units span the $2 \times 2$ block, giving $R_{\mathbb{K}}(W) \le 3 + 4 = 7$.
    - *Subcase 1b ($\dim U_{\mathrm{col}} = \dim U_{\mathrm{row}} = 2$).* Let $D_0 \in \operatorname{span}(B, C, D)$ span the $1$-dimensional kernel of $X \mapsto (X_{02}, X_{12})$, and let $C_0 \in \operatorname{span}(B, C, D)$ span the $1$-dimensional kernel of $X \mapsto (X_{20}, X_{21})$.
      - If $\operatorname{span}(C_0) = \operatorname{span}(D_0)$, then $C_0$ vanishes identically on row $2$ and column $2$. Extending $\{A, C_0\}$ to $\{A, C_0, B', B''\}$, Lemma 5a clears row $2$ and column $2$ of $B'$ and $B''$ using $3$ rank-$1$ matrices, and the $4$ top-left units span the $2 \times 2$ blocks, giving $3 + 4 = 7$.
      - Otherwise $C_0$ and $D_0$ are linearly independent; extend to a basis $\{B_0, C_0, D_0\}$ of $\operatorname{span}(B, C, D)$. Then the column-$2$ vectors of $B_0, C_0$ form a basis of $\mathbb{K}^2$, and the row-$2$ vectors of $B_0, D_0$ form a basis of $\mathbb{K}^2$. Apply independent $\mathrm{GL}_2(\mathbb{K})$ basis changes on rows $\{0, 1\}$ and columns $\{0, 1\}$ to transform the border entries into: $A$ has zero row $2$ and column $2$ with invertible (hence nonzero) top-left block $A_{11}$; $B_0$ has col-$2$ $(1,0,0)^T$ and row-$2$ $(1,0,0)$; $C_0$ has col-$2$ $(0,1,0)^T$ and row-$2$ $(0,0,0)$; $D_0$ has col-$2$ $(0,0,0)^T$ and row-$2$ $(0,1,0)$. For any scalars $p_1, p_2, q_1, q_2, r_1, r_2, s_1, s_2 \in \mathbb{K}$, the four rank-$1$ matrices
      $$\begin{aligned}
      R_1 &= e_0 (p_1, p_2, 1), & R_2 &= e_1 (q_1, q_2, 1), \\
      R_3 &= (r_1, r_2, 1)^T e_0^T, & R_4 &= (s_1, s_2, 1)^T e_1^T
      \end{aligned}$$
      clear row $2$ and column $2$ of $B_0$ (via $R_1 + R_3$), $C_0$ (via $R_2$), and $D_0$ (via $R_4$), leaving top-left $2 \times 2$ blocks $A_{11}$, $B_{11} - \bigl(\begin{smallmatrix} p_1+r_1 & p_2 \\ r_2 & 0 \end{smallmatrix}\bigr)$, $C_{11} - \bigl(\begin{smallmatrix} 0 & 0 \\ q_1 & q_2 \end{smallmatrix}\bigr)$, and $D_{11} - \bigl(\begin{smallmatrix} 0 & s_1 \\ 0 & s_2 \end{smallmatrix}\bigr)$. By Lemma 5d, there exist a nonzero $M \in \mathbb{K}^{2 \times 2}$ and scalars placing all four $2 \times 2$ blocks inside $M^\perp$, which is spanned by $3$ rank-$1$ matrices by Lemma 4a. Thus $R_{\mathbb{K}}(W) \le 4 + 3 = 7$.
- **$5 \le a \le 8$:** Since $\dim W \le 8 < 9 = \dim \mathbb{K}^{3 \times 3}$, $W$ lies inside a hyperplane $M^\perp$ ($M \ne 0$). By Lemma 4b, $M^\perp$ is spanned by $8$ rank-$1$ matrices, so $R_{\mathbb{K}}(W) \le 8 \le a + 3$.
- **$a \ge 9$:** The full space $\mathbb{K}^{3 \times 3}$ is spanned by the $9$ matrix units $E_{ij}$, so $R_{\mathbb{K}}(W) \le 9 \le a + 3$. $\square$

## 2.3 All-field $a \times 3 \times 3$ and $R_{\mathbb{K}} \le 6$ additivity

**Lemma 7a.** (`AllFieldAdditivity.a33_matroid_union_partition_bound`) *For nonnegative integers $a, x, \alpha, \beta, R_T, R_Y$ satisfying $\beta \le 3$, $a \le x + \alpha$, $R_T \le a + 3$, $R_T \le x + R_Y$, and $(\beta \le 2 \implies R_Y \le \alpha + \beta)$, one has $R_T \le x + \alpha + \beta$.*

*Proof.* Machine-checked in Lean 4 (`AllFieldAdditivity.a33_matroid_union_partition_bound`). If $\beta \le 2$, then $R_T \le x + R_Y \le x + \alpha + \beta$; if $\beta = 3$, then $R_T \le a + 3 \le x + \alpha + 3 = x + \alpha + \beta$. $\square$

**Theorem 7.** *(All-field $a \times 3 \times 3$ and $R_{\mathbb{K}} \le 6$ Strassen additivity; proves the open case noted in Remark 1.3 of Buczyński--Postinghel--Rupniewski `1902.06582v2` unconditionally.)* *Let $\mathbb{K}$ be any field (all characteristics, finite or infinite, including $\mathbb{F}_2$). Then:*

1. *For every $a \ge 1$, every $T \in \mathbb{K}^{a \times 3 \times 3}$, and every tensor $S$ over $\mathbb{K}$,*
$$R_{\mathbb{K}}(T \oplus S) = R_{\mathbb{K}}(T) + R_{\mathbb{K}}(S).$$

2. *For every tensor $T$ over $\mathbb{K}$ with $R_{\mathbb{K}}(T) \le 6$ and every tensor $S$ over $\mathbb{K}$,*
$$R_{\mathbb{K}}(T \oplus S) = R_{\mathbb{K}}(T) + R_{\mathbb{K}}(S).$$

*Proof.* For Part (1), if $T = 0$, then additivity holds directly. Otherwise, pass to the concise mode-$1$ support of $T$, so $T \in A_1 \otimes B_1 \otimes C_1$ is concise in mode $1$ of dimension $a' \ge 1$ (renamed $a$) with $\dim B_1 \le 3$, $\dim C_1 \le 3$. Let $T \oplus S = \sum_{l=1}^r u_l \otimes v_l \otimes w_l$ be a minimal decomposition ($r = R_{\mathbb{K}}(T \oplus S)$), and define on $E = \{1, \dots, r\}$ the linear matroid $M_A$ of $\{u_l^{(1)} \in A_1\}$ (of rank $a$) and the linear matroid $M_B$ of $\{v_l^{(1)} \in B_1\}$ (of rank $\le 3$).

By Edmonds' matroid union theorem (Edmonds 1965), there exist disjoint sets $I_A \in \mathcal{I}(M_A)$ and $I_B \in \mathcal{I}(M_B)$ with
$$|I_A| + |I_B| = \min_{X \subseteq E} \Big( |X| + \operatorname{rk}_{M_A}(E \setminus X) + \operatorname{rk}_{M_B}(E \setminus X) \Big).$$
Let $X \subseteq E$ achieve this minimum, and put $Y = E \setminus X$, $x = |X|$, $\alpha = \operatorname{rk}_{M_A}(Y)$, and $\beta = \operatorname{rk}_{M_B}(Y)$. Writing $T = T_X + T_Y$ by restricting the decomposition to $A_1 \otimes B_1 \otimes C_1$, we have:

- $\beta \le \dim B_1 \le 3$;
- $a = \operatorname{rk}_{M_A}(E) \le \operatorname{rk}_{M_A}(X) + \operatorname{rk}_{M_A}(Y) \le x + \alpha$;
- $R_{\mathbb{K}}(T) \le a + 3$ by Theorem 6;
- $R_{\mathbb{K}}(T) \le x + R_{\mathbb{K}}(T_Y)$, where $T_Y \in U_Y \otimes V_Y \otimes C_1$ has format $\alpha \times \beta \times 3$.

We check that $\beta \le 2 \implies R_{\mathbb{K}}(T_Y) \le \alpha + \beta$:

- If $\beta = 0$, then $T_Y = 0$ and $R_{\mathbb{K}}(T_Y) = 0 \le \alpha$.
- If $\beta = 1$, then $T_Y$ is an $\alpha \times 3$ matrix, so $R_{\mathbb{K}}(T_Y) \le \min(\alpha, 3) \le \alpha + 1$.
- If $\beta = 2$, then $T_Y$ is an $\alpha \times 2 \times 3$ tensor:
  - for $\alpha = 0$: $0 \le 2$;
  - for $\alpha = 1$: a $2 \times 3$ matrix has rank at most $2 \le 3$;
  - for $\alpha = 2$: $2 \times 2 \times 3$ is a $3$-dimensional subspace of $\mathbb{K}^{2 \times 2}$, hence lies in a hyperplane $M^\perp$ of rank at most $3 \le 4$ by Lemma 4a;
  - for $\alpha = 3$: $3 \times 2 \times 3$ is a $3 \times 3 \times 2$ pencil of rank at most $5 = 3 + 2$ by Proposition 2;
  - for $\alpha \ge 4$: $\mathbb{K}^2 \otimes \mathbb{K}^3$ is spanned by $6$ rank-$1$ matrix units, so $R_{\mathbb{K}}(T_Y) \le 6 \le \alpha + 2$.

Thus all hypotheses of Lemma 7a hold, giving $|I_A| + |I_B| = x + \alpha + \beta \ge R_{\mathbb{K}}(T)$. Choosing linear maps $\phi_A : A_1 \to A_2$ killing $\{u_l : l \in I_A\}$ and $\phi_B : B_1 \to B_2$ killing $\{v_l : l \in I_B\}$ and applying Lemma 1b yields $R_{\mathbb{K}}(S) \le r - (|I_A| + |I_B|) \le r - R_{\mathbb{K}}(T)$, proving Part (1).

For Part (2), let $T$ be concise of format $a \times b \times c$ with $R_{\mathbb{K}}(T) \le 6$. If $\min(a, b, c) \le 2$, additivity holds over every field $\mathbb{K}$ by Ja'Ja'--Takche (1986) (or Theorem 3 since a $2 \times b \times c$ tensor is $(0,2)$-hook shaped). If $\max(a, b, c) \ge 4$, then $R_{\mathbb{K}}(T) \le 6 \le \max(a, b, c) + 2$, so additivity holds over every field $\mathbb{K}$ by Buczyński--Postinghel--Rupniewski (`1902.06582v2`, Theorem 4.16). The sole remaining format is $a = b = c = 3$, which is now covered unconditionally over every field $\mathbb{K}$ by Part (1). $\square$

## 2.4 Exhaustive binary classifications in $\mathbb{F}_2^{3 \times 3}$

To document the exact $\mathbb{F}_2$ geometry behind Remark 1.3 and the failure of codimension-$2$ rank-$1$ spanning, we ran exhaustive exact enumerations in `verify/verify.py`.

**Computational result 8a.** *Over $\mathbb{F}_2$, the $512$ matrices of $\mathbb{F}_2^{3 \times 3}$ decompose by rank into $1$ zero matrix, $49$ rank-$1$ matrices, $294$ rank-$2$ matrices, and $168$ invertible matrices ($|\mathrm{GL}_3(\mathbb{F}_2)| = 168$). Partitioning non-scalar matrices into $6$ conjugacy-class pairs $\{A, A + I_3\}$ and enumerating all $762$ regular $3$-dimensional subspaces yields exactly $3$ orbits of rank-$6$ tensors in $\mathbb{F}_2^{3 \times 3 \times 3}$ under $\mathrm{GL}_3(\mathbb{F}_2)^3 \rtimes S_3$ (including $M_{\mathbb{F}_8/\mathbb{F}_2}$). Every singular $2$-dimensional pencil in $\mathbb{F}_2^{3 \times 3}$ has rank at most $4$, and every one of the $384$ singular $3$-dimensional subspaces consisting solely of rank-$\le 2$ matrices and containing $\operatorname{diag}(1,1,0)$ has rank at most $5$. In particular, zero singular $3 \times 3 \times 3$ tensors over $\mathbb{F}_2$ have rank $6$.*

*Verification.* Confirmed by exact enumeration in `verify/verify.py` (`3x3x3_f2_classification`: `reg_classes=6 reg_checked=762 rank6_orbits=3 s2_all_rk2_spaces=384 s2_max_rank=5 sing_pencil_max_rank=4`).

**Computational result 8b.** *Among all $43{,}435$ two-dimensional subspaces $U \subset \mathbb{F}_2^{3 \times 3}$ (corresponding to all codimension-$2$ subspaces $U^\perp \subset \mathbb{F}_2^{3 \times 3}$), exactly $37{,}016$ have $U^\perp$ spanned by rank-$1$ matrices ("good") and $6{,}419$ do not ("bad"; e.g., an explicit bad codimension-$2$ subspace whose rank-$1$ span has dimension $5 < 7$). The maximum dimension of a subspace $V \subset \mathbb{F}_2^{3 \times 3}$ whose every $2$-dimensional subspace is bad is $3$ (zero $4$-dimensional all-bad subspaces exist).*

*Verification.* Confirmed by exact enumeration in `verify/verify.py` (`codim2_f2_3x3`: `total=43435 bad=6419 good=37016 max_all_bad_dim=3 dim4_all_bad=0`) and `verify/stress.py` (`bad_codim2_span_dim=5`).


# 3. All-Field Lift of Li (`arXiv:2611.04502v1`) through Excess 4 and Rank 8

Define the nondecreasing integer control function $c_{re} : \mathbb{N} \to \mathbb{N}$ of Li (`2611.04502v1`, eq. (3.2)) by
$$c_{re}(e) := \begin{cases} 0, & 0 \le e \le 4, \\ e - 4, & 5 \le e \le 20, \\ e - \left\lceil \dfrac{\sqrt{4e + 1} - 1}{2} \right\rceil, & e \ge 21. \end{cases}$$
Note that $u = \lceil (\sqrt{4e + 1} - 1)/2 \rceil$ is equivalently the least nonnegative integer satisfying $e \le u(u + 1)$ (`AllFieldAdditivity.ceilQuadRoot_spec`).

## 3.1 Lean-verified arithmetic and rank-8 reductions

**Lemma 9a.** (`AllFieldAdditivity.cre_gap_bound`) *For all $e, \Delta \in \mathbb{N}$, if ($\Delta > 0 \implies \Delta + 4 \le e \land \Delta \le (e - \Delta)^2$), then $\Delta \le c_{re}(e)$.*

*Proof.* Machine-checked in Lean 4 (`AllFieldAdditivity.cre_gap_bound`). $\square$

**Lemma 9b.** (`AllFieldAdditivity.additivity_of_excess_le_4`) *Under the same hypothesis as Lemma 9a, if $e \le 4$, then $\Delta = 0$.*

*Proof.* Machine-checked in Lean 4 (`AllFieldAdditivity.additivity_of_excess_le_4`). $\square$

**Lemma 9c.** (`AllFieldAdditivity.allfield_rank8_additivity`) *For all $R, d, \Delta \in \mathbb{N}$, if $(d \le 3 \implies \Delta = 0)$ and $(R - d \le 4 \implies \Delta = 0)$, then $R \le 8 \implies \Delta = 0$.*

*Proof.* Machine-checked in Lean 4 (`AllFieldAdditivity.allfield_rank8_additivity`): if $d \le 3$, use the first hypothesis; if $d \ge 4$, then $R - d \le 8 - 4 = 4$, so use the second hypothesis. $\square$

**Lemma 9d.** (`AllFieldAdditivity.allfield_sum17_additivity`) *For all $R_1, R_2, \Delta \in \mathbb{N}$, if $(R_1 \le 8 \implies \Delta = 0)$ and $(R_2 \le 8 \implies \Delta = 0)$, then $R_1 + R_2 \le 17 \implies \Delta = 0$.*

*Proof.* Machine-checked in Lean 4 (`AllFieldAdditivity.allfield_sum17_additivity`). $\square$

## 3.2 All-field Strassen gap bound and additivity thresholds

**Theorem 9.** *(All-field lift of Li `arXiv:2611.04502v1` Theorems 3.1, 3.5(first branch) and Corollary 3.4.)* *Let $\mathbb{K}$ be any field (all characteristics, finite or infinite), and let $T_1, T_2$ be any third-order tensors over $\mathbb{K}$ with maximum mode ranks $d(T_i)$ and rank excesses $e_r(T_i) = R_{\mathbb{K}}(T_i) - d(T_i)$. Then:*

1. $\Delta_{r,\mathbb{K}}(T_1, T_2) \le c_{re}(\min\{e_r(T_1), e_r(T_2)\})$.
2. *Strassen rank additivity $R_{\mathbb{K}}(T_1 \oplus T_2) = R_{\mathbb{K}}(T_1) + R_{\mathbb{K}}(T_2)$ holds over every field $\mathbb{K}$ whenever any of the following conditions is satisfied:*
   - *(i) $\min\{e_r(T_1), e_r(T_2)\} \le 4$;*
   - *(ii) $\min\{d(T_1), d(T_2)\} \le 3$;*
   - *(iii) $\min\{R_{\mathbb{K}}(T_1), R_{\mathbb{K}}(T_2)\} \le 8$;*
   - *(iv) $R_{\mathbb{K}}(T_1) + R_{\mathbb{K}}(T_2) \le 17$.*

*Proof.* If $T_1 = 0$ or $T_2 = 0$, then $\Delta_{r,\mathbb{K}}(T_1, T_2) = 0$ directly. Otherwise, after permuting the three modes if necessary, slice $T_1$ in a mode achieving its maximum mode rank $d(T_1)$, so that $\dim W_1 = d(T_1)$ and hence $\dim \mathcal{R} - \dim W_1 - R_{\mathbb{K}}(W_2) = e_r(T_1) - \Delta_{r,\mathbb{K}}(T_1, T_2)$. We verify that the entire proof of Proposition 3.2 in Section 4 of Li (`arXiv:2611.04502v1`, lines 1103--1410 of the LaTeX source) holds over an arbitrary field $\mathbb{K}$ once the $\mathbb{R}/\mathbb{C}$ small-format theorem of Buczyński--Postinghel--Rupniewski is replaced by our all-field Theorem 7:

1. **Preliminaries (`2611.04502v1`, Lemmas 2.1--2.2):** Minimum rank-$1$ decompositions live inside the actual mode supports, and the ambient-support inequality (`1902.06582v2`, Lemma 2.9 and Proposition 2.10) uses only finite-dimensional vector spaces and linear projections over $\mathbb{K}$.
2. **Seven-class partition and leakage estimates (`2611.04502v1`, Propositions 4.1--4.2):** Given a minimal rank-$1$ cover $\mathcal{R}$ of the slice space $W_1 \oplus W_2 \subseteq (B_1 \oplus B_2) \otimes (C_1 \oplus C_2)$, the partition of $\mathcal{R}$ into the seven disjoint classes $\mathcal{P}_1, \mathcal{P}_2, \mathcal{H}_1, \mathcal{H}_2, \mathcal{V}_1, \mathcal{V}_2, \mathcal{M}$ and the projection inequalities (`1902.06582v2`, Lemma 4.1 and Proposition 4.3; Rupniewski `2209.11040v1`, Lemma 6.1.1 and Proposition 6.1.3) are elementary rank-nullity and dimension inequalities valid over every field $\mathbb{K}$. Letting $E_1 \subseteq B_1$ and $F_1 \subseteq C_1$ be the leakage subspaces with dimensions $\lambda_1 = \dim E_1$ and $\mu_1 = \dim F_1$, the projection count gives
$$\Delta_{r,\mathbb{K}}(T_1, T_2) \le \lambda_1 \mu_1 \qquad \text{and} \qquad \lambda_1, \mu_1 \le e_r(T_1) - \Delta_{r,\mathbb{K}}(T_1, T_2),$$
yielding the quadratic constraint $\Delta_{r,\mathbb{K}}(T_1, T_2) \le (e_r(T_1) - \Delta_{r,\mathbb{K}}(T_1, T_2))^2$ over every field $\mathbb{K}$.

3. **One-element repletion/digestion and common-hook reduction (`2611.04502v1`, Proposition 4.3 and proof of Proposition 3.2):** Iterated $1$-element repletion and digestion with respect to $\mathcal{P}_1$ (Rupniewski `2209.11040v1`, Corollary 6.3.5 / *LAA* 698, 2024, Corollary 6.3.5) consists solely of adding a rank-$1$ element to $W_1$ and quotienting by it; every step is pure linear algebra over an arbitrary field $\mathbb{K}$ and never decreases $\Delta$ or increases the residual excess $\dim \mathcal{R} - \dim W_1 - R_{\mathbb{K}}(W_2) \le e_r(T_1) - \Delta$. After eliminating $\mathcal{P}_1$, if $e_r(T_1) - \Delta \le 3$ and $\Delta > 0$:
   - Both $\lambda_1 \ge 1$ and $\mu_1 \ge 1$ (otherwise $\Delta = 0$ by the leakage bound).
   - If $E_1 \subsetneq B_1$, then `2611.04502v1` Proposition 4.3 (pure linear algebra via the ambient-support inequality) places the reduced slice space $W_1$ inside a hook whose two arm dimensions are positive integers summing to at most $3$, hence a $(1,2)$-hook up to transposition. By Theorem 3 (all-field $(1,2)$-hook additivity), $\Delta = 0$, a contradiction.
   - Hence $E_1 = B_1$, and symmetrically $F_1 = C_1$. Therefore $\dim B_1 = \lambda_1 \le 3$ and $\dim C_1 = \mu_1 \le 3$, so the reduced summand $W_1$ is an $a \times 3 \times 3$ tensor over $\mathbb{K}$. By **Theorem 7(1)** (all-field $a \times 3 \times 3$ additivity), $\Delta = 0$, a contradiction.
4. Thus over every field $\mathbb{K}$, whenever $\Delta_{r,\mathbb{K}}(T_1, T_2) > 0$, both residual constraints $\Delta + 4 \le e_r(T_i)$ and $\Delta \le (e_r(T_i) - \Delta)^2$ hold for $i \in \{1, 2\}$. Part (1) and Part (2)(i) follow immediately from Lemmas 9a and 9b.
5. Part (2)(ii) ($d(T_i) \le 3$) is a special case of Theorem 7(1) since $d(T_i) = \max(a_i, b_i, c_i) \le 3$ implies $T_i$ has format at most $3 \times 3 \times 3$.
6. Part (2)(iii) ($\min R_{\mathbb{K}} \le 8$) follows from Part (2)(ii), Part (2)(i), and Lemma 9c **without using Sumi--Miyazaki--Sakata**: for the summand $T_i$ with $R_{\mathbb{K}}(T_i) \le 8$, either $d(T_i) \le 3$ (handled by Part (2)(ii)) or $d(T_i) \ge 4$, in which case $e_r(T_i) = R_{\mathbb{K}}(T_i) - d(T_i) \le 8 - 4 = 4$ (handled by Part (2)(i)).
7. Part (2)(iv) ($R_1 + R_2 \le 17$) follows directly from Part (2)(iii) and Lemma 9d. $\square$


# 4. Exact Binary Rank of $\mathbb{F}_2[x]/(x^4)$ and $\mathbb{F}_2[x]/(x^4) \times \mathbb{F}_2[x]/(x^4)$

Let $T_4(\mathbb{K})$ denote the $4 \times 4 \times 4$ multiplication tensor of $\mathbb{K}[x]/(x^4)$ in the monomial basis $\{1, x, x^2, x^3\}$. Over infinite fields (or any field with $|\mathbb{K}| \ge 5$), interpolation gives $R_{\mathbb{K}}(\mathbb{K}[x]/(x^4)) = 7$ (Winograd 1976; Fiduccia--Zalcstein 1977). Over $\mathbb{F}_2$, the small field size raises the rank by $1$.

**Lemma 10a.** (`AllFieldAdditivity.T4_rank_le_8_all_fields`) *Over every field $\mathbb{K}$, $R_{\mathbb{K}}(T_4(\mathbb{K})) \le 8$.*

*Proof.* Machine-checked in Lean 4 (`AllFieldAdditivity.T4_rank_le_8_all_fields`) via the explicit $8$-term $\mathbb{Z}$-bilinear scheme (reducing identically over every ring and field $\mathbb{K}$):
$$\begin{aligned}
m_0 &= a_0 b_0, & m_4 &= (a_0 + a_1)(b_0 + b_1), \\
m_1 &= a_1 b_1, & m_5 &= (a_0 + a_2)(b_0 + b_2), \\
m_2 &= a_0 b_3, & m_6 &= (a_1 + a_2)(b_1 + b_2), \\
m_3 &= a_3 b_0, & m_7 &= a_2 b_2,
\end{aligned}$$
giving $c_0 = m_0$, $c_1 = m_4 - m_0 - m_1$, $c_2 = m_5 - m_0 - m_7 + m_1$, and $c_3 = m_2 + m_3 + m_6 - m_1 - m_7$. $\square$

**Lemma 10b.** (`AllFieldAdditivity.unit_lower_tri_rank_ge`) *Over every field $\mathbb{K}$, if a $d \times d$ matrix $M$ is unit lower-triangular ($M_{rr} = 1$ for all $r$ and $M_{rc} = 0$ for all $r < c$) and equals a sum of $s$ rank-$1$ matrices, then $d \le s$.*

*Proof.* Machine-checked in Lean 4 (`AllFieldAdditivity.unit_lower_tri_rank_ge`) by induction on $d$ via Schur-complement elimination of the pivot column. $\square$

For any nonzero $a = (a_0, a_1, a_2, a_3) \in \mathbb{F}_2^4 \setminus \{0\}$, the contracted matrix slice $M_a = \sum_{i=0}^3 a_i T_4(i, \cdot, \cdot)$ is an upper-shifted lower-triangular Toeplitz matrix whose rank is $4 - v_2(a)$, where $v_2(a) = \min\{i : a_i = 1\} \in \{0, 1, 2, 3\}$; its bottom-left $(4 - v_2(a)) \times (4 - v_2(a))$ submatrix is unit lower-triangular. Therefore, if $T_4(\mathbb{F}_2) = \sum_{l=1}^r u_l \otimes v_l \otimes w_l$, then for every $a \in \mathbb{F}_2^4 \setminus \{0\}$, the number of active functionals $|\{l : a \cdot u_l = 1\}|$ must satisfy
$$|\{l \in \{1, \dots, r\} : a \cdot u_l = 1\}| \ge \operatorname{rank}(M_a) = 4 - v_2(a).$$

**Lemma 10c.** (`AllFieldAdditivity.no_seven_functionals_for_T4`) *For every $7$-tuple $L = (u_0, \dots, u_6) \in (\mathbb{F}_2^4)^7$, there exists a nonzero vector $a \in \mathbb{F}_2^4 \setminus \{0\}$ such that $|\{l : a \cdot u_l = 1\}| < 4 - v_2(a)$.*

*Proof.* Machine-checked completely in Lean 4 (`AllFieldAdditivity.no_seven_functionals_for_T4`). Briefly, let $k_0 = |\{l : u_l = (1, 0, 0, 0)\}|$:

- For the $8$ odd vectors $a$ ($a_0 = 1$), the required count is $4$ each (total $\ge 32$), whereas each $u_l = (1,0,0,0)$ contributes $8$ and every other $u_l \in \mathbb{F}_2^4$ contributes at most $4$. Thus $8 k_0 + 4(7 - k_0) \ge 32 \implies k_0 \ge 1$.
- For the $7$ nonzero even vectors $a = (0, a_1, a_2, a_3)$, the $u_l = (1,0,0,0)$ vectors contribute $0$, while the required counts sum to $3 + 2 + 3 + 1 + 3 + 2 + 3 = 17$. Every nonzero functional on $\mathbb{F}_2^3$ hits at most $4$ nonzero vectors, so $4(7 - k_0) \ge 17 \implies k_0 \le 2$.
- If $k_0 = 1$, the $8$ odd sums all attain equality $4$, forcing the $6$ non-$(1,0,0,0)$ functionals to have zero XOR sum on odd vectors while spanning $\mathbb{F}_2^3$ on the last $3$ coordinates; every subset of $6$ functionals is eliminated by Walsh--Hadamard parity on the $6$-bit code.
- If $k_0 = 2$, the $5$ remaining functionals yield a linear code $C_0 \subset \mathbb{F}_2^5$ of dimension $4$ containing nested subcodes $C_1 \supset C_2 \supset C_3$ of dimensions $3, 2, 1$ with minimum weights $2$ on $C_0 \setminus C_1$, $3$ on $C_1 \setminus C_2$, $2$ on $C_2 \setminus C_3$, and $1$ on $C_3 \setminus \{0\}$, which is ruled out via its $2$-dimensional dual code $C_1^\perp \subset \mathbb{F}_2^5$ (formalized as `T4_k0_eq2_core`). $\square$

**Theorem 10.** (`AllFieldAdditivity.T4_exact_rank_8_over_F2`) *The exact tensor rank of $\mathbb{F}_2[x]/(x^4)$ over $\mathbb{F}_2$ is*
$$R_{\mathbb{F}_2}(\mathbb{F}_2[x]/(x^4)) = 8.$$

*Proof.* Machine-checked in Lean 4 (`AllFieldAdditivity.T4_exact_rank_8_over_F2`), combining Lemma 10a (`T4_rank_le_8_all_fields GF2`) with `T4_no_rank_7_over_F2` (which combines Lemmas 10b and 10c). Independently confirmed by exact enumeration of all $\binom{15+7-1}{7} = 116{,}280$ multisets of $7$ nonzero vectors in $\mathbb{F}_2^4$ in `verify/verify.py` (`T4_exact_rank_8_f2`: `scheme_entries=64 f2_pairs=256 rank7_multisets_checked=116280 valid_rank7=0`). $\square$

**Corollary 11.** *Over $\mathbb{F}_2$, the tensor $T_4(\mathbb{F}_2)$ has format $4 \times 4 \times 4$, rank $8$, and excess $e_r(T_4(\mathbb{F}_2)) = 8 - 4 = 4$. Therefore, by Theorem 9(2)(i) (and also Theorem 9(2)(iii)), for every tensor $S$ over $\mathbb{F}_2$,*
$$R_{\mathbb{F}_2}(\mathbb{F}_2[x]/(x^4) \oplus S) = 8 + R_{\mathbb{F}_2}(S).$$
*In particular:*
$$\begin{aligned}
R_{\mathbb{F}_2}\!\big(\mathbb{F}_2[x]/(x^4) \times \mathbb{F}_2[x]/(x^4)\big) &= 16, \\
R_{\mathbb{F}_2}\!\big(\mathbb{F}_2[x]/(x^4) \times M_2(\mathbb{F}_2)\big) &= 15, \qquad
R_{\mathbb{F}_2}\!\big(\mathbb{F}_2[x]/(x^4) \times \mathbb{F}_8\big) = 14.
\end{aligned}$$
*Furthermore, over every field $\mathbb{K}$ (all characteristics, finite or infinite), the $2 \times 2$ matrix multiplication tensor $M_{\langle 2,2,2\rangle}$ satisfies $R_{\mathbb{K}}(M_{\langle 2,2,2\rangle} \oplus S) = 7 + R_{\mathbb{K}}(S)$ for every tensor $S$ over $\mathbb{K}$.*

*Proof.* The first equality follows immediately from Theorems 9 and 10. Substituting $S = T_4(\mathbb{F}_2)$ (rank $8$, Theorem 10), $S = M_{\langle 2,2,2\rangle}$ (rank $7$ over every field by Winograd 1971), and $S = M_{\mathbb{F}_8/\mathbb{F}_2}$ (rank $6$ over $\mathbb{F}_2$ by Lempel--Seroussi--Winograd 1983 and Computational result 8a / `stress.py` exhaustive $16{,}807$ check) yields $16$, $15$, and $14$. For the final statement, $M_{\langle 2,2,2\rangle}$ is a concise $4 \times 4 \times 4$ tensor of rank $7$ over every field $\mathbb{K}$ (Winograd 1971), so $e_r(M_{\langle 2,2,2\rangle}) = 7 - 4 = 3 \le 4$ (and $R_{\mathbb{K}} = 7 \le 8$), and Theorem 9 applies over every field $\mathbb{K}$. $\square$


# 5. Sharp Binary Waring Thresholds via Punctured Reed--Muller Codes

In contrast to ordinary tensor rank over $\mathbb{F}_2$ (which is additive through $R \le 8$ and $e_r \le 4$ by Theorem 9), **symmetric (Waring) rank over $\mathbb{F}_2$** violates direct-sum additivity already at $n = 4$ variables and even with a rank-$1$ summand. We determine the exact thresholds for both $\mathrm{TS}^3(\mathbb{F}_2^n)$ and $\mathbb{F}_2[x_1,\dots,x_n]_3$ via punctured Reed--Muller codes.

## 5.1 Binary symmetric-tensor Waring rank in $\mathrm{TS}^3(\mathbb{F}_2^n)$

Consider the $\mathbb{F}_2$-linear cube-sum map
$$\Phi_n : \mathbb{F}_2^{\mathbb{F}_2^n \setminus \{0\}} \longrightarrow \mathrm{TS}^3(\mathbb{F}_2^n), \qquad \Phi_n(c) := \sum_{v \in \mathbb{F}_2^n \setminus \{0\}} c_v \, v^{\otimes 3}.$$
Because a symmetric $3$-tensor is determined by its entries on $(i, i, i)$ ($1 \le i \le n$), $(i, i, j)$ and $(i, j, j)$ ($1 \le i < j \le n$), and $(i, j, k)$ ($1 \le i < j < k \le n$), and because $v_i^2 = v_i$ in $\mathbb{F}_2$, every cube $v^{\otimes 3}$ satisfies $v_i^2 v_j = v_i v_j = v_i v_j^2$. Its independent coordinates are therefore precisely the evaluations at $v \in \mathbb{F}_2^n \setminus \{0\}$ of all square-free monomials of degree $1, 2,$ or $3$ in $(v_1, \dots, v_n)$. The image $\mathcal{C}_3(\mathbb{F}_2^n) := \operatorname{im}(\Phi_n) \subseteq \mathrm{TS}^3(\mathbb{F}_2^n)$ of cube-spanned symmetric tensors thus has dimension $\binom{n}{1} + \binom{n}{2} + \binom{n}{3}$ (with $\binom{n}{k} = 0$ for $k > n$).

**Lemma 12a.** (`AllFieldAdditivity.F2_det3_eq_sum_7_cubes`) *In $\mathrm{TS}^3(\mathbb{F}_2^3)$, $\det_3 = \sum_{v \in \mathbb{F}_2^3 \setminus \{0\}} v^{\otimes 3}$ (a sum of $7$ cubes).*

*Proof.* Machine-checked in Lean 4 (`AllFieldAdditivity.F2_det3_eq_sum_7_cubes`). $\square$

**Lemma 12b.** (`AllFieldAdditivity.F2_det3_unique_7_cubes`) *If $c : \mathbb{F}_2^3 \setminus \{0\} \to \mathbb{F}_2$ satisfies $\sum_{v \ne 0} c_v v^{\otimes 3} = \det_3$, then $c_v = 1$ for all $v \in \mathbb{F}_2^3 \setminus \{0\}$. In particular, $R_{s,\mathbb{F}_2}(\det_3) = 7$.*

*Proof.* Machine-checked in Lean 4 (`AllFieldAdditivity.F2_det3_unique_7_cubes`). $\square$

**Lemma 12c.** (`AllFieldAdditivity.F2_det3_plus_e4_eq_sum_7_cubes`) *In $\mathrm{TS}^3(\mathbb{F}_2^4)$, $\det_3 \oplus e_4^{\otimes 3} = \sum_{u \in \mathbb{F}_2^3 \setminus \{0\}} (u, 1)^{\otimes 3}$, an explicit sum of $7$ cubes (beating $7 + 1 = 8$).*

*Proof.* Machine-checked in Lean 4 (`AllFieldAdditivity.F2_det3_plus_e4_eq_sum_7_cubes`). $\square$

**Lemma 12d.** (`AllFieldAdditivity.F2_det3_plus_det3_eq_sum_13_cubes`; *upper bound previously known in quantum $T$-count synthesis: Stavrou `1302.5005v2`, Campbell--Howard 2017*) *In $\mathrm{TS}^3(\mathbb{F}_2^6)$, $\det_3 \oplus \det_3$ equals the sum of the $13$ cubes $\{(u, 1, 1, 1)^{\otimes 3} : u \in \mathbb{F}_2^3 \setminus \{0\}\} \cup \{(0, 0, 0, v)^{\otimes 3} : v \in \mathbb{F}_2^3 \setminus \{0, (1,1,1)\}\}$ (beating $7 + 7 = 14$).*

*Proof.* Machine-checked in Lean 4 (`AllFieldAdditivity.F2_det3_plus_det3_eq_sum_13_cubes`). $\square$

**Theorem 12.** *(Punctured Reed--Muller characterization and sharp binary symmetric-tensor Waring thresholds.)* *For every $n \ge 1$:*

1. *The kernel $\ker(\Phi_n) \subset \mathbb{F}_2^{2^n - 1}$ equals the punctured Reed--Muller code $\mathrm{RM}(n-4, n)^*$ (trivial for $n \le 3$, and of dimension $\sum_{j=0}^{n-4} \binom{n}{j}$ and minimum Hamming weight $15$ for all $n \ge 4$).*
2. *For all $T_1 \in \mathcal{C}_3(\mathbb{F}_2^{n_1})$ and $T_2 \in \mathcal{C}_3(\mathbb{F}_2^{n_2})$, binary symmetric rank is additive, $R_{s,\mathbb{F}_2}(T_1 \oplus T_2) = R_{s,\mathbb{F}_2}(T_1) + R_{s,\mathbb{F}_2}(T_2)$, whenever either $n_1 + n_2 \le 3$ or $R_{s,\mathbb{F}_2}(T_1) + R_{s,\mathbb{F}_2}(T_2) \le 7$.*
3. *Both thresholds are sharp: at $n_1 + n_2 = 4$ and $R_{s,\mathbb{F}_2}(T_1) + R_{s,\mathbb{F}_2}(T_2) = 8$, rank-$1$ Waring additivity fails via $T_1 = \det_3 \in \mathrm{TS}^3(\mathbb{F}_2^3)$ and $T_2 = e_4^{\otimes 3} \in \mathrm{TS}^3(\mathbb{F}_2^1)$, which satisfy $R_{s,\mathbb{F}_2}(\det_3) = 7$, $R_{s,\mathbb{F}_2}(e_4^{\otimes 3}) = 1$, and $R_{s,\mathbb{F}_2}(\det_3 \oplus e_4^{\otimes 3}) = 7 < 7 + 1 = 8$.*

*Proof.*

1. A vector $c \in \mathbb{F}_2^{\mathbb{F}_2^n \setminus \{0\}}$ lies in $\ker(\Phi_n)$ if and only if $\sum_{v \in \mathbb{F}_2^n \setminus \{0\}} c_v f(v) = 0$ for every polynomial $f \in \mathbb{F}_2[x_1, \dots, x_n]$ of degree at most $3$ with zero constant term ($f(0) = 0$). Extend $c$ to $\tilde{c} \in \mathbb{F}_2^{\mathbb{F}_2^n}$ by setting $\tilde{c}_0 := \sum_{v \ne 0} c_v$. Then $\tilde{c}$ is orthogonal to all polynomials of degree at most $3$ on $\mathbb{F}_2^n$, i.e., $\tilde{c} \in \mathrm{RM}(3, n)^\perp = \mathrm{RM}(n - 4, n)$ (where $\mathrm{RM}(r, n) = \{0\}$ for $r < 0$). Conversely, every codeword $\tilde{c} \in \mathrm{RM}(n-4, n)$ has even Hamming weight for $n \ge 4$ (since the constant function $1 \in \mathrm{RM}(3, n)$), so puncturing at $v = 0$ is an isomorphism $\mathrm{RM}(n-4, n) \xrightarrow{\sim} \ker(\Phi_n)$. For $n \le 3$, $\mathrm{RM}(n-4, n) = \{0\}$. For $n \ge 4$, $\mathrm{RM}(n-4, n)$ has dimension $\sum_{j=0}^{n-4} \binom{n}{j}$ and minimum weight $2^4 = 16$, and because $\mathrm{RM}(n-4, n)$ is invariant under affine translations on $\mathbb{F}_2^n$, every minimum-weight codeword has a translate supported at $v = 0$, so the punctured code $\mathrm{RM}(n-4, n)^*$ has minimum Hamming weight $16 - 1 = 15$.
2. Let $c_1 \in \mathbb{F}_2^{2^{n_1} - 1}$ and $c_2 \in \mathbb{F}_2^{2^{n_2} - 1}$ be minimal cube representations of $T_1, T_2$ (of Hamming weights $R_1, R_2$), embedded disjointly as $c_1 \oplus c_2 \in \mathbb{F}_2^{2^{n_1+n_2} - 1}$ of weight $R_1 + R_2$. Any cube representation $c'$ of $T_1 \oplus T_2$ differs from $c_1 \oplus c_2$ by a codeword $z = (c_1 \oplus c_2) \oplus c' \in \ker(\Phi_{n_1+n_2}) = \mathrm{RM}(n_1 + n_2 - 4, n_1 + n_2)^*$.
   - If $n_1 + n_2 \le 3$, then $\ker(\Phi_{n_1+n_2}) = \{0\}$, so $z = 0$ and $c' = c_1 \oplus c_2$ is unique of weight $R_1 + R_2$.
   - If $n_1 + n_2 \ge 4$ and $R_1 + R_2 \le 7$, suppose $z \ne 0$. By Part (1), $\operatorname{wt}(z) \ge 15$, so by the triangle inequality
   $$\operatorname{wt}(c') \ge \operatorname{wt}(z) - \operatorname{wt}(c_1 \oplus c_2) \ge 15 - (R_1 + R_2) \ge 15 - 7 = 8 > R_1 + R_2.$$
   Hence no nonzero $z$ can reduce the weight, proving $R_{s,\mathbb{F}_2}(T_1 \oplus T_2) = R_1 + R_2$.

3. By Lemmas 12a--12b, $R_{s,\mathbb{F}_2}(\det_3) = 7$; since $e_4^{\otimes 3} \ne 0$ is a single cube, $R_{s,\mathbb{F}_2}(e_4^{\otimes 3}) = 1$; and by Lemma 12c, $R_{s,\mathbb{F}_2}(\det_3 \oplus e_4^{\otimes 3}) \le 7$. Moreover, projecting $\mathbb{F}_2^4 \to \mathbb{F}_2^3$ maps any cube representation of $\det_3 \oplus e_4^{\otimes 3}$ to a cube representation of $\det_3$, so $R_{s,\mathbb{F}_2}(\det_3 \oplus e_4^{\otimes 3}) \ge R_{s,\mathbb{F}_2}(\det_3) = 7$, giving exact equality $7 < 7 + 1 = 8$. $\square$

*(Remark: In `verify/stress.py`, an exhaustive check over all $2^{15} = 32{,}768$ subsets of $\mathbb{F}_2^4 \setminus \{0\}$ further confirms that $\det_3 \oplus e_4^{\otimes 3}$ is the unique $(3 + 1)$-split subadditive direct sum in $\mathcal{C}_3(\mathbb{F}_2^4)$.)*

**Computational result 13.** *(Exhaustive $\mathrm{RM}(2,6)^*$ sweep: independent confirmation of $R_{s,\mathbb{F}_2}(\det_3 \oplus \det_3) = 13$ and uniqueness on $\mathbb{F}_2^3 \oplus \mathbb{F}_2^3$.)* *Over $\mathbb{F}_2$, the punctured Reed--Muller code $\mathrm{RM}(2, 6)^* = \ker(\Phi_6) \subset \mathbb{F}_2^{63}$ has dimension $22$ ($2^{22} = 4{,}194{,}304$ codewords) and minimum Hamming weight $15$. Checking all $4{,}194{,}304$ codewords establishes:*

1. *$R_{s,\mathbb{F}_2}(\det_3 \oplus \det_3) = 13$ (independently confirming the $6m + 1$ optimality theorem of Mazumder `arXiv:2610.01024v3` at $m = 2$; the maximum weight reduction from the $14$-cube direct-sum vector is $1$, achieved by exactly $14$ codewords of $\mathrm{RM}(2, 6)^*$).*
2. *Every strictly subadditive identical direct sum $T \oplus T$ with $T \in \mathcal{C}_3(\mathbb{F}_2^3)$ equals $\det_3 \oplus \det_3$; that is, $\det_3$ is the unique tensor in $\mathcal{C}_3(\mathbb{F}_2^3)$ whose identical direct sum $T \oplus T$ is strictly subadditive over $\mathbb{F}_2$.*

*Verification.* Confirmed by exhaustive enumeration of all $4{,}194{,}304$ codewords of $\mathrm{RM}(2, 6)^*$ in `verify/verify.py` (`f2_waring_exact`: `ts3_ker_dims=[0, 0, 0, 1, 6, 22] rm26_checked=4194304 rm26_min_dist=15 rm26_saving_cws=14`). Specifically, let $B_1 = (\mathbb{F}_2^3 \setminus \{0\}) \times \{0\}$ and $B_2 = \{0\} \times (\mathbb{F}_2^3 \setminus \{0\})$ be the two $7$-element block supports in $\mathbb{F}_2^6 \setminus \{0\}$. For any $T \in \mathcal{C}_3(\mathbb{F}_2^3)$, its unique cube support $S \subseteq \mathbb{F}_2^3 \setminus \{0\}$ (uniqueness holds by $\ker(\Phi_3) = \{0\}$) yields the $2|S|$-cube direct-sum vector supported on $S_1 \cup S_2 \subseteq B_1 \cup B_2$. Any codeword $z \in \mathrm{RM}(2, 6)^*$ reducing the weight of $S_1 \cup S_2$ must satisfy $|z \cap (S_1 \cup S_2)| > \operatorname{wt}(z)/2$, hence also $|z \cap (B_1 \cup B_2)| > \operatorname{wt}(z)/2$, so $z$ must be one of the $14$ weight-saving codewords for $B_1 \cup B_2$ found by the exhaustive sweep. Each of these $14$ codewords has $\operatorname{wt}(z) = 15$ and intersects $B_1 \cup B_2$ in exactly $8$ coordinates: all $7$ coordinates of one block together with $1$ coordinate of the other block (a translate of $\mathrm{RM}(0, 4)^*$ supported on $3 + 1$ variables). If $|S| \le 6$, then $|z \cap (S_1 \cup S_2)| \le |S| + 1 \le 7 < 15/2$, so no weight reduction occurs. Thus $|S| = 7$, which forces $T = \det_3$ uniquely.

## 5.2 Contrast with formal cubic polynomials $\mathbb{F}_2[x_1, \dots, x_n]_3$

In $\mathbb{F}_2[x_1, \dots, x_n]_3$, the map $\Psi_n(c) = \sum_{v \ne 0} c_v (v \cdot x)^3$ forgets the degree-$3$ square-free monomials $x_i x_j x_k$ (since $6 \equiv 0 \pmod 2$), retaining only degrees $1$ and $2$ ($v_i$ on $x_i^3$, $v_i v_j$ on $x_i^2 x_j + x_i x_j^2$).

**Lemma 14a.** (`AllFieldAdditivity.F2_poly_cubic_nonadditivity_n3`) *In $\mathbb{F}_2[x_1, x_2, x_3]_3$, the polynomial $f_2(x_1, x_2) \oplus x_3^3 := (x_1^2 x_2 + x_1 x_2^2) + x_3^3$ equals $(x_1 + x_2 + x_3)^3 + (x_1 + x_3)^3 + (x_2 + x_3)^3$ (a sum of $3$ cubes, versus $3 + 1 = 4$).*

*Proof.* Machine-checked in Lean 4 (`AllFieldAdditivity.F2_poly_cubic_nonadditivity_n3`). $\square$

**Lemma 14b.** (`AllFieldAdditivity.F2_poly_cubic_identical_n4`) *In $\mathbb{F}_2[x_1, x_2, x_3, x_4]_3$, the identical direct sum $f_2(x_1, x_2) \oplus f_2(x_3, x_4)$ equals $(x_1 + x_2 + x_3 + x_4)^3 + (x_1 + x_3 + x_4)^3 + (x_2 + x_3 + x_4)^3 + x_3^3 + x_4^3$ (a sum of $5$ cubes, versus $3 + 3 = 6$).*

*Proof.* Machine-checked in Lean 4 (`AllFieldAdditivity.F2_poly_cubic_identical_n4`). $\square$

**Proposition 14.** *For every $n \ge 1$, the kernel of $\Psi_n : \mathbb{F}_2^{2^n - 1} \to P_3(\mathbb{F}_2^n) \subset \mathbb{F}_2[x_1, \dots, x_n]_3$ is the punctured Reed--Muller code $\mathrm{RM}(n-3, n)^*$ (trivial for $n \le 2$, and of minimum Hamming weight $7$ for all $n \ge 3$). Consequently, formal cubic polynomial Waring rank over $\mathbb{F}_2$ is additive whenever $n_1 + n_2 \le 2$ or $R_1 + R_2 \le 3$, and both thresholds are sharp: $R_{\mathrm{poly},\mathbb{F}_2}(f_2 \oplus x_3^3) = 3 < 3 + 1 = 4$ at $n = 3$, and $R_{\mathrm{poly},\mathbb{F}_2}(f_2 \oplus f_2) = 5 < 3 + 3 = 6$ (exact) at $n = 4$.*

*Proof.* By the same duality argument as Theorem 12(1) with $\mathrm{RM}(2, n)^\perp = \mathrm{RM}(n-3, n)$, we have $\ker(\Psi_n) = \mathrm{RM}(n-3, n)^*$, which is trivial for $n \le 2$ and has minimum Hamming weight $2^3 - 1 = 7$ for all $n \ge 3$. Hence if $n_1 + n_2 \le 2$ or $R_1 + R_2 \le 3$, any nonzero syzygy has weight at least $7$, so $\operatorname{wt}(c') \ge 7 - (R_1 + R_2) \ge 4 > R_1 + R_2$, forcing additivity. At $n = 2$, $\ker(\Psi_2) = \{0\}$ implies $f_2(x_1, x_2) = x_1^3 + x_2^3 + (x_1 + x_2)^3$ has exact rank $3$. At $n = 3$, Lemma 14a gives rank $\le 3$, while projection onto $(x_1, x_2)$ gives rank $\ge R_{\mathrm{poly},\mathbb{F}_2}(f_2) = 3$ (also checked exhaustively in `verify/stress.py`). At $n = 4$, Lemma 14b gives rank $\le 5$, and exhaustive check over all $2^5 = 32$ codewords of $\mathrm{RM}(1, 4)^*$ in `verify/verify.py` (`poly_ker_dims=[0, 0, 1, 5] poly_n4_exact=5`) rules out rank $4$, establishing exact rank $5 < 6$. $\square$


# How to Verify

All verifications run cleanly from the workspace root with standard toolchains and zero external packages:

1. **Lean 4.36.0 kernel check (exact toolchain in `lean/lean-toolchain`):**
   ```bash
   lean lean/AllFieldAdditivity.lean
   ```
   Expected result: exit code `0`, `0` warnings, `0` errors (approximately 11.50 s). The archived axiom audit in `logs/axioms.log` verifies that all $26$ public theorems depend exclusively on `[propext, Classical.choice, Quot.sound]` (zero `sorry`, zero `admit`, zero `native_decide`).

2. **Exact Python verifier (Python 3.9+, stdlib only, refuses `-O`):**
   ```bash
   python3 verify/verify.py
   ```
   Expected result: exit code `0`, all $5$ verification suites confirmed in approximately 3.69 s (archived in `logs/verify.log`).

3. **Adversarial stress and mutation suite (Python 3.9+, stdlib only, refuses `-O`):**
   ```bash
   python3 verify/stress.py
   ```
   Expected result: exit code `0`, all $4$ stress suites confirmed including $14/14$ corrupted witnesses rejected and `-O` refusal in approximately 0.14 s (archived in `logs/stress.log`).


# AI Disclosure

This manuscript, its Lean 4.36.0 formalization (`lean/AllFieldAdditivity.lean`), and its exact Python verification and stress suites (`verify/verify.py`, `verify/stress.py`) were developed with AI assistance. All Lean proofs were independently type-checked by the Lean 4.36.0 kernel with standard axioms only, all finite enumerations were checked by exact integer/finite-field arithmetic without floating-point operations, and all literature citations were checked directly against downloaded primary LaTeX sources and CrossRef/arXiv registries on 2026-12-14 (see `PRIOR_WORK_SWEEP_2026-12-14.md`).


# References

1. M. D. Atkinson and S. Lloyd, *Large spaces of matrices of bounded rank*, Quart. J. Math. 31(3) (1980), 253--262, doi:10.1093/qmath/31.3.253.
2. M. D. Atkinson and N. M. Stephens, *On the maximal multiplicative complexity of a family of bilinear forms*, Linear Algebra Appl. 27 (1979), 1--8, doi:10.1016/0024-3795(79)90026-0.
3. J. Buczyński, E. Postinghel, and F. Rupniewski, *On Strassen's rank additivity for small three-way tensors*, SIAM J. Matrix Anal. Appl. 41(1) (2020), 106--133, doi:10.1137/19M1243099 (`arXiv:1902.06582v2`).
4. P. Bürgisser, M. Clausen, and M. A. Shokrollahi, *Algebraic Complexity Theory*, Grundlehren der mathematischen Wissenschaften 315, Springer, 1997, doi:10.1007/978-3-662-03338-8.
5. E. T. Campbell and M. Howard, *Unified framework for magic state distillation and multiqubit gate synthesis with reduced resource cost*, Phys. Rev. A 95 (2017), 022316, doi:10.1103/PhysRevA.95.022316 (`arXiv:1606.01904v5`).
6. E. Carlini, M. V. Catalisano, and L. Chiantini, *Progress on the symmetric Strassen conjecture*, J. Pure Appl. Algebra 219(8) (2015), 3149--3157, doi:10.1016/j.jpaa.2014.10.006.
7. J. Edmonds, *Minimum partition of a matroid into independent subsets*, J. Res. Nat. Bur. Standards Sect. B 69B (1965), 67--72, doi:10.6028/jres.069B.004.
8. E. Feig and S. Winograd, *On the direct sum conjecture*, Linear Algebra Appl. 63 (1984), 193--219, doi:10.1016/0024-3795(84)90143-5.
9. C. M. Fiduccia and Y. Zalcstein, *Algebras having linear multiplicative complexities*, J. ACM 24(2) (1977), 311--331, doi:10.1145/322003.322014.
10. J. Ja'Ja' and J. Takche, *On the validity of the direct sum conjecture*, SIAM J. Comput. 15(4) (1986), 1004--1020, doi:10.1137/0215071.
11. A. Lempel, G. Seroussi, and S. Winograd, *On the complexity of multiplication in finite fields*, Theor. Comput. Sci. 22(3) (1983), 285--296, doi:10.1016/0304-3975(83)90108-1.
12. J. Li, *Upper Bounds on the Strassen CP Rank Gap and Symmetric Rank Gap of Third-Order Tensors*, `arXiv:2611.04502v1` (2026).
13. A. R. Mazumder, *Exact $T$-counts of CCZ layers from an isotropy bound*, `arXiv:2610.01024v3` (2026).
14. F. Rupniewski, *Strassen's rank additivity for small tensors, including tensors of rank less or equal 7*, Linear Algebra Appl. 698 (2024), 448--478, doi:10.1016/j.laa.2024.06.016 (preprint: *Tensor rank of the direct sum of two copies of $2 \times 2$ matrix multiplication tensor is 14*, `arXiv:2209.11040v1`).
15. Y. Shitov, *Counterexamples to Strassen's direct sum conjecture*, Acta Math. 222(2) (2019), 363--379, doi:10.4310/ACTA.2019.v222.n2.a3.
16. S. Stavrou, *Canonical forms of Order-$k$ ($k = 2, 3, 4$) Symmetric Tensors of Format $3 \times \dots \times 3$ Over Prime Fields*, `arXiv:1302.5005v2` (2013).
17. V. Strassen, *Vermeidung von Divisionen*, J. Reine Angew. Math. 264 (1973), 184--202, doi:10.1515/crll.1973.264.184.
18. T. Sumi, M. Miyazaki, and T. Sakata, *About the maximal rank of 3-tensors over the real and the complex number field*, Ann. Inst. Stat. Math. 62 (2010), 807--822, doi:10.1007/s10463-010-0294-5.
19. Z. Teitler, *Sufficient conditions for Strassen's additivity conjecture*, Illinois J. Math. 59(4) (2015), 1071--1085, doi:10.1215/ijm/1488186021.
20. S. Winograd, *On multiplication of $2 \times 2$ matrices*, Linear Algebra Appl. 4 (1971), 381--388, doi:10.1016/0024-3795(71)90009-7.
21. S. Winograd, *Some bilinear forms whose multiplicative complexity depends on the field of constants*, Math. Systems Theory 10 (1976), 169--180, doi:10.1007/bf01683270.
