# Deliverable 1: Asymmetric / Bilinear RMFEs over $\mathbb{F}_2$

**Date:** 2026-11-27  
**Tools:** PySAT `Cadical195` (`sat/bilinear_rmfe_check.py`), exact C++20 RREF subspace enumerator (`sat/bilinear_rmfe_exact.cpp`), multi-threaded C++20 SA (`sat/bilinear_6_12_search.cpp`).

## 1. Definition & Exact Normalizations

An **asymmetric / bilinear $(k, m)_q$-RMFE** is a triple of $\mathbb{F}_q$-linear maps $\phi_1, \phi_2: \mathbb{F}_q^k \to \mathbb{F}_{q^m}$ and $\psi: \mathbb{F}_{q^m} \to \mathbb{F}_q^k$ such that
$$\psi(\phi_1(x) \cdot \phi_2(y)) = x * y \qquad \forall\, x, y \in \mathbb{F}_q^k.$$
Setting $u_i = \phi_1(e_i)$ and $v_j = \phi_2(e_j)$ ($0 \le i, j < k$) and $V = \mathrm{span}_{\mathbb{F}_q}\{u_i v_j : i \ne j\}$, such a $\psi$ exists **if and only if** the $k$ diagonal products $u_0 v_0, \dots, u_{k-1} v_{k-1}$ are linearly independent over $\mathbb{F}_q$ modulo $V$.

### Exact Elementary Lower Bound: $m \ge 2k - 1$ Holds for Bilinear RMFEs Too

**Proposition 1.** *For any prime power $q$ and any $k \ge 1$, every bilinear $(k, m)_q$-RMFE satisfies $m \ge 2k - 1$.*

*Proof.*
1. Every $u_i \ne 0$ and $v_j \ne 0$ (otherwise $u_i v_i = 0 \in V$). Rescaling $\phi_1 \mapsto u_0^{-1} \phi_1$, $\phi_2 \mapsto v_0^{-1} \phi_2$, $\psi(z) \mapsto \psi(u_0 v_0 z)$ sets $u_0 = v_0 = 1$ without loss of generality.
2. The vectors $u_0, \dots, u_{k-1}$ are linearly independent over $\mathbb{F}_q$: if $\sum_i c_i u_i = 0$ with $c_r \ne 0$, then $u_r v_r = -\sum_{i \ne r} (c_i/c_r) u_i v_r \in V$, contradicting $u_r v_r \notin V$.
3. For every $i \in \{1, \dots, k-1\}$, $u_i = u_i v_0 \in V$. Hence $\dim_{\mathbb{F}_q}(V) \ge k - 1$.
4. Since $u_0 v_0, \dots, u_{k-1} v_{k-1}$ are $k$ linearly independent vectors modulo $V$, $m \ge \dim(V) + k \ge (k - 1) + k = 2k - 1$. $\blacksquare$

### Exact Analytical Impossibility for Bilinear $(k, 2k-1)_q$-RMFEs ($k > q + 1$)

**Theorem 2 (Sharp $m = 2k-1$ Barrier for Bilinear RMFEs).** *Let $q$ be a prime power and $k \ge 3$ such that $m = 2k - 1$ is a prime power (e.g. $m \in \{5, 7, 9, 11, 13, 17, 19, 23, 25, \dots\}$). If a bilinear $(k, 2k-1)_q$-RMFE exists, then $k \le q + 1$.*

*Proof.* Normalize $u_0 = v_0 = 1$. Since $m = 2k - 1$ and $\dim(V) \ge k - 1$ while $\dim(V) \le m - k = k - 1$, we have $d := \dim(V) = k - 1$, so $V = \mathrm{span}\{u_1, \dots, u_d\} = \mathrm{span}\{v_1, \dots, v_d\}$ and $1 \notin V$. Because $m = p^e$ is an odd prime power, the unique maximal proper subfield $\mathbb{F}_{q^{m/p}}$ has dimension $m/p \le (2k-1)/3 < k - 1 = d$ (for all $k \ge 3$). Hence at least one $u_i$ does not lie in any proper subfield; permuting coordinates, set $w = u_1$, so $\deg_{\mathbb{F}_q}(w) = m = 2d + 1$.

For $w = u_1$, we have $w \cdot v_j \in V$ for all $j \in \{2, \dots, d\}$ and $w \cdot v_1 \notin V$, so $W_1 := V \cap w^{-1} V$ has codimension $c_1 = 1$ in $V$. Define $W_r = V \cap w^{-1} V \cap \dots \cap w^{-r} V$. For each $r \ge 1$, both $W_r$ and $w^{-1} W_r$ lie inside $w^{-1} W_{r-1}$ with codimension $c_r = \dim(W_{r-1}) - \dim(W_r)$, so $c_{r+1} = \dim(W_r) - \dim(W_r \cap w^{-1} W_r) \le c_r \le 1$. Thus $\dim(W_{d-1}) \ge d - (d - 1) = 1$. Pick any nonzero $x \in W_{d-1}$; then $x, xw, \dots, xw^{d-1} \in V$. Since $\deg_{\mathbb{F}_q}(w) = 2d + 1 > d - 1$, they form a basis: $V = x \cdot \mathbb{F}_q[w]_{\le d-1}$.

Since $w \in V$, we have $w = x p(w)$ for a nonzero polynomial $p \in \mathbb{F}_q[t]$ of degree $\le d - 1$. Write $u_i = x f_i(w)$ and $v_j = x g_j(w)$ with bases $\{f_i\}, \{g_j\}$ of $\mathbb{F}_q[t]_{\le d-1}$. For all $i \ne j$, $u_i v_j \in V \iff x f_i(w) g_j(w) \in \mathbb{F}_q[w]_{\le d-1} \iff w f_i(w) g_j(w) = p(w) h_{ij}(w)$ for some $h_{ij} \in \mathbb{F}_q[t]_{\le d-1}$. Both sides have degree $\le 2d - 1 < 2d + 1 = \deg_{\mathbb{F}_q}(w)$, so this is an exact polynomial identity $t f_i(t) g_j(t) = p(t) h_{ij}(t)$ in $\mathbb{F}_q[t]$.

Let $S_f = \{i : \deg f_i = d-1\}$ and $S_g = \{j : \deg g_j = d-1\}$ (both nonempty). If $i \in S_f, j \in S_g$ with $i \ne j$, then $\deg(t f_i g_j) = 2d - 1 > \deg(p) + d - 1$, impossible; hence $S_f = S_g = \{i_\infty\}$. Choosing $j \ne i_\infty$ with $\deg g_j = d - 2$ gives $2d - 2 = \deg(t f_{i_\infty} g_j) \le \deg(p) + d - 1$, so $\deg(p) = d - 1$. For every $i \ne i_\infty$, $\deg(t f_i g_i) \le 2d - 3 < \deg(p) + d - 1$, so $u_i v_i \notin V$ forces $p(t) \nmid t f_i(t) g_i(t)$.

Write $p(t) = c \cdot t^{e_0} \prod_{r=1}^s q_r(t)^{e_r}$ into distinct monic irreducibles $q_r \ne t$. For any prime-power factor $Q = q_r^{e_r}$ (or $t^{e_0 - 1}$ when $e_0 \ge 2$), let $a_i = v_q(f_i), b_j = v_q(g_j)$. Since $a_i + b_j \ge e$ for all $i \ne j$, at most ONE index $i_0$ can satisfy $a_{i_0} + b_{i_0} < e$ (otherwise $(a_{i_0}+b_{i_1}) + (a_{i_1}+b_{i_0}) = (a_{i_0}+b_{i_0}) + (a_{i_1}+b_{i_1}) < 2e$, contradiction). Let $s_1$ be the count of degree-1 factors $q_r \ne t$, $s_{\ge 2}$ the count of factors of degree $\ge 2$, and $\delta_0 = \mathbf{1}_{e_0 \ge 2}$. Then:
$$d - 1 \le \delta_0 + s_1 + s_{\ge 2}, \qquad d - 1 = \deg(p) \ge 2\delta_0 + s_1 + 2 s_{\ge 2}.$$
Hence $\delta_0 = s_{\ge 2} = 0$ and $s_1 = d - 1$. Since $|\mathbb{F}_q^\times| = q - 1$, we obtain $d - 1 \le q - 1$, i.e., $k = d + 1 \le q + 1$. $\blacksquare$

## 2. Computational Results Table

| Case | Symmetric Status | Bilinear Status | Method & Proof / Witness | Runtime |
|---|---|---|---|---|
| `(3, 4)_2` | IMPOSSIBLE ($m < 2k-1$) | **IMPOSSIBLE (UNSAT)** | Negative control: PySAT `Cadical195` (`0x13`, 295 vars, 991 clauses) + Prop. 1 | `0.001s` |
| `(3, 5)_2` | EXISTS | **EXISTS (SAT)** | Positive control: PySAT `Cadical195` (`0x25`, `u=v=[1,6,13]`, 64/64 pairs) + C++ exact (`u=v=[1,12,14]`) | `0.002s` / `0.000s` |
| `(4, 7)_2` | IMPOSSIBLE | **EXHAUSTIVELY IMPOSSIBLE** | **Dual-verified:** PySAT `Cadical195` tight UNSAT (`0x83`, 2,043 vars, 7,225 clauses) **AND** C++20 RREF exact (`11,160` subspaces, `0` graph survivors) **AND** Theorem 2 ($4 > 3$) | `2.278s` (SAT) / `0.000s` (C++) |
| `(4, 8)_2` | EXISTS | **EXISTS (genuinely asymmetric $\phi_1 \ne \phi_2$)** | PySAT `Cadical195` (`0x11B`: `u=[1,18,22,83], v=[1,94,4,18]`, 256/256 pairs) + C++ SA (`u=[1,226,235,215], v=[1,53,60,233]`, 256/256 pairs) | `4.779s` (SAT) / `0.02s` (SA) |
| `(5, 9)_2` | IMPOSSIBLE | **EXHAUSTIVELY IMPOSSIBLE** | C++20 RREF exact (`0x211`, all `3,212,592` 4-dim subspaces with $1 \notin V$, `15,876` graph survivors, 0 solutions) **AND** Theorem 2 ($5 > 3$) | `0.139s` |
| `(6, 12)_2` | EXHAUSTIVELY IMPOSSIBLE | **No solution found (SA); $\dim(V)=5$ & AG & subfield cases ruled out; general $\dim(V)=6$ open** | Multi-threaded C++20 SA (`174.3M` steps, `best_E=4`); AG Riemann–Roch gives $m \ge 2k+g-1 = 13$ for bilinear too; all subfield concatenations of $12$ give $k \le 4 < 6$. | `6.02s` (SA) |

## 3. Conclusion

1. **Asymmetric / bilinear RMFEs do NOT beat symmetric RMFEs at `(4, 7)_2` or `(5, 9)_2`:** Both are **exhaustively proved impossible** (computationally and via our elementary Theorem 2, which rules out all bilinear $(k, 2k-1)_q$-RMFEs for $k > q+1$ whenever $2k-1$ is a prime power).
2. **Genuinely asymmetric ($\phi_1 \ne \phi_2$) RMFEs DO exist** once $m \ge m_{\min}^{\mathrm{sym}}(k)$, e.g. at `(4, 8)_2` (`u=[1,18,22,83], v=[1,94,4,18]`, verified on all 256/256 pairs).
3. **At `(6, 12)_2`:** No bilinear RMFE was found; both AG curve constructions ($L(G_1) \cdot L(G_2) \subseteq L(G_1+G_2) \implies m \ge 2k+g-1 = 13$) and all subfield factorizations of $12$ ($k \le 4$) fail to reach `(6, 12)_2`. Exhaustive resolution of the non-structured $\dim(V)=6$ bilinear case at `(6, 12)_2` remains open (search space $4096^{10}$ exceeds CPU brute force).
