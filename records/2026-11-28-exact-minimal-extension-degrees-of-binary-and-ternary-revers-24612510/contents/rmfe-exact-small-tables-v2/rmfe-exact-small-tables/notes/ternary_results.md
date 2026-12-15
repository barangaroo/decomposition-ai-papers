# Deliverable 2: Exact Small-Parameter Table $m_{\min, 3}(k)$ over $\mathbb{F}_3$

**Date:** 2026-11-27  
**Tools:** Exact bit-sliced $\mathbb{F}_3$ C++20 solver (`sat/rmfe_f3_exact.cpp`), AG elliptic curve constructor (`sat/ag_elliptic_f3.py`), independent Python verifier (`sat/build_witnesses.py`).

## 1. Exact Optimal Table for $k = 2, 3, 4, 5, 6$ over $\mathbb{F}_3$

Recall the AG curve bound $m_{\mathrm{AG}, q}(k) = 2k + g_q(k) - 1$, where $g_q(k)$ is the minimum genus $g$ with $N_q(g) \ge k$:
- Over $\mathbb{F}_3$: $N_3(0) = 4$ ($\mathbb{P}^1$), $N_3(1) = 3 + 1 + \lfloor 2\sqrt{3} \rfloor = 7$ (maximal elliptic curve $E: y^2 = x^3 + 2x + 1$).

| $k$ | AG Bound $m_{\mathrm{AG}, 3}(k)$ | Exact $m_{\min, 3}(k)$ | Max Rate $k/m$ | Witness / Impossibility Certificate |
|---|---|---|---|---|
| $2$ | $3$ ($g=0, N_3(0)=4$) | **$3$** | $2/3$ | **`(2,3)_3` EXISTS**: `u=[1, 3]` in $\mathbb{F}_{3^3}$ (`x^3+2x+1`), verified 81/81 pairs; $m \ge 2k-1 = 3$ |
| $3$ | $5$ ($g=0, N_3(0)=4$) | **$5$** | $3/5$ | **`(3,5)_3` EXISTS**: `u=[1, 3, 122]` in $\mathbb{F}_{3^5}$ (`x^5+2x+1`), verified 729/729 pairs; $m \ge 2k-1 = 5$ |
| $4$ | $7$ ($g=0, N_3(0)=4$) | **$7$** | $4/7$ | **`(4,7)_3` EXISTS**: `u=[1, 30, 104, 1231]` in $\mathbb{F}_{3^7}$ (`x^7+2x^2+1`), verified 6,561/6,561 pairs; $m \ge 2k-1 = 7$ |
| $5$ | $10$ ($g=1, N_3(1)=7$) | **$10$** | $1/2$ | **`(5,9)_3` EXHAUSTIVELY IMPOSSIBLE** (`rmfe_f3_exact.cpp`, `x^9+2x^4+1`, `5,395,136` pairs in `0.392s`, **AND** Theorem 2 in `bilinear_results.md`); **`(5,10)_3` EXISTS**: `u=[1, 34, 108, 12328, 24636]` in $\mathbb{F}_{3^{10}}$ (`x^10+x^3+x+2`, `0.037s`, exact basis + 5,000 random pairs) |
| $6$ | $12$ ($g=1, N_3(1)=7$) | **$12$** | $1/2$ | **`(6,11)_3` IMPOSSIBLE** (proved analytically by Theorem 2 in `bilinear_results.md` since $m=11$ is prime and $k=6 > q+1=4$, covering both symmetric and bilinear RMFEs); **`(6,12)_3` EXISTS**: explicit AG witness from $E: y^2 = x^3 + 2x + 1$ (`u=[1, 46414, 396415, 24381, 531319, 292206]` in $\mathbb{F}_{3^{12}}$, `x^12+x^5+x+2`, exact basis + 5,000 random pairs) |

All witnesses (including exact $\mathbb{F}_3$ basis vectors and explicit $\psi$ matrices) are stored in `sat/witnesses.json`.

## 2. Exact Solver Architecture & Symmetry Reduction (`sat/rmfe_f3_exact.cpp`)

1. **Self-certifying $\mathbb{F}_{3^m}$ arithmetic:** Each primitive polynomial $P(x)$ is verified at startup by checking that $x$ has exact multiplicative order $3^m - 1$ modulo $P(x)$.
2. **Bit-sliced $\mathbb{F}_3$ Gaussian elimination:** Each vector is represented as `(uint16_t lo, uint16_t hi)` where $0 \mapsto (0,0), 1 \mapsto (1,0), 2 \mapsto (0,1)$, giving branchless $\mathbb{F}_3$ negation, addition, and pivot reduction.
3. **Exact symmetry breaking over $\mathbb{F}_3$:**
   - Global scaling $u_i \mapsto u_0^{-1} u_i$ sets $u_0 = 1$.
   - Sign-flip invariance ($u_i \mapsto -u_i$ leaves $u_i^2$ unchanged and $V = \mathrm{span}\{u_i u_j : i < j\}$ unchanged) restricts every $u_i$ ($i \ge 1$) to canonical projective representatives $\mathbb{P}(\mathbb{F}_{3^m}^\times)$ (cutting choices per coordinate in half).
   - Projective Frobenius symmetry ($\sigma(x) = x^3$) restricts $u_1$ to canonical projective Frobenius orbit representatives (`pfrob_rep[u_1] == u_1`) and orders $u_1 < u_2 < \dots < u_{k-1}$ with `pfrob_rep[u_i] >= u_1`.
4. **Exact $L^{-1} V_2$ candidate pruning:** When $\dim(V_2) = 3$ and $D = m - k \le 5$, rank-nullity on $(a, b, c) \mapsto (a + b u_1 + c u_2) u_3 \bmod V_2$ guarantees that every valid $u_3$ lies in $\bigcup_{L \in \mathbb{P}(\mathrm{span}\{1, u_1, u_2\})} L^{-1}(V_2 \setminus \{0\})$ with multiplicity $\ge 4$ for $D = 4$ (`(5,9)_3`), reducing $9,841$ candidates to $\le 169$ with zero false negatives.

## 3. Cross-Field Comparison: $\mathbb{F}_2$ vs $\mathbb{F}_3$ (Does the Rate-Break Law Generalize?)

| Regime | $\mathbb{F}_2$ ($q = 2$) | $\mathbb{F}_3$ ($q = 3$) | Governing Law |
|---|---|---|---|
| **Genus-0 regime ($m = 2k - 1$, rate $> 1/2$)** | Holds for $k \le 3$; breaks at **$k = 4$** (`(4,7)_2` IMPOSSIBLE) | Holds for $k \le 4$ (`(4,7)_3` EXISTS!); breaks at **$k = 5$** (`(5,9)_3` IMPOSSIBLE) | **$k \le N_q(0) = q + 1$** (proved analytically for all prime-power $2k-1$ in Theorem 2, both symmetric & bilinear) |
| **Genus-1 regime ($m = 2k$, rate $= 1/2$)** | Holds for $k = 4, 5$; breaks at **$k = 6$** (`(6,12)_2` IMPOSSIBLE, $m_{\min,2}(6) = 13$) | Holds for $k = 5, 6$ (`(5,10)_3, (6,12)_3` EXIST; `(6,11)_3` IMPOSSIBLE), and AG gives `(7,14)_3` | **$k \le N_q(1) = q + 1 + \lfloor 2\sqrt{q} \rfloor$** ($N_2(1)=5$, $N_3(1)=7$; rate $1/2$ predicted to break at $k = 8$ over $\mathbb{F}_3$) |

**Verdict:** Across every tested parameter $k \in \{2, 3, 4, 5, 6\}$ over both $\mathbb{F}_2$ and $\mathbb{F}_3$, the exact minimum extension degree **equals the AG curve bound with zero exceptions**:
$$m_{\min, q}(k) = 2k + g_q(k) - 1 \qquad (q \in \{2, 3\},\; k \in \{2, 3, 4, 5, 6\}).$$
In particular, `(4, 7)_3` exists where `(4, 7)_2` fails, `(5, 9)_3` fails where $k = 5 > N_3(0) = 4$, and `(6, 12)_3` exists where `(6, 12)_2` fails — confirming that the rate-break transitions are governed by the rational point counts $N_q(g)$ of curves over $\mathbb{F}_q$.
