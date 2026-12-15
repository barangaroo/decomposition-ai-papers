# A Sixty-Interval Counterexample to Weak Tiling Problem 4.2 of Kolountzakis, Lev, and Matolcsi (Lean 4 Verified)

**Date:** 2026-12-06  
**Status:** Preprint, not peer reviewed. Formalized and verified in Lean `v4.33.1` + Mathlib `v4.33.1`.

---

## Abstract

We construct an explicit union $\Omega \subset \mathbb{R}$ of $n = 60$ strictly separated open unit intervals with integer endpoints and a locally finite, positive pure point measure $\nu$ on $\mathbb{R}$ (the measure $\nu + \delta_0$ is $1800$-periodic) such that $\mathbf{1}_\Omega * \nu = \mathbf{1}_{\Omega^c}$ almost everywhere, while $\Omega$ admits no proper translational tiling of $\Omega^c$ by any subset $T \subseteq \mathbb{R}$. This gives a negative answer to Problem 4.2 of Kolountzakis, Lev, and Matolcsi (*Analysis Mathematica* 51(4) (2025), 1375–1393; `arXiv:2506.23631v2`, §4), matching the formal statement `WeakTiling.problem_4_2` in `FormalConjectures/Paper/WeakTiling.lean`.

The construction arises from two $30$-element product tiles $A_1, A_2 \subset \mathbb{Z}_{900}$ with disjoint prime-power cyclotomic signatures $S_{A_1} = \{2, 3, 25\}$ and $S_{A_2} = \{4, 9, 5\}$ that share a common positive-definite rational weak complement $w : \mathbb{Z}_{900} \to \mathbb{Q}_{\ge 0}$ with $w(0) = 1$ and common denominator $240$. Interleaving $A_1$ and $A_2$ into even and odd residue classes yields a $60$-element set $A = 2A_1 \cup (2A_2 + 1801) \subset \mathbb{Z}$ whose reduction $A_0 = A \bmod 1800 \subset \mathbb{Z}_{1800}$ admits an explicit positive-definite weak tiling complement $W$ on $\mathbb{Z}_{1800}$ ($\widehat{W} \ge 0$), yet fails the Coven–Meyerowitz condition `(T1)` (having $S_{A_0} = \{2\}$ on $\mathbb{Z}_{1800}$ and no divisor $\Phi_{5^k}$ for any $k \ge 1$) and therefore cannot properly tile $\mathbb{Z}$ or $\mathbb{Z}_{1800}$. As a corollary, $A_0 \subset \mathbb{Z}_{1800}$ also gives a negative answer to Problems 1.1 and 1.2 of Kiss, Londner, Matolcsi, and Somlai (*Discrete Analysis* 2025:18; `arXiv:2411.03854v3`). All convolution identities collapse by the Chinese Remainder Theorem on $\mathbb{Z}_4 \times \mathbb{Z}_9 \times \mathbb{Z}_{25}$ to $16$ rational sums of at most three terms each, and the non-tilability proof is completely elementary and self-contained. Both Theorem 1 (matching `WeakTiling.problem_4_2` verbatim) and Corollary 2 are formalized and kernel-verified in Lean `v4.33.1` with Mathlib `v4.33.1` using only the standard axioms `[propext, Classical.choice, Quot.sound]`.

---

## 1. Problem Statement and Prior Context

Following Kolountzakis, Lev, and Matolcsi [KLM25, Definition 1.1] and `FormalConjectures/Paper/WeakTiling.lean`:

- A set $\Omega \subseteq \mathbb{R}$ is a **union of $n$ intervals** (`IsUnionOfNIntervals n Ω`) if there exist $a_0 < b_0 < a_1 < b_1 < \dots < a_{n-1} < b_{n-1}$ in $\mathbb{R}$ such that $\Omega = \bigcup_{i=0}^{n-1} (a_i, b_i)$.
- A positive, locally finite Borel measure $\nu$ on $\mathbb{R}$ is a **weak tiling measure** for a bounded measurable set $\Omega \subset \mathbb{R}$ (`IsWeakTilingMeasure Ω ν`) if
  $$\int_{\mathbb{R}} \mathbf{1}_\Omega(x - t)\, d\nu(t) = \mathbf{1}_{\Omega^c}(x) \quad \text{for Lebesgue-a.e. } x \in \mathbb{R}.$$
- A subset $T \subseteq \mathbb{R}$ specifies a **proper tiling** of $\Omega^c$ (`IsProperTiling Ω T`) if the measure $\nu_T = \sum_{t \in T} \delta_t$ is a weak tiling measure for $\Omega$.

**Problem 4.2 ([KLM25, §4], `WeakTiling.problem_4_2`).** *Let $\Omega \subset \mathbb{R}$ be a union of $n \ge 3$ strictly separated nondegenerate open intervals. If $\Omega$ admits a weak tiling measure $\nu$ for $\Omega^c$, must there exist $T \subseteq \mathbb{R}$ such that $T$ properly tiles $\Omega^c$?*

**Prior context (literature searches dated 2026-12-05 and 2026-12-06 across arXiv, OpenAlex, Zenodo, GitHub, and web):**

- For $n = 1$ and $n = 2$ intervals, weak tiling implies proper tiling [KLM25, Theorems 3.9 and 3.11].
- For $n = 3$ unit intervals of equal length, weak tiling implies proper tiling and spectrality [CFKL26, Theorem 1.5].
- For every finite $A \subset \mathbb{Z}$, existence of an anchored weak tiling on $\mathbb{Z}$ implies existence of a periodic anchored weak tiling [LS26].
- In cyclic groups $\mathbb{Z}_N$ with $N = p^n q$ or $N = pqr$ ($p, q, r$ distinct primes), weak tiling implies proper tiling [DL26].
- Stronger spectral hypotheses imply proper tiling for $n = 4$ intervals [Bel26, Theorem 1.1] (following earlier results for $n \le 3$ intervals cited in [CFKL26, §1] and [Bel26, §1]).
- Problems 4.1 and 4.3 of [KLM25, §4] were answered positively and negatively respectively in Lean 4 by Kitamura [Kit26] (and Problem 4.3 independently by Bell [Bel26, §9]). A weak tile that is neither spectral nor a proper tile was constructed in [KLMS26], and a non-positive-definite weak complement failing `(T2)` for a proper tile in $\mathbb{Z}_{180}$ was constructed in [KMMS26, Theorem 1.3 and Theorem 5.1]. We found no earlier proof or counterexample to Problem 4.2 of [KLM25] or to Problems 1.1–1.2 of [KLMS25] in the searched sources as of 2026-12-06 (arXiv, OpenAlex citers of `arXiv:2506.23631`, Zenodo, GitHub `formal-conjectures`, and the web); this is not a claim of priority.

---

## 2. Explicit Construction

### 2.1. The two $30$-element product sets $A_1, A_2 \subset \{0, \dots, 899\}$

Define two subsets $A_1, A_2 \subset \{0, 1, \dots, 899\}$ by
$$A_1 := \bigl\{(225 a + 100 b + 180 c) \bmod 900 : a \in \{0, 1\},\; b \in \{0, 1, 2\},\; c \in \{0, 1, 2, 3, 4\}\bigr\},$$
$$A_2 := \bigl\{(450 a + 300 b + 576 c) \bmod 900 : a \in \{0, 1\},\; b \in \{0, 1, 2\},\; c \in \{0, 1, 2, 3, 4\}\bigr\}.$$

Under the Chinese Remainder Theorem isomorphism $\varphi : \mathbb{Z}_{900} \xrightarrow{\;\sim\;} \mathbb{Z}_4 \times \mathbb{Z}_9 \times \mathbb{Z}_{25}$, $x \mapsto (x \bmod 4,\, x \bmod 9,\, x \bmod 25)$, the generators satisfy
$$\begin{aligned}
\varphi(225) &= (1, 0, 0), & \varphi(100) &= (0, 1, 0), & \varphi(180) &= (0, 0, 5), \\
\varphi(450) &= (2, 0, 0), & \varphi(300) &= (0, 3, 0), & \varphi(576) &= (0, 0, 1).
\end{aligned}$$
Hence $|A_1| = |A_2| = 2 \cdot 3 \cdot 5 = 30$, and their images in $\mathbb{Z}_4 \times \mathbb{Z}_9 \times \mathbb{Z}_{25}$ are the direct products
$$\varphi(A_1) = \{0, 1\} \times \{0, 1, 2\} \times \{0, 5, 10, 15, 20\},$$
$$\varphi(A_2) = \{0, 2\} \times \{0, 3, 6\} \times \{0, 1, 2, 3, 4\}.$$

Explicitly, in ascending order:
$$A_1 = \{0, 20, 45, 65, 100, 145, 180, 200, 225, 245, 280, 325, 360, 380, 405, 425, 460, 505, 540, 560, 585, 605, 640, 685, 720, 740, 765, 785, 820, 865\},$$
$$A_2 = \{0, 54, 78, 102, 126, 150, 204, 228, 252, 276, 300, 354, 378, 402, 426, 450, 504, 528, 552, 576, 600, 654, 678, 702, 726, 750, 804, 828, 852, 876\}.$$

### 2.2. The $60$-interval set $\Omega \subset \mathbb{R}$

Define the $60$-element integer set
$$A := \{2x : x \in A_1\} \;\cup\; \{2y + 1801 : y \in A_2\} \;\subset\; \{0, 1, \dots, 3553\},$$
and let
$$\Omega := \bigcup_{a \in A} (a, a + 1) \;\subset\; (0, 3554).$$

Every element of $2A_1$ is even and lies in $[0, 1730]$; every element of $2A_2 + 1801$ is odd and lies in $[1801, 3553]$. In fact, consecutive sorted elements $a_0 < a_1 < \dots < a_{59}$ of $A$ satisfy $a_{i+1} - a_i \ge 40 > 1$ for every $0 \le i \le 58$ (explicitly, the minimum gap in $A_1$ is $20$, giving gap $40$ in $2A_1$; the minimum gap in $A_2$ is $24$, giving gap $48$ in $2A_2 + 1801$; and $1801 - 1730 = 71$). Consequently, setting $b_i = a_i + 1$ gives $a_i < b_i$ for all $i$ and $b_i < a_j$ for all $i < j$, so `IsUnionOfNIntervals 60 Ω` holds with $3 \le 60$.

### 2.3. The common positive-definite weak weight $w$ on $\mathbb{Z}_{900}$ and measure $\nu$ on $\mathbb{R}$

For a prime $p$ and $x \in \mathbb{Z}_{p^2}$, define the truncated $p$-adic valuation
$$v_p(x) := \begin{cases} 2 & \text{if } x \equiv 0 \pmod{p^2}, \\ 1 & \text{if } p \mid x \text{ and } x \not\equiv 0 \pmod{p^2}, \\ 0 & \text{if } p \nmid x. \end{cases}$$
For $m \in \mathbb{Z}_{900}$, $\gcd(m, 900) = 2^{v_2(m)} 3^{v_3(m)} 5^{v_5(m)}$. Define $w : \mathbb{Z}_{900} \to \mathbb{Q}_{\ge 0}$ by $w(m) := \widetilde{w}(v_2(m), v_3(m), v_5(m))$, where $\widetilde{w} : \{0, 1, 2\}^3 \to \mathbb{Q}_{\ge 0}$ takes the following $11$ nonzero values and is $0$ on the remaining $16$ triples:

| $(v_2, v_3, v_5)$ | $g = \gcd(m, 900)$ | $w(m)$ | $240\, w(m)$ |
|---|---:|---:|---:|
| $(0, 0, 0),\; (1, 0, 0),\; (2, 0, 0)$ | $1, 2, 4$ | $1/24$ | $10$ |
| $(0, 1, 0),\; (0, 2, 0)$ | $3, 9$ | $1/30$ | $8$ |
| $(0, 1, 1),\; (0, 1, 2)$ | $15, 75$ | $1/20$ | $12$ |
| $(1, 1, 1),\; (2, 1, 1)$ | $30, 60$ | $3/16$ | $45$ |
| $(1, 2, 1)$ | $90$ | $1/4$ | $60$ |
| $(2, 2, 2)$ | $900$ | $1$ | $240$ |
| all other $16$ triples | $5, 6, 10, 12, 18, 20, 25, 36, 45, 50, 100, 150, 180, 225, 300, 450$ | $0$ | $0$ |

On $\mathbb{Z}_{1800}$, define $W : \mathbb{Z}_{1800} \to \mathbb{Q}_{\ge 0}$ by
$$W(2m) := w(m \bmod 900), \qquad W(2m + 1) := 0.$$
Define the positive Borel measure $\nu$ on $\mathbb{R}$ by
$$\nu := \sum_{m \in \mathbb{Z} \setminus \{0\}} w(m \bmod 900)\, \delta_{2m}.$$
The measure $\nu$ itself is not periodic, because its atom at $0$ is omitted; the measure $\nu + \delta_0 = \sum_{m \in \mathbb{Z}} w(m \bmod 900)\, \delta_{2m}$ is $1800$-periodic. This periodicity statement is prose only and is not formalised in Lean.

---

## 3. Main Results

**Theorem 1 (Negative answer to Kolountzakis–Lev–Matolcsi Problem 4.2).**
*Let $\Omega = \bigcup_{a \in A} (a, a + 1)$ and $\nu = \sum_{m \in \mathbb{Z} \setminus \{0\}} w(m \bmod 900)\,\delta_{2m}$ be as in Section 2. Then:*

1. *$\Omega$ is a union of $n = 60 \ge 3$ strictly separated nondegenerate open intervals (`IsUnionOfNIntervals 60 Ω`).*
2. *$\nu$ is a positive, locally finite Borel measure satisfying $\mathbf{1}_\Omega * \nu = \mathbf{1}_{\Omega^c}$ almost everywhere on $\mathbb{R}$ (`IsWeakTilingMeasure Ω ν`).*
3. *There is no subset $T \subseteq \mathbb{R}$ such that $\mathbf{1}_\Omega * \delta_T = \mathbf{1}_{\Omega^c}$ almost everywhere on $\mathbb{R}$ ($\neg \exists T \subseteq \mathbb{R},\; \mathrm{IsProperTiling}\;\Omega\;T$).*

*In particular, `WeakTiling.problem_4_2` is false.*

**Corollary 2 (Negative answer to Kiss–Londner–Matolcsi–Somlai Problems 1.1 and 1.2).**
*Let $A_0 := A \bmod 1800 = \{2x : x \in A_1\} \cup \{2y + 1 : y \in A_2\} \subset \mathbb{Z}_{1800}$ ($|A_0| = 60$) and let $W : \mathbb{Z}_{1800} \to \mathbb{Q}_{\ge 0}$ be as in Section 2.3. Then:*

1. *$W \ge 0$, $W(0) = 1$, $\widehat{W}(\xi) \ge 0$ for every $\xi \in \mathbb{Z}_{1800}$ (so $W$ is a positive-definite weak tiling complement of $A_0$ on $\mathbb{Z}_{1800}$ in the sense of [KLMS25, Definition 1.3]), and $\mathbf{1}_{A_0} * W = \mathbf{1}_{\mathbb{Z}_{1800}}$.*
2. *Both $A_0$ and the mask polynomial $P_W(X) := \sum_{z=0}^{1799} W(z) X^z$ fail the Coven–Meyerowitz condition `(T1)` on $\mathbb{Z}_{1800}$ (as defined in [KLMS25, §1.1]): among prime powers dividing $1800$, $S_{A_0} = \{2\}$ with $\prod_{s \in S_{A_0}} \Phi_s(1) = 2 \neq 60 = |A_0|$, while $S_{P_W} = \{4, 8, 3, 9, 5, 25\}$ with $\prod_{s \in S_{P_W}} \Phi_s(1) = 900 \neq 30 = P_W(1)$.*
3. *$A_0$ admits no translational tiling complement in $\mathbb{Z}_{1800}$ and no translational tiling complement in $\mathbb{Z}$.*

---

## 4. Proofs

### 4.1. Proof of Theorem 1(2): Weak tiling by $16$ factored CRT sums

**Lemma 1 (Common weak complement on $\mathbb{Z}_{900}$).**
*For every $q \in \mathbb{Z}_{900}$,*
$$\sum_{a \in A_1} w((q - a) \bmod 900) = 1 \qquad \text{and} \qquad \sum_{a \in A_2} w((q - a) \bmod 900) = 1.$$

*Proof.* Write $\varphi(q) = (u, v, z) \in \mathbb{Z}_4 \times \mathbb{Z}_9 \times \mathbb{Z}_{25}$. Because $\varphi(A_1) = A_{1,2} \times A_{1,3} \times A_{1,5}$ and $\varphi(A_2) = A_{2,2} \times A_{2,3} \times A_{2,5}$ are Cartesian products and $w(m) = \widetilde{w}(v_2(m), v_3(m), v_5(m))$, the convolution sum for $A_s$ ($s \in \{1, 2\}$) equals
$$\sum_{i, j, k \in \{0, 1, 2\}} N_{s,2}(u; i)\, N_{s,3}(v; j)\, N_{s,5}(z; k)\, \widetilde{w}(i, j, k),$$
where $N_{s,p}(r; t) := \#\{a \in A_{s,p} : v_p(r - a) = t\}$ for $t \in \{0, 1, 2\}$.

Direct inspection on each coordinate factor shows that each vector $\bigl(N_{s,p}(r; 0),\, N_{s,p}(r; 1),\, N_{s,p}(r; 2)\bigr)$ takes only two values:

- **For $A_1 = \{0, 1\} \times \{0, 1, 2\} \times \{0, 5, 10, 15, 20\}$:**
  - $p = 2$: as $a$ ranges over $\{0, 1\}$, $u - a \bmod 4$ takes one odd and one even residue; the even residue is $0 \bmod 4$ iff $u \in \{0, 1\}$ and $2 \bmod 4$ iff $u \in \{2, 3\}$. Thus
    $$N_{1,2}(u; \cdot) = \begin{cases} (1, 0, 1) & \text{if } u \in \{0, 1\}, \\ (1, 1, 0) & \text{if } u \in \{2, 3\}. \end{cases}$$
  - $p = 3$: as $a$ ranges over $\{0, 1, 2\}$, $v - a \bmod 9$ hits two non-multiples of $3$ and one multiple of $3$, which is $0 \bmod 9$ iff $v \in \{0, 1, 2\}$ and $3$ or $6 \bmod 9$ iff $v \in \{3, \dots, 8\}$. Thus
    $$N_{1,3}(v; \cdot) = \begin{cases} (2, 0, 1) & \text{if } v \in \{0, 1, 2\}, \\ (2, 1, 0) & \text{if } v \in \{3, \dots, 8\}. \end{cases}$$
  - $p = 5$: as $a$ ranges over $5\mathbb{Z}_{25}$, $z - a \bmod 25$ runs over all five elements of $5\mathbb{Z}_{25}$ when $5 \mid z$, and over five non-multiples of $5$ when $5 \nmid z$. Thus
    $$N_{1,5}(z; \cdot) = \begin{cases} (0, 4, 1) & \text{if } 5 \mid z, \\ (5, 0, 0) & \text{if } 5 \nmid z. \end{cases}$$

Evaluating the sum over all $2 \times 2 \times 2 = 8$ combinations of $(u, v, z)$ (listing only terms with nonzero multiplicity and nonzero $\widetilde{w}$):

1. $u \in \{0,1\}$, $v \in \{0,1,2\}$, $5 \mid z$: $1 \cdot \widetilde{w}(2,2,2) = 1 \cdot 1 = 1$.
2. $u \in \{2,3\}$, $v \in \{0,1,2\}$, $5 \mid z$: $4 \cdot \widetilde{w}(1,2,1) = 4 \cdot \tfrac{1}{4} = 1$.
3. $u \in \{0,1\}$, $v \in \{3..8\}$, $5 \mid z$: $4 \cdot \widetilde{w}(0,1,1) + 1 \cdot \widetilde{w}(0,1,2) + 4 \cdot \widetilde{w}(2,1,1) = \tfrac{4}{20} + \tfrac{1}{20} + \tfrac{12}{16} = \tfrac{1}{4} + \tfrac{3}{4} = 1$.
4. $u \in \{2,3\}$, $v \in \{3..8\}$, $5 \mid z$: $4 \cdot \widetilde{w}(0,1,1) + 1 \cdot \widetilde{w}(0,1,2) + 4 \cdot \widetilde{w}(1,1,1) = \tfrac{4}{20} + \tfrac{1}{20} + \tfrac{12}{16} = \tfrac{1}{4} + \tfrac{3}{4} = 1$.
5. $u \in \{0,1\}$, $v \in \{0,1,2\}$, $5 \nmid z$: $10 \cdot \widetilde{w}(0,0,0) + 5 \cdot \widetilde{w}(0,2,0) + 10 \cdot \widetilde{w}(2,0,0) = \tfrac{10}{24} + \tfrac{5}{30} + \tfrac{10}{24} = \tfrac{5}{6} + \tfrac{1}{6} = 1$.
6. $u \in \{0,1\}$, $v \in \{3..8\}$, $5 \nmid z$: $10 \cdot \widetilde{w}(0,0,0) + 5 \cdot \widetilde{w}(0,1,0) + 10 \cdot \widetilde{w}(2,0,0) = \tfrac{10}{24} + \tfrac{5}{30} + \tfrac{10}{24} = \tfrac{5}{6} + \tfrac{1}{6} = 1$.
7. $u \in \{2,3\}$, $v \in \{0,1,2\}$, $5 \nmid z$: $10 \cdot \widetilde{w}(0,0,0) + 5 \cdot \widetilde{w}(0,2,0) + 10 \cdot \widetilde{w}(1,0,0) = \tfrac{10}{24} + \tfrac{5}{30} + \tfrac{10}{24} = \tfrac{5}{6} + \tfrac{1}{6} = 1$.
8. $u \in \{2,3\}$, $v \in \{3..8\}$, $5 \nmid z$: $10 \cdot \widetilde{w}(0,0,0) + 5 \cdot \widetilde{w}(0,1,0) + 10 \cdot \widetilde{w}(1,0,0) = \tfrac{10}{24} + \tfrac{5}{30} + \tfrac{10}{24} = \tfrac{5}{6} + \tfrac{1}{6} = 1$.

- **For $A_2 = \{0, 2\} \times \{0, 3, 6\} \times \{0, 1, 2, 3, 4\}$:**
  - $p = 2$: $N_{2,2}(u; \cdot) = (0, 1, 1)$ if $2 \mid u$, and $(2, 0, 0)$ if $2 \nmid u$.
  - $p = 3$: $N_{2,3}(v; \cdot) = (0, 2, 1)$ if $3 \mid v$, and $(3, 0, 0)$ if $3 \nmid v$.
  - $p = 5$: $z - \{0, 1, 2, 3, 4\} \bmod 25$ hits four non-multiples of $5$ and one multiple of $5$, which is $0 \bmod 25$ iff $z \in \{0, 1, 2, 3, 4\}$. Thus $N_{2,5}(z; \cdot) = (4, 0, 1)$ if $z \in \{0..4\}$, and $(4, 1, 0)$ if $z \in \{5..24\}$.

Evaluating all $2 \times 2 \times 2 = 8$ combinations:

1. $2 \mid u$, $3 \mid v$, $z \in \{0..4\}$: $1 \cdot \widetilde{w}(2,2,2) = 1 \cdot 1 = 1$.
2. $2 \mid u$, $3 \mid v$, $z \in \{5..24\}$: $2 \cdot \widetilde{w}(1,1,1) + 1 \cdot \widetilde{w}(1,2,1) + 2 \cdot \widetilde{w}(2,1,1) = \tfrac{6}{16} + \tfrac{1}{4} + \tfrac{6}{16} = \tfrac{3}{4} + \tfrac{1}{4} = 1$.
3. $2 \mid u$, $3 \nmid v$, $z \in \{0..4\}$: $12 \cdot \widetilde{w}(1,0,0) + 12 \cdot \widetilde{w}(2,0,0) = \tfrac{12}{24} + \tfrac{12}{24} = 1$.
4. $2 \mid u$, $3 \nmid v$, $z \in \{5..24\}$: $12 \cdot \widetilde{w}(1,0,0) + 12 \cdot \widetilde{w}(2,0,0) = \tfrac{12}{24} + \tfrac{12}{24} = 1$.
5. $2 \nmid u$, $3 \mid v$, $z \in \{0..4\}$: $16 \cdot \widetilde{w}(0,1,0) + 4 \cdot \widetilde{w}(0,1,2) + 8 \cdot \widetilde{w}(0,2,0) = \tfrac{16}{30} + \tfrac{4}{20} + \tfrac{8}{30} = \tfrac{4}{5} + \tfrac{1}{5} = 1$.
6. $2 \nmid u$, $3 \mid v$, $z \in \{5..24\}$: $16 \cdot \widetilde{w}(0,1,0) + 4 \cdot \widetilde{w}(0,1,1) + 8 \cdot \widetilde{w}(0,2,0) = \tfrac{16}{30} + \tfrac{4}{20} + \tfrac{8}{30} = \tfrac{4}{5} + \tfrac{1}{5} = 1$.
7. $2 \nmid u$, $3 \nmid v$, $z \in \{0..4\}$: $24 \cdot \widetilde{w}(0,0,0) = \tfrac{24}{24} = 1$.
8. $2 \nmid u$, $3 \nmid v$, $z \in \{5..24\}$: $24 \cdot \widetilde{w}(0,0,0) = \tfrac{24}{24} = 1$.

All $16$ cases equal $1$, proving Lemma 1. $\square$

*Proof of Theorem 1(2).* The set $\Omega \subset (0, 3554)$ is bounded and open, hence Borel measurable. Because $0 \le w(m \bmod 900) \le 1$ and any open interval $(x - 1, x + 1)$ of length $2$ contains at most one even integer $2m$, we have $\nu((x - 1, x + 1)) \le 1 < \infty$ for every $x \in \mathbb{R}$, so $\nu$ is a positive, locally finite Borel measure.

Let $x \in \mathbb{R} \setminus \mathbb{Z}$ (the complement $\mathbb{Z}$ is countable and has Lebesgue measure zero), and put $k = \lfloor x \rfloor \in \mathbb{Z}$. For any integer $t \in \mathbb{Z}$, we have $x - t \in \Omega = \bigcup_{a \in A} (a, a + 1)$ if and only if $k - t \in A$. In particular, only finitely many atoms $t = 2m$ ($m \in \mathbb{Z} \setminus \{0\}$) satisfy $x - t \in \Omega$, so
$$\int_{\mathbb{R}} \mathbf{1}_\Omega(x - t)\, d\nu(t) = \sum_{\substack{m \in \mathbb{Z} \setminus \{0\} \\ k - 2m \in A}} w(m \bmod 900) = \left(\sum_{\substack{m \in \mathbb{Z} \\ k - 2m \in A}} w(m \bmod 900)\right) - \mathbf{1}_A(k)\, w(0).$$
Since $w(0) = 1$ and $\mathbf{1}_A(k) = \mathbf{1}_\Omega(x)$ for $x \notin \mathbb{Z}$, it remains to check that the unrestricted sum equals $1$:

- If $k = 2q$ is even, then $k - 2m \in A \iff 2(q - m) \in 2A_1 \iff q - m \in A_1$, i.e. $m = q - a_1$ with $a_1 \in A_1$. The sum is $\sum_{a_1 \in A_1} w((q - a_1) \bmod 900) = 1$ by Lemma 1.
- If $k = 2q + 1$ is odd, then $k - 2m \in A \iff 2(q - m) + 1 \in 2A_2 + 1801 \iff q - 900 - m \in A_2$, i.e. $m = q - 900 - a_2$ with $a_2 \in A_2$. Since $(q - 900 - a_2) \equiv q - a_2 \pmod{900}$, the sum is $\sum_{a_2 \in A_2} w((q - a_2) \bmod 900) = 1$ by Lemma 1.

Thus $\int_{\mathbb{R}} \mathbf{1}_\Omega(x - t)\, d\nu(t) = 1 - \mathbf{1}_\Omega(x) = \mathbf{1}_{\Omega^c}(x)$ for every $x \in \mathbb{R} \setminus \mathbb{Z}$, hence a.e. on $\mathbb{R}$. $\square$

---

### 4.2. Proof of Theorem 1(3): Nonexistence of any proper tiling $T \subseteq \mathbb{R}$

Assume for contradiction that there exists $T \subseteq \mathbb{R}$ such that `IsProperTiling Ω T`, i.e., $\nu_T = \sum_{t \in T} \delta_t$ satisfies `IsWeakTilingMeasure Ω ν_T`. We reach a contradiction in four elementary steps.

**Step 1 (Reduction to an integer tiling $A \oplus T' = \mathbb{Z}$).**
Because $\nu_T$ is locally finite, every point $x \in \mathbb{R}$ has an open neighborhood $U_x$ with $\nu_T(U_x) < \infty$, so $T \cap U_x$ is finite. Hence $T$ is locally finite in $\mathbb{R}$ (every bounded set intersects $T$ in finitely many points).

If $0 \in T$, then for every $x \in (0, 1) \subset \Omega$ we have $\int \mathbf{1}_\Omega(x - t)\, d\nu_T(t) \ge \mathbf{1}_\Omega(x - 0) = 1$, contradicting $\int \mathbf{1}_\Omega(x - t)\, d\nu_T(t) = \mathbf{1}_{\Omega^c}(x) = 0$ a.e. on $(0, 1)$. Hence $0 \notin T$. Put $T' := T \cup \{0\}$ and $\mu := \delta_0 + \nu_T = \sum_{t \in T'} \delta_t$. Because $T'$ is locally finite and $\Omega \subset (0, 3554)$ is bounded, for every $x \in \mathbb{R}$ only finitely many $t \in T'$ lie in $(x - 3554, x)$, so the Bochner integral $\int_{\mathbb{R}} \mathbf{1}_\Omega(x - t)\, d\mu(t)$ reduces to a finite sum and
$$\sum_{t \in T'} \mathbf{1}_\Omega(x - t) = \sum_{t \in T'} \sum_{a \in A} \mathbf{1}_{(t + a, t + a + 1)}(x) = 1 \quad \text{for a.e. } x \in \mathbb{R}.$$

Consider the indexed family of unit open intervals $\{(t + a, t + a + 1) : (t, a) \in T' \times A\}$. If $(t_1 + a_1, t_1 + a_1 + 1) \cap (t_2 + a_2, t_2 + a_2 + 1) \neq \emptyset$ for $(t_1, a_1) \neq (t_2, a_2)$, then $t_1 \neq t_2$ (as distinct elements of $A$ differ by at least $40 > 1$), and their intersection is a nonempty open interval $J$ of positive Lebesgue measure on which the sum $\sum_{t \in T'} \mathbf{1}_\Omega(x - t) \ge 2$, a contradiction. Therefore:

1. the map $(t, a) \mapsto t + a$ from $T' \times A$ onto $E := \{t + a : t \in T',\, a \in A\}$ is bijective, and
2. any two distinct elements $e_1, e_2 \in E$ satisfy $|e_1 - e_2| \ge 1$.

Moreover, $E$ is locally finite (as $T'$ is locally finite and $A$ is finite). We show that $e \in E \implies e + 1 \in E$ and $e - 1 \in E$:

- *Right step:* Let $e \in E$ and put $S := E \cap [e + 1, e + 2)$ (a finite set). Any $e' \in E$ whose interval $(e', e' + 1)$ meets $(e + 1, e + 2)$ must satisfy $e < e' < e + 2$; since $|e' - e| \ge 1$ for $e' \neq e$, this forces $e' \in S$. If $S = \emptyset$, then $(e + 1, e + 2)$ is disjoint from $\bigcup_{e' \in E} (e', e' + 1)$, contradicting that the indicator sum equals $1$ a.e. Hence $S \neq \emptyset$; let $v := \min S \in [e + 1, e + 2)$. If $v > e + 1$, then the nonempty open interval $(e + 1, v)$ is disjoint from $(e', e' + 1)$ for every $e' \in E$ (if $e' \le e$ then $e' + 1 \le e + 1$; if $e' > e$ then $e' \in [e + 1, \infty)$, so either $e' \in S$ giving $e' \ge v$, or $e' \ge e + 2 > v$), again contradicting a.e. equality to $1$. Therefore $v = e + 1 \in E$.
- *Left step:* Symmetrically, put $S' := E \cap (e - 2, e - 1]$. Any $e' \in E$ with $(e', e' + 1) \cap (e - 1, e) \neq \emptyset$ lies in $S'$. Thus $S' \neq \emptyset$, and $u := \max S' \le e - 1$ cannot satisfy $u < e - 1$ lest the nonempty open interval $(u + 1, e)$ be disjoint from $\bigcup_{e' \in E} (e', e' + 1)$. Hence $u = e - 1 \in E$.

Since $0 \in T'$ and $0 \in A$, we have $0 \in E$. By induction in both directions, $\mathbb{Z} \subseteq E$. Conversely, for any $e \in E$, the integer $n = \lfloor e \rfloor$ lies in $E$ and satisfies $|e - n| < 1$, forcing $e = n \in \mathbb{Z}$. Hence $E = \mathbb{Z}$. In particular, for every $t \in T'$, $t = t + 0 \in E = \mathbb{Z}$, so $T' \subseteq \mathbb{Z}$, and the bijection $T' \times A \to E = \mathbb{Z}$ means $A \oplus T' = \mathbb{Z}$ (every integer $n$ is uniquely expressible as $a + t$ with $a \in A$ and $t \in T'$).

**Step 2 (Periodicity of $T'$, Newman's pigeonhole argument).**
Let $D := \max(A) = 3553$. Note that $0 \in A$, $D \in A$, and $A \subseteq \{0, 1, \dots, D\}$. For each $n \in \mathbb{Z}$, define the finite window
$$S_n := \{j \in \{0, 1, \dots, D - 1\} : n + j \in T'\} \subseteq \{0, 1, \dots, D - 1\}.$$
Because $A \oplus T' = \mathbb{Z}$, the unique representation of $n + D = a + t$ ($a \in A$, $t \in T'$) satisfies $t \in [n, n + D]$. Therefore:

- $n + D \in T'$ (corresponding to $a = 0$) holds if and only if no $a \in A \setminus \{0\}$ satisfies $n + D - a \in T'$; since $D - a \in \{0, \dots, D - 1\}$, this is uniquely determined by $S_n$. Thus $S_{n+1}$ is uniquely determined by $S_n$.
- Symmetrically, $n \in T'$ (corresponding to $a = D$) holds if and only if no $a \in A \setminus \{D\}$ satisfies $n + D - a \in T'$; since $D - a \in \{1, \dots, D\}$, this is uniquely determined by $S_{n+1}$. Thus $S_n$ is uniquely determined by $S_{n+1}$.

Since $\{0, 1, \dots, D - 1\}$ has $2^D$ subsets, the pigeonhole principle yields integers $0 \le n_1 < n_2 \le 2^D$ with $S_{n_1} = S_{n_2}$. Setting $L := n_2 - n_1 \ge 1$, induction in both directions gives $S_{m + L} = S_m$ for all $m \in \mathbb{Z}$, and hence $m \in T' \iff m + L \in T'$ for all $m \in \mathbb{Z}$.

**Step 3 (Polynomial congruence).**
Let $B := T' \cap \{0, 1, \dots, L - 1\}$. Because $T' = B + L\mathbb{Z}$ and $A \oplus T' = \mathbb{Z}$, every residue $r \in \{0, 1, \dots, L - 1\}$ has a unique representation $r \equiv a + b \pmod{L}$ with $a \in A$ and $b \in B$:

- *Existence:* Write $r = a + t$ with $a \in A, t \in T'$, and write $t = b + qL$ with $b \in \{0, \dots, L - 1\}$ and $q \in \mathbb{Z}$; then $b = t - qL \in B$ and $a + b \equiv r \pmod{L}$.
- *Uniqueness:* If $a_1 + b_1 \equiv a_2 + b_2 \pmod{L}$, write $a_1 + b_1 = a_2 + (b_2 + qL)$ with $b_2 + qL \in T'$; uniqueness in $A \oplus T' = \mathbb{Z}$ forces $a_1 = a_2$ and $b_1 = b_2 + qL$, and $0 \le b_1, b_2 < L$ forces $q = 0$ and $b_1 = b_2$.

In particular,
$$60\,|B| = |A|\,|B| = L.$$
Define the mask polynomials $A(X) := \sum_{a \in A} X^a \in \mathbb{Z}[X]$ and $B(X) := \sum_{b \in B} X^b \in \mathbb{Z}[X]$. For each $(a, b) \in A \times B$, writing $a + b = r + q_{a,b} L$ with $0 \le r < L$ and $q_{a,b} \in \mathbb{Z}_{\ge 0}$ gives $X^{a+b} - X^r = X^r (X^{q_{a,b} L} - 1) \in (X^L - 1)\mathbb{Z}[X]$. Summing over all $(a, b) \in A \times B$ yields
$$A(X) B(X) \equiv 1 + X + \dots + X^{L-1} \pmod{X^L - 1} \quad \text{in } \mathbb{Z}[X].$$

**Step 4 (Prime-power contradiction at $p = 5$).**
Since $60\,|B| = L$ and $5 \parallel 60$, the $5$-adic valuation $e := v_5(L)$ satisfies $e \ge 1$ and $v_5(|B|) = e - 1$; in particular, $5^e \nmid |B|$.

**Lemma 2 (Non-divisibility by $\Phi_{5^k}$).**
*For every integer $k \ge 1$, the cyclotomic polynomial $\Phi_{5^k}(X) = \sum_{j=0}^{4} X^{j \cdot 5^{k-1}}$ does not divide $A(X)$ in $\mathbb{Q}[X]$.*

*Proof.* Fix $k \ge 1$ and set $d := 5^k$, $s := 5^{k-1}$. For $0 \le j < d$, let $c_j := \#\{a \in A : a \equiv j \pmod{d}\}$. Then $A(X) \equiv \sum_{j=0}^{d-1} c_j X^j \pmod{X^d - 1}$, and since $\Phi_d(X) \mid (X^d - 1)$, we have $\Phi_d(X) \mid A(X)$ in $\mathbb{Q}[X]$ if and only if $\Phi_d(X) \mid \sum_{j=0}^{d-1} c_j X^j$. Replacing $X^{4s}$ by $-(1 + X^s + X^{2s} + X^{3s})$ modulo $\Phi_d(X)$ reduces $\sum_{j=0}^{d-1} c_j X^j$ to the polynomial
$$R_k(X) := \sum_{r=0}^{s-1} \sum_{t=0}^{3} \bigl(c_{r + ts} - c_{r + 4s}\bigr) X^{r + ts},$$
which has $\deg(R_k) < 4s = \deg(\Phi_d)$. Hence $\Phi_d(X) \mid A(X)$ in $\mathbb{Q}[X]$ if and only if $R_k \equiv 0$, i.e., if and only if for every $r \in \{0, \dots, s - 1\}$ all five counts $c_{r + ts}$ ($t = 0, 1, 2, 3, 4$) are equal.

Evaluating at $r = 0$ directly on the $60$-element set $A$ gives the following unequal counts:

- **$k = 1$ ($d = 5, s = 1$):** Every element of $2A_1$ is divisible by $5$ ($30$ elements), whereas $2A_2 + 1801$ has $6$ elements in each residue class modulo $5$. Hence $(c_0, c_1, c_2, c_3, c_4) = (36, 6, 6, 6, 6)$, so $c_0 = 36 \neq 6 = c_1$.
- **$k = 2$ ($d = 25, s = 5$):** Every element of $2A_1$ contributes $6$ elements to each of $\{0, 5, 10, 15, 20\} \pmod{25}$, while $2A_2 + 1801 \equiv 2\{0, 1, 2, 3, 4\} + 1 = \{1, 3, 5, 7, 9\} \pmod{25}$ contributes $6$ elements to $5 \bmod 25$ and $0$ to $\{0, 10, 15, 20\} \pmod{25}$. Hence $(c_0, c_5, c_{10}, c_{15}, c_{20}) = (6, 12, 6, 6, 6)$, so $c_0 = 6 \neq 12 = c_5$.
- **$k = 3$ ($d = 125, s = 25$):** Direct count on $A$ gives $(c_0, c_{25}, c_{50}, c_{75}, c_{100}) = (1, 2, 0, 2, 1)$ (specifically $0 \in A$ is the unique multiple of $125$ in $A$, and no element of $A$ is $\equiv 50 \pmod{125}$), so $c_0 = 1 \neq 0 = c_{50}$.
- **$k = 4$ ($d = 625, s = 125$):** Direct count on $A$ gives $(c_0, c_{125}, c_{250}, c_{375}, c_{500}) = (1, 0, 0, 0, 0)$ (since $0 \in A$ and none of $125, 750, 1375, 2000, 2625, 3250$ lies in $A$), so $c_0 = 1 \neq 0 = c_{125}$.
- **$k = 5$ ($d = 3125, s = 625$):** Direct count on $A$ gives $(c_0, c_{625}, c_{1250}, c_{1875}, c_{2500}) = (1, 0, 0, 0, 0)$ (since $0 \in A$ and $625 \notin A$), so $c_0 = 1 \neq 0 = c_{625}$.
- **$k \ge 6$ ($d = 5^k \ge 15625 > 3553 = \max(A)$, $s = 5^{k-1} \ge 3125$):** Since $A \subseteq [0, 3553]$ and $d > 3553$, we have $c_0 = 1$ (from $0 \in A$). For $c_s$, the only candidate in $[0, 3553]$ is $s$ itself: for $k = 6$, $s = 3125 \notin A$ (the elements of $A$ nearest $3125$ are $3109$ and $3157$), and for $k \ge 7$, $s \ge 15625 > 3553$. Thus $c_s = 0 \neq 1 = c_0$.

In every case $k \ge 1$, $R_k \not\equiv 0$, so $\Phi_{5^k}(X) \nmid A(X)$ in $\mathbb{Q}[X]$. $\square$

*Completion of Step 4.* For every $k \in \{1, \dots, e\}$, we have $5^k \mid L$ and $5^k > 1$, so $\Phi_{5^k}(X)$ divides both $1 + X + \dots + X^{L-1} = (X^L - 1)/(X - 1)$ and $X^L - 1$ in $\mathbb{Z}[X]$. By the polynomial congruence in Step 3, $\Phi_{5^k}(X) \mid A(X) B(X)$ in $\mathbb{Z}[X]$, hence in $\mathbb{Q}[X]$. Because $\Phi_{5^k}(X)$ is irreducible over $\mathbb{Q}$ and $\Phi_{5^k}(X) \nmid A(X)$ by Lemma 2, it follows that $\Phi_{5^k}(X) \mid B(X)$ in $\mathbb{Q}[X]$ for every $k \in \{1, \dots, e\}$.

The polynomials $\Phi_5, \Phi_{25}, \dots, \Phi_{5^e}$ are pairwise distinct monic irreducibles in $\mathbb{Q}[X]$, so their product
$$P(X) := \prod_{k=1}^{e} \Phi_{5^k}(X) = \frac{X^{5^e} - 1}{X - 1} = 1 + X + \dots + X^{5^e - 1}$$
divides $B(X)$ in $\mathbb{Q}[X]$. Because $P(X) \in \mathbb{Z}[X]$ is monic and $B(X) \in \mathbb{Z}[X]$, Euclidean division by $P(X)$ in $\mathbb{Z}[X]$ produces the same quotient and remainder as in $\mathbb{Q}[X]$, so $B(X) = P(X) H(X)$ for some $H(X) \in \mathbb{Z}[X]$. Evaluating at $X = 1$ yields
$$|B| = B(1) = P(1) H(1) = 5^e H(1),$$
so $5^e \mid |B|$, contradicting $5^e \nmid |B|$. This proves Theorem 1(3). $\square$

---

### 4.3. Proof of Corollary 2: Positive definiteness and failure of `(T1)` on $\mathbb{Z}_{1800}$

1. **Weak tiling on $\mathbb{Z}_{1800}$:** For every $x \in \mathbb{Z}_{1800}$, write $x = 2q$ (even) or $x = 2q + 1$ (odd). By definition of $W$ and $A_0 = 2A_1 \cup (2A_2 + 1)$,
   $$(\mathbf{1}_{A_0} * W)(2q) = \sum_{a_1 \in A_1} w((q - a_1) \bmod 900) = 1, \qquad (\mathbf{1}_{A_0} * W)(2q + 1) = \sum_{a_2 \in A_2} w((q - a_2) \bmod 900) = 1$$
   by Lemma 1. Also $W \ge 0$ and $W(0) = w(0) = 1$.

2. **Positive definiteness ($\widehat{W} \ge 0$):** On $\mathbb{Z}_{900}$, let $c_d(m) = \sum_{\substack{1 \le r \le d \\ \gcd(r, d) = 1}} e^{2\pi i r m / d} = \mu(d/\gcd(d,m))\frac{\varphi(d)}{\varphi(d/\gcd(d,m))}$ denote the Ramanujan sum of order $d \mid 900$. Define the $11$ strictly positive rational numbers
   $$\widehat{w}_1 = 30,\quad \widehat{w}_{10} = 5,\quad \widehat{w}_{15} = \frac{15}{2},\quad \widehat{w}_{18} = 1,\quad \widehat{w}_{30} = 5,\quad \widehat{w}_{90} = 1,$$
   $$\widehat{w}_{100} = \frac{5}{4},\quad \widehat{w}_{225} = \frac{9}{8},\quad \widehat{w}_{300} = \frac{5}{4},\quad \widehat{w}_{450} = \frac{9}{8},\quad \widehat{w}_{900} = \frac{5}{4},$$
   and $\widehat{w}_d = 0$ for all other $d \mid 900$. Evaluating $\frac{1}{900} \sum_{d \mid 900} \widehat{w}_d\, c_d(g)$ on each of the $27$ divisors $g \mid 900$ recovers $w(g)$ identically. By uniqueness of Fourier inversion on $\mathbb{Z}_{900}$, for every character $\eta \in \mathbb{Z}_{900}$ of order $d = 900 / \gcd(\eta, 900)$ we have $\widehat{w}(\eta) = \widehat{w}_d \ge 0$. For $\xi \in \mathbb{Z}_{1800}$,
   $$\widehat{W}(\xi) = \sum_{m=0}^{899} w(m) e^{-2\pi i (2m)\xi / 1800} = \sum_{m=0}^{899} w(m) e^{-2\pi i m \xi / 900} = \widehat{w}(\xi \bmod 900) \ge 0.$$
   Hence $W$ is positive definite on $\mathbb{Z}_{1800}$.

3. **Failure of `(T1)` on $\mathbb{Z}_{1800}$ and non-tilability:** The prime powers dividing $1800 = 2^3 \cdot 3^2 \cdot 5^2$ are $2, 4, 8, 3, 9, 5, 25$. Using the residue-count criterion of Lemma 2 on $A_0 = 2A_1 \cup (2A_2 + 1) \subset \{0, \dots, 1753\}$:
   - $d = 2$: $30$ even elements ($2A_1$) and $30$ odd elements ($2A_2 + 1$), so $(c_0, c_1) = (30, 30)$ and $\Phi_2 \mid A_0(X)$.
   - $d = 4$: every $y \in A_2$ is even, so $2A_2 + 1 \subseteq \{1 \bmod 4\}$ and at $r = 1$ we have $(c_1, c_3) = (30, 0)$, giving $\Phi_4 \nmid A_0(X)$.
   - $d = 8$: every $x \in A_1$ satisfies $x \bmod 4 \in \{0, 1\}$, so $2A_1 \subseteq \{0, 2 \bmod 8\}$ and at $r = 0$ we have $(c_0, c_4) = (15, 0)$, giving $\Phi_8 \nmid A_0(X)$.
   - $d = 3$: $2A_1$ has $10$ elements in each class modulo $3$ while $3 \mid A_2$ puts all $30$ elements of $2A_2 + 1$ in $1 \bmod 3$, so $(c_0, c_1, c_2) = (10, 40, 10)$ and $\Phi_3 \nmid A_0(X)$.
   - $d = 9$: $2A_1$ has $x \bmod 9 \in \{0, 1, 2\}$, so $2A_1 \subseteq \{0, 2, 4 \bmod 9\}$ and $2A_2 + 1 \subseteq \{1 \bmod 3\}$, giving at $r = 0$ the counts $(c_0, c_3, c_6) = (10, 0, 0)$ and $\Phi_9 \nmid A_0(X)$.
   - $d = 5$ and $d = 25$: since $A_0 \equiv A \pmod{1800}$ and $25 \mid 1800$, the counts at $r = 0$ are identical to Lemma 2: $(36, 6, 6, 6, 6)$ for $d = 5$ and $(6, 12, 6, 6, 6)$ for $d = 25$, giving $\Phi_5, \Phi_{25} \nmid A_0(X)$.

   Hence $S_{A_0} = \{2\}$ and $\prod_{s \in S_{A_0}} \Phi_s(1) = 2 \neq 60 = |A_0|$, so $A_0$ violates `(T1)`. For the mask polynomial $P_W(X) := \sum_{z=0}^{1799} W(z) X^z$, a character $\xi = 1800/d \in \mathbb{Z}_{1800}$ of prime-power order $d \mid 1800$ has order $d' = 900/\gcd(\xi, 900)$ in $\mathbb{Z}_{900}$, which equals $1$ when $d = 2$ (giving $\widehat{W}(900) = \widehat{w}_1 = 30 \neq 0$) and equals $2, 4, 3, 9, 5, 25$ respectively when $d = 4, 8, 3, 9, 5, 25$ (all outside the $11$-element support of $\widehat{w}_d$, giving $\widehat{W}(\xi) = 0$). Thus $S_{P_W} = \{4, 8, 3, 9, 5, 25\}$ and $\prod_{s \in S_{P_W}} \Phi_s(1) = 2 \cdot 2 \cdot 3 \cdot 3 \cdot 5 \cdot 5 = 900 \neq 30 = \widehat{W}(0) = P_W(1)$, so $P_W$ also violates `(T1)`.

   Finally, if $A_0$ tiled $\mathbb{Z}_{1800}$ (say $A_0 \oplus B_0 = \mathbb{Z}_{1800}$), then $A_0$ would tile $\mathbb{Z}$ via $A_0 \oplus (B_0 + 1800\mathbb{Z}) = \mathbb{Z}$. For any tiling $A_0 \oplus T = \mathbb{Z}$, Steps 2–4 of Section 4.2 apply verbatim to $A_0 \subset \{0, \dots, 1753\}$: because both $2A_2 + 1$ and $2A_2 + 1801$ lie in $\{1, 3, 5, 7, 9\} \bmod 25$ and hence contribute $0$ to multiples of $25$, the $r = 0$ residue counts modulo $5^k$ on $A_0$ coincide with those on $A$ for $k = 1, 2, 3, 4, 5$ — namely $(36, 6, 6, 6, 6)$ for $k = 1$, $(6, 12, 6, 6, 6)$ for $k = 2$, $(1, 2, 0, 2, 1)$ for $k = 3$, and $(1, 0, 0, 0, 0)$ for $k = 4, 5$ — while for $k \ge 6$ we have $s = 5^{k-1} \ge 3125 > 1753 = \max(A_0)$, so $c_0 = 1 \neq 0 = c_s$. Thus $\Phi_{5^k} \nmid A_0(X)$ for every $k \ge 1$, which forces $5^{v_5(L)} \mid |B|$ as in Step 4, contradicting $v_5(|B|) = v_5(L) - 1$. Hence $A_0$ tiles neither $\mathbb{Z}$ nor $\mathbb{Z}_{1800}$. $\square$

---

## 5. Verification, Formalization, and Scope

### 5.1. Lean 4 formalization and reproducibility

- **Prover and library:** Lean `v4.33.1` (`leanprover/lean4:v4.33.1`) and Mathlib `v4.33.1` (pure Mathlib imports only; no external project dependencies).
- **Audited challenge interface (`lean/Challenge.lean`, SHA-256 `5d3404eb717aaad538c3a5aade21813ef150b05ac3e0212c1d6025aaf135bf21`):** Contains the verbatim definitions `WeakTiling.IsUnionOfNIntervals`, `WeakTiling.IsWeakTilingMeasure`, and `WeakTiling.IsProperTiling` together with the negated theorem statement `WeakTiling.problem_4_2` (`¬ ∀ ...`), matching `FormalConjectures/Paper/WeakTiling.lean` from `google-deepmind/formal-conjectures` (fetched 2026-12-06, Apache-2.0 license). Only these interface definitions and the statement of `WeakTiling.problem_4_2` come from `formal-conjectures`; all proof modules (`lean/Solution.lean`, `lean/Solution/{Defs,Construction,WeakTiling,NonTiling,Corollary2}.lean`) and verification scripts are original work of the lab.
- **Audited supplementary formalized theorems (`lean/Solution/Corollary2.lean`):** Outside the frozen `Challenge.lean` interface, Corollary 2 is formalized in pure Mathlib (`ZMod 1800`, `Complex.exp`, `Polynomial.cyclotomic`) as the supplementary theorems `WeakTiling.Counterexample.corollary_2_Z1800` and `WeakTiling.Counterexample.WZMod_dft_exact`. Because these supplementary statements are not part of `Challenge.lean`, they were checked separately against `[KLMS25, §1.1–1.2, Definition 1.3, Problems 1.1–1.2]`.
- **Kernel equality and axioms:** `lean/scripts/verify_kernel.py` loads `Challenge` and `Solution` in separate Lean environments, verifies bit-for-bit `Lean.Expr` identity on all three `WeakTiling` definitions (level parameters, type, and value) and on `WeakTiling.problem_4_2` (level parameters and type), confirms non-vacuity of `Challenge.lean` (`sorryAx` present on `Challenge.WeakTiling.problem_4_2`), and checks `Lean.collectAxioms` on the five headline theorems (`WeakTiling.problem_4_2`, `WeakTiling.Counterexample.Omega_isUnionOfNIntervals`, `WeakTiling.Counterexample.Omega_isWeakTilingMeasure`, `WeakTiling.Counterexample.Omega_not_properTiling`, and `WeakTiling.Counterexample.corollary_2_Z1800`). Independently, `verify/audit_stage3_kernel.py` (included in the archive) runs an exhaustive scan across all 6 `Solution` modules (416 declarations, 379 theorems, including `WeakTiling.Counterexample.WZMod_dft_exact`), confirming 0 `.axiomInfo`, 0 `.opaqueInfo`, and that `WeakTiling.problem_4_2`, `WeakTiling.Counterexample.corollary_2_Z1800`, and `WeakTiling.Counterexample.WZMod_dft_exact` depend only on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`, with 0 `sorry`, 0 `admit`, 0 `native_decide`, 0 `set_option`, and 0 metaprogramming directives in any `Solution` module.
- **How to verify:** From the campaign root directory, run:
  ```bash
  bash ./reproduce.sh
  ```
  The script executes five assertion-backed stages: (1) an exact-rational Python (`fractions.Fraction`) verification of the $900$ convolutions on $\mathbb{Z}_{900}$ and $1800$ convolutions on $\mathbb{Z}_{1800}$, (2) `lake build Challenge Solution`, (3) static cleanliness checks (`python3 scripts/check_clean.py .` and `Solution.lean`), (4) dual-environment kernel `Expr` and axiom verification (`python3 scripts/verify_kernel.py`), and (5) `shasum -a 256 -c SHA256SUMS` (14 files).
- **Expected output and runtime:** Exit code `0`, 0 errors and 0 warnings across all 6 `Solution` modules (with only the expected `sorry` warning on `Challenge.lean`), 14/14 checksum matches, and final line `=== ALL REPRODUCE CHECKS PASSED ===`. On a clean replay in a fresh temporary directory with all compiled `Challenge` and `Solution` `.olean` artifacts deleted beforehand (using the Mathlib `v4.33.1` cache), `bash ./reproduce.sh` finished in `57.84 s` wall time on an Apple M5 Max (`arm64`, 18 CPUs, 128 GB RAM).
- **What is checked and not checked:** The Lean 4 kernel checks every proof step of Theorem 1 and Corollary 2 relative to Lean `v4.33.1`, Mathlib `v4.33.1`, and `[propext, Classical.choice, Quot.sound]`. `lean/scripts/verify_kernel.py` checks syntactic kernel `Expr` identity between `Challenge.lean` and `Solution.lean` and collects axioms on the five headline theorems; `verify/audit_stage3_kernel.py` independently re-checks kernel `Expr` identity and scans all 416 declarations across the 6 `Solution` modules (including `WZMod_dft_exact`). The Python block in `reproduce.sh` independently evaluates the exact rational convolutions of Lemma 1 and Corollary 2(1); it does not check the non-tilability argument, which is checked by Lean. Six mutation tests in `verify/audit_stage3_mutations.py` (altering `Challenge.lean`'s theorem or definition, injecting `sorry` into `Solution.lean`, corrupting the witness `20 -> 21`, tampering with `Solution.lean` against `SHA256SUMS`, and feeding empty-file or `native_decide` inputs to `check_clean.py`) were all rejected with nonzero exit codes.

### 5.2. Scope, limits, and AI disclosure

- **Spectrality not claimed:** We do not prove here whether $A_0 \subset \mathbb{Z}_{1800}$ or $\Omega \subset \mathbb{R}$ is non-spectral; no claim regarding spectrality is made.
- **Minimality not claimed:** We make no claim that the period $M = 1800$ or interval count $n = 60$ is minimal.
- **Unread journal versions:** `[KLM25]`, `[KLMS25]`, and `[KLMS26]` were read from their arXiv sources (`arXiv:2506.23631v2`, `arXiv:2411.03854v3`, `arXiv:2410.04948v2`); the published journal PDFs were not read. `[CM99]` is cited as background without theorem numbers.
- **Lean headline is existential:** The Lean statement `WeakTiling.problem_4_2` is `¬ ∀ ...`; it does not record that $\Omega$ has $60$ unit intervals, integer endpoints, or a pure point $\nu$. Those properties are carried by the supplementary theorems `Omega_isUnionOfNIntervals`, `Omega_isWeakTilingMeasure`, `Omega_not_properTiling` and by the prose.
- **Mathlib pin:** `Challenge.lean` imports plain Mathlib `v4.33.1` and was compiled in this project, not inside the `formal-conjectures` repository (whose files use `module` and `FormalConjecturesUtil`). The three definitions were compared textually with the upstream file fetched on 2026-12-06, not compiled against the upstream Mathlib pin.
- **Corollary 2 is a stronger claim:** Corollary 2 answers Problems 1.1 and 1.2 of [KLMS25] negatively. It rests on the same $A_0$ and has had the same review as Theorem 1, no separate one.
- **Lemma 2 counts:** The residue counts $c_j$ of Lemma 2 for $k = 1, \dots, 8$ are reproduced by `verify/lemma2_counts.py` in the archive (exact integers, with assertions).
- **AI disclosure:** Text and code were produced with substantial help from AI systems; the author directed the work.

---

## 6. References

- **[Bel26]** A. O. Bell, *Spectral unions of four intervals tile the real line*, arXiv:2610.37975v1 (27 Oct 2026). Preprint, not peer reviewed. (Theorem 1.1, §9; the theorem number for Problem 4.3 in §9 was not verified.)
- **[CFKL26]** T. Chen, S. Fan, M. N. Kolountzakis, and C.-K. Lai, *Weak tiling by unions of non-overlapping unit cubes*, arXiv:2609.34852v1 (28 Sep 2026). Preprint, not peer reviewed. (Theorems 1.5 and 5.1.)
- **[CM99]** E. M. Coven and A. Meyerowitz, *Tiling the integers with translates of one finite set*, Journal of Algebra 212(1) (1999), 161–174, doi:10.1006/jabr.1998.7628. (Background reference; not needed as an unproved dependency in Theorem 1.)
- **[DL26]** F. A. De Luca, *Weak and translational tilings in two families of cyclic groups*, Zenodo, doi:10.5281/zenodo.24666987 (30 Nov 2026). Preprint, not peer reviewed. (Theorem numbers not cited.)
- **[Kit26]** K. Kitamura, Lean 4 formalizations of Problems 4.1 and 4.3 of [KLM25], recorded in `FormalConjectures/Paper/WeakTiling.lean` (`https://github.com/KitaKen1/weak-tiling-bounded-density` and `https://github.com/KitaKen1/weak-tiling-counterexample`).
- **[KLM25]** M. N. Kolountzakis, N. Lev, and M. Matolcsi, *Geometric implications of weak tiling*, Analysis Mathematica 51(4) (2025), 1375–1393, doi:10.1007/s10476-025-00121-5; arXiv:2506.23631v2 (16 Sep 2025). (Read arXiv:2506.23631v2 directly; journal PDF unread. Definition 1.1, Theorems 3.9 and 3.11, §4 Problem 4.2.)
- **[KLMS25]** G. Kiss, I. Londner, M. Matolcsi, and G. Somlai, *Functional tilings and the Coven–Meyerowitz tiling conditions*, Discrete Analysis 2025:18, doi:10.19086/da.144131; arXiv:2411.03854v3. (Read arXiv:2411.03854v3 directly; journal PDF unread. Definition 1.3, Problems 1.1 and 1.2.)
- **[KLMS26]** G. Kiss, I. Londner, M. Matolcsi, and G. Somlai, *A lonely weak tile*, Expositiones Mathematicae 44(1) (2026), 125636, doi:10.1016/j.exmath.2024.125636; arXiv:2410.04948v2 (3 Dec 2024). (Read arXiv:2410.04948v2 directly; journal PDF unread.)
- **[KMMS26]** G. Kiss, C. Marshall, M. Matolcsi, and G. Somlai, *Nonnegative weak tilings and the Coven–Meyerowitz condition (T2)*, arXiv:2611.13593v1 (10 Nov 2026). Preprint, not peer reviewed. (Theorem 1.3, Theorem 5.1.)
- **[LS26]** J. Li and R. Shi, *Periodicity of weak tilings of integers*, arXiv:2611.35390v1 (26 Nov 2026). Preprint, not peer reviewed. (Abstract only read; theorem numbers not cited.)
