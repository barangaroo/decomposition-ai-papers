# Polynomial Prime Thresholds for Generalized Alon–Jaeger–Tarsi Matrix Choosability via Elimination of $N_k$-Type Sets

**Author:** Aditya Reddy Pullagurla  
**Affiliation:** decomposition.ai  
**Date:** 2026-12-06  
**Status:** Preprint, not peer reviewed

---

## Abstract

In their work on the Alon–Jaeger–Tarsi conjecture (J. Eur. Math. Soc., DOI: 10.4171/JEMS/1640, arXiv:2107.03956v1), Nagy and Pach proved a generalized matrix-choosability theorem (Theorem B): for every integer $k \ge 2$, every prime $p > k^{K k}$ (with a universal constant $K \ge 32$), every $n \ge 1$, every $M \in \mathrm{GL}_n(\mathbb{F}_p)$, and all subsets $X_i, Y_i \subseteq \mathbb{F}_p$ of size at least $p - k$, there exists $x \in \prod_{i=1}^n X_i$ such that $M x \in \prod_{i=1}^n Y_i$. Their proof requires the combined additive-combinatorial condition $N_k(p) S_k(p) < p - 1$, where $S_k(p)$ and $N_k(p)$ are the minimum sizes of $S_k$-type and $N_k$-type subsets of $\mathbb{F}_p$.

We prove that $N_k(p)$ is unnecessary in the group-ring induction: using uniform additive shifts and a $k$-th difference polynomial-root argument along a single coordinate line, we show that for any prime $p$ and integers $k_1, k_2 \ge 1$ with $p \ge 2\max(k_1, k_2) + 1$ and $S_{k_1}(p) S_{k_2}(p) < p$, every $M \in \mathrm{GL}_n(\mathbb{F}_p)$ satisfies the group-ring non-vanishing identity $\prod_{i=1}^n (1 - g^{e_i})^{k_1} \prod_{i=1}^n (1 - g^{a_i})^{k_2} \neq 0$ in $\mathbb{F}_p[\mathbb{F}_p^n]$ and is therefore $(p - k_1, p - k_2)$-choosable (Theorem 1). We then construct an explicit centrally symmetric $L$-level family of $S_k$-type sets in $\mathbb{F}_p$, yielding three consequences:

1. **Polynomial symmetric threshold (Theorem 2(a)):** For every $k \ge 1$ and every prime $p \ge 85{,}000\, k^7 (k + 1)^2$, every $M \in \mathrm{GL}_n(\mathbb{F}_p)$ is $(p - k, p - k)$-choosable, reducing the super-exponential threshold $p > k^{K k}$ ($K \ge 32$) of Nagy–Pach Theorem B to $O(k^9)$.
2. **Near-quadratic asymmetric threshold (Theorem 2(b)):** For every $k \ge 1$ and every prime $p \ge \max\!\big(500,\; 36\, k^2 \lfloor \log_2 p \rfloor^2\big)$ (in particular, for all primes $p \ge 1{,}000\, k^2 (\lfloor \log_2(k + 1) \rfloor + 4)^2$), every $M \in \mathrm{GL}_n(\mathbb{F}_p)$ is $(p - 1, p - k)$-choosable.
3. **Bounds on $N_k(p)$ and $S_k(p)$ (Theorem 3):** For every $k \ge 2$ and prime $p \ge 2k + 1$, $N_k(p) \ge \lceil \sqrt{p} \rceil$ (explaining why the original condition $N_k(p) S_k(p) < p - 1$ faced a $\sqrt{p}$ barrier bypassed by Theorem 1); and optimizing the $L$-level construction gives the explicit sub-polynomial upper bound $S_k(p) \le \exp\!\big(3\sqrt{\log p \cdot \log(4(k + 1))}\big)$ for every $k \ge 1$ and prime $p \ge (4(k + 1))^9$.

Finally, for the classical $k_1 = k_2 = 1$ setting (where 17 primes $\{5, 7, \dots, 61, 79\}$ remain open), we prove a sharp minimum-distance bound $d_{\min}(K^\perp) \ge p$ for any minimal-dimension counterexample to the mod-$p$ group-ring identity (sharp at $p = 3$ via the $[4, 2, 3]_3$ tetracode, and implying $n \ge p - 1$ for any counterexample to $(p - 1, p - 1)$-choosability or the Alon–Jaeger–Tarsi conjecture over $\mathbb{F}_p$), a characteristic-2 parity equivalence in $\mathbb{F}_2[\mathbb{F}_p^n]$, and an exact MacWilliams unique-sum energy criterion (Theorem 4). All proofs are self-contained on paper; two independent exact verifiers (pure Python stdlib and standalone C++17) check concrete $L$-level constructions ($L = 2, 3, 4, 5$), exact rational threshold inequalities, finite group-ring non-vanishing, all Theorem 4 algebraic identities, square-plus-one prime bounds, and mutation tests.

---

## 1. Introduction and prior work

Let $\mathbb{F}$ be a field and $M \in \mathrm{GL}_n(\mathbb{F})$ a nonsingular $n \times n$ matrix. The Alon–Jaeger–Tarsi conjecture (Jaeger 1982, as cited in Nagy–Pach, arXiv:2107.03956v1, §1; Alon–Tarsi 1989, DOI: 10.1007/BF02125351) asserts that whenever $|\mathbb{F}| \ge 4$, there exists a vector $x \in \mathbb{F}^n$ such that both $x$ and $M x$ have only nonzero entries. Alon and Tarsi (1989) proved the conjecture whenever $|\mathbb{F}| \ge 4$ is a proper prime power.

DeVos (2000, DOI: 10.1006/jcta.1999.3026) introduced matrix choosability: an $n \times n$ matrix $M$ over $\mathbb{F}$ is *$(a, b)$-choosable* if for all subsets $X_1, \dots, X_n, Y_1, \dots, Y_n \subseteq \mathbb{F}$ with $|X_i| = a$ and $|Y_i| = b$, there exists $x \in \prod_{i=1}^n X_i$ with $M x \in \prod_{i=1}^n Y_i$. Over prime fields $\mathbb{F}_p$, DeVos conjectured that every $M \in \mathrm{GL}_n(\mathbb{F}_p)$ is $(k + 2, p - k)$-choosable for every $k$.

Nagy and Pach (J. Eur. Math. Soc., DOI: 10.4171/JEMS/1640, arXiv:2107.03956v1) introduced a group-ring duality method over $\mathbb{F}_p[\mathbb{F}_p^n]$ and proved:
- **Theorem A (Nagy–Pach, arXiv:2107.03956v1):** Every $M \in \mathrm{GL}_n(\mathbb{F}_p)$ is $(p - 1, p - 1)$-choosable for all primes $p > 61$ with $p \neq 79$.
- **Theorem B (Nagy–Pach, arXiv:2107.03956v1):** There is a universal constant $K$ ($K \ge 32$ in Lemma 2 and Lemma 3 of arXiv:2107.03956v1) such that for every integer $k \ge 2$ and every prime $p > k^{K k}$, every $M \in \mathrm{GL}_n(\mathbb{F}_p)$ is $(p - k, p - k)$-choosable.

Their method uses two additive-combinatorial parameters for a prime $p \ge 2k + 1$ (arXiv:2107.03956v1, §4.1):
- A nonempty subset $A \subseteq \mathbb{F}_p$ is *$S_k$-type* if for every $a \in A$ there exists $d \in \mathbb{F}_p^*$ such that $a + i d \in A$ for all $-k \le i \le k$. Let $S_k(p)$ denote the minimum size of an $S_k$-type subset of $\mathbb{F}_p$.
- A nonempty subset $A \subseteq \mathbb{F}_p$ is *$N_k$-type* if $A$ is $S_k$-type and for every $b \in \mathbb{F}_p \setminus A$ there exists $d \in \mathbb{F}_p^*$ such that $b + i d \in A$ for all $1 \le i \le k$. Let $N_k(p)$ denote the minimum size of an $N_k$-type subset of $\mathbb{F}_p$.

For $k = 1$, $S_1$-type sets are also known in additive combinatorics as *balanced sets* in $\mathbb{F}_p$, where $S_1(p) = (1 + o(1))\log_2 p$ and $S_k(p) \ge S_1(p) \ge 1 + \lfloor \log_2 p \rfloor$ are known (see Nedev 2009, DOI: 10.1090/S0025-5718-09-02237-6, and references therein). In Nagy–Pach (arXiv:2107.03956v1, Corollary 2 and Theorem 1), proving $(p - k, p - k)$-choosability requires the condition $N_k(p) S_k(p) < p - 1$. For $k = 1$, $N_1(p) = S_1(p) \le 2\lfloor \log_2 p \rfloor$ (Lemma 1 of arXiv:2107.03956v1). For $k \ge 2$, however, they bounded $N_k(p) \le p^{2k/(2k+1)}$ probabilistically (Lemma 3) and then constructed an $S_k$-type set of size at most $p^{1/(2k+2)}$ using $4k + 4$ levels (Lemma 2), forcing the super-exponential threshold $p > k^{K k}$ ($K \ge 32$). In Section 8 of arXiv:2107.03956v1, they asked for the order of magnitude of $S_k(p)$ and $N_k(p)$ (Question 1) and of the smallest prime $p$ with $p - 1 > N_k(p) S_k(p)$ (Question 2).

**Prior-work check (dated 2026-12-06):** We searched arXiv, OpenAlex, Zenodo, and the web on 2026-12-06 using queries combining `"Alon-Jaeger-Tarsi"`, `"Nagy"`, `"Pach"`, `"2107.03956"`, `"S_k(p)"`, `"N_k(p)"`, `"DeVos"`, `"choosability"`, and `"polynomial"`. We located Nagy–Pach's journal publication (DOI: 10.4171/JEMS/1640) and their follow-up note *On a group ring identity related to the Alon–Jaeger–Tarsi conjecture* (arXiv:2604.26320, April 2026, abstract read only, which formulates a conjecture on two group-ring identities implying the classical Alon–Jaeger–Tarsi conjecture). We found no earlier proof eliminating $N_k(p)$ from Nagy–Pach Theorem B or reducing the prime threshold of Theorem B from $p > k^{K k}$ to polynomial in $k$; this is not a claim of priority.

Our construction in Theorem 2 and Theorem 3(b) follows and refines the multi-level arithmetic-progression bridging framework of Nagy–Pach (arXiv:2107.03956v1, Lemma 2), optimizing the level count and central symmetry once $N_k(p)$ is removed by Theorem 1.

---

## 2. Main Results

Throughout, $p$ is a prime, $G = \mathbb{F}_p^n$, $e_1, \dots, e_n$ is the standard basis of $\mathbb{F}_p^n$, and for $M \in \mathrm{GL}_n(\mathbb{F}_p)$ we denote its rows by $a_1, \dots, a_n \in \mathbb{F}_p^n$. In the group ring $\mathbb{F}_p[G]$, elements of $G$ are written multiplicatively as $g^v$ ($v \in G$).

### Theorem 1 (Asymmetric elimination of $N_k(p)$)
Let $p$ be a prime and let $k_1, k_2 \ge 1$ be integers with $p \ge 2 \max(k_1, k_2) + 1$ and
$$S_{k_1}(p) \cdot S_{k_2}(p) < p.$$
Then for every integer $n \ge 1$ and every $M \in \mathrm{GL}_n(\mathbb{F}_p)$ with row vectors $a_1, \dots, a_n$,
$$\prod_{i=1}^n (1 - g^{e_i})^{k_1} \cdot \prod_{i=1}^n (1 - g^{a_i})^{k_2} \neq 0 \quad \text{in } \mathbb{F}_p[\mathbb{F}_p^n].$$
In particular, every $M \in \mathrm{GL}_n(\mathbb{F}_p)$ is $(p - k_1, p - k_2)$-choosable.

### Theorem 2 (Polynomial and near-quadratic prime thresholds)
Let $k \ge 1$ and $n \ge 1$ be integers, and let $p$ be a prime.

- **(a) Symmetric $(p - k, p - k)$-choosability:** If
  $$p \ge 85{,}000\, k^7 (k + 1)^2,$$
  then $S_k(p)^2 < p$. Consequently, every $M \in \mathrm{GL}_n(\mathbb{F}_p)$ is $(p - k, p - k)$-choosable.
- **(b) Asymmetric $(p - 1, p - k)$-choosability:** If
  $$p \ge \max\!\Big(500,\; 36\, k^2 \lfloor \log_2 p \rfloor^2\Big)$$
  (which holds for every prime $p \ge 1{,}000\, k^2 (\lfloor \log_2(k + 1) \rfloor + 4)^2$), then $S_1(p) S_k(p) < p$. Consequently, every $M \in \mathrm{GL}_n(\mathbb{F}_p)$ is $(p - 1, p - k)$-choosable.

For comparison with Nagy–Pach Theorem B ($p > k^{K k}$ with $K \ge 32$): at $k = 2$, $k^{32k} = 2^{64} \approx 1.84 \times 10^{19}$ versus Theorem 2(a)'s $85{,}000 \cdot 2^7 \cdot 3^2 = 9.792 \times 10^7$ (and Theorem 2(b)'s $1{,}000 \cdot 4 \cdot 25 = 100{,}000$ for $(p - 1, p - 2)$); at $k = 10$, $10^{320}$ versus $1.0285 \times 10^{14}$.

### Theorem 3 (Bounds on $N_k(p)$ and $S_k(p)$)
Let $p$ be a prime and $k \ge 1$ an integer with $p \ge 2k + 1$.

- **(a) Lower bound on $N_k(p)$:** For every $k \ge 2$,
  $$N_k(p) \ge \lceil \sqrt{p} \rceil.$$
- **(b) General $L$-level and sub-polynomial upper bound on $S_k(p)$:** For every integer $L \ge 2$ and every sequence of integer step ratios $x_1, \dots, x_{L-1} \ge k + 1$ with $D_{L-1} := x_1 \cdots x_{L-1} < p$ and $k x_1 + x_1 + k + 2 \le p$, there exists an explicit centrally symmetric $S_k$-type subset $A \subseteq \mathbb{F}_p$ with
  $$|A| \le (k x_1 + k + 2) + \sum_{r=1}^{L-2} 2 (2k)^r (k + 1) x_{r+1} + (2k)^{L-1} \frac{p}{D_{L-1}}.$$
  Optimizing over $L \ge 2$ yields, for every $k \ge 1$ and every prime $p \ge (4(k + 1))^9$,
  $$S_k(p) \le \exp\!\Big( 3 \sqrt{\log p \cdot \log(4(k + 1))} \Big).$$

### Theorem 4 (Minimum-distance obstruction, parity equivalence, and energy criterion for $k_1 = k_2 = 1$)
Let $p \ge 3$ be a prime, $n \ge 1$, and $M \in \mathrm{GL}_n(\mathbb{F}_p)$ with rows $a_1, \dots, a_n$. Define the $[2n, n]_p$ linear code $K^\perp := \{ (x, M x) : x \in \mathbb{F}_p^n \} \subseteq \mathbb{F}_p^{2n}$ and its dual code $K := \{ (-M^\top v, v) : v \in \mathbb{F}_p^n \}$.

- **(a) Minimum-distance bound:** If $M$ is a minimal-dimension counterexample to the mod-$p$ group-ring non-vanishing property $\prod_{i=1}^n (1 - g^{e_i}) \prod_{i=1}^n (1 - g^{a_i}) \neq 0 \in \mathbb{F}_p[\mathbb{F}_p^n]$, then
  $$d_{\min}(K^\perp) \ge p.$$
  In particular, $n \ge p - 1$ and every column of $M$ and of $M^{-1}$ has Hamming weight at least $p - 1$. Consequently, any counterexample $M \in \mathrm{GL}_n(\mathbb{F}_p)$ to $(p - 1, p - 1)$-choosability or to the Alon–Jaeger–Tarsi conjecture over $\mathbb{F}_p$ has dimension $n \ge p - 1$. The bound $d_{\min}(K^\perp) \ge p$ is sharp at $p = 3$, where $M = \begin{pmatrix} 1 & 1 \\ 1 & 2 \end{pmatrix}$ violates group-ring non-vanishing and Alon–Jaeger–Tarsi and $K^\perp$ is the $[4, 2, 3]_3$ tetracode with $d_{\min}(K^\perp) = 3 = p$.
- **(b) Characteristic-2 parity equivalence:** For any odd prime $p$, there exists $x \in (\mathbb{F}_p^*)^n$ with $M x \in (\mathbb{F}_p^*)^n$ if and only if the multiset sum $\{0, 1\}^n + M^\top \{0, 1\}^n \subseteq \mathbb{F}_p^n$ has at least one element of odd multiplicity.
- **(c) MacWilliams unique-sum energy criterion:** For $\lambda, \mu \in (\mathbb{F}_p^*)^n$, let $S(\lambda) := \sum_{i=1}^n \{0, \lambda_i\} e_i$ and $T(\mu) := \sum_{i=1}^n \{0, \mu_i\} a_i$, let $r_{\lambda, \mu}(w)$ be the multiplicity of $w$ in $S(\lambda) + T(\mu)$, and let $E(S(\lambda), T(\mu)) := \sum_{w \in \mathbb{F}_p^n} r_{\lambda, \mu}(w)^2$ be the additive energy. Let $W_K(z) := \sum_{c \in K} z^{\mathrm{wt}(c)}$ and $W_{K^\perp}(z)$ be the Hamming weight enumerators. Then over uniform random $(\lambda, \mu) \in (\mathbb{F}_p^*)^{2n}$,
  $$\mathbb{E}_{\lambda, \mu}\!\left[\frac{E(S(\lambda), T(\mu))}{4^n}\right] = W_K\!\left(\frac{1}{p - 1}\right) = \left(\frac{4}{p}\right)^n W_{K^\perp}\!\left(\frac{p - 2}{2(p - 1)}\right).$$
  Whenever $W_K(1/(p - 1)) < 2$, there exist $\lambda, \mu \in (\mathbb{F}_p^*)^n$ and $w \in \mathbb{F}_p^n$ with $r_{\lambda, \mu}(w) = 1$, which implies $\prod_{i=1}^n (1 - g^{e_i}) \prod_{i=1}^n (1 - g^{a_i}) \neq 0 \in \mathbb{F}_p[\mathbb{F}_p^n]$ and $(p - 1, p - 1)$-choosability of $M$.

---

## 3. Proofs

### 3.1. Proof of Theorem 1

By Proposition 1 of Nagy–Pach (arXiv:2107.03956v1, implication `(P1) -> (P4)` with $t_i = k_1$ and $t'_i = k_2$), the non-vanishing of
$$P(M) := \prod_{i=1}^n (1 - g^{e_i})^{k_1} \cdot \prod_{i=1}^n (1 - g^{a_i})^{k_2} \in \mathbb{F}_p[\mathbb{F}_p^n]$$
implies that $M$ is $(p - k_1, p - k_2)$-choosable. We prove $P(M) \neq 0$ by induction on $n \ge 1$.

Because $p \ge 2 \max(k_1, k_2) + 1$, every $S_{k_r}$-type subset of $\mathbb{F}_p$ ($r \in \{1, 2\}$) contains a $(2k_r + 1)$-term arithmetic progression of nonzero step, whose $2k_r + 1$ elements are pairwise distinct modulo $p$; hence $S_{k_1}(p) \ge 2k_1 + 1$ and $S_{k_2}(p) \ge 2k_2 + 1$. From $S_{k_1}(p) S_{k_2}(p) < p$, we obtain $(2k_1 + 1)(2k_2 + 1) < p$, which implies $k_1 + k_2 \le \frac{p - 1}{2} < p$ (since $2(k_1 + k_2) + 1 < (2k_1 + 1)(2k_2 + 1) < p$).

**Base case ($n = 1$).** Here $a_1 = c e_1$ with $c \in \mathbb{F}_p^*$. In $\mathbb{F}_p[\mathbb{F}_p] \cong \mathbb{F}_p[w]/(w^p)$ (where $w = 1 - g^{e_1}$), we have $1 - g^{c e_1} = w \cdot u_c$, where $u_c := \sum_{m=0}^{c-1} g^{m e_1}$ has image $c \neq 0$ under the augmentation homomorphism $\mathbb{F}_p[\mathbb{F}_p] \to \mathbb{F}_p$ (mapping $w \mapsto 0$). Since $\mathbb{F}_p[w]/(w^p)$ is a local ring with maximal ideal $(w)$, $u_c$ is a unit. Thus $P(M) = u_c^{k_2} w^{k_1 + k_2} \neq 0$ because $k_1 + k_2 < p$.

**Inductive step ($n \ge 2$).** Suppose for contradiction that $P(M) = 0$ for some $M \in \mathrm{GL}_n(\mathbb{F}_p)$, and assume the theorem holds for dimension $n - 1$.

*Step 1 (Disjoint product sets by uniform shifts).* Let $A \subseteq \mathbb{F}_p$ be an $S_{k_1}$-type set of size $S_{k_1}(p)$ and $B \subseteq \mathbb{F}_p$ an $S_{k_2}$-type set of size $S_{k_2}(p)$. Set $A_i := A$ for all $i \in [n]$, and for $s = (s_1, \dots, s_n) \in \mathbb{F}_p^n$, set $B_i(s) := B + s_i$ (which remains $S_{k_2}$-type). Define
$$S := \left\{\sum_{i=1}^n x_i e_i : x_i \in A_i\right\}, \qquad T(s) := \left\{\sum_{i=1}^n y_i a_i : y_i \in B_i(s)\right\} = T(0) + \sum_{i=1}^n s_i a_i.$$
Since $\{a_1, \dots, a_n\}$ is a basis of $\mathbb{F}_p^n$, as $s$ varies uniformly over $\mathbb{F}_p^n$ the vector $v(s) := \sum_{i=1}^n s_i a_i$ is uniform on $\mathbb{F}_p^n$. For each fixed $(x, y) \in S \times T(0)$, $\Pr_s[x = y + v(s)] = p^{-n}$. Hence
$$\mathbb{E}_s[|S \cap T(s)|] = \frac{|S| \cdot |T(0)|}{p^n} = \left(\frac{S_{k_1}(p) S_{k_2}(p)}{p}\right)^n < 1.$$
Therefore there exists $s \in \mathbb{F}_p^n$ with $S \cap T(s) = \emptyset$. Fix such $s$ and write $B_i := B_i(s)$ and $T := T(s)$.

*Step 2 (Maximal overlap and unit rescaling).* Every $u \in S$ has unique coordinates $u = \sum_{i=1}^n u_i e_i = \sum_{j=1}^n z_{u, j} a_j$ in the two bases. Define $I_u := \{ j \in [n] : z_{u, j} \in B_j \}$. Because $S \cap T = \emptyset$, we have $I_u \subsetneq [n]$ for every $u \in S$. Choose $u \in S$ maximizing $|I_u|$, and fix an index $j \in [n] \setminus I_u$.
- For each $i \in [n]$, since $u_i \in A_i$ and $A_i$ is $S_{k_1}$-type, choose $\lambda_i \in \mathbb{F}_p^*$ such that $u_i + m \lambda_i \in A_i$ for all $-k_1 \le m \le k_1$.
- For each $r \in I_u$, since $z_{u, r} \in B_r$ and $B_r$ is $S_{k_2}$-type, choose $\mu_r \in \mathbb{F}_p^*$ such that $z_{u, r} + m \mu_r \in B_r$ for all $-k_2 \le m \le k_2$.
- For each $r \in [n] \setminus (I_u \cup \{j\})$, set $\mu_r := 1$.

Define
$$Q := \prod_{i=1}^n (1 - g^{\lambda_i e_i})^{k_1} \cdot \prod_{r \in [n] \setminus \{j\}} (1 - g^{\mu_r a_r})^{k_2} \in \mathbb{F}_p[\mathbb{F}_p^n].$$
For any $v \in \mathbb{F}_p^n \setminus \{0\}$ and any $c \in \mathbb{F}_p^*$, $1 - g^{c v} = (1 - g^v) \sum_{m=0}^{c-1} g^{m v}$ is a unit multiple of $1 - g^v$ in $\mathbb{F}_p[\mathbb{F}_p^n]$ (as $(1 - g^v)^p = 0$, so the augmentation of the factor $\sum_{m=0}^{c-1} g^{m v}$ in the local subalgebra $\mathbb{F}_p[\langle v \rangle]$ is $c \neq 0$). Multiplying $P(M) = 0$ by these units gives
$$Q \cdot (1 - g^{a_j})^{k_2} = 0 \quad \text{in } \mathbb{F}_p[\mathbb{F}_p^n].$$

*Step 3 (Proof that $Q = 0$ via $k_2$-th differences).* Assume for contradiction that $Q \neq 0$. Then $g^u Q \neq 0$, so there exists $w \in \mathbb{F}_p^n$ with $\Coeff(g^w, g^u Q) \neq 0$. Define $f: \mathbb{F}_p \to \mathbb{F}_p$ by
$$f(t) := \Coeff\big(g^{w + t a_j}, g^u Q\big).$$
Then $f(0) \neq 0$. Since $(g^u Q) (1 - g^{a_j})^{k_2} = 0$, the $k_2$-th backward difference operator $(\Delta f)(t) := f(t) - f(t - 1)$ satisfies $(\Delta^{k_2} f)(t) = \Coeff(g^{w + t a_j}, (g^u Q)(1 - g^{a_j})^{k_2}) = 0$ for all $t \in \mathbb{F}_p$. Represent $f$ uniquely as a polynomial $f(t) = \sum_{d=0}^{p-1} c_d t^d \in \mathbb{F}_p[t]$ of degree $D = \deg(f) \le p - 1$. For any $1 \le d \le p - 1$, $(\Delta t^d)(t) = t^d - (t - 1)^d = d t^{d-1} + (\text{terms of degree} \le d - 2)$. By induction on $r \le k_2$, if $D \ge k_2$ then $\Delta^{k_2} f$ has degree $D - k_2$ with leading coefficient $c_D \cdot D(D - 1) \cdots (D - k_2 + 1) \not\equiv 0 \pmod p$ (since $k_2 \le D \le p - 1$), contradicting $\Delta^{k_2} f \equiv 0$. Thus $f$ is a nonzero polynomial over $\mathbb{F}_p$ of degree at most $k_2 - 1$, so it has at most $k_2 - 1$ roots in $\mathbb{F}_p$. Hence $Z := \{ t \in \mathbb{F}_p : f(t) \neq 0 \}$ has size $|Z| \ge p - k_2 + 1$.

On the other hand, $|B_j - z_{u, j}| = |B_j| = S_{k_2}(p) \ge 2k_2 + 1$. Thus $|Z| + |B_j - z_{u, j}| \ge p + k_2 + 2 > p$, so there exists $t^* \in Z \cap (B_j - z_{u, j})$. Both $w$ and $w + t^* a_j$ lie in $\operatorname{supp}(g^u Q)$, and $z_{u, j} + t^* \in B_j$. Expanding $g^u Q$, there exist integers $\alpha_i, \alpha'_i \in [0, k_1]$ ($i \in [n]$) and $\beta_r, \beta'_r \in [0, k_2]$ ($r \in [n] \setminus \{j\}$) such that
$$w = u + \sum_{i=1}^n \alpha_i \lambda_i e_i + \sum_{r \neq j} \beta_r \mu_r a_r, \qquad w + t^* a_j = u + \sum_{i=1}^n \alpha'_i \lambda_i e_i + \sum_{r \neq j} \beta'_r \mu_r a_r.$$
Subtracting the earlier equality from the latter and adding $u$ gives
$$v := u + \sum_{i=1}^n (\alpha'_i - \alpha_i) \lambda_i e_i = u + t^* a_j + \sum_{r \neq j} (\beta_r - \beta'_r) \mu_r a_r.$$
For every $i \in [n]$, $|\alpha'_i - \alpha_i| \le k_1$, so $v_i = u_i + (\alpha'_i - \alpha_i) \lambda_i \in A_i$; thus $v \in S$. For every $r \in I_u$, $|\beta_r - \beta'_r| \le k_2$, so $z_{v, r} = z_{u, r} + (\beta_r - \beta'_r) \mu_r \in B_r$, giving $r \in I_v$. Moreover, $z_{v, j} = z_{u, j} + t^* \in B_j$, giving $j \in I_v$. Thus $v \in S$ and $I_v \supseteq I_u \cup \{j\}$, contradicting the maximality of $|I_u|$. Therefore $Q = 0$.

*Step 4 (Dimension reduction $n \to n - 1$).* Dividing $Q = 0$ by the same units as in Step 2 gives
$$\prod_{i=1}^n (1 - g^{e_i})^{k_1} \cdot \prod_{r \in [n] \setminus \{j\}} (1 - g^{a_r})^{k_2} = 0 \quad \text{in } \mathbb{F}_p[\mathbb{F}_p^n].$$
Since $\det(M) \neq 0$, cofactor expansion along row $j$ yields an index $\ell \in [n]$ such that the $(n - 1) \times (n - 1)$ submatrix $M_{j, \ell}$ (deleting row $j$ and column $\ell$) is nonsingular. Let $G' := \langle e_i : i \in [n] \setminus \{\ell\} \rangle \cong \mathbb{F}_p^{n-1}$ and $w := 1 - g^{e_\ell}$. Then $\mathbb{F}_p[\mathbb{F}_p^n] = \bigoplus_{s=0}^{p-1} \mathbb{F}_p[G'] \cdot w^s$ as a free $\mathbb{F}_p[G']$-module. For each $r \in [n] \setminus \{j\}$, write $a_r = a'_r + M_{r, \ell} e_\ell$ with $a'_r \in G'$ (so $a'_r$ are the rows of $M_{j, \ell}$). Then $1 - g^{a_r} = (1 - g^{a'_r}) + g^{a'_r}(1 - g^{M_{r, \ell} e_\ell}) = (1 - g^{a'_r}) + w y_r$ for an element $y_r \in \mathbb{F}_p[\mathbb{F}_p^n]$. Substituting into the vanishing product yields
$$0 = w^{k_1} \prod_{i \neq \ell} (1 - g^{e_i})^{k_1} \cdot \prod_{r \neq j} \big((1 - g^{a'_r}) + w y_r\big)^{k_2} = \sum_{s = k_1}^{p-1} b_s w^s \qquad (b_s \in \mathbb{F}_p[G']),$$
where $b_{k_1} = \prod_{i \neq \ell} (1 - g^{e_i})^{k_1} \prod_{r \neq j} (1 - g^{a'_r})^{k_2}$. Because $k_1 < p$ and $\{1, w, \dots, w^{p-1}\}$ is an $\mathbb{F}_p[G']$-basis, we conclude $b_{k_1} = 0$ in $\mathbb{F}_p[G']$, contradicting the induction hypothesis for $M_{j, \ell}$. $\square$

---

### 3.2. Proof of Theorem 3(a) and Theorem 3(b)

**Proof of Theorem 3(a).** Let $k \ge 2$, $p \ge 2k + 1$, and let $A \subseteq \mathbb{F}_p$ be an $N_k$-type set. For each $b \in \mathbb{F}_p \setminus A$, choose $d(b) \in \mathbb{F}_p^*$ such that $b + i d(b) \in A$ for $1 \le i \le k$. Because $k \ge 2$, the map $\Phi: \mathbb{F}_p \setminus A \to (A \times A) \setminus \Delta_A$ given by $\Phi(b) := (b + d(b),\, b + 2 d(b))$ is well-defined and injective: from $(a_1, a_2) = (b + d, b + 2d)$ we recover $d = a_2 - a_1$ and $b = 2 a_1 - a_2$ uniquely. Thus $p - |A| \le |A|(|A| - 1)$, i.e., $|A|^2 \ge p$, so $|A| \ge \lceil \sqrt{p} \rceil$. $\square$

**Proof of Theorem 3(b) (General $L$-level $S_k$-type construction).** Fix $L \ge 2$, $k \ge 1$, a prime $p$, and integer step ratios $x_1, \dots, x_{L-1} \ge k + 1$ such that $D_{L-1} := x_1 x_2 \cdots x_{L-1} < p$ and $k x_1 + x_1 + k + 2 \le p$. Set $D_0 := 1$ and $D_r := x_1 \cdots x_r$ for $1 \le r \le L - 1$.

*Base level ($r = 0$).* Define $M_1 := \lceil (k x_1 + k - 1)/2 \rceil$. Then $2 M_1 \ge k x_1 + k - 1$ and $2 M_1 + 1 \le k x_1 + k + 1$, so $2 M_1 + 1 + x_1 \le k x_1 + x_1 + k + 1 < p$. Set
$$A_1 := \{ j \bmod p : -M_1 \le j \le M_1 \}.$$
Every element $j \in [-M_1 + k, M_1 - k]$ is centered in a $(2k + 1)$-AP of step $D_0 = 1$ inside $A_1$. Let $B_1^+ := [M_1 - k + 1, M_1]$ and $B_1^- := [-M_1, -M_1 + k - 1] = -B_1^+$. For each $a \in B_1^+$, let $m(a) \ge 1$ be the least positive integer such that $(a + m(a) x_1) \bmod p \in A_1$. Because $A_1$ leaves a gap of size $p - (2 M_1 + 1) \ge x_1$ in $\mathbb{Z}/p\mathbb{Z}$, $a + m(a) x_1$ crosses $p - M_1$ from below, so $b(a) := a + m(a) x_1 - p \in [-M_1, -M_1 + x_1 - 1]$ and $(m(a) - 1) x_1 \le p - 2M_1 + k - 2 < p$. Notice both endpoints satisfy the following margins inside $A_1$:
- For all $0 \le i \le k$: $a - i x_1 \ge (M_1 - k + 1) - k x_1 \ge -M_1$, so $a - i x_1 \in A_1$.
- For all $0 \le i \le k - 1$: $b(a) + i x_1 \le (-M_1 + x_1 - 1) + (k - 1) x_1 = -M_1 + k x_1 - 1 \le M_1$, so $b(a) + i x_1 \in A_1$.

Initialize $A_+ := A_1$ and the list of level-$1$ bridge requests $\mathcal{R}_1 := \{(a \bmod p,\, m(a)) : a \in B_1^+\}$ (size $|\mathcal{R}_1| = k$). Note that for level $1$, only the left endpoint $a \in B_1^+$ needs to be covered by the level-$1$ bridge (the right landing point $b(a) \in A_1$ is already either in $[-M_1 + k, M_1 - k]$ or in $B_1^-$).

*Inductive bridge refinement ($r = 1, \dots, L - 2$).* At the start of stage $r$, we hold a set $A_+ \subseteq \mathbb{F}_p$ and a list $\mathcal{R}_r$ of at most $k (2k)^{r-1}$ bridge requests $(a, m)$ with step $D_r$ and integer span $m \ge 1$ satisfying $(m - 1) D_r < p$ and:
- at $r = 1$: $a - i D_1 \in A_+$ for $0 \le i \le k$ and $b + i D_1 \in A_+$ for $0 \le i \le k - 1$ (where $b := (a + m D_r) \bmod p$), with $a$ needing coverage and $b$ already handled by $A_1 \setminus B_1^-$ or $B_1^-$;
- at $r \ge 2$: **both** $a - i D_r \in A_+$ and $b + i D_r \in A_+$ for all $0 \le i \le k$, with at most $a$ or $b$ (plus any newly added interior points) needing coverage from this bridge.

Set $M_{r+1} := (k + 1) x_{r+1}$, and initialize $\mathcal{R}_{r+1} := \emptyset$. For each $(a, m) \in \mathcal{R}_r$:
1. *Short bridge ($m \le 2 M_{r+1} + 1$):* Add all $m - 1$ intermediate points $\{a + j D_r : 1 \le j \le m - 1\}$ to $A_+$. Every intermediate point $a + j D_r$ ($1 \le j \le m - 1$) has $a + (j + i) D_r \in A_+$ for all $-k \le i \le k$ (since $j + i \le 0 \implies -(j + i) \le k - 1$ and $j + i \ge m \implies j + i - m \le k - 1$). The endpoint $a$ ($j = 0$) is covered by step $D_r$ (since $i \in [-k, 0]$ uses $a - |i| D_r \in A_+$ and $i \in [1, k]$ either lies in the bridge or satisfies $i - m \le k - 1$). For $r \ge 2$, the endpoint $b$ ($j = m$) is likewise covered by step $D_r$ using the full right margin $b + i D_r \in A_+$ for $0 \le i \le k$ and left margin $a - i D_r \in A_+$ for $0 \le i \le k - 1$.
2. *Long bridge ($m > 2 M_{r+1} + 1$):* Add the left collar $\{a + j D_r : 1 \le j \le M_{r+1}\}$ and the right collar $\{a + (m - t) D_r : 1 \le t \le M_{r+1}\}$ to $A_+$ (at most $2 M_{r+1}$ elements). With step $D_r$, the point $a$ (and $b$ when $r \ge 2$), every left-collar point with $1 \le j \le M_{r+1} - k$, and every right-collar point with $1 \le t \le M_{r+1} - k$ are immediately centered in $(2k + 1)$-APs inside $A_+$. Only the $k$ inner left-collar boundary points ($M_{r+1} - k + 1 \le j \le M_{r+1}$) and $k$ inner right-collar boundary points ($M_{r+1} - k + 1 \le t \le M_{r+1}$) remain to be covered:
   - For each $j \in [M_{r+1} - k + 1, M_{r+1}]$, set $s_j := \lceil (m - M_{r+1} - j) / x_{r+1} \rceil \ge 1$. Then $m - M_{r+1} \le j + s_j x_{r+1} \le m - M_{r+1} + x_{r+1} - 1$, and $(s_j - 1) D_{r+1} < (m - M_{r+1} - j) D_r < (m - 1) D_r < p$. Letting $a' := a + j D_r$ and $b' := a' + s_j D_{r+1}$, for every $0 \le i \le k$:
     - $j - i x_{r+1} \ge (M_{r+1} - k + 1) - k x_{r+1} = x_{r+1} - k + 1 \ge 2$, so $a' - i D_{r+1}$ lies in the left collar;
     - $j + s_j x_{r+1} + i x_{r+1} \le m - M_{r+1} + (k + 1) x_{r+1} - 1 = m - 1$, so $b' + i D_{r+1}$ lies in the right collar.
     Append $(a', s_j)$ to $\mathcal{R}_{r+1}$.
   - Symmetrically, for each $t \in [M_{r+1} - k + 1, M_{r+1}]$, let $\mathrm{idx} := m - t$ and set $s_t := \lceil (\mathrm{idx} - M_{r+1}) / x_{r+1} \rceil \ge 1$. Then $M_{r+1} - x_{r+1} + 1 \le \mathrm{idx} - s_t x_{r+1} \le M_{r+1}$, and $(s_t - 1) D_{r+1} < (m - 1) D_r < p$. Letting $a'' := a + (\mathrm{idx} - s_t x_{r+1}) D_r$ and $b'' := a + \mathrm{idx} \cdot D_r = a'' + s_t D_{r+1}$, for every $0 \le i \le k$:
     - $(\mathrm{idx} - s_t x_{r+1}) - i x_{r+1} \ge M_{r+1} - (k + 1) x_{r+1} + 1 = 1$, so $a'' - i D_{r+1}$ lies in the left collar;
     - $\mathrm{idx} + i x_{r+1} = m - t + i x_{r+1} \le m - (M_{r+1} - k + 1) + k x_{r+1} = m - x_{r+1} + k - 1 \le m - 2$, so $b'' + i D_{r+1}$ lies in the right collar.
     Append $(a'', s_t)$ to $\mathcal{R}_{r+1}$.

   Notice that every spawned request in $\mathcal{R}_{r+1}$ satisfies the full symmetric margin $0 \le i \le k$ on both endpoints, and covers both $a'$ (or $b''$) and all interior points once fulfilled. Counting spawned requests gives $|\mathcal{R}_{r+1}| \le 2k |\mathcal{R}_r| \le k (2k)^r$.

*Final level ($r = L - 1$).* For each $(a, m) \in \mathcal{R}_{L-1}$, add all $m - 1 < p / D_{L-1}$ intermediate points $\{a + j D_{L-1} : 1 \le j \le m - 1\}$ directly to $A_+$. By the endpoint margins established at stage $L - 2$, every element of $A_+ \setminus B_1^-$ is now the center of a $(2k + 1)$-AP contained in $A_+$.

*Symmetrization and size bound.* Define $A := A_+ \cup (-A_+)$. Because $A_1 = -A_1$ and $B_1^- = -B_1^+$, every $v \in B_1^-$ has $-v \in B_1^+ \subseteq A_+ \setminus B_1^-$, so negating a $(2k + 1)$-AP in $A_+$ centered at $-v$ gives a $(2k + 1)$-AP in $-A_+ \subseteq A$ centered at $v$. Likewise every $v \in -A_+$ is covered by negating the AP for $-v$ (or directly in $A_+$ if $v \in B_1^+$). Thus $A$ is $S_k$-type. Since $A_1$ is already symmetric,
$$|A| \le |A_1| + 2 |A_+ \setminus A_1| \le (2 M_1 + 1) + \sum_{r=1}^{L-2} 2 \cdot k(2k)^{r-1} \cdot 2(k + 1) x_{r+1} + 2 \cdot k(2k)^{L-2} \frac{p}{D_{L-1}},$$
which simplifies to
$$|A| \le (k x_1 + k + 2) + \sum_{r=1}^{L-2} 2 (2k)^r (k + 1) x_{r+1} + (2k)^{L-1} \frac{p}{D_{L-1}}.$$

*Sub-polynomial optimization.* For $k \ge 1$ and $p \ge (4(k + 1))^9$, set $B := 4(k + 1) \ge 8$ and choose $L := \lfloor \sqrt{\log p / \log B} \rfloor \ge 3$, so $L^2 \log B \le \log p < (L + 1)^2 \log B$. Write the coefficient list $c_0 := k$, $c_r := 2(2k)^r (k + 1)$ ($1 \le r \le L - 2$), and $c_{\mathrm{last}} := (2k)^{L-1}$. Their product satisfies
$$P_c := c_{\mathrm{last}} \prod_{r=0}^{L-2} c_r = k (2(k + 1))^{L-2} (2k)^{L(L-1)/2} \le B^{L(L-1)/2 + L - 1} = B^{(L^2 + L - 2)/2}.$$
Set $A_* := (P_c p)^{1/L}$ and $x_{r+1} := \lceil A_* / c_r \rceil$ ($0 \le r \le L - 2$). We verify the side conditions explicitly:
1. Since $c_{L-2} = 2(2k)^{L-2}(k + 1) \le B^{L - 1} / 2$, we have $2(k + 1) c_{L-2} \le (k + 1) B^{L - 1} \le B^L / 4$. Meanwhile $P_c \ge 1$ and $p \ge B^{L^2}$, so $A_*^L = P_c p \ge B^{L^2} \ge (B^L / 4)^L$ holds for every $L \ge 3$. Therefore $x_{r+1} \ge A_* / c_r \ge A_* / c_{L-2} \ge 2(k + 1) > k + 1$ for every $0 \le r \le L - 2$.
2. Because $x_1 < A_* / k + 1 \le 2 A_* / k$, we have $k x_1 + x_1 + k + 2 \le 4 A_* + 2k + 3$. Using $P_c \le B^{(L^2 + L - 2)/2}$ and $p \ge B^{L^2}$ with $L \ge 3$ and $B \ge 8$:
   $$\frac{A_*}{p} = P_c^{1/L} p^{-(L-1)/L} \le B^{(L + 1)/2 - 1/L - L(L - 1)} \le B^{-(2 L^2 - 3 L - 1)/2} \le B^{-4} \le \frac{1}{4096},$$
   while $2k + 3 < B \le B^{-8} p \le 8^{-8} p$; hence $k x_1 + x_1 + k + 2 \le 4 A_* + 2k + 3 < (\frac{4}{4096} + 8^{-8}) p < p$.
3. Because $A_* / c_r \ge 2(k + 1) \ge 4$, we have $x_{r+1} < \frac{3}{2} A_* / c_r$, so
   $$D_{L-1} = \prod_{r=0}^{L-2} x_{r+1} < \left(\frac{3}{2}\right)^{L-1} \frac{A_*^{L-1}}{\prod_{r=0}^{L-2} c_r} = \left(\frac{3}{2}\right)^{L-1} c_{\mathrm{last}} \frac{p}{A_*} < p,$$
   using $(3/2)^{L-1} c_{\mathrm{last}} < B^{L-1} \le B^L / 4 \le A_*$.

Summing the $L$ terms gives $|A| \le L A_* + \sum_{r=0}^{L-2} c_r + k + 2 \le (L + 2) A_*$ (since $\sum_{r=0}^{L-2} c_r + k + 2 \le 2 c_{L-2} + 2k + 2 \le 2 A_*$). From $A_* = P_c^{1/L} p^{1/L} \le B^{(L + 1)/2} p^{1/L}$, taking natural logarithms gives
$$\log |A| \le \log(L + 2) + \frac{L + 1}{2} \log B + \frac{\log p}{L}.$$
Using $L \le \sqrt{\log p / \log B} < L + 1$ and $L \ge 3$ (so $(L + 1)/L \le 4/3$ and $\log(L + 2) < \frac{1}{2} L \log B$ since $L + 2 < 8^{L/2}$ for all $L \ge 3$), we obtain
$$\log |A| \le \left(\frac{1}{2} + \frac{1}{2} \cdot \frac{4}{3} + \frac{4}{3}\right) \sqrt{\log p \cdot \log B} = \frac{5}{2} \sqrt{\log p \cdot \log B} < 3 \sqrt{\log p \cdot \log(4(k + 1))}. \qquad \square$$

---

### 3.3. Proof of Theorem 2

**Proof of Theorem 2(a).** Fix $k \ge 1$ and a prime $p \ge 85{,}000\, k^7 (k + 1)^2$. Apply Theorem 3(b) with $L = 4$. Set
$$A_* := 4 \big(k^7 (k + 1)^2 p\big)^{1/4}, \qquad x_1 := \left\lceil \frac{A_*}{k} \right\rceil, \qquad x_2 := \left\lceil \frac{A_*}{4 k (k + 1)} \right\rceil, \qquad x_3 := \left\lceil \frac{A_*}{8 k^2 (k + 1)} \right\rceil.$$
From $p \ge 85{,}000\, k^7 (k + 1)^2$ and $85{,}000^{1/4} > 17.0747$, we have:
1. $A_* > 4 \cdot 17.0747\, k^{7/2} (k + 1) = 68.2988\, k^{7/2} (k + 1)$.
2. $x_1 > x_2 > x_3 \ge \frac{A_*}{8 k^2 (k + 1)} > 8.537\, k^{3/2} \ge 4.268(k + 1) > k + 1$ for all $k \ge 1$.
3. Also $A_* \le 4 \cdot 85{,}000^{-1/4} \sqrt{p} < 0.2343 \sqrt{p}$. Since $p \ge 340{,}000$ and $k < (p / 85{,}000)^{1/9}$ (from $p \ge 85{,}000\, k^7 (k + 1)^2 > 85{,}000\, k^9$), $k x_1 + x_1 + k + 2 < 2 A_* + 2k + 3 < 0.5 \sqrt{p} + 5 k < p$.
4. Since $A_* / c_r > 8.537 > 8$ for each $r \in \{0, 1, 2\}$, we have $x_{r+1} < A_* / c_r + 1 < \frac{9}{8} A_* / c_r$, so
   $$D_3 = x_1 x_2 x_3 < \left(\frac{9}{8}\right)^3 \frac{A_*^3}{32 k^4 (k + 1)^2} = 2\left(\frac{9}{8}\right)^3 \frac{k^{5/4}}{(k + 1)^{1/2}} p^{3/4} < 2.85\, k^{3/4} p^{3/4} < p$$
   because $2.85^4 k^3 < 66\, k^3 < 85{,}000\, k^7 (k + 1)^2 \le p$.
5. By Theorem 3(b) for $L = 4$ (using $x_1 x_2 x_3 \ge A_*^3 / (32 k^4 (k + 1)^2)$ so $8 k^3 p / D_3 \le 256 k^7 (k + 1)^2 p / A_*^3 = A_*$):
   $$S_k(p) \le (k x_1 + k + 2) + 4 k (k + 1) x_2 + 8 k^2 (k + 1) x_3 + \frac{8 k^3 p}{D_3} < 4 A_* + E(k),$$
   where $E(k) := 8 k^2 (k + 1) + 4 k (k + 1) + 2 k + 2 = (8 k^2 + 4 k + 2)(k + 1) \le 14 k^2 (k + 1) \le 14 k^{7/2} (k + 1) < \frac{14}{68.2988} A_* < 0.2050\, A_*$.
   Hence
   $$S_k(p) < 4.2050\, A_* \le 4.2050 \cdot 4 \cdot 85{,}000^{-1/4} \sqrt{p} < 0.9851 \sqrt{p} < \sqrt{p}.$$
Thus $S_k(p)^2 < p$ (and $p \ge 340{,}000 > 2k + 1$), so Theorem 1 yields $(p - k, p - k)$-choosability.

**Proof of Theorem 2(b).** Fix $k \ge 1$ and a prime $p \ge \max(500,\, 36 k^2 L^2)$ where $L := \lfloor \log_2 p \rfloor \ge 8$. Apply Theorem 3(b) with $L_{\mathrm{lev}} = 2$ and $x_1 := \lceil \sqrt{2 p} \rceil$. Since $\sqrt{p} \ge 6 k L \ge 48 k$, we have $p > 2k + 1$, $x_1 \ge \sqrt{2 p} > 67 k > k + 1$, and
$$k x_1 + x_1 + k + 2 < 2 k (\sqrt{2 p} + 1) + k + 2 \le \frac{\sqrt{p}}{24} (\sqrt{2 p} + 2) + 2 < 0.07\, p < p.$$
By Theorem 3(b) for $L_{\mathrm{lev}} = 2$,
$$S_k(p) \le (k x_1 + k + 2) + \frac{2 k p}{x_1} < k(\sqrt{2 p} + 1) + k + 2 + k \sqrt{2 p} = 2\sqrt{2}\, k \sqrt{p} + 2 k + 2.$$
Because $2k + 2 \le 4k \le \frac{4}{48} k \sqrt{p} < 0.0834\, k \sqrt{p}$, we obtain $S_k(p) < 2.912\, k \sqrt{p}$. Combining with $S_1(p) \le 2 L$ (Nagy–Pach, arXiv:2107.03956v1, Lemma 1),
$$S_1(p) S_k(p) < 2 L \cdot 2.912\, k \sqrt{p} = 5.824\, k L \sqrt{p} \le \frac{5.824}{6}\, p < 0.971\, p < p.$$
Theorem 1 then gives $(p - 1, p - k)$-choosability.

Finally, to verify that $p \ge p_0(k) := 1{,}000\, k^2 (\lfloor \log_2(k + 1) \rfloor + 4)^2$ implies $p \ge \max(500,\, 36 k^2 (\log_2 p)^2)$: set $b := \lfloor \log_2(k + 1) \rfloor + 4 \ge 5$, so $b - 4 \le \log_2(k + 1) < b - 3$, hence $k < 2^{b - 3}$, and $p_0(k) \ge 25{,}000 > 500$. Notice $\log_2 b \le b / 2$ for all $b \ge 5$ (at $b = 5$, $\log_2 5 < 2.33 < 2.5$, and $\frac{d}{db}(b/2 - \log_2 b) = \frac{1}{2} - \frac{1}{b \ln 2} > 0$ for all $b \ge 3$). Because $t / (\log_2 t)^2$ is strictly increasing for $t > e^2$, checking $t = p_0(k)$ suffices:
$$\log_2 p_0(k) = \log_2(1000) + 2 \log_2 k + 2 \log_2 b < 10 + 2(b - 3) + b = 3 b + 4 \le 3.8\, b < \sqrt{\frac{1000}{36}}\, b,$$
using $b \ge 5$ and $\sqrt{1000/36} > 5.27$. Squaring gives $36 k^2 (\log_2 p_0(k))^2 < 1000 k^2 b^2 = p_0(k)$. $\square$

---

### 3.4. Proof of Theorem 4

**Proof of Theorem 4(a).** Suppose $M \in \mathrm{GL}_n(\mathbb{F}_p)$ is a minimal-dimension counterexample to $\prod_{i=1}^n (1 - g^{e_i}) \prod_{i=1}^n (1 - g^{a_i}) \neq 0 \in \mathbb{F}_p[\mathbb{F}_p^n]$, and suppose for contradiction that there exists a nonzero codeword $(x, M x) \in K^\perp$ with Hamming weight $w := \mathrm{wt}(x) + \mathrm{wt}(M x) \le p - 1$. Since $M$ is nonsingular and $x \neq 0$, both $x$ and $M x$ are nonzero; fix $j \in [n]$ with $(M x)_j = \langle x, a_j \rangle \neq 0$. Define the linear functional $\varphi: \mathbb{F}_p^n \to \mathbb{F}_p$ by $\varphi(v) := \langle x, v \rangle$. Set
$$\lambda_i := \begin{cases} x_i^{-1} & \text{if } x_i \neq 0, \\ 1 & \text{if } x_i = 0, \end{cases} \qquad \mu_r := \begin{cases} (M x)_r^{-1} & \text{if } (M x)_r \neq 0, \\ 1 & \text{if } (M x)_r = 0, \end{cases}$$
for $i \in [n]$ and $r \in [n] \setminus \{j\}$, and form $Q := \prod_{i=1}^n (1 - g^{\lambda_i e_i}) \prod_{r \neq j} (1 - g^{\mu_r a_r}) \in \mathbb{F}_p[\mathbb{F}_p^n]$. By unit rescaling, $Q (1 - g^{a_j}) = 0$, so $Q = g^{a_j} Q$ and hence $\operatorname{supp}(Q)$ is a union of full affine lines $v + \mathbb{F}_p a_j$. On the other hand, every $u \in \operatorname{supp}(Q)$ has the form $u = \sum_{i=1}^n \alpha_i \lambda_i e_i + \sum_{r \neq j} \beta_r \mu_r a_r$ ($\alpha_i, \beta_r \in \{0, 1\}$), so
$$\varphi(u) = \sum_{i : x_i \neq 0} \alpha_i + \sum_{r \neq j : (M x)_r \neq 0} \beta_r \in \{0, 1, \dots, w - 1\} \pmod p.$$
Since $w - 1 \le p - 2$, the image $\varphi(\operatorname{supp}(Q))$ omits at least one residue in $\mathbb{F}_p$. Yet for any $v \in \mathbb{F}_p^n$, $\varphi(v + \mathbb{F}_p a_j) = \varphi(v) + \mathbb{F}_p (M x)_j = \mathbb{F}_p$ because $(M x)_j \neq 0$. Thus $\operatorname{supp}(Q)$ contains no full $a_j$-line, forcing $Q = 0$. Applying Step 4 of the proof of Theorem 1 (with $k_1 = k_2 = 1$) reduces to an invertible $(n - 1) \times (n - 1)$ submatrix $M_{j, \ell}$ satisfying the same vanishing identity, contradicting the minimality of $n$. In particular, for any standard basis vector $x = e_k$, $1 + \mathrm{wt}(M e_k) \ge p$ gives $\mathrm{wt}(M e_k) \ge p - 1$ (and symmetrically for $M^{-1}$), whence $n \ge p - 1$.

If $M \in \mathrm{GL}_n(\mathbb{F}_p)$ is any counterexample to $(p - 1, p - 1)$-choosability or to the Alon–Jaeger–Tarsi conjecture over $\mathbb{F}_p$, then Proposition 1 of Nagy–Pach (arXiv:2107.03956v1) implies $M$ violates mod-$p$ group-ring non-vanishing; choosing a minimal-dimension counterexample to mod-$p$ group-ring non-vanishing of dimension $n_0 \le n$ gives $n \ge n_0 \ge p - 1$. Sharpness at $p = 3$ is verified directly for $M = \begin{pmatrix} 1 & 1 \\ 1 & 2 \end{pmatrix}$ in Section 4.

**Proof of Theorem 4(b).** Let $p$ be an odd prime and consider $R := \prod_{i=1}^n (1 + g^{e_i}) \prod_{i=1}^n (1 + g^{a_i}) \in \mathbb{F}_2[\mathbb{F}_p^n]$. Expanding $R$ shows that $\Coeff(g^w, R) \equiv r_M(w) \pmod 2$, where $r_M(w)$ is the multiplicity of $w$ in $\{0, 1\}^n + M^\top \{0, 1\}^n$. Since $\gcd(2, p^n) = 1$, Maschke's theorem implies that $\overline{\mathbb{F}}_2[\mathbb{F}_p^n]$ is semisimple and diagonalized by the $p^n$ characters $\chi_x: g^v \mapsto \zeta_p^{\langle x, v \rangle}$ ($x \in \mathbb{F}_p^n$), where $\zeta_p \in \overline{\mathbb{F}}_2^*$ is a primitive $p$-th root of unity. For each $x \in \mathbb{F}_p^n$,
$$\chi_x(R) = \prod_{i=1}^n (1 + \zeta_p^{x_i}) \prod_{i=1}^n (1 + \zeta_p^{(M x)_i}).$$
Because $\operatorname{char}(\overline{\mathbb{F}}_2) = 2$, $1 + \zeta_p^c = 0 \iff c \equiv 0 \pmod p$. Hence $\chi_x(R) \neq 0$ if and only if $x \in (\mathbb{F}_p^*)^n$ and $M x \in (\mathbb{F}_p^*)^n$. By semisimplicity, $R \neq 0$ (i.e., some $r_M(w)$ is odd) if and only if there exists $x \in \mathbb{F}_p^n$ with $\chi_x(R) \neq 0$.

**Proof of Theorem 4(c).** For fixed $\lambda, \mu \in (\mathbb{F}_p^*)^n$, let $U(\lambda, \mu) := \{ w \in \mathbb{F}_p^n : r_{\lambda, \mu}(w) = 1 \}$. Since $\sum_w r_{\lambda, \mu}(w) = 4^n$ and $r(r - 2) \ge 0$ for every integer $r \neq 1$ (while $r(r - 2) = -1$ at $r = 1$), we have
$$E(S(\lambda), T(\mu)) - 2 \cdot 4^n = \sum_{w \in \mathbb{F}_p^n} r_{\lambda, \mu}(w) (r_{\lambda, \mu}(w) - 2) \ge -|U(\lambda, \mu)|,$$
so $|U(\lambda, \mu)| \ge 2 \cdot 4^n - E(S(\lambda), T(\mu))$. If $w \in U(\lambda, \mu)$, then in $\prod_{i=1}^n (1 - g^{\lambda_i e_i}) \prod_{i=1}^n (1 - g^{\mu_i a_i}) \in \mathbb{F}_p[\mathbb{F}_p^n]$ the coefficient of $g^w$ is $\pm 1 \not\equiv 0 \pmod p$, so by unit rescaling $P(M) \neq 0$ in $\mathbb{F}_p[\mathbb{F}_p^n]$.

To evaluate $\mathbb{E}_{\lambda, \mu}[E(S(\lambda), T(\mu))]$, expand $E(S(\lambda), T(\mu))$ as the number of quadruples $(\alpha, \alpha', \beta, \beta') \in \{0, 1\}^{4n}$ such that
$$\sum_{i=1}^n (\alpha_i - \alpha'_i) \lambda_i e_i + \sum_{j=1}^n (\beta_j - \beta'_j) \mu_j a_j = 0.$$
Write $\delta_i := \alpha_i - \alpha'_i \in \{-1, 0, 1\}$ and $\gamma_j := \beta_j - \beta'_j \in \{-1, 0, 1\}$. For fixed $(\delta, \gamma)$, the number of $(\alpha, \alpha', \beta, \beta')$ realizing $(\delta, \gamma)$ is $2^{2n - \mathrm{wt}(\delta) - \mathrm{wt}(\gamma)}$. Notice that the equation $\sum_i \delta_i \lambda_i e_i + \sum_j \gamma_j \mu_j a_j = 0$ says precisely that $c := (\delta_1 \lambda_1, \dots, \delta_n \lambda_n,\, \gamma_1 \mu_1, \dots, \gamma_n \mu_n) \in K = \{ (-M^\top v, v) \}$ (using $\sum_i u_i e_i + \sum_j v_j a_j = 0 \iff u = -M^\top v$). For each fixed $c \in K$ with support of size $w = \mathrm{wt}(c)$, the probability over uniform $(\lambda, \mu) \in (\mathbb{F}_p^*)^{2n}$ that a given $(\delta, \gamma)$ with matching support $\operatorname{supp}(\delta, \gamma) = \operatorname{supp}(c)$ satisfies $(\delta \circ \lambda, \gamma \circ \mu) = c$ is $(p - 1)^{-w}$, and there are $2^w$ sign choices $(\delta, \gamma) \in \{\pm 1\}^w$ on $\operatorname{supp}(c)$ (each realized by $2^{2n - w}$ pairs $(\alpha, \alpha', \beta, \beta')$). Summing over all $c \in K$:
$$\mathbb{E}_{\lambda, \mu}[E(S(\lambda), T(\mu))] = \sum_{c \in K} 2^{\mathrm{wt}(c)} \cdot 2^{2n - \mathrm{wt}(c)} \cdot (p - 1)^{-\mathrm{wt}(c)} = 4^n W_K\!\left(\frac{1}{p - 1}\right).$$
The second equality follows from the MacWilliams identity for the $n$-dimensional linear code $K \subseteq \mathbb{F}_p^{2n}$ and its dual $K^\perp$:
$$W_K(z) = \frac{(1 + (p - 1) z)^{2n}}{p^n} W_{K^\perp}\!\left(\frac{1 - z}{1 + (p - 1) z}\right),$$
evaluated at $z = \frac{1}{p - 1}$, where $1 + (p - 1)z = 2$ and $\frac{1 - z}{1 + (p - 1)z} = \frac{p - 2}{2(p - 1)}$. Hence $W_K(1/(p - 1)) < 2$ implies $\mathbb{E}_{\lambda, \mu}[|U(\lambda, \mu)|] > 0$, so some $(\lambda, \mu)$ has a unique-sum element. $\square$

---

## 4. Verification

Two independent verifiers sharing no code were run on Apple M5 Max (macOS, 18 CPU cores, 128 GB RAM):
1. Pure Python 3 stdlib verifier (`verify/verify_python.py`, exact `int` and `fractions.Fraction` arithmetic).
2. Standalone C++17 verifier (`verify/verify_cpp.cpp`, exact `__int128_t` integer arithmetic, compiled with `clang++ -O3 -std=c++17 -Wall -Wextra` with zero warnings).

**Commands:**
```bash
python3 verify/verify_python.py
clang++ -O3 -std=c++17 -Wall -Wextra verify/verify_cpp.cpp -o verify/verify_cpp && ./verify/verify_cpp
```

**What both verifiers check independently:**
- Construct concrete $L$-level $S_k$-type sets for 10 parameter sets across $L \in \{2, 3, 4, 5\}$, $k \in \{2, 3\}$, and $p \in \{1009, 5003, 10007, 50021, 100003, 500009\}$, verify the exact $S_k$-type membership definition for every element of $A$, and assert $|A|$ satisfies the closed-form bound of Theorem 3(b). Both verifiers produce identical cardinalities (`173, 395, 585, 557, 1309, 1179, 2915, 6501, 5433, 5231`).
- Evaluate the exact threshold inequalities of Theorem 2(a) ($p = 85{,}000\, k^7 (k + 1)^2$: Python `k in [1..200] U {500, 1000, 5000, 10000}` giving max $\mathrm{ub}^2 / p = 0.888269 < 1$; C++17 `k in [1..40]` using integer ceiling giving `0.889706 < 1`) and Theorem 2(b) ($p = 1{,}000\, k^2 (\lfloor \log_2(k + 1) \rfloor + 4)^2$: Python `k in [1..200] U {500, 1000, 5000, 10000}` and C++17 `k in [1..5000]`, both giving max $S_1 S_k / p = 0.596501 < 1$).
- Explicitly multiply $\prod_{i=1}^n (1 - g^{e_i})^{k_1} \prod_{i=1}^n (1 - g^{a_i})^{k_2}$ in $\mathbb{F}_p[\mathbb{F}_p^n]$ for concrete $2 \times 2$ invertible matrices at $(p, k_1, k_2) \in \{(7, 1, 2), (7, 2, 2), (11, 2, 2)\}$ (asserting nonzero) and for the $p = 3$ tetracode $M = \begin{pmatrix} 1 & 1 \\ 1 & 2 \end{pmatrix}$ at $(3, 1, 1)$ (asserting zero).
- Verify Theorem 4(a)–(c) in both Python and C++17: the $p = 3$ tetracode has $d_{\min}(K^\perp) = 3 = p$ and exactly $8$ nonempty subset-sum multiplicities, all equal to $2$; characteristic-2 parity equivalence holds on tested invertible $2 \times 2$ matrices over $\mathbb{F}_3$ and $\mathbb{F}_5$; and the MacWilliams energy identity holds exactly at $p = 5, n = 2, M = \begin{pmatrix} 1 & 2 \\ 3 & 4 \end{pmatrix}$ ($\mathrm{LHS} = W_K(1/4) = (4/5)^2 W_{K^\perp}(3/8) = 41/32$).
- Exhaustively verify $S_1(5) > 2$, $S_1(17) > 4$, and $S_1(37) > 6$ (the three primes $p \le 79$ with $p - 1$ a perfect square).
- **Mutation tests:** Both verifiers corrupt a valid $S_2$-set by deleting elements and assert the $S_k$ checker rejects the corrupted set, and assert that the $p = 3$ tetracode fails group-ring non-vanishing.

**Runtimes:** `verify_python.py` completed in `0.05s`; `verify_cpp` completed in `0.01s`.

**What the verifiers do NOT check:** They check concrete finite instances, exact rational inequalities on the tested ranges of $k$, and explicit algebraic identities; they do not formally machine-check the general proofs of Theorems 1–4 for all $(p, n, k_1, k_2)$.

---

## 5. Scope and limits

1. **Remaining small primes for $k_1 = k_2 = 1$:** For the classical Alon–Jaeger–Tarsi conjecture ($k_1 = k_2 = 1$), Theorem 1 replaces the Nagy–Pach condition $S_1(p)^2 < p - 1$ with $S_1(p)^2 < p$. By Nagy–Pach (arXiv:2107.03956v1, Appendix), $S_1(p) < \sqrt{p - 1}$ holds if and only if $61 < p \neq 79$ (in particular, $S_1(79) \ge 9$, so $S_1(79)^2 \ge 81 > 79$). The only primes $p \le 79$ where an integer could satisfy $\sqrt{p - 1} \le S_1(p) < \sqrt{p}$ are the square-plus-one primes $p \in \{5, 17, 37\}$, for which both verifiers exhaustively confirm $S_1(5) > 2$, $S_1(17) > 4$, and $S_1(37) > 6$. Thus Theorem 1 does not close any of the 17 remaining primes $\{5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 79\}$.
2. **Distance to full DeVos conjecture:** DeVos's conjecture predicts $(k + 2, p - k)$-choosability (linear in $k$). Theorem 2(a) gives $(p - k, p - k)$-choosability for $p \ge 85{,}000\, k^7 (k + 1)^2$, and Theorem 2(b) gives $(p - 1, p - k)$-choosability for $p \ge 1{,}000\, k^2 (\lfloor \log_2(k + 1) \rfloor + 4)^2$. Whether $S_k(p) = O_k(\log p)$ holds for fixed $k \ge 2$ remains open.
3. **Unread sources:** The original 1982 conference proceedings volume containing Jaeger (1982) was not directly consulted and is cited via Nagy–Pach (arXiv:2107.03956v1, §1). Nagy–Pach (arXiv:2604.26320, April 2026) and Nedev (2009, DOI: 10.1090/S0025-5718-09-02237-6) were inspected by abstract/bibliographic summary only. The full published JEMS PDF (DOI: 10.4171/JEMS/1640) was not separately compared against arXiv:2107.03956v1.
4. **Formal verification:** Theorems 1–4 are proved on paper and checked on finite instances by two independent scripts, not formalized in Lean 4 or another proof assistant.

---

## 6. AI disclosure

Text and code were produced with substantial help from AI systems; the author directed the work.

---

## References

1. N. Alon and M. Tarsi, *A nowhere-zero point in linear mappings*, Combinatorica **9** (1989), no. 4, 393–395. DOI: 10.1007/BF02125351.
2. M. DeVos, *Matrix choosability*, Journal of Combinatorial Theory, Series A **90** (2000), no. 1, 197–209. DOI: 10.1006/jcta.1999.3026.
3. F. Jaeger, problem presented at the 6th Hungarian Combinatorial Colloquium (Eger, 1981), in *Finite and Infinite Sets*, Vol. II (A. Hajnal, L. Lovász, and V. T. Sós, eds.), North-Holland, Amsterdam, 1982, p. 879. (Cited via Nagy–Pach, arXiv:2107.03956v1, §1; original volume not directly consulted.)
4. J. Nagy and P. P. Pach, *The Alon–Jaeger–Tarsi conjecture via group ring identities*, Journal of the European Mathematical Society (published online), DOI: 10.4171/JEMS/1640, arXiv:2107.03956v1.
5. J. Nagy and P. P. Pach, *On a group ring identity related to the Alon–Jaeger–Tarsi conjecture*, preprint (April 2026), arXiv:2604.26320. (Abstract consulted only.)
6. Z. Nedev, *An algorithm for finding a nearly minimal balanced set in $\mathbb{F}_p$*, Mathematics of Computation **78** (2009), no. 268, 2259–2267. DOI: 10.1090/S0025-5718-09-02237-6. (Summary/bibliographic entry consulted only.)
