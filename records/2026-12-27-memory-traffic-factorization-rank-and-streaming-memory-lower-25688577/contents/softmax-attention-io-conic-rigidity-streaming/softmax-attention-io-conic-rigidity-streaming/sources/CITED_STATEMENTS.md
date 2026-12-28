# Cited statements of two external Zenodo records (verbatim, theorem text only)

This folder lets a reader without network access check the external statements that the paper cites from two Zenodo records. Each quotation below is copied verbatim from the named file (no edits other than the surrounding headings); proofs are not reproduced. Both records are published under CC BY 4.0. The files were downloaded on 27 December 2026 through the public record-file links listed below, and the MD5 checksums shown by Zenodo were compared with the downloaded files; the same files are included in this folder (`sources/zenodo-25655419/`, `sources/zenodo-25107898/`).

## 1. Pullagurla (2026), doi:10.5281/zenodo.25655419 (version 2)

Record: https://zenodo.org/records/25655419

| File in the record | SHA-256 | MD5 (as listed by Zenodo) |
|---|---|---|
| `io-bounds-linear-algebra-fourier-tensors.pdf` | `e2548210ce1c85a1fca0bb5716a981c11a7f731d6b2278458411ece585f58d6b` | `04e64ad44340b4ade6ce737ba79a5dba` |
| `io-bounds-linear-algebra-fourier-tensors.zip` | `cec442dc5fa9b628547c9770c6ca80e73f698bb157bdf322c10d26368ba3944a` | `ad6f6543c8e1522592ff56a989dcfdc9` |

Inside the zip: `io-bounds-linear-algebra-fourier-tensors/paper/io-bounds-linear-algebra-fourier-tensors.md` (SHA-256 `92355cbf2dbb80432ff77149a2033500cfbedaccd9a7744cc06af88390ea0a22`, the Markdown source of the PDF), `io-bounds-linear-algebra-fourier-tensors/lean/TripodExtract.lean` (SHA-256 `61604ceb67e6e5ae433f618612d0aaae32df84a6636c4f2d7ece1517b35a03aa`) and `io-bounds-linear-algebra-fourier-tensors/lean/axioms.log` (SHA-256 `bf02bcdba3bd15395fcdaf25062cce2a3e016c4372638e3ac7aa81be79d32444`). The quotations in 1.1–1.5 and 1.8 are from the Markdown source (lines given); 1.6 and 1.7 are from the Lean file and the axiom log.

Used in the paper: Section 2.1 model (Part I, distributed memory), Lemma 7 (extended in Lemma I.2), Lemmas 1–2 (Hypothesis (A$_{9/4}$) of Lemma I.3(2); only Lemma 1 is checked in Lean, Lemma 2 is proved on paper in that record), and Theorem 1 (cited in Step 2 of the proof of Theorem I.1, which follows its pattern; Proposition I.4 repeats those steps). Other statements of the record, such as its Lemma 5, are not used. The complete record files are in `sources/zenodo-25655419/` (see `sources/README.md`).

### 1.1 Section 2.1, distributed-memory model (line 115)

> In the **$P$-processor distributed-memory model with finite local memory**, $P \ge 1$ processors each have local memory of capacity $M$ words and execute a globally timestamped causal sequence of local Compute steps, inter-processor Sends/Receives, and optional backing-store Loads/Stores. For each processor $p \in \{1, \dots, P\}$, $L_p$ counts the receive and load events of $p$, $S_p$ counts the send and store events of $p$ (a word that is sent or stored several times is counted each time), $W_p := L_p + S_p$, $W_{\mathrm{tot}} := \sum_{p=1}^P W_p$, and $W_{\max} := \max_{1 \le p \le P} W_p$.

### 1.2 Section 3.1, weights (line 144)

> **Weights.** For $a = (a_0, a_1, a_2) \in \mathbb{R}_{>0}^3$ set $h(a) := (a_0^{-1} + a_1^{-1} + a_2^{-1})^{-1}$, $d^*(a) := a_0 + a_1 + a_2 - h(a)$ (this is `Rectangle.dStar`, `Rectangle/Rows.lean:122`, written there as $x + y + z - xyz/(xy+yz+zx)$), $\alpha_i(a) := a_i / d^*(a)$, and $\gamma(a) := h(a)/d^*(a)$. Then $\alpha_0 + \alpha_1 + \alpha_2 = (d^*(a) + h(a))/d^*(a) = 1 + \gamma(a)$. Since $h(a) \le (a_0 + a_1 + a_2)/9$ (harmonic versus arithmetic mean), $d^*(a) \ge \frac{8}{9}(a_0+a_1+a_2) > 0$ and $\gamma(a) \in (0, 1/8]$, with $\gamma(a) = 1/8$ if and only if $a_0 = a_1 = a_2$. At $a = (1,1,1)$: $h = 1/3$, $d^* = 8/3$, $\alpha_i = 3/8$, $\gamma = 1/8$.

### 1.3 Lemma 1 (lines 148–152)

> **Lemma 1 (homogeneous tripod atlas; checked in Lean).** *For every prime $p$, with $K_p :=$ `AlgebraicClosure (ZMod p)` $= \overline{\mathbb{F}_p}$, there is an atlas $A$ : `Prices.Atlas` $K_p$ `Twig` such that*
>
> - *(T1) $A$ is homogeneous;*
> - *(T2) $\mathrm{label}\, A\, a = d^*(a)$ for every $a \in \mathbb{R}_{>0}^3$;*
> - *(T3) for every $a \in \mathbb{R}_{>0}^3$ and every three-leg coefficient array $G$ over $K_p$ with leg dimensions $(q_0, q_1, q_2)$, $A.\mathrm{price}(\mathrm{mark}\, a, G) \le \sum_{i=0}^2 a_i \log_2 q_i$.*

The next paragraph of the record (line 154) says that Lemma 1 is the Lean theorem `TripodExtract.sharp_tripod` (see 1.6).

### 1.4 Lemma 2 (lines 164–178)

> **Lemma 2 (the tripod functional).** *Fix a prime $p$, the atlas $A$ of Lemma 1, and $a \in \mathbb{R}_{>0}^3$; write $d^* = d^*(a)$ and $\alpha_i = \alpha_i(a)$. Place leg $i$ of every 3-tensor over $K_p$ at $\mathrm{mark}\, a\, i$ and define*
> $$\phi_a(X) := 2^{A.\mathrm{price}(\mathrm{mark}\, a,\, X)/d^*} \quad (X \ne 0), \qquad \phi_a(0) := 0.$$
> *Then:*
>
> 1. *(Spectral point.) There is a monotone ring homomorphism $f$ : `Tensor` $K_p$ `(Fin 3)` $\to \mathbb{R}$ with $\phi_a = f$. Hence $\phi_a \ge 0$; $\phi_a(X) \le \phi_a(Y)$ whenever $X \le Y$; $\phi_a(X \oplus Y) = \phi_a(X) + \phi_a(Y)$; $\phi_a(X \otimes Y) = \phi_a(X)\phi_a(Y)$; $\phi_a(\langle m \rangle) = m$; $\phi_a(\lambda X) = \phi_a(X)$ for $\lambda \in K_p^\times$; and $\phi_a(X) = 1$ for every nonzero rank-one $X$.*
> 2. *(Ordinary sums.) If $\Delta_1, \dots, \Delta_m$ are coefficient arrays in a common space $V_0 \otimes V_1 \otimes V_2$, then $\phi_a(\sum_t \Delta_t) \le \sum_t \phi_a(\Delta_t) \le m \max_t \phi_a(\Delta_t)$. Equivalently, when $\sum_t \Delta_t \ne 0$, $A.\mathrm{price}(\mathrm{mark}\, a, \sum_t \Delta_t) \le \max_{t : \Delta_t \ne 0} A.\mathrm{price}(\mathrm{mark}\, a, \Delta_t) + d^* \log_2 m$.*
> 3. *(Wires.) $\phi_a(E_{ij}(q)) = q^{(a_i + a_j)/d^*}$ for $i \ne j$ and every integer $q \ge 1$.*
> 4. *(Matrix multiplication.) Let $T_{n_1,n_2,n_3}$ have leg $0$ indexed by entries of $A$ ($n_1 \times n_2$), leg $1$ by entries of $B$ ($n_2 \times n_3$), leg $2$ by entries of $C$ ($n_1 \times n_3$), with coefficient $1$ at $((i,j),(j,k),(i,k))$ and $0$ elsewhere. Then*
>    $$A.\mathrm{price}(\mathrm{mark}\, a, T_{n_1,n_2,n_3}) = (a_0 + a_2)\log_2 n_1 + (a_0 + a_1)\log_2 n_2 + (a_1 + a_2)\log_2 n_3,$$
>    $$\phi_a(T_{n_1,n_2,n_3}) = n_1^{\alpha_0+\alpha_2}\, n_2^{\alpha_0+\alpha_1}\, n_3^{\alpha_1+\alpha_2}.$$
> 5. *(Transport.) If $\Delta = (B_0 \otimes B_1 \otimes B_2)(G)$ for a core array $G$ of format $d_0 \times d_1 \times d_2$ and arbitrary linear maps $B_i : K_p^{d_i} \to V_i$, then $\phi_a(\Delta) \le d_0^{\alpha_0} d_1^{\alpha_1} d_2^{\alpha_2}$. Every $\Delta$ whose three flattenings have ranks $(d_0, d_1, d_2)$ has such a representation, so the same bound holds in terms of flattening ranks.*
> 6. *(Decompositions.) If $T = \sum_{s=1}^N \Delta_s$ with each $\Delta_s$ as in part 5 with format $(a_s, b_s, c_s)$ (for instance of flattening ranks at most $(a_s, b_s, c_s)$), then $\phi_a(T) \le \sum_{s=1}^N a_s^{\alpha_0} b_s^{\alpha_1} c_s^{\alpha_2}$. In particular every rank decomposition of $T$ has at least $\phi_a(T)$ terms.*
> 7. *(Exponent surplus.) $0 < \gamma(a) \le 1/8$, with equality if and only if $a_0 = a_1 = a_2$ (where $\alpha_i = 3/8$).*
> 8. *(Zariski-closed sublevels.) For any fixed finite tensor format $V = K_p^{D_0} \otimes K_p^{D_1} \otimes K_p^{D_2}$ and any $B \ge 0$: if $\phi_a(T') \le B$ for all $T' \in \mathcal{A} \subseteq V$, then $\phi_a(T) \le B$ for every $T \in \overline{\mathcal{A}}^{\mathrm{Zar}}$.*

### 1.5 Lemma 7 (lines 302–304)

> **Lemma 7 (Multi-Output Bilinear Segment Decomposition).** *Let $K$ be an algebraically closed field, and suppose a $P$-processor formal rational red-blue pebble algorithm with local memory $M$ per processor computes rational functions $y_1, \dots, y_h \in K(X)$. Let $X_0$ be a point at which no denominator evaluated by the algorithm vanishes, and let $X = X_0 + L_1(A) + L_2(B)$ with $L_1, L_2$ homogeneous linear. (In the square-root model of §2.1, with $\operatorname{char}(K) \neq 2$, let instead $X_0$ be a base point at which every operation is admissible and let $X = X_0 + Y$ with $Y = L_1(A) + L_2(B)$.) Let $T_{\mathrm{out}} \in K^{n_A} \otimes K^{n_B} \otimes K^h$ be the tensor whose $o$-th slice along the third leg is the degree-$(1,1)$ component of $y_o$ under this substitution. Fix an integer segment budget $\Lambda \ge 1$ and segments $(p, t)$ with $L_{p,t} + S_{p,t} \le \Lambda$ as in Lemma 6, and put $u_{p,t} := M + L_{p,t}$, $v_{p,t} := M + S_{p,t}$. Then there are tensors $\Theta_{p,t} \in K^{n_A} \otimes K^{n_B} \otimes K^h$ with*
> $$T_{\mathrm{out}} = \sum_{p=1}^P \sum_{t=1}^{T_p} \Theta_{p,t}, \qquad \operatorname{flattening}(\Theta_{p,t}) \le (u_{p,t},\, u_{p,t},\, v_{p,t}).$$
> *Consequently, for any linear maps $G_1, G_2, G_3$ on the three legs, $(G_1 \otimes G_2 \otimes G_3) T_{\mathrm{out}} = \sum_{p,t} (G_1 \otimes G_2 \otimes G_3)\Theta_{p,t}$, and each summand still has flattening ranks at most $(u_{p,t}, u_{p,t}, v_{p,t})$. The statement holds verbatim over any field $K$ when the algorithm uses no square-root gates.*

### 1.6 `lean/TripodExtract.lean`, lines 148–159 and 163

```lean
/-- Combined unconditional statement over every `AlgebraicClosure (ZMod p)`: one atlas on the
tripod whose shared-label price is `dStar` at every positive arm triple and which transports
every three-leg tensor from the origin. -/
theorem sharp_tripod (p : ℕ) [Fact p.Prime] :
    ∃ A : Prices.Atlas (AlgebraicClosure (ZMod p)) Twig,
      Twig.Homogeneous A ∧
      (∀ a : Minimum.Vec, Minimum.Positive a → Twig.label A a = dStar (a 0) (a 1) (a 2)) ∧
      (∀ a : Minimum.Vec, Minimum.Positive a → ∀ T : Spectral.Raw (AlgebraicClosure (ZMod p)) (Fin 3),
        A.price (Twig.mark a) (Spectral.Tensor.ofRaw T) ≤
          ∑ i, a i * (Real.log (Fintype.card (T.leg i)) / Real.log 2)) := by
  obtain ⟨A, h, hz⟩ := exists_tripod p
  exact ⟨A, h, fun a ha => label_eq_dStar h hz a ha, fun a ha T => price_le_transport A a ha T⟩
...
#print axioms TripodExtract.sharp_tripod
```

### 1.7 `lean/axioms.log` (complete)

```text
# lake env lean TripodExtract.lean (openai/math lean/ @ 25d68c071b4859f800ddbe07a3d51f37830104d2, toolchain leanprover/lean4:v4.34.1); first run 2026-12-25T20:44Z, rerun 2026-12-26 with identical output
'TripodExtract.exists_tripod' depends on axioms: [propext, Classical.choice, Quot.sound]
'TripodExtract.label_eq_dStar' depends on axioms: [propext, Classical.choice, Quot.sound]
'TripodExtract.price_le_transport' depends on axioms: [propext, Classical.choice, Quot.sound]
'TripodExtract.sharp_tripod' depends on axioms: [propext, Classical.choice, Quot.sound]
exit=0
```

### 1.8 Theorem 1, opening and part 3 (lines 349 and 356–360; cited in the proof of Theorem I.1)

Step 2 of the proof of Theorem I.1 of the paper (and Proposition I.4, which repeats it) follows the proof pattern of this theorem (jet restriction, segment decomposition with budget $\Lambda = 16M$, specialization to $\overline{\mathbb F_p}$, the functional $\phi_{(1,1,1)}$, and the constant $16/864^{3/8}$); the paper reproves every step it uses and does not invoke this theorem's conclusion.

> **Theorem 1 (Algorithm-Independent I/O Bounds of Order $N^{9/4}/M^{1/8}$ for Dense Linear Algebra with Divisions).** *Let $K$ be any field (arbitrary characteristic, including $\operatorname{char}(K) \in \{2, 3\}$; for division-free algorithms computing polynomial maps such as $\det(X)$, $\operatorname{tr}(ABC)$, and $X^k$, $K$ may be replaced by any nonzero commutative ring $R$), and let $M \in \mathbb{Z}_{\ge 1}$. Every $P$-processor formal rational red-blue pebble algorithm (including $P = 1$, allowing arbitrary divisions, recomputation, mixed words, and adaptive algebraic computation trees over $\mathbb{R}/\mathbb{C}$ on every positive-measure/generic leaf) with local memory $M$ per processor satisfies:*
>
> 3. *(Matrix inversion $X^{-1}$, LU, single-factor $U$ or $L$, symmetric $LDL^\top$, Cholesky, Schur complement, $A^{-1}B$, TRSM $L^{-1}B$, and $k$-th matrix powering $X^k$ for all $k \ge 2$.)* Setting $c_{\mathrm{sq}} := \frac{16}{864^{3/8}} \approx 1.26744$:
>    - *Matrix inversion ($N \ge 2$), $X^2$ ($N \ge 2$), and full LU $(L, U)$ ($N \ge 2$):* $W_{\mathrm{tot}} \ge c_{\mathrm{sq}} \frac{\lfloor N/2 \rfloor^{3/2} \lceil N/2 \rceil^{3/4}}{M^{1/8}} - 16 P M$.
>    - *Single LU factor $U$ (or $L$), symmetric $LDL^\top$ (every char), Cholesky $X = LL^\top$ (in the formal rational-with-square-roots model, $\operatorname{char}(K) \neq 2$), and $X^k$ (every $k \ge 2$, every char), for $N \ge 3$:* $W_{\mathrm{tot}} \ge c_{\mathrm{sq}} \frac{(n_1 n_2 n_3)^{3/4}}{M^{1/8}} - 16 P M$ with $n_i = \lfloor (N+i-1)/3 \rfloor$.
>    - *General linear system $A^{-1}B$ ($n_1 \times n_1$ by $n_1 \times n_3$), Schur complement $D - CA^{-1}B$ ($n_1 \times n_2 \times n_3$), and unit lower-triangular TRSM $L^{-1}B$ ($N = n_1 + n_2$ by $m$):* obey the full square bound $c_{\mathrm{sq}} \frac{(d_1 d_2 d_3)^{3/4}}{M^{1/8}} - 16PM$ and, whenever $Y_i = \ln(d_i/\sqrt{M}) > 0$ lies in the active cone ($t_1, t_2, t_3 > 0$, $a = (t_3^{-1}, t_1^{-1}, t_2^{-1})$), the rectangular shifted-$U$ bound $W_{\mathrm{tot}} \ge \rho_{\mathrm{int}}(M,\gamma) \frac{(\gamma/2)^\gamma}{(\alpha_0+\alpha_1)^{\alpha_0+\alpha_1}\alpha_2^{\alpha_2}} M \exp U(Y_1, Y_2, Y_3) - P \lfloor 2M/\gamma \rfloor$ for $(d_1, d_2, d_3) = (n_1, n_1, n_3)$, $(n_1, n_2, n_3)$, and $(\lceil N/2 \rceil, \lfloor N/2 \rfloor, m)$ respectively.
>    In every part, single-processor $Q$ is given by $P = 1$ and bottleneck per-processor bandwidth satisfies $W_{\max} \ge W_{\mathrm{tot}} / P$.

## 2. Agrawal (2026), doi:10.5281/zenodo.25107898 (version 1, 11 December 2026)

Record: https://zenodo.org/records/25107898

| File in the record | SHA-256 | MD5 (as listed by Zenodo) |
|---|---|---|
| `Space_Bounds_for_Streaming_Softmax_Attention.pdf` | `4118afb7712c58780a259cc231c86dabc25eb3caec169cbe46ef8364ff80ca41` | `811627490a0cdb9dbb852fe0f12e163e` |

The PDF has no text source in the record; the quotations below were transcribed from pages 1, 2, 3 and 5 of the PDF, as given in each heading (mathematics written in LaTeX notation; wording unchanged).

Used in the paper: the error criterion (2) (Theorems IV.1B and IV.2), the assumptions of Section 1.1 and Theorem 1 (Table 1 and Theorem IV.4(3)), the continuation of the proof of Lemma 1 (adapted in Theorem IV.2, Regime A), Section 3 (Table 1) and the closing disclosure (Table 1 and Section 7.1).

### 2.1 Model (Section 1.1) and error criteria (page 1)

> At time $j \le n$ the algorithm receives $(k_j, v_j, q_j)$ and estimates $A/Z$. At $q = q_j$ define $u_i = e^{q^\top k_i}$, $Z = \sum_{i \le j} u_i$, $A = \sum_{i \le j} u_i v_i$, $p_i = u_i/Z$. Each sum includes the new key. Keys and queries lie in the Euclidean ball of radius $\sqrt{R}$ in $\mathbb{R}^d$. Values lie in $\mathbb{R}^{d_v}$ and form the rows of $V$. A state of $S$ bits takes at most $2^S$ values. All information retained from earlier steps counts toward $S$.

> We require one of two error guarantees. The first is the criterion of [2, Def. 2.2].
> $$\|\widehat{\mathrm{Att}} - A/Z\| \le \varepsilon \|p\|_2 \|V\|_F, \qquad (1)$$
> $$\|\widehat{\mathrm{Att}} - A/Z\| \le \varepsilon \quad (\|v_i\| \le 1). \qquad (2)$$

(Reference [2] of that paper is Chen et al., arXiv:2606.07205.) The abstract states: "Let $R$ bound the squared norms of keys and queries."

### 2.2 Theorem 1 (Section 1.2, page 1)

> **Theorem 1.** Let $d = (\log n)^{a+o(1)}$, $a > 1$. For either criterion the optimal worst-case space $S$ in bits satisfies the following bounds.
> 1. If $R = \Theta(\log n)$, then $S = \Omega\big(\min\{n, e^{R - R^2/(2d)}/\varepsilon\}\big)$, $S = \widetilde{O}\big(\min\{n, e^R/\varepsilon\}\big)$. These bounds agree up to polylogarithmic factors for $d = \Omega(\log^2 n)$.
> 2. If $R = (\log n)^{b+o(1)}$, $b < 1$, and $\varepsilon = n^{-\tau+o(1)}$, $\tau > 0$, then $S = n^{\min\{1,\, \tau(a-1)/(a-b)\}+o(1)}$.

### 2.3 Lemma 1 (Section 2, page 1; statement only)

> **Lemma 1.** Let $M$ be even with $2M \le n$. Suppose $z_1, \dots, z_M$ have common squared norm $R_0 \le R$. Write $G_{ij} = \exp(z_i^\top z_j)$, $D = \max_i \sum_j G_{ij}$, and $\lambda = \lambda_{\min}(G)$. If $90\varepsilon D \le \lambda$, either criterion requires $\Omega(M)$ bits.

Its proof reads a stored mass by appending $J = \lceil D/e^{R_0}\rceil$ copies of a key with value one and querying it; Theorem IV.2 (Regime A) of the present paper uses the same continuation.

### 2.4 Section 1 (Introduction), Section 3 (adaptive inputs), Sections 3.2, 3.3 and 3.4 (pages 1–3; transcribed)

Used in the paper: Table 1 (adaptive upper bounds), Theorem IV.4(3) (comparison with the exponent of Theorem 1(2)) and Section 7.1, Part IV(a). The transcription below is from the two-column PDF; mathematics in LaTeX notation, wording unchanged.

Section 1 (Introduction; the questions addressed), page 1, before the heading of Section 1.1:

> They also ask whether the algorithm can tolerate inputs chosen in response to earlier outputs. We address both questions.

Section 3, opening paragraph ("Compression under adaptive inputs"), page 2:

> We first construct a weighted subset in space $\widetilde{O}(e^R/\varepsilon)$. Each compression preserves a block's sums for every query in the ball. We then use a polynomial expansion to reduce the space for smaller $R$.

Section 3.2 ("Reducing a block"), first paragraph, page 2:

> A block contains $h$ key–value pairs with positive weights $w_i$, initially one. Use $Z, A$ for the weighted sums on this block. For each nonzero $v_i$ round its norm up to a power of two $b_i$, and take $b_i = 0$ otherwise. Write $H = \sum_i w_i b_i e^{q^\top k_i}$. Apply (3) separately to two choices of coefficient and vector $y$, $(a^0_i, y^0_i) = (w_i, 1)$, $(a^1_i, y^1_i) = (w_i b_i, (1, v_i/b_i)/\sqrt{2})$.

The adaptive guarantee (Section 3.3), page 3:

> Each conditional failure probability is at most $\delta$. A union bound over at most $6n$ walks applies even when the next query depends on the output.

Section 3.4 ("Smaller scores"), first sentences and the space bound, page 3:

> Following the polynomial decomposition in [2], store exact prefix moments $\sum_i k_i^\alpha$ and $\sum_i k_i^\alpha v_i$ for $|\alpha| \le t$, with $t = O(\log n)$. Contracting with $q^\alpha/\alpha!$ recovers the Taylor terms through degree $t$. There are $D_t = \binom{d+t}{t}$ monomials.

> Including exact storage, the space in bits is $\widetilde{O}\big(\min\{n, e^R/\varepsilon, D_t + e^R U_t/\varepsilon\}\big)$.

### 2.5 Assumptions of Section 1.1 and the closing disclosure (pages 1 and 5)

Section 1.1, page 1 (right column):

> In the asymptotic results $d$, $d_v$ and the bit lengths of dyadic input coordinates are polylogarithmic in $n$. We assume $n^{-O(1)} \le \varepsilon \le 0.01$, and $1/\operatorname{polylog} n \le R \le O(\log n)$.

Closing disclosure, page 5:

> The proofs have not been independently verified.
