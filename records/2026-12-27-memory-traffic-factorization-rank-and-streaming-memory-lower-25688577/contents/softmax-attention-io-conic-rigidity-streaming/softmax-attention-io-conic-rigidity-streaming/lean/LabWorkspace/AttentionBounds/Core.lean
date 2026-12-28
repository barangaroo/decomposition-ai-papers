import LabWorkspace.AttentionBounds.Part1_AnalyticJet
import LabWorkspace.AttentionBounds.Part2_ConicSeparation
import LabWorkspace.AttentionBounds.Part3_ApproxRigidity
import LabWorkspace.AttentionBounds.Part4_StreamingPrecision

/-!
# Core Entry Point: Self-Contained Mathlib Lemmas for Softmax Attention Lower Bounds

Top-level audited entry point importing and re-exporting all five Lean `v4.37.0` modules under
`LabWorkspace.AttentionBounds`:

- `LabWorkspace.AttentionBounds.Part1_AnalyticJet`
- `LabWorkspace.AttentionBounds.Part2_ConicSeparation`
- `LabWorkspace.AttentionBounds.Part3_ApproxRigidity`
- `LabWorkspace.AttentionBounds.Part4_StreamingPrecision`
- `LabWorkspace.AttentionBounds.Core` (this module)

Every theorem in these five modules is proved directly from Mathlib (`v4.37.0`) with zero
paper-claim hypothesis structures, zero `sorry`, zero `admit`, and no axioms outside
`{propext, Classical.choice, Quot.sound}`.

## Exact Lean-vs-Paper Scope Boundary

1. **Formalized in Lean 4 / Mathlib (`v4.37.0`, zero paper-claim hypothesis structures):**
   - **Part I (`Part1_AnalyticJet.lean`):**
     - **Lemma I.1:** Graded nilpotent `(1,1)`-jet ring `BilinearJet K I J` over any commutative
       ring `K` (every characteristic, including `char(K) = 2`), exact nilpotency `nilPart ^ 3 = 0`,
       exact unit characterization `isUnit_iff_const_isUnit`, subspace-bounded subalgebra
       `jetSubalgebra U V W`, inverse closure, and exact $m$-ary second-order Taylor closure
       `taylor2_eq_jetCompose` / `taylor2_mem_jetSubalgebra` / `generatedJetSubalgebra_taylor2_mem`.
     - **Lemma I.2:** Nilpotency `Γ ^ n = 0`, Neumann-series invertibility of `1 - Γ`, and exact
       causal back-substitution for strictly lower-triangular exit-timestamp systems over any ring.
     - **Theorem I.2 Core:** `Λ = 2M` epoch optimality identity and AM-GM bound `a_t b_t ≤ 4M^2`,
       single- and `P`-processor arithmetic I/O extraction
       `Q ≥ N(N - 1) min(N, d^2) / (2M) - 2M`, and integer-node Vandermonde nonvanishing.
     - **Theorem I.1 Core:** Rational $m$-cluster `2^(c c')` Vandermonde positivity, `Λ = 16M`
       cubic segment AM-GM `u^2 v ≤ 864 M^3` and `M^(-1/8)` I/O extraction, and exact finite
       crossover at `N = d, M = 1` (`d = 100` in `(39762.98, 39762.99) < 40000`, `d = 102` below
       `4 * 102^2`, and `4 d^2 < thmI1SquareBound d` for every real `d ≥ 103`).
   - **Part II (`Part2_ConicSeparation.lean`):**
     - **Lemma II.0:** Exact definitions `nonnegRankLE` and `psdRankLE`, inclusion
       `nonnegRankLE → psdRankLE`, and left, two-sided, and row-normalization / attention-sink
       positive-diagonal invariance.
     - **Theorem II.2B Core:** Rank-1 outer-product PSD factorization `M i j = ⟨u_i, v_j⟩^2`
       establishing entrywise nonnegativity and `psdRankLE M r`.
     - **Rank-floor lemmas (not used by the current paper):** spectral von Neumann / Cauchy-Schwarz
       rank inequality `⟨A, W⟩^2 ≤ L^2 * rank(A) * ‖A‖_F^2`, trace-squared rank floor
       `(tr A)^2 ≤ rank(A) * ‖A‖_F^2`, a rank floor under the guard `ε + τ < 1`, and a zero-rank
       example showing the guard is needed. They were written for an earlier statement that the
       paper has withdrawn; no proof in the paper uses them.
     - **Theorem II.4A(2) Core:** `M`-dependent Split-K parameter
       `K = ⌊2 M h N / R_*⌋ + 1` satisfying `2 ≤ K`, `2 M h N / K < R_*`,
       `⌈h N / K⌉ M < R_*`, `q_* > 1`, the exact `4 / 400 = 1 / 100` Hölder balance identity,
       and the strict Split-K contradiction bound `< 1 / 100`.
   - **Part III (`Part3_ApproxRigidity.lean`):**
     - **Theorem III.1A:** Exact hypercube softmax partition factorization, diagonal identity,
       Bernoulli lower bound, exact row-`ℓ₁` and row-`ℓ₂²` formulas, and permutation-embedding
       value `ℓ_∞` error bound.
     - **Theorem III.1B Core:** Falling-factorial binomial inequality, exact hypergeometric
       cancellation identity and upper bound, per-state bound `< 2⁻ᵏ`, `2^S`-state union bound
       `< 1 / 4`, and finite-probability-space epoch-counting expectation lower bound
       `E[T_row] ≥ (5 / 12) ⌊N / (S + 2)⌋ (⌊N / 4⌋ - 1)`.
     - **Theorem III.6 Core:** Integer and real Walsh-Hadamard orthogonality `H_n H_nᵀ = 2^n I`,
       unitary Frobenius norm preservation, exact scaled lattice transfer
       `(2⁻ᵇ ℤ, 2^q ℤ) ↦ (2⁻⁽ᵇ⁺ⁿ⁾ ℤ, 2^(q - n) ℤ)` preserving rank and total bit-width
       `(b + n) + (q - n) = b + q`, and sparse-term row-deletion transfer under
       `ε' √(N / (N - k)) < 1`.
   - **Part IV (`Part4_StreamingPrecision.lean`):**
     - **Theorem IV.1 Core:** Exact first and second partial derivatives of empirical `Z(q)` and
       `log Z(q)` at `q = 0` (`∂_j ∂_i log Z(0) = M̂_{ij} - k̄_i k̄_j = Cov(k_i, k_j)`),
       symmetrized pair recovery `α^2 M̂_{ij}`, softmax attention Jacobian at `q = 0`, exact
       simultaneous-arrival dummy-step `(0, 0)` covariance scaling, Loewner dominance
       `Σ̂'_T ⪰ Σ̂_T`, and the `32 √2 (T + 1) / T < 46` slack inequality for `T ≥ 64`.
     - **Theorem IV.2 Core:** `n = 1` scalar and vector attention triviality (`Attn = v_1`),
       exact two-token gap `|y⁻ - y⁺| = tanh(u / 2)`, concave lower bound `0.462 u ≤ tanh(u / 2)`
       on `[0, 1]`, and the Regime B separation `2 ε < tanh(u / 2)` for `0 < ε ≤ 1 / 10`.
     - **Theorem IV.3 Core:** Exact rational inequality `(1 + ε) / (1 - ε) < 1 + 4 ε + 8 ε^2`,
       exponential inequality `< exp(4 ε)` for `0 < ε ≤ 1 / 4`, and multiplicative interval
       disjointness on `4 ε`-separated packings.
     - **Theorem IV.4 Core:** Strict exponent-ratio separation `(a - b) / (1 - b) > 1` and
       deterministic-vs-randomized coreset exponent comparison for `a > 1`, `0 ≤ b < 1`, `τ > 0`.

2. **Proved on paper in `paper/manuscript.tex` (and checked computationally on finite instances), not
   formalized in Lean:**
   - **Part I:** Full adaptive piecewise-`C^2` red-blue pebbling extraction, locally-closed Baire
     interior limit, Zariski specialization / Lagrange interpolation border stability (Lemma I.3),
     upstream spectral tripod atlas link (`TripodExtract.sharp_tripod` / `openai/math`), Cauchy-Binet
     and Descartes all-`m` kernel invertibility for general `C^2` kernels, full 2-simplicial
     transcendence-degree lower bound, and Propositions I.3–I.4.
   - **Part II:** Upstream matching-matrix / SDP-extension barriers (Theorem II.1), hypercontractive
     Bonami-Beckner / noise-operator nonnegative-rank lower bound and Walsh-squared approximation
     error analysis (Theorem II.2A–C), phase-partitioning monotone accumulator extraction (Lemma II.3),
     monotone butterfly upper bound and multi-pass conic streaming (Theorem II.4B–D).
   - **Part III:** Varshamov rate-`1/2` binary linear-code construction and streaming-output pebble
     reduction (Theorem III.1), unrestricted-memory circuit / oblivious DAM reductions from Note
     `000139` (Theorem III.2), approximate Hadamard rigidity and multi-head barriers from Note
     `000146` (Lemma III.3, Theorem III.4), and upstream robust cut-rank / GPU format instantiation
     (Theorem III.6).
   - **Part IV:** Upstream Gaussian regression / subsphere streaming lower bounds (`openai/math`
     Prop. 5.3 / `s:main`), Wishart spectral concentration and finite-precision truncation analysis
     (Theorem IV.1), two-block INDEX communication lower bound (Theorem IV.2), spherical-cap volume
     packing (Theorem IV.3), and Chebyshev-Bessel Debye
     asymptotic root and extremal polynomial degree constants (Theorem IV.4).
-/

namespace LabWorkspace.AttentionBounds.Core

open scoped Matrix BigOperators
open _root_.AttentionBounds

/-! ### Part I — Multivariate $C^2$ Jet Closure, Causal Inversion, and Attention I/O Arithmetic -/

/-- **Part I — Lemma I.1 (Arbitrary Characteristic Jet Nilpotency, Unit Inversion, and Chain-Rule
Closure):** over any commutative ring `K` (including `char(K) = 2`), every element of
`jetSubalgebra U V W` has `nilPart ^ 3 = 0`, is a unit iff its constant component is a unit with
inverse remaining in `jetSubalgebra U V W`, and `jetSubalgebra U V W` is closed under arbitrary
`m`-ary second-order `jetCompose`. -/
theorem core_part1_lemma1_1_jet_closure {K : Type*} [CommRing K] {I J : Type*} {m : ℕ}
    (U : Submodule K (I → K)) (V : Submodule K (J → K)) (W : Submodule K (I → J → K))
    {a : BilinearJet K I J} (ha : a ∈ BilinearJet.jetSubalgebra U V W) (hu : IsUnit a.c)
    (f0 : K) (g : Fin m → K) (H : Fin m → Fin m → K)
    {z : Fin m → BilinearJet K I J} (hz : ∀ r, z r ∈ BilinearJet.jetSubalgebra U V W) :
    a.nilPart ^ 3 = 0 ∧
    IsUnit a ∧
    a.inv hu ∈ BilinearJet.jetSubalgebra U V W ∧
    BilinearJet.jetCompose f0 g H z ∈ BilinearJet.jetSubalgebra U V W :=
  ⟨BilinearJet.nilPart_cube a,
   (BilinearJet.isUnit_iff_const_isUnit a).mpr hu,
   BilinearJet.jetSubalgebra_inv_mem ha hu,
   BilinearJet.jetCompose_mem_jetSubalgebra f0 g H hz⟩

/-- **Part I — Lemma I.1 (Second-Order Taylor Composition Identity and Closure):**
Over any field `F` of characteristic `≠ 2` and symmetric Hessian `H`, `taylor2` agrees identically
with `jetCompose` and preserves `generatedJetSubalgebra S`. -/
theorem core_part1_lemma1_1_taylor2 {F : Type*} [Field F] {I J : Type*} {m : ℕ}
    (h2 : (2 : F) ≠ 0) {S : Set (BilinearJet F I J)}
    (f0 : F) (g : Fin m → F) (H : Fin m → Fin m → F) (hH : ∀ r s, H r s = H s r)
    {z : Fin m → BilinearJet F I J} (hz : ∀ r, z r ∈ BilinearJet.generatedJetSubalgebra S) :
    BilinearJet.taylor2 f0 g H z = BilinearJet.jetCompose f0 g H z ∧
    BilinearJet.taylor2 f0 g H z ∈ BilinearJet.generatedJetSubalgebra S :=
  ⟨BilinearJet.taylor2_eq_jetCompose h2 f0 g H hH z,
   BilinearJet.generatedJetSubalgebra_taylor2_mem f0 g H hz⟩

/-- **Part I — Lemma I.2 (Causal Acyclic Exit-Timestamp Nilpotency and Neumann Inversion):**
For any strictly lower-triangular `n × n` matrix `Γ` over any commutative ring `R`, `Γ ^ n = 0`,
`1 - Γ` is invertible with exact Neumann inverse `∑_{k < n} Γ^k`, and every matrix system
`Z = Γ * Z + Δ` uniquely determines `Z = (∑_{k < n} Γ^k) * Δ`. -/
theorem core_part1_lemma1_2_causal_inversion {R : Type*} [CommRing R] {n m : ℕ}
    {Γ : Matrix (Fin n) (Fin n) R} (hΓ : IsStrictlyLowerTriangular Γ) :
    Γ ^ n = 0 ∧
    IsUnit (1 - Γ) ∧
    (∀ Z Δ : Matrix (Fin n) (Fin m) R, Z = Γ * Z + Δ →
      Z = (∑ k ∈ Finset.range n, Γ ^ k) * Δ) :=
  ⟨strictlyLowerTriangular_pow_eq_zero hΓ,
   strictlyLowerTriangular_one_sub_isUnit hΓ,
   fun _ _ hZ ↦ strictlyLowerTriangular_solve_matrix hΓ hZ⟩

/-- **Part I — Theorem I.2 Core (2-Simplicial `Λ = 2M` AM-GM, I/O Bound, and Vandermonde):**
Combines the epoch AM-GM bound `(M + L)(M + S) ≤ 4M^2`, the combined I/O lower bound
`Q ≥ max(N d, N(N - 1) min(N, d^2) / (2M) - 2M)`, and exact integer-node Vandermonde
nonvanishing over any characteristic-zero domain `R`. -/
theorem core_part1_theorem1_2_simplicial_io {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    {N d T s : ℕ} {M Q L S : ℝ} {β : R}
    (hM : 0 < M) (hL : 0 ≤ L) (hS : 0 ≤ S) (hbudget : L + S ≤ 2 * M)
    {a b : Fin T → ℝ}
    (hepoch : ∀ t : Fin T, a t * b t ≤ 4 * M ^ 2)
    (hgen : ((N * (N - 1) * min N (d ^ 2) : ℕ) : ℝ) ≤ ∑ t : Fin T, a t * b t)
    (hT : (T : ℝ) ≤ Q / (2 * M) + 1)
    (hout : ((N * d : ℕ) : ℝ) ≤ Q)
    (hβ : β ≠ 0) :
    (M + L) * (M + S) ≤ 4 * M ^ 2 ∧
    max ((N * d : ℕ) : ℝ) (((N * (N - 1) * min N (d ^ 2) : ℕ) : ℝ) / (2 * M) - 2 * M) ≤ Q ∧
    (β • Matrix.vandermonde (fun i : Fin s ↦ ((i.val + 1 : ℕ) : R))).det ≠ 0 :=
  ⟨thm_I2_epoch_amgm hM.le hL hS hbudget,
   thm_I2_io_lower_bound_max hM hepoch hgen hT hout,
   thm_I2_integer_vandermonde_det_ne_zero hβ⟩

/-- **Part I — Theorem I.1 Core (Cluster Vandermonde, `Λ = 16M` Segment Extraction, and Exact
`d_min = 103` Finite Crossover):**
Combines rational `m`-cluster `2^(c c')` Vandermonde positivity, `Λ = 16M` segment AM-GM and
`M^(-1/8)` I/O extraction, and the exact crossover at `N = d, M = 1`. -/
theorem core_part1_theorem1_1_softmax_io_core {m d T : ℕ} (hd : 0 < d)
    {Z : Fin m → ℚ} (hZ : ∀ c : Fin m, 0 < Z c)
    {M L S Q Φ : ℝ} (hM : 0 < M) (hL : 0 ≤ L) (hS : 0 ≤ S) (hbudget : L + S ≤ 16 * M)
    (hΦ : Φ ≤ (T : ℝ) * ((864 : ℝ) ^ (3 / 8 : ℝ) * M ^ (9 / 8 : ℝ)))
    (hT : (T : ℝ) ≤ Q / (16 * M) + 1) :
    0 < (Matrix.of fun c c' : Fin m ↦ (d : ℚ) * (2 : ℚ) ^ (c.val * c'.val) / Z c).det ∧
    (M + L) ^ (3 / 4 : ℝ) * (M + S) ^ (3 / 8 : ℝ) ≤ (864 : ℝ) ^ (3 / 8 : ℝ) * M ^ (9 / 8 : ℝ) ∧
    (16 / (864 : ℝ) ^ (3 / 8 : ℝ)) * (Φ / M ^ (1 / 8 : ℝ)) - 16 * M ≤ Q ∧
    ((39762.98 : ℝ) < thmI1SquareBound 100 ∧ thmI1SquareBound 100 < (39762.99 : ℝ) ∧
      thmI1SquareBound 100 < 4 * (100 : ℝ) ^ 2) ∧
    thmI1SquareBound 102 < 4 * (102 : ℝ) ^ 2 ∧
    (∀ x : ℝ, 103 ≤ x → 4 * x ^ 2 < thmI1SquareBound x) :=
  ⟨thm_I1_cluster_vandermonde_det_pos hd hZ,
   thm_I1_segment_rpow_16M hM.le hL hS hbudget,
   thm_I1_io_from_tripod_sum hM hΦ hT,
   thm_I1_crossover_d100_lt,
   thm_I1_crossover_d102_lt,
   fun _ hx ↦ thm_I1_crossover_ge_103 hx⟩

/-! ### Part II — Conic-Rank Invariance, PSD Factorizations, Rank Floors, and Split-K Bounds -/

/-- **Part II — Lemma II.0 (Two-Sided Positive-Diagonal and Row-Normalization Invariance):**
Exact invariance of both `nonnegRankLE` and `psdRankLE` under two-sided strictly positive diagonal
scaling and positive row normalization (covering softmax denominators and attention sinks). -/
theorem core_part2_lemma2_0_conic_invariance {I J : Type*} (A : Matrix I J ℝ) (r : ℕ)
    {d₁ Z : I → ℝ} {d₂ : J → ℝ}
    (hd₁ : ∀ i, 0 < d₁ i) (hd₂ : ∀ j, 0 < d₂ j) (hZ : ∀ i, 0 < Z i) :
    (nonnegRankLE (Matrix.of fun i j ↦ d₁ i * A i j * d₂ j) r ↔ nonnegRankLE A r) ∧
    (psdRankLE (Matrix.of fun i j ↦ d₁ i * A i j * d₂ j) r ↔ psdRankLE A r) ∧
    (nonnegRankLE (Matrix.of fun i j ↦ A i j / Z i) r ↔ nonnegRankLE A r) ∧
    (psdRankLE (Matrix.of fun i j ↦ A i j / Z i) r ↔ psdRankLE A r) :=
  ⟨nonnegRankLE_two_sided_diag_mul_iff A r hd₁ hd₂,
   psdRankLE_two_sided_diag_mul_iff A r hd₁ hd₂,
   (conicRanks_rowNorm_iff A r hZ).1,
   (conicRanks_rowNorm_iff A r hZ).2⟩

/-- **Part II — Theorem II.2B Core (Rank-1 Squared Feature Map PSD Factorization):**
Every entrywise-squared inner-product matrix `M i j = ⟨u_i, v_j⟩^2` is entrywise nonnegative and
admits an exact `r × r` rank-1 PSD factorization. -/
theorem core_part2_theorem2_2B_squared_feature_map {I J : Type*} {r : ℕ}
    (u : I → Fin r → ℝ) (v : J → Fin r → ℝ) :
    let M : Matrix I J ℝ := Matrix.of fun i j ↦ (dotProduct (u i) (v j)) ^ 2
    (∀ i j, 0 ≤ M i j) ∧ psdRankLE M r :=
  thm_II2B_squared_feature_map u v

/-- **Part II — Rank-floor lemma (not used by the current paper):**
Combines the universal trace-squared rank floor `(tr B)^2 ≤ rank(B) * ‖B‖_F^2` and a von Neumann
rank floor under the positivity guard `ε + τ < 1` (written for a withdrawn earlier statement). -/
theorem core_part2_theorem2_2C2_rank_floor {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    (B : Matrix m m ℝ) (Ptilde W : Matrix m n ℝ) {ε τ N L : ℝ}
    (hguard : ε + τ < 1) (h1eps : 0 < 1 + ε) (hN : 0 < N) (hL : 0 < L)
    (hW : opNormBound Wᵀ L)
    (hinner : (1 - ε - τ) * N ≤ frobInner Ptilde W)
    (hfrob : frobNormSq Ptilde ≤ (1 + ε) ^ 2 * N) :
    (B.trace) ^ 2 ≤ (B.rank : ℝ) * frobNormSq B ∧
    ((1 - ε - τ) / (1 + ε)) ^ 2 * (N / L ^ 2) ≤ (Ptilde.rank : ℝ) :=
  ⟨trace_sq_le_rank_mul_frobNormSq B,
   thm_II2C2_rank_floor Ptilde W hguard h1eps hN hL hW hinner hfrob⟩

/-- **Part II — Guard necessity for the rank-floor lemma (zero-rank example; not used by the paper):**
Whenever `1 < ε + τ`, the zero matrix satisfies both inner-product and Frobenius hypotheses while
violating the squared rank floor. -/
theorem core_part2_theorem2_2C2_guard_necessary {m n : Type*} [Fintype m] [Fintype n]
    (W : Matrix m n ℝ) {ε τ N L : ℝ}
    (hfail : 1 < ε + τ) (h1eps : 0 < 1 + ε) (hN : 0 < N) (hL : 0 < L) :
    let P0 : Matrix m n ℝ := 0
    (1 - ε - τ) * N ≤ frobInner P0 W ∧
    frobNormSq P0 ≤ (1 + ε) ^ 2 * N ∧
    (P0.rank : ℝ) < ((1 - ε - τ) / (1 + ε)) ^ 2 * (N / L ^ 2) :=
  thm_II2C2_guard_necessary_sign_flip W hfail h1eps hN hL

/-- **Part II — Theorem II.4A(2) Core (`M`-Dependent Split-K Contradiction Arithmetic):**
Unites the exact `4 / 400 = 1 / 100` Hölder balance identity, `q_* > 1`, and the complete five-part
Split-K contradiction step for `K = ⌊2 M h N / R_*⌋ + 1`. -/
theorem core_part2_theorem2_4A2_splitK {h Rstar N M B : ℝ}
    (hh : (1 / 2 : ℝ) < h) (hR1 : 1 ≤ Rstar) (hRN : Rstar ≤ N) (hM : 1 ≤ M)
    (hMR_exp : M ≤ Rstar * Real.exp (-(B ^ 4) - 4))
    (hh_lt : h < splitK_h0 Rstar M B) (hB : B ≠ 0) :
    let K : ℕ := splitK M h N Rstar
    (4 * M * (splitK_h0 Rstar M B) ^ 2 / Rstar) *
      Real.exp (B ^ 2 * Real.sqrt (2 * Real.log (Rstar / M))) = 1 / 100 ∧
    1 < Real.sqrt (2 * Real.log (N / (K : ℝ))) / B ^ 2 ∧
    2 ≤ K ∧
    2 * M * h * N / (K : ℝ) < Rstar ∧
    (Nat.ceil (h * N / (K : ℝ)) : ℝ) * M < Rstar ∧
    N / (K : ℝ) < Rstar / M ∧
    h * ((K : ℝ) / N) * Real.exp (B ^ 2 * Real.sqrt (2 * Real.log (N / (K : ℝ)))) < 1 / 100 := by
  have hstep := thm_II4A2_splitK_contradiction_step hh hR1 hRN hM hMR_exp hh_lt
  have hq := (splitK_qstar_gt_one hh hR1 hRN hM hMR_exp hh_lt hB).2
  have hbal := splitK_holder_balance_exact (B := B) (by linarith : 0 < Rstar) (by linarith : 0 < M)
  exact ⟨hbal, hq, hstep.1, hstep.2.1, hstep.2.2.1, hstep.2.2.2.1, hstep.2.2.2.2⟩

/-! ### Part III — Hypercube Softmax Rigidity, Hypergeometric Cancellation, and Hadamard Shift -/

/-- **Part III — Theorem III.1A (Hypercube Softmax Partition, Diagonal, Row Norms, and Permutation
`ℓ_∞` Error):**
Exact closed-form identities and error bounds on the Boolean hypercube `Fin w → Bool`. -/
theorem core_part3_theorem3_1A_hypercube (w : ℕ) (α : ℝ)
    (π : Equiv.Perm (Fin w → Bool)) (v : (Fin w → Bool) → ℝ)
    (hv : ∀ y, 0 ≤ v y ∧ v y ≤ 1) (x : Fin w → Bool) :
    Part3.hypercubePartition w α x =
      Real.exp (α ^ 2 * (w : ℝ)) * (1 + Real.exp (-2 * α ^ 2)) ^ w ∧
    Part3.hypercubeSoftmax w α x x = ((1 + Real.exp (-2 * α ^ 2)) ^ w)⁻¹ ∧
    1 - (w : ℝ) * Real.exp (-2 * α ^ 2) ≤ Part3.hypercubeSoftmax w α x x ∧
    ∑ y : Fin w → Bool, |Part3.hypercubeSoftmax w α x y - (if y = x then 1 else 0)| =
      2 * (1 - ((1 + Real.exp (-2 * α ^ 2)) ^ w)⁻¹) ∧
    ∑ y : Fin w → Bool, (Part3.hypercubeSoftmax w α x y) ^ 2 =
      (1 + Real.exp (-4 * α ^ 2)) ^ w / (1 + Real.exp (-2 * α ^ 2)) ^ (2 * w) ∧
    |∑ y : Fin w → Bool, Part3.hypercubeSoftmax w α x (π y) * v y - v (π.symm x)| ≤
      1 - ((1 + Real.exp (-2 * α ^ 2)) ^ w)⁻¹ :=
  ⟨Part3.theorem3_1A_hypercube_partition_eq w α x,
   Part3.theorem3_1A_hypercube_softmax_diag w α x,
   Part3.theorem3_1A_hypercube_softmax_diag_lower w α x,
   Part3.theorem3_1A_hypercube_softmax_row_l1 w α x,
   Part3.theorem3_1A_hypercube_softmax_row_l2_sq w α x,
   Part3.theorem3_1A_perm_softmax_value_linf w α π v hv x⟩

/-- **Part III — Theorem III.1B Core (Hypergeometric Cancellation, `2^S`-State Union Bound `< 1/4`,
and Adaptive Streaming Epoch Expectation):**
Combines the exact hypergeometric cancellation bound, strict `< 1/4` union bound over all `2^S`
starting states, and the `(5/12) ⌊N / (S + 2)⌋ (⌊N / 4⌋ - 1)` expectation lower bound. -/
theorem core_part3_theorem3_1B_streaming_epochs {Ω : Type*} [Fintype Ω]
    (μ : Ω → ℝ) (hμ_nonneg : ∀ ω, 0 ≤ μ ω)
    {N S : ℕ} (hN : 16 ≤ N) (hS1 : 1 ≤ S) (hS2 : S + 2 ≤ N / 4)
    (succ : Ω → Prop) [DecidablePred succ]
    (T_epoch : Fin (N / (S + 2)) → Ω → ℕ) (T_row : Ω → ℕ)
    (hsucc : (2 / 3 : ℝ) ≤ ∑ ω ∈ Finset.univ.filter succ, μ ω)
    (hfast : ∀ t : Fin (N / (S + 2)),
      ∑ ω ∈ Finset.univ.filter (fun ω ↦ succ ω ∧ T_epoch t ω ≤ N / 4 - 1), μ ω ≤ 1 / 4)
    (hsum_le : ∀ ω : Ω, ∑ t : Fin (N / (S + 2)), T_epoch t ω ≤ T_row ω) :
    let k := S + 2
    let m := N / 4 - 1
    (2 : ℝ) ^ S *
      (((∑ r ∈ Finset.range (k + 1), Nat.choose k r * m.descFactorial r : ℕ) : ℝ) /
        (N.descFactorial k : ℝ)) < 1 / 4 ∧
    (5 / 12 : ℝ) * ((N / (S + 2) : ℕ) : ℝ) * ((N / 4 - 1 : ℕ) : ℝ) ≤
      ∑ ω : Ω, μ ω * (T_row ω : ℝ) :=
  ⟨Part3.theorem3_1B_union_bound_quarter hN hS1 hS2,
   Part3.theorem3_1B_epoch_counting_expectation μ hμ_nonneg N S succ T_epoch T_row hsucc hfast
     hsum_le⟩

/-- **Part III — Theorem III.6 Core (Unitary Walsh-Hadamard Lattice Shift):**
Exact transfer of `H_n = 2⁻ᵇ Z_int + 2^q G_int + E` under `2⁻ⁿ H_n` to `I = Z' + G' + E'`,
preserving rank, scaling `‖E'‖_F² = 2⁻ⁿ ‖E‖_F²`, and preserving `(b + n) + (q - n) = b + q`. -/
theorem core_part3_theorem3_6_walshHadamard_transfer {n b q : ℕ} (hnq : n ≤ q) {ε : ℝ}
    (Z_int G_int : Matrix (Fin n → Bool) (Fin n → Bool) ℤ)
    (E : Matrix (Fin n → Bool) (Fin n → Bool) ℝ)
    (hdecomp : Part3.walshHadamardReal n =
      ((2 : ℝ) ^ b)⁻¹ • Z_int.map (Int.cast : ℤ → ℝ) +
      ((2 : ℝ) ^ q) • G_int.map (Int.cast : ℤ → ℝ) + E)
    (hE : ∑ x : Fin n → Bool, ∑ y : Fin n → Bool, (E x y) ^ 2 ≤ ε ^ 2 * ((2 : ℝ) ^ n) ^ 2) :
    let Z : Matrix (Fin n → Bool) (Fin n → Bool) ℝ :=
      ((2 : ℝ) ^ b)⁻¹ • Z_int.map (Int.cast : ℤ → ℝ)
    let Z'_int : Matrix (Fin n → Bool) (Fin n → Bool) ℤ := Part3.walshHadamardInt n * Z_int
    let G'_int : Matrix (Fin n → Bool) (Fin n → Bool) ℤ := Part3.walshHadamardInt n * G_int
    let Z' : Matrix (Fin n → Bool) (Fin n → Bool) ℝ :=
      ((2 : ℝ) ^ (b + n))⁻¹ • Z'_int.map (Int.cast : ℤ → ℝ)
    let G' : Matrix (Fin n → Bool) (Fin n → Bool) ℝ :=
      ((2 : ℝ) ^ (q - n)) • G'_int.map (Int.cast : ℤ → ℝ)
    let E' : Matrix (Fin n → Bool) (Fin n → Bool) ℝ :=
      ((2 : ℝ) ^ n)⁻¹ • (Part3.walshHadamardReal n * E)
    (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℝ) = Z' + G' + E' ∧
    Z'.rank = Z.rank ∧
    ∑ x : Fin n → Bool, ∑ y : Fin n → Bool, (E' x y) ^ 2 =
      ((2 : ℝ) ^ n)⁻¹ * ∑ x : Fin n → Bool, ∑ y : Fin n → Bool, (E x y) ^ 2 ∧
    ∑ x : Fin n → Bool, ∑ y : Fin n → Bool, (E' x y) ^ 2 ≤ ε ^ 2 * (2 : ℝ) ^ n ∧
    (b + n) + (q - n) = b + q :=
  Part3.theorem3_6_walshHadamard_scaled_transfer hnq Z_int G_int E hdecomp hE

/-- **Part III — Theorem III.6A Core (Sparse-Term Row-Deletion Transfer and Denominator Condition):**
Combines positivity of the adjusted denominator under `ε' √(N / (N - k)) < 1` with principal
`(N - k) × (N - k)` identity submatrix extraction. -/
theorem core_part3_theorem3_6_sparse_addendum {N k : ℕ} (hk : k < N) {ε' : ℝ} (hε' : 0 ≤ ε')
    (hcond : ε' * Real.sqrt ((N : ℝ) / ((N - k : ℕ) : ℝ)) < 1)
    (Z G E S : Matrix (Fin N) (Fin N) ℝ)
    (hdecomp : (1 : Matrix (Fin N) (Fin N) ℝ) = Z + G + E + S)
    (hsupp : (Finset.univ.filter fun p : Fin N × Fin N ↦ S p.1 p.2 ≠ 0).card ≤ k)
    (hE : ∑ i : Fin N, ∑ j : Fin N, (E i j) ^ 2 ≤ ε' ^ 2 * (N : ℝ)) :
    (0 < 1 - (ε' * Real.sqrt ((N : ℝ) / ((N - k : ℕ) : ℝ))) ^ 2) ∧
    ∃ ρ : Fin (N - k) → Fin N,
      Function.Injective ρ ∧
      S.submatrix ρ ρ = 0 ∧
      (1 : Matrix (Fin (N - k)) (Fin (N - k)) ℝ) =
        Z.submatrix ρ ρ + G.submatrix ρ ρ + E.submatrix ρ ρ ∧
      (Z.submatrix ρ ρ).rank ≤ Z.rank ∧
      ∑ i : Fin (N - k), ∑ j : Fin (N - k), (E.submatrix ρ ρ i j) ^ 2 ≤
        (ε' * Real.sqrt ((N : ℝ) / ((N - k : ℕ) : ℝ))) ^ 2 * ((N - k : ℕ) : ℝ) :=
  ⟨(Part3.theorem3_6_sparse_addendum_denom_pos hk hε' hcond).1,
   Part3.theorem3_6_sparse_row_deletion_frob hk Z G E S hdecomp hsupp hE⟩

/-! ### Part IV — Cumulant Covariance Recovery, Streaming Separation, and Exponent Ratios -/

/-- **Part IV — Theorem IV.1 Core (Cumulant Covariance Hessian and Def. 2.2 Dummy-Step Identity):**
Combines `∂_j ∂_i log Z(0) = sampleCov k i j`, symmetrized recovery `α^2 M̂_{ij}`, exact
simultaneous-arrival dummy-step `(0, 0)` covariance scaling, Loewner dominance `Σ̂'_T ⪰ Σ̂_T`,
and the `32 √2 (T + 1) / T < 46` slack bound for `T ≥ 64`. -/
theorem core_part4_theorem4_1_cumulant_and_dummy_step {T d : ℕ} (hT : 64 ≤ T)
    (α : ℝ) (k : Fin T → Fin d → ℝ) (v : Fin T → ℝ) (z : Fin d → ℝ) (i j : Fin d) :
    let vbar : ℝ := (T : ℝ)⁻¹ * ∑ s : Fin T, v s
    let covT : ℝ := (T : ℝ)⁻¹ * ∑ t : Fin T, (k t j - Part4.sampleMean k j) * (v t - vbar)
    Part4.partialDeriv (Part4.partialDeriv (Part4.logPartitionFn k) i) j 0 =
      Part4.sampleCov k i j ∧
    Part4.partialDeriv (Part4.partialDeriv (Part4.logPartitionFn (Part4.symmetrizeKeys α k)) i) j 0 =
      α ^ 2 * Part4.sampleSecondMoment k i j ∧
    Part4.partialDeriv
        (Part4.softmaxAttn (Part4.appendZeroTokenKey k) (Part4.appendZeroTokenVal v)) j 0 =
      ((T : ℝ) / ((T : ℝ) + 1)) * (covT + ((T : ℝ) + 1)⁻¹ * (Part4.sampleMean k j * vbar)) ∧
    ∑ r : Fin d, ∑ s : Fin d, z r * Part4.sampleCov k r s * z s ≤
      ∑ r : Fin d, ∑ s : Fin d,
        z r * (Part4.sampleCov k r s +
          ((T : ℝ) + 1)⁻¹ * (Part4.sampleMean k r * Part4.sampleMean k s)) * z s ∧
    32 * Real.sqrt 2 * (((T : ℝ) + 1) / (T : ℝ)) < 46 := by
  have hT_pos : 0 < T := by omega
  exact ⟨Part4.theorem4_1_logPartitionFn_hessian_eq_cov hT_pos k i j,
   Part4.theorem4_1_logPartitionFn_hessian_symmetrized hT_pos α k i j,
   Part4.theorem4_1_dummy_step_cov_scaling hT_pos k v j,
   Part4.theorem4_1_dummy_step_loewner_ge k z,
   Part4.theorem4_1_dummy_step_slack_64 hT⟩

/-- **Part IV — Theorem IV.2 Core (`n = 1` Attention Triviality and Regime B Separation):**
Combines 1-token vector attention triviality, the exact 2-token gap `tanh(u / 2)`, and strict
separation `2 ε < tanh(u / 2)` for `0 < ε ≤ 1 / 10` and `u ∈ [min(1, 20 ε), 1]`. -/
theorem core_part4_theorem4_2_streaming_regimeB {d dv : ℕ}
    (k1 : Fin 1 → Fin d → ℝ) (v1 : Fin 1 → Fin dv → ℝ) (q1 : Fin d → ℝ)
    (kB qB : Fin d → ℝ) {ε u s : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 10) (hu_lo : min 1 (20 * ε) ≤ u) (hu_hi : u ≤ 1)
    (hs : s = 1 ∨ s = -1) (hdot : Part4.dotVec kB qB = u * s) :
    (fun r : Fin dv ↦ Part4.softmaxAttn k1 (fun t ↦ v1 t r) q1) = v1 0 ∧
    |Part4.softmaxAttn (Fin.snoc (fun _ : Fin 1 ↦ kB) 0)
        (Fin.snoc (fun _ : Fin 1 ↦ (0 : ℝ)) 1) (-qB) -
      Part4.softmaxAttn (Fin.snoc (fun _ : Fin 1 ↦ kB) 0)
        (Fin.snoc (fun _ : Fin 1 ↦ (0 : ℝ)) 1) qB| = Real.tanh (u / 2) ∧
    2 * ε < Real.tanh (u / 2) := by
  have hmin_ge : 10 * ε ≤ min 1 (20 * ε) := by
    rw [le_min_iff]
    exact ⟨by linarith, by linarith⟩
  have hu0 : 0 ≤ u := by linarith
  exact ⟨Part4.theorem4_2_n1_attention_vec_trivial k1 v1 q1,
   Part4.theorem4_2_regimeB_two_token_gap kB qB hu0 hs hdot,
   Part4.theorem4_2_regimeB_separation hε0 hε1 hu_lo hu_hi⟩

/-- **Part IV — Theorem IV.3 Core (Spherical-Cap Rational/Exponential Inequalities and Interval
Disjointness):**
For `0 < ε ≤ 1 / 4` and `b + 4 ε < a`, `(1 + ε) / (1 - ε) < 1 + 4 ε + 8 ε^2 ≤ exp(4 ε)` and
`(1 + ε) exp(b) < (1 - ε) exp(a)`. -/
theorem core_part4_theorem4_3_spherical_cap {ε a b : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) (hsep : b + 4 * ε < a) :
    (1 + ε) / (1 - ε) < 1 + 4 * ε + 8 * ε ^ 2 ∧
    (1 + ε) / (1 - ε) < Real.exp (4 * ε) ∧
    (1 + ε) * Real.exp b < (1 - ε) * Real.exp a :=
  ⟨Part4.theorem4_3_spherical_cap_rational_ineq hε0 hε1,
   Part4.theorem4_3_spherical_cap_exp_ineq hε0 hε1,
   Part4.theorem4_3_spherical_cap_intervals_disjoint hε0 hε1 hsep⟩

/-- **Part IV — Theorem IV.4 Core (Deterministic Coreset vs. Agrawal Exponent Ratio):**
For `a > 1`, `0 ≤ b < 1`, and `τ > 0`, `(a - b) / (1 - b) > 1`,
`τ (a - 1) / (a - b) < τ (a - 1) / (1 - b)`, and their exact ratio equals `(a - b) / (1 - b)`. -/
theorem core_part4_theorem4_4_exponent_ratio {a b τ : ℝ}
    (ha : 1 < a) (hb0 : 0 ≤ b) (hb1 : b < 1) (hτ : 0 < τ) :
    1 < (a - b) / (1 - b) ∧
    τ * ((a - 1) / (a - b)) < τ * ((a - 1) / (1 - b)) ∧
    (τ * ((a - 1) / (1 - b))) / (τ * ((a - 1) / (a - b))) = (a - b) / (1 - b) :=
  ⟨Part4.theorem4_4_exponent_ratio_gt_one ha hb0 hb1,
   Part4.theorem4_4_deterministic_gt_agrawal ha hb0 hb1 hτ,
   Part4.theorem4_4_exponent_ratio_eq ha hb0 hb1 hτ⟩

/-! ### Unified Top-Level Core Bundle Across All Four Parts -/

/-- **Unified Top-Level Core Bundle (`Parts I–IV`):**
A single zero-parameter conjunction bundling headline universal inequalities and identities from
each of the four formalized modules (`Part1_AnalyticJet`, `Part2_ConicSeparation`,
`Part3_ApproxRigidity`, `Part4_StreamingPrecision`), proved directly from Mathlib `v4.37.0` with
zero paper-claim hypothesis structures. -/
theorem attention_bounds_core_bundle :
    -- Part I: exact finite crossover `d = 100, 102` below `4d^2` and every `d ≥ 103` above `4d^2`,
    -- plus `Λ = 2M` and `Λ = 16M` epoch AM-GM inequalities.
    ((39762.98 : ℝ) < thmI1SquareBound 100 ∧
      thmI1SquareBound 100 < (39762.99 : ℝ) ∧
      thmI1SquareBound 102 < 4 * (102 : ℝ) ^ 2 ∧
      (∀ d : ℝ, 103 ≤ d → 4 * d ^ 2 < thmI1SquareBound d) ∧
      (∀ M L S : ℝ, 0 ≤ M → 0 ≤ L → 0 ≤ S → L + S ≤ 2 * M → (M + L) * (M + S) ≤ 4 * M ^ 2) ∧
      (∀ M L S : ℝ, 0 ≤ M → 0 ≤ L → 0 ≤ S → L + S ≤ 16 * M →
        (M + L) ^ (3 / 4 : ℝ) * (M + S) ^ (3 / 8 : ℝ) ≤ (864 : ℝ) ^ (3 / 8 : ℝ) * M ^ (9 / 8 : ℝ))) ∧
    -- Part II: exact `4/400 = 1/100` Split-K Hölder balance identity and `K ≥ 2` / `2MhN/K < R_*`.
    ((∀ Rstar M B : ℝ, 0 < Rstar → 0 < M →
        (4 * M * (splitK_h0 Rstar M B) ^ 2 / Rstar) *
          Real.exp (B ^ 2 * Real.sqrt (2 * Real.log (Rstar / M))) = 1 / 100) ∧
      (∀ h Rstar N M : ℝ, (1 / 2 : ℝ) < h → 1 ≤ Rstar → Rstar ≤ N → 1 ≤ M →
        2 ≤ splitK M h N Rstar ∧ 2 * M * h * N / (splitK M h N Rstar : ℝ) < Rstar)) ∧
    -- Part III: hypercube softmax diagonal/row-`ℓ₁` identities, `2^S` union bound `< 1/4`,
    -- and exact integer Walsh-Hadamard orthogonality.
    ((∀ (w : ℕ) (α : ℝ) (x : Fin w → Bool),
        Part3.hypercubeSoftmax w α x x = ((1 + Real.exp (-2 * α ^ 2)) ^ w)⁻¹ ∧
        ∑ y : Fin w → Bool, |Part3.hypercubeSoftmax w α x y - (if y = x then 1 else 0)| =
          2 * (1 - ((1 + Real.exp (-2 * α ^ 2)) ^ w)⁻¹)) ∧
      (∀ N S : ℕ, 16 ≤ N → 1 ≤ S → S + 2 ≤ N / 4 →
        (2 : ℝ) ^ S *
          (((∑ r ∈ Finset.range (S + 3),
              Nat.choose (S + 2) r * (N / 4 - 1).descFactorial r : ℕ) : ℝ) /
            (N.descFactorial (S + 2) : ℝ)) < 1 / 4) ∧
      (∀ n : ℕ, Part3.walshHadamardInt n * (Part3.walshHadamardInt n)ᵀ =
        ((2 : ℤ) ^ n) • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℤ))) ∧
    -- Part IV: dummy-step slack `< 46` for `T ≥ 64`, Regime B separation `2ε < tanh(u/2)`,
    -- spherical-cap `(1+ε)/(1-ε) < exp(4ε)`, and exponent ratio `(a-b)/(1-b) > 1`.
    ((∀ T : ℕ, 64 ≤ T → 32 * Real.sqrt 2 * (((T : ℝ) + 1) / (T : ℝ)) < 46) ∧
      (∀ ε u : ℝ, 0 < ε → ε ≤ 1 / 10 → min 1 (20 * ε) ≤ u → u ≤ 1 →
        2 * ε < Real.tanh (u / 2)) ∧
      (∀ ε : ℝ, 0 < ε → ε ≤ 1 / 4 → (1 + ε) / (1 - ε) < Real.exp (4 * ε)) ∧
      (∀ a b : ℝ, 1 < a → 0 ≤ b → b < 1 → 1 < (a - b) / (1 - b))) :=
  ⟨⟨thm_I1_crossover_d100_lt.1,
    thm_I1_crossover_d100_lt.2.1,
    thm_I1_crossover_d102_lt,
    fun _ hd ↦ thm_I1_crossover_ge_103 hd,
    fun _ _ _ hM hL hS hb ↦ thm_I2_epoch_amgm hM hL hS hb,
    fun _ _ _ hM hL hS hb ↦ thm_I1_segment_rpow_16M hM hL hS hb⟩,
   ⟨fun _ _ _ hR hM ↦ splitK_holder_balance_exact hR hM,
    fun _ _ _ _ hh hR1 hRN hM ↦ ⟨splitK_ge_two hh hR1 hRN hM, splitK_div_lt_Rstar hh hR1 hRN hM⟩⟩,
   ⟨fun w α x ↦ ⟨Part3.theorem3_1A_hypercube_softmax_diag w α x,
      Part3.theorem3_1A_hypercube_softmax_row_l1 w α x⟩,
    fun _ _ hN hS1 hS2 ↦ Part3.theorem3_1B_union_bound_quarter hN hS1 hS2,
    fun n ↦ Part3.theorem3_6_walshHadamard_orthogonality_int n⟩,
   ⟨fun _ hT ↦ Part4.theorem4_1_dummy_step_slack_64 hT,
    fun _ _ hε0 hε1 hu0 hu1 ↦ Part4.theorem4_2_regimeB_separation hε0 hε1 hu0 hu1,
    fun _ hε0 hε1 ↦ Part4.theorem4_3_spherical_cap_exp_ineq hε0 hε1,
    fun _ _ ha hb0 hb1 ↦ Part4.theorem4_4_exponent_ratio_gt_one ha hb0 hb1⟩⟩

end LabWorkspace.AttentionBounds.Core
