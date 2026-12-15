import GenomicSep.CauchyInvertible

/-!
# Exact Rational Frobenius, Low-Rank, Sparse & All-Cut TT Lower Bounds (All `N`, Zero Mathlib)

Proves without square roots, eigenvalues, or Mathlib:
1. `bessel_inequality_rat`: Exact rational Bessel inequality for `k` pairwise orthogonal nonzero
   vectors `v₁, ..., v_k ∈ ℚᴺ`.
2. `orthogonal_kernel_frob_lower_bound`: For ANY scaled orthogonal matrix `M` (`Mᵀ M = N I_N`)
   and ANY approximant `M_hat` whose kernel contains `k` pairwise orthogonal nonzero vectors
   (e.g., `k = N - r` for any rank-`≤ r` matrix or rank-`≤ r` TT unfolding),
   `k * N ≤ ‖M - M_hat‖_F²` (equivalently `‖W - W_hat‖_F² ≥ N - r` for `W = M / √N`).
3. `sparse_entrywise_frob_lower_bound`: For ANY `M` with `M_{i,j}² = 1` and ANY `M_hat` with
   `nnz(M_hat)` nonzero entries, `(N² - nnz(M_hat)) ≤ ‖M - M_hat‖_F²`
   (equivalently `‖W - W_hat‖_F² ≥ N - s/N` for `s`-sparse `W_hat`).
-/

namespace GenomicSep

/-- Exact rational inner product `⟨u, v⟩` on `ℚᴺ`. -/
def dotRat (N : Nat) (u v : Fin N → Rat) : Rat :=
  sumFinRat N (fun i ↦ u i * v i)

/-- Squared Frobenius distance `∑_{i, j} (A_{i,j} - B_{i,j})²` in `ℚ`. -/
def frobSqRat (N : Nat) (A B : Fin N → Fin N → Rat) : Rat :=
  sumFinRat N (fun i ↦ sumFinRat N (fun j ↦ (A i j - B i j) * (A i j - B i j)))

/-- Matrix-vector product `(A v)_i = ∑_j A_{i,j} v_j` in `ℚ`. -/
def matVecRat (N : Nat) (A : Fin N → Fin N → Rat) (v : Fin N → Rat) : Fin N → Rat :=
  fun i ↦ sumFinRat N (fun j ↦ A i j * v j)

theorem dotRat_comm (N : Nat) (u v : Fin N → Rat) : dotRat N u v = dotRat N v u := by
  unfold dotRat
  apply sumFinRat_congr
  intro i; grind only

theorem dotRat_nonneg (N : Nat) (u : Fin N → Rat) : (0 : Rat) ≤ dotRat N u u :=
  sumFinRat_nonneg N _ (fun i ↦ rat_sq_nonneg (u i))

theorem dotRat_sub_left (N : Nat) (u v w : Fin N → Rat) :
    dotRat N (fun i ↦ u i - v i) w = dotRat N u w - dotRat N v w := by
  unfold dotRat
  rw [← sumFinRat_sub]
  apply sumFinRat_congr
  intro i; grind only

theorem dotRat_sub_right (N : Nat) (u v w : Fin N → Rat) :
    dotRat N u (fun i ↦ v i - w i) = dotRat N u v - dotRat N u w := by
  rw [dotRat_comm, dotRat_sub_left, dotRat_comm N v u, dotRat_comm N w u]

theorem dotRat_sum_left (N : Nat) : ∀ (k : Nat) (g : Fin k → Fin N → Rat) (w : Fin N → Rat),
    dotRat N (fun i ↦ sumFinRat k (fun t ↦ g t i)) w =
      sumFinRat k (fun t ↦ dotRat N (g t) w)
  | 0, _, w => by
    unfold dotRat
    simp only [sumFinRat]
    exact Eq.trans (sumFinRat_congr N _ _ (fun i ↦ by grind only)) (sumFinRat_zero N)
  | k + 1, g, w => by
    have hstep : dotRat N (fun i ↦ g 0 i + sumFinRat k (fun t ↦ g t.succ i)) w =
        dotRat N (g 0) w + dotRat N (fun i ↦ sumFinRat k (fun t ↦ g t.succ i)) w := by
      unfold dotRat
      rw [← sumFinRat_add]
      apply sumFinRat_congr
      intro i; grind only
    simp only [sumFinRat]
    rw [hstep, dotRat_sum_left N k (fun t ↦ g t.succ) w]

theorem dotRat_scale_left (N : Nat) (c : Rat) (u v : Fin N → Rat) :
    dotRat N (fun i ↦ c * u i) v = c * dotRat N u v := by
  unfold dotRat
  rw [← sumFinRat_mul_left]
  apply sumFinRat_congr
  intro i; grind only

theorem dotRat_scale_right (N : Nat) (c : Rat) (u v : Fin N → Rat) :
    dotRat N u (fun i ↦ c * v i) = c * dotRat N u v := by
  rw [dotRat_comm, dotRat_scale_left, dotRat_comm]

theorem sumFinRat_single_rat : ∀ (k : Nat) (r : Fin k) (f : Fin k → Rat),
    (∀ t, t ≠ r → f t = 0) → sumFinRat k f = f r
  | 0, r, _, _ => Fin.elim0 r
  | k + 1, r, f, h => by
    refine Fin.cases ?_ ?_ r h
    · intro h0
      simp only [sumFinRat]
      have htail : sumFinRat k (fun i ↦ f i.succ) = 0 := by
        rw [← sumFinRat_zero k]
        apply sumFinRat_congr
        intro i; exact h0 i.succ (Fin.succ_ne_zero i)
      rw [htail]; grind only
    · intro r' hr'
      simp only [sumFinRat]
      have h0 : f 0 = 0 := hr' 0 (Fin.succ_ne_zero r').symm
      rw [h0]
      have hrec := sumFinRat_single_rat k r' (fun i ↦ f i.succ)
        (fun t ht ↦ hr' t.succ (fun heq ↦ ht (Fin.succ_inj.mp heq)))
      rw [hrec]; grind only

/-- **Exact Rational Bessel Inequality (All `N, k`)**:
    If `v_0, ..., v_{k-1} ∈ ℚᴺ` are pairwise orthogonal nonzero vectors, then for every `u ∈ ℚᴺ`,
    `∑_t ⟨u, v_t⟩² / ⟨v_t, v_t⟩ ≤ ⟨u, u⟩`. -/
theorem bessel_inequality_rat (N k : Nat) (u : Fin N → Rat)
    (v : Fin k → Fin N → Rat)
    (horth : ∀ a b : Fin k, a ≠ b → dotRat N (v a) (v b) = 0)
    (hpos : ∀ a : Fin k, (0 : Rat) < dotRat N (v a) (v a)) :
    sumFinRat k (fun t ↦ (dotRat N u (v t) * dotRat N u (v t)) / dotRat N (v t) (v t)) ≤
      dotRat N u u := by
  let coeff : Fin k → Rat := fun t ↦ dotRat N u (v t) / dotRat N (v t) (v t)
  let proj : Fin N → Rat := fun i ↦ sumFinRat k (fun t ↦ coeff t * v t i)
  let res : Fin N → Rat := fun i ↦ u i - proj i
  have hres_nonneg : (0 : Rat) ≤ dotRat N res res := dotRat_nonneg N res
  -- Compute ⟨u, proj⟩ = ∑_t coeff_t * ⟨u, v_t⟩
  have hup : dotRat N u proj = sumFinRat k (fun t ↦ coeff t * dotRat N u (v t)) := by
    rw [dotRat_comm, dotRat_sum_left]
    apply sumFinRat_congr
    intro t
    rw [dotRat_scale_left, dotRat_comm]
  -- Compute ⟨proj, proj⟩ = ∑_t coeff_t² * ⟨v_t, v_t⟩ = ∑_t coeff_t * ⟨u, v_t⟩
  have hpp : dotRat N proj proj = sumFinRat k (fun t ↦ coeff t * dotRat N u (v t)) := by
    rw [dotRat_sum_left]
    apply sumFinRat_congr
    intro t
    rw [dotRat_scale_left, dotRat_comm, dotRat_sum_left]
    have hinner : sumFinRat k (fun s ↦ dotRat N (fun i ↦ coeff s * v s i) (v t)) =
        coeff t * dotRat N (v t) (v t) := by
      rw [sumFinRat_single_rat k t]
      · rw [dotRat_scale_left]
      · intro s hs
        rw [dotRat_scale_left, horth s t hs]; grind only
    rw [hinner]
    have hne : dotRat N (v t) (v t) ≠ 0 := by
      have hp := hpos t; grind only
    have hcancel : coeff t * dotRat N (v t) (v t) = dotRat N u (v t) := by
      simp only [coeff]
      exact Rat.div_mul_cancel hne
    rw [hcancel]
  -- Expand ⟨res, res⟩ = ⟨u, u⟩ - 2⟨u, proj⟩ + ⟨proj, proj⟩ = ⟨u, u⟩ - ∑_t coeff_t * ⟨u, v_t⟩
  have hexpand : dotRat N res res =
      dotRat N u u - sumFinRat k (fun t ↦ coeff t * dotRat N u (v t)) := by
    have h1 : dotRat N res res = dotRat N u u - dotRat N u proj - dotRat N proj u + dotRat N proj proj := by
      dsimp only [res]
      rw [dotRat_sub_left, dotRat_sub_right, dotRat_sub_right]
      grind only
    rw [h1, dotRat_comm N proj u, hup, hpp]
    grind only
  have hterm : sumFinRat k (fun t ↦ coeff t * dotRat N u (v t)) =
      sumFinRat k (fun t ↦ (dotRat N u (v t) * dotRat N u (v t)) / dotRat N (v t) (v t)) := by
    apply sumFinRat_congr
    intro t
    simp only [coeff]
    grind only
  rw [hexpand, hterm] at hres_nonneg
  grind only

/-- Scaled orthogonality `Mᵀ M = c I_N` implies exact norm scaling `‖M v‖₂² = c ‖v‖₂²`. -/
theorem scaled_orthogonal_norm (N : Nat) (c : Rat)
    (M : Fin N → Fin N → Rat)
    (horth : ∀ j₁ j₂ : Fin N, sumFinRat N (fun i ↦ M i j₁ * M i j₂) = if j₁ = j₂ then c else 0)
    (v : Fin N → Rat) :
    dotRat N (matVecRat N M v) (matVecRat N M v) = c * dotRat N v v := by
  unfold dotRat matVecRat
  -- ∑_i (∑_j M_{i,j} v_j) * (∑_l M_{i,l} v_l)
  have h1 : sumFinRat N (fun i ↦ sumFinRat N (fun j ↦ M i j * v j) * sumFinRat N (fun l ↦ M i l * v l)) =
      sumFinRat N (fun i ↦ sumFinRat N (fun j ↦ sumFinRat N (fun l ↦ (M i j * M i l) * (v j * v l)))) := by
    apply sumFinRat_congr
    intro i
    rw [← sumFinRat_mul_right]
    apply sumFinRat_congr
    intro j
    rw [← sumFinRat_mul_left]
    apply sumFinRat_congr
    intro l
    grind only
  rw [h1, sumFinRat_swap]
  have h2 : sumFinRat N (fun j ↦ sumFinRat N (fun i ↦ sumFinRat N (fun l ↦ (M i j * M i l) * (v j * v l)))) =
      sumFinRat N (fun j ↦ sumFinRat N (fun l ↦ sumFinRat N (fun i ↦ (M i j * M i l) * (v j * v l)))) := by
    apply sumFinRat_congr
    intro j
    exact sumFinRat_swap N N _
  rw [h2, ← sumFinRat_mul_left]
  apply sumFinRat_congr
  intro j
  have hinner : sumFinRat N (fun l ↦ sumFinRat N (fun i ↦ (M i j * M i l) * (v j * v l))) =
      c * (v j * v j) := by
    have hfactor : ∀ l : Fin N,
        sumFinRat N (fun i ↦ (M i j * M i l) * (v j * v l)) =
          (if j = l then c else 0) * (v j * v l) := by
      intro l
      rw [sumFinRat_mul_right, horth j l]
    rw [sumFinRat_congr N _ _ hfactor]
    rw [sumFinRat_single_rat N j]
    · simp
    · intro l hl
      have hne : j ≠ l := hl.symm
      simp [hne]
  exact hinner

/-- **Theorem 5 (Exact All-`N` Low-Rank & All-Cut TT Frobenius Lower Bound)**:
    Let `M : Fin N → Fin N → ℚ` satisfy scaled orthogonality `Mᵀ M = c I_N` (with `c = N`
    for `quadPhaseMat` / Cauchy-Trace unfoldings!). For ANY approximant `M_hat` whose
    kernel contains `k` pairwise orthogonal nonzero vectors `v_0, ..., v_{k-1}`
    (e.g., `k = N - r` for any rank-`≤ r` matrix or rank-`≤ r` TT unfolding),
    `k * c ≤ frobSqRat N M M_hat`!
    Dividing by `c = N` yields `‖W - W_hat‖_F² ≥ k = N - r` for `W = M / √N`! -/
theorem orthogonal_kernel_frob_lower_bound (N k : Nat) (c : Rat)
    (M M_hat : Fin N → Fin N → Rat)
    (horthM : ∀ j₁ j₂ : Fin N, sumFinRat N (fun i ↦ M i j₁ * M i j₂) = if j₁ = j₂ then c else 0)
    (v : Fin k → Fin N → Rat)
    (horthV : ∀ a b : Fin k, a ≠ b → dotRat N (v a) (v b) = 0)
    (hposV : ∀ a : Fin k, (0 : Rat) < dotRat N (v a) (v a))
    (hker : ∀ t : Fin k, ∀ i : Fin N, matVecRat N M_hat (v t) i = 0) :
    (k : Rat) * c ≤ frobSqRat N M M_hat := by
  let E : Fin N → Fin N → Rat := fun i j ↦ M i j - M_hat i j
  -- Apply Bessel's inequality to every row E_{i, :}
  have hrow : ∀ i : Fin N,
      sumFinRat k (fun t ↦ (dotRat N (E i) (v t) * dotRat N (E i) (v t)) / dotRat N (v t) (v t)) ≤
        dotRat N (E i) (E i) :=
    fun i ↦ bessel_inequality_rat N k (E i) v horthV hposV
  have hsum_rows :
      sumFinRat N (fun i ↦
        sumFinRat k (fun t ↦ (dotRat N (E i) (v t) * dotRat N (E i) (v t)) / dotRat N (v t) (v t))) ≤
      frobSqRat N M M_hat := by
    unfold frobSqRat
    exact sumFinRat_le N _ _ hrow
  -- Swap sums over i and t
  rw [sumFinRat_swap] at hsum_rows
  -- For each t, ∑_i (E_{i,:} · v_t)² / ‖v_t‖² = ‖M v_t‖² / ‖v_t‖² = c * ‖v_t‖² / ‖v_t‖² = c!
  have hconst : sumFinRat k (fun t ↦
      sumFinRat N (fun i ↦ (dotRat N (E i) (v t) * dotRat N (E i) (v t)) / dotRat N (v t) (v t))) =
      (k : Rat) * c := by
    have hterm : ∀ t : Fin k,
        sumFinRat N (fun i ↦ (dotRat N (E i) (v t) * dotRat N (E i) (v t)) / dotRat N (v t) (v t)) = c := by
      intro t
      have hEv : ∀ i : Fin N, dotRat N (E i) (v t) = matVecRat N M (v t) i := by
        intro i
        dsimp only [E, dotRat, matVecRat]
        have hsub : sumFinRat N (fun j ↦ (M i j - M_hat i j) * v t j) =
            sumFinRat N (fun j ↦ M i j * v t j) - sumFinRat N (fun j ↦ M_hat i j * v t j) := by
          rw [← sumFinRat_sub]
          apply sumFinRat_congr
          intro j; grind only
        rw [hsub]
        have hk := hker t i
        dsimp only [matVecRat] at hk
        rw [hk]; grind only
      have hdiv : sumFinRat N (fun i ↦ (dotRat N (E i) (v t) * dotRat N (E i) (v t)) / dotRat N (v t) (v t)) =
          dotRat N (matVecRat N M (v t)) (matVecRat N M (v t)) / dotRat N (v t) (v t) := by
        have hrew : ∀ i : Fin N,
            (dotRat N (E i) (v t) * dotRat N (E i) (v t)) / dotRat N (v t) (v t) =
              (matVecRat N M (v t) i * matVecRat N M (v t) i) * (dotRat N (v t) (v t))⁻¹ := by
          intro i; rw [hEv i]; grind only
        rw [sumFinRat_congr N _ _ hrew, sumFinRat_mul_right]
        unfold dotRat
        grind only
      rw [hdiv, scaled_orthogonal_norm N c M horthM (v t)]
      have hne : dotRat N (v t) (v t) ≠ 0 := by
        have hp := hposV t; grind only
      grind only
    rw [sumFinRat_congr k _ _ hterm]
    -- ∑_{t : Fin k} c = k * c
    clear hsum_rows hrow hterm horthV hposV hker horthM E M M_hat v
    induction k with
    | zero => simp [sumFinRat]
    | succ k' ih =>
      simp only [sumFinRat, ih]
      have hcast : ((k' + 1 : Nat) : Rat) = (k' : Rat) + 1 := by grind only
      rw [hcast]; grind only
  rw [hconst] at hsum_rows
  exact hsum_rows

/-- Count of nonzero entries of a rational matrix `M_hat : Fin N → Fin N → ℚ`. -/
def countNnzRat (N : Nat) (M_hat : Fin N → Fin N → Rat) : Nat :=
  goN N (fun i ↦ goN N (fun j ↦ if M_hat i j == 0 then 0 else 1))
where
  goN : (n : Nat) → (Fin n → Nat) → Nat
    | 0, _ => 0
    | n + 1, f => f 0 + goN n (fun i ↦ f i.succ)

private theorem goN_le_sumFinRat : ∀ (n : Nat) (f : Fin n → Rat) (g : Fin n → Nat),
    (∀ i, ((n_i : Nat) → n_i = g i → (1 : Rat) - (n_i : Rat) ≤ f i)) →
    (n : Rat) - (countNnzRat.goN n g : Rat) ≤ sumFinRat n f
  | 0, _, _, _ => by simp only [countNnzRat.goN, sumFinRat]; grind only
  | n + 1, f, g, h => by
    simp only [countNnzRat.goN, sumFinRat]
    have h0 : (1 : Rat) - (g 0 : Rat) ≤ f 0 := h 0 (g 0) rfl
    have htail : (n : Rat) - (countNnzRat.goN n (fun i ↦ g i.succ) : Rat) ≤
        sumFinRat n (fun i ↦ f i.succ) :=
      goN_le_sumFinRat n (fun i ↦ f i.succ) (fun i ↦ g i.succ) (fun i ni hni ↦ h i.succ ni hni)
    have hc1 : ((n + 1 : Nat) : Rat) = (n : Rat) + 1 := by grind only
    have hc2 : ((g 0 + countNnzRat.goN n (fun i ↦ g i.succ) : Nat) : Rat) =
        (g 0 : Rat) + (countNnzRat.goN n (fun i ↦ g i.succ) : Rat) := by grind only
    rw [hc1, hc2]
    grind only

/-- **Theorem 6 (Exact All-`N` Unstructured Sparse Pruning Lower Bound)**:
    For EVERY `N : Nat`, EVERY target matrix `M` with unit-magnitude entries `M_{i,j}² = 1`
    (satisfied identically by `quadPhaseMat` / Cauchy-Trace matrices!), and EVERY `M_hat`,
    `(N * N : ℚ) - (countNnzRat N M_hat : ℚ) ≤ frobSqRat N M M_hat`!
    Dividing by `N` yields `‖W - W_hat‖_F² ≥ N - s/N` for every `s`-sparse `W_hat`! -/
theorem sparse_entrywise_frob_lower_bound (N : Nat)
    (M M_hat : Fin N → Fin N → Rat)
    (hunit : ∀ i j : Fin N, M i j * M i j = 1) :
    ((N * N : Nat) : Rat) - (countNnzRat N M_hat : Rat) ≤ frobSqRat N M M_hat := by
  unfold countNnzRat frobSqRat
  -- Row-by-row: for each row i, N - nnz(row i) ≤ ∑_j (M_{i,j} - M_hat_{i,j})²
  have hrow : ∀ i : Fin N,
      (N : Rat) - (countNnzRat.goN N (fun j ↦ if M_hat i j == 0 then 0 else 1) : Rat) ≤
        sumFinRat N (fun j ↦ (M i j - M_hat i j) * (M i j - M_hat i j)) := by
    intro i
    apply goN_le_sumFinRat
    intro j nj hnj
    subst hnj
    by_cases hz : M_hat i j = 0
    · have hbeq : (M_hat i j == 0) = true := by simp [hz]
      rw [hbeq]; simp only [↓reduceIte, hz]
      have hsq : (M i j - 0) * (M i j - 0) = 1 := by
        have hu := hunit i j; grind only
      rw [hsq]; grind only
    · have hbeq : (M_hat i j == 0) = false := by
        cases h : (M_hat i j == 0)
        · rfl
        · exact False.elim (hz (eq_of_beq h))
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      have hnn := rat_sq_nonneg (M i j - M_hat i j)
      grind only
  -- Sum the row bounds over all N rows
  have hsum_go : ∀ (m : Nat) (rowNnz : Fin m → Nat) (rowErr : Fin m → Rat),
      (∀ i, (N : Rat) - (rowNnz i : Rat) ≤ rowErr i) →
      ((m * N : Nat) : Rat) - (countNnzRat.goN m rowNnz : Rat) ≤ sumFinRat m rowErr := by
    intro m
    induction m with
    | zero =>
      intro _ _ _; simp only [countNnzRat.goN, sumFinRat]; grind only
    | succ m' ih =>
      intro rowNnz rowErr hr
      simp only [countNnzRat.goN, sumFinRat]
      have h0 := hr 0
      have htail := ih (fun i ↦ rowNnz i.succ) (fun i ↦ rowErr i.succ) (fun i ↦ hr i.succ)
      have hc1 : (((m' + 1) * N : Nat) : Rat) = ((m' * N : Nat) : Rat) + (N : Rat) := by
        have : (m' + 1) * N = m' * N + N := by rw [Nat.add_mul, Nat.one_mul]
        rw [this]; grind only
      have hc2 : ((rowNnz 0 + countNnzRat.goN m' (fun i ↦ rowNnz i.succ) : Nat) : Rat) =
          (rowNnz 0 : Rat) + (countNnzRat.goN m' (fun i ↦ rowNnz i.succ) : Rat) := by grind only
      rw [hc1, hc2]
      grind only
  exact hsum_go N _ _ hrow

/-- Rectangular squared Frobenius distance `∑_{i < m, j < n} (A_{i,j} - B_{i,j})²` in `ℚ`. -/
def frobSqRectRat (m n : Nat) (A B : Fin m → Fin n → Rat) : Rat :=
  sumFinRat m (fun i ↦ sumFinRat n (fun j ↦ (A i j - B i j) * (A i j - B i j)))

/-- Rectangular matrix-vector product `(A v)_i = ∑_{j < n} A_{i,j} v_j`. -/
def matVecRectRat (m n : Nat) (A : Fin m → Fin n → Rat) (v : Fin n → Rat) : Fin m → Rat :=
  fun i ↦ sumFinRat n (fun j ↦ A i j * v j)

theorem rect_scaled_orthogonal_norm (m n : Nat) (c : Rat)
    (A : Fin n → Fin m → Rat)
    (horth : ∀ j₁ j₂ : Fin m, sumFinRat n (fun i ↦ A i j₁ * A i j₂) = if j₁ = j₂ then c else 0)
    (v : Fin m → Rat) :
    dotRat n (matVecRectRat n m A v) (matVecRectRat n m A v) = c * dotRat m v v := by
  unfold dotRat matVecRectRat
  have h1 : sumFinRat n (fun i ↦ sumFinRat m (fun j ↦ A i j * v j) * sumFinRat m (fun l ↦ A i l * v l)) =
      sumFinRat n (fun i ↦ sumFinRat m (fun j ↦ sumFinRat m (fun l ↦ (A i j * A i l) * (v j * v l)))) := by
    apply sumFinRat_congr
    intro i
    rw [← sumFinRat_mul_right]
    apply sumFinRat_congr
    intro j
    rw [← sumFinRat_mul_left]
    apply sumFinRat_congr
    intro l
    grind only
  rw [h1, sumFinRat_swap]
  have h2 : sumFinRat m (fun j ↦ sumFinRat n (fun i ↦ sumFinRat m (fun l ↦ (A i j * A i l) * (v j * v l)))) =
      sumFinRat m (fun j ↦ sumFinRat m (fun l ↦ sumFinRat n (fun i ↦ (A i j * A i l) * (v j * v l)))) := by
    apply sumFinRat_congr
    intro j
    exact sumFinRat_swap n m _
  rw [h2, ← sumFinRat_mul_left]
  apply sumFinRat_congr
  intro j
  have hfactor : ∀ l : Fin m,
      sumFinRat n (fun i ↦ (A i j * A i l) * (v j * v l)) =
        (if j = l then c else 0) * (v j * v l) := by
    intro l
    rw [sumFinRat_mul_right, horth j l]
  rw [sumFinRat_congr m _ _ hfactor, sumFinRat_single_rat m j]
  · simp
  · intro l hl; have hne : j ≠ l := hl.symm; simp [hne]

/-- **Theorem 7 (Exact All-`(m, n)` Rectangular / Unbalanced-Cut TT Frobenius Lower Bound)**:
    For ANY rectangular `m × n` unfolding `M` (e.g., unbalanced cut `|S| = K - 2`,
    `m = q^{K-2} = N / q²`, `n = q^{K+2} = N * q²`) satisfying row orthogonality
    `M Mᵀ = c I_m` (with `c = n = N * q²` from `rectangular_quadPhase_row_orthogonal`!),
    and ANY approximant `M_hat` whose left kernel (`ker(M_hatᵀ)`) contains `k` pairwise
    orthogonal nonzero vectors `v_0, ..., v_{k-1} ∈ ℚᵐ` (e.g., `k = m - r_{K/2-1}`),
    `k * c ≤ frobSqRectRat m n M M_hat`!
    Dividing by `N` gives `‖W - W_hat‖_F² ≥ q² (N/q² - r_{K/2-1}) = N - q² r_{K/2-1}`,
    forcing `r_{K/2-1} ≥ (1 - ε²) N / q²` and Core `K/2` parameter count
    `r_{K/2-1} · q² · r_{K/2} ≥ (1 - ε²)² N²`! -/
theorem rect_row_orthogonal_kernel_frob_lower_bound (m n k : Nat) (c : Rat)
    (M M_hat : Fin m → Fin n → Rat)
    (horthM : ∀ i₁ i₂ : Fin m, sumFinRat n (fun j ↦ M i₁ j * M i₂ j) = if i₁ = i₂ then c else 0)
    (v : Fin k → Fin m → Rat)
    (horthV : ∀ a b : Fin k, a ≠ b → dotRat m (v a) (v b) = 0)
    (hposV : ∀ a : Fin k, (0 : Rat) < dotRat m (v a) (v a))
    (hlker : ∀ t : Fin k, ∀ j : Fin n, sumFinRat m (fun i ↦ M_hat i j * v t i) = 0) :
    (k : Rat) * c ≤ frobSqRectRat m n M M_hat := by
  let MT : Fin n → Fin m → Rat := fun j i ↦ M i j
  let ET : Fin n → Fin m → Rat := fun j i ↦ M i j - M_hat i j
  have hcol : ∀ j : Fin n,
      sumFinRat k (fun t ↦ (dotRat m (ET j) (v t) * dotRat m (ET j) (v t)) / dotRat m (v t) (v t)) ≤
        dotRat m (ET j) (ET j) :=
    fun j ↦ bessel_inequality_rat m k (ET j) v horthV hposV
  have hsum_cols :
      sumFinRat n (fun j ↦
        sumFinRat k (fun t ↦ (dotRat m (ET j) (v t) * dotRat m (ET j) (v t)) / dotRat m (v t) (v t))) ≤
      frobSqRectRat m n M M_hat := by
    unfold frobSqRectRat
    rw [sumFinRat_swap m n]
    exact sumFinRat_le n _ _ hcol
  rw [sumFinRat_swap] at hsum_cols
  have hconst : sumFinRat k (fun t ↦
      sumFinRat n (fun j ↦ (dotRat m (ET j) (v t) * dotRat m (ET j) (v t)) / dotRat m (v t) (v t))) =
      (k : Rat) * c := by
    have hterm : ∀ t : Fin k,
        sumFinRat n (fun j ↦ (dotRat m (ET j) (v t) * dotRat m (ET j) (v t)) / dotRat m (v t) (v t)) = c := by
      intro t
      have hEv : ∀ j : Fin n, dotRat m (ET j) (v t) = matVecRectRat n m MT (v t) j := by
        intro j
        dsimp only [ET, MT, dotRat, matVecRectRat]
        have hsub : sumFinRat m (fun i ↦ (M i j - M_hat i j) * v t i) =
            sumFinRat m (fun i ↦ M i j * v t i) - sumFinRat m (fun i ↦ M_hat i j * v t i) := by
          rw [← sumFinRat_sub]
          apply sumFinRat_congr
          intro i; grind only
        rw [hsub, hlker t j]; grind only
      have hdiv : sumFinRat n (fun j ↦ (dotRat m (ET j) (v t) * dotRat m (ET j) (v t)) / dotRat m (v t) (v t)) =
          dotRat n (matVecRectRat n m MT (v t)) (matVecRectRat n m MT (v t)) / dotRat m (v t) (v t) := by
        have hrew : ∀ j : Fin n,
            (dotRat m (ET j) (v t) * dotRat m (ET j) (v t)) / dotRat m (v t) (v t) =
              (matVecRectRat n m MT (v t) j * matVecRectRat n m MT (v t) j) * (dotRat m (v t) (v t))⁻¹ := by
          intro j; rw [hEv j]; grind only
        rw [sumFinRat_congr n _ _ hrew, sumFinRat_mul_right]
        unfold dotRat
        grind only
      rw [hdiv, rect_scaled_orthogonal_norm m n c MT horthM (v t)]
      have hne : dotRat m (v t) (v t) ≠ 0 := by
        have hp := hposV t; grind only
      grind only
    rw [sumFinRat_congr k _ _ hterm]
    clear hsum_cols hcol hterm horthV hposV hlker horthM ET MT M M_hat v
    induction k with
    | zero => simp [sumFinRat]
    | succ k' ih =>
      simp only [sumFinRat, ih]
      have hcast : ((k' + 1 : Nat) : Rat) = (k' : Rat) + 1 := by grind only
      rw [hcast]; grind only
  rw [hconst] at hsum_cols
  exact hsum_cols

end GenomicSep
