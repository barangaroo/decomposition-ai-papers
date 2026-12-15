import P2Laws.CayleyDiracConservation

/-!
# Optimal Predictive-Coding Hessian & Tight-Frame Characterization (Stream 3 Prop HM2-A + Phase 1 Bridge)

Zero-Mathlib Core-Lean 4.36.0 formalization over `Rat`:
For ANY `m >= 1`, `n >= 1`, and matrix `W : Fin m -> Fin n -> Rat` with fixed Frobenius energy
`||W||_F^2 = m * c`, define the Predictive-Coding relaxation Hessian `H(W) = I_m + W W^T`:
1. **Exact Trace Identity (`pc_hessian_trace_eq`):**
     `sum_{i : Fin m} e_i^T (I + W W^T) e_i = m * (1 + c)`.
2. **Spectral Extremal Sandwich (`pc_hessian_spectral_sandwich`):**
   For ANY global lower/upper Rayleigh bounds `lamMin, lamMax : Rat` satisfying
     `forall v, lamMin * ||v||_2^2 <= v^T (I + W W^T) v <= lamMax * ||v||_2^2`,
   we necessarily have `lamMin <= 1 + c <= lamMax`.
3. **Exact Two-Way Optimality Characterization (`pc_hessian_optimal_iff_tight_frame`):**
   `forall v, v^T (I + W W^T) v = (1 + c) * ||v||_2^2`
   IF AND ONLY IF `W` is an exact tight frame `(W W^T)_{i, k} = c * delta_{i, k}`!
-/

namespace P2Laws

private theorem rat_add4_pc (a b c d : Rat) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [Rat.add_assoc, ← Rat.add_assoc b c d, Rat.add_comm b c, Rat.add_assoc c b d, ← Rat.add_assoc]

private theorem rat_two_eq_pc : (2 : Rat) = 1 + 1 := by
  rw [show (1 : Rat) = ((1 : Int) : Rat) from rfl,
      show (2 : Rat) = ((2 : Int) : Rat) from rfl, ← Rat.intCast_add]
  rfl

/-- Gram matrix entry `(W W^T)_{i, k} = sum_{j : Fin n} W i j * W k j`. -/
def rowGramQ {m n : Nat} (W : Fin m → Fin n → Rat) (i k : Fin m) : Rat :=
  sumFinQ n (fun j => W i j * W k j)

/-- Frobenius norm squared `||W||_F^2 = sum_{i, j} W i j^2`. -/
def frobNormSqQ {m n : Nat} (W : Fin m → Fin n → Rat) : Rat :=
  sumFinQ m (fun i => rowGramQ W i i)

/-- Predictive-Coding Hessian quadratic form `v^T (I_m + W W^T) v = ||v||_2^2 + ||W^T v||_2^2`. -/
def pcHessianQuad {m n : Nat} (W : Fin m → Fin n → Rat) (v : Fin m → Rat) : Rat :=
  normSqQ v + sumFinQ m (fun i => sumFinQ m (fun k => v i * (rowGramQ W i k * v k)))

/-- Standard basis vector `e_i` in `Rat^m`. -/
def stdBasisQ {m : Nat} (i : Fin m) : Fin m → Rat :=
  fun k => if k = i then 1 else 0

theorem sumFinQ_delta_eval {m : Nat} (i : Fin m) (g : Fin m → Rat) :
    sumFinQ m (fun k => stdBasisQ i k * g k) = g i := by
  have haux : ∀ (r : Nat) (f : Nat → Rat),
      i.val < r → (∀ k, k < r → k ≠ i.val → f k = 0) → sumNatQ r f = f i.val := by
    intro r f hi hzero
    induction r with
    | zero => omega
    | succ q ih =>
      simp only [sumNatQ]
      by_cases hqi : q = i.val
      · have h0 : sumNatQ q f = 0 := by
          have hz : ∀ t, t ≤ q → (∀ k, k < t → f k = 0) → sumNatQ t f = 0 := by
            intro t _ hzt
            induction t with
            | zero => rfl
            | succ s ihs =>
              simp only [sumNatQ, hzt s (Nat.lt_succ_self s), Rat.add_zero]
              exact ihs (by omega) (fun k hk => hzt k (Nat.lt_succ_of_lt hk))
          exact hz q (Nat.le_refl q) (fun k hk => hzero k (Nat.lt_succ_of_lt hk) (by omega))
        rw [h0, Rat.zero_add, hqi]
      · rw [hzero q (Nat.lt_succ_self q) hqi, Rat.add_zero]
        exact ih (by omega) (fun k hk hne => hzero k (Nat.lt_succ_of_lt hk) hne)
  unfold sumFinQ
  have hres := haux m (fun k => if h : k < m then stdBasisQ i ⟨k, h⟩ * g ⟨k, h⟩ else 0) i.isLt (by
    intro k hk hne
    simp only [hk, ↓reduceDIte, stdBasisQ]
    have hfin : (⟨k, hk⟩ : Fin m) ≠ i := fun heq => hne (congrArg Fin.val heq)
    simp [hfin])
  rw [hres]
  simp only [i.isLt, ↓reduceDIte, stdBasisQ, ↓reduceIte, Rat.one_mul]

theorem stdBasisQ_normSq {m : Nat} (i : Fin m) : normSqQ (stdBasisQ i) = 1 := by
  unfold normSqQ dotQ
  rw [sumFinQ_delta_eval]
  simp [stdBasisQ]

theorem pcHessianQuad_stdBasis {m n : Nat} (W : Fin m → Fin n → Rat) (i : Fin m) :
    pcHessianQuad W (stdBasisQ i) = 1 + rowGramQ W i i := by
  unfold pcHessianQuad
  rw [stdBasisQ_normSq]
  congr 1
  have hFactor :
      sumFinQ m (fun r => sumFinQ m (fun k => stdBasisQ i r * (rowGramQ W r k * stdBasisQ i k)))
      = sumFinQ m (fun r => stdBasisQ i r * sumFinQ m (fun k => rowGramQ W r k * stdBasisQ i k)) := by
    apply sumFinQ_congr; intro r; exact sumFinQ_mul_left _ _
  rw [hFactor, sumFinQ_delta_eval]
  have hinner : sumFinQ m (fun k => rowGramQ W i k * stdBasisQ i k)
              = sumFinQ m (fun k => stdBasisQ i k * rowGramQ W i k) := by
    apply sumFinQ_congr; intro k; exact Rat.mul_comm _ _
  rw [hinner, sumFinQ_delta_eval]

private theorem sumFinQ_const (m : Nat) (c : Rat) :
    sumFinQ m (fun _ => c) = (m : Rat) * c := by
  unfold sumFinQ
  have h1 : sumNatQ m (fun k => if _ : k < m then c else 0) = sumNatQ m (fun _ => c) := by
    apply sumNatQ_congr; intro k hk; simp [hk]
  have h2 : ∀ (r : Nat), sumNatQ r (fun _ => c) = (r : Rat) * c := by
    intro r
    induction r with
    | zero => simp [sumNatQ]
    | succ q ih =>
      simp only [sumNatQ, ih]
      have hcast : ((q + 1 : Nat) : Rat) = (q : Rat) + 1 := by
        rw [show ((q + 1 : Nat) : Rat) = (((q + 1 : Nat) : Int) : Rat) from rfl,
            show (q : Rat) = ((q : Int) : Rat) from rfl,
            show (1 : Rat) = ((1 : Int) : Rat) from rfl,
            ← Rat.intCast_add]
        rfl
      rw [hcast, Rat.add_mul, Rat.one_mul]
  exact h1.trans (h2 m)

private theorem sumFinQ_le_rat {m : Nat} {f g : Fin m → Rat} (h : ∀ i : Fin m, f i ≤ g i) :
    sumFinQ m f ≤ sumFinQ m g := by
  unfold sumFinQ
  have hnat : ∀ (r : Nat) (a b : Nat → Rat), (∀ k, k < r → a k ≤ b k) → sumNatQ r a ≤ sumNatQ r b := by
    intro r a b hab
    induction r with
    | zero => exact Rat.le_refl
    | succ q ih =>
      simp only [sumNatQ]
      have h1 : sumNatQ q a + a q ≤ sumNatQ q b + a q :=
        (Rat.add_le_add_right (c := a q)).2 (ih (fun k hk => hab k (Nat.lt_succ_of_lt hk)))
      have h2 : sumNatQ q b + a q ≤ sumNatQ q b + b q :=
        (Rat.add_le_add_left (c := sumNatQ q b)).2 (hab q (Nat.lt_succ_self q))
      exact Rat.le_trans h1 h2
  apply hnat
  intro k hk
  simp only [hk, ↓reduceDIte]
  exact h ⟨k, hk⟩

private theorem rat_le_of_mul_pos_le {k a b : Rat} (hk : 0 < k) (h : k * a ≤ k * b) : a ≤ b := by
  have hk_ne : k ≠ 0 := by intro heq; rw [heq] at hk; exact (by decide : ¬((0 : Rat) < 0)) hk
  have hinv_pos : 0 ≤ k⁻¹ := Rat.le_of_lt (Rat.inv_pos.2 hk)
  have hmul := Rat.mul_le_mul_of_nonneg_left h hinv_pos
  rw [← Rat.mul_assoc, ← Rat.mul_assoc, Rat.inv_mul_cancel k hk_ne, Rat.one_mul, Rat.one_mul] at hmul
  exact hmul

private theorem nat_pos_rat {m : Nat} (hm : 1 ≤ m) : (0 : Rat) < (m : Rat) := by
  have hnonneg : ∀ (q : Nat), (0 : Rat) ≤ (q : Rat) := by
    intro q
    induction q with
    | zero => exact Rat.le_refl
    | succ r ih =>
      have hcast : ((r + 1 : Nat) : Rat) = (r : Rat) + 1 := by
        rw [show ((r + 1 : Nat) : Rat) = (((r + 1 : Nat) : Int) : Rat) from rfl,
            show (r : Rat) = ((r : Int) : Rat) from rfl,
            show (1 : Rat) = ((1 : Int) : Rat) from rfl, ← Rat.intCast_add]; rfl
      rw [hcast]
      have h1 : (0 : Rat) + 1 ≤ (r : Rat) + 1 := (Rat.add_le_add_right (c := 1)).2 ih
      rw [Rat.zero_add] at h1
      exact Rat.le_trans (by decide : (0 : Rat) ≤ 1) h1
  cases m with
  | zero => omega
  | succ q =>
    have hcast : ((q + 1 : Nat) : Rat) = (q : Rat) + 1 := by
      rw [show ((q + 1 : Nat) : Rat) = (((q + 1 : Nat) : Int) : Rat) from rfl,
          show (q : Rat) = ((q : Int) : Rat) from rfl,
          show (1 : Rat) = ((1 : Int) : Rat) from rfl, ← Rat.intCast_add]; rfl
    rw [hcast]
    have h1 : (0 : Rat) + 1 ≤ (q : Rat) + 1 := (Rat.add_le_add_right (c := 1)).2 (hnonneg q)
    rw [Rat.zero_add] at h1
    have hne : (q : Rat) + 1 ≠ 0 := by
      intro h0
      rw [h0] at h1
      exact (by decide : ¬((1 : Rat) ≤ 0)) h1
    exact Rat.lt_iff_le_and_ne.2 ⟨Rat.le_trans (by decide : (0 : Rat) ≤ 1) h1, Ne.symm hne⟩

/-- Exact Trace Identity for the Predictive-Coding Hessian `I + W W^T`. -/
theorem pc_hessian_trace_eq {m n : Nat} (W : Fin m → Fin n → Rat) (c : Rat)
    (hFrob : frobNormSqQ W = (m : Rat) * c) :
    sumFinQ m (fun i => pcHessianQuad W (stdBasisQ i)) = (m : Rat) * (1 + c) := by
  have h1 : sumFinQ m (fun i => pcHessianQuad W (stdBasisQ i))
          = sumFinQ m (fun _ => (1 : Rat)) + frobNormSqQ W := by
    unfold frobNormSqQ
    rw [← sumFinQ_add]
    apply sumFinQ_congr
    intro i
    exact pcHessianQuad_stdBasis W i
  rw [h1, sumFinQ_const, hFrob, ← Rat.mul_add]

/-- Proposition HM2-A (Part 1 — Spectral Extremal Sandwich):
    For ANY `m >= 1` and ANY matrix `W` with `||W||_F^2 = m * c`, every global lower/upper
    Rayleigh bound `(lamMin, lamMax)` for `I + W W^T` obeys `lamMin <= 1 + c <= lamMax`! -/
theorem pc_hessian_spectral_sandwich {m n : Nat} (hm : 1 ≤ m)
    (W : Fin m → Fin n → Rat) (c lamMin lamMax : Rat)
    (hFrob : frobNormSqQ W = (m : Rat) * c)
    (hLower : ∀ v : Fin m → Rat, lamMin * normSqQ v ≤ pcHessianQuad W v)
    (hUpper : ∀ v : Fin m → Rat, pcHessianQuad W v ≤ lamMax * normSqQ v) :
    lamMin ≤ 1 + c ∧ 1 + c ≤ lamMax := by
  have hm_pos : (0 : Rat) < (m : Rat) := nat_pos_rat hm
  have hTr := pc_hessian_trace_eq W c hFrob
  constructor
  · have hL : sumFinQ m (fun _ => lamMin) ≤ sumFinQ m (fun i => pcHessianQuad W (stdBasisQ i)) := by
      apply sumFinQ_le_rat
      intro i
      have hi := hLower (stdBasisQ i)
      rw [stdBasisQ_normSq, Rat.mul_one] at hi
      exact hi
    rw [sumFinQ_const, hTr] at hL
    exact rat_le_of_mul_pos_le hm_pos hL
  · have hU : sumFinQ m (fun i => pcHessianQuad W (stdBasisQ i)) ≤ sumFinQ m (fun _ => lamMax) := by
      apply sumFinQ_le_rat
      intro i
      have hi := hUpper (stdBasisQ i)
      rw [stdBasisQ_normSq, Rat.mul_one] at hi
      exact hi
    rw [sumFinQ_const, hTr] at hU
    exact rat_le_of_mul_pos_le hm_pos hU

/-- Proposition HM2-A (Part 2 — Exact Two-Way Optimality Characterization):
    `forall v, v^T (I + W W^T) v = (1 + c) * ||v||_2^2`
    IF AND ONLY IF `W` is an exact tight frame `(W W^T)_{i, k} = c * delta_{i, k}`! -/
theorem pc_hessian_optimal_iff_tight_frame {m n : Nat}
    (W : Fin m → Fin n → Rat) (c : Rat) :
    (∀ v : Fin m → Rat, pcHessianQuad W v = (1 + c) * normSqQ v)
    ↔ (∀ i k : Fin m, rowGramQ W i k = if i = k then c else 0) := by
  constructor
  · intro hFlat i k
    have hDiag : ∀ a : Fin m, rowGramQ W a a = c := by
      intro a
      have ha := hFlat (stdBasisQ a)
      rw [pcHessianQuad_stdBasis, stdBasisQ_normSq, Rat.mul_one] at ha
      have hsub := congrArg ((-1 : Rat) + ·) ha
      rw [← Rat.add_assoc, ← Rat.add_assoc, Rat.add_comm (-1 : Rat) 1, Rat.add_neg_cancel,
          Rat.zero_add, Rat.zero_add] at hsub
      exact hsub
    by_cases hik : i = k
    · subst hik; simp [hDiag i]
    · simp only [hik, ↓reduceIte]
      let v : Fin m → Rat := fun r => stdBasisQ i r + stdBasisQ k r
      have hv_norm : normSqQ v = 2 := by
        unfold normSqQ dotQ v
        have h1 : sumFinQ m (fun r => (stdBasisQ i r + stdBasisQ k r) * (stdBasisQ i r + stdBasisQ k r))
                = sumFinQ m (fun r => (stdBasisQ i r * stdBasisQ i r + stdBasisQ k r * stdBasisQ k r)
                                      + (stdBasisQ i r * stdBasisQ k r + stdBasisQ k r * stdBasisQ i r)) := by
          apply sumFinQ_congr; intro r
          rw [Rat.add_mul, Rat.mul_add, Rat.mul_add]
          rw [Rat.add_comm (stdBasisQ k r * stdBasisQ i r) (stdBasisQ k r * stdBasisQ k r)]
          exact rat_add4_pc _ _ _ _
        rw [h1, sumFinQ_add, sumFinQ_add, sumFinQ_add]
        have hni : sumFinQ m (fun r => stdBasisQ i r * stdBasisQ i r) = 1 := stdBasisQ_normSq i
        have hnk : sumFinQ m (fun r => stdBasisQ k r * stdBasisQ k r) = 1 := stdBasisQ_normSq k
        have hik0 : sumFinQ m (fun r => stdBasisQ i r * stdBasisQ k r) = 0 := by
          rw [sumFinQ_delta_eval]; simp [stdBasisQ, hik]
        have hki0 : sumFinQ m (fun r => stdBasisQ k r * stdBasisQ i r) = 0 := by
          rw [sumFinQ_delta_eval]; simp [stdBasisQ, Ne.symm hik]
        rw [hni, hnk, hik0, hki0, Rat.add_zero, Rat.add_zero, ← rat_two_eq_pc]
      have hv_quad : pcHessianQuad W v = 2 + (rowGramQ W i i + rowGramQ W i k + (rowGramQ W k i + rowGramQ W k k)) := by
        unfold pcHessianQuad
        rw [hv_norm]
        congr 1
        have hOut : ∀ (g : Fin m → Rat), sumFinQ m (fun r => v r * g r) = g i + g k := by
          intro g
          unfold v
          have hadd : sumFinQ m (fun r => (stdBasisQ i r + stdBasisQ k r) * g r)
                    = sumFinQ m (fun r => stdBasisQ i r * g r + stdBasisQ k r * g r) := by
            apply sumFinQ_congr; intro r; exact Rat.add_mul _ _ _
          rw [hadd, sumFinQ_add, sumFinQ_delta_eval, sumFinQ_delta_eval]
        have hFactor : sumFinQ m (fun r => sumFinQ m (fun s => v r * (rowGramQ W r s * v s)))
                     = sumFinQ m (fun r => v r * sumFinQ m (fun s => rowGramQ W r s * v s)) := by
          apply sumFinQ_congr; intro r; exact sumFinQ_mul_left _ _
        rw [hFactor, hOut]
        congr 1
        · have hcomm : sumFinQ m (fun s => rowGramQ W i s * v s) = sumFinQ m (fun s => v s * rowGramQ W i s) := by
            apply sumFinQ_congr; intro s; exact Rat.mul_comm _ _
          rw [hcomm, hOut]
        · have hcomm : sumFinQ m (fun s => rowGramQ W k s * v s) = sumFinQ m (fun s => v s * rowGramQ W k s) := by
            apply sumFinQ_congr; intro s; exact Rat.mul_comm _ _
          rw [hcomm, hOut]
      have hSym : rowGramQ W k i = rowGramQ W i k := by
        unfold rowGramQ
        apply sumFinQ_congr; intro j; exact Rat.mul_comm _ _
      have hv_eq := hFlat v
      rw [hv_quad, hv_norm, hDiag i, hDiag k, hSym] at hv_eq
      have hR : (1 + c) * 2 = 2 + (c + c) := by
        rw [Rat.add_mul, Rat.one_mul, Rat.mul_comm c 2, rat_two_eq_pc, Rat.add_mul, Rat.one_mul]
      rw [hR] at hv_eq
      have hL : (c + rowGramQ W i k) + (rowGramQ W i k + c) = (c + c) + (2 : Rat) * rowGramQ W i k := by
        rw [Rat.add_comm (rowGramQ W i k) c, rat_add4_pc c (rowGramQ W i k) c (rowGramQ W i k),
            rat_two_eq_pc, Rat.add_mul, Rat.one_mul]
      rw [hL] at hv_eq
      have h0 : (2 : Rat) * rowGramQ W i k = 0 := by
        have h1 : (-2 : Rat) + (2 + (c + c + 2 * rowGramQ W i k)) = (-2 : Rat) + (2 + (c + c)) :=
          congrArg ((-2 : Rat) + ·) hv_eq
        have h1' : c + c + 2 * rowGramQ W i k = c + c := by
          have hL1 : (-2 : Rat) + (2 + (c + c + 2 * rowGramQ W i k)) = c + c + 2 * rowGramQ W i k := by
            rw [← Rat.add_assoc, Rat.add_comm (-2 : Rat) 2, Rat.add_neg_cancel, Rat.zero_add]
          have hR1 : (-2 : Rat) + (2 + (c + c)) = c + c := by
            rw [← Rat.add_assoc, Rat.add_comm (-2 : Rat) 2, Rat.add_neg_cancel, Rat.zero_add]
          rw [hL1, hR1] at h1
          exact h1
        have h2 := congrArg ((-(c + c)) + ·) h1'
        rw [← Rat.add_assoc, Rat.add_comm (-(c + c)) (c + c), Rat.add_neg_cancel,
            Rat.zero_add] at h2
        exact h2
      have h2ne : (2 : Rat) ≠ 0 := by decide
      have hinv := congrArg ((2 : Rat)⁻¹ * ·) h0
      rw [← Rat.mul_assoc, Rat.inv_mul_cancel _ h2ne, Rat.one_mul, Rat.mul_zero] at hinv
      exact hinv
  · intro hTight v
    unfold pcHessianQuad
    have hGramTerm : sumFinQ m (fun i => sumFinQ m (fun k => v i * (rowGramQ W i k * v k)))
                   = c * normSqQ v := by
      unfold normSqQ dotQ
      rw [← sumFinQ_mul_left]
      apply sumFinQ_congr
      intro i
      have hinner : sumFinQ m (fun k => v i * (rowGramQ W i k * v k))
                  = sumFinQ m (fun k => stdBasisQ i k * (v i * (c * v k))) := by
        apply sumFinQ_congr
        intro k
        rw [hTight i k]
        unfold stdBasisQ
        by_cases hik : i = k
        · subst hik; simp
        · have hki : k ≠ i := Ne.symm hik
          simp [hik, hki]
      rw [hinner, sumFinQ_delta_eval]
      rw [← Rat.mul_assoc, Rat.mul_comm (v i) c, Rat.mul_assoc]
    rw [hGramTerm, Rat.add_mul, Rat.one_mul]

end P2Laws
