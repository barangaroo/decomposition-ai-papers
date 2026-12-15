import P2Laws.CayleyDiracConservation

/-!
# RoPE Nyquist-π Parity Obstruction & Exact Alternating Gate Law (Stream 2 Laws 1C & 3A)

Zero-Mathlib Core-Lean 4 (`4.36.0`) formalization over `Rat`:

1. **`nyquist_pi_rotPowZ_exact`**: For the Nyquist-$\pi$ 2D rotation `R(-1, 0) = -I_2`
   and EVERY integer lag `Δ : Int`, `R(-1, 0)^Δ = +I_2` when `Δ` is even and `-I_2` when `Δ` is
   odd, with identically zero off-diagonal cross-axis drift (`m01 = 0 ∧ m10 = 0`).
2. **`nyquist_pi_kv_inner_product` & `nyquist_pi_even_odd_margin`**: For ANY query/key pair
   `q, k ∈ ℚ²` and ANY positions `t_q, t_k ∈ ℤ`,
     `⟨R(π)^{t_q} q, R(π)^{t_k} k⟩ = (-1)^{t_q - t_k} ⟨q, k⟩`.
   For aligned `q = k` with `‖q‖² > 0`, every even lag (true value) scores `+‖q‖² > 0`, every odd
   lag (spurious key) scores `-‖q‖² < 0`, with exact length-independent margin `2‖q‖²`.
3. **`so2_order2_iff_nyquist_pi`**: For ANY `SO(2)` rotation `R(c, s)` (`c² + s² = 1`),
   `R(c, s) = -I_2 ↔ (c = -1 ∧ s = 0)` and `(R(c, s)² = I_2 ∧ R(c, s) ≠ I_2) ↔ (c = -1 ∧ s = 0)`.
   Thus NO non-Nyquist frequency `ω ∈ [0, π)` (`c > -1`) can realize an exact parity gate.
4. **`non_nyquist_lag1_strict_deficit`**: For ANY `R(c, s)` and `q ∈ ℚ²`,
   `⟨R(c, s) q, q⟩ = c · ‖q‖²`. Whenever `c > -1` and `‖q‖² > 0`, lag-1 strictly fails exact
   negation by `(1 + c) ‖q‖² > 0`; whenever `c > 0` (every `base=10000` RoPE frequency
   `ω_r ∈ (0, 1] ⊂ (0, π/2)`), lag-1 is strictly *attractive* (`⟨R q, q⟩ > 0`), not repulsive.
5. **`nyquist_pi_commutant_is_all_M2`**: Every `2 × 2` matrix `B ∈ M_2(ℚ)` commutes with
   `R(-1, 0)` (enlarging the commutant dimension from `2` [`A_1`, `rope_2x2_commutant_iff`] to
   `4` [`M_2`], explaining Stream 2 Exp 3A's Layer-1 `η_RoPE` drop `0.848 -> 0.575`).
6. **`nyquist_channel_overcomes_decay`**: Exact multi-channel score-margin rescue law: adjoining
   one Nyquist-$\pi$ channel of weight `w_π` shifts the true-even minus spurious-odd margin by
   `+2 w_π`, strictly beating every odd-lag collision whenever
   `∑_r w_r (c_{r,col} - c_{r,true}) < 2 w_π`.
7. **`collision_ceiling_geom_identity`, `collision_ceiling_strictly_lt_one`, and
   `collision_ceiling_strictly_decreasing`**: Exact closed-form rational laws for Stream 2's
   analytical collision ceiling `A*(2m, V) = (1/m) ∑_{r=0}^{m-1} p^r` (`p = 1 - 1/(V-2)`):
   `(1 - p) ∑_{r=0}^{m-1} p^r = 1 - p^m`, strictly `A*(2m, V) < 1` for all `m ≥ 2`, and
   strictly decreasing `A*(2(m+1), V) < A*(2m, V)` for all `m ≥ 1`.
-/

namespace P2Laws

-- =========================================================================
-- Part 1: Rational Helpers & 2D Vector/Matrix Rotation Powers
-- =========================================================================

private theorem rat_two_eq_np : (2 : Rat) = 1 + 1 := by
  rw [show (1 : Rat) = ((1 : Int) : Rat) from rfl,
      show (2 : Rat) = ((2 : Int) : Rat) from rfl, ← Rat.intCast_add]
  rfl

private theorem rat_sub_self_np (a : Rat) : a - a = 0 := by
  rw [Rat.sub_eq_add_neg, Rat.add_neg_cancel]

private theorem rat_mul_sub_np (a b c : Rat) : a * (b - c) = a * b - a * c := by
  rw [Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg, ← Rat.sub_eq_add_neg]

private theorem rat_sub_mul_np (a b c : Rat) : (a - b) * c = a * c - b * c := by
  rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul, ← Rat.sub_eq_add_neg]

private theorem rat_lt_trans_np {a b c : Rat} (hab : a < b) (hbc : b < c) : a < c := by
  have hle : a ≤ c := Rat.le_trans (Rat.le_of_lt hab) (Rat.le_of_lt hbc)
  refine (Rat.lt_iff_le_and_ne).2 ⟨hle, ?_⟩
  intro heq
  subst heq
  exact (Rat.not_le.2 hab) (Rat.le_of_lt hbc)

private theorem rat_lt_of_lt_of_le_np {a b c : Rat} (hab : a < b) (hbc : b ≤ c) : a < c := by
  have hle : a ≤ c := Rat.le_trans (Rat.le_of_lt hab) hbc
  refine (Rat.lt_iff_le_and_ne).2 ⟨hle, ?_⟩
  intro heq
  subst heq
  exact (Rat.not_le.2 hab) hbc

private theorem rat_lt_of_le_of_lt_np {a b c : Rat} (hab : a ≤ b) (hbc : b < c) : a < c := by
  have hle : a ≤ c := Rat.le_trans hab (Rat.le_of_lt hbc)
  refine (Rat.lt_iff_le_and_ne).2 ⟨hle, ?_⟩
  intro heq
  subst heq
  exact (Rat.not_le.2 hbc) hab

private theorem rat_mul_pos_np {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  have hle : 0 ≤ a * b := Rat.mul_nonneg (Rat.le_of_lt ha) (Rat.le_of_lt hb)
  refine (Rat.lt_iff_le_and_ne).2 ⟨hle, ?_⟩
  intro h0
  have ha_ne : a ≠ 0 := fun h => by rw [h] at ha; exact (Rat.lt_iff_le_and_ne.1 ha).2 rfl
  have hb0 : b = 0 := by
    have h1 := congrArg (a⁻¹ * ·) h0.symm
    rw [← Rat.mul_assoc, Rat.inv_mul_cancel a ha_ne, Rat.one_mul, Rat.mul_zero] at h1
    exact h1
  rw [hb0] at hb
  exact (Rat.lt_iff_le_and_ne.1 hb).2 rfl

private theorem rat_sub_pos_iff_lt_np {a b : Rat} : 0 < b - a ↔ a < b := by
  constructor
  · intro h
    have h1 := (Rat.add_lt_add_right (c := a)).2 h
    rw [Rat.zero_add, Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_comm (-a) a,
        Rat.add_neg_cancel, Rat.add_zero] at h1
    exact h1
  · intro h
    have h1 := (Rat.add_lt_add_right (c := -a)).2 h
    rw [Rat.add_neg_cancel, ← Rat.sub_eq_add_neg] at h1
    exact h1

private theorem rat_add_lt_add_np {a b c d : Rat} (h1 : a < b) (h2 : c < d) : a + c < b + d :=
  rat_lt_trans_np ((Rat.add_lt_add_right (c := c)).2 h1) ((Rat.add_lt_add_left (c := b)).2 h2)

private theorem rat_add_le_add_np {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  Rat.le_trans ((Rat.add_le_add_right (c := c)).2 h1) ((Rat.add_le_add_left (c := b)).2 h2)

private theorem rat_mul_lt_mul_of_pos_left_np {c a b : Rat} (hc : 0 < c) (hab : a < b) :
    c * a < c * b := by
  apply rat_sub_pos_iff_lt_np.1
  rw [← rat_mul_sub_np]
  exact rat_mul_pos_np hc (rat_sub_pos_iff_lt_np.2 hab)

private theorem rat_mul_lt_mul_of_pos_right_np {c a b : Rat} (hc : 0 < c) (hab : a < b) :
    a * c < b * c := by
  rw [Rat.mul_comm a c, Rat.mul_comm b c]
  exact rat_mul_lt_mul_of_pos_left_np hc hab

/-- 2D rational vector for a single RoPE frequency plane. -/
structure QVec2 where
  x : Rat
  y : Rat
  deriving DecidableEq

/-- Inner product `⟨q, k⟩ = q_x k_x + q_y k_y`. -/
def QVec2.dot (q k : QVec2) : Rat := q.x * k.x + q.y * k.y

/-- Squared Euclidean norm `‖q‖² = q_x² + q_y²`. -/
def QVec2.normSq (q : QVec2) : Rat := QVec2.dot q q

/-- Matrix-vector action `A q` on `ℚ²`. -/
def QMat2.apply (A : QMat2) (q : QVec2) : QVec2 :=
  ⟨A.m00 * q.x + A.m01 * q.y, A.m10 * q.x + A.m11 * q.y⟩

/-- Identity matrix `I_2`. -/
def QMat2.id : QMat2 := ⟨1, 0, 0, 1⟩

/-- Negated identity `-I_2 = R(π) = R(-1, 0)`. -/
def QMat2.negId : QMat2 := ⟨-1, 0, 0, -1⟩

/-- Nonnegative integer matrix power `A^n`. -/
def rotPowN (A : QMat2) : Nat → QMat2
  | 0 => QMat2.id
  | n + 1 => QMat2.mul A (rotPowN A n)

/-- Arbitrary integer rotation power `R(c, s)^Δ` for all `Δ ∈ ℤ` (using `R(c, s)⁻¹ = R(c, -s)`). -/
def rotPowZ (c s : Rat) : Int → QMat2
  | Int.ofNat n => rotPowN (QMat2.rot c s) n
  | Int.negSucc k => rotPowN (QMat2.rot c (-s)) (k + 1)

-- =========================================================================
-- Part 2: Exact Nyquist-π Alternating Parity Gate (All Lags Δ ∈ ℤ)
-- =========================================================================

private theorem nyquist_rot_eq_negId : QMat2.rot (-1) 0 = QMat2.negId := by
  simp [QMat2.rot, QMat2.negId]

private theorem nyquist_rot_inv_eq_negId : QMat2.rot (-1) (-0) = QMat2.negId := by
  simp [QMat2.rot, QMat2.negId]

private theorem mul_negId_id : QMat2.mul QMat2.negId QMat2.id = QMat2.negId := by
  simp [QMat2.mul, QMat2.negId, QMat2.id, Rat.add_zero, Rat.zero_add]

private theorem mul_negId_negId : QMat2.mul QMat2.negId QMat2.negId = QMat2.id := by
  simp [QMat2.mul, QMat2.negId, QMat2.id, Rat.mul_neg, Rat.neg_neg, Rat.add_zero, Rat.zero_add]

private theorem rotPowN_negId (n : Nat) :
    rotPowN QMat2.negId n = if n % 2 == 0 then QMat2.id else QMat2.negId := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [rotPowN, ih]
    by_cases hk : k % 2 = 0
    · have hk1 : (k + 1) % 2 = 1 := by omega
      simp [hk, hk1, mul_negId_id]
    · have hk1 : (k + 1) % 2 = 0 := by omega
      simp [hk, hk1, mul_negId_negId]

/-- **Exact Nyquist-π Alternating Parity Gate (All Integer Lags `Δ ∈ ℤ`)**:
    For the Nyquist-$\pi$ rotation `R(-1, 0) = -I_2` and EVERY `Δ ∈ ℤ`:
    - `R(-1, 0)^Δ = +I_2` when `Δ` is even (`Δ % 2 == 0`),
    - `R(-1, 0)^Δ = -I_2` when `Δ` is odd (`Δ % 2 != 0`),
    - Off-diagonal cross-axis drift vanishes identically (`m01 = 0 ∧ m10 = 0`). -/
theorem nyquist_pi_rotPowZ_exact (Δ : Int) :
    rotPowZ (-1) 0 Δ = (if Δ % 2 == 0 then QMat2.id else QMat2.negId) ∧
    (rotPowZ (-1) 0 Δ).m01 = 0 ∧ (rotPowZ (-1) 0 Δ).m10 = 0 := by
  have hmain : rotPowZ (-1) 0 Δ = if Δ % 2 == 0 then QMat2.id else QMat2.negId := by
    cases Δ with
    | ofNat n =>
      simp only [rotPowZ, nyquist_rot_eq_negId, rotPowN_negId]
      have hmod : (Int.ofNat n % 2 == 0) = (n % 2 == 0) := by
        by_cases hn : n % 2 = 0
        · have hi : (Int.ofNat n) % 2 = 0 := by change ((n : Int) % 2) = 0; omega
          rw [beq_iff_eq.mpr hi, beq_iff_eq.mpr hn]
        · have hi : (Int.ofNat n) % 2 ≠ 0 := by change ((n : Int) % 2) ≠ 0; omega
          rw [beq_false_of_ne hi, beq_false_of_ne hn]
      rw [hmod]
    | negSucc k =>
      simp only [rotPowZ, nyquist_rot_inv_eq_negId, rotPowN_negId]
      have hmod : (Int.negSucc k % 2 == 0) = ((k + 1) % 2 == 0) := by
        by_cases hk : (k + 1) % 2 = 0
        · have hi : Int.negSucc k % 2 = 0 := by omega
          rw [beq_iff_eq.mpr hi, beq_iff_eq.mpr hk]
        · have hi : Int.negSucc k % 2 ≠ 0 := by omega
          rw [beq_false_of_ne hi, beq_false_of_ne hk]
      rw [hmod]
  refine ⟨hmain, ?_, ?_⟩
  · rw [hmain]; split <;> rfl
  · rw [hmain]; split <;> rfl

/-- **Exact Nyquist-π Key-Value Inner-Product Parity Identity**:
    For ANY `q, k ∈ ℚ²` and ANY query/key positions `t_q, t_k ∈ ℤ`:
      `⟨R(-1, 0)^{t_q} q, R(-1, 0)^{t_k} k⟩ = (-1)^{t_q - t_k} ⟨q, k⟩`. -/
theorem nyquist_pi_kv_inner_product (q k : QVec2) (tq tk : Int) :
    QVec2.dot (QMat2.apply (rotPowZ (-1) 0 tq) q) (QMat2.apply (rotPowZ (-1) 0 tk) k) =
      (if (tq - tk) % 2 == 0 then (1 : Rat) else (-1 : Rat)) * QVec2.dot q k := by
  have hq := (nyquist_pi_rotPowZ_exact tq).1
  have hk := (nyquist_pi_rotPowZ_exact tk).1
  rw [hq, hk]
  have hid : ∀ v : QVec2, QMat2.apply QMat2.id v = v := by
    intro v; cases v; simp [QMat2.apply, QMat2.id, Rat.one_mul, Rat.zero_mul, Rat.add_zero, Rat.zero_add]
  have hneg : ∀ v : QVec2, QMat2.apply QMat2.negId v = ⟨-v.x, -v.y⟩ := by
    intro v; cases v; simp [QMat2.apply, QMat2.negId, Rat.neg_mul, Rat.one_mul, Rat.zero_mul, Rat.add_zero, Rat.zero_add]
  by_cases h1 : tq % 2 = 0 <;> by_cases h2 : tk % 2 = 0
  · have hd : (tq - tk) % 2 = 0 := by omega
    simp only [h1, h2, hd, beq_self_eq_true, ↓reduceIte, hid, Rat.one_mul]
  · have hd : (tq - tk) % 2 ≠ 0 := by omega
    have hb2 : (tk % 2 == 0) = false := beq_false_of_ne h2
    have hbd : ((tq - tk) % 2 == 0) = false := beq_false_of_ne hd
    simp only [h1, hb2, hbd, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, hid, hneg]
    simp only [QVec2.dot, Rat.mul_neg, Rat.neg_mul, Rat.one_mul, Rat.neg_add]
  · have hd : (tq - tk) % 2 ≠ 0 := by omega
    have hb1 : (tq % 2 == 0) = false := beq_false_of_ne h1
    have hbd : ((tq - tk) % 2 == 0) = false := beq_false_of_ne hd
    simp only [hb1, h2, hbd, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, hid, hneg]
    simp only [QVec2.dot, Rat.neg_mul, Rat.one_mul, Rat.neg_add]
  · have hd : (tq - tk) % 2 = 0 := by omega
    have hb1 : (tq % 2 == 0) = false := beq_false_of_ne h1
    have hb2 : (tk % 2 == 0) = false := beq_false_of_ne h2
    simp only [hb1, hb2, hd, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, hneg]
    simp only [QVec2.dot, Rat.neg_mul, Rat.mul_neg, Rat.neg_neg, Rat.one_mul]

/-- **Exact Uniform Even-vs-Odd Separation Margin**:
    For ANY aligned parity vector `q` (`‖q‖² > 0`), ANY even lag `(t_q - t_v) % 2 = 0` (value),
    and ANY odd lag `(t_q - t_k) % 2 ≠ 0` (spurious key), the Nyquist-$\pi$ channel scores
    `+‖q‖² > 0` on the value, `-‖q‖² < 0` on the spurious key, with exact separation `2‖q‖² > 0`. -/
theorem nyquist_pi_even_odd_margin (q : QVec2) (hq : 0 < QVec2.normSq q)
    (tq tv tk : Int) (heven : (tq - tv) % 2 = 0) (hodd : (tq - tk) % 2 ≠ 0) :
    QVec2.dot (QMat2.apply (rotPowZ (-1) 0 tq) q) (QMat2.apply (rotPowZ (-1) 0 tv) q) = QVec2.normSq q ∧
    QVec2.dot (QMat2.apply (rotPowZ (-1) 0 tq) q) (QMat2.apply (rotPowZ (-1) 0 tk) q) = -QVec2.normSq q ∧
    QVec2.dot (QMat2.apply (rotPowZ (-1) 0 tq) q) (QMat2.apply (rotPowZ (-1) 0 tv) q) -
      QVec2.dot (QMat2.apply (rotPowZ (-1) 0 tq) q) (QMat2.apply (rotPowZ (-1) 0 tk) q) = 2 * QVec2.normSq q ∧
    0 < 2 * QVec2.normSq q := by
  have hv := nyquist_pi_kv_inner_product q q tq tv
  have hk := nyquist_pi_kv_inner_product q q tq tk
  have hbo : ((tq - tk) % 2 == 0) = false := beq_false_of_ne hodd
  simp only [heven, beq_self_eq_true, ↓reduceIte, Rat.one_mul] at hv
  simp only [hbo, Bool.false_eq_true, ↓reduceIte, Rat.neg_mul, Rat.one_mul] at hk
  change QVec2.dot (QMat2.apply (rotPowZ (-1) 0 tq) q) (QMat2.apply (rotPowZ (-1) 0 tv) q) = QVec2.normSq q at hv
  change QVec2.dot (QMat2.apply (rotPowZ (-1) 0 tq) q) (QMat2.apply (rotPowZ (-1) 0 tk) q) = -QVec2.normSq q at hk
  refine ⟨hv, hk, ?_, ?_⟩
  · rw [hv, hk, Rat.sub_eq_add_neg, Rat.neg_neg, rat_two_eq_np, Rat.add_mul, Rat.one_mul]
  · exact rat_mul_pos_np (by decide : (0 : Rat) < 2) hq

-- =========================================================================
-- Part 3: Algebraic Uniqueness of ω = π & Non-Nyquist Lag-1 Obstruction
-- =========================================================================

/-- **Exact Uniqueness of the Period-2 Rotation in `SO(2)`**:
    For ANY `c, s ∈ ℚ` on the unit circle (`c² + s² = 1`):
    1. `R(c, s) = -I_2 ↔ (c = -1 ∧ s = 0)`;
    2. `(R(c, s)² = I_2 ∧ R(c, s) ≠ I_2) ↔ (c = -1 ∧ s = 0)`.
    No frequency `ω ∈ [0, π)` (`c > -1`) can realize `-I_2` at lag `Δ = 1` or exact period-2 parity. -/
theorem so2_order2_iff_nyquist_pi (c s : Rat) (hunit : c * c + s * s = 1) :
    (QMat2.rot c s = QMat2.negId ↔ (c = -1 ∧ s = 0)) ∧
    ((QMat2.mul (QMat2.rot c s) (QMat2.rot c s) = QMat2.id ∧ QMat2.rot c s ≠ QMat2.id) ↔
      (c = -1 ∧ s = 0)) := by
  constructor
  · constructor
    · intro h
      exact ⟨congrArg QMat2.m00 h, congrArg QMat2.m10 h⟩
    · rintro ⟨rfl, rfl⟩
      exact nyquist_rot_eq_negId
  · constructor
    · rintro ⟨hsq, hne⟩
      have h00 : c * c + (-s) * s = 1 := congrArg QMat2.m00 hsq
      -- Combine `(c*c + s*s) = 1` and `(c*c - s*s) = 1` to get `2 * (s*s) = 0`, hence `s = 0`
      have h2ss : (2 : Rat) * (s * s) = 0 := by
        rw [Rat.neg_mul] at h00
        have hdiff : (c * c + s * s) - (c * c + -(s * s)) = 1 - 1 := by rw [hunit, h00]
        rw [rat_sub_self_np] at hdiff
        have hsimp : (c * c + s * s) - (c * c + -(s * s)) = (2 : Rat) * (s * s) := by
          rw [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg,
              Rat.add_assoc, ← Rat.add_assoc (s * s) (-(c * c)), Rat.add_comm (s * s) (-(c * c)),
              Rat.add_assoc (-(c * c)) (s * s) (s * s),
              ← Rat.add_assoc (c * c) (-(c * c)), Rat.add_neg_cancel, Rat.zero_add,
              rat_two_eq_np, Rat.add_mul, Rat.one_mul]
        rw [hsimp] at hdiff
        exact hdiff
      have hss0 : s * s = 0 := by
        have h := congrArg (((2 : Rat)⁻¹) * ·) h2ss
        rw [← Rat.mul_assoc, Rat.inv_mul_cancel 2 (by decide), Rat.one_mul, Rat.mul_zero] at h
        exact h
      have hs0 : s = 0 := by
        by_cases hs : s = 0
        · exact hs
        · have h := congrArg (s⁻¹ * ·) hss0
          rw [← Rat.mul_assoc, Rat.inv_mul_cancel s hs, Rat.one_mul, Rat.mul_zero] at h
          exact h
      subst hs0
      rw [Rat.mul_zero, Rat.add_zero] at hunit
      -- `c * c = 1` implies `(c - 1) * (c + 1) = 0`
      have hfac : (c - 1) * (c + 1) = 0 := by
        rw [rat_sub_mul_np, Rat.mul_add, Rat.mul_one, Rat.one_mul, hunit,
            Rat.sub_eq_add_neg, Rat.neg_add, Rat.add_assoc, ← Rat.add_assoc c (-c),
            Rat.add_neg_cancel, Rat.zero_add, Rat.add_neg_cancel]
      have hc_ne1 : c ≠ 1 := by
        intro hc1; subst hc1
        apply hne
        simp [QMat2.rot, QMat2.id]
      have hcm1_ne : c - 1 ≠ 0 := by
        intro h0
        have h1 := congrArg (· + 1) h0
        rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_comm (-1) 1, Rat.add_neg_cancel,
            Rat.add_zero, Rat.zero_add] at h1
        exact hc_ne1 h1
      have hcp1 : c + 1 = 0 := by
        have h := congrArg ((c - 1)⁻¹ * ·) hfac
        rw [← Rat.mul_assoc, Rat.inv_mul_cancel (c - 1) hcm1_ne, Rat.one_mul, Rat.mul_zero] at h
        exact h
      have hc_m1 : c = -1 := by
        have h := congrArg (· + (-1)) hcp1
        rw [Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero, Rat.zero_add] at h
        exact h
      exact ⟨hc_m1, rfl⟩
    · rintro ⟨rfl, rfl⟩
      rw [nyquist_rot_eq_negId]
      exact ⟨mul_negId_negId, fun h => absurd (congrArg QMat2.m00 h) (by decide)⟩

/-- **Lag-1 Inner-Product Formula & Non-Nyquist Obstruction**:
    For ANY `R(c, s)` and `q ∈ ℚ²`, the lag-1 self-inner-product equals `c · ‖q‖²` (the
    skew-symmetric `s` cross-terms cancel identically). Consequently, for `‖q‖² > 0`:
    1. For ANY non-Nyquist frequency `ω ∈ [0, π)` (`c > -1`), `⟨R(c,s) q, q⟩ > -‖q‖²` with
       strict positive deficit `(1 + c) · ‖q‖² > 0` from exact parity cancellation;
    2. For ANY `base = 10000` RoPE frequency `ω_r ∈ (0, 1] ⊂ (0, π/2)` (`c > 0`),
       `⟨R(c,s) q, q⟩ > 0` strictly (adjacent odd-lag key collisions are attracted, not repelled!). -/
theorem non_nyquist_lag1_strict_deficit (c s : Rat) (q : QVec2) :
    QVec2.dot (QMat2.apply (QMat2.rot c s) q) q = c * QVec2.normSq q ∧
    (0 < QVec2.normSq q → -1 < c →
      -QVec2.normSq q < QVec2.dot (QMat2.apply (QMat2.rot c s) q) q ∧
      QVec2.dot (QMat2.apply (QMat2.rot c s) q) q - (-QVec2.normSq q) = (1 + c) * QVec2.normSq q ∧
      0 < (1 + c) * QVec2.normSq q) ∧
    (0 < QVec2.normSq q → 0 < c →
      0 < QVec2.dot (QMat2.apply (QMat2.rot c s) q) q) := by
  have hdot : QVec2.dot (QMat2.apply (QMat2.rot c s) q) q = c * QVec2.normSq q := by
    simp only [QVec2.dot, QVec2.normSq, QMat2.apply, QMat2.rot]
    rw [Rat.add_mul, Rat.add_mul, Rat.mul_add, Rat.neg_mul, Rat.neg_mul]
    have hcross : -(s * q.y * q.x) + s * q.x * q.y = 0 := by
      rw [Rat.mul_assoc s q.y q.x, Rat.mul_comm q.y q.x, ← Rat.mul_assoc s q.x q.y,
          Rat.add_comm, Rat.add_neg_cancel]
    rw [Rat.add_assoc (c * q.x * q.x), ← Rat.add_assoc (-(s * q.y * q.x)),
        hcross, Rat.zero_add, Rat.mul_assoc c q.x q.x, Rat.mul_assoc c q.y q.y]
  refine ⟨hdot, ?_, ?_⟩
  · intro hq hc
    have h1c : 0 < 1 + c := by
      have h := (Rat.add_lt_add_left (c := (1 : Rat))).2 hc
      rw [Rat.add_neg_cancel] at h
      exact h
    have hpos : 0 < (1 + c) * QVec2.normSq q := rat_mul_pos_np h1c hq
    have hdiff : c * QVec2.normSq q - (-QVec2.normSq q) = (1 + c) * QVec2.normSq q := by
      rw [Rat.sub_eq_add_neg, Rat.neg_neg, Rat.add_comm, Rat.add_mul, Rat.one_mul]
    rw [hdot]
    refine ⟨?_, hdiff, hpos⟩
    exact rat_sub_pos_iff_lt_np.1 (hdiff.symm ▸ hpos)
  · intro hq hc
    rw [hdot]
    exact rat_mul_pos_np hc hq

-- =========================================================================
-- Part 4: Commutant Enlargement (Explaining Stream 2 Exp 3A η_RoPE Drop)
-- =========================================================================

/-- **Nyquist-π Commutant Enlargement Law (Stream 2 Exp 3A)**:
    Whereas every non-Nyquist rotation `R(c, s)` with `s ≠ 0` restricts its `2 × 2` commutant to
    the 2D complex-scalar subalgebra `A_1` (`rope_2x2_commutant_iff`), the Nyquist-$\pi$ scalar
    rotation `R(-1, 0) = -I_2` commutes with ALL of `M_2(ℚ)` (4D algebra), strictly including
    rank-1 non-`isComplexScalar` outer products (e.g. `⟨1, 0, 0, 0⟩`). -/
theorem nyquist_pi_commutant_is_all_M2 :
    (∀ B : QMat2, QMat2.mul B (QMat2.rot (-1) 0) = QMat2.mul (QMat2.rot (-1) 0) B) ∧
    (∃ B : QMat2, ¬ B.isComplexScalar ∧
      QMat2.mul B (QMat2.rot (-1) 0) = QMat2.mul (QMat2.rot (-1) 0) B) := by
  have hall : ∀ B : QMat2, QMat2.mul B (QMat2.rot (-1) 0) = QMat2.mul (QMat2.rot (-1) 0) B := by
    intro B
    rw [nyquist_rot_eq_negId]
    cases B with
    | mk b00 b01 b10 b11 =>
      simp only [QMat2.mul, QMat2.negId, Rat.mul_zero, Rat.zero_mul, Rat.add_zero, Rat.zero_add,
                 Rat.mul_neg, Rat.neg_mul, Rat.mul_one, Rat.one_mul]
  refine ⟨hall, ⟨⟨1, 0, 0, 0⟩, ?_, hall ⟨1, 0, 0, 0⟩⟩⟩
  rintro ⟨h00, _⟩
  exact absurd h00 (by decide)

-- =========================================================================
-- Part 5: Multi-Channel Margin Rescue Law (Stream 2 Law 1C)
-- =========================================================================

/-- **Multi-Channel Nyquist-π Margin Rescue Law (Stream 2 Law 1C)**:
    Given `h` non-Nyquist key-matching channels with weights `w_r`, spurious odd-lag cosines
    `cCol_r`, true even-lag cosines `cTrue_r`, and one adjoined Nyquist-$\pi$ channel of weight
    `wPi`, the total score difference satisfies:
      `scoreTrue - scoreCol = 2 * wPi - ∑_r w_r (cCol_r - cTrue_r)`.
    Hence whenever `∑_r w_r (cCol_r - cTrue_r) < 2 * wPi`, the true even-lag value strictly
    beats EVERY odd-lag collision (`scoreCol < scoreTrue`). -/
theorem nyquist_channel_overcomes_decay {h : Nat} (w cTrue cCol : Fin h → Rat) (wPi : Rat) :
    let scoreTrue := sumFinQ h (fun r => w r * cTrue r) + wPi
    let scoreCol  := sumFinQ h (fun r => w r * cCol r) - wPi
    scoreTrue - scoreCol = 2 * wPi - sumFinQ h (fun r => w r * (cCol r - cTrue r)) ∧
    (sumFinQ h (fun r => w r * (cCol r - cTrue r)) < 2 * wPi → scoreCol < scoreTrue) := by
  dsimp only
  have hsum_diff :
      sumFinQ h (fun r => w r * cTrue r) - sumFinQ h (fun r => w r * cCol r) =
      -sumFinQ h (fun r => w r * (cCol r - cTrue r)) := by
    rw [Rat.sub_eq_add_neg, ← sumFinQ_neg, ← sumFinQ_add, ← sumFinQ_neg]
    apply sumFinQ_congr
    intro r
    rw [rat_mul_sub_np, Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, Rat.add_comm]
  have hmargin :
      (sumFinQ h (fun r => w r * cTrue r) + wPi) - (sumFinQ h (fun r => w r * cCol r) - wPi) =
      2 * wPi - sumFinQ h (fun r => w r * (cCol r - cTrue r)) := by
    let S1 := sumFinQ h (fun r => w r * cTrue r)
    let S2 := sumFinQ h (fun r => w r * cCol r)
    have h1 : (S1 + wPi) - (S2 - wPi) = (S1 - S2) + 2 * wPi := by
      rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg,
          rat_two_eq_np, Rat.add_mul, Rat.one_mul]
      rw [Rat.add_assoc S1 wPi, ← Rat.add_assoc wPi (-S2), Rat.add_comm wPi (-S2),
          Rat.add_assoc (-S2) wPi, ← Rat.add_assoc S1 (-S2)]
    rw [h1, hsum_diff, Rat.add_comm, ← Rat.sub_eq_add_neg]
  refine ⟨hmargin, ?_⟩
  intro hlt
  apply rat_sub_pos_iff_lt_np.1
  rw [hmargin]
  exact rat_sub_pos_iff_lt_np.2 hlt

-- =========================================================================
-- Part 6: Analytical Collision Ceiling A*(2m, V) = (1/m) ∑_{r=0}^{m-1} p^r
-- =========================================================================

/-- Exact rational power `p^r`. -/
def powQ (p : Rat) : Nat → Rat
  | 0 => 1
  | r + 1 => p * powQ p r

/-- Unnormalized geometric sum `S_m(p) = ∑_{r=0}^{m-1} p^r = m · A*(2m, V)`. -/
def geomSumQ (p : Rat) (m : Nat) : Rat :=
  sumNatQ m (fun r => powQ p r)

theorem powQ_pos {p : Rat} (hp : 0 < p) : ∀ r : Nat, 0 < powQ p r
  | 0 => show (0 : Rat) < 1 by decide
  | r + 1 => rat_mul_pos_np hp (powQ_pos hp r)

theorem powQ_lt_one {p : Rat} (hp0 : 0 < p) (hp1 : p < 1) : ∀ r : Nat, 0 < r → powQ p r < 1
  | 0, h => absurd h (by omega)
  | 1, _ => by simp only [powQ, Rat.mul_one]; exact hp1
  | r + 2, _ => by
    have hih : powQ p (r + 1) < 1 := powQ_lt_one hp0 hp1 (r + 1) (by omega)
    have hmul : p * powQ p (r + 1) < p * 1 := rat_mul_lt_mul_of_pos_left_np hp0 hih
    rw [Rat.mul_one] at hmul
    exact rat_lt_trans_np hmul hp1

theorem powQ_strict_anti {p : Rat} (hp0 : 0 < p) (hp1 : p < 1) {r m : Nat} (hrm : r < m) :
    powQ p m < powQ p r := by
  have hmul_pow : ∀ a b : Nat, powQ p (a + b) = powQ p a * powQ p b := by
    intro a b
    induction a with
    | zero => simp [powQ, Rat.one_mul]
    | succ a' ih =>
      rw [Nat.succ_add]
      simp only [powQ, ih, Rat.mul_assoc]
  have hdiff : m = r + (m - r) := by omega
  rw [hdiff, hmul_pow r (m - r)]
  have hlt1 : powQ p (m - r) < 1 := powQ_lt_one hp0 hp1 (m - r) (by omega)
  have hlt := rat_mul_lt_mul_of_pos_left_np (powQ_pos hp0 r) hlt1
  rw [Rat.mul_one] at hlt
  exact hlt

/-- **Exact Closed-Form Geometric Identity for the Collision Ceiling**:
    For EVERY `p ∈ ℚ` and EVERY `m : Nat`, `(1 - p) · ∑_{r=0}^{m-1} p^r = 1 - p^m`. -/
theorem collision_ceiling_geom_identity (p : Rat) : ∀ m : Nat,
    (1 - p) * geomSumQ p m = 1 - powQ p m
  | 0 => by simp [geomSumQ, sumNatQ, powQ, Rat.mul_zero, rat_sub_self_np]
  | m + 1 => by
    unfold geomSumQ
    simp only [sumNatQ]
    rw [Rat.mul_add]
    have hih : (1 - p) * sumNatQ m (fun r => powQ p r) = 1 - powQ p m :=
      collision_ceiling_geom_identity p m
    rw [hih, rat_sub_mul_np, Rat.one_mul]
    change (1 - powQ p m) + (powQ p m - powQ p (m + 1)) = 1 - powQ p (m + 1)
    rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
        Rat.add_assoc, ← Rat.add_assoc (-(powQ p m)) (powQ p m),
        Rat.add_comm (-(powQ p m)) (powQ p m), Rat.add_neg_cancel, Rat.zero_add]

private theorem natCast_succ_rat (n : Nat) : (((n + 1 : Nat) : Int) : Rat) = (((n : Nat) : Int) : Rat) + 1 := by
  have h : ((n + 1 : Nat) : Int) = ((n : Nat) : Int) + 1 := by omega
  rw [h, Rat.intCast_add]
  rfl

/-- **Strict `< 1` Collision Obstruction (`A*(2m, V) < 1` for all `m ≥ 2`)**:
    For EVERY `0 < p < 1` (e.g. `p = 1 - 1/(V-2)` for `V ≥ 4`) and EVERY `m ≥ 2`,
    `geomSumQ p m < m`, proving `A*(2m, V) = geomSumQ p m / m < 1` strictly. -/
theorem collision_ceiling_strictly_lt_one {p : Rat} (hp0 : 0 < p) (hp1 : p < 1) :
    ∀ m : Nat, 2 ≤ m → geomSumQ p m < (((m : Nat) : Int) : Rat)
  | 0, h => absurd h (by omega)
  | 1, h => absurd h (by omega)
  | 2, _ => by
    unfold geomSumQ
    simp only [sumNatQ, powQ, Rat.zero_add, Rat.mul_one]
    change 1 + p < (2 : Rat)
    rw [rat_two_eq_np]
    exact (Rat.add_lt_add_left (c := (1 : Rat))).2 hp1
  | m + 3, _ => by
    have hih := collision_ceiling_strictly_lt_one hp0 hp1 (m + 2) (by omega)
    have hpm : powQ p (m + 2) < 1 := powQ_lt_one hp0 hp1 (m + 2) (by omega)
    unfold geomSumQ
    simp only [sumNatQ]
    rw [natCast_succ_rat (m + 2)]
    exact rat_add_lt_add_np hih hpm

/-- **Strict Monotone Decay of the Collision Ceiling (`A*(2(m+1), V) < A*(2m, V)`)**:
    For EVERY `0 < p < 1` and EVERY `m ≥ 1`,
      `m · geomSumQ p (m + 1) < (m + 1) · geomSumQ p m`
    (equivalently `A*(2(m+1), V) < A*(2m, V)` strictly for all sequence lengths `L = 2m ≥ 2`). -/
theorem collision_ceiling_strictly_decreasing {p : Rat} (hp0 : 0 < p) (hp1 : p < 1)
    (m : Nat) (hm : 1 ≤ m) :
    (((m : Nat) : Int) : Rat) * geomSumQ p (m + 1) <
      (((m + 1 : Nat) : Int) : Rat) * geomSumQ p m := by
  -- Suffices to show `m * p^m < geomSumQ p m` since `(m+1) S_m - m (S_m + p^m) = S_m - m p^m`
  have hsum_gt : ∀ k : Nat, 1 ≤ k → k ≤ m →
      (((k : Nat) : Int) : Rat) * powQ p m < sumNatQ k (fun r => powQ p r) := by
    intro k hk hkm
    induction k with
    | zero => omega
    | succ k' ih =>
      cases k' with
      | zero =>
        simp only [sumNatQ, Rat.zero_add, powQ]
        have h1 : (((1 : Nat) : Int) : Rat) * powQ p m = powQ p m := Rat.one_mul _
        rw [h1]
        exact powQ_lt_one hp0 hp1 m (by omega)
      | succ k'' =>
        have hprev := ih (by omega) (by omega)
        have hstep : powQ p m < powQ p (k'' + 1) := powQ_strict_anti hp0 hp1 (by omega)
        simp only [sumNatQ]
        rw [natCast_succ_rat (k'' + 1), Rat.add_mul, Rat.one_mul]
        exact rat_add_lt_add_np hprev hstep
  have hmain := hsum_gt m hm (Nat.le_refl m)
  unfold geomSumQ
  simp only [sumNatQ]
  rw [Rat.mul_add, natCast_succ_rat m, Rat.add_mul, Rat.one_mul]
  exact (Rat.add_lt_add_left (c := (((m : Nat) : Int) : Rat) * sumNatQ m (fun r => powQ p r))).2 hmain

end P2Laws
