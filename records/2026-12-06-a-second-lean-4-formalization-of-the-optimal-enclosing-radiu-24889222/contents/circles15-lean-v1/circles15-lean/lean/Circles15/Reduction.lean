import Mathlib.Analysis.Complex.Arg
import Mathlib.Data.Fin.Tuple.Sort
import Circles15.AcosBounds

/-!
# Geometric Reduction, Radial Projection, 4-Corner Theorem, and Lemmas 1–4b

This file establishes:
1. `strict_packing_of_lt`: any packing at `r < R_15` rescales to 15 centers in `D(0, r15)` with
   strict pairwise separation `> 2`.
2. `ang`, `minAngle`, `cyclicGap`: polar angle machinery on `ℝ² \ {0}` with telescoping cycle sum
   (`cyclicGap_cycle_sum`) and consecutive chain additivity (`cyclicGap_chain_eq`).
3. Radial Projection Lemmas (`outer_angle_gt_th0`, `inner_outer_angle_ge_psi`,
   `inner_outer_angle_gt_psi`, `inner_inner_angle_ge_Theta`, `inner_inner_angle_gt_Theta`).
4. 4-Corner Theorem (`Theta_ge_corner_min`), monotonicity `psi_mono`, and exact identity
   `psi D15 = th0` (`psi_le_th0`).
5. Analytic & grid elimination Lemmas 1, 2, 3a, 3b, 4a (`8×8`), and 4b (`14×14`).
-/

namespace Circles15

open EuclideanGeometry SquarePacking
open scoped NNReal

/-- A strict 15-point configuration in `D(0, r15)` with pairwise distances strictly `> 2`. -/
def IsStrictPacking15 (p : Fin 15 → ℝ²) : Prop :=
  (∀ i, ‖p i‖ ≤ r15) ∧ (∀ i j, i ≠ j → 2 < ‖p i - p j‖)

lemma strict_packing_of_lt {r : ℝ≥0} (hr : r < least_fifteen_circle_packing_in_circle.answer)
    (hP : Nonempty (Packing 15 UnitCircle (Circle r))) :
    ∃ p : Fin 15 → ℝ², IsStrictPacking15 p := by
  rcases hP with ⟨P⟩
  have ⟨h_rad, h_sep⟩ := packing_to_centers P
  set c : Fin 15 → ℝ² := fun i => P.embeddings i 0
  have hr_lt : (r : ℝ) < 1 + r15 := by
    rw [← answer_coe_eq]; exact_mod_cast hr
  have hr_ge2 : (2 : ℝ) ≤ (r : ℝ) := by
    have h01 : (2 : ℝ) ≤ ‖c 0 - c 1‖ := h_sep 0 1 (by decide)
    have htri : ‖c 0 - c 1‖ ≤ ‖c 0‖ + ‖c 1‖ := norm_sub_le (c 0) (c 1)
    linarith [h_rad 0, h_rad 1]
  have hrm1_pos : 0 < (r : ℝ) - 1 := by linarith
  have hrm1_lt : (r : ℝ) - 1 < r15 := by linarith
  set lam : ℝ := r15 / ((r : ℝ) - 1)
  have hlam_gt1 : 1 < lam := (one_lt_div hrm1_pos).mpr hrm1_lt
  refine ⟨fun i => lam • c i, ?_, ?_⟩
  · intro i
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have hci : ‖c i‖ ≤ (r : ℝ) - 1 := by linarith [h_rad i]
    calc lam * ‖c i‖ ≤ lam * ((r : ℝ) - 1) := mul_le_mul_of_nonneg_left hci (by positivity)
      _ = r15 := div_mul_cancel₀ r15 hrm1_pos.ne'
  · intro i j hij
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity)]
    have h2 : 2 ≤ ‖c i - c j‖ := h_sep i j hij
    nlinarith

/-! ### Polar angles, `minAngle`, and `cyclicGap` -/

noncomputable def toComplex (p : ℝ²) : ℂ := ⟨p 0, p 1⟩

lemma norm_toComplex (p : ℝ²) : ‖toComplex p‖ = ‖p‖ := by
  have h1 : ‖toComplex p‖ ^ 2 = ‖p‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, norm_sq_eq_sum_sq]
    simp [toComplex, sq]
  nlinarith [norm_nonneg (toComplex p), norm_nonneg p]

lemma toComplex_ne_zero_of_ne_zero {p : ℝ²} (hp : p ≠ 0) : toComplex p ≠ 0 := by
  intro h
  have : ‖p‖ = 0 := by rw [← norm_toComplex, h, norm_zero]
  exact hp (norm_eq_zero.mp this)

noncomputable def ang (p : ℝ²) : ℝ :=
  if 0 ≤ (toComplex p).arg then (toComplex p).arg else (toComplex p).arg + 2 * Real.pi

lemma ang_mem (p : ℝ²) : 0 ≤ ang p ∧ ang p < 2 * Real.pi := by
  unfold ang
  have hmem := Complex.arg_mem_Ioc (toComplex p)
  split_ifs with h
  · exact ⟨h, by linarith [hmem.2, Real.pi_pos]⟩
  · push Not at h
    exact ⟨by linarith [hmem.1, Real.pi_pos], by linarith⟩

lemma cos_ang {p : ℝ²} (hp : p ≠ 0) : Real.cos (ang p) = p 0 / ‖p‖ := by
  unfold ang
  have hcos : Real.cos (toComplex p).arg = p 0 / ‖p‖ := by
    rw [← norm_toComplex]; exact Complex.cos_arg (toComplex_ne_zero_of_ne_zero hp)
  split_ifs
  · exact hcos
  · rw [Real.cos_add_two_pi]; exact hcos

lemma sin_ang {p : ℝ²} (_hp : p ≠ 0) : Real.sin (ang p) = p 1 / ‖p‖ := by
  unfold ang
  have hsin : Real.sin (toComplex p).arg = p 1 / ‖p‖ := by
    rw [← norm_toComplex]; exact Complex.sin_arg (toComplex p)
  split_ifs
  · exact hsin
  · rw [Real.sin_add_two_pi]; exact hsin

lemma dot_div_norm_eq_cos {p q : ℝ²} (hp : p ≠ 0) (hq : q ≠ 0) :
    (p 0 * q 0 + p 1 * q 1) / (‖p‖ * ‖q‖) = Real.cos (ang q - ang p) := by
  rw [Real.cos_sub, cos_ang hq, cos_ang hp, sin_ang hq, sin_ang hp]
  have hp0 : ‖p‖ ≠ 0 := norm_ne_zero_iff.mpr hp
  have hq0 : ‖q‖ ≠ 0 := norm_ne_zero_iff.mpr hq
  field_simp [hp0, hq0]

noncomputable def minAngle (p q : ℝ²) : ℝ :=
  Real.arccos (max (-1) (min 1 ((p 0 * q 0 + p 1 * q 1) / (‖p‖ * ‖q‖))))

lemma minAngle_eq_arccos_cos {p q : ℝ²} (hp : p ≠ 0) (hq : q ≠ 0) :
    minAngle p q = Real.arccos (Real.cos (ang q - ang p)) := by
  unfold minAngle
  rw [dot_div_norm_eq_cos hp hq,
    min_eq_right (Real.cos_le_one _), max_eq_right (Real.neg_one_le_cos _)]

lemma arccos_cos_le_of_mem {Δ : ℝ} (h0 : 0 ≤ Δ) (h2 : Δ ≤ 2 * Real.pi) :
    Real.arccos (Real.cos Δ) ≤ Δ := by
  by_cases hpi : Δ ≤ Real.pi
  · rw [Real.arccos_cos h0 hpi]
  · push Not at hpi
    have hcos : Real.cos Δ = Real.cos (2 * Real.pi - Δ) := by
      rw [Real.cos_two_pi_sub]
    rw [hcos, Real.arccos_cos (by linarith) (by linarith)]
    linarith

/-- Positive counterclockwise angular gap between indices `u, v : Fin m` in a sorted angle array. -/
noncomputable def cyclicGap {m : ℕ} (α : Fin m → ℝ) (u v : Fin m) : ℝ :=
  α v - α u + if u < v then 0 else 2 * Real.pi

lemma cyclicGap_mem {m : ℕ} {α : Fin m → ℝ}
    (hmono : Monotone α) (hmem : ∀ i, 0 ≤ α i ∧ α i < 2 * Real.pi) (u v : Fin m) :
    0 ≤ cyclicGap α u v ∧ cyclicGap α u v ≤ 2 * Real.pi := by
  unfold cyclicGap
  split_ifs with h
  · have hle := hmono h.le
    exact ⟨by linarith, by linarith [(hmem u).1, (hmem v).2]⟩
  · push Not at h
    have hle := hmono h
    exact ⟨by linarith [(hmem u).2, (hmem v).1], by linarith⟩

lemma minAngle_le_cyclicGap {m : ℕ} {p : Fin m → ℝ²}
    (hp : ∀ i, p i ≠ 0) (hmono : Monotone (fun i => ang (p i))) (u v : Fin m) :
    minAngle (p u) (p v) ≤ cyclicGap (fun i => ang (p i)) u v := by
  rw [minAngle_eq_arccos_cos (hp u) (hp v)]
  have hcos : Real.cos (ang (p v) - ang (p u)) =
      Real.cos (cyclicGap (fun i => ang (p i)) u v) := by
    unfold cyclicGap
    split_ifs
    · simp
    · rw [Real.cos_add_two_pi]
  rw [hcos]
  have hmem := cyclicGap_mem hmono (fun i => ang_mem (p i)) u v
  exact arccos_cos_le_of_mem hmem.1 hmem.2

/-- Cyclic shift equivalence `s ↦ (s + 1) % L` on `Fin L` (`L > 0`). -/
private def finSuccEquiv {L : ℕ} (hL : 0 < L) : Fin L ≃ Fin L where
  toFun := fun s => ⟨(s.val + 1) % L, Nat.mod_lt _ hL⟩
  invFun := fun s => ⟨(s.val + L - 1) % L, Nat.mod_lt _ hL⟩
  left_inv := fun s => Fin.ext (by
    dsimp only
    have hs := s.isLt
    by_cases h1 : s.val + 1 < L
    · rw [Nat.mod_eq_of_lt h1]
      have ha : s.val + 1 + L - 1 = s.val + L := by omega
      rw [ha, Nat.add_mod_right, Nat.mod_eq_of_lt hs]
    · have heq : s.val + 1 = L := by omega
      rw [heq, Nat.mod_self]
      have ha : 0 + L - 1 = s.val := by omega
      rw [ha, Nat.mod_eq_of_lt hs])
  right_inv := fun s => Fin.ext (by
    dsimp only
    have hs := s.isLt
    by_cases h0 : s.val = 0
    · rw [h0]
      have h1 : 0 + L - 1 < L := by omega
      rw [Nat.mod_eq_of_lt h1]
      have h2 : 0 + L - 1 + 1 = L := by omega
      rw [h2, Nat.mod_self]
    · have h1 : s.val + L - 1 = (s.val - 1) + L := by omega
      have hlt : s.val - 1 < L := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
      have h2 : s.val - 1 + 1 = s.val := by omega
      rw [h2, Nat.mod_eq_of_lt hs])

/-- Exact telescoping sum around any cycle `cyc : Fin L → Fin m`. -/
lemma cyclicGap_cycle_sum {m L : ℕ} (hL : 0 < L) (α : Fin m → ℝ) (cyc : Fin L → Fin m) :
    (∑ s : Fin L, cyclicGap α (cyc s) (cyc ⟨(s.val + 1) % L, Nat.mod_lt _ hL⟩)) =
    2 * Real.pi * (∑ s : Fin L, if cyc s < cyc ⟨(s.val + 1) % L, Nat.mod_lt _ hL⟩ then (0 : ℝ) else 1) := by
  let succFin := finSuccEquiv hL
  have hshift : (∑ s : Fin L, α (cyc (succFin s))) = ∑ s : Fin L, α (cyc s) :=
    Equiv.sum_comp succFin (fun s => α (cyc s))
  have h1 : (∑ s : Fin L, cyclicGap α (cyc s) (cyc (succFin s))) =
      (∑ s : Fin L, (α (cyc (succFin s)) - α (cyc s))) +
      ∑ s : Fin L, (if cyc s < cyc (succFin s) then (0 : ℝ) else 2 * Real.pi) := by
    simp only [cyclicGap, Finset.sum_add_distrib]
  have h2 : (∑ s : Fin L, (α (cyc (succFin s)) - α (cyc s))) = 0 := by
    rw [Finset.sum_sub_distrib, hshift, sub_self]
  have h3 : (∑ s : Fin L, (if cyc s < cyc (succFin s) then (0 : ℝ) else 2 * Real.pi)) =
      2 * Real.pi * ∑ s : Fin L, (if cyc s < cyc (succFin s) then (0 : ℝ) else 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    split_ifs <;> ring
  change (∑ s : Fin L, cyclicGap α (cyc s) (cyc (succFin s))) =
    2 * Real.pi * ∑ s : Fin L, (if cyc s < cyc (succFin s) then (0 : ℝ) else 1)
  linarith

/-- Consecutive sum around the entire `Fin m` (`m ≥ 1`) equals `2 * π`. -/
lemma cyclicGap_full_sum {m : ℕ} (hm : 0 < m) (α : Fin m → ℝ) :
    (∑ s : Fin m, cyclicGap α s ⟨(s.val + 1) % m, Nat.mod_lt _ hm⟩) = 2 * Real.pi := by
  have h := cyclicGap_cycle_sum hm α id
  have hcnt : (∑ s : Fin m, if s < (⟨(s.val + 1) % m, Nat.mod_lt _ hm⟩ : Fin m) then (0 : ℝ) else 1) = 1 := by
    let last : Fin m := ⟨m - 1, by omega⟩
    rw [Finset.sum_eq_single last]
    · have hnot : ¬ (last < ⟨(last.val + 1) % m, Nat.mod_lt _ hm⟩) := by
        simp only [Fin.lt_def, last]
        have : m - 1 + 1 = m := by omega
        rw [this, Nat.mod_self]; omega
      simp [hnot]
    · intro s _ hne
      have hlt : s < ⟨(s.val + 1) % m, Nat.mod_lt _ hm⟩ := by
        simp only [Fin.lt_def]
        have : s.val ≠ m - 1 := fun heq => hne (Fin.ext heq)
        have h1 : s.val + 1 < m := by omega
        rw [Nat.mod_eq_of_lt h1]; omega
      simp [hlt]
    · intro hmem; exact absurd (Finset.mem_univ last) hmem
  simpa [hcnt] using h

/-- Additivity of `cyclicGap` along a strictly increasing step chain of length `cnt` on a cyclic
    strictly monotone index array `pos : Fin k → Fin m` (`iu ≠ iv`). -/
lemma cyclicGap_chain_eq {m k : ℕ} (hk : 0 < k) (α : Fin m → ℝ)
    (pos : Fin k → Fin m) (hpos : StrictMono pos)
    (iu iv : Fin k) (hne : iu ≠ iv) :
    let cnt := (iv.val + k - iu.val) % k
    (∑ r : Fin cnt,
      cyclicGap α (pos ⟨(iu.val + r.val) % k, Nat.mod_lt _ hk⟩)
                  (pos ⟨(iu.val + r.val + 1) % k, Nat.mod_lt _ hk⟩)) =
    cyclicGap α (pos iu) (pos iv) := by
  intro cnt
  have hiu := iu.isLt
  have hiv := iv.isLt
  have hcnt_pos : 0 < cnt := by
    have : iu.val ≠ iv.val := fun h => hne (Fin.ext h)
    by_cases hlt : iu.val < iv.val
    · have h1 : iv.val + k - iu.val = (iv.val - iu.val) + k := by omega
      dsimp [cnt]; rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
    · dsimp [cnt]; rw [Nat.mod_eq_of_lt (by omega)]; omega
  have hcnt_lt : cnt < k := Nat.mod_lt _ hk
  -- Telescoping the α part:
  have hα_end : (iu.val + cnt) % k = iv.val := by
    by_cases hlt : iu.val < iv.val
    · have hc : cnt = iv.val - iu.val := by
        dsimp [cnt]
        have : iv.val + k - iu.val = (iv.val - iu.val) + k := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hc, show iu.val + (iv.val - iu.val) = iv.val by omega, Nat.mod_eq_of_lt hiv]
    · have hc : cnt = iv.val + k - iu.val := by
        dsimp [cnt]; exact Nat.mod_eq_of_lt (by omega)
      rw [hc, show iu.val + (iv.val + k - iu.val) = iv.val + k by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hiv]
  -- Prove by induction on `n ≤ cnt` the partial sum of `cyclicGap`s from `iu`:
  suffices hind : ∀ n : ℕ, n ≤ cnt →
      (∑ r : Fin n,
        cyclicGap α (pos ⟨(iu.val + r.val) % k, Nat.mod_lt _ hk⟩)
                    (pos ⟨(iu.val + r.val + 1) % k, Nat.mod_lt _ hk⟩)) =
      α (pos ⟨(iu.val + n) % k, Nat.mod_lt _ hk⟩) - α (pos iu) +
      (if iu.val + n < k then 0 else 2 * Real.pi) by
    have hfull := hind cnt le_rfl
    have hidx : (⟨(iu.val + cnt) % k, Nat.mod_lt _ hk⟩ : Fin k) = iv := Fin.ext hα_end
    rw [hidx] at hfull
    rw [hfull]
    unfold cyclicGap
    congr 1
    by_cases hlt : iu < iv
    · have hltv : iu.val < iv.val := hlt
      have hc : cnt = iv.val - iu.val := by
        dsimp [cnt]
        have : iv.val + k - iu.val = (iv.val - iu.val) + k := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hsum_lt : iu.val + cnt < k := by omega
      have hpos_lt : pos iu < pos iv := hpos hlt
      simp [hsum_lt, hpos_lt]
    · have hgtv : iv.val < iu.val := by
        have : iu.val ≠ iv.val := fun h => hne (Fin.ext h)
        have : ¬ iu.val < iv.val := hlt
        omega
      have hc : cnt = iv.val + k - iu.val := by
        dsimp [cnt]; exact Nat.mod_eq_of_lt (by omega)
      have hsum_ge : ¬ (iu.val + cnt < k) := by omega
      have hpos_not_lt : ¬ (pos iu < pos iv) := by
        intro hlt2; exact hlt (hpos.lt_iff_lt.mp hlt2)
      simp [hsum_ge, hpos_not_lt]
  intro n hn
  induction n with
  | zero =>
    have h0 : (⟨iu.val % k, Nat.mod_lt _ hk⟩ : Fin k) = iu := Fin.ext (Nat.mod_eq_of_lt hiu)
    simp [hiu, h0]
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih (by omega)]
    unfold cyclicGap
    have hassoc : iu.val + (m + 1) = iu.val + m + 1 := by omega
    rw [hassoc]
    have hwrap_iff :
        (pos ⟨(iu.val + m) % k, Nat.mod_lt _ hk⟩ < pos ⟨(iu.val + m + 1) % k, Nat.mod_lt _ hk⟩) ↔
        ((iu.val + m) % k < (iu.val + m + 1) % k) := hpos.lt_iff_lt
    have hm_lt : m < k := by omega
    have hbound : iu.val + m + 1 < 2 * k := by omega
    by_cases h1 : iu.val + m + 1 < k
    · have h0 : iu.val + m < k := by omega
      have hlt_mod : (iu.val + m) % k < (iu.val + m + 1) % k := by
        rw [Nat.mod_eq_of_lt h0, Nat.mod_eq_of_lt h1]; omega
      have hlt_pos : pos ⟨(iu.val + m) % k, Nat.mod_lt _ hk⟩ <
          pos ⟨(iu.val + m + 1) % k, Nat.mod_lt _ hk⟩ := hwrap_iff.mpr hlt_mod
      simp only [h0, h1, hlt_pos, ↓reduceIte]
      ring
    · by_cases h0 : iu.val + m < k
      · have heq : iu.val + m + 1 = k := by omega
        have hnot_mod : ¬ ((iu.val + m) % k < (iu.val + m + 1) % k) := by
          rw [Nat.mod_eq_of_lt h0, heq, Nat.mod_self]; omega
        have hnot_pos : ¬ (pos ⟨(iu.val + m) % k, Nat.mod_lt _ hk⟩ <
            pos ⟨(iu.val + m + 1) % k, Nat.mod_lt _ hk⟩) := fun h => hnot_mod (hwrap_iff.mp h)
        simp only [h0, h1, hnot_pos, ↓reduceIte]
        ring
      · have hmod1 : (iu.val + m) % k = iu.val + m - k := by
          have ha : iu.val + m = (iu.val + m - k) + k := by omega
          have hlt : iu.val + m - k < k := by omega
          rw [ha, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]; omega
        have hmod2 : (iu.val + m + 1) % k = iu.val + m + 1 - k := by
          have ha : iu.val + m + 1 = (iu.val + m + 1 - k) + k := by omega
          have hlt : iu.val + m + 1 - k < k := by omega
          rw [ha, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]; omega
        have hlt_mod : (iu.val + m) % k < (iu.val + m + 1) % k := by rw [hmod1, hmod2]; omega
        have hlt_pos : pos ⟨(iu.val + m) % k, Nat.mod_lt _ hk⟩ <
            pos ⟨(iu.val + m + 1) % k, Nat.mod_lt _ hk⟩ := hwrap_iff.mpr hlt_mod
        simp only [h0, h1, hlt_pos, ↓reduceIte]
        ring

/-! ### 5-Line Radial Projection Lemmas -/

lemma inner_inner_sum_gt_two {p q : ℝ²} (hsep : 2 < ‖p - q‖) : 2 < ‖p‖ + ‖q‖ := by
  have htri : ‖p - q‖ ≤ ‖p‖ + ‖q‖ := norm_sub_le p q
  linarith

private lemma dot_lt_cosTheta {p q : ℝ²} (hp : p ≠ 0) (hq : q ≠ 0) (hsep : 2 < ‖p - q‖) :
    (p 0 * q 0 + p 1 * q 1) / (‖p‖ * ‖q‖) < cosTheta ‖p‖ ‖q‖ := by
  have hp0 : 0 < ‖p‖ := norm_pos_iff.mpr hp
  have hq0 : 0 < ‖q‖ := norm_pos_iff.mpr hq
  have hsq : 4 < ‖p - q‖ ^ 2 := by nlinarith
  have hexp : ‖p - q‖ ^ 2 = ‖p‖ ^ 2 + ‖q‖ ^ 2 - 2 * (p 0 * q 0 + p 1 * q 1) := by
    rw [norm_sq_eq_sum_sq, norm_sq_eq_sum_sq, norm_sq_eq_sum_sq]
    simp only [PiLp.sub_apply]
    ring
  unfold cosTheta
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_pos hp0 hq0]

lemma outer_angle_gt_th0 {p q : ℝ²}
    (hpa : D15 ≤ ‖p‖) (hpb : ‖p‖ ≤ r15)
    (hqa : D15 ≤ ‖q‖) (hqb : ‖q‖ ≤ r15)
    (hsep : 2 < ‖p - q‖) : th0 < minAngle p q := by
  have hp : p ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le D15_pos hpa)
  have hq : q ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le D15_pos hqa)
  have hp0 : 0 < ‖p‖ := norm_pos_iff.mpr hp
  have hq0 : 0 < ‖q‖ := norm_pos_iff.mpr hq
  set a := ‖p‖
  set b := ‖q‖
  set u := r15 - a
  set v := r15 - b
  have hu0 : 0 ≤ u := by linarith
  have hv0 : 0 ≤ v := by linarith
  have hu1 : u ≤ 4 / r15 := by unfold D15 at hpa; linarith
  have hv1 : v ≤ 4 / r15 := by unfold D15 at hqa; linarith
  have hr2 : 2 < r15 ^ 2 := by nlinarith [r15_gt]
  have hcos_le : cosTheta a b ≤ 1 - 2 / r15 ^ 2 := by
    unfold cosTheta
    have hnum_nn : 0 ≤ 4 * (1 - a * b / r15 ^ 2) - (b - a) ^ 2 := by
      have hid : 4 * (1 - a * b / r15 ^ 2) - (b - a) ^ 2 =
          u * (4 / r15 - u) + v * (4 / r15 - v) + 2 * u * v * (1 - 2 / r15 ^ 2) := by
        simp only [u, v]
        field_simp [r15_pos.ne']
        ring
      rw [hid]
      have h1 : 0 ≤ u * (4 / r15 - u) := mul_nonneg hu0 (by linarith)
      have h2 : 0 ≤ v * (4 / r15 - v) := mul_nonneg hv0 (by linarith)
      have h3 : 0 ≤ 1 - 2 / r15 ^ 2 := by
        have : 2 / r15 ^ 2 < 1 := (div_lt_one (sq_pos_of_pos r15_pos)).mpr hr2
        linarith
      have h4 : 0 ≤ 2 * u * v * (1 - 2 / r15 ^ 2) := by positivity
      linarith
    have hdiff : (1 - 2 / r15 ^ 2) - (a ^ 2 + b ^ 2 - 4) / (2 * a * b) =
        (4 * (1 - a * b / r15 ^ 2) - (b - a) ^ 2) / (2 * a * b) := by
      field_simp [hp0.ne', hq0.ne', r15_pos.ne']; ring
    have hdiv_nn : 0 ≤ (4 * (1 - a * b / r15 ^ 2) - (b - a) ^ 2) / (2 * a * b) :=
      div_nonneg hnum_nn (by positivity)
    linarith
  have hdot_lt : (p 0 * q 0 + p 1 * q 1) / (a * b) < 1 - 2 / r15 ^ 2 :=
    lt_of_lt_of_le (dot_lt_cosTheta hp hq hsep) hcos_le
  have hdot_ge : -1 ≤ (p 0 * q 0 + p 1 * q 1) / (a * b) := by
    rw [dot_div_norm_eq_cos hp hq]; exact Real.neg_one_le_cos _
  have hdot_le : (p 0 * q 0 + p 1 * q 1) / (a * b) ≤ 1 := by
    rw [dot_div_norm_eq_cos hp hq]; exact Real.cos_le_one _
  have h1m_le : 1 - 2 / r15 ^ 2 ≤ 1 := by
    have : 0 ≤ 2 / r15 ^ 2 := div_nonneg (by norm_num) (sq_nonneg r15)
    linarith
  unfold minAngle th0
  rw [min_eq_right hdot_le, max_eq_right hdot_ge]
  exact Real.arccos_lt_arccos hdot_ge hdot_lt h1m_le

lemma cosTheta_le_cosPsi {a b : ℝ} (ha0 : 0 < a) (haD : a < D15)
    (hbD : D15 ≤ b) (hbr : b ≤ r15) :
    cosTheta a b ≤ cosPsi a := by
  unfold cosTheta cosPsi
  have hb0 : 0 < b := lt_of_lt_of_le D15_pos hbD
  have hdiff : (a ^ 2 + r15 ^ 2 - 4) / (2 * a * r15) - (a ^ 2 + b ^ 2 - 4) / (2 * a * b) =
      (r15 - b) * (b * r15 + 4 - a ^ 2) / (2 * a * b * r15) := by
    field_simp [ha0.ne', hb0.ne', r15_pos.ne']; ring
  have hD_mul : D15 * r15 = r15 ^ 2 - 4 := by
    unfold D15; field_simp [r15_pos.ne']
  have hfac : 0 ≤ b * r15 + 4 - a ^ 2 := by
    have h1 : D15 * r15 ≤ b * r15 := mul_le_mul_of_nonneg_right hbD r15_pos.le
    have h2 : a ^ 2 < r15 ^ 2 := by
      have : D15 < r15 := by linarith [D15_lt, r15_gt]
      nlinarith
    linarith
  have hnum_nn : 0 ≤ (r15 - b) * (b * r15 + 4 - a ^ 2) := mul_nonneg (by linarith) hfac
  have hdiv_nn : 0 ≤ (r15 - b) * (b * r15 + 4 - a ^ 2) / (2 * a * b * r15) :=
    div_nonneg hnum_nn (mul_pos (mul_pos (mul_pos (by norm_num) ha0) hb0) r15_pos).le
  linarith

lemma inner_outer_angle_ge_psi {p q : ℝ²}
    (hp0 : 0 < ‖p‖) (hpD : ‖p‖ < D15)
    (hqD : D15 ≤ ‖q‖) (hqr : ‖q‖ ≤ r15)
    (hsep : 2 < ‖p - q‖) : psi ‖p‖ ≤ minAngle p q := by
  have hp : p ≠ 0 := norm_pos_iff.mp hp0
  have hq : q ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le D15_pos hqD)
  have hdot_lt : (p 0 * q 0 + p 1 * q 1) / (‖p‖ * ‖q‖) < cosPsi ‖p‖ :=
    lt_of_lt_of_le (dot_lt_cosTheta hp hq hsep) (cosTheta_le_cosPsi hp0 hpD hqD hqr)
  have hdot_ge : -1 ≤ (p 0 * q 0 + p 1 * q 1) / (‖p‖ * ‖q‖) := by
    rw [dot_div_norm_eq_cos hp hq]; exact Real.neg_one_le_cos _
  have hdot_le : (p 0 * q 0 + p 1 * q 1) / (‖p‖ * ‖q‖) ≤ 1 := by
    rw [dot_div_norm_eq_cos hp hq]; exact Real.cos_le_one _
  unfold minAngle psi
  rw [min_eq_right hdot_le, max_eq_right hdot_ge]
  apply Real.arccos_le_arccos
  have hmin_le : (p 0 * q 0 + p 1 * q 1) / (‖p‖ * ‖q‖) ≤ min 1 (cosPsi ‖p‖) :=
    le_min hdot_le hdot_lt.le
  exact hmin_le.trans (le_max_right _ _)

lemma inner_outer_angle_gt_psi {p q : ℝ²}
    (hp_amin : r15 - 2 < ‖p‖) (hpD : ‖p‖ < D15)
    (hqD : D15 ≤ ‖q‖) (hqr : ‖q‖ ≤ r15)
    (hsep : 2 < ‖p - q‖) : psi ‖p‖ < minAngle p q := by
  have hp0 : 0 < ‖p‖ := by linarith [r15_gt]
  have hp : p ≠ 0 := norm_pos_iff.mp hp0
  have hq : q ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le D15_pos hqD)
  have hdot_lt : (p 0 * q 0 + p 1 * q 1) / (‖p‖ * ‖q‖) < cosPsi ‖p‖ :=
    lt_of_lt_of_le (dot_lt_cosTheta hp hq hsep) (cosTheta_le_cosPsi hp0 hpD hqD hqr)
  have hdot_ge : -1 ≤ (p 0 * q 0 + p 1 * q 1) / (‖p‖ * ‖q‖) := by
    rw [dot_div_norm_eq_cos hp hq]; exact Real.neg_one_le_cos _
  have hdot_le : (p 0 * q 0 + p 1 * q 1) / (‖p‖ * ‖q‖) ≤ 1 := by
    rw [dot_div_norm_eq_cos hp hq]; exact Real.cos_le_one _
  have hpsi_lt1 : cosPsi ‖p‖ < 1 := by
    unfold cosPsi
    rw [div_lt_one (mul_pos (mul_pos (by norm_num) hp0) r15_pos)]
    have hr_gt : ‖p‖ < r15 := by linarith [D15_lt, r15_gt]
    nlinarith
  have hpsi_gt_neg1 : -1 < cosPsi ‖p‖ := by linarith
  unfold minAngle psi
  rw [min_eq_right hdot_le, max_eq_right hdot_ge,
      min_eq_right hpsi_lt1.le, max_eq_right hpsi_gt_neg1.le]
  exact Real.arccos_lt_arccos hdot_ge hdot_lt hpsi_lt1.le

lemma inner_inner_angle_ge_Theta {p q : ℝ²} (hp0 : 0 < ‖p‖) (hq0 : 0 < ‖q‖)
    (hsep : 2 < ‖p - q‖) : Theta ‖p‖ ‖q‖ ≤ minAngle p q := by
  have hp : p ≠ 0 := norm_pos_iff.mp hp0
  have hq : q ≠ 0 := norm_pos_iff.mp hq0
  have hdot_lt := dot_lt_cosTheta hp hq hsep
  have hdot_ge : -1 ≤ (p 0 * q 0 + p 1 * q 1) / (‖p‖ * ‖q‖) := by
    rw [dot_div_norm_eq_cos hp hq]; exact Real.neg_one_le_cos _
  have hdot_le : (p 0 * q 0 + p 1 * q 1) / (‖p‖ * ‖q‖) ≤ 1 := by
    rw [dot_div_norm_eq_cos hp hq]; exact Real.cos_le_one _
  unfold minAngle Theta
  rw [min_eq_right hdot_le, max_eq_right hdot_ge]
  apply Real.arccos_le_arccos
  exact (le_min hdot_le hdot_lt.le).trans (le_max_right _ _)

lemma inner_inner_angle_gt_Theta {p q : ℝ²} (hp0 : 0 < ‖p‖) (hq0 : 0 < ‖q‖)
    (hdiff : |‖p‖ - ‖q‖| < 2) (hsep : 2 < ‖p - q‖) : Theta ‖p‖ ‖q‖ < minAngle p q := by
  have hp : p ≠ 0 := norm_pos_iff.mp hp0
  have hq : q ≠ 0 := norm_pos_iff.mp hq0
  have hdot_lt := dot_lt_cosTheta hp hq hsep
  have hdot_ge : -1 ≤ (p 0 * q 0 + p 1 * q 1) / (‖p‖ * ‖q‖) := by
    rw [dot_div_norm_eq_cos hp hq]; exact Real.neg_one_le_cos _
  have hdot_le : (p 0 * q 0 + p 1 * q 1) / (‖p‖ * ‖q‖) ≤ 1 := by
    rw [dot_div_norm_eq_cos hp hq]; exact Real.cos_le_one _
  have hcos_lt1 : cosTheta ‖p‖ ‖q‖ < 1 := by
    unfold cosTheta
    rw [div_lt_one (by positivity)]
    have hsq : (‖p‖ - ‖q‖) ^ 2 < 4 := by
      have habs := abs_lt.mp hdiff
      nlinarith
    nlinarith
  have hcos_gt_neg1 : -1 < cosTheta ‖p‖ ‖q‖ := by linarith
  unfold minAngle Theta
  rw [min_eq_right hdot_le, max_eq_right hdot_ge,
      min_eq_right hcos_lt1.le, max_eq_right hcos_gt_neg1.le]
  exact Real.arccos_lt_arccos hdot_ge hdot_lt hcos_lt1.le

/-! ### 4-Corner Theorem, `psi_mono`, and `psi_le_th0` -/

private lemma cosTheta_le_max_endpoints {a0 a a1 b : ℝ}
    (ha0 : 0 < a0) (h1 : a0 ≤ a) (h2 : a ≤ a1) (hb : 0 < b) :
    cosTheta a b ≤ max (cosTheta a0 b) (cosTheta a1 b) := by
  have ha : 0 < a := lt_of_lt_of_le ha0 h1
  have ha1 : 0 < a1 := lt_of_lt_of_le ha h2
  by_cases hb2 : b ^ 2 ≤ 4
  · -- Strictly increasing in a: cosTheta a b ≤ cosTheta a1 b
    refine le_trans ?_ (le_max_right _ _)
    unfold cosTheta
    have hdiff : (a1 ^ 2 + b ^ 2 - 4) / (2 * a1 * b) - (a ^ 2 + b ^ 2 - 4) / (2 * a * b) =
        (a1 - a) * (a * a1 + 4 - b ^ 2) / (2 * b * a * a1) := by
      field_simp [ha.ne', ha1.ne', hb.ne']; ring
    have hnn : 0 ≤ (a1 - a) * (a * a1 + 4 - b ^ 2) / (2 * b * a * a1) :=
      div_nonneg (mul_nonneg (by linarith) (by nlinarith)) (by positivity)
    linarith
  · -- Convex in a: (a1 - a0) * cosTheta a b ≤ (a1 - a) * cosTheta a0 b + (a - a0) * cosTheta a1 b
    push Not at hb2
    by_cases heq : a0 = a1
    · have : a = a0 := by linarith
      rw [this]; exact le_max_left _ _
    · have hspan : 0 < a1 - a0 := lt_of_le_of_ne (by linarith) (by intro h; exact heq (by linarith))
      have hconv : (a1 - a) * cosTheta a0 b + (a - a0) * cosTheta a1 b - (a1 - a0) * cosTheta a b =
          (b ^ 2 - 4) * (a1 - a) * (a - a0) * (a1 - a0) / (2 * b * a * a0 * a1) := by
        unfold cosTheta
        field_simp [ha0.ne', ha.ne', ha1.ne', hb.ne']; ring
      have hnn : 0 ≤ (b ^ 2 - 4) * (a1 - a) * (a - a0) * (a1 - a0) / (2 * b * a * a0 * a1) :=
        div_nonneg (by
          have hA : 0 ≤ (b ^ 2 - 4) * (a1 - a) := mul_nonneg (by linarith) (by linarith)
          have hB : 0 ≤ (a - a0) * (a1 - a0) := mul_nonneg (by linarith) hspan.le
          nlinarith) (by positivity)
      set M := max (cosTheta a0 b) (cosTheta a1 b)
      have hM : (a1 - a) * cosTheta a0 b + (a - a0) * cosTheta a1 b ≤ (a1 - a0) * M := by
        have hM0 : cosTheta a0 b ≤ M := le_max_left _ _
        have hM1 : cosTheta a1 b ≤ M := le_max_right _ _
        nlinarith
      nlinarith

lemma cosTheta_symm (a b : ℝ) : cosTheta a b = cosTheta b a := by
  unfold cosTheta; ring

lemma Theta_ge_corner_min {a0 a a1 b0 b b1 : ℝ}
    (ha0 : 0 < a0) (ha1 : a0 ≤ a) (ha2 : a ≤ a1)
    (hb0 : 0 < b0) (hb1 : b0 ≤ b) (hb2 : b ≤ b1) :
    min (min (Theta a0 b0) (Theta a0 b1)) (min (Theta a1 b0) (Theta a1 b1)) ≤ Theta a b := by
  have ha : 0 < a := lt_of_lt_of_le ha0 ha1
  have ha1p : 0 < a1 := lt_of_lt_of_le ha ha2
  have hb : 0 < b := lt_of_lt_of_le hb0 hb1
  have h1 : cosTheta a b ≤ max (cosTheta a0 b) (cosTheta a1 b) :=
    cosTheta_le_max_endpoints ha0 ha1 ha2 hb
  have h2 : cosTheta a0 b ≤ max (cosTheta a0 b0) (cosTheta a0 b1) := by
    rw [cosTheta_symm a0 b, cosTheta_symm a0 b0, cosTheta_symm a0 b1]
    exact cosTheta_le_max_endpoints hb0 hb1 hb2 ha0
  have h3 : cosTheta a1 b ≤ max (cosTheta a1 b0) (cosTheta a1 b1) := by
    rw [cosTheta_symm a1 b, cosTheta_symm a1 b0, cosTheta_symm a1 b1]
    exact cosTheta_le_max_endpoints hb0 hb1 hb2 ha1p
  have hmax : cosTheta a b ≤
      max (max (cosTheta a0 b0) (cosTheta a0 b1)) (max (cosTheta a1 b0) (cosTheta a1 b1)) :=
    h1.trans (max_le (h2.trans (le_max_left _ _)) (h3.trans (le_max_right _ _)))
  -- Use antitone of x ↦ arccos (max (-1) (min 1 x)):
  have hanti : ∀ x y : ℝ, x ≤ y →
      Real.arccos (max (-1) (min 1 y)) ≤ Real.arccos (max (-1) (min 1 x)) := fun x y hxy =>
    Real.arccos_le_arccos (max_le_max_left (-1) (min_le_min_left 1 hxy))
  rcases max_choice (max (cosTheta a0 b0) (cosTheta a0 b1)) (max (cosTheta a1 b0) (cosTheta a1 b1))
      with hL | hR
  · rw [hL] at hmax
    rcases max_choice (cosTheta a0 b0) (cosTheta a0 b1) with h00 | h01
    · rw [h00] at hmax
      exact ((min_le_left _ _).trans (min_le_left _ _)).trans (hanti _ _ hmax)
    · rw [h01] at hmax
      exact ((min_le_left _ _).trans (min_le_right _ _)).trans (hanti _ _ hmax)
  · rw [hR] at hmax
    rcases max_choice (cosTheta a1 b0) (cosTheta a1 b1) with h10 | h11
    · rw [h10] at hmax
      exact ((min_le_right _ _).trans (min_le_left _ _)).trans (hanti _ _ hmax)
    · rw [h11] at hmax
      exact ((min_le_right _ _).trans (min_le_right _ _)).trans (hanti _ _ hmax)

lemma psi_mono {a0 a1 : ℝ} (ha0 : 0 < a0) (hle : a0 ≤ a1) (ha1 : a1 ≤ (156332 : ℝ) / 65536) :
    psi a0 ≤ psi a1 := by
  have ha1p : 0 < a1 := lt_of_lt_of_le ha0 hle
  have hcos : cosPsi a1 ≤ cosPsi a0 := by
    unfold cosPsi
    have hdiff : (a0 ^ 2 + r15 ^ 2 - 4) / (2 * a0 * r15) - (a1 ^ 2 + r15 ^ 2 - 4) / (2 * a1 * r15) =
        (a1 - a0) * (r15 ^ 2 - 4 - a0 * a1) / (2 * r15 * a0 * a1) := by
      field_simp [ha0.ne', ha1p.ne', r15_pos.ne']; ring
    have hprod : a0 * a1 ≤ ((156332 : ℝ) / 65536) ^ 2 := by nlinarith
    have hfac : 0 ≤ r15 ^ 2 - 4 - a0 * a1 := by linarith [grid_d15_sq_lt]
    have hnn : 0 ≤ (a1 - a0) * (r15 ^ 2 - 4 - a0 * a1) / (2 * r15 * a0 * a1) :=
      div_nonneg (mul_nonneg (by linarith) hfac)
        (mul_pos (mul_pos (mul_pos (by norm_num) r15_pos) ha0) ha1p).le
    linarith
  unfold psi
  exact Real.arccos_le_arccos (max_le_max_left (-1) (min_le_min_left 1 hcos))

lemma psi_D15_eq_th0 : psi D15 = th0 := by
  unfold psi th0 cosPsi
  have hD_mul : D15 * r15 = r15 ^ 2 - 4 := by unfold D15; field_simp [r15_pos.ne']
  have heq : (D15 ^ 2 + r15 ^ 2 - 4) / (2 * D15 * r15) = 1 - 2 / r15 ^ 2 := by
    have hnum : D15 ^ 2 + r15 ^ 2 - 4 = D15 * (D15 + r15) := by linarith
    rw [hnum]
    have hDne : D15 ≠ 0 := D15_pos.ne'
    have hrne : r15 ≠ 0 := r15_pos.ne'
    calc D15 * (D15 + r15) / (2 * D15 * r15)
        = (D15 + r15) / (2 * r15) := by field_simp [hDne, hrne]
      _ = (r15 - 4 / r15 + r15) / (2 * r15) := by rfl
      _ = 1 - 2 / r15 ^ 2 := by field_simp [hrne]; ring
  rw [heq]
  have hge : -1 ≤ 1 - 2 / r15 ^ 2 := by
    have : 2 / r15 ^ 2 < 1 := (div_lt_one (sq_pos_of_pos r15_pos)).mpr (by nlinarith [r15_gt])
    linarith
  have hle : 1 - 2 / r15 ^ 2 ≤ 1 := by
    have : 0 ≤ 2 / r15 ^ 2 := div_nonneg (by norm_num) (sq_nonneg r15)
    linarith
  rw [min_eq_right hle, max_eq_right hge]

lemma psi_le_th0 {a : ℝ} (ha0 : 0 < a) (haD : a ≤ D15) : psi a ≤ th0 := by
  rw [← psi_D15_eq_th0]
  exact psi_mono ha0 haD D15_lt_grid.le

/-! ### Helper: sorting a `Finset (Fin 15)` of nonzero points by polar angle `ang` -/

lemma sort_finset_by_ang (p : Fin 15 → ℝ²) (S : Finset (Fin 15)) :
    ∃ f : Fin S.card ↪ Fin 15, (∀ k, f k ∈ S) ∧ Monotone (fun k => ang (p (f k))) := by
  let e : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let base : Fin S.card → Fin 15 := fun k => (e k).val
  let σ := Tuple.sort (fun k => ang (p (base k)))
  refine ⟨⟨fun k => base (σ k), fun k₁ k₂ h => ?_⟩, fun k => (e (σ k)).property,
    Tuple.monotone_sort (fun k => ang (p (base k)))⟩
  exact σ.injective (e.injective (Subtype.ext h))

/-! ### Elementary & Grid Elimination Lemmas 1, 2, 3a, 3b, 4a, 4b -/

/-- Lemma 1: At most 10 outer points (`‖p i‖ ≥ D15`) in any strict 15-circle packing. -/
lemma lemma1_outer_le_ten {p : Fin 15 → ℝ²} (hp : IsStrictPacking15 p) :
    (Finset.univ.filter (fun i : Fin 15 => D15 ≤ ‖p i‖)).card ≤ 10 := by
  by_contra hgt
  push Not at hgt
  set O := Finset.univ.filter (fun i : Fin 15 => D15 ≤ ‖p i‖)
  obtain ⟨f, hf_mem, hf_mono⟩ := sort_finset_by_ang p O
  have hcard : 0 < O.card := by omega
  have hnz : ∀ k : Fin O.card, p (f k) ≠ 0 := fun k => by
    have hD : D15 ≤ ‖p (f k)‖ := (Finset.mem_filter.mp (hf_mem k)).2
    exact norm_pos_iff.mp (lt_of_lt_of_le D15_pos hD)
  have hsum_eq := cyclicGap_full_sum hcard (fun k => ang (p (f k)))
  have hterm : ∀ k : Fin O.card,
      (TH0_LO_N : ℝ) / SCALE ≤
      cyclicGap (fun j => ang (p (f j))) k ⟨(k.val + 1) % O.card, Nat.mod_lt _ hcard⟩ := by
    intro k
    let k' : Fin O.card := ⟨(k.val + 1) % O.card, Nat.mod_lt _ hcard⟩
    have hne : f k ≠ f k' := by
      intro h; have hk := f.injective h
      have hv : k.val = (k.val + 1) % O.card := congrArg Fin.val hk
      have : O.card ≥ 11 := hgt
      by_cases hlast : k.val + 1 < O.card
      · rw [Nat.mod_eq_of_lt hlast] at hv; omega
      · have : k.val + 1 = O.card := by omega
        rw [this, Nat.mod_self] at hv; omega
    have h1 := th0_lo_le_th0
    have h2 := outer_angle_gt_th0
      (Finset.mem_filter.mp (hf_mem k)).2 (hp.1 (f k))
      (Finset.mem_filter.mp (hf_mem k')).2 (hp.1 (f k'))
      (hp.2 (f k) (f k') hne)
    have h3 := minAngle_le_cyclicGap hnz hf_mono k k'
    linarith
  have hlb : (O.card : ℝ) * ((TH0_LO_N : ℝ) / SCALE) ≤ 2 * Real.pi := by
    rw [← hsum_eq]
    calc (O.card : ℝ) * ((TH0_LO_N : ℝ) / SCALE)
        = ∑ _k : Fin O.card, ((TH0_LO_N : ℝ) / SCALE) := by simp
      _ ≤ _ := Finset.sum_le_sum fun k _ => hterm k
  have h11 : (11 : ℝ) * ((TH0_LO_N : ℝ) / SCALE) ≤ (O.card : ℝ) * ((TH0_LO_N : ℝ) / SCALE) := by
    have hO11 : (11 : ℝ) ≤ O.card := by exact_mod_cast hgt
    exact mul_le_mul_of_nonneg_right hO11 (by positivity)
  have hdec : TWO_PI_HI_N < 11 * TH0_LO_N := by decide
  have hdecR : (TWO_PI_HI_N : ℝ) / SCALE < 11 * ((TH0_LO_N : ℝ) / SCALE) := by
    have hS : (0 : ℝ) < SCALE := by unfold SCALE; norm_num
    rw [← mul_div_assoc, div_lt_div_iff_of_pos_right hS]
    exact_mod_cast hdec
  linarith [two_pi_lt_two_pi_hi]

/-- Pure-`Nat` lower bound on `Theta(a, b)` over `[1, 156332/65536]^2`. -/
def U_TH_D15_N : Nat := 7033183
def TH_D15_LO_N : Nat := p8Lo U_TH_D15_N

lemma theta_box_1_D15_lo {a b : ℝ} (ha1 : 1 ≤ a) (ha2 : a ≤ (156332 : ℝ) / 65536)
    (hb1 : 1 ≤ b) (hb2 : b ≤ (156332 : ℝ) / 65536) :
    (TH_D15_LO_N : ℝ) / SCALE ≤ Theta a b := by
  have hc1 : checkThetaPosCorner QR QR U_TH_D15_N = true := by decide
  have hc2 : checkThetaPosCorner QR 156332 U_TH_D15_N = true := by decide
  have hc3 : checkThetaPosCorner 156332 QR U_TH_D15_N = true := by decide
  have hc4 : checkThetaPosCorner 156332 156332 U_TH_D15_N = true := by decide
  have h1 := checkThetaPosCorner_sound (by unfold QR; omega) (by unfold QR; omega) hc1
  have h2 := checkThetaPosCorner_sound (by unfold QR; omega) (by omega) hc2
  have h3 := checkThetaPosCorner_sound (by omega) (by unfold QR; omega) hc3
  have h4 := checkThetaPosCorner_sound (by omega) (by omega) hc4
  have hq1 : (QR : ℝ) / QR = 1 := by unfold QR; norm_num
  rw [hq1] at h1 h2 h3
  have hbox := Theta_ge_corner_min (a0 := 1) (a1 := (156332 : ℝ) / 65536)
    (b0 := 1) (b1 := (156332 : ℝ) / 65536) (by norm_num) ha1 ha2 (by norm_num) hb1 hb2
  unfold TH_D15_LO_N
  have hq2 : ((156332 : Nat) : ℝ) / QR = (156332 : ℝ) / 65536 := by unfold QR; norm_num
  rw [hq2] at h2 h3 h4
  exact (le_min (le_min h1 h2) (le_min h3 h4)).trans hbox

/-- At most 1 point in any strict packing has norm `≤ 1`. -/
lemma card_norm_le_one_le_one {p : Fin 15 → ℝ²} (hp : IsStrictPacking15 p) :
    (Finset.univ.filter (fun i : Fin 15 => ‖p i‖ ≤ 1)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro i hi j hj
  by_contra hne
  have hi1 : ‖p i‖ ≤ 1 := (Finset.mem_filter.mp hi).2
  have hj1 : ‖p j‖ ≤ 1 := (Finset.mem_filter.mp hj).2
  linarith [inner_inner_sum_gt_two (hp.2 i j hne)]

/-- Lemma 2: At most 7 inner points with norm in `(1, D15)`, hence `|I| ≤ 8`. -/
lemma lemma2_inner_gt_one_le_seven {p : Fin 15 → ℝ²} (hp : IsStrictPacking15 p) :
    (Finset.univ.filter (fun i : Fin 15 => 1 < ‖p i‖ ∧ ‖p i‖ < D15)).card ≤ 7 := by
  by_contra hgt
  push Not at hgt
  set A := Finset.univ.filter (fun i : Fin 15 => 1 < ‖p i‖ ∧ ‖p i‖ < D15)
  obtain ⟨f, hf_mem, hf_mono⟩ := sort_finset_by_ang p A
  have hcard : 0 < A.card := by omega
  have hnz : ∀ k : Fin A.card, p (f k) ≠ 0 := fun k => by
    have h1 : 1 < ‖p (f k)‖ := (Finset.mem_filter.mp (hf_mem k)).2.1
    exact norm_pos_iff.mp (by linarith)
  have hsum_eq := cyclicGap_full_sum hcard (fun k => ang (p (f k)))
  have hterm : ∀ k : Fin A.card,
      (TH_D15_LO_N : ℝ) / SCALE ≤
      cyclicGap (fun j => ang (p (f j))) k ⟨(k.val + 1) % A.card, Nat.mod_lt _ hcard⟩ := by
    intro k
    let k' : Fin A.card := ⟨(k.val + 1) % A.card, Nat.mod_lt _ hcard⟩
    have hne : f k ≠ f k' := by
      intro h; have hk := f.injective h
      have hv : k.val = (k.val + 1) % A.card := congrArg Fin.val hk
      have : A.card ≥ 8 := hgt
      by_cases hlast : k.val + 1 < A.card
      · rw [Nat.mod_eq_of_lt hlast] at hv; omega
      · have : k.val + 1 = A.card := by omega
        rw [this, Nat.mod_self] at hv; omega
    have hk_mem := (Finset.mem_filter.mp (hf_mem k)).2
    have hk'_mem := (Finset.mem_filter.mp (hf_mem k')).2
    have h1 := theta_box_1_D15_lo hk_mem.1.le (hk_mem.2.le.trans D15_lt_grid.le)
      hk'_mem.1.le (hk'_mem.2.le.trans D15_lt_grid.le)
    have h2 := inner_inner_angle_ge_Theta (by linarith [hk_mem.1]) (by linarith [hk'_mem.1])
      (hp.2 (f k) (f k') hne)
    have h3 := minAngle_le_cyclicGap hnz hf_mono k k'
    linarith
  have hlb : (A.card : ℝ) * ((TH_D15_LO_N : ℝ) / SCALE) ≤ 2 * Real.pi := by
    rw [← hsum_eq]
    calc (A.card : ℝ) * ((TH_D15_LO_N : ℝ) / SCALE)
        = ∑ _k : Fin A.card, ((TH_D15_LO_N : ℝ) / SCALE) := by simp
      _ ≤ _ := Finset.sum_le_sum fun k _ => hterm k
  have h8 : (8 : ℝ) * ((TH_D15_LO_N : ℝ) / SCALE) ≤ (A.card : ℝ) * ((TH_D15_LO_N : ℝ) / SCALE) := by
    have hA8 : (8 : ℝ) ≤ A.card := by exact_mod_cast hgt
    exact mul_le_mul_of_nonneg_right hA8 (by positivity)
  have hdec : TWO_PI_HI_N < 8 * TH_D15_LO_N := by decide
  have hdecR : (TWO_PI_HI_N : ℝ) / SCALE < 8 * ((TH_D15_LO_N : ℝ) / SCALE) := by
    have hS : (0 : ℝ) < SCALE := by unfold SCALE; norm_num
    rw [← mul_div_assoc, div_lt_div_iff_of_pos_right hS]
    exact_mod_cast hdec
  linarith [two_pi_lt_two_pi_hi]

lemma lemma2_inner_le_eight {p : Fin 15 → ℝ²} (hp : IsStrictPacking15 p) :
    (Finset.univ.filter (fun i : Fin 15 => ‖p i‖ < D15)).card ≤ 8 := by
  set I := Finset.univ.filter (fun i : Fin 15 => ‖p i‖ < D15)
  set I0 := Finset.univ.filter (fun i : Fin 15 => ‖p i‖ ≤ 1)
  set I1 := Finset.univ.filter (fun i : Fin 15 => 1 < ‖p i‖ ∧ ‖p i‖ < D15)
  have hsub : I ⊆ I0 ∪ I1 := by
    intro i hi
    simp only [I, I0, I1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    by_cases h : ‖p i‖ ≤ 1
    · exact Or.inl h
    · exact Or.inr ⟨lt_of_not_ge h, hi⟩
  calc I.card ≤ (I0 ∪ I1).card := Finset.card_le_card hsub
    _ ≤ I0.card + I1.card := Finset.card_union_le I0 I1
    _ ≤ 1 + 7 := Nat.add_le_add (card_norm_le_one_le_one hp) (lemma2_inner_gt_one_le_seven hp)

/-! ### Sector decomposition helper for Lemmas 3a, 3b, 4a, 4b -/

/-- `th0 < Theta a b` for all `a, b ∈ [1, D15]`, proving the unconditional sector lower bound
    `gap_j ≥ psi a + psi b + (n_j - 1) * th0` even when `n_j = 0`! -/
lemma th0_lt_theta_1_D15 {a b : ℝ} (ha1 : 1 ≤ a) (ha2 : a ≤ (156332 : ℝ) / 65536)
    (hb1 : 1 ≤ b) (hb2 : b ≤ (156332 : ℝ) / 65536) :
    th0 < Theta a b := by
  have hth_lo := theta_box_1_D15_lo ha1 ha2 hb1 hb2
  -- Crude upper bound th0 < 0.7: since cos(0.7) < 0.8 < 1 - 2/r15^2 (as r15 > 3.52 ⇒ 2/r15^2 < 0.2)!
  -- Even simpler: arccos(1 - 2/r15^2) = 2 * arcsin(1/r15) ≤ P8(1/r15) + (1/r15)^17/20 ≤ 0.65!
  have hth_hi : th0 < (7 : ℝ) / 10 := by
    unfold th0
    have hr2 : 2 < r15 ^ 2 := by nlinarith [r15_gt]
    have hx1 : -1 ≤ 1 - 2 / r15 ^ 2 := by
      have : 2 / r15 ^ 2 < 1 := (div_lt_one (sq_pos_of_pos r15_pos)).mpr hr2
      linarith
    have hx2 : 1 - 2 / r15 ^ 2 ≤ 1 := by
      have : 0 ≤ 2 / r15 ^ 2 := div_nonneg (by norm_num) (sq_nonneg r15)
      linarith
    rw [arccos_eq_two_arcsin hx1 hx2]
    have hsimp : (1 - (1 - 2 / r15 ^ 2)) / 2 = (1 / r15) ^ 2 := by ring
    have hinv_pos : 0 < 1 / r15 := div_pos one_pos r15_pos
    rw [hsimp, Real.sqrt_sq hinv_pos.le]
    have hv : 1 / r15 ≤ (3 : ℝ) / 10 := by
      rw [div_le_div_iff₀ r15_pos (by norm_num)]; linarith [r15_gt]
    have hv2 : (1 / r15) ^ 2 ≤ 1 / 2 := by nlinarith
    have hup := two_arcsin_le_P8_plus (v := 1 / r15) hinv_pos.le hv2
    have h3 : (3 : ℝ) / 10 ≥ 1 / r15 := hv
    have hv0 : (0 : ℝ) ≤ 1 / r15 := hinv_pos.le
    -- P8(v) + v^17/20 is monotone increasing on v ≥ 0, and at v = 3/10 it is < 0.62 < 7/10!
    have hp8_le : P8 (1 / r15) + (1 / r15) ^ 17 / 20 ≤ P8 (3 / 10) + ((3 : ℝ) / 10) ^ 17 / 20 := by
      unfold P8
      gcongr
    have hnum : P8 (3 / 10) + ((3 : ℝ) / 10) ^ 17 / 20 < (7 : ℝ) / 10 := by
      unfold P8; norm_num
    linarith
  have hdec : (7 : ℝ) / 10 < (TH_D15_LO_N : ℝ) / SCALE := by
    have hN : 7 * SCALE < 10 * TH_D15_LO_N := by decide
    have hS : (0 : ℝ) < SCALE := by unfold SCALE; norm_num
    rw [div_lt_div_iff₀ (by norm_num) hS]
    exact_mod_cast hN
  linarith

/-- Given disjoint `A` (inner points in `[1, D15]`, `|A| ≥ 2`) and `O` (outer points in `[D15, r15]`),
    there is a cyclic enumeration of `A` (`inPt : Fin |A| ↪ Fin 15`) and sector counts
    `nOut : Fin |A| → ℕ` summing to `|O|` such that every sector `j` satisfies BOTH:
    - `Theta ‖p (inPt j)‖ ‖p (inPt (j+1))‖ ≤ sectorGap j`
    - `psi ‖p (inPt j)‖ + psi ‖p (inPt (j+1))‖ + ((nOut j : ℝ) - 1) * th0 ≤ sectorGap j`
    and `∑ j, sectorGap j = 2 * π`. -/
lemma sector_decomposition {p : Fin 15 → ℝ²} (hp : IsStrictPacking15 p)
    (A O : Finset (Fin 15))
    (hA_mem : ∀ i ∈ A, 1 ≤ ‖p i‖ ∧ ‖p i‖ < D15)
    (hO_mem : ∀ i ∈ O, D15 ≤ ‖p i‖)
    (hA_card : 2 ≤ A.card) :
    ∃ (inPt : Fin A.card ↪ Fin 15) (nOut : Fin A.card → ℕ) (gap : Fin A.card → ℝ),
      (∀ k, inPt k ∈ A) ∧
      (∑ k, nOut k = O.card) ∧
      (∑ k, gap k = 2 * Real.pi) ∧
      (∀ k : Fin A.card,
        let k' : Fin A.card := ⟨(k.val + 1) % A.card, Nat.mod_lt _ (by omega)⟩
        Theta ‖p (inPt k)‖ ‖p (inPt k')‖ ≤ gap k ∧
        psi ‖p (inPt k)‖ + psi ‖p (inPt k')‖ + ((nOut k : ℝ) - 1) * th0 ≤ gap k) := by
  have hdisj : Disjoint A O := by
    rw [Finset.disjoint_left]
    intro i hiA hiO
    linarith [(hA_mem i hiA).2, hO_mem i hiO]
  set U := A ∪ O
  have hU_card : U.card = A.card + O.card := Finset.card_union_of_disjoint hdisj
  obtain ⟨f, hf_mem, hf_mono⟩ := sort_finset_by_ang p U
  have hU_pos : 0 < U.card := by omega
  have hnz : ∀ u : Fin U.card, p (f u) ≠ 0 := fun u => by
    rcases Finset.mem_union.mp (hf_mem u) with hA | hO
    · exact norm_pos_iff.mp (by linarith [(hA_mem _ hA).1])
    · exact norm_pos_iff.mp (lt_of_lt_of_le D15_pos (hO_mem _ hO))
  -- Extract the strictly increasing indices of A inside Fin U.card:
  set Aidx : Finset (Fin U.card) := Finset.univ.filter (fun u => f u ∈ A)
  have hAidx_card : Aidx.card = A.card := by
    refine Finset.card_bij (fun u _ => f u) ?_ ?_ ?_
    · intro u hu; exact (Finset.mem_filter.mp hu).2
    · intro u₁ _ u₂ _ heq; exact f.injective heq
    · intro a ha
      -- Since f is an embedding Fin U.card ↪ Fin 15 whose image is ⊆ U, it is a bijection onto U!
      have himg : Finset.univ.image f = U := by
        apply Finset.eq_of_subset_of_card_le
        · intro x hx
          rcases Finset.mem_image.mp hx with ⟨u, _, rfl⟩
          exact hf_mem u
        · rw [Finset.card_image_of_injective _ f.injective, Finset.card_fin]
      have haU : a ∈ Finset.univ.image f := by rw [himg]; exact Finset.mem_union_left O ha
      rcases Finset.mem_image.mp haU with ⟨u, _, rfl⟩
      exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, ha⟩, rfl⟩
  let posIso := Aidx.orderIsoOfFin hAidx_card
  let pos : Fin A.card → Fin U.card := fun k => (posIso k).val
  have hpos_strict : StrictMono pos := fun k₁ k₂ h => posIso.strictMono h
  have hpos_inA : ∀ k, f (pos k) ∈ A := fun k => (Finset.mem_filter.mp (posIso k).property).2
  have hA_pos : 0 < A.card := by omega
  let α : Fin U.card → ℝ := fun u => ang (p (f u))
  -- Define inPt, nOut, gap:
  let inPt : Fin A.card ↪ Fin 15 := ⟨fun k => f (pos k), fun k₁ k₂ h =>
    hpos_strict.injective (f.injective h)⟩
  let nextIdx (k : Fin A.card) : Fin A.card := ⟨(k.val + 1) % A.card, Nat.mod_lt _ hA_pos⟩
  let stepLen (k : Fin A.card) : ℕ := ((pos (nextIdx k)).val + U.card - (pos k).val) % U.card
  let nOut : Fin A.card → ℕ := fun k => stepLen k - 1
  let gap : Fin A.card → ℝ := fun k => cyclicGap α (pos k) (pos (nextIdx k))
  have hstep_pos : ∀ k : Fin A.card, 1 ≤ stepLen k := by
    intro k
    have hne : pos k ≠ pos (nextIdx k) := by
      intro h; have hk := hpos_strict.injective h
      have hv : k.val = (k.val + 1) % A.card := congrArg Fin.val hk
      by_cases hlast : k.val + 1 < A.card
      · rw [Nat.mod_eq_of_lt hlast] at hv; omega
      · have : k.val + 1 = A.card := by omega
        rw [this, Nat.mod_self] at hv; omega
    have hval_ne : (pos k).val ≠ (pos (nextIdx k)).val := fun h => hne (Fin.ext h)
    have hp1 := (pos k).isLt
    have hp2 := (pos (nextIdx k)).isLt
    dsimp [stepLen]
    by_cases hlt : (pos k).val < (pos (nextIdx k)).val
    · have h1 : (pos (nextIdx k)).val + U.card - (pos k).val =
          ((pos (nextIdx k)).val - (pos k).val) + U.card := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
  -- Compute stepLen k explicitly: for k < A.card - 1, pos k < pos (k+1); for k = A.card - 1, wraps!
  have hstep_sum : ∑ k : Fin A.card, stepLen k = U.card := by
    -- Induction / direct evaluation:
    have hstep_eq : ∀ k : Fin A.card, (stepLen k : ℤ) =
        ((pos (nextIdx k)).val : ℤ) - ((pos k).val : ℤ) +
        (if k.val + 1 < A.card then 0 else (U.card : ℤ)) := by
      intro k
      have hp1 := (pos k).isLt
      have hp2 := (pos (nextIdx k)).isLt
      by_cases hlt : k.val + 1 < A.card
      · have hnk : nextIdx k = ⟨k.val + 1, hlt⟩ := Fin.ext (Nat.mod_eq_of_lt hlt)
        have hlt_k : k < nextIdx k := by rw [hnk]; exact Nat.lt_succ_self k.val
        have hlt_p : (pos k).val < (pos (nextIdx k)).val := hpos_strict hlt_k
        have hstep_val : stepLen k = (pos (nextIdx k)).val - (pos k).val := by
          dsimp [stepLen]
          have h1 : (pos (nextIdx k)).val + U.card - (pos k).val =
              ((pos (nextIdx k)).val - (pos k).val) + U.card := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        simp only [hlt, ↓reduceIte, hstep_val]
        omega
      · have hk_last : k.val = A.card - 1 := by omega
        have hnk : nextIdx k = ⟨0, hA_pos⟩ := Fin.ext (by
          dsimp [nextIdx]; rw [show k.val + 1 = A.card by omega, Nat.mod_self])
        have hgt_k : nextIdx k < k := by rw [hnk]; exact show 0 < k.val by omega
        have hgt_p : (pos (nextIdx k)).val < (pos k).val := hpos_strict hgt_k
        have hstep_val : stepLen k = (pos (nextIdx k)).val + U.card - (pos k).val := by
          dsimp [stepLen]; exact Nat.mod_eq_of_lt (by omega)
        simp only [hlt, ↓reduceIte, hstep_val]
        omega
    have hZ : (∑ k : Fin A.card, (stepLen k : ℤ)) = (U.card : ℤ) := by
      simp_rw [hstep_eq]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have hshift : (∑ k : Fin A.card, ((pos (nextIdx k)).val : ℤ)) =
          ∑ k : Fin A.card, ((pos k).val : ℤ) :=
        Equiv.sum_comp (finSuccEquiv hA_pos) (fun k => ((pos k).val : ℤ))
      have hU_one : (∑ k : Fin A.card, if k.val + 1 < A.card then (0 : ℤ) else (U.card : ℤ)) = U.card := by
        let last : Fin A.card := ⟨A.card - 1, by omega⟩
        rw [Finset.sum_eq_single last]
        · simp [last, show ¬ (A.card - 1 + 1 < A.card) by omega]
        · intro k _ hne
          have : k.val ≠ A.card - 1 := fun h => hne (Fin.ext h)
          simp [show k.val + 1 < A.card by omega]
        · intro hmem; exact absurd (Finset.mem_univ last) hmem
      linarith
    exact_mod_cast hZ
  have hnOut_sum : ∑ k : Fin A.card, nOut k = O.card := by
    have hadd : ∑ k : Fin A.card, (nOut k + 1) = U.card := by
      have : ∀ k : Fin A.card, nOut k + 1 = stepLen k := fun k => Nat.sub_add_cancel (hstep_pos k)
      simp_rw [this]; exact hstep_sum
    rw [Finset.sum_add_distrib] at hadd
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hadd
    omega
  have hgap_sum : ∑ k : Fin A.card, gap k = 2 * Real.pi := by
    have hcyc := cyclicGap_cycle_sum hA_pos α pos
    have hwind : (∑ k : Fin A.card, if pos k < pos (nextIdx k) then (0 : ℝ) else 1) = 1 := by
      let last : Fin A.card := ⟨A.card - 1, by omega⟩
      rw [Finset.sum_eq_single last]
      · have hnk : nextIdx last = ⟨0, hA_pos⟩ := Fin.ext (by
          dsimp [nextIdx, last]; rw [show A.card - 1 + 1 = A.card by omega, Nat.mod_self])
        have hnot : ¬ (pos last < pos (nextIdx last)) := by
          rw [hnk]; intro h; have := hpos_strict.lt_iff_lt.mp h
          exact absurd this (by dsimp [last]; exact not_lt.mpr (Nat.zero_le _))
        simp [hnot]
      · intro k _ hne
        have hklt : k.val + 1 < A.card := by
          have : k.val ≠ A.card - 1 := fun h => hne (Fin.ext h)
          omega
        have hnk : nextIdx k = ⟨k.val + 1, hklt⟩ := Fin.ext (Nat.mod_eq_of_lt hklt)
        have hlt : pos k < pos (nextIdx k) := hpos_strict (by rw [hnk]; exact Nat.lt_succ_self k.val)
        simp [hlt]
      · intro hmem; exact absurd (Finset.mem_univ last) hmem
    simpa [gap, nextIdx, hwind] using hcyc
  -- Every strictly intermediate node between pos k and pos (nextIdx k) is in O!
  have hmid_inO : ∀ (k : Fin A.card) (r : ℕ), 1 ≤ r → r < stepLen k →
      f ⟨((pos k).val + r) % U.card, Nat.mod_lt _ hU_pos⟩ ∈ O := by
    intro k r hr1 hr2
    set u : Fin U.card := ⟨((pos k).val + r) % U.card, Nat.mod_lt _ hU_pos⟩
    rcases Finset.mem_union.mp (hf_mem u) with hA | hO
    · exfalso
      have hu_mem : u ∈ Aidx := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hA⟩
      obtain ⟨j, hj⟩ := posIso.surjective ⟨u, hu_mem⟩
      have hj_eq : pos j = u := congrArg Subtype.val hj
      have hlt_case : k.val + 1 < A.card ∨ k.val = A.card - 1 := by omega
      rcases hlt_case with hlt | hlast
      · have hnk : nextIdx k = ⟨k.val + 1, hlt⟩ := Fin.ext (Nat.mod_eq_of_lt hlt)
        have hlt_p : (pos k).val < (pos (nextIdx k)).val := hpos_strict (by rw [hnk]; exact Nat.lt_succ_self k.val)
        have hstep_val : stepLen k = (pos (nextIdx k)).val - (pos k).val := by
          dsimp [stepLen]
          have h1 : (pos (nextIdx k)).val + U.card - (pos k).val =
              ((pos (nextIdx k)).val - (pos k).val) + U.card := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have hu_val : u.val = (pos k).val + r := Nat.mod_eq_of_lt (by omega)
        have hgt1 : k < j := hpos_strict.lt_iff_lt.mp (by rw [hj_eq]; exact show (pos k).val < u.val by omega)
        have hlt2 : j < nextIdx k := hpos_strict.lt_iff_lt.mp (by rw [hj_eq]; exact show u.val < (pos (nextIdx k)).val by omega)
        rw [hnk] at hlt2
        have h1v : k.val < j.val := hgt1
        have h2v : j.val < k.val + 1 := hlt2
        omega
      · have hnk : nextIdx k = ⟨0, hA_pos⟩ := Fin.ext (by
          dsimp [nextIdx]; rw [show k.val + 1 = A.card by omega, Nat.mod_self])
        have hgt_p : (pos (nextIdx k)).val < (pos k).val := hpos_strict (by rw [hnk]; exact show 0 < k.val by omega)
        have hstep_val : stepLen k = (pos (nextIdx k)).val + U.card - (pos k).val := by
          dsimp [stepLen]; exact Nat.mod_eq_of_lt (by omega)
        by_cases hwrap : (pos k).val + r < U.card
        · have hu_val : u.val = (pos k).val + r := Nat.mod_eq_of_lt hwrap
          have hgt1 : k < j := hpos_strict.lt_iff_lt.mp (by rw [hj_eq]; exact show (pos k).val < u.val by omega)
          have h1v : k.val < j.val := hgt1; omega
        · have hu_val : u.val = (pos k).val + r - U.card := by
            change ((pos k).val + r) % U.card = (pos k).val + r - U.card
            have ha : (pos k).val + r = ((pos k).val + r - U.card) + U.card := by omega
            have hlt : (pos k).val + r - U.card < U.card := by omega
            rw [ha, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]; omega
          have hlt2 : j < nextIdx k := hpos_strict.lt_iff_lt.mp (by rw [hj_eq]; exact show u.val < (pos (nextIdx k)).val by omega)
          rw [hnk] at hlt2
          exact absurd (Fin.lt_def.mp hlt2) (Nat.not_lt_zero _)
    · exact hO
  refine ⟨inPt, nOut, gap, hpos_inA, hnOut_sum, hgap_sum, ?_⟩
  intro k
  set k' : Fin A.card := nextIdx k
  have hne_pk : inPt k ≠ inPt k' := by
    intro h; have hk := inPt.injective h
    have hv : k.val = (k.val + 1) % A.card := congrArg Fin.val hk
    by_cases hlt : k.val + 1 < A.card
    · rw [Nat.mod_eq_of_lt hlt] at hv; omega
    · rw [show k.val + 1 = A.card by omega, Nat.mod_self] at hv; omega
  have hA1 := hA_mem (inPt k) (hpos_inA k)
  have hA2 := hA_mem (inPt k') (hpos_inA k')
  have hth_le : Theta ‖p (inPt k)‖ ‖p (inPt k')‖ ≤ gap k := by
    have h1 := inner_inner_angle_ge_Theta (by linarith [hA1.1]) (by linarith [hA2.1])
      (hp.2 (inPt k) (inPt k') hne_pk)
    have h2 := minAngle_le_cyclicGap hnz hf_mono (pos k) (pos k')
    exact h1.trans h2
  refine ⟨hth_le, ?_⟩
  by_cases hn0 : nOut k = 0
  · -- n_k = 0: psi a + psi b - th0 ≤ th0 < Theta a b ≤ gap k!
    rw [hn0]; simp only [Nat.cast_zero]
    have hp1 := psi_le_th0 (by linarith [hA1.1]) hA1.2.le
    have hp2 := psi_le_th0 (by linarith [hA2.1]) hA2.2.le
    have hth := th0_lt_theta_1_D15 hA1.1 (hA1.2.le.trans D15_lt_grid.le)
      hA2.1 (hA2.2.le.trans D15_lt_grid.le)
    linarith
  · -- n_k ≥ 1: sum consecutive cyclicGaps along the stepLen k = nOut k + 1 chain!
    have hne_pos : pos k ≠ pos k' := fun h => hne_pk (congrArg f h)
    have hchain := cyclicGap_chain_eq hU_pos α id strictMono_id (pos k) (pos k') hne_pos
    have hlen_eq : stepLen k = nOut k + 1 := (Nat.sub_add_cancel (hstep_pos k)).symm
    -- Each step r = 0..stepLen k - 1 connects distinct vertices in Fin U.card!
    have hstep_dist : ∀ r : ℕ, r < stepLen k →
        let u : Fin U.card := ⟨((pos k).val + r) % U.card, Nat.mod_lt _ hU_pos⟩
        let v : Fin U.card := ⟨((pos k).val + r + 1) % U.card, Nat.mod_lt _ hU_pos⟩
        f u ≠ f v := by
      intro r _ u v h
      have huv := f.injective h
      have hv : u.val = v.val := congrArg Fin.val huv
      have hU2 : 2 ≤ U.card := by omega
      dsimp [u, v] at hv
      have hmod_step : (((pos k).val + r) % U.card + 1) % U.card = ((pos k).val + r + 1) % U.card := by
        simp [Nat.add_mod]
      set q := ((pos k).val + r) % U.card
      have hq : q < U.card := Nat.mod_lt _ hU_pos
      rw [← hmod_step] at hv
      by_cases hq1 : q + 1 < U.card
      · rw [Nat.mod_eq_of_lt hq1] at hv; omega
      · rw [show q + 1 = U.card by omega, Nat.mod_self] at hv; omega
    -- Bound each term r in Fin (stepLen k):
    -- r = 0: inner (pos k) -> outer (r=1) ≥ psi ‖p (inPt k)‖
    -- 1 ≤ r < nOut k: outer -> outer ≥ th0
    -- r = nOut k: outer -> inner (pos k') ≥ psi ‖p (inPt k')‖
    have hterm_lb : ∀ r : Fin (stepLen k),
        (if r.val = 0 then psi ‖p (inPt k)‖
         else if r.val = nOut k then psi ‖p (inPt k')‖
         else th0) ≤
        cyclicGap α ⟨((pos k).val + r.val) % U.card, Nat.mod_lt _ hU_pos⟩
                    ⟨((pos k).val + r.val + 1) % U.card, Nat.mod_lt _ hU_pos⟩ := by
      intro r
      set u : Fin U.card := ⟨((pos k).val + r.val) % U.card, Nat.mod_lt _ hU_pos⟩
      set v : Fin U.card := ⟨((pos k).val + r.val + 1) % U.card, Nat.mod_lt _ hU_pos⟩
      have hmin := minAngle_le_cyclicGap hnz hf_mono u v
      have hne_uv : f u ≠ f v := hstep_dist r.val r.isLt
      split_ifs with hr0 hrlast
      · -- r = 0: u = pos k (in A), v is r=1 (in O, since nOut k ≥ 1 ⇒ 1 < stepLen k)!
        have hu_eq : u = pos k := Fin.ext (by dsimp [u]; rw [hr0, Nat.add_zero, Nat.mod_eq_of_lt (pos k).isLt])
        have hv_inO : f v ∈ O := by
          have : 1 < stepLen k := by omega
          simpa [v, hr0] using hmid_inO k 1 le_rfl this
        rw [hu_eq] at hne_uv hmin
        have hpsi : psi ‖p (inPt k)‖ ≤ minAngle (p (f (pos k))) (p (f v)) :=
          inner_outer_angle_ge_psi (by linarith [hA1.1]) hA1.2
            (hO_mem _ hv_inO) (hp.1 _) (hp.2 _ _ hne_uv)
        exact hpsi.trans (by simpa [hu_eq] using hmin)
      · -- r = nOut k ≥ 1: u is in O, v = pos k' (in A)!
        have hu_inO : f u ∈ O := hmid_inO k r.val (by omega) r.isLt
        have hv_eq : v = pos k' := Fin.ext (by
          change ((pos k).val + r.val + 1) % U.card = (pos k').val
          have hr1 : r.val + 1 = stepLen k := by omega
          rw [show (pos k).val + r.val + 1 = (pos k).val + stepLen k by omega]
          have hst : stepLen k = ((pos k').val + U.card - (pos k).val) % U.card := rfl
          rw [hst]
          have hpk := (pos k).isLt
          have hpk' := (pos k').isLt
          have hne_val : (pos k).val ≠ (pos k').val := fun h => hne_pos (Fin.ext h)
          by_cases hlt : (pos k).val < (pos k').val
          · have h1 : (pos k').val + U.card - (pos k).val = ((pos k').val - (pos k).val) + U.card := by omega
            have hlt1 : (pos k').val - (pos k).val < U.card := by omega
            rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hlt1,
                show (pos k).val + ((pos k').val - (pos k).val) = (pos k').val by omega,
                Nat.mod_eq_of_lt hpk']
          · have hlt2 : (pos k').val + U.card - (pos k).val < U.card := by omega
            rw [Nat.mod_eq_of_lt hlt2,
                show (pos k).val + ((pos k').val + U.card - (pos k).val) = (pos k').val + U.card by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt hpk'])
        rw [hv_eq] at hne_uv hmin
        have hpsi : psi ‖p (inPt k')‖ ≤ minAngle (p (f (pos k'))) (p (f u)) :=
          inner_outer_angle_ge_psi (by linarith [hA2.1]) hA2.2
            (hO_mem _ hu_inO) (hp.1 _) (hp.2 _ _ hne_uv.symm)
        have hsymm : minAngle (p (f (pos k'))) (p (f u)) = minAngle (p (f u)) (p (f (pos k'))) := by
          unfold minAngle; congr 3; ring
        rw [hsymm] at hpsi
        exact hpsi.trans (by simpa [hv_eq] using hmin)
      · -- 1 ≤ r < nOut k: both u and v are in O!
        have hu_inO : f u ∈ O := hmid_inO k r.val (by omega) r.isLt
        have hv_inO : f v ∈ O := by
          simpa [v, Nat.add_assoc] using hmid_inO k (r.val + 1) (by omega) (by omega)
        have hth := outer_angle_gt_th0 (hO_mem _ hu_inO) (hp.1 _)
          (hO_mem _ hv_inO) (hp.1 _) (hp.2 _ _ hne_uv)
        exact hth.le.trans hmin
    have hsum_lb :
        (∑ r : Fin (stepLen k),
          if r.val = 0 then psi ‖p (inPt k)‖
          else if r.val = nOut k then psi ‖p (inPt k')‖
          else th0) =
        psi ‖p (inPt k)‖ + psi ‖p (inPt k')‖ + ((nOut k : ℝ) - 1) * th0 := by
      have hn1 : 1 ≤ nOut k := by omega
      have h0_lt : 0 < stepLen k := by omega
      have hlast_lt : nOut k < stepLen k := by omega
      let r0 : Fin (stepLen k) := ⟨0, h0_lt⟩
      let rL : Fin (stepLen k) := ⟨nOut k, hlast_lt⟩
      have hne0L : r0 ≠ rL := fun h => by have := congrArg Fin.val h; dsimp [r0, rL] at this; omega
      have hcard_rest : (Finset.univ.erase r0 |>.erase rL).card = nOut k - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne0L.symm, Finset.mem_univ _⟩),
            Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r0),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne0L.symm, Finset.mem_univ _⟩)]
      have hval0 : (if r0.val = 0 then psi ‖p (inPt k)‖ else if r0.val = nOut k then psi ‖p (inPt k')‖ else th0) =
          psi ‖p (inPt k)‖ := by simp [r0]
      have hvalL : (if rL.val = 0 then psi ‖p (inPt k)‖ else if rL.val = nOut k then psi ‖p (inPt k')‖ else th0) =
          psi ‖p (inPt k')‖ := by simp [rL, show nOut k ≠ 0 by omega]
      have hrest : (∑ r ∈ (Finset.univ.erase r0).erase rL,
          if r.val = 0 then psi ‖p (inPt k)‖ else if r.val = nOut k then psi ‖p (inPt k')‖ else th0) =
          ((nOut k - 1 : ℕ) : ℝ) * th0 := by
        calc _ = ∑ _r ∈ (Finset.univ.erase r0).erase rL, th0 := by
              refine Finset.sum_congr rfl fun r hr => ?_
              have hneL : r ≠ rL := (Finset.mem_erase.mp hr).1
              have hne0 : r ≠ r0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
              have hv0 : r.val ≠ 0 := fun h => hne0 (Fin.ext h)
              have hvL : r.val ≠ nOut k := fun h => hneL (Fin.ext h)
              simp [hv0, hvL]
          _ = ((nOut k - 1 : ℕ) : ℝ) * th0 := by
              rw [Finset.sum_const, hcard_rest, nsmul_eq_mul]
      rw [hval0, hvalL, hrest, Nat.cast_sub hn1, Nat.cast_one]
      ring
    have hsum_le : (∑ r : Fin (stepLen k),
        if r.val = 0 then psi ‖p (inPt k)‖
        else if r.val = nOut k then psi ‖p (inPt k')‖
        else th0) ≤
        ∑ r : Fin (stepLen k),
          cyclicGap α ⟨((pos k).val + r.val) % U.card, Nat.mod_lt _ hU_pos⟩
                      ⟨((pos k).val + r.val + 1) % U.card, Nat.mod_lt _ hU_pos⟩ :=
      Finset.sum_le_sum fun r _ => hterm_lb r
    rw [hsum_lb] at hsum_le
    exact hsum_le.trans (by simpa [gap, stepLen] using hchain.le)

/-- Lemma 3a & 3b: In `(5, 10)` or `(6, 9)`, no inner point can have norm `≤ 3/16`. -/
def U_PSI_29_16_N : Nat := 3450397
def PSI_29_16_LO_N : Nat := p8Lo U_PSI_29_16_N

lemma lemma3_no_small_inner {p : Fin 15 → ℝ²} (hp : IsStrictPacking15 p)
    (hcardI : (Finset.univ.filter (fun i : Fin 15 => ‖p i‖ < D15)).card = 5 ∨
              (Finset.univ.filter (fun i : Fin 15 => ‖p i‖ < D15)).card = 6) :
    ∀ i : Fin 15, ‖p i‖ < D15 → (3 : ℝ) / 16 < ‖p i‖ := by
  intro i0 hi0
  by_contra hle
  push Not at hle
  set I := Finset.univ.filter (fun i : Fin 15 => ‖p i‖ < D15)
  set O := Finset.univ.filter (fun i : Fin 15 => D15 ≤ ‖p i‖)
  set A := I.erase i0
  have hi0_mem : i0 ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi0⟩
  have hIO : I.card + O.card = 15 := by
    have hdisj : Disjoint I O := by
      rw [Finset.disjoint_left]; intro i h1 h2
      linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
    have hunion : I ∪ O = Finset.univ := by
      ext i; simp only [I, O, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact lt_or_ge ‖p i‖ D15
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hA_card : A.card = I.card - 1 := Finset.card_erase_of_mem hi0_mem
  have hA_gt : ∀ i ∈ A, (29 : ℝ) / 16 < ‖p i‖ ∧ ‖p i‖ < D15 := by
    intro i hi
    have hne : i ≠ i0 := (Finset.mem_erase.mp hi).1
    have hiI : i ∈ I := (Finset.mem_erase.mp hi).2
    have hsum := inner_inner_sum_gt_two (hp.2 i i0 hne)
    exact ⟨by linarith, (Finset.mem_filter.mp hiI).2⟩
  obtain ⟨inPt, nOut, gap, hin_mem, hn_sum, hgap_sum, hsec⟩ :=
    sector_decomposition hp A O
      (fun i hi => ⟨by linarith [(hA_gt i hi).1], (hA_gt i hi).2⟩)
      (fun i hi => (Finset.mem_filter.mp hi).2)
      (by omega)
  have hpsi29 : (PSI_29_16_LO_N : ℝ) / SCALE ≤ psi ((29 : ℝ) / 16) := by
    have hok : checkPsiHint 118784 U_PSI_29_16_N = true := by decide
    have hs := checkPsiHint_sound (by omega) hok
    have hq : (118784 : ℝ) / QR = (29 : ℝ) / 16 := by unfold QR; norm_num
    simpa [PSI_29_16_LO_N, hq] using hs
  have hsec_lb : ∀ k : Fin A.card,
      2 * ((PSI_29_16_LO_N : ℝ) / SCALE) + ((nOut k : ℝ) - 1) * th0 ≤ gap k := by
    intro k
    let k' : Fin A.card := ⟨(k.val + 1) % A.card, Nat.mod_lt _ (by omega)⟩
    have h1 := (hsec k).2
    have hm1 := psi_mono (by norm_num) (hA_gt (inPt k) (hin_mem k)).1.le
      ((hA_gt (inPt k) (hin_mem k)).2.le.trans D15_lt_grid.le)
    have hm2 := psi_mono (by norm_num) (hA_gt (inPt k') (hin_mem k')).1.le
      ((hA_gt (inPt k') (hin_mem k')).2.le.trans D15_lt_grid.le)
    linarith
  have hsum_lb : (A.card : ℝ) * (2 * ((PSI_29_16_LO_N : ℝ) / SCALE)) +
      ((O.card : ℝ) - (A.card : ℝ)) * th0 ≤ 2 * Real.pi := by
    rw [← hgap_sum]
    have hsum1 : (∑ k : Fin A.card, (2 * ((PSI_29_16_LO_N : ℝ) / SCALE) + ((nOut k : ℝ) - 1) * th0)) ≤
        ∑ k : Fin A.card, gap k := Finset.sum_le_sum fun k _ => hsec_lb k
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one] at hsum1
    have hn_sumR : (∑ k : Fin A.card, (nOut k : ℝ)) = (O.card : ℝ) := by exact_mod_cast hn_sum
    rw [hn_sumR] at hsum1
    exact hsum1
  have hS : (0 : ℝ) < SCALE := by unfold SCALE; norm_num
  rcases hcardI with h5 | h6
  · -- (5, 10): A.card = 4, O.card = 10 => 8*psi29 + 6*th0 ≤ 2π
    have hAc : (A.card : ℝ) = 4 := by exact_mod_cast (show A.card = 4 by omega)
    have hOc : (O.card : ℝ) = 10 := by exact_mod_cast (show O.card = 10 by omega)
    rw [hAc, hOc] at hsum_lb
    have hth := th0_lo_le_th0
    have hdec : TWO_PI_HI_N < 8 * PSI_29_16_LO_N + 6 * TH0_LO_N := by decide
    have hdecR : (TWO_PI_HI_N : ℝ) / SCALE <
        8 * ((PSI_29_16_LO_N : ℝ) / SCALE) + 6 * ((TH0_LO_N : ℝ) / SCALE) := by
      have : 8 * ((PSI_29_16_LO_N : ℝ) / SCALE) + 6 * ((TH0_LO_N : ℝ) / SCALE) =
          ((8 * PSI_29_16_LO_N + 6 * TH0_LO_N : Nat) : ℝ) / SCALE := by push_cast; ring
      rw [this, div_lt_div_iff_of_pos_right hS]
      exact_mod_cast hdec
    linarith [two_pi_lt_two_pi_hi]
  · -- (6, 9): A.card = 5, O.card = 9 => 10*psi29 + 4*th0 ≤ 2π
    have hAc : (A.card : ℝ) = 5 := by exact_mod_cast (show A.card = 5 by omega)
    have hOc : (O.card : ℝ) = 9 := by exact_mod_cast (show O.card = 9 by omega)
    rw [hAc, hOc] at hsum_lb
    have hth := th0_lo_le_th0
    have hdec : TWO_PI_HI_N < 10 * PSI_29_16_LO_N + 4 * TH0_LO_N := by decide
    have hdecR : (TWO_PI_HI_N : ℝ) / SCALE <
        10 * ((PSI_29_16_LO_N : ℝ) / SCALE) + 4 * ((TH0_LO_N : ℝ) / SCALE) := by
      have : 10 * ((PSI_29_16_LO_N : ℝ) / SCALE) + 4 * ((TH0_LO_N : ℝ) / SCALE) =
          ((10 * PSI_29_16_LO_N + 4 * TH0_LO_N : Nat) : ℝ) / SCALE := by push_cast; ring
      rw [this, div_lt_div_iff_of_pos_right hS]
      exact_mod_cast hdec
    linarith [two_pi_lt_two_pi_hi]

/-! ### Lemma 4a (`8×8` pure `by decide` grid) & Lemma 4b (`14×14` pure `by decide` grid) -/

private lemma grid_locate {N : ℕ} (hN : 0 < N) (edges : Fin (N + 1) → ℕ)
    (hmono : ∀ i : Fin N, edges ⟨i.val, by omega⟩ ≤ edges ⟨i.val + 1, by omega⟩)
    {x : ℝ} (hlo : (edges ⟨0, by omega⟩ : ℝ) / QR ≤ x)
    (hhi : x ≤ (edges ⟨N, by omega⟩ : ℝ) / QR) :
    ∃ i : Fin N, (edges ⟨i.val, by omega⟩ : ℝ) / QR ≤ x ∧
                 x ≤ (edges ⟨i.val + 1, by omega⟩ : ℝ) / QR := by
  -- Induction on k from 1 to N: find first k with x ≤ edges k / QR
  suffices ∀ k : ℕ, (hk : k ≤ N) → x ≤ (edges ⟨k, by omega⟩ : ℝ) / QR →
      ∃ i : Fin N, (edges ⟨i.val, by omega⟩ : ℝ) / QR ≤ x ∧
                   x ≤ (edges ⟨i.val + 1, by omega⟩ : ℝ) / QR by
    exact this N le_rfl hhi
  intro k hk hxk
  induction k with
  | zero =>
    refine ⟨⟨0, hN⟩, hlo, ?_⟩
    have hm : (edges ⟨0, by omega⟩ : ℝ) / QR ≤ (edges ⟨1, by omega⟩ : ℝ) / QR := by
      have hQR : (0 : ℝ) < QR := by unfold QR; norm_num
      rw [div_le_div_iff_of_pos_right hQR]
      exact_mod_cast hmono ⟨0, hN⟩
    linarith
  | succ m ih =>
    by_cases hxm : x ≤ (edges ⟨m, by omega⟩ : ℝ) / QR
    · exact ih (by omega) hxm
    · push Not at hxm
      exact ⟨⟨m, by omega⟩, hxm.le, hxk⟩

private def edges4aArr : Array Nat :=
  #[65536, 76885, 88235, 99584, 110934, 122283, 133633, 144982, 156332]
private def psi4aArr : Array Nat :=
  #[0, 0, 0, 0, 2783052, 3672644, 4203369, 4544420]
private def th4aArr : Array (Array Nat) :=
  #[#[14300730, 13299158, 12375765, 11496754, 10637657, 9777947, 8898299, 7834233],
    #[13299158, 12461173, 11685585, 10945481, 10221763, 9498883, 8762935, 7976655],
    #[12375765, 11685585, 11041047, 10421693, 9813181, 9204003, 8584164, 7943403],
    #[11496754, 10945481, 10421693, 9911403, 9404816, 8894027, 8372206, 7832377],
    #[10637657, 10221763, 9813181, 9404816, 8991532, 8568908, 8132940, 7679296],
    #[9777947, 9498883, 9204003, 8894027, 8568908, 8227845, 7869584, 7492156],
    #[8898299, 8762935, 8584164, 8372206, 8132940, 7869584, 7583780, 7275861],
    #[7834233, 7976655, 7943403, 7832377, 7679296, 7492156, 7275861, 7033183]]

private def checkCell4a (i j : Fin 8) : Bool :=
  let a0 := edges4aArr.getD i.val 0
  let a1 := edges4aArr.getD (i.val + 1) 0
  let b0 := edges4aArr.getD j.val 0
  let b1 := edges4aArr.getD (j.val + 1) 0
  let ua := psi4aArr.getD i.val 0
  let ub := psi4aArr.getD j.val 0
  let ut := (th4aArr.getD i.val #[]).getD j.val 0
  (0 < a0) && (a0 ≤ a1) && (0 < b0) && (b0 ≤ b1) &&
  checkPsiHint a0 ua && checkPsiHint b0 ub &&
  checkThetaPosCorner a0 b0 ut && checkThetaPosCorner a0 b1 ut &&
  checkThetaPosCorner a1 b0 ut && checkThetaPosCorner a1 b1 ut &&
  (100 * TWO_PI_HI_N < 7 * (83 * p8Lo ut + 17 * (p8Lo ua + p8Lo ub)))

private lemma checkAll4a : ∀ i j : Fin 8, checkCell4a i j = true := by decide

/-- Lemma 4a: On `[1, 156332/65536]^2`, `7 * (83/100 * Theta a b + 17/100 * (psi a + psi b)) > 2 * π`. -/
lemma lemma4a_pointwise {a b : ℝ} (ha1 : 1 ≤ a) (ha2 : a ≤ (156332 : ℝ) / 65536)
    (hb1 : 1 ≤ b) (hb2 : b ≤ (156332 : ℝ) / 65536) :
    2 * Real.pi < 7 * ((83 / 100 : ℝ) * Theta a b + (17 / 100 : ℝ) * (psi a + psi b)) := by
  let edges : Fin 9 → ℕ := fun k => edges4aArr.getD k.val 0
  have hmono : ∀ i : Fin 8, edges ⟨i.val, by omega⟩ ≤ edges ⟨i.val + 1, by omega⟩ := by decide
  have he0 : (edges ⟨0, by omega⟩ : ℝ) / QR = 1 := by
    have : edges ⟨0, by omega⟩ = QR := by decide
    rw [this]; unfold QR; norm_num
  have heN : (edges ⟨8, by omega⟩ : ℝ) / QR = (156332 : ℝ) / 65536 := by
    have : edges ⟨8, by omega⟩ = 156332 := by decide
    rw [this]; rfl
  obtain ⟨i, hi1, hi2⟩ := grid_locate (by omega) edges hmono (x := a) (by linarith) (by linarith)
  obtain ⟨j, hj1, hj2⟩ := grid_locate (by omega) edges hmono (x := b) (by linarith) (by linarith)
  have hcell := checkAll4a i j
  unfold checkCell4a at hcell
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcell
  rcases hcell with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ha0p, _⟩, hb0p⟩, _⟩, hpa⟩, hpb⟩, ht00⟩, ht01⟩, ht10⟩, ht11⟩, hstrict⟩
  set a0 := edges4aArr.getD i.val 0
  set a1 := edges4aArr.getD (i.val + 1) 0
  set b0 := edges4aArr.getD j.val 0
  set b1 := edges4aArr.getD (j.val + 1) 0
  set ua := psi4aArr.getD i.val 0
  set ub := psi4aArr.getD j.val 0
  set ut := (th4aArr.getD i.val #[]).getD j.val 0
  have ha1p : 0 < a1 := by omega
  have hb1p : 0 < b1 := by omega
  have hS : (0 : ℝ) < SCALE := by unfold SCALE; norm_num
  have hQR : (0 : ℝ) < QR := by unfold QR; norm_num
  have hpsi_a : ((p8Lo ua : Nat) : ℝ) / SCALE ≤ psi a :=
    (checkPsiHint_sound ha0p hpa).trans (psi_mono (by positivity) hi1 ha2)
  have hpsi_b : ((p8Lo ub : Nat) : ℝ) / SCALE ≤ psi b :=
    (checkPsiHint_sound hb0p hpb).trans (psi_mono (by positivity) hj1 hb2)
  have hth_ab : ((p8Lo ut : Nat) : ℝ) / SCALE ≤ Theta a b := by
    have c00 := checkThetaPosCorner_sound ha0p hb0p ht00
    have c01 := checkThetaPosCorner_sound ha0p hb1p ht01
    have c10 := checkThetaPosCorner_sound ha1p hb0p ht10
    have c11 := checkThetaPosCorner_sound ha1p hb1p ht11
    have hbox := Theta_ge_corner_min (by positivity) hi1 hi2 (by positivity) hj1 hj2
    exact (le_min (le_min c00 c01) (le_min c10 c11)).trans hbox
  have hstrictR : 100 * ((TWO_PI_HI_N : ℝ) / SCALE) <
      7 * (83 * ((p8Lo ut : ℝ) / SCALE) + 17 * (((p8Lo ua : ℝ) / SCALE) + ((p8Lo ub : ℝ) / SCALE))) := by
    have hcast : (100 * (TWO_PI_HI_N : ℝ)) / SCALE <
        (7 * (83 * (p8Lo ut : ℝ) + 17 * ((p8Lo ua : ℝ) + (p8Lo ub : ℝ)))) / SCALE := by
      rw [div_lt_div_iff_of_pos_right hS]
      exact_mod_cast hstrict
    linarith [show (100 * (TWO_PI_HI_N : ℝ)) / SCALE = 100 * ((TWO_PI_HI_N : ℝ) / SCALE) by ring,
      show (7 * (83 * (p8Lo ut : ℝ) + 17 * ((p8Lo ua : ℝ) + (p8Lo ub : ℝ)))) / SCALE =
        7 * (83 * ((p8Lo ut : ℝ) / SCALE) + 17 * (((p8Lo ua : ℝ) / SCALE) + ((p8Lo ub : ℝ) / SCALE))) by ring]
  have hpi := two_pi_lt_two_pi_hi
  linarith

/-- Consequence of Lemma 4a: no strict packing has `≥ 7` inner points in `[1, D15]` and `≥ 7` outer points. -/
lemma lemma4a_impossible {p : Fin 15 → ℝ²} (hp : IsStrictPacking15 p)
    (A O : Finset (Fin 15))
    (hA_mem : ∀ i ∈ A, 1 ≤ ‖p i‖ ∧ ‖p i‖ < D15)
    (hO_mem : ∀ i ∈ O, D15 ≤ ‖p i‖)
    (hA_card : A.card = 7) (hO_card : 7 ≤ O.card) : False := by
  obtain ⟨inPt, nOut, gap, hin_mem, hn_sum, hgap_sum, hsec⟩ :=
    sector_decomposition hp A O hA_mem hO_mem (by omega)
  have hcomb : ∀ k : Fin A.card,
      (2 * Real.pi) / 7 + (17 / 100 : ℝ) * ((nOut k : ℝ) - 1) * th0 < gap k := by
    intro k
    let k' : Fin A.card := ⟨(k.val + 1) % A.card, Nat.mod_lt _ (by omega)⟩
    have h1 := (hsec k).1
    have h2 := (hsec k).2
    have hm1 := hA_mem (inPt k) (hin_mem k)
    have hm2 := hA_mem (inPt k') (hin_mem k')
    have hpt := lemma4a_pointwise hm1.1 (hm1.2.le.trans D15_lt_grid.le)
      hm2.1 (hm2.2.le.trans D15_lt_grid.le)
    linarith
  have hsum_lt : (∑ k : Fin A.card, ((2 * Real.pi) / 7 + (17 / 100 : ℝ) * ((nOut k : ℝ) - 1) * th0)) <
      ∑ k : Fin A.card, gap k :=
    Finset.sum_lt_sum_of_nonempty (by rw [Finset.univ_nonempty_iff]; exact ⟨⟨0, by omega⟩⟩)
      fun k _ => hcomb k
  have hAcR : (A.card : ℝ) = 7 := by exact_mod_cast hA_card
  rw [hgap_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, hAcR] at hsum_lt
  have htail : (∑ k : Fin A.card, (17 / 100 : ℝ) * ((nOut k : ℝ) - 1) * th0) =
      (17 / 100 : ℝ) * ((O.card : ℝ) - 7) * th0 := by
    rw [← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, hAcR]
    have hn_sumR : (∑ k : Fin A.card, (nOut k : ℝ)) = (O.card : ℝ) := by exact_mod_cast hn_sum
    rw [hn_sumR]
  rw [htail] at hsum_lt
  have hth_nn : 0 ≤ th0 := Real.arccos_nonneg _
  have hO7 : (0 : ℝ) ≤ (O.card : ℝ) - 7 := by
    have : (7 : ℝ) ≤ O.card := by exact_mod_cast hO_card
    linarith
  have htail_nn : 0 ≤ (17 / 100 : ℝ) * ((O.card : ℝ) - 7) * th0 := by positivity
  linarith

private def edges4bArr : Array Nat :=
  #[114688, 117662, 120637, 123611, 126586, 129560, 132535, 135510,
    138484, 141459, 144433, 147408, 150382, 153357, 156332]
private def psi4bArr : Array Nat :=
  #[3137932, 3371087, 3572500, 3748317, 3903114, 4040088, 4161865,
    4270391, 4367241, 4453795, 4531086, 4600085, 4661526, 4716119]
private def th4bArr : Array (Array Nat) :=
  #[#[9344662, 9226342, 9107629, 8988349, 8868487, 8747869, 8626445, 8504163, 8380848, 8256490, 8130907, 8004086, 7875839, 7746101],
    #[9226342, 9114215, 9001589, 8888304, 8774358, 8659594, 8543971, 8427447, 8309864, 8191219, 8071346, 7950240, 7827728, 7703757],
    #[9107629, 9001589, 8894933, 8787524, 8679366, 8570320, 8460354, 8349439, 8237431, 8124333, 8009996, 7894421, 7777451, 7659042],
    #[8988349, 8888304, 8787524, 8685886, 8583406, 8479962, 8375531, 8270094, 8163522, 8055825, 7946870, 7836664, 7725065, 7612037],
    #[8868487, 8774358, 8679366, 8583406, 8486505, 8388555, 8289546, 8189466, 8088203, 7985774, 7882058, 7777071, 7670684, 7562870],
    #[8747869, 8659594, 8570320, 8479962, 8388555, 8296009, 8202324, 8107499, 8011434, 7914156, 7815556, 7715656, 7614342, 7511595],
    #[8626445, 8543971, 8460354, 8375531, 8289546, 8202324, 8113878, 8024214, 7933248, 7841014, 7747416, 7652484, 7556116, 7458300],
    #[8504163, 8427447, 8349439, 8270094, 8189466, 8107499, 8024214, 7939629, 7853673, 7766386, 7677689, 7587616, 7496078, 7403071],
    #[8380848, 8309864, 8237431, 8163522, 8088203, 8011434, 7933248, 7853673, 7772652, 7690232, 7606348, 7521040, 7434230, 7345924],
    #[8256490, 8191219, 8124333, 8055825, 7985774, 7914156, 7841014, 7766386, 7690232, 7612606, 7533454, 7452824, 7370651, 7286947],
    #[8130907, 8071346, 8009996, 7946870, 7882058, 7815556, 7747416, 7677689, 7606348, 7533454, 7458968, 7382943, 7305327, 7226140],
    #[8004086, 7950240, 7894421, 7836664, 7777071, 7715656, 7652484, 7587616, 7521040, 7452824, 7382943, 7311457, 7238326, 7163578],
    #[7875839, 7827728, 7777451, 7725065, 7670684, 7614342, 7556116, 7496078, 7434230, 7370651, 7305327, 7238326, 7169621, 7099245],
    #[7746101, 7703757, 7659042, 7612037, 7562870, 7511595, 7458300, 7403071, 7345924, 7286947, 7226140, 7163578, 7099245, 7033183]]

private def checkCell4b (i j : Fin 14) : Bool :=
  let a0 := edges4bArr.getD i.val 0
  let a1 := edges4bArr.getD (i.val + 1) 0
  let b0 := edges4bArr.getD j.val 0
  let b1 := edges4bArr.getD (j.val + 1) 0
  let ua := psi4bArr.getD i.val 0
  let ub := psi4bArr.getD j.val 0
  let ut := (th4bArr.getD i.val #[]).getD j.val 0
  (0 < a0) && (a0 ≤ a1) && (0 < b0) && (b0 ≤ b1) &&
  checkPsiHint a0 ua && checkPsiHint b0 ub &&
  checkThetaPosCorner a0 b0 ut && checkThetaPosCorner a0 b1 ut &&
  checkThetaPosCorner a1 b0 ut && checkThetaPosCorner a1 b1 ut &&
  (100 * TWO_PI_HI_N < 6 * (44 * p8Lo ut + 56 * (p8Lo ua + p8Lo ub)) + 112 * TH0_LO_N)

private lemma checkAll4b : ∀ i j : Fin 14, checkCell4b i j = true := by decide

/-- Lemma 4b: On `[7/4, 156332/65536]^2`, `6 * (44/100 * Theta + 56/100 * (psi a + psi b)) + 112/100 * th0 > 2π`. -/
lemma lemma4b_pointwise {a b : ℝ} (ha1 : (7 : ℝ) / 4 ≤ a) (ha2 : a ≤ (156332 : ℝ) / 65536)
    (hb1 : (7 : ℝ) / 4 ≤ b) (hb2 : b ≤ (156332 : ℝ) / 65536) :
    2 * Real.pi < 6 * ((44 / 100 : ℝ) * Theta a b + (56 / 100 : ℝ) * (psi a + psi b)) + (112 / 100 : ℝ) * th0 := by
  let edges : Fin 15 → ℕ := fun k => edges4bArr.getD k.val 0
  have hmono : ∀ i : Fin 14, edges ⟨i.val, by omega⟩ ≤ edges ⟨i.val + 1, by omega⟩ := by decide
  have he0 : (edges ⟨0, by omega⟩ : ℝ) / QR = (7 : ℝ) / 4 := by
    have : edges ⟨0, by omega⟩ = 114688 := by decide
    rw [this]; unfold QR; norm_num
  have heN : (edges ⟨14, by omega⟩ : ℝ) / QR = (156332 : ℝ) / 65536 := by
    have : edges ⟨14, by omega⟩ = 156332 := by decide
    rw [this]; rfl
  obtain ⟨i, hi1, hi2⟩ := grid_locate (by omega) edges hmono (x := a) (by linarith) (by linarith)
  obtain ⟨j, hj1, hj2⟩ := grid_locate (by omega) edges hmono (x := b) (by linarith) (by linarith)
  have hcell := checkAll4b i j
  unfold checkCell4b at hcell
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcell
  rcases hcell with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ha0p, _⟩, hb0p⟩, _⟩, hpa⟩, hpb⟩, ht00⟩, ht01⟩, ht10⟩, ht11⟩, hstrict⟩
  set a0 := edges4bArr.getD i.val 0
  set a1 := edges4bArr.getD (i.val + 1) 0
  set b0 := edges4bArr.getD j.val 0
  set b1 := edges4bArr.getD (j.val + 1) 0
  set ua := psi4bArr.getD i.val 0
  set ub := psi4bArr.getD j.val 0
  set ut := (th4bArr.getD i.val #[]).getD j.val 0
  have ha1p : 0 < a1 := by omega
  have hb1p : 0 < b1 := by omega
  have hS : (0 : ℝ) < SCALE := by unfold SCALE; norm_num
  have hQR : (0 : ℝ) < QR := by unfold QR; norm_num
  have hpsi_a : ((p8Lo ua : Nat) : ℝ) / SCALE ≤ psi a :=
    (checkPsiHint_sound ha0p hpa).trans (psi_mono (by positivity) hi1 ha2)
  have hpsi_b : ((p8Lo ub : Nat) : ℝ) / SCALE ≤ psi b :=
    (checkPsiHint_sound hb0p hpb).trans (psi_mono (by positivity) hj1 hb2)
  have hth_ab : ((p8Lo ut : Nat) : ℝ) / SCALE ≤ Theta a b := by
    have c00 := checkThetaPosCorner_sound ha0p hb0p ht00
    have c01 := checkThetaPosCorner_sound ha0p hb1p ht01
    have c10 := checkThetaPosCorner_sound ha1p hb0p ht10
    have c11 := checkThetaPosCorner_sound ha1p hb1p ht11
    have hbox := Theta_ge_corner_min (by positivity) hi1 hi2 (by positivity) hj1 hj2
    exact (le_min (le_min c00 c01) (le_min c10 c11)).trans hbox
  have hth0 := th0_lo_le_th0
  have hstrictR : 100 * ((TWO_PI_HI_N : ℝ) / SCALE) <
      6 * (44 * ((p8Lo ut : ℝ) / SCALE) + 56 * (((p8Lo ua : ℝ) / SCALE) + ((p8Lo ub : ℝ) / SCALE))) +
      112 * ((TH0_LO_N : ℝ) / SCALE) := by
    have hcast : (100 * (TWO_PI_HI_N : ℝ)) / SCALE <
        (6 * (44 * (p8Lo ut : ℝ) + 56 * ((p8Lo ua : ℝ) + (p8Lo ub : ℝ))) + 112 * (TH0_LO_N : ℝ)) / SCALE := by
      rw [div_lt_div_iff_of_pos_right hS]
      exact_mod_cast hstrict
    linarith [show (100 * (TWO_PI_HI_N : ℝ)) / SCALE = 100 * ((TWO_PI_HI_N : ℝ) / SCALE) by ring,
      show (6 * (44 * (p8Lo ut : ℝ) + 56 * ((p8Lo ua : ℝ) + (p8Lo ub : ℝ))) + 112 * (TH0_LO_N : ℝ)) / SCALE =
        6 * (44 * ((p8Lo ut : ℝ) / SCALE) + 56 * (((p8Lo ua : ℝ) / SCALE) + ((p8Lo ub : ℝ) / SCALE))) +
        112 * ((TH0_LO_N : ℝ) / SCALE) by ring]
  have hpi := two_pi_lt_two_pi_hi
  linarith

/-- Consequence of Lemma 4b: in `(7, 8)`, no inner point can have norm `≤ 1/4`. -/
lemma lemma4b_no_tiny_center {p : Fin 15 → ℝ²} (hp : IsStrictPacking15 p)
    (hcardI : (Finset.univ.filter (fun i : Fin 15 => ‖p i‖ < D15)).card = 7) :
    ∀ i : Fin 15, ‖p i‖ < D15 → (1 : ℝ) / 4 < ‖p i‖ := by
  intro i0 hi0
  by_contra hle
  push Not at hle
  set I := Finset.univ.filter (fun i : Fin 15 => ‖p i‖ < D15)
  set O := Finset.univ.filter (fun i : Fin 15 => D15 ≤ ‖p i‖)
  set A := I.erase i0
  have hi0_mem : i0 ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi0⟩
  have hIO : I.card + O.card = 15 := by
    have hdisj : Disjoint I O := by
      rw [Finset.disjoint_left]; intro i h1 h2
      linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
    have hunion : I ∪ O = Finset.univ := by
      ext i; simp only [I, O, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact lt_or_ge ‖p i‖ D15
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hA_card : A.card = 6 := by rw [Finset.card_erase_of_mem hi0_mem]; omega
  have hO_card : O.card = 8 := by omega
  have hA_gt : ∀ i ∈ A, (7 : ℝ) / 4 < ‖p i‖ ∧ ‖p i‖ < D15 := by
    intro i hi
    have hne : i ≠ i0 := (Finset.mem_erase.mp hi).1
    have hiI : i ∈ I := (Finset.mem_erase.mp hi).2
    have hsum := inner_inner_sum_gt_two (hp.2 i i0 hne)
    exact ⟨by linarith, (Finset.mem_filter.mp hiI).2⟩
  obtain ⟨inPt, nOut, gap, hin_mem, hn_sum, hgap_sum, hsec⟩ :=
    sector_decomposition hp A O
      (fun i hi => ⟨by linarith [(hA_gt i hi).1], (hA_gt i hi).2⟩)
      (fun i hi => (Finset.mem_filter.mp hi).2)
      (by omega)
  have hcomb : ∀ k : Fin A.card,
      (2 * Real.pi - (112 / 100 : ℝ) * th0) / 6 + (56 / 100 : ℝ) * ((nOut k : ℝ) - 1) * th0 < gap k := by
    intro k
    let k' : Fin A.card := ⟨(k.val + 1) % A.card, Nat.mod_lt _ (by omega)⟩
    have h1 := (hsec k).1
    have h2 := (hsec k).2
    have hm1 := hA_gt (inPt k) (hin_mem k)
    have hm2 := hA_gt (inPt k') (hin_mem k')
    have hpt := lemma4b_pointwise hm1.1.le (hm1.2.le.trans D15_lt_grid.le)
      hm2.1.le (hm2.2.le.trans D15_lt_grid.le)
    linarith
  have hsum_lt : (∑ k : Fin A.card,
      ((2 * Real.pi - (112 / 100 : ℝ) * th0) / 6 + (56 / 100 : ℝ) * ((nOut k : ℝ) - 1) * th0)) <
      ∑ k : Fin A.card, gap k :=
    Finset.sum_lt_sum_of_nonempty (by rw [Finset.univ_nonempty_iff]; exact ⟨⟨0, by omega⟩⟩)
      fun k _ => hcomb k
  have hAcR : (A.card : ℝ) = 6 := by exact_mod_cast hA_card
  rw [hgap_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, hAcR] at hsum_lt
  have htail : (∑ k : Fin A.card, (56 / 100 : ℝ) * ((nOut k : ℝ) - 1) * th0) =
      (112 / 100 : ℝ) * th0 := by
    rw [← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, hAcR]
    have hn_sumR : (∑ k : Fin A.card, (nOut k : ℝ)) = 8 := by
      have : (∑ k : Fin A.card, nOut k) = 8 := by rw [hn_sum, hO_card]
      exact_mod_cast this
    rw [hn_sumR]; ring
  rw [htail] at hsum_lt
  linarith

end Circles15
