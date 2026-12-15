import Solution.Lassak.DualIllum

open Set Metric Filter Finset
open scoped Topology Pointwise

namespace Hadwiger3D
namespace Asym7

open Lassak

noncomputable section

/-! ### Theorem 4: Asymmetric Converging-Side Horizontal Rigidity Lemma -/

private lemma inner_R3_coords (u x : R3) :
    inner ℝ u x = u 0 * x 0 + u 1 * x 1 + u 2 * x 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  simp only [star_trivial, mul_comm]

/-- Pointwise active-face rigidity on the converging-side arc `A`: every active dual vector `u ∈ F_a(K)`
satisfies `u 0 ≥ 0`, with `u 0 = 0` iff `u = (0, 0, ±1)` and `a 2 = ±1`. -/
lemma converging_side_pointwise_rigidity
    {K : Set R3} (hK : IsConvexBody K)
    {c₁ c₂ c₃ c₄ : R3} (hc₁ : c₁ ∈ K) (hc₂ : c₂ ∈ K) (hc₃ : c₃ ∈ K) (hc₄ : c₄ ∈ K)
    (hc₁_coords : c₁ 0 = 1 ∧ c₁ 1 = -1 ∧ c₁ 2 = 1)
    (hc₂_coords : c₂ 0 = 1 ∧ c₂ 1 = 1 ∧ c₂ 2 = -1)
    (hc₃_coords : c₃ 0 < 1 ∧ 1 ≤ c₃ 1 ∧ c₃ 2 = 1)
    (hc₄_coords : c₄ 0 < 1 ∧ c₄ 1 ≤ -1 ∧ c₄ 2 = -1)
    {a u : R3} (ha_reg : 1 < a 0 ∧ -1 < a 1 ∧ a 1 < 1 ∧ -1 ≤ a 2 ∧ a 2 ≤ 1)
    (hu : u ∈ activeFace K a) :
    0 ≤ u 0 ∧ (u 0 = 0 → u 1 = 0 ∧ ((u 2 = 1 ∧ a 2 = 1) ∨ (u 2 = -1 ∧ a 2 = -1))) := by
  obtain ⟨hax, hay_lo, hay_hi, haz_lo, haz_hi⟩ := ha_reg
  let t_pos : ℝ := (a 1 + 1) / (c₃ 1 + 1)
  have hden_pos : 0 < c₃ 1 + 1 := by linarith [hc₃_coords.2.1]
  have ht_pos0 : 0 < t_pos := div_pos (by linarith) hden_pos
  have ht_pos1 : t_pos < 1 := (div_lt_one hden_pos).mpr (by linarith [hc₃_coords.2.1])
  let q_top : R3 := (1 - t_pos) • c₁ + t_pos • c₃
  have hq_top_K : q_top ∈ K := hK.convex hc₁ hc₃ (by linarith) ht_pos0.le (sub_add_cancel 1 t_pos)
  have hq_top_0 : q_top 0 < 1 := by
    change (1 - t_pos) * c₁ 0 + t_pos * c₃ 0 < 1
    rw [hc₁_coords.1]
    have h1 : t_pos * c₃ 0 < t_pos * 1 := mul_lt_mul_of_pos_left hc₃_coords.1 ht_pos0
    linarith
  have hq_top_1 : q_top 1 = a 1 := by
    change (1 - t_pos) * c₁ 1 + t_pos * c₃ 1 = a 1
    rw [hc₁_coords.2.1]; dsimp only [t_pos]; field_simp [hden_pos.ne']; ring
  have hq_top_2 : q_top 2 = 1 := by
    change (1 - t_pos) * c₁ 2 + t_pos * c₃ 2 = 1
    rw [hc₁_coords.2.2, hc₃_coords.2.2]; ring
  let t_neg : ℝ := (1 - a 1) / (1 - c₄ 1)
  have hden_neg : 0 < 1 - c₄ 1 := by linarith [hc₄_coords.2.1]
  have ht_neg0 : 0 < t_neg := div_pos (by linarith) hden_neg
  have ht_neg1 : t_neg < 1 := (div_lt_one hden_neg).mpr (by linarith [hc₄_coords.2.1])
  let q_bot : R3 := (1 - t_neg) • c₂ + t_neg • c₄
  have hq_bot_K : q_bot ∈ K := hK.convex hc₂ hc₄ (by linarith) ht_neg0.le (sub_add_cancel 1 t_neg)
  have hq_bot_0 : q_bot 0 < 1 := by
    change (1 - t_neg) * c₂ 0 + t_neg * c₄ 0 < 1
    rw [hc₂_coords.1]
    have h1 : t_neg * c₄ 0 < t_neg * 1 := mul_lt_mul_of_pos_left hc₄_coords.1 ht_neg0
    linarith
  have hq_bot_1 : q_bot 1 = a 1 := by
    change (1 - t_neg) * c₂ 1 + t_neg * c₄ 1 = a 1
    rw [hc₂_coords.2.1]; dsimp only [t_neg]; field_simp [hden_neg.ne']; ring
  have hq_bot_2 : q_bot 2 = -1 := by
    change (1 - t_neg) * c₂ 2 + t_neg * c₄ 2 = -1
    rw [hc₂_coords.2.2, hc₄_coords.2.2]; ring
  let s : ℝ := (1 + a 2) / 2
  have hs0 : 0 ≤ s := by dsimp only [s]; linarith
  have hs1 : s ≤ 1 := by dsimp only [s]; linarith
  let q : R3 := s • q_top + (1 - s) • q_bot
  have hqK : q ∈ K := hK.convex hq_top_K hq_bot_K hs0 (by linarith) (add_sub_cancel s 1)
  have hq0 : q 0 < 1 := by
    change s * q_top 0 + (1 - s) * q_bot 0 < 1
    rcases eq_or_lt_of_le hs0 with hs_zero | hs_pos
    · rw [← hs_zero]; linarith
    · have h1 : s * q_top 0 < s * 1 := mul_lt_mul_of_pos_left hq_top_0 hs_pos
      have h2 : (1 - s) * q_bot 0 ≤ (1 - s) * 1 := mul_le_mul_of_nonneg_left hq_bot_0.le (by linarith)
      linarith
  have hq1 : q 1 = a 1 := by
    change s * q_top 1 + (1 - s) * q_bot 1 = a 1
    rw [hq_top_1, hq_bot_1]; ring
  have hq2 : q 2 = a 2 := by
    change s * q_top 2 + (1 - s) * q_bot 2 = a 2
    rw [hq_top_2, hq_bot_2]; dsimp only [s]; ring
  have huq : inner ℝ u q ≤ 1 := hu.1 q hqK
  have hua : inner ℝ u a = 1 := hu.2
  rw [inner_R3_coords] at huq hua
  rw [hq1, hq2] at huq
  have hu0_nn : 0 ≤ u 0 := by
    have hdiff : 0 < a 0 - q 0 := by linarith
    have hprod : 0 ≤ u 0 * (a 0 - q 0) := by linarith
    exact nonneg_of_mul_nonneg_left hprod hdiff
  refine ⟨hu0_nn, fun hu0 => ?_⟩
  rw [hu0, zero_mul, zero_add] at hua
  have huq_eq1 : inner ℝ u q = 1 := by
    rw [inner_R3_coords, hq1, hq2, hu0, zero_mul, zero_add]; exact hua
  have hu_top_le : inner ℝ u q_top ≤ 1 := hu.1 q_top hq_top_K
  have hu_bot_le : inner ℝ u q_bot ≤ 1 := hu.1 q_bot hq_bot_K
  have hq_expand : s * inner ℝ u q_top + (1 - s) * inner ℝ u q_bot = 1 := by
    calc s * inner ℝ u q_top + (1 - s) * inner ℝ u q_bot
        = inner ℝ u q := by
          conv_rhs => dsimp only [q]; rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
      _ = 1 := huq_eq1
  have htop_forces : inner ℝ u q_top = 1 → u 1 = 0 ∧ u 2 = 1 := by
    intro htop1
    have h1 : inner ℝ u c₁ ≤ 1 := hu.1 c₁ hc₁
    have h3 : inner ℝ u c₃ ≤ 1 := hu.1 c₃ hc₃
    have hcomb : (1 - t_pos) * inner ℝ u c₁ + t_pos * inner ℝ u c₃ = 1 := by
      dsimp only [q_top] at htop1
      rwa [inner_add_right, real_inner_smul_right, real_inner_smul_right] at htop1
    have huc1 : inner ℝ u c₁ = 1 := by
      by_contra hne
      have hlt : inner ℝ u c₁ < 1 := lt_of_le_of_ne h1 hne
      have ha1 : (1 - t_pos) * inner ℝ u c₁ < (1 - t_pos) * 1 := mul_lt_mul_of_pos_left hlt (by linarith)
      have ha3 : t_pos * inner ℝ u c₃ ≤ t_pos * 1 := mul_le_mul_of_nonneg_left h3 ht_pos0.le
      linarith
    have huc3 : inner ℝ u c₃ = 1 := by
      by_contra hne
      have hlt : inner ℝ u c₃ < 1 := lt_of_le_of_ne h3 hne
      have ha1 : (1 - t_pos) * inner ℝ u c₁ ≤ (1 - t_pos) * 1 := mul_le_mul_of_nonneg_left h1 (by linarith)
      have ha3 : t_pos * inner ℝ u c₃ < t_pos * 1 := mul_lt_mul_of_pos_left hlt ht_pos0
      linarith
    rw [inner_R3_coords, hu0, zero_mul, zero_add, hc₁_coords.2.1, hc₁_coords.2.2] at huc1
    rw [inner_R3_coords, hu0, zero_mul, zero_add, hc₃_coords.2.2] at huc3
    have hprod : u 1 * (c₃ 1 + 1) = 0 := by linarith
    have hu1 : u 1 = 0 := (mul_eq_zero.mp hprod).resolve_right hden_pos.ne'
    exact ⟨hu1, by linarith⟩
  have hbot_forces : inner ℝ u q_bot = 1 → u 1 = 0 ∧ u 2 = -1 := by
    intro hbot1
    have h2 : inner ℝ u c₂ ≤ 1 := hu.1 c₂ hc₂
    have h4 : inner ℝ u c₄ ≤ 1 := hu.1 c₄ hc₄
    have hcomb : (1 - t_neg) * inner ℝ u c₂ + t_neg * inner ℝ u c₄ = 1 := by
      dsimp only [q_bot] at hbot1
      rwa [inner_add_right, real_inner_smul_right, real_inner_smul_right] at hbot1
    have huc2 : inner ℝ u c₂ = 1 := by
      by_contra hne
      have hlt : inner ℝ u c₂ < 1 := lt_of_le_of_ne h2 hne
      have ha2 : (1 - t_neg) * inner ℝ u c₂ < (1 - t_neg) * 1 := mul_lt_mul_of_pos_left hlt (by linarith)
      have ha4 : t_neg * inner ℝ u c₄ ≤ t_neg * 1 := mul_le_mul_of_nonneg_left h4 ht_neg0.le
      linarith
    have huc4 : inner ℝ u c₄ = 1 := by
      by_contra hne
      have hlt : inner ℝ u c₄ < 1 := lt_of_le_of_ne h4 hne
      have ha2 : (1 - t_neg) * inner ℝ u c₂ ≤ (1 - t_neg) * 1 := mul_le_mul_of_nonneg_left h2 (by linarith)
      have ha4 : t_neg * inner ℝ u c₄ < t_neg * 1 := mul_lt_mul_of_pos_left hlt ht_neg0
      linarith
    rw [inner_R3_coords, hu0, zero_mul, zero_add, hc₂_coords.2.1, hc₂_coords.2.2] at huc2
    rw [inner_R3_coords, hu0, zero_mul, zero_add, hc₄_coords.2.2] at huc4
    have hprod : u 1 * (1 - c₄ 1) = 0 := by linarith
    have hu1 : u 1 = 0 := (mul_eq_zero.mp hprod).resolve_right hden_neg.ne'
    exact ⟨hu1, by linarith⟩
  rcases eq_or_lt_of_le hs0 with hs_zero | hs_pos
  · have ha2 : a 2 = -1 := by dsimp only [s] at hs_zero; linarith
    have hbot1 : inner ℝ u q_bot = 1 := by rw [← hs_zero] at hq_expand; linarith
    obtain ⟨hu1, hu2⟩ := hbot_forces hbot1
    exact ⟨hu1, Or.inr ⟨hu2, ha2⟩⟩
  · rcases eq_or_lt_of_le hs1 with hs_one | hs_lt1
    · have ha2 : a 2 = 1 := by dsimp only [s] at hs_one; linarith
      have htop1 : inner ℝ u q_top = 1 := by rw [hs_one] at hq_expand; linarith
      obtain ⟨hu1, hu2⟩ := htop_forces htop1
      exact ⟨hu1, Or.inl ⟨hu2, ha2⟩⟩
    · exfalso
      have htop1 : inner ℝ u q_top = 1 := by
        by_contra hne
        have h1 : s * inner ℝ u q_top < s * 1 := mul_lt_mul_of_pos_left (lt_of_le_of_ne hu_top_le hne) hs_pos
        have h2 : (1 - s) * inner ℝ u q_bot ≤ (1 - s) * 1 := mul_le_mul_of_nonneg_left hu_bot_le (by linarith)
        linarith
      have hbot1 : inner ℝ u q_bot = 1 := by
        by_contra hne
        have h1 : s * inner ℝ u q_top ≤ s * 1 := mul_le_mul_of_nonneg_left hu_top_le hs_pos.le
        have h2 : (1 - s) * inner ℝ u q_bot < (1 - s) * 1 := mul_lt_mul_of_pos_left (lt_of_le_of_ne hu_bot_le hne) (by linarith)
        linarith
      have h1 := (htop_forces htop1).2
      have h2 := (hbot_forces hbot1).2
      linarith

/-- **Asymmetric Converging-Side Horizontal Rigidity Lemma**:
Let `K ⊂ ℝ³` be a convex body (`0 ∈ int K`) containing four slab-alternating boundary points
`c₁ = (1, -1, 1)`, `c₂ = (1, 1, -1)`, `c₃ = (x₃, y₃, 1)` (`x₃ < 1, y₃ ≥ 1`), and
`c₄ = (x₄, y₄, -1)` (`x₄ < 1, y₄ ≤ -1`). Let `A ⊆ ∂K` be a nonempty compact arc strictly to
the right of the chord `c₁c₂` inside the horizontal slab (`1 < a 0`, `|a 1| < 1`, `|a 2| ≤ 1`).
If `A` is unilluminable by a single direction, then BOTH `(0, 0, 1) ∈ K°` AND `(0, 0, -1) ∈ K°`
(so the entire body `K` is trapped in the slab `{-1 ≤ z ≤ 1}`), AND `A` must touch BOTH slab
planes (`∃ a⁺ ∈ A, a⁺ 2 = 1` and `∃ a⁻ ∈ A, a⁻ 2 = -1`). -/
theorem asymmetric_converging_side_rigidity
    {K A : Set R3} (hK : IsConvexBody K) (h0 : (0 : R3) ∈ interior K)
    (hA_comp : IsCompact A) (hA_ne : A.Nonempty) (hA_fr : A ⊆ frontier K)
    {c₁ c₂ c₃ c₄ : R3} (hc₁ : c₁ ∈ K) (hc₂ : c₂ ∈ K) (hc₃ : c₃ ∈ K) (hc₄ : c₄ ∈ K)
    (hc₁_coords : c₁ 0 = 1 ∧ c₁ 1 = -1 ∧ c₁ 2 = 1)
    (hc₂_coords : c₂ 0 = 1 ∧ c₂ 1 = 1 ∧ c₂ 2 = -1)
    (hc₃_coords : c₃ 0 < 1 ∧ 1 ≤ c₃ 1 ∧ c₃ 2 = 1)
    (hc₄_coords : c₄ 0 < 1 ∧ c₄ 1 ≤ -1 ∧ c₄ 2 = -1)
    (hA_region : ∀ a ∈ A, 1 < a 0 ∧ -1 < a 1 ∧ a 1 < 1 ∧ -1 ≤ a 2 ∧ a 2 ≤ 1)
    (hA_unillum : ¬ ∃ u : R3, ∀ a ∈ A, Illuminates K u a) :
    (∀ x ∈ K, -1 ≤ x 2 ∧ x 2 ≤ 1) ∧
    (∃ a_top ∈ A, a_top 2 = 1) ∧
    (∃ a_bot ∈ A, a_bot 2 = -1) := by
  have hpt_rigid : ∀ a ∈ A, ∀ u ∈ activeFace K a,
      0 ≤ u 0 ∧ (u 0 = 0 → u 1 = 0 ∧ ((u 2 = 1 ∧ a 2 = 1) ∨ (u 2 = -1 ∧ a 2 = -1))) :=
    fun a ha u hu => converging_side_pointwise_rigidity hK hc₁ hc₂ hc₃ hc₄
      hc₁_coords hc₂_coords hc₃_coords hc₄_coords (hA_region a ha) hu
  have h0_mem : (0 : R3) ∈ convexHull ℝ (activeFaceUnion K A) :=
    (not_exists_illuminates_iff_zero_mem_convexHull hK h0 hA_comp hA_ne hA_fr).mp hA_unillum
  obtain ⟨t, wt, ht_ne, ht_mem, hwt_pos, _, hwt_combo⟩ :=
    exists_finset_pos_combo_of_mem_convexHull h0_mem
  have ht_ge0 : ∀ u ∈ t, 0 ≤ u 0 := fun u hu => by
    have hmem := ht_mem u hu
    simp only [activeFaceUnion, mem_iUnion] at hmem
    obtain ⟨a, haA, hua⟩ := hmem
    exact (hpt_rigid a haA u hua).1
  have hsum0 : ∑ u ∈ t, wt u * u 0 = 0 := by
    have h := congrArg (inner ℝ (EuclideanSpace.single 0 (1 : ℝ))) hwt_combo
    rw [inner_sum, inner_zero_right] at h
    simpa [real_inner_smul_right, EuclideanSpace.inner_single_left] using h
  have ht_eq0 : ∀ u ∈ t, u 0 = 0 := fun u hu => by
    by_contra hne
    have hpos : 0 < wt u * u 0 := mul_pos (hwt_pos u hu) (lt_of_le_of_ne (ht_ge0 u hu) (Ne.symm hne))
    have hsum_pos : 0 < ∑ v ∈ t, wt v * v 0 :=
      Finset.sum_pos' (fun v hv => mul_nonneg (hwt_pos v hv).le (ht_ge0 v hv)) ⟨u, hu, hpos⟩
    linarith
  have ht_pm : ∀ u ∈ t, u 0 = 0 ∧ u 1 = 0 ∧
      ((u 2 = 1 ∧ ∃ a ∈ A, a 2 = 1) ∨ (u 2 = -1 ∧ ∃ a ∈ A, a 2 = -1)) := fun u hu => by
    have hmem := ht_mem u hu
    simp only [activeFaceUnion, mem_iUnion] at hmem
    obtain ⟨a, haA, hua⟩ := hmem
    obtain ⟨hu1, hcase⟩ := (hpt_rigid a haA u hua).2 (ht_eq0 u hu)
    rcases hcase with ⟨hu2, ha2⟩ | ⟨hu2, ha2⟩
    · exact ⟨ht_eq0 u hu, hu1, Or.inl ⟨hu2, a, haA, ha2⟩⟩
    · exact ⟨ht_eq0 u hu, hu1, Or.inr ⟨hu2, a, haA, ha2⟩⟩
  have hsum2 : ∑ u ∈ t, wt u * u 2 = 0 := by
    have h := congrArg (inner ℝ (EuclideanSpace.single 2 (1 : ℝ))) hwt_combo
    rw [inner_sum, inner_zero_right] at h
    simpa [real_inner_smul_right, EuclideanSpace.inner_single_left] using h
  have hex_top : ∃ u ∈ t, u 2 = 1 := by
    by_contra hno; push Not at hno
    have hall_neg : ∀ u ∈ t, u 2 = -1 := fun u hu => by
      rcases (ht_pm u hu).2.2 with ⟨h1, _⟩ | ⟨h2, _⟩
      · exact (hno u hu h1).elim
      · exact h2
    have hpos : 0 < ∑ u ∈ t, wt u := Finset.sum_pos (fun u hu => hwt_pos u hu) ht_ne
    have heq : ∑ u ∈ t, wt u * u 2 = -(∑ u ∈ t, wt u) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun u hu => by rw [hall_neg u hu]; ring
    linarith
  have hex_bot : ∃ u ∈ t, u 2 = -1 := by
    by_contra hno; push Not at hno
    have hall_pos : ∀ u ∈ t, u 2 = 1 := fun u hu => by
      rcases (ht_pm u hu).2.2 with ⟨h1, _⟩ | ⟨h2, _⟩
      · exact h1
      · exact (hno u hu h2).elim
    have hpos : 0 < ∑ u ∈ t, wt u := Finset.sum_pos (fun u hu => hwt_pos u hu) ht_ne
    have heq : ∑ u ∈ t, wt u * u 2 = ∑ u ∈ t, wt u :=
      Finset.sum_congr rfl fun u hu => by rw [hall_pos u hu, mul_one]
    linarith
  obtain ⟨u_top, hu_top_t, hu_top2⟩ := hex_top
  obtain ⟨u_bot, hu_bot_t, hu_bot2⟩ := hex_bot
  have hu_top_pol : u_top ∈ polarBody K := by
    have hmem := ht_mem u_top hu_top_t; simp only [activeFaceUnion, mem_iUnion] at hmem
    obtain ⟨_, _, hua⟩ := hmem; exact hua.1
  have hu_bot_pol : u_bot ∈ polarBody K := by
    have hmem := ht_mem u_bot hu_bot_t; simp only [activeFaceUnion, mem_iUnion] at hmem
    obtain ⟨_, _, hua⟩ := hmem; exact hua.1
  refine ⟨fun x hxK => ⟨?_, ?_⟩, ?_, ?_⟩
  · have h := hu_bot_pol x hxK
    rw [inner_R3_coords, (ht_pm u_bot hu_bot_t).1, (ht_pm u_bot hu_bot_t).2.1, hu_bot2] at h; linarith
  · have h := hu_top_pol x hxK
    rw [inner_R3_coords, (ht_pm u_top hu_top_t).1, (ht_pm u_top hu_top_t).2.1, hu_top2] at h; linarith
  · rcases (ht_pm u_top hu_top_t).2.2 with ⟨_, h⟩ | ⟨h2, _⟩
    · exact h
    · linarith
  · rcases (ht_pm u_bot hu_bot_t).2.2 with ⟨h1, _⟩ | ⟨_, h⟩
    · linarith
    · exact h

end

end Asym7
end Hadwiger3D
