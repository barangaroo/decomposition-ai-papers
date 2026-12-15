import Mathlib
import Solution.Interfaces
import Solution.Lassak.DualIllum
import Solution.John.Parallelepiped
import Solution.Prelims.Covering

open Set Metric Finset
open scoped Topology BigOperators

namespace Hadwiger3D
open Lassak
namespace NearCube

noncomputable section

/-! ### Part 0: Coordinate Constructors, Cube Symmetries, and 3-Step Box Interpolation -/

/-- Construct a vector in `R3 = EuclideanSpace ℝ (Fin 3)` from its 3 coordinates. -/
def mk3 (a b c : ℝ) : R3 := WithLp.toLp 2 ![a, b, c]

@[simp] lemma mk3_0 (a b c : ℝ) : mk3 a b c 0 = a := rfl
@[simp] lemma mk3_1 (a b c : ℝ) : mk3 a b c 1 = b := rfl
@[simp] lemma mk3_2 (a b c : ℝ) : mk3 a b c 2 = c := rfl

lemma inner_eq_sum3 (x y : R3) :
    inner ℝ x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

lemma mem_unitCube_iff (x : R3) :
    x ∈ unitCube ↔ |x 0| ≤ 1 ∧ |x 1| ≤ 1 ∧ |x 2| ≤ 1 := by
  constructor
  · intro hx; exact ⟨hx 0, hx 1, hx 2⟩
  · rintro ⟨h0, h1, h2⟩ i; fin_cases i <;> assumption

lemma smul_unitCube_mem {c : ℝ} (hc : 0 ≤ c) {x : R3}
    (h0 : |x 0| ≤ c) (h1 : |x 1| ≤ c) (h2 : |x 2| ≤ c) :
    x ∈ (fun z : R3 => c • z) '' unitCube := by
  by_cases hc0 : c = 0
  · subst hc0
    refine ⟨0, fun i => by simp, ?_⟩
    ext i; fin_cases i <;> simp only [PiLp.smul_apply, smul_eq_mul, zero_mul] at * <;>
      [exact (abs_nonpos_iff.mp h0).symm; exact (abs_nonpos_iff.mp h1).symm;
       exact (abs_nonpos_iff.mp h2).symm]
  · have hc_pos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
    refine ⟨c⁻¹ • x, fun i => ?_, ?_⟩
    · simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hc_pos]
      rw [inv_mul_le_iff₀ hc_pos, mul_one]
      fin_cases i <;> assumption
    · dsimp only
      rw [smul_smul, mul_inv_cancel₀ hc_pos.ne', one_smul]

/-- Coordinate sign-flip linear equivalence `x ↦ (s0 * x 0, s1 * x 1, s2 * x 2)` for `s_i ∈ {±1}`. -/
def signFlipEquiv (s0 s1 s2 : ℝ) (hs0 : s0 * s0 = 1) (hs1 : s1 * s1 = 1) (hs2 : s2 * s2 = 1) :
    R3 ≃L[ℝ] R3 :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => mk3 (s0 * x 0) (s1 * x 1) (s2 * x 2)
      invFun := fun x => mk3 (s0 * x 0) (s1 * x 1) (s2 * x 2)
      left_inv := fun x => by
        ext i; fin_cases i
        · simp [mk3, ← mul_assoc, hs0]
        · simp [mk3, ← mul_assoc, hs1]
        · simp [mk3, ← mul_assoc, hs2]
      right_inv := fun x => by
        ext i; fin_cases i
        · simp [mk3, ← mul_assoc, hs0]
        · simp [mk3, ← mul_assoc, hs1]
        · simp [mk3, ← mul_assoc, hs2]
      map_add' := fun x y => by ext i; fin_cases i <;> simp [mk3, mul_add]
      map_smul' := fun r x => by ext i; fin_cases i <;> (simp [mk3]; ring) }

/-- Cyclic coordinate permutation `(x 0, x 1, x 2) ↦ (x 1, x 2, x 0)`. -/
def cyclicShiftEquiv : R3 ≃L[ℝ] R3 :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => mk3 (x 1) (x 2) (x 0)
      invFun := fun x => mk3 (x 2) (x 0) (x 1)
      left_inv := fun x => by ext i; fin_cases i <;> rfl
      right_inv := fun x => by ext i; fin_cases i <;> rfl
      map_add' := fun x y => by ext i; fin_cases i <;> rfl
      map_smul' := fun r x => by ext i; fin_cases i <;> rfl }

lemma signFlip_image_unitCube {s0 s1 s2 : ℝ} (hs0 : s0 * s0 = 1) (hs1 : s1 * s1 = 1)
    (hs2 : s2 * s2 = 1) :
    (signFlipEquiv s0 s1 s2 hs0 hs1 hs2) '' unitCube = unitCube := by
  have habs : ∀ s : ℝ, s * s = 1 → |s| = 1 := fun s hs => by
    have : |s| ^ 2 = 1 := by rw [sq_abs]; linarith
    nlinarith [abs_nonneg s]
  ext y; constructor
  · rintro ⟨x, hx, rfl⟩ i
    fin_cases i
    · change |s0 * x 0| ≤ 1; rw [abs_mul, habs s0 hs0, one_mul]; exact hx 0
    · change |s1 * x 1| ≤ 1; rw [abs_mul, habs s1 hs1, one_mul]; exact hx 1
    · change |s2 * x 2| ≤ 1; rw [abs_mul, habs s2 hs2, one_mul]; exact hx 2
  · intro hy
    refine ⟨signFlipEquiv s0 s1 s2 hs0 hs1 hs2 y, ?_, ?_⟩
    · intro i; fin_cases i
      · change |s0 * y 0| ≤ 1; rw [abs_mul, habs s0 hs0, one_mul]; exact hy 0
      · change |s1 * y 1| ≤ 1; rw [abs_mul, habs s1 hs1, one_mul]; exact hy 1
      · change |s2 * y 2| ≤ 1; rw [abs_mul, habs s2 hs2, one_mul]; exact hy 2
    · exact (signFlipEquiv s0 s1 s2 hs0 hs1 hs2).apply_symm_apply y

lemma cyclicShift_image_unitCube : cyclicShiftEquiv '' unitCube = unitCube := by
  ext y; constructor
  · rintro ⟨x, hx, rfl⟩ i
    fin_cases i
    · exact hx 1
    · exact hx 2
    · exact hx 0
  · intro hy
    refine ⟨cyclicShiftEquiv.symm y, fun i => ?_, cyclicShiftEquiv.apply_symm_apply y⟩
    fin_cases i
    · exact hy 2
    · exact hy 0
    · exact hy 1

lemma linearEquiv_image_smul_unitCube {E : R3 ≃L[ℝ] R3} (hE : E '' unitCube = unitCube) (c : ℝ) :
    E '' ((fun z : R3 => c • z) '' unitCube) = (fun z : R3 => c • z) '' unitCube := by
  ext y; constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    rw [map_smul]
    exact ⟨E z, hE ▸ mem_image_of_mem E hz, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    rw [← hE] at hz
    rcases hz with ⟨w, hw, rfl⟩
    exact ⟨c • w, ⟨w, hw, rfl⟩, map_smul E c w⟩

lemma zero_mem_interior_of_smul_unitCube {K : Set R3} {c : ℝ} (hc : 0 < c)
    (hsub : (fun z : R3 => c • z) '' unitCube ⊆ K) :
    (0 : R3) ∈ interior K := by
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  refine ⟨c, hc, fun x hx => hsub ?_⟩
  rw [Metric.mem_ball, dist_zero_right] at hx
  exact smul_unitCube_mem hc.le
    ((PiLp.norm_apply_le x 0).trans hx.le)
    ((PiLp.norm_apply_le x 1).trans hx.le)
    ((PiLp.norm_apply_le x 2).trans hx.le)

lemma isParallelepiped_iff_image_affine {K : Set R3} (A : R3 ≃L[ℝ] R3) (b : R3) :
    IsParallelepiped ((fun x => A x + b) '' K) ↔ IsParallelepiped K := by
  constructor
  · rintro ⟨A', b', hEq⟩
    refine ⟨A'.trans A.symm, A.symm (b' - b), ?_⟩
    ext x; constructor
    · intro hx
      have hAx : A x + b ∈ (fun z => A' z + b') '' unitCube := hEq ▸ ⟨x, hx, rfl⟩
      rcases hAx with ⟨z, hz, hzx⟩
      refine ⟨z, hz, ?_⟩
      have h1 : A x = A' z + (b' - b) := by
        have := congrArg (fun v => v - b) hzx
        simpa [add_sub_cancel_right, add_sub_assoc] using this.symm
      dsimp only
      rw [ContinuousLinearEquiv.trans_apply]
      calc A.symm (A' z) + A.symm (b' - b) = A.symm (A' z + (b' - b)) := (map_add _ _ _).symm
        _ = A.symm (A x) := by rw [h1]
        _ = x := A.symm_apply_apply x
    · rintro ⟨z, hz, rfl⟩
      have hmem : A' z + b' ∈ (fun x => A x + b) '' K := hEq.symm ▸ ⟨z, hz, rfl⟩
      rcases hmem with ⟨x, hx, hxz⟩
      have hEqx : x = (A'.trans A.symm) z + A.symm (b' - b) := by
        have h1 : A x = A' z + (b' - b) := by
          have := congrArg (fun v => v - b) hxz
          simpa [add_sub_cancel_right, add_sub_assoc] using this
        rw [ContinuousLinearEquiv.trans_apply]
        calc x = A.symm (A x) := (A.symm_apply_apply x).symm
          _ = A.symm (A' z + (b' - b)) := by rw [h1]
          _ = A.symm (A' z) + A.symm (b' - b) := map_add _ _ _
      show (A'.trans A.symm) z + A.symm (b' - b) ∈ K
      rwa [← hEqx]
  · rintro ⟨A', b', rfl⟩
    refine ⟨A'.trans A, A b' + b, ?_⟩
    ext y; simp only [Set.mem_image, ContinuousLinearEquiv.trans_apply]
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨z, hz, by rw [map_add, add_assoc]⟩
    · rintro ⟨z, hz, rfl⟩; exact ⟨A' z + b', ⟨z, hz, rfl⟩, by rw [map_add, add_assoc]⟩

lemma illuminates_image_affine_iff {K : Set R3} (A : R3 ≃L[ℝ] R3) (b : R3) (d x : R3) :
    Illuminates ((fun z => A z + b) '' K) (A d) (A x + b) ↔ Illuminates K d x := by
  let e : R3 ≃ₜ R3 := A.toHomeomorph.trans (Homeomorph.addRight b)
  have he : (fun z => A z + b) = e := rfl
  constructor
  · rintro ⟨hAd_ne, t, ht, hmem⟩
    refine ⟨fun hd0 => hAd_ne (by rw [hd0, map_zero]), t, ht, ?_⟩
    rw [he, ← e.image_interior] at hmem
    rcases hmem with ⟨z, hz, hzx⟩
    have hz_eq : z = x + t • d := A.injective (by
      have h1 : A z + b = A (x + t • d) + b := by
        dsimp only [e] at hzx
        rw [map_add, map_smul]
        calc A z + b = A x + b + t • A d := hzx
          _ = A x + t • A d + b := by abel
      exact add_right_cancel h1)
    rwa [← hz_eq]
  · rintro ⟨hd_ne, t, ht, hmem⟩
    refine ⟨fun h0 => hd_ne (A.injective (by rwa [map_zero])), t, ht, ?_⟩
    rw [he, ← e.image_interior]
    refine ⟨x + t • d, hmem, ?_⟩
    show A (x + t • d) + b = A x + b + t • A d
    rw [map_add, map_smul]; abel

lemma frontier_image_affine {K : Set R3} (A : R3 ≃L[ℝ] R3) (b : R3) :
    frontier ((fun z => A z + b) '' K) = (fun z => A z + b) '' frontier K := by
  let e : R3 ≃ₜ R3 := A.toHomeomorph.trans (Homeomorph.addRight b)
  exact (e.image_frontier K).symm

/-- **3-Step Convex Box Interpolation Lemma**: If `K ⊆ ℝ³` is convex and for every sign triple
`(s0, s1, s2) ∈ {±1}³` there exists a point `p ∈ K` with `s_k * p k ≥ c` for all `k = 0, 1, 2`
(`c > 0`), then `c • unitCube ⊆ K`. -/
lemma convex_contains_box_of_corners {K : Set R3} (hK : Convex ℝ K) {c : ℝ} (hc : 0 ≤ c)
    (hcorners : ∀ s0 s1 s2 : ℝ, (s0 = 1 ∨ s0 = -1) → (s1 = 1 ∨ s1 = -1) → (s2 = 1 ∨ s2 = -1) →
      ∃ p ∈ K, s0 * p 0 ≥ c ∧ s1 * p 1 ≥ c ∧ s2 * p 2 ≥ c) :
    (fun z : R3 => c • z) '' unitCube ⊆ K := by
  rintro x ⟨z, hz, rfl⟩
  have hx0 : -c ≤ (c • z) 0 ∧ (c • z) 0 ≤ c := by
    have := abs_le.mp (hz 0)
    simp only [PiLp.smul_apply, smul_eq_mul]
    constructor <;> nlinarith
  have hx1 : -c ≤ (c • z) 1 ∧ (c • z) 1 ≤ c := by
    have := abs_le.mp (hz 1)
    simp only [PiLp.smul_apply, smul_eq_mul]
    constructor <;> nlinarith
  have hx2 : -c ≤ (c • z) 2 ∧ (c • z) 2 ≤ c := by
    have := abs_le.mp (hz 2)
    simp only [PiLp.smul_apply, smul_eq_mul]
    constructor <;> nlinarith
  -- Step 1: For each (s1, s2), interpolate along coordinate 0 to hit x_0 = (c • z) 0!
  have hstep1 : ∀ s1 s2 : ℝ, (s1 = 1 ∨ s1 = -1) → (s2 = 1 ∨ s2 = -1) →
      ∃ q ∈ K, q 0 = (c • z) 0 ∧ s1 * q 1 ≥ c ∧ s2 * q 2 ≥ c := by
    intro s1 s2 hs1 hs2
    obtain ⟨p_pos, hp_pos, hpp0, hpp1, hpp2⟩ := hcorners 1 s1 s2 (Or.inl rfl) hs1 hs2
    obtain ⟨p_neg, hp_neg, hpn0, hpn1, hpn2⟩ := hcorners (-1) s1 s2 (Or.inr rfl) hs1 hs2
    have hp0_ge : c ≤ p_pos 0 := by linarith
    have hn0_le : p_neg 0 ≤ -c := by linarith
    by_cases hden : p_pos 0 = p_neg 0
    · refine ⟨p_pos, hp_pos, ?_, hpp1, hpp2⟩; linarith
    · have hpos_gt : p_neg 0 < p_pos 0 := lt_of_le_of_ne (by linarith) (Ne.symm hden)
      let t : ℝ := ((c • z) 0 - p_neg 0) / (p_pos 0 - p_neg 0)
      have ht0 : 0 ≤ t := div_nonneg (by linarith) (by linarith)
      have ht1 : t ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      refine ⟨(1 - t) • p_neg + t • p_pos, hK hp_neg hp_pos (by linarith) ht0 (by ring), ?_, ?_, ?_⟩
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, t]
        field_simp [ne_of_gt (sub_pos.mpr hpos_gt)]; ring
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        have h1 : s1 * ((1 - t) * p_neg 1 + t * p_pos 1) =
            (1 - t) * (s1 * p_neg 1) + t * (s1 * p_pos 1) := by ring
        rw [h1]; nlinarith
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        have h2 : s2 * ((1 - t) * p_neg 2 + t * p_pos 2) =
            (1 - t) * (s2 * p_neg 2) + t * (s2 * p_pos 2) := by ring
        rw [h2]; nlinarith
  -- Step 2: For each s2, interpolate along coordinate 1 to hit x_1 = (c • z) 1!
  have hstep2 : ∀ s2 : ℝ, (s2 = 1 ∨ s2 = -1) →
      ∃ r ∈ K, r 0 = (c • z) 0 ∧ r 1 = (c • z) 1 ∧ s2 * r 2 ≥ c := by
    intro s2 hs2
    obtain ⟨q_pos, hq_pos, hqp0, hqp1, hqp2⟩ := hstep1 1 s2 (Or.inl rfl) hs2
    obtain ⟨q_neg, hq_neg, hqn0, hqn1, hqn2⟩ := hstep1 (-1) s2 (Or.inr rfl) hs2
    have hq1_ge : c ≤ q_pos 1 := by linarith
    have hq1_le : q_neg 1 ≤ -c := by linarith
    by_cases hden : q_pos 1 = q_neg 1
    · refine ⟨q_pos, hq_pos, hqp0, ?_, hqp2⟩; linarith
    · have hpos_gt : q_neg 1 < q_pos 1 := lt_of_le_of_ne (by linarith) (Ne.symm hden)
      let t : ℝ := ((c • z) 1 - q_neg 1) / (q_pos 1 - q_neg 1)
      have ht0 : 0 ≤ t := div_nonneg (by linarith) (by linarith)
      have ht1 : t ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      refine ⟨(1 - t) • q_neg + t • q_pos, hK hq_neg hq_pos (by linarith) ht0 (by ring), ?_, ?_, ?_⟩
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hqn0, hqp0]; ring
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, t]
        field_simp [ne_of_gt (sub_pos.mpr hpos_gt)]; ring
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        have h2 : s2 * ((1 - t) * q_neg 2 + t * q_pos 2) =
            (1 - t) * (s2 * q_neg 2) + t * (s2 * q_pos 2) := by ring
        rw [h2]; nlinarith
  -- Step 3: Interpolate along coordinate 2 to hit x_2 = (c • z) 2!
  obtain ⟨r_pos, hr_pos, hrp0, hrp1, hrp2⟩ := hstep2 1 (Or.inl rfl)
  obtain ⟨r_neg, hr_neg, hrn0, hrn1, hrn2⟩ := hstep2 (-1) (Or.inr rfl)
  have hr2_ge : c ≤ r_pos 2 := by linarith
  have hr2_le : r_neg 2 ≤ -c := by linarith
  by_cases hden : r_pos 2 = r_neg 2
  · have hEq : c • z = r_pos := by
      ext i; fin_cases i
      · exact hrp0.symm
      · exact hrp1.symm
      · change (c • z) 2 = r_pos 2; linarith
    show c • z ∈ K
    rwa [hEq]
  · have hpos_gt : r_neg 2 < r_pos 2 := lt_of_le_of_ne (by linarith) (Ne.symm hden)
    let t : ℝ := ((c • z) 2 - r_neg 2) / (r_pos 2 - r_neg 2)
    have ht0 : 0 ≤ t := div_nonneg (by linarith) (by linarith)
    have ht1 : t ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have hEq : c • z = (1 - t) • r_neg + t • r_pos := by
      ext i; fin_cases i
      · change (c • z) 0 = (1 - t) * r_neg 0 + t * r_pos 0; rw [hrn0, hrp0]; ring
      · change (c • z) 1 = (1 - t) * r_neg 1 + t * r_pos 1; rw [hrn1, hrp1]; ring
      · change (c • z) 2 = (1 - t) * r_neg 2 + t * r_pos 2
        dsimp only [t]; field_simp [ne_of_gt (sub_pos.mpr hpos_gt)]; ring
    show c • z ∈ K
    rw [hEq]
    exact hK hr_neg hr_pos (by linarith) ht0 (by ring)

/-! ### Part 1: Weighted `D₆^(1/4)` Directions and Localization Lemma -/

/-- The 6 weighted corner directions `D₆^(1/4)(e)` for vertical cube edge `e = (s1, s2, ±1)`
with `s1, s2 ∈ {±1}` and shrinking parameter `η = 1 / 4`. -/
def D6_z (s1 s2 : ℝ) : Fin 6 → R3 :=
  ![mk3 s1 s2 1,
    mk3 s1 s2 (-1),
    mk3 ((1 / 4 : ℝ) * s1) (-s2) 1,
    mk3 ((1 / 4 : ℝ) * s1) (-s2) (-1),
    mk3 (-s1) ((1 / 4 : ℝ) * s2) 1,
    mk3 (-s1) ((1 / 4 : ℝ) * s2) (-1)]

lemma D6_z_ne_zero {s1 s2 : ℝ} (_hs1 : s1 = 1 ∨ s1 = -1) (_hs2 : s2 = 1 ∨ s2 = -1) (i : Fin 6) :
    D6_z s1 s2 i ≠ 0 := by
  intro h0
  have h2 : D6_z s1 s2 i 2 = 0 := by rw [h0]; rfl
  fin_cases i <;> simp [D6_z] at h2

/-- The unilluminated residual of `D₆^(1/4)` on `∂K` for vertical edge `(s1, s2, ±1)`. -/
def residual_z (K : Set R3) (s1 s2 : ℝ) : Set R3 :=
  {x ∈ frontier K | ∀ i : Fin 6, ¬ Illuminates K (D6_z s1 s2 i) x}

lemma residual_z_isCompact {K : Set R3} (hK : IsConvexBody K) (_h0 : (0 : R3) ∈ interior K)
    (s1 s2 : ℝ) : IsCompact (residual_z K s1 s2) := by
  have hfr_comp : IsCompact (frontier K) :=
    hK.1.of_isClosed_subset isClosed_frontier (by rw [hK.1.isClosed.frontier_eq]; exact Set.sdiff_subset)
  refine hfr_comp.of_isClosed_subset ?_ (fun x hx => hx.1)
  have hEq : residual_z K s1 s2 =
      frontier K ∩ ⋂ i : Fin 6, {x : R3 | ¬ Illuminates K (D6_z s1 s2 i) x} := by
    ext x; simp [residual_z]
  rw [hEq]
  refine isClosed_frontier.inter (isClosed_iInter fun i => ?_)
  rw [← isOpen_compl_iff]
  rw [Metric.isOpen_iff]
  intro x hx
  simp only [mem_compl_iff, Set.mem_ofPred_eq, not_not] at hx
  -- `Illuminates K d x` is open on `ℝ³` (by openness of `interior K`).
  rcases hx with ⟨hd_ne, t, ht, hxt⟩
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hxt
  rcases hxt with ⟨δ, hδ, hball⟩
  refine ⟨δ, hδ, fun y hy => ?_⟩
  simp only [mem_compl_iff, Set.mem_ofPred_eq, not_not]
  refine ⟨hd_ne, t, ht, ?_⟩
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  refine ⟨δ - dist y x, sub_pos.mpr hy, fun z hz => hball ?_⟩
  rw [Metric.mem_ball] at hy hz ⊢
  calc dist z (x + t • D6_z s1 s2 i)
      ≤ dist z (y + t • D6_z s1 s2 i) + dist (y + t • D6_z s1 s2 i) (x + t • D6_z s1 s2 i) :=
        dist_triangle _ _ _
    _ = dist z (y + t • D6_z s1 s2 i) + dist y x := by rw [dist_add_right]
    _ < (δ - dist y x) + dist y x := by linarith
    _ = δ := sub_add_cancel δ _

/-- Fundamental `ℓ₁`-bound on `polarBody K` when `(19 / 20) • unitCube ⊆ K`:
for every `y ∈ polarBody K`, `(19 / 20) * (|y 0| + |y 1| + |y 2|) ≤ 1`. -/
lemma polar_l1_bound {K : Set R3}
    (h_inner : (fun z : R3 => ((19 : ℝ) / 20) • z) '' unitCube ⊆ K)
    {y : R3} (hy : y ∈ polarBody K) :
    ((19 : ℝ) / 20) * (|y 0| + |y 1| + |y 2|) ≤ 1 := by
  let sgn : ℝ → ℝ := fun r => if 0 ≤ r then 1 else -1
  let v : R3 := mk3 (sgn (y 0)) (sgn (y 1)) (sgn (y 2))
  have hv_cube : v ∈ unitCube := by
    intro i; fin_cases i <;> dsimp only [v, mk3, sgn] <;> split_ifs <;> norm_num
  have hmem : ((19 : ℝ) / 20) • v ∈ K := h_inner ⟨v, hv_cube, rfl⟩
  have hle := hy (((19 : ℝ) / 20) • v) hmem
  rw [real_inner_smul_right, inner_eq_sum3] at hle
  have hs : ∀ r : ℝ, r * sgn r = |r| := fun r => by
    dsimp only [sgn]; split_ifs with hr
    · rw [mul_one, abs_of_nonneg hr]
    · rw [mul_neg_one, abs_of_neg (lt_of_not_ge hr)]
  simpa [v, hs] using hle

/-- **Step 1 (Weighted `D₆^(1/4)` Localization Lemma — Positive Edge `(+1, +1, ±1)`)**:
If `(19 / 20) • unitCube ⊆ K ⊆ unitCube`, then every point `x ∈ residual_z K 1 1` satisfies
`17 / 20 < x 0` and `17 / 20 < x 1`. -/
lemma residual_z_loc_pos {K : Set R3} (hK : IsConvexBody K)
    (h_inner : (fun z : R3 => ((19 : ℝ) / 20) • z) '' unitCube ⊆ K)
    (h_outer : K ⊆ unitCube)
    {x : R3} (hx : x ∈ residual_z K 1 1) :
    (17 : ℝ) / 20 < x 0 ∧ (17 : ℝ) / 20 < x 1 := by
  have h0 : (0 : R3) ∈ interior K := zero_mem_interior_of_smul_unitCube (by norm_num) h_inner
  have hxK : x ∈ K := (hK.1.isClosed.frontier_eq ▸ hx.1).1
  have hx_cube : |x 0| ≤ 1 ∧ |x 1| ≤ 1 ∧ |x 2| ≤ 1 := (mem_unitCube_iff x).mp (h_outer hxK)
  have h_pos_bound : ∀ {y : R3}, y ∈ activeFace K x →
      let p0 := max (y 0) 0; let m0 := max (-(y 0)) 0
      let p1 := max (y 1) 0; let m1 := max (-(y 1)) 0
      let p2 := max (y 2) 0; let m2 := max (-(y 2)) 0
      ((19 : ℝ) / 20) * (p0 + m0 + p1 + m1 + p2 + m2) ≤
        y 0 * x 0 + y 1 * x 1 + y 2 * x 2 := by
    intro y hy
    have hl1 := polar_l1_bound h_inner hy.1
    have hxy : y 0 * x 0 + y 1 * x 1 + y 2 * x 2 = 1 := by rw [← inner_eq_sum3]; exact hy.2
    have habs : ∀ r : ℝ, |r| = max r 0 + max (-r) 0 := fun r => by
      rcases le_total 0 r with hr | hr
      · rw [abs_of_nonneg hr, max_eq_left hr, max_eq_right (by linarith), add_zero]
      · rw [abs_of_nonpos hr, max_eq_right hr, max_eq_left (by linarith), zero_add]
    rw [habs (y 0), habs (y 1), habs (y 2)] at hl1
    linarith
  -- Helper: if `x 0 ≤ 17/20`, one of `d_0, d_1, d_2, d_3` illuminates `x`!
  have hnot_x0 : ¬ (x 0 ≤ (17 : ℝ) / 20) := by
    intro hx0_le
    have hterm0 : ∀ y : R3, y 0 * x 0 ≤ (17 / 20 : ℝ) * max (y 0) 0 + max (-(y 0)) 0 := fun y => by
      have hx0_lo : -1 ≤ x 0 := (abs_le.mp hx_cube.1).1
      rcases le_total 0 (y 0) with hy0 | hy0
      · rw [max_eq_left hy0, max_eq_right (by linarith), add_zero]; nlinarith
      · rw [max_eq_right hy0, max_eq_left (by linarith), mul_zero, zero_add]; nlinarith
    have hdecomp : ∀ r : ℝ, r = max r 0 - max (-r) 0 := fun r => by
      rcases le_total 0 r with hr | hr
      · rw [max_eq_left hr, max_eq_right (by linarith), sub_zero]
      · rw [max_eq_right hr, max_eq_left (by linarith), zero_sub, neg_neg]
    rcases le_total (x 1) 0 with hx1 | hx1
    · rcases le_total (x 2) 0 with hx2 | hx2
      · -- Case `x 1 ≤ 0, x 2 ≤ 0`: `D6_z 1 1 0 = (1, 1, 1)` illuminates `x`!
        apply hx.2 0
        rw [illuminates_iff_activeFace hK h0 hx.1 (D6_z_ne_zero (Or.inl rfl) (Or.inl rfl) 0)]
        intro y hy
        have hmain := h_pos_bound hy
        have h0' := hterm0 y
        have h1' : y 1 * x 1 ≤ max (-(y 1)) 0 := by
          have := (abs_le.mp hx_cube.2.1).1
          rcases le_total 0 (y 1) with h | h
          · rw [max_eq_right (by linarith)]; nlinarith
          · rw [max_eq_left (by linarith)]; nlinarith
        have h2' : y 2 * x 2 ≤ max (-(y 2)) 0 := by
          have := (abs_le.mp hx_cube.2.2).1
          rcases le_total 0 (y 2) with h | h
          · rw [max_eq_right (by linarith)]; nlinarith
          · rw [max_eq_left (by linarith)]; nlinarith
        have hne : 0 < max (-(y 0)) 0 + max (-(y 1)) 0 + max (-(y 2)) 0 := by
          by_contra hle; push Not at hle
          have hxy : y 0 * x 0 + y 1 * x 1 + y 2 * x 2 = 1 := by rw [← inner_eq_sum3]; exact hy.2
          have : max (y 0) 0 ≥ 0 := le_max_right _ _
          have : max (y 1) 0 ≥ 0 := le_max_right _ _
          have : max (y 2) 0 ≥ 0 := le_max_right _ _
          have : max (-(y 0)) 0 ≥ 0 := le_max_right _ _
          have : max (-(y 1)) 0 ≥ 0 := le_max_right _ _
          have : max (-(y 2)) 0 ≥ 0 := le_max_right _ _
          linarith
        rw [inner_eq_sum3]
        simp only [D6_z, Matrix.cons_val_zero, mk3_0, mk3_1, mk3_2, mul_one]
        have hd0 := hdecomp (y 0); have hd1 := hdecomp (y 1); have hd2 := hdecomp (y 2)
        have : max (y 0) 0 ≥ 0 := le_max_right _ _
        have : max (y 1) 0 ≥ 0 := le_max_right _ _
        have : max (y 2) 0 ≥ 0 := le_max_right _ _
        linarith
      · -- Case `x 1 ≤ 0, x 2 ≥ 0`: `D6_z 1 1 1 = (1, 1, -1)` illuminates `x`!
        apply hx.2 1
        rw [illuminates_iff_activeFace hK h0 hx.1 (D6_z_ne_zero (Or.inl rfl) (Or.inl rfl) 1)]
        intro y hy
        have hmain := h_pos_bound hy
        have h0' := hterm0 y
        have h1' : y 1 * x 1 ≤ max (-(y 1)) 0 := by
          have := (abs_le.mp hx_cube.2.1).1
          rcases le_total 0 (y 1) with h | h
          · rw [max_eq_right (by linarith)]; nlinarith
          · rw [max_eq_left (by linarith)]; nlinarith
        have h2' : y 2 * x 2 ≤ max (y 2) 0 := by
          have := (abs_le.mp hx_cube.2.2).2
          rcases le_total 0 (y 2) with h | h
          · rw [max_eq_left h]; nlinarith
          · rw [max_eq_right h]; nlinarith
        have hne : 0 < max (-(y 0)) 0 + max (-(y 1)) 0 + max (y 2) 0 := by
          by_contra hle; push Not at hle
          have hxy : y 0 * x 0 + y 1 * x 1 + y 2 * x 2 = 1 := by rw [← inner_eq_sum3]; exact hy.2
          have : max (y 0) 0 ≥ 0 := le_max_right _ _
          have : max (y 1) 0 ≥ 0 := le_max_right _ _
          have : max (y 2) 0 ≥ 0 := le_max_right _ _
          have : max (-(y 0)) 0 ≥ 0 := le_max_right _ _
          have : max (-(y 1)) 0 ≥ 0 := le_max_right _ _
          have : max (-(y 2)) 0 ≥ 0 := le_max_right _ _
          linarith
        rw [inner_eq_sum3]
        simp only [D6_z, Matrix.cons_val_one, Matrix.cons_val_zero, mk3_0, mk3_1, mk3_2,
          mul_one, mul_neg_one]
        have hd0 := hdecomp (y 0); have hd1 := hdecomp (y 1); have hd2 := hdecomp (y 2)
        have : max (y 0) 0 ≥ 0 := le_max_right _ _
        have : max (y 1) 0 ≥ 0 := le_max_right _ _
        have : max (-(y 2)) 0 ≥ 0 := le_max_right _ _
        linarith
    · rcases le_total (x 2) 0 with hx2 | hx2
      · -- Case `x 1 ≥ 0, x 2 ≤ 0`: `D6_z 1 1 2 = (1/4, -1, 1)` illuminates `x`!
        apply hx.2 2
        rw [illuminates_iff_activeFace hK h0 hx.1 (D6_z_ne_zero (Or.inl rfl) (Or.inl rfl) 2)]
        intro y hy
        have hmain := h_pos_bound hy
        have h0' := hterm0 y
        have h1' : y 1 * x 1 ≤ max (y 1) 0 := by
          have := (abs_le.mp hx_cube.2.1).2
          rcases le_total 0 (y 1) with h | h
          · rw [max_eq_left h]; nlinarith
          · rw [max_eq_right h]; nlinarith
        have h2' : y 2 * x 2 ≤ max (-(y 2)) 0 := by
          have := (abs_le.mp hx_cube.2.2).1
          rcases le_total 0 (y 2) with h | h
          · rw [max_eq_right (by linarith)]; nlinarith
          · rw [max_eq_left (by linarith)]; nlinarith
        have hne : 0 < max (-(y 0)) 0 + max (y 1) 0 + max (-(y 2)) 0 := by
          by_contra hle; push Not at hle
          have hxy : y 0 * x 0 + y 1 * x 1 + y 2 * x 2 = 1 := by rw [← inner_eq_sum3]; exact hy.2
          have : max (y 0) 0 ≥ 0 := le_max_right _ _
          have : max (y 1) 0 ≥ 0 := le_max_right _ _
          have : max (y 2) 0 ≥ 0 := le_max_right _ _
          have : max (-(y 0)) 0 ≥ 0 := le_max_right _ _
          have : max (-(y 1)) 0 ≥ 0 := le_max_right _ _
          have : max (-(y 2)) 0 ≥ 0 := le_max_right _ _
          linarith
        rw [inner_eq_sum3]
        change y 0 * ((1 / 4 : ℝ) * 1) + y 1 * (-1) + y 2 * 1 < 0
        have hd0 := hdecomp (y 0); have hd1 := hdecomp (y 1); have hd2 := hdecomp (y 2)
        have : max (y 0) 0 ≥ 0 := le_max_right _ _; have : max (-(y 0)) 0 ≥ 0 := le_max_right _ _
        have : max (y 1) 0 ≥ 0 := le_max_right _ _; have : max (-(y 1)) 0 ≥ 0 := le_max_right _ _
        have : max (y 2) 0 ≥ 0 := le_max_right _ _; have : max (-(y 2)) 0 ≥ 0 := le_max_right _ _
        linarith
      · -- Case `x 1 ≥ 0, x 2 ≥ 0`: `D6_z 1 1 3 = (1/4, -1, -1)` illuminates `x`!
        apply hx.2 3
        rw [illuminates_iff_activeFace hK h0 hx.1 (D6_z_ne_zero (Or.inl rfl) (Or.inl rfl) 3)]
        intro y hy
        have hmain := h_pos_bound hy
        have h0' := hterm0 y
        have h1' : y 1 * x 1 ≤ max (y 1) 0 := by
          have := (abs_le.mp hx_cube.2.1).2
          rcases le_total 0 (y 1) with h | h
          · rw [max_eq_left h]; nlinarith
          · rw [max_eq_right h]; nlinarith
        have h2' : y 2 * x 2 ≤ max (y 2) 0 := by
          have := (abs_le.mp hx_cube.2.2).2
          rcases le_total 0 (y 2) with h | h
          · rw [max_eq_left h]; nlinarith
          · rw [max_eq_right h]; nlinarith
        have hne : 0 < max (-(y 0)) 0 + max (y 1) 0 + max (y 2) 0 := by
          by_contra hle; push Not at hle
          have hxy : y 0 * x 0 + y 1 * x 1 + y 2 * x 2 = 1 := by rw [← inner_eq_sum3]; exact hy.2
          have : max (y 0) 0 ≥ 0 := le_max_right _ _
          have : max (y 1) 0 ≥ 0 := le_max_right _ _
          have : max (y 2) 0 ≥ 0 := le_max_right _ _
          have : max (-(y 0)) 0 ≥ 0 := le_max_right _ _
          have : max (-(y 1)) 0 ≥ 0 := le_max_right _ _
          have : max (-(y 2)) 0 ≥ 0 := le_max_right _ _
          linarith
        rw [inner_eq_sum3]
        change y 0 * ((1 / 4 : ℝ) * 1) + y 1 * (-1) + y 2 * (-1) < 0
        have hd0 := hdecomp (y 0); have hd1 := hdecomp (y 1); have hd2 := hdecomp (y 2)
        have : max (y 0) 0 ≥ 0 := le_max_right _ _; have : max (-(y 0)) 0 ≥ 0 := le_max_right _ _
        have : max (y 1) 0 ≥ 0 := le_max_right _ _; have : max (-(y 1)) 0 ≥ 0 := le_max_right _ _
        have : max (y 2) 0 ≥ 0 := le_max_right _ _; have : max (-(y 2)) 0 ≥ 0 := le_max_right _ _
        linarith
  -- Symmetrically, if `x 1 ≤ 17/20`, one of `d_0, d_1, d_4, d_5` illuminates `x`!
  have hnot_x1 : ¬ (x 1 ≤ (17 : ℝ) / 20) := by
    intro hx1_le
    have hterm1 : ∀ y : R3, y 1 * x 1 ≤ (17 / 20 : ℝ) * max (y 1) 0 + max (-(y 1)) 0 := fun y => by
      have hx1_lo : -1 ≤ x 1 := (abs_le.mp hx_cube.2.1).1
      rcases le_total 0 (y 1) with hy1 | hy1
      · rw [max_eq_left hy1, max_eq_right (by linarith), add_zero]; nlinarith
      · rw [max_eq_right hy1, max_eq_left (by linarith), mul_zero, zero_add]; nlinarith
    have hdecomp : ∀ r : ℝ, r = max r 0 - max (-r) 0 := fun r => by
      rcases le_total 0 r with hr | hr
      · rw [max_eq_left hr, max_eq_right (by linarith), sub_zero]
      · rw [max_eq_right hr, max_eq_left (by linarith), zero_sub, neg_neg]
    rcases le_total (x 0) 0 with hx0 | hx0
    · rcases le_total (x 2) 0 with hx2 | hx2
      · apply hx.2 0
        rw [illuminates_iff_activeFace hK h0 hx.1 (D6_z_ne_zero (Or.inl rfl) (Or.inl rfl) 0)]
        intro y hy
        have hmain := h_pos_bound hy; have h1' := hterm1 y
        have h0' : y 0 * x 0 ≤ max (-(y 0)) 0 := by
          have := (abs_le.mp hx_cube.1).1
          rcases le_total 0 (y 0) with h | h
          · rw [max_eq_right (by linarith)]; nlinarith
          · rw [max_eq_left (by linarith)]; nlinarith
        have h2' : y 2 * x 2 ≤ max (-(y 2)) 0 := by
          have := (abs_le.mp hx_cube.2.2).1
          rcases le_total 0 (y 2) with h | h
          · rw [max_eq_right (by linarith)]; nlinarith
          · rw [max_eq_left (by linarith)]; nlinarith
        have hne : 0 < max (-(y 0)) 0 + max (-(y 1)) 0 + max (-(y 2)) 0 := by
          by_contra hle; push Not at hle
          have hxy : y 0 * x 0 + y 1 * x 1 + y 2 * x 2 = 1 := by rw [← inner_eq_sum3]; exact hy.2
          have : max (y 0) 0 ≥ 0 := le_max_right _ _; have : max (y 1) 0 ≥ 0 := le_max_right _ _
          have : max (y 2) 0 ≥ 0 := le_max_right _ _; have : max (-(y 0)) 0 ≥ 0 := le_max_right _ _
          have : max (-(y 1)) 0 ≥ 0 := le_max_right _ _; have : max (-(y 2)) 0 ≥ 0 := le_max_right _ _
          linarith
        rw [inner_eq_sum3]
        simp only [D6_z, Matrix.cons_val_zero, mk3_0, mk3_1, mk3_2, mul_one]
        have hd0 := hdecomp (y 0); have hd1 := hdecomp (y 1); have hd2 := hdecomp (y 2)
        have : max (y 0) 0 ≥ 0 := le_max_right _ _; have : max (y 1) 0 ≥ 0 := le_max_right _ _
        have : max (y 2) 0 ≥ 0 := le_max_right _ _; linarith
      · apply hx.2 1
        rw [illuminates_iff_activeFace hK h0 hx.1 (D6_z_ne_zero (Or.inl rfl) (Or.inl rfl) 1)]
        intro y hy
        have hmain := h_pos_bound hy; have h1' := hterm1 y
        have h0' : y 0 * x 0 ≤ max (-(y 0)) 0 := by
          have := (abs_le.mp hx_cube.1).1
          rcases le_total 0 (y 0) with h | h
          · rw [max_eq_right (by linarith)]; nlinarith
          · rw [max_eq_left (by linarith)]; nlinarith
        have h2' : y 2 * x 2 ≤ max (y 2) 0 := by
          have := (abs_le.mp hx_cube.2.2).2
          rcases le_total 0 (y 2) with h | h
          · rw [max_eq_left h]; nlinarith
          · rw [max_eq_right h]; nlinarith
        have hne : 0 < max (-(y 0)) 0 + max (-(y 1)) 0 + max (y 2) 0 := by
          by_contra hle; push Not at hle
          have hxy : y 0 * x 0 + y 1 * x 1 + y 2 * x 2 = 1 := by rw [← inner_eq_sum3]; exact hy.2
          have : max (y 0) 0 ≥ 0 := le_max_right _ _; have : max (y 1) 0 ≥ 0 := le_max_right _ _
          have : max (y 2) 0 ≥ 0 := le_max_right _ _; have : max (-(y 0)) 0 ≥ 0 := le_max_right _ _
          have : max (-(y 1)) 0 ≥ 0 := le_max_right _ _; have : max (-(y 2)) 0 ≥ 0 := le_max_right _ _
          linarith
        rw [inner_eq_sum3]
        simp only [D6_z, Matrix.cons_val_one, Matrix.cons_val_zero, mk3_0, mk3_1, mk3_2,
          mul_one, mul_neg_one]
        have hd0 := hdecomp (y 0); have hd1 := hdecomp (y 1); have hd2 := hdecomp (y 2)
        have : max (y 0) 0 ≥ 0 := le_max_right _ _; have : max (y 1) 0 ≥ 0 := le_max_right _ _
        have : max (-(y 2)) 0 ≥ 0 := le_max_right _ _; linarith
    · rcases le_total (x 2) 0 with hx2 | hx2
      · apply hx.2 4
        rw [illuminates_iff_activeFace hK h0 hx.1 (D6_z_ne_zero (Or.inl rfl) (Or.inl rfl) 4)]
        intro y hy
        have hmain := h_pos_bound hy; have h1' := hterm1 y
        have h0' : y 0 * x 0 ≤ max (y 0) 0 := by
          have := (abs_le.mp hx_cube.1).2
          rcases le_total 0 (y 0) with h | h
          · rw [max_eq_left h]; nlinarith
          · rw [max_eq_right h]; nlinarith
        have h2' : y 2 * x 2 ≤ max (-(y 2)) 0 := by
          have := (abs_le.mp hx_cube.2.2).1
          rcases le_total 0 (y 2) with h | h
          · rw [max_eq_right (by linarith)]; nlinarith
          · rw [max_eq_left (by linarith)]; nlinarith
        have hne : 0 < max (y 0) 0 + max (-(y 1)) 0 + max (-(y 2)) 0 := by
          by_contra hle; push Not at hle
          have hxy : y 0 * x 0 + y 1 * x 1 + y 2 * x 2 = 1 := by rw [← inner_eq_sum3]; exact hy.2
          have : max (y 0) 0 ≥ 0 := le_max_right _ _; have : max (y 1) 0 ≥ 0 := le_max_right _ _
          have : max (y 2) 0 ≥ 0 := le_max_right _ _; have : max (-(y 0)) 0 ≥ 0 := le_max_right _ _
          have : max (-(y 1)) 0 ≥ 0 := le_max_right _ _; have : max (-(y 2)) 0 ≥ 0 := le_max_right _ _
          linarith
        rw [inner_eq_sum3]
        change y 0 * (-1) + y 1 * ((1 / 4 : ℝ) * 1) + y 2 * 1 < 0
        have hd0 := hdecomp (y 0); have hd1 := hdecomp (y 1); have hd2 := hdecomp (y 2)
        have : max (y 0) 0 ≥ 0 := le_max_right _ _; have : max (-(y 0)) 0 ≥ 0 := le_max_right _ _
        have : max (y 1) 0 ≥ 0 := le_max_right _ _; have : max (-(y 1)) 0 ≥ 0 := le_max_right _ _
        have : max (y 2) 0 ≥ 0 := le_max_right _ _; have : max (-(y 2)) 0 ≥ 0 := le_max_right _ _
        linarith
      · apply hx.2 5
        rw [illuminates_iff_activeFace hK h0 hx.1 (D6_z_ne_zero (Or.inl rfl) (Or.inl rfl) 5)]
        intro y hy
        have hmain := h_pos_bound hy; have h1' := hterm1 y
        have h0' : y 0 * x 0 ≤ max (y 0) 0 := by
          have := (abs_le.mp hx_cube.1).2
          rcases le_total 0 (y 0) with h | h
          · rw [max_eq_left h]; nlinarith
          · rw [max_eq_right h]; nlinarith
        have h2' : y 2 * x 2 ≤ max (y 2) 0 := by
          have := (abs_le.mp hx_cube.2.2).2
          rcases le_total 0 (y 2) with h | h
          · rw [max_eq_left h]; nlinarith
          · rw [max_eq_right h]; nlinarith
        have hne : 0 < max (y 0) 0 + max (-(y 1)) 0 + max (y 2) 0 := by
          by_contra hle; push Not at hle
          have hxy : y 0 * x 0 + y 1 * x 1 + y 2 * x 2 = 1 := by rw [← inner_eq_sum3]; exact hy.2
          have : max (y 0) 0 ≥ 0 := le_max_right _ _; have : max (y 1) 0 ≥ 0 := le_max_right _ _
          have : max (y 2) 0 ≥ 0 := le_max_right _ _; have : max (-(y 0)) 0 ≥ 0 := le_max_right _ _
          have : max (-(y 1)) 0 ≥ 0 := le_max_right _ _; have : max (-(y 2)) 0 ≥ 0 := le_max_right _ _
          linarith
        rw [inner_eq_sum3]
        change y 0 * (-1) + y 1 * ((1 / 4 : ℝ) * 1) + y 2 * (-1) < 0
        have hd0 := hdecomp (y 0); have hd1 := hdecomp (y 1); have hd2 := hdecomp (y 2)
        have : max (y 0) 0 ≥ 0 := le_max_right _ _; have : max (-(y 0)) 0 ≥ 0 := le_max_right _ _
        have : max (y 1) 0 ≥ 0 := le_max_right _ _; have : max (-(y 1)) 0 ≥ 0 := le_max_right _ _
        have : max (y 2) 0 ≥ 0 := le_max_right _ _; have : max (-(y 2)) 0 ≥ 0 := le_max_right _ _
        linarith
  exact ⟨lt_of_not_ge hnot_x0, lt_of_not_ge hnot_x1⟩

/-- Localization on all 4 vertical edges `(s1, s2, ±1)` by sign-flip symmetry. -/
lemma residual_z_loc {K : Set R3} (hK : IsConvexBody K)
    (h_inner : (fun z : R3 => ((19 : ℝ) / 20) • z) '' unitCube ⊆ K)
    (h_outer : K ⊆ unitCube)
    {s1 s2 : ℝ} (hs1 : s1 = 1 ∨ s1 = -1) (hs2 : s2 = 1 ∨ s2 = -1)
    {x : R3} (hx : x ∈ residual_z K s1 s2) :
    (17 : ℝ) / 20 < s1 * x 0 ∧ (17 : ℝ) / 20 < s2 * x 1 := by
  have hs1sq : s1 * s1 = 1 := by rcases hs1 with rfl | rfl <;> norm_num
  have hs2sq : s2 * s2 = 1 := by rcases hs2 with rfl | rfl <;> norm_num
  let F := signFlipEquiv s1 s2 1 hs1sq hs2sq (by norm_num)
  have hF_cube : F '' unitCube = unitCube := signFlip_image_unitCube hs1sq hs2sq (by norm_num)
  have hFK : IsConvexBody (F '' K) := John.isConvexBody_image_linearEquiv hK F
  have hF_in : (fun z : R3 => ((19 : ℝ) / 20) • z) '' unitCube ⊆ F '' K := by
    rw [← linearEquiv_image_smul_unitCube hF_cube]; exact image_mono h_inner
  have hF_out : F '' K ⊆ unitCube := by
    rw [← hF_cube]; exact image_mono h_outer
  have hFx_res : F x ∈ residual_z (F '' K) 1 1 := by
    refine ⟨?_, fun i hi => hx.2 i ?_⟩
    · have := frontier_image_affine (K := K) F 0
      simp only [add_zero] at this
      rw [this]; exact mem_image_of_mem F hx.1
    · have hF_dir : F (D6_z s1 s2 i) = D6_z 1 1 i := by
        fin_cases i <;> ext j <;> fin_cases j <;>
          simp [F, signFlipEquiv, D6_z, mk3] <;>
          nlinarith [hs1sq, hs2sq]
      rw [← hF_dir] at hi
      have hiff := illuminates_image_affine_iff (K := K) F 0 (D6_z s1 s2 i) x
      simp only [add_zero] at hiff
      exact hiff.mp hi
  have hloc := residual_z_loc_pos hFK hF_in hF_out hFx_res
  simpa [F, signFlipEquiv, mk3] using hloc

/-- Any horizontal active functional (`y 2 = 0`) at `x ∈ residual_z K s1 s2` satisfies
`s1 * y 0 + s2 * y 1 > 0`. -/
lemma horizontal_active_pos {K : Set R3}
    (h_inner : (fun z : R3 => ((19 : ℝ) / 20) • z) '' unitCube ⊆ K)
    (h_outer : K ⊆ unitCube)
    {s1 s2 : ℝ} (hs1 : s1 = 1 ∨ s1 = -1) (hs2 : s2 = 1 ∨ s2 = -1)
    {x y : R3} (hxK : x ∈ K) (hy : y ∈ activeFace K x)
    (hx0 : (17 : ℝ) / 20 < s1 * x 0) (hx1 : (17 : ℝ) / 20 < s2 * x 1) (hy2 : y 2 = 0) :
    0 < s1 * y 0 + s2 * y 1 := by
  have hl1 := polar_l1_bound h_inner hy.1
  have hxy : y 0 * x 0 + y 1 * x 1 = 1 := by
    have := hy.2; rw [inner_eq_sum3, hy2, zero_mul, add_zero] at this; exact this
  have hx_cube := (mem_unitCube_iff x).mp (h_outer hxK)
  have hs1sq : s1 * s1 = 1 := by rcases hs1 with rfl | rfl <;> norm_num
  have hs2sq : s2 * s2 = 1 := by rcases hs2 with rfl | rfl <;> norm_num
  have h0_le : s1 * x 0 ≤ 1 := by
    rcases hs1 with rfl | rfl <;> linarith [abs_le.mp hx_cube.1]
  have h1_le : s2 * x 1 ≤ 1 := by
    rcases hs2 with rfl | rfl <;> linarith [abs_le.mp hx_cube.2.1]
  have hy0_eq : y 0 * x 0 = (s1 * y 0) * (s1 * x 0) := by
    calc y 0 * x 0 = (s1 * s1) * (y 0 * x 0) := by rw [hs1sq, one_mul]
      _ = (s1 * y 0) * (s1 * x 0) := by ring
  have hy1_eq : y 1 * x 1 = (s2 * y 1) * (s2 * x 1) := by
    calc y 1 * x 1 = (s2 * s2) * (y 1 * x 1) := by rw [hs2sq, one_mul]
      _ = (s2 * y 1) * (s2 * x 1) := by ring
  have habs0 : |y 0| = |s1 * y 0| := by
    rw [abs_mul]; rcases hs1 with rfl | rfl <;> simp
  have habs1 : |y 1| = |s2 * y 1| := by
    rw [abs_mul]; rcases hs2 with rfl | rfl <;> simp
  rw [hy2, abs_zero, add_zero, habs0, habs1] at hl1
  rw [hy0_eq, hy1_eq] at hxy
  have ha0 : (s1 * y 0) * (s1 * x 0) ≤ max (s1 * y 0) 0 := by
    rcases le_total 0 (s1 * y 0) with h | h
    · rw [max_eq_left h]; nlinarith
    · rw [max_eq_right h]; nlinarith
  have ha1 : (s2 * y 1) * (s2 * x 1) ≤ max (s2 * y 1) 0 := by
    rcases le_total 0 (s2 * y 1) with h | h
    · rw [max_eq_left h]; nlinarith
    · rw [max_eq_right h]; nlinarith
  have hdec : ∀ r : ℝ, |r| = max r 0 + max (-r) 0 ∧ r = max r 0 - max (-r) 0 := fun r => by
    rcases le_total 0 r with hr | hr
    · exact ⟨by rw [abs_of_nonneg hr, max_eq_left hr, max_eq_right (by linarith), add_zero],
             by rw [max_eq_left hr, max_eq_right (by linarith), sub_zero]⟩
    · exact ⟨by rw [abs_of_nonpos hr, max_eq_right hr, max_eq_left (by linarith), zero_add],
             by rw [max_eq_right hr, max_eq_left (by linarith), zero_sub, neg_neg]⟩
  obtain ⟨hab0, hd0⟩ := hdec (s1 * y 0)
  obtain ⟨hab1, hd1⟩ := hdec (s2 * y 1)
  have : max (s1 * y 0) 0 ≥ 0 := le_max_right _ _
  have : max (s2 * y 1) 0 ≥ 0 := le_max_right _ _
  have : max (-(s1 * y 0)) 0 ≥ 0 := le_max_right _ _
  have : max (-(s2 * y 1)) 0 ≥ 0 := le_max_right _ _
  linarith

/-! ### Part 2: 4-Corner Cyclic-Monotonicity Coercivity Lemma (`r = 3 / 20`) -/

private lemma four_corner_diff_bounds {a0x a0y a1x a1y a2x a2y a3x a3y M : ℝ}
    (hM : 0 ≤ M)
    (heR : -((9 : ℝ) / 40) * M ≤ a0y - a3y)
    (heL : -((9 : ℝ) / 40) * M ≤ a1y - a2y)
    (heT : -((9 : ℝ) / 40) * M ≤ a0x - a1x)
    (heB : -((9 : ℝ) / 40) * M ≤ a3x - a2x)
    (hd1 : -((3 : ℝ) / 10) * M ≤ (a0x - a2x) + (a0y - a2y))
    (hd2 : -((3 : ℝ) / 10) * M ≤ (a3x - a1x) - (a3y - a1y))
    (hcp : -((9 : ℝ) / 20) * M ≤ (a0x - a2x) + (a1y - a3y))
    (hcm : -((9 : ℝ) / 20) * M ≤ (a0y - a2y) + (a3x - a1x)) :
    let S := (a0x + a0y) + (-a1x + a1y) + (-a2x - a2y) + (a3x - a3y)
    let ax : Fin 4 → ℝ := ![a0x, a1x, a2x, a3x]
    let ay : Fin 4 → ℝ := ![a0y, a1y, a2y, a3y]
    (∀ i j : Fin 4, ax i - ax j ≤ S + ((9 : ℝ) / 10) * M) ∧
    (∀ i j : Fin 4, ay i - ay j ≤ S + ((9 : ℝ) / 10) * M) := by
  intro S ax ay
  constructor <;> (intro i j; fin_cases i <;> fin_cases j <;> simp [S, ax, ay] <;> linarith)

private lemma four_corner_diff_bounds_sharp {a0x a0y a1x a1y a2x a2y a3x a3y M : ℝ}
    (hM : 0 ≤ M)
    (hS : 0 ≤ (a0x + a0y) + (-a1x + a1y) + (-a2x - a2y) + (a3x - a3y))
    (heR : -((9 : ℝ) / 40) * M ≤ a0y - a3y)
    (heL : -((9 : ℝ) / 40) * M ≤ a1y - a2y)
    (heT : -((9 : ℝ) / 40) * M ≤ a0x - a1x)
    (heB : -((9 : ℝ) / 40) * M ≤ a3x - a2x)
    (hd1 : -((3 : ℝ) / 10) * M ≤ (a0x - a2x) + (a0y - a2y))
    (hd2 : -((3 : ℝ) / 10) * M ≤ (a3x - a1x) - (a3y - a1y))
    (hcp : -((9 : ℝ) / 20) * M ≤ (a0x - a2x) + (a1y - a3y))
    (hcm : -((9 : ℝ) / 20) * M ≤ (a0y - a2y) + (a3x - a1x)) :
    let S := (a0x + a0y) + (-a1x + a1y) + (-a2x - a2y) + (a3x - a3y)
    let ax : Fin 4 → ℝ := ![a0x, a1x, a2x, a3x]
    let ay : Fin 4 → ℝ := ![a0y, a1y, a2y, a3y]
    (∀ i j : Fin 4, ax i - ax j ≤ S + ((33 : ℝ) / 40) * M) ∧
    (∀ i j : Fin 4, ay i - ay j ≤ S + ((33 : ℝ) / 40) * M) := by
  intro S ax ay
  constructor <;> (intro i j; fin_cases i <;> fin_cases j <;> simp [S, ax, ay] <;> linarith)

private lemma four_corner_cycle_bounds (a q : Fin 4 → ℝ × ℝ) (midx midy M : ℝ)
    (hM_nonneg : 0 ≤ M)
    (hmid_x : ∀ i : Fin 4, |(a i).1 - midx| ≤ M / 2)
    (hmid_y : ∀ i : Fin 4, |(a i).2 - midy| ≤ M / 2)
    (hq0 : (17 : ℝ) / 20 ≤ (q 0).1 ∧ (q 0).1 ≤ 1 ∧ (17 : ℝ) / 20 ≤ (q 0).2 ∧ (q 0).2 ≤ 1)
    (hq1 : -1 ≤ (q 1).1 ∧ (q 1).1 ≤ -(17 : ℝ) / 20 ∧ (17 : ℝ) / 20 ≤ (q 1).2 ∧ (q 1).2 ≤ 1)
    (hq2 : -1 ≤ (q 2).1 ∧ (q 2).1 ≤ -(17 : ℝ) / 20 ∧ -1 ≤ (q 2).2 ∧ (q 2).2 ≤ -(17 : ℝ) / 20)
    (hq3 : (17 : ℝ) / 20 ≤ (q 3).1 ∧ (q 3).1 ≤ 1 ∧ -1 ≤ (q 3).2 ∧ (q 3).2 ≤ -(17 : ℝ) / 20)
    (hCp : 0 ≤
      (a 0).1 * ((q 0).1 - (q 1).1) + (a 0).2 * ((q 0).2 - (q 1).2) +
      (a 1).1 * ((q 1).1 - (q 2).1) + (a 1).2 * ((q 1).2 - (q 2).2) +
      (a 2).1 * ((q 2).1 - (q 3).1) + (a 2).2 * ((q 2).2 - (q 3).2) +
      (a 3).1 * ((q 3).1 - (q 0).1) + (a 3).2 * ((q 3).2 - (q 0).2))
    (hCm : 0 ≤
      (a 0).1 * ((q 0).1 - (q 3).1) + (a 0).2 * ((q 0).2 - (q 3).2) +
      (a 3).1 * ((q 3).1 - (q 2).1) + (a 3).2 * ((q 3).2 - (q 2).2) +
      (a 2).1 * ((q 2).1 - (q 1).1) + (a 2).2 * ((q 2).2 - (q 1).2) +
      (a 1).1 * ((q 1).1 - (q 0).1) + (a 1).2 * ((q 1).2 - (q 0).2)) :
    -((9 : ℝ) / 20) * M ≤ ((a 0).1 - (a 2).1) + ((a 1).2 - (a 3).2) ∧
    -((9 : ℝ) / 20) * M ≤ ((a 0).2 - (a 2).2) + ((a 3).1 - (a 1).1) := by
  have hmul_abs : ∀ u v b c : ℝ, |u| ≤ b → |v| ≤ c → 0 ≤ b → 0 ≤ c → u * v ≤ b * c :=
    fun u v b c hu hv hb _ => (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul hu hv (abs_nonneg _) hb)
  have hM2 : 0 ≤ M / 2 := by linarith
  constructor
  · have hx01 : |((q 0).1 - (q 1).1) - 2| ≤ 6 / 20 := by rw [abs_le]; constructor <;> linarith [hq0.1, hq0.2.1, hq1.1, hq1.2.1]
    have hy01 : |((q 0).2 - (q 1).2)| ≤ 3 / 20 := by rw [abs_le]; constructor <;> linarith [hq0.2.2.1, hq0.2.2.2, hq1.2.2.1, hq1.2.2.2]
    have hx12 : |((q 1).1 - (q 2).1)| ≤ 3 / 20 := by rw [abs_le]; constructor <;> linarith [hq1.1, hq1.2.1, hq2.1, hq2.2.1]
    have hy12 : |((q 1).2 - (q 2).2) - 2| ≤ 6 / 20 := by rw [abs_le]; constructor <;> linarith [hq1.2.2.1, hq1.2.2.2, hq2.2.2.1, hq2.2.2.2]
    have hx23 : |((q 2).1 - (q 3).1) + 2| ≤ 6 / 20 := by rw [abs_le]; constructor <;> linarith [hq2.1, hq2.2.1, hq3.1, hq3.2.1]
    have hy23 : |((q 2).2 - (q 3).2)| ≤ 3 / 20 := by rw [abs_le]; constructor <;> linarith [hq2.2.2.1, hq2.2.2.2, hq3.2.2.1, hq3.2.2.2]
    have hx30 : |((q 3).1 - (q 0).1)| ≤ 3 / 20 := by rw [abs_le]; constructor <;> linarith [hq3.1, hq3.2.1, hq0.1, hq0.2.1]
    have hy30 : |((q 3).2 - (q 0).2) + 2| ≤ 6 / 20 := by rw [abs_le]; constructor <;> linarith [hq3.2.2.1, hq3.2.2.2, hq0.2.2.1, hq0.2.2.2]
    have t1 := hmul_abs _ _ (M / 2) (6 / 20) (hmid_x 0) hx01 hM2 (by norm_num)
    have t2 := hmul_abs _ _ (M / 2) (3 / 20) (hmid_y 0) hy01 hM2 (by norm_num)
    have t3 := hmul_abs _ _ (M / 2) (3 / 20) (hmid_x 1) hx12 hM2 (by norm_num)
    have t4 := hmul_abs _ _ (M / 2) (6 / 20) (hmid_y 1) hy12 hM2 (by norm_num)
    have t5 := hmul_abs _ _ (M / 2) (6 / 20) (hmid_x 2) hx23 hM2 (by norm_num)
    have t6 := hmul_abs _ _ (M / 2) (3 / 20) (hmid_y 2) hy23 hM2 (by norm_num)
    have t7 := hmul_abs _ _ (M / 2) (3 / 20) (hmid_x 3) hx30 hM2 (by norm_num)
    have t8 := hmul_abs _ _ (M / 2) (6 / 20) (hmid_y 3) hy30 hM2 (by norm_num)
    have hid :
        (a 0).1 * ((q 0).1 - (q 1).1) + (a 0).2 * ((q 0).2 - (q 1).2) +
        (a 1).1 * ((q 1).1 - (q 2).1) + (a 1).2 * ((q 1).2 - (q 2).2) +
        (a 2).1 * ((q 2).1 - (q 3).1) + (a 2).2 * ((q 2).2 - (q 3).2) +
        (a 3).1 * ((q 3).1 - (q 0).1) + (a 3).2 * ((q 3).2 - (q 0).2) =
        2 * (((a 0).1 - (a 2).1) + ((a 1).2 - (a 3).2)) +
        ((a 0).1 - midx) * (((q 0).1 - (q 1).1) - 2) + ((a 0).2 - midy) * ((q 0).2 - (q 1).2) +
        ((a 1).1 - midx) * ((q 1).1 - (q 2).1) + ((a 1).2 - midy) * (((q 1).2 - (q 2).2) - 2) +
        ((a 2).1 - midx) * (((q 2).1 - (q 3).1) + 2) + ((a 2).2 - midy) * ((q 2).2 - (q 3).2) +
        ((a 3).1 - midx) * ((q 3).1 - (q 0).1) + ((a 3).2 - midy) * (((q 3).2 - (q 0).2) + 2) := by ring
    linarith [hCp, hid, t1, t2, t3, t4, t5, t6, t7, t8]
  · have hx03 : |((q 0).1 - (q 3).1)| ≤ 3 / 20 := by rw [abs_le]; constructor <;> linarith [hq0.1, hq0.2.1, hq3.1, hq3.2.1]
    have hy03 : |((q 0).2 - (q 3).2) - 2| ≤ 6 / 20 := by rw [abs_le]; constructor <;> linarith [hq0.2.2.1, hq0.2.2.2, hq3.2.2.1, hq3.2.2.2]
    have hx32 : |((q 3).1 - (q 2).1) - 2| ≤ 6 / 20 := by rw [abs_le]; constructor <;> linarith [hq3.1, hq3.2.1, hq2.1, hq2.2.1]
    have hy32 : |((q 3).2 - (q 2).2)| ≤ 3 / 20 := by rw [abs_le]; constructor <;> linarith [hq3.2.2.1, hq3.2.2.2, hq2.2.2.1, hq2.2.2.2]
    have hx21 : |((q 2).1 - (q 1).1)| ≤ 3 / 20 := by rw [abs_le]; constructor <;> linarith [hq2.1, hq2.2.1, hq1.1, hq1.2.1]
    have hy21 : |((q 2).2 - (q 1).2) + 2| ≤ 6 / 20 := by rw [abs_le]; constructor <;> linarith [hq2.2.2.1, hq2.2.2.2, hq1.2.2.1, hq1.2.2.2]
    have hx10 : |((q 1).1 - (q 0).1) + 2| ≤ 6 / 20 := by rw [abs_le]; constructor <;> linarith [hq1.1, hq1.2.1, hq0.1, hq0.2.1]
    have hy10 : |((q 1).2 - (q 0).2)| ≤ 3 / 20 := by rw [abs_le]; constructor <;> linarith [hq1.2.2.1, hq1.2.2.2, hq0.2.2.1, hq0.2.2.2]
    have t1 := hmul_abs _ _ (M / 2) (3 / 20) (hmid_x 0) hx03 hM2 (by norm_num)
    have t2 := hmul_abs _ _ (M / 2) (6 / 20) (hmid_y 0) hy03 hM2 (by norm_num)
    have t3 := hmul_abs _ _ (M / 2) (6 / 20) (hmid_x 3) hx32 hM2 (by norm_num)
    have t4 := hmul_abs _ _ (M / 2) (3 / 20) (hmid_y 3) hy32 hM2 (by norm_num)
    have t5 := hmul_abs _ _ (M / 2) (3 / 20) (hmid_x 2) hx21 hM2 (by norm_num)
    have t6 := hmul_abs _ _ (M / 2) (6 / 20) (hmid_y 2) hy21 hM2 (by norm_num)
    have t7 := hmul_abs _ _ (M / 2) (6 / 20) (hmid_x 1) hx10 hM2 (by norm_num)
    have t8 := hmul_abs _ _ (M / 2) (3 / 20) (hmid_y 1) hy10 hM2 (by norm_num)
    have hid :
        (a 0).1 * ((q 0).1 - (q 3).1) + (a 0).2 * ((q 0).2 - (q 3).2) +
        (a 3).1 * ((q 3).1 - (q 2).1) + (a 3).2 * ((q 3).2 - (q 2).2) +
        (a 2).1 * ((q 2).1 - (q 1).1) + (a 2).2 * ((q 2).2 - (q 1).2) +
        (a 1).1 * ((q 1).1 - (q 0).1) + (a 1).2 * ((q 1).2 - (q 0).2) =
        2 * (((a 0).2 - (a 2).2) + ((a 3).1 - (a 1).1)) +
        ((a 0).1 - midx) * ((q 0).1 - (q 3).1) + ((a 0).2 - midy) * (((q 0).2 - (q 3).2) - 2) +
        ((a 3).1 - midx) * (((q 3).1 - (q 2).1) - 2) + ((a 3).2 - midy) * ((q 3).2 - (q 2).2) +
        ((a 2).1 - midx) * ((q 2).1 - (q 1).1) + ((a 2).2 - midy) * (((q 2).2 - (q 1).2) + 2) +
        ((a 1).1 - midx) * (((q 1).1 - (q 0).1) + 2) + ((a 1).2 - midy) * ((q 1).2 - (q 0).2) := by ring
    linarith [hCm, hid, t1, t2, t3, t4, t5, t6, t7, t8]

/-- **Step 2 (Exact 4-Corner Cyclic-Monotonicity Coercivity)**:
For 4 corner points `q 0 ∈ [17/20, 1] × [17/20, 1]`, `q 1 ∈ [-1, -17/20] × [17/20, 1]`,
`q 2 ∈ [-1, -17/20] × [-1, -17/20]`, `q 3 ∈ [17/20, 1] × [-1, -17/20]` and 4 slopes
`a : Fin 4 → ℝ × ℝ` satisfying the 4 edge, 2 diagonal, and 2 four-cycle monotonicity inequalities,
the quadrant sum `S = (a 0).1 + (a 0).2 - (a 1).1 + (a 1).2 - (a 2).1 - (a 2).2 + (a 3).1 - (a 3).2`
satisfies `(7 / 40) * M ≤ S` where `M = max_{i,j} max(|(a i).1 - (a j).1|, |(a i).2 - (a j).2|)`.
In particular `0 ≤ S`, and `S = 0` forces `a 0 = a 1 = a 2 = a 3`. -/
lemma four_corner_cyclic_mono
    (a q : Fin 4 → ℝ × ℝ)
    (hq0 : (17 : ℝ) / 20 ≤ (q 0).1 ∧ (q 0).1 ≤ 1 ∧ (17 : ℝ) / 20 ≤ (q 0).2 ∧ (q 0).2 ≤ 1)
    (hq1 : -1 ≤ (q 1).1 ∧ (q 1).1 ≤ -(17 : ℝ) / 20 ∧ (17 : ℝ) / 20 ≤ (q 1).2 ∧ (q 1).2 ≤ 1)
    (hq2 : -1 ≤ (q 2).1 ∧ (q 2).1 ≤ -(17 : ℝ) / 20 ∧ -1 ≤ (q 2).2 ∧ (q 2).2 ≤ -(17 : ℝ) / 20)
    (hq3 : (17 : ℝ) / 20 ≤ (q 3).1 ∧ (q 3).1 ≤ 1 ∧ -1 ≤ (q 3).2 ∧ (q 3).2 ≤ -(17 : ℝ) / 20)
    -- 4 edges + 2 diagonals: `⟨a i - a j, q i - q j⟩ ≥ 0`
    (hER : 0 ≤ ((a 0).1 - (a 3).1) * ((q 0).1 - (q 3).1) + ((a 0).2 - (a 3).2) * ((q 0).2 - (q 3).2))
    (hEL : 0 ≤ ((a 1).1 - (a 2).1) * ((q 1).1 - (q 2).1) + ((a 1).2 - (a 2).2) * ((q 1).2 - (q 2).2))
    (hET : 0 ≤ ((a 0).1 - (a 1).1) * ((q 0).1 - (q 1).1) + ((a 0).2 - (a 1).2) * ((q 0).2 - (q 1).2))
    (hEB : 0 ≤ ((a 3).1 - (a 2).1) * ((q 3).1 - (q 2).1) + ((a 3).2 - (a 2).2) * ((q 3).2 - (q 2).2))
    (hD1 : 0 ≤ ((a 0).1 - (a 2).1) * ((q 0).1 - (q 2).1) + ((a 0).2 - (a 2).2) * ((q 0).2 - (q 2).2))
    (hD2 : 0 ≤ ((a 3).1 - (a 1).1) * ((q 3).1 - (q 1).1) + ((a 3).2 - (a 1).2) * ((q 3).2 - (q 1).2))
    -- Forward and backward 4-cycles: `∑ ⟨a i, q i - q (i±1)⟩ ≥ 0`
    (hCp : 0 ≤
      (a 0).1 * ((q 0).1 - (q 1).1) + (a 0).2 * ((q 0).2 - (q 1).2) +
      (a 1).1 * ((q 1).1 - (q 2).1) + (a 1).2 * ((q 1).2 - (q 2).2) +
      (a 2).1 * ((q 2).1 - (q 3).1) + (a 2).2 * ((q 2).2 - (q 3).2) +
      (a 3).1 * ((q 3).1 - (q 0).1) + (a 3).2 * ((q 3).2 - (q 0).2))
    (hCm : 0 ≤
      (a 0).1 * ((q 0).1 - (q 3).1) + (a 0).2 * ((q 0).2 - (q 3).2) +
      (a 3).1 * ((q 3).1 - (q 2).1) + (a 3).2 * ((q 3).2 - (q 2).2) +
      (a 2).1 * ((q 2).1 - (q 1).1) + (a 2).2 * ((q 2).2 - (q 1).2) +
      (a 1).1 * ((q 1).1 - (q 0).1) + (a 1).2 * ((q 1).2 - (q 0).2)) :
    let S := ((a 0).1 + (a 0).2) + (-(a 1).1 + (a 1).2) +
      (-(a 2).1 - (a 2).2) + ((a 3).1 - (a 3).2)
    0 ≤ S ∧ (∀ i j : Fin 4,
      (7 : ℝ) / 40 * |(a i).1 - (a j).1| ≤ S ∧ (7 : ℝ) / 40 * |(a i).2 - (a j).2| ≤ S) := by
  -- Define `M` as the max of all 12 pairwise coordinate differences.
  let mx : ℝ := max (max ((a 0).1) ((a 1).1)) (max ((a 2).1) ((a 3).1))
  let mnx : ℝ := min (min ((a 0).1) ((a 1).1)) (min ((a 2).1) ((a 3).1))
  let my : ℝ := max (max ((a 0).2) ((a 1).2)) (max ((a 2).2) ((a 3).2))
  let mny : ℝ := min (min ((a 0).2) ((a 1).2)) (min ((a 2).2) ((a 3).2))
  let M : ℝ := max (mx - mnx) (my - mny)
  have hM_nonneg : 0 ≤ M := by
    have : mnx ≤ mx := (min_le_of_left_le (min_le_left _ _)).trans (le_max_of_le_left (le_max_left _ _))
    exact le_max_of_le_left (sub_nonneg.mpr this)
  have hax_le : ∀ i : Fin 4, mnx ≤ (a i).1 ∧ (a i).1 ≤ mx := fun i => by
    fin_cases i
    · exact ⟨min_le_of_left_le (min_le_left _ _), le_max_of_le_left (le_max_left _ _)⟩
    · exact ⟨min_le_of_left_le (min_le_right _ _), le_max_of_le_left (le_max_right _ _)⟩
    · exact ⟨min_le_of_right_le (min_le_left _ _), le_max_of_le_right (le_max_left _ _)⟩
    · exact ⟨min_le_of_right_le (min_le_right _ _), le_max_of_le_right (le_max_right _ _)⟩
  have hay_le : ∀ i : Fin 4, mny ≤ (a i).2 ∧ (a i).2 ≤ my := fun i => by
    fin_cases i
    · exact ⟨min_le_of_left_le (min_le_left _ _), le_max_of_le_left (le_max_left _ _)⟩
    · exact ⟨min_le_of_left_le (min_le_right _ _), le_max_of_le_left (le_max_right _ _)⟩
    · exact ⟨min_le_of_right_le (min_le_left _ _), le_max_of_le_right (le_max_left _ _)⟩
    · exact ⟨min_le_of_right_le (min_le_right _ _), le_max_of_le_right (le_max_right _ _)⟩
  have hdiff_x : ∀ i j : Fin 4, |(a i).1 - (a j).1| ≤ M := fun i j => by
    have hi := hax_le i; have hj := hax_le j
    have h1 : mx - mnx ≤ M := le_max_left _ _
    rw [abs_le]; constructor <;> linarith
  have hdiff_y : ∀ i j : Fin 4, |(a i).2 - (a j).2| ≤ M := fun i j => by
    have hi := hay_le i; have hj := hay_le j
    have h1 : my - mny ≤ M := le_max_right _ _
    rw [abs_le]; constructor <;> linarith
  let midx : ℝ := (mx + mnx) / 2
  let midy : ℝ := (my + mny) / 2
  have hmid_x : ∀ i : Fin 4, |(a i).1 - midx| ≤ M / 2 := fun i => by
    have hi := hax_le i; have h1 : mx - mnx ≤ M := le_max_left _ _
    dsimp only [midx]; rw [abs_le]; constructor <;> linarith
  have hmid_y : ∀ i : Fin 4, |(a i).2 - midy| ≤ M / 2 := fun i => by
    have hi := hay_le i; have h1 : my - mny ≤ M := le_max_right _ _
    dsimp only [midy]; rw [abs_le]; constructor <;> linarith
  let S := ((a 0).1 + (a 0).2) + (-(a 1).1 + (a 1).2) +
    (-(a 2).1 - (a 2).2) + ((a 3).1 - (a 3).2)
  have hmul_abs : ∀ u v b c : ℝ, |u| ≤ b → |v| ≤ c → 0 ≤ b → 0 ≤ c → u * v ≤ b * c :=
    fun u v b c hu hv hb _ => (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul hu hv (abs_nonneg _) hb)
  have heR_lb : -((9 : ℝ) / 40) * M ≤ (a 0).2 - (a 3).2 := by
    have hx : |((q 0).1 - (q 3).1)| ≤ 3 / 20 := by rw [abs_le]; constructor <;> linarith [hq0.1, hq0.2.1, hq3.1, hq3.2.1]
    have hy : |((q 0).2 - (q 3).2) - 2| ≤ 6 / 20 := by rw [abs_le]; constructor <;> linarith [hq0.2.2.1, hq0.2.2.2, hq3.2.2.1, hq3.2.2.2]
    have h1 := hmul_abs _ _ M (3 / 20) (hdiff_x 0 3) hx hM_nonneg (by norm_num)
    have h2 := hmul_abs _ _ M (6 / 20) (hdiff_y 0 3) hy hM_nonneg (by norm_num)
    have hid : ((a 0).1 - (a 3).1) * ((q 0).1 - (q 3).1) + ((a 0).2 - (a 3).2) * ((q 0).2 - (q 3).2) =
        2 * ((a 0).2 - (a 3).2) + ((a 0).1 - (a 3).1) * ((q 0).1 - (q 3).1) + ((a 0).2 - (a 3).2) * (((q 0).2 - (q 3).2) - 2) := by ring
    linarith [hER, hid, h1, h2]
  have heL_lb : -((9 : ℝ) / 40) * M ≤ (a 1).2 - (a 2).2 := by
    have hx : |((q 1).1 - (q 2).1)| ≤ 3 / 20 := by rw [abs_le]; constructor <;> linarith [hq1.1, hq1.2.1, hq2.1, hq2.2.1]
    have hy : |((q 1).2 - (q 2).2) - 2| ≤ 6 / 20 := by rw [abs_le]; constructor <;> linarith [hq1.2.2.1, hq1.2.2.2, hq2.2.2.1, hq2.2.2.2]
    have h1 := hmul_abs _ _ M (3 / 20) (hdiff_x 1 2) hx hM_nonneg (by norm_num)
    have h2 := hmul_abs _ _ M (6 / 20) (hdiff_y 1 2) hy hM_nonneg (by norm_num)
    have hid : ((a 1).1 - (a 2).1) * ((q 1).1 - (q 2).1) + ((a 1).2 - (a 2).2) * ((q 1).2 - (q 2).2) =
        2 * ((a 1).2 - (a 2).2) + ((a 1).1 - (a 2).1) * ((q 1).1 - (q 2).1) + ((a 1).2 - (a 2).2) * (((q 1).2 - (q 2).2) - 2) := by ring
    linarith [hEL, hid, h1, h2]
  have heT_lb : -((9 : ℝ) / 40) * M ≤ (a 0).1 - (a 1).1 := by
    have hx : |((q 0).1 - (q 1).1) - 2| ≤ 6 / 20 := by rw [abs_le]; constructor <;> linarith [hq0.1, hq0.2.1, hq1.1, hq1.2.1]
    have hy : |((q 0).2 - (q 1).2)| ≤ 3 / 20 := by rw [abs_le]; constructor <;> linarith [hq0.2.2.1, hq0.2.2.2, hq1.2.2.1, hq1.2.2.2]
    have h1 := hmul_abs _ _ M (6 / 20) (hdiff_x 0 1) hx hM_nonneg (by norm_num)
    have h2 := hmul_abs _ _ M (3 / 20) (hdiff_y 0 1) hy hM_nonneg (by norm_num)
    have hid : ((a 0).1 - (a 1).1) * ((q 0).1 - (q 1).1) + ((a 0).2 - (a 1).2) * ((q 0).2 - (q 1).2) =
        2 * ((a 0).1 - (a 1).1) + ((a 0).1 - (a 1).1) * (((q 0).1 - (q 1).1) - 2) + ((a 0).2 - (a 1).2) * ((q 0).2 - (q 1).2) := by ring
    linarith [hET, hid, h1, h2]
  have heB_lb : -((9 : ℝ) / 40) * M ≤ (a 3).1 - (a 2).1 := by
    have hx : |((q 3).1 - (q 2).1) - 2| ≤ 6 / 20 := by rw [abs_le]; constructor <;> linarith [hq3.1, hq3.2.1, hq2.1, hq2.2.1]
    have hy : |((q 3).2 - (q 2).2)| ≤ 3 / 20 := by rw [abs_le]; constructor <;> linarith [hq3.2.2.1, hq3.2.2.2, hq2.2.2.1, hq2.2.2.2]
    have h1 := hmul_abs _ _ M (6 / 20) (hdiff_x 3 2) hx hM_nonneg (by norm_num)
    have h2 := hmul_abs _ _ M (3 / 20) (hdiff_y 3 2) hy hM_nonneg (by norm_num)
    have hid : ((a 3).1 - (a 2).1) * ((q 3).1 - (q 2).1) + ((a 3).2 - (a 2).2) * ((q 3).2 - (q 2).2) =
        2 * ((a 3).1 - (a 2).1) + ((a 3).1 - (a 2).1) * (((q 3).1 - (q 2).1) - 2) + ((a 3).2 - (a 2).2) * ((q 3).2 - (q 2).2) := by ring
    linarith [hEB, hid, h1, h2]
  have hd1_lb : -((3 : ℝ) / 10) * M ≤ ((a 0).1 - (a 2).1) + ((a 0).2 - (a 2).2) := by
    have hx : |((q 0).1 - (q 2).1) - 2| ≤ 6 / 20 := by rw [abs_le]; constructor <;> linarith [hq0.1, hq0.2.1, hq2.1, hq2.2.1]
    have hy : |((q 0).2 - (q 2).2) - 2| ≤ 6 / 20 := by rw [abs_le]; constructor <;> linarith [hq0.2.2.1, hq0.2.2.2, hq2.2.2.1, hq2.2.2.2]
    have h1 := hmul_abs _ _ M (6 / 20) (hdiff_x 0 2) hx hM_nonneg (by norm_num)
    have h2 := hmul_abs _ _ M (6 / 20) (hdiff_y 0 2) hy hM_nonneg (by norm_num)
    have hid : ((a 0).1 - (a 2).1) * ((q 0).1 - (q 2).1) + ((a 0).2 - (a 2).2) * ((q 0).2 - (q 2).2) =
        2 * (((a 0).1 - (a 2).1) + ((a 0).2 - (a 2).2)) + ((a 0).1 - (a 2).1) * (((q 0).1 - (q 2).1) - 2) + ((a 0).2 - (a 2).2) * (((q 0).2 - (q 2).2) - 2) := by ring
    linarith [hD1, hid, h1, h2]
  have hd2_lb : -((3 : ℝ) / 10) * M ≤ ((a 3).1 - (a 1).1) - ((a 3).2 - (a 1).2) := by
    have hx : |((q 3).1 - (q 1).1) - 2| ≤ 6 / 20 := by rw [abs_le]; constructor <;> linarith [hq3.1, hq3.2.1, hq1.1, hq1.2.1]
    have hy : |((q 3).2 - (q 1).2) + 2| ≤ 6 / 20 := by rw [abs_le]; constructor <;> linarith [hq3.2.2.1, hq3.2.2.2, hq1.2.2.1, hq1.2.2.2]
    have h1 := hmul_abs _ _ M (6 / 20) (hdiff_x 3 1) hx hM_nonneg (by norm_num)
    have h2 := hmul_abs _ _ M (6 / 20) (hdiff_y 3 1) hy hM_nonneg (by norm_num)
    have hid : ((a 3).1 - (a 1).1) * ((q 3).1 - (q 1).1) + ((a 3).2 - (a 1).2) * ((q 3).2 - (q 1).2) =
        2 * (((a 3).1 - (a 1).1) - ((a 3).2 - (a 1).2)) + ((a 3).1 - (a 1).1) * (((q 3).1 - (q 1).1) - 2) + ((a 3).2 - (a 1).2) * (((q 3).2 - (q 1).2) + 2) := by ring
    linarith [hD2, hid, h1, h2]
  obtain ⟨hcp_lb, hcm_lb⟩ := four_corner_cycle_bounds a q midx midy M hM_nonneg hmid_x hmid_y hq0 hq1 hq2 hq3 hCp hCm
  obtain ⟨hb_x0, hb_y0⟩ := four_corner_diff_bounds hM_nonneg heR_lb heL_lb heT_lb heB_lb hd1_lb hd2_lb hcp_lb hcm_lb
  have hbound_x0 : ∀ i j : Fin 4, (a i).1 - (a j).1 ≤ S + ((9 : ℝ) / 10) * M := fun i j => by
    have h := hb_x0 i j; fin_cases i <;> fin_cases j <;> simpa using h
  have hbound_y0 : ∀ i j : Fin 4, (a i).2 - (a j).2 ≤ S + ((9 : ℝ) / 10) * M := fun i j => by
    have h := hb_y0 i j; fin_cases i <;> fin_cases j <;> simpa using h
  -- First deduce `0 ≤ S` from `M ≤ S + (9 / 10) * M`, then tighten to `S + (33 / 40) * M`!
  have hmx_mem : mx = (a 0).1 ∨ mx = (a 1).1 ∨ mx = (a 2).1 ∨ mx = (a 3).1 := by
    rcases max_choice (max ((a 0).1) ((a 1).1)) (max ((a 2).1) ((a 3).1)) with h | h
    · rcases max_choice ((a 0).1) ((a 1).1) with h' | h'
      · left; exact h.trans h'
      · right; left; exact h.trans h'
    · rcases max_choice ((a 2).1) ((a 3).1) with h' | h'
      · right; right; left; exact h.trans h'
      · right; right; right; exact h.trans h'
  have hmnx_mem : mnx = (a 0).1 ∨ mnx = (a 1).1 ∨ mnx = (a 2).1 ∨ mnx = (a 3).1 := by
    rcases min_choice (min ((a 0).1) ((a 1).1)) (min ((a 2).1) ((a 3).1)) with h | h
    · rcases min_choice ((a 0).1) ((a 1).1) with h' | h'
      · left; exact h.trans h'
      · right; left; exact h.trans h'
    · rcases min_choice ((a 2).1) ((a 3).1) with h' | h'
      · right; right; left; exact h.trans h'
      · right; right; right; exact h.trans h'
  have hmy_mem : my = (a 0).2 ∨ my = (a 1).2 ∨ my = (a 2).2 ∨ my = (a 3).2 := by
    rcases max_choice (max ((a 0).2) ((a 1).2)) (max ((a 2).2) ((a 3).2)) with h | h
    · rcases max_choice ((a 0).2) ((a 1).2) with h' | h'
      · left; exact h.trans h'
      · right; left; exact h.trans h'
    · rcases max_choice ((a 2).2) ((a 3).2) with h' | h'
      · right; right; left; exact h.trans h'
      · right; right; right; exact h.trans h'
  have hmny_mem : mny = (a 0).2 ∨ mny = (a 1).2 ∨ mny = (a 2).2 ∨ mny = (a 3).2 := by
    rcases min_choice (min ((a 0).2) ((a 1).2)) (min ((a 2).2) ((a 3).2)) with h | h
    · rcases min_choice ((a 0).2) ((a 1).2) with h' | h'
      · left; exact h.trans h'
      · right; left; exact h.trans h'
    · rcases min_choice ((a 2).2) ((a 3).2) with h' | h'
      · right; right; left; exact h.trans h'
      · right; right; right; exact h.trans h'
  have hS_nn : 0 ≤ S := by
    have hx0 : mx - mnx ≤ S + ((9 : ℝ) / 10) * M := by
      rcases hmx_mem with h1 | h1 | h1 | h1 <;> rcases hmnx_mem with h2 | h2 | h2 | h2 <;>
        rw [h1, h2] <;> exact hbound_x0 _ _
    have hy0 : my - mny ≤ S + ((9 : ℝ) / 10) * M := by
      rcases hmy_mem with h1 | h1 | h1 | h1 <;> rcases hmny_mem with h2 | h2 | h2 | h2 <;>
        rw [h1, h2] <;> exact hbound_y0 _ _
    have hM0 : M ≤ S + ((9 : ℝ) / 10) * M := max_le hx0 hy0
    linarith
  obtain ⟨hb_x, hb_y⟩ := four_corner_diff_bounds_sharp hM_nonneg hS_nn heR_lb heL_lb heT_lb heB_lb hd1_lb hd2_lb hcp_lb hcm_lb
  have hbound_x : ∀ i j : Fin 4, (a i).1 - (a j).1 ≤ S + ((33 : ℝ) / 40) * M := fun i j => by
    have h := hb_x i j; fin_cases i <;> fin_cases j <;> simpa using h
  have hbound_y : ∀ i j : Fin 4, (a i).2 - (a j).2 ≤ S + ((33 : ℝ) / 40) * M := fun i j => by
    have h := hb_y i j; fin_cases i <;> fin_cases j <;> simpa using h
  -- Deduce `M ≤ S + (33 / 40) * M`, i.e., `(7 / 40) * M ≤ S`!
  have hM_le : M ≤ S + ((33 : ℝ) / 40) * M := by
    have hx_sub : mx - mnx ≤ S + ((33 : ℝ) / 40) * M := by
      rcases hmx_mem with h1 | h1 | h1 | h1 <;> rcases hmnx_mem with h2 | h2 | h2 | h2 <;>
        rw [h1, h2] <;> exact hbound_x _ _
    have hy_sub : my - mny ≤ S + ((33 : ℝ) / 40) * M := by
      rcases hmy_mem with h1 | h1 | h1 | h1 <;> rcases hmny_mem with h2 | h2 | h2 | h2 <;>
        rw [h1, h2] <;> exact hbound_y _ _
    exact max_le hx_sub hy_sub
  have hcoerc : ((7 : ℝ) / 40) * M ≤ S := by linarith
  refine ⟨by linarith, fun i j => ⟨?_, ?_⟩⟩
  · linarith [hdiff_x i j]
  · linarith [hdiff_y i j]

/-! ### Part 3: Product-Measure Single-Axis Parallel-Slab Rigidity Lemma -/

/-- The 4 vertical corner signs indexed by `Fin 4`: `0 ↦ (1, 1)`, `1 ↦ (-1, 1)`, `2 ↦ (-1, -1)`,
`3 ↦ (1, -1)`. -/
def cornerSign (i : Fin 4) : ℝ × ℝ :=
  match i with
  | 0 => (1, 1)
  | 1 => (-1, 1)
  | 2 => (-1, -1)
  | 3 => (1, -1)

lemma cornerSign_pm (i : Fin 4) :
    ((cornerSign i).1 = 1 ∨ (cornerSign i).1 = -1) ∧
    ((cornerSign i).2 = 1 ∨ (cornerSign i).2 = -1) := by
  fin_cases i <;> simp [cornerSign]

/-- Helper: cyclic monotonicity inequalities hold automatically for 4 active upper normals
`y i ∈ activeFace K (x i)` with `y i 2 > 0`, using slope `a i = (y i 0 / y i 2, y i 1 / y i 2)`. -/
lemma upper_active_four_corner_mono {K : Set R3} (hK : IsConvexBody K)
    (h_inner : (fun z : R3 => ((19 : ℝ) / 20) • z) '' unitCube ⊆ K)
    (h_outer : K ⊆ unitCube)
    (x y : Fin 4 → R3)
    (hx_res : ∀ i : Fin 4, x i ∈ residual_z K (cornerSign i).1 (cornerSign i).2)
    (hy_act : ∀ i : Fin 4, y i ∈ activeFace K (x i))
    (hy_pos : ∀ i : Fin 4, 0 < y i 2) :
    let a : Fin 4 → ℝ × ℝ := fun i => (y i 0 / y i 2, y i 1 / y i 2)
    let S := ∑ i : Fin 4, ((cornerSign i).1 * (a i).1 + (cornerSign i).2 * (a i).2)
    0 ≤ S ∧ (∀ i j : Fin 4,
      (7 : ℝ) / 40 * |(a i).1 - (a j).1| ≤ S ∧ (7 : ℝ) / 40 * |(a i).2 - (a j).2| ≤ S) := by
  intro a S
  let q : Fin 4 → ℝ × ℝ := fun i => (x i 0, x i 1)
  -- For any `i, j`, supporting plane at `x i` evaluated at `x j ∈ K` gives:
  -- `⟨a i, q j - q i⟩ + (x j 2 - x i 2) ≤ 0`, i.e., `⟨a i, q i - q j⟩ ≥ x j 2 - x i 2`!
  have hstep : ∀ i j : Fin 4,
      x j 2 - x i 2 ≤ (a i).1 * ((q i).1 - (q j).1) + (a i).2 * ((q i).2 - (q j).2) := by
    intro i j
    have hxjK : x j ∈ K := (hK.1.isClosed.frontier_eq ▸ (hx_res j).1).1
    have hle : inner ℝ (y i) (x j) ≤ inner ℝ (y i) (x i) := by
      rw [(hy_act i).2]; exact (hy_act i).1 (x j) hxjK
    rw [inner_eq_sum3, inner_eq_sum3] at hle
    have hpos : 0 < y i 2 := hy_pos i
    have hdiv := (div_le_div_iff_of_pos_right hpos).mpr hle
    dsimp only [a, q]
    field_simp [hpos.ne'] at hdiv ⊢
    linarith
  have hpair : ∀ i j : Fin 4,
      0 ≤ ((a i).1 - (a j).1) * ((q i).1 - (q j).1) + ((a i).2 - (a j).2) * ((q i).2 - (q j).2) := by
    intro i j
    have h1 := hstep i j; have h2 := hstep j i
    linarith
  have hloc : ∀ i : Fin 4,
      (17 : ℝ) / 20 < (cornerSign i).1 * (x i 0) ∧ (17 : ℝ) / 20 < (cornerSign i).2 * (x i 1) :=
    fun i => residual_z_loc hK h_inner h_outer (cornerSign_pm i).1 (cornerSign_pm i).2 (hx_res i)
  have hcube : ∀ i : Fin 4, |x i 0| ≤ 1 ∧ |x i 1| ≤ 1 := fun i => by
    have h := (mem_unitCube_iff (x i)).mp (h_outer (hK.1.isClosed.frontier_eq ▸ (hx_res i).1).1)
    exact ⟨h.1, h.2.1⟩
  have hq0 : (17 : ℝ) / 20 ≤ (q 0).1 ∧ (q 0).1 ≤ 1 ∧ (17 : ℝ) / 20 ≤ (q 0).2 ∧ (q 0).2 ≤ 1 := by
    have h1 := hloc 0; have h2 := hcube 0; simp only [cornerSign, one_mul] at h1
    exact ⟨h1.1.le, (abs_le.mp h2.1).2, h1.2.le, (abs_le.mp h2.2).2⟩
  have hq1 : -1 ≤ (q 1).1 ∧ (q 1).1 ≤ -(17 : ℝ) / 20 ∧ (17 : ℝ) / 20 ≤ (q 1).2 ∧ (q 1).2 ≤ 1 := by
    have h1 := hloc 1; have h2 := hcube 1; simp only [cornerSign, one_mul, neg_mul] at h1
    exact ⟨(abs_le.mp h2.1).1, by linarith, h1.2.le, (abs_le.mp h2.2).2⟩
  have hq2 : -1 ≤ (q 2).1 ∧ (q 2).1 ≤ -(17 : ℝ) / 20 ∧ -1 ≤ (q 2).2 ∧ (q 2).2 ≤ -(17 : ℝ) / 20 := by
    have h1 := hloc 2; have h2 := hcube 2; simp only [cornerSign, neg_mul] at h1
    exact ⟨(abs_le.mp h2.1).1, by linarith, (abs_le.mp h2.2).1, by linarith⟩
  have hq3 : (17 : ℝ) / 20 ≤ (q 3).1 ∧ (q 3).1 ≤ 1 ∧ -1 ≤ (q 3).2 ∧ (q 3).2 ≤ -(17 : ℝ) / 20 := by
    have h1 := hloc 3; have h2 := hcube 3; simp only [cornerSign, one_mul, neg_mul] at h1
    exact ⟨h1.1.le, (abs_le.mp h2.1).2, (abs_le.mp h2.2).1, by linarith⟩
  have hCp : 0 ≤
      (a 0).1 * ((q 0).1 - (q 1).1) + (a 0).2 * ((q 0).2 - (q 1).2) +
      (a 1).1 * ((q 1).1 - (q 2).1) + (a 1).2 * ((q 1).2 - (q 2).2) +
      (a 2).1 * ((q 2).1 - (q 3).1) + (a 2).2 * ((q 2).2 - (q 3).2) +
      (a 3).1 * ((q 3).1 - (q 0).1) + (a 3).2 * ((q 3).2 - (q 0).2) := by
    linarith [hstep 0 1, hstep 1 2, hstep 2 3, hstep 3 0]
  have hCm : 0 ≤
      (a 0).1 * ((q 0).1 - (q 3).1) + (a 0).2 * ((q 0).2 - (q 3).2) +
      (a 3).1 * ((q 3).1 - (q 2).1) + (a 3).2 * ((q 3).2 - (q 2).2) +
      (a 2).1 * ((q 2).1 - (q 1).1) + (a 2).2 * ((q 2).2 - (q 1).2) +
      (a 1).1 * ((q 1).1 - (q 0).1) + (a 1).2 * ((q 1).2 - (q 0).2) := by
    linarith [hstep 0 3, hstep 3 2, hstep 2 1, hstep 1 0]
  have hmain := four_corner_cyclic_mono a q hq0 hq1 hq2 hq3
    (hpair 0 3) (hpair 1 2) (hpair 0 1) (hpair 3 2) (hpair 0 2) (hpair 3 1) hCp hCm
  have hSeq : S = ((a 0).1 + (a 0).2) + (-(a 1).1 + (a 1).2) +
      (-(a 2).1 - (a 2).2) + ((a 3).1 - (a 3).2) := by
    dsimp only [S]
    rw [Fin.sum_univ_four]
    simp only [cornerSign]; ring
  rwa [hSeq]

/-- Symmetric lower-active version (`y i 2 < 0`, slope `b i = (y i 0 / (-y i 2), y i 1 / (-y i 2))`),
proved directly by flipping the `z`-coordinate! -/
lemma lower_active_four_corner_mono {K : Set R3} (hK : IsConvexBody K)
    (h_inner : (fun z : R3 => ((19 : ℝ) / 20) • z) '' unitCube ⊆ K)
    (h_outer : K ⊆ unitCube)
    (x y : Fin 4 → R3)
    (hx_res : ∀ i : Fin 4, x i ∈ residual_z K (cornerSign i).1 (cornerSign i).2)
    (hy_act : ∀ i : Fin 4, y i ∈ activeFace K (x i))
    (hy_neg : ∀ i : Fin 4, y i 2 < 0) :
    let b : Fin 4 → ℝ × ℝ := fun i => (y i 0 / (-y i 2), y i 1 / (-y i 2))
    let S := ∑ i : Fin 4, ((cornerSign i).1 * (b i).1 + (cornerSign i).2 * (b i).2)
    0 ≤ S ∧ (∀ i j : Fin 4,
      (7 : ℝ) / 40 * |(b i).1 - (b j).1| ≤ S ∧ (7 : ℝ) / 40 * |(b i).2 - (b j).2| ≤ S) := by
  let F := signFlipEquiv 1 1 (-1) (by norm_num) (by norm_num) (by norm_num)
  have hF_cube : F '' unitCube = unitCube := signFlip_image_unitCube (by norm_num) (by norm_num) (by norm_num)
  have hFK : IsConvexBody (F '' K) := John.isConvexBody_image_linearEquiv hK F
  have hF_in : (fun z : R3 => ((19 : ℝ) / 20) • z) '' unitCube ⊆ F '' K := by
    rw [← linearEquiv_image_smul_unitCube hF_cube]; exact image_mono h_inner
  have hF_out : F '' K ⊆ unitCube := by rw [← hF_cube]; exact image_mono h_outer
  have hFx_res : ∀ i : Fin 4, F (x i) ∈ residual_z (F '' K) (cornerSign i).1 (cornerSign i).2 := by
    intro i
    refine ⟨?_, fun j hj => ?_⟩
    · have := frontier_image_affine (K := K) F 0; simp only [add_zero] at this
      rw [this]; exact mem_image_of_mem F (hx_res i).1
    · -- `F` swaps `D6_z` indices `0↔1`, `2↔3`, `4↔5`!
      let j' : Fin 6 := ![1, 0, 3, 2, 5, 4] j
      have hFdir : F (D6_z (cornerSign i).1 (cornerSign i).2 j') =
          D6_z (cornerSign i).1 (cornerSign i).2 j := by
        fin_cases j <;> ext k <;> fin_cases k <;>
          simp [F, signFlipEquiv, D6_z, j', mk3]
      rw [← hFdir] at hj
      have hiff := illuminates_image_affine_iff (K := K) F 0
        (D6_z (cornerSign i).1 (cornerSign i).2 j') (x i)
      simp only [add_zero] at hiff
      exact (hx_res i).2 j' (hiff.mp hj)
  have hFy_act : ∀ i : Fin 4, F (y i) ∈ activeFace (F '' K) (F (x i)) := by
    intro i
    have hinner : ∀ u v : R3, inner ℝ (F u) (F v) = inner ℝ u v := fun u v => by
      rw [inner_eq_sum3, inner_eq_sum3]; simp [F, signFlipEquiv, mk3]
    refine ⟨fun z hz => ?_, ?_⟩
    · rcases hz with ⟨w, hw, rfl⟩
      rw [hinner]; exact (hy_act i).1 w hw
    · rw [hinner]; exact (hy_act i).2
  have hFy_pos : ∀ i : Fin 4, 0 < (F (y i)) 2 := fun i => by
    change 0 < (-1 : ℝ) * y i 2; linarith [hy_neg i]
  have hres := upper_active_four_corner_mono hFK hF_in hF_out (fun i => F (x i)) (fun i => F (y i))
    hFx_res hFy_act hFy_pos
  have hbeq0 : ∀ i, F (y i) 0 / F (y i) 2 = y i 0 / (-y i 2) := fun i => by
    simp [F, signFlipEquiv, mk3]
  have hbeq1 : ∀ i, F (y i) 1 / F (y i) 2 = y i 1 / (-y i 2) := fun i => by
    simp [F, signFlipEquiv, mk3]
  simpa only [hbeq0, hbeq1] using hres

/-- **Step 2 (Single-Axis Parallel-Slab Rigidity Lemma)**:
If `(19 / 20) • unitCube ⊆ K ⊆ unitCube` and all 4 vertical residuals `residual_z K s1 s2`
(`s1, s2 ∈ {±1}`) are unilluminable, then there exist `a1, a2, c_lo, c_hi : ℝ` with
`|a1| + |a2| ≤ 1 / 36` such that `n = mk3 a1 a2 1` traps `K` in the parallel slab
`c_lo ≤ ⟨n, x⟩ ≤ c_hi`, AND every one of the 4 vertical residuals contains both a point hitting
`c_hi` and a point hitting `c_lo`. -/
theorem single_axis_slab_rigidity {K : Set R3} (hK : IsConvexBody K)
    (h_inner : (fun z : R3 => ((19 : ℝ) / 20) • z) '' unitCube ⊆ K)
    (h_outer : K ⊆ unitCube)
    (hfail : ∀ i : Fin 4, ¬ ∃ u : R3, ∀ x ∈ residual_z K (cornerSign i).1 (cornerSign i).2,
      Illuminates K u x) :
    ∃ (a1 a2 c_lo c_hi : ℝ), |a1| + |a2| ≤ (1 : ℝ) / 36 ∧
      (∀ x ∈ K, c_lo ≤ inner ℝ (mk3 a1 a2 1) x ∧ inner ℝ (mk3 a1 a2 1) x ≤ c_hi) ∧
      (∀ i : Fin 4,
        (∃ x ∈ residual_z K (cornerSign i).1 (cornerSign i).2,
          inner ℝ (mk3 a1 a2 1) x = c_hi) ∧
        (∃ x ∈ residual_z K (cornerSign i).1 (cornerSign i).2,
          inner ℝ (mk3 a1 a2 1) x = c_lo)) := by
  have h0 : (0 : R3) ∈ interior K := zero_mem_interior_of_smul_unitCube (by norm_num) h_inner
  -- For each of the 4 vertical edges, extract a nonempty finite strictly positive circuit!
  have hcirc : ∀ i : Fin 4,
      ∃ (t : Finset R3) (w : R3 → ℝ) (px : R3 → R3),
        t.Nonempty ∧
        (∀ y ∈ t, px y ∈ residual_z K (cornerSign i).1 (cornerSign i).2 ∧ y ∈ activeFace K (px y)) ∧
        (∀ y ∈ t, 0 < w y) ∧ (∑ y ∈ t, w y = 1) ∧ ∑ y ∈ t, w y • y = 0 := by
    intro i
    let U := residual_z K (cornerSign i).1 (cornerSign i).2
    have hUne : U.Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      exact hfail i ⟨mk3 1 0 0, fun x hx => (hempty ▸ hx : x ∈ (∅ : Set R3)).elim⟩
    have h0mem : (0 : R3) ∈ convexHull ℝ (activeFaceUnion K U) :=
      (not_exists_illuminates_iff_zero_mem_convexHull hK h0
        (residual_z_isCompact hK h0 _ _) hUne (fun x hx => hx.1)).mp (hfail i)
    obtain ⟨t, w, ht_ne, ht_sub, hw_pos, hw1, hsum0⟩ :=
      exists_finset_pos_combo_of_mem_convexHull h0mem
    have hpx_ex : ∀ y : R3, ∃ x : R3, y ∈ t → x ∈ U ∧ y ∈ activeFace K x := fun y => by
      by_cases hy : y ∈ t
      · have hmem := ht_sub y hy
        dsimp only [activeFaceUnion] at hmem
        rw [mem_iUnion₂] at hmem
        obtain ⟨x, hxU, hyx⟩ := hmem
        exact ⟨x, fun _ => ⟨hxU, hyx⟩⟩
      · exact ⟨0, fun h => (hy h).elim⟩
    choose px hpx using hpx_ex
    exact ⟨t, w, px, ht_ne, fun y hy => hpx y hy, hw_pos, hw1, hsum0⟩
  choose t w px ht_ne hpx hw_pos hw1 hsum0 using hcirc
  -- Split each `t i` into `tp i` (`y 2 > 0`), `tm i` (`y 2 < 0`), `t0 i` (`y 2 = 0`).
  let tp : Fin 4 → Finset R3 := fun i => (t i).filter (fun y => 0 < y 2)
  let tm : Fin 4 → Finset R3 := fun i => (t i).filter (fun y => y 2 < 0)
  let t0 : Fin 4 → Finset R3 := fun i => (t i).filter (fun y => y 2 = 0)
  let Zp : Fin 4 → ℝ := fun i => ∑ y ∈ tp i, w i y * y 2
  let Zm : Fin 4 → ℝ := fun i => ∑ y ∈ tm i, w i y * (-y 2)
  have hZ_eq : ∀ i : Fin 4, Zp i = Zm i := by
    intro i
    have hz0 : ∑ y ∈ t i, w i y * y 2 = 0 := by
      have := congrArg (fun v : R3 => v 2) (hsum0 i)
      simpa [Finset.sum_apply, PiLp.smul_apply] using this
    have hsplit : ∑ y ∈ t i, w i y * y 2 =
        (∑ y ∈ tp i, w i y * y 2) + (∑ y ∈ tm i, w i y * y 2) + (∑ y ∈ t0 i, w i y * y 2) := by
      have hdisj1 : Disjoint (tp i) (tm i) :=
        Finset.disjoint_filter.mpr (fun y _ h1 h2 => lt_asymm h1 h2)
      have hdisj2 : Disjoint (tp i ∪ tm i) (t0 i) :=
        Finset.disjoint_left.mpr fun y h1 h2 => by
          simp only [tp, tm, t0, Finset.mem_union, Finset.mem_filter] at h1 h2
          rcases h1 with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith
      have hunion : (tp i ∪ tm i) ∪ t0 i = t i := by
        ext y; simp only [tp, tm, t0, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
        · intro hy
          rcases lt_trichotomy (y 2) 0 with h | h | h
          · left; right; exact ⟨hy, h⟩
          · right; exact ⟨hy, h⟩
          · left; left; exact ⟨hy, h⟩
      rw [← hunion, Finset.sum_union hdisj2, Finset.sum_union hdisj1]
    have ht0_zero : ∑ y ∈ t0 i, w i y * y 2 = 0 :=
      Finset.sum_eq_zero fun y hy => by
        simp only [t0, Finset.mem_filter] at hy; rw [hy.2, mul_zero]
    have hneg : ∑ y ∈ tm i, w i y * y 2 = -Zm i := by
      dsimp only [Zm]; rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun y _ => by ring
    dsimp only [Zp]; linarith
  have hZ_pos : ∀ i : Fin 4, 0 < Zp i := by
    intro i
    by_contra hle; push Not at hle
    have hZp0 : Zp i = 0 := le_antisymm hle (Finset.sum_nonneg fun y hy => by
      simp only [tp, Finset.mem_filter] at hy
      exact mul_nonneg (hw_pos i y hy.1).le hy.2.le)
    have hZm0 : Zm i = 0 := by linarith [hZ_eq i]
    have hall0 : ∀ y ∈ t i, y 2 = 0 := fun y hy => by
      rcases lt_trichotomy (y 2) 0 with h | h | h
      · have hpos : 0 < w i y * (-y 2) := mul_pos (hw_pos i y hy) (by linarith)
        have hmem_tm : y ∈ tm i := Finset.mem_filter.mpr ⟨hy, h⟩
        have hle_sum : w i y * (-y 2) ≤ Zm i :=
          Finset.single_le_sum (f := fun z => w i z * (-z 2)) (fun z hz => by
            have hz' := Finset.mem_filter.mp hz
            exact mul_nonneg (hw_pos i z hz'.1).le (by linarith [hz'.2])) hmem_tm
        linarith
      · exact h
      · have hpos : 0 < w i y * y 2 := mul_pos (hw_pos i y hy) h
        have hmem_tp : y ∈ tp i := Finset.mem_filter.mpr ⟨hy, h⟩
        have hle_sum : w i y * y 2 ≤ Zp i :=
          Finset.single_le_sum (f := fun z => w i z * z 2) (fun z hz => by
            have hz' := Finset.mem_filter.mp hz
            exact mul_nonneg (hw_pos i z hz'.1).le hz'.2.le) hmem_tp
        linarith
    -- Every `y ∈ t i` has `y 2 = 0`, hence `(cornerSign i).1 * y 0 + (cornerSign i).2 * y 1 > 0`!
    have hsum_pos : 0 < ∑ y ∈ t i, w i y * ((cornerSign i).1 * y 0 + (cornerSign i).2 * y 1) := by
      refine Finset.sum_pos (fun y hy => mul_pos (hw_pos i y hy) ?_) (ht_ne i)
      have hloc := residual_z_loc hK h_inner h_outer (cornerSign_pm i).1 (cornerSign_pm i).2 (hpx i y hy).1
      exact horizontal_active_pos h_inner h_outer (cornerSign_pm i).1 (cornerSign_pm i).2
        (hK.1.isClosed.frontier_eq ▸ (hpx i y hy).1.1).1 (hpx i y hy).2 hloc.1 hloc.2 (hall0 y hy)
    have hsum_zero : ∑ y ∈ t i, w i y * ((cornerSign i).1 * y 0 + (cornerSign i).2 * y 1) = 0 := by
      have h0' : ∑ y ∈ t i, w i y * y 0 = 0 := by
        have := congrArg (fun v : R3 => v 0) (hsum0 i)
        simpa [Finset.sum_apply, PiLp.smul_apply] using this
      have h1' : ∑ y ∈ t i, w i y * y 1 = 0 := by
        have := congrArg (fun v : R3 => v 1) (hsum0 i)
        simpa [Finset.sum_apply, PiLp.smul_apply] using this
      have : ∑ y ∈ t i, w i y * ((cornerSign i).1 * y 0 + (cornerSign i).2 * y 1) =
          (cornerSign i).1 * (∑ y ∈ t i, w i y * y 0) + (cornerSign i).2 * (∑ y ∈ t i, w i y * y 1) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun y _ => by ring
      rw [this, h0', h1', mul_zero, mul_zero, add_zero]
    linarith
  -- Normalized weights on `tp i` and `tm i` summing to `1`!
  let wp : Fin 4 → R3 → ℝ := fun i y => (w i y * y 2) / Zp i
  let wm : Fin 4 → R3 → ℝ := fun i y => (w i y * (-y 2)) / Zm i
  have hwp_sum : ∀ i, ∑ y ∈ tp i, wp i y = 1 := fun i => by
    dsimp only [wp]; rw [← Finset.sum_div]; exact div_self (hZ_pos i).ne'
  have hwm_sum : ∀ i, ∑ y ∈ tm i, wm i y = 1 := fun i => by
    dsimp only [wm]; rw [← Finset.sum_div]; exact div_self (by linarith [hZ_eq i, hZ_pos i])
  have hwp_pos : ∀ i, ∀ y ∈ tp i, 0 < wp i y := fun i y hy => by
    simp only [tp, Finset.mem_filter] at hy
    exact div_pos (mul_pos (hw_pos i y hy.1) hy.2) (hZ_pos i)
  have hwm_pos : ∀ i, ∀ y ∈ tm i, 0 < wm i y := fun i y hy => by
    simp only [tm, Finset.mem_filter] at hy
    exact div_pos (mul_pos (hw_pos i y hy.1) (by linarith)) (by linarith [hZ_eq i, hZ_pos i])
  -- Weighted average upper and lower quadrant sums `Sp`, `Sm`, and horizontal sum `S0`!
  let quadP : Fin 4 → R3 → ℝ := fun i y =>
    (cornerSign i).1 * (y 0 / y 2) + (cornerSign i).2 * (y 1 / y 2)
  let quadM : Fin 4 → R3 → ℝ := fun i y =>
    (cornerSign i).1 * (y 0 / (-y 2)) + (cornerSign i).2 * (y 1 / (-y 2))
  let Sp : ℝ := ∑ i : Fin 4, ∑ y ∈ tp i, wp i y * quadP i y
  let Sm : ℝ := ∑ i : Fin 4, ∑ y ∈ tm i, wm i y * quadM i y
  -- Key identity: `Sp + Sm ≤ 0` (from `∑ w_i y = 0` and `horizontal_active_pos` on `t0 i`)!
  have hSp_add_Sm_le : Sp + Sm ≤ 0 := by
    have hper : ∀ i : Fin 4,
        (∑ y ∈ tp i, wp i y * quadP i y) + (∑ y ∈ tm i, wm i y * quadM i y) ≤ 0 := by
      intro i
      have hZi : 0 < Zp i := hZ_pos i
      have hZmi : Zm i = Zp i := (hZ_eq i).symm
      have hsum_xy : ∑ y ∈ t i, w i y * ((cornerSign i).1 * y 0 + (cornerSign i).2 * y 1) = 0 := by
        have h0' : ∑ y ∈ t i, w i y * y 0 = 0 := by
          have := congrArg (fun v : R3 => v 0) (hsum0 i)
          simpa [Finset.sum_apply, PiLp.smul_apply] using this
        have h1' : ∑ y ∈ t i, w i y * y 1 = 0 := by
          have := congrArg (fun v : R3 => v 1) (hsum0 i)
          simpa [Finset.sum_apply, PiLp.smul_apply] using this
        have : ∑ y ∈ t i, w i y * ((cornerSign i).1 * y 0 + (cornerSign i).2 * y 1) =
            (cornerSign i).1 * (∑ y ∈ t i, w i y * y 0) + (cornerSign i).2 * (∑ y ∈ t i, w i y * y 1) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun y _ => by ring
        rw [this, h0', h1', mul_zero, mul_zero, add_zero]
      have hsplit : ∑ y ∈ t i, w i y * ((cornerSign i).1 * y 0 + (cornerSign i).2 * y 1) =
          (∑ y ∈ tp i, w i y * ((cornerSign i).1 * y 0 + (cornerSign i).2 * y 1)) +
          (∑ y ∈ tm i, w i y * ((cornerSign i).1 * y 0 + (cornerSign i).2 * y 1)) +
          (∑ y ∈ t0 i, w i y * ((cornerSign i).1 * y 0 + (cornerSign i).2 * y 1)) := by
        have hdisj1 : Disjoint (tp i) (tm i) :=
          Finset.disjoint_filter.mpr (fun y _ h1 h2 => lt_asymm h1 h2)
        have hdisj2 : Disjoint (tp i ∪ tm i) (t0 i) :=
          Finset.disjoint_left.mpr fun y h1 h2 => by
            simp only [tp, tm, t0, Finset.mem_union, Finset.mem_filter] at h1 h2
            rcases h1 with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith
        have hunion : (tp i ∪ tm i) ∪ t0 i = t i := by
          ext y; simp only [tp, tm, t0, Finset.mem_union, Finset.mem_filter]
          constructor
          · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
          · intro hy
            rcases lt_trichotomy (y 2) 0 with h | h | h
            · left; right; exact ⟨hy, h⟩
            · right; exact ⟨hy, h⟩
            · left; left; exact ⟨hy, h⟩
        rw [← hunion, Finset.sum_union hdisj2, Finset.sum_union hdisj1]
      have ht0_nonneg : 0 ≤ ∑ y ∈ t0 i, w i y * ((cornerSign i).1 * y 0 + (cornerSign i).2 * y 1) := by
        refine Finset.sum_nonneg fun y hy => ?_
        simp only [t0, Finset.mem_filter] at hy
        have hloc := residual_z_loc hK h_inner h_outer (cornerSign_pm i).1 (cornerSign_pm i).2 (hpx i y hy.1).1
        exact (mul_pos (hw_pos i y hy.1)
          (horizontal_active_pos h_inner h_outer (cornerSign_pm i).1 (cornerSign_pm i).2
            (hK.1.isClosed.frontier_eq ▸ (hpx i y hy.1).1.1).1 (hpx i y hy.1).2 hloc.1 hloc.2 hy.2)).le
      have htermP : ∑ y ∈ tp i, wp i y * quadP i y =
          (∑ y ∈ tp i, w i y * ((cornerSign i).1 * y 0 + (cornerSign i).2 * y 1)) / Zp i := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun y hy => ?_
        simp only [tp, Finset.mem_filter] at hy
        dsimp only [wp, quadP]; field_simp [hy.2.ne', hZi.ne']
      have htermM : ∑ y ∈ tm i, wm i y * quadM i y =
          (∑ y ∈ tm i, w i y * ((cornerSign i).1 * y 0 + (cornerSign i).2 * y 1)) / Zp i := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun y hy => ?_
        simp only [tm, Finset.mem_filter] at hy
        dsimp only [wm, quadM]; rw [hZmi]; field_simp [hy.2.ne, hZi.ne']; ring
      rw [htermP, htermM, ← add_div]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) hZi.le
    dsimp only [Sp, Sm]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_nonpos fun i _ => hper i
  -- Product-measure identity: `Sp = ∑_{f ∈ Fintype.piFinset tp} (∏ i, wp i (f i)) * (∑ i, quadP i (f i))`!
  let ProdP : Finset (Fin 4 → R3) := Fintype.piFinset tp
  let ProdM : Finset (Fin 4 → R3) := Fintype.piFinset tm
  have hprod_id : ∀ (sets : Fin 4 → Finset R3) (wt : Fin 4 → R3 → ℝ) (val : Fin 4 → R3 → ℝ),
      (∀ i, ∑ y ∈ sets i, wt i y = 1) →
      ∑ f ∈ Fintype.piFinset sets, (∏ i : Fin 4, wt i (f i)) * (∑ i : Fin 4, val i (f i)) =
        ∑ i : Fin 4, ∑ y ∈ sets i, wt i y * val i y := by
    intro sets wt val hwt1
    -- Expand `Fin 4` product explicitly into 4 nested sums (simple, zero Fintype.piFinset friction!).
    have h4 : ∀ (g : (Fin 4 → R3) → ℝ),
        ∑ f ∈ Fintype.piFinset sets, g f =
          ∑ y0 ∈ sets 0, ∑ y1 ∈ sets 1, ∑ y2 ∈ sets 2, ∑ y3 ∈ sets 3, g ![y0, y1, y2, y3] := by
      intro g
      let e : {f : Fin 4 → R3 // f ∈ Fintype.piFinset sets} ≃
          ({y // y ∈ sets 0} × {y // y ∈ sets 1} × {y // y ∈ sets 2} × {y // y ∈ sets 3}) :=
        { toFun := fun ⟨f, hf⟩ =>
            (⟨f 0, (Fintype.mem_piFinset.mp hf) 0⟩,
             ⟨f 1, (Fintype.mem_piFinset.mp hf) 1⟩,
             ⟨f 2, (Fintype.mem_piFinset.mp hf) 2⟩,
             ⟨f 3, (Fintype.mem_piFinset.mp hf) 3⟩)
          invFun := fun ⟨⟨y0, h0⟩, ⟨y1, h1⟩, ⟨y2, h2⟩, ⟨y3, h3⟩⟩ =>
            ⟨![y0, y1, y2, y3], Fintype.mem_piFinset.mpr fun i => by fin_cases i <;> assumption⟩
          left_inv := fun ⟨f, _⟩ => by ext i; fin_cases i <;> rfl
          right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
      rw [← Finset.sum_attach (Fintype.piFinset sets), ← Finset.univ_eq_attach]
      rw [Fintype.sum_equiv e (fun x => g x.1) (fun p => g ![p.1.1, p.2.1.1, p.2.2.1.1, p.2.2.2.1])
        (fun ⟨f, _⟩ => by congr 1; funext i; fin_cases i <;> rfl)]
      simp only [Fintype.sum_prod_type, Finset.univ_eq_attach]
      rw [show (fun x : {y // y ∈ sets 0} => ∑ x_1 ∈ (sets 1).attach, ∑ x_2 ∈ (sets 2).attach,
          ∑ y ∈ (sets 3).attach, g ![x.1, x_1.1, x_2.1, y.1]) =
          fun x : {y // y ∈ sets 0} => (fun y0 => ∑ y1 ∈ sets 1, ∑ y2 ∈ sets 2, ∑ y3 ∈ sets 3, g ![y0, y1, y2, y3]) x.1 from by
        funext ⟨y0, _⟩
        rw [show (fun x_1 : {y // y ∈ sets 1} => ∑ x_2 ∈ (sets 2).attach, ∑ y ∈ (sets 3).attach, g ![y0, x_1.1, x_2.1, y.1]) =
            fun x_1 : {y // y ∈ sets 1} => (fun y1 => ∑ y2 ∈ sets 2, ∑ y3 ∈ sets 3, g ![y0, y1, y2, y3]) x_1.1 from by
          funext ⟨y1, _⟩
          rw [show (fun x_2 : {y // y ∈ sets 2} => ∑ y ∈ (sets 3).attach, g ![y0, y1, x_2.1, y.1]) =
              fun x_2 : {y // y ∈ sets 2} => (fun y2 => ∑ y3 ∈ sets 3, g ![y0, y1, y2, y3]) x_2.1 from by
            funext ⟨y2, _⟩
            exact Finset.sum_attach (sets 3) (fun y3 => g ![y0, y1, y2, y3])]
          exact Finset.sum_attach (sets 2) (fun y2 => ∑ y3 ∈ sets 3, g ![y0, y1, y2, y3])]
        exact Finset.sum_attach (sets 1) (fun y1 => ∑ y2 ∈ sets 2, ∑ y3 ∈ sets 3, g ![y0, y1, y2, y3])]
      exact Finset.sum_attach (sets 0) (fun y0 => ∑ y1 ∈ sets 1, ∑ y2 ∈ sets 2, ∑ y3 ∈ sets 3, g ![y0, y1, y2, y3])
    rw [h4]
    simp only [Fin.prod_univ_four, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    -- Split the sum of 4 terms and factor out each `∑ y_k ∈ sets k, wt k y_k = 1`!
    have hsplit4 : ∀ (A B C D : R3 → R3 → R3 → R3 → ℝ),
        ∑ y0 ∈ sets 0, ∑ y1 ∈ sets 1, ∑ y2 ∈ sets 2, ∑ y3 ∈ sets 3,
          (A y0 y1 y2 y3 + B y0 y1 y2 y3 + C y0 y1 y2 y3 + D y0 y1 y2 y3) =
        (∑ y0 ∈ sets 0, ∑ y1 ∈ sets 1, ∑ y2 ∈ sets 2, ∑ y3 ∈ sets 3, A y0 y1 y2 y3) +
        (∑ y0 ∈ sets 0, ∑ y1 ∈ sets 1, ∑ y2 ∈ sets 2, ∑ y3 ∈ sets 3, B y0 y1 y2 y3) +
        (∑ y0 ∈ sets 0, ∑ y1 ∈ sets 1, ∑ y2 ∈ sets 2, ∑ y3 ∈ sets 3, C y0 y1 y2 y3) +
        (∑ y0 ∈ sets 0, ∑ y1 ∈ sets 1, ∑ y2 ∈ sets 2, ∑ y3 ∈ sets 3, D y0 y1 y2 y3) := by
      intro A B C D
      simp only [Finset.sum_add_distrib]
    have hdist : ∀ y0 y1 y2 y3,
        wt 0 y0 * wt 1 y1 * wt 2 y2 * wt 3 y3 * (val 0 y0 + val 1 y1 + val 2 y2 + val 3 y3) =
        (wt 0 y0 * val 0 y0) * wt 1 y1 * wt 2 y2 * wt 3 y3 +
        wt 0 y0 * (wt 1 y1 * val 1 y1) * wt 2 y2 * wt 3 y3 +
        wt 0 y0 * wt 1 y1 * (wt 2 y2 * val 2 y2) * wt 3 y3 +
        wt 0 y0 * wt 1 y1 * wt 2 y2 * (wt 3 y3 * val 3 y3) := fun _ _ _ _ => by ring
    simp_rw [hdist]
    rw [hsplit4]
    have hfact : ∀ (f0 f1 f2 f3 : R3 → ℝ),
        ∑ y0 ∈ sets 0, ∑ y1 ∈ sets 1, ∑ y2 ∈ sets 2, ∑ y3 ∈ sets 3,
          f0 y0 * f1 y1 * f2 y2 * f3 y3 =
        (∑ y0 ∈ sets 0, f0 y0) * (∑ y1 ∈ sets 1, f1 y1) *
        (∑ y2 ∈ sets 2, f2 y2) * (∑ y3 ∈ sets 3, f3 y3) := fun f0 f1 f2 f3 => by
      calc ∑ y0 ∈ sets 0, ∑ y1 ∈ sets 1, ∑ y2 ∈ sets 2, ∑ y3 ∈ sets 3, f0 y0 * f1 y1 * f2 y2 * f3 y3
          = ∑ y0 ∈ sets 0, ∑ y1 ∈ sets 1, ∑ y2 ∈ sets 2, (f0 y0 * f1 y1 * f2 y2) * ∑ y3 ∈ sets 3, f3 y3 := by
            simp_rw [← Finset.mul_sum]
        _ = (∑ y0 ∈ sets 0, ∑ y1 ∈ sets 1, ∑ y2 ∈ sets 2, f0 y0 * f1 y1 * f2 y2) * ∑ y3 ∈ sets 3, f3 y3 := by
            simp_rw [← Finset.sum_mul]
        _ = (∑ y0 ∈ sets 0, ∑ y1 ∈ sets 1, (f0 y0 * f1 y1) * ∑ y2 ∈ sets 2, f2 y2) * ∑ y3 ∈ sets 3, f3 y3 := by
            simp_rw [← Finset.mul_sum]
        _ = ((∑ y0 ∈ sets 0, ∑ y1 ∈ sets 1, f0 y0 * f1 y1) * ∑ y2 ∈ sets 2, f2 y2) * ∑ y3 ∈ sets 3, f3 y3 := by
            simp_rw [← Finset.sum_mul]
        _ = ((∑ y0 ∈ sets 0, f0 y0 * ∑ y1 ∈ sets 1, f1 y1) * ∑ y2 ∈ sets 2, f2 y2) * ∑ y3 ∈ sets 3, f3 y3 := by
            simp_rw [← Finset.mul_sum]
        _ = (((∑ y0 ∈ sets 0, f0 y0) * ∑ y1 ∈ sets 1, f1 y1) * ∑ y2 ∈ sets 2, f2 y2) * ∑ y3 ∈ sets 3, f3 y3 := by
            simp_rw [← Finset.sum_mul]
    rw [hfact, hfact, hfact, hfact, hwt1 0, hwt1 1, hwt1 2, hwt1 3]
    ring
  have hSp_eq : Sp = ∑ f ∈ ProdP, (∏ i : Fin 4, wp i (f i)) * (∑ i : Fin 4, quadP i (f i)) :=
    (hprod_id tp wp quadP hwp_sum).symm
  have hSm_eq : Sm = ∑ f ∈ ProdM, (∏ i : Fin 4, wm i (f i)) * (∑ i : Fin 4, quadM i (f i)) :=
    (hprod_id tm wm quadM hwm_sum).symm
  -- Every term in `Sp` and `Sm` is `≥ 0` by `upper_active_four_corner_mono` / `lower_active_four_corner_mono`!
  have hSp_term_nonneg : ∀ f ∈ ProdP,
      0 ≤ (∏ i : Fin 4, wp i (f i)) * (∑ i : Fin 4, quadP i (f i)) := by
    intro f hf
    have hf' := Fintype.mem_piFinset.mp hf
    have hprod_pos : 0 < ∏ i : Fin 4, wp i (f i) := Finset.prod_pos fun i _ => hwp_pos i (f i) (hf' i)
    have hmono := upper_active_four_corner_mono hK h_inner h_outer (fun i => px i (f i)) f
      (fun i => (hpx i (f i) (Finset.mem_filter.mp (hf' i)).1).1)
      (fun i => (hpx i (f i) (Finset.mem_filter.mp (hf' i)).1).2)
      (fun i => (Finset.mem_filter.mp (hf' i)).2)
    exact mul_nonneg hprod_pos.le hmono.1
  have hSm_term_nonneg : ∀ f ∈ ProdM,
      0 ≤ (∏ i : Fin 4, wm i (f i)) * (∑ i : Fin 4, quadM i (f i)) := by
    intro f hf
    have hf' := Fintype.mem_piFinset.mp hf
    have hprod_pos : 0 < ∏ i : Fin 4, wm i (f i) := Finset.prod_pos fun i _ => hwm_pos i (f i) (hf' i)
    have hmono := lower_active_four_corner_mono hK h_inner h_outer (fun i => px i (f i)) f
      (fun i => (hpx i (f i) (Finset.mem_filter.mp (hf' i)).1).1)
      (fun i => (hpx i (f i) (Finset.mem_filter.mp (hf' i)).1).2)
      (fun i => (Finset.mem_filter.mp (hf' i)).2)
    exact mul_nonneg hprod_pos.le hmono.1
  have hSp_nonneg : 0 ≤ Sp := hSp_eq ▸ Finset.sum_nonneg hSp_term_nonneg
  have hSm_nonneg : 0 ≤ Sm := hSm_eq ▸ Finset.sum_nonneg hSm_term_nonneg
  have hSp_zero : Sp = 0 := by linarith
  have hSm_zero : Sm = 0 := by linarith
  -- Hence EVERY `f ∈ ProdP` has `∑ i, quadP i (f i) = 0`, forcing all upper slopes equal!
  have htp_ne : ∀ i : Fin 4, (tp i).Nonempty := fun i => by
    by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
    have := hZ_pos i; dsimp only [Zp] at this; rw [h, Finset.sum_empty] at this; linarith
  have htm_ne : ∀ i : Fin 4, (tm i).Nonempty := fun i => by
    by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
    have : 0 < Zm i := by linarith [hZ_eq i, hZ_pos i]
    dsimp only [Zm] at this; rw [h, Finset.sum_empty] at this; linarith
  choose yp hyp using htp_ne
  choose ym hym using htm_ne
  let a1 : ℝ := (yp 0) 0 / (yp 0) 2
  let a2 : ℝ := (yp 0) 1 / (yp 0) 2
  let b1 : ℝ := (ym 0) 0 / (-(ym 0) 2)
  let b2 : ℝ := (ym 0) 1 / (-(ym 0) 2)
  -- Every `y ∈ tp i` has slope `(a1, a2)`!
  have hall_tp : ∀ (i : Fin 4), ∀ y ∈ tp i, y 0 / y 2 = a1 ∧ y 1 / y 2 = a2 := by
    intro i y hy
    let f : Fin 4 → R3 := fun j => if j = i then y else yp j
    have hfP : f ∈ ProdP := Fintype.mem_piFinset.mpr fun j => by
      dsimp only [f]; split_ifs with hji
      · subst hji; exact hy
      · exact hyp j
    have hterm0 : (∏ j : Fin 4, wp j (f j)) * (∑ j : Fin 4, quadP j (f j)) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hSp_term_nonneg).mp (hSp_eq ▸ hSp_zero) f hfP
    have hprod_pos : 0 < ∏ j : Fin 4, wp j (f j) :=
      Finset.prod_pos fun j _ => hwp_pos j (f j) (Fintype.mem_piFinset.mp hfP j)
    have hS0 : ∑ j : Fin 4, quadP j (f j) = 0 := (mul_eq_zero.mp hterm0).resolve_left hprod_pos.ne'
    have hmono := upper_active_four_corner_mono hK h_inner h_outer (fun j => px j (f j)) f
      (fun j => (hpx j (f j) (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hfP j)).1).1)
      (fun j => (hpx j (f j) (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hfP j)).1).2)
      (fun j => (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hfP j)).2)
    have hEq_f : ∀ j k : Fin 4, f j 0 / f j 2 = f k 0 / f k 2 ∧ f j 1 / f j 2 = f k 1 / f k 2 := by
      intro j k
      have ⟨h1, h2⟩ := hmono.2 j k
      rw [hS0] at h1 h2
      exact ⟨sub_eq_zero.mp (abs_nonpos_iff.mp (by linarith)),
             sub_eq_zero.mp (abs_nonpos_iff.mp (by linarith))⟩
    -- Compare `i` with `0` (if `i = 0`, compare via `1` against `yp 0`!).
    by_cases hi0 : i = 0
    · subst hi0
      -- Also check `yp` itself gives `yp 0` slope = `yp 1` slope!
      have hyp_P : yp ∈ ProdP := Fintype.mem_piFinset.mpr hyp
      have hterm_yp := (Finset.sum_eq_zero_iff_of_nonneg hSp_term_nonneg).mp (hSp_eq ▸ hSp_zero) yp hyp_P
      have hprod_yp : 0 < ∏ j : Fin 4, wp j (yp j) := Finset.prod_pos fun j _ => hwp_pos j (yp j) (hyp j)
      have hS_yp : ∑ j : Fin 4, quadP j (yp j) = 0 := (mul_eq_zero.mp hterm_yp).resolve_left hprod_yp.ne'
      have hmono_yp := upper_active_four_corner_mono hK h_inner h_outer (fun j => px j (yp j)) yp
        (fun j => (hpx j (yp j) (Finset.mem_filter.mp (hyp j)).1).1)
        (fun j => (hpx j (yp j) (Finset.mem_filter.mp (hyp j)).1).2)
        (fun j => (Finset.mem_filter.mp (hyp j)).2)
      have ⟨h01x, h01y⟩ := hmono_yp.2 0 1
      rw [hS_yp] at h01x h01y
      have h10 := hEq_f 0 1
      simp only [f, ↓reduceIte, show (1 : Fin 4) ≠ 0 by decide] at h10
      exact ⟨h10.1.trans (sub_eq_zero.mp (abs_nonpos_iff.mp (by linarith))).symm,
             h10.2.trans (sub_eq_zero.mp (abs_nonpos_iff.mp (by linarith))).symm⟩
    · have hi0' := hEq_f i 0
      simp only [f, ↓reduceIte, show (0 : Fin 4) ≠ i from Ne.symm hi0] at hi0'
      exact hi0'
  -- Symmetrically, every `y ∈ tm i` has slope `(b1, b2)`!
  have hall_tm : ∀ (i : Fin 4), ∀ y ∈ tm i, y 0 / (-y 2) = b1 ∧ y 1 / (-y 2) = b2 := by
    intro i y hy
    let f : Fin 4 → R3 := fun j => if j = i then y else ym j
    have hfM : f ∈ ProdM := Fintype.mem_piFinset.mpr fun j => by
      dsimp only [f]; split_ifs with hji
      · subst hji; exact hy
      · exact hym j
    have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg hSm_term_nonneg).mp (hSm_eq ▸ hSm_zero) f hfM
    have hprod_pos : 0 < ∏ j : Fin 4, wm j (f j) :=
      Finset.prod_pos fun j _ => hwm_pos j (f j) (Fintype.mem_piFinset.mp hfM j)
    have hS0 : ∑ j : Fin 4, quadM j (f j) = 0 := (mul_eq_zero.mp hterm0).resolve_left hprod_pos.ne'
    have hmono := lower_active_four_corner_mono hK h_inner h_outer (fun j => px j (f j)) f
      (fun j => (hpx j (f j) (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hfM j)).1).1)
      (fun j => (hpx j (f j) (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hfM j)).1).2)
      (fun j => (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hfM j)).2)
    have hEq_f : ∀ j k : Fin 4,
        f j 0 / (-f j 2) = f k 0 / (-f k 2) ∧ f j 1 / (-f j 2) = f k 1 / (-f k 2) := by
      intro j k
      have ⟨h1, h2⟩ := hmono.2 j k
      rw [hS0] at h1 h2
      exact ⟨sub_eq_zero.mp (abs_nonpos_iff.mp (by linarith)),
             sub_eq_zero.mp (abs_nonpos_iff.mp (by linarith))⟩
    by_cases hi0 : i = 0
    · subst hi0
      have hym_M : ym ∈ ProdM := Fintype.mem_piFinset.mpr hym
      have hterm_ym := (Finset.sum_eq_zero_iff_of_nonneg hSm_term_nonneg).mp (hSm_eq ▸ hSm_zero) ym hym_M
      have hprod_ym : 0 < ∏ j : Fin 4, wm j (ym j) := Finset.prod_pos fun j _ => hwm_pos j (ym j) (hym j)
      have hS_ym : ∑ j : Fin 4, quadM j (ym j) = 0 := (mul_eq_zero.mp hterm_ym).resolve_left hprod_ym.ne'
      have hmono_ym := lower_active_four_corner_mono hK h_inner h_outer (fun j => px j (ym j)) ym
        (fun j => (hpx j (ym j) (Finset.mem_filter.mp (hym j)).1).1)
        (fun j => (hpx j (ym j) (Finset.mem_filter.mp (hym j)).1).2)
        (fun j => (Finset.mem_filter.mp (hym j)).2)
      have ⟨h01x, h01y⟩ := hmono_ym.2 0 1
      rw [hS_ym] at h01x h01y
      dsimp only at h01x h01y
      have h10 := hEq_f 0 1
      simp only [f, ↓reduceIte, show (1 : Fin 4) ≠ 0 by decide] at h10
      dsimp only [b1, b2]
      exact ⟨h10.1.trans (sub_eq_zero.mp (abs_nonpos_iff.mp (by linarith))).symm,
             h10.2.trans (sub_eq_zero.mp (abs_nonpos_iff.mp (by linarith))).symm⟩
    · have hi0' := hEq_f i 0
      simp only [f, ↓reduceIte, show (0 : Fin 4) ≠ i from Ne.symm hi0] at hi0'
      exact hi0'
  -- Now deduce `a1 + b1 = 0` and `a2 + b2 = 0` from the per-edge inequalities!
  have hab_le : ∀ i : Fin 4, (cornerSign i).1 * (a1 + b1) + (cornerSign i).2 * (a2 + b2) ≤ 0 := by
    intro i
    -- Plug `hall_tp` and `hall_tm` into the per-edge sum `≤ 0`!
    have hP_val : ∑ y ∈ tp i, wp i y * quadP i y = (cornerSign i).1 * a1 + (cornerSign i).2 * a2 := by
      have hcongr : ∑ y ∈ tp i, wp i y * quadP i y =
          ∑ y ∈ tp i, wp i y * ((cornerSign i).1 * a1 + (cornerSign i).2 * a2) :=
        Finset.sum_congr rfl fun y hy => by
          obtain ⟨h1, h2⟩ := hall_tp i y hy; dsimp only [quadP]; rw [h1, h2]
      rw [hcongr, ← Finset.sum_mul, hwp_sum i, one_mul]
    have hM_val : ∑ y ∈ tm i, wm i y * quadM i y = (cornerSign i).1 * b1 + (cornerSign i).2 * b2 := by
      have hcongr : ∑ y ∈ tm i, wm i y * quadM i y =
          ∑ y ∈ tm i, wm i y * ((cornerSign i).1 * b1 + (cornerSign i).2 * b2) :=
        Finset.sum_congr rfl fun y hy => by
          obtain ⟨h1, h2⟩ := hall_tm i y hy; dsimp only [quadM]; rw [h1, h2]
      rw [hcongr, ← Finset.sum_mul, hwm_sum i, one_mul]
    have hper_le : (∑ y ∈ tp i, wp i y * quadP i y) + (∑ y ∈ tm i, wm i y * quadM i y) ≤ 0 := by
      have hZi : 0 < Zp i := hZ_pos i
      have hZmi : Zm i = Zp i := (hZ_eq i).symm
      have hsum_xy : ∑ y ∈ t i, w i y * ((cornerSign i).1 * y 0 + (cornerSign i).2 * y 1) = 0 := by
        have h0' : ∑ y ∈ t i, w i y * y 0 = 0 := by
          have := congrArg (fun v : R3 => v 0) (hsum0 i)
          simpa [Finset.sum_apply, PiLp.smul_apply] using this
        have h1' : ∑ y ∈ t i, w i y * y 1 = 0 := by
          have := congrArg (fun v : R3 => v 1) (hsum0 i)
          simpa [Finset.sum_apply, PiLp.smul_apply] using this
        have : ∑ y ∈ t i, w i y * ((cornerSign i).1 * y 0 + (cornerSign i).2 * y 1) =
            (cornerSign i).1 * (∑ y ∈ t i, w i y * y 0) + (cornerSign i).2 * (∑ y ∈ t i, w i y * y 1) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun y _ => by ring
        rw [this, h0', h1', mul_zero, mul_zero, add_zero]
      have hdisj1 : Disjoint (tp i) (tm i) :=
        Finset.disjoint_filter.mpr (fun y _ h1 h2 => lt_asymm h1 h2)
      have hdisj2 : Disjoint (tp i ∪ tm i) (t0 i) :=
        Finset.disjoint_left.mpr fun y h1 h2 => by
          simp only [tp, tm, t0, Finset.mem_union, Finset.mem_filter] at h1 h2
          rcases h1 with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith
      have hunion : (tp i ∪ tm i) ∪ t0 i = t i := by
        ext y; simp only [tp, tm, t0, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
        · intro hy; rcases lt_trichotomy (y 2) 0 with h | h | h
          · left; right; exact ⟨hy, h⟩
          · right; exact ⟨hy, h⟩
          · left; left; exact ⟨hy, h⟩
      have hsplit : ∑ y ∈ t i, w i y * ((cornerSign i).1 * y 0 + (cornerSign i).2 * y 1) =
          (∑ y ∈ tp i, w i y * ((cornerSign i).1 * y 0 + (cornerSign i).2 * y 1)) +
          (∑ y ∈ tm i, w i y * ((cornerSign i).1 * y 0 + (cornerSign i).2 * y 1)) +
          (∑ y ∈ t0 i, w i y * ((cornerSign i).1 * y 0 + (cornerSign i).2 * y 1)) := by
        rw [← hunion, Finset.sum_union hdisj2, Finset.sum_union hdisj1]
      have ht0_nonneg : 0 ≤ ∑ y ∈ t0 i, w i y * ((cornerSign i).1 * y 0 + (cornerSign i).2 * y 1) :=
        Finset.sum_nonneg fun y hy => by
          simp only [t0, Finset.mem_filter] at hy
          have hloc := residual_z_loc hK h_inner h_outer (cornerSign_pm i).1 (cornerSign_pm i).2 (hpx i y hy.1).1
          exact (mul_pos (hw_pos i y hy.1)
            (horizontal_active_pos h_inner h_outer (cornerSign_pm i).1 (cornerSign_pm i).2
              (hK.1.isClosed.frontier_eq ▸ (hpx i y hy.1).1.1).1 (hpx i y hy.1).2 hloc.1 hloc.2 hy.2)).le
      have htermP : ∑ y ∈ tp i, wp i y * quadP i y =
          (∑ y ∈ tp i, w i y * ((cornerSign i).1 * y 0 + (cornerSign i).2 * y 1)) / Zp i := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun y hy => by
          simp only [tp, Finset.mem_filter] at hy; dsimp only [wp, quadP]; field_simp [hy.2.ne', hZi.ne']
      have htermM : ∑ y ∈ tm i, wm i y * quadM i y =
          (∑ y ∈ tm i, w i y * ((cornerSign i).1 * y 0 + (cornerSign i).2 * y 1)) / Zp i := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun y hy => by
          simp only [tm, Finset.mem_filter] at hy; dsimp only [wm, quadM]; rw [hZmi]
          field_simp [hy.2.ne, hZi.ne']; ring
      rw [htermP, htermM, ← add_div]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) hZi.le
    rw [hP_val, hM_val] at hper_le; linarith
  have hb1_eq : b1 = -a1 := by
    have h0' := hab_le 0; have h1' := hab_le 1; have h2' := hab_le 2; have h3' := hab_le 3
    simp only [cornerSign] at h0' h1' h2' h3'; linarith
  have hb2_eq : b2 = -a2 := by
    have h0' := hab_le 0; have h1' := hab_le 1; have h2' := hab_le 2; have h3' := hab_le 3
    simp only [cornerSign] at h0' h1' h2' h3'; linarith
  -- Now set `n = mk3 a1 a2 1`, `c_hi = 1 / (yp 0) 2`, `c_lo = -1 / (-(ym 0) 2)`!
  let n : R3 := mk3 a1 a2 1
  let c_hi : ℝ := 1 / (yp 0) 2
  let c_lo : ℝ := -(1 / (-(ym 0) 2))
  have hyp_vec : ∀ i : Fin 4, yp i = ((yp i) 2) • n := fun i => by
    have hpos : 0 < (yp i) 2 := (Finset.mem_filter.mp (hyp i)).2
    obtain ⟨h1, h2⟩ := hall_tp i (yp i) (hyp i)
    ext j; fin_cases j
    · change (yp i) 0 = (yp i) 2 * a1; rw [← h1]; field_simp [hpos.ne']
    · change (yp i) 1 = (yp i) 2 * a2; rw [← h2]; field_simp [hpos.ne']
    · change (yp i) 2 = (yp i) 2 * 1; ring
  have hym_vec : ∀ i : Fin 4, ym i = (-(ym i) 2) • (-n) := fun i => by
    have hneg : (ym i) 2 < 0 := (Finset.mem_filter.mp (hym i)).2
    obtain ⟨h1, h2⟩ := hall_tm i (ym i) (hym i)
    ext j; fin_cases j
    · change (ym i) 0 = (-(ym i) 2) * (-a1)
      rw [← hb1_eq, ← h1]; field_simp [hneg.ne]
    · change (ym i) 1 = (-(ym i) 2) * (-a2)
      rw [← hb2_eq, ← h2]; field_simp [hneg.ne]
    · change (ym i) 2 = (-(ym i) 2) * (-1); ring
  have hK_hi : ∀ x ∈ K, inner ℝ n x ≤ c_hi := by
    intro x hx
    have hpos : 0 < (yp 0) 2 := (Finset.mem_filter.mp (hyp 0)).2
    have hle : inner ℝ ((yp 0) 2 • n) x ≤ 1 := by
      rw [← hyp_vec 0]; exact (hpx 0 (yp 0) (Finset.mem_filter.mp (hyp 0)).1).2.1 x hx
    rw [real_inner_smul_left] at hle
    exact (le_div_iff₀' hpos).mpr hle
  have hK_lo : ∀ x ∈ K, c_lo ≤ inner ℝ n x := by
    intro x hx
    have hpos : 0 < -(ym 0) 2 := by linarith [(Finset.mem_filter.mp (hym 0)).2]
    have hle : inner ℝ ((-(ym 0) 2) • (-n)) x ≤ 1 := by
      rw [← hym_vec 0]; exact (hpx 0 (ym 0) (Finset.mem_filter.mp (hym 0)).1).2.1 x hx
    rw [real_inner_smul_left, inner_neg_left] at hle
    have h1 : -(inner ℝ n x) ≤ 1 / (-(ym 0) 2) := (le_div_iff₀' hpos).mpr (by linarith)
    dsimp only [c_lo]; linarith
  -- Every `px i (yp i)` attains `c_hi`, and every `px i (ym i)` attains `c_lo`!
  have hhit_hi : ∀ i : Fin 4, inner ℝ n (px i (yp i)) = c_hi := by
    intro i
    have hpi_K : px i (yp i) ∈ K :=
      (hK.1.isClosed.frontier_eq ▸ (hpx i (yp i) (Finset.mem_filter.mp (hyp i)).1).1.1).1
    have hp0_K : px 0 (yp 0) ∈ K :=
      (hK.1.isClosed.frontier_eq ▸ (hpx 0 (yp 0) (Finset.mem_filter.mp (hyp 0)).1).1.1).1
    have h1 : inner ℝ n (px i (yp i)) ≤ c_hi := hK_hi _ hpi_K
    have h2 : inner ℝ n (px 0 (yp 0)) = c_hi := by
      have hpos : 0 < (yp 0) 2 := (Finset.mem_filter.mp (hyp 0)).2
      have heq : inner ℝ ((yp 0) 2 • n) (px 0 (yp 0)) = 1 := by
        rw [← hyp_vec 0]; exact (hpx 0 (yp 0) (Finset.mem_filter.mp (hyp 0)).1).2.2
      rw [real_inner_smul_left] at heq
      dsimp only [c_hi]; rw [eq_div_iff hpos.ne', mul_comm]; exact heq
    have h3 : inner ℝ n (px 0 (yp 0)) ≤ inner ℝ n (px i (yp i)) := by
      have hpos : 0 < (yp i) 2 := (Finset.mem_filter.mp (hyp i)).2
      have hle : inner ℝ ((yp i) 2 • n) (px 0 (yp 0)) ≤ 1 := by
        rw [← hyp_vec i]; exact (hpx i (yp i) (Finset.mem_filter.mp (hyp i)).1).2.1 (px 0 (yp 0)) hp0_K
      have heq : inner ℝ ((yp i) 2 • n) (px i (yp i)) = 1 := by
        rw [← hyp_vec i]; exact (hpx i (yp i) (Finset.mem_filter.mp (hyp i)).1).2.2
      rw [real_inner_smul_left] at hle heq
      exact le_of_mul_le_mul_left (by linarith) hpos
    linarith
  have hhit_lo : ∀ i : Fin 4, inner ℝ n (px i (ym i)) = c_lo := by
    intro i
    have hpi_K : px i (ym i) ∈ K :=
      (hK.1.isClosed.frontier_eq ▸ (hpx i (ym i) (Finset.mem_filter.mp (hym i)).1).1.1).1
    have hp0_K : px 0 (ym 0) ∈ K :=
      (hK.1.isClosed.frontier_eq ▸ (hpx 0 (ym 0) (Finset.mem_filter.mp (hym 0)).1).1.1).1
    have h1 : c_lo ≤ inner ℝ n (px i (ym i)) := hK_lo _ hpi_K
    have h2 : inner ℝ n (px 0 (ym 0)) = c_lo := by
      have hpos : 0 < -(ym 0) 2 := by linarith [(Finset.mem_filter.mp (hym 0)).2]
      have heq : inner ℝ ((-(ym 0) 2) • (-n)) (px 0 (ym 0)) = 1 := by
        rw [← hym_vec 0]; exact (hpx 0 (ym 0) (Finset.mem_filter.mp (hym 0)).1).2.2
      rw [real_inner_smul_left, inner_neg_left] at heq
      have h3' : -(inner ℝ n (px 0 (ym 0))) = 1 / (-(ym 0) 2) := by
        rw [eq_div_iff hpos.ne', mul_comm]; linarith
      dsimp only [c_lo]; linarith
    have h3 : inner ℝ n (px i (ym i)) ≤ inner ℝ n (px 0 (ym 0)) := by
      have hpos : 0 < -(ym i) 2 := by linarith [(Finset.mem_filter.mp (hym i)).2]
      have hle : inner ℝ ((-(ym i) 2) • (-n)) (px 0 (ym 0)) ≤ 1 := by
        rw [← hym_vec i]; exact (hpx i (ym i) (Finset.mem_filter.mp (hym i)).1).2.1 (px 0 (ym 0)) hp0_K
      have heq : inner ℝ ((-(ym i) 2) • (-n)) (px i (ym i)) = 1 := by
        rw [← hym_vec i]; exact (hpx i (ym i) (Finset.mem_filter.mp (hym i)).1).2.2
      rw [real_inner_smul_left, inner_neg_left] at hle heq
      have hneg_le : -(inner ℝ n (px 0 (ym 0))) ≤ -(inner ℝ n (px i (ym i))) :=
        le_of_mul_le_mul_left (by linarith) hpos
      linarith
    linarith
  -- Bound `|a1| + |a2| ≤ 1 / 36` by comparing `(19/20) * (sgn a1, sgn a2, 1) ∈ K` against the opposite corner!
  have ha_norm : |a1| + |a2| ≤ (1 : ℝ) / 36 := by
    -- Pick the corner `i_opp : Fin 4` with `(cornerSign i_opp).1 = -sgn a1` and `(cornerSign i_opp).2 = -sgn a2`.
    let i_opp : Fin 4 :=
      if 0 ≤ a1 then (if 0 ≤ a2 then 2 else 1) else (if 0 ≤ a2 then 3 else 0)
    let v_pos : R3 := mk3 (-(cornerSign i_opp).1) (-(cornerSign i_opp).2) 1
    have hv_cube : v_pos ∈ unitCube := by
      intro k; fin_cases k
      · dsimp only [v_pos, mk3_0]; rcases (cornerSign_pm i_opp).1 with h | h <;> rw [h] <;> norm_num
      · dsimp only [v_pos, mk3_1]; rcases (cornerSign_pm i_opp).2 with h | h <;> rw [h] <;> norm_num
      · simp [v_pos]
    have hv_K : ((19 : ℝ) / 20) • v_pos ∈ K := h_inner ⟨v_pos, hv_cube, rfl⟩
    have hle1 : inner ℝ n (((19 : ℝ) / 20) • v_pos) ≤ c_hi := hK_hi _ hv_K
    have hval1 : inner ℝ n (((19 : ℝ) / 20) • v_pos) = ((19 : ℝ) / 20) * (|a1| + |a2| + 1) := by
      rw [real_inner_smul_right, inner_eq_sum3]
      dsimp only [n, v_pos, i_opp]; split_ifs with ha1 ha2 ha2 <;>
        simp only [cornerSign, mk3_0, mk3_1, mk3_2] <;>
        [rw [abs_of_nonneg ha1, abs_of_nonneg ha2];
         rw [abs_of_nonneg ha1, abs_of_neg (lt_of_not_ge ha2)];
         rw [abs_of_neg (lt_of_not_ge ha1), abs_of_nonneg ha2];
         rw [abs_of_neg (lt_of_not_ge ha1), abs_of_neg (lt_of_not_ge ha2)]] <;> ring
    have hres_opp := (hpx i_opp (yp i_opp) (Finset.mem_filter.mp (hyp i_opp)).1).1
    have hloc_opp := residual_z_loc hK h_inner h_outer (cornerSign_pm i_opp).1 (cornerSign_pm i_opp).2 hres_opp
    have hcube_opp := (mem_unitCube_iff (px i_opp (yp i_opp))).mp
      (h_outer (hK.1.isClosed.frontier_eq ▸ hres_opp.1).1)
    have hchi_le : c_hi ≤ -((17 : ℝ) / 20) * (|a1| + |a2|) + 1 := by
      rw [← hhit_hi i_opp, inner_eq_sum3]
      dsimp only [n, mk3_0, mk3_1, mk3_2]
      have hz_le : (px i_opp (yp i_opp)) 2 ≤ 1 := (abs_le.mp hcube_opp.2.2).2
      dsimp only [i_opp] at hloc_opp hz_le ⊢
      split_ifs at hloc_opp hz_le ⊢ with ha1 ha2 ha2 <;>
        simp only [cornerSign] at hloc_opp <;>
        [rw [abs_of_nonneg ha1, abs_of_nonneg ha2];
         rw [abs_of_nonneg ha1, abs_of_neg (lt_of_not_ge ha2)];
         rw [abs_of_neg (lt_of_not_ge ha1), abs_of_nonneg ha2];
         rw [abs_of_neg (lt_of_not_ge ha1), abs_of_neg (lt_of_not_ge ha2)]] <;>
        nlinarith only [ha1, ha2, hloc_opp.1, hloc_opp.2, hz_le]
    linarith
  exact ⟨a1, a2, c_lo, c_hi, ha_norm, fun x hx => ⟨hK_lo x hx, hK_hi x hx⟩,
    fun i => ⟨⟨px i (yp i), (hpx i (yp i) (Finset.mem_filter.mp (hyp i)).1).1, hhit_hi i⟩,
              ⟨px i (ym i), (hpx i (ym i) (Finset.mem_filter.mp (hym i)).1).1, hhit_lo i⟩⟩⟩

/-! ### Part 4: 3-Axis Missing-Corner Contraction & Near-Cube Rigidity (Theorem I) -/

/-- Helper: given 3 rows `n0, n1, n2 : R3` close to the standard basis (`off-diag ℓ₁ ≤ 1 / 36`),
every vector `y : R3` expands uniquely as `β0 • n0 + β1 • n1 + β2 • n2` with
`|β0 - y 0| + |β1 - y 1| + |β2 - y 2| ≤ (1 / 35) * (|y 0| + |y 1| + |y 2|)`. -/
lemma near_id_basis_expand {a01 a02 a10 a12 a20 a21 : ℝ}
    (h0 : |a01| + |a02| ≤ (1 : ℝ) / 36)
    (h1 : |a10| + |a12| ≤ (1 : ℝ) / 36)
    (h2 : |a20| + |a21| ≤ (1 : ℝ) / 36) (y : R3) :
    ∃ β0 β1 β2 : ℝ,
      y = β0 • mk3 1 a01 a02 + β1 • mk3 a10 1 a12 + β2 • mk3 a20 a21 1 ∧
      |β0 - y 0| + |β1 - y 1| + |β2 - y 2| ≤ (1 / 35 : ℝ) * (|y 0| + |y 1| + |y 2|) := by
  let L : R3 →ₗ[ℝ] R3 :=
    { toFun := fun v => v 0 • mk3 1 a01 a02 + v 1 • mk3 a10 1 a12 + v 2 • mk3 a20 a21 1
      map_add' := fun u v => by
        ext i; fin_cases i <;> simp [mk3] <;> ring
      map_smul' := fun r v => by
        ext i; fin_cases i <;> simp [mk3] <;> ring }
  have hdiff_l1 : ∀ v : R3,
      |v 0 - L v 0| + |v 1 - L v 1| + |v 2 - L v 2| ≤ (1 / 36 : ℝ) * (|v 0| + |v 1| + |v 2|) := by
    intro v
    have e0 : v 0 - L v 0 = -(v 1 * a10 + v 2 * a20) := by simp [L, mk3]; ring
    have e1 : v 1 - L v 1 = -(v 0 * a01 + v 2 * a21) := by simp [L, mk3]; ring
    have e2 : v 2 - L v 2 = -(v 0 * a02 + v 1 * a12) := by simp [L, mk3]
    rw [e0, e1, e2, abs_neg, abs_neg, abs_neg]
    have t0 : |v 1 * a10 + v 2 * a20| ≤ |v 1| * |a10| + |v 2| * |a20| :=
      (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
    have t1 : |v 0 * a01 + v 2 * a21| ≤ |v 0| * |a01| + |v 2| * |a21| :=
      (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
    have t2 : |v 0 * a02 + v 1 * a12| ≤ |v 0| * |a02| + |v 1| * |a12| :=
      (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
    have : |v 0| ≥ 0 := abs_nonneg _; have : |v 1| ≥ 0 := abs_nonneg _; have : |v 2| ≥ 0 := abs_nonneg _
    nlinarith
  have hinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hd := hdiff_l1 v
    rw [hv] at hd
    simp only [PiLp.zero_apply, sub_zero] at hd
    have h0' : |v 0| + |v 1| + |v 2| ≤ 0 := by linarith
    ext i; fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, PiLp.zero_apply] <;>
      exact abs_nonpos_iff.mp (by linarith [abs_nonneg (v 0), abs_nonneg (v 1), abs_nonneg (v 2)])
  have hsurj : Function.Surjective L := LinearMap.surjective_of_injective hinj
  obtain ⟨v, hv⟩ := hsurj y
  have hd := hdiff_l1 v
  rw [hv] at hd
  have htri : |v 0| + |v 1| + |v 2| ≤ (|y 0| + |y 1| + |y 2|) +
      (|v 0 - y 0| + |v 1 - y 1| + |v 2 - y 2|) := by
    have h0' : |v 0| ≤ |y 0| + |v 0 - y 0| := by
      calc |v 0| = |y 0 + (v 0 - y 0)| := by ring_nf
        _ ≤ |y 0| + |v 0 - y 0| := abs_add_le _ _
    have h1' : |v 1| ≤ |y 1| + |v 1 - y 1| := by
      calc |v 1| = |y 1 + (v 1 - y 1)| := by ring_nf
        _ ≤ |y 1| + |v 1 - y 1| := abs_add_le _ _
    have h2' : |v 2| ≤ |y 2| + |v 2 - y 2| := by
      calc |v 2| = |y 2 + (v 2 - y 2)| := by ring_nf
        _ ≤ |y 2| + |v 2 - y 2| := abs_add_le _ _
    linarith
  exact ⟨v 0, v 1, v 2, hv.symm, by linarith⟩

/-- Construct the invertible continuous linear map `x ↦ (⟨n0, x⟩, ⟨n1, x⟩, ⟨n2, x⟩)` for 3 rows
within `1 / 36` of the standard basis. -/
def nearIdRowEquiv {a01 a02 a10 a12 a20 a21 : ℝ}
    (h0 : |a01| + |a02| ≤ (1 : ℝ) / 36)
    (h1 : |a10| + |a12| ≤ (1 : ℝ) / 36)
    (h2 : |a20| + |a21| ≤ (1 : ℝ) / 36) : R3 ≃L[ℝ] R3 :=
  let L : R3 →ₗ[ℝ] R3 :=
    { toFun := fun x => mk3 (inner ℝ (mk3 1 a01 a02) x) (inner ℝ (mk3 a10 1 a12) x)
        (inner ℝ (mk3 a20 a21 1) x)
      map_add' := fun x y => by ext i; fin_cases i <;> simp [mk3, inner_add_right]
      map_smul' := fun r x => by ext i; fin_cases i <;> simp [mk3, real_inner_smul_right] }
  have hinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have h0' : x 0 + a01 * x 1 + a02 * x 2 = 0 := by
      have := congrArg (fun v : R3 => v 0) hx; simpa [L, inner_eq_sum3, mk3] using this
    have h1' : a10 * x 0 + x 1 + a12 * x 2 = 0 := by
      have := congrArg (fun v : R3 => v 1) hx; simpa [L, inner_eq_sum3, mk3] using this
    have h2' : a20 * x 0 + a21 * x 1 + x 2 = 0 := by
      have := congrArg (fun v : R3 => v 2) hx; simpa [L, inner_eq_sum3, mk3] using this
    let M := max (|x 0|) (max (|x 1|) (|x 2|))
    have hM0 : |x 0| ≤ M := le_max_left _ _
    have hM1 : |x 1| ≤ M := le_max_of_le_right (le_max_left _ _)
    have hM2 : |x 2| ≤ M := le_max_of_le_right (le_max_right _ _)
    have hMnn : 0 ≤ M := (abs_nonneg _).trans hM0
    have b0 : |x 0| ≤ (1 / 36 : ℝ) * M := by
      have : x 0 = -(a01 * x 1 + a02 * x 2) := by linarith
      rw [this, abs_neg]
      calc |a01 * x 1 + a02 * x 2| ≤ |a01| * |x 1| + |a02| * |x 2| :=
            (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
        _ ≤ (|a01| + |a02|) * M := by nlinarith [abs_nonneg a01, abs_nonneg a02]
        _ ≤ (1 / 36 : ℝ) * M := by nlinarith
    have b1 : |x 1| ≤ (1 / 36 : ℝ) * M := by
      have : x 1 = -(a10 * x 0 + a12 * x 2) := by linarith
      rw [this, abs_neg]
      calc |a10 * x 0 + a12 * x 2| ≤ |a10| * |x 0| + |a12| * |x 2| :=
            (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
        _ ≤ (|a10| + |a12|) * M := by nlinarith [abs_nonneg a10, abs_nonneg a12]
        _ ≤ (1 / 36 : ℝ) * M := by nlinarith
    have b2 : |x 2| ≤ (1 / 36 : ℝ) * M := by
      have : x 2 = -(a20 * x 0 + a21 * x 1) := by linarith
      rw [this, abs_neg]
      calc |a20 * x 0 + a21 * x 1| ≤ |a20| * |x 0| + |a21| * |x 1| :=
            (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
        _ ≤ (|a20| + |a21|) * M := by nlinarith [abs_nonneg a20, abs_nonneg a21]
        _ ≤ (1 / 36 : ℝ) * M := by nlinarith
    have hM_le : M ≤ (1 / 36 : ℝ) * M := max_le b0 (max_le b1 b2)
    have hM0' : M = 0 := by linarith
    ext i; fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, PiLp.zero_apply] <;>
      exact abs_nonpos_iff.mp (by linarith)
  LinearEquiv.toContinuousLinearEquiv
    (LinearEquiv.ofBijective L ⟨hinj, LinearMap.surjective_of_injective hinj⟩)

/-- **Step 3 (Missing-Corner Contraction)**:
Given 3 parallel slabs `K ⊆ {x | ⟨n_k, x⟩ ≤ c_k}` (`n_k` within `1 / 36` of `e_k`) and 3 points
`q0, q1, q2 ∈ K ∩ (0, 1]³` hitting `c_0, c_1, c_2` respectively such that each `q_i` fails the two
neighboring weighted directions (giving active functionals `y` with `η * y_j ≥ y_i + y_k`), the
unique corner `v_*` satisfying `⟨n_k, v_*⟩ = c_k` for all `k = 0, 1, 2` MUST belong to `K`! -/
lemma missing_corner_contraction {K : Set R3}
    (h_inner : (fun z : R3 => ((19 : ℝ) / 20) • z) '' unitCube ⊆ K)
    (h_outer : K ⊆ unitCube)
    {a01 a02 a10 a12 a20 a21 c0 c1 c2 : ℝ}
    (ha0 : |a01| + |a02| ≤ (1 : ℝ) / 36)
    (ha1 : |a10| + |a12| ≤ (1 : ℝ) / 36)
    (ha2 : |a20| + |a21| ≤ (1 : ℝ) / 36)
    (hK0 : ∀ x ∈ K, inner ℝ (mk3 1 a01 a02) x ≤ c0)
    (hK1 : ∀ x ∈ K, inner ℝ (mk3 a10 1 a12) x ≤ c1)
    (hK2 : ∀ x ∈ K, inner ℝ (mk3 a20 a21 1) x ≤ c2)
    {q0 q1 q2 : R3} (hq0K : q0 ∈ K) (hq1K : q1 ∈ K) (hq2K : q2 ∈ K)
    (hq0_pos : 0 ≤ q0 0 ∧ 0 ≤ q0 1 ∧ 0 ≤ q0 2)
    (hq1_pos : 0 ≤ q1 0 ∧ 0 ≤ q1 1 ∧ 0 ≤ q1 2)
    (hq2_pos : 0 ≤ q2 0 ∧ 0 ≤ q2 1 ∧ 0 ≤ q2 2)
    (hq0_hit : inner ℝ (mk3 1 a01 a02) q0 = c0)
    (hq1_hit : inner ℝ (mk3 a10 1 a12) q1 = c1)
    (hq2_hit : inner ℝ (mk3 a20 a21 1) q2 = c2)
    -- Each `q_i` fails the 2 shrunk corner directions toward the other 2 axes:
    (hf01 : ∃ y ∈ activeFace K q0, (1 / 4 : ℝ) * y 1 ≥ y 0 + y 2)
    (hf02 : ∃ y ∈ activeFace K q0, (1 / 4 : ℝ) * y 2 ≥ y 0 + y 1)
    (hf10 : ∃ y ∈ activeFace K q1, (1 / 4 : ℝ) * y 0 ≥ y 1 + y 2)
    (hf12 : ∃ y ∈ activeFace K q1, (1 / 4 : ℝ) * y 2 ≥ y 0 + y 1)
    (hf20 : ∃ y ∈ activeFace K q2, (1 / 4 : ℝ) * y 0 ≥ y 1 + y 2)
    (hf21 : ∃ y ∈ activeFace K q2, (1 / 4 : ℝ) * y 1 ≥ y 0 + y 2) :
    inner ℝ (mk3 1 a01 a02) q0 = c0 ∧ inner ℝ (mk3 a10 1 a12) q0 = c1 ∧
      inner ℝ (mk3 a20 a21 1) q0 = c2 := by
  let n0 := mk3 1 a01 a02; let n1 := mk3 a10 1 a12; let n2 := mk3 a20 a21 1
  let s0 : R3 → ℝ := fun x => c0 - inner ℝ n0 x
  let s1 : R3 → ℝ := fun x => c1 - inner ℝ n1 x
  let s2 : R3 → ℝ := fun x => c2 - inner ℝ n2 x
  have hs_nn : ∀ x ∈ K, 0 ≤ s0 x ∧ 0 ≤ s1 x ∧ 0 ≤ s2 x := fun x hx =>
    ⟨sub_nonneg.mpr (hK0 x hx), sub_nonneg.mpr (hK1 x hx), sub_nonneg.mpr (hK2 x hx)⟩
  let M := max (max (s1 q0) (s2 q0)) (max (max (s0 q1) (s2 q1)) (max (s0 q2) (s1 q2)))
  have hM_nn : 0 ≤ M := (hs_nn q0 hq0K).2.1.trans (le_max_of_le_left (le_max_left _ _))
  -- Core contraction helper: if `y ∈ activeFace K q` (`q ∈ K ∩ [0, 1]³`) has `(1/4) * y_j ≥ y_i + y_k`,
  -- then its `{n0, n1, n2}` expansion `β` satisfies `|β_i| + |β_k| ≤ (1 / 2) * β_j` and `0 < β_j`!
  have hbeta_ratio : ∀ {q y : R3} (hqK : q ∈ K) (_ : 0 ≤ q 0 ∧ 0 ≤ q 1 ∧ 0 ≤ q 2)
      (hy : y ∈ activeFace K q) (j : Fin 3),
      (1 / 4 : ℝ) * y j ≥ (∑ i : Fin 3, y i) - y j →
      ∀ β0 β1 β2 : ℝ,
        |β0 - y 0| + |β1 - y 1| + |β2 - y 2| ≤ (1 / 35 : ℝ) * (|y 0| + |y 1| + |y 2|) →
        let β : Fin 3 → ℝ := ![β0, β1, β2]
        0 < β j ∧ (∑ i : Fin 3, |β i|) - |β j| ≤ (1 / 2 : ℝ) * β j := by
    intro q y hqK hqpos hy j hcone β0 β1 β2 hβ_err β
    have hl1 := polar_l1_bound h_inner hy.1
    have hq_cube := (mem_unitCube_iff q).mp (h_outer hqK)
    have hxy : y 0 * q 0 + y 1 * q 1 + y 2 * q 2 = 1 := by rw [← inner_eq_sum3]; exact hy.2
    have hdec : ∀ r : ℝ, |r| = max r 0 + max (-r) 0 ∧ r = max r 0 - max (-r) 0 := fun r => by
      rcases le_total 0 r with hr | hr
      · exact ⟨by rw [abs_of_nonneg hr, max_eq_left hr, max_eq_right (by linarith), add_zero],
               by rw [max_eq_left hr, max_eq_right (by linarith), sub_zero]⟩
      · exact ⟨by rw [abs_of_nonpos hr, max_eq_right hr, max_eq_left (by linarith), zero_add],
               by rw [max_eq_right hr, max_eq_left (by linarith), zero_sub, neg_neg]⟩
    -- Since `q ∈ [0, 1]³`: `y_k * q_k ≤ max (y_k) 0` for all `k`!
    have hprod_le : ∀ k : Fin 3, y k * q k ≤ max (y k) 0 := fun k => by
      have hqk0 : 0 ≤ q k := by fin_cases k <;> [exact hqpos.1; exact hqpos.2.1; exact hqpos.2.2]
      have hqk1 : q k ≤ 1 := by
        fin_cases k <;> [exact (abs_le.mp hq_cube.1).2; exact (abs_le.mp hq_cube.2.1).2;
          exact (abs_le.mp hq_cube.2.2).2]
      rcases le_total 0 (y k) with h | h
      · rw [max_eq_left h]; nlinarith
      · rw [max_eq_right h]; nlinarith
    have ⟨ha0', hd0'⟩ := hdec (y 0); have ⟨ha1', hd1'⟩ := hdec (y 1); have ⟨ha2', hd2'⟩ := hdec (y 2)
    have hnn0 : 0 ≤ max (y 0) 0 := le_max_right _ _; have hnn0' : 0 ≤ max (-(y 0)) 0 := le_max_right _ _
    have hnn1 : 0 ≤ max (y 1) 0 := le_max_right _ _; have hnn1' : 0 ≤ max (-(y 1)) 0 := le_max_right _ _
    have hnn2 : 0 ≤ max (y 2) 0 := le_max_right _ _; have hnn2' : 0 ≤ max (-(y 2)) 0 := le_max_right _ _
    have hneg_le : max (-(y 0)) 0 + max (-(y 1)) 0 + max (-(y 2)) 0 ≤
        (1 / 19 : ℝ) * (max (y 0) 0 + max (y 1) 0 + max (y 2) 0) := by
      have := hprod_le 0; have := hprod_le 1; have := hprod_le 2; linarith
    have hpos_gt : 0 < max (y 0) 0 + max (y 1) 0 + max (y 2) 0 := by
      have := hprod_le 0; have := hprod_le 1; have := hprod_le 2; linarith
    have htr0 : |β0| ≤ |y 0| + |β0 - y 0| := by
      calc |β0| = |y 0 + (β0 - y 0)| := by ring_nf
        _ ≤ |y 0| + |β0 - y 0| := abs_add_le _ _
    have htr1 : |β1| ≤ |y 1| + |β1 - y 1| := by
      calc |β1| = |y 1 + (β1 - y 1)| := by ring_nf
        _ ≤ |y 1| + |β1 - y 1| := abs_add_le _ _
    have htr2 : |β2| ≤ |y 2| + |β2 - y 2| := by
      calc |β2| = |y 2 + (β2 - y 2)| := by ring_nf
        _ ≤ |y 2| + |β2 - y 2| := abs_add_le _ _
    have hlo0 : y 0 - |β0 - y 0| ≤ β0 := by linarith [(abs_le.mp (le_refl |β0 - y 0|)).1]
    have hlo1 : y 1 - |β1 - y 1| ≤ β1 := by linarith [(abs_le.mp (le_refl |β1 - y 1|)).1]
    have hlo2 : y 2 - |β2 - y 2| ≤ β2 := by linarith [(abs_le.mp (le_refl |β2 - y 2|)).1]
    have h0e : 0 ≤ |β0 - y 0| := abs_nonneg _; have h1e : 0 ≤ |β1 - y 1| := abs_nonneg _
    have h2e : 0 ≤ |β2 - y 2| := abs_nonneg _
    -- Finish all 3 cases `j = 0, 1, 2` directly via `linarith`!
    fin_cases j
    · simp only [Fin.sum_univ_three, Fin.zero_eta, Fin.isValue, β, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hcone ⊢
      have hy0_pos : 0 < y 0 := by linarith
      have hm0 : max (-(y 0)) 0 = 0 := max_eq_right (by linarith)
      have hp0 : max (y 0) 0 = y 0 := max_eq_left hy0_pos.le
      constructor <;> linarith
    · simp only [Fin.sum_univ_three, Fin.mk_one, Fin.isValue, β, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hcone ⊢
      have hy1_pos : 0 < y 1 := by linarith
      have hm1 : max (-(y 1)) 0 = 0 := max_eq_right (by linarith)
      have hp1 : max (y 1) 0 = y 1 := max_eq_left hy1_pos.le
      constructor <;> linarith
    · simp only [Fin.sum_univ_three, Fin.reduceFinMk, Fin.isValue, β, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hcone ⊢
      have hy2_pos : 0 < y 2 := by linarith
      have hm2 : max (-(y 2)) 0 = 0 := max_eq_right (by linarith)
      have hp2 : max (y 2) 0 = y 2 := max_eq_left hy2_pos.le
      constructor <;> linarith
  -- Helper: from `0 ≤ s_a, s_b ≤ M`, `|s_a - s_b| ≤ M`!
  have habs_sub_le : ∀ a b : ℝ, 0 ≤ a → a ≤ M → 0 ≤ b → b ≤ M → |a - b| ≤ M := fun a b _ _ _ _ => by
    rw [abs_le]; constructor <;> linarith
  -- Helper: evaluate `⟨y, q_target - q_src⟩ ≤ 0` in the `{n0, n1, n2}` basis!
  have heval_basis : ∀ {q_src q_tgt y : R3} (hq_tgt : q_tgt ∈ K) (hy : y ∈ activeFace K q_src)
      (β0 β1 β2 : ℝ), y = β0 • n0 + β1 • n1 + β2 • n2 →
      0 ≤ β0 * (s0 q_tgt - s0 q_src) + β1 * (s1 q_tgt - s1 q_src) + β2 * (s2 q_tgt - s2 q_src) := by
    intro q_src q_tgt y hq_tgt hy β0 β1 β2 hy_eq
    have hle : inner ℝ y q_tgt ≤ inner ℝ y q_src := by rw [hy.2]; exact hy.1 q_tgt hq_tgt
    rw [hy_eq, inner_add_left, inner_add_left, inner_add_left, inner_add_left,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_left] at hle
    dsimp only [s0, s1, s2]; linarith
  -- Apply to all 6 ordered pairs to prove every slack is `≤ (1 / 2) * M`!
  have hs00 : s0 q0 = 0 := sub_eq_zero.mpr hq0_hit.symm
  have hs11 : s1 q1 = 0 := sub_eq_zero.mpr hq1_hit.symm
  have hs22 : s2 q2 = 0 := sub_eq_zero.mpr hq2_hit.symm
  have hM_s1q0 : s1 q0 ≤ M := le_max_of_le_left (le_max_left _ _)
  have hM_s2q0 : s2 q0 ≤ M := le_max_of_le_left (le_max_right _ _)
  have hM_s0q1 : s0 q1 ≤ M := le_max_of_le_right (le_max_of_le_left (le_max_left _ _))
  have hM_s2q1 : s2 q1 ≤ M := le_max_of_le_right (le_max_of_le_left (le_max_right _ _))
  have hM_s0q2 : s0 q2 ≤ M := le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  have hM_s1q2 : s1 q2 ≤ M := le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
  have hb_s1q0 : s1 q0 ≤ (1 / 2 : ℝ) * M := by
    obtain ⟨y, hy, hcone⟩ := hf01
    obtain ⟨β0, β1, β2, hyeq, herr⟩ := near_id_basis_expand ha0 ha1 ha2 y
    have ⟨hpos, hrat⟩ := hbeta_ratio hq0K hq0_pos hy 1 (by simp [Fin.sum_univ_three]; linarith) β0 β1 β2 herr
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at hpos hrat
    have hev := heval_basis hq1K hy β0 β1 β2 hyeq
    rw [hs00, hs11, sub_zero, zero_sub] at hev
    have t0 : β0 * s0 q1 ≤ |β0| * M :=
      (le_abs_self _).trans (by rw [abs_mul, abs_of_nonneg (hs_nn q1 hq1K).1]; exact mul_le_mul_of_nonneg_left hM_s0q1 (abs_nonneg _))
    have t2 : β2 * (s2 q1 - s2 q0) ≤ |β2| * M :=
      (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (habs_sub_le _ _ (hs_nn q1 hq1K).2.2 hM_s2q1 (hs_nn q0 hq0K).2.2 hM_s2q0) (abs_nonneg _))
    have hmul : β1 * s1 q0 ≤ (|β0| + |β2|) * M := by linarith only [hev, t0, t2]
    nlinarith only [hpos, hrat, hmul, hM_nn]
  have hb_s2q0 : s2 q0 ≤ (1 / 2 : ℝ) * M := by
    obtain ⟨y, hy, hcone⟩ := hf02
    obtain ⟨β0, β1, β2, hyeq, herr⟩ := near_id_basis_expand ha0 ha1 ha2 y
    have ⟨hpos, hrat⟩ := hbeta_ratio hq0K hq0_pos hy 2 (by simp [Fin.sum_univ_three]; linarith) β0 β1 β2 herr
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at hpos hrat
    have hev := heval_basis hq2K hy β0 β1 β2 hyeq
    rw [hs00, hs22, sub_zero, zero_sub] at hev
    have t0 : β0 * s0 q2 ≤ |β0| * M :=
      (le_abs_self _).trans (by rw [abs_mul, abs_of_nonneg (hs_nn q2 hq2K).1]; exact mul_le_mul_of_nonneg_left hM_s0q2 (abs_nonneg _))
    have t1 : β1 * (s1 q2 - s1 q0) ≤ |β1| * M :=
      (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (habs_sub_le _ _ (hs_nn q2 hq2K).2.1 hM_s1q2 (hs_nn q0 hq0K).2.1 hM_s1q0) (abs_nonneg _))
    have hmul : β2 * s2 q0 ≤ (|β0| + |β1|) * M := by linarith only [hev, t0, t1]
    nlinarith only [hpos, hrat, hmul, hM_nn]
  have hb_s0q1 : s0 q1 ≤ (1 / 2 : ℝ) * M := by
    obtain ⟨y, hy, hcone⟩ := hf10
    obtain ⟨β0, β1, β2, hyeq, herr⟩ := near_id_basis_expand ha0 ha1 ha2 y
    have ⟨hpos, hrat⟩ := hbeta_ratio hq1K hq1_pos hy 0 (by simp [Fin.sum_univ_three]; linarith) β0 β1 β2 herr
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at hpos hrat
    have hev := heval_basis hq0K hy β0 β1 β2 hyeq
    rw [hs00, hs11, sub_zero, zero_sub] at hev
    have t1 : β1 * s1 q0 ≤ |β1| * M :=
      (le_abs_self _).trans (by rw [abs_mul, abs_of_nonneg (hs_nn q0 hq0K).2.1]; exact mul_le_mul_of_nonneg_left hM_s1q0 (abs_nonneg _))
    have t2 : β2 * (s2 q0 - s2 q1) ≤ |β2| * M :=
      (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (habs_sub_le _ _ (hs_nn q0 hq0K).2.2 hM_s2q0 (hs_nn q1 hq1K).2.2 hM_s2q1) (abs_nonneg _))
    have hmul : β0 * s0 q1 ≤ (|β1| + |β2|) * M := by linarith only [hev, t1, t2]
    nlinarith only [hpos, hrat, hmul, hM_nn]
  have hb_s2q1 : s2 q1 ≤ (1 / 2 : ℝ) * M := by
    obtain ⟨y, hy, hcone⟩ := hf12
    obtain ⟨β0, β1, β2, hyeq, herr⟩ := near_id_basis_expand ha0 ha1 ha2 y
    have ⟨hpos, hrat⟩ := hbeta_ratio hq1K hq1_pos hy 2 (by simp [Fin.sum_univ_three]; linarith) β0 β1 β2 herr
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at hpos hrat
    have hev := heval_basis hq2K hy β0 β1 β2 hyeq
    rw [hs11, hs22, sub_zero, zero_sub] at hev
    have t1 : β1 * s1 q2 ≤ |β1| * M :=
      (le_abs_self _).trans (by rw [abs_mul, abs_of_nonneg (hs_nn q2 hq2K).2.1]; exact mul_le_mul_of_nonneg_left hM_s1q2 (abs_nonneg _))
    have t0 : β0 * (s0 q2 - s0 q1) ≤ |β0| * M :=
      (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (habs_sub_le _ _ (hs_nn q2 hq2K).1 hM_s0q2 (hs_nn q1 hq1K).1 hM_s0q1) (abs_nonneg _))
    have hmul : β2 * s2 q1 ≤ (|β0| + |β1|) * M := by linarith only [hev, t0, t1]
    nlinarith only [hpos, hrat, hmul, hM_nn]
  have hb_s0q2 : s0 q2 ≤ (1 / 2 : ℝ) * M := by
    obtain ⟨y, hy, hcone⟩ := hf20
    obtain ⟨β0, β1, β2, hyeq, herr⟩ := near_id_basis_expand ha0 ha1 ha2 y
    have ⟨hpos, hrat⟩ := hbeta_ratio hq2K hq2_pos hy 0 (by simp [Fin.sum_univ_three]; linarith) β0 β1 β2 herr
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at hpos hrat
    have hev := heval_basis hq0K hy β0 β1 β2 hyeq
    rw [hs00, hs22, sub_zero, zero_sub] at hev
    have t2 : β2 * s2 q0 ≤ |β2| * M :=
      (le_abs_self _).trans (by rw [abs_mul, abs_of_nonneg (hs_nn q0 hq0K).2.2]; exact mul_le_mul_of_nonneg_left hM_s2q0 (abs_nonneg _))
    have t1 : β1 * (s1 q0 - s1 q2) ≤ |β1| * M :=
      (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (habs_sub_le _ _ (hs_nn q0 hq0K).2.1 hM_s1q0 (hs_nn q2 hq2K).2.1 hM_s1q2) (abs_nonneg _))
    have hmul : β0 * s0 q2 ≤ (|β1| + |β2|) * M := by linarith only [hev, t1, t2]
    nlinarith only [hpos, hrat, hmul, hM_nn]
  have hb_s1q2 : s1 q2 ≤ (1 / 2 : ℝ) * M := by
    obtain ⟨y, hy, hcone⟩ := hf21
    obtain ⟨β0, β1, β2, hyeq, herr⟩ := near_id_basis_expand ha0 ha1 ha2 y
    have ⟨hpos, hrat⟩ := hbeta_ratio hq2K hq2_pos hy 1 (by simp [Fin.sum_univ_three]; linarith) β0 β1 β2 herr
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at hpos hrat
    have hev := heval_basis hq1K hy β0 β1 β2 hyeq
    rw [hs11, hs22, sub_zero, zero_sub] at hev
    have t2 : β2 * s2 q1 ≤ |β2| * M :=
      (le_abs_self _).trans (by rw [abs_mul, abs_of_nonneg (hs_nn q1 hq1K).2.2]; exact mul_le_mul_of_nonneg_left hM_s2q1 (abs_nonneg _))
    have t0 : β0 * (s0 q1 - s0 q2) ≤ |β0| * M :=
      (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (habs_sub_le _ _ (hs_nn q1 hq1K).1 hM_s0q1 (hs_nn q2 hq2K).1 hM_s0q2) (abs_nonneg _))
    have hmul : β1 * s1 q2 ≤ (|β0| + |β2|) * M := by linarith only [hev, t0, t2]
    nlinarith only [hpos, hrat, hmul, hM_nn]
  have hM_le : M ≤ (1 / 2 : ℝ) * M :=
    max_le (max_le hb_s1q0 hb_s2q0) (max_le (max_le hb_s0q1 hb_s2q1) (max_le hb_s0q2 hb_s1q2))
  have hM0 : M = 0 := by linarith
  have hs1q0_0 : s1 q0 = 0 := le_antisymm (hM_s1q0.trans_eq hM0) (hs_nn q0 hq0K).2.1
  have hs2q0_0 : s2 q0 = 0 := le_antisymm (hM_s2q0.trans_eq hM0) (hs_nn q0 hq0K).2.2
  exact ⟨hq0_hit, by dsimp only [s1] at hs1q0_0; linarith, by dsimp only [s2] at hs2q0_0; linarith⟩

/-- Helper for Theorem I: given the 3 near-orthogonal parallel slabs from all 12 vertical residuals
failing, every one of the 8 slab corners `(s0, s1, s2) ∈ {±1}³` belongs to `K`. -/
private lemma near_cube_corner_of_slabs {K : Set R3} (hK : IsConvexBody K)
    (h_inner : (fun z : R3 => ((19 : ℝ) / 20) • z) '' unitCube ⊆ K)
    (h_outer : K ⊆ unitCube)
    {a01 a02 a10 a12 a20 a21 c0_lo c0_hi c1_lo c1_hi c2_lo c2_hi : ℝ}
    (ha0 : |a01| + |a02| ≤ (1 : ℝ) / 36)
    (ha1 : |a10| + |a12| ≤ (1 : ℝ) / 36)
    (ha2 : |a20| + |a21| ≤ (1 : ℝ) / 36)
    (hK0 : ∀ x ∈ K, c0_lo ≤ inner ℝ (mk3 1 a01 a02) x ∧ inner ℝ (mk3 1 a01 a02) x ≤ c0_hi)
    (hK1 : ∀ x ∈ K, c1_lo ≤ inner ℝ (mk3 a10 1 a12) x ∧ inner ℝ (mk3 a10 1 a12) x ≤ c1_hi)
    (hK2 : ∀ x ∈ K, c2_lo ≤ inner ℝ (mk3 a20 a21 1) x ∧ inner ℝ (mk3 a20 a21 1) x ≤ c2_hi)
    (hhits0 : ∀ i : Fin 4,
      (∃ x ∈ residual_z (cyclicShiftEquiv '' K) (cornerSign i).1 (cornerSign i).2,
        inner ℝ (mk3 a01 a02 1) x = c0_hi) ∧
      (∃ x ∈ residual_z (cyclicShiftEquiv '' K) (cornerSign i).1 (cornerSign i).2,
        inner ℝ (mk3 a01 a02 1) x = c0_lo))
    (hhits1 : ∀ i : Fin 4,
      (∃ x ∈ residual_z ((cyclicShiftEquiv.trans cyclicShiftEquiv) '' K) (cornerSign i).1 (cornerSign i).2,
        inner ℝ (mk3 a12 a10 1) x = c1_hi) ∧
      (∃ x ∈ residual_z ((cyclicShiftEquiv.trans cyclicShiftEquiv) '' K) (cornerSign i).1 (cornerSign i).2,
        inner ℝ (mk3 a12 a10 1) x = c1_lo))
    (hhits2 : ∀ i : Fin 4,
      (∃ x ∈ residual_z K (cornerSign i).1 (cornerSign i).2,
        inner ℝ (mk3 a20 a21 1) x = c2_hi) ∧
      (∃ x ∈ residual_z K (cornerSign i).1 (cornerSign i).2,
        inner ℝ (mk3 a20 a21 1) x = c2_lo))
    (s0 s1 s2 : ℝ) (hs0 : s0 = 1 ∨ s0 = -1) (hs1 : s1 = 1 ∨ s1 = -1) (hs2 : s2 = 1 ∨ s2 = -1) :
    ∃ v ∈ K,
      inner ℝ (mk3 1 a01 a02) v = (if s0 = 1 then c0_hi else c0_lo) ∧
      inner ℝ (mk3 a10 1 a12) v = (if s1 = 1 then c1_hi else c1_lo) ∧
      inner ℝ (mk3 a20 a21 1) v = (if s2 = 1 then c2_hi else c2_lo) := by
  let Ex : R3 ≃L[ℝ] R3 := cyclicShiftEquiv
  let Ey : R3 ≃L[ℝ] R3 := cyclicShiftEquiv.trans cyclicShiftEquiv
  let n0 := mk3 1 a01 a02; let n1 := mk3 a10 1 a12; let n2 := mk3 a20 a21 1
  have hEx_cube : Ex '' unitCube = unitCube := cyclicShift_image_unitCube
  have hExK : IsConvexBody (Ex '' K) := John.isConvexBody_image_linearEquiv hK Ex
  have hEx_in : (fun z : R3 => ((19 : ℝ) / 20) • z) '' unitCube ⊆ Ex '' K := by
    rw [← linearEquiv_image_smul_unitCube hEx_cube]; exact image_mono h_inner
  have hEx_out : Ex '' K ⊆ unitCube := by rw [← hEx_cube]; exact image_mono h_outer
  have hEy_cube : Ey '' unitCube = unitCube := by
    rw [show (⇑Ey : R3 → R3) = cyclicShiftEquiv ∘ cyclicShiftEquiv from rfl,
      Set.image_comp, cyclicShift_image_unitCube, cyclicShift_image_unitCube]
  have hEyK : IsConvexBody (Ey '' K) := John.isConvexBody_image_linearEquiv hK Ey
  have hEy_in : (fun z : R3 => ((19 : ℝ) / 20) • z) '' unitCube ⊆ Ey '' K := by
    rw [← linearEquiv_image_smul_unitCube hEy_cube]; exact image_mono h_inner
  have hEy_out : Ey '' K ⊆ unitCube := by rw [← hEy_cube]; exact image_mono h_outer
  have hs0sq : s0 * s0 = 1 := by rcases hs0 with rfl | rfl <;> norm_num
  have hs1sq : s1 * s1 = 1 := by rcases hs1 with rfl | rfl <;> norm_num
  have hs2sq : s2 * s2 = 1 := by rcases hs2 with rfl | rfl <;> norm_num
  have habs0 : |s0| = 1 := by rcases hs0 with rfl | rfl <;> norm_num
  have habs1 : |s1| = 1 := by rcases hs1 with rfl | rfl <;> norm_num
  have habs2 : |s2| = 1 := by rcases hs2 with rfl | rfl <;> norm_num
  let F := signFlipEquiv s0 s1 s2 hs0sq hs1sq hs2sq
  have hF_cube : F '' unitCube = unitCube := signFlip_image_unitCube hs0sq hs1sq hs2sq
  have hFK : IsConvexBody (F '' K) := John.isConvexBody_image_linearEquiv hK F
  have hF_in : (fun z : R3 => ((19 : ℝ) / 20) • z) '' unitCube ⊆ F '' K := by
    rw [← linearEquiv_image_smul_unitCube hF_cube]; exact image_mono h_inner
  have hF_out : F '' K ⊆ unitCube := by rw [← hF_cube]; exact image_mono h_outer
  have hF0 : (0 : R3) ∈ interior (F '' K) := zero_mem_interior_of_smul_unitCube (by norm_num) hF_in
  let b01 := s0 * s1 * a01; let b02 := s0 * s2 * a02
  let b10 := s1 * s0 * a10; let b12 := s1 * s2 * a12
  let b20 := s2 * s0 * a20; let b21 := s2 * s1 * a21
  let d0 := if s0 = 1 then c0_hi else -c0_lo
  let d1 := if s1 = 1 then c1_hi else -c1_lo
  let d2 := if s2 = 1 then c2_hi else -c2_lo
  have hb0 : |b01| + |b02| ≤ (1 : ℝ) / 36 := by
    dsimp only [b01, b02]; rw [abs_mul, abs_mul, abs_mul, abs_mul, habs0, habs1, habs2]
    simpa only [one_mul] using ha0
  have hb1 : |b10| + |b12| ≤ (1 : ℝ) / 36 := by
    dsimp only [b10, b12]; rw [abs_mul, abs_mul, abs_mul, abs_mul, habs0, habs1, habs2]
    simpa only [one_mul] using ha1
  have hb2 : |b20| + |b21| ≤ (1 : ℝ) / 36 := by
    dsimp only [b20, b21]; rw [abs_mul, abs_mul, abs_mul, abs_mul, habs0, habs1, habs2]
    simpa only [one_mul] using ha2
  have hinner_F0 : ∀ x : R3, inner ℝ (mk3 1 b01 b02) (F x) = s0 * inner ℝ n0 x := fun x => by
    rw [inner_eq_sum3, inner_eq_sum3]
    simp only [F, signFlipEquiv, n0, b01, b02, mk3_0, mk3_1, mk3_2]
    calc 1 * (s0 * x 0) + s0 * s1 * a01 * (s1 * x 1) + s0 * s2 * a02 * (s2 * x 2)
        = s0 * x 0 + s0 * (s1 * s1) * (a01 * x 1) + s0 * (s2 * s2) * (a02 * x 2) := by ring
      _ = s0 * (1 * x 0 + a01 * x 1 + a02 * x 2) := by rw [hs1sq, hs2sq]; ring
  have hinner_F1 : ∀ x : R3, inner ℝ (mk3 b10 1 b12) (F x) = s1 * inner ℝ n1 x := fun x => by
    rw [inner_eq_sum3, inner_eq_sum3]
    simp only [F, signFlipEquiv, n1, b10, b12, mk3_0, mk3_1, mk3_2]
    calc s1 * s0 * a10 * (s0 * x 0) + 1 * (s1 * x 1) + s1 * s2 * a12 * (s2 * x 2)
        = s1 * (s0 * s0) * (a10 * x 0) + s1 * x 1 + s1 * (s2 * s2) * (a12 * x 2) := by ring
      _ = s1 * (a10 * x 0 + 1 * x 1 + a12 * x 2) := by rw [hs0sq, hs2sq]; ring
  have hinner_F2 : ∀ x : R3, inner ℝ (mk3 b20 b21 1) (F x) = s2 * inner ℝ n2 x := fun x => by
    rw [inner_eq_sum3, inner_eq_sum3]
    simp only [F, signFlipEquiv, n2, b20, b21, mk3_0, mk3_1, mk3_2]
    calc s2 * s0 * a20 * (s0 * x 0) + s2 * s1 * a21 * (s1 * x 1) + 1 * (s2 * x 2)
        = s2 * (s0 * s0) * (a20 * x 0) + s2 * (s1 * s1) * (a21 * x 1) + s2 * x 2 := by ring
      _ = s2 * (a20 * x 0 + a21 * x 1 + 1 * x 2) := by rw [hs0sq, hs1sq]; ring
  have hFK0 : ∀ z ∈ F '' K, inner ℝ (mk3 1 b01 b02) z ≤ d0 := by
    rintro _ ⟨x, hx, rfl⟩; rw [hinner_F0]
    dsimp only [d0]; rcases hs0 with rfl | rfl
    · simp only [↓reduceIte, one_mul]; exact (hK0 x hx).2
    · simp only [show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte]; linarith [(hK0 x hx).1]
  have hFK1 : ∀ z ∈ F '' K, inner ℝ (mk3 b10 1 b12) z ≤ d1 := by
    rintro _ ⟨x, hx, rfl⟩; rw [hinner_F1]
    dsimp only [d1]; rcases hs1 with rfl | rfl
    · simp only [↓reduceIte, one_mul]; exact (hK1 x hx).2
    · simp only [show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte]; linarith [(hK1 x hx).1]
  have hFK2 : ∀ z ∈ F '' K, inner ℝ (mk3 b20 b21 1) z ≤ d2 := by
    rintro _ ⟨x, hx, rfl⟩; rw [hinner_F2]
    dsimp only [d2]; rcases hs2 with rfl | rfl
    · simp only [↓reduceIte, one_mul]; exact (hK2 x hx).2
    · simp only [show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte]; linarith [(hK2 x hx).1]
  let idxOf : ℝ → ℝ → Fin 4 := fun u v =>
    if u = 1 then (if v = 1 then 0 else 3) else (if v = 1 then 1 else 2)
  have hidx : ∀ u v : ℝ, (u = 1 ∨ u = -1) → (v = 1 ∨ v = -1) →
      cornerSign (idxOf u v) = (u, v) := fun u v hu hv => by
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
      norm_num [idxOf, cornerSign]
  let i0 := idxOf s1 s2
  have hi0 : cornerSign i0 = (s1, s2) := hidx s1 s2 hs1 hs2
  have hx0_ex : ∃ x0 ∈ K, Ex x0 ∈ residual_z (Ex '' K) s1 s2 ∧ inner ℝ (mk3 1 b01 b02) (F x0) = d0 := by
    rcases hs0 with rfl | rfl
    · obtain ⟨z, hz_res, hz_hit⟩ := (hhits0 i0).1
      have hzK : z ∈ Ex '' K := (hExK.1.isClosed.frontier_eq ▸ hz_res.1).1
      rcases hzK with ⟨x0, hx0K, rfl⟩
      refine ⟨x0, hx0K, by rwa [hi0] at hz_res, ?_⟩
      rw [hinner_F0]; dsimp only [d0]; simp only [↓reduceIte, one_mul]
      have heq : inner ℝ (mk3 a01 a02 1) (Ex x0) = inner ℝ n0 x0 := by
        rw [inner_eq_sum3, inner_eq_sum3]; simp [Ex, cyclicShiftEquiv, n0, mk3]; ring
      linarith
    · obtain ⟨z, hz_res, hz_hit⟩ := (hhits0 i0).2
      have hzK : z ∈ Ex '' K := (hExK.1.isClosed.frontier_eq ▸ hz_res.1).1
      rcases hzK with ⟨x0, hx0K, rfl⟩
      refine ⟨x0, hx0K, by rwa [hi0] at hz_res, ?_⟩
      rw [hinner_F0]; dsimp only [d0]; simp only [show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte]
      have heq : inner ℝ (mk3 a01 a02 1) (Ex x0) = inner ℝ n0 x0 := by
        rw [inner_eq_sum3, inner_eq_sum3]; simp [Ex, cyclicShiftEquiv, n0, mk3]; ring
      linarith
  let i1 := idxOf s2 s0
  have hi1 : cornerSign i1 = (s2, s0) := hidx s2 s0 hs2 hs0
  have hx1_ex : ∃ x1 ∈ K, Ey x1 ∈ residual_z (Ey '' K) s2 s0 ∧ inner ℝ (mk3 b10 1 b12) (F x1) = d1 := by
    rcases hs1 with rfl | rfl
    · obtain ⟨z, hz_res, hz_hit⟩ := (hhits1 i1).1
      have hzK : z ∈ Ey '' K := (hEyK.1.isClosed.frontier_eq ▸ hz_res.1).1
      rcases hzK with ⟨x1, hx1K, rfl⟩
      refine ⟨x1, hx1K, by rwa [hi1] at hz_res, ?_⟩
      rw [hinner_F1]; dsimp only [d1]; simp only [↓reduceIte, one_mul]
      have heq : inner ℝ (mk3 a12 a10 1) (Ey x1) = inner ℝ n1 x1 := by
        rw [inner_eq_sum3, inner_eq_sum3]; simp [Ey, cyclicShiftEquiv, n1, mk3]; ring
      linarith
    · obtain ⟨z, hz_res, hz_hit⟩ := (hhits1 i1).2
      have hzK : z ∈ Ey '' K := (hEyK.1.isClosed.frontier_eq ▸ hz_res.1).1
      rcases hzK with ⟨x1, hx1K, rfl⟩
      refine ⟨x1, hx1K, by rwa [hi1] at hz_res, ?_⟩
      rw [hinner_F1]; dsimp only [d1]; simp only [show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte]
      have heq : inner ℝ (mk3 a12 a10 1) (Ey x1) = inner ℝ n1 x1 := by
        rw [inner_eq_sum3, inner_eq_sum3]; simp [Ey, cyclicShiftEquiv, n1, mk3]; ring
      linarith
  let i2 := idxOf s0 s1
  have hi2 : cornerSign i2 = (s0, s1) := hidx s0 s1 hs0 hs1
  have hx2_ex : ∃ x2 ∈ K, x2 ∈ residual_z K s0 s1 ∧ inner ℝ (mk3 b20 b21 1) (F x2) = d2 := by
    rcases hs2 with rfl | rfl
    · obtain ⟨x2, hx2_res, hx2_hit⟩ := (hhits2 i2).1
      refine ⟨x2, (hK.1.isClosed.frontier_eq ▸ hx2_res.1).1, by rwa [hi2] at hx2_res, ?_⟩
      rw [hinner_F2]; dsimp only [d2]; simp only [↓reduceIte, one_mul]; exact hx2_hit
    · obtain ⟨x2, hx2_res, hx2_hit⟩ := (hhits2 i2).2
      refine ⟨x2, (hK.1.isClosed.frontier_eq ▸ hx2_res.1).1, by rwa [hi2] at hx2_res, ?_⟩
      rw [hinner_F2]; dsimp only [d2]; simp only [show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte]; linarith
  obtain ⟨x0, hx0K, hx0_res, hq0_hit⟩ := hx0_ex
  obtain ⟨x1, hx1K, hx1_res, hq1_hit⟩ := hx1_ex
  obtain ⟨x2, hx2K, hx2_res, hq2_hit⟩ := hx2_ex
  let q0 := F x0; let q1 := F x1; let q2 := F x2
  have hq0K : q0 ∈ F '' K := mem_image_of_mem F hx0K
  have hq1K : q1 ∈ F '' K := mem_image_of_mem F hx1K
  have hq2K : q2 ∈ F '' K := mem_image_of_mem F hx2K
  have hd0_lb : (19 : ℝ) / 20 ≤ d0 := by
    have hv : ((19 : ℝ) / 20) • mk3 1 (if 0 ≤ b01 then 1 else -1) (if 0 ≤ b02 then 1 else -1) ∈ F '' K :=
      hF_in ⟨mk3 1 (if 0 ≤ b01 then 1 else -1) (if 0 ≤ b02 then 1 else -1), by
        intro k; fin_cases k <;> simp [mk3] <;> split_ifs <;> norm_num, rfl⟩
    have hle := hFK0 _ hv
    rw [real_inner_smul_right, inner_eq_sum3] at hle
    simp only [mk3_0, mk3_1, mk3_2, mul_one] at hle
    have h1 : 0 ≤ b01 * (if 0 ≤ b01 then 1 else -1) := by split_ifs with h <;> linarith
    have h2 : 0 ≤ b02 * (if 0 ≤ b02 then 1 else -1) := by split_ifs with h <;> linarith
    linarith
  have hd1_lb : (19 : ℝ) / 20 ≤ d1 := by
    have hv : ((19 : ℝ) / 20) • mk3 (if 0 ≤ b10 then 1 else -1) 1 (if 0 ≤ b12 then 1 else -1) ∈ F '' K :=
      hF_in ⟨mk3 (if 0 ≤ b10 then 1 else -1) 1 (if 0 ≤ b12 then 1 else -1), by
        intro k; fin_cases k <;> simp [mk3] <;> split_ifs <;> norm_num, rfl⟩
    have hle := hFK1 _ hv
    rw [real_inner_smul_right, inner_eq_sum3] at hle
    simp only [mk3_0, mk3_1, mk3_2, mul_one] at hle
    have h1 : 0 ≤ b10 * (if 0 ≤ b10 then 1 else -1) := by split_ifs with h <;> linarith
    have h2 : 0 ≤ b12 * (if 0 ≤ b12 then 1 else -1) := by split_ifs with h <;> linarith
    linarith
  have hd2_lb : (19 : ℝ) / 20 ≤ d2 := by
    have hv : ((19 : ℝ) / 20) • mk3 (if 0 ≤ b20 then 1 else -1) (if 0 ≤ b21 then 1 else -1) 1 ∈ F '' K :=
      hF_in ⟨mk3 (if 0 ≤ b20 then 1 else -1) (if 0 ≤ b21 then 1 else -1) 1, by
        intro k; fin_cases k <;> simp [mk3] <;> split_ifs <;> norm_num, rfl⟩
    have hle := hFK2 _ hv
    rw [real_inner_smul_right, inner_eq_sum3] at hle
    simp only [mk3_0, mk3_1, mk3_2, mul_one] at hle
    have h1 : 0 ≤ b20 * (if 0 ≤ b20 then 1 else -1) := by split_ifs with h <;> linarith
    have h2 : 0 ≤ b21 * (if 0 ≤ b21 then 1 else -1) := by split_ifs with h <;> linarith
    linarith
  have hq0_pos : 0 ≤ q0 0 ∧ 0 ≤ q0 1 ∧ 0 ≤ q0 2 := by
    have hloc := residual_z_loc hExK hEx_in hEx_out hs1 hs2 hx0_res
    have hcube := (mem_unitCube_iff q0).mp (hF_out hq0K)
    have h1 : (17 : ℝ) / 20 < q0 1 := by simpa [q0, F, signFlipEquiv, Ex, cyclicShiftEquiv, mk3] using hloc.1
    have h2 : (17 : ℝ) / 20 < q0 2 := by simpa [q0, F, signFlipEquiv, Ex, cyclicShiftEquiv, mk3] using hloc.2
    rw [inner_eq_sum3] at hq0_hit; simp only [mk3_0, mk3_1, mk3_2, one_mul] at hq0_hit
    have h0_ge : 0 ≤ q0 0 := by
      have t1 : |b01 * q0 1| ≤ |b01| := by
        rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) hcube.2.1)
      have t2 : |b02 * q0 2| ≤ |b02| := by
        rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) hcube.2.2)
      linarith [(abs_le.mp t1).2, (abs_le.mp t2).2]
    exact ⟨h0_ge, by linarith, by linarith⟩
  have hq1_pos : 0 ≤ q1 0 ∧ 0 ≤ q1 1 ∧ 0 ≤ q1 2 := by
    have hloc := residual_z_loc hEyK hEy_in hEy_out hs2 hs0 hx1_res
    have hcube := (mem_unitCube_iff q1).mp (hF_out hq1K)
    have h2 : (17 : ℝ) / 20 < q1 2 := by simpa [q1, F, signFlipEquiv, Ey, cyclicShiftEquiv, mk3] using hloc.1
    have h0' : (17 : ℝ) / 20 < q1 0 := by simpa [q1, F, signFlipEquiv, Ey, cyclicShiftEquiv, mk3] using hloc.2
    rw [inner_eq_sum3] at hq1_hit; simp only [mk3_0, mk3_1, mk3_2, one_mul] at hq1_hit
    have h1_ge : 0 ≤ q1 1 := by
      have t0 : |b10 * q1 0| ≤ |b10| := by
        rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) hcube.1)
      have t2 : |b12 * q1 2| ≤ |b12| := by
        rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) hcube.2.2)
      linarith [(abs_le.mp t0).2, (abs_le.mp t2).2]
    exact ⟨by linarith, h1_ge, by linarith⟩
  have hq2_pos : 0 ≤ q2 0 ∧ 0 ≤ q2 1 ∧ 0 ≤ q2 2 := by
    have hloc := residual_z_loc hK h_inner h_outer hs0 hs1 hx2_res
    have hcube := (mem_unitCube_iff q2).mp (hF_out hq2K)
    have h0' : (17 : ℝ) / 20 < q2 0 := by simpa [q2, F, signFlipEquiv, mk3] using hloc.1
    have h1 : (17 : ℝ) / 20 < q2 1 := by simpa [q2, F, signFlipEquiv, mk3] using hloc.2
    rw [inner_eq_sum3] at hq2_hit; simp only [mk3_0, mk3_1, mk3_2, one_mul] at hq2_hit
    have h2_ge : 0 ≤ q2 2 := by
      have t0 : |b20 * q2 0| ≤ |b20| := by
        rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) hcube.1)
      have t1 : |b21 * q2 1| ≤ |b21| := by
        rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) hcube.2.1)
      linarith [(abs_le.mp t0).2, (abs_le.mp t1).2]
    exact ⟨by linarith, by linarith, h2_ge⟩
  have hfail_dir : ∀ {q v : R3}, q ∈ frontier (F '' K) → v ≠ 0 → ¬ Illuminates (F '' K) v q →
      ∃ y ∈ activeFace (F '' K) q, 0 ≤ inner ℝ y v := by
    intro q v hqfr hv hnot
    rw [illuminates_iff_activeFace hFK hF0 hqfr hv] at hnot
    push Not at hnot; exact hnot
  have hq0_fr : q0 ∈ frontier (F '' K) := by
    have hfr1 := frontier_image_affine (K := K) Ex 0; simp only [add_zero] at hfr1
    have hfr2 := frontier_image_affine (K := K) F 0; simp only [add_zero] at hfr2
    have hx0_fr : x0 ∈ frontier K := by
      have := hx0_res.1; rw [hfr1] at this
      rcases this with ⟨z, hz, hzx⟩; exact Ex.injective hzx ▸ hz
    rw [hfr2]; exact mem_image_of_mem F hx0_fr
  have hq1_fr : q1 ∈ frontier (F '' K) := by
    have hfr1 := frontier_image_affine (K := K) Ey 0; simp only [add_zero] at hfr1
    have hfr2 := frontier_image_affine (K := K) F 0; simp only [add_zero] at hfr2
    have hx1_fr : x1 ∈ frontier K := by
      have := hx1_res.1; rw [hfr1] at this
      rcases this with ⟨z, hz, hzx⟩; exact Ey.injective hzx ▸ hz
    rw [hfr2]; exact mem_image_of_mem F hx1_fr
  have hq2_fr : q2 ∈ frontier (F '' K) := by
    have hfr2 := frontier_image_affine (K := K) F 0; simp only [add_zero] at hfr2
    rw [hfr2]; exact mem_image_of_mem F hx2_res.1
  have hnot_illum_trans : ∀ (E : R3 ≃L[ℝ] R3) (d x : R3),
      ¬ Illuminates (E '' K) d (E x) → ¬ Illuminates (F '' K) (F (E.symm d)) (F x) := by
    intro E d x hnot h
    apply hnot
    have h1 := (illuminates_image_affine_iff (K := K) F 0 (E.symm d) x)
    simp only [add_zero] at h1
    have h2 := (illuminates_image_affine_iff (K := K) E 0 (E.symm d) x)
    simp only [add_zero, E.apply_symm_apply] at h2
    exact h2.mpr (h1.mp h)
  have hf01 : ∃ y ∈ activeFace (F '' K) q0, (1 / 4 : ℝ) * y 1 ≥ y 0 + y 2 := by
    let j : Fin 6 := if s0 = 1 then 3 else 2
    have hdir : F (Ex.symm (D6_z s1 s2 j)) = mk3 (-1) (1 / 4 : ℝ) (-1) := by
      dsimp only [j]; rcases hs0 with rfl | rfl <;>
        (simp only [↓reduceIte, show (-1 : ℝ) ≠ 1 by norm_num]; ext k; fin_cases k <;>
          simp [F, signFlipEquiv, Ex, cyclicShiftEquiv, D6_z, mk3] <;>
          nlinarith only [hs1sq, hs2sq])
    have hne : mk3 (-1) (1 / 4 : ℝ) (-1) ≠ 0 := fun h => by
      have := congrArg (fun v : R3 => v 0) h; simp [mk3] at this
    obtain ⟨y, hy, hge⟩ := hfail_dir hq0_fr hne (hdir ▸ hnot_illum_trans Ex _ x0 (hx0_res.2 j))
    rw [inner_eq_sum3] at hge; simp only [mk3_0, mk3_1, mk3_2] at hge
    exact ⟨y, hy, by linarith⟩
  have hf02 : ∃ y ∈ activeFace (F '' K) q0, (1 / 4 : ℝ) * y 2 ≥ y 0 + y 1 := by
    let j : Fin 6 := if s0 = 1 then 5 else 4
    have hdir : F (Ex.symm (D6_z s1 s2 j)) = mk3 (-1) (-1) (1 / 4 : ℝ) := by
      dsimp only [j]; rcases hs0 with rfl | rfl <;>
        (simp only [↓reduceIte, show (-1 : ℝ) ≠ 1 by norm_num]; ext k; fin_cases k <;>
          simp [F, signFlipEquiv, Ex, cyclicShiftEquiv, D6_z, mk3] <;>
          nlinarith only [hs1sq, hs2sq])
    have hne : mk3 (-1) (-1) (1 / 4 : ℝ) ≠ 0 := fun h => by
      have := congrArg (fun v : R3 => v 0) h; simp [mk3] at this
    obtain ⟨y, hy, hge⟩ := hfail_dir hq0_fr hne (hdir ▸ hnot_illum_trans Ex _ x0 (hx0_res.2 j))
    rw [inner_eq_sum3] at hge; simp only [mk3_0, mk3_1, mk3_2] at hge
    exact ⟨y, hy, by linarith⟩
  have hf10 : ∃ y ∈ activeFace (F '' K) q1, (1 / 4 : ℝ) * y 0 ≥ y 1 + y 2 := by
    let j : Fin 6 := if s1 = 1 then 5 else 4
    have hdir : F (Ey.symm (D6_z s2 s0 j)) = mk3 (1 / 4 : ℝ) (-1) (-1) := by
      dsimp only [j]; rcases hs1 with rfl | rfl <;>
        (simp only [↓reduceIte, show (-1 : ℝ) ≠ 1 by norm_num]; ext k; fin_cases k <;>
          simp [F, signFlipEquiv, Ey, cyclicShiftEquiv, D6_z, mk3] <;>
          nlinarith only [hs0sq, hs2sq])
    have hne : mk3 (1 / 4 : ℝ) (-1) (-1) ≠ 0 := fun h => by
      have := congrArg (fun v : R3 => v 1) h; simp [mk3] at this
    obtain ⟨y, hy, hge⟩ := hfail_dir hq1_fr hne (hdir ▸ hnot_illum_trans Ey _ x1 (hx1_res.2 j))
    rw [inner_eq_sum3] at hge; simp only [mk3_0, mk3_1, mk3_2] at hge
    exact ⟨y, hy, by linarith⟩
  have hf12 : ∃ y ∈ activeFace (F '' K) q1, (1 / 4 : ℝ) * y 2 ≥ y 0 + y 1 := by
    let j : Fin 6 := if s1 = 1 then 3 else 2
    have hdir : F (Ey.symm (D6_z s2 s0 j)) = mk3 (-1) (-1) (1 / 4 : ℝ) := by
      dsimp only [j]; rcases hs1 with rfl | rfl <;>
        (simp only [↓reduceIte, show (-1 : ℝ) ≠ 1 by norm_num]; ext k; fin_cases k <;>
          simp [F, signFlipEquiv, Ey, cyclicShiftEquiv, D6_z, mk3] <;>
          nlinarith only [hs0sq, hs2sq])
    have hne : mk3 (-1) (-1) (1 / 4 : ℝ) ≠ 0 := fun h => by
      have := congrArg (fun v : R3 => v 0) h; simp [mk3] at this
    obtain ⟨y, hy, hge⟩ := hfail_dir hq1_fr hne (hdir ▸ hnot_illum_trans Ey _ x1 (hx1_res.2 j))
    rw [inner_eq_sum3] at hge; simp only [mk3_0, mk3_1, mk3_2] at hge
    exact ⟨y, hy, by linarith⟩
  have hf20 : ∃ y ∈ activeFace (F '' K) q2, (1 / 4 : ℝ) * y 0 ≥ y 1 + y 2 := by
    let j : Fin 6 := if s2 = 1 then 3 else 2
    have hdir : F (D6_z s0 s1 j) = mk3 (1 / 4 : ℝ) (-1) (-1) := by
      dsimp only [j]; rcases hs2 with rfl | rfl <;>
        (simp only [↓reduceIte, show (-1 : ℝ) ≠ 1 by norm_num]; ext k; fin_cases k <;>
          simp [F, signFlipEquiv, D6_z, mk3] <;>
          nlinarith only [hs0sq, hs1sq])
    have hne : mk3 (1 / 4 : ℝ) (-1) (-1) ≠ 0 := fun h => by
      have := congrArg (fun v : R3 => v 1) h; simp [mk3] at this
    have hnot2 : ¬ Illuminates (F '' K) (F (D6_z s0 s1 j)) (F x2) := fun h =>
      hx2_res.2 j (by
        have hiff := illuminates_image_affine_iff (K := K) F 0 (D6_z s0 s1 j) x2
        simp only [add_zero] at hiff; exact hiff.mp h)
    obtain ⟨y, hy, hge⟩ := hfail_dir hq2_fr hne (hdir ▸ hnot2)
    rw [inner_eq_sum3] at hge; simp only [mk3_0, mk3_1, mk3_2] at hge
    exact ⟨y, hy, by linarith⟩
  have hf21 : ∃ y ∈ activeFace (F '' K) q2, (1 / 4 : ℝ) * y 1 ≥ y 0 + y 2 := by
    let j : Fin 6 := if s2 = 1 then 5 else 4
    have hdir : F (D6_z s0 s1 j) = mk3 (-1) (1 / 4 : ℝ) (-1) := by
      dsimp only [j]; rcases hs2 with rfl | rfl <;>
        (simp only [↓reduceIte, show (-1 : ℝ) ≠ 1 by norm_num]; ext k; fin_cases k <;>
          simp [F, signFlipEquiv, D6_z, mk3] <;>
          nlinarith only [hs0sq, hs1sq])
    have hne : mk3 (-1) (1 / 4 : ℝ) (-1) ≠ 0 := fun h => by
      have := congrArg (fun v : R3 => v 0) h; simp [mk3] at this
    have hnot2 : ¬ Illuminates (F '' K) (F (D6_z s0 s1 j)) (F x2) := fun h =>
      hx2_res.2 j (by
        have hiff := illuminates_image_affine_iff (K := K) F 0 (D6_z s0 s1 j) x2
        simp only [add_zero] at hiff; exact hiff.mp h)
    obtain ⟨y, hy, hge⟩ := hfail_dir hq2_fr hne (hdir ▸ hnot2)
    rw [inner_eq_sum3] at hge; simp only [mk3_0, mk3_1, mk3_2] at hge
    exact ⟨y, hy, by linarith⟩
  obtain ⟨hc0, hc1, hc2⟩ := missing_corner_contraction hF_in hF_out hb0 hb1 hb2
    hFK0 hFK1 hFK2 hq0K hq1K hq2K hq0_pos hq1_pos hq2_pos hq0_hit hq1_hit hq2_hit
    hf01 hf02 hf10 hf12 hf20 hf21
  refine ⟨x0, hx0K, ?_, ?_, ?_⟩
  · rw [hinner_F0] at hc0; dsimp only [d0] at hc0
    rcases hs0 with rfl | rfl <;>
      (simp only [↓reduceIte, show (-1 : ℝ) ≠ 1 by norm_num] at hc0 ⊢; linarith only [hc0])
  · rw [hinner_F1] at hc1; dsimp only [d1] at hc1
    rcases hs1 with rfl | rfl <;>
      (simp only [↓reduceIte, show (-1 : ℝ) ≠ 1 by norm_num] at hc1 ⊢; linarith only [hc1])
  · rw [hinner_F2] at hc2; dsimp only [d2] at hc2
    rcases hs2 with rfl | rfl <;>
      (simp only [↓reduceIte, show (-1 : ℝ) ≠ 1 by norm_num] at hc2 ⊢; linarith only [hc2])

/-- **Theorem I (Standard Position, Illumination Form)**:
If `(19 / 20) • unitCube ⊆ K ⊆ unitCube` and `K` is not a parallelepiped, then `∂K` is illuminated
by 7 nonzero directions (`D₆^(1/4)(e) ∪ {d₇}` for one of the 12 edges `e` of `[-1, 1]³`). -/
theorem near_cube_standard_illumination {K : Set R3} (hK : IsConvexBody K)
    (h_not_para : ¬ IsParallelepiped K)
    (h_inner : (fun z : R3 => ((19 : ℝ) / 20) • z) '' unitCube ⊆ K)
    (h_outer : K ⊆ unitCube) :
    ∃ (d : Fin 7 → R3), (∀ i, d i ≠ 0) ∧
      ∀ x ∈ frontier K, ∃ i : Fin 7, Illuminates K (d i) x := by
  have _h0 : (0 : R3) ∈ interior K := zero_mem_interior_of_smul_unitCube (by norm_num) h_inner
  -- Helper: if some vertical edge of an image `E '' K` (`E` orthogonal cube symmetry) has an
  -- illuminable residual, pull the 7 directions back to `K`!
  have hpull : ∀ (E : R3 ≃L[ℝ] R3),
      (∃ i : Fin 4, ∃ u : R3, ∀ x ∈ residual_z (E '' K) (cornerSign i).1 (cornerSign i).2,
        Illuminates (E '' K) u x) →
      ∃ (d : Fin 7 → R3), (∀ j, d j ≠ 0) ∧
        ∀ x ∈ frontier K, ∃ j : Fin 7, Illuminates K (d j) x := by
    rintro E ⟨i, u, hu⟩
    -- Replace `u` by `mk3 1 0 0` if `u = 0` (which can only happen if residual is empty).
    let u' : R3 := if u = 0 then mk3 1 0 0 else u
    have hu'_ne : u' ≠ 0 := by
      dsimp only [u']; split_ifs with h
      · intro h0'; have := congrArg (fun v : R3 => v 0) h0'; simp [mk3] at this
      · exact h
    have hu' : ∀ x ∈ residual_z (E '' K) (cornerSign i).1 (cornerSign i).2,
        Illuminates (E '' K) u' x := by
      intro x hx
      dsimp only [u']; split_ifs with h
      · exfalso; exact (hu x hx).1 h
      · exact hu x hx
    let dE : Fin 7 → R3 := fun j =>
      if h6 : j.1 < 6 then D6_z (cornerSign i).1 (cornerSign i).2 ⟨j.1, h6⟩ else u'
    refine ⟨fun j => E.symm (dE j), fun j => ?_, fun x hx => ?_⟩
    · intro h0'
      have hd0 : dE j = 0 := E.symm.injective (by rwa [map_zero])
      dsimp only [dE] at hd0
      split_ifs at hd0 with h6
      · exact D6_z_ne_zero (cornerSign_pm i).1 (cornerSign_pm i).2 ⟨j.1, h6⟩ hd0
      · exact hu'_ne hd0
    · have hEx_fr : E x ∈ frontier (E '' K) := by
        have := frontier_image_affine (K := K) E 0; simp only [add_zero] at this
        rw [this]; exact mem_image_of_mem E hx
      by_cases hres : E x ∈ residual_z (E '' K) (cornerSign i).1 (cornerSign i).2
      · refine ⟨6, ?_⟩
        have hill := hu' (E x) hres
        have hd6 : E (E.symm (dE 6)) = u' := by
          rw [E.apply_symm_apply]; simp [dE]
        have hiff := illuminates_image_affine_iff (K := K) E 0 (E.symm (dE 6)) x
        simp only [add_zero, hd6] at hiff
        exact hiff.mp hill
      · simp only [residual_z, Set.mem_ofPred_eq, hEx_fr, true_and, not_forall, not_not] at hres
        obtain ⟨k, hk⟩ := hres
        refine ⟨⟨k.1, by omega⟩, ?_⟩
        have hdk : E (E.symm (dE ⟨k.1, by omega⟩)) = D6_z (cornerSign i).1 (cornerSign i).2 k := by
          rw [E.apply_symm_apply]; simp [dE, k.isLt]
        have hiff := illuminates_image_affine_iff (K := K) E 0 (E.symm (dE ⟨k.1, by omega⟩)) x
        simp only [add_zero, hdk] at hiff
        exact hiff.mp hk
  -- Test all 3 coordinate axes: `E_z = id`, `E_x = cyclicShift` (moves `x → z`), `E_y = cyclicShift²` (moves `y → z`)!
  let Ez : R3 ≃L[ℝ] R3 := ContinuousLinearEquiv.refl ℝ R3
  let Ex : R3 ≃L[ℝ] R3 := cyclicShiftEquiv
  let Ey : R3 ≃L[ℝ] R3 := cyclicShiftEquiv.trans cyclicShiftEquiv
  by_cases hFz : ∃ i : Fin 4, ∃ u : R3, ∀ x ∈ residual_z (Ez '' K) (cornerSign i).1 (cornerSign i).2,
      Illuminates (Ez '' K) u x
  · exact hpull Ez hFz
  by_cases hFx : ∃ i : Fin 4, ∃ u : R3, ∀ x ∈ residual_z (Ex '' K) (cornerSign i).1 (cornerSign i).2,
      Illuminates (Ex '' K) u x
  · exact hpull Ex hFx
  by_cases hFy : ∃ i : Fin 4, ∃ u : R3, ∀ x ∈ residual_z (Ey '' K) (cornerSign i).1 (cornerSign i).2,
      Illuminates (Ey '' K) u x
  · exact hpull Ey hFy
  -- All 12 edges fail! Apply Step 2 (`single_axis_slab_rigidity`) to all 3 axes!
  exfalso
  rw [not_exists] at hFz hFx hFy
  have hEz_eq : Ez '' K = K := by ext x; simp [Ez]
  rw [hEz_eq] at hFz
  obtain ⟨a20, a21, c2_lo, c2_hi, ha2, hslab2, hhits2⟩ :=
    single_axis_slab_rigidity hK h_inner h_outer hFz
  -- Axis `x` via `Ex` (`(Ex z) = (z 1, z 2, z 0)`): `inner (mk3 b1 b2 1) (Ex z) = inner (mk3 1 b1 b2) z`!
  have hEx_cube : Ex '' unitCube = unitCube := cyclicShift_image_unitCube
  have hExK : IsConvexBody (Ex '' K) := John.isConvexBody_image_linearEquiv hK Ex
  have hEx_in : (fun z : R3 => ((19 : ℝ) / 20) • z) '' unitCube ⊆ Ex '' K := by
    rw [← linearEquiv_image_smul_unitCube hEx_cube]; exact image_mono h_inner
  have hEx_out : Ex '' K ⊆ unitCube := by rw [← hEx_cube]; exact image_mono h_outer
  obtain ⟨a01, a02, c0_lo, c0_hi, ha0, hslab0, hhits0⟩ :=
    single_axis_slab_rigidity hExK hEx_in hEx_out hFx
  -- Axis `y` via `Ey` (`(Ey z) = (z 2, z 0, z 1)`): `inner (mk3 d1 d2 1) (Ey z) = inner (mk3 d2 1 d1) z`!
  have hEy_cube : Ey '' unitCube = unitCube := by
    rw [show (⇑Ey : R3 → R3) = cyclicShiftEquiv ∘ cyclicShiftEquiv from rfl,
      Set.image_comp, cyclicShift_image_unitCube, cyclicShift_image_unitCube]
  have hEyK : IsConvexBody (Ey '' K) := John.isConvexBody_image_linearEquiv hK Ey
  have hEy_in : (fun z : R3 => ((19 : ℝ) / 20) • z) '' unitCube ⊆ Ey '' K := by
    rw [← linearEquiv_image_smul_unitCube hEy_cube]; exact image_mono h_inner
  have hEy_out : Ey '' K ⊆ unitCube := by rw [← hEy_cube]; exact image_mono h_outer
  obtain ⟨a12, a10, c1_lo, c1_hi, ha1', hslab1, hhits1⟩ :=
    single_axis_slab_rigidity hEyK hEy_in hEy_out hFy
  have ha1 : |a10| + |a12| ≤ (1 : ℝ) / 36 := by linarith
  -- Translate the 3 parallel slabs directly into `K`-coordinates!
  let n0 := mk3 1 a01 a02; let n1 := mk3 a10 1 a12; let n2 := mk3 a20 a21 1
  have hK0 : ∀ x ∈ K, c0_lo ≤ inner ℝ n0 x ∧ inner ℝ n0 x ≤ c0_hi := fun x hx => by
    have h := hslab0 (Ex x) (mem_image_of_mem Ex hx)
    have heq : inner ℝ (mk3 a01 a02 1) (Ex x) = inner ℝ n0 x := by
      rw [inner_eq_sum3, inner_eq_sum3]; simp [Ex, cyclicShiftEquiv, n0, mk3]; ring
    rwa [← heq]
  have hK1 : ∀ x ∈ K, c1_lo ≤ inner ℝ n1 x ∧ inner ℝ n1 x ≤ c1_hi := fun x hx => by
    have h := hslab1 (Ey x) (mem_image_of_mem Ey hx)
    have heq : inner ℝ (mk3 a12 a10 1) (Ey x) = inner ℝ n1 x := by
      rw [inner_eq_sum3, inner_eq_sum3]; simp [Ey, cyclicShiftEquiv, n1, mk3]; ring
    rwa [← heq]
  have hK2 : ∀ x ∈ K, c2_lo ≤ inner ℝ n2 x ∧ inner ℝ n2 x ≤ c2_hi := hslab2
  -- Prove ALL 8 corners of the slab parallelepiped `P` belong to `K` via sign flips + Step 3!
  have hall_corners : ∀ s0 s1 s2 : ℝ,
      (s0 = 1 ∨ s0 = -1) → (s1 = 1 ∨ s1 = -1) → (s2 = 1 ∨ s2 = -1) →
      ∃ v ∈ K,
        inner ℝ n0 v = (if s0 = 1 then c0_hi else c0_lo) ∧
        inner ℝ n1 v = (if s1 = 1 then c1_hi else c1_lo) ∧
        inner ℝ n2 v = (if s2 = 1 then c2_hi else c2_lo) :=
    near_cube_corner_of_slabs hK h_inner h_outer ha0 ha1 ha2 hK0 hK1 hK2 hhits0 hhits1 hhits2
  -- Finally, show `K = P` where `P` is the affine image of `unitCube` under `N_mat⁻¹` (contradicting `h_not_para`)!
  let N_eq := nearIdRowEquiv ha0 ha1 ha2
  -- Show `c_k_lo < c_k_hi` (since `(19/20) • unitCube ⊆ K`)!
  have hwidth : c0_lo < c0_hi ∧ c1_lo < c1_hi ∧ c2_lo < c2_hi := by
    have hp0 : ((19 : ℝ) / 20) • mk3 1 0 0 ∈ K := h_inner ⟨mk3 1 0 0, fun i => by fin_cases i <;> simp [mk3], rfl⟩
    have hm0 : ((19 : ℝ) / 20) • mk3 (-1) 0 0 ∈ K := h_inner ⟨mk3 (-1) 0 0, fun i => by fin_cases i <;> simp [mk3], rfl⟩
    have hp1 : ((19 : ℝ) / 20) • mk3 0 1 0 ∈ K := h_inner ⟨mk3 0 1 0, fun i => by fin_cases i <;> simp [mk3], rfl⟩
    have hm1 : ((19 : ℝ) / 20) • mk3 0 (-1) 0 ∈ K := h_inner ⟨mk3 0 (-1) 0, fun i => by fin_cases i <;> simp [mk3], rfl⟩
    have hp2 : ((19 : ℝ) / 20) • mk3 0 0 1 ∈ K := h_inner ⟨mk3 0 0 1, fun i => by fin_cases i <;> simp [mk3], rfl⟩
    have hm2 : ((19 : ℝ) / 20) • mk3 0 0 (-1) ∈ K := h_inner ⟨mk3 0 0 (-1), fun i => by fin_cases i <;> simp [mk3], rfl⟩
    have h0a := (hK0 _ hp0).2; have h0b := (hK0 _ hm0).1
    have h1a := (hK1 _ hp1).2; have h1b := (hK1 _ hm1).1
    have h2a := (hK2 _ hp2).2; have h2b := (hK2 _ hm2).1
    rw [real_inner_smul_right, inner_eq_sum3] at h0a h0b h1a h1b h2a h2b
    simp only [n0, n1, n2, mk3_0, mk3_1, mk3_2] at h0a h0b h1a h1b h2a h2b
    exact ⟨by linarith, by linarith, by linarith⟩
  let r0 := (c0_hi - c0_lo) / 2; let m0 := (c0_hi + c0_lo) / 2
  let r1 := (c1_hi - c1_lo) / 2; let m1 := (c1_hi + c1_lo) / 2
  let r2 := (c2_hi - c2_lo) / 2; let m2 := (c2_hi + c2_lo) / 2
  have hr0 : 0 < r0 := by dsimp only [r0]; linarith
  have hr1 : 0 < r1 := by dsimp only [r1]; linarith
  have hr2 : 0 < r2 := by dsimp only [r2]; linarith
  let D_eq : R3 ≃L[ℝ] R3 := LinearEquiv.toContinuousLinearEquiv
    { toFun := fun z => mk3 (r0 * z 0) (r1 * z 1) (r2 * z 2)
      invFun := fun z => mk3 (r0⁻¹ * z 0) (r1⁻¹ * z 1) (r2⁻¹ * z 2)
      left_inv := fun z => by ext i; fin_cases i <;> simp [mk3, inv_mul_cancel_left₀ hr0.ne',
        inv_mul_cancel_left₀ hr1.ne', inv_mul_cancel_left₀ hr2.ne']
      right_inv := fun z => by ext i; fin_cases i <;> simp [mk3, mul_inv_cancel_left₀ hr0.ne',
        mul_inv_cancel_left₀ hr1.ne', mul_inv_cancel_left₀ hr2.ne']
      map_add' := fun u v => by ext i; fin_cases i <;> simp [mk3, mul_add]
      map_smul' := fun c u => by ext i; fin_cases i <;> (simp [mk3]; ring) }
  let m_vec : R3 := mk3 m0 m1 m2
  let T_eq : R3 ≃L[ℝ] R3 := N_eq.trans D_eq.symm
  let b_vec : R3 := D_eq.symm (-m_vec)
  -- Show `(fun x => T_eq x + b_vec) '' K = unitCube`, whence `IsParallelepiped K`!
  have hTK_eq : (fun x => T_eq x + b_vec) '' K = unitCube := by
    have hTK_sub : (fun x => T_eq x + b_vec) '' K ⊆ unitCube := by
      rintro _ ⟨x, hx, rfl⟩ i
      have h0' := hK0 x hx; have h1' := hK1 x hx; have h2' := hK2 x hx
      fin_cases i
      · change |r0⁻¹ * inner ℝ n0 x + r0⁻¹ * (-m0)| ≤ 1
        rw [← mul_add, abs_mul, abs_inv, abs_of_pos hr0, inv_mul_le_iff₀ hr0, mul_one, abs_le]
        dsimp only [r0, m0]; constructor <;> linarith
      · change |r1⁻¹ * inner ℝ n1 x + r1⁻¹ * (-m1)| ≤ 1
        rw [← mul_add, abs_mul, abs_inv, abs_of_pos hr1, inv_mul_le_iff₀ hr1, mul_one, abs_le]
        dsimp only [r1, m1]; constructor <;> linarith
      · change |r2⁻¹ * inner ℝ n2 x + r2⁻¹ * (-m2)| ≤ 1
        rw [← mul_add, abs_mul, abs_inv, abs_of_pos hr2, inv_mul_le_iff₀ hr2, mul_one, abs_le]
        dsimp only [r2, m2]; constructor <;> linarith
    have hTK_conv : Convex ℝ ((fun x => T_eq x + b_vec) '' K) :=
      (John.isConvexBody_image_affine hK T_eq b_vec).2.1
    have hcube_sub : unitCube ⊆ (fun x => T_eq x + b_vec) '' K := by
      have h1 := convex_contains_box_of_corners hTK_conv (c := 1) zero_le_one (fun s0 s1 s2 hs0 hs1 hs2 => by
        obtain ⟨v, hvK, hv0, hv1, hv2⟩ := hall_corners s0 s1 s2 hs0 hs1 hs2
        refine ⟨T_eq v + b_vec, mem_image_of_mem _ hvK, ?_, ?_, ?_⟩
        · change s0 * (r0⁻¹ * inner ℝ n0 v + r0⁻¹ * (-m0)) ≥ 1
          rw [hv0]
          have hne0 : c0_hi - c0_lo ≠ 0 := sub_ne_zero.mpr hwidth.1.ne'
          have hval : s0 * (r0⁻¹ * (if s0 = 1 then c0_hi else c0_lo) + r0⁻¹ * (-m0)) = 1 := by
            rcases hs0 with rfl | rfl <;>
              (simp only [↓reduceIte, show (-1 : ℝ) ≠ 1 by norm_num]; dsimp only [r0, m0]; field_simp [hne0]; ring)
          exact le_of_eq hval.symm
        · change s1 * (r1⁻¹ * inner ℝ n1 v + r1⁻¹ * (-m1)) ≥ 1
          rw [hv1]
          have hne1 : c1_hi - c1_lo ≠ 0 := sub_ne_zero.mpr hwidth.2.1.ne'
          have hval : s1 * (r1⁻¹ * (if s1 = 1 then c1_hi else c1_lo) + r1⁻¹ * (-m1)) = 1 := by
            rcases hs1 with rfl | rfl <;>
              (simp only [↓reduceIte, show (-1 : ℝ) ≠ 1 by norm_num]; dsimp only [r1, m1]; field_simp [hne1]; ring)
          exact le_of_eq hval.symm
        · change s2 * (r2⁻¹ * inner ℝ n2 v + r2⁻¹ * (-m2)) ≥ 1
          rw [hv2]
          have hne2 : c2_hi - c2_lo ≠ 0 := sub_ne_zero.mpr hwidth.2.2.ne'
          have hval : s2 * (r2⁻¹ * (if s2 = 1 then c2_hi else c2_lo) + r2⁻¹ * (-m2)) = 1 := by
            rcases hs2 with rfl | rfl <;>
              (simp only [↓reduceIte, show (-1 : ℝ) ≠ 1 by norm_num]; dsimp only [r2, m2]; field_simp [hne2]; ring)
          exact le_of_eq hval.symm)
      simpa using h1
    exact Subset.antisymm hTK_sub hcube_sub
  apply h_not_para
  rw [← isParallelepiped_iff_image_affine T_eq b_vec, hTK_eq]
  exact ⟨ContinuousLinearEquiv.refl ℝ R3, 0, by ext x; simp⟩

/-- **Theorem I (General Affine Position, Illumination Form)**:
Every non-parallelepiped compact convex body `K ⊂ ℝ³` with nonempty interior satisfying
`(19 / 20) • unitCube ⊆ (fun x => A x + b) '' K ⊆ unitCube` is illuminated by 7 nonzero directions. -/
theorem near_cube_illumination {K : Set R3} (hK : IsConvexBody K)
    (h_not_para : ¬ IsParallelepiped K)
    (A : R3 ≃L[ℝ] R3) (b : R3)
    (h_inner : (fun z : R3 => ((19 : ℝ) / 20) • z) '' unitCube ⊆ (fun x => A x + b) '' K)
    (h_outer : (fun x => A x + b) '' K ⊆ unitCube) :
    ∃ (d : Fin 7 → R3), (∀ i, d i ≠ 0) ∧
      ∀ x ∈ frontier K, ∃ i : Fin 7, Illuminates K (d i) x := by
  let K' := (fun x => A x + b) '' K
  have hK' : IsConvexBody K' := John.isConvexBody_image_affine hK A b
  have h_not_para' : ¬ IsParallelepiped K' :=
    fun hp => h_not_para ((isParallelepiped_iff_image_affine A b).mp hp)
  obtain ⟨d', hd'_ne, hill'⟩ := near_cube_standard_illumination hK' h_not_para' h_inner h_outer
  refine ⟨fun i => A.symm (d' i), fun i h0 => hd'_ne i (A.symm.injective (by rwa [map_zero])), ?_⟩
  intro x hx
  have hx' : A x + b ∈ frontier K' := (frontier_image_affine (K := K) A b) ▸ mem_image_of_mem _ hx
  obtain ⟨i, hi⟩ := hill' (A x + b) hx'
  refine ⟨i, ?_⟩
  have hiff := illuminates_image_affine_iff (K := K) A b (A.symm (d' i)) x
  rw [A.apply_symm_apply] at hiff
  exact hiff.mp hi

/-- **Theorem I (General Affine Position, Covering Form `c(K) ≤ 7`)**. -/
theorem near_cube_c7 {K : Set R3} (hK : IsConvexBody K)
    (h_not_para : ¬ IsParallelepiped K)
    (A : R3 ≃L[ℝ] R3) (b : R3)
    (h_inner : (fun z : R3 => ((19 : ℝ) / 20) • z) '' unitCube ⊆ (fun x => A x + b) '' K)
    (h_outer : (fun x => A x + b) '' K ⊆ unitCube) :
    ∃ (r : ℝ), 0 < r ∧ r < 1 ∧ ∃ (v : Fin 7 → R3),
      K ⊆ ⋃ i : Fin 7, (fun x => r • x + v i) '' K := by
  obtain ⟨_, _, hill⟩ := near_cube_illumination hK h_not_para A b h_inner h_outer
  exact covering_of_illuminatesBoundary hK (by norm_num : 0 < 7) hill

/-! ### Part 5: Theorem II — Difference-Body Cube Stability Lemma -/

/-- **Difference-Body Cube Stability Lemma**: If `K ⊂ ℝ³` is a compact convex body whose halved
difference body `S = (1/2)(K - K)` satisfies `(1 - α) • unitCube ⊆ S ⊆ unitCube` (`0 ≤ α ≤ 1/2`),
then there exists a translation vector `t : R3` such that
`(1 - 2 * α) • unitCube ⊆ (fun x => x + t) '' K ⊆ unitCube`. -/
theorem diff_body_cube_stability {K : Set R3} (hK : IsConvexBody K) {α : ℝ}
    (_hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2)
    (hS_inner : (fun z : R3 => (1 - α) • z) '' unitCube ⊆ halvedDiff K)
    (hS_outer : halvedDiff K ⊆ unitCube) :
    ∃ t : R3,
      (fun z : R3 => (1 - 2 * α) • z) '' unitCube ⊆ (fun x => x + t) '' K ∧
      (fun x => x + t) '' K ⊆ unitCube := by
  have hKne : K.Nonempty := hK.2.2.mono interior_subset
  -- For each coordinate `i : Fin 3`, take `hi_i = max_{x ∈ K} x i` and `lo_i = min_{x ∈ K} x i`.
  have hmax : ∀ i : Fin 3, ∃ x ∈ K, ∀ y ∈ K, y i ≤ x i := fun i =>
    hK.1.exists_isMaxOn hKne ((continuous_apply i).comp (EuclideanSpace.equiv (Fin 3) ℝ).continuous).continuousOn
  have hmin : ∀ i : Fin 3, ∃ x ∈ K, ∀ y ∈ K, x i ≤ y i := fun i =>
    hK.1.exists_isMinOn hKne ((continuous_apply i).comp (EuclideanSpace.equiv (Fin 3) ℝ).continuous).continuousOn
  choose xmax hxmaxK hxmax using hmax
  choose xmin hxminK hxmin using hmin
  let t : R3 := mk3
    (-((xmax 0 0 + xmin 0 0) / 2))
    (-((xmax 1 1 + xmin 1 1) / 2))
    (-((xmax 2 2 + xmin 2 2) / 2))
  let Kt := (fun x => x + t) '' K
  -- Outer inclusion: `Kt ⊆ unitCube` because `xmax i i - xmin i i ≤ 2` from `halvedDiff K ⊆ unitCube`!
  have hKt_outer : Kt ⊆ unitCube := by
    rintro _ ⟨x, hx, rfl⟩ i
    have hdiff_mem : (1 / 2 : ℝ) • (xmax i - xmin i) ∈ halvedDiff K :=
      ⟨xmax i, hxmaxK i, xmin i, hxminK i, rfl⟩
    have hdiff_le : |(1 / 2 : ℝ) * (xmax i i - xmin i i)| ≤ 1 := hS_outer hdiff_mem i
    have hw : xmax i i - xmin i i ≤ 2 := by
      have := (abs_le.mp hdiff_le).2; linarith
    have hlo : xmin i i ≤ x i := hxmin i x hx
    have hhi : x i ≤ xmax i i := hxmax i x hx
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue] at hlo hhi hw
      change |x 0 + -((xmax 0 0 + xmin 0 0) / 2)| ≤ 1; rw [abs_le]; constructor <;> linarith
    · simp only [Fin.mk_one, Fin.isValue] at hlo hhi hw
      change |x 1 + -((xmax 1 1 + xmin 1 1) / 2)| ≤ 1; rw [abs_le]; constructor <;> linarith
    · simp only [Fin.reduceFinMk, Fin.isValue] at hlo hhi hw
      change |x 2 + -((xmax 2 2 + xmin 2 2) / 2)| ≤ 1; rw [abs_le]; constructor <;> linarith
  -- Inner inclusion: for each of the 8 corners `σ ∈ {±1}³`, `(1 - α) • σ ∈ halvedDiff Kt`, so pick
  -- `a, b ∈ Kt ⊆ unitCube` with `(1/2)(a - b) = (1 - α) • σ`, forcing `σ_i * a_i ≥ 1 - 2α`!
  have hKt_inner : (fun z : R3 => (1 - 2 * α) • z) '' unitCube ⊆ Kt := by
    have hKt_conv : Convex ℝ Kt := (John.isConvexBody_image_affine hK (ContinuousLinearEquiv.refl ℝ R3) t).2.1
    refine convex_contains_box_of_corners hKt_conv (by linarith) ?_
    intro s0 s1 s2 hs0 hs1 hs2
    let σ : R3 := mk3 s0 s1 s2
    have hσ_cube : σ ∈ unitCube := by
      intro i; fin_cases i
      · change |s0| ≤ 1; rcases hs0 with rfl | rfl <;> norm_num
      · change |s1| ≤ 1; rcases hs1 with rfl | rfl <;> norm_num
      · change |s2| ≤ 1; rcases hs2 with rfl | rfl <;> norm_num
    have hmemS : (1 - α) • σ ∈ halvedDiff K := hS_inner ⟨σ, hσ_cube, rfl⟩
    rcases hmemS with ⟨a, haK, b, hbK, hab⟩
    let at' := a + t; let bt' := b + t
    have hat_mem : at' ∈ Kt := mem_image_of_mem _ haK
    have hbt_mem : bt' ∈ Kt := mem_image_of_mem _ hbK
    have hbt_cube := (mem_unitCube_iff bt').mp (hKt_outer hbt_mem)
    have hdiff_eq : ∀ i : Fin 3, (1 / 2 : ℝ) * (at' i - bt' i) = (1 - α) * σ i := fun i => by
      have := congrArg (fun v : R3 => v i) hab
      simp only [at', bt', PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at this ⊢
      linarith
    refine ⟨at', hat_mem, ?_, ?_, ?_⟩
    · have h0 := hdiff_eq 0; simp only [σ, mk3_0] at h0
      have hb0 := abs_le.mp hbt_cube.1
      rcases hs0 with rfl | rfl <;> linarith
    · have h1 := hdiff_eq 1; simp only [σ, mk3_1] at h1
      have hb1 := abs_le.mp hbt_cube.2.1
      rcases hs1 with rfl | rfl <;> linarith
    · have h2 := hdiff_eq 2; simp only [σ, mk3_2] at h2
      have hb2 := abs_le.mp hbt_cube.2.2
      rcases hs2 with rfl | rfl <;> linarith
  exact ⟨t, hKt_inner, hKt_outer⟩

/-- **Theorem II (Difference-Body Near-Cube Illumination Form, `α = 1 / 40`)**. -/
theorem near_cube_diff_body_illumination {K : Set R3} (hK : IsConvexBody K)
    (h_not_para : ¬ IsParallelepiped K)
    (A : R3 ≃L[ℝ] R3)
    (hS_inner : (fun z : R3 => ((39 : ℝ) / 40) • z) '' unitCube ⊆ A '' halvedDiff K)
    (hS_outer : A '' halvedDiff K ⊆ unitCube) :
    ∃ (d : Fin 7 → R3), (∀ i, d i ≠ 0) ∧
      ∀ x ∈ frontier K, ∃ i : Fin 7, Illuminates K (d i) x := by
  have hAK : IsConvexBody (A '' K) := John.isConvexBody_image_linearEquiv hK A
  have hS_eq : halvedDiff (A '' K) = A '' halvedDiff K := John.halvedDiff_image_linearEquiv K A
  rw [← hS_eq] at hS_inner hS_outer
  have h39 : (39 : ℝ) / 40 = 1 - 1 / 40 := by norm_num
  rw [h39] at hS_inner
  obtain ⟨t, ht_in, ht_out⟩ :=
    diff_body_cube_stability hAK (α := 1 / 40) (by norm_num) (by norm_num) hS_inner hS_outer
  have hcomp : (fun x => x + t) '' (A '' K) = (fun x => A x + t) '' K := by
    ext y; simp only [mem_image]; constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨A x, ⟨x, hx, rfl⟩, rfl⟩
  rw [hcomp] at ht_in ht_out
  have h19 : (1 - 2 * ((1 : ℝ) / 40)) = 19 / 20 := by norm_num
  rw [h19] at ht_in
  exact near_cube_illumination hK h_not_para A t ht_in ht_out

/-- **Theorem II (Difference-Body Near-Cube Covering Form `c(K) ≤ 7`, `α = 1 / 40`)**. -/
theorem near_cube_diff_body_c7 {K : Set R3} (hK : IsConvexBody K)
    (h_not_para : ¬ IsParallelepiped K)
    (A : R3 ≃L[ℝ] R3)
    (hS_inner : (fun z : R3 => ((39 : ℝ) / 40) • z) '' unitCube ⊆ A '' halvedDiff K)
    (hS_outer : A '' halvedDiff K ⊆ unitCube) :
    ∃ (r : ℝ), 0 < r ∧ r < 1 ∧ ∃ (v : Fin 7 → R3),
      K ⊆ ⋃ i : Fin 7, (fun x => r • x + v i) '' K := by
  have hAK : IsConvexBody (A '' K) := John.isConvexBody_image_linearEquiv hK A
  have hS_eq : halvedDiff (A '' K) = A '' halvedDiff K := John.halvedDiff_image_linearEquiv K A
  rw [← hS_eq] at hS_inner hS_outer
  have h39 : (39 : ℝ) / 40 = 1 - 1 / 40 := by norm_num
  rw [h39] at hS_inner
  obtain ⟨t, ht_in, ht_out⟩ :=
    diff_body_cube_stability hAK (α := 1 / 40) (by norm_num) (by norm_num) hS_inner hS_outer
  have hcomp : (fun x => x + t) '' (A '' K) = (fun x => A x + t) '' K := by
    ext y; simp only [mem_image]; constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨A x, ⟨x, hx, rfl⟩, rfl⟩
  rw [hcomp] at ht_in ht_out
  have h19 : (1 - 2 * ((1 : ℝ) / 40)) = 19 / 20 := by norm_num
  rw [h19] at ht_in
  exact near_cube_c7 hK h_not_para A t ht_in ht_out

end

end NearCube
end Hadwiger3D
