import Mathlib
import Solution.Interfaces
import Solution.Lassak.DualIllum
import Solution.John.Parallelepiped
import Solution.Prelims.Covering

open Set Metric Finset
open scoped Topology BigOperators

namespace Hadwiger3D
open Lassak
namespace SharpNearCube

noncomputable section

/-!
# Sharp 3D Asymmetric Near-Cube Rigidity (`(4/5) Q₃`) & Difference-Body Stability (`(9/10) Q₃`)

This module proves:
- **Theorem 1** (`near_cube_4_5_illumination` and `near_cube_4_5_c7`): every non-parallelepiped
  convex body `K ⊂ ℝ³` satisfying concentric containment `(4/5) • [-1, 1]³ ⊆ A(K) + b ⊆ [-1, 1]³`
  (`ε = 1/5`, implying Banach–Mazur distance `≤ 5/4`) is illuminated by 7 nonzero directions and
  satisfies `c(K) ≤ 7`.
- **Theorem 2** (`diff_body_9_10_illumination` and `diff_body_9_10_c7`): every non-parallelepiped
  convex body `K ⊂ ℝ³` whose halved difference body `S = (1/2)(K - K)` satisfies
  `(9/10) • [-1, 1]³ ⊆ A(S) ⊆ [-1, 1]³` (`α = 1/10`) satisfies `c(K) ≤ 7`.

Key ingredients widening the explicit radius from `ε = 1/20` to `ε = 1/5`:
1. Sharp `D₆^(13/50)` edge localization at radius `r = 41/100` (`1 - r = 59/100`).
2. **Lower-Hull Affine-Shift 4-Corner Coercivity Lemma** (`four_corner_coercive_41_100`), valid for
   `r = 41/100` (widening the prior `r = 2/11` barrier) in elementary algebra.
3. Exact non-double-counted missing-corner contraction (`κ = 1431/850 ∈ (1, 2)`, contraction ratio
   `γ = 97759/101150 < 1`).
-/

/-! ### Part 0: Coordinate Constructors, Cube Symmetries, and Box Interpolation -/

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
  · rintro ⟨x, hx, rfl⟩ i; fin_cases i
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
    rw [map_smul]; exact ⟨E z, hE ▸ mem_image_of_mem E hz, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    rw [← hE] at hz; rcases hz with ⟨w, hw, rfl⟩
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
      dsimp only; rw [ContinuousLinearEquiv.trans_apply]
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
        dsimp only [e] at hzx; rw [map_add, map_smul]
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

lemma convex_contains_box_of_corners {K : Set R3} (hK : Convex ℝ K) {c : ℝ} (hc : 0 ≤ c)
    (hcorners : ∀ s0 s1 s2 : ℝ, (s0 = 1 ∨ s0 = -1) → (s1 = 1 ∨ s1 = -1) → (s2 = 1 ∨ s2 = -1) →
      ∃ p ∈ K, s0 * p 0 ≥ c ∧ s1 * p 1 ≥ c ∧ s2 * p 2 ≥ c) :
    (fun z : R3 => c • z) '' unitCube ⊆ K := by
  rintro x ⟨z, hz, rfl⟩
  have hx0 : -c ≤ (c • z) 0 ∧ (c • z) 0 ≤ c := by
    have := abs_le.mp (hz 0); simp only [PiLp.smul_apply, smul_eq_mul]; constructor <;> nlinarith
  have hx1 : -c ≤ (c • z) 1 ∧ (c • z) 1 ≤ c := by
    have := abs_le.mp (hz 1); simp only [PiLp.smul_apply, smul_eq_mul]; constructor <;> nlinarith
  have hx2 : -c ≤ (c • z) 2 ∧ (c • z) 2 ≤ c := by
    have := abs_le.mp (hz 2); simp only [PiLp.smul_apply, smul_eq_mul]; constructor <;> nlinarith
  have hstep1 : ∀ s1 s2 : ℝ, (s1 = 1 ∨ s1 = -1) → (s2 = 1 ∨ s2 = -1) →
      ∃ q ∈ K, q 0 = (c • z) 0 ∧ s1 * q 1 ≥ c ∧ s2 * q 2 ≥ c := by
    intro s1 s2 hs1 hs2
    obtain ⟨p_pos, hp_pos, hpp0, hpp1, hpp2⟩ := hcorners 1 s1 s2 (Or.inl rfl) hs1 hs2
    obtain ⟨p_neg, hp_neg, hpn0, hpn1, hpn2⟩ := hcorners (-1) s1 s2 (Or.inr rfl) hs1 hs2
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
  have hstep2 : ∀ s2 : ℝ, (s2 = 1 ∨ s2 = -1) →
      ∃ r ∈ K, r 0 = (c • z) 0 ∧ r 1 = (c • z) 1 ∧ s2 * r 2 ≥ c := by
    intro s2 hs2
    obtain ⟨q_pos, hq_pos, hqp0, hqp1, hqp2⟩ := hstep1 1 s2 (Or.inl rfl) hs2
    obtain ⟨q_neg, hq_neg, hqn0, hqn1, hqn2⟩ := hstep1 (-1) s2 (Or.inr rfl) hs2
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
  obtain ⟨r_pos, hr_pos, hrp0, hrp1, hrp2⟩ := hstep2 1 (Or.inl rfl)
  obtain ⟨r_neg, hr_neg, hrn0, hrn1, hrn2⟩ := hstep2 (-1) (Or.inr rfl)
  by_cases hden : r_pos 2 = r_neg 2
  · have hEq : c • z = r_pos := by
      ext i; fin_cases i
      · exact hrp0.symm
      · exact hrp1.symm
      · change (c • z) 2 = r_pos 2; linarith
    show c • z ∈ K; rwa [hEq]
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
    show c • z ∈ K; rw [hEq]
    exact hK hr_neg hr_pos (by linarith) ht0 (by ring)

def cornerSign : Fin 4 → ℝ × ℝ
  | 0 => (1, 1)
  | 1 => (-1, 1)
  | 2 => (-1, -1)
  | 3 => (1, -1)

lemma cornerSign_pm (i : Fin 4) :
    ((cornerSign i).1 = 1 ∨ (cornerSign i).1 = -1) ∧
    ((cornerSign i).2 = 1 ∨ (cornerSign i).2 = -1) := by
  fin_cases i <;> simp [cornerSign]

lemma polar_l1_bound {K : Set R3}
    (h_inner : (fun z : R3 => ((4 : ℝ) / 5) • z) '' unitCube ⊆ K)
    {y : R3} (hy : y ∈ polarBody K) :
    ((4 : ℝ) / 5) * (|y 0| + |y 1| + |y 2|) ≤ 1 := by
  let s0 : ℝ := if 0 ≤ y 0 then 1 else -1
  let s1 : ℝ := if 0 ≤ y 1 then 1 else -1
  let s2 : ℝ := if 0 ≤ y 2 then 1 else -1
  have hv_mem : ((4 : ℝ) / 5) • mk3 s0 s1 s2 ∈ K :=
    h_inner ⟨mk3 s0 s1 s2, by intro i; fin_cases i <;> simp [mk3, s0, s1, s2] <;> split_ifs <;> norm_num, rfl⟩
  have hle : inner ℝ y (((4 : ℝ) / 5) • mk3 s0 s1 s2) ≤ 1 := hy _ hv_mem
  rw [real_inner_smul_right, inner_eq_sum3] at hle
  have h0 : y 0 * s0 = |y 0| := by dsimp only [s0]; split_ifs with h <;> [rw [mul_one, abs_of_nonneg h]; rw [mul_neg_one, abs_of_neg (lt_of_not_ge h)]]
  have h1 : y 1 * s1 = |y 1| := by dsimp only [s1]; split_ifs with h <;> [rw [mul_one, abs_of_nonneg h]; rw [mul_neg_one, abs_of_neg (lt_of_not_ge h)]]
  have h2 : y 2 * s2 = |y 2| := by dsimp only [s2]; split_ifs with h <;> [rw [mul_one, abs_of_nonneg h]; rw [mul_neg_one, abs_of_neg (lt_of_not_ge h)]]
  simp only [mk3_0, mk3_1, mk3_2, h0, h1, h2] at hle
  exact hle

/-! ### Part 1: Weighted `D₆^(13/50)` Directions and Sharp Localization (`59/100`) -/

/-- The 6 weighted corner directions `D₆^(13/50)(e)` for vertical edge `(s1, s2, ±1)` with `η = 13/50`. -/
def D6_z (s1 s2 : ℝ) : Fin 6 → R3 :=
  ![mk3 s1 s2 1,
    mk3 s1 s2 (-1),
    mk3 ((13 / 50 : ℝ) * s1) (-s2) 1,
    mk3 ((13 / 50 : ℝ) * s1) (-s2) (-1),
    mk3 (-s1) ((13 / 50 : ℝ) * s2) 1,
    mk3 (-s1) ((13 / 50 : ℝ) * s2) (-1)]

lemma D6_z_ne_zero {s1 s2 : ℝ} (_hs1 : s1 = 1 ∨ s1 = -1) (_hs2 : s2 = 1 ∨ s2 = -1) (i : Fin 6) :
    D6_z s1 s2 i ≠ 0 := by
  intro h0
  have h2 : D6_z s1 s2 i 2 = 0 := by rw [h0]; rfl
  fin_cases i <;> simp [D6_z] at h2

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
  rw [← isOpen_compl_iff, Metric.isOpen_iff]
  intro x hx
  simp only [mem_compl_iff, Set.mem_ofPred_eq, not_not] at hx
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

private lemma step1_alg_diag {p0 m0 a1 b1 a2 b2 : ℝ}
    (_hp0 : 0 ≤ p0) (_hm0 : 0 ≤ m0) (ha1 : 0 ≤ a1) (_hb1 : 0 ≤ b1) (ha2 : 0 ≤ a2) (_hb2 : 0 ≤ b2)
    (hmain : (4 / 5 : ℝ) * (p0 + m0 + a1 + b1 + a2 + b2) ≤ (59 / 100 : ℝ) * p0 + m0 + b1 + b2)
    (hxy : 1 ≤ (59 / 100 : ℝ) * p0 + m0 + b1 + b2) :
    (p0 - m0) + (a1 - b1) + (a2 - b2) < 0 := by
  have hpos : 0 < m0 + b1 + b2 := by
    by_contra hle; push Not at hle; linarith
  linarith

private lemma step1_alg_eta {p0 m0 a1 b1 a2 b2 : ℝ}
    (_hp0 : 0 ≤ p0) (_hm0 : 0 ≤ m0) (ha1 : 0 ≤ a1) (hb1 : 0 ≤ b1) (ha2 : 0 ≤ a2) (hb2 : 0 ≤ b2)
    (hmain : (4 / 5 : ℝ) * (p0 + m0 + a1 + b1 + a2 + b2) ≤ (59 / 100 : ℝ) * p0 + m0 + b1 + b2)
    (hxy : 1 ≤ (59 / 100 : ℝ) * p0 + m0 + b1 + b2) :
    (13 / 50 : ℝ) * (p0 - m0) + (a1 - b1) + (a2 - b2) < 0 := by
  have hpos : 0 < m0 + b1 + b2 := by
    by_contra hle; push Not at hle; linarith
  linarith

private lemma pos_neg_decomp (r : ℝ) :
    |r| = max r 0 + max (-r) 0 ∧ r = max r 0 - max (-r) 0 ∧ 0 ≤ max r 0 ∧ 0 ≤ max (-r) 0 := by
  rcases le_total 0 r with hr | hr
  · exact ⟨by rw [abs_of_nonneg hr, max_eq_left hr, max_eq_right (by linarith), add_zero],
           by rw [max_eq_left hr, max_eq_right (by linarith), sub_zero],
           le_max_right _ _, le_max_right _ _⟩
  · exact ⟨by rw [abs_of_nonpos hr, max_eq_right hr, max_eq_left (by linarith), zero_add],
           by rw [max_eq_right hr, max_eq_left (by linarith), zero_sub, neg_neg],
           le_max_right _ _, le_max_right _ _⟩

private lemma mul_le_max_of_le_zero {y t : ℝ} (ht_lo : -1 ≤ t) (ht_hi : t ≤ 0) :
    y * t ≤ max (-y) 0 := by
  rcases le_total 0 y with h | h
  · rw [max_eq_right (by linarith)]; nlinarith
  · rw [max_eq_left (by linarith)]; nlinarith

private lemma mul_le_max_of_ge_zero {y t : ℝ} (ht_lo : 0 ≤ t) (ht_hi : t ≤ 1) :
    y * t ≤ max y 0 := by
  rcases le_total 0 y with h | h
  · rw [max_eq_left h]; nlinarith
  · rw [max_eq_right h]; nlinarith

private lemma mul_le_59_100 {y t : ℝ} (ht_lo : -1 ≤ t) (ht_hi : t ≤ 59 / 100) :
    y * t ≤ (59 / 100 : ℝ) * max y 0 + max (-y) 0 := by
  rcases le_total 0 y with hy | hy
  · rw [max_eq_left hy, max_eq_right (by linarith), add_zero]; nlinarith
  · rw [max_eq_right hy, max_eq_left (by linarith), mul_zero, zero_add]; nlinarith

/-- Sharp Step 1 Localization on the `(+1, +1)` vertical edge: if `(4/5) • unitCube ⊆ K ⊆ unitCube`
and `x ∈ residual_z K 1 1`, then `x 0 > 59/100` and `x 1 > 59/100`. -/
lemma residual_z_loc_pos {K : Set R3} (hK : IsConvexBody K)
    (h_inner : (fun z : R3 => ((4 : ℝ) / 5) • z) '' unitCube ⊆ K)
    (h_outer : K ⊆ unitCube)
    {x : R3} (hx : x ∈ residual_z K 1 1) :
    (59 : ℝ) / 100 < x 0 ∧ (59 : ℝ) / 100 < x 1 := by
  have h0 : (0 : R3) ∈ interior K := zero_mem_interior_of_smul_unitCube (by norm_num) h_inner
  have hxK : x ∈ K := (hK.1.isClosed.frontier_eq ▸ hx.1).1
  have hx_cube := (mem_unitCube_iff x).mp (h_outer hxK)
  have h_l1 : ∀ {y : R3}, y ∈ activeFace K x →
      (4 / 5 : ℝ) * (max (y 0) 0 + max (-(y 0)) 0 + max (y 1) 0 + max (-(y 1)) 0 +
        max (y 2) 0 + max (-(y 2)) 0) ≤ y 0 * x 0 + y 1 * x 1 + y 2 * x 2 ∧
      y 0 * x 0 + y 1 * x 1 + y 2 * x 2 = 1 := fun {y} hy => by
    have hl1 := polar_l1_bound h_inner hy.1
    have hxy : y 0 * x 0 + y 1 * x 1 + y 2 * x 2 = 1 := by rw [← inner_eq_sum3]; exact hy.2
    rw [(pos_neg_decomp (y 0)).1, (pos_neg_decomp (y 1)).1, (pos_neg_decomp (y 2)).1] at hl1
    exact ⟨by linarith, hxy⟩
  have hnot_x0 : ¬ (x 0 ≤ (59 : ℝ) / 100) := by
    intro hx0_le
    rcases le_total (x 1) 0 with hx1 | hx1
    · rcases le_total (x 2) 0 with hx2 | hx2
      · apply hx.2 0
        rw [illuminates_iff_activeFace hK h0 hx.1 (D6_z_ne_zero (Or.inl rfl) (Or.inl rfl) 0)]
        intro y hy
        obtain ⟨hm, hxy⟩ := h_l1 hy
        have b0 := mul_le_59_100 (y := y 0) (abs_le.mp hx_cube.1).1 hx0_le
        have b1 := mul_le_max_of_le_zero (y := y 1) (abs_le.mp hx_cube.2.1).1 hx1
        have b2 := mul_le_max_of_le_zero (y := y 2) (abs_le.mp hx_cube.2.2).1 hx2
        have d0 := pos_neg_decomp (y 0); have d1 := pos_neg_decomp (y 1); have d2 := pos_neg_decomp (y 2)
        have hlt := step1_alg_diag d0.2.2.1 d0.2.2.2 d1.2.2.1 d1.2.2.2 d2.2.2.1 d2.2.2.2 (by linarith) (by linarith)
        rw [inner_eq_sum3]; simp only [D6_z, Matrix.cons_val_zero, mk3_0, mk3_1, mk3_2, mul_one]; linarith
      · apply hx.2 1
        rw [illuminates_iff_activeFace hK h0 hx.1 (D6_z_ne_zero (Or.inl rfl) (Or.inl rfl) 1)]
        intro y hy
        obtain ⟨hm, hxy⟩ := h_l1 hy
        have b0 := mul_le_59_100 (y := y 0) (abs_le.mp hx_cube.1).1 hx0_le
        have b1 := mul_le_max_of_le_zero (y := y 1) (abs_le.mp hx_cube.2.1).1 hx1
        have b2 := mul_le_max_of_ge_zero (y := y 2) hx2 (abs_le.mp hx_cube.2.2).2
        have d0 := pos_neg_decomp (y 0); have d1 := pos_neg_decomp (y 1); have d2 := pos_neg_decomp (y 2)
        have hlt := step1_alg_diag d0.2.2.1 d0.2.2.2 d1.2.2.1 d1.2.2.2 d2.2.2.2 d2.2.2.1 (by linarith) (by linarith)
        rw [inner_eq_sum3]; simp only [D6_z, Matrix.cons_val_one, Matrix.cons_val_zero, mk3_0, mk3_1, mk3_2, mul_one, mul_neg_one]; linarith
    · rcases le_total (x 2) 0 with hx2 | hx2
      · apply hx.2 2
        rw [illuminates_iff_activeFace hK h0 hx.1 (D6_z_ne_zero (Or.inl rfl) (Or.inl rfl) 2)]
        intro y hy
        obtain ⟨hm, hxy⟩ := h_l1 hy
        have b0 := mul_le_59_100 (y := y 0) (abs_le.mp hx_cube.1).1 hx0_le
        have b1 := mul_le_max_of_ge_zero (y := y 1) hx1 (abs_le.mp hx_cube.2.1).2
        have b2 := mul_le_max_of_le_zero (y := y 2) (abs_le.mp hx_cube.2.2).1 hx2
        have d0 := pos_neg_decomp (y 0); have d1 := pos_neg_decomp (y 1); have d2 := pos_neg_decomp (y 2)
        have hlt := step1_alg_eta d0.2.2.1 d0.2.2.2 d1.2.2.2 d1.2.2.1 d2.2.2.1 d2.2.2.2 (by linarith) (by linarith)
        rw [inner_eq_sum3]; change y 0 * ((13 / 50 : ℝ) * 1) + y 1 * (-1) + y 2 * 1 < 0; linarith
      · apply hx.2 3
        rw [illuminates_iff_activeFace hK h0 hx.1 (D6_z_ne_zero (Or.inl rfl) (Or.inl rfl) 3)]
        intro y hy
        obtain ⟨hm, hxy⟩ := h_l1 hy
        have b0 := mul_le_59_100 (y := y 0) (abs_le.mp hx_cube.1).1 hx0_le
        have b1 := mul_le_max_of_ge_zero (y := y 1) hx1 (abs_le.mp hx_cube.2.1).2
        have b2 := mul_le_max_of_ge_zero (y := y 2) hx2 (abs_le.mp hx_cube.2.2).2
        have d0 := pos_neg_decomp (y 0); have d1 := pos_neg_decomp (y 1); have d2 := pos_neg_decomp (y 2)
        have hlt := step1_alg_eta d0.2.2.1 d0.2.2.2 d1.2.2.2 d1.2.2.1 d2.2.2.2 d2.2.2.1 (by linarith) (by linarith)
        rw [inner_eq_sum3]; change y 0 * ((13 / 50 : ℝ) * 1) + y 1 * (-1) + y 2 * (-1) < 0; linarith
  have hnot_x1 : ¬ (x 1 ≤ (59 : ℝ) / 100) := by
    intro hx1_le
    rcases le_total (x 0) 0 with hx0 | hx0
    · rcases le_total (x 2) 0 with hx2 | hx2
      · apply hx.2 0
        rw [illuminates_iff_activeFace hK h0 hx.1 (D6_z_ne_zero (Or.inl rfl) (Or.inl rfl) 0)]
        intro y hy
        obtain ⟨hm, hxy⟩ := h_l1 hy
        have b1 := mul_le_59_100 (y := y 1) (abs_le.mp hx_cube.2.1).1 hx1_le
        have b0 := mul_le_max_of_le_zero (y := y 0) (abs_le.mp hx_cube.1).1 hx0
        have b2 := mul_le_max_of_le_zero (y := y 2) (abs_le.mp hx_cube.2.2).1 hx2
        have d0 := pos_neg_decomp (y 0); have d1 := pos_neg_decomp (y 1); have d2 := pos_neg_decomp (y 2)
        have hlt := step1_alg_diag d1.2.2.1 d1.2.2.2 d0.2.2.1 d0.2.2.2 d2.2.2.1 d2.2.2.2 (by linarith) (by linarith)
        rw [inner_eq_sum3]; simp only [D6_z, Matrix.cons_val_zero, mk3_0, mk3_1, mk3_2, mul_one]; linarith
      · apply hx.2 1
        rw [illuminates_iff_activeFace hK h0 hx.1 (D6_z_ne_zero (Or.inl rfl) (Or.inl rfl) 1)]
        intro y hy
        obtain ⟨hm, hxy⟩ := h_l1 hy
        have b1 := mul_le_59_100 (y := y 1) (abs_le.mp hx_cube.2.1).1 hx1_le
        have b0 := mul_le_max_of_le_zero (y := y 0) (abs_le.mp hx_cube.1).1 hx0
        have b2 := mul_le_max_of_ge_zero (y := y 2) hx2 (abs_le.mp hx_cube.2.2).2
        have d0 := pos_neg_decomp (y 0); have d1 := pos_neg_decomp (y 1); have d2 := pos_neg_decomp (y 2)
        have hlt := step1_alg_diag d1.2.2.1 d1.2.2.2 d0.2.2.1 d0.2.2.2 d2.2.2.2 d2.2.2.1 (by linarith) (by linarith)
        rw [inner_eq_sum3]; simp only [D6_z, Matrix.cons_val_one, Matrix.cons_val_zero, mk3_0, mk3_1, mk3_2, mul_one, mul_neg_one]; linarith
    · rcases le_total (x 2) 0 with hx2 | hx2
      · apply hx.2 4
        rw [illuminates_iff_activeFace hK h0 hx.1 (D6_z_ne_zero (Or.inl rfl) (Or.inl rfl) 4)]
        intro y hy
        obtain ⟨hm, hxy⟩ := h_l1 hy
        have b1 := mul_le_59_100 (y := y 1) (abs_le.mp hx_cube.2.1).1 hx1_le
        have b0 := mul_le_max_of_ge_zero (y := y 0) hx0 (abs_le.mp hx_cube.1).2
        have b2 := mul_le_max_of_le_zero (y := y 2) (abs_le.mp hx_cube.2.2).1 hx2
        have d0 := pos_neg_decomp (y 0); have d1 := pos_neg_decomp (y 1); have d2 := pos_neg_decomp (y 2)
        have hlt := step1_alg_eta d1.2.2.1 d1.2.2.2 d0.2.2.2 d0.2.2.1 d2.2.2.1 d2.2.2.2 (by linarith) (by linarith)
        rw [inner_eq_sum3]; change y 0 * (-1) + y 1 * ((13 / 50 : ℝ) * 1) + y 2 * 1 < 0; linarith
      · apply hx.2 5
        rw [illuminates_iff_activeFace hK h0 hx.1 (D6_z_ne_zero (Or.inl rfl) (Or.inl rfl) 5)]
        intro y hy
        obtain ⟨hm, hxy⟩ := h_l1 hy
        have b1 := mul_le_59_100 (y := y 1) (abs_le.mp hx_cube.2.1).1 hx1_le
        have b0 := mul_le_max_of_ge_zero (y := y 0) hx0 (abs_le.mp hx_cube.1).2
        have b2 := mul_le_max_of_ge_zero (y := y 2) hx2 (abs_le.mp hx_cube.2.2).2
        have d0 := pos_neg_decomp (y 0); have d1 := pos_neg_decomp (y 1); have d2 := pos_neg_decomp (y 2)
        have hlt := step1_alg_eta d1.2.2.1 d1.2.2.2 d0.2.2.2 d0.2.2.1 d2.2.2.2 d2.2.2.1 (by linarith) (by linarith)
        rw [inner_eq_sum3]; change y 0 * (-1) + y 1 * ((13 / 50 : ℝ) * 1) + y 2 * (-1) < 0; linarith
  exact ⟨lt_of_not_ge hnot_x0, lt_of_not_ge hnot_x1⟩

lemma residual_z_loc {K : Set R3} (hK : IsConvexBody K)
    (h_inner : (fun z : R3 => ((4 : ℝ) / 5) • z) '' unitCube ⊆ K)
    (h_outer : K ⊆ unitCube)
    {s1 s2 : ℝ} (hs1 : s1 = 1 ∨ s1 = -1) (hs2 : s2 = 1 ∨ s2 = -1)
    {x : R3} (hx : x ∈ residual_z K s1 s2) :
    (59 : ℝ) / 100 < s1 * x 0 ∧ (59 : ℝ) / 100 < s2 * x 1 := by
  have hs1sq : s1 * s1 = 1 := by rcases hs1 with rfl | rfl <;> norm_num
  have hs2sq : s2 * s2 = 1 := by rcases hs2 with rfl | rfl <;> norm_num
  let F := signFlipEquiv s1 s2 1 hs1sq hs2sq (by norm_num)
  have hF_cube : F '' unitCube = unitCube := signFlip_image_unitCube hs1sq hs2sq (by norm_num)
  have hFK : IsConvexBody (F '' K) := John.isConvexBody_image_linearEquiv hK F
  have hF_in : (fun z : R3 => ((4 : ℝ) / 5) • z) '' unitCube ⊆ F '' K := by
    rw [← linearEquiv_image_smul_unitCube hF_cube]; exact image_mono h_inner
  have hF_out : F '' K ⊆ unitCube := by rw [← hF_cube]; exact image_mono h_outer
  have hFx_res : F x ∈ residual_z (F '' K) 1 1 := by
    refine ⟨?_, fun i hi => hx.2 i ?_⟩
    · have := frontier_image_affine (K := K) F 0; simp only [add_zero] at this
      rw [this]; exact mem_image_of_mem F hx.1
    · have hF_dir : F (D6_z s1 s2 i) = D6_z 1 1 i := by
        fin_cases i <;> ext j <;> fin_cases j <;>
          simp [F, signFlipEquiv, D6_z, mk3] <;> nlinarith [hs1sq, hs2sq]
      rw [← hF_dir] at hi
      have hiff := illuminates_image_affine_iff (K := K) F 0 (D6_z s1 s2 i) x
      simp only [add_zero] at hiff; exact hiff.mp hi
  have hloc := residual_z_loc_pos hFK hF_in hF_out hFx_res
  simpa [F, signFlipEquiv, mk3] using hloc

lemma horizontal_active_pos {K : Set R3}
    (h_inner : (fun z : R3 => ((4 : ℝ) / 5) • z) '' unitCube ⊆ K)
    (h_outer : K ⊆ unitCube)
    {s1 s2 : ℝ} (hs1 : s1 = 1 ∨ s1 = -1) (hs2 : s2 = 1 ∨ s2 = -1)
    {x y : R3} (hxK : x ∈ K) (hy : y ∈ activeFace K x)
    (hx0 : (59 : ℝ) / 100 < s1 * x 0) (hx1 : (59 : ℝ) / 100 < s2 * x 1) (hy2 : y 2 = 0) :
    0 < s1 * y 0 + s2 * y 1 := by
  have hl1 := polar_l1_bound h_inner hy.1
  have hxy : y 0 * x 0 + y 1 * x 1 = 1 := by
    have := hy.2; rw [inner_eq_sum3, hy2, zero_mul, add_zero] at this; exact this
  have hx_cube := (mem_unitCube_iff x).mp (h_outer hxK)
  have hs1sq : s1 * s1 = 1 := by rcases hs1 with rfl | rfl <;> norm_num
  have hs2sq : s2 * s2 = 1 := by rcases hs2 with rfl | rfl <;> norm_num
  have h0_le : s1 * x 0 ≤ 1 := by rcases hs1 with rfl | rfl <;> linarith [abs_le.mp hx_cube.1]
  have h1_le : s2 * x 1 ≤ 1 := by rcases hs2 with rfl | rfl <;> linarith [abs_le.mp hx_cube.2.1]
  have hy0_eq : y 0 * x 0 = (s1 * y 0) * (s1 * x 0) := by
    calc y 0 * x 0 = (s1 * s1) * (y 0 * x 0) := by rw [hs1sq, one_mul]
      _ = (s1 * y 0) * (s1 * x 0) := by ring
  have hy1_eq : y 1 * x 1 = (s2 * y 1) * (s2 * x 1) := by
    calc y 1 * x 1 = (s2 * s2) * (y 1 * x 1) := by rw [hs2sq, one_mul]
      _ = (s2 * y 1) * (s2 * x 1) := by ring
  have habs0 : |y 0| = |s1 * y 0| := by rw [abs_mul]; rcases hs1 with rfl | rfl <;> simp
  have habs1 : |y 1| = |s2 * y 1| := by rw [abs_mul]; rcases hs2 with rfl | rfl <;> simp
  rw [hy2, abs_zero, add_zero, habs0, habs1] at hl1
  rw [hy0_eq, hy1_eq] at hxy
  have ha0 := mul_le_max_of_ge_zero (y := s1 * y 0) (by linarith) h0_le
  have ha1 := mul_le_max_of_ge_zero (y := s2 * y 1) (by linarith) h1_le
  have d0 := pos_neg_decomp (s1 * y 0); have d1 := pos_neg_decomp (s2 * y 1)
  linarith

/-! ### Part 2: 6-Step Lower-Hull Affine-Shift 4-Corner Coercivity (`r = 41/100`) -/

private def signCornerIdx (u v : ℝ) : Fin 4 :=
  if 0 ≤ u then (if 0 ≤ v then 0 else 3) else (if 0 ≤ v then 1 else 2)

private lemma four_corner_diag_intersection (q : Fin 4 → ℝ × ℝ)
    (hq0 : (59 : ℝ) / 100 ≤ (q 0).1 ∧ (q 0).1 ≤ 1 ∧ (59 : ℝ) / 100 ≤ (q 0).2 ∧ (q 0).2 ≤ 1)
    (hq1 : -1 ≤ (q 1).1 ∧ (q 1).1 ≤ -(59 : ℝ) / 100 ∧ (59 : ℝ) / 100 ≤ (q 1).2 ∧ (q 1).2 ≤ 1)
    (hq2 : -1 ≤ (q 2).1 ∧ (q 2).1 ≤ -(59 : ℝ) / 100 ∧ -1 ≤ (q 2).2 ∧ (q 2).2 ≤ -(59 : ℝ) / 100)
    (hq3 : (59 : ℝ) / 100 ≤ (q 3).1 ∧ (q 3).1 ≤ 1 ∧ -1 ≤ (q 3).2 ∧ (q 3).2 ≤ -(59 : ℝ) / 100) :
    ∃ t0 t2 t1 t3 : ℝ, 0 < t0 ∧ 0 < t2 ∧ 0 < t1 ∧ 0 < t3 ∧
      t0 + t2 = 1 ∧ t1 + t3 = 1 ∧
      t0 * (q 0).1 + t2 * (q 2).1 = t1 * (q 1).1 + t3 * (q 3).1 ∧
      t0 * (q 0).2 + t2 * (q 2).2 = t1 * (q 1).2 + t3 * (q 3).2 := by
  let x0 := (q 0).1; let y0 := (q 0).2
  let x1 := (q 1).1; let y1 := (q 1).2
  let x2 := (q 2).1; let y2 := (q 2).2
  let x3 := (q 3).1; let y3 := (q 3).2
  let det : ℝ := (x0 - x2) * (y1 - y3) - (y0 - y2) * (x1 - x3)
  let n0 : ℝ := (x3 - x2) * (y1 - y3) - (y3 - y2) * (x1 - x3)
  let n2 : ℝ := (x0 - x3) * (y1 - y3) - (y0 - y3) * (x1 - x3)
  let n1 : ℝ := (y0 - y2) * (x3 - x2) - (x0 - x2) * (y3 - y2)
  let n3 : ℝ := (x0 - x2) * (y1 - y2) - (y0 - y2) * (x1 - x2)
  have hdet : 0 < det := by dsimp only [det, x0, y0, x1, y1, x2, y2, x3, y3]; nlinarith
  have hn0 : 0 < n0 := by dsimp only [n0, x1, y1, x2, y2, x3, y3]; nlinarith
  have hn2 : 0 < n2 := by dsimp only [n2, x0, y0, x1, y1, x3, y3]; nlinarith
  have hn1 : 0 < n1 := by dsimp only [n1, x0, y0, x2, y2, x3, y3]; nlinarith
  have hn3 : 0 < n3 := by dsimp only [n3, x0, y0, x1, y1, x2, y2]; nlinarith
  refine ⟨n0 / det, n2 / det, n1 / det, n3 / det,
    div_pos hn0 hdet, div_pos hn2 hdet, div_pos hn1 hdet, div_pos hn3 hdet, ?_, ?_, ?_, ?_⟩
  · field_simp [hdet.ne']; dsimp only [det, n0, n2]; ring
  · field_simp [hdet.ne']; dsimp only [det, n1, n3]; ring
  · field_simp [hdet.ne']; dsimp only [det, n0, n2, n1, n3]; ring
  · field_simp [hdet.ne']; dsimp only [det, n0, n2, n1, n3]; ring

/-- Shifted core of the 6-Step Lower-Hull Affine-Shift 4-Corner Coercivity Lemma (`r = 41/100`):
takes `atil, ztil` as opaque parameters with `ztil 0 = ztil 1 = ztil 2 = 0` and `0 ≤ ztil 3`. -/
private lemma four_corner_coercive_shifted (atil q : Fin 4 → ℝ × ℝ) (ztil : Fin 4 → ℝ)
    (hq0 : (59 : ℝ) / 100 ≤ (q 0).1 ∧ (q 0).1 ≤ 1 ∧ (59 : ℝ) / 100 ≤ (q 0).2 ∧ (q 0).2 ≤ 1)
    (hq1 : -1 ≤ (q 1).1 ∧ (q 1).1 ≤ -(59 : ℝ) / 100 ∧ (59 : ℝ) / 100 ≤ (q 1).2 ∧ (q 1).2 ≤ 1)
    (hq2 : -1 ≤ (q 2).1 ∧ (q 2).1 ≤ -(59 : ℝ) / 100 ∧ -1 ≤ (q 2).2 ∧ (q 2).2 ≤ -(59 : ℝ) / 100)
    (hq3 : (59 : ℝ) / 100 ≤ (q 3).1 ∧ (q 3).1 ≤ 1 ∧ -1 ≤ (q 3).2 ∧ (q 3).2 ≤ -(59 : ℝ) / 100)
    (hz0 : ztil 0 = 0) (hz1 : ztil 1 = 0) (hz2 : ztil 2 = 0) (hz3_nn : 0 ≤ ztil 3)
    (hstep' : ∀ i j : Fin 4, ztil j - ztil i ≤ (atil i).1 * ((q i).1 - (q j).1) + (atil i).2 * ((q i).2 - (q j).2)) :
    let S := ∑ i : Fin 4, ((cornerSign i).1 * (atil i).1 + (cornerSign i).2 * (atil i).2)
    0 ≤ S ∧ (S = 0 → ∀ i : Fin 4, atil i = (0, 0)) := by
  -- Step 2: Decompose each `atil i` into matching `P i ≥ 0` and mismatching `N i ≥ 0`.
  let px : Fin 4 → ℝ := fun i => max ((cornerSign i).1 * (atil i).1) 0
  let nx : Fin 4 → ℝ := fun i => max (-((cornerSign i).1 * (atil i).1)) 0
  let py : Fin 4 → ℝ := fun i => max ((cornerSign i).2 * (atil i).2) 0
  let ny : Fin 4 → ℝ := fun i => max (-((cornerSign i).2 * (atil i).2)) 0
  let P : Fin 4 → ℝ := fun i => px i + py i
  let N : Fin 4 → ℝ := fun i => nx i + ny i
  have hPN_nn : ∀ i : Fin 4, 0 ≤ px i ∧ 0 ≤ nx i ∧ 0 ≤ py i ∧ 0 ≤ ny i ∧ 0 ≤ P i ∧ 0 ≤ N i := fun i => by
    have h1 := (pos_neg_decomp ((cornerSign i).1 * (atil i).1)).2.2
    have h2 := (pos_neg_decomp ((cornerSign i).2 * (atil i).2)).2.2
    exact ⟨h1.1, h1.2, h2.1, h2.2, by dsimp only [P]; linarith, by dsimp only [N]; linarith⟩
  have hS_PN : (∑ i : Fin 4, ((cornerSign i).1 * (atil i).1 + (cornerSign i).2 * (atil i).2)) =
      (P 0 - N 0) + (P 1 - N 1) + (P 2 - N 2) + (P 3 - N 3) := by
    rw [Fin.sum_univ_four]
    have hterm : ∀ i : Fin 4, (cornerSign i).1 * (atil i).1 + (cornerSign i).2 * (atil i).2 = P i - N i := fun i => by
      have dx := (pos_neg_decomp ((cornerSign i).1 * (atil i).1)).2.1
      have dy := (pos_neg_decomp ((cornerSign i).2 * (atil i).2)).2.1
      dsimp only [P, N, px, nx, py, ny]; linarith
    rw [hterm 0, hterm 1, hterm 2, hterm 3]
  -- Helper: box coordinate bounds for every `i : Fin 4`.
  have hq_box : ∀ i : Fin 4,
      (59 : ℝ) / 100 ≤ (cornerSign i).1 * (q i).1 ∧ (cornerSign i).1 * (q i).1 ≤ 1 ∧
      (59 : ℝ) / 100 ≤ (cornerSign i).2 * (q i).2 ∧ (cornerSign i).2 * (q i).2 ≤ 1 := fun i => by
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, cornerSign, one_mul]
      exact ⟨hq0.1, hq0.2.1, hq0.2.2.1, hq0.2.2.2⟩
    · simp only [Fin.mk_one, Fin.isValue, cornerSign, one_mul, neg_mul]
      exact ⟨by linarith [hq1.2.1], by linarith [hq1.1], hq1.2.2.1, hq1.2.2.2⟩
    · simp only [Fin.reduceFinMk, Fin.isValue, cornerSign, neg_mul, one_mul]
      exact ⟨by linarith [hq2.2.1], by linarith [hq2.1], by linarith [hq2.2.2.2], by linarith [hq2.2.2.1]⟩
    · simp only [Fin.reduceFinMk, Fin.isValue, cornerSign, one_mul, neg_mul]
      exact ⟨hq3.1, hq3.2.1, by linarith [hq3.2.2.2], by linarith [hq3.2.2.1]⟩
  -- Step 3: Self-alignment inequality `(118/100) * N i - (41/100) * P i ≤ ztil i - ztil τ`.
  have halign : ∀ i : Fin 4,
      ∃ τ : Fin 4, (118 : ℝ) / 100 * N i - (41 : ℝ) / 100 * P i ≤ ztil i - ztil τ := by
    intro i
    let τ := signCornerIdx (atil i).1 (atil i).2
    refine ⟨τ, ?_⟩
    have hτ_s1 : (cornerSign τ).1 = if 0 ≤ (atil i).1 then 1 else -1 := by
      dsimp only [τ, signCornerIdx]; split_ifs <;> simp [cornerSign]
    have hτ_s2 : (cornerSign τ).2 = if 0 ≤ (atil i).2 then 1 else -1 := by
      dsimp only [τ, signCornerIdx]; split_ifs <;> simp [cornerSign]
    have hqi := hq_box i; have hqτ := hq_box τ
    have hx_bd : (atil i).1 * ((q i).1 - (q τ).1) ≤ (41 : ℝ) / 100 * px i - (118 : ℝ) / 100 * nx i := by
      have hsi := (cornerSign_pm i).1
      dsimp only [px, nx]
      rcases hsi with hsi | hsi <;> rw [hsi] at hqi ⊢ <;>
      · rcases lt_or_ge (atil i).1 0 with ha | ha
        · have hτ1 : (cornerSign τ).1 = -1 := by rw [hτ_s1, if_neg (not_le.mpr ha)]
          rw [hτ1] at hqτ
          simp only [one_mul, neg_mul, neg_neg, max_eq_right (by linarith only [ha] : (atil i).1 ≤ 0),
            max_eq_left (by linarith only [ha] : (0 : ℝ) ≤ -(atil i).1)]
          nlinarith only [ha, hqi.1, hqi.2.1, hqτ.1, hqτ.2.1]
        · have hτ1 : (cornerSign τ).1 = 1 := by rw [hτ_s1, if_pos ha]
          rw [hτ1] at hqτ
          simp only [one_mul, neg_mul, neg_neg, max_eq_left ha,
            max_eq_right (by linarith only [ha] : -(atil i).1 ≤ 0)]
          nlinarith only [ha, hqi.1, hqi.2.1, hqτ.1, hqτ.2.1]
    have hy_bd : (atil i).2 * ((q i).2 - (q τ).2) ≤ (41 : ℝ) / 100 * py i - (118 : ℝ) / 100 * ny i := by
      have hsi := (cornerSign_pm i).2
      dsimp only [py, ny]
      rcases hsi with hsi | hsi <;> rw [hsi] at hqi ⊢ <;>
      · rcases lt_or_ge (atil i).2 0 with ha | ha
        · have hτ2 : (cornerSign τ).2 = -1 := by rw [hτ_s2, if_neg (not_le.mpr ha)]
          rw [hτ2] at hqτ
          simp only [one_mul, neg_mul, neg_neg, max_eq_right (by linarith only [ha] : (atil i).2 ≤ 0),
            max_eq_left (by linarith only [ha] : (0 : ℝ) ≤ -(atil i).2)]
          nlinarith only [ha, hqi.2.2.1, hqi.2.2.2, hqτ.2.2.1, hqτ.2.2.2]
        · have hτ2 : (cornerSign τ).2 = 1 := by rw [hτ_s2, if_pos ha]
          rw [hτ2] at hqτ
          simp only [one_mul, neg_mul, neg_neg, max_eq_left ha,
            max_eq_right (by linarith only [ha] : -(atil i).2 ≤ 0)]
          nlinarith only [ha, hqi.2.2.1, hqi.2.2.2, hqτ.2.2.1, hqτ.2.2.2]
    have hs := hstep' i τ
    dsimp only [P, N]; linarith only [hs, hx_bd, hy_bd]
  have hzt_nn : ∀ k : Fin 4, 0 ≤ ztil k := fun k => by
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;>
      linarith only [hz0, hz1, hz2, hz3_nn]
  have hN0 : (118 : ℝ) / 100 * N 0 ≤ (41 : ℝ) / 100 * P 0 := by
    obtain ⟨τ, hτ⟩ := halign 0; linarith only [hτ, hz0, hzt_nn τ]
  have hN1 : (118 : ℝ) / 100 * N 1 ≤ (41 : ℝ) / 100 * P 1 := by
    obtain ⟨τ, hτ⟩ := halign 1; linarith only [hτ, hz1, hzt_nn τ]
  have hN2 : (118 : ℝ) / 100 * N 2 ≤ (41 : ℝ) / 100 * P 2 := by
    obtain ⟨τ, hτ⟩ := halign 2; linarith only [hτ, hz2, hzt_nn τ]
  have hN3 : (118 : ℝ) / 100 * N 3 - (41 : ℝ) / 100 * P 3 ≤ ztil 3 := by
    obtain ⟨τ, hτ⟩ := halign 3; linarith only [hτ, hzt_nn τ]
  -- Step 4: Three upper bounds on `ztil 3` from `0 → 3`, `2 → 3`, and `1 → 3`.
  have hz3_0 : ztil 3 ≤ 2 * P 0 + (41 : ℝ) / 100 * N 0 := by
    have hs := hstep' 0 3; rw [hz0, sub_zero] at hs
    have d0x := pos_neg_decomp ((cornerSign 0).1 * (atil 0).1)
    have d0y := pos_neg_decomp ((cornerSign 0).2 * (atil 0).2)
    simp only [cornerSign, one_mul] at d0x d0y
    have bx : (atil 0).1 * ((q 0).1 - (q 3).1) ≤ (41 : ℝ) / 100 * (px 0 + nx 0) := by
      have hd : |(q 0).1 - (q 3).1| ≤ 41 / 100 := by rw [abs_le]; constructor <;> linarith [hq0.1, hq0.2.1, hq3.1, hq3.2.1]
      have ha : |(atil 0).1| = px 0 + nx 0 := by dsimp only [px, nx]; simp only [cornerSign, one_mul]; exact d0x.1
      calc (atil 0).1 * ((q 0).1 - (q 3).1) ≤ |(atil 0).1 * ((q 0).1 - (q 3).1)| := le_abs_self _
        _ = |(atil 0).1| * |(q 0).1 - (q 3).1| := abs_mul _ _
        _ ≤ (px 0 + nx 0) * (41 / 100) := by rw [ha]; exact mul_le_mul_of_nonneg_left hd (by linarith [(hPN_nn 0).1, (hPN_nn 0).2.1])
        _ = (41 / 100) * (px 0 + nx 0) := by ring
    have by' : (atil 0).2 * ((q 0).2 - (q 3).2) ≤ 2 * py 0 := by
      have hd_lo : (118 : ℝ) / 100 ≤ (q 0).2 - (q 3).2 := by linarith only [hq0.2.2.1, hq3.2.2.2]
      have hd_hi : (q 0).2 - (q 3).2 ≤ 2 := by linarith only [hq0.2.2.2, hq3.2.2.1]
      dsimp only [py]; simp only [cornerSign, one_mul]
      rcases le_total 0 (atil 0).2 with h | h
      · rw [max_eq_left h]; nlinarith only [h, hd_lo, hd_hi]
      · rw [max_eq_right h]; nlinarith only [h, hd_lo, hd_hi]
    have hnn := hPN_nn 0; dsimp only [P, N]; linarith only [hs, bx, by', hnn.1, hnn.2.1, hnn.2.2.1, hnn.2.2.2.1]
  have hz3_2 : ztil 3 ≤ 2 * P 2 + (41 : ℝ) / 100 * N 2 := by
    have hs := hstep' 2 3; rw [hz2, sub_zero] at hs
    have d2x := pos_neg_decomp ((cornerSign 2).1 * (atil 2).1)
    have d2y := pos_neg_decomp ((cornerSign 2).2 * (atil 2).2)
    simp only [cornerSign, neg_mul, one_mul] at d2x d2y
    have by' : (atil 2).2 * ((q 2).2 - (q 3).2) ≤ (41 : ℝ) / 100 * (py 2 + ny 2) := by
      have hd : |(q 2).2 - (q 3).2| ≤ 41 / 100 := by rw [abs_le]; constructor <;> linarith only [hq2.2.2.1, hq2.2.2.2, hq3.2.2.1, hq3.2.2.2]
      have ha : |(atil 2).2| = py 2 + ny 2 := by
        dsimp only [py, ny]; simp only [cornerSign, neg_mul, one_mul]; rw [← abs_neg]; exact d2y.1
      calc (atil 2).2 * ((q 2).2 - (q 3).2) ≤ |(atil 2).2 * ((q 2).2 - (q 3).2)| := le_abs_self _
        _ = |(atil 2).2| * |(q 2).2 - (q 3).2| := abs_mul _ _
        _ ≤ (py 2 + ny 2) * (41 / 100) := by rw [ha]; exact mul_le_mul_of_nonneg_left hd (by linarith only [(hPN_nn 2).2.2.1, (hPN_nn 2).2.2.2.1])
        _ = (41 / 100) * (py 2 + ny 2) := by ring
    have bx : (atil 2).1 * ((q 2).1 - (q 3).1) ≤ 2 * px 2 := by
      have hd_lo : (118 : ℝ) / 100 ≤ (q 3).1 - (q 2).1 := by linarith only [hq3.1, hq2.2.1]
      have hd_hi : (q 3).1 - (q 2).1 ≤ 2 := by linarith only [hq3.2.1, hq2.1]
      dsimp only [px]; simp only [cornerSign, neg_mul, one_mul]
      rcases le_total 0 (-(atil 2).1) with h | h
      · rw [max_eq_left h]; nlinarith only [h, hd_lo, hd_hi]
      · rw [max_eq_right h]; nlinarith only [h, hd_lo, hd_hi]
    have hnn := hPN_nn 2; dsimp only [P, N]; linarith only [hs, bx, by', hnn.1, hnn.2.1, hnn.2.2.1, hnn.2.2.2.1]
  have hz3_1 : ztil 3 ≤ 2 * P 1 - (118 : ℝ) / 100 * N 1 := by
    have hs := hstep' 1 3; rw [hz1, sub_zero] at hs
    have bx : (atil 1).1 * ((q 1).1 - (q 3).1) ≤ 2 * px 1 - (118 : ℝ) / 100 * nx 1 := by
      have hd_lo : (118 : ℝ) / 100 ≤ (q 3).1 - (q 1).1 := by linarith only [hq3.1, hq1.2.1]
      have hd_hi : (q 3).1 - (q 1).1 ≤ 2 := by linarith only [hq3.2.1, hq1.1]
      dsimp only [px, nx]; simp only [cornerSign, neg_mul, one_mul, neg_neg]
      rcases le_total 0 (-(atil 1).1) with h | h
      · rw [max_eq_left h, max_eq_right (by linarith only [h])]; nlinarith only [h, hd_lo, hd_hi]
      · rw [max_eq_right h, max_eq_left (by linarith only [h])]; nlinarith only [h, hd_lo, hd_hi]
    have by' : (atil 1).2 * ((q 1).2 - (q 3).2) ≤ 2 * py 1 - (118 : ℝ) / 100 * ny 1 := by
      have hd_lo : (118 : ℝ) / 100 ≤ (q 1).2 - (q 3).2 := by linarith only [hq1.2.2.1, hq3.2.2.2]
      have hd_hi : (q 1).2 - (q 3).2 ≤ 2 := by linarith only [hq1.2.2.2, hq3.2.2.1]
      dsimp only [py, ny]; simp only [cornerSign, one_mul]
      rcases le_total 0 (atil 1).2 with h | h
      · rw [max_eq_left h, max_eq_right (by linarith only [h])]; nlinarith only [h, hd_lo, hd_hi]
      · rw [max_eq_right h, max_eq_left (by linarith only [h])]; nlinarith only [h, hd_lo, hd_hi]
    dsimp only [P, N]; linarith only [hs, bx, by']
  -- Step 5: Average with `(1/3, 1/3, 1/3)`!
  have hS_lb : (77 : ℝ) / 118 * P 3 + (12 : ℝ) / 59 * P 1 + (659 : ℝ) / 13924 * (P 0 + P 2) ≤
      (P 0 - N 0) + (P 1 - N 1) + (P 2 - N 2) + (P 3 - N 3) := by
    linarith only [hN0, hN1, hN2, hN3, hz3_0, hz3_1, hz3_2]
  have hS_nonneg : 0 ≤ ∑ i : Fin 4, ((cornerSign i).1 * (atil i).1 + (cornerSign i).2 * (atil i).2) := by
    rw [hS_PN]
    have hP0_nn := (hPN_nn 0).2.2.2.2.1; have hP1_nn := (hPN_nn 1).2.2.2.2.1
    have hP2_nn := (hPN_nn 2).2.2.2.2.1; have hP3_nn := (hPN_nn 3).2.2.2.2.1
    linarith only [hS_lb, hP0_nn, hP1_nn, hP2_nn, hP3_nn]
  refine ⟨hS_nonneg, fun hS0 => ?_⟩
  rw [hS_PN] at hS0
  have hP0_nn := (hPN_nn 0).2.2.2.2.1; have hP1_nn := (hPN_nn 1).2.2.2.2.1
  have hP2_nn := (hPN_nn 2).2.2.2.2.1; have hP3_nn := (hPN_nn 3).2.2.2.2.1
  have hN0_nn := (hPN_nn 0).2.2.2.2.2; have hN1_nn := (hPN_nn 1).2.2.2.2.2
  have hN2_nn := (hPN_nn 2).2.2.2.2.2; have hN3_nn := (hPN_nn 3).2.2.2.2.2
  have hP0 : P 0 = 0 := by linarith only [hS_lb, hS0, hP0_nn, hP1_nn, hP2_nn, hP3_nn]
  have hP1 : P 1 = 0 := by linarith only [hS_lb, hS0, hP0_nn, hP1_nn, hP2_nn, hP3_nn]
  have hP2 : P 2 = 0 := by linarith only [hS_lb, hS0, hP0_nn, hP1_nn, hP2_nn, hP3_nn]
  have hP3 : P 3 = 0 := by linarith only [hS_lb, hS0, hP0_nn, hP1_nn, hP2_nn, hP3_nn]
  have hN0_0 : N 0 = 0 := by linarith only [hN0, hP0, hN0_nn]
  have hN1_0 : N 1 = 0 := by linarith only [hN1, hP1, hN1_nn]
  have hN2_0 : N 2 = 0 := by linarith only [hN2, hP2, hN2_nn]
  have hz3_0' : ztil 3 = 0 := by linarith only [hz3_0, hP0, hN0_0, hz3_nn]
  have hN3_0 : N 3 = 0 := by linarith only [hN3, hP3, hz3_0', hN3_nn]
  intro i
  have hPi : P i = 0 := by fin_cases i <;> assumption
  have hNi : N i = 0 := by fin_cases i <;> assumption
  have hnni := hPN_nn i
  have hx_eq : (cornerSign i).1 * (atil i).1 = 0 := by
    have dx := (pos_neg_decomp ((cornerSign i).1 * (atil i).1)).2.1
    dsimp only [P, N, px, nx] at hPi hNi; linarith only [dx, hPi, hNi, hnni.1, hnni.2.1, hnni.2.2.1, hnni.2.2.2.1]
  have hy_eq : (cornerSign i).2 * (atil i).2 = 0 := by
    have dy := (pos_neg_decomp ((cornerSign i).2 * (atil i).2)).2.1
    dsimp only [P, N, py, ny] at hPi hNi; linarith only [dy, hPi, hNi, hnni.1, hnni.2.1, hnni.2.2.1, hnni.2.2.2.1]
  ext
  · rcases (cornerSign_pm i).1 with h | h <;> rw [h] at hx_eq <;> linarith only [hx_eq]
  · rcases (cornerSign_pm i).2 with h | h <;> rw [h] at hy_eq <;> linarith only [hy_eq]

/-- Canonical case of the 6-Step Lower-Hull Affine-Shift 4-Corner Coercivity Lemma (`r = 41/100`):
assumes diagonal `0-2` lies on or below diagonal `1-3` at their intersection. -/
private lemma four_corner_coercive_canon (a q : Fin 4 → ℝ × ℝ) (z : Fin 4 → ℝ)
    (hq0 : (59 : ℝ) / 100 ≤ (q 0).1 ∧ (q 0).1 ≤ 1 ∧ (59 : ℝ) / 100 ≤ (q 0).2 ∧ (q 0).2 ≤ 1)
    (hq1 : -1 ≤ (q 1).1 ∧ (q 1).1 ≤ -(59 : ℝ) / 100 ∧ (59 : ℝ) / 100 ≤ (q 1).2 ∧ (q 1).2 ≤ 1)
    (hq2 : -1 ≤ (q 2).1 ∧ (q 2).1 ≤ -(59 : ℝ) / 100 ∧ -1 ≤ (q 2).2 ∧ (q 2).2 ≤ -(59 : ℝ) / 100)
    (hq3 : (59 : ℝ) / 100 ≤ (q 3).1 ∧ (q 3).1 ≤ 1 ∧ -1 ≤ (q 3).2 ∧ (q 3).2 ≤ -(59 : ℝ) / 100)
    (hstep : ∀ i j : Fin 4, z j - z i ≤ (a i).1 * ((q i).1 - (q j).1) + (a i).2 * ((q i).2 - (q j).2))
    {t0 t2 t1 t3 : ℝ} (_ht0 : 0 < t0) (_ht2 : 0 < t2) (_ht1 : 0 < t1) (ht3 : 0 < t3)
    (ht02 : t0 + t2 = 1) (ht13 : t1 + t3 = 1)
    (hOx : t0 * (q 0).1 + t2 * (q 2).1 = t1 * (q 1).1 + t3 * (q 3).1)
    (hOy : t0 * (q 0).2 + t2 * (q 2).2 = t1 * (q 1).2 + t3 * (q 3).2)
    (hOz : t0 * z 0 + t2 * z 2 ≤ t1 * z 1 + t3 * z 3) :
    let S := ∑ i : Fin 4, ((cornerSign i).1 * (a i).1 + (cornerSign i).2 * (a i).2)
    0 ≤ S ∧ (S = 0 → ∀ i j : Fin 4, a i = a j) := by
  let D : ℝ := ((q 1).1 - (q 0).1) * ((q 2).2 - (q 0).2) - ((q 1).2 - (q 0).2) * ((q 2).1 - (q 0).1)
  have hD : 0 < D := by dsimp only [D]; nlinarith [hq0.1, hq0.2.1, hq0.2.2.1, hq0.2.2.2, hq1.1, hq1.2.1, hq1.2.2.1, hq1.2.2.2, hq2.1, hq2.2.1, hq2.2.2.1, hq2.2.2.2]
  let cx : ℝ := ((z 1 - z 0) * ((q 2).2 - (q 0).2) - ((q 1).2 - (q 0).2) * (z 2 - z 0)) / D
  let cy : ℝ := (((q 1).1 - (q 0).1) * (z 2 - z 0) - (z 1 - z 0) * ((q 2).1 - (q 0).1)) / D
  let d : ℝ := z 0 - cx * (q 0).1 - cy * (q 0).2
  let atil : Fin 4 → ℝ × ℝ := fun i => ((a i).1 + cx, (a i).2 + cy)
  let ztil : Fin 4 → ℝ := fun i => z i - cx * (q i).1 - cy * (q i).2 - d
  have hz0 : ztil 0 = 0 := by dsimp only [ztil, d]; ring
  have hz1 : ztil 1 = 0 := by
    dsimp only [ztil, d, cx, cy]; field_simp [hD.ne']; dsimp only [D]; ring
  have hz2 : ztil 2 = 0 := by
    dsimp only [ztil, d, cx, cy]; field_simp [hD.ne']; dsimp only [D]; ring
  have hz3_nn : 0 ≤ ztil 3 := by
    have h1 : t0 * ztil 0 + t2 * ztil 2 ≤ t1 * ztil 1 + t3 * ztil 3 := by
      have hid : (t1 * ztil 1 + t3 * ztil 3) - (t0 * ztil 0 + t2 * ztil 2) =
          (t1 * z 1 + t3 * z 3) - (t0 * z 0 + t2 * z 2) -
          cx * ((t1 * (q 1).1 + t3 * (q 3).1) - (t0 * (q 0).1 + t2 * (q 2).1)) -
          cy * ((t1 * (q 1).2 + t3 * (q 3).2) - (t0 * (q 0).2 + t2 * (q 2).2)) -
          d * ((t1 + t3) - (t0 + t2)) := by dsimp only [ztil]; ring
      rw [hOx, hOy, ht02, ht13] at hid; linarith
    rw [hz0, hz1, hz2] at h1; nlinarith
  have hstep' : ∀ i j : Fin 4,
      ztil j - ztil i ≤ (atil i).1 * ((q i).1 - (q j).1) + (atil i).2 * ((q i).2 - (q j).2) := fun i j => by
    have h := hstep i j; dsimp only [ztil, atil]; linarith
  have hS_eq : (∑ i : Fin 4, ((cornerSign i).1 * (a i).1 + (cornerSign i).2 * (a i).2)) =
      ∑ i : Fin 4, ((cornerSign i).1 * (atil i).1 + (cornerSign i).2 * (atil i).2) := by
    rw [Fin.sum_univ_four, Fin.sum_univ_four]; simp only [cornerSign, atil]; ring
  have hres := four_corner_coercive_shifted atil q ztil hq0 hq1 hq2 hq3 hz0 hz1 hz2 hz3_nn hstep'
  refine ⟨hS_eq ▸ hres.1, fun hS0 i j => ?_⟩
  have hatil0 := hres.2 (hS_eq ▸ hS0)
  have hi := hatil0 i; have hj := hatil0 j
  have hi1 := congrArg Prod.fst hi; have hi2 := congrArg Prod.snd hi
  have hj1 := congrArg Prod.fst hj; have hj2 := congrArg Prod.snd hj
  dsimp only [atil] at hi1 hi2 hj1 hj2
  ext <;> linarith only [hi1, hi2, hj1, hj2]

/-- **Step 2 (6-Step Lower-Hull Affine-Shift 4-Corner Coercivity Lemma, `r = 41/100`)**:
For any 4 corner points `q_i` in the `[59/100, 1]` boxes of `[-1, 1]²`, slopes `a_i ∈ ℝ²`, and
heights `z_i ∈ ℝ` satisfying `z_j - z_i ≤ ⟨a_i, q_i - q_j⟩` for all `i, j ∈ Fin 4`, the quadrant
sum `S = ∑_i ⟨σ_i, a_i⟩` is nonnegative, and `S = 0` forces `a 0 = a 1 = a 2 = a 3`. -/
lemma four_corner_coercive_41_100 (a q : Fin 4 → ℝ × ℝ) (z : Fin 4 → ℝ)
    (hq0 : (59 : ℝ) / 100 ≤ (q 0).1 ∧ (q 0).1 ≤ 1 ∧ (59 : ℝ) / 100 ≤ (q 0).2 ∧ (q 0).2 ≤ 1)
    (hq1 : -1 ≤ (q 1).1 ∧ (q 1).1 ≤ -(59 : ℝ) / 100 ∧ (59 : ℝ) / 100 ≤ (q 1).2 ∧ (q 1).2 ≤ 1)
    (hq2 : -1 ≤ (q 2).1 ∧ (q 2).1 ≤ -(59 : ℝ) / 100 ∧ -1 ≤ (q 2).2 ∧ (q 2).2 ≤ -(59 : ℝ) / 100)
    (hq3 : (59 : ℝ) / 100 ≤ (q 3).1 ∧ (q 3).1 ≤ 1 ∧ -1 ≤ (q 3).2 ∧ (q 3).2 ≤ -(59 : ℝ) / 100)
    (hstep : ∀ i j : Fin 4, z j - z i ≤ (a i).1 * ((q i).1 - (q j).1) + (a i).2 * ((q i).2 - (q j).2)) :
    let S := ∑ i : Fin 4, ((cornerSign i).1 * (a i).1 + (cornerSign i).2 * (a i).2)
    0 ≤ S ∧ (S = 0 → ∀ i j : Fin 4, a i = a j) := by
  obtain ⟨t0, t2, t1, t3, ht0, ht2, ht1, ht3, ht02, ht13, hOx, hOy⟩ :=
    four_corner_diag_intersection q hq0 hq1 hq2 hq3
  rcases le_total (t0 * z 0 + t2 * z 2) (t1 * z 1 + t3 * z 3) with hle | hle
  · exact four_corner_coercive_canon a q z hq0 hq1 hq2 hq3 hstep ht0 ht2 ht1 ht3 ht02 ht13 hOx hOy hle
  · -- Rotate by 90° clockwise: `(x, y) ↦ (y, -x)` maps corner `1 ↦ 0, 2 ↦ 1, 3 ↦ 2, 0 ↦ 3`!
    let perm : Fin 4 → Fin 4 := fun i => match i with | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 0
    let rot : ℝ × ℝ → ℝ × ℝ := fun p => (p.2, -p.1)
    let a' : Fin 4 → ℝ × ℝ := fun i => rot (a (perm i))
    let q' : Fin 4 → ℝ × ℝ := fun i => rot (q (perm i))
    let z' : Fin 4 → ℝ := fun i => z (perm i)
    have hq0' : (59 : ℝ) / 100 ≤ (q' 0).1 ∧ (q' 0).1 ≤ 1 ∧ (59 : ℝ) / 100 ≤ (q' 0).2 ∧ (q' 0).2 ≤ 1 := by
      change (59 : ℝ) / 100 ≤ (q 1).2 ∧ (q 1).2 ≤ 1 ∧ (59 : ℝ) / 100 ≤ -(q 1).1 ∧ -(q 1).1 ≤ 1
      exact ⟨hq1.2.2.1, hq1.2.2.2, by linarith [hq1.2.1], by linarith [hq1.1]⟩
    have hq1' : -1 ≤ (q' 1).1 ∧ (q' 1).1 ≤ -(59 : ℝ) / 100 ∧ (59 : ℝ) / 100 ≤ (q' 1).2 ∧ (q' 1).2 ≤ 1 := by
      change -1 ≤ (q 2).2 ∧ (q 2).2 ≤ -(59 : ℝ) / 100 ∧ (59 : ℝ) / 100 ≤ -(q 2).1 ∧ -(q 2).1 ≤ 1
      exact ⟨hq2.2.2.1, hq2.2.2.2, by linarith [hq2.2.1], by linarith [hq2.1]⟩
    have hq2' : -1 ≤ (q' 2).1 ∧ (q' 2).1 ≤ -(59 : ℝ) / 100 ∧ -1 ≤ (q' 2).2 ∧ (q' 2).2 ≤ -(59 : ℝ) / 100 := by
      change -1 ≤ (q 3).2 ∧ (q 3).2 ≤ -(59 : ℝ) / 100 ∧ -1 ≤ -(q 3).1 ∧ -(q 3).1 ≤ -(59 : ℝ) / 100
      exact ⟨hq3.2.2.1, hq3.2.2.2, by linarith [hq3.2.1], by linarith [hq3.1]⟩
    have hq3' : (59 : ℝ) / 100 ≤ (q' 3).1 ∧ (q' 3).1 ≤ 1 ∧ -1 ≤ (q' 3).2 ∧ (q' 3).2 ≤ -(59 : ℝ) / 100 := by
      change (59 : ℝ) / 100 ≤ (q 0).2 ∧ (q 0).2 ≤ 1 ∧ -1 ≤ -(q 0).1 ∧ -(q 0).1 ≤ -(59 : ℝ) / 100
      exact ⟨hq0.2.2.1, hq0.2.2.2, by linarith [hq0.2.1], by linarith [hq0.1]⟩
    have hstep' : ∀ i j : Fin 4,
        z' j - z' i ≤ (a' i).1 * ((q' i).1 - (q' j).1) + (a' i).2 * ((q' i).2 - (q' j).2) := fun i j => by
      have h := hstep (perm i) (perm j)
      dsimp only [a', q', z', rot]; linarith
    have hOx' : t1 * (q' 0).1 + t3 * (q' 2).1 = t2 * (q' 1).1 + t0 * (q' 3).1 := by
      change t1 * (q 1).2 + t3 * (q 3).2 = t2 * (q 2).2 + t0 * (q 0).2; linarith
    have hOy' : t1 * (q' 0).2 + t3 * (q' 2).2 = t2 * (q' 1).2 + t0 * (q' 3).2 := by
      change t1 * (-(q 1).1) + t3 * (-(q 3).1) = t2 * (-(q 2).1) + t0 * (-(q 0).1); linarith
    have hOz' : t1 * z' 0 + t3 * z' 2 ≤ t2 * z' 1 + t0 * z' 3 := by
      change t1 * z 1 + t3 * z 3 ≤ t2 * z 2 + t0 * z 0; linarith
    have hres := four_corner_coercive_canon a' q' z' hq0' hq1' hq2' hq3' hstep'
      ht1 ht3 ht2 ht0 ht13 (by linarith) hOx' hOy' hOz'
    have hS_eq : (∑ i : Fin 4, ((cornerSign i).1 * (a i).1 + (cornerSign i).2 * (a i).2)) =
        ∑ i : Fin 4, ((cornerSign i).1 * (a' i).1 + (cornerSign i).2 * (a' i).2) := by
      rw [Fin.sum_univ_four, Fin.sum_univ_four]
      change (1 * (a 0).1 + 1 * (a 0).2) + (-1 * (a 1).1 + 1 * (a 1).2) +
          (-1 * (a 2).1 + -1 * (a 2).2) + (1 * (a 3).1 + -1 * (a 3).2) =
        (1 * (a 1).2 + 1 * -(a 1).1) + (-1 * (a 2).2 + 1 * -(a 2).1) +
          (-1 * (a 3).2 + -1 * -(a 3).1) + (1 * (a 0).2 + -1 * -(a 0).1)
      ring
    refine ⟨hS_eq ▸ hres.1, fun hS0 i j => ?_⟩
    have hall := hres.2 (hS_eq ▸ hS0)
    let invp : Fin 4 → Fin 4 := fun k => match k with | 0 => 3 | 1 => 0 | 2 => 1 | 3 => 2
    have hinv : ∀ k : Fin 4, perm (invp k) = k := fun k => by fin_cases k <;> rfl
    have heq := hall (invp i) (invp j)
    dsimp only [a', rot] at heq
    rw [hinv i, hinv j] at heq
    have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
    ext <;> linarith

lemma upper_active_four_corner_mono {K : Set R3} (hK : IsConvexBody K)
    (h_inner : (fun z : R3 => ((4 : ℝ) / 5) • z) '' unitCube ⊆ K)
    (h_outer : K ⊆ unitCube)
    (x y : Fin 4 → R3)
    (hx_res : ∀ i : Fin 4, x i ∈ residual_z K (cornerSign i).1 (cornerSign i).2)
    (hy_act : ∀ i : Fin 4, y i ∈ activeFace K (x i))
    (hy_pos : ∀ i : Fin 4, 0 < y i 2) :
    let a : Fin 4 → ℝ × ℝ := fun i => (y i 0 / y i 2, y i 1 / y i 2)
    let S := ∑ i : Fin 4, ((cornerSign i).1 * (a i).1 + (cornerSign i).2 * (a i).2)
    0 ≤ S ∧ (S = 0 → ∀ i j : Fin 4, a i = a j) := by
  let a : Fin 4 → ℝ × ℝ := fun i => (y i 0 / y i 2, y i 1 / y i 2)
  let q : Fin 4 → ℝ × ℝ := fun i => (x i 0, x i 1)
  let z : Fin 4 → ℝ := fun i => x i 2
  have hstep : ∀ i j : Fin 4,
      z j - z i ≤ (a i).1 * ((q i).1 - (q j).1) + (a i).2 * ((q i).2 - (q j).2) := by
    intro i j
    have hxjK : x j ∈ K := (hK.1.isClosed.frontier_eq ▸ (hx_res j).1).1
    have hle : inner ℝ (y i) (x j) ≤ inner ℝ (y i) (x i) := by
      rw [(hy_act i).2]; exact (hy_act i).1 (x j) hxjK
    rw [inner_eq_sum3, inner_eq_sum3] at hle
    have hpos : 0 < y i 2 := hy_pos i
    have hdiv := (div_le_div_iff_of_pos_right hpos).mpr hle
    dsimp only [a, q, z]; field_simp [hpos.ne'] at hdiv ⊢; linarith
  have hloc : ∀ i : Fin 4,
      (59 : ℝ) / 100 < (cornerSign i).1 * (x i 0) ∧ (59 : ℝ) / 100 < (cornerSign i).2 * (x i 1) :=
    fun i => residual_z_loc hK h_inner h_outer (cornerSign_pm i).1 (cornerSign_pm i).2 (hx_res i)
  have hcube : ∀ i : Fin 4, |x i 0| ≤ 1 ∧ |x i 1| ≤ 1 := fun i => by
    have h := (mem_unitCube_iff (x i)).mp (h_outer (hK.1.isClosed.frontier_eq ▸ (hx_res i).1).1)
    exact ⟨h.1, h.2.1⟩
  have hq0 : (59 : ℝ) / 100 ≤ (q 0).1 ∧ (q 0).1 ≤ 1 ∧ (59 : ℝ) / 100 ≤ (q 0).2 ∧ (q 0).2 ≤ 1 := by
    have h1 := hloc 0; have h2 := hcube 0; simp only [cornerSign, one_mul] at h1
    exact ⟨h1.1.le, (abs_le.mp h2.1).2, h1.2.le, (abs_le.mp h2.2).2⟩
  have hq1 : -1 ≤ (q 1).1 ∧ (q 1).1 ≤ -(59 : ℝ) / 100 ∧ (59 : ℝ) / 100 ≤ (q 1).2 ∧ (q 1).2 ≤ 1 := by
    have h1 := hloc 1; have h2 := hcube 1; simp only [cornerSign, one_mul, neg_mul] at h1
    exact ⟨(abs_le.mp h2.1).1, by linarith, h1.2.le, (abs_le.mp h2.2).2⟩
  have hq2 : -1 ≤ (q 2).1 ∧ (q 2).1 ≤ -(59 : ℝ) / 100 ∧ -1 ≤ (q 2).2 ∧ (q 2).2 ≤ -(59 : ℝ) / 100 := by
    have h1 := hloc 2; have h2 := hcube 2; simp only [cornerSign, neg_mul] at h1
    exact ⟨(abs_le.mp h2.1).1, by linarith, (abs_le.mp h2.2).1, by linarith⟩
  have hq3 : (59 : ℝ) / 100 ≤ (q 3).1 ∧ (q 3).1 ≤ 1 ∧ -1 ≤ (q 3).2 ∧ (q 3).2 ≤ -(59 : ℝ) / 100 := by
    have h1 := hloc 3; have h2 := hcube 3; simp only [cornerSign, one_mul, neg_mul] at h1
    exact ⟨h1.1.le, (abs_le.mp h2.1).2, (abs_le.mp h2.2).1, by linarith⟩
  exact four_corner_coercive_41_100 a q z hq0 hq1 hq2 hq3 hstep

lemma lower_active_four_corner_mono {K : Set R3} (hK : IsConvexBody K)
    (h_inner : (fun z : R3 => ((4 : ℝ) / 5) • z) '' unitCube ⊆ K)
    (h_outer : K ⊆ unitCube)
    (x y : Fin 4 → R3)
    (hx_res : ∀ i : Fin 4, x i ∈ residual_z K (cornerSign i).1 (cornerSign i).2)
    (hy_act : ∀ i : Fin 4, y i ∈ activeFace K (x i))
    (hy_neg : ∀ i : Fin 4, y i 2 < 0) :
    let b : Fin 4 → ℝ × ℝ := fun i => (y i 0 / (-y i 2), y i 1 / (-y i 2))
    let S := ∑ i : Fin 4, ((cornerSign i).1 * (b i).1 + (cornerSign i).2 * (b i).2)
    0 ≤ S ∧ (S = 0 → ∀ i j : Fin 4, b i = b j) := by
  let F := signFlipEquiv 1 1 (-1) (by norm_num) (by norm_num) (by norm_num)
  have hF_cube : F '' unitCube = unitCube := signFlip_image_unitCube (by norm_num) (by norm_num) (by norm_num)
  have hFK : IsConvexBody (F '' K) := John.isConvexBody_image_linearEquiv hK F
  have hF_in : (fun z : R3 => ((4 : ℝ) / 5) • z) '' unitCube ⊆ F '' K := by
    rw [← linearEquiv_image_smul_unitCube hF_cube]; exact image_mono h_inner
  have hF_out : F '' K ⊆ unitCube := by rw [← hF_cube]; exact image_mono h_outer
  have hFx_res : ∀ i : Fin 4, F (x i) ∈ residual_z (F '' K) (cornerSign i).1 (cornerSign i).2 := by
    intro i; refine ⟨?_, fun j hj => ?_⟩
    · have := frontier_image_affine (K := K) F 0; simp only [add_zero] at this
      rw [this]; exact mem_image_of_mem F (hx_res i).1
    · let j' : Fin 6 := ![1, 0, 3, 2, 5, 4] j
      have hFdir : F (D6_z (cornerSign i).1 (cornerSign i).2 j') =
          D6_z (cornerSign i).1 (cornerSign i).2 j := by
        fin_cases j <;> ext k <;> fin_cases k <;> simp [F, signFlipEquiv, D6_z, j', mk3]
      rw [← hFdir] at hj
      have hiff := illuminates_image_affine_iff (K := K) F 0 (D6_z (cornerSign i).1 (cornerSign i).2 j') (x i)
      simp only [add_zero] at hiff; exact (hx_res i).2 j' (hiff.mp hj)
  have hFy_act : ∀ i : Fin 4, F (y i) ∈ activeFace (F '' K) (F (x i)) := fun i => by
    have hinner : ∀ u v : R3, inner ℝ (F u) (F v) = inner ℝ u v := fun u v => by
      rw [inner_eq_sum3, inner_eq_sum3]; simp [F, signFlipEquiv, mk3]
    refine ⟨fun z hz => ?_, ?_⟩
    · rcases hz with ⟨w, hw, rfl⟩; rw [hinner]; exact (hy_act i).1 w hw
    · rw [hinner]; exact (hy_act i).2
  have hFy_pos : ∀ i : Fin 4, 0 < (F (y i)) 2 := fun i => by change 0 < (-1 : ℝ) * y i 2; linarith [hy_neg i]
  have hres := upper_active_four_corner_mono hFK hF_in hF_out (fun i => F (x i)) (fun i => F (y i))
    hFx_res hFy_act hFy_pos
  have hbeq0 : ∀ i, F (y i) 0 / F (y i) 2 = y i 0 / (-y i 2) := fun i => by simp [F, signFlipEquiv, mk3]
  have hbeq1 : ∀ i, F (y i) 1 / F (y i) 2 = y i 1 / (-y i 2) := fun i => by simp [F, signFlipEquiv, mk3]
  simpa only [hbeq0, hbeq1] using hres

/-- **Step 2 (Single-Axis Parallel-Slab Rigidity, `ε = 1/5`, `τ = 20/139`)**:
If `(4/5) • unitCube ⊆ K ⊆ unitCube` and all 4 vertical residuals are unilluminable, then there
exist `a1, a2, c_lo, c_hi` with `|a1| + |a2| ≤ 20/139` such that `n = mk3 a1 a2 1` traps `K`
between `c_lo` and `c_hi`, and every one of the 4 vertical residuals hits both `c_hi` and `c_lo`. -/
theorem single_axis_slab_rigidity {K : Set R3} (hK : IsConvexBody K)
    (h_inner : (fun z : R3 => ((4 : ℝ) / 5) • z) '' unitCube ⊆ K)
    (h_outer : K ⊆ unitCube)
    (hfail : ∀ i : Fin 4, ¬ ∃ u : R3, ∀ x ∈ residual_z K (cornerSign i).1 (cornerSign i).2,
      Illuminates K u x) :
    ∃ (a1 a2 c_lo c_hi : ℝ), |a1| + |a2| ≤ (20 : ℝ) / 139 ∧
      (∀ x ∈ K, c_lo ≤ inner ℝ (mk3 a1 a2 1) x ∧ inner ℝ (mk3 a1 a2 1) x ≤ c_hi) ∧
      (∀ i : Fin 4,
        (∃ x ∈ residual_z K (cornerSign i).1 (cornerSign i).2,
          inner ℝ (mk3 a1 a2 1) x = c_hi) ∧
        (∃ x ∈ residual_z K (cornerSign i).1 (cornerSign i).2,
          inner ℝ (mk3 a1 a2 1) x = c_lo)) := by
  have h0 : (0 : R3) ∈ interior K := zero_mem_interior_of_smul_unitCube (by norm_num) h_inner
  have hcirc : ∀ i : Fin 4,
      ∃ (t : Finset R3) (w : R3 → ℝ) (px : R3 → R3),
        t.Nonempty ∧
        (∀ y ∈ t, px y ∈ residual_z K (cornerSign i).1 (cornerSign i).2 ∧ y ∈ activeFace K (px y)) ∧
        (∀ y ∈ t, 0 < w y) ∧ (∑ y ∈ t, w y = 1) ∧ ∑ y ∈ t, w y • y = 0 := by
    intro i
    let U := residual_z K (cornerSign i).1 (cornerSign i).2
    have hUne : U.Nonempty := by
      by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty
      exact hfail i ⟨mk3 1 0 0, fun x hx => (hempty ▸ hx : x ∈ (∅ : Set R3)).elim⟩
    have h0mem : (0 : R3) ∈ convexHull ℝ (activeFaceUnion K U) :=
      (not_exists_illuminates_iff_zero_mem_convexHull hK h0
        (residual_z_isCompact hK h0 _ _) hUne (fun x hx => hx.1)).mp (hfail i)
    obtain ⟨t, w, ht_ne, ht_sub, hw_pos, hw1, hsum0⟩ :=
      exists_finset_pos_combo_of_mem_convexHull h0mem
    have hpx_ex : ∀ y : R3, ∃ x : R3, y ∈ t → x ∈ U ∧ y ∈ activeFace K x := fun y => by
      by_cases hy : y ∈ t
      · have hmem := ht_sub y hy; dsimp only [activeFaceUnion] at hmem
        rw [mem_iUnion₂] at hmem; obtain ⟨x, hxU, hyx⟩ := hmem; exact ⟨x, fun _ => ⟨hxU, hyx⟩⟩
      · exact ⟨0, fun h => (hy h).elim⟩
    choose px hpx using hpx_ex
    exact ⟨t, w, px, ht_ne, fun y hy => hpx y hy, hw_pos, hw1, hsum0⟩
  choose t w px ht_ne hpx hw_pos hw1 hsum0 using hcirc
  let tp : Fin 4 → Finset R3 := fun i => (t i).filter (fun y => 0 < y 2)
  let tm : Fin 4 → Finset R3 := fun i => (t i).filter (fun y => y 2 < 0)
  let t0 : Fin 4 → Finset R3 := fun i => (t i).filter (fun y => y 2 = 0)
  let Zp : Fin 4 → ℝ := fun i => ∑ y ∈ tp i, w i y * y 2
  let Zm : Fin 4 → ℝ := fun i => ∑ y ∈ tm i, w i y * (-y 2)
  have hsplit_t : ∀ (i : Fin 4) (f : R3 → ℝ),
      ∑ y ∈ t i, f y = (∑ y ∈ tp i, f y) + (∑ y ∈ tm i, f y) + (∑ y ∈ t0 i, f y) := by
    intro i f
    have hd1 : Disjoint (tp i) (tm i) := Finset.disjoint_filter.mpr (fun y _ h1 h2 => lt_asymm h1 h2)
    have hd2 : Disjoint (tp i ∪ tm i) (t0 i) := Finset.disjoint_left.mpr fun y h1 h2 => by
      simp only [tp, tm, t0, Finset.mem_union, Finset.mem_filter] at h1 h2
      rcases h1 with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith
    have hu : (tp i ∪ tm i) ∪ t0 i = t i := by
      ext y; simp only [tp, tm, t0, Finset.mem_union, Finset.mem_filter]; constructor
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
      · intro hy; rcases lt_trichotomy (y 2) 0 with h | h | h
        · left; right; exact ⟨hy, h⟩
        · right; exact ⟨hy, h⟩
        · left; left; exact ⟨hy, h⟩
    rw [← hu, Finset.sum_union hd2, Finset.sum_union hd1]
  have hZ_eq : ∀ i : Fin 4, Zp i = Zm i := fun i => by
    have hz0 : ∑ y ∈ t i, w i y * y 2 = 0 := by
      have := congrArg (fun v : R3 => v 2) (hsum0 i); simpa [Finset.sum_apply, PiLp.smul_apply] using this
    rw [hsplit_t i] at hz0
    have ht0z : ∑ y ∈ t0 i, w i y * y 2 = 0 := Finset.sum_eq_zero fun y hy => by
      simp only [t0, Finset.mem_filter] at hy; rw [hy.2, mul_zero]
    have hneg : ∑ y ∈ tm i, w i y * y 2 = -Zm i := by
      dsimp only [Zm]; rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun y _ => by ring
    dsimp only [Zp]; linarith
  have hZ_pos : ∀ i : Fin 4, 0 < Zp i := fun i => by
    by_contra hle; push Not at hle
    have hZp0 : Zp i = 0 := le_antisymm hle (Finset.sum_nonneg fun y hy => by
      simp only [tp, Finset.mem_filter] at hy; exact mul_nonneg (hw_pos i y hy.1).le hy.2.le)
    have hZm0 : Zm i = 0 := by linarith [hZ_eq i]
    have hall0 : ∀ y ∈ t i, y 2 = 0 := fun y hy => by
      rcases lt_trichotomy (y 2) 0 with h | h | h
      · have hpos : 0 < w i y * (-y 2) := mul_pos (hw_pos i y hy) (by linarith)
        have hmem_tm : y ∈ tm i := Finset.mem_filter.mpr ⟨hy, h⟩
        have hle' : w i y * (-y 2) ≤ Zm i :=
          Finset.single_le_sum (f := fun z => w i z * (-z 2)) (fun z hz => by
            have hz' := Finset.mem_filter.mp hz; exact mul_nonneg (hw_pos i z hz'.1).le (by linarith [hz'.2]))
            hmem_tm
        linarith
      · exact h
      · have hpos : 0 < w i y * y 2 := mul_pos (hw_pos i y hy) h
        have hmem_tp : y ∈ tp i := Finset.mem_filter.mpr ⟨hy, h⟩
        have hle' : w i y * y 2 ≤ Zp i :=
          Finset.single_le_sum (f := fun z => w i z * z 2) (fun z hz => by
            have hz' := Finset.mem_filter.mp hz; exact mul_nonneg (hw_pos i z hz'.1).le hz'.2.le)
            hmem_tp
        linarith
    have hsum_pos : 0 < ∑ y ∈ t i, w i y * ((cornerSign i).1 * y 0 + (cornerSign i).2 * y 1) := by
      refine Finset.sum_pos (fun y hy => mul_pos (hw_pos i y hy) ?_) (ht_ne i)
      have hloc := residual_z_loc hK h_inner h_outer (cornerSign_pm i).1 (cornerSign_pm i).2 (hpx i y hy).1
      exact horizontal_active_pos h_inner h_outer (cornerSign_pm i).1 (cornerSign_pm i).2
        (hK.1.isClosed.frontier_eq ▸ (hpx i y hy).1.1).1 (hpx i y hy).2 hloc.1 hloc.2 (hall0 y hy)
    have hsum_zero : ∑ y ∈ t i, w i y * ((cornerSign i).1 * y 0 + (cornerSign i).2 * y 1) = 0 := by
      have h0' : ∑ y ∈ t i, w i y * y 0 = 0 := by
        have := congrArg (fun v : R3 => v 0) (hsum0 i); simpa [Finset.sum_apply, PiLp.smul_apply] using this
      have h1' : ∑ y ∈ t i, w i y * y 1 = 0 := by
        have := congrArg (fun v : R3 => v 1) (hsum0 i); simpa [Finset.sum_apply, PiLp.smul_apply] using this
      have : ∑ y ∈ t i, w i y * ((cornerSign i).1 * y 0 + (cornerSign i).2 * y 1) =
          (cornerSign i).1 * (∑ y ∈ t i, w i y * y 0) + (cornerSign i).2 * (∑ y ∈ t i, w i y * y 1) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun y _ => by ring
      rw [this, h0', h1', mul_zero, mul_zero, add_zero]
    linarith
  have htp_ne : ∀ i : Fin 4, (tp i).Nonempty := fun i => by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h0' : Zp i = 0 := by dsimp only [Zp]; rw [hemp, Finset.sum_empty]
    linarith [hZ_pos i]
  have htm_ne : ∀ i : Fin 4, (tm i).Nonempty := fun i => by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h0' : Zm i = 0 := by dsimp only [Zm]; rw [hemp, Finset.sum_empty]
    linarith [hZ_eq i, hZ_pos i]
  let wp : Fin 4 → R3 → ℝ := fun i y => (w i y * y 2) / Zp i
  let wm : Fin 4 → R3 → ℝ := fun i y => (w i y * (-y 2)) / Zm i
  have hwp_sum : ∀ i, ∑ y ∈ tp i, wp i y = 1 := fun i => by
    dsimp only [wp]; rw [← Finset.sum_div]; exact div_self (hZ_pos i).ne'
  have hwm_sum : ∀ i, ∑ y ∈ tm i, wm i y = 1 := fun i => by
    dsimp only [wm]; rw [← Finset.sum_div]; exact div_self (by linarith [hZ_eq i, hZ_pos i])
  have hwp_pos : ∀ i, ∀ y ∈ tp i, 0 < wp i y := fun i y hy => by
    simp only [tp, Finset.mem_filter] at hy; exact div_pos (mul_pos (hw_pos i y hy.1) hy.2) (hZ_pos i)
  have hwm_pos : ∀ i, ∀ y ∈ tm i, 0 < wm i y := fun i y hy => by
    simp only [tm, Finset.mem_filter] at hy; exact div_pos (mul_pos (hw_pos i y hy.1) (by linarith)) (by linarith [hZ_eq i, hZ_pos i])
  let quadP : Fin 4 → R3 → ℝ := fun i y => (cornerSign i).1 * (y 0 / y 2) + (cornerSign i).2 * (y 1 / y 2)
  let quadM : Fin 4 → R3 → ℝ := fun i y => (cornerSign i).1 * (y 0 / (-y 2)) + (cornerSign i).2 * (y 1 / (-y 2))
  let Sp : ℝ := ∑ i : Fin 4, ∑ y ∈ tp i, wp i y * quadP i y
  let Sm : ℝ := ∑ i : Fin 4, ∑ y ∈ tm i, wm i y * quadM i y
  -- Key identity `Sp + Sm ≤ 0`, with equality forcing `t0 i = ∅`!
  have hper_le : ∀ i : Fin 4,
      (∑ y ∈ tp i, wp i y * quadP i y) + (∑ y ∈ tm i, wm i y * quadM i y) ≤ 0 := fun i => by
    have hZi := hZ_pos i; have hZmi := (hZ_eq i).symm
    have hsum_xy : ∑ y ∈ t i, w i y * ((cornerSign i).1 * y 0 + (cornerSign i).2 * y 1) = 0 := by
      have h0' : ∑ y ∈ t i, w i y * y 0 = 0 := by
        have := congrArg (fun v : R3 => v 0) (hsum0 i); simpa [Finset.sum_apply, PiLp.smul_apply] using this
      have h1' : ∑ y ∈ t i, w i y * y 1 = 0 := by
        have := congrArg (fun v : R3 => v 1) (hsum0 i); simpa [Finset.sum_apply, PiLp.smul_apply] using this
      have : ∑ y ∈ t i, w i y * ((cornerSign i).1 * y 0 + (cornerSign i).2 * y 1) =
          (cornerSign i).1 * (∑ y ∈ t i, w i y * y 0) + (cornerSign i).2 * (∑ y ∈ t i, w i y * y 1) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun y _ => by ring
      rw [this, h0', h1', mul_zero, mul_zero, add_zero]
    rw [hsplit_t i] at hsum_xy
    have ht0_nn : 0 ≤ ∑ y ∈ t0 i, w i y * ((cornerSign i).1 * y 0 + (cornerSign i).2 * y 1) := by
      refine Finset.sum_nonneg fun y hy => ?_
      simp only [t0, Finset.mem_filter] at hy
      have hloc := residual_z_loc hK h_inner h_outer (cornerSign_pm i).1 (cornerSign_pm i).2 (hpx i y hy.1).1
      exact (mul_pos (hw_pos i y hy.1) (horizontal_active_pos h_inner h_outer (cornerSign_pm i).1 (cornerSign_pm i).2
        (hK.1.isClosed.frontier_eq ▸ (hpx i y hy.1).1.1).1 (hpx i y hy.1).2 hloc.1 hloc.2 hy.2)).le
    have htermP : ∑ y ∈ tp i, wp i y * quadP i y =
        (∑ y ∈ tp i, w i y * ((cornerSign i).1 * y 0 + (cornerSign i).2 * y 1)) / Zp i := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun y hy => ?_
      simp only [tp, Finset.mem_filter] at hy; dsimp only [wp, quadP]; field_simp [hy.2.ne', hZi.ne']
    have htermM : ∑ y ∈ tm i, wm i y * quadM i y =
        (∑ y ∈ tm i, w i y * ((cornerSign i).1 * y 0 + (cornerSign i).2 * y 1)) / Zp i := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun y hy => ?_
      simp only [tm, Finset.mem_filter] at hy; dsimp only [wm, quadM]; rw [hZmi]; field_simp [hy.2.ne, hZi.ne']; ring
    rw [htermP, htermM, ← add_div]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) hZi.le
  have hSp_add_Sm_le : Sp + Sm ≤ 0 := by
    dsimp only [Sp, Sm]; rw [← Finset.sum_add_distrib]; exact Finset.sum_nonpos fun i _ => hper_le i
  -- Pick minimizers `yp_min i ∈ tp i` of `quadP i` and `ym_min i ∈ tm i` of `quadM i`!
  have hminP : ∀ i : Fin 4, ∃ y ∈ tp i, ∀ z ∈ tp i, quadP i y ≤ quadP i z := fun i =>
    Finset.exists_min_image (tp i) (quadP i) (htp_ne i)
  have hminM : ∀ i : Fin 4, ∃ y ∈ tm i, ∀ z ∈ tm i, quadM i y ≤ quadM i z := fun i =>
    Finset.exists_min_image (tm i) (quadM i) (htm_ne i)
  choose yp_min hyp_mem hyp_le using hminP
  choose ym_min hym_mem hym_le using hminM
  have hSp_ge_min : ∑ i : Fin 4, quadP i (yp_min i) ≤ Sp := by
    refine Finset.sum_le_sum fun i _ => ?_
    calc quadP i (yp_min i) = (∑ y ∈ tp i, wp i y) * quadP i (yp_min i) := by rw [hwp_sum i, one_mul]
      _ = ∑ y ∈ tp i, wp i y * quadP i (yp_min i) := Finset.sum_mul _ _ _
      _ ≤ ∑ y ∈ tp i, wp i y * quadP i y :=
          Finset.sum_le_sum fun y hy => mul_le_mul_of_nonneg_left (hyp_le i y hy) (hwp_pos i y hy).le
  have hSm_ge_min : ∑ i : Fin 4, quadM i (ym_min i) ≤ Sm := by
    refine Finset.sum_le_sum fun i _ => ?_
    calc quadM i (ym_min i) = (∑ y ∈ tm i, wm i y) * quadM i (ym_min i) := by rw [hwm_sum i, one_mul]
      _ = ∑ y ∈ tm i, wm i y * quadM i (ym_min i) := Finset.sum_mul _ _ _
      _ ≤ ∑ y ∈ tm i, wm i y * quadM i y :=
          Finset.sum_le_sum fun y hy => mul_le_mul_of_nonneg_left (hym_le i y hy) (hwm_pos i y hy).le
  have hminP_nn : 0 ≤ ∑ i : Fin 4, quadP i (yp_min i) :=
    (upper_active_four_corner_mono hK h_inner h_outer (fun i => px i (yp_min i)) yp_min
      (fun i => (hpx i (yp_min i) (Finset.mem_filter.mp (hyp_mem i)).1).1)
      (fun i => (hpx i (yp_min i) (Finset.mem_filter.mp (hyp_mem i)).1).2)
      (fun i => (Finset.mem_filter.mp (hyp_mem i)).2)).1
  have hminM_nn : 0 ≤ ∑ i : Fin 4, quadM i (ym_min i) :=
    (lower_active_four_corner_mono hK h_inner h_outer (fun i => px i (ym_min i)) ym_min
      (fun i => (hpx i (ym_min i) (Finset.mem_filter.mp (hym_mem i)).1).1)
      (fun i => (hpx i (ym_min i) (Finset.mem_filter.mp (hym_mem i)).1).2)
      (fun i => (Finset.mem_filter.mp (hym_mem i)).2)).1
  have hSp0 : Sp = 0 := by linarith
  have hSm0 : Sm = 0 := by linarith
  -- Equality forces EVERY `y ∈ tp i` to attain `quadP i (yp_min i)`, and similarly for `tm i`!
  have hquadP_const : ∀ i : Fin 4, ∀ y ∈ tp i, quadP i y = quadP i (yp_min i) := by
    have hsum_eq : ∑ i : Fin 4, ∑ y ∈ tp i, wp i y * (quadP i y - quadP i (yp_min i)) = 0 := by
      have hid : ∀ i : Fin 4, ∑ y ∈ tp i, wp i y * (quadP i y - quadP i (yp_min i)) =
          (∑ y ∈ tp i, wp i y * quadP i y) - quadP i (yp_min i) := fun i => by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hwp_sum i, one_mul]
      simp_rw [hid, Finset.sum_sub_distrib]
      change Sp - ∑ i : Fin 4, quadP i (yp_min i) = 0; linarith
    intro i y hy
    have hi0 : ∑ z ∈ tp i, wp i z * (quadP i z - quadP i (yp_min i)) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Finset.sum_nonneg fun z hz =>
        mul_nonneg (hwp_pos j z hz).le (sub_nonneg.mpr (hyp_le j z hz)))).mp hsum_eq i (Finset.mem_univ i)
    have hy0 : wp i y * (quadP i y - quadP i (yp_min i)) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun z hz =>
        mul_nonneg (hwp_pos i z hz).le (sub_nonneg.mpr (hyp_le i z hz)))).mp hi0 y hy
    have hdiff0 := (mul_eq_zero.mp hy0).resolve_left (hwp_pos i y hy).ne'
    linarith
  have hquadM_const : ∀ i : Fin 4, ∀ y ∈ tm i, quadM i y = quadM i (ym_min i) := by
    have hsum_eq : ∑ i : Fin 4, ∑ y ∈ tm i, wm i y * (quadM i y - quadM i (ym_min i)) = 0 := by
      have hid : ∀ i : Fin 4, ∑ y ∈ tm i, wm i y * (quadM i y - quadM i (ym_min i)) =
          (∑ y ∈ tm i, wm i y * quadM i y) - quadM i (ym_min i) := fun i => by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hwm_sum i, one_mul]
      simp_rw [hid, Finset.sum_sub_distrib]
      change Sm - ∑ i : Fin 4, quadM i (ym_min i) = 0; linarith
    intro i y hy
    have hi0 : ∑ z ∈ tm i, wm i z * (quadM i z - quadM i (ym_min i)) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Finset.sum_nonneg fun z hz =>
        mul_nonneg (hwm_pos j z hz).le (sub_nonneg.mpr (hym_le j z hz)))).mp hsum_eq i (Finset.mem_univ i)
    have hy0 : wm i y * (quadM i y - quadM i (ym_min i)) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun z hz =>
        mul_nonneg (hwm_pos i z hz).le (sub_nonneg.mpr (hym_le i z hz)))).mp hi0 y hy
    have hdiff0 := (mul_eq_zero.mp hy0).resolve_left (hwm_pos i y hy).ne'
    linarith
  -- Hence ALL upper active normals share ONE slope `(a1, a2)`, and ALL lower share ONE slope `(b1, b2)`!
  let a1 : ℝ := (yp_min 0) 0 / (yp_min 0) 2
  let a2 : ℝ := (yp_min 0) 1 / (yp_min 0) 2
  let b1 : ℝ := (ym_min 0) 0 / (-(ym_min 0) 2)
  let b2 : ℝ := (ym_min 0) 1 / (-(ym_min 0) 2)
  have hall_upper : ∀ i : Fin 4, ∀ y ∈ tp i, (y 0 / y 2, y 1 / y 2) = (a1, a2) := by
    intro i y hy
    let f : Fin 4 → R3 := fun j => if j = i then y else yp_min j
    have hf_mem : ∀ j : Fin 4, f j ∈ tp j := fun j => by
      dsimp only [f]; split_ifs with h <;> [subst h; skip] <;> [exact hy; exact hyp_mem j]
    have hf_sum : ∑ j : Fin 4, quadP j (f j) = 0 := by
      have h1 : ∀ j : Fin 4, quadP j (f j) = quadP j (yp_min j) := fun j => hquadP_const j (f j) (hf_mem j)
      simp_rw [h1]; linarith
    have heq := (upper_active_four_corner_mono hK h_inner h_outer (fun j => px j (f j)) f
      (fun j => (hpx j (f j) (Finset.mem_filter.mp (hf_mem j)).1).1)
      (fun j => (hpx j (f j) (Finset.mem_filter.mp (hf_mem j)).1).2)
      (fun j => (Finset.mem_filter.mp (hf_mem j)).2)).2 hf_sum
    have h0' : (yp_min 0 0 / yp_min 0 2, yp_min 0 1 / yp_min 0 2) = (a1, a2) := rfl
    by_cases hi0 : i = 0
    · subst hi0
      have h10 := heq 0 1; dsimp only [f] at h10
      simp only [↓reduceIte, show (1 : Fin 4) ≠ 0 by decide] at h10
      have hmin_eq := (upper_active_four_corner_mono hK h_inner h_outer (fun j => px j (yp_min j)) yp_min
        (fun j => (hpx j (yp_min j) (Finset.mem_filter.mp (hyp_mem j)).1).1)
        (fun j => (hpx j (yp_min j) (Finset.mem_filter.mp (hyp_mem j)).1).2)
        (fun j => (Finset.mem_filter.mp (hyp_mem j)).2)).2 (by linarith) 1 0
      exact h10.trans hmin_eq
    · have hi0' := heq i 0; dsimp only [f] at hi0'
      simp only [↓reduceIte, Ne.symm hi0] at hi0'; exact hi0'
  have hall_lower : ∀ i : Fin 4, ∀ y ∈ tm i, (y 0 / (-y 2), y 1 / (-y 2)) = (b1, b2) := by
    intro i y hy
    let f : Fin 4 → R3 := fun j => if j = i then y else ym_min j
    have hf_mem : ∀ j : Fin 4, f j ∈ tm j := fun j => by
      dsimp only [f]; split_ifs with h <;> [subst h; skip] <;> [exact hy; exact hym_mem j]
    have hf_sum : ∑ j : Fin 4, quadM j (f j) = 0 := by
      have h1 : ∀ j : Fin 4, quadM j (f j) = quadM j (ym_min j) := fun j => hquadM_const j (f j) (hf_mem j)
      simp_rw [h1]; linarith
    have heq := (lower_active_four_corner_mono hK h_inner h_outer (fun j => px j (f j)) f
      (fun j => (hpx j (f j) (Finset.mem_filter.mp (hf_mem j)).1).1)
      (fun j => (hpx j (f j) (Finset.mem_filter.mp (hf_mem j)).1).2)
      (fun j => (Finset.mem_filter.mp (hf_mem j)).2)).2 hf_sum
    by_cases hi0 : i = 0
    · subst hi0
      have h10 := heq 0 1; dsimp only [f] at h10
      simp only [↓reduceIte, show (1 : Fin 4) ≠ 0 by decide] at h10
      have hmin_eq := (lower_active_four_corner_mono hK h_inner h_outer (fun j => px j (ym_min j)) ym_min
        (fun j => (hpx j (ym_min j) (Finset.mem_filter.mp (hym_mem j)).1).1)
        (fun j => (hpx j (ym_min j) (Finset.mem_filter.mp (hym_mem j)).1).2)
        (fun j => (Finset.mem_filter.mp (hym_mem j)).2)).2
        (by change ∑ j : Fin 4, quadM j (ym_min j) = 0; linarith only [hSm_ge_min, hminM_nn, hSm0]) 1 0
      exact h10.trans hmin_eq
    · have hi0' := heq i 0; dsimp only [f] at hi0'
      simp only [↓reduceIte, Ne.symm hi0] at hi0'; exact hi0'
  -- Prove `t0 i = ∅` for all `i`, and hence `(b1, b2) = (-a1, -a2)`!
  have ht0_empty : ∀ i : Fin 4, t0 i = ∅ := by
    have hper0 : ∀ i : Fin 4,
        (∑ y ∈ tp i, wp i y * quadP i y) + (∑ y ∈ tm i, wm i y * quadM i y) = 0 := by
      have hsum0' : ∑ i : Fin 4, ((∑ y ∈ tp i, wp i y * quadP i y) + (∑ y ∈ tm i, wm i y * quadM i y)) = 0 := by
        rw [Finset.sum_add_distrib]; exact by change Sp + Sm = 0; linarith
      intro i
      have hnn := (Finset.sum_eq_zero_iff_of_nonneg (f := fun j =>
        -((∑ y ∈ tp j, wp j y * quadP j y) + (∑ y ∈ tm j, wm j y * quadM j y)))
        (fun j _ => by linarith [hper_le j])).mp (by rw [Finset.sum_neg_distrib, hsum0', neg_zero]) i (Finset.mem_univ i)
      linarith
    intro i
    by_contra hne
    obtain ⟨y0, hy0⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    have hZi := hZ_pos i; have hZmi := (hZ_eq i).symm
    have hsum_xy : ∑ y ∈ t i, w i y * ((cornerSign i).1 * y 0 + (cornerSign i).2 * y 1) = 0 := by
      have h0' : ∑ y ∈ t i, w i y * y 0 = 0 := by
        have := congrArg (fun v : R3 => v 0) (hsum0 i); simpa [Finset.sum_apply, PiLp.smul_apply] using this
      have h1' : ∑ y ∈ t i, w i y * y 1 = 0 := by
        have := congrArg (fun v : R3 => v 1) (hsum0 i); simpa [Finset.sum_apply, PiLp.smul_apply] using this
      have : ∑ y ∈ t i, w i y * ((cornerSign i).1 * y 0 + (cornerSign i).2 * y 1) =
          (cornerSign i).1 * (∑ y ∈ t i, w i y * y 0) + (cornerSign i).2 * (∑ y ∈ t i, w i y * y 1) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun y _ => by ring
      rw [this, h0', h1', mul_zero, mul_zero, add_zero]
    rw [hsplit_t i] at hsum_xy
    have ht0_pos : 0 < ∑ y ∈ t0 i, w i y * ((cornerSign i).1 * y 0 + (cornerSign i).2 * y 1) := by
      refine Finset.sum_pos (fun y hy => ?_) ⟨y0, hy0⟩
      simp only [t0, Finset.mem_filter] at hy
      have hloc := residual_z_loc hK h_inner h_outer (cornerSign_pm i).1 (cornerSign_pm i).2 (hpx i y hy.1).1
      exact mul_pos (hw_pos i y hy.1) (horizontal_active_pos h_inner h_outer (cornerSign_pm i).1 (cornerSign_pm i).2
        (hK.1.isClosed.frontier_eq ▸ (hpx i y hy.1).1.1).1 (hpx i y hy.1).2 hloc.1 hloc.2 hy.2)
    have htermP : ∑ y ∈ tp i, wp i y * quadP i y =
        (∑ y ∈ tp i, w i y * ((cornerSign i).1 * y 0 + (cornerSign i).2 * y 1)) / Zp i := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun y hy => ?_
      simp only [tp, Finset.mem_filter] at hy; dsimp only [wp, quadP]; field_simp [hy.2.ne', hZi.ne']
    have htermM : ∑ y ∈ tm i, wm i y * quadM i y =
        (∑ y ∈ tm i, w i y * ((cornerSign i).1 * y 0 + (cornerSign i).2 * y 1)) / Zp i := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun y hy => ?_
      simp only [tm, Finset.mem_filter] at hy; dsimp only [wm, quadM]; rw [hZmi]; field_simp [hy.2.ne, hZi.ne']; ring
    have hdiv := hper0 i
    rw [htermP, htermM, ← add_div] at hdiv
    have hnum0 := (div_eq_zero_iff.mp hdiv).resolve_right hZi.ne'
    linarith
  have hb_eq : b1 = -a1 ∧ b2 = -a2 := by
    have h0x : ∑ y ∈ t 0, w 0 y * y 0 = 0 := by
      have := congrArg (fun v : R3 => v 0) (hsum0 0); simpa [Finset.sum_apply, PiLp.smul_apply] using this
    have h0y : ∑ y ∈ t 0, w 0 y * y 1 = 0 := by
      have := congrArg (fun v : R3 => v 1) (hsum0 0); simpa [Finset.sum_apply, PiLp.smul_apply] using this
    rw [hsplit_t 0, ht0_empty 0, Finset.sum_empty, add_zero] at h0x h0y
    have hpx0 : ∑ y ∈ tp 0, w 0 y * y 0 = a1 * Zp 0 := by
      dsimp only [Zp]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y hy => ?_
      have hq := congrArg Prod.fst (hall_upper 0 y hy)
      have hy2 := (Finset.mem_filter.mp hy).2
      have hy0_eq : y 0 = a1 * y 2 := by dsimp only at hq; field_simp [hy2.ne'] at hq; linarith
      rw [hy0_eq]; ring
    have hmx0 : ∑ y ∈ tm 0, w 0 y * y 0 = b1 * Zm 0 := by
      dsimp only [Zm]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y hy => ?_
      have hq := congrArg Prod.fst (hall_lower 0 y hy)
      have hy2 := (Finset.mem_filter.mp hy).2
      have hy0_eq : y 0 = b1 * (-y 2) := (div_eq_iff (show -y 2 ≠ 0 by linarith only [hy2])).mp hq
      rw [hy0_eq]; ring
    have hpy0 : ∑ y ∈ tp 0, w 0 y * y 1 = a2 * Zp 0 := by
      dsimp only [Zp]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y hy => ?_
      have hq := congrArg Prod.snd (hall_upper 0 y hy)
      have hy2 := (Finset.mem_filter.mp hy).2
      have hy1_eq : y 1 = a2 * y 2 := (div_eq_iff hy2.ne').mp hq
      rw [hy1_eq]; ring
    have hmy0 : ∑ y ∈ tm 0, w 0 y * y 1 = b2 * Zm 0 := by
      dsimp only [Zm]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y hy => ?_
      have hq := congrArg Prod.snd (hall_lower 0 y hy)
      have hy2 := (Finset.mem_filter.mp hy).2
      have hy1_eq : y 1 = b2 * (-y 2) := (div_eq_iff (show -y 2 ≠ 0 by linarith only [hy2])).mp hq
      rw [hy1_eq]; ring
    have hZp0 := hZ_pos 0; have hZeq0 := hZ_eq 0
    rw [hpx0, hmx0, ← hZeq0] at h0x; rw [hpy0, hmy0, ← hZeq0] at h0y
    exact ⟨by nlinarith only [h0x, hZp0], by nlinarith only [h0y, hZp0]⟩
  -- Sharp slope bound `|a1| + |a2| ≤ 20/139` using corner matching `(-sgn a1, -sgn a2)`!
  have hslopeb : |a1| + |a2| ≤ (20 : ℝ) / 139 := by
    let idx := signCornerIdx (-a1) (-a2)
    have hs1 : (cornerSign idx).1 = if 0 ≤ -a1 then 1 else -1 := by
      dsimp only [idx, signCornerIdx]; split_ifs <;> simp [cornerSign]
    have hs2 : (cornerSign idx).2 = if 0 ≤ -a2 then 1 else -1 := by
      dsimp only [idx, signCornerIdx]; split_ifs <;> simp [cornerSign]
    let y := yp_min idx
    have hy_mem := hyp_mem idx
    have hy_t := (Finset.mem_filter.mp hy_mem).1
    have hy2 : 0 < y 2 := (Finset.mem_filter.mp hy_mem).2
    have hy_sl := hall_upper idx y hy_mem
    have hy0_eq : y 0 = a1 * y 2 := (div_eq_iff hy2.ne').mp (congrArg Prod.fst hy_sl)
    have hy1_eq : y 1 = a2 * y 2 := (div_eq_iff hy2.ne').mp (congrArg Prod.snd hy_sl)
    let x := px idx y
    have hx_res : x ∈ residual_z K (cornerSign idx).1 (cornerSign idx).2 := (hpx idx y hy_t).1
    have hy_act : y ∈ activeFace K x := (hpx idx y hy_t).2
    have hloc := residual_z_loc hK h_inner h_outer (cornerSign_pm idx).1 (cornerSign_pm idx).2 hx_res
    have hx_cube := (mem_unitCube_iff x).mp (h_outer (hK.1.isClosed.frontier_eq ▸ hx_res.1).1)
    have hl1 := polar_l1_bound h_inner hy_act.1
    have hxy : y 0 * x 0 + y 1 * x 1 + y 2 * x 2 = 1 := by rw [← inner_eq_sum3]; exact hy_act.2
    have hx2_le : x 2 ≤ 1 := (abs_le.mp hx_cube.2.2).2
    have ht0 : y 0 * x 0 ≤ -(59 : ℝ) / 100 * |y 0| := by
      rw [hy0_eq, abs_mul, abs_of_pos hy2]
      by_cases h : 0 ≤ -a1
      · have h1 : (cornerSign idx).1 = 1 := by rw [hs1, if_pos h]
        have hx0 := hloc.1; rw [h1, one_mul] at hx0
        have ha1_le : a1 ≤ 0 := by linarith only [h]
        have hp : 0 ≤ (-a1) * y 2 := by nlinarith only [ha1_le, hy2]
        rw [abs_of_nonpos ha1_le]; nlinarith only [hx0, hp]
      · have h1 : (cornerSign idx).1 = -1 := by rw [hs1, if_neg h]
        have hx0 := hloc.1; rw [h1, neg_one_mul] at hx0
        have ha1_pos : 0 < a1 := by linarith only [not_le.mp h]
        have hp : 0 ≤ a1 * y 2 := by nlinarith only [ha1_pos, hy2]
        rw [abs_of_pos ha1_pos]; nlinarith only [hx0, hp]
    have ht1 : y 1 * x 1 ≤ -(59 : ℝ) / 100 * |y 1| := by
      rw [hy1_eq, abs_mul, abs_of_pos hy2]
      by_cases h : 0 ≤ -a2
      · have h2 : (cornerSign idx).2 = 1 := by rw [hs2, if_pos h]
        have hx1 := hloc.2; rw [h2, one_mul] at hx1
        have ha2_le : a2 ≤ 0 := by linarith only [h]
        have hp : 0 ≤ (-a2) * y 2 := by nlinarith only [ha2_le, hy2]
        rw [abs_of_nonpos ha2_le]; nlinarith only [hx1, hp]
      · have h2 : (cornerSign idx).2 = -1 := by rw [hs2, if_neg h]
        have hx1 := hloc.2; rw [h2, neg_one_mul] at hx1
        have ha2_pos : 0 < a2 := by linarith only [not_le.mp h]
        have hp : 0 ≤ a2 * y 2 := by nlinarith only [ha2_pos, hy2]
        rw [abs_of_pos ha2_pos]; nlinarith only [hx1, hp]
    rw [abs_of_pos hy2] at hl1
    have hy2x2 : y 2 * x 2 ≤ y 2 := by nlinarith only [hy2, hx2_le]
    have hcomb : (139 : ℝ) / 100 * (|y 0| + |y 1|) ≤ (1 : ℝ) / 5 * y 2 := by
      linarith only [hl1, hxy, hy2x2, ht0, ht1]
    rw [hy0_eq, hy1_eq, abs_mul, abs_mul, abs_of_pos hy2] at hcomb
    nlinarith only [hcomb, hy2]
  -- Construct `c_hi` and `c_lo` from the upper/lower active hyperplanes!
  let n : R3 := mk3 a1 a2 1
  have hupper_hit : ∀ i : Fin 4, ∀ y ∈ tp i,
      (∀ z ∈ K, inner ℝ n z ≤ inner ℝ n (px i y)) := by
    intro i y hy z hz
    have hy_t := (Finset.mem_filter.mp hy).1
    have hy2 := (Finset.mem_filter.mp hy).2
    have hact := (hpx i y hy_t).2
    have hle : inner ℝ y z ≤ inner ℝ y (px i y) := by rw [hact.2]; exact hact.1 z hz
    have hsl := hall_upper i y hy
    have h0' : y 0 = a1 * y 2 := by have := congrArg Prod.fst hsl; dsimp only at this; field_simp [hy2.ne'] at this; linarith
    have h1' : y 1 = a2 * y 2 := by have := congrArg Prod.snd hsl; dsimp only at this; field_simp [hy2.ne'] at this; linarith
    have hy_eq : ∀ v : R3, inner ℝ y v = y 2 * inner ℝ n v := fun v => by
      rw [inner_eq_sum3, inner_eq_sum3]; simp only [n, mk3_0, mk3_1, mk3_2, h0', h1']; ring
    rw [hy_eq z, hy_eq (px i y)] at hle; nlinarith
  have hlower_hit : ∀ i : Fin 4, ∀ y ∈ tm i,
      (∀ z ∈ K, inner ℝ n (px i y) ≤ inner ℝ n z) := by
    intro i y hy z hz
    have hy_t := (Finset.mem_filter.mp hy).1
    have hy2 := (Finset.mem_filter.mp hy).2
    have hact := (hpx i y hy_t).2
    have hle : inner ℝ y z ≤ inner ℝ y (px i y) := by rw [hact.2]; exact hact.1 z hz
    have hsl := hall_lower i y hy
    have h0' : y 0 = a1 * y 2 := by
      have := congrArg Prod.fst hsl; dsimp only at this
      rw [hb_eq.1] at this
      have hne : -y 2 ≠ 0 := by linarith
      have hmul := (div_eq_iff hne).mp this
      linarith
    have h1' : y 1 = a2 * y 2 := by
      have := congrArg Prod.snd hsl; dsimp only at this
      rw [hb_eq.2] at this
      have hne : -y 2 ≠ 0 := by linarith
      have hmul := (div_eq_iff hne).mp this
      linarith
    have hy_eq : ∀ v : R3, inner ℝ y v = y 2 * inner ℝ n v := fun v => by
      rw [inner_eq_sum3, inner_eq_sum3]; simp only [n, mk3_0, mk3_1, mk3_2, h0', h1']; ring
    rw [hy_eq z, hy_eq (px i y)] at hle; nlinarith
  let c_hi : ℝ := inner ℝ n (px 0 (yp_min 0))
  let c_lo : ℝ := inner ℝ n (px 0 (ym_min 0))
  refine ⟨a1, a2, c_lo, c_hi, hslopeb, ?_, ?_⟩
  · intro x hx
    exact ⟨hlower_hit 0 (ym_min 0) (hym_mem 0) x hx, hupper_hit 0 (yp_min 0) (hyp_mem 0) x hx⟩
  · intro i
    have hxp_res := (hpx i (yp_min i) (Finset.mem_filter.mp (hyp_mem i)).1).1
    have hxm_res := (hpx i (ym_min i) (Finset.mem_filter.mp (hym_mem i)).1).1
    have hxpK : px i (yp_min i) ∈ K := (hK.1.isClosed.frontier_eq ▸ hxp_res.1).1
    have hxmK : px i (ym_min i) ∈ K := (hK.1.isClosed.frontier_eq ▸ hxm_res.1).1
    have hx0pK : px 0 (yp_min 0) ∈ K := (hK.1.isClosed.frontier_eq ▸ (hpx 0 (yp_min 0) (Finset.mem_filter.mp (hyp_mem 0)).1).1.1).1
    have hx0mK : px 0 (ym_min 0) ∈ K := (hK.1.isClosed.frontier_eq ▸ (hpx 0 (ym_min 0) (Finset.mem_filter.mp (hym_mem 0)).1).1.1).1
    refine ⟨⟨px i (yp_min i), hxp_res, le_antisymm
        (hupper_hit 0 (yp_min 0) (hyp_mem 0) _ hxpK)
        (hupper_hit i (yp_min i) (hyp_mem i) _ hx0pK)⟩,
      ⟨px i (ym_min i), hxm_res, le_antisymm
        (hlower_hit i (ym_min i) (hym_mem i) _ hx0mK)
        (hlower_hit 0 (ym_min 0) (hym_mem 0) _ hxmK)⟩⟩

/-! ### Part 3: Sharp Non-Double-Counted Missing-Corner Contraction (`γ = 97759/101150 < 1`) -/

private lemma nearId_row_det_ne_zero {a01 a02 a10 a12 a20 a21 : ℝ}
    (ha0 : |a01| + |a02| ≤ (20 : ℝ) / 139)
    (ha1 : |a10| + |a12| ≤ (20 : ℝ) / 139)
    (ha2 : |a20| + |a21| ≤ (20 : ℝ) / 139) :
    Function.Injective (fun x : R3 =>
      mk3 (x 0 + a01 * x 1 + a02 * x 2) (a10 * x 0 + x 1 + a12 * x 2) (a20 * x 0 + a21 * x 1 + x 2)) := by
  intro x y hxy
  have h0 : (x 0 - y 0) + a01 * (x 1 - y 1) + a02 * (x 2 - y 2) = 0 := by
    have := congrArg (fun v : R3 => v 0) hxy; simp only [mk3_0] at this; linarith
  have h1 : a10 * (x 0 - y 0) + (x 1 - y 1) + a12 * (x 2 - y 2) = 0 := by
    have := congrArg (fun v : R3 => v 1) hxy; simp only [mk3_1] at this; linarith
  have h2 : a20 * (x 0 - y 0) + a21 * (x 1 - y 1) + (x 2 - y 2) = 0 := by
    have := congrArg (fun v : R3 => v 2) hxy; simp only [mk3_2] at this; linarith
  let d0 := |x 0 - y 0|; let d1 := |x 1 - y 1|; let d2 := |x 2 - y 2|
  let M := max d0 (max d1 d2)
  have hd0 : d0 ≤ ((20 : ℝ) / 139) * M := by
    have heq : x 0 - y 0 = -(a01 * (x 1 - y 1) + a02 * (x 2 - y 2)) := by linarith
    calc d0 = |a01 * (x 1 - y 1) + a02 * (x 2 - y 2)| := by dsimp only [d0]; rw [heq, abs_neg]
      _ ≤ |a01| * d1 + |a02| * d2 := (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
      _ ≤ |a01| * M + |a02| * M := add_le_add
          (mul_le_mul_of_nonneg_left (le_max_of_le_right (le_max_left _ _)) (abs_nonneg _))
          (mul_le_mul_of_nonneg_left (le_max_of_le_right (le_max_right _ _)) (abs_nonneg _))
      _ = (|a01| + |a02|) * M := by ring
      _ ≤ ((20 : ℝ) / 139) * M := mul_le_mul_of_nonneg_right ha0 (le_max_of_le_left (abs_nonneg _))
  have hd1 : d1 ≤ ((20 : ℝ) / 139) * M := by
    have heq : x 1 - y 1 = -(a10 * (x 0 - y 0) + a12 * (x 2 - y 2)) := by linarith
    calc d1 = |a10 * (x 0 - y 0) + a12 * (x 2 - y 2)| := by dsimp only [d1]; rw [heq, abs_neg]
      _ ≤ |a10| * d0 + |a12| * d2 := (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
      _ ≤ |a10| * M + |a12| * M := add_le_add
          (mul_le_mul_of_nonneg_left (le_max_left _ _) (abs_nonneg _))
          (mul_le_mul_of_nonneg_left (le_max_of_le_right (le_max_right _ _)) (abs_nonneg _))
      _ = (|a10| + |a12|) * M := by ring
      _ ≤ ((20 : ℝ) / 139) * M := mul_le_mul_of_nonneg_right ha1 (le_max_of_le_left (abs_nonneg _))
  have hd2 : d2 ≤ ((20 : ℝ) / 139) * M := by
    have heq : x 2 - y 2 = -(a20 * (x 0 - y 0) + a21 * (x 1 - y 1)) := by linarith
    calc d2 = |a20 * (x 0 - y 0) + a21 * (x 1 - y 1)| := by dsimp only [d2]; rw [heq, abs_neg]
      _ ≤ |a20| * d0 + |a21| * d1 := (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
      _ ≤ |a20| * M + |a21| * M := add_le_add
          (mul_le_mul_of_nonneg_left (le_max_left _ _) (abs_nonneg _))
          (mul_le_mul_of_nonneg_left (le_max_of_le_right (le_max_left _ _)) (abs_nonneg _))
      _ = (|a20| + |a21|) * M := by ring
      _ ≤ ((20 : ℝ) / 139) * M := mul_le_mul_of_nonneg_right ha2 (le_max_of_le_left (abs_nonneg _))
  have hMle : M ≤ ((20 : ℝ) / 139) * M := max_le hd0 (max_le hd1 hd2)
  have hM0 : M = 0 := le_antisymm (by linarith) (le_max_of_le_left (abs_nonneg _))
  ext i; fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue]
    have : |x 0 - y 0| = 0 := le_antisymm (hM0 ▸ le_max_left _ _) (abs_nonneg _)
    linarith [abs_eq_zero.mp this]
  · simp only [Fin.mk_one, Fin.isValue]
    have : |x 1 - y 1| = 0 := le_antisymm (hM0 ▸ le_max_of_le_right (le_max_left _ _)) (abs_nonneg _)
    linarith [abs_eq_zero.mp this]
  · simp only [Fin.reduceFinMk, Fin.isValue]
    have : |x 2 - y 2| = 0 := le_antisymm (hM0 ▸ le_max_of_le_right (le_max_right _ _)) (abs_nonneg _)
    linarith [abs_eq_zero.mp this]

def nearIdRowEquiv {a01 a02 a10 a12 a20 a21 : ℝ}
    (ha0 : |a01| + |a02| ≤ (20 : ℝ) / 139)
    (ha1 : |a10| + |a12| ≤ (20 : ℝ) / 139)
    (ha2 : |a20| + |a21| ≤ (20 : ℝ) / 139) : R3 ≃L[ℝ] R3 :=
  let L : R3 →ₗ[ℝ] R3 :=
    { toFun := fun x => mk3 (x 0 + a01 * x 1 + a02 * x 2) (a10 * x 0 + x 1 + a12 * x 2) (a20 * x 0 + a21 * x 1 + x 2)
      map_add' := fun x y => by ext i; fin_cases i <;> simp [mk3] <;> ring
      map_smul' := fun r x => by ext i; fin_cases i <;> simp [mk3] <;> ring }
  let hinj : Function.Injective L := nearId_row_det_ne_zero ha0 ha1 ha2
  LinearEquiv.toContinuousLinearEquiv (LinearEquiv.ofBijective L ⟨hinj, LinearMap.surjective_of_injective hinj⟩)

/-- **Core Non-Double-Counted Basis Contraction Lemma**:
Given `y = β0 • n0 + β1 • n1 + β2 • n2` where `n0 = (1, b01, b02)`, `n1 = (b10, 1, b12)`,
`n2 = (b20, b21, 1)` have off-diagonal `ℓ₁` sums `≤ 20/139`, and `y ∈ activeFace K q` with
`q ∈ [59/100, 1]³` and `(13/50) * y j ≥ ∑_{k ≠ j} y k`, the `j`-th coefficient strictly dominates:
`β j > 0` and `∑_{k ≠ j} |β k| ≤ (97759 / 101150) * β j`. -/
private lemma basis_contraction_3d {y : R3}
    {b01 b02 b10 b12 b20 b21 β0 β1 β2 : ℝ}
    (hb0 : |b01| + |b02| ≤ (20 : ℝ) / 139)
    (hb1 : |b10| + |b12| ≤ (20 : ℝ) / 139)
    (hb2 : |b20| + |b21| ≤ (20 : ℝ) / 139)
    (hy0 : y 0 = β0 + β1 * b10 + β2 * b20)
    (hy1 : y 1 = β0 * b01 + β1 + β2 * b21)
    (hy2 : y 2 = β0 * b02 + β1 * b12 + β2)
    (hdom : 0 < y 0 ∧ |y 0| + |y 1| + |y 2| ≤ (1431 : ℝ) / 850 * y 0) :
    0 < β0 ∧ |β1| + |β2| ≤ (97759 : ℝ) / 101150 * β0 := by
  have hy0_pos : 0 < y 0 := hdom.1
  have hkap : |y 1| + |y 2| ≤ (581 : ℝ) / 850 * y 0 := by
    have := hdom.2; rw [abs_of_pos hy0_pos] at this; linarith
  -- Non-double-counted lower bound on `|y 1| + |y 2|`:
  have h1 : |β1| - |β0| * |b01| - |β2| * |b21| ≤ |y 1| := by
    have htri := abs_add_le (y 1) (-(β0 * b01 + β2 * b21))
    have heq : y 1 + -(β0 * b01 + β2 * b21) = β1 := by linarith
    rw [heq, abs_neg] at htri
    have h2 := abs_add_le (β0 * b01) (β2 * b21)
    rw [abs_mul, abs_mul] at h2; linarith
  have h2 : |β2| - |β0| * |b02| - |β1| * |b12| ≤ |y 2| := by
    have htri := abs_add_le (y 2) (-(β0 * b02 + β1 * b12))
    have heq : y 2 + -(β0 * b02 + β1 * b12) = β2 := by linarith
    rw [heq, abs_neg] at htri
    have h2' := abs_add_le (β0 * b02) (β1 * b12)
    rw [abs_mul, abs_mul] at h2'; linarith
  -- Bound `|y 0 - β0| ≤ |β1| * |b10| + |β2| * |b20|`:
  have hA : |y 0 - β0| ≤ |β1| * |b10| + |β2| * |b20| := by
    have heq : y 0 - β0 = β1 * b10 + β2 * b20 := by linarith
    rw [heq]; exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
  -- Sum `h1 + h2 + hA` and use `|b10| + |b12| ≤ 20/139`, `|b20| + |b21| ≤ 20/139`, `|b01| + |b02| ≤ 20/139`!
  have hsum : (119 : ℝ) / 139 * (|β1| + |β2|) + |y 0 - β0| ≤
      |y 1| + |y 2| + (20 : ℝ) / 139 * |β0| := by
    have c0 : |β0| * (|b01| + |b02|) ≤ |β0| * ((20 : ℝ) / 139) :=
      mul_le_mul_of_nonneg_left hb0 (abs_nonneg _)
    have c1 : |β1| * (|b10| + |b12|) ≤ |β1| * ((20 : ℝ) / 139) :=
      mul_le_mul_of_nonneg_left hb1 (abs_nonneg _)
    have c2 : |β2| * (|b20| + |b21|) ≤ |β2| * ((20 : ℝ) / 139) :=
      mul_le_mul_of_nonneg_left hb2 (abs_nonneg _)
    linarith
  -- Miracle 1-line `κ`-identity: since `0 ≤ 581/850 ≤ 1`, `(581/850) * y 0 - |y 0 - β0| ≤ (581/850) * β0`!
  have hmir : (581 : ℝ) / 850 * y 0 - |y 0 - β0| ≤ (581 : ℝ) / 850 * β0 := by
    have hle1 : y 0 - β0 ≤ |y 0 - β0| := le_abs_self _
    have hle2 : -(y 0 - β0) ≤ |y 0 - β0| := neg_le_abs _
    linarith
  have hmain : (119 : ℝ) / 139 * (|β1| + |β2|) ≤ (581 : ℝ) / 850 * β0 + (20 : ℝ) / 139 * |β0| := by
    linarith
  have hβ0_pos : 0 < β0 := by
    by_contra hle; push Not at hle
    have habs : |β0| = -β0 := abs_of_nonpos hle
    have hdiff : y 0 - β0 ≤ |y 0 - β0| := le_abs_self _
    -- Even when `β0 = 0`, `|y 0 - β0| = y 0`, giving `(581/850) y 0 - y 0 = -(269/850) y 0 < 0`!
    have hstrict : (119 : ℝ) / 139 * (|β1| + |β2|) ≤ (581 : ℝ) / 850 * y 0 - (y 0 - β0) + (20 : ℝ) / 139 * (-β0) := by
      rw [habs] at hsum; linarith
    have : 0 ≤ |β1| + |β2| := add_nonneg (abs_nonneg _) (abs_nonneg _)
    linarith
  rw [abs_of_pos hβ0_pos] at hmain
  exact ⟨hβ0_pos, by linarith⟩

/-- Helper: any `y ∈ activeFace K q` with `q ∈ [59/100, 1]³`, `(4/5) • Q₃ ⊆ K`, and
`(13/50) * y 0 ≥ y 1 + y 2` satisfies `0 < y 0` and `‖y‖₁ ≤ (1431/850) * y 0`. -/
private lemma active_cone_dom {K : Set R3}
    (h_inner : (fun z : R3 => ((4 : ℝ) / 5) • z) '' unitCube ⊆ K)
    (h_outer : K ⊆ unitCube)
    {q y : R3} (hqK : q ∈ K) (hy : y ∈ activeFace K q)
    (hq_lb : (59 : ℝ) / 100 ≤ q 0 ∧ (59 : ℝ) / 100 ≤ q 1 ∧ (59 : ℝ) / 100 ≤ q 2)
    (hcone : y 1 + y 2 ≤ (13 : ℝ) / 50 * y 0) :
    0 < y 0 ∧ |y 0| + |y 1| + |y 2| ≤ (1431 : ℝ) / 850 * y 0 := by
  have hl1 := polar_l1_bound h_inner hy.1
  have hxy : y 0 * q 0 + y 1 * q 1 + y 2 * q 2 = 1 := by rw [← inner_eq_sum3]; exact hy.2
  have hq_cube := (mem_unitCube_iff q).mp (h_outer hqK)
  have d0 := pos_neg_decomp (y 0); have d1 := pos_neg_decomp (y 1); have d2 := pos_neg_decomp (y 2)
  have hterm : ∀ (r t : ℝ), (59 : ℝ) / 100 ≤ t → t ≤ 1 →
      r * t ≤ max r 0 - (59 : ℝ) / 100 * max (-r) 0 := fun r t ht1 ht2 => by
    rcases le_total 0 r with hr | hr
    · rw [max_eq_left hr, max_eq_right (by linarith)]; nlinarith
    · rw [max_eq_right hr, max_eq_left (by linarith)]; nlinarith
  have b0 := hterm (y 0) (q 0) hq_lb.1 (abs_le.mp hq_cube.1).2
  have b1 := hterm (y 1) (q 1) hq_lb.2.1 (abs_le.mp hq_cube.2.1).2
  have b2 := hterm (y 2) (q 2) hq_lb.2.2 (abs_le.mp hq_cube.2.2).2
  let P := max (y 0) 0 + max (y 1) 0 + max (y 2) 0
  let N := max (-(y 0)) 0 + max (-(y 1)) 0 + max (-(y 2)) 0
  have hPN_sum : |y 0| + |y 1| + |y 2| = P + N := by dsimp only [P, N]; linarith [d0.1, d1.1, d2.1]
  have hPN_diff : y 0 + y 1 + y 2 = P - N := by dsimp only [P, N]; linarith [d0.2.1, d1.2.1, d2.2.1]
  have hP_pos : 0 < P := by dsimp only [P]; linarith [d0.2.2.2, d1.2.2.2, d2.2.2.2]
  have hN_le : N ≤ (20 : ℝ) / 139 * P := by dsimp only [P, N] at *; linarith
  have hy0_ge : (850 : ℝ) / 1251 * P ≤ y 0 := by linarith
  exact ⟨by linarith, by rw [hPN_sum]; linarith⟩

/-- **Step 3 (Missing-Corner Contraction at the `(+1, +1, +1)` Corner)**:
Under `(4/5) • Q₃ ⊆ K ⊆ Q₃` and `|b_ij| + |b_ik| ≤ 20/139`, the three slab-hitting points
`q0, q1, q2 ∈ K ∩ [59/100, 1]³` with unilluminated cone normals all meet at the corner
`⟨n0, q0⟩ = d0, ⟨n1, q0⟩ = d1, ⟨n2, q0⟩ = d2`. -/
lemma missing_corner_contraction {K : Set R3}
    (h_inner : (fun z : R3 => ((4 : ℝ) / 5) • z) '' unitCube ⊆ K)
    (h_outer : K ⊆ unitCube)
    {b01 b02 b10 b12 b20 b21 d0 d1 d2 : ℝ}
    (hb0 : |b01| + |b02| ≤ (20 : ℝ) / 139)
    (hb1 : |b10| + |b12| ≤ (20 : ℝ) / 139)
    (hb2 : |b20| + |b21| ≤ (20 : ℝ) / 139)
    (hK0 : ∀ z ∈ K, inner ℝ (mk3 1 b01 b02) z ≤ d0)
    (hK1 : ∀ z ∈ K, inner ℝ (mk3 b10 1 b12) z ≤ d1)
    (hK2 : ∀ z ∈ K, inner ℝ (mk3 b20 b21 1) z ≤ d2)
    {q0 q1 q2 : R3} (hq0K : q0 ∈ K) (hq1K : q1 ∈ K) (hq2K : q2 ∈ K)
    (hq0_lb : (59 : ℝ) / 100 ≤ q0 0 ∧ (59 : ℝ) / 100 ≤ q0 1 ∧ (59 : ℝ) / 100 ≤ q0 2)
    (hq1_lb : (59 : ℝ) / 100 ≤ q1 0 ∧ (59 : ℝ) / 100 ≤ q1 1 ∧ (59 : ℝ) / 100 ≤ q1 2)
    (hq2_lb : (59 : ℝ) / 100 ≤ q2 0 ∧ (59 : ℝ) / 100 ≤ q2 1 ∧ (59 : ℝ) / 100 ≤ q2 2)
    (hq0_hit : inner ℝ (mk3 1 b01 b02) q0 = d0)
    (hq1_hit : inner ℝ (mk3 b10 1 b12) q1 = d1)
    (hq2_hit : inner ℝ (mk3 b20 b21 1) q2 = d2)
    (hf01 : ∃ y ∈ activeFace K q0, (13 : ℝ) / 50 * y 1 ≥ y 0 + y 2)
    (hf02 : ∃ y ∈ activeFace K q0, (13 : ℝ) / 50 * y 2 ≥ y 0 + y 1)
    (hf10 : ∃ y ∈ activeFace K q1, (13 : ℝ) / 50 * y 0 ≥ y 1 + y 2)
    (hf12 : ∃ y ∈ activeFace K q1, (13 : ℝ) / 50 * y 2 ≥ y 0 + y 1)
    (hf20 : ∃ y ∈ activeFace K q2, (13 : ℝ) / 50 * y 0 ≥ y 1 + y 2)
    (hf21 : ∃ y ∈ activeFace K q2, (13 : ℝ) / 50 * y 1 ≥ y 0 + y 2) :
    inner ℝ (mk3 1 b01 b02) q0 = d0 ∧ inner ℝ (mk3 b10 1 b12) q0 = d1 ∧ inner ℝ (mk3 b20 b21 1) q0 = d2 := by
  let n0 := mk3 1 b01 b02; let n1 := mk3 b10 1 b12; let n2 := mk3 b20 b21 1
  -- Express any `y : R3` in the basis `{n0, n1, n2}` using `nearIdRowEquiv` on the transpose!
  have hT0 : |b10| + |b20| ≤ 1 := by linarith [abs_nonneg b12, abs_nonneg b21]
  have hT_inj : Function.Injective (fun β : R3 => β 0 • n0 + β 1 • n1 + β 2 • n2) := by
    intro u v huv
    have hsum : ∀ x : R3, u 0 * inner ℝ n0 x + u 1 * inner ℝ n1 x + u 2 * inner ℝ n2 x =
        v 0 * inner ℝ n0 x + v 1 * inner ℝ n1 x + v 2 * inner ℝ n2 x := fun x => by
      have := congrArg (fun z : R3 => inner ℝ z x) huv
      simpa only [inner_add_left, real_inner_smul_left] using this
    let N_eq := nearIdRowEquiv hb0 hb1 hb2
    have hN_apply : ∀ x : R3, N_eq x = mk3 (inner ℝ n0 x) (inner ℝ n1 x) (inner ℝ n2 x) := fun x => by
      ext k; fin_cases k <;> simp [N_eq, nearIdRowEquiv, inner_eq_sum3, n0, n1, n2, mk3]
    have hdot : ∀ w : R3, u 0 * w 0 + u 1 * w 1 + u 2 * w 2 = v 0 * w 0 + v 1 * w 1 + v 2 * w 2 := fun w => by
      have := hsum (N_eq.symm w)
      have h0' : inner ℝ n0 (N_eq.symm w) = w 0 := by
        have h := congrArg (fun z : R3 => z 0) (hN_apply (N_eq.symm w)); rw [N_eq.apply_symm_apply] at h; exact h.symm
      have h1' : inner ℝ n1 (N_eq.symm w) = w 1 := by
        have h := congrArg (fun z : R3 => z 1) (hN_apply (N_eq.symm w)); rw [N_eq.apply_symm_apply] at h; exact h.symm
      have h2' : inner ℝ n2 (N_eq.symm w) = w 2 := by
        have h := congrArg (fun z : R3 => z 2) (hN_apply (N_eq.symm w)); rw [N_eq.apply_symm_apply] at h; exact h.symm
      rw [h0', h1', h2'] at this; exact this
    ext k; fin_cases k
    · simpa using hdot (mk3 1 0 0)
    · simpa using hdot (mk3 0 1 0)
    · simpa using hdot (mk3 0 0 1)
  let Bmap : R3 →ₗ[ℝ] R3 :=
    { toFun := fun β => β 0 • n0 + β 1 • n1 + β 2 • n2
      map_add' := fun a b => by simp only [PiLp.add_apply, add_smul]; abel
      map_smul' := fun r a => by simp only [RingHom.id_apply, PiLp.smul_apply, smul_eq_mul, smul_add, smul_smul] }
  have hB_surj : Function.Surjective Bmap := LinearMap.surjective_of_injective hT_inj
  -- Slack variables `s_k(q) = d_k - ⟨n_k, q⟩ ≥ 0` on `K`, and their max `M ≥ 0`!
  let s0 : R3 → ℝ := fun q => d0 - inner ℝ n0 q
  let s1 : R3 → ℝ := fun q => d1 - inner ℝ n1 q
  let s2 : R3 → ℝ := fun q => d2 - inner ℝ n2 q
  have hs_nn : ∀ q ∈ K, 0 ≤ s0 q ∧ 0 ≤ s1 q ∧ 0 ≤ s2 q := fun q hq =>
    ⟨sub_nonneg.mpr (hK0 q hq), sub_nonneg.mpr (hK1 q hq), sub_nonneg.mpr (hK2 q hq)⟩
  let M : ℝ := max (max (s1 q0) (s2 q0)) (max (max (s0 q1) (s2 q1)) (max (s0 q2) (s1 q2)))
  have hM_nn : 0 ≤ M := le_max_of_le_left (le_max_of_le_left (hs_nn q0 hq0K).2.1)
  have hB_in : ∀ (β z : R3),
      inner ℝ (Bmap β) z = β 0 * inner ℝ n0 z + β 1 * inner ℝ n1 z + β 2 * inner ℝ n2 z := fun β z => by
    change inner ℝ (β 0 • n0 + β 1 • n1 + β 2 • n2) z = _
    rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left]
  -- Clean direct contraction helper for index `0` (and cyclically for `1, 2`):
  have hstep_slack : ∀ {q : R3} (hqK : q ∈ K)
      (hq_lb : (59 : ℝ) / 100 ≤ q 0 ∧ (59 : ℝ) / 100 ≤ q 1 ∧ (59 : ℝ) / 100 ≤ q 2)
      (hqs0 : s0 q ≤ M) (hqs1 : s1 q ≤ M) (hqs2 : s2 q ≤ M),
      ((∃ y ∈ activeFace K q, (13 : ℝ) / 50 * y 0 ≥ y 1 + y 2) → s0 q ≤ (97759 : ℝ) / 101150 * M) ∧
      ((∃ y ∈ activeFace K q, (13 : ℝ) / 50 * y 1 ≥ y 0 + y 2) → s1 q ≤ (97759 : ℝ) / 101150 * M) ∧
      ((∃ y ∈ activeFace K q, (13 : ℝ) / 50 * y 2 ≥ y 0 + y 1) → s2 q ≤ (97759 : ℝ) / 101150 * M) := by
    intro q hqK hq_lb hqs0 hqs1 hqs2
    have hq_nn := hs_nn q hqK
    have hdiff_le : ∀ {a b : ℝ}, 0 ≤ a → a ≤ M → 0 ≤ b → b ≤ M → |a - b| ≤ M := fun ha haM hb hbM => by
      rw [abs_le]; constructor <;> linarith
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨y, hy, hcone⟩
      obtain ⟨β, hβ⟩ := hB_surj y
      have hdom := active_cone_dom h_inner h_outer hqK hy hq_lb (by linarith)
      have hy0 : y 0 = β 0 + β 1 * b10 + β 2 * b20 := by
        have := congrArg (fun v : R3 => v 0) hβ.symm; simp [Bmap, n0, n1, n2, mk3] at this; linarith
      have hy1 : y 1 = β 0 * b01 + β 1 + β 2 * b21 := by
        have := congrArg (fun v : R3 => v 1) hβ.symm; simp [Bmap, n0, n1, n2, mk3] at this; linarith
      have hy2 : y 2 = β 0 * b02 + β 1 * b12 + β 2 := by
        have := congrArg (fun v : R3 => v 2) hβ.symm; simp [Bmap, n0, n1, n2, mk3] at this; linarith
      obtain ⟨hβ0_pos, hβ_ratio⟩ := basis_contraction_3d hb0 hb1 hb2 hy0 hy1 hy2 hdom
      have hact : inner ℝ y q0 ≤ inner ℝ y q := by rw [hy.2]; exact hy.1 q0 hq0K
      rw [← hβ, hB_in β q0, hB_in β q] at hact
      have hsub : β 0 * s0 q + β 1 * (s1 q - s1 q0) + β 2 * (s2 q - s2 q0) ≤ 0 := by
        have hid : β 0 * s0 q + β 1 * (s1 q - s1 q0) + β 2 * (s2 q - s2 q0) =
            (β 0 * inner ℝ n0 q0 + β 1 * inner ℝ n1 q0 + β 2 * inner ℝ n2 q0) -
            (β 0 * inner ℝ n0 q + β 1 * inner ℝ n1 q + β 2 * inner ℝ n2 q) := by
          dsimp only [s0, s1, s2]; rw [show inner ℝ n0 q0 = d0 from hq0_hit]; ring
        linarith only [hact, hid]
      have hd1 : |s1 q - s1 q0| ≤ M := hdiff_le hq_nn.2.1 hqs1 (hs_nn q0 hq0K).2.1 (le_max_of_le_left (le_max_left _ _))
      have hd2 : |s2 q - s2 q0| ≤ M := hdiff_le hq_nn.2.2 hqs2 (hs_nn q0 hq0K).2.2 (le_max_of_le_left (le_max_right _ _))
      have ht1 : -(β 1 * (s1 q - s1 q0)) ≤ |β 1| * M := by
        calc -(β 1 * (s1 q - s1 q0)) ≤ |β 1 * (s1 q - s1 q0)| := neg_le_abs _
          _ = |β 1| * |s1 q - s1 q0| := abs_mul _ _
          _ ≤ |β 1| * M := mul_le_mul_of_nonneg_left hd1 (abs_nonneg _)
      have ht2 : -(β 2 * (s2 q - s2 q0)) ≤ |β 2| * M := by
        calc -(β 2 * (s2 q - s2 q0)) ≤ |β 2 * (s2 q - s2 q0)| := neg_le_abs _
          _ = |β 2| * |s2 q - s2 q0| := abs_mul _ _
          _ ≤ |β 2| * M := mul_le_mul_of_nonneg_left hd2 (abs_nonneg _)
      have hprod : β 0 * s0 q ≤ ((97759 : ℝ) / 101150 * β 0) * M := by
        calc β 0 * s0 q ≤ (|β 1| + |β 2|) * M := by linarith only [hsub, ht1, ht2]
          _ ≤ ((97759 : ℝ) / 101150 * β 0) * M := mul_le_mul_of_nonneg_right hβ_ratio hM_nn
      nlinarith only [hβ0_pos, hprod]
    · rintro ⟨y, hy, hcone⟩
      obtain ⟨β, hβ⟩ := hB_surj y
      let C := cyclicShiftEquiv
      have hC_cube : C '' unitCube = unitCube := cyclicShift_image_unitCube
      have hC_in : (fun z : R3 => ((4 : ℝ) / 5) • z) '' unitCube ⊆ C '' K := by
        rw [← linearEquiv_image_smul_unitCube hC_cube]; exact image_mono h_inner
      have hC_out : C '' K ⊆ unitCube := by rw [← hC_cube]; exact image_mono h_outer
      have hCy_act : C y ∈ activeFace (C '' K) (C q) := by
        have hin : ∀ u v : R3, inner ℝ (C u) (C v) = inner ℝ u v := fun u v => by
          rw [inner_eq_sum3, inner_eq_sum3]; simp [C, cyclicShiftEquiv, mk3]; ring
        refine ⟨fun z hz => ?_, ?_⟩
        · rcases hz with ⟨w, hw, rfl⟩; rw [hin]; exact hy.1 w hw
        · rw [hin]; exact hy.2
      have hdom := active_cone_dom hC_in hC_out (mem_image_of_mem C hqK) hCy_act
        ⟨hq_lb.2.1, hq_lb.2.2, hq_lb.1⟩ (by change y 2 + y 0 ≤ (13 : ℝ) / 50 * y 1; linarith)
      have hy0' : (C y) 0 = β 1 + β 2 * b21 + β 0 * b01 := by
        have := congrArg (fun v : R3 => v 1) hβ.symm; simp [C, cyclicShiftEquiv, Bmap, n0, n1, n2, mk3] at this ⊢; linarith
      have hy1' : (C y) 1 = β 1 * b12 + β 2 + β 0 * b02 := by
        have := congrArg (fun v : R3 => v 2) hβ.symm; simp [C, cyclicShiftEquiv, Bmap, n0, n1, n2, mk3] at this ⊢; linarith
      have hy2' : (C y) 2 = β 1 * b10 + β 2 * b20 + β 0 := by
        have := congrArg (fun v : R3 => v 0) hβ.symm; simp [C, cyclicShiftEquiv, Bmap, n0, n1, n2, mk3] at this ⊢; linarith
      obtain ⟨hβ1_pos, hβ_ratio⟩ := basis_contraction_3d (by linarith : |b12| + |b10| ≤ 20/139)
        (by linarith : |b21| + |b20| ≤ 20/139) (by linarith : |b01| + |b02| ≤ 20/139) hy0' hy1' hy2' hdom
      have hact : inner ℝ y q1 ≤ inner ℝ y q := by rw [hy.2]; exact hy.1 q1 hq1K
      rw [← hβ, hB_in β q1, hB_in β q] at hact
      have hsub : β 1 * s1 q + β 0 * (s0 q - s0 q1) + β 2 * (s2 q - s2 q1) ≤ 0 := by
        have hid : β 1 * s1 q + β 0 * (s0 q - s0 q1) + β 2 * (s2 q - s2 q1) =
            (β 0 * inner ℝ n0 q1 + β 1 * inner ℝ n1 q1 + β 2 * inner ℝ n2 q1) -
            (β 0 * inner ℝ n0 q + β 1 * inner ℝ n1 q + β 2 * inner ℝ n2 q) := by
          dsimp only [s0, s1, s2]; rw [show inner ℝ n1 q1 = d1 from hq1_hit]; ring
        linarith only [hact, hid]
      have hd0 : |s0 q - s0 q1| ≤ M := hdiff_le hq_nn.1 hqs0 (hs_nn q1 hq1K).1 (le_max_of_le_right (le_max_of_le_left (le_max_left _ _)))
      have hd2 : |s2 q - s2 q1| ≤ M := hdiff_le hq_nn.2.2 hqs2 (hs_nn q1 hq1K).2.2 (le_max_of_le_right (le_max_of_le_left (le_max_right _ _)))
      have ht0 : -(β 0 * (s0 q - s0 q1)) ≤ |β 0| * M := by
        calc -(β 0 * (s0 q - s0 q1)) ≤ |β 0 * (s0 q - s0 q1)| := neg_le_abs _
          _ = |β 0| * |s0 q - s0 q1| := abs_mul _ _
          _ ≤ |β 0| * M := mul_le_mul_of_nonneg_left hd0 (abs_nonneg _)
      have ht2 : -(β 2 * (s2 q - s2 q1)) ≤ |β 2| * M := by
        calc -(β 2 * (s2 q - s2 q1)) ≤ |β 2 * (s2 q - s2 q1)| := neg_le_abs _
          _ = |β 2| * |s2 q - s2 q1| := abs_mul _ _
          _ ≤ |β 2| * M := mul_le_mul_of_nonneg_left hd2 (abs_nonneg _)
      have hprod : β 1 * s1 q ≤ ((97759 : ℝ) / 101150 * β 1) * M := by
        calc β 1 * s1 q ≤ (|β 2| + |β 0|) * M := by linarith only [hsub, ht0, ht2]
          _ ≤ ((97759 : ℝ) / 101150 * β 1) * M := mul_le_mul_of_nonneg_right hβ_ratio hM_nn
      nlinarith only [hβ1_pos, hprod]
    · rintro ⟨y, hy, hcone⟩
      obtain ⟨β, hβ⟩ := hB_surj y
      let C2 := cyclicShiftEquiv.trans cyclicShiftEquiv
      have hC2_cube : C2 '' unitCube = unitCube := by
        rw [show (⇑C2 : R3 → R3) = cyclicShiftEquiv ∘ cyclicShiftEquiv from rfl,
          Set.image_comp, cyclicShift_image_unitCube, cyclicShift_image_unitCube]
      have hC2_in : (fun z : R3 => ((4 : ℝ) / 5) • z) '' unitCube ⊆ C2 '' K := by
        rw [← linearEquiv_image_smul_unitCube hC2_cube]; exact image_mono h_inner
      have hC2_out : C2 '' K ⊆ unitCube := by rw [← hC2_cube]; exact image_mono h_outer
      have hC2y_act : C2 y ∈ activeFace (C2 '' K) (C2 q) := by
        have hin : ∀ u v : R3, inner ℝ (C2 u) (C2 v) = inner ℝ u v := fun u v => by
          rw [inner_eq_sum3, inner_eq_sum3]; simp [C2, cyclicShiftEquiv, mk3]; ring
        refine ⟨fun z hz => ?_, ?_⟩
        · rcases hz with ⟨w, hw, rfl⟩; rw [hin]; exact hy.1 w hw
        · rw [hin]; exact hy.2
      have hdom := active_cone_dom hC2_in hC2_out (mem_image_of_mem C2 hqK) hC2y_act
        ⟨hq_lb.2.2, hq_lb.1, hq_lb.2.1⟩ (by change y 0 + y 1 ≤ (13 : ℝ) / 50 * y 2; linarith)
      have hy0' : (C2 y) 0 = β 2 + β 0 * b02 + β 1 * b12 := by
        have := congrArg (fun v : R3 => v 2) hβ.symm; simp [C2, cyclicShiftEquiv, Bmap, n0, n1, n2, mk3] at this ⊢; linarith
      have hy1' : (C2 y) 1 = β 2 * b20 + β 0 + β 1 * b10 := by
        have := congrArg (fun v : R3 => v 0) hβ.symm; simp [C2, cyclicShiftEquiv, Bmap, n0, n1, n2, mk3] at this ⊢; linarith
      have hy2' : (C2 y) 2 = β 2 * b21 + β 0 * b01 + β 1 := by
        have := congrArg (fun v : R3 => v 1) hβ.symm; simp [C2, cyclicShiftEquiv, Bmap, n0, n1, n2, mk3] at this ⊢; linarith
      obtain ⟨hβ2_pos, hβ_ratio⟩ := basis_contraction_3d (by linarith : |b20| + |b21| ≤ 20/139)
        (by linarith : |b02| + |b01| ≤ 20/139) (by linarith : |b12| + |b10| ≤ 20/139) hy0' hy1' hy2' hdom
      have hact : inner ℝ y q2 ≤ inner ℝ y q := by rw [hy.2]; exact hy.1 q2 hq2K
      rw [← hβ, hB_in β q2, hB_in β q] at hact
      have hsub : β 2 * s2 q + β 0 * (s0 q - s0 q2) + β 1 * (s1 q - s1 q2) ≤ 0 := by
        have hid : β 2 * s2 q + β 0 * (s0 q - s0 q2) + β 1 * (s1 q - s1 q2) =
            (β 0 * inner ℝ n0 q2 + β 1 * inner ℝ n1 q2 + β 2 * inner ℝ n2 q2) -
            (β 0 * inner ℝ n0 q + β 1 * inner ℝ n1 q + β 2 * inner ℝ n2 q) := by
          dsimp only [s0, s1, s2]; rw [show inner ℝ n2 q2 = d2 from hq2_hit]; ring
        linarith only [hact, hid]
      have hd0 : |s0 q - s0 q2| ≤ M := hdiff_le hq_nn.1 hqs0 (hs_nn q2 hq2K).1 (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
      have hd1 : |s1 q - s1 q2| ≤ M := hdiff_le hq_nn.2.1 hqs1 (hs_nn q2 hq2K).2.1 (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))
      have ht0 : -(β 0 * (s0 q - s0 q2)) ≤ |β 0| * M := by
        calc -(β 0 * (s0 q - s0 q2)) ≤ |β 0 * (s0 q - s0 q2)| := neg_le_abs _
          _ = |β 0| * |s0 q - s0 q2| := abs_mul _ _
          _ ≤ |β 0| * M := mul_le_mul_of_nonneg_left hd0 (abs_nonneg _)
      have ht1 : -(β 1 * (s1 q - s1 q2)) ≤ |β 1| * M := by
        calc -(β 1 * (s1 q - s1 q2)) ≤ |β 1 * (s1 q - s1 q2)| := neg_le_abs _
          _ = |β 1| * |s1 q - s1 q2| := abs_mul _ _
          _ ≤ |β 1| * M := mul_le_mul_of_nonneg_left hd1 (abs_nonneg _)
      have hprod : β 2 * s2 q ≤ ((97759 : ℝ) / 101150 * β 2) * M := by
        calc β 2 * s2 q ≤ (|β 0| + |β 1|) * M := by linarith only [hsub, ht0, ht1]
          _ ≤ ((97759 : ℝ) / 101150 * β 2) * M := mul_le_mul_of_nonneg_right hβ_ratio hM_nn
      nlinarith only [hβ2_pos, hprod]
  have hq0_s0 : s0 q0 = 0 := by dsimp only [s0]; linarith [hq0_hit]
  have hq1_s1 : s1 q1 = 0 := by dsimp only [s1]; linarith [hq1_hit]
  have hq2_s2 : s2 q2 = 0 := by dsimp only [s2]; linarith [hq2_hit]
  have h0_res := hstep_slack hq0K hq0_lb (by linarith) (le_max_of_le_left (le_max_left _ _)) (le_max_of_le_left (le_max_right _ _))
  have h1_res := hstep_slack hq1K hq1_lb (le_max_of_le_right (le_max_of_le_left (le_max_left _ _))) (by linarith) (le_max_of_le_right (le_max_of_le_left (le_max_right _ _)))
  have h2_res := hstep_slack hq2K hq2_lb (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))) (le_max_of_le_right (le_max_of_le_right (le_max_right _ _))) (by linarith)
  have hM_le : M ≤ (97759 : ℝ) / 101150 * M :=
    max_le (max_le (h0_res.2.1 hf01) (h0_res.2.2 hf02))
      (max_le (max_le (h1_res.1 hf10) (h1_res.2.2 hf12)) (max_le (h2_res.1 hf20) (h2_res.2.1 hf21)))
  have hM0 : M = 0 := le_antisymm (by linarith) hM_nn
  have hs10 : s1 q0 = 0 := le_antisymm (hM0 ▸ le_max_of_le_left (le_max_left _ _)) (hs_nn q0 hq0K).2.1
  have hs20 : s2 q0 = 0 := le_antisymm (hM0 ▸ le_max_of_le_left (le_max_right _ _)) (hs_nn q0 hq0K).2.2
  dsimp only [s1, s2] at hs10 hs20
  exact ⟨hq0_hit, by linarith, by linarith⟩

/-! ### Part 4: Assembly of Theorems 1 & 2 (`(4/5) Q₃` and `(9/10) Q₃`) -/

lemma near_cube_corner_of_slabs {K : Set R3} (hK : IsConvexBody K)
    (h_inner : (fun z : R3 => ((4 : ℝ) / 5) • z) '' unitCube ⊆ K)
    (h_outer : K ⊆ unitCube)
    {a01 a02 a10 a12 a20 a21 c0_lo c0_hi c1_lo c1_hi c2_lo c2_hi : ℝ}
    (ha0 : |a01| + |a02| ≤ (20 : ℝ) / 139)
    (ha1 : |a10| + |a12| ≤ (20 : ℝ) / 139)
    (ha2 : |a20| + |a21| ≤ (20 : ℝ) / 139)
    (hK0 : ∀ x ∈ K, c0_lo ≤ inner ℝ (mk3 1 a01 a02) x ∧ inner ℝ (mk3 1 a01 a02) x ≤ c0_hi)
    (hK1 : ∀ x ∈ K, c1_lo ≤ inner ℝ (mk3 a10 1 a12) x ∧ inner ℝ (mk3 a10 1 a12) x ≤ c1_hi)
    (hK2 : ∀ x ∈ K, c2_lo ≤ inner ℝ (mk3 a20 a21 1) x ∧ inner ℝ (mk3 a20 a21 1) x ≤ c2_hi)
    (hhits0 : ∀ i : Fin 4,
      (∃ z ∈ residual_z (cyclicShiftEquiv '' K) (cornerSign i).1 (cornerSign i).2,
        inner ℝ (mk3 a01 a02 1) z = c0_hi) ∧
      (∃ z ∈ residual_z (cyclicShiftEquiv '' K) (cornerSign i).1 (cornerSign i).2,
        inner ℝ (mk3 a01 a02 1) z = c0_lo))
    (hhits1 : ∀ i : Fin 4,
      (∃ z ∈ residual_z ((cyclicShiftEquiv.trans cyclicShiftEquiv) '' K) (cornerSign i).1 (cornerSign i).2,
        inner ℝ (mk3 a12 a10 1) z = c1_hi) ∧
      (∃ z ∈ residual_z ((cyclicShiftEquiv.trans cyclicShiftEquiv) '' K) (cornerSign i).1 (cornerSign i).2,
        inner ℝ (mk3 a12 a10 1) z = c1_lo))
    (hhits2 : ∀ i : Fin 4,
      (∃ x ∈ residual_z K (cornerSign i).1 (cornerSign i).2, inner ℝ (mk3 a20 a21 1) x = c2_hi) ∧
      (∃ x ∈ residual_z K (cornerSign i).1 (cornerSign i).2, inner ℝ (mk3 a20 a21 1) x = c2_lo))
    (s0 s1 s2 : ℝ) (hs0 : s0 = 1 ∨ s0 = -1) (hs1 : s1 = 1 ∨ s1 = -1) (hs2 : s2 = 1 ∨ s2 = -1) :
    ∃ v ∈ K,
      inner ℝ (mk3 1 a01 a02) v = (if s0 = 1 then c0_hi else c0_lo) ∧
      inner ℝ (mk3 a10 1 a12) v = (if s1 = 1 then c1_hi else c1_lo) ∧
      inner ℝ (mk3 a20 a21 1) v = (if s2 = 1 then c2_hi else c2_lo) := by
  have hs0sq : s0 * s0 = 1 := by rcases hs0 with rfl | rfl <;> norm_num
  have hs1sq : s1 * s1 = 1 := by rcases hs1 with rfl | rfl <;> norm_num
  have hs2sq : s2 * s2 = 1 := by rcases hs2 with rfl | rfl <;> norm_num
  let F := signFlipEquiv s0 s1 s2 hs0sq hs1sq hs2sq
  let Ex := cyclicShiftEquiv
  let Ey := cyclicShiftEquiv.trans cyclicShiftEquiv
  have hF_cube : F '' unitCube = unitCube := signFlip_image_unitCube hs0sq hs1sq hs2sq
  have hEx_cube : Ex '' unitCube = unitCube := cyclicShift_image_unitCube
  have hEy_cube : Ey '' unitCube = unitCube := by
    rw [show (⇑Ey : R3 → R3) = cyclicShiftEquiv ∘ cyclicShiftEquiv from rfl,
      Set.image_comp, cyclicShift_image_unitCube, cyclicShift_image_unitCube]
  have hFK : IsConvexBody (F '' K) := John.isConvexBody_image_linearEquiv hK F
  have hExK : IsConvexBody (Ex '' K) := John.isConvexBody_image_linearEquiv hK Ex
  have hEyK : IsConvexBody (Ey '' K) := John.isConvexBody_image_linearEquiv hK Ey
  have hF_in : (fun z : R3 => ((4 : ℝ) / 5) • z) '' unitCube ⊆ F '' K := by
    rw [← linearEquiv_image_smul_unitCube hF_cube]; exact image_mono h_inner
  have hF_out : F '' K ⊆ unitCube := by rw [← hF_cube]; exact image_mono h_outer
  have hEx_in : (fun z : R3 => ((4 : ℝ) / 5) • z) '' unitCube ⊆ Ex '' K := by
    rw [← linearEquiv_image_smul_unitCube hEx_cube]; exact image_mono h_inner
  have hEx_out : Ex '' K ⊆ unitCube := by rw [← hEx_cube]; exact image_mono h_outer
  have hEy_in : (fun z : R3 => ((4 : ℝ) / 5) • z) '' unitCube ⊆ Ey '' K := by
    rw [← linearEquiv_image_smul_unitCube hEy_cube]; exact image_mono h_inner
  have hEy_out : Ey '' K ⊆ unitCube := by rw [← hEy_cube]; exact image_mono h_outer
  have hF0 : (0 : R3) ∈ interior (F '' K) := zero_mem_interior_of_smul_unitCube (by norm_num) hF_in
  let b01 := s0 * s1 * a01; let b02 := s0 * s2 * a02
  let b10 := s1 * s0 * a10; let b12 := s1 * s2 * a12
  let b20 := s2 * s0 * a20; let b21 := s2 * s1 * a21
  have habs_pm : ∀ s : ℝ, (s = 1 ∨ s = -1) → |s| = 1 := fun s hs => by rcases hs with rfl | rfl <;> norm_num
  have hb0 : |b01| + |b02| ≤ (20 : ℝ) / 139 := by
    dsimp only [b01, b02]; rw [abs_mul, abs_mul, abs_mul, abs_mul, habs_pm s0 hs0, habs_pm s1 hs1, habs_pm s2 hs2]; simpa using ha0
  have hb1 : |b10| + |b12| ≤ (20 : ℝ) / 139 := by
    dsimp only [b10, b12]; rw [abs_mul, abs_mul, abs_mul, abs_mul, habs_pm s0 hs0, habs_pm s1 hs1, habs_pm s2 hs2]; simpa using ha1
  have hb2 : |b20| + |b21| ≤ (20 : ℝ) / 139 := by
    dsimp only [b20, b21]; rw [abs_mul, abs_mul, abs_mul, abs_mul, habs_pm s0 hs0, habs_pm s1 hs1, habs_pm s2 hs2]; simpa using ha2
  let d0 : ℝ := if s0 = 1 then c0_hi else -c0_lo
  let d1 : ℝ := if s1 = 1 then c1_hi else -c1_lo
  let d2 : ℝ := if s2 = 1 then c2_hi else -c2_lo
  let n0 := mk3 1 a01 a02; let n1 := mk3 a10 1 a12; let n2 := mk3 a20 a21 1
  have hinner_F0 : ∀ x : R3, inner ℝ (mk3 1 b01 b02) (F x) = s0 * inner ℝ n0 x := fun x => by
    rw [inner_eq_sum3, inner_eq_sum3]; simp only [F, signFlipEquiv, n0, b01, b02, mk3_0, mk3_1, mk3_2]
    calc 1 * (s0 * x 0) + s0 * s1 * a01 * (s1 * x 1) + s0 * s2 * a02 * (s2 * x 2)
        = s0 * x 0 + s0 * (s1 * s1) * (a01 * x 1) + s0 * (s2 * s2) * (a02 * x 2) := by ring
      _ = s0 * (1 * x 0 + a01 * x 1 + a02 * x 2) := by rw [hs1sq, hs2sq]; ring
  have hinner_F1 : ∀ x : R3, inner ℝ (mk3 b10 1 b12) (F x) = s1 * inner ℝ n1 x := fun x => by
    rw [inner_eq_sum3, inner_eq_sum3]; simp only [F, signFlipEquiv, n1, b10, b12, mk3_0, mk3_1, mk3_2]
    calc s1 * s0 * a10 * (s0 * x 0) + 1 * (s1 * x 1) + s1 * s2 * a12 * (s2 * x 2)
        = s1 * (s0 * s0) * (a10 * x 0) + s1 * x 1 + s1 * (s2 * s2) * (a12 * x 2) := by ring
      _ = s1 * (a10 * x 0 + 1 * x 1 + a12 * x 2) := by rw [hs0sq, hs2sq]; ring
  have hinner_F2 : ∀ x : R3, inner ℝ (mk3 b20 b21 1) (F x) = s2 * inner ℝ n2 x := fun x => by
    rw [inner_eq_sum3, inner_eq_sum3]; simp only [F, signFlipEquiv, n2, b20, b21, mk3_0, mk3_1, mk3_2]
    calc s2 * s0 * a20 * (s0 * x 0) + s2 * s1 * a21 * (s1 * x 1) + 1 * (s2 * x 2)
        = s2 * (s0 * s0) * (a20 * x 0) + s2 * (s1 * s1) * (a21 * x 1) + s2 * x 2 := by ring
      _ = s2 * (a20 * x 0 + a21 * x 1 + 1 * x 2) := by rw [hs0sq, hs1sq]; ring
  have hFK0 : ∀ z ∈ F '' K, inner ℝ (mk3 1 b01 b02) z ≤ d0 := by
    rintro _ ⟨x, hx, rfl⟩; rw [hinner_F0]; dsimp only [d0]; rcases hs0 with rfl | rfl
    · simp only [↓reduceIte, one_mul]; exact (hK0 x hx).2
    · simp only [show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte]; linarith [(hK0 x hx).1]
  have hFK1 : ∀ z ∈ F '' K, inner ℝ (mk3 b10 1 b12) z ≤ d1 := by
    rintro _ ⟨x, hx, rfl⟩; rw [hinner_F1]; dsimp only [d1]; rcases hs1 with rfl | rfl
    · simp only [↓reduceIte, one_mul]; exact (hK1 x hx).2
    · simp only [show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte]; linarith [(hK1 x hx).1]
  have hFK2 : ∀ z ∈ F '' K, inner ℝ (mk3 b20 b21 1) z ≤ d2 := by
    rintro _ ⟨x, hx, rfl⟩; rw [hinner_F2]; dsimp only [d2]; rcases hs2 with rfl | rfl
    · simp only [↓reduceIte, one_mul]; exact (hK2 x hx).2
    · simp only [show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte]; linarith [(hK2 x hx).1]
  let idxOf : ℝ → ℝ → Fin 4 := fun u v =>
    if u = 1 then (if v = 1 then 0 else 3) else (if v = 1 then 1 else 2)
  have hidx : ∀ u v : ℝ, (u = 1 ∨ u = -1) → (v = 1 ∨ v = -1) → cornerSign (idxOf u v) = (u, v) :=
    fun u v hu hv => by rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> norm_num [idxOf, cornerSign]
  let i0 := idxOf s1 s2; have hi0 : cornerSign i0 = (s1, s2) := hidx s1 s2 hs1 hs2
  let i1 := idxOf s2 s0; have hi1 : cornerSign i1 = (s2, s0) := hidx s2 s0 hs2 hs0
  let i2 := idxOf s0 s1; have hi2 : cornerSign i2 = (s0, s1) := hidx s0 s1 hs0 hs1
  have hx0_ex : ∃ x0 ∈ K, Ex x0 ∈ residual_z (Ex '' K) s1 s2 ∧ inner ℝ (mk3 1 b01 b02) (F x0) = d0 := by
    rcases hs0 with rfl | rfl
    · obtain ⟨z, hz_res, hz_hit⟩ := (hhits0 i0).1
      rcases (hExK.1.isClosed.frontier_eq ▸ hz_res.1).1 with ⟨x0, hx0K, rfl⟩
      refine ⟨x0, hx0K, by rwa [hi0] at hz_res, ?_⟩
      rw [hinner_F0]; dsimp only [d0]; simp only [↓reduceIte, one_mul]
      have heq : inner ℝ (mk3 a01 a02 1) (Ex x0) = inner ℝ n0 x0 := by
        rw [inner_eq_sum3, inner_eq_sum3]; simp [Ex, cyclicShiftEquiv, n0, mk3]; ring
      linarith
    · obtain ⟨z, hz_res, hz_hit⟩ := (hhits0 i0).2
      rcases (hExK.1.isClosed.frontier_eq ▸ hz_res.1).1 with ⟨x0, hx0K, rfl⟩
      refine ⟨x0, hx0K, by rwa [hi0] at hz_res, ?_⟩
      rw [hinner_F0]; dsimp only [d0]; simp only [show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte]
      have heq : inner ℝ (mk3 a01 a02 1) (Ex x0) = inner ℝ n0 x0 := by
        rw [inner_eq_sum3, inner_eq_sum3]; simp [Ex, cyclicShiftEquiv, n0, mk3]; ring
      linarith
  have hx1_ex : ∃ x1 ∈ K, Ey x1 ∈ residual_z (Ey '' K) s2 s0 ∧ inner ℝ (mk3 b10 1 b12) (F x1) = d1 := by
    rcases hs1 with rfl | rfl
    · obtain ⟨z, hz_res, hz_hit⟩ := (hhits1 i1).1
      rcases (hEyK.1.isClosed.frontier_eq ▸ hz_res.1).1 with ⟨x1, hx1K, rfl⟩
      refine ⟨x1, hx1K, by rwa [hi1] at hz_res, ?_⟩
      rw [hinner_F1]; dsimp only [d1]; simp only [↓reduceIte, one_mul]
      have heq : inner ℝ (mk3 a12 a10 1) (Ey x1) = inner ℝ n1 x1 := by
        rw [inner_eq_sum3, inner_eq_sum3]; simp [Ey, cyclicShiftEquiv, n1, mk3]; ring
      linarith
    · obtain ⟨z, hz_res, hz_hit⟩ := (hhits1 i1).2
      rcases (hEyK.1.isClosed.frontier_eq ▸ hz_res.1).1 with ⟨x1, hx1K, rfl⟩
      refine ⟨x1, hx1K, by rwa [hi1] at hz_res, ?_⟩
      rw [hinner_F1]; dsimp only [d1]; simp only [show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte]
      have heq : inner ℝ (mk3 a12 a10 1) (Ey x1) = inner ℝ n1 x1 := by
        rw [inner_eq_sum3, inner_eq_sum3]; simp [Ey, cyclicShiftEquiv, n1, mk3]; ring
      linarith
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
  -- Sharp lower bounds `d_k ≥ (4/5) * (1 + |b_k1| + |b_k2|)`, hence `q_k ∈ [59/100, 1]³`!
  have hd0_lb : (4 : ℝ) / 5 * (1 + |b01| + |b02|) ≤ d0 := by
    have hv : ((4 : ℝ) / 5) • mk3 1 (if 0 ≤ b01 then 1 else -1) (if 0 ≤ b02 then 1 else -1) ∈ F '' K :=
      hF_in ⟨mk3 1 (if 0 ≤ b01 then 1 else -1) (if 0 ≤ b02 then 1 else -1), by
        intro k; fin_cases k <;> simp [mk3] <;> split_ifs <;> norm_num, rfl⟩
    have hle := hFK0 _ hv; rw [real_inner_smul_right, inner_eq_sum3] at hle
    simp only [mk3_0, mk3_1, mk3_2, mul_one] at hle
    have h1 : b01 * (if 0 ≤ b01 then 1 else -1) = |b01| := by split_ifs with h <;> [rw [mul_one, abs_of_nonneg h]; rw [mul_neg_one, abs_of_neg (lt_of_not_ge h)]]
    have h2 : b02 * (if 0 ≤ b02 then 1 else -1) = |b02| := by split_ifs with h <;> [rw [mul_one, abs_of_nonneg h]; rw [mul_neg_one, abs_of_neg (lt_of_not_ge h)]]
    rw [h1, h2] at hle; linarith
  have hd1_lb : (4 : ℝ) / 5 * (1 + |b10| + |b12|) ≤ d1 := by
    have hv : ((4 : ℝ) / 5) • mk3 (if 0 ≤ b10 then 1 else -1) 1 (if 0 ≤ b12 then 1 else -1) ∈ F '' K :=
      hF_in ⟨mk3 (if 0 ≤ b10 then 1 else -1) 1 (if 0 ≤ b12 then 1 else -1), by
        intro k; fin_cases k <;> simp [mk3] <;> split_ifs <;> norm_num, rfl⟩
    have hle := hFK1 _ hv; rw [real_inner_smul_right, inner_eq_sum3] at hle
    simp only [mk3_0, mk3_1, mk3_2, mul_one] at hle
    have h1 : b10 * (if 0 ≤ b10 then 1 else -1) = |b10| := by split_ifs with h <;> [rw [mul_one, abs_of_nonneg h]; rw [mul_neg_one, abs_of_neg (lt_of_not_ge h)]]
    have h2 : b12 * (if 0 ≤ b12 then 1 else -1) = |b12| := by split_ifs with h <;> [rw [mul_one, abs_of_nonneg h]; rw [mul_neg_one, abs_of_neg (lt_of_not_ge h)]]
    rw [h1, h2] at hle; linarith
  have hd2_lb : (4 : ℝ) / 5 * (1 + |b20| + |b21|) ≤ d2 := by
    have hv : ((4 : ℝ) / 5) • mk3 (if 0 ≤ b20 then 1 else -1) (if 0 ≤ b21 then 1 else -1) 1 ∈ F '' K :=
      hF_in ⟨mk3 (if 0 ≤ b20 then 1 else -1) (if 0 ≤ b21 then 1 else -1) 1, by
        intro k; fin_cases k <;> simp [mk3] <;> split_ifs <;> norm_num, rfl⟩
    have hle := hFK2 _ hv; rw [real_inner_smul_right, inner_eq_sum3] at hle
    simp only [mk3_0, mk3_1, mk3_2, mul_one] at hle
    have h1 : b20 * (if 0 ≤ b20 then 1 else -1) = |b20| := by split_ifs with h <;> [rw [mul_one, abs_of_nonneg h]; rw [mul_neg_one, abs_of_neg (lt_of_not_ge h)]]
    have h2 : b21 * (if 0 ≤ b21 then 1 else -1) = |b21| := by split_ifs with h <;> [rw [mul_one, abs_of_nonneg h]; rw [mul_neg_one, abs_of_neg (lt_of_not_ge h)]]
    rw [h1, h2] at hle; linarith
  have hq0_lb : (59 : ℝ) / 100 ≤ q0 0 ∧ (59 : ℝ) / 100 ≤ q0 1 ∧ (59 : ℝ) / 100 ≤ q0 2 := by
    have hloc := residual_z_loc hExK hEx_in hEx_out hs1 hs2 hx0_res
    have hcube := (mem_unitCube_iff q0).mp (hF_out hq0K)
    have h1 : (59 : ℝ) / 100 < q0 1 := by simpa [q0, F, signFlipEquiv, Ex, cyclicShiftEquiv, mk3] using hloc.1
    have h2 : (59 : ℝ) / 100 < q0 2 := by simpa [q0, F, signFlipEquiv, Ex, cyclicShiftEquiv, mk3] using hloc.2
    rw [inner_eq_sum3] at hq0_hit; simp only [mk3_0, mk3_1, mk3_2, one_mul] at hq0_hit
    have t1 : |b01 * q0 1| ≤ |b01| := by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hcube.2.1
    have t2 : |b02 * q0 2| ≤ |b02| := by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hcube.2.2
    exact ⟨by linarith [(abs_le.mp t1).2, (abs_le.mp t2).2], h1.le, h2.le⟩
  have hq1_lb : (59 : ℝ) / 100 ≤ q1 0 ∧ (59 : ℝ) / 100 ≤ q1 1 ∧ (59 : ℝ) / 100 ≤ q1 2 := by
    have hloc := residual_z_loc hEyK hEy_in hEy_out hs2 hs0 hx1_res
    have hcube := (mem_unitCube_iff q1).mp (hF_out hq1K)
    have h2 : (59 : ℝ) / 100 < q1 2 := by simpa [q1, F, signFlipEquiv, Ey, cyclicShiftEquiv, mk3] using hloc.1
    have h0' : (59 : ℝ) / 100 < q1 0 := by simpa [q1, F, signFlipEquiv, Ey, cyclicShiftEquiv, mk3] using hloc.2
    rw [inner_eq_sum3] at hq1_hit; simp only [mk3_0, mk3_1, mk3_2, one_mul] at hq1_hit
    have t0 : |b10 * q1 0| ≤ |b10| := by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hcube.1
    have t2 : |b12 * q1 2| ≤ |b12| := by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hcube.2.2
    exact ⟨h0'.le, by linarith [(abs_le.mp t0).2, (abs_le.mp t2).2], h2.le⟩
  have hq2_lb : (59 : ℝ) / 100 ≤ q2 0 ∧ (59 : ℝ) / 100 ≤ q2 1 ∧ (59 : ℝ) / 100 ≤ q2 2 := by
    have hloc := residual_z_loc hK h_inner h_outer hs0 hs1 hx2_res
    have hcube := (mem_unitCube_iff q2).mp (hF_out hq2K)
    have h0' : (59 : ℝ) / 100 < q2 0 := by simpa [q2, F, signFlipEquiv, mk3] using hloc.1
    have h1 : (59 : ℝ) / 100 < q2 1 := by simpa [q2, F, signFlipEquiv, mk3] using hloc.2
    rw [inner_eq_sum3] at hq2_hit; simp only [mk3_0, mk3_1, mk3_2, one_mul] at hq2_hit
    have t0 : |b20 * q2 0| ≤ |b20| := by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hcube.1
    have t1 : |b21 * q2 1| ≤ |b21| := by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hcube.2.1
    exact ⟨h0'.le, h1.le, by linarith [(abs_le.mp t0).2, (abs_le.mp t1).2]⟩
  have hfail_dir : ∀ {q v : R3}, q ∈ frontier (F '' K) → v ≠ 0 → ¬ Illuminates (F '' K) v q →
      ∃ y ∈ activeFace (F '' K) q, 0 ≤ inner ℝ y v := fun hqfr hv hnot => by
    rw [illuminates_iff_activeFace hFK hF0 hqfr hv] at hnot; push Not at hnot; exact hnot
  have hq0_fr : q0 ∈ frontier (F '' K) := by
    have hfr1 := frontier_image_affine (K := K) Ex 0; simp only [add_zero] at hfr1
    have hfr2 := frontier_image_affine (K := K) F 0; simp only [add_zero] at hfr2
    have hx0_fr : x0 ∈ frontier K := by
      have := hx0_res.1; rw [hfr1] at this; rcases this with ⟨z, hz, hzx⟩; exact Ex.injective hzx ▸ hz
    rw [hfr2]; exact mem_image_of_mem F hx0_fr
  have hq1_fr : q1 ∈ frontier (F '' K) := by
    have hfr1 := frontier_image_affine (K := K) Ey 0; simp only [add_zero] at hfr1
    have hfr2 := frontier_image_affine (K := K) F 0; simp only [add_zero] at hfr2
    have hx1_fr : x1 ∈ frontier K := by
      have := hx1_res.1; rw [hfr1] at this; rcases this with ⟨z, hz, hzx⟩; exact Ey.injective hzx ▸ hz
    rw [hfr2]; exact mem_image_of_mem F hx1_fr
  have hq2_fr : q2 ∈ frontier (F '' K) := by
    have hfr2 := frontier_image_affine (K := K) F 0; simp only [add_zero] at hfr2
    rw [hfr2]; exact mem_image_of_mem F hx2_res.1
  have hnot_illum_trans : ∀ (E : R3 ≃L[ℝ] R3) (d x : R3),
      ¬ Illuminates (E '' K) d (E x) → ¬ Illuminates (F '' K) (F (E.symm d)) (F x) := fun E d x hnot h => by
    apply hnot
    have h1 := illuminates_image_affine_iff (K := K) F 0 (E.symm d) x; simp only [add_zero] at h1
    have h2 := illuminates_image_affine_iff (K := K) E 0 (E.symm d) x; simp only [add_zero, E.apply_symm_apply] at h2
    exact h2.mpr (h1.mp h)
  have hf01 : ∃ y ∈ activeFace (F '' K) q0, (13 : ℝ) / 50 * y 1 ≥ y 0 + y 2 := by
    let j : Fin 6 := if s0 = 1 then 3 else 2
    have hdir : F (Ex.symm (D6_z s1 s2 j)) = mk3 (-1) (13 / 50 : ℝ) (-1) := by
      dsimp only [j]; rcases hs0 with rfl | rfl <;>
        (simp only [↓reduceIte, show (-1 : ℝ) ≠ 1 by norm_num]; ext k; fin_cases k <;>
          simp [F, signFlipEquiv, Ex, cyclicShiftEquiv, D6_z, mk3] <;> nlinarith only [hs1sq, hs2sq])
    have hne : mk3 (-1) (13 / 50 : ℝ) (-1) ≠ 0 := fun h => by have := congrArg (fun v : R3 => v 0) h; simp [mk3] at this
    obtain ⟨y, hy, hge⟩ := hfail_dir hq0_fr hne (hdir ▸ hnot_illum_trans Ex _ x0 (hx0_res.2 j))
    rw [inner_eq_sum3] at hge; simp only [mk3_0, mk3_1, mk3_2] at hge; exact ⟨y, hy, by linarith⟩
  have hf02 : ∃ y ∈ activeFace (F '' K) q0, (13 : ℝ) / 50 * y 2 ≥ y 0 + y 1 := by
    let j : Fin 6 := if s0 = 1 then 5 else 4
    have hdir : F (Ex.symm (D6_z s1 s2 j)) = mk3 (-1) (-1) (13 / 50 : ℝ) := by
      dsimp only [j]; rcases hs0 with rfl | rfl <;>
        (simp only [↓reduceIte, show (-1 : ℝ) ≠ 1 by norm_num]; ext k; fin_cases k <;>
          simp [F, signFlipEquiv, Ex, cyclicShiftEquiv, D6_z, mk3] <;> nlinarith only [hs1sq, hs2sq])
    have hne : mk3 (-1) (-1) (13 / 50 : ℝ) ≠ 0 := fun h => by have := congrArg (fun v : R3 => v 0) h; simp [mk3] at this
    obtain ⟨y, hy, hge⟩ := hfail_dir hq0_fr hne (hdir ▸ hnot_illum_trans Ex _ x0 (hx0_res.2 j))
    rw [inner_eq_sum3] at hge; simp only [mk3_0, mk3_1, mk3_2] at hge; exact ⟨y, hy, by linarith⟩
  have hf10 : ∃ y ∈ activeFace (F '' K) q1, (13 : ℝ) / 50 * y 0 ≥ y 1 + y 2 := by
    let j : Fin 6 := if s1 = 1 then 5 else 4
    have hdir : F (Ey.symm (D6_z s2 s0 j)) = mk3 (13 / 50 : ℝ) (-1) (-1) := by
      dsimp only [j]; rcases hs1 with rfl | rfl <;>
        (simp only [↓reduceIte, show (-1 : ℝ) ≠ 1 by norm_num]; ext k; fin_cases k <;>
          simp [F, signFlipEquiv, Ey, cyclicShiftEquiv, D6_z, mk3] <;> nlinarith only [hs0sq, hs2sq])
    have hne : mk3 (13 / 50 : ℝ) (-1) (-1) ≠ 0 := fun h => by have := congrArg (fun v : R3 => v 1) h; simp [mk3] at this
    obtain ⟨y, hy, hge⟩ := hfail_dir hq1_fr hne (hdir ▸ hnot_illum_trans Ey _ x1 (hx1_res.2 j))
    rw [inner_eq_sum3] at hge; simp only [mk3_0, mk3_1, mk3_2] at hge; exact ⟨y, hy, by linarith⟩
  have hf12 : ∃ y ∈ activeFace (F '' K) q1, (13 : ℝ) / 50 * y 2 ≥ y 0 + y 1 := by
    let j : Fin 6 := if s1 = 1 then 3 else 2
    have hdir : F (Ey.symm (D6_z s2 s0 j)) = mk3 (-1) (-1) (13 / 50 : ℝ) := by
      dsimp only [j]; rcases hs1 with rfl | rfl <;>
        (simp only [↓reduceIte, show (-1 : ℝ) ≠ 1 by norm_num]; ext k; fin_cases k <;>
          simp [F, signFlipEquiv, Ey, cyclicShiftEquiv, D6_z, mk3] <;> nlinarith only [hs0sq, hs2sq])
    have hne : mk3 (-1) (-1) (13 / 50 : ℝ) ≠ 0 := fun h => by have := congrArg (fun v : R3 => v 0) h; simp [mk3] at this
    obtain ⟨y, hy, hge⟩ := hfail_dir hq1_fr hne (hdir ▸ hnot_illum_trans Ey _ x1 (hx1_res.2 j))
    rw [inner_eq_sum3] at hge; simp only [mk3_0, mk3_1, mk3_2] at hge; exact ⟨y, hy, by linarith⟩
  have hf20 : ∃ y ∈ activeFace (F '' K) q2, (13 : ℝ) / 50 * y 0 ≥ y 1 + y 2 := by
    let j : Fin 6 := if s2 = 1 then 3 else 2
    have hdir : F (D6_z s0 s1 j) = mk3 (13 / 50 : ℝ) (-1) (-1) := by
      dsimp only [j]; rcases hs2 with rfl | rfl <;>
        (simp only [↓reduceIte, show (-1 : ℝ) ≠ 1 by norm_num]; ext k; fin_cases k <;>
          simp [F, signFlipEquiv, D6_z, mk3] <;> nlinarith only [hs0sq, hs1sq])
    have hne : mk3 (13 / 50 : ℝ) (-1) (-1) ≠ 0 := fun h => by have := congrArg (fun v : R3 => v 1) h; simp [mk3] at this
    have hnot2 : ¬ Illuminates (F '' K) (F (D6_z s0 s1 j)) (F x2) := fun h =>
      hx2_res.2 j (by have hiff := illuminates_image_affine_iff (K := K) F 0 (D6_z s0 s1 j) x2; simp only [add_zero] at hiff; exact hiff.mp h)
    obtain ⟨y, hy, hge⟩ := hfail_dir hq2_fr hne (hdir ▸ hnot2)
    rw [inner_eq_sum3] at hge; simp only [mk3_0, mk3_1, mk3_2] at hge; exact ⟨y, hy, by linarith⟩
  have hf21 : ∃ y ∈ activeFace (F '' K) q2, (13 : ℝ) / 50 * y 1 ≥ y 0 + y 2 := by
    let j : Fin 6 := if s2 = 1 then 5 else 4
    have hdir : F (D6_z s0 s1 j) = mk3 (-1) (13 / 50 : ℝ) (-1) := by
      dsimp only [j]; rcases hs2 with rfl | rfl <;>
        (simp only [↓reduceIte, show (-1 : ℝ) ≠ 1 by norm_num]; ext k; fin_cases k <;>
          simp [F, signFlipEquiv, D6_z, mk3] <;> nlinarith only [hs0sq, hs1sq])
    have hne : mk3 (-1) (13 / 50 : ℝ) (-1) ≠ 0 := fun h => by have := congrArg (fun v : R3 => v 0) h; simp [mk3] at this
    have hnot2 : ¬ Illuminates (F '' K) (F (D6_z s0 s1 j)) (F x2) := fun h =>
      hx2_res.2 j (by have hiff := illuminates_image_affine_iff (K := K) F 0 (D6_z s0 s1 j) x2; simp only [add_zero] at hiff; exact hiff.mp h)
    obtain ⟨y, hy, hge⟩ := hfail_dir hq2_fr hne (hdir ▸ hnot2)
    rw [inner_eq_sum3] at hge; simp only [mk3_0, mk3_1, mk3_2] at hge; exact ⟨y, hy, by linarith⟩
  obtain ⟨hc0, hc1, hc2⟩ := missing_corner_contraction hF_in hF_out hb0 hb1 hb2
    hFK0 hFK1 hFK2 hq0K hq1K hq2K hq0_lb hq1_lb hq2_lb hq0_hit hq1_hit hq2_hit
    hf01 hf02 hf10 hf12 hf20 hf21
  refine ⟨x0, hx0K, ?_, ?_, ?_⟩
  · rw [hinner_F0] at hc0; dsimp only [d0] at hc0
    rcases hs0 with rfl | rfl <;> (simp only [↓reduceIte, show (-1 : ℝ) ≠ 1 by norm_num] at hc0 ⊢; linarith only [hc0])
  · rw [hinner_F1] at hc1; dsimp only [d1] at hc1
    rcases hs1 with rfl | rfl <;> (simp only [↓reduceIte, show (-1 : ℝ) ≠ 1 by norm_num] at hc1 ⊢; linarith only [hc1])
  · rw [hinner_F2] at hc2; dsimp only [d2] at hc2
    rcases hs2 with rfl | rfl <;> (simp only [↓reduceIte, show (-1 : ℝ) ≠ 1 by norm_num] at hc2 ⊢; linarith only [hc2])

theorem near_cube_4_5_standard_illumination {K : Set R3} (hK : IsConvexBody K)
    (h_not_para : ¬ IsParallelepiped K)
    (h_inner : (fun z : R3 => ((4 : ℝ) / 5) • z) '' unitCube ⊆ K)
    (h_outer : K ⊆ unitCube) :
    ∃ (d : Fin 7 → R3), (∀ i, d i ≠ 0) ∧
      ∀ x ∈ frontier K, ∃ i : Fin 7, Illuminates K (d i) x := by
  have hpull : ∀ (E : R3 ≃L[ℝ] R3),
      (∃ i : Fin 4, ∃ u : R3, ∀ x ∈ residual_z (E '' K) (cornerSign i).1 (cornerSign i).2,
        Illuminates (E '' K) u x) →
      ∃ (d : Fin 7 → R3), (∀ j, d j ≠ 0) ∧
        ∀ x ∈ frontier K, ∃ j : Fin 7, Illuminates K (d j) x := by
    rintro E ⟨i, u, hu⟩
    let u' : R3 := if u = 0 then mk3 1 0 0 else u
    have hu'_ne : u' ≠ 0 := by
      dsimp only [u']; split_ifs with h
      · intro h0'; have := congrArg (fun v : R3 => v 0) h0'; simp [mk3] at this
      · exact h
    have hu' : ∀ x ∈ residual_z (E '' K) (cornerSign i).1 (cornerSign i).2, Illuminates (E '' K) u' x := by
      intro x hx; dsimp only [u']; split_ifs with h
      · exfalso; exact (hu x hx).1 h
      · exact hu x hx
    let dE : Fin 7 → R3 := fun j =>
      if h6 : j.1 < 6 then D6_z (cornerSign i).1 (cornerSign i).2 ⟨j.1, h6⟩ else u'
    refine ⟨fun j => E.symm (dE j), fun j => ?_, fun x hx => ?_⟩
    · intro h0'
      have hd0 : dE j = 0 := E.symm.injective (by rwa [map_zero])
      dsimp only [dE] at hd0; split_ifs at hd0 with h6
      · exact D6_z_ne_zero (cornerSign_pm i).1 (cornerSign_pm i).2 ⟨j.1, h6⟩ hd0
      · exact hu'_ne hd0
    · have hEx_fr : E x ∈ frontier (E '' K) := by
        have := frontier_image_affine (K := K) E 0; simp only [add_zero] at this
        rw [this]; exact mem_image_of_mem E hx
      by_cases hres : E x ∈ residual_z (E '' K) (cornerSign i).1 (cornerSign i).2
      · refine ⟨6, ?_⟩
        have hill := hu' (E x) hres
        have hd6 : E (E.symm (dE 6)) = u' := by rw [E.apply_symm_apply]; simp [dE]
        have hiff := illuminates_image_affine_iff (K := K) E 0 (E.symm (dE 6)) x
        simp only [add_zero, hd6] at hiff; exact hiff.mp hill
      · simp only [residual_z, Set.mem_ofPred_eq, hEx_fr, true_and, not_forall, not_not] at hres
        obtain ⟨k, hk⟩ := hres
        refine ⟨⟨k.1, by omega⟩, ?_⟩
        have hdk : E (E.symm (dE ⟨k.1, by omega⟩)) = D6_z (cornerSign i).1 (cornerSign i).2 k := by
          rw [E.apply_symm_apply]; simp [dE, k.isLt]
        have hiff := illuminates_image_affine_iff (K := K) E 0 (E.symm (dE ⟨k.1, by omega⟩)) x
        simp only [add_zero, hdk] at hiff; exact hiff.mp hk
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
  exfalso
  rw [not_exists] at hFz hFx hFy
  have hEz_eq : Ez '' K = K := by ext x; simp [Ez]
  rw [hEz_eq] at hFz
  obtain ⟨a20, a21, c2_lo, c2_hi, ha2, hslab2, hhits2⟩ := single_axis_slab_rigidity hK h_inner h_outer hFz
  have hEx_cube : Ex '' unitCube = unitCube := cyclicShift_image_unitCube
  have hExK : IsConvexBody (Ex '' K) := John.isConvexBody_image_linearEquiv hK Ex
  have hEx_in : (fun z : R3 => ((4 : ℝ) / 5) • z) '' unitCube ⊆ Ex '' K := by
    rw [← linearEquiv_image_smul_unitCube hEx_cube]; exact image_mono h_inner
  have hEx_out : Ex '' K ⊆ unitCube := by rw [← hEx_cube]; exact image_mono h_outer
  obtain ⟨a01, a02, c0_lo, c0_hi, ha0, hslab0, hhits0⟩ := single_axis_slab_rigidity hExK hEx_in hEx_out hFx
  have hEy_cube : Ey '' unitCube = unitCube := by
    rw [show (⇑Ey : R3 → R3) = cyclicShiftEquiv ∘ cyclicShiftEquiv from rfl,
      Set.image_comp, cyclicShift_image_unitCube, cyclicShift_image_unitCube]
  have hEyK : IsConvexBody (Ey '' K) := John.isConvexBody_image_linearEquiv hK Ey
  have hEy_in : (fun z : R3 => ((4 : ℝ) / 5) • z) '' unitCube ⊆ Ey '' K := by
    rw [← linearEquiv_image_smul_unitCube hEy_cube]; exact image_mono h_inner
  have hEy_out : Ey '' K ⊆ unitCube := by rw [← hEy_cube]; exact image_mono h_outer
  obtain ⟨a12, a10, c1_lo, c1_hi, ha1', hslab1, hhits1⟩ := single_axis_slab_rigidity hEyK hEy_in hEy_out hFy
  have ha1 : |a10| + |a12| ≤ (20 : ℝ) / 139 := by linarith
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
  have hall_corners := near_cube_corner_of_slabs hK h_inner h_outer ha0 ha1 ha2 hK0 hK1 hK2 hhits0 hhits1 hhits2
  let N_eq := nearIdRowEquiv ha0 ha1 ha2
  have hwidth : c0_lo < c0_hi ∧ c1_lo < c1_hi ∧ c2_lo < c2_hi := by
    have hp0 : ((4 : ℝ) / 5) • mk3 1 0 0 ∈ K := h_inner ⟨mk3 1 0 0, fun i => by fin_cases i <;> simp [mk3], rfl⟩
    have hm0 : ((4 : ℝ) / 5) • mk3 (-1) 0 0 ∈ K := h_inner ⟨mk3 (-1) 0 0, fun i => by fin_cases i <;> simp [mk3], rfl⟩
    have hp1 : ((4 : ℝ) / 5) • mk3 0 1 0 ∈ K := h_inner ⟨mk3 0 1 0, fun i => by fin_cases i <;> simp [mk3], rfl⟩
    have hm1 : ((4 : ℝ) / 5) • mk3 0 (-1) 0 ∈ K := h_inner ⟨mk3 0 (-1) 0, fun i => by fin_cases i <;> simp [mk3], rfl⟩
    have hp2 : ((4 : ℝ) / 5) • mk3 0 0 1 ∈ K := h_inner ⟨mk3 0 0 1, fun i => by fin_cases i <;> simp [mk3], rfl⟩
    have hm2 : ((4 : ℝ) / 5) • mk3 0 0 (-1) ∈ K := h_inner ⟨mk3 0 0 (-1), fun i => by fin_cases i <;> simp [mk3], rfl⟩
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
  have hN_apply : ∀ x : R3, N_eq x = mk3 (inner ℝ n0 x) (inner ℝ n1 x) (inner ℝ n2 x) := fun x => by
    ext k; fin_cases k <;> simp [N_eq, nearIdRowEquiv, inner_eq_sum3, n0, n1, n2, mk3]
  have hTK_eq : (fun x => T_eq x + b_vec) '' K = unitCube := by
    have hTK_sub : (fun x => T_eq x + b_vec) '' K ⊆ unitCube := by
      rintro _ ⟨x, hx, rfl⟩ i
      have h0' := hK0 x hx; have h1' := hK1 x hx; have h2' := hK2 x hx
      fin_cases i
      · change |r0⁻¹ * (N_eq x 0) + r0⁻¹ * (-m0)| ≤ 1
        rw [hN_apply x, mk3_0, ← mul_add, abs_mul, abs_inv, abs_of_pos hr0, inv_mul_le_iff₀ hr0, mul_one, abs_le]
        dsimp only [r0, m0]; constructor <;> linarith
      · change |r1⁻¹ * (N_eq x 1) + r1⁻¹ * (-m1)| ≤ 1
        rw [hN_apply x, mk3_1, ← mul_add, abs_mul, abs_inv, abs_of_pos hr1, inv_mul_le_iff₀ hr1, mul_one, abs_le]
        dsimp only [r1, m1]; constructor <;> linarith
      · change |r2⁻¹ * (N_eq x 2) + r2⁻¹ * (-m2)| ≤ 1
        rw [hN_apply x, mk3_2, ← mul_add, abs_mul, abs_inv, abs_of_pos hr2, inv_mul_le_iff₀ hr2, mul_one, abs_le]
        dsimp only [r2, m2]; constructor <;> linarith
    have hTK_conv : Convex ℝ ((fun x => T_eq x + b_vec) '' K) :=
      (John.isConvexBody_image_affine hK T_eq b_vec).2.1
    have hcube_sub : unitCube ⊆ (fun x => T_eq x + b_vec) '' K := by
      have h1 := convex_contains_box_of_corners hTK_conv (c := 1) zero_le_one (fun s0 s1 s2 hs0 hs1 hs2 => by
        obtain ⟨v, hvK, hv0, hv1, hv2⟩ := hall_corners s0 s1 s2 hs0 hs1 hs2
        refine ⟨T_eq v + b_vec, mem_image_of_mem _ hvK, ?_, ?_, ?_⟩
        · change s0 * (r0⁻¹ * (N_eq v 0) + r0⁻¹ * (-m0)) ≥ 1
          rw [hN_apply v, mk3_0, hv0]
          have hne0 : c0_hi - c0_lo ≠ 0 := sub_ne_zero.mpr hwidth.1.ne'
          have hval : s0 * (r0⁻¹ * (if s0 = 1 then c0_hi else c0_lo) + r0⁻¹ * (-m0)) = 1 := by
            rcases hs0 with rfl | rfl <;>
              (simp only [↓reduceIte, show (-1 : ℝ) ≠ 1 by norm_num]; dsimp only [r0, m0]; field_simp [hne0]; ring)
          exact le_of_eq hval.symm
        · change s1 * (r1⁻¹ * (N_eq v 1) + r1⁻¹ * (-m1)) ≥ 1
          rw [hN_apply v, mk3_1, hv1]
          have hne1 : c1_hi - c1_lo ≠ 0 := sub_ne_zero.mpr hwidth.2.1.ne'
          have hval : s1 * (r1⁻¹ * (if s1 = 1 then c1_hi else c1_lo) + r1⁻¹ * (-m1)) = 1 := by
            rcases hs1 with rfl | rfl <;>
              (simp only [↓reduceIte, show (-1 : ℝ) ≠ 1 by norm_num]; dsimp only [r1, m1]; field_simp [hne1]; ring)
          exact le_of_eq hval.symm
        · change s2 * (r2⁻¹ * (N_eq v 2) + r2⁻¹ * (-m2)) ≥ 1
          rw [hN_apply v, mk3_2, hv2]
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

theorem near_cube_4_5_illumination {K : Set R3} (hK : IsConvexBody K)
    (h_not_para : ¬ IsParallelepiped K)
    (A : R3 ≃L[ℝ] R3) (b : R3)
    (h_inner : (fun z : R3 => ((4 : ℝ) / 5) • z) '' unitCube ⊆ (fun x => A x + b) '' K)
    (h_outer : (fun x => A x + b) '' K ⊆ unitCube) :
    ∃ (d : Fin 7 → R3), (∀ i, d i ≠ 0) ∧
      ∀ x ∈ frontier K, ∃ i : Fin 7, Illuminates K (d i) x := by
  let K' := (fun x => A x + b) '' K
  have hK' : IsConvexBody K' := John.isConvexBody_image_affine hK A b
  have h_not_para' : ¬ IsParallelepiped K' :=
    fun hp => h_not_para ((isParallelepiped_iff_image_affine A b).mp hp)
  obtain ⟨d', hd'_ne, hill'⟩ := near_cube_4_5_standard_illumination hK' h_not_para' h_inner h_outer
  refine ⟨fun i => A.symm (d' i), fun i h0 => hd'_ne i (A.symm.injective (by rwa [map_zero])), ?_⟩
  intro x hx
  have hx' : A x + b ∈ frontier K' := (frontier_image_affine (K := K) A b) ▸ mem_image_of_mem _ hx
  obtain ⟨i, hi⟩ := hill' (A x + b) hx'
  refine ⟨i, ?_⟩
  have hiff := illuminates_image_affine_iff (K := K) A b (A.symm (d' i)) x
  rw [A.apply_symm_apply] at hiff; exact hiff.mp hi

theorem near_cube_4_5_c7 {K : Set R3} (hK : IsConvexBody K)
    (h_not_para : ¬ IsParallelepiped K)
    (A : R3 ≃L[ℝ] R3) (b : R3)
    (h_inner : (fun z : R3 => ((4 : ℝ) / 5) • z) '' unitCube ⊆ (fun x => A x + b) '' K)
    (h_outer : (fun x => A x + b) '' K ⊆ unitCube) :
    ∃ (r : ℝ), 0 < r ∧ r < 1 ∧ ∃ (v : Fin 7 → R3),
      K ⊆ ⋃ i : Fin 7, (fun x => r • x + v i) '' K := by
  obtain ⟨_, _, hill⟩ := near_cube_4_5_illumination hK h_not_para A b h_inner h_outer
  exact covering_of_illuminatesBoundary hK (by norm_num : 0 < 7) hill

/-- Difference-body cube stability lemma (`(1 - α) • Q₃ ⊆ S ⊆ Q₃ ⟹ (1 - 2α) • Q₃ ⊆ K + t ⊆ Q₃`). -/
theorem diff_body_cube_stability {K : Set R3} (hK : IsConvexBody K) {α : ℝ}
    (_hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2)
    (hS_inner : (fun z : R3 => (1 - α) • z) '' unitCube ⊆ halvedDiff K)
    (hS_outer : halvedDiff K ⊆ unitCube) :
    ∃ t : R3,
      (fun z : R3 => (1 - 2 * α) • z) '' unitCube ⊆ (fun x => x + t) '' K ∧
      (fun x => x + t) '' K ⊆ unitCube := by
  have hKne : K.Nonempty := hK.2.2.mono interior_subset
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
  have hKt_outer : Kt ⊆ unitCube := by
    rintro _ ⟨x, hx, rfl⟩ i
    have hdiff_mem : (1 / 2 : ℝ) • (xmax i - xmin i) ∈ halvedDiff K := ⟨xmax i, hxmaxK i, xmin i, hxminK i, rfl⟩
    have hdiff_le : |(1 / 2 : ℝ) * (xmax i i - xmin i i)| ≤ 1 := hS_outer hdiff_mem i
    have hw : xmax i i - xmin i i ≤ 2 := by have := (abs_le.mp hdiff_le).2; linarith
    have hlo : xmin i i ≤ x i := hxmin i x hx
    have hhi : x i ≤ xmax i i := hxmax i x hx
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue] at hlo hhi hw
      change |x 0 + -((xmax 0 0 + xmin 0 0) / 2)| ≤ 1; rw [abs_le]; constructor <;> linarith
    · simp only [Fin.mk_one, Fin.isValue] at hlo hhi hw
      change |x 1 + -((xmax 1 1 + xmin 1 1) / 2)| ≤ 1; rw [abs_le]; constructor <;> linarith
    · simp only [Fin.reduceFinMk, Fin.isValue] at hlo hhi hw
      change |x 2 + -((xmax 2 2 + xmin 2 2) / 2)| ≤ 1; rw [abs_le]; constructor <;> linarith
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
    rcases hS_inner ⟨σ, hσ_cube, rfl⟩ with ⟨a, haK, b, hbK, hab⟩
    let at' := a + t; let bt' := b + t
    have hbt_cube := (mem_unitCube_iff bt').mp (hKt_outer (mem_image_of_mem _ hbK))
    have hdiff_eq : ∀ i : Fin 3, (1 / 2 : ℝ) * (at' i - bt' i) = (1 - α) * σ i := fun i => by
      have := congrArg (fun v : R3 => v i) hab
      simp only [at', bt', PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at this ⊢; linarith
    refine ⟨at', mem_image_of_mem _ haK, ?_, ?_, ?_⟩
    · have h0 := hdiff_eq 0; simp only [σ, mk3_0] at h0; have hb0 := abs_le.mp hbt_cube.1; rcases hs0 with rfl | rfl <;> linarith
    · have h1 := hdiff_eq 1; simp only [σ, mk3_1] at h1; have hb1 := abs_le.mp hbt_cube.2.1; rcases hs1 with rfl | rfl <;> linarith
    · have h2 := hdiff_eq 2; simp only [σ, mk3_2] at h2; have hb2 := abs_le.mp hbt_cube.2.2; rcases hs2 with rfl | rfl <;> linarith
  exact ⟨t, hKt_inner, hKt_outer⟩

theorem diff_body_9_10_illumination {K : Set R3} (hK : IsConvexBody K)
    (h_not_para : ¬ IsParallelepiped K)
    (A : R3 ≃L[ℝ] R3)
    (hS_inner : (fun z : R3 => ((9 : ℝ) / 10) • z) '' unitCube ⊆ A '' halvedDiff K)
    (hS_outer : A '' halvedDiff K ⊆ unitCube) :
    ∃ (d : Fin 7 → R3), (∀ i, d i ≠ 0) ∧
      ∀ x ∈ frontier K, ∃ i : Fin 7, Illuminates K (d i) x := by
  have hAK : IsConvexBody (A '' K) := John.isConvexBody_image_linearEquiv hK A
  have hS_eq : halvedDiff (A '' K) = A '' halvedDiff K := John.halvedDiff_image_linearEquiv K A
  rw [← hS_eq] at hS_inner hS_outer
  have h9 : (9 : ℝ) / 10 = 1 - 1 / 10 := by norm_num
  rw [h9] at hS_inner
  obtain ⟨t, ht_in, ht_out⟩ :=
    diff_body_cube_stability hAK (α := 1 / 10) (by norm_num) (by norm_num) hS_inner hS_outer
  have hcomp : (fun x => x + t) '' (A '' K) = (fun x => A x + t) '' K := by
    ext y; simp only [mem_image]; constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨A x, ⟨x, hx, rfl⟩, rfl⟩
  rw [hcomp] at ht_in ht_out
  have h45 : (1 - 2 * ((1 : ℝ) / 10)) = 4 / 5 := by norm_num
  rw [h45] at ht_in
  exact near_cube_4_5_illumination hK h_not_para A t ht_in ht_out

theorem diff_body_9_10_c7 {K : Set R3} (hK : IsConvexBody K)
    (h_not_para : ¬ IsParallelepiped K)
    (A : R3 ≃L[ℝ] R3)
    (hS_inner : (fun z : R3 => ((9 : ℝ) / 10) • z) '' unitCube ⊆ A '' halvedDiff K)
    (hS_outer : A '' halvedDiff K ⊆ unitCube) :
    ∃ (r : ℝ), 0 < r ∧ r < 1 ∧ ∃ (v : Fin 7 → R3),
      K ⊆ ⋃ i : Fin 7, (fun x => r • x + v i) '' K := by
  obtain ⟨_, _, hill⟩ := diff_body_9_10_illumination hK h_not_para A hS_inner hS_outer
  exact covering_of_illuminatesBoundary hK (by norm_num : 0 < 7) hill

end
end SharpNearCube
end Hadwiger3D
