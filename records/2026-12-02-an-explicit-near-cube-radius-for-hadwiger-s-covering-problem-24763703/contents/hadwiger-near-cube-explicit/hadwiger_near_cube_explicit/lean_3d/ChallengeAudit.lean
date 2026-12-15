import Challenge
import Mathlib

open Set
open scoped Pointwise

namespace ChallengeAudit

/-- The exact proposition asserted by `hadwiger_covering_3d` in `Challenge.lean`. -/
def ChallengeStatement : Prop :=
  ∀ (K : Set (EuclideanSpace ℝ (Fin 3))),
    IsCompact K →
    Convex ℝ K →
    (interior K).Nonempty →
      ∃ (r : ℝ), 0 < r ∧ r < 1 ∧
        ∃ (v : Fin 8 → EuclideanSpace ℝ (Fin 3)),
          K ⊆ ⋃ i : Fin 8, (fun x => r • x + v i) '' K

/-- Compile-time check that `ChallengeStatement` matches `_root_.hadwiger_covering_3d`. -/
example : ChallengeStatement := _root_.hadwiger_covering_3d

/-- Audit 1: The uniform-ratio statement in `Challenge.lean` implies the non-uniform-ratio
version with `r : Fin 8 → ℝ`, `∀ i, 0 < r i ∧ r i < 1`. -/
theorem hadwiger_covering_3d_implies_nonuniform :
    ChallengeStatement →
    ∀ (K : Set (EuclideanSpace ℝ (Fin 3))),
      IsCompact K →
      Convex ℝ K →
      (interior K).Nonempty →
        ∃ (r : Fin 8 → ℝ), (∀ i, 0 < r i ∧ r i < 1) ∧
          ∃ (v : Fin 8 → EuclideanSpace ℝ (Fin 3)),
            K ⊆ ⋃ i : Fin 8, (fun x => r i • x + v i) '' K := by
  intro h K hK_compact hK_convex hK_int
  obtain ⟨r, hr0, hr1, v, hcov⟩ := h K hK_compact hK_convex hK_int
  exact ⟨fun _ => r, fun _ => ⟨hr0, hr1⟩, v, hcov⟩

/-- Pointwise set-algebra identity for a single homothet `(fun x => r • x + v) '' K`. -/
lemma homothet_eq_pointwise
    (K : Set (EuclideanSpace ℝ (Fin 3))) (r : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    (fun x => r • x + v) '' K = (r • K) + {v} := by
  ext z
  simp only [mem_image, mem_add, mem_smul_set, mem_singleton_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨r • x, ⟨x, hx, rfl⟩, v, rfl, rfl⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, rfl, rfl⟩
    exact ⟨x, hx, rfl⟩

/-- Audit 2: The covering statement using `(fun x => r • x + v i) '' K` is equivalent
to the pointwise Minkowski-sum formulation `(r • K) + {v i}`. -/
theorem hadwiger_covering_3d_iff_pointwise :
    ChallengeStatement ↔
      ∀ (K : Set (EuclideanSpace ℝ (Fin 3))),
        IsCompact K →
        Convex ℝ K →
        (interior K).Nonempty →
          ∃ (r : ℝ), 0 < r ∧ r < 1 ∧
            ∃ (v : Fin 8 → EuclideanSpace ℝ (Fin 3)),
              K ⊆ ⋃ i : Fin 8, (r • K) + {v i} := by
  constructor
  · intro h K hKc hKcv hKi
    obtain ⟨r, hr0, hr1, v, hcov⟩ := h K hKc hKcv hKi
    refine ⟨r, hr0, hr1, v, ?_⟩
    simpa only [homothet_eq_pointwise] using hcov
  · intro h K hKc hKcv hKi
    obtain ⟨r, hr0, hr1, v, hcov⟩ := h K hKc hKcv hKi
    refine ⟨r, hr0, hr1, v, ?_⟩
    simpa only [← homothet_eq_pointwise] using hcov

/-- The identical Hadwiger covering statement formulated directly on `Fin 3 → ℝ`. -/
def PiStatement : Prop :=
  ∀ (K : Set (Fin 3 → ℝ)),
    IsCompact K →
    Convex ℝ K →
    (interior K).Nonempty →
      ∃ (r : ℝ), 0 < r ∧ r < 1 ∧
        ∃ (v : Fin 8 → (Fin 3 → ℝ)),
          K ⊆ ⋃ i : Fin 8, (fun x => r • x + v i) '' K

/-- Continuous linear equivalence between `EuclideanSpace ℝ (Fin 3)` and `Fin 3 → ℝ`,
built from `WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)` and its homeomorphism. -/
noncomputable def eucToPi : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] (Fin 3 → ℝ) :=
  (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toContinuousLinearEquiv

private lemma transport_covering
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃L[ℝ] F)
    (hE : ∀ (K : Set E), IsCompact K → Convex ℝ K → (interior K).Nonempty →
      ∃ (r : ℝ), 0 < r ∧ r < 1 ∧
        ∃ (v : Fin 8 → E), K ⊆ ⋃ i : Fin 8, (fun x => r • x + v i) '' K)
    (K : Set F) (hKc : IsCompact K) (hKcv : Convex ℝ K) (hKi : (interior K).Nonempty) :
    ∃ (r : ℝ), 0 < r ∧ r < 1 ∧
      ∃ (v : Fin 8 → F), K ⊆ ⋃ i : Fin 8, (fun x => r • x + v i) '' K := by
  let K' : Set E := e.symm '' K
  have hK'c : IsCompact K' := hKc.image e.symm.continuous
  have hK'cv : Convex ℝ K' := hKcv.linear_image e.symm.toLinearMap
  have hK'i : (interior K').Nonempty := by
    have h_eq : e.symm.toHomeomorph '' interior K = interior K' :=
      e.symm.toHomeomorph.image_interior K
    rw [← h_eq]
    exact hKi.image _
  obtain ⟨r, hr0, hr1, v, hcov⟩ := hE K' hK'c hK'cv hK'i
  refine ⟨r, hr0, hr1, fun i => e (v i), ?_⟩
  intro y hy
  have hy' : e.symm y ∈ K' := ⟨y, hy, rfl⟩
  have hmem := hcov hy'
  rw [mem_iUnion] at hmem ⊢
  obtain ⟨i, x', hx', hxeq⟩ := hmem
  obtain ⟨x, hx, rfl⟩ := hx'
  refine ⟨i, x, hx, ?_⟩
  have := congrArg e hxeq
  simpa [map_add, map_smul] using this

/-- Audit 3: `Challenge.hadwiger_covering_3d` on `EuclideanSpace ℝ (Fin 3)` is logically
equivalent to the exact same statement on `Fin 3 → ℝ`. -/
theorem hadwiger_covering_3d_equiv_pi : ChallengeStatement ↔ PiStatement := by
  constructor
  · intro h K hKc hKcv hKi
    exact transport_covering eucToPi h K hKc hKcv hKi
  · intro h K hKc hKcv hKi
    exact transport_covering eucToPi.symm h K hKc hKcv hKi

/-- The standard unit cube `[0, 1]³ ⊂ EuclideanSpace ℝ (Fin 3)`. -/
def unitCube01 : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x : EuclideanSpace ℝ (Fin 3) | ∀ i : Fin 3, 0 ≤ x i ∧ x i ≤ 1}

/-- The 8 vertices `{0, 1}³` of `unitCube01`, indexed by `Fin 3 → Bool`. -/
def cubeVertex (b : Fin 3 → Bool) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (fun j : Fin 3 => if b j then (1 : ℝ) else 0)

lemma cubeVertex_mem (b : Fin 3 → Bool) : cubeVertex b ∈ unitCube01 := by
  intro j
  change 0 ≤ (if b j then (1 : ℝ) else 0) ∧ (if b j then (1 : ℝ) else 0) ≤ 1
  cases b j <;> norm_num

lemma unitCube01_isCompact : IsCompact unitCube01 := by
  have hpi : IsCompact (Set.pi Set.univ (fun _ : Fin 3 => Set.Icc (0 : ℝ) 1)) :=
    isCompact_univ_pi (fun _ => isCompact_Icc)
  have heq : unitCube01 = eucToPi.toHomeomorph ⁻¹'
      (Set.pi Set.univ (fun _ : Fin 3 => Set.Icc (0 : ℝ) 1)) := by
    ext x
    simp [unitCube01, eucToPi, Pi.le_def, forall_and]
  rw [heq]
  exact eucToPi.toHomeomorph.isCompact_preimage.mpr hpi

lemma unitCube01_convex : Convex ℝ unitCube01 := by
  intro x hx y hy a b ha hb hab j
  have hxj := hx j
  have hyj := hy j
  change 0 ≤ a * x j + b * y j ∧ a * x j + b * y j ≤ 1
  constructor
  · nlinarith
  · nlinarith

lemma unitCube01_interior_nonempty : (interior unitCube01).Nonempty := by
  let c : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (fun _ : Fin 3 => (1 / 2 : ℝ))
  refine ⟨c, mem_interior.mpr ⟨Metric.ball c (1 / 2), ?_, Metric.isOpen_ball,
    Metric.mem_ball_self (by norm_num)⟩⟩
  intro x hx j
  have hdist : ‖x - c‖ < 1 / 2 := by
    simpa [Metric.mem_ball, dist_eq_norm] using hx
  have hcoord : ‖(x - c) j‖ ≤ ‖x - c‖ := PiLp.norm_apply_le (x - c) j
  have habs : |x j - 1 / 2| < 1 / 2 := by
    have : |(x - c) j| < 1 / 2 := by
      simpa [Real.norm_eq_abs] using lt_of_le_of_lt hcoord hdist
    simpa [c] using this
  rw [abs_lt] at habs
  constructor <;> linarith

/-- Audit 4 (sharpness & non-vacuity): The unit cube `[0, 1]³` satisfies all hypotheses of
`hadwiger_covering_3d` and cannot be covered by 7 smaller positive homothets (even with
non-uniform ratios `r : Fin 7 → ℝ`). -/
theorem unitCube_not_covered_by_seven :
    let K : Set (EuclideanSpace ℝ (Fin 3)) := {x | ∀ i : Fin 3, 0 ≤ x i ∧ x i ≤ 1}
    IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty ∧
      ¬ ∃ (r : Fin 7 → ℝ), (∀ i, 0 < r i ∧ r i < 1) ∧
        ∃ (v : Fin 7 → EuclideanSpace ℝ (Fin 3)),
          K ⊆ ⋃ i : Fin 7, (fun x => r i • x + v i) '' K := by
  refine ⟨unitCube01_isCompact, unitCube01_convex, unitCube01_interior_nonempty, ?_⟩
  rintro ⟨r, hr, v, hcov⟩
  have hchoice : ∀ b : Fin 3 → Bool,
      ∃ i : Fin 7, cubeVertex b ∈ (fun x => r i • x + v i) '' unitCube01 := by
    intro b
    have hmem : cubeVertex b ∈ ⋃ i : Fin 7, (fun x => r i • x + v i) '' unitCube01 :=
      hcov (cubeVertex_mem b)
    exact mem_iUnion.mp hmem
  choose f hf using hchoice
  have hcard : Fintype.card (Fin 7) < Fintype.card (Fin 3 → Bool) := by
    simp
  obtain ⟨b₁, b₂, hne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have hexj : ∃ j : Fin 3, b₁ j ≠ b₂ j := by
    by_contra h
    push Not at h
    exact hne (funext h)
  obtain ⟨j, hj⟩ := hexj
  let i : Fin 7 := f b₁
  obtain ⟨x₁, hx₁, hxeq₁⟩ := hf b₁
  obtain ⟨x₂, hx₂, hxeq₂⟩ := hfeq ▸ hf b₂
  have hdiff_lhs : |(cubeVertex b₁) j - (cubeVertex b₂) j| = 1 := by
    change |(if b₁ j then (1 : ℝ) else 0) - (if b₂ j then (1 : ℝ) else 0)| = 1
    cases hb₁ : b₁ j <;> cases hb₂ : b₂ j
    · exact absurd (hb₁.trans hb₂.symm) hj
    · norm_num
    · norm_num
    · exact absurd (hb₁.trans hb₂.symm) hj
  have hcoord₁ : r i * x₁ j + v i j = (cubeVertex b₁) j := by
    have := congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z j) hxeq₁
    simpa using this
  have hcoord₂ : r i * x₂ j + v i j = (cubeVertex b₂) j := by
    have := congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z j) hxeq₂
    simpa using this
  have hdiff_rhs : (cubeVertex b₁) j - (cubeVertex b₂) j = r i * (x₁ j - x₂ j) := by
    linarith
  have hxj₁ := hx₁ j
  have hxj₂ := hx₂ j
  have hx_bound : |x₁ j - x₂ j| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith
  have hri := hr i
  have hle : |(cubeVertex b₁) j - (cubeVertex b₂) j| ≤ r i := by
    rw [hdiff_rhs, abs_mul, abs_of_pos hri.1]
    nlinarith
  linarith

/-- Complementary sharpness witness: `[0, 1]³` IS covered by 8 smaller positive homothets
with uniform ratio `r = 2 / 3`. -/
theorem unitCube_covered_by_eight :
    ∃ (r : ℝ), 0 < r ∧ r < 1 ∧
      ∃ (v : Fin 8 → EuclideanSpace ℝ (Fin 3)),
        unitCube01 ⊆ ⋃ i : Fin 8, (fun x => r • x + v i) '' unitCube01 := by
  let e : (Fin 3 → Bool) ≃ Fin 8 := Fintype.equivFinOfCardEq (by simp)
  refine ⟨2 / 3, by norm_num, by norm_num, fun i => (1 / 3 : ℝ) • cubeVertex (e.symm i), ?_⟩
  intro x hx
  let b : Fin 3 → Bool := fun j => decide (1 / 2 ≤ x j)
  rw [mem_iUnion]
  refine ⟨e b, ?_⟩
  let y : EuclideanSpace ℝ (Fin 3) :=
    WithLp.toLp 2 (fun j : Fin 3 => (3 / 2 : ℝ) * (x j - (1 / 3 : ℝ) * (if b j then 1 else 0)))
  refine ⟨y, ?_, ?_⟩
  · intro j
    have hxj := hx j
    change 0 ≤ (3 / 2 : ℝ) * (x j - (1 / 3 : ℝ) * (if b j then 1 else 0)) ∧
      (3 / 2 : ℝ) * (x j - (1 / 3 : ℝ) * (if b j then 1 else 0)) ≤ 1
    simp only [b]
    by_cases h : (1 / 2 : ℝ) ≤ x j
    · simp only [decide_eq_true_eq.mpr h, ↓reduceIte]
      constructor <;> linarith
    · simp only [decide_eq_false h, Bool.false_eq_true, ↓reduceIte]
      constructor <;> linarith
  · ext j
    simp only [Equiv.symm_apply_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    change (2 / 3 : ℝ) * ((3 / 2 : ℝ) * (x j - (1 / 3 : ℝ) * (if b j then 1 else 0))) +
      (1 / 3 : ℝ) * (if b j then 1 else 0) = x j
    ring

end ChallengeAudit
