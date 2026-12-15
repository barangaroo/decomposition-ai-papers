import Solution.Lassak.DualIllum
import Solution.SegmentFree

open Set Metric Filter Finset
open scoped ENNReal Topology Pointwise

namespace Hadwiger3D
namespace Lassak

noncomputable section

/-! ### Central symmetry of the radial shadow curve -/

lemma symm_zero_mem_interior {K : Set R3} (hK : IsConvexBody K)
    (hsymm : ∀ x, x ∈ K ↔ -x ∈ K) : (0 : R3) ∈ interior K := by
  obtain ⟨p, hp⟩ := hK.interior_nonempty
  have hneg : -p ∈ interior K := by
    have heq : (Homeomorph.neg R3) '' K = K := by
      ext y; simp only [Set.mem_image]
      exact ⟨fun ⟨x, hx, hxy⟩ => by change -x = y at hxy; exact hxy ▸ (hsymm x).mp hx,
        fun hy => ⟨-y, (hsymm y).mp hy, neg_neg y⟩⟩
    have h1 := (Homeomorph.neg R3).image_interior K
    rw [heq] at h1
    rw [← h1]
    exact ⟨p, hp, rfl⟩
  have h0 : (0 : R3) = (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • (-p) := by
    rw [smul_neg, add_neg_cancel]
  rw [h0]
  exact hK.convex_interior hp hneg (by norm_num) (by norm_num) (by norm_num)

lemma halvedDiff_eq_self_of_symm {K : Set R3} (hK : IsConvexBody K)
    (hsymm : ∀ x, x ∈ K ↔ -x ∈ K) : halvedDiff K = K := by
  ext z
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    have hny : -y ∈ K := (hsymm y).mp hy
    have heq : (1 / 2 : ℝ) • (x - y) = (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • (-y) := by
      rw [smul_sub, smul_neg, sub_eq_add_neg]
    rw [heq]
    exact hK.convex hx hny (by norm_num) (by norm_num) (by norm_num)
  · intro hz
    exact ⟨z, hz, -z, (hsymm z).mp hz, by rw [sub_neg_eq_add, ← two_smul ℝ z, smul_smul]; norm_num⟩

lemma piW_symm {K : Set R3} (hsymm : ∀ x, x ∈ K ↔ -x ∈ K) (w : R3) (p : Perp w) :
    p ∈ piW w '' K ↔ -p ∈ piW w '' K := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨-x, (hsymm x).mp hx, map_neg (piW w) x⟩
  · rintro ⟨x, hx, hpx⟩
    exact ⟨-x, (hsymm x).mp hx, by rw [map_neg, hpx, neg_neg]⟩

lemma gauge_neg_of_symm {E : Type*} [AddCommGroup E] [Module ℝ E]
    {C : Set E} (hsymm : ∀ x, x ∈ C ↔ -x ∈ C) (v : E) :
    gauge C (-v) = gauge C v := by
  have heq : {r : ℝ | 0 < r ∧ -v ∈ r • C} = {r : ℝ | 0 < r ∧ v ∈ r • C} := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_smul_set]
    constructor
    · rintro ⟨hr, x, hx, hrx⟩
      exact ⟨hr, -x, (hsymm x).mp hx, by rw [smul_neg, hrx, neg_neg]⟩
    · rintro ⟨hr, x, hx, hrx⟩
      exact ⟨hr, -x, (hsymm x).mp hx, by rw [smul_neg, hrx]⟩
  unfold gauge
  rw [heq]

lemma radialShadowProj_add_pi {K : Set R3} (hsymm : ∀ x, x ∈ K ↔ -x ∈ K)
    (w : R3) (e1 e2 : Perp w) (θ : ℝ) :
    radialShadowProj K w e1 e2 (θ + Real.pi) = -radialShadowProj K w e1 e2 θ := by
  unfold radialShadowProj uVec
  rw [Real.cos_add_pi, Real.sin_add_pi]
  have hneg : (-Real.cos θ) • e1 + (-Real.sin θ) • e2 = -(Real.cos θ • e1 + Real.sin θ • e2) := by
    rw [neg_smul, neg_smul, neg_add]
  rw [hneg, gauge_neg_of_symm (piW_symm hsymm w), smul_neg]

lemma radialShadowCurve_add_pi {K : Set R3} (hK : IsConvexBody K) (h0 : (0 : R3) ∈ interior K)
    (hsymm : ∀ x, x ∈ K ↔ -x ∈ K) {w : S2} (hw : w ∈ segmentFreeSet K)
    {e1 e2 : Perp w.1} (horth : IsOrthonormalPair e1 e2) (θ : ℝ) :
    radialShadowCurve K w.1 e1 e2 (θ + Real.pi) = -radialShadowCurve K w.1 e1 e2 θ := by
  have hspec := radialShadowCurve_spec hK h0 hw horth
  have hmem1 : radialShadowCurve K w.1 e1 e2 (θ + Real.pi) ∈ K := by
    have hfr := (hspec.2.2.1 (θ + Real.pi)).1.1
    rw [convexBody_frontier_eq hK] at hfr; exact hfr.1
  have hmem2 : radialShadowCurve K w.1 e1 e2 θ ∈ K := by
    have hfr := (hspec.2.2.1 θ).1.1
    rw [convexBody_frontier_eq hK] at hfr; exact hfr.1
  have huniq := shadowBoundary_fiber_unique hK hw (hspec.2.2.2.2 (θ + Real.pi))
  refine huniq.unique ⟨hmem1, (hspec.2.2.1 (θ + Real.pi)).2⟩ ⟨(hsymm _).mp hmem2, ?_⟩
  rw [map_neg, (hspec.2.2.1 θ).2, radialShadowProj_add_pi hsymm]

lemma radialShadowCurve_add_two_pi {K : Set R3} (hK : IsConvexBody K) (h0 : (0 : R3) ∈ interior K)
    (hsymm : ∀ x, x ∈ K ↔ -x ∈ K) {w : S2} (hw : w ∈ segmentFreeSet K)
    {e1 e2 : Perp w.1} (horth : IsOrthonormalPair e1 e2) (θ : ℝ) :
    radialShadowCurve K w.1 e1 e2 (θ + 2 * Real.pi) = radialShadowCurve K w.1 e1 e2 θ := by
  have heq : θ + 2 * Real.pi = (θ + Real.pi) + Real.pi := by ring
  rw [heq, radialShadowCurve_add_pi hK h0 hsymm hw horth,
    radialShadowCurve_add_pi hK h0 hsymm hw horth, neg_neg]

lemma curveVar_shift_pi {K : Set R3} (hsymm : ∀ x, x ∈ K ↔ -x ∈ K)
    {γ : ℝ → R3} (hγ : ∀ θ, γ (θ + Real.pi) = -γ θ) (a b : ℝ) :
    curveVar K γ (a + Real.pi) (b + Real.pi) = curveVar K γ a b := by
  apply le_antisymm
  · rw [curveVar_le_iff]
    intro n t ht htab
    let t' : Fin (n + 1) → ℝ := fun i => t i - Real.pi
    have ht'_mono : Monotone t' := fun i j hij => sub_le_sub_right (ht hij) _
    have ht'_mem : ∀ i, t' i ∈ Set.Icc a b := fun i =>
      ⟨by linarith [(htab i).1], by linarith [(htab i).2]⟩
    have hsum : ∑ i : Fin n, ENNReal.ofReal (gauge K (γ (t i.succ) - γ (t i.castSucc))) =
        ∑ i : Fin n, ENNReal.ofReal (gauge K (γ (t' i.succ) - γ (t' i.castSucc))) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have h1 : t i.succ = t' i.succ + Real.pi := by simp [t']
      have h2 : t i.castSucc = t' i.castSucc + Real.pi := by simp [t']
      rw [h1, h2, hγ, hγ]
      have hsub : -γ (t' i.succ) - -γ (t' i.castSucc) = -(γ (t' i.succ) - γ (t' i.castSucc)) := by abel
      rw [hsub, gauge_neg_of_symm hsymm]
    rw [hsum]
    exact curveVar_sum_le K γ ht'_mono ht'_mem
  · rw [curveVar_le_iff]
    intro n t ht htab
    let t' : Fin (n + 1) → ℝ := fun i => t i + Real.pi
    have ht'_mono : Monotone t' := fun i j hij => by dsimp only [t']; linarith [ht hij]
    have ht'_mem : ∀ i, t' i ∈ Set.Icc (a + Real.pi) (b + Real.pi) := fun i =>
      ⟨by dsimp only [t']; linarith [(htab i).1], by dsimp only [t']; linarith [(htab i).2]⟩
    have hsum : ∑ i : Fin n, ENNReal.ofReal (gauge K (γ (t i.succ) - γ (t i.castSucc))) =
        ∑ i : Fin n, ENNReal.ofReal (gauge K (γ (t' i.succ) - γ (t' i.castSucc))) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [t', hγ]
      have hsub : -γ (t i.succ) - -γ (t i.castSucc) = -(γ (t i.succ) - γ (t i.castSucc)) := by abel
      rw [hsub, gauge_neg_of_symm hsymm]
    rw [hsum]
    exact curveVar_sum_le K γ ht'_mono ht'_mem

lemma curveVar_period_eq {K : Set R3} (hK : IsConvexBody K) (h0 : (0 : R3) ∈ interior K)
    (hsymm : ∀ x, x ∈ K ↔ -x ∈ K)
    {γ : ℝ → R3} (hγ : ∀ θ, γ (θ + Real.pi) = -γ θ) (t₀ : ℝ) :
    curveVar K γ t₀ (t₀ + Real.pi) + curveVar K γ t₀ (t₀ + Real.pi) =
      curveVar K γ 0 (2 * Real.pi) := by
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hshift_k : ∀ (k : ℤ) (a b : ℝ),
      curveVar K γ (a + (k : ℝ) * Real.pi) (b + (k : ℝ) * Real.pi) = curveVar K γ a b := by
    intro k a b
    induction k using Int.induction_on with
    | zero => simp
    | succ n ih =>
      have h1 : a + ((n : ℤ) + 1 : ℤ) * Real.pi = (a + (n : ℝ) * Real.pi) + Real.pi := by push_cast; ring
      have h2 : b + ((n : ℤ) + 1 : ℤ) * Real.pi = (b + (n : ℝ) * Real.pi) + Real.pi := by push_cast; ring
      rw [h1, h2, curveVar_shift_pi hsymm hγ]; exact ih
    | pred n ih =>
      have h1 : a + ((-(n : ℤ) - 1 : ℤ) : ℝ) * Real.pi + Real.pi = a + ((-(n : ℤ) : ℤ) : ℝ) * Real.pi := by
        push_cast; ring
      have h2 : b + ((-(n : ℤ) - 1 : ℤ) : ℝ) * Real.pi + Real.pi = b + ((-(n : ℤ) : ℤ) : ℝ) * Real.pi := by
        push_cast; ring
      rw [← curveVar_shift_pi hsymm hγ, h1, h2]; exact ih
  -- Shift t₀ into `[0, π)` by subtracting `k * π`
  let k : ℤ := ⌊t₀ / Real.pi⌋
  let s : ℝ := t₀ - (k : ℝ) * Real.pi
  have hs0 : 0 ≤ s := by
    dsimp only [s, k]
    have := Int.floor_le (t₀ / Real.pi)
    rw [le_div_iff₀ hpi] at this
    linarith
  have hs1 : s < Real.pi := by
    dsimp only [s, k]
    have := Int.lt_floor_add_one (t₀ / Real.pi)
    rw [div_lt_iff₀ hpi] at this
    linarith
  have hteq : curveVar K γ t₀ (t₀ + Real.pi) = curveVar K γ s (s + Real.pi) := by
    have h1 : t₀ = s + (k : ℝ) * Real.pi := by dsimp only [s]; ring
    have h2 : s + (k : ℝ) * Real.pi + Real.pi = (s + Real.pi) + (k : ℝ) * Real.pi := by ring
    rw [h1, h2, hshift_k k s (s + Real.pi)]
  rw [hteq]
  have h1 : curveVar K γ s (s + Real.pi) = curveVar K γ s Real.pi + curveVar K γ Real.pi (s + Real.pi) :=
    curveVar_add hK h0 γ hs1.le (by linarith)
  have h2 : curveVar K γ Real.pi (s + Real.pi) = curveVar K γ 0 s := by
    have := curveVar_shift_pi hsymm hγ 0 s
    simpa [add_comm] using this
  have h3 : curveVar K γ 0 Real.pi = curveVar K γ 0 s + curveVar K γ s Real.pi :=
    curveVar_add hK h0 γ hs0 hs1.le
  have h4 : curveVar K γ 0 (2 * Real.pi) = curveVar K γ 0 Real.pi + curveVar K γ Real.pi (2 * Real.pi) :=
    curveVar_add hK h0 γ hpi.le (by linarith)
  have h5 : curveVar K γ Real.pi (2 * Real.pi) = curveVar K γ 0 Real.pi := by
    have := curveVar_shift_pi hsymm hγ 0 Real.pi
    have h2pi : Real.pi + Real.pi = 2 * Real.pi := by ring
    simpa [h2pi] using this
  rw [h4, h5, h3, h1, h2, add_comm (curveVar K γ s Real.pi) (curveVar K γ 0 s)]

/-! ### Lemma 2: Flat-Side Affineness -/

/-- Lemma 2: If a segment `[p₁, p₂]` lies in `∂_{w⊥}(π_w(K))` and `x₁, x₂ ∈ K` lift `p₁, p₂`,
then `(1 - t) • x₁ + t • x₂` is the unique point of `K` lifting `(1 - t) • p₁ + t • p₂`. -/
lemma flat_side_affine {K : Set R3} (hK : IsConvexBody K) {w : S2} (hw : w ∈ segmentFreeSet K)
    {x₁ x₂ x : R3} (hx₁ : x₁ ∈ K) (hx₂ : x₂ ∈ K) (hx : x ∈ K)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hproj_eq : piW w.1 x = (1 - t) • piW w.1 x₁ + t • piW w.1 x₂)
    (hproj_fr : piW w.1 x ∈ frontier (piW w.1 '' K)) :
    x = (1 - t) • x₁ + t • x₂ := by
  have hcombo_K : (1 - t) • x₁ + t • x₂ ∈ K :=
    hK.convex hx₁ hx₂ (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t)
  have hcombo_proj : piW w.1 ((1 - t) • x₁ + t • x₂) = piW w.1 x := by
    rw [map_add, map_smul, map_smul, hproj_eq]
  have huniq := shadowBoundary_fiber_unique hK hw hproj_fr
  exact huniq.unique ⟨hx, rfl⟩ ⟨hcombo_K, hcombo_proj⟩

/-! ### Lemma 1: Planar Shadow Boundary admits 2-pair illumination -/

/-- Every centrally symmetric convex body `D ⊂ w⊥` (`0 ∈ int D`) is illuminated by 2 opposite pairs
of directions in `w⊥`. -/
lemma two_pair_illuminate_2d {w : S2} {D : Set (Perp w.1)}
    (hD_comp : IsCompact D) (_hD_conv : Convex ℝ D) (_h0D : (0 : Perp w.1) ∈ interior D)
    (hD_symm : ∀ p, p ∈ D ↔ -p ∈ D)
    {e1 e2 : Perp w.1} (horth : IsOrthonormalPair e1 e2) :
    ∃ v₁ v₂ : Perp w.1, v₁ ≠ 0 ∧ v₂ ≠ 0 ∧
      ∀ p ∈ frontier D,
        (∀ q : Perp w.1, (∀ z ∈ D, inner ℝ q z ≤ 1) → inner ℝ q p = 1 → inner ℝ q v₁ < 0) ∨
        (∀ q : Perp w.1, (∀ z ∈ D, inner ℝ q z ≤ 1) → inner ℝ q p = 1 → inner ℝ q (-v₁) < 0) ∨
        (∀ q : Perp w.1, (∀ z ∈ D, inner ℝ q z ≤ 1) → inner ℝ q p = 1 → inner ℝ q v₂ < 0) ∨
        (∀ q : Perp w.1, (∀ z ∈ D, inner ℝ q z ≤ 1) → inner ℝ q p = 1 → inner ℝ q (-v₂) < 0) := by
  have he1_ne : e1 ≠ 0 := fun h => by have := horth.1; rw [h, norm_zero] at this; norm_num at this
  have he2_ne : e2 ≠ 0 := fun h => by have := horth.2.1; rw [h, norm_zero] at this; norm_num at this
  -- Every vector `z ∈ Perp w` expands in the orthonormal basis `(e1, e2)`
  have hexpand : ∀ z : Perp w.1, z = inner ℝ e1 z • e1 + inner ℝ e2 z • e2 := by
    intro z
    have hdiff_perp : ∀ a : Perp w.1, inner ℝ e1 a = 0 → inner ℝ e2 a = 0 → a = 0 := by
      intro a ha1 ha2
      -- Dimension of `Perp w` is 2, and `{e1, e2}` is an orthonormal basis!
      have hfin : Module.finrank ℝ (Perp w.1) = 2 := by
        have h1 := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ ({w.1} : Set R3))
        have hR3 : Module.finrank ℝ R3 = 3 := finrank_euclideanSpace_fin
        have hspan : Module.finrank ℝ (Submodule.span ℝ ({w.1} : Set R3)) = 1 := by
          have hw_ne : w.1 ≠ 0 := fun h => by
            have := mem_sphere_zero_iff_norm.mp w.2; rw [h, norm_zero] at this; norm_num at this
          exact finrank_span_singleton hw_ne
        change Module.finrank ℝ (Submodule.span ℝ ({w.1} : Set R3)) +
          Module.finrank ℝ (Perp w.1) = Module.finrank ℝ R3 at h1
        omega
      have horth21 : inner ℝ e2 e1 = 0 := by rw [real_inner_comm, horth.2.2]
      have hli : LinearIndependent ℝ ![e1, e2] := by
        rw [Fintype.linearIndependent_iff]
        intro g hg
        have h1 := congrArg (inner ℝ e1) hg
        have h2 := congrArg (inner ℝ e2) hg
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
          horth.1, horth.2.1, horth.2.2, horth21, inner_zero_right] at h1 h2
        intro i
        match i with
        | 0 => linarith
        | 1 => linarith
      have hspan_top : Submodule.span ℝ (Set.range ![e1, e2]) = ⊤ := by
        apply Submodule.eq_top_of_finrank_eq
        rw [finrank_span_eq_card hli, Fintype.card_fin, hfin]
      have ha_mem : a ∈ Submodule.span ℝ (Set.range ![e1, e2]) := hspan_top ▸ Submodule.mem_top
      rw [Submodule.mem_span_range_iff_exists_fun] at ha_mem
      obtain ⟨c, hc⟩ := ha_mem
      have hc1 : c 0 = 0 := by
        have h := congrArg (inner ℝ e1) hc
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
          horth.1, horth.2.2, ha1] at h
        linarith
      have hc2 : c 1 = 0 := by
        have h := congrArg (inner ℝ e2) hc
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
          horth.2.1, horth21, ha2] at h
        linarith
      rw [← hc, Fin.sum_univ_two, hc1, hc2]; simp
    have horth21 : inner ℝ e2 e1 = 0 := by rw [real_inner_comm, horth.2.2]
    apply sub_eq_zero.mp
    apply hdiff_perp
    · simp only [inner_sub_right, inner_add_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, horth.1, horth.2.2]; ring
    · simp only [inner_sub_right, inner_add_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, horth.2.1, horth21]; ring
  have horth21 : inner ℝ e2 e1 = 0 := by rw [real_inner_comm, horth.2.2]
  -- 90-degree rotation in `Perp w`: `rot z` is orthogonal to `z` with same norm
  let rot : Perp w.1 → Perp w.1 := fun z => (-inner ℝ e2 z) • e1 + (inner ℝ e1 z) • e2
  have hrot_orth : ∀ z : Perp w.1, inner ℝ z (rot z) = 0 := fun z => by
    conv_lhs => rw [hexpand z]
    simp only [rot, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, horth.1, horth.2.1, horth.2.2, horth21]
    ring
  have hrot_ne : ∀ z : Perp w.1, z ≠ 0 → rot z ≠ 0 := fun z hz h0 => by
    apply hz
    have h1 := congrArg (inner ℝ e1) h0
    have h2 := congrArg (inner ℝ e2) h0
    simp only [rot, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      horth.1, horth.2.1, horth.2.2, horth21, inner_zero_right] at h1 h2
    rw [hexpand z]
    have ha : inner ℝ e1 z = 0 := by linarith
    have hb : inner ℝ e2 z = 0 := by linarith
    rw [ha, hb]; simp
  have hcollinear_of_orth_rot : ∀ (v q : Perp w.1), v ≠ 0 → inner ℝ q (rot v) = 0 →
      ∃ lam : ℝ, q = lam • v := by
    intro v q hv hq
    have hvnorm : inner ℝ e1 v ^ 2 + inner ℝ e2 v ^ 2 ≠ 0 := by
      intro h0
      apply hv
      have h1 : inner ℝ e1 v = 0 := by nlinarith [sq_nonneg (inner ℝ e1 v), sq_nonneg (inner ℝ e2 v)]
      have h2 : inner ℝ e2 v = 0 := by nlinarith [sq_nonneg (inner ℝ e1 v), sq_nonneg (inner ℝ e2 v)]
      rw [hexpand v, h1, h2]; simp
    have hdet : inner ℝ e1 q * (-inner ℝ e2 v) + inner ℝ e2 q * inner ℝ e1 v = 0 := by
      rw [hexpand q] at hq
      simp only [rot, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq, horth.1, horth.2.1, horth.2.2, horth21] at hq
      linarith
    let lam : ℝ := (inner ℝ e1 q * inner ℝ e1 v + inner ℝ e2 q * inner ℝ e2 v) /
      (inner ℝ e1 v ^ 2 + inner ℝ e2 v ^ 2)
    refine ⟨lam, ?_⟩
    rw [hexpand q, hexpand v, smul_add, smul_smul, smul_smul]
    congr 1
    · congr 1; dsimp only [lam]; field_simp [hvnorm]; linear_combination -inner ℝ e2 v * hdet
    · congr 1; dsimp only [lam]; field_simp [hvnorm]; linear_combination inner ℝ e1 v * hdet
  -- Case split: does some `p₁ ∈ frontier D` have two distinct supporting functionals?
  by_cases hcorner : ∃ p₁ ∈ frontier D, ∃ q₁ q₂ : Perp w.1,
      (∀ z ∈ D, inner ℝ q₁ z ≤ 1) ∧ inner ℝ q₁ p₁ = 1 ∧
      (∀ z ∈ D, inner ℝ q₂ z ≤ 1) ∧ inner ℝ q₂ p₁ = 1 ∧ q₁ ≠ q₂
  · obtain ⟨p₁, hp₁_fr, q₁, q₂, hq₁D, hq₁p, hq₂D, hq₂p, hqne⟩ := hcorner
    have hp₁_ne : p₁ ≠ 0 := fun h => by rw [h, inner_zero_right] at hq₁p; norm_num at hq₁p
    let v_mid : Perp w.1 := (1 / 2 : ℝ) • (q₁ + q₂)
    have hvmid_p₁ : inner ℝ v_mid p₁ = 1 := by
      dsimp only [v_mid]; rw [real_inner_smul_left, inner_add_left, hq₁p, hq₂p]; ring
    have hvmid_ne : v_mid ≠ 0 := fun h => by rw [h, inner_zero_left] at hvmid_p₁; norm_num at hvmid_p₁
    have hvmid_D : ∀ z ∈ D, inner ℝ v_mid z ≤ 1 := fun z hz => by
      dsimp only [v_mid]; rw [real_inner_smul_left, inner_add_left]; linarith [hq₁D z hz, hq₂D z hz]
    -- `q₁` and `q₂` are linearly independent, so `q₁ · p = 1 ∧ q₂ · p = 1 → p = p₁`
    have huniq_p₁ : ∀ p : Perp w.1, inner ℝ q₁ p = 1 → inner ℝ q₂ p = 1 → p = p₁ := by
      intro p hp1 hp2
      by_contra hne
      let d : Perp w.1 := p - p₁
      have hd_ne : d ≠ 0 := sub_ne_zero.mpr hne
      have hd1 : inner ℝ q₁ d = 0 := by simp [d, inner_sub_right, hp1, hq₁p]
      have hd2 : inner ℝ q₂ d = 0 := by simp [d, inner_sub_right, hp2, hq₂p]
      -- In 2D, any two vectors orthogonal to `d ≠ 0` are proportional
      have hrot_d_ne : rot d ≠ 0 := hrot_ne d hd_ne
      have hrot_rot : rot (rot d) = -d := by
        have h1 : inner ℝ e1 (rot d) = -inner ℝ e2 d := by
          simp only [rot, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
            horth.1, horth.2.2]; ring
        have h2 : inner ℝ e2 (rot d) = inner ℝ e1 d := by
          simp only [rot, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
            horth.2.1, horth21]; ring
        dsimp only [rot]; rw [h1, h2]
        conv_rhs => rw [hexpand d]
        simp only [neg_smul, neg_add]
      have hq1_orth : inner ℝ q₁ (rot (rot d)) = 0 := by rw [hrot_rot, inner_neg_right, hd1, neg_zero]
      have hq2_orth : inner ℝ q₂ (rot (rot d)) = 0 := by rw [hrot_rot, inner_neg_right, hd2, neg_zero]
      obtain ⟨c₁, hc₁⟩ := hcollinear_of_orth_rot (rot d) q₁ hrot_d_ne hq1_orth
      obtain ⟨c₂, hc₂⟩ := hcollinear_of_orth_rot (rot d) q₂ hrot_d_ne hq2_orth
      have hc₁_ne : c₁ ≠ 0 := fun h => by
        rw [h, zero_smul] at hc₁; rw [hc₁, inner_zero_left] at hq₁p; norm_num at hq₁p
      have hrat : q₂ = (c₂ / c₁) • q₁ := by
        rw [hc₁, hc₂, smul_smul, div_mul_cancel₀ _ hc₁_ne]
      have h1 : c₂ / c₁ = 1 := by
        have := hq₂p; rw [hrat, real_inner_smul_left, hq₁p, mul_one] at this; exact this
      rw [h1, one_smul] at hrat
      exact hqne hrat.symm
    let u₁ : Perp w.1 := -p₁
    let u₂ : Perp w.1 := rot v_mid
    refine ⟨u₁, u₂, neg_ne_zero.mpr hp₁_ne, hrot_ne v_mid hvmid_ne, ?_⟩
    intro p hp_fr
    have hpD : p ∈ D := (hD_comp.isClosed.frontier_eq ▸ hp_fr).1
    have hp₁D : p₁ ∈ D := (hD_comp.isClosed.frontier_eq ▸ hp₁_fr).1
    by_cases hp_pos : p = p₁
    · left; intro q _ hqp; subst hp_pos; simp [u₁, inner_neg_right, hqp]
    · by_cases hp_neg : p = -p₁
      · right; left; intro q _ hqp; subst hp_neg
        have : inner ℝ q p₁ = -1 := by rw [inner_neg_right] at hqp; linarith
        simp [u₁, neg_neg, this]
      · -- Show `inner q u₂ ≠ 0` for every supporting functional `q` at `p`
        have hne0 : ∀ q : Perp w.1, (∀ z ∈ D, inner ℝ q z ≤ 1) → inner ℝ q p = 1 →
            inner ℝ q u₂ ≠ 0 := by
          intro q hqD hqp h0
          obtain ⟨lam, hlam⟩ := hcollinear_of_orth_rot v_mid q hvmid_ne h0
          have hlam_ne : lam ≠ 0 := fun h => by
            rw [h, zero_smul] at hlam; rw [hlam, inner_zero_left] at hqp; norm_num at hqp
          rcases lt_or_gt_of_ne hlam_ne with hneg | hpos
          · -- `lam < 0`: then `(-lam) > 0` and `-p ∈ D` gives `p = -p₁`
            have hnpD : -p ∈ D := (hD_symm p).mp hpD
            have h1 : (-lam) * inner ℝ v_mid (-p) = 1 := by
              rw [hlam, real_inner_smul_left] at hqp
              rw [inner_neg_right]; linarith
            have h2 : (-lam) ≤ 1 := by
              have hle := hqD (-p₁) ((hD_symm p₁).mp hp₁D)
              rw [hlam, real_inner_smul_left, inner_neg_right, hvmid_p₁] at hle
              linarith
            have h3 : inner ℝ v_mid (-p) ≤ 1 := hvmid_D (-p) hnpD
            have hlam_eq : -lam = 1 := by nlinarith
            have hvmid_np : inner ℝ v_mid (-p) = 1 := by nlinarith
            have hq1_np : inner ℝ q₁ (-p) = 1 := by
              dsimp only [v_mid] at hvmid_np; rw [real_inner_smul_left, inner_add_left] at hvmid_np
              linarith [hq₁D (-p) hnpD, hq₂D (-p) hnpD]
            have hq2_np : inner ℝ q₂ (-p) = 1 := by
              dsimp only [v_mid] at hvmid_np; rw [real_inner_smul_left, inner_add_left] at hvmid_np
              linarith [hq₁D (-p) hnpD, hq₂D (-p) hnpD]
            have := huniq_p₁ (-p) hq1_np hq2_np
            exact hp_neg (by rw [← this, neg_neg])
          · have h1 : lam * inner ℝ v_mid p = 1 := by
              rw [hlam, real_inner_smul_left] at hqp; exact hqp
            have h2 : lam ≤ 1 := by
              have hle := hqD p₁ hp₁D
              rw [hlam, real_inner_smul_left, hvmid_p₁, mul_one] at hle; exact hle
            have h3 : inner ℝ v_mid p ≤ 1 := hvmid_D p hpD
            have hvmid_p : inner ℝ v_mid p = 1 := by nlinarith
            have hq1_p : inner ℝ q₁ p = 1 := by
              dsimp only [v_mid] at hvmid_p; rw [real_inner_smul_left, inner_add_left] at hvmid_p
              linarith [hq₁D p hpD, hq₂D p hpD]
            have hq2_p : inner ℝ q₂ p = 1 := by
              dsimp only [v_mid] at hvmid_p; rw [real_inner_smul_left, inner_add_left] at hvmid_p
              linarith [hq₁D p hpD, hq₂D p hpD]
            exact hp_pos (huniq_p₁ p hq1_p hq2_p)
        -- By convexity of supporting functionals at `p`, `inner · u₂` has constant strict sign!
        by_cases hall_neg : ∀ q : Perp w.1, (∀ z ∈ D, inner ℝ q z ≤ 1) → inner ℝ q p = 1 →
            inner ℝ q u₂ < 0
        · right; right; left; exact hall_neg
        · right; right; right
          push Not at hall_neg
          obtain ⟨q₀, hq₀D, hq₀p, hq₀ge⟩ := hall_neg
          have hq₀pos : 0 < inner ℝ q₀ u₂ := lt_of_le_of_ne hq₀ge (Ne.symm (hne0 q₀ hq₀D hq₀p))
          intro q hqD hqp
          rw [inner_neg_right, neg_lt_zero]
          by_contra hle
          push Not at hle
          have hqneg : inner ℝ q u₂ < 0 := lt_of_le_of_ne hle (hne0 q hqD hqp)
          let t : ℝ := inner ℝ q₀ u₂ / (inner ℝ q₀ u₂ - inner ℝ q u₂)
          have hden : 0 < inner ℝ q₀ u₂ - inner ℝ q u₂ := by linarith
          have ht0 : 0 ≤ t := div_nonneg hq₀pos.le hden.le
          have ht1 : t ≤ 1 := (div_le_one hden).mpr (by linarith)
          let qm : Perp w.1 := (1 - t) • q₀ + t • q
          have hqmD : ∀ z ∈ D, inner ℝ qm z ≤ 1 := fun z hz => by
            dsimp only [qm]; rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
            nlinarith [hq₀D z hz, hqD z hz]
          have hqmp : inner ℝ qm p = 1 := by
            dsimp only [qm]; rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hq₀p, hqp]
            ring
          have hqm0 : inner ℝ qm u₂ = 0 := by
            dsimp only [qm, t]; rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
            field_simp [hden.ne']; ring
          exact hne0 qm hqmD hqmp hqm0
  · -- Smooth case: every `p ∈ frontier D` has at most one supporting functional!
    push Not at hcorner
    refine ⟨e1, e2, he1_ne, he2_ne, ?_⟩
    intro p hp_fr
    by_cases hex : ∃ q₀ : Perp w.1, (∀ z ∈ D, inner ℝ q₀ z ≤ 1) ∧ inner ℝ q₀ p = 1
    · obtain ⟨q₀, hq₀D, hq₀p⟩ := hex
      have huniq : ∀ q : Perp w.1, (∀ z ∈ D, inner ℝ q z ≤ 1) → inner ℝ q p = 1 → q = q₀ := by
        intro q hqD hqp
        by_contra hne
        exact hne (hcorner p hp_fr q q₀ hqD hqp hq₀D hq₀p)
      have hq₀_ne : q₀ ≠ 0 := fun h => by rw [h, inner_zero_left] at hq₀p; norm_num at hq₀p
      by_cases h1 : inner ℝ q₀ e1 < 0
      · left; intro q hqD hqp; rw [huniq q hqD hqp]; exact h1
      · by_cases h2 : 0 < inner ℝ q₀ e1
        · right; left; intro q hqD hqp; rw [huniq q hqD hqp, inner_neg_right]; linarith
        · have he10 : inner ℝ e1 q₀ = 0 := by rw [real_inner_comm]; linarith
          have he2_ne0 : inner ℝ q₀ e2 ≠ 0 := by
            intro h0
            apply hq₀_ne
            rw [hexpand q₀, he10, real_inner_comm q₀ e2, h0]; simp
          rcases lt_or_gt_of_ne he2_ne0 with h3 | h4
          · right; right; left; intro q hqD hqp; rw [huniq q hqD hqp]; exact h3
          · right; right; right; intro q hqD hqp; rw [huniq q hqD hqp, inner_neg_right]; linarith
    · left; intro q hqD hqp; exact (hex ⟨q, hqD, hqp⟩).elim

/-- Lemma 1: If `0 ∉ interior (convexHull ℝ (shadowBoundary K w))`, then `Σ(K, w)` is illuminated
by two pairs of opposite directions `{±u₁, ±u₂}`. -/
theorem planar_shadow_two_pair_illum {K : Set R3} (hK : IsConvexBody K) (h0 : (0 : R3) ∈ interior K)
    (hsymm : ∀ x, x ∈ K ↔ -x ∈ K) {w : S2} (hw : w ∈ segmentFreeSet K)
    {e1 e2 : Perp w.1} (horth : IsOrthonormalPair e1 e2)
    (hnot0 : (0 : R3) ∉ interior (convexHull ℝ (shadowBoundary K w.1))) :
    ∃ u₁ u₂ : R3, u₁ ≠ 0 ∧ u₂ ≠ 0 ∧
      ∀ x ∈ shadowBoundary K w.1,
        Illuminates K u₁ x ∨ Illuminates K (-u₁) x ∨
        Illuminates K u₂ x ∨ Illuminates K (-u₂) x := by
  let S : Set R3 := shadowBoundary K w.1
  let Kγ : Set R3 := convexHull ℝ S
  have hS_symm : ∀ x, x ∈ S ↔ -x ∈ S := by
    intro x
    have hfr_symm : ∀ z, z ∈ frontier K ↔ -z ∈ frontier K := by
      intro z
      rw [convexBody_frontier_eq hK]
      have hint : z ∈ interior K ↔ -z ∈ interior K := by
        have heq : (Homeomorph.neg R3) '' K = K := by
          ext y; simp only [Set.mem_image]
          exact ⟨fun ⟨a, ha, hya⟩ => by change -a = y at hya; exact hya ▸ (hsymm a).mp ha,
            fun hy => ⟨-y, (hsymm y).mp hy, neg_neg y⟩⟩
        have h1 := (Homeomorph.neg R3).image_interior K
        rw [heq] at h1
        constructor
        · intro hz; rw [← h1]; exact ⟨z, hz, rfl⟩
        · intro hnz; rw [← h1] at hnz; obtain ⟨a, ha, hae⟩ := hnz
          change -a = -z at hae
          have : a = z := by simpa using congrArg Neg.neg hae
          exact this ▸ ha
      exact and_congr (hsymm z) (not_congr hint)
    have hD_symm_fr : ∀ p : Perp w.1, p ∈ frontier (piW w.1 '' K) ↔ -p ∈ frontier (piW w.1 '' K) := by
      intro p
      have hDc : IsCompact (piW w.1 '' K) := hK.isCompact.image (piW w.1).continuous
      rw [hDc.isClosed.frontier_eq]
      have hDs := piW_symm hsymm w.1
      have heq : (Homeomorph.neg (Perp w.1)) '' (piW w.1 '' K) = piW w.1 '' K := by
        ext y; simp only [Set.mem_image]
        exact ⟨fun ⟨a, ha, hya⟩ => by change -a = y at hya; exact hya ▸ (hDs a).mp ha,
          fun hy => ⟨-y, (hDs y).mp hy, neg_neg y⟩⟩
      have h1 := (Homeomorph.neg (Perp w.1)).image_interior (piW w.1 '' K)
      rw [heq] at h1
      have hint : p ∈ interior (piW w.1 '' K) ↔ -p ∈ interior (piW w.1 '' K) := by
        constructor
        · intro hp; rw [← h1]; exact ⟨p, hp, rfl⟩
        · intro hnp; rw [← h1] at hnp; obtain ⟨a, ha, hae⟩ := hnp
          change -a = -p at hae
          have : a = p := by simpa using congrArg Neg.neg hae
          exact this ▸ ha
      exact and_congr (hDs p) (not_congr hint)
    simp only [S, shadowBoundary, mem_inter_iff, Set.mem_preimage, map_neg]
    exact and_congr (hfr_symm x) (hD_symm_fr (piW w.1 x))
  -- Since `0 ∉ interior Kγ` and `Kγ = -Kγ`, `span ℝ S ≠ ⊤`, so `∃ n ≠ 0, ∀ x ∈ S, ⟨n, x⟩ = 0`!
  have hspan_ne : Submodule.span ℝ S ≠ ⊤ := by
    intro htop
    -- Pick a basis of `R3` from `S`; then `0 ∈ interior Kγ`
    have hmem_span : ∀ i : Fin 3, (EuclideanSpace.single i (1 : ℝ) : R3) ∈ Submodule.span ℝ S :=
      fun i => htop ▸ Submodule.mem_top
    -- Write each basis vector as a finite linear combination of elements of `S`,
    -- yielding a bounded ball around `0` inside `Kγ`!
    have hex_comb' : ∀ i : Fin 3, ∃ (r : ℝ), 0 < r ∧
        (r • (EuclideanSpace.single i (1 : ℝ) : R3)) ∈ Kγ ∧
        (-(r • (EuclideanSpace.single i (1 : ℝ) : R3))) ∈ Kγ := by
      intro i
      have hi := hmem_span i
      rw [Submodule.mem_span_set] at hi
      obtain ⟨f, hf_supp, hf_sum⟩ := hi
      let M : ℝ := (∑ x ∈ f.support, |f x|) + 1
      have hM_pos : 0 < M := by
        have : 0 ≤ ∑ x ∈ f.support, |f x| := Finset.sum_nonneg fun _ _ => abs_nonneg _
        linarith
      have hKγ_symm : ∀ z, z ∈ Kγ ↔ -z ∈ Kγ := by
        intro z
        have himg := LinearMap.image_convexHull (-LinearMap.id : R3 →ₗ[ℝ] R3) S
        have heq' : (-LinearMap.id : R3 →ₗ[ℝ] R3) '' S = S := by
          ext y; simp only [Set.mem_image, LinearMap.neg_apply, LinearMap.id_coe, id_eq]
          exact ⟨fun ⟨a, ha, hya⟩ => hya ▸ (hS_symm a).mp ha,
            fun hy => ⟨-y, (hS_symm y).mp hy, neg_neg y⟩⟩
        rw [heq'] at himg
        dsimp only [Kγ]
        constructor
        · intro hz; rw [← himg]; exact ⟨z, hz, by simp⟩
        · intro hnz; rw [← himg] at hnz; obtain ⟨a, ha, hae⟩ := hnz
          have : a = z := by simpa using congrArg Neg.neg hae
          exact this ▸ ha
      have h0Kγ : (0 : R3) ∈ Kγ := by
        have hspec := radialShadowCurve_spec hK h0 hw horth
        have hx0 : radialShadowCurve K w.1 e1 e2 0 ∈ Kγ :=
          subset_convexHull ℝ S (hspec.2.2.1 0).1
        have hnx0 : -radialShadowCurve K w.1 e1 e2 0 ∈ Kγ := (hKγ_symm _).mp hx0
        have : (0 : R3) = (1 / 2 : ℝ) • radialShadowCurve K w.1 e1 e2 0 +
            (1 / 2 : ℝ) • (-radialShadowCurve K w.1 e1 e2 0) := by rw [smul_neg, add_neg_cancel]
        rw [this]
        exact (convex_convexHull ℝ S) hx0 hnx0 (by norm_num) (by norm_num) (by norm_num)
      have hmem_pos : M⁻¹ • (EuclideanSpace.single i (1 : ℝ) : R3) ∈ Kγ := by
        rw [← hf_sum, Finsupp.sum, Finset.smul_sum]
        -- Write as convex combination of `±x ∈ Kγ` and `0 ∈ Kγ`
        let s : Finset R3 := f.support
        let w_rem : ℝ := 1 - M⁻¹ * ∑ x ∈ s, |f x|
        have hw_rem : 0 ≤ w_rem := by
          dsimp only [w_rem, M]
          have hnn : 0 ≤ ∑ x ∈ s, |f x| := Finset.sum_nonneg fun _ _ => abs_nonneg _
          rw [sub_nonneg, inv_mul_le_iff₀ hM_pos]; linarith
        let g : Option R3 → R3 := fun o => match o with
          | none => 0
          | some x => if 0 ≤ f x then x else -x
        let wt : Option R3 → ℝ := fun o => match o with
          | none => w_rem
          | some x => M⁻¹ * |f x|
        let s_opt : Finset (Option R3) := insert none (s.image some)
        have hsum_wt : ∑ o ∈ s_opt, wt o = 1 := by
          rw [Finset.sum_insert (by simp), Finset.sum_image (by intro a _ b _ h; exact Option.some.inj h)]
          simp only [wt, w_rem, ← Finset.mul_sum]; ring
        have hsum_vec : ∑ o ∈ s_opt, wt o • g o = ∑ x ∈ s, M⁻¹ • (f x • x) := by
          rw [Finset.sum_insert (by simp), Finset.sum_image (by intro a _ b _ h; exact Option.some.inj h)]
          simp only [wt, g, smul_zero, zero_add]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [smul_smul]
          split_ifs with hfx
          · rw [abs_of_nonneg hfx]
          · push Not at hfx; rw [abs_of_neg hfx, smul_neg, mul_neg, neg_smul, neg_neg]
        rw [← hsum_vec, ← Finset.centerMass_eq_of_sum_1 s_opt g hsum_wt]
        refine (convex_convexHull ℝ S).centerMass_mem ?_ (by rw [hsum_wt]; exact zero_lt_one) ?_
        · intro o _
          cases o with
          | none => exact hw_rem
          | some x => exact mul_nonneg (inv_nonneg.mpr hM_pos.le) (abs_nonneg _)
        · intro o ho
          cases o with
          | none => exact h0Kγ
          | some x =>
            have hxs : x ∈ S := by
              have hmem : x ∈ s := by simpa [s_opt] using ho
              exact hf_supp (Finsupp.mem_support_iff.mp hmem |> fun _ => by exact hmem)
            dsimp only [g]
            split_ifs
            · exact subset_convexHull ℝ S hxs
            · exact subset_convexHull ℝ S ((hS_symm x).mp hxs)
      exact ⟨M⁻¹, inv_pos.mpr hM_pos, hmem_pos, (hKγ_symm _).mp hmem_pos⟩
    choose r hr_pos hr_pos_mem hr_neg_mem using hex_comb'
    let ρ : ℝ := min (r 0) (min (r 1) (r 2)) / 3
    have hρ_pos : 0 < ρ := by
      dsimp only [ρ]
      have : 0 < min (r 0) (min (r 1) (r 2)) := lt_min (hr_pos 0) (lt_min (hr_pos 1) (hr_pos 2))
      linarith
    have hball_sub : Metric.ball (0 : R3) ρ ⊆ Kγ := by
      intro x hx
      rw [Metric.mem_ball, dist_zero_right] at hx
      have hcoord : ∀ i : Fin 3, |x i| ≤ r i / 3 := fun i => by
        have h1 : |x i| ≤ ‖x‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i
        have h2 : ρ ≤ r i / 3 := by
          dsimp only [ρ]
          match i with
          | 0 => linarith [min_le_left (r 0) (min (r 1) (r 2))]
          | 1 => linarith [min_le_right (r 0) (min (r 1) (r 2)), min_le_left (r 1) (r 2)]
          | 2 => linarith [min_le_right (r 0) (min (r 1) (r 2)), min_le_right (r 1) (r 2)]
        linarith
      -- Express `x` as `(1/3) • (3 x_0 e_0) + (1/3) • (3 x_1 e_1) + (1/3) • (3 x_2 e_2)`
      have hterm : ∀ i : Fin 3, (3 * x i) • (EuclideanSpace.single i (1 : ℝ) : R3) ∈ Kγ := by
        intro i
        have hle : |3 * x i| ≤ r i := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]; linarith [hcoord i]
        let t : ℝ := (1 + (3 * x i) / r i) / 2
        have ht0 : 0 ≤ t := by
          dsimp only [t]; rw [div_nonneg_iff]; left
          refine ⟨?_, by norm_num⟩
          have h1 : -(r i) ≤ 3 * x i := (abs_le.mp hle).1
          have : -1 ≤ 3 * x i / r i := (le_div_iff₀ (hr_pos i)).mpr (by linarith)
          linarith
        have ht1 : t ≤ 1 := by
          dsimp only [t]; rw [div_le_one (by norm_num)]
          have h2 : 3 * x i ≤ r i := (abs_le.mp hle).2
          have : 3 * x i / r i ≤ 1 := (div_le_one (hr_pos i)).mpr h2
          linarith
        have hcomb : (3 * x i) • (EuclideanSpace.single i (1 : ℝ) : R3) =
            t • (r i • EuclideanSpace.single i (1 : ℝ)) +
            (1 - t) • (-(r i • EuclideanSpace.single i (1 : ℝ))) := by
          rw [smul_neg, smul_smul, smul_smul, ← sub_eq_add_neg, ← sub_smul]
          congr 1
          dsimp only [t]
          field_simp [(hr_pos i).ne']; ring
        rw [hcomb]
        exact (convex_convexHull ℝ S) (hr_pos_mem i) (hr_neg_mem i) ht0 (sub_nonneg.mpr ht1)
          (add_sub_cancel _ _)
      have hx_eq : x = (1 / 3 : ℝ) • ((3 * x 0) • EuclideanSpace.single 0 (1 : ℝ)) +
          (2 / 3 : ℝ) • ((1 / 2 : ℝ) • ((3 * x 1) • EuclideanSpace.single 1 (1 : ℝ)) +
          (1 / 2 : ℝ) • ((3 * x 2) • EuclideanSpace.single 2 (1 : ℝ))) := by
        ext i; fin_cases i <;> simp <;> ring
      rw [hx_eq]
      exact (convex_convexHull ℝ S) (hterm 0)
        ((convex_convexHull ℝ S) (hterm 1) (hterm 2) (by norm_num) (by norm_num) (by norm_num))
        (by norm_num) (by norm_num) (by norm_num)
    exact hnot0 (interior_maximal hball_sub isOpen_ball (Metric.mem_ball_self hρ_pos))
  -- Extract nonzero normal `n ⊥ span ℝ S`
  have horth_ne : (Submodule.span ℝ S)ᗮ ≠ ⊥ := by
    intro hbot
    apply hspan_ne
    have h1 := Submodule.orthogonal_orthogonal (Submodule.span ℝ S)
    rw [hbot, Submodule.bot_orthogonal_eq_top] at h1
    exact h1.symm
  obtain ⟨n, hn_mem, hn_ne'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth_ne
  have hn_zero : ∀ x ∈ S, inner ℝ n x = 0 := fun x hx => by
    rw [real_inner_comm]
    exact hn_mem x (Submodule.subset_span hx)
  -- Show `inner ℝ n w.1 ≠ 0`
  have hnw_ne : inner ℝ n w.1 ≠ 0 := by
    intro hnw0
    have hn_perp : n ∈ Perp w.1 := by
      intro z hz; rw [Submodule.mem_span_singleton] at hz
      rcases hz with ⟨c, rfl⟩
      rw [real_inner_smul_left, real_inner_comm, hnw0, mul_zero]
    let n_p : Perp w.1 := ⟨n, hn_perp⟩
    have hD_0 : (0 : Perp w.1) ∈ interior (piW w.1 '' K) := by
      rw [← piW_image_interior hK w]; exact ⟨0, h0, map_zero _⟩
    have hD_comp : IsCompact (piW w.1 '' K) := hK.isCompact.image (piW w.1).continuous
    have hD_conv : Convex ℝ (piW w.1 '' K) := hK.convex.linear_image (piW w.1).toLinearMap
    have hnp_ne : n_p ≠ 0 := fun h => hn_ne' (congrArg Subtype.val h)
    have hfr_mem : (gauge (piW w.1 '' K) n_p)⁻¹ • n_p ∈ frontier (piW w.1 '' K) :=
      SegmentFreeAux.gauge_inv_smul_mem_frontier hD_comp hD_conv hD_0 hnp_ne
    obtain ⟨x, hxK, hpx⟩ := (shadowBoundary_fiber_unique hK hw hfr_mem).exists
    have hxS : x ∈ S := by
      have hpx_fr : piW w.1 x ∈ frontier (piW w.1 '' K) := hpx.symm ▸ hfr_mem
      have hx_not_int : x ∉ interior K := fun hx_int =>
        hpx_fr.2 ((piW_image_interior hK w) ▸ ⟨x, hx_int, rfl⟩)
      exact ⟨(convexBody_frontier_eq hK).symm ▸ ⟨hxK, hx_not_int⟩, hpx_fr⟩
    have h0x : inner ℝ n x = 0 := hn_zero x hxS
    have hproj_eq : inner ℝ n x = inner ℝ n_p (piW w.1 x) := by
      have hdecomp : x = (piW w.1 x : R3) + (inner ℝ w.1 x) • w.1 := by
        have hw1 : ‖w.1‖ = 1 := mem_sphere_zero_iff_norm.mp w.2
        have h := SegmentFreeAux.piW_eq_iff_sub_smul w x (piW w.1 x : R3)
        have hsame : piW w.1 x = piW w.1 (piW w.1 x : R3) := (SegmentFreeAux.piW_of_mem_perp _).symm
        obtain ⟨s, hs⟩ := h.mp hsame
        have hs_eq : s = inner ℝ w.1 x := by
          have h1 := congrArg (inner ℝ w.1) hs
          rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hw1, one_pow, mul_one] at h1
          have h2 : inner ℝ w.1 (piW w.1 x : R3) = 0 :=
            (piW w.1 x).2 w.1 (Submodule.subset_span (mem_singleton w.1))
          linarith
        rw [hs_eq] at hs
        exact eq_add_of_sub_eq' hs
      conv_lhs => rw [hdecomp]
      rw [inner_add_right, real_inner_smul_right, hnw0, mul_zero, add_zero]
      rfl
    rw [hproj_eq, hpx, real_inner_smul_right, real_inner_self_eq_norm_sq] at h0x
    have hgpos : 0 < gauge (piW w.1 '' K) n_p :=
      SegmentFreeAux.gauge_pos_of_ne_zero hD_comp hD_0 hnp_ne
    have hnormpos : 0 < ‖n_p‖ ^ 2 := by positivity
    have hpos : 0 < (gauge (piW w.1 '' K) n_p)⁻¹ * ‖n_p‖ ^ 2 := by positivity
    linarith
  -- Define linear lift `L : Perp w → R3` onto `n⊥`, mapping `frontier D` into `S` and `D` into `K`
  let L : Perp w.1 →ₗ[ℝ] R3 :=
    { toFun := fun q => (q : R3) - (inner ℝ n (q : R3) / inner ℝ n w.1) • w.1
      map_add' := fun q₁ q₂ => by
        simp only [Submodule.coe_add, inner_add_right, add_div, add_smul]; abel
      map_smul' := fun c q => by
        simp only [SetLike.val_smul, real_inner_smul_right, mul_div_assoc, smul_sub, smul_smul,
          RingHom.id_apply] }
  have hL_eq_on_S : ∀ x ∈ S, L (piW w.1 x) = x := by
    intro x hxS
    have hw1 : ‖w.1‖ = 1 := mem_sphere_zero_iff_norm.mp w.2
    have hsame : piW w.1 x = piW w.1 (piW w.1 x : R3) := (SegmentFreeAux.piW_of_mem_perp _).symm
    obtain ⟨s, hs⟩ := (SegmentFreeAux.piW_eq_iff_sub_smul w x (piW w.1 x : R3)).mp hsame
    have hx_form : x = (piW w.1 x : R3) + s • w.1 := eq_add_of_sub_eq' hs
    have h0n : inner ℝ n x = 0 := hn_zero x hxS
    rw [hx_form, inner_add_right, real_inner_smul_right] at h0n
    have hs_eq : s = -(inner ℝ n (piW w.1 x : R3) / inner ℝ n w.1) := by
      field_simp [hnw_ne]; linarith
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk]
    conv_rhs => rw [hx_form, hs_eq]
    rw [neg_smul, sub_eq_add_neg]
  have hL_maps_D_to_K : ∀ p ∈ piW w.1 '' K, L p ∈ K := by
    -- Every `p ∈ D = piW w '' K` lies in `convexHull ℝ (frontier D)` (radial segment to `±p_fr`),
    -- and `L (frontier D) ⊆ S ⊆ K`, so `L p ∈ K` by convexity of `K`!
    intro p hpD
    have hD_comp : IsCompact (piW w.1 '' K) := hK.isCompact.image (piW w.1).continuous
    have hD_conv : Convex ℝ (piW w.1 '' K) := hK.convex.linear_image (piW w.1).toLinearMap
    have h0D : (0 : Perp w.1) ∈ interior (piW w.1 '' K) := by
      rw [← piW_image_interior hK w]; exact ⟨0, h0, map_zero _⟩
    by_cases hp0 : p = 0
    · rw [hp0, map_zero]; exact interior_subset h0
    · have hg_pos : 0 < gauge (piW w.1 '' K) p := SegmentFreeAux.gauge_pos_of_ne_zero hD_comp h0D hp0
      have hg_le1 : gauge (piW w.1 '' K) p ≤ 1 := gauge_le_one_of_mem hpD
      let q : Perp w.1 := (gauge (piW w.1 '' K) p)⁻¹ • p
      have hq_fr : q ∈ frontier (piW w.1 '' K) :=
        SegmentFreeAux.gauge_inv_smul_mem_frontier hD_comp hD_conv h0D hp0
      obtain ⟨x, hxK, hpx⟩ := (shadowBoundary_fiber_unique hK hw hq_fr).exists
      have hxS : x ∈ S := by
        have hpx_fr : piW w.1 x ∈ frontier (piW w.1 '' K) := hpx.symm ▸ hq_fr
        have hx_not_int : x ∉ interior K := fun hx_int =>
          hpx_fr.2 ((piW_image_interior hK w) ▸ ⟨x, hx_int, rfl⟩)
        exact ⟨(convexBody_frontier_eq hK).symm ▸ ⟨hxK, hx_not_int⟩, hpx_fr⟩
      have hLq : L q = x := by rw [← hpx]; exact hL_eq_on_S x hxS
      have hp_eq : p = gauge (piW w.1 '' K) p • q := by
        dsimp only [q]; rw [smul_smul, mul_inv_cancel₀ hg_pos.ne', one_smul]
      rw [hp_eq, map_smul, hLq]
      have hcomb : gauge (piW w.1 '' K) p • x =
          (1 - gauge (piW w.1 '' K) p) • (0 : R3) + gauge (piW w.1 '' K) p • x := by simp
      rw [hcomb]
      exact hK.convex (interior_subset h0) hxK (sub_nonneg.mpr hg_le1) hg_pos.le
        (sub_add_cancel 1 _)
  -- Apply 2D 2-pair illumination to `D = piW w '' K`!
  have hD_comp : IsCompact (piW w.1 '' K) := hK.isCompact.image (piW w.1).continuous
  have hD_conv : Convex ℝ (piW w.1 '' K) := hK.convex.linear_image (piW w.1).toLinearMap
  have h0D : (0 : Perp w.1) ∈ interior (piW w.1 '' K) := by
    rw [← piW_image_interior hK w]; exact ⟨0, h0, map_zero _⟩
  obtain ⟨v₁, v₂, hv₁, hv₂, h2d⟩ :=
    two_pair_illuminate_2d hD_comp hD_conv h0D (piW_symm hsymm w.1) horth
  have hL_inj : ∀ v : Perp w.1, L v = 0 → v = 0 := fun v hv => by
    have h1 := congrArg (piW w.1) hv
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk, map_sub, map_smul, map_zero,
      SegmentFreeAux.piW_of_mem_perp, SegmentFreeAux.piW_self, smul_zero, sub_zero] at h1
    exact h1
  refine ⟨L v₁, L v₂, fun h => hv₁ (hL_inj v₁ h), fun h => hv₂ (hL_inj v₂ h), ?_⟩
  intro x hxS
  have hx_fr : x ∈ frontier K := hxS.1
  have hpx_fr : piW w.1 x ∈ frontier (piW w.1 '' K) := hxS.2
  -- Adjoint pullback: for `y ∈ R3`, `q_y ∈ Perp w` with `inner q_y v = inner y (L v)`
  let pull : R3 → Perp w.1 := fun y =>
    piW w.1 y - ((inner ℝ y w.1) / (inner ℝ n w.1)) • piW w.1 n
  have hpull_eq : ∀ (y : R3) (v : Perp w.1), inner ℝ (pull y) v = inner ℝ y (L v) := by
    intro y v
    have hpiW_adj : ∀ (a : R3) (b : Perp w.1), inner ℝ (piW w.1 a) b = inner ℝ a (b : R3) := by
      intro a b
      have hw1 : ‖w.1‖ = 1 := mem_sphere_zero_iff_norm.mp w.2
      have hsame : piW w.1 a = piW w.1 (piW w.1 a : R3) := (SegmentFreeAux.piW_of_mem_perp _).symm
      obtain ⟨s, hs⟩ := (SegmentFreeAux.piW_eq_iff_sub_smul w a (piW w.1 a : R3)).mp hsame
      have ha : a = (piW w.1 a : R3) + s • w.1 := eq_add_of_sub_eq' hs
      conv_rhs => rw [ha]
      rw [inner_add_left, real_inner_smul_left]
      have hbw : inner ℝ w.1 (b : R3) = 0 :=
        b.2 w.1 (Submodule.subset_span (mem_singleton w.1))
      rw [hbw, mul_zero, add_zero]; rfl
    simp only [pull, L, LinearMap.coe_mk, AddHom.coe_mk]
    rw [inner_sub_left, real_inner_smul_left, hpiW_adj y v, hpiW_adj n v,
      inner_sub_right, real_inner_smul_right]
    ring
  have hpull_supp : ∀ y ∈ activeFace K x,
      (∀ z ∈ piW w.1 '' K, inner ℝ (pull y) z ≤ 1) ∧ inner ℝ (pull y) (piW w.1 x) = 1 := by
    intro y hy
    refine ⟨fun z hz => ?_, ?_⟩
    · rw [hpull_eq]; exact hy.1 (L z) (hL_maps_D_to_K z hz)
    · rw [hpull_eq, hL_eq_on_S x hxS]; exact hy.2
  rcases h2d (piW w.1 x) hpx_fr with h1 | h2 | h3 | h4
  · left
    rw [illuminates_iff_activeFace hK h0 hx_fr (fun h => hv₁ (hL_inj v₁ h))]
    intro y hy; rw [← hpull_eq]
    exact h1 (pull y) (hpull_supp y hy).1 (hpull_supp y hy).2
  · right; left
    rw [illuminates_iff_activeFace hK h0 hx_fr (neg_ne_zero.mpr (fun h => hv₁ (hL_inj v₁ h)))]
    intro y hy; rw [← map_neg L v₁, ← hpull_eq]
    exact h2 (pull y) (hpull_supp y hy).1 (hpull_supp y hy).2
  · right; right; left
    rw [illuminates_iff_activeFace hK h0 hx_fr (fun h => hv₂ (hL_inj v₂ h))]
    intro y hy; rw [← hpull_eq]
    exact h3 (pull y) (hpull_supp y hy).1 (hpull_supp y hy).2
  · right; right; right
    rw [illuminates_iff_activeFace hK h0 hx_fr (neg_ne_zero.mpr (fun h => hv₂ (hL_inj v₂ h)))]
    intro y hy; rw [← map_neg L v₂, ← hpull_eq]
    exact h4 (pull y) (hpull_supp y hy).1 (hpull_supp y hy).2

/-! ### Lemma 4: The Reach Function `R` -/

/-- Predicate that the closed arc `γ([a, b])` is illuminated by a single direction in `K`. -/
def ArcIllum (K : Set R3) (γ : ℝ → R3) (a b : ℝ) : Prop :=
  ∃ u : R3, ∀ θ ∈ Set.Icc a b, Illuminates K u (γ θ)

/-- Reach function `R(a) = sup {b ∈ [a, a + π] : ArcIllum K γ a b}`. -/
def reach (K : Set R3) (γ : ℝ → R3) (a : ℝ) : ℝ :=
  sSup {b : ℝ | b ∈ Set.Icc a (a + Real.pi) ∧ ArcIllum K γ a b}

lemma arcIllum_mono {K : Set R3} {γ : ℝ → R3} {a a' b' b : ℝ}
    (ha : a ≤ a') (hb : b' ≤ b) (h : ArcIllum K γ a b) : ArcIllum K γ a' b' := by
  obtain ⟨u, hu⟩ := h
  exact ⟨u, fun θ hθ => hu θ ⟨ha.trans hθ.1, hθ.2.trans hb⟩⟩

lemma arcIllum_shift_pi {K : Set R3} (hK : IsConvexBody K) (h0 : (0 : R3) ∈ interior K)
    (hsymm : ∀ x, x ∈ K ↔ -x ∈ K)
    {γ : ℝ → R3} (hγ_fr : ∀ θ, γ θ ∈ frontier K) (hγ_pi : ∀ θ, γ (θ + Real.pi) = -γ θ)
    (a b : ℝ) : ArcIllum K γ (a + Real.pi) (b + Real.pi) ↔ ArcIllum K γ a b := by
  have hill_neg : ∀ u θ, Illuminates K u (γ θ) ↔ Illuminates K (-u) (-γ θ) := by
    intro u θ
    by_cases hu : u = 0
    · subst hu; simp [Illuminates]
    · rw [illuminates_iff_activeFace hK h0 (hγ_fr θ) hu,
          illuminates_iff_activeFace hK h0 (hγ_pi θ ▸ hγ_fr (θ + Real.pi)) (neg_ne_zero.mpr hu)]
      constructor
      · intro h y hy
        have hny : -y ∈ activeFace K (γ θ) := by
          have := (activeFace_neg hsymm (γ θ) (-y)).mpr (by simpa using hy); exact this
        have hlt := h (-y) hny
        simpa [inner_neg_left, inner_neg_right] using hlt
      · intro h y hy
        have hlt := h (-y) ((activeFace_neg hsymm (γ θ) y).mp hy)
        simpa [inner_neg_left, inner_neg_right] using hlt
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨-u, fun θ hθ => ?_⟩
    have h1 := hu (θ + Real.pi) ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    rw [hγ_pi θ] at h1
    simpa [neg_neg] using (hill_neg (-u) θ).mpr (by simpa [neg_neg] using h1)
  · rintro ⟨u, hu⟩
    refine ⟨-u, fun θ hθ => ?_⟩
    have h1 := hu (θ - Real.pi) ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    have h2 : γ θ = -γ (θ - Real.pi) := by
      have := hγ_pi (θ - Real.pi); simpa using this
    rw [h2]
    exact (hill_neg u (θ - Real.pi)).mp h1

lemma not_arcIllum_half {K : Set R3} (hK : IsConvexBody K) (h0 : (0 : R3) ∈ interior K)
    (hsymm : ∀ x, x ∈ K ↔ -x ∈ K)
    {γ : ℝ → R3} (hγ_fr : ∀ θ, γ θ ∈ frontier K) (hγ_pi : ∀ θ, γ (θ + Real.pi) = -γ θ)
    (a : ℝ) : ¬ ArcIllum K γ a (a + Real.pi) := by
  rintro ⟨u, hu⟩
  have h1 := hu a ⟨le_rfl, by linarith [Real.pi_pos]⟩
  have h2 := hu (a + Real.pi) ⟨by linarith [Real.pi_pos], le_rfl⟩
  have hu_ne : u ≠ 0 := h1.1
  obtain ⟨y, hy⟩ := activeFace_nonempty hK h0 (hγ_fr a)
  have hlt1 := (illuminates_iff_activeFace hK h0 (hγ_fr a) hu_ne).mp h1 y hy
  have hny : -y ∈ activeFace K (γ (a + Real.pi)) := by
    rw [hγ_pi a]; exact (activeFace_neg hsymm (γ a) y).mp hy
  have hlt2 := (illuminates_iff_activeFace hK h0 (hγ_fr (a + Real.pi)) hu_ne).mp h2 (-y) hny
  rw [inner_neg_left] at hlt2
  linarith

lemma arcIllum_self {K : Set R3} (hK : IsConvexBody K) (h0 : (0 : R3) ∈ interior K)
    {γ : ℝ → R3} (hγ_fr : ∀ θ, γ θ ∈ frontier K) (a : ℝ) : ArcIllum K γ a a := by
  have hx_ne : γ a ≠ 0 := fun h => (hγ_fr a).2 (h ▸ h0)
  refine ⟨-γ a, fun θ hθ => ?_⟩
  have hθa : θ = a := le_antisymm hθ.2 hθ.1
  subst hθa
  rw [illuminates_iff_activeFace hK h0 (hγ_fr θ) (neg_ne_zero.mpr hx_ne)]
  intro y hy
  rw [inner_neg_right, hy.2]; norm_num

lemma arcIllum_open_extend {K : Set R3} (hK : IsConvexBody K) (h0 : (0 : R3) ∈ interior K)
    {γ : ℝ → R3} (hγ_cont : Continuous γ) (hγ_fr : ∀ θ, γ θ ∈ frontier K)
    {a b : ℝ} (hab : a ≤ b) (h : ArcIllum K γ a b) :
    ∃ δ > 0, ArcIllum K γ (a - δ) (b + δ) := by
  obtain ⟨u, hu⟩ := h
  have hA_comp : IsCompact (γ '' Set.Icc a b) := isCompact_Icc.image hγ_cont
  have hA_fr : γ '' Set.Icc a b ⊆ frontier K := by rintro _ ⟨θ, _, rfl⟩; exact hγ_fr θ
  have huA : ∀ x ∈ γ '' Set.Icc a b, Illuminates K u x := by
    rintro _ ⟨θ, hθ, rfl⟩; exact hu θ hθ
  obtain ⟨ε, hε, hopen⟩ := illuminates_open_nhds hK h0 hA_comp hA_fr huA
  have hca := Metric.continuousAt_iff.mp (hγ_cont.continuousAt (x := a)) ε hε
  have hcb := Metric.continuousAt_iff.mp (hγ_cont.continuousAt (x := b)) ε hε
  obtain ⟨δ₁, hδ₁, hda⟩ := hca
  obtain ⟨δ₂, hδ₂, hdb⟩ := hcb
  let δ : ℝ := min δ₁ δ₂ / 2
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  refine ⟨δ, hδ, u, fun θ hθ => ?_⟩
  by_cases h1 : θ < a
  · apply hopen (γ θ) (hγ_fr θ) ⟨γ a, mem_image_of_mem γ ⟨le_rfl, hab⟩, ?_⟩
    apply hda
    rw [Real.dist_eq, abs_lt]
    dsimp only [δ] at hθ
    constructor <;> linarith [hθ.1, min_le_left δ₁ δ₂, hδ₁]
  · by_cases h2 : b < θ
    · apply hopen (γ θ) (hγ_fr θ) ⟨γ b, mem_image_of_mem γ ⟨hab, le_rfl⟩, ?_⟩
      apply hdb
      rw [Real.dist_eq, abs_lt]
      dsimp only [δ] at hθ
      constructor <;> linarith [hθ.2, min_le_right δ₁ δ₂, hδ₂]
    · exact hu θ ⟨le_of_not_gt h1, le_of_not_gt h2⟩

lemma reach_spec {K : Set R3} (hK : IsConvexBody K) (h0 : (0 : R3) ∈ interior K)
    (hsymm : ∀ x, x ∈ K ↔ -x ∈ K)
    {γ : ℝ → R3} (hγ_cont : Continuous γ) (hγ_fr : ∀ θ, γ θ ∈ frontier K)
    (hγ_pi : ∀ θ, γ (θ + Real.pi) = -γ θ) :
    (∀ a, a < reach K γ a ∧ reach K γ a ≤ a + Real.pi) ∧
    (Monotone (reach K γ)) ∧
    (∀ a, reach K γ (a + Real.pi) = reach K γ a + Real.pi) ∧
    (∀ a, ¬ ArcIllum K γ a (reach K γ a)) ∧
    (∀ a b, a ≤ b → b < reach K γ a → ArcIllum K γ a b) ∧
    (∀ a c, c < reach K γ a → ∃ δ > 0, c < reach K γ (a - δ)) := by
  let S : ℝ → Set ℝ := fun a => {b : ℝ | b ∈ Set.Icc a (a + Real.pi) ∧ ArcIllum K γ a b}
  have hSne : ∀ a, (S a).Nonempty := fun a =>
    ⟨a, ⟨le_rfl, by linarith [Real.pi_pos]⟩, arcIllum_self hK h0 hγ_fr a⟩
  have hSbdd : ∀ a, BddAbove (S a) := fun a => ⟨a + Real.pi, fun b hb => hb.1.2⟩
  have hlt_reach : ∀ a, a < reach K γ a := fun a => by
    obtain ⟨δ, hδ, hδ_ill⟩ := arcIllum_open_extend hK h0 hγ_cont hγ_fr le_rfl (arcIllum_self hK h0 hγ_fr a)
    let b : ℝ := a + min δ Real.pi
    have hb_gt : a < b := by dsimp only [b]; linarith [lt_min hδ Real.pi_pos]
    have hb_mem : b ∈ S a := by
      refine ⟨⟨hb_gt.le, by dsimp only [b]; linarith [min_le_right δ Real.pi]⟩, ?_⟩
      exact arcIllum_mono (by linarith) (by dsimp only [b]; linarith [min_le_left δ Real.pi]) hδ_ill
    exact lt_of_lt_of_le hb_gt (le_csSup (hSbdd a) hb_mem)
  have hle_pi : ∀ a, reach K γ a ≤ a + Real.pi := fun a =>
    csSup_le (hSne a) fun b hb => hb.1.2
  have hill_of_lt : ∀ a b, a ≤ b → b < reach K γ a → ArcIllum K γ a b := by
    intro a b hab hlt
    obtain ⟨b', hb'_mem, hb'_gt⟩ := exists_lt_of_lt_csSup (hSne a) hlt
    exact arcIllum_mono le_rfl hb'_gt.le hb'_mem.2
  have hmono : Monotone (reach K γ) := by
    intro a₁ a₂ ha
    apply csSup_le (hSne a₁)
    intro b hb
    by_cases hba₂ : b ≤ a₂
    · exact hba₂.trans (hlt_reach a₂).le
    · push Not at hba₂
      apply le_csSup (hSbdd a₂)
      exact ⟨⟨hba₂.le, by linarith [hb.1.2, ha]⟩, arcIllum_mono ha le_rfl hb.2⟩
  have hadd_pi : ∀ a, reach K γ (a + Real.pi) = reach K γ a + Real.pi := by
    intro a
    have heq : S (a + Real.pi) = (fun b => b + Real.pi) '' S a := by
      ext y; simp only [S, Set.mem_image, Set.mem_ofPred_eq, Set.mem_Icc]
      constructor
      · rintro ⟨⟨h1, h2⟩, hill⟩
        refine ⟨y - Real.pi, ⟨⟨by linarith, by linarith⟩, ?_⟩, by ring⟩
        have heq1 : y = (y - Real.pi) + Real.pi := by ring
        rw [heq1] at hill
        exact (arcIllum_shift_pi hK h0 hsymm hγ_fr hγ_pi a (y - Real.pi)).mp hill
      · rintro ⟨b, ⟨⟨h1, h2⟩, hill⟩, rfl⟩
        exact ⟨⟨by linarith, by linarith⟩,
          (arcIllum_shift_pi hK h0 hsymm hγ_fr hγ_pi a b).mpr hill⟩
    change sSup (S (a + Real.pi)) = sSup (S a) + Real.pi
    rw [heq]
    apply le_antisymm
    · apply csSup_le ((hSne a).image _)
      rintro _ ⟨b, hb, rfl⟩
      linarith [le_csSup (hSbdd a) hb]
    · rw [← le_sub_iff_add_le]
      apply csSup_le (hSne a)
      intro b hb
      rw [le_sub_iff_add_le]
      exact le_csSup (by rw [← heq]; exact hSbdd (a + Real.pi)) (mem_image_of_mem _ hb)
  have hnot_reach : ∀ a, ¬ ArcIllum K γ a (reach K γ a) := by
    intro a hill
    have hlt_pi : reach K γ a < a + Real.pi := by
      apply lt_of_le_of_ne (hle_pi a)
      intro heq
      rw [heq] at hill
      exact not_arcIllum_half hK h0 hsymm hγ_fr hγ_pi a hill
    obtain ⟨δ, hδ, hδ_ill⟩ := arcIllum_open_extend hK h0 hγ_cont hγ_fr (hlt_reach a).le hill
    let b : ℝ := min (reach K γ a + δ) (a + Real.pi)
    have hb_gt : reach K γ a < b := lt_min (by linarith) hlt_pi
    have hb_mem : b ∈ S a :=
      ⟨⟨(hlt_reach a).le.trans hb_gt.le, min_le_right _ _⟩,
       arcIllum_mono (by linarith) (min_le_left _ _) hδ_ill⟩
    have hle : b ≤ reach K γ a := le_csSup (hSbdd a) hb_mem
    linarith
  have hleft_cont : ∀ a c, c < reach K γ a → ∃ δ > 0, c < reach K γ (a - δ) := by
    intro a c hc
    let b : ℝ := max a ((c + reach K γ a) / 2)
    have hba : a ≤ b := le_max_left _ _
    have hbc : c < b := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have hbr : b < reach K γ a := max_lt (hlt_reach a) (by linarith)
    have hill : ArcIllum K γ a b := hill_of_lt a b hba hbr
    obtain ⟨δ, hδ, hδ_ill⟩ := arcIllum_open_extend hK h0 hγ_cont hγ_fr hba hill
    let δ' : ℝ := min δ ((a + Real.pi - b) / 2)
    have hδ' : 0 < δ' := lt_min hδ (by linarith [hle_pi a])
    refine ⟨δ', hδ', ?_⟩
    have hb_mem : b ∈ S (a - δ') := by
      refine ⟨⟨by linarith, by dsimp only [δ']; linarith [min_le_right δ ((a + Real.pi - b) / 2)]⟩, ?_⟩
      exact arcIllum_mono (by dsimp only [δ']; linarith [min_le_left δ ((a + Real.pi - b) / 2)])
        (by linarith) hδ_ill
    exact lt_of_lt_of_le hbc (le_csSup (hSbdd (a - δ')) hb_mem)
  exact ⟨fun a => ⟨hlt_reach a, hle_pi a⟩, hmono, hadd_pi, hnot_reach, hill_of_lt, hleft_cont⟩

/-- Lemma 4(3): If `R(R(t₀)) > t₀ + π`, then `Σ(K, w)` is illuminated by 2 opposite pairs. -/
theorem two_pair_illum_of_reach_two_gt {K : Set R3} (hK : IsConvexBody K) (h0 : (0 : R3) ∈ interior K)
    (hsymm : ∀ x, x ∈ K ↔ -x ∈ K) {w : S2} (hw : w ∈ segmentFreeSet K)
    {e1 e2 : Perp w.1} (horth : IsOrthonormalPair e1 e2)
    {t₀ : ℝ} (hgt : t₀ + Real.pi < reach K (radialShadowCurve K w.1 e1 e2)
      (reach K (radialShadowCurve K w.1 e1 e2) t₀)) :
    ∃ u₁ u₂ : R3, u₁ ≠ 0 ∧ u₂ ≠ 0 ∧
      ∀ x ∈ shadowBoundary K w.1,
        Illuminates K u₁ x ∨ Illuminates K (-u₁) x ∨
        Illuminates K u₂ x ∨ Illuminates K (-u₂) x := by
  let γ := radialShadowCurve K w.1 e1 e2
  have hspec := radialShadowCurve_spec hK h0 hw horth
  have hγ_fr : ∀ θ, γ θ ∈ frontier K := fun θ => (hspec.2.2.1 θ).1.1
  have hγ_pi : ∀ θ, γ (θ + Real.pi) = -γ θ := radialShadowCurve_add_pi hK h0 hsymm hw horth
  obtain ⟨hbnd, hmono, _, _, hill_of_lt, hleft⟩ := reach_spec hK h0 hsymm hspec.1 hγ_fr hγ_pi
  let b₀ : ℝ := reach K γ t₀
  have hb₀_gt : t₀ < b₀ := (hbnd t₀).1
  obtain ⟨δ, hδ, hδ_gt⟩ := hleft b₀ (t₀ + Real.pi) hgt
  let s₁ : ℝ := max ((t₀ + b₀) / 2) (b₀ - δ)
  have hs₁_gt : t₀ < s₁ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hs₁_lt : s₁ < b₀ := max_lt (by linarith) (by linarith)
  have hs₁_Rgt : t₀ + Real.pi < reach K γ s₁ :=
    lt_of_lt_of_le hδ_gt (hmono (le_max_right _ _))
  obtain ⟨u₁, hu₁⟩ := hill_of_lt t₀ s₁ hs₁_gt.le hs₁_lt
  obtain ⟨u₂, hu₂⟩ := hill_of_lt s₁ (t₀ + Real.pi) (hs₁_lt.le.trans (hbnd t₀).2) hs₁_Rgt
  have hu₁_ne : u₁ ≠ 0 := (hu₁ t₀ ⟨le_rfl, hs₁_gt.le⟩).1
  have hu₂_ne : u₂ ≠ 0 := (hu₂ s₁ ⟨le_rfl, hs₁_lt.le.trans (hbnd t₀).2⟩).1
  have hill_neg : ∀ u θ, Illuminates K u (γ θ) → Illuminates K (-u) (γ (θ + Real.pi)) := by
    intro u θ hu
    rw [illuminates_iff_activeFace hK h0 (hγ_fr (θ + Real.pi)) (neg_ne_zero.mpr hu.1)]
    intro y hy
    have hny : -y ∈ activeFace K (γ θ) := by
      have := (activeFace_neg hsymm (γ θ) (-y)).mpr (by simpa [hγ_pi θ] using hy); exact this
    have hlt := (illuminates_iff_activeFace hK h0 (hγ_fr θ) hu.1).mp hu (-y) hny
    simpa [inner_neg_left, inner_neg_right] using hlt
  refine ⟨u₁, u₂, hu₁_ne, hu₂_ne, ?_⟩
  intro x hx
  rw [← hspec.2.1] at hx
  obtain ⟨θ, _, rfl⟩ := hx
  -- Shift `θ` by an integer multiple of `2π` into `[t₀, t₀ + 2π)`
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  let k : ℤ := ⌊(θ - t₀) / (2 * Real.pi)⌋
  let θ' : ℝ := θ - (k : ℝ) * (2 * Real.pi)
  have hθ'_eq : γ θ' = γ θ := by
    have hper : ∀ m : ℤ, ∀ t : ℝ, γ (t + (m : ℝ) * (2 * Real.pi)) = γ t := by
      intro m t
      induction m using Int.induction_on with
      | zero => simp
      | succ n ih =>
        have : t + ((n : ℤ) + 1 : ℤ) * (2 * Real.pi) = (t + (n : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by
          push_cast; ring
        rw [this]
        dsimp only [γ]
        rw [radialShadowCurve_add_two_pi hK h0 hsymm hw horth]; exact ih
      | pred n ih =>
        have : t + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi) + 2 * Real.pi =
            t + ((-(n : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring
        dsimp only [γ]
        rw [← radialShadowCurve_add_two_pi hK h0 hsymm hw horth, this]; exact ih
    have : θ = θ' + (k : ℝ) * (2 * Real.pi) := by dsimp only [θ']; ring
    rw [this, hper k θ']
  have hθ'_lo : t₀ ≤ θ' := by
    dsimp only [θ', k]
    have := Int.floor_le ((θ - t₀) / (2 * Real.pi))
    rw [le_div_iff₀ h2pi] at this; linarith
  have hθ'_hi : θ' ≤ t₀ + 2 * Real.pi := by
    dsimp only [θ', k]
    have := Int.lt_floor_add_one ((θ - t₀) / (2 * Real.pi))
    rw [div_lt_iff₀ h2pi] at this; linarith
  change Illuminates K u₁ (γ θ) ∨ Illuminates K (-u₁) (γ θ) ∨
    Illuminates K u₂ (γ θ) ∨ Illuminates K (-u₂) (γ θ)
  rw [← hθ'_eq]
  by_cases h1 : θ' ≤ s₁
  · left; exact hu₁ θ' ⟨hθ'_lo, h1⟩
  · by_cases h2 : θ' ≤ t₀ + Real.pi
    · right; right; left; exact hu₂ θ' ⟨le_of_not_ge h1, h2⟩
    · by_cases h3 : θ' ≤ s₁ + Real.pi
      · right; left
        have heq : θ' = (θ' - Real.pi) + Real.pi := by ring
        rw [heq]; exact hill_neg u₁ (θ' - Real.pi) (hu₁ _ ⟨by linarith, by linarith⟩)
      · right; right; right
        have heq : θ' = (θ' - Real.pi) + Real.pi := by ring
        rw [heq]; exact hill_neg u₂ (θ' - Real.pi) (hu₂ _ ⟨by linarith, by linarith⟩)

/-! ### Lemma 6: Circle-Map Dichotomy -/

/-- Lemma 6: Under `(H1) ∀ t, R(R(t)) ≤ t + π` and `(H2) ∀ t, t + π < R(R(R(t)))`, for any
`t₁ < t₂ < t₃ < t₁ + π`, at least one of the three open intervals `(t₂, t₁ + π)`, `(t₃, t₂ + π)`,
`(t₁, t₃)` contains a compact unilluminable subinterval `[a, b]`. -/
theorem circle_map_dichotomy {K : Set R3} (hK : IsConvexBody K) (h0 : (0 : R3) ∈ interior K)
    (hsymm : ∀ x, x ∈ K ↔ -x ∈ K)
    {γ : ℝ → R3} (hγ_cont : Continuous γ) (hγ_fr : ∀ θ, γ θ ∈ frontier K)
    (hγ_pi : ∀ θ, γ (θ + Real.pi) = -γ θ)
    (hH1 : ∀ t, reach K γ (reach K γ t) ≤ t + Real.pi)
    (hH2 : ∀ t, t + Real.pi < reach K γ (reach K γ (reach K γ t)))
    {t₁ t₂ t₃ : ℝ} (h12 : t₁ < t₂) (h23 : t₂ < t₃) (h31 : t₃ < t₁ + Real.pi) :
    (∃ a b, t₂ < a ∧ a ≤ b ∧ b < t₁ + Real.pi ∧ ¬ ArcIllum K γ a b) ∨
    (∃ a b, t₃ < a ∧ a ≤ b ∧ b < t₂ + Real.pi ∧ ¬ ArcIllum K γ a b) ∨
    (∃ a b, t₁ < a ∧ a ≤ b ∧ b < t₃ ∧ ¬ ArcIllum K γ a b) := by
  obtain ⟨hbnd, hmono, hadd_pi, _, _, hleft⟩ := reach_spec hK h0 hsymm hγ_cont hγ_fr hγ_pi
  by_contra hnone
  push Not at hnone
  obtain ⟨hI1, hI2, hI3⟩ := hnone
  -- From `hI1, hI2, hI3`: for every `s > u`, `R(s) ≥ v`!
  have hge_of_no_unillum : ∀ u v : ℝ, u < v → v ≤ u + Real.pi →
      (∀ a b, u < a → a ≤ b → b < v → ArcIllum K γ a b) →
      ∀ s, u < s → v ≤ reach K γ s := by
    intro u v huv hvpi hall s hs
    by_cases hsv : s < v
    · apply le_of_forall_pos_le_add
      intro ε hε
      let b : ℝ := max s (v - ε)
      have hbs : s ≤ b := le_max_left _ _
      have hbv : b < v := max_lt hsv (by linarith)
      have hbill : ArcIllum K γ s b := hall s b hs hbs hbv
      have hb_le_R : b ≤ reach K γ s :=
        le_csSup ⟨s + Real.pi, fun x hx => hx.1.2⟩
          ⟨⟨hbs, hbv.le.trans (hvpi.trans (by linarith))⟩, hbill⟩
      linarith [le_max_right s (v - ε)]
    · linarith [(hbnd s).1]
  have hR_t1 : ∀ s, t₁ < s → t₃ ≤ reach K γ s :=
    hge_of_no_unillum t₁ t₃ (h12.trans h23) h31.le hI3
  have hR_t2 : ∀ s, t₂ < s → t₁ + Real.pi ≤ reach K γ s :=
    hge_of_no_unillum t₂ (t₁ + Real.pi) (h23.trans h31) (by linarith) hI1
  have hR_t3 : ∀ s, t₃ < s → t₂ + Real.pi ≤ reach K γ s :=
    hge_of_no_unillum t₃ (t₂ + Real.pi) (by linarith) (by linarith) hI2
  -- At least one of `R(t₁) > t₂`, `R(t₂) > t₃`, `R(t₃) > t₁ + π` must hold by (H2)
  have hgt_one : t₂ < reach K γ t₁ ∨ t₃ < reach K γ t₂ ∨ t₁ + Real.pi < reach K γ t₃ := by
    by_contra hall
    push Not at hall
    obtain ⟨h1, h2, h3⟩ := hall
    have hr3 : reach K γ (reach K γ (reach K γ t₁)) ≤ t₁ + Real.pi :=
      (hmono (hmono h1)).trans ((hmono h2).trans h3)
    linarith [hH2 t₁]
  rcases hgt_one with h1 | h2 | h3
  · obtain ⟨δ, hδ, hδ_gt⟩ := hleft t₁ t₂ h1
    have hR2 := hR_t2 (reach K γ (t₁ - δ)) hδ_gt
    linarith [hH1 (t₁ - δ)]
  · obtain ⟨δ, hδ, hδ_gt⟩ := hleft t₂ t₃ h2
    have hR2 := hR_t3 (reach K γ (t₂ - δ)) hδ_gt
    linarith [hH1 (t₂ - δ)]
  · obtain ⟨δ, hδ, hδ_gt⟩ := hleft t₃ (t₁ + Real.pi) h3
    have hR2 : t₃ + Real.pi ≤ reach K γ (reach K γ (t₃ - δ)) := by
      have hshifted : t₁ < reach K γ (t₃ - δ) - Real.pi := by linarith
      have h := hR_t1 (reach K γ (t₃ - δ) - Real.pi) hshifted
      have heq : reach K γ (reach K γ (t₃ - δ)) =
          reach K γ (reach K γ (t₃ - δ) - Real.pi) + Real.pi := by
        have h' := hadd_pi (reach K γ (t₃ - δ) - Real.pi)
        simpa using h'
      linarith
    linarith [hH1 (t₃ - δ)]

end

end Lassak
end Hadwiger3D
