import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.MeanInequalities
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

open Set Metric Filter Topology
open scoped Pointwise Matrix

namespace ConstantWidth5D

noncomputable section

/-! ### 1. General-Dimension Small-Cap Kill -/

/-- **General-Dimension Small-Cap Kill**:
In any `ℝᵈ`, if `c, q ∈ S^{d-1}`, `s ∈ [0, 1)`, and `√s < |⟨q, c⟩|`, then `q` is not orthogonal
to any unit vector `u ∈ S^{d-1}` in the spherical cap `{u | √(1 - s) ≤ ⟨c, u⟩}`. -/
theorem small_cap_kill_general_d_proof
    {d : ℕ} (c q : EuclideanSpace ℝ (Fin d)) (hc : ‖c‖ = 1) (hq : ‖q‖ = 1)
    (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s < 1)
    (hgt : Real.sqrt s < |inner ℝ q c|) :
    ∀ u : EuclideanSpace ℝ (Fin d), ‖u‖ = 1 →
      Real.sqrt (1 - s) ≤ inner ℝ c u → inner ℝ q u ≠ 0 := by
  intro u hu huc hqu
  set α : ℝ := inner ℝ q c
  set y : ℝ := inner ℝ c u
  have hα2 : s < α ^ 2 := by
    have hsq := mul_self_lt_mul_self (Real.sqrt_nonneg s) hgt
    rw [Real.mul_self_sqrt hs0, ← sq, sq_abs] at hsq
    exact hsq
  have hy2 : 1 - s ≤ y ^ 2 := by
    have hsq := mul_self_le_mul_self (Real.sqrt_nonneg (1 - s)) huc
    rw [Real.mul_self_sqrt (sub_nonneg.mpr hs1.le), ← sq] at hsq
    exact hsq
  let q' : EuclideanSpace ℝ (Fin d) := q - α • c
  let u' : EuclideanSpace ℝ (Fin d) := u - y • c
  have hcq : inner ℝ c q = α := real_inner_comm q c
  have huc_eq : inner ℝ u c = y := real_inner_comm c u
  have hq'_sq : ‖q'‖ ^ 2 = 1 - α ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [q', inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hq, hc, hcq]
    have h1 : inner ℝ q c = α := rfl
    rw [h1]; ring
  have hu'_sq : ‖u'‖ ^ 2 = 1 - y ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [u', inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hu, hc, huc_eq]
    have h1 : inner ℝ c u = y := rfl
    rw [h1]; ring
  have hqu' : inner ℝ q' u' = -(α * y) := by
    simp only [q', u', inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hc, hqu]
    have h1 : inner ℝ q c = α := rfl
    have h2 : inner ℝ c u = y := rfl
    rw [h1, h2]; ring
  have hcs : (inner ℝ q' u') ^ 2 ≤ ‖q'‖ ^ 2 * ‖u'‖ ^ 2 := by
    have h3 := abs_real_inner_le_norm q' u'
    have h4 : |inner ℝ q' u'| ^ 2 ≤ (‖q'‖ * ‖u'‖) ^ 2 :=
      sq_le_sq.mpr (by rw [abs_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]; exact h3)
    rw [sq_abs, mul_pow] at h4; exact h4
  rw [hqu', hq'_sq, hu'_sq] at hcs
  nlinarith

private lemma exists_jung_perturb_eps {m r α nw δ : ℝ}
    (hm : 0 < m) (hr : 0 < r) (hα : 0 < α) (hnw : 0 ≤ nw) (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧
      m * (1 + ε ^ 2 * nw ^ 2 / 2) < m + ε * (α * r / 2) ∧
      m * (1 + ε * nw) < m + δ - ε * nw := by
  have hd1 : 0 < 4 * m * nw ^ 2 + 1 := by positivity
  have hd2 : 0 < 2 * (nw + m * nw + 1) := by positivity
  let ε : ℝ := min (α * r / (4 * m * nw ^ 2 + 1)) (δ / (2 * (nw + m * nw + 1)))
  have hε_pos : 0 < ε := lt_min (div_pos (mul_pos hα hr) hd1) (div_pos hδ hd2)
  have hε1 : ε * (4 * m * nw ^ 2 + 1) ≤ α * r := (le_div_iff₀ hd1).mp (min_le_left _ _)
  have hε2 : ε * (2 * (nw + m * nw + 1)) ≤ δ := (le_div_iff₀ hd2).mp (min_le_right _ _)
  refine ⟨ε, hε_pos, ?_, ?_⟩
  · have hstep : (m * nw ^ 2 / 2) * ε < α * r / 2 := by nlinarith
    have hmul := mul_lt_mul_of_pos_left hstep hε_pos
    linarith
  · nlinarith

private lemma caratheodory_subspace_sep_bound
    {d : ℕ} (hd : 2 ≤ d)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (hV_finrank : Module.finrank ℝ V = d - 2)
    (Tp : Set (EuclideanSpace ℝ (Fin d)))
    (hTp_V : ∀ t ∈ Tp, t ∈ V)
    (hTp_norm : ∀ t ∈ Tp, ‖t‖ = 1)
    {s : ℝ} (hs_pos : 0 < s)
    (hTp_sep : ∀ t₁ ∈ Tp, ∀ t₂ ∈ Tp, 1 - 1 / (2 * s) ≤ inner ℝ t₁ t₂)
    (h0_mem : (0 : EuclideanSpace ℝ (Fin d)) ∈ closure (convexHull ℝ Tp)) :
    s ≤ ((d : ℝ) - 2) / (2 * ((d : ℝ) - 1)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  let TpV : Set V := Subtype.val ⁻¹' Tp
  have himg : (V.subtype : V →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) '' TpV = Tp := by
    ext x; constructor
    · rintro ⟨z, hz, rfl⟩; exact hz
    · intro hx; exact ⟨⟨x, hTp_V x hx⟩, hx, rfl⟩
  have hch_img : (V.subtype : V →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) '' convexHull ℝ TpV = convexHull ℝ Tp := by
    rw [LinearMap.image_convexHull V.subtype TpV, himg]
  have h_any_eps : ∀ η : ℝ, 0 < η → 1 / (2 * s * ((d : ℝ) - 1)) + (1 - 1 / (2 * s)) ≤ η ^ 2 := by
    intro η hη
    obtain ⟨y, hy_ch, hy_dist⟩ := Metric.mem_closure_iff.mp h0_mem η hη
    have hy_norm : ‖y‖ < η := by simpa [dist_zero_left] using hy_dist
    rw [← hch_img] at hy_ch
    obtain ⟨yV, hyV_ch, hyV_eq⟩ := hy_ch
    rw [convexHull_eq_union] at hyV_ch
    simp only [mem_iUnion] at hyV_ch
    obtain ⟨I, hI_sub, hI_ind, hyV_I⟩ := hyV_ch
    have hI_card : I.card ≤ d - 1 := by
      have h1 : Fintype.card I ≤ Module.finrank ℝ V + 1 :=
        (AffineIndependent.card_le_finrank_succ hI_ind).trans
          (Nat.add_le_add_right (Submodule.finrank_le _) 1)
      rw [Fintype.card_coe] at h1
      omega
    rw [Finset.convexHull_eq] at hyV_I
    obtain ⟨w, hw_nn, hw_sum, hw_cm⟩ := hyV_I
    rw [I.centerMass_eq_of_sum_1 id hw_sum] at hw_cm
    have hbary : ∑ i ∈ I, w i • (i.1 : EuclideanSpace ℝ (Fin d)) = y := by
      have h1 := congrArg (Subtype.val : V → EuclideanSpace ℝ (Fin d)) hw_cm
      simp only [id_eq, AddSubmonoidClass.coe_finsetSum] at h1
      exact h1.trans hyV_eq
    have hsq_eq : ‖y‖ ^ 2 = ∑ i ∈ I, ∑ j ∈ I, w i * w j * inner ℝ (i.1 : EuclideanSpace ℝ (Fin d)) (j.1 : EuclideanSpace ℝ (Fin d)) := by
      rw [← hbary, ← real_inner_self_eq_norm_sq, sum_inner]
      simp_rw [inner_sum, real_inner_smul_left, real_inner_smul_right]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have hterm : ∀ i ∈ I, ∀ j ∈ I,
        (if i = j then w i ^ 2 else (1 - 1 / (2 * s)) * (w i * w j)) ≤
        w i * w j * inner ℝ (i.1 : EuclideanSpace ℝ (Fin d)) (j.1 : EuclideanSpace ℝ (Fin d)) := by
      intro i hi j hj
      have hiTp : i.1 ∈ Tp := hI_sub hi
      have hjTp : j.1 ∈ Tp := hI_sub hj
      split_ifs with hij
      · subst hij
        rw [real_inner_self_eq_norm_sq, hTp_norm i.1 hiTp, one_pow, mul_one, sq]
      · have hsep := hTp_sep i.1 hiTp j.1 hjTp
        have hnn : 0 ≤ w i * w j := mul_nonneg (hw_nn i hi) (hw_nn j hj)
        nlinarith
    have hsum_le := Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦ hterm i hi j hj
    rw [← hsq_eq] at hsum_le
    have hsplit : ∑ i ∈ I, ∑ j ∈ I, (if i = j then w i ^ 2 else (1 - 1 / (2 * s)) * (w i * w j)) =
        ∑ i ∈ I, w i ^ 2 + (1 - 1 / (2 * s)) * (1 - ∑ i ∈ I, w i ^ 2) := by
      have htot : ∑ i ∈ I, ∑ j ∈ I, w i * w j = 1 := by
        calc ∑ i ∈ I, ∑ j ∈ I, w i * w j
            = ∑ i ∈ I, w i * ∑ j ∈ I, w j := Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
          _ = 1 := by simp [hw_sum]
      have hinner_split : ∀ i ∈ I,
          ∑ j ∈ I, (if i = j then w i ^ 2 else (1 - 1 / (2 * s)) * (w i * w j)) =
          w i ^ 2 + (1 - 1 / (2 * s)) * ((∑ j ∈ I, w i * w j) - w i ^ 2) := by
        intro i hi
        rw [← Finset.add_sum_erase _ _ hi, if_pos rfl]
        congr 1
        have her : ∑ j ∈ I.erase i, (if i = j then w i ^ 2 else (1 - 1 / (2 * s)) * (w i * w j)) =
            ∑ j ∈ I.erase i, (1 - 1 / (2 * s)) * (w i * w j) :=
          Finset.sum_congr rfl fun j hj ↦ if_neg (Finset.ne_of_mem_erase hj).symm
        rw [her, ← Finset.mul_sum]
        congr 1
        have h2 := Finset.add_sum_erase I (fun j ↦ w i * w j) hi
        linarith [sq (w i)]
      rw [Finset.sum_congr rfl hinner_split, Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_sub_distrib, htot]
    have hcs_w : 1 ≤ ((d : ℝ) - 1) * ∑ i ∈ I, w i ^ 2 := by
      have h1 : (∑ i ∈ I, w i * 1) ^ 2 ≤ (∑ i ∈ I, w i ^ 2) * (∑ _i ∈ I, (1 : ℝ) ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq I w (fun _ ↦ 1)
      simp only [mul_one, one_pow, Finset.sum_const, nsmul_eq_mul, hw_sum] at h1
      have hcard_r : (I.card : ℝ) ≤ (d : ℝ) - 1 := by
        have h2 : (I.card : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := by exact_mod_cast hI_card
        have hd1 : 1 ≤ d := by omega
        rwa [Nat.cast_sub hd1, Nat.cast_one] at h2
      have hsum_nn : 0 ≤ ∑ i ∈ I, w i ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg (w i)
      nlinarith
    have hcs_div : 1 / (2 * s * ((d : ℝ) - 1)) ≤ (1 / (2 * s)) * ∑ i ∈ I, w i ^ 2 := by
      rw [div_le_iff₀ (by positivity : 0 < 2 * s * ((d : ℝ) - 1))]
      have hrew : ((1 / (2 * s)) * ∑ i ∈ I, w i ^ 2) * (2 * s * ((d : ℝ) - 1)) =
          ((d : ℝ) - 1) * ∑ i ∈ I, w i ^ 2 := by field_simp [hs_pos.ne']
      linarith
    have hysq : ‖y‖ ^ 2 < η ^ 2 := sq_lt_sq' (by linarith [norm_nonneg y]) hy_norm
    linarith
  have hnonpos : 1 / (2 * s * ((d : ℝ) - 1)) + (1 - 1 / (2 * s)) ≤ 0 := by
    by_contra hgt
    push Not at hgt
    set gap : ℝ := 1 / (2 * s * ((d : ℝ) - 1)) + (1 - 1 / (2 * s))
    have hη_pos : 0 < Real.sqrt (gap / 2) := Real.sqrt_pos.mpr (by linarith)
    have hle := h_any_eps (Real.sqrt (gap / 2)) hη_pos
    rw [Real.sq_sqrt (by linarith)] at hle
    linarith
  have hmul := mul_le_mul_of_nonneg_left hnonpos (by positivity : 0 ≤ 2 * s * ((d : ℝ) - 1))
  have hsimp : 2 * s * ((d : ℝ) - 1) * (1 / (2 * s * ((d : ℝ) - 1)) + (1 - 1 / (2 * s))) =
      2 * s * ((d : ℝ) - 1) - ((d : ℝ) - 2) := by
    field_simp [hs_pos.ne', hd_pos.ne']; ring
  rw [hsimp, mul_zero] at hmul
  rw [le_div_iff₀ (by linarith : 0 < 2 * ((d : ℝ) - 1))]
  linarith

/-! ### 2. General-Dimension Spherical Jung Hyperplane Bound (`d ≥ 2`) -/

/-- **General-Dimension Spherical Jung Hyperplane Bound (`d ≥ 2`)**:
Every nonempty compact `C ⊆ n^⊥ ∩ S^{d-1}` (`‖n‖ = 1`) with `⟨u, v⟩ ≥ 1/2` lies in a spherical cap
centered at some `c ∈ n^⊥ ∩ S^{d-1}` with `⟨c, u⟩ ≥ √(1 - (d - 2) / (2(d - 1)))`. -/
theorem spherical_jung_hyperplane_bound_all_d_proof
    {d : ℕ} (hd : 2 ≤ d)
    (n : EuclideanSpace ℝ (Fin d)) (hn : ‖n‖ = 1)
    (C : Set (EuclideanSpace ℝ (Fin d)))
    (hC_sub : C ⊆ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (hC_comp : IsCompact C) (hC_ne : C.Nonempty)
    (hC_plane : ∀ u ∈ C, inner ℝ n u = 0)
    (hC_diam : ∀ u ∈ C, ∀ v ∈ C, (1 / 2 : ℝ) ≤ inner ℝ u v) :
    ∃ c : EuclideanSpace ℝ (Fin d),
      ‖c‖ = 1 ∧ inner ℝ n c = 0 ∧
      ∀ u ∈ C, Real.sqrt (1 - ((d : ℝ) - 2) / (2 * ((d : ℝ) - 1))) ≤ inner ℝ c u := by
  let Ed := EuclideanSpace ℝ (Fin d)
  let Sn : Set Ed := Metric.sphere (0 : Ed) 1 ∩ {x : Ed | inner ℝ n x = 0}
  have hSn_comp : IsCompact Sn :=
    (isCompact_sphere (0 : Ed) 1).of_isClosed_subset
      (isClosed_sphere.inter (isClosed_eq (continuous_const.inner continuous_id) continuous_const))
      inter_subset_left
  obtain ⟨u₀, hu₀⟩ := hC_ne
  have hSn_ne : Sn.Nonempty := ⟨u₀, hC_sub hu₀, hC_plane u₀ hu₀⟩
  let f : Ed → ℝ := fun x ↦ sInf ((fun u : Ed ↦ inner ℝ x u) '' C)
  have hf_att : ∀ x : Ed, ∃ u ∈ C, inner ℝ x u = f x ∧ ∀ v ∈ C, f x ≤ inner ℝ x v := by
    intro x
    obtain ⟨u, huC, humin⟩ := hC_comp.exists_isMinOn ⟨u₀, hu₀⟩
      (continuous_const.inner continuous_id : Continuous fun v : Ed ↦ inner ℝ x v).continuousOn
    have hle : IsLeast ((fun v : Ed ↦ inner ℝ x v) '' C) (inner ℝ x u) :=
      ⟨⟨u, huC, rfl⟩, by rintro _ ⟨v, hv, rfl⟩; exact humin hv⟩
    refine ⟨u, huC, hle.csInf_eq.symm, fun v hv ↦ ?_⟩
    dsimp only [f]
    rw [hle.csInf_eq]; exact humin hv
  have hf_lip : LipschitzWith 1 f := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    simp only [NNReal.coe_one, one_mul, Real.dist_eq, abs_le]
    obtain ⟨ux, huxC, hux_eq, hux_min⟩ := hf_att x
    obtain ⟨uy, huyC, huy_eq, huy_min⟩ := hf_att y
    have hux1 : ‖ux‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hC_sub huxC
    have huy1 : ‖uy‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hC_sub huyC
    have h1 : f x - f y ≤ dist x y := by
      have hle1 : f x ≤ inner ℝ x uy := hux_min uy huyC
      have hdiff : inner ℝ x uy - inner ℝ y uy = inner ℝ (x - y) uy := (inner_sub_left x y uy).symm
      have hcs : inner ℝ (x - y) uy ≤ ‖x - y‖ * ‖uy‖ := real_inner_le_norm (x - y) uy
      rw [huy1, mul_one, ← dist_eq_norm] at hcs
      linarith
    have h2 : f y - f x ≤ dist x y := by
      have hle2 : f y ≤ inner ℝ y ux := huy_min ux huxC
      have hdiff : inner ℝ y ux - inner ℝ x ux = inner ℝ (y - x) ux := (inner_sub_left y x ux).symm
      have hcs : inner ℝ (y - x) ux ≤ ‖y - x‖ * ‖ux‖ := real_inner_le_norm (y - x) ux
      rw [hux1, mul_one, ← dist_eq_norm, dist_comm] at hcs
      linarith
    exact ⟨by linarith, h1⟩
  obtain ⟨c, hcSn, hcmax⟩ := hSn_comp.exists_isMaxOn hSn_ne hf_lip.continuous.continuousOn
  have hc1 : ‖c‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hcSn.1
  have hnc : inner ℝ n c = 0 := hcSn.2
  set m : ℝ := f c
  have hm_le_all : ∀ u ∈ C, m ≤ inner ℝ c u := (hf_att c).choose_spec.2.2
  have hm_ge_half : (1 / 2 : ℝ) ≤ m := by
    have hle : f u₀ ≤ m := hcmax ⟨hC_sub hu₀, hC_plane u₀ hu₀⟩
    obtain ⟨v, hvC, hv_eq, _⟩ := hf_att u₀
    have hv_half : (1 / 2 : ℝ) ≤ inner ℝ u₀ v := hC_diam u₀ hu₀ v hvC
    linarith
  have hm_le_one : m ≤ 1 := by
    have h1 := hm_le_all u₀ hu₀
    have hu₀1 : ‖u₀‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hC_sub hu₀
    have hcs := real_inner_le_norm c u₀
    rw [hc1, hu₀1, mul_one] at hcs
    linarith
  refine ⟨c, hc1, hnc, fun u hu ↦ ?_⟩
  have hd_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hbound_le1 : 1 - ((d : ℝ) - 2) / (2 * ((d : ℝ) - 1)) ≤ 1 := by
    have hnn : 0 ≤ ((d : ℝ) - 2) / (2 * ((d : ℝ) - 1)) := by
      have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      exact div_nonneg (by linarith) (by linarith)
    linarith
  by_cases hm1 : m = 1
  · have hsqrt_le : Real.sqrt (1 - ((d : ℝ) - 2) / (2 * ((d : ℝ) - 1))) ≤ 1 := by
      have h1 : Real.sqrt (1 - ((d : ℝ) - 2) / (2 * ((d : ℝ) - 1))) ≤ Real.sqrt 1 :=
        Real.sqrt_le_sqrt hbound_le1
      rwa [Real.sqrt_one] at h1
    linarith [hm_le_all u hu]
  have hm_lt1 : m < 1 := lt_of_le_of_ne hm_le_one hm1
  set s : ℝ := 1 - m ^ 2
  have hs_pos : 0 < s := by dsimp only [s]; nlinarith
  have hs_le : s ≤ 3 / 4 := by dsimp only [s]; nlinarith
  have hm_eq_sqrt : m = Real.sqrt (1 - s) := by
    have h1ms : 1 - s = m ^ 2 := by dsimp only [s]; ring
    rw [h1ms, Real.sqrt_sq (by linarith)]
  -- Show `s ≤ (d - 2) / (2(d - 1))` via Hahn-Banach separation + Carathéodory in `{c, n}^⊥`:
  have hs_bound : s ≤ ((d : ℝ) - 2) / (2 * ((d : ℝ) - 1)) := by
    let Kp : Set Ed := {x ∈ C | inner ℝ c x = m}
    have hKp_comp : IsCompact Kp :=
      hC_comp.of_isClosed_subset
        (hC_comp.isClosed.inter (isClosed_eq (continuous_const.inner continuous_id) continuous_const))
        (fun _ hx ↦ hx.1)
    have hKp_ne : Kp.Nonempty := by
      obtain ⟨u₁, hu₁C, hu₁_eq, _⟩ := hf_att c
      exact ⟨u₁, hu₁C, hu₁_eq⟩
    let r : ℝ := Real.sqrt s
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hs_pos
    have hr_sq : r ^ 2 = s := Real.sq_sqrt hs_pos.le
    let φ : Ed → Ed := fun x ↦ r⁻¹ • (x - m • c)
    let Tp : Set Ed := φ '' Kp
    have hφ_cont : Continuous φ :=
      (continuous_id.sub continuous_const).const_smul r⁻¹
    have hTp_comp : IsCompact Tp := hKp_comp.image hφ_cont
    have hTp_props : ∀ t ∈ Tp, ‖t‖ = 1 ∧ inner ℝ c t = 0 ∧ inner ℝ n t = 0 := by
      rintro _ ⟨x, ⟨hxC, hcx⟩, rfl⟩
      have hx1 : ‖x‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hC_sub hxC
      have hnx : inner ℝ n x = 0 := hC_plane x hxC
      have hct : inner ℝ c (φ x) = 0 := by
        simp only [φ, real_inner_smul_right, inner_sub_right, real_inner_self_eq_norm_sq, hc1,
          one_pow, hcx]; ring
      have hnt : inner ℝ n (φ x) = 0 := by
        simp only [φ, real_inner_smul_right, inner_sub_right, hnx, hnc]; ring
      have ht_sq : ‖φ x‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq]
        dsimp only [φ]
        rw [real_inner_smul_left, real_inner_smul_right, inner_sub_left, inner_sub_right,
          inner_sub_right, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
          real_inner_smul_left, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
          real_inner_comm c x, hx1, hc1, hcx]
        have h1 : r⁻¹ * (r⁻¹ * (1 ^ 2 - m * m - (m * m - m * (m * 1 ^ 2)))) = (1 - m ^ 2) / r ^ 2 := by
          field_simp [hr_pos.ne']; ring
        rw [h1, hr_sq]
        exact div_self hs_pos.ne'
      have ht1 : ‖φ x‖ = 1 := by nlinarith [norm_nonneg (φ x)]
      exact ⟨ht1, hct, hnt⟩
    have hTp_sep : ∀ t₁ ∈ Tp, ∀ t₂ ∈ Tp, 1 - 1 / (2 * s) ≤ inner ℝ t₁ t₂ := by
      rintro _ ⟨x₁, ⟨hx₁C, hcx₁⟩, rfl⟩ _ ⟨x₂, ⟨hx₂C, hcx₂⟩, rfl⟩
      have hx₁₂ : (1 / 2 : ℝ) ≤ inner ℝ x₁ x₂ := hC_diam x₁ hx₁C x₂ hx₂C
      have hdot : inner ℝ (φ x₁) (φ x₂) = (inner ℝ x₁ x₂ - m ^ 2) / s := by
        dsimp only [φ]
        rw [real_inner_smul_left, real_inner_smul_right, inner_sub_left, inner_sub_right,
          inner_sub_right, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
          real_inner_smul_left, real_inner_self_eq_norm_sq, real_inner_comm c x₁, hc1, hcx₁, hcx₂]
        rw [← hr_sq]; field_simp [hr_pos.ne']; ring
      rw [hdot, le_div_iff₀ hs_pos]
      have hstep : (1 - 1 / (2 * s)) * s = s - 1 / 2 := by field_simp [hs_pos.ne']
      rw [hstep]; dsimp only [s]; linarith
    -- Step A: `0 ∈ closure (convexHull ℝ Tp)`
    have h0_mem : (0 : Ed) ∈ closure (convexHull ℝ Tp) := by
      by_contra h0_not
      obtain ⟨l, α, hα0, hα_sep⟩ :=
        geometric_hahn_banach_point_closed (convex_convexHull ℝ Tp).closure isClosed_closure h0_not
      let v : Ed := (InnerProductSpace.toDual ℝ Ed).symm l
      have hv : ∀ z : Ed, inner ℝ v z = l z := fun z ↦ by simp [v]
      have hα_pos : 0 < α := by simpa [map_zero] using hα0
      let w : Ed := v - inner ℝ v c • c - inner ℝ v n • n
      have hcn : inner ℝ c n = 0 := by rw [real_inner_comm]; exact hnc
      have hwc : inner ℝ w c = 0 := by
        dsimp only [w]
        rw [inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
          real_inner_self_eq_norm_sq, hc1, hnc]; ring
      have hwn : inner ℝ w n = 0 := by
        dsimp only [w]
        rw [inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
          real_inner_self_eq_norm_sq, hn, hcn]; ring
      have hw_tp : ∀ t ∈ Tp, α < inner ℝ w t := by
        intro t ht
        have ⟨_, hct, hnt⟩ := hTp_props t ht
        have heq : inner ℝ w t = inner ℝ v t := by
          simp only [w, inner_sub_left, real_inner_smul_left, hct, hnt]; ring
        rw [heq, hv t]
        exact hα_sep t (subset_closure (subset_convexHull ℝ Tp ht))
      have hw_ne : w ≠ 0 := by
        intro h0
        obtain ⟨x₁, hx₁⟩ := hKp_ne
        have := hw_tp (φ x₁) ⟨x₁, hx₁, rfl⟩
        rw [h0, inner_zero_left] at this
        linarith
      let U : Set Ed := {x : Ed | α * r / 2 < inner ℝ w x}
      have hU_open : IsOpen U :=
        isOpen_lt continuous_const (continuous_const.inner continuous_id)
      have hKp_sub_U : Kp ⊆ U := by
        rintro x ⟨hxC, hcx⟩
        have h1 := hw_tp (φ x) ⟨x, ⟨hxC, hcx⟩, rfl⟩
        have hwx : inner ℝ w (φ x) = r⁻¹ * inner ℝ w x := by
          simp only [φ, real_inner_smul_right, inner_sub_right, hwc]; ring
        rw [hwx] at h1
        have h2 : α * r < inner ℝ w x := by
          have := mul_lt_mul_of_pos_right h1 hr_pos
          rwa [mul_comm r⁻¹, mul_assoc, inv_mul_cancel₀ hr_pos.ne', mul_one] at this
        have hαr_pos : 0 < α * r := mul_pos hα_pos hr_pos
        change α * r / 2 < inner ℝ w x
        linarith
      let D : Set Ed := C \ U
      have hD_comp : IsCompact D := hC_comp.diff hU_open
      have hgap : ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ D, m + δ ≤ inner ℝ c x := by
        by_cases hD_ne : D.Nonempty
        · obtain ⟨xd, hxdD, hxd_min⟩ := hD_comp.exists_isMinOn hD_ne
            (continuous_const.inner continuous_id : Continuous fun x : Ed ↦ inner ℝ c x).continuousOn
          have hgt : m < inner ℝ c xd := by
            have hle := hm_le_all xd hxdD.1
            refine lt_of_le_of_ne hle fun heq ↦ hxdD.2 (hKp_sub_U ⟨hxdD.1, heq.symm⟩)
          refine ⟨inner ℝ c xd - m, sub_pos.mpr hgt, fun x hx ↦ ?_⟩
          have hmin : inner ℝ c xd ≤ inner ℝ c x := hxd_min hx
          linarith
        · rw [Set.not_nonempty_iff_eq_empty] at hD_ne
          exact ⟨1, one_pos, fun x hx ↦ by rw [hD_ne] at hx; exact False.elim hx⟩
      obtain ⟨δ, hδ_pos, hD_gap⟩ := hgap
      obtain ⟨ε, hε_pos, hε_U, hε_D⟩ :=
        exists_jung_perturb_eps (by linarith : 0 < m) hr_pos hα_pos (norm_nonneg w) hδ_pos
      let raw : Ed := c + ε • w
      have hcw_eq : inner ℝ c w = 0 := by rw [real_inner_comm]; exact hwc
      have hnw_eq : inner ℝ n w = 0 := by rw [real_inner_comm]; exact hwn
      have hraw_sq : ‖raw‖ ^ 2 = 1 + ε ^ 2 * ‖w‖ ^ 2 := by
        rw [norm_add_sq_real, hc1, one_pow, norm_smul, Real.norm_eq_abs, abs_of_pos hε_pos,
          mul_pow, real_inner_smul_right, hcw_eq, mul_zero, mul_zero, add_zero]
      have hraw_pos : 0 < ‖raw‖ := by nlinarith [norm_nonneg raw, hraw_sq, sq_nonneg (ε * ‖w‖)]
      have hraw_le : ‖raw‖ ≤ 1 + ε ^ 2 * ‖w‖ ^ 2 / 2 := by
        have h1 : 0 ≤ 1 + ε ^ 2 * ‖w‖ ^ 2 / 2 := by positivity
        nlinarith [sq_nonneg (ε ^ 2 * ‖w‖ ^ 2 / 2), hraw_sq]
      have hraw_tri : ‖raw‖ ≤ 1 + ε * ‖w‖ := by
        calc ‖raw‖ = ‖c + ε • w‖ := rfl
          _ ≤ ‖c‖ + ‖ε • w‖ := norm_add_le _ _
          _ = 1 + ε * ‖w‖ := by rw [hc1, norm_smul, Real.norm_eq_abs, abs_of_pos hε_pos]
      let c' : Ed := ‖raw‖⁻¹ • raw
      have hc'_Sn : c' ∈ Sn := by
        refine ⟨?_, ?_⟩
        · rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
            abs_of_pos hraw_pos, inv_mul_cancel₀ hraw_pos.ne']
        · change inner ℝ n c' = 0
          dsimp only [c', raw]
          rw [real_inner_smul_right, inner_add_right, real_inner_smul_right, hnc, hnw_eq]; ring
      have hstrict : ∀ x ∈ C, m < inner ℝ c' x := by
        intro x hxC
        have hx1 : ‖x‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hC_sub hxC
        have hrew : inner ℝ c' x = (inner ℝ c x + ε * inner ℝ w x) / ‖raw‖ := by
          simp only [c', raw, real_inner_smul_left, inner_add_left]; ring
        rw [hrew, lt_div_iff₀ hraw_pos]
        by_cases hxU : x ∈ U
        · have hwx : α * r / 2 < inner ℝ w x := hxU
          have hcx : m ≤ inner ℝ c x := hm_le_all x hxC
          have h1 : m * ‖raw‖ ≤ m * (1 + ε ^ 2 * ‖w‖ ^ 2 / 2) :=
            mul_le_mul_of_nonneg_left hraw_le (by linarith)
          have h2 : ε * (α * r / 2) < ε * inner ℝ w x := mul_lt_mul_of_pos_left hwx hε_pos
          linarith
        · have hxD : x ∈ D := ⟨hxC, hxU⟩
          have hcx : m + δ ≤ inner ℝ c x := hD_gap x hxD
          have hwx_lb : -‖w‖ ≤ inner ℝ w x := by
            have := neg_le_of_abs_le (abs_real_inner_le_norm w x)
            rwa [hx1, mul_one] at this
          have h1 : m * ‖raw‖ ≤ m * (1 + ε * ‖w‖) :=
            mul_le_mul_of_nonneg_left hraw_tri (by linarith)
          have h2 : -(ε * ‖w‖) ≤ ε * inner ℝ w x := by
            have := mul_le_mul_of_nonneg_left hwx_lb hε_pos.le
            linarith
          linarith
      obtain ⟨x_min, hx_minC, hx_min_eq, _⟩ := hf_att c'
      have hfc'_gt : m < f c' := by rw [← hx_min_eq]; exact hstrict x_min hx_minC
      have hfc'_le : f c' ≤ m := hcmax hc'_Sn
      linarith
    -- Step B: Carathéodory in `V = (span {c, n})ᗮ` (finrank `d - 2`):
    let P : Submodule ℝ Ed := Submodule.span ℝ ({c, n} : Set Ed)
    let V : Submodule ℝ Ed := Pᗮ
    have hV_finrank : Module.finrank ℝ V = d - 2 := by
      have hP_fr : Module.finrank ℝ P = 2 := by
        have hcn_eq : inner ℝ c n = 0 := by rw [real_inner_comm]; exact hnc
        have hli : LinearIndependent ℝ ![c, n] := by
          refine Fintype.linearIndependent_iff.mpr fun g hg i ↦ ?_
          rw [Fin.sum_univ_two] at hg
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hg
          fin_cases i
          · have h0 := congrArg (inner ℝ c) hg
            simp only [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
              hc1, one_pow, hcn_eq, inner_zero_right] at h0
            change g 0 = 0; linarith
          · have h0 := congrArg (inner ℝ n) hg
            simp only [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
              hn, one_pow, hnc, inner_zero_right] at h0
            change g 1 = 0; linarith
        have hspan : Submodule.span ℝ (Set.range ![c, n]) = P := by
          congr 1; ext x; simp [or_comm]
        rw [← hspan, finrank_span_eq_card hli, Fintype.card_fin]
      have hadd := Submodule.finrank_add_finrank_orthogonal P
      rw [hP_fr, finrank_euclideanSpace_fin] at hadd
      change 2 + Module.finrank ℝ V = d at hadd
      omega
    have hTp_V : ∀ t ∈ Tp, t ∈ V := by
      intro t ht
      have ⟨_, hct, hnt⟩ := hTp_props t ht
      rw [Submodule.mem_orthogonal]
      intro y hy
      rw [Submodule.mem_span_pair] at hy
      obtain ⟨a, b, rfl⟩ := hy
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hct, hnt]; ring
    exact caratheodory_subspace_sep_bound hd V hV_finrank Tp hTp_V
      (fun t ht ↦ (hTp_props t ht).1) hs_pos hTp_sep h0_mem
  calc Real.sqrt (1 - ((d : ℝ) - 2) / (2 * ((d : ℝ) - 1)))
      ≤ Real.sqrt (1 - s) := Real.sqrt_le_sqrt (by linarith)
    _ = m := hm_eq_sqrt.symm
    _ ≤ inner ℝ c u := hm_le_all u hu

/-! ### 3. General-Dimension Jung Spectral & Full-Support Theorem (`d ≥ 2`) -/

/-- **General-Dimension Jung Spectral & Full-Support Theorem (`d ≥ 2`)**. -/
theorem jung_spectral_theorem_all_d_proof
    {d : ℕ} (hd : 2 ≤ d)
    (s : ℝ) (hs0 : ((d : ℝ) - 2) / (2 * ((d : ℝ) - 1)) < s)
    (hs1 : s ≤ ((d : ℝ) - 1) / (2 * (d : ℝ)))
    (t : Fin d → EuclideanSpace ℝ (Fin d))
    (w : Fin d → ℝ)
    (ht_norm : ∀ i, ‖t i‖ = 1)
    (hw_nn : ∀ i, 0 ≤ w i)
    (hw_sum : ∑ i : Fin d, w i = 1)
    (h_bary : ∑ i : Fin d, w i • t i = 0)
    (h_sep : ∀ i j : Fin d, i ≠ j → 0 < w i → 0 < w j →
      -(1 / (2 * s) - 1) ≤ inner ℝ (t i) (t j)) :
    (∀ i : Fin d, w i ≤ 1 - 2 * s) ∧
    (∀ x : EuclideanSpace ℝ (Fin d),
      ∑ i : Fin d, w i * (inner ℝ (t i) x) ^ 2 ≤ (1 / (2 * s) - 1) * ‖x‖ ^ 2) ∧
    (∀ i : Fin d, 0 < w i) ∧
    (∏ i : Fin d, w i ≤ (1 / (d : ℝ)) ^ d) := by
  have hd_r : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hs_pos : 0 < s := by
    have hnn : 0 ≤ ((d : ℝ) - 2) / (2 * ((d : ℝ) - 1)) := div_nonneg (by linarith) (by linarith)
    linarith
  have hs_lt_half : s < 1 / 2 := by
    have hlt : ((d : ℝ) - 1) / (2 * (d : ℝ)) < 1 / 2 := by
      rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
    linarith
  set α : ℝ := 1 / (2 * s) - 1
  have hα_pos : 0 < α := by
    dsimp only [α]; rw [sub_pos, one_lt_div (by linarith)]; linarith
  have h1pα : 1 + α = 1 / (2 * s) := by dsimp only [α]; ring
  -- Part 1: `w i ≤ 1 - 2s`
  have hpart1 : ∀ i : Fin d, w i ≤ 1 - 2 * s := by
    intro i
    by_cases hwi : w i = 0
    · linarith
    · have hwi_pos : 0 < w i := lt_of_le_of_ne (hw_nn i) (Ne.symm hwi)
      have h0 : inner ℝ (t i) (∑ j : Fin d, w j • t j) = 0 := by rw [h_bary, inner_zero_right]
      rw [inner_sum] at h0
      have hterm : ∀ j : Fin d, j ≠ i → -α * w j ≤ inner ℝ (t i) (w j • t j) := by
        intro j hji
        rw [real_inner_smul_right]
        by_cases hwj : w j = 0
        · simp [hwj]
        · have hwj_pos : 0 < w j := lt_of_le_of_ne (hw_nn j) (Ne.symm hwj)
          have hsep := h_sep i j hji.symm hwi_pos hwj_pos
          nlinarith
      have hsplit : ∑ j : Fin d, inner ℝ (t i) (w j • t j) =
          w i + ∑ j ∈ Finset.univ.erase i, inner ℝ (t i) (w j • t j) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        congr 1
        rw [real_inner_smul_right, real_inner_self_eq_norm_sq, ht_norm i, one_pow, mul_one]
      have hsum_er : ∑ j ∈ Finset.univ.erase i, (-α * w j) ≤
          ∑ j ∈ Finset.univ.erase i, inner ℝ (t i) (w j • t j) :=
        Finset.sum_le_sum fun j hj ↦ hterm j (Finset.ne_of_mem_erase hj)
      have hsum_w_er : ∑ j ∈ Finset.univ.erase i, w j = 1 - w i := by
        have := Finset.add_sum_erase Finset.univ w (Finset.mem_univ i); linarith
      rw [← Finset.mul_sum, hsum_w_er] at hsum_er
      have hineq : (1 + α) * w i ≤ α := by linarith
      rw [h1pα] at hineq
      have hmul := mul_le_mul_of_nonneg_left hineq (by linarith : 0 ≤ 2 * s)
      have hlhs : 2 * s * (1 / (2 * s) * w i) = w i := by field_simp [hs_pos.ne']
      have hrhs : 2 * s * α = 1 - 2 * s := by dsimp only [α]; field_simp [hs_pos.ne']
      linarith
  -- Part 2: Spectral bound `∑ w i ⟨t i, x⟩² ≤ α ‖x‖²`
  have hpart2 : ∀ x : EuclideanSpace ℝ (Fin d),
      ∑ i : Fin d, w i * (inner ℝ (t i) x) ^ 2 ≤ α * ‖x‖ ^ 2 := by
    intro x
    let y : Fin d → ℝ := fun i ↦ inner ℝ (t i) x
    let u : EuclideanSpace ℝ (Fin d) := ∑ i : Fin d, (w i * y i) • t i
    have hq_val : inner ℝ u x = ∑ i : Fin d, w i * (y i) ^ 2 := by
      simp only [u, sum_inner, real_inner_smul_left]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; dsimp only [y]; ring
    have hq_nn : 0 ≤ inner ℝ u x := by
      rw [hq_val]; exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw_nn i) (sq_nonneg _)
    by_cases hq0 : inner ℝ u x = 0
    · rw [← hq_val, hq0]; positivity
    · have hq_pos : 0 < inner ℝ u x := lt_of_le_of_ne hq_nn (Ne.symm hq0)
      have hwy_sum : ∑ i : Fin d, w i * y i = 0 := by
        have : inner ℝ (∑ i : Fin d, w i • t i) x = 0 := by rw [h_bary, inner_zero_left]
        simpa [sum_inner, real_inner_smul_left, y] using this
      let M : Fin d → Fin d → ℝ := fun i j ↦ w i * w j * (inner ℝ (t i) (t j) + α)
      have hM_nn : ∀ i j : Fin d, 0 ≤ M i j := by
        intro i j; dsimp only [M]
        by_cases hwi : w i = 0
        · simp [hwi]
        · by_cases hwj : w j = 0
          · simp [hwj]
          · have hwi_p : 0 < w i := lt_of_le_of_ne (hw_nn i) (Ne.symm hwi)
            have hwj_p : 0 < w j := lt_of_le_of_ne (hw_nn j) (Ne.symm hwj)
            by_cases hij : i = j
            · subst hij
              rw [real_inner_self_eq_norm_sq, ht_norm i, one_pow]
              exact mul_nonneg (mul_nonneg hwi_p.le hwj_p.le) (by linarith)
            · exact mul_nonneg (mul_nonneg hwi_p.le hwj_p.le) (by linarith [h_sep i j hij hwi_p hwj_p])
      have hM_sym : ∀ i j : Fin d, M i j = M j i := fun i j ↦ by
        dsimp only [M]; rw [real_inner_comm]; ring
      have hM_row : ∀ i : Fin d, ∑ j : Fin d, M i j = α * w i := by
        intro i
        have hb : ∑ j : Fin d, w j * inner ℝ (t i) (t j) = 0 := by
          have : inner ℝ (t i) (∑ j : Fin d, w j • t j) = 0 := by rw [h_bary, inner_zero_right]
          simpa [inner_sum, real_inner_smul_right] using this
        calc ∑ j : Fin d, M i j
            = w i * (∑ j : Fin d, w j * inner ℝ (t i) (t j) + α * ∑ j : Fin d, w j) := by
                rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ ↦ ?_; dsimp only [M]; ring
          _ = α * w i := by rw [hb, hw_sum]; ring
      have hu_sq : ‖u‖ ^ 2 = ∑ i : Fin d, ∑ j : Fin d, M i j * (y i * y j) := by
        have h1 : ‖u‖ ^ 2 = ∑ i : Fin d, ∑ j : Fin d, (w i * w j * inner ℝ (t i) (t j)) * (y i * y j) := by
          rw [← real_inner_self_eq_norm_sq]
          simp only [u, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [real_inner_comm (t j) (t i)]; ring
        have h2 : ∑ i : Fin d, ∑ j : Fin d, (w i * w j * α) * (y i * y j) = 0 := by
          calc ∑ i : Fin d, ∑ j : Fin d, (w i * w j * α) * (y i * y j)
              = ∑ i : Fin d, (α * (w i * y i)) * (∑ j : Fin d, w j * y j) := by
                  refine Finset.sum_congr rfl fun i _ ↦ ?_
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
            _ = 0 := by simp [hwy_sum]
        have hadd : ∑ i : Fin d, ∑ j : Fin d, M i j * (y i * y j) =
            (∑ i : Fin d, ∑ j : Fin d, (w i * w j * inner ℝ (t i) (t j)) * (y i * y j)) +
            (∑ i : Fin d, ∑ j : Fin d, (w i * w j * α) * (y i * y j)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ by dsimp only [M]; ring
        linarith
      have hu_le : ‖u‖ ^ 2 ≤ α * inner ℝ u x := by
        calc ‖u‖ ^ 2 = ∑ i : Fin d, ∑ j : Fin d, M i j * (y i * y j) := hu_sq
          _ ≤ ∑ i : Fin d, ∑ j : Fin d, M i j * (((y i) ^ 2 + (y j) ^ 2) / 2) := by
                refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
                have h2 : y i * y j ≤ ((y i) ^ 2 + (y j) ^ 2) / 2 := by nlinarith [sq_nonneg (y i - y j)]
                exact mul_le_mul_of_nonneg_left h2 (hM_nn i j)
          _ = (1 / 2 : ℝ) * (∑ i : Fin d, (y i) ^ 2 * ∑ j : Fin d, M i j) +
              (1 / 2 : ℝ) * (∑ j : Fin d, (y j) ^ 2 * ∑ i : Fin d, M i j) := by
                have hsplit : ∀ i : Fin d,
                    ∑ j : Fin d, M i j * (((y i) ^ 2 + (y j) ^ 2) / 2) =
                    (1 / 2 : ℝ) * ((y i) ^ 2 * ∑ j : Fin d, M i j) +
                    (1 / 2 : ℝ) * ∑ j : Fin d, M i j * (y j) ^ 2 := fun i ↦ by
                  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
                  refine Finset.sum_congr rfl fun j _ ↦ by ring
                simp_rw [hsplit]
                rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
                congr 2
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
          _ = α * inner ℝ u x := by
                have hcol : ∀ j : Fin d, ∑ i : Fin d, M i j = α * w j := fun j ↦ by
                  simpa only [hM_sym] using hM_row j
                simp_rw [hM_row, hcol]
                rw [hq_val, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun i _ ↦ by ring
      have hcs : (inner ℝ u x) ^ 2 ≤ ‖u‖ ^ 2 * ‖x‖ ^ 2 := by
        have h3 := abs_real_inner_le_norm u x
        have h4 : |inner ℝ u x| ^ 2 ≤ (‖u‖ * ‖x‖) ^ 2 :=
          sq_le_sq.mpr (by rw [abs_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]; exact h3)
        rw [sq_abs, mul_pow] at h4; exact h4
      have hmul : (inner ℝ u x) ^ 2 ≤ (α * inner ℝ u x) * ‖x‖ ^ 2 :=
        hcs.trans (mul_le_mul_of_nonneg_right hu_le (sq_nonneg _))
      have hfinal : inner ℝ u x ≤ α * ‖x‖ ^ 2 := by nlinarith
      rwa [hq_val] at hfinal
  -- Part 3: Full support `∀ i, 0 < w i` (from `s > (d - 2) / (2(d - 1))`)
  have hpart3 : ∀ i : Fin d, 0 < w i := by
    intro i₀
    by_contra hle
    have hwi0 : w i₀ = 0 := le_antisymm (le_of_not_gt hle) (hw_nn i₀)
    let S : Finset (Fin d) := Finset.univ.erase i₀
    have hS_sum : ∑ i ∈ S, w i = 1 := by
      have := Finset.add_sum_erase Finset.univ w (Finset.mem_univ i₀); linarith
    have hS_bary : ∑ i ∈ S, w i • t i = 0 := by
      have := Finset.add_sum_erase Finset.univ (fun i ↦ w i • t i) (Finset.mem_univ i₀)
      rw [hwi0, zero_smul, zero_add] at this
      exact this.trans h_bary
    have hsq0 : (0 : ℝ) = ∑ i ∈ S, ∑ j ∈ S, w i * w j * inner ℝ (t i) (t j) := by
      have h0 : ‖∑ i ∈ S, w i • t i‖ ^ 2 = 0 := by rw [hS_bary, norm_zero, zero_pow two_ne_zero]
      rw [← real_inner_self_eq_norm_sq, sum_inner] at h0
      simp_rw [inner_sum, real_inner_smul_left, real_inner_smul_right] at h0
      convert h0.symm using 2 with i _
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hterm : ∀ i ∈ S, ∀ j ∈ S,
        (if i = j then w i ^ 2 else -α * (w i * w j)) ≤ w i * w j * inner ℝ (t i) (t j) := by
      intro i _ j _
      split_ifs with hij
      · subst hij; rw [real_inner_self_eq_norm_sq, ht_norm i, one_pow, mul_one, sq]
      · by_cases hwi : w i = 0
        · simp [hwi]
        · by_cases hwj : w j = 0
          · simp [hwj]
          · have hwi_p : 0 < w i := lt_of_le_of_ne (hw_nn i) (Ne.symm hwi)
            have hwj_p : 0 < w j := lt_of_le_of_ne (hw_nn j) (Ne.symm hwj)
            have hsep := h_sep i j hij hwi_p hwj_p
            have hnn : 0 ≤ w i * w j := mul_nonneg hwi_p.le hwj_p.le
            nlinarith
    have hsum_le := Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦ hterm i hi j hj
    rw [← hsq0] at hsum_le
    have hsplit : ∑ i ∈ S, ∑ j ∈ S, (if i = j then w i ^ 2 else -α * (w i * w j)) =
        (1 + α) * ∑ i ∈ S, w i ^ 2 - α := by
      have htot : ∑ i ∈ S, ∑ j ∈ S, w i * w j = 1 := by
        calc ∑ i ∈ S, ∑ j ∈ S, w i * w j
            = ∑ i ∈ S, w i * ∑ j ∈ S, w j := Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
          _ = 1 := by simp [hS_sum]
      have hinner : ∀ i ∈ S,
          ∑ j ∈ S, (if i = j then w i ^ 2 else -α * (w i * w j)) =
          (1 + α) * w i ^ 2 - α * ∑ j ∈ S, w i * w j := by
        intro i hi
        rw [← Finset.add_sum_erase _ _ hi, if_pos rfl]
        have her : ∑ j ∈ S.erase i, (if i = j then w i ^ 2 else -α * (w i * w j)) =
            ∑ j ∈ S.erase i, -α * (w i * w j) :=
          Finset.sum_congr rfl fun j hj ↦ if_neg (Finset.ne_of_mem_erase hj).symm
        rw [her, ← Finset.mul_sum]
        have h2 := Finset.add_sum_erase S (fun j ↦ w i * w j) hi
        nlinarith [sq (w i)]
      rw [Finset.sum_congr rfl hinner, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum, htot, mul_one]
    have hcs_S : 1 ≤ ((d : ℝ) - 1) * ∑ i ∈ S, w i ^ 2 := by
      have h1 : (∑ i ∈ S, w i * 1) ^ 2 ≤ (∑ i ∈ S, w i ^ 2) * (∑ _i ∈ S, (1 : ℝ) ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq S w (fun _ ↦ 1)
      simp only [mul_one, one_pow, Finset.sum_const, nsmul_eq_mul, hS_sum] at h1
      have hScard : (S.card : ℝ) = (d : ℝ) - 1 := by
        have h1' : S.card = d - 1 := by simp [S]
        rw [h1', Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
      rw [hScard] at h1; linarith
    have hge_w : (1 + α) * ∑ i ∈ S, w i ^ 2 ≤ α := by linarith
    rw [h1pα] at hge_w
    have hdm1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
    have hmul := mul_le_mul_of_nonneg_left hge_w (by nlinarith : 0 ≤ 2 * s * ((d : ℝ) - 1))
    have hlhs : 2 * s * ((d : ℝ) - 1) * (1 / (2 * s) * ∑ i ∈ S, w i ^ 2) =
        ((d : ℝ) - 1) * ∑ i ∈ S, w i ^ 2 := by field_simp [hs_pos.ne']
    have hrhs : 2 * s * ((d : ℝ) - 1) * α = (1 - 2 * s) * ((d : ℝ) - 1) := by
      dsimp only [α]; field_simp [hs_pos.ne']
    rw [hlhs, hrhs] at hmul
    have hs_gt : (d : ℝ) - 2 < s * (2 * ((d : ℝ) - 1)) := (div_lt_iff₀ (by linarith)).mp hs0
    linarith
  -- Part 4: AM-GM `∏ i, w i ≤ (1 / d)^d`
  have hpart4 : ∏ i : Fin d, w i ≤ (1 / (d : ℝ)) ^ d := by
    have ham := Real.geom_mean_le_arith_mean_weighted Finset.univ
      (fun _ : Fin d ↦ (1 : ℝ) / (d : ℝ)) w
      (fun _ _ ↦ by positivity)
      (by simp [Finset.sum_const, nsmul_eq_mul, (by linarith : (d : ℝ) ≠ 0)])
      (fun i _ ↦ hw_nn i)
    have hsum_rhs : ∑ i : Fin d, (1 / (d : ℝ)) * w i = 1 / (d : ℝ) := by
      rw [← Finset.mul_sum, hw_sum, mul_one]
    rw [hsum_rhs] at ham
    have hprod_eq : (∏ i : Fin d, w i ^ ((1 : ℝ) / (d : ℝ))) ^ d = ∏ i : Fin d, w i := by
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul (hw_nn i), one_div_mul_cancel (by linarith : (d : ℝ) ≠ 0),
        Real.rpow_one]
    have hpow := pow_le_pow_left₀ (Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (hw_nn i) _) ham d
    rwa [hprod_eq] at hpow
  exact ⟨hpart1, hpart2, hpart3, hpart4⟩

/-! ### 4. General-Dimension Eigenvalue Product Lower Bound (`k ≥ 1`) -/

/-- **General-Dimension Eigenvalue Product Lower Bound (`k ≥ 1`)**:
If `0 ≤ λ i ≤ α`, `∑ λ i = 1`, and `(k - 1) α < 1`, then `α^(k-1) (1 - (k-1) α) ≤ ∏ λ i`. -/
theorem eigenvalue_product_lower_bound_all_d_proof
    {k : ℕ} (hk : 1 ≤ k)
    (lam : Fin k → ℝ) (α : ℝ)
    (hlam_nn : ∀ i, 0 ≤ lam i)
    (hlam_le : ∀ i, lam i ≤ α)
    (hlam_sum : ∑ i : Fin k, lam i = 1)
    (hα_lt : ((k : ℝ) - 1) * α < 1) :
    α ^ (k - 1) * (1 - ((k : ℝ) - 1) * α) ≤ ∏ i : Fin k, lam i := by
  -- Prove by strong induction on `m = #{i | lam i < α}`:
  suffices hmain : ∀ m : ℕ, ∀ f : Fin k → ℝ,
      (∀ i, 0 ≤ f i) → (∀ i, f i ≤ α) → (∑ i : Fin k, f i = 1) →
      (Finset.univ.filter (fun i : Fin k ↦ f i < α)).card = m →
      α ^ (k - 1) * (1 - ((k : ℝ) - 1) * α) ≤ ∏ i : Fin k, f i by
    exact hmain _ lam hlam_nn hlam_le hlam_sum rfl
  intro m
  induction m with
  | zero =>
    intro f hf_nn hf_le hf_sum hm0
    have hall_eq : ∀ i : Fin k, f i = α := fun i ↦ by
      have hnot : i ∉ Finset.univ.filter (fun j : Fin k ↦ f j < α) := by
        rw [Finset.card_eq_zero.mp hm0]; simp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
      exact le_antisymm (hf_le i) hnot
    by_cases hk1 : k = 1
    · subst hk1
      simp only [Nat.sub_self, pow_zero, Nat.cast_one, sub_self, zero_mul, sub_zero, one_mul,
        Fin.prod_univ_one]
      simpa [Fin.sum_univ_one] using hf_sum.ge
    · -- For `k ≥ 2`, `f i = α` gives `k * α = 1`, so `(k - 1) * α = 1 - α`,
      -- wait: `α > 0`, so `1 = k * α`, hence `α^(k-1) * (1 - (k-1)*α) = α^(k-1) * α = α^k = ∏ f i`!
      have hsum_k : (k : ℝ) * α = 1 := by
        calc (k : ℝ) * α = ∑ _i : Fin k, α := by simp [Finset.sum_const, nsmul_eq_mul]
          _ = ∑ i : Fin k, f i := Finset.sum_congr rfl fun i _ ↦ (hall_eq i).symm
          _ = 1 := hf_sum
      have hprod_k : ∏ i : Fin k, f i = α ^ k := by
        calc ∏ i : Fin k, f i = ∏ _i : Fin k, α := Finset.prod_congr rfl fun i _ ↦ hall_eq i
          _ = α ^ k := by simp [Finset.prod_const]
      rw [hprod_k]
      have hsub : 1 - ((k : ℝ) - 1) * α = α := by linarith
      rw [hsub, ← pow_succ, Nat.sub_add_cancel hk]
  | succ m ih =>
    intro f hf_nn hf_le hf_sum hm
    let S : Finset (Fin k) := Finset.univ.filter (fun i : Fin k ↦ f i < α)
    by_cases hm0 : m = 0
    · -- `S.card = 1`: unique `i₀` with `f i₀ < α`, all others equal `α`.
      rw [hm0] at hm
      obtain ⟨i₀, hS_eq⟩ := Finset.card_eq_one.mp hm
      have hother : ∀ i : Fin k, i ≠ i₀ → f i = α := by
        intro i hi
        have hnot : i ∉ S := by
          change i ∉ Finset.univ.filter (fun j : Fin k ↦ f j < α)
          rw [hS_eq]; simp [hi]
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
        exact le_antisymm (hf_le i) hnot
      have hsum_er : ∑ i ∈ Finset.univ.erase i₀, f i = ((k : ℝ) - 1) * α := by
        calc ∑ i ∈ Finset.univ.erase i₀, f i
            = ∑ _i ∈ Finset.univ.erase i₀, α :=
                Finset.sum_congr rfl fun i hi ↦ hother i (Finset.ne_of_mem_erase hi)
          _ = ((Finset.univ.erase i₀).card : ℝ) * α := by simp [Finset.sum_const, nsmul_eq_mul]
          _ = ((k : ℝ) - 1) * α := by
                have hc : (Finset.univ.erase i₀).card = k - 1 := by simp
                rw [hc, Nat.cast_sub hk, Nat.cast_one]
      have hfi0 : f i₀ = 1 - ((k : ℝ) - 1) * α := by
        have := Finset.add_sum_erase Finset.univ f (Finset.mem_univ i₀); linarith
      have hprod_eq : ∏ i : Fin k, f i = α ^ (k - 1) * (1 - ((k : ℝ) - 1) * α) := by
        rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i₀), hfi0, mul_comm]
        congr 1
        calc ∏ i ∈ Finset.univ.erase i₀, f i
            = ∏ _i ∈ Finset.univ.erase i₀, α :=
                Finset.prod_congr rfl fun i hi ↦ hother i (Finset.ne_of_mem_erase hi)
          _ = α ^ (Finset.univ.erase i₀).card := Finset.prod_const α
          _ = α ^ (k - 1) := by simp
      exact hprod_eq.ge
    · -- `S.card = m + 1 ≥ 2`: pick distinct `i, j ∈ S`, push `j` up to `α` and `i` down by `α - f j`.
      have hScard_eq : S.card = m + 1 := hm
      have hS_gt1 : 1 < S.card := by omega
      obtain ⟨i, hiS, j, hjS, hij⟩ := Finset.one_lt_card.mp hS_gt1
      have hfi_lt : f i < α := (Finset.mem_filter.mp hiS).2
      have hfj_lt : f j < α := (Finset.mem_filter.mp hjS).2
      have hk2 : 2 ≤ k := by
        have := Finset.card_le_univ S; rw [Fintype.card_fin] at this; omega
      have hrest_sum : ∑ r ∈ (Finset.univ.erase i).erase j, f r ≤ ((k : ℝ) - 2) * α := by
        calc ∑ r ∈ (Finset.univ.erase i).erase j, f r
            ≤ ∑ _r ∈ (Finset.univ.erase i).erase j, α := Finset.sum_le_sum fun r _ ↦ hf_le r
          _ = (((Finset.univ.erase i).erase j).card : ℝ) * α := by simp [Finset.sum_const, nsmul_eq_mul]
          _ = ((k : ℝ) - 2) * α := by
                have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
                have hc : ((Finset.univ.erase i).erase j).card = k - 2 := by
                  rw [Finset.card_erase_of_mem hj_mem, Finset.card_erase_of_mem (Finset.mem_univ i),
                    Finset.card_univ, Fintype.card_fin]; omega
                rw [hc, Nat.cast_sub hk2]; norm_num
      have hsum_ij : f i + f j + ∑ r ∈ (Finset.univ.erase i).erase j, f r = 1 := by
        have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
        have h1 := Finset.add_sum_erase Finset.univ f (Finset.mem_univ i)
        have h2 := Finset.add_sum_erase (Finset.univ.erase i) f hj_mem
        linarith
      have hnew_pos : 0 < f i + f j - α := by linarith
      have hnew_lt : f i + f j - α < α := by linarith
      let g : Fin k → ℝ := Function.update (Function.update f j α) i (f i + f j - α)
      have hg_i : g i = f i + f j - α := by simp [g]
      have hg_j : g j = α := by simp [g, hij.symm]
      have hg_other : ∀ r : Fin k, r ≠ i → r ≠ j → g r = f r := fun r hri hrj ↦ by
        simp [g, hri, hrj]
      have hg_nn : ∀ r, 0 ≤ g r := by
        intro r
        by_cases hri : r = i
        · rw [hri, hg_i]; exact hnew_pos.le
        · by_cases hrj : r = j
          · rw [hrj, hg_j]; linarith [hf_nn j]
          · rw [hg_other r hri hrj]; exact hf_nn r
      have hg_le : ∀ r, g r ≤ α := by
        intro r
        by_cases hri : r = i
        · rw [hri, hg_i]; exact hnew_lt.le
        · by_cases hrj : r = j
          · rw [hrj, hg_j]
          · rw [hg_other r hri hrj]; exact hf_le r
      have hg_sum : ∑ r : Fin k, g r = 1 := by
        have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
        rw [← Finset.add_sum_erase Finset.univ g (Finset.mem_univ i),
          ← Finset.add_sum_erase (Finset.univ.erase i) g hj_mem, hg_i, hg_j]
        have heq : ∑ r ∈ (Finset.univ.erase i).erase j, g r =
            ∑ r ∈ (Finset.univ.erase i).erase j, f r :=
          Finset.sum_congr rfl fun r hr ↦ by
            have hrj := Finset.ne_of_mem_erase hr
            have hri := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hr)
            exact hg_other r hri hrj
        rw [heq]; linarith
      have hg_filt : Finset.univ.filter (fun r : Fin k ↦ g r < α) = S.erase j := by
        ext r
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
        by_cases hrj : r = j
        · rw [hrj]; simp [hg_j]
        · by_cases hri : r = i
          · rw [hri]; simp [hij, hg_i, hfi_lt, hnew_lt]
          · simp [hrj, hg_other r hri hrj]
      have hg_card : (Finset.univ.filter (fun r : Fin k ↦ g r < α)).card = m := by
        rw [hg_filt, Finset.card_erase_of_mem hjS, hm]; omega
      have hih := ih g hg_nn hg_le hg_sum hg_card
      -- Show `∏ r, g r ≤ ∏ r, f r`:
      have hprod_le : ∏ r : Fin k, g r ≤ ∏ r : Fin k, f r := by
        have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
        rw [← Finset.mul_prod_erase Finset.univ g (Finset.mem_univ i),
          ← Finset.mul_prod_erase (Finset.univ.erase i) g hj_mem,
          ← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i),
          ← Finset.mul_prod_erase (Finset.univ.erase i) f hj_mem,
          hg_i, hg_j, ← mul_assoc, ← mul_assoc]
        have heq : ∏ r ∈ (Finset.univ.erase i).erase j, g r =
            ∏ r ∈ (Finset.univ.erase i).erase j, f r :=
          Finset.prod_congr rfl fun r hr ↦ by
            have hrj := Finset.ne_of_mem_erase hr
            have hri := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hr)
            exact hg_other r hri hrj
        rw [heq]
        have hnn_rest : 0 ≤ ∏ r ∈ (Finset.univ.erase i).erase j, f r :=
          Finset.prod_nonneg fun r _ ↦ hf_nn r
        have hpair : (f i + f j - α) * α ≤ f i * f j := by nlinarith
        exact mul_le_mul_of_nonneg_right hpair hnn_rest
      exact hih.trans hprod_le

/-! ### 5. General-Dimension 3-Line Block Covariance Determinant Identity -/

/-- **General-Dimension Exact Block Covariance Determinant Identity**:
If `∑ w j = 1` and `∑ w j * T r j = 0`, then `det(T diag(w) Tᵀ) = (∏ w j) * det([1; T])²`. -/
theorem block_covariance_det_identity_all_d_proof
    (k : ℕ)
    (T : Matrix (Fin k) (Fin (k + 1)) ℝ)
    (w : Fin (k + 1) → ℝ)
    (hw_sum : ∑ j : Fin (k + 1), w j = 1)
    (h_bary : ∀ r : Fin k, ∑ j : Fin (k + 1), w j * T r j = 0) :
    (T * Matrix.diagonal w * T.transpose).det =
      (∏ j : Fin (k + 1), w j) *
        (Matrix.of (fun (i : Fin (k + 1)) (j : Fin (k + 1)) ↦
          Fin.cases (1 : ℝ) (fun r ↦ T r j) i)).det ^ 2 := by
  let A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
    Matrix.of fun i j ↦ Fin.cases (1 : ℝ) (fun r ↦ T r j) i
  let M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := A * Matrix.diagonal w * A.transpose
  have hM_mul : M.det = (∏ j : Fin (k + 1), w j) * A.det ^ 2 := by
    simp only [M, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_transpose]
    ring
  have hM_entry : ∀ i l : Fin (k + 1), M i l = ∑ j : Fin (k + 1), A i j * w j * A l j := by
    intro i l
    simp only [M, Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, mul_ite,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hM00 : M 0 0 = 1 := by
    rw [hM_entry]
    simpa [A] using hw_sum
  have hM0s : ∀ s : Fin k, M 0 s.succ = 0 := by
    intro s
    rw [hM_entry]
    simpa [A, one_mul] using h_bary s
  have hM_sub : M.submatrix Fin.succ Fin.succ = T * Matrix.diagonal w * T.transpose := by
    ext r s
    simp only [Matrix.submatrix_apply, hM_entry, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      A, Matrix.of_apply, Fin.cases_succ]
  have hM_det : M.det = (T * Matrix.diagonal w * T.transpose).det := by
    rw [Matrix.det_succ_row_zero M, Fin.sum_univ_succ]
    have hrest : ∑ s : Fin k, (-1 : ℝ) ^ (s.succ : ℕ) * M 0 s.succ *
        (M.submatrix Fin.succ s.succ.succAbove).det = 0 := by
      refine Finset.sum_eq_zero fun s _ ↦ ?_
      rw [hM0s s, mul_zero, zero_mul]
    rw [hrest, add_zero, Fin.val_zero, pow_zero, one_mul, hM00, one_mul]
    have h0sub : (0 : Fin (k + 1)).succAbove = Fin.succ := by
      ext r; simp [Fin.succAbove]
    rw [h0sub, hM_sub]
  rw [← hM_det, hM_mul]

/-! ### 6. Monotonicity of `2 V_CB^(5)(s)` on `[3/8, 2/5]` -/

/-- **Monotonicity of `2 V_CB^(5)(s)` on `[3/8, 2/5]`**:
Pure polynomial identity in `t = 2/5 - s ≥ 0`:
`(1 - s)(1 - 2s)³(8s - 3) = 3/3125 - (1/125) t - (22/25) t² - 12 t³ - 56 t⁴ - 64 t⁵`. -/
theorem two_V_CB_5_mono_proof
    (s₁ s₂ : ℝ) (_hs₁ : (3 / 8 : ℝ) ≤ s₁) (h12 : s₁ ≤ s₂) (hs₂ : s₂ ≤ 2 / 5) :
    (25 * Real.sqrt 5 / (128 * Real.pi ^ 2)) *
        Real.sqrt ((1 - s₁) * (1 - 2 * s₁) ^ 3 * (8 * s₁ - 3)) ≤
    (25 * Real.sqrt 5 / (128 * Real.pi ^ 2)) *
        Real.sqrt ((1 - s₂) * (1 - 2 * s₂) ^ 3 * (8 * s₂ - 3)) := by
  have hc_nn : 0 ≤ 25 * Real.sqrt 5 / (128 * Real.pi ^ 2) := by positivity
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hc_nn
  set u : ℝ := 2 / 5 - s₁
  set v : ℝ := 2 / 5 - s₂
  have hv0 : 0 ≤ v := by dsimp only [v]; linarith
  have hvu : v ≤ u := by dsimp only [u, v]; linarith
  have hpoly : ∀ s : ℝ, (1 - s) * (1 - 2 * s) ^ 3 * (8 * s - 3) =
      3 / 3125 - (1 / 125) * (2 / 5 - s) - (22 / 25) * (2 / 5 - s) ^ 2
        - 12 * (2 / 5 - s) ^ 3 - 56 * (2 / 5 - s) ^ 4 - 64 * (2 / 5 - s) ^ 5 := fun s ↦ by ring
  rw [hpoly s₁, hpoly s₂]
  have h2 : v ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ hv0 hvu 2
  have h3 : v ^ 3 ≤ u ^ 3 := pow_le_pow_left₀ hv0 hvu 3
  have h4 : v ^ 4 ≤ u ^ 4 := pow_le_pow_left₀ hv0 hvu 4
  have h5 : v ^ 5 ≤ u ^ 5 := pow_le_pow_left₀ hv0 hvu 5
  change 3 / 3125 - (1 / 125) * u - (22 / 25) * u ^ 2 - 12 * u ^ 3 - 56 * u ^ 4 - 64 * u ^ 5 ≤
    3 / 3125 - (1 / 125) * v - (22 / 25) * v ^ 2 - 12 * v ^ 3 - 56 * v ^ 4 - 64 * v ^ 5
  linarith

end

end ConstantWidth5D
