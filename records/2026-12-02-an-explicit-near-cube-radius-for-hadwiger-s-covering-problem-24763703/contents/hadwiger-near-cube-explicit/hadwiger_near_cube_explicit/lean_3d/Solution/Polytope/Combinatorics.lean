import Solution.Polytope.Approx

open Set Metric
open scoped Topology

namespace Hadwiger3D

noncomputable section

/-- Set of active facet indices at `x ∈ ℝ³`. -/
def IrredundantPolytope.activeSet (P : IrredundantPolytope) (x : R3) : Finset (Fin P.M) :=
  Finset.univ.filter (fun i => inner ℝ (P.n i) x = P.b i)

lemma IrredundantPolytope.mem_activeSet (P : IrredundantPolytope) (x : R3) (i : Fin P.M) :
    i ∈ P.activeSet x ↔ inner ℝ (P.n i) x = P.b i := by
  simp [IrredundantPolytope.activeSet]

/-- Vertices `V(P) = {x ∈ P | |I(x)| ≥ 3}` of an irredundant polytope. -/
def IrredundantPolytope.vertices (P : IrredundantPolytope) : Set R3 :=
  {x ∈ P.carrier | 3 ≤ (P.activeSet x).card}

/-- By irredundancy, the facet unit normals `P.n i` are pairwise distinct. -/
lemma IrredundantPolytope.n_injective (P : IrredundantPolytope) : Function.Injective P.n := by
  intro i j hij
  by_contra hne
  rcases le_total (P.b i) (P.b j) with hle | hle
  · obtain ⟨x, hx, hgt⟩ := P.irredundant j
    have hxi := hx i hne
    rw [hij] at hxi
    linarith
  · obtain ⟨x, hx, hgt⟩ := P.irredundant i
    have hxj := hx j (Ne.symm hne)
    rw [← hij] at hxj
    linarith

/-- Antipodal facet hyperplanes have empty intersection since `b_i + b_j > 0`. -/
lemma IrredundantPolytope.n_ne_neg_of_nonempty_edgeSegment (P : IrredundantPolytope)
    {i j : Fin P.M} (hne : (P.edgeSegment i j).Nonempty) :
    P.n i ≠ -P.n j := by
  intro hneg
  rcases hne with ⟨x, _, hxi, hxj⟩
  have h0 : inner ℝ (P.n i) x + inner ℝ (P.n j) x = 0 := by
    rw [hneg, inner_neg_left]; ring
  linarith [P.hb i, P.hb j]

/-- For distinct facets meeting in `P`, `|⟨n_i, n_j⟩| < 1`. -/
lemma IrredundantPolytope.abs_inner_lt_one_of_nonempty_edgeSegment (P : IrredundantPolytope)
    {i j : Fin P.M} (hij : i ≠ j) (hne : (P.edgeSegment i j).Nonempty) :
    |inner ℝ (P.n i) (P.n j)| < 1 := by
  have h1 : P.n i ≠ P.n j := fun h => hij (P.n_injective h)
  have h2 : P.n i ≠ -P.n j := P.n_ne_neg_of_nonempty_edgeSegment hne
  have hsub : 0 < ‖P.n i - P.n j‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.mpr h1)
  have hadd : 0 < ‖P.n i + P.n j‖ ^ 2 := by
    refine sq_pos_of_pos (norm_pos_iff.mpr ?_)
    intro h0; exact h2 (eq_neg_of_add_eq_zero_left h0)
  rw [norm_sub_sq_real, P.hn i, P.hn j] at hsub
  rw [norm_add_sq_real, P.hn i, P.hn j] at hadd
  rw [abs_lt]
  constructor <;> linarith

/-- The dihedral angle `θ(e) = arccos ⟨n_i, n_j⟩` lies in `(0, π)` for any intersecting distinct facets. -/
lemma IrredundantPolytope.dihedralAngle_pos_and_lt_pi (P : IrredundantPolytope)
    {i j : Fin P.M} (hij : i ≠ j) (hne : (P.edgeSegment i j).Nonempty) :
    0 < P.dihedralAngle i j ∧ P.dihedralAngle i j < Real.pi := by
  have habs := P.abs_inner_lt_one_of_nonempty_edgeSegment hij hne
  rw [abs_lt] at habs
  refine ⟨Real.arccos_pos.mpr habs.2, ?_⟩
  refine lt_of_le_of_ne (Real.arccos_le_pi _) fun heq => ?_
  have hcos := congrArg Real.cos heq
  dsimp only [IrredundantPolytope.dihedralAngle] at hcos
  rw [Real.cos_arccos habs.1.le habs.2.le, Real.cos_pi] at hcos
  linarith

/-- Helper: given 3 pairwise distinct real numbers indexed by 3 elements of a finset, we can order
them strictly `t k₁ < t k₃ < t k₂`. -/
private lemma exists_triple_ordered {α : Type*} {s : Finset α} (hs : 3 ≤ s.card)
    {t : α → ℝ} (ht : Set.InjOn t s) :
    ∃ k₁ ∈ s, ∃ k₂ ∈ s, ∃ k₃ ∈ s, k₁ ≠ k₃ ∧ k₂ ≠ k₃ ∧ t k₁ < t k₃ ∧ t k₃ < t k₂ := by
  have hlt : 2 < s.card := by omega
  rw [Finset.two_lt_card] at hlt
  rcases hlt with ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩
  have htab : t a ≠ t b := fun h => hab (ht ha hb h)
  have htac : t a ≠ t c := fun h => hac (ht ha hc h)
  have htbc : t b ≠ t c := fun h => hbc (ht hb hc h)
  rcases lt_or_gt_of_ne htab with h1 | h1
  · rcases lt_or_gt_of_ne htbc with h2 | h2
    · exact ⟨a, ha, c, hc, b, hb, hab, hbc.symm, h1, h2⟩
    · rcases lt_or_gt_of_ne htac with h3 | h3
      · exact ⟨a, ha, b, hb, c, hc, hac, hbc, h3, h2⟩
      · exact ⟨c, hc, b, hb, a, ha, hac.symm, hab.symm, h3, h1⟩
  · rcases lt_or_gt_of_ne htac with h2 | h2
    · exact ⟨b, hb, c, hc, a, ha, hab.symm, hac.symm, h1, h2⟩
    · rcases lt_or_gt_of_ne htbc with h3 | h3
      · exact ⟨b, hb, a, ha, c, hc, hbc, hac, h3, h2⟩
      · exact ⟨c, hc, a, ha, b, hb, hbc.symm, hab, h3, h1⟩

/-- Helper: orthonormal triple in `ℝ³` expands every vector orthogonal to the first basis vector. -/
private lemma expand_of_orthonormal_triple {v₀ u₁ u₂ z : R3}
    (hv₀ : ‖v₀‖ = 1) (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1)
    (h01 : inner ℝ v₀ u₁ = 0) (h02 : inner ℝ v₀ u₂ = 0) (h12 : inner ℝ u₁ u₂ = 0)
    (hz : inner ℝ z v₀ = 0) :
    z = inner ℝ z u₁ • u₁ + inner ℝ z u₂ • u₂ := by
  let f : Fin 3 → R3 := ![v₀, u₁, u₂]
  have horth : Orthonormal ℝ f := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [f, hv₀, hu₁, hu₂, h01, h02, h12, real_inner_comm]
  have hli : LinearIndependent ℝ f := horth.linearIndependent
  have hspan : Submodule.span ℝ (Set.range f) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hli, Fintype.card_fin, finrank_euclideanSpace_fin]
  let r : R3 := z - inner ℝ z u₁ • u₁ - inner ℝ z u₂ • u₂
  have hr_orth : ∀ i : Fin 3, inner ℝ r (f i) = 0 := by
    intro i
    fin_cases i
    · change inner ℝ r v₀ = 0
      simp only [r, inner_sub_left, inner_smul_left, RCLike.conj_to_real, hz]
      rw [real_inner_comm v₀ u₁, h01, real_inner_comm v₀ u₂, h02]; ring
    · change inner ℝ r u₁ = 0
      simp only [r, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
        real_inner_self_eq_norm_sq, hu₁]
      rw [real_inner_comm u₁ u₂, h12]; ring
    · change inner ℝ r u₂ = 0
      simp only [r, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
        real_inner_self_eq_norm_sq, hu₂, h12]
      ring
  have hr_mem : r ∈ (Submodule.span ℝ (Set.range f))ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro w hw
    induction hw using Submodule.span_induction with
    | mem y hy =>
      rcases hy with ⟨i, rfl⟩
      rw [real_inner_comm]
      exact hr_orth i
    | zero => exact inner_zero_left r
    | add a b _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
    | smul c a _ ha => rw [inner_smul_left, ha, mul_zero]
  rw [hspan, Submodule.top_orthogonal_eq_bot, Submodule.mem_bot] at hr_mem
  have : z - (inner ℝ z u₁ • u₁ + inner ℝ z u₂ • u₂) = 0 := by
    rw [sub_add_eq_sub_sub]; exact hr_mem
  exact sub_eq_zero.mp this

/-- If `x ∈ P` has `|I(x)| ≥ 3`, then the active facet normals span `ℝ³`. -/
lemma IrredundantPolytope.span_activeSet_eq_top (P : IrredundantPolytope) {x : R3}
    (_hx : x ∈ P.carrier) (hcard : 3 ≤ (P.activeSet x).card) :
    Submodule.span ℝ (P.n '' (P.activeSet x : Set (Fin P.M))) = ⊤ := by
  by_contra hne
  let S : Submodule ℝ R3 := Submodule.span ℝ (P.n '' (P.activeSet x : Set (Fin P.M)))
  have hSorth : Sᗮ ≠ ⊥ := by
    intro hbot
    apply hne
    have := Submodule.finrank_add_finrank_orthogonal S
    rw [hbot, finrank_bot, add_zero] at this
    exact Submodule.eq_top_of_finrank_eq this
  rw [Submodule.ne_bot_iff] at hSorth
  rcases hSorth with ⟨v, hvS, hv0⟩
  let v₀ : R3 := ‖v‖⁻¹ • v
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  have hv₀_norm : ‖v₀‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvpos.le), inv_mul_cancel₀ hvpos.ne']
  have hv₀_orth : ∀ i ∈ P.activeSet x, inner ℝ (P.n i) v₀ = 0 := by
    intro i hi
    have hmem : P.n i ∈ S := Submodule.subset_span ⟨i, hi, rfl⟩
    have hv_inner : inner ℝ (P.n i) v = 0 := (Submodule.mem_orthogonal S v).mp hvS (P.n i) hmem
    rw [inner_smul_right, hv_inner, mul_zero]
  -- Project `x` orthogonally to `v₀`
  let x' : R3 := x - inner ℝ v₀ x • v₀
  have hx'_orth : inner ℝ x' v₀ = 0 := by
    simp only [x', inner_sub_left, inner_smul_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq, hv₀_norm, one_pow, mul_one, real_inner_comm x v₀, sub_self]
  have hx'_inner : ∀ i ∈ P.activeSet x, inner ℝ (P.n i) x' = P.b i := by
    intro i hi
    simp only [x', inner_sub_right, inner_smul_right, hv₀_orth i hi, mul_zero, sub_zero]
    exact (P.mem_activeSet x i).mp hi
  have hx'_ne : x' ≠ 0 := by
    intro h0
    have hne_s : (P.activeSet x).Nonempty := Finset.card_pos.mp (by omega)
    rcases hne_s with ⟨i₀, hi₀⟩
    have := hx'_inner i₀ hi₀
    rw [h0, inner_zero_right] at this
    linarith [P.hb i₀]
  let u₁ : R3 := ‖x'‖⁻¹ • x'
  have hx'_pos : 0 < ‖x'‖ := norm_pos_iff.mpr hx'_ne
  have hu₁_norm : ‖u₁‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx'_pos.le), inv_mul_cancel₀ hx'_pos.ne']
  have h01 : inner ℝ v₀ u₁ = 0 := by
    rw [real_inner_comm, inner_smul_left, RCLike.conj_to_real, hx'_orth, mul_zero]
  -- Pick unit vector `u₂` orthogonal to `v₀` and `u₁`
  let W : Submodule ℝ R3 := Submodule.span ℝ ({v₀, u₁} : Set R3)
  have hWorth : Wᗮ ≠ ⊥ := by
    intro hbot
    have hsum := Submodule.finrank_add_finrank_orthogonal W
    rw [hbot, finrank_bot, add_zero, finrank_euclideanSpace_fin] at hsum
    have hle : Module.finrank ℝ W ≤ 2 := by
      have hcardW : ({v₀, u₁} : Finset R3).card ≤ 2 := Finset.card_le_two
      have hspan_eq : W = Submodule.span ℝ (({v₀, u₁} : Finset R3) : Set R3) := by
        simp [W]
      rw [hspan_eq]
      exact (finrank_span_le_card _).trans (by simpa using hcardW)
    omega
  rw [Submodule.ne_bot_iff] at hWorth
  rcases hWorth with ⟨w, hwW, hw0⟩
  let u₂ : R3 := ‖w‖⁻¹ • w
  have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  have hu₂_norm : ‖u₂‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hwpos.le), inv_mul_cancel₀ hwpos.ne']
  have h02 : inner ℝ v₀ u₂ = 0 := by
    have : inner ℝ v₀ w = 0 := (Submodule.mem_orthogonal W w).mp hwW v₀ (Submodule.subset_span (by simp))
    rw [inner_smul_right, this, mul_zero]
  have h12 : inner ℝ u₁ u₂ = 0 := by
    have : inner ℝ u₁ w = 0 := (Submodule.mem_orthogonal W w).mp hwW u₁ (Submodule.subset_span (by simp))
    rw [inner_smul_right, this, mul_zero]
  -- Expand every active normal `P.n i = c i • u₁ + s i • u₂` with `c i > 0`
  let c : Fin P.M → ℝ := fun i => inner ℝ (P.n i) u₁
  let s : Fin P.M → ℝ := fun i => inner ℝ (P.n i) u₂
  let t : Fin P.M → ℝ := fun i => s i / c i
  have hc_pos : ∀ i ∈ P.activeSet x, 0 < c i := by
    intro i hi
    simp only [c, u₁, inner_smul_right, hx'_inner i hi]
    exact mul_pos (inv_pos.mpr hx'_pos) (P.hb i)
  have hexpand : ∀ i ∈ P.activeSet x, P.n i = c i • u₁ + s i • u₂ := fun i hi =>
    expand_of_orthonormal_triple hv₀_norm hu₁_norm hu₂_norm h01 h02 h12 (hv₀_orth i hi)
  have ht_inj : Set.InjOn t (P.activeSet x) := by
    intro i hi j hj htij
    have hci : 0 < c i := hc_pos i hi
    have hcj : 0 < c j := hc_pos j hj
    have hsj : s j = (c j / c i) * s i := by
      have : s i / c i = s j / c j := htij
      field_simp [hci.ne', hcj.ne'] at this ⊢
      linarith
    have hnj : P.n j = (c j / c i) • P.n i := by
      rw [hexpand j hj, hexpand i hi]
      have hmul : c j / c i * c i = c j := div_mul_cancel₀ _ hci.ne'
      calc c j • u₁ + s j • u₂
          = (c j / c i * c i) • u₁ + (c j / c i * s i) • u₂ := by rw [hmul, hsj]
        _ = (c j / c i) • (c i • u₁ + s i • u₂) := by module
    have hnorm := congrArg norm hnj
    rw [P.hn j, norm_smul, P.hn i, mul_one,
      Real.norm_of_nonneg (div_nonneg hcj.le hci.le)] at hnorm
    rw [← hnorm, one_smul] at hnj
    exact P.n_injective hnj.symm
  obtain ⟨k₁, hk₁, k₂, hk₂, k₃, hk₃, h13, h23, ht13, ht32⟩ :=
    exists_triple_ordered hcard ht_inj
  have h12t : 0 < t k₂ - t k₁ := by linarith
  have hc1 : 0 < c k₁ := hc_pos k₁ hk₁
  have hc2 : 0 < c k₂ := hc_pos k₂ hk₂
  have hc3 : 0 < c k₃ := hc_pos k₃ hk₃
  let α₁ : ℝ := c k₃ * (t k₂ - t k₃) / (c k₁ * (t k₂ - t k₁))
  let α₂ : ℝ := c k₃ * (t k₃ - t k₁) / (c k₂ * (t k₂ - t k₁))
  have hα₁ : 0 < α₁ := div_pos (mul_pos hc3 (by linarith)) (mul_pos hc1 h12t)
  have hα₂ : 0 < α₂ := div_pos (mul_pos hc3 (by linarith)) (mul_pos hc2 h12t)
  have hn_comb : P.n k₃ = α₁ • P.n k₁ + α₂ • P.n k₂ := by
    have hcoef1 : α₁ * c k₁ + α₂ * c k₂ = c k₃ := by
      simp only [α₁, α₂]; field_simp [hc1.ne', hc2.ne', h12t.ne']; ring
    have hcoef2 : α₁ * s k₁ + α₂ * s k₂ = s k₃ := by
      have hs1 : s k₁ = c k₁ * t k₁ := by simp only [t]; field_simp [hc1.ne']
      have hs2 : s k₂ = c k₂ * t k₂ := by simp only [t]; field_simp [hc2.ne']
      have hs3 : s k₃ = c k₃ * t k₃ := by simp only [t]; field_simp [hc3.ne']
      rw [hs1, hs2, hs3]
      simp only [α₁, α₂]
      field_simp [hc1.ne', hc2.ne', h12t.ne']
      ring
    rw [hexpand k₃ hk₃, hexpand k₁ hk₁, hexpand k₂ hk₂]
    calc c k₃ • u₁ + s k₃ • u₂
        = (α₁ * c k₁ + α₂ * c k₂) • u₁ + (α₁ * s k₁ + α₂ * s k₂) • u₂ := by rw [hcoef1, hcoef2]
      _ = α₁ • (c k₁ • u₁ + s k₁ • u₂) + α₂ • (c k₂ • u₁ + s k₂ • u₂) := by module
  have hb_comb : P.b k₃ = α₁ * P.b k₁ + α₂ * P.b k₂ := by
    have h := congrArg (fun z : R3 => inner ℝ z x) hn_comb
    simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real] at h
    rw [(P.mem_activeSet x k₃).mp hk₃, (P.mem_activeSet x k₁).mp hk₁,
      (P.mem_activeSet x k₂).mp hk₂] at h
    exact h
  obtain ⟨y, hy, hygt⟩ := P.irredundant k₃
  have hy1 := hy k₁ h13
  have hy2 := hy k₂ h23
  have hy3 : inner ℝ (P.n k₃) y = α₁ * inner ℝ (P.n k₁) y + α₂ * inner ℝ (P.n k₂) y := by
    rw [hn_comb, inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
      RCLike.conj_to_real]
  have hle : α₁ * inner ℝ (P.n k₁) y + α₂ * inner ℝ (P.n k₂) y ≤ α₁ * P.b k₁ + α₂ * P.b k₂ :=
    add_le_add (mul_le_mul_of_nonneg_left hy1 hα₁.le) (mul_le_mul_of_nonneg_left hy2 hα₂.le)
  linarith

/-- The set of vertices `V(P) = {x ∈ P | |I(x)| ≥ 3}` is finite. -/
lemma IrredundantPolytope.vertices_finite (P : IrredundantPolytope) : P.vertices.Finite := by
  have hinj : Set.InjOn P.activeSet P.vertices := by
    intro x hx y hy hxy
    have hspan := P.span_activeSet_eq_top hx.1 hx.2
    have horth : x - y ∈ (Submodule.span ℝ (P.n '' (P.activeSet x : Set (Fin P.M))))ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro w hw
      induction hw using Submodule.span_induction with
      | mem z hz =>
        rcases hz with ⟨i, hi, rfl⟩
        have hxi := (P.mem_activeSet x i).mp hi
        have hyi := (P.mem_activeSet y i).mp (hxy ▸ hi)
        rw [inner_sub_right, hxi, hyi, sub_self]
      | zero => exact inner_zero_left _
      | add a b _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
      | smul c a _ ha => rw [inner_smul_left, ha, mul_zero]
    rw [hspan, Submodule.top_orthogonal_eq_bot, Submodule.mem_bot] at horth
    exact sub_eq_zero.mp horth
  exact Set.Finite.of_finite_image (Set.toFinite _) hinj

/-- Finite set of edges `(i, j)` (`i < j`) of an irredundant polytope. -/
noncomputable def IrredundantPolytope.edgeFinset (P : IrredundantPolytope) :
    Finset (Fin P.M × Fin P.M) :=
  letI := Classical.decPred (fun e : Fin P.M × Fin P.M => P.IsEdge e.1 e.2)
  Finset.univ.filter (fun e => P.IsEdge e.1 e.2)

lemma IrredundantPolytope.mem_edgeFinset (P : IrredundantPolytope) (e : Fin P.M × Fin P.M) :
    e ∈ P.edgeFinset ↔ P.IsEdge e.1 e.2 := by
  simp [IrredundantPolytope.edgeFinset]

/-- Chosen first endpoint `p_e` of an edge `e`. -/
noncomputable def IrredundantPolytope.edgeP (P : IrredundantPolytope) (e : Fin P.M × Fin P.M) : R3 :=
  letI := Classical.dec (P.IsEdge e.1 e.2)
  if h : P.IsEdge e.1 e.2 then Classical.choose h.2 else 0

/-- Chosen second endpoint `q_e` of an edge `e`. -/
noncomputable def IrredundantPolytope.edgeQ (P : IrredundantPolytope) (e : Fin P.M × Fin P.M) : R3 :=
  letI := Classical.dec (P.IsEdge e.1 e.2)
  if h : P.IsEdge e.1 e.2 then Classical.choose (Classical.choose_spec h.2) else 0

lemma IrredundantPolytope.edgeP_ne_edgeQ (P : IrredundantPolytope) {e : Fin P.M × Fin P.M}
    (he : e ∈ P.edgeFinset) : P.edgeP e ≠ P.edgeQ e := by
  have h : P.IsEdge e.1 e.2 := (P.mem_edgeFinset e).mp he
  simp only [IrredundantPolytope.edgeP, IrredundantPolytope.edgeQ, dif_pos h]
  exact (Classical.choose_spec (Classical.choose_spec h.2)).1

lemma IrredundantPolytope.edgeSegment_eq_segment (P : IrredundantPolytope) {e : Fin P.M × Fin P.M}
    (he : e ∈ P.edgeFinset) :
    P.edgeSegment e.1 e.2 = segment ℝ (P.edgeP e) (P.edgeQ e) := by
  have h : P.IsEdge e.1 e.2 := (P.mem_edgeFinset e).mp he
  simp only [IrredundantPolytope.edgeP, IrredundantPolytope.edgeQ, dif_pos h]
  exact (Classical.choose_spec (Classical.choose_spec h.2)).2

lemma IrredundantPolytope.edgeP_mem_edgeSegment (P : IrredundantPolytope) {e : Fin P.M × Fin P.M}
    (he : e ∈ P.edgeFinset) : P.edgeP e ∈ P.edgeSegment e.1 e.2 := by
  rw [P.edgeSegment_eq_segment he]; exact left_mem_segment ℝ _ _

lemma IrredundantPolytope.edgeQ_mem_edgeSegment (P : IrredundantPolytope) {e : Fin P.M × Fin P.M}
    (he : e ∈ P.edgeFinset) : P.edgeQ e ∈ P.edgeSegment e.1 e.2 := by
  rw [P.edgeSegment_eq_segment he]; exact right_mem_segment ℝ _ _

lemma IrredundantPolytope.inner_n_edgeQ_sub_edgeP (P : IrredundantPolytope) {e : Fin P.M × Fin P.M}
    (he : e ∈ P.edgeFinset) :
    inner ℝ (P.n e.1) (P.edgeQ e - P.edgeP e) = 0 ∧
      inner ℝ (P.n e.2) (P.edgeQ e - P.edgeP e) = 0 := by
  have hp := (P.edgeP_mem_edgeSegment he).2
  have hq := (P.edgeQ_mem_edgeSegment he).2
  constructor <;> rw [inner_sub_right] <;> linarith [hp.1, hp.2, hq.1, hq.2]

/-- Every point in the open segment of an edge `e = (i, j)` has exact active set `{i, j}`. -/
lemma IrredundantPolytope.activeSet_eq_pair_of_mem_openSegment (P : IrredundantPolytope)
    {e : Fin P.M × Fin P.M} (he : e ∈ P.edgeFinset)
    {z : R3} (hz : z ∈ openSegment ℝ (P.edgeP e) (P.edgeQ e)) :
    P.activeSet z = {e.1, e.2} := by
  have hz_seg : z ∈ P.edgeSegment e.1 e.2 := by
    rw [P.edgeSegment_eq_segment he]; exact openSegment_subset_segment ℝ _ _ hz
  ext k
  rw [P.mem_activeSet, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hk
    by_contra hnot
    push Not at hnot
    -- If `⟨n_k, z⟩ = b_k` at an interior point `z`, then `⟨n_k, ·⟩ = b_k` on the entire segment!
    rcases hz with ⟨a, b, ha, hb, hab, rfl⟩
    have hp_le := (P.edgeP_mem_edgeSegment he).1 k
    have hq_le := (P.edgeQ_mem_edgeSegment he).1 k
    rw [inner_add_right, inner_smul_right, inner_smul_right] at hk
    have hpk : inner ℝ (P.n k) (P.edgeP e) = P.b k := by
      refine le_antisymm hp_le ?_
      by_contra hlt
      push Not at hlt
      have h1 : a * inner ℝ (P.n k) (P.edgeP e) < a * P.b k := mul_lt_mul_of_pos_left hlt ha
      have h2 : b * inner ℝ (P.n k) (P.edgeQ e) ≤ b * P.b k := mul_le_mul_of_nonneg_left hq_le hb.le
      linarith [show (a + b) * P.b k = P.b k by rw [hab, one_mul]]
    have hqk : inner ℝ (P.n k) (P.edgeQ e) = P.b k := by
      refine le_antisymm hq_le ?_
      by_contra hlt
      push Not at hlt
      have h1 : a * inner ℝ (P.n k) (P.edgeP e) ≤ a * P.b k := mul_le_mul_of_nonneg_left hp_le ha.le
      have h2 : b * inner ℝ (P.n k) (P.edgeQ e) < b * P.b k := mul_lt_mul_of_pos_left hlt hb
      linarith [show (a + b) * P.b k = P.b k by rw [hab, one_mul]]
    -- Therefore EVERY point of `openSegment ℝ (P.edgeP e) (P.edgeQ e)` lies in `P.vertices`!
    have hsub : openSegment ℝ (P.edgeP e) (P.edgeQ e) ⊆ P.vertices := by
      intro w hw
      have hw_seg : w ∈ P.edgeSegment e.1 e.2 := by
        rw [P.edgeSegment_eq_segment he]; exact openSegment_subset_segment ℝ _ _ hw
      refine ⟨hw_seg.1, ?_⟩
      have hsub3 : ({e.1, e.2, k} : Finset (Fin P.M)) ⊆ P.activeSet w := by
        intro m hm
        rw [P.mem_activeSet]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl | rfl
        · exact hw_seg.2.1
        · exact hw_seg.2.2
        · rcases hw with ⟨a', b', _, _, hab', rfl⟩
          rw [inner_add_right, inner_smul_right, inner_smul_right, hpk, hqk]
          calc a' * P.b m + b' * P.b m = (a' + b') * P.b m := by ring
            _ = P.b m := by rw [hab', one_mul]
      have hlt : e.1 < e.2 := ((P.mem_edgeFinset e).mp he).1
      have hcard3 : ({e.1, e.2, k} : Finset (Fin P.M)).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [Ne.symm hnot.2]
        · simp [ne_of_lt hlt, Ne.symm hnot.1]
      exact hcard3 ▸ Finset.card_le_card hsub3
    have hfin : (openSegment ℝ (P.edgeP e) (P.edgeQ e)).Finite :=
      P.vertices_finite.subset hsub
    -- Contradiction: `openSegment ℝ p q` is infinite when `p ≠ q`!
    have hne := P.edgeP_ne_edgeQ he
    have hinj : Function.Injective (fun t : ℝ => (1 - t) • P.edgeP e + t • P.edgeQ e) := by
      intro t₁ t₂ ht
      have hsub0 : (t₁ - t₂) • (P.edgeQ e - P.edgeP e) = 0 := by
        have := sub_eq_zero.mpr ht
        calc (t₁ - t₂) • (P.edgeQ e - P.edgeP e)
            = ((1 - t₁) • P.edgeP e + t₁ • P.edgeQ e) -
                ((1 - t₂) • P.edgeP e + t₂ • P.edgeQ e) := by module
          _ = 0 := this
      rcases smul_eq_zero.mp hsub0 with h0 | h0
      · linarith
      · exact absurd (sub_eq_zero.mp h0).symm hne
    have himg : (fun t : ℝ => (1 - t) • P.edgeP e + t • P.edgeQ e) '' Set.Ioo 0 1 ⊆
        openSegment ℝ (P.edgeP e) (P.edgeQ e) := by
      rintro _ ⟨t, ht, rfl⟩
      exact ⟨1 - t, t, by linarith [ht.2], ht.1, by ring, rfl⟩
    have hinf : ((fun t : ℝ => (1 - t) • P.edgeP e + t • P.edgeQ e) '' Set.Ioo 0 1).Infinite :=
      (Set.Ioo_infinite zero_lt_one).image hinj.injOn
    exact hinf (hfin.subset himg)
  · rintro (rfl | rfl)
    · exact hz_seg.2.1
    · exact hz_seg.2.2

/-- Distinct edges of `P` have pairwise disjoint open segments. -/
lemma IrredundantPolytope.openSegment_disjoint (P : IrredundantPolytope)
    {e₁ e₂ : Fin P.M × Fin P.M} (he₁ : e₁ ∈ P.edgeFinset) (he₂ : e₂ ∈ P.edgeFinset)
    (hne : e₁ ≠ e₂) :
    Disjoint (openSegment ℝ (P.edgeP e₁) (P.edgeQ e₁))
      (openSegment ℝ (P.edgeP e₂) (P.edgeQ e₂)) := by
  rw [Set.disjoint_left]
  intro z hz₁ hz₂
  have h1 := P.activeSet_eq_pair_of_mem_openSegment he₁ hz₁
  have h2 := P.activeSet_eq_pair_of_mem_openSegment he₂ hz₂
  have heq : ({e₁.1, e₁.2} : Finset (Fin P.M)) = {e₂.1, e₂.2} := h1.symm.trans h2
  have hlt₁ : e₁.1 < e₁.2 := ((P.mem_edgeFinset e₁).mp he₁).1
  have hlt₂ : e₂.1 < e₂.2 := ((P.mem_edgeFinset e₂).mp he₂).1
  have hmem₁ : e₁.1 ∈ ({e₂.1, e₂.2} : Finset (Fin P.M)) := heq ▸ by simp
  have hmem₂ : e₁.2 ∈ ({e₂.1, e₂.2} : Finset (Fin P.M)) := heq ▸ by simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem₁ hmem₂
  have hpair : e₁ = e₂ := by
    apply Prod.ext
    · rcases hmem₁ with h | h
      · exact h
      · rcases hmem₂ with h' | h'
        · omega
        · omega
    · rcases hmem₂ with h | h
      · rcases hmem₁ with h' | h' <;> omega
      · exact h
  exact hne hpair

/-- If two closed segments in `ℝ³` coincide and the first is nondegenerate, their open segments coincide. -/
private lemma openSegment_eq_of_segment_eq {p q p' q' : R3} (hpq : p ≠ q)
    (hseg : segment ℝ p q = segment ℝ p' q') :
    openSegment ℝ p q = openSegment ℝ p' q' := by
  have hp_in : p' ∈ segment ℝ p q := hseg ▸ left_mem_segment ℝ _ _
  have hq_in : q' ∈ segment ℝ p q := hseg ▸ right_mem_segment ℝ _ _
  have hp'_in : p ∈ segment ℝ p' q' := hseg.symm ▸ left_mem_segment ℝ _ _
  have hq'_in : q ∈ segment ℝ p' q' := hseg.symm ▸ right_mem_segment ℝ _ _
  rcases hp_in with ⟨a₁, b₁, ha₁, hb₁, hab₁, hP_eq⟩
  rcases hq_in with ⟨a₂, b₂, ha₂, hb₂, hab₂, hQ_eq⟩
  rcases hp'_in with ⟨c₁, d₁, hc₁, hd₁, hcd₁, hp_eq⟩
  rcases hq'_in with ⟨c₂, d₂, hc₂, hd₂, hcd₂, hq_eq⟩
  have hsub_ne : q - p ≠ 0 := sub_ne_zero.mpr hpq.symm
  have hcomb_p : (c₁ * b₁ + d₁ * b₂) • (q - p) = 0 := by
    have h0 : c₁ • (a₁ • p + b₁ • q) + d₁ • (a₂ • p + b₂ • q) = p := by
      rw [hP_eq, hQ_eq]; exact hp_eq
    have hcoeff : c₁ * a₁ + d₁ * a₂ - 1 = -(c₁ * b₁ + d₁ * b₂) := by
      linear_combination c₁ * hab₁ + d₁ * hab₂ + hcd₁
    calc (c₁ * b₁ + d₁ * b₂) • (q - p)
        = (-(c₁ * b₁ + d₁ * b₂)) • p + (c₁ * b₁ + d₁ * b₂) • q := by module
      _ = (c₁ * a₁ + d₁ * a₂ - 1) • p + (c₁ * b₁ + d₁ * b₂) • q := by rw [hcoeff]
      _ = (c₁ • (a₁ • p + b₁ • q) + d₁ • (a₂ • p + b₂ • q)) - p := by module
      _ = 0 := sub_eq_zero.mpr h0
  have hcomb_q : (c₂ * a₁ + d₂ * a₂) • (p - q) = 0 := by
    have h0 : c₂ • (a₁ • p + b₁ • q) + d₂ • (a₂ • p + b₂ • q) = q := by
      rw [hP_eq, hQ_eq]; exact hq_eq
    have hcoeff : c₂ * b₁ + d₂ * b₂ - 1 = -(c₂ * a₁ + d₂ * a₂) := by
      linear_combination c₂ * hab₁ + d₂ * hab₂ + hcd₂
    calc (c₂ * a₁ + d₂ * a₂) • (p - q)
        = (c₂ * a₁ + d₂ * a₂) • p + (-(c₂ * a₁ + d₂ * a₂)) • q := by module
      _ = (c₂ * a₁ + d₂ * a₂) • p + (c₂ * b₁ + d₂ * b₂ - 1) • q := by rw [hcoeff]
      _ = (c₂ • (a₁ • p + b₁ • q) + d₂ • (a₂ • p + b₂ • q)) - q := by module
      _ = 0 := sub_eq_zero.mpr h0
  have hzero1 : c₁ * b₁ + d₁ * b₂ = 0 := (smul_eq_zero.mp hcomb_p).resolve_right hsub_ne
  have hzero2 : c₂ * a₁ + d₂ * a₂ = 0 :=
    (smul_eq_zero.mp hcomb_q).resolve_right (sub_ne_zero.mpr hpq)
  have hcb1 : c₁ * b₁ = 0 := by linarith [mul_nonneg hc₁ hb₁, mul_nonneg hd₁ hb₂]
  have hdb2 : d₁ * b₂ = 0 := by linarith [mul_nonneg hc₁ hb₁, mul_nonneg hd₁ hb₂]
  have hca1 : c₂ * a₁ = 0 := by linarith [mul_nonneg hc₂ ha₁, mul_nonneg hd₂ ha₂]
  have hda2 : d₂ * a₂ = 0 := by linarith [mul_nonneg hc₂ ha₁, mul_nonneg hd₂ ha₂]
  have hb_or : b₁ = 0 ∨ b₂ = 0 := by
    rcases mul_eq_zero.mp hcb1 with hc | hb
    · right; exact (mul_eq_zero.mp hdb2).resolve_left (by linarith)
    · left; exact hb
  have ha_or : a₁ = 0 ∨ a₂ = 0 := by
    rcases mul_eq_zero.mp hca1 with hc | ha
    · right; exact (mul_eq_zero.mp hda2).resolve_left (by linarith)
    · left; exact ha
  rcases hb_or with hb1 | hb2 <;> rcases ha_or with ha1 | ha2
  · linarith
  · have ha1' : a₁ = 1 := by linarith
    have hb2' : b₂ = 1 := by linarith
    rw [ha1', hb1, one_smul, zero_smul, add_zero] at hP_eq
    rw [ha2, hb2', zero_smul, one_smul, zero_add] at hQ_eq
    rw [hP_eq, hQ_eq]
  · have hb1' : b₁ = 1 := by linarith
    have ha2' : a₂ = 1 := by linarith
    rw [ha1, hb1', zero_smul, one_smul, zero_add] at hP_eq
    rw [ha2', hb2, one_smul, zero_smul, add_zero] at hQ_eq
    rw [← hP_eq, ← hQ_eq, openSegment_symm]
  · linarith

/-- Helper: for `x ∈ P.edgeSegment i j` (`i < j`), there is a nonzero direction `d` orthogonal to
`P.n i` and `P.n j` such that `P.edgeSegment i j` lies in the line `x + ℝ • d`. -/
private lemma IrredundantPolytope.exists_edge_line_dir (P : IrredundantPolytope)
    {x : R3} {i j : Fin P.M} (hij : i < j) (hx_edge : x ∈ P.edgeSegment i j) :
    ∃ d : R3, d ≠ 0 ∧ inner ℝ (P.n i) d = 0 ∧ inner ℝ (P.n j) d = 0 ∧
      ∀ y ∈ P.edgeSegment i j, ∃ t : ℝ, y = x + t • d := by
  have hxi : inner ℝ (P.n i) x = P.b i := hx_edge.2.1
  have hxj : inner ℝ (P.n j) x = P.b j := hx_edge.2.2
  let W : Submodule ℝ R3 := Submodule.span ℝ ({P.n i, P.n j} : Set R3)
  have hWorth : Wᗮ ≠ ⊥ := by
    intro hbot
    have hsum := Submodule.finrank_add_finrank_orthogonal W
    rw [hbot, finrank_bot, add_zero, finrank_euclideanSpace_fin] at hsum
    have hle : Module.finrank ℝ W ≤ 2 := by
      have hspan_eq : W = Submodule.span ℝ (({P.n i, P.n j} : Finset R3) : Set R3) := by
        simp [W]
      rw [hspan_eq]
      exact (finrank_span_le_card _).trans (by simpa using Finset.card_le_two)
    omega
  rw [Submodule.ne_bot_iff] at hWorth
  rcases hWorth with ⟨d, hdW, hd0⟩
  have hdi : inner ℝ (P.n i) d = 0 :=
    (Submodule.mem_orthogonal W d).mp hdW (P.n i) (Submodule.subset_span (by simp))
  have hdj : inner ℝ (P.n j) d = 0 :=
    (Submodule.mem_orthogonal W d).mp hdW (P.n j) (Submodule.subset_span (by simp))
  have hli : LinearIndependent ℝ ![P.n i, P.n j] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have habs := P.abs_inner_lt_one_of_nonempty_edgeSegment (ne_of_lt hij) ⟨x, hx_edge⟩
    have hsum : g 0 • P.n i + g 1 • P.n j = 0 := by simpa [Fin.sum_univ_two] using hg
    have h0 := congrArg (fun v => inner ℝ (P.n i) v) hsum
    have h1 := congrArg (fun v => inner ℝ (P.n j) v) hsum
    simp only [inner_add_right, inner_smul_right, inner_zero_right,
      real_inner_self_eq_norm_sq, P.hn i, P.hn j, one_pow, mul_one] at h0 h1
    rw [real_inner_comm (P.n i) (P.n j)] at h1
    have hsq : inner ℝ (P.n i) (P.n j) ^ 2 < 1 := by nlinarith [abs_lt.mp habs]
    have hprod : g 0 * (1 - inner ℝ (P.n i) (P.n j) ^ 2) = 0 := by
      linear_combination h0 - inner ℝ (P.n i) (P.n j) * h1
    have hg0 : g 0 = 0 := (mul_eq_zero.mp hprod).resolve_right (by linarith)
    have hg1 : g 1 = 0 := by rw [hg0, zero_mul, zero_add] at h1; exact h1
    intro k; fin_cases k <;> assumption
  have hWorth_dim : Module.finrank ℝ Wᗮ = 1 := by
    have hsum := Submodule.finrank_add_finrank_orthogonal W
    have hWdim : Module.finrank ℝ W = 2 := by
      have hrange : Set.range (![P.n i, P.n j] : Fin 2 → R3) = {P.n i, P.n j} := by
        ext z
        simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          mem_insert_iff, mem_singleton_iff]
        tauto
      change Module.finrank ℝ (Submodule.span ℝ ({P.n i, P.n j} : Set R3)) = 2
      rw [← hrange, finrank_span_eq_card hli, Fintype.card_fin]
    rw [hWdim, finrank_euclideanSpace_fin] at hsum
    omega
  have hWorth_eq_span : Wᗮ = Submodule.span ℝ ({d} : Set R3) := by
    symm
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [Submodule.span_singleton_le_iff_mem]; exact hdW
    · rw [finrank_span_singleton hd0, hWorth_dim]
  refine ⟨d, hd0, hdi, hdj, fun y hy => ?_⟩
  have hyx : y - x ∈ Wᗮ := by
    rw [Submodule.mem_orthogonal]
    intro w hw
    induction hw using Submodule.span_induction with
    | mem z hz =>
      simp only [mem_insert_iff, mem_singleton_iff] at hz
      rcases hz with rfl | rfl
      · rw [inner_sub_right, hy.2.1, hxi, sub_self]
      · rw [inner_sub_right, hy.2.2, hxj, sub_self]
    | zero => exact inner_zero_left _
    | add a b _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
    | smul c a _ ha => rw [inner_smul_left, ha, mul_zero]
  rw [hWorth_eq_span, Submodule.mem_span_singleton] at hyx
  rcases hyx with ⟨t, ht⟩
  exact ⟨t, eq_add_of_sub_eq' ht.symm⟩

/-- Any point `x ∈ P` with exact active set `{i, j}` (`i < j`) lies in the open segment of the edge
`(i, j) ∈ P.edgeFinset`. -/
lemma IrredundantPolytope.isEdge_of_activeSet_eq_pair (P : IrredundantPolytope)
    {x : R3} (hx : x ∈ P.carrier) {i j : Fin P.M} (hij : i < j)
    (hact : P.activeSet x = {i, j}) :
    (i, j) ∈ P.edgeFinset ∧ x ∈ openSegment ℝ (P.edgeP (i, j)) (P.edgeQ (i, j)) := by
  have hxi : inner ℝ (P.n i) x = P.b i := (P.mem_activeSet x i).mp (hact ▸ by simp)
  have hxj : inner ℝ (P.n j) x = P.b j := (P.mem_activeSet x j).mp (hact ▸ by simp)
  obtain ⟨d, hd0, hdi, hdj, hline⟩ := P.exists_edge_line_dir hij ⟨hx, hxi, hxj⟩
  -- Define the 1D parameter set `T = {t : ℝ | x + t • d ∈ P.carrier}`
  let T : Set ℝ := {t : ℝ | x + t • d ∈ P.carrier}
  have hT_iff : ∀ t : ℝ, t ∈ T ↔ x + t • d ∈ P.edgeSegment i j := by
    intro t
    refine ⟨fun ht => ⟨ht, ?_, ?_⟩, fun ht => ht.1⟩
    · rw [inner_add_right, inner_smul_right, hxi, hdi, mul_zero, add_zero]
    · rw [inner_add_right, inner_smul_right, hxj, hdj, mul_zero, add_zero]
  have hT_closed : IsClosed T :=
    P.compact.isClosed.preimage (continuous_const.add (continuous_id.smul continuous_const))
  have hT_bdd : Bornology.IsBounded T := by
    obtain ⟨R, hR⟩ := P.compact.isBounded.subset_closedBall x
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨R / ‖d‖, fun t ht => ?_⟩
    have hnorm : ‖t • d‖ ≤ R := by
      have := hR ht
      rwa [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left] at this
    rw [norm_smul, Real.norm_eq_abs] at hnorm
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
    exact (le_div_iff₀ (norm_pos_iff.mpr hd0)).mpr hnorm
  have hT_comp : IsCompact T := Metric.isCompact_of_isClosed_isBounded hT_closed hT_bdd
  have hT_conv : Convex ℝ T := by
    intro t₁ ht₁ t₂ ht₂ a b ha hb hab
    have hcomb : x + (a * t₁ + b * t₂) • d = a • (x + t₁ • d) + b • (x + t₂ • d) := by
      rw [smul_add, smul_add, smul_smul, smul_smul, add_add_add_comm, ← add_smul, hab, one_smul,
        add_smul]
    change x + (a * t₁ + b * t₂) • d ∈ P.carrier
    rw [hcomb]
    exact P.carrier_isConvexBody.2.1 ht₁ ht₂ ha hb hab
  have h0T : (0 : ℝ) ∈ T := by simpa [T] using hx
  -- For small `δ > 0`, `[-δ, δ] ⊆ T` since all `k ∉ {i, j}` have strict inequality at `x`
  have h0_int : ∃ δ > 0, ∀ t : ℝ, |t| ≤ δ → t ∈ T := by
    have hstrict : ∀ k : Fin P.M, k ≠ i → k ≠ j → inner ℝ (P.n k) x < P.b k := by
      intro k hki hkj
      refine lt_of_le_of_ne (hx k) ?_
      intro heq
      have hmem : k ∈ P.activeSet x := (P.mem_activeSet x k).mpr heq
      rw [hact] at hmem
      simp [hki, hkj] at hmem
    have hopen : ∀ k : Fin P.M, ∃ δ > 0, ∀ t : ℝ, |t| ≤ δ →
        inner ℝ (P.n k) (x + t • d) ≤ P.b k := by
      intro k
      by_cases hki : k = i
      · subst hki; refine ⟨1, one_pos, fun t _ => ?_⟩
        rw [inner_add_right, inner_smul_right, hxi, hdi, mul_zero, add_zero]
      · by_cases hkj : k = j
        · subst hkj; refine ⟨1, one_pos, fun t _ => ?_⟩
          rw [inner_add_right, inner_smul_right, hxj, hdj, mul_zero, add_zero]
        · have hlt := hstrict k hki hkj
          have hpos : 0 < P.b k - inner ℝ (P.n k) x := by linarith
          refine ⟨(P.b k - inner ℝ (P.n k) x) / (‖d‖ + 1), div_pos hpos (by positivity), fun t ht => ?_⟩
          rw [inner_add_right, inner_smul_right]
          have hcs : |inner ℝ (P.n k) d| ≤ ‖d‖ := by
            simpa [P.hn k] using abs_real_inner_le_norm (P.n k) d
          have h1 : t * inner ℝ (P.n k) d ≤ |t| * ‖d‖ :=
            (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hcs (abs_nonneg t))
          have h2 : |t| * ‖d‖ ≤ (P.b k - inner ℝ (P.n k) x) / (‖d‖ + 1) * (‖d‖ + 1) :=
            mul_le_mul ht (by linarith) (norm_nonneg d) (div_nonneg hpos.le (by positivity))
          rw [div_mul_cancel₀ _ (by positivity)] at h2
          linarith
    choose δf hδf_pos hδf using hopen
    have hne_fin : (Finset.univ : Finset (Fin P.M)).Nonempty := ⟨i, Finset.mem_univ i⟩
    let δ := Finset.univ.inf' hne_fin δf
    have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hne_fin).mpr fun k _ => hδf_pos k
    exact ⟨δ, hδ_pos, fun t ht k => hδf k t (ht.trans (Finset.inf'_le δf (Finset.mem_univ k)))⟩
  rcases h0_int with ⟨δ, hδ_pos, hδT⟩
  -- `T = Icc tMin tMax` with `tMin < 0 < tMax`
  let tMin : ℝ := sInf T
  let tMax : ℝ := sSup T
  have htMin_mem : tMin ∈ T := hT_comp.isClosed.csInf_mem ⟨0, h0T⟩ hT_comp.bddBelow
  have htMax_mem : tMax ∈ T := hT_comp.isClosed.csSup_mem ⟨0, h0T⟩ hT_comp.bddAbove
  have htMin_neg : tMin < 0 := by
    have hle : tMin ≤ -δ := csInf_le hT_comp.bddBelow (hδT (-δ) (by rw [abs_neg, abs_of_pos hδ_pos]))
    linarith
  have htMax_pos : 0 < tMax := by
    have hle : δ ≤ tMax := le_csSup hT_comp.bddAbove (hδT δ (by rw [abs_of_pos hδ_pos]))
    linarith
  have hT_eq : T = Set.Icc tMin tMax := by
    ext t
    constructor
    · intro ht
      exact ⟨csInf_le hT_comp.bddBelow ht, le_csSup hT_comp.bddAbove ht⟩
    · intro ht
      exact hT_conv.ordConnected.out htMin_mem htMax_mem ht
  let p := x + tMin • d
  let q := x + tMax • d
  have hpq : p ≠ q := by
    intro h
    have h0 : (tMax - tMin) • d = 0 := by
      have := sub_eq_zero.mpr h.symm
      calc (tMax - tMin) • d = (x + tMax • d) - (x + tMin • d) := by module
        _ = 0 := this
    rcases smul_eq_zero.mp h0 with h1 | h1
    · linarith
    · exact hd0 h1
  have hedge_eq : P.edgeSegment i j = segment ℝ p q := by
    ext y
    constructor
    · intro hy
      obtain ⟨t, rfl⟩ := hline y hy
      have ht : t ∈ Set.Icc tMin tMax := hT_eq ▸ (hT_iff t).mpr hy
      have hlen : 0 < tMax - tMin := by linarith
      refine ⟨(tMax - t) / (tMax - tMin), (t - tMin) / (tMax - tMin),
        div_nonneg (by linarith [ht.2]) hlen.le, div_nonneg (by linarith [ht.1]) hlen.le,
        by field_simp; ring, ?_⟩
      simp only [p, q]
      have h1 : (tMax - t) / (tMax - tMin) + (t - tMin) / (tMax - tMin) = 1 := by
        field_simp; ring
      have h2 : (tMax - t) / (tMax - tMin) * tMin + (t - tMin) / (tMax - tMin) * tMax = t := by
        field_simp; ring
      calc ((tMax - t) / (tMax - tMin)) • (x + tMin • d) +
            ((t - tMin) / (tMax - tMin)) • (x + tMax • d)
          = ((tMax - t) / (tMax - tMin) + (t - tMin) / (tMax - tMin)) • x +
            ((tMax - t) / (tMax - tMin) * tMin + (t - tMin) / (tMax - tMin) * tMax) • d := by
            module
        _ = x + t • d := by rw [h1, h2, one_smul]
    · rintro ⟨a, b, ha, hb, hab, rfl⟩
      have hcomb : a • p + b • q = x + (a * tMin + b * tMax) • d := by
        simp only [p, q]
        calc a • (x + tMin • d) + b • (x + tMax • d)
            = (a + b) • x + (a * tMin + b * tMax) • d := by module
          _ = x + (a * tMin + b * tMax) • d := by rw [hab, one_smul]
      rw [hcomb, ← hT_iff, hT_eq]
      have h1 : tMin ≤ a * tMin + b * tMax := by
        have hlt : tMin ≤ tMax := by linarith
        have hbm : b * tMin ≤ b * tMax := mul_le_mul_of_nonneg_left hlt hb
        calc tMin = (a + b) * tMin := by rw [hab, one_mul]
          _ = a * tMin + b * tMin := by ring
          _ ≤ a * tMin + b * tMax := by linarith
      have h2 : a * tMin + b * tMax ≤ tMax := by
        have hlt : tMin ≤ tMax := by linarith
        have ham : a * tMin ≤ a * tMax := mul_le_mul_of_nonneg_left hlt ha
        calc a * tMin + b * tMax ≤ a * tMax + b * tMax := by linarith
          _ = (a + b) * tMax := by ring
          _ = tMax := by rw [hab, one_mul]
      exact ⟨h1, h2⟩
  have hisEdge : (i, j) ∈ P.edgeFinset := (P.mem_edgeFinset (i, j)).mpr ⟨hij, p, q, hpq, hedge_eq⟩
  refine ⟨hisEdge, ?_⟩
  -- Since `segment ℝ p q = segment ℝ (P.edgeP (i, j)) (P.edgeQ (i, j))`, their endpoints match up to swap!
  have hseg_eq : segment ℝ p q = segment ℝ (P.edgeP (i, j)) (P.edgeQ (i, j)) :=
    hedge_eq.symm.trans (P.edgeSegment_eq_segment hisEdge)
  have hx_open_pq : x ∈ openSegment ℝ p q := by
    have hlen : 0 < tMax - tMin := by linarith
    refine ⟨tMax / (tMax - tMin), (-tMin) / (tMax - tMin),
      div_pos htMax_pos hlen, div_pos (by linarith) hlen, by field_simp; ring, ?_⟩
    simp only [p, q]
    have h1 : tMax / (tMax - tMin) + (-tMin) / (tMax - tMin) = 1 := by field_simp; ring
    have h2 : tMax / (tMax - tMin) * tMin + (-tMin) / (tMax - tMin) * tMax = 0 := by
      field_simp; ring
    calc (tMax / (tMax - tMin)) • (x + tMin • d) + ((-tMin) / (tMax - tMin)) • (x + tMax • d)
        = (tMax / (tMax - tMin) + (-tMin) / (tMax - tMin)) • x +
          (tMax / (tMax - tMin) * tMin + (-tMin) / (tMax - tMin) * tMax) • d := by module
      _ = x := by rw [h1, h2, one_smul, zero_smul, add_zero]
  have hopen_eq : openSegment ℝ p q = openSegment ℝ (P.edgeP (i, j)) (P.edgeQ (i, j)) :=
    openSegment_eq_of_segment_eq hpq hseg_eq
  rwa [← hopen_eq]

end

end Hadwiger3D
