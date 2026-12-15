import Solution.Polytope.Planar2D

open Set Metric
open scoped ENNReal Topology

namespace Hadwiger3D

noncomputable section

/-- Shifting the argument of a curve shifts the interval of `curveVar`. -/
lemma curveVar_comp_add (C : Set R3) (γ : ℝ → R3) (d a b : ℝ) :
    curveVar C (fun θ => γ (θ + d)) a b = curveVar C γ (a + d) (b + d) := by
  unfold curveVar
  apply le_antisymm
  · refine iSup_le fun n => iSup_le fun t => iSup_le fun ht => iSup_le fun hmem => ?_
    let t' : Fin (n + 1) → ℝ := fun i => t i + d
    have ht' : Monotone t' := fun i j hij => by dsimp only [t']; linarith [ht hij]
    have hmem' : ∀ i, t' i ∈ Set.Icc (a + d) (b + d) := fun i =>
      ⟨by dsimp only [t']; linarith [(hmem i).1], by dsimp only [t']; linarith [(hmem i).2]⟩
    exact le_iSup_of_le n <| le_iSup_of_le t' <| le_iSup_of_le ht' <| le_iSup_of_le hmem' le_rfl
  · refine iSup_le fun n => iSup_le fun t => iSup_le fun ht => iSup_le fun hmem => ?_
    let t' : Fin (n + 1) → ℝ := fun i => t i - d
    have ht' : Monotone t' := fun i j hij => sub_le_sub_right (ht hij) d
    have hmem' : ∀ i, t' i ∈ Set.Icc a b := fun i =>
      ⟨by linarith [(hmem i).1], by linarith [(hmem i).2]⟩
    have heq : (∑ i : Fin n, ENNReal.ofReal (gauge C (γ (t i.succ) - γ (t i.castSucc)))) =
        ∑ i : Fin n, ENNReal.ofReal (gauge C (γ (t' i.succ + d) - γ (t' i.castSucc + d))) := by
      congr 1; ext i; simp [t']
    rw [heq]
    exact le_iSup_of_le n <| le_iSup_of_le t' <| le_iSup_of_le ht' <| le_iSup_of_le hmem' le_rfl

/-- For a `2π`-periodic curve `γ`, `curveVar` over `[θ₀, θ₀ + 2π]` equals `curveVar` over `[0, 2π]`. -/
lemma curveVar_periodic_shift {C : Set R3} {γ : ℝ → R3}
    (hper : ∀ θ, γ (θ + 2 * Real.pi) = γ θ)
    (hadd : ∀ a b c, a ≤ b → b ≤ c → curveVar C γ a c = curveVar C γ a b + curveVar C γ b c)
    (θ₀ : ℝ) :
    curveVar C γ θ₀ (θ₀ + 2 * Real.pi) = curveVar C γ 0 (2 * Real.pi) := by
  have hper_int : ∀ (k : ℤ) (θ : ℝ), γ (θ + k * (2 * Real.pi)) = γ θ := by
    intro k
    induction k using Int.induction_on with
    | zero => intro θ; simp
    | succ n ih =>
      intro θ
      have : θ + ((n : ℤ) + 1 : ℤ) * (2 * Real.pi) = (θ + (n : ℤ) * (2 * Real.pi)) + 2 * Real.pi := by
        push_cast; ring
      rw [this, hper, ih]
    | pred n ih =>
      intro θ
      have h1 : γ (θ + (-(n : ℤ) - 1 : ℤ) * (2 * Real.pi) + 2 * Real.pi) =
          γ (θ + (-(n : ℤ) - 1 : ℤ) * (2 * Real.pi)) := hper _
      have h2 : θ + (-(n : ℤ) - 1 : ℤ) * (2 * Real.pi) + 2 * Real.pi =
          θ + (-(n : ℤ) : ℤ) * (2 * Real.pi) := by push_cast; ring
      rw [← h1, h2, ih]
  have hpi : 0 < 2 * Real.pi := by positivity
  let k : ℤ := ⌊θ₀ / (2 * Real.pi)⌋
  let r : ℝ := θ₀ - k * (2 * Real.pi)
  have hr0 : 0 ≤ r := by
    have := Int.floor_le (θ₀ / (2 * Real.pi))
    have := (le_div_iff₀ hpi).mp this
    linarith
  have hr1 : r < 2 * Real.pi := by
    have := Int.lt_floor_add_one (θ₀ / (2 * Real.pi))
    have := (div_lt_iff₀ hpi).mp this
    linarith
  have hshift1 : curveVar C γ θ₀ (θ₀ + 2 * Real.pi) = curveVar C γ r (r + 2 * Real.pi) := by
    have h1 : curveVar C (fun θ => γ (θ + k * (2 * Real.pi))) r (r + 2 * Real.pi) =
        curveVar C γ (r + k * (2 * Real.pi)) (r + 2 * Real.pi + k * (2 * Real.pi)) :=
      curveVar_comp_add C γ (k * (2 * Real.pi)) r (r + 2 * Real.pi)
    have hfn : (fun θ => γ (θ + k * (2 * Real.pi))) = γ := funext (hper_int k)
    rw [hfn] at h1
    have hle1 : r + k * (2 * Real.pi) = θ₀ := by simp [r]
    have hle2 : r + 2 * Real.pi + k * (2 * Real.pi) = θ₀ + 2 * Real.pi := by simp [r]; ring
    rw [hle1, hle2] at h1
    exact h1.symm
  have hshift2 : curveVar C γ (2 * Real.pi) (2 * Real.pi + r) = curveVar C γ 0 r := by
    have h1 := curveVar_comp_add C γ (2 * Real.pi) 0 r
    have hfn : (fun θ => γ (θ + 2 * Real.pi)) = γ := funext hper
    rw [hfn, zero_add, add_comm r (2 * Real.pi)] at h1
    exact h1.symm
  rw [hshift1, hadd r (2 * Real.pi) (r + 2 * Real.pi) hr1.le (by linarith),
    add_comm r (2 * Real.pi), hshift2, add_comm, hadd 0 r (2 * Real.pi) hr0 hr1.le]

/-- Helper: telescoping sum over `Fin n`. -/
private lemma sum_fin_sub {n : ℕ} (f : Fin (n + 1) → ℝ) :
    ∑ i : Fin n, (f i.succ - f i.castSucc) = f (Fin.last n) - f 0 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have hsucc : ∀ i : Fin m, i.castSucc.succ = i.succ.castSucc := fun i => rfl
    simp_rw [hsucc]
    rw [ih (fun i => f i.castSucc)]
    rw [Fin.succ_last, Fin.castSucc_zero]
    ring

/-- Exact `curveVar` along a collinear monotone parameterization `γ θ = p + s θ • v`. -/
lemma curveVar_monotone_segment {C : Set R3} {γ : ℝ → R3} {p v : R3} {s : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b)
    (hg_nonneg : ∀ x, 0 ≤ gauge C x)
    (hg_smul : ∀ r : ℝ, 0 ≤ r → ∀ x, gauge C (r • x) = r * gauge C x)
    (hγ : ∀ θ ∈ Set.Icc a b, γ θ = p + s θ • v)
    (hs : MonotoneOn s (Set.Icc a b)) :
    curveVar C γ a b = ENNReal.ofReal ((s b - s a) * gauge C v) := by
  apply le_antisymm
  · refine iSup_le fun n => iSup_le fun t => iSup_le fun ht => iSup_le fun hmem => ?_
    have hterm : ∀ i : Fin n,
        gauge C (γ (t i.succ) - γ (t i.castSucc)) =
          (s (t i.succ) - s (t i.castSucc)) * gauge C v := by
      intro i
      rw [hγ _ (hmem i.succ), hγ _ (hmem i.castSucc)]
      have hdiff : (p + s (t i.succ) • v) - (p + s (t i.castSucc) • v) =
          (s (t i.succ) - s (t i.castSucc)) • v := by module
      rw [hdiff]
      have hds : 0 ≤ s (t i.succ) - s (t i.castSucc) :=
        sub_nonneg.mpr (hs (hmem i.castSucc) (hmem i.succ) (ht (Fin.castSucc_le_succ i)))
      exact hg_smul _ hds v
    simp_rw [hterm]
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ =>
      mul_nonneg (sub_nonneg.mpr (hs (hmem i.castSucc) (hmem i.succ) (ht (Fin.castSucc_le_succ i))))
        (hg_nonneg v)]
    rw [← Finset.sum_mul, sum_fin_sub (fun i => s (t i))]
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_right _ (hg_nonneg v)
    have h1 : s a ≤ s (t 0) := hs (left_mem_Icc.mpr hab) (hmem 0) (hmem 0).1
    have h2 : s (t (Fin.last n)) ≤ s b := hs (hmem _) (right_mem_Icc.mpr hab) (hmem _).2
    linarith
  · let t : Fin 2 → ℝ := ![a, b]
    have ht : Monotone t := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp [t, hab] at hij ⊢
    have hmem : ∀ i : Fin 2, t i ∈ Set.Icc a b := by
      intro i; fin_cases i
      · exact left_mem_Icc.mpr hab
      · exact right_mem_Icc.mpr hab
    refine le_trans ?_ (le_iSup_of_le 1 <| le_iSup_of_le t <| le_iSup_of_le ht <|
      le_iSup_of_le hmem le_rfl)
    simp only [Fin.sum_univ_one, Fin.succ_zero_eq_one, Fin.castSucc_zero]
    change ENNReal.ofReal ((s b - s a) * gauge C v) ≤ ENNReal.ofReal (gauge C (γ b - γ a))
    rw [hγ b (right_mem_Icc.mpr hab), hγ a (left_mem_Icc.mpr hab)]
    have hdiff : (p + s b • v) - (p + s a • v) = (s b - s a) • v := by module
    rw [hdiff, hg_smul _ (sub_nonneg.mpr (hs (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab)) v]

/-- Additivity of `curveVar` over a finite tiling of `[A, B]` by closed intervals with pairwise
disjoint interiors. -/
lemma curveVar_tiling {α : Type*} [DecidableEq α] {C : Set R3} {γ : ℝ → R3}
    (hadd : ∀ a b c, a ≤ b → b ≤ c → curveVar C γ a c = curveVar C γ a b + curveVar C γ b c)
    {l r : α → ℝ} :
    ∀ (k : ℕ) (S : Finset α) (A B : ℝ),
      S.card = k → A < B →
      (∀ e ∈ S, A ≤ l e ∧ l e < r e ∧ r e ≤ B) →
      (∀ e₁ ∈ S, ∀ e₂ ∈ S, e₁ ≠ e₂ → Disjoint (Set.Ioo (l e₁) (r e₁)) (Set.Ioo (l e₂) (r e₂))) →
      (⋃ e ∈ S, Set.Icc (l e) (r e) = Set.Icc A B) →
      curveVar C γ A B = ∑ e ∈ S, curveVar C γ (l e) (r e) := by
  intro k
  induction k with
  | zero =>
    intro S A B hcard hAB _ _ hcov
    rw [Finset.card_eq_zero.mp hcard] at hcov
    have hA : A ∈ Set.Icc A B := left_mem_Icc.mpr hAB.le
    rw [← hcov] at hA
    simp at hA
  | succ m ih =>
    intro S A B hcard hAB hbounds hdisj hcov
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨e₀, he₀, hmin⟩ := Finset.exists_min_image S l hSne
    -- Show `l e₀ = A`
    have hl0 : l e₀ = A := by
      have hA : A ∈ ⋃ e ∈ S, Set.Icc (l e) (r e) := hcov ▸ left_mem_Icc.mpr hAB.le
      rcases mem_iUnion₂.mp hA with ⟨e₁, he₁, hAe₁⟩
      exact le_antisymm ((hmin e₁ he₁).trans hAe₁.1) (hbounds e₀ he₀).1
    -- For every other `e ∈ S.erase e₀`, `r e₀ ≤ l e`
    have hright : ∀ e ∈ S.erase e₀, r e₀ ≤ l e := by
      intro e he
      have hne : e ≠ e₀ := (Finset.mem_erase.mp he).1
      have heS : e ∈ S := (Finset.mem_erase.mp he).2
      by_contra hlt
      push Not at hlt
      have hle0 : l e₀ ≤ l e := hmin e heS
      have hlt_r : l e < min (r e₀) (r e) := lt_min hlt (hbounds e heS).2.1
      let mid : ℝ := (l e + min (r e₀) (r e)) / 2
      have h1 : mid ∈ Set.Ioo (l e₀) (r e₀) :=
        ⟨by dsimp only [mid]; linarith, by dsimp only [mid]; linarith [min_le_left (r e₀) (r e)]⟩
      have h2 : mid ∈ Set.Ioo (l e) (r e) :=
        ⟨by dsimp only [mid]; linarith, by dsimp only [mid]; linarith [min_le_right (r e₀) (r e)]⟩
      exact Set.disjoint_left.mp (hdisj e₀ he₀ e heS hne.symm) h1 h2
    rcases eq_or_lt_of_le (hbounds e₀ he₀).2.2 with hrB | hrB
    · -- `r e₀ = B`: then `S = {e₀}`
      have herase : S.erase e₀ = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro e he
        have h1 := hright e he
        have h2 := hbounds e (Finset.mem_erase.mp he).2
        linarith
      rw [← Finset.add_sum_erase S _ he₀, herase, Finset.sum_empty, add_zero, hl0, hrB]
    · -- `r e₀ < B`: recurse on `S' = S.erase e₀` tiling `[r e₀, B]`
      let S' := S.erase e₀
      have hcard' : S'.card = m := by rw [Finset.card_erase_of_mem he₀, hcard]; omega
      have hcov' : ⋃ e ∈ S', Set.Icc (l e) (r e) = Set.Icc (r e₀) B := by
        apply Subset.antisymm
        · intro t ht
          rcases mem_iUnion₂.mp ht with ⟨e, he, hte⟩
          exact ⟨(hright e he).trans hte.1, hte.2.trans (hbounds e (Finset.mem_erase.mp he).2).2.2⟩
        · intro t ht
          rcases eq_or_lt_of_le ht.1 with rfl | hgt
          · -- `t = r e₀`: approach from the right inside `(r e₀, B)` using closedness of finite union
            have hcl : IsClosed (⋃ e ∈ S', Set.Icc (l e) (r e)) :=
              S'.finite_toSet.isClosed_biUnion fun e _ => isClosed_Icc
            let seq : ℕ → ℝ := fun n => r e₀ + (B - r e₀) / ((n : ℝ) + 2)
            have htend : Filter.Tendsto seq Filter.atTop (𝓝 (r e₀)) := by
              have h0 : Filter.Tendsto (fun n : ℕ => (B - r e₀) / ((n : ℝ) + 2))
                  Filter.atTop (𝓝 0) :=
                tendsto_const_nhds.div_atTop
                  (Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
              simpa using tendsto_const_nhds.add h0
            refine hcl.mem_of_tendsto htend (Filter.Eventually.of_forall fun n => ?_)
            have hpos : 0 < B - r e₀ := by linarith
            have hn2 : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
            have hltB : seq n < B := by
              simp only [seq]
              linarith [div_lt_self hpos hn2]
            have hgt0 : r e₀ < seq n := by simp only [seq]; linarith [div_pos hpos (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
            have hmemAB : seq n ∈ Set.Icc A B := ⟨(hbounds e₀ he₀).1.trans ((hbounds e₀ he₀).2.1.le.trans hgt0.le), hltB.le⟩
            rcases mem_iUnion₂.mp (hcov.symm ▸ hmemAB) with ⟨e, heS, hte⟩
            have hne : e ≠ e₀ := by intro heq; subst heq; linarith [hte.2]
            exact mem_biUnion (Finset.mem_erase.mpr ⟨hne, heS⟩) hte
          · have hmemAB : t ∈ Set.Icc A B :=
              ⟨(hbounds e₀ he₀).1.trans ((hbounds e₀ he₀).2.1.le.trans hgt.le), ht.2⟩
            rcases mem_iUnion₂.mp (hcov.symm ▸ hmemAB) with ⟨e, heS, hte⟩
            have hne : e ≠ e₀ := by intro heq; subst heq; linarith [hte.2]
            exact mem_biUnion (Finset.mem_erase.mpr ⟨hne, heS⟩) hte
      have hih := ih S' (r e₀) B hcard' hrB
        (fun e he => ⟨hright e he, (hbounds e (Finset.mem_erase.mp he).2).2.1,
          (hbounds e (Finset.mem_erase.mp he).2).2.2⟩)
        (fun e₁ he₁ e₂ he₂ hne => hdisj e₁ (Finset.mem_erase.mp he₁).2 e₂
          (Finset.mem_erase.mp he₂).2 hne)
        hcov'
      rw [← Finset.add_sum_erase S _ he₀, ← hih, hl0]
      exact hadd A (r e₀) B (hl0 ▸ (hbounds e₀ he₀).2.1.le) hrB.le

/-- Algebraic ray-segment parameterization lemma: given `0 < Δ < π`, `ra > 0`, `rb > 0`, and
vectors `za = ra • uVec α`, `zb = rb • uVec (α + Δ)`, the explicit monotone parameter `s φ` maps
`φ ∈ [0, Δ]` onto `[za, zb]` along the positive ray `uVec (α + φ)`. -/
private lemma oriented_segment_ray_param {w : S2} {e1 e2 : Perp w.1}
    (h : IsOrthonormalPair e1 e2) {za zb : Perp w.1} {α Δ ra rb : ℝ}
    (hra : 0 < ra) (hrb : 0 < rb) (hΔ0 : 0 < Δ) (hΔpi : Δ < Real.pi)
    (hza : za = ra • uVec e1 e2 α) (hzb : zb = rb • uVec e1 e2 (α + Δ)) :
    let s : ℝ → ℝ := fun φ =>
      (ra * Real.sin φ) / (ra * Real.sin φ + rb * Real.sin (Δ - φ))
    s 0 = 0 ∧ s Δ = 1 ∧ MonotoneOn s (Set.Icc 0 Δ) ∧
    (∀ φ ∈ Set.Icc 0 Δ, s φ ∈ Set.Icc 0 1) ∧
    (∀ φ ∈ Set.Ioo 0 Δ, s φ ∈ Set.Ioo 0 1) ∧
    (∀ φ ∈ Set.Icc 0 Δ, ∃ r : ℝ, 0 < r ∧ (1 - s φ) • za + s φ • zb = r • uVec e1 e2 (α + φ)) := by
  intro s
  have hsinΔ : 0 < Real.sin Δ := Real.sin_pos_of_pos_of_lt_pi hΔ0 hΔpi
  have hden_pos : ∀ φ ∈ Set.Icc 0 Δ, 0 < ra * Real.sin φ + rb * Real.sin (Δ - φ) := by
    intro φ hφ
    have h1 : 0 ≤ Real.sin φ := Real.sin_nonneg_of_nonneg_of_le_pi hφ.1 (hφ.2.trans hΔpi.le)
    have h2 : 0 ≤ Real.sin (Δ - φ) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hφ.2]) (by linarith [hφ.1, hΔpi])
    rcases eq_or_lt_of_le hφ.1 with rfl | hpos
    · simp only [Real.sin_zero, mul_zero, zero_add, sub_zero]
      exact mul_pos hrb hsinΔ
    · have h1' : 0 < Real.sin φ :=
        Real.sin_pos_of_pos_of_lt_pi hpos (lt_of_le_of_lt hφ.2 hΔpi)
      have : 0 < ra * Real.sin φ := mul_pos hra h1'
      have : 0 ≤ rb * Real.sin (Δ - φ) := mul_nonneg hrb.le h2
      linarith
  have hs0 : s 0 = 0 := by simp [s]
  have hsΔ : s Δ = 1 := by
    simp only [s, sub_self, Real.sin_zero, mul_zero, add_zero]
    exact div_self (mul_pos hra hsinΔ).ne'
  have hs_mono : MonotoneOn s (Set.Icc 0 Δ) := by
    intro φ₁ hφ₁ φ₂ hφ₂ h12
    have hd1 := hden_pos φ₁ hφ₁
    have hd2 := hden_pos φ₂ hφ₂
    have hdiff : s φ₂ - s φ₁ =
        ra * rb * Real.sin Δ * Real.sin (φ₂ - φ₁) /
          ((ra * Real.sin φ₁ + rb * Real.sin (Δ - φ₁)) *
           (ra * Real.sin φ₂ + rb * Real.sin (Δ - φ₂))) := by
      simp only [s]
      rw [div_sub_div _ _ hd2.ne' hd1.ne']
      have htrig : Real.sin φ₂ * Real.sin (Δ - φ₁) - Real.sin φ₁ * Real.sin (Δ - φ₂) =
          Real.sin Δ * Real.sin (φ₂ - φ₁) := by
        simp only [Real.sin_sub]; ring
      have hnum : ra * Real.sin φ₂ * (ra * Real.sin φ₁ + rb * Real.sin (Δ - φ₁)) -
          (ra * Real.sin φ₂ + rb * Real.sin (Δ - φ₂)) * (ra * Real.sin φ₁) =
          ra * rb * (Real.sin φ₂ * Real.sin (Δ - φ₁) - Real.sin φ₁ * Real.sin (Δ - φ₂)) := by ring
      rw [hnum, htrig]
      ring
    have hsin12 : 0 ≤ Real.sin (φ₂ - φ₁) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [hφ₁.1, hφ₂.2, hΔpi])
    have hnn : 0 ≤ s φ₂ - s φ₁ := by
      rw [hdiff]
      exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hra.le hrb.le) hsinΔ.le) hsin12)
        (mul_pos hd1 hd2).le
    linarith
  have hs_Icc : ∀ φ ∈ Set.Icc 0 Δ, s φ ∈ Set.Icc 0 1 := fun φ hφ =>
    ⟨hs0 ▸ hs_mono (left_mem_Icc.mpr hΔ0.le) hφ hφ.1,
     hsΔ ▸ hs_mono hφ (right_mem_Icc.mpr hΔ0.le) hφ.2⟩
  have hs_Ioo : ∀ φ ∈ Set.Ioo 0 Δ, s φ ∈ Set.Ioo 0 1 := by
    intro φ hφ
    have h1 : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ.1 (hφ.2.trans hΔpi)
    have h2 : 0 < Real.sin (Δ - φ) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [hφ.2]) (by linarith [hφ.1, hΔpi])
    have hd := hden_pos φ (Ioo_subset_Icc_self hφ)
    refine ⟨div_pos (mul_pos hra h1) hd, ?_⟩
    rw [div_lt_one hd]
    linarith [mul_pos hrb h2]
  have hray : ∀ φ ∈ Set.Icc 0 Δ, ∃ r : ℝ, 0 < r ∧ (1 - s φ) • za + s φ • zb = r • uVec e1 e2 (α + φ) := by
    intro φ hφ
    have hd := hden_pos φ hφ
    refine ⟨ra * rb * Real.sin Δ / (ra * Real.sin φ + rb * Real.sin (Δ - φ)),
      div_pos (mul_pos (mul_pos hra hrb) hsinΔ) hd, ?_⟩
    have h1s : 1 - s φ = (rb * Real.sin (Δ - φ)) / (ra * Real.sin φ + rb * Real.sin (Δ - φ)) := by
      simp only [s]; field_simp [hd.ne']; ring
    rw [hza, hzb, h1s]
    -- Verify equality in the orthonormal basis `(e1, e2)`
    set lhs : Perp w.1 :=
      (rb * Real.sin (Δ - φ) / (ra * Real.sin φ + rb * Real.sin (Δ - φ))) • (ra • uVec e1 e2 α) +
        s φ • (rb • uVec e1 e2 (α + Δ))
    set rhs : Perp w.1 :=
      (ra * rb * Real.sin Δ / (ra * Real.sin φ + rb * Real.sin (Δ - φ))) • uVec e1 e2 (α + φ)
    have hcomb1 : inner ℝ lhs e1 = inner ℝ rhs e1 := by
      simp only [lhs, rhs, s, inner_add_left, inner_smul_left, RCLike.conj_to_real, inner_uVec_e1 h]
      field_simp [hd.ne']
      simp only [Real.sin_sub, Real.cos_add]; ring
    have hcomb2 : inner ℝ lhs e2 = inner ℝ rhs e2 := by
      simp only [lhs, rhs, s, inner_add_left, inner_smul_left, RCLike.conj_to_real, inner_uVec_e2 h]
      field_simp [hd.ne']
      simp only [Real.sin_sub, Real.sin_add]; ring
    rw [perp_expand h lhs, perp_expand h rhs, hcomb1, hcomb2]
  exact ⟨hs0, hsΔ, hs_mono, hs_Icc, hs_Ioo, hray⟩

/-- Every point on a positively-oriented projected segment `[ra • uVec α, rb • uVec (α + Δ)]`
lies on a positive ray `uVec (α + φ)` for some `φ ∈ [0, Δ]`. -/
private lemma mem_segment_exists_ray_angle {w : S2} {e1 e2 : Perp w.1}
    (h : IsOrthonormalPair e1 e2) {za zb z : Perp w.1} {α Δ ra rb : ℝ}
    (hra : 0 < ra) (hrb : 0 < rb) (hΔ0 : 0 < Δ) (hΔpi : Δ < Real.pi)
    (hza : za = ra • uVec e1 e2 α) (hzb : zb = rb • uVec e1 e2 (α + Δ))
    (hz : z ∈ segment ℝ za zb) :
    ∃ φ ∈ Set.Icc 0 Δ, ∃ r : ℝ, 0 < r ∧ z = r • uVec e1 e2 (α + φ) := by
  have hsinΔ : 0 < Real.sin Δ := Real.sin_pos_of_pos_of_lt_pi hΔ0 hΔpi
  have hcross_pos : 0 < cross2D e1 e2 za zb := by
    rw [hza, hzb, cross2D_smul_left, cross2D_smul_right, cross2D_uVec h]
    have : α + Δ - α = Δ := by ring
    rw [this]; positivity
  rcases hz with ⟨c₁, c₂, hc₁, hc₂, hc12, rfl⟩
  have hz0 : c₁ • za + c₂ • zb ≠ 0 := by
    intro h0
    have hca : cross2D e1 e2 za (c₁ • za + c₂ • zb) = 0 := by simp [h0, cross2D]
    have hcb : cross2D e1 e2 (c₁ • za + c₂ • zb) zb = 0 := by simp [h0, cross2D]
    have h1 : cross2D e1 e2 za (c₁ • za + c₂ • zb) = c₂ * cross2D e1 e2 za zb := by
      simp only [cross2D, inner_add_left, inner_smul_left, RCLike.conj_to_real]; ring
    have h2 : cross2D e1 e2 (c₁ • za + c₂ • zb) zb = c₁ * cross2D e1 e2 za zb := by
      simp only [cross2D, inner_add_left, inner_smul_left, RCLike.conj_to_real]; ring
    rw [h1] at hca; rw [h2] at hcb
    have : c₂ = 0 := (mul_eq_zero.mp hca).resolve_right hcross_pos.ne'
    have : c₁ = 0 := (mul_eq_zero.mp hcb).resolve_right hcross_pos.ne'
    linarith
  obtain ⟨θ₀, hθ₀⟩ := exists_angle_of_ne_zero h hz0
  have hpi : 0 < 2 * Real.pi := by positivity
  let k : ℤ := ⌊(θ₀ - α) / (2 * Real.pi)⌋
  let φ : ℝ := θ₀ - α - k * (2 * Real.pi)
  have hφ0 : 0 ≤ φ := by
    have := (le_div_iff₀ hpi).mp (Int.floor_le ((θ₀ - α) / (2 * Real.pi)))
    linarith
  have hφ2pi : φ < 2 * Real.pi := by
    have := (div_lt_iff₀ hpi).mp (Int.lt_floor_add_one ((θ₀ - α) / (2 * Real.pi)))
    linarith
  have hnorm_pos : 0 < ‖c₁ • za + c₂ • zb‖ := norm_pos_iff.mpr hz0
  have hz_eq : c₁ • za + c₂ • zb = ‖c₁ • za + c₂ • zb‖ • uVec e1 e2 (α + φ) := by
    have heq : θ₀ = (α + φ) + k * (2 * Real.pi) := by simp [φ]; ring
    conv_lhs => rw [hθ₀]
    rw [heq, uVec_add_int_mul_two_pi]
  have hsin_φ : 0 ≤ Real.sin φ := by
    have h1 : 0 ≤ cross2D e1 e2 za (c₁ • za + c₂ • zb) := by
      have : cross2D e1 e2 za (c₁ • za + c₂ • zb) = c₂ * cross2D e1 e2 za zb := by
        simp only [cross2D, inner_add_left, inner_smul_left, RCLike.conj_to_real]; ring
      rw [this]; exact mul_nonneg hc₂ hcross_pos.le
    rw [hz_eq, hza, cross2D_smul_left, cross2D_smul_right, cross2D_uVec h] at h1
    have hsub : α + φ - α = φ := by ring
    rw [hsub] at h1
    have hpos : 0 < ra * ‖c₁ • za + c₂ • zb‖ := mul_pos hra hnorm_pos
    have h1' : 0 ≤ (ra * ‖c₁ • za + c₂ • zb‖) * Real.sin φ := by
      have hnorm_eq : ‖c₁ • ra • uVec e1 e2 α + c₂ • zb‖ = ‖c₁ • za + c₂ • zb‖ := by rw [← hza]
      rw [hnorm_eq] at h1; linarith
    exact nonneg_of_mul_nonneg_right h1' hpos
  have hφ_le_pi : φ ≤ Real.pi := by
    by_contra hgt; push Not at hgt
    have hneg : Real.sin φ < 0 := by
      have : Real.sin (φ - Real.pi) > 0 := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      rw [Real.sin_sub_pi] at this; linarith
    linarith
  have hsin_Δφ : 0 ≤ Real.sin (Δ - φ) := by
    have h1 : 0 ≤ cross2D e1 e2 (c₁ • za + c₂ • zb) zb := by
      have : cross2D e1 e2 (c₁ • za + c₂ • zb) zb = c₁ * cross2D e1 e2 za zb := by
        simp only [cross2D, inner_add_left, inner_smul_left, RCLike.conj_to_real]; ring
      rw [this]; exact mul_nonneg hc₁ hcross_pos.le
    rw [hz_eq, hzb, cross2D_smul_left, cross2D_smul_right, cross2D_uVec h] at h1
    have hsub : α + Δ - (α + φ) = Δ - φ := by ring
    rw [hsub] at h1
    have hpos : 0 < ‖c₁ • za + c₂ • zb‖ * rb := mul_pos hnorm_pos hrb
    have h1' : 0 ≤ (‖c₁ • za + c₂ • zb‖ * rb) * Real.sin (Δ - φ) := by
      have hnorm_eq : ‖c₁ • za + c₂ • rb • uVec e1 e2 (α + Δ)‖ = ‖c₁ • za + c₂ • zb‖ := by rw [← hzb]
      rw [hnorm_eq] at h1; linarith
    exact nonneg_of_mul_nonneg_right h1' hpos
  have hφ_le_Δ : φ ≤ Δ := by
    by_contra hgt; push Not at hgt
    have hneg : Real.sin (Δ - φ) < 0 := by
      have : Real.sin (φ - Δ) > 0 := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      have hneg' : Real.sin (Δ - φ) = -Real.sin (φ - Δ) := by
        rw [← Real.sin_neg]; congr 1; ring
      linarith
    linarith
  exact ⟨φ, ⟨hφ0, hφ_le_Δ⟩, ‖c₁ • za + c₂ • zb‖, hnorm_pos, hz_eq⟩

/-- Lemma 6.4(ii) (parameterized by `Prelims` gauge/curveVar properties and `SegmentFree`
`radialShadowCurve_spec` properties): for `w ∈ P.goodDirs`, orthonormal `(e1, e2)` in `Perp w.1`,
the `C`-variation of `radialShadowCurve P.carrier w.1 e1 e2` on `[0, 2π]` equals the sum of
`gauge C (P.edgeQ e - P.edgeP e)` over `e ∈ P.shadowEdges w`. -/
theorem polytope_shadowCurve_var_aux (P : IrredundantPolytope) {w : S2} (hw : w ∈ P.goodDirs)
    {e1 e2 : Perp w.1} (horth : IsOrthonormalPair e1 e2) {C : Set R3}
    (hg_nonneg : ∀ x, 0 ≤ gauge C x)
    (hg_smul : ∀ r : ℝ, 0 ≤ r → ∀ x, gauge C (r • x) = r * gauge C x)
    (hg_sym : ∀ x, gauge C (-x) = gauge C x)
    (hvar_add : ∀ a b c, a ≤ b → b ≤ c →
      curveVar C (radialShadowCurve P.carrier w.1 e1 e2) a c =
        curveVar C (radialShadowCurve P.carrier w.1 e1 e2) a b +
        curveVar C (radialShadowCurve P.carrier w.1 e1 e2) b c)
    (hγ_cont : Continuous (radialShadowCurve P.carrier w.1 e1 e2))
    (hγ_img : radialShadowCurve P.carrier w.1 e1 e2 '' Set.Icc 0 (2 * Real.pi) =
      shadowBoundary P.carrier w.1)
    (hγ_mem : ∀ θ, radialShadowCurve P.carrier w.1 e1 e2 θ ∈ shadowBoundary P.carrier w.1 ∧
      piW w.1 (radialShadowCurve P.carrier w.1 e1 e2 θ) =
        radialShadowProj P.carrier w.1 e1 e2 θ) :
    curveVar C (radialShadowCurve P.carrier w.1 e1 e2) 0 (2 * Real.pi) =
      ENNReal.ofReal (∑ e ∈ P.edgeFinset,
        if inner ℝ (P.n e.1) w.1 * inner ℝ (P.n e.2) w.1 < 0 then
          gauge C (P.edgeQ e - P.edgeP e)
        else 0) := by
  let γ := radialShadowCurve P.carrier w.1 e1 e2
  have hSigma := P.shadowBoundary_eq_biUnion_shadowEdges hw horth hγ_cont hγ_img hγ_mem
  have hpi_inj := P.piW_injOn_shadowBoundary hw
  -- `P.shadowEdges w` is nonempty since `γ 0 ∈ Σ(P, w)`
  have hEw_ne : (P.shadowEdges w).Nonempty := by
    have h0 := (hγ_mem 0).1
    rw [hSigma] at h0
    rcases mem_iUnion₂.mp h0 with ⟨e, he, _⟩
    exact ⟨e, he⟩
  -- For each `e ∈ P.shadowEdges w`, construct oriented endpoints `(a, b)` and angle data `(α, Δ)`
  have hedge_data : ∀ e ∈ P.shadowEdges w,
      ∃ (a b : R3) (α Δ : ℝ),
        0 < Δ ∧ Δ < Real.pi ∧
        segment ℝ a b = P.edgeSegment e.1 e.2 ∧
        openSegment ℝ a b = openSegment ℝ (P.edgeP e) (P.edgeQ e) ∧
        gauge C (b - a) = gauge C (P.edgeQ e - P.edgeP e) ∧
        0 < ‖piW w.1 a‖ ∧ 0 < ‖piW w.1 b‖ ∧
        piW w.1 a = ‖piW w.1 a‖ • uVec e1 e2 α ∧
        piW w.1 b = ‖piW w.1 b‖ • uVec e1 e2 (α + Δ) := by
    intro e he
    have he_edge : e ∈ P.edgeFinset := ((P.mem_shadowEdges w e).mp he).1
    have hli := P.piW_edge_linIndep hw he
    have hcr_ne : cross2D e1 e2 (piW w.1 (P.edgeP e)) (piW w.1 (P.edgeQ e)) ≠ 0 :=
      cross2D_ne_zero_of_linIndep horth hli
    let a : R3 := if 0 < cross2D e1 e2 (piW w.1 (P.edgeP e)) (piW w.1 (P.edgeQ e))
      then P.edgeP e else P.edgeQ e
    let b : R3 := if 0 < cross2D e1 e2 (piW w.1 (P.edgeP e)) (piW w.1 (P.edgeQ e))
      then P.edgeQ e else P.edgeP e
    have hcr_pos : 0 < cross2D e1 e2 (piW w.1 a) (piW w.1 b) := by
      by_cases hpos : 0 < cross2D e1 e2 (piW w.1 (P.edgeP e)) (piW w.1 (P.edgeQ e))
      · simp [a, b, hpos]
      · simp only [a, b, if_neg hpos]
        rw [cross2D_swap]
        exact neg_pos.mpr (lt_of_le_of_ne (not_lt.mp hpos) hcr_ne)
    have hseg : segment ℝ a b = P.edgeSegment e.1 e.2 := by
      by_cases hpos : 0 < cross2D e1 e2 (piW w.1 (P.edgeP e)) (piW w.1 (P.edgeQ e))
      · simp [a, b, hpos, P.edgeSegment_eq_segment he_edge]
      · simp [a, b, hpos, segment_symm, P.edgeSegment_eq_segment he_edge]
    have hopen : openSegment ℝ a b = openSegment ℝ (P.edgeP e) (P.edgeQ e) := by
      by_cases hpos : 0 < cross2D e1 e2 (piW w.1 (P.edgeP e)) (piW w.1 (P.edgeQ e))
      · simp [a, b, hpos]
      · simp [a, b, hpos, openSegment_symm]
    have hgauge : gauge C (b - a) = gauge C (P.edgeQ e - P.edgeP e) := by
      by_cases hpos : 0 < cross2D e1 e2 (piW w.1 (P.edgeP e)) (piW w.1 (P.edgeQ e))
      · simp [a, b, hpos]
      · simp only [a, b, if_neg hpos]
        rw [← neg_sub (P.edgeQ e) (P.edgeP e), hg_sym]
    have ha0 : piW w.1 a ≠ 0 := fun h0 => by simp [h0, cross2D] at hcr_pos
    have hb0 : piW w.1 b ≠ 0 := fun h0 => by simp [h0, cross2D] at hcr_pos
    obtain ⟨α, hα⟩ := exists_angle_of_ne_zero horth ha0
    obtain ⟨β₀, hβ₀⟩ := exists_angle_of_ne_zero horth hb0
    have hpi : 0 < 2 * Real.pi := by positivity
    let k : ℤ := ⌊(β₀ - α) / (2 * Real.pi)⌋
    let Δ : ℝ := β₀ - α - k * (2 * Real.pi)
    have hΔ0_ge : 0 ≤ Δ := by
      have := (le_div_iff₀ hpi).mp (Int.floor_le ((β₀ - α) / (2 * Real.pi)))
      linarith
    have hΔ2pi : Δ < 2 * Real.pi := by
      have := (div_lt_iff₀ hpi).mp (Int.lt_floor_add_one ((β₀ - α) / (2 * Real.pi)))
      linarith
    have hβ : piW w.1 b = ‖piW w.1 b‖ • uVec e1 e2 (α + Δ) := by
      have : β₀ = (α + Δ) + k * (2 * Real.pi) := by simp [Δ]; ring
      conv_lhs => rw [hβ₀]
      rw [this, uVec_add_int_mul_two_pi]
    have hsinΔ : 0 < Real.sin Δ := by
      rw [hα, hβ, cross2D_smul_left, cross2D_smul_right, cross2D_uVec horth] at hcr_pos
      have : α + Δ - α = Δ := by ring
      rw [this] at hcr_pos
      have hna : 0 < ‖piW w.1 a‖ := norm_pos_iff.mpr ha0
      have hnb : 0 < ‖piW w.1 b‖ := norm_pos_iff.mpr hb0
      nlinarith [mul_pos hna hnb]
    have hΔ0 : 0 < Δ := lt_of_le_of_ne hΔ0_ge (fun h0 => by rw [← h0, Real.sin_zero] at hsinΔ; exact lt_irrefl 0 hsinΔ)
    have hΔpi : Δ < Real.pi := by
      by_contra hge; push Not at hge
      have hnonpos : Real.sin Δ ≤ 0 := by
        have := Real.sin_nonneg_of_nonneg_of_le_pi (x := Δ - Real.pi) (by linarith) (by linarith)
        rw [Real.sin_sub_pi] at this; linarith
      linarith
    exact ⟨a, b, α, Δ, hΔ0, hΔpi, hseg, hopen, hgauge, norm_pos_iff.mpr ha0,
      norm_pos_iff.mpr hb0, hα, hβ⟩
  -- Choose `a, b, α₀, Δ` for every `e : P.shadowEdges w`
  choose af bf αf Δf hΔ0 hΔpi hseg hopen hgauge hna hnb hα hβ using
    fun (e : P.shadowEdges w) => hedge_data e.1 e.2
  -- Pick base edge `e₀` and shift every `αf` into `[θ₀, θ₀ + 2π)`
  rcases hEw_ne with ⟨e₀_raw, he₀_raw⟩
  let e₀ : P.shadowEdges w := ⟨e₀_raw, he₀_raw⟩
  let θ₀ : ℝ := αf e₀
  have hpi : 0 < 2 * Real.pi := by positivity
  let l : P.shadowEdges w → ℝ := fun e =>
    αf e - (⌊(αf e - θ₀) / (2 * Real.pi)⌋ : ℤ) * (2 * Real.pi)
  let r : P.shadowEdges w → ℝ := fun e => l e + Δf e
  have hl_ge : ∀ e, θ₀ ≤ l e := fun e => by
    have := (le_div_iff₀ hpi).mp (Int.floor_le ((αf e - θ₀) / (2 * Real.pi)))
    dsimp only [l]; linarith
  have hl_lt : ∀ e, l e < θ₀ + 2 * Real.pi := fun e => by
    have := (div_lt_iff₀ hpi).mp (Int.lt_floor_add_one ((αf e - θ₀) / (2 * Real.pi)))
    dsimp only [l]; linarith
  have hu_l : ∀ e θ, uVec e1 e2 (l e + θ) = uVec e1 e2 (αf e + θ) := fun e θ => by
    have heq : αf e + θ = (l e + θ) + (⌊(αf e - θ₀) / (2 * Real.pi)⌋ : ℤ) * (2 * Real.pi) := by
      simp [l]; ring
    rw [heq, uVec_add_int_mul_two_pi]
  -- Key evaluation lemma: on `[l e, r e]`, `γ (l e + φ) = (1 - s φ) • af e + s φ • bf e`!
  have hγ_edge : ∀ e : P.shadowEdges w,
      ∃ s : ℝ → ℝ, s 0 = 0 ∧ s (Δf e) = 1 ∧ MonotoneOn s (Set.Icc 0 (Δf e)) ∧
        (∀ φ ∈ Set.Icc 0 (Δf e), γ (l e + φ) = af e + s φ • (bf e - af e)) ∧
        (∀ φ ∈ Set.Ioo 0 (Δf e), γ (l e + φ) ∈ openSegment ℝ (P.edgeP e.1) (P.edgeQ e.1)) := by
    intro e
    have hα_l : piW w.1 (af e) = ‖piW w.1 (af e)‖ • uVec e1 e2 (l e) := by
      have := hu_l e 0; rw [add_zero, add_zero] at this; rw [this]; exact hα e
    have hβ_l : piW w.1 (bf e) = ‖piW w.1 (bf e)‖ • uVec e1 e2 (l e + Δf e) := by
      rw [hu_l e (Δf e)]; exact hβ e
    have hparam := oriented_segment_ray_param horth (hna e) (hnb e) (hΔ0 e) (hΔpi e) hα_l hβ_l
    rcases hparam with ⟨hs0, hsΔ, hs_mono, hs_Icc, hs_Ioo, hray⟩
    let s : ℝ → ℝ := fun φ =>
      (‖piW w.1 (af e)‖ * Real.sin φ) /
        (‖piW w.1 (af e)‖ * Real.sin φ + ‖piW w.1 (bf e)‖ * Real.sin (Δf e - φ))
    refine ⟨s, hs0, hsΔ, hs_mono, ?_, ?_⟩
    · intro φ hφ
      obtain ⟨c, hc_pos, hray_eq⟩ := hray φ hφ
      let x : R3 := (1 - s φ) • af e + s φ • bf e
      have hx_seg : x ∈ P.edgeSegment e.1.1 e.1.2 := by
        rw [← hseg e]
        exact ⟨1 - s φ, s φ, by linarith [(hs_Icc φ hφ).2], (hs_Icc φ hφ).1, by ring, rfl⟩
      have hx_Sigma : x ∈ shadowBoundary P.carrier w.1 :=
        P.edgeSegment_subset_shadowBoundary e.2 hx_seg
      have hpi_x : piW w.1 x = c • uVec e1 e2 (l e + φ) := by
        simp only [x, map_add, map_smul]; exact hray_eq
      have hproj := P.radialShadowProj_eq_of_mem_frontier w hx_Sigma.2 hc_pos hpi_x
      have hγ_eq : γ (l e + φ) = x :=
        hpi_inj (hγ_mem (l e + φ)).1 hx_Sigma ((hγ_mem (l e + φ)).2.trans hproj)
      rw [hγ_eq]
      simp only [x]; module
    · intro φ hφ
      have hφ' := Ioo_subset_Icc_self hφ
      obtain ⟨c, hc_pos, hray_eq⟩ := hray φ hφ'
      let x : R3 := (1 - s φ) • af e + s φ • bf e
      have hx_open : x ∈ openSegment ℝ (P.edgeP e.1) (P.edgeQ e.1) := by
        rw [← hopen e]
        exact ⟨1 - s φ, s φ, by linarith [(hs_Ioo φ hφ).2], (hs_Ioo φ hφ).1, by ring, rfl⟩
      have hx_seg : x ∈ P.edgeSegment e.1.1 e.1.2 := by
        rw [← hseg e]; exact openSegment_subset_segment ℝ _ _ (hopen e ▸ hx_open)
      have hx_Sigma : x ∈ shadowBoundary P.carrier w.1 :=
        P.edgeSegment_subset_shadowBoundary e.2 hx_seg
      have hpi_x : piW w.1 x = c • uVec e1 e2 (l e + φ) := by
        simp only [x, map_add, map_smul]; exact hray_eq
      have hproj := P.radialShadowProj_eq_of_mem_frontier w hx_Sigma.2 hc_pos hpi_x
      have hγ_eq : γ (l e + φ) = x :=
        hpi_inj (hγ_mem (l e + φ)).1 hx_Sigma ((hγ_mem (l e + φ)).2.trans hproj)
      rwa [hγ_eq]
  -- Evaluate `γ θ₀ = af e₀`
  have hl_e0 : l e₀ = θ₀ := by simp [l, θ₀]
  have hγ_θ₀ : γ θ₀ = af e₀ := by
    rcases hγ_edge e₀ with ⟨s, hs0, _, _, hγ_s, _⟩
    have := hγ_s 0 (left_mem_Icc.mpr (hΔ0 e₀).le)
    rw [hl_e0, add_zero, hs0, zero_smul, add_zero] at this
    exact this
  -- No wrap-around: `r e ≤ θ₀ + 2π` for EVERY `e`!
  have hr_le : ∀ e : P.shadowEdges w, r e ≤ θ₀ + 2 * Real.pi := by
    intro e
    by_contra hgt; push Not at hgt
    let φ : ℝ := θ₀ + 2 * Real.pi - l e
    have hφ : φ ∈ Set.Ioo 0 (Δf e) := ⟨by linarith [hl_lt e], by simp [φ, r] at hgt ⊢; linarith⟩
    rcases hγ_edge e with ⟨_, _, _, _, _, hγ_open⟩
    have hopen_mem := hγ_open φ hφ
    have hle_eq : l e + φ = θ₀ + 2 * Real.pi := by simp [φ]
    have hper : γ (θ₀ + 2 * Real.pi) = γ θ₀ := radialShadowCurve_periodic P.carrier w.1 e1 e2 θ₀
    rw [hle_eq, hper, hγ_θ₀] at hopen_mem
    have he_edge : e.1 ∈ P.edgeFinset := ((P.mem_shadowEdges w e.1).mp e.2).1
    have hact := P.activeSet_eq_pair_of_mem_openSegment he_edge hopen_mem
    -- `af e₀ ∈ P.edgeSegment e₀.1.1 e₀.1.2`, so `{e₀.1.1, e₀.1.2} ⊆ activeSet (af e₀) = {e.1.1, e.1.2}`
    have ha0_seg : af e₀ ∈ P.edgeSegment e₀.1.1 e₀.1.2 := hseg e₀ ▸ left_mem_segment ℝ _ _
    have h1 : e₀.1.1 ∈ ({e.1.1, e.1.2} : Finset (Fin P.M)) :=
      hact ▸ (P.mem_activeSet _ _).mpr ha0_seg.2.1
    have h2 : e₀.1.2 ∈ ({e.1.1, e.1.2} : Finset (Fin P.M)) :=
      hact ▸ (P.mem_activeSet _ _).mpr ha0_seg.2.2
    have hlt0 : e₀.1.1 < e₀.1.2 := ((P.mem_edgeFinset e₀.1).mp ((P.mem_shadowEdges w e₀.1).mp e₀.2).1).1
    have hlte : e.1.1 < e.1.2 := ((P.mem_edgeFinset e.1).mp he_edge).1
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    have hee0 : e = e₀ := by
      apply Subtype.ext; apply Prod.ext
      · rcases h1 with h | h
        · exact h.symm
        · rcases h2 with h' | h' <;> omega
      · rcases h2 with h | h
        · rcases h1 with h' | h' <;> omega
        · exact h.symm
    subst hee0
    -- Now `af e₀ ∈ openSegment ℝ (af e₀) (bf e₀)`, impossible since `af e₀ ≠ bf e₀`!
    rw [← hopen e₀] at hopen_mem
    rcases hopen_mem with ⟨c₁, c₂, hc₁, hc₂, hc12, hcomb⟩
    have h0 : c₂ • (bf e₀ - af e₀) = 0 := by
      have : (c₁ - 1) = -c₂ := by linarith
      calc c₂ • (bf e₀ - af e₀)
          = (-c₂) • af e₀ + c₂ • bf e₀ := by module
        _ = (c₁ - 1) • af e₀ + c₂ • bf e₀ := by rw [this]
        _ = (c₁ • af e₀ + c₂ • bf e₀) - af e₀ := by module
        _ = 0 := sub_eq_zero.mpr hcomb
    have hba0 : bf e₀ - af e₀ = 0 := (smul_eq_zero.mp h0).resolve_left hc₂.ne'
    have hne : af e₀ ≠ bf e₀ := by
      intro heq
      have hseg0 := hseg e₀
      rw [heq, segment_same] at hseg0
      have hp := hseg0 ▸ P.edgeP_mem_edgeSegment he_edge
      have hq := hseg0 ▸ P.edgeQ_mem_edgeSegment he_edge
      rw [mem_singleton_iff] at hp hq
      exact P.edgeP_ne_edgeQ he_edge (hp.trans hq.symm)
    exact hne (sub_eq_zero.mp hba0).symm
  -- Pairwise disjoint open intervals `Ioo (l e) (r e)`
  have hdisj : ∀ e₁ ∈ (Finset.univ : Finset (P.shadowEdges w)),
      ∀ e₂ ∈ (Finset.univ : Finset (P.shadowEdges w)), e₁ ≠ e₂ →
      Disjoint (Set.Ioo (l e₁) (r e₁)) (Set.Ioo (l e₂) (r e₂)) := by
    intro e₁ _ e₂ _ hne
    rw [Set.disjoint_left]
    intro θ hθ₁ hθ₂
    rcases hγ_edge e₁ with ⟨_, _, _, _, _, hopen₁⟩
    rcases hγ_edge e₂ with ⟨_, _, _, _, _, hopen₂⟩
    have h1 := hopen₁ (θ - l e₁) ⟨by linarith [hθ₁.1], by simp [r] at hθ₁; linarith [hθ₁.2]⟩
    have h2 := hopen₂ (θ - l e₂) ⟨by linarith [hθ₂.1], by simp [r] at hθ₂; linarith [hθ₂.2]⟩
    rw [add_sub_cancel] at h1 h2
    have hdisj_seg := P.openSegment_disjoint
      ((P.mem_shadowEdges w e₁.1).mp e₁.2).1 ((P.mem_shadowEdges w e₂.1).mp e₂.2).1
      (fun h => hne (Subtype.ext h))
    exact Set.disjoint_left.mp hdisj_seg h1 h2
  -- Coverage: `⋃ e : P.shadowEdges w, Icc (l e) (r e) = Icc θ₀ (θ₀ + 2π)`
  have hcov : ⋃ e ∈ (Finset.univ : Finset (P.shadowEdges w)), Set.Icc (l e) (r e) =
      Set.Icc θ₀ (θ₀ + 2 * Real.pi) := by
    apply Subset.antisymm
    · intro θ hθ
      rcases mem_iUnion₂.mp hθ with ⟨e, _, hθe⟩
      exact ⟨(hl_ge e).trans hθe.1, hθe.2.trans (hr_le e)⟩
    · intro θ hθ
      -- First prove coverage for interior points `θ ∈ Ioo θ₀ (θ₀ + 2π)`, then extend by closedness!
      have hcov_ioo : ∀ θ' ∈ Set.Ioo θ₀ (θ₀ + 2 * Real.pi),
          θ' ∈ ⋃ e ∈ (Finset.univ : Finset (P.shadowEdges w)), Set.Icc (l e) (r e) := by
        intro θ' hθ'
        have hmemSigma := (hγ_mem θ').1
        rw [hSigma] at hmemSigma
        rcases mem_iUnion₂.mp hmemSigma with ⟨e_raw, he_raw, hxe⟩
        let e : P.shadowEdges w := ⟨e_raw, he_raw⟩
        have hproj_seg : piW w.1 (γ θ') ∈ segment ℝ (piW w.1 (af e)) (piW w.1 (bf e)) := by
          rw [← hseg e] at hxe
          rcases hxe with ⟨c₁, c₂, hc₁, hc₂, hc12, hx⟩
          exact ⟨c₁, c₂, hc₁, hc₂, hc12, by rw [← map_smul, ← map_smul, ← map_add, hx]⟩
        have hα_l : piW w.1 (af e) = ‖piW w.1 (af e)‖ • uVec e1 e2 (l e) := by
          have := hu_l e 0; rw [add_zero, add_zero] at this; rw [this]; exact hα e
        have hβ_l : piW w.1 (bf e) = ‖piW w.1 (bf e)‖ • uVec e1 e2 (l e + Δf e) := by
          rw [hu_l e (Δf e)]; exact hβ e
        obtain ⟨φ, hφ, c, hc_pos, hray⟩ := mem_segment_exists_ray_angle horth (hna e) (hnb e)
          (hΔ0 e) (hΔpi e) hα_l hβ_l hproj_seg
        have hproj_eq := P.radialShadowProj_eq_of_mem_frontier w (hγ_mem θ').1.2 hc_pos hray
        have hproj_same : radialShadowProj P.carrier w.1 e1 e2 (l e + φ) =
            radialShadowProj P.carrier w.1 e1 e2 θ' :=
          hproj_eq.trans (hγ_mem θ').2
        -- Both `θ'` and `l e + φ` lie in `[θ₀, θ₀ + 2π]`, and `θ' ∈ (θ₀, θ₀ + 2π)`, so `|l e + φ - θ'| < 2π`!
        have hdist : |(l e + φ) - θ'| < 2 * Real.pi := by
          rw [abs_lt]
          have h1 : θ₀ ≤ l e + φ := by linarith [hl_ge e, hφ.1]
          have h2 : l e + φ ≤ θ₀ + 2 * Real.pi := by
            have := hr_le e; dsimp only [r] at this; linarith [hφ.2]
          constructor <;> linarith [hθ'.1, hθ'.2]
        have hu1 : uVec e1 e2 (l e + φ) ≠ 0 := fun h0 => by
          have := polytope_norm_uVec horth (l e + φ); rw [h0, norm_zero] at this; norm_num at this
        have hu2 : uVec e1 e2 θ' ≠ 0 := fun h0 => by
          have := polytope_norm_uVec horth θ'; rw [h0, norm_zero] at this; norm_num at this
        have hg1 : 0 < (gauge (piW w.1 '' P.carrier) (uVec e1 e2 (l e + φ)))⁻¹ :=
          inv_pos.mpr (P.gauge_piW_pos w hu1)
        have hg2 : 0 < (gauge (piW w.1 '' P.carrier) (uVec e1 e2 θ'))⁻¹ :=
          inv_pos.mpr (P.gauge_piW_pos w hu2)
        have hnorm := congrArg norm hproj_same
        simp only [radialShadowProj, norm_smul, Real.norm_of_nonneg hg1.le,
          Real.norm_of_nonneg hg2.le, polytope_norm_uVec horth, mul_one] at hnorm
        have hu_eq : uVec e1 e2 (l e + φ) = uVec e1 e2 θ' := by
          simp only [radialShadowProj] at hproj_same
          rw [hnorm] at hproj_same
          exact smul_right_injective (Perp w.1) hg2.ne' hproj_same
        have hθ'_eq : θ' = l e + φ :=
          (uVec_eq_of_abs_sub_lt horth (by rw [abs_sub_comm]; exact hdist) hu_eq).symm
        exact mem_biUnion (Finset.mem_univ e) ⟨by linarith [hφ.1], by simp [r]; linarith [hφ.2]⟩
      have hcl : IsClosed (⋃ e ∈ (Finset.univ : Finset (P.shadowEdges w)), Set.Icc (l e) (r e)) :=
        (Finset.univ : Finset (P.shadowEdges w)).finite_toSet.isClosed_biUnion fun _ _ => isClosed_Icc
      have hsub_cl : closure (Set.Ioo θ₀ (θ₀ + 2 * Real.pi)) ⊆
          ⋃ e ∈ (Finset.univ : Finset (P.shadowEdges w)), Set.Icc (l e) (r e) :=
        closure_minimal hcov_ioo hcl
      rw [closure_Ioo (by linarith)] at hsub_cl
      exact hsub_cl hθ
  -- Compute `curveVar` on each interval `[l e, r e]`
  have hvar_edge : ∀ e : P.shadowEdges w,
      curveVar C γ (l e) (r e) = ENNReal.ofReal (gauge C (P.edgeQ e.1 - P.edgeP e.1)) := by
    intro e
    rcases hγ_edge e with ⟨s, hs0, hsΔ, hs_mono, hγ_s, _⟩
    let s' : ℝ → ℝ := fun θ => s (θ - l e)
    have hγ' : ∀ θ ∈ Set.Icc (l e) (r e), γ θ = af e + s' θ • (bf e - af e) := by
      intro θ hθ
      have hφ : θ - l e ∈ Set.Icc 0 (Δf e) := ⟨by linarith [hθ.1], by simp [r] at hθ; linarith [hθ.2]⟩
      have := hγ_s (θ - l e) hφ
      rwa [add_sub_cancel] at this
    have hs'_mono : MonotoneOn s' (Set.Icc (l e) (r e)) := by
      intro θ₁ hθ₁ θ₂ hθ₂ h12
      exact hs_mono ⟨by linarith [hθ₁.1], by simp [r] at hθ₁; linarith [hθ₁.2]⟩
        ⟨by linarith [hθ₂.1], by simp [r] at hθ₂; linarith [hθ₂.2]⟩ (by linarith)
    rw [curveVar_monotone_segment (by simp [r]; linarith [hΔ0 e]) hg_nonneg hg_smul hγ' hs'_mono]
    have hsr : s' (r e) = 1 := by simp [s', r, hsΔ]
    have hsl : s' (l e) = 0 := by simp [s', hs0]
    rw [hsr, hsl, sub_zero, one_mul, hgauge e]
  -- Apply `curveVar_periodic_shift` + `curveVar_tiling`!
  rw [← curveVar_periodic_shift (radialShadowCurve_periodic P.carrier w.1 e1 e2) hvar_add θ₀]
  rw [curveVar_tiling hvar_add Finset.univ.card Finset.univ θ₀ (θ₀ + 2 * Real.pi) rfl
    (by linarith) (fun e _ => ⟨hl_ge e, by simp [r, hΔ0 e], hr_le e⟩) hdisj hcov]
  change ∑ e : P.shadowEdges w, curveVar C γ (l e) (r e) = _
  simp_rw [hvar_edge]
  rw [← ENNReal.ofReal_sum_of_nonneg fun e _ => hg_nonneg _]
  congr 1
  rw [Finset.sum_coe_sort (P.shadowEdges w) (fun e => gauge C (P.edgeQ e - P.edgeP e))]
  simp only [IrredundantPolytope.shadowEdges, Finset.sum_filter]

end

end Hadwiger3D
