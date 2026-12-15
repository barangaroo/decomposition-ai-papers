import Solution.Prelims.Gauge
import Mathlib.Analysis.Convex.Radon

open Set Metric Filter
open scoped ENNReal Topology

namespace Hadwiger3D

noncomputable section

/-! ### Curve variation (Lemma 3.3) -/

/-- Each partition sum is bounded above by `curveVar`. -/
theorem curveVar_sum_le (C : Set R3) (γ : ℝ → R3) {a b : ℝ} {n : ℕ}
    {t : Fin (n + 1) → ℝ} (ht : Monotone t) (htab : ∀ i, t i ∈ Set.Icc a b) :
    ∑ i : Fin n, ENNReal.ofReal (gauge C (γ (t i.succ) - γ (t i.castSucc))) ≤ curveVar C γ a b :=
  le_iSup_of_le n <| le_iSup_of_le t <| le_iSup_of_le ht <| le_iSup_of_le htab le_rfl

/-- Universal property of `curveVar`. -/
theorem curveVar_le_iff (C : Set R3) (γ : ℝ → R3) (a b : ℝ) (M : ℝ≥0∞) :
    curveVar C γ a b ≤ M ↔
      ∀ (n : ℕ) (t : Fin (n + 1) → ℝ), Monotone t → (∀ i, t i ∈ Set.Icc a b) →
        ∑ i : Fin n, ENNReal.ofReal (gauge C (γ (t i.succ) - γ (t i.castSucc))) ≤ M := by
  simp only [curveVar, iSup_le_iff]

/-- Curve variation on a degenerate interval `[a, a]` is zero. -/
theorem curveVar_self (C : Set R3) (γ : ℝ → R3) (a : ℝ) :
    curveVar C γ a a = 0 := by
  apply nonpos_iff_eq_zero.mp
  rw [curveVar_le_iff]
  intro n t _ htaa
  have hzero : ∀ i : Fin n,
      ENNReal.ofReal (gauge C (γ (t i.succ) - γ (t i.castSucc))) = 0 := by
    intro i
    have h1 : t i.succ = a := le_antisymm (htaa i.succ).2 (htaa i.succ).1
    have h2 : t i.castSucc = a := le_antisymm (htaa i.castSucc).2 (htaa i.castSucc).1
    rw [h1, h2, sub_self, gauge_zero, ENNReal.ofReal_zero]
  simp [hzero]

/-- Curve variation is monotone with respect to subintervals. -/
theorem curveVar_mono_subinterval (C : Set R3) (γ : ℝ → R3) {a a' b' b : ℝ}
    (ha : a ≤ a') (hb : b' ≤ b) :
    curveVar C γ a' b' ≤ curveVar C γ a b := by
  rw [curveVar_le_iff]
  intro n t ht htab
  exact curveVar_sum_le C γ ht fun i => ⟨ha.trans (htab i).1, (htab i).2.trans hb⟩

/-- Bundled partition of `[a, b]` for convenient `iSup` manipulation. -/
private structure VarPartition (a b : ℝ) where
  n : ℕ
  t : Fin (n + 1) → ℝ
  mono : Monotone t
  mem : ∀ i, t i ∈ Set.Icc a b

private noncomputable def VarPartition.sum (C : Set R3) (γ : ℝ → R3) {a b : ℝ}
    (p : VarPartition a b) : ℝ≥0∞ :=
  ∑ i : Fin p.n, ENNReal.ofReal (gauge C (γ (p.t i.succ) - γ (p.t i.castSucc)))

private lemma curveVar_eq_iSup_partition (C : Set R3) (γ : ℝ → R3) (a b : ℝ) :
    curveVar C γ a b = ⨆ p : VarPartition a b, p.sum C γ := by
  apply le_antisymm
  · rw [curveVar_le_iff]
    intro n t ht htab
    exact le_iSup (fun p : VarPartition a b => p.sum C γ) ⟨n, t, ht, htab⟩
  · exact iSup_le fun p => curveVar_sum_le C γ p.mono p.mem

/-- Lemma 3.3 (additivity): For `a ≤ b ≤ c`, `curveVar C γ a c = curveVar C γ a b + curveVar C γ b c`. -/
theorem curveVar_add {C : Set R3} (hC : IsConvexBody C) (h0 : (0 : R3) ∈ interior C)
    (γ : ℝ → R3) {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    curveVar C γ a c = curveVar C γ a b + curveVar C γ b c := by
  apply le_antisymm
  · rw [curveVar_le_iff]
    intro n t ht htac
    let tL : Fin (n + 1) → ℝ := fun i => min (t i) b
    let tR : Fin (n + 1) → ℝ := fun i => max (t i) b
    have htL_mono : Monotone tL := fun i j hij => min_le_min_right b (ht hij)
    have htR_mono : Monotone tR := fun i j hij => max_le_max_right b (ht hij)
    have htL_mem : ∀ i, tL i ∈ Set.Icc a b := fun i => ⟨le_min (htac i).1 hab, min_le_right _ _⟩
    have htR_mem : ∀ i, tR i ∈ Set.Icc b c := fun i => ⟨le_max_right _ _, max_le (htac i).2 hbc⟩
    have hterm : ∀ i : Fin n,
        ENNReal.ofReal (gauge C (γ (t i.succ) - γ (t i.castSucc))) ≤
          ENNReal.ofReal (gauge C (γ (tL i.succ) - γ (tL i.castSucc))) +
          ENNReal.ofReal (gauge C (γ (tR i.succ) - γ (tR i.castSucc))) := by
      intro i
      rw [← ENNReal.ofReal_add (gauge_nonneg _) (gauge_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      set x : ℝ := t i.castSucc
      set y : ℝ := t i.succ
      have hxy : x ≤ y := ht (Fin.castSucc_le_succ i)
      change gauge C (γ y - γ x) ≤
        gauge C (γ (min y b) - γ (min x b)) + gauge C (γ (max y b) - γ (max x b))
      by_cases hyb : y ≤ b
      · have hxb : x ≤ b := hxy.trans hyb
        rw [min_eq_left hyb, min_eq_left hxb, max_eq_right hyb, max_eq_right hxb,
          sub_self, gauge_zero, add_zero]
      · push Not at hyb
        by_cases hbx : b ≤ x
        · rw [min_eq_right hyb.le, min_eq_right hbx, max_eq_left hyb.le, max_eq_left hbx,
            sub_self, gauge_zero, zero_add]
        · push Not at hbx
          rw [min_eq_right hyb.le, min_eq_left hbx.le, max_eq_left hyb.le, max_eq_right hbx.le]
          have hsplit : γ y - γ x = (γ b - γ x) + (γ y - γ b) := by abel
          rw [hsplit]
          exact convexBody_gauge_add_le hC h0 (γ b - γ x) (γ y - γ b)
    calc ∑ i : Fin n, ENNReal.ofReal (gauge C (γ (t i.succ) - γ (t i.castSucc)))
        ≤ ∑ i : Fin n, (ENNReal.ofReal (gauge C (γ (tL i.succ) - γ (tL i.castSucc))) +
            ENNReal.ofReal (gauge C (γ (tR i.succ) - γ (tR i.castSucc)))) :=
          Finset.sum_le_sum fun i _ => hterm i
      _ = (∑ i : Fin n, ENNReal.ofReal (gauge C (γ (tL i.succ) - γ (tL i.castSucc)))) +
          (∑ i : Fin n, ENNReal.ofReal (gauge C (γ (tR i.succ) - γ (tR i.castSucc)))) :=
          Finset.sum_add_distrib
      _ ≤ curveVar C γ a b + curveVar C γ b c :=
          add_le_add (curveVar_sum_le C γ htL_mono htL_mem) (curveVar_sum_le C γ htR_mono htR_mem)
  · rw [curveVar_eq_iSup_partition C γ a b, curveVar_eq_iSup_partition C γ b c]
    have : Nonempty (VarPartition a b) := ⟨⟨0, fun _ => a, monotone_const, fun _ => ⟨le_rfl, hab⟩⟩⟩
    have : Nonempty (VarPartition b c) := ⟨⟨0, fun _ => b, monotone_const, fun _ => ⟨le_rfl, hbc⟩⟩⟩
    rw [ENNReal.iSup_add]
    refine iSup_le fun p₁ => ?_
    rw [ENNReal.add_iSup]
    refine iSup_le fun p₂ => ?_
    let N : ℕ := (p₁.n + 1) + p₂.n
    let t : Fin (N + 1) → ℝ := fun i =>
      if h : i.val ≤ p₁.n then p₁.t ⟨i.val, by omega⟩
      else p₂.t ⟨i.val - (p₁.n + 1), by omega⟩
    have ht_mono : Monotone t := by
      intro i j hij
      dsimp only [t]
      split_ifs with hi hj hj
      · exact p₁.mono (show (⟨i.val, _⟩ : Fin (p₁.n + 1)) ≤ ⟨j.val, _⟩ from hij)
      · exact (p₁.mem _).2.trans (p₂.mem _).1
      · omega
      · exact p₂.mono (show (⟨i.val - (p₁.n + 1), _⟩ : Fin (p₂.n + 1)) ≤ ⟨j.val - (p₁.n + 1), _⟩ from
          Nat.sub_le_sub_right hij _)
    have ht_mem : ∀ i, t i ∈ Set.Icc a c := by
      intro i
      dsimp only [t]
      split_ifs with hi
      · exact ⟨(p₁.mem _).1, (p₁.mem _).2.trans hbc⟩
      · exact ⟨hab.trans (p₂.mem _).1, (p₂.mem _).2⟩
    have hsum_le : p₁.sum C γ + p₂.sum C γ ≤
        ∑ i : Fin N, ENNReal.ofReal (gauge C (γ (t i.succ) - γ (t i.castSucc))) := by
      let f : Fin ((p₁.n + 1) + p₂.n) → ℝ≥0∞ := fun i =>
        ENNReal.ofReal (gauge C (γ (t i.succ) - γ (t i.castSucc)))
      change p₁.sum C γ + p₂.sum C γ ≤ ∑ i : Fin ((p₁.n + 1) + p₂.n), f i
      rw [Fin.sum_univ_add, Fin.sum_univ_castSucc]
      have hleft : ∑ i : Fin p₁.n, f (Fin.castAdd p₂.n i.castSucc) = p₁.sum C γ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have h1 : (Fin.castAdd p₂.n i.castSucc).succ.val ≤ p₁.n := by
          simp only [Fin.val_succ, Fin.val_castAdd, Fin.val_castSucc]; omega
        have h2 : (Fin.castAdd p₂.n i.castSucc).castSucc.val ≤ p₁.n := by
          simp only [Fin.val_castSucc, Fin.val_castAdd]; omega
        simp only [f, t, h1, h2, ↓reduceDIte]
        rfl
      have hright : ∑ j : Fin p₂.n, f (Fin.natAdd (p₁.n + 1) j) = p₂.sum C γ := by
        refine Finset.sum_congr rfl fun j _ => ?_
        have h1 : ¬ ((Fin.natAdd (p₁.n + 1) j).succ.val ≤ p₁.n) := by
          simp only [Fin.val_succ, Fin.val_natAdd]; omega
        have h2 : ¬ ((Fin.natAdd (p₁.n + 1) j).castSucc.val ≤ p₁.n) := by
          simp only [Fin.val_castSucc, Fin.val_natAdd]; omega
        simp only [f, t, h1, h2, ↓reduceDIte]
        have hs1 : (⟨(Fin.natAdd (p₁.n + 1) j).succ.val - (p₁.n + 1), by omega⟩ : Fin (p₂.n + 1)) =
            j.succ := by
          ext; simp only [Fin.val_succ, Fin.val_natAdd]; omega
        have hs2 : (⟨(Fin.natAdd (p₁.n + 1) j).castSucc.val - (p₁.n + 1), by omega⟩ : Fin (p₂.n + 1)) =
            j.castSucc := by
          ext; simp only [Fin.val_castSucc, Fin.val_natAdd]; omega
        rw [hs1, hs2]
      rw [hleft, hright]
      calc p₁.sum C γ + p₂.sum C γ
          = (p₁.sum C γ + 0) + p₂.sum C γ := by rw [add_zero]
        _ ≤ (p₁.sum C γ + f (Fin.castAdd p₂.n (Fin.last p₁.n))) + p₂.sum C γ :=
          add_le_add (add_le_add le_rfl bot_le) le_rfl
    exact hsum_le.trans (curveVar_sum_le C γ ht_mono ht_mem)

/-- Helper: right-continuity of curve variation at `t₀ ∈ [a, b]`. -/
private lemma curveVar_right_cont {C : Set R3} (hC : IsConvexBody C) (h0 : (0 : R3) ∈ interior C)
    {γ : ℝ → R3} {a b : ℝ} (hγ : ContinuousOn γ (Set.Icc a b))
    (hfin : curveVar C γ a b < ⊤) {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc a b)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ t ∈ Set.Icc a b, t₀ ≤ t → t < t₀ + δ →
      (curveVar C γ a t).toReal - (curveVar C γ a t₀).toReal < ε := by
  have hfin_rb : curveVar C γ t₀ b < ⊤ :=
    (curveVar_mono_subinterval C γ ht₀.1 le_rfl).trans_lt hfin
  let L : ℝ := (curveVar C γ t₀ b).toReal
  have hL_eq : ENNReal.ofReal L = curveVar C γ t₀ b := ENNReal.ofReal_toReal hfin_rb.ne
  by_cases hL : L ≤ ε / 2
  · refine ⟨1, zero_lt_one, fun t ht ht₀t _ => ?_⟩
    have hadd1 := curveVar_add hC h0 γ ht₀.1 ht₀t
    have hfin_t : curveVar C γ a t ≠ ⊤ :=
      ((curveVar_mono_subinterval C γ le_rfl ht.2).trans_lt hfin).ne
    have hfin_t₀ : curveVar C γ a t₀ ≠ ⊤ :=
      ((curveVar_mono_subinterval C γ le_rfl ht₀.2).trans_lt hfin).ne
    have hfin_mid : curveVar C γ t₀ t ≠ ⊤ :=
      ((curveVar_mono_subinterval C γ ht₀.1 ht.2).trans_lt hfin).ne
    have hdiff : (curveVar C γ a t).toReal - (curveVar C γ a t₀).toReal =
        (curveVar C γ t₀ t).toReal := by
      rw [hadd1, ENNReal.toReal_add hfin_t₀ hfin_mid]
      ring
    rw [hdiff]
    have hle : (curveVar C γ t₀ t).toReal ≤ L :=
      ENNReal.toReal_mono hfin_rb.ne (curveVar_mono_subinterval C γ le_rfl ht.2)
    linarith
  · push Not at hL
    have hlt : ENNReal.ofReal (L - ε / 2) < curveVar C γ t₀ b := by
      rw [← hL_eq]
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
    have hex : ∃ (n : ℕ) (τ : Fin (n + 1) → ℝ) (_ : Monotone τ) (_ : ∀ i, τ i ∈ Set.Icc t₀ b),
        ENNReal.ofReal (L - ε / 2) <
          ∑ i : Fin n, ENNReal.ofReal (gauge C (γ (τ i.succ) - γ (τ i.castSucc))) := by
      by_contra hno
      push Not at hno
      have : curveVar C γ t₀ b ≤ ENNReal.ofReal (L - ε / 2) :=
        (curveVar_le_iff C γ t₀ b _).mpr hno
      exact hlt.not_ge this
    obtain ⟨n, τ, hτ_mono, hτ_mem, hτ_gt⟩ := hex
    have hgt_real : L - ε / 2 < ∑ i : Fin n, gauge C (γ (τ i.succ) - γ (τ i.castSucc)) := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => gauge_nonneg _)] at hτ_gt
      have hpos_sum : 0 < ∑ i : Fin n, gauge C (γ (τ i.succ) - γ (τ i.castSucc)) := by
        by_contra hle
        push Not at hle
        rw [ENNReal.ofReal_eq_zero.mpr hle] at hτ_gt
        exact not_lt_of_ge bot_le hτ_gt
      exact (ENNReal.ofReal_lt_ofReal_iff hpos_sum).mp hτ_gt
    have hex_gt : ∃ i : Fin (n + 1), t₀ < τ i := by
      by_contra hall
      push Not at hall
      have hzero : ∑ i : Fin n, gauge C (γ (τ i.succ) - γ (τ i.castSucc)) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        have h1 : τ i.succ = t₀ := le_antisymm (hall i.succ) (hτ_mem i.succ).1
        have h2 : τ i.castSucc = t₀ := le_antisymm (hall i.castSucc) (hτ_mem i.castSucc).1
        rw [h1, h2, sub_self, gauge_zero]
      linarith
    classical
    let S_gt : Finset (Fin (n + 1)) := Finset.univ.filter fun i => t₀ < τ i
    have hS_ne : S_gt.Nonempty := by
      obtain ⟨i, hi⟩ := hex_gt
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    let j : Fin (n + 1) := S_gt.min' hS_ne
    have hj_gt : t₀ < τ j := (Finset.mem_filter.mp (Finset.min'_mem S_gt hS_ne)).2
    have hj_min : ∀ i : Fin (n + 1), t₀ < τ i → j ≤ i := fun i hi =>
      Finset.min'_le S_gt i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
    have hcont_g : ContinuousOn (fun t => gauge C (γ t - γ t₀)) (Set.Icc a b) :=
      (convexBody_gauge_continuous hC h0).comp_continuousOn (hγ.sub continuousOn_const)
    have hcont_at := Metric.continuousOn_iff.mp hcont_g t₀ ht₀ (ε / 2) (half_pos hε)
    obtain ⟨δ₁, hδ₁, hδ₁_bound⟩ := hcont_at
    let δ : ℝ := min δ₁ (τ j - t₀)
    have hδ_pos : 0 < δ := lt_min hδ₁ (sub_pos.mpr hj_gt)
    refine ⟨δ, hδ_pos, fun t ht ht₀t ht_lt => ?_⟩
    have ht_lt_τj : t < τ j := by
      have : δ ≤ τ j - t₀ := min_le_right _ _
      linarith
    have hg_small : gauge C (γ t - γ t₀) < ε / 2 := by
      have hdist : dist t t₀ < δ₁ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht₀t)]
        exact lt_of_lt_of_le (by linarith) (min_le_left _ _)
      have hbnd := hδ₁_bound t ht hdist
      rw [sub_self, gauge_zero, Real.dist_eq, sub_zero, abs_of_nonneg (gauge_nonneg _)] at hbnd
      exact hbnd
    let τ' : Fin (n + 1) → ℝ := fun i => max t (τ i)
    have hτ'_mono : Monotone τ' := fun i₁ i₂ h => max_le_max_left t (hτ_mono h)
    have hτ'_mem : ∀ i, τ' i ∈ Set.Icc t b := fun i => ⟨le_max_left _ _, max_le ht.2 (hτ_mem i).2⟩
    have hsum_cmp : ∑ i : Fin n, gauge C (γ (τ i.succ) - γ (τ i.castSucc)) ≤
        (∑ i : Fin n, gauge C (γ (τ' i.succ) - γ (τ' i.castSucc))) + gauge C (γ t - γ t₀) := by
      have hterm_le : ∀ i : Fin n,
          gauge C (γ (τ i.succ) - γ (τ i.castSucc)) ≤
            gauge C (γ (τ' i.succ) - γ (τ' i.castSucc)) +
              if i.succ = j then gauge C (γ t - γ t₀) else 0 := by
        intro i
        by_cases h1 : t₀ < τ i.castSucc
        · have hj1 : j ≤ i.castSucc := hj_min i.castSucc h1
          have h1' : t ≤ τ i.castSucc := ht_lt_τj.le.trans (hτ_mono hj1)
          have h2' : t ≤ τ i.succ := h1'.trans (hτ_mono (Fin.castSucc_le_succ i))
          have hne : i.succ ≠ j := by
            intro heq
            have : i.succ.val ≤ i.castSucc.val := heq.symm ▸ hj1
            simp only [Fin.val_succ, Fin.val_castSucc] at this
            omega
          simp only [τ', max_eq_right h1', max_eq_right h2', hne, ↓reduceIte, add_zero, le_rfl]
        · push Not at h1
          have hτ_cast : τ i.castSucc = t₀ := le_antisymm h1 (hτ_mem i.castSucc).1
          by_cases h2 : t₀ < τ i.succ
          · have hj2 : j ≤ i.succ := hj_min i.succ h2
            have heq : i.succ = j := by
              by_contra hne
              have hj_lt : j < i.succ := lt_of_le_of_ne hj2 (Ne.symm hne)
              have hj_le_cast : j ≤ i.castSucc := by
                change j.val ≤ i.val
                have : j.val < i.val + 1 := hj_lt
                omega
              have : t₀ < τ i.castSucc := lt_of_lt_of_le hj_gt (hτ_mono hj_le_cast)
              linarith
            simp only [τ', hτ_cast, max_eq_left ht₀t, heq, max_eq_right ht_lt_τj.le, ↓reduceIte]
            have hsplit : γ (τ j) - γ t₀ = (γ (τ j) - γ t) + (γ t - γ t₀) := by abel
            rw [hsplit]
            exact convexBody_gauge_add_le hC h0 _ _
          · push Not at h2
            have hτ_succ : τ i.succ = t₀ := le_antisymm h2 (hτ_mem i.succ).1
            simp only [τ', hτ_cast, hτ_succ, sub_self, gauge_zero, max_eq_left ht₀t, zero_add]
            split_ifs
            · exact gauge_nonneg _
            · exact le_rfl
      calc ∑ i : Fin n, gauge C (γ (τ i.succ) - γ (τ i.castSucc))
          ≤ ∑ i : Fin n, (gauge C (γ (τ' i.succ) - γ (τ' i.castSucc)) +
              if i.succ = j then gauge C (γ t - γ t₀) else 0) :=
            Finset.sum_le_sum fun i _ => hterm_le i
        _ = (∑ i : Fin n, gauge C (γ (τ' i.succ) - γ (τ' i.castSucc))) +
            ∑ i : Fin n, (if i.succ = j then gauge C (γ t - γ t₀) else 0) :=
            Finset.sum_add_distrib
        _ ≤ (∑ i : Fin n, gauge C (γ (τ' i.succ) - γ (τ' i.castSucc))) + gauge C (γ t - γ t₀) := by
            apply add_le_add le_rfl
            by_cases hj0 : j.val = 0
            · have hnone : ∀ i : Fin n, i.succ ≠ j := fun i heq => by
                have := congrArg Fin.val heq; simp [hj0] at this
              simp [hnone, gauge_nonneg]
            · let i₀ : Fin n := ⟨j.val - 1, by omega⟩
              have hi₀ : i₀.succ = j := by ext; simp [i₀]; omega
              rw [Finset.sum_eq_single i₀]
              · simp [hi₀]
              · intro i _ hine
                have hne : i.succ ≠ j := fun heq => hine (Fin.succ_injective n (heq.trans hi₀.symm))
                simp [hne]
              · intro hmem; exact (hmem (Finset.mem_univ i₀)).elim
    have hfin_tb : curveVar C γ t b ≠ ⊤ :=
      ((curveVar_mono_subinterval C γ ht.1 le_rfl).trans_lt hfin).ne
    have hτ'_le : ∑ i : Fin n, gauge C (γ (τ' i.succ) - γ (τ' i.castSucc)) ≤
        (curveVar C γ t b).toReal := by
      have h1 := curveVar_sum_le C γ hτ'_mono hτ'_mem
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => gauge_nonneg _)] at h1
      exact (ENNReal.ofReal_le_iff_le_toReal hfin_tb).mp h1
    have hadd_at := curveVar_add hC h0 γ ht₀.1 ht₀t
    have hadd_tb := curveVar_add hC h0 γ ht₀t ht.2
    have hfin_t₀ : curveVar C γ a t₀ ≠ ⊤ :=
      ((curveVar_mono_subinterval C γ le_rfl ht₀.2).trans_lt hfin).ne
    have hfin_mid : curveVar C γ t₀ t ≠ ⊤ :=
      ((curveVar_mono_subinterval C γ ht₀.1 ht.2).trans_lt hfin).ne
    have hdiff1 : (curveVar C γ a t).toReal - (curveVar C γ a t₀).toReal =
        (curveVar C γ t₀ t).toReal := by
      rw [hadd_at, ENNReal.toReal_add hfin_t₀ hfin_mid]
      ring
    have hdiff2 : L = (curveVar C γ t₀ t).toReal + (curveVar C γ t b).toReal := by
      dsimp only [L]
      rw [hadd_tb, ENNReal.toReal_add hfin_mid hfin_tb]
    linarith

/-- Helper: left-continuity of curve variation at `t₀ ∈ [a, b]`. -/
private lemma curveVar_left_cont {C : Set R3} (hC : IsConvexBody C) (h0 : (0 : R3) ∈ interior C)
    {γ : ℝ → R3} {a b : ℝ} (hγ : ContinuousOn γ (Set.Icc a b))
    (hfin : curveVar C γ a b < ⊤) {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc a b)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ t ∈ Set.Icc a b, t ≤ t₀ → t₀ - δ < t →
      (curveVar C γ a t₀).toReal - (curveVar C γ a t).toReal < ε := by
  have hfin_lt : curveVar C γ a t₀ < ⊤ :=
    (curveVar_mono_subinterval C γ le_rfl ht₀.2).trans_lt hfin
  let L : ℝ := (curveVar C γ a t₀).toReal
  have hL_eq : ENNReal.ofReal L = curveVar C γ a t₀ := ENNReal.ofReal_toReal hfin_lt.ne
  by_cases hL : L ≤ ε / 2
  · refine ⟨1, zero_lt_one, fun t ht _ _ => ?_⟩
    have hnonneg : 0 ≤ (curveVar C γ a t).toReal := ENNReal.toReal_nonneg
    linarith
  · push Not at hL
    have hlt : ENNReal.ofReal (L - ε / 2) < curveVar C γ a t₀ := by
      rw [← hL_eq]
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
    have hex : ∃ (n : ℕ) (τ : Fin (n + 1) → ℝ) (_ : Monotone τ) (_ : ∀ i, τ i ∈ Set.Icc a t₀),
        ENNReal.ofReal (L - ε / 2) <
          ∑ i : Fin n, ENNReal.ofReal (gauge C (γ (τ i.succ) - γ (τ i.castSucc))) := by
      by_contra hno
      push Not at hno
      have : curveVar C γ a t₀ ≤ ENNReal.ofReal (L - ε / 2) :=
        (curveVar_le_iff C γ a t₀ _).mpr hno
      exact hlt.not_ge this
    obtain ⟨n, τ, hτ_mono, hτ_mem, hτ_gt⟩ := hex
    have hgt_real : L - ε / 2 < ∑ i : Fin n, gauge C (γ (τ i.succ) - γ (τ i.castSucc)) := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => gauge_nonneg _)] at hτ_gt
      have hpos_sum : 0 < ∑ i : Fin n, gauge C (γ (τ i.succ) - γ (τ i.castSucc)) := by
        by_contra hle
        push Not at hle
        rw [ENNReal.ofReal_eq_zero.mpr hle] at hτ_gt
        exact not_lt_of_ge bot_le hτ_gt
      exact (ENNReal.ofReal_lt_ofReal_iff hpos_sum).mp hτ_gt
    have hex_lt : ∃ i : Fin (n + 1), τ i < t₀ := by
      by_contra hall
      push Not at hall
      have hzero : ∑ i : Fin n, gauge C (γ (τ i.succ) - γ (τ i.castSucc)) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        have h1 : τ i.succ = t₀ := le_antisymm (hτ_mem i.succ).2 (hall i.succ)
        have h2 : τ i.castSucc = t₀ := le_antisymm (hτ_mem i.castSucc).2 (hall i.castSucc)
        rw [h1, h2, sub_self, gauge_zero]
      linarith
    classical
    let S_lt : Finset (Fin (n + 1)) := Finset.univ.filter fun i => τ i < t₀
    have hS_ne : S_lt.Nonempty := by
      obtain ⟨i, hi⟩ := hex_lt
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    let j : Fin (n + 1) := S_lt.max' hS_ne
    have hj_lt : τ j < t₀ := (Finset.mem_filter.mp (Finset.max'_mem S_lt hS_ne)).2
    have hj_max : ∀ i : Fin (n + 1), τ i < t₀ → i ≤ j := fun i hi =>
      Finset.le_max' S_lt i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
    have hcont_g : ContinuousOn (fun t => gauge C (γ t₀ - γ t)) (Set.Icc a b) :=
      (convexBody_gauge_continuous hC h0).comp_continuousOn (continuousOn_const.sub hγ)
    have hcont_at := Metric.continuousOn_iff.mp hcont_g t₀ ht₀ (ε / 2) (half_pos hε)
    obtain ⟨δ₁, hδ₁, hδ₁_bound⟩ := hcont_at
    let δ : ℝ := min δ₁ (t₀ - τ j)
    have hδ_pos : 0 < δ := lt_min hδ₁ (sub_pos.mpr hj_lt)
    refine ⟨δ, hδ_pos, fun t ht htt₀ ht_gt => ?_⟩
    have hτj_lt_t : τ j < t := by
      have : δ ≤ t₀ - τ j := min_le_right _ _
      linarith
    have hg_small : gauge C (γ t₀ - γ t) < ε / 2 := by
      have hdist : dist t t₀ < δ₁ := by
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr htt₀)]
        exact lt_of_lt_of_le (by linarith) (min_le_left _ _)
      have hbnd := hδ₁_bound t ht hdist
      rw [sub_self, gauge_zero, Real.dist_eq, sub_zero, abs_of_nonneg (gauge_nonneg _)] at hbnd
      exact hbnd
    let τ' : Fin (n + 1) → ℝ := fun i => min t (τ i)
    have hτ'_mono : Monotone τ' := fun i₁ i₂ h => min_le_min_left t (hτ_mono h)
    have hτ'_mem : ∀ i, τ' i ∈ Set.Icc a t := fun i => ⟨le_min ht.1 (hτ_mem i).1, min_le_left _ _⟩
    have hsum_cmp : ∑ i : Fin n, gauge C (γ (τ i.succ) - γ (τ i.castSucc)) ≤
        (∑ i : Fin n, gauge C (γ (τ' i.succ) - γ (τ' i.castSucc))) + gauge C (γ t₀ - γ t) := by
      have hterm_le : ∀ i : Fin n,
          gauge C (γ (τ i.succ) - γ (τ i.castSucc)) ≤
            gauge C (γ (τ' i.succ) - γ (τ' i.castSucc)) +
              if i.castSucc = j then gauge C (γ t₀ - γ t) else 0 := by
        intro i
        by_cases h2 : τ i.succ < t₀
        · have hj2 : i.succ ≤ j := hj_max i.succ h2
          have h2' : τ i.succ ≤ t := (hτ_mono hj2).trans hτj_lt_t.le
          have h1' : τ i.castSucc ≤ t := (hτ_mono (Fin.castSucc_le_succ i)).trans h2'
          have hne : i.castSucc ≠ j := by
            intro heq
            have : i.succ.val ≤ i.castSucc.val := heq ▸ hj2
            simp only [Fin.val_succ, Fin.val_castSucc] at this
            omega
          simp only [τ', min_eq_right h1', min_eq_right h2', hne, ↓reduceIte, add_zero, le_rfl]
        · push Not at h2
          have hτ_succ : τ i.succ = t₀ := le_antisymm (hτ_mem i.succ).2 h2
          by_cases h1 : τ i.castSucc < t₀
          · have hj1 : i.castSucc ≤ j := hj_max i.castSucc h1
            have heq : i.castSucc = j := by
              by_contra hne
              have hcast_lt : i.castSucc < j := lt_of_le_of_ne hj1 hne
              have hsucc_le : i.succ ≤ j := by
                change i.val + 1 ≤ j.val
                have : i.val < j.val := hcast_lt
                omega
              have : τ i.succ < t₀ := lt_of_le_of_lt (hτ_mono hsucc_le) hj_lt
              linarith
            simp only [τ', hτ_succ, min_eq_left htt₀, heq, min_eq_right hτj_lt_t.le, ↓reduceIte]
            have hsplit : γ t₀ - γ (τ j) = (γ t - γ (τ j)) + (γ t₀ - γ t) := by abel
            rw [hsplit]
            exact convexBody_gauge_add_le hC h0 _ _
          · push Not at h1
            have hτ_cast : τ i.castSucc = t₀ := le_antisymm (hτ_mem i.castSucc).2 h1
            simp only [τ', hτ_cast, hτ_succ, sub_self, gauge_zero, min_eq_left htt₀, zero_add]
            split_ifs
            · exact gauge_nonneg _
            · exact le_rfl
      calc ∑ i : Fin n, gauge C (γ (τ i.succ) - γ (τ i.castSucc))
          ≤ ∑ i : Fin n, (gauge C (γ (τ' i.succ) - γ (τ' i.castSucc)) +
              if i.castSucc = j then gauge C (γ t₀ - γ t) else 0) :=
            Finset.sum_le_sum fun i _ => hterm_le i
        _ = (∑ i : Fin n, gauge C (γ (τ' i.succ) - γ (τ' i.castSucc))) +
            ∑ i : Fin n, (if i.castSucc = j then gauge C (γ t₀ - γ t) else 0) :=
            Finset.sum_add_distrib
        _ ≤ (∑ i : Fin n, gauge C (γ (τ' i.succ) - γ (τ' i.castSucc))) + gauge C (γ t₀ - γ t) := by
            apply add_le_add le_rfl
            by_cases hjn : j.val < n
            · let i₀ : Fin n := ⟨j.val, hjn⟩
              have hi₀ : i₀.castSucc = j := by ext; rfl
              rw [Finset.sum_eq_single i₀]
              · simp [hi₀]
              · intro i _ hine
                have hne : i.castSucc ≠ j := fun heq =>
                  hine (Fin.castSucc_injective n (heq.trans hi₀.symm))
                simp [hne]
              · intro hmem; exact (hmem (Finset.mem_univ i₀)).elim
            · have hnone : ∀ i : Fin n, i.castSucc ≠ j := fun i heq => by
                have := congrArg Fin.val heq; simp at this; omega
              simp [hnone, gauge_nonneg]
    have hfin_at : curveVar C γ a t ≠ ⊤ :=
      ((curveVar_mono_subinterval C γ le_rfl ht.2).trans_lt hfin).ne
    have hτ'_le : ∑ i : Fin n, gauge C (γ (τ' i.succ) - γ (τ' i.castSucc)) ≤
        (curveVar C γ a t).toReal := by
      have h1 := curveVar_sum_le C γ hτ'_mono hτ'_mem
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => gauge_nonneg _)] at h1
      exact (ENNReal.ofReal_le_iff_le_toReal hfin_at).mp h1
    linarith

/-- Lemma 3.3 (continuity & monotonicity): If `γ` is continuous on `[a, b]` and has finite
`C`-variation on `[a, b]`, then `θ ↦ (curveVar C γ a θ).toReal` is continuous and monotone
on `[a, b]`. -/
theorem curveVar_continuousOn {C : Set R3} (hC : IsConvexBody C) (h0 : (0 : R3) ∈ interior C)
    {γ : ℝ → R3} {a b : ℝ} (hγ : ContinuousOn γ (Set.Icc a b))
    (hfin : curveVar C γ a b < ⊤) :
    ContinuousOn (fun θ => (curveVar C γ a θ).toReal) (Set.Icc a b) ∧
      MonotoneOn (fun θ => (curveVar C γ a θ).toReal) (Set.Icc a b) := by
  have hmono : MonotoneOn (fun θ => (curveVar C γ a θ).toReal) (Set.Icc a b) := by
    intro θ₁ hθ₁ θ₂ hθ₂ hle
    have hfin2 : curveVar C γ a θ₂ ≠ ⊤ :=
      ((curveVar_mono_subinterval C γ le_rfl hθ₂.2).trans_lt hfin).ne
    exact ENNReal.toReal_mono hfin2 (curveVar_mono_subinterval C γ le_rfl hle)
  refine ⟨?_, hmono⟩
  rw [Metric.continuousOn_iff]
  intro t₀ ht₀ ε hε
  obtain ⟨δR, hδR, hR⟩ := curveVar_right_cont hC h0 hγ hfin ht₀ hε
  obtain ⟨δL, hδL, hL⟩ := curveVar_left_cont hC h0 hγ hfin ht₀ hε
  refine ⟨min δR δL, lt_min hδR hδL, fun t ht hdist => ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  rcases le_total t₀ t with hle | hle
  · have ht_lt : t < t₀ + δR := by
      rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hdist
      have : min δR δL ≤ δR := min_le_left _ _
      linarith
    rw [abs_of_nonneg (sub_nonneg.mpr (hmono ht₀ ht hle))]
    exact hR t ht hle ht_lt
  · have ht_gt : t₀ - δL < t := by
      rw [abs_of_nonpos (sub_nonpos.mpr hle)] at hdist
      have : min δR δL ≤ δL := min_le_right _ _
      linarith
    rw [abs_of_nonpos (sub_nonpos.mpr (hmono ht ht₀ hle)), neg_sub]
    exact hL t ht hle ht_gt

/-- Lemma 3.3 (lower semicontinuity): Pointwise convergence of curves on `[a, b]` implies
`curveVar C γ₀ a b ≤ liminf_k curveVar C (γ k) a b`. -/
theorem curveVar_le_liminf {C : Set R3} (hC : IsConvexBody C) (h0 : (0 : R3) ∈ interior C)
    {γ : ℕ → ℝ → R3} {γ₀ : ℝ → R3} {a b : ℝ}
    (hconv : ∀ θ ∈ Set.Icc a b, Tendsto (fun k => γ k θ) atTop (𝓝 (γ₀ θ))) :
    curveVar C γ₀ a b ≤ Filter.liminf (fun k => curveVar C (γ k) a b) atTop := by
  rw [curveVar_le_iff]
  intro n t ht htab
  let S : ℕ → ℝ≥0∞ := fun k =>
    ∑ i : Fin n, ENNReal.ofReal (gauge C (γ k (t i.succ) - γ k (t i.castSucc)))
  let S₀ : ℝ≥0∞ :=
    ∑ i : Fin n, ENNReal.ofReal (gauge C (γ₀ (t i.succ) - γ₀ (t i.castSucc)))
  have hS_tendsto : Tendsto S atTop (𝓝 S₀) := by
    refine tendsto_finsetSum _ fun i _ => ?_
    have hdiff : Tendsto (fun k => γ k (t i.succ) - γ k (t i.castSucc)) atTop
        (𝓝 (γ₀ (t i.succ) - γ₀ (t i.castSucc))) :=
      (hconv _ (htab i.succ)).sub (hconv _ (htab i.castSucc))
    have hgauge : Tendsto (fun k => gauge C (γ k (t i.succ) - γ k (t i.castSucc))) atTop
        (𝓝 (gauge C (γ₀ (t i.succ) - γ₀ (t i.castSucc)))) :=
      (convexBody_gauge_continuous hC h0).continuousAt.tendsto.comp hdiff
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hgauge
  calc S₀ = Filter.liminf S atTop := hS_tendsto.liminf_eq.symm
    _ ≤ Filter.liminf (fun k => curveVar C (γ k) a b) atTop :=
      Filter.liminf_le_liminf (Eventually.of_forall fun k => curveVar_sum_le C (γ k) ht htab)

/-! ### Covering and illuminating short curves (Lemma 3.4) -/

/-- Lemma 3.4 (homothet covering): A curve `γ` on `[a, b]` (`a < b`) with halved-difference
variation `< 2` is contained in a single smaller positive homothet `λ₀ • K + v` (`λ₀ ∈ (0, 1)`). -/
theorem exists_homothet_covering_short_curve {K : Set R3} (hK : IsConvexBody K)
    (h0 : (0 : R3) ∈ interior K) {γ : ℝ → R3} {a b : ℝ} (hab : a < b)
    (hlen : curveVar (halvedDiff K) γ a b < 2) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∃ v : R3, ∀ θ ∈ Set.Icc a b, ∃ q ∈ K, γ θ = r • q + v := by
  set S : Set R3 := halvedDiff K
  have hS : IsConvexBody S := halvedDiff_isConvexBody hK
  have hS0 : (0 : R3) ∈ interior S := zero_mem_interior_halvedDiff hK
  have hfin : curveVar S γ a b ≠ ⊤ := ne_top_of_lt (hlen.trans (by norm_num : (2 : ℝ≥0∞) < ⊤))
  let L : ℝ := (curveVar S γ a b).toReal
  have hL_eq : ENNReal.ofReal L = curveVar S γ a b := ENNReal.ofReal_toReal hfin
  have hL_lt2 : L < 2 := by
    have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
    rw [← hL_eq, h2] at hlen
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mp hlen
  let lam : ℝ := max (L / 2) (1 / 2)
  have hlam_pos : 0 < lam := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hlam_lt1 : lam < 1 := max_lt (by linarith) (by norm_num)
  have hL_le : L ≤ 2 * lam := by
    have : L / 2 ≤ lam := le_max_left _ _
    linarith
  let F : Set.Icc a b → Set R3 := fun θ => (fun x => γ θ.1 - lam • x) '' K
  have hF_convex : ∀ θ : Set.Icc a b, Convex ℝ (F θ) := by
    intro θ
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ α β hα hβ hαβ
    refine ⟨α • x + β • y, hK.convex hx hy hα hβ hαβ, ?_⟩
    dsimp only
    rw [smul_sub, smul_sub, smul_add, smul_comm lam α, smul_comm lam β]
    have hadd : α • γ θ.1 + β • γ θ.1 = γ θ.1 := by
      rw [← add_smul, hαβ, one_smul]
    calc γ θ.1 - (α • lam • x + β • lam • y)
        = (α • γ θ.1 + β • γ θ.1) - (α • lam • x + β • lam • y) := by rw [hadd]
      _ = (α • γ θ.1 - α • lam • x) + (β • γ θ.1 - β • lam • y) := by abel
  have hF_compact : ∀ θ : Set.Icc a b, IsCompact (F θ) := fun θ =>
    hK.isCompact.image
      (continuous_const.sub (((continuous_const : Continuous fun _ : R3 => lam)).smul continuous_id))
  have h_inf : Infinite (Set.Icc a b) :=
    Set.infinite_coe_iff.mpr ((Set.Ioo_infinite hab).mono Set.Ioo_subset_Icc_self)
  have h_card : Module.finrank ℝ R3 + 1 ≤ ENat.card (Set.Icc a b) := by
    rw [ENat.card_eq_top_of_infinite]
    exact le_top
  have h_inter : ∀ I : Finset (Set.Icc a b),
      I.card = Module.finrank ℝ R3 + 1 → (⋂ θ ∈ I, F θ).Nonempty := by
    intro I hIcard
    have hpos : 0 < I.card := by omega
    let k : ℕ := I.card - 1
    have hcard_eq : I.card = k + 1 := by omega
    let e : Fin (k + 1) ↪o Set.Icc a b := I.orderEmbOfFin hcard_eq
    let t : Fin (k + 1) → ℝ := fun j => (e j).1
    have ht_mono : Monotone t := fun j₁ j₂ h => e.monotone h
    have ht_mem : ∀ j, t j ∈ Set.Icc a b := fun j => (e j).2
    have hsum_le_L : ∑ r : Fin k, gauge S (γ (t r.succ) - γ (t r.castSucc)) ≤ L := by
      have h1 := curveVar_sum_le S γ ht_mono ht_mem
      rw [← ENNReal.ofReal_sum_of_nonneg (fun r _ => gauge_nonneg _)] at h1
      exact (ENNReal.ofReal_le_iff_le_toReal hfin).mp h1
    let c : Fin k → ℝ := fun r => (1 / 2 : ℝ) * gauge S (γ (t r.succ) - γ (t r.castSucc))
    have hc_nonneg : ∀ r : Fin k, 0 ≤ c r := fun r => mul_nonneg (by norm_num) (gauge_nonneg _)
    let A : ℝ := ∑ r : Fin k, c r
    have hA_le : A ≤ lam := by
      have hsum_c : A = (1 / 2 : ℝ) * ∑ r : Fin k, gauge S (γ (t r.succ) - γ (t r.castSucc)) := by
        simp only [A, c, ← Finset.mul_sum]
      linarith
    have hchord : ∀ r : Fin k, ∃ u ∈ K, ∃ w ∈ K,
        γ (t r.succ) - γ (t r.castSucc) = c r • (w - u) := by
      intro r
      set d : R3 := γ (t r.succ) - γ (t r.castSucc)
      by_cases hcr : c r = 0
      · have hg0 : gauge S d = 0 := by
          simp only [c] at hcr
          linarith
        have hd0 : d = 0 := (gauge_halvedDiff_eq_zero_iff hK d).mp hg0
        exact ⟨0, interior_subset h0, 0, interior_subset h0, by simp [hd0]⟩
      · have hcr_pos : 0 < c r := lt_of_le_of_ne (hc_nonneg r) (Ne.symm hcr)
        have h2c_pos : 0 < 2 * c r := by positivity
        have hmemS : (2 * c r)⁻¹ • d ∈ S := by
          rw [mem_iff_gauge_le_one hS hS0,
            convexBody_gauge_smul_of_nonneg S (inv_nonneg.mpr h2c_pos.le)]
          have h2c_eq : 2 * c r = gauge S d := by simp only [c]; ring
          rw [← h2c_eq, inv_mul_cancel₀ h2c_pos.ne']
        obtain ⟨w, hwK, u, huK, hwu⟩ := hmemS
        refine ⟨u, huK, w, hwK, ?_⟩
        have hmul := congrArg (fun z : R3 => (2 * c r) • z) hwu
        simp only [smul_smul] at hmul
        rw [mul_inv_cancel₀ h2c_pos.ne', one_smul] at hmul
        rw [hmul]
        congr 1
        ring
    choose u huK w hwK hdiff using hchord
    let v : R3 := γ (t 0) - ∑ r : Fin k, c r • u r
    refine ⟨v, ?_⟩
    rw [Set.mem_iInter₂]
    intro θ hθI
    have hθ_range : θ ∈ Set.range e := by
      rw [Finset.range_orderEmbOfFin]
      exact hθI
    obtain ⟨j, rfl⟩ := hθ_range
    let p : Fin (k + 1) → Fin k → R3 := fun j r => if r.val < j.val then w r else u r
    have hpK : ∀ j r, p j r ∈ K := fun j r => by
      dsimp only [p]
      split_ifs
      · exact hwK r
      · exact huK r
    have htelescope : ∀ j : Fin (k + 1), γ (t j) - v = ∑ r : Fin k, c r • p j r := by
      intro j
      induction j using Fin.induction with
      | zero =>
        simp only [v, p, Fin.val_zero, Nat.not_lt_zero, ↓reduceIte, sub_sub_cancel]
      | succ j ih =>
        have hstep : γ (t j.succ) - v =
            (γ (t j.castSucc) - v) + (γ (t j.succ) - γ (t j.castSucc)) := by abel
        rw [hstep, ih, hdiff j]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
          ← Finset.add_sum_erase _ (fun r => c r • p j.succ r) (Finset.mem_univ j)]
        have hrest : ∑ r ∈ Finset.univ.erase j, c r • p j.castSucc r =
            ∑ r ∈ Finset.univ.erase j, c r • p j.succ r := by
          refine Finset.sum_congr rfl fun r hr => ?_
          have hrne : r.val ≠ j.val := fun h => (Finset.mem_erase.mp hr).1 (Fin.ext h)
          have hiff : r.val < j.castSucc.val ↔ r.val < j.succ.val := by
            simp only [Fin.val_castSucc, Fin.val_succ]; omega
          simp only [p, hiff]
        rw [hrest]
        have hp_cast : p j.castSucc j = u j := by simp [p]
        have hp_succ : p j.succ j = w j := by simp [p]
        rw [hp_cast, hp_succ, smul_sub]
        abel
    let q : R3 := ∑ r : Fin k, (c r / lam) • p j r
    have hqK : q ∈ K := by
      let wt : Option (Fin k) → ℝ := fun o =>
        match o with
        | none => (lam - A) / lam
        | some r => c r / lam
      let pt : Option (Fin k) → R3 := fun o =>
        match o with
        | none => 0
        | some r => p j r
      have hwt_nonneg : ∀ o ∈ (Finset.univ : Finset (Option (Fin k))), 0 ≤ wt o := by
        intro o _
        cases o with
        | none => exact div_nonneg (sub_nonneg.mpr hA_le) hlam_pos.le
        | some r => exact div_nonneg (hc_nonneg r) hlam_pos.le
      have hwt_sum : ∑ o ∈ (Finset.univ : Finset (Option (Fin k))), wt o = 1 := by
        rw [Fintype.sum_option]
        simp only [wt, ← Finset.sum_div]
        change (lam - A) / lam + A / lam = 1
        rw [← add_div, sub_add_cancel, div_self hlam_pos.ne']
      have hpt_mem : ∀ o ∈ (Finset.univ : Finset (Option (Fin k))), pt o ∈ K := by
        intro o _
        cases o with
        | none => exact interior_subset h0
        | some r => exact hpK j r
      have hmem := hK.convex.sum_mem hwt_nonneg hwt_sum hpt_mem
      rw [Fintype.sum_option] at hmem
      simpa [wt, pt, q] using hmem
    refine ⟨q, hqK, ?_⟩
    have hmul : lam • q = γ (t j) - v := by
      rw [htelescope j]
      simp only [q, Finset.smul_sum, smul_smul]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [mul_div_cancel₀ _ hlam_pos.ne']
    change γ (t j) - lam • q = v
    rw [hmul, sub_sub_cancel]
  obtain ⟨v, hv⟩ := Convex.helly_theorem_compact (𝕜 := ℝ) h_card hF_convex hF_compact h_inter
  refine ⟨lam, hlam_pos, hlam_lt1, v, ?_⟩
  intro θ hθ
  have hvθ : v ∈ F ⟨θ, hθ⟩ := Set.mem_iInter.mp hv ⟨θ, hθ⟩
  obtain ⟨q, hqK, hqv⟩ := hvθ
  refine ⟨q, hqK, ?_⟩
  have : γ θ - lam • q = v := hqv
  calc γ θ = lam • q + (γ θ - lam • q) := by abel
    _ = lam • q + v := by rw [this]

/-- Lemma 3.4: A continuous boundary curve on `[a, b]` (`a < b`) with halved-difference
variation `< 2` is illuminated by a single nonzero direction `u ∈ ℝ³`. -/
theorem illuminate_short_curve {K : Set R3} (hK : IsConvexBody K) (h0 : (0 : R3) ∈ interior K)
    {γ : ℝ → R3} {a b : ℝ} (hab : a < b) (_hγ_cont : ContinuousOn γ (Set.Icc a b))
    (hγ_fr : ∀ θ ∈ Set.Icc a b, γ θ ∈ frontier K)
    (hlen : curveVar (halvedDiff K) γ a b < 2) :
    ∃ u : R3, ∀ θ ∈ Set.Icc a b, Illuminates K u (γ θ) := by
  obtain ⟨r, hr0, hr1, v, hv⟩ := exists_homothet_covering_short_curve hK h0 hab hlen
  have hscaled_int : ∀ q ∈ K, r • q ∈ interior K := by
    intro q hqK
    have h1 : (1 - (1 - r)) • q + (1 - r) • (0 : R3) = r • q := by
      simp [sub_sub_cancel]
    rw [← h1]
    exact convex_interior_segment_of_mem hK.convex h0 hqK (sub_pos.mpr hr1) (by linarith)
  have hv_ne : v ≠ 0 := by
    intro hv0
    obtain ⟨q, hqK, hqa⟩ := hv a ⟨le_rfl, hab.le⟩
    rw [hv0, add_zero] at hqa
    have hint : γ a ∈ interior K := hqa ▸ hscaled_int q hqK
    exact (hγ_fr a ⟨le_rfl, hab.le⟩).2 hint
  refine ⟨-v, fun θ hθ => ⟨neg_ne_zero.mpr hv_ne, 1, zero_lt_one, ?_⟩⟩
  obtain ⟨q, hqK, hqθ⟩ := hv θ hθ
  have heq : γ θ + (1 : ℝ) • (-v) = r • q := by
    rw [hqθ, one_smul]
    abel
  rw [heq]
  exact hscaled_int q hqK

end

end Hadwiger3D
