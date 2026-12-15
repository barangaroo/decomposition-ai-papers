import TorsionCylinder

open scoped BigOperators
open Filter Topology

namespace CompactAbelianHaralambis

/-! ### 1. Surjective compression of finite-order characters & rational attainment on `ℤ × H` -/

/-- Any homomorphism `φ : Γ →+ ZMod M` (`M > 0`) factors through a surjective homomorphism
    `ψ : Γ →+ ZMod Q` (`Q ∣ M`, `Q > 0`) preserving the induced character into `AddCircle 1`. -/
lemma hom_zmod_factor_surjective {Γ : Type*} [AddCommGroup Γ]
    {M : ℕ} [NeZero M] (φ : Γ →+ ZMod M) :
    ∃ (Q : ℕ) (_ : NeZero Q) (ψ : Γ →+ ZMod Q),
      Function.Surjective ψ ∧
      ∀ x : Γ, zmodToAddCircle M (φ x) = zmodToAddCircle Q (ψ x) := by
  classical
  let R : AddSubgroup (ZMod M) := φ.range
  let Q := Fintype.card R
  have hQpos : 0 < Q := Fintype.card_pos
  have : NeZero Q := ⟨hQpos.ne'⟩
  have hQdvd : Q ∣ M := by
    have hmul : Fintype.card R * R.index = Fintype.card (ZMod M) := by
      simpa [Nat.card_eq_fintype_card] using AddSubgroup.card_mul_index R
    rw [ZMod.card] at hmul
    exact ⟨R.index, hmul.symm⟩
  let d := M / Q
  have hd_pos : 0 < d := Nat.div_pos (Nat.le_of_dvd (NeZero.pos M) hQdvd) hQpos
  have hQd : d * Q = M := Nat.div_mul_cancel hQdvd
  have hd_dvd : ∀ r : ZMod M, r ∈ R → d ∣ r.val := by
    intro r hr
    have hQr : Q • (⟨r, hr⟩ : R) = 0 := card_nsmul_eq_zero (x := (⟨r, hr⟩ : R))
    have hQr' : Q • r = 0 := congr_arg Subtype.val hQr
    have hmod : (Q * r.val) % M = 0 := by
      have h1 : ((Q * r.val : ℕ) : ZMod M) = 0 := by
        simpa [nsmul_eq_mul, Nat.cast_mul, ZMod.natCast_zmod_val] using hQr'
      exact Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff (Q * r.val) M).mp h1)
    have hdvd_M : M ∣ Q * r.val := Nat.dvd_of_mod_eq_zero hmod
    have hdvd2 : Q * d ∣ Q * r.val := (mul_comm Q d ▸ hQd).symm ▸ hdvd_M
    exact (mul_dvd_mul_iff_left hQpos.ne').mp hdvd2
  have hval_lt : ∀ y : Γ, (φ y).val / d < Q := by
    intro y
    have hlt : (φ y).val < d * Q := hQd.symm ▸ (φ y).val_lt
    exact Nat.div_lt_of_lt_mul hlt
  have hψ_compat : ∀ y : Γ, zmodToAddCircle M (φ y) = zmodToAddCircle Q (((φ y).val / d : ℕ) : ZMod Q) := by
    intro y
    have hdv : d ∣ (φ y).val := hd_dvd (φ y) ⟨y, rfl⟩
    have hmul : d * ((φ y).val / d) = (φ y).val := Nat.mul_div_cancel' hdv
    have hvalQ : (((φ y).val / d : ℕ) : ZMod Q).val = (φ y).val / d :=
      ZMod.val_natCast_of_lt (hval_lt y)
    change ((((φ y).val : ℝ) / (M : ℝ) : ℝ) : AddCircle (1 : ℝ)) =
      ((((((φ y).val / d : ℕ) : ZMod Q).val : ℝ) / (Q : ℝ) : ℝ) : AddCircle (1 : ℝ))
    rw [hvalQ]
    congr 1
    have hQdR : (d : ℝ) * (Q : ℝ) = (M : ℝ) := by exact_mod_cast hQd
    have hmulR : (d : ℝ) * (((φ y).val / d : ℕ) : ℝ) = ((φ y).val : ℝ) := by exact_mod_cast hmul
    have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd_pos.ne'
    have hQR : (Q : ℝ) ≠ 0 := by exact_mod_cast hQpos.ne'
    have hMR : (M : ℝ) ≠ 0 := by exact_mod_cast (NeZero.pos M).ne'
    field_simp [hMR, hQR]
    nlinarith
  have hinjQ : Function.Injective (zmodToAddCircle Q) := by
    intro a b hab
    change ((((a.val : ℝ) / (Q : ℝ)) : ℝ) : AddCircle (1 : ℝ)) =
      ((((b.val : ℝ) / (Q : ℝ)) : ℝ) : AddCircle (1 : ℝ)) at hab
    rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff] at hab
    obtain ⟨k, hk⟩ := hab
    have hQR : (Q : ℝ) ≠ 0 := by exact_mod_cast hQpos.ne'
    have hkeq : -(a.val : ℝ) / (Q : ℝ) + (b.val : ℝ) / (Q : ℝ) = (k : ℝ) := by
      simpa [zsmul_eq_mul, neg_div] using hk.symm
    have hdiff : (b.val : ℝ) - (a.val : ℝ) = (k : ℝ) * (Q : ℝ) := by
      field_simp [hQR] at hkeq; linarith
    have hdiffZ : (b.val : ℤ) - (a.val : ℤ) = k * (Q : ℤ) := by exact_mod_cast hdiff
    have ha : a.val < Q := a.val_lt
    have hb : b.val < Q := b.val_lt
    have hk0 : k = 0 := by nlinarith
    rw [hk0, zero_mul] at hdiffZ
    exact ZMod.val_injective Q (by omega)
  let ψ : Γ →+ ZMod Q := {
    toFun := fun y => (((φ y).val / d : ℕ) : ZMod Q)
    map_zero' := by simp
    map_add' := fun x y => hinjQ (by
      rw [← hψ_compat (x + y), map_add, map_add, hψ_compat x, hψ_compat y, ← map_add])
  }
  have hψ_surj : Function.Surjective ψ := by
    have hcard_range : Fintype.card ψ.range = Q := by
      have hbij : Function.Bijective (fun r : R => (⟨((r.1.val / d : ℕ) : ZMod Q), by
          obtain ⟨y, hy⟩ := r.2
          exact ⟨y, by simp [ψ, hy]⟩⟩ : ψ.range)) := by
        constructor
        · intro r₁ r₂ h
          ext
          obtain ⟨y₁, hy₁⟩ := r₁.2
          obtain ⟨y₂, hy₂⟩ := r₂.2
          have hval : ((r₁.1.val / d : ℕ) : ZMod Q) = ((r₂.1.val / d : ℕ) : ZMod Q) :=
            congr_arg Subtype.val h
          have h1 : (r₁.1.val / d : ℕ) = (r₂.1.val / d : ℕ) := by
            have := congr_arg ZMod.val hval
            rw [ZMod.val_natCast_of_lt (by rw [← hy₁]; exact hval_lt y₁),
                ZMod.val_natCast_of_lt (by rw [← hy₂]; exact hval_lt y₂)] at this
            exact this
          have hd1 : d ∣ r₁.1.val := hd_dvd r₁.1 r₁.2
          have hd2 : d ∣ r₂.1.val := hd_dvd r₂.1 r₂.2
          have hveq : r₁.1.val = r₂.1.val := by
            rw [← Nat.mul_div_cancel' hd1, ← Nat.mul_div_cancel' hd2, h1]
          exact ZMod.val_injective M hveq
        · rintro ⟨z, ⟨y, rfl⟩⟩
          exact ⟨⟨φ y, ⟨y, rfl⟩⟩, rfl⟩
      rw [← Fintype.card_of_bijective hbij]
    have htop : ψ.range = ⊤ := by
      apply AddSubgroup.eq_top_of_card_eq
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hcard_range, ZMod.card]
    intro z
    have hz : z ∈ ψ.range := htop.symm ▸ trivial
    exact hz
  exact ⟨Q, inferInstance, ψ, hψ_surj, hψ_compat⟩

private lemma circDist_eq_of_mem_Icc_zero_half {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1 / 2) :
    circDist y = y := by
  apply le_antisymm
  · simpa [abs_of_nonneg h0] using circDist_le_abs_sub_int y 0
  · obtain ⟨n, hn⟩ := exists_int_circDist_eq y
    rw [hn]
    rcases le_or_gt n 0 with hle | hgt
    · have hnr : (n : ℝ) ≤ 0 := by exact_mod_cast hle
      rw [abs_of_nonneg (by linarith)]; linarith
    · have hnr : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hgt
      rw [abs_of_nonpos (by linarith)]; linarith

private lemma circDist_eq_neg_of_mem_Icc_neg_half_zero {y : ℝ} (h0 : -(1 / 2 : ℝ) ≤ y) (h1 : y ≤ 0) :
    circDist y = -y := by
  rw [← circDist_neg y]
  exact circDist_eq_of_mem_Icc_zero_half (by linarith) (by linarith)

private lemma continuous_finset_inf' {α β : Type*} [TopologicalSpace α]
    (s : Finset β) (hs : s.Nonempty) (f : β → α → ℝ) (hf : ∀ b ∈ s, Continuous (f b)) :
    Continuous (fun x => s.inf' hs (fun b => f b x)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | @insert a t ha ih =>
    by_cases ht : t.Nonempty
    · have heq : (fun x => (insert a t).inf' hs (fun b => f b x)) =
          (fun x => min (f a x) (t.inf' ht (fun b => f b x))) := by
        ext x; exact Finset.inf'_insert ht _
      rw [heq]
      exact (hf a (Finset.mem_insert_self a t)).min
        (ih ht (fun b hb => hf b (Finset.mem_insert_of_mem hb)))
    · have ht0 : t = ∅ := Finset.not_nonempty_iff_eq_empty.mp ht
      subst ht0
      simpa using hf a (Finset.mem_singleton_self a)

private lemma finset_exists_pos_lt {α : Type*} (s : Finset α) (f : α → ℝ)
    (hf : ∀ a ∈ s, 0 < f a) : ∃ δ : ℝ, 0 < δ ∧ ∀ a ∈ s, δ < f a := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by norm_num, fun a ha => (Finset.notMem_empty a ha).elim⟩
  | @insert a t ha ih =>
    obtain ⟨δ', hδ', hlt'⟩ := ih (fun b hb => hf b (Finset.mem_insert_of_mem hb))
    have hfa : 0 < f a := hf a (Finset.mem_insert_self a t)
    refine ⟨min δ' (f a / 2), lt_min hδ' (by linarith), fun b hb => ?_⟩
    rcases Finset.mem_insert.mp hb with rfl | hbt
    · exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
    · exact lt_of_le_of_lt (min_le_left _ _) (hlt' b hbt)

/-- For a fixed finite-group character `φH : H →+ ZMod m`, the piecewise-linear function
    `t ↦ min_{g ∈ D} ‖g.1 * t + (φH g.2).val / m‖` attains its global maximum at a rational `a / N`. -/
private lemma exists_rat_max_for_fixed_torsion_char
    {H : Type*} [AddCommGroup H] [Fintype H] [DecidableEq H]
    (D : Finset (ℤ × H)) (hD : D.Nonempty)
    (φH : H →+ ZMod (Fintype.card H)) :
    let m := Fintype.card H
    let F : ℝ → ℝ := fun t => D.inf' hD (fun g => circDist ((g.1 : ℝ) * t + ((φH g.2).val : ℝ) / (m : ℝ)))
    ∃ (a : ℤ) (N : ℕ), 0 < N ∧ ∀ t : ℝ, F t ≤ F ((a : ℝ) / (N : ℝ)) := by
  classical
  intro m F
  have hm_pos : 0 < m := Fintype.card_pos
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  let L : (ℤ × H) → ℝ → ℝ := fun g t => (g.1 : ℝ) * t + ((φH g.2).val : ℝ) / (m : ℝ)
  let Dpos : Finset (ℤ × H) := D.filter (fun g => g.1 ≠ 0)
  by_cases hDpos : Dpos.Nonempty
  · let Fpos : ℝ → ℝ := fun t => Dpos.inf' hDpos (fun g => circDist (L g t))
    have hFpos_cont : Continuous Fpos :=
      continuous_finset_inf' Dpos hDpos (fun g t => circDist (L g t)) (fun g _ =>
        continuous_circDist.comp ((continuous_const.mul continuous_id).add continuous_const))
    have hFpos_per : ∀ (t : ℝ) (k : ℤ), Fpos (t + (k : ℝ)) = Fpos t := by
      intro t k
      dsimp only [Fpos]
      apply Finset.inf'_congr hDpos rfl
      intro g _
      dsimp only [L]
      have hadd : (g.1 : ℝ) * (t + (k : ℝ)) + ((φH g.2).val : ℝ) / (m : ℝ) =
          ((g.1 : ℝ) * t + ((φH g.2).val : ℝ) / (m : ℝ)) + ((g.1 * k : ℤ) : ℝ) := by
        push_cast; ring
      rw [hadd, circDist_add_int]
    obtain ⟨t₀, _, ht₀_max⟩ := isCompact_Icc.exists_isMaxOn
      (Set.nonempty_Icc.mpr (by norm_num : (0 : ℝ) ≤ 1)) hFpos_cont.continuousOn
    have hmax_all : ∀ t : ℝ, Fpos t ≤ Fpos t₀ := by
      intro t
      let f : ℝ := t - (Int.floor t : ℝ)
      have hf_mem : f ∈ Set.Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg t, le_of_lt (Int.fract_lt_one t)⟩
      have heq : Fpos t = Fpos f := by
        have ht : t = f + (Int.floor t : ℝ) := by dsimp only [f]; ring
        rw [ht, hFpos_per]
      rw [heq]
      exact ht₀_max hf_mem
    have hF_of_Fpos : ∀ t_star : ℝ, (∀ t : ℝ, Fpos t ≤ Fpos t_star) → ∀ t : ℝ, F t ≤ F t_star := by
      intro t_star ht_star t
      dsimp only [F]
      apply Finset.le_inf' hD
      intro g hg
      by_cases hg0 : g.1 = 0
      · have hconst : (g.1 : ℝ) * t + ((φH g.2).val : ℝ) / (m : ℝ) =
            (g.1 : ℝ) * t_star + ((φH g.2).val : ℝ) / (m : ℝ) := by rw [hg0]; simp
        rw [← hconst]
        exact Finset.inf'_le (fun g => circDist ((g.1 : ℝ) * t + ((φH g.2).val : ℝ) / (m : ℝ))) hg
      · have hgpos : g ∈ Dpos := Finset.mem_filter.mpr ⟨hg, hg0⟩
        have h1 : D.inf' hD (fun g => circDist (L g t)) ≤ Fpos t := by
          apply Finset.le_inf' hDpos
          intro g' hg'
          exact Finset.inf'_le _ (Finset.mem_filter.mp hg').1
        have h2 : Fpos t_star ≤ circDist (L g t_star) := Finset.inf'_le _ hgpos
        exact le_trans h1 (le_trans (ht_star t) h2)
    -- Show `Fpos t₀` is attained at a rational `a / N`.
    suffices hrat : ∃ (a : ℤ) (N : ℕ), 0 < N ∧ Fpos ((a : ℝ) / (N : ℝ)) = Fpos t₀ by
      obtain ⟨a, N, hN, hEq⟩ := hrat
      exact ⟨a, N, hN, hF_of_Fpos ((a : ℝ) / (N : ℝ)) (fun t => by rw [hEq]; exact hmax_all t)⟩
    set v : ℝ := Fpos t₀
    have hv_nn : 0 ≤ v := Finset.le_inf' hDpos _ (fun g _ => circDist_nonneg _)
    have hv_half : v ≤ 1 / 2 := by
      obtain ⟨g, hg⟩ := hDpos
      exact le_trans (Finset.inf'_le _ hg) (circDist_le_half _)
    by_cases hv0 : v = 0
    · refine ⟨0, 1, by norm_num, ?_⟩
      apply le_antisymm (hmax_all _)
      rw [hv0]
      exact Finset.le_inf' hDpos _ (fun g _ => circDist_nonneg _)
    · by_cases hvhalf : v = 1 / 2
      · obtain ⟨g, hg⟩ := hDpos
        have hg1_ne : g.1 ≠ 0 := (Finset.mem_filter.mp hg).2
        have hcg : circDist (L g t₀) = 1 / 2 :=
          le_antisymm (circDist_le_half _) (hvhalf ▸ Finset.inf'_le _ hg)
        obtain ⟨n, hn⟩ := exists_int_circDist_eq (L g t₀)
        rw [hn] at hcg
        have h2 : 2 * (L g t₀ - (n : ℝ)) = 1 ∨ 2 * (L g t₀ - (n : ℝ)) = -1 := by
          rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2) |>.mp hcg with h | h <;>
            [left; right] <;> linarith
        rcases h2 with h2 | h2
        · let num : ℤ := (m : ℤ) + 2 * (m : ℤ) * n - 2 * ((φH g.2).val : ℤ)
          let den : ℤ := 2 * (m : ℤ) * g.1
          have hden_ne : den ≠ 0 := by dsimp [den]; exact mul_ne_zero (mul_ne_zero (by norm_num) (by omega)) hg1_ne
          have ht₀_eq : t₀ = (num : ℝ) / (den : ℝ) := by
            have hdenR : (den : ℝ) ≠ 0 := by exact_mod_cast hden_ne
            rw [eq_div_iff hdenR]
            dsimp only [num, den, L] at h2 ⊢
            push_cast
            field_simp [hmR.ne'] at h2
            linarith
          let sgn : ℤ := if 0 < den then 1 else -1
          refine ⟨sgn * num, den.natAbs, Int.natAbs_pos.mpr hden_ne, ?_⟩
          have hrat_eq : ((sgn * num : ℤ) : ℝ) / (den.natAbs : ℝ) = t₀ := by
            rw [ht₀_eq]
            by_cases hdp : 0 < den
            · have hna : (den.natAbs : ℤ) = den := Int.natAbs_of_nonneg (le_of_lt hdp)
              have hnaR : (den.natAbs : ℝ) = (den : ℝ) := by
                have := congr_arg (Int.cast (R := ℝ)) hna; simpa using this
              simp [sgn, hdp, hnaR]
            · have hna : (den.natAbs : ℤ) = -den := Int.ofNat_natAbs_of_nonpos (by omega)
              have hnaR : (den.natAbs : ℝ) = -(den : ℝ) := by
                have := congr_arg (Int.cast (R := ℝ)) hna; simpa using this
              simp only [sgn, hdp, ↓reduceIte, Int.cast_mul, Int.cast_neg, Int.cast_one, hnaR]
              have hdenR : (den : ℝ) ≠ 0 := by exact_mod_cast hden_ne
              field_simp [hdenR]
          rw [hrat_eq]
        · let num : ℤ := -(m : ℤ) + 2 * (m : ℤ) * n - 2 * ((φH g.2).val : ℤ)
          let den : ℤ := 2 * (m : ℤ) * g.1
          have hden_ne : den ≠ 0 := by dsimp [den]; exact mul_ne_zero (mul_ne_zero (by norm_num) (by omega)) hg1_ne
          have ht₀_eq : t₀ = (num : ℝ) / (den : ℝ) := by
            have hdenR : (den : ℝ) ≠ 0 := by exact_mod_cast hden_ne
            rw [eq_div_iff hdenR]
            dsimp only [num, den, L] at h2 ⊢
            push_cast
            field_simp [hmR.ne'] at h2
            linarith
          let sgn : ℤ := if 0 < den then 1 else -1
          refine ⟨sgn * num, den.natAbs, Int.natAbs_pos.mpr hden_ne, ?_⟩
          have hrat_eq : ((sgn * num : ℤ) : ℝ) / (den.natAbs : ℝ) = t₀ := by
            rw [ht₀_eq]
            by_cases hdp : 0 < den
            · have hna : (den.natAbs : ℤ) = den := Int.natAbs_of_nonneg (le_of_lt hdp)
              have hnaR : (den.natAbs : ℝ) = (den : ℝ) := by
                have := congr_arg (Int.cast (R := ℝ)) hna; simpa using this
              simp [sgn, hdp, hnaR]
            · have hna : (den.natAbs : ℤ) = -den := Int.ofNat_natAbs_of_nonpos (by omega)
              have hnaR : (den.natAbs : ℝ) = -(den : ℝ) := by
                have := congr_arg (Int.cast (R := ℝ)) hna; simpa using this
              simp only [sgn, hdp, ↓reduceIte, Int.cast_mul, Int.cast_neg, Int.cast_one, hnaR]
              have hdenR : (den : ℝ) ≠ 0 := by exact_mod_cast hden_ne
              field_simp [hdenR]
          rw [hrat_eq]
      · -- Main case: `0 < v < 1 / 2`. Active slopes must include both a positive and a negative slope.
        have hv_pos : 0 < v := lt_of_le_of_ne hv_nn (Ne.symm hv0)
        have hv_lt : v < 1 / 2 := lt_of_le_of_ne hv_half hvhalf
        let act : Finset (ℤ × H) := Dpos.filter (fun g => circDist (L g t₀) = v)
        let sgnOf : (ℤ × H) → ℤ := fun g => if 0 ≤ L g t₀ - (round (L g t₀) : ℝ) then 1 else -1
        let slope : (ℤ × H) → ℤ := fun g => sgnOf g * g.1
        have hact_eq : ∀ g ∈ act,
            ((sgnOf g : ℝ) * (L g t₀ - (round (L g t₀) : ℝ))) = v := by
          intro g hg
          have hcv : circDist (L g t₀) = v := (Finset.mem_filter.mp hg).2
          change |L g t₀ - (round (L g t₀) : ℝ)| = v at hcv
          dsimp only [sgnOf]
          split_ifs with hnn
          · rw [abs_of_nonneg hnn] at hcv; simpa using hcv
          · push Not at hnn; rw [abs_of_neg hnn] at hcv; push_cast; linarith
        have hlocal : ∀ g ∈ act, ∀ δ : ℝ, |(g.1 : ℝ) * δ| ≤ min v (1 / 2 - v) →
            circDist (L g (t₀ + δ)) = v + (slope g : ℝ) * δ := by
          intro g hg δ hδ
          have hrg := hact_eq g hg
          have hshift : L g (t₀ + δ) = (L g t₀ - (round (L g t₀) : ℝ) + (g.1 : ℝ) * δ) +
              ((round (L g t₀) : ℤ) : ℝ) := by dsimp [L]; ring
          rw [hshift, circDist_add_int]
          have hδ1 : |(g.1 : ℝ) * δ| ≤ v := le_trans hδ (min_le_left _ _)
          have hδ2 : |(g.1 : ℝ) * δ| ≤ 1 / 2 - v := le_trans hδ (min_le_right _ _)
          dsimp only [slope, sgnOf] at hrg ⊢
          split_ifs at hrg ⊢ with hnn
          · have hr : L g t₀ - (round (L g t₀) : ℝ) = v := by simpa using hrg
            rw [hr]
            rw [circDist_eq_of_mem_Icc_zero_half (by linarith [(abs_le.mp hδ1).1])
              (by linarith [(abs_le.mp hδ2).2])]
            push_cast; ring
          · have hr : L g t₀ - (round (L g t₀) : ℝ) = -v := by push_cast at hrg; linarith
            rw [hr]
            rw [circDist_eq_neg_of_mem_Icc_neg_half_zero (by linarith [(abs_le.mp hδ2).1])
              (by linarith [(abs_le.mp hδ1).2])]
            push_cast; ring
        have hpos_slope : ∃ g₁ ∈ act, 0 < slope g₁ := by
          by_contra hno
          push Not at hno
          have hneg : ∀ g ∈ act, slope g < 0 := by
            intro g hg
            have hle := hno g hg
            have hg1 : g.1 ≠ 0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hg).1).2
            have hsne : slope g ≠ 0 := by
              dsimp only [slope, sgnOf]; split_ifs <;> omega
            omega
          let cap : (ℤ × H) → ℝ := fun g =>
            if g ∈ act then min v (1 / 2 - v) / |(g.1 : ℝ)|
            else (circDist (L g t₀) - v) / |(g.1 : ℝ)|
          have hcap_pos : ∀ g ∈ Dpos, 0 < cap g := by
            intro g hg
            have hg1 : (0 : ℝ) < |(g.1 : ℝ)| := abs_pos.mpr (by exact_mod_cast (Finset.mem_filter.mp hg).2)
            dsimp only [cap]
            split_ifs with hga
            · exact div_pos (lt_min hv_pos (by linarith)) hg1
            · have hge : v ≤ circDist (L g t₀) := Finset.inf'_le _ hg
              have hne : circDist (L g t₀) ≠ v := fun heq => hga (Finset.mem_filter.mpr ⟨hg, heq⟩)
              exact div_pos (sub_pos.mpr (lt_of_le_of_ne hge (Ne.symm hne))) hg1
          obtain ⟨δ, hδ_pos, hδ_lt⟩ := finset_exists_pos_lt Dpos cap hcap_pos
          have hstrict : v < Fpos (t₀ + (-δ)) := by
            dsimp only [Fpos]
            rw [Finset.lt_inf'_iff]
            intro g hg
            have hg1 : (0 : ℝ) < |(g.1 : ℝ)| := abs_pos.mpr (by exact_mod_cast (Finset.mem_filter.mp hg).2)
            by_cases hga : g ∈ act
            · have hlt := hδ_lt g hg
              simp only [cap, hga, ↓reduceIte] at hlt
              have hmul : |(g.1 : ℝ) * (-δ)| ≤ min v (1 / 2 - v) := by
                rw [abs_mul, abs_neg, abs_of_pos hδ_pos]
                exact le_of_lt ((lt_div_iff₀ hg1).mp hlt |> fun h => by linarith)
              rw [hlocal g hga (-δ) hmul]
              have hsl : (slope g : ℝ) < 0 := by exact_mod_cast hneg g hga
              nlinarith
            · have hlt := hδ_lt g hg
              simp only [cap, hga, ↓reduceIte] at hlt
              have hmul : |(g.1 : ℝ) * (-δ)| < circDist (L g t₀) - v := by
                rw [abs_mul, abs_neg, abs_of_pos hδ_pos]
                have := (lt_div_iff₀ hg1).mp hlt
                linarith
              have hlip := circDist_lip (L g t₀) (L g (t₀ + (-δ)))
              have hdiff : L g t₀ - L g (t₀ + (-δ)) = -((g.1 : ℝ) * (-δ)) := by dsimp [L]; ring
              rw [hdiff, abs_neg] at hlip
              linarith [(abs_le.mp hlip).2]
          exact not_lt_of_ge (hmax_all (t₀ + (-δ))) hstrict
        have hneg_slope : ∃ g₂ ∈ act, slope g₂ < 0 := by
          by_contra hno
          push Not at hno
          have hpos : ∀ g ∈ act, 0 < slope g := by
            intro g hg
            have hge := hno g hg
            have hg1 : g.1 ≠ 0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hg).1).2
            have hsne : slope g ≠ 0 := by
              dsimp only [slope, sgnOf]; split_ifs <;> omega
            omega
          let cap : (ℤ × H) → ℝ := fun g =>
            if g ∈ act then min v (1 / 2 - v) / |(g.1 : ℝ)|
            else (circDist (L g t₀) - v) / |(g.1 : ℝ)|
          have hcap_pos : ∀ g ∈ Dpos, 0 < cap g := by
            intro g hg
            have hg1 : (0 : ℝ) < |(g.1 : ℝ)| := abs_pos.mpr (by exact_mod_cast (Finset.mem_filter.mp hg).2)
            dsimp only [cap]
            split_ifs with hga
            · exact div_pos (lt_min hv_pos (by linarith)) hg1
            · have hge : v ≤ circDist (L g t₀) := Finset.inf'_le _ hg
              have hne : circDist (L g t₀) ≠ v := fun heq => hga (Finset.mem_filter.mpr ⟨hg, heq⟩)
              exact div_pos (sub_pos.mpr (lt_of_le_of_ne hge (Ne.symm hne))) hg1
          obtain ⟨δ, hδ_pos, hδ_lt⟩ := finset_exists_pos_lt Dpos cap hcap_pos
          have hstrict : v < Fpos (t₀ + δ) := by
            dsimp only [Fpos]
            rw [Finset.lt_inf'_iff]
            intro g hg
            have hg1 : (0 : ℝ) < |(g.1 : ℝ)| := abs_pos.mpr (by exact_mod_cast (Finset.mem_filter.mp hg).2)
            by_cases hga : g ∈ act
            · have hlt := hδ_lt g hg
              simp only [cap, hga, ↓reduceIte] at hlt
              have hmul : |(g.1 : ℝ) * δ| ≤ min v (1 / 2 - v) := by
                rw [abs_mul, abs_of_pos hδ_pos]
                exact le_of_lt ((lt_div_iff₀ hg1).mp hlt |> fun h => by linarith)
              rw [hlocal g hga δ hmul]
              have hsl : (0 : ℝ) < (slope g : ℝ) := by exact_mod_cast hpos g hga
              nlinarith
            · have hlt := hδ_lt g hg
              simp only [cap, hga, ↓reduceIte] at hlt
              have hmul : |(g.1 : ℝ) * δ| < circDist (L g t₀) - v := by
                rw [abs_mul, abs_of_pos hδ_pos]
                have := (lt_div_iff₀ hg1).mp hlt
                linarith
              have hlip := circDist_lip (L g t₀) (L g (t₀ + δ))
              have hdiff : L g t₀ - L g (t₀ + δ) = -((g.1 : ℝ) * δ) := by dsimp [L]; ring
              rw [hdiff, abs_neg] at hlip
              linarith [(abs_le.mp hlip).2]
          exact not_lt_of_ge (hmax_all (t₀ + δ)) hstrict
        obtain ⟨g₁, hg₁, hs₁⟩ := hpos_slope
        obtain ⟨g₂, hg₂, hs₂⟩ := hneg_slope
        have heq₁ := hact_eq g₁ hg₁
        have heq₂ := hact_eq g₂ hg₂
        let denZ : ℤ := (m : ℤ) * (slope g₁ - slope g₂)
        have hdenZ_pos : 0 < denZ := by dsimp [denZ]; nlinarith
        let numZ : ℤ := (m : ℤ) * (sgnOf g₁ * round (L g₁ t₀) - sgnOf g₂ * round (L g₂ t₀)) -
            (sgnOf g₁ * ((φH g₁.2).val : ℤ) - sgnOf g₂ * ((φH g₂.2).val : ℤ))
        have ht₀_eq : t₀ = (numZ : ℝ) / ((denZ.toNat : ℕ) : ℝ) := by
          have hden_cast : ((denZ.toNat : ℕ) : ℝ) = (denZ : ℝ) := by
            exact_mod_cast Int.toNat_of_nonneg (le_of_lt hdenZ_pos)
          rw [hden_cast]
          have hdenR : (denZ : ℝ) ≠ 0 := by exact_mod_cast hdenZ_pos.ne'
          rw [eq_div_iff hdenR]
          dsimp only [numZ, denZ, slope, L] at heq₁ heq₂ ⊢
          push_cast
          have hsub : (sgnOf g₁ : ℝ) * ((g₁.1 : ℝ) * t₀ + ((φH g₁.2).val : ℝ) / (m : ℝ) - (round (L g₁ t₀) : ℝ)) -
              (sgnOf g₂ : ℝ) * ((g₂.1 : ℝ) * t₀ + ((φH g₂.2).val : ℝ) / (m : ℝ) - (round (L g₂ t₀) : ℝ)) = 0 := by
            linarith
          have hmulm : (m : ℝ) * ((sgnOf g₁ : ℝ) * ((g₁.1 : ℝ) * t₀ + ((φH g₁.2).val : ℝ) / (m : ℝ) - (round (L g₁ t₀) : ℝ)) -
              (sgnOf g₂ : ℝ) * ((g₂.1 : ℝ) * t₀ + ((φH g₂.2).val : ℝ) / (m : ℝ) - (round (L g₂ t₀) : ℝ))) = 0 := by
            rw [hsub, mul_zero]
          field_simp [hmR.ne'] at hmulm
          linarith
        refine ⟨numZ, denZ.toNat, by omega, ?_⟩
        rw [← ht₀_eq]
  · -- All `g ∈ D` have `g.1 = 0`, so `F` is constant.
    refine ⟨0, 1, by norm_num, fun t => ?_⟩
    have hconst : F t = F ((0 : ℤ) / (1 : ℕ)) := by
      dsimp only [F]
      apply Finset.inf'_congr hD rfl
      intro g hg
      have hg0 : g.1 = 0 := by
        by_contra hne
        exact hDpos ⟨g, Finset.mem_filter.mpr ⟨hg, hne⟩⟩
      rw [hg0]; simp
    rw [hconst]

/-- On `ℤ × H` (finite abelian `H`), for every nonempty finite `D`, `κ(D)` is attained by a
    rational character factoring through a surjective homomorphism `ψ : ℤ × H →+ ZMod Q`. -/
theorem torsion_kappa_attained_rational
    {H : Type*} [AddCommGroup H] [Fintype H] [DecidableEq H]
    (D : Finset (ℤ × H)) (hD : D.Nonempty) :
    ∃ (Q : ℕ) (_ : NeZero Q) (ψ : ℤ × H →+ ZMod Q),
      Function.Surjective ψ ∧
      charMinDist D ((zmodToAddCircle Q).comp ψ) = kappa D := by
  classical
  let m := Fintype.card H
  have hm_pos : 0 < m := Fintype.card_pos
  have : NeZero m := ⟨hm_pos.ne'⟩
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  let F : (H →+ ZMod m) → ℝ → ℝ := fun φH t =>
    D.inf' hD (fun g => circDist ((g.1 : ℝ) * t + ((φH g.2).val : ℝ) / (m : ℝ)))
  let mkChar : (H →+ ZMod m) → ℝ → (ℤ × H →+ AddCircle (1 : ℝ)) := fun φH t => {
    toFun := fun p => (((p.1 : ℝ) * t : ℝ) : AddCircle (1 : ℝ)) + zmodToAddCircle m (φH p.2)
    map_zero' := by simp
    map_add' := fun p q => by
      simp only [Prod.fst_add, Prod.snd_add, Int.cast_add, map_add]
      have h1 : (((p.1 : ℝ) + (q.1 : ℝ)) * t : ℝ) = (p.1 : ℝ) * t + (q.1 : ℝ) * t := by ring
      rw [h1, QuotientAddGroup.mk_add]
      abel
  }
  have hmkChar_dist : ∀ φH t, charMinDist D (mkChar φH t) = F φH t := by
    intro φH t
    simp only [charMinDist, hD, ↓reduceDIte, F]
    apply Finset.inf'_congr hD rfl
    intro g _
    change circDistT ((((g.1 : ℝ) * t : ℝ) : AddCircle (1 : ℝ)) +
        ((((φH g.2).val : ℝ) / (m : ℝ) : ℝ) : AddCircle (1 : ℝ))) =
      circDist ((g.1 : ℝ) * t + ((φH g.2).val : ℝ) / (m : ℝ))
    rw [← QuotientAddGroup.mk_add, circDistT_coe]
  -- Every character `χ : ℤ × H →+ AddCircle 1` has `charMinDist D χ = F φH t`.
  have hdecomp : ∀ χ : ℤ × H →+ AddCircle (1 : ℝ),
      ∃ (φH : H →+ ZMod m) (t : ℝ), charMinDist D χ = F φH t := by
    intro χ
    let χH : H →+ AddCircle (1 : ℝ) := {
      toFun := fun y => χ (0, y)
      map_zero' := map_zero χ
      map_add' := fun y₁ y₂ => by
        have h : ((0 : ℤ), y₁ + y₂) = (0, y₁) + (0, y₂) := by ext <;> simp
        rw [h, map_add]
    }
    obtain ⟨φH, hφH⟩ := finite_char_factors_zmod χH
    induction ht : χ (1, 0) using QuotientAddGroup.induction_on with
    | H t =>
      refine ⟨φH, t, ?_⟩
      have hχ_eq : χ = mkChar φH t := by
        ext ⟨n, y⟩
        have hsplit : (n, y) = n • ((1 : ℤ), (0 : H)) + (0, y) := by ext <;> simp
        have hz : n • (t : AddCircle (1 : ℝ)) = (((n : ℝ) * t : ℝ) : AddCircle (1 : ℝ)) := by
          change ((n • t : ℝ) : AddCircle (1 : ℝ)) = _
          rw [zsmul_eq_mul]
        have hy : χ (0, y) = zmodToAddCircle m (φH y) := hφH y
        calc χ (n, y) = χ (n • ((1 : ℤ), (0 : H)) + (0, y)) := congr_arg χ hsplit
          _ = n • χ (1, 0) + χ (0, y) := by rw [map_add, map_zsmul]
          _ = (((n : ℝ) * t : ℝ) : AddCircle (1 : ℝ)) + zmodToAddCircle m (φH y) := by rw [ht, hz, hy]
          _ = mkChar φH t (n, y) := rfl
      rw [hχ_eq, hmkChar_dist]
  -- For each `φH`, pick a rational maximizer `(a φH, N φH)`.
  have hrat_each : ∀ φH : H →+ ZMod m,
      ∃ p : ℤ × ℕ, 0 < p.2 ∧ ∀ t : ℝ, F φH t ≤ F φH ((p.1 : ℝ) / (p.2 : ℝ)) := by
    intro φH
    obtain ⟨a, N, hN, hmax⟩ := exists_rat_max_for_fixed_torsion_char D hD φH
    exact ⟨(a, N), hN, hmax⟩
  let bestP : (H →+ ZMod m) → ℤ × ℕ := fun φH => (hrat_each φH).choose
  have hbestP_pos : ∀ φH, 0 < (bestP φH).2 := fun φH => (hrat_each φH).choose_spec.1
  have hbestP_max : ∀ φH t, F φH t ≤ F φH (((bestP φH).1 : ℝ) / ((bestP φH).2 : ℝ)) :=
    fun φH => (hrat_each φH).choose_spec.2
  -- Maximize over the finite set `H →+ ZMod m`.
  have : Finite (H →+ ZMod m) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
  let : Fintype (H →+ ZMod m) := Fintype.ofFinite _
  obtain ⟨φ₀, _, hφ₀_max⟩ := Finset.exists_max_image (Finset.univ : Finset (H →+ ZMod m))
    (fun φH => F φH (((bestP φH).1 : ℝ) / ((bestP φH).2 : ℝ))) ⟨0, Finset.mem_univ _⟩
  let a : ℤ := (bestP φ₀).1
  let N : ℕ := (bestP φ₀).2
  have hN_pos : 0 < N := hbestP_pos φ₀
  have hN_ne : (N : ℝ) ≠ 0 := by exact_mod_cast hN_pos.ne'
  have hchar_eq_kappa : charMinDist D (mkChar φ₀ ((a : ℝ) / (N : ℝ))) = kappa D := by
    apply le_antisymm (charMinDist_le_kappa D _)
    apply kappa_le
    intro χ
    obtain ⟨φH, t, hχ⟩ := hdecomp χ
    rw [hχ, hmkChar_dist]
    exact le_trans (hbestP_max φH t) (hφ₀_max φH (Finset.mem_univ _))
  -- Factor `mkChar φ₀ (a / N)` through `ZMod (m * N)`.
  let M : ℕ := m * N
  have hM_pos : 0 < M := Nat.mul_pos hm_pos hN_pos
  have : NeZero M := ⟨hM_pos.ne'⟩
  have hMR : (M : ℝ) ≠ 0 := by exact_mod_cast hM_pos.ne'
  let φM : ℤ × H →+ ZMod M := {
    toFun := fun p => (((m : ℤ) * a * p.1 + (N : ℤ) * ((φ₀ p.2).val : ℤ) : ℤ) : ZMod M)
    map_zero' := by simp
    map_add' := fun p q => by
      have hval_add : (φ₀ (p.2 + q.2)).val = ((φ₀ p.2).val + (φ₀ q.2).val) % m := by
        rw [map_add, ZMod.val_add]
      have hdiv : ((φ₀ p.2).val + (φ₀ q.2).val) % m + m * (((φ₀ p.2).val + (φ₀ q.2).val) / m) =
          (φ₀ p.2).val + (φ₀ q.2).val := by
        have := Nat.mod_add_div ((φ₀ p.2).val + (φ₀ q.2).val) m; omega
      let k : ℕ := ((φ₀ p.2).val + (φ₀ q.2).val) / m
      have hdivZ : (((φ₀ p.2).val + (φ₀ q.2).val) % m : ℤ) + (m : ℤ) * (k : ℤ) =
          ((φ₀ p.2).val : ℤ) + ((φ₀ q.2).val : ℤ) := by exact_mod_cast hdiv
      have hZ : (m : ℤ) * a * (p.1 + q.1) + (N : ℤ) * ((φ₀ (p.2 + q.2)).val : ℤ) =
          ((m : ℤ) * a * p.1 + (N : ℤ) * ((φ₀ p.2).val : ℤ)) +
          ((m : ℤ) * a * q.1 + (N : ℤ) * ((φ₀ q.2).val : ℤ)) - (M : ℤ) * (k : ℤ) := by
        rw [hval_add]; dsimp only [M]; push_cast
        linear_combination (N : ℤ) * hdivZ
      change (((m : ℤ) * a * (p.1 + q.1) + (N : ℤ) * ((φ₀ (p.2 + q.2)).val : ℤ) : ℤ) : ZMod M) = _
      rw [hZ]
      push_cast
      simp only [ZMod.natCast_self, zero_mul, sub_zero]
  }
  have hφM_eq : (zmodToAddCircle M).comp φM = mkChar φ₀ ((a : ℝ) / (N : ℝ)) := by
    ext ⟨n, y⟩
    change zmodToAddCircle M (φM (n, y)) =
      (((n : ℝ) * ((a : ℝ) / (N : ℝ)) : ℝ) : AddCircle (1 : ℝ)) + zmodToAddCircle m (φ₀ y)
    dsimp only [zmodToAddCircle, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [← QuotientAddGroup.mk_add, QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
    let z : ℤ := (m : ℤ) * a * n + (N : ℤ) * ((φ₀ y).val : ℤ)
    have hval : ((z : ZMod M).val : ℤ) = z % (M : ℤ) := ZMod.val_intCast z
    refine ⟨z / (M : ℤ), ?_⟩
    simp only [zsmul_eq_mul, mul_one]
    have hdiv : (M : ℤ) * (z / (M : ℤ)) + z % (M : ℤ) = z := Int.mul_ediv_add_emod z (M : ℤ)
    have hdivR : (M : ℝ) * ((z / (M : ℤ) : ℤ) : ℝ) + (((z : ZMod M).val : ℕ) : ℝ) = (z : ℝ) := by
      have : (M : ℤ) * (z / (M : ℤ)) + ((z : ZMod M).val : ℤ) = z := by omega
      exact_mod_cast this
    have hzR : (z : ℝ) = (m : ℝ) * (a : ℝ) * (n : ℝ) + (N : ℝ) * ((φ₀ y).val : ℝ) := by
      dsimp only [z]; push_cast; ring
    have hMcast : (M : ℝ) = (m : ℝ) * (N : ℝ) := by dsimp only [M]; push_cast; rfl
    change ((z / (M : ℤ) : ℤ) : ℝ) =
      -(((z : ZMod M).val : ℝ) / (M : ℝ)) + ((n : ℝ) * ((a : ℝ) / (N : ℝ)) + ((φ₀ y).val : ℝ) / (m : ℝ))
    rw [hMcast] at hdivR ⊢
    field_simp [hmR.ne', hN_ne]
    nlinarith
  obtain ⟨Q, hQ, ψ, hψ_surj, hψ_eq⟩ := hom_zmod_factor_surjective φM
  refine ⟨Q, hQ, ψ, hψ_surj, ?_⟩
  have hcomp : (zmodToAddCircle Q).comp ψ = mkChar φ₀ ((a : ℝ) / (N : ℝ)) := by
    rw [← hφM_eq]
    ext p
    exact (hψ_eq p).symm
  rw [hcomp, hchar_eq_kappa]

/-- Existence of a finite-index periodic `D`-avoiding subset of `ℤ × H` whose density along EVERY
    Følner sequence converges to `κ(D)`. -/
theorem torsion_exists_optimal_periodic
    {H : Type*} [AddCommGroup H] [Fintype H] [DecidableEq H]
    (D : Finset (ℤ × H)) (hD : D.Nonempty) :
    ∃ (Q : ℕ) (_ : NeZero Q) (ψ : ℤ × H →+ ZMod Q) (K : ℕ),
      Function.Surjective ψ ∧
      K ≤ Q ∧
      (K : ℝ) / (Q : ℝ) = kappa D ∧
      Avoids D { x : ℤ × H | (ψ x).val < K } ∧
      ∀ (F : ℕ → Finset (ℤ × H)), IsFolner F →
        Tendsto
          (fun N => (((F N).filter (fun x => (ψ x).val < K)).card : ℝ) / ((F N).card : ℝ))
          atTop (nhds (kappa D)) := by
  obtain ⟨Q, hQ, ψ, hψ_surj, hκ⟩ := torsion_kappa_attained_rational D hD
  let K : ℕ := D.inf' hD (fun g => min (ψ g).val (Q - (ψ g).val))
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast NeZero.pos Q
  have hKQ : K ≤ Q := by
    obtain ⟨g, hg⟩ := hD
    exact le_trans (Finset.inf'_le _ hg) (le_trans (min_le_left _ _) (le_of_lt (ψ g).val_lt))
  have hK_eq : (K : ℝ) / (Q : ℝ) = charMinDist D ((zmodToAddCircle Q).comp ψ) := by
    apply le_antisymm
    · apply le_charMinDist hD
      intro g hg
      change (K : ℝ) / (Q : ℝ) ≤ circDistT (zmodToAddCircle Q (ψ g))
      rw [circDistT_zmodToAddCircle]
      apply div_le_div_of_nonneg_right _ hQpos.le
      exact_mod_cast Finset.inf'_le (fun g => min (ψ g).val (Q - (ψ g).val)) hg
    · obtain ⟨g, hg, hmin⟩ := Finset.exists_mem_eq_inf' hD (fun g => min (ψ g).val (Q - (ψ g).val))
      calc charMinDist D ((zmodToAddCircle Q).comp ψ)
          ≤ circDistT (zmodToAddCircle Q (ψ g)) := charMinDist_le hg
        _ = ((min (ψ g).val (Q - (ψ g).val) : ℕ) : ℝ) / (Q : ℝ) := circDistT_zmodToAddCircle _
        _ = (K : ℝ) / (Q : ℝ) := by rw [← hmin]
  refine ⟨Q, hQ, ψ, K, hψ_surj, hKQ, hK_eq.trans hκ, ?_, ?_⟩
  · apply levelSet_avoids D ψ K
    intro g hg
    rw [hK_eq]
    exact charMinDist_le hg
  · intro F hF
    rw [← hκ, ← hK_eq]
    exact levelSet_density_tendsto ψ hψ_surj K hKQ hF

/-! ### 2. Reusable Følner block-averaging upper bound -/

/-- General Følner averaging lemma: if every translate `x + W` of a nonempty finite window `W`
    intersects `A` in at most `B` points, then along every Følner sequence `F`,
    `∀ ε > 0, ∀ᶠ N, |A ∩ F N| / |F N| ≤ B / |W| + ε`. -/
lemma folner_avg_upper_bound {Γ : Type*} [AddCommGroup Γ] [DecidableEq Γ]
    (W : Finset Γ) (hW : W.Nonempty) (B : ℝ)
    (A : Set Γ) [DecidablePred (· ∈ A)]
    (hblock : ∀ x : Γ, (((W.image (fun w => x + w)).filter (· ∈ A)).card : ℝ) ≤ B)
    (F : ℕ → Finset Γ) (hF : IsFolner F) :
    ∀ ε > 0, ∀ᶠ N in atTop,
      (((F N).filter (· ∈ A)).card : ℝ) / ((F N).card : ℝ) ≤ B / (W.card : ℝ) + ε := by
  intro ε hε
  have hWpos : (0 : ℝ) < (W.card : ℝ) := by exact_mod_cast hW.card_pos
  have hstep : ∀ N : ℕ,
      (((F N).filter (· ∈ A)).card : ℝ) / ((F N).card : ℝ) ≤
      B / (W.card : ℝ) +
      (∑ w ∈ W, (((F N).filter (fun y => y + (-w) ∉ F N)).card : ℝ) / ((F N).card : ℝ)) / (W.card : ℝ) := by
    intro N
    have hFNpos : (0 : ℝ) < ((F N).card : ℝ) := by exact_mod_cast hF.1 N
    -- Double count `S = ∑ x ∈ F N, |(x + W) ∩ A|`.
    have hcard_shift : ∀ x : Γ,
        ((W.image (fun w => x + w)).filter (· ∈ A)).card =
        ∑ w ∈ W, (if x + w ∈ A then (1 : ℕ) else 0) := by
      intro x
      rw [Finset.filter_image, Finset.card_image_of_injOn (fun a _ b _ h => add_left_cancel h),
          Finset.card_filter]
    have hupper : (∑ w ∈ W, (((F N).filter (fun x => x + w ∈ A)).card : ℝ)) ≤ ((F N).card : ℝ) * B := by
      have hswap : (∑ w ∈ W, (((F N).filter (fun x => x + w ∈ A)).card : ℝ)) =
          ∑ x ∈ F N, (((W.image (fun w => x + w)).filter (· ∈ A)).card : ℝ) := by
        have hnat : ∑ w ∈ W, ((F N).filter (fun x => x + w ∈ A)).card =
            ∑ x ∈ F N, ((W.image (fun w => x + w)).filter (· ∈ A)).card := by
          simp_rw [hcard_shift, Finset.card_filter]
          exact Finset.sum_comm
        exact_mod_cast hnat
      rw [hswap]
      calc ∑ x ∈ F N, (((W.image (fun w => x + w)).filter (· ∈ A)).card : ℝ)
          ≤ ∑ _x ∈ F N, B := Finset.sum_le_sum (fun x _ => hblock x)
        _ = ((F N).card : ℝ) * B := by rw [Finset.sum_const, nsmul_eq_mul]
    have hlower : ∀ w ∈ W,
        (((F N).filter (· ∈ A)).card : ℝ) ≤
        (((F N).filter (fun x => x + w ∈ A)).card : ℝ) +
        (((F N).filter (fun y => y + (-w) ∉ F N)).card : ℝ) := by
      intro w _
      have hnat : ((F N).filter (· ∈ A)).card ≤
          ((F N).filter (fun x => x + w ∈ A)).card +
          ((F N).filter (fun y => y + (-w) ∉ F N)).card := by
        let S0 := (F N).filter (· ∈ A)
        let Sin := S0.filter (fun y => y + (-w) ∈ F N)
        let Sout := S0.filter (fun y => y + (-w) ∉ F N)
        have hpart : S0.card = Sin.card + Sout.card :=
          (Finset.card_filter_add_card_filter_not (s := S0) (p := fun y => y + (-w) ∈ F N)).symm
        have hin : Sin.card ≤ ((F N).filter (fun x => x + w ∈ A)).card := by
          have hinj : Set.InjOn (fun y => y + (-w)) (Sin : Set Γ) :=
            fun a _ b _ hab => add_right_cancel hab
          rw [← Finset.card_image_of_injOn hinj]
          apply Finset.card_le_card
          intro x hx
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
          simp only [Sin, S0, Finset.mem_filter] at hy ⊢
          exact ⟨hy.2, by rw [neg_add_cancel_right]; exact hy.1.2⟩
        have hout : Sout.card ≤ ((F N).filter (fun y => y + (-w) ∉ F N)).card := by
          apply Finset.card_le_card
          intro y hy
          simp only [Sout, S0, Finset.mem_filter] at hy ⊢
          exact ⟨hy.1.1, hy.2⟩
        change S0.card ≤ _
        omega
      exact_mod_cast hnat
    have hsum_low : (W.card : ℝ) * (((F N).filter (· ∈ A)).card : ℝ) ≤
        (∑ w ∈ W, (((F N).filter (fun x => x + w ∈ A)).card : ℝ)) +
        ∑ w ∈ W, (((F N).filter (fun y => y + (-w) ∉ F N)).card : ℝ) := by
      rw [← Finset.sum_add_distrib]
      calc (W.card : ℝ) * (((F N).filter (· ∈ A)).card : ℝ)
          = ∑ _w ∈ W, (((F N).filter (· ∈ A)).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ w ∈ W, ((((F N).filter (fun x => x + w ∈ A)).card : ℝ) +
                      (((F N).filter (fun y => y + (-w) ∉ F N)).card : ℝ)) :=
            Finset.sum_le_sum hlower
    have hcomb : (W.card : ℝ) * (((F N).filter (· ∈ A)).card : ℝ) ≤
        ((F N).card : ℝ) * B + ∑ w ∈ W, (((F N).filter (fun y => y + (-w) ∉ F N)).card : ℝ) := by
      linarith
    have hprod_pos : (0 : ℝ) < (W.card : ℝ) * ((F N).card : ℝ) := mul_pos hWpos hFNpos
    have hdiv := div_le_div_of_nonneg_right hcomb hprod_pos.le
    have hlhs : ((W.card : ℝ) * (((F N).filter (· ∈ A)).card : ℝ)) / ((W.card : ℝ) * ((F N).card : ℝ)) =
        (((F N).filter (· ∈ A)).card : ℝ) / ((F N).card : ℝ) := by
      field_simp [hWpos.ne', hFNpos.ne']
    have hrhs : (((F N).card : ℝ) * B + ∑ w ∈ W, (((F N).filter (fun y => y + (-w) ∉ F N)).card : ℝ)) /
        ((W.card : ℝ) * ((F N).card : ℝ)) =
        B / (W.card : ℝ) +
        (∑ w ∈ W, (((F N).filter (fun y => y + (-w) ∉ F N)).card : ℝ) / ((F N).card : ℝ)) / (W.card : ℝ) := by
      rw [← Finset.sum_div]
      field_simp [hWpos.ne', hFNpos.ne']
    rw [hlhs, hrhs] at hdiv
    exact hdiv
  have herr_tend : Tendsto
      (fun N => (∑ w ∈ W, (((F N).filter (fun y => y + (-w) ∉ F N)).card : ℝ) / ((F N).card : ℝ)) / (W.card : ℝ))
      atTop (nhds 0) := by
    have h1 := tendsto_finsetSum W (fun w _ => hF.2 (-w))
    simpa using h1.div_const (W.card : ℝ)
  have hev : ∀ᶠ N in atTop,
      (∑ w ∈ W, (((F N).filter (fun y => y + (-w) ∉ F N)).card : ℝ) / ((F N).card : ℝ)) / (W.card : ℝ) < ε :=
    (tendsto_order.mp herr_tend).2 ε hε
  filter_upwards [hev] with N hN
  linarith [hstep N]

/-! ### 3. General `ℤ × H` Theorem (removing sign, ordering, and surjectivity assumptions) -/

/-- Helper: general window bound on `ℤ × H` for sorted nonnegative `ℤ`-coordinates
    `d₀ ≥ d₁ ≥ d₂ ≥ 0` with `d₀ > 0` and all three elements nonzero (no surjectivity assumed). -/
private lemma torsion_window_bound_sorted
    {H : Type*} [AddCommGroup H] [Fintype H] [DecidableEq H]
    (d₀ d₁ d₂ : ℕ) (hd₀ : 0 < d₀) (_h10 : d₁ ≤ d₀) (h21 : d₂ ≤ d₁)
    (r₀ r₁ r₂ : H)
    (hnz₁ : ((d₁ : ℤ), r₁) ≠ 0) (hnz₂ : ((d₂ : ℤ), r₂) ≠ 0) :
    let D : Finset (ℤ × H) := {((d₀ : ℤ), r₀), ((d₁ : ℤ), r₁), ((d₂ : ℤ), r₂)}
    ∃ C : ℕ, ∀ (A : Set (ℤ × H)) [DecidablePred (· ∈ A)], Avoids D A →
      ∀ (N : ℕ) (a : ℤ),
        ((((Finset.Ico a (a + (N : ℤ))) ×ˢ (Finset.univ : Finset H)).filter (· ∈ A)).card : ℝ) ≤
          kappa D * (Fintype.card H : ℝ) * (N : ℝ) + (C : ℝ) := by
  classical
  intro D
  let g₀ : ℤ × H := ((d₀ : ℤ), r₀)
  let g₁ : ℤ × H := ((d₁ : ℤ), r₁)
  let g₂ : ℤ × H := ((d₂ : ℤ), r₂)
  let G₀ : AddSubgroup (ℤ × H) := AddSubgroup.closure ({g₀, g₁, g₂} : Set (ℤ × H))
  have hg₀_mem : g₀ ∈ G₀ := AddSubgroup.subset_closure (by simp)
  have hg₁_mem : g₁ ∈ G₀ := AddSubgroup.subset_closure (by simp)
  have hg₂_mem : g₂ ∈ G₀ := AddSubgroup.subset_closure (by simp)
  -- `g = gcd(d₀, gcd(d₁, d₂)) > 0`.
  let g12 : ℕ := Nat.gcd d₁ d₂
  let g : ℕ := Nat.gcd d₀ g12
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left g12 hd₀
  have hdvd₀ : g ∣ d₀ := Nat.gcd_dvd_left d₀ g12
  have hdvd₁ : g ∣ d₁ := dvd_trans (Nat.gcd_dvd_right d₀ g12) (Nat.gcd_dvd_left d₁ d₂)
  have hdvd₂ : g ∣ d₂ := dvd_trans (Nat.gcd_dvd_right d₀ g12) (Nat.gcd_dvd_right d₁ d₂)
  -- Construct `u ∈ G₀` with `u.1 = g` via Bézout.
  let c₀ : ℤ := Nat.gcdA d₀ g12
  let c₁ : ℤ := Nat.gcdB d₀ g12 * Nat.gcdA d₁ d₂
  let c₂ : ℤ := Nat.gcdB d₀ g12 * Nat.gcdB d₁ d₂
  let u : ℤ × H := c₀ • g₀ + c₁ • g₁ + c₂ • g₂
  have hu_mem : u ∈ G₀ := G₀.add_mem (G₀.add_mem (G₀.zsmul_mem hg₀_mem c₀) (G₀.zsmul_mem hg₁_mem c₁))
      (G₀.zsmul_mem hg₂_mem c₂)
  have hu_fst : u.1 = (g : ℤ) := by
    have h1 : (g : ℤ) = (d₀ : ℤ) * Nat.gcdA d₀ g12 + (g12 : ℤ) * Nat.gcdB d₀ g12 :=
      Nat.gcd_eq_gcd_ab d₀ g12
    have h2 : (g12 : ℤ) = (d₁ : ℤ) * Nat.gcdA d₁ d₂ + (d₂ : ℤ) * Nat.gcdB d₁ d₂ :=
      Nat.gcd_eq_gcd_ab d₁ d₂
    change c₀ * (d₀ : ℤ) + c₁ * (d₁ : ℤ) + c₂ * (d₂ : ℤ) = (g : ℤ)
    dsimp only [c₀, c₁, c₂]
    rw [h1, h2]; ring
  -- Every element of `G₀` has first coordinate divisible by `g`.
  have hg_dvd_G₀ : ∀ p ∈ G₀, (g : ℤ) ∣ p.1 := by
    let S : AddSubgroup (ℤ × H) := {
      carrier := { p : ℤ × H | (g : ℤ) ∣ p.1 }
      zero_mem' := dvd_zero _
      add_mem' := fun ha hb => dvd_add ha hb
      neg_mem' := fun ha => dvd_neg.mpr ha
    }
    have hle : G₀ ≤ S := by
      rw [AddSubgroup.closure_le]
      intro p hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl
      · exact Int.natCast_dvd_natCast.mpr hdvd₀
      · exact Int.natCast_dvd_natCast.mpr hdvd₁
      · exact Int.natCast_dvd_natCast.mpr hdvd₂
    exact fun p hp => hle hp
  -- Torsion kernel `K = {y : H | (0, y) ∈ G₀} ≤ H`.
  let K : AddSubgroup H := {
    carrier := { y : H | ((0 : ℤ), y) ∈ G₀ }
    zero_mem' := G₀.zero_mem
    add_mem' := fun {a b} ha hb => by
      have := G₀.add_mem ha hb; simpa using this
    neg_mem' := fun {a} ha => by
      have := G₀.neg_mem ha; simpa using this
  }
  -- Explicit isomorphism `iso : ℤ × K ≃+ G₀`.
  let isoTo : ℤ × K →+ G₀ := {
    toFun := fun ⟨n, y⟩ => ⟨n • u + (0, y.1), G₀.add_mem (G₀.zsmul_mem hu_mem n) y.2⟩
    map_zero' := by ext <;> simp
    map_add' := fun ⟨n₁, y₁⟩ ⟨n₂, y₂⟩ => by
      ext
      · change (n₁ + n₂) * u.1 + 0 = (n₁ * u.1 + 0) + (n₂ * u.1 + 0); ring
      · change (n₁ + n₂) • u.2 + (y₁.1 + y₂.1) = (n₁ • u.2 + y₁.1) + (n₂ • u.2 + y₂.1)
        rw [add_zsmul]; abel
  }
  let isoInv : G₀ → ℤ × K := fun ⟨p, hp⟩ =>
    let q := p.1 / (g : ℤ)
    (q, ⟨p.2 - q • u.2, by
      have hd := hg_dvd_G₀ p hp
      have hmul : q * (g : ℤ) = p.1 := Int.ediv_mul_cancel hd
      have hsub : ((0 : ℤ), p.2 - q • u.2) = p - q • u := by
        ext
        · change 0 = p.1 - q * u.1; rw [hu_fst, hmul, sub_self]
        · rfl
      change ((0 : ℤ), p.2 - q • u.2) ∈ G₀
      rw [hsub]
      exact G₀.sub_mem hp (G₀.zsmul_mem hu_mem q)⟩)
  let iso : ℤ × K ≃+ G₀ := {
    toFun := isoTo
    invFun := isoInv
    left_inv := fun ⟨n, y⟩ => by
      ext
      · change (n * u.1 + 0) / (g : ℤ) = n
        rw [add_zero, hu_fst, Int.mul_ediv_cancel _ (by exact_mod_cast hg_pos.ne')]
      · change (n • u.2 + y.1) - ((n * u.1 + 0) / (g : ℤ)) • u.2 = y.1
        rw [add_zero, hu_fst, Int.mul_ediv_cancel _ (by exact_mod_cast hg_pos.ne')]
        abel
    right_inv := fun ⟨p, hp⟩ => by
      ext
      · change (p.1 / (g : ℤ)) * u.1 + 0 = p.1
        rw [add_zero, hu_fst, Int.ediv_mul_cancel (hg_dvd_G₀ p hp)]
      · change (p.1 / (g : ℤ)) • u.2 + (p.2 - (p.1 / (g : ℤ)) • u.2) = p.2
        abel
    map_add' := isoTo.map_add'
  }
  -- `G₀` has finite index in `ℤ × H`.
  have hfin_quot : Finite ((ℤ × H) ⧸ G₀) := by
    let qsurj : Fin g × H → (ℤ × H) ⧸ G₀ := fun ⟨r, y⟩ => QuotientAddGroup.mk ((r.1 : ℤ), y)
    apply Finite.of_surjective qsurj
    intro z
    induction z using QuotientAddGroup.induction_on with
    | H p =>
      let q := p.1 / (g : ℤ)
      let r := (p.1 % (g : ℤ)).toNat
      have hr_nn : 0 ≤ p.1 % (g : ℤ) := Int.emod_nonneg p.1 (by exact_mod_cast hg_pos.ne')
      have hr_lt : r < g := by
        have hgZ : (0 : ℤ) < (g : ℤ) := by exact_mod_cast hg_pos
        have := Int.emod_lt_of_pos p.1 hgZ
        dsimp [r]; omega
      refine ⟨(⟨r, hr_lt⟩, p.2 - q • u.2), ?_⟩
      change (QuotientAddGroup.mk ((r : ℤ), p.2 - q • u.2) : (ℤ × H) ⧸ G₀) = QuotientAddGroup.mk p
      rw [QuotientAddGroup.eq]
      have hdiff : -((r : ℤ), p.2 - q • u.2) + p = q • u := by
        have hdiv : (g : ℤ) * q + p.1 % (g : ℤ) = p.1 := Int.mul_ediv_add_emod p.1 (g : ℤ)
        have hrcast : (r : ℤ) = p.1 % (g : ℤ) := Int.toNat_of_nonneg hr_nn
        ext
        · change -(r : ℤ) + p.1 = q * u.1; rw [hu_fst, hrcast]; linarith
        · change -(p.2 - q • u.2) + p.2 = q • u.2; abel
      rw [hdiff]
      exact G₀.zsmul_mem hu_mem q
  -- Pull `g₀, g₁, g₂` back to `ℤ × K`.
  let d'₀ : ℕ := d₀ / g
  let d'₁ : ℕ := d₁ / g
  let d'₂ : ℕ := d₂ / g
  have hd'₀_pos : 0 < d'₀ := Nat.div_pos (Nat.le_of_dvd hd₀ hdvd₀) hg_pos
  let a₀ : ℤ × K := iso.symm ⟨g₀, hg₀_mem⟩
  let a₁ : ℤ × K := iso.symm ⟨g₁, hg₁_mem⟩
  let a₂ : ℤ × K := iso.symm ⟨g₂, hg₂_mem⟩
  have ha₀_fst : a₀.1 = (d'₀ : ℤ) := by
    change (d₀ : ℤ) / (g : ℤ) = ((d₀ / g : ℕ) : ℤ); exact (Int.natCast_ediv d₀ g).symm
  have ha₁_fst : a₁.1 = (d'₁ : ℤ) := by
    change (d₁ : ℤ) / (g : ℤ) = ((d₁ / g : ℕ) : ℤ); exact (Int.natCast_ediv d₁ g).symm
  have ha₂_fst : a₂.1 = (d'₂ : ℤ) := by
    change (d₂ : ℤ) / (g : ℤ) = ((d₂ / g : ℕ) : ℤ); exact (Int.natCast_ediv d₂ g).symm
  let r'₀ : K := a₀.2
  let r'₁ : K := a₁.2
  let r'₂ : K := a₂.2
  have ha₀_eq : a₀ = ((d'₀ : ℤ), r'₀) := Prod.ext ha₀_fst rfl
  have ha₁_eq : a₁ = ((d'₁ : ℤ), r'₁) := Prod.ext ha₁_fst rfl
  have ha₂_eq : a₂ = ((d'₂ : ℤ), r'₂) := Prod.ext ha₂_fst rfl
  let D_K : Finset (ℤ × K) := {a₀, a₁, a₂}
  -- `kappa D_K ≤ kappa D` by `extend_char_of_finite_quotient`.
  have hkappa_le : kappa D_K ≤ kappa D := by
    apply kappa_le
    intro χK
    let χG : G₀ →+ AddCircle (1 : ℝ) := χK.comp iso.symm.toAddMonoidHom
    obtain ⟨χ, hχ⟩ := extend_char_of_finite_quotient G₀ χG
    have hdist : charMinDist D_K χK = charMinDist D χ := by
      have h0 : χ g₀ = χK a₀ := hχ ⟨g₀, hg₀_mem⟩
      have h1 : χ g₁ = χK a₁ := hχ ⟨g₁, hg₁_mem⟩
      have h2 : χ g₂ = χK a₂ := hχ ⟨g₂, hg₂_mem⟩
      have hneK : D_K.Nonempty := by simp [D_K]
      have hneD : D.Nonempty := by simp [D]
      apply le_antisymm
      · apply le_charMinDist hneD
        intro x hx
        simp only [D, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · rw [h0]; exact charMinDist_le (by simp [D_K])
        · rw [h1]; exact charMinDist_le (by simp [D_K])
        · rw [h2]; exact charMinDist_le (by simp [D_K])
      · apply le_charMinDist hneK
        intro x hx
        simp only [D_K, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · rw [← h0]; exact charMinDist_le (by simp [D, g₀])
        · rw [← h1]; exact charMinDist_le (by simp [D, g₁])
        · rw [← h2]; exact charMinDist_le (by simp [D, g₂])
    rw [hdist]
    exact charMinDist_le_kappa D χ
  -- Surjectivity of `x : Fin 3 → ℤ ↦ x 0 • a₀ + x 1 • a₁ + x 2 • a₂` onto `ℤ × K`.
  have hsurj_K : Function.Surjective (fun x : Fin 3 → ℤ =>
      (x 0 * (d'₀ : ℤ) + x 1 * (d'₁ : ℤ) + x 2 * (d'₂ : ℤ),
       x 0 • r'₀ + x 1 • r'₁ + x 2 • r'₂)) := by
    let φ3 : (Fin 3 → ℤ) →+ ℤ × H := {
      toFun := fun x => x 0 • g₀ + x 1 • g₁ + x 2 • g₂
      map_zero' := by simp
      map_add' := fun x y => by simp only [Pi.add_apply, add_zsmul]; abel
    }
    have hG₀_le : G₀ ≤ φ3.range := by
      rw [AddSubgroup.closure_le]
      intro p hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl
      · exact ⟨Pi.single 0 1, by simp [φ3]⟩
      · exact ⟨Pi.single 1 1, by simp [φ3]⟩
      · exact ⟨Pi.single 2 1, by simp [φ3]⟩
    intro z
    obtain ⟨x, hx⟩ := hG₀_le (iso z).2
    refine ⟨x, ?_⟩
    have hφ3_mem : φ3 x ∈ G₀ :=
      G₀.add_mem (G₀.add_mem (G₀.zsmul_mem hg₀_mem (x 0)) (G₀.zsmul_mem hg₁_mem (x 1)))
        (G₀.zsmul_mem hg₂_mem (x 2))
    have hxG : (⟨φ3 x, hφ3_mem⟩ : G₀) = iso z := Subtype.ext hx
    have hmap : iso.symm ⟨φ3 x, hφ3_mem⟩ = z := by rw [hxG, iso.symm_apply_apply]
    have hsplit : (⟨φ3 x, hφ3_mem⟩ : G₀) =
        x 0 • (⟨g₀, hg₀_mem⟩ : G₀) + x 1 • (⟨g₁, hg₁_mem⟩ : G₀) + x 2 • (⟨g₂, hg₂_mem⟩ : G₀) := by
      ext <;> rfl
    rw [hsplit, map_add, map_add, map_zsmul, map_zsmul, map_zsmul] at hmap
    change x 0 • a₀ + x 1 • a₁ + x 2 • a₂ = z at hmap
    rw [ha₀_eq, ha₁_eq, ha₂_eq] at hmap
    exact hmap
  -- Dispatch to Subcase 3a / 3b / 3c on `ℤ × K` to obtain a uniform constant `C_K`.
  have hK_bound : ∃ C_K : ℕ, ∀ (B : Set (ℤ × K)) [DecidablePred (· ∈ B)], Avoids D_K B →
      ∀ (M : ℕ) (b : ℤ),
        ((((Finset.Ico b (b + (M : ℤ))) ×ˢ (Finset.univ : Finset K)).filter (· ∈ B)).card : ℝ) ≤
          kappa D_K * (Fintype.card K : ℝ) * (M : ℝ) + (Fintype.card K : ℝ) * (C_K : ℝ) := by
    by_cases hd'₂_pos : 0 < d'₂
    · have hd'₁_pos : 0 < d'₁ := Nat.lt_of_lt_of_le hd'₂_pos (Nat.div_le_div_right h21)
      let dvec : Fin 3 → ℕ := ![d'₀, d'₁, d'₂]
      let rvec : Fin 3 → K := ![r'₀, r'₁, r'₂]
      have hdvec_pos : ∀ i : Fin 3, 0 < dvec i := by
        intro i; rcases fin3_cases i with rfl | rfl | rfl <;> assumption
      have hD_eq : fin3Triple dvec rvec = D_K := by
        dsimp only [fin3Triple, D_K, dvec, rvec]
        rw [ha₀_eq, ha₁_eq, ha₂_eq]; rfl
      refine ⟨d'₀ + d'₁ + d'₂, fun B _ hB M b => ?_⟩
      rw [← hD_eq] at hB ⊢
      exact steppedTorus_window_bound dvec hdvec_pos rvec (by simpa [dvec, rvec] using hsurj_K) B hB M b
    · have hd'₂_zero : d'₂ = 0 := Nat.eq_zero_of_not_pos hd'₂_pos
      by_cases hd'₁_pos : 0 < d'₁
      · have hD_eq : cylTriple d'₀ d'₁ r'₀ r'₁ r'₂ = D_K := by
          ext p
          simp only [cylTriple, D_K, Finset.mem_insert, Finset.mem_singleton]
          rw [ha₀_eq, ha₁_eq, ha₂_eq, hd'₂_zero]; simp
        have hsurj_cyl : Function.Surjective (fun x : Fin 3 → ℤ =>
            (x 0 * (d'₀ : ℤ) + x 1 * (d'₁ : ℤ), x 0 • r'₀ + x 1 • r'₁ + x 2 • r'₂)) := by
          simpa [hd'₂_zero] using hsurj_K
        refine ⟨d'₀ + d'₁, fun B _ hB M b => ?_⟩
        rw [← hD_eq] at hB ⊢
        exact cyl3b_window_bound d'₀ d'₁ hd'₀_pos hd'₁_pos r'₀ r'₁ r'₂ hsurj_cyl B hB M b
      · -- Subcase 3c: `d'₁ = d'₂ = 0`, hence `d₁ = d₂ = 0`, `g = d₀`, `d'₀ = 1`.
        have hd'₁_zero : d'₁ = 0 := Nat.eq_zero_of_not_pos hd'₁_pos
        have hd₁_zero : d₁ = 0 := by
          have := Nat.mul_div_cancel' hdvd₁; rw [show d₁ / g = d'₁ from rfl, hd'₁_zero, mul_zero] at this; exact this.symm
        have hd₂_zero : d₂ = 0 := by
          have := Nat.mul_div_cancel' hdvd₂; rw [show d₂ / g = d'₂ from rfl, hd'₂_zero, mul_zero] at this; exact this.symm
        have hg_eq : g = d₀ := by dsimp [g, g12]; rw [hd₁_zero, hd₂_zero]; simp
        have hd'₀_one : d'₀ = 1 := by dsimp [d'₀]; rw [hg_eq, Nat.div_self hd₀]
        have hr'₁_ne : r'₁ ≠ 0 := by
          intro hr
          have ha10 : a₁ = 0 := by rw [ha₁_eq, hd'₁_zero, hr]; rfl
          have hg10 : (⟨g₁, hg₁_mem⟩ : G₀) = 0 := by
            simpa [a₁] using (iso.symm.map_eq_zero_iff.mp ha10)
          exact hnz₁ (congr_arg Subtype.val hg10)
        have hr'₂_ne : r'₂ ≠ 0 := by
          intro hr
          have ha20 : a₂ = 0 := by rw [ha₂_eq, hd'₂_zero, hr]; rfl
          have hg20 : (⟨g₂, hg₂_mem⟩ : G₀) = 0 := by
            simpa [a₂] using (iso.symm.map_eq_zero_iff.mp ha20)
          exact hnz₂ (congr_arg Subtype.val hg20)
        have hD_eq : ({((1 : ℤ), r'₀), ((0 : ℤ), r'₁), ((0 : ℤ), r'₂)} : Finset (ℤ × K)) = D_K := by
          ext p
          simp only [D_K, Finset.mem_insert, Finset.mem_singleton]
          rw [ha₀_eq, ha₁_eq, ha₂_eq, hd'₀_one, hd'₁_zero, hd'₂_zero]; simp
        refine ⟨0, fun B _ hB M b => ?_⟩
        rw [← hD_eq] at hB ⊢
        have h3c := subcase3c_window_bound r'₀ r'₁ r'₂ hr'₁_ne hr'₂_ne B hB M b
        simpa using h3c
  obtain ⟨C_K, hC_K⟩ := hK_bound
  -- Coset sum back to `ℤ × H` over `(r, c) : Fin g × (H ⧸ K)`.
  refine ⟨Fintype.card H * g * (C_K + 1), fun A _ hA N a => ?_⟩
  let rep : (H ⧸ K) → H := Quotient.out
  have hrep : ∀ c : H ⧸ K, (QuotientAddGroup.mk (rep c) : H ⧸ K) = c := Quotient.out_eq
  let M : ℕ := N / g + 1
  let boxK : Finset (ℤ × K) := (Finset.Ico (0 : ℤ) (M : ℤ)) ×ˢ (Finset.univ : Finset K)
  let shift : Fin g × (H ⧸ K) → (ℤ × K) → (ℤ × H) := fun ⟨r, c⟩ p =>
    (a + (r.1 : ℤ), rep c) + (iso p).1
  let Brc : Fin g × (H ⧸ K) → Set (ℤ × K) := fun rc => { p : ℤ × K | shift rc p ∈ A }
  have hBrc_av : ∀ rc : Fin g × (H ⧸ K), Avoids D_K (Brc rc) := by
    intro rc p hp q hq hdiff
    apply hA (shift rc p) hp (shift rc q) hq
    have hsub : shift rc p - shift rc q = (iso (p - q)).1 := by
      dsimp only [shift]
      rw [add_sub_add_left_eq_sub, map_sub]; rfl
    rw [hsub]
    simp only [D_K, Finset.mem_insert, Finset.mem_singleton] at hdiff
    rcases hdiff with h | h | h
    · rw [h]; dsimp only [a₀]; rw [iso.apply_symm_apply]; simp [D, g₀]
    · rw [h]; dsimp only [a₁]; rw [iso.apply_symm_apply]; simp [D, g₁]
    · rw [h]; dsimp only [a₂]; rw [iso.apply_symm_apply]; simp [D, g₂]
  have hcover : ((Finset.Ico a (a + (N : ℤ))) ×ˢ (Finset.univ : Finset H)).filter (· ∈ A) ⊆
      Finset.univ.biUnion (fun rc : Fin g × (H ⧸ K) => (boxK.filter (· ∈ Brc rc)).image (shift rc)) := by
    rintro ⟨t, y⟩ hmem
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Ico, Finset.mem_univ, and_true] at hmem
    rcases hmem with ⟨⟨ht1, ht2⟩, hAty⟩
    let dt : ℕ := (t - a).toNat
    have hdt_lt : dt < N := by omega
    have hdt_cast : (dt : ℤ) = t - a := Int.toNat_of_nonneg (by omega)
    let q : ℕ := dt / g
    let r : ℕ := dt % g
    have hr_lt : r < g := Nat.mod_lt dt hg_pos
    have hq_lt : q < M := by
      have : dt / g ≤ N / g := Nat.div_le_div_right (le_of_lt hdt_lt)
      dsimp [q, M]; omega
    let w : H := y - (q : ℤ) • u.2
    let c : H ⧸ K := QuotientAddGroup.mk w
    have hwK : w - rep c ∈ K := by
      rw [← quotientAddGroup_mk_eq_zero]
      change (QuotientAddGroup.mk w : H ⧸ K) - QuotientAddGroup.mk (rep c) = 0
      rw [hrep c, sub_self]
    let z : K := ⟨w - rep c, hwK⟩
    refine Finset.mem_biUnion.mpr ⟨(⟨r, hr_lt⟩, c), Finset.mem_univ _, ?_⟩
    refine Finset.mem_image.mpr ⟨((q : ℤ), z), ?_, ?_⟩
    · have hsh : shift (⟨r, hr_lt⟩, c) ((q : ℤ), z) = (t, y) := by
        dsimp only [shift, iso, isoTo, AddEquiv.coe_mk, Equiv.coe_fn_mk, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
        ext
        · change (a + (r : ℤ)) + ((q : ℤ) * u.1 + 0) = t
          rw [add_zero, hu_fst]
          have hdiv : r + g * q = dt := Nat.mod_add_div dt g
          have hdivZ : (r : ℤ) + (g : ℤ) * (q : ℤ) = (dt : ℤ) := by exact_mod_cast hdiv
          linarith
        · change rep c + ((q : ℤ) • u.2 + (w - rep c)) = y
          dsimp only [w]; abel
      refine Finset.mem_filter.mpr ⟨?_, ?_⟩
      · simp only [boxK, Finset.mem_product, Finset.mem_Ico, Finset.mem_univ, and_true]
        exact ⟨Int.natCast_nonneg q, Int.ofNat_lt.mpr hq_lt⟩
      · change shift (⟨r, hr_lt⟩, c) ((q : ℤ), z) ∈ A
        rw [hsh]; exact hAty
    · dsimp only [shift, iso, isoTo, AddEquiv.coe_mk, Equiv.coe_fn_mk, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      ext
      · change (a + (r : ℤ)) + ((q : ℤ) * u.1 + 0) = t
        rw [add_zero, hu_fst]
        have hdiv : r + g * q = dt := Nat.mod_add_div dt g
        have hdivZ : (r : ℤ) + (g : ℤ) * (q : ℤ) = (dt : ℤ) := by exact_mod_cast hdiv
        linarith
      · change rep c + ((q : ℤ) • u.2 + (w - rep c)) = y
        dsimp only [w]; abel
  have hcard_le_sum : (((((Finset.Ico a (a + (N : ℤ))) ×ˢ (Finset.univ : Finset H)).filter (· ∈ A)).card : ℕ) : ℝ) ≤
      ∑ rc : Fin g × (H ⧸ K), ((boxK.filter (· ∈ Brc rc)).card : ℝ) := by
    have hnat : (((Finset.Ico a (a + (N : ℤ))) ×ˢ (Finset.univ : Finset H)).filter (· ∈ A)).card ≤
        ∑ rc : Fin g × (H ⧸ K), (boxK.filter (· ∈ Brc rc)).card := by
      calc (((Finset.Ico a (a + (N : ℤ))) ×ˢ (Finset.univ : Finset H)).filter (· ∈ A)).card
          ≤ (Finset.univ.biUnion (fun rc : Fin g × (H ⧸ K) =>
              (boxK.filter (· ∈ Brc rc)).image (shift rc))).card := Finset.card_le_card hcover
        _ ≤ ∑ rc : Fin g × (H ⧸ K), ((boxK.filter (· ∈ Brc rc)).image (shift rc)).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ rc : Fin g × (H ⧸ K), (boxK.filter (· ∈ Brc rc)).card :=
            Finset.sum_le_sum (fun rc _ => Finset.card_image_le)
    exact_mod_cast hnat
  have hcard_H : Fintype.card K * Fintype.card (H ⧸ K) = Fintype.card H := by
    have h := AddSubgroup.card_mul_index K
    simpa [Nat.card_eq_fintype_card, AddSubgroup.index] using h
  have hcard_HR : (Fintype.card K : ℝ) * (Fintype.card (H ⧸ K) : ℝ) = (Fintype.card H : ℝ) := by
    exact_mod_cast hcard_H
  have hmul_div : (g : ℝ) * ((N / g : ℕ) : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast Nat.mul_div_le N g
  have hM_cast : (M : ℝ) = ((N / g : ℕ) : ℝ) + 1 := by dsimp [M]; push_cast; rfl
  have hk_nn : 0 ≤ kappa D_K := kappa_nonneg D_K
  have hk_le1 : kappa D_K ≤ 1 := le_trans (kappa_le_half D_K) (by norm_num)
  calc ((((Finset.Ico a (a + (N : ℤ))) ×ˢ (Finset.univ : Finset H)).filter (· ∈ A)).card : ℝ)
      ≤ ∑ rc : Fin g × (H ⧸ K), ((boxK.filter (· ∈ Brc rc)).card : ℝ) := hcard_le_sum
    _ ≤ ∑ _rc : Fin g × (H ⧸ K),
          (kappa D_K * (Fintype.card K : ℝ) * (M : ℝ) + (Fintype.card K : ℝ) * (C_K : ℝ)) := by
        apply Finset.sum_le_sum
        intro rc _
        simpa [boxK] using hC_K (Brc rc) (hBrc_av rc) M 0
    _ = ((g : ℝ) * (Fintype.card (H ⧸ K) : ℝ)) *
          (kappa D_K * (Fintype.card K : ℝ) * (M : ℝ) + (Fintype.card K : ℝ) * (C_K : ℝ)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
        push_cast; rfl
    _ = kappa D_K * (Fintype.card H : ℝ) * ((g : ℝ) * ((N / g : ℕ) : ℝ) + (g : ℝ)) +
          (Fintype.card H : ℝ) * (g : ℝ) * (C_K : ℝ) := by
        rw [hM_cast]; linear_combination
          (kappa D_K * (g : ℝ) * (((N / g : ℕ) : ℝ) + 1) + (g : ℝ) * (C_K : ℝ)) * hcard_HR
    _ ≤ kappa D * (Fintype.card H : ℝ) * (N : ℝ) +
          ((Fintype.card H * g * (C_K + 1) : ℕ) : ℝ) := by
        push_cast
        have hH_nn : (0 : ℝ) ≤ (Fintype.card H : ℝ) := by positivity
        have hg_nn : (0 : ℝ) ≤ (g : ℝ) := by positivity
        have hN_nn : (0 : ℝ) ≤ (N : ℝ) := by positivity
        have h1 : kappa D_K * (Fintype.card H : ℝ) * ((g : ℝ) * ((N / g : ℕ) : ℝ)) ≤
            kappa D_K * (Fintype.card H : ℝ) * (N : ℝ) :=
          mul_le_mul_of_nonneg_left hmul_div (mul_nonneg hk_nn hH_nn)
        have h2 : kappa D_K * (Fintype.card H : ℝ) * (N : ℝ) ≤
            kappa D * (Fintype.card H : ℝ) * (N : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hkappa_le hH_nn) hN_nn
        have h3 : kappa D_K * (Fintype.card H : ℝ) * (g : ℝ) ≤ 1 * (Fintype.card H : ℝ) * (g : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk_le1 hH_nn) hg_nn
        linarith

private lemma finset3_perm_acb {α : Type*} [DecidableEq α] (a b c : α) :
    ({a, c, b} : Finset α) = {a, b, c} := by
  ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

private lemma finset3_perm_bac {α : Type*} [DecidableEq α] (a b c : α) :
    ({b, a, c} : Finset α) = {a, b, c} := by
  ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

private lemma finset3_perm_bca {α : Type*} [DecidableEq α] (a b c : α) :
    ({b, c, a} : Finset α) = {a, b, c} := by
  ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

private lemma finset3_perm_cab {α : Type*} [DecidableEq α] (a b c : α) :
    ({c, a, b} : Finset α) = {a, b, c} := by
  ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

private lemma finset3_perm_cba {α : Type*} [DecidableEq α] (a b c : α) :
    ({c, b, a} : Finset α) = {a, b, c} := by
  ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

/-- General window bound on `ℤ × H` for ANY finite abelian `H` and ANY three nonzero elements
    `g₀, g₁, g₂ : ℤ × H` with at least one nonzero `ℤ`-coordinate. -/
theorem torsion_haralambis_window_bound
    {H : Type*} [AddCommGroup H] [Fintype H] [DecidableEq H]
    (g₀ g₁ g₂ : ℤ × H) (h0 : g₀ ≠ 0) (h1 : g₁ ≠ 0) (h2 : g₂ ≠ 0)
    (hinf : g₀.1 ≠ 0 ∨ g₁.1 ≠ 0 ∨ g₂.1 ≠ 0) :
    let D : Finset (ℤ × H) := {g₀, g₁, g₂}
    ∃ C : ℕ, ∀ (A : Set (ℤ × H)) [DecidablePred (· ∈ A)], Avoids D A →
      ∀ (N : ℕ) (a : ℤ),
        ((((Finset.Ico a (a + (N : ℤ))) ×ˢ (Finset.univ : Finset H)).filter (· ∈ A)).card : ℝ) ≤
          kappa D * (Fintype.card H : ℝ) * (N : ℝ) + (C : ℝ) := by
  classical
  intro D
  -- Flip signs so every `ℤ`-coordinate is nonnegative.
  let flip : ℤ × H → ℤ × H := fun p => if 0 ≤ p.1 then p else -p
  have hflip_nn : ∀ p : ℤ × H, 0 ≤ (flip p).1 := fun p => by
    dsimp [flip]; split_ifs with h
    · exact h
    · simp only [Prod.fst_neg]; omega
  have hflip_ne : ∀ p : ℤ × H, p ≠ 0 → flip p ≠ 0 := fun p hp => by
    dsimp [flip]; split_ifs; · exact hp
    · exact neg_ne_zero.mpr hp
  have hflip_fst : ∀ p : ℤ × H, p.1 ≠ 0 → 0 < (flip p).1 := fun p hp => by
    dsimp [flip]; split_ifs with h
    · omega
    · simp only [Prod.fst_neg]; omega
  let f₀ := flip g₀; let f₁ := flip g₁; let f₂ := flip g₂
  have hf_equiv : ∀ (x₀ x₁ x₂ : ℤ × H),
      ({x₀, x₁, x₂} : Finset (ℤ × H)) = {f₀, f₁, f₂} →
      (∀ A : Set (ℤ × H), Avoids D A → Avoids ({x₀, x₁, x₂} : Finset (ℤ × H)) A) ∧
      kappa ({x₀, x₁, x₂} : Finset (ℤ × H)) = kappa D := by
    intro x₀ x₁ x₂ hset
    rw [hset]
    have hmem1 : ∀ x ∈ ({f₀, f₁, f₂} : Finset (ℤ × H)), x ∈ D ∨ -x ∈ D := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · dsimp only [f₀, flip]; split_ifs <;> [exact Or.inl (by simp [D]); exact Or.inr (by simp [D])]
      · dsimp only [f₁, flip]; split_ifs <;> [exact Or.inl (by simp [D]); exact Or.inr (by simp [D])]
      · dsimp only [f₂, flip]; split_ifs <;> [exact Or.inl (by simp [D]); exact Or.inr (by simp [D])]
    have hmem2 : ∀ x ∈ D, x ∈ ({f₀, f₁, f₂} : Finset (ℤ × H)) ∨ -x ∈ ({f₀, f₁, f₂} : Finset (ℤ × H)) := by
      intro x hx
      simp only [D, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with hx | hx | hx
      · rw [hx]; by_cases h : 0 ≤ g₀.1
        · exact Or.inl (by simp [f₀, flip, h])
        · exact Or.inr (by simp [f₀, flip, h])
      · rw [hx]; by_cases h : 0 ≤ g₁.1
        · exact Or.inl (by simp [f₁, flip, h])
        · exact Or.inr (by simp [f₁, flip, h])
      · rw [hx]; by_cases h : 0 ≤ g₂.1
        · exact Or.inl (by simp [f₂, flip, h])
        · exact Or.inr (by simp [f₂, flip, h])
    refine ⟨fun A hA a ha b hb hdiff => ?_, kappa_congr_neg _ D hmem1 hmem2⟩
    rcases hmem1 (a - b) hdiff with h | h
    · exact hA a ha b hb h
    · exact hA b hb a ha (by simpa [neg_sub] using h)
  -- Sort `f₀, f₁, f₂` in decreasing order of `.1`.
  have hsort : ∃ x₀ x₁ x₂ : ℤ × H,
      ({x₀, x₁, x₂} : Finset (ℤ × H)) = {f₀, f₁, f₂} ∧
      0 < x₀.1 ∧ x₁.1 ≤ x₀.1 ∧ x₂.1 ≤ x₁.1 ∧ 0 ≤ x₂.1 ∧ x₁ ≠ 0 ∧ x₂ ≠ 0 := by
    have hnn0 := hflip_nn g₀; have hnn1 := hflip_nn g₁; have hnn2 := hflip_nn g₂
    have hne0 := hflip_ne g₀ h0; have hne1 := hflip_ne g₁ h1; have hne2 := hflip_ne g₂ h2
    have hpos_any : 0 < f₀.1 ∨ 0 < f₁.1 ∨ 0 < f₂.1 := by
      rcases hinf with h | h | h
      · exact Or.inl (hflip_fst g₀ h)
      · exact Or.inr (Or.inl (hflip_fst g₁ h))
      · exact Or.inr (Or.inr (hflip_fst g₂ h))
    rcases le_total f₁.1 f₀.1 with h10 | h01
    · rcases le_total f₂.1 f₁.1 with h21 | h12
      · exact ⟨f₀, f₁, f₂, rfl, by omega, h10, h21, hnn2, hne1, hne2⟩
      · rcases le_total f₂.1 f₀.1 with h20 | h02
        · exact ⟨f₀, f₂, f₁, finset3_perm_acb f₀ f₁ f₂, by omega, h20, h12, hnn1, hne2, hne1⟩
        · exact ⟨f₂, f₀, f₁, finset3_perm_cab f₀ f₁ f₂, by omega, h02, h10, hnn1, hne0, hne1⟩
    · rcases le_total f₂.1 f₀.1 with h20 | h02
      · exact ⟨f₁, f₀, f₂, finset3_perm_bac f₀ f₁ f₂, by omega, h01, h20, hnn2, hne0, hne2⟩
      · rcases le_total f₂.1 f₁.1 with h21 | h12
        · exact ⟨f₁, f₂, f₀, finset3_perm_bca f₀ f₁ f₂, by omega, h21, h02, hnn0, hne2, hne0⟩
        · exact ⟨f₂, f₁, f₀, finset3_perm_cba f₀ f₁ f₂, by omega, h12, h01, hnn0, hne1, hne0⟩
  obtain ⟨x₀, x₁, x₂, hset, hx0_pos, hx10, hx21, hx2_nn, hx1_ne, hx2_ne⟩ := hsort
  obtain ⟨hAv_imp, hκ_eq⟩ := hf_equiv x₀ x₁ x₂ hset
  have hx0_cast : ((x₀.1.toNat : ℤ), x₀.2) = x₀ := by ext; exact Int.toNat_of_nonneg (by omega); rfl
  have hx1_cast : ((x₁.1.toNat : ℤ), x₁.2) = x₁ := by ext; exact Int.toNat_of_nonneg (by omega); rfl
  have hx2_cast : ((x₂.1.toNat : ℤ), x₂.2) = x₂ := by ext; exact Int.toNat_of_nonneg (by omega); rfl
  obtain ⟨C, hC⟩ := torsion_window_bound_sorted x₀.1.toNat x₁.1.toNat x₂.1.toNat
    (by omega) (by omega) (by omega) x₀.2 x₁.2 x₂.2
    (by rwa [hx1_cast]) (by rwa [hx2_cast])
  refine ⟨C, fun A _ hA N a => ?_⟩
  have hD_eq : ({((x₀.1.toNat : ℤ), x₀.2), ((x₁.1.toNat : ℤ), x₁.2), ((x₂.1.toNat : ℤ), x₂.2)} : Finset (ℤ × H)) =
      {x₀, x₁, x₂} := by rw [hx0_cast, hx1_cast, hx2_cast]
  have hbound := hC A (by rw [hD_eq]; exact hAv_imp A hA) N a
  rwa [hD_eq, hκ_eq] at hbound

/-- **Main Rank-2 Torsion Theorem (`ℤ × H`, every Følner sequence):**
    For every finite abelian group `H` and every three nonzero differences `g₀, g₁, g₂ : ℤ × H`
    with at least one nonzero `ℤ`-coordinate:
    1. Every `D`-avoiding set `A` has asymptotic upper density `≤ κ(D)` along EVERY Følner sequence `F`.
    2. There exists a rational character factoring through a surjective `ψ : ℤ × H →+ ZMod Q`
       whose level set `{x | (ψ x).val < K}` is `D`-avoiding and has exact density converging to `κ(D)`
       along EVERY Følner sequence `F`. -/
theorem torsion_haralambis_folner_main
    {H : Type*} [AddCommGroup H] [Fintype H] [DecidableEq H]
    (g₀ g₁ g₂ : ℤ × H) (h0 : g₀ ≠ 0) (h1 : g₁ ≠ 0) (h2 : g₂ ≠ 0)
    (hinf : g₀.1 ≠ 0 ∨ g₁.1 ≠ 0 ∨ g₂.1 ≠ 0) :
    let D : Finset (ℤ × H) := {g₀, g₁, g₂}
    (∀ (A : Set (ℤ × H)) [DecidablePred (· ∈ A)], Avoids D A →
      ∀ (F : ℕ → Finset (ℤ × H)), IsFolner F →
        ∀ ε > 0, ∀ᶠ N in atTop,
          (((F N).filter (· ∈ A)).card : ℝ) / ((F N).card : ℝ) ≤ kappa D + ε) ∧
    (∃ (Q : ℕ) (_ : NeZero Q) (ψ : ℤ × H →+ ZMod Q) (K : ℕ),
      Function.Surjective ψ ∧
      K ≤ Q ∧
      (K : ℝ) / (Q : ℝ) = kappa D ∧
      Avoids D { x : ℤ × H | (ψ x).val < K } ∧
      ∀ (F : ℕ → Finset (ℤ × H)), IsFolner F →
        Tendsto
          (fun N => (((F N).filter (fun x => (ψ x).val < K)).card : ℝ) / ((F N).card : ℝ))
          atTop (nhds (kappa D))) := by
  intro D
  refine ⟨?_, torsion_exists_optimal_periodic D (by simp [D])⟩
  obtain ⟨C, hC⟩ := torsion_haralambis_window_bound g₀ g₁ g₂ h0 h1 h2 hinf
  intro A _ hA F hF ε hε
  have hHpos : (0 : ℝ) < (Fintype.card H : ℝ) := by exact_mod_cast Fintype.card_pos (α := H)
  -- Pick `M ≥ 1` so `C / (|H| * M) < ε / 2`.
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt ((2 * (C : ℝ)) / (ε * (Fintype.card H : ℝ)))
  let M : ℕ := max 1 M₀
  have hM_pos : 0 < M := lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 M₀)
  have hMR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
  have hC_small : (C : ℝ) / ((Fintype.card H : ℝ) * (M : ℝ)) < ε / 2 := by
    have hMgt : (2 * (C : ℝ)) / (ε * (Fintype.card H : ℝ)) < (M : ℝ) :=
      lt_of_lt_of_le hM₀ (by exact_mod_cast le_max_right 1 M₀)
    have hden1 : 0 < ε * (Fintype.card H : ℝ) := mul_pos hε hHpos
    have h1 := (div_lt_iff₀ hden1).mp hMgt
    rw [div_lt_iff₀ (mul_pos hHpos hMR)]
    linarith
  let W : Finset (ℤ × H) := (Finset.Ico (0 : ℤ) (M : ℤ)) ×ˢ (Finset.univ : Finset H)
  have hW_card : W.card = M * Fintype.card H := by
    rw [Finset.card_product, Int.card_Ico, sub_zero, Int.toNat_natCast, Finset.card_univ]
  have hW_ne : W.Nonempty := Finset.card_pos.mp (by rw [hW_card]; exact Nat.mul_pos hM_pos Fintype.card_pos)
  have hblock : ∀ x : ℤ × H,
      (((W.image (fun w => x + w)).filter (· ∈ A)).card : ℝ) ≤
        kappa D * (Fintype.card H : ℝ) * (M : ℝ) + (C : ℝ) := by
    rintro ⟨a, h⟩
    have himg : W.image (fun w => ((a, h) : ℤ × H) + w) =
        (Finset.Ico a (a + (M : ℤ))) ×ˢ (Finset.univ : Finset H) := by
      ext ⟨t, y⟩
      simp only [W, Finset.mem_image, Finset.mem_product, Finset.mem_Ico, Finset.mem_univ, and_true]
      constructor
      · rintro ⟨⟨s, z⟩, ⟨hs1, hs2⟩, heq⟩
        simp only [Prod.mk_add_mk, Prod.mk.injEq] at heq
        omega
      · rintro ⟨ht1, ht2⟩
        refine ⟨(t - a, y - h), ⟨by omega, by omega⟩, ?_⟩
        ext <;> simp
    rw [himg]
    exact hC A hA M a
  have havg := folner_avg_upper_bound W hW_ne (kappa D * (Fintype.card H : ℝ) * (M : ℝ) + (C : ℝ))
    A hblock F hF (ε / 2) (half_pos hε)
  have hW_cast : (W.card : ℝ) = (Fintype.card H : ℝ) * (M : ℝ) := by
    rw [hW_card]; push_cast; ring
  have hdiv_eq : (kappa D * (Fintype.card H : ℝ) * (M : ℝ) + (C : ℝ)) / (W.card : ℝ) =
      kappa D + (C : ℝ) / ((Fintype.card H : ℝ) * (M : ℝ)) := by
    rw [hW_cast, add_div]
    have hHM : (Fintype.card H : ℝ) * (M : ℝ) ≠ 0 := (mul_pos hHpos hMR).ne'
    congr 1; field_simp [hHM]
  filter_upwards [havg] with N hN
  rw [hdiv_eq] at hN
  linarith

/-! ### 4. Case 1 (`rank(Λ) = 0`, `Γ = ℤ³`) and Case 2 (`rank(Λ) = 1`, `Γ = ℤ³ / ℤ m`) -/

/-- **Case 1 (`rank(Λ) = 0`):** On `ℤ³ = Fin 3 → ℤ` with `D = {e₀, e₁, e₂}`,
    `κ(D) = 1/2`, every `D`-avoiding set has asymptotic upper density `≤ 1/2` along every
    Følner sequence, and the parity character yields a periodic `D`-avoiding set of density `1/2`. -/
theorem rank_zero_three_diff :
    let D : Finset (Fin 3 → ℤ) := {Pi.single 0 1, Pi.single 1 1, Pi.single 2 1}
    kappa D = 1 / 2 ∧
    (∀ (A : Set (Fin 3 → ℤ)) [DecidablePred (· ∈ A)], Avoids D A →
      ∀ (F : ℕ → Finset (Fin 3 → ℤ)), IsFolner F →
        ∀ ε > 0, ∀ᶠ N in atTop,
          (((F N).filter (· ∈ A)).card : ℝ) / ((F N).card : ℝ) ≤ 1 / 2 + ε) ∧
    (∃ (φ : (Fin 3 → ℤ) →+ ZMod 2),
      Function.Surjective φ ∧
      Avoids D { x | (φ x).val < 1 } ∧
      ∀ (F : ℕ → Finset (Fin 3 → ℤ)), IsFolner F →
        Tendsto
          (fun N => (((F N).filter (fun x => (φ x).val < 1)).card : ℝ) / ((F N).card : ℝ))
          atTop (nhds (1 / 2 : ℝ))) := by
  intro D
  let φ : (Fin 3 → ℤ) →+ ZMod 2 := {
    toFun := fun x => ((x 0 + x 1 + x 2 : ℤ) : ZMod 2)
    map_zero' := by simp
    map_add' := fun x y => by simp only [Pi.add_apply]; push_cast; ring
  }
  have hφ_surj : Function.Surjective φ := by
    intro r
    refine ⟨Pi.single 0 (r.val : ℤ), ?_⟩
    simp [φ]
  have hφ_D : ∀ g ∈ D, ((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) ≤ circDistT (zmodToAddCircle 2 (φ g)) := by
    intro g hg
    have hv1 : (1 : ZMod 2).val = 1 := rfl
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl | rfl
    · have h1 : φ (Pi.single 0 1) = (1 : ZMod 2) := by simp [φ]
      rw [h1, circDistT_zmodToAddCircle, hv1]; norm_num
    · have h1 : φ (Pi.single 1 1) = (1 : ZMod 2) := by simp [φ]
      rw [h1, circDistT_zmodToAddCircle, hv1]; norm_num
    · have h1 : φ (Pi.single 2 1) = (1 : ZMod 2) := by simp [φ]
      rw [h1, circDistT_zmodToAddCircle, hv1]; norm_num
  have hκ : kappa D = 1 / 2 := by
    apply le_antisymm (kappa_le_half D)
    refine le_trans ?_ (charMinDist_le_kappa D ((zmodToAddCircle 2).comp φ))
    apply le_charMinDist (by simp [D])
    intro g hg
    simpa using hφ_D g hg
  refine ⟨hκ, ?_, φ, hφ_surj, levelSet_avoids D φ 1 hφ_D, ?_⟩
  · intro A _ hA F hF ε hε
    let W : Finset (Fin 3 → ℤ) := {0, Pi.single 0 1}
    have hne01 : (0 : Fin 3 → ℤ) ≠ Pi.single 0 1 := fun h => by
      have := congr_fun h 0; simp at this
    have hW_card : W.card = 2 := Finset.card_pair hne01
    have hblock : ∀ x : Fin 3 → ℤ,
        (((W.image (fun w => x + w)).filter (· ∈ A)).card : ℝ) ≤ 1 := by
      intro x
      have hle : ((W.image (fun w => x + w)).filter (· ∈ A)).card ≤ 1 := by
        by_contra hgt
        push Not at hgt
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hgt
        simp only [W, Finset.mem_filter, Finset.mem_image, Finset.mem_insert,
          Finset.mem_singleton] at ha hb
        rcases ha.1 with ⟨_, rfl | rfl, rfl⟩ <;> rcases hb.1 with ⟨_, rfl | rfl, rfl⟩
        · exact hab rfl
        · exact hA _ hb.2 _ ha.2 (by simp [D])
        · exact hA _ ha.2 _ hb.2 (by simp [D])
        · exact hab rfl
      exact_mod_cast hle
    have havg := folner_avg_upper_bound W (by simp [W]) 1 A hblock F hF ε hε
    simpa [hW_card] using havg
  · intro F hF
    simpa using levelSet_density_tendsto φ hφ_surj 1 (by norm_num) hF

private def sgnInt (z : ℤ) : ℤ := if 0 ≤ z then 1 else -1

private lemma sgnInt_mul_natAbs (z : ℤ) : sgnInt z * (z.natAbs : ℤ) = z := by
  dsimp [sgnInt]; split_ifs with h
  · rw [one_mul, Int.natAbs_of_nonneg h]
  · rw [neg_one_mul, Int.ofNat_natAbs_of_nonpos (by omega), neg_neg]

private lemma sgnInt_mul_self (z : ℤ) : sgnInt z * z = (z.natAbs : ℤ) := by
  dsimp [sgnInt]; split_ifs with h
  · rw [one_mul, Int.natAbs_of_nonneg h]
  · rw [neg_one_mul, Int.ofNat_natAbs_of_nonpos (by omega)]

private lemma sgnInt_sq (z : ℤ) : sgnInt z * sgnInt z = 1 := by
  dsimp [sgnInt]; split_ifs <;> norm_num

/-- Helper 1 for Case 2: `k ≥ 2`, exact `κ(D) = ⌊k/2⌋ / k`, and periodic optimal avoiding set. -/
private lemma rank_one_kappa_and_periodic
    (m : Fin 3 → ℤ) (hm_ne : m ≠ 0)
    (hm_nz : ∀ i : Fin 3, (QuotientAddGroup.mk (Pi.single i 1) : (Fin 3 → ℤ) ⧸ AddSubgroup.zmultiples m) ≠ 0) :
    let Γ := (Fin 3 → ℤ) ⧸ AddSubgroup.zmultiples m
    let q : (Fin 3 → ℤ) →+ Γ := QuotientAddGroup.mk' (AddSubgroup.zmultiples m)
    let D : Finset Γ := {q (Pi.single 0 1), q (Pi.single 1 1), q (Pi.single 2 1)}
    let k : ℕ := (m 0).natAbs + (m 1).natAbs + (m 2).natAbs
    2 ≤ k ∧
    kappa D = ((k / 2 : ℕ) : ℝ) / (k : ℝ) ∧
    (∃ (Q : ℕ) (_ : NeZero Q) (ψ : Γ →+ ZMod Q) (K : ℕ),
      Function.Surjective ψ ∧
      K ≤ Q ∧
      (K : ℝ) / (Q : ℝ) = ((k / 2 : ℕ) : ℝ) / (k : ℝ) ∧
      Avoids D { x : Γ | (ψ x).val < K } ∧
      ∀ (F : ℕ → Finset Γ), IsFolner F →
        Tendsto
          (fun N => (((F N).filter (fun x => (ψ x).val < K)).card : ℝ) / ((F N).card : ℝ))
          atTop (nhds (((k / 2 : ℕ) : ℝ) / (k : ℝ)))) := by
  classical
  intro Γ q D k
  let a₀ : ℕ := (m 0).natAbs
  let a₁ : ℕ := (m 1).natAbs
  let a₂ : ℕ := (m 2).natAbs
  have hk_ge2 : 2 ≤ k := by
    by_contra hlt
    have hk_ne0 : k ≠ 0 := by
      intro hk0
      apply hm_ne; ext i
      rcases fin3_cases i with rfl | rfl | rfl <;>
        exact Int.natAbs_eq_zero.mp (by dsimp [k] at hk0; omega)
    have hk1 : k = 1 := by omega
    have hcase : (a₀ = 1 ∧ a₁ = 0 ∧ a₂ = 0) ∨ (a₀ = 0 ∧ a₁ = 1 ∧ a₂ = 0) ∨ (a₀ = 0 ∧ a₁ = 0 ∧ a₂ = 1) := by
      dsimp [k, a₀, a₁, a₂] at hk1 ⊢; omega
    have hsingle : ∀ i : Fin 3, (m i).natAbs = 1 → (∀ j ≠ i, m j = 0) → False := by
      intro i hi hj
      apply hm_nz i
      rw [quotientAddGroup_mk_eq_zero, AddSubgroup.mem_zmultiples_iff]
      refine ⟨sgnInt (m i), ?_⟩
      ext j
      rw [Pi.smul_apply, zsmul_eq_mul, Int.cast_id]
      by_cases hji : j = i
      · subst hji; rw [Pi.single_eq_same, sgnInt_mul_self, hi]; rfl
      · rw [hj j hji, mul_zero, Pi.single_eq_of_ne hji]
    rcases hcase with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
    · exact hsingle 0 h0 (fun j hj => by
        rcases fin3_cases j with rfl | rfl | rfl
        · exact absurd rfl hj
        · exact Int.natAbs_eq_zero.mp h1
        · exact Int.natAbs_eq_zero.mp h2)
    · exact hsingle 1 h1 (fun j hj => by
        rcases fin3_cases j with rfl | rfl | rfl
        · exact Int.natAbs_eq_zero.mp h0
        · exact absurd rfl hj
        · exact Int.natAbs_eq_zero.mp h2)
    · exact hsingle 2 h2 (fun j hj => by
        rcases fin3_cases j with rfl | rfl | rfl
        · exact Int.natAbs_eq_zero.mp h0
        · exact Int.natAbs_eq_zero.mp h1
        · exact absurd rfl hj)
  have hk_pos : 0 < k := by omega
  have : NeZero k := ⟨hk_pos.ne'⟩
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
  let φ0 : (Fin 3 → ℤ) →+ ZMod k := {
    toFun := fun x => (((k / 2 : ℕ) : ℤ) * (sgnInt (m 0) * x 0 + sgnInt (m 1) * x 1 + sgnInt (m 2) * x 2) : ZMod k)
    map_zero' := by simp
    map_add' := fun x y => by simp only [Pi.add_apply]; push_cast; ring
  }
  have hφ0_ker : AddSubgroup.zmultiples m ≤ φ0.ker := by
    intro v hv
    obtain ⟨c, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hv
    change φ0 (c • m) = 0
    have hsum : sgnInt (m 0) * ((c • m) 0) + sgnInt (m 1) * ((c • m) 1) + sgnInt (m 2) * ((c • m) 2) = c * (k : ℤ) := by
      simp only [Pi.smul_apply, zsmul_eq_mul, Int.cast_id]
      have h0 : sgnInt (m 0) * (c * m 0) = c * (a₀ : ℤ) := by rw [← mul_left_comm, sgnInt_mul_self]
      have h1 : sgnInt (m 1) * (c * m 1) = c * (a₁ : ℤ) := by rw [← mul_left_comm, sgnInt_mul_self]
      have h2 : sgnInt (m 2) * (c * m 2) = c * (a₂ : ℤ) := by rw [← mul_left_comm, sgnInt_mul_self]
      rw [h0, h1, h2]; dsimp [k, a₀, a₁, a₂]; push_cast; ring
    have hsumZ : ((sgnInt (m 0) * (c • m) 0 + sgnInt (m 1) * (c • m) 1 + sgnInt (m 2) * (c • m) 2 : ℤ) : ZMod k) = 0 := by
      rw [hsum]; push_cast; simp only [ZMod.natCast_self, mul_zero]
    push_cast at hsumZ
    change (((k / 2 : ℕ) : ℤ) : ZMod k) *
      (((sgnInt (m 0) : ZMod k) * ((c • m) 0 : ZMod k) +
        (sgnInt (m 1) : ZMod k) * ((c • m) 1 : ZMod k) +
        (sgnInt (m 2) : ZMod k) * ((c • m) 2 : ZMod k))) = 0
    rw [hsumZ, mul_zero]
  let φ : Γ →+ ZMod k := QuotientAddGroup.lift (AddSubgroup.zmultiples m) φ0 hφ0_ker
  have hφ_D : ∀ g ∈ D, circDistT (zmodToAddCircle k (φ g)) = ((k / 2 : ℕ) : ℝ) / (k : ℝ) := by
    intro g hg
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at hg
    have heval : ∀ i : Fin 3, circDistT (zmodToAddCircle k (φ (q (Pi.single i 1)))) =
        ((k / 2 : ℕ) : ℝ) / (k : ℝ) := by
      intro i
      have hval : φ (q (Pi.single i 1)) = ((sgnInt (m i) * ((k / 2 : ℕ) : ℤ)) : ZMod k) := by
        change φ0 (Pi.single i 1) = _
        rcases fin3_cases i with rfl | rfl | rfl <;>
        · dsimp only [φ0, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
          simp [Pi.single_eq_same, Pi.single_eq_of_ne]
          ring
      rw [hval]
      have hneg_eq : circDistT (zmodToAddCircle k ((sgnInt (m i) * ((k / 2 : ℕ) : ℤ)) : ZMod k)) =
          circDistT (zmodToAddCircle k (((k / 2 : ℕ) : ZMod k))) := by
        dsimp only [sgnInt]; split_ifs
        · simp only [Int.cast_one, Int.cast_natCast, one_mul]
        · simp only [Int.cast_neg, Int.cast_one, Int.cast_natCast, neg_one_mul, map_neg, circDistT_neg]
      rw [hneg_eq, circDistT_zmodToAddCircle]
      have hlt : k / 2 < k := Nat.div_lt_self hk_pos (by norm_num)
      rw [ZMod.val_natCast_of_lt hlt, min_eq_left (by omega)]
    rcases hg with rfl | rfl | rfl
    · exact heval 0
    · exact heval 1
    · exact heval 2
  have hκ : kappa D = ((k / 2 : ℕ) : ℝ) / (k : ℝ) := by
    apply le_antisymm
    · apply kappa_le
      intro χ
      by_cases heven : k % 2 = 0
      · have hhalf : ((k / 2 : ℕ) : ℝ) / (k : ℝ) = 1 / 2 := by
          have hk2 : 2 * (k / 2) = k := by omega
          have hk2R : 2 * ((k / 2 : ℕ) : ℝ) = (k : ℝ) := by exact_mod_cast hk2
          field_simp [hkR.ne']; linarith
        rw [hhalf]; exact charMinDist_le_half D χ
      · by_contra hgt
        push Not at hgt
        have hlift : ∀ i : Fin 3, ∃ x : ℝ,
            (x : AddCircle (1 : ℝ)) = χ (q (sgnInt (m i) • Pi.single i 1)) ∧
            |x - 1 / 2| < 1 / (2 * (k : ℝ)) := by
          intro i
          induction hz : χ (q (sgnInt (m i) • Pi.single i 1)) using QuotientAddGroup.induction_on with
          | H y =>
            let x : ℝ := y - (Int.floor y : ℝ)
            have hx0 : 0 ≤ x := Int.fract_nonneg y
            have hx1 : x < 1 := Int.fract_lt_one y
            have hx_eq : (x : AddCircle (1 : ℝ)) = (y : AddCircle (1 : ℝ)) := by
              rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
              refine ⟨Int.floor y, ?_⟩
              dsimp only [x]; simp only [zsmul_eq_mul, mul_one]; ring
            have hdist_ge : ((k / 2 : ℕ) : ℝ) / (k : ℝ) < circDist x := by
              have hmem : q (Pi.single i 1) ∈ D := by
                rcases fin3_cases i with rfl | rfl | rfl <;> simp [D]
              have hcd : circDist x = circDistT (χ (q (Pi.single i 1))) := by
                rw [← circDistT_coe, hx_eq, ← hz, map_zsmul, map_zsmul]
                dsimp only [sgnInt]; split_ifs <;> simp [circDistT_neg]
              rw [hcd]
              exact lt_of_lt_of_le hgt (charMinDist_le hmem)
            have hk_odd : 2 * (k / 2) + 1 = k := by omega
            have hfrac : ((k / 2 : ℕ) : ℝ) / (k : ℝ) = 1 / 2 - 1 / (2 * (k : ℝ)) := by
              have hkR2 : 2 * ((k / 2 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast hk_odd
              field_simp [hkR.ne']; linarith
            rw [hfrac] at hdist_ge
            refine ⟨x, hx_eq, ?_⟩
            rw [abs_lt]
            by_cases hxh : x ≤ 1 / 2
            · rw [circDist_eq_of_mem_Icc_zero_half hx0 hxh] at hdist_ge
              constructor <;> linarith
            · have hsub : circDist x = 1 - x := by
                have h1 : circDist x = circDist (x - 1) := by simpa using circDist_add_int (x - 1) 1
                rw [h1, circDist_eq_neg_of_mem_Icc_neg_half_zero (by linarith) (by linarith)]; ring
              rw [hsub] at hdist_ge
              constructor <;> linarith
        obtain ⟨x₀, hx₀, hd₀⟩ := hlift 0
        obtain ⟨x₁, hx₁, hd₁⟩ := hlift 1
        obtain ⟨x₂, hx₂, hd₂⟩ := hlift 2
        have hnsmul : ∀ (n : ℕ) (r : ℝ),
            (((n : ℝ) * r : ℝ) : AddCircle (1 : ℝ)) = n • (r : AddCircle (1 : ℝ)) := fun n r => by
          change (((n : ℝ) * r : ℝ) : AddCircle (1 : ℝ)) = ((n • r : ℝ) : AddCircle (1 : ℝ))
          rw [nsmul_eq_mul]
        have hsum_zero : (((a₀ : ℝ) * x₀ + (a₁ : ℝ) * x₁ + (a₂ : ℝ) * x₂ : ℝ) : AddCircle (1 : ℝ)) = 0 := by
          rw [QuotientAddGroup.mk_add, QuotientAddGroup.mk_add, hnsmul, hnsmul, hnsmul, hx₀, hx₁, hx₂]
          have hpull : a₀ • χ (q (sgnInt (m 0) • Pi.single 0 1)) +
              a₁ • χ (q (sgnInt (m 1) • Pi.single 1 1)) +
              a₂ • χ (q (sgnInt (m 2) • Pi.single 2 1)) =
              χ (q (a₀ • (sgnInt (m 0) • Pi.single 0 1) +
                    a₁ • (sgnInt (m 1) • Pi.single 1 1) +
                    a₂ • (sgnInt (m 2) • Pi.single 2 1))) := by
            simp only [map_add, map_nsmul]
          rw [hpull]
          have hm_eq : a₀ • (sgnInt (m 0) • (Pi.single 0 1 : Fin 3 → ℤ)) +
              a₁ • (sgnInt (m 1) • Pi.single 1 1) + a₂ • (sgnInt (m 2) • Pi.single 2 1) = m := by
            ext i; rcases fin3_cases i with rfl | rfl | rfl <;>
            · simp only [Pi.add_apply, Pi.smul_apply]
              simp only [Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 1),
                Pi.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 0),
                Pi.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 2),
                Pi.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 0),
                Pi.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 2),
                Pi.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 1),
                smul_zero, add_zero, zero_add, nsmul_eq_mul, zsmul_eq_mul, mul_one]
              rw [mul_comm]; exact sgnInt_mul_natAbs _
          rw [hm_eq]
          have hqm : q m = 0 := quotientAddGroup_mk_eq_zero.mpr (AddSubgroup.mem_zmultiples m)
          rw [hqm, map_zero]
        obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp (quotientAddGroup_mk_eq_zero.mp hsum_zero)
        have hsum_eq : (a₀ : ℝ) * x₀ + (a₁ : ℝ) * x₁ + (a₂ : ℝ) * x₂ = (n : ℝ) := by
          simpa [zsmul_eq_mul] using hn.symm
        have hk_sum : (a₀ : ℝ) + (a₁ : ℝ) + (a₂ : ℝ) = (k : ℝ) := by
          dsimp [k, a₀, a₁, a₂]; push_cast; rfl
        have hdiff : |(n : ℝ) - (k : ℝ) / 2| < 1 / 2 := by
          have heq : (n : ℝ) - (k : ℝ) / 2 =
              (a₀ : ℝ) * (x₀ - 1 / 2) + (a₁ : ℝ) * (x₁ - 1 / 2) + (a₂ : ℝ) * (x₂ - 1 / 2) := by
            rw [← hsum_eq, ← hk_sum]; ring
          rw [heq]
          have htri : |(a₀ : ℝ) * (x₀ - 1 / 2) + (a₁ : ℝ) * (x₁ - 1 / 2) + (a₂ : ℝ) * (x₂ - 1 / 2)| ≤
              (a₀ : ℝ) * |x₀ - 1 / 2| + (a₁ : ℝ) * |x₁ - 1 / 2| + (a₂ : ℝ) * |x₂ - 1 / 2| := by
            have ha0 : 0 ≤ (a₀ : ℝ) := by positivity
            have ha1 : 0 ≤ (a₁ : ℝ) := by positivity
            have ha2 : 0 ≤ (a₂ : ℝ) := by positivity
            calc |(a₀ : ℝ) * (x₀ - 1 / 2) + (a₁ : ℝ) * (x₁ - 1 / 2) + (a₂ : ℝ) * (x₂ - 1 / 2)|
                ≤ |(a₀ : ℝ) * (x₀ - 1 / 2) + (a₁ : ℝ) * (x₁ - 1 / 2)| + |(a₂ : ℝ) * (x₂ - 1 / 2)| := abs_add_le _ _
              _ ≤ |(a₀ : ℝ) * (x₀ - 1 / 2)| + |(a₁ : ℝ) * (x₁ - 1 / 2)| + |(a₂ : ℝ) * (x₂ - 1 / 2)| :=
                  add_le_add (abs_add_le _ _) le_rfl
              _ = (a₀ : ℝ) * |x₀ - 1 / 2| + (a₁ : ℝ) * |x₁ - 1 / 2| + (a₂ : ℝ) * |x₂ - 1 / 2| := by
                  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg ha0, abs_of_nonneg ha1, abs_of_nonneg ha2]
          have hstrict : (a₀ : ℝ) * |x₀ - 1 / 2| + (a₁ : ℝ) * |x₁ - 1 / 2| + (a₂ : ℝ) * |x₂ - 1 / 2| <
              ((a₀ : ℝ) + (a₁ : ℝ) + (a₂ : ℝ)) * (1 / (2 * (k : ℝ))) := by
            have hpos_one : 0 < a₀ ∨ 0 < a₁ ∨ 0 < a₂ := by dsimp [k, a₀, a₁, a₂] at hk_pos; omega
            have h0 : (a₀ : ℝ) * |x₀ - 1 / 2| ≤ (a₀ : ℝ) * (1 / (2 * (k : ℝ))) :=
              mul_le_mul_of_nonneg_left hd₀.le (by positivity)
            have h1 : (a₁ : ℝ) * |x₁ - 1 / 2| ≤ (a₁ : ℝ) * (1 / (2 * (k : ℝ))) :=
              mul_le_mul_of_nonneg_left hd₁.le (by positivity)
            have h2 : (a₂ : ℝ) * |x₂ - 1 / 2| ≤ (a₂ : ℝ) * (1 / (2 * (k : ℝ))) :=
              mul_le_mul_of_nonneg_left hd₂.le (by positivity)
            rcases hpos_one with ha | ha | ha
            · have hs : (a₀ : ℝ) * |x₀ - 1 / 2| < (a₀ : ℝ) * (1 / (2 * (k : ℝ))) :=
                mul_lt_mul_of_pos_left hd₀ (by exact_mod_cast ha)
              linarith
            · have hs : (a₁ : ℝ) * |x₁ - 1 / 2| < (a₁ : ℝ) * (1 / (2 * (k : ℝ))) :=
                mul_lt_mul_of_pos_left hd₁ (by exact_mod_cast ha)
              linarith
            · have hs : (a₂ : ℝ) * |x₂ - 1 / 2| < (a₂ : ℝ) * (1 / (2 * (k : ℝ))) :=
                mul_lt_mul_of_pos_left hd₂ (by exact_mod_cast ha)
              linarith
          have hrhs : ((a₀ : ℝ) + (a₁ : ℝ) + (a₂ : ℝ)) * (1 / (2 * (k : ℝ))) = 1 / 2 := by
            rw [hk_sum]; field_simp [hkR.ne']
          linarith
        have h2n : |(2 * n - (k : ℤ) : ℝ)| < 1 := by
          have : (2 * n - (k : ℤ) : ℝ) = 2 * ((n : ℝ) - (k : ℝ) / 2) := by push_cast; ring
          rw [this, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          linarith
        have h2nZ : 2 * n = (k : ℤ) := by
          have hlo : -1 < (2 * n - (k : ℤ) : ℝ) := (abs_lt.mp h2n).1
          have hhi : (2 * n - (k : ℤ) : ℝ) < 1 := (abs_lt.mp h2n).2
          have hloZ : (-1 : ℤ) < 2 * n - (k : ℤ) := by exact_mod_cast hlo
          have hhiZ : 2 * n - (k : ℤ) < (1 : ℤ) := by exact_mod_cast hhi
          omega
        omega
    · refine le_trans ?_ (charMinDist_le_kappa D ((zmodToAddCircle k).comp φ))
      apply le_charMinDist (by simp [D])
      intro g hg
      rw [show ((zmodToAddCircle k).comp φ) g = zmodToAddCircle k (φ g) from rfl, hφ_D g hg]
  obtain ⟨Q, hQ, ψ, hψ_surj, hψ_eq⟩ := hom_zmod_factor_surjective φ
  let K : ℕ := D.inf' (by simp [D]) (fun g => min (ψ g).val (Q - (ψ g).val))
  have hKQ : K ≤ Q := le_trans (Finset.inf'_le _ (by simp [D]))
    (le_trans (min_le_left _ _) (le_of_lt (ψ (q (Pi.single 0 1))).val_lt))
  have hK_eq : (K : ℝ) / (Q : ℝ) = ((k / 2 : ℕ) : ℝ) / (k : ℝ) := by
    have hconst : ∀ g ∈ D, ((min (ψ g).val (Q - (ψ g).val) : ℕ) : ℝ) / (Q : ℝ) =
        ((k / 2 : ℕ) : ℝ) / (k : ℝ) := by
      intro g hg
      rw [← circDistT_zmodToAddCircle, ← hψ_eq g, hφ_D g hg]
    obtain ⟨g, hg, hmin⟩ := Finset.exists_mem_eq_inf' (by simp [D] : D.Nonempty)
      (fun g => min (ψ g).val (Q - (ψ g).val))
    dsimp only [K]; rw [hmin]; exact hconst g hg
  refine ⟨hk_ge2, hκ, Q, hQ, ψ, K, hψ_surj, hKQ, hK_eq, ?_, ?_⟩
  · apply levelSet_avoids D ψ K
    intro g hg
    rw [hK_eq, ← hψ_eq g, hφ_D g hg]
  · intro F hF
    rw [← hK_eq]
    exact levelSet_density_tendsto ψ hψ_surj K hKQ hF

/-- Helper 2 for Case 2: direct `k`-cycle prefix-sum averaging upper bound along any Følner sequence. -/
private lemma rank_one_cycle_upper_bound
    (m : Fin 3 → ℤ) (hk_pos : 0 < (m 0).natAbs + (m 1).natAbs + (m 2).natAbs) :
    let Γ := (Fin 3 → ℤ) ⧸ AddSubgroup.zmultiples m
    let q : (Fin 3 → ℤ) →+ Γ := QuotientAddGroup.mk' (AddSubgroup.zmultiples m)
    let D : Finset Γ := {q (Pi.single 0 1), q (Pi.single 1 1), q (Pi.single 2 1)}
    let k : ℕ := (m 0).natAbs + (m 1).natAbs + (m 2).natAbs
    ∀ (A : Set Γ) [DecidablePred (· ∈ A)], Avoids D A →
      ∀ (F : ℕ → Finset Γ), IsFolner F →
        ∀ ε > 0, ∀ᶠ N in atTop,
          (((F N).filter (· ∈ A)).card : ℝ) / ((F N).card : ℝ) ≤ ((k / 2 : ℕ) : ℝ) / (k : ℝ) + ε := by
  classical
  intro Γ q D k A _ hA F hF ε hε
  let a₀ : ℕ := (m 0).natAbs
  let a₁ : ℕ := (m 1).natAbs
  let a₂ : ℕ := (m 2).natAbs
  -- Recursive prefix sums `P : ℕ → (Fin 3 → ℤ)` of `a₀` steps of `sgn(m 0) e₀`, `a₁` of `sgn(m 1) e₁`, `a₂` of `sgn(m 2) e₂`.
  let stepIdx : ℕ → Fin 3 := fun s => if s < a₀ then 0 else if s < a₀ + a₁ then 1 else 2
  let stepVec : ℕ → (Fin 3 → ℤ) := fun s => sgnInt (m (stepIdx s)) • Pi.single (stepIdx s) 1
  let P : ℕ → (Fin 3 → ℤ) := Nat.rec 0 (fun s acc => acc + stepVec s)
  have hP0 : P 0 = 0 := rfl
  have hP_succ : ∀ s : ℕ, P (s + 1) = P s + stepVec s := fun _ => rfl
  -- Linear weight `wt(v) = ∑ i, sgnInt(m i) * v i` increases by `1` per step.
  let wt : (Fin 3 → ℤ) → ℤ := fun v => sgnInt (m 0) * v 0 + sgnInt (m 1) * v 1 + sgnInt (m 2) * v 2
  have hwt_add : ∀ u v, wt (u + v) = wt u + wt v := fun u v => by
    dsimp only [wt]; simp only [Pi.add_apply]; ring
  have hwt_step : ∀ s : ℕ, wt (stepVec s) = 1 := by
    intro s
    dsimp only [wt, stepVec]
    rcases fin3_cases (stepIdx s) with h | h | h <;>
    · rw [h]
      simp only [Pi.smul_apply]
      simp only [Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 1),
        Pi.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 0),
        Pi.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 2),
        Pi.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 0),
        Pi.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 2),
        Pi.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 1),
        smul_zero, zsmul_eq_mul, mul_one, mul_zero, add_zero, zero_add]
      exact sgnInt_sq _
  have hP_wt : ∀ s : ℕ, wt (P s) = (s : ℤ) := by
    intro s; induction s with
    | zero => simp [wt, hP0]
    | succ s ih => rw [hP_succ, hwt_add, ih, hwt_step]; push_cast; rfl
  -- Exact sum `P k = m`: prove coordinate-by-coordinate by counting steps in each block.
  have hP_sum : ∀ n : ℕ, P n = ∑ s ∈ Finset.range n, stepVec s := by
    intro n; induction n with
    | zero => simp [hP0]
    | succ n ih => rw [hP_succ, Finset.sum_range_succ, ih]
  have hP_k : P k = m := by
    rw [hP_sum]
    ext i
    rw [Finset.sum_apply]
    have hcoord : ∀ s ∈ Finset.range k, stepVec s i =
        if stepIdx s = i then sgnInt (m i) else 0 := by
      intro s _
      dsimp only [stepVec]; rw [Pi.smul_apply]
      by_cases hsi : stepIdx s = i
      · rw [hsi, Pi.single_eq_same, zsmul_eq_mul, Int.cast_id, mul_one, if_pos rfl]
      · rw [Pi.single_eq_of_ne (Ne.symm hsi), smul_zero, if_neg hsi]
    rw [Finset.sum_congr rfl hcoord, Finset.sum_ite, Finset.sum_const_zero, add_zero,
        Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hcnt : ((Finset.range k).filter (fun s => stepIdx s = i)).card = (m i).natAbs := by
      rcases fin3_cases i with rfl | rfl | rfl
      · have hfilt : (Finset.range k).filter (fun s => stepIdx s = 0) = Finset.range a₀ := by
          ext s; simp only [Finset.mem_filter, Finset.mem_range, stepIdx]
          constructor
          · rintro ⟨_, hs⟩; split_ifs at hs with h0 h1
            · exact h0
            · exact absurd hs (by decide)
            · exact absurd hs (by decide)
          · intro h0; exact ⟨by dsimp [k, a₀, a₁, a₂]; omega, by simp [h0]⟩
        rw [hfilt, Finset.card_range]
      · have hfilt : (Finset.range k).filter (fun s => stepIdx s = 1) = Finset.Ico a₀ (a₀ + a₁) := by
          ext s; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, stepIdx]
          constructor
          · rintro ⟨_, hs⟩; split_ifs at hs with h0 h1
            · exact absurd hs (by decide)
            · exact ⟨by omega, h1⟩
            · exact absurd hs (by decide)
          · rintro ⟨hlo, hhi⟩
            have hnot : ¬ s < a₀ := by omega
            exact ⟨by dsimp [k, a₀, a₁, a₂]; omega, by simp [hnot, hhi]⟩
        rw [hfilt, Nat.card_Ico]; omega
      · have hfilt : (Finset.range k).filter (fun s => stepIdx s = 2) = Finset.Ico (a₀ + a₁) k := by
          ext s; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, stepIdx]
          constructor
          · rintro ⟨hsk, hs⟩; split_ifs at hs with h0 h1
            · exact absurd hs (by decide)
            · exact absurd hs (by decide)
            · exact ⟨by omega, hsk⟩
          · rintro ⟨hlo, hhi⟩
            have h0 : ¬ s < a₀ := by omega
            have h1 : ¬ s < a₀ + a₁ := by omega
            exact ⟨hhi, by simp [h0, h1]⟩
        rw [hfilt, Nat.card_Ico]; dsimp [k, a₀, a₁, a₂]; omega
    rw [hcnt]; exact sgnInt_mul_natAbs (m i)
  -- Injectivity of `s : Fin k ↦ q (P s.1)`.
  have hP_inj : Function.Injective (fun s : Fin k => q (P s.1)) := by
    intro s₁ s₂ heq
    dsimp only at heq
    have hsub : (QuotientAddGroup.mk (P s₁.1 - P s₂.1) : Γ) = 0 := by
      change q (P s₁.1 - P s₂.1) = 0; rw [map_sub, heq, sub_self]
    obtain ⟨c, hc⟩ := AddSubgroup.mem_zmultiples_iff.mp (quotientAddGroup_mk_eq_zero.mp hsub)
    have hwt_m : wt (c • m) = c * (k : ℤ) := by
      dsimp only [wt]; simp only [Pi.smul_apply, zsmul_eq_mul, Int.cast_id]
      have h0 : sgnInt (m 0) * (c * m 0) = c * (a₀ : ℤ) := by rw [← mul_left_comm, sgnInt_mul_self]
      have h1 : sgnInt (m 1) * (c * m 1) = c * (a₁ : ℤ) := by rw [← mul_left_comm, sgnInt_mul_self]
      have h2 : sgnInt (m 2) * (c * m 2) = c * (a₂ : ℤ) := by rw [← mul_left_comm, sgnInt_mul_self]
      rw [h0, h1, h2]; dsimp [k, a₀, a₁, a₂]; push_cast; ring
    have hwt_sub : wt (P s₁.1 - P s₂.1) = (s₁.1 : ℤ) - (s₂.1 : ℤ) := by
      have h1 := hP_wt s₁.1; have h2 := hP_wt s₂.1
      dsimp only [wt] at h1 h2 ⊢; simp only [Pi.sub_apply]; linarith
    have hw : (s₁.1 : ℤ) - (s₂.1 : ℤ) = c * (k : ℤ) := by rw [← hwt_sub, ← hc, hwt_m]
    have hlt1 : s₁.1 < k := s₁.2
    have hlt2 : s₂.1 < k := s₂.2
    have hc0 : c = 0 := by nlinarith
    rw [hc0, zero_mul] at hw
    exact Fin.ext (by omega)
  let succK : Fin k ≃ Fin k := {
    toFun := fun s => ⟨(s.1 + 1) % k, Nat.mod_lt _ hk_pos⟩
    invFun := fun s => ⟨(s.1 + (k - 1)) % k, Nat.mod_lt _ hk_pos⟩
    left_inv := fun s => by
      ext; change ((s.1 + 1) % k + (k - 1)) % k = s.1
      rw [Nat.mod_add_mod, show s.1 + 1 + (k - 1) = s.1 + k by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt s.2]
    right_inv := fun s => by
      ext; change ((s.1 + (k - 1)) % k + 1) % k = s.1
      rw [Nat.mod_add_mod, show s.1 + (k - 1) + 1 = s.1 + k by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt s.2]
  }
  have hP_step : ∀ s : Fin k,
      q (P (succK s).1) - q (P s.1) ∈ D ∨ q (P s.1) - q (P (succK s).1) ∈ D := by
    intro s
    have hstep_q : q (P (succK s).1) - q (P s.1) = q (stepVec s.1) := by
      by_cases hlt : s.1 + 1 < k
      · have hsuc : (succK s).1 = s.1 + 1 := Nat.mod_eq_of_lt hlt
        rw [hsuc, hP_succ, map_add, add_sub_cancel_left]
      · have hsk : s.1 + 1 = k := by have := s.2; omega
        have hsuc : (succK s).1 = 0 := by
          change (s.1 + 1) % k = 0; rw [hsk, Nat.mod_self]
        rw [hsuc, hP0, map_zero, zero_sub]
        have hqm : q m = 0 := quotientAddGroup_mk_eq_zero.mpr (AddSubgroup.mem_zmultiples m)
        have hsum : q (P s.1) + q (stepVec s.1) = 0 := by
          rw [← map_add, ← hP_succ, hsk, hP_k, hqm]
        exact neg_eq_iff_add_eq_zero.mpr hsum
    rw [hstep_q]
    have hmi : q (Pi.single (stepIdx s.1) 1) ∈ D := by
      rcases fin3_cases (stepIdx s.1) with h | h | h <;> rw [h] <;> simp [D]
    dsimp only [stepVec]; rw [map_zsmul]; dsimp only [sgnInt]; split_ifs with hnn
    · exact Or.inl (by simpa using hmi)
    · refine Or.inr ?_
      rw [← neg_sub, hstep_q]
      dsimp only [stepVec]; rw [map_zsmul]
      simp only [sgnInt, hnn, ↓reduceIte, neg_one_zsmul]
      rw [neg_neg]
      exact hmi
  let W : Finset Γ := Finset.univ.image (fun s : Fin k => q (P s.1))
  have hW_card : W.card = k := by
    rw [Finset.card_image_of_injective _ hP_inj, Finset.card_univ, Fintype.card_fin]
  have hW_ne : W.Nonempty := Finset.card_pos.mp (by rw [hW_card]; exact hk_pos)
  have hblock : ∀ x : Γ,
      (((W.image (fun w => x + w)).filter (· ∈ A)).card : ℝ) ≤ ((k / 2 : ℕ) : ℝ) := by
    intro x
    let S : Finset (Fin k) := Finset.univ.filter (fun s : Fin k => x + q (P s.1) ∈ A)
    have himg_eq : (W.image (fun w => x + w)).filter (· ∈ A) = S.image (fun s : Fin k => x + q (P s.1)) := by
      ext y
      simp only [W, S, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨_, ⟨s, rfl⟩, rfl⟩, hy⟩; exact ⟨s, hy, rfl⟩
      · rintro ⟨s, hs, rfl⟩; exact ⟨⟨q (P s.1), ⟨s, rfl⟩, rfl⟩, hs⟩
    have hinj_x : Function.Injective (fun s : Fin k => x + q (P s.1)) :=
      fun s₁ s₂ h => hP_inj (add_left_cancel h)
    have hcard_eq : ((W.image (fun w => x + w)).filter (· ∈ A)).card = S.card := by
      rw [himg_eq, Finset.card_image_of_injective _ hinj_x]
    have hdisj : Disjoint S (S.image succK) := by
      rw [Finset.disjoint_left]
      intro t ht1 ht2
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ht2
      have ha : x + q (P s.1) ∈ A := (Finset.mem_filter.mp hs).2
      have hb : x + q (P (succK s).1) ∈ A := (Finset.mem_filter.mp ht1).2
      rcases hP_step s with h | h
      · exact hA _ hb _ ha (by simpa [add_sub_add_left_eq_sub] using h)
      · exact hA _ ha _ hb (by simpa [add_sub_add_left_eq_sub] using h)
    have h2S : 2 * S.card ≤ k := by
      calc 2 * S.card = S.card + S.card := by omega
        _ = S.card + (S.image succK).card := by rw [Finset.card_image_of_injective _ succK.injective]
        _ = (S ∪ S.image succK).card := (Finset.card_union_of_disjoint hdisj).symm
        _ ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_card (Finset.subset_univ _)
        _ = k := by rw [Finset.card_univ, Fintype.card_fin]
    rw [hcard_eq]
    exact_mod_cast (show S.card ≤ k / 2 by omega)
  have havg := folner_avg_upper_bound W hW_ne ((k / 2 : ℕ) : ℝ) A hblock F hF ε hε
  simpa [hW_card] using havg

/-- **Case 2 (`rank(Λ) = 1`):** On `Γ = (Fin 3 → ℤ) ⧸ ℤ m` (`m ≠ 0`, `q(e_i) ≠ 0`),
    with `k = ‖m‖₁ = |m₀| + |m₁| + |m₂| ≥ 2`:
    1. `κ(D) = ⌊k / 2⌋ / k`.
    2. Every `D`-avoiding set has asymptotic upper density `≤ ⌊k / 2⌋ / k` along every Følner sequence.
    3. A rational character yields a finite-index periodic `D`-avoiding set of exact density `⌊k / 2⌋ / k`
       along every Følner sequence. -/
theorem rank_one_three_diff
    (m : Fin 3 → ℤ) (hm_ne : m ≠ 0)
    (hm_nz : ∀ i : Fin 3, (QuotientAddGroup.mk (Pi.single i 1) : (Fin 3 → ℤ) ⧸ AddSubgroup.zmultiples m) ≠ 0) :
    let Γ := (Fin 3 → ℤ) ⧸ AddSubgroup.zmultiples m
    let q : (Fin 3 → ℤ) →+ Γ := QuotientAddGroup.mk' (AddSubgroup.zmultiples m)
    let D : Finset Γ := {q (Pi.single 0 1), q (Pi.single 1 1), q (Pi.single 2 1)}
    let k : ℕ := (m 0).natAbs + (m 1).natAbs + (m 2).natAbs
    2 ≤ k ∧
    kappa D = ((k / 2 : ℕ) : ℝ) / (k : ℝ) ∧
    (∀ (A : Set Γ) [DecidablePred (· ∈ A)], Avoids D A →
      ∀ (F : ℕ → Finset Γ), IsFolner F →
        ∀ ε > 0, ∀ᶠ N in atTop,
          (((F N).filter (· ∈ A)).card : ℝ) / ((F N).card : ℝ) ≤ ((k / 2 : ℕ) : ℝ) / (k : ℝ) + ε) ∧
    (∃ (Q : ℕ) (_ : NeZero Q) (ψ : Γ →+ ZMod Q) (K : ℕ),
      Function.Surjective ψ ∧
      K ≤ Q ∧
      (K : ℝ) / (Q : ℝ) = ((k / 2 : ℕ) : ℝ) / (k : ℝ) ∧
      Avoids D { x : Γ | (ψ x).val < K } ∧
      ∀ (F : ℕ → Finset Γ), IsFolner F →
        Tendsto
          (fun N => (((F N).filter (fun x => (ψ x).val < K)).card : ℝ) / ((F N).card : ℝ))
          atTop (nhds (((k / 2 : ℕ) : ℝ) / (k : ℝ)))) := by
  obtain ⟨hk_ge2, hκ, hper⟩ := rank_one_kappa_and_periodic m hm_ne hm_nz
  exact ⟨hk_ge2, hκ, rank_one_cycle_upper_bound m (by omega), hper⟩

/-! ### 5. Worked Example: `D = {(1, 0), (2, 1), (5, 2)} ⊂ ℤ × ℤ/5ℤ`, exact density `7/15` -/

def D_ex5 : Finset (ℤ × ZMod 5) := {((1 : ℤ), (0 : ZMod 5)), (2, 1), (5, 2)}

/-- **Worked Example (`ℤ × ℤ/5ℤ`):**
    For `D = {(1, 0), (2, 1), (5, 2)} ⊂ ℤ × ZMod 5` (corresponding in `𝕋` to
    `{α, 2α + 1/5, 5α + 2/5}` for irrational `α`),
    1. `κ(D) = 7 / 15`.
    2. Every `D`-avoiding set has asymptotic upper density `≤ 7/15` along every Følner sequence.
    3. The explicit period-15 character `(n, y) ↦ (8n + 6y) mod 15` yields a periodic `D`-avoiding set
       whose density converges to `7/15` along every Følner sequence. -/
theorem example_Z_ZMod5 :
    kappa D_ex5 = 7 / 15 ∧
    (∀ (A : Set (ℤ × ZMod 5)) [DecidablePred (· ∈ A)], Avoids D_ex5 A →
      ∀ (F : ℕ → Finset (ℤ × ZMod 5)), IsFolner F →
        ∀ ε > 0, ∀ᶠ N in atTop,
          (((F N).filter (· ∈ A)).card : ℝ) / ((F N).card : ℝ) ≤ 7 / 15 + ε) ∧
    (∃ (φ : ℤ × ZMod 5 →+ ZMod 15),
      Function.Surjective φ ∧
      Avoids D_ex5 { x | (φ x).val < 7 } ∧
      ∀ (F : ℕ → Finset (ℤ × ZMod 5)), IsFolner F →
        Tendsto
          (fun N => (((F N).filter (fun x => (φ x).val < 7)).card : ℝ) / ((F N).card : ℝ))
          atTop (nhds (7 / 15 : ℝ))) := by
  let φ : ℤ × ZMod 5 →+ ZMod 15 := {
    toFun := fun p => (((8 : ℤ) * p.1 + (6 : ℤ) * (p.2.val : ℤ) : ℤ) : ZMod 15)
    map_zero' := by simp
    map_add' := fun p q => by
      have hval : ((p.2 + q.2).val : ℤ) = ((p.2.val + q.2.val) % 5 : ℕ) := by
        rw [ZMod.val_add]
      have hdiv : ((p.2.val + q.2.val) % 5 : ℕ) + 5 * ((p.2.val + q.2.val) / 5) = p.2.val + q.2.val :=
        Nat.mod_add_div _ 5
      let k : ℕ := (p.2.val + q.2.val) / 5
      have hZ : (8 : ℤ) * (p.1 + q.1) + (6 : ℤ) * ((p.2 + q.2).val : ℤ) =
          ((8 : ℤ) * p.1 + (6 : ℤ) * (p.2.val : ℤ)) +
          ((8 : ℤ) * q.1 + (6 : ℤ) * (q.2.val : ℤ)) - 15 * (2 * (k : ℤ)) := by
        rw [hval]; dsimp [k]; omega
      change (((8 : ℤ) * (p.1 + q.1) + (6 : ℤ) * ((p.2 + q.2).val : ℤ) : ℤ) : ZMod 15) = _
      rw [hZ]; push_cast
      have h15 : (15 : ZMod 15) = 0 := rfl
      rw [h15]; ring
  }
  have hφ_surj : Function.Surjective φ := by
    intro r
    refine ⟨(2 * (r.val : ℤ), 0), ?_⟩
    change (((8 : ℤ) * (2 * (r.val : ℤ)) + (6 : ℤ) * ((0 : ZMod 5).val : ℤ) : ℤ) : ZMod 15) = r
    have h0 : (0 : ZMod 5).val = 0 := rfl
    rw [h0]; push_cast
    have h16 : (16 : ZMod 15) = 1 := rfl
    calc (8 : ZMod 15) * (2 * (r.val : ZMod 15)) + 6 * 0
        = (16 : ZMod 15) * (r.val : ZMod 15) := by ring
      _ = r := by rw [h16, one_mul, ZMod.natCast_zmod_val]
  have hφ_D : ∀ g ∈ D_ex5, ((7 : ℕ) : ℝ) / ((15 : ℕ) : ℝ) ≤ circDistT (zmodToAddCircle 15 (φ g)) := by
    intro g hg
    simp only [D_ex5, Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl | rfl
    · have hv : φ (1, 0) = (8 : ZMod 15) := by decide
      rw [hv, circDistT_zmodToAddCircle]
      have h8 : (8 : ZMod 15).val = 8 := rfl
      rw [h8]; norm_num
    · have hv : φ (2, 1) = (7 : ZMod 15) := by decide
      rw [hv, circDistT_zmodToAddCircle]
      have h7 : (7 : ZMod 15).val = 7 := rfl
      rw [h7]; norm_num
    · have hv : φ (5, 2) = (7 : ZMod 15) := by decide
      rw [hv, circDistT_zmodToAddCircle]
      have h7 : (7 : ZMod 15).val = 7 := rfl
      rw [h7]; norm_num
  have hκ : kappa D_ex5 = 7 / 15 := by
    apply le_antisymm
    · apply kappa_le
      intro χ
      by_contra hgt
      push Not at hgt
      have h5 : (5 : ℕ) • χ (0, 1) = 0 := by
        rw [← map_nsmul]
        have : (5 : ℕ) • ((0 : ℤ), (1 : ZMod 5)) = 0 := by decide
        rw [this, map_zero]
      induction ht : χ (1, 0) using QuotientAddGroup.induction_on with
      | H t₀ =>
        induction hc : χ (0, 1) using QuotientAddGroup.induction_on with
        | H y₀ =>
          have h5y : ((5 * y₀ : ℝ) : AddCircle (1 : ℝ)) = 0 := by
            have : (5 : ℕ) • (y₀ : AddCircle (1 : ℝ)) = ((5 * y₀ : ℝ) : AddCircle (1 : ℝ)) := by
              change (((5 : ℕ) • y₀ : ℝ) : AddCircle (1 : ℝ)) = _; rw [nsmul_eq_mul]; norm_num
            rw [← this, ← hc, h5]
          obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (quotientAddGroup_mk_eq_zero.mp h5y)
          have hyk : y₀ = (k : ℝ) / 5 := by
            have : 5 * y₀ = (k : ℝ) := by simpa [zsmul_eq_mul] using hk.symm
            linarith
          let t : ℝ := t₀ - (Int.floor t₀ : ℝ)
          have ht0 : 0 ≤ t := Int.fract_nonneg t₀
          have ht1 : t < 1 := Int.fract_lt_one t₀
          have ht_eq : (t : AddCircle (1 : ℝ)) = χ (1, 0) := by
            rw [ht, QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
            refine ⟨Int.floor t₀, ?_⟩
            dsimp only [t]; simp only [zsmul_eq_mul, mul_one]; ring
          have hd1 : 7 / 15 < circDist t := by
            have hmem : ((1 : ℤ), (0 : ZMod 5)) ∈ D_ex5 := by simp [D_ex5]
            have hle := charMinDist_le (χ := χ) hmem
            rw [← ht_eq, circDistT_coe] at hle; linarith
          have hε : |t - 1 / 2| < 1 / 30 := by
            rw [abs_lt]
            by_cases hth : t ≤ 1 / 2
            · rw [circDist_eq_of_mem_Icc_zero_half ht0 hth] at hd1; constructor <;> linarith
            · have hsub : circDist t = 1 - t := by
                have h1 : circDist t = circDist (t - 1) := by simpa using circDist_add_int (t - 1) 1
                rw [h1, circDist_eq_neg_of_mem_Icc_neg_half_zero (by linarith) (by linarith)]; ring
              rw [hsub] at hd1; constructor <;> linarith
          let r : ℤ := k % 5
          have hr0 : 0 ≤ r := Int.emod_nonneg k (by norm_num)
          have hr5 : r < 5 := Int.emod_lt_of_pos k (by norm_num)
          have hd2 : 7 / 15 < circDist (2 * (t - 1 / 2) + (r : ℝ) / 5) := by
            have hmem : ((2 : ℤ), (1 : ZMod 5)) ∈ D_ex5 := by simp [D_ex5]
            have hle := charMinDist_le (χ := χ) hmem
            have h21 : ((2 : ℤ), (1 : ZMod 5)) = (2 : ℕ) • ((1 : ℤ), (0 : ZMod 5)) + ((0 : ℤ), (1 : ZMod 5)) := by
              ext <;> decide
            have hχ21 : χ (2, 1) = (((2 * t + (k : ℝ) / 5 : ℝ)) : AddCircle (1 : ℝ)) := by
              rw [h21, map_add, map_nsmul, ← ht_eq, hc, hyk]
              rw [QuotientAddGroup.mk_add]
              congr 1
              change (((2 : ℕ) • t : ℝ) : AddCircle (1 : ℝ)) = _
              rw [nsmul_eq_mul]; norm_num
            rw [hχ21, circDistT_coe] at hle
            have hdiv : 5 * (k / 5) + r = k := Int.mul_ediv_add_emod k 5
            have hdivR : (5 : ℝ) * ((k / 5 : ℤ) : ℝ) + (r : ℝ) = (k : ℝ) := by exact_mod_cast hdiv
            have hcd : circDist (2 * t + (k : ℝ) / 5) = circDist (2 * (t - 1 / 2) + (r : ℝ) / 5) := by
              apply circDist_eq_of_sub_int (n := 1 + k / 5)
              push_cast; linarith
            rw [hcd] at hle; linarith
          have hcases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
          have hlo : -(1 / 30 : ℝ) < t - 1 / 2 := (abs_lt.mp hε).1
          have hhi : t - 1 / 2 < 1 / 30 := (abs_lt.mp hε).2
          rcases hcases with hr | hr | hr | hr | hr
          · have hb := circDist_le_abs_sub_int (2 * (t - 1 / 2) + (r : ℝ) / 5) 0
            rw [hr] at hd2 hb; push_cast at hd2 hb
            have : |2 * (t - 1 / 2) + 0 / 5 - 0| < 7 / 15 := by rw [abs_lt]; constructor <;> linarith
            linarith
          · have hb := circDist_le_abs_sub_int (2 * (t - 1 / 2) + (r : ℝ) / 5) 0
            rw [hr] at hd2 hb; push_cast at hd2 hb
            have : |2 * (t - 1 / 2) + 1 / 5 - 0| < 7 / 15 := by rw [abs_lt]; constructor <;> linarith
            linarith
          · have hb := circDist_le_abs_sub_int (2 * (t - 1 / 2) + (r : ℝ) / 5) 0
            rw [hr] at hd2 hb; push_cast at hd2 hb
            have : |2 * (t - 1 / 2) + 2 / 5 - 0| < 7 / 15 := by rw [abs_lt]; constructor <;> linarith
            linarith
          · have hb := circDist_le_abs_sub_int (2 * (t - 1 / 2) + (r : ℝ) / 5) 1
            rw [hr] at hd2 hb; push_cast at hd2 hb
            have : |2 * (t - 1 / 2) + 3 / 5 - 1| < 7 / 15 := by rw [abs_lt]; constructor <;> linarith
            linarith
          · have hb := circDist_le_abs_sub_int (2 * (t - 1 / 2) + (r : ℝ) / 5) 1
            rw [hr] at hd2 hb; push_cast at hd2 hb
            have : |2 * (t - 1 / 2) + 4 / 5 - 1| < 7 / 15 := by rw [abs_lt]; constructor <;> linarith
            linarith
    · refine le_trans ?_ (charMinDist_le_kappa D_ex5 ((zmodToAddCircle 15).comp φ))
      apply le_charMinDist (by simp [D_ex5])
      intro g hg
      simpa using hφ_D g hg
  have hmain := torsion_haralambis_folner_main ((1 : ℤ), (0 : ZMod 5)) (2, 1) (5, 2)
    (by decide) (by decide) (by decide) (Or.inl (by decide))
  refine ⟨hκ, ?_, φ, hφ_surj, levelSet_avoids D_ex5 φ 7 hφ_D, ?_⟩
  · intro A _ hA F hF ε hε
    have h := hmain.1 A hA F hF ε hε
    change ∀ᶠ N in atTop, (((F N).filter (· ∈ A)).card : ℝ) / ((F N).card : ℝ) ≤ kappa D_ex5 + ε at h
    rwa [hκ] at h
  · intro F hF
    simpa using levelSet_density_tendsto φ hφ_surj 7 (by norm_num) hF

end CompactAbelianHaralambis
