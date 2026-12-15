import Solution.WeakTiling
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Fintype.Pigeonhole

open MeasureTheory Set ENNReal NNReal Polynomial

namespace WeakTiling.Counterexample

/-! ### Step 1: Reduction of any proper tiling `T ⊆ ℝ` of `Ω^c` to an integer tiling `A ⊕ T' = ℤ` -/

/-- If `∀ᵐ x ∂volume, P x` and `u < v`, then there exists `x ∈ (u, v)` satisfying `P x`. -/
lemma exists_mem_Ioo_of_ae {P : ℝ → Prop} (hae : ∀ᵐ x ∂(volume : Measure ℝ), P x)
    {u v : ℝ} (huv : u < v) : ∃ x ∈ Set.Ioo u v, P x := by
  by_contra h
  push Not at h
  have hsub : Set.Ioo u v ⊆ {x | ¬ P x} := fun x hx ↦ h x hx
  have hzero : volume (Set.Ioo u v) = 0 :=
    measure_mono_null hsub (ae_iff.mp hae)
  rw [Real.volume_Ioo] at hzero
  have hpos : (0 : ℝ) < v - u := sub_pos.mpr huv
  exact (ENNReal.ofReal_pos.mpr hpos).ne' hzero

/-- Local finiteness of `∑_{t ∈ T} δ_t` implies `T ∩ [a, b]` is finite for every `[a, b]`. -/
lemma finite_inter_Icc_of_locallyFinite_diracSum {T : Set ℝ}
    (hlf : IsLocallyFiniteMeasure (Measure.sum (fun t : T ↦ Measure.dirac (t : ℝ))))
    (a b : ℝ) : (T ∩ Set.Icc a b).Finite := by
  let ν : Measure ℝ := Measure.sum (fun t : T ↦ Measure.dirac (t : ℝ))
  have hlt : ν (Set.Icc a b) < ⊤ := isCompact_Icc.measure_lt_top
  by_contra hinf
  have hinf' : (T ∩ Set.Icc a b).Infinite := hinf
  let N : ℕ := Nat.floor (ν (Set.Icc a b)).toReal + 1
  rcases hinf'.exists_subset_card_eq N with ⟨F, hFsub, hFcard⟩
  -- Embed F into the subtype T
  have hle : (N : ℝ≥0∞) ≤ ν (Set.Icc a b) := by
    rw [← hFcard]
    let embF : {x : ℝ // x ∈ F} ↪ T :=
      ⟨fun x ↦ ⟨x.1, (hFsub x.2).1⟩, by intro a b h; exact Subtype.ext (by injection h)⟩
    let FT : Finset T := F.attach.map embF
    have hFT_card : FT.card = F.card := by simp [FT]
    calc
      (F.card : ℝ≥0∞) = ∑ _ ∈ FT, (1 : ℝ≥0∞) := by simp [hFT_card]
      _ = ∑ t ∈ FT, Measure.dirac (t : ℝ) (Set.Icc a b) := by
        refine Finset.sum_congr rfl fun t ht ↦ ?_
        rcases Finset.mem_map.mp ht with ⟨x, _, rfl⟩
        have hxIcc : ((embF x : T) : ℝ) ∈ Set.Icc a b := (hFsub x.2).2
        rw [Measure.dirac_apply' _ measurableSet_Icc, Set.indicator_of_mem hxIcc, Pi.one_apply]
      _ ≤ ∑' t : T, Measure.dirac (t : ℝ) (Set.Icc a b) := ENNReal.sum_le_tsum FT
      _ = ν (Set.Icc a b) := by rw [Measure.sum_apply _ measurableSet_Icc]
  have hne : ν (Set.Icc a b) ≠ ⊤ := hlt.ne
  have hltR : (ν (Set.Icc a b)).toReal < (N : ℝ) := by
    dsimp [N]; push_cast; exact Nat.lt_floor_add_one _
  have hltE : ν (Set.Icc a b) < (N : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_toReal hne, ← ENNReal.ofReal_natCast N]
    exact ENNReal.ofReal_lt_ofReal_iff (Nat.cast_pos.mpr (Nat.succ_pos _)) |>.mpr hltR
  exact not_le_of_gt hltE hle

/-- Exact finite-sum evaluation of `∫ t, 1_Ω(x - t) dν_T` for a locally finite Dirac sum `ν_T`. -/
lemma integral_diracSum_eq_finset_card {T : Set ℝ}
    (hlf : IsLocallyFiniteMeasure (Measure.sum (fun t : T ↦ Measure.dirac (t : ℝ))))
    (x : ℝ) :
    ∃ (S : Finset T),
      (∀ t : T, (t : ℝ) ∈ Set.Ioo (x - 3554) x → t ∈ S) ∧
      ∫ t, Omega.indicator (fun _ ↦ (1 : ℝ)) (x - t)
          ∂(Measure.sum (fun t : T ↦ Measure.dirac (t : ℝ))) =
        ∑ t ∈ S, Omega.indicator (fun _ ↦ (1 : ℝ)) (x - (t : ℝ)) := by
  have hfin : (T ∩ Set.Icc (x - 3554) x).Finite :=
    finite_inter_Icc_of_locallyFinite_diracSum hlf (x - 3554) x
  let F : Finset ℝ := hfin.toFinset
  let embS : {y : ℝ // y ∈ F} ↪ T :=
    ⟨fun y ↦ ⟨y.1, (hfin.mem_toFinset.mp y.2).1⟩, by intro a b h; exact Subtype.ext (by injection h)⟩
  let S : Finset T := F.attach.map embS
  refine ⟨S, ?_, ?_⟩
  · intro t ht
    have htIcc : (t : ℝ) ∈ T ∩ Set.Icc (x - 3554) x :=
      ⟨t.2, Set.Ioo_subset_Icc_self ht⟩
    have htF : (t : ℝ) ∈ F := hfin.mem_toFinset.mpr htIcc
    exact Finset.mem_map.mpr ⟨⟨(t : ℝ), htF⟩, Finset.mem_attach _ _, rfl⟩
  · have hmeas : Measure.sum (fun t : T ↦ Measure.dirac (t : ℝ)) =
        Measure.sum (fun t : T ↦ ((1 : ℝ≥0) : ℝ≥0∞) • Measure.dirac (t : ℝ)) := by
      simp
    rw [hmeas]
    have hf : ∀ t : ℝ, t ∉ Set.Ioo (x - 3554) x →
        Omega.indicator (fun _ ↦ (1 : ℝ)) (x - t) = 0 := by
      intro t ht
      refine Set.indicator_of_notMem ?_ _
      intro hmem
      rcases (mem_Omega_iff_AInt (x - t)).mp hmem with ⟨a, ha, ha1, ha2⟩
      have ha0 : (0 : ℝ) ≤ (a : ℝ) := by exact_mod_cast AInt_nonneg a ha
      have ha3 : (a : ℝ) ≤ 3553 := by exact_mod_cast AInt_le_3553 a ha
      exact ht ⟨by linarith, by linarith⟩
    have hS : ∀ t : T, (t : ℝ) ∈ Set.Ioo (x - 3554) x → t ∈ S := by
      intro t ht
      have htF : (t : ℝ) ∈ F := hfin.mem_toFinset.mpr ⟨t.2, Set.Ioo_subset_Icc_self ht⟩
      exact Finset.mem_map.mpr ⟨⟨(t : ℝ), htF⟩, Finset.mem_attach _ _, rfl⟩
    have hev := integral_sum_smul_dirac_of_finite_support
      (fun _ : T ↦ (1 : ℝ≥0)) (fun t : T ↦ (t : ℝ))
      (fun t ↦ Omega.indicator (fun _ ↦ (1 : ℝ)) (x - t))
      (Set.Ioo (x - 3554) x) measurableSet_Ioo hf S hS
    simpa using hev

/-- **Step 1:** Any proper tiling `T ⊆ ℝ` of `Ω^c` yields an integer tiling `T' ⊆ ℤ`
    such that every integer `n : ℤ` is uniquely expressible as `a + t` with `a ∈ A` and `t ∈ T'`. -/
lemma step1_integer_tiling {T : Set ℝ} (hT : IsProperTiling Omega T) :
    ∃ T' : Set ℤ, ∀ n : ℤ, ∃! p : ANat × ℤ, (p.1.1 : ℤ) + p.2 = n ∧ p.2 ∈ T' := by
  rcases hT with ⟨_, _, hlf, hae⟩
  let ν : Measure ℝ := Measure.sum (fun t : T ↦ Measure.dirac (t : ℝ))
  -- 1. Show 0 ∉ T
  have h0notT : (0 : ℝ) ∉ T := by
    intro h0T
    rcases exists_mem_Ioo_of_ae hae (show (0 : ℝ) < 1 by norm_num) with ⟨x, hx01, hxeq⟩
    have hxOm : x ∈ Omega := by
      simp only [Omega, Set.mem_iUnion, Set.mem_Ioo]
      exact ⟨0, zero_mem_ANat, by simpa using hx01.1, by simpa using hx01.2⟩
    have hR : Omegaᶜ.indicator (fun _ ↦ (1 : ℝ)) x = 0 :=
      Set.indicator_of_notMem (not_not.mpr hxOm) _
    rcases integral_diracSum_eq_finset_card hlf x with ⟨S, hS, hsum⟩
    have h0inK : (0 : ℝ) ∈ Set.Ioo (x - 3554) x := ⟨by linarith [hx01.2], hx01.1⟩
    have h0inS : (⟨0, h0T⟩ : T) ∈ S := hS ⟨0, h0T⟩ h0inK
    have hge1 : (1 : ℝ) ≤ ∑ t ∈ S, Omega.indicator (fun _ ↦ (1 : ℝ)) (x - (t : ℝ)) := by
      have hnonneg : ∀ t ∈ S, (0 : ℝ) ≤ Omega.indicator (fun _ ↦ (1 : ℝ)) (x - (t : ℝ)) := by
        intro t _; exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
      calc
        (1 : ℝ) = Omega.indicator (fun _ ↦ (1 : ℝ)) (x - (0 : ℝ)) := by
          simp [Set.indicator_of_mem hxOm]
        _ ≤ ∑ t ∈ S, Omega.indicator (fun _ ↦ (1 : ℝ)) (x - (t : ℝ)) :=
          Finset.single_le_sum hnonneg h0inS
    linarith [hxeq, hR, hsum, hge1]
  -- 2. Define T' = insert 0 T and E = {t + a | t ∈ T', a ∈ ANat}
  let T' : Set ℝ := insert (0 : ℝ) T
  let E : Set ℝ := {e : ℝ | ∃ t ∈ T', ∃ a ∈ ANat, e = t + (a : ℝ)}
  -- Key property A: distinct (t₁, a₁) ≠ (t₂, a₂) in T' × ANat give disjoint unit intervals
  have hdisj : ∀ t₁ ∈ T', ∀ a₁ ∈ ANat, ∀ t₂ ∈ T', ∀ a₂ ∈ ANat,
      (t₁ ≠ t₂ ∨ a₁ ≠ a₂) →
      Disjoint (Set.Ioo (t₁ + (a₁ : ℝ)) (t₁ + (a₁ : ℝ) + 1))
               (Set.Ioo (t₂ + (a₂ : ℝ)) (t₂ + (a₂ : ℝ) + 1)) := by
    intro t₁ ht₁ a₁ ha₁ t₂ ht₂ a₂ ha₂ hne
    rw [Set.disjoint_left]
    intro y hy₁ hy₂
    have htne : t₁ ≠ t₂ := by
      intro heq
      subst heq
      have hane : a₁ ≠ a₂ := hne.resolve_left (fun h ↦ h rfl)
      rcases ANat_sep ha₁ ha₂ hane with h | h
      · have hR : (40 : ℝ) ≤ (a₁ : ℝ) - (a₂ : ℝ) := by exact_mod_cast h
        linarith [hy₁.1, hy₂.2]
      · have hR : (40 : ℝ) ≤ (a₂ : ℝ) - (a₁ : ℝ) := by exact_mod_cast h
        linarith [hy₂.1, hy₁.2]
    let u : ℝ := max (t₁ + (a₁ : ℝ)) (t₂ + (a₂ : ℝ))
    let v : ℝ := min (t₁ + (a₁ : ℝ) + 1) (t₂ + (a₂ : ℝ) + 1)
    have huv : u < v := by
      dsimp [u, v]
      exact lt_min (max_lt hy₁.1 hy₂.1 |>.trans hy₁.2) (max_lt hy₁.1 hy₂.1 |>.trans hy₂.2)
    rcases exists_mem_Ioo_of_ae hae huv with ⟨x, hxuv, hxeq⟩
    have hx1 : x - t₁ ∈ Omega := by
      simp only [Omega, Set.mem_iUnion, Set.mem_Ioo]
      have h1 : t₁ + (a₁ : ℝ) < x := lt_of_le_of_lt (le_max_left _ _) hxuv.1
      have h2 : x < t₁ + (a₁ : ℝ) + 1 := lt_of_lt_of_le hxuv.2 (min_le_left _ _)
      exact ⟨a₁, ha₁, by linarith, by linarith⟩
    have hx2 : x - t₂ ∈ Omega := by
      simp only [Omega, Set.mem_iUnion, Set.mem_Ioo]
      have h1 : t₂ + (a₂ : ℝ) < x := lt_of_le_of_lt (le_max_right _ _) hxuv.1
      have h2 : x < t₂ + (a₂ : ℝ) + 1 := lt_of_lt_of_le hxuv.2 (min_le_right _ _)
      exact ⟨a₂, ha₂, by linarith, by linarith⟩
    have hK_of_Om : ∀ t : ℝ, x - t ∈ Omega → t ∈ Set.Ioo (x - 3554) x := by
      intro t hOm
      rcases (mem_Omega_iff_AInt (x - t)).mp hOm with ⟨a, ha, ha1, ha2⟩
      have ha0 : (0 : ℝ) ≤ (a : ℝ) := by exact_mod_cast AInt_nonneg a ha
      have ha3 : (a : ℝ) ≤ 3553 := by exact_mod_cast AInt_le_3553 a ha
      exact ⟨by linarith, by linarith⟩
    rcases integral_diracSum_eq_finset_card hlf x with ⟨S, hS, hsum⟩
    have hnonneg : ∀ t ∈ S, (0 : ℝ) ≤ Omega.indicator (fun _ ↦ (1 : ℝ)) (x - (t : ℝ)) := by
      intro t _; exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
    rcases ht₁ with rfl | ht₁T
    · -- t₁ = 0, so x ∈ Omega and t₂ ∈ T
      have ht₂T : t₂ ∈ T := ht₂.resolve_left (Ne.symm htne)
      have hxOm : x ∈ Omega := by simpa using hx1
      have hR : Omegaᶜ.indicator (fun _ ↦ (1 : ℝ)) x = 0 :=
        Set.indicator_of_notMem (not_not.mpr hxOm) _
      have ht₂S : (⟨t₂, ht₂T⟩ : T) ∈ S := hS ⟨t₂, ht₂T⟩ (hK_of_Om t₂ hx2)
      have hge1 : (1 : ℝ) ≤ ∑ t ∈ S, Omega.indicator (fun _ ↦ (1 : ℝ)) (x - (t : ℝ)) := by
        calc
          (1 : ℝ) = Omega.indicator (fun _ ↦ (1 : ℝ)) (x - t₂) := by
            simp [Set.indicator_of_mem hx2]
          _ ≤ ∑ t ∈ S, Omega.indicator (fun _ ↦ (1 : ℝ)) (x - (t : ℝ)) :=
            Finset.single_le_sum hnonneg ht₂S
      linarith [hxeq, hR, hsum, hge1]
    · rcases ht₂ with rfl | ht₂T
      · -- t₂ = 0, so x ∈ Omega and t₁ ∈ T
        have hxOm : x ∈ Omega := by simpa using hx2
        have hR : Omegaᶜ.indicator (fun _ ↦ (1 : ℝ)) x = 0 :=
          Set.indicator_of_notMem (not_not.mpr hxOm) _
        have ht₁S : (⟨t₁, ht₁T⟩ : T) ∈ S := hS ⟨t₁, ht₁T⟩ (hK_of_Om t₁ hx1)
        have hge1 : (1 : ℝ) ≤ ∑ t ∈ S, Omega.indicator (fun _ ↦ (1 : ℝ)) (x - (t : ℝ)) := by
          calc
            (1 : ℝ) = Omega.indicator (fun _ ↦ (1 : ℝ)) (x - t₁) := by
              simp [Set.indicator_of_mem hx1]
            _ ≤ ∑ t ∈ S, Omega.indicator (fun _ ↦ (1 : ℝ)) (x - (t : ℝ)) :=
              Finset.single_le_sum hnonneg ht₁S
        linarith [hxeq, hR, hsum, hge1]
      · -- Both t₁, t₂ ∈ T and t₁ ≠ t₂: sum ≥ 2 > 1 ≥ Omegaᶜ.indicator 1 x
        have ht₁S : (⟨t₁, ht₁T⟩ : T) ∈ S := hS ⟨t₁, ht₁T⟩ (hK_of_Om t₁ hx1)
        have ht₂S : (⟨t₂, ht₂T⟩ : T) ∈ S := hS ⟨t₂, ht₂T⟩ (hK_of_Om t₂ hx2)
        have hpair_ne : (⟨t₁, ht₁T⟩ : T) ≠ ⟨t₂, ht₂T⟩ := fun h ↦ htne (congrArg Subtype.val h)
        have hsub_pair : ({⟨t₁, ht₁T⟩, ⟨t₂, ht₂T⟩} : Finset T) ⊆ S := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        have hge2 : (2 : ℝ) ≤ ∑ t ∈ S, Omega.indicator (fun _ ↦ (1 : ℝ)) (x - (t : ℝ)) := by
          calc
            (2 : ℝ) = Omega.indicator (fun _ ↦ (1 : ℝ)) (x - t₁) +
                Omega.indicator (fun _ ↦ (1 : ℝ)) (x - t₂) := by
              simp [Set.indicator_of_mem hx1, Set.indicator_of_mem hx2]; norm_num
            _ = ∑ t ∈ ({⟨t₁, ht₁T⟩, ⟨t₂, ht₂T⟩} : Finset T),
                Omega.indicator (fun _ ↦ (1 : ℝ)) (x - (t : ℝ)) := by
              rw [Finset.sum_pair hpair_ne]
            _ ≤ ∑ t ∈ S, Omega.indicator (fun _ ↦ (1 : ℝ)) (x - (t : ℝ)) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub_pair (fun t ht _ ↦ hnonneg t ht)
        have hRle1 : Omegaᶜ.indicator (fun _ ↦ (1 : ℝ)) x ≤ 1 := by
          by_cases hx : x ∈ Omegaᶜ
          · simp [Set.indicator_of_mem hx]
          · simp [Set.indicator_of_notMem hx]
        linarith [hxeq, hRle1, hsum, hge2]
  -- Consequence 1: Injectivity of (t, a) ↦ t + a on T' × ANat
  have hinj : ∀ t₁ ∈ T', ∀ a₁ ∈ ANat, ∀ t₂ ∈ T', ∀ a₂ ∈ ANat,
      t₁ + (a₁ : ℝ) = t₂ + (a₂ : ℝ) → t₁ = t₂ ∧ a₁ = a₂ := by
    intro t₁ ht₁ a₁ ha₁ t₂ ht₂ a₂ ha₂ heq
    by_contra hne
    have hne' : t₁ ≠ t₂ ∨ a₁ ≠ a₂ := by tauto
    have hd := hdisj t₁ ht₁ a₁ ha₁ t₂ ht₂ a₂ ha₂ hne'
    have hmem1 : t₁ + (a₁ : ℝ) + 1 / 2 ∈ Set.Ioo (t₁ + (a₁ : ℝ)) (t₁ + (a₁ : ℝ) + 1) := by
      constructor <;> linarith
    have hmem2 : t₁ + (a₁ : ℝ) + 1 / 2 ∈ Set.Ioo (t₂ + (a₂ : ℝ)) (t₂ + (a₂ : ℝ) + 1) := by
      rw [heq]; constructor <;> linarith
    exact Set.disjoint_left.mp hd hmem1 hmem2
  -- Consequence 2: 1-separation of distinct elements of E
  have hsep : ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ → 1 ≤ |e₁ - e₂| := by
    rintro e₁ ⟨t₁, ht₁, a₁, ha₁, rfl⟩ e₂ ⟨t₂, ht₂, a₂, ha₂, rfl⟩ hne
    have hne' : t₁ ≠ t₂ ∨ a₁ ≠ a₂ := by
      by_contra h; push Not at h; exact hne (by rw [h.1, h.2])
    have hd := hdisj t₁ ht₁ a₁ ha₁ t₂ ht₂ a₂ ha₂ hne'
    by_contra hlt
    push Not at hlt
    rw [abs_lt] at hlt
    let m : ℝ := (t₁ + (a₁ : ℝ) + (t₂ + (a₂ : ℝ)) + 1) / 2
    have hm1 : m ∈ Set.Ioo (t₁ + (a₁ : ℝ)) (t₁ + (a₁ : ℝ) + 1) := by
      dsimp [m]; constructor <;> linarith
    have hm2 : m ∈ Set.Ioo (t₂ + (a₂ : ℝ)) (t₂ + (a₂ : ℝ) + 1) := by
      dsimp [m]; constructor <;> linarith
    exact Set.disjoint_left.mp hd hm1 hm2
  -- Consequence 3: Local finiteness of E
  have hE_fin : ∀ u v : ℝ, (E ∩ Set.Icc u v).Finite := by
    intro u v
    have hsub : E ∩ Set.Icc u v ⊆
        ⋃ a ∈ ANat, (fun t : ℝ ↦ t + (a : ℝ)) '' (T' ∩ Set.Icc (u - (a : ℝ)) (v - (a : ℝ))) := by
      rintro e ⟨⟨t, ht, a, ha, rfl⟩, heu, hev⟩
      simp only [Set.mem_iUnion, Set.mem_image]
      exact ⟨a, ha, t, ⟨ht, by linarith, by linarith⟩, rfl⟩
    refine (Set.Finite.biUnion ANat.finite_toSet fun a _ ↦ ?_).subset hsub
    have hTfin : (T ∩ Set.Icc (u - (a : ℝ)) (v - (a : ℝ))).Finite :=
      finite_inter_Icc_of_locallyFinite_diracSum hlf (u - (a : ℝ)) (v - (a : ℝ))
    have hT'fin : (T' ∩ Set.Icc (u - (a : ℝ)) (v - (a : ℝ))).Finite := by
      have : T' ∩ Set.Icc (u - (a : ℝ)) (v - (a : ℝ)) ⊆
          insert (0 : ℝ) (T ∩ Set.Icc (u - (a : ℝ)) (v - (a : ℝ))) := by
        rintro x ⟨rfl | hxT, hxI⟩
        · left; rfl
        · right; exact ⟨hxT, hxI⟩
      exact (hTfin.insert 0).subset this
    exact hT'fin.image _
  -- Consequence 4: Every nonempty open interval (u, v) meets (e, e + 1) for some e ∈ E
  have hcover : ∀ u v : ℝ, u < v → ∃ e ∈ E, ∃ x ∈ Set.Ioo u v, x ∈ Set.Ioo e (e + 1) := by
    intro u v huv
    rcases exists_mem_Ioo_of_ae hae huv with ⟨x, hxuv, hxeq⟩
    by_cases hxOm : x ∈ Omega
    · simp only [Omega, Set.mem_iUnion, Set.mem_Ioo] at hxOm
      rcases hxOm with ⟨a, ha, h1, h2⟩
      refine ⟨(0 : ℝ) + (a : ℝ), ⟨0, Or.inl rfl, a, ha, rfl⟩, x, hxuv, ?_, ?_⟩ <;> linarith
    · have hR : Omegaᶜ.indicator (fun _ ↦ (1 : ℝ)) x = 1 := Set.indicator_of_mem hxOm _
      rcases integral_diracSum_eq_finset_card hlf x with ⟨S, _, hsum⟩
      have hpos : (0 : ℝ) < ∑ t ∈ S, Omega.indicator (fun _ ↦ (1 : ℝ)) (x - (t : ℝ)) := by
        linarith [hxeq, hR, hsum]
      have hex : ∃ t ∈ S, (0 : ℝ) < Omega.indicator (fun _ ↦ (1 : ℝ)) (x - (t : ℝ)) := by
        by_contra hall
        push Not at hall
        have hle0 : ∑ t ∈ S, Omega.indicator (fun _ ↦ (1 : ℝ)) (x - (t : ℝ)) ≤ 0 :=
          Finset.sum_nonpos hall
        linarith
      rcases hex with ⟨t, _, htpos⟩
      have hxmt : x - (t : ℝ) ∈ Omega := by
        by_contra hnot
        rw [Set.indicator_of_notMem hnot] at htpos
        exact lt_irrefl _ htpos
      simp only [Omega, Set.mem_iUnion, Set.mem_Ioo] at hxmt
      rcases hxmt with ⟨a, ha, h1, h2⟩
      refine ⟨(t : ℝ) + (a : ℝ), ⟨(t : ℝ), Or.inr t.2, a, ha, rfl⟩, x, hxuv, ?_, ?_⟩ <;> linarith
  -- Consequence 5: Right step e ∈ E → e + 1 ∈ E
  have hright : ∀ e ∈ E, e + 1 ∈ E := by
    intro e he
    have hSfin : (E ∩ Set.Icc (e + 1) (e + 2)).Finite := hE_fin (e + 1) (e + 2)
    let S : Finset ℝ := (hSfin.toFinset).filter (fun y ↦ y < e + 2)
    have hSne : S.Nonempty := by
      rcases hcover (e + 1) (e + 2) (by linarith) with ⟨e', he', x, hx1, hx2⟩
      have hlt : e < e' := by
        by_contra hle; push Not at hle
        linarith [hx1.1, hx2.2]
      have hge1 : e + 1 ≤ e' := by
        have hsep' := hsep e' he' e he (ne_of_gt hlt)
        rw [abs_of_pos (sub_pos.mpr hlt)] at hsep'
        linarith
      have hlt2 : e' < e + 2 := by linarith [hx1.2, hx2.1]
      refine ⟨e', Finset.mem_filter.mpr ⟨hSfin.mem_toFinset.mpr ⟨he', hge1, le_of_lt hlt2⟩, hlt2⟩⟩
    let v : ℝ := S.min' hSne
    have hvS : v ∈ S := Finset.min'_mem S hSne
    have hvE : v ∈ E := (hSfin.mem_toFinset.mp (Finset.mem_filter.mp hvS).1).1
    have hv_ge : e + 1 ≤ v := (hSfin.mem_toFinset.mp (Finset.mem_filter.mp hvS).1).2.1
    have hv_lt : v < e + 2 := (Finset.mem_filter.mp hvS).2
    rcases eq_or_lt_of_le hv_ge with heq | hgt
    · rwa [heq]
    · exfalso
      rcases hcover (e + 1) v hgt with ⟨e', he', x, hx1, hx2⟩
      have hlt : e < e' := by
        by_contra hle; push Not at hle
        linarith [hx1.1, hx2.2]
      have hge1 : e + 1 ≤ e' := by
        have hsep' := hsep e' he' e he (ne_of_gt hlt)
        rw [abs_of_pos (sub_pos.mpr hlt)] at hsep'
        linarith
      have hltv : e' < v := by linarith [hx1.2, hx2.1]
      have hlt2 : e' < e + 2 := lt_trans hltv hv_lt
      have he'S : e' ∈ S :=
        Finset.mem_filter.mpr ⟨hSfin.mem_toFinset.mpr ⟨he', hge1, le_of_lt hlt2⟩, hlt2⟩
      exact not_lt_of_ge (Finset.min'_le S e' he'S) hltv
  -- Consequence 6: Left step e ∈ E → e - 1 ∈ E
  have hleft : ∀ e ∈ E, e - 1 ∈ E := by
    intro e he
    have hSfin : (E ∩ Set.Icc (e - 2) (e - 1)).Finite := hE_fin (e - 2) (e - 1)
    let S : Finset ℝ := (hSfin.toFinset).filter (fun y ↦ e - 2 < y)
    have hSne : S.Nonempty := by
      rcases hcover (e - 1) e (by linarith) with ⟨e', he', x, hx1, hx2⟩
      have hlt : e' < e := by
        by_contra hge; push Not at hge
        linarith [hx1.2, hx2.1]
      have hle1 : e' ≤ e - 1 := by
        have hsep' := hsep e he e' he' (ne_of_gt hlt)
        rw [abs_of_pos (sub_pos.mpr hlt)] at hsep'
        linarith
      have hgt2 : e - 2 < e' := by linarith [hx1.1, hx2.2]
      refine ⟨e', Finset.mem_filter.mpr ⟨hSfin.mem_toFinset.mpr ⟨he', le_of_lt hgt2, hle1⟩, hgt2⟩⟩
    let u : ℝ := S.max' hSne
    have huS : u ∈ S := Finset.max'_mem S hSne
    have huE : u ∈ E := (hSfin.mem_toFinset.mp (Finset.mem_filter.mp huS).1).1
    have hu_le : u ≤ e - 1 := (hSfin.mem_toFinset.mp (Finset.mem_filter.mp huS).1).2.2
    have hu_gt : e - 2 < u := (Finset.mem_filter.mp huS).2
    rcases eq_or_lt_of_le hu_le with heq | hlt_u
    · rwa [← heq]
    · exfalso
      rcases hcover (u + 1) e (by linarith) with ⟨e', he', x, hx1, hx2⟩
      have hlt : e' < e := by
        by_contra hge; push Not at hge
        linarith [hx1.2, hx2.1]
      have hle1 : e' ≤ e - 1 := by
        have hsep' := hsep e he e' he' (ne_of_gt hlt)
        rw [abs_of_pos (sub_pos.mpr hlt)] at hsep'
        linarith
      have hgtu : u < e' := by linarith [hx1.1, hx2.2]
      have hgt2 : e - 2 < e' := lt_trans hu_gt hgtu
      have he'S : e' ∈ S :=
        Finset.mem_filter.mpr ⟨hSfin.mem_toFinset.mpr ⟨he', le_of_lt hgt2, hle1⟩, hgt2⟩
      exact not_lt_of_ge (Finset.le_max' S e' he'S) hgtu
  -- Consequence 7: E = ℤ
  have h0E : (0 : ℝ) ∈ E := ⟨0, Or.inl rfl, 0, zero_mem_ANat, by simp⟩
  have hZ_sub_E : ∀ n : ℤ, (n : ℝ) ∈ E := by
    intro n
    induction n using Int.induction_on with
    | zero => simpa using h0E
    | succ k ih =>
      have := hright (k : ℝ) ih
      push_cast; exact this
    | pred k ih =>
      have := hleft ((-k : ℤ) : ℝ) ih
      push_cast at this ⊢; exact this
  have hE_sub_Z : ∀ e ∈ E, ∃ n : ℤ, e = (n : ℝ) := by
    intro e he
    refine ⟨⌊e⌋, ?_⟩
    by_contra hne
    have hsep' := hsep e he (⌊e⌋ : ℝ) (hZ_sub_E ⌊e⌋) hne
    have h0 : 0 ≤ e - (⌊e⌋ : ℝ) := sub_nonneg.mpr (Int.floor_le e)
    have h1 : e - (⌊e⌋ : ℝ) < 1 := by linarith [Int.lt_floor_add_one e]
    rw [abs_of_nonneg h0] at hsep'
    linarith
  -- Extract T'_int : Set ℤ := {m : ℤ | (m : ℝ) ∈ T'}
  let T'_int : Set ℤ := {m : ℤ | (m : ℝ) ∈ T'}
  refine ⟨T'_int, fun n ↦ ?_⟩
  rcases hZ_sub_E n with ⟨t, ht, a, ha, hta⟩
  have htE : t ∈ E := ⟨t, ht, 0, zero_mem_ANat, by simp⟩
  rcases hE_sub_Z t htE with ⟨m, rfl⟩
  have hsum_int : (a : ℤ) + m = n := by
    have : (((a : ℤ) + m : ℤ) : ℝ) = (n : ℝ) := by push_cast; linarith
    exact_mod_cast this
  refine ⟨(⟨a, ha⟩, m), ⟨hsum_int, ht⟩, ?_⟩
  rintro ⟨⟨a', ha'⟩, m'⟩ ⟨hsum', hm'⟩
  have heqR : (m' : ℝ) + (a' : ℝ) = (m : ℝ) + (a : ℝ) := by
    have : (((a' : ℤ) + m' : ℤ) : ℝ) = (((a : ℤ) + m : ℤ) : ℝ) := by
      exact_mod_cast (hsum'.trans hsum_int.symm)
    push_cast at this; linarith
  have ⟨hm_eq, ha_eq⟩ := hinj (m' : ℝ) hm' a' ha' (m : ℝ) ht a ha heqR
  have hm_eq' : m' = m := by exact_mod_cast hm_eq
  subst hm_eq'
  subst ha_eq
  rfl

/-! ### Step 2: Newman's pigeonhole periodicity of `T'` -/

lemma step2_periodic {T' : Set ℤ}
    (htile : ∀ n : ℤ, ∃! p : ANat × ℤ, (p.1.1 : ℤ) + p.2 = n ∧ p.2 ∈ T') :
    ∃ L : ℕ, 1 ≤ L ∧ ∀ m : ℤ, m ∈ T' ↔ m + (L : ℤ) ∈ T' := by
  classical
  let D : ℕ := 3553
  let S : ℤ → Finset (Fin D) :=
    fun n ↦ Finset.univ.filter (fun j : Fin D ↦ n + (j.1 : ℤ) ∈ T')
  -- Forward determinism: S n₁ = S n₂ → (n₁ + D ∈ T' ↔ n₂ + D ∈ T')
  have hfwd_elem : ∀ n : ℤ,
      (n + (D : ℤ) ∈ T') ↔ ∀ a ∈ ANat.erase 0, ¬ (n + ((D - a : ℕ) : ℤ) ∈ T') := by
    intro n
    constructor
    · intro hnD a ha hmem
      have haA : a ∈ ANat := (Finset.mem_erase.mp ha).2
      have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
      have hale : a ≤ D := ANat_le_3553 a haA
      rcases htile (n + (D : ℤ)) with ⟨p, _, huniq⟩
      have h1 : (⟨0, zero_mem_ANat⟩, n + (D : ℤ)) = p :=
        huniq _ ⟨by simp, hnD⟩
      have h2 : (⟨a, haA⟩, n + ((D - a : ℕ) : ℤ)) = p :=
        huniq _ ⟨by dsimp [D] at hale ⊢; omega, hmem⟩
      have heq := congrArg (fun q : ANat × ℤ ↦ q.1.1) (h2.trans h1.symm)
      exact ha0 heq
    · intro hnone
      rcases (htile (n + (D : ℤ))).exists with ⟨⟨⟨a, haA⟩, t⟩, hsum, htT'⟩
      by_cases ha0 : a = 0
      · subst ha0
        have : t = n + (D : ℤ) := by dsimp [D] at hsum ⊢; omega
        rwa [← this]
      · exfalso
        have hale : a ≤ D := ANat_le_3553 a haA
        have ht_eq : t = n + ((D - a : ℕ) : ℤ) := by dsimp [D] at hale hsum ⊢; omega
        rw [ht_eq] at htT'
        exact hnone a (Finset.mem_erase.mpr ⟨ha0, haA⟩) htT'
  have hfwd : ∀ n₁ n₂ : ℤ, S n₁ = S n₂ → S (n₁ + 1) = S (n₂ + 1) := by
    intro n₁ n₂ hS
    have hmem_eq : ∀ j : Fin D, n₁ + (j.1 : ℤ) ∈ T' ↔ n₂ + (j.1 : ℤ) ∈ T' := by
      intro j
      have h := Finset.ext_iff.mp hS j
      simpa [S] using h
    have htop : n₁ + (D : ℤ) ∈ T' ↔ n₂ + (D : ℤ) ∈ T' := by
      rw [hfwd_elem n₁, hfwd_elem n₂]
      refine forall₂_congr fun a ha ↦ not_congr ?_
      have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
      have hale : a ≤ D := ANat_le_3553 a (Finset.mem_erase.mp ha).2
      have hlt : D - a < D := by omega
      exact hmem_eq ⟨D - a, hlt⟩
    ext j
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hj : j.1 + 1 < D
    · have h1 : n₁ + 1 + (j.1 : ℤ) = n₁ + ((⟨j.1 + 1, hj⟩ : Fin D).1 : ℤ) := by push_cast; ring
      have h2 : n₂ + 1 + (j.1 : ℤ) = n₂ + ((⟨j.1 + 1, hj⟩ : Fin D).1 : ℤ) := by push_cast; ring
      rw [h1, h2]
      exact hmem_eq ⟨j.1 + 1, hj⟩
    · have hj_eq : j.1 + 1 = D := by omega
      have h1 : n₁ + 1 + (j.1 : ℤ) = n₁ + (D : ℤ) := by omega
      have h2 : n₂ + 1 + (j.1 : ℤ) = n₂ + (D : ℤ) := by omega
      rw [h1, h2]
      exact htop
  -- Backward determinism: S (n₁ + 1) = S (n₂ + 1) → S n₁ = S n₂
  have hbwd_elem : ∀ n : ℤ,
      (n ∈ T') ↔ ∀ a ∈ ANat.erase D, ¬ (n + ((D - a : ℕ) : ℤ) ∈ T') := by
    intro n
    constructor
    · intro hn a ha hmem
      have haA : a ∈ ANat := (Finset.mem_erase.mp ha).2
      have haD : a ≠ D := (Finset.mem_erase.mp ha).1
      have hale : a ≤ D := ANat_le_3553 a haA
      rcases htile (n + (D : ℤ)) with ⟨p, _, huniq⟩
      have h1 : (⟨D, max_mem_ANat⟩, n) = p :=
        huniq _ ⟨by dsimp [D]; omega, hn⟩
      have h2 : (⟨a, haA⟩, n + ((D - a : ℕ) : ℤ)) = p :=
        huniq _ ⟨by dsimp [D] at hale ⊢; omega, hmem⟩
      have heq := congrArg (fun q : ANat × ℤ ↦ q.1.1) (h2.trans h1.symm)
      exact haD heq
    · intro hnone
      rcases (htile (n + (D : ℤ))).exists with ⟨⟨⟨a, haA⟩, t⟩, hsum, htT'⟩
      by_cases haD : a = D
      · subst haD
        have : t = n := by dsimp [D] at hsum ⊢; omega
        rwa [← this]
      · exfalso
        have hale : a ≤ D := ANat_le_3553 a haA
        have ht_eq : t = n + ((D - a : ℕ) : ℤ) := by dsimp [D] at hale hsum ⊢; omega
        rw [ht_eq] at htT'
        exact hnone a (Finset.mem_erase.mpr ⟨haD, haA⟩) htT'
  have hbwd : ∀ n₁ n₂ : ℤ, S (n₁ + 1) = S (n₂ + 1) → S n₁ = S n₂ := by
    intro n₁ n₂ hS
    have hmem_eq : ∀ j : Fin D, n₁ + 1 + (j.1 : ℤ) ∈ T' ↔ n₂ + 1 + (j.1 : ℤ) ∈ T' := by
      intro j
      have h := Finset.ext_iff.mp hS j
      simpa [S] using h
    have hbot : n₁ ∈ T' ↔ n₂ ∈ T' := by
      rw [hbwd_elem n₁, hbwd_elem n₂]
      refine forall₂_congr fun a ha ↦ not_congr ?_
      have haD : a ≠ D := (Finset.mem_erase.mp ha).1
      have hale : a ≤ D := ANat_le_3553 a (Finset.mem_erase.mp ha).2
      have hpos : 1 ≤ D - a := by omega
      have hlt : D - a - 1 < D := by omega
      have h1 : n₁ + ((D - a : ℕ) : ℤ) = n₁ + 1 + ((⟨D - a - 1, hlt⟩ : Fin D).1 : ℤ) := by
        dsimp; omega
      have h2 : n₂ + ((D - a : ℕ) : ℤ) = n₂ + 1 + ((⟨D - a - 1, hlt⟩ : Fin D).1 : ℤ) := by
        dsimp; omega
      rw [h1, h2]
      exact hmem_eq ⟨D - a - 1, hlt⟩
    ext j
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hj : j.1 = 0
    · simp only [hj, Nat.cast_zero, add_zero]
      exact hbot
    · have hlt : j.1 - 1 < D := by omega
      have h1 : n₁ + (j.1 : ℤ) = n₁ + 1 + ((⟨j.1 - 1, hlt⟩ : Fin D).1 : ℤ) := by dsimp; omega
      have h2 : n₂ + (j.1 : ℤ) = n₂ + 1 + ((⟨j.1 - 1, hlt⟩ : Fin D).1 : ℤ) := by dsimp; omega
      rw [h1, h2]
      exact hmem_eq ⟨j.1 - 1, hlt⟩
  -- Pigeonhole on S : ℤ → Finset (Fin D)
  rcases Finite.exists_ne_map_eq_of_infinite S with ⟨n₁, n₂, hne, hSeq⟩
  have hpair : ∃ a b : ℤ, a < b ∧ S a = S b := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨n₁, n₂, h, hSeq⟩
    · exact ⟨n₂, n₁, h, hSeq.symm⟩
  rcases hpair with ⟨n₀, n₁', hlt, hS0⟩
  let L : ℕ := (n₁' - n₀).toNat
  have hL_pos : 1 ≤ L := by dsimp [L]; omega
  have hL_eq : (L : ℤ) = n₁' - n₀ := by dsimp [L]; omega
  have hS_shift : ∀ k : ℤ, S (n₀ + k) = S (n₀ + k + (L : ℤ)) := by
    intro k
    induction k using Int.induction_on with
    | zero =>
      rw [add_zero]
      have : n₀ + (L : ℤ) = n₁' := by omega
      rw [this]
      exact hS0
    | succ r ih =>
      have h1 : n₀ + ((r : ℤ) + 1) = (n₀ + (r : ℤ)) + 1 := by ring
      have h2 : (n₀ + (r : ℤ)) + 1 + (L : ℤ) = (n₀ + (r : ℤ) + (L : ℤ)) + 1 := by ring
      rw [h1, h2]
      exact hfwd _ _ ih
    | pred r ih =>
      have h1 : (n₀ + (-(r : ℤ) - 1)) + 1 = n₀ + (-(r : ℤ)) := by ring
      have h2 : (n₀ + (-(r : ℤ) - 1) + (L : ℤ)) + 1 = n₀ + (-(r : ℤ)) + (L : ℤ) := by ring
      exact hbwd _ _ (by rw [h1, h2]; exact ih)
  refine ⟨L, hL_pos, fun m ↦ ?_⟩
  have hSm := hS_shift (m - n₀)
  have hm1 : n₀ + (m - n₀) = m := by ring
  rw [hm1] at hSm
  have h0 := Finset.ext_iff.mp hSm ⟨0, by decide⟩
  simpa [S] using h0

/-! ### Step 3: Polynomial congruence `A(X) B(X) ≡ ∑_{r < L} X^r (mod X^L - 1)` -/

/-- The mask polynomial `A(X) = ∑_{a ∈ A} X^a ∈ ℤ[X]`. -/
noncomputable def APoly : Polynomial ℤ := ∑ a ∈ ANat, (Polynomial.X : Polynomial ℤ) ^ a

/-- General Step 3 helper parameterized by `A : Finset ℕ` (avoids unfolding concrete 60-element lists
    and is directly reusable for Corollary 2). -/
lemma poly_congruence_of_periodic_tiling (A : Finset ℕ) {T' : Set ℤ} {L : ℕ}
    (htile : ∀ n : ℤ, ∃! p : A × ℤ, (p.1.1 : ℤ) + p.2 = n ∧ p.2 ∈ T')
    (hL_pos : 1 ≤ L)
    (hper : ∀ m : ℤ, m ∈ T' ↔ m + (L : ℤ) ∈ T') :
    ∃ B : Finset ℕ,
      A.card * B.card = L ∧
      ((Polynomial.X : Polynomial ℤ) ^ L - 1) ∣
        ((∑ a ∈ A, (Polynomial.X : Polynomial ℤ) ^ a) *
            (∑ b ∈ B, (Polynomial.X : Polynomial ℤ) ^ b) -
          ∑ r ∈ Finset.range L, (Polynomial.X : Polynomial ℤ) ^ r) := by
  classical
  have hper_mul : ∀ (q : ℤ) (m : ℤ), m ∈ T' ↔ m + q * (L : ℤ) ∈ T' := by
    intro q
    induction q using Int.induction_on with
    | zero => intro m; simp
    | succ k ih =>
      intro m
      have : m + ((k : ℤ) + 1) * (L : ℤ) = (m + (k : ℤ) * (L : ℤ)) + (L : ℤ) := by ring
      rw [this, ← hper, ih]
    | pred k ih =>
      intro m
      have hstep : (m + (-(k : ℤ) - 1) * (L : ℤ)) + (L : ℤ) = m + (-(k : ℤ)) * (L : ℤ) := by ring
      exact (ih m).trans (by rw [← hstep]; exact (hper _).symm)
  let B : Finset ℕ := (Finset.range L).filter (fun b ↦ (b : ℤ) ∈ T')
  have hphi_maps : ∀ p ∈ A ×ˢ B, (p.1 + p.2) % L ∈ Finset.range L := by
    intro p _
    exact Finset.mem_range.mpr (Nat.mod_lt _ (by omega))
  have hphi_inj : ∀ p₁ ∈ A ×ˢ B, ∀ p₂ ∈ A ×ˢ B,
      (p₁.1 + p₁.2) % L = (p₂.1 + p₂.2) % L → p₁ = p₂ := by
    rintro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 hmod
    rcases Finset.mem_product.mp h1 with ⟨ha₁, hb₁⟩
    rcases Finset.mem_product.mp h2 with ⟨ha₂, hb₂⟩
    have hb₁L : b₁ < L := Finset.mem_range.mp (Finset.mem_filter.mp hb₁).1
    have hb₁T : (b₁ : ℤ) ∈ T' := (Finset.mem_filter.mp hb₁).2
    have hb₂L : b₂ < L := Finset.mem_range.mp (Finset.mem_filter.mp hb₂).1
    have hb₂T : (b₂ : ℤ) ∈ T' := (Finset.mem_filter.mp hb₂).2
    have hdvd : (L : ℤ) ∣ ((a₁ : ℤ) + (b₁ : ℤ) - ((a₂ : ℤ) + (b₂ : ℤ))) := by
      have hmodZ : ((a₁ + b₁ : ℕ) : ℤ) % (L : ℤ) = ((a₂ + b₂ : ℕ) : ℤ) % (L : ℤ) := by
        exact_mod_cast hmod
      have := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hmodZ
      push_cast at this
      exact Int.dvd_of_emod_eq_zero this
    rcases hdvd with ⟨q, hq⟩
    have hb₂q : (b₂ : ℤ) + q * (L : ℤ) ∈ T' := (hper_mul q (b₂ : ℤ)).mp hb₂T
    have hsum_eq : (a₂ : ℤ) + ((b₂ : ℤ) + q * (L : ℤ)) = (a₁ : ℤ) + (b₁ : ℤ) := by linarith
    rcases htile ((a₁ : ℤ) + (b₁ : ℤ)) with ⟨p, _, huniq⟩
    have hp1 : (⟨a₁, ha₁⟩, (b₁ : ℤ)) = p := huniq _ ⟨rfl, hb₁T⟩
    have hp2 : (⟨a₂, ha₂⟩, (b₂ : ℤ) + q * (L : ℤ)) = p := huniq _ ⟨hsum_eq, hb₂q⟩
    have hpair_eq := hp1.trans hp2.symm
    have ha_eq : a₁ = a₂ := congrArg (fun z : A × ℤ ↦ z.1.1) hpair_eq
    have hb_eqZ : (b₁ : ℤ) = (b₂ : ℤ) + q * (L : ℤ) := congrArg Prod.snd hpair_eq
    have hq0 : q = 0 := by nlinarith
    rw [hq0, zero_mul, add_zero] at hb_eqZ
    have hb_eq : b₁ = b₂ := by exact_mod_cast hb_eqZ
    exact Prod.ext ha_eq hb_eq
  have hphi_surj : ∀ r ∈ Finset.range L, ∃ p ∈ A ×ˢ B, (p.1 + p.2) % L = r := by
    intro r hr
    have hrL : r < L := Finset.mem_range.mp hr
    rcases (htile (r : ℤ)).exists with ⟨⟨⟨a, ha⟩, t⟩, hat, htT⟩
    let bZ : ℤ := t % (L : ℤ)
    have hb0 : 0 ≤ bZ := Int.emod_nonneg t (by omega)
    have hbL : bZ < (L : ℤ) := Int.emod_lt_of_pos t (by omega)
    let b : ℕ := bZ.toNat
    have hb_cast : (b : ℤ) = bZ := by dsimp [b]; omega
    have ht_decomp : t = (b : ℤ) + (t / (L : ℤ)) * (L : ℤ) := by
      have := Int.mul_ediv_add_emod t (L : ℤ)
      dsimp [bZ] at hb_cast
      linarith
    have hbT : (b : ℤ) ∈ T' := by
      rw [hper_mul (t / (L : ℤ)) (b : ℤ), ← ht_decomp]
      exact htT
    have hbB : b ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hbT⟩
    refine ⟨(a, b), Finset.mem_product.mpr ⟨ha, hbB⟩, ?_⟩
    have hmodZ : ((a + b : ℕ) : ℤ) % (L : ℤ) = (r : ℤ) % (L : ℤ) := by
      have : ((a + b : ℕ) : ℤ) = (r : ℤ) + (-(t / (L : ℤ))) * (L : ℤ) := by
        push_cast; linarith
      rw [this, Int.add_mul_emod_self_right]
    have hmodN : (a + b) % L = r % L := by exact_mod_cast hmodZ
    rwa [Nat.mod_eq_of_lt hrL] at hmodN
  have hcard : A.card * B.card = L := by
    have := Finset.card_bij (fun p _ ↦ (p.1 + p.2) % L)
      (fun p hp ↦ hphi_maps p hp)
      (fun p1 h1 p2 h2 h ↦ hphi_inj p1 h1 p2 h2 h)
      (fun r hr ↦ let ⟨p, hp, h⟩ := hphi_surj r hr; ⟨p, hp, h⟩)
    rw [Finset.card_product, Finset.card_range] at this
    exact this
  refine ⟨B, hcard, ?_⟩
  have hprod :
      (∑ a ∈ A, (Polynomial.X : Polynomial ℤ) ^ a) *
          (∑ b ∈ B, (Polynomial.X : Polynomial ℤ) ^ b) =
        ∑ p ∈ A ×ˢ B, (Polynomial.X : Polynomial ℤ) ^ (p.1 + p.2) := by
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← pow_add]
  have hrsum :
      ∑ r ∈ Finset.range L, (Polynomial.X : Polynomial ℤ) ^ r =
        ∑ p ∈ A ×ˢ B, (Polynomial.X : Polynomial ℤ) ^ ((p.1 + p.2) % L) := by
    symm
    exact Finset.sum_bij (fun p _ ↦ (p.1 + p.2) % L)
      (fun p hp ↦ hphi_maps p hp)
      (fun p1 h1 p2 h2 h ↦ hphi_inj p1 h1 p2 h2 h)
      (fun r hr ↦ let ⟨p, hp, h⟩ := hphi_surj r hr; ⟨p, hp, h⟩)
      (fun _ _ ↦ rfl)
  rw [hprod, hrsum, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun p _ ↦ ?_
  have hdiv : p.1 + p.2 = (p.1 + p.2) % L + L * ((p.1 + p.2) / L) :=
    (Nat.mod_add_div (p.1 + p.2) L).symm
  have hsub_eq :
      (Polynomial.X : Polynomial ℤ) ^ (p.1 + p.2) -
          (Polynomial.X : Polynomial ℤ) ^ ((p.1 + p.2) % L) =
        (Polynomial.X : Polynomial ℤ) ^ ((p.1 + p.2) % L) *
          (((Polynomial.X : Polynomial ℤ) ^ L) ^ ((p.1 + p.2) / L) - 1) := by
    calc
      (Polynomial.X : Polynomial ℤ) ^ (p.1 + p.2) -
          (Polynomial.X : Polynomial ℤ) ^ ((p.1 + p.2) % L)
        = (Polynomial.X : Polynomial ℤ) ^ ((p.1 + p.2) % L + L * ((p.1 + p.2) / L)) -
            (Polynomial.X : Polynomial ℤ) ^ ((p.1 + p.2) % L) := by rw [← hdiv]
      _ = (Polynomial.X : Polynomial ℤ) ^ ((p.1 + p.2) % L) *
            (((Polynomial.X : Polynomial ℤ) ^ L) ^ ((p.1 + p.2) / L) - 1) := by
          rw [pow_add, pow_mul, mul_sub, mul_one]
  rw [hsub_eq]
  exact dvd_mul_of_dvd_right (sub_one_dvd_pow_sub_one ((Polynomial.X : Polynomial ℤ) ^ L) _) _

lemma step3_poly_congruence {T' : Set ℤ} {L : ℕ}
    (htile : ∀ n : ℤ, ∃! p : ANat × ℤ, (p.1.1 : ℤ) + p.2 = n ∧ p.2 ∈ T')
    (hL_pos : 1 ≤ L)
    (hper : ∀ m : ℤ, m ∈ T' ↔ m + (L : ℤ) ∈ T') :
    ∃ B : Finset ℕ,
      60 * B.card = L ∧
      ((Polynomial.X : Polynomial ℤ) ^ L - 1) ∣
        (APoly * (∑ b ∈ B, (Polynomial.X : Polynomial ℤ) ^ b) -
          ∑ r ∈ Finset.range L, (Polynomial.X : Polynomial ℤ) ^ r) := by
  rcases poly_congruence_of_periodic_tiling ANat htile hL_pos hper with ⟨B, hcard, hcong⟩
  rw [ANat_card] at hcard
  exact ⟨B, hcard, hcong⟩

/-! ### Step 4: Lemma 2 (`Φ_{5^k} ∤ A(X)` for all `k ≥ 1`) and 5-adic contradiction -/

/-- Residue count `c_j = #{a ∈ A : a ≡ j (mod d)}`. -/
def resCount (d j : ℕ) : ℕ := (ANat.filter (fun a ↦ a % d = j)).card

/-- For any `k ≥ 1`, `Φ_{5^k}(X) = ∑_{t=0}^4 X^{t * 5^{k-1}}` divides `A(X)` in `ℚ[X]`
    only if all five residue counts `c_{t * 5^{k-1}}` (`t = 0, 1, 2, 3, 4`) modulo `5^k` agree. -/
lemma resCount_eq_of_cyclotomic_five_pow_dvd {k : ℕ} (hk : 1 ≤ k)
    (hdvd : Polynomial.cyclotomic (5 ^ k) ℚ ∣ APoly.map (algebraMap ℤ ℚ))
    (t : ℕ) (ht : t < 4) :
    resCount (5 ^ k) (t * 5 ^ (k - 1)) = resCount (5 ^ k) (4 * 5 ^ (k - 1)) := by
  let s : ℕ := 5 ^ (k - 1)
  let d : ℕ := 5 ^ k
  have hd_eq : d = 5 * s := by
    dsimp [d, s]
    have hk' : k = (k - 1) + 1 := by omega
    conv_lhs => rw [hk']
    rw [pow_succ, mul_comm]
  have hs_pos : 0 < s := by positivity
  have hd_pos : 0 < d := by positivity
  have hcyc : Polynomial.cyclotomic d ℚ = ∑ j ∈ Finset.range 5, (Polynomial.X : Polynomial ℚ) ^ (j * s) := by
    have hp : Nat.Prime 5 := by decide
    have h0 := Polynomial.cyclotomic_prime_pow_eq_geom_sum (R := ℚ) (n := k - 1) hp
    have hk' : k - 1 + 1 = k := by omega
    rw [hk'] at h0
    rw [h0]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← pow_mul, mul_comm s j]
  -- Φ_d(X) divides X^d - 1 in ℚ[X]
  have hcyc_dvd_Xd : Polynomial.cyclotomic d ℚ ∣ ((Polynomial.X : Polynomial ℚ) ^ d - 1) := by
    have hprod : ((Polynomial.X : Polynomial ℚ) ^ s - 1) * Polynomial.cyclotomic d ℚ =
        (Polynomial.X : Polynomial ℚ) ^ d - 1 := by
      rw [hcyc, hd_eq]
      have hgeom : (∑ j ∈ Finset.range 5, ((Polynomial.X : Polynomial ℚ) ^ s) ^ j) *
          ((Polynomial.X : Polynomial ℚ) ^ s - 1) = ((Polynomial.X : Polynomial ℚ) ^ s) ^ 5 - 1 :=
        geom_sum_mul _ 5
      have hsum_eq : ∑ j ∈ Finset.range 5, (Polynomial.X : Polynomial ℚ) ^ (j * s) =
          ∑ j ∈ Finset.range 5, ((Polynomial.X : Polynomial ℚ) ^ s) ^ j := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← pow_mul, mul_comm]
      rw [hsum_eq, mul_comm, hgeom, ← pow_mul, mul_comm s 5]
    exact ⟨(Polynomial.X : Polynomial ℚ) ^ s - 1, by rw [mul_comm, hprod]⟩
  -- Reduce APoly.map mod X^d - 1 to G = ∑_{j < d} c_j X^j
  let G : Polynomial ℚ := ∑ j ∈ Finset.range d, (resCount d j : ℚ) • (Polynomial.X : Polynomial ℚ) ^ j
  have hAPoly_mod : Polynomial.cyclotomic d ℚ ∣ (APoly.map (algebraMap ℤ ℚ) - G) := by
    have hG_eq : G = ∑ a ∈ ANat, (Polynomial.X : Polynomial ℚ) ^ (a % d) := by
      dsimp [G, resCount]
      have hpart := Finset.sum_fiberwise_of_maps_to (s := ANat) (t := Finset.range d)
        (g := fun a ↦ a % d) (f := fun a ↦ (Polynomial.X : Polynomial ℚ) ^ (a % d))
        (fun a _ ↦ Finset.mem_range.mpr (Nat.mod_lt a hd_pos))
      rw [← hpart]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_congr rfl (fun a ha ↦ by rw [(Finset.mem_filter.mp ha).2])]
      rw [Finset.sum_const, nsmul_eq_mul, Polynomial.smul_eq_C_mul, Polynomial.C_eq_natCast]
    have hmap : APoly.map (algebraMap ℤ ℚ) = ∑ a ∈ ANat, (Polynomial.X : Polynomial ℚ) ^ a := by
      simp [APoly, Polynomial.map_sum, Polynomial.map_pow]
    rw [hmap, hG_eq, ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun a _ ↦ ?_
    have hdiv : a = a % d + d * (a / d) := (Nat.mod_add_div a d).symm
    have hsub : (Polynomial.X : Polynomial ℚ) ^ a - (Polynomial.X : Polynomial ℚ) ^ (a % d) =
        (Polynomial.X : Polynomial ℚ) ^ (a % d) *
          (((Polynomial.X : Polynomial ℚ) ^ d) ^ (a / d) - 1) := by
      calc
        (Polynomial.X : Polynomial ℚ) ^ a - (Polynomial.X : Polynomial ℚ) ^ (a % d)
          = (Polynomial.X : Polynomial ℚ) ^ (a % d + d * (a / d)) -
              (Polynomial.X : Polynomial ℚ) ^ (a % d) := by rw [← hdiv]
        _ = (Polynomial.X : Polynomial ℚ) ^ (a % d) *
              (((Polynomial.X : Polynomial ℚ) ^ d) ^ (a / d) - 1) := by
            rw [pow_add, pow_mul, mul_sub, mul_one]
    rw [hsub]
    exact dvd_mul_of_dvd_right (dvd_trans hcyc_dvd_Xd (sub_one_dvd_pow_sub_one _ _)) _
  have hcyc_dvd_G : Polynomial.cyclotomic d ℚ ∣ G := by
    have := dvd_sub hdvd hAPoly_mod
    simpa using this
  -- Subtract Q * Φ_d where Q = ∑_{r < s} c_{r + 4s} X^r to obtain R of degree < 4s
  let Q : Polynomial ℚ :=
    ∑ r ∈ Finset.range s, (resCount d (r + 4 * s) : ℚ) • (Polynomial.X : Polynomial ℚ) ^ r
  let R : Polynomial ℚ := G - Q * Polynomial.cyclotomic d ℚ
  have hcyc_dvd_R : Polynomial.cyclotomic d ℚ ∣ R :=
    dvd_sub hcyc_dvd_G (dvd_mul_left _ _)
  -- Compute coefficients of R explicitly!
  have hR_coeff : ∀ n : ℕ,
      R.coeff n =
        if n < 4 * s then (resCount d n : ℚ) - (resCount d (n % s + 4 * s) : ℚ) else 0 := by
    intro n
    have hG_coeff : G.coeff n = if n < d then (resCount d n : ℚ) else 0 := by
      simp only [G, Polynomial.finsetSum_coeff, Polynomial.coeff_smul, Polynomial.coeff_X_pow,
        smul_eq_mul, mul_ite, mul_one, mul_zero]
      by_cases hn : n < d
      · rw [if_pos hn, Finset.sum_eq_single n]
        · simp
        · intro j _ hjn; rw [if_neg (Ne.symm hjn)]
        · intro hn'; exact absurd (Finset.mem_range.mpr hn) hn'
      · rw [if_neg hn, Finset.sum_eq_zero]
        intro j hj
        have hjd : j < d := Finset.mem_range.mp hj
        rw [if_neg (by omega)]
    have hQcyc_coeff : (Q * Polynomial.cyclotomic d ℚ).coeff n =
        if n < d then (resCount d (n % s + 4 * s) : ℚ) else 0 := by
      dsimp only [Q]
      rw [hcyc, Finset.sum_mul_sum, Polynomial.finsetSum_coeff]
      have hterm_coeff : ∀ r ∈ Finset.range s, ∀ j ∈ Finset.range 5,
          (((resCount d (r + 4 * s) : ℚ) • (Polynomial.X : Polynomial ℚ) ^ r) *
            (Polynomial.X : Polynomial ℚ) ^ (j * s)).coeff n =
          if n = r + j * s then (resCount d (r + 4 * s) : ℚ) else 0 := by
        intro r _ j _
        rw [smul_mul_assoc, ← pow_add, Polynomial.coeff_smul, Polynomial.coeff_X_pow, smul_eq_mul]
        split_ifs <;> simp
      have hsum_eq :
          ∑ r ∈ Finset.range s,
            (∑ j ∈ Finset.range 5,
              ((resCount d (r + 4 * s) : ℚ) • (Polynomial.X : Polynomial ℚ) ^ r) *
                (Polynomial.X : Polynomial ℚ) ^ (j * s)).coeff n =
          ∑ r ∈ Finset.range s, ∑ j ∈ Finset.range 5,
            if n = r + j * s then (resCount d (r + 4 * s) : ℚ) else 0 := by
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        rw [Polynomial.finsetSum_coeff]
        exact Finset.sum_congr rfl fun j hj ↦ hterm_coeff r hr j hj
      rw [hsum_eq]
      by_cases hn : n < d
      · rw [if_pos hn]
        have hr0 : n % s ∈ Finset.range s := Finset.mem_range.mpr (Nat.mod_lt n hs_pos)
        have hj0 : n / s ∈ Finset.range 5 :=
          Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hs_pos).mpr (by rw [mul_comm]; omega))
        rw [Finset.sum_eq_single (n % s)]
        · rw [Finset.sum_eq_single (n / s)]
          · have hdecomp : n = n % s + (n / s) * s := by
              have := (Nat.mod_add_div n s).symm
              linarith
            rw [if_pos hdecomp]
          · intro j hj hne
            rw [if_neg]
            intro heq
            have hr_lt : n % s < s := Nat.mod_lt n hs_pos
            have hdiv_eq : n / s = j := by
              rw [heq, Nat.add_mul_div_right _ _ hs_pos, Nat.div_eq_of_lt hr_lt, zero_add]
            exact hne hdiv_eq.symm
          · intro h; exact absurd hj0 h
        · intro r hr hne
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          rw [if_neg]
          intro heq
          have hr_lt : r < s := Finset.mem_range.mp hr
          have : r = n % s := by
            rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr_lt]
          exact hne this
        · intro h; exact absurd hr0 h
      · rw [if_neg hn]
        refine Finset.sum_eq_zero fun r hr ↦ Finset.sum_eq_zero fun j hj ↦ ?_
        have hr_lt : r < s := Finset.mem_range.mp hr
        have hj_lt : j < 5 := Finset.mem_range.mp hj
        have hlt_d : r + j * s < d := by
          have : j * s ≤ 4 * s := Nat.mul_le_mul_right s (by omega)
          omega
        rw [if_neg (by omega)]
    rw [Polynomial.coeff_sub, hG_coeff, hQcyc_coeff]
    by_cases hn4 : n < 4 * s
    · have hnd : n < d := by omega
      rw [if_pos hn4, if_pos hnd, if_pos hnd]
    · rw [if_neg hn4]
      by_cases hnd : n < d
      · rw [if_pos hnd, if_pos hnd]
        have hdiv4 : n / s = 4 := by
          refine Nat.div_eq_of_lt_le ?_ ?_
          · omega
          · change n < 5 * s; omega
        have hmod : n % s + 4 * s = n := by
          have := Nat.mod_add_div n s
          rw [hdiv4] at this
          linarith
        rw [hmod, sub_self]
      · rw [if_neg hnd, if_neg hnd, sub_self]
  -- Now deg(R) < 4s = deg(Φ_d) forces R = 0!
  have hR_zero : R = 0 := by
    by_contra hRne
    have hdegR : R.natDegree < 4 * s := by
      rw [Polynomial.natDegree_lt_iff_degree_lt hRne, Polynomial.degree_lt_iff_coeff_zero]
      intro m hm
      rw [hR_coeff m, if_neg (not_lt.mpr hm)]
    have hdeg_cyc : (Polynomial.cyclotomic d ℚ).natDegree = 4 * s := by
      rw [Polynomial.natDegree_cyclotomic]
      have hp : Nat.Prime 5 := by decide
      have : Nat.totient d = 5 ^ (k - 1) * (5 - 1) := by
        dsimp [d]
        exact Nat.totient_prime_pow hp (by omega)
      dsimp [s]; omega
    have hle := Polynomial.natDegree_le_of_dvd hcyc_dvd_R hRne
    omega
  -- Evaluate R.coeff (t * s) = 0!
  have hts_lt : t * s < 4 * s := Nat.mul_lt_mul_of_pos_right ht hs_pos
  have hzero_coeff : R.coeff (t * s) = 0 := by rw [hR_zero, Polynomial.coeff_zero]
  rw [hR_coeff (t * s), if_pos hts_lt, Nat.mul_mod_left, zero_add] at hzero_coeff
  have heqQ : (resCount d (t * s) : ℚ) = (resCount d (4 * s) : ℚ) := sub_eq_zero.mp hzero_coeff
  exact_mod_cast heqQ

lemma resCount_k1 : resCount 5 0 ≠ resCount 5 4 := by decide
lemma resCount_k2 : resCount 25 5 ≠ resCount 25 20 := by decide
lemma resCount_k3 : resCount 125 50 ≠ resCount 125 100 := by decide
lemma resCount_k4 : resCount 625 0 ≠ resCount 625 500 := by decide
lemma resCount_k5 : resCount 3125 0 ≠ resCount 3125 2500 := by decide
lemma not_mem_ANat_3125 : (3125 : ℕ) ∉ ANat := by decide

/-- **Lemma 2:** For every `k ≥ 1`, `Φ_{5^k}(X)` does not divide `A(X)` in `ℚ[X]`. -/
lemma not_cyclotomic_five_pow_dvd_APoly {k : ℕ} (hk : 1 ≤ k) :
    ¬ (Polynomial.cyclotomic (5 ^ k) ℚ ∣ APoly.map (algebraMap ℤ ℚ)) := by
  intro hdvd
  match k with
  | 0 => omega
  | 1 => exact resCount_k1 (resCount_eq_of_cyclotomic_five_pow_dvd hk hdvd 0 (by omega))
  | 2 => exact resCount_k2 (resCount_eq_of_cyclotomic_five_pow_dvd hk hdvd 1 (by omega))
  | 3 => exact resCount_k3 (resCount_eq_of_cyclotomic_five_pow_dvd hk hdvd 2 (by omega))
  | 4 => exact resCount_k4 (resCount_eq_of_cyclotomic_five_pow_dvd hk hdvd 0 (by omega))
  | 5 => exact resCount_k5 (resCount_eq_of_cyclotomic_five_pow_dvd hk hdvd 0 (by omega))
  | m + 6 =>
    -- Here d = 5^(m+6) ≥ 15625 > 3553 and 4 * s = 4 * 5^(m+5) ≥ 12500 > 3553!
    -- So resCount d 0 = 1 (from 0 ∈ ANat) while resCount d (4*s) = 0!
    have heq := resCount_eq_of_cyclotomic_five_pow_dvd hk hdvd 0 (by omega)
    have h5pow : 3125 ≤ 5 ^ (m + 5) := by
      have : 5 ^ 5 ≤ 5 ^ (m + 5) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have h4s_gt : 3553 < 4 * 5 ^ (m + 5) := by omega
    have hd_gt : 3553 < 5 ^ (m + 6) := by
      have : 5 ^ (m + 6) = 5 * 5 ^ (m + 5) := by rw [pow_succ, mul_comm]
      omega
    have h0_pos : 0 < resCount (5 ^ (m + 6)) (0 * 5 ^ (m + 6 - 1)) := by
      rw [zero_mul]
      refine Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨zero_mem_ANat, Nat.zero_mod _⟩⟩
    have h4_zero : resCount (5 ^ (m + 6)) (4 * 5 ^ (m + 6 - 1)) = 0 := by
      rw [resCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro a ha
      have ha_le : a ≤ 3553 := ANat_le_3553 a ha
      rw [Nat.mod_eq_of_lt (lt_of_le_of_lt ha_le hd_gt)]
      have hsub_eq : m + 6 - 1 = m + 5 := by omega
      rw [hsub_eq]
      omega
    omega

/-- **Theorem 1(3):** `Omega` admits no proper tiling `T ⊆ ℝ`. -/
theorem Omega_not_properTiling : ¬ ∃ T : Set ℝ, IsProperTiling Omega T := by
  rintro ⟨T, hT⟩
  rcases step1_integer_tiling hT with ⟨T', htile⟩
  rcases step2_periodic htile with ⟨L, hL_pos, hper⟩
  rcases step3_poly_congruence htile hL_pos hper with ⟨B, hcard, hcong⟩
  -- Let e = L.factorization 5; since 60 * B.card = L and 5 ∥ 60, we have e ≥ 1 and 5^e ∤ B.card.
  let e : ℕ := L.factorization 5
  have hB_pos : B.card ≠ 0 := by omega
  have hL_ne : L ≠ 0 := by omega
  have hp5 : Nat.Prime 5 := by decide
  have he_eq : e = B.card.factorization 5 + 1 := by
    dsimp [e]
    rw [← hcard, Nat.factorization_mul (by decide : (60 : ℕ) ≠ 0) hB_pos, Finsupp.add_apply]
    have h60 : (60 : ℕ).factorization 5 = 1 := by
      have h1 : 5 ^ 1 ∣ 60 := by decide
      have h2 : ¬ 5 ^ 2 ∣ 60 := by decide
      have hle : 1 ≤ (60 : ℕ).factorization 5 :=
        (hp5.pow_dvd_iff_le_factorization (by decide)).mp h1
      have hlt : ¬ 2 ≤ (60 : ℕ).factorization 5 :=
        fun h ↦ h2 ((hp5.pow_dvd_iff_le_factorization (by decide)).mpr h)
      omega
    omega
  have h5e_not_dvd_B : ¬ (5 ^ e ∣ B.card) := by
    intro hd
    have hle := (hp5.pow_dvd_iff_le_factorization hB_pos).mp hd
    omega
  -- Define BPoly and prove (∑_{j < 5^e} X^j) ∣ BPoly in ℚ[X]
  let BPoly : Polynomial ℤ := ∑ b ∈ B, (Polynomial.X : Polynomial ℤ) ^ b
  have hcongQ :
      ((Polynomial.X : Polynomial ℚ) ^ L - 1) ∣
        (APoly.map (algebraMap ℤ ℚ) * BPoly.map (algebraMap ℤ ℚ) -
          ∑ r ∈ Finset.range L, (Polynomial.X : Polynomial ℚ) ^ r) := by
    rcases hcong with ⟨H, hH⟩
    refine ⟨H.map (algebraMap ℤ ℚ), ?_⟩
    have := congrArg (Polynomial.map (algebraMap ℤ ℚ)) hH
    simpa [BPoly, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_sum,
      Polynomial.map_pow] using this
  -- For every 1 ≤ k ≤ e, Φ_{5^k} divides BPoly.map in ℚ[X]
  have hcyc_dvd_B : ∀ k ∈ Finset.Icc 1 e,
      Polynomial.cyclotomic (5 ^ k) ℚ ∣ BPoly.map (algebraMap ℤ ℚ) := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hke : k ≤ e := (Finset.mem_Icc.mp hk).2
    have h5k_dvd_L : 5 ^ k ∣ L := by
      have : 5 ^ e ∣ L := Nat.ordProj_dvd L 5
      exact dvd_trans (Nat.pow_dvd_pow 5 hke) this
    have h5k_gt1 : 1 < 5 ^ k := one_lt_pow₀ (by norm_num) (by omega)
    -- Φ_{5^k} divides X^L - 1
    have hdvd_XL : Polynomial.cyclotomic (5 ^ k) ℚ ∣ ((Polynomial.X : Polynomial ℚ) ^ L - 1) := by
      rcases h5k_dvd_L with ⟨q, hq⟩
      have hd1 : Polynomial.cyclotomic (5 ^ k) ℚ ∣ ((Polynomial.X : Polynomial ℚ) ^ (5 ^ k) - 1) :=
        Polynomial.cyclotomic.dvd_X_pow_sub_one (5 ^ k) ℚ
      have hd2 : ((Polynomial.X : Polynomial ℚ) ^ (5 ^ k) - 1) ∣
          ((Polynomial.X : Polynomial ℚ) ^ L - 1) := by
        rw [hq, pow_mul]
        exact sub_one_dvd_pow_sub_one _ _
      exact dvd_trans hd1 hd2
    -- Φ_{5^k} divides ∑_{r < L} X^r (since (X - 1) * (∑_{r < L} X^r) = X^L - 1 and Φ_{5^k} ∤ X - 1)
    have hgeom : (Polynomial.X - 1) * (∑ r ∈ Finset.range L, (Polynomial.X : Polynomial ℚ) ^ r) =
        (Polynomial.X : Polynomial ℚ) ^ L - 1 := by
      rw [mul_comm, geom_sum_mul]
    have hirr : Irreducible (Polynomial.cyclotomic (5 ^ k) ℚ) :=
      Polynomial.cyclotomic.irreducible_rat (by positivity)
    have hprime : Prime (Polynomial.cyclotomic (5 ^ k) ℚ) := hirr.prime
    have hnot_dvd_X1 : ¬ (Polynomial.cyclotomic (5 ^ k) ℚ ∣ (Polynomial.X - 1 : Polynomial ℚ)) := by
      intro h
      have hneX1 : (Polynomial.X - 1 : Polynomial ℚ) ≠ 0 := by
        simpa using Polynomial.X_sub_C_ne_zero (1 : ℚ)
      have hdeg := Polynomial.natDegree_le_of_dvd h hneX1
      have hdegX1 : (Polynomial.X - 1 : Polynomial ℚ).natDegree = 1 := by
        simpa using Polynomial.natDegree_X_sub_C (1 : ℚ)
      rw [Polynomial.natDegree_cyclotomic, hdegX1] at hdeg
      have htot : Nat.totient (5 ^ k) = 5 ^ (k - 1) * 4 :=
        Nat.totient_prime_pow hp5 (by omega)
      have : 1 ≤ 5 ^ (k - 1) := Nat.one_le_pow _ _ (by norm_num)
      omega
    have hdvd_geom :
        Polynomial.cyclotomic (5 ^ k) ℚ ∣ ∑ r ∈ Finset.range L, (Polynomial.X : Polynomial ℚ) ^ r := by
      rw [← hgeom] at hdvd_XL
      exact (hprime.dvd_or_dvd hdvd_XL).resolve_left hnot_dvd_X1
    have hdvd_AB :
        Polynomial.cyclotomic (5 ^ k) ℚ ∣
          (APoly.map (algebraMap ℤ ℚ) * BPoly.map (algebraMap ℤ ℚ)) := by
      have hsub := dvd_trans hdvd_XL hcongQ
      have := dvd_add hsub hdvd_geom
      simpa using this
    exact (hprime.dvd_or_dvd hdvd_AB).resolve_left (not_cyclotomic_five_pow_dvd_APoly hk1)
  -- Product of pairwise coprime cyclotomic polynomials ∏_{k=1}^e Φ_{5^k} divides BPoly.map
  have hcop : (Finset.Icc 1 e : Set ℕ).Pairwise
      (fun a b ↦ IsCoprime (Polynomial.cyclotomic (5 ^ a) ℚ) (Polynomial.cyclotomic (5 ^ b) ℚ)) := by
    intro a ha b hb hab
    have hirr_a : Irreducible (Polynomial.cyclotomic (5 ^ a) ℚ) :=
      Polynomial.cyclotomic.irreducible_rat (by positivity)
    have hirr_b : Irreducible (Polynomial.cyclotomic (5 ^ b) ℚ) :=
      Polynomial.cyclotomic.irreducible_rat (by positivity)
    refine hirr_a.coprime_iff_not_dvd.mpr fun hd ↦ hab ?_
    have hdeg1 : (Polynomial.cyclotomic (5 ^ a) ℚ).natDegree ≤
        (Polynomial.cyclotomic (5 ^ b) ℚ).natDegree :=
      Polynomial.natDegree_le_of_dvd hd hirr_b.ne_zero
    have hd_rev : Polynomial.cyclotomic (5 ^ b) ℚ ∣ Polynomial.cyclotomic (5 ^ a) ℚ := by
      rcases hd with ⟨u, hu⟩
      rcases hirr_b.isUnit_or_isUnit hu with hu1 | hu2
      · exact absurd hu1 hirr_a.not_isUnit
      · rcases hu2 with ⟨v, rfl⟩
        exact ⟨(v⁻¹ : (Polynomial ℚ)ˣ), by rw [hu, mul_assoc, Units.mul_inv, mul_one]⟩
    have hdeg2 : (Polynomial.cyclotomic (5 ^ b) ℚ).natDegree ≤
        (Polynomial.cyclotomic (5 ^ a) ℚ).natDegree :=
      Polynomial.natDegree_le_of_dvd hd_rev hirr_a.ne_zero
    have hdeg_eq : (Polynomial.cyclotomic (5 ^ a) ℚ).natDegree =
        (Polynomial.cyclotomic (5 ^ b) ℚ).natDegree := le_antisymm hdeg1 hdeg2
    rw [Polynomial.natDegree_cyclotomic, Polynomial.natDegree_cyclotomic] at hdeg_eq
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    have hb1 : 1 ≤ b := (Finset.mem_Icc.mp hb).1
    rw [Nat.totient_prime_pow hp5 (by omega), Nat.totient_prime_pow hp5 (by omega)] at hdeg_eq
    have hpow_eq : 5 ^ (a - 1) = 5 ^ (b - 1) := by omega
    have hsub_eq := Nat.pow_right_injective (by norm_num : 1 < 5) hpow_eq
    omega
  have hprod_dvd_B :
      (∏ k ∈ Finset.Icc 1 e, Polynomial.cyclotomic (5 ^ k) ℚ) ∣ BPoly.map (algebraMap ℤ ℚ) :=
    Finset.prod_dvd_of_coprime hcop hcyc_dvd_B
  -- Identify ∏_{k=1}^e Φ_{5^k} = ∑_{j < 5^e} X^j!
  let PInt : Polynomial ℤ := ∑ j ∈ Finset.range (5 ^ e), (Polynomial.X : Polynomial ℤ) ^ j
  have hP_eq :
      ∏ k ∈ Finset.Icc 1 e, Polynomial.cyclotomic (5 ^ k) ℚ = PInt.map (algebraMap ℤ ℚ) := by
    have hprod_all := Polynomial.prod_cyclotomic_eq_X_pow_sub_one (n := 5 ^ e) (R := ℚ) (by positivity)
    rw [Nat.divisors_prime_pow hp5, Finset.prod_map] at hprod_all
    simp only [Function.Embedding.coeFn_mk] at hprod_all
    have hrange_split : Finset.range (e + 1) = insert 0 (Finset.Icc 1 e) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hrange_split, Finset.prod_insert (by simp)] at hprod_all
    simp only [pow_zero, Polynomial.cyclotomic_one] at hprod_all
    have hgeom : (Polynomial.X - 1) * PInt.map (algebraMap ℤ ℚ) =
        (Polynomial.X : Polynomial ℚ) ^ (5 ^ e) - 1 := by
      have : PInt.map (algebraMap ℤ ℚ) = ∑ j ∈ Finset.range (5 ^ e), (Polynomial.X : Polynomial ℚ) ^ j := by
        simp [PInt, Polynomial.map_sum, Polynomial.map_pow]
      rw [this, mul_comm, geom_sum_mul]
    have hneX1 : (Polynomial.X - 1 : Polynomial ℚ) ≠ 0 := by
      simpa using Polynomial.X_sub_C_ne_zero (1 : ℚ)
    exact mul_left_cancel₀ hneX1 (hprod_all.trans hgeom.symm)
  rw [hP_eq] at hprod_dvd_B
  -- Pull monic divisibility from ℚ[X] back to ℤ[X] using modByMonic!
  have hP_monic : PInt.Monic := by
    have h5e_pos : 1 ≤ 5 ^ e := Nat.one_le_pow _ _ (by norm_num)
    have hsplit : Finset.range (5 ^ e) = insert (5 ^ e - 1) (Finset.range (5 ^ e - 1)) := by
      ext j; simp only [Finset.mem_range, Finset.mem_insert]; omega
    have hP_split : PInt = (Polynomial.X : Polynomial ℤ) ^ (5 ^ e - 1) +
        ∑ j ∈ Finset.range (5 ^ e - 1), (Polynomial.X : Polynomial ℤ) ^ j := by
      dsimp [PInt]
      rw [hsplit, Finset.sum_insert (by simp)]
    rw [hP_split]
    refine Polynomial.Monic.add_of_left (Polynomial.monic_X_pow _) ?_
    refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
    rw [Polynomial.degree_X_pow, Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
    intro j hj
    rw [Polynomial.degree_X_pow]
    exact WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hj)
  have hrem_zero : (BPoly %ₘ PInt) = 0 := by
    have hmap_rem : (BPoly %ₘ PInt).map (algebraMap ℤ ℚ) =
        BPoly.map (algebraMap ℤ ℚ) %ₘ PInt.map (algebraMap ℤ ℚ) :=
      Polynomial.map_modByMonic (algebraMap ℤ ℚ) hP_monic
    have hmodQ_zero : BPoly.map (algebraMap ℤ ℚ) %ₘ PInt.map (algebraMap ℤ ℚ) = 0 :=
      (Polynomial.modByMonic_eq_zero_iff_dvd (hP_monic.map (algebraMap ℤ ℚ))).mpr hprod_dvd_B
    rw [hmodQ_zero] at hmap_rem
    exact Polynomial.map_injective (algebraMap ℤ ℚ) (RingHom.injective_int _)
      (by simpa using hmap_rem)
  have hP_dvd_BInt : PInt ∣ BPoly :=
    (Polynomial.modByMonic_eq_zero_iff_dvd hP_monic).mp hrem_zero
  -- Evaluate at X = 1: 5^e ∣ B.card, contradicting h5e_not_dvd_B!
  rcases hP_dvd_BInt with ⟨H, hH⟩
  have heval := congrArg (Polynomial.eval (1 : ℤ)) hH
  have hP1 : PInt.eval 1 = (5 ^ e : ℤ) := by
    simp [PInt, Polynomial.eval_finsetSum]
  have hB1 : BPoly.eval 1 = (B.card : ℤ) := by
    simp [BPoly, Polynomial.eval_finsetSum]
  rw [Polynomial.eval_mul, hP1, hB1] at heval
  have hdvdZ : ((5 ^ e : ℕ) : ℤ) ∣ (B.card : ℤ) := ⟨H.eval 1, by push_cast; exact heval⟩
  exact h5e_not_dvd_B (Int.ofNat_dvd.mp hdvdZ)

/-- Main refutation of `WeakTiling.problem_4_2`. -/
theorem problem_4_2_refutation :
    ¬ ∀ (n : ℕ) (_ : 3 ≤ n) (Ω : Set ℝ)
      (_ : IsUnionOfNIntervals n Ω) (ν : Measure ℝ) (_ : IsWeakTilingMeasure Ω ν),
      ∃ T : Set ℝ, IsProperTiling Ω T := by
  intro hall
  exact Omega_not_properTiling
    (hall 60 (by decide) Omega Omega_isUnionOfNIntervals nu Omega_isWeakTilingMeasure)

end WeakTiling.Counterexample
