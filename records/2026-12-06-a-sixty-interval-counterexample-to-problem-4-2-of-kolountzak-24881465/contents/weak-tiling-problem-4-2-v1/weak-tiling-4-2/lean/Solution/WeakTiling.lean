import Solution.Construction
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Dirac

open MeasureTheory Set ENNReal NNReal

namespace WeakTiling.Counterexample

/-- Reusable exact evaluation of the Bochner integral against a countable weighted Dirac sum
    when the integrand vanishes outside a measurable set `K` meeting only finitely many atoms. -/
lemma integral_sum_smul_dirac_of_finite_support
    {ι : Type*} (c : ι → ℝ≥0) (p : ι → ℝ) (f : ℝ → ℝ) (K : Set ℝ)
    (hK : MeasurableSet K) (hf : ∀ t, t ∉ K → f t = 0)
    (S : Finset ι) (hS : ∀ i, p i ∈ K → i ∈ S) :
    ∫ t, f t ∂(Measure.sum (fun i ↦ (c i : ℝ≥0∞) • Measure.dirac (p i))) =
      ∑ i ∈ S, (c i : ℝ) * f (p i) := by
  let ν : Measure ℝ := Measure.sum (fun i ↦ (c i : ℝ≥0∞) • Measure.dirac (p i))
  have hfeq : f = K.indicator f := by
    funext t
    by_cases ht : t ∈ K
    · simp [Set.indicator_of_mem ht]
    · simp [Set.indicator_of_notMem ht, hf t ht]
  have hrestr : ν.restrict K =
      ∑ i ∈ S, (c i : ℝ≥0∞) • (Measure.dirac (p i)).restrict K := by
    ext s hs
    rw [Measure.restrict_apply hs, Measure.finsetSum_apply]
    simp only [ν, Measure.sum_apply _ (hs.inter hK), Measure.smul_apply, smul_eq_mul,
      Measure.restrict_apply hs]
    rw [tsum_eq_sum]
    intro i hi
    have hnotK : p i ∉ K := fun h ↦ hi (hS i h)
    have hnot : p i ∉ s ∩ K := fun h ↦ hnotK h.2
    simp [Measure.dirac_apply' _ (hs.inter hK), Set.indicator_of_notMem hnot]
  classical
  have hterm : ∀ i : ι,
      (Measure.dirac (p i)).restrict K =
        if p i ∈ K then Measure.dirac (p i) else 0 := by
    intro i
    split_ifs with h
    · ext s hs
      rw [Measure.restrict_apply hs, Measure.dirac_apply' _ (hs.inter hK), Measure.dirac_apply' _ hs]
      by_cases hs' : p i ∈ s
      · simp [Set.indicator_of_mem (show p i ∈ s ∩ K from ⟨hs', h⟩), Set.indicator_of_mem hs']
      · simp [Set.indicator_of_notMem (show p i ∉ s ∩ K from fun hx ↦ hs' hx.1),
          Set.indicator_of_notMem hs']
    · ext s hs
      rw [Measure.restrict_apply hs, Measure.dirac_apply' _ (hs.inter hK)]
      simp [Set.indicator_of_notMem (show p i ∉ s ∩ K from fun hx ↦ h hx.2)]
  have hint_each : ∀ i ∈ S,
      Integrable f ((c i : ℝ≥0∞) • (Measure.dirac (p i)).restrict K) := by
    intro i _
    rw [hterm i]
    split_ifs with h
    · exact (integrable_dirac (by simp)).smul_measure ENNReal.coe_ne_top
    · simp
  conv_lhs => rw [hfeq]
  rw [integral_indicator hK]
  change ∫ t, f t ∂(ν.restrict K) = _
  rw [hrestr, integral_finsetSum_measure hint_each]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hterm i]
  split_ifs with h
  · rw [integral_smul_measure, ENNReal.coe_toReal, smul_eq_mul, integral_dirac]
  · simp [hf (p i) h]

/-! ### Truncated `p`-adic valuation and the common weak weight `w` on `ℤ / 900 ℤ` -/

/-- Truncated `p`-adic valuation `v_p(x) ∈ {0, 1, 2}` for `x : ℤ`. -/
def vp (p : ℕ) (x : ℤ) : Fin 3 :=
  if x % ((p * p : ℕ) : ℤ) = 0 then 2
  else if x % (p : ℤ) = 0 then 1
  else 0

/-- Numerators `240 * w̃(v₂, v₃, v₅) ∈ ℕ` from Section 2.3 of `PROOF.md`. -/
def wNat : Fin 3 → Fin 3 → Fin 3 → ℕ
  | 0, 0, 0 => 10
  | 1, 0, 0 => 10
  | 2, 0, 0 => 10
  | 0, 1, 0 => 8
  | 0, 2, 0 => 8
  | 0, 1, 1 => 12
  | 0, 1, 2 => 12
  | 1, 1, 1 => 45
  | 2, 1, 1 => 45
  | 1, 2, 1 => 60
  | 2, 2, 2 => 240
  | _, _, _ => 0

/-- Scaled integer weight `240 * w(m)` for `m : ℤ`. -/
def wVal (m : ℤ) : ℕ := wNat (vp 2 m) (vp 3 m) (vp 5 m)

/-- Nonnegative rational weight `w(m) = wVal m / 240` as `ℝ≥0`. -/
noncomputable def wNN (m : ℤ) : ℝ≥0 := (wVal m : ℝ≥0) / 240

lemma wVal_zero : wVal 0 = 240 := by decide

lemma wVal_le_240 (m : ℤ) : wVal m ≤ 240 := by
  unfold wVal
  generalize vp 2 m = a
  generalize vp 3 m = b
  generalize vp 5 m = c
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

lemma wNN_le_one (m : ℤ) : wNN m ≤ 1 := by
  unfold wNN
  rw [div_le_iff₀ (by norm_num : (0 : ℝ≥0) < 240), one_mul]
  exact_mod_cast wVal_le_240 m

lemma wNN_zero : wNN 0 = 1 := by
  unfold wNN
  rw [wVal_zero]
  norm_num

lemma vp_mod_sq (p : ℕ) (m : ℤ) : vp p m = vp p (m % ((p * p : ℕ) : ℤ)) := by
  unfold vp
  have h1 : (m % ((p * p : ℕ) : ℤ)) % ((p * p : ℕ) : ℤ) = m % ((p * p : ℕ) : ℤ) :=
    Int.emod_emod _ _
  have hdvd : (p : ℤ) ∣ ((p * p : ℕ) : ℤ) := by
    push_cast; exact dvd_mul_right (p : ℤ) (p : ℤ)
  have h2 : (m % ((p * p : ℕ) : ℤ)) % (p : ℤ) = m % (p : ℤ) :=
    Int.emod_emod_of_dvd m hdvd
  rw [h1, h2]

lemma vp_sub_900 (p : ℕ) (hp : ((p * p : ℕ) : ℤ) ∣ 900) (m : ℤ) :
    vp p (m - 900) = vp p m := by
  rw [vp_mod_sq p (m - 900), vp_mod_sq p m]
  have h : (m - 900) % ((p * p : ℕ) : ℤ) = m % ((p * p : ℕ) : ℤ) := by
    rcases hp with ⟨k, hk⟩
    rw [hk]
    have : m - ((p * p : ℕ) : ℤ) * k = m + ((p * p : ℕ) : ℤ) * (-k) := by ring
    rw [this, Int.add_mul_emod_self_left]
  rw [h]

lemma wVal_sub_900 (m : ℤ) : wVal (m - 900) = wVal m := by
  unfold wVal
  rw [vp_sub_900 2 ⟨225, by norm_num⟩, vp_sub_900 3 ⟨100, by norm_num⟩,
    vp_sub_900 5 ⟨36, by norm_num⟩]

/-! ### Lemma 1: The 16 factored CRT sums on `ℤ / 900 ℤ` -/

/-- Exact CRT factorization of `A1Nat` as `{0,1} × {0,1,2} × {0,5,10,15,20}` in `ℤ_4 × ℤ_9 × ℤ_25`. -/
def A1CRT : Finset (ℕ × ℕ × ℕ) :=
  ({0, 1} : Finset ℕ) ×ˢ (({0, 1, 2} : Finset ℕ) ×ˢ ({0, 5, 10, 15, 20} : Finset ℕ))

/-- Exact CRT factorization of `A2Nat` as `{0,2} × {0,3,6} × {0,1,2,3,4}` in `ℤ_4 × ℤ_9 × ℤ_25`. -/
def A2CRT : Finset (ℕ × ℕ × ℕ) :=
  ({0, 2} : Finset ℕ) ×ˢ (({0, 3, 6} : Finset ℕ) ×ˢ ({0, 1, 2, 3, 4} : Finset ℕ))

lemma A1_crt_image :
    A1Nat.image (fun a ↦ (a % 4, a % 9, a % 25)) = A1CRT := by decide

lemma A2_crt_image :
    A2Nat.image (fun a ↦ (a % 4, a % 9, a % 25)) = A2CRT := by decide

lemma A1CRT_card : A1CRT.card = 30 := by decide
lemma A2CRT_card : A2CRT.card = 30 := by decide

lemma A1_crt_injOn :
    Set.InjOn (fun a : ℕ ↦ (a % 4, a % 9, a % 25)) (A1Nat : Set ℕ) := by
  have hcard : (A1Nat.image (fun a ↦ (a % 4, a % 9, a % 25))).card = A1Nat.card := by
    rw [A1_crt_image, A1CRT_card, A1Nat_card]
  exact Finset.injOn_of_card_image_eq hcard

lemma A2_crt_injOn :
    Set.InjOn (fun a : ℕ ↦ (a % 4, a % 9, a % 25)) (A2Nat : Set ℕ) := by
  have hcard : (A2Nat.image (fun a ↦ (a % 4, a % 9, a % 25))).card = A2Nat.card := by
    rw [A2_crt_image, A2CRT_card, A2Nat_card]
  exact Finset.injOn_of_card_image_eq hcard

lemma vp_sub_nat_mod (p : ℕ) (q : ℤ) (a : ℕ) :
    vp p (q - (a : ℤ)) =
      vp p ((q % ((p * p : ℕ) : ℤ)) - ((a % (p * p) : ℕ) : ℤ)) := by
  rw [vp_mod_sq p (q - a), vp_mod_sq p ((q % ((p * p : ℕ) : ℤ)) - ((a % (p * p) : ℕ) : ℤ))]
  congr 1
  have h1 : (q - (a : ℤ)) % ((p * p : ℕ) : ℤ) =
      (q % ((p * p : ℕ) : ℤ) - ((a : ℤ) % ((p * p : ℕ) : ℤ))) % ((p * p : ℕ) : ℤ) :=
    Int.sub_emod q (a : ℤ) ((p * p : ℕ) : ℤ)
  have h2 : ((a : ℤ) % ((p * p : ℕ) : ℤ)) = ((a % (p * p) : ℕ) : ℤ) := by
    exact_mod_cast (Int.natCast_emod a (p * p)).symm
  rw [h1, h2]

lemma wVal_sub_eq_crt (q : ℤ) (a : ℕ) :
    wVal (q - (a : ℤ)) =
      wNat (vp 2 ((q % 4) - ((a % 4 : ℕ) : ℤ)))
           (vp 3 ((q % 9) - ((a % 9 : ℕ) : ℤ)))
           (vp 5 ((q % 25) - ((a % 25 : ℕ) : ℤ))) := by
  unfold wVal
  rw [vp_sub_nat_mod 2 q a, vp_sub_nat_mod 3 q a, vp_sub_nat_mod 5 q a]
  rfl

/-- All 4 × 9 × 25 = 900 residue classes collapse immediately on the 3-factor product `A1CRT`. -/
lemma sum_A1CRT_eq_240 (u : Fin 4) (v : Fin 9) (z : Fin 25) :
    ∑ t ∈ A1CRT,
      wNat (vp 2 ((u : ℤ) - (t.1 : ℤ)))
           (vp 3 ((v : ℤ) - (t.2.1 : ℤ)))
           (vp 5 ((z : ℤ) - (t.2.2 : ℤ))) = 240 := by
  revert u v z
  decide

lemma sum_A2CRT_eq_240 (u : Fin 4) (v : Fin 9) (z : Fin 25) :
    ∑ t ∈ A2CRT,
      wNat (vp 2 ((u : ℤ) - (t.1 : ℤ)))
           (vp 3 ((v : ℤ) - (t.2.1 : ℤ)))
           (vp 5 ((z : ℤ) - (t.2.2 : ℤ))) = 240 := by
  revert u v z
  decide

/-- **Lemma 1 (for `A₁`):** `∑_{a ∈ A₁} wVal(q - a) = 240` for every integer `q`. -/
lemma sum_A1_wVal (q : ℤ) : ∑ a ∈ A1Nat, wVal (q - (a : ℤ)) = 240 := by
  have hu0 : 0 ≤ q % 4 := Int.emod_nonneg q (by norm_num)
  have hu1 : q % 4 < 4 := Int.emod_lt_of_pos q (by norm_num)
  have hv0 : 0 ≤ q % 9 := Int.emod_nonneg q (by norm_num)
  have hv1 : q % 9 < 9 := Int.emod_lt_of_pos q (by norm_num)
  have hz0 : 0 ≤ q % 25 := Int.emod_nonneg q (by norm_num)
  have hz1 : q % 25 < 25 := Int.emod_lt_of_pos q (by norm_num)
  let u : Fin 4 := ⟨(q % 4).toNat, by omega⟩
  let v : Fin 9 := ⟨(q % 9).toNat, by omega⟩
  let z : Fin 25 := ⟨(q % 25).toNat, by omega⟩
  have hu : (u : ℤ) = q % 4 := by dsimp [u]; omega
  have hv : (v : ℤ) = q % 9 := by dsimp [v]; omega
  have hz : (z : ℤ) = q % 25 := by dsimp [z]; omega
  calc
    ∑ a ∈ A1Nat, wVal (q - (a : ℤ))
      = ∑ a ∈ A1Nat,
          wNat (vp 2 ((u : ℤ) - ((a % 4 : ℕ) : ℤ)))
               (vp 3 ((v : ℤ) - ((a % 9 : ℕ) : ℤ)))
               (vp 5 ((z : ℤ) - ((a % 25 : ℕ) : ℤ))) := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [wVal_sub_eq_crt, hu, hv, hz]
    _ = ∑ t ∈ A1Nat.image (fun a : ℕ ↦ (a % 4, a % 9, a % 25)),
          wNat (vp 2 ((u : ℤ) - (t.1 : ℤ)))
               (vp 3 ((v : ℤ) - (t.2.1 : ℤ)))
               (vp 5 ((z : ℤ) - (t.2.2 : ℤ))) := by
        rw [Finset.sum_image (fun x hx y hy hxy ↦ A1_crt_injOn hx hy hxy)]
    _ = 240 := by
        rw [A1_crt_image]
        exact sum_A1CRT_eq_240 u v z

/-- **Lemma 1 (for `A₂`):** `∑_{a ∈ A₂} wVal(q - a) = 240` for every integer `q`. -/
lemma sum_A2_wVal (q : ℤ) : ∑ a ∈ A2Nat, wVal (q - (a : ℤ)) = 240 := by
  have hu0 : 0 ≤ q % 4 := Int.emod_nonneg q (by norm_num)
  have hu1 : q % 4 < 4 := Int.emod_lt_of_pos q (by norm_num)
  have hv0 : 0 ≤ q % 9 := Int.emod_nonneg q (by norm_num)
  have hv1 : q % 9 < 9 := Int.emod_lt_of_pos q (by norm_num)
  have hz0 : 0 ≤ q % 25 := Int.emod_nonneg q (by norm_num)
  have hz1 : q % 25 < 25 := Int.emod_lt_of_pos q (by norm_num)
  let u : Fin 4 := ⟨(q % 4).toNat, by omega⟩
  let v : Fin 9 := ⟨(q % 9).toNat, by omega⟩
  let z : Fin 25 := ⟨(q % 25).toNat, by omega⟩
  have hu : (u : ℤ) = q % 4 := by dsimp [u]; omega
  have hv : (v : ℤ) = q % 9 := by dsimp [v]; omega
  have hz : (z : ℤ) = q % 25 := by dsimp [z]; omega
  calc
    ∑ a ∈ A2Nat, wVal (q - (a : ℤ))
      = ∑ a ∈ A2Nat,
          wNat (vp 2 ((u : ℤ) - ((a % 4 : ℕ) : ℤ)))
               (vp 3 ((v : ℤ) - ((a % 9 : ℕ) : ℤ)))
               (vp 5 ((z : ℤ) - ((a % 25 : ℕ) : ℤ))) := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [wVal_sub_eq_crt, hu, hv, hz]
    _ = ∑ t ∈ A2Nat.image (fun a : ℕ ↦ (a % 4, a % 9, a % 25)),
          wNat (vp 2 ((u : ℤ) - (t.1 : ℤ)))
               (vp 3 ((v : ℤ) - (t.2.1 : ℤ)))
               (vp 5 ((z : ℤ) - (t.2.2 : ℤ))) := by
        rw [Finset.sum_image (fun x hx y hy hxy ↦ A2_crt_injOn hx hy hxy)]
    _ = 240 := by
        rw [A2_crt_image]
        exact sum_A2CRT_eq_240 u v z

/-! ### Construction of `ν` and Proof of Theorem 1(2) (`IsWeakTilingMeasure Omega nu`) -/

/-- The `1800`-periodic pure point weak tiling measure `ν = ∑_{m ≠ 0} w(m) δ_{2m}` on `ℝ`. -/
noncomputable def nu : Measure ℝ :=
  Measure.sum (fun m : {m : ℤ // m ≠ 0} ↦ (wNN m.1 : ℝ≥0∞) • Measure.dirac ((2 * m.1 : ℤ) : ℝ))

lemma nu_isLocallyFinite : IsLocallyFiniteMeasure nu := by
  refine ⟨fun x ↦ ⟨Set.Ioo (x - 1) (x + 1), Ioo_mem_nhds (by linarith) (by linarith), ?_⟩⟩
  rw [nu, Measure.sum_apply _ measurableSet_Ioo]
  by_cases h : ∃ m : {m : ℤ // m ≠ 0}, ((2 * m.1 : ℤ) : ℝ) ∈ Set.Ioo (x - 1) (x + 1)
  · rcases h with ⟨m₀, hm₀⟩
    have huniq : ∀ m : {m : ℤ // m ≠ 0},
        ((2 * m.1 : ℤ) : ℝ) ∈ Set.Ioo (x - 1) (x + 1) → m = m₀ := by
      intro m hm
      have h1 : x - 1 < (2 * m.1 : ℝ) ∧ (2 * m.1 : ℝ) < x + 1 := by exact_mod_cast hm
      have h2 : x - 1 < (2 * m₀.1 : ℝ) ∧ (2 * m₀.1 : ℝ) < x + 1 := by exact_mod_cast hm₀
      have hlt : -(2 : ℝ) < (2 * (m.1 - m₀.1) : ℝ) ∧ (2 * (m.1 - m₀.1) : ℝ) < 2 := by
        constructor <;> linarith
      have hint1 : (-2 : ℤ) < 2 * (m.1 - m₀.1) := by
        have : ((-2 : ℤ) : ℝ) < ((2 * (m.1 - m₀.1) : ℤ) : ℝ) := by push_cast; linarith
        exact_mod_cast this
      have hint2 : 2 * (m.1 - m₀.1) < (2 : ℤ) := by
        have : ((2 * (m.1 - m₀.1) : ℤ) : ℝ) < ((2 : ℤ) : ℝ) := by push_cast; linarith
        exact_mod_cast this
      exact Subtype.ext (by omega)
    rw [tsum_eq_single m₀]
    · rw [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ measurableSet_Ioo,
        Set.indicator_of_mem hm₀, Pi.one_apply, mul_one]
      exact lt_of_le_of_lt (ENNReal.coe_le_coe.mpr (wNN_le_one m₀.1)) ENNReal.one_lt_top
    · intro m hm
      have hnot : ((2 * m.1 : ℤ) : ℝ) ∉ Set.Ioo (x - 1) (x + 1) := fun hmem ↦ hm (huniq m hmem)
      rw [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ measurableSet_Ioo,
        Set.indicator_of_notMem hnot, mul_zero]
  · push Not at h
    have hzero : ∀ m : {m : ℤ // m ≠ 0},
        ((wNN m.1 : ℝ≥0∞) • Measure.dirac ((2 * m.1 : ℤ) : ℝ)) (Set.Ioo (x - 1) (x + 1)) = 0 := by
      intro m
      rw [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ measurableSet_Ioo,
        Set.indicator_of_notMem (h m), mul_zero]
    rw [tsum_congr hzero, tsum_zero]
    exact ENNReal.zero_lt_top

lemma conv_nu_at_nonint {x : ℝ} (hx : x ∉ Set.range ((↑) : ℤ → ℝ)) :
    ∫ t, Omega.indicator (fun _ ↦ (1 : ℝ)) (x - t) ∂nu =
      Omegaᶜ.indicator (fun _ ↦ (1 : ℝ)) x := by
  let K : Set ℝ := Set.Ioo (x - 3554) x
  have hf : ∀ t : ℝ, t ∉ K → Omega.indicator (fun _ ↦ (1 : ℝ)) (x - t) = 0 := by
    intro t ht
    refine Set.indicator_of_notMem ?_ _
    intro hmem
    have hsub := Omega_subset_Icc hmem
    have hfl : (⌊x⌋ : ℝ) < x := by
      rcases lt_or_eq_of_le (Int.floor_le x) with h | h
      · exact h
      · exact absurd ⟨⌊x⌋, h⟩ hx
    have hmem2 := (mem_Omega_iff_AInt (x - t)).mp hmem
    rcases hmem2 with ⟨a, ha, ha1, ha2⟩
    have ha0 : (0 : ℝ) ≤ (a : ℝ) := by exact_mod_cast AInt_nonneg a ha
    have ha3 : (a : ℝ) ≤ 3553 := by exact_mod_cast AInt_le_3553 a ha
    exact ht ⟨by linarith, by linarith⟩
  -- Finite index set covering all nonzero m with 2m ∈ K:
  -- since 2m ∈ (x - 3554, x) implies ⌊x⌋ - 3554 < 2m < ⌊x⌋ + 1, we have m ∈ [⌊x⌋/2 - 2000, ⌊x⌋/2 + 2000].
  let lo : ℤ := ⌊x⌋ / 2 - 2000
  let hi : ℤ := ⌊x⌋ / 2 + 2000
  let emb : {z : ℤ // z ∈ (Finset.Icc lo hi).erase 0} ↪ {m : ℤ // m ≠ 0} :=
    ⟨fun z ↦ ⟨z.1, (Finset.mem_erase.mp z.2).1⟩, by
      intro a b h; exact Subtype.ext (by injection h)⟩
  let S : Finset {m : ℤ // m ≠ 0} := ((Finset.Icc lo hi).erase 0).attach.map emb
  have hS : ∀ m : {m : ℤ // m ≠ 0}, ((2 * m.1 : ℤ) : ℝ) ∈ K → m ∈ S := by
    intro m hm
    have h1 : x - 3554 < (2 * m.1 : ℝ) ∧ (2 * m.1 : ℝ) < x := by exact_mod_cast hm
    have hfl1 : (⌊x⌋ : ℝ) ≤ x := Int.floor_le x
    have hfl2 : x < (⌊x⌋ : ℝ) + 1 := Int.lt_floor_add_one x
    have hlo : lo ≤ m.1 := by
      have : ((⌊x⌋ - 3554 : ℤ) : ℝ) < ((2 * m.1 : ℤ) : ℝ) := by push_cast; linarith
      have : ⌊x⌋ - 3554 < 2 * m.1 := by exact_mod_cast this
      dsimp [lo]; omega
    have hhi : m.1 ≤ hi := by
      have : ((2 * m.1 : ℤ) : ℝ) < ((⌊x⌋ + 1 : ℤ) : ℝ) := by push_cast; linarith
      have : 2 * m.1 < ⌊x⌋ + 1 := by exact_mod_cast this
      dsimp [hi]; omega
    have hmem_erase : m.1 ∈ (Finset.Icc lo hi).erase 0 :=
      Finset.mem_erase.mpr ⟨m.2, Finset.mem_Icc.mpr ⟨hlo, hhi⟩⟩
    exact Finset.mem_map.mpr ⟨⟨m.1, hmem_erase⟩, Finset.mem_attach _ _, rfl⟩
  rw [nu, integral_sum_smul_dirac_of_finite_support
    (fun m ↦ wNN m.1) (fun m ↦ ((2 * m.1 : ℤ) : ℝ))
    (fun t ↦ Omega.indicator (fun _ ↦ (1 : ℝ)) (x - t)) K measurableSet_Ioo hf S hS]
  -- Rewrite the sum over S as a sum over Finset.Icc lo hi (minus the m = 0 term)
  have hsum_S :
      ∑ m ∈ S, (wNN m.1 : ℝ) * Omega.indicator (fun _ ↦ (1 : ℝ)) (x - ((2 * m.1 : ℤ) : ℝ)) =
        ∑ m ∈ (Finset.Icc lo hi).erase 0,
          if ⌊x⌋ - 2 * m ∈ AInt then (wNN m : ℝ) else 0 := by
    rw [Finset.sum_map]
    have h1 :
        ∑ z ∈ ((Finset.Icc lo hi).erase 0).attach,
            (wNN (emb z).1 : ℝ) *
              Omega.indicator (fun _ ↦ (1 : ℝ)) (x - ((2 * (emb z).1 : ℤ) : ℝ)) =
          ∑ m ∈ (Finset.Icc lo hi).erase 0,
            (wNN m : ℝ) * Omega.indicator (fun _ ↦ (1 : ℝ)) (x - ((2 * m : ℤ) : ℝ)) :=
      Finset.sum_attach ((Finset.Icc lo hi).erase 0)
        (fun m ↦ (wNN m : ℝ) * Omega.indicator (fun _ ↦ (1 : ℝ)) (x - ((2 * m : ℤ) : ℝ)))
    rw [h1]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    by_cases hmem : ⌊x⌋ - 2 * m ∈ AInt
    · have hOm : x - ((2 * m : ℤ) : ℝ) ∈ Omega := (sub_int_mem_Omega_iff hx (2 * m)).mpr hmem
      rw [Set.indicator_of_mem hOm, mul_one, if_pos hmem]
    · have hOm : x - ((2 * m : ℤ) : ℝ) ∉ Omega :=
        fun h ↦ hmem ((sub_int_mem_Omega_iff hx (2 * m)).mp h)
      rw [Set.indicator_of_notMem hOm, mul_zero, if_neg hmem]
  rw [hsum_S]
  -- Add and subtract m = 0 (which lies in Finset.Icc lo hi? Wait: 0 may not lie in [lo, hi]!)
  -- Instead, compare directly by parity of ⌊x⌋ against A1Nat / A2Nat!
  have htotal :
      (∑ m ∈ (Finset.Icc lo hi).erase 0, if ⌊x⌋ - 2 * m ∈ AInt then (wNN m : ℝ) else 0) +
        (if ⌊x⌋ ∈ AInt then (wNN 0 : ℝ) else 0) = 1 := by
    -- Split by parity of ⌊x⌋:
    rcases Int.even_or_odd ⌊x⌋ with ⟨q, hq⟩ | ⟨q, hq⟩
    · -- Even case: ⌊x⌋ = q + q = 2 * q
      have hfl : ⌊x⌋ = 2 * q := by omega
      -- Bijection between a ∈ A1Nat and m = q - a!
      have hsum_full :
          (∑ m ∈ (Finset.Icc lo hi).erase 0, if ⌊x⌋ - 2 * m ∈ AInt then (wNN m : ℝ) else 0) +
            (if ⌊x⌋ ∈ AInt then (wNN 0 : ℝ) else 0) =
          ∑ a ∈ A1Nat, (wNN (q - (a : ℤ)) : ℝ) := by
        -- Let M1 = A1Nat.image (fun a ↦ q - (a : ℤ)); every m ∈ M1 with m ≠ 0 lies in (Icc lo hi).erase 0!
        let f : ℕ → ℤ := fun a ↦ q - (a : ℤ)
        have hfinj : Function.Injective f := fun a b h ↦ by dsimp [f] at h; omega
        have hsub : (A1Nat.image f).erase 0 ⊆ (Finset.Icc lo hi).erase 0 := by
          intro m hm
          rcases Finset.mem_erase.mp hm with ⟨hm0, hmIm⟩
          rcases Finset.mem_image.mp hmIm with ⟨a, ha, rfl⟩
          refine Finset.mem_erase.mpr ⟨hm0, Finset.mem_Icc.mpr ⟨?_, ?_⟩⟩
          · have ha_le : a ≤ 1776 := by
              have : 2 * a ∈ ANat := by
                rw [ANat, List.mem_toFinset, AList, List.mem_append]
                left; exact List.mem_map.mpr ⟨a, List.mem_toFinset.mp ha, rfl⟩
              have := ANat_le_3553 (2 * a) this
              omega
            dsimp [lo, f]; omega
          · dsimp [hi, f]; omega
        have hzero_out : ∀ m ∈ (Finset.Icc lo hi).erase 0,
            m ∉ (A1Nat.image f).erase 0 →
              (if ⌊x⌋ - 2 * m ∈ AInt then (wNN m : ℝ) else 0) = 0 := by
          intro m hm hnot
          have hm0 : m ≠ 0 := (Finset.mem_erase.mp hm).1
          rw [if_neg]
          intro hmemA
          have h2 : 2 * (q - m) ∈ AInt := by
            have : 2 * (q - m) = ⌊x⌋ - 2 * m := by omega
            rwa [this]
          rcases (even_mem_AInt_iff (q - m)).mp h2 with ⟨a, ha, heq⟩
          exact hnot (Finset.mem_erase.mpr ⟨hm0, Finset.mem_image.mpr ⟨a, ha, by dsimp [f]; omega⟩⟩)
        have hsum1 :
            ∑ m ∈ (Finset.Icc lo hi).erase 0, (if ⌊x⌋ - 2 * m ∈ AInt then (wNN m : ℝ) else 0) =
              ∑ m ∈ (A1Nat.image f).erase 0, (wNN m : ℝ) := by
          rw [← Finset.sum_subset hsub hzero_out]
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          rcases Finset.mem_image.mp (Finset.mem_erase.mp hm).2 with ⟨a, ha, rfl⟩
          have hmemA : ⌊x⌋ - 2 * f a ∈ AInt := by
            have : ⌊x⌋ - 2 * f a = 2 * (a : ℤ) := by dsimp [f]; omega
            rw [this]
            exact (even_mem_AInt_iff (a : ℤ)).mpr ⟨a, ha, rfl⟩
          rw [if_pos hmemA]
        rw [hsum1]
        have h0_iff : ⌊x⌋ ∈ AInt ↔ (0 : ℤ) ∈ A1Nat.image f := by
          rw [hfl, even_mem_AInt_iff q, Finset.mem_image]
          constructor
          · rintro ⟨a, ha, hqa⟩; exact ⟨a, ha, by dsimp [f]; omega⟩
          · rintro ⟨a, ha, hfa⟩; exact ⟨a, ha, by dsimp [f] at hfa; omega⟩
        by_cases h0 : (0 : ℤ) ∈ A1Nat.image f
        · rw [if_pos (h0_iff.mpr h0), add_comm,
            Finset.add_sum_erase (A1Nat.image f) (fun m ↦ (wNN m : ℝ)) h0,
            Finset.sum_image (fun a _ b _ h ↦ hfinj h)]
        · rw [if_neg (mt h0_iff.mp h0), add_zero, Finset.erase_eq_of_notMem h0,
            Finset.sum_image (fun a _ b _ h ↦ hfinj h)]
      rw [hsum_full]
      have hcast : ∑ a ∈ A1Nat, (wNN (q - (a : ℤ)) : ℝ) =
          ((∑ a ∈ A1Nat, wVal (q - (a : ℤ)) : ℕ) : ℝ) / 240 := by
        simp only [wNN, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_ofNat,
          Finset.sum_div, Nat.cast_sum]
      rw [hcast, sum_A1_wVal q]
      norm_num
    · -- Odd case: ⌊x⌋ = 2 * q + 1
      have hfl : ⌊x⌋ = 2 * q + 1 := hq
      have hsum_full :
          (∑ m ∈ (Finset.Icc lo hi).erase 0, if ⌊x⌋ - 2 * m ∈ AInt then (wNN m : ℝ) else 0) +
            (if ⌊x⌋ ∈ AInt then (wNN 0 : ℝ) else 0) =
          ∑ a ∈ A2Nat, (wNN ((q - 900) - (a : ℤ)) : ℝ) := by
        let f : ℕ → ℤ := fun a ↦ (q - 900) - (a : ℤ)
        have hfinj : Function.Injective f := fun a b h ↦ by dsimp [f] at h; omega
        have hsub : (A2Nat.image f).erase 0 ⊆ (Finset.Icc lo hi).erase 0 := by
          intro m hm
          rcases Finset.mem_erase.mp hm with ⟨hm0, hmIm⟩
          rcases Finset.mem_image.mp hmIm with ⟨a, ha, rfl⟩
          refine Finset.mem_erase.mpr ⟨hm0, Finset.mem_Icc.mpr ⟨?_, ?_⟩⟩
          · have ha_le : a ≤ 876 := by
              have : 2 * a + 1801 ∈ ANat := by
                rw [ANat, List.mem_toFinset, AList, List.mem_append]
                right; exact List.mem_map.mpr ⟨a, List.mem_toFinset.mp ha, rfl⟩
              have := ANat_le_3553 (2 * a + 1801) this
              omega
            dsimp [lo, f]; omega
          · dsimp [hi, f]; omega
        have hzero_out : ∀ m ∈ (Finset.Icc lo hi).erase 0,
            m ∉ (A2Nat.image f).erase 0 →
              (if ⌊x⌋ - 2 * m ∈ AInt then (wNN m : ℝ) else 0) = 0 := by
          intro m hm hnot
          have hm0 : m ≠ 0 := (Finset.mem_erase.mp hm).1
          rw [if_neg]
          intro hmemA
          have h2 : 2 * (q - m) + 1 ∈ AInt := by
            have : 2 * (q - m) + 1 = ⌊x⌋ - 2 * m := by omega
            rwa [this]
          rcases (odd_mem_AInt_iff (q - m)).mp h2 with ⟨a, ha, heq⟩
          exact hnot (Finset.mem_erase.mpr ⟨hm0, Finset.mem_image.mpr ⟨a, ha, by dsimp [f]; omega⟩⟩)
        have hsum1 :
            ∑ m ∈ (Finset.Icc lo hi).erase 0, (if ⌊x⌋ - 2 * m ∈ AInt then (wNN m : ℝ) else 0) =
              ∑ m ∈ (A2Nat.image f).erase 0, (wNN m : ℝ) := by
          rw [← Finset.sum_subset hsub hzero_out]
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          rcases Finset.mem_image.mp (Finset.mem_erase.mp hm).2 with ⟨a, ha, rfl⟩
          have hmemA : ⌊x⌋ - 2 * f a ∈ AInt := by
            have : ⌊x⌋ - 2 * f a = 2 * ((a : ℤ) + 900) + 1 := by dsimp [f]; omega
            rw [this]
            exact (odd_mem_AInt_iff ((a : ℤ) + 900)).mpr ⟨a, ha, by omega⟩
          rw [if_pos hmemA]
        rw [hsum1]
        have h0_iff : ⌊x⌋ ∈ AInt ↔ (0 : ℤ) ∈ A2Nat.image f := by
          rw [hfl, odd_mem_AInt_iff q, Finset.mem_image]
          constructor
          · rintro ⟨a, ha, hqa⟩; exact ⟨a, ha, by dsimp [f]; omega⟩
          · rintro ⟨a, ha, hfa⟩; exact ⟨a, ha, by dsimp [f] at hfa; omega⟩
        by_cases h0 : (0 : ℤ) ∈ A2Nat.image f
        · rw [if_pos (h0_iff.mpr h0), add_comm,
            Finset.add_sum_erase (A2Nat.image f) (fun m ↦ (wNN m : ℝ)) h0,
            Finset.sum_image (fun a _ b _ h ↦ hfinj h)]
        · rw [if_neg (mt h0_iff.mp h0), add_zero, Finset.erase_eq_of_notMem h0,
            Finset.sum_image (fun a _ b _ h ↦ hfinj h)]
      rw [hsum_full]
      have hcast : ∑ a ∈ A2Nat, (wNN ((q - 900) - (a : ℤ)) : ℝ) =
          ((∑ a ∈ A2Nat, wVal ((q - 900) - (a : ℤ)) : ℕ) : ℝ) / 240 := by
        simp only [wNN, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_ofNat,
          Finset.sum_div, Nat.cast_sum]
      rw [hcast, sum_A2_wVal (q - 900)]
      norm_num
  -- Conclude using wNN 0 = 1 and mem_Omega_iff_floor:
  have hw0 : (wNN 0 : ℝ) = 1 := by rw [wNN_zero]; norm_num
  by_cases hflA : ⌊x⌋ ∈ AInt
  · have hxOm : x ∈ Omega := (mem_Omega_iff_floor hx).mpr hflA
    have hxC : x ∉ Omegaᶜ := not_not.mpr hxOm
    rw [Set.indicator_of_notMem hxC]
    rw [if_pos hflA, hw0] at htotal
    linarith
  · have hxOm : x ∉ Omega := fun h ↦ hflA ((mem_Omega_iff_floor hx).mp h)
    have hxC : x ∈ Omegaᶜ := hxOm
    rw [Set.indicator_of_mem hxC]
    rw [if_neg hflA] at htotal
    linarith

/-- **Theorem 1(2):** `nu` is a weak tiling measure for `Omega`. -/
theorem Omega_isWeakTilingMeasure : IsWeakTilingMeasure Omega nu := by
  refine ⟨Omega_isBounded, Omega_measurableSet, nu_isLocallyFinite, ?_⟩
  have hnull : volume (Set.range ((↑) : ℤ → ℝ)) = 0 :=
    (Set.countable_range _).measure_zero volume
  filter_upwards [compl_mem_ae_iff.mpr hnull] with x hx
  exact conv_nu_at_nonint hx

end WeakTiling.Counterexample
