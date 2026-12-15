import Solution.NonTiling
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

open Polynomial Complex

namespace WeakTiling.Counterexample

/-! ### Corollary 2: Explicit counterexample on `ℤ / 1800 ℤ` to KLMS25 Problems 1.1 and 1.2 -/

/-- The 60-element subset `A₀ = A mod 1800 = 2 A₁ ∪ (2 A₂ + 1) ⊂ {0, ..., 1753}` as a list. -/
def A0List : List ℕ :=
  A1List.map (fun x ↦ 2 * x) ++ A2List.map (fun y ↦ 2 * y + 1)

/-- `A₀` as a `Finset ℕ`. -/
def A0Nat : Finset ℕ := A0List.toFinset

/-- `A₀` embedded in `ZMod 1800`. -/
def A0ZMod : Finset (ZMod 1800) := A0Nat.image (fun n : ℕ ↦ (n : ZMod 1800))

/-- The nonnegative rational weak complement `W : ZMod 1800 → ℝ` (`W(2m) = w(m)`, `W(2m+1) = 0`). -/
noncomputable def WZMod (x : ZMod 1800) : ℝ :=
  if x.val % 2 = 0 then (wVal (x.val / 2 : ℤ) : ℝ) / 240 else 0

/-- Mask polynomial `A₀(X) = ∑_{a ∈ A₀} X^a ∈ ℤ[X]`. -/
noncomputable def A0Poly : Polynomial ℤ :=
  ∑ a ∈ A0Nat, (Polynomial.X : Polynomial ℤ) ^ a

lemma A0Nat_card : A0Nat.card = 60 := by decide
lemma zero_mem_A0Nat : (0 : ℕ) ∈ A0Nat := by decide
lemma max_mem_A0Nat : (1753 : ℕ) ∈ A0Nat := by decide
lemma A0Nat_le_1753 : ∀ a ∈ A0Nat, a ≤ 1753 := by decide

lemma A0Nat_lt_1800 : ∀ a ∈ A0Nat, a < 1800 := fun a ha ↦
  lt_of_le_of_lt (A0Nat_le_1753 a ha) (by norm_num)

lemma A0ZMod_card : A0ZMod.card = 60 := by
  rw [A0ZMod, Finset.card_image_of_injOn]
  · exact A0Nat_card
  · intro a ha b hb hab
    have ha' : a < 1800 := A0Nat_lt_1800 a ha
    have hb' : b < 1800 := A0Nat_lt_1800 b hb
    have hval := congrArg ZMod.val hab
    rw [ZMod.val_natCast_of_lt ha', ZMod.val_natCast_of_lt hb'] at hval
    exact hval

lemma WZMod_nonneg (x : ZMod 1800) : 0 ≤ WZMod x := by
  unfold WZMod
  split_ifs
  · positivity
  · exact le_rfl

lemma WZMod_zero : WZMod 0 = 1 := by
  unfold WZMod
  have h0 : (0 : ZMod 1800).val = 0 := ZMod.val_zero
  rw [h0]
  norm_num [wVal_zero]

lemma wVal_mod_900 (m : ℤ) : wVal (m % 900) = wVal m := by
  unfold wVal
  have h2 : vp 2 (m % 900) = vp 2 m := by
    rw [vp_mod_sq 2 (m % 900), vp_mod_sq 2 m]
    have : (m % 900) % 4 = m % 4 := Int.emod_emod_of_dvd m ⟨225, by norm_num⟩
    change vp 2 ((m % 900) % 4) = vp 2 (m % 4)
    rw [this]
  have h3 : vp 3 (m % 900) = vp 3 m := by
    rw [vp_mod_sq 3 (m % 900), vp_mod_sq 3 m]
    have : (m % 900) % 9 = m % 9 := Int.emod_emod_of_dvd m ⟨100, by norm_num⟩
    change vp 3 ((m % 900) % 9) = vp 3 (m % 9)
    rw [this]
  have h5 : vp 5 (m % 900) = vp 5 m := by
    rw [vp_mod_sq 5 (m % 900), vp_mod_sq 5 m]
    have : (m % 900) % 25 = m % 25 := Int.emod_emod_of_dvd m ⟨36, by norm_num⟩
    change vp 5 ((m % 900) % 25) = vp 5 (m % 25)
    rw [this]
  rw [h2, h3, h5]

/-- **Corollary 2(1a):** `A₀` and `W` satisfy the weak tiling convolution `1_{A₀} * W = 1` on `ZMod 1800`. -/
theorem corollary2_weak_tiling (x : ZMod 1800) :
    ∑ a ∈ A0ZMod, WZMod (x - a) = 1 := by
  have hinj : Set.InjOn (fun n : ℕ ↦ (n : ZMod 1800)) (A0Nat : Set ℕ) := by
    intro a ha b hb hab
    have hval := congrArg ZMod.val hab
    rw [ZMod.val_natCast_of_lt (A0Nat_lt_1800 a ha),
      ZMod.val_natCast_of_lt (A0Nat_lt_1800 b hb)] at hval
    exact hval
  rw [A0ZMod, Finset.sum_image (fun a ha b hb h ↦ hinj ha hb h)]
  have hdisj : Disjoint (A1Nat.image (fun n ↦ 2 * n)) (A2Nat.image (fun n ↦ 2 * n + 1)) := by
    rw [Finset.disjoint_left]
    intro k h1 h2
    rcases Finset.mem_image.mp h1 with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨b, _, h⟩
    omega
  have hA0_split : A0Nat = A1Nat.image (fun n ↦ 2 * n) ∪ A2Nat.image (fun n ↦ 2 * n + 1) := by
    ext k
    simp only [A0Nat, A0List, A1Nat, A2Nat, List.mem_toFinset, List.mem_append, List.mem_map,
      Finset.mem_union, Finset.mem_image]
  rw [hA0_split, Finset.sum_union hdisj,
    Finset.sum_image (fun a _ b _ h ↦ by omega),
    Finset.sum_image (fun a _ b _ h ↦ by omega)]
  have hval_sub : ∀ n : ℕ, n < 1800 →
      ((x - (n : ZMod 1800)).val : ℤ) = ((x.val : ℤ) - (n : ℤ)) % 1800 := by
    intro n hn
    have hlt : x.val < 1800 := ZMod.val_lt x
    have h1 : (x - (n : ZMod 1800)).val = (x.val + (1800 - n)) % 1800 := by
      have : x - (n : ZMod 1800) = ((x.val + (1800 - n) : ℕ) : ZMod 1800) := by
        push_cast
        have h1800 : ((1800 : ℕ) : ZMod 1800) = 0 := by decide
        rw [ZMod.natCast_zmod_val, Nat.cast_sub (le_of_lt hn), h1800, zero_sub]
        ring
      rw [this, ZMod.val_natCast]
    rw [h1]
    have hcast : (((x.val + (1800 - n)) % 1800 : ℕ) : ℤ) =
        (((x.val : ℤ) - (n : ℤ)) + 1800 * 1) % 1800 := by
      have : ((x.val + (1800 - n) : ℕ) : ℤ) = ((x.val : ℤ) - (n : ℤ)) + 1800 * 1 := by omega
      rw [← this]
      exact_mod_cast (Int.natCast_emod (x.val + (1800 - n)) 1800).symm
    rw [hcast, Int.add_mul_emod_self_left]
  have hA1_lt : ∀ a ∈ A1Nat, 2 * a < 1800 := by decide
  have hA2_lt : ∀ a ∈ A2Nat, 2 * a + 1 < 1800 := by decide
  by_cases hx : x.val % 2 = 0
  · -- x is even: odd terms vanish, even terms sum to 1 via Lemma 1 for A1
    have hodd_zero : ∑ a ∈ A2Nat, WZMod (x - ((2 * a + 1 : ℕ) : ZMod 1800)) = 0 := by
      refine Finset.sum_eq_zero fun a ha ↦ ?_
      unfold WZMod
      rw [if_neg]
      have hv := hval_sub (2 * a + 1) (hA2_lt a ha)
      omega
    rw [hodd_zero, add_zero]
    have heven : ∑ a ∈ A1Nat, WZMod (x - ((2 * a : ℕ) : ZMod 1800)) =
        ((∑ a ∈ A1Nat, wVal ((x.val / 2 : ℤ) - (a : ℤ)) : ℕ) : ℝ) / 240 := by
      rw [Nat.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      unfold WZMod
      have hv := hval_sub (2 * a) (hA1_lt a ha)
      have hpar : (x - ((2 * a : ℕ) : ZMod 1800)).val % 2 = 0 := by omega
      rw [if_pos hpar]
      congr 1
      have hhalf : (((x - ((2 * a : ℕ) : ZMod 1800)).val / 2 : ℕ) : ℤ) =
          (((x.val / 2 : ℤ) - (a : ℤ)) % 900) := by omega
      have hhalf' : ((x - ((2 * a : ℕ) : ZMod 1800)).val : ℤ) / 2 =
          (((x.val / 2 : ℤ) - (a : ℤ)) % 900) := by omega
      rw [hhalf', wVal_mod_900]
    rw [heven, sum_A1_wVal]
    norm_num
  · -- x is odd: even terms vanish, odd terms sum to 1 via Lemma 1 for A2
    have heven_zero : ∑ a ∈ A1Nat, WZMod (x - ((2 * a : ℕ) : ZMod 1800)) = 0 := by
      refine Finset.sum_eq_zero fun a ha ↦ ?_
      unfold WZMod
      rw [if_neg]
      have hv := hval_sub (2 * a) (hA1_lt a ha)
      omega
    rw [heven_zero, zero_add]
    have hodd : ∑ a ∈ A2Nat, WZMod (x - ((2 * a + 1 : ℕ) : ZMod 1800)) =
        ((∑ a ∈ A2Nat, wVal ((x.val / 2 : ℤ) - (a : ℤ)) : ℕ) : ℝ) / 240 := by
      rw [Nat.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      unfold WZMod
      have hv := hval_sub (2 * a + 1) (hA2_lt a ha)
      have hpar : (x - ((2 * a + 1 : ℕ) : ZMod 1800)).val % 2 = 0 := by omega
      rw [if_pos hpar]
      congr 1
      have hhalf' : ((x - ((2 * a + 1 : ℕ) : ZMod 1800)).val : ℤ) / 2 =
          (((x.val / 2 : ℤ) - (a : ℤ)) % 900) := by omega
      rw [hhalf', wVal_mod_900]
    rw [hodd, sum_A2_wVal]
    norm_num

/-! ### Exact Positive Definiteness `Ŵ(ξ) ≥ 0` via the 12-Term Subgroup-Indicator Expansion -/

/-- The 27 positive divisors of `900`. -/
def divs900 : Finset ℕ :=
  {1, 2, 3, 4, 5, 6, 9, 10, 12, 15, 18, 20, 25, 30, 36, 45, 50, 60, 75, 90, 100, 150, 180, 225,
    300, 450, 900}

lemma dvd_900_of_mem_divs900 : ∀ d ∈ divs900, d ∣ 900 := by decide

lemma gcd_mul_of_coprime {d a b : ℕ} (hab : Nat.Coprime a b) :
    Nat.gcd d (a * b) = Nat.gcd d a * Nat.gcd d b := by
  have h1 : Nat.Coprime (Nat.gcd d a) (Nat.gcd d b) :=
    (hab.coprime_dvd_left (Nat.gcd_dvd_right d a)).coprime_dvd_right (Nat.gcd_dvd_right d b)
  refine Nat.dvd_antisymm ?_ (Nat.dvd_gcd
    (h1.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left d a) (Nat.gcd_dvd_left d b))
    (mul_dvd_mul (Nat.gcd_dvd_right d a) (Nat.gcd_dvd_right d b)))
  have hda : Nat.gcd d (a * b) ∣ a * Nat.gcd d b := by
    rw [← Nat.gcd_mul_left]
    exact Nat.dvd_gcd (dvd_mul_of_dvd_right (Nat.gcd_dvd_left d (a * b)) a)
      (Nat.gcd_dvd_right d (a * b))
  have hdd : Nat.gcd d (a * b) ∣ d * Nat.gcd d b :=
    dvd_mul_of_dvd_left (Nat.gcd_dvd_left d (a * b)) _
  have := Nat.dvd_gcd hdd hda
  rwa [Nat.gcd_mul_right] at this

lemma mem_divs900_of_dvd_900 {d : ℕ} (hd : d ∣ 900) : d ∈ divs900 := by
  have h4 : Nat.gcd d 4 ∈ ({1, 2, 4} : Finset ℕ) := by
    have hle : Nat.gcd d 4 ≤ 4 := Nat.le_of_dvd (by norm_num) (Nat.gcd_dvd_right d 4)
    have hd4 : Nat.gcd d 4 ∣ 4 := Nat.gcd_dvd_right d 4
    interval_cases h : Nat.gcd d 4 <;> simp_all
  have h9 : Nat.gcd d 9 ∈ ({1, 3, 9} : Finset ℕ) := by
    have hle : Nat.gcd d 9 ≤ 9 := Nat.le_of_dvd (by norm_num) (Nat.gcd_dvd_right d 9)
    have hd9 : Nat.gcd d 9 ∣ 9 := Nat.gcd_dvd_right d 9
    interval_cases h : Nat.gcd d 9 <;> simp_all
  have h25 : Nat.gcd d 25 ∈ ({1, 5, 25} : Finset ℕ) := by
    have hle : Nat.gcd d 25 ≤ 25 := Nat.le_of_dvd (by norm_num) (Nat.gcd_dvd_right d 25)
    have hd25 : Nat.gcd d 25 ∣ 25 := Nat.gcd_dvd_right d 25
    interval_cases h : Nat.gcd d 25 <;> simp_all
  have hprod : Nat.gcd d 4 * Nat.gcd d 9 * Nat.gcd d 25 = d := by
    have h1 : Nat.gcd d (4 * 9) = Nat.gcd d 4 * Nat.gcd d 9 :=
      gcd_mul_of_coprime (by decide : Nat.Coprime 4 9)
    have h2 : Nat.gcd d (4 * 9 * 25) = Nat.gcd d (4 * 9) * Nat.gcd d 25 :=
      gcd_mul_of_coprime (by decide : Nat.Coprime (4 * 9) 25)
    have h3 : Nat.gcd d 900 = d := Nat.gcd_eq_left hd
    have h900 : 4 * 9 * 25 = 900 := by norm_num
    rw [← h1, ← h2, h900, h3]
  rw [← hprod]
  have hmem : ∀ a ∈ ({1, 2, 4} : Finset ℕ), ∀ b ∈ ({1, 3, 9} : Finset ℕ),
      ∀ c ∈ ({1, 5, 25} : Finset ℕ), a * b * c ∈ divs900 := by decide
  exact hmem _ h4 _ h9 _ h25

/-- The scaled Fourier coefficients `8 * ŵ_d ∈ ℕ` for `d ∣ 900` (nonzero on 11 divisors). -/
def wHat8 (d : ℕ) : ℕ :=
  match d with
  | 1 => 240
  | 10 => 40
  | 15 => 60
  | 18 => 8
  | 30 => 40
  | 90 => 8
  | 100 => 10
  | 225 => 9
  | 300 => 10
  | 450 => 9
  | 900 => 10
  | _ => 0

/-- The 12 nonzero integer subgroup-indicator coefficients `8 * α_d ∈ ℤ` for `d ∣ 900`. -/
def alpha8 (d : ℕ) : ℤ :=
  match d with
  | 1 => 300
  | 3 => -20
  | 5 => -60
  | 6 => -40
  | 15 => 28
  | 30 => 41
  | 45 => -8
  | 90 => 9
  | 150 => -9
  | 180 => -10
  | 450 => -1
  | 900 => 10
  | _ => 0

lemma alpha8_freq_sum : ∀ q ∈ divs900,
    (∑ d ∈ divs900, if q ∣ d then alpha8 d else 0) = (wHat8 q : ℤ) := by decide

lemma alpha8_space_sum : ∀ g ∈ divs900,
    (∑ d ∈ divs900, if d ∣ g then alpha8 d * (d : ℤ) else 0) = 30 * (wVal (g : ℤ) : ℤ) := by
  decide

/-- Elementary finite geometric sum of roots of unity:
    `∑_{k=0}^{n-1} exp(2π i r k / n) = n` if `n ∣ r` and `0` otherwise. -/
lemma sum_exp_root_unity (n : ℕ) (hn : 0 < n) (r : ℤ) :
    (∑ k ∈ Finset.range n,
        Complex.exp (2 * Real.pi * Complex.I * ((r * (k : ℤ) : ℤ) : ℂ) / (n : ℂ))) =
      if (n : ℤ) ∣ r then (n : ℂ) else 0 := by
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) / (n : ℂ))
  have hpow : ∀ k : ℕ,
      Complex.exp (2 * Real.pi * Complex.I * ((r * (k : ℤ) : ℤ) : ℂ) / (n : ℂ)) = ζ ^ k := by
    intro k
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  simp_rw [hpow]
  by_cases hdvd : (n : ℤ) ∣ r
  · rw [if_pos hdvd]
    rcases hdvd with ⟨q, rfl⟩
    have hζ1 : ζ = 1 := by
      dsimp [ζ]
      have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hn)
      have harg : 2 * Real.pi * Complex.I * (((n : ℤ) * q : ℤ) : ℂ) / (n : ℂ) =
          (q : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; field_simp [hn0]
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    simp [hζ1]
  · rw [if_neg hdvd]
    have hζne1 : ζ ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨q, hq⟩
      have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hn)
      have hpi0 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have heqC : (r : ℂ) = ((n : ℤ) * q : ℤ) := by
        have hmul := congrArg (fun z ↦ z * (n : ℂ)) hq
        rw [div_mul_cancel₀ _ hn0] at hmul
        have hmul2 : (2 * Real.pi * Complex.I : ℂ) * (r : ℂ) =
            (2 * Real.pi * Complex.I : ℂ) * ((q : ℂ) * (n : ℂ)) := by
          linear_combination hmul
        have hcancel := mul_left_cancel₀ hpi0 hmul2
        rw [hcancel]; push_cast; ring
      have heqZ : r = (n : ℤ) * q := by exact_mod_cast heqC
      exact hdvd ⟨q, heqZ⟩
    have hζn : ζ ^ n = 1 := by
      rw [← Complex.exp_nat_mul]
      have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hn)
      have harg : (n : ℂ) * (2 * Real.pi * Complex.I * (r : ℂ) / (n : ℂ)) =
          (r : ℂ) * (2 * Real.pi * Complex.I) := by
        field_simp [hn0]
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    have hgeom := geom_sum_mul ζ n
    rw [hζn, sub_self] at hgeom
    exact mul_eq_zero.mp hgeom |>.resolve_right (sub_ne_zero.mpr hζne1)

lemma wVal_eq_wVal_gcd (m : ℕ) : wVal (m : ℤ) = wVal (Nat.gcd m 900 : ℤ) := by
  have hvp : ∀ p : ℕ, p * p ∣ 900 → vp p (m : ℤ) = vp p (Nat.gcd m 900 : ℤ) := by
    intro p hp2
    have hp1 : p ∣ 900 := dvd_trans (dvd_mul_right p p) hp2
    have h2 : ((p * p : ℕ) : ℤ) ∣ (m : ℤ) ↔ ((p * p : ℕ) : ℤ) ∣ (Nat.gcd m 900 : ℤ) := by
      norm_cast
      exact ⟨fun h ↦ Nat.dvd_gcd h hp2, fun h ↦ dvd_trans h (Nat.gcd_dvd_left m 900)⟩
    have h1 : (p : ℤ) ∣ (m : ℤ) ↔ (p : ℤ) ∣ (Nat.gcd m 900 : ℤ) := by
      norm_cast
      exact ⟨fun h ↦ Nat.dvd_gcd h hp1, fun h ↦ dvd_trans h (Nat.gcd_dvd_left m 900)⟩
    unfold vp
    have h2' : ((m : ℤ) % ((p * p : ℕ) : ℤ) = 0) ↔ ((Nat.gcd m 900 : ℤ) % ((p * p : ℕ) : ℤ) = 0) := by
      rw [← Int.dvd_iff_emod_eq_zero, ← Int.dvd_iff_emod_eq_zero]
      exact h2
    have h1' : ((m : ℤ) % (p : ℤ) = 0) ↔ ((Nat.gcd m 900 : ℤ) % (p : ℤ) = 0) := by
      rw [← Int.dvd_iff_emod_eq_zero, ← Int.dvd_iff_emod_eq_zero]
      exact h1
    simp only [h2', h1']
  unfold wVal
  rw [hvp 2 (by decide), hvp 3 (by decide), hvp 5 (by decide)]

/-- Exact DFT of `W` on `ZMod 1800` at every frequency `ξ : ZMod 1800`. -/
theorem WZMod_dft_exact (ξ : ZMod 1800) :
    (∑ x : ZMod 1800,
        (WZMod x : ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I * ((x.val * ξ.val : ℕ) : ℂ) / 1800)) =
      ((wHat8 (900 / Nat.gcd (ξ.val % 900) 900) : ℝ) / 8 : ℂ) := by
  let ξ900 : ℕ := ξ.val % 900
  have hξ900_lt : ξ900 < 900 := Nat.mod_lt _ (by norm_num)
  -- Step 1: Collapse sum over ZMod 1800 to m ∈ Finset.range 900 (only even x = 2m contribute)
  have hcollapse :
      (∑ x : ZMod 1800,
          (WZMod x : ℂ) *
            Complex.exp (-2 * Real.pi * Complex.I * ((x.val * ξ.val : ℕ) : ℂ) / 1800)) =
        (∑ m ∈ Finset.range 900,
          ((wVal (m : ℤ) : ℂ) / 240) *
            Complex.exp (-2 * Real.pi * Complex.I * ((m * ξ900 : ℕ) : ℂ) / 900)) := by
    have hrange :
        (∑ x : ZMod 1800,
            (WZMod x : ℂ) *
              Complex.exp (-2 * Real.pi * Complex.I * ((x.val * ξ.val : ℕ) : ℂ) / 1800)) =
          ∑ n ∈ Finset.range 1800,
            (WZMod (n : ZMod 1800) : ℂ) *
              Complex.exp (-2 * Real.pi * Complex.I * ((n * ξ.val : ℕ) : ℂ) / 1800) := by
      refine Finset.sum_bij (fun x _ ↦ x.val)
        (fun x _ ↦ Finset.mem_range.mpr (ZMod.val_lt x))
        (fun x₁ _ x₂ _ h ↦ ZMod.val_injective 1800 h)
        (fun n hn ↦ ⟨(n : ZMod 1800), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hn)⟩)
        (fun x _ ↦ by rw [ZMod.natCast_zmod_val])
    rw [hrange]
    have h1800_split : Finset.range 1800 =
        (Finset.range 900).image (fun m ↦ 2 * m) ∪ (Finset.range 900).image (fun m ↦ 2 * m + 1) := by
      ext n
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_image]
      constructor
      · intro hn
        by_cases hp : n % 2 = 0
        · left; exact ⟨n / 2, by omega, by omega⟩
        · right; exact ⟨n / 2, by omega, by omega⟩
      · rintro (⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩) <;> omega
    have hdisj : Disjoint ((Finset.range 900).image (fun m ↦ 2 * m))
        ((Finset.range 900).image (fun m ↦ 2 * m + 1)) := by
      rw [Finset.disjoint_left]
      intro n h1 h2
      rcases Finset.mem_image.mp h1 with ⟨a, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨b, _, h⟩
      omega
    rw [h1800_split, Finset.sum_union hdisj,
      Finset.sum_image (fun a _ b _ h ↦ by omega),
      Finset.sum_image (fun a _ b _ h ↦ by omega)]
    have hodd0 : ∑ m ∈ Finset.range 900,
        (WZMod ((2 * m + 1 : ℕ) : ZMod 1800) : ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I * (((2 * m + 1) * ξ.val : ℕ) : ℂ) / 1800) = 0 := by
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      have hlt : 2 * m + 1 < 1800 := by have := Finset.mem_range.mp hm; omega
      have hw0 : WZMod ((2 * m + 1 : ℕ) : ZMod 1800) = 0 := by
        unfold WZMod
        rw [ZMod.val_natCast_of_lt hlt, if_neg (by omega)]
      rw [hw0]
      simp
    rw [hodd0, add_zero]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hlt : 2 * m < 1800 := by have := Finset.mem_range.mp hm; omega
    have hw : WZMod ((2 * m : ℕ) : ZMod 1800) = (wVal (m : ℤ) : ℝ) / 240 := by
      unfold WZMod
      rw [ZMod.val_natCast_of_lt hlt, if_pos (by omega)]
      have : ((2 * m : ℕ) : ℤ) / 2 = (m : ℤ) := by omega
      rw [this]
    have hexp :
        Complex.exp (-2 * Real.pi * Complex.I * (((2 * m) * ξ.val : ℕ) : ℂ) / 1800) =
        Complex.exp (-2 * Real.pi * Complex.I * ((m * ξ900 : ℕ) : ℂ) / 900) := by
      let q : ℕ := ξ.val / 900
      have hdiv : ξ.val = ξ900 + 900 * q := (Nat.mod_add_div ξ.val 900).symm
      have harg :
          -2 * Real.pi * Complex.I * (((2 * m) * ξ.val : ℕ) : ℂ) / 1800 =
          -2 * Real.pi * Complex.I * ((m * ξ900 : ℕ) : ℂ) / 900 +
            ((-(m * q : ℕ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        conv_lhs => rw [hdiv]
        push_cast
        ring
      rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hw, hexp]
    push_cast
    rfl
  rw [hcollapse]
  -- Step 2: Expand 30 * wVal m = ∑_{d | 900} alpha8 d * ∑_{k < d} exp(2π i m (900/d) k / 900)
  have hw_expand : ∀ m ∈ Finset.range 900,
      30 * (wVal (m : ℤ) : ℂ) =
        ∑ d ∈ divs900, (alpha8 d : ℂ) *
          ∑ k ∈ Finset.range d,
            Complex.exp (2 * Real.pi * Complex.I * (((m * ((900 / d) * k) : ℕ) : ℤ) : ℂ) / 900) := by
    intro m _
    have hgcd_mem : Nat.gcd m 900 ∈ divs900 :=
      mem_divs900_of_dvd_900 (Nat.gcd_dvd_right m 900)
    have hsp := alpha8_space_sum (Nat.gcd m 900) hgcd_mem
    have hspC : (30 * (wVal (m : ℤ) : ℂ)) =
        ∑ d ∈ divs900, if d ∣ m then (alpha8 d : ℂ) * (d : ℂ) else 0 := by
      rw [wVal_eq_wVal_gcd m]
      have hcast : (30 * (wVal (Nat.gcd m 900 : ℤ) : ℂ)) =
          ∑ d ∈ divs900, if d ∣ Nat.gcd m 900 then (alpha8 d : ℂ) * (d : ℂ) else 0 := by
        have := congrArg (Int.cast (R := ℂ)) hsp
        simpa [Int.cast_sum, apply_ite] using this.symm
      rw [hcast]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hd900 : d ∣ 900 := dvd_900_of_mem_divs900 d hd
      have hiff : d ∣ Nat.gcd m 900 ↔ d ∣ m :=
        ⟨fun h ↦ dvd_trans h (Nat.gcd_dvd_left m 900), fun h ↦ Nat.dvd_gcd h hd900⟩
      simp [hiff]
    rw [hspC]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hd900 : d ∣ 900 := dvd_900_of_mem_divs900 d hd
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd900 (by norm_num)
    have hmul_eq : d * (900 / d) = 900 := Nat.mul_div_cancel' hd900
    have hsum_k :
        (∑ k ∈ Finset.range d,
            Complex.exp (2 * Real.pi * Complex.I * (((m * ((900 / d) * k) : ℕ) : ℤ) : ℂ) / 900)) =
          if d ∣ m then (d : ℂ) else 0 := by
      have hrew : ∀ k : ℕ,
          Complex.exp (2 * Real.pi * Complex.I * (((m * ((900 / d) * k) : ℕ) : ℤ) : ℂ) / 900) =
          Complex.exp (2 * Real.pi * Complex.I * ((((m : ℤ) * (k : ℤ) : ℤ) : ℂ)) / (d : ℂ)) := by
        intro k
        apply congrArg Complex.exp
        let q : ℕ := 900 / d
        have h900C : (900 : ℂ) = (d : ℂ) * (q : ℂ) := by exact_mod_cast hmul_eq.symm
        have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hd_pos)
        have hq0 : (q : ℂ) ≠ 0 := by
          have : 0 < q := Nat.div_pos (Nat.le_of_dvd (by norm_num) hd900) hd_pos
          exact Nat.cast_ne_zero.mpr (ne_of_gt this)
        change 2 * Real.pi * Complex.I * (((m * (q * k) : ℕ) : ℤ) : ℂ) / 900 =
          2 * Real.pi * Complex.I * ((((m : ℤ) * (k : ℤ) : ℤ) : ℂ)) / (d : ℂ)
        rw [h900C]
        push_cast
        field_simp [hd0, hq0]
      simp_rw [hrew]
      rw [sum_exp_root_unity d hd_pos (m : ℤ)]
      have hiff : ((d : ℤ) ∣ (m : ℤ)) ↔ (d ∣ m) := Int.ofNat_dvd
      simp [hiff]
    rw [hsum_k]
    split_ifs <;> ring
  -- Step 3: Multiply by 7200 = 30 * 240 and swap the sums!
  have hscaled :
      7200 * (∑ m ∈ Finset.range 900,
          ((wVal (m : ℤ) : ℂ) / 240) *
            Complex.exp (-2 * Real.pi * Complex.I * ((m * ξ900 : ℕ) : ℂ) / 900)) =
        900 * (wHat8 (900 / Nat.gcd ξ900 900) : ℂ) := by
    calc
      7200 * (∑ m ∈ Finset.range 900,
          ((wVal (m : ℤ) : ℂ) / 240) *
            Complex.exp (-2 * Real.pi * Complex.I * ((m * ξ900 : ℕ) : ℂ) / 900))
        = ∑ m ∈ Finset.range 900,
            (30 * (wVal (m : ℤ) : ℂ)) *
              Complex.exp (-2 * Real.pi * Complex.I * ((m * ξ900 : ℕ) : ℂ) / 900) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ ↦ by ring
      _ = ∑ m ∈ Finset.range 900, ∑ d ∈ divs900, (alpha8 d : ℂ) *
            ∑ k ∈ Finset.range d,
              Complex.exp (2 * Real.pi * Complex.I *
                (((((900 / d) * k : ℕ) : ℤ) - (ξ900 : ℤ)) * (m : ℤ) : ℤ) / 900) := by
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          rw [hw_expand m hm, Finset.sum_mul]
          refine Finset.sum_congr rfl fun d _ ↦ ?_
          rw [mul_assoc, Finset.sum_mul]
          apply congrArg ((alpha8 d : ℂ) * ·)
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [← Complex.exp_add]
          apply congrArg Complex.exp
          push_cast
          ring
      _ = ∑ d ∈ divs900, (alpha8 d : ℂ) *
            ∑ k ∈ Finset.range d,
              ∑ m ∈ Finset.range 900,
                Complex.exp (2 * Real.pi * Complex.I *
                  (((((900 / d) * k : ℕ) : ℤ) - (ξ900 : ℤ)) * (m : ℤ) : ℤ) / 900) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun d _ ↦ ?_
          rw [← Finset.mul_sum, Finset.sum_comm]
      _ = ∑ d ∈ divs900, (alpha8 d : ℂ) *
            (if (900 / Nat.gcd ξ900 900) ∣ d then (900 : ℂ) else 0) := by
          refine Finset.sum_congr rfl fun d hd ↦ ?_
          apply congrArg ((alpha8 d : ℂ) * ·)
          have hd900 : d ∣ 900 := dvd_900_of_mem_divs900 d hd
          have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd900 (by norm_num)
          have hmul900 : (900 / d) * d = 900 := Nat.div_mul_cancel hd900
          have hq_pos : 0 < 900 / d := Nat.div_pos (Nat.le_of_dvd (by norm_num) hd900) hd_pos
          have hinner : ∀ k ∈ Finset.range d,
              (∑ m ∈ Finset.range 900,
                Complex.exp (2 * Real.pi * Complex.I *
                  (((((900 / d) * k : ℕ) : ℤ) - (ξ900 : ℤ)) * (m : ℤ) : ℤ) / 900)) =
              if (900 / d) * k = ξ900 then (900 : ℂ) else 0 := by
            intro k hk
            have hs := sum_exp_root_unity 900 (by norm_num)
              ((((900 / d) * k : ℕ) : ℤ) - (ξ900 : ℤ))
            have h900C : ((900 : ℕ) : ℂ) = (900 : ℂ) := by norm_num
            rw [h900C] at hs
            rw [hs]
            have hk_lt : k < d := Finset.mem_range.mp hk
            have hprod_lt : (900 / d) * k < 900 := by
              have : (900 / d) * k < (900 / d) * d := Nat.mul_lt_mul_of_pos_left hk_lt hq_pos
              omega
            have hiff : (((900 : ℕ) : ℤ) ∣ ((((900 / d) * k : ℕ) : ℤ) - (ξ900 : ℤ))) ↔
                (900 / d) * k = ξ900 := by
              have hprodZ : (((900 / d) * k : ℕ) : ℤ) < 900 := by exact_mod_cast hprod_lt
              have hξZ : (ξ900 : ℤ) < 900 := by exact_mod_cast hξ900_lt
              constructor
              · rintro ⟨c, hc⟩
                have hc0 : c = 0 := by omega
                omega
              · intro heq; rw [heq, sub_self]; exact dvd_zero _
            simp only [hiff]
          rw [Finset.sum_congr rfl hinner]
          -- (900 / gcd ξ900 900) ∣ d ↔ (900 / d) ∣ ξ900
          have hdiv_iff : (900 / Nat.gcd ξ900 900) ∣ d ↔ (900 / d) ∣ ξ900 := by
            have hg_dvd : Nat.gcd ξ900 900 ∣ 900 := Nat.gcd_dvd_right ξ900 900
            have hg_pos : 0 < Nat.gcd ξ900 900 := Nat.pos_of_dvd_of_pos hg_dvd (by norm_num)
            have hg_mul : (900 / Nat.gcd ξ900 900) * Nat.gcd ξ900 900 = 900 :=
              Nat.div_mul_cancel hg_dvd
            constructor
            · rintro ⟨c, hc⟩
              have h1 : (900 / d) ∣ Nat.gcd ξ900 900 := by
                refine ⟨c, ?_⟩
                have h2 : (900 / d) * c * (900 / Nat.gcd ξ900 900) =
                    Nat.gcd ξ900 900 * (900 / Nat.gcd ξ900 900) := by
                  calc
                    (900 / d) * c * (900 / Nat.gcd ξ900 900)
                      = (900 / d) * ((900 / Nat.gcd ξ900 900) * c) := by ring
                    _ = (900 / d) * d := by rw [← hc]
                    _ = 900 := hmul900
                    _ = Nat.gcd ξ900 900 * (900 / Nat.gcd ξ900 900) := by rw [mul_comm, hg_mul]
                have hq0 : 0 < 900 / Nat.gcd ξ900 900 :=
                  Nat.div_pos (Nat.le_of_dvd (by norm_num) hg_dvd) hg_pos
                exact (Nat.mul_right_cancel hq0 h2).symm
              exact dvd_trans h1 (Nat.gcd_dvd_left ξ900 900)
            · intro hqξ
              have hqg : (900 / d) ∣ Nat.gcd ξ900 900 :=
                Nat.dvd_gcd hqξ (Nat.div_dvd_of_dvd hd900)
              rcases hqg with ⟨c, hc⟩
              refine ⟨c, ?_⟩
              have h2 : (900 / d) * d = (900 / d) * ((900 / Nat.gcd ξ900 900) * c) := by
                calc
                  (900 / d) * d = 900 := hmul900
                  _ = (900 / Nat.gcd ξ900 900) * Nat.gcd ξ900 900 := hg_mul.symm
                  _ = (900 / Nat.gcd ξ900 900) * ((900 / d) * c) := by rw [hc]
                  _ = (900 / d) * ((900 / Nat.gcd ξ900 900) * c) := by ring
              exact Nat.mul_left_cancel hq_pos h2
          simp only [hdiv_iff]
          by_cases hqξ : (900 / d) ∣ ξ900
          · rw [if_pos hqξ]
            rcases hqξ with ⟨k₀, hk₀⟩
            have hk₀_lt : k₀ < d := by
              have : (900 / d) * k₀ < (900 / d) * d := by omega
              exact Nat.lt_of_mul_lt_mul_left this
            rw [Finset.sum_eq_single k₀]
            · rw [if_pos hk₀.symm]
            · intro k _ hne
              rw [if_neg]
              intro heq
              exact hne (Nat.mul_left_cancel hq_pos (heq.trans hk₀))
            · intro h; exact absurd (Finset.mem_range.mpr hk₀_lt) h
          · rw [if_neg hqξ]
            refine Finset.sum_eq_zero fun k _ ↦ ?_
            rw [if_neg]
            intro heq
            exact hqξ ⟨k, heq.symm⟩
      _ = 900 * (wHat8 (900 / Nat.gcd ξ900 900) : ℂ) := by
          have hq_mem : 900 / Nat.gcd ξ900 900 ∈ divs900 :=
            mem_divs900_of_dvd_900 (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right ξ900 900))
          have hfr := alpha8_freq_sum (900 / Nat.gcd ξ900 900) hq_mem
          have hfrC :
              (∑ d ∈ divs900, if (900 / Nat.gcd ξ900 900) ∣ d then (alpha8 d : ℂ) else 0) =
                (wHat8 (900 / Nat.gcd ξ900 900) : ℂ) := by
            have := congrArg (Int.cast (R := ℂ)) hfr
            simpa [Int.cast_sum, apply_ite] using this
          rw [← hfrC, Finset.mul_sum]
          refine Finset.sum_congr rfl fun d _ ↦ ?_
          split_ifs <;> ring
  have h7200 : (7200 : ℂ) ≠ 0 := by norm_num
  have hdiv :
      (∑ m ∈ Finset.range 900,
          ((wVal (m : ℤ) : ℂ) / 240) *
            Complex.exp (-2 * Real.pi * Complex.I * ((m * ξ900 : ℕ) : ℂ) / 900)) =
        (900 * (wHat8 (900 / Nat.gcd ξ900 900) : ℂ)) / 7200 := by
    rw [← hscaled, mul_div_cancel_left₀ _ h7200]
  rw [hdiv]
  push_cast
  ring

/-- **Corollary 2(1b):** `W` is positive definite on `ZMod 1800` (`Ŵ(ξ) ∈ ℝ≥0` for all `ξ`). -/
theorem corollary2_positive_definite (ξ : ZMod 1800) :
    ∃ r : ℝ, 0 ≤ r ∧
      (∑ x : ZMod 1800,
        (WZMod x : ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I * ((x.val * ξ.val : ℕ) : ℂ) / 1800)) = (r : ℂ) :=
  ⟨(wHat8 (900 / Nat.gcd (ξ.val % 900) 900) : ℝ) / 8, by positivity,
    by simpa using WZMod_dft_exact ξ⟩

/-! ### Corollary 2(2): Exact Failure of `(T1)` for `A₀` and `W` on `ZMod 1800` -/

/-- Prime-power residue count for `A₀`: `#{a ∈ A₀ : a ≡ j (mod d)}`. -/
def resCount0 (d j : ℕ) : ℕ := (A0Nat.filter (fun a ↦ a % d = j)).card

/-- For any prime `p` and `k ≥ 1`, `Φ_{p^k}(X) ∣ A₀(X)` in `ℚ[X]` implies equal residue counts
    along every arithmetic progression `r + t * p^{k-1} (mod p^k)`. -/
lemma resCount0_eq_of_cyclotomic_prime_pow_dvd {p k : ℕ} (hp : Nat.Prime p) (hk : 1 ≤ k)
    (hdvd : Polynomial.cyclotomic (p ^ k) ℚ ∣ A0Poly.map (algebraMap ℤ ℚ))
    (r t : ℕ) (hr : r < p ^ (k - 1)) (ht : t < p - 1) :
    resCount0 (p ^ k) (r + t * p ^ (k - 1)) = resCount0 (p ^ k) (r + (p - 1) * p ^ (k - 1)) := by
  let s : ℕ := p ^ (k - 1)
  let d : ℕ := p ^ k
  have hp_pos : 0 < p := hp.pos
  have hp_ge2 : 2 ≤ p := hp.two_le
  have hs_pos : 0 < s := by positivity
  have hd_pos : 0 < d := by positivity
  have hd_eq : d = p * s := by
    dsimp [d, s]
    have hk' : k = (k - 1) + 1 := by omega
    conv_lhs => rw [hk']
    rw [pow_succ, mul_comm]
  have hcyc : Polynomial.cyclotomic d ℚ =
      ∑ j ∈ Finset.range p, (Polynomial.X : Polynomial ℚ) ^ (j * s) := by
    have h0 := Polynomial.cyclotomic_prime_pow_eq_geom_sum (R := ℚ) (n := k - 1) hp
    have hk' : k - 1 + 1 = k := by omega
    rw [hk'] at h0
    rw [h0]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← pow_mul, mul_comm s j]
  have hcyc_dvd_Xd : Polynomial.cyclotomic d ℚ ∣ ((Polynomial.X : Polynomial ℚ) ^ d - 1) := by
    have hprod : ((Polynomial.X : Polynomial ℚ) ^ s - 1) * Polynomial.cyclotomic d ℚ =
        (Polynomial.X : Polynomial ℚ) ^ d - 1 := by
      rw [hcyc, hd_eq]
      have hgeom := geom_sum_mul ((Polynomial.X : Polynomial ℚ) ^ s) p
      have hsum_eq : ∑ j ∈ Finset.range p, (Polynomial.X : Polynomial ℚ) ^ (j * s) =
          ∑ j ∈ Finset.range p, ((Polynomial.X : Polynomial ℚ) ^ s) ^ j := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← pow_mul, mul_comm]
      rw [hsum_eq, mul_comm, hgeom, ← pow_mul, mul_comm s p]
    exact ⟨(Polynomial.X : Polynomial ℚ) ^ s - 1, by rw [mul_comm, hprod]⟩
  let G : Polynomial ℚ :=
    ∑ j ∈ Finset.range d, (resCount0 d j : ℚ) • (Polynomial.X : Polynomial ℚ) ^ j
  have hA0_mod : Polynomial.cyclotomic d ℚ ∣ (A0Poly.map (algebraMap ℤ ℚ) - G) := by
    have hG_eq : G = ∑ a ∈ A0Nat, (Polynomial.X : Polynomial ℚ) ^ (a % d) := by
      dsimp [G, resCount0]
      have hpart := Finset.sum_fiberwise_of_maps_to (s := A0Nat) (t := Finset.range d)
        (g := fun a ↦ a % d) (f := fun a ↦ (Polynomial.X : Polynomial ℚ) ^ (a % d))
        (fun a _ ↦ Finset.mem_range.mpr (Nat.mod_lt a hd_pos))
      rw [← hpart]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_congr rfl (fun a ha ↦ by rw [(Finset.mem_filter.mp ha).2])]
      rw [Finset.sum_const, nsmul_eq_mul, Polynomial.smul_eq_C_mul, Polynomial.C_eq_natCast]
    have hmap : A0Poly.map (algebraMap ℤ ℚ) = ∑ a ∈ A0Nat, (Polynomial.X : Polynomial ℚ) ^ a := by
      simp [A0Poly, Polynomial.map_sum, Polynomial.map_pow]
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
    have := dvd_sub hdvd hA0_mod
    simpa using this
  let Q : Polynomial ℚ :=
    ∑ r' ∈ Finset.range s,
      (resCount0 d (r' + (p - 1) * s) : ℚ) • (Polynomial.X : Polynomial ℚ) ^ r'
  let R : Polynomial ℚ := G - Q * Polynomial.cyclotomic d ℚ
  have hcyc_dvd_R : Polynomial.cyclotomic d ℚ ∣ R :=
    dvd_sub hcyc_dvd_G (dvd_mul_left _ _)
  have hR_coeff : ∀ n : ℕ,
      R.coeff n =
        if n < (p - 1) * s then (resCount0 d n : ℚ) - (resCount0 d (n % s + (p - 1) * s) : ℚ)
        else 0 := by
    intro n
    have hG_coeff : G.coeff n = if n < d then (resCount0 d n : ℚ) else 0 := by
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
        if n < d then (resCount0 d (n % s + (p - 1) * s) : ℚ) else 0 := by
      dsimp only [Q]
      rw [hcyc, Finset.sum_mul_sum, Polynomial.finsetSum_coeff]
      have hterm_coeff : ∀ r' ∈ Finset.range s, ∀ j ∈ Finset.range p,
          (((resCount0 d (r' + (p - 1) * s) : ℚ) • (Polynomial.X : Polynomial ℚ) ^ r') *
            (Polynomial.X : Polynomial ℚ) ^ (j * s)).coeff n =
          if n = r' + j * s then (resCount0 d (r' + (p - 1) * s) : ℚ) else 0 := by
        intro r' _ j _
        rw [smul_mul_assoc, ← pow_add, Polynomial.coeff_smul, Polynomial.coeff_X_pow, smul_eq_mul]
        split_ifs <;> simp
      have hsum_eq :
          ∑ r' ∈ Finset.range s,
            (∑ j ∈ Finset.range p,
              ((resCount0 d (r' + (p - 1) * s) : ℚ) • (Polynomial.X : Polynomial ℚ) ^ r') *
                (Polynomial.X : Polynomial ℚ) ^ (j * s)).coeff n =
          ∑ r' ∈ Finset.range s, ∑ j ∈ Finset.range p,
            if n = r' + j * s then (resCount0 d (r' + (p - 1) * s) : ℚ) else 0 := by
        refine Finset.sum_congr rfl fun r' hr' ↦ ?_
        rw [Polynomial.finsetSum_coeff]
        exact Finset.sum_congr rfl fun j hj ↦ hterm_coeff r' hr' j hj
      rw [hsum_eq]
      by_cases hn : n < d
      · rw [if_pos hn]
        have hr0 : n % s ∈ Finset.range s := Finset.mem_range.mpr (Nat.mod_lt n hs_pos)
        have hj0 : n / s ∈ Finset.range p :=
          Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hs_pos).mpr (hd_eq ▸ hn))
        rw [Finset.sum_eq_single (n % s)]
        · rw [Finset.sum_eq_single (n / s)]
          · have hdecomp : n = n % s + (n / s) * s := by
              have := (Nat.mod_add_div n s).symm
              linarith
            rw [if_pos hdecomp]
          · intro j _ hne
            rw [if_neg]
            intro heq
            have hr_lt : n % s < s := Nat.mod_lt n hs_pos
            have hdiv_eq : n / s = j := by
              rw [heq, Nat.add_mul_div_right _ _ hs_pos, Nat.div_eq_of_lt hr_lt, zero_add]
            exact hne hdiv_eq.symm
          · intro h; exact absurd hj0 h
        · intro r' hr' hne
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          rw [if_neg]
          intro heq
          have hr_lt : r' < s := Finset.mem_range.mp hr'
          have : r' = n % s := by
            rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr_lt]
          exact hne this
        · intro h; exact absurd hr0 h
      · rw [if_neg hn]
        refine Finset.sum_eq_zero fun r' hr' ↦ Finset.sum_eq_zero fun j hj ↦ ?_
        have hr_lt : r' < s := Finset.mem_range.mp hr'
        have hj_lt : j < p := Finset.mem_range.mp hj
        have hlt_d : r' + j * s < d := by
          have hj_le : j + 1 ≤ p := hj_lt
          have h1 : (j + 1) * s ≤ p * s := Nat.mul_le_mul_right s hj_le
          have h2 : j * s + s = (j + 1) * s := by ring
          omega
        rw [if_neg (by omega)]
    rw [Polynomial.coeff_sub, hG_coeff, hQcyc_coeff]
    by_cases hnp : n < (p - 1) * s
    · have hnd : n < d := by
        have hle : (p - 1) * s ≤ p * s := Nat.mul_le_mul_right s (Nat.sub_le p 1)
        omega
      rw [if_pos hnp, if_pos hnd, if_pos hnd]
    · rw [if_neg hnp]
      by_cases hnd : n < d
      · rw [if_pos hnd, if_pos hnd]
        have hdivp : n / s = p - 1 := by
          refine Nat.div_eq_of_lt_le (not_lt.mp hnp) ?_
          have h1 : (p - 1 + 1) * s = p * s := by congr 1; omega
          omega
        have hmod : n % s + (p - 1) * s = n := by
          have := Nat.mod_add_div n s
          rw [hdivp] at this
          linarith
        rw [hmod, sub_self]
      · rw [if_neg hnd, if_neg hnd, sub_self]
  have hR_zero : R = 0 := by
    by_contra hRne
    have hdegR : R.natDegree < (p - 1) * s := by
      rw [Polynomial.natDegree_lt_iff_degree_lt hRne, Polynomial.degree_lt_iff_coeff_zero]
      intro m hm
      rw [hR_coeff m, if_neg (not_lt.mpr hm)]
    have hdeg_cyc : (Polynomial.cyclotomic d ℚ).natDegree = (p - 1) * s := by
      rw [Polynomial.natDegree_cyclotomic]
      have : Nat.totient d = p ^ (k - 1) * (p - 1) := Nat.totient_prime_pow hp (by omega)
      rw [this, mul_comm]
    have hle := Polynomial.natDegree_le_of_dvd hcyc_dvd_R hRne
    omega
  have hrts_lt : r + t * s < (p - 1) * s := by
    have h1 : t + 1 ≤ p - 1 := ht
    have h2 : (t + 1) * s ≤ (p - 1) * s := Nat.mul_le_mul_right s h1
    have h3 : t * s + s = (t + 1) * s := by ring
    omega
  have hzero_coeff : R.coeff (r + t * s) = 0 := by rw [hR_zero, Polynomial.coeff_zero]
  rw [hR_coeff (r + t * s), if_pos hrts_lt, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr] at hzero_coeff
  have heqQ : (resCount0 d (r + t * s) : ℚ) = (resCount0 d (r + (p - 1) * s) : ℚ) :=
    sub_eq_zero.mp hzero_coeff
  exact_mod_cast heqQ

lemma resCount0_k1_5 : resCount0 5 0 ≠ resCount0 5 4 := by decide
lemma resCount0_k2_5 : resCount0 25 5 ≠ resCount0 25 20 := by decide
lemma resCount0_k3_5 : resCount0 125 50 ≠ resCount0 125 100 := by decide
lemma resCount0_k4_5 : resCount0 625 0 ≠ resCount0 625 500 := by decide
lemma resCount0_k5_5 : resCount0 3125 0 ≠ resCount0 3125 2500 := by decide

lemma not_cyclotomic_five_pow_dvd_A0Poly {k : ℕ} (hk : 1 ≤ k) :
    ¬ (Polynomial.cyclotomic (5 ^ k) ℚ ∣ A0Poly.map (algebraMap ℤ ℚ)) := by
  intro hdvd
  have hp5 : Nat.Prime 5 := by decide
  match k with
  | 0 => omega
  | 1 => exact resCount0_k1_5 (by simpa using resCount0_eq_of_cyclotomic_prime_pow_dvd hp5 hk hdvd 0 0 (by decide) (by decide))
  | 2 => exact resCount0_k2_5 (by simpa using resCount0_eq_of_cyclotomic_prime_pow_dvd hp5 hk hdvd 0 1 (by decide) (by decide))
  | 3 => exact resCount0_k3_5 (by simpa using resCount0_eq_of_cyclotomic_prime_pow_dvd hp5 hk hdvd 0 2 (by decide) (by decide))
  | 4 => exact resCount0_k4_5 (by simpa using resCount0_eq_of_cyclotomic_prime_pow_dvd hp5 hk hdvd 0 0 (by decide) (by decide))
  | 5 => exact resCount0_k5_5 (by simpa using resCount0_eq_of_cyclotomic_prime_pow_dvd hp5 hk hdvd 0 0 (by decide) (by decide))
  | m + 6 =>
    have heq := resCount0_eq_of_cyclotomic_prime_pow_dvd hp5 hk hdvd 0 0 (by positivity) (by decide)
    simp only [zero_add, zero_mul] at heq
    change resCount0 (5 ^ (m + 6)) 0 = resCount0 (5 ^ (m + 6)) (4 * 5 ^ (m + 6 - 1)) at heq
    have h5pow : 3125 ≤ 5 ^ (m + 5) := by
      have : 5 ^ 5 ≤ 5 ^ (m + 5) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hd_gt : 1753 < 5 ^ (m + 6) := by
      have : 5 ^ (m + 6) = 5 * 5 ^ (m + 5) := by rw [pow_succ, mul_comm]
      omega
    have h0_pos : 0 < resCount0 (5 ^ (m + 6)) 0 :=
      Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨zero_mem_A0Nat, Nat.zero_mod _⟩⟩
    have h4_zero : resCount0 (5 ^ (m + 6)) (4 * 5 ^ (m + 6 - 1)) = 0 := by
      rw [resCount0, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro a ha
      have ha_le : a ≤ 1753 := A0Nat_le_1753 a ha
      rw [Nat.mod_eq_of_lt (lt_of_le_of_lt ha_le hd_gt)]
      have hsub_eq : m + 6 - 1 = m + 5 := by omega
      rw [hsub_eq]
      omega
    omega

/-- **Corollary 2(2a):** Among prime powers dividing `1800`, `Φ_d ∣ A₀(X)` holds ONLY for `d = 2`
    (so `S_{A₀} = {2}` and `∏_{s ∈ S_{A₀}} Φ_s(1) = 2 ≠ 60 = |A₀|`, failing `(T1)`). -/
theorem corollary2_A0_prime_powers :
    Polynomial.cyclotomic 2 ℚ ∣ A0Poly.map (algebraMap ℤ ℚ) ∧
    ¬ Polynomial.cyclotomic 4 ℚ ∣ A0Poly.map (algebraMap ℤ ℚ) ∧
    ¬ Polynomial.cyclotomic 8 ℚ ∣ A0Poly.map (algebraMap ℤ ℚ) ∧
    ¬ Polynomial.cyclotomic 3 ℚ ∣ A0Poly.map (algebraMap ℤ ℚ) ∧
    ¬ Polynomial.cyclotomic 9 ℚ ∣ A0Poly.map (algebraMap ℤ ℚ) ∧
    ¬ Polynomial.cyclotomic 5 ℚ ∣ A0Poly.map (algebraMap ℤ ℚ) ∧
    ¬ Polynomial.cyclotomic 25 ℚ ∣ A0Poly.map (algebraMap ℤ ℚ) := by
  have hp2 : Nat.Prime 2 := by decide
  have hp3 : Nat.Prime 3 := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Φ_2(X) = X + 1 divides A0Poly since A0Poly.eval (-1) = 0
    have hcyc2 : Polynomial.cyclotomic 2 ℚ = Polynomial.X + 1 := Polynomial.cyclotomic_two ℚ
    rw [hcyc2]
    have hroot : (A0Poly.map (algebraMap ℤ ℚ)).eval (-1) = 0 := by
      have heval : A0Poly.eval (-1 : ℤ) = 0 := by
        have hA0_split : A0Nat = A1Nat.image (fun n ↦ 2 * n) ∪ A2Nat.image (fun n ↦ 2 * n + 1) := by
          ext k
          simp only [A0Nat, A0List, A1Nat, A2Nat, List.mem_toFinset, List.mem_append, List.mem_map,
            Finset.mem_union, Finset.mem_image]
        have hdisj : Disjoint (A1Nat.image (fun n ↦ 2 * n)) (A2Nat.image (fun n ↦ 2 * n + 1)) := by
          rw [Finset.disjoint_left]
          intro k h1 h2
          rcases Finset.mem_image.mp h1 with ⟨a, _, rfl⟩
          rcases Finset.mem_image.mp h2 with ⟨b, _, h⟩
          omega
        simp only [A0Poly, Polynomial.eval_finsetSum, Polynomial.eval_pow, Polynomial.eval_X]
        rw [hA0_split, Finset.sum_union hdisj,
          Finset.sum_image (fun a _ b _ h ↦ by omega),
          Finset.sum_image (fun a _ b _ h ↦ by omega)]
        have h1 : ∑ a ∈ A1Nat, (-1 : ℤ) ^ (2 * a) = (A1Nat.card : ℤ) := by
          have : ∀ a ∈ A1Nat, (-1 : ℤ) ^ (2 * a) = 1 := fun a _ ↦ by rw [pow_mul]; norm_num
          rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_one]
        have h2 : ∑ b ∈ A2Nat, (-1 : ℤ) ^ (2 * b + 1) = -(A2Nat.card : ℤ) := by
          have : ∀ b ∈ A2Nat, (-1 : ℤ) ^ (2 * b + 1) = -1 := fun b _ ↦ by
            rw [pow_succ, pow_mul]; norm_num
          rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_neg_one]
        rw [h1, h2, A1Nat_card, A2Nat_card]
        norm_num
      have hcast : (A0Poly.map (algebraMap ℤ ℚ)).eval (algebraMap ℤ ℚ (-1)) =
          algebraMap ℤ ℚ (A0Poly.eval (-1)) := Polynomial.eval_map_apply _ _
      rw [map_neg, map_one] at hcast
      rw [hcast, heval, map_zero]
    have hd := Polynomial.dvd_iff_isRoot.mpr hroot
    simpa [sub_neg_eq_add] using hd
  · intro h
    have := resCount0_eq_of_cyclotomic_prime_pow_dvd hp2 (k := 2) (by decide) h 1 0 (by decide) (by decide)
    exact absurd this (by decide)
  · intro h
    have := resCount0_eq_of_cyclotomic_prime_pow_dvd hp2 (k := 3) (by decide) h 0 0 (by decide) (by decide)
    exact absurd this (by decide)
  · intro h
    have := resCount0_eq_of_cyclotomic_prime_pow_dvd hp3 (k := 1) (by decide) h 0 1 (by decide) (by decide)
    exact absurd this (by decide)
  · intro h
    have := resCount0_eq_of_cyclotomic_prime_pow_dvd hp3 (k := 2) (by decide) h 0 0 (by decide) (by decide)
    exact absurd this (by decide)
  · exact not_cyclotomic_five_pow_dvd_A0Poly (k := 1) (by decide)
  · exact not_cyclotomic_five_pow_dvd_A0Poly (k := 2) (by decide)

/-- **Corollary 2(2b):** At prime-power-order frequencies `ξ = 1800 / d` (`d ∈ {2,4,8,3,9,5,25}`),
    `Ŵ(1800 / 2) = 30 ≠ 0` while `Ŵ(1800 / d) = 0` for all `d ∈ {4, 8, 3, 9, 5, 25}`
    (so `S_{P_W} = {4, 8, 3, 9, 5, 25}` with `∏ Φ_s(1) = 900 ≠ 30 = Ŵ(0)`). -/
theorem corollary2_W_prime_power_zeros :
    (∑ x : ZMod 1800, (WZMod x : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I * ((x.val * (900 : ZMod 1800).val : ℕ) : ℂ) / 1800)) = 30 ∧
    ∀ d ∈ ({4, 8, 3, 9, 5, 25} : Finset ℕ),
      (∑ x : ZMod 1800, (WZMod x : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I * ((x.val * ((1800 / d : ℕ) : ZMod 1800).val : ℕ) : ℂ) / 1800)) = 0 := by
  constructor
  · rw [WZMod_dft_exact (900 : ZMod 1800)]
    have hval : (900 : ZMod 1800).val = 900 := by decide
    rw [hval]
    norm_num [wHat8]
  · intro d hd
    rw [WZMod_dft_exact ((1800 / d : ℕ) : ZMod 1800)]
    have hzero : wHat8 (900 / Nat.gcd (((1800 / d : ℕ) : ZMod 1800).val % 900) 900) = 0 := by
      fin_cases hd <;> decide
    rw [hzero]
    norm_num

/-- **Corollary 2(3a):** `A₀` admits no translational tiling complement in `ℤ`. -/
theorem corollary2_A0_not_tiles_Z :
    ¬ ∃ T' : Set ℤ, ∀ n : ℤ, ∃! p : A0Nat × ℤ, (p.1.1 : ℤ) + p.2 = n ∧ p.2 ∈ T' := by
  rintro ⟨T', htile⟩
  -- Periodicity by Newman's pigeonhole argument (identical to Step 2 with D = 1753)
  classical
  let D : ℕ := 1753
  let S : ℤ → Finset (Fin D) :=
    fun n ↦ Finset.univ.filter (fun j : Fin D ↦ n + (j.1 : ℤ) ∈ T')
  have hfwd_elem : ∀ n : ℤ,
      (n + (D : ℤ) ∈ T') ↔ ∀ a ∈ A0Nat.erase 0, ¬ (n + ((D - a : ℕ) : ℤ) ∈ T') := by
    intro n
    constructor
    · intro hnD a ha hmem
      have haA : a ∈ A0Nat := (Finset.mem_erase.mp ha).2
      have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
      have hale : a ≤ D := A0Nat_le_1753 a haA
      rcases htile (n + (D : ℤ)) with ⟨p, _, huniq⟩
      have h1 : (⟨0, zero_mem_A0Nat⟩, n + (D : ℤ)) = p := huniq _ ⟨by simp, hnD⟩
      have h2 : (⟨a, haA⟩, n + ((D - a : ℕ) : ℤ)) = p :=
        huniq _ ⟨by dsimp [D] at hale ⊢; omega, hmem⟩
      exact ha0 (congrArg (fun q : A0Nat × ℤ ↦ q.1.1) (h2.trans h1.symm))
    · intro hnone
      rcases (htile (n + (D : ℤ))).exists with ⟨⟨⟨a, haA⟩, t⟩, hsum, htT'⟩
      by_cases ha0 : a = 0
      · subst ha0; have : t = n + (D : ℤ) := by dsimp [D] at hsum ⊢; omega
        rwa [← this]
      · exfalso
        have hale : a ≤ D := A0Nat_le_1753 a haA
        have ht_eq : t = n + ((D - a : ℕ) : ℤ) := by dsimp [D] at hale hsum ⊢; omega
        rw [ht_eq] at htT'
        exact hnone a (Finset.mem_erase.mpr ⟨ha0, haA⟩) htT'
  have hfwd : ∀ n₁ n₂ : ℤ, S n₁ = S n₂ → S (n₁ + 1) = S (n₂ + 1) := by
    intro n₁ n₂ hS
    have hmem_eq : ∀ j : Fin D, n₁ + (j.1 : ℤ) ∈ T' ↔ n₂ + (j.1 : ℤ) ∈ T' := by
      intro j; simpa [S] using Finset.ext_iff.mp hS j
    have htop : n₁ + (D : ℤ) ∈ T' ↔ n₂ + (D : ℤ) ∈ T' := by
      rw [hfwd_elem n₁, hfwd_elem n₂]
      refine forall₂_congr fun a ha ↦ not_congr ?_
      have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
      have hale : a ≤ D := A0Nat_le_1753 a (Finset.mem_erase.mp ha).2
      exact hmem_eq ⟨D - a, by dsimp [D] at hale ⊢; omega⟩
    ext j
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hj : j.1 + 1 < D
    · have h1 : n₁ + 1 + (j.1 : ℤ) = n₁ + ((⟨j.1 + 1, hj⟩ : Fin D).1 : ℤ) := by push_cast; ring
      have h2 : n₂ + 1 + (j.1 : ℤ) = n₂ + ((⟨j.1 + 1, hj⟩ : Fin D).1 : ℤ) := by push_cast; ring
      rw [h1, h2]; exact hmem_eq ⟨j.1 + 1, hj⟩
    · have h1 : n₁ + 1 + (j.1 : ℤ) = n₁ + (D : ℤ) := by omega
      have h2 : n₂ + 1 + (j.1 : ℤ) = n₂ + (D : ℤ) := by omega
      rw [h1, h2]; exact htop
  have hbwd_elem : ∀ n : ℤ,
      (n ∈ T') ↔ ∀ a ∈ A0Nat.erase D, ¬ (n + ((D - a : ℕ) : ℤ) ∈ T') := by
    intro n
    constructor
    · intro hn a ha hmem
      have haA : a ∈ A0Nat := (Finset.mem_erase.mp ha).2
      have haD : a ≠ D := (Finset.mem_erase.mp ha).1
      have hale : a ≤ D := A0Nat_le_1753 a haA
      rcases htile (n + (D : ℤ)) with ⟨p, _, huniq⟩
      have h1 : (⟨D, max_mem_A0Nat⟩, n) = p := huniq _ ⟨by dsimp [D]; omega, hn⟩
      have h2 : (⟨a, haA⟩, n + ((D - a : ℕ) : ℤ)) = p :=
        huniq _ ⟨by dsimp [D] at hale ⊢; omega, hmem⟩
      exact haD (congrArg (fun q : A0Nat × ℤ ↦ q.1.1) (h2.trans h1.symm))
    · intro hnone
      rcases (htile (n + (D : ℤ))).exists with ⟨⟨⟨a, haA⟩, t⟩, hsum, htT'⟩
      by_cases haD : a = D
      · subst haD; have : t = n := by dsimp [D] at hsum ⊢; omega
        rwa [← this]
      · exfalso
        have hale : a ≤ D := A0Nat_le_1753 a haA
        have ht_eq : t = n + ((D - a : ℕ) : ℤ) := by dsimp [D] at hale hsum ⊢; omega
        rw [ht_eq] at htT'
        exact hnone a (Finset.mem_erase.mpr ⟨haD, haA⟩) htT'
  have hbwd : ∀ n₁ n₂ : ℤ, S (n₁ + 1) = S (n₂ + 1) → S n₁ = S n₂ := by
    intro n₁ n₂ hS
    have hmem_eq : ∀ j : Fin D, n₁ + 1 + (j.1 : ℤ) ∈ T' ↔ n₂ + 1 + (j.1 : ℤ) ∈ T' := by
      intro j; simpa [S] using Finset.ext_iff.mp hS j
    have hbot : n₁ ∈ T' ↔ n₂ ∈ T' := by
      rw [hbwd_elem n₁, hbwd_elem n₂]
      refine forall₂_congr fun a ha ↦ not_congr ?_
      have haD : a ≠ D := (Finset.mem_erase.mp ha).1
      have hale : a ≤ D := A0Nat_le_1753 a (Finset.mem_erase.mp ha).2
      have hlt : D - a - 1 < D := by dsimp [D] at hale haD ⊢; omega
      have h1 : n₁ + ((D - a : ℕ) : ℤ) = n₁ + 1 + ((⟨D - a - 1, hlt⟩ : Fin D).1 : ℤ) := by
        dsimp [D] at hale haD ⊢; omega
      have h2 : n₂ + ((D - a : ℕ) : ℤ) = n₂ + 1 + ((⟨D - a - 1, hlt⟩ : Fin D).1 : ℤ) := by
        dsimp [D] at hale haD ⊢; omega
      rw [h1, h2]; exact hmem_eq ⟨D - a - 1, hlt⟩
    ext j
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hj : j.1 = 0
    · simp only [hj, Nat.cast_zero, add_zero]; exact hbot
    · have hlt : j.1 - 1 < D := by omega
      have h1 : n₁ + (j.1 : ℤ) = n₁ + 1 + ((⟨j.1 - 1, hlt⟩ : Fin D).1 : ℤ) := by dsimp; omega
      have h2 : n₂ + (j.1 : ℤ) = n₂ + 1 + ((⟨j.1 - 1, hlt⟩ : Fin D).1 : ℤ) := by dsimp; omega
      rw [h1, h2]; exact hmem_eq ⟨j.1 - 1, hlt⟩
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
      rw [this]; exact hS0
    | succ r ih =>
      have h1 : n₀ + ((r : ℤ) + 1) = (n₀ + (r : ℤ)) + 1 := by ring
      have h2 : (n₀ + (r : ℤ)) + 1 + (L : ℤ) = (n₀ + (r : ℤ) + (L : ℤ)) + 1 := by ring
      rw [h1, h2]; exact hfwd _ _ ih
    | pred r ih =>
      have h1 : (n₀ + (-(r : ℤ) - 1)) + 1 = n₀ + (-(r : ℤ)) := by ring
      have h2 : (n₀ + (-(r : ℤ) - 1) + (L : ℤ)) + 1 = n₀ + (-(r : ℤ)) + (L : ℤ) := by ring
      exact hbwd _ _ (by rw [h1, h2]; exact ih)
  have hper : ∀ m : ℤ, m ∈ T' ↔ m + (L : ℤ) ∈ T' := by
    intro m
    have hSm := hS_shift (m - n₀)
    have hm1 : n₀ + (m - n₀) = m := by ring
    rw [hm1] at hSm
    simpa [S] using Finset.ext_iff.mp hSm ⟨0, by decide⟩
  -- Step 3 + Step 4 for A0Nat
  rcases poly_congruence_of_periodic_tiling A0Nat htile hL_pos hper with ⟨B, hcard, hcong⟩
  rw [A0Nat_card] at hcard
  let e : ℕ := L.factorization 5
  have hB_pos : B.card ≠ 0 := by omega
  have hp5 : Nat.Prime 5 := by decide
  have he_eq : e = B.card.factorization 5 + 1 := by
    dsimp [e]
    rw [← hcard, Nat.factorization_mul (by decide : (60 : ℕ) ≠ 0) hB_pos, Finsupp.add_apply]
    have h60 : (60 : ℕ).factorization 5 = 1 := by
      have h1 : 5 ^ 1 ∣ 60 := by decide
      have h2 : ¬ 5 ^ 2 ∣ 60 := by decide
      have hle := (hp5.pow_dvd_iff_le_factorization (by decide)).mp h1
      have hlt : ¬ 2 ≤ (60 : ℕ).factorization 5 :=
        fun h ↦ h2 ((hp5.pow_dvd_iff_le_factorization (by decide)).mpr h)
      omega
    omega
  have h5e_not_dvd_B : ¬ (5 ^ e ∣ B.card) := by
    intro hd
    have hle := (hp5.pow_dvd_iff_le_factorization hB_pos).mp hd
    omega
  let BPoly : Polynomial ℤ := ∑ b ∈ B, (Polynomial.X : Polynomial ℤ) ^ b
  have hcongQ :
      ((Polynomial.X : Polynomial ℚ) ^ L - 1) ∣
        (A0Poly.map (algebraMap ℤ ℚ) * BPoly.map (algebraMap ℤ ℚ) -
          ∑ r ∈ Finset.range L, (Polynomial.X : Polynomial ℚ) ^ r) := by
    rcases hcong with ⟨H, hH⟩
    refine ⟨H.map (algebraMap ℤ ℚ), ?_⟩
    have := congrArg (Polynomial.map (algebraMap ℤ ℚ)) hH
    simpa [A0Poly, BPoly, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_sum,
      Polynomial.map_pow] using this
  have hcyc_dvd_B : ∀ k ∈ Finset.Icc 1 e,
      Polynomial.cyclotomic (5 ^ k) ℚ ∣ BPoly.map (algebraMap ℤ ℚ) := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hke : k ≤ e := (Finset.mem_Icc.mp hk).2
    have h5k_dvd_L : 5 ^ k ∣ L := dvd_trans (Nat.pow_dvd_pow 5 hke) (Nat.ordProj_dvd L 5)
    have hdvd_XL : Polynomial.cyclotomic (5 ^ k) ℚ ∣ ((Polynomial.X : Polynomial ℚ) ^ L - 1) := by
      rcases h5k_dvd_L with ⟨q, hq⟩
      exact dvd_trans (Polynomial.cyclotomic.dvd_X_pow_sub_one (5 ^ k) ℚ)
        (by rw [hq, pow_mul]; exact sub_one_dvd_pow_sub_one _ _)
    have hgeom : (Polynomial.X - 1) * (∑ r ∈ Finset.range L, (Polynomial.X : Polynomial ℚ) ^ r) =
        (Polynomial.X : Polynomial ℚ) ^ L - 1 := by rw [mul_comm, geom_sum_mul]
    have hirr : Irreducible (Polynomial.cyclotomic (5 ^ k) ℚ) :=
      Polynomial.cyclotomic.irreducible_rat (by positivity)
    have hprime : Prime (Polynomial.cyclotomic (5 ^ k) ℚ) := hirr.prime
    have hnot_dvd_X1 : ¬ (Polynomial.cyclotomic (5 ^ k) ℚ ∣ (Polynomial.X - 1 : Polynomial ℚ)) := by
      intro h
      have hdeg := Polynomial.natDegree_le_of_dvd h (by simpa using Polynomial.X_sub_C_ne_zero (1 : ℚ))
      have hdegX1 : (Polynomial.X - 1 : Polynomial ℚ).natDegree = 1 := by
        simpa using Polynomial.natDegree_X_sub_C (1 : ℚ)
      rw [Polynomial.natDegree_cyclotomic, hdegX1] at hdeg
      have htot : Nat.totient (5 ^ k) = 5 ^ (k - 1) * 4 := Nat.totient_prime_pow hp5 (by omega)
      have : 1 ≤ 5 ^ (k - 1) := Nat.one_le_pow _ _ (by norm_num)
      omega
    have hdvd_geom :
        Polynomial.cyclotomic (5 ^ k) ℚ ∣ ∑ r ∈ Finset.range L, (Polynomial.X : Polynomial ℚ) ^ r := by
      rw [← hgeom] at hdvd_XL
      exact (hprime.dvd_or_dvd hdvd_XL).resolve_left hnot_dvd_X1
    have hdvd_AB :
        Polynomial.cyclotomic (5 ^ k) ℚ ∣
          (A0Poly.map (algebraMap ℤ ℚ) * BPoly.map (algebraMap ℤ ℚ)) := by
      have := dvd_add (dvd_trans hdvd_XL hcongQ) hdvd_geom
      simpa using this
    exact (hprime.dvd_or_dvd hdvd_AB).resolve_left (not_cyclotomic_five_pow_dvd_A0Poly hk1)
  have hcop : (Finset.Icc 1 e : Set ℕ).Pairwise
      (fun a b ↦ IsCoprime (Polynomial.cyclotomic (5 ^ a) ℚ) (Polynomial.cyclotomic (5 ^ b) ℚ)) := by
    intro a ha b hb hab
    have hirr_a : Irreducible (Polynomial.cyclotomic (5 ^ a) ℚ) :=
      Polynomial.cyclotomic.irreducible_rat (by positivity)
    have hirr_b : Irreducible (Polynomial.cyclotomic (5 ^ b) ℚ) :=
      Polynomial.cyclotomic.irreducible_rat (by positivity)
    refine hirr_a.coprime_iff_not_dvd.mpr fun hd ↦ hab ?_
    have hdeg1 := Polynomial.natDegree_le_of_dvd hd hirr_b.ne_zero
    have hd_rev : Polynomial.cyclotomic (5 ^ b) ℚ ∣ Polynomial.cyclotomic (5 ^ a) ℚ := by
      rcases hd with ⟨u, hu⟩
      rcases hirr_b.isUnit_or_isUnit hu with hu1 | hu2
      · exact absurd hu1 hirr_a.not_isUnit
      · rcases hu2 with ⟨v, rfl⟩
        exact ⟨(v⁻¹ : (Polynomial ℚ)ˣ), by rw [hu, mul_assoc, Units.mul_inv, mul_one]⟩
    have hdeg_eq := le_antisymm hdeg1 (Polynomial.natDegree_le_of_dvd hd_rev hirr_a.ne_zero)
    rw [Polynomial.natDegree_cyclotomic, Polynomial.natDegree_cyclotomic] at hdeg_eq
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    have hb1 : 1 ≤ b := (Finset.mem_Icc.mp hb).1
    rw [Nat.totient_prime_pow hp5 (by omega), Nat.totient_prime_pow hp5 (by omega)] at hdeg_eq
    have hsub_eq := Nat.pow_right_injective (by norm_num : 1 < 5) (show 5 ^ (a - 1) = 5 ^ (b - 1) by omega)
    omega
  have hprod_dvd_B := Finset.prod_dvd_of_coprime hcop hcyc_dvd_B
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
    exact mul_left_cancel₀ (by simpa using Polynomial.X_sub_C_ne_zero (1 : ℚ)) (hprod_all.trans hgeom.symm)
  rw [hP_eq] at hprod_dvd_B
  have hP_monic : PInt.Monic := by
    have h5e_pos : 1 ≤ 5 ^ e := Nat.one_le_pow _ _ (by norm_num)
    have hsplit : Finset.range (5 ^ e) = insert (5 ^ e - 1) (Finset.range (5 ^ e - 1)) := by
      ext j; simp only [Finset.mem_range, Finset.mem_insert]; omega
    have hP_split : PInt = (Polynomial.X : Polynomial ℤ) ^ (5 ^ e - 1) +
        ∑ j ∈ Finset.range (5 ^ e - 1), (Polynomial.X : Polynomial ℤ) ^ j := by
      dsimp [PInt]; rw [hsplit, Finset.sum_insert (by simp)]
    rw [hP_split]
    refine Polynomial.Monic.add_of_left (Polynomial.monic_X_pow _) ?_
    refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
    rw [Polynomial.degree_X_pow, Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
    intro j hj
    rw [Polynomial.degree_X_pow]
    exact WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hj)
  have hrem_zero : (BPoly %ₘ PInt) = 0 := by
    have hmap_rem := Polynomial.map_modByMonic (algebraMap ℤ ℚ) hP_monic (p := BPoly)
    have hmodQ_zero : BPoly.map (algebraMap ℤ ℚ) %ₘ PInt.map (algebraMap ℤ ℚ) = 0 :=
      (Polynomial.modByMonic_eq_zero_iff_dvd (hP_monic.map (algebraMap ℤ ℚ))).mpr hprod_dvd_B
    rw [hmodQ_zero] at hmap_rem
    exact Polynomial.map_injective (algebraMap ℤ ℚ) (RingHom.injective_int _)
      (by simpa using hmap_rem)
  rcases (Polynomial.modByMonic_eq_zero_iff_dvd hP_monic).mp hrem_zero with ⟨H, hH⟩
  have heval := congrArg (Polynomial.eval (1 : ℤ)) hH
  have hP1 : PInt.eval 1 = (5 ^ e : ℤ) := by simp [PInt, Polynomial.eval_finsetSum]
  have hB1 : BPoly.eval 1 = (B.card : ℤ) := by simp [BPoly, Polynomial.eval_finsetSum]
  rw [Polynomial.eval_mul, hP1, hB1] at heval
  exact h5e_not_dvd_B (Int.ofNat_dvd.mp ⟨H.eval 1, by push_cast; exact heval⟩)

/-- **Corollary 2(3b):** `A₀` admits no translational tiling complement in `ZMod 1800`. -/
theorem corollary2_A0_not_tiles_ZMod1800 :
    ¬ ∃ B : Finset (ZMod 1800), ∀ x : ZMod 1800, ∃! p : A0ZMod × B, p.1.1 + p.2.1 = x := by
  rintro ⟨B, hB⟩
  apply corollary2_A0_not_tiles_Z
  -- Lift B to the 1800-periodic tiling T' = {t : ℤ | (t : ZMod 1800) ∈ B}
  refine ⟨{t : ℤ | (t : ZMod 1800) ∈ B}, fun n ↦ ?_⟩
  rcases hB (n : ZMod 1800) with ⟨⟨⟨aZ, haZ⟩, ⟨bZ, hbZ⟩⟩, hsumZ, huniqZ⟩
  rcases Finset.mem_image.mp haZ with ⟨a, ha0, rfl⟩
  let t : ℤ := n - (a : ℤ)
  have htB : (t : ZMod 1800) ∈ B := by
    have : (t : ZMod 1800) = bZ := by
      dsimp [t]; push_cast
      have : (a : ZMod 1800) + bZ = (n : ZMod 1800) := hsumZ
      linear_combination -this
    rwa [this]
  refine ⟨(⟨a, ha0⟩, t), ⟨by dsimp [t]; ring, htB⟩, ?_⟩
  rintro ⟨⟨a', ha'⟩, t'⟩ ⟨hsum', ht'⟩
  have ha'Z : (a' : ZMod 1800) ∈ A0ZMod := Finset.mem_image.mpr ⟨a', ha', rfl⟩
  have hsum'Z : (a' : ZMod 1800) + (t' : ZMod 1800) = (n : ZMod 1800) := by
    have := congrArg (Int.cast (R := ZMod 1800)) hsum'
    simpa using this
  have hpeq := huniqZ (⟨(a' : ZMod 1800), ha'Z⟩, ⟨(t' : ZMod 1800), ht'⟩) hsum'Z
  have haZ_eq : (a' : ZMod 1800) = (a : ZMod 1800) := congrArg (fun p : A0ZMod × B ↦ p.1.1) hpeq
  have ha_eq : a' = a := by
    have hval := congrArg ZMod.val haZ_eq
    rwa [ZMod.val_natCast_of_lt (A0Nat_lt_1800 a' ha'),
      ZMod.val_natCast_of_lt (A0Nat_lt_1800 a ha0)] at hval
  subst ha_eq
  have ht_eq : t' = t := by dsimp [t]; linarith [hsum']
  subst ht_eq
  rfl

/-- Combined statement of **Corollary 2** (negative answer to KLMS25 Problems 1.1 and 1.2 on `ℤ / 1800 ℤ`). -/
theorem corollary_2_Z1800 :
    A0ZMod.card = 60 ∧
    (∀ x : ZMod 1800, 0 ≤ WZMod x) ∧
    WZMod 0 = 1 ∧
    (∀ x : ZMod 1800, ∑ a ∈ A0ZMod, WZMod (x - a) = 1) ∧
    (∀ ξ : ZMod 1800, ∃ r : ℝ, 0 ≤ r ∧
      (∑ x : ZMod 1800, (WZMod x : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I * ((x.val * ξ.val : ℕ) : ℂ) / 1800)) = (r : ℂ)) ∧
    (Polynomial.cyclotomic 2 ℚ ∣ A0Poly.map (algebraMap ℤ ℚ) ∧
      ¬ Polynomial.cyclotomic 4 ℚ ∣ A0Poly.map (algebraMap ℤ ℚ) ∧
      ¬ Polynomial.cyclotomic 8 ℚ ∣ A0Poly.map (algebraMap ℤ ℚ) ∧
      ¬ Polynomial.cyclotomic 3 ℚ ∣ A0Poly.map (algebraMap ℤ ℚ) ∧
      ¬ Polynomial.cyclotomic 9 ℚ ∣ A0Poly.map (algebraMap ℤ ℚ) ∧
      ¬ Polynomial.cyclotomic 5 ℚ ∣ A0Poly.map (algebraMap ℤ ℚ) ∧
      ¬ Polynomial.cyclotomic 25 ℚ ∣ A0Poly.map (algebraMap ℤ ℚ)) ∧
    ((∑ x : ZMod 1800, (WZMod x : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I * ((x.val * (900 : ZMod 1800).val : ℕ) : ℂ) / 1800)) = 30 ∧
      ∀ d ∈ ({4, 8, 3, 9, 5, 25} : Finset ℕ),
        (∑ x : ZMod 1800, (WZMod x : ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I * ((x.val * ((1800 / d : ℕ) : ZMod 1800).val : ℕ) : ℂ) / 1800)) = 0) ∧
    (¬ ∃ B : Finset (ZMod 1800), ∀ x : ZMod 1800, ∃! p : A0ZMod × B, p.1.1 + p.2.1 = x) ∧
    (¬ ∃ T' : Set ℤ, ∀ n : ℤ, ∃! p : A0Nat × ℤ, (p.1.1 : ℤ) + p.2 = n ∧ p.2 ∈ T') :=
  ⟨A0ZMod_card, WZMod_nonneg, WZMod_zero, corollary2_weak_tiling, corollary2_positive_definite,
    corollary2_A0_prime_powers, corollary2_W_prime_power_zeros,
    corollary2_A0_not_tiles_ZMod1800, corollary2_A0_not_tiles_Z⟩

end WeakTiling.Counterexample
