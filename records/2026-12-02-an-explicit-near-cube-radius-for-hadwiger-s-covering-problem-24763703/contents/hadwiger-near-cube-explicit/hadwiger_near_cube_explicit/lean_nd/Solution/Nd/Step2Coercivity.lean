import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

open Finset

namespace HadwigerNd
namespace Step2

/-- Vertices of the `m`-dimensional hypercube `Q_m = {±1}^m`. -/
abbrev CubeVert (m : ℕ) := Fin m → Bool

/-- Sign `±1` associated to a Boolean coordinate. -/
def bsign (b : Bool) : ℝ := if b then 1 else -1

@[simp] lemma bsign_true : bsign true = 1 := rfl
@[simp] lemma bsign_false : bsign false = -1 := rfl

lemma bsign_not (b : Bool) : bsign (!b) = -bsign b := by cases b <;> norm_num
lemma bsign_mul_self (b : Bool) : bsign b * bsign b = 1 := by cases b <;> norm_num
lemma abs_bsign (b : Bool) : |bsign b| = 1 := by cases b <;> norm_num

/-- Set coordinate `j` of a cube vertex `σ` to `b`. -/
def setCoord {m : ℕ} (σ : CubeVert m) (j : Fin m) (b : Bool) : CubeVert m :=
  Function.update σ j b

/-- Flip coordinate `j` of a cube vertex `σ`. -/
def flipCoord {m : ℕ} (σ : CubeVert m) (j : Fin m) : CubeVert m :=
  Function.update σ j (!σ j)

@[simp] lemma setCoord_same {m : ℕ} (σ : CubeVert m) (j : Fin m) (b : Bool) :
    setCoord σ j b j = b := by simp [setCoord]

lemma setCoord_ne {m : ℕ} (σ : CubeVert m) {j k : Fin m} (hjk : k ≠ j) (b : Bool) :
    setCoord σ j b k = σ k := by simp [setCoord, hjk]

lemma setCoord_comm {m : ℕ} (σ : CubeVert m) {j k : Fin m} (hjk : j ≠ k) (b₁ b₂ : Bool) :
    setCoord (setCoord σ j b₁) k b₂ = setCoord (setCoord σ k b₂) j b₁ := by
  ext i
  by_cases hik : i = k
  · subst hik; simp [setCoord, hjk.symm]
  · by_cases hij : i = j
    · subst hij; simp [setCoord, hik]
    · simp [setCoord, hik, hij]

lemma setCoord_idem {m : ℕ} (σ : CubeVert m) (j : Fin m) (b₁ b₂ : Bool) :
    setCoord (setCoord σ j b₁) j b₂ = setCoord σ j b₂ := by
  ext i
  by_cases hij : i = j
  · subst hij; simp [setCoord]
  · simp [setCoord, hij]

lemma flipCoord_involutive {m : ℕ} (j : Fin m) : Function.Involutive (fun σ : CubeVert m => flipCoord σ j) := by
  intro σ; ext i
  by_cases hij : i = j
  · subst hij; simp [flipCoord]
  · simp [flipCoord, hij]

lemma setCoord_true_add_false {m : ℕ} (g : CubeVert m → ℝ) (k : Fin m) (σ : CubeVert m) :
    g (setCoord σ k true) + g (setCoord σ k false) = g σ + g (flipCoord σ k) := by
  cases h : σ k
  · have h1 : setCoord σ k false = σ := by
      ext i; by_cases hik : i = k
      · subst hik; simp [setCoord, h]
      · simp [setCoord, hik]
    have h2 : setCoord σ k true = flipCoord σ k := by
      ext i; by_cases hik : i = k
      · subst hik; simp [setCoord, flipCoord, h]
      · simp [setCoord, flipCoord, hik]
    rw [h1, h2, add_comm]
  · have h1 : setCoord σ k true = σ := by
      ext i; by_cases hik : i = k
      · subst hik; simp [setCoord, h]
      · simp [setCoord, hik]
    have h2 : setCoord σ k false = flipCoord σ k := by
      ext i; by_cases hik : i = k
      · subst hik; simp [setCoord, flipCoord, h]
      · simp [setCoord, flipCoord, hik]
    rw [h1, h2]

/-- Summing `g(setCoord σ k true) + g(setCoord σ k false)` over all `σ ∈ Q_m` equals `2 * ∑ σ, g σ`. -/
lemma sum_setCoord_pair {m : ℕ} (g : CubeVert m → ℝ) (k : Fin m) :
    ∑ σ : CubeVert m, (g (setCoord σ k true) + g (setCoord σ k false)) =
      2 * ∑ σ : CubeVert m, g σ := by
  have h1 : ∑ σ : CubeVert m, (g (setCoord σ k true) + g (setCoord σ k false)) =
      (∑ σ : CubeVert m, g σ) + ∑ σ : CubeVert m, g (flipCoord σ k) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun σ _ => setCoord_true_add_false g k σ
  have h2 : ∑ σ : CubeVert m, g (flipCoord σ k) = ∑ σ : CubeVert m, g σ :=
    Equiv.sum_comp (flipCoord_involutive k).toPerm g
  rw [h1, h2, two_mul]

/-- The edge sum `∑ σ, (a(σ_{j=+}) j - a(σ_{j=-}) j)` equals `2 * ∑ σ, bsign (σ j) * a σ j`. -/
lemma sum_edge_diff_eq_two_mul {m : ℕ} (a : CubeVert m → Fin m → ℝ) (j : Fin m) :
    ∑ σ : CubeVert m, (a (setCoord σ j true) j - a (setCoord σ j false) j) =
      2 * ∑ σ : CubeVert m, bsign (σ j) * a σ j := by
  have h1 : ∑ σ : CubeVert m, (a (setCoord σ j true) j - a (setCoord σ j false) j) =
      ∑ σ : CubeVert m, ((bsign (σ j) * a σ j) + (bsign (flipCoord σ j j) * a (flipCoord σ j) j)) := by
    refine Finset.sum_congr rfl fun σ _ => ?_
    cases h : σ j
    · have hfl : flipCoord σ j = setCoord σ j true := by
        ext i; by_cases hij : i = j
        · subst hij; simp [flipCoord, setCoord, h]
        · simp [flipCoord, setCoord, hij]
      have hst : setCoord σ j false = σ := by
        ext i; by_cases hij : i = j
        · subst hij; simp [setCoord, h]
        · simp [setCoord, hij]
      rw [hst, hfl]; simp; ring
    · have hfl : flipCoord σ j = setCoord σ j false := by
        ext i; by_cases hij : i = j
        · subst hij; simp [flipCoord, setCoord, h]
        · simp [flipCoord, setCoord, hij]
      have hst : setCoord σ j true = σ := by
        ext i; by_cases hij : i = j
        · subst hij; simp [setCoord, h]
        · simp [setCoord, hij]
      rw [hst, hfl]; simp; ring
  rw [h1, Finset.sum_add_distrib]
  have h2 : ∑ σ : CubeVert m, bsign (flipCoord σ j j) * a (flipCoord σ j) j =
      ∑ σ : CubeVert m, bsign (σ j) * a σ j :=
    Equiv.sum_comp (flipCoord_involutive j).toPerm (fun σ => bsign (σ j) * a σ j)
  rw [h2, two_mul]

/-! ### Localization bounds for edge differences -/

private lemma loc_bounds {m : ℕ} {r : ℝ} {x : CubeVert m → Fin m → ℝ}
    (hloc : ∀ σ k, 1 - r ≤ bsign (σ k) * x σ k ∧ bsign (σ k) * x σ k ≤ 1)
    (σ : CubeVert m) (k : Fin m) :
    |bsign (σ k) - x σ k| ≤ r ∧ 0 ≤ bsign (σ k) * (bsign (σ k) - x σ k) ∧
      bsign (σ k) * (bsign (σ k) - x σ k) ≤ r := by
  have hk := hloc σ k
  cases h : σ k <;> simp only [h, bsign_true, bsign_false, one_mul, neg_one_mul] at hk ⊢
  · refine ⟨by rw [abs_le]; constructor <;> linarith, by linarith, by linarith⟩
  · refine ⟨by rw [abs_le]; constructor <;> linarith, by linarith, by linarith⟩

private lemma loc_same_sign_diff {m : ℕ} {r : ℝ} {x : CubeVert m → Fin m → ℝ}
    (hloc : ∀ σ k, 1 - r ≤ bsign (σ k) * x σ k ∧ bsign (σ k) * x σ k ≤ 1)
    {σ τ : CubeVert m} {c : Fin m} (hEq : σ c = τ c) :
    |x σ c - x τ c| ≤ r := by
  have h1 := hloc σ c
  have h2 := hloc τ c
  rw [← hEq] at h2
  cases h : σ c <;> simp only [h, bsign_true, bsign_false, one_mul, neg_one_mul] at h1 h2
  · rw [abs_le]; constructor <;> linarith
  · rw [abs_le]; constructor <;> linarith

private lemma loc_opp_sign_diff {m : ℕ} {r : ℝ} {x : CubeVert m → Fin m → ℝ}
    (hloc : ∀ σ k, 1 - r ≤ bsign (σ k) * x σ k ∧ bsign (σ k) * x σ k ≤ 1)
    {σ τ : CubeVert m} {c : Fin m} (hσ : σ c = true) (hτ : τ c = false) :
    2 - 2 * r ≤ x σ c - x τ c ∧ x σ c - x τ c ≤ 2 := by
  have h1 := hloc σ c
  have h2 := hloc τ c
  simp only [hσ, hτ, bsign_true, bsign_false, one_mul, neg_one_mul] at h1 h2
  constructor <;> linarith

/-! ### Edge, diagonal, and 4-cycle inequalities -/

/-- Two-point symmetrized monotonicity: `∑_c (a σ c - a τ c) * (x σ c - x τ c) ≥ 0`. -/
private lemma two_point_mono {m : ℕ} {x a : CubeVert m → Fin m → ℝ} {z : CubeVert m → ℝ}
    (hmono : ∀ σ τ, 0 ≤ (∑ c : Fin m, a σ c * (x σ c - x τ c)) + (z σ - z τ))
    (σ τ : CubeVert m) :
    0 ≤ ∑ c : Fin m, (a σ c - a τ c) * (x σ c - x τ c) := by
  have h1 := hmono σ τ
  have h2 := hmono τ σ
  have hsum : (∑ c : Fin m, a σ c * (x σ c - x τ c)) + (∑ c : Fin m, a τ c * (x τ c - x σ c)) =
      ∑ c : Fin m, (a σ c - a τ c) * (x σ c - x τ c) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun c _ => by ring
  linarith

/-- Four-cycle cyclic monotonicity: `∑_{cyc} ⟨a i, x i - x (i+1)⟩ ≥ 0`. -/
private lemma four_cycle_mono {m : ℕ} {x a : CubeVert m → Fin m → ℝ} {z : CubeVert m → ℝ}
    (hmono : ∀ σ τ, 0 ≤ (∑ c : Fin m, a σ c * (x σ c - x τ c)) + (z σ - z τ))
    (u0 u1 u2 u3 : CubeVert m) :
    0 ≤ (∑ c : Fin m, a u0 c * (x u0 c - x u1 c)) +
        (∑ c : Fin m, a u1 c * (x u1 c - x u2 c)) +
        (∑ c : Fin m, a u2 c * (x u2 c - x u3 c)) +
        (∑ c : Fin m, a u3 c * (x u3 c - x u0 c)) := by
  have h0 := hmono u0 u1
  have h1 := hmono u1 u2
  have h2 := hmono u2 u3
  have h3 := hmono u3 u0
  linarith

/-- Single-edge bounds: for `u = setCoord σ j true`, `v = setCoord σ j false`,
`s_e = a u j - a v j`, and `tr_e = ∑_{c ≠ j} |a u c - a v c|`:
1. `-(r / (2 * (1 - r))) * tr_e ≤ s_e`, and
2. `|s_e| ≤ s_e + (r / (1 - r)) * tr_e`. -/
private lemma single_edge_bounds {m : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    {x a : CubeVert m → Fin m → ℝ} {z : CubeVert m → ℝ}
    (hloc : ∀ σ k, 1 - r ≤ bsign (σ k) * x σ k ∧ bsign (σ k) * x σ k ≤ 1)
    (hmono : ∀ σ τ, 0 ≤ (∑ c : Fin m, a σ c * (x σ c - x τ c)) + (z σ - z τ))
    (σ : CubeVert m) (j : Fin m) :
    let u := setCoord σ j true
    let v := setCoord σ j false
    let s_e := a u j - a v j
    let tr_e := ∑ c ∈ Finset.univ.erase j, |a u c - a v c|
    (-(r / (2 * (1 - r))) * tr_e ≤ s_e) ∧ (|s_e| ≤ s_e + (r / (1 - r)) * tr_e) := by
  intro u v s_e tr_e
  have h2p := two_point_mono hmono u v
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at h2p
  have hopp : 2 - 2 * r ≤ x u j - x v j ∧ x u j - x v j ≤ 2 :=
    loc_opp_sign_diff hloc (setCoord_same σ j true) (setCoord_same σ j false)
  have hoff : ∑ c ∈ Finset.univ.erase j, (a u c - a v c) * (x u c - x v c) ≤ r * tr_e := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun c hc => ?_
    have hcj : c ≠ j := (Finset.mem_erase.mp hc).1
    have hsame : u c = v c := by simp [u, v, setCoord_ne σ hcj]
    have hdx : |x u c - x v c| ≤ r := loc_same_sign_diff hloc hsame
    calc (a u c - a v c) * (x u c - x v c)
        ≤ |(a u c - a v c) * (x u c - x v c)| := le_abs_self _
      _ = |a u c - a v c| * |x u c - x v c| := abs_mul _ _
      _ ≤ |a u c - a v c| * r := mul_le_mul_of_nonneg_left hdx (abs_nonneg _)
      _ = r * |a u c - a v c| := mul_comm _ _
  have htr_nn : 0 ≤ tr_e := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hmain : 0 ≤ s_e * (x u j - x v j) + r * tr_e := by linarith
  rcases le_total 0 s_e with hs | hs
  · constructor
    · have : 0 ≤ (r / (2 * (1 - r))) * tr_e := by positivity
      linarith
    · rw [abs_of_nonneg hs]
      have : 0 ≤ (r / (1 - r)) * tr_e := by positivity
      linarith
  · have hmul_le : s_e * (x u j - x v j) ≤ s_e * (2 - 2 * r) := by nlinarith
    have hneg_bound : (2 - 2 * r) * (-s_e) ≤ r * tr_e := by linarith
    have hdiv1 : -s_e ≤ (r / (2 * (1 - r))) * tr_e := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
      linarith
    constructor
    · linarith
    · rw [abs_of_nonpos hs]
      have hdiv2 : -2 * s_e ≤ (r / (1 - r)) * tr_e := by
        rw [div_mul_eq_mul_div, le_div_iff₀ h1r]
        linarith
      linarith

/-- Diagonal and 4-cycle lower bounds on a 2-face `F = (σ, j, k)` via summation by parts. -/
private lemma two_face_diag_cycle_bounds {m : ℕ} {r : ℝ} (hr0 : 0 ≤ r)
    {x a : CubeVert m → Fin m → ℝ} {z : CubeVert m → ℝ}
    (hloc : ∀ σ k, 1 - r ≤ bsign (σ k) * x σ k ∧ bsign (σ k) * x σ k ≤ 1)
    (hmono : ∀ σ τ, 0 ≤ (∑ c : Fin m, a σ c * (x σ c - x τ c)) + (z σ - z τ))
    (σ : CubeVert m) {j k : Fin m} (hjk : j ≠ k) :
    let v0 := setCoord (setCoord σ j true) k true
    let v1 := setCoord (setCoord σ j true) k false
    let v2 := setCoord (setCoord σ j false) k false
    let v3 := setCoord (setCoord σ j false) k true
    let A_on := |a v0 j - a v3 j| + |a v1 j - a v2 j| + |a v0 k - a v1 k| + |a v3 k - a v2 k|
    let T_on := |a v0 k - a v3 k| + |a v1 k - a v2 k| + |a v0 j - a v1 j| + |a v3 j - a v2 j|
    let L_off := ∑ c ∈ (Finset.univ.erase j).erase k,
      (|a v0 c - a v3 c| + |a v1 c - a v2 c| + |a v0 c - a v1 c| + |a v3 c - a v2 c|)
    let lb := -(r / 2) * (A_on + T_on) - (r / 4) * L_off
    lb ≤ (a v0 j - a v2 j) + (a v0 k - a v2 k) ∧
    lb ≤ (a v1 j - a v3 j) + (a v3 k - a v1 k) ∧
    lb ≤ (a v0 k - a v2 k) + (a v1 j - a v3 j) ∧
    lb ≤ (a v0 j - a v2 j) + (a v3 k - a v1 k) := by
  intro v0 v1 v2 v3 A_on T_on L_off lb
  let perim : Fin m → ℝ := fun c =>
    |a v0 c - a v3 c| + |a v1 c - a v2 c| + |a v0 c - a v1 c| + |a v3 c - a v2 c|
  have hLon : perim j + perim k = A_on + T_on := by
    dsimp only [perim, A_on, T_on]; ring
  have hLoff : ∑ c ∈ (Finset.univ.erase j).erase k, perim c = L_off := rfl
  -- Helper: split any sum over `Fin m` into `j`, `k`, and `(univ.erase j).erase k`.
  have hsplit_sum : ∀ f : Fin m → ℝ,
      ∑ c : Fin m, f c = f j + f k + ∑ c ∈ (Finset.univ.erase j).erase k, f c := fun f => by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    have hkj : k ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_univ k⟩
    rw [← Finset.add_sum_erase _ _ hkj, add_assoc]
  -- Coordinates of `v0, v1, v2, v3` at `j`, `k`, and off-face `c ∉ {j, k}`.
  have hv0j : v0 j = true := by simp [v0, setCoord_ne _ hjk]
  have hv1j : v1 j = true := by simp [v1, setCoord_ne _ hjk]
  have hv2j : v2 j = false := by simp [v2, setCoord_ne _ hjk]
  have hv3j : v3 j = false := by simp [v3, setCoord_ne _ hjk]
  have hv0k : v0 k = true := setCoord_same _ k true
  have hv1k : v1 k = false := setCoord_same _ k false
  have hv2k : v2 k = false := setCoord_same _ k false
  have hv3k : v3 k = true := setCoord_same _ k true
  have hv_off : ∀ c, c ≠ j → c ≠ k → v0 c = σ c ∧ v1 c = σ c ∧ v2 c = σ c ∧ v3 c = σ c := by
    intro c hcj hck
    simp [v0, v1, v2, v3, setCoord_ne _ hck, setCoord_ne _ hcj]
  -- Helper: bound `|a v0 c - a v2 c| ≤ perim c / 2` and `|a v1 c - a v3 c| ≤ perim c / 2`.
  have hdiag_le : ∀ c : Fin m,
      |a v0 c - a v2 c| ≤ perim c / 2 ∧ |a v1 c - a v3 c| ≤ perim c / 2 := fun c => by
    have h02a : |a v0 c - a v2 c| ≤ |a v0 c - a v1 c| + |a v1 c - a v2 c| := by
      have : a v0 c - a v2 c = (a v0 c - a v1 c) + (a v1 c - a v2 c) := by ring
      rw [this]; exact abs_add_le _ _
    have h02b : |a v0 c - a v2 c| ≤ |a v0 c - a v3 c| + |a v3 c - a v2 c| := by
      have : a v0 c - a v2 c = (a v0 c - a v3 c) + (a v3 c - a v2 c) := by ring
      rw [this]; exact abs_add_le _ _
    have h13a : |a v1 c - a v3 c| ≤ |a v0 c - a v1 c| + |a v0 c - a v3 c| := by
      have : a v1 c - a v3 c = -(a v0 c - a v1 c) + (a v0 c - a v3 c) := by ring
      rw [this]; exact (abs_add_le _ _).trans (by rw [abs_neg])
    have h13b : |a v1 c - a v3 c| ≤ |a v1 c - a v2 c| + |a v3 c - a v2 c| := by
      have : a v1 c - a v3 c = (a v1 c - a v2 c) + -(a v3 c - a v2 c) := by ring
      rw [this]; exact (abs_add_le _ _).trans (by rw [abs_neg])
    dsimp only [perim]; constructor <;> linarith
  -- Deviation vector `w u c = bsign (u c) - x u c`: `|w u c| ≤ r` and for off-face `c`,
  -- `|w u c - (r/2) * bsign (σ c)| ≤ r / 2`!
  let w : CubeVert m → Fin m → ℝ := fun u c => bsign (u c) - x u c
  have hw_abs : ∀ u c, |w u c| ≤ r := fun u c => (loc_bounds hloc u c).1
  have hw_shift : ∀ u c, u c = σ c → |w u c - (r / 2) * bsign (σ c)| ≤ r / 2 := fun u c hu => by
    have ⟨_, hnn, hle⟩ := loc_bounds hloc u c
    rw [hu] at hnn hle
    dsimp only [w]
    rw [hu]
    cases h : σ c <;> simp only [h, bsign_true, bsign_false, one_mul, neg_one_mul, mul_one, mul_neg] at hnn hle ⊢
    · rw [abs_le]; constructor <;> linarith
    · rw [abs_le]; constructor <;> linarith
  -- Lower bound `lb` for all 4 quantities `d1, d2, cp, cm`!
  let d1 := (a v0 j - a v2 j) + (a v0 k - a v2 k)
  let d2 := (a v1 j - a v3 j) + (a v3 k - a v1 k)
  let cp := (a v0 k - a v2 k) + (a v1 j - a v3 j)
  let cm := (a v0 j - a v2 j) + (a v3 k - a v1 k)
  -- 1. Diagonal `d1` from `two_point_mono v0 v2`
  have hd1 : lb ≤ d1 := by
    have h2p := two_point_mono hmono v0 v2
    rw [hsplit_sum] at h2p
    have hxj : |2 - (x v0 j - x v2 j)| ≤ 2 * r := by
      have h := loc_opp_sign_diff hloc hv0j hv2j; rw [abs_le]; constructor <;> linarith
    have hxk : |2 - (x v0 k - x v2 k)| ≤ 2 * r := by
      have h := loc_opp_sign_diff hloc hv0k hv2k; rw [abs_le]; constructor <;> linarith
    have ht_j : (a v0 j - a v2 j) * (x v0 j - x v2 j) ≤ 2 * (a v0 j - a v2 j) + r * perim j := by
      have hid : (a v0 j - a v2 j) * (x v0 j - x v2 j) - 2 * (a v0 j - a v2 j) =
          -(a v0 j - a v2 j) * (2 - (x v0 j - x v2 j)) := by ring
      have hab : |-(a v0 j - a v2 j) * (2 - (x v0 j - x v2 j))| ≤ r * perim j := by
        rw [abs_mul, abs_neg]
        calc |a v0 j - a v2 j| * |2 - (x v0 j - x v2 j)|
            ≤ (perim j / 2) * (2 * r) := mul_le_mul (hdiag_le j).1 hxj (abs_nonneg _) (by
              have := (hdiag_le j).1; linarith [abs_nonneg (a v0 j - a v2 j)])
          _ = r * perim j := by ring
      linarith [(abs_le.mp hab).2]
    have ht_k : (a v0 k - a v2 k) * (x v0 k - x v2 k) ≤ 2 * (a v0 k - a v2 k) + r * perim k := by
      have hid : (a v0 k - a v2 k) * (x v0 k - x v2 k) - 2 * (a v0 k - a v2 k) =
          -(a v0 k - a v2 k) * (2 - (x v0 k - x v2 k)) := by ring
      have hab : |-(a v0 k - a v2 k) * (2 - (x v0 k - x v2 k))| ≤ r * perim k := by
        rw [abs_mul, abs_neg]
        calc |a v0 k - a v2 k| * |2 - (x v0 k - x v2 k)|
            ≤ (perim k / 2) * (2 * r) := mul_le_mul (hdiag_le k).1 hxk (abs_nonneg _) (by
              have := (hdiag_le k).1; linarith [abs_nonneg (a v0 k - a v2 k)])
          _ = r * perim k := by ring
      linarith [(abs_le.mp hab).2]
    have ht_off : ∑ c ∈ (Finset.univ.erase j).erase k, (a v0 c - a v2 c) * (x v0 c - x v2 c) ≤
        (r / 2) * L_off := by
      rw [← hLoff, Finset.mul_sum]
      refine Finset.sum_le_sum fun c hc => ?_
      have hck : c ≠ k := (Finset.mem_erase.mp hc).1
      have hcj : c ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
      have hsame : v0 c = v2 c := by have := hv_off c hcj hck; rw [this.1, this.2.2.1]
      have hdx : |x v0 c - x v2 c| ≤ r := loc_same_sign_diff hloc hsame
      calc (a v0 c - a v2 c) * (x v0 c - x v2 c)
          ≤ |(a v0 c - a v2 c) * (x v0 c - x v2 c)| := le_abs_self _
        _ = |a v0 c - a v2 c| * |x v0 c - x v2 c| := abs_mul _ _
        _ ≤ (perim c / 2) * r := mul_le_mul (hdiag_le c).1 hdx (abs_nonneg _) (by
            have := (hdiag_le c).1; linarith [abs_nonneg (a v0 c - a v2 c)])
        _ = (r / 2) * perim c := by ring
    dsimp only [lb, d1]; linarith
  -- 2. Diagonal `d2` from `two_point_mono v1 v3`
  have hd2 : lb ≤ d2 := by
    have h2p := two_point_mono hmono v1 v3
    rw [hsplit_sum] at h2p
    have hxj : |2 - (x v1 j - x v3 j)| ≤ 2 * r := by
      have h := loc_opp_sign_diff hloc hv1j hv3j; rw [abs_le]; constructor <;> linarith
    have hxk : |2 - (x v3 k - x v1 k)| ≤ 2 * r := by
      have h := loc_opp_sign_diff hloc hv3k hv1k; rw [abs_le]; constructor <;> linarith
    have ht_j : (a v1 j - a v3 j) * (x v1 j - x v3 j) ≤ 2 * (a v1 j - a v3 j) + r * perim j := by
      have hid : (a v1 j - a v3 j) * (x v1 j - x v3 j) - 2 * (a v1 j - a v3 j) =
          -(a v1 j - a v3 j) * (2 - (x v1 j - x v3 j)) := by ring
      have hab : |-(a v1 j - a v3 j) * (2 - (x v1 j - x v3 j))| ≤ r * perim j := by
        rw [abs_mul, abs_neg]
        calc |a v1 j - a v3 j| * |2 - (x v1 j - x v3 j)|
            ≤ (perim j / 2) * (2 * r) := mul_le_mul (hdiag_le j).2 hxj (abs_nonneg _) (by
              have := (hdiag_le j).2; linarith [abs_nonneg (a v1 j - a v3 j)])
          _ = r * perim j := by ring
      linarith [(abs_le.mp hab).2]
    have ht_k : (a v1 k - a v3 k) * (x v1 k - x v3 k) ≤ 2 * (a v3 k - a v1 k) + r * perim k := by
      have hid : (a v1 k - a v3 k) * (x v1 k - x v3 k) - 2 * (a v3 k - a v1 k) =
          (a v1 k - a v3 k) * (2 - (x v3 k - x v1 k)) := by ring
      have hab : |(a v1 k - a v3 k) * (2 - (x v3 k - x v1 k))| ≤ r * perim k := by
        rw [abs_mul]
        calc |a v1 k - a v3 k| * |2 - (x v3 k - x v1 k)|
            ≤ (perim k / 2) * (2 * r) := mul_le_mul (hdiag_le k).2 hxk (abs_nonneg _) (by
              have := (hdiag_le k).2; linarith [abs_nonneg (a v1 k - a v3 k)])
          _ = r * perim k := by ring
      linarith [(abs_le.mp hab).2]
    have ht_off : ∑ c ∈ (Finset.univ.erase j).erase k, (a v1 c - a v3 c) * (x v1 c - x v3 c) ≤
        (r / 2) * L_off := by
      rw [← hLoff, Finset.mul_sum]
      refine Finset.sum_le_sum fun c hc => ?_
      have hck : c ≠ k := (Finset.mem_erase.mp hc).1
      have hcj : c ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
      have hsame : v1 c = v3 c := by have := hv_off c hcj hck; rw [this.2.1, this.2.2.2]
      have hdx : |x v1 c - x v3 c| ≤ r := loc_same_sign_diff hloc hsame
      calc (a v1 c - a v3 c) * (x v1 c - x v3 c)
          ≤ |(a v1 c - a v3 c) * (x v1 c - x v3 c)| := le_abs_self _
        _ = |a v1 c - a v3 c| * |x v1 c - x v3 c| := abs_mul _ _
        _ ≤ (perim c / 2) * r := mul_le_mul (hdiag_le c).2 hdx (abs_nonneg _) (by
            have := (hdiag_le c).2; linarith [abs_nonneg (a v1 c - a v3 c)])
        _ = (r / 2) * perim c := by ring
    dsimp only [lb, d2]; linarith
  -- Helper for 4-cycle summation by parts:
  have hsbp : ∀ (u0 u1 u2 u3 b0 b1 b2 b3 s : ℝ),
      u0 * (b0 - b1) + u1 * (b1 - b2) + u2 * (b2 - b3) + u3 * (b3 - b0) =
      (u0 - u3) * (b0 - s) + (u1 - u0) * (b1 - s) + (u2 - u1) * (b2 - s) + (u3 - u2) * (b3 - s) := by
    intros; ring
  have hmul_le : ∀ p q B : ℝ, 0 ≤ B → |q| ≤ B → p * q ≤ B * |p| := fun p q B _ hq => by
    calc p * q ≤ |p * q| := le_abs_self _
      _ = |p| * |q| := abs_mul _ _
      _ ≤ |p| * B := mul_le_mul_of_nonneg_left hq (abs_nonneg _)
      _ = B * |p| := mul_comm _ _
  -- 3. Forward 4-cycle `cp` from `four_cycle_mono v0 v1 v2 v3`
  have hcp : lb ≤ cp := by
    have h4c := four_cycle_mono hmono v0 v1 v2 v3
    have hcomb : (∑ c : Fin m, a v0 c * (x v0 c - x v1 c)) +
        (∑ c : Fin m, a v1 c * (x v1 c - x v2 c)) +
        (∑ c : Fin m, a v2 c * (x v2 c - x v3 c)) +
        (∑ c : Fin m, a v3 c * (x v3 c - x v0 c)) =
        ∑ c : Fin m, (a v0 c * (x v0 c - x v1 c) + a v1 c * (x v1 c - x v2 c) +
          a v2 c * (x v2 c - x v3 c) + a v3 c * (x v3 c - x v0 c)) := by
      simp only [Finset.sum_add_distrib]
    rw [hcomb, hsplit_sum] at h4c
    have h_j : a v0 j * (x v0 j - x v1 j) + a v1 j * (x v1 j - x v2 j) +
        a v2 j * (x v2 j - x v3 j) + a v3 j * (x v3 j - x v0 j) ≤
        2 * (a v1 j - a v3 j) + r * perim j := by
      have hid : a v0 j * (x v0 j - x v1 j) + a v1 j * (x v1 j - x v2 j) +
          a v2 j * (x v2 j - x v3 j) + a v3 j * (x v3 j - x v0 j) - 2 * (a v1 j - a v3 j) =
          -((a v0 j - a v3 j) * w v0 j + (a v1 j - a v0 j) * w v1 j +
            (a v2 j - a v1 j) * w v2 j + (a v3 j - a v2 j) * w v3 j) := by
        dsimp only [w]; simp only [hv0j, hv1j, hv2j, hv3j, bsign_true, bsign_false]; ring
      have t0 := hmul_le (-(a v0 j - a v3 j)) (w v0 j) r hr0 (hw_abs v0 j)
      have t1 := hmul_le (-(a v1 j - a v0 j)) (w v1 j) r hr0 (hw_abs v1 j)
      have t2 := hmul_le (-(a v2 j - a v1 j)) (w v2 j) r hr0 (hw_abs v2 j)
      have t3 := hmul_le (-(a v3 j - a v2 j)) (w v3 j) r hr0 (hw_abs v3 j)
      have ha1 : |-(a v1 j - a v0 j)| = |a v0 j - a v1 j| := by
        rw [abs_neg, abs_sub_comm]
      have ha2 : |-(a v2 j - a v1 j)| = |a v1 j - a v2 j| := by
        rw [abs_neg, abs_sub_comm]
      rw [abs_neg] at t0 t3; rw [ha1] at t1; rw [ha2] at t2
      dsimp only [perim]; linarith
    have h_k : a v0 k * (x v0 k - x v1 k) + a v1 k * (x v1 k - x v2 k) +
        a v2 k * (x v2 k - x v3 k) + a v3 k * (x v3 k - x v0 k) ≤
        2 * (a v0 k - a v2 k) + r * perim k := by
      have hid : a v0 k * (x v0 k - x v1 k) + a v1 k * (x v1 k - x v2 k) +
          a v2 k * (x v2 k - x v3 k) + a v3 k * (x v3 k - x v0 k) - 2 * (a v0 k - a v2 k) =
          -((a v0 k - a v3 k) * w v0 k + (a v1 k - a v0 k) * w v1 k +
            (a v2 k - a v1 k) * w v2 k + (a v3 k - a v2 k) * w v3 k) := by
        dsimp only [w]; simp only [hv0k, hv1k, hv2k, hv3k, bsign_true, bsign_false]; ring
      have t0 := hmul_le (-(a v0 k - a v3 k)) (w v0 k) r hr0 (hw_abs v0 k)
      have t1 := hmul_le (-(a v1 k - a v0 k)) (w v1 k) r hr0 (hw_abs v1 k)
      have t2 := hmul_le (-(a v2 k - a v1 k)) (w v2 k) r hr0 (hw_abs v2 k)
      have t3 := hmul_le (-(a v3 k - a v2 k)) (w v3 k) r hr0 (hw_abs v3 k)
      have ha1 : |-(a v1 k - a v0 k)| = |a v0 k - a v1 k| := by rw [abs_neg, abs_sub_comm]
      have ha2 : |-(a v2 k - a v1 k)| = |a v1 k - a v2 k| := by rw [abs_neg, abs_sub_comm]
      rw [abs_neg] at t0 t3; rw [ha1] at t1; rw [ha2] at t2
      dsimp only [perim]; linarith
    have h_off : ∑ c ∈ (Finset.univ.erase j).erase k,
        (a v0 c * (x v0 c - x v1 c) + a v1 c * (x v1 c - x v2 c) +
          a v2 c * (x v2 c - x v3 c) + a v3 c * (x v3 c - x v0 c)) ≤ (r / 2) * L_off := by
      rw [← hLoff, Finset.mul_sum]
      refine Finset.sum_le_sum fun c hc => ?_
      have hck : c ≠ k := (Finset.mem_erase.mp hc).1
      have hcj : c ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
      have ⟨h0, h1, h2, h3⟩ := hv_off c hcj hck
      let s := (r / 2) * bsign (σ c)
      have hid : a v0 c * (x v0 c - x v1 c) + a v1 c * (x v1 c - x v2 c) +
          a v2 c * (x v2 c - x v3 c) + a v3 c * (x v3 c - x v0 c) =
          -(a v0 c - a v3 c) * (w v0 c - s) + -(a v1 c - a v0 c) * (w v1 c - s) +
          -(a v2 c - a v1 c) * (w v2 c - s) + -(a v3 c - a v2 c) * (w v3 c - s) := by
        dsimp only [w]; rw [h0, h1, h2, h3]; ring
      have t0 := hmul_le (-(a v0 c - a v3 c)) (w v0 c - s) (r / 2) (by linarith) (hw_shift v0 c h0)
      have t1 := hmul_le (-(a v1 c - a v0 c)) (w v1 c - s) (r / 2) (by linarith) (hw_shift v1 c h1)
      have t2 := hmul_le (-(a v2 c - a v1 c)) (w v2 c - s) (r / 2) (by linarith) (hw_shift v2 c h2)
      have t3 := hmul_le (-(a v3 c - a v2 c)) (w v3 c - s) (r / 2) (by linarith) (hw_shift v3 c h3)
      have ha1 : |-(a v1 c - a v0 c)| = |a v0 c - a v1 c| := by rw [abs_neg, abs_sub_comm]
      have ha2 : |-(a v2 c - a v1 c)| = |a v1 c - a v2 c| := by rw [abs_neg, abs_sub_comm]
      rw [abs_neg] at t0 t3; rw [ha1] at t1; rw [ha2] at t2
      dsimp only [perim]; linarith
    dsimp only [lb, cp]; linarith
  -- 4. Reverse 4-cycle `cm` from `four_cycle_mono v0 v3 v2 v1`
  have hcm : lb ≤ cm := by
    have h4c := four_cycle_mono hmono v0 v3 v2 v1
    have hcomb : (∑ c : Fin m, a v0 c * (x v0 c - x v3 c)) +
        (∑ c : Fin m, a v3 c * (x v3 c - x v2 c)) +
        (∑ c : Fin m, a v2 c * (x v2 c - x v1 c)) +
        (∑ c : Fin m, a v1 c * (x v1 c - x v0 c)) =
        ∑ c : Fin m, (a v0 c * (x v0 c - x v3 c) + a v3 c * (x v3 c - x v2 c) +
          a v2 c * (x v2 c - x v1 c) + a v1 c * (x v1 c - x v0 c)) := by
      simp only [Finset.sum_add_distrib]
    rw [hcomb, hsplit_sum] at h4c
    have h_j : a v0 j * (x v0 j - x v3 j) + a v3 j * (x v3 j - x v2 j) +
        a v2 j * (x v2 j - x v1 j) + a v1 j * (x v1 j - x v0 j) ≤
        2 * (a v0 j - a v2 j) + r * perim j := by
      have hid : a v0 j * (x v0 j - x v3 j) + a v3 j * (x v3 j - x v2 j) +
          a v2 j * (x v2 j - x v1 j) + a v1 j * (x v1 j - x v0 j) - 2 * (a v0 j - a v2 j) =
          -((a v0 j - a v1 j) * w v0 j + (a v3 j - a v0 j) * w v3 j +
            (a v2 j - a v3 j) * w v2 j + (a v1 j - a v2 j) * w v1 j) := by
        dsimp only [w]; simp only [hv0j, hv1j, hv2j, hv3j, bsign_true, bsign_false]; ring
      have t0 := hmul_le (-(a v0 j - a v1 j)) (w v0 j) r hr0 (hw_abs v0 j)
      have t3 := hmul_le (-(a v3 j - a v0 j)) (w v3 j) r hr0 (hw_abs v3 j)
      have t2 := hmul_le (-(a v2 j - a v3 j)) (w v2 j) r hr0 (hw_abs v2 j)
      have t1 := hmul_le (-(a v1 j - a v2 j)) (w v1 j) r hr0 (hw_abs v1 j)
      have ha3 : |-(a v3 j - a v0 j)| = |a v0 j - a v3 j| := by rw [abs_neg, abs_sub_comm]
      have ha2 : |-(a v2 j - a v3 j)| = |a v3 j - a v2 j| := by rw [abs_neg, abs_sub_comm]
      rw [abs_neg] at t0 t1; rw [ha3] at t3; rw [ha2] at t2
      dsimp only [perim]; linarith
    have h_k : a v0 k * (x v0 k - x v3 k) + a v3 k * (x v3 k - x v2 k) +
        a v2 k * (x v2 k - x v1 k) + a v1 k * (x v1 k - x v0 k) ≤
        2 * (a v3 k - a v1 k) + r * perim k := by
      have hid : a v0 k * (x v0 k - x v3 k) + a v3 k * (x v3 k - x v2 k) +
          a v2 k * (x v2 k - x v1 k) + a v1 k * (x v1 k - x v0 k) - 2 * (a v3 k - a v1 k) =
          -((a v0 k - a v1 k) * w v0 k + (a v3 k - a v0 k) * w v3 k +
            (a v2 k - a v3 k) * w v2 k + (a v1 k - a v2 k) * w v1 k) := by
        dsimp only [w]; simp only [hv0k, hv1k, hv2k, hv3k, bsign_true, bsign_false]; ring
      have t0 := hmul_le (-(a v0 k - a v1 k)) (w v0 k) r hr0 (hw_abs v0 k)
      have t3 := hmul_le (-(a v3 k - a v0 k)) (w v3 k) r hr0 (hw_abs v3 k)
      have t2 := hmul_le (-(a v2 k - a v3 k)) (w v2 k) r hr0 (hw_abs v2 k)
      have t1 := hmul_le (-(a v1 k - a v2 k)) (w v1 k) r hr0 (hw_abs v1 k)
      have ha3 : |-(a v3 k - a v0 k)| = |a v0 k - a v3 k| := by rw [abs_neg, abs_sub_comm]
      have ha2 : |-(a v2 k - a v3 k)| = |a v3 k - a v2 k| := by rw [abs_neg, abs_sub_comm]
      rw [abs_neg] at t0 t1; rw [ha3] at t3; rw [ha2] at t2
      dsimp only [perim]; linarith
    have h_off : ∑ c ∈ (Finset.univ.erase j).erase k,
        (a v0 c * (x v0 c - x v3 c) + a v3 c * (x v3 c - x v2 c) +
          a v2 c * (x v2 c - x v1 c) + a v1 c * (x v1 c - x v0 c)) ≤ (r / 2) * L_off := by
      rw [← hLoff, Finset.mul_sum]
      refine Finset.sum_le_sum fun c hc => ?_
      have hck : c ≠ k := (Finset.mem_erase.mp hc).1
      have hcj : c ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
      have ⟨h0, h1, h2, h3⟩ := hv_off c hcj hck
      let s := (r / 2) * bsign (σ c)
      have hid : a v0 c * (x v0 c - x v3 c) + a v3 c * (x v3 c - x v2 c) +
          a v2 c * (x v2 c - x v1 c) + a v1 c * (x v1 c - x v0 c) =
          -(a v0 c - a v1 c) * (w v0 c - s) + -(a v3 c - a v0 c) * (w v3 c - s) +
          -(a v2 c - a v3 c) * (w v2 c - s) + -(a v1 c - a v2 c) * (w v1 c - s) := by
        dsimp only [w]; rw [h0, h1, h2, h3]; ring
      have t0 := hmul_le (-(a v0 c - a v1 c)) (w v0 c - s) (r / 2) (by linarith) (hw_shift v0 c h0)
      have t3 := hmul_le (-(a v3 c - a v0 c)) (w v3 c - s) (r / 2) (by linarith) (hw_shift v3 c h3)
      have t2 := hmul_le (-(a v2 c - a v3 c)) (w v2 c - s) (r / 2) (by linarith) (hw_shift v2 c h2)
      have t1 := hmul_le (-(a v1 c - a v2 c)) (w v1 c - s) (r / 2) (by linarith) (hw_shift v1 c h1)
      have ha3 : |-(a v3 c - a v0 c)| = |a v0 c - a v3 c| := by rw [abs_neg, abs_sub_comm]
      have ha2 : |-(a v2 c - a v3 c)| = |a v3 c - a v2 c| := by rw [abs_neg, abs_sub_comm]
      rw [abs_neg] at t0 t1; rw [ha3] at t3; rw [ha2] at t2
      dsimp only [perim]; linarith
    dsimp only [lb, cm]; linarith
  exact ⟨hd1, hd2, hcp, hcm⟩

/-- Combined 2-face transverse edge variation bound from diagonals, 4-cycles, and 4 edges. -/
private lemma two_face_transverse_bound {m : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    {x a : CubeVert m → Fin m → ℝ} {z : CubeVert m → ℝ}
    (hloc : ∀ σ k, 1 - r ≤ bsign (σ k) * x σ k ∧ bsign (σ k) * x σ k ≤ 1)
    (hmono : ∀ σ τ, 0 ≤ (∑ c : Fin m, a σ c * (x σ c - x τ c)) + (z σ - z τ))
    (σ : CubeVert m) {j k : Fin m} (hjk : j ≠ k) :
    let v0 := setCoord (setCoord σ j true) k true
    let v1 := setCoord (setCoord σ j true) k false
    let v2 := setCoord (setCoord σ j false) k false
    let v3 := setCoord (setCoord σ j false) k true
    let eT := a v0 j - a v3 j
    let eB := a v1 j - a v2 j
    let eR := a v0 k - a v1 k
    let eL := a v3 k - a v2 k
    let S_F := eT + eB + eR + eL
    let A_on := |eT| + |eB| + |eR| + |eL|
    let T_on := |a v0 k - a v3 k| + |a v1 k - a v2 k| + |a v0 j - a v1 j| + |a v3 j - a v2 j|
    let L_off := ∑ c ∈ (Finset.univ.erase j).erase k,
      (|a v0 c - a v3 c| + |a v1 c - a v2 c| + |a v0 c - a v1 c| + |a v3 c - a v2 c|)
    T_on ≤ 4 * S_F + 2 * r * A_on + (2 * r + 2 * r / (1 - r)) * T_on +
      (r + 2 * r / (1 - r)) * L_off := by
  intro v0 v1 v2 v3 eT eB eR eL S_F A_on T_on L_off
  let d1 := (a v0 j - a v2 j) + (a v0 k - a v2 k)
  let d2 := (a v1 j - a v3 j) + (a v3 k - a v1 k)
  let cp := (a v0 k - a v2 k) + (a v1 j - a v3 j)
  let cm := (a v0 j - a v2 j) + (a v3 k - a v1 k)
  let lb := -(r / 2) * (A_on + T_on) - (r / 4) * L_off
  have h4 : lb ≤ d1 ∧ lb ≤ d2 ∧ lb ≤ cp ∧ lb ≤ cm :=
    two_face_diag_cycle_bounds hr0 hloc hmono σ hjk
  have hd1 : lb ≤ d1 := h4.1
  have hd2 : lb ≤ d2 := h4.2.1
  have hcp : lb ≤ cp := h4.2.2.1
  have hcm : lb ≤ cm := h4.2.2.2
  -- 5. Edge lower bounds for the 4 edges of `F`!
  let trT := |a v0 k - a v3 k| + ∑ c ∈ (Finset.univ.erase j).erase k, |a v0 c - a v3 c|
  let trB := |a v1 k - a v2 k| + ∑ c ∈ (Finset.univ.erase j).erase k, |a v1 c - a v2 c|
  let trR := |a v0 j - a v1 j| + ∑ c ∈ (Finset.univ.erase j).erase k, |a v0 c - a v1 c|
  let trL := |a v3 j - a v2 j| + ∑ c ∈ (Finset.univ.erase j).erase k, |a v3 c - a v2 c|
  have htr_sum : trT + trB + trR + trL = T_on + L_off := by
    dsimp only [trT, trB, trR, trL, T_on, L_off]
    simp only [Finset.sum_add_distrib]; ring
  have htrT_nn : 0 ≤ trT := add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have htrB_nn : 0 ≤ trB := add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have htrR_nn : 0 ≤ trR := add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have htrL_nn : 0 ≤ trL := add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hkj : k ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_univ k⟩
  have hjk' : j ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ j⟩
  have herase_comm : (Finset.univ.erase k).erase j = (Finset.univ.erase j).erase k :=
    Finset.erase_right_comm
  have heT_lb : -(r / (2 * (1 - r))) * trT ≤ eT := by
    have h := (single_edge_bounds hr0 hr1 hloc hmono (setCoord σ k true) j).1
    have hu : setCoord (setCoord σ k true) j true = v0 := setCoord_comm σ hjk.symm true true
    have hv : setCoord (setCoord σ k true) j false = v3 := setCoord_comm σ hjk.symm true false
    rw [hu, hv] at h
    rw [← Finset.add_sum_erase _ _ hkj] at h
    exact h
  have heB_lb : -(r / (2 * (1 - r))) * trB ≤ eB := by
    have h := (single_edge_bounds hr0 hr1 hloc hmono (setCoord σ k false) j).1
    have hu : setCoord (setCoord σ k false) j true = v1 := setCoord_comm σ hjk.symm false true
    have hv : setCoord (setCoord σ k false) j false = v2 := setCoord_comm σ hjk.symm false false
    rw [hu, hv] at h
    rw [← Finset.add_sum_erase _ _ hkj] at h
    exact h
  have heR_lb : -(r / (2 * (1 - r))) * trR ≤ eR := by
    have h := (single_edge_bounds hr0 hr1 hloc hmono (setCoord σ j true) k).1
    rw [← Finset.add_sum_erase _ _ hjk', herase_comm] at h
    exact h
  have heL_lb : -(r / (2 * (1 - r))) * trL ≤ eL := by
    have h := (single_edge_bounds hr0 hr1 hloc hmono (setCoord σ j false) k).1
    rw [← Finset.add_sum_erase _ _ hjk', herase_comm] at h
    exact h
  have hcoef_nn : 0 ≤ r / (2 * (1 - r)) := div_nonneg hr0 (by linarith)
  -- Each of the 4 transverse differences satisfies `2 * |t| ≤ 2 * S_F - 2 * lb + (r / (1 - r)) * (T_on + L_off)`!
  have hbound_one : ∀ t : ℝ,
      (2 * t = 2 * S_F - (d2 + cm + eT + eB + 2 * eL) ∧ 2 * (-t) = 2 * S_F - (d1 + cp + eT + eB + 2 * eR)) ∨
      (2 * t = 2 * S_F - (d2 + cm + eT + eB + 2 * eR) ∧ 2 * (-t) = 2 * S_F - (d1 + cp + eT + eB + 2 * eL)) ∨
      (2 * t = 2 * S_F - (d2 + cp + eR + eL + 2 * eB) ∧ 2 * (-t) = 2 * S_F - (d1 + cm + eR + eL + 2 * eT)) ∨
      (2 * t = 2 * S_F - (d2 + cp + eR + eL + 2 * eT) ∧ 2 * (-t) = 2 * S_F - (d1 + cm + eR + eL + 2 * eB)) →
      2 * |t| ≤ 2 * S_F - 2 * lb + (r / (1 - r)) * (T_on + L_off) := by
    intro t hcases
    have h1r_ne : (1 - r) ≠ 0 := (sub_pos.mpr hr1).ne'
    have h2coef : 2 * (r / (2 * (1 - r))) = r / (1 - r) := by field_simp [h1r_ne]
    have hpos_le : ∀ x1 : ℝ, 2 * x1 ≤ 2 * S_F - 2 * lb + (r / (1 - r)) * (T_on + L_off) →
        2 * (-x1) ≤ 2 * S_F - 2 * lb + (r / (1 - r)) * (T_on + L_off) →
        2 * |x1| ≤ 2 * S_F - 2 * lb + (r / (1 - r)) * (T_on + L_off) := fun x1 h1 h2 => by
      rcases le_total 0 x1 with hx | hx
      · rwa [abs_of_nonneg hx]
      · rw [abs_of_nonpos hx]; linarith
    have hmul_tr : (r / (1 - r)) * (T_on + L_off) =
        2 * ((r / (2 * (1 - r))) * trT) + 2 * ((r / (2 * (1 - r))) * trB) +
        2 * ((r / (2 * (1 - r))) * trR) + 2 * ((r / (2 * (1 - r))) * trL) := by
      rw [← htr_sum, ← h2coef]; ring
    have heT' : -((r / (2 * (1 - r))) * trT) ≤ eT := by linarith only [heT_lb]
    have heB' : -((r / (2 * (1 - r))) * trB) ≤ eB := by linarith only [heB_lb]
    have heR' : -((r / (2 * (1 - r))) * trR) ≤ eR := by linarith only [heR_lb]
    have heL' : -((r / (2 * (1 - r))) * trL) ≤ eL := by linarith only [heL_lb]
    have hT0 : 0 ≤ (r / (2 * (1 - r))) * trT := mul_nonneg hcoef_nn htrT_nn
    have hB0 : 0 ≤ (r / (2 * (1 - r))) * trB := mul_nonneg hcoef_nn htrB_nn
    have hR0 : 0 ≤ (r / (2 * (1 - r))) * trR := mul_nonneg hcoef_nn htrR_nn
    have hL0 : 0 ≤ (r / (2 * (1 - r))) * trL := mul_nonneg hcoef_nn htrL_nn
    refine hpos_le t ?_ ?_ <;> (
      rcases hcases with ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩ <;>
      linarith only [hA, hB, hd1, hd2, hcp, hcm, heT', heB', heR', heL', hmul_tr,
        hT0, hB0, hR0, hL0])
  have hb1 : 2 * |a v0 k - a v3 k| ≤ 2 * S_F - 2 * lb + (r / (1 - r)) * (T_on + L_off) :=
    hbound_one _ (Or.inl ⟨by dsimp only [S_F, d2, cm, eT, eB, eR, eL]; ring,
                          by dsimp only [S_F, d1, cp, eT, eB, eR, eL]; ring⟩)
  have hb2 : 2 * |a v1 k - a v2 k| ≤ 2 * S_F - 2 * lb + (r / (1 - r)) * (T_on + L_off) :=
    hbound_one _ (Or.inr (Or.inl ⟨by dsimp only [S_F, d2, cm, eT, eB, eR, eL]; ring,
                                   by dsimp only [S_F, d1, cp, eT, eB, eR, eL]; ring⟩))
  have hb3 : 2 * |a v0 j - a v1 j| ≤ 2 * S_F - 2 * lb + (r / (1 - r)) * (T_on + L_off) :=
    hbound_one _ (Or.inr (Or.inr (Or.inl ⟨by dsimp only [S_F, d2, cp, eT, eB, eR, eL]; ring,
                                           by dsimp only [S_F, d1, cm, eT, eB, eR, eL]; ring⟩)))
  have hb4 : 2 * |a v3 j - a v2 j| ≤ 2 * S_F - 2 * lb + (r / (1 - r)) * (T_on + L_off) :=
    hbound_one _ (Or.inr (Or.inr (Or.inr ⟨by dsimp only [S_F, d2, cp, eT, eB, eR, eL]; ring,
                                           by dsimp only [S_F, d1, cm, eT, eB, eR, eL]; ring⟩)))
  dsimp only [T_on, lb] at hb1 hb2 hb3 hb4 ⊢
  have h1r_ne : (1 - r) ≠ 0 := (sub_pos.mpr hr1).ne'
  have hring : 2 * r / (1 - r) = 2 * (r / (1 - r)) := by field_simp [h1r_ne]
  rw [hring]
  linarith


/-! ### Clean 2-Face Sum Definitions and Double-Counting Lemmas -/

private def sumS2 {m : ℕ} (a : CubeVert m → Fin m → ℝ) : ℝ :=
  ∑ σ : CubeVert m, ∑ j : Fin m, (a (setCoord σ j true) j - a (setCoord σ j false) j)

private def sumEalign2 {m : ℕ} (a : CubeVert m → Fin m → ℝ) : ℝ :=
  ∑ σ : CubeVert m, ∑ j : Fin m, |a (setCoord σ j true) j - a (setCoord σ j false) j|

private def sumEtrans2 {m : ℕ} (a : CubeVert m → Fin m → ℝ) : ℝ :=
  ∑ σ : CubeVert m, ∑ j : Fin m, ∑ c ∈ Finset.univ.erase j,
    |a (setCoord σ j true) c - a (setCoord σ j false) c|

private def faceTon {m : ℕ} (a : CubeVert m → Fin m → ℝ) (j k : Fin m) (σ : CubeVert m) : ℝ :=
  let v0 := setCoord (setCoord σ j true) k true
  let v1 := setCoord (setCoord σ j true) k false
  let v2 := setCoord (setCoord σ j false) k false
  let v3 := setCoord (setCoord σ j false) k true
  |a v0 k - a v3 k| + |a v1 k - a v2 k| + |a v0 j - a v1 j| + |a v3 j - a v2 j|

private def faceSF {m : ℕ} (a : CubeVert m → Fin m → ℝ) (j k : Fin m) (σ : CubeVert m) : ℝ :=
  let v0 := setCoord (setCoord σ j true) k true
  let v1 := setCoord (setCoord σ j true) k false
  let v2 := setCoord (setCoord σ j false) k false
  let v3 := setCoord (setCoord σ j false) k true
  (a v0 j - a v3 j) + (a v1 j - a v2 j) + (a v0 k - a v1 k) + (a v3 k - a v2 k)

private def faceAon {m : ℕ} (a : CubeVert m → Fin m → ℝ) (j k : Fin m) (σ : CubeVert m) : ℝ :=
  let v0 := setCoord (setCoord σ j true) k true
  let v1 := setCoord (setCoord σ j true) k false
  let v2 := setCoord (setCoord σ j false) k false
  let v3 := setCoord (setCoord σ j false) k true
  |a v0 j - a v3 j| + |a v1 j - a v2 j| + |a v0 k - a v1 k| + |a v3 k - a v2 k|

private def faceLoff {m : ℕ} (a : CubeVert m → Fin m → ℝ) (j k : Fin m) (σ : CubeVert m) : ℝ :=
  let v0 := setCoord (setCoord σ j true) k true
  let v1 := setCoord (setCoord σ j true) k false
  let v2 := setCoord (setCoord σ j false) k false
  let v3 := setCoord (setCoord σ j false) k true
  ∑ c ∈ (Finset.univ.erase j).erase k,
    (|a v0 c - a v3 c| + |a v1 c - a v2 c| + |a v0 c - a v1 c| + |a v3 c - a v2 c|)

private lemma sum_erase_swap {m : ℕ} (F : Fin m → Fin m → ℝ) :
    ∑ j : Fin m, ∑ k ∈ Finset.univ.erase j, F j k =
    ∑ k : Fin m, ∑ j ∈ Finset.univ.erase k, F j k := by
  have h1 : ∀ j : Fin m, ∑ k ∈ Finset.univ.erase j, F j k =
      ∑ k : Fin m, if k = j then 0 else F j k := fun j => by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), if_pos rfl, zero_add]
    exact Finset.sum_congr rfl fun k hk => (if_neg (Finset.mem_erase.mp hk).1).symm
  have h2 : ∀ k : Fin m, ∑ j ∈ Finset.univ.erase k, F j k =
      ∑ j : Fin m, if k = j then 0 else F j k := fun k => by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), if_pos rfl, zero_add]
    exact Finset.sum_congr rfl fun j hj => (if_neg (Finset.mem_erase.mp hj).1.symm).symm
  simp_rw [h1, h2]
  exact Finset.sum_comm

private lemma card_erase_real {m : ℕ} (hm : 1 ≤ m) (j : Fin m) :
    ((Finset.univ.erase j).card : ℝ) = (m : ℝ) - 1 := by
  rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
  rw [Nat.cast_sub hm, Nat.cast_one]

private lemma card_erase2_real {m : ℕ} (hm : 2 ≤ m) (j k : Fin m) (hkj : k ≠ j) :
    (((Finset.univ.erase j).erase k).card : ℝ) = (m : ℝ) - 2 := by
  have hk : k ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ k⟩
  rw [Finset.card_erase_of_mem hk, Finset.card_erase_of_mem (Finset.mem_univ j),
    Finset.card_univ, Fintype.card_fin]
  have : m - 1 - 1 = m - 2 := by omega
  rw [this, Nat.cast_sub hm]; norm_num

private lemma sum_faceTon_eq {m : ℕ} (a : CubeVert m → Fin m → ℝ) :
    (∑ j : Fin m, ∑ k ∈ Finset.univ.erase j, ∑ σ : CubeVert m, faceTon a j k σ) =
    4 * sumEtrans2 a := by
  let fP : Fin m → Fin m → CubeVert m → ℝ := fun j c σ =>
    |a (setCoord σ j true) c - a (setCoord σ j false) c|
  have hinner : ∀ (j : Fin m), ∀ k ∈ Finset.univ.erase j,
      (∑ σ : CubeVert m, faceTon a j k σ) =
      2 * (∑ σ : CubeVert m, fP j k σ) + 2 * (∑ σ : CubeVert m, fP k j σ) := by
    intro j k hk
    have hjk : j ≠ k := (Finset.mem_erase.mp hk).1.symm
    have hsplit : (∑ σ : CubeVert m, faceTon a j k σ) =
        (∑ σ : CubeVert m, (fP j k (setCoord σ k true) + fP j k (setCoord σ k false))) +
        (∑ σ : CubeVert m, (fP k j (setCoord σ j true) + fP k j (setCoord σ j false))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun σ _ => ?_
      dsimp only [faceTon, fP]
      rw [setCoord_comm σ hjk.symm true true, setCoord_comm σ hjk.symm true false,
        setCoord_comm σ hjk.symm false true, setCoord_comm σ hjk.symm false false]
      ring
    rw [hsplit, sum_setCoord_pair (fP j k) k, sum_setCoord_pair (fP k j) j]
  have hE : ∑ j : Fin m, ∑ k ∈ Finset.univ.erase j, ∑ σ : CubeVert m, fP j k σ = sumEtrans2 a := by
    dsimp only [sumEtrans2, fP]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_comm
  have hstep1 : (∑ j : Fin m, ∑ k ∈ Finset.univ.erase j, ∑ σ : CubeVert m, faceTon a j k σ) =
      (∑ j : Fin m, ∑ k ∈ Finset.univ.erase j, 2 * ∑ σ : CubeVert m, fP j k σ) +
      (∑ j : Fin m, ∑ k ∈ Finset.univ.erase j, 2 * ∑ σ : CubeVert m, fP k j σ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k hk => hinner j k hk
  rw [hstep1, sum_erase_swap (fun j k => 2 * ∑ σ : CubeVert m, fP k j σ)]
  have h2 : ∑ j : Fin m, ∑ k ∈ Finset.univ.erase j, 2 * ∑ σ : CubeVert m, fP j k σ =
      2 * sumEtrans2 a := by
    rw [← hE, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
  rw [h2]; ring

private lemma sum_faceSF_eq {m : ℕ} (hm : 1 ≤ m) (a : CubeVert m → Fin m → ℝ) :
    (∑ j : Fin m, ∑ k ∈ Finset.univ.erase j, ∑ σ : CubeVert m, faceSF a j k σ) =
    4 * ((m : ℝ) - 1) * sumS2 a := by
  let fS : Fin m → CubeVert m → ℝ := fun j σ =>
    a (setCoord σ j true) j - a (setCoord σ j false) j
  have hinner : ∀ (j : Fin m), ∀ k ∈ Finset.univ.erase j,
      (∑ σ : CubeVert m, faceSF a j k σ) =
      2 * (∑ σ : CubeVert m, fS j σ) + 2 * (∑ σ : CubeVert m, fS k σ) := by
    intro j k hk
    have hjk : j ≠ k := (Finset.mem_erase.mp hk).1.symm
    have hsplit : (∑ σ : CubeVert m, faceSF a j k σ) =
        (∑ σ : CubeVert m, (fS j (setCoord σ k true) + fS j (setCoord σ k false))) +
        (∑ σ : CubeVert m, (fS k (setCoord σ j true) + fS k (setCoord σ j false))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun σ _ => ?_
      dsimp only [faceSF, fS]
      rw [setCoord_comm σ hjk.symm true true, setCoord_comm σ hjk.symm true false,
        setCoord_comm σ hjk.symm false true, setCoord_comm σ hjk.symm false false]
      ring
    rw [hsplit, sum_setCoord_pair (fS j) k, sum_setCoord_pair (fS k) j]
  have hS : ∑ j : Fin m, ∑ σ : CubeVert m, fS j σ = sumS2 a := by
    dsimp only [sumS2, fS]; exact Finset.sum_comm
  have hstep1 : (∑ j : Fin m, ∑ k ∈ Finset.univ.erase j, ∑ σ : CubeVert m, faceSF a j k σ) =
      (∑ j : Fin m, ∑ k ∈ Finset.univ.erase j, 2 * ∑ σ : CubeVert m, fS j σ) +
      (∑ j : Fin m, ∑ k ∈ Finset.univ.erase j, 2 * ∑ σ : CubeVert m, fS k σ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k hk => hinner j k hk
  rw [hstep1, sum_erase_swap (fun j k => 2 * ∑ σ : CubeVert m, fS k σ)]
  have h2 : ∑ j : Fin m, ∑ _k ∈ Finset.univ.erase j, (2 * ∑ σ : CubeVert m, fS j σ) =
      2 * ((m : ℝ) - 1) * sumS2 a := by
    calc (∑ j : Fin m, ∑ _k ∈ Finset.univ.erase j, (2 * ∑ σ : CubeVert m, fS j σ))
        = ∑ j : Fin m, ((m : ℝ) - 1) * (2 * ∑ σ : CubeVert m, fS j σ) :=
          Finset.sum_congr rfl fun j _ => by rw [Finset.sum_const, nsmul_eq_mul, card_erase_real hm j]
      _ = ((m : ℝ) - 1) * (2 * ∑ j : Fin m, ∑ σ : CubeVert m, fS j σ) := by
          rw [Finset.mul_sum, Finset.mul_sum]
      _ = 2 * ((m : ℝ) - 1) * sumS2 a := by rw [hS]; ring
  rw [h2]; ring

private lemma sum_faceAon_eq {m : ℕ} (hm : 1 ≤ m) (a : CubeVert m → Fin m → ℝ) :
    (∑ j : Fin m, ∑ k ∈ Finset.univ.erase j, ∑ σ : CubeVert m, faceAon a j k σ) =
    4 * ((m : ℝ) - 1) * sumEalign2 a := by
  let fA : Fin m → CubeVert m → ℝ := fun j σ =>
    |a (setCoord σ j true) j - a (setCoord σ j false) j|
  have hinner : ∀ (j : Fin m), ∀ k ∈ Finset.univ.erase j,
      (∑ σ : CubeVert m, faceAon a j k σ) =
      2 * (∑ σ : CubeVert m, fA j σ) + 2 * (∑ σ : CubeVert m, fA k σ) := by
    intro j k hk
    have hjk : j ≠ k := (Finset.mem_erase.mp hk).1.symm
    have hsplit : (∑ σ : CubeVert m, faceAon a j k σ) =
        (∑ σ : CubeVert m, (fA j (setCoord σ k true) + fA j (setCoord σ k false))) +
        (∑ σ : CubeVert m, (fA k (setCoord σ j true) + fA k (setCoord σ j false))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun σ _ => ?_
      dsimp only [faceAon, fA]
      rw [setCoord_comm σ hjk.symm true true, setCoord_comm σ hjk.symm true false,
        setCoord_comm σ hjk.symm false true, setCoord_comm σ hjk.symm false false]
      ring
    rw [hsplit, sum_setCoord_pair (fA j) k, sum_setCoord_pair (fA k) j]
  have hA : ∑ j : Fin m, ∑ σ : CubeVert m, fA j σ = sumEalign2 a := by
    dsimp only [sumEalign2, fA]; exact Finset.sum_comm
  have hstep1 : (∑ j : Fin m, ∑ k ∈ Finset.univ.erase j, ∑ σ : CubeVert m, faceAon a j k σ) =
      (∑ j : Fin m, ∑ k ∈ Finset.univ.erase j, 2 * ∑ σ : CubeVert m, fA j σ) +
      (∑ j : Fin m, ∑ k ∈ Finset.univ.erase j, 2 * ∑ σ : CubeVert m, fA k σ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k hk => hinner j k hk
  rw [hstep1, sum_erase_swap (fun j k => 2 * ∑ σ : CubeVert m, fA k σ)]
  have h2 : ∑ j : Fin m, ∑ _k ∈ Finset.univ.erase j, (2 * ∑ σ : CubeVert m, fA j σ) =
      2 * ((m : ℝ) - 1) * sumEalign2 a := by
    calc (∑ j : Fin m, ∑ _k ∈ Finset.univ.erase j, (2 * ∑ σ : CubeVert m, fA j σ))
        = ∑ j : Fin m, ((m : ℝ) - 1) * (2 * ∑ σ : CubeVert m, fA j σ) :=
          Finset.sum_congr rfl fun j _ => by rw [Finset.sum_const, nsmul_eq_mul, card_erase_real hm j]
      _ = ((m : ℝ) - 1) * (2 * ∑ j : Fin m, ∑ σ : CubeVert m, fA j σ) := by
          rw [Finset.mul_sum, Finset.mul_sum]
      _ = 2 * ((m : ℝ) - 1) * sumEalign2 a := by rw [hA]; ring
  rw [h2]; ring

private lemma sum_faceLoff_eq {m : ℕ} (hm : 2 ≤ m) (a : CubeVert m → Fin m → ℝ) :
    (∑ j : Fin m, ∑ k ∈ Finset.univ.erase j, ∑ σ : CubeVert m, faceLoff a j k σ) =
    4 * ((m : ℝ) - 2) * sumEtrans2 a := by
  let fP : Fin m → Fin m → CubeVert m → ℝ := fun j c σ =>
    |a (setCoord σ j true) c - a (setCoord σ j false) c|
  have hinner : ∀ (j : Fin m), ∀ k ∈ Finset.univ.erase j,
      (∑ σ : CubeVert m, faceLoff a j k σ) =
      (∑ c ∈ (Finset.univ.erase j).erase k, 2 * ∑ σ : CubeVert m, fP j c σ) +
      (∑ c ∈ (Finset.univ.erase j).erase k, 2 * ∑ σ : CubeVert m, fP k c σ) := by
    intro j k hk
    have hjk : j ≠ k := (Finset.mem_erase.mp hk).1.symm
    dsimp only [faceLoff]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hsplit : (∑ σ : CubeVert m,
        let v0 := setCoord (setCoord σ j true) k true
        let v1 := setCoord (setCoord σ j true) k false
        let v2 := setCoord (setCoord σ j false) k false
        let v3 := setCoord (setCoord σ j false) k true
        (|a v0 c - a v3 c| + |a v1 c - a v2 c| + |a v0 c - a v1 c| + |a v3 c - a v2 c|)) =
        (∑ σ : CubeVert m, (fP j c (setCoord σ k true) + fP j c (setCoord σ k false))) +
        (∑ σ : CubeVert m, (fP k c (setCoord σ j true) + fP k c (setCoord σ j false))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun σ _ => ?_
      dsimp only [fP]
      rw [setCoord_comm σ hjk.symm true true, setCoord_comm σ hjk.symm true false,
        setCoord_comm σ hjk.symm false true, setCoord_comm σ hjk.symm false false]
      ring
    rw [hsplit, sum_setCoord_pair (fP j c) k, sum_setCoord_pair (fP k c) j]
  have hpart : ∀ G : Fin m → Fin m → ℝ,
      (∑ j : Fin m, ∑ k ∈ Finset.univ.erase j, ∑ c ∈ (Finset.univ.erase j).erase k, G j c) =
      ((m : ℝ) - 2) * ∑ j : Fin m, ∑ c ∈ Finset.univ.erase j, G j c := fun G => by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    have hswap_kc : (∑ k ∈ Finset.univ.erase j, ∑ c ∈ (Finset.univ.erase j).erase k, G j c) =
        ∑ c ∈ Finset.univ.erase j, ∑ _k ∈ (Finset.univ.erase j).erase c, G j c := by
      have h1 : ∀ k ∈ Finset.univ.erase j,
          ∑ c ∈ (Finset.univ.erase j).erase k, G j c =
          ∑ c ∈ Finset.univ.erase j, if c = k then 0 else G j c := fun k hk => by
        rw [← Finset.add_sum_erase _ _ hk, if_pos rfl, zero_add]
        exact Finset.sum_congr rfl fun c hc => (if_neg (Finset.mem_erase.mp hc).1).symm
      have h2 : ∀ c ∈ Finset.univ.erase j,
          ∑ _k ∈ (Finset.univ.erase j).erase c, G j c =
          ∑ k ∈ Finset.univ.erase j, if c = k then 0 else G j c := fun c hc => by
        rw [← Finset.add_sum_erase _ _ hc, if_pos rfl, zero_add]
        exact Finset.sum_congr rfl fun k hk => (if_neg (Finset.mem_erase.mp hk).1.symm).symm
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      exact Finset.sum_congr rfl fun c hc => (h2 c hc).symm
    rw [hswap_kc]
    refine Finset.sum_congr rfl fun c hc => ?_
    rw [Finset.sum_const, nsmul_eq_mul, card_erase2_real hm j c (Finset.mem_erase.mp hc).1]
  have hE : ∑ j : Fin m, ∑ c ∈ Finset.univ.erase j, ∑ σ : CubeVert m, fP j c σ = sumEtrans2 a := by
    dsimp only [sumEtrans2, fP]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_comm
  have hstep1 : (∑ j : Fin m, ∑ k ∈ Finset.univ.erase j, ∑ σ : CubeVert m, faceLoff a j k σ) =
      (∑ j : Fin m, ∑ k ∈ Finset.univ.erase j,
        ∑ c ∈ (Finset.univ.erase j).erase k, 2 * ∑ σ : CubeVert m, fP j c σ) +
      (∑ j : Fin m, ∑ k ∈ Finset.univ.erase j,
        ∑ c ∈ (Finset.univ.erase j).erase k, 2 * ∑ σ : CubeVert m, fP k c σ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k hk => hinner j k hk
  have hstep2 : (∑ j : Fin m, ∑ k ∈ Finset.univ.erase j,
      ∑ c ∈ (Finset.univ.erase j).erase k, 2 * ∑ σ : CubeVert m, fP k c σ) =
      ∑ k : Fin m, ∑ j ∈ Finset.univ.erase k,
        ∑ c ∈ (Finset.univ.erase k).erase j, 2 * ∑ σ : CubeVert m, fP k c σ := by
    rw [sum_erase_swap]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.erase_right_comm]
  rw [hstep1, hstep2, hpart (fun j c => 2 * ∑ σ : CubeVert m, fP j c σ)]
  have h2 : ∑ j : Fin m, ∑ c ∈ Finset.univ.erase j, (2 * ∑ σ : CubeVert m, fP j c σ) =
      2 * sumEtrans2 a := by
    rw [← hE, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
  rw [h2]; ring

/-! ### Global Step 2 Coercivity Theorem on `Q_m` for ALL `m ≥ 1` -/

/-- **All-Dimension Step 2 Coercivity (`Q_m` Cyclic Monotonicity)**:
For every `m` and `r ∈ [0, 1)` satisfying the linear-in-`1/m` contraction condition
`1 - (3 * m - 1) * r - (m - 2) * r ^ 2 > 0` (when `2 ≤ m`), if localized points
`x : Q_m → ℝᵐ`, heights `z : Q_m → ℝ`, and slopes `a : Q_m → ℝᵐ` satisfy cyclic monotonicity,
then `S = ∑_{σ ∈ Q_m} ∑_{k} σ_k * a_k(σ) ≥ 0`, and `S = 0` forces `a` to be constant across all
`2^m` vertices of `Q_m`. -/
theorem hypercube_cyclic_mono_coercive {m : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hcontract : 2 ≤ m → 0 < 1 - (3 * (m : ℝ) - 1) * r - ((m : ℝ) - 2) * r ^ 2)
    {x a : CubeVert m → Fin m → ℝ} {z : CubeVert m → ℝ}
    (hloc : ∀ σ k, 1 - r ≤ bsign (σ k) * x σ k ∧ bsign (σ k) * x σ k ≤ 1)
    (hmono : ∀ σ τ, 0 ≤ (∑ c : Fin m, a σ c * (x σ c - x τ c)) + (z σ - z τ)) :
    let S := ∑ σ : CubeVert m, ∑ k : Fin m, bsign (σ k) * a σ k
    0 ≤ S ∧ (S = 0 → ∀ σ τ : CubeVert m, ∀ k : Fin m, a σ k = a τ k) := by
  intro S
  have hS₂_eq : sumS2 a = 2 * S := by
    dsimp only [sumS2, S]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => sum_edge_diff_eq_two_mul a j
  have hE_align_nn : 0 ≤ sumEalign2 a :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hE_trans_nn : 0 ≤ sumEtrans2 a :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hE_align_le : sumEalign2 a ≤ sumS2 a + (r / (1 - r)) * sumEtrans2 a := by
    dsimp only [sumEalign2, sumS2, sumEtrans2]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun σ _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => (single_edge_bounds hr0 hr1 hloc hmono σ j).2
  have hconst_of_zero : sumEalign2 a = 0 → sumEtrans2 a = 0 →
      ∀ σ τ : CubeVert m, ∀ k : Fin m, a σ k = a τ k := by
    intro hEa0 hEt0
    have hstep_flip : ∀ (σ : CubeVert m) (j k : Fin m), a σ k = a (flipCoord σ j) k := by
      intro σ j k
      have hdiff0 : |a (setCoord σ j true) k - a (setCoord σ j false) k| = 0 := by
        by_cases hkj : k = j
        · subst hkj
          have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ =>
            Finset.sum_nonneg fun _ _ => abs_nonneg _)).mp hEa0 σ (Finset.mem_univ σ)
          exact (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => abs_nonneg _)).mp h1 k (Finset.mem_univ k)
        · have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ =>
            Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)).mp hEt0 σ (Finset.mem_univ σ)
          have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ =>
            Finset.sum_nonneg fun _ _ => abs_nonneg _)).mp h1 j (Finset.mem_univ j)
          exact (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => abs_nonneg _)).mp h2 k
            (Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ k⟩)
      have heq_tf : a (setCoord σ j true) k = a (setCoord σ j false) k :=
        sub_eq_zero.mp (abs_eq_zero.mp hdiff0)
      cases h : σ j
      · have h1 : setCoord σ j false = σ := by
          ext i; by_cases hij : i = j
          · subst hij; simp [setCoord, h]
          · simp [setCoord, hij]
        have h2 : setCoord σ j true = flipCoord σ j := by
          ext i; by_cases hij : i = j
          · subst hij; simp [setCoord, flipCoord, h]
          · simp [setCoord, flipCoord, hij]
        calc a σ k = a (setCoord σ j false) k := by rw [h1]
          _ = a (setCoord σ j true) k := heq_tf.symm
          _ = a (flipCoord σ j) k := by rw [h2]
      · have h1 : setCoord σ j true = σ := by
          ext i; by_cases hij : i = j
          · subst hij; simp [setCoord, h]
          · simp [setCoord, hij]
        have h2 : setCoord σ j false = flipCoord σ j := by
          ext i; by_cases hij : i = j
          · subst hij; simp [setCoord, flipCoord, h]
          · simp [setCoord, flipCoord, hij]
        calc a σ k = a (setCoord σ j true) k := by rw [h1]
          _ = a (setCoord σ j false) k := heq_tf
          _ = a (flipCoord σ j) k := by rw [h2]
    have hpref : ∀ p : ℕ, p ≤ m → ∀ (σ τ : CubeVert m),
        (∀ i : Fin m, p ≤ i.val → σ i = τ i) → ∀ k : Fin m, a σ k = a τ k := by
      intro p hp
      induction p with
      | zero =>
        intro σ τ hEq k
        have : σ = τ := by ext i; exact hEq i (Nat.zero_le _)
        rw [this]
      | succ p ih =>
        intro σ τ hEq k
        have hp_lt : p < m := Nat.lt_of_succ_le hp
        let j : Fin m := ⟨p, hp_lt⟩
        have hjval : j.val = p := rfl
        by_cases hσj : σ j = τ j
        · exact ih (Nat.le_of_lt hp_lt) σ τ (fun i hi => by
            by_cases hip : i.val = p
            · have : i = j := Fin.ext hip; rwa [this]
            · exact hEq i (by omega)) k
        · rw [hstep_flip σ j k]
          refine ih (Nat.le_of_lt hp_lt) (flipCoord σ j) τ (fun i hi => ?_) k
          by_cases hip : i.val = p
          · have hij : i = j := Fin.ext hip
            subst hij
            simp only [flipCoord, Function.update_self]
            cases h1 : σ j <;> cases h2 : τ j <;> simp_all
          · have hij : i ≠ j := fun h => by subst h; omega
            simp only [flipCoord, Function.update_of_ne hij]
            exact hEq i (by omega)
    intro σ τ k
    exact hpref m (le_refl m) σ τ (fun i hi => absurd i.isLt (Nat.not_lt.mpr hi)) k
  by_cases hm2 : m < 2
  · have hEt0 : sumEtrans2 a = 0 := by
      refine Finset.sum_eq_zero fun σ _ => Finset.sum_eq_zero fun j _ =>
        Finset.sum_eq_zero fun c hc => ?_
      have hcj : c ≠ j := (Finset.mem_erase.mp hc).1
      exfalso; exact hcj (Fin.ext (by omega))
    rw [hEt0, mul_zero, add_zero] at hE_align_le
    have hS₂_nn : 0 ≤ sumS2 a := le_trans hE_align_nn hE_align_le
    refine ⟨by linarith, fun hS0 => ?_⟩
    have hEa0 : sumEalign2 a = 0 := le_antisymm (by linarith) hE_align_nn
    exact hconst_of_zero hEa0 hEt0
  · push Not at hm2
    have hface_sum :
        (∑ j : Fin m, ∑ k ∈ Finset.univ.erase j, ∑ σ : CubeVert m, faceTon a j k σ) ≤
        4 * (∑ j : Fin m, ∑ k ∈ Finset.univ.erase j, ∑ σ : CubeVert m, faceSF a j k σ) +
        2 * r * (∑ j : Fin m, ∑ k ∈ Finset.univ.erase j, ∑ σ : CubeVert m, faceAon a j k σ) +
        (2 * r + 2 * r / (1 - r)) *
          (∑ j : Fin m, ∑ k ∈ Finset.univ.erase j, ∑ σ : CubeVert m, faceTon a j k σ) +
        (r + 2 * r / (1 - r)) *
          (∑ j : Fin m, ∑ k ∈ Finset.univ.erase j, ∑ σ : CubeVert m, faceLoff a j k σ) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun σ _ => ?_
      have hjk : j ≠ k := (Finset.mem_erase.mp hk).1.symm
      exact two_face_transverse_bound hr0 hr1 hloc hmono σ hjk
    rw [sum_faceTon_eq a, sum_faceSF_eq (by omega) a, sum_faceAon_eq (by omega) a,
      sum_faceLoff_eq hm2 a] at hface_sum
    have hmaster : sumEtrans2 a ≤ 4 * ((m : ℝ) - 1) * sumS2 a + 2 * r * ((m : ℝ) - 1) * sumEalign2 a +
        (2 * r + 2 * r / (1 - r)) * sumEtrans2 a +
        (r + 2 * r / (1 - r)) * ((m : ℝ) - 2) * sumEtrans2 a := by linarith
    have hm1_nn : (0 : ℝ) ≤ (m : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
      linarith
    have h2rm1_nn : 0 ≤ 2 * r * ((m : ℝ) - 1) := by positivity
    have helim : sumEtrans2 a ≤ (4 * ((m : ℝ) - 1) + 2 * r * ((m : ℝ) - 1)) * sumS2 a +
        (2 * r * ((m : ℝ) - 1) * (r / (1 - r)) + (2 * r + 2 * r / (1 - r)) +
          (r + 2 * r / (1 - r)) * ((m : ℝ) - 2)) * sumEtrans2 a := by
      nlinarith [hmaster, hE_align_le, h2rm1_nn]
    have h1r : 0 < 1 - r := sub_pos.mpr hr1
    have h1r_ne : 1 - r ≠ 0 := h1r.ne'
    have hcoeff_id : (1 - r) * (1 - (2 * r * ((m : ℝ) - 1) * (r / (1 - r)) +
        (2 * r + 2 * r / (1 - r)) + (r + 2 * r / (1 - r)) * ((m : ℝ) - 2))) =
        1 - (3 * (m : ℝ) - 1) * r - ((m : ℝ) - 2) * r ^ 2 := by
      field_simp [h1r_ne]; ring
    have hgap_pos : 0 < 1 - (2 * r * ((m : ℝ) - 1) * (r / (1 - r)) +
        (2 * r + 2 * r / (1 - r)) + (r + 2 * r / (1 - r)) * ((m : ℝ) - 2)) := by
      have hpos := hcontract hm2
      nlinarith
    have hCS_pos : 0 < 4 * ((m : ℝ) - 1) + 2 * r * ((m : ℝ) - 1) := by
      have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
      nlinarith
    have hfinal : (1 - (2 * r * ((m : ℝ) - 1) * (r / (1 - r)) +
        (2 * r + 2 * r / (1 - r)) + (r + 2 * r / (1 - r)) * ((m : ℝ) - 2))) * sumEtrans2 a ≤
        (4 * ((m : ℝ) - 1) + 2 * r * ((m : ℝ) - 1)) * sumS2 a := by linarith
    have hS₂_nn : 0 ≤ sumS2 a := by nlinarith
    refine ⟨by linarith, fun hS0 => ?_⟩
    have hS₂0 : sumS2 a = 0 := by linarith
    have hEt0 : sumEtrans2 a = 0 := le_antisymm (by nlinarith) hE_trans_nn
    have hEa0 : sumEalign2 a = 0 := le_antisymm (by
      rw [hS₂0, hEt0, mul_zero, add_zero] at hE_align_le; exact hE_align_le) hE_align_nn
    exact hconst_of_zero hEa0 hEt0

end Step2
end HadwigerNd
