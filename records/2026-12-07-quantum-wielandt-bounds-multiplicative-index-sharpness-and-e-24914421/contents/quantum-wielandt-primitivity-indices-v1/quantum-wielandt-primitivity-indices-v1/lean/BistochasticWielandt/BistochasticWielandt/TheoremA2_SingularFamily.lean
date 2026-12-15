import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Theorem A2: All-Dimension Completely Singular Bistochastic Kraus Family (`D ≥ 3`)

Formalizes Theorem A2 of `AMPLIFICATION_REPORT.md` for every abstract dimension `D ≥ 3`
(both odd and even): the explicit 3-Kraus family
`singKraus D α = shiftMat D * blockSkew D α` (`α : Fin 3`) satisfies:
1. `singularFamily_bistochastic`: `∑ α, (singKraus D α)ᴴ * singKraus D α = 1` and
   `∑ α, singKraus D α * (singKraus D α)ᴴ = 1` (exact bistochasticity).
2. `singularFamily_completely_singular`: for EVERY `c : Fin 3 → ℂ`,
   `Matrix.det (∑ α, c α • singKraus D α) = 0` (the entire Kraus span is completely singular,
   showing that Theorem A1's strict-growth law genuinely extends beyond invertible-element
   hypotheses in every dimension `D ≥ 3`).
-/

open scoped BigOperators Matrix

namespace BistochasticWielandt

/-- Cyclic shift permutation matrix `S_D` on `Fin D`. -/
def shiftMat (D : ℕ) : Matrix (Fin D) (Fin D) ℂ :=
  Matrix.of fun i j ↦ if i.val = (j.val + 1) % D then 1 else 0

lemma shiftMat_conjTranspose_mul (D : ℕ) : (shiftMat D)ᴴ * shiftMat D = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have h1 : ∀ k : Fin D, (shiftMat D)ᴴ i k * shiftMat D k j =
      if k.val = (i.val + 1) % D ∧ k.val = (j.val + 1) % D then 1 else 0 := by
    intro k
    simp only [shiftMat, Matrix.conjTranspose_apply, Matrix.of_apply]
    by_cases hki : k.val = (i.val + 1) % D <;> by_cases hkj : k.val = (j.val + 1) % D <;>
      simp [hki, hkj]
  simp_rw [h1]
  by_cases hij : i = j
  · subst hij
    have hD : 0 < D := Nat.pos_of_ne_zero (fun h ↦ by subst h; exact Fin.elim0 i)
    let k0 : Fin D := ⟨(i.val + 1) % D, Nat.mod_lt _ hD⟩
    rw [if_pos rfl, Finset.sum_eq_single k0]
    · simp [k0]
    · intro k _ hk
      have hne : k.val ≠ (i.val + 1) % D := fun heq ↦ hk (Fin.ext heq)
      simp [hne]
    · intro hmem; exact absurd (Finset.mem_univ k0) hmem
  · rw [if_neg hij]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    split_ifs with h
    · exfalso
      rcases h with ⟨hki, hkj⟩
      have hmod : (i.val + 1) % D = (j.val + 1) % D := hki.symm.trans hkj
      have hi : i.val < D := i.isLt
      have hj : j.val < D := j.isLt
      have hval : i.val = j.val := by
        by_cases hi1 : i.val + 1 < D <;> by_cases hj1 : j.val + 1 < D
        · rw [Nat.mod_eq_of_lt hi1, Nat.mod_eq_of_lt hj1] at hmod; omega
        · have hjD : j.val + 1 = D := by omega
          rw [Nat.mod_eq_of_lt hi1, hjD, Nat.mod_self] at hmod; omega
        · have hiD : i.val + 1 = D := by omega
          rw [hiD, Nat.mod_self, Nat.mod_eq_of_lt hj1] at hmod; omega
        · omega
      exact hij (Fin.ext hval)
    · rfl

lemma shiftMat_mul_conjTranspose (D : ℕ) : shiftMat D * (shiftMat D)ᴴ = 1 :=
  mul_eq_one_comm.mp (shiftMat_conjTranspose_mul D)

/-- Standard skew-symmetric `3 × 3` basis embedded in top-left of `M_D(ℂ)`, with `I_{D-3}`
on coordinates `≥ 3`, scaled by `1/√2` and `1/√3` respectively. -/
noncomputable def blockSkew (D : ℕ) (α : Fin 3) : Matrix (Fin D) (Fin D) ℂ :=
  let s2 : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
  let s3 : ℂ := ((Real.sqrt 3 : ℝ) : ℂ)⁻¹
  Matrix.of fun i j ↦
    if 3 ≤ i.val ∧ i = j then s3
    else match α with
      | ⟨0, _⟩ => if i.val = 0 ∧ j.val = 1 then s2 else if i.val = 1 ∧ j.val = 0 then -s2 else 0
      | ⟨1, _⟩ => if i.val = 0 ∧ j.val = 2 then s2 else if i.val = 2 ∧ j.val = 0 then -s2 else 0
      | ⟨2, _⟩ => if i.val = 1 ∧ j.val = 2 then s2 else if i.val = 2 ∧ j.val = 1 then -s2 else 0

/-- All-dimension (`D ≥ 3`) completely singular 3-Kraus bistochastic family `singKraus D α`. -/
noncomputable def singKraus (D : ℕ) (α : Fin 3) : Matrix (Fin D) (Fin D) ℂ :=
  shiftMat D * blockSkew D α

lemma blockSkew_apply_of_ge3 {D : ℕ} (α : Fin 3) {i j : Fin D} (hi : 3 ≤ i.val) (hne : i ≠ j) :
    blockSkew D α i j = 0 := by
  fin_cases α <;> simp only [blockSkew, Matrix.of_apply] <;>
  · rw [if_neg (fun h ↦ hne h.2)]
    split_ifs <;> first | rfl | omega

lemma blockSkew_apply_of_ge3_right {D : ℕ} (α : Fin 3) {i j : Fin D} (hj : 3 ≤ j.val)
    (hne : i ≠ j) : blockSkew D α i j = 0 := by
  fin_cases α <;> simp only [blockSkew, Matrix.of_apply] <;>
  · rw [if_neg (fun h ↦ hne h.2)]
    split_ifs <;> first | rfl | omega

lemma blockSkew_apply_diag_ge3 {D : ℕ} (α : Fin 3) {i : Fin D} (hi : 3 ≤ i.val) :
    blockSkew D α i i = ((Real.sqrt 3 : ℝ) : ℂ)⁻¹ := by
  simp [blockSkew, hi]

lemma sqrt2_inv_mul :
    (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

lemma sqrt3_inv_mul :
    (((Real.sqrt 3 : ℝ) : ℂ)⁻¹) * (((Real.sqrt 3 : ℝ) : ℂ)⁻¹) = (3 : ℂ)⁻¹ := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  norm_num

lemma blockSkew_conjTranspose_mul_self (D : ℕ) (hD : 3 ≤ D) :
    ∑ α : Fin 3, (blockSkew D α)ᴴ * blockSkew D α = 1 := by
  have h2 : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = (2 : ℂ)⁻¹ := sqrt2_inv_mul
  have h3 : (((Real.sqrt 3 : ℝ) : ℂ)⁻¹) * (((Real.sqrt 3 : ℝ) : ℂ)⁻¹) = (3 : ℂ)⁻¹ := sqrt3_inv_mul
  have hstar2 : star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
    simp [Complex.star_def]
  have hstar3 : star (((Real.sqrt 3 : ℝ) : ℂ)⁻¹) = ((Real.sqrt 3 : ℝ) : ℂ)⁻¹ := by
    simp [Complex.star_def]
  ext i j
  rw [Matrix.sum_apply, Fin.sum_univ_three, Matrix.one_apply]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  let e0 : Fin D := ⟨0, by omega⟩
  let e1 : Fin D := ⟨1, by omega⟩
  let e2 : Fin D := ⟨2, by omega⟩
  by_cases hi3 : 3 ≤ i.val
  · have hterm : ∀ α : Fin 3,
        ∑ k : Fin D, star (blockSkew D α k i) * blockSkew D α k j =
          if i = j then (3 : ℂ)⁻¹ else 0 := by
      intro α
      rw [Finset.sum_eq_single i]
      · by_cases hij : i = j
        · subst hij
          rw [blockSkew_apply_diag_ge3 α hi3, hstar3, h3, if_pos rfl]
        · rw [blockSkew_apply_of_ge3 α hi3 hij, mul_zero, if_neg hij]
      · intro k _ hki
        rw [blockSkew_apply_of_ge3_right α hi3 hki, star_zero, zero_mul]
      · intro hmem; exact absurd (Finset.mem_univ i) hmem
    simp_rw [hterm]
    split_ifs <;> ring
  · have hsum0 : ∑ k : Fin D, star (blockSkew D 0 k i) * blockSkew D 0 k j =
        (if i.val = 0 ∧ j.val = 0 then (2 : ℂ)⁻¹ else if i.val = 1 ∧ j.val = 1 then (2 : ℂ)⁻¹ else 0) := by
      have hi_cases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
      rcases hi_cases with hi0 | hi1 | hi2
      · rw [Finset.sum_eq_single e1]
        · by_cases hj0 : j.val = 0
          · simp [blockSkew, e1, hi0, hj0, hstar2, h2]
          · simp [blockSkew, e1, hi0, hj0]
        · intro k _ hke1
          have hk1 : k.val ≠ 1 := fun h ↦ hke1 (Fin.ext h)
          by_cases hk3 : 3 ≤ k.val
          · have hki : k ≠ i := fun h ↦ by omega
            rw [blockSkew_apply_of_ge3 0 hk3 hki, star_zero, zero_mul]
          · simp [blockSkew, hi0, hk1, hk3]
        · intro h; exact absurd (Finset.mem_univ e1) h
      · rw [Finset.sum_eq_single e0]
        · by_cases hj1 : j.val = 1
          · simp [blockSkew, e0, hi1, hj1, hstar2, h2]
          · simp [blockSkew, e0, hi1, hj1]
        · intro k _ hke0
          have hk0 : k.val ≠ 0 := fun h ↦ hke0 (Fin.ext h)
          by_cases hk3 : 3 ≤ k.val
          · have hki : k ≠ i := fun h ↦ by omega
            rw [blockSkew_apply_of_ge3 0 hk3 hki, star_zero, zero_mul]
          · simp [blockSkew, hi1, hk0, hk3]
        · intro h; exact absurd (Finset.mem_univ e0) h
      · rw [Finset.sum_eq_zero]
        · simp [hi2]
        · intro k _
          by_cases hk3 : 3 ≤ k.val
          · have hki : k ≠ i := fun h ↦ by omega
            rw [blockSkew_apply_of_ge3 0 hk3 hki, star_zero, zero_mul]
          · simp [blockSkew, hi2, hk3]
    have hsum1 : ∑ k : Fin D, star (blockSkew D 1 k i) * blockSkew D 1 k j =
        (if i.val = 0 ∧ j.val = 0 then (2 : ℂ)⁻¹ else if i.val = 2 ∧ j.val = 2 then (2 : ℂ)⁻¹ else 0) := by
      have hi_cases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
      rcases hi_cases with hi0 | hi1 | hi2
      · rw [Finset.sum_eq_single e2]
        · by_cases hj0 : j.val = 0
          · simp [blockSkew, e2, hi0, hj0, hstar2, h2]
          · simp [blockSkew, e2, hi0, hj0]
        · intro k _ hke2
          have hk2 : k.val ≠ 2 := fun h ↦ hke2 (Fin.ext h)
          by_cases hk3 : 3 ≤ k.val
          · have hki : k ≠ i := fun h ↦ by omega
            rw [blockSkew_apply_of_ge3 1 hk3 hki, star_zero, zero_mul]
          · simp [blockSkew, hi0, hk2, hk3]
        · intro h; exact absurd (Finset.mem_univ e2) h
      · rw [Finset.sum_eq_zero]
        · simp [hi1]
        · intro k _
          by_cases hk3 : 3 ≤ k.val
          · have hki : k ≠ i := fun h ↦ by omega
            rw [blockSkew_apply_of_ge3 1 hk3 hki, star_zero, zero_mul]
          · simp [blockSkew, hi1, hk3]
      · rw [Finset.sum_eq_single e0]
        · by_cases hj2 : j.val = 2
          · simp [blockSkew, e0, hi2, hj2, hstar2, h2]
          · simp [blockSkew, e0, hi2, hj2]
        · intro k _ hke0
          have hk0 : k.val ≠ 0 := fun h ↦ hke0 (Fin.ext h)
          by_cases hk3 : 3 ≤ k.val
          · have hki : k ≠ i := fun h ↦ by omega
            rw [blockSkew_apply_of_ge3 1 hk3 hki, star_zero, zero_mul]
          · simp [blockSkew, hi2, hk0, hk3]
        · intro h; exact absurd (Finset.mem_univ e0) h
    have hsum2 : ∑ k : Fin D, star (blockSkew D 2 k i) * blockSkew D 2 k j =
        (if i.val = 1 ∧ j.val = 1 then (2 : ℂ)⁻¹ else if i.val = 2 ∧ j.val = 2 then (2 : ℂ)⁻¹ else 0) := by
      have hi_cases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
      rcases hi_cases with hi0 | hi1 | hi2
      · rw [Finset.sum_eq_zero]
        · simp [hi0]
        · intro k _
          by_cases hk3 : 3 ≤ k.val
          · have hki : k ≠ i := fun h ↦ by omega
            rw [blockSkew_apply_of_ge3 2 hk3 hki, star_zero, zero_mul]
          · simp [blockSkew, hi0, hk3]
      · rw [Finset.sum_eq_single e2]
        · by_cases hj1 : j.val = 1
          · simp [blockSkew, e2, hi1, hj1, hstar2, h2]
          · simp [blockSkew, e2, hi1, hj1]
        · intro k _ hke2
          have hk2 : k.val ≠ 2 := fun h ↦ hke2 (Fin.ext h)
          by_cases hk3 : 3 ≤ k.val
          · have hki : k ≠ i := fun h ↦ by omega
            rw [blockSkew_apply_of_ge3 2 hk3 hki, star_zero, zero_mul]
          · simp [blockSkew, hi1, hk2, hk3]
        · intro h; exact absurd (Finset.mem_univ e2) h
      · rw [Finset.sum_eq_single e1]
        · by_cases hj2 : j.val = 2
          · simp [blockSkew, e1, hi2, hj2, hstar2, h2]
          · simp [blockSkew, e1, hi2, hj2]
        · intro k _ hke1
          have hk1 : k.val ≠ 1 := fun h ↦ hke1 (Fin.ext h)
          by_cases hk3 : 3 ≤ k.val
          · have hki : k ≠ i := fun h ↦ by omega
            rw [blockSkew_apply_of_ge3 2 hk3 hki, star_zero, zero_mul]
          · simp [blockSkew, hi2, hk1, hk3]
        · intro h; exact absurd (Finset.mem_univ e1) h
    rw [hsum0, hsum1, hsum2]
    have hi_cases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
    by_cases hij : i = j
    · subst hij
      rcases hi_cases with h | h | h <;> simp [h] <;> ring
    · have hne : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
      rcases hi_cases with h | h | h <;> simp [hij, h] <;> omega

lemma blockSkew_normal (D : ℕ) (α : Fin 3) :
    blockSkew D α * (blockSkew D α)ᴴ = (blockSkew D α)ᴴ * blockSkew D α := by
  have hanti : ∀ i j : Fin D, (blockSkew D α)ᴴ i j =
      if 3 ≤ i.val ∧ i = j then blockSkew D α i j else -blockSkew D α i j := by
    intro i j
    by_cases h3 : 3 ≤ i.val ∧ i = j
    · rcases h3 with ⟨hi3, rfl⟩
      rw [if_pos ⟨hi3, rfl⟩, Matrix.conjTranspose_apply, blockSkew_apply_diag_ge3 α hi3]
      simp [Complex.star_def]
    · rw [if_neg h3]
      by_cases hi3 : 3 ≤ i.val
      · have hne : i ≠ j := fun h ↦ h3 ⟨hi3, h⟩
        rw [Matrix.conjTranspose_apply, blockSkew_apply_of_ge3_right α hi3 (Ne.symm hne),
          blockSkew_apply_of_ge3 α hi3 hne, star_zero, neg_zero]
      · by_cases hj3 : 3 ≤ j.val
        · have hne : i ≠ j := fun h ↦ hi3 (h ▸ hj3)
          rw [Matrix.conjTranspose_apply, blockSkew_apply_of_ge3 α hj3 (Ne.symm hne),
            blockSkew_apply_of_ge3_right α hj3 hne, star_zero, neg_zero]
        · fin_cases α <;>
          · simp only [blockSkew, Matrix.conjTranspose_apply, Matrix.of_apply, hi3, hj3,
              false_and, ↓reduceIte]
            split_ifs <;> simp [Complex.star_def] <;> omega
  ext i j
  simp only [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hanti k j, hanti i k]
  by_cases hi : 3 ≤ i.val
  · by_cases hik : i = k
    · subst hik
      by_cases hkj : i = j
      · subst hkj; simp [hi]
      · rw [if_neg (fun h ↦ hkj h.2), if_pos ⟨hi, rfl⟩, blockSkew_apply_of_ge3 α hi hkj]
        simp
    · rw [blockSkew_apply_of_ge3 α hi hik]
      simp
  · have hni : ¬ (3 ≤ i.val ∧ i = k) := fun h ↦ hi h.1
    rw [if_neg hni]
    by_cases hk : 3 ≤ k.val
    · have hik : i ≠ k := fun h ↦ hi (h ▸ hk)
      rw [blockSkew_apply_of_ge3_right α hk hik]
      simp
    · have hnk : ¬ (3 ≤ k.val ∧ k = j) := fun h ↦ hk h.1
      rw [if_neg hnk]
      ring

/-- **Theorem A2 (Part 1 — Bistochasticity):** For every `D ≥ 3`, `singKraus D` defines a
bistochastic 3-Kraus quantum channel on `M_D(ℂ)`. -/
theorem singularFamily_bistochastic (D : ℕ) (hD : 3 ≤ D) :
    (∑ α : Fin 3, (singKraus D α)ᴴ * singKraus D α = 1) ∧
    (∑ α : Fin 3, singKraus D α * (singKraus D α)ᴴ = 1) := by
  constructor
  · have h1 : ∀ α : Fin 3, (singKraus D α)ᴴ * singKraus D α =
        (blockSkew D α)ᴴ * blockSkew D α := fun α ↦ by
      simp only [singKraus, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (shiftMat D)ᴴ (shiftMat D), shiftMat_conjTranspose_mul,
        Matrix.one_mul]
    simp_rw [h1]
    exact blockSkew_conjTranspose_mul_self D hD
  · have h2 : ∀ α : Fin 3, singKraus D α * (singKraus D α)ᴴ =
        shiftMat D * ((blockSkew D α)ᴴ * blockSkew D α) * (shiftMat D)ᴴ := fun α ↦ by
      simp only [singKraus, Matrix.conjTranspose_mul]
      calc shiftMat D * blockSkew D α * ((blockSkew D α)ᴴ * (shiftMat D)ᴴ)
          = shiftMat D * (blockSkew D α * (blockSkew D α)ᴴ) * (shiftMat D)ᴴ := by
            simp only [Matrix.mul_assoc]
        _ = shiftMat D * ((blockSkew D α)ᴴ * blockSkew D α) * (shiftMat D)ᴴ := by
            rw [blockSkew_normal D α]
    simp_rw [h2]
    rw [← Finset.sum_mul, ← Finset.mul_sum, blockSkew_conjTranspose_mul_self D hD,
      Matrix.mul_one, shiftMat_mul_conjTranspose]

/-- Elementary helper: if `B *ᵥ v = 0` for a nonzero vector `v`, then `B.det = 0`. -/
lemma det_eq_zero_of_mulVec_eq_zero {n : Type*} [Fintype n] [DecidableEq n]
    {B : Matrix n n ℂ} {v : n → ℂ} (hv : v ≠ 0) (hBv : B *ᵥ v = 0) : B.det = 0 := by
  have h1 : B.det • v = 0 := by
    calc B.det • v
        = (B.det • (1 : Matrix n n ℂ)) *ᵥ v := by simp [Matrix.smul_mulVec]
      _ = (B.adjugate * B) *ᵥ v := by rw [Matrix.adjugate_mul]
      _ = B.adjugate *ᵥ (B *ᵥ v) := by rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [hBv, Matrix.mulVec_zero]
  exact (smul_eq_zero.mp h1).resolve_right hv

/-- **Theorem A2 (Part 2 — Completely Singular Kraus Span):** For every `D ≥ 3` and every linear
combination `c : Fin 3 → ℂ`, `det(∑ α, c α • singKraus D α) = 0`. -/
theorem singularFamily_completely_singular (D : ℕ) (hD : 3 ≤ D) (c : Fin 3 → ℂ) :
    Matrix.det (∑ α : Fin 3, c α • singKraus D α) = 0 := by
  let B : Matrix (Fin D) (Fin D) ℂ := ∑ α : Fin 3, c α • blockSkew D α
  have hfac : ∑ α : Fin 3, c α • singKraus D α = shiftMat D * B := by
    simp only [B, singKraus, Matrix.mul_sum, Matrix.mul_smul]
  rw [hfac, Matrix.det_mul]
  suffices hdetB : B.det = 0 by rw [hdetB, mul_zero]
  by_cases hc : c 0 = 0 ∧ c 1 = 0 ∧ c 2 = 0
  · rcases hc with ⟨hc0, hc1, hc2⟩
    have hB0 : B = 0 := by
      simp [B, Fin.sum_univ_three, hc0, hc1, hc2]
    have : Nonempty (Fin D) := ⟨⟨0, by omega⟩⟩
    rw [hB0, Matrix.det_zero]
  · let v : Fin D → ℂ := fun j ↦
      if j.val = 0 then c 2 else if j.val = 1 then -c 1 else if j.val = 2 then c 0 else 0
    have hv_ne : v ≠ 0 := by
      intro hv0
      apply hc
      have h0 : v ⟨0, by omega⟩ = 0 := congrFun hv0 ⟨0, by omega⟩
      have h1 : v ⟨1, by omega⟩ = 0 := congrFun hv0 ⟨1, by omega⟩
      have h2 : v ⟨2, by omega⟩ = 0 := congrFun hv0 ⟨2, by omega⟩
      simp [v] at h0 h1 h2
      exact ⟨h2, h1, h0⟩
    have hBv : B *ᵥ v = 0 := by
      ext i
      rw [Matrix.mulVec, dotProduct]
      simp only [Pi.zero_apply]
      let e0 : Fin D := ⟨0, by omega⟩
      let e1 : Fin D := ⟨1, by omega⟩
      let e2 : Fin D := ⟨2, by omega⟩
      have hsupp : ∑ j : Fin D, B i j * v j =
          B i e0 * v e0 + B i e1 * v e1 + B i e2 * v e2 := by
        have hsub : ∀ j : Fin D, j ∉ ({e0, e1, e2} : Finset (Fin D)) → B i j * v j = 0 := by
          intro j hj
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
          have h0 : j.val ≠ 0 := fun h ↦ hj.1 (Fin.ext h)
          have h1 : j.val ≠ 1 := fun h ↦ hj.2.1 (Fin.ext h)
          have h2 : j.val ≠ 2 := fun h ↦ hj.2.2 (Fin.ext h)
          simp [v, h0, h1, h2]
        rw [← Finset.sum_subset (Finset.subset_univ ({e0, e1, e2} : Finset (Fin D)))
          (fun j _ hj ↦ hsub j hj)]
        have h01 : e0 ≠ e1 := fun h ↦ by simpa [e0, e1] using congrArg Fin.val h
        have h02 : e0 ≠ e2 := fun h ↦ by simpa [e0, e2] using congrArg Fin.val h
        have h12 : e1 ≠ e2 := fun h ↦ by simpa [e1, e2] using congrArg Fin.val h
        rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]),
          Finset.sum_singleton]
        ring
      rw [hsupp]
      simp only [B, Fin.sum_univ_three, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      by_cases hi3 : 3 ≤ i.val
      · have hi0 : i ≠ e0 := fun h ↦ by have := congrArg Fin.val h; simp [e0] at this; omega
        have hi1 : i ≠ e1 := fun h ↦ by have := congrArg Fin.val h; simp [e1] at this; omega
        have hi2 : i ≠ e2 := fun h ↦ by have := congrArg Fin.val h; simp [e2] at this; omega
        simp [blockSkew_apply_of_ge3 _ hi3 hi0, blockSkew_apply_of_ge3 _ hi3 hi1,
          blockSkew_apply_of_ge3 _ hi3 hi2]
      · have hi_cases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
        rcases hi_cases with hi0 | hi1 | hi2
        · simp [blockSkew, v, e0, e1, e2, hi0]; ring
        · simp [blockSkew, v, e0, e1, e2, hi1]; ring
        · simp [blockSkew, v, e0, e1, e2, hi2]; ring
    exact det_eq_zero_of_mulVec_eq_zero hv_ne hBv

end BistochasticWielandt
