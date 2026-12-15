import QuantumWielandt.Theorem1_EkbladRefutation

/-!
# Theorem 2: Exact All-Dimension CPTP Primitivity Index `q(E_D) = D^2 - D + 1`

For every integer `D ≥ 2`, we formalize the explicit two-Kraus CPTP channel
`E_D(X) = A_D X A_Dᴴ + B_D X B_Dᴴ` and its unital dual `φ_D(X) = A_Dᴴ X A_D + B_Dᴴ X B_D`,
where
- `A_D = ∑_{j=0}^{D-2} |j+1⟩⟨j|`,
- `B_D = (1 / √2) (|0⟩ + |1⟩)⟨D-1|`.

We prove with zero `sorry`, zero custom axioms, and zero `native_decide` for every `D ≥ 2`:
1. `E_D` is completely positive and trace-preserving (`φ_D` is unital, completely positive, and
   satisfies the Schwarz inequality).
2. `ρ_D = (2D - 1)⁻¹ (I_D + A_D)(I_D + A_D)ᴴ` is a faithful Perron–Frobenius invariant state:
   `E_D ρ_D = ρ_D`, `ρ_D.trace = 1`, and `ρ_D.PosDef`.
3. Every Kraus word `w` of length `D^2 - D` is annihilated by the explicit dual pair
   `(u_D, v_D)` (`u_D j = (-1)^j`, `v_D = |0⟩`), whence `¬ ((E_D)^[D^2 - D] |0⟩⟨0|).PosDef`.
4. At iterate `D^2 - D + 1`, every nonzero positive semidefinite matrix `X` maps to a strictly
   positive definite matrix `((E_D)^[D^2 - D + 1] X).PosDef`.

Hence `q(E_D) = D^2 - D + 1` for every `D ≥ 2`, strictly exceeding the classical Wielandt bound
`D^2 - 2D + 2` by `D - 1`.
-/

open Matrix Complex
open scoped ComplexOrder

namespace QuantumWielandt

/-! ### Definitions for Arbitrary Dimension `D` -/

/-- Lower shift Kraus operator `A_D = ∑_{j=0}^{D-2} |j+1⟩⟨j|`. -/
def A_D (D : ℕ) : Matrix (Fin D) (Fin D) ℂ :=
  Matrix.of fun i j ↦ if i.val = j.val + 1 then 1 else 0

/-- Vector `|w⟩ = |0⟩ + |1⟩` in `ℂ^D`. -/
def wVec (D : ℕ) : Fin D → ℂ :=
  fun i ↦ if i.val = 0 ∨ i.val = 1 then 1 else 0

/-- Unnormalized second Kraus operator `B_Ds = (|0⟩ + |1⟩)⟨D-1|`. -/
def B_Ds (D : ℕ) : Matrix (Fin D) (Fin D) ℂ :=
  Matrix.of fun i j ↦ if (i.val = 0 ∨ i.val = 1) ∧ j.val = D - 1 then 1 else 0

/-- Normalized second Kraus operator `B_D = (1 / √2)(|0⟩ + |1⟩)⟨D-1|`. -/
noncomputable def B_D (D : ℕ) : Matrix (Fin D) (Fin D) ℂ :=
  ((Real.sqrt 2 : ℂ)⁻¹) • B_Ds D

/-- Schrödinger-picture CPTP channel `E_D(X) = A_D X A_Dᴴ + B_D X B_Dᴴ`. -/
noncomputable def E_D (D : ℕ) (X : Matrix (Fin D) (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ :=
  A_D D * X * (A_D D)ᴴ + B_D D * X * (B_D D)ᴴ

/-- Heisenberg-picture unital CP dual `φ_D(X) = A_Dᴴ X A_D + B_Dᴴ X B_D`. -/
noncomputable def φ_D (D : ℕ) (X : Matrix (Fin D) (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ :=
  twoKrausMap (A_D D) (B_D D) X

/-- Unnormalized Perron–Frobenius matrix `M_D = (I_D + A_D)(I_D + A_D)ᴴ`. -/
def M_D (D : ℕ) : Matrix (Fin D) (Fin D) ℂ :=
  (1 + A_D D) * (1 + A_D D)ᴴ

/-- Exact Perron–Frobenius invariant density matrix `ρ_D = (2D - 1)⁻¹ M_D`. -/
noncomputable def ρ_D (D : ℕ) : Matrix (Fin D) (Fin D) ℂ :=
  (((2 * D - 1 : ℕ) : ℂ)⁻¹) • M_D D

/-- Alternating dual witness vector `u_D = ∑_{j=0}^{D-1} (-1)^j |j⟩`. -/
def u_D (D : ℕ) : Fin D → ℂ :=
  fun i ↦ (-1 : ℂ) ^ i.val

/-- Initial pure state vector `v_D = |0⟩`. -/
def v_D (D : ℕ) : Fin D → ℂ :=
  fun i ↦ if i.val = 0 then 1 else 0

/-! ### Part 1: Unitality, Trace Preservation, Complete Positivity, and Schwarz Property -/

private lemma inv_sqrt_two_mul_self' :
    ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (1 / 2 : ℂ) := by
  have hr : ((Real.sqrt 2 : ℝ)⁻¹) * ((Real.sqrt 2 : ℝ)⁻¹) = (1 / 2 : ℝ) := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hc := congrArg ((↑) : ℝ → ℂ) hr
  simpa using hc

private lemma star_inv_sqrt_two' : star ((Real.sqrt 2 : ℂ)⁻¹) = (Real.sqrt 2 : ℂ)⁻¹ := by
  rw [Complex.star_def, map_inv₀, Complex.conj_ofReal]

private lemma star_ite_one_zero (p : Prop) [Decidable p] :
    star (if p then (1 : ℂ) else 0) = if p then 1 else 0 := by
  split_ifs <;> simp

lemma A_D_conjTranspose_mul_self {D : ℕ} (hD : 2 ≤ D) :
    (A_D D)ᴴ * A_D D = Matrix.of fun i j : Fin D ↦ if i = j ∧ i.val ≠ D - 1 then (1 : ℂ) else 0 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, A_D, Matrix.of_apply]
  by_cases hi : i.val ≠ D - 1
  · have hlt : i.val + 1 < D := by omega
    let k₀ : Fin D := ⟨i.val + 1, hlt⟩
    rw [Finset.sum_eq_single k₀]
    · simp only [k₀, ite_true, star_one, one_mul]
      by_cases hij : i = j
      · subst hij; simp [hi]
      · have hne : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
        simp [hij, hne]
    · intro k _ hk
      have hne : k.val ≠ i.val + 1 := fun h ↦ hk (Fin.ext h)
      simp [hne]
    · intro hk; exact absurd (Finset.mem_univ k₀) hk
  · push Not at hi
    simp only [hi, ne_eq, not_true_eq_false, and_false, ite_false]
    apply Finset.sum_eq_zero
    intro k _
    have hne : k.val ≠ D - 1 + 1 := by omega
    simp [hne]

lemma B_D_conjTranspose_mul_self {D : ℕ} (hD : 2 ≤ D) :
    (B_D D)ᴴ * B_D D = Matrix.of fun i j : Fin D ↦ if i = j ∧ i.val = D - 1 then (1 : ℂ) else 0 := by
  have hpull : (B_D D)ᴴ * B_D D = (1 / 2 : ℂ) • ((B_Ds D)ᴴ * B_Ds D) := by
    simp only [B_D, conjTranspose_smul, smul_mul, mul_smul_comm, smul_smul, star_inv_sqrt_two',
      inv_sqrt_two_mul_self']
  rw [hpull]
  ext i j
  simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, B_Ds, Matrix.of_apply,
    smul_eq_mul]
  let k0 : Fin D := ⟨0, by omega⟩
  let k1 : Fin D := ⟨1, by omega⟩
  have hk01 : k0 ≠ k1 := by intro h; have := congrArg Fin.val h; simp [k0, k1] at this
  have hsum : ∑ k : Fin D,
      star (if (k.val = 0 ∨ k.val = 1) ∧ i.val = D - 1 then (1 : ℂ) else 0) *
        (if (k.val = 0 ∨ k.val = 1) ∧ j.val = D - 1 then (1 : ℂ) else 0) =
      if i.val = D - 1 ∧ j.val = D - 1 then (2 : ℂ) else 0 := by
    rw [← Finset.sum_subset (s₁ := {k0, k1}) (Finset.subset_univ _)]
    · rw [Finset.sum_pair hk01]
      by_cases hi : i.val = D - 1 <;> by_cases hj : j.val = D - 1 <;>
        (simp [k0, k1, hi, hj]; try norm_num)
    · intro k _ hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      have h0 : k.val ≠ 0 := fun h ↦ hk.1 (Fin.ext h)
      have h1 : k.val ≠ 1 := fun h ↦ hk.2 (Fin.ext h)
      simp [h0, h1]
  rw [hsum]
  by_cases hi : i.val = D - 1 <;> by_cases hj : j.val = D - 1
  · have hij : i = j := Fin.ext (by omega)
    simp [hj, hij]
  · have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
    simp [hj, hij]
  · simp [hi]
  · simp [hi]

theorem A_D_B_D_unital_cond {D : ℕ} (hD : 2 ≤ D) :
    (A_D D)ᴴ * A_D D + (B_D D)ᴴ * B_D D = 1 := by
  rw [A_D_conjTranspose_mul_self hD, B_D_conjTranspose_mul_self hD]
  ext i j
  simp only [Matrix.add_apply, Matrix.of_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    by_cases hi : i.val = D - 1 <;> simp [hi]
  · simp [hij]

theorem φ_D_unital {D : ℕ} (hD : 2 ≤ D) : φ_D D 1 = 1 := by
  unfold φ_D twoKrausMap
  simpa using A_D_B_D_unital_cond hD

theorem φ_D_completelyPositive (D : ℕ) :
    ∀ (k : ℕ) (Y : Matrix (Fin D × Fin k) (Fin D × Fin k) ℂ),
      Y.PosSemidef → (twoKrausAmplified (A_D D) (B_D D) Y).PosSemidef :=
  twoKrausMap_completelyPositive (A_D D) (B_D D)

theorem φ_D_schwarz {D : ℕ} (hD : 2 ≤ D) (A : Matrix (Fin D) (Fin D) ℂ) :
    (φ_D D (Aᴴ * A) - (φ_D D A)ᴴ * φ_D D A).PosSemidef :=
  twoKrausMap_schwarz (A_D D) (B_D D) (A_D_B_D_unital_cond hD) A

theorem E_D_posSemidef (D : ℕ) (X : Matrix (Fin D) (Fin D) ℂ) (hX : X.PosSemidef) :
    (E_D D X).PosSemidef := by
  unfold E_D
  have h1 : (A_D D * X * (A_D D)ᴴ).PosSemidef := by
    simpa [conjTranspose_conjTranspose] using hX.conjTranspose_mul_mul_same (A_D D)ᴴ
  have h2 : (B_D D * X * (B_D D)ᴴ).PosSemidef := by
    simpa [conjTranspose_conjTranspose] using hX.conjTranspose_mul_mul_same (B_D D)ᴴ
  exact h1.add h2

theorem E_D_trace_preserving {D : ℕ} (hD : 2 ≤ D) (X : Matrix (Fin D) (Fin D) ℂ) :
    (E_D D X).trace = X.trace := by
  unfold E_D
  rw [Matrix.trace_add, Matrix.trace_mul_cycle (A_D D) X (A_D D)ᴴ,
    Matrix.trace_mul_cycle (B_D D) X (B_D D)ᴴ, ← Matrix.trace_add,
    ← Matrix.add_mul, A_D_B_D_unital_cond hD, one_mul]

/-! ### Part 2: Exact Faithful Perron–Frobenius State `ρ_D` -/

lemma M_D_apply (D : ℕ) (i j : Fin D) :
    M_D D i j =
      if i = j then (if i.val = 0 then 1 else 2)
      else if i.val = j.val + 1 ∨ j.val = i.val + 1 then 1 else 0 := by
  unfold M_D
  rw [Matrix.mul_apply]
  have hterm : ∀ k : Fin D,
      (1 + A_D D) i k * (1 + A_D D)ᴴ k j =
        (if i = k ∨ i.val = k.val + 1 then (1 : ℂ) else 0) *
        (if j = k ∨ j.val = k.val + 1 then (1 : ℂ) else 0) := by
    intro k
    simp only [Matrix.add_apply, Matrix.one_apply, Matrix.conjTranspose_apply, A_D, Matrix.of_apply,
      star_add, star_ite_one_zero]
    have hne_i : ¬ (i = k ∧ i.val = k.val + 1) := by rintro ⟨rfl, h⟩; omega
    have hne_j : ¬ (j = k ∧ j.val = k.val + 1) := by rintro ⟨rfl, h⟩; omega
    by_cases h1 : i = k <;> by_cases h2 : i.val = k.val + 1 <;>
      by_cases h3 : j = k <;> by_cases h4 : j.val = k.val + 1 <;>
      simp_all
  simp_rw [hterm]
  by_cases hij : i = j
  · subst hij
    by_cases hi0 : i.val = 0
    · rw [Finset.sum_eq_single i]
      · simp [hi0]
      · intro k _ hk
        have h1 : ¬ (i = k) := hk.symm
        have h2 : ¬ (i.val = k.val + 1) := by omega
        simp [h1, h2]
      · intro h; exact absurd (Finset.mem_univ i) h
    · let ip : Fin D := ⟨i.val - 1, by omega⟩
      have hip : i ≠ ip := by intro h; have := congrArg Fin.val h; dsimp [ip] at this; omega
      rw [← Finset.sum_subset (s₁ := {i, ip}) (Finset.subset_univ _)]
      · rw [Finset.sum_pair hip]
        have hi_eq : i.val = ip.val + 1 := by dsimp [ip]; omega
        simp [hi_eq]; norm_num
      · intro k _ hk
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        have h1 : ¬ (i = k) := fun h ↦ hk.1 h.symm
        have h2 : ¬ (i.val = k.val + 1) := fun h ↦ hk.2 (Fin.ext (by dsimp [ip]; omega))
        simp [h1, h2]
  · simp only [hij, ite_false]
    by_cases h1 : i.val = j.val + 1
    · rw [Finset.sum_eq_single j]
      · simp [h1]
      · intro k _ hk
        have hjk : ¬ (j = k) := hk.symm
        by_cases hjk1 : j.val = k.val + 1
        · have hik : ¬ (i = k) := fun h ↦ by subst h; omega
          have hik1 : ¬ (i.val = k.val + 1) := by omega
          simp [hik, hik1]
        · simp [hjk, hjk1]
      · intro h; exact absurd (Finset.mem_univ j) h
    · by_cases h2 : j.val = i.val + 1
      · rw [Finset.sum_eq_single i]
        · simp [h2]
        · intro k _ hk
          have hik : ¬ (i = k) := hk.symm
          by_cases hik1 : i.val = k.val + 1
          · have hjk : ¬ (j = k) := fun h ↦ by subst h; omega
            have hjk1 : ¬ (j.val = k.val + 1) := by omega
            simp [hjk, hjk1]
          · simp [hik, hik1]
        · intro h; exact absurd (Finset.mem_univ i) h
      · simp only [h1, h2, or_self, ite_false]
        apply Finset.sum_eq_zero
        intro k _
        have hcontra : ¬ ((i = k ∨ i.val = k.val + 1) ∧ (j = k ∨ j.val = k.val + 1)) := by
          rintro ⟨hi | hi, hj | hj⟩
          · exact hij (hi.trans hj.symm)
          · subst hi; exact h2 hj
          · subst hj; exact h1 hi
          · exact hij (Fin.ext (by omega))
        by_cases ha : i = k ∨ i.val = k.val + 1
        · have hb : ¬ (j = k ∨ j.val = k.val + 1) := fun hb ↦ hcontra ⟨ha, hb⟩
          simp [ha, hb]
        · simp [ha]

lemma E_D_M_D_fixed {D : ℕ} (hD : 2 ≤ D) : E_D D (M_D D) = M_D D := by
  ext i j
  unfold E_D
  rw [Matrix.add_apply]
  have hA : (A_D D * M_D D * (A_D D)ᴴ) i j =
      if hi : i.val ≠ 0 then
        if hj : j.val ≠ 0 then M_D D ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩ else 0
      else 0 := by
    rw [Matrix.mul_apply]
    simp_rw [Matrix.mul_apply, Matrix.conjTranspose_apply, A_D, Matrix.of_apply, star_ite_one_zero]
    by_cases hi : i.val = 0
    · simp only [hi, ne_eq, not_true_eq_false, dite_false]
      apply Finset.sum_eq_zero; intro k _
      have : ∑ x : Fin D, (if (0 : ℕ) = x.val + 1 then (1 : ℂ) else 0) * M_D D x k = 0 := by
        apply Finset.sum_eq_zero; intro x _; simp
      rw [this, zero_mul]
    · simp only [hi, ne_eq, not_false_eq_true, dite_true]
      let ip : Fin D := ⟨i.val - 1, by omega⟩
      by_cases hj : j.val = 0
      · simp only [hj, not_true_eq_false, dite_false]
        apply Finset.sum_eq_zero; intro k _; simp
      · simp only [hj, not_false_eq_true, dite_true]
        let jp : Fin D := ⟨j.val - 1, by omega⟩
        rw [Finset.sum_eq_single jp]
        · have hjeq : j.val = jp.val + 1 := by dsimp [jp]; omega
          rw [if_pos hjeq, mul_one, Finset.sum_eq_single ip]
          · have hieq : i.val = ip.val + 1 := by dsimp [ip]; omega
            simp [hieq]; rfl
          · intro x _ hx
            have hne : i.val ≠ x.val + 1 := fun h ↦ hx (Fin.ext (by dsimp [ip]; omega))
            simp [hne]
          · intro h; exact absurd (Finset.mem_univ ip) h
        · intro k _ hk
          have hne : j.val ≠ k.val + 1 := fun h ↦ hk (Fin.ext (by dsimp [jp]; omega))
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ jp) h
  have hB : (B_D D * M_D D * (B_D D)ᴴ) i j =
      if (i.val = 0 ∨ i.val = 1) ∧ (j.val = 0 ∨ j.val = 1) then 1 else 0 := by
    have hpull : B_D D * M_D D * (B_D D)ᴴ = (1 / 2 : ℂ) • (B_Ds D * M_D D * (B_Ds D)ᴴ) := by
      simp only [B_D, conjTranspose_smul, mul_smul_comm, smul_mul, smul_smul, star_inv_sqrt_two',
        inv_sqrt_two_mul_self']
    rw [hpull, Matrix.smul_apply, smul_eq_mul]
    let d1 : Fin D := ⟨D - 1, by omega⟩
    have hMd1 : M_D D d1 d1 = 2 := by
      rw [M_D_apply]
      have hd1 : d1.val ≠ 0 := by dsimp [d1]; omega
      simp [hd1]
    have hBB : (B_Ds D * M_D D * (B_Ds D)ᴴ) i j =
        if (i.val = 0 ∨ i.val = 1) ∧ (j.val = 0 ∨ j.val = 1) then 2 else 0 := by
      rw [Matrix.mul_apply]
      simp_rw [Matrix.mul_apply, Matrix.conjTranspose_apply, B_Ds, Matrix.of_apply,
        star_ite_one_zero]
      rw [Finset.sum_eq_single d1]
      · rw [Finset.sum_eq_single d1]
        · simp only [d1, and_true, hMd1]
          by_cases hi : i.val = 0 ∨ i.val = 1 <;> by_cases hj : j.val = 0 ∨ j.val = 1 <;>
            simp [hi, hj]
        · intro x _ hx
          have hne : x.val ≠ D - 1 := fun h ↦ hx (Fin.ext h)
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ d1) h
      · intro k _ hk
        have hne : k.val ≠ D - 1 := fun h ↦ hk (Fin.ext h)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ d1) h
    rw [hBB]
    by_cases h : (i.val = 0 ∨ i.val = 1) ∧ (j.val = 0 ∨ j.val = 1) <;> simp [h]
  rw [hA, hB]
  rw [M_D_apply D i j]
  by_cases hi0 : i.val = 0 <;> by_cases hj0 : j.val = 0
  · have hij : i = j := Fin.ext (by omega)
    simp [hij, hj0]
  · have hij : i ≠ j := fun h ↦ hj0 (h ▸ hi0)
    by_cases hj1 : j.val = 1 <;> simp [hi0, hj0, hij, hj1]
  · have hij : i ≠ j := fun h ↦ hi0 (h ▸ hj0)
    by_cases hi1 : i.val = 1 <;> simp [hi0, hj0, hij, hi1]
  · simp only [hi0, hj0, ne_eq, not_false_eq_true, dite_true, false_or]
    rw [M_D_apply]
    by_cases hij : i = j
    · subst hij
      by_cases hi1 : i.val = 1
      · simp only [hi1, ite_true, ite_false, and_self]; norm_num
      · have hp0 : (⟨i.val - 1, by omega⟩ : Fin D).val ≠ 0 := by dsimp; omega
        simp [hi1, hp0]
    · have hijp : (⟨i.val - 1, by omega⟩ : Fin D) ≠ ⟨j.val - 1, by omega⟩ := by
        intro h; apply hij; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
      have hnotboth : ¬ (i.val = 1 ∧ j.val = 1) := by
        rintro ⟨h1, h2⟩; exact hij (Fin.ext (by omega))
      simp only [hij, hijp, hnotboth, ite_false, add_zero]
      have hstep : (i.val - 1 = j.val - 1 + 1 ∨ j.val - 1 = i.val - 1 + 1) ↔
          (i.val = j.val + 1 ∨ j.val = i.val + 1) := by omega
      simp only [hstep]

theorem E_D_ρ_D_fixed {D : ℕ} (hD : 2 ≤ D) : E_D D (ρ_D D) = ρ_D D := by
  unfold ρ_D E_D
  simp only [mul_smul_comm, smul_mul, ← smul_add]
  exact congrArg ((((2 * D - 1 : ℕ) : ℂ)⁻¹) • ·) (E_D_M_D_fixed hD)

theorem ρ_D_trace {D : ℕ} (hD : 2 ≤ D) : (ρ_D D).trace = 1 := by
  unfold ρ_D
  rw [Matrix.trace_smul, smul_eq_mul]
  have htr : (M_D D).trace = ((2 * D - 1 : ℕ) : ℂ) := by
    simp only [Matrix.trace, Matrix.diag, M_D_apply, ite_true]
    let z0 : Fin D := ⟨0, by omega⟩
    have hsplit : ∑ i : Fin D, (if i.val = 0 then (1 : ℂ) else 2) =
        (∑ i : Fin D, (2 : ℂ)) - 1 := by
      have : ∀ i : Fin D, (if i.val = 0 then (1 : ℂ) else 2) =
          (2 : ℂ) - (if i = z0 then 1 else 0) := by
        intro i
        by_cases h : i = z0
        · subst h; simp [z0]; norm_num
        · have hv : i.val ≠ 0 := fun hv ↦ h (Fin.ext hv)
          simp [h, hv]
      simp_rw [this, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hsplit, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hcast : ((2 * D - 1 : ℕ) : ℂ) = 2 * (D : ℂ) - 1 := by
      have h1 : 1 ≤ 2 * D := by omega
      rw [Nat.cast_sub h1, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    rw [hcast]
    ring
  rw [htr]
  have hne : ((2 * D - 1 : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast (by omega : 2 * D - 1 ≠ 0)
  exact inv_mul_cancel₀ hne

/-- `(I_D + A_D)ᴴ` is injective on `ℂ^D` (upper bidiagonal with unit diagonal). -/
lemma one_add_A_D_conjTranspose_mulVec_injective {D : ℕ} (x : Fin D → ℂ)
    (hx : ((1 + A_D D)ᴴ).mulVec x = 0) : x = 0 := by
  have hcoord : ∀ j : Fin D,
      x j + (if h : j.val + 1 < D then x ⟨j.val + 1, h⟩ else 0) = 0 := by
    intro j
    have hj := congr_fun hx j
    simp only [mulVec, dotProduct, Matrix.conjTranspose_apply, Matrix.add_apply, Matrix.one_apply,
      A_D, Matrix.of_apply, Pi.zero_apply, star_add, star_ite_one_zero, add_mul] at hj
    rw [Finset.sum_add_distrib] at hj
    have h1 : ∑ k : Fin D, (if k = j then (1 : ℂ) else 0) * x k = x j := by
      simp [Finset.sum_ite_eq']
    have h2 : ∑ k : Fin D, (if k.val = j.val + 1 then (1 : ℂ) else 0) * x k =
        if h : j.val + 1 < D then x ⟨j.val + 1, h⟩ else 0 := by
      by_cases h : j.val + 1 < D
      · simp only [h, dite_true]
        rw [Finset.sum_eq_single ⟨j.val + 1, h⟩]
        · simp
        · intro k _ hk
          have hne : k.val ≠ j.val + 1 := fun heq ↦ hk (Fin.ext heq)
          simp [hne]
        · intro hc; exact absurd (Finset.mem_univ _) hc
      · simp only [h, dite_false]
        apply Finset.sum_eq_zero; intro k _
        have hne : k.val ≠ j.val + 1 := by omega
        simp [hne]
    rw [h1, h2] at hj
    exact hj
  -- Backwards induction from `D - 1` down to `0` using `m = D - 1 - j.val`.
  have hback : ∀ m : ℕ, ∀ j : Fin D, D - 1 - j.val = m → x j = 0 := by
    intro m
    induction m with
    | zero =>
      intro j hm
      have hnot : ¬ (j.val + 1 < D) := by omega
      have hj := hcoord j
      simp [hnot] at hj
      exact hj
    | succ m ih =>
      intro j hm
      have hlt : j.val + 1 < D := by omega
      have hnext : x ⟨j.val + 1, hlt⟩ = 0 := ih ⟨j.val + 1, hlt⟩ (by dsimp; omega)
      have hj := hcoord j
      simp [hlt, hnext] at hj
      exact hj
  ext j
  exact hback (D - 1 - j.val) j rfl

private lemma star_dotProduct_self_pos {D : ℕ} {y : Fin D → ℂ} (hy : y ≠ 0) :
    (0 : ℂ) < star y ⬝ᵥ y := by
  have hval : star y ⬝ᵥ y = (((∑ i : Fin D, Complex.normSq (y i)) : ℝ) : ℂ) := by
    simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Complex.normSq_eq_conj_mul_self]
  rw [hval, Complex.lt_def]
  refine ⟨?_, rfl⟩
  have hex : ∃ i : Fin D, y i ≠ 0 := by
    by_contra h; push Not at h; exact hy (funext h)
  rcases hex with ⟨i₀, hi₀⟩
  exact Finset.sum_pos' (fun i _ ↦ Complex.normSq_nonneg (y i))
    ⟨i₀, Finset.mem_univ i₀, Complex.normSq_pos.mpr hi₀⟩

theorem ρ_D_posDef {D : ℕ} (hD : 2 ≤ D) : (ρ_D D).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · unfold ρ_D M_D
    rw [IsHermitian, conjTranspose_smul, conjTranspose_mul, conjTranspose_conjTranspose]
    have hstar : star (((2 * D - 1 : ℕ) : ℂ)⁻¹) = (((2 * D - 1 : ℕ) : ℂ)⁻¹) := by
      rw [Complex.star_def, map_inv₀, Complex.conj_natCast]
    rw [hstar]
  · intro x hx
    unfold ρ_D M_D
    set y : Fin D → ℂ := ((1 + A_D D)ᴴ).mulVec x
    have hy : y ≠ 0 := fun h ↦ hx (one_add_A_D_conjTranspose_mulVec_injective x h)
    have hquad : star x ⬝ᵥ ((((2 * D - 1 : ℕ) : ℂ)⁻¹) • ((1 + A_D D) * (1 + A_D D)ᴴ)).mulVec x =
        ((((2 * D - 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) * (star y ⬝ᵥ y) := by
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, ← Matrix.mulVec_mulVec]
      have hsy : star y = star x ᵥ* (1 + A_D D) := by
        have h := Matrix.star_mulVec ((1 + A_D D)ᴴ) x
        rw [conjTranspose_conjTranspose] at h
        exact h
      rw [dotProduct_mulVec, ← hsy]
      push_cast
      rfl
    rw [hquad]
    have hy_pos : (0 : ℂ) < star y ⬝ᵥ y := star_dotProduct_self_pos hy
    have hre_y : 0 < (star y ⬝ᵥ y).re ∧ (star y ⬝ᵥ y).im = 0 := by
      rw [Complex.lt_def] at hy_pos; exact ⟨hy_pos.1, hy_pos.2.symm⟩
    have hc_pos : (0 : ℝ) < ((2 * D - 1 : ℕ) : ℝ)⁻¹ := by
      have : (0 : ℝ) < ((2 * D - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * D - 1)
      exact inv_pos.mpr this
    rw [Complex.lt_def]
    refine ⟨?_, ?_⟩
    · simp only [Complex.zero_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero]
      exact mul_pos hc_pos hre_y.1
    · simp [Complex.mul_im, hre_y.2]

/-! ### Part 3: Exact Kraus-Word Algebra & Frobenius Semigroup `⟨D - 1, D⟩` -/

/-- Normalized Kraus operator indexed by `Bool` (`false` = `A_D`, `true` = `B_D`). -/
noncomputable def krausOp (D : ℕ) (b : Bool) : Matrix (Fin D) (Fin D) ℂ :=
  if b then B_D D else A_D D

/-- Unnormalized Kraus operator indexed by `Bool` (`false` = `A_D`, `true` = `B_Ds`). -/
def krausUnnorm (D : ℕ) (b : Bool) : Matrix (Fin D) (Fin D) ℂ :=
  if b then B_Ds D else A_D D

/-- Normalized Kraus word product along a list `w : List Bool`. -/
noncomputable def wordProd (D : ℕ) : List Bool → Matrix (Fin D) (Fin D) ℂ
  | [] => 1
  | b :: bs => krausOp D b * wordProd D bs

/-- Unnormalized `{0, 1}` Kraus word product along `w : List Bool`. -/
def wordUnnorm (D : ℕ) : List Bool → Matrix (Fin D) (Fin D) ℂ
  | [] => 1
  | b :: bs => krausUnnorm D b * wordUnnorm D bs

lemma wordUnnorm_append (D : ℕ) (w₁ w₂ : List Bool) :
    wordUnnorm D (w₁ ++ w₂) = wordUnnorm D w₁ * wordUnnorm D w₂ := by
  induction w₁ with
  | nil => simp [wordUnnorm]
  | cons b bs ih => simp [wordUnnorm, ih, Matrix.mul_assoc]

lemma wordUnnorm_replicate_false (D k : ℕ) :
    wordUnnorm D (List.replicate k false) = A_D D ^ k := by
  induction k with
  | zero => simp [wordUnnorm]
  | succ k ih =>
    rw [List.replicate_succ, wordUnnorm, ih, pow_succ']
    rfl

lemma wordProd_eq_smul_wordUnnorm (D : ℕ) (w : List Bool) :
    wordProd D w = (((Real.sqrt 2 : ℂ)⁻¹) ^ w.count true) • wordUnnorm D w := by
  induction w with
  | nil => simp [wordProd, wordUnnorm]
  | cons b bs ih =>
    cases b
    · simp [wordProd, wordUnnorm, krausOp, krausUnnorm, ih]
    · simp [wordProd, wordUnnorm, krausOp, krausUnnorm, B_D, ih, smul_smul, pow_succ]

lemma A_D_pow_apply (D k : ℕ) (i j : Fin D) :
    (A_D D ^ k) i j = if i.val = j.val + k then 1 else 0 := by
  induction k generalizing i j with
  | zero =>
    simp only [pow_zero, Matrix.one_apply, add_zero]
    by_cases h : i = j
    · subst h; simp
    · have hv : i.val ≠ j.val := fun hv ↦ h (Fin.ext hv)
      simp [h, hv]
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply]
    by_cases h : i.val = j.val + (k + 1)
    · have hlt : j.val + k < D := by omega
      let m : Fin D := ⟨j.val + k, hlt⟩
      rw [Finset.sum_eq_single m]
      · rw [ih]
        simp [A_D, m, h]
        omega
      · intro x _ hx
        have hne : x.val ≠ j.val + k := fun heq ↦ hx (Fin.ext heq)
        simp [ih, hne]
      · intro hc; exact absurd (Finset.mem_univ m) hc
    · simp only [h, ite_false]
      apply Finset.sum_eq_zero; intro x _
      rw [ih]
      by_cases hx : x.val = j.val + k
      · have hne : i.val ≠ j.val + k + 1 := by omega
        simp [A_D, hx, hne]
      · simp [hx]

lemma A_D_pow_eq_zero_of_ge {D k : ℕ} (hk : D ≤ k) : A_D D ^ k = 0 := by
  ext i j
  rw [A_D_pow_apply]
  have hne : i.val ≠ j.val + k := by omega
  simp [hne]

lemma B_Ds_mul_A_D_pow_mul_B_Ds {D : ℕ} (hD : 2 ≤ D) (r : ℕ) :
    B_Ds D * (A_D D ^ r) * B_Ds D =
      (if r = D - 2 ∨ r = D - 1 then (1 : ℂ) else 0) • B_Ds D := by
  ext i j
  simp only [Matrix.smul_apply, smul_eq_mul]
  rw [Matrix.mul_apply]
  simp_rw [Matrix.mul_apply, B_Ds, A_D_pow_apply, Matrix.of_apply]
  let d1 : Fin D := ⟨D - 1, by omega⟩
  have hinner : ∀ x : Fin D,
      (∑ y : Fin D,
        (if (i.val = 0 ∨ i.val = 1) ∧ y.val = D - 1 then (1 : ℂ) else 0) *
          (if y.val = x.val + r then 1 else 0)) =
        if (i.val = 0 ∨ i.val = 1) ∧ D - 1 = x.val + r then 1 else 0 := by
    intro x
    rw [Finset.sum_eq_single d1]
    · by_cases hi : i.val = 0 ∨ i.val = 1 <;> by_cases hx : D - 1 = x.val + r <;>
        simp [d1, hi, hx]
    · intro y _ hy
      have hne : y.val ≠ D - 1 := fun h ↦ hy (Fin.ext h)
      simp [hne]
    · intro hc; exact absurd (Finset.mem_univ d1) hc
  simp_rw [hinner]
  let k0 : Fin D := ⟨0, by omega⟩
  let k1 : Fin D := ⟨1, by omega⟩
  have hk01 : k0 ≠ k1 := by intro h; have := congrArg Fin.val h; simp [k0, k1] at this
  rw [← Finset.sum_subset (s₁ := {k0, k1}) (Finset.subset_univ _)]
  · rw [Finset.sum_pair hk01]
    by_cases hi : i.val = 0 ∨ i.val = 1 <;> by_cases hj : j.val = D - 1
    · by_cases hr1 : r = D - 2
      · have heq1 : D - 1 = 1 + r := by omega
        simp [k0, k1, hi, hj, hr1, heq1]
      · by_cases hr2 : r = D - 1
        · simp [k0, k1, hi, hj, hr2]
        · have heq0 : D - 1 ≠ r := by omega
          have heq1 : D - 1 ≠ 1 + r := by omega
          simp [k0, k1, hi, hj, hr1, hr2, heq0, heq1]
    · simp [hi, hj]
    · simp [hi, hj]
    · simp [hi, hj]
  · intro x _ hx
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    have h0 : x.val ≠ 0 := fun h ↦ hx.1 (Fin.ext h)
    have h1 : x.val ≠ 1 := fun h ↦ hx.2 (Fin.ext h)
    simp [h0, h1]

private lemma split_first_true (w : List Bool) (ht : true ∈ w) :
    ∃ (a : ℕ) (rest : List Bool), w = List.replicate a false ++ true :: rest := by
  induction w with
  | nil => simp at ht
  | cons b bs ih =>
    cases b
    · simp only [List.mem_cons, reduceCtorEq, false_or] at ht
      rcases ih ht with ⟨a, rest, rfl⟩
      exact ⟨a + 1, rest, by simp [List.replicate_succ]⟩
    · exact ⟨0, bs, rfl⟩

private lemma eq_replicate_false_of_not_mem_true (w : List Bool) (ht : true ∉ w) :
    w = List.replicate w.length false := by
  induction w with
  | nil => rfl
  | cons b bs ih =>
    cases b
    · have hts : true ∉ bs := fun h ↦ ht (List.mem_cons_of_mem _ h)
      rw [List.length_cons, List.replicate_succ]
      exact congrArg (false :: ·) (ih hts)
    · exact absurd List.mem_cons_self ht

/-- Exact semigroup classification of all Kraus words containing at least one `B`. -/
lemma wordUnnorm_classify {D : ℕ} (hD : 2 ≤ D) :
    ∀ n : ℕ, ∀ w : List Bool, w.length = n → true ∈ w →
      wordUnnorm D w = 0 ∨
      ∃ a b c₁ c₂ : ℕ, a < D ∧ b < D ∧
        w.length = a + b + 1 + c₁ * (D - 1) + c₂ * D ∧
        wordUnnorm D w = A_D D ^ a * B_Ds D * A_D D ^ b := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro w hlen ht
    rcases split_first_true w ht with ⟨a, rest, rfl⟩
    by_cases hrest : true ∈ rest
    · rcases split_first_true rest hrest with ⟨r, tail, rfl⟩
      have hprod :
          wordUnnorm D (List.replicate a false ++ true :: (List.replicate r false ++ true :: tail)) =
            A_D D ^ a * (B_Ds D * A_D D ^ r * B_Ds D) * wordUnnorm D tail := by
        rw [wordUnnorm_append, wordUnnorm_replicate_false, wordUnnorm, wordUnnorm_append,
          wordUnnorm_replicate_false, wordUnnorm]
        simp only [krausUnnorm, ite_true, Matrix.mul_assoc]
      rw [hprod, B_Ds_mul_A_D_pow_mul_B_Ds hD r]
      by_cases hr : r = D - 2 ∨ r = D - 1
      · simp only [hr, ite_true, one_smul]
        let w' : List Bool := List.replicate a false ++ true :: tail
        have hw'_prod : wordUnnorm D w' = A_D D ^ a * B_Ds D * wordUnnorm D tail := by
          simp [w', wordUnnorm_append, wordUnnorm_replicate_false, wordUnnorm, krausUnnorm,
            Matrix.mul_assoc]
        have hw'_len : w'.length < n := by
          simp only [w', List.length_append, List.length_replicate, List.length_cons] at hlen ⊢
          omega
        have hw'_mem : true ∈ w' := by simp [w']
        rw [← hw'_prod]
        rcases ih w'.length hw'_len w' rfl hw'_mem with hzero | ⟨a', b', c₁', c₂', ha', hb', hl', hp'⟩
        · exact Or.inl hzero
        · right
          rcases hr with rfl | rfl
          · refine ⟨a', b', c₁' + 1, c₂', ha', hb', ?_, hp'⟩
            simp only [w', List.length_append, List.length_replicate, List.length_cons,
              Nat.add_mul, one_mul] at hlen hl' ⊢
            omega
          · refine ⟨a', b', c₁', c₂' + 1, ha', hb', ?_, hp'⟩
            simp only [w', List.length_append, List.length_replicate, List.length_cons,
              Nat.add_mul, one_mul] at hlen hl' ⊢
            omega
      · simp [hr]
    · have hrep := eq_replicate_false_of_not_mem_true rest hrest
      set b := rest.length
      have hprod : wordUnnorm D (List.replicate a false ++ true :: rest) =
          A_D D ^ a * B_Ds D * A_D D ^ b := by
        rw [hrep, wordUnnorm_append, wordUnnorm_replicate_false, wordUnnorm,
          wordUnnorm_replicate_false]
        simp [krausUnnorm, Matrix.mul_assoc]
      by_cases ha : a < D
      · by_cases hb : b < D
        · right
          refine ⟨a, b, 0, 0, ha, hb, ?_, hprod⟩
          simp [b]; omega
        · left
          have hb_ge : D ≤ b := by omega
          rw [hprod, A_D_pow_eq_zero_of_ge hb_ge, Matrix.mul_zero]
      · left
        have ha_ge : D ≤ a := by omega
        rw [hprod, A_D_pow_eq_zero_of_ge ha_ge, Matrix.zero_mul, Matrix.zero_mul]

/-- Exact Frobenius non-representability: `D^2 - 3D + 1 ∉ ⟨D - 1, D⟩` for all `D ≥ 2`. -/
lemma frobenius_impossible {D c₁ c₂ : ℕ} (hD : 2 ≤ D) :
    (D - 1) + (D - 1) + 1 + c₁ * (D - 1) + c₂ * D ≠ D * D - D := by
  intro h
  have hZ : (2 * (D : ℤ) - 1) + (c₁ : ℤ) * ((D : ℤ) - 1) + (c₂ : ℤ) * (D : ℤ) =
      (D : ℤ) * (D : ℤ) - (D : ℤ) := by
    have hD1 : 1 ≤ D := by omega
    have hDD : D ≤ D * D := Nat.le_mul_self D
    have hc := congrArg (Nat.cast (R := ℤ)) h
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hD1, Nat.cast_sub hDD, Nat.cast_one] at hc
    linarith
  have hfact : ((c₁ : ℤ) + (c₂ : ℤ) + 3 - (D : ℤ)) * (D : ℤ) = (c₁ : ℤ) + 1 := by linarith
  have hpos : (0 : ℤ) < ((c₁ : ℤ) + (c₂ : ℤ) + 3 - (D : ℤ)) * (D : ℤ) := by linarith
  have hk_ge : (1 : ℤ) ≤ (c₁ : ℤ) + (c₂ : ℤ) + 3 - (D : ℤ) := by
    by_contra hle
    have hle0 : (c₁ : ℤ) + (c₂ : ℤ) + 3 - (D : ℤ) ≤ 0 := by omega
    have : ((c₁ : ℤ) + (c₂ : ℤ) + 3 - (D : ℤ)) * (D : ℤ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hle0 (by omega)
    linarith
  have hc1_ge : (D : ℤ) - 1 ≤ (c₁ : ℤ) := by nlinarith
  have hD_ge : (2 : ℤ) ≤ (D : ℤ) := by exact_mod_cast hD
  have hc2_ge : (0 : ℤ) ≤ (c₂ : ℤ) := Int.natCast_nonneg c₂
  nlinarith

/-- Explicit factorization of `A_D^a * B_Ds * A_D^b` as an outer product. -/
lemma A_pow_B_Ds_A_pow_apply {D a b : ℕ} (hD : 2 ≤ D) (i j : Fin D) :
    (A_D D ^ a * B_Ds D * A_D D ^ b) i j =
      ((A_D D ^ a).mulVec (wVec D) i) * (if D - 1 = j.val + b then 1 else 0) := by
  rw [Matrix.mul_apply]
  simp_rw [Matrix.mul_apply, B_Ds, A_D_pow_apply, Matrix.of_apply]
  let d1 : Fin D := ⟨D - 1, by omega⟩
  rw [Finset.sum_eq_single d1]
  · simp only [d1, and_true, mulVec, dotProduct, wVec, A_D_pow_apply]
  · intro x _ hx
    have hne : x.val ≠ D - 1 := fun h ↦ hx (Fin.ext h)
    have hzero : ∑ y : Fin D, (if i.val = y.val + a then (1 : ℂ) else 0) *
        (if (y.val = 0 ∨ y.val = 1) ∧ x.val = D - 1 then 1 else 0) = 0 := by
      apply Finset.sum_eq_zero; intro y _; simp [hne]
    rw [hzero, zero_mul]
  · intro hc; exact absurd (Finset.mem_univ d1) hc

/-- Alternating vector `u_D` annihilates `A_D^a |w⟩` for all `a ≤ D - 2`. -/
lemma u_D_orthog_A_pow_wVec {D a : ℕ} (ha : a + 1 < D) :
    star (u_D D) ⬝ᵥ (A_D D ^ a).mulVec (wVec D) = 0 := by
  have hvec : ∀ i : Fin D, (A_D D ^ a).mulVec (wVec D) i =
      (if i.val = a then 1 else 0) + (if i.val = a + 1 then 1 else 0) := by
    intro i
    simp only [mulVec, dotProduct, A_D_pow_apply, wVec]
    let k0 : Fin D := ⟨0, by omega⟩
    let k1 : Fin D := ⟨1, by omega⟩
    have hk01 : k0 ≠ k1 := by intro h; have := congrArg Fin.val h; simp [k0, k1] at this
    rw [← Finset.sum_subset (s₁ := {k0, k1}) (Finset.subset_univ _)]
    · rw [Finset.sum_pair hk01]
      simp [k0, k1, Nat.add_comm]
    · intro k _ hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      have h0 : k.val ≠ 0 := fun h ↦ hk.1 (Fin.ext h)
      have h1 : k.val ≠ 1 := fun h ↦ hk.2 (Fin.ext h)
      simp [h0, h1]
  simp only [dotProduct, hvec, Pi.star_apply, u_D]
  have hstar : ∀ n : ℕ, star ((-1 : ℂ) ^ n) = (-1 : ℂ) ^ n := by
    intro n; rw [star_pow, star_neg, star_one]
  simp_rw [hstar, mul_add, Finset.sum_add_distrib]
  let ia : Fin D := ⟨a, by omega⟩
  let ia1 : Fin D := ⟨a + 1, ha⟩
  have h1 : ∑ i : Fin D, (-1 : ℂ) ^ i.val * (if i.val = a then 1 else 0) = (-1 : ℂ) ^ a := by
    rw [Finset.sum_eq_single ia]
    · simp [ia]
    · intro i _ hi
      have hne : i.val ≠ a := fun h ↦ hi (Fin.ext h)
      simp [hne]
    · intro hc; exact absurd (Finset.mem_univ ia) hc
  have h2 : ∑ i : Fin D, (-1 : ℂ) ^ i.val * (if i.val = a + 1 then 1 else 0) =
      (-1 : ℂ) ^ (a + 1) := by
    rw [Finset.sum_eq_single ia1]
    · simp [ia1]
    · intro i _ hi
      have hne : i.val ≠ a + 1 := fun h ↦ hi (Fin.ext h)
      simp [hne]
    · intro hc; exact absurd (Finset.mem_univ ia1) hc
  rw [h1, h2, pow_succ]
  ring

/-- **Key Lower-Bound Theorem:** Every Kraus word of length `D^2 - D` satisfies
`⟨u_D | W | 0⟩ = 0` for every `D ≥ 2`. -/
theorem wordProd_orthog_at_D2_minus_D {D : ℕ} (hD : 2 ≤ D) (w : List Bool)
    (hlen : w.length = D * D - D) :
    star (u_D D) ⬝ᵥ (wordProd D w).mulVec (v_D D) = 0 := by
  rw [wordProd_eq_smul_wordUnnorm, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  suffices h : star (u_D D) ⬝ᵥ (wordUnnorm D w).mulVec (v_D D) = 0 by rw [h, mul_zero]
  by_cases ht : true ∈ w
  · rcases wordUnnorm_classify hD w.length w rfl ht with
      hzero | ⟨a, b, c₁, c₂, ha, hb, hl, hprod⟩
    · simp [hzero]
    · rw [hprod]
      have hnotboth : ¬ (a = D - 1 ∧ b = D - 1) := by
        rintro ⟨rfl, rfl⟩
        exact frobenius_impossible hD (hl.symm.trans hlen)
      have hmul : (A_D D ^ a * B_Ds D * A_D D ^ b).mulVec (v_D D) =
          (if b = D - 1 then (1 : ℂ) else 0) • (A_D D ^ a).mulVec (wVec D) := by
        ext i
        simp only [mulVec, dotProduct, A_pow_B_Ds_A_pow_apply hD, v_D, Pi.smul_apply, smul_eq_mul]
        let z0 : Fin D := ⟨0, by omega⟩
        rw [Finset.sum_eq_single z0]
        · simp only [z0, zero_add, ite_true, mul_one]
          by_cases hb1 : b = D - 1
          · simp [hb1]
          · have hne : D - 1 ≠ b := fun h ↦ hb1 h.symm
            simp [hb1, hne]
        · intro j _ hj
          have hne : j.val ≠ 0 := fun h ↦ hj (Fin.ext h)
          simp [hne]
        · intro hc; exact absurd (Finset.mem_univ z0) hc
      rw [hmul, dotProduct_smul, smul_eq_mul]
      by_cases hb1 : b = D - 1
      · have ha1 : a + 1 < D := by
          have : a ≠ D - 1 := fun ha_eq ↦ hnotboth ⟨ha_eq, hb1⟩
          omega
        rw [u_D_orthog_A_pow_wVec ha1, mul_zero]
      · simp [hb1]
  · have hrep := eq_replicate_false_of_not_mem_true w ht
    have hge : D ≤ D * D - D := by
      have h2D : 2 * D ≤ D * D := Nat.mul_le_mul_right D hD
      omega
    rw [hrep, wordUnnorm_replicate_false, hlen, A_D_pow_eq_zero_of_ge hge]
    simp

/-! ### Part 4: Exact Channel Iteration Expansion & Lower/Upper Primitivity Bounds -/

/-- Exact Kraus-word expansion of the `L`-fold iterate `(E_D D)^[L] X`. -/
lemma E_D_iter_eq_sum (D : ℕ) : ∀ (L : ℕ) (X : Matrix (Fin D) (Fin D) ℂ),
    (E_D D)^[L] X =
      ∑ f : Fin L → Bool, wordProd D (List.ofFn f) * X * (wordProd D (List.ofFn f))ᴴ := by
  intro L
  induction L with
  | zero =>
    intro X
    simp [wordProd]
  | succ L ih =>
    intro X
    rw [Function.iterate_succ_apply', ih X]
    unfold E_D
    simp_rw [Matrix.mul_sum, Matrix.sum_mul]
    rw [← Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (L + 1) ↦ Bool))
      (fun p : Bool × (Fin L → Bool) ↦
        krausOp D p.1 * (wordProd D (List.ofFn p.2) * X * (wordProd D (List.ofFn p.2))ᴴ) *
          (krausOp D p.1)ᴴ)
      (fun f : Fin (L + 1) → Bool ↦
        wordProd D (List.ofFn f) * X * (wordProd D (List.ofFn f))ᴴ)]
    · rw [Fintype.sum_prod_type, Fintype.sum_bool]
      simp only [krausOp, ite_true, Bool.false_eq_true, ite_false, add_comm]
    · intro p
      simp only [Fin.consEquiv_apply, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, wordProd,
        conjTranspose_mul, Matrix.mul_assoc]

/-- Quadratic form of `(E_D D)^[L] X` is the sum of squared Kraus-word terms. -/
lemma quad_E_D_iter (D L : ℕ) (X : Matrix (Fin D) (Fin D) ℂ) (u : Fin D → ℂ) :
    star u ⬝ᵥ ((E_D D)^[L] X).mulVec u =
      ∑ f : Fin L → Bool,
        star ((wordProd D (List.ofFn f))ᴴ.mulVec u) ⬝ᵥ
          X.mulVec ((wordProd D (List.ofFn f))ᴴ.mulVec u) := by
  rw [E_D_iter_eq_sum, Matrix.sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  set W := wordProd D (List.ofFn f)
  have hsu : star (Wᴴ.mulVec u) = star u ᵥ* W := by
    simpa using Matrix.star_mulVec Wᴴ u
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dotProduct_mulVec, ← hsu]

/-- Rank-1 projection `|0⟩⟨0|` on `ℂ^D`. -/
def P0_D (D : ℕ) : Matrix (Fin D) (Fin D) ℂ :=
  Matrix.vecMulVec (v_D D) (star (v_D D))

lemma P0_D_posSemidef (D : ℕ) : (P0_D D).PosSemidef := by
  have hfac : P0_D D = (Matrix.of fun i j : Fin D ↦ if i.val = 0 ∧ j.val = 0 then (1 : ℂ) else 0)ᴴ *
      (Matrix.of fun i j : Fin D ↦ if i.val = 0 ∧ j.val = 0 then (1 : ℂ) else 0) := by
    ext i j
    simp only [P0_D, Matrix.vecMulVec_apply, v_D, Pi.star_apply, star_ite_one_zero,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
    by_cases hD : D = 0
    · subst hD; exact Fin.elim0 i
    · let z0 : Fin D := ⟨0, by omega⟩
      rw [Finset.sum_eq_single z0]
      · by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0 <;> simp [z0, hi, hj]
      · intro k _ hk
        have hne : k.val ≠ 0 := fun h ↦ hk (Fin.ext h)
        simp [hne]
      · intro hc; exact absurd (Finset.mem_univ z0) hc
  rw [hfac]
  exact Matrix.posSemidef_conjTranspose_mul_self _

lemma P0_D_ne_zero {D : ℕ} (hD : 2 ≤ D) : P0_D D ≠ 0 := by
  intro h
  let z0 : Fin D := ⟨0, by omega⟩
  have h00 := congr_fun (congr_fun h z0) z0
  simp [P0_D, Matrix.vecMulVec_apply, v_D, z0] at h00

/-- **All-`D` Lower Bound (`q(E_D) ≥ D^2 - D + 1`):** `E_D^[D^2 - D]` is NOT strictly positive. -/
theorem E_D_iter_not_posDef_at_D2_minus_D {D : ℕ} (hD : 2 ≤ D) :
    ∃ P : Matrix (Fin D) (Fin D) ℂ, P.PosSemidef ∧ P ≠ 0 ∧ ¬ ((E_D D)^[D * D - D] P).PosDef := by
  refine ⟨P0_D D, P0_D_posSemidef D, P0_D_ne_zero hD, ?_⟩
  intro hpd
  have hu_ne : u_D D ≠ 0 := by
    intro h
    have h0 := congr_fun h ⟨0, by omega⟩
    simp [u_D] at h0
  have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hpd).2 (x := u_D D) hu_ne
  rw [quad_E_D_iter] at hpos
  have hzero :
      ∑ f : Fin (D * D - D) → Bool,
        star ((wordProd D (List.ofFn f))ᴴ.mulVec (u_D D)) ⬝ᵥ
          (P0_D D).mulVec ((wordProd D (List.ofFn f))ᴴ.mulVec (u_D D)) = 0 := by
    apply Finset.sum_eq_zero; intro f _
    set W := wordProd D (List.ofFn f)
    have horth : star (u_D D) ⬝ᵥ W.mulVec (v_D D) = 0 :=
      wordProd_orthog_at_D2_minus_D hD (List.ofFn f) (List.length_ofFn)
    have hvec : (P0_D D).mulVec (Wᴴ.mulVec (u_D D)) = 0 := by
      ext i
      rw [mulVec, dotProduct]
      have hfactor :
          ∑ j : Fin D, P0_D D i j * (Wᴴ.mulVec (u_D D) j) =
            v_D D i * (star (v_D D) ⬝ᵥ Wᴴ.mulVec (u_D D)) := by
        rw [dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [P0_D, Matrix.vecMulVec_apply, Pi.star_apply]
        ring
      rw [hfactor]
      have hconj : star (v_D D) ⬝ᵥ Wᴴ.mulVec (u_D D) = star (star (u_D D) ⬝ᵥ W.mulVec (v_D D)) := by
        simp only [dotProduct, mulVec, Matrix.conjTranspose_apply, Pi.star_apply, star_sum,
          star_mul', star_star]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hconj, horth, star_zero, mul_zero]
      rfl
    rw [hvec, dotProduct_zero]
  rw [hzero] at hpos
  exact lt_irrefl (0 : ℂ) hpos

/-! ### Part 5: Constructive Upper Bound (`E_D^[D^2 - D + 1]` Strictly Positive for All `D ≥ 2`) -/

/-- Constructive Frobenius representation: every `s ≥ (D - 1) * (D - 2)` lies in `⟨D - 1, D⟩`. -/
lemma frobenius_representable {D s : ℕ} (hD : 2 ≤ D) (hs : (D - 1) * (D - 2) ≤ s) :
    ∃ c₁ c₂ : ℕ, c₁ * (D - 1) + c₂ * D = s := by
  set q := s / D
  set r := s % D
  have hqr : r + D * q = s := Nat.mod_add_div s D
  have hr_lt : r < D := Nat.mod_lt s (by omega)
  by_cases hr0 : r = 0
  · refine ⟨0, q, ?_⟩
    rw [zero_mul, zero_add, Nat.mul_comm]
    omega
  · have hq_ge : D - 1 - r ≤ q := by
      by_contra hlt
      have hq_le : q ≤ D - 2 - r := by omega
      have h1 : (D : ℤ) * (q : ℤ) ≤ (D : ℤ) * ((D : ℤ) - 2 - (r : ℤ)) := by
        have hqZ : (q : ℤ) ≤ (D : ℤ) - 2 - (r : ℤ) := by omega
        nlinarith
      have h2 : ((D : ℤ) - 1) * ((D : ℤ) - 2) ≤ (r : ℤ) + (D : ℤ) * (q : ℤ) := by
        have hD1 : 1 ≤ D := by omega
        have hD2 : 2 ≤ D := hD
        have hcast : (((D - 1) * (D - 2) : ℕ) : ℤ) ≤ (s : ℤ) := Int.ofNat_le.mpr hs
        simp only [Nat.cast_mul, Nat.cast_sub hD1, Nat.cast_sub hD2, Nat.cast_one,
          Nat.cast_ofNat] at hcast
        have hqrZ : (r : ℤ) + (D : ℤ) * (q : ℤ) = (s : ℤ) := by exact_mod_cast hqr
        linarith
      have hr_ge : (1 : ℤ) ≤ (r : ℤ) := by omega
      have hD_ge : (2 : ℤ) ≤ (D : ℤ) := by omega
      nlinarith
    refine ⟨D - r, q - (D - 1 - r), ?_⟩
    have hZ : ((D - r : ℕ) : ℤ) * ((D - 1 : ℕ) : ℤ) +
        ((q - (D - 1 - r) : ℕ) : ℤ) * (D : ℤ) = (s : ℤ) := by
      have hD1 : 1 ≤ D := by omega
      have hrD : r ≤ D := by omega
      have hrD1 : r ≤ D - 1 := by omega
      have hqrZ : (r : ℤ) + (D : ℤ) * (q : ℤ) = (s : ℤ) := by exact_mod_cast hqr
      simp only [Nat.cast_sub hrD, Nat.cast_sub hD1, Nat.cast_sub hq_ge, Nat.cast_sub hrD1,
        Nat.cast_one]
      linarith
    exact_mod_cast hZ

/-- Explicit Kraus word realizing `A_D^a * B_Ds * A_D^b` with `c₁` blocks of length `D - 1`
and `c₂` blocks of length `D`. -/
def buildWord (D a b c₁ c₂ : ℕ) : List Bool :=
  List.replicate a false ++ [true] ++
  (List.replicate c₁ (List.replicate (D - 2) false ++ [true])).flatten ++
  (List.replicate c₂ (List.replicate (D - 1) false ++ [true])).flatten ++
  List.replicate b false

lemma buildWord_length {D : ℕ} (hD : 2 ≤ D) (a b c₁ c₂ : ℕ) :
    (buildWord D a b c₁ c₂).length = a + b + 1 + c₁ * (D - 1) + c₂ * D := by
  have h1 : D - 2 + 1 = D - 1 := by omega
  have h2 : D - 1 + 1 = D := by omega
  simp only [buildWord, List.length_append, List.length_replicate, List.length_cons, List.length_nil,
    List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul, zero_add, h1, h2]
  ring

private lemma wordUnnorm_blocks {D r : ℕ} (hD : 2 ≤ D) (hr : r = D - 2 ∨ r = D - 1) (c : ℕ) :
    B_Ds D * wordUnnorm D (List.replicate c (List.replicate r false ++ [true])).flatten = B_Ds D := by
  induction c with
  | zero => simp [wordUnnorm]
  | succ c ih =>
    rw [List.replicate_succ, List.flatten_cons, wordUnnorm_append, wordUnnorm_append,
      wordUnnorm_replicate_false, wordUnnorm, wordUnnorm]
    simp only [krausUnnorm, ite_true, Matrix.mul_one]
    calc
      B_Ds D * (A_D D ^ r * B_Ds D *
          wordUnnorm D (List.replicate c (List.replicate r false ++ [true])).flatten)
          = (B_Ds D * A_D D ^ r * B_Ds D) *
              wordUnnorm D (List.replicate c (List.replicate r false ++ [true])).flatten := by
            simp [Matrix.mul_assoc]
      _ = B_Ds D * wordUnnorm D (List.replicate c (List.replicate r false ++ [true])).flatten := by
            rw [B_Ds_mul_A_D_pow_mul_B_Ds hD r]; simp [hr]
      _ = B_Ds D := ih

lemma wordUnnorm_buildWord {D : ℕ} (hD : 2 ≤ D) (a b c₁ c₂ : ℕ) :
    wordUnnorm D (buildWord D a b c₁ c₂) = A_D D ^ a * B_Ds D * A_D D ^ b := by
  unfold buildWord
  simp only [wordUnnorm_append, wordUnnorm_replicate_false, wordUnnorm, krausUnnorm, ite_true,
    Matrix.mul_one]
  calc
    A_D D ^ a * B_Ds D *
        wordUnnorm D (List.replicate c₁ (List.replicate (D - 2) false ++ [true])).flatten *
        wordUnnorm D (List.replicate c₂ (List.replicate (D - 1) false ++ [true])).flatten *
        A_D D ^ b
        = A_D D ^ a *
            (B_Ds D *
              wordUnnorm D (List.replicate c₁ (List.replicate (D - 2) false ++ [true])).flatten) *
            wordUnnorm D (List.replicate c₂ (List.replicate (D - 1) false ++ [true])).flatten *
            A_D D ^ b := by simp [Matrix.mul_assoc]
    _ = A_D D ^ a *
          (B_Ds D *
            wordUnnorm D (List.replicate c₂ (List.replicate (D - 1) false ++ [true])).flatten) *
          A_D D ^ b := by
          rw [wordUnnorm_blocks hD (Or.inl rfl) c₁]; simp [Matrix.mul_assoc]
    _ = A_D D ^ a * B_Ds D * A_D D ^ b := by
          rw [wordUnnorm_blocks hD (Or.inr rfl) c₂]

/-- If a positive semidefinite complex matrix has all diagonal entries `0`, it is the zero matrix. -/
lemma eq_zero_of_posSemidef_diag_zero {D : ℕ} {X : Matrix (Fin D) (Fin D) ℂ}
    (hX : X.PosSemidef) (hdiag : ∀ i : Fin D, X i i = 0) : X = 0 := by
  ext i j
  by_cases hij : i = j
  · subst hij; exact hdiag i
  · by_contra hne
    have hH : X.IsHermitian := hX.1
    have hji : X j i = star (X i j) := by
      have := congr_fun (congr_fun hH j) i
      simpa [Matrix.conjTranspose_apply] using this.symm
    let v : Fin D → ℂ := fun k ↦ if k = i then 1 else if k = j then -star (X i j) else 0
    have hquad := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hX).2 v
    have hval : star v ⬝ᵥ X.mulVec v = -((2 * Complex.normSq (X i j) : ℝ) : ℂ) := by
      have hv_sum : ∀ k : Fin D, X.mulVec v k = X k i - star (X i j) * X k j := by
        intro k
        simp only [mulVec, dotProduct, v]
        rw [← Finset.sum_subset (s₁ := {i, j}) (Finset.subset_univ _)]
        · rw [Finset.sum_pair hij]
          simp [Ne.symm hij]; ring
        · intro l _ hl
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
          simp [hl.1, hl.2]
      simp only [dotProduct, hv_sum, Pi.star_apply, v]
      rw [← Finset.sum_subset (s₁ := {i, j}) (Finset.subset_univ _)]
      · rw [Finset.sum_pair hij]
        simp only [ite_true, hij, Ne.symm hij, ite_false, star_one, one_mul, star_neg, star_star,
          hdiag i, hdiag j, hji, zero_sub]
        push_cast
        rw [Complex.normSq_eq_conj_mul_self, Complex.star_def]
        ring
      · intro l _ hl
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
        simp [hl.1, hl.2]
    rw [hval, Complex.le_def] at hquad
    have hpos : (0 : ℝ) < Complex.normSq (X i j) := Complex.normSq_pos.mpr hne
    simp at hquad
    linarith

/-- Column `a` of `1 + A_D` equals `A_D^a |w⟩` when `a < D`. -/
lemma A_D_pow_mulVec_wVec_eq_col {D : ℕ} (hD : 2 ≤ D) (a i : Fin D) :
    (A_D D ^ a.val).mulVec (wVec D) i = (1 + A_D D) i a := by
  rw [mulVec, dotProduct]
  let k0 : Fin D := ⟨0, by omega⟩
  let k1 : Fin D := ⟨1, by omega⟩
  have hk01 : k0 ≠ k1 := by intro h; have := congrArg Fin.val h; simp [k0, k1] at this
  rw [← Finset.sum_subset (s₁ := {k0, k1}) (Finset.subset_univ _)]
  · rw [Finset.sum_pair hk01, A_D_pow_apply, A_D_pow_apply]
    simp only [wVec, k0, k1, true_or, or_true, ite_true, mul_one, zero_add, Matrix.add_apply,
      Matrix.one_apply, A_D, Matrix.of_apply]
    have h0 : (i.val = a.val) ↔ (i = a) := ⟨Fin.ext, congrArg Fin.val⟩
    have h1 : (i.val = 1 + a.val) ↔ (i.val = a.val + 1) := by omega
    simp [h0, h1]
  · intro k _ hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    have h0 : k.val ≠ 0 := fun h ↦ hk.1 (Fin.ext h)
    have h1 : k.val ≠ 1 := fun h ↦ hk.2 (Fin.ext h)
    simp [wVec, h0, h1]

/-- **All-`D` Upper Bound (`q(E_D) ≤ D^2 - D + 1`):** `E_D^[D^2 - D + 1]` is strictly positive
on every nonzero positive semidefinite matrix `X ∈ M_D(ℂ)`. -/
theorem E_D_iter_posDef_at_D2_minus_D_plus_1 {D : ℕ} (hD : 2 ≤ D)
    (X : Matrix (Fin D) (Fin D) ℂ) (hX : X.PosSemidef) (hne : X ≠ 0) :
    ((E_D D)^[D * D - D + 1] X).PosDef := by
  have hpsd : ((E_D D)^[D * D - D + 1] X).PosSemidef := by
    clear hne
    induction (D * D - D + 1) with
    | zero => simpa using hX
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact E_D_posSemidef D _ ih
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hpsd.1, ?_⟩
  intro u hu
  have hnonneg : (0 : ℂ) ≤ star u ⬝ᵥ ((E_D D)^[D * D - D + 1] X).mulVec u :=
    (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 u
  refine lt_of_le_of_ne hnonneg ?_
  intro hzero_eq
  have hzero : star u ⬝ᵥ ((E_D D)^[D * D - D + 1] X).mulVec u = 0 := hzero_eq.symm
  rw [quad_E_D_iter] at hzero
  -- Every summand in the Kraus expansion has real part ≥ 0, hence every summand has real part 0.
  have hterm_zero : ∀ f : Fin (D * D - D + 1) → Bool,
      star ((wordProd D (List.ofFn f))ᴴ.mulVec u) ⬝ᵥ
        X.mulVec ((wordProd D (List.ofFn f))ᴴ.mulVec u) = 0 := by
    have hre_all : ∀ f : Fin (D * D - D + 1) → Bool,
        0 ≤ (star ((wordProd D (List.ofFn f))ᴴ.mulVec u) ⬝ᵥ
          X.mulVec ((wordProd D (List.ofFn f))ᴴ.mulVec u)).re := fun f ↦
      (Complex.le_def.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hX).2 _)).1
    have hsum_re : ∑ f : Fin (D * D - D + 1) → Bool,
        (star ((wordProd D (List.ofFn f))ᴴ.mulVec u) ⬝ᵥ
          X.mulVec ((wordProd D (List.ofFn f))ᴴ.mulVec u)).re = 0 := by
      have := congrArg Complex.re hzero
      simpa using this
    intro f
    have hre0 := (Finset.sum_eq_zero_iff_of_nonneg (fun g _ ↦ hre_all g)).mp hsum_re f
      (Finset.mem_univ f)
    have him0 : (star ((wordProd D (List.ofFn f))ᴴ.mulVec u) ⬝ᵥ
        X.mulVec ((wordProd D (List.ofFn f))ᴴ.mulVec u)).im = 0 :=
      (Complex.le_def.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hX).2 _)).2.symm
    exact Complex.ext hre0 him0
  -- Pick `a : Fin D` with `α := ((1 + A_D)ᴴ *ᵥ u) a ≠ 0` by injectivity of `(1 + A_D)ᴴ`.
  have hAu : ((1 + A_D D)ᴴ).mulVec u ≠ 0 :=
    fun h ↦ hu (one_add_A_D_conjTranspose_mulVec_injective u h)
  have hex_a : ∃ a : Fin D, ((1 + A_D D)ᴴ).mulVec u a ≠ 0 := by
    by_contra h; push Not at h; exact hAu (funext h)
  rcases hex_a with ⟨a, ha_ne⟩
  -- For every `j : Fin D`, set `b := D - 1 - j.val`, build word `w_{a,b}` of length `D^2 - D + 1`,
  -- and deduce `X j j = 0`.
  have hdiag : ∀ j : Fin D, X j j = 0 := by
    intro j
    set b : ℕ := D - 1 - j.val
    have hab : a.val + b ≤ D * D - D := by
      have ha_le : a.val ≤ D - 1 := by omega
      have hb_le : b ≤ D - 1 := by omega
      have hDD : 2 * D ≤ D * D := Nat.mul_le_mul_right D hD
      have hZ : ((a.val + b : ℕ) : ℤ) ≤ ((D * D - D : ℕ) : ℤ) := by
        have hD1 : 1 ≤ D := by omega
        have hDD1 : D ≤ D * D := Nat.le_mul_self D
        have haZ : (a.val : ℤ) ≤ (D : ℤ) - 1 := by omega
        have hbZ : (b : ℤ) ≤ (D : ℤ) - 1 := by omega
        have hDZ : (2 : ℤ) ≤ (D : ℤ) := by exact_mod_cast hD
        simp only [Nat.cast_add, Nat.cast_sub hDD1, Nat.cast_mul]
        nlinarith
      exact_mod_cast hZ
    have hs_ge : (D - 1) * (D - 2) ≤ D * D - D - (a.val + b) := by
      have hZ : (((D - 1) * (D - 2) : ℕ) : ℤ) ≤ ((D * D - D - (a.val + b) : ℕ) : ℤ) := by
        have hD1 : 1 ≤ D := by omega
        have hD2 : 2 ≤ D := hD
        have hDD : D ≤ D * D := Nat.le_mul_self D
        have haZ : (a.val : ℤ) ≤ (D : ℤ) - 1 := by omega
        have hbZ : (b : ℤ) ≤ (D : ℤ) - 1 := by omega
        simp only [Nat.cast_mul, Nat.cast_sub hD1, Nat.cast_sub hD2, Nat.cast_sub hDD,
          Nat.cast_sub hab, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
        nlinarith
      exact_mod_cast hZ
    rcases frobenius_representable hD hs_ge with ⟨c₁, c₂, hcs⟩
    let w := buildWord D a.val b c₁ c₂
    have hw_len : w.length = D * D - D + 1 := by
      rw [buildWord_length hD]
      omega
    let f : Fin (D * D - D + 1) → Bool := fun idx ↦ w[idx.val]'(by omega)
    have hofFn : List.ofFn f = w := by
      apply List.ext_getElem (by simp [hw_len])
      intro n h1 h2
      rw [List.getElem_ofFn]
    have hf0 := hterm_zero f
    rw [hofFn, wordProd_eq_smul_wordUnnorm, wordUnnorm_buildWord hD] at hf0
    set sfac : ℂ := ((Real.sqrt 2 : ℂ)⁻¹) ^ w.count true
    have hsfac_ne : sfac ≠ 0 := by
      apply pow_ne_zero
      apply inv_ne_zero
      have hpos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      exact_mod_cast ne_of_gt hpos
    -- Evaluate `(A_D^a * B_Ds * A_D^b)ᴴ *ᵥ u`: it is `α • e_j` where `α = ((1 + A_D)ᴴ *ᵥ u) a`!
    set α : ℂ := ((1 + A_D D)ᴴ).mulVec u a
    have hW_vec : (A_D D ^ a.val * B_Ds D * A_D D ^ b)ᴴ.mulVec u =
        fun k ↦ if k = j then α else 0 := by
      ext k
      rw [mulVec, dotProduct]
      simp_rw [Matrix.conjTranspose_apply, A_pow_B_Ds_A_pow_apply hD]
      have hkj : (D - 1 = k.val + b) ↔ (k = j) := by
        constructor
        · intro h; exact Fin.ext (by omega)
        · rintro rfl; omega
      by_cases hk : k = j
      · have hkb : D - 1 = k.val + b := hkj.mpr hk
        simp only [hk, hkb, ite_true, mul_one]
        simp_rw [A_D_pow_mulVec_wVec_eq_col hD a]
        rfl
      · have hkb : ¬ (D - 1 = k.val + b) := fun h ↦ hk (hkj.mp h)
        simp only [hk, hkb, ite_false, mul_zero, star_zero, zero_mul, Finset.sum_const_zero]
    have hvec_smul : (sfac • (A_D D ^ a.val * B_Ds D * A_D D ^ b))ᴴ.mulVec u =
        fun k ↦ if k = j then star sfac * α else 0 := by
      rw [conjTranspose_smul, Matrix.smul_mulVec, hW_vec]
      ext k; by_cases hk : k = j <;> simp [hk]
    rw [hvec_smul] at hf0
    have hquad_j :
        star (fun k : Fin D ↦ if k = j then star sfac * α else 0) ⬝ᵥ
          X.mulVec (fun k : Fin D ↦ if k = j then star sfac * α else 0) =
        star (star sfac * α) * (star sfac * α) * X j j := by
      have hXv : ∀ k : Fin D, X.mulVec (fun l : Fin D ↦ if l = j then star sfac * α else 0) k =
          X k j * (star sfac * α) := by
        intro k
        simp only [mulVec, dotProduct]
        rw [Finset.sum_eq_single j]
        · simp
        · intro l _ hl; simp [hl]
        · intro hc; exact absurd (Finset.mem_univ j) hc
      simp only [dotProduct, hXv, Pi.star_apply]
      rw [Finset.sum_eq_single j]
      · simp; ring
      · intro k _ hk; simp [hk]
      · intro hc; exact absurd (Finset.mem_univ j) hc
    rw [hquad_j] at hf0
    have hcoef_ne : star (star sfac * α) * (star sfac * α) ≠ 0 := by
      have h1 : star sfac * α ≠ 0 := mul_ne_zero (star_ne_zero.mpr hsfac_ne) ha_ne
      exact mul_ne_zero (star_ne_zero.mpr h1) h1
    exact (mul_eq_zero.mp hf0).resolve_left hcoef_ne
  exact hne (eq_zero_of_posSemidef_diag_zero hX hdiag)

/-- **Main All-`D` Primitivity Theorem (Theorem 2):**
For every integer `D ≥ 2`, `E_D` is a CPTP channel (`φ_D` is unital, CP, Schwarz) with faithful
Perron–Frobenius invariant state `ρ_D`, and its exact primitivity index is `D^2 - D + 1`. -/
theorem theorem2_allD_cptp_primitivity_exact (D : ℕ) (hD : 2 ≤ D) :
    (∀ X, (E_D D X).trace = X.trace) ∧
    φ_D D 1 = 1 ∧
    (∀ (k : ℕ) (Y : Matrix (Fin D × Fin k) (Fin D × Fin k) ℂ),
      Y.PosSemidef → (twoKrausAmplified (A_D D) (B_D D) Y).PosSemidef) ∧
    (∀ A, (φ_D D (Aᴴ * A) - (φ_D D A)ᴴ * φ_D D A).PosSemidef) ∧
    E_D D (ρ_D D) = ρ_D D ∧
    (ρ_D D).trace = 1 ∧
    (ρ_D D).PosDef ∧
    (∃ P, P.PosSemidef ∧ P ≠ 0 ∧ ¬ ((E_D D)^[D * D - D] P).PosDef) ∧
    (∀ X, X.PosSemidef → X ≠ 0 → ((E_D D)^[D * D - D + 1] X).PosDef) :=
  ⟨E_D_trace_preserving hD, φ_D_unital hD, φ_D_completelyPositive D, φ_D_schwarz hD,
    E_D_ρ_D_fixed hD, ρ_D_trace hD, ρ_D_posDef hD,
    E_D_iter_not_posDef_at_D2_minus_D hD, E_D_iter_posDef_at_D2_minus_D_plus_1 hD⟩

end QuantumWielandt
