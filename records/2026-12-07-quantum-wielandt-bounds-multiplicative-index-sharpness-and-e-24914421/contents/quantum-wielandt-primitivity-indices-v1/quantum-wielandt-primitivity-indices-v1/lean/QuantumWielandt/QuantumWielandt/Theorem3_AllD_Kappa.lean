import QuantumWielandt.Theorem2_AllD_Primitivity

/-!
# Theorem 3: Exact All-Dimension Multiplicative Index `κ(Φ_D^{bistoch}) = 2D - 2`

For every integer `D ≥ 2`, we formalize the explicit two-Kraus bistochastic quantum channel
`Φ_bistoch D X = U_D (P_D X P_D + Q_D X Q_D) U_Dᴴ`, where
- `Q_D = |D-1⟩⟨D-1|`, `P_D = I_D - Q_D`,
- `S_D = ∑_{j=0}^{D-1} |(j+1) mod D⟩⟨j|` (cyclic shift),
- `H01_D = H_2 ⊕ I_{D-2}` (Hadamard gate on `span{|0⟩, |1⟩}`),
- `U_D = S_D * H01_D`.

Using the literal definition of the multiplicative domain
`multDomain T X := T (Xᴴ * X) = (T X)ᴴ * T X ∧ T (X * Xᴴ) = T X * (T X)ᴴ`,
we prove with zero `sorry`, zero custom axioms, and zero `native_decide` for every `D ≥ 2`:
1. `Φ_bistoch D` is bistochastic (unital and trace-preserving), completely positive, and satisfies
   the Schwarz inequality.
2. For every `m : ℕ`, `multDomain ((Φ_bistoch D)^[m]) X` holds if and only if `X` commutes with
   every rank-1 orbit projection `|v_k⟩⟨v_k|` (`0 ≤ k < m`), where `v_k = (U_Dᴴ)^k |D-1⟩`.
3. For every `m ≤ 2D - 3`, `multDomain ((Φ_bistoch D)^[m])` is strictly larger than `ℂ · I_D`
   (witnessed explicitly by `|1⟩⟨1|` at `D = 2` and `|−⟩⟨−|_{01}` for `D ≥ 3`).
4. At `m = 2D - 2`, `multDomain ((Φ_bistoch D)^[2D - 2]) = ℂ · I_D`.

Hence `κ(Φ_D^{bistoch}) = 2D - 2` for every `D ≥ 2`, proving sharpness of the Jaques–Rahaman
bound `κ(Φ) ≤ 2D - 2` in every dimension.
-/

open Matrix Complex
open scoped ComplexOrder

namespace QuantumWielandt

/-! ### Definitions: Bistochastic Channel `Φ_bistoch D` and Literal Multiplicative Domain -/

/-- Literal multiplicative domain of a map `T : M_D(ℂ) → M_D(ℂ)`. -/
def multDomain {D : ℕ} (T : Matrix (Fin D) (Fin D) ℂ → Matrix (Fin D) (Fin D) ℂ)
    (X : Matrix (Fin D) (Fin D) ℂ) : Prop :=
  T (Xᴴ * X) = (T X)ᴴ * T X ∧ T (X * Xᴴ) = T X * (T X)ᴴ

/-- Rank-1 projection `Q_D = |D - 1⟩⟨D - 1|`. -/
def Q_D (D : ℕ) : Matrix (Fin D) (Fin D) ℂ :=
  Matrix.of fun i j ↦ if i.val = D - 1 ∧ j.val = D - 1 then 1 else 0

/-- Complementary rank-`(D - 1)` projection `P_D = I_D - Q_D`. -/
def P_D (D : ℕ) : Matrix (Fin D) (Fin D) ℂ :=
  1 - Q_D D

/-- Cyclic shift `S_D = ∑_{j=0}^{D-1} |(j + 1) mod D⟩⟨j|`. -/
def S_D (D : ℕ) : Matrix (Fin D) (Fin D) ℂ :=
  Matrix.of fun i j ↦ if i.val = (j.val + 1) % D then 1 else 0

/-- Hadamard gate on `{0, 1}` extended by identity on `{2, ..., D - 1}`. -/
noncomputable def H01_D (D : ℕ) : Matrix (Fin D) (Fin D) ℂ :=
  Matrix.of fun i j ↦
    if i.val = 0 ∧ j.val = 0 then (Real.sqrt 2 : ℂ)⁻¹
    else if i.val = 0 ∧ j.val = 1 then (Real.sqrt 2 : ℂ)⁻¹
    else if i.val = 1 ∧ j.val = 0 then (Real.sqrt 2 : ℂ)⁻¹
    else if i.val = 1 ∧ j.val = 1 then -((Real.sqrt 2 : ℂ)⁻¹)
    else if i = j then 1
    else 0

/-- Unitary `U_D = S_D * H01_D`. -/
noncomputable def U_D (D : ℕ) : Matrix (Fin D) (Fin D) ℂ :=
  S_D D * H01_D D

/-- Rank-1 pinching map `D_PQ(X) = P_D X P_D + Q_D X Q_D`. -/
def dephPQ (D : ℕ) (X : Matrix (Fin D) (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ :=
  P_D D * X * P_D D + Q_D D * X * Q_D D

/-- Explicit 2-Kraus bistochastic channel `Φ_bistoch D X = U_D (P_D X P_D + Q_D X Q_D) U_Dᴴ`. -/
noncomputable def Φ_bistoch (D : ℕ) (X : Matrix (Fin D) (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ :=
  U_D D * dephPQ D X * (U_D D)ᴴ

/-- Standard basis vector `e_r` in `ℂ^D`. -/
def basisVec (D : ℕ) (r : ℕ) : Fin D → ℂ :=
  fun i ↦ if i.val = r then 1 else 0

/-- Orbit vector `v_k = (U_Dᴴ)^k |D - 1⟩`. -/
noncomputable def orbitVec (D k : ℕ) : Fin D → ℂ :=
  (((U_D D)ᴴ) ^ k).mulVec (basisVec D (D - 1))

/-- Rank-1 orbit projection `|v_k⟩⟨v_k|`. -/
noncomputable def projOrbit (D k : ℕ) : Matrix (Fin D) (Fin D) ℂ :=
  Matrix.vecMulVec (orbitVec D k) (star (orbitVec D k))

/-! ### Part 1: Basic Projection, Unitarity, and Bistochasticity Lemmas -/

private lemma inv_sqrt_two_sq :
    ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (1 / 2 : ℂ) := by
  have hr : ((Real.sqrt 2 : ℝ)⁻¹) * ((Real.sqrt 2 : ℝ)⁻¹) = (1 / 2 : ℝ) := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hc := congrArg ((↑) : ℝ → ℂ) hr
  simpa using hc

private lemma star_inv_sqrt_two'' : star ((Real.sqrt 2 : ℂ)⁻¹) = (Real.sqrt 2 : ℂ)⁻¹ := by
  rw [Complex.star_def, map_inv₀, Complex.conj_ofReal]

private lemma inv_sqrt_two_ne_zero : ((Real.sqrt 2 : ℂ)⁻¹) ≠ 0 := by
  apply inv_ne_zero
  have hpos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  exact_mod_cast ne_of_gt hpos

lemma Q_D_conjTranspose (D : ℕ) : (Q_D D)ᴴ = Q_D D := by
  ext i j
  simp only [Matrix.conjTranspose_apply, Q_D, Matrix.of_apply]
  by_cases h : j.val = D - 1 ∧ i.val = D - 1
  · simp [h.1, h.2]
  · have h' : ¬ (i.val = D - 1 ∧ j.val = D - 1) := fun ⟨hi, hj⟩ ↦ h ⟨hj, hi⟩
    simp [h, h']

lemma P_D_conjTranspose (D : ℕ) : (P_D D)ᴴ = P_D D := by
  simp [P_D, conjTranspose_sub, Q_D_conjTranspose]

lemma Q_D_mul_Q_D {D : ℕ} (hD : 2 ≤ D) : Q_D D * Q_D D = Q_D D := by
  ext i j
  rw [Matrix.mul_apply]
  let d1 : Fin D := ⟨D - 1, by omega⟩
  rw [Finset.sum_eq_single d1]
  · simp only [Q_D, Matrix.of_apply, d1, and_true, true_and]
    by_cases hi : i.val = D - 1 <;> by_cases hj : j.val = D - 1 <;> simp [hi, hj]
  · intro k _ hk
    have hne : k.val ≠ D - 1 := fun h ↦ hk (Fin.ext h)
    simp [Q_D, hne]
  · intro hc; exact absurd (Finset.mem_univ d1) hc

lemma P_D_add_Q_D (D : ℕ) : P_D D + Q_D D = 1 := by
  simp [P_D]

lemma P_D_mul_P_D {D : ℕ} (hD : 2 ≤ D) : P_D D * P_D D = P_D D := by
  simp only [P_D, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Q_D_mul_Q_D hD]
  abel

lemma P_D_mul_Q_D {D : ℕ} (hD : 2 ≤ D) : P_D D * Q_D D = 0 := by
  simp [P_D, Matrix.sub_mul, Q_D_mul_Q_D hD]

lemma Q_D_mul_P_D {D : ℕ} (hD : 2 ≤ D) : Q_D D * P_D D = 0 := by
  simp [P_D, Matrix.mul_sub, Q_D_mul_Q_D hD]

/-- Cyclic successor on `Fin D` (`D ≥ 1`). -/
def succMod {D : ℕ} (hD : 0 < D) (j : Fin D) : Fin D :=
  ⟨(j.val + 1) % D, Nat.mod_lt _ hD⟩

/-- Cyclic predecessor on `Fin D` (`D ≥ 1`). -/
def predMod {D : ℕ} (hD : 0 < D) (i : Fin D) : Fin D :=
  ⟨(i.val + D - 1) % D, Nat.mod_lt _ hD⟩

lemma succMod_eq_iff {D : ℕ} (hD : 0 < D) (i j : Fin D) :
    i = succMod hD j ↔ j = predMod hD i := by
  constructor
  · intro h
    have hv : i.val = (j.val + 1) % D := congrArg Fin.val h
    apply Fin.ext
    dsimp [predMod]
    rw [hv]
    by_cases hj : j.val + 1 < D
    · rw [Nat.mod_eq_of_lt hj]
      have h1 : j.val + 1 + D - 1 = j.val + D := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
    · have hj_eq : j.val + 1 = D := by omega
      rw [hj_eq, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]
      omega
  · intro h
    have hv : j.val = (i.val + D - 1) % D := congrArg Fin.val h
    apply Fin.ext
    dsimp [succMod]
    rw [hv]
    by_cases hi : i.val = 0
    · rw [hi, zero_add, Nat.mod_eq_of_lt (by omega : D - 1 < D)]
      have h1 : D - 1 + 1 = D := by omega
      rw [h1, Nat.mod_self]
    · have h1 : i.val + D - 1 = (i.val - 1) + D := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : i.val - 1 < D)]
      have h2 : i.val - 1 + 1 = i.val := by omega
      rw [h2, Nat.mod_eq_of_lt i.isLt]

lemma S_D_apply_eq_succMod {D : ℕ} (hD : 0 < D) (i j : Fin D) :
    S_D D i j = if i = succMod hD j then 1 else 0 := by
  simp only [S_D, Matrix.of_apply]
  have h : (i.val = (j.val + 1) % D) ↔ (i = succMod hD j) :=
    ⟨fun hv ↦ Fin.ext hv, fun heq ↦ congrArg Fin.val heq⟩
  simp [h]

lemma S_D_conjTranspose_mul_self {D : ℕ} (hD : 0 < D) : (S_D D)ᴴ * S_D D = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp_rw [Matrix.conjTranspose_apply, S_D_apply_eq_succMod hD]
  rw [Finset.sum_eq_single (succMod hD i)]
  · simp only [ite_true, star_one, one_mul]
    have h1 : predMod hD (succMod hD i) = i := ((succMod_eq_iff hD _ _).mp rfl).symm
    have h : (succMod hD i = succMod hD j) ↔ (i = j) := by
      rw [succMod_eq_iff hD, h1]; exact eq_comm
    by_cases hij : i = j <;> simp [h, hij]
  · intro k _ hk
    simp [hk]
  · intro hc; exact absurd (Finset.mem_univ _) hc

lemma S_D_mul_conjTranspose {D : ℕ} (hD : 0 < D) : S_D D * (S_D D)ᴴ = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp_rw [Matrix.conjTranspose_apply, S_D_apply_eq_succMod hD]
  rw [Finset.sum_eq_single (predMod hD i)]
  · have hi : i = succMod hD (predMod hD i) := (succMod_eq_iff hD _ _).mpr rfl
    have hj : (j = succMod hD (predMod hD i)) ↔ (i = j) := by
      rw [← hi]; exact eq_comm
    rw [if_pos hi, one_mul]
    by_cases hij : i = j
    · rw [if_pos (hj.mpr hij), if_pos hij, star_one]
    · rw [if_neg (fun h ↦ hij (hj.mp h)), if_neg hij, star_zero]
  · intro k _ hk
    have hne : i ≠ succMod hD k := fun h ↦ hk ((succMod_eq_iff hD i k).mp h)
    simp [hne]
  · intro hc; exact absurd (Finset.mem_univ _) hc

lemma S_D_conjTranspose_mulVec {D : ℕ} (hD : 0 < D) (v : Fin D → ℂ) (i : Fin D) :
    ((S_D D)ᴴ.mulVec v) i = v (succMod hD i) := by
  rw [mulVec, dotProduct]
  simp_rw [Matrix.conjTranspose_apply, S_D_apply_eq_succMod hD]
  rw [Finset.sum_eq_single (succMod hD i)]
  · simp
  · intro k _ hk; simp [hk]
  · intro hc; exact absurd (Finset.mem_univ _) hc

lemma H01_D_conjTranspose (D : ℕ) : (H01_D D)ᴴ = H01_D D := by
  ext i j
  simp only [Matrix.conjTranspose_apply, H01_D, Matrix.of_apply]
  by_cases hi0 : i.val = 0 <;> by_cases hj0 : j.val = 0 <;>
    by_cases hi1 : i.val = 1 <;> by_cases hj1 : j.val = 1 <;>
    simp [hi0, hj0, hi1, hj1, eq_comm]

lemma H01_D_mul_self {D : ℕ} (hD : 2 ≤ D) : H01_D D * H01_D D = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  let k0 : Fin D := ⟨0, by omega⟩
  let k1 : Fin D := ⟨1, by omega⟩
  have hk01 : k0 ≠ k1 := by intro h; have := congrArg Fin.val h; simp [k0, k1] at this
  by_cases hi01 : i.val = 0 ∨ i.val = 1
  · rw [← Finset.sum_subset (s₁ := {k0, k1}) (Finset.subset_univ _)]
    · rw [Finset.sum_pair hk01]
      rcases hi01 with hi0 | hi1
      · by_cases hj0 : j.val = 0
        · have hij : i = j := Fin.ext (by omega)
          simp only [H01_D, Matrix.of_apply, k0, k1, hj0, hij, and_self, ite_true,
            Nat.zero_ne_one, Nat.one_ne_zero, and_false, false_and, ite_false]
          rw [inv_sqrt_two_sq]; norm_num
        · by_cases hj1 : j.val = 1
          · have hij : i ≠ j := fun h ↦ hj0 (h ▸ hi0)
            simp only [H01_D, Matrix.of_apply, k0, k1, hi0, hj1, hij, and_self,
              ite_true, Nat.zero_ne_one, Nat.one_ne_zero, and_false, false_and, ite_false,
              mul_neg, add_neg_cancel]
          · have hij : i ≠ j := fun h ↦ hj0 (h ▸ hi0)
            have hk0j : k0 ≠ j := fun h ↦ hj0 (by rw [← h])
            have hk1j : k1 ≠ j := fun h ↦ hj1 (by rw [← h])
            simp [H01_D, k0, k1, hi0, hj0, hj1, hij, hk0j, hk1j]
      · by_cases hj0 : j.val = 0
        · have hij : i ≠ j := fun h ↦ by subst h; omega
          simp only [H01_D, Matrix.of_apply, k0, k1, hi1, hj0, hij, and_self, ite_true,
            Nat.zero_ne_one, Nat.one_ne_zero, and_false, false_and, ite_false, neg_mul,
            add_neg_cancel]
        · by_cases hj1 : j.val = 1
          · have hij : i = j := Fin.ext (by omega)
            simp only [H01_D, Matrix.of_apply, k0, k1, hj1, hij, and_self,
              ite_true, Nat.zero_ne_one, Nat.one_ne_zero, and_false, false_and, ite_false,
              neg_mul_neg]
            rw [inv_sqrt_two_sq]; norm_num
          · have hij : i ≠ j := fun h ↦ hj1 (h ▸ hi1)
            have hk0j : k0 ≠ j := fun h ↦ hj0 (by rw [← h])
            have hk1j : k1 ≠ j := fun h ↦ hj1 (by rw [← h])
            simp [H01_D, k0, k1, hi1, hj0, hj1, hij, hk0j, hk1j]
    · intro k _ hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      have hk0 : k.val ≠ 0 := fun h ↦ hk.1 (Fin.ext h)
      have hk1 : k.val ≠ 1 := fun h ↦ hk.2 (Fin.ext h)
      have hik : i ≠ k := by rintro rfl; rcases hi01 with h | h <;> contradiction
      simp [H01_D, hk0, hk1, hik]
  · push Not at hi01
    rw [Finset.sum_eq_single i]
    · simp only [H01_D, Matrix.of_apply, hi01.1, hi01.2, false_and, ite_false, ite_true, one_mul]
    · intro k _ hk
      simp [H01_D, hi01.1, hi01.2, Ne.symm hk]
    · intro hc; exact absurd (Finset.mem_univ i) hc

lemma U_D_conjTranspose_mul_self {D : ℕ} (hD : 2 ≤ D) : (U_D D)ᴴ * U_D D = 1 := by
  calc
    (U_D D)ᴴ * U_D D = (H01_D D)ᴴ * ((S_D D)ᴴ * S_D D) * H01_D D := by
      simp [U_D, conjTranspose_mul, Matrix.mul_assoc]
    _ = H01_D D * 1 * H01_D D := by rw [H01_D_conjTranspose, S_D_conjTranspose_mul_self (by omega)]
    _ = 1 := by simpa using H01_D_mul_self hD

lemma U_D_mul_conjTranspose {D : ℕ} (hD : 2 ≤ D) : U_D D * (U_D D)ᴴ = 1 := by
  calc
    U_D D * (U_D D)ᴴ = S_D D * (H01_D D * (H01_D D)ᴴ) * (S_D D)ᴴ := by
      simp [U_D, conjTranspose_mul, Matrix.mul_assoc]
    _ = S_D D * 1 * (S_D D)ᴴ := by rw [H01_D_conjTranspose, H01_D_mul_self hD]
    _ = 1 := by simpa using S_D_mul_conjTranspose (by omega)

lemma Φ_bistoch_eq_twoKrausMap (D : ℕ) (X : Matrix (Fin D) (Fin D) ℂ) :
    Φ_bistoch D X = twoKrausMap (P_D D * (U_D D)ᴴ) (Q_D D * (U_D D)ᴴ) X := by
  unfold Φ_bistoch dephPQ twoKrausMap
  simp [conjTranspose_mul, P_D_conjTranspose, Q_D_conjTranspose, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_assoc]

lemma Φ_bistoch_kraus_unital_cond {D : ℕ} (hD : 2 ≤ D) :
    (P_D D * (U_D D)ᴴ)ᴴ * (P_D D * (U_D D)ᴴ) + (Q_D D * (U_D D)ᴴ)ᴴ * (Q_D D * (U_D D)ᴴ) = 1 := by
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, P_D_conjTranspose, Q_D_conjTranspose]
  calc
    U_D D * P_D D * (P_D D * (U_D D)ᴴ) + U_D D * Q_D D * (Q_D D * (U_D D)ᴴ)
        = U_D D * (P_D D * P_D D + Q_D D * Q_D D) * (U_D D)ᴴ := by noncomm_ring
    _ = U_D D * (P_D D + Q_D D) * (U_D D)ᴴ := by rw [P_D_mul_P_D hD, Q_D_mul_Q_D hD]
    _ = U_D D * 1 * (U_D D)ᴴ := by rw [P_D_add_Q_D]
    _ = 1 := by simpa using U_D_mul_conjTranspose hD

theorem Φ_bistoch_unital {D : ℕ} (hD : 2 ≤ D) : Φ_bistoch D 1 = 1 := by
  rw [Φ_bistoch_eq_twoKrausMap]
  unfold twoKrausMap
  simpa using Φ_bistoch_kraus_unital_cond hD

theorem Φ_bistoch_trace_preserving {D : ℕ} (hD : 2 ≤ D) (X : Matrix (Fin D) (Fin D) ℂ) :
    (Φ_bistoch D X).trace = X.trace := by
  unfold Φ_bistoch dephPQ
  rw [Matrix.trace_mul_cycle (U_D D) _ (U_D D)ᴴ, U_D_conjTranspose_mul_self hD, one_mul,
    Matrix.trace_add, Matrix.trace_mul_cycle (P_D D) X (P_D D),
    Matrix.trace_mul_cycle (Q_D D) X (Q_D D), P_D_mul_P_D hD, Q_D_mul_Q_D hD,
    ← Matrix.trace_add, ← Matrix.add_mul, P_D_add_Q_D, one_mul]

theorem Φ_bistoch_completelyPositive (D : ℕ) :
    ∀ (k : ℕ) (Y : Matrix (Fin D × Fin k) (Fin D × Fin k) ℂ),
      Y.PosSemidef → (twoKrausAmplified (P_D D * (U_D D)ᴴ) (Q_D D * (U_D D)ᴴ) Y).PosSemidef :=
  twoKrausMap_completelyPositive _ _

theorem Φ_bistoch_posSemidef (D : ℕ) (X : Matrix (Fin D) (Fin D) ℂ) (hX : X.PosSemidef) :
    (Φ_bistoch D X).PosSemidef := by
  rw [Φ_bistoch_eq_twoKrausMap]
  exact twoKrausMap_posSemidef _ _ _ hX

theorem Φ_bistoch_schwarz {D : ℕ} (hD : 2 ≤ D) (A : Matrix (Fin D) (Fin D) ℂ) :
    (Φ_bistoch D (Aᴴ * A) - (Φ_bistoch D A)ᴴ * Φ_bistoch D A).PosSemidef := by
  simp only [Φ_bistoch_eq_twoKrausMap]
  exact twoKrausMap_schwarz _ _ (Φ_bistoch_kraus_unital_cond hD) A

/-! ### Part 2: Exact Commutant Characterization of `multDomain ((Φ_bistoch D)^[m])` -/

private lemma Φ_bistoch_add (D : ℕ) (A B : Matrix (Fin D) (Fin D) ℂ) :
    Φ_bistoch D (A + B) = Φ_bistoch D A + Φ_bistoch D B := by
  unfold Φ_bistoch dephPQ; noncomm_ring

private lemma Φ_bistoch_sub (D : ℕ) (A B : Matrix (Fin D) (Fin D) ℂ) :
    Φ_bistoch D (A - B) = Φ_bistoch D A - Φ_bistoch D B := by
  unfold Φ_bistoch dephPQ; noncomm_ring

private lemma Φ_bistoch_iter_add (D m : ℕ) (A B : Matrix (Fin D) (Fin D) ℂ) :
    (Φ_bistoch D)^[m] (A + B) = (Φ_bistoch D)^[m] A + (Φ_bistoch D)^[m] B := by
  induction m generalizing A B with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply,
      Φ_bistoch_add, ih]

private lemma Φ_bistoch_iter_sub (D m : ℕ) (A B : Matrix (Fin D) (Fin D) ℂ) :
    (Φ_bistoch D)^[m] (A - B) = (Φ_bistoch D)^[m] A - (Φ_bistoch D)^[m] B := by
  induction m generalizing A B with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply,
      Φ_bistoch_sub, ih]

private lemma Φ_bistoch_iter_posSemidef (D m : ℕ) (A : Matrix (Fin D) (Fin D) ℂ)
    (hA : A.PosSemidef) : ((Φ_bistoch D)^[m] A).PosSemidef := by
  induction m generalizing A with
  | zero => simpa using hA
  | succ m ih =>
    rw [Function.iterate_succ_apply]
    exact ih _ (Φ_bistoch_posSemidef D A hA)

private lemma Φ_bistoch_iter_trace {D : ℕ} (hD : 2 ≤ D) (m : ℕ) (A : Matrix (Fin D) (Fin D) ℂ) :
    ((Φ_bistoch D)^[m] A).trace = A.trace := by
  induction m generalizing A with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply, ih, Φ_bistoch_trace_preserving hD]

private lemma Φ_bistoch_iter_schwarz {D : ℕ} (hD : 2 ≤ D) :
    ∀ (m : ℕ) (A : Matrix (Fin D) (Fin D) ℂ),
      ((Φ_bistoch D)^[m] (Aᴴ * A) - ((Φ_bistoch D)^[m] A)ᴴ * (Φ_bistoch D)^[m] A).PosSemidef := by
  intro m
  induction m with
  | zero =>
    intro A
    simp only [Function.iterate_zero, id_eq, sub_self]
    exact Matrix.PosSemidef.zero
  | succ m ih =>
    intro A
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    have hsplit :
        (Φ_bistoch D)^[m] (Φ_bistoch D (Aᴴ * A)) -
          ((Φ_bistoch D)^[m] (Φ_bistoch D A))ᴴ * (Φ_bistoch D)^[m] (Φ_bistoch D A) =
        (Φ_bistoch D)^[m] (Φ_bistoch D (Aᴴ * A) - (Φ_bistoch D A)ᴴ * Φ_bistoch D A) +
        ((Φ_bistoch D)^[m] ((Φ_bistoch D A)ᴴ * Φ_bistoch D A) -
          ((Φ_bistoch D)^[m] (Φ_bistoch D A))ᴴ * (Φ_bistoch D)^[m] (Φ_bistoch D A)) := by
      rw [Φ_bistoch_iter_sub]
      abel
    rw [hsplit]
    exact (Φ_bistoch_iter_posSemidef D m _ (Φ_bistoch_schwarz hD A)).add (ih (Φ_bistoch D A))

private lemma eq_zero_of_posSemidef_trace_zero {D : ℕ} {A : Matrix (Fin D) (Fin D) ℂ}
    (hA : A.PosSemidef) (htr : A.trace = 0) : A = 0 := by
  have hdiag_nonneg : ∀ i : Fin D, 0 ≤ (A i i).re ∧ (A i i).im = 0 := by
    intro i
    have hq := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hA).2 (basisVec D i.val)
    have hval : star (basisVec D i.val) ⬝ᵥ A.mulVec (basisVec D i.val) = A i i := by
      have hAv : ∀ k : Fin D, A.mulVec (basisVec D i.val) k = A k i := by
        intro k
        rw [mulVec, dotProduct]
        rw [Finset.sum_eq_single i]
        · simp [basisVec]
        · intro l _ hl
          have hne : l.val ≠ i.val := fun h ↦ hl (Fin.ext h)
          simp [basisVec, hne]
        · intro hc; exact absurd (Finset.mem_univ i) hc
      simp only [dotProduct, hAv, Pi.star_apply]
      rw [Finset.sum_eq_single i]
      · simp [basisVec]
      · intro k _ hk
        have hne : k.val ≠ i.val := fun h ↦ hk (Fin.ext h)
        simp [basisVec, hne]
      · intro hc; exact absurd (Finset.mem_univ i) hc
    rw [hval, Complex.le_def] at hq
    exact ⟨hq.1, hq.2.symm⟩
  have hsum_re : ∑ i : Fin D, (A i i).re = 0 := by
    have := congrArg Complex.re htr
    simpa [Matrix.trace, Matrix.diag] using this
  apply eq_zero_of_posSemidef_diag_zero hA
  intro i
  have hre0 := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ (hdiag_nonneg k).1)).mp hsum_re i
    (Finset.mem_univ i)
  exact Complex.ext hre0 (hdiag_nonneg i).2

private lemma posSemidef_trace_nonneg {D : ℕ} {A : Matrix (Fin D) (Fin D) ℂ}
    (hA : A.PosSemidef) : 0 ≤ A.trace.re ∧ A.trace.im = 0 := by
  have hdiag : ∀ i : Fin D, 0 ≤ (A i i).re ∧ (A i i).im = 0 := by
    intro i
    have hq := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hA).2 (basisVec D i.val)
    have hval : star (basisVec D i.val) ⬝ᵥ A.mulVec (basisVec D i.val) = A i i := by
      have hAv : ∀ k : Fin D, A.mulVec (basisVec D i.val) k = A k i := by
        intro k; rw [mulVec, dotProduct]; rw [Finset.sum_eq_single i]
        · simp [basisVec]
        · intro l _ hl
          have hne : l.val ≠ i.val := fun h ↦ hl (Fin.ext h)
          simp [basisVec, hne]
        · intro hc; exact absurd (Finset.mem_univ i) hc
      simp only [dotProduct, hAv, Pi.star_apply]; rw [Finset.sum_eq_single i]
      · simp [basisVec]
      · intro k _ hk
        have hne : k.val ≠ i.val := fun h ↦ hk (Fin.ext h)
        simp [basisVec, hne]
      · intro hc; exact absurd (Finset.mem_univ i) hc
    rw [hval, Complex.le_def] at hq; exact ⟨hq.1, hq.2.symm⟩
  refine ⟨?_, ?_⟩
  · simpa [Matrix.trace, Matrix.diag] using Finset.sum_nonneg (fun i _ ↦ (hdiag i).1)
  · simpa [Matrix.trace, Matrix.diag] using Finset.sum_eq_zero (fun i _ ↦ (hdiag i).2)

private lemma eq_zero_of_posSemidef_add_eq_zero {D : ℕ} {A B : Matrix (Fin D) (Fin D) ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hsum : A + B = 0) : A = 0 ∧ B = 0 := by
  have hre_A := posSemidef_trace_nonneg hA
  have hre_B := posSemidef_trace_nonneg hB
  have htr_sum : A.trace + B.trace = 0 := by
    rw [← Matrix.trace_add, hsum, Matrix.trace_zero]
  have htr_re : A.trace.re + B.trace.re = 0 := by
    simpa using congrArg Complex.re htr_sum
  have hA0 : A = 0 := eq_zero_of_posSemidef_trace_zero hA
    (Complex.ext (by simp; linarith) (by simp [hre_A.2]))
  have hB0 : B = 0 := by simpa [hA0] using hsum
  exact ⟨hA0, hB0⟩

private lemma eq_zero_of_conjTranspose_mul_self_eq_zero {D : ℕ} {Y : Matrix (Fin D) (Fin D) ℂ}
    (hY : Yᴴ * Y = 0) : Y = 0 := by
  ext i j
  have hjj := congr_fun (congr_fun hY j) j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.zero_apply] at hjj
  have hre : ∑ k : Fin D, Complex.normSq (Y k j) = 0 := by
    have hval : ∑ k : Fin D, star (Y k j) * Y k j =
        (((∑ k : Fin D, Complex.normSq (Y k j)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Complex.star_def, Complex.normSq_eq_conj_mul_self]
    rw [hval] at hjj
    exact_mod_cast hjj
  have hi0 := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ Complex.normSq_nonneg _)).mp hre i
    (Finset.mem_univ i)
  exact Complex.normSq_eq_zero.mp hi0

/-- Single-step characterization: `multDomain (Φ_bistoch D) X ↔ X * Q_D D = Q_D D * X`. -/
lemma multDomain_Φ_bistoch_one_iff {D : ℕ} (hD : 2 ≤ D) (X : Matrix (Fin D) (Fin D) ℂ) :
    multDomain (Φ_bistoch D) X ↔ X * Q_D D = Q_D D * X := by
  have hdef : dephPQ D (Xᴴ * X) - (dephPQ D X)ᴴ * dephPQ D X =
      (Q_D D * X * P_D D)ᴴ * (Q_D D * X * P_D D) +
      (P_D D * X * Q_D D)ᴴ * (P_D D * X * Q_D D) := by
    unfold dephPQ
    set P := P_D D
    set Q := Q_D D
    have hP_H : Pᴴ = P := P_D_conjTranspose D
    have hQ_H : Qᴴ = Q := Q_D_conjTranspose D
    have hPP : P * P = P := P_D_mul_P_D hD
    have hQQ : Q * Q = Q := Q_D_mul_Q_D hD
    have hPQ : P * Q = 0 := P_D_mul_Q_D hD
    have hQP : Q * P = 0 := Q_D_mul_P_D hD
    have hadd : P + Q = 1 := P_D_add_Q_D D
    simp only [conjTranspose_add, conjTranspose_mul, hP_H, hQ_H]
    have h1 : P * Xᴴ * P * (Q * X * Q) = 0 := by
      calc P * Xᴴ * P * (Q * X * Q) = P * Xᴴ * (P * Q) * X * Q := by simp [Matrix.mul_assoc]
        _ = 0 := by rw [hPQ]; simp
    have h2 : Q * Xᴴ * Q * (P * X * P) = 0 := by
      calc Q * Xᴴ * Q * (P * X * P) = Q * Xᴴ * (Q * P) * X * P := by simp [Matrix.mul_assoc]
        _ = 0 := by rw [hQP]; simp
    have hA : P * (Xᴴ * X) * P = P * Xᴴ * P * X * P + P * Xᴴ * Q * X * P := by
      calc P * (Xᴴ * X) * P = P * Xᴴ * (P + Q) * X * P := by rw [hadd]; simp [Matrix.mul_assoc]
        _ = P * Xᴴ * P * X * P + P * Xᴴ * Q * X * P := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    have hB : Q * (Xᴴ * X) * Q = Q * Xᴴ * P * X * Q + Q * Xᴴ * Q * X * Q := by
      calc Q * (Xᴴ * X) * Q = Q * Xᴴ * (P + Q) * X * Q := by rw [hadd]; simp [Matrix.mul_assoc]
        _ = Q * Xᴴ * P * X * Q + Q * Xᴴ * Q * X * Q := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    have hC : (P * (Xᴴ * P) + Q * (Xᴴ * Q)) * (P * X * P + Q * X * Q) =
        P * Xᴴ * P * X * P + Q * Xᴴ * Q * X * Q := by
      simp only [← Matrix.mul_assoc]
      rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, h1, h2, add_zero, zero_add]
      have h3 : P * Xᴴ * P * (P * X * P) = P * Xᴴ * P * X * P := by
        calc P * Xᴴ * P * (P * X * P) = P * Xᴴ * (P * P) * X * P := by simp [Matrix.mul_assoc]
          _ = P * Xᴴ * P * X * P := by rw [hPP]
      have h4 : Q * Xᴴ * Q * (Q * X * Q) = Q * Xᴴ * Q * X * Q := by
        calc Q * Xᴴ * Q * (Q * X * Q) = Q * Xᴴ * (Q * Q) * X * Q := by simp [Matrix.mul_assoc]
          _ = Q * Xᴴ * Q * X * Q := by rw [hQQ]
      rw [h3, h4]
    have hR1 : P * (Xᴴ * Q) * (Q * X * P) = P * Xᴴ * Q * X * P := by
      calc P * (Xᴴ * Q) * (Q * X * P) = P * Xᴴ * (Q * Q) * X * P := by simp [Matrix.mul_assoc]
        _ = P * Xᴴ * Q * X * P := by rw [hQQ]
    have hR2 : Q * (Xᴴ * P) * (P * X * Q) = Q * Xᴴ * P * X * Q := by
      calc Q * (Xᴴ * P) * (P * X * Q) = Q * Xᴴ * (P * P) * X * Q := by simp [Matrix.mul_assoc]
        _ = Q * Xᴴ * P * X * Q := by rw [hPP]
    rw [hA, hB, hC, hR1, hR2]
    abel
  constructor
  · intro ⟨h1, _⟩
    have h0 : U_D D * (dephPQ D (Xᴴ * X) - (dephPQ D X)ᴴ * dephPQ D X) * (U_D D)ᴴ = 0 := by
      have hmul : (Φ_bistoch D X)ᴴ * Φ_bistoch D X =
          U_D D * ((dephPQ D X)ᴴ * dephPQ D X) * (U_D D)ᴴ := by
        unfold Φ_bistoch
        calc
          (U_D D * dephPQ D X * (U_D D)ᴴ)ᴴ * (U_D D * dephPQ D X * (U_D D)ᴴ)
              = U_D D * (dephPQ D X)ᴴ * ((U_D D)ᴴ * U_D D) * dephPQ D X * (U_D D)ᴴ := by
                simp [conjTranspose_mul, Matrix.mul_assoc]
          _ = U_D D * ((dephPQ D X)ᴴ * dephPQ D X) * (U_D D)ᴴ := by
                rw [U_D_conjTranspose_mul_self hD]; simp [Matrix.mul_assoc]
      calc
        U_D D * (dephPQ D (Xᴴ * X) - (dephPQ D X)ᴴ * dephPQ D X) * (U_D D)ᴴ
            = Φ_bistoch D (Xᴴ * X) - (Φ_bistoch D X)ᴴ * Φ_bistoch D X := by
              rw [hmul]; unfold Φ_bistoch; simp only [Matrix.mul_sub, Matrix.sub_mul]
        _ = 0 := sub_eq_zero.mpr h1
    have hdeph0 : dephPQ D (Xᴴ * X) - (dephPQ D X)ᴴ * dephPQ D X = 0 := by
      have := congrArg (fun M ↦ (U_D D)ᴴ * M * U_D D) h0
      simp only [Matrix.mul_zero, Matrix.zero_mul] at this
      calc
        dephPQ D (Xᴴ * X) - (dephPQ D X)ᴴ * dephPQ D X
            = ((U_D D)ᴴ * U_D D) * (dephPQ D (Xᴴ * X) - (dephPQ D X)ᴴ * dephPQ D X) *
                ((U_D D)ᴴ * U_D D) := by rw [U_D_conjTranspose_mul_self hD]; simp
        _ = (U_D D)ᴴ * (U_D D * (dephPQ D (Xᴴ * X) - (dephPQ D X)ᴴ * dephPQ D X) * (U_D D)ᴴ) *
              U_D D := by simp [Matrix.mul_assoc]
        _ = 0 := this
    rw [hdef] at hdeph0
    have ⟨hA0, hB0⟩ := eq_zero_of_posSemidef_add_eq_zero
      (Matrix.posSemidef_conjTranspose_mul_self _) (Matrix.posSemidef_conjTranspose_mul_self _) hdeph0
    have hQXP : Q_D D * X * P_D D = 0 := eq_zero_of_conjTranspose_mul_self_eq_zero hA0
    have hPXQ : P_D D * X * Q_D D = 0 := eq_zero_of_conjTranspose_mul_self_eq_zero hB0
    have hQX : Q_D D * X = Q_D D * X * Q_D D := by
      calc Q_D D * X = Q_D D * X * (P_D D + Q_D D) := by rw [P_D_add_Q_D]; simp
        _ = Q_D D * X * P_D D + Q_D D * X * Q_D D := by noncomm_ring
        _ = Q_D D * X * Q_D D := by rw [hQXP, zero_add]
    have hXQ : X * Q_D D = Q_D D * X * Q_D D := by
      calc X * Q_D D = (P_D D + Q_D D) * X * Q_D D := by rw [P_D_add_Q_D]; simp
        _ = P_D D * X * Q_D D + Q_D D * X * Q_D D := by noncomm_ring
        _ = Q_D D * X * Q_D D := by rw [hPXQ, zero_add]
    exact hXQ.trans hQX.symm
  · intro hcomm
    have hdeph_eq : ∀ Z : Matrix (Fin D) (Fin D) ℂ, Z * Q_D D = Q_D D * Z → dephPQ D Z = Z := by
      intro Z hZ
      have hZP : Z * P_D D = P_D D * Z := by
        simp only [P_D, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, hZ]
      unfold dephPQ
      calc
        P_D D * Z * P_D D + Q_D D * Z * Q_D D
            = (P_D D * P_D D) * Z + (Q_D D * Q_D D) * Z := by
              rw [Matrix.mul_assoc (P_D D), hZP, Matrix.mul_assoc (Q_D D), hZ]; noncomm_ring
        _ = (P_D D + Q_D D) * Z := by rw [P_D_mul_P_D hD, Q_D_mul_Q_D hD]; noncomm_ring
        _ = Z := by rw [P_D_add_Q_D, one_mul]
    have hcommH : Xᴴ * Q_D D = Q_D D * Xᴴ := by
      have := congrArg Matrix.conjTranspose hcomm
      simpa [conjTranspose_mul, Q_D_conjTranspose] using this.symm
    have hcomm1 : (Xᴴ * X) * Q_D D = Q_D D * (Xᴴ * X) := by
      calc (Xᴴ * X) * Q_D D = Xᴴ * (X * Q_D D) := by simp [Matrix.mul_assoc]
        _ = Xᴴ * (Q_D D * X) := by rw [hcomm]
        _ = (Xᴴ * Q_D D) * X := by simp [Matrix.mul_assoc]
        _ = Q_D D * (Xᴴ * X) := by rw [hcommH]; simp [Matrix.mul_assoc]
    have hcomm2 : (X * Xᴴ) * Q_D D = Q_D D * (X * Xᴴ) := by
      calc (X * Xᴴ) * Q_D D = X * (Xᴴ * Q_D D) := by simp [Matrix.mul_assoc]
        _ = X * (Q_D D * Xᴴ) := by rw [hcommH]
        _ = (X * Q_D D) * Xᴴ := by simp [Matrix.mul_assoc]
        _ = Q_D D * (X * Xᴴ) := by rw [hcomm]; simp [Matrix.mul_assoc]
    unfold multDomain Φ_bistoch
    rw [hdeph_eq X hcomm, hdeph_eq (Xᴴ * X) hcomm1, hdeph_eq (X * Xᴴ) hcomm2]
    constructor
    · calc
        U_D D * (Xᴴ * X) * (U_D D)ᴴ
            = U_D D * Xᴴ * ((U_D D)ᴴ * U_D D) * X * (U_D D)ᴴ := by
              rw [U_D_conjTranspose_mul_self hD]; simp [Matrix.mul_assoc]
        _ = (U_D D * X * (U_D D)ᴴ)ᴴ * (U_D D * X * (U_D D)ᴴ) := by
              simp [conjTranspose_mul, Matrix.mul_assoc]
    · calc
        U_D D * (X * Xᴴ) * (U_D D)ᴴ
            = U_D D * X * ((U_D D)ᴴ * U_D D) * Xᴴ * (U_D D)ᴴ := by
              rw [U_D_conjTranspose_mul_self hD]; simp [Matrix.mul_assoc]
        _ = (U_D D * X * (U_D D)ᴴ) * (U_D D * X * (U_D D)ᴴ)ᴴ := by
              simp [conjTranspose_mul, Matrix.mul_assoc]

lemma Φ_bistoch_eq_conj_of_comm {D : ℕ} (hD : 2 ≤ D) {X : Matrix (Fin D) (Fin D) ℂ}
    (hcomm : X * Q_D D = Q_D D * X) : Φ_bistoch D X = U_D D * X * (U_D D)ᴴ := by
  have hXP : X * P_D D = P_D D * X := by
    simp only [P_D, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, hcomm]
  unfold Φ_bistoch dephPQ
  have hdeph : P_D D * X * P_D D + Q_D D * X * Q_D D = X := by
    calc
      P_D D * X * P_D D + Q_D D * X * Q_D D
          = (P_D D * P_D D) * X + (Q_D D * Q_D D) * X := by
            rw [Matrix.mul_assoc (P_D D), hXP, Matrix.mul_assoc (Q_D D), hcomm]; noncomm_ring
      _ = (P_D D + Q_D D) * X := by rw [P_D_mul_P_D hD, Q_D_mul_Q_D hD]; noncomm_ring
      _ = X := by rw [P_D_add_Q_D, one_mul]
  rw [hdeph]

lemma projOrbit_zero (D : ℕ) : projOrbit D 0 = Q_D D := by
  ext i j
  simp only [projOrbit, orbitVec, pow_zero, Matrix.one_mulVec, Matrix.vecMulVec_apply, basisVec,
    Pi.star_apply, Q_D, Matrix.of_apply]
  by_cases hi : i.val = D - 1 <;> by_cases hj : j.val = D - 1 <;> simp [hi, hj]

lemma vecMulVec_mulVec_conj {D : ℕ} (M : Matrix (Fin D) (Fin D) ℂ) (v : Fin D → ℂ) :
    Matrix.vecMulVec (M.mulVec v) (star (M.mulVec v)) =
      M * Matrix.vecMulVec v (star v) * Mᴴ := by
  ext i j
  rw [Matrix.mul_apply]
  simp_rw [Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply, Matrix.conjTranspose_apply]
  rw [mulVec, mulVec, dotProduct, dotProduct, star_sum, Finset.sum_mul]
  simp_rw [Finset.mul_sum, Finset.sum_mul, star_mul']
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring

private lemma Φ_bistoch_conjTranspose (D : ℕ) (Z : Matrix (Fin D) (Fin D) ℂ) :
    (Φ_bistoch D Z)ᴴ = Φ_bistoch D Zᴴ := by
  unfold Φ_bistoch dephPQ
  simp [conjTranspose_add, conjTranspose_mul, P_D_conjTranspose, Q_D_conjTranspose,
    Matrix.mul_assoc]

private lemma Φ_bistoch_iter_conjTranspose (D : ℕ) :
    ∀ (m : ℕ) (Z : Matrix (Fin D) (Fin D) ℂ), ((Φ_bistoch D)^[m] Z)ᴴ = (Φ_bistoch D)^[m] Zᴴ := by
  intro m
  induction m with
  | zero => intro Z; rfl
  | succ k ihk =>
    intro Z
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ihk, Φ_bistoch_conjTranspose]

lemma projOrbit_succ (D k : ℕ) :
    projOrbit D (k + 1) = (U_D D)ᴴ * projOrbit D k * U_D D := by
  unfold projOrbit orbitVec
  rw [pow_succ', ← Matrix.mulVec_mulVec]
  simpa [conjTranspose_conjTranspose] using
    vecMulVec_mulVec_conj (U_D D)ᴴ (((U_D D)ᴴ ^ k).mulVec (basisVec D (D - 1)))

/-- **Exact Iterated Multiplicative-Domain Theorem (All `D ≥ 2`, All `m : ℕ`):**
`multDomain ((Φ_bistoch D)^[m]) X` holds if and only if `X` commutes with every orbit projection
`projOrbit D k = |v_k⟩⟨v_k|` for `0 ≤ k < m`, and in that case `(Φ_bistoch D)^[m] X = U_D^m X (U_Dᴴ)^m`. -/
theorem multDomain_Φ_bistoch_iter_iff {D : ℕ} (hD : 2 ≤ D) :
    ∀ (m : ℕ) (X : Matrix (Fin D) (Fin D) ℂ),
      (multDomain ((Φ_bistoch D)^[m]) X ↔ ∀ k < m, X * projOrbit D k = projOrbit D k * X) ∧
      ((∀ k < m, X * projOrbit D k = projOrbit D k * X) →
        (Φ_bistoch D)^[m] X = U_D D ^ m * X * ((U_D D)ᴴ ^ m)) := by
  intro m
  induction m with
  | zero =>
    intro X
    constructor
    · simp [multDomain]
    · intro _; simp
  | succ m ih =>
    intro X
    have hstep_conj : ∀ Y : Matrix (Fin D) (Fin D) ℂ,
        (∀ k < m, (U_D D * Y * (U_D D)ᴴ) * projOrbit D k = projOrbit D k * (U_D D * Y * (U_D D)ᴴ)) ↔
        (∀ k < m, Y * projOrbit D (k + 1) = projOrbit D (k + 1) * Y) := by
      intro Y
      constructor
      · intro h k hk
        have h1 := h k hk
        have h2 := congrArg (fun M ↦ (U_D D)ᴴ * M * U_D D) h1
        rw [projOrbit_succ]
        calc
          Y * ((U_D D)ᴴ * projOrbit D k * U_D D)
              = ((U_D D)ᴴ * U_D D) * Y * ((U_D D)ᴴ * projOrbit D k * U_D D) := by
                rw [U_D_conjTranspose_mul_self hD]; simp
          _ = (U_D D)ᴴ * ((U_D D * Y * (U_D D)ᴴ) * projOrbit D k) * U_D D := by
                simp [Matrix.mul_assoc]
          _ = (U_D D)ᴴ * (projOrbit D k * (U_D D * Y * (U_D D)ᴴ)) * U_D D := h2
          _ = ((U_D D)ᴴ * projOrbit D k * U_D D) * Y * ((U_D D)ᴴ * U_D D) := by
                simp [Matrix.mul_assoc]
          _ = ((U_D D)ᴴ * projOrbit D k * U_D D) * Y := by
                rw [U_D_conjTranspose_mul_self hD]; simp
      · intro h k hk
        have h1 := h k hk
        rw [projOrbit_succ] at h1
        calc
          (U_D D * Y * (U_D D)ᴴ) * projOrbit D k
              = U_D D * (Y * ((U_D D)ᴴ * projOrbit D k * U_D D)) * (U_D D)ᴴ := by
                simp only [Matrix.mul_assoc]
                rw [U_D_mul_conjTranspose hD, Matrix.mul_one]
          _ = U_D D * (((U_D D)ᴴ * projOrbit D k * U_D D) * Y) * (U_D D)ᴴ := by rw [h1]
          _ = (U_D D * (U_D D)ᴴ) * projOrbit D k * (U_D D * Y * (U_D D)ᴴ) := by
                simp [Matrix.mul_assoc]
          _ = projOrbit D k * (U_D D * Y * (U_D D)ᴴ) := by
                rw [U_D_mul_conjTranspose hD]; simp
    have hact : (∀ k < m + 1, X * projOrbit D k = projOrbit D k * X) →
        (Φ_bistoch D)^[m + 1] X = U_D D ^ (m + 1) * X * ((U_D D)ᴴ ^ (m + 1)) := by
      intro hcomm
      have h0 : X * Q_D D = Q_D D * X := by
        simpa [projOrbit_zero] using hcomm 0 (Nat.zero_lt_succ m)
      rw [Function.iterate_succ_apply, Φ_bistoch_eq_conj_of_comm hD h0]
      have hshift : ∀ k < m, (U_D D * X * (U_D D)ᴴ) * projOrbit D k =
          projOrbit D k * (U_D D * X * (U_D D)ᴴ) :=
        (hstep_conj X).mpr (fun k hk ↦ hcomm (k + 1) (Nat.succ_lt_succ hk))
      rw [(ih (U_D D * X * (U_D D)ᴴ)).2 hshift, pow_succ, pow_succ']
      simp [Matrix.mul_assoc]
    refine ⟨?_, hact⟩
    constructor
    · intro ⟨hL, hR⟩
      -- Decompose the Schwarz deficit at iterate `m + 1` into two PSD pieces summing to 0.
      have hsplitL :
          (Φ_bistoch D)^[m] (Φ_bistoch D (Xᴴ * X) - (Φ_bistoch D X)ᴴ * Φ_bistoch D X) +
          ((Φ_bistoch D)^[m] ((Φ_bistoch D X)ᴴ * Φ_bistoch D X) -
            ((Φ_bistoch D)^[m] (Φ_bistoch D X))ᴴ * (Φ_bistoch D)^[m] (Φ_bistoch D X)) = 0 := by
        rw [Φ_bistoch_iter_sub]
        have hL' : (Φ_bistoch D)^[m] (Φ_bistoch D (Xᴴ * X)) =
            ((Φ_bistoch D)^[m] (Φ_bistoch D X))ᴴ * (Φ_bistoch D)^[m] (Φ_bistoch D X) := by
          simpa [Function.iterate_succ_apply] using hL
        rw [hL']; abel
      have ⟨hL1, hL2⟩ := eq_zero_of_posSemidef_add_eq_zero
        (Φ_bistoch_iter_posSemidef D m _ (Φ_bistoch_schwarz hD X))
        (Φ_bistoch_iter_schwarz hD m (Φ_bistoch D X))
        hsplitL
      have hΔ1_zero : Φ_bistoch D (Xᴴ * X) - (Φ_bistoch D X)ᴴ * Φ_bistoch D X = 0 := by
        apply eq_zero_of_posSemidef_trace_zero (Φ_bistoch_schwarz hD X)
        rw [← Φ_bistoch_iter_trace hD m, hL1, Matrix.trace_zero]
      -- Same for `Xᴴ` (to get `X * Xᴴ` part of `multDomain ((Φ_bistoch D)^[m]) (Φ_bistoch D X)`).
      have hsplitR :
          (Φ_bistoch D)^[m] (Φ_bistoch D (X * Xᴴ) - (Φ_bistoch D X) * (Φ_bistoch D X)ᴴ) +
          ((Φ_bistoch D)^[m] ((Φ_bistoch D X) * (Φ_bistoch D X)ᴴ) -
            ((Φ_bistoch D)^[m] (Φ_bistoch D X)) * ((Φ_bistoch D)^[m] (Φ_bistoch D X))ᴴ) = 0 := by
        rw [Φ_bistoch_iter_sub]
        have hR' : (Φ_bistoch D)^[m] (Φ_bistoch D (X * Xᴴ)) =
            ((Φ_bistoch D)^[m] (Φ_bistoch D X)) * ((Φ_bistoch D)^[m] (Φ_bistoch D X))ᴴ := by
          simpa [Function.iterate_succ_apply] using hR
        rw [hR']; abel
      have hschwR1 : (Φ_bistoch D (X * Xᴴ) - (Φ_bistoch D X) * (Φ_bistoch D X)ᴴ).PosSemidef := by
        have := Φ_bistoch_schwarz hD Xᴴ
        simpa [conjTranspose_conjTranspose, Φ_bistoch_conjTranspose] using this
      have hschwR2 :
          ((Φ_bistoch D)^[m] ((Φ_bistoch D X) * (Φ_bistoch D X)ᴴ) -
            ((Φ_bistoch D)^[m] (Φ_bistoch D X)) * ((Φ_bistoch D)^[m] (Φ_bistoch D X))ᴴ).PosSemidef := by
        have := Φ_bistoch_iter_schwarz hD m (Φ_bistoch D X)ᴴ
        simpa [conjTranspose_conjTranspose, Φ_bistoch_iter_conjTranspose] using this
      have ⟨_, hR2⟩ := eq_zero_of_posSemidef_add_eq_zero
        (Φ_bistoch_iter_posSemidef D m _ hschwR1) hschwR2 hsplitR
      -- From `hΔ1_zero` and `hschwR1` we get `multDomain (Φ_bistoch D) X`, hence `X * Q_D = Q_D * X`.
      have hΔ1R_zero : Φ_bistoch D (X * Xᴴ) - (Φ_bistoch D X) * (Φ_bistoch D X)ᴴ = 0 := by
        have ⟨hR1, _⟩ := eq_zero_of_posSemidef_add_eq_zero
          (Φ_bistoch_iter_posSemidef D m _ hschwR1) hschwR2 hsplitR
        apply eq_zero_of_posSemidef_trace_zero hschwR1
        rw [← Φ_bistoch_iter_trace hD m, hR1, Matrix.trace_zero]
      have hcomm0 : X * Q_D D = Q_D D * X :=
        (multDomain_Φ_bistoch_one_iff hD X).mp ⟨sub_eq_zero.mp hΔ1_zero, sub_eq_zero.mp hΔ1R_zero⟩
      have hmd_m : multDomain ((Φ_bistoch D)^[m]) (Φ_bistoch D X) :=
        ⟨sub_eq_zero.mp hL2, sub_eq_zero.mp hR2⟩
      have hcomm_m := (ih (Φ_bistoch D X)).1.mp hmd_m
      rw [Φ_bistoch_eq_conj_of_comm hD hcomm0] at hcomm_m
      have hcomm_shift := (hstep_conj X).mp hcomm_m
      intro k hk
      cases k with
      | zero => simpa [projOrbit_zero] using hcomm0
      | succ k' => exact hcomm_shift k' (Nat.lt_of_succ_lt_succ hk)
    · intro hcomm
      have hcommH : ∀ k < m + 1, Xᴴ * projOrbit D k = projOrbit D k * Xᴴ := by
        intro k hk
        have hpH : (projOrbit D k)ᴴ = projOrbit D k := by
          ext i j; simp [projOrbit, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
        have := congrArg Matrix.conjTranspose (hcomm k hk)
        simpa [conjTranspose_mul, hpH] using this.symm
      have hcomm1 : ∀ k < m + 1, (Xᴴ * X) * projOrbit D k = projOrbit D k * (Xᴴ * X) := by
        intro k hk
        calc (Xᴴ * X) * projOrbit D k = Xᴴ * (X * projOrbit D k) := by simp [Matrix.mul_assoc]
          _ = Xᴴ * (projOrbit D k * X) := by rw [hcomm k hk]
          _ = (Xᴴ * projOrbit D k) * X := by simp [Matrix.mul_assoc]
          _ = projOrbit D k * (Xᴴ * X) := by rw [hcommH k hk]; simp [Matrix.mul_assoc]
      have hcomm2 : ∀ k < m + 1, (X * Xᴴ) * projOrbit D k = projOrbit D k * (X * Xᴴ) := by
        intro k hk
        calc (X * Xᴴ) * projOrbit D k = X * (Xᴴ * projOrbit D k) := by simp [Matrix.mul_assoc]
          _ = X * (projOrbit D k * Xᴴ) := by rw [hcommH k hk]
          _ = (X * projOrbit D k) * Xᴴ := by simp [Matrix.mul_assoc]
          _ = projOrbit D k * (X * Xᴴ) := by rw [hcomm k hk]; simp [Matrix.mul_assoc]
      have hunit : ∀ n : ℕ, ((U_D D)ᴴ ^ n) * (U_D D ^ n) = 1 := by
        intro n; induction n with
        | zero => simp
        | succ n ihn =>
          rw [pow_succ', pow_succ]
          calc ((U_D D)ᴴ * (U_D D)ᴴ ^ n) * (U_D D ^ n * U_D D)
              = (U_D D)ᴴ * (((U_D D)ᴴ ^ n) * (U_D D ^ n)) * U_D D := by simp [Matrix.mul_assoc]
            _ = (U_D D)ᴴ * U_D D := by rw [ihn]; simp
            _ = 1 := U_D_conjTranspose_mul_self hD
      have hpowH : ∀ n : ℕ, (U_D D ^ n)ᴴ = (U_D D)ᴴ ^ n := by
        intro n; induction n with
        | zero => simp
        | succ n ihn => rw [pow_succ, pow_succ', conjTranspose_mul, ihn]
      have hactX := hact hcomm
      have hact1 : (Φ_bistoch D)^[m + 1] (Xᴴ * X) =
          U_D D ^ (m + 1) * (Xᴴ * X) * ((U_D D)ᴴ ^ (m + 1)) := by
        have := (ih (U_D D * (Xᴴ * X) * (U_D D)ᴴ)).2
          ((hstep_conj (Xᴴ * X)).mpr (fun k hk ↦ hcomm1 (k + 1) (Nat.succ_lt_succ hk)))
        have h0 : (Xᴴ * X) * Q_D D = Q_D D * (Xᴴ * X) := by
          simpa [projOrbit_zero] using hcomm1 0 (Nat.zero_lt_succ m)
        rw [Function.iterate_succ_apply, Φ_bistoch_eq_conj_of_comm hD h0, this, pow_succ, pow_succ']
        simp [Matrix.mul_assoc]
      have hact2 : (Φ_bistoch D)^[m + 1] (X * Xᴴ) =
          U_D D ^ (m + 1) * (X * Xᴴ) * ((U_D D)ᴴ ^ (m + 1)) := by
        have := (ih (U_D D * (X * Xᴴ) * (U_D D)ᴴ)).2
          ((hstep_conj (X * Xᴴ)).mpr (fun k hk ↦ hcomm2 (k + 1) (Nat.succ_lt_succ hk)))
        have h0 : (X * Xᴴ) * Q_D D = Q_D D * (X * Xᴴ) := by
          simpa [projOrbit_zero] using hcomm2 0 (Nat.zero_lt_succ m)
        rw [Function.iterate_succ_apply, Φ_bistoch_eq_conj_of_comm hD h0, this, pow_succ, pow_succ']
        simp [Matrix.mul_assoc]
      refine ⟨?_, ?_⟩
      · rw [hact1, hactX]
        calc
          U_D D ^ (m + 1) * (Xᴴ * X) * (U_D D)ᴴ ^ (m + 1)
              = U_D D ^ (m + 1) * Xᴴ * (((U_D D)ᴴ ^ (m + 1)) * U_D D ^ (m + 1)) * X *
                  (U_D D)ᴴ ^ (m + 1) := by rw [hunit]; simp [Matrix.mul_assoc]
          _ = (U_D D ^ (m + 1) * X * (U_D D)ᴴ ^ (m + 1))ᴴ *
                (U_D D ^ (m + 1) * X * (U_D D)ᴴ ^ (m + 1)) := by
              simp [conjTranspose_mul, hpowH, Matrix.mul_assoc]
      · rw [hact2, hactX]
        calc
          U_D D ^ (m + 1) * (X * Xᴴ) * (U_D D)ᴴ ^ (m + 1)
              = U_D D ^ (m + 1) * X * (((U_D D)ᴴ ^ (m + 1)) * U_D D ^ (m + 1)) * Xᴴ *
                  (U_D D)ᴴ ^ (m + 1) := by rw [hunit]; simp [Matrix.mul_assoc]
          _ = (U_D D ^ (m + 1) * X * (U_D D)ᴴ ^ (m + 1)) *
                (U_D D ^ (m + 1) * X * (U_D D)ᴴ ^ (m + 1))ᴴ := by
              simp [conjTranspose_mul, hpowH, Matrix.mul_assoc]

/-! ### Part 3: Exact Closed-Form `H01`-Conjugated Orbit & `κ(Φ_D^{bistoch}) = 2D - 2` -/

/-- Conjugated step matrix `M_D := S_Dᴴ * H01_D = H01_D * U_Dᴴ * H01_D`. -/
noncomputable def M_step (D : ℕ) : Matrix (Fin D) (Fin D) ℂ :=
  (S_D D)ᴴ * H01_D D

/-- Conjugated orbit vector `w_k = H01_D *ᵥ v_k`. -/
noncomputable def conjOrbitVec (D k : ℕ) : Fin D → ℂ :=
  (H01_D D).mulVec (orbitVec D k)

lemma conjOrbitVec_zero {D : ℕ} (hD : 3 ≤ D) : conjOrbitVec D 0 = basisVec D (D - 1) := by
  ext i
  rw [conjOrbitVec, orbitVec, pow_zero, Matrix.one_mulVec, mulVec, dotProduct]
  let d1 : Fin D := ⟨D - 1, by omega⟩
  rw [Finset.sum_eq_single d1]
  · have hd0 : d1.val ≠ 0 := by dsimp [d1]; omega
    have hd1 : d1.val ≠ 1 := by dsimp [d1]; omega
    have h : (i = d1) ↔ (i.val = D - 1) := ⟨fun heq ↦ by rw [heq], fun hv ↦ Fin.ext hv⟩
    simp [basisVec, H01_D, hd0, hd1, d1, h]
  · intro k _ hk
    have hne : k.val ≠ D - 1 := fun h ↦ hk (Fin.ext h)
    simp [basisVec, hne]
  · intro hc; exact absurd (Finset.mem_univ d1) hc

lemma conjOrbitVec_succ {D : ℕ} (hD : 2 ≤ D) (k : ℕ) :
    conjOrbitVec D (k + 1) = (M_step D).mulVec (conjOrbitVec D k) := by
  unfold conjOrbitVec orbitVec M_step
  rw [pow_succ', ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  have hM : H01_D D * (U_D D)ᴴ = (S_D D)ᴴ * H01_D D * H01_D D := by
    unfold U_D
    rw [conjTranspose_mul, H01_D_conjTranspose, ← Matrix.mul_assoc, H01_D_mul_self hD,
      Matrix.one_mul, Matrix.mul_assoc, H01_D_mul_self hD, Matrix.mul_one]
  rw [hM]
  simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- Exact action of `M_step D = S_Dᴴ * H01_D` on any vector `v : Fin D → ℂ` (`D ≥ 3`). -/
lemma M_step_mulVec {D : ℕ} (hD : 3 ≤ D) (v : Fin D → ℂ) (i : Fin D) :
    (M_step D).mulVec v i =
      if hi0 : i.val = 0 then ((Real.sqrt 2 : ℂ)⁻¹) * (v ⟨0, by omega⟩ - v ⟨1, by omega⟩)
      else if hid : i.val = D - 1 then ((Real.sqrt 2 : ℂ)⁻¹) * (v ⟨0, by omega⟩ + v ⟨1, by omega⟩)
      else v ⟨i.val + 1, by omega⟩ := by
  unfold M_step
  rw [← Matrix.mulVec_mulVec, S_D_conjTranspose_mulVec (by omega)]
  let k0 : Fin D := ⟨0, by omega⟩
  let k1 : Fin D := ⟨1, by omega⟩
  have hk01 : k0 ≠ k1 := by intro h; have := congrArg Fin.val h; simp [k0, k1] at this
  have hH_apply : ∀ m : Fin D, (H01_D D).mulVec v m =
      if m.val = 0 then ((Real.sqrt 2 : ℂ)⁻¹) * (v k0 + v k1)
      else if m.val = 1 then ((Real.sqrt 2 : ℂ)⁻¹) * (v k0 - v k1)
      else v m := by
    intro m
    rw [mulVec, dotProduct]
    by_cases hm0 : m.val = 0
    · simp only [hm0, ite_true]
      rw [← Finset.sum_subset (s₁ := {k0, k1}) (Finset.subset_univ _)]
      · rw [Finset.sum_pair hk01]
        simp only [H01_D, Matrix.of_apply, hm0, k0, k1, true_and, ite_true, Nat.zero_ne_one,
          Nat.one_ne_zero, false_and, ite_false]; ring
      · intro l _ hl
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
        have hl0 : l.val ≠ 0 := fun h ↦ hl.1 (Fin.ext h)
        have hl1 : l.val ≠ 1 := fun h ↦ hl.2 (Fin.ext h)
        have hml : m ≠ l := fun h ↦ hl0 (h ▸ hm0)
        simp [H01_D, hm0, hl0, hl1, hml]
    · by_cases hm1 : m.val = 1
      · simp only [hm1, ite_true]
        rw [← Finset.sum_subset (s₁ := {k0, k1}) (Finset.subset_univ _)]
        · rw [Finset.sum_pair hk01]
          simp only [H01_D, Matrix.of_apply, hm1, k0, k1, true_and, ite_true, Nat.one_ne_zero,
            Nat.zero_ne_one, false_and, ite_false]; ring
        · intro l _ hl
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
          have hl0 : l.val ≠ 0 := fun h ↦ hl.1 (Fin.ext h)
          have hl1 : l.val ≠ 1 := fun h ↦ hl.2 (Fin.ext h)
          have hml : m ≠ l := fun h ↦ hl1 (h ▸ hm1)
          simp [H01_D, hm1, hl0, hl1, hml]
      · simp only [hm0, hm1, ite_false]
        rw [Finset.sum_eq_single m]
        · simp [H01_D, hm0, hm1]
        · intro l _ hl
          simp [H01_D, hm0, hm1, Ne.symm hl]
        · intro hc; exact absurd (Finset.mem_univ m) hc
  rw [hH_apply]
  by_cases hi0 : i.val = 0
  · have hs : (succMod (by omega : 0 < D) i).val = 1 := by
      dsimp [succMod]; rw [hi0]; exact Nat.mod_eq_of_lt (by omega)
    simp [hi0, hs, k0, k1]
  · by_cases hid : i.val = D - 1
    · have hs : (succMod (by omega : 0 < D) i).val = 0 := by
        dsimp [succMod]; have : i.val + 1 = D := by omega
        rw [this, Nat.mod_self]
      have hd0 : D - 1 ≠ 0 := by omega
      simp [hid, hd0, hs, k0, k1]
    · have hs : (succMod (by omega : 0 < D) i).val = i.val + 1 := by
        dsimp [succMod]; exact Nat.mod_eq_of_lt (by omega)
      have hs0 : (succMod (by omega : 0 < D) i).val ≠ 0 := by omega
      have hs1 : (succMod (by omega : 0 < D) i).val ≠ 1 := by omega
      simp only [hi0, hid, hs0, hs1, dite_false, ite_false]
      congr 1; exact Fin.ext hs

/-- First `D - 1` conjugated orbit vectors: `w_k = e_{D - 1 - k}` for `0 ≤ k ≤ D - 2` (`D ≥ 3`). -/
lemma conjOrbitVec_phase1 {D : ℕ} (hD : 3 ≤ D) :
    ∀ k ≤ D - 2, conjOrbitVec D k = basisVec D (D - 1 - k) := by
  intro k
  induction k with
  | zero =>
    intro _; simpa using conjOrbitVec_zero hD
  | succ k ih =>
    intro hk
    rw [conjOrbitVec_succ (by omega), ih (by omega)]
    ext i
    rw [M_step_mulVec hD]
    have h0 : basisVec D (D - 1 - k) ⟨0, by omega⟩ = 0 := by
      simp [basisVec]; omega
    have h1 : basisVec D (D - 1 - k) ⟨1, by omega⟩ = 0 := by
      simp [basisVec]; omega
    rw [h0, h1]
    by_cases hi0 : i.val = 0
    · have hne : (0 : ℕ) ≠ D - 1 - (k + 1) := by omega
      simp [hi0, hne, basisVec]
    · by_cases hid : i.val = D - 1
      · have hne : D - 1 ≠ D - 1 - (k + 1) := by omega
        simp [hid, hne, basisVec]
      · simp only [hi0, hid, dite_false, basisVec]
        have hstep : (i.val + 1 = D - 1 - k) ↔ (i.val = D - 1 - (k + 1)) := by omega
        simp [hstep]

/-- Exact closed-form template for Phase 2 conjugated orbit vectors `w_{D - 1 + j}`
(`0 ≤ j ≤ D - 3`, `D ≥ 3`). -/
noncomputable def phase2Vec (D j : ℕ) : Fin D → ℂ :=
  fun i ↦
    if i.val = 0 then -(((Real.sqrt 2 : ℂ)⁻¹) ^ (j + 1))
    else if i.val = D - 1 - j then (Real.sqrt 2 : ℂ)⁻¹
    else if D - 1 - j < i.val then -(((Real.sqrt 2 : ℂ)⁻¹) ^ (i.val + j + 2 - D))
    else 0

lemma conjOrbitVec_phase2 {D : ℕ} (hD : 3 ≤ D) :
    ∀ j ≤ D - 3, conjOrbitVec D (D - 1 + j) = phase2Vec D j := by
  intro j
  induction j with
  | zero =>
    intro _
    have hidx : D - 1 + 0 = (D - 2) + 1 := by omega
    rw [hidx, conjOrbitVec_succ (by omega), conjOrbitVec_phase1 hD (D - 2) le_rfl]
    have hsub : D - 1 - (D - 2) = 1 := by omega
    rw [hsub]
    ext i
    rw [M_step_mulVec hD]
    have h0 : basisVec D 1 ⟨0, by omega⟩ = 0 := by simp [basisVec]
    have h1 : basisVec D 1 ⟨1, by omega⟩ = 1 := by simp [basisVec]
    rw [h0, h1]
    by_cases hi0 : i.val = 0
    · simp [hi0, phase2Vec]
    · by_cases hid : i.val = D - 1
      · simp [hid, phase2Vec]
      · have hgt : ¬ (D - 1 < i.val) := by omega
        simp [hi0, hid, hgt, phase2Vec, basisVec]
  | succ j ih =>
    intro hj
    have hidx : D - 1 + (j + 1) = (D - 1 + j) + 1 := by omega
    rw [hidx, conjOrbitVec_succ (by omega), ih (by omega)]
    ext i
    rw [M_step_mulVec hD]
    have h0 : phase2Vec D j ⟨0, by omega⟩ = -(((Real.sqrt 2 : ℂ)⁻¹) ^ (j + 1)) := by
      simp [phase2Vec]
    have h1 : phase2Vec D j ⟨1, by omega⟩ = 0 := by
      have hlt : ¬ (1 = D - 1 - j) := by omega
      have hgt : ¬ (D - 1 - j < 1) := by omega
      simp [phase2Vec, hlt, hgt]
    by_cases hi0 : i.val = 0
    · simp only [hi0, dite_true, h0, h1, sub_zero]
      simp only [phase2Vec, hi0, ite_true, pow_succ']
      ring
    · by_cases hid : i.val = D - 1
      · have hd0 : D - 1 ≠ 0 := by omega
        have hne : D - 1 ≠ D - 1 - (j + 1) := by omega
        have hgt : D - 1 - (j + 1) < D - 1 := by omega
        have hexp : D - 1 + (j + 1) + 2 - D = (j + 1) + 1 := by omega
        simp only [hid, hd0, dite_false, dite_true, h0, h1, add_zero]
        simp only [phase2Vec, hid, hd0, hne, hgt, ite_false, ite_true, hexp, pow_succ']
        ring
      · simp only [hi0, hid, dite_false, phase2Vec]
        have hi1_ne0 : i.val + 1 ≠ 0 := by omega
        have heq_iff : (i.val + 1 = D - 1 - j) ↔ (i.val = D - 1 - (j + 1)) := by omega
        have hgt_iff : (D - 1 - j < i.val + 1) ↔ (D - 1 - (j + 1) < i.val) := by omega
        have hexp : i.val + 1 + j + 2 - D = i.val + (j + 1) + 2 - D := by omega
        simp only [hi1_ne0, ite_false, heq_iff, hgt_iff, hexp]

/-- Final step `k = 2D - 3` (`D ≥ 3`): both coordinates `0` and `1` of `w_{2D - 3}` are nonzero! -/
lemma conjOrbitVec_final_nonzero {D : ℕ} (hD : 3 ≤ D) :
    conjOrbitVec D (2 * D - 3) ⟨0, by omega⟩ ≠ 0 ∧
    conjOrbitVec D (2 * D - 3) ⟨1, by omega⟩ ≠ 0 := by
  have hidx : 2 * D - 3 = (D - 1 + (D - 3)) + 1 := by omega
  rw [hidx, conjOrbitVec_succ (by omega), conjOrbitVec_phase2 hD (D - 3) le_rfl]
  have h0 : phase2Vec D (D - 3) ⟨0, by omega⟩ = -(((Real.sqrt 2 : ℂ)⁻¹) ^ (D - 3 + 1)) := by
    simp [phase2Vec]
  have h1 : phase2Vec D (D - 3) ⟨1, by omega⟩ = 0 := by
    have heq : ¬ (1 = D - 1 - (D - 3)) := by omega
    have hgt : ¬ (D - 1 - (D - 3) < 1) := by omega
    simp [phase2Vec, heq, hgt]
  have h2 : phase2Vec D (D - 3) ⟨2, by omega⟩ = (Real.sqrt 2 : ℂ)⁻¹ := by
    rw [phase2Vec, if_neg (by omega : (2 : ℕ) ≠ 0), if_pos (by omega : 2 = D - 1 - (D - 3))]
  constructor
  · rw [M_step_mulVec hD]
    simp only [dite_true, h0, h1, sub_zero]
    rw [mul_neg, neg_ne_zero]
    exact mul_ne_zero inv_sqrt_two_ne_zero (pow_ne_zero _ inv_sqrt_two_ne_zero)
  · rw [M_step_mulVec hD]
    have h1_ne0 : (1 : ℕ) ≠ 0 := by omega
    have h1_ned : (1 : ℕ) ≠ D - 1 := by omega
    simp only [h1_ne0, h1_ned, dite_false]
    change phase2Vec D (D - 3) ⟨2, by omega⟩ ≠ 0
    rw [h2]
    exact inv_sqrt_two_ne_zero

/-- Commutation with `|w⟩⟨w|` for any `X` and vector `w`. -/
private lemma comm_with_H_conj {D : ℕ} (hD : 2 ≤ D) (X : Matrix (Fin D) (Fin D) ℂ) (k : ℕ) :
    X * projOrbit D k = projOrbit D k * X ↔
    (H01_D D * X * H01_D D) * Matrix.vecMulVec (conjOrbitVec D k) (star (conjOrbitVec D k)) =
      Matrix.vecMulVec (conjOrbitVec D k) (star (conjOrbitVec D k)) * (H01_D D * X * H01_D D) := by
  have hP : Matrix.vecMulVec (conjOrbitVec D k) (star (conjOrbitVec D k)) =
      H01_D D * projOrbit D k * H01_D D := by
    unfold conjOrbitVec projOrbit
    simpa [H01_D_conjTranspose] using vecMulVec_mulVec_conj (H01_D D) (orbitVec D k)
  rw [hP]
  have hHH : H01_D D * H01_D D = 1 := H01_D_mul_self hD
  constructor
  · intro h
    calc
      (H01_D D * X * H01_D D) * (H01_D D * projOrbit D k * H01_D D)
          = H01_D D * X * (H01_D D * H01_D D) * projOrbit D k * H01_D D := by
            simp [Matrix.mul_assoc]
      _ = H01_D D * (X * projOrbit D k) * H01_D D := by rw [hHH]; simp [Matrix.mul_assoc]
      _ = H01_D D * (projOrbit D k * X) * H01_D D := by rw [h]
      _ = H01_D D * projOrbit D k * (H01_D D * H01_D D) * X * H01_D D := by
            rw [hHH]; simp [Matrix.mul_assoc]
      _ = (H01_D D * projOrbit D k * H01_D D) * (H01_D D * X * H01_D D) := by
            simp [Matrix.mul_assoc]
  · intro h
    have h' := congrArg (fun M ↦ H01_D D * M * H01_D D) h
    have hL : H01_D D * ((H01_D D * X * H01_D D) * (H01_D D * projOrbit D k * H01_D D)) * H01_D D =
        X * projOrbit D k := by
      calc
        H01_D D * ((H01_D D * X * H01_D D) * (H01_D D * projOrbit D k * H01_D D)) * H01_D D
            = (H01_D D * H01_D D) * X * (H01_D D * H01_D D) * projOrbit D k *
                (H01_D D * H01_D D) := by simp [Matrix.mul_assoc]
        _ = X * projOrbit D k := by rw [hHH]; simp
    have hR : H01_D D * ((H01_D D * projOrbit D k * H01_D D) * (H01_D D * X * H01_D D)) * H01_D D =
        projOrbit D k * X := by
      calc
        H01_D D * ((H01_D D * projOrbit D k * H01_D D) * (H01_D D * X * H01_D D)) * H01_D D
            = (H01_D D * H01_D D) * projOrbit D k * (H01_D D * H01_D D) * X *
                (H01_D D * H01_D D) := by simp [Matrix.mul_assoc]
        _ = projOrbit D k * X := by rw [hHH]; simp
    rw [hL, hR] at h'
    exact h'

/-- If `Y` commutes with `|e_r⟩⟨e_r|` (`r < D`), its `r`-th row and column vanish off-diagonal. -/
private lemma comm_basisProj_offdiag {D : ℕ} {Y : Matrix (Fin D) (Fin D) ℂ} {r : Fin D}
    (hcomm : Y * Matrix.vecMulVec (basisVec D r.val) (star (basisVec D r.val)) =
      Matrix.vecMulVec (basisVec D r.val) (star (basisVec D r.val)) * Y) :
    ∀ i : Fin D, i ≠ r → Y i r = 0 ∧ Y r i = 0 := by
  intro i hir
  have hbasis_mul_R : ∀ a b : Fin D,
      (Y * Matrix.vecMulVec (basisVec D r.val) (star (basisVec D r.val))) a b =
        if b = r then Y a r else 0 := by
    intro a b
    rw [Matrix.mul_apply]
    rw [Finset.sum_eq_single r]
    · simp only [Matrix.vecMulVec_apply, basisVec, Pi.star_apply, ite_true, one_mul]
      have hbr : (b.val = r.val) ↔ (b = r) := ⟨Fin.ext, congrArg Fin.val⟩
      by_cases hb : b = r <;> simp [hb, hbr]
    · intro k _ hk
      have hne : k.val ≠ r.val := fun h ↦ hk (Fin.ext h)
      simp [Matrix.vecMulVec_apply, basisVec, hne]
    · intro hc; exact absurd (Finset.mem_univ r) hc
  have hbasis_mul_L : ∀ a b : Fin D,
      (Matrix.vecMulVec (basisVec D r.val) (star (basisVec D r.val)) * Y) a b =
        if a = r then Y r b else 0 := by
    intro a b
    rw [Matrix.mul_apply]
    rw [Finset.sum_eq_single r]
    · simp only [Matrix.vecMulVec_apply, basisVec, Pi.star_apply, ite_true, star_one, mul_one]
      have har : (a.val = r.val) ↔ (a = r) := ⟨Fin.ext, congrArg Fin.val⟩
      by_cases ha : a = r <;> simp [ha, har]
    · intro k _ hk
      have hne : k.val ≠ r.val := fun h ↦ hk (Fin.ext h)
      simp [Matrix.vecMulVec_apply, basisVec, hne]
    · intro hc; exact absurd (Finset.mem_univ r) hc
  constructor
  · have h := congr_fun (congr_fun hcomm i) r
    rw [hbasis_mul_R, hbasis_mul_L] at h
    simpa [hir] using h
  · have h := congr_fun (congr_fun hcomm r) i
    rw [hbasis_mul_R, hbasis_mul_L] at h
    simpa [hir] using h.symm

/-- If diagonal `Y` commutes with `|w⟩⟨w|` and `w i ≠ 0`, `w j ≠ 0`, then `Y i i = Y j j`. -/
private lemma diag_comm_vecMulVec_eq {D : ℕ} {Y : Matrix (Fin D) (Fin D) ℂ}
    (hdiag : ∀ a b : Fin D, a ≠ b → Y a b = 0) {w : Fin D → ℂ}
    (hcomm : Y * Matrix.vecMulVec w (star w) = Matrix.vecMulVec w (star w) * Y)
    {i j : Fin D} (hi : w i ≠ 0) (hj : w j ≠ 0) : Y i i = Y j j := by
  have hij := congr_fun (congr_fun hcomm i) j
  have hL : (Y * Matrix.vecMulVec w (star w)) i j = Y i i * (w i * star (w j)) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · simp [Matrix.vecMulVec_apply]
    · intro k _ hk; simp [hdiag i k (Ne.symm hk)]
    · intro hc; exact absurd (Finset.mem_univ i) hc
  have hR : (Matrix.vecMulVec w (star w) * Y) i j = (w i * star (w j)) * Y j j := by
    rw [Matrix.mul_apply, Finset.sum_eq_single j]
    · simp [Matrix.vecMulVec_apply]
    · intro k _ hk; simp [hdiag k j hk]
    · intro hc; exact absurd (Finset.mem_univ j) hc
  rw [hL, hR] at hij
  have hne : w i * star (w j) ≠ 0 := mul_ne_zero hi (star_ne_zero.mpr hj)
  exact mul_right_cancel₀ hne (by linear_combination hij)

/-- **Non-Triviality at `m ≤ 2D - 3` (All `D ≥ 2`):**
`multDomain ((Φ_bistoch D)^[m])` strictly contains `ℂ · I_D` for every `m ≤ 2D - 3`. -/
theorem Φ_bistoch_multDomain_nontrivial {D : ℕ} (hD : 2 ≤ D) :
    ∀ m ≤ 2 * D - 3,
      ∃ X : Matrix (Fin D) (Fin D) ℂ,
        multDomain ((Φ_bistoch D)^[m]) X ∧ ∀ c : ℂ, X ≠ c • (1 : Matrix (Fin D) (Fin D) ℂ) := by
  intro m hm
  by_cases hD2 : D = 2
  · subst hD2
    refine ⟨Q_D 2, ?_, ?_⟩
    · rw [(multDomain_Φ_bistoch_iter_iff hD m (Q_D 2)).1]
      intro k hk
      have hk0 : k = 0 := by omega
      subst hk0
      rw [projOrbit_zero]
    · intro c hc
      have h00 := congr_fun (congr_fun hc ⟨0, by omega⟩) ⟨0, by omega⟩
      have h11 := congr_fun (congr_fun hc ⟨1, by omega⟩) ⟨1, by omega⟩
      simp [Q_D] at h00 h11
      rw [← h00] at h11
      exact one_ne_zero h11
  · have hD3 : 3 ≤ D := by omega
    let Y1 : Matrix (Fin D) (Fin D) ℂ :=
      Matrix.vecMulVec (basisVec D 1) (star (basisVec D 1))
    let X1 : Matrix (Fin D) (Fin D) ℂ := H01_D D * Y1 * H01_D D
    refine ⟨X1, ?_, ?_⟩
    · rw [(multDomain_Φ_bistoch_iter_iff hD m X1).1]
      intro k hk
      rw [comm_with_H_conj hD X1 k]
      have hHYH : H01_D D * X1 * H01_D D = Y1 := by
        calc
          H01_D D * (H01_D D * Y1 * H01_D D) * H01_D D
              = (H01_D D * H01_D D) * Y1 * (H01_D D * H01_D D) := by simp [Matrix.mul_assoc]
          _ = Y1 := by rw [H01_D_mul_self hD]; simp
      rw [hHYH]
      -- Show `Y1 = |e_1⟩⟨e_1|` commutes with `|w_k⟩⟨w_k|` for every `k < 2D - 3`.
      have hk_lt : k < 2 * D - 3 := by omega
      by_cases hk1 : k ≤ D - 2
      · rw [conjOrbitVec_phase1 hD3 k hk1]
        by_cases hkeq : k = D - 2
        · have : D - 1 - k = 1 := by omega
          rw [this]
        · have hzero1 : Y1 * Matrix.vecMulVec (basisVec D (D - 1 - k))
              (star (basisVec D (D - 1 - k))) = 0 := by
            ext i j; rw [Matrix.mul_apply]; apply Finset.sum_eq_zero; intro l _
            simp only [Y1, Matrix.vecMulVec_apply, basisVec, Pi.star_apply]
            by_cases hl1 : l.val = 1
            · have h1ne : (1 : ℕ) ≠ D - 1 - k := by omega
              simp [hl1, h1ne]
            · simp [hl1]
          have hzero2 : Matrix.vecMulVec (basisVec D (D - 1 - k))
              (star (basisVec D (D - 1 - k))) * Y1 = 0 := by
            ext i j; rw [Matrix.mul_apply]; apply Finset.sum_eq_zero; intro l _
            simp only [Y1, Matrix.vecMulVec_apply, basisVec, Pi.star_apply]
            by_cases hl1 : l.val = 1
            · have h1ne : (1 : ℕ) ≠ D - 1 - k := by omega
              simp [hl1, h1ne]
            · simp [hl1]
          rw [hzero1, hzero2]
      · set j := k - (D - 1)
        have hj_le : j ≤ D - 3 := by omega
        have hk_eq : k = D - 1 + j := by omega
        rw [hk_eq, conjOrbitVec_phase2 hD3 j hj_le]
        have hw1 : phase2Vec D j ⟨1, by omega⟩ = 0 := by
          have h1 : ¬ (1 = D - 1 - j) := by omega
          have h2 : ¬ (D - 1 - j < 1) := by omega
          simp [phase2Vec, h1, h2]
        have hzero1 : Y1 * Matrix.vecMulVec (phase2Vec D j) (star (phase2Vec D j)) = 0 := by
          ext a b; rw [Matrix.mul_apply]; apply Finset.sum_eq_zero; intro l _
          simp only [Y1, Matrix.vecMulVec_apply, basisVec, Pi.star_apply]
          by_cases hl1 : l.val = 1
          · have hl_eq : l = ⟨1, by omega⟩ := Fin.ext hl1
            rw [hl_eq, hw1]; simp
          · simp [hl1]
        have hzero2 : Matrix.vecMulVec (phase2Vec D j) (star (phase2Vec D j)) * Y1 = 0 := by
          ext a b; rw [Matrix.mul_apply]; apply Finset.sum_eq_zero; intro l _
          simp only [Y1, Matrix.vecMulVec_apply, basisVec, Pi.star_apply]
          by_cases hl1 : l.val = 1
          · have hl_eq : l = ⟨1, by omega⟩ := Fin.ext hl1
            rw [hl_eq, hw1]; simp
          · simp [hl1]
        rw [hzero1, hzero2]
    · intro c hc
      have hY1_eq : Y1 = c • (1 : Matrix (Fin D) (Fin D) ℂ) := by
        have := congrArg (fun M ↦ H01_D D * M * H01_D D) hc
        have hL : H01_D D * X1 * H01_D D = Y1 := by
          calc
            H01_D D * (H01_D D * Y1 * H01_D D) * H01_D D
                = (H01_D D * H01_D D) * Y1 * (H01_D D * H01_D D) := by simp [Matrix.mul_assoc]
            _ = Y1 := by rw [H01_D_mul_self hD]; simp
        have hR : H01_D D * (c • (1 : Matrix (Fin D) (Fin D) ℂ)) * H01_D D = c • 1 := by
          rw [mul_smul_comm, smul_mul, Matrix.mul_one, H01_D_mul_self hD]
        rw [hL, hR] at this
        exact this
      have h00 := congr_fun (congr_fun hY1_eq ⟨0, by omega⟩) ⟨0, by omega⟩
      have h11 := congr_fun (congr_fun hY1_eq ⟨1, by omega⟩) ⟨1, by omega⟩
      simp [Y1, Matrix.vecMulVec_apply, basisVec] at h00 h11
      rw [← h00] at h11
      exact one_ne_zero h11

/-- **Collapse at `m = 2D - 2` (All `D ≥ 2`):**
`multDomain ((Φ_bistoch D)^[2D - 2]) = ℂ · I_D`. -/
theorem Φ_bistoch_multDomain_trivial_at_2D_minus_2 {D : ℕ} (hD : 2 ≤ D)
    (X : Matrix (Fin D) (Fin D) ℂ) (hmd : multDomain ((Φ_bistoch D)^[2 * D - 2]) X) :
    ∃ c : ℂ, X = c • (1 : Matrix (Fin D) (Fin D) ℂ) := by
  have hcomm := (multDomain_Φ_bistoch_iter_iff hD (2 * D - 2) X).1.mp hmd
  by_cases hD2 : D = 2
  · subst hD2
    have h0 : X * Matrix.vecMulVec (basisVec 2 1) (star (basisVec 2 1)) =
        Matrix.vecMulVec (basisVec 2 1) (star (basisVec 2 1)) * X := by
      have := hcomm 0 (by omega)
      simpa [projOrbit, orbitVec] using this
    have hdiag : ∀ a b : Fin 2, a ≠ b → X a b = 0 := by
      intro a b hab
      have h1 := comm_basisProj_offdiag (r := ⟨1, by omega⟩) h0
      fin_cases a <;> fin_cases b
      · exact absurd rfl hab
      · exact (h1 ⟨0, by omega⟩ (by decide)).1
      · exact (h1 ⟨0, by omega⟩ (by decide)).2
      · exact absurd rfl hab
    have h1 := hcomm 1 (by omega)
    have hv1 : orbitVec 2 1 = fun i ↦ (Real.sqrt 2 : ℂ)⁻¹ := by
      ext i
      simp only [orbitVec, pow_one, U_D, conjTranspose_mul, H01_D_conjTranspose,
        ← Matrix.mulVec_mulVec]
      have hS1 : (S_D 2)ᴴ.mulVec (basisVec 2 1) = basisVec 2 0 := by
        ext j
        rw [S_D_conjTranspose_mulVec (by omega)]
        fin_cases j <;> simp [succMod, basisVec]
      rw [hS1, mulVec, dotProduct, Fin.sum_univ_two]
      fin_cases i <;> simp [H01_D, basisVec]
    have hcomm1 : X * Matrix.vecMulVec (orbitVec 2 1) (star (orbitVec 2 1)) =
        Matrix.vecMulVec (orbitVec 2 1) (star (orbitVec 2 1)) * X := h1
    have h00_eq_11 : X ⟨0, by omega⟩ ⟨0, by omega⟩ = X ⟨1, by omega⟩ ⟨1, by omega⟩ := by
      apply diag_comm_vecMulVec_eq hdiag hcomm1
      · rw [hv1]; exact inv_sqrt_two_ne_zero
      · rw [hv1]; exact inv_sqrt_two_ne_zero
    refine ⟨X 0 0, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j
    · simp
    · simpa using hdiag 0 1 (by decide)
    · simpa using hdiag 1 0 (by decide)
    · simpa using h00_eq_11.symm
  · have hD3 : 3 ≤ D := by omega
    let Y : Matrix (Fin D) (Fin D) ℂ := H01_D D * X * H01_D D
    have hcommY : ∀ k < 2 * D - 2,
        Y * Matrix.vecMulVec (conjOrbitVec D k) (star (conjOrbitVec D k)) =
          Matrix.vecMulVec (conjOrbitVec D k) (star (conjOrbitVec D k)) * Y :=
      fun k hk ↦ (comm_with_H_conj hD X k).mp (hcomm k hk)
    -- Step 1 (Phase 1, `k = 0..D-2`): `Y` is diagonal!
    have hdiag : ∀ a b : Fin D, a ≠ b → Y a b = 0 := by
      intro a b hab
      by_cases ha0 : a.val = 0
      · have hb_pos : 1 ≤ b.val := by
          have : b.val ≠ 0 := fun h ↦ hab (Fin.ext (by omega))
          omega
        set k := D - 1 - b.val
        have hk_le : k ≤ D - 2 := by omega
        have hk_lt : k < 2 * D - 2 := by omega
        have hcb := hcommY k hk_lt
        rw [conjOrbitVec_phase1 hD3 k hk_le] at hcb
        have hsub : D - 1 - k = b.val := by omega
        rw [hsub] at hcb
        exact (comm_basisProj_offdiag (r := b) hcb a hab).1
      · have ha_pos : 1 ≤ a.val := by omega
        set k := D - 1 - a.val
        have hk_le : k ≤ D - 2 := by omega
        have hk_lt : k < 2 * D - 2 := by omega
        have hca := hcommY k hk_lt
        rw [conjOrbitVec_phase1 hD3 k hk_le] at hca
        have hsub : D - 1 - k = a.val := by omega
        rw [hsub] at hca
        exact (comm_basisProj_offdiag (r := a) hca b (Ne.symm hab)).2
    -- Step 2 (Phase 2, `j = 0..D-3`): `Y m m = Y 0 0` for all `2 ≤ m ≤ D - 1`!
    let z0 : Fin D := ⟨0, by omega⟩
    let z1 : Fin D := ⟨1, by omega⟩
    have hdiag_ge2 : ∀ m : Fin D, 2 ≤ m.val → Y m m = Y z0 z0 := by
      intro m hm
      set j := D - 1 - m.val
      have hj_le : j ≤ D - 3 := by omega
      have hk_lt : D - 1 + j < 2 * D - 2 := by omega
      have hcm := hcommY (D - 1 + j) hk_lt
      rw [conjOrbitVec_phase2 hD3 j hj_le] at hcm
      have hwm : phase2Vec D j m ≠ 0 := by
        have hm0 : m.val ≠ 0 := by omega
        have hmeq : m.val = D - 1 - j := by omega
        rw [phase2Vec, if_neg hm0, if_pos hmeq]
        exact inv_sqrt_two_ne_zero
      have hw0 : phase2Vec D j z0 ≠ 0 := by
        simp only [phase2Vec, z0, ite_true, neg_ne_zero]
        exact pow_ne_zero _ inv_sqrt_two_ne_zero
      exact diag_comm_vecMulVec_eq hdiag hcm hwm hw0
    -- Step 3 (Final step `k = 2D - 3`): `Y 1 1 = Y 0 0`!
    have hdiag_1 : Y z1 z1 = Y z0 z0 := by
      have hcf := hcommY (2 * D - 3) (by omega)
      have ⟨hw0, hw1⟩ := conjOrbitVec_final_nonzero hD3
      exact diag_comm_vecMulVec_eq hdiag hcf hw1 hw0
    -- Conclude `Y = Y 0 0 • 1`, hence `X = H01_D * Y * H01_D = Y 0 0 • 1`!
    set c : ℂ := Y z0 z0
    have hY_scalar : Y = c • (1 : Matrix (Fin D) (Fin D) ℂ) := by
      ext i j
      simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      by_cases hij : i = j
      · subst hij
        simp only [ite_true, mul_one]
        by_cases hi0 : i.val = 0
        · have : i = z0 := Fin.ext hi0; rw [this]
        · by_cases hi1 : i.val = 1
          · have : i = z1 := Fin.ext hi1; rw [this, hdiag_1]
          · exact hdiag_ge2 i (by omega)
      · simp only [hij, ite_false, mul_zero]
        exact hdiag i j hij
    refine ⟨c, ?_⟩
    calc
      X = (H01_D D * H01_D D) * X * (H01_D D * H01_D D) := by rw [H01_D_mul_self hD]; simp
      _ = H01_D D * Y * H01_D D := by simp [Y, Matrix.mul_assoc]
      _ = H01_D D * (c • (1 : Matrix (Fin D) (Fin D) ℂ)) * H01_D D := by rw [hY_scalar]
      _ = c • (H01_D D * H01_D D) := by rw [mul_smul_comm, smul_mul, Matrix.mul_one]
      _ = c • 1 := by rw [H01_D_mul_self hD]

/-- **Main All-`D` Multiplicative-Index Theorem (Theorem 3):**
For every integer `D ≥ 2`, `Φ_bistoch D` is a bistochastic, completely positive, unital Schwarz
channel with exact multiplicative index `κ(Φ_bistoch D) = 2D - 2`:
- `multDomain ((Φ_bistoch D)^[m])` strictly contains `ℂ · I_D` for every `m ≤ 2D - 3`, and
- `multDomain ((Φ_bistoch D)^[2D - 2]) = ℂ · I_D`. -/
theorem theorem3_allD_kappa_eq_2D_minus_2 (D : ℕ) (hD : 2 ≤ D) :
    Φ_bistoch D 1 = 1 ∧
    (∀ X, (Φ_bistoch D X).trace = X.trace) ∧
    (∀ (k : ℕ) (Y : Matrix (Fin D × Fin k) (Fin D × Fin k) ℂ),
      Y.PosSemidef → (twoKrausAmplified (P_D D * (U_D D)ᴴ) (Q_D D * (U_D D)ᴴ) Y).PosSemidef) ∧
    (∀ A, (Φ_bistoch D (Aᴴ * A) - (Φ_bistoch D A)ᴴ * Φ_bistoch D A).PosSemidef) ∧
    (∀ m ≤ 2 * D - 3, ∃ X, multDomain ((Φ_bistoch D)^[m]) X ∧ ∀ c : ℂ, X ≠ c • 1) ∧
    (∀ X, multDomain ((Φ_bistoch D)^[2 * D - 2]) X → ∃ c : ℂ, X = c • 1) :=
  ⟨Φ_bistoch_unital hD, Φ_bistoch_trace_preserving hD, Φ_bistoch_completelyPositive D,
    Φ_bistoch_schwarz hD, Φ_bistoch_multDomain_nontrivial hD,
    Φ_bistoch_multDomain_trivial_at_2D_minus_2 hD⟩

end QuantumWielandt
