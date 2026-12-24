import Mathlib

/-!
# Brent equations for bilinear matrix-multiplication schemes

A scheme of length `r` for `m × n` by `n × p` matrix multiplication is a triple of families
`U t : Matrix (Fin m) (Fin n) R`, `V t : Matrix (Fin n) (Fin p) R`,
`W t : Matrix (Fin m) (Fin p) R` (output convention: `W t` is the coefficient matrix of the
`t`-th product in the result). It computes
`A * B = ∑ t, (⟪U t, A⟫ * ⟪V t, B⟫) • W t`.

Main results (over any commutative ring `R`):
* `MM333BrentVerify.computes_iff_brentOut`: the scheme computes `A * B` for all `A, B`
  iff the `(m n) (n p) (m p)` Brent equations hold (output convention);
* `MM333BrentVerify.brentTrace_iff_brentOut`: the same equations written in the trace
  convention `∑ t, U t i j * V t k l * Wt t a b = δ_{jk} δ_{la} δ_{bi}` with `Wt t = (W t)ᵀ`;
* `MM333BrentVerify.BrentOut.map`: Brent equations over `ℤ` transfer along `Int.cast`
  to every commutative ring (in particular `ℚ` and `ZMod q`).
-/

open Matrix Finset

namespace MM333BrentVerify

variable {R : Type*} [CommRing R] {m n p r : ℕ}

/-- Frobenius pairing `⟪X, A⟫ = ∑ i j, X i j * A i j`. -/
def pair {a b : ℕ} (X A : Matrix (Fin a) (Fin b) R) : R := ∑ i, ∑ j, X i j * A i j

/-- The bilinear map computed by a scheme (output convention). -/
def schemeMul (U : Fin r → Matrix (Fin m) (Fin n) R) (V : Fin r → Matrix (Fin n) (Fin p) R)
    (W : Fin r → Matrix (Fin m) (Fin p) R) (A : Matrix (Fin m) (Fin n) R)
    (B : Matrix (Fin n) (Fin p) R) : Matrix (Fin m) (Fin p) R :=
  ∑ t, (pair (U t) A * pair (V t) B) • W t

/-- Brent equations, output convention:
`∑ t, U t i j * V t k l * W t a b = [j = k ∧ a = i ∧ b = l]`. -/
def BrentOut (U : Fin r → Matrix (Fin m) (Fin n) R) (V : Fin r → Matrix (Fin n) (Fin p) R)
    (W : Fin r → Matrix (Fin m) (Fin p) R) : Prop :=
  ∀ (i : Fin m) (j k : Fin n) (l : Fin p) (a : Fin m) (b : Fin p),
    ∑ t, U t i j * V t k l * W t a b = if j = k ∧ a = i ∧ b = l then 1 else 0

/-- Brent equations, trace convention (`Wt t` is `p × m`):
`∑ t, U t i j * V t k l * Wt t a b = [j = k ∧ l = a ∧ b = i]`. -/
def BrentTrace (U : Fin r → Matrix (Fin m) (Fin n) R) (V : Fin r → Matrix (Fin n) (Fin p) R)
    (Wt : Fin r → Matrix (Fin p) (Fin m) R) : Prop :=
  ∀ (i : Fin m) (j k : Fin n) (l : Fin p) (a : Fin p) (b : Fin m),
    ∑ t, U t i j * V t k l * Wt t a b = if j = k ∧ l = a ∧ b = i then 1 else 0

theorem brentTrace_iff_brentOut (U : Fin r → Matrix (Fin m) (Fin n) R)
    (V : Fin r → Matrix (Fin n) (Fin p) R) (W : Fin r → Matrix (Fin m) (Fin p) R) :
    BrentTrace U V (fun t ↦ (W t)ᵀ) ↔ BrentOut U V W := by
  constructor
  · intro h i j k l a b
    have := h i j k l b a
    simp only [transpose_apply] at this
    rw [this]
    congr 1
    apply propext
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h3, h2.symm⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h3.symm, h2⟩
  · intro h i j k l a b
    have := h i j k l b a
    simp only [transpose_apply]
    rw [this]
    congr 1
    apply propext
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h3.symm, h2⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h3, h2.symm⟩

lemma pair_single {a b : ℕ} (X : Matrix (Fin a) (Fin b) R) (i : Fin a) (j : Fin b) :
    pair X (Matrix.single i j (1 : R)) = X i j := by
  unfold pair
  rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
  · simp
  · intro j' _ hj'
    simp [Ne.symm hj']
  · simp
  · intro i' _ hi'
    exact Finset.sum_eq_zero fun j' _ ↦ by simp [Ne.symm hi']
  · simp

lemma schemeMul_apply (U : Fin r → Matrix (Fin m) (Fin n) R)
    (V : Fin r → Matrix (Fin n) (Fin p) R) (W : Fin r → Matrix (Fin m) (Fin p) R)
    (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin n) (Fin p) R) (a : Fin m) (b : Fin p) :
    schemeMul U V W A B a b =
      ∑ i, ∑ j, ∑ k, ∑ l, A i j * B k l * ∑ t, U t i j * V t k l * W t a b := by
  simp only [schemeMul, pair, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  calc ∑ t, (∑ i, ∑ j, U t i j * A i j) * (∑ k, ∑ l, V t k l * B k l) * W t a b
      = ∑ t, ∑ i, ∑ j, ∑ k, ∑ l, A i j * B k l * (U t i j * V t k l * W t a b) := by
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [Finset.sum_mul, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_mul, Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun l _ ↦ ?_
        ring
    _ = ∑ i, ∑ j, ∑ k, ∑ l, ∑ t, A i j * B k l * (U t i j * V t k l * W t a b) := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_comm]
    _ = _ := by simp only [Finset.mul_sum]

/-- **Brent equivalence.** Over any commutative ring, a scheme computes matrix
multiplication on all inputs iff it satisfies the Brent equations (output convention). -/
theorem computes_iff_brentOut (U : Fin r → Matrix (Fin m) (Fin n) R)
    (V : Fin r → Matrix (Fin n) (Fin p) R) (W : Fin r → Matrix (Fin m) (Fin p) R) :
    (∀ A B, schemeMul U V W A B = A * B) ↔ BrentOut U V W := by
  constructor
  · intro h i j k l a b
    have hab := congrFun (congrFun (h (Matrix.single i j 1) (Matrix.single k l 1)) a) b
    simp only [schemeMul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, pair_single] at hab
    rw [hab, Matrix.mul_apply]
    by_cases hjk : j = k
    · subst hjk
      rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _) (fun x _ hx ↦ by
        simp [Ne.symm hx])]
      by_cases hai : a = i <;> by_cases hbl : b = l
      · subst hai; subst hbl; simp
      · simp [Matrix.single_apply, hbl, Ne.symm hbl]
      · simp [Matrix.single_apply, hai, Ne.symm hai]
      · simp [Matrix.single_apply, hai, Ne.symm hai]
    · rw [show (if j = k ∧ a = i ∧ b = l then (1 : R) else 0) = 0 from by simp [hjk]]
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      by_cases hx : j = x
      · subst hx; simp [Matrix.single_apply, Ne.symm hjk]
      · simp [Matrix.single_apply, hx]
  · intro h A B
    ext a b
    rw [schemeMul_apply, Matrix.mul_apply]
    simp only [BrentOut] at h
    simp only [h]
    rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _) (fun i _ hi ↦
      Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun l _ ↦
        by simp [Ne.symm hi])]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _) (fun k _ hk ↦
      Finset.sum_eq_zero fun l _ ↦ by simp [Ne.symm hk])]
    rw [Finset.sum_eq_single_of_mem b (Finset.mem_univ _) (fun l _ hl ↦ by simp [Ne.symm hl])]
    simp

/-- Brent equations proved over `ℤ` hold over every commutative ring after `Int.cast`. -/
theorem BrentOut.map {U : Fin r → Matrix (Fin m) (Fin n) ℤ} {V : Fin r → Matrix (Fin n) (Fin p) ℤ}
    {W : Fin r → Matrix (Fin m) (Fin p) ℤ} (h : BrentOut U V W) :
    BrentOut (R := R) (fun t ↦ (U t).map (Int.cast : ℤ → R))
      (fun t ↦ (V t).map (Int.cast : ℤ → R)) (fun t ↦ (W t).map (Int.cast : ℤ → R)) := by
  intro i j k l a b
  have := congrArg (Int.cast : ℤ → R) (h i j k l a b)
  simp only [Int.cast_sum, Int.cast_mul] at this
  simp only [Matrix.map_apply, this]
  split_ifs <;> simp

/-! ## Strassen's scheme (calibration, `r = 7`) -/

/-- `U` factors of the scheme `strassen` (output convention, over `ℤ`). -/
def strassenU : Fin 7 → Matrix (Fin 2) (Fin 2) ℤ := ![
  !![1, 0; 0, 1],
  !![0, 0; 1, 1],
  !![1, 0; 0, 0],
  !![0, 0; 0, 1],
  !![1, 1; 0, 0],
  !![-1, 0; 1, 0],
  !![0, 1; 0, -1]
]

/-- `V` factors of the scheme `strassen` (output convention, over `ℤ`). -/
def strassenV : Fin 7 → Matrix (Fin 2) (Fin 2) ℤ := ![
  !![1, 0; 0, 1],
  !![1, 0; 0, 0],
  !![0, 1; 0, -1],
  !![-1, 0; 1, 0],
  !![0, 0; 0, 1],
  !![1, 1; 0, 0],
  !![0, 0; 1, 1]
]

/-- `W` factors of the scheme `strassen` (output convention, over `ℤ`). -/
def strassenW : Fin 7 → Matrix (Fin 2) (Fin 2) ℤ := ![
  !![1, 0; 0, 1],
  !![0, 0; 1, -1],
  !![0, 1; 0, 1],
  !![1, 0; 1, 0],
  !![-1, 1; 0, 0],
  !![0, 0; 0, 1],
  !![1, 0; 0, 0]
]



theorem strassen_brent : BrentOut strassenU strassenV strassenW := by
  unfold BrentOut; decide +kernel

/-! ## Laderman's rank-23 scheme for `3 × 3` (transcribed; checked by the kernel below) -/

/-- `U` factors of the scheme `laderman` (output convention, over `ℤ`). -/
def ladermanU : Fin 23 → Matrix (Fin 3) (Fin 3) ℤ := ![
  !![1, 1, 1; -1, -1, 0; 0, -1, -1],
  !![1, 0, 0; -1, 0, 0; 0, 0, 0],
  !![0, 0, 0; 0, 1, 0; 0, 0, 0],
  !![-1, 0, 0; 1, 1, 0; 0, 0, 0],
  !![0, 0, 0; 1, 1, 0; 0, 0, 0],
  !![1, 0, 0; 0, 0, 0; 0, 0, 0],
  !![-1, 0, 0; 0, 0, 0; 1, 1, 0],
  !![-1, 0, 0; 0, 0, 0; 1, 0, 0],
  !![0, 0, 0; 0, 0, 0; 1, 1, 0],
  !![1, 1, 1; 0, -1, -1; -1, -1, 0],
  !![0, 0, 0; 0, 0, 0; 0, 1, 0],
  !![0, 0, -1; 0, 0, 0; 0, 1, 1],
  !![0, 0, 1; 0, 0, 0; 0, 0, -1],
  !![0, 0, 1; 0, 0, 0; 0, 0, 0],
  !![0, 0, 0; 0, 0, 0; 0, 1, 1],
  !![0, 0, -1; 0, 1, 1; 0, 0, 0],
  !![0, 0, 1; 0, 0, -1; 0, 0, 0],
  !![0, 0, 0; 0, 1, 1; 0, 0, 0],
  !![0, 1, 0; 0, 0, 0; 0, 0, 0],
  !![0, 0, 0; 0, 0, 1; 0, 0, 0],
  !![0, 0, 0; 1, 0, 0; 0, 0, 0],
  !![0, 0, 0; 0, 0, 0; 1, 0, 0],
  !![0, 0, 0; 0, 0, 0; 0, 0, 1]
]

/-- `V` factors of the scheme `laderman` (output convention, over `ℤ`). -/
def ladermanV : Fin 23 → Matrix (Fin 3) (Fin 3) ℤ := ![
  !![0, 0, 0; 0, 1, 0; 0, 0, 0],
  !![0, -1, 0; 0, 1, 0; 0, 0, 0],
  !![-1, 1, 0; 1, -1, -1; -1, 0, 1],
  !![1, -1, 0; 0, 1, 0; 0, 0, 0],
  !![-1, 1, 0; 0, 0, 0; 0, 0, 0],
  !![1, 0, 0; 0, 0, 0; 0, 0, 0],
  !![1, 0, -1; 0, 0, 1; 0, 0, 0],
  !![0, 0, 1; 0, 0, -1; 0, 0, 0],
  !![-1, 0, 1; 0, 0, 0; 0, 0, 0],
  !![0, 0, 0; 0, 0, 1; 0, 0, 0],
  !![-1, 0, 1; 1, -1, -1; -1, 1, 0],
  !![0, 0, 0; 0, 1, 0; 1, -1, 0],
  !![0, 0, 0; 0, 1, 0; 0, -1, 0],
  !![0, 0, 0; 0, 0, 0; 1, 0, 0],
  !![0, 0, 0; 0, 0, 0; -1, 1, 0],
  !![0, 0, 0; 0, 0, 1; 1, 0, -1],
  !![0, 0, 0; 0, 0, 1; 0, 0, -1],
  !![0, 0, 0; 0, 0, 0; -1, 0, 1],
  !![0, 0, 0; 1, 0, 0; 0, 0, 0],
  !![0, 0, 0; 0, 0, 0; 0, 1, 0],
  !![0, 0, 1; 0, 0, 0; 0, 0, 0],
  !![0, 1, 0; 0, 0, 0; 0, 0, 0],
  !![0, 0, 0; 0, 0, 0; 0, 0, 1]
]

/-- `W` factors of the scheme `laderman` (output convention, over `ℤ`). -/
def ladermanW : Fin 23 → Matrix (Fin 3) (Fin 3) ℤ := ![
  !![0, 1, 0; 0, 0, 0; 0, 0, 0],
  !![0, 0, 0; 1, 1, 0; 0, 0, 0],
  !![0, 0, 0; 1, 0, 0; 0, 0, 0],
  !![0, 1, 0; 1, 1, 0; 0, 0, 0],
  !![0, 1, 0; 0, 1, 0; 0, 0, 0],
  !![1, 1, 1; 1, 1, 0; 1, 0, 1],
  !![0, 0, 1; 0, 0, 0; 1, 0, 1],
  !![0, 0, 0; 0, 0, 0; 1, 0, 1],
  !![0, 0, 1; 0, 0, 0; 0, 0, 1],
  !![0, 0, 1; 0, 0, 0; 0, 0, 0],
  !![0, 0, 0; 0, 0, 0; 1, 0, 0],
  !![0, 1, 0; 0, 0, 0; 1, 1, 0],
  !![0, 0, 0; 0, 0, 0; 1, 1, 0],
  !![1, 1, 1; 1, 0, 1; 1, 1, 0],
  !![0, 1, 0; 0, 0, 0; 0, 1, 0],
  !![0, 0, 1; 1, 0, 1; 0, 0, 0],
  !![0, 0, 0; 1, 0, 1; 0, 0, 0],
  !![0, 0, 1; 0, 0, 1; 0, 0, 0],
  !![1, 0, 0; 0, 0, 0; 0, 0, 0],
  !![0, 0, 0; 0, 1, 0; 0, 0, 0],
  !![0, 0, 0; 0, 0, 1; 0, 0, 0],
  !![0, 0, 0; 0, 0, 0; 0, 1, 0],
  !![0, 0, 0; 0, 0, 0; 0, 0, 1]
]



/-- All 729 Brent equations for the rank-23 scheme, over `ℤ`, by kernel evaluation. -/
theorem laderman_brent : BrentOut ladermanU ladermanV ladermanW := by
  unfold BrentOut; decide +kernel

/-- The rank-23 scheme computes `3 × 3` matrix multiplication over every commutative ring
(in particular `ℚ`, `ℤ` and `ZMod q`). -/
theorem laderman_computes (A B : Matrix (Fin 3) (Fin 3) R) :
    schemeMul (fun t ↦ (ladermanU t).map (Int.cast : ℤ → R))
      (fun t ↦ (ladermanV t).map (Int.cast : ℤ → R))
      (fun t ↦ (ladermanW t).map (Int.cast : ℤ → R)) A B = A * B :=
  (computes_iff_brentOut _ _ _).2 laderman_brent.map A B

/-- Negative control: changing one coefficient of `U₀` from `1` to `2` breaks the equations,
and the kernel refutes the mutated system. -/
theorem laderman_mutant_not_brent :
    ¬ BrentOut (Function.update ladermanU 0 (ladermanU 0 + Matrix.single 0 0 1))
      ladermanV ladermanW := by
  unfold BrentOut; decide +kernel

/-! ## AlphaTensor's rank-23 scheme for `3 × 3` (pinned `factorizations_r.npz`, key `3,3,3`) -/

/-- `U` factors of the scheme `alphatensor333` (output convention, over `ℤ`). -/
def alphatensor333U : Fin 23 → Matrix (Fin 3) (Fin 3) ℤ := ![
  !![0, 0, 0; 0, 0, 0; 0, 1, 0],
  !![1, 0, 0; 0, 0, 0; -1, 1, 0],
  !![0, 0, 0; 0, 1, -1; 0, -1, 0],
  !![0, 1, 0; 0, 0, 0; 0, 0, 0],
  !![0, 1, 0; 0, 1, -1; 0, 0, 0],
  !![0, 0, 0; 0, 1, -1; 0, -1, 1],
  !![0, 0, 0; 0, 0, 0; 0, 0, 1],
  !![1, 0, 0; 0, 0, 0; -1, 0, -1],
  !![0, 1, -1; 0, 1, -1; 0, 0, 0],
  !![0, 0, 0; 0, 0, 0; 1, -1, 0],
  !![0, 0, 0; 0, 0, 0; 1, 0, 1],
  !![1, -1, 0; 0, 0, 0; -1, 1, 0],
  !![1, 0, 1; 0, 0, 0; -1, 0, -1],
  !![1, 0, 0; 0, 0, 0; 0, 0, 0],
  !![0, 1, 0; 0, 1, 0; 0, 0, 0],
  !![0, 0, 0; 0, 1, -1; 0, 0, 0],
  !![0, 0, 0; 1, 1, 0; -1, -1, 0],
  !![0, 0, 0; 1, 0, 0; 2, 0, 2],
  !![0, 0, 0; 0, 1, 0; 0, -1, 0],
  !![1, 0, 0; 0, 0, 0; -1, 0, 0],
  !![0, 1, 0; -1, 1, 0; 0, 0, 0],
  !![0, 0, 1; 0, 0, 0; 0, 0, 0],
  !![0, 0, 0; 1, 0, 1; 2, 0, 2]
]

/-- `V` factors of the scheme `alphatensor333` (output convention, over `ℤ`). -/
def alphatensor333V : Fin 23 → Matrix (Fin 3) (Fin 3) ℤ := ![
  !![0, 1, 0; -1, 1, 0; 0, 0, 0],
  !![0, 1, 0; -2, 1, 1; 0, 0, 0],
  !![0, 0, 0; 1, 0, 0; 0, 1, 0],
  !![0, 0, 0; 1, 0, -1; 0, 0, 0],
  !![0, 0, 0; 1, 0, 0; 0, 0, 1],
  !![0, 0, 0; 0, 0, 0; 0, 1, 0],
  !![1, 0, 0; 0, 0, 0; -1, 1, 0],
  !![1, 0, 0; 0, 0, 0; -1, 0, 1],
  !![0, 0, 0; 0, 0, 0; 0, 0, 1],
  !![0, 1, 0; 0, 0, 0; 0, 0, 0],
  !![1, 0, 0; 0, 0, 0; 0, 0, 0],
  !![0, 0, 0; 2, -1, -1; 0, 0, 0],
  !![0, 0, 0; 0, 0, 0; 1, 0, -1],
  !![0, 0, 1; 0, 0, 0; 0, 0, 0],
  !![0, 0, 1; 0, 0, 1; 0, 0, 1],
  !![0, 0, 0; 1, 0, 0; 0, 0, 0],
  !![0, 1, 0; 0, 0, 0; 0, 0, 0],
  !![1, 0, 0; -1, 0, 0; -1, 0, 0],
  !![0, 1, 0; 0, -1, 0; 0, -1, 0],
  !![1, -1, -1; 2, -1, -1; -1, 0, 1],
  !![0, 0, 1; 0, 0, 0; 0, 0, 0],
  !![0, 0, 0; 0, 0, 0; 0, 1, -1],
  !![0, 0, 0; 1, 0, 0; 1, 0, 0]
]

/-- `W` factors of the scheme `alphatensor333` (output convention, over `ℤ`). -/
def alphatensor333W : Fin 23 → Matrix (Fin 3) (Fin 3) ℤ := ![
  !![0, 0, 0; 0, 1, 0; 0, 1, -1],
  !![0, 1, 0; 0, 0, 0; 0, 0, 1],
  !![0, 0, 0; 0, -1, 0; -1, -1, -1],
  !![0, 1, -1; 0, 0, 1; 0, 0, 0],
  !![1, 1, 1; 0, 0, -1; 0, 0, 0],
  !![0, 0, 0; 0, 0, 0; 1, 1, 1],
  !![0, 0, 0; 0, 0, 0; -1, 0, -1],
  !![1, 0, 0; 0, 0, 0; 0, 0, -1],
  !![-1, -1, -1; 0, 0, 0; 0, 0, 0],
  !![0, 1, 0; 0, 1, 0; 0, 1, 0],
  !![1, 0, 0; -2, 0, 0; 1, 0, 0],
  !![0, 1, 0; 0, 0, 0; 0, 0, 0],
  !![1, 0, 0; 0, 0, 0; 0, 0, 0],
  !![0, 0, 1; 0, 0, 0; 0, 0, 1],
  !![0, 0, 0; 0, 0, 1; 0, 0, 0],
  !![-1, -1, -1; 1, 1, 1; 1, 1, 1],
  !![0, 0, 0; 0, 1, 0; 0, 0, 0],
  !![0, 0, 0; 1, 0, 0; 0, 0, 0],
  !![0, 0, 0; 0, -1, 0; 0, 0, 0],
  !![0, 0, 0; 0, 0, 0; 0, 0, 1],
  !![0, 0, 0; 0, 0, -1; 0, 0, 0],
  !![0, 1, 0; 0, 0, 0; 0, 0, 0],
  !![0, 0, 0; 1, 0, 0; 0, 0, 0]
]



theorem alphatensor333_brent : BrentOut alphatensor333U alphatensor333V alphatensor333W := by
  unfold BrentOut; decide +kernel

end MM333BrentVerify

#print axioms MM333BrentVerify.computes_iff_brentOut
#print axioms MM333BrentVerify.brentTrace_iff_brentOut
#print axioms MM333BrentVerify.BrentOut.map
#print axioms MM333BrentVerify.strassen_brent
#print axioms MM333BrentVerify.laderman_brent
#print axioms MM333BrentVerify.laderman_computes
#print axioms MM333BrentVerify.laderman_mutant_not_brent
#print axioms MM333BrentVerify.alphatensor333_brent
