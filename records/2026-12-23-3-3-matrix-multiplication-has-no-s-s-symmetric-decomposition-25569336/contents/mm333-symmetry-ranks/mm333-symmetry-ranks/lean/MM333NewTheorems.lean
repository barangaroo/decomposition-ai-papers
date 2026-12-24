import Mathlib

/-!
# Formalizations for 3 × 3 Matrix Multiplication over `ZMod 3` and `ℤ`

Standalone Lean 4 (Mathlib) formalization complementing `MM333BrentVerify.lean`:

1. **Ring-homomorphism rank monotonicity (`BrentOut.mapRingHom`, `BrentTrace.mapRingHom`)**:
   any ring homomorphism `f : R →+* S` transports valid bilinear schemes (in particular
   `ℤ →+* ZMod p` and `Localization.AtPrime` / `Subring ℚ` → `ZMod p`).
2. **Theorem 1(a) (`char3_frobenius_diagonal`, `char3_c3_fixed_count_pos`,
   `char3_c3_unique_fixed_eq_one`)**: over `ZMod 3`, any `C_3`-invariant decomposition of
   `⟨n, n, n⟩` into `m` fixed cubes `u_r^{\otimes 3}` and `k` free `C_3`-orbits satisfies
   `∑ r, U_fix r = 1`, hence `1 ≤ m` (for `0 < n`) and `U_fix 0 = 1` when `m = 1`.
3. **Kernel-checked witnesses (`decide +kernel`, zero `sorry`, no compiled evaluation)**:
   * `c4c3_brent` & `c4c3_invariant`: 729 Brent equations over `ZMod 3` and full 12-element
     `C_4^{\mathrm{diag}} \times C_3` invariance of `c4xc3_r23_f3.sol.json`;
   * `c3Ternary_brent`, `c3Ternary_computes`, & `c3Ternary_c3_invariant`: 729 Brent equations
     over `ℤ` (hence every `CommRing R`) and `C_3` invariance (5 fixed cubes + 6 triples) of
     `e333_c3_f3_c3_r23_m5_k6_0_lifted_Q.json`;
   * `cartan_k4_witness_exact`: 35/35 basis triples of `ω_3|_W(A, B, C) = Tr([A, B] C)` on the
     7-dimensional complement `W ⊂ sl_3(𝔽_3)` of `⟨I_3⟩` over `ZMod 3`.
-/

open Matrix Finset

namespace MM333NewTheorems

section Generic

variable {R S : Type*} [CommRing R] [CommRing S] {m n p r : ℕ}

/-- Brent equations, output convention (`W t` is `m × p`). -/
def BrentOut (U : Fin r → Matrix (Fin m) (Fin n) R) (V : Fin r → Matrix (Fin n) (Fin p) R)
    (W : Fin r → Matrix (Fin m) (Fin p) R) : Prop :=
  ∀ (i : Fin m) (j k : Fin n) (l : Fin p) (a : Fin m) (b : Fin p),
    ∑ t, U t i j * V t k l * W t a b = if j = k ∧ a = i ∧ b = l then 1 else 0

/-- Brent equations, trace convention (`Wt t` is `p × m`). -/
def BrentTrace (U : Fin r → Matrix (Fin m) (Fin n) R) (V : Fin r → Matrix (Fin n) (Fin p) R)
    (Wt : Fin r → Matrix (Fin p) (Fin m) R) : Prop :=
  ∀ (i : Fin m) (j k : Fin n) (l : Fin p) (a : Fin p) (b : Fin m),
    ∑ t, U t i j * V t k l * Wt t a b = if j = k ∧ l = a ∧ b = i then 1 else 0

/-- Any ring homomorphism `f : R →+* S` transports output-convention Brent schemes
(including `ℤ →+* ZMod p` and localization reductions `ℤ_{(p)} →+* ZMod p`). -/
theorem BrentOut.mapRingHom (f : R →+* S) {U : Fin r → Matrix (Fin m) (Fin n) R}
    {V : Fin r → Matrix (Fin n) (Fin p) R} {W : Fin r → Matrix (Fin m) (Fin p) R}
    (h : BrentOut U V W) :
    BrentOut (fun t ↦ (U t).map f) (fun t ↦ (V t).map f) (fun t ↦ (W t).map f) := by
  intro i j k l a b
  have hf := congrArg f (h i j k l a b)
  simp only [map_sum, map_mul] at hf
  simp only [Matrix.map_apply, hf]
  split_ifs <;> simp

/-- Any ring homomorphism `f : R →+* S` transports trace-convention Brent schemes. -/
theorem BrentTrace.mapRingHom (f : R →+* S) {U : Fin r → Matrix (Fin m) (Fin n) R}
    {V : Fin r → Matrix (Fin n) (Fin p) R} {Wt : Fin r → Matrix (Fin p) (Fin m) R}
    (h : BrentTrace U V Wt) :
    BrentTrace (fun t ↦ (U t).map f) (fun t ↦ (V t).map f) (fun t ↦ (Wt t).map f) := by
  intro i j k l a b
  have hf := congrArg f (h i j k l a b)
  simp only [map_sum, map_mul] at hf
  simp only [Matrix.map_apply, hf]
  split_ifs <;> simp

/-- Frobenius pairing `⟪X, A⟫ = ∑ i j, X i j * A i j`. -/
def pair {a b : ℕ} (X A : Matrix (Fin a) (Fin b) R) : R := ∑ i, ∑ j, X i j * A i j

/-- Bilinear product computed by a trace-convention scheme (`W_out t = (Wt t)ᵀ`). -/
def schemeMulTrace (U : Fin r → Matrix (Fin m) (Fin n) R) (V : Fin r → Matrix (Fin n) (Fin p) R)
    (Wt : Fin r → Matrix (Fin p) (Fin m) R) (A : Matrix (Fin m) (Fin n) R)
    (B : Matrix (Fin n) (Fin p) R) : Matrix (Fin m) (Fin p) R :=
  ∑ t, (pair (U t) A * pair (V t) B) • (Wt t)ᵀ

theorem schemeMulTrace_eq_mul_of_brentTrace {U : Fin r → Matrix (Fin m) (Fin n) R}
    {V : Fin r → Matrix (Fin n) (Fin p) R} {Wt : Fin r → Matrix (Fin p) (Fin m) R}
    (h : BrentTrace U V Wt) (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin n) (Fin p) R) :
    schemeMulTrace U V Wt A B = A * B := by
  ext a b
  have happ : schemeMulTrace U V Wt A B a b =
      ∑ i, ∑ j, ∑ k, ∑ l, A i j * B k l * ∑ t, U t i j * V t k l * Wt t b a := by
    simp only [schemeMulTrace, pair, Matrix.sum_apply, Matrix.smul_apply, Matrix.transpose_apply,
      smul_eq_mul]
    calc ∑ t, (∑ i, ∑ j, U t i j * A i j) * (∑ k, ∑ l, V t k l * B k l) * Wt t b a
        = ∑ t, ∑ i, ∑ j, ∑ k, ∑ l, A i j * B k l * (U t i j * V t k l * Wt t b a) := by
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [Finset.sum_mul, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_mul, Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun l _ ↦ ?_
          ring
      _ = ∑ i, ∑ j, ∑ k, ∑ l, ∑ t, A i j * B k l * (U t i j * V t k l * Wt t b a) := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_comm]
      _ = _ := by simp only [Finset.mul_sum]
  rw [happ, Matrix.mul_apply]
  simp only [BrentTrace] at h
  simp only [h]
  rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _) (fun i _ hi ↦
    Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun l _ ↦
      by simp [Ne.symm hi])]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _) (fun k _ hk ↦
    Finset.sum_eq_zero fun l _ ↦ by simp [Ne.symm hk])]
  rw [Finset.sum_eq_single_of_mem b (Finset.mem_univ _) (fun l _ hl ↦ by simp [hl])]
  simp

end Generic

/-! ## Theorem 1(a): Characteristic-3 Frobenius Diagonal Identity -/

section Char3Frobenius

lemma zmod3_cube (x : ZMod 3) : x * x * x = x := by
  revert x; decide

lemma zmod3_cyc_sum_zero (a b c : ZMod 3) : a * b * c + b * c * a + c * a * b = 0 := by
  revert a b c; decide

/-- A `C_3`-invariant decomposition of `⟨n, n, n⟩` over `ZMod 3` into `m` fixed cubes
`U_fix r ⊗ U_fix r ⊗ U_fix r` and `k` free `C_3`-orbits
`A s ⊗ B s ⊗ C s + B s ⊗ C s ⊗ A s + C s ⊗ A s ⊗ B s`. -/
def C3BrentZMod3 {n m k : ℕ} (U_fix : Fin m → Matrix (Fin n) (Fin n) (ZMod 3))
    (A B C : Fin k → Matrix (Fin n) (Fin n) (ZMod 3)) : Prop :=
  ∀ (i j k' l a b : Fin n),
    (∑ r, U_fix r i j * U_fix r k' l * U_fix r a b) +
      (∑ s, (A s i j * B s k' l * C s a b + B s i j * C s k' l * A s a b +
        C s i j * A s k' l * B s a b)) =
      if j = k' ∧ l = a ∧ b = i then 1 else 0

/-- **Theorem 1(a) (Characteristic-3 Frobenius Diagonal Identity).**
In any `C_3`-invariant decomposition of `⟨n, n, n⟩` over `ZMod 3`, the sum of the `m`
fixed-cube matrices equals the identity matrix `I_n`. -/
theorem char3_frobenius_diagonal {n m k : ℕ}
    {U_fix : Fin m → Matrix (Fin n) (Fin n) (ZMod 3)}
    {A B C : Fin k → Matrix (Fin n) (Fin n) (ZMod 3)}
    (h : C3BrentZMod3 U_fix A B C) :
    (∑ r, U_fix r) = (1 : Matrix (Fin n) (Fin n) (ZMod 3)) := by
  ext i j
  have hdiag := h i j i j i j
  simp only [zmod3_cube, zmod3_cyc_sum_zero, Finset.sum_const_zero, add_zero] at hdiag
  rw [Matrix.sum_apply, hdiag, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := Ne.symm hij
    simp [hij, hji]

/-- Corollary: no cube-free (`m = 0`) `C_3`-invariant decomposition of `⟨n, n, n⟩` (`n ≥ 1`)
exists over `ZMod 3`. -/
theorem char3_c3_fixed_count_pos {n m k : ℕ} (hn : 0 < n)
    {U_fix : Fin m → Matrix (Fin n) (Fin n) (ZMod 3)}
    {A B C : Fin k → Matrix (Fin n) (Fin n) (ZMod 3)}
    (h : C3BrentZMod3 U_fix A B C) : 1 ≤ m := by
  by_contra hm
  have hm0 : m = 0 := by omega
  subst hm0
  have h1 := char3_frobenius_diagonal h
  have h00 := congrFun (congrFun h1 ⟨0, hn⟩) ⟨0, hn⟩
  simp at h00

/-- Corollary: when `m = 1`, the unique fixed cube matrix is forced to equal `I_n`. -/
theorem char3_c3_unique_fixed_eq_one {n k : ℕ}
    {U_fix : Fin 1 → Matrix (Fin n) (Fin n) (ZMod 3)}
    {A B C : Fin k → Matrix (Fin n) (Fin n) (ZMod 3)}
    (h : C3BrentZMod3 U_fix A B C) :
    U_fix 0 = (1 : Matrix (Fin n) (Fin n) (ZMod 3)) := by
  simpa using char3_frobenius_diagonal h

end Char3Frobenius

/-! ## Witness Data and Kernel-Checked Certificates -/

def c4c3U : Fin 23 → Matrix (Fin 3) (Fin 3) (ZMod 3) := ![
  !![0, 0, 0; 0, 0, 0; 1, 2, 0],
  !![0, 0, 0; 1, 0, 1; 0, 0, 0],
  !![1, 2, 0; 1, 2, 0; 2, 1, 0],
  !![1, 1, 0; 2, 2, 0; 2, 2, 0],
  !![1, 0, 2; 2, 0, 1; 1, 0, 2],
  !![1, 0, 1; 2, 0, 2; 2, 0, 2],
  !![1, 1, 0; 2, 2, 0; 1, 1, 0],
  !![1, 2, 0; 1, 2, 0; 1, 2, 0],
  !![0, 0, 0; 2, 0, 1; 0, 0, 0],
  !![0, 0, 0; 0, 0, 0; 2, 2, 0],
  !![1, 0, 1; 1, 0, 1; 2, 0, 2],
  !![1, 0, 2; 1, 0, 2; 1, 0, 2],
  !![1, 0, 1; 2, 0, 2; 2, 2, 1],
  !![1, 1, 0; 2, 1, 1; 1, 1, 0],
  !![1, 2, 0; 1, 1, 1; 2, 1, 0],
  !![1, 0, 2; 1, 0, 2; 1, 2, 1],
  !![2, 0, 1; 2, 0, 1; 1, 0, 2],
  !![2, 1, 0; 1, 2, 0; 1, 2, 0],
  !![2, 2, 0; 2, 2, 0; 2, 2, 0],
  !![2, 0, 2; 1, 0, 1; 2, 0, 2],
  !![0, 0, 0; 0, 0, 0; 0, 1, 1],
  !![0, 0, 0; 0, 1, 2; 0, 0, 0],
  !![1, 0, 0; 0, 0, 2; 0, 1, 0]
]

def c4c3V : Fin 23 → Matrix (Fin 3) (Fin 3) (ZMod 3) := ![
  !![1, 0, 2; 2, 0, 1; 1, 0, 2],
  !![1, 2, 0; 1, 2, 0; 1, 2, 0],
  !![0, 0, 0; 2, 0, 1; 0, 0, 0],
  !![1, 2, 0; 1, 2, 0; 2, 1, 0],
  !![1, 0, 1; 2, 0, 2; 2, 0, 2],
  !![0, 0, 0; 0, 0, 0; 1, 2, 0],
  !![0, 0, 0; 1, 0, 1; 0, 0, 0],
  !![1, 1, 0; 2, 2, 0; 1, 1, 0],
  !![1, 1, 0; 2, 2, 0; 2, 2, 0],
  !![1, 0, 1; 1, 0, 1; 2, 0, 2],
  !![1, 0, 2; 1, 0, 2; 1, 0, 2],
  !![0, 0, 0; 0, 0, 0; 2, 2, 0],
  !![1, 0, 1; 2, 0, 2; 2, 2, 1],
  !![1, 1, 0; 2, 1, 1; 1, 1, 0],
  !![1, 2, 0; 1, 1, 1; 2, 1, 0],
  !![1, 0, 2; 1, 0, 2; 1, 2, 1],
  !![2, 0, 1; 2, 0, 1; 1, 0, 2],
  !![2, 1, 0; 1, 2, 0; 1, 2, 0],
  !![2, 2, 0; 2, 2, 0; 2, 2, 0],
  !![2, 0, 2; 1, 0, 1; 2, 0, 2],
  !![0, 0, 0; 0, 0, 0; 0, 1, 1],
  !![0, 0, 0; 0, 1, 2; 0, 0, 0],
  !![1, 0, 0; 0, 0, 2; 0, 1, 0]
]

def c4c3W : Fin 23 → Matrix (Fin 3) (Fin 3) (ZMod 3) := ![
  !![1, 0, 1; 2, 0, 2; 2, 0, 2],
  !![1, 1, 0; 2, 2, 0; 1, 1, 0],
  !![1, 1, 0; 2, 2, 0; 2, 2, 0],
  !![0, 0, 0; 2, 0, 1; 0, 0, 0],
  !![0, 0, 0; 0, 0, 0; 1, 2, 0],
  !![1, 0, 2; 2, 0, 1; 1, 0, 2],
  !![1, 2, 0; 1, 2, 0; 1, 2, 0],
  !![0, 0, 0; 1, 0, 1; 0, 0, 0],
  !![1, 2, 0; 1, 2, 0; 2, 1, 0],
  !![1, 0, 2; 1, 0, 2; 1, 0, 2],
  !![0, 0, 0; 0, 0, 0; 2, 2, 0],
  !![1, 0, 1; 1, 0, 1; 2, 0, 2],
  !![1, 0, 1; 2, 0, 2; 2, 2, 1],
  !![1, 1, 0; 2, 1, 1; 1, 1, 0],
  !![1, 2, 0; 1, 1, 1; 2, 1, 0],
  !![1, 0, 2; 1, 0, 2; 1, 2, 1],
  !![2, 0, 1; 2, 0, 1; 1, 0, 2],
  !![2, 1, 0; 1, 2, 0; 1, 2, 0],
  !![2, 2, 0; 2, 2, 0; 2, 2, 0],
  !![2, 0, 2; 1, 0, 1; 2, 0, 2],
  !![0, 0, 0; 0, 0, 0; 0, 1, 1],
  !![0, 0, 0; 0, 1, 2; 0, 0, 0],
  !![1, 0, 0; 0, 0, 2; 0, 1, 0]
]

def c4c3PermM4 : Fin 23 → Fin 23 := ![8, 0, 11, 10, 3, 2, 5, 4, 9, 1, 7, 6, 14, 12, 15, 13, 18, 16, 19, 17, 21, 20, 22]

def c4c3SignM4U : Fin 23 → ZMod 3 := ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]

def c4c3SignM4V : Fin 23 → ZMod 3 := ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]

def c4c3SignM4W : Fin 23 → ZMod 3 := ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]

def c4c3PermSig : Fin 23 → Fin 23 := ![4, 7, 8, 2, 5, 0, 1, 6, 3, 10, 11, 9, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]

def c4c3SignSigU : Fin 23 → ZMod 3 := ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]

def c4c3SignSigV : Fin 23 → ZMod 3 := ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]

def c4c3SignSigW : Fin 23 → ZMod 3 := ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]

def c3TernaryU : Fin 23 → Matrix (Fin 3) (Fin 3) ℤ := ![
  !![1, 0, 0; 0, 0, 0; 0, 0, 0],
  !![0, 0, 0; 0, 1, 0; 0, 0, 0],
  !![0, 0, 0; 0, 0, 0; 1, 1, -1],
  !![0, 1, 1; 0, 0, 0; 0, 0, 1],
  !![0, 1, 1; 0, 0, 0; -1, -1, 1],
  !![0, 0, 0; 0, 0, 1; 0, 0, -1],
  !![0, 0, 0; 0, 0, 0; 0, 1, 0],
  !![1, 1, 0; -1, -1, 0; 0, 0, 0],
  !![1, 0, 0; -1, 0, 0; 0, 0, 0],
  !![0, 0, 1; 0, 0, -1; 0, 0, 1],
  !![0, 0, 0; 1, 0, 0; -1, 0, 0],
  !![0, 1, 1; 0, 0, -1; 0, 0, 1],
  !![0, 0, 0; 1, 0, 0; -1, -1, 0],
  !![1, 1, 0; -1, 0, 0; 0, 0, 0],
  !![0, 0, 0; 1, 0, 0; 0, 0, 0],
  !![0, 1, 0; 0, 0, 0; 0, 0, 0],
  !![0, 1, 1; -1, -1, -1; 1, 1, 1],
  !![0, 0, 0; 0, 0, 0; 0, 0, 1],
  !![0, 0, 0; 0, 0, 0; 0, 1, 0],
  !![0, 1, 1; 0, -1, -1; 0, 0, 0],
  !![0, 1, 1; 0, 0, 0; 0, 0, 0],
  !![0, 0, 0; 0, 0, 0; 1, 1, 0],
  !![1, 0, -1; 0, 0, 0; 1, 1, -1]
]

def c3TernaryV : Fin 23 → Matrix (Fin 3) (Fin 3) ℤ := ![
  !![1, 0, 0; 0, 0, 0; 0, 0, 0],
  !![0, 0, 0; 0, 1, 0; 0, 0, 0],
  !![0, 0, 0; 0, 0, 0; 1, 1, -1],
  !![0, 1, 1; 0, 0, 0; 0, 0, 1],
  !![0, 1, 1; 0, 0, 0; -1, -1, 1],
  !![0, 0, 0; 0, 0, 0; 0, 1, 0],
  !![1, 1, 0; -1, -1, 0; 0, 0, 0],
  !![0, 0, 0; 0, 0, 1; 0, 0, -1],
  !![0, 0, 1; 0, 0, -1; 0, 0, 1],
  !![0, 0, 0; 1, 0, 0; -1, 0, 0],
  !![1, 0, 0; -1, 0, 0; 0, 0, 0],
  !![0, 0, 0; 1, 0, 0; -1, -1, 0],
  !![1, 1, 0; -1, 0, 0; 0, 0, 0],
  !![0, 1, 1; 0, 0, -1; 0, 0, 1],
  !![0, 1, 0; 0, 0, 0; 0, 0, 0],
  !![0, 1, 1; -1, -1, -1; 1, 1, 1],
  !![0, 0, 0; 1, 0, 0; 0, 0, 0],
  !![0, 0, 0; 0, 0, 0; 0, 1, 0],
  !![0, 1, 1; 0, -1, -1; 0, 0, 0],
  !![0, 0, 0; 0, 0, 0; 0, 0, 1],
  !![0, 0, 0; 0, 0, 0; 1, 1, 0],
  !![1, 0, -1; 0, 0, 0; 1, 1, -1],
  !![0, 1, 1; 0, 0, 0; 0, 0, 0]
]

def c3TernaryW : Fin 23 → Matrix (Fin 3) (Fin 3) ℤ := ![
  !![1, 0, 0; 0, 0, 0; 0, 0, 0],
  !![0, 0, 0; 0, 1, 0; 0, 0, 0],
  !![0, 0, 0; 0, 0, 0; -1, -1, 1],
  !![0, 1, 1; 0, 0, 0; 0, 0, 1],
  !![0, -1, -1; 0, 0, 0; 1, 1, -1],
  !![-1, -1, 0; 1, 1, 0; 0, 0, 0],
  !![0, 0, 0; 0, 0, -1; 0, 0, 1],
  !![0, 0, 0; 0, 0, 0; 0, -1, 0],
  !![0, 0, 0; -1, 0, 0; 1, 0, 0],
  !![-1, 0, 0; 1, 0, 0; 0, 0, 0],
  !![0, 0, -1; 0, 0, 1; 0, 0, -1],
  !![1, 1, 0; -1, 0, 0; 0, 0, 0],
  !![0, 1, 1; 0, 0, -1; 0, 0, 1],
  !![0, 0, 0; 1, 0, 0; -1, -1, 0],
  !![0, -1, -1; 1, 1, 1; -1, -1, -1],
  !![0, 0, 0; -1, 0, 0; 0, 0, 0],
  !![0, -1, 0; 0, 0, 0; 0, 0, 0],
  !![0, -1, -1; 0, 1, 1; 0, 0, 0],
  !![0, 0, 0; 0, 0, 0; 0, 0, -1],
  !![0, 0, 0; 0, 0, 0; 0, -1, 0],
  !![1, 0, -1; 0, 0, 0; 1, 1, -1],
  !![0, 1, 1; 0, 0, 0; 0, 0, 0],
  !![0, 0, 0; 0, 0, 0; 1, 1, 0]
]

def c3TernaryPermSig : Fin 23 → Fin 23 := ![0, 1, 2, 3, 4, 6, 7, 5, 9, 10, 8, 12, 13, 11, 15, 16, 14, 18, 19, 17, 21, 22, 20]

def c3TernarySignU : Fin 23 → ℤ := ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]

def c3TernarySignV : Fin 23 → ℤ := ![1, 1, -1, 1, -1, -1, -1, -1, -1, -1, -1, 1, 1, 1, -1, -1, -1, -1, -1, -1, 1, 1, 1]

def c3TernarySignW : Fin 23 → ℤ := ![1, 1, -1, 1, -1, -1, -1, -1, -1, -1, -1, 1, 1, 1, -1, -1, -1, -1, -1, -1, 1, 1, 1]

def cartanK4A : Fin 4 → Fin 7 → ZMod 3 := ![
  ![0, 0, 0, 0, 1, 2, 0],
  ![0, 0, 0, 1, 0, 0, 0],
  ![0, 0, 1, 0, 0, 2, 1],
  ![1, 0, 0, 1, 0, 0, 0]
]

def cartanK4B : Fin 4 → Fin 7 → ZMod 3 := ![
  ![0, 0, 1, 0, 0, 2, 0],
  ![1, 0, 2, 0, 1, 1, 0],
  ![0, 1, 1, 1, 0, 2, 1],
  ![0, 0, 0, 0, 0, 0, 1]
]

def cartanK4C : Fin 4 → Fin 7 → ZMod 3 := ![
  ![0, 2, 0, 0, 0, 0, 0],
  ![1, 0, 2, 1, 0, 1, 2],
  ![0, 0, 0, 0, 1, 0, 0],
  ![2, 0, 1, 0, 0, 0, 2]
]


/-! ### 1. Verified `C_4^{\mathrm{diag}} \times C_3`-invariant rank-23 scheme over `ZMod 3` -/

/-- The order-4 generator `M_4 = diag(1, [[0,-1],[1,0]])` and its inverse over `ZMod 3`. -/
def matM4 : Matrix (Fin 3) (Fin 3) (ZMod 3) := !![1, 0, 0; 0, 0, 2; 0, 1, 0]
def matM4Inv : Matrix (Fin 3) (Fin 3) (ZMod 3) := !![1, 0, 0; 0, 0, 1; 0, 2, 0]

theorem matM4_order4 :
    matM4 * matM4Inv = 1 ∧ matM4 * matM4 ≠ 1 ∧ matM4 * matM4 * matM4 * matM4 = 1 := by
  decide +kernel

/-- All 729 Brent equations over `ZMod 3` for `c4xc3_r23_f3.sol.json`. -/
theorem c4c3_brent : BrentTrace c4c3U c4c3V c4c3W := by
  unfold BrentTrace; decide +kernel

/-- Exact invariance of `c4xc3_r23_f3.sol.json` under both generators `Ad_{M_4}` and `σ`
(hence the entire 12-element group `C_4^{\mathrm{diag}} \times C_3`) as a literal multiset
of rank-1 tensors (with explicit bijections and factor signs satisfying `sU * sV * sW = 1`). -/
theorem c4c3_invariant :
    Function.Bijective c4c3PermM4 ∧
    Function.Bijective c4c3PermSig ∧
    (∀ r, c4c3SignM4U r * c4c3SignM4V r * c4c3SignM4W r = 1 ∧
          matM4 * c4c3U r * matM4Inv = c4c3SignM4U r • c4c3U (c4c3PermM4 r) ∧
          matM4 * c4c3V r * matM4Inv = c4c3SignM4V r • c4c3V (c4c3PermM4 r) ∧
          matM4 * c4c3W r * matM4Inv = c4c3SignM4W r • c4c3W (c4c3PermM4 r)) ∧
    (∀ r, c4c3SignSigU r * c4c3SignSigV r * c4c3SignSigW r = 1 ∧
          c4c3V r = c4c3SignSigU r • c4c3U (c4c3PermSig r) ∧
          c4c3W r = c4c3SignSigV r • c4c3V (c4c3PermSig r) ∧
          c4c3U r = c4c3SignSigW r • c4c3W (c4c3PermSig r)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Finite.injective_iff_bijective.symm]; decide +kernel
  · rw [Finite.injective_iff_bijective.symm]; decide +kernel
  · decide +kernel
  · decide +kernel

/-! ### 2. Verified `C_3`-invariant ternary integer rank-23 scheme (`m = 5, k = 6`) -/

/-- All 729 Brent equations over `ℤ` for `e333_c3_f3_c3_r23_m5_k6_0_lifted_Q.json`. -/
theorem c3Ternary_brent : BrentTrace c3TernaryU c3TernaryV c3TernaryW := by
  unfold BrentTrace; decide +kernel

lemma int_ternary_of_cube_eq (x : ℤ) (h : x * x * x = x) : x = -1 ∨ x = 0 ∨ x = 1 := by
  have h0 : x * ((x - 1) * (x + 1)) = 0 := by linarith [show x * ((x - 1) * (x + 1)) = x * x * x - x by ring]
  rcases mul_eq_zero.mp h0 with hx | h1
  · exact Or.inr (Or.inl hx)
  · rcases mul_eq_zero.mp h1 with h2 | h3
    · exact Or.inr (Or.inr (by omega))
    · exact Or.inl (by omega)

/-- Exact `C_3` invariance over `ℤ` (5 fixed cubes + 6 free 3-orbits) and ternary entries `{-1,0,1}`. -/
theorem c3Ternary_c3_invariant :
    Function.Bijective c3TernaryPermSig ∧
    (∀ r, c3TernarySignU r * c3TernarySignV r * c3TernarySignW r = 1 ∧
          c3TernaryV r = c3TernarySignU r • c3TernaryU (c3TernaryPermSig r) ∧
          c3TernaryW r = c3TernarySignV r • c3TernaryV (c3TernaryPermSig r) ∧
          c3TernaryU r = c3TernarySignW r • c3TernaryW (c3TernaryPermSig r)) ∧
    (∀ r i j, (c3TernaryU r i j = -1 ∨ c3TernaryU r i j = 0 ∨ c3TernaryU r i j = 1) ∧
              (c3TernaryV r i j = -1 ∨ c3TernaryV r i j = 0 ∨ c3TernaryV r i j = 1) ∧
              (c3TernaryW r i j = -1 ∨ c3TernaryW r i j = 0 ∨ c3TernaryW r i j = 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Finite.injective_iff_bijective.symm]; decide +kernel
  · decide +kernel
  · have hcu : ∀ (r : Fin 23) (i j : Fin 3),
        c3TernaryU r i j * c3TernaryU r i j * c3TernaryU r i j = c3TernaryU r i j := by
      intro r i j; fin_cases r <;> fin_cases i <;> fin_cases j <;> decide
    have hcv : ∀ (r : Fin 23) (i j : Fin 3),
        c3TernaryV r i j * c3TernaryV r i j * c3TernaryV r i j = c3TernaryV r i j := by
      intro r i j; fin_cases r <;> fin_cases i <;> fin_cases j <;> decide
    have hcw : ∀ (r : Fin 23) (i j : Fin 3),
        c3TernaryW r i j * c3TernaryW r i j * c3TernaryW r i j = c3TernaryW r i j := by
      intro r i j; fin_cases r <;> fin_cases i <;> fin_cases j <;> decide
    intro r i j
    exact ⟨int_ternary_of_cube_eq _ (hcu r i j), int_ternary_of_cube_eq _ (hcv r i j),
           int_ternary_of_cube_eq _ (hcw r i j)⟩

/-- The `C_3`-invariant ternary integer scheme computes `3 × 3` matrix multiplication over
every commutative ring `R` via `BrentTrace.mapRingHom (Int.castRingHom R)`. -/
theorem c3Ternary_computes {R : Type*} [CommRing R] (A B : Matrix (Fin 3) (Fin 3) R) :
    schemeMulTrace (fun t ↦ (c3TernaryU t).map (Int.castRingHom R))
      (fun t ↦ (c3TernaryV t).map (Int.castRingHom R))
      (fun t ↦ (c3TernaryW t).map (Int.castRingHom R)) A B = A * B :=
  schemeMulTrace_eq_mul_of_brentTrace (c3Ternary_brent.mapRingHom (Int.castRingHom R)) A B

/-! ### 3. Verified `k = 4` Cartan 3-form sharpness witness over `ZMod 3` -/

/-- Basis of the 7-dimensional complement `W ⊂ sl_3(𝔽_3)` of `⟨I_3⟩`:
`[E01, E02, E10, E12, E20, E21, diag(1, -1, 0)]`. -/
def psl3Basis : Fin 7 → Matrix (Fin 3) (Fin 3) (ZMod 3) := ![
  !![0, 1, 0; 0, 0, 0; 0, 0, 0],
  !![0, 0, 1; 0, 0, 0; 0, 0, 0],
  !![0, 0, 0; 1, 0, 0; 0, 0, 0],
  !![0, 0, 0; 0, 0, 1; 0, 0, 0],
  !![0, 0, 0; 0, 0, 0; 1, 0, 0],
  !![0, 0, 0; 0, 0, 0; 0, 1, 0],
  !![1, 0, 0; 0, 2, 0; 0, 0, 0]
]

/-- Cartan 3-form `ω_3(B_a, B_b, B_c) = Tr((B_a B_b - B_b B_a) B_c)` on `W`. -/
def cartanOmega3 (a b c : Fin 7) : ZMod 3 :=
  Matrix.trace ((psl3Basis a * psl3Basis b - psl3Basis b * psl3Basis a) * psl3Basis c)

/-- Exact 4-term wedge-rank witness `∑_{s=0}^3 (a_s ∧ b_s ∧ c_s)(B_i, B_j, B_l) = ω_3(B_i, B_j, B_l)`
verified across all `7^3 = 343` basis triples (including all `C(7,3) = 35` strictly ordered triples). -/
theorem cartan_k4_witness_exact :
    ∀ i j l : Fin 7,
      (∑ s : Fin 4,
        (cartanK4A s i * (cartanK4B s j * cartanK4C s l - cartanK4B s l * cartanK4C s j) -
         cartanK4A s j * (cartanK4B s i * cartanK4C s l - cartanK4B s l * cartanK4C s i) +
         cartanK4A s l * (cartanK4B s i * cartanK4C s j - cartanK4B s j * cartanK4C s i))) =
      cartanOmega3 i j l := by
  decide +kernel

end MM333NewTheorems

#print axioms MM333NewTheorems.BrentOut.mapRingHom
#print axioms MM333NewTheorems.BrentTrace.mapRingHom
#print axioms MM333NewTheorems.char3_frobenius_diagonal
#print axioms MM333NewTheorems.char3_c3_fixed_count_pos
#print axioms MM333NewTheorems.char3_c3_unique_fixed_eq_one
#print axioms MM333NewTheorems.c4c3_brent
#print axioms MM333NewTheorems.c4c3_invariant
#print axioms MM333NewTheorems.c3Ternary_brent
#print axioms MM333NewTheorems.c3Ternary_c3_invariant
#print axioms MM333NewTheorems.c3Ternary_computes
#print axioms MM333NewTheorems.cartan_k4_witness_exact
