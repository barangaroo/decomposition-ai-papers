/-
  Core-Lean 4 formal verification of the exact arithmetic and rank witnesses
  (Zero Mathlib, Zero Float, Zero sorry, Zero native_decide)

  Formally proves:
    1. Non-principality of p_2 = (2, 1 + sqrt(-5)) in Z[sqrt(-5)] (Theorem 1 obstruction core).
    2. Exact Hilbert-class-field principalization p_2 * O_H = (1 + i) in O_H = Z[i, phi].
    3. Exact rank-8 ternary Z-bilinear decompositions of Lipschitz L, Hurwitz H, and Dihedral D.
    4. Exact rank-7 Z-bilinear decomposition of Eichler Gamma_0(2).
-/

set_option linter.unusedVariables false

namespace Alg4Lean

-- ===========================================================================
-- Part 1: Z[sqrt(-5)] arithmetic and non-principality of p_2 = (2, 1+sqrt(-5))
-- ===========================================================================

structure ZSqrtM5 where
  a : Int
  b : Int
deriving DecidableEq

def z5Add (x y : ZSqrtM5) : ZSqrtM5 := ⟨x.a + y.a, x.b + y.b⟩
def z5Mul (x y : ZSqrtM5) : ZSqrtM5 := ⟨x.a * y.a - 5 * x.b * y.b, x.a * y.b + x.b * y.a⟩
def z5Norm (x : ZSqrtM5) : Int := x.a * x.a + 5 * (x.b * x.b)

theorem z5Norm_mul (x y : ZSqrtM5) : z5Norm (z5Mul x y) = z5Norm x * z5Norm y := by
  dsimp [z5Norm, z5Mul]
  grind

theorem int_sq_nonneg (a : Int) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · have hm : 0 ≤ -a := by omega
    have hsq : 0 ≤ (-a) * (-a) := Int.mul_nonneg hm hm
    have heq : a * a = (-a) * (-a) := by grind
    omega

theorem int_sq_ge_one {a : Int} (hne : a ≠ 0) : 1 ≤ a * a := by
  by_cases h : 1 ≤ a
  · exact Int.mul_le_mul h h (by omega) (by omega)
  · have hm : 1 ≤ -a := by omega
    have hsq : 1 ≤ (-a) * (-a) := Int.mul_le_mul hm hm (by omega) (by omega)
    have heq : a * a = (-a) * (-a) := by grind
    omega

theorem int_sq_ge_four {a : Int} (h : 2 ≤ a ∨ a ≤ -2) : 4 ≤ a * a := by
  rcases h with hpos | hneg
  · exact Int.mul_le_mul hpos hpos (by omega) (by omega)
  · have hm : 2 ≤ -a := by omega
    have hsq : 4 ≤ (-a) * (-a) := Int.mul_le_mul hm hm (by omega) (by omega)
    have heq : a * a = (-a) * (-a) := by grind
    omega

theorem z5Norm_nonneg (x : ZSqrtM5) : 0 ≤ z5Norm x := by
  dsimp [z5Norm]
  have h1 : 0 ≤ x.a * x.a := int_sq_nonneg x.a
  have h2 : 0 ≤ x.b * x.b := int_sq_nonneg x.b
  omega

theorem norm_eq_two_impossible (a b : Int) : a * a + 5 * (b * b) ≠ 2 := by
  intro h
  have hb0 : b = 0 := by
    by_cases hbz : b = 0
    · exact hbz
    · have hb1 : 1 ≤ b * b := int_sq_ge_one hbz
      have ha : 0 ≤ a * a := int_sq_nonneg a
      omega
  subst hb0
  have ha2 : a * a = 2 := by omega
  by_cases hbig : 2 ≤ a ∨ a ≤ -2
  · have h4 : 4 ≤ a * a := int_sq_ge_four hbig
    omega
  · have hcases : a = -1 ∨ a = 0 ∨ a = 1 := by omega
    rcases hcases with rfl | rfl | rfl <;> omega

/--
  Non-principality of the prime ideal p_2 = (2, 1 + sqrt(-5)) in Z[sqrt(-5)]:
  there is no beta in Z[sqrt(-5)] dividing both 2 and 1 + sqrt(-5) that lies in (2, 1 + sqrt(-5)).
-/
theorem p2_not_principal_in_Z_sqrt_m5 :
    ¬ ∃ (beta u1 u2 c d : ZSqrtM5),
      z5Mul beta u1 = ⟨2, 0⟩ ∧
      z5Mul beta u2 = ⟨1, 1⟩ ∧
      z5Add (z5Mul ⟨2, 0⟩ c) (z5Mul ⟨1, 1⟩ d) = beta := by
  rintro ⟨beta, u1, u2, c, d, h1, h2, hgen⟩
  have hn1 : z5Norm beta * z5Norm u1 = 4 := by
    have := congrArg z5Norm h1
    rw [z5Norm_mul] at this
    simpa [z5Norm] using this
  have hn2 : z5Norm beta * z5Norm u2 = 6 := by
    have := congrArg z5Norm h2
    rw [z5Norm_mul] at this
    simpa [z5Norm] using this
  have hnb_nn : 0 ≤ z5Norm beta := z5Norm_nonneg beta
  have hnb_pos : 0 < z5Norm beta := by
    by_cases hz : z5Norm beta = 0
    · rw [hz] at hn1; omega
    · omega
  have hdiff : z5Norm beta * (z5Norm u2 - z5Norm u1) = 2 := by grind
  have hpos_d : 1 ≤ z5Norm u2 - z5Norm u1 := by
    by_cases hle : z5Norm u2 - z5Norm u1 ≤ 0
    · have : z5Norm beta * (z5Norm u2 - z5Norm u1) ≤ 0 :=
        Int.mul_nonpos_of_nonneg_of_nonpos hnb_nn hle
      omega
    · omega
  have hnb_le2 : z5Norm beta ≤ 2 := by
    have hmul : z5Norm beta * 1 ≤ z5Norm beta * (z5Norm u2 - z5Norm u1) :=
      Int.mul_le_mul_of_nonneg_left hpos_d hnb_nn
    omega
  have hnb_ne2 : z5Norm beta ≠ 2 := norm_eq_two_impossible beta.a beta.b
  have hnb_eq1 : z5Norm beta = 1 := by omega
  have hbb0 : beta.b = 0 := by
    by_cases hbz : beta.b = 0
    · exact hbz
    · have hb1 : 1 ≤ beta.b * beta.b := int_sq_ge_one hbz
      have ha : 0 ≤ beta.a * beta.a := int_sq_nonneg beta.a
      dsimp [z5Norm] at hnb_eq1
      omega
  have hba_sq : beta.a * beta.a = 1 := by
    dsimp [z5Norm] at hnb_eq1
    rw [hbb0] at hnb_eq1
    omega
  have hba_pm1 : beta.a = 1 ∨ beta.a = -1 := by
    by_cases hbig : 2 ≤ beta.a ∨ beta.a ≤ -2
    · have h4 : 4 ≤ beta.a * beta.a := int_sq_ge_four hbig
      omega
    · have hcases : beta.a = -1 ∨ beta.a = 0 ∨ beta.a = 1 := by omega
      rcases hcases with h | h | h
      · exact Or.inr h
      · rw [h] at hba_sq; omega
      · exact Or.inl h
  have ha_eq := congrArg ZSqrtM5.a hgen
  have hb_eq := congrArg ZSqrtM5.b hgen
  dsimp [z5Add, z5Mul] at ha_eq hb_eq
  rw [hbb0] at hb_eq
  rcases hba_pm1 with h1a | hm1a <;> omega

-- ===========================================================================
-- Part 2: Hilbert Class Field O_H = Z[i, phi] Principalization of p_2
-- Basis (c0, c1, c2, c3) represents c0 + c1*i + c2*phi + c3*i*phi (phi^2 = phi + 1).
-- Here sqrt(-5) = -i + 2*i*phi = (0, -1, 0, 2).
-- ===========================================================================

structure OH where
  c0 : Int
  c1 : Int
  c2 : Int
  c3 : Int
deriving DecidableEq

def ohAdd (x y : OH) : OH :=
  ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2, x.c3 + y.c3⟩

def ohMul (x y : OH) : OH :=
  ⟨x.c0 * y.c0 - x.c1 * y.c1 + x.c2 * y.c2 - x.c3 * y.c3,
   x.c0 * y.c1 + x.c1 * y.c0 + x.c2 * y.c3 + x.c3 * y.c2,
   x.c0 * y.c2 - x.c1 * y.c3 + x.c2 * y.c0 - x.c3 * y.c1 + x.c2 * y.c2 - x.c3 * y.c3,
   x.c0 * y.c3 + x.c1 * y.c2 + x.c2 * y.c1 + x.c3 * y.c0 + x.c2 * y.c3 + x.c3 * y.c2⟩

/-- In O_H = Z[i, phi], (1+i) divides both 2 and 1+sqrt(-5), and (1+i) lies in p_2 * O_H
    via the explicit Bezout witness 2*(-1-i) + (1+sqrt(-5))*(i + phi - i*phi) = 1+i,
    establishing p_2 * O_H = (1+i) * O_H. -/
theorem hcf_p2_principal_in_OH :
    let piH : OH := ⟨1, 1, 0, 0⟩
    let sqrtM5 : OH := ⟨0, -1, 0, 2⟩
    let onePlusSqrtM5 : OH := ⟨1, -1, 0, 2⟩
    ohMul sqrtM5 sqrtM5 = ⟨-5, 0, 0, 0⟩ ∧
    ohMul piH ⟨1, -1, 0, 0⟩ = ⟨2, 0, 0, 0⟩ ∧
    ohMul piH ⟨0, -1, 1, 1⟩ = onePlusSqrtM5 ∧
    ohAdd (ohMul ⟨2, 0, 0, 0⟩ ⟨-1, -1, 0, 0⟩) (ohMul onePlusSqrtM5 ⟨0, 1, 1, -1⟩) = piH := by
  dsimp [ohAdd, ohMul]
  grind

-- ===========================================================================
-- Part 3: Exact Z-Bilinear Rank Witnesses for Rank-4 Non-Commutative Orders
--   Lipschitz L (rank 8, ternary), Hurwitz H (rank 8, ternary),
--   Dihedral D = Z[D4]/(r^2+1) (rank 8, ternary), Eichler Gamma_0(2) (rank 7).
-- ===========================================================================

structure V4 where
  x0 : Int
  x1 : Int
  x2 : Int
  x3 : Int
deriving DecidableEq

def dot4 (u x : V4) : Int := u.x0 * x.x0 + u.x1 * x.x1 + u.x2 * x.x2 + u.x3 * x.x3
def smul4 (c : Int) (w : V4) : V4 := ⟨c * w.x0, c * w.x1, c * w.x2, c * w.x3⟩
def add4 (a b : V4) : V4 := ⟨a.x0 + b.x0, a.x1 + b.x1, a.x2 + b.x2, a.x3 + b.x3⟩
def zero4 : V4 := ⟨0, 0, 0, 0⟩

def sumTerms (terms : List (V4 × V4 × V4)) (x y : V4) : V4 :=
  terms.foldl (fun acc t => add4 acc (smul4 (dot4 t.1 x * dot4 t.2.1 y) t.2.2)) zero4

def lipschitzMul (x y : V4) : V4 :=
  ⟨x.x0 * y.x0 - x.x1 * y.x1 - x.x2 * y.x2 - x.x3 * y.x3,
   x.x0 * y.x1 + x.x1 * y.x0 + x.x2 * y.x3 - x.x3 * y.x2,
   x.x0 * y.x2 - x.x1 * y.x3 + x.x2 * y.x0 + x.x3 * y.x1,
   x.x0 * y.x3 + x.x1 * y.x2 - x.x2 * y.x1 + x.x3 * y.x0⟩

def hurwitzMul (x y : V4) : V4 :=
  ⟨x.x0 * y.x0 - x.x1 * y.x1 - x.x1 * y.x2 - x.x1 * y.x3 + x.x2 * y.x1 - x.x2 * y.x2 - x.x3 * y.x2 - x.x3 * y.x3,
   x.x0 * y.x1 + x.x1 * y.x0 - x.x1 * y.x2 + x.x2 * y.x1 + x.x2 * y.x3 + x.x3 * y.x1 - x.x3 * y.x2,
   x.x0 * y.x2 - x.x1 * y.x2 - x.x1 * y.x3 + x.x2 * y.x0 + x.x2 * y.x1 + x.x2 * y.x3 + x.x3 * y.x1,
   x.x0 * y.x3 + 2 * x.x1 * y.x2 + x.x1 * y.x3 - 2 * x.x2 * y.x1 - x.x2 * y.x3 + x.x3 * y.x0 - x.x3 * y.x1 + x.x3 * y.x2 + x.x3 * y.x3⟩

def dihedralMul (x y : V4) : V4 :=
  ⟨x.x0 * y.x0 - x.x1 * y.x1 + x.x2 * y.x2 + x.x3 * y.x3,
   x.x0 * y.x1 + x.x1 * y.x0 - x.x2 * y.x3 + x.x3 * y.x2,
   x.x0 * y.x2 - x.x1 * y.x3 + x.x2 * y.x0 + x.x3 * y.x1,
   x.x0 * y.x3 + x.x1 * y.x2 - x.x2 * y.x1 + x.x3 * y.x0⟩

def gamma0Mul (x y : V4) : V4 :=
  ⟨x.x0 * y.x0 + 2 * x.x1 * y.x2,
   x.x0 * y.x1 + x.x1 * y.x3,
   x.x2 * y.x0 + x.x3 * y.x2,
   2 * x.x2 * y.x1 + x.x3 * y.x3⟩

def lipschitzTerms8 : List (V4 × V4 × V4) := [
  (⟨0, -1, -1, 0⟩, ⟨0, 1, 0, 1⟩, ⟨0, 0, 1, 1⟩),
  (⟨0, 0, -1, 0⟩, ⟨1, 1, -1, 1⟩, ⟨0, -1, -1, 0⟩),
  (⟨0, -1, 0, -1⟩, ⟨0, 1, 0, 0⟩, ⟨1, 1, -1, -1⟩),
  (⟨0, 0, 0, 1⟩, ⟨1, -1, 1, 1⟩, ⟨-1, 0, 0, 1⟩),
  (⟨1, 1, -1, 1⟩, ⟨1, 1, 0, 0⟩, ⟨0, 1, 0, 0⟩),
  (⟨-1, -1, -1, 1⟩, ⟨0, 0, 1, 1⟩, ⟨0, 0, 0, -1⟩),
  (⟨1, 0, 0, 1⟩, ⟨-1, 0, -1, 0⟩, ⟨-1, 1, 0, 0⟩),
  (⟨1, 0, 1, 0⟩, ⟨0, 0, 1, 0⟩, ⟨-1, 1, 1, -1⟩)
]

def hurwitzTerms8 : List (V4 × V4 × V4) := [
  (⟨1, 0, 1, 1⟩, ⟨1, 0, 0, 0⟩, ⟨1, 0, 1, -1⟩),
  (⟨1, 0, 0, 1⟩, ⟨1, 0, -1, 0⟩, ⟨0, 0, -1, 1⟩),
  (⟨-1, 0, 1, 0⟩, ⟨0, 1, 1, 1⟩, ⟨0, 0, 0, -1⟩),
  (⟨0, 1, 0, 1⟩, ⟨0, 1, -1, 0⟩, ⟨0, 1, 1, -1⟩),
  (⟨0, 1, -1, 0⟩, ⟨0, 1, 0, 1⟩, ⟨-1, -1, -1, 1⟩),
  (⟨0, 1, 1, 1⟩, ⟨1, 0, 1, 1⟩, ⟨-1, 0, 0, 1⟩),
  (⟨1, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩, ⟨0, 1, 0, -1⟩),
  (⟨0, 1, 0, 0⟩, ⟨1, 0, 0, 1⟩, ⟨1, 1, 0, -1⟩)
]

def dihedralTerms8 : List (V4 × V4 × V4) := [
  (⟨0, -1, 1, 0⟩, ⟨1, 0, 0, 0⟩, ⟨1, -1, 1, 1⟩),
  (⟨1, 0, 0, 1⟩, ⟨0, 0, -1, 0⟩, ⟨-1, -1, -1, 1⟩),
  (⟨1, 0, -1, 0⟩, ⟨1, 0, 0, -1⟩, ⟨1, -1, 0, 0⟩),
  (⟨1, 1, -1, 1⟩, ⟨1, 1, -1, 1⟩, ⟨1, 0, 0, 0⟩),
  (⟨0, 1, 0, 1⟩, ⟨0, -1, 1, 0⟩, ⟨0, 0, -1, 1⟩),
  (⟨1, 1, -1, 1⟩, ⟨1, 1, 0, 0⟩, ⟨-1, 0, 0, 1⟩),
  (⟨-1, 0, 0, 0⟩, ⟨1, 1, -1, -1⟩, ⟨0, -1, 0, 1⟩),
  (⟨0, 1, 0, 0⟩, ⟨1, -1, 1, -1⟩, ⟨1, 0, 1, 0⟩)
]

def gamma0Terms7 : List (V4 × V4 × V4) := [
  (⟨0, 1, 2, 0⟩, ⟨0, 1, 2, 0⟩, ⟨1, 0, 0, 1⟩),
  (⟨0, 0, 2, 1⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, 1, -2⟩),
  (⟨0, 1, 0, 0⟩, ⟨0, -1, 0, 1⟩, ⟨0, 1, 0, 1⟩),
  (⟨0, 0, 1, 0⟩, ⟨1, 0, -2, 0⟩, ⟨2, 0, 1, 0⟩),
  (⟨1, 1, 0, 0⟩, ⟨0, 1, 0, 0⟩, ⟨-1, 1, 0, 0⟩),
  (⟨0, -1, 0, 1⟩, ⟨0, 0, 2, 1⟩, ⟨0, 0, 0, 1⟩),
  (⟨1, 0, -2, 0⟩, ⟨1, 1, 0, 0⟩, ⟨1, 0, 0, 0⟩)
]

theorem lipschitz_Z_rank_le_8 (x y : V4) :
    lipschitzTerms8.length = 8 ∧ sumTerms lipschitzTerms8 x y = lipschitzMul x y := by
  refine ⟨rfl, ?_⟩
  cases x; cases y
  dsimp [sumTerms, lipschitzTerms8, lipschitzMul, dot4, smul4, add4, zero4]
  congr 1 <;> grind

theorem hurwitz_Z_rank_le_8 (x y : V4) :
    hurwitzTerms8.length = 8 ∧ sumTerms hurwitzTerms8 x y = hurwitzMul x y := by
  refine ⟨rfl, ?_⟩
  cases x; cases y
  dsimp [sumTerms, hurwitzTerms8, hurwitzMul, dot4, smul4, add4, zero4]
  congr 1 <;> grind

theorem dihedral_Z_rank_le_8 (x y : V4) :
    dihedralTerms8.length = 8 ∧ sumTerms dihedralTerms8 x y = dihedralMul x y := by
  refine ⟨rfl, ?_⟩
  cases x; cases y
  dsimp [sumTerms, dihedralTerms8, dihedralMul, dot4, smul4, add4, zero4]
  congr 1 <;> grind

theorem eichler_gamma0_2_Z_rank_le_7 (x y : V4) :
    gamma0Terms7.length = 7 ∧ sumTerms gamma0Terms7 x y = gamma0Mul x y := by
  refine ⟨rfl, ?_⟩
  cases x; cases y
  dsimp [sumTerms, gamma0Terms7, gamma0Mul, dot4, smul4, add4, zero4]
  congr 1 <;> grind

end Alg4Lean
