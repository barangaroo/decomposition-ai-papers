import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Max
import Solution.Basic
import Solution.JohnNd

open Set Metric Finset

namespace Hadwiger4D
namespace Icosahedral

/-! ### Exact `ℤ[φ]` reflection verification (computable, pure-kernel `by decide`) -/

/-- Element `a + b * φ ∈ ℤ[φ]`, where `φ = (1 + √5) / 2` satisfies `φ² = φ + 1`. -/
abbrev ZPhi := Int × Int

@[inline] def zAdd (x y : ZPhi) : ZPhi := (x.1 + y.1, x.2 + y.2)
@[inline] def zNeg (x : ZPhi) : ZPhi := (-x.1, -x.2)
@[inline] def zMul (x y : ZPhi) : ZPhi :=
  (x.1 * y.1 + x.2 * y.2, x.1 * y.2 + x.2 * y.1 + x.2 * y.2)

/-- 3-vector over `ℤ[φ]`. -/
abbrev ZVec3 := ZPhi × ZPhi × ZPhi

/-- 3×3 matrix over `ℤ[φ]` representing `2 * M` (so `M v = (2 M v) / 2`). -/
abbrev ZMat3 := ZVec3 × ZVec3 × ZVec3

@[inline] def zDot (u v : ZVec3) : ZPhi :=
  zAdd (zAdd (zMul u.1 v.1) (zMul u.2.1 v.2.1)) (zMul u.2.2 v.2.2)

@[inline] def zDiv2 (x : ZPhi) : ZPhi := (x.1 / 2, x.2 / 2)

@[inline] def zEven (x : ZPhi) : Bool := decide (x.1 % 2 = 0 ∧ x.2 % 2 = 0)

def zApplyHalf (M : ZMat3) (v : ZVec3) : ZVec3 :=
  (zDiv2 (zDot M.1 v), zDiv2 (zDot M.2.1 v), zDiv2 (zDot M.2.2 v))

def zApplyEven (M : ZMat3) (v : ZVec3) : Bool :=
  zEven (zDot M.1 v) && zEven (zDot M.2.1 v) && zEven (zDot M.2.2 v)

def zZ : ZPhi := (0, 0)
def zU : ZPhi := (1, 0)
def zN : ZPhi := (-1, 0)
def zP : ZPhi := (0, 1)
def zNP : ZPhi := (0, -1)
def zPI : ZPhi := (-1, 1)
def zNPI : ZPhi := (1, -1)

/-- The 12 icosahedral raw vertices `σ(0, ±1, ±φ)` over `ℤ[φ]`. -/
def vIcoZ : Fin 12 → ZVec3
  | ⟨0, _⟩  => (zZ, zU, zP)
  | ⟨1, _⟩  => (zZ, zU, zNP)
  | ⟨2, _⟩  => (zZ, zN, zP)
  | ⟨3, _⟩  => (zZ, zN, zNP)
  | ⟨4, _⟩  => (zP, zZ, zU)
  | ⟨5, _⟩  => (zNP, zZ, zU)
  | ⟨6, _⟩  => (zP, zZ, zN)
  | ⟨7, _⟩  => (zNP, zZ, zN)
  | ⟨8, _⟩  => (zU, zP, zZ)
  | ⟨9, _⟩  => (zU, zNP, zZ)
  | ⟨10, _⟩ => (zN, zP, zZ)
  | ⟨11, _⟩ => (zN, zNP, zZ)

/-- The 10 positive-half dodecahedral raw vertices over `ℤ[φ]` (`±vDodecHalfZ` = all 20). -/
def vDodecHalfZ : Fin 10 → ZVec3
  | ⟨0, _⟩ => (zU, zU, zU)
  | ⟨1, _⟩ => (zU, zU, zN)
  | ⟨2, _⟩ => (zU, zN, zU)
  | ⟨3, _⟩ => (zU, zN, zN)
  | ⟨4, _⟩ => (zZ, zP, zPI)
  | ⟨5, _⟩ => (zZ, zP, zNPI)
  | ⟨6, _⟩ => (zPI, zZ, zP)
  | ⟨7, _⟩ => (zNPI, zZ, zP)
  | ⟨8, _⟩ => (zP, zPI, zZ)
  | ⟨9, _⟩ => (zP, zNPI, zZ)

def zVecNeg (v : ZVec3) : ZVec3 := (zNeg v.1, zNeg v.2.1, zNeg v.2.2)

/-- All 20 dodecahedral raw vertices over `ℤ[φ]`. -/
def vDodecZ (i : Fin 20) : ZVec3 :=
  if h : i.val < 10 then vDodecHalfZ ⟨i.val, h⟩ else zVecNeg (vDodecHalfZ ⟨i.val - 10, by omega⟩)

/-- Exact `2 * M_k` matrices in `ℤ[φ]` for the 3 generating reflections across `e_y⊥`, `e_z⊥`, `n_3⊥`. -/
def M1Z : ZMat3 :=
  ((zU, zNPI, zP), (zNPI, zP, zU), (zP, zU, zNPI))

def M2Z : ZMat3 :=
  ((zNPI, zP, zN), (zP, zU, zPI), (zN, zPI, zP))

def M3Z : ZMat3 :=
  ((zP, zU, zNPI), (zU, zNPI, zP), (zNPI, zP, zU))

def checkMatPreservesIco (M : ZMat3) : Bool :=
  (List.finRange 12).all fun i ↦
    zApplyEven M (vIcoZ i) &&
    (List.finRange 12).any fun j ↦ decide (zApplyHalf M (vIcoZ i) = vIcoZ j)

def checkMatPreservesDodec (M : ZMat3) : Bool :=
  (List.finRange 20).all fun i ↦
    zApplyEven M (vDodecZ i) &&
    (List.finRange 20).any fun j ↦ decide (zApplyHalf M (vDodecZ i) = vDodecZ j)

def checkIcoNormSq : Bool :=
  (List.finRange 12).all fun i ↦ decide (zDot (vIcoZ i) (vIcoZ i) = (2, 1))

def checkDodecNormSq : Bool :=
  (List.finRange 20).all fun i ↦ decide (zDot (vDodecZ i) (vDodecZ i) = (3, 0))

def checkIcoInj : Bool :=
  (List.finRange 12).all fun i ↦ (List.finRange 12).all fun j ↦
    decide (vIcoZ i = vIcoZ j → i = j)

def checkDodecInj : Bool :=
  (List.finRange 20).all fun i ↦ (List.finRange 20).all fun j ↦
    decide (vDodecZ i = vDodecZ j → i = j)

lemma M1_preserves_ico : checkMatPreservesIco M1Z = true := by decide
lemma M2_preserves_ico : checkMatPreservesIco M2Z = true := by decide
lemma M3_preserves_ico : checkMatPreservesIco M3Z = true := by decide
lemma M1_preserves_dodec : checkMatPreservesDodec M1Z = true := by decide
lemma M2_preserves_dodec : checkMatPreservesDodec M2Z = true := by decide
lemma M3_preserves_dodec : checkMatPreservesDodec M3Z = true := by decide
lemma ico_norm_sq_z : checkIcoNormSq = true := by decide
lemma dodec_norm_sq_z : checkDodecNormSq = true := by decide
lemma ico_inj_z : checkIcoInj = true := by decide
lemma dodec_inj_z : checkDodecInj = true := by decide

/-- Elementary infinite-descent proof that `√5` is irrational: `m² = 5 n² → n = 0`. -/
private lemma sq_eq_five_mul_sq_zero : ∀ n m : ℕ, m * m = 5 * (n * n) → n = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro m h
    by_cases hn0 : n = 0
    · exact hn0
    · have hm5 : m % 5 = 0 := by
        have hlt : m % 5 < 5 := Nat.mod_lt m (by omega)
        have hmod : (m * m) % 5 = 0 := by rw [h]; omega
        rw [Nat.mul_mod] at hmod
        interval_cases (m % 5) <;> simp_all
      let k : ℕ := m / 5
      have hmk : m = 5 * k := by omega
      have h' : n * n = 5 * (k * k) := by
        have h1 : 5 * (5 * (k * k)) = 5 * (n * n) := by
          calc 5 * (5 * (k * k)) = (5 * k) * (5 * k) := by ring
            _ = m * m := by rw [← hmk]
            _ = 5 * (n * n) := h
        omega
      have hn5 : n % 5 = 0 := by
        have hlt : n % 5 < 5 := Nat.mod_lt n (by omega)
        have hmod : (n * n) % 5 = 0 := by rw [h']; omega
        rw [Nat.mul_mod] at hmod
        interval_cases (n % 5) <;> simp_all
      let j : ℕ := n / 5
      have hnj : n = 5 * j := by omega
      have hj_lt : j < n := by omega
      have hj_eq : k * k = 5 * (j * j) := by
        have h1 : 5 * (5 * (j * j)) = 5 * (k * k) := by
          calc 5 * (5 * (j * j)) = (5 * j) * (5 * j) := by ring
            _ = n * n := by rw [← hnj]
            _ = 5 * (k * k) := h'
        omega
      have hj0 : j = 0 := ih j hj_lt k hj_eq
      omega

noncomputable section

abbrev R3 := Rn 3
abbrev R4 := Rn 4

/-- Explicit 3-vector constructor with direct `@[simp]` coordinate lemmas. -/
def mkR3 (a b c : ℝ) : R3 :=
  ofCoords (fun i : Fin 3 ↦ match i with | ⟨0, _⟩ => a | ⟨1, _⟩ => b | ⟨2, _⟩ => c)

@[simp] lemma mkR3_0 (a b c : ℝ) : mkR3 a b c 0 = a := rfl
@[simp] lemma mkR3_1 (a b c : ℝ) : mkR3 a b c 1 = b := rfl
@[simp] lemma mkR3_2 (a b c : ℝ) : mkR3 a b c 2 = c := rfl

/-- Explicit 4-vector constructor `(x₀, v₁, v₂, v₃)` with direct `@[simp]` coordinate lemmas. -/
def mkR4 (x₀ : ℝ) (v : R3) : R4 :=
  ofCoords (fun i : Fin 4 ↦
    match i with | ⟨0, _⟩ => x₀ | ⟨1, _⟩ => v 0 | ⟨2, _⟩ => v 1 | ⟨3, _⟩ => v 2)

@[simp] lemma mkR4_0 (x₀ : ℝ) (v : R3) : mkR4 x₀ v 0 = x₀ := rfl
@[simp] lemma mkR4_1 (x₀ : ℝ) (v : R3) : mkR4 x₀ v 1 = v 0 := rfl
@[simp] lemma mkR4_2 (x₀ : ℝ) (v : R3) : mkR4 x₀ v 2 = v 1 := rfl
@[simp] lemma mkR4_3 (x₀ : ℝ) (v : R3) : mkR4 x₀ v 3 = v 2 := rfl

lemma norm_sq_mkR4 (x₀ : ℝ) (v : R3) : ‖mkR4 x₀ v‖ ^ 2 = x₀ ^ 2 + ‖v‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    inner_eq_sum, inner_eq_sum, Fin.sum_univ_four, Fin.sum_univ_three]
  simp only [mkR4_0, mkR4_1, mkR4_2, mkR4_3]; ring

lemma inner_mkR4 (x₀ y₀ : ℝ) (u v : R3) :
    inner ℝ (mkR4 x₀ u) (mkR4 y₀ v) = x₀ * y₀ + inner ℝ u v := by
  rw [inner_eq_sum, inner_eq_sum, Fin.sum_univ_four, Fin.sum_univ_three]
  simp only [mkR4_0, mkR4_1, mkR4_2, mkR4_3]; ring

lemma mkR4_add (x₀ y₀ : ℝ) (u v : R3) :
    mkR4 x₀ u + mkR4 y₀ v = mkR4 (x₀ + y₀) (u + v) := by
  ext i; fin_cases i <;> rfl

lemma mkR4_sub (x₀ y₀ : ℝ) (u v : R3) :
    mkR4 x₀ u - mkR4 y₀ v = mkR4 (x₀ - y₀) (u - v) := by
  ext i; fin_cases i <;> rfl

lemma mkR4_smul (c x₀ : ℝ) (v : R3) :
    c • mkR4 x₀ v = mkR4 (c * x₀) (c • v) := by
  ext i; fin_cases i <;> rfl

lemma mkR4_neg (x₀ : ℝ) (v : R3) :
    -(mkR4 x₀ v) = mkR4 (-x₀) (-v) := by
  ext i; fin_cases i <;> rfl

/-- Extract the last 3 coordinates of `x : R4` as a vector in `R3`. -/
def tailR3 (x : R4) : R3 := mkR3 (x 1) (x 2) (x 3)

lemma mkR4_tailR3 (x : R4) : mkR4 (x 0) (tailR3 x) = x := by
  ext i; fin_cases i <;> rfl

/-- The golden ratio `φ = (1 + √5) / 2`. -/
def phi : ℝ := (1 + Real.sqrt 5) / 2

lemma sqrt5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)

lemma phi_sq : phi ^ 2 = phi + 1 := by
  dsimp only [phi]
  linear_combination sqrt5_sq / 4

lemma phi_pos : 0 < phi := by
  dsimp only [phi]
  have : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  linarith

lemma phi_lo : (161803 : ℝ) / 100000 ≤ phi := by
  dsimp only [phi]
  have h : (223606 : ℝ) / 100000 ≤ Real.sqrt 5 := by
    have hsq : ((223606 : ℝ) / 100000) ^ 2 ≤ Real.sqrt 5 ^ 2 := by
      rw [sqrt5_sq]; norm_num
    nlinarith [Real.sqrt_nonneg 5]
  linarith

lemma phi_hi : phi ≤ (161804 : ℝ) / 100000 := by
  dsimp only [phi]
  have h : Real.sqrt 5 ≤ (223608 : ℝ) / 100000 := by
    have hsq : Real.sqrt 5 ^ 2 ≤ ((223608 : ℝ) / 100000) ^ 2 := by
      rw [sqrt5_sq]; norm_num
    nlinarith [Real.sqrt_nonneg 5]
  linarith

/-- Embedding `ℤ[φ] → ℝ`. -/
def zVal (x : ZPhi) : ℝ := (x.1 : ℝ) + (x.2 : ℝ) * phi

lemma zVal_add (x y : ZPhi) : zVal (zAdd x y) = zVal x + zVal y := by
  simp only [zVal, zAdd, Int.cast_add]; ring

lemma zVal_neg (x : ZPhi) : zVal (zNeg x) = -zVal x := by
  simp only [zVal, zNeg, Int.cast_neg]; ring

lemma zVal_mul (x y : ZPhi) : zVal (zMul x y) = zVal x * zVal y := by
  simp only [zVal, zMul, Int.cast_add, Int.cast_mul]
  linear_combination -(x.2 : ℝ) * (y.2 : ℝ) * phi_sq

lemma zVal_div2 {x : ZPhi} (he : zEven x = true) : zVal (zDiv2 x) = zVal x / 2 := by
  simp only [zEven, decide_eq_true_eq] at he
  have h1 : (2 : ℤ) * (x.1 / 2) = x.1 := by omega
  have h2 : (2 : ℤ) * (x.2 / 2) = x.2 := by omega
  have h1r : (2 : ℝ) * ((x.1 / 2 : ℤ) : ℝ) = (x.1 : ℝ) := by exact_mod_cast h1
  have h2r : (2 : ℝ) * ((x.2 / 2 : ℤ) : ℝ) = (x.2 : ℝ) := by exact_mod_cast h2
  simp only [zVal, zDiv2]
  linear_combination (h1r + phi * h2r) / 2

lemma zVal_injective : Function.Injective zVal := by
  intro x y h
  let a : ℤ := x.1 - y.1
  let b : ℤ := x.2 - y.2
  have hlin : ((2 * a + b : ℤ) : ℝ) + (b : ℝ) * Real.sqrt 5 = 0 := by
    simp only [a, b, zVal, phi] at h ⊢
    push_cast; linarith
  have hsq_real : ((2 * a + b : ℤ) : ℝ) ^ 2 = 5 * ((b : ℤ) : ℝ) ^ 2 := by
    have h1 : ((2 * a + b : ℤ) : ℝ) = -((b : ℝ) * Real.sqrt 5) := by linarith
    rw [h1, neg_sq, mul_pow, sqrt5_sq]; ring
  have hsq_int : (2 * a + b) ^ 2 = 5 * b ^ 2 := by exact_mod_cast hsq_real
  have hnat_sq : ∀ k : ℤ, ((k.natAbs : ℤ) * (k.natAbs : ℤ)) = k ^ 2 := fun k ↦ by
    rcases Int.natAbs_eq k with hk | hk
    · rw [← hk, sq]
    · have : (k.natAbs : ℤ) = -k := by omega
      rw [this]; ring
  have hsq_nat : (2 * a + b).natAbs * (2 * a + b).natAbs = 5 * (b.natAbs * b.natAbs) := by
    have h1 : ((2 * a + b).natAbs : ℤ) * (2 * a + b).natAbs =
        (5 : ℤ) * (b.natAbs * b.natAbs) := by
      rw [hnat_sq, hnat_sq]; exact hsq_int
    exact_mod_cast h1
  have hb0 : b.natAbs = 0 := sq_eq_five_mul_sq_zero b.natAbs (2 * a + b).natAbs hsq_nat
  have hb : b = 0 := Int.natAbs_eq_zero.mp hb0
  have ha : a = 0 := by
    rw [hb] at hsq_int; nlinarith
  exact Prod.ext (sub_eq_zero.mp ha) (sub_eq_zero.mp hb)

/-- Embedding `ZVec3 → R3`. -/
def zVec3 (v : ZVec3) : R3 := mkR3 (zVal v.1) (zVal v.2.1) (zVal v.2.2)

lemma zVec3_injective : Function.Injective zVec3 := by
  intro u v h
  have h0 : zVal u.1 = zVal v.1 := congrArg (fun w : R3 ↦ w 0) h
  have h1 : zVal u.2.1 = zVal v.2.1 := congrArg (fun w : R3 ↦ w 1) h
  have h2 : zVal u.2.2 = zVal v.2.2 := congrArg (fun w : R3 ↦ w 2) h
  exact Prod.ext (zVal_injective h0) (Prod.ext (zVal_injective h1) (zVal_injective h2))

lemma inner_zVec3 (u v : ZVec3) : inner ℝ (zVec3 u) (zVec3 v) = zVal (zDot u v) := by
  rw [inner_eq_sum, Fin.sum_univ_three]
  simp only [zVec3, mkR3_0, mkR3_1, mkR3_2, zDot, zVal_add, zVal_mul]

/-- The 12 raw icosahedral vectors in `R3` (squared norm `φ + 2`). -/
def vIcoRaw (i : Fin 12) : R3 := zVec3 (vIcoZ i)

/-- The 20 raw dodecahedral vectors in `R3` (squared norm `3`). -/
def vDodecRaw (i : Fin 20) : R3 := zVec3 (vDodecZ i)

lemma vIcoRaw_norm_sq (i : Fin 12) : ‖vIcoRaw i‖ ^ 2 = phi + 2 := by
  rw [← real_inner_self_eq_norm_sq, vIcoRaw, inner_zVec3]
  have h := List.all_eq_true.mp ico_norm_sq_z i (List.mem_finRange i)
  rw [decide_eq_true_eq] at h
  rw [h]; simp only [zVal, Int.cast_ofNat, Int.cast_one]; ring

lemma vDodecRaw_norm_sq (i : Fin 20) : ‖vDodecRaw i‖ ^ 2 = 3 := by
  rw [← real_inner_self_eq_norm_sq, vDodecRaw, inner_zVec3]
  have h := List.all_eq_true.mp dodec_norm_sq_z i (List.mem_finRange i)
  rw [decide_eq_true_eq] at h
  rw [h]; simp only [zVal, Int.cast_ofNat, Int.cast_zero]; ring

lemma vIcoRaw_injective : Function.Injective vIcoRaw := by
  intro i j h
  have hz : vIcoZ i = vIcoZ j := zVec3_injective h
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp ico_inj_z i (List.mem_finRange i)) j
    (List.mem_finRange j)
  exact (decide_eq_true_eq.mp h1) hz

lemma vDodecRaw_injective : Function.Injective vDodecRaw := by
  intro i j h
  have hz : vDodecZ i = vDodecZ j := zVec3_injective h
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp dodec_inj_z i (List.mem_finRange i)) j
    (List.mem_finRange j)
  exact (decide_eq_true_eq.mp h1) hz

/-- Exact Pythagorean constants `c₀ = 161/289`, `s₀ = 240/289`. -/
def c0 : ℝ := 161 / 289
def s0 : ℝ := 240 / 289

lemma c0_sq_add_s0_sq : c0 ^ 2 + s0 ^ 2 = 1 := by dsimp only [c0, s0]; norm_num

/-- The 23 opposite-pair representative unit directions in `ℝ⁴` (`±U23 = U₄₆`). -/
def U23 (i : Fin 23) : R4 :=
  if h0 : i.val = 0 then
    mkR4 1 0
  else if h1 : i.val < 13 then
    mkR4 c0 ((s0 / Real.sqrt (phi + 2)) • vIcoRaw ⟨i.val - 1, by omega⟩)
  else
    mkR4 0 ((1 / Real.sqrt 3) • zVec3 (vDodecHalfZ ⟨i.val - 13, by omega⟩))

lemma U23_ne_zero (i : Fin 23) : U23 i ≠ 0 := by
  intro hzero
  have hsq : ‖U23 i‖ ^ 2 = 1 := by
    dsimp only [U23]
    split_ifs with h0 h1
    · rw [norm_sq_mkR4, norm_zero]; norm_num
    · rw [norm_sq_mkR4, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, vIcoRaw_norm_sq]
      have hp2 : 0 < phi + 2 := by linarith [phi_pos]
      rw [div_pow, Real.sq_sqrt hp2.le]
      field_simp [hp2.ne']; exact c0_sq_add_s0_sq
    · rw [norm_sq_mkR4, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      have hidx : zVec3 (vDodecHalfZ ⟨i.val - 13, by omega⟩) =
          vDodecRaw ⟨i.val - 13, by omega⟩ := by
        simp only [vDodecRaw, vDodecZ, show i.val - 13 < 10 by omega, ↓reduceDIte]
      rw [hidx, vDodecRaw_norm_sq, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      norm_num
  rw [hzero, norm_zero] at hsq
  norm_num at hsq

lemma mem_U23_ico (j : Fin 12) :
    ∃ i : Fin 23, U23 i = mkR4 c0 ((s0 / Real.sqrt (phi + 2)) • vIcoRaw j) := by
  refine ⟨⟨j.val + 1, by omega⟩, ?_⟩
  dsimp only [U23]
  have h0 : ¬ (j.val + 1 = 0) := by omega
  have h1 : j.val + 1 < 13 := by omega
  simp only [h0, ↓reduceDIte, h1]
  have hj : (⟨j.val + 1 - 1, by omega⟩ : Fin 12) = j := Fin.ext (by dsimp only; omega)
  rw [hj]

lemma mem_U23_dodec (j : Fin 20) :
    ∃ i : Fin 23,
      mkR4 0 ((1 / Real.sqrt 3) • vDodecRaw j) = U23 i ∨
      mkR4 0 ((1 / Real.sqrt 3) • vDodecRaw j) = -U23 i := by
  by_cases hj : j.val < 10
  · refine ⟨⟨j.val + 13, by omega⟩, Or.inl ?_⟩
    dsimp only [U23]
    have h0 : ¬ (j.val + 13 = 0) := by omega
    have h1 : ¬ (j.val + 13 < 13) := by omega
    simp only [h0, h1, ↓reduceDIte, vDodecRaw, vDodecZ, hj]
    have hk : (⟨j.val + 13 - 13, by omega⟩ : Fin 10) = ⟨j.val, hj⟩ := Fin.ext (by dsimp only; omega)
    rw [hk]
  · refine ⟨⟨j.val - 10 + 13, by omega⟩, Or.inr ?_⟩
    dsimp only [U23]
    have h0 : ¬ (j.val - 10 + 13 = 0) := by omega
    have h1 : ¬ (j.val - 10 + 13 < 13) := by omega
    simp only [h0, h1, ↓reduceDIte, vDodecRaw, vDodecZ, hj]
    have hk : (⟨j.val - 10 + 13 - 13, by omega⟩ : Fin 10) = ⟨j.val - 10, by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    rw [hk, mkR4_neg, neg_zero, ← smul_neg]
    congr 2
    ext k; fin_cases k <;> simp [zVec3, zVecNeg, zVal_neg]

/-! ### Orthonormal basis `(ex, ey, ez)` and wall normal `n3` of `Δ_{I_h}` -/

def ex : R3 := mkR3 ((phi - 1) / 2) (phi / 2) (1 / 2)
def ey : R3 := mkR3 (-1 / 2) ((1 - phi) / 2) (phi / 2)
def ez : R3 := mkR3 (phi / 2) (-1 / 2) ((phi - 1) / 2)
def n3 : R3 := mkR3 (-1) (phi + 1) (-phi)

lemma ex_norm : ‖ex‖ = 1 := by
  have hsq : ‖ex‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_eq_sum, Fin.sum_univ_three]
    simp only [ex, mkR3_0, mkR3_1, mkR3_2]; linear_combination phi_sq / 2
  nlinarith [norm_nonneg ex]

lemma ey_norm : ‖ey‖ = 1 := by
  have hsq : ‖ey‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_eq_sum, Fin.sum_univ_three]
    simp only [ey, mkR3_0, mkR3_1, mkR3_2]; linear_combination phi_sq / 2
  nlinarith [norm_nonneg ey]

lemma ez_norm : ‖ez‖ = 1 := by
  have hsq : ‖ez‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_eq_sum, Fin.sum_univ_three]
    simp only [ez, mkR3_0, mkR3_1, mkR3_2]; linear_combination phi_sq / 2
  nlinarith [norm_nonneg ez]

lemma inner_ex_ey : inner ℝ ex ey = 0 := by
  rw [inner_eq_sum, Fin.sum_univ_three]
  simp only [ex, ey, mkR3_0, mkR3_1, mkR3_2]; linear_combination -phi_sq / 4

lemma inner_ex_ez : inner ℝ ex ez = 0 := by
  rw [inner_eq_sum, Fin.sum_univ_three]
  simp only [ex, ez, mkR3_0, mkR3_1, mkR3_2]; linear_combination phi_sq / 4

lemma inner_ey_ez : inner ℝ ey ez = 0 := by
  rw [inner_eq_sum, Fin.sum_univ_three]
  simp only [ey, ez, mkR3_0, mkR3_1, mkR3_2]; linear_combination phi_sq / 4

lemma inner_ey_ex : inner ℝ ey ex = 0 := by rw [real_inner_comm]; exact inner_ex_ey
lemma inner_ez_ex : inner ℝ ez ex = 0 := by rw [real_inner_comm]; exact inner_ex_ez
lemma inner_ez_ey : inner ℝ ez ey = 0 := by rw [real_inner_comm]; exact inner_ey_ez

lemma n3_eq : n3 = ex - phi • ey - (phi + 1) • ez := by
  ext i; fin_cases i
  · change (-1 : ℝ) = (phi - 1) / 2 - phi * (-1 / 2) - (phi + 1) * (phi / 2)
    linear_combination phi_sq / 2
  · change phi + 1 = phi / 2 - phi * ((1 - phi) / 2) - (phi + 1) * (-1 / 2)
    linear_combination -phi_sq / 2
  · change -phi = 1 / 2 - phi * (phi / 2) - (phi + 1) * ((phi - 1) / 2)
    linear_combination phi_sq

lemma n3_norm_sq : ‖n3‖ ^ 2 = 4 * phi ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_sum, Fin.sum_univ_three]
  simp only [n3, mkR3_0, mkR3_1, mkR3_2]; linear_combination -2 * phi_sq

lemma n3_ne_zero : n3 ≠ 0 := by
  intro h0; have := n3_norm_sq; rw [h0, norm_zero] at this; nlinarith [phi_pos]

lemma ey_ne_zero : ey ≠ 0 := by
  intro h0; have := ey_norm; rw [h0, norm_zero] at this; norm_num at this

lemma ez_ne_zero : ez ≠ 0 := by
  intro h0; have := ez_norm; rw [h0, norm_zero] at this; norm_num at this

/-- Canonical vertices `v̂_5` and `v̂_3` in `R3`. -/
def v5Hat : R3 := (1 / Real.sqrt (phi + 2)) • vIcoRaw 0
def v3Hat : R3 := (1 / Real.sqrt 3) • vDodecRaw 0

lemma v5Raw_eq : vIcoRaw 0 = phi • ex + ey := by
  ext i; fin_cases i
  · change ((0 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * phi = phi * ((phi - 1) / 2) + -1 / 2
    push_cast; linear_combination -phi_sq / 2
  · change ((1 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * phi = phi * (phi / 2) + (1 - phi) / 2
    push_cast; linear_combination -phi_sq / 2
  · change ((0 : ℤ) : ℝ) + ((1 : ℤ) : ℝ) * phi = phi * (1 / 2) + phi / 2
    push_cast; ring

lemma v3Raw_eq : vDodecRaw 0 = phi • ex + (phi - 1) • ez := by
  ext i; fin_cases i
  · change ((1 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * phi = phi * ((phi - 1) / 2) + (phi - 1) * (phi / 2)
    push_cast; linear_combination -phi_sq
  · change ((1 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * phi = phi * (phi / 2) + (phi - 1) * (-1 / 2)
    push_cast; linear_combination -phi_sq / 2
  · change ((1 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * phi = phi * (1 / 2) + (phi - 1) * ((phi - 1) / 2)
    push_cast; linear_combination -phi_sq / 2

lemma v5Hat_norm : ‖v5Hat‖ = 1 := by
  dsimp only [v5Hat]
  have hp2 : 0 < phi + 2 := by linarith [phi_pos]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos one_pos (Real.sqrt_pos.mpr hp2))]
  have hn : ‖vIcoRaw 0‖ = Real.sqrt (phi + 2) := by
    have hsq : ‖vIcoRaw 0‖ ^ 2 = Real.sqrt (phi + 2) ^ 2 := by
      rw [vIcoRaw_norm_sq 0, Real.sq_sqrt hp2.le]
    nlinarith [norm_nonneg (vIcoRaw 0), Real.sqrt_nonneg (phi + 2)]
  rw [hn, one_div_mul_cancel (Real.sqrt_pos.mpr hp2).ne']

lemma v3Hat_norm : ‖v3Hat‖ = 1 := by
  dsimp only [v3Hat]
  have h3 : (0 : ℝ) < 3 := by norm_num
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos one_pos (Real.sqrt_pos.mpr h3))]
  have hn : ‖vDodecRaw 0‖ = Real.sqrt 3 := by
    have hsq : ‖vDodecRaw 0‖ ^ 2 = Real.sqrt 3 ^ 2 := by
      rw [vDodecRaw_norm_sq 0, Real.sq_sqrt h3.le]
    nlinarith [norm_nonneg (vDodecRaw 0), Real.sqrt_nonneg 3]
  rw [hn, one_div_mul_cancel (Real.sqrt_pos.mpr h3).ne']

/-- Expansion of any `u : R3` in the orthonormal basis `(ex, ey, ez)`. -/
lemma basis_expand (u : R3) :
    u = (inner ℝ ex u) • ex + (inner ℝ ey u) • ey + (inner ℝ ez u) • ez := by
  have h00 : ex 0 * ex 0 + ey 0 * ey 0 + ez 0 * ez 0 = 1 := by
    simp only [ex, ey, ez, mkR3_0]; linear_combination phi_sq / 2
  have h11 : ex 1 * ex 1 + ey 1 * ey 1 + ez 1 * ez 1 = 1 := by
    simp only [ex, ey, ez, mkR3_1]; linear_combination phi_sq / 2
  have h22 : ex 2 * ex 2 + ey 2 * ey 2 + ez 2 * ez 2 = 1 := by
    simp only [ex, ey, ez, mkR3_2]; linear_combination phi_sq / 2
  have h01 : ex 0 * ex 1 + ey 0 * ey 1 + ez 0 * ez 1 = 0 := by
    simp only [ex, ey, ez, mkR3_0, mkR3_1]; linear_combination phi_sq / 4
  have h02 : ex 0 * ex 2 + ey 0 * ey 2 + ez 0 * ez 2 = 0 := by
    simp only [ex, ey, ez, mkR3_0, mkR3_2]; linear_combination phi_sq / 4
  have h12 : ex 1 * ex 2 + ey 1 * ey 2 + ez 1 * ez 2 = 0 := by
    simp only [ex, ey, ez, mkR3_1, mkR3_2]; linear_combination -phi_sq / 4
  ext i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, inner_eq_sum, Fin.sum_univ_three]
  fin_cases i
  · change u 0 = (ex 0 * u 0 + ex 1 * u 1 + ex 2 * u 2) * ex 0 +
      (ey 0 * u 0 + ey 1 * u 1 + ey 2 * u 2) * ey 0 +
      (ez 0 * u 0 + ez 1 * u 1 + ez 2 * u 2) * ez 0
    linear_combination -u 0 * h00 - u 1 * h01 - u 2 * h02
  · change u 1 = (ex 0 * u 0 + ex 1 * u 1 + ex 2 * u 2) * ex 1 +
      (ey 0 * u 0 + ey 1 * u 1 + ey 2 * u 2) * ey 1 +
      (ez 0 * u 0 + ez 1 * u 1 + ez 2 * u 2) * ez 1
    linear_combination -u 0 * h01 - u 1 * h11 - u 2 * h12
  · change u 2 = (ex 0 * u 0 + ex 1 * u 1 + ex 2 * u 2) * ex 2 +
      (ey 0 * u 0 + ey 1 * u 1 + ey 2 * u 2) * ey 2 +
      (ez 0 * u 0 + ez 1 * u 1 + ez 2 * u 2) * ez 2
    linear_combination -u 0 * h02 - u 1 * h12 - u 2 * h22

lemma norm_sq_basis (x y z : ℝ) :
    ‖x • ex + y • ey + z • ez‖ ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, real_inner_self_eq_norm_sq, ex_norm, ey_norm, ez_norm,
    inner_ex_ey, inner_ex_ez, inner_ey_ez, inner_ey_ex, inner_ez_ex, inner_ez_ey]
  ring

/-! ### The 3 Coxeter reflections and the finite icosahedral group `I_h` -/

def reflEy : R3 ≃ₗᵢ[ℝ] R3 := JohnNd.householder ey ey_ne_zero
def reflEz : R3 ≃ₗᵢ[ℝ] R3 := JohnNd.householder ez ez_ne_zero
def reflN3 : R3 ≃ₗᵢ[ℝ] R3 := JohnNd.householder n3 n3_ne_zero

private lemma reflEy_zVec3 (v : ZVec3) (he : zApplyEven M1Z v = true) :
    reflEy (zVec3 v) = zVec3 (zApplyHalf M1Z v) := by
  simp only [zApplyEven, Bool.and_eq_true] at he
  rcases he with ⟨⟨he0, he1⟩, he2⟩
  have hphi3 : phi ^ 3 = 2 * phi + 1 := by linear_combination (phi + 1) * phi_sq
  have hdot : inner ℝ ey (zVec3 v) =
      (-1 / 2) * zVal v.1 + ((1 - phi) / 2) * zVal v.2.1 + (phi / 2) * zVal v.2.2 := by
    rw [inner_eq_sum, Fin.sum_univ_three]; rfl
  ext i
  change (zVec3 v) i - (2 * inner ℝ ey (zVec3 v) / ‖ey‖ ^ 2) * ey i = zVec3 (zApplyHalf M1Z v) i
  rw [ey_norm, one_pow, div_one, hdot]
  fin_cases i
  · change zVal v.1 - _ * (-1 / 2) = zVal (zDiv2 (zDot M1Z.1 v))
    rw [zVal_div2 he0]; simp only [zDot, M1Z, zVal_add, zVal_mul]
    simp only [zVal, zU, zNPI, zP]; push_cast; ring_nf
  · change zVal v.2.1 - _ * ((1 - phi) / 2) = zVal (zDiv2 (zDot M1Z.2.1 v))
    rw [zVal_div2 he1]; simp only [zDot, M1Z, zVal_add, zVal_mul]
    simp only [zVal, zU, zNPI, zP]; push_cast; ring_nf; simp only [hphi3, phi_sq]; ring
  · change zVal v.2.2 - _ * (phi / 2) = zVal (zDiv2 (zDot M1Z.2.2 v))
    rw [zVal_div2 he2]; simp only [zDot, M1Z, zVal_add, zVal_mul]
    simp only [zVal, zU, zNPI, zP]; push_cast; ring_nf; simp only [hphi3, phi_sq]; ring

private lemma reflEz_zVec3 (v : ZVec3) (he : zApplyEven M2Z v = true) :
    reflEz (zVec3 v) = zVec3 (zApplyHalf M2Z v) := by
  simp only [zApplyEven, Bool.and_eq_true] at he
  rcases he with ⟨⟨he0, he1⟩, he2⟩
  have hphi3 : phi ^ 3 = 2 * phi + 1 := by linear_combination (phi + 1) * phi_sq
  have hdot : inner ℝ ez (zVec3 v) =
      (phi / 2) * zVal v.1 + (-1 / 2) * zVal v.2.1 + ((phi - 1) / 2) * zVal v.2.2 := by
    rw [inner_eq_sum, Fin.sum_univ_three]; rfl
  ext i
  change (zVec3 v) i - (2 * inner ℝ ez (zVec3 v) / ‖ez‖ ^ 2) * ez i = zVec3 (zApplyHalf M2Z v) i
  rw [ez_norm, one_pow, div_one, hdot]
  fin_cases i
  · change zVal v.1 - _ * (phi / 2) = zVal (zDiv2 (zDot M2Z.1 v))
    rw [zVal_div2 he0]; simp only [zDot, M2Z, zVal_add, zVal_mul]
    simp only [zVal, zN, zNPI, zP]; push_cast; ring_nf; simp only [hphi3, phi_sq]; ring
  · change zVal v.2.1 - _ * (-1 / 2) = zVal (zDiv2 (zDot M2Z.2.1 v))
    rw [zVal_div2 he1]; simp only [zDot, M2Z, zVal_add, zVal_mul]
    simp only [zVal, zU, zP, zPI]; push_cast; ring_nf
  · change zVal v.2.2 - _ * ((phi - 1) / 2) = zVal (zDiv2 (zDot M2Z.2.2 v))
    rw [zVal_div2 he2]; simp only [zDot, M2Z, zVal_add, zVal_mul]
    simp only [zVal, zN, zP, zPI]; push_cast; ring_nf; simp only [hphi3, phi_sq]; ring

private lemma reflN3_zVec3 (v : ZVec3) (he : zApplyEven M3Z v = true) :
    reflN3 (zVec3 v) = zVec3 (zApplyHalf M3Z v) := by
  simp only [zApplyEven, Bool.and_eq_true] at he
  rcases he with ⟨⟨he0, he1⟩, he2⟩
  have hphi3 : phi ^ 3 = 2 * phi + 1 := by linear_combination (phi + 1) * phi_sq
  have hphi4 : phi ^ 4 = 3 * phi + 2 := by linear_combination (phi ^ 2 + phi + 2) * phi_sq
  have hdot : inner ℝ n3 (zVec3 v) =
      (-1) * zVal v.1 + (phi + 1) * zVal v.2.1 + (-phi) * zVal v.2.2 := by
    rw [inner_eq_sum, Fin.sum_univ_three]; rfl
  have hinv : (2 : ℝ) / (4 * phi ^ 2) = (2 - phi) / 2 := by
    have hne : phi ^ 2 ≠ 0 := pow_ne_zero 2 phi_pos.ne'
    rw [div_eq_div_iff (mul_ne_zero (by norm_num) hne) (by norm_num)]
    linear_combination (4 * phi - 4) * phi_sq
  have hmul : ∀ s : ℝ, 2 * s / (4 * phi ^ 2) = (2 - phi) / 2 * s := fun s ↦ by
    calc 2 * s / (4 * phi ^ 2) = (2 / (4 * phi ^ 2)) * s := by ring
      _ = (2 - phi) / 2 * s := by rw [hinv]
  ext i
  change (zVec3 v) i - (2 * inner ℝ n3 (zVec3 v) / ‖n3‖ ^ 2) * n3 i = zVec3 (zApplyHalf M3Z v) i
  rw [n3_norm_sq, hdot, hmul]
  fin_cases i
  · change zVal v.1 - _ * (-1) = zVal (zDiv2 (zDot M3Z.1 v))
    rw [zVal_div2 he0]; simp only [zDot, M3Z, zVal_add, zVal_mul]
    simp only [zVal, zU, zNPI, zP]; push_cast; ring_nf; simp only [hphi3, phi_sq]; ring
  · change zVal v.2.1 - _ * (phi + 1) = zVal (zDiv2 (zDot M3Z.2.1 v))
    rw [zVal_div2 he1]; simp only [zDot, M3Z, zVal_add, zVal_mul]
    simp only [zVal, zU, zNPI, zP]; push_cast; ring_nf; simp only [hphi4, hphi3, phi_sq]; ring
  · change zVal v.2.2 - _ * (-phi) = zVal (zDiv2 (zDot M3Z.2.2 v))
    rw [zVal_div2 he2]; simp only [zDot, M3Z, zVal_add, zVal_mul]
    simp only [zVal, zU, zNPI, zP]; push_cast; ring_nf; simp only [hphi4, hphi3, phi_sq]; ring

private lemma preserves_of_check {Q : R3 ≃ₗᵢ[ℝ] R3} {M : ZMat3}
    (hQ : ∀ v : ZVec3, zApplyEven M v = true → Q (zVec3 v) = zVec3 (zApplyHalf M v))
    (hI : checkMatPreservesIco M = true) (hD : checkMatPreservesDodec M = true) :
    (∀ i : Fin 12, ∃ j : Fin 12, Q (vIcoRaw i) = vIcoRaw j) ∧
    (∀ i : Fin 20, ∃ j : Fin 20, Q (vDodecRaw i) = vDodecRaw j) := by
  constructor
  · intro i
    have h1 := List.all_eq_true.mp hI i (List.mem_finRange i)
    simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at h1
    obtain ⟨heven, ⟨j, _, hj⟩⟩ := h1
    exact ⟨j, by dsimp only [vIcoRaw]; rw [hQ _ heven, hj]⟩
  · intro i
    have h1 := List.all_eq_true.mp hD i (List.mem_finRange i)
    simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at h1
    obtain ⟨heven, ⟨j, _, hj⟩⟩ := h1
    exact ⟨j, by dsimp only [vDodecRaw]; rw [hQ _ heven, hj]⟩

/-- The finite symmetry group `I_h` of `V_ico` and `V_dodec` inside `O(3)`. -/
def IsIh (g : R3 ≃ₗᵢ[ℝ] R3) : Prop :=
  (∀ i : Fin 12, ∃ j : Fin 12, g (vIcoRaw i) = vIcoRaw j) ∧
  (∀ i : Fin 20, ∃ j : Fin 20, g (vDodecRaw i) = vDodecRaw j)

lemma isIh_refl : IsIh (LinearIsometryEquiv.refl ℝ R3) :=
  ⟨fun i ↦ ⟨i, rfl⟩, fun i ↦ ⟨i, rfl⟩⟩

lemma isIh_trans {g₁ g₂ : R3 ≃ₗᵢ[ℝ] R3} (h₁ : IsIh g₁) (h₂ : IsIh g₂) :
    IsIh (g₁.trans g₂) := by
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · obtain ⟨j, hj⟩ := h₁.1 i; obtain ⟨k, hk⟩ := h₂.1 j; exact ⟨k, by simp [hj, hk]⟩
  · obtain ⟨j, hj⟩ := h₁.2 i; obtain ⟨k, hk⟩ := h₂.2 j; exact ⟨k, by simp [hj, hk]⟩

lemma isIh_symm {g : R3 ≃ₗᵢ[ℝ] R3} (hg : IsIh g) : IsIh g.symm := by
  have hbij : ∀ {k : ℕ} (f : Fin k → R3), Function.Injective f →
      (∀ i, ∃ j, g (f i) = f j) → (∀ i, ∃ j, g.symm (f i) = f j) := by
    intro k f hfinj hpres
    choose σ hσ using hpres
    have hσ_inj : Function.Injective σ := fun i₁ i₂ h ↦ by
      apply hfinj; apply g.injective; rw [hσ i₁, hσ i₂, h]
    have hσ_surj : Function.Surjective σ := Finite.injective_iff_surjective.mp hσ_inj
    intro i
    obtain ⟨j, hj⟩ := hσ_surj i
    exact ⟨j, by rw [← hj, ← hσ j, g.symm_apply_apply]⟩
  exact ⟨hbij vIcoRaw vIcoRaw_injective hg.1, hbij vDodecRaw vDodecRaw_injective hg.2⟩

lemma isIh_reflEy : IsIh reflEy :=
  preserves_of_check reflEy_zVec3 M1_preserves_ico M1_preserves_dodec

lemma isIh_reflEz : IsIh reflEz :=
  preserves_of_check reflEz_zVec3 M2_preserves_ico M2_preserves_dodec

lemma isIh_reflN3 : IsIh reflN3 :=
  preserves_of_check reflN3_zVec3 M3_preserves_ico M3_preserves_dodec

/-- Every `g ∈ I_h` is uniquely determined by its action on `vIcoRaw 0, 4, 8`, so `I_h` is finite. -/
lemma finite_isIh : Set.Finite {g : R3 ≃ₗᵢ[ℝ] R3 | IsIh g} := by
  let S := {g : R3 ≃ₗᵢ[ℝ] R3 | IsIh g}
  have hex : ∀ g : S, ∃ t : Fin 12 × Fin 12 × Fin 12,
      g.1 (vIcoRaw 0) = vIcoRaw t.1 ∧
      g.1 (vIcoRaw 4) = vIcoRaw t.2.1 ∧
      g.1 (vIcoRaw 8) = vIcoRaw t.2.2 := fun g ↦ by
    obtain ⟨j0, hj0⟩ := g.2.1 0
    obtain ⟨j4, hj4⟩ := g.2.1 4
    obtain ⟨j8, hj8⟩ := g.2.1 8
    exact ⟨(j0, j4, j8), hj0, hj4, hj8⟩
  choose f hf0 hf4 hf8 using hex
  have hfinj : Function.Injective f := by
    intro g₁ g₂ hfeq
    apply Subtype.ext
    ext u
    have hdet_ne : (2 * phi + 2 : ℝ) ≠ 0 := by linarith [phi_pos]
    let d : ℝ := 2 * phi + 2
    let c0 : ℝ := (-phi * u 0 + u 1 + phi ^ 2 * u 2) / d
    let c4 : ℝ := (phi ^ 2 * u 0 - phi * u 1 + u 2) / d
    let c8 : ℝ := (u 0 + phi ^ 2 * u 1 - phi * u 2) / d
    have hphi3 : phi ^ 3 = 2 * phi + 1 := by linear_combination (phi + 1) * phi_sq
    have hne1 : (1 + phi : ℝ) ≠ 0 := by linarith [phi_pos]
    have hu_eq : u = c0 • vIcoRaw 0 + c4 • vIcoRaw 4 + c8 • vIcoRaw 8 := by
      ext k; fin_cases k
      · change u 0 = c0 * ((0 : ℤ) + (0 : ℤ) * phi) + c4 * ((0 : ℤ) + (1 : ℤ) * phi) +
          c8 * ((1 : ℤ) + (0 : ℤ) * phi)
        push_cast; dsimp only [c0, c4, c8, d]; field_simp [hdet_ne, hne1]; ring_nf
        simp only [hphi3]; field_simp [hne1]; ring
      · change u 1 = c0 * ((1 : ℤ) + (0 : ℤ) * phi) + c4 * ((0 : ℤ) + (0 : ℤ) * phi) +
          c8 * ((0 : ℤ) + (1 : ℤ) * phi)
        push_cast; dsimp only [c0, c4, c8, d]; field_simp [hdet_ne, hne1]; ring_nf
        simp only [hphi3]; field_simp [hne1]; ring
      · change u 2 = c0 * ((0 : ℤ) + (1 : ℤ) * phi) + c4 * ((1 : ℤ) + (0 : ℤ) * phi) +
          c8 * ((0 : ℤ) + (0 : ℤ) * phi)
        push_cast; dsimp only [c0, c4, c8, d]; field_simp [hdet_ne, hne1]; ring_nf
        simp only [hphi3]; field_simp [hne1]; ring
    have h0 : g₁.1 (vIcoRaw 0) = g₂.1 (vIcoRaw 0) := by rw [hf0 g₁, hf0 g₂, hfeq]
    have h4 : g₁.1 (vIcoRaw 4) = g₂.1 (vIcoRaw 4) := by rw [hf4 g₁, hf4 g₂, hfeq]
    have h8 : g₁.1 (vIcoRaw 8) = g₂.1 (vIcoRaw 8) := by rw [hf8 g₁, hf8 g₂, hfeq]
    rw [hu_eq, map_add, map_add, map_add, map_add, map_smul, map_smul, map_smul,
      map_smul, map_smul, map_smul, h0, h4, h8]
  exact Set.finite_coe_iff.mp (Finite.of_injective f hfinj)

/-- **Lemma 4 of `PROOF.md` (Exact `I_h` Symmetry Folding + Tangent-Plane Parametrization)**. -/
theorem exists_ih_fold (u : R3) (hu : ‖u‖ = 1) :
    ∃ (g : R3 ≃ₗᵢ[ℝ] R3), IsIh g ∧
      ∃ p q : ℝ, 0 ≤ p ∧ p ≤ 1 ∧ 0 ≤ q ∧ q ≤ 1 ∧
        let y₀ : ℝ := (phi - 1) * p
        let z₀ : ℝ := (2 - phi) * (1 - p) * q
        let N : ℝ := Real.sqrt (1 + y₀ ^ 2 + z₀ ^ 2)
        g u = N⁻¹ • (ex + y₀ • ey + z₀ • ez) ∧
        inner ℝ (g u) v5Hat = (phi + y₀) / (Real.sqrt (phi + 2) * N) ∧
        inner ℝ (g u) v3Hat = (phi + (2 * phi - 3) * (1 - p) * q) / (Real.sqrt 3 * N) := by
  let w₀ : R3 := (10 : ℝ) • ex + ey + ez
  let S : Set (R3 ≃ₗᵢ[ℝ] R3) := {g | IsIh g}
  have hS_fin : S.Finite := finite_isIh
  let fs : Finset (R3 ≃ₗᵢ[ℝ] R3) := hS_fin.toFinset
  have hfs_ne : fs.Nonempty := ⟨LinearIsometryEquiv.refl ℝ R3, hS_fin.mem_toFinset.mpr isIh_refl⟩
  obtain ⟨g, hg_mem, hg_max⟩ := fs.exists_max_image (fun h ↦ inner ℝ (h u) w₀) hfs_ne
  have hg_ih : IsIh g := hS_fin.mem_toFinset.mp hg_mem
  let u' : R3 := g u
  have hrefl_ge : ∀ (n : R3) (hn : n ≠ 0), IsIh (JohnNd.householder n hn) →
      0 ≤ inner ℝ n u' * inner ℝ n w₀ := by
    intro n hn hnih
    have hcomp_ih : IsIh (g.trans (JohnNd.householder n hn)) := isIh_trans hg_ih hnih
    have hle : inner ℝ ((g.trans (JohnNd.householder n hn)) u) w₀ ≤ inner ℝ (g u) w₀ :=
      hg_max _ (hS_fin.mem_toFinset.mpr hcomp_ih)
    have heval : inner ℝ ((g.trans (JohnNd.householder n hn)) u) w₀ =
        inner ℝ u' w₀ - (2 / ‖n‖ ^ 2) * (inner ℝ n u' * inner ℝ n w₀) := by
      change inner ℝ (u' - (2 * inner ℝ n u' / ‖n‖ ^ 2) • n) w₀ = _
      rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real]; ring
    rw [heval] at hle
    have hcoeff_pos : 0 < 2 / ‖n‖ ^ 2 := div_pos (by norm_num) (pow_pos (norm_pos_iff.mpr hn) 2)
    exact nonneg_of_mul_nonneg_right (by linarith) hcoeff_pos
  have hw₀_ey : inner ℝ ey w₀ = 1 := by
    dsimp only [w₀]
    simp only [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, ey_norm,
      inner_ey_ex, inner_ey_ez]; ring
  have hw₀_ez : inner ℝ ez w₀ = 1 := by
    dsimp only [w₀]
    simp only [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, ez_norm,
      inner_ez_ex, inner_ez_ey]; ring
  have hw₀_n3 : inner ℝ n3 w₀ = 9 - 2 * phi := by
    rw [n3_eq]; dsimp only [w₀]
    simp only [inner_sub_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, real_inner_self_eq_norm_sq, ex_norm, ey_norm, ez_norm,
      inner_ex_ey, inner_ex_ez, inner_ey_ez, inner_ey_ex, inner_ez_ex, inner_ez_ey]; ring
  have hy_nn : 0 ≤ inner ℝ ey u' := by
    have h := hrefl_ge ey ey_ne_zero isIh_reflEy; rw [hw₀_ey, mul_one] at h; exact h
  have hz_nn : 0 ≤ inner ℝ ez u' := by
    have h := hrefl_ge ez ez_ne_zero isIh_reflEz; rw [hw₀_ez, mul_one] at h; exact h
  have hn3_nn : 0 ≤ inner ℝ n3 u' := by
    have h := hrefl_ge n3 n3_ne_zero isIh_reflN3; rw [hw₀_n3] at h
    exact nonneg_of_mul_nonneg_left h (by linarith [phi_hi])
  let x : ℝ := inner ℝ ex u'
  let y : ℝ := inner ℝ ey u'
  let z : ℝ := inner ℝ ez u'
  have hwall3 : phi * y + (phi + 1) * z ≤ x := by
    rw [n3_eq, inner_sub_left, inner_sub_left, inner_smul_left, inner_smul_left,
      RCLike.conj_to_real, RCLike.conj_to_real] at hn3_nn
    linarith
  have hu'_norm : ‖u'‖ = 1 := by dsimp only [u']; rw [g.norm_map, hu]
  have hxyz_sq : x ^ 2 + y ^ 2 + z ^ 2 = 1 := by
    have h1 := norm_sq_basis x y z
    rw [← basis_expand u', hu'_norm, one_pow] at h1
    exact h1.symm
  have hx_pos : 0 < x := by
    have hx_nn : 0 ≤ x := by nlinarith [phi_pos, hy_nn, hz_nn]
    by_contra hle; push Not at hle
    have hx0 : x = 0 := le_antisymm hle hx_nn
    have hy0 : y = 0 := by nlinarith [phi_pos, hy_nn, hz_nn]
    have hz0 : z = 0 := by nlinarith [phi_pos, hy_nn, hz_nn]
    rw [hx0, hy0, hz0] at hxyz_sq; norm_num at hxyz_sq
  let y₀ : ℝ := y / x
  let z₀ : ℝ := z / x
  have hy₀_nn : 0 ≤ y₀ := div_nonneg hy_nn hx_pos.le
  have hz₀_nn : 0 ≤ z₀ := div_nonneg hz_nn hx_pos.le
  have htri : phi * y₀ + (phi + 1) * z₀ ≤ 1 := by
    dsimp only [y₀, z₀]
    have h1 : (phi * y + (phi + 1) * z) / x ≤ 1 := (div_le_one hx_pos).mpr hwall3
    linarith [show phi * (y / x) + (phi + 1) * (z / x) = (phi * y + (phi + 1) * z) / x by ring]
  let p : ℝ := phi * y₀
  have hp0 : 0 ≤ p := mul_nonneg phi_pos.le hy₀_nn
  have hp1 : p ≤ 1 := by nlinarith [phi_pos, hz₀_nn]
  let q : ℝ := if p = 1 then 0 else ((phi + 1) * z₀) / (1 - p)
  have hq0 : 0 ≤ q := by
    dsimp only [q]; split_ifs with hp
    · exact le_refl 0
    · exact div_nonneg (mul_nonneg (by linarith [phi_pos]) hz₀_nn)
        (sub_pos.mpr (lt_of_le_of_ne hp1 hp)).le
  have hq1 : q ≤ 1 := by
    dsimp only [q]; split_ifs with hp
    · exact zero_le_one
    · rw [div_le_one (sub_pos.mpr (lt_of_le_of_ne hp1 hp))]; linarith
  have hy₀_eq : y₀ = (phi - 1) * p := by dsimp only [p]; linear_combination -y₀ * phi_sq
  have hz₀_eq : z₀ = (2 - phi) * (1 - p) * q := by
    dsimp only [q]; split_ifs with hp
    · have hz₀0 : z₀ = 0 := by
        have : (phi + 1) * z₀ ≤ 0 := by linarith
        nlinarith [phi_pos]
      rw [hz₀0, hp]; ring
    · have h1mp : 1 - p ≠ 0 := sub_ne_zero.mpr (Ne.symm hp)
      have hphi2_inv : (2 - phi) * (phi + 1) = 1 := by linear_combination -phi_sq
      field_simp [h1mp]; linear_combination -z₀ * hphi2_inv
  let N : ℝ := Real.sqrt (1 + ((phi - 1) * p) ^ 2 + ((2 - phi) * (1 - p) * q) ^ 2)
  have hN_eq : N = x⁻¹ := by
    have hrad : 1 + ((phi - 1) * p) ^ 2 + ((2 - phi) * (1 - p) * q) ^ 2 = (x⁻¹) ^ 2 := by
      rw [← hy₀_eq, ← hz₀_eq]; dsimp only [y₀, z₀]
      field_simp [hx_pos.ne']; linarith [hxyz_sq]
    dsimp only [N]; rw [hrad, Real.sqrt_sq (inv_nonneg.mpr hx_pos.le)]
  have hu'_param : g u = N⁻¹ • (ex + ((phi - 1) * p) • ey + ((2 - phi) * (1 - p) * q) • ez) := by
    change u' = _
    rw [hN_eq, inv_inv, ← hy₀_eq, ← hz₀_eq]
    conv_lhs => rw [basis_expand u']
    dsimp only [x, y, z, y₀, z₀]
    rw [smul_add, smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hx_pos.ne',
      mul_div_cancel₀ _ hx_pos.ne']
  refine ⟨g, hg_ih, p, q, hp0, hp1, hq0, hq1, hu'_param, ?_, ?_⟩
  · rw [hu'_param, v5Hat, v5Raw_eq]
    simp only [inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
      RCLike.conj_to_real, real_inner_self_eq_norm_sq, ex_norm, ey_norm,
      inner_ex_ey, inner_ey_ex, inner_ez_ex, inner_ez_ey]
    ring
  · rw [hu'_param, v3Hat, v3Raw_eq]
    simp only [inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
      RCLike.conj_to_real, real_inner_self_eq_norm_sq, ex_norm, ez_norm,
      inner_ex_ez, inner_ey_ex, inner_ey_ez, inner_ez_ex]
    have hcoeff : (2 - phi) * (phi - 1) = 2 * phi - 3 := by linear_combination -phi_sq
    have hmid : (phi - 1) * ((2 - phi) * (1 - p) * q) = (2 * phi - 3) * (1 - p) * q := by
      linear_combination (1 - p) * q * hcoeff
    calc 1 / Real.sqrt 3 *
          (phi * (N⁻¹ * (1 ^ 2 + (phi - 1) * p * 0 + (2 - phi) * (1 - p) * q * 0)) +
            (phi - 1) * (N⁻¹ * (0 + (phi - 1) * p * 0 + (2 - phi) * (1 - p) * q * 1 ^ 2)))
        = (1 / Real.sqrt 3) * N⁻¹ * (phi + (phi - 1) * ((2 - phi) * (1 - p) * q)) := by ring
      _ = (1 / Real.sqrt 3) * N⁻¹ * (phi + (2 * phi - 3) * (1 - p) * q) := by rw [hmid]
      _ = (phi + (2 * phi - 3) * (1 - p) * q) / (Real.sqrt 3 * N) := by ring

/-- Lift `g : R3 ≃ₗᵢ[ℝ] R3` to block-orthogonal `1 ⊕ g : R4 ≃ₗᵢ[ℝ] R4` fixing `e₀`. -/
def liftR3 (g : R3 ≃ₗᵢ[ℝ] R3) : R4 ≃ₗᵢ[ℝ] R4 :=
  let toF : R4 →ₗ[ℝ] R4 :=
    { toFun := fun x ↦ mkR4 (x 0) (g (tailR3 x))
      map_add' := fun x y ↦ by
        have htail : tailR3 (x + y) = tailR3 x + tailR3 y := by ext i; fin_cases i <;> rfl
        rw [htail, map_add, mkR4_add]; rfl
      map_smul' := fun c x ↦ by
        have htail : tailR3 (c • x) = c • tailR3 x := by ext i; fin_cases i <;> rfl
        simp only [RingHom.id_apply, PiLp.smul_apply, smul_eq_mul, htail, map_smul, mkR4_smul] }
  let invF : R4 →ₗ[ℝ] R4 :=
    { toFun := fun x ↦ mkR4 (x 0) (g.symm (tailR3 x))
      map_add' := fun x y ↦ by
        have htail : tailR3 (x + y) = tailR3 x + tailR3 y := by ext i; fin_cases i <;> rfl
        rw [htail, map_add, mkR4_add]; rfl
      map_smul' := fun c x ↦ by
        have htail : tailR3 (c • x) = c • tailR3 x := by ext i; fin_cases i <;> rfl
        simp only [RingHom.id_apply, PiLp.smul_apply, smul_eq_mul, htail, map_smul, mkR4_smul] }
  have hleft : ∀ x : R4, invF (toF x) = x := fun x ↦ by
    have htail : tailR3 (toF x) = g (tailR3 x) := by ext i; fin_cases i <;> rfl
    change mkR4 ((toF x) 0) (g.symm (tailR3 (toF x))) = x
    rw [htail, g.symm_apply_apply]; exact mkR4_tailR3 x
  have hright : ∀ x : R4, toF (invF x) = x := fun x ↦ by
    have htail : tailR3 (invF x) = g.symm (tailR3 x) := by ext i; fin_cases i <;> rfl
    change mkR4 ((invF x) 0) (g (tailR3 (invF x))) = x
    rw [htail, g.apply_symm_apply]; exact mkR4_tailR3 x
  have hnorm : ∀ x : R4, ‖toF x‖ = ‖x‖ := fun x ↦ by
    have hsq : ‖toF x‖ ^ 2 = ‖x‖ ^ 2 := by
      change ‖mkR4 (x 0) (g (tailR3 x))‖ ^ 2 = ‖x‖ ^ 2
      rw [norm_sq_mkR4, g.norm_map, ← norm_sq_mkR4, mkR4_tailR3]
    nlinarith [norm_nonneg (toF x), norm_nonneg x]
  { toLinearEquiv := LinearEquiv.ofLinearMap toF invF (LinearMap.ext hright) (LinearMap.ext hleft)
    norm_map' := hnorm }

lemma liftR3_mkR4 (g : R3 ≃ₗᵢ[ℝ] R3) (x₀ : ℝ) (v : R3) :
    liftR3 g (mkR4 x₀ v) = mkR4 x₀ (g v) := by
  have htail : tailR3 (mkR4 x₀ v) = v := by ext i; fin_cases i <;> rfl
  change mkR4 ((mkR4 x₀ v) 0) (g (tailR3 (mkR4 x₀ v))) = mkR4 x₀ (g v)
  rw [htail]; rfl

lemma liftR3_e0 (g : R3 ≃ₗᵢ[ℝ] R3) :
    liftR3 g (EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) =
      EuclideanSpace.single (0 : Fin 4) (1 : ℝ) := by
  have he : (EuclideanSpace.single (0 : Fin 4) (1 : ℝ) : R4) = mkR4 1 0 := by
    ext i; fin_cases i <;> simp [mkR4]
  rw [he, liftR3_mkR4, map_zero]

end

end Icosahedral
end Hadwiger4D
