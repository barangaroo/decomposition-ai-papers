/-!
# Core Primitives for Genomic Neural Compression Separation Proofs

Zero-Mathlib Lean 4 (`4.36.0`) definitions for finite sums over `Fin n` and binary vector
spaces `BoolVec n = Fin n → Bool`, plus the all-`n` binary Fourier orthogonality lemma
`sumBoolVec_parity_dot`.
-/

namespace GenomicSep

/-- Binary vector of length `n` (`𝔽₂ⁿ`). -/
abbrev BoolVec (n : Nat) := Fin n → Bool

/-- Sign map `b ↦ (-1)^b ∈ {+1, -1}` in `ℤ`. -/
def signBool (b : Bool) : Int := if b then -1 else 1

theorem signBool_false : signBool false = 1 := rfl
theorem signBool_true : signBool true = -1 := rfl

theorem signBool_xor (a b : Bool) : signBool (xor a b) = signBool a * signBool b := by
  cases a <;> cases b <;> rfl

theorem signBool_sq (b : Bool) : signBool b * signBool b = 1 := by
  cases b <;> rfl

/-- Prepend a head bit `b` onto `u : BoolVec n`. -/
def consBool {n : Nat} (b : Bool) (u : BoolVec n) : BoolVec (n + 1) :=
  fun i ↦ Fin.cases b u i

/-- Drop the head bit of `u : BoolVec (n + 1)`. -/
def tailBool {n : Nat} (u : BoolVec (n + 1)) : BoolVec n :=
  fun i ↦ u i.succ

@[simp] theorem consBool_zero {n : Nat} (b : Bool) (u : BoolVec n) :
    consBool b u 0 = b := rfl

@[simp] theorem tailBool_consBool {n : Nat} (b : Bool) (u : BoolVec n) :
    tailBool (consBool b u) = u := by
  funext i; rfl

/-- Componentwise XOR in `𝔽₂ⁿ`. -/
def xorVec {n : Nat} (u v : BoolVec n) : BoolVec n :=
  fun i ↦ xor (u i) (v i)

/-- Zero vector in `𝔽₂ⁿ`. -/
def zeroVec (n : Nat) : BoolVec n := fun _ ↦ false

theorem xorVec_self {n : Nat} (u : BoolVec n) : xorVec u u = zeroVec n := by
  funext i; simp [xorVec, zeroVec]

theorem xorVec_eq_zero_iff {n : Nat} (u v : BoolVec n) :
    xorVec u v = zeroVec n ↔ u = v := by
  constructor
  · intro h
    funext i
    have hi : xor (u i) (v i) = false := congrFun h i
    cases hu : u i <;> cases hv : v i <;> simp_all
  · intro h; subst h; exact xorVec_self u

/-- Decidable check that `c : BoolVec n` is identically `false`. -/
def isZeroVec : (n : Nat) → BoolVec n → Bool
  | 0, _ => true
  | n + 1, c => (!c 0) && isZeroVec n (tailBool c)

theorem isZeroVec_eq_true_iff : ∀ (n : Nat) (c : BoolVec n),
    isZeroVec n c = true ↔ c = zeroVec n
  | 0, c => by
    constructor
    · intro _; funext i; exact Fin.elim0 i
    · intro _; rfl
  | n + 1, c => by
    simp only [isZeroVec, Bool.and_eq_true, Bool.not_eq_true']
    rw [isZeroVec_eq_true_iff n (tailBool c)]
    constructor
    · rintro ⟨h0, htail⟩
      funext i
      refine Fin.cases ?_ ?_ i
      · exact h0
      · intro j; exact congrFun htail j
    · intro h
      refine ⟨congrFun h 0, ?_⟩
      funext j; exact congrFun h j.succ

/-- Recursive `𝔽₂` inner product `⟨u, v⟩ = ∑_{i < n} u_i ∧ v_i (mod 2)`. -/
def dotF2 : (n : Nat) → BoolVec n → BoolVec n → Bool
  | 0, _, _ => false
  | n + 1, u, v => xor (u 0 && v 0) (dotF2 n (tailBool u) (tailBool v))

theorem dotF2_zero_right : ∀ (n : Nat) (u : BoolVec n), dotF2 n u (zeroVec n) = false
  | 0, _ => rfl
  | n + 1, u => by
    change xor (u 0 && false) (dotF2 n (tailBool u) (zeroVec n)) = false
    rw [dotF2_zero_right n (tailBool u)]
    simp

theorem dotF2_xor_right : ∀ (n : Nat) (u v w : BoolVec n),
    dotF2 n u (xorVec v w) = xor (dotF2 n u v) (dotF2 n u w)
  | 0, _, _, _ => rfl
  | n + 1, u, v, w => by
    change xor (u 0 && xor (v 0) (w 0)) (dotF2 n (tailBool u) (xorVec (tailBool v) (tailBool w))) =
      xor (xor (u 0 && v 0) (dotF2 n (tailBool u) (tailBool v)))
          (xor (u 0 && w 0) (dotF2 n (tailBool u) (tailBool w)))
    rw [dotF2_xor_right n (tailBool u) (tailBool v) (tailBool w)]
    cases u 0 <;> cases v 0 <;> cases w 0 <;>
      cases dotF2 n (tailBool u) (tailBool v) <;>
      cases dotF2 n (tailBool u) (tailBool w) <;> rfl

theorem dotF2_comm : ∀ (n : Nat) (u v : BoolVec n), dotF2 n u v = dotF2 n v u
  | 0, _, _ => rfl
  | n + 1, u, v => by
    change xor (u 0 && v 0) (dotF2 n (tailBool u) (tailBool v)) =
      xor (v 0 && u 0) (dotF2 n (tailBool v) (tailBool u))
    rw [Bool.and_comm, dotF2_comm n (tailBool u) (tailBool v)]

/-- Exact sum over all `2^n` vectors `u ∈ 𝔽₂ⁿ` in `ℤ`. -/
def sumBoolVec : (n : Nat) → (BoolVec n → Int) → Int
  | 0, f => f (fun i ↦ Fin.elim0 i)
  | n + 1, f =>
    sumBoolVec n (fun u ↦ f (consBool false u)) + sumBoolVec n (fun u ↦ f (consBool true u))

theorem sumBoolVec_congr : ∀ (n : Nat) (f g : BoolVec n → Int),
    (∀ u, f u = g u) → sumBoolVec n f = sumBoolVec n g
  | 0, _, _, h => h _
  | n + 1, f, g, h => by
    simp only [sumBoolVec]
    rw [sumBoolVec_congr n _ _ (fun u ↦ h (consBool false u)),
        sumBoolVec_congr n _ _ (fun u ↦ h (consBool true u))]

theorem sumBoolVec_const : ∀ (n : Nat) (c : Int),
    sumBoolVec n (fun _ ↦ c) = ((2 ^ n : Nat) : Int) * c
  | 0, c => by simp [sumBoolVec]
  | n + 1, c => by
    simp only [sumBoolVec, sumBoolVec_const n c]
    have hpow : ((2 ^ (n + 1) : Nat) : Int) = 2 * ((2 ^ n : Nat) : Int) := by
      have : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ]; omega
      omega
    rw [hpow]
    grind only

theorem sumBoolVec_mul_left : ∀ (n : Nat) (c : Int) (f : BoolVec n → Int),
    sumBoolVec n (fun u ↦ c * f u) = c * sumBoolVec n f
  | 0, _, _ => rfl
  | n + 1, c, f => by
    simp only [sumBoolVec, sumBoolVec_mul_left n c]
    rw [Int.mul_add]

theorem sumBoolVec_neg : ∀ (n : Nat) (f : BoolVec n → Int),
    sumBoolVec n (fun u ↦ -(f u)) = -(sumBoolVec n f)
  | 0, _ => rfl
  | n + 1, f => by
    simp only [sumBoolVec, sumBoolVec_neg n]
    omega

/-- **All-`n` Binary Fourier Orthogonality**:
    For every `n : Nat` and `c : BoolVec n`,
    `∑_{u ∈ 𝔽₂ⁿ} (-1)^{⟨u, c⟩} = 2^n` if `c = 0`, and `0` otherwise. -/
theorem sumBoolVec_parity_dot : ∀ (n : Nat) (c : BoolVec n),
    sumBoolVec n (fun u ↦ signBool (dotF2 n u c)) =
      if isZeroVec n c then ((2 ^ n : Nat) : Int) else 0
  | 0, c => by
    simp [sumBoolVec, dotF2, signBool, isZeroVec]
  | n + 1, c => by
    simp only [sumBoolVec, isZeroVec]
    have hfalse : sumBoolVec n (fun u ↦ signBool (dotF2 (n + 1) (consBool false u) c)) =
        sumBoolVec n (fun u ↦ signBool (dotF2 n u (tailBool c))) := by
      apply sumBoolVec_congr
      intro u
      simp [dotF2, consBool, tailBool_consBool]
    by_cases hc0 : c 0 = false
    · -- c 0 = false: both halves equal the tail sum
      have htrue : sumBoolVec n (fun u ↦ signBool (dotF2 (n + 1) (consBool true u) c)) =
          sumBoolVec n (fun u ↦ signBool (dotF2 n u (tailBool c))) := by
        apply sumBoolVec_congr
        intro u
        simp [dotF2, consBool, hc0, tailBool_consBool]
      rw [hfalse, htrue, sumBoolVec_parity_dot n (tailBool c)]
      simp only [hc0, Bool.not_false, Bool.true_and]
      cases isZeroVec n (tailBool c)
      · simp
      · simp only [↓reduceIte]
        have : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by
          rw [Nat.pow_succ]; omega
        omega
    · -- c 0 = true: the two halves cancel identically
      have hc0t : c 0 = true := by
        cases h : c 0
        · exact False.elim (hc0 h)
        · rfl
      have htrue : sumBoolVec n (fun u ↦ signBool (dotF2 (n + 1) (consBool true u) c)) =
          -(sumBoolVec n (fun u ↦ signBool (dotF2 n u (tailBool c)))) := by
        rw [← sumBoolVec_neg]
        apply sumBoolVec_congr
        intro u
        have hdot : dotF2 (n + 1) (consBool true u) c = xor true (dotF2 n u (tailBool c)) := by
          simp [dotF2, consBool, hc0t, tailBool_consBool]
        rw [hdot, signBool_xor, signBool_true]
        omega
      rw [hfalse, htrue]
      simp [hc0t]
      omega

/-- Finite sum over `Fin n` in `Rat`. -/
def sumFinRat : (n : Nat) → (Fin n → Rat) → Rat
  | 0, _ => 0
  | n + 1, f => f 0 + sumFinRat n (fun i ↦ f i.succ)

theorem sumFinRat_congr : ∀ (n : Nat) (f g : Fin n → Rat),
    (∀ i, f i = g i) → sumFinRat n f = sumFinRat n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
    simp only [sumFinRat]
    rw [h 0, sumFinRat_congr n _ _ (fun i ↦ h i.succ)]

theorem sumFinRat_zero : ∀ (n : Nat), sumFinRat n (fun _ ↦ 0) = 0
  | 0 => rfl
  | n + 1 => by simp [sumFinRat, sumFinRat_zero n]; grind only

theorem sumFinRat_add : ∀ (n : Nat) (f g : Fin n → Rat),
    sumFinRat n (fun i ↦ f i + g i) = sumFinRat n f + sumFinRat n g
  | 0, _, _ => by simp [sumFinRat]; grind only
  | n + 1, f, g => by
    simp only [sumFinRat, sumFinRat_add n]
    grind only

theorem sumFinRat_sub : ∀ (n : Nat) (f g : Fin n → Rat),
    sumFinRat n (fun i ↦ f i - g i) = sumFinRat n f - sumFinRat n g
  | 0, _, _ => by simp [sumFinRat]; grind only
  | n + 1, f, g => by
    simp only [sumFinRat, sumFinRat_sub n]
    grind only

theorem sumFinRat_mul_left : ∀ (n : Nat) (c : Rat) (f : Fin n → Rat),
    sumFinRat n (fun i ↦ c * f i) = c * sumFinRat n f
  | 0, _, _ => by simp [sumFinRat]
  | n + 1, c, f => by
    simp only [sumFinRat, sumFinRat_mul_left n c]
    grind only

theorem sumFinRat_mul_right : ∀ (n : Nat) (f : Fin n → Rat) (c : Rat),
    sumFinRat n (fun i ↦ f i * c) = sumFinRat n f * c
  | 0, _, _ => by simp [sumFinRat]
  | n + 1, f, c => by
    simp only [sumFinRat, sumFinRat_mul_right n]
    grind only

theorem sumFinRat_nonneg : ∀ (n : Nat) (f : Fin n → Rat),
    (∀ i, (0 : Rat) ≤ f i) → (0 : Rat) ≤ sumFinRat n f
  | 0, _, _ => by simp [sumFinRat]
  | n + 1, f, h => by
    simp only [sumFinRat]
    have h0 : (0 : Rat) ≤ f 0 := h 0
    have htail : (0 : Rat) ≤ sumFinRat n (fun i ↦ f i.succ) :=
      sumFinRat_nonneg n (fun i ↦ f i.succ) (fun i ↦ h i.succ)
    grind only

theorem sumFinRat_le : ∀ (n : Nat) (f g : Fin n → Rat),
    (∀ i, f i ≤ g i) → sumFinRat n f ≤ sumFinRat n g
  | 0, _, _, _ => by simp [sumFinRat]
  | n + 1, f, g, h => by
    simp only [sumFinRat]
    have h0 := h 0
    have htail := sumFinRat_le n (fun i ↦ f i.succ) (fun i ↦ g i.succ) (fun i ↦ h i.succ)
    grind only

theorem sumFinRat_swap : ∀ (m n : Nat) (f : Fin m → Fin n → Rat),
    sumFinRat m (fun i ↦ sumFinRat n (fun j ↦ f i j)) =
      sumFinRat n (fun j ↦ sumFinRat m (fun i ↦ f i j))
  | 0, n, _ => by
    simp [sumFinRat, sumFinRat_zero n]
  | m + 1, n, f => by
    simp only [sumFinRat]
    rw [sumFinRat_swap m n (fun i j ↦ f i.succ j), ← sumFinRat_add]

theorem rat_sq_nonneg (a : Rat) : (0 : Rat) ≤ a * a := by
  by_cases h : (0 : Rat) ≤ a
  · exact Rat.mul_nonneg h h
  · have hneg : (0 : Rat) ≤ -a := by grind only
    have heq : (-a) * (-a) = a * a := by grind only
    rw [← heq]
    exact Rat.mul_nonneg hneg hneg

end GenomicSep
