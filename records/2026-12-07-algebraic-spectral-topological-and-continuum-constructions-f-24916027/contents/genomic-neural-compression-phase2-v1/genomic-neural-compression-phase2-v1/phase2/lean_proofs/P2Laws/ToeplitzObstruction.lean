/-!
# Toeplitz / Relative-Position Attention Reversal Obstruction (Theorem P2-1A)

Zero-Mathlib Core-Lean 4.36.0 formalization proving:
1. Every row-stochastic non-circular Toeplitz matrix `A_{i, j} = p (i - j)` (`0 <= i, j < N`)
   is automatically `N`-periodic (`p k = p (k - N)` for all `1 <= k < N`), i.e., circulant.
2. For EVERY odd `N = 2m + 1` and ANY row-stochastic Toeplitz matrix (even without
   non-negativity), the exact total anti-diagonal reversal mass is identically `1`:
     `sum_{i=0}^{N-1} p (2*i - (N - 1)) = 1`   (average reversal accuracy = `1 / N`).
3. For EVERY even `N = 2m` (`m >= 1`) and ANY non-negative row-stochastic Toeplitz matrix
   (`forall d, 0 <= p d`), the total anti-diagonal reversal mass is at most `2`:
     `sum_{i=0}^{N-1} p (2*i - (N - 1)) <= 2`  (average reversal accuracy <= `2 / N`).
-/

namespace P2Laws

private theorem rat_add_left_cancel {a b c : Rat} (h : a + b = a + c) : b = c := by
  have h1 : (-a) + (a + b) = (-a) + (a + c) := congrArg ((-a) + ·) h
  rw [← Rat.add_assoc, ← Rat.add_assoc, Rat.add_comm (-a) a, Rat.add_neg_cancel,
      Rat.zero_add, Rat.zero_add] at h1
  exact h1

private theorem rat_add_le_add {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := by
  have step1 : a + c ≤ b + c := (Rat.add_le_add_right).2 h1
  have step2 : b + c ≤ b + d := (Rat.add_le_add_left).2 h2
  exact Rat.le_trans step1 step2

/-- Finite sum `sum_{k=0}^{n-1} f k` over `Rat`. -/
def sumNatQ : Nat → (Nat → Rat) → Rat
  | 0, _ => 0
  | n + 1, f => sumNatQ n f + f n

theorem sumNatQ_congr {n : Nat} {f g : Nat → Rat}
    (h : ∀ k, k < n → f k = g k) : sumNatQ n f = sumNatQ n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [sumNatQ]
    rw [ih (fun k hk => h k (Nat.lt_succ_of_lt hk)), h m (Nat.lt_succ_self m)]

theorem sumNatQ_add {n : Nat} (f g : Nat → Rat) :
    sumNatQ n (fun k => f k + g k) = sumNatQ n f + sumNatQ n g := by
  induction n with
  | zero =>
    simp only [sumNatQ, Rat.add_zero]
  | succ m ih =>
    simp only [sumNatQ, ih]
    rw [Rat.add_assoc, Rat.add_assoc]
    congr 1
    rw [← Rat.add_assoc (sumNatQ m g), Rat.add_comm (sumNatQ m g) (f m), Rat.add_assoc]

theorem sumNatQ_nonneg {n : Nat} {f : Nat → Rat}
    (hf : ∀ k, k < n → 0 ≤ f k) : 0 ≤ sumNatQ n f := by
  induction n with
  | zero => exact Rat.le_refl
  | succ m ih =>
    simp only [sumNatQ]
    have h0 : (0 : Rat) + 0 = 0 := Rat.add_zero 0
    rw [← h0]
    exact rat_add_le_add (ih (fun k hk => hf k (Nat.lt_succ_of_lt hk))) (hf m (Nat.lt_succ_self m))

/-- Splitting the first element off `sumNatQ (n + 1)`. -/
theorem sumNatQ_succ_left (n : Nat) (f : Nat → Rat) :
    sumNatQ (n + 1) f = f 0 + sumNatQ n (fun k => f (k + 1)) := by
  induction n with
  | zero =>
    simp only [sumNatQ, Rat.zero_add, Rat.add_zero]
  | succ m ih =>
    have hstep : sumNatQ (m + 1 + 1) f = sumNatQ (m + 1) f + f (m + 1) := rfl
    rw [hstep, ih, Rat.add_assoc]
    rfl

/-- Reversing the order of summation in `sumNatQ n`. -/
theorem sumNatQ_rev (n : Nat) (f : Nat → Rat) :
    sumNatQ n f = sumNatQ n (fun k => f (n - 1 - k)) := by
  induction n with
  | zero => rfl
  | succ m ih =>
    calc
      sumNatQ (m + 1) f = sumNatQ m f + f m := rfl
      _ = sumNatQ m (fun k => f (m - 1 - k)) + f m := by rw [ih]
      _ = f m + sumNatQ m (fun k => f (m - 1 - k)) := Rat.add_comm _ _
      _ = f (m + 1 - 1 - 0) + sumNatQ m (fun k => f (m + 1 - 1 - (k + 1))) := by
        congr 1
        apply sumNatQ_congr
        intro k hk
        congr 1
        omega
      _ = sumNatQ (m + 1) (fun k => f (m + 1 - 1 - k)) := by
        rw [sumNatQ_succ_left]

/-- Splitting a sum of length `a + b`. -/
theorem sumNatQ_split (a b : Nat) (f : Nat → Rat) :
    sumNatQ (a + b) f = sumNatQ a f + sumNatQ b (fun k => f (a + k)) := by
  induction b with
  | zero =>
    simp only [Nat.add_zero, sumNatQ, Rat.add_zero]
  | succ m ih =>
    have h1 : a + (m + 1) = (a + m) + 1 := by omega
    rw [h1, sumNatQ, ih, sumNatQ, Rat.add_assoc]

/-- Row sum of Toeplitz matrix `A_{i, j} = p (i - j)` on row `i`. -/
def toeplitzRowSum (N : Nat) (p : Int → Rat) (i : Nat) : Rat :=
  sumNatQ N (fun j => p ((i : Int) - (j : Int)))

/-- A Toeplitz kernel `p : Int → Rat` is row-stochastic of size `N` if every row sums to `1`. -/
def IsRowStochasticToeplitz (N : Nat) (p : Int → Rat) : Prop :=
  ∀ i : Nat, i < N → toeplitzRowSum N p i = 1

/-- Difference of adjacent row sums cancels the `N - 1` interior terms, yielding `p (k) = p (k - N)`. -/
theorem toeplitz_rowStochastic_periodic {N : Nat} {p : Int → Rat}
    (hRow : IsRowStochasticToeplitz N p)
    (k : Nat) (hk1 : 1 ≤ k) (hkN : k < N) :
    p (k : Int) = p ((k : Int) - (N : Int)) := by
  have hi_lt : k - 1 < N := by omega
  have h1 := hRow k hkN
  have h0 := hRow (k - 1) hi_lt
  unfold toeplitzRowSum at h1 h0
  cases N with
  | zero => omega
  | succ m =>
    rw [sumNatQ_succ_left] at h1
    simp only [sumNatQ] at h0
    have hShift :
        sumNatQ m (fun j => p ((k : Int) - ((j + 1 : Nat) : Int))) =
        sumNatQ m (fun j => p (((k - 1 : Nat) : Int) - (j : Int))) := by
      apply sumNatQ_congr
      intro j _
      congr 1
      omega
    rw [hShift] at h1
    have heq : p ((k : Int) - ((0 : Nat) : Int)) + sumNatQ m (fun j => p (((k - 1 : Nat) : Int) - (j : Int)))
             = sumNatQ m (fun j => p (((k - 1 : Nat) : Int) - (j : Int))) + p (((k - 1 : Nat) : Int) - (m : Int)) := by
      rw [h1, h0]
    rw [Rat.add_comm (p ((k : Int) - ((0 : Nat) : Int)))] at heq
    have hcancel := rat_add_left_cancel heq
    have hL : (k : Int) - ((0 : Nat) : Int) = (k : Int) := by omega
    have hR : (((k - 1 : Nat) : Int) - (m : Int)) = (k : Int) - ((m + 1 : Nat) : Int) := by omega
    rw [hL, hR] at hcancel
    exact hcancel

/-- On row `N - 1`, `toeplitzRowSum N p (N - 1) = sum_{d=0}^{N-1} p d = 1`. -/
theorem toeplitz_row_last_sum {N : Nat} {p : Int → Rat}
    (hN : 1 ≤ N) (hRow : IsRowStochasticToeplitz N p) :
    sumNatQ N (fun d => p (d : Int)) = 1 := by
  have hLast := hRow (N - 1) (by omega)
  unfold toeplitzRowSum at hLast
  rw [sumNatQ_rev] at hLast
  have hCong : sumNatQ N (fun k => p (((N - 1 : Nat) : Int) - ((N - 1 - k : Nat) : Int)))
             = sumNatQ N (fun d => p (d : Int)) := by
    apply sumNatQ_congr
    intro k hk
    congr 1
    omega
  rw [hCong] at hLast
  exact hLast

/-- Helper: splitting `sum_{d < 2k + 1} f d` into odd and even indices. -/
theorem sumNatQ_odd_even_split_odd (k : Nat) (f : Nat → Rat) :
    sumNatQ k (fun i => f (2 * i + 1)) + sumNatQ (k + 1) (fun r => f (2 * r))
    = sumNatQ (2 * k + 1) f := by
  induction k with
  | zero =>
    simp only [sumNatQ, Rat.zero_add]
  | succ q ih =>
    have hA : sumNatQ (q + 1) (fun i => f (2 * i + 1))
            = sumNatQ q (fun i => f (2 * i + 1)) + f (2 * q + 1) := rfl
    have hB : sumNatQ (q + 1 + 1) (fun r => f (2 * r))
            = sumNatQ (q + 1) (fun r => f (2 * r)) + f (2 * (q + 1)) := rfl
    have hR : sumNatQ (2 * (q + 1) + 1) f
            = (sumNatQ (2 * q + 1) f + f (2 * q + 1)) + f (2 * (q + 1)) := by
      have h1 : 2 * (q + 1) + 1 = (2 * q + 1 + 1) + 1 := by omega
      have h2 : 2 * q + 1 + 1 = 2 * (q + 1) := by omega
      rw [h1, sumNatQ, sumNatQ, h2]
    rw [hA, hB, hR, ← ih]
    -- Goal: (S_odd + b) + (S_even + d) = ((S_odd + S_even) + b) + d
    rw [Rat.add_assoc, ← Rat.add_assoc (f (2 * q + 1)), Rat.add_comm (f (2 * q + 1)),
        Rat.add_assoc, ← Rat.add_assoc, ← Rat.add_assoc]

/-- Helper: splitting `sum_{d < 2m} f d` into even and odd indices. -/
theorem sumNatQ_even_odd_split (m : Nat) (f : Nat → Rat) :
    sumNatQ m (fun i => f (2 * i)) + sumNatQ m (fun i => f (2 * i + 1))
    = sumNatQ (2 * m) f := by
  induction m with
  | zero =>
    simp only [sumNatQ, Rat.add_zero]
  | succ q ih =>
    have hA : sumNatQ (q + 1) (fun i => f (2 * i)) = sumNatQ q (fun i => f (2 * i)) + f (2 * q) := rfl
    have hB : sumNatQ (q + 1) (fun i => f (2 * i + 1)) = sumNatQ q (fun i => f (2 * i + 1)) + f (2 * q + 1) := rfl
    have hR : sumNatQ (2 * (q + 1)) f = (sumNatQ (2 * q) f + f (2 * q)) + f (2 * q + 1) := by
      have h1 : 2 * (q + 1) = (2 * q + 1) + 1 := by omega
      rw [h1, sumNatQ, sumNatQ]
    rw [hA, hB, hR, ← ih]
    rw [Rat.add_assoc, ← Rat.add_assoc (f (2 * q)), Rat.add_comm (f (2 * q)),
        Rat.add_assoc, ← Rat.add_assoc, ← Rat.add_assoc]

/-- Theorem P2-1A (Odd N Exact Reversal Law):
    For EVERY odd `N = 2*m + 1` and ANY row-stochastic Toeplitz matrix `p : Int -> Rat`
    (even without non-negativity!), the exact total anti-diagonal reversal mass is identically `1`
    (average accuracy = `1 / N`). -/
theorem toeplitz_reversal_odd_exact (m : Nat) {p : Int → Rat}
    (hRow : IsRowStochasticToeplitz (2 * m + 1) p) :
    sumNatQ (2 * m + 1) (fun i => p (2 * (i : Int) - ((2 * m : Nat) : Int))) = 1 := by
  have hLHS :
      sumNatQ (2 * m + 1) (fun i => p (2 * (i : Int) - ((2 * m : Nat) : Int)))
      = sumNatQ m (fun i => p ((2 * i + 1 : Nat) : Int))
        + sumNatQ (m + 1) (fun r => p ((2 * r : Nat) : Int)) := by
    have hEqSplit :
        sumNatQ (2 * m + 1) (fun i => p (2 * (i : Int) - ((2 * m : Nat) : Int)))
        = sumNatQ (m + (m + 1)) (fun i => p (2 * (i : Int) - ((2 * m : Nat) : Int))) := by
      congr 1; omega
    rw [hEqSplit, sumNatQ_split]
    congr 1
    · apply sumNatQ_congr
      intro i hi
      have hper := toeplitz_rowStochastic_periodic hRow (2 * i + 1) (by omega) (by omega)
      have hidx : 2 * (i : Int) - ((2 * m : Nat) : Int)
                = ((2 * i + 1 : Nat) : Int) - ((2 * m + 1 : Nat) : Int) := by omega
      rw [hidx, ← hper]
    · apply sumNatQ_congr
      intro r hr
      congr 1
      omega
  rw [hLHS, sumNatQ_odd_even_split_odd m (fun d => p (d : Int))]
  exact toeplitz_row_last_sum (by omega) hRow

/-- Theorem P2-1A (Even N Sharp Reversal Ceiling):
    For EVERY even `N = 2*m` (`m >= 1`) and ANY non-negative row-stochastic Toeplitz matrix,
    the total anti-diagonal reversal mass is at most `2` (average accuracy <= `2 / N`). -/
theorem toeplitz_reversal_even_upper_bound (m : Nat) (hm : 1 ≤ m) {p : Int → Rat}
    (hNonneg : ∀ d : Int, 0 ≤ p d)
    (hRow : IsRowStochasticToeplitz (2 * m) p) :
    sumNatQ (2 * m) (fun i => p (2 * (i : Int) - ((2 * m - 1 : Nat) : Int))) ≤ 2 := by
  have hTwiceOdd :
      sumNatQ (2 * m) (fun i => p (2 * (i : Int) - ((2 * m - 1 : Nat) : Int)))
      = sumNatQ m (fun r => p ((2 * r + 1 : Nat) : Int))
        + sumNatQ m (fun r => p ((2 * r + 1 : Nat) : Int)) := by
    have hEqSplit :
        sumNatQ (2 * m) (fun i => p (2 * (i : Int) - ((2 * m - 1 : Nat) : Int)))
        = sumNatQ (m + m) (fun i => p (2 * (i : Int) - ((2 * m - 1 : Nat) : Int))) := by
      congr 1; omega
    rw [hEqSplit, sumNatQ_split]
    congr 1
    · apply sumNatQ_congr
      intro i hi
      have hper := toeplitz_rowStochastic_periodic hRow (2 * i + 1) (by omega) (by omega)
      have hidx : 2 * (i : Int) - ((2 * m - 1 : Nat) : Int)
                = ((2 * i + 1 : Nat) : Int) - ((2 * m : Nat) : Int) := by omega
      rw [hidx, ← hper]
    · apply sumNatQ_congr
      intro r hr
      congr 1
      omega
  have hSplit := sumNatQ_even_odd_split m (fun d => p (d : Int))
  have hTotal := toeplitz_row_last_sum (by omega) hRow
  have hEvenNonneg : 0 ≤ sumNatQ m (fun r => p ((2 * r : Nat) : Int)) :=
    sumNatQ_nonneg (fun r _ => hNonneg _)
  have hOddLe1 : sumNatQ m (fun r => p ((2 * r + 1 : Nat) : Int)) ≤ 1 := by
    have h1 : (0 : Rat) + sumNatQ m (fun r => p ((2 * r + 1 : Nat) : Int))
            ≤ sumNatQ m (fun r => p ((2 * r : Nat) : Int))
              + sumNatQ m (fun r => p ((2 * r + 1 : Nat) : Int)) :=
      (Rat.add_le_add_right).2 hEvenNonneg
    rw [Rat.zero_add, hSplit, hTotal] at h1
    exact h1
  rw [hTwiceOdd]
  have h2 : (1 : Rat) + 1 = 2 := by
    rw [show (1 : Rat) = ((1 : Int) : Rat) from rfl,
        show (2 : Rat) = ((2 : Int) : Rat) from rfl,
        ← Rat.intCast_add]
    rfl
  rw [← h2]
  exact rat_add_le_add hOddLe1 hOddLe1

end P2Laws
