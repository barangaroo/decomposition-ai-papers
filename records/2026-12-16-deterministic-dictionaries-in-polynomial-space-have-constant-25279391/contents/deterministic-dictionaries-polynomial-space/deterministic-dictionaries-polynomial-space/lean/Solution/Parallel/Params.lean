import Solution.Decoupled.Params
import Solution.Parallel.DepthCollapse

/-!
# Parallel Round-Profile Parameter Recurrence & Step Inequalities (`Solution.Parallel.Params`)

Formalizes Section 10.3 (Lemma 10.3 and the base-`β` Step-1 / Step-2 parameter inequalities) of
`PROOF.md` for arbitrary round-width profiles `ws : List ℕ`.
-/

namespace CellProbeMembership.Parallel

open CellProbeMembership.Internal
open CellProbeMembership.Decoupled

/-! ## 1. Recursive Exponents (`parRecParams`, `parDParam`, `parEParam`, `parEMax`) -/

/-- Inner structural recursion on the head width `w : ℕ` given the tail recursion `recRest`. -/
def parRecHead (recRest : ℕ → ℕ → ℕ × ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, a, b => recRest a b
  | w₁ + 1, a, b =>
      let W := w₁ + 1
      let (dOut, eOut) := recRest (a + 1) (b + 1)
      let rExp := W * (dOut + 3) + a
      let bIn := rExp + max (dOut + 3) (eOut + b + 3)
      let aIn := a + 3 * rExp + 6
      let bInP := bIn + 1
      let (dIn, eIn) := parRecHead recRest w₁ aIn bInP
      let d := max (dOut + rExp + 2) (dIn + 3 * rExp + a + 7)
      let e := max eOut bIn + rExp + eIn + 2
      (d, e)

/-- Joint `(d, e)` exponent recursion on `ws : List ℕ`. -/
def parRecParams : List ℕ → ℕ → ℕ → ℕ × ℕ
  | [] => fun a b => (a + b + 2, 1)
  | w :: rest => parRecHead (parRecParams rest) w

/-- Advice-budget exponent `d(ws, a, b)`. -/
def parDParam (ws : List ℕ) (a b : ℕ) : ℕ := (parRecParams ws a b).1

/-- Batch-count exponent `e(ws, a, b)`. -/
def parEParam (ws : List ℕ) (a b : ℕ) : ℕ := (parRecParams ws a b).2

def parDOut (rest : List ℕ) (a b : ℕ) : ℕ := parDParam rest (a + 1) (b + 1)
def parEOut (rest : List ℕ) (a b : ℕ) : ℕ := parEParam rest (a + 1) (b + 1)
def parRExp (w₁ : ℕ) (rest : List ℕ) (a b : ℕ) : ℕ := (w₁ + 1) * (parDOut rest a b + 3) + a
def parBIn (w₁ : ℕ) (rest : List ℕ) (a b : ℕ) : ℕ :=
  parRExp w₁ rest a b + max (parDOut rest a b + 3) (parEOut rest a b + b + 3)
def parAIn (w₁ : ℕ) (rest : List ℕ) (a b : ℕ) : ℕ := a + 3 * parRExp w₁ rest a b + 6
def parBInP (w₁ : ℕ) (rest : List ℕ) (a b : ℕ) : ℕ := parBIn w₁ rest a b + 1
def parDIn (w₁ : ℕ) (rest : List ℕ) (a b : ℕ) : ℕ :=
  parDParam (w₁ :: rest) (parAIn w₁ rest a b) (parBInP w₁ rest a b)
def parEIn (w₁ : ℕ) (rest : List ℕ) (a b : ℕ) : ℕ :=
  parEParam (w₁ :: rest) (parAIn w₁ rest a b) (parBInP w₁ rest a b)
def parCIn (w₁ : ℕ) (rest : List ℕ) (a b c : ℕ) : ℕ :=
  a + 3 * parRExp w₁ rest a b + parDIn w₁ rest a b + c + 6
def parLamOut (w₁ : ℕ) (rest : List ℕ) (a b lam : ℕ) : ℕ :=
  lam + parRExp w₁ rest a b + 1

def parEStep (w₁ : ℕ) (rest : List ℕ) (a b c lam : ℕ) : ℕ :=
  parDParam ((w₁ + 1) :: rest) a b + parBIn w₁ rest a b + 5 * parRExp w₁ rest a b +
    2 * a + parDIn w₁ rest a b + c + lam + 24

/-- Inner structural recursion for `parEMax`. -/
def parEMaxHead (rest : List ℕ) (recRest : ℕ → ℕ → ℕ → ℕ → ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, a, b, c, lam => recRest a b c lam
  | w₁ + 1, a, b, c, lam =>
      max (parEStep w₁ rest a b c lam)
        (max (parEMaxHead rest recRest w₁ (parAIn w₁ rest a b) (parBInP w₁ rest a b)
                (parCIn w₁ rest a b c) lam)
             (recRest (a + 1) (b + 1) c (parLamOut w₁ rest a b lam)))

/-- Maximum `β`-exponent `E_max(ws, a, b, c, λ)` needed over the whole recursion tree of `ws`. -/
def parEMax : List ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | [] => fun a b c lam => a + b + c + lam + 10
  | w :: rest => parEMaxHead rest (parEMax rest) w

/-- Top-level exponent `E_par(ws) := parEMax ws 0 1 0 0`. -/
def parDepthExp (ws : List ℕ) : ℕ := parEMax ws 0 1 0 0

/-- Top-level advice exponent `d_par(ws) := parDParam ws 0 1`. -/
def parDExp (ws : List ℕ) : ℕ := parDParam ws 0 1

@[simp] lemma parDParam_nil (a b : ℕ) : parDParam [] a b = a + b + 2 := rfl
@[simp] lemma parEParam_nil (a b : ℕ) : parEParam [] a b = 1 := rfl
@[simp] lemma parEMax_nil (a b c lam : ℕ) : parEMax [] a b c lam = a + b + c + lam + 10 := rfl

@[simp] lemma parDParam_zero_cons (rest : List ℕ) (a b : ℕ) :
    parDParam (0 :: rest) a b = parDParam rest a b := rfl
@[simp] lemma parEParam_zero_cons (rest : List ℕ) (a b : ℕ) :
    parEParam (0 :: rest) a b = parEParam rest a b := rfl
@[simp] lemma parEMax_zero_cons (rest : List ℕ) (a b c lam : ℕ) :
    parEMax (0 :: rest) a b c lam = parEMax rest a b c lam := rfl

lemma parDParam_succ_cons (w₁ : ℕ) (rest : List ℕ) (a b : ℕ) :
    parDParam ((w₁ + 1) :: rest) a b =
      max (parDOut rest a b + parRExp w₁ rest a b + 2)
          (parDIn w₁ rest a b + 3 * parRExp w₁ rest a b + a + 7) := rfl

lemma parEParam_succ_cons (w₁ : ℕ) (rest : List ℕ) (a b : ℕ) :
    parEParam ((w₁ + 1) :: rest) a b =
      max (parEOut rest a b) (parBIn w₁ rest a b) + parRExp w₁ rest a b + parEIn w₁ rest a b + 2 := rfl

lemma parEMax_succ_cons (w₁ : ℕ) (rest : List ℕ) (a b c lam : ℕ) :
    parEMax ((w₁ + 1) :: rest) a b c lam =
      max (parEStep w₁ rest a b c lam)
        (max (parEMax (w₁ :: rest) (parAIn w₁ rest a b) (parBInP w₁ rest a b)
                (parCIn w₁ rest a b c) lam)
             (parEMax rest (a + 1) (b + 1) c (parLamOut w₁ rest a b lam))) := rfl

lemma parEStep_le_parEMax (w₁ : ℕ) (rest : List ℕ) (a b c lam : ℕ) :
    parEStep w₁ rest a b c lam ≤ parEMax ((w₁ + 1) :: rest) a b c lam :=
  le_max_left _ _

lemma parEMax_in_le_parEMax (w₁ : ℕ) (rest : List ℕ) (a b c lam : ℕ) :
    parEMax (w₁ :: rest) (parAIn w₁ rest a b) (parBInP w₁ rest a b) (parCIn w₁ rest a b c) lam ≤
      parEMax ((w₁ + 1) :: rest) a b c lam :=
  le_trans (le_max_left _ _) (le_max_right _ _)

lemma parEMax_out_le_parEMax (w₁ : ℕ) (rest : List ℕ) (a b c lam : ℕ) :
    parEMax rest (a + 1) (b + 1) c (parLamOut w₁ rest a b lam) ≤
      parEMax ((w₁ + 1) :: rest) a b c lam :=
  le_trans (le_max_right _ _) (le_max_right _ _)

lemma parDParam_succ_ge_out (w₁ : ℕ) (rest : List ℕ) (a b : ℕ) :
    parDOut rest a b + parRExp w₁ rest a b + 2 ≤ parDParam ((w₁ + 1) :: rest) a b :=
  le_max_left _ _

lemma parDParam_succ_ge_in (w₁ : ℕ) (rest : List ℕ) (a b : ℕ) :
    parDIn w₁ rest a b + 3 * parRExp w₁ rest a b + a + 7 ≤ parDParam ((w₁ + 1) :: rest) a b :=
  le_max_right _ _

lemma parBIn_ge_dOut (w₁ : ℕ) (rest : List ℕ) (a b : ℕ) :
    parRExp w₁ rest a b + parDOut rest a b + 3 ≤ parBIn w₁ rest a b := by
  unfold parBIn; have := le_max_left (parDOut rest a b + 3) (parEOut rest a b + b + 3); omega

lemma parBIn_ge_eOut (w₁ : ℕ) (rest : List ℕ) (a b : ℕ) :
    parRExp w₁ rest a b + parEOut rest a b + b + 3 ≤ parBIn w₁ rest a b := by
  unfold parBIn; have := le_max_right (parDOut rest a b + 3) (parEOut rest a b + b + 3); omega

lemma parDParam_le_parEMax : ∀ (ws : List ℕ) (a b c lam : ℕ),
    parDParam ws a b ≤ parEMax ws a b c lam
  | [], a, b, c, lam => by simp; omega
  | 0 :: rest, a, b, c, lam => parDParam_le_parEMax rest a b c lam
  | (w₁ + 1) :: rest, a, b, c, lam => by
      have h := parEStep_le_parEMax w₁ rest a b c lam
      unfold parEStep at h
      omega

lemma parDExp_le_parDepthExp (ws : List ℕ) : parDExp ws ≤ parDepthExp ws :=
  parDParam_le_parEMax ws 0 1 0 0

lemma ws_sum_le_parDParam : ∀ (ws : List ℕ) (a b : ℕ), ws.sum ≤ parDParam ws a b
  | [], a, b => by simp
  | 0 :: rest, a, b => by simpa using ws_sum_le_parDParam rest a b
  | (w₁ + 1) :: rest, a, b => by
      have ih := ws_sum_le_parDParam (w₁ :: rest) (parAIn w₁ rest a b) (parBInP w₁ rest a b)
      have hge := parDParam_succ_ge_in w₁ rest a b
      simp only [List.sum_cons] at ih ⊢
      unfold parDIn at hge
      omega

lemma ws_sum_le_parDepthExp (ws : List ℕ) : ws.sum ≤ parDepthExp ws :=
  le_trans (ws_sum_le_parDParam ws 0 1) (parDExp_le_parDepthExp ws)

/-- Exact verified top-level exponent for 1-round 2-probe parallel structures (`ws = [2]`). -/
theorem parDepthExp_two_eq : parDepthExp [2] = 4201 := by decide

/-- Exact verified top-level exponent for 1-round 1-probe parallel structures (`ws = [1]`). -/
theorem parDepthExp_one_eq : parDepthExp [1] = 209 := by decide

/-! ## 2. Lemma 10.3: Explicit Closed-Form Exponent Bounds -/

def K_parHead (kRest : ℕ) : ℕ → ℕ
  | 0 => kRest
  | w₁ + 1 => 128 * (w₁ + 1) * kRest * K_parHead kRest w₁

def K_par : List ℕ → ℕ
  | [] => 2
  | w :: rest => K_parHead (K_par rest) w

@[simp] lemma K_par_nil : K_par [] = 2 := rfl
@[simp] lemma K_par_zero_cons (rest : List ℕ) : K_par (0 :: rest) = K_par rest := rfl
lemma K_par_succ_cons (w₁ : ℕ) (rest : List ℕ) :
    K_par ((w₁ + 1) :: rest) = 128 * (w₁ + 1) * K_par rest * K_par (w₁ :: rest) := rfl

lemma two_le_K_par : ∀ ws : List ℕ, 2 ≤ K_par ws
  | [] => le_rfl
  | w :: rest => by
      have hrest := two_le_K_par rest
      induction w with
      | zero => exact hrest
      | succ w₁ ih =>
          rw [K_par_succ_cons]
          have h1 : 1 ≤ 128 * (w₁ + 1) * K_par rest := by nlinarith
          nlinarith

/-- **Lemma 10.3(1):** unified linear-in-`(a + b + 2)` upper bound on `parDParam`, `parEParam`,
and `parEMax` via `K_par ws`. -/
theorem parParams_le_K_par (ws : List ℕ) :
    ∀ a b c lam : ℕ,
      parDParam ws a b ≤ K_par ws * (a + b + 2) ∧
      parEParam ws a b ≤ K_par ws * (a + b + 2) ∧
      parEMax ws a b c lam ≤ K_par ws * (a + b + 2) + c + lam + 8 := by
  induction ws with
  | nil =>
      intro a b c lam
      simp only [parDParam_nil, parEParam_nil, parEMax_nil, K_par_nil]
      omega
  | cons w rest ihRest =>
      induction w with
      | zero =>
          intro a b c lam
          simpa using ihRest a b c lam
      | succ w₁ ihHead =>
          intro a b c lam
          set W := w₁ + 1
          set S := a + b + 2
          set Kr := K_par rest
          set Ki := K_par (w₁ :: rest)
          have hW1 : 1 ≤ W := by omega
          have hS2 : 2 ≤ S := by omega
          have hKr2 : 2 ≤ Kr := two_le_K_par rest
          have hKi2 : 2 ≤ Ki := two_le_K_par (w₁ :: rest)
          have hKrS : 4 ≤ Kr * S := by nlinarith
          have hWKrS : Kr * S ≤ W * Kr * S := by
            have : 1 * (Kr * S) ≤ W * (Kr * S) := Nat.mul_le_mul_right _ hW1
            linarith
          have hOut := ihRest (a + 1) (b + 1) c (parLamOut w₁ rest a b lam)
          have hS2_le : (a + 1) + (b + 1) + 2 ≤ 2 * S := by omega
          have hdOut_le : parDOut rest a b ≤ 2 * Kr * S := by
            unfold parDOut
            have h1 := hOut.1
            have h2 : Kr * ((a + 1) + (b + 1) + 2) ≤ Kr * (2 * S) := Nat.mul_le_mul_left Kr hS2_le
            linarith
          have heOut_le : parEOut rest a b ≤ 2 * Kr * S := by
            unfold parEOut
            have h1 := hOut.2.1
            have h2 : Kr * ((a + 1) + (b + 1) + 2) ≤ Kr * (2 * S) := Nat.mul_le_mul_left Kr hS2_le
            linarith
          have hrExp_le : parRExp w₁ rest a b ≤ 4 * W * Kr * S := by
            unfold parRExp
            have hd3 : parDOut rest a b + 3 ≤ 3 * Kr * S := by nlinarith
            have hmul : W * (parDOut rest a b + 3) ≤ W * (3 * Kr * S) := Nat.mul_le_mul_left W hd3
            have ha_le : a ≤ W * Kr * S := by nlinarith
            dsimp only [W] at hmul ha_le ⊢
            linarith
          have hbIn_le : parBIn w₁ rest a b ≤ 8 * W * Kr * S := by
            unfold parBIn
            have h1 : parDOut rest a b + 3 ≤ 4 * Kr * S := by nlinarith
            have h2 : parEOut rest a b + b + 3 ≤ 4 * Kr * S := by nlinarith
            have hmax : max (parDOut rest a b + 3) (parEOut rest a b + b + 3) ≤ 4 * Kr * S :=
              max_le h1 h2
            have h4 : 4 * Kr * S ≤ 4 * W * Kr * S := by nlinarith
            linarith
          have hSin_le : parAIn w₁ rest a b + parBInP w₁ rest a b + 2 ≤ 23 * W * Kr * S := by
            unfold parAIn parBInP
            have ha9 : a + 9 ≤ 3 * W * Kr * S := by nlinarith
            linarith
          have hIn := ihHead (parAIn w₁ rest a b) (parBInP w₁ rest a b) (parCIn w₁ rest a b c) lam
          have hdIn_le : parDIn w₁ rest a b ≤ 23 * W * Kr * Ki * S := by
            unfold parDIn
            have h1 := hIn.1
            have h2 : Ki * (parAIn w₁ rest a b + parBInP w₁ rest a b + 2) ≤ Ki * (23 * W * Kr * S) :=
              Nat.mul_le_mul_left Ki hSin_le
            linarith
          have heIn_le : parEIn w₁ rest a b ≤ 23 * W * Kr * Ki * S := by
            unfold parEIn
            have h1 := hIn.2.1
            have h2 : Ki * (parAIn w₁ rest a b + parBInP w₁ rest a b + 2) ≤ Ki * (23 * W * Kr * S) :=
              Nat.mul_le_mul_left Ki hSin_le
            linarith
          have hKi_scale : ∀ m : ℕ, m * (W * Kr * S) ≤ ((m + 1) / 2) * (W * Kr * Ki * S) := by
            intro m
            have h2m : m ≤ 2 * ((m + 1) / 2) := by omega
            calc m * (W * Kr * S) ≤ (2 * ((m + 1) / 2)) * (W * Kr * S) :=
                  Nat.mul_le_mul_right _ h2m
              _ = ((m + 1) / 2) * (2 * (W * Kr * S)) := by ring
              _ ≤ ((m + 1) / 2) * (Ki * (W * Kr * S)) :=
                  Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hKi2)
              _ = ((m + 1) / 2) * (W * Kr * Ki * S) := by ring
          have h2S_le : 2 * S ≤ W * Kr * S :=
            le_trans (Nat.mul_le_mul_right S hKr2) hWKrS
          have hP_re : parRExp w₁ rest a b ≤ 4 * (W * Kr * S) := by
            simpa [mul_assoc] using hrExp_le
          have hP_bi : parBIn w₁ rest a b ≤ 8 * (W * Kr * S) := by
            simpa [mul_assoc] using hbIn_le
          have hP_do : parDOut rest a b ≤ 2 * (W * Kr * S) := by
            have : 2 * Kr * S ≤ 2 * (W * Kr * S) := by
              have := Nat.mul_le_mul_left 2 hWKrS; linarith
            omega
          have hP_eo : parEOut rest a b ≤ 2 * (W * Kr * S) := by
            have : 2 * Kr * S ≤ 2 * (W * Kr * S) := by
              have := Nat.mul_le_mul_left 2 hWKrS; linarith
            omega
          have hP_di : parDIn w₁ rest a b ≤ 23 * (W * Kr * Ki * S) := by
            simpa [mul_assoc] using hdIn_le
          have hP_ei : parEIn w₁ rest a b ≤ 23 * (W * Kr * Ki * S) := by
            simpa [mul_assoc] using heIn_le
          have hd_le30 : parDParam ((w₁ + 1) :: rest) a b ≤ 30 * (W * Kr * Ki * S) := by
            rw [parDParam_succ_cons]
            apply max_le
            · have hsc := hKi_scale 7; omega
            · have hsc := hKi_scale 14; omega
          have hK_eq : K_par ((w₁ + 1) :: rest) * S = 128 * (W * Kr * Ki * S) := by
            rw [K_par_succ_cons]; dsimp only [W, Kr, Ki]; ring
          refine ⟨?_, ?_, ?_⟩
          · rw [hK_eq]
            exact le_trans hd_le30 (Nat.mul_le_mul_right _ (by omega))
          · rw [hK_eq, parEParam_succ_cons]
            have hmax : max (parEOut rest a b) (parBIn w₁ rest a b) ≤ 8 * (W * Kr * S) :=
              max_le (by omega) hP_bi
            have hsc := hKi_scale 13
            omega
          · rw [hK_eq, parEMax_succ_cons]
            apply max_le
            · unfold parEStep
              have hsc := hKi_scale 33
              omega
            · apply max_le
              · have h1 := hIn.2.2
                have h2 : Ki * (parAIn w₁ rest a b + parBInP w₁ rest a b + 2) ≤
                    23 * (W * Kr * Ki * S) := by
                  have hmul := Nat.mul_le_mul_left Ki hSin_le
                  have heq : Ki * (23 * W * Kr * S) = 23 * (W * Kr * Ki * S) := by ring
                  omega
                have hsc := hKi_scale 14
                have hci : parCIn w₁ rest a b c = a + 3 * parRExp w₁ rest a b + parDIn w₁ rest a b + c + 6 := rfl
                omega
              · have h1 := hOut.2.2
                have h2 : Kr * ((a + 1) + (b + 1) + 2) ≤ 2 * (W * Kr * S) := by
                  have hKr2S : Kr * ((a + 1) + (b + 1) + 2) ≤ Kr * (2 * S) :=
                    Nat.mul_le_mul_left Kr hS2_le
                  have hEq : Kr * (2 * S) = 2 * (Kr * S) := by ring
                  omega
                have hsc := hKi_scale 7
                have hlo : parLamOut w₁ rest a b lam = lam + parRExp w₁ rest a b + 1 := rfl
                omega

lemma parDepthExp_le_three_K_par (ws : List ℕ) : parDepthExp ws ≤ 3 * K_par ws + 8 := by
  have h := (parParams_le_K_par ws 0 1 0 0).2.2
  simpa [parDepthExp, mul_comm] using h

/-- **Lemma 10.3(2):** `K_par (w :: rest) ≤ (128 * (w + 1)) ^ w * K_par rest ^ (w + 1)`. -/
theorem K_par_cons_le (w : ℕ) (rest : List ℕ) :
    K_par (w :: rest) ≤ (128 * (w + 1)) ^ w * (K_par rest) ^ (w + 1) := by
  induction w with
  | zero => simp
  | succ w₁ ih =>
      rw [K_par_succ_cons]
      have hbase : 128 * (w₁ + 1) ≤ 128 * (w₁ + 2) := by omega
      have hpow : (128 * (w₁ + 1)) ^ w₁ ≤ (128 * (w₁ + 2)) ^ w₁ :=
        Nat.pow_le_pow_left hbase w₁
      calc 128 * (w₁ + 1) * K_par rest * K_par (w₁ :: rest)
          ≤ 128 * (w₁ + 2) * K_par rest * ((128 * (w₁ + 1)) ^ w₁ * (K_par rest) ^ (w₁ + 1)) := by
              exact Nat.mul_le_mul (Nat.mul_le_mul_right _ hbase) ih
        _ ≤ 128 * (w₁ + 2) * K_par rest * ((128 * (w₁ + 2)) ^ w₁ * (K_par rest) ^ (w₁ + 1)) := by
              exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hpow)
        _ = (128 * (w₁ + 2)) ^ (w₁ + 1) * (K_par rest) ^ (w₁ + 2) := by
              rw [pow_succ', pow_succ']; ring

/-- **Lemma 10.3(3a):** 1-round parallel `[d]`: `K_par [d] ≤ (256 * (d + 1)) ^ (d + 1)` and
`parDepthExp [d] ≤ (256 * (d + 1)) ^ (d + 2)`. -/
theorem K_par_singleton_le (d : ℕ) : K_par [d] ≤ (256 * (d + 1)) ^ (d + 1) := by
  have h := K_par_cons_le d []
  rw [K_par_nil] at h
  have h256 : (128 * (d + 1)) ^ d * 2 ^ (d + 1) = 2 * (256 * (d + 1)) ^ d := by
    calc (128 * (d + 1)) ^ d * 2 ^ (d + 1)
        = (128 * (d + 1)) ^ d * (2 * 2 ^ d) := by rw [pow_succ']
      _ = 2 * ((128 * (d + 1)) ^ d * 2 ^ d) := by ring
      _ = 2 * (128 * (d + 1) * 2) ^ d := by rw [← mul_pow]
      _ = 2 * (256 * (d + 1)) ^ d := by congr 2; ring
  rw [h256] at h
  calc K_par [d] ≤ 2 * (256 * (d + 1)) ^ d := h
    _ ≤ (256 * (d + 1)) * (256 * (d + 1)) ^ d := Nat.mul_le_mul_right _ (by omega)
    _ = (256 * (d + 1)) ^ (d + 1) := (pow_succ' _ d).symm

theorem parDepthExp_singleton_le (d : ℕ) : parDepthExp [d] ≤ (256 * (d + 1)) ^ (d + 2) := by
  have h1 := parDepthExp_le_three_K_par [d]
  have h2 := two_le_K_par [d]
  have h3 := K_par_singleton_le d
  calc parDepthExp [d] ≤ 3 * K_par [d] + 8 := h1
    _ ≤ 11 * K_par [d] := by omega
    _ ≤ (256 * (d + 1)) * (256 * (d + 1)) ^ (d + 1) := Nat.mul_le_mul (by omega) h3
    _ = (256 * (d + 1)) ^ (d + 2) := (pow_succ' _ (d + 1)).symm

/-- **Lemma 10.3(3b):** 1-round-adaptive `[1, d]`: `parDepthExp [1, d] ≤ (256 * (d + 1)) ^ (2 * d + 4)`. -/
theorem parDepthExp_one_adaptive_le (d : ℕ) :
    parDepthExp [1, d] ≤ (256 * (d + 1)) ^ (2 * d + 4) := by
  have hK : K_par [1, d] ≤ (256 * (d + 1)) ^ (2 * d + 3) := by
    rw [K_par_succ_cons, K_par_zero_cons]
    have h1 := K_par_singleton_le d
    calc 128 * 1 * K_par [d] * K_par [d]
        ≤ (256 * (d + 1)) * (256 * (d + 1)) ^ (d + 1) * (256 * (d + 1)) ^ (d + 1) := by
            exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) h1) h1
      _ = (256 * (d + 1)) ^ (2 * d + 3) := by
            rw [mul_assoc, ← pow_add, ← pow_succ']
            congr 1; omega
  have h1 := parDepthExp_le_three_K_par [1, d]
  have h2 := two_le_K_par [1, d]
  calc parDepthExp [1, d] ≤ 3 * K_par [1, d] + 8 := h1
    _ ≤ 11 * K_par [1, d] := by omega
    _ ≤ (256 * (d + 1)) * (256 * (d + 1)) ^ (2 * d + 3) := Nat.mul_le_mul (by omega) hK
    _ = (256 * (d + 1)) ^ (2 * d + 4) := (pow_succ' _ (2 * d + 3)).symm

/-- **Lemma 10.3(3c):** Constant-width Round 1 `[c₁, d]`:
`parDepthExp [c₁, d] ≤ (256 * (c₁ + d + 1)) ^ ((c₁ + 1) * (d + 2))`. -/
theorem parDepthExp_pair_le (c₁ d : ℕ) :
    parDepthExp [c₁, d] ≤ (256 * (c₁ + d + 1)) ^ ((c₁ + 1) * (d + 2)) := by
  set B := 256 * (c₁ + d + 1)
  have hKd : K_par [d] ≤ B ^ (d + 1) :=
    le_trans (K_par_singleton_le d) (Nat.pow_le_pow_left (by omega) (d + 1))
  have hK : K_par [c₁, d] ≤ B ^ (c₁ + (c₁ + 1) * (d + 1)) := by
    have h1 := K_par_cons_le c₁ [d]
    have h2 : (128 * (c₁ + 1)) ^ c₁ ≤ B ^ c₁ := Nat.pow_le_pow_left (by omega) c₁
    have h3 : (K_par [d]) ^ (c₁ + 1) ≤ (B ^ (d + 1)) ^ (c₁ + 1) := Nat.pow_le_pow_left hKd (c₁ + 1)
    calc K_par [c₁, d] ≤ (128 * (c₁ + 1)) ^ c₁ * (K_par [d]) ^ (c₁ + 1) := h1
      _ ≤ B ^ c₁ * (B ^ (d + 1)) ^ (c₁ + 1) := Nat.mul_le_mul h2 h3
      _ = B ^ (c₁ + (c₁ + 1) * (d + 1)) := by rw [← pow_mul, ← pow_add, mul_comm (d + 1)]
  have h1 := parDepthExp_le_three_K_par [c₁, d]
  have h2 := two_le_K_par [c₁, d]
  calc parDepthExp [c₁, d] ≤ 3 * K_par [c₁, d] + 8 := h1
    _ ≤ 11 * K_par [c₁, d] := by omega
    _ ≤ B * B ^ (c₁ + (c₁ + 1) * (d + 1)) := Nat.mul_le_mul (by omega) hK
    _ = B ^ ((c₁ + 1) * (d + 2)) := by
          rw [← pow_succ']; congr 1; ring

/-- **Lemma 10.3(3d):** General `k`-round parallel `List.replicate k d`:
`K_par (List.replicate k d) ≤ (256 * (d + 1)) ^ (2 * (d + 1) ^ k - 1)` and
`parDepthExp (List.replicate k d) ≤ (256 * (d + 1)) ^ (2 * (d + 1) ^ k)`. -/
theorem K_par_replicate_le (k d : ℕ) :
    K_par (List.replicate k d) ≤ (256 * (d + 1)) ^ (2 * (d + 1) ^ k - 1) := by
  set B := 256 * (d + 1)
  induction k with
  | zero =>
      simp only [List.replicate_zero, K_par_nil, pow_zero]
      have : 2 * 1 - 1 = 1 := rfl
      rw [this, pow_one]; omega
  | succ k ih =>
      rw [List.replicate_succ]
      have h1 := K_par_cons_le d (List.replicate k d)
      have h2 : (128 * (d + 1)) ^ d ≤ B ^ d := Nat.pow_le_pow_left (by omega) d
      have h3 : (K_par (List.replicate k d)) ^ (d + 1) ≤
          (B ^ (2 * (d + 1) ^ k - 1)) ^ (d + 1) := Nat.pow_le_pow_left ih (d + 1)
      have hpos : 1 ≤ 2 * (d + 1) ^ k := by
        have : 1 ≤ (d + 1) ^ k := Nat.one_le_pow _ _ (by omega)
        omega
      have hexp : d + (2 * (d + 1) ^ k - 1) * (d + 1) = 2 * (d + 1) ^ (k + 1) - 1 := by
        have hsub : (2 * (d + 1) ^ k - 1) * (d + 1) + (d + 1) = 2 * (d + 1) ^ (k + 1) := by
          rw [pow_succ]
          zify [hpos]
          ring
        omega
      calc K_par (d :: List.replicate k d)
          ≤ (128 * (d + 1)) ^ d * (K_par (List.replicate k d)) ^ (d + 1) := h1
        _ ≤ B ^ d * (B ^ (2 * (d + 1) ^ k - 1)) ^ (d + 1) := Nat.mul_le_mul h2 h3
        _ = B ^ (d + (2 * (d + 1) ^ k - 1) * (d + 1)) := by rw [← pow_mul, ← pow_add]
        _ = B ^ (2 * (d + 1) ^ (k + 1) - 1) := by rw [hexp]

theorem parDepthExp_replicate_le (k d : ℕ) :
    parDepthExp (List.replicate k d) ≤ (256 * (d + 1)) ^ (2 * (d + 1) ^ k) := by
  set B := 256 * (d + 1)
  have h1 := parDepthExp_le_three_K_par (List.replicate k d)
  have h2 := two_le_K_par (List.replicate k d)
  have h3 := K_par_replicate_le k d
  have hpos : 1 ≤ 2 * (d + 1) ^ k := by
    have : 1 ≤ (d + 1) ^ k := Nat.one_le_pow _ _ (by omega)
    omega
  calc parDepthExp (List.replicate k d) ≤ 3 * K_par (List.replicate k d) + 8 := h1
    _ ≤ 11 * K_par (List.replicate k d) := by omega
    _ ≤ B * B ^ (2 * (d + 1) ^ k - 1) := Nat.mul_le_mul (by omega) h3
    _ = B ^ ((2 * (d + 1) ^ k - 1) + 1) := (pow_succ' _ _).symm
    _ = B ^ (2 * (d + 1) ^ k) := by congr 1; omega

/-! ## 3. Base-`β` Step-1 / Step-2 Quantities and Inequalities -/

/-- Parallel step hypotheses at level `(w₁ + 1) :: rest`. -/
structure ParStepHyp (N u bCell wEff C w₁ : ℕ) (rest : List ℕ)
    (kC T' a b c lam β : ℕ) (Λ₀ : ℝ) : Prop where
  hN : 16 ≤ N
  hC : 1 ≤ C
  hT' : 1 ≤ T'
  hβ1 : 1000000 ≤ β
  hw24 : 24 ≤ wEff
  hbCell_le : bCell ≤ wEff
  hlogS_le : 2 * Nat.clog 2 (C * N + 1) ≤ wEff
  hβwEff : wEff ≤ β
  hβT : 1000000 * 21 ^ (((w₁ + 1) :: rest).sum) * T' ≤ β
  hΛ₀ : 1 ≤ Λ₀
  hβN : β ^ parEMax ((w₁ + 1) :: rest) a b c lam ≤ N
  hβU : (N : ℝ) * (C : ℝ) ^ (kC + ((w₁ + 1) :: rest).sum) * Λ₀ *
    (β : ℝ) ^ parEMax ((w₁ + 1) :: rest) a b c lam ≤ (2 : ℝ) ^ u

def parRL (w₁ : ℕ) (rest : List ℕ) (a b β : ℕ) : ℕ := β ^ parRExp w₁ rest a b
def parNStage (N w₁ : ℕ) (rest : List ℕ) (a b β : ℕ) : ℕ := N / β ^ parBIn w₁ rest a b
def parSBurst (N w₁ : ℕ) (rest : List ℕ) (a b β : ℕ) : ℕ :=
  N / (8 * parRL w₁ rest a b β * β ^ (parDIn w₁ rest a b + 3))
def parNOut (N' : ℕ) : ℕ := (N' - 1) / 2
def parKOut (rest : List ℕ) (a b β : ℕ) : ℕ := β ^ parEOut rest a b
def parDMax (N w₁ : ℕ) (rest : List ℕ) (T' a b β : ℕ) : ℕ :=
  20 * T' * parRL w₁ rest a b β * parNStage N w₁ rest a b β
def parFMax (N w₁ : ℕ) (rest : List ℕ) (a b β N' : ℕ) : ℕ :=
  N' / (20 * parRL w₁ rest a b β * parNStage N w₁ rest a b β)
noncomputable def parEpsBurst (w₁ : ℕ) (rest : List ℕ) (a b β : ℕ) (ρ : ℝ) : ℝ :=
  ρ / (4 * ((parRL w₁ rest a b β + 1 : ℕ) : ℝ) ^ 2)
noncomputable def parP1 (w₁ : ℕ) (rest : List ℕ) (a b β : ℕ) (ρ : ℝ) : ℝ :=
  parCollapseP1 w₁ (parRL w₁ rest a b β) ρ
noncomputable def parBOut (N wEff w₁ : ℕ) (rest : List ℕ) (T' a b β : ℕ) (ρ : ℝ) (B : ℕ) : ℕ :=
  Nat.ceil (8 * parP1 w₁ rest a b β ρ * ((T' * N : ℕ) : ℝ) * (wEff : ℝ) +
    ((parRL w₁ rest a b β + 1 : ℕ) : ℝ) * (B : ℝ) +
    3 * (parDMax N w₁ rest T' a b β : ℝ) * (wEff : ℝ) + 5 * (wEff : ℝ))
noncomputable def parRhoIn (w₁ : ℕ) (rest : List ℕ) (a b β : ℕ) (ρ : ℝ) : ℝ :=
  parEpsBurst w₁ rest a b β ρ / (512 * (parRL w₁ rest a b β : ℝ) * (β : ℝ) ^ 4)
noncomputable def parUTarget (N wEff C w₁ : ℕ) (rest : List ℕ) (a b β : ℕ) (ρ uCard : ℝ) : ℝ :=
  (parEpsBurst w₁ rest a b β ρ / ((w₁ + 1 : ℕ) : ℝ)) * (parSBurst N w₁ rest a b β : ℝ) /
    (128 * ((C * N : ℕ) : ℝ) * (wEff : ℝ)) * uCard

section StepInequalities

variable {N u bCell wEff C w₁ : ℕ} {rest : List ℕ} {kC T' a b c lam β : ℕ} {Λ₀ : ℝ}

private lemma le_pow_twentyone : ∀ n : ℕ, n ≤ 21 ^ n
  | 0 => by norm_num
  | n + 1 => by
      have ih := le_pow_twentyone n
      have h1 : 1 ≤ 21 ^ n := Nat.one_le_pow _ _ (by omega)
      rw [pow_succ']
      omega

theorem par_W_le_beta (h : ParStepHyp N u bCell wEff C w₁ rest kC T' a b c lam β Λ₀) :
    w₁ + 1 ≤ β := by
  have hs : w₁ + 1 ≤ ((w₁ + 1) :: rest).sum := by simp
  have hp : ((w₁ + 1) :: rest).sum ≤ 21 ^ (((w₁ + 1) :: rest).sum) := le_pow_twentyone _
  have h1 : 1 ≤ 1000000 * T' := by have := h.hT'; omega
  have hmul : 21 ^ (((w₁ + 1) :: rest).sum) ≤ 1000000 * 21 ^ (((w₁ + 1) :: rest).sum) * T' := by
    calc 21 ^ (((w₁ + 1) :: rest).sum) = 21 ^ (((w₁ + 1) :: rest).sum) * 1 := (mul_one _).symm
      _ ≤ 21 ^ (((w₁ + 1) :: rest).sum) * (1000000 * T') := Nat.mul_le_mul_left _ h1
      _ = 1000000 * 21 ^ (((w₁ + 1) :: rest).sum) * T' := by ring
  exact le_trans hs (le_trans hp (le_trans hmul h.hβT))

theorem par_hβT_in (h : ParStepHyp N u bCell wEff C w₁ rest kC T' a b c lam β Λ₀) :
    1000000 * 21 ^ ((w₁ :: rest).sum) * (21 * T') ≤ β := by
  have hsum : ((w₁ + 1) :: rest).sum = (w₁ :: rest).sum + 1 := by simp; omega
  have heq : 1000000 * 21 ^ ((w₁ :: rest).sum) * (21 * T') =
      1000000 * 21 ^ (((w₁ + 1) :: rest).sum) * T' := by
    rw [hsum, pow_succ]; ring
  rw [heq]; exact h.hβT

theorem par_hβT_out (h : ParStepHyp N u bCell wEff C w₁ rest kC T' a b c lam β Λ₀) :
    1000000 * 21 ^ (rest.sum) * (4 * T') ≤ β := by
  have hle : rest.sum ≤ (w₁ :: rest).sum := by simp
  have hpow : 21 ^ rest.sum ≤ 21 ^ (w₁ :: rest).sum := Nat.pow_le_pow_right (by omega) hle
  calc 1000000 * 21 ^ rest.sum * (4 * T')
      ≤ 1000000 * 21 ^ (w₁ :: rest).sum * (21 * T') :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 1000000 hpow) (by omega)
    _ ≤ β := par_hβT_in h

theorem par_hβT_base (h : ParStepHyp N u bCell wEff C w₁ rest kC T' a b c lam β Λ₀) :
    1000000 * T' ≤ β := by
  have h1 : 1 ≤ 21 ^ (((w₁ + 1) :: rest).sum) := Nat.one_le_pow _ _ (by omega)
  calc 1000000 * T' = 1000000 * 1 * T' := by ring
    _ ≤ 1000000 * 21 ^ (((w₁ + 1) :: rest).sum) * T' :=
        Nat.mul_le_mul_right T' (Nat.mul_le_mul_left 1000000 h1)
    _ ≤ β := h.hβT

theorem par_hβN_step (h : ParStepHyp N u bCell wEff C w₁ rest kC T' a b c lam β Λ₀) :
    β ^ parEStep w₁ rest a b c lam ≤ N :=
  le_trans (Nat.pow_le_pow_right (by have := h.hβ1; omega) (parEStep_le_parEMax w₁ rest a b c lam)) h.hβN

theorem par_hβU_step (h : ParStepHyp N u bCell wEff C w₁ rest kC T' a b c lam β Λ₀) :
    (N : ℝ) * (C : ℝ) ^ (kC + ((w₁ + 1) :: rest).sum) * Λ₀ *
      (β : ℝ) ^ parEStep w₁ rest a b c lam ≤ (2 : ℝ) ^ u := by
  have hβ1R : (1 : ℝ) ≤ (β : ℝ) := by have := h.hβ1; exact_mod_cast (show 1 ≤ β by omega)
  have hpow := pow_le_pow_right₀ hβ1R (parEStep_le_parEMax w₁ rest a b c lam)
  have hnn : 0 ≤ (N : ℝ) * (C : ℝ) ^ (kC + ((w₁ + 1) :: rest).sum) * Λ₀ := by
    have := h.hΛ₀; positivity
  exact le_trans (mul_le_mul_of_nonneg_left hpow hnn) h.hβU

theorem par_hβN_in (h : ParStepHyp N u bCell wEff C w₁ rest kC T' a b c lam β Λ₀) :
    β ^ parEMax (w₁ :: rest) (parAIn w₁ rest a b) (parBInP w₁ rest a b)
      (parCIn w₁ rest a b c) lam ≤ N :=
  le_trans (Nat.pow_le_pow_right (by have := h.hβ1; omega) (parEMax_in_le_parEMax w₁ rest a b c lam)) h.hβN

theorem par_hβU_in (h : ParStepHyp N u bCell wEff C w₁ rest kC T' a b c lam β Λ₀) :
    (N : ℝ) * (C : ℝ) ^ ((kC + 1) + (w₁ :: rest).sum) * Λ₀ *
      (β : ℝ) ^ parEMax (w₁ :: rest) (parAIn w₁ rest a b) (parBInP w₁ rest a b)
        (parCIn w₁ rest a b c) lam ≤ (2 : ℝ) ^ u := by
  have hβ1R : (1 : ℝ) ≤ (β : ℝ) := by have := h.hβ1; exact_mod_cast (show 1 ≤ β by omega)
  have hpow := pow_le_pow_right₀ hβ1R (parEMax_in_le_parEMax w₁ rest a b c lam)
  have hnn : 0 ≤ (N : ℝ) * (C : ℝ) ^ (kC + ((w₁ + 1) :: rest).sum) * Λ₀ := by
    have := h.hΛ₀; positivity
  rw [show (kC + 1) + (w₁ :: rest).sum = kC + ((w₁ + 1) :: rest).sum by simp; omega]
  exact le_trans (mul_le_mul_of_nonneg_left hpow hnn) h.hβU

theorem par_hβN_out (h : ParStepHyp N u bCell wEff C w₁ rest kC T' a b c lam β Λ₀) :
    β ^ parEMax rest (a + 1) (b + 1) c (parLamOut w₁ rest a b lam) ≤ N :=
  le_trans (Nat.pow_le_pow_right (by have := h.hβ1; omega) (parEMax_out_le_parEMax w₁ rest a b c lam)) h.hβN

theorem par_hβU_out (h : ParStepHyp N u bCell wEff C w₁ rest kC T' a b c lam β Λ₀) :
    (N : ℝ) * (C : ℝ) ^ (kC + rest.sum) * Λ₀ *
      (β : ℝ) ^ parEMax rest (a + 1) (b + 1) c (parLamOut w₁ rest a b lam) ≤ (2 : ℝ) ^ u := by
  have hβ1R : (1 : ℝ) ≤ (β : ℝ) := by have := h.hβ1; exact_mod_cast (show 1 ≤ β by omega)
  have hC1R : (1 : ℝ) ≤ (C : ℝ) := by exact_mod_cast h.hC
  have hCpow : (C : ℝ) ^ (kC + rest.sum) ≤ (C : ℝ) ^ (kC + ((w₁ + 1) :: rest).sum) :=
    pow_le_pow_right₀ hC1R (by simp)
  have hpow := pow_le_pow_right₀ hβ1R (parEMax_out_le_parEMax w₁ rest a b c lam)
  have hΛ₀ : 0 ≤ Λ₀ := by linarith [h.hΛ₀]
  calc (N : ℝ) * (C : ℝ) ^ (kC + rest.sum) * Λ₀ *
        (β : ℝ) ^ parEMax rest (a + 1) (b + 1) c (parLamOut w₁ rest a b lam)
      ≤ (N : ℝ) * (C : ℝ) ^ (kC + ((w₁ + 1) :: rest).sum) * Λ₀ *
        (β : ℝ) ^ parEMax ((w₁ + 1) :: rest) a b c lam := by gcongr
    _ ≤ (2 : ℝ) ^ u := h.hβU

private theorem pow_le_N_of_le_parEStep
    (h : ParStepHyp N u bCell wEff C w₁ rest kC T' a b c lam β Λ₀) {k : ℕ}
    (hk : k ≤ parEStep w₁ rest a b c lam) : β ^ k ≤ N :=
  le_trans (Nat.pow_le_pow_right (by have := h.hβ1; omega) hk) (par_hβN_step h)

private theorem mul_C_pow_le_two_pow_u_of_le_parEStep
    (h : ParStepHyp N u bCell wEff C w₁ rest kC T' a b c lam β Λ₀) {k : ℕ}
    (hk : k ≤ parEStep w₁ rest a b c lam) : N * C ^ (kC + 1) * β ^ k ≤ 2 ^ u := by
  have hβ1R : (1 : ℝ) ≤ (β : ℝ) := by have := h.hβ1; exact_mod_cast (show 1 ≤ β by omega)
  have hC1R : (1 : ℝ) ≤ (C : ℝ) := by exact_mod_cast h.hC
  have hreal : ((N * C ^ (kC + 1) * β ^ k : ℕ) : ℝ) ≤ ((2 ^ u : ℕ) : ℝ) := by
    push_cast
    calc (N : ℝ) * (C : ℝ) ^ (kC + 1) * (β : ℝ) ^ k
        = (N : ℝ) * (C : ℝ) ^ (kC + 1) * 1 * (β : ℝ) ^ k := by ring
      _ ≤ (N : ℝ) * (C : ℝ) ^ (kC + ((w₁ + 1) :: rest).sum) * Λ₀ *
          (β : ℝ) ^ parEStep w₁ rest a b c lam := by
          have hCpow : (C : ℝ) ^ (kC + 1) ≤ (C : ℝ) ^ (kC + ((w₁ + 1) :: rest).sum) :=
            pow_le_pow_right₀ hC1R (by simp; omega)
          have hβpow : (β : ℝ) ^ k ≤ (β : ℝ) ^ parEStep w₁ rest a b c lam :=
            pow_le_pow_right₀ hβ1R hk
          have hΛ : (1 : ℝ) ≤ Λ₀ := h.hΛ₀
          gcongr
      _ ≤ (2 : ℝ) ^ u := par_hβU_step h
  exact_mod_cast hreal

theorem par_sq_CN_succ_le_two_pow_wEff
    (h : ParStepHyp N u bCell wEff C w₁ rest kC T' a b c lam β Λ₀) :
    (C * N + 1) ^ 2 ≤ 2 ^ wEff := by
  have h1 : C * N + 1 ≤ 2 ^ Nat.clog 2 (C * N + 1) := Nat.le_pow_clog (by norm_num) (C * N + 1)
  calc (C * N + 1) ^ 2 ≤ (2 ^ Nat.clog 2 (C * N + 1)) ^ 2 := Nat.pow_le_pow_left h1 2
    _ = 2 ^ (2 * Nat.clog 2 (C * N + 1)) := by rw [← pow_mul, mul_comm]
    _ ≤ 2 ^ wEff := Nat.pow_le_pow_right (by norm_num) h.hlogS_le

theorem par_rL_pos (h : ParStepHyp N u bCell wEff C w₁ rest kC T' a b c lam β Λ₀) :
    1 ≤ parRL w₁ rest a b β :=
  Nat.one_le_pow _ _ (by have := h.hβ1; omega)

private theorem nat_le_two_mul_div {n m : ℕ} (hm : 0 < m) (hmn : m ≤ n) : n ≤ 2 * m * (n / m) := by
  have hq : 1 ≤ n / m := Nat.div_pos hmn hm
  have hlt : n < m * (n / m + 1) := by
    have := Nat.div_add_mod n m; have := Nat.mod_lt n hm; nlinarith
  nlinarith

theorem par_nStage_bounds (h : ParStepHyp N u bCell wEff C w₁ rest kC T' a b c lam β Λ₀) :
    1 ≤ parNStage N w₁ rest a b β ∧
    (N : ℝ) / (β : ℝ) ^ parBInP w₁ rest a b ≤ (parNStage N w₁ rest a b β : ℝ) ∧
    (N : ℝ) / (2 * (β : ℝ) ^ parBIn w₁ rest a b) ≤ (parNStage N w₁ rest a b β : ℝ) ∧
    parNStage N w₁ rest a b β * β ^ parBIn w₁ rest a b ≤ N ∧
    parNStage N w₁ rest a b β ≤ N := by
  have hβpos : 0 < β := by have := h.hβ1; omega
  have hm_pos : 0 < β ^ parBIn w₁ rest a b := pow_pos hβpos _
  have hm_le : β ^ parBIn w₁ rest a b ≤ N := pow_le_N_of_le_parEStep h (by unfold parEStep; omega)
  have h1 : 1 ≤ parNStage N w₁ rest a b β := Nat.div_pos hm_le hm_pos
  have h2nat : N ≤ 2 * β ^ parBIn w₁ rest a b * parNStage N w₁ rest a b β :=
    nat_le_two_mul_div hm_pos hm_le
  have hβR : (0 : ℝ) < (β : ℝ) := by exact_mod_cast hβpos
  have h3 : (N : ℝ) / (2 * (β : ℝ) ^ parBIn w₁ rest a b) ≤ (parNStage N w₁ rest a b β : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    have h2R : (N : ℝ) ≤ 2 * (β : ℝ) ^ parBIn w₁ rest a b * (parNStage N w₁ rest a b β : ℝ) := by
      exact_mod_cast h2nat
    linarith
  have h2 : (N : ℝ) / (β : ℝ) ^ parBInP w₁ rest a b ≤ (parNStage N w₁ rest a b β : ℝ) := by
    refine le_trans ?_ h3
    apply div_le_div_of_nonneg_left (Nat.cast_nonneg N) (by positivity)
    show 2 * (β : ℝ) ^ parBIn w₁ rest a b ≤ (β : ℝ) ^ (parBIn w₁ rest a b + 1)
    rw [pow_succ']
    have hβ2 : (2 : ℝ) ≤ (β : ℝ) := by have := h.hβ1; exact_mod_cast (show 2 ≤ β by omega)
    nlinarith [pow_nonneg hβR.le (parBIn w₁ rest a b)]
  exact ⟨h1, h2, h3, Nat.div_mul_le_self N _, Nat.div_le_self N _⟩

theorem par_sBurst_bounds (h : ParStepHyp N u bCell wEff C w₁ rest kC T' a b c lam β Λ₀) :
    1 ≤ parSBurst N w₁ rest a b β ∧
    (N : ℝ) / (16 * (β : ℝ) ^ (parRExp w₁ rest a b + parDIn w₁ rest a b + 3)) ≤
      (parSBurst N w₁ rest a b β : ℝ) ∧
    parSBurst N w₁ rest a b β ≤ C * N ∧
    8 * parRL w₁ rest a b β * β ^ (parDIn w₁ rest a b + 3) * parSBurst N w₁ rest a b β ≤ N := by
  have hβpos : 0 < β := by have := h.hβ1; omega
  have hm_eq : 8 * parRL w₁ rest a b β * β ^ (parDIn w₁ rest a b + 3) =
      8 * β ^ (parRExp w₁ rest a b + parDIn w₁ rest a b + 3) := by
    unfold parRL; rw [pow_add]; ring
  have hm_pos : 0 < 8 * parRL w₁ rest a b β * β ^ (parDIn w₁ rest a b + 3) := by
    rw [hm_eq]; positivity
  have hm_le : 8 * parRL w₁ rest a b β * β ^ (parDIn w₁ rest a b + 3) ≤ N := by
    rw [hm_eq]
    calc 8 * β ^ (parRExp w₁ rest a b + parDIn w₁ rest a b + 3)
        ≤ β * β ^ (parRExp w₁ rest a b + parDIn w₁ rest a b + 3) :=
          Nat.mul_le_mul_right _ (by have := h.hβ1; omega)
      _ = β ^ (parRExp w₁ rest a b + parDIn w₁ rest a b + 4) := by rw [← pow_succ']
      _ ≤ N := pow_le_N_of_le_parEStep h (by unfold parEStep; omega)
  have h1 : 1 ≤ parSBurst N w₁ rest a b β := Nat.div_pos hm_le hm_pos
  have h2nat : N ≤ 16 * β ^ (parRExp w₁ rest a b + parDIn w₁ rest a b + 3) *
      parSBurst N w₁ rest a b β := by
    have htmp : N ≤ 2 * (8 * parRL w₁ rest a b β * β ^ (parDIn w₁ rest a b + 3)) *
        parSBurst N w₁ rest a b β := nat_le_two_mul_div hm_pos hm_le
    rw [hm_eq] at htmp; linarith
  have h2 : (N : ℝ) / (16 * (β : ℝ) ^ (parRExp w₁ rest a b + parDIn w₁ rest a b + 3)) ≤
      (parSBurst N w₁ rest a b β : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    have h2R : (N : ℝ) ≤ 16 * (β : ℝ) ^ (parRExp w₁ rest a b + parDIn w₁ rest a b + 3) *
        (parSBurst N w₁ rest a b β : ℝ) := by exact_mod_cast h2nat
    linarith
  exact ⟨h1, h2, le_trans (Nat.div_le_self N _) (Nat.le_mul_of_pos_left N (by have := h.hC; omega)),
    Nat.mul_div_le N _⟩

theorem par_nOut_bounds (h : ParStepHyp N u bCell wEff C w₁ rest kC T' a b c lam β Λ₀) {N' : ℕ}
    (hN'_lo : (N : ℝ) / (β : ℝ) ^ b ≤ (N' : ℝ)) (hN'_hi : N' ≤ N) :
    (N : ℝ) / (β : ℝ) ^ (b + 1) ≤ (parNOut N' : ℝ) ∧
    parNOut N' ≤ N ∧
    T' * N' < 4 * T' * parNOut N' ∧
    1 ≤ parNOut N' := by
  have hβpos : 0 < β := by have := h.hβ1; omega
  have hβR : (0 : ℝ) < (β : ℝ) := by exact_mod_cast hβpos
  have hb_exp : b + 10 ≤ parEStep w₁ rest a b c lam := by
    have := parBIn_ge_eOut w₁ rest a b; unfold parEStep; omega
  have hN_ge : β ^ b * β ^ 10 ≤ N := by rw [← pow_add]; exact pow_le_N_of_le_parEStep h hb_exp
  have hN'_ge_5 : 5 ≤ N' := by
    have h1 : (β : ℝ) ^ 10 ≤ (N : ℝ) / (β : ℝ) ^ b := by
      rw [le_div_iff₀ (by positivity)]
      have : (β : ℝ) ^ b * (β : ℝ) ^ 10 ≤ (N : ℝ) := by exact_mod_cast hN_ge
      linarith
    have h3 : β ^ 10 ≤ N' := by exact_mod_cast (le_trans h1 hN'_lo)
    have h4 : 5 ≤ β ^ 10 := le_trans (by have := h.hβ1; omega : 5 ≤ β)
      (by simpa [pow_one] using Nat.pow_le_pow_right hβpos (by omega : 1 ≤ 10))
    omega
  have h4 : 1 ≤ parNOut N' := by unfold parNOut; omega
  have h2 : parNOut N' ≤ N := by unfold parNOut; omega
  have hN'_le_3 : N' ≤ 3 * parNOut N' := by unfold parNOut; omega
  have h3 : T' * N' < 4 * T' * parNOut N' := by
    have hT' : 0 < T' := by have := h.hT'; omega
    calc T' * N' < T' * (4 * parNOut N') := Nat.mul_lt_mul_of_pos_left (by omega) hT'
      _ = 4 * T' * parNOut N' := by ring
  have h1 : (N : ℝ) / (β : ℝ) ^ (b + 1) ≤ (parNOut N' : ℝ) := by
    have h3R : (N' : ℝ) ≤ 3 * (parNOut N' : ℝ) := by exact_mod_cast hN'_le_3
    have hβ3 : (3 : ℝ) ≤ (β : ℝ) := by have := h.hβ1; exact_mod_cast (show 3 ≤ β by omega)
    have hN_le : (N : ℝ) ≤ (N' : ℝ) * (β : ℝ) ^ b := (div_le_iff₀ (by positivity)).mp hN'_lo
    rw [div_le_iff₀ (by positivity), pow_succ']
    calc (N : ℝ) ≤ (N' : ℝ) * (β : ℝ) ^ b := hN_le
      _ ≤ (3 * (parNOut N' : ℝ)) * (β : ℝ) ^ b := mul_le_mul_of_nonneg_right h3R (by positivity)
      _ ≤ ((β : ℝ) * (parNOut N' : ℝ)) * (β : ℝ) ^ b := by gcongr
      _ = (parNOut N' : ℝ) * ((β : ℝ) * (β : ℝ) ^ b) := by ring
  exact ⟨h1, h2, h3, h4⟩

theorem par_epsBurst_bounds (h : ParStepHyp N u bCell wEff C w₁ rest kC T' a b c lam β Λ₀) {ρ : ℝ}
    (hρ_lo : (β : ℝ)⁻¹ ^ a ≤ ρ) :
    0 < parEpsBurst w₁ rest a b β ρ ∧
    parEpsBurst w₁ rest a b β ρ ≤ ρ / 2 ∧
    1 / (16 * (β : ℝ) ^ (a + 2 * parRExp w₁ rest a b)) ≤ parEpsBurst w₁ rest a b β ρ := by
  have hβpos : (0 : ℝ) < (β : ℝ) := by have := h.hβ1; positivity
  have hρ_pos : 0 < ρ := lt_of_lt_of_le (by positivity) hρ_lo
  have hr1 : 1 ≤ parRL w₁ rest a b β := par_rL_pos h
  have hrR : (1 : ℝ) ≤ (parRL w₁ rest a b β : ℝ) := by exact_mod_cast hr1
  have hden_pos : (0 : ℝ) < 4 * ((parRL w₁ rest a b β + 1 : ℕ) : ℝ) ^ 2 := by positivity
  have hpos : 0 < parEpsBurst w₁ rest a b β ρ := div_pos hρ_pos hden_pos
  have hhalf : parEpsBurst w₁ rest a b β ρ ≤ ρ / 2 := by
    unfold parEpsBurst
    apply div_le_div_of_nonneg_left hρ_pos.le (by norm_num)
    have : (2 : ℝ) ≤ ((parRL w₁ rest a b β + 1 : ℕ) : ℝ) := by push_cast; linarith
    nlinarith
  have hge : 1 / (16 * (β : ℝ) ^ (a + 2 * parRExp w₁ rest a b)) ≤ parEpsBurst w₁ rest a b β ρ := by
    unfold parEpsBurst
    have hr_plus : ((parRL w₁ rest a b β + 1 : ℕ) : ℝ) ≤ 2 * (β : ℝ) ^ parRExp w₁ rest a b := by
      have : parRL w₁ rest a b β + 1 ≤ 2 * β ^ parRExp w₁ rest a b := by unfold parRL at hr1 ⊢; omega
      exact_mod_cast this
    have hden_le : 4 * ((parRL w₁ rest a b β + 1 : ℕ) : ℝ) ^ 2 ≤
        16 * (β : ℝ) ^ (2 * parRExp w₁ rest a b) := by
      calc 4 * ((parRL w₁ rest a b β + 1 : ℕ) : ℝ) ^ 2
          ≤ 4 * (2 * (β : ℝ) ^ parRExp w₁ rest a b) ^ 2 := by nlinarith
        _ = 16 * ((β : ℝ) ^ parRExp w₁ rest a b) ^ 2 := by ring
        _ = 16 * (β : ℝ) ^ (2 * parRExp w₁ rest a b) := by rw [← pow_mul']
    have hρ' : 1 ≤ ρ * (β : ℝ) ^ a := by
      rw [inv_pow] at hρ_lo
      have := mul_le_mul_of_nonneg_right hρ_lo (pow_nonneg hβpos.le a)
      rwa [inv_mul_cancel₀ (by positivity)] at this
    rw [div_le_div_iff₀ (by positivity) hden_pos]
    calc 1 * (4 * ((parRL w₁ rest a b β + 1 : ℕ) : ℝ) ^ 2)
        ≤ 16 * (β : ℝ) ^ (2 * parRExp w₁ rest a b) := by linarith
      _ = 1 * (16 * (β : ℝ) ^ (2 * parRExp w₁ rest a b)) := by ring
      _ ≤ (ρ * (β : ℝ) ^ a) * (16 * (β : ℝ) ^ (2 * parRExp w₁ rest a b)) :=
          mul_le_mul_of_nonneg_right hρ' (by positivity)
      _ = ρ * (16 * (β : ℝ) ^ (a + 2 * parRExp w₁ rest a b)) := by rw [pow_add]; ring
  exact ⟨hpos, hhalf, hge⟩

private theorem par_epsDivW_ge (h : ParStepHyp N u bCell wEff C w₁ rest kC T' a b c lam β Λ₀)
    {ρ : ℝ} (hρ_lo : (β : ℝ)⁻¹ ^ a ≤ ρ) :
    1 / (16 * (β : ℝ) ^ (a + 2 * parRExp w₁ rest a b + 1)) ≤
      parEpsBurst w₁ rest a b β ρ / ((w₁ + 1 : ℕ) : ℝ) := by
  obtain ⟨heps_pos, _, heps_ge⟩ := par_epsBurst_bounds h hρ_lo
  have hWβ : ((w₁ + 1 : ℕ) : ℝ) ≤ (β : ℝ) := by exact_mod_cast par_W_le_beta h
  have hWpos : (0 : ℝ) < ((w₁ + 1 : ℕ) : ℝ) := by positivity
  have hβpos : (0 : ℝ) < (β : ℝ) := by have := h.hβ1; positivity
  calc 1 / (16 * (β : ℝ) ^ (a + 2 * parRExp w₁ rest a b + 1))
      = (1 / (16 * (β : ℝ) ^ (a + 2 * parRExp w₁ rest a b))) / (β : ℝ) := by
          rw [pow_succ]; ring
    _ ≤ (1 / (16 * (β : ℝ) ^ (a + 2 * parRExp w₁ rest a b))) / ((w₁ + 1 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) hWpos hWβ
    _ ≤ parEpsBurst w₁ rest a b β ρ / ((w₁ + 1 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right heps_ge hWpos.le

theorem par_lemma101_4S_le (h : ParStepHyp N u bCell wEff C w₁ rest kC T' a b c lam β Λ₀) {ρ : ℝ}
    (hρ_lo : (β : ℝ)⁻¹ ^ a ≤ ρ) :
    4 * ((C * N : ℕ) : ℝ) / (parEpsBurst w₁ rest a b β ρ / ((w₁ + 1 : ℕ) : ℝ)) ≤ (2 : ℝ) ^ wEff := by
  obtain ⟨heps_pos, _, _⟩ := par_epsBurst_bounds h hρ_lo
  have hepsW_pos : 0 < parEpsBurst w₁ rest a b β ρ / ((w₁ + 1 : ℕ) : ℝ) := by positivity
  have hepsW_ge := par_epsDivW_ge h hρ_lo
  rw [div_le_iff₀ hepsW_pos]
  have h1 : 1 ≤ 16 * (β : ℝ) ^ (a + 2 * parRExp w₁ rest a b + 1) *
      (parEpsBurst w₁ rest a b β ρ / ((w₁ + 1 : ℕ) : ℝ)) := by
    have := (div_le_iff₀ (show (0 : ℝ) < 16 * (β : ℝ) ^ (a + 2 * parRExp w₁ rest a b + 1) by
      have := h.hβ1; positivity)).mp hepsW_ge
    linarith
  have h64 : 64 * β ^ (a + 2 * parRExp w₁ rest a b + 1) ≤ N := by
    calc 64 * β ^ (a + 2 * parRExp w₁ rest a b + 1)
        ≤ β * β ^ (a + 2 * parRExp w₁ rest a b + 1) :=
          Nat.mul_le_mul_right _ (by have := h.hβ1; omega)
      _ = β ^ (a + 2 * parRExp w₁ rest a b + 2) := by rw [← pow_succ']
      _ ≤ N := pow_le_N_of_le_parEStep h (by unfold parEStep; omega)
  have hN_le_CN : N ≤ C * N := Nat.le_mul_of_pos_left N (by have := h.hC; omega)
  have hsq : (C * N) * (64 * β ^ (a + 2 * parRExp w₁ rest a b + 1)) ≤ 2 ^ wEff := by
    calc (C * N) * (64 * β ^ (a + 2 * parRExp w₁ rest a b + 1))
        ≤ (C * N) * N := Nat.mul_le_mul_left _ h64
      _ ≤ (C * N) * (C * N) := Nat.mul_le_mul_left _ hN_le_CN
      _ ≤ (C * N + 1) ^ 2 := by nlinarith
      _ ≤ 2 ^ wEff := par_sq_CN_succ_le_two_pow_wEff h
  have hsqR : ((C * N : ℕ) : ℝ) * (64 * (β : ℝ) ^ (a + 2 * parRExp w₁ rest a b + 1)) ≤
      (2 : ℝ) ^ wEff := by exact_mod_cast hsq
  have hcancel : 4 * ((C * N : ℕ) : ℝ) * (16 * (β : ℝ) ^ (a + 2 * parRExp w₁ rest a b + 1)) ≤
      ((2 : ℝ) ^ wEff * (parEpsBurst w₁ rest a b β ρ / ((w₁ + 1 : ℕ) : ℝ))) *
        (16 * (β : ℝ) ^ (a + 2 * parRExp w₁ rest a b + 1)) := by
    calc 4 * ((C * N : ℕ) : ℝ) * (16 * (β : ℝ) ^ (a + 2 * parRExp w₁ rest a b + 1))
        ≤ (2 : ℝ) ^ wEff * 1 := by linarith
      _ ≤ (2 : ℝ) ^ wEff * (16 * (β : ℝ) ^ (a + 2 * parRExp w₁ rest a b + 1) *
            (parEpsBurst w₁ rest a b β ρ / ((w₁ + 1 : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = ((2 : ℝ) ^ wEff * (parEpsBurst w₁ rest a b β ρ / ((w₁ + 1 : ℕ) : ℝ))) *
            (16 * (β : ℝ) ^ (a + 2 * parRExp w₁ rest a b + 1)) := by ring
  exact le_of_mul_le_mul_right hcancel (by have := h.hβ1; positivity)

theorem par_lemma101_s_hyp (h : ParStepHyp N u bCell wEff C w₁ rest kC T' a b c lam β Λ₀)
    {B : ℕ} {ρ : ℝ}
    (hB : (B : ℝ) ≤ (N : ℝ) / (β : ℝ) ^ parDParam ((w₁ + 1) :: rest) a b)
    (hρ_lo : (β : ℝ)⁻¹ ^ a ≤ ρ) :
    400 * (wEff : ℝ) * ((B + wEff : ℕ) : ℝ) /
      (parEpsBurst w₁ rest a b β ρ / ((w₁ + 1 : ℕ) : ℝ)) ≤ (parSBurst N w₁ rest a b β : ℝ) := by
  have hβpos : (0 : ℝ) < (β : ℝ) := by have := h.hβ1; positivity
  have hβ1 : (1 : ℝ) ≤ (β : ℝ) := by have := h.hβ1; exact_mod_cast (show 1 ≤ β by omega)
  have hwβ : (wEff : ℝ) ≤ (β : ℝ) := by exact_mod_cast h.hβwEff
  obtain ⟨heps_pos, _, _⟩ := par_epsBurst_bounds h hρ_lo
  have hepsW_pos : 0 < parEpsBurst w₁ rest a b β ρ / ((w₁ + 1 : ℕ) : ℝ) := by positivity
  have hepsW_ge := par_epsDivW_ge h hρ_lo
  obtain ⟨_, hs_lo, _, _⟩ := par_sBurst_bounds h
  have hw_le : (wEff : ℝ) ≤ (N : ℝ) / (β : ℝ) ^ parDParam ((w₁ + 1) :: rest) a b := by
    rw [le_div_iff₀ (by positivity)]
    have hnat : β * β ^ parDParam ((w₁ + 1) :: rest) a b ≤ N := by
      rw [← pow_succ']; exact pow_le_N_of_le_parEStep h (by unfold parEStep; omega)
    have hR : (β : ℝ) * (β : ℝ) ^ parDParam ((w₁ + 1) :: rest) a b ≤ (N : ℝ) := by exact_mod_cast hnat
    nlinarith [pow_nonneg hβpos.le (parDParam ((w₁ + 1) :: rest) a b)]
  have hBw : ((B + wEff : ℕ) : ℝ) ≤ 2 * (N : ℝ) / (β : ℝ) ^ parDParam ((w₁ + 1) :: rest) a b := by
    push_cast; rw [mul_div_assoc]; linarith
  have hd_ge : (a + 2 * parRExp w₁ rest a b + 2) + (parRExp w₁ rest a b + parDIn w₁ rest a b + 3) + 2 ≤
      parDParam ((w₁ + 1) :: rest) a b := by
    have := parDParam_succ_ge_in w₁ rest a b; omega
  have hpow_d : (β : ℝ) ^ (a + 2 * parRExp w₁ rest a b + 2) *
      (β : ℝ) ^ (parRExp w₁ rest a b + parDIn w₁ rest a b + 3) * (β : ℝ) ^ 2 ≤
      (β : ℝ) ^ parDParam ((w₁ + 1) :: rest) a b := by
    rw [← pow_add, ← pow_add]; exact pow_le_pow_right₀ hβ1 hd_ge
  have hconst : (204800 : ℝ) ≤ (β : ℝ) ^ 2 := by
    have hnat : 204800 ≤ β ^ 2 := by have := h.hβ1; nlinarith
    exact_mod_cast hnat
  have hstep : 400 * (wEff : ℝ) * ((B + wEff : ℕ) : ℝ) /
      (parEpsBurst w₁ rest a b β ρ / ((w₁ + 1 : ℕ) : ℝ)) ≤
      (N : ℝ) / (16 * (β : ℝ) ^ (parRExp w₁ rest a b + parDIn w₁ rest a b + 3)) := by
    rw [div_le_div_iff₀ hepsW_pos (by positivity)]
    have h1 : 400 * (wEff : ℝ) * ((B + wEff : ℕ) : ℝ) ≤
        800 * (β : ℝ) * (N : ℝ) / (β : ℝ) ^ parDParam ((w₁ + 1) :: rest) a b := by
      have hm1 := mul_le_mul_of_nonneg_left hBw (show (0 : ℝ) ≤ 400 * (wEff : ℝ) by positivity)
      have hwb : 400 * (wEff : ℝ) * (2 * (N : ℝ) / (β : ℝ) ^ parDParam ((w₁ + 1) :: rest) a b) ≤
          400 * (β : ℝ) * (2 * (N : ℝ) / (β : ℝ) ^ parDParam ((w₁ + 1) :: rest) a b) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith [hm1, hwb, show 400 * (β : ℝ) * (2 * (N : ℝ) / (β : ℝ) ^ parDParam ((w₁ + 1) :: rest) a b) =
        800 * (β : ℝ) * (N : ℝ) / (β : ℝ) ^ parDParam ((w₁ + 1) :: rest) a b by ring]
    have h2 : 16 * (β : ℝ) ^ (a + 2 * parRExp w₁ rest a b + 1) *
        (parEpsBurst w₁ rest a b β ρ / ((w₁ + 1 : ℕ) : ℝ)) ≥ 1 := by
      have := (div_le_iff₀ (show (0 : ℝ) < 16 * (β : ℝ) ^ (a + 2 * parRExp w₁ rest a b + 1) by
        positivity)).mp hepsW_ge
      linarith
    have hnum : 400 * (wEff : ℝ) * ((B + wEff : ℕ) : ℝ) *
        (16 * (β : ℝ) ^ (parRExp w₁ rest a b + parDIn w₁ rest a b + 3)) *
        (16 * (β : ℝ) ^ (a + 2 * parRExp w₁ rest a b + 1)) ≤ (N : ℝ) := by
      have hm := mul_le_mul_of_nonneg_right h1
        (show (0 : ℝ) ≤ 16 * (β : ℝ) ^ (parRExp w₁ rest a b + parDIn w₁ rest a b + 3) *
          (16 * (β : ℝ) ^ (a + 2 * parRExp w₁ rest a b + 1)) by positivity)
      rw [mul_assoc]; refine le_trans hm ?_
      rw [show 800 * (β : ℝ) * (N : ℝ) / (β : ℝ) ^ parDParam ((w₁ + 1) :: rest) a b *
          (16 * (β : ℝ) ^ (parRExp w₁ rest a b + parDIn w₁ rest a b + 3) *
            (16 * (β : ℝ) ^ (a + 2 * parRExp w₁ rest a b + 1))) =
          (N : ℝ) * (204800 * (β : ℝ) ^ (a + 2 * parRExp w₁ rest a b + 2) *
            (β : ℝ) ^ (parRExp w₁ rest a b + parDIn w₁ rest a b + 3)) /
            (β : ℝ) ^ parDParam ((w₁ + 1) :: rest) a b by
          rw [show a + 2 * parRExp w₁ rest a b + 2 = (a + 2 * parRExp w₁ rest a b + 1) + 1 by omega,
            pow_succ]; ring,
        div_le_iff₀ (by positivity)]
      have hmid : 204800 * (β : ℝ) ^ (a + 2 * parRExp w₁ rest a b + 2) *
          (β : ℝ) ^ (parRExp w₁ rest a b + parDIn w₁ rest a b + 3) ≤
          (β : ℝ) ^ parDParam ((w₁ + 1) :: rest) a b := by
        calc _ ≤ (β : ℝ) ^ 2 * (β : ℝ) ^ (a + 2 * parRExp w₁ rest a b + 2) *
              (β : ℝ) ^ (parRExp w₁ rest a b + parDIn w₁ rest a b + 3) := by gcongr
          _ = (β : ℝ) ^ (a + 2 * parRExp w₁ rest a b + 2) *
              (β : ℝ) ^ (parRExp w₁ rest a b + parDIn w₁ rest a b + 3) * (β : ℝ) ^ 2 := by ring
          _ ≤ (β : ℝ) ^ parDParam ((w₁ + 1) :: rest) a b := hpow_d
      exact mul_le_mul_of_nonneg_left hmid (Nat.cast_nonneg N)
    have hcancel : (400 * (wEff : ℝ) * ((B + wEff : ℕ) : ℝ) *
        (16 * (β : ℝ) ^ (parRExp w₁ rest a b + parDIn w₁ rest a b + 3))) *
        (16 * (β : ℝ) ^ (a + 2 * parRExp w₁ rest a b + 1)) ≤
        (N : ℝ) * (parEpsBurst w₁ rest a b β ρ / ((w₁ + 1 : ℕ) : ℝ)) *
        (16 * (β : ℝ) ^ (a + 2 * parRExp w₁ rest a b + 1)) := by
      refine le_trans (by linarith : _ ≤ (N : ℝ) * 1) ?_
      rw [show (N : ℝ) * (parEpsBurst w₁ rest a b β ρ / ((w₁ + 1 : ℕ) : ℝ)) *
          (16 * (β : ℝ) ^ (a + 2 * parRExp w₁ rest a b + 1)) =
          (N : ℝ) * (16 * (β : ℝ) ^ (a + 2 * parRExp w₁ rest a b + 1) *
            (parEpsBurst w₁ rest a b β ρ / ((w₁ + 1 : ℕ) : ℝ))) by ring]
      exact mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg N)
    exact le_of_mul_le_mul_right hcancel (by positivity)
  exact le_trans hstep hs_lo

theorem par_lemma101_uTarget_hyp (h : ParStepHyp N u bCell wEff C w₁ rest kC T' a b c lam β Λ₀)
    {B : ℕ} {ρ uCard : ℝ}
    (hB : (B : ℝ) ≤ (N : ℝ) / (β : ℝ) ^ parDParam ((w₁ + 1) :: rest) a b)
    (hρ_lo : (β : ℝ)⁻¹ ^ a ≤ ρ)
    (huCard : (2 : ℝ) ^ u / ((C : ℝ) ^ kC * (β : ℝ) ^ c) ≤ uCard) :
    2 * ((B + wEff : ℕ) : ℝ) ≤
      (parEpsBurst w₁ rest a b β ρ / ((w₁ + 1 : ℕ) : ℝ)) *
        ((parEpsBurst w₁ rest a b β ρ / ((w₁ + 1 : ℕ) : ℝ)) * (parSBurst N w₁ rest a b β : ℝ) /
          (128 * ((C * N : ℕ) : ℝ) * (wEff : ℝ)) * uCard) / (512 * (wEff : ℝ)) := by
  have hβpos : (0 : ℝ) < (β : ℝ) := by have := h.hβ1; positivity
  have hβ1 : (1 : ℝ) ≤ (β : ℝ) := by have := h.hβ1; exact_mod_cast (show 1 ≤ β by omega)
  have hw_pos : (0 : ℝ) < (wEff : ℝ) := by have := h.hw24; positivity
  have hC_pos : (0 : ℝ) < (C : ℝ) := by have := h.hC; positivity
  have hN_pos : (0 : ℝ) < (N : ℝ) := by have := h.hN; positivity
  have hwβ : (wEff : ℝ) ≤ (β : ℝ) := by exact_mod_cast h.hβwEff
  have hepsW_ge := par_epsDivW_ge h hρ_lo
  obtain ⟨_, hs_lo, _, _⟩ := par_sBurst_bounds h
  have hLHS : 2 * ((B + wEff : ℕ) : ℝ) ≤ 4 * (N : ℝ) := by
    have hB_le_N : (B : ℝ) ≤ (N : ℝ) := le_trans hB (div_le_self hN_pos.le (one_le_pow₀ hβ1))
    have hw_le_N : (wEff : ℝ) ≤ (N : ℝ) := by
      have hβN : β ≤ N := by simpa using pow_le_N_of_le_parEStep h (k := 1) (by unfold parEStep; omega)
      exact_mod_cast le_trans h.hβwEff hβN
    push_cast; linarith
  set ε' := parEpsBurst w₁ rest a b β ρ / ((w₁ + 1 : ℕ) : ℝ)
  have hden_eq :
      ε' * (ε' * (parSBurst N w₁ rest a b β : ℝ) / (128 * ((C * N : ℕ) : ℝ) * (wEff : ℝ)) * uCard) /
        (512 * (wEff : ℝ)) =
      ε' ^ 2 * (parSBurst N w₁ rest a b β : ℝ) * uCard /
        (65536 * (C : ℝ) * (N : ℝ) * (wEff : ℝ) ^ 2) := by
    push_cast; field_simp; ring
  rw [hden_eq]; refine le_trans hLHS ?_; rw [le_div_iff₀ (by positivity)]
  have heps2 : 1 / (256 * (β : ℝ) ^ (2 * a + 4 * parRExp w₁ rest a b + 2)) ≤ ε' ^ 2 := by
    calc 1 / (256 * (β : ℝ) ^ (2 * a + 4 * parRExp w₁ rest a b + 2))
        = (1 / (16 * (β : ℝ) ^ (a + 2 * parRExp w₁ rest a b + 1))) ^ 2 := by
            rw [div_pow, one_pow, mul_pow, ← pow_mul]
            have : (a + 2 * parRExp w₁ rest a b + 1) * 2 = 2 * a + 4 * parRExp w₁ rest a b + 2 := by ring
            rw [this]; norm_num
      _ ≤ ε' ^ 2 := pow_le_pow_left₀ (by positivity) hepsW_ge 2
  have hprod :
      (N : ℝ) * (2 : ℝ) ^ u /
        (4096 * (C : ℝ) ^ kC * (β : ℝ) ^ (2 * a + 5 * parRExp w₁ rest a b + parDIn w₁ rest a b + c + 5)) ≤
      ε' ^ 2 * (parSBurst N w₁ rest a b β : ℝ) * uCard := by
    have h1 := mul_le_mul heps2 hs_lo (by positivity) (by positivity)
    have h2 := mul_le_mul h1 huCard (by positivity) (by positivity)
    refine le_trans ?_ h2; apply le_of_eq
    have hexp : 2 * a + 5 * parRExp w₁ rest a b + parDIn w₁ rest a b + c + 5 =
        (2 * a + 4 * parRExp w₁ rest a b + 2) + (parRExp w₁ rest a b + parDIn w₁ rest a b + 3) + c := by
      omega
    rw [hexp, pow_add, pow_add]; ring
  refine le_trans ?_ hprod; rw [le_div_iff₀ (by positivity)]
  have hconstβ : (1073741824 : ℝ) ≤ (β : ℝ) ^ 2 := by
    have hnat : 1073741824 ≤ β ^ 2 := by have := h.hβ1; nlinarith
    exact_mod_cast hnat
  have h2u :
      (N : ℝ) * (C : ℝ) ^ (kC + 1) *
        (β : ℝ) ^ (2 * a + 5 * parRExp w₁ rest a b + parDIn w₁ rest a b + c + 9) ≤ (2 : ℝ) ^ u := by
    exact_mod_cast mul_C_pow_le_two_pow_u_of_le_parEStep h (by unfold parEStep; omega)
  calc 4 * (N : ℝ) * (65536 * (C : ℝ) * (N : ℝ) * (wEff : ℝ) ^ 2) *
        (4096 * (C : ℝ) ^ kC *
          (β : ℝ) ^ (2 * a + 5 * parRExp w₁ rest a b + parDIn w₁ rest a b + c + 5))
      ≤ 4 * (N : ℝ) * (65536 * (C : ℝ) * (N : ℝ) * (β : ℝ) ^ 2) *
        (4096 * (C : ℝ) ^ kC *
          (β : ℝ) ^ (2 * a + 5 * parRExp w₁ rest a b + parDIn w₁ rest a b + c + 5)) := by
          have hw2 : (wEff : ℝ) ^ 2 ≤ (β : ℝ) ^ 2 := by nlinarith
          gcongr
    _ = (N : ℝ) * (1073741824 : ℝ) *
        ((N : ℝ) * (C : ℝ) ^ (kC + 1) *
          (β : ℝ) ^ (2 * a + 5 * parRExp w₁ rest a b + parDIn w₁ rest a b + c + 7)) := by
          rw [pow_succ (C : ℝ) kC,
            show 2 * a + 5 * parRExp w₁ rest a b + parDIn w₁ rest a b + c + 7 =
              (2 * a + 5 * parRExp w₁ rest a b + parDIn w₁ rest a b + c + 5) + 2 by omega,
            pow_add]; ring
    _ ≤ (N : ℝ) * (β : ℝ) ^ 2 *
        ((N : ℝ) * (C : ℝ) ^ (kC + 1) *
          (β : ℝ) ^ (2 * a + 5 * parRExp w₁ rest a b + parDIn w₁ rest a b + c + 7)) := by gcongr
    _ = (N : ℝ) * ((N : ℝ) * (C : ℝ) ^ (kC + 1) *
          (β : ℝ) ^ (2 * a + 5 * parRExp w₁ rest a b + parDIn w₁ rest a b + c + 9)) := by
          rw [show 2 * a + 5 * parRExp w₁ rest a b + parDIn w₁ rest a b + c + 9 =
              (2 * a + 5 * parRExp w₁ rest a b + parDIn w₁ rest a b + c + 7) + 2 by omega,
            pow_add]; ring
    _ ≤ (N : ℝ) * (2 : ℝ) ^ u := mul_le_mul_of_nonneg_left h2u hN_pos.le

/-- Key parallel `p₁` bound: `parP1 ≤ 20 / β ^ (parDOut + 3)` and hence `≤ 1 / 8`. -/
theorem par_p1_le (h : ParStepHyp N u bCell wEff C w₁ rest kC T' a b c lam β Λ₀) {ρ : ℝ}
    (hρ_lo : (β : ℝ)⁻¹ ^ a ≤ ρ) :
    parP1 w₁ rest a b β ρ ≤ 20 / (β : ℝ) ^ (parDOut rest a b + 3) ∧
    parP1 w₁ rest a b β ρ ≤ 1 / 8 := by
  have hβpos_nat : 0 < β := by have := h.hβ1; omega
  have hβpos : (0 : ℝ) < (β : ℝ) := by exact_mod_cast hβpos_nat
  have hρ_pos : 0 < ρ := lt_of_lt_of_le (by positivity) hρ_lo
  have hrexp : parRExp w₁ rest a b = a + (w₁ + 1) * (parDOut rest a b + 3) := by
    unfold parRExp; omega
  have hden_ge : ((β : ℝ) ^ (parDOut rest a b + 3)) ^ (w₁ + 1) ≤
      ρ * ((parRL w₁ rest a b β + 1 : ℕ) : ℝ) := by
    have hr : (β : ℝ) ^ parRExp w₁ rest a b ≤ ((parRL w₁ rest a b β + 1 : ℕ) : ℝ) := by
      have : β ^ parRExp w₁ rest a b ≤ parRL w₁ rest a b β + 1 := by unfold parRL; omega
      exact_mod_cast this
    calc ((β : ℝ) ^ (parDOut rest a b + 3)) ^ (w₁ + 1)
        = (β : ℝ) ^ ((w₁ + 1) * (parDOut rest a b + 3)) := by rw [← pow_mul, mul_comm]
      _ = (β : ℝ)⁻¹ ^ a * (β : ℝ) ^ parRExp w₁ rest a b := by
            rw [hrexp, inv_pow]; conv_rhs => rw [pow_add]; rw [inv_mul_cancel_left₀ (by positivity)]
      _ ≤ ρ * ((parRL w₁ rest a b β + 1 : ℕ) : ℝ) := mul_le_mul hρ_lo hr (by positivity) hρ_pos.le
  have h20_pow : (20 : ℝ) ≤ (20 : ℝ) ^ (w₁ + 1) := by
    simpa [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 20) (by omega : 1 ≤ w₁ + 1)
  have hfrac :
      20 / (ρ * ((parRL w₁ rest a b β + 1 : ℕ) : ℝ)) ≤
        (20 / (β : ℝ) ^ (parDOut rest a b + 3)) ^ (w₁ + 1) := by
    rw [div_pow]
    calc 20 / (ρ * ((parRL w₁ rest a b β + 1 : ℕ) : ℝ))
        ≤ (20 : ℝ) ^ (w₁ + 1) / (ρ * ((parRL w₁ rest a b β + 1 : ℕ) : ℝ)) :=
          div_le_div_of_nonneg_right h20_pow (by positivity)
      _ ≤ (20 : ℝ) ^ (w₁ + 1) / ((β : ℝ) ^ (parDOut rest a b + 3)) ^ (w₁ + 1) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
  have hp1_le_beta : parP1 w₁ rest a b β ρ ≤ 20 / (β : ℝ) ^ (parDOut rest a b + 3) := by
    unfold parP1 parCollapseP1
    have hW_ne : (((w₁ + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
    have hrhs_nn : (0 : ℝ) ≤ 20 / (β : ℝ) ^ (parDOut rest a b + 3) := by positivity
    calc (20 / (ρ * ((parRL w₁ rest a b β + 1 : ℕ) : ℝ))) ^ ((1 : ℝ) / ((w₁ + 1 : ℕ) : ℝ))
        ≤ ((20 / (β : ℝ) ^ (parDOut rest a b + 3)) ^ (w₁ + 1)) ^ ((1 : ℝ) / ((w₁ + 1 : ℕ) : ℝ)) :=
          Real.rpow_le_rpow (by positivity) hfrac (by positivity)
      _ = 20 / (β : ℝ) ^ (parDOut rest a b + 3) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hrhs_nn, mul_one_div_cancel hW_ne, Real.rpow_one]
  have hp1_le_8 : parP1 w₁ rest a b β ρ ≤ 1 / 8 := by
    refine le_trans hp1_le_beta ?_
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have h160 : (160 : ℝ) ≤ (β : ℝ) ^ (parDOut rest a b + 3) := by
      have hnat : 160 ≤ β ^ (parDOut rest a b + 3) :=
        le_trans (by have := h.hβ1; omega : 160 ≤ β)
          (by simpa [pow_one] using Nat.pow_le_pow_right hβpos_nat (by omega : 1 ≤ parDOut rest a b + 3))
      exact_mod_cast hnat
    linarith
  exact ⟨hp1_le_beta, hp1_le_8⟩

theorem par_lemma102_hyps (h : ParStepHyp N u bCell wEff C w₁ rest kC T' a b c lam β Λ₀)
    {B : ℕ} {ρ : ℝ}
    (hB : (B : ℝ) ≤ (N : ℝ) / (β : ℝ) ^ parDParam ((w₁ + 1) :: rest) a b)
    (hρ_lo : (β : ℝ)⁻¹ ^ a ≤ ρ) :
    C * N ≤ 2 ^ wEff ∧
    B ≤ 2 ^ wEff ∧
    parRL w₁ rest a b β + 1 ≤ 2 ^ wEff ∧
    T' * N ≤ 2 ^ wEff ∧
    parDMax N w₁ rest T' a b β + 1 ≤ 2 ^ wEff ∧
    parP1 w₁ rest a b β ρ ≤ 1 / 8 ∧
    1 ≤ parRL w₁ rest a b β ∧
    1 ≤ T' * N ∧
    1 ≤ parDMax N w₁ rest T' a b β := by
  have hβ1 : (1 : ℝ) ≤ (β : ℝ) := by have := h.hβ1; exact_mod_cast (show 1 ≤ β by omega)
  have hr1 : 1 ≤ parRL w₁ rest a b β := par_rL_pos h
  obtain ⟨hn1, _, _, _, hnN⟩ := par_nStage_bounds h
  have hTN1 : 1 ≤ T' * N := Nat.mul_pos (by have := h.hT'; omega) (by have := h.hN; omega)
  have hdMax1 : 1 ≤ parDMax N w₁ rest T' a b β := by
    unfold parDMax
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by have := h.hT'; omega)) hr1) hn1
  have hsq : (C * N + 1) ^ 2 ≤ 2 ^ wEff := par_sq_CN_succ_le_two_pow_wEff h
  have hN_le_CN : N ≤ C * N := Nat.le_mul_of_pos_left N (by have := h.hC; omega)
  have hCN_le : C * N ≤ 2 ^ wEff := le_trans (by nlinarith) hsq
  have hN_le_2w : N ≤ 2 ^ wEff := le_trans hN_le_CN hCN_le
  have hB_le : B ≤ 2 ^ wEff := by
    have hBN : B ≤ N := by exact_mod_cast le_trans hB (div_le_self (Nat.cast_nonneg N) (one_le_pow₀ hβ1))
    exact le_trans hBN hN_le_2w
  have hr_le : parRL w₁ rest a b β + 1 ≤ 2 ^ wEff := by
    have hr1_le : parRL w₁ rest a b β + 1 ≤ β ^ (parRExp w₁ rest a b + 1) := by
      have : parRL w₁ rest a b β + 1 ≤ 2 * β ^ parRExp w₁ rest a b := by unfold parRL at hr1 ⊢; omega
      calc parRL w₁ rest a b β + 1 ≤ 2 * β ^ parRExp w₁ rest a b := this
        _ ≤ β * β ^ parRExp w₁ rest a b := Nat.mul_le_mul_right _ (by have := h.hβ1; omega)
        _ = β ^ (parRExp w₁ rest a b + 1) := by rw [← pow_succ']
    exact le_trans hr1_le (le_trans (pow_le_N_of_le_parEStep h (by unfold parEStep; omega)) hN_le_2w)
  have hTN_le : T' * N ≤ 2 ^ wEff := by
    have hTβ : T' ≤ β := by have := par_hβT_base h; omega
    have hβN : β ≤ N := by simpa using pow_le_N_of_le_parEStep h (k := 1) (by unfold parEStep; omega)
    calc T' * N ≤ N * N := Nat.mul_le_mul_right N (le_trans hTβ hβN)
      _ ≤ (C * N) * (C * N) := Nat.mul_le_mul hN_le_CN hN_le_CN
      _ ≤ (C * N + 1) ^ 2 := by nlinarith
      _ ≤ 2 ^ wEff := hsq
  have hdMax_le : parDMax N w₁ rest T' a b β + 1 ≤ 2 ^ wEff := by
    have h21T : 21 * T' ≤ β := by
      have := par_hβT_in h
      have h21 : 1 ≤ 21 ^ ((w₁ :: rest).sum) := Nat.one_le_pow _ _ (by omega)
      nlinarith
    have hd_le : parDMax N w₁ rest T' a b β ≤ 20 * T' * β ^ parRExp w₁ rest a b * N := by
      unfold parDMax parRL; exact Nat.mul_le_mul_left _ hnN
    have h1 : 1 ≤ T' * β ^ parRExp w₁ rest a b * N :=
      Nat.mul_pos (Nat.mul_pos (by have := h.hT'; omega) hr1) (by have := h.hN; omega)
    have hβr1 : β ^ (parRExp w₁ rest a b + 1) ≤ N := pow_le_N_of_le_parEStep h (by unfold parEStep; omega)
    calc parDMax N w₁ rest T' a b β + 1
        ≤ 20 * T' * β ^ parRExp w₁ rest a b * N + T' * β ^ parRExp w₁ rest a b * N :=
          Nat.add_le_add hd_le h1
      _ = 21 * T' * β ^ parRExp w₁ rest a b * N := by ring
      _ ≤ β * β ^ parRExp w₁ rest a b * N := Nat.mul_le_mul_right N (Nat.mul_le_mul_right _ h21T)
      _ = β ^ (parRExp w₁ rest a b + 1) * N := by rw [← pow_succ']
      _ ≤ N * N := Nat.mul_le_mul_right N hβr1
      _ ≤ (C * N) * (C * N) := Nat.mul_le_mul hN_le_CN hN_le_CN
      _ ≤ (C * N + 1) ^ 2 := by nlinarith
      _ ≤ 2 ^ wEff := hsq
  exact ⟨hCN_le, hB_le, hr_le, hTN_le, hdMax_le, (par_p1_le h hρ_lo).2, hr1, hTN1, hdMax1⟩

theorem par_sOut_params (h : ParStepHyp N u bCell wEff C w₁ rest kC T' a b c lam β Λ₀)
    {ρ Λ : ℝ} {B : ℕ}
    (hρ_lo : (β : ℝ)⁻¹ ^ a ≤ ρ)
    (hΛ : Λ ≤ Λ₀ * (β : ℝ) ^ lam)
    (hB : (B : ℝ) ≤ (N : ℝ) / (β : ℝ) ^ parDParam ((w₁ + 1) :: rest) a b) :
    (β : ℝ)⁻¹ ^ (a + 1) ≤ ρ / 3 ∧
    ((parRL w₁ rest a b β + 1 : ℕ) : ℝ) * Λ ≤ Λ₀ * (β : ℝ) ^ parLamOut w₁ rest a b lam ∧
    (parBOut N wEff w₁ rest T' a b β ρ B : ℝ) ≤ (N : ℝ) / (β : ℝ) ^ parDOut rest a b := by
  have hβpos : 0 < β := by have := h.hβ1; omega
  have hβR : (0 : ℝ) < (β : ℝ) := by exact_mod_cast hβpos
  have hβ1 : (1 : ℝ) ≤ (β : ℝ) := by have := h.hβ1; exact_mod_cast (show 1 ≤ β by omega)
  have hρ_pos : 0 < ρ := lt_of_lt_of_le (by positivity) hρ_lo
  have hr1 : 1 ≤ parRL w₁ rest a b β := par_rL_pos h
  have hwβ : (wEff : ℝ) ≤ (β : ℝ) := by exact_mod_cast h.hβwEff
  have hρ_out : (β : ℝ)⁻¹ ^ (a + 1) ≤ ρ / 3 := by
    rw [le_div_iff₀ (by norm_num), pow_succ]
    have h3 : (3 : ℝ) * (β : ℝ)⁻¹ ≤ 1 := by
      rw [mul_inv_le_iff₀ hβR, one_mul]; have := h.hβ1; exact_mod_cast (show 3 ≤ β by omega)
    calc (β : ℝ)⁻¹ ^ a * (β : ℝ)⁻¹ * 3 = (β : ℝ)⁻¹ ^ a * (3 * (β : ℝ)⁻¹) := by ring
      _ ≤ (β : ℝ)⁻¹ ^ a * 1 := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = (β : ℝ)⁻¹ ^ a := mul_one _
      _ ≤ ρ := hρ_lo
  have hΛ_out : ((parRL w₁ rest a b β + 1 : ℕ) : ℝ) * Λ ≤ Λ₀ * (β : ℝ) ^ parLamOut w₁ rest a b lam := by
    have hΛ₀_nn : 0 ≤ Λ₀ := by linarith [h.hΛ₀]
    have hr_le : ((parRL w₁ rest a b β + 1 : ℕ) : ℝ) ≤ (β : ℝ) ^ (parRExp w₁ rest a b + 1) := by
      have : parRL w₁ rest a b β + 1 ≤ β ^ (parRExp w₁ rest a b + 1) := by
        have h2 : parRL w₁ rest a b β + 1 ≤ 2 * β ^ parRExp w₁ rest a b := by unfold parRL at hr1 ⊢; omega
        calc parRL w₁ rest a b β + 1 ≤ 2 * β ^ parRExp w₁ rest a b := h2
          _ ≤ β * β ^ parRExp w₁ rest a b := Nat.mul_le_mul_right _ (by have := h.hβ1; omega)
          _ = β ^ (parRExp w₁ rest a b + 1) := by rw [← pow_succ']
      exact_mod_cast this
    calc ((parRL w₁ rest a b β + 1 : ℕ) : ℝ) * Λ
        ≤ ((parRL w₁ rest a b β + 1 : ℕ) : ℝ) * (Λ₀ * (β : ℝ) ^ lam) :=
          mul_le_mul_of_nonneg_left hΛ (Nat.cast_nonneg _)
      _ ≤ (β : ℝ) ^ (parRExp w₁ rest a b + 1) * (Λ₀ * (β : ℝ) ^ lam) :=
          mul_le_mul_of_nonneg_right hr_le (by positivity)
      _ = Λ₀ * (β : ℝ) ^ parLamOut w₁ rest a b lam := by
          unfold parLamOut
          rw [show lam + parRExp w₁ rest a b + 1 = (parRExp w₁ rest a b + 1) + lam by omega, pow_add]
          ring
  have hbOut_le : (parBOut N wEff w₁ rest T' a b β ρ B : ℝ) ≤ (N : ℝ) / (β : ℝ) ^ parDOut rest a b := by
    unfold parBOut
    set X := 8 * parP1 w₁ rest a b β ρ * ((T' * N : ℕ) : ℝ) * (wEff : ℝ) +
        ((parRL w₁ rest a b β + 1 : ℕ) : ℝ) * (B : ℝ) +
        3 * (parDMax N w₁ rest T' a b β : ℝ) * (wEff : ℝ) + 5 * (wEff : ℝ)
    have hp1_pos : 0 < parP1 w₁ rest a b β ρ := parCollapseP1_pos w₁ _ hρ_pos
    have hX0 : 0 ≤ X := by positivity
    have hceil : (Nat.ceil X : ℝ) ≤ X + 1 := le_of_lt (Nat.ceil_lt_add_one hX0)
    have ht1 : 8 * parP1 w₁ rest a b β ρ * ((T' * N : ℕ) : ℝ) * (wEff : ℝ) ≤
        (1 / 4 : ℝ) * ((N : ℝ) / (β : ℝ) ^ parDOut rest a b) := by
      have hp1_le := (par_p1_le h hρ_lo).1
      have h640T : (640 : ℝ) * (T' : ℝ) ≤ (β : ℝ) ^ 2 := by
        have hnat : 640 * T' ≤ β ^ 2 := by have := par_hβT_base h; have := h.hβ1; nlinarith
        exact_mod_cast hnat
      calc 8 * parP1 w₁ rest a b β ρ * ((T' * N : ℕ) : ℝ) * (wEff : ℝ)
          ≤ 8 * (20 / (β : ℝ) ^ (parDOut rest a b + 3)) * ((T' * N : ℕ) : ℝ) * (β : ℝ) := by gcongr
        _ = (N : ℝ) * (160 * (T' : ℝ)) * (β : ℝ) / (β : ℝ) ^ (parDOut rest a b + 3) := by
            push_cast; ring
        _ ≤ (N : ℝ) / (4 * (β : ℝ) ^ parDOut rest a b) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            calc (N : ℝ) * (160 * (T' : ℝ)) * (β : ℝ) * (4 * (β : ℝ) ^ parDOut rest a b)
                = (N : ℝ) * (640 * (T' : ℝ)) * (β : ℝ) ^ (parDOut rest a b + 1) := by
                    rw [pow_succ]; ring
              _ ≤ (N : ℝ) * (β : ℝ) ^ 2 * (β : ℝ) ^ (parDOut rest a b + 1) := by gcongr
              _ = (N : ℝ) * (β : ℝ) ^ (parDOut rest a b + 3) := by
                    rw [show parDOut rest a b + 3 = (parDOut rest a b + 1) + 2 by omega, pow_add]
                    ring
        _ = (1 / 4 : ℝ) * ((N : ℝ) / (β : ℝ) ^ parDOut rest a b) := by ring
    have ht2 : ((parRL w₁ rest a b β + 1 : ℕ) : ℝ) * (B : ℝ) ≤
        (1 / 4 : ℝ) * ((N : ℝ) / (β : ℝ) ^ parDOut rest a b) := by
      have hr_le : ((parRL w₁ rest a b β + 1 : ℕ) : ℝ) ≤ 2 * (β : ℝ) ^ parRExp w₁ rest a b := by
        have : parRL w₁ rest a b β + 1 ≤ 2 * β ^ parRExp w₁ rest a b := by unfold parRL at hr1 ⊢; omega
        exact_mod_cast this
      have hd_ge := parDParam_succ_ge_out w₁ rest a b
      have h8 : (8 : ℝ) ≤ (β : ℝ) ^ 2 := by
        have hnat : 8 ≤ β ^ 2 := by have := h.hβ1; nlinarith
        exact_mod_cast hnat
      calc ((parRL w₁ rest a b β + 1 : ℕ) : ℝ) * (B : ℝ)
          ≤ (2 * (β : ℝ) ^ parRExp w₁ rest a b) * ((N : ℝ) / (β : ℝ) ^ parDParam ((w₁ + 1) :: rest) a b) :=
            mul_le_mul hr_le hB (Nat.cast_nonneg B) (by positivity)
        _ = (N : ℝ) * (2 * (β : ℝ) ^ parRExp w₁ rest a b) / (β : ℝ) ^ parDParam ((w₁ + 1) :: rest) a b := by ring
        _ ≤ (N : ℝ) / (4 * (β : ℝ) ^ parDOut rest a b) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            calc (N : ℝ) * (2 * (β : ℝ) ^ parRExp w₁ rest a b) * (4 * (β : ℝ) ^ parDOut rest a b)
                = (N : ℝ) * (8 * (β : ℝ) ^ (parDOut rest a b + parRExp w₁ rest a b)) := by rw [pow_add]; ring
              _ ≤ (N : ℝ) * ((β : ℝ) ^ 2 * (β : ℝ) ^ (parDOut rest a b + parRExp w₁ rest a b)) := by gcongr
              _ = (N : ℝ) * (β : ℝ) ^ (parDOut rest a b + parRExp w₁ rest a b + 2) := by rw [pow_add]; ring
              _ ≤ (N : ℝ) * (β : ℝ) ^ parDParam ((w₁ + 1) :: rest) a b :=
                  mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hβ1 hd_ge) (Nat.cast_nonneg N)
        _ = (1 / 4 : ℝ) * ((N : ℝ) / (β : ℝ) ^ parDOut rest a b) := by ring
    have ht3 : 3 * (parDMax N w₁ rest T' a b β : ℝ) * (wEff : ℝ) ≤
        (1 / 4 : ℝ) * ((N : ℝ) / (β : ℝ) ^ parDOut rest a b) := by
      obtain ⟨_, _, _, hn_mul, _⟩ := par_nStage_bounds h
      have hnR : (parNStage N w₁ rest a b β : ℝ) * (β : ℝ) ^ parBIn w₁ rest a b ≤ (N : ℝ) := by
        exact_mod_cast hn_mul
      have hb_ge := parBIn_ge_dOut w₁ rest a b
      have h240T : (240 : ℝ) * (T' : ℝ) ≤ (β : ℝ) ^ 2 := by
        have hnat : 240 * T' ≤ β ^ 2 := by have := par_hβT_base h; have := h.hβ1; nlinarith
        exact_mod_cast hnat
      rw [show (1 / 4 : ℝ) * ((N : ℝ) / (β : ℝ) ^ parDOut rest a b) =
          (N : ℝ) / (4 * (β : ℝ) ^ parDOut rest a b) by ring, le_div_iff₀ (by positivity)]
      have hd_eq : (parDMax N w₁ rest T' a b β : ℝ) =
          20 * (T' : ℝ) * (β : ℝ) ^ parRExp w₁ rest a b * (parNStage N w₁ rest a b β : ℝ) := by
        unfold parDMax parRL; push_cast; ring
      rw [hd_eq]
      calc 3 * (20 * (T' : ℝ) * (β : ℝ) ^ parRExp w₁ rest a b * (parNStage N w₁ rest a b β : ℝ)) *
            (wEff : ℝ) * (4 * (β : ℝ) ^ parDOut rest a b)
          ≤ 3 * (20 * (T' : ℝ) * (β : ℝ) ^ parRExp w₁ rest a b * (parNStage N w₁ rest a b β : ℝ)) *
            (β : ℝ) * (4 * (β : ℝ) ^ parDOut rest a b) := by gcongr
        _ = (parNStage N w₁ rest a b β : ℝ) *
            ((240 * (T' : ℝ)) * (β : ℝ) ^ (parRExp w₁ rest a b + parDOut rest a b + 1)) := by
              rw [pow_succ, pow_add]; ring
        _ ≤ (parNStage N w₁ rest a b β : ℝ) *
            ((β : ℝ) ^ 2 * (β : ℝ) ^ (parRExp w₁ rest a b + parDOut rest a b + 1)) := by gcongr
        _ = (parNStage N w₁ rest a b β : ℝ) * (β : ℝ) ^ (parRExp w₁ rest a b + parDOut rest a b + 3) := by
            rw [show parRExp w₁ rest a b + parDOut rest a b + 3 =
              (parRExp w₁ rest a b + parDOut rest a b + 1) + 2 by omega, pow_add]; ring
        _ ≤ (parNStage N w₁ rest a b β : ℝ) * (β : ℝ) ^ parBIn w₁ rest a b :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hβ1 hb_ge) (Nat.cast_nonneg _)
        _ ≤ (N : ℝ) := hnR
    have ht4 : 5 * (wEff : ℝ) + 1 ≤ (1 / 4 : ℝ) * ((N : ℝ) / (β : ℝ) ^ parDOut rest a b) := by
      rw [show (1 / 4 : ℝ) * ((N : ℝ) / (β : ℝ) ^ parDOut rest a b) =
          (N : ℝ) / (4 * (β : ℝ) ^ parDOut rest a b) by ring, le_div_iff₀ (by positivity)]
      have hnat : (5 * wEff + 1) * (4 * β ^ parDOut rest a b) ≤ N := by
        have h24 : (5 * wEff + 1) * 4 ≤ β ^ 2 := by have := h.hβwEff; have := h.hβ1; nlinarith
        calc (5 * wEff + 1) * (4 * β ^ parDOut rest a b) = ((5 * wEff + 1) * 4) * β ^ parDOut rest a b := by ring
          _ ≤ β ^ 2 * β ^ parDOut rest a b := Nat.mul_le_mul_right _ h24
          _ = β ^ (parDOut rest a b + 2) := by rw [pow_add]; ring
          _ ≤ N := pow_le_N_of_le_parEStep h
                (by have := parDParam_succ_ge_out w₁ rest a b; unfold parEStep; omega)
      exact_mod_cast hnat
    linarith
  exact ⟨hρ_out, hΛ_out, hbOut_le⟩

theorem par_ops_budget_delete_free (h : ParStepHyp N u bCell wEff C w₁ rest kC T' a b c lam β Λ₀)
    {N' : ℕ} (hN'_lo : (N : ℝ) / (β : ℝ) ^ b ≤ (N' : ℝ)) :
    parNOut N' + (parKOut rest a b β + parFMax N w₁ rest a b β N' + 1) *
      (2 * parRL w₁ rest a b β * parNStage N w₁ rest a b β) < N' := by
  have hβpos : 0 < β := by have := h.hβ1; omega
  have hN_le : N ≤ N' * β ^ b := by
    have hR : (N : ℝ) ≤ (N' : ℝ) * (β : ℝ) ^ b := (div_le_iff₀ (by positivity)).mp hN'_lo
    exact_mod_cast hR
  have hN'_pos : 0 < N' := by
    by_contra h0; have hN0 : N' = 0 := by omega
    rw [hN0, zero_mul] at hN_le; have := h.hN; omega
  have hnOut2 : 2 * parNOut N' ≤ N' := by unfold parNOut; omega
  have hf5 : 5 * (parFMax N w₁ rest a b β N' * (4 * parRL w₁ rest a b β * parNStage N w₁ rest a b β)) ≤ N' := by
    have hdiv : parFMax N w₁ rest a b β N' * (20 * parRL w₁ rest a b β * parNStage N w₁ rest a b β) ≤ N' :=
      Nat.div_mul_le_self N' _
    linarith
  obtain ⟨_, _, _, hn_mul, _⟩ := par_nStage_bounds h
  have hk10 : 10 * ((parKOut rest a b β + 1) * (4 * parRL w₁ rest a b β * parNStage N w₁ rest a b β)) ≤ N' := by
    have hk1 : 1 ≤ parKOut rest a b β := Nat.one_le_pow _ _ hβpos
    have hk_le : parKOut rest a b β + 1 ≤ 2 * β ^ parEOut rest a b := by unfold parKOut at hk1 ⊢; omega
    have hprod : (parKOut rest a b β + 1) * (4 * parRL w₁ rest a b β * parNStage N w₁ rest a b β) ≤
        8 * β ^ (parRExp w₁ rest a b + parEOut rest a b) * parNStage N w₁ rest a b β := by
      calc (parKOut rest a b β + 1) * (4 * parRL w₁ rest a b β * parNStage N w₁ rest a b β)
          ≤ (2 * β ^ parEOut rest a b) * (4 * β ^ parRExp w₁ rest a b * parNStage N w₁ rest a b β) :=
            Nat.mul_le_mul_right _ hk_le
        _ = 8 * β ^ (parRExp w₁ rest a b + parEOut rest a b) * parNStage N w₁ rest a b β := by
            rw [pow_add]; ring
    have hb_ge := parBIn_ge_eOut w₁ rest a b
    have hbig : β ^ b * (β ^ 3 * ((parKOut rest a b β + 1) *
          (4 * parRL w₁ rest a b β * parNStage N w₁ rest a b β))) ≤ β ^ b * (8 * N') := by
      calc β ^ b * (β ^ 3 * ((parKOut rest a b β + 1) *
              (4 * parRL w₁ rest a b β * parNStage N w₁ rest a b β)))
          ≤ β ^ b * (β ^ 3 * (8 * β ^ (parRExp w₁ rest a b + parEOut rest a b) *
              parNStage N w₁ rest a b β)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hprod)
        _ = 8 * (parNStage N w₁ rest a b β * β ^ (parRExp w₁ rest a b + parEOut rest a b + b + 3)) := by
            rw [pow_add, pow_add]; ring
        _ ≤ 8 * (parNStage N w₁ rest a b β * β ^ parBIn w₁ rest a b) :=
            Nat.mul_le_mul_left 8 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hβpos hb_ge))
        _ ≤ 8 * N := Nat.mul_le_mul_left 8 hn_mul
        _ ≤ 8 * (N' * β ^ b) := Nat.mul_le_mul_left 8 hN_le
        _ = β ^ b * (8 * N') := by ring
    have hcancel := Nat.le_of_mul_le_mul_left hbig (pow_pos hβpos b)
    have h80 : 80 ≤ β ^ 3 := le_trans (by have := h.hβ1; omega : 80 ≤ β)
      (by simpa [pow_one] using Nat.pow_le_pow_right hβpos (by omega : 1 ≤ 3))
    have h80_mul := le_trans (Nat.mul_le_mul_right _ h80) hcancel
    omega
  have h4 : parNOut N' + (parKOut rest a b β + parFMax N w₁ rest a b β N' + 1) *
      (4 * parRL w₁ rest a b β * parNStage N w₁ rest a b β) < N' := by
    have hsplit : (parKOut rest a b β + parFMax N w₁ rest a b β N' + 1) *
        (4 * parRL w₁ rest a b β * parNStage N w₁ rest a b β) =
        (parKOut rest a b β + 1) * (4 * parRL w₁ rest a b β * parNStage N w₁ rest a b β) +
          parFMax N w₁ rest a b β N' * (4 * parRL w₁ rest a b β * parNStage N w₁ rest a b β) := by ring
    omega
  have hle : (parKOut rest a b β + parFMax N w₁ rest a b β N' + 1) *
      (2 * parRL w₁ rest a b β * parNStage N w₁ rest a b β) ≤
      (parKOut rest a b β + parFMax N w₁ rest a b β N' + 1) *
      (4 * parRL w₁ rest a b β * parNStage N w₁ rest a b β) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
  omega

theorem par_batches_budget_delete_free (h : ParStepHyp N u bCell wEff C w₁ rest kC T' a b c lam β Λ₀)
    {N' : ℕ} (hN'_hi : N' ≤ N) :
    parKOut rest a b β + (parKOut rest a b β + parFMax N w₁ rest a b β N' + 1) *
      (2 * parRL w₁ rest a b β * β ^ parEIn w₁ rest a b) <
      β ^ parEParam ((w₁ + 1) :: rest) a b := by
  have hβpos : 0 < β := by have := h.hβ1; omega
  have hr1 : 1 ≤ parRL w₁ rest a b β := par_rL_pos h
  obtain ⟨hn1, _, _, _, _⟩ := par_nStage_bounds h
  have hN_le_2 : N ≤ 2 * β ^ parBIn w₁ rest a b * parNStage N w₁ rest a b β :=
    nat_le_two_mul_div (pow_pos hβpos _) (pow_le_N_of_le_parEStep h (by unfold parEStep; omega))
  have hf_le : parFMax N w₁ rest a b β N' + 1 ≤ β ^ parBIn w₁ rest a b := by
    have h1 : parFMax N w₁ rest a b β N' * (20 * parRL w₁ rest a b β * parNStage N w₁ rest a b β) ≤ N' :=
      Nat.div_mul_le_self N' _
    have h2 : parNStage N w₁ rest a b β * (20 * parFMax N w₁ rest a b β N') ≤
        parNStage N w₁ rest a b β * (2 * β ^ parBIn w₁ rest a b) := by
      have h20 : 20 * parNStage N w₁ rest a b β ≤
          20 * parRL w₁ rest a b β * parNStage N w₁ rest a b β := by nlinarith
      calc parNStage N w₁ rest a b β * (20 * parFMax N w₁ rest a b β N')
          = parFMax N w₁ rest a b β N' * (20 * parNStage N w₁ rest a b β) := by ring
        _ ≤ parFMax N w₁ rest a b β N' * (20 * parRL w₁ rest a b β * parNStage N w₁ rest a b β) :=
            Nat.mul_le_mul_left _ h20
        _ ≤ N' := h1
        _ ≤ N := hN'_hi
        _ ≤ 2 * β ^ parBIn w₁ rest a b * parNStage N w₁ rest a b β := hN_le_2
        _ = parNStage N w₁ rest a b β * (2 * β ^ parBIn w₁ rest a b) := by ring
    have h3 : 20 * parFMax N w₁ rest a b β N' ≤ 2 * β ^ parBIn w₁ rest a b :=
      Nat.le_of_mul_le_mul_left h2 (by omega)
    have hbin1 : 1 ≤ parBIn w₁ rest a b := by
      have := parBIn_ge_dOut w₁ rest a b; omega
    have h10 : 10 ≤ β ^ parBIn w₁ rest a b := le_trans (by have := h.hβ1; omega : 10 ≤ β)
      (by simpa [pow_one] using Nat.pow_le_pow_right hβpos hbin1)
    omega
  set M := max (parEOut rest a b) (parBIn w₁ rest a b)
  have hk_le : parKOut rest a b β ≤ β ^ M := Nat.pow_le_pow_right hβpos (le_max_left _ _)
  have hf_le' : parFMax N w₁ rest a b β N' + 1 ≤ β ^ M :=
    le_trans hf_le (Nat.pow_le_pow_right hβpos (le_max_right _ _))
  have hsum_le : parKOut rest a b β + parFMax N w₁ rest a b β N' + 1 ≤ 2 * β ^ M := by omega
  have hfac_le : 2 * parRL w₁ rest a b β * β ^ parEIn w₁ rest a b ≤
      3 * β ^ (parRExp w₁ rest a b + parEIn w₁ rest a b) := by
    unfold parRL; rw [pow_add]
    nlinarith [Nat.one_le_pow (parRExp w₁ rest a b) β hβpos,
               Nat.one_le_pow (parEIn w₁ rest a b) β hβpos]
  have hpow_pos : 0 < β ^ (M + parRExp w₁ rest a b + parEIn w₁ rest a b) := pow_pos hβpos _
  have h7 : 7 < β ^ 2 := by have := h.hβ1; nlinarith
  calc parKOut rest a b β + (parKOut rest a b β + parFMax N w₁ rest a b β N' + 1) *
        (2 * parRL w₁ rest a b β * β ^ parEIn w₁ rest a b)
      ≤ β ^ M + (2 * β ^ M) * (3 * β ^ (parRExp w₁ rest a b + parEIn w₁ rest a b)) :=
        Nat.add_le_add hk_le (Nat.mul_le_mul hsum_le hfac_le)
    _ ≤ β ^ (M + parRExp w₁ rest a b + parEIn w₁ rest a b) +
        6 * β ^ (M + parRExp w₁ rest a b + parEIn w₁ rest a b) := by
        have hM_le : β ^ M ≤ β ^ (M + parRExp w₁ rest a b + parEIn w₁ rest a b) :=
          Nat.pow_le_pow_right hβpos (by omega)
        have hmul_eq : (2 * β ^ M) * (3 * β ^ (parRExp w₁ rest a b + parEIn w₁ rest a b)) =
            6 * β ^ (M + parRExp w₁ rest a b + parEIn w₁ rest a b) := by
          rw [show M + parRExp w₁ rest a b + parEIn w₁ rest a b =
            M + (parRExp w₁ rest a b + parEIn w₁ rest a b) by omega, pow_add]; ring
        omega
    _ = 7 * β ^ (M + parRExp w₁ rest a b + parEIn w₁ rest a b) := by ring
    _ < β ^ 2 * β ^ (M + parRExp w₁ rest a b + parEIn w₁ rest a b) :=
        Nat.mul_lt_mul_of_pos_right h7 hpow_pos
    _ = β ^ parEParam ((w₁ + 1) :: rest) a b := by rw [parEParam_succ_cons, pow_add]; ring

theorem par_rhoIn_mul_le (h : ParStepHyp N u bCell wEff C w₁ rest kC T' a b c lam β Λ₀)
    {ρ uVal : ℝ} (hρ_lo : (β : ℝ)⁻¹ ^ a ≤ ρ) (hu : 0 ≤ uVal) :
    parRhoIn w₁ rest a b β ρ *
      (2 * (parRL w₁ rest a b β : ℝ) * ((w₁ + 1 : ℕ) : ℝ) * ((wEff + 1 : ℕ) : ℝ) * uVal) ≤
      (parEpsBurst w₁ rest a b β ρ / ((w₁ + 1 : ℕ) : ℝ)) / (128 * (wEff : ℝ)) * uVal := by
  have hβpos : (0 : ℝ) < (β : ℝ) := by have := h.hβ1; positivity
  have hw_pos : (0 : ℝ) < (wEff : ℝ) := by have := h.hw24; positivity
  have hr_pos : (0 : ℝ) < (parRL w₁ rest a b β : ℝ) := by have := par_rL_pos h; positivity
  have hW_pos : (0 : ℝ) < ((w₁ + 1 : ℕ) : ℝ) := by positivity
  obtain ⟨heps_pos, _, _⟩ := par_epsBurst_bounds h hρ_lo
  unfold parRhoIn
  have hsimp :
      parEpsBurst w₁ rest a b β ρ / (512 * (parRL w₁ rest a b β : ℝ) * (β : ℝ) ^ 4) *
        (2 * (parRL w₁ rest a b β : ℝ) * ((w₁ + 1 : ℕ) : ℝ) * ((wEff + 1 : ℕ) : ℝ) * uVal) =
      parEpsBurst w₁ rest a b β ρ *
        ((((w₁ + 1 : ℕ) : ℝ) * ((wEff + 1 : ℕ) : ℝ)) / (256 * (β : ℝ) ^ 4)) * uVal := by
    field_simp; ring
  rw [hsimp, show (parEpsBurst w₁ rest a b β ρ / ((w₁ + 1 : ℕ) : ℝ)) / (128 * (wEff : ℝ)) * uVal =
      parEpsBurst w₁ rest a b β ρ * (1 / (128 * ((w₁ + 1 : ℕ) : ℝ) * (wEff : ℝ))) * uVal by
    field_simp]
  apply mul_le_mul_of_nonneg_right _ hu
  apply mul_le_mul_of_nonneg_left _ heps_pos.le
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hWβ : w₁ + 1 ≤ β := par_W_le_beta h
  have hw1 : 1 ≤ wEff := by have := h.hw24; omega
  have hwβ := h.hβwEff
  have hnat : (w₁ + 1) * (wEff + 1) * (128 * (w₁ + 1) * wEff) ≤ 1 * (256 * β ^ 4) := by
    have h1 : (w₁ + 1) * (w₁ + 1) ≤ β * β := Nat.mul_le_mul hWβ hWβ
    have h2 : (wEff + 1) * wEff ≤ 2 * (β * β) := by nlinarith
    calc (w₁ + 1) * (wEff + 1) * (128 * (w₁ + 1) * wEff)
        = 128 * ((w₁ + 1) * (w₁ + 1)) * ((wEff + 1) * wEff) := by ring
      _ ≤ 128 * (β * β) * (2 * (β * β)) := Nat.mul_le_mul (Nat.mul_le_mul_left 128 h1) h2
      _ = 1 * (256 * β ^ 4) := by ring
  exact_mod_cast hnat

theorem par_sIn_params (h : ParStepHyp N u bCell wEff C w₁ rest kC T' a b c lam β Λ₀)
    {B : ℕ} {ρ uCard : ℝ}
    (hB : (B : ℝ) ≤ (N : ℝ) / (β : ℝ) ^ parDParam ((w₁ + 1) :: rest) a b)
    (hρ_lo : (β : ℝ)⁻¹ ^ a ≤ ρ)
    (huCard : (2 : ℝ) ^ u / ((C : ℝ) ^ kC * (β : ℝ) ^ c) ≤ uCard) :
    (β : ℝ)⁻¹ ^ parAIn w₁ rest a b ≤ parRhoIn w₁ rest a b β ρ ∧
    (B : ℝ) + (parRL w₁ rest a b β : ℝ) * ((w₁ + 1 : ℕ) : ℝ) * ((wEff + 1 : ℕ) : ℝ) *
        (parSBurst N w₁ rest a b β : ℝ) * (wEff : ℝ) ≤
      (N : ℝ) / (β : ℝ) ^ parDIn w₁ rest a b ∧
    (2 : ℝ) ^ u / ((C : ℝ) ^ (kC + 1) * (β : ℝ) ^ parCIn w₁ rest a b c) ≤
      (1 / 2 : ℝ) * parUTarget N wEff C w₁ rest a b β ρ uCard ∧
    parRhoIn w₁ rest a b β ρ *
      (2 * (parRL w₁ rest a b β : ℝ) * ((w₁ + 1 : ℕ) : ℝ) * ((wEff + 1 : ℕ) : ℝ) *
        parUTarget N wEff C w₁ rest a b β ρ uCard) ≤
      (parEpsBurst w₁ rest a b β ρ / ((w₁ + 1 : ℕ) : ℝ)) / (128 * (wEff : ℝ)) *
        parUTarget N wEff C w₁ rest a b β ρ uCard := by
  have hβpos : 0 < β := by have := h.hβ1; omega
  have hβ1 : (1 : ℝ) ≤ (β : ℝ) := by have := h.hβ1; exact_mod_cast (show 1 ≤ β by omega)
  have hw_pos : (0 : ℝ) < (wEff : ℝ) := by have := h.hw24; positivity
  have hC_pos : (0 : ℝ) < (C : ℝ) := by have := h.hC; positivity
  have hN_pos : (0 : ℝ) < (N : ℝ) := by have := h.hN; positivity
  have hwβ : (wEff : ℝ) ≤ (β : ℝ) := by exact_mod_cast h.hβwEff
  have hWβ : ((w₁ + 1 : ℕ) : ℝ) ≤ (β : ℝ) := by exact_mod_cast par_W_le_beta h
  obtain ⟨heps_pos, _, heps_ge⟩ := par_epsBurst_bounds h hρ_lo
  have hepsW_ge := par_epsDivW_ge h hρ_lo
  obtain ⟨_, hs_lo, _, hs_mul⟩ := par_sBurst_bounds h
  have h1 : (β : ℝ)⁻¹ ^ parAIn w₁ rest a b ≤ parRhoIn w₁ rest a b β ρ := by
    have hr_pos : (0 : ℝ) < (parRL w₁ rest a b β : ℝ) := by have := par_rL_pos h; positivity
    unfold parRhoIn
    rw [inv_pow, show ((β : ℝ) ^ parAIn w₁ rest a b)⁻¹ = 1 / (β : ℝ) ^ parAIn w₁ rest a b by ring,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have h8192 : (8192 : ℝ) ≤ (β : ℝ) ^ 2 := by
      have hnat : 8192 ≤ β ^ 2 := by have := h.hβ1; nlinarith
      exact_mod_cast hnat
    have hmul : 16 * (β : ℝ) ^ (a + 2 * parRExp w₁ rest a b) * parEpsBurst w₁ rest a b β ρ ≥ 1 := by
      have := (div_le_iff₀ (show (0 : ℝ) < 16 * (β : ℝ) ^ (a + 2 * parRExp w₁ rest a b) by
        positivity)).mp heps_ge
      linarith
    have hr_eq : (parRL w₁ rest a b β : ℝ) = (β : ℝ) ^ parRExp w₁ rest a b := by
      unfold parRL; push_cast; rfl
    have hden_le : 512 * (parRL w₁ rest a b β : ℝ) * (β : ℝ) ^ 4 *
        (16 * (β : ℝ) ^ (a + 2 * parRExp w₁ rest a b)) ≤ (β : ℝ) ^ parAIn w₁ rest a b := by
      rw [hr_eq]
      calc 512 * (β : ℝ) ^ parRExp w₁ rest a b * (β : ℝ) ^ 4 *
            (16 * (β : ℝ) ^ (a + 2 * parRExp w₁ rest a b))
          = 8192 * (β : ℝ) ^ (a + 3 * parRExp w₁ rest a b + 4) := by
              rw [show a + 3 * parRExp w₁ rest a b + 4 =
                parRExp w₁ rest a b + 4 + (a + 2 * parRExp w₁ rest a b) by omega,
                pow_add, pow_add]; ring
        _ ≤ (β : ℝ) ^ 2 * (β : ℝ) ^ (a + 3 * parRExp w₁ rest a b + 4) :=
            mul_le_mul_of_nonneg_right h8192 (by positivity)
        _ = (β : ℝ) ^ parAIn w₁ rest a b := by
            unfold parAIn
            rw [show a + 3 * parRExp w₁ rest a b + 6 =
              (a + 3 * parRExp w₁ rest a b + 4) + 2 by omega, pow_add]; ring
    have hcancel : (512 * (parRL w₁ rest a b β : ℝ) * (β : ℝ) ^ 4) *
        (16 * (β : ℝ) ^ (a + 2 * parRExp w₁ rest a b)) ≤
        (parEpsBurst w₁ rest a b β ρ * (β : ℝ) ^ parAIn w₁ rest a b) *
        (16 * (β : ℝ) ^ (a + 2 * parRExp w₁ rest a b)) := by
      calc _ ≤ (β : ℝ) ^ parAIn w₁ rest a b * 1 := by linarith
        _ ≤ (β : ℝ) ^ parAIn w₁ rest a b *
            (16 * (β : ℝ) ^ (a + 2 * parRExp w₁ rest a b) * parEpsBurst w₁ rest a b β ρ) :=
            mul_le_mul_of_nonneg_left hmul (by positivity)
        _ = _ := by ring
    linarith [le_of_mul_le_mul_right hcancel (by positivity)]
  have h2 : (B : ℝ) + (parRL w₁ rest a b β : ℝ) * ((w₁ + 1 : ℕ) : ℝ) * ((wEff + 1 : ℕ) : ℝ) *
      (parSBurst N w₁ rest a b β : ℝ) * (wEff : ℝ) ≤ (N : ℝ) / (β : ℝ) ^ parDIn w₁ rest a b := by
    have hB_half : (B : ℝ) ≤ (1 / 2 : ℝ) * ((N : ℝ) / (β : ℝ) ^ parDIn w₁ rest a b) := by
      refine le_trans hB ?_
      rw [show (1 / 2 : ℝ) * ((N : ℝ) / (β : ℝ) ^ parDIn w₁ rest a b) =
        (N : ℝ) / (2 * (β : ℝ) ^ parDIn w₁ rest a b) by ring]
      apply div_le_div_of_nonneg_left hN_pos.le (by positivity)
      have hd_ge : parDIn w₁ rest a b + 1 ≤ parDParam ((w₁ + 1) :: rest) a b := by
        have := parDParam_succ_ge_in w₁ rest a b; omega
      have h2β : (2 : ℝ) ≤ (β : ℝ) := by have := h.hβ1; exact_mod_cast (show 2 ≤ β by omega)
      calc 2 * (β : ℝ) ^ parDIn w₁ rest a b ≤ (β : ℝ) * (β : ℝ) ^ parDIn w₁ rest a b := by gcongr
        _ = (β : ℝ) ^ (parDIn w₁ rest a b + 1) := by rw [← pow_succ']
        _ ≤ (β : ℝ) ^ parDParam ((w₁ + 1) :: rest) a b := pow_le_pow_right₀ hβ1 hd_ge
    have hQ_half :
        (parRL w₁ rest a b β : ℝ) * ((w₁ + 1 : ℕ) : ℝ) * ((wEff + 1 : ℕ) : ℝ) *
          (parSBurst N w₁ rest a b β : ℝ) * (wEff : ℝ) ≤
        (1 / 2 : ℝ) * ((N : ℝ) / (β : ℝ) ^ parDIn w₁ rest a b) := by
      have hsR : 8 * (parRL w₁ rest a b β : ℝ) * (β : ℝ) ^ (parDIn w₁ rest a b + 3) *
          (parSBurst N w₁ rest a b β : ℝ) ≤ (N : ℝ) := by exact_mod_cast hs_mul
      have hwww : ((w₁ + 1 : ℕ) : ℝ) * ((wEff + 1 : ℕ) : ℝ) * (wEff : ℝ) ≤ 2 * (β : ℝ) ^ 3 := by
        have hnat : (w₁ + 1) * (wEff + 1) * wEff ≤ 2 * β ^ 3 := by
          have h1 := par_W_le_beta h
          have h2 : (wEff + 1) * wEff ≤ 2 * β ^ 2 := by have := h.hw24; have := h.hβwEff; nlinarith
          calc (w₁ + 1) * (wEff + 1) * wEff = (w₁ + 1) * ((wEff + 1) * wEff) := by ring
            _ ≤ β * (2 * β ^ 2) := Nat.mul_le_mul h1 h2
            _ = 2 * β ^ 3 := by ring
        exact_mod_cast hnat
      rw [show (1 / 2 : ℝ) * ((N : ℝ) / (β : ℝ) ^ parDIn w₁ rest a b) =
        (N : ℝ) / (2 * (β : ℝ) ^ parDIn w₁ rest a b) by ring, le_div_iff₀ (by positivity)]
      calc (parRL w₁ rest a b β : ℝ) * ((w₁ + 1 : ℕ) : ℝ) * ((wEff + 1 : ℕ) : ℝ) *
            (parSBurst N w₁ rest a b β : ℝ) * (wEff : ℝ) * (2 * (β : ℝ) ^ parDIn w₁ rest a b)
          = 2 * (parRL w₁ rest a b β : ℝ) * (parSBurst N w₁ rest a b β : ℝ) *
            (β : ℝ) ^ parDIn w₁ rest a b * (((w₁ + 1 : ℕ) : ℝ) * ((wEff + 1 : ℕ) : ℝ) * (wEff : ℝ)) := by
              ring
        _ ≤ 2 * (parRL w₁ rest a b β : ℝ) * (parSBurst N w₁ rest a b β : ℝ) *
            (β : ℝ) ^ parDIn w₁ rest a b * (2 * (β : ℝ) ^ 3) :=
            mul_le_mul_of_nonneg_left hwww (by positivity)
        _ = 4 * (parRL w₁ rest a b β : ℝ) * (β : ℝ) ^ (parDIn w₁ rest a b + 3) *
            (parSBurst N w₁ rest a b β : ℝ) := by rw [pow_add]; ring
        _ ≤ 8 * (parRL w₁ rest a b β : ℝ) * (β : ℝ) ^ (parDIn w₁ rest a b + 3) *
            (parSBurst N w₁ rest a b β : ℝ) := by
            nlinarith [show (0 : ℝ) ≤ (parRL w₁ rest a b β : ℝ) *
              (β : ℝ) ^ (parDIn w₁ rest a b + 3) * (parSBurst N w₁ rest a b β : ℝ) by positivity]
        _ ≤ (N : ℝ) := hsR
    linarith
  have h3 : (2 : ℝ) ^ u / ((C : ℝ) ^ (kC + 1) * (β : ℝ) ^ parCIn w₁ rest a b c) ≤
      (1 / 2 : ℝ) * parUTarget N wEff C w₁ rest a b β ρ uCard := by
    unfold parUTarget
    set ε' := parEpsBurst w₁ rest a b β ρ / ((w₁ + 1 : ℕ) : ℝ)
    rw [show (1 / 2 : ℝ) * (ε' * (parSBurst N w₁ rest a b β : ℝ) /
          (128 * ((C * N : ℕ) : ℝ) * (wEff : ℝ)) * uCard) =
        ε' * (parSBurst N w₁ rest a b β : ℝ) * uCard /
          (256 * (C : ℝ) * (N : ℝ) * (wEff : ℝ)) by push_cast; ring]
    have hprod :
        (N : ℝ) * (2 : ℝ) ^ u /
          (256 * (C : ℝ) ^ kC * (β : ℝ) ^ (a + 3 * parRExp w₁ rest a b + parDIn w₁ rest a b + c + 4)) ≤
        ε' * (parSBurst N w₁ rest a b β : ℝ) * uCard := by
      have hm1 := mul_le_mul hepsW_ge hs_lo (by positivity) (by positivity)
      have hm2 := mul_le_mul hm1 huCard (by positivity) (by positivity)
      refine le_trans ?_ hm2; apply le_of_eq
      have hexp : a + 3 * parRExp w₁ rest a b + parDIn w₁ rest a b + c + 4 =
          (a + 2 * parRExp w₁ rest a b + 1) + (parRExp w₁ rest a b + parDIn w₁ rest a b + 3) + c := by
        omega
      rw [hexp, pow_add, pow_add]; ring
    refine le_trans ?_ (div_le_div_of_nonneg_right hprod
      (show (0 : ℝ) ≤ 256 * (C : ℝ) * (N : ℝ) * (wEff : ℝ) by positivity))
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have h65536 : (65536 : ℝ) ≤ (β : ℝ) := by
      have hnat : 65536 ≤ β := by have := h.hβ1; omega
      exact_mod_cast hnat
    calc (2 : ℝ) ^ u * (256 * (C : ℝ) ^ kC *
          (β : ℝ) ^ (a + 3 * parRExp w₁ rest a b + parDIn w₁ rest a b + c + 4) *
          (256 * (C : ℝ) * (N : ℝ) * (wEff : ℝ)))
        ≤ (2 : ℝ) ^ u * (256 * (C : ℝ) ^ kC *
          (β : ℝ) ^ (a + 3 * parRExp w₁ rest a b + parDIn w₁ rest a b + c + 4) *
          (256 * (C : ℝ) * (N : ℝ) * (β : ℝ))) := by gcongr
      _ = (N : ℝ) * (2 : ℝ) ^ u * (C : ℝ) ^ (kC + 1) *
          ((65536 : ℝ) * (β : ℝ) ^ (a + 3 * parRExp w₁ rest a b + parDIn w₁ rest a b + c + 5)) := by
            rw [pow_succ (C : ℝ) kC, pow_succ (β : ℝ)]; ring
      _ ≤ (N : ℝ) * (2 : ℝ) ^ u * (C : ℝ) ^ (kC + 1) *
          ((β : ℝ) * (β : ℝ) ^ (a + 3 * parRExp w₁ rest a b + parDIn w₁ rest a b + c + 5)) := by gcongr
      _ = (N : ℝ) * (2 : ℝ) ^ u * ((C : ℝ) ^ (kC + 1) * (β : ℝ) ^ parCIn w₁ rest a b c) := by
            unfold parCIn; rw [← pow_succ']; ring
  have huTarget_nonneg : 0 ≤ parUTarget N wEff C w₁ rest a b β ρ uCard := by
    have : 0 ≤ (2 : ℝ) ^ u / ((C : ℝ) ^ (kC + 1) * (β : ℝ) ^ parCIn w₁ rest a b c) := by positivity
    linarith
  exact ⟨h1, h2, h3, par_rhoIn_mul_le h hρ_lo huTarget_nonneg⟩

end StepInequalities

end CellProbeMembership.Parallel
