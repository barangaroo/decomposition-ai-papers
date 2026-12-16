import Solution.Defs

/-!
# Recursive Exponent Bounds and Step-1 Base-`β` Parameter Inequalities

This module provides:
1. Clean `rfl` accessors and unfolding lemmas for `recParams` and `eMax` (avoiding `whnf` blowup).
2. The uniform double-exponential upper bounds `dParam_eParam_le`, `eMax_le`, `depthExp_le_thm`,
   and the positivity bound `depthExp_pos`.
3. The concrete base-`β` parameter package `StepHyp` and every Step-1 / Step-2 inequality used
   in the inductive step (`InductiveBound.lean`).
-/

namespace CellProbeMembership.Internal

/-! ## 1. Recursive Parameter Accessors and Equation Lemmas -/

/-- Cache-size exponent `d(L, a, b) := (recParams L a b).1`. -/
def dParam (L a b : ℕ) : ℕ := (recParams L a b).1

/-- Batch-count exponent `e(L, a, b) := (recParams L a b).2`. -/
def eParam (L a b : ℕ) : ℕ := (recParams L a b).2

/-- Outer-call cache exponent `d_out := d(L, a + 1, b + 1)`. -/
def dOut (L a b : ℕ) : ℕ := dParam L (a + 1) (b + 1)

/-- Outer-call batch exponent `e_out := e(L, a + 1, b + 1)`. -/
def eOut (L a b : ℕ) : ℕ := eParam L (a + 1) (b + 1)

/-- Snapshot-list exponent `r_exp := d_out + a + 3`. -/
def rExp (L a b : ℕ) : ℕ := dOut L a b + a + 3

/-- Stage-size exponent `b_in := r_exp + max (d_out + 3) (e_out + b + 3)`. -/
def bIn (L a b : ℕ) : ℕ := rExp L a b + max (dOut L a b + 3) (eOut L a b + b + 3)

/-- Inner-call density exponent `a_in := a + 3 * r_exp + 4`. -/
def aIn (L a b : ℕ) : ℕ := a + 3 * rExp L a b + 4

/-- Inner-call operation-budget exponent `b'_in := b_in + 1`. -/
def bInP (L a b : ℕ) : ℕ := bIn L a b + 1

/-- Inner-call cache exponent `d_in := d(L, a_in, b'_in)`. -/
def dIn (L a b : ℕ) : ℕ := dParam L (aIn L a b) (bInP L a b)

/-- Inner-call batch exponent `e_in := e(L, a_in, b'_in)`. -/
def eIn (L a b : ℕ) : ℕ := eParam L (aIn L a b) (bInP L a b)

/-- Inner-call universe exponent `c_in := a + 3 * r_exp + d_in + c + 4`. -/
def cIn (L a b c : ℕ) : ℕ := a + 3 * rExp L a b + dIn L a b + c + 4

/-- Outer-call false-positive exponent `λ_out := λ + r_exp + 1`. -/
def lamOut (L a b lam : ℕ) : ℕ := lam + rExp L a b + 1

/-- Local scaling-base exponent `E_{L+1}` for level `L + 1`. -/
def eStep (L a b c lam : ℕ) : ℕ :=
  dParam (L + 1) a b + bIn L a b + 5 * rExp L a b + 2 * a + dIn L a b + c + lam + 20

theorem dParam_zero (a b : ℕ) : dParam 0 a b = a + b + 2 := rfl

theorem eParam_zero (a b : ℕ) : eParam 0 a b = 1 := rfl

theorem dParam_succ (L a b : ℕ) :
    dParam (L + 1) a b =
      max (dOut L a b + rExp L a b + 2) (dIn L a b + 3 * rExp L a b + a + 5) := rfl

theorem eParam_succ (L a b : ℕ) :
    eParam (L + 1) a b = max (eOut L a b) (bIn L a b) + rExp L a b + eIn L a b + 2 := rfl

theorem eMax_zero (a b c lam : ℕ) : eMax 0 a b c lam = a + b + c + lam + 10 := rfl

theorem eMax_succ (L a b c lam : ℕ) :
    eMax (L + 1) a b c lam =
      max (eStep L a b c lam)
        (max (eMax L (aIn L a b) (bInP L a b) (cIn L a b c) lam)
          (eMax L (a + 1) (b + 1) c (lamOut L a b lam))) := rfl

theorem eStep_le_eMax (L a b c lam : ℕ) : eStep L a b c lam ≤ eMax (L + 1) a b c lam := by
  rw [eMax_succ]
  exact le_max_left _ _

theorem eMax_in_le_eMax (L a b c lam : ℕ) :
    eMax L (aIn L a b) (bInP L a b) (cIn L a b c) lam ≤ eMax (L + 1) a b c lam := by
  rw [eMax_succ]
  exact le_trans (le_max_left _ _) (le_max_right _ _)

theorem eMax_out_le_eMax (L a b c lam : ℕ) :
    eMax L (a + 1) (b + 1) c (lamOut L a b lam) ≤ eMax (L + 1) a b c lam := by
  rw [eMax_succ]
  exact le_trans (le_max_right _ _) (le_max_right _ _)

theorem bIn_ge_dOut (L a b : ℕ) : rExp L a b + dOut L a b + 3 ≤ bIn L a b := by
  unfold bIn
  omega

theorem bIn_ge_eOut (L a b : ℕ) : rExp L a b + eOut L a b + b + 3 ≤ bIn L a b := by
  unfold bIn
  omega

theorem dParam_succ_ge_out (L a b : ℕ) :
    dOut L a b + rExp L a b + 2 ≤ dParam (L + 1) a b := by
  rw [dParam_succ]
  exact le_max_left _ _

theorem dParam_succ_ge_in (L a b : ℕ) :
    dIn L a b + 3 * rExp L a b + a + 5 ≤ dParam (L + 1) a b := by
  rw [dParam_succ]
  exact le_max_right _ _

theorem eParam_succ_ge_out (L a b : ℕ) :
    eOut L a b + rExp L a b + eIn L a b + 2 ≤ eParam (L + 1) a b := by
  rw [eParam_succ]
  omega

theorem eParam_succ_ge_bIn (L a b : ℕ) :
    bIn L a b + rExp L a b + eIn L a b + 2 ≤ eParam (L + 1) a b := by
  rw [eParam_succ]
  omega

theorem dParam_ge_two (L a b : ℕ) : 2 ≤ dParam L a b := by
  cases L with
  | zero => rw [dParam_zero]; omega
  | succ L => rw [dParam_succ]; omega

theorem eParam_pos (L a b : ℕ) : 1 ≤ eParam L a b := by
  cases L with
  | zero => rw [eParam_zero]
  | succ L => rw [eParam_succ]; omega

theorem eMax_ge_ten (L a b c lam : ℕ) : 10 ≤ eMax L a b c lam := by
  cases L with
  | zero => rw [eMax_zero]; omega
  | succ L =>
      have h := eStep_le_eMax L a b c lam
      unfold eStep at h
      omega

/-! ## 2. Uniform Double-Exponential Upper Bounds -/

private theorem two_pow_succ_sub_one (L : ℕ) : 2 ^ (L + 1) - 1 = 2 * (2 ^ L - 1) + 1 := by
  have h1 : 1 ≤ 2 ^ L := Nat.one_le_two_pow
  rw [pow_succ']
  omega

private theorem pow_two_pow_succ_sub_one (k L : ℕ) :
    k ^ (2 ^ (L + 1) - 1) = k * (k ^ (2 ^ L - 1)) ^ 2 := by
  rw [two_pow_succ_sub_one, pow_succ, pow_mul']
  ring

private theorem rec_step_aux {L a b M : ℕ} (hM : 1 ≤ M)
    (ih : ∀ a' b', dParam L a' b' ≤ M * (a' + b' + 2) ∧ eParam L a' b' ≤ M * (a' + b' + 2)) :
    dOut L a b ≤ 2 * M * (a + b + 2) ∧
    eOut L a b ≤ 2 * M * (a + b + 2) ∧
    2 * rExp L a b ≤ 7 * M * (a + b + 2) ∧
    bIn L a b ≤ 7 * M * (a + b + 2) ∧
    aIn L a b + bInP L a b + 2 ≤ 21 * M * (a + b + 2) ∧
    dIn L a b ≤ 21 * M ^ 2 * (a + b + 2) ∧
    eIn L a b ≤ 21 * M ^ 2 * (a + b + 2) := by
  set S := a + b + 2 with hS_def
  have hS : 2 ≤ S := by omega
  have hMS : S ≤ M * S := Nat.le_mul_of_pos_left S (by omega)
  have hout := ih (a + 1) (b + 1)
  have hdOut : dOut L a b ≤ 2 * M * S := by
    have : a + 1 + (b + 1) + 2 ≤ 2 * S := by omega
    calc dOut L a b ≤ M * (a + 1 + (b + 1) + 2) := hout.1
      _ ≤ M * (2 * S) := Nat.mul_le_mul_left M this
      _ = 2 * M * S := by ring
  have heOut : eOut L a b ≤ 2 * M * S := by
    have : a + 1 + (b + 1) + 2 ≤ 2 * S := by omega
    calc eOut L a b ≤ M * (a + 1 + (b + 1) + 2) := hout.2
      _ ≤ M * (2 * S) := Nat.mul_le_mul_left M this
      _ = 2 * M * S := by ring
  have hrExp : 2 * rExp L a b ≤ 7 * M * S := by
    have : rExp L a b = dOut L a b + a + 3 := rfl
    nlinarith
  have hbIn : bIn L a b ≤ 7 * M * S := by
    have : bIn L a b = rExp L a b + max (dOut L a b + 3) (eOut L a b + b + 3) := rfl
    have h1 : 2 * (dOut L a b + 3) ≤ 7 * M * S := by nlinarith
    have h2 : 2 * (eOut L a b + b + 3) ≤ 7 * M * S := by nlinarith
    have hm : 2 * max (dOut L a b + 3) (eOut L a b + b + 3) ≤ 7 * M * S := by omega
    nlinarith
  have hSumIn : aIn L a b + bInP L a b + 2 ≤ 21 * M * S := by
    have ha : aIn L a b = a + 3 * rExp L a b + 4 := rfl
    have hb : bInP L a b = bIn L a b + 1 := rfl
    nlinarith
  have hinn := ih (aIn L a b) (bInP L a b)
  have hdIn : dIn L a b ≤ 21 * M ^ 2 * S := by
    calc dIn L a b ≤ M * (aIn L a b + bInP L a b + 2) := hinn.1
      _ ≤ M * (21 * M * S) := Nat.mul_le_mul_left M hSumIn
      _ = 21 * M ^ 2 * S := by ring
  have heIn : eIn L a b ≤ 21 * M ^ 2 * S := by
    calc eIn L a b ≤ M * (aIn L a b + bInP L a b + 2) := hinn.2
      _ ≤ M * (21 * M * S) := Nat.mul_le_mul_left M hSumIn
      _ = 21 * M ^ 2 * S := by ring
  exact ⟨hdOut, heOut, hrExp, hbIn, hSumIn, hdIn, heIn⟩

theorem dParam_eParam_le (L a b : ℕ) :
    dParam L a b ≤ 40 ^ (2 ^ L - 1) * (a + b + 2) ∧
    eParam L a b ≤ 40 ^ (2 ^ L - 1) * (a + b + 2) := by
  induction L generalizing a b with
  | zero =>
      simp only [pow_zero, Nat.sub_self, one_mul, dParam_zero, eParam_zero]
      omega
  | succ L ih =>
      set M := 40 ^ (2 ^ L - 1)
      set S := a + b + 2
      have hM : 1 ≤ M := Nat.one_le_pow _ _ (by omega)
      have hM2 : M ≤ M ^ 2 := by nlinarith
      have hS : 2 ≤ S := by omega
      have hMS : S ≤ M * S := Nat.le_mul_of_pos_left S (by omega)
      have hM2S : M * S ≤ M ^ 2 * S := Nat.mul_le_mul_right S hM2
      obtain ⟨hdOut, heOut, hrExp, hbIn, _, hdIn, heIn⟩ := rec_step_aux (a := a) (b := b) hM ih
      change dOut L a b ≤ 2 * M * S at hdOut
      change eOut L a b ≤ 2 * M * S at heOut
      change 2 * rExp L a b ≤ 7 * M * S at hrExp
      change bIn L a b ≤ 7 * M * S at hbIn
      change dIn L a b ≤ 21 * M ^ 2 * S at hdIn
      change eIn L a b ≤ 21 * M ^ 2 * S at heIn
      rw [pow_two_pow_succ_sub_one 40 L]
      change dParam (L + 1) a b ≤ 40 * M ^ 2 * S ∧ eParam (L + 1) a b ≤ 40 * M ^ 2 * S
      have haS : a + 2 ≤ S := by omega
      have h2_le : 2 ≤ M ^ 2 * S := le_trans hS (le_trans hMS hM2S)
      constructor
      · rw [dParam_succ]
        apply max_le
        · linarith
        · linarith
      · rw [eParam_succ]
        have hm : max (eOut L a b) (bIn L a b) ≤ 7 * M * S := max_le (by linarith) hbIn
        linarith

theorem eMax_le (L a b c lam : ℕ) :
    eMax L a b c lam ≤ 128 ^ (2 ^ L - 1) * (a + b + 2) + c + lam + 8 := by
  induction L generalizing a b c lam with
  | zero =>
      simp only [pow_zero, Nat.sub_self, one_mul, eMax_zero]
      omega
  | succ L ih =>
      set M := 40 ^ (2 ^ L - 1)
      set K := 128 ^ (2 ^ L - 1)
      set S := a + b + 2
      have hM : 1 ≤ M := Nat.one_le_pow _ _ (by omega)
      have hMK : M ≤ K := Nat.pow_le_pow_left (by omega) _
      have hK : 1 ≤ K := le_trans hM hMK
      have hS : 2 ≤ S := by omega
      have hKS : S ≤ K * S := Nat.le_mul_of_pos_left S (by omega)
      have hK2S : K * S ≤ K ^ 2 * S := Nat.mul_le_mul_right S (by nlinarith)
      have hMKS : M * S ≤ K * S := Nat.mul_le_mul_right S hMK
      have hM2K2 : M ^ 2 ≤ K ^ 2 := Nat.pow_le_pow_left hMK 2
      have hM2K2S : M ^ 2 * S ≤ K ^ 2 * S := Nat.mul_le_mul_right S hM2K2
      have haS : a + 2 ≤ S := by omega
      obtain ⟨_, _, hrExp, hbIn, hSumIn, hdIn, _⟩ :=
        rec_step_aux (a := a) (b := b) hM (fun a' b' => dParam_eParam_le L a' b')
      change 2 * rExp L a b ≤ 7 * M * S at hrExp
      change bIn L a b ≤ 7 * M * S at hbIn
      change aIn L a b + bInP L a b + 2 ≤ 21 * M * S at hSumIn
      change dIn L a b ≤ 21 * M ^ 2 * S at hdIn
      have hdL : dParam (L + 1) a b ≤ 40 * K ^ 2 * S := by
        have h := (dParam_eParam_le (L + 1) a b).1
        rw [pow_two_pow_succ_sub_one 40 L] at h
        change dParam (L + 1) a b ≤ 40 * M ^ 2 * S at h
        linarith
      rw [eMax_succ, pow_two_pow_succ_sub_one 128 L]
      change max (eStep L a b c lam)
          (max (eMax L (aIn L a b) (bInP L a b) (cIn L a b c) lam)
            (eMax L (a + 1) (b + 1) c (lamOut L a b lam))) ≤
        128 * K ^ 2 * S + c + lam + 8
      apply max_le
      · -- eStep branch
        unfold eStep
        linarith
      · apply max_le
        · -- inner recursive call branch
          have hin := ih (aIn L a b) (bInP L a b) (cIn L a b c) lam
          change eMax L (aIn L a b) (bInP L a b) (cIn L a b c) lam ≤
            K * (aIn L a b + bInP L a b + 2) + cIn L a b c + lam + 8 at hin
          have h1 : K * (aIn L a b + bInP L a b + 2) ≤ 21 * K ^ 2 * S := by
            calc K * (aIn L a b + bInP L a b + 2)
                ≤ K * (21 * M * S) := Nat.mul_le_mul_left K hSumIn
              _ ≤ K * (21 * K * S) := Nat.mul_le_mul_left K (by linarith)
              _ = 21 * K ^ 2 * S := by ring
          have hcIn : cIn L a b c = a + 3 * rExp L a b + dIn L a b + c + 4 := rfl
          linarith
        · -- outer recursive call branch
          have hout := ih (a + 1) (b + 1) c (lamOut L a b lam)
          change eMax L (a + 1) (b + 1) c (lamOut L a b lam) ≤
            K * (a + 1 + (b + 1) + 2) + c + lamOut L a b lam + 8 at hout
          have h1 : K * (a + 1 + (b + 1) + 2) ≤ 2 * K * S := by
            have : a + 1 + (b + 1) + 2 ≤ 2 * S := by omega
            calc K * (a + 1 + (b + 1) + 2) ≤ K * (2 * S) := Nat.mul_le_mul_left K this
              _ = 2 * K * S := by ring
          have hlam : lamOut L a b lam = lam + rExp L a b + 1 := rfl
          linarith

theorem depthExp_le_thm (d : ℕ) : depthExp d ≤ 128 ^ (2 ^ d) := by
  have h := eMax_le d 0 1 0 0
  have hpos : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  have hK : 1 ≤ 128 ^ (2 ^ d - 1) := Nat.one_le_pow _ _ (by omega)
  have hpow : 128 ^ (2 ^ d) = 128 * 128 ^ (2 ^ d - 1) := by
    have : 2 ^ d = (2 ^ d - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ']
  unfold depthExp
  omega

theorem depthExp_pos (d : ℕ) : 10 ≤ depthExp d :=
  eMax_ge_ten d 0 1 0 0

/-! ## 3. Concrete Base-`β` Step-1 Parameter Definitions -/

/-- Parameter hypotheses for the inductive step from level `L` to level `L + 1`, with scaling
base `β`, space-factor depth counter `kC`, and initial AMQ false-positive factor `Λ₀ ≥ 1`
(no upper bound `C ≤ β` required). -/
structure StepHyp (N w C L kC T' a b c lam β : ℕ) (Λ₀ : ℝ) : Prop where
  hN : 16 ≤ N
  hw : Nat.ceil (Real.logb 2 (N : ℝ)) + 2 ≤ w
  hC : 1 ≤ C
  hT' : 1 ≤ T'
  hβ1 : 1000000 ≤ β
  hβw : w ≤ β
  hβT : 1000000 * 21 ^ (L + 1) * T' ≤ β
  hΛ₀ : 1 ≤ Λ₀
  hβN : β ^ eMax (L + 1) a b c lam ≤ N
  hβU : (N : ℝ) * (C : ℝ) ^ (kC + (L + 1)) * Λ₀ * (β : ℝ) ^ eMax (L + 1) a b c lam ≤ (2 : ℝ) ^ w

/-- Snapshot-list size `r_L := β ^ r_exp`. -/
def rL (L a b β : ℕ) : ℕ := β ^ rExp L a b

/-- Stage operation budget `n_stage := ⌊N / β ^ b_in⌋`. -/
def nStage (N L a b β : ℕ) : ℕ := N / β ^ bIn L a b

/-- Burst cell budget `s_burst := ⌊N / (8 * r_L * β ^ (d_in + 2))⌋`. -/
def sBurst (N L a b β : ℕ) : ℕ := N / (8 * rL L a b β * β ^ (dIn L a b + 2))

/-- Outer operation budget `N_out := ⌊N' / 2⌋`. -/
def nOut (N' : ℕ) : ℕ := N' / 2

/-- Outer batch-count budget `K_out := β ^ e_out`. -/
def kOut (L a b β : ℕ) : ℕ := β ^ eOut L a b

/-- Maximum per-window write count `D_max := 20 * T' * r_L * n_stage`. -/
def dMax (N L T' a b β : ℕ) : ℕ := 20 * T' * rL L a b β * nStage N L a b β

/-- Maximum failed mini-windows `F_max := ⌊N' / (20 * r_L * n_stage)⌋`. -/
def fMax (N L a b β N' : ℕ) : ℕ := N' / (20 * rL L a b β * nStage N L a b β)

/-- Burst collision threshold `ε_burst := ρ / (4 * (r_L + 1)^2)`. -/
noncomputable def epsBurst (L a b β : ℕ) (ρ : ℝ) : ℝ := ρ / (4 * ((rL L a b β + 1 : ℕ) : ℝ) ^ 2)

/-- Sampling probability `p_1 := 10 / (ρ * (r_L + 1))` for Lemma 3.3. -/
noncomputable def p1 (L a b β : ℕ) (ρ : ℝ) : ℝ := 10 / (ρ * ((rL L a b β + 1 : ℕ) : ℝ))

/-- Outer cache budget `B_out` produced by the Delta-Replay Lemma (independent of `C`). -/
noncomputable def bOut (N w L T' a b β : ℕ) (ρ : ℝ) (B : ℕ) : ℕ :=
  Nat.ceil
    (8 * p1 L a b β ρ * ((T' * N : ℕ) : ℝ) * (w : ℝ) +
      ((rL L a b β + 1 : ℕ) : ℝ) * (B : ℝ) +
      3 * (dMax N L T' a b β : ℝ) * (w : ℝ) +
      5 * (w : ℝ))

/-- Inner density threshold `ρ_in := ε_burst / (256 * r_L * β^2)`. -/
noncomputable def rhoIn (L a b β : ℕ) (ρ : ℝ) : ℝ :=
  epsBurst L a b β ρ / (256 * (rL L a b β : ℝ) * (β : ℝ) ^ 2)

/-- Target sub-universe size `u_target := (ε_burst * s_burst / (64 * (C * N) * w)) * |U|`. -/
noncomputable def uTarget (N w C L a b β : ℕ) (ρ uCard : ℝ) : ℝ :=
  epsBurst L a b β ρ * (sBurst N L a b β : ℝ) / (64 * ((C * N : ℕ) : ℝ) * (w : ℝ)) * uCard

/-! ## 4. Step-1 and Step-2 Parameter Inequalities -/

section StepInequalities

variable {N w C L kC T' a b c lam β : ℕ} {Λ₀ : ℝ}

theorem hβT_in (h : StepHyp N w C L kC T' a b c lam β Λ₀) :
    1000000 * 21 ^ L * (21 * T') ≤ β := by
  have heq : 1000000 * 21 ^ L * (21 * T') = 1000000 * 21 ^ (L + 1) * T' := by
    rw [pow_succ]; ring
  rw [heq]
  exact h.hβT

theorem hβT_out (h : StepHyp N w C L kC T' a b c lam β Λ₀) :
    1000000 * 21 ^ L * (4 * T') ≤ β := by
  have hle : 1000000 * 21 ^ L * (4 * T') ≤ 1000000 * 21 ^ L * (21 * T') :=
    Nat.mul_le_mul_left _ (by omega)
  exact le_trans hle (hβT_in h)

theorem hβT_base (h : StepHyp N w C L kC T' a b c lam β Λ₀) : 1000000 * T' ≤ β := by
  have h1 : 1 ≤ 21 ^ (L + 1) := Nat.one_le_pow _ _ (by omega)
  calc 1000000 * T' = 1000000 * 1 * T' := by ring
    _ ≤ 1000000 * 21 ^ (L + 1) * T' :=
        Nat.mul_le_mul_right T' (Nat.mul_le_mul_left 1000000 h1)
    _ ≤ β := h.hβT

theorem hβN_step (h : StepHyp N w C L kC T' a b c lam β Λ₀) :
    β ^ eStep L a b c lam ≤ N :=
  le_trans (Nat.pow_le_pow_right (by have := h.hβ1; omega) (eStep_le_eMax L a b c lam)) h.hβN

theorem hβU_step (h : StepHyp N w C L kC T' a b c lam β Λ₀) :
    (N : ℝ) * (C : ℝ) ^ (kC + (L + 1)) * Λ₀ * (β : ℝ) ^ eStep L a b c lam ≤ (2 : ℝ) ^ w := by
  have hβ1R : (1 : ℝ) ≤ (β : ℝ) := by have := h.hβ1; exact_mod_cast (show 1 ≤ β by omega)
  have hpow : (β : ℝ) ^ eStep L a b c lam ≤ (β : ℝ) ^ eMax (L + 1) a b c lam :=
    pow_le_pow_right₀ hβ1R (eStep_le_eMax L a b c lam)
  have hnn : 0 ≤ (N : ℝ) * (C : ℝ) ^ (kC + (L + 1)) * Λ₀ := by
    have := h.hΛ₀; positivity
  exact le_trans (mul_le_mul_of_nonneg_left hpow hnn) h.hβU

theorem hβN_in (h : StepHyp N w C L kC T' a b c lam β Λ₀) :
    β ^ eMax L (aIn L a b) (bInP L a b) (cIn L a b c) lam ≤ N :=
  le_trans (Nat.pow_le_pow_right (by have := h.hβ1; omega) (eMax_in_le_eMax L a b c lam)) h.hβN

theorem hβU_in (h : StepHyp N w C L kC T' a b c lam β Λ₀) :
    (N : ℝ) * (C : ℝ) ^ ((kC + 1) + L) * Λ₀ *
      (β : ℝ) ^ eMax L (aIn L a b) (bInP L a b) (cIn L a b c) lam ≤ (2 : ℝ) ^ w := by
  have hβ1R : (1 : ℝ) ≤ (β : ℝ) := by have := h.hβ1; exact_mod_cast (show 1 ≤ β by omega)
  have hpow : (β : ℝ) ^ eMax L (aIn L a b) (bInP L a b) (cIn L a b c) lam ≤
      (β : ℝ) ^ eMax (L + 1) a b c lam :=
    pow_le_pow_right₀ hβ1R (eMax_in_le_eMax L a b c lam)
  have hnn : 0 ≤ (N : ℝ) * (C : ℝ) ^ (kC + (L + 1)) * Λ₀ := by
    have := h.hΛ₀; positivity
  rw [show (kC + 1) + L = kC + (L + 1) by omega]
  exact le_trans (mul_le_mul_of_nonneg_left hpow hnn) h.hβU

theorem hβN_out (h : StepHyp N w C L kC T' a b c lam β Λ₀) :
    β ^ eMax L (a + 1) (b + 1) c (lamOut L a b lam) ≤ N :=
  le_trans (Nat.pow_le_pow_right (by have := h.hβ1; omega) (eMax_out_le_eMax L a b c lam)) h.hβN

theorem hβU_out (h : StepHyp N w C L kC T' a b c lam β Λ₀) :
    (N : ℝ) * (C : ℝ) ^ (kC + L) * Λ₀ *
      (β : ℝ) ^ eMax L (a + 1) (b + 1) c (lamOut L a b lam) ≤ (2 : ℝ) ^ w := by
  have hβ1R : (1 : ℝ) ≤ (β : ℝ) := by have := h.hβ1; exact_mod_cast (show 1 ≤ β by omega)
  have hC1R : (1 : ℝ) ≤ (C : ℝ) := by exact_mod_cast h.hC
  have hCpow : (C : ℝ) ^ (kC + L) ≤ (C : ℝ) ^ (kC + (L + 1)) :=
    pow_le_pow_right₀ hC1R (by omega)
  have hpow : (β : ℝ) ^ eMax L (a + 1) (b + 1) c (lamOut L a b lam) ≤
      (β : ℝ) ^ eMax (L + 1) a b c lam :=
    pow_le_pow_right₀ hβ1R (eMax_out_le_eMax L a b c lam)
  have hΛ₀ : 0 ≤ Λ₀ := by linarith [h.hΛ₀]
  calc (N : ℝ) * (C : ℝ) ^ (kC + L) * Λ₀ *
        (β : ℝ) ^ eMax L (a + 1) (b + 1) c (lamOut L a b lam)
      ≤ (N : ℝ) * (C : ℝ) ^ (kC + (L + 1)) * Λ₀ *
          (β : ℝ) ^ eMax (L + 1) a b c lam := by gcongr
    _ ≤ (2 : ℝ) ^ w := h.hβU

theorem stepHyp_in (h : StepHyp N w C (L + 1) kC T' a b c lam β Λ₀) :
    StepHyp N w C L (kC + 1) (21 * T') (aIn (L + 1) a b) (bInP (L + 1) a b)
      (cIn (L + 1) a b c) lam β Λ₀ where
  hN := h.hN
  hw := h.hw
  hC := h.hC
  hT' := by have := h.hT'; omega
  hβ1 := h.hβ1
  hβw := h.hβw
  hβT := hβT_in h
  hΛ₀ := h.hΛ₀
  hβN := hβN_in h
  hβU := hβU_in h

theorem stepHyp_out (h : StepHyp N w C (L + 1) kC T' a b c lam β Λ₀) :
    StepHyp N w C L kC (4 * T') (a + 1) (b + 1) c (lamOut (L + 1) a b lam) β Λ₀ where
  hN := h.hN
  hw := h.hw
  hC := h.hC
  hT' := by have := h.hT'; omega
  hβ1 := h.hβ1
  hβw := h.hβw
  hβT := hβT_out h
  hΛ₀ := h.hΛ₀
  hβN := hβN_out h
  hβU := hβU_out h

private theorem pow_le_N_of_le_eStep (h : StepHyp N w C L kC T' a b c lam β Λ₀) {k : ℕ}
    (hk : k ≤ eStep L a b c lam) : β ^ k ≤ N :=
  le_trans (Nat.pow_le_pow_right (by have := h.hβ1; omega) hk) (hβN_step h)

private theorem mul_C_pow_le_two_pow_w_of_le_eStep
    (h : StepHyp N w C L kC T' a b c lam β Λ₀) {k : ℕ}
    (hk : k ≤ eStep L a b c lam) : N * C ^ (kC + 1) * β ^ k ≤ 2 ^ w := by
  have hβ1R : (1 : ℝ) ≤ (β : ℝ) := by have := h.hβ1; exact_mod_cast (show 1 ≤ β by omega)
  have hC1R : (1 : ℝ) ≤ (C : ℝ) := by exact_mod_cast h.hC
  have hreal : ((N * C ^ (kC + 1) * β ^ k : ℕ) : ℝ) ≤ ((2 ^ w : ℕ) : ℝ) := by
    push_cast
    calc (N : ℝ) * (C : ℝ) ^ (kC + 1) * (β : ℝ) ^ k
        = (N : ℝ) * (C : ℝ) ^ (kC + 1) * 1 * (β : ℝ) ^ k := by ring
      _ ≤ (N : ℝ) * (C : ℝ) ^ (kC + (L + 1)) * Λ₀ * (β : ℝ) ^ eStep L a b c lam := by
          have hCpow : (C : ℝ) ^ (kC + 1) ≤ (C : ℝ) ^ (kC + (L + 1)) :=
            pow_le_pow_right₀ hC1R (by omega)
          have hβpow : (β : ℝ) ^ k ≤ (β : ℝ) ^ eStep L a b c lam :=
            pow_le_pow_right₀ hβ1R hk
          have hΛ : (1 : ℝ) ≤ Λ₀ := h.hΛ₀
          gcongr
      _ ≤ (2 : ℝ) ^ w := hβU_step h
  exact_mod_cast hreal

private theorem mul_pow_le_two_pow_w_of_le_eStep
    (h : StepHyp N w C L kC T' a b c lam β Λ₀) {k : ℕ}
    (hk : k ≤ eStep L a b c lam) : N * β ^ k ≤ 2 ^ w := by
  have h1 : 1 ≤ C ^ (kC + 1) := Nat.one_le_pow _ _ (by have := h.hC; omega)
  calc N * β ^ k = N * 1 * β ^ k := by ring
    _ ≤ N * C ^ (kC + 1) * β ^ k :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left N h1)
    _ ≤ 2 ^ w := mul_C_pow_le_two_pow_w_of_le_eStep h hk

theorem hw_ge_six (h : StepHyp N w C L kC T' a b c lam β Λ₀) : 6 ≤ w := by
  have h16 : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast h.hN
  have hlog : (4 : ℝ) ≤ Real.logb 2 (N : ℝ) := by
    have h4 : Real.logb 2 ((2 : ℝ) ^ (4 : ℕ)) = 4 := by
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
      norm_num
    have h24 : (2 : ℝ) ^ (4 : ℕ) = 16 := by norm_num
    rw [← h4]
    exact Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith)
  have hceil : (4 : ℝ) ≤ (Nat.ceil (Real.logb 2 (N : ℝ)) : ℝ) :=
    le_trans hlog (Nat.le_ceil _)
  have hceil_nat : 4 ≤ Nat.ceil (Real.logb 2 (N : ℝ)) := by exact_mod_cast hceil
  have := h.hw
  omega

theorem rL_pos (h : StepHyp N w C L kC T' a b c lam β Λ₀) : 1 ≤ rL L a b β :=
  Nat.one_le_pow _ _ (by have := h.hβ1; omega)

private theorem nat_le_two_mul_div {n m : ℕ} (hm : 0 < m) (hmn : m ≤ n) :
    n ≤ 2 * m * (n / m) := by
  have hq : 1 ≤ n / m := Nat.div_pos hmn hm
  have hlt : n < m * (n / m + 1) := by
    have := Nat.div_add_mod n m
    have := Nat.mod_lt n hm
    nlinarith
  nlinarith

theorem nStage_bounds (h : StepHyp N w C L kC T' a b c lam β Λ₀) :
    1 ≤ nStage N L a b β ∧
    (N : ℝ) / (β : ℝ) ^ bInP L a b ≤ (nStage N L a b β : ℝ) ∧
    (N : ℝ) / (2 * (β : ℝ) ^ bIn L a b) ≤ (nStage N L a b β : ℝ) ∧
    nStage N L a b β * β ^ bIn L a b ≤ N ∧
    nStage N L a b β ≤ N := by
  have hβpos : 0 < β := by have := h.hβ1; omega
  have hm_pos : 0 < β ^ bIn L a b := pow_pos hβpos _
  have hm_le : β ^ bIn L a b ≤ N :=
    pow_le_N_of_le_eStep h (by unfold eStep; omega)
  have h1 : 1 ≤ nStage N L a b β := Nat.div_pos hm_le hm_pos
  have h2nat : N ≤ 2 * β ^ bIn L a b * nStage N L a b β :=
    nat_le_two_mul_div hm_pos hm_le
  have hβR : (0 : ℝ) < (β : ℝ) := by exact_mod_cast hβpos
  have h3 : (N : ℝ) / (2 * (β : ℝ) ^ bIn L a b) ≤ (nStage N L a b β : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    have h2R : (N : ℝ) ≤ 2 * (β : ℝ) ^ bIn L a b * (nStage N L a b β : ℝ) := by
      exact_mod_cast h2nat
    linarith
  have h2 : (N : ℝ) / (β : ℝ) ^ bInP L a b ≤ (nStage N L a b β : ℝ) := by
    refine le_trans ?_ h3
    apply div_le_div_of_nonneg_left (Nat.cast_nonneg N) (by positivity)
    show 2 * (β : ℝ) ^ bIn L a b ≤ (β : ℝ) ^ (bIn L a b + 1)
    rw [pow_succ']
    have hβ2 : (2 : ℝ) ≤ (β : ℝ) := by
      have := h.hβ1
      exact_mod_cast (show 2 ≤ β by omega)
    nlinarith [pow_nonneg hβR.le (bIn L a b)]
  refine ⟨h1, h2, h3, Nat.div_mul_le_self N _, Nat.div_le_self N _⟩

theorem sBurst_bounds (h : StepHyp N w C L kC T' a b c lam β Λ₀) :
    1 ≤ sBurst N L a b β ∧
    (N : ℝ) / (16 * (β : ℝ) ^ (rExp L a b + dIn L a b + 2)) ≤ (sBurst N L a b β : ℝ) ∧
    sBurst N L a b β ≤ C * N ∧
    8 * rL L a b β * β ^ (dIn L a b + 2) * sBurst N L a b β ≤ N := by
  have hβpos : 0 < β := by have := h.hβ1; omega
  have hm_eq : 8 * rL L a b β * β ^ (dIn L a b + 2) = 8 * β ^ (rExp L a b + dIn L a b + 2) := by
    unfold rL
    rw [pow_add]
    ring
  have hm_pos : 0 < 8 * rL L a b β * β ^ (dIn L a b + 2) := by
    rw [hm_eq]; positivity
  have hm_le : 8 * rL L a b β * β ^ (dIn L a b + 2) ≤ N := by
    rw [hm_eq]
    have h8 : 8 ≤ β := by have := h.hβ1; omega
    calc 8 * β ^ (rExp L a b + dIn L a b + 2)
        ≤ β * β ^ (rExp L a b + dIn L a b + 2) := Nat.mul_le_mul_right _ h8
      _ = β ^ (rExp L a b + dIn L a b + 3) := by rw [← pow_succ']
      _ ≤ N := pow_le_N_of_le_eStep h (by unfold eStep; omega)
  have h1 : 1 ≤ sBurst N L a b β := Nat.div_pos hm_le hm_pos
  have h2nat : N ≤ 16 * β ^ (rExp L a b + dIn L a b + 2) * sBurst N L a b β := by
    have htmp : N ≤ 2 * (8 * rL L a b β * β ^ (dIn L a b + 2)) * sBurst N L a b β :=
      nat_le_two_mul_div hm_pos hm_le
    rw [hm_eq] at htmp
    linarith
  have hβR : (0 : ℝ) < (β : ℝ) := by exact_mod_cast hβpos
  have h2 : (N : ℝ) / (16 * (β : ℝ) ^ (rExp L a b + dIn L a b + 2)) ≤ (sBurst N L a b β : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    have h2R : (N : ℝ) ≤ 16 * (β : ℝ) ^ (rExp L a b + dIn L a b + 2) * (sBurst N L a b β : ℝ) := by
      exact_mod_cast h2nat
    linarith
  have h3 : sBurst N L a b β ≤ C * N :=
    le_trans (Nat.div_le_self N _) (Nat.le_mul_of_pos_left N (by have := h.hC; omega))
  have h4 : 8 * rL L a b β * β ^ (dIn L a b + 2) * sBurst N L a b β ≤ N :=
    Nat.mul_div_le N _
  exact ⟨h1, h2, h3, h4⟩

theorem nOut_bounds (h : StepHyp N w C L kC T' a b c lam β Λ₀) {N' : ℕ}
    (hN'_lo : (N : ℝ) / (β : ℝ) ^ b ≤ (N' : ℝ)) (hN'_hi : N' ≤ N) :
    (N : ℝ) / (β : ℝ) ^ (b + 1) ≤ (nOut N' : ℝ) ∧
    nOut N' ≤ N ∧
    T' * N' < 4 * T' * nOut N' ∧
    1 ≤ nOut N' := by
  have hβpos : 0 < β := by have := h.hβ1; omega
  have hβR : (0 : ℝ) < (β : ℝ) := by exact_mod_cast hβpos
  have hb_exp : b + 10 ≤ eStep L a b c lam := by
    have := bIn_ge_eOut L a b
    unfold eStep
    omega
  have hN_ge : β ^ b * β ^ 10 ≤ N := by
    rw [← pow_add]
    exact pow_le_N_of_le_eStep h hb_exp
  have hN'_ge_4 : 4 ≤ N' := by
    have h1 : (β : ℝ) ^ 10 ≤ (N : ℝ) / (β : ℝ) ^ b := by
      rw [le_div_iff₀ (by positivity)]
      have : (β : ℝ) ^ b * (β : ℝ) ^ 10 ≤ (N : ℝ) := by exact_mod_cast hN_ge
      linarith
    have h2 : (β : ℝ) ^ 10 ≤ (N' : ℝ) := le_trans h1 hN'_lo
    have h3 : β ^ 10 ≤ N' := by exact_mod_cast h2
    have h4 : 4 ≤ β ^ 10 := by
      calc 4 ≤ β := by have := h.hβ1; omega
        _ = β ^ 1 := (pow_one β).symm
        _ ≤ β ^ 10 := Nat.pow_le_pow_right hβpos (by omega)
    omega
  have h4 : 1 ≤ nOut N' := by unfold nOut; omega
  have h2 : nOut N' ≤ N := by unfold nOut; omega
  have hN'_le_3 : N' ≤ 3 * nOut N' := by unfold nOut; omega
  have h3 : T' * N' < 4 * T' * nOut N' := by
    have hlt : N' < 4 * nOut N' := by omega
    have hT' : 0 < T' := by have := h.hT'; omega
    calc T' * N' < T' * (4 * nOut N') := Nat.mul_lt_mul_of_pos_left hlt hT'
      _ = 4 * T' * nOut N' := by ring
  have h1 : (N : ℝ) / (β : ℝ) ^ (b + 1) ≤ (nOut N' : ℝ) := by
    have h3R : (N' : ℝ) ≤ 3 * (nOut N' : ℝ) := by exact_mod_cast hN'_le_3
    have hβ3 : (3 : ℝ) ≤ (β : ℝ) := by
      have := h.hβ1
      exact_mod_cast (show 3 ≤ β by omega)
    have hN_le : (N : ℝ) ≤ (N' : ℝ) * (β : ℝ) ^ b := (div_le_iff₀ (by positivity)).mp hN'_lo
    rw [div_le_iff₀ (by positivity), pow_succ']
    calc (N : ℝ) ≤ (N' : ℝ) * (β : ℝ) ^ b := hN_le
      _ ≤ (3 * (nOut N' : ℝ)) * (β : ℝ) ^ b := mul_le_mul_of_nonneg_right h3R (by positivity)
      _ ≤ ((β : ℝ) * (nOut N' : ℝ)) * (β : ℝ) ^ b := by gcongr
      _ = (nOut N' : ℝ) * ((β : ℝ) * (β : ℝ) ^ b) := by ring
  exact ⟨h1, h2, h3, h4⟩

theorem epsBurst_bounds (h : StepHyp N w C L kC T' a b c lam β Λ₀) {ρ : ℝ}
    (hρ_lo : (β : ℝ)⁻¹ ^ a ≤ ρ) :
    0 < epsBurst L a b β ρ ∧
    epsBurst L a b β ρ ≤ ρ / 2 ∧
    1 / (16 * (β : ℝ) ^ (a + 2 * rExp L a b)) ≤ epsBurst L a b β ρ := by
  have hβpos : (0 : ℝ) < (β : ℝ) := by have := h.hβ1; positivity
  have hρ_pos : 0 < ρ := lt_of_lt_of_le (by positivity) hρ_lo
  have hr1 : 1 ≤ rL L a b β := rL_pos h
  have hrR : (1 : ℝ) ≤ (rL L a b β : ℝ) := by exact_mod_cast hr1
  have hden_pos : (0 : ℝ) < 4 * ((rL L a b β + 1 : ℕ) : ℝ) ^ 2 := by positivity
  have hpos : 0 < epsBurst L a b β ρ := div_pos hρ_pos hden_pos
  have hhalf : epsBurst L a b β ρ ≤ ρ / 2 := by
    unfold epsBurst
    apply div_le_div_of_nonneg_left hρ_pos.le (by norm_num)
    have : (2 : ℝ) ≤ ((rL L a b β + 1 : ℕ) : ℝ) := by push_cast; linarith
    nlinarith
  have hge : 1 / (16 * (β : ℝ) ^ (a + 2 * rExp L a b)) ≤ epsBurst L a b β ρ := by
    unfold epsBurst
    have hr_plus : ((rL L a b β + 1 : ℕ) : ℝ) ≤ 2 * (β : ℝ) ^ rExp L a b := by
      have : rL L a b β + 1 ≤ 2 * β ^ rExp L a b := by unfold rL at hr1 ⊢; omega
      exact_mod_cast this
    have hden_le : 4 * ((rL L a b β + 1 : ℕ) : ℝ) ^ 2 ≤ 16 * (β : ℝ) ^ (2 * rExp L a b) := by
      calc 4 * ((rL L a b β + 1 : ℕ) : ℝ) ^ 2
          ≤ 4 * (2 * (β : ℝ) ^ rExp L a b) ^ 2 := by nlinarith
        _ = 16 * ((β : ℝ) ^ rExp L a b) ^ 2 := by ring
        _ = 16 * (β : ℝ) ^ (2 * rExp L a b) := by rw [← pow_mul']
    have hρ' : 1 ≤ ρ * (β : ℝ) ^ a := by
      rw [inv_pow] at hρ_lo
      have := mul_le_mul_of_nonneg_right hρ_lo (pow_nonneg hβpos.le a)
      rwa [inv_mul_cancel₀ (by positivity)] at this
    rw [div_le_div_iff₀ (by positivity) hden_pos]
    calc 1 * (4 * ((rL L a b β + 1 : ℕ) : ℝ) ^ 2)
        ≤ 16 * (β : ℝ) ^ (2 * rExp L a b) := by linarith
      _ = 1 * (16 * (β : ℝ) ^ (2 * rExp L a b)) := by ring
      _ ≤ (ρ * (β : ℝ) ^ a) * (16 * (β : ℝ) ^ (2 * rExp L a b)) :=
          mul_le_mul_of_nonneg_right hρ' (by positivity)
      _ = ρ * (16 * (β : ℝ) ^ (a + 2 * rExp L a b)) := by rw [pow_add]; ring
  exact ⟨hpos, hhalf, hge⟩

theorem lemma32_s_hyp (h : StepHyp N w C L kC T' a b c lam β Λ₀) {B : ℕ} {ρ : ℝ}
    (hB : (B : ℝ) ≤ (N : ℝ) / (β : ℝ) ^ dParam (L + 1) a b)
    (hρ_lo : (β : ℝ)⁻¹ ^ a ≤ ρ) :
    200 * (w : ℝ) * ((B + w : ℕ) : ℝ) / epsBurst L a b β ρ ≤ (sBurst N L a b β : ℝ) := by
  have hβpos : (0 : ℝ) < (β : ℝ) := by have := h.hβ1; positivity
  have hβ1 : (1 : ℝ) ≤ (β : ℝ) := by have := h.hβ1; exact_mod_cast (show 1 ≤ β by omega)
  have hwβ : (w : ℝ) ≤ (β : ℝ) := by exact_mod_cast h.hβw
  obtain ⟨heps_pos, _, heps_ge⟩ := epsBurst_bounds h hρ_lo
  obtain ⟨_, hs_lo, _, _⟩ := sBurst_bounds h
  have hw_le : (w : ℝ) ≤ (N : ℝ) / (β : ℝ) ^ dParam (L + 1) a b := by
    rw [le_div_iff₀ (by positivity)]
    have hnat : β * β ^ dParam (L + 1) a b ≤ N := by
      rw [← pow_succ']
      exact pow_le_N_of_le_eStep h (by unfold eStep; omega)
    have hR : (β : ℝ) * (β : ℝ) ^ dParam (L + 1) a b ≤ (N : ℝ) := by exact_mod_cast hnat
    nlinarith [pow_nonneg hβpos.le (dParam (L + 1) a b)]
  have hBw : ((B + w : ℕ) : ℝ) ≤ 2 * (N : ℝ) / (β : ℝ) ^ dParam (L + 1) a b := by
    push_cast
    rw [mul_div_assoc]
    linarith
  have hd_ge : (a + 2 * rExp L a b + 1) + (rExp L a b + dIn L a b + 2) + 2 ≤
      dParam (L + 1) a b := by
    have := dParam_succ_ge_in L a b
    omega
  have hpow_d : (β : ℝ) ^ (a + 2 * rExp L a b + 1) *
      (β : ℝ) ^ (rExp L a b + dIn L a b + 2) * (β : ℝ) ^ 2 ≤
      (β : ℝ) ^ dParam (L + 1) a b := by
    rw [← pow_add, ← pow_add]
    exact pow_le_pow_right₀ hβ1 hd_ge
  have hconst : (102400 : ℝ) ≤ (β : ℝ) ^ 2 := by
    have hnat : 102400 ≤ β ^ 2 := by have := h.hβ1; nlinarith
    exact_mod_cast hnat
  have hstep : 200 * (w : ℝ) * ((B + w : ℕ) : ℝ) / epsBurst L a b β ρ ≤
      (N : ℝ) / (16 * (β : ℝ) ^ (rExp L a b + dIn L a b + 2)) := by
    rw [div_le_div_iff₀ heps_pos (by positivity)]
    have h1 : 200 * (w : ℝ) * ((B + w : ℕ) : ℝ) ≤
        400 * (β : ℝ) * (N : ℝ) / (β : ℝ) ^ dParam (L + 1) a b := by
      have hm1 := mul_le_mul_of_nonneg_left hBw (show (0 : ℝ) ≤ 200 * (w : ℝ) by positivity)
      have hwb : 200 * (w : ℝ) * (2 * (N : ℝ) / (β : ℝ) ^ dParam (L + 1) a b) ≤
          200 * (β : ℝ) * (2 * (N : ℝ) / (β : ℝ) ^ dParam (L + 1) a b) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        linarith
      calc 200 * (w : ℝ) * ((B + w : ℕ) : ℝ)
          ≤ 200 * (w : ℝ) * (2 * (N : ℝ) / (β : ℝ) ^ dParam (L + 1) a b) := hm1
        _ ≤ 200 * (β : ℝ) * (2 * (N : ℝ) / (β : ℝ) ^ dParam (L + 1) a b) := hwb
        _ = 400 * (β : ℝ) * (N : ℝ) / (β : ℝ) ^ dParam (L + 1) a b := by ring
    have h2 : 16 * (β : ℝ) ^ (a + 2 * rExp L a b) * epsBurst L a b β ρ ≥ 1 := by
      have := (div_le_iff₀ (show (0 : ℝ) < 16 * (β : ℝ) ^ (a + 2 * rExp L a b) by positivity)).mp
        heps_ge
      linarith
    have hnum : 200 * (w : ℝ) * ((B + w : ℕ) : ℝ) *
        (16 * (β : ℝ) ^ (rExp L a b + dIn L a b + 2)) *
        (16 * (β : ℝ) ^ (a + 2 * rExp L a b)) ≤ (N : ℝ) := by
      have hm := mul_le_mul_of_nonneg_right h1
        (show (0 : ℝ) ≤ 16 * (β : ℝ) ^ (rExp L a b + dIn L a b + 2) *
          (16 * (β : ℝ) ^ (a + 2 * rExp L a b)) by positivity)
      rw [mul_assoc]
      refine le_trans hm ?_
      rw [show 400 * (β : ℝ) * (N : ℝ) / (β : ℝ) ^ dParam (L + 1) a b *
          (16 * (β : ℝ) ^ (rExp L a b + dIn L a b + 2) *
            (16 * (β : ℝ) ^ (a + 2 * rExp L a b))) =
          (N : ℝ) * (102400 * (β : ℝ) ^ (a + 2 * rExp L a b + 1) *
            (β : ℝ) ^ (rExp L a b + dIn L a b + 2)) /
          (β : ℝ) ^ dParam (L + 1) a b by rw [pow_succ]; ring]
      rw [div_le_iff₀ (by positivity)]
      have hmid : 102400 * (β : ℝ) ^ (a + 2 * rExp L a b + 1) *
          (β : ℝ) ^ (rExp L a b + dIn L a b + 2) ≤ (β : ℝ) ^ dParam (L + 1) a b := by
        calc 102400 * (β : ℝ) ^ (a + 2 * rExp L a b + 1) *
              (β : ℝ) ^ (rExp L a b + dIn L a b + 2)
            ≤ (β : ℝ) ^ 2 * (β : ℝ) ^ (a + 2 * rExp L a b + 1) *
              (β : ℝ) ^ (rExp L a b + dIn L a b + 2) := by gcongr
          _ = (β : ℝ) ^ (a + 2 * rExp L a b + 1) *
              (β : ℝ) ^ (rExp L a b + dIn L a b + 2) * (β : ℝ) ^ 2 := by ring
          _ ≤ (β : ℝ) ^ dParam (L + 1) a b := hpow_d
      exact mul_le_mul_of_nonneg_left hmid (Nat.cast_nonneg N)
    have hcancel : (200 * (w : ℝ) * ((B + w : ℕ) : ℝ) *
        (16 * (β : ℝ) ^ (rExp L a b + dIn L a b + 2))) *
        (16 * (β : ℝ) ^ (a + 2 * rExp L a b)) ≤
        (N : ℝ) * epsBurst L a b β ρ * (16 * (β : ℝ) ^ (a + 2 * rExp L a b)) := by
      have : (200 * (w : ℝ) * ((B + w : ℕ) : ℝ) *
          (16 * (β : ℝ) ^ (rExp L a b + dIn L a b + 2))) *
          (16 * (β : ℝ) ^ (a + 2 * rExp L a b)) ≤ (N : ℝ) * 1 := by linarith
      refine le_trans this ?_
      rw [show (N : ℝ) * epsBurst L a b β ρ * (16 * (β : ℝ) ^ (a + 2 * rExp L a b)) =
          (N : ℝ) * (16 * (β : ℝ) ^ (a + 2 * rExp L a b) * epsBurst L a b β ρ) by ring]
      exact mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg N)
    exact le_of_mul_le_mul_right hcancel (by positivity)
  exact le_trans hstep hs_lo

theorem lemma32_uTarget_hyp (h : StepHyp N w C L kC T' a b c lam β Λ₀) {B : ℕ} {ρ uCard : ℝ}
    (hB : (B : ℝ) ≤ (N : ℝ) / (β : ℝ) ^ dParam (L + 1) a b)
    (hρ_lo : (β : ℝ)⁻¹ ^ a ≤ ρ)
    (huCard : (2 : ℝ) ^ w / ((C : ℝ) ^ kC * (β : ℝ) ^ c) ≤ uCard) :
    2 * ((B + w : ℕ) : ℝ) ≤
      epsBurst L a b β ρ *
        (epsBurst L a b β ρ * (sBurst N L a b β : ℝ) /
          (64 * ((C * N : ℕ) : ℝ) * (w : ℝ)) * uCard) / (256 * (w : ℝ)) := by
  have hβpos : (0 : ℝ) < (β : ℝ) := by have := h.hβ1; positivity
  have hβ1 : (1 : ℝ) ≤ (β : ℝ) := by have := h.hβ1; exact_mod_cast (show 1 ≤ β by omega)
  have hw_pos : (0 : ℝ) < (w : ℝ) := by have := hw_ge_six h; positivity
  have hC_pos : (0 : ℝ) < (C : ℝ) := by have := h.hC; positivity
  have hN_pos : (0 : ℝ) < (N : ℝ) := by have := h.hN; positivity
  have hwβ : (w : ℝ) ≤ (β : ℝ) := by exact_mod_cast h.hβw
  obtain ⟨heps_pos, _, heps_ge⟩ := epsBurst_bounds h hρ_lo
  obtain ⟨_, hs_lo, _, _⟩ := sBurst_bounds h
  have hLHS : 2 * ((B + w : ℕ) : ℝ) ≤ 4 * (N : ℝ) := by
    have hB_le_N : (B : ℝ) ≤ (N : ℝ) := by
      refine le_trans hB ?_
      exact div_le_self hN_pos.le (one_le_pow₀ hβ1)
    have hw_le_N : (w : ℝ) ≤ (N : ℝ) := by
      have : β ^ 1 ≤ N := pow_le_N_of_le_eStep h (by unfold eStep; omega)
      have hβN : β ≤ N := by simpa using this
      exact_mod_cast le_trans h.hβw hβN
    push_cast
    linarith
  have hden_eq :
      epsBurst L a b β ρ *
        (epsBurst L a b β ρ * (sBurst N L a b β : ℝ) /
          (64 * ((C * N : ℕ) : ℝ) * (w : ℝ)) * uCard) / (256 * (w : ℝ)) =
      (epsBurst L a b β ρ) ^ 2 * (sBurst N L a b β : ℝ) * uCard /
        (16384 * (C : ℝ) * (N : ℝ) * (w : ℝ) ^ 2) := by
    push_cast
    field_simp
    ring
  rw [hden_eq]
  refine le_trans hLHS ?_
  rw [le_div_iff₀ (by positivity)]
  have heps2 : 1 / (256 * (β : ℝ) ^ (2 * a + 4 * rExp L a b)) ≤ (epsBurst L a b β ρ) ^ 2 := by
    calc 1 / (256 * (β : ℝ) ^ (2 * a + 4 * rExp L a b))
        = (1 / (16 * (β : ℝ) ^ (a + 2 * rExp L a b))) ^ 2 := by
            rw [div_pow, one_pow, mul_pow, ← pow_mul']
            ring_nf
      _ ≤ (epsBurst L a b β ρ) ^ 2 := pow_le_pow_left₀ (by positivity) heps_ge 2
  have hprod :
      (N : ℝ) * (2 : ℝ) ^ w /
        (4096 * (C : ℝ) ^ kC * (β : ℝ) ^ (2 * a + 5 * rExp L a b + dIn L a b + c + 2)) ≤
      (epsBurst L a b β ρ) ^ 2 * (sBurst N L a b β : ℝ) * uCard := by
    have h1 := mul_le_mul heps2 hs_lo (by positivity) (by positivity)
    have h2 := mul_le_mul h1 huCard (by positivity) (by positivity)
    refine le_trans ?_ h2
    apply le_of_eq
    have hexp : 2 * a + 5 * rExp L a b + dIn L a b + c + 2 =
        (2 * a + 4 * rExp L a b) + (rExp L a b + dIn L a b + 2) + c := by omega
    rw [hexp, pow_add, pow_add]
    ring
  refine le_trans ?_ hprod
  rw [le_div_iff₀ (by positivity)]
  have hconstβ : (268435456 : ℝ) ≤ (β : ℝ) ^ 2 := by
    have hnat : 268435456 ≤ β ^ 2 := by have := h.hβ1; nlinarith
    exact_mod_cast hnat
  have h2w :
      (N : ℝ) * (C : ℝ) ^ (kC + 1) * (β : ℝ) ^ (2 * a + 5 * rExp L a b + dIn L a b + c + 6) ≤
        (2 : ℝ) ^ w := by
    have hnat : N * C ^ (kC + 1) * β ^ (2 * a + 5 * rExp L a b + dIn L a b + c + 6) ≤ 2 ^ w :=
      mul_C_pow_le_two_pow_w_of_le_eStep h (by unfold eStep; omega)
    exact_mod_cast hnat
  calc 4 * (N : ℝ) * (16384 * (C : ℝ) * (N : ℝ) * (w : ℝ) ^ 2) *
        (4096 * (C : ℝ) ^ kC * (β : ℝ) ^ (2 * a + 5 * rExp L a b + dIn L a b + c + 2))
      ≤ 4 * (N : ℝ) * (16384 * (C : ℝ) * (N : ℝ) * (β : ℝ) ^ 2) *
        (4096 * (C : ℝ) ^ kC * (β : ℝ) ^ (2 * a + 5 * rExp L a b + dIn L a b + c + 2)) := by
          have hw2 : (w : ℝ) ^ 2 ≤ (β : ℝ) ^ 2 := by nlinarith
          gcongr
    _ = (N : ℝ) * (268435456 : ℝ) *
        ((N : ℝ) * (C : ℝ) ^ (kC + 1) * (β : ℝ) ^ (2 * a + 5 * rExp L a b + dIn L a b + c + 4)) := by
          rw [pow_succ (C : ℝ) kC,
            show 2 * a + 5 * rExp L a b + dIn L a b + c + 4 =
              (2 * a + 5 * rExp L a b + dIn L a b + c + 2) + 2 by omega, pow_add]
          ring
    _ ≤ (N : ℝ) * (β : ℝ) ^ 2 *
        ((N : ℝ) * (C : ℝ) ^ (kC + 1) * (β : ℝ) ^ (2 * a + 5 * rExp L a b + dIn L a b + c + 4)) := by
          gcongr
    _ = (N : ℝ) * ((N : ℝ) * (C : ℝ) ^ (kC + 1) *
          (β : ℝ) ^ (2 * a + 5 * rExp L a b + dIn L a b + c + 6)) := by
          rw [show 2 * a + 5 * rExp L a b + dIn L a b + c + 6 =
              (2 * a + 5 * rExp L a b + dIn L a b + c + 4) + 2 by omega, pow_add]
          ring
    _ ≤ (N : ℝ) * (2 : ℝ) ^ w := mul_le_mul_of_nonneg_left h2w hN_pos.le

theorem lemma33_hyps (h : StepHyp N w C L kC T' a b c lam β Λ₀) {B : ℕ} {ρ : ℝ}
    (hB : (B : ℝ) ≤ (N : ℝ) / (β : ℝ) ^ dParam (L + 1) a b)
    (hρ_lo : (β : ℝ)⁻¹ ^ a ≤ ρ) :
    C * N ≤ 2 ^ w ∧
    B ≤ 2 ^ w ∧
    rL L a b β + 1 ≤ 2 ^ w ∧
    T' * N ≤ 2 ^ w ∧
    dMax N L T' a b β + 1 ≤ 2 ^ w ∧
    p1 L a b β ρ ≤ 1 / 8 ∧
    1 ≤ rL L a b β ∧
    1 ≤ T' * N ∧
    1 ≤ dMax N L T' a b β := by
  have hβpos : 0 < β := by have := h.hβ1; omega
  have hβR : (0 : ℝ) < (β : ℝ) := by exact_mod_cast hβpos
  have hβ1 : (1 : ℝ) ≤ (β : ℝ) := by have := h.hβ1; exact_mod_cast (show 1 ≤ β by omega)
  have hρ_pos : 0 < ρ := lt_of_lt_of_le (by positivity) hρ_lo
  have hr1 : 1 ≤ rL L a b β := rL_pos h
  obtain ⟨hn1, _, _, _, hnN⟩ := nStage_bounds h
  have hTN1 : 1 ≤ T' * N := Nat.mul_pos (by have := h.hT'; omega) (by have := h.hN; omega)
  have hdMax1 : 1 ≤ dMax N L T' a b β := by
    unfold dMax
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by have := h.hT'; omega)) hr1) hn1
  have hN_le_2w : N ≤ 2 ^ w := by
    have := mul_pow_le_two_pow_w_of_le_eStep h (k := 0) (by omega)
    simpa using this
  have hCN_le : C * N ≤ 2 ^ w := by
    have h1 := mul_C_pow_le_two_pow_w_of_le_eStep h (k := 0) (by omega)
    simp only [pow_zero, mul_one] at h1
    have hCpow : C ≤ C ^ (kC + 1) := by
      calc C = C ^ 1 := (pow_one C).symm
        _ ≤ C ^ (kC + 1) := Nat.pow_le_pow_right (by have := h.hC; omega) (by omega)
    calc C * N = N * C := by ring
      _ ≤ N * C ^ (kC + 1) := Nat.mul_le_mul_left N hCpow
      _ ≤ 2 ^ w := h1
  have hB_le : B ≤ 2 ^ w := by
    have hB_le_N : (B : ℝ) ≤ (N : ℝ) :=
      le_trans hB (div_le_self (Nat.cast_nonneg N) (one_le_pow₀ hβ1))
    have hBN : B ≤ N := by exact_mod_cast hB_le_N
    exact le_trans hBN hN_le_2w
  have hr_le : rL L a b β + 1 ≤ 2 ^ w := by
    have hr1_le : rL L a b β + 1 ≤ β ^ (rExp L a b + 1) := by
      have : rL L a b β + 1 ≤ 2 * β ^ rExp L a b := by unfold rL at hr1 ⊢; omega
      calc rL L a b β + 1 ≤ 2 * β ^ rExp L a b := this
        _ ≤ β * β ^ rExp L a b := Nat.mul_le_mul_right _ (by have := h.hβ1; omega)
        _ = β ^ (rExp L a b + 1) := by rw [← pow_succ']
    exact le_trans hr1_le (le_trans (pow_le_N_of_le_eStep h (by unfold eStep; omega)) hN_le_2w)
  have hTN_le : T' * N ≤ 2 ^ w := by
    have hTβ : T' ≤ β := by have := hβT_base h; omega
    calc T' * N ≤ β * N := Nat.mul_le_mul_right N hTβ
      _ = N * β ^ 1 := by ring
      _ ≤ 2 ^ w := mul_pow_le_two_pow_w_of_le_eStep h (by unfold eStep; omega)
  have hdMax_le : dMax N L T' a b β + 1 ≤ 2 ^ w := by
    have h21T : 21 * T' ≤ β := by
      have := hβT_in h
      have h21 : 1 ≤ 21 ^ L := Nat.one_le_pow _ _ (by omega)
      nlinarith
    have hd_le : dMax N L T' a b β ≤ 20 * T' * β ^ rExp L a b * N := by
      unfold dMax rL
      exact Nat.mul_le_mul_left _ hnN
    have h1 : 1 ≤ T' * β ^ rExp L a b * N :=
      Nat.mul_pos (Nat.mul_pos (by have := h.hT'; omega) hr1) (by have := h.hN; omega)
    calc dMax N L T' a b β + 1
        ≤ 20 * T' * β ^ rExp L a b * N + T' * β ^ rExp L a b * N := Nat.add_le_add hd_le h1
      _ = 21 * T' * β ^ rExp L a b * N := by ring
      _ ≤ β * β ^ rExp L a b * N :=
          Nat.mul_le_mul_right N (Nat.mul_le_mul_right _ h21T)
      _ = N * β ^ (rExp L a b + 1) := by rw [← pow_succ']; ring
      _ ≤ 2 ^ w := mul_pow_le_two_pow_w_of_le_eStep h (by unfold eStep; omega)
  have hp1_hi : p1 L a b β ρ ≤ 1 / 8 := by
    unfold p1
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have hrexp : rExp L a b = a + (dOut L a b + 3) := by unfold rExp; omega
    have hβ3 : (80 : ℝ) ≤ (β : ℝ) ^ (dOut L a b + 3) := by
      have hnat : 80 ≤ β ^ (dOut L a b + 3) := by
        calc 80 ≤ β := by have := h.hβ1; omega
          _ = β ^ 1 := (pow_one β).symm
          _ ≤ β ^ (dOut L a b + 3) := Nat.pow_le_pow_right hβpos (by omega)
      exact_mod_cast hnat
    have hprod : (β : ℝ) ^ (dOut L a b + 3) ≤ ρ * ((rL L a b β + 1 : ℕ) : ℝ) := by
      have hr : (β : ℝ) ^ rExp L a b ≤ ((rL L a b β + 1 : ℕ) : ℝ) := by
        have : β ^ rExp L a b ≤ rL L a b β + 1 := by unfold rL; omega
        exact_mod_cast this
      calc (β : ℝ) ^ (dOut L a b + 3)
          = (β : ℝ)⁻¹ ^ a * (β : ℝ) ^ rExp L a b := by
              rw [hrexp, inv_pow]
              conv_rhs => rw [pow_add]
              rw [inv_mul_cancel_left₀ (by positivity)]
        _ ≤ ρ * ((rL L a b β + 1 : ℕ) : ℝ) :=
            mul_le_mul hρ_lo hr (by positivity) hρ_pos.le
    linarith
  exact ⟨hCN_le, hB_le, hr_le, hTN_le, hdMax_le, hp1_hi, hr1, hTN1, hdMax1⟩

theorem sOut_params (h : StepHyp N w C L kC T' a b c lam β Λ₀) {ρ Λ : ℝ} {B : ℕ}
    (hρ_lo : (β : ℝ)⁻¹ ^ a ≤ ρ)
    (hΛ : Λ ≤ Λ₀ * (β : ℝ) ^ lam)
    (hB : (B : ℝ) ≤ (N : ℝ) / (β : ℝ) ^ dParam (L + 1) a b) :
    (β : ℝ)⁻¹ ^ (a + 1) ≤ ρ / 3 ∧
    ((rL L a b β + 1 : ℕ) : ℝ) * Λ ≤ Λ₀ * (β : ℝ) ^ lamOut L a b lam ∧
    (bOut N w L T' a b β ρ B : ℝ) ≤ (N : ℝ) / (β : ℝ) ^ dOut L a b := by
  have hβpos : 0 < β := by have := h.hβ1; omega
  have hβR : (0 : ℝ) < (β : ℝ) := by exact_mod_cast hβpos
  have hβ1 : (1 : ℝ) ≤ (β : ℝ) := by have := h.hβ1; exact_mod_cast (show 1 ≤ β by omega)
  have hρ_pos : 0 < ρ := lt_of_lt_of_le (by positivity) hρ_lo
  have hr1 : 1 ≤ rL L a b β := rL_pos h
  have hwβ : (w : ℝ) ≤ (β : ℝ) := by exact_mod_cast h.hβw
  have hρ_out : (β : ℝ)⁻¹ ^ (a + 1) ≤ ρ / 3 := by
    rw [le_div_iff₀ (by norm_num), pow_succ]
    have h3 : (3 : ℝ) * (β : ℝ)⁻¹ ≤ 1 := by
      rw [mul_inv_le_iff₀ hβR, one_mul]
      have := h.hβ1; exact_mod_cast (show 3 ≤ β by omega)
    calc (β : ℝ)⁻¹ ^ a * (β : ℝ)⁻¹ * 3
        = (β : ℝ)⁻¹ ^ a * (3 * (β : ℝ)⁻¹) := by ring
      _ ≤ (β : ℝ)⁻¹ ^ a * 1 := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = (β : ℝ)⁻¹ ^ a := mul_one _
      _ ≤ ρ := hρ_lo
  have hΛ_out : ((rL L a b β + 1 : ℕ) : ℝ) * Λ ≤ Λ₀ * (β : ℝ) ^ lamOut L a b lam := by
    have hΛ₀_nn : 0 ≤ Λ₀ := by linarith [h.hΛ₀]
    have hr_le : ((rL L a b β + 1 : ℕ) : ℝ) ≤ (β : ℝ) ^ (rExp L a b + 1) := by
      have : rL L a b β + 1 ≤ β ^ (rExp L a b + 1) := by
        have h2 : rL L a b β + 1 ≤ 2 * β ^ rExp L a b := by unfold rL at hr1 ⊢; omega
        calc rL L a b β + 1 ≤ 2 * β ^ rExp L a b := h2
          _ ≤ β * β ^ rExp L a b := Nat.mul_le_mul_right _ (by have := h.hβ1; omega)
          _ = β ^ (rExp L a b + 1) := by rw [← pow_succ']
      exact_mod_cast this
    calc ((rL L a b β + 1 : ℕ) : ℝ) * Λ
        ≤ ((rL L a b β + 1 : ℕ) : ℝ) * (Λ₀ * (β : ℝ) ^ lam) :=
          mul_le_mul_of_nonneg_left hΛ (Nat.cast_nonneg _)
      _ ≤ (β : ℝ) ^ (rExp L a b + 1) * (Λ₀ * (β : ℝ) ^ lam) :=
          mul_le_mul_of_nonneg_right hr_le (by positivity)
      _ = Λ₀ * (β : ℝ) ^ lamOut L a b lam := by
          unfold lamOut
          rw [show lam + rExp L a b + 1 = (rExp L a b + 1) + lam by omega, pow_add]
          ring
  have hbOut_le : (bOut N w L T' a b β ρ B : ℝ) ≤ (N : ℝ) / (β : ℝ) ^ dOut L a b := by
    unfold bOut
    set X := 8 * p1 L a b β ρ * ((T' * N : ℕ) : ℝ) * (w : ℝ) +
        ((rL L a b β + 1 : ℕ) : ℝ) * (B : ℝ) +
        3 * (dMax N L T' a b β : ℝ) * (w : ℝ) +
        5 * (w : ℝ)
    have hX0 : 0 ≤ X := by
      have hp1_0 : 0 ≤ p1 L a b β ρ := by unfold p1; positivity
      positivity
    have hceil : (Nat.ceil X : ℝ) ≤ X + 1 := le_of_lt (Nat.ceil_lt_add_one hX0)
    have ht1 : 8 * p1 L a b β ρ * ((T' * N : ℕ) : ℝ) * (w : ℝ) ≤
        (1 / 4 : ℝ) * ((N : ℝ) / (β : ℝ) ^ dOut L a b) := by
      unfold p1
      have hrexp : rExp L a b = a + (dOut L a b + 3) := by unfold rExp; omega
      have hden_ge : (β : ℝ) ^ (dOut L a b + 3) ≤ ρ * ((rL L a b β + 1 : ℕ) : ℝ) := by
        have hr : (β : ℝ) ^ rExp L a b ≤ ((rL L a b β + 1 : ℕ) : ℝ) := by
          have : β ^ rExp L a b ≤ rL L a b β + 1 := by unfold rL; omega
          exact_mod_cast this
        calc (β : ℝ) ^ (dOut L a b + 3)
            = (β : ℝ)⁻¹ ^ a * (β : ℝ) ^ rExp L a b := by
                rw [hrexp, inv_pow]
                conv_rhs => rw [pow_add]
                rw [inv_mul_cancel_left₀ (by positivity)]
          _ ≤ ρ * ((rL L a b β + 1 : ℕ) : ℝ) :=
              mul_le_mul hρ_lo hr (by positivity) hρ_pos.le
      have h320T : (320 : ℝ) * (T' : ℝ) ≤ (β : ℝ) ^ 2 := by
        have hnat : 320 * T' ≤ β ^ 2 := by have := hβT_base h; have := h.hβ1; nlinarith
        exact_mod_cast hnat
      rw [show 8 * (10 / (ρ * ((rL L a b β + 1 : ℕ) : ℝ))) * ((T' * N : ℕ) : ℝ) * (w : ℝ) =
          80 * (T' : ℝ) * (N : ℝ) * (w : ℝ) / (ρ * ((rL L a b β + 1 : ℕ) : ℝ)) by
            push_cast; ring,
        show (1 / 4 : ℝ) * ((N : ℝ) / (β : ℝ) ^ dOut L a b) =
          (N : ℝ) / (4 * (β : ℝ) ^ dOut L a b) by ring]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc 80 * (T' : ℝ) * (N : ℝ) * (w : ℝ) * (4 * (β : ℝ) ^ dOut L a b)
          ≤ 80 * (T' : ℝ) * (N : ℝ) * (β : ℝ) * (4 * (β : ℝ) ^ dOut L a b) := by gcongr
        _ = (N : ℝ) * (320 * (T' : ℝ)) * (β : ℝ) ^ (dOut L a b + 1) := by
            rw [pow_succ]; ring
        _ ≤ (N : ℝ) * (β : ℝ) ^ 2 * (β : ℝ) ^ (dOut L a b + 1) := by gcongr
        _ = (N : ℝ) * (β : ℝ) ^ (dOut L a b + 3) := by
            rw [show dOut L a b + 3 = (dOut L a b + 1) + 2 by omega, pow_add]; ring
        _ ≤ (N : ℝ) * (ρ * ((rL L a b β + 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hden_ge (Nat.cast_nonneg N)
    have ht2 : ((rL L a b β + 1 : ℕ) : ℝ) * (B : ℝ) ≤
        (1 / 4 : ℝ) * ((N : ℝ) / (β : ℝ) ^ dOut L a b) := by
      have hr_le : ((rL L a b β + 1 : ℕ) : ℝ) ≤ 2 * (β : ℝ) ^ rExp L a b := by
        have : rL L a b β + 1 ≤ 2 * β ^ rExp L a b := by unfold rL at hr1 ⊢; omega
        exact_mod_cast this
      have hd_ge : dOut L a b + rExp L a b + 2 ≤ dParam (L + 1) a b :=
        dParam_succ_ge_out L a b
      have h8 : (8 : ℝ) ≤ (β : ℝ) ^ 2 := by
        have hnat : 8 ≤ β ^ 2 := by have := h.hβ1; nlinarith
        exact_mod_cast hnat
      calc ((rL L a b β + 1 : ℕ) : ℝ) * (B : ℝ)
          ≤ (2 * (β : ℝ) ^ rExp L a b) * ((N : ℝ) / (β : ℝ) ^ dParam (L + 1) a b) :=
            mul_le_mul hr_le hB (Nat.cast_nonneg B) (by positivity)
        _ = (N : ℝ) * (2 * (β : ℝ) ^ rExp L a b) / (β : ℝ) ^ dParam (L + 1) a b := by ring
        _ ≤ (N : ℝ) / (4 * (β : ℝ) ^ dOut L a b) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            calc (N : ℝ) * (2 * (β : ℝ) ^ rExp L a b) * (4 * (β : ℝ) ^ dOut L a b)
                = (N : ℝ) * (8 * (β : ℝ) ^ (dOut L a b + rExp L a b)) := by rw [pow_add]; ring
              _ ≤ (N : ℝ) * ((β : ℝ) ^ 2 * (β : ℝ) ^ (dOut L a b + rExp L a b)) := by gcongr
              _ = (N : ℝ) * (β : ℝ) ^ (dOut L a b + rExp L a b + 2) := by
                  rw [pow_add]; ring
              _ ≤ (N : ℝ) * (β : ℝ) ^ dParam (L + 1) a b :=
                  mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hβ1 hd_ge) (Nat.cast_nonneg N)
        _ = (1 / 4 : ℝ) * ((N : ℝ) / (β : ℝ) ^ dOut L a b) := by ring
    have ht3 : 3 * (dMax N L T' a b β : ℝ) * (w : ℝ) ≤
        (1 / 4 : ℝ) * ((N : ℝ) / (β : ℝ) ^ dOut L a b) := by
      obtain ⟨_, _, _, hn_mul, _⟩ := nStage_bounds h
      have hnR : (nStage N L a b β : ℝ) * (β : ℝ) ^ bIn L a b ≤ (N : ℝ) := by
        exact_mod_cast hn_mul
      have hb_ge : rExp L a b + dOut L a b + 3 ≤ bIn L a b := bIn_ge_dOut L a b
      have h240T : (240 : ℝ) * (T' : ℝ) ≤ (β : ℝ) ^ 2 := by
        have hnat : 240 * T' ≤ β ^ 2 := by
          have := hβT_base h; have := h.hβ1; nlinarith
        exact_mod_cast hnat
      rw [show (1 / 4 : ℝ) * ((N : ℝ) / (β : ℝ) ^ dOut L a b) =
          (N : ℝ) / (4 * (β : ℝ) ^ dOut L a b) by ring,
        le_div_iff₀ (by positivity)]
      have hd_eq : (dMax N L T' a b β : ℝ) =
          20 * (T' : ℝ) * (β : ℝ) ^ rExp L a b * (nStage N L a b β : ℝ) := by
        unfold dMax rL; push_cast; ring
      rw [hd_eq]
      calc 3 * (20 * (T' : ℝ) * (β : ℝ) ^ rExp L a b * (nStage N L a b β : ℝ)) * (w : ℝ) *
            (4 * (β : ℝ) ^ dOut L a b)
          ≤ 3 * (20 * (T' : ℝ) * (β : ℝ) ^ rExp L a b * (nStage N L a b β : ℝ)) * (β : ℝ) *
            (4 * (β : ℝ) ^ dOut L a b) := by gcongr
        _ = (nStage N L a b β : ℝ) *
            ((240 * (T' : ℝ)) * (β : ℝ) ^ (rExp L a b + dOut L a b + 1)) := by
              rw [pow_succ, pow_add]; ring
        _ ≤ (nStage N L a b β : ℝ) *
            ((β : ℝ) ^ 2 * (β : ℝ) ^ (rExp L a b + dOut L a b + 1)) := by gcongr
        _ = (nStage N L a b β : ℝ) * (β : ℝ) ^ (rExp L a b + dOut L a b + 3) := by
            rw [show rExp L a b + dOut L a b + 3 = (rExp L a b + dOut L a b + 1) + 2 by omega,
              pow_add]
            ring
        _ ≤ (nStage N L a b β : ℝ) * (β : ℝ) ^ bIn L a b :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hβ1 hb_ge) (Nat.cast_nonneg _)
        _ ≤ (N : ℝ) := hnR
    have ht4 : 5 * (w : ℝ) + 1 ≤ (1 / 4 : ℝ) * ((N : ℝ) / (β : ℝ) ^ dOut L a b) := by
      rw [show (1 / 4 : ℝ) * ((N : ℝ) / (β : ℝ) ^ dOut L a b) =
          (N : ℝ) / (4 * (β : ℝ) ^ dOut L a b) by ring,
        le_div_iff₀ (by positivity)]
      have hw1 : 1 ≤ w := by have := hw_ge_six h; omega
      have hnat : (5 * w + 1) * (4 * β ^ dOut L a b) ≤ N := by
        have h24 : (5 * w + 1) * 4 ≤ β ^ 2 := by
          have := h.hβw; have := h.hβ1; nlinarith
        calc (5 * w + 1) * (4 * β ^ dOut L a b)
            = ((5 * w + 1) * 4) * β ^ dOut L a b := by ring
          _ ≤ β ^ 2 * β ^ dOut L a b := Nat.mul_le_mul_right _ h24
          _ = β ^ (dOut L a b + 2) := by rw [pow_add]; ring
          _ ≤ N := pow_le_N_of_le_eStep h (by
              have := dParam_succ_ge_out L a b
              unfold eStep
              omega)
      exact_mod_cast hnat
    linarith
  exact ⟨hρ_out, hΛ_out, hbOut_le⟩

theorem ops_budget_four (h : StepHyp N w C L kC T' a b c lam β Λ₀) {N' : ℕ}
    (hN'_lo : (N : ℝ) / (β : ℝ) ^ b ≤ (N' : ℝ)) :
    nOut N' + (kOut L a b β + fMax N L a b β N' + 1) * (4 * rL L a b β * nStage N L a b β) <
      N' := by
  have hβpos : 0 < β := by have := h.hβ1; omega
  have hβR : (0 : ℝ) < (β : ℝ) := by exact_mod_cast hβpos
  have hN_le : N ≤ N' * β ^ b := by
    have hR : (N : ℝ) ≤ (N' : ℝ) * (β : ℝ) ^ b := (div_le_iff₀ (by positivity)).mp hN'_lo
    exact_mod_cast hR
  have hN'_pos : 0 < N' := by
    by_contra h0
    have hN0 : N' = 0 := by omega
    rw [hN0, zero_mul] at hN_le
    have := h.hN
    omega
  have hnOut2 : 2 * nOut N' ≤ N' := by unfold nOut; omega
  have hf5 : 5 * (fMax N L a b β N' * (4 * rL L a b β * nStage N L a b β)) ≤ N' := by
    have hdiv : fMax N L a b β N' * (20 * rL L a b β * nStage N L a b β) ≤ N' :=
      Nat.div_mul_le_self N' _
    linarith
  obtain ⟨_, _, _, hn_mul, _⟩ := nStage_bounds h
  have hk10 : 10 * ((kOut L a b β + 1) * (4 * rL L a b β * nStage N L a b β)) ≤ N' := by
    have hk1 : 1 ≤ kOut L a b β := Nat.one_le_pow _ _ hβpos
    have hk_le : kOut L a b β + 1 ≤ 2 * β ^ eOut L a b := by unfold kOut at hk1 ⊢; omega
    have hprod : (kOut L a b β + 1) * (4 * rL L a b β * nStage N L a b β) ≤
        8 * β ^ (rExp L a b + eOut L a b) * nStage N L a b β := by
      calc (kOut L a b β + 1) * (4 * rL L a b β * nStage N L a b β)
          ≤ (2 * β ^ eOut L a b) * (4 * β ^ rExp L a b * nStage N L a b β) :=
            Nat.mul_le_mul_right _ hk_le
        _ = 8 * β ^ (rExp L a b + eOut L a b) * nStage N L a b β := by rw [pow_add]; ring
    have hb_ge : rExp L a b + eOut L a b + b + 3 ≤ bIn L a b := bIn_ge_eOut L a b
    have hbig : β ^ b * (β ^ 3 * ((kOut L a b β + 1) * (4 * rL L a b β * nStage N L a b β))) ≤
        β ^ b * (8 * N') := by
      calc β ^ b * (β ^ 3 * ((kOut L a b β + 1) * (4 * rL L a b β * nStage N L a b β)))
          ≤ β ^ b * (β ^ 3 * (8 * β ^ (rExp L a b + eOut L a b) * nStage N L a b β)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hprod)
        _ = 8 * (nStage N L a b β * β ^ (rExp L a b + eOut L a b + b + 3)) := by
            rw [pow_add, pow_add]; ring
        _ ≤ 8 * (nStage N L a b β * β ^ bIn L a b) :=
            Nat.mul_le_mul_left 8 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hβpos hb_ge))
        _ ≤ 8 * N := Nat.mul_le_mul_left 8 hn_mul
        _ ≤ 8 * (N' * β ^ b) := Nat.mul_le_mul_left 8 hN_le
        _ = β ^ b * (8 * N') := by ring
    have hcancel : β ^ 3 * ((kOut L a b β + 1) * (4 * rL L a b β * nStage N L a b β)) ≤ 8 * N' :=
      Nat.le_of_mul_le_mul_left hbig (pow_pos hβpos b)
    have h80 : 80 ≤ β ^ 3 := by
      calc 80 ≤ β := by have := h.hβ1; omega
        _ = β ^ 1 := (pow_one β).symm
        _ ≤ β ^ 3 := Nat.pow_le_pow_right hβpos (by omega)
    have h80_mul : 80 * ((kOut L a b β + 1) * (4 * rL L a b β * nStage N L a b β)) ≤ 8 * N' :=
      le_trans (Nat.mul_le_mul_right _ h80) hcancel
    omega
  have h10 :
      10 * (nOut N' + (kOut L a b β + fMax N L a b β N' + 1) *
        (4 * rL L a b β * nStage N L a b β)) ≤ 8 * N' := by
    have hsplit :
        (kOut L a b β + fMax N L a b β N' + 1) * (4 * rL L a b β * nStage N L a b β) =
        (kOut L a b β + 1) * (4 * rL L a b β * nStage N L a b β) +
          fMax N L a b β N' * (4 * rL L a b β * nStage N L a b β) := by ring
    linarith
  omega

theorem ops_budget_delete_free (h : StepHyp N w C L kC T' a b c lam β Λ₀) {N' : ℕ}
    (hN'_lo : (N : ℝ) / (β : ℝ) ^ b ≤ (N' : ℝ)) :
    nOut N' + (kOut L a b β + fMax N L a b β N' + 1) * (2 * rL L a b β * nStage N L a b β) <
      N' := by
  have h4 := ops_budget_four h hN'_lo
  have hle :
      (kOut L a b β + fMax N L a b β N' + 1) * (2 * rL L a b β * nStage N L a b β) ≤
      (kOut L a b β + fMax N L a b β N' + 1) * (4 * rL L a b β * nStage N L a b β) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
  omega

theorem batches_budget_plus_one (h : StepHyp N w C L kC T' a b c lam β Λ₀) {N' : ℕ}
    (hN'_hi : N' ≤ N) :
    kOut L a b β + (kOut L a b β + fMax N L a b β N' + 1) *
      (2 * rL L a b β * β ^ eIn L a b + 1) < β ^ eParam (L + 1) a b := by
  have hβpos : 0 < β := by have := h.hβ1; omega
  have hr1 : 1 ≤ rL L a b β := rL_pos h
  obtain ⟨hn1, _, _, _, _⟩ := nStage_bounds h
  have hN_le_2 : N ≤ 2 * β ^ bIn L a b * nStage N L a b β := by
    have hm_le : β ^ bIn L a b ≤ N := pow_le_N_of_le_eStep h (by unfold eStep; omega)
    exact nat_le_two_mul_div (pow_pos hβpos _) hm_le
  have hf_le : fMax N L a b β N' + 1 ≤ β ^ bIn L a b := by
    have h1 : fMax N L a b β N' * (20 * rL L a b β * nStage N L a b β) ≤ N' :=
      Nat.div_mul_le_self N' _
    have h2 : nStage N L a b β * (20 * fMax N L a b β N') ≤
        nStage N L a b β * (2 * β ^ bIn L a b) := by
      have h20 : 20 * nStage N L a b β ≤ 20 * rL L a b β * nStage N L a b β := by nlinarith
      calc nStage N L a b β * (20 * fMax N L a b β N')
          = fMax N L a b β N' * (20 * nStage N L a b β) := by ring
        _ ≤ fMax N L a b β N' * (20 * rL L a b β * nStage N L a b β) :=
            Nat.mul_le_mul_left _ h20
        _ ≤ N' := h1
        _ ≤ N := hN'_hi
        _ ≤ 2 * β ^ bIn L a b * nStage N L a b β := hN_le_2
        _ = nStage N L a b β * (2 * β ^ bIn L a b) := by ring
    have h3 : 20 * fMax N L a b β N' ≤ 2 * β ^ bIn L a b :=
      Nat.le_of_mul_le_mul_left h2 (by omega)
    have h10 : 10 ≤ β ^ bIn L a b := by
      have hb1 : 1 ≤ bIn L a b := by have := bIn_ge_dOut L a b; omega
      calc 10 ≤ β := by have := h.hβ1; omega
        _ = β ^ 1 := (pow_one β).symm
        _ ≤ β ^ bIn L a b := Nat.pow_le_pow_right hβpos hb1
    omega
  set M := max (eOut L a b) (bIn L a b)
  have hk_le : kOut L a b β ≤ β ^ M := Nat.pow_le_pow_right hβpos (le_max_left _ _)
  have hf_le' : fMax N L a b β N' + 1 ≤ β ^ M :=
    le_trans hf_le (Nat.pow_le_pow_right hβpos (le_max_right _ _))
  have hsum_le : kOut L a b β + fMax N L a b β N' + 1 ≤ 2 * β ^ M := by omega
  have hfac_le : 2 * rL L a b β * β ^ eIn L a b + 1 ≤ 3 * β ^ (rExp L a b + eIn L a b) := by
    have hp : 1 ≤ β ^ (rExp L a b + eIn L a b) := Nat.one_le_pow _ _ hβpos
    unfold rL
    rw [pow_add] at hp ⊢
    nlinarith
  have hpow_pos : 0 < β ^ (M + rExp L a b + eIn L a b) := pow_pos hβpos _
  have h7 : 7 < β ^ 2 := by have := h.hβ1; nlinarith
  calc kOut L a b β + (kOut L a b β + fMax N L a b β N' + 1) *
        (2 * rL L a b β * β ^ eIn L a b + 1)
      ≤ β ^ M + (2 * β ^ M) * (3 * β ^ (rExp L a b + eIn L a b)) :=
        Nat.add_le_add hk_le (Nat.mul_le_mul hsum_le hfac_le)
    _ ≤ β ^ (M + rExp L a b + eIn L a b) + 6 * β ^ (M + rExp L a b + eIn L a b) := by
        have hM_le : β ^ M ≤ β ^ (M + rExp L a b + eIn L a b) :=
          Nat.pow_le_pow_right hβpos (by omega)
        have hmul_eq : (2 * β ^ M) * (3 * β ^ (rExp L a b + eIn L a b)) =
            6 * β ^ (M + rExp L a b + eIn L a b) := by
          rw [show M + rExp L a b + eIn L a b = M + (rExp L a b + eIn L a b) by omega, pow_add]
          ring
        omega
    _ = 7 * β ^ (M + rExp L a b + eIn L a b) := by ring
    _ < β ^ 2 * β ^ (M + rExp L a b + eIn L a b) := Nat.mul_lt_mul_of_pos_right h7 hpow_pos
    _ = β ^ eParam (L + 1) a b := by rw [eParam_succ, pow_add]; ring

theorem batches_budget_delete_free (h : StepHyp N w C L kC T' a b c lam β Λ₀) {N' : ℕ}
    (hN'_hi : N' ≤ N) :
    kOut L a b β + (kOut L a b β + fMax N L a b β N' + 1) *
      (2 * rL L a b β * β ^ eIn L a b) < β ^ eParam (L + 1) a b := by
  have h1 := batches_budget_plus_one h hN'_hi
  have hle :
      (kOut L a b β + fMax N L a b β N' + 1) * (2 * rL L a b β * β ^ eIn L a b) ≤
      (kOut L a b β + fMax N L a b β N' + 1) * (2 * rL L a b β * β ^ eIn L a b + 1) :=
    Nat.mul_le_mul_left _ (by omega)
  omega

theorem rhoIn_mul_le (h : StepHyp N w C L kC T' a b c lam β Λ₀) {ρ u : ℝ}
    (hρ_lo : (β : ℝ)⁻¹ ^ a ≤ ρ) (hu : 0 ≤ u) :
    rhoIn L a b β ρ * (2 * (rL L a b β : ℝ) * ((w + 1 : ℕ) : ℝ) * u) ≤
      epsBurst L a b β ρ / (64 * (w : ℝ)) * u := by
  have hβpos : (0 : ℝ) < (β : ℝ) := by have := h.hβ1; positivity
  have hw_pos : (0 : ℝ) < (w : ℝ) := by have := hw_ge_six h; positivity
  have hr_pos : (0 : ℝ) < (rL L a b β : ℝ) := by have := rL_pos h; positivity
  obtain ⟨heps_pos, _, _⟩ := epsBurst_bounds h hρ_lo
  unfold rhoIn
  have hsimp :
      epsBurst L a b β ρ / (256 * (rL L a b β : ℝ) * (β : ℝ) ^ 2) *
        (2 * (rL L a b β : ℝ) * ((w + 1 : ℕ) : ℝ) * u) =
      epsBurst L a b β ρ * (((w + 1 : ℕ) : ℝ) / (128 * (β : ℝ) ^ 2)) * u := by
    field_simp
    ring
  rw [hsimp, show epsBurst L a b β ρ / (64 * (w : ℝ)) * u =
      epsBurst L a b β ρ * (1 / (64 * (w : ℝ))) * u by ring]
  apply mul_le_mul_of_nonneg_right _ hu
  apply mul_le_mul_of_nonneg_left _ heps_pos.le
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hnat : (w + 1) * (64 * w) ≤ 1 * (128 * β ^ 2) := by
    have hw1 : 1 ≤ w := by have := hw_ge_six h; omega
    have hwβ : w ≤ β := h.hβw
    nlinarith
  exact_mod_cast hnat

theorem sIn_params (h : StepHyp N w C L kC T' a b c lam β Λ₀) {B : ℕ} {ρ uCard : ℝ}
    (hB : (B : ℝ) ≤ (N : ℝ) / (β : ℝ) ^ dParam (L + 1) a b)
    (hρ_lo : (β : ℝ)⁻¹ ^ a ≤ ρ)
    (huCard : (2 : ℝ) ^ w / ((C : ℝ) ^ kC * (β : ℝ) ^ c) ≤ uCard) :
    (β : ℝ)⁻¹ ^ aIn L a b ≤ rhoIn L a b β ρ ∧
    (B : ℝ) + (rL L a b β : ℝ) * ((w + 1 : ℕ) : ℝ) * (sBurst N L a b β : ℝ) * (w : ℝ) ≤
      (N : ℝ) / (β : ℝ) ^ dIn L a b ∧
    (2 : ℝ) ^ w / ((C : ℝ) ^ (kC + 1) * (β : ℝ) ^ cIn L a b c) ≤
      (1 / 2 : ℝ) * uTarget N w C L a b β ρ uCard ∧
    rhoIn L a b β ρ *
      (2 * (rL L a b β : ℝ) * ((w + 1 : ℕ) : ℝ) * uTarget N w C L a b β ρ uCard) ≤
      epsBurst L a b β ρ / (64 * (w : ℝ)) * uTarget N w C L a b β ρ uCard := by
  have hβpos : 0 < β := by have := h.hβ1; omega
  have hβR : (0 : ℝ) < (β : ℝ) := by exact_mod_cast hβpos
  have hβ1 : (1 : ℝ) ≤ (β : ℝ) := by have := h.hβ1; exact_mod_cast (show 1 ≤ β by omega)
  have hw_pos : (0 : ℝ) < (w : ℝ) := by have := hw_ge_six h; positivity
  have hC_pos : (0 : ℝ) < (C : ℝ) := by have := h.hC; positivity
  have hN_pos : (0 : ℝ) < (N : ℝ) := by have := h.hN; positivity
  have hwβ : (w : ℝ) ≤ (β : ℝ) := by exact_mod_cast h.hβw
  obtain ⟨heps_pos, _, heps_ge⟩ := epsBurst_bounds h hρ_lo
  obtain ⟨_, hs_lo, _, hs_mul⟩ := sBurst_bounds h
  have h1 : (β : ℝ)⁻¹ ^ aIn L a b ≤ rhoIn L a b β ρ := by
    have hr_pos : (0 : ℝ) < (rL L a b β : ℝ) := by have := rL_pos h; positivity
    unfold rhoIn
    rw [inv_pow, show ((β : ℝ) ^ aIn L a b)⁻¹ = 1 / (β : ℝ) ^ aIn L a b by ring]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h4096 : (4096 : ℝ) ≤ (β : ℝ) ^ 2 := by
      have hnat : 4096 ≤ β ^ 2 := by have := h.hβ1; nlinarith
      exact_mod_cast hnat
    have hmul : 16 * (β : ℝ) ^ (a + 2 * rExp L a b) * epsBurst L a b β ρ ≥ 1 := by
      have := (div_le_iff₀ (show (0 : ℝ) < 16 * (β : ℝ) ^ (a + 2 * rExp L a b) by positivity)).mp
        heps_ge
      linarith
    have hr_eq : (rL L a b β : ℝ) = (β : ℝ) ^ rExp L a b := by unfold rL; push_cast; rfl
    have hden_le : 256 * (rL L a b β : ℝ) * (β : ℝ) ^ 2 *
        (16 * (β : ℝ) ^ (a + 2 * rExp L a b)) ≤ (β : ℝ) ^ aIn L a b := by
      rw [hr_eq]
      calc 256 * (β : ℝ) ^ rExp L a b * (β : ℝ) ^ 2 * (16 * (β : ℝ) ^ (a + 2 * rExp L a b))
          = 4096 * (β : ℝ) ^ (a + 3 * rExp L a b + 2) := by
              rw [show a + 3 * rExp L a b + 2 =
                  rExp L a b + 2 + (a + 2 * rExp L a b) by omega, pow_add, pow_add]
              ring
        _ ≤ (β : ℝ) ^ 2 * (β : ℝ) ^ (a + 3 * rExp L a b + 2) :=
            mul_le_mul_of_nonneg_right h4096 (by positivity)
        _ = (β : ℝ) ^ aIn L a b := by
            unfold aIn
            rw [show a + 3 * rExp L a b + 4 = (a + 3 * rExp L a b + 2) + 2 by omega, pow_add]
            ring
    have hcancel : (256 * (rL L a b β : ℝ) * (β : ℝ) ^ 2) *
        (16 * (β : ℝ) ^ (a + 2 * rExp L a b)) ≤
        (epsBurst L a b β ρ * (β : ℝ) ^ aIn L a b) * (16 * (β : ℝ) ^ (a + 2 * rExp L a b)) := by
      calc (256 * (rL L a b β : ℝ) * (β : ℝ) ^ 2) * (16 * (β : ℝ) ^ (a + 2 * rExp L a b))
          ≤ (β : ℝ) ^ aIn L a b * 1 := by linarith
        _ ≤ (β : ℝ) ^ aIn L a b * (16 * (β : ℝ) ^ (a + 2 * rExp L a b) * epsBurst L a b β ρ) :=
            mul_le_mul_of_nonneg_left hmul (by positivity)
        _ = (epsBurst L a b β ρ * (β : ℝ) ^ aIn L a b) *
            (16 * (β : ℝ) ^ (a + 2 * rExp L a b)) := by ring
    have := le_of_mul_le_mul_right hcancel (by positivity)
    linarith
  have h2 : (B : ℝ) + (rL L a b β : ℝ) * ((w + 1 : ℕ) : ℝ) * (sBurst N L a b β : ℝ) * (w : ℝ) ≤
      (N : ℝ) / (β : ℝ) ^ dIn L a b := by
    have hB_half : (B : ℝ) ≤ (1 / 2 : ℝ) * ((N : ℝ) / (β : ℝ) ^ dIn L a b) := by
      refine le_trans hB ?_
      rw [show (1 / 2 : ℝ) * ((N : ℝ) / (β : ℝ) ^ dIn L a b) =
          (N : ℝ) / (2 * (β : ℝ) ^ dIn L a b) by ring]
      apply div_le_div_of_nonneg_left hN_pos.le (by positivity)
      have hd_ge : dIn L a b + 1 ≤ dParam (L + 1) a b := by
        have := dParam_succ_ge_in L a b; omega
      have h2β : (2 : ℝ) ≤ (β : ℝ) := by
        have := h.hβ1; exact_mod_cast (show 2 ≤ β by omega)
      calc 2 * (β : ℝ) ^ dIn L a b ≤ (β : ℝ) * (β : ℝ) ^ dIn L a b := by gcongr
        _ = (β : ℝ) ^ (dIn L a b + 1) := by rw [← pow_succ']
        _ ≤ (β : ℝ) ^ dParam (L + 1) a b := pow_le_pow_right₀ hβ1 hd_ge
    have hQ_half : (rL L a b β : ℝ) * ((w + 1 : ℕ) : ℝ) * (sBurst N L a b β : ℝ) * (w : ℝ) ≤
        (1 / 2 : ℝ) * ((N : ℝ) / (β : ℝ) ^ dIn L a b) := by
      have hsR : 8 * (rL L a b β : ℝ) * (β : ℝ) ^ (dIn L a b + 2) * (sBurst N L a b β : ℝ) ≤
          (N : ℝ) := by exact_mod_cast hs_mul
      have hww : ((w + 1 : ℕ) : ℝ) * (w : ℝ) ≤ 2 * (β : ℝ) ^ 2 := by
        have hnat : (w + 1) * w ≤ 2 * β ^ 2 := by
          have hw1 : 1 ≤ w := by have := hw_ge_six h; omega
          have := h.hβw
          nlinarith
        exact_mod_cast hnat
      rw [show (1 / 2 : ℝ) * ((N : ℝ) / (β : ℝ) ^ dIn L a b) =
          (N : ℝ) / (2 * (β : ℝ) ^ dIn L a b) by ring,
        le_div_iff₀ (by positivity)]
      calc (rL L a b β : ℝ) * ((w + 1 : ℕ) : ℝ) * (sBurst N L a b β : ℝ) * (w : ℝ) *
            (2 * (β : ℝ) ^ dIn L a b)
          = 2 * (rL L a b β : ℝ) * (sBurst N L a b β : ℝ) * (β : ℝ) ^ dIn L a b *
            (((w + 1 : ℕ) : ℝ) * (w : ℝ)) := by ring
        _ ≤ 2 * (rL L a b β : ℝ) * (sBurst N L a b β : ℝ) * (β : ℝ) ^ dIn L a b *
            (2 * (β : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left hww (by positivity)
        _ = 4 * (rL L a b β : ℝ) * (β : ℝ) ^ (dIn L a b + 2) * (sBurst N L a b β : ℝ) := by
            rw [pow_add]; ring
        _ ≤ 8 * (rL L a b β : ℝ) * (β : ℝ) ^ (dIn L a b + 2) * (sBurst N L a b β : ℝ) := by
            nlinarith [show (0 : ℝ) ≤ (rL L a b β : ℝ) * (β : ℝ) ^ (dIn L a b + 2) *
              (sBurst N L a b β : ℝ) by positivity]
        _ ≤ (N : ℝ) := hsR
    linarith
  have h3 : (2 : ℝ) ^ w / ((C : ℝ) ^ (kC + 1) * (β : ℝ) ^ cIn L a b c) ≤
      (1 / 2 : ℝ) * uTarget N w C L a b β ρ uCard := by
    unfold uTarget
    rw [show (1 / 2 : ℝ) * (epsBurst L a b β ρ * (sBurst N L a b β : ℝ) /
          (64 * ((C * N : ℕ) : ℝ) * (w : ℝ)) * uCard) =
        epsBurst L a b β ρ * (sBurst N L a b β : ℝ) * uCard /
          (128 * (C : ℝ) * (N : ℝ) * (w : ℝ)) by push_cast; ring]
    have hprod :
        (N : ℝ) * (2 : ℝ) ^ w /
          (256 * (C : ℝ) ^ kC * (β : ℝ) ^ (a + 3 * rExp L a b + dIn L a b + c + 2)) ≤
        epsBurst L a b β ρ * (sBurst N L a b β : ℝ) * uCard := by
      have hm1 := mul_le_mul heps_ge hs_lo (by positivity) (by positivity)
      have hm2 := mul_le_mul hm1 huCard (by positivity) (by positivity)
      refine le_trans ?_ hm2
      apply le_of_eq
      have hexp : a + 3 * rExp L a b + dIn L a b + c + 2 =
          (a + 2 * rExp L a b) + (rExp L a b + dIn L a b + 2) + c := by omega
      rw [hexp, pow_add, pow_add]
      ring
    refine le_trans ?_ (div_le_div_of_nonneg_right hprod
      (show (0 : ℝ) ≤ 128 * (C : ℝ) * (N : ℝ) * (w : ℝ) by positivity))
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have h32768 : (32768 : ℝ) ≤ (β : ℝ) := by
      have hnat : 32768 ≤ β := by have := h.hβ1; omega
      exact_mod_cast hnat
    calc (2 : ℝ) ^ w * (256 * (C : ℝ) ^ kC * (β : ℝ) ^ (a + 3 * rExp L a b + dIn L a b + c + 2) *
          (128 * (C : ℝ) * (N : ℝ) * (w : ℝ)))
        ≤ (2 : ℝ) ^ w * (256 * (C : ℝ) ^ kC * (β : ℝ) ^ (a + 3 * rExp L a b + dIn L a b + c + 2) *
          (128 * (C : ℝ) * (N : ℝ) * (β : ℝ))) := by gcongr
      _ = (N : ℝ) * (2 : ℝ) ^ w * (C : ℝ) ^ (kC + 1) *
          ((32768 : ℝ) * (β : ℝ) ^ (a + 3 * rExp L a b + dIn L a b + c + 3)) := by
            rw [pow_succ (C : ℝ) kC, pow_succ (β : ℝ)]; ring
      _ ≤ (N : ℝ) * (2 : ℝ) ^ w * (C : ℝ) ^ (kC + 1) *
          ((β : ℝ) * (β : ℝ) ^ (a + 3 * rExp L a b + dIn L a b + c + 3)) := by gcongr
      _ = (N : ℝ) * (2 : ℝ) ^ w * ((C : ℝ) ^ (kC + 1) * (β : ℝ) ^ cIn L a b c) := by
            unfold cIn; rw [← pow_succ']; ring
  have huTarget_nonneg : 0 ≤ uTarget N w C L a b β ρ uCard := by
    have : 0 ≤ (2 : ℝ) ^ w / ((C : ℝ) ^ (kC + 1) * (β : ℝ) ^ cIn L a b c) := by positivity
    linarith
  have h4 := rhoIn_mul_le h hρ_lo huTarget_nonneg
  exact ⟨h1, h2, h3, h4⟩

end StepInequalities

end CellProbeMembership.Internal
