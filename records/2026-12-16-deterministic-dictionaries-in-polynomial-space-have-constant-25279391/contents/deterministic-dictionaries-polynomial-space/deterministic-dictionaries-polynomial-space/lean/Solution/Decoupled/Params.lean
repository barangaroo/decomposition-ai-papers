import Solution.Params

/-!
# Decoupled Base-`β` Step-1 / Step-2 Parameter Inequalities

Reuses all recursive exponents (`dParam`, `eParam`, `eMax`, `depthExp`, `dOut`, `eOut`, `rExp`,
`bIn`, `aIn`, `bInP`, `dIn`, `eIn`, `cIn`, `lamOut`, `eStep`, `rL`, `nStage`, `sBurst`, `nOut`,
`kOut`, `dMax`, `fMax`, `epsBurst`, `p1`, `bOut`) directly from `Solution.Params`, decoupling
key bit-width `u`, external cell bit-width `bCell`, and effective cell/address width `wEff`
(`24 ≤ wEff`, `bCell ≤ wEff`, `2 * Nat.clog 2 (C * N + 1) ≤ wEff`, `wEff ≤ β`).
-/

namespace CellProbeMembership.Decoupled

open CellProbeMembership.Internal

/-- Decoupled step hypotheses at level `L + 1` with key width `u`, cell width `bCell`,
effective width `wEff ≥ max(24, bCell, 2 * ⌈log₂(C * N + 1)⌉)`, and `2 ^ u` in `(H3)`. -/
structure DecStepHyp (N u bCell wEff C L kC T' a b c lam β : ℕ) (Λ₀ : ℝ) : Prop where
  hN : 16 ≤ N
  hC : 1 ≤ C
  hT' : 1 ≤ T'
  hβ1 : 1000000 ≤ β
  hw24 : 24 ≤ wEff
  hbCell_le : bCell ≤ wEff
  hlogS_le : 2 * Nat.clog 2 (C * N + 1) ≤ wEff
  hβwEff : wEff ≤ β
  hβT : 1000000 * 21 ^ (L + 1) * T' ≤ β
  hΛ₀ : 1 ≤ Λ₀
  hβN : β ^ eMax (L + 1) a b c lam ≤ N
  hβU : (N : ℝ) * (C : ℝ) ^ (kC + (L + 1)) * Λ₀ * (β : ℝ) ^ eMax (L + 1) a b c lam ≤ (2 : ℝ) ^ u

/-- Decoupled inner density threshold `ρ_in := ε_burst / (512 * r_L * β^2)`. -/
noncomputable def decRhoIn (L a b β : ℕ) (ρ : ℝ) : ℝ :=
  epsBurst L a b β ρ / (512 * (rL L a b β : ℝ) * (β : ℝ) ^ 2)

/-- Decoupled target sub-universe size `u_target := (ε_burst * s_burst / (128 * (C * N) * wEff)) * |U|`. -/
noncomputable def decUTarget (N wEff C L a b β : ℕ) (ρ uCard : ℝ) : ℝ :=
  epsBurst L a b β ρ * (sBurst N L a b β : ℝ) / (128 * ((C * N : ℕ) : ℝ) * (wEff : ℝ)) * uCard

/-- Effective width `W_eff(bCell, S') := max 24 (max bCell (2 * Nat.clog 2 (S' + 1)))`. -/
def effWidth (bCell S' : ℕ) : ℕ :=
  max 24 (max bCell (2 * Nat.clog 2 (S' + 1)))

lemma twentyfour_le_effWidth (bCell S' : ℕ) : 24 ≤ effWidth bCell S' := le_max_left _ _

lemma bCell_le_effWidth (bCell S' : ℕ) : bCell ≤ effWidth bCell S' :=
  le_trans (le_max_left _ _) (le_max_right _ _)

lemma two_mul_clog_le_effWidth (bCell S' : ℕ) : 2 * Nat.clog 2 (S' + 1) ≤ effWidth bCell S' :=
  le_trans (le_max_right _ _) (le_max_right _ _)

lemma dParam_le_eMax (L a b c lam : ℕ) : dParam L a b ≤ eMax L a b c lam := by
  cases L with
  | zero => rw [dParam_zero, eMax_zero]; omega
  | succ L =>
      have h := eStep_le_eMax L a b c lam
      unfold eStep at h
      omega

section StepInequalities

variable {N u bCell wEff C L kC T' a b c lam β : ℕ} {Λ₀ : ℝ}

theorem dec_hβT_in (h : DecStepHyp N u bCell wEff C L kC T' a b c lam β Λ₀) :
    1000000 * 21 ^ L * (21 * T') ≤ β := by
  have heq : 1000000 * 21 ^ L * (21 * T') = 1000000 * 21 ^ (L + 1) * T' := by rw [pow_succ]; ring
  rw [heq]; exact h.hβT

theorem dec_hβT_out (h : DecStepHyp N u bCell wEff C L kC T' a b c lam β Λ₀) :
    1000000 * 21 ^ L * (4 * T') ≤ β :=
  le_trans (Nat.mul_le_mul_left _ (by omega)) (dec_hβT_in h)

theorem dec_hβT_base (h : DecStepHyp N u bCell wEff C L kC T' a b c lam β Λ₀) :
    1000000 * T' ≤ β := by
  have h1 : 1 ≤ 21 ^ (L + 1) := Nat.one_le_pow _ _ (by omega)
  calc 1000000 * T' = 1000000 * 1 * T' := by ring
    _ ≤ 1000000 * 21 ^ (L + 1) * T' := Nat.mul_le_mul_right T' (Nat.mul_le_mul_left 1000000 h1)
    _ ≤ β := h.hβT

theorem dec_hβN_step (h : DecStepHyp N u bCell wEff C L kC T' a b c lam β Λ₀) :
    β ^ eStep L a b c lam ≤ N :=
  le_trans (Nat.pow_le_pow_right (by have := h.hβ1; omega) (eStep_le_eMax L a b c lam)) h.hβN

theorem dec_hβU_step (h : DecStepHyp N u bCell wEff C L kC T' a b c lam β Λ₀) :
    (N : ℝ) * (C : ℝ) ^ (kC + (L + 1)) * Λ₀ * (β : ℝ) ^ eStep L a b c lam ≤ (2 : ℝ) ^ u := by
  have hβ1R : (1 : ℝ) ≤ (β : ℝ) := by have := h.hβ1; exact_mod_cast (show 1 ≤ β by omega)
  have hpow := pow_le_pow_right₀ hβ1R (eStep_le_eMax L a b c lam)
  have hnn : 0 ≤ (N : ℝ) * (C : ℝ) ^ (kC + (L + 1)) * Λ₀ := by have := h.hΛ₀; positivity
  exact le_trans (mul_le_mul_of_nonneg_left hpow hnn) h.hβU

theorem dec_hβN_in (h : DecStepHyp N u bCell wEff C L kC T' a b c lam β Λ₀) :
    β ^ eMax L (aIn L a b) (bInP L a b) (cIn L a b c) lam ≤ N :=
  le_trans (Nat.pow_le_pow_right (by have := h.hβ1; omega) (eMax_in_le_eMax L a b c lam)) h.hβN

theorem dec_hβU_in (h : DecStepHyp N u bCell wEff C L kC T' a b c lam β Λ₀) :
    (N : ℝ) * (C : ℝ) ^ ((kC + 1) + L) * Λ₀ *
      (β : ℝ) ^ eMax L (aIn L a b) (bInP L a b) (cIn L a b c) lam ≤ (2 : ℝ) ^ u := by
  have hβ1R : (1 : ℝ) ≤ (β : ℝ) := by have := h.hβ1; exact_mod_cast (show 1 ≤ β by omega)
  have hpow := pow_le_pow_right₀ hβ1R (eMax_in_le_eMax L a b c lam)
  have hnn : 0 ≤ (N : ℝ) * (C : ℝ) ^ (kC + (L + 1)) * Λ₀ := by have := h.hΛ₀; positivity
  rw [show (kC + 1) + L = kC + (L + 1) by omega]
  exact le_trans (mul_le_mul_of_nonneg_left hpow hnn) h.hβU

theorem dec_hβN_out (h : DecStepHyp N u bCell wEff C L kC T' a b c lam β Λ₀) :
    β ^ eMax L (a + 1) (b + 1) c (lamOut L a b lam) ≤ N :=
  le_trans (Nat.pow_le_pow_right (by have := h.hβ1; omega) (eMax_out_le_eMax L a b c lam)) h.hβN

theorem dec_hβU_out (h : DecStepHyp N u bCell wEff C L kC T' a b c lam β Λ₀) :
    (N : ℝ) * (C : ℝ) ^ (kC + L) * Λ₀ *
      (β : ℝ) ^ eMax L (a + 1) (b + 1) c (lamOut L a b lam) ≤ (2 : ℝ) ^ u := by
  have hβ1R : (1 : ℝ) ≤ (β : ℝ) := by have := h.hβ1; exact_mod_cast (show 1 ≤ β by omega)
  have hC1R : (1 : ℝ) ≤ (C : ℝ) := by exact_mod_cast h.hC
  have hCpow : (C : ℝ) ^ (kC + L) ≤ (C : ℝ) ^ (kC + (L + 1)) := pow_le_pow_right₀ hC1R (by omega)
  have hpow := pow_le_pow_right₀ hβ1R (eMax_out_le_eMax L a b c lam)
  have hΛ₀ : 0 ≤ Λ₀ := by linarith [h.hΛ₀]
  calc (N : ℝ) * (C : ℝ) ^ (kC + L) * Λ₀ * (β : ℝ) ^ eMax L (a + 1) (b + 1) c (lamOut L a b lam)
      ≤ (N : ℝ) * (C : ℝ) ^ (kC + (L + 1)) * Λ₀ * (β : ℝ) ^ eMax (L + 1) a b c lam := by gcongr
    _ ≤ (2 : ℝ) ^ u := h.hβU

private theorem pow_le_N_of_le_eStep (h : DecStepHyp N u bCell wEff C L kC T' a b c lam β Λ₀) {k : ℕ}
    (hk : k ≤ eStep L a b c lam) : β ^ k ≤ N :=
  le_trans (Nat.pow_le_pow_right (by have := h.hβ1; omega) hk) (dec_hβN_step h)

private theorem mul_C_pow_le_two_pow_u_of_le_eStep
    (h : DecStepHyp N u bCell wEff C L kC T' a b c lam β Λ₀) {k : ℕ}
    (hk : k ≤ eStep L a b c lam) : N * C ^ (kC + 1) * β ^ k ≤ 2 ^ u := by
  have hβ1R : (1 : ℝ) ≤ (β : ℝ) := by have := h.hβ1; exact_mod_cast (show 1 ≤ β by omega)
  have hC1R : (1 : ℝ) ≤ (C : ℝ) := by exact_mod_cast h.hC
  have hreal : ((N * C ^ (kC + 1) * β ^ k : ℕ) : ℝ) ≤ ((2 ^ u : ℕ) : ℝ) := by
    push_cast
    calc (N : ℝ) * (C : ℝ) ^ (kC + 1) * (β : ℝ) ^ k
        = (N : ℝ) * (C : ℝ) ^ (kC + 1) * 1 * (β : ℝ) ^ k := by ring
      _ ≤ (N : ℝ) * (C : ℝ) ^ (kC + (L + 1)) * Λ₀ * (β : ℝ) ^ eStep L a b c lam := by
          have hCpow : (C : ℝ) ^ (kC + 1) ≤ (C : ℝ) ^ (kC + (L + 1)) := pow_le_pow_right₀ hC1R (by omega)
          have hβpow : (β : ℝ) ^ k ≤ (β : ℝ) ^ eStep L a b c lam := pow_le_pow_right₀ hβ1R hk
          have hΛ : (1 : ℝ) ≤ Λ₀ := h.hΛ₀
          gcongr
      _ ≤ (2 : ℝ) ^ u := dec_hβU_step h
  exact_mod_cast hreal

/-- Core decoupled address-width bound: `(C * N + 1) ^ 2 ≤ 2 ^ wEff`. -/
theorem dec_sq_CN_succ_le_two_pow_wEff (h : DecStepHyp N u bCell wEff C L kC T' a b c lam β Λ₀) :
    (C * N + 1) ^ 2 ≤ 2 ^ wEff := by
  have h1 : C * N + 1 ≤ 2 ^ Nat.clog 2 (C * N + 1) := Nat.le_pow_clog (by norm_num) (C * N + 1)
  calc (C * N + 1) ^ 2 ≤ (2 ^ Nat.clog 2 (C * N + 1)) ^ 2 := Nat.pow_le_pow_left h1 2
    _ = 2 ^ (2 * Nat.clog 2 (C * N + 1)) := by rw [← pow_mul, mul_comm]
    _ ≤ 2 ^ wEff := Nat.pow_le_pow_right (by norm_num) h.hlogS_le

theorem dec_rL_pos (h : DecStepHyp N u bCell wEff C L kC T' a b c lam β Λ₀) : 1 ≤ rL L a b β :=
  Nat.one_le_pow _ _ (by have := h.hβ1; omega)

private theorem nat_le_two_mul_div {n m : ℕ} (hm : 0 < m) (hmn : m ≤ n) : n ≤ 2 * m * (n / m) := by
  have hq : 1 ≤ n / m := Nat.div_pos hmn hm
  have hlt : n < m * (n / m + 1) := by
    have := Nat.div_add_mod n m; have := Nat.mod_lt n hm; nlinarith
  nlinarith

theorem dec_nStage_bounds (h : DecStepHyp N u bCell wEff C L kC T' a b c lam β Λ₀) :
    1 ≤ nStage N L a b β ∧
    (N : ℝ) / (β : ℝ) ^ bInP L a b ≤ (nStage N L a b β : ℝ) ∧
    (N : ℝ) / (2 * (β : ℝ) ^ bIn L a b) ≤ (nStage N L a b β : ℝ) ∧
    nStage N L a b β * β ^ bIn L a b ≤ N ∧
    nStage N L a b β ≤ N := by
  have hβpos : 0 < β := by have := h.hβ1; omega
  have hm_pos : 0 < β ^ bIn L a b := pow_pos hβpos _
  have hm_le : β ^ bIn L a b ≤ N := pow_le_N_of_le_eStep h (by unfold eStep; omega)
  have h1 : 1 ≤ nStage N L a b β := Nat.div_pos hm_le hm_pos
  have h2nat : N ≤ 2 * β ^ bIn L a b * nStage N L a b β := nat_le_two_mul_div hm_pos hm_le
  have hβR : (0 : ℝ) < (β : ℝ) := by exact_mod_cast hβpos
  have h3 : (N : ℝ) / (2 * (β : ℝ) ^ bIn L a b) ≤ (nStage N L a b β : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    have h2R : (N : ℝ) ≤ 2 * (β : ℝ) ^ bIn L a b * (nStage N L a b β : ℝ) := by exact_mod_cast h2nat
    linarith
  have h2 : (N : ℝ) / (β : ℝ) ^ bInP L a b ≤ (nStage N L a b β : ℝ) := by
    refine le_trans ?_ h3
    apply div_le_div_of_nonneg_left (Nat.cast_nonneg N) (by positivity)
    show 2 * (β : ℝ) ^ bIn L a b ≤ (β : ℝ) ^ (bIn L a b + 1)
    rw [pow_succ']
    have hβ2 : (2 : ℝ) ≤ (β : ℝ) := by have := h.hβ1; exact_mod_cast (show 2 ≤ β by omega)
    nlinarith [pow_nonneg hβR.le (bIn L a b)]
  refine ⟨h1, h2, h3, Nat.div_mul_le_self N _, Nat.div_le_self N _⟩

theorem dec_sBurst_bounds (h : DecStepHyp N u bCell wEff C L kC T' a b c lam β Λ₀) :
    1 ≤ sBurst N L a b β ∧
    (N : ℝ) / (16 * (β : ℝ) ^ (rExp L a b + dIn L a b + 2)) ≤ (sBurst N L a b β : ℝ) ∧
    sBurst N L a b β ≤ C * N ∧
    8 * rL L a b β * β ^ (dIn L a b + 2) * sBurst N L a b β ≤ N := by
  have hβpos : 0 < β := by have := h.hβ1; omega
  have hm_eq : 8 * rL L a b β * β ^ (dIn L a b + 2) = 8 * β ^ (rExp L a b + dIn L a b + 2) := by
    unfold rL; rw [pow_add]; ring
  have hm_pos : 0 < 8 * rL L a b β * β ^ (dIn L a b + 2) := by rw [hm_eq]; positivity
  have hm_le : 8 * rL L a b β * β ^ (dIn L a b + 2) ≤ N := by
    rw [hm_eq]
    calc 8 * β ^ (rExp L a b + dIn L a b + 2)
        ≤ β * β ^ (rExp L a b + dIn L a b + 2) := Nat.mul_le_mul_right _ (by have := h.hβ1; omega)
      _ = β ^ (rExp L a b + dIn L a b + 3) := by rw [← pow_succ']
      _ ≤ N := pow_le_N_of_le_eStep h (by unfold eStep; omega)
  have h1 : 1 ≤ sBurst N L a b β := Nat.div_pos hm_le hm_pos
  have h2nat : N ≤ 16 * β ^ (rExp L a b + dIn L a b + 2) * sBurst N L a b β := by
    have htmp : N ≤ 2 * (8 * rL L a b β * β ^ (dIn L a b + 2)) * sBurst N L a b β :=
      nat_le_two_mul_div hm_pos hm_le
    rw [hm_eq] at htmp; linarith
  have h2 : (N : ℝ) / (16 * (β : ℝ) ^ (rExp L a b + dIn L a b + 2)) ≤ (sBurst N L a b β : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    have h2R : (N : ℝ) ≤ 16 * (β : ℝ) ^ (rExp L a b + dIn L a b + 2) * (sBurst N L a b β : ℝ) := by
      exact_mod_cast h2nat
    linarith
  exact ⟨h1, h2, le_trans (Nat.div_le_self N _) (Nat.le_mul_of_pos_left N (by have := h.hC; omega)),
    Nat.mul_div_le N _⟩

theorem dec_nOut_bounds (h : DecStepHyp N u bCell wEff C L kC T' a b c lam β Λ₀) {N' : ℕ}
    (hN'_lo : (N : ℝ) / (β : ℝ) ^ b ≤ (N' : ℝ)) (hN'_hi : N' ≤ N) :
    (N : ℝ) / (β : ℝ) ^ (b + 1) ≤ (nOut N' : ℝ) ∧
    nOut N' ≤ N ∧
    T' * N' < 4 * T' * nOut N' ∧
    1 ≤ nOut N' := by
  have hβpos : 0 < β := by have := h.hβ1; omega
  have hβR : (0 : ℝ) < (β : ℝ) := by exact_mod_cast hβpos
  have hb_exp : b + 10 ≤ eStep L a b c lam := by have := bIn_ge_eOut L a b; unfold eStep; omega
  have hN_ge : β ^ b * β ^ 10 ≤ N := by rw [← pow_add]; exact pow_le_N_of_le_eStep h hb_exp
  have hN'_ge_4 : 4 ≤ N' := by
    have h1 : (β : ℝ) ^ 10 ≤ (N : ℝ) / (β : ℝ) ^ b := by
      rw [le_div_iff₀ (by positivity)]
      have : (β : ℝ) ^ b * (β : ℝ) ^ 10 ≤ (N : ℝ) := by exact_mod_cast hN_ge
      linarith
    have h3 : β ^ 10 ≤ N' := by exact_mod_cast (le_trans h1 hN'_lo)
    have h4 : 4 ≤ β ^ 10 := le_trans (by have := h.hβ1; omega : 4 ≤ β)
      (by simpa [pow_one] using Nat.pow_le_pow_right hβpos (by omega : 1 ≤ 10))
    omega
  have h4 : 1 ≤ nOut N' := by unfold nOut; omega
  have h2 : nOut N' ≤ N := by unfold nOut; omega
  have hN'_le_3 : N' ≤ 3 * nOut N' := by unfold nOut; omega
  have h3 : T' * N' < 4 * T' * nOut N' := by
    have hT' : 0 < T' := by have := h.hT'; omega
    calc T' * N' < T' * (4 * nOut N') := Nat.mul_lt_mul_of_pos_left (by omega) hT'
      _ = 4 * T' * nOut N' := by ring
  have h1 : (N : ℝ) / (β : ℝ) ^ (b + 1) ≤ (nOut N' : ℝ) := by
    have h3R : (N' : ℝ) ≤ 3 * (nOut N' : ℝ) := by exact_mod_cast hN'_le_3
    have hβ3 : (3 : ℝ) ≤ (β : ℝ) := by have := h.hβ1; exact_mod_cast (show 3 ≤ β by omega)
    have hN_le : (N : ℝ) ≤ (N' : ℝ) * (β : ℝ) ^ b := (div_le_iff₀ (by positivity)).mp hN'_lo
    rw [div_le_iff₀ (by positivity), pow_succ']
    calc (N : ℝ) ≤ (N' : ℝ) * (β : ℝ) ^ b := hN_le
      _ ≤ (3 * (nOut N' : ℝ)) * (β : ℝ) ^ b := mul_le_mul_of_nonneg_right h3R (by positivity)
      _ ≤ ((β : ℝ) * (nOut N' : ℝ)) * (β : ℝ) ^ b := by gcongr
      _ = (nOut N' : ℝ) * ((β : ℝ) * (β : ℝ) ^ b) := by ring
  exact ⟨h1, h2, h3, h4⟩

theorem dec_epsBurst_bounds (h : DecStepHyp N u bCell wEff C L kC T' a b c lam β Λ₀) {ρ : ℝ}
    (hρ_lo : (β : ℝ)⁻¹ ^ a ≤ ρ) :
    0 < epsBurst L a b β ρ ∧
    epsBurst L a b β ρ ≤ ρ / 2 ∧
    1 / (16 * (β : ℝ) ^ (a + 2 * rExp L a b)) ≤ epsBurst L a b β ρ := by
  have hβpos : (0 : ℝ) < (β : ℝ) := by have := h.hβ1; positivity
  have hρ_pos : 0 < ρ := lt_of_lt_of_le (by positivity) hρ_lo
  have hr1 : 1 ≤ rL L a b β := dec_rL_pos h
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
      calc 4 * ((rL L a b β + 1 : ℕ) : ℝ) ^ 2 ≤ 4 * (2 * (β : ℝ) ^ rExp L a b) ^ 2 := by nlinarith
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

/-- Truncated dyadic bucket bound `4 * (C * N) / epsBurst ≤ 2 ^ wEff`. -/
theorem dec_lemma81_4S_le (h : DecStepHyp N u bCell wEff C L kC T' a b c lam β Λ₀) {ρ : ℝ}
    (hρ_lo : (β : ℝ)⁻¹ ^ a ≤ ρ) :
    4 * ((C * N : ℕ) : ℝ) / epsBurst L a b β ρ ≤ (2 : ℝ) ^ wEff := by
  obtain ⟨heps_pos, _, heps_ge⟩ := dec_epsBurst_bounds h hρ_lo
  rw [div_le_iff₀ heps_pos]
  have h1 : 1 ≤ 16 * (β : ℝ) ^ (a + 2 * rExp L a b) * epsBurst L a b β ρ := by
    have := (div_le_iff₀ (show (0 : ℝ) < 16 * (β : ℝ) ^ (a + 2 * rExp L a b) by
      have := h.hβ1; positivity)).mp heps_ge
    linarith
  have h64 : 64 * β ^ (a + 2 * rExp L a b) ≤ N := by
    calc 64 * β ^ (a + 2 * rExp L a b) ≤ β * β ^ (a + 2 * rExp L a b) :=
          Nat.mul_le_mul_right _ (by have := h.hβ1; omega)
      _ = β ^ (a + 2 * rExp L a b + 1) := by rw [← pow_succ']
      _ ≤ N := pow_le_N_of_le_eStep h (by unfold eStep; omega)
  have hN_le_CN : N ≤ C * N := Nat.le_mul_of_pos_left N (by have := h.hC; omega)
  have hsq : (C * N) * (64 * β ^ (a + 2 * rExp L a b)) ≤ 2 ^ wEff := by
    calc (C * N) * (64 * β ^ (a + 2 * rExp L a b))
        ≤ (C * N) * N := Nat.mul_le_mul_left _ h64
      _ ≤ (C * N) * (C * N) := Nat.mul_le_mul_left _ hN_le_CN
      _ ≤ (C * N + 1) ^ 2 := by nlinarith
      _ ≤ 2 ^ wEff := dec_sq_CN_succ_le_two_pow_wEff h
  have hsqR : ((C * N : ℕ) : ℝ) * (64 * (β : ℝ) ^ (a + 2 * rExp L a b)) ≤ (2 : ℝ) ^ wEff := by
    exact_mod_cast hsq
  have hmul : 4 * ((C * N : ℕ) : ℝ) * (16 * (β : ℝ) ^ (a + 2 * rExp L a b)) ≤ (2 : ℝ) ^ wEff := by
    linarith
  have hcancel : 4 * ((C * N : ℕ) : ℝ) * (16 * (β : ℝ) ^ (a + 2 * rExp L a b)) ≤
      ((2 : ℝ) ^ wEff * epsBurst L a b β ρ) * (16 * (β : ℝ) ^ (a + 2 * rExp L a b)) := by
    calc 4 * ((C * N : ℕ) : ℝ) * (16 * (β : ℝ) ^ (a + 2 * rExp L a b))
        ≤ (2 : ℝ) ^ wEff * 1 := by linarith
      _ ≤ (2 : ℝ) ^ wEff * (16 * (β : ℝ) ^ (a + 2 * rExp L a b) * epsBurst L a b β ρ) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = ((2 : ℝ) ^ wEff * epsBurst L a b β ρ) * (16 * (β : ℝ) ^ (a + 2 * rExp L a b)) := by ring
  exact le_of_mul_le_mul_right hcancel (by have := h.hβ1; positivity)

theorem dec_lemma81_s_hyp (h : DecStepHyp N u bCell wEff C L kC T' a b c lam β Λ₀) {B : ℕ} {ρ : ℝ}
    (hB : (B : ℝ) ≤ (N : ℝ) / (β : ℝ) ^ dParam (L + 1) a b)
    (hρ_lo : (β : ℝ)⁻¹ ^ a ≤ ρ) :
    400 * (wEff : ℝ) * ((B + wEff : ℕ) : ℝ) / epsBurst L a b β ρ ≤ (sBurst N L a b β : ℝ) := by
  have hβpos : (0 : ℝ) < (β : ℝ) := by have := h.hβ1; positivity
  have hβ1 : (1 : ℝ) ≤ (β : ℝ) := by have := h.hβ1; exact_mod_cast (show 1 ≤ β by omega)
  have hwβ : (wEff : ℝ) ≤ (β : ℝ) := by exact_mod_cast h.hβwEff
  obtain ⟨heps_pos, _, heps_ge⟩ := dec_epsBurst_bounds h hρ_lo
  obtain ⟨_, hs_lo, _, _⟩ := dec_sBurst_bounds h
  have hw_le : (wEff : ℝ) ≤ (N : ℝ) / (β : ℝ) ^ dParam (L + 1) a b := by
    rw [le_div_iff₀ (by positivity)]
    have hnat : β * β ^ dParam (L + 1) a b ≤ N := by
      rw [← pow_succ']; exact pow_le_N_of_le_eStep h (by unfold eStep; omega)
    have hR : (β : ℝ) * (β : ℝ) ^ dParam (L + 1) a b ≤ (N : ℝ) := by exact_mod_cast hnat
    nlinarith [pow_nonneg hβpos.le (dParam (L + 1) a b)]
  have hBw : ((B + wEff : ℕ) : ℝ) ≤ 2 * (N : ℝ) / (β : ℝ) ^ dParam (L + 1) a b := by
    push_cast; rw [mul_div_assoc]; linarith
  have hd_ge : (a + 2 * rExp L a b + 1) + (rExp L a b + dIn L a b + 2) + 2 ≤
      dParam (L + 1) a b := by have := dParam_succ_ge_in L a b; omega
  have hpow_d : (β : ℝ) ^ (a + 2 * rExp L a b + 1) *
      (β : ℝ) ^ (rExp L a b + dIn L a b + 2) * (β : ℝ) ^ 2 ≤ (β : ℝ) ^ dParam (L + 1) a b := by
    rw [← pow_add, ← pow_add]; exact pow_le_pow_right₀ hβ1 hd_ge
  have hconst : (204800 : ℝ) ≤ (β : ℝ) ^ 2 := by
    have hnat : 204800 ≤ β ^ 2 := by have := h.hβ1; nlinarith
    exact_mod_cast hnat
  have hstep : 400 * (wEff : ℝ) * ((B + wEff : ℕ) : ℝ) / epsBurst L a b β ρ ≤
      (N : ℝ) / (16 * (β : ℝ) ^ (rExp L a b + dIn L a b + 2)) := by
    rw [div_le_div_iff₀ heps_pos (by positivity)]
    have h1 : 400 * (wEff : ℝ) * ((B + wEff : ℕ) : ℝ) ≤
        800 * (β : ℝ) * (N : ℝ) / (β : ℝ) ^ dParam (L + 1) a b := by
      have hm1 := mul_le_mul_of_nonneg_left hBw (show (0 : ℝ) ≤ 400 * (wEff : ℝ) by positivity)
      have hwb : 400 * (wEff : ℝ) * (2 * (N : ℝ) / (β : ℝ) ^ dParam (L + 1) a b) ≤
          400 * (β : ℝ) * (2 * (N : ℝ) / (β : ℝ) ^ dParam (L + 1) a b) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith [hm1, hwb, show 400 * (β : ℝ) * (2 * (N : ℝ) / (β : ℝ) ^ dParam (L + 1) a b) =
        800 * (β : ℝ) * (N : ℝ) / (β : ℝ) ^ dParam (L + 1) a b by ring]
    have h2 : 16 * (β : ℝ) ^ (a + 2 * rExp L a b) * epsBurst L a b β ρ ≥ 1 := by
      have := (div_le_iff₀ (show (0 : ℝ) < 16 * (β : ℝ) ^ (a + 2 * rExp L a b) by positivity)).mp heps_ge
      linarith
    have hnum : 400 * (wEff : ℝ) * ((B + wEff : ℕ) : ℝ) *
        (16 * (β : ℝ) ^ (rExp L a b + dIn L a b + 2)) *
        (16 * (β : ℝ) ^ (a + 2 * rExp L a b)) ≤ (N : ℝ) := by
      have hm := mul_le_mul_of_nonneg_right h1
        (show (0 : ℝ) ≤ 16 * (β : ℝ) ^ (rExp L a b + dIn L a b + 2) *
          (16 * (β : ℝ) ^ (a + 2 * rExp L a b)) by positivity)
      rw [mul_assoc]; refine le_trans hm ?_
      rw [show 800 * (β : ℝ) * (N : ℝ) / (β : ℝ) ^ dParam (L + 1) a b *
          (16 * (β : ℝ) ^ (rExp L a b + dIn L a b + 2) *
            (16 * (β : ℝ) ^ (a + 2 * rExp L a b))) =
          (N : ℝ) * (204800 * (β : ℝ) ^ (a + 2 * rExp L a b + 1) *
            (β : ℝ) ^ (rExp L a b + dIn L a b + 2)) / (β : ℝ) ^ dParam (L + 1) a b by
          rw [pow_succ]; ring, div_le_iff₀ (by positivity)]
      have hmid : 204800 * (β : ℝ) ^ (a + 2 * rExp L a b + 1) *
          (β : ℝ) ^ (rExp L a b + dIn L a b + 2) ≤ (β : ℝ) ^ dParam (L + 1) a b := by
        calc 204800 * (β : ℝ) ^ (a + 2 * rExp L a b + 1) * (β : ℝ) ^ (rExp L a b + dIn L a b + 2)
            ≤ (β : ℝ) ^ 2 * (β : ℝ) ^ (a + 2 * rExp L a b + 1) * (β : ℝ) ^ (rExp L a b + dIn L a b + 2) := by gcongr
          _ = (β : ℝ) ^ (a + 2 * rExp L a b + 1) * (β : ℝ) ^ (rExp L a b + dIn L a b + 2) * (β : ℝ) ^ 2 := by ring
          _ ≤ (β : ℝ) ^ dParam (L + 1) a b := hpow_d
      exact mul_le_mul_of_nonneg_left hmid (Nat.cast_nonneg N)
    have hcancel : (400 * (wEff : ℝ) * ((B + wEff : ℕ) : ℝ) *
        (16 * (β : ℝ) ^ (rExp L a b + dIn L a b + 2))) * (16 * (β : ℝ) ^ (a + 2 * rExp L a b)) ≤
        (N : ℝ) * epsBurst L a b β ρ * (16 * (β : ℝ) ^ (a + 2 * rExp L a b)) := by
      refine le_trans (by linarith : _ ≤ (N : ℝ) * 1) ?_
      rw [show (N : ℝ) * epsBurst L a b β ρ * (16 * (β : ℝ) ^ (a + 2 * rExp L a b)) =
          (N : ℝ) * (16 * (β : ℝ) ^ (a + 2 * rExp L a b) * epsBurst L a b β ρ) by ring]
      exact mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg N)
    exact le_of_mul_le_mul_right hcancel (by positivity)
  exact le_trans hstep hs_lo

theorem dec_lemma81_uTarget_hyp (h : DecStepHyp N u bCell wEff C L kC T' a b c lam β Λ₀)
    {B : ℕ} {ρ uCard : ℝ}
    (hB : (B : ℝ) ≤ (N : ℝ) / (β : ℝ) ^ dParam (L + 1) a b)
    (hρ_lo : (β : ℝ)⁻¹ ^ a ≤ ρ)
    (huCard : (2 : ℝ) ^ u / ((C : ℝ) ^ kC * (β : ℝ) ^ c) ≤ uCard) :
    2 * ((B + wEff : ℕ) : ℝ) ≤
      epsBurst L a b β ρ *
        (epsBurst L a b β ρ * (sBurst N L a b β : ℝ) /
          (128 * ((C * N : ℕ) : ℝ) * (wEff : ℝ)) * uCard) / (512 * (wEff : ℝ)) := by
  have hβpos : (0 : ℝ) < (β : ℝ) := by have := h.hβ1; positivity
  have hβ1 : (1 : ℝ) ≤ (β : ℝ) := by have := h.hβ1; exact_mod_cast (show 1 ≤ β by omega)
  have hw_pos : (0 : ℝ) < (wEff : ℝ) := by have := h.hw24; positivity
  have hC_pos : (0 : ℝ) < (C : ℝ) := by have := h.hC; positivity
  have hN_pos : (0 : ℝ) < (N : ℝ) := by have := h.hN; positivity
  have hwβ : (wEff : ℝ) ≤ (β : ℝ) := by exact_mod_cast h.hβwEff
  obtain ⟨heps_pos, _, heps_ge⟩ := dec_epsBurst_bounds h hρ_lo
  obtain ⟨_, hs_lo, _, _⟩ := dec_sBurst_bounds h
  have hLHS : 2 * ((B + wEff : ℕ) : ℝ) ≤ 4 * (N : ℝ) := by
    have hB_le_N : (B : ℝ) ≤ (N : ℝ) := le_trans hB (div_le_self hN_pos.le (one_le_pow₀ hβ1))
    have hw_le_N : (wEff : ℝ) ≤ (N : ℝ) := by
      have hβN : β ≤ N := by simpa using pow_le_N_of_le_eStep h (k := 1) (by unfold eStep; omega)
      exact_mod_cast le_trans h.hβwEff hβN
    push_cast; linarith
  have hden_eq :
      epsBurst L a b β ρ *
        (epsBurst L a b β ρ * (sBurst N L a b β : ℝ) /
          (128 * ((C * N : ℕ) : ℝ) * (wEff : ℝ)) * uCard) / (512 * (wEff : ℝ)) =
      (epsBurst L a b β ρ) ^ 2 * (sBurst N L a b β : ℝ) * uCard /
        (65536 * (C : ℝ) * (N : ℝ) * (wEff : ℝ) ^ 2) := by
    push_cast; field_simp; ring
  rw [hden_eq]; refine le_trans hLHS ?_; rw [le_div_iff₀ (by positivity)]
  have heps2 : 1 / (256 * (β : ℝ) ^ (2 * a + 4 * rExp L a b)) ≤ (epsBurst L a b β ρ) ^ 2 := by
    calc 1 / (256 * (β : ℝ) ^ (2 * a + 4 * rExp L a b))
        = (1 / (16 * (β : ℝ) ^ (a + 2 * rExp L a b))) ^ 2 := by
            rw [div_pow, one_pow, mul_pow, ← pow_mul']; ring_nf
      _ ≤ (epsBurst L a b β ρ) ^ 2 := pow_le_pow_left₀ (by positivity) heps_ge 2
  have hprod :
      (N : ℝ) * (2 : ℝ) ^ u /
        (4096 * (C : ℝ) ^ kC * (β : ℝ) ^ (2 * a + 5 * rExp L a b + dIn L a b + c + 2)) ≤
      (epsBurst L a b β ρ) ^ 2 * (sBurst N L a b β : ℝ) * uCard := by
    have h1 := mul_le_mul heps2 hs_lo (by positivity) (by positivity)
    have h2 := mul_le_mul h1 huCard (by positivity) (by positivity)
    refine le_trans ?_ h2; apply le_of_eq
    have hexp : 2 * a + 5 * rExp L a b + dIn L a b + c + 2 =
        (2 * a + 4 * rExp L a b) + (rExp L a b + dIn L a b + 2) + c := by omega
    rw [hexp, pow_add, pow_add]; ring
  refine le_trans ?_ hprod; rw [le_div_iff₀ (by positivity)]
  have hconstβ : (1073741824 : ℝ) ≤ (β : ℝ) ^ 2 := by
    have hnat : 1073741824 ≤ β ^ 2 := by have := h.hβ1; nlinarith
    exact_mod_cast hnat
  have h2u :
      (N : ℝ) * (C : ℝ) ^ (kC + 1) * (β : ℝ) ^ (2 * a + 5 * rExp L a b + dIn L a b + c + 6) ≤
        (2 : ℝ) ^ u := by
    exact_mod_cast mul_C_pow_le_two_pow_u_of_le_eStep h (by unfold eStep; omega)
  calc 4 * (N : ℝ) * (65536 * (C : ℝ) * (N : ℝ) * (wEff : ℝ) ^ 2) *
        (4096 * (C : ℝ) ^ kC * (β : ℝ) ^ (2 * a + 5 * rExp L a b + dIn L a b + c + 2))
      ≤ 4 * (N : ℝ) * (65536 * (C : ℝ) * (N : ℝ) * (β : ℝ) ^ 2) *
        (4096 * (C : ℝ) ^ kC * (β : ℝ) ^ (2 * a + 5 * rExp L a b + dIn L a b + c + 2)) := by
          have hw2 : (wEff : ℝ) ^ 2 ≤ (β : ℝ) ^ 2 := by nlinarith
          gcongr
    _ = (N : ℝ) * (1073741824 : ℝ) *
        ((N : ℝ) * (C : ℝ) ^ (kC + 1) * (β : ℝ) ^ (2 * a + 5 * rExp L a b + dIn L a b + c + 4)) := by
          rw [pow_succ (C : ℝ) kC,
            show 2 * a + 5 * rExp L a b + dIn L a b + c + 4 =
              (2 * a + 5 * rExp L a b + dIn L a b + c + 2) + 2 by omega, pow_add]; ring
    _ ≤ (N : ℝ) * (β : ℝ) ^ 2 *
        ((N : ℝ) * (C : ℝ) ^ (kC + 1) * (β : ℝ) ^ (2 * a + 5 * rExp L a b + dIn L a b + c + 4)) := by gcongr
    _ = (N : ℝ) * ((N : ℝ) * (C : ℝ) ^ (kC + 1) *
          (β : ℝ) ^ (2 * a + 5 * rExp L a b + dIn L a b + c + 6)) := by
          rw [show 2 * a + 5 * rExp L a b + dIn L a b + c + 6 =
              (2 * a + 5 * rExp L a b + dIn L a b + c + 4) + 2 by omega, pow_add]; ring
    _ ≤ (N : ℝ) * (2 : ℝ) ^ u := mul_le_mul_of_nonneg_left h2u hN_pos.le

theorem dec_lemma82_hyps (h : DecStepHyp N u bCell wEff C L kC T' a b c lam β Λ₀) {B : ℕ} {ρ : ℝ}
    (hB : (B : ℝ) ≤ (N : ℝ) / (β : ℝ) ^ dParam (L + 1) a b)
    (hρ_lo : (β : ℝ)⁻¹ ^ a ≤ ρ) :
    C * N ≤ 2 ^ wEff ∧
    B ≤ 2 ^ wEff ∧
    rL L a b β + 1 ≤ 2 ^ wEff ∧
    T' * N ≤ 2 ^ wEff ∧
    dMax N L T' a b β + 1 ≤ 2 ^ wEff ∧
    p1 L a b β ρ ≤ 1 / 8 ∧
    1 ≤ rL L a b β ∧
    1 ≤ T' * N ∧
    1 ≤ dMax N L T' a b β := by
  have hβpos : 0 < β := by have := h.hβ1; omega
  have hβ1 : (1 : ℝ) ≤ (β : ℝ) := by have := h.hβ1; exact_mod_cast (show 1 ≤ β by omega)
  have hρ_pos : 0 < ρ := lt_of_lt_of_le (by positivity) hρ_lo
  have hr1 : 1 ≤ rL L a b β := dec_rL_pos h
  obtain ⟨hn1, _, _, _, hnN⟩ := dec_nStage_bounds h
  have hTN1 : 1 ≤ T' * N := Nat.mul_pos (by have := h.hT'; omega) (by have := h.hN; omega)
  have hdMax1 : 1 ≤ dMax N L T' a b β := by
    unfold dMax
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by have := h.hT'; omega)) hr1) hn1
  have hsq : (C * N + 1) ^ 2 ≤ 2 ^ wEff := dec_sq_CN_succ_le_two_pow_wEff h
  have hN_le_CN : N ≤ C * N := Nat.le_mul_of_pos_left N (by have := h.hC; omega)
  have hCN_le : C * N ≤ 2 ^ wEff := le_trans (by nlinarith) hsq
  have hN_le_2w : N ≤ 2 ^ wEff := le_trans hN_le_CN hCN_le
  have hB_le : B ≤ 2 ^ wEff := by
    have hBN : B ≤ N := by exact_mod_cast le_trans hB (div_le_self (Nat.cast_nonneg N) (one_le_pow₀ hβ1))
    exact le_trans hBN hN_le_2w
  have hr_le : rL L a b β + 1 ≤ 2 ^ wEff := by
    have hr1_le : rL L a b β + 1 ≤ β ^ (rExp L a b + 1) := by
      have : rL L a b β + 1 ≤ 2 * β ^ rExp L a b := by unfold rL at hr1 ⊢; omega
      calc rL L a b β + 1 ≤ 2 * β ^ rExp L a b := this
        _ ≤ β * β ^ rExp L a b := Nat.mul_le_mul_right _ (by have := h.hβ1; omega)
        _ = β ^ (rExp L a b + 1) := by rw [← pow_succ']
    exact le_trans hr1_le (le_trans (pow_le_N_of_le_eStep h (by unfold eStep; omega)) hN_le_2w)
  have hTN_le : T' * N ≤ 2 ^ wEff := by
    have hTβ : T' ≤ β := by have := dec_hβT_base h; omega
    have hβN : β ≤ N := by simpa using pow_le_N_of_le_eStep h (k := 1) (by unfold eStep; omega)
    calc T' * N ≤ N * N := Nat.mul_le_mul_right N (le_trans hTβ hβN)
      _ ≤ (C * N) * (C * N) := Nat.mul_le_mul hN_le_CN hN_le_CN
      _ ≤ (C * N + 1) ^ 2 := by nlinarith
      _ ≤ 2 ^ wEff := hsq
  have hdMax_le : dMax N L T' a b β + 1 ≤ 2 ^ wEff := by
    have h21T : 21 * T' ≤ β := by
      have := dec_hβT_in h; have h21 : 1 ≤ 21 ^ L := Nat.one_le_pow _ _ (by omega); nlinarith
    have hd_le : dMax N L T' a b β ≤ 20 * T' * β ^ rExp L a b * N := by
      unfold dMax rL; exact Nat.mul_le_mul_left _ hnN
    have h1 : 1 ≤ T' * β ^ rExp L a b * N :=
      Nat.mul_pos (Nat.mul_pos (by have := h.hT'; omega) hr1) (by have := h.hN; omega)
    have hβr1 : β ^ (rExp L a b + 1) ≤ N := pow_le_N_of_le_eStep h (by unfold eStep; omega)
    calc dMax N L T' a b β + 1
        ≤ 20 * T' * β ^ rExp L a b * N + T' * β ^ rExp L a b * N := Nat.add_le_add hd_le h1
      _ = 21 * T' * β ^ rExp L a b * N := by ring
      _ ≤ β * β ^ rExp L a b * N := Nat.mul_le_mul_right N (Nat.mul_le_mul_right _ h21T)
      _ = β ^ (rExp L a b + 1) * N := by rw [← pow_succ']
      _ ≤ N * N := Nat.mul_le_mul_right N hβr1
      _ ≤ (C * N) * (C * N) := Nat.mul_le_mul hN_le_CN hN_le_CN
      _ ≤ (C * N + 1) ^ 2 := by nlinarith
      _ ≤ 2 ^ wEff := hsq
  have hp1_hi : p1 L a b β ρ ≤ 1 / 8 := by
    unfold p1; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have hrexp : rExp L a b = a + (dOut L a b + 3) := by unfold rExp; omega
    have hβ3 : (80 : ℝ) ≤ (β : ℝ) ^ (dOut L a b + 3) := by
      have hnat : 80 ≤ β ^ (dOut L a b + 3) :=
        le_trans (by have := h.hβ1; omega : 80 ≤ β)
          (by simpa [pow_one] using Nat.pow_le_pow_right hβpos (by omega : 1 ≤ dOut L a b + 3))
      exact_mod_cast hnat
    have hprod : (β : ℝ) ^ (dOut L a b + 3) ≤ ρ * ((rL L a b β + 1 : ℕ) : ℝ) := by
      have hr : (β : ℝ) ^ rExp L a b ≤ ((rL L a b β + 1 : ℕ) : ℝ) := by
        have : β ^ rExp L a b ≤ rL L a b β + 1 := by unfold rL; omega
        exact_mod_cast this
      calc (β : ℝ) ^ (dOut L a b + 3)
          = (β : ℝ)⁻¹ ^ a * (β : ℝ) ^ rExp L a b := by
              rw [hrexp, inv_pow]; conv_rhs => rw [pow_add]; rw [inv_mul_cancel_left₀ (by positivity)]
        _ ≤ ρ * ((rL L a b β + 1 : ℕ) : ℝ) := mul_le_mul hρ_lo hr (by positivity) hρ_pos.le
    linarith
  exact ⟨hCN_le, hB_le, hr_le, hTN_le, hdMax_le, hp1_hi, hr1, hTN1, hdMax1⟩

theorem dec_sOut_params (h : DecStepHyp N u bCell wEff C L kC T' a b c lam β Λ₀) {ρ Λ : ℝ} {B : ℕ}
    (hρ_lo : (β : ℝ)⁻¹ ^ a ≤ ρ)
    (hΛ : Λ ≤ Λ₀ * (β : ℝ) ^ lam)
    (hB : (B : ℝ) ≤ (N : ℝ) / (β : ℝ) ^ dParam (L + 1) a b) :
    (β : ℝ)⁻¹ ^ (a + 1) ≤ ρ / 3 ∧
    ((rL L a b β + 1 : ℕ) : ℝ) * Λ ≤ Λ₀ * (β : ℝ) ^ lamOut L a b lam ∧
    (bOut N wEff L T' a b β ρ B : ℝ) ≤ (N : ℝ) / (β : ℝ) ^ dOut L a b := by
  have hβpos : 0 < β := by have := h.hβ1; omega
  have hβR : (0 : ℝ) < (β : ℝ) := by exact_mod_cast hβpos
  have hβ1 : (1 : ℝ) ≤ (β : ℝ) := by have := h.hβ1; exact_mod_cast (show 1 ≤ β by omega)
  have hρ_pos : 0 < ρ := lt_of_lt_of_le (by positivity) hρ_lo
  have hr1 : 1 ≤ rL L a b β := dec_rL_pos h
  have hwβ : (wEff : ℝ) ≤ (β : ℝ) := by exact_mod_cast h.hβwEff
  have hρ_out : (β : ℝ)⁻¹ ^ (a + 1) ≤ ρ / 3 := by
    rw [le_div_iff₀ (by norm_num), pow_succ]
    have h3 : (3 : ℝ) * (β : ℝ)⁻¹ ≤ 1 := by
      rw [mul_inv_le_iff₀ hβR, one_mul]; have := h.hβ1; exact_mod_cast (show 3 ≤ β by omega)
    calc (β : ℝ)⁻¹ ^ a * (β : ℝ)⁻¹ * 3 = (β : ℝ)⁻¹ ^ a * (3 * (β : ℝ)⁻¹) := by ring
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
    calc ((rL L a b β + 1 : ℕ) : ℝ) * Λ ≤ ((rL L a b β + 1 : ℕ) : ℝ) * (Λ₀ * (β : ℝ) ^ lam) :=
          mul_le_mul_of_nonneg_left hΛ (Nat.cast_nonneg _)
      _ ≤ (β : ℝ) ^ (rExp L a b + 1) * (Λ₀ * (β : ℝ) ^ lam) :=
          mul_le_mul_of_nonneg_right hr_le (by positivity)
      _ = Λ₀ * (β : ℝ) ^ lamOut L a b lam := by
          unfold lamOut; rw [show lam + rExp L a b + 1 = (rExp L a b + 1) + lam by omega, pow_add]; ring
  have hbOut_le : (bOut N wEff L T' a b β ρ B : ℝ) ≤ (N : ℝ) / (β : ℝ) ^ dOut L a b := by
    unfold bOut
    set X := 8 * p1 L a b β ρ * ((T' * N : ℕ) : ℝ) * (wEff : ℝ) +
        ((rL L a b β + 1 : ℕ) : ℝ) * (B : ℝ) +
        3 * (dMax N L T' a b β : ℝ) * (wEff : ℝ) + 5 * (wEff : ℝ)
    have hX0 : 0 ≤ X := by have : 0 ≤ p1 L a b β ρ := by unfold p1; positivity
                           positivity
    have hceil : (Nat.ceil X : ℝ) ≤ X + 1 := le_of_lt (Nat.ceil_lt_add_one hX0)
    have ht1 : 8 * p1 L a b β ρ * ((T' * N : ℕ) : ℝ) * (wEff : ℝ) ≤
        (1 / 4 : ℝ) * ((N : ℝ) / (β : ℝ) ^ dOut L a b) := by
      unfold p1
      have hrexp : rExp L a b = a + (dOut L a b + 3) := by unfold rExp; omega
      have hden_ge : (β : ℝ) ^ (dOut L a b + 3) ≤ ρ * ((rL L a b β + 1 : ℕ) : ℝ) := by
        have hr : (β : ℝ) ^ rExp L a b ≤ ((rL L a b β + 1 : ℕ) : ℝ) := by
          have : β ^ rExp L a b ≤ rL L a b β + 1 := by unfold rL; omega
          exact_mod_cast this
        calc (β : ℝ) ^ (dOut L a b + 3)
            = (β : ℝ)⁻¹ ^ a * (β : ℝ) ^ rExp L a b := by
                rw [hrexp, inv_pow]; conv_rhs => rw [pow_add]; rw [inv_mul_cancel_left₀ (by positivity)]
          _ ≤ ρ * ((rL L a b β + 1 : ℕ) : ℝ) := mul_le_mul hρ_lo hr (by positivity) hρ_pos.le
      have h320T : (320 : ℝ) * (T' : ℝ) ≤ (β : ℝ) ^ 2 := by
        have hnat : 320 * T' ≤ β ^ 2 := by have := dec_hβT_base h; have := h.hβ1; nlinarith
        exact_mod_cast hnat
      rw [show 8 * (10 / (ρ * ((rL L a b β + 1 : ℕ) : ℝ))) * ((T' * N : ℕ) : ℝ) * (wEff : ℝ) =
          80 * (T' : ℝ) * (N : ℝ) * (wEff : ℝ) / (ρ * ((rL L a b β + 1 : ℕ) : ℝ)) by push_cast; ring,
        show (1 / 4 : ℝ) * ((N : ℝ) / (β : ℝ) ^ dOut L a b) =
          (N : ℝ) / (4 * (β : ℝ) ^ dOut L a b) by ring,
        div_le_div_iff₀ (by positivity) (by positivity)]
      calc 80 * (T' : ℝ) * (N : ℝ) * (wEff : ℝ) * (4 * (β : ℝ) ^ dOut L a b)
          ≤ 80 * (T' : ℝ) * (N : ℝ) * (β : ℝ) * (4 * (β : ℝ) ^ dOut L a b) := by gcongr
        _ = (N : ℝ) * (320 * (T' : ℝ)) * (β : ℝ) ^ (dOut L a b + 1) := by rw [pow_succ]; ring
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
      have hd_ge := dParam_succ_ge_out L a b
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
              _ = (N : ℝ) * (β : ℝ) ^ (dOut L a b + rExp L a b + 2) := by rw [pow_add]; ring
              _ ≤ (N : ℝ) * (β : ℝ) ^ dParam (L + 1) a b :=
                  mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hβ1 hd_ge) (Nat.cast_nonneg N)
        _ = (1 / 4 : ℝ) * ((N : ℝ) / (β : ℝ) ^ dOut L a b) := by ring
    have ht3 : 3 * (dMax N L T' a b β : ℝ) * (wEff : ℝ) ≤
        (1 / 4 : ℝ) * ((N : ℝ) / (β : ℝ) ^ dOut L a b) := by
      obtain ⟨_, _, _, hn_mul, _⟩ := dec_nStage_bounds h
      have hnR : (nStage N L a b β : ℝ) * (β : ℝ) ^ bIn L a b ≤ (N : ℝ) := by exact_mod_cast hn_mul
      have hb_ge := bIn_ge_dOut L a b
      have h240T : (240 : ℝ) * (T' : ℝ) ≤ (β : ℝ) ^ 2 := by
        have hnat : 240 * T' ≤ β ^ 2 := by have := dec_hβT_base h; have := h.hβ1; nlinarith
        exact_mod_cast hnat
      rw [show (1 / 4 : ℝ) * ((N : ℝ) / (β : ℝ) ^ dOut L a b) =
          (N : ℝ) / (4 * (β : ℝ) ^ dOut L a b) by ring, le_div_iff₀ (by positivity)]
      have hd_eq : (dMax N L T' a b β : ℝ) =
          20 * (T' : ℝ) * (β : ℝ) ^ rExp L a b * (nStage N L a b β : ℝ) := by
        unfold dMax rL; push_cast; ring
      rw [hd_eq]
      calc 3 * (20 * (T' : ℝ) * (β : ℝ) ^ rExp L a b * (nStage N L a b β : ℝ)) * (wEff : ℝ) *
            (4 * (β : ℝ) ^ dOut L a b)
          ≤ 3 * (20 * (T' : ℝ) * (β : ℝ) ^ rExp L a b * (nStage N L a b β : ℝ)) * (β : ℝ) *
            (4 * (β : ℝ) ^ dOut L a b) := by gcongr
        _ = (nStage N L a b β : ℝ) *
            ((240 * (T' : ℝ)) * (β : ℝ) ^ (rExp L a b + dOut L a b + 1)) := by
              rw [pow_succ, pow_add]; ring
        _ ≤ (nStage N L a b β : ℝ) *
            ((β : ℝ) ^ 2 * (β : ℝ) ^ (rExp L a b + dOut L a b + 1)) := by gcongr
        _ = (nStage N L a b β : ℝ) * (β : ℝ) ^ (rExp L a b + dOut L a b + 3) := by
            rw [show rExp L a b + dOut L a b + 3 = (rExp L a b + dOut L a b + 1) + 2 by omega, pow_add]; ring
        _ ≤ (nStage N L a b β : ℝ) * (β : ℝ) ^ bIn L a b :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hβ1 hb_ge) (Nat.cast_nonneg _)
        _ ≤ (N : ℝ) := hnR
    have ht4 : 5 * (wEff : ℝ) + 1 ≤ (1 / 4 : ℝ) * ((N : ℝ) / (β : ℝ) ^ dOut L a b) := by
      rw [show (1 / 4 : ℝ) * ((N : ℝ) / (β : ℝ) ^ dOut L a b) =
          (N : ℝ) / (4 * (β : ℝ) ^ dOut L a b) by ring, le_div_iff₀ (by positivity)]
      have hnat : (5 * wEff + 1) * (4 * β ^ dOut L a b) ≤ N := by
        have h24 : (5 * wEff + 1) * 4 ≤ β ^ 2 := by have := h.hβwEff; have := h.hβ1; nlinarith
        calc (5 * wEff + 1) * (4 * β ^ dOut L a b) = ((5 * wEff + 1) * 4) * β ^ dOut L a b := by ring
          _ ≤ β ^ 2 * β ^ dOut L a b := Nat.mul_le_mul_right _ h24
          _ = β ^ (dOut L a b + 2) := by rw [pow_add]; ring
          _ ≤ N := pow_le_N_of_le_eStep h (by have := dParam_succ_ge_out L a b; unfold eStep; omega)
      exact_mod_cast hnat
    linarith
  exact ⟨hρ_out, hΛ_out, hbOut_le⟩

theorem dec_ops_budget_delete_free (h : DecStepHyp N u bCell wEff C L kC T' a b c lam β Λ₀) {N' : ℕ}
    (hN'_lo : (N : ℝ) / (β : ℝ) ^ b ≤ (N' : ℝ)) :
    nOut N' + (kOut L a b β + fMax N L a b β N' + 1) * (2 * rL L a b β * nStage N L a b β) < N' := by
  have hβpos : 0 < β := by have := h.hβ1; omega
  have hN_le : N ≤ N' * β ^ b := by
    have hR : (N : ℝ) ≤ (N' : ℝ) * (β : ℝ) ^ b := (div_le_iff₀ (by positivity)).mp hN'_lo
    exact_mod_cast hR
  have hN'_pos : 0 < N' := by
    by_contra h0; have hN0 : N' = 0 := by omega
    rw [hN0, zero_mul] at hN_le; have := h.hN; omega
  have hnOut2 : 2 * nOut N' ≤ N' := by unfold nOut; omega
  have hf5 : 5 * (fMax N L a b β N' * (4 * rL L a b β * nStage N L a b β)) ≤ N' := by
    have hdiv : fMax N L a b β N' * (20 * rL L a b β * nStage N L a b β) ≤ N' :=
      Nat.div_mul_le_self N' _
    linarith
  obtain ⟨_, _, _, hn_mul, _⟩ := dec_nStage_bounds h
  have hk10 : 10 * ((kOut L a b β + 1) * (4 * rL L a b β * nStage N L a b β)) ≤ N' := by
    have hk1 : 1 ≤ kOut L a b β := Nat.one_le_pow _ _ hβpos
    have hk_le : kOut L a b β + 1 ≤ 2 * β ^ eOut L a b := by unfold kOut at hk1 ⊢; omega
    have hprod : (kOut L a b β + 1) * (4 * rL L a b β * nStage N L a b β) ≤
        8 * β ^ (rExp L a b + eOut L a b) * nStage N L a b β := by
      calc (kOut L a b β + 1) * (4 * rL L a b β * nStage N L a b β)
          ≤ (2 * β ^ eOut L a b) * (4 * β ^ rExp L a b * nStage N L a b β) :=
            Nat.mul_le_mul_right _ hk_le
        _ = 8 * β ^ (rExp L a b + eOut L a b) * nStage N L a b β := by rw [pow_add]; ring
    have hb_ge := bIn_ge_eOut L a b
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
    have hcancel := Nat.le_of_mul_le_mul_left hbig (pow_pos hβpos b)
    have h80 : 80 ≤ β ^ 3 := le_trans (by have := h.hβ1; omega : 80 ≤ β)
      (by simpa [pow_one] using Nat.pow_le_pow_right hβpos (by omega : 1 ≤ 3))
    have h80_mul := le_trans (Nat.mul_le_mul_right _ h80) hcancel
    omega
  have h4 : nOut N' + (kOut L a b β + fMax N L a b β N' + 1) * (4 * rL L a b β * nStage N L a b β) < N' := by
    have hsplit : (kOut L a b β + fMax N L a b β N' + 1) * (4 * rL L a b β * nStage N L a b β) =
        (kOut L a b β + 1) * (4 * rL L a b β * nStage N L a b β) +
          fMax N L a b β N' * (4 * rL L a b β * nStage N L a b β) := by ring
    omega
  have hle : (kOut L a b β + fMax N L a b β N' + 1) * (2 * rL L a b β * nStage N L a b β) ≤
      (kOut L a b β + fMax N L a b β N' + 1) * (4 * rL L a b β * nStage N L a b β) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
  omega

theorem dec_batches_budget_delete_free (h : DecStepHyp N u bCell wEff C L kC T' a b c lam β Λ₀)
    {N' : ℕ} (hN'_hi : N' ≤ N) :
    kOut L a b β + (kOut L a b β + fMax N L a b β N' + 1) *
      (2 * rL L a b β * β ^ eIn L a b) < β ^ eParam (L + 1) a b := by
  have hβpos : 0 < β := by have := h.hβ1; omega
  have hr1 : 1 ≤ rL L a b β := dec_rL_pos h
  obtain ⟨hn1, _, _, _, _⟩ := dec_nStage_bounds h
  have hN_le_2 : N ≤ 2 * β ^ bIn L a b * nStage N L a b β :=
    nat_le_two_mul_div (pow_pos hβpos _) (pow_le_N_of_le_eStep h (by unfold eStep; omega))
  have hf_le : fMax N L a b β N' + 1 ≤ β ^ bIn L a b := by
    have h1 : fMax N L a b β N' * (20 * rL L a b β * nStage N L a b β) ≤ N' :=
      Nat.div_mul_le_self N' _
    have h2 : nStage N L a b β * (20 * fMax N L a b β N') ≤
        nStage N L a b β * (2 * β ^ bIn L a b) := by
      have h20 : 20 * nStage N L a b β ≤ 20 * rL L a b β * nStage N L a b β := by nlinarith
      calc nStage N L a b β * (20 * fMax N L a b β N')
          = fMax N L a b β N' * (20 * nStage N L a b β) := by ring
        _ ≤ fMax N L a b β N' * (20 * rL L a b β * nStage N L a b β) := Nat.mul_le_mul_left _ h20
        _ ≤ N' := h1
        _ ≤ N := hN'_hi
        _ ≤ 2 * β ^ bIn L a b * nStage N L a b β := hN_le_2
        _ = nStage N L a b β * (2 * β ^ bIn L a b) := by ring
    have h3 : 20 * fMax N L a b β N' ≤ 2 * β ^ bIn L a b := Nat.le_of_mul_le_mul_left h2 (by omega)
    have h10 : 10 ≤ β ^ bIn L a b := le_trans (by have := h.hβ1; omega : 10 ≤ β)
      (by simpa [pow_one] using Nat.pow_le_pow_right hβpos (by have := bIn_ge_dOut L a b; omega : 1 ≤ bIn L a b))
    omega
  set M := max (eOut L a b) (bIn L a b)
  have hk_le : kOut L a b β ≤ β ^ M := Nat.pow_le_pow_right hβpos (le_max_left _ _)
  have hf_le' : fMax N L a b β N' + 1 ≤ β ^ M := le_trans hf_le (Nat.pow_le_pow_right hβpos (le_max_right _ _))
  have hsum_le : kOut L a b β + fMax N L a b β N' + 1 ≤ 2 * β ^ M := by omega
  have hfac_le : 2 * rL L a b β * β ^ eIn L a b ≤ 3 * β ^ (rExp L a b + eIn L a b) := by
    unfold rL; rw [pow_add]; nlinarith [Nat.one_le_pow (rExp L a b) β hβpos, Nat.one_le_pow (eIn L a b) β hβpos]
  have hpow_pos : 0 < β ^ (M + rExp L a b + eIn L a b) := pow_pos hβpos _
  have h7 : 7 < β ^ 2 := by have := h.hβ1; nlinarith
  calc kOut L a b β + (kOut L a b β + fMax N L a b β N' + 1) * (2 * rL L a b β * β ^ eIn L a b)
      ≤ β ^ M + (2 * β ^ M) * (3 * β ^ (rExp L a b + eIn L a b)) :=
        Nat.add_le_add hk_le (Nat.mul_le_mul hsum_le hfac_le)
    _ ≤ β ^ (M + rExp L a b + eIn L a b) + 6 * β ^ (M + rExp L a b + eIn L a b) := by
        have hM_le : β ^ M ≤ β ^ (M + rExp L a b + eIn L a b) := Nat.pow_le_pow_right hβpos (by omega)
        have hmul_eq : (2 * β ^ M) * (3 * β ^ (rExp L a b + eIn L a b)) =
            6 * β ^ (M + rExp L a b + eIn L a b) := by
          rw [show M + rExp L a b + eIn L a b = M + (rExp L a b + eIn L a b) by omega, pow_add]; ring
        omega
    _ = 7 * β ^ (M + rExp L a b + eIn L a b) := by ring
    _ < β ^ 2 * β ^ (M + rExp L a b + eIn L a b) := Nat.mul_lt_mul_of_pos_right h7 hpow_pos
    _ = β ^ eParam (L + 1) a b := by rw [eParam_succ, pow_add]; ring

theorem dec_rhoIn_mul_le (h : DecStepHyp N u bCell wEff C L kC T' a b c lam β Λ₀) {ρ uVal : ℝ}
    (hρ_lo : (β : ℝ)⁻¹ ^ a ≤ ρ) (hu : 0 ≤ uVal) :
    decRhoIn L a b β ρ * (2 * (rL L a b β : ℝ) * ((wEff + 1 : ℕ) : ℝ) * uVal) ≤
      epsBurst L a b β ρ / (128 * (wEff : ℝ)) * uVal := by
  have hβpos : (0 : ℝ) < (β : ℝ) := by have := h.hβ1; positivity
  have hw_pos : (0 : ℝ) < (wEff : ℝ) := by have := h.hw24; positivity
  have hr_pos : (0 : ℝ) < (rL L a b β : ℝ) := by have := dec_rL_pos h; positivity
  obtain ⟨heps_pos, _, _⟩ := dec_epsBurst_bounds h hρ_lo
  unfold decRhoIn
  have hsimp :
      epsBurst L a b β ρ / (512 * (rL L a b β : ℝ) * (β : ℝ) ^ 2) *
        (2 * (rL L a b β : ℝ) * ((wEff + 1 : ℕ) : ℝ) * uVal) =
      epsBurst L a b β ρ * (((wEff + 1 : ℕ) : ℝ) / (256 * (β : ℝ) ^ 2)) * uVal := by
    field_simp; ring
  rw [hsimp, show epsBurst L a b β ρ / (128 * (wEff : ℝ)) * uVal =
      epsBurst L a b β ρ * (1 / (128 * (wEff : ℝ))) * uVal by ring]
  apply mul_le_mul_of_nonneg_right _ hu
  apply mul_le_mul_of_nonneg_left _ heps_pos.le
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hnat : (wEff + 1) * (128 * wEff) ≤ 1 * (256 * β ^ 2) := by
    have hw1 : 1 ≤ wEff := by have := h.hw24; omega
    have hwβ := h.hβwEff
    nlinarith
  exact_mod_cast hnat

theorem dec_sIn_params (h : DecStepHyp N u bCell wEff C L kC T' a b c lam β Λ₀)
    {B : ℕ} {ρ uCard : ℝ}
    (hB : (B : ℝ) ≤ (N : ℝ) / (β : ℝ) ^ dParam (L + 1) a b)
    (hρ_lo : (β : ℝ)⁻¹ ^ a ≤ ρ)
    (huCard : (2 : ℝ) ^ u / ((C : ℝ) ^ kC * (β : ℝ) ^ c) ≤ uCard) :
    (β : ℝ)⁻¹ ^ aIn L a b ≤ decRhoIn L a b β ρ ∧
    (B : ℝ) + (rL L a b β : ℝ) * ((wEff + 1 : ℕ) : ℝ) * (sBurst N L a b β : ℝ) * (wEff : ℝ) ≤
      (N : ℝ) / (β : ℝ) ^ dIn L a b ∧
    (2 : ℝ) ^ u / ((C : ℝ) ^ (kC + 1) * (β : ℝ) ^ cIn L a b c) ≤
      (1 / 2 : ℝ) * decUTarget N wEff C L a b β ρ uCard ∧
    decRhoIn L a b β ρ *
      (2 * (rL L a b β : ℝ) * ((wEff + 1 : ℕ) : ℝ) * decUTarget N wEff C L a b β ρ uCard) ≤
      epsBurst L a b β ρ / (128 * (wEff : ℝ)) * decUTarget N wEff C L a b β ρ uCard := by
  have hβpos : 0 < β := by have := h.hβ1; omega
  have hβ1 : (1 : ℝ) ≤ (β : ℝ) := by have := h.hβ1; exact_mod_cast (show 1 ≤ β by omega)
  have hw_pos : (0 : ℝ) < (wEff : ℝ) := by have := h.hw24; positivity
  have hC_pos : (0 : ℝ) < (C : ℝ) := by have := h.hC; positivity
  have hN_pos : (0 : ℝ) < (N : ℝ) := by have := h.hN; positivity
  have hwβ : (wEff : ℝ) ≤ (β : ℝ) := by exact_mod_cast h.hβwEff
  obtain ⟨heps_pos, _, heps_ge⟩ := dec_epsBurst_bounds h hρ_lo
  obtain ⟨_, hs_lo, _, hs_mul⟩ := dec_sBurst_bounds h
  have h1 : (β : ℝ)⁻¹ ^ aIn L a b ≤ decRhoIn L a b β ρ := by
    have hr_pos : (0 : ℝ) < (rL L a b β : ℝ) := by have := dec_rL_pos h; positivity
    unfold decRhoIn
    rw [inv_pow, show ((β : ℝ) ^ aIn L a b)⁻¹ = 1 / (β : ℝ) ^ aIn L a b by ring,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have h8192 : (8192 : ℝ) ≤ (β : ℝ) ^ 2 := by
      have hnat : 8192 ≤ β ^ 2 := by have := h.hβ1; nlinarith
      exact_mod_cast hnat
    have hmul : 16 * (β : ℝ) ^ (a + 2 * rExp L a b) * epsBurst L a b β ρ ≥ 1 := by
      have := (div_le_iff₀ (show (0 : ℝ) < 16 * (β : ℝ) ^ (a + 2 * rExp L a b) by positivity)).mp heps_ge
      linarith
    have hr_eq : (rL L a b β : ℝ) = (β : ℝ) ^ rExp L a b := by unfold rL; push_cast; rfl
    have hden_le : 512 * (rL L a b β : ℝ) * (β : ℝ) ^ 2 *
        (16 * (β : ℝ) ^ (a + 2 * rExp L a b)) ≤ (β : ℝ) ^ aIn L a b := by
      rw [hr_eq]
      calc 512 * (β : ℝ) ^ rExp L a b * (β : ℝ) ^ 2 * (16 * (β : ℝ) ^ (a + 2 * rExp L a b))
          = 8192 * (β : ℝ) ^ (a + 3 * rExp L a b + 2) := by
              rw [show a + 3 * rExp L a b + 2 = rExp L a b + 2 + (a + 2 * rExp L a b) by omega,
                pow_add, pow_add]; ring
        _ ≤ (β : ℝ) ^ 2 * (β : ℝ) ^ (a + 3 * rExp L a b + 2) :=
            mul_le_mul_of_nonneg_right h8192 (by positivity)
        _ = (β : ℝ) ^ aIn L a b := by
            unfold aIn; rw [show a + 3 * rExp L a b + 4 = (a + 3 * rExp L a b + 2) + 2 by omega,
              pow_add]; ring
    have hcancel : (512 * (rL L a b β : ℝ) * (β : ℝ) ^ 2) *
        (16 * (β : ℝ) ^ (a + 2 * rExp L a b)) ≤
        (epsBurst L a b β ρ * (β : ℝ) ^ aIn L a b) * (16 * (β : ℝ) ^ (a + 2 * rExp L a b)) := by
      calc _ ≤ (β : ℝ) ^ aIn L a b * 1 := by linarith
        _ ≤ (β : ℝ) ^ aIn L a b * (16 * (β : ℝ) ^ (a + 2 * rExp L a b) * epsBurst L a b β ρ) :=
            mul_le_mul_of_nonneg_left hmul (by positivity)
        _ = _ := by ring
    linarith [le_of_mul_le_mul_right hcancel (by positivity)]
  have h2 : (B : ℝ) + (rL L a b β : ℝ) * ((wEff + 1 : ℕ) : ℝ) * (sBurst N L a b β : ℝ) * (wEff : ℝ) ≤
      (N : ℝ) / (β : ℝ) ^ dIn L a b := by
    have hB_half : (B : ℝ) ≤ (1 / 2 : ℝ) * ((N : ℝ) / (β : ℝ) ^ dIn L a b) := by
      refine le_trans hB ?_
      rw [show (1 / 2 : ℝ) * ((N : ℝ) / (β : ℝ) ^ dIn L a b) = (N : ℝ) / (2 * (β : ℝ) ^ dIn L a b) by ring]
      apply div_le_div_of_nonneg_left hN_pos.le (by positivity)
      have hd_ge : dIn L a b + 1 ≤ dParam (L + 1) a b := by have := dParam_succ_ge_in L a b; omega
      have h2β : (2 : ℝ) ≤ (β : ℝ) := by have := h.hβ1; exact_mod_cast (show 2 ≤ β by omega)
      calc 2 * (β : ℝ) ^ dIn L a b ≤ (β : ℝ) * (β : ℝ) ^ dIn L a b := by gcongr
        _ = (β : ℝ) ^ (dIn L a b + 1) := by rw [← pow_succ']
        _ ≤ (β : ℝ) ^ dParam (L + 1) a b := pow_le_pow_right₀ hβ1 hd_ge
    have hQ_half : (rL L a b β : ℝ) * ((wEff + 1 : ℕ) : ℝ) * (sBurst N L a b β : ℝ) * (wEff : ℝ) ≤
        (1 / 2 : ℝ) * ((N : ℝ) / (β : ℝ) ^ dIn L a b) := by
      have hsR : 8 * (rL L a b β : ℝ) * (β : ℝ) ^ (dIn L a b + 2) * (sBurst N L a b β : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast hs_mul
      have hww : ((wEff + 1 : ℕ) : ℝ) * (wEff : ℝ) ≤ 2 * (β : ℝ) ^ 2 := by
        have hnat : (wEff + 1) * wEff ≤ 2 * β ^ 2 := by
          have := h.hw24; have := h.hβwEff; nlinarith
        exact_mod_cast hnat
      rw [show (1 / 2 : ℝ) * ((N : ℝ) / (β : ℝ) ^ dIn L a b) = (N : ℝ) / (2 * (β : ℝ) ^ dIn L a b) by ring,
        le_div_iff₀ (by positivity)]
      calc (rL L a b β : ℝ) * ((wEff + 1 : ℕ) : ℝ) * (sBurst N L a b β : ℝ) * (wEff : ℝ) * (2 * (β : ℝ) ^ dIn L a b)
          = 2 * (rL L a b β : ℝ) * (sBurst N L a b β : ℝ) * (β : ℝ) ^ dIn L a b *
            (((wEff + 1 : ℕ) : ℝ) * (wEff : ℝ)) := by ring
        _ ≤ 2 * (rL L a b β : ℝ) * (sBurst N L a b β : ℝ) * (β : ℝ) ^ dIn L a b * (2 * (β : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left hww (by positivity)
        _ = 4 * (rL L a b β : ℝ) * (β : ℝ) ^ (dIn L a b + 2) * (sBurst N L a b β : ℝ) := by rw [pow_add]; ring
        _ ≤ 8 * (rL L a b β : ℝ) * (β : ℝ) ^ (dIn L a b + 2) * (sBurst N L a b β : ℝ) := by
            nlinarith [show (0 : ℝ) ≤ (rL L a b β : ℝ) * (β : ℝ) ^ (dIn L a b + 2) *
              (sBurst N L a b β : ℝ) by positivity]
        _ ≤ (N : ℝ) := hsR
    linarith
  have h3 : (2 : ℝ) ^ u / ((C : ℝ) ^ (kC + 1) * (β : ℝ) ^ cIn L a b c) ≤
      (1 / 2 : ℝ) * decUTarget N wEff C L a b β ρ uCard := by
    unfold decUTarget
    rw [show (1 / 2 : ℝ) * (epsBurst L a b β ρ * (sBurst N L a b β : ℝ) /
          (128 * ((C * N : ℕ) : ℝ) * (wEff : ℝ)) * uCard) =
        epsBurst L a b β ρ * (sBurst N L a b β : ℝ) * uCard /
          (256 * (C : ℝ) * (N : ℝ) * (wEff : ℝ)) by push_cast; ring]
    have hprod :
        (N : ℝ) * (2 : ℝ) ^ u /
          (256 * (C : ℝ) ^ kC * (β : ℝ) ^ (a + 3 * rExp L a b + dIn L a b + c + 2)) ≤
        epsBurst L a b β ρ * (sBurst N L a b β : ℝ) * uCard := by
      have hm1 := mul_le_mul heps_ge hs_lo (by positivity) (by positivity)
      have hm2 := mul_le_mul hm1 huCard (by positivity) (by positivity)
      refine le_trans ?_ hm2; apply le_of_eq
      have hexp : a + 3 * rExp L a b + dIn L a b + c + 2 =
          (a + 2 * rExp L a b) + (rExp L a b + dIn L a b + 2) + c := by omega
      rw [hexp, pow_add, pow_add]; ring
    refine le_trans ?_ (div_le_div_of_nonneg_right hprod
      (show (0 : ℝ) ≤ 256 * (C : ℝ) * (N : ℝ) * (wEff : ℝ) by positivity))
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have h65536 : (65536 : ℝ) ≤ (β : ℝ) := by
      have hnat : 65536 ≤ β := by have := h.hβ1; omega
      exact_mod_cast hnat
    calc (2 : ℝ) ^ u * (256 * (C : ℝ) ^ kC * (β : ℝ) ^ (a + 3 * rExp L a b + dIn L a b + c + 2) *
          (256 * (C : ℝ) * (N : ℝ) * (wEff : ℝ)))
        ≤ (2 : ℝ) ^ u * (256 * (C : ℝ) ^ kC * (β : ℝ) ^ (a + 3 * rExp L a b + dIn L a b + c + 2) *
          (256 * (C : ℝ) * (N : ℝ) * (β : ℝ))) := by gcongr
      _ = (N : ℝ) * (2 : ℝ) ^ u * (C : ℝ) ^ (kC + 1) *
          ((65536 : ℝ) * (β : ℝ) ^ (a + 3 * rExp L a b + dIn L a b + c + 3)) := by
            rw [pow_succ (C : ℝ) kC, pow_succ (β : ℝ)]; ring
      _ ≤ (N : ℝ) * (2 : ℝ) ^ u * (C : ℝ) ^ (kC + 1) *
          ((β : ℝ) * (β : ℝ) ^ (a + 3 * rExp L a b + dIn L a b + c + 3)) := by gcongr
      _ = (N : ℝ) * (2 : ℝ) ^ u * ((C : ℝ) ^ (kC + 1) * (β : ℝ) ^ cIn L a b c) := by
            unfold cIn; rw [← pow_succ']; ring
  have huTarget_nonneg : 0 ≤ decUTarget N wEff C L a b β ρ uCard := by
    have : 0 ≤ (2 : ℝ) ^ u / ((C : ℝ) ^ (kC + 1) * (β : ℝ) ^ cIn L a b c) := by positivity
    linarith
  exact ⟨h1, h2, h3, dec_rhoIn_mul_le h hρ_lo huTarget_nonneg⟩

end StepInequalities

end CellProbeMembership.Decoupled
