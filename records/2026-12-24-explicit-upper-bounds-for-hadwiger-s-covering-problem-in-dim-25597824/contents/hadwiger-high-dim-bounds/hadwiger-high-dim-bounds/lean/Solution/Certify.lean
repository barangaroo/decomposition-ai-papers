import Solution.Basic
import Solution.Theorem1
import Solution.Theorem2
import Solution.Theorem3

open Set MeasureTheory

namespace HadwigerHighDim

namespace Certify

/-!
# Pure-Kernel Finite-Dimension Certification (Zero Compiler Trust, Zero Floats)

All numerical bounds for:
- Theorem 1 (`n = 5..8`: `240, 726, 2184, 6558`),
- Theorem 2 (`n = 9..15, 20`: `15762, 36632, 83756, 188998, 421880, 933202, 2048398, 95933710`),
- Theorem 3 (`d = 5..15, 20`: `614, 1570, 3849, 9156, 21302, 48714, 109892, 245151, 541853,
  1188317, 2588662, 117919709`)
are certified purely inside Lean 4's kernel using structural-fuel GMP `Nat` fixed-point arithmetic
(`rfl` on `Bool` checkers) paired with exact real-analytic soundness proofs.
-/

/-! ### Computable Fixed-Point `Nat` Primitives -/

/-- Fixed-point certification scale `S = 10^60` (literal for zero-overhead kernel reduction). -/
def SCALE : Nat :=
  1000000000000000000000000000000000000000000000000000000000000

/-- Upper bound `2^30 = 1,073,741,824` on exponents handled by `fuel = 30`. -/
def MAX_EXP : Nat := 1073741824

/-- Exact integer ceiling `⌈a / b⌉` for `a ≥ 0, b > 0`. -/
def ceilDiv (a b : Nat) : Nat := (a + b - 1) / b

/-- Upward-rounded fixed-point multiplication at scale `S`. -/
def mulHi (x y S : Nat) : Nat := ceilDiv (x * y) S

/-- Structural-fuel binary exponentiation at fixed-point scale `S` (upward rounded). -/
def powHiLoop : Nat → Nat → Nat → Nat → Nat → Nat
  | 0, res, _, _, _ => res
  | fuel + 1, res, base, e, S =>
    if e == 0 then res
    else
      let res' := if e % 2 == 1 then mulHi res base S else res
      powHiLoop fuel res' (mulHi base base S) (e / 2) S

/-- Sound upward-rounded fixed-point power: `(num / den)^exp ≤ powHi num den exp S / S`. -/
def powHi (num den exp S : Nat) : Nat :=
  powHiLoop 30 S (ceilDiv (num * S) den) exp S

/-- Pure-kernel `Bool` certificate checker for Theorem 3 (General Asymmetric). -/
def thm3CertCheck (d pg D M B : Nat) : Bool :=
  decide (3 ≤ d) && decide (0 < B) && decide (0 < pg) && decide (2 * pg < D) &&
  decide (M < MAX_EXP) &&
  let qDen := (2 * D) ^ d
  let pNum := (D - pg) ^ d
  decide (pNum < qDen) &&
  let u := powHi (qDen - pNum) qDen M SCALE
  let lhs := M * pg ^ d * SCALE + 2 ^ d * ((D + pg) ^ d - (D - pg) ^ d) * u
  let rhs := (B + 1) * pg ^ d * SCALE
  decide (lhs < rhs)

/-- Single subinterval upper bound for Piece 2 of Theorem 2, scaled by `S`. -/
def thm2SubintervalHi (n pR D Mp L S rstarNum spanNum uStart uDen uDenN Q denBase j : Nat) :
    Option Nat :=
  let mNum := rstarNum * (2 * L) + (2 * j + 1) * spanNum
  let uNum := uStart - (2 * j + 1) * spanNum
  let uNm1 := uNum ^ (n - 1)
  let uN := uNm1 * uNum
  if decide (0 < mNum) && decide (0 < uNum) && decide (2 * uN < uDenN) then
    let qNum := uDenN - 2 * uN
    let x1Hi := ceilDiv ((n - 1) * spanNum * S) mNum
    let x2Hi := ceilDiv (Mp * n * D * uNm1 * uDen * spanNum * S) (pR * qNum * Q)
    let xHi := x1Hi + x2Hi
    if decide (0 < xHi) && decide (xHi < S) then
      let x2 := mulHi xHi xHi S
      let x4 := mulHi x2 x2 S
      let x6 := mulHi x4 x2 S
      if decide (x2 < 72 * S) then
        let t2 := ceilDiv x2 6
        let t4 := ceilDiv x4 120
        let t6 := ceilDiv (x6 * S) (70 * (72 * S - x2))
        let factorHi := S + t2 + t4 + t6
        let gHi := powHi qNum uDenN Mp S
        let termHi := ceilDiv (n * mNum ^ (n - 1) * spanNum * gHi * factorHi) denBase
        some termHi
      else none
    else none
  else none

/-- Binary divide-and-conquer sum of Piece 2 subinterval upper bounds `j ∈ [lo, lo + len)`,
scaled by `S`. Depth `9` covers up to `512` subintervals while keeping kernel WHNF recursion
depth at `O(log L) ≤ 40 ≪ 512`. -/
def thm2Piece2Tree (n pR D Mp L S rstarNum spanNum uStart uDen uDenN Q denBase : Nat) :
    Nat → Nat → Nat → Option Nat
  | 0, lo, len =>
    if len == 0 then some 0
    else if len == 1 then
      thm2SubintervalHi n pR D Mp L S rstarNum spanNum uStart uDen uDenN Q denBase lo
    else none
  | depth + 1, lo, len =>
    if len == 0 then some 0
    else if len == 1 then
      thm2SubintervalHi n pR D Mp L S rstarNum spanNum uStart uDen uDenN Q denBase lo
    else
      let half := len / 2
      match thm2Piece2Tree n pR D Mp L S rstarNum spanNum uStart uDen uDenN Q denBase depth lo half,
            thm2Piece2Tree n pR D Mp L S rstarNum spanNum uStart uDen uDenN Q denBase depth
              (lo + half) (len - half) with
      | some a, some b => some (a + b)
      | _, _ => none

/-- Pure-kernel `Bool` certificate checker for Theorem 2 (Symmetric-Pair Radial-Shell). -/
def thm2CertCheck (n pg pR D Mp L B : Nat) : Bool :=
  decide (3 ≤ n) && decide (0 < B) && decide (B % 2 = 0) &&
  decide (0 < pg) && decide (2 * pg < D) &&
  decide (2 * (D - pg) ≤ pR) && decide (pR < 2 * D) &&
  decide (0 < L) && decide (Mp < MAX_EXP) &&
  let aNum := D - pg
  let p1Num := 2 * aNum ^ n
  let p1Den := pR ^ n
  decide (p1Num < p1Den) &&
  let rstarNum := pR + pg - D
  let spanNum := 2 * D - pR
  let u1 := powHi (p1Den - p1Num) p1Den Mp SCALE
  let piece1Hi := ceilDiv ((rstarNum ^ n - aNum ^ n) * u1) (pg ^ n)
  let uStart := (2 * D - 2 * pg) * (2 * L)
  let uDen := 4 * pR * L
  let uDenN := uDen ^ n
  let Q := 2 * D * L
  let denBase := 2 ^ (n - 1) * L ^ n * pg ^ n * SCALE
  match thm2Piece2Tree n pR D Mp L SCALE rstarNum spanNum uStart uDen uDenN Q denBase 9 0 L with
  | none => false
  | some piece2Hi =>
    decide (2 * Mp * SCALE + piece1Hi + piece2Hi < (B + 2) * SCALE)

/-! ### Soundness Proofs for Fixed-Point Primitives -/

section Soundness

private lemma SCALE_pos : 0 < SCALE := by decide

private lemma MAX_EXP_eq : MAX_EXP = 2 ^ 30 := by decide

private lemma le_ceilDiv_mul {a b : Nat} (hb : 0 < b) : a ≤ ceilDiv a b * b := by
  dsimp only [ceilDiv]
  have hdiv := Nat.div_add_mod (a + b - 1) b
  have hmod := Nat.mod_lt (a + b - 1) hb
  have hcomm : b * ((a + b - 1) / b) = ((a + b - 1) / b) * b := Nat.mul_comm _ _
  omega

private lemma div_le_ceilDiv_real {a b : Nat} (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ (ceilDiv a b : ℝ) := by
  have hb_r : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [div_le_iff₀ hb_r]
  exact_mod_cast le_ceilDiv_mul hb

private lemma div_le_ceilDiv_scaled {a b S : Nat} (hb : 0 < b) (hS : 0 < S) :
    (a : ℝ) / (b : ℝ) ≤ (ceilDiv (a * S) b : ℝ) / (S : ℝ) := by
  have hb_r : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hS_r : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  rw [div_le_div_iff₀ hb_r hS_r]
  exact_mod_cast le_ceilDiv_mul hb

private lemma mulHi_sound {S x y : Nat} (hS : 0 < S) {r s : ℝ}
    (_hr0 : 0 ≤ r) (hs0 : 0 ≤ s) (hr : r ≤ (x : ℝ) / (S : ℝ)) (hs : s ≤ (y : ℝ) / (S : ℝ)) :
    r * s ≤ (mulHi x y S : ℝ) / (S : ℝ) := by
  have hS_r : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  dsimp only [mulHi]
  calc r * s ≤ ((x : ℝ) / (S : ℝ)) * ((y : ℝ) / (S : ℝ)) :=
        mul_le_mul hr hs hs0 (div_nonneg (Nat.cast_nonneg x) hS_r.le)
    _ = ((x * y : Nat) : ℝ) / (S : ℝ) / (S : ℝ) := by push_cast; ring
    _ ≤ (ceilDiv (x * y) S : ℝ) / (S : ℝ) :=
        div_le_div_of_nonneg_right (div_le_ceilDiv_real hS) hS_r.le

private lemma powHiLoop_sound : ∀ (fuel : Nat) {res base e S : Nat},
    0 < S → e < 2 ^ fuel → ∀ {r x : ℝ},
    0 ≤ r → 0 ≤ x → r ≤ (res : ℝ) / (S : ℝ) → x ≤ (base : ℝ) / (S : ℝ) →
    r * x ^ e ≤ (powHiLoop fuel res base e S : ℝ) / (S : ℝ)
  | 0, res, base, e, S, _, he, r, x, _, _, hr, _ => by
    have he0 : e = 0 := by simpa using he
    subst he0
    simpa [powHiLoop] using hr
  | fuel + 1, res, base, e, S, hS, he, r, x, hr0, hx0, hr, hx => by
    by_cases he0 : e = 0
    · subst he0
      simpa [powHiLoop] using hr
    · have hbeq : (e == 0) = false := beq_false_of_ne he0
      have hstep : powHiLoop (fuel + 1) res base e S =
          powHiLoop fuel (if e % 2 == 1 then mulHi res base S else res)
            (mulHi base base S) (e / 2) S := by
        simp [powHiLoop, hbeq]
      rw [hstep]
      have he' : e / 2 < 2 ^ fuel := by
        have hpow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega
      let res' := if e % 2 == 1 then mulHi res base S else res
      let r' := if e % 2 = 1 then r * x else r
      have hr'0 : 0 ≤ r' := by
        dsimp only [r']; split_ifs
        · exact mul_nonneg hr0 hx0
        · exact hr0
      have hr'_le : r' ≤ (res' : ℝ) / (S : ℝ) := by
        dsimp only [r', res']
        by_cases hodd : e % 2 = 1
        · simp only [hodd, ite_true, beq_self_eq_true]
          exact mulHi_sound hS hr0 hx0 hr hx
        · have hf : (e % 2 == 1) = false := beq_false_of_ne hodd
          simp only [hodd, ite_false, hf, Bool.false_eq_true]
          exact hr
      have hx2 : x ^ 2 ≤ (mulHi base base S : ℝ) / (S : ℝ) := by
        rw [sq]
        exact mulHi_sound hS hx0 hx0 hx hx
      have hih := powHiLoop_sound fuel hS he' hr'0 (sq_nonneg x) hr'_le hx2
      have hre : r * x ^ e = r' * (x ^ 2) ^ (e / 2) := by
        dsimp only [r']
        have hdivmod : e = 2 * (e / 2) + e % 2 := by omega
        have hmod : e % 2 = 0 ∨ e % 2 = 1 := by omega
        rcases hmod with h0 | h1
        · simp only [h0, zero_ne_one, ite_false]
          have heq : e = 2 * (e / 2) := by omega
          conv_lhs => rw [heq, pow_mul]
        · simp only [h1, ite_true]
          have heq : e = 2 * (e / 2) + 1 := by omega
          conv_lhs => rw [heq, pow_succ, pow_mul]
          ring
      rwa [hre]

private lemma powHi_sound {num den exp S : Nat} (hden : 0 < den) (hS : 0 < S)
    (hexp : exp < MAX_EXP) :
    ((num : ℝ) / (den : ℝ)) ^ exp ≤ (powHi num den exp S : ℝ) / (S : ℝ) := by
  have hS_r : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have h1 : (1 : ℝ) ≤ (S : ℝ) / (S : ℝ) := by rw [div_self hS_r.ne']
  have hbase : (num : ℝ) / (den : ℝ) ≤ (ceilDiv (num * S) den : ℝ) / (S : ℝ) :=
    div_le_ceilDiv_scaled hden hS
  have hloop := powHiLoop_sound 30 hS (MAX_EXP_eq ▸ hexp) zero_le_one (by positivity) h1 hbase
  simpa [powHi] using hloop

/-! ### Soundness of Theorem 3 Certifier -/

/-- Exact soundness of `thm3CertCheck`: a kernel-verified `true` result directly yields
Theorem 3's illumination and homothet covering bounds for EVERY convex body `K ⊂ ℝᵈ`. -/
theorem thm3CertCheck_sound {d pg D M B : Nat}
    {K : Set (Rn d)} (hK : IsConvexBody K)
    (hcheck : thm3CertCheck d pg D M B = true) :
    UnitIlluminates K B ∧ CoveredByHomothets K B := by
  unfold thm3CertCheck at hcheck
  simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hcheck
  rcases hcheck with ⟨hd, hB, hpg, h2pg, hM, hp_lt, hlhs⟩
  set γ : ℝ := (pg : ℝ) / (D : ℝ)
  have hD_pos : 0 < D := by omega
  have hD_r : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_pos
  have hpg_r : (0 : ℝ) < (pg : ℝ) := by exact_mod_cast hpg
  have hS_r : (0 : ℝ) < (SCALE : ℝ) := by exact_mod_cast SCALE_pos
  have hγ0 : 0 < γ := div_pos hpg_r hD_r
  have hγ1 : γ < 1 / 2 := by
    dsimp only [γ]
    rw [div_lt_div_iff₀ hD_r (by norm_num)]
    have : (2 * pg : ℝ) < (D : ℝ) := by exact_mod_cast h2pg
    linarith
  let qDen := (2 * D) ^ d
  let pNum := (D - pg) ^ d
  let u := powHi (qDen - pNum) qDen M SCALE
  have hqDen_pos : 0 < qDen := Nat.pow_pos (by omega)
  have hq_eq : 1 - ((1 - γ) / 2) ^ d = ((qDen - pNum : Nat) : ℝ) / (qDen : ℝ) := by
    have h1mg : (1 - γ) / 2 = ((D - pg : Nat) : ℝ) / ((2 * D : Nat) : ℝ) := by
      dsimp only [γ]
      rw [Nat.cast_sub (by omega : pg ≤ D)]
      push_cast
      field_simp [hD_r.ne']
    rw [h1mg, div_pow, Nat.cast_sub hp_lt.le]
    dsimp only [qDen, pNum]
    push_cast
    field_simp [(pow_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hD_r) d).ne']
  have hu_bound : (1 - ((1 - γ) / 2) ^ d) ^ M ≤ (u : ℝ) / (SCALE : ℝ) := by
    rw [hq_eq]
    exact powHi_sound hqDen_pos SCALE_pos hM
  have hA_eq : (2 / γ) ^ d * ((1 + γ) ^ d - (1 - γ) ^ d) =
      ((2 ^ d * ((D + pg) ^ d - (D - pg) ^ d) : Nat) : ℝ) / ((pg ^ d : Nat) : ℝ) := by
    have hle : (D - pg) ^ d ≤ (D + pg) ^ d := Nat.pow_le_pow_left (by omega) d
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hle, Nat.cast_pow, Nat.cast_pow,
      Nat.cast_add, Nat.cast_sub (by omega : pg ≤ D), Nat.cast_pow]
    dsimp only [γ]
    have h1pg : 1 + (pg : ℝ) / (D : ℝ) = ((D : ℝ) + (pg : ℝ)) / (D : ℝ) := by
      field_simp [hD_r.ne']
    have h1mg : 1 - (pg : ℝ) / (D : ℝ) = ((D : ℝ) - (pg : ℝ)) / (D : ℝ) := by
      field_simp [hD_r.ne']
    have h2g : 2 / ((pg : ℝ) / (D : ℝ)) = 2 * (D : ℝ) / (pg : ℝ) := by
      field_simp [hD_r.ne', hpg_r.ne']
    rw [h1pg, h1mg, h2g, div_pow, div_pow, div_pow, mul_pow]
    push_cast
    field_simp [hD_r.ne', hpg_r.ne']
  have hΦ_lt : (M : ℝ) + (2 / γ) ^ d * ((1 + γ) ^ d - (1 - γ) ^ d) *
      (1 - ((1 - γ) / 2) ^ d) ^ M < (B : ℝ) + 1 := by
    have hden_pos : (0 : ℝ) < (pg : ℝ) ^ d * (SCALE : ℝ) := by positivity
    have hA_nn : 0 ≤ (2 / γ) ^ d * ((1 + γ) ^ d - (1 - γ) ^ d) := by
      rw [hA_eq]; positivity
    have hstep1 : (M : ℝ) + (2 / γ) ^ d * ((1 + γ) ^ d - (1 - γ) ^ d) *
        (1 - ((1 - γ) / 2) ^ d) ^ M ≤
        ((M * pg ^ d * SCALE + 2 ^ d * ((D + pg) ^ d - (D - pg) ^ d) * u : Nat) : ℝ) /
          ((pg : ℝ) ^ d * (SCALE : ℝ)) := by
      calc (M : ℝ) + (2 / γ) ^ d * ((1 + γ) ^ d - (1 - γ) ^ d) *
              (1 - ((1 - γ) / 2) ^ d) ^ M
          ≤ (M : ℝ) + (2 / γ) ^ d * ((1 + γ) ^ d - (1 - γ) ^ d) * ((u : ℝ) / (SCALE : ℝ)) := by
            linarith [mul_le_mul_of_nonneg_left hu_bound hA_nn]
        _ = ((M * pg ^ d * SCALE + 2 ^ d * ((D + pg) ^ d - (D - pg) ^ d) * u : Nat) : ℝ) /
              ((pg : ℝ) ^ d * (SCALE : ℝ)) := by
            rw [hA_eq]; push_cast; field_simp [hpg_r.ne', hS_r.ne']
    have hstep2 : ((M * pg ^ d * SCALE + 2 ^ d * ((D + pg) ^ d - (D - pg) ^ d) * u : Nat) : ℝ) /
          ((pg : ℝ) ^ d * (SCALE : ℝ)) < (B : ℝ) + 1 := by
      rw [div_lt_iff₀ hden_pos]
      have hlhs_r : ((M * pg ^ d * SCALE + 2 ^ d * ((D + pg) ^ d - (D - pg) ^ d) * u : Nat) : ℝ) <
          (((B + 1) * pg ^ d * SCALE : Nat) : ℝ) := by exact_mod_cast hlhs
      push_cast at hlhs_r ⊢
      linarith
    exact lt_of_le_of_lt hstep1 hstep2
  exact Theorem3.asym_thin_shell hd hK hγ0 hγ1 hB hΦ_lt

/-! ### Soundness of Theorem 2 Certifier -/

/-- Pure fixed-point soundness of the rational `sinh(x)/x` upper bound on `(0, 1)`. -/
private lemma sinh_fixed_bound {S xHi : Nat} (hS : 0 < S)
    (hxHi_lt : xHi < S) (hx2_lt : mulHi xHi xHi S < 72 * S)
    {x : ℝ} (hx_pos : 0 < x) (hx_le : x ≤ (xHi : ℝ) / (S : ℝ)) :
    let x2 := mulHi xHi xHi S
    let x4 := mulHi x2 x2 S
    let x6 := mulHi x4 x2 S
    let factorHi := S + ceilDiv x2 6 + ceilDiv x4 120 + ceilDiv (x6 * S) (70 * (72 * S - x2))
    Real.sinh x / x ≤ (factorHi : ℝ) / (S : ℝ) := by
  intro x2 x4 x6 factorHi
  have hS_r : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hx_lt1 : x < 1 := by
    have h1 : (xHi : ℝ) / (S : ℝ) < 1 := by rw [div_lt_one hS_r]; exact_mod_cast hxHi_lt
    exact lt_of_le_of_lt hx_le h1
  have hrat := Theorem2.sinh_div_le_rational hx_pos hx_lt1
  have hx2_le : x ^ 2 ≤ (x2 : ℝ) / (S : ℝ) := by
    rw [sq]; exact mulHi_sound hS hx_pos.le hx_pos.le hx_le hx_le
  have hx4_le : x ^ 4 ≤ (x4 : ℝ) / (S : ℝ) := by
    rw [show x ^ 4 = x ^ 2 * x ^ 2 by ring]
    exact mulHi_sound hS (sq_nonneg _) (sq_nonneg _) hx2_le hx2_le
  have hx6_le : x ^ 6 ≤ (x6 : ℝ) / (S : ℝ) := by
    rw [show x ^ 6 = x ^ 4 * x ^ 2 by ring]
    exact mulHi_sound hS (by positivity) (sq_nonneg _) hx4_le hx2_le
  have ht2_le : x ^ 2 / 6 ≤ (ceilDiv x2 6 : ℝ) / (S : ℝ) := by
    calc x ^ 2 / 6 ≤ ((x2 : ℝ) / (S : ℝ)) / 6 := div_le_div_of_nonneg_right hx2_le (by norm_num)
      _ = ((x2 : ℝ) / 6) / (S : ℝ) := by ring
      _ ≤ (ceilDiv x2 6 : ℝ) / (S : ℝ) :=
          div_le_div_of_nonneg_right (div_le_ceilDiv_real (by norm_num : 0 < 6)) hS_r.le
  have ht4_le : x ^ 4 / 120 ≤ (ceilDiv x4 120 : ℝ) / (S : ℝ) := by
    calc x ^ 4 / 120 ≤ ((x4 : ℝ) / (S : ℝ)) / 120 := div_le_div_of_nonneg_right hx4_le (by norm_num)
      _ = ((x4 : ℝ) / 120) / (S : ℝ) := by ring
      _ ≤ (ceilDiv x4 120 : ℝ) / (S : ℝ) :=
          div_le_div_of_nonneg_right (div_le_ceilDiv_real (by norm_num : 0 < 120)) hS_r.le
  have ht6_le : x ^ 6 / (5040 * (1 - x ^ 2 / 72)) ≤
      (ceilDiv (x6 * S) (70 * (72 * S - x2)) : ℝ) / (S : ℝ) := by
    have hden_ge : ((72 * S - x2 : Nat) : ℝ) / (72 * (S : ℝ)) ≤ 1 - x ^ 2 / 72 := by
      rw [Nat.cast_sub hx2_lt.le]
      push_cast
      have h1 : 1 - (x2 : ℝ) / (S : ℝ) / 72 =
          (72 * (S : ℝ) - (x2 : ℝ)) / (72 * (S : ℝ)) := by field_simp [hS_r.ne']
      linarith
    have hsub_pos_nat : 0 < 72 * S - x2 := by omega
    have hsub_pos : (0 : ℝ) < ((72 * S - x2 : Nat) : ℝ) := by exact_mod_cast hsub_pos_nat
    calc x ^ 6 / (5040 * (1 - x ^ 2 / 72))
        ≤ ((x6 : ℝ) / (S : ℝ)) /
            (5040 * (((72 * S - x2 : Nat) : ℝ) / (72 * (S : ℝ)))) := by
          refine div_le_div₀ (by positivity) hx6_le (by positivity) ?_
          exact mul_le_mul_of_nonneg_left hden_ge (by norm_num)
      _ = (x6 : ℝ) / ((70 * (72 * S - x2) : Nat) : ℝ) := by
          push_cast; field_simp [hS_r.ne', hsub_pos.ne']; ring
      _ ≤ (ceilDiv (x6 * S) (70 * (72 * S - x2)) : ℝ) / (S : ℝ) :=
          div_le_ceilDiv_scaled (by omega : 0 < 70 * (72 * S - x2)) hS
  have hfac_eq : (factorHi : ℝ) / (S : ℝ) =
      1 + (ceilDiv x2 6 : ℝ) / (S : ℝ) + (ceilDiv x4 120 : ℝ) / (S : ℝ) +
        (ceilDiv (x6 * S) (70 * (72 * S - x2)) : ℝ) / (S : ℝ) := by
    dsimp only [factorHi]; push_cast; field_simp [hS_r.ne']
  linarith

/-- Exact soundness of a single Piece 2 subinterval upper bound. -/
private lemma thm2SubintervalHi_sound {n pg pR D Mp L S j termHi : Nat}
    (hn : 3 ≤ n) (hpg : 0 < pg) (h2pg : 2 * pg < D)
    (hR_lo2 : 2 * (D - pg) ≤ pR) (hR_hi2 : pR < 2 * D)
    (hL : 0 < L) (hS : 0 < S) (hMp : Mp < MAX_EXP) (hj : j < L)
    (hp1_lt : 2 * (D - pg) ^ n < pR ^ n)
    (hsub : thm2SubintervalHi n pR D Mp L S (pR + pg - D) (2 * D - pR)
      ((2 * D - 2 * pg) * (2 * L)) (4 * pR * L) ((4 * pR * L) ^ n) (2 * D * L)
      (2 ^ (n - 1) * L ^ n * pg ^ n * S) j = some termHi) :
    let γ : ℝ := (pg : ℝ) / (D : ℝ)
    let R : ℝ := (pR : ℝ) / (D : ℝ)
    let rstar : ℝ := R - (1 - γ)
    let width : ℝ := ((1 + γ) - rstar) / (L : ℝ)
    let a : ℝ := rstar + (j : ℝ) * width
    let b : ℝ := rstar + ((j + 1 : ℕ) : ℝ) * width
    (1 / γ ^ n) *
      (∫ ρ in a..b,
        (n : ℝ) * ρ ^ (n - 1) *
          (1 - 2 * (min (1 - γ) ((R + 1 - γ - ρ) / 2) / R) ^ n) ^ Mp) ≤
      (termHi : ℝ) / (S : ℝ) := by
  intro γ R rstar width a b
  have hD_pos : 0 < D := by omega
  have hpR_pos : 0 < pR := by omega
  have hD_r : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_pos
  have hpg_r : (0 : ℝ) < (pg : ℝ) := by exact_mod_cast hpg
  have hpR_r : (0 : ℝ) < (pR : ℝ) := by exact_mod_cast hpR_pos
  have hL_r : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hS_r : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hγ0 : 0 < γ := div_pos hpg_r hD_r
  have hγ1 : γ < 1 / 2 := by
    dsimp only [γ]; rw [div_lt_div_iff₀ hD_r (by norm_num)]
    have : (2 * pg : ℝ) < (D : ℝ) := by exact_mod_cast h2pg
    linarith
  have hR_pos : 0 < R := div_pos hpR_r hD_r
  have hR_sum : 1 + γ < R + (1 - γ) := by
    dsimp only [γ, R]
    have h1 : (2 * pg : ℝ) < (pR : ℝ) := by exact_mod_cast (by omega : 2 * pg < pR)
    have h2 : (2 * pg : ℝ) / (D : ℝ) < (pR : ℝ) / (D : ℝ) := div_lt_div_of_pos_right h1 hD_r
    linarith [show (2 * pg : ℝ) / (D : ℝ) = 2 * ((pg : ℝ) / (D : ℝ)) by ring]
  have hrstar_eq : rstar = ((pR + pg - D : Nat) : ℝ) / (D : ℝ) := by
    dsimp only [rstar, γ, R]
    rw [Nat.cast_sub (by omega : D ≤ pR + pg), Nat.cast_add]
    field_simp [hD_r.ne']; ring
  have hspan_eq : (1 + γ) - rstar = ((2 * D - pR : Nat) : ℝ) / (D : ℝ) := by
    dsimp only [rstar, γ, R]
    rw [Nat.cast_sub (by omega : pR ≤ 2 * D), Nat.cast_mul, Nat.cast_ofNat]
    field_simp [hD_r.ne']; ring
  have hwidth_eq : width = ((2 * D - pR : Nat) : ℝ) / ((D : ℝ) * (L : ℝ)) := by
    dsimp only [width]; rw [hspan_eq, div_div]
  have hwidth_pos : 0 < width := by
    rw [hwidth_eq]
    have hsp : (0 : ℝ) < ((2 * D - pR : Nat) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * D - pR)
    positivity
  have hab : a < b := by
    dsimp only [a, b]; push_cast; linarith
  have hrstar_ge : 1 - γ ≤ rstar := by
    dsimp only [rstar, γ, R]
    have h1 : ((2 * (D - pg) : Nat) : ℝ) ≤ (pR : ℝ) := by exact_mod_cast hR_lo2
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (by omega : pg ≤ D)] at h1
    have h2 := div_le_div_of_nonneg_right h1 hD_r.le
    have h3 : (2 * ((D : ℝ) - (pg : ℝ))) / (D : ℝ) = 2 * (1 - (pg : ℝ) / (D : ℝ)) := by
      field_simp [hD_r.ne']
    linarith
  have ha_lo : 1 - γ ≤ a := by
    have : (0 : ℝ) ≤ (j : ℝ) * width := by positivity
    dsimp only [a]; linarith
  have ha_ge_rstar : rstar ≤ a := by
    have : (0 : ℝ) ≤ (j : ℝ) * width := by positivity
    dsimp only [a]; linarith
  have hb_hi : b ≤ 1 + γ := by
    dsimp only [b, width]
    have hj1 : ((j + 1 : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : j + 1 ≤ L)
    have hsp_nn : 0 ≤ (1 + γ) - rstar := by
      rw [hspan_eq]; positivity
    have hmul : ((j + 1 : ℕ) : ℝ) * (((1 + γ) - rstar) / (L : ℝ)) ≤ (1 + γ) - rstar := by
      calc ((j + 1 : ℕ) : ℝ) * (((1 + γ) - rstar) / (L : ℝ))
          ≤ (L : ℝ) * (((1 + γ) - rstar) / (L : ℝ)) :=
            mul_le_mul_of_nonneg_right hj1 (div_nonneg hsp_nn hL_r.le)
        _ = (1 + γ) - rstar := mul_div_cancel₀ _ hL_r.ne'
    linarith
  -- Unpack the Option return in `thm2SubintervalHi`.
  set rstarNum := pR + pg - D
  set spanNum := 2 * D - pR
  set uStart := (2 * D - 2 * pg) * (2 * L)
  set uDen := 4 * pR * L
  set uDenN := uDen ^ n
  set Q := 2 * D * L
  set denBase := 2 ^ (n - 1) * L ^ n * pg ^ n * S
  set mNum := rstarNum * (2 * L) + (2 * j + 1) * spanNum
  set uNum := uStart - (2 * j + 1) * spanNum
  set uNm1 := uNum ^ (n - 1)
  set uN := uNm1 * uNum
  unfold thm2SubintervalHi at hsub
  change (if decide (0 < mNum) && decide (0 < uNum) && decide (2 * uN < uDenN) then _ else none) =
    some termHi at hsub
  by_cases hcond1 : (decide (0 < mNum) && decide (0 < uNum) && decide (2 * uN < uDenN)) = true
  swap; · simp [hcond1] at hsub
  rw [if_pos hcond1] at hsub
  set qNum := uDenN - 2 * uN
  set x1Hi := ceilDiv ((n - 1) * spanNum * S) mNum
  set x2Hi := ceilDiv (Mp * n * D * uNm1 * uDen * spanNum * S) (pR * qNum * Q)
  set xHi := x1Hi + x2Hi
  change (if decide (0 < xHi) && decide (xHi < S) then _ else none) = some termHi at hsub
  by_cases hcond2 : (decide (0 < xHi) && decide (xHi < S)) = true
  swap; · simp [hcond2] at hsub
  rw [if_pos hcond2] at hsub
  set x2 := mulHi xHi xHi S
  set x4 := mulHi x2 x2 S
  set x6 := mulHi x4 x2 S
  change (if decide (x2 < 72 * S) then _ else none) = some termHi at hsub
  by_cases hcond3 : decide (x2 < 72 * S) = true
  swap; · simp [hcond3] at hsub
  rw [if_pos hcond3] at hsub
  simp only [Option.some.injEq] at hsub
  simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hcond1 hcond2 hcond3
  rcases hcond1 with ⟨hmNum_pos, huNum_pos, h2uN_lt⟩
  rcases hcond2 with ⟨hxHi_pos, hxHi_lt⟩
  set t2 := ceilDiv x2 6
  set t4 := ceilDiv x4 120
  set t6 := ceilDiv (x6 * S) (70 * (72 * S - x2))
  set factorHi := S + t2 + t4 + t6
  set gHi := powHi qNum uDenN Mp S
  have hterm_eq : termHi = ceilDiv (n * mNum ^ (n - 1) * spanNum * gHi * factorHi) denBase :=
    hsub.symm
  -- On `[a, b] ⊆ [rstar, 1 + γ]`, `min (1 - γ) ((R + 1 - γ - ρ) / 2) = (R + 1 - γ - ρ) / 2`.
  have hmin_eq : ∀ ρ ∈ uIcc a b,
      min (1 - γ) ((R + 1 - γ - ρ) / 2) = (R + 1 - γ - ρ) / 2 := by
    intro ρ hρ
    rw [uIcc_of_le hab.le] at hρ
    exact min_eq_right (by dsimp only [rstar] at ha_ge_rstar; linarith [hρ.1])
  have hint_eq : ∫ ρ in a..b,
      (n : ℝ) * ρ ^ (n - 1) *
        (1 - 2 * (min (1 - γ) ((R + 1 - γ - ρ) / 2) / R) ^ n) ^ Mp =
      ∫ ρ in a..b, (n : ℝ) * ρ ^ (n - 1) *
        (1 - 2 * ((R + 1 - γ - ρ) / (2 * R)) ^ n) ^ Mp := by
    refine intervalIntegral.integral_congr fun ρ hρ ↦ ?_
    rw [hmin_eq ρ hρ, div_div]
  have h2u_lt : ∀ ρ ∈ Icc a b, 2 * ((R + 1 - γ - ρ) / (2 * R)) ^ n < 1 := by
    intro ρ hρ
    have hu_pos : 0 ≤ (R + 1 - γ - ρ) / (2 * R) :=
      div_nonneg (by linarith [hρ.2]) (by linarith)
    have hu_le : (R + 1 - γ - ρ) / (2 * R) ≤ (1 - γ) / R := by
      have h1 : R + 1 - γ - ρ ≤ 2 * (1 - γ) := by
        dsimp only [rstar] at ha_ge_rstar; linarith [hρ.1]
      calc (R + 1 - γ - ρ) / (2 * R) ≤ (2 * (1 - γ)) / (2 * R) :=
            div_le_div_of_nonneg_right h1 (by linarith)
        _ = (1 - γ) / R := by field_simp [hR_pos.ne']
    have hp1 : 2 * ((1 - γ) / R) ^ n < 1 := by
      have hrat : (1 - γ) / R = ((D - pg : Nat) : ℝ) / (pR : ℝ) := by
        dsimp only [γ, R]; rw [Nat.cast_sub (by omega : pg ≤ D)]; field_simp [hD_r.ne', hpR_r.ne']
      rw [hrat, div_pow, ← mul_div_assoc, div_lt_one (pow_pos hpR_r n)]
      exact_mod_cast hp1_lt
    have hpow := pow_le_pow_left₀ hu_pos hu_le n
    linarith
  obtain ⟨hΛ_pos, hlog_bd⟩ := Theorem2.log_concave_subinterval_bound (M_p := Mp) hn hγ0 hγ1
    hR_pos hab ha_lo hb_hi hR_sum h2u_lt
  set m : ℝ := (a + b) / 2
  set Δ : ℝ := (b - a) / 2
  set um : ℝ := (R + 1 - γ - m) / (2 * R)
  set Λ : ℝ := ((n : ℝ) - 1) / m +
    (Mp : ℝ) * (n : ℝ) * um ^ (n - 1) / (R * (1 - 2 * um ^ n))
  have hΔ_eq : Δ = (spanNum : ℝ) / (Q : ℝ) := by
    dsimp only [Δ, a, b, Q]
    rw [hwidth_eq]
    push_cast
    ring
  have hba_eq : b - a = (spanNum : ℝ) / ((D : ℝ) * (L : ℝ)) := by
    dsimp only [a, b]; rw [hwidth_eq]; push_cast; ring
  have hm_eq : m = (mNum : ℝ) / (Q : ℝ) := by
    dsimp only [m, a, b, mNum, Q]
    rw [hrstar_eq, hwidth_eq]
    push_cast
    field_simp [hD_r.ne', hL_r.ne']
    ring
  have hu_sub_le : (2 * j + 1) * spanNum ≤ uStart := by
    have h1 : 2 * j + 1 ≤ 2 * L := by omega
    have h2 : spanNum ≤ 2 * D - 2 * pg := by omega
    dsimp only [uStart]
    calc (2 * j + 1) * spanNum ≤ (2 * L) * (2 * D - 2 * pg) := Nat.mul_le_mul h1 h2
      _ = (2 * D - 2 * pg) * (2 * L) := Nat.mul_comm _ _
  have hum_eq : um = (uNum : ℝ) / (uDen : ℝ) := by
    have hr_cast : (rstarNum : ℝ) = (pR : ℝ) + (pg : ℝ) - (D : ℝ) := by
      dsimp only [rstarNum]; rw [Nat.cast_sub (by omega : D ≤ pR + pg), Nat.cast_add]
    have hsp_cast : (spanNum : ℝ) = 2 * (D : ℝ) - (pR : ℝ) := by
      dsimp only [spanNum]; rw [Nat.cast_sub (by omega : pR ≤ 2 * D), Nat.cast_mul, Nat.cast_ofNat]
    have hust_cast : (uStart : ℝ) = (2 * (D : ℝ) - 2 * (pg : ℝ)) * (2 * (L : ℝ)) := by
      dsimp only [uStart]; rw [Nat.cast_mul, Nat.cast_sub (by omega : 2 * pg ≤ 2 * D)]
      push_cast; ring
    have hm_cast : (mNum : ℝ) = (rstarNum : ℝ) * (2 * (L : ℝ)) + (2 * (j : ℝ) + 1) * (spanNum : ℝ) := by
      dsimp only [mNum]; push_cast; ring
    have hu_cast : (uNum : ℝ) = (uStart : ℝ) - (2 * (j : ℝ) + 1) * (spanNum : ℝ) := by
      dsimp only [uNum]; rw [Nat.cast_sub hu_sub_le]; push_cast; ring
    dsimp only [um, uDen]
    rw [hm_eq, hu_cast, hust_cast, hm_cast, hr_cast, hsp_cast]
    dsimp only [γ, R, Q]
    push_cast
    field_simp [hD_r.ne', hpR_r.ne', hL_r.ne']
    ring
  have huN_eq : uN = uNum ^ n := by
    dsimp only [uN, uNm1]
    have : n = (n - 1) + 1 := by omega
    conv_rhs => rw [this, pow_succ]
  have hq_eq : 1 - 2 * um ^ n = (qNum : ℝ) / (uDenN : ℝ) := by
    have hq_cast : (qNum : ℝ) = (uDen : ℝ) ^ n - 2 * (uNum : ℝ) ^ n := by
      dsimp only [qNum]
      rw [Nat.cast_sub h2uN_lt.le, huN_eq]
      dsimp only [uDenN]
      push_cast; ring
    have huDenN_cast : (uDenN : ℝ) = (uDen : ℝ) ^ n := by dsimp only [uDenN]; push_cast; rfl
    rw [hum_eq, div_pow, hq_cast, huDenN_cast]
    have huDen_pos : (0 : ℝ) < (uDen : ℝ) ^ n := by dsimp only [uDen]; positivity
    field_simp [huDen_pos.ne']
  have hx_pos : 0 < Λ * Δ := mul_pos hΛ_pos (by dsimp only [Δ]; linarith)
  have hx_le : Λ * Δ ≤ (xHi : ℝ) / (S : ℝ) := by
    have hx1 : ((n : ℝ) - 1) / m * Δ ≤ (x1Hi : ℝ) / (S : ℝ) := by
      have heq : ((n : ℝ) - 1) / m * Δ = (((n - 1) * spanNum : Nat) : ℝ) / (mNum : ℝ) := by
        rw [hm_eq, hΔ_eq]
        rw [Nat.cast_mul (n - 1) spanNum, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
        have hm_pos : (0 : ℝ) < (mNum : ℝ) := by exact_mod_cast hmNum_pos
        have hQ_pos : (0 : ℝ) < (Q : ℝ) := by dsimp only [Q]; positivity
        field_simp [hm_pos.ne', hQ_pos.ne']
      rw [heq]
      exact div_le_ceilDiv_scaled hmNum_pos hS
    have hx2 : (Mp : ℝ) * (n : ℝ) * um ^ (n - 1) / (R * (1 - 2 * um ^ n)) * Δ ≤
        (x2Hi : ℝ) / (S : ℝ) := by
      have hqNum_pos : 0 < qNum := by omega
      have hQ_pos : 0 < Q := by dsimp only [Q]; positivity
      have heq : (Mp : ℝ) * (n : ℝ) * um ^ (n - 1) / (R * (1 - 2 * um ^ n)) * Δ =
          ((Mp * n * D * uNm1 * uDen * spanNum : Nat) : ℝ) / ((pR * qNum * Q : Nat) : ℝ) := by
        rw [hq_eq, hum_eq, hΔ_eq, div_pow]
        have huDen_r : (0 : ℝ) < (uDen : ℝ) := by dsimp only [uDen]; positivity
        have hqNum_r : (0 : ℝ) < (qNum : ℝ) := by exact_mod_cast hqNum_pos
        have hQ_r : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ_pos
        have huDen_pow : (uDenN : ℝ) = (uDen : ℝ) * (uDen : ℝ) ^ (n - 1) := by
          dsimp only [uDenN]; rw [Nat.cast_pow]
          have : n = (n - 1) + 1 := by omega
          conv_lhs => rw [this, pow_succ']
        rw [huDen_pow]
        dsimp only [R, uNm1]
        push_cast
        field_simp [hD_r.ne', hpR_r.ne', hqNum_r.ne', hQ_r.ne', huDen_r.ne',
          (pow_pos huDen_r (n - 1)).ne']
      rw [heq]
      exact div_le_ceilDiv_scaled (by positivity) hS
    dsimp only [Λ, xHi]
    rw [add_mul, Nat.cast_add, add_div]
    linarith only [hx1, hx2]
  have hsinh_le : Real.sinh (Λ * Δ) / (Λ * Δ) ≤ (factorHi : ℝ) / (S : ℝ) :=
    sinh_fixed_bound hS hxHi_lt hcond3 hx_pos hx_le
  have hg_le : (1 - 2 * um ^ n) ^ Mp ≤ (gHi : ℝ) / (S : ℝ) := by
    rw [hq_eq]
    have huDenN_pos : 0 < uDenN := Nat.pow_pos (by dsimp only [uDen]; positivity)
    exact powHi_sound huDenN_pos hS hMp
  rw [hint_eq]
  have h1 : (1 / γ ^ n) * (∫ ρ in a..b, (n : ℝ) * ρ ^ (n - 1) *
      (1 - 2 * ((R + 1 - γ - ρ) / (2 * R)) ^ n) ^ Mp) ≤
      (1 / γ ^ n) * ((n : ℝ) * m ^ (n - 1) * (1 - 2 * um ^ n) ^ Mp * (b - a) *
        (Real.sinh (Λ * Δ) / (Λ * Δ))) :=
    mul_le_mul_of_nonneg_left hlog_bd (by positivity)
  have h2 : (n : ℝ) * m ^ (n - 1) * (1 - 2 * um ^ n) ^ Mp * (b - a) *
        (Real.sinh (Λ * Δ) / (Λ * Δ)) ≤
      (n : ℝ) * m ^ (n - 1) * ((gHi : ℝ) / (S : ℝ)) * (b - a) *
        ((factorHi : ℝ) / (S : ℝ)) := by
    have hm_nn : 0 ≤ m := by rw [hm_eq]; positivity
    have hq_nn : 0 ≤ (1 - 2 * um ^ n) ^ Mp := by rw [hq_eq]; positivity
    have hba_nn : 0 ≤ b - a := by linarith
    have hsinh_nn : 0 ≤ Real.sinh (Λ * Δ) / (Λ * Δ) :=
      div_nonneg (Real.sinh_nonneg_iff.mpr hx_pos.le) hx_pos.le
    have hstepA : (n : ℝ) * m ^ (n - 1) * (1 - 2 * um ^ n) ^ Mp * (b - a) ≤
        (n : ℝ) * m ^ (n - 1) * ((gHi : ℝ) / (S : ℝ)) * (b - a) := by
      refine mul_le_mul_of_nonneg_right ?_ hba_nn
      exact mul_le_mul_of_nonneg_left hg_le (by positivity)
    exact mul_le_mul hstepA hsinh_le hsinh_nn (by positivity)
  have h3 : (1 / γ ^ n) * ((n : ℝ) * m ^ (n - 1) * ((gHi : ℝ) / (S : ℝ)) * (b - a) *
        ((factorHi : ℝ) / (S : ℝ))) =
      (((n * mNum ^ (n - 1) * spanNum * gHi * factorHi : Nat) : ℝ) / (denBase : ℝ)) /
        (S : ℝ) := by
    rw [hm_eq, hba_eq, div_pow]
    dsimp only [γ, Q, denBase]
    have hDn : (D : ℝ) ^ n = (D : ℝ) ^ (n - 1) * (D : ℝ) := by
      have : n = (n - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ]
    have hLn : (L : ℝ) ^ n = (L : ℝ) ^ (n - 1) * (L : ℝ) := by
      have : n = (n - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ]
    rw [div_pow]
    push_cast
    rw [hDn, hLn]
    field_simp [hD_r.ne', hpg_r.ne', hL_r.ne', hS_r.ne',
      (pow_pos hD_r (n - 1)).ne', (pow_pos hL_r (n - 1)).ne', (pow_pos hpg_r n).ne']
    ring
  have hdenBase_pos : 0 < denBase := by
    dsimp only [denBase]
    positivity
  have h4 : (((n * mNum ^ (n - 1) * spanNum * gHi * factorHi : Nat) : ℝ) / (denBase : ℝ)) /
        (S : ℝ) ≤ (termHi : ℝ) / (S : ℝ) := by
    rw [hterm_eq]
    exact div_le_div_of_nonneg_right (div_le_ceilDiv_real hdenBase_pos) hS_r.le
  calc (1 / γ ^ n) * (∫ ρ in a..b, (n : ℝ) * ρ ^ (n - 1) *
          (1 - 2 * ((R + 1 - γ - ρ) / (2 * R)) ^ n) ^ Mp)
      ≤ (1 / γ ^ n) * ((n : ℝ) * m ^ (n - 1) * (1 - 2 * um ^ n) ^ Mp * (b - a) *
          (Real.sinh (Λ * Δ) / (Λ * Δ))) := h1
    _ ≤ (1 / γ ^ n) * ((n : ℝ) * m ^ (n - 1) * ((gHi : ℝ) / (S : ℝ)) * (b - a) *
          ((factorHi : ℝ) / (S : ℝ))) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = (((n * mNum ^ (n - 1) * spanNum * gHi * factorHi : Nat) : ℝ) / (denBase : ℝ)) /
          (S : ℝ) := h3
    _ ≤ (termHi : ℝ) / (S : ℝ) := h4

/-- Inductive soundness of the binary divide-and-conquer sum `thm2Piece2Tree`. -/
private lemma thm2Piece2Tree_sound {n pg pR D Mp L S : Nat}
    (hn : 3 ≤ n) (hpg : 0 < pg) (h2pg : 2 * pg < D)
    (hR_lo2 : 2 * (D - pg) ≤ pR) (hR_hi2 : pR < 2 * D)
    (hL : 0 < L) (hS : 0 < S) (hMp : Mp < MAX_EXP) (hp1_lt : 2 * (D - pg) ^ n < pR ^ n) :
    ∀ (depth lo len acc : Nat), lo + len ≤ L →
      thm2Piece2Tree n pR D Mp L S (pR + pg - D) (2 * D - pR)
        ((2 * D - 2 * pg) * (2 * L)) (4 * pR * L) ((4 * pR * L) ^ n) (2 * D * L)
        (2 ^ (n - 1) * L ^ n * pg ^ n * S) depth lo len = some acc →
      let γ : ℝ := (pg : ℝ) / (D : ℝ)
      let R : ℝ := (pR : ℝ) / (D : ℝ)
      let rstar : ℝ := R - (1 - γ)
      let width : ℝ := ((1 + γ) - rstar) / (L : ℝ)
      (1 / γ ^ n) *
        (∫ ρ in (rstar + (lo : ℝ) * width)..(rstar + ((lo + len : ℕ) : ℝ) * width),
          (n : ℝ) * ρ ^ (n - 1) *
            (1 - 2 * (min (1 - γ) ((R + 1 - γ - ρ) / 2) / R) ^ n) ^ Mp) ≤
        (acc : ℝ) / (S : ℝ) := by
  intro depth
  induction depth with
  | zero =>
    intro lo len acc hlen htree
    unfold thm2Piece2Tree at htree
    by_cases h0 : len = 0
    · subst h0
      simp only [beq_self_eq_true, ite_true, Option.some.injEq] at htree
      subst htree
      simp
    · have hf0 : (len == 0) = false := beq_false_of_ne h0
      by_cases h1 : len = 1
      · subst h1
        simp only [hf0, Bool.false_eq_true, ite_false, beq_self_eq_true, ite_true] at htree
        exact thm2SubintervalHi_sound hn hpg h2pg hR_lo2 hR_hi2 hL hS hMp (by omega) hp1_lt htree
      · have hf1 : (len == 1) = false := beq_false_of_ne h1
        simp [hf0, hf1] at htree
  | succ depth ih =>
    intro lo len acc hlen htree
    unfold thm2Piece2Tree at htree
    by_cases h0 : len = 0
    · subst h0
      simp only [beq_self_eq_true, ite_true, Option.some.injEq] at htree
      subst htree
      simp
    · have hf0 : (len == 0) = false := beq_false_of_ne h0
      by_cases h1 : len = 1
      · subst h1
        simp only [hf0, Bool.false_eq_true, ite_false, beq_self_eq_true, ite_true] at htree
        exact thm2SubintervalHi_sound hn hpg h2pg hR_lo2 hR_hi2 hL hS hMp (by omega) hp1_lt htree
      · have hf1 : (len == 1) = false := beq_false_of_ne h1
        simp only [hf0, hf1, Bool.false_eq_true, ite_false] at htree
        set half := len / 2
        cases hleft : thm2Piece2Tree n pR D Mp L S (pR + pg - D) (2 * D - pR)
            ((2 * D - 2 * pg) * (2 * L)) (4 * pR * L) ((4 * pR * L) ^ n) (2 * D * L)
            (2 ^ (n - 1) * L ^ n * pg ^ n * S) depth lo half with
        | none => simp [hleft] at htree
        | some aVal =>
          cases hright : thm2Piece2Tree n pR D Mp L S (pR + pg - D) (2 * D - pR)
              ((2 * D - 2 * pg) * (2 * L)) (4 * pR * L) ((4 * pR * L) ^ n) (2 * D * L)
              (2 ^ (n - 1) * L ^ n * pg ^ n * S) depth (lo + half) (len - half) with
          | none => simp [hleft, hright] at htree
          | some bVal =>
            simp only [hleft, hright, Option.some.injEq] at htree
            intro γ R rstar width
            have hihL := ih lo half aVal (by omega) hleft
            have hihR := ih (lo + half) (len - half) bVal (by omega) hright
            have hsum_idx : lo + half + (len - half) = lo + len := by omega
            rw [hsum_idx] at hihR
            have hcont : Continuous (fun ρ : ℝ ↦ (n : ℝ) * ρ ^ (n - 1) *
                (1 - 2 * (min (1 - γ) ((R + 1 - γ - ρ) / 2) / R) ^ n) ^ Mp) := by
              refine (continuous_const.mul (continuous_pow (n - 1))).mul ?_
              refine (continuous_const.sub (continuous_const.mul ?_)).pow Mp
              refine (Continuous.div_const (continuous_const.min ?_) R).pow n
              exact (continuous_const.sub continuous_id).div_const 2
            have hadj := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
              (a := rstar + (lo : ℝ) * width)
              (b := rstar + ((lo + half : ℕ) : ℝ) * width)
              (c := rstar + ((lo + len : ℕ) : ℝ) * width)
              (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)
            rw [← hadj, mul_add, ← htree]
            rw [Nat.cast_add aVal bVal, add_div]
            exact add_le_add hihL hihR

/-- Exact soundness of `thm2CertCheck`: a kernel-verified `true` result directly yields
Theorem 2's opposite-pair illumination and homothet covering bounds for EVERY centrally symmetric
convex body `K = -K ⊂ ℝⁿ`. -/
theorem thm2CertCheck_sound {n pg pR D Mp L B : Nat}
    {K : Set (Rn n)} (hK : IsConvexBody K) (hK_symm : IsSymm K)
    (hcheck : thm2CertCheck n pg pR D Mp L B = true) :
    OppositePairIlluminates K (B / 2) ∧ CoveredByHomothets K B := by
  unfold thm2CertCheck at hcheck
  simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hcheck
  rcases hcheck with ⟨hn, hB_pos, hB_mod, hpg, h2pg, hR_lo2, hR_hi2, hL, hMp, hp1_lt, hmatch⟩
  cases hloop : thm2Piece2Tree n pR D Mp L SCALE (pR + pg - D) (2 * D - pR)
      ((2 * D - 2 * pg) * (2 * L)) (4 * pR * L) ((4 * pR * L) ^ n) (2 * D * L)
      (2 ^ (n - 1) * L ^ n * pg ^ n * SCALE) 9 0 L with
  | none => simp [hloop] at hmatch
  | some piece2Hi =>
    simp only [hloop, decide_eq_true_eq] at hmatch
    set γ : ℝ := (pg : ℝ) / (D : ℝ)
    set R : ℝ := (pR : ℝ) / (D : ℝ)
    have hD_pos : 0 < D := by omega
    have hpR_pos : 0 < pR := by omega
    have hD_r : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_pos
    have hpg_r : (0 : ℝ) < (pg : ℝ) := by exact_mod_cast hpg
    have hpR_r : (0 : ℝ) < (pR : ℝ) := by exact_mod_cast hpR_pos
    have hL_r : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
    have hS_r : (0 : ℝ) < (SCALE : ℝ) := by exact_mod_cast SCALE_pos
    have hγ0 : 0 < γ := div_pos hpg_r hD_r
    have hγ1 : γ < 1 / 2 := by
      dsimp only [γ]; rw [div_lt_div_iff₀ hD_r (by norm_num)]
      have : (2 * pg : ℝ) < (D : ℝ) := by exact_mod_cast h2pg
      linarith
    have hR_lo : 1 - γ < R := by
      dsimp only [γ, R]
      have h1 : ((D - pg : Nat) : ℝ) < (pR : ℝ) := by exact_mod_cast (by omega : D - pg < pR)
      rw [Nat.cast_sub (by omega : pg ≤ D)] at h1
      have h2 := div_lt_div_of_pos_right h1 hD_r
      linarith [show ((D : ℝ) - (pg : ℝ)) / (D : ℝ) = 1 - (pg : ℝ) / (D : ℝ) by
        field_simp [hD_r.ne']]
    have hR_hi : R ≤ 2 := by
      dsimp only [R]; rw [div_le_iff₀ hD_r]
      have : (pR : ℝ) < (2 * D : ℝ) := by exact_mod_cast hR_hi2
      linarith
    have hR_sum : 1 + γ < R + (1 - γ) := by
      dsimp only [γ, R]
      have h1 : (2 * pg : ℝ) < (pR : ℝ) := by exact_mod_cast (by omega : 2 * pg < pR)
      have h2 := div_lt_div_of_pos_right h1 hD_r
      linarith [show (2 * pg : ℝ) / (D : ℝ) = 2 * ((pg : ℝ) / (D : ℝ)) by ring]
    have hp_lt : 2 * ((1 - γ) / R) ^ n < 1 := by
      have hrat : (1 - γ) / R = ((D - pg : Nat) : ℝ) / (pR : ℝ) := by
        dsimp only [γ, R]; rw [Nat.cast_sub (by omega : pg ≤ D)]; field_simp [hD_r.ne', hpR_r.ne']
      rw [hrat, div_pow, ← mul_div_assoc, div_lt_one (pow_pos hpR_r n)]
      exact_mod_cast hp1_lt
    have hB_even : Even B := ⟨B / 2, by omega⟩
    set rstar : ℝ := R - (1 - γ)
    have hrstar_ge : 1 - γ ≤ rstar := by
      dsimp only [rstar, γ, R]
      have h1 : ((2 * (D - pg) : Nat) : ℝ) ≤ (pR : ℝ) := by exact_mod_cast hR_lo2
      rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (by omega : pg ≤ D)] at h1
      have h2 := div_le_div_of_nonneg_right h1 hD_r.le
      have h3 : (2 * ((D : ℝ) - (pg : ℝ))) / (D : ℝ) = 2 * (1 - (pg : ℝ) / (D : ℝ)) := by
        field_simp [hD_r.ne']
      linarith
    -- Piece 1 bound on `[1 - γ, rstar]`.
    set aNum := D - pg
    set p1Num := 2 * aNum ^ n
    set p1Den := pR ^ n
    set rstarNum := pR + pg - D
    set u1 := powHi (p1Den - p1Num) p1Den Mp SCALE
    set piece1Hi := ceilDiv ((rstarNum ^ n - aNum ^ n) * u1) (pg ^ n)
    have hpiece1 : (1 / γ ^ n) *
        (∫ ρ in (1 - γ)..rstar,
          (n : ℝ) * ρ ^ (n - 1) *
            (1 - 2 * (min (1 - γ) ((R + 1 - γ - ρ) / 2) / R) ^ n) ^ Mp) ≤
        (piece1Hi : ℝ) / (SCALE : ℝ) := by
      have hcongr : ∫ ρ in (1 - γ)..rstar,
          (n : ℝ) * ρ ^ (n - 1) *
            (1 - 2 * (min (1 - γ) ((R + 1 - γ - ρ) / 2) / R) ^ n) ^ Mp =
          ∫ ρ in (1 - γ)..rstar, ((n : ℝ) * ρ ^ (n - 1)) * (1 - 2 * ((1 - γ) / R) ^ n) ^ Mp := by
        refine intervalIntegral.integral_congr fun ρ hρ ↦ ?_
        rw [uIcc_of_le hrstar_ge] at hρ
        have hmin : min (1 - γ) ((R + 1 - γ - ρ) / 2) = 1 - γ :=
          min_eq_left (by dsimp only [rstar] at hρ; linarith [hρ.2])
        rw [hmin]
      rw [hcongr, intervalIntegral.integral_mul_const]
      have hderiv : ∀ x ∈ uIcc (1 - γ) rstar,
          HasDerivAt (fun t : ℝ ↦ t ^ n) ((n : ℝ) * x ^ (n - 1)) x :=
        fun x _ ↦ by simpa using hasDerivAt_pow n x
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((continuous_const.mul (continuous_pow (n - 1))).intervalIntegrable _ _)]
      have hq1_eq : 1 - 2 * ((1 - γ) / R) ^ n = ((p1Den - p1Num : Nat) : ℝ) / (p1Den : ℝ) := by
        have hrat : (1 - γ) / R = (aNum : ℝ) / (pR : ℝ) := by
          dsimp only [γ, R, aNum]; rw [Nat.cast_sub (by omega : pg ≤ D)]
          field_simp [hD_r.ne', hpR_r.ne']
        rw [hrat, div_pow, Nat.cast_sub hp1_lt.le]
        dsimp only [p1Den, p1Num]
        push_cast
        field_simp [(pow_pos hpR_r n).ne']
      have hu1_bd : (1 - 2 * ((1 - γ) / R) ^ n) ^ Mp ≤ (u1 : ℝ) / (SCALE : ℝ) := by
        rw [hq1_eq]
        exact powHi_sound (Nat.pow_pos hpR_pos) SCALE_pos hMp
      have hw1_eq : (1 / γ ^ n) * (rstar ^ n - (1 - γ) ^ n) =
          ((rstarNum ^ n - aNum ^ n : Nat) : ℝ) / ((pg ^ n : Nat) : ℝ) := by
        have hr_eq : rstar = (rstarNum : ℝ) / (D : ℝ) := by
          dsimp only [rstar, γ, R, rstarNum]
          rw [Nat.cast_sub (by omega : D ≤ pR + pg), Nat.cast_add]
          field_simp [hD_r.ne']; ring
        have ha_eq : 1 - γ = (aNum : ℝ) / (D : ℝ) := by
          dsimp only [γ, aNum]; rw [Nat.cast_sub (by omega : pg ≤ D)]; field_simp [hD_r.ne']
        have hpow_le : aNum ^ n ≤ rstarNum ^ n := Nat.pow_le_pow_left (by omega) n
        rw [hr_eq, ha_eq, Nat.cast_sub hpow_le, div_pow, div_pow, div_pow]
        push_cast
        field_simp [hD_r.ne', hpg_r.ne']
      have hw1_nn : 0 ≤ (1 / γ ^ n) * (rstar ^ n - (1 - γ) ^ n) := by rw [hw1_eq]; positivity
      calc (1 / γ ^ n) * ((rstar ^ n - (1 - γ) ^ n) * (1 - 2 * ((1 - γ) / R) ^ n) ^ Mp)
          = ((1 / γ ^ n) * (rstar ^ n - (1 - γ) ^ n)) * (1 - 2 * ((1 - γ) / R) ^ n) ^ Mp := by
            ring
        _ ≤ ((1 / γ ^ n) * (rstar ^ n - (1 - γ) ^ n)) * ((u1 : ℝ) / (SCALE : ℝ)) :=
            mul_le_mul_of_nonneg_left hu1_bd hw1_nn
        _ = (((rstarNum ^ n - aNum ^ n) * u1 : Nat) : ℝ) / ((pg ^ n : Nat) : ℝ) /
              (SCALE : ℝ) := by
            rw [hw1_eq]; push_cast; ring
        _ ≤ (piece1Hi : ℝ) / (SCALE : ℝ) :=
            div_le_div_of_nonneg_right (div_le_ceilDiv_real (Nat.pow_pos hpg)) hS_r.le
    -- Piece 2 bound on `[rstar, 1 + γ]`.
    have hpiece2 : (1 / γ ^ n) *
        (∫ ρ in rstar..(1 + γ),
          (n : ℝ) * ρ ^ (n - 1) *
            (1 - 2 * (min (1 - γ) ((R + 1 - γ - ρ) / 2) / R) ^ n) ^ Mp) ≤
        (piece2Hi : ℝ) / (SCALE : ℝ) := by
      have hraw := thm2Piece2Tree_sound hn hpg h2pg hR_lo2 hR_hi2 hL SCALE_pos hMp hp1_lt
        9 0 L piece2Hi (by omega) hloop
      dsimp only at hraw
      have hstart : rstar + ((0 : ℕ) : ℝ) * (((1 + γ) - rstar) / (L : ℝ)) = rstar := by simp
      have hend : rstar + ((0 + L : ℕ) : ℝ) * (((1 + γ) - rstar) / (L : ℝ)) = 1 + γ := by
        simp only [zero_add]
        rw [mul_div_cancel₀ _ hL_r.ne']; ring
      change (1 / γ ^ n) *
          (∫ ρ in (rstar + ((0 : ℕ) : ℝ) * (((1 + γ) - rstar) / (L : ℝ)))..
              (rstar + ((0 + L : ℕ) : ℝ) * (((1 + γ) - rstar) / (L : ℝ))),
            (n : ℝ) * ρ ^ (n - 1) *
              (1 - 2 * (min (1 - γ) ((R + 1 - γ - ρ) / 2) / R) ^ n) ^ Mp) ≤
          (piece2Hi : ℝ) / (SCALE : ℝ) at hraw
      rw [hstart, hend] at hraw
      exact hraw
    -- Combine Piece 1 + Piece 2 + `2 * Mp < B + 2`.
    have hcont : Continuous (fun ρ : ℝ ↦ (n : ℝ) * ρ ^ (n - 1) *
        (1 - 2 * (min (1 - γ) ((R + 1 - γ - ρ) / 2) / R) ^ n) ^ Mp) := by
      refine (continuous_const.mul (continuous_pow (n - 1))).mul ?_
      refine (continuous_const.sub (continuous_const.mul ?_)).pow Mp
      refine (Continuous.div_const (continuous_const.min ?_) R).pow n
      exact (continuous_const.sub continuous_id).div_const 2
    have hadj := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (a := 1 - γ) (b := rstar) (c := 1 + γ)
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)
    have hI_lt : (2 * Mp : ℝ) + (1 / γ ^ n) *
        (∫ ρ in (1 - γ)..(1 + γ),
          (n : ℝ) * ρ ^ (n - 1) *
            (1 - 2 * (min (1 - γ) ((R + 1 - γ - ρ) / 2) / R) ^ n) ^ Mp) < (B : ℝ) + 2 := by
      rw [← hadj, mul_add]
      have hsum_le : (2 * Mp : ℝ) +
          ((1 / γ ^ n) * (∫ ρ in (1 - γ)..rstar,
            (n : ℝ) * ρ ^ (n - 1) *
              (1 - 2 * (min (1 - γ) ((R + 1 - γ - ρ) / 2) / R) ^ n) ^ Mp) +
           (1 / γ ^ n) * (∫ ρ in rstar..(1 + γ),
            (n : ℝ) * ρ ^ (n - 1) *
              (1 - 2 * (min (1 - γ) ((R + 1 - γ - ρ) / 2) / R) ^ n) ^ Mp)) ≤
          ((2 * Mp * SCALE + piece1Hi + piece2Hi : Nat) : ℝ) / (SCALE : ℝ) := by
        have hrew : ((2 * Mp * SCALE + piece1Hi + piece2Hi : Nat) : ℝ) / (SCALE : ℝ) =
            (2 * Mp : ℝ) + (piece1Hi : ℝ) / (SCALE : ℝ) + (piece2Hi : ℝ) / (SCALE : ℝ) := by
          push_cast; field_simp [hS_r.ne']
        linarith
      have hstrict : ((2 * Mp * SCALE + piece1Hi + piece2Hi : Nat) : ℝ) / (SCALE : ℝ) <
          (B : ℝ) + 2 := by
        rw [div_lt_iff₀ hS_r]
        have hlt_r : ((2 * Mp * SCALE + piece1Hi + piece2Hi : Nat) : ℝ) <
            (((B + 2) * SCALE : Nat) : ℝ) := by exact_mod_cast hmatch
        push_cast at hlt_r ⊢
        linarith
      exact lt_of_le_of_lt hsum_le hstrict
    exact Theorem2.symm_radial_shell hn hK hK_symm hγ0 hγ1 hR_lo hR_hi hR_sum hp_lt
      hB_pos hB_even hI_lt

end Soundness

/-! ### Pure-Kernel Certified Finite-Dimension Symmetric Bounds (`n = 5..15, 20`) -/

/-- `H_5^s ≤ c_±(K) ≤ 240` (Theorem 1). -/
theorem symm_n5 {K : Set (Rn 5)} (hK : IsConvexBody K) (hK_symm : IsSymm K) :
    OppositePairIlluminates K 120 ∧ CoveredByHomothets K 240 :=
  Theorem1.symm_kissing_parity (n := 5) (by norm_num) hK hK_symm

/-- `H_6^s ≤ c_±(K) ≤ 726` (Theorem 1). -/
theorem symm_n6 {K : Set (Rn 6)} (hK : IsConvexBody K) (hK_symm : IsSymm K) :
    OppositePairIlluminates K 363 ∧ CoveredByHomothets K 726 :=
  Theorem1.symm_kissing_parity (n := 6) (by norm_num) hK hK_symm

/-- `H_7^s ≤ c_±(K) ≤ 2184` (Theorem 1). -/
theorem symm_n7 {K : Set (Rn 7)} (hK : IsConvexBody K) (hK_symm : IsSymm K) :
    OppositePairIlluminates K 1092 ∧ CoveredByHomothets K 2184 :=
  Theorem1.symm_kissing_parity (n := 7) (by norm_num) hK hK_symm

/-- `H_8^s ≤ c_±(K) ≤ 6558` (Theorem 1). -/
theorem symm_n8 {K : Set (Rn 8)} (hK : IsConvexBody K) (hK_symm : IsSymm K) :
    OppositePairIlluminates K 3279 ∧ CoveredByHomothets K 6558 :=
  Theorem1.symm_kissing_parity (n := 8) (by norm_num) hK hK_symm

/-- `H_9^s ≤ c_±(K) ≤ 15,762` (Theorem 2, pure-kernel certified). -/
theorem symm_n9 {K : Set (Rn 9)} (hK : IsConvexBody K) (hK_symm : IsSymm K) :
    OppositePairIlluminates K 7881 ∧ CoveredByHomothets K 15762 :=
  thm2CertCheck_sound (pg := 4396) (pR := 195729) (D := 100000) (Mp := 7513) (L := 100)
    (B := 15762) hK hK_symm rfl

/-- `H_10^s ≤ c_±(K) ≤ 36,632` (Theorem 2, pure-kernel certified). -/
theorem symm_n10 {K : Set (Rn 10)} (hK : IsConvexBody K) (hK_symm : IsSymm K) :
    OppositePairIlluminates K 18316 ∧ CoveredByHomothets K 36632 :=
  thm2CertCheck_sound (pg := 3761) (pR := 196498) (D := 100000) (Mp := 17592) (L := 100)
    (B := 36632) hK hK_symm rfl

/-- `H_11^s ≤ c_±(K) ≤ 83,756` (Theorem 2, pure-kernel certified). -/
theorem symm_n11 {K : Set (Rn 11)} (hK : IsConvexBody K) (hK_symm : IsSymm K) :
    OppositePairIlluminates K 41878 ∧ CoveredByHomothets K 83756 :=
  thm2CertCheck_sound (pg := 3271) (pR := 197078) (D := 100000) (Mp := 40448) (L := 100)
    (B := 83756) hK hK_symm rfl

/-- `H_12^s ≤ c_±(K) ≤ 188,998` (Theorem 2, pure-kernel certified). -/
theorem symm_n12 {K : Set (Rn 12)} (hK : IsConvexBody K) (hK_symm : IsSymm K) :
    OppositePairIlluminates K 94499 ∧ CoveredByHomothets K 188998 :=
  thm2CertCheck_sound (pg := 2883) (pR := 197526) (D := 100000) (Mp := 91669) (L := 100)
    (B := 188998) hK hK_symm rfl

/-- `H_13^s ≤ c_±(K) ≤ 421,880` (Theorem 2, pure-kernel certified). -/
theorem symm_n13 {K : Set (Rn 13)} (hK : IsConvexBody K) (hK_symm : IsSymm K) :
    OppositePairIlluminates K 210940 ∧ CoveredByHomothets K 421880 :=
  thm2CertCheck_sound (pg := 2569) (pR := 197878) (D := 100000) (Mp := 205334) (L := 100)
    (B := 421880) hK hK_symm rfl

/-- `H_14^s ≤ c_±(K) ≤ 933,202` (Theorem 2, pure-kernel certified). -/
theorem symm_n14 {K : Set (Rn 14)} (hK : IsConvexBody K) (hK_symm : IsSymm K) :
    OppositePairIlluminates K 466601 ∧ CoveredByHomothets K 933202 :=
  thm2CertCheck_sound (pg := 2312) (pR := 198161) (D := 100000) (Mp := 455485) (L := 150)
    (B := 933202) hK hK_symm rfl

/-- `H_15^s ≤ c_±(K) ≤ 2,048,398` (Theorem 2, pure-kernel certified). -/
theorem symm_n15 {K : Set (Rn 15)} (hK : IsConvexBody K) (hK_symm : IsSymm K) :
    OppositePairIlluminates K 1024199 ∧ CoveredByHomothets K 2048398 :=
  thm2CertCheck_sound (pg := 2097) (pR := 198391) (D := 100000) (Mp := 1002133) (L := 150)
    (B := 2048398) hK hK_symm rfl

/-- `H_20^s ≤ c_±(K) ≤ 95,933,710` (Theorem 2, pure-kernel certified). -/
theorem symm_n20 {K : Set (Rn 20)} (hK : IsConvexBody K) (hK_symm : IsSymm K) :
    OppositePairIlluminates K 47966855 ∧ CoveredByHomothets K 95933710 :=
  thm2CertCheck_sound (pg := 1406) (pR := 199081) (D := 100000) (Mp := 47280390) (L := 200)
    (B := 95933710) hK hK_symm rfl

/-! ### Pure-Kernel Certified Finite-Dimension General Asymmetric Bounds (`d = 5..15, 20`) -/

/-- `H_5 ≤ 614` (Theorem 3, pure-kernel certified). -/
theorem asym_d5 {K : Set (Rn 5)} (hK : IsConvexBody K) :
    UnitIlluminates K 614 ∧ CoveredByHomothets K 614 :=
  thm3CertCheck_sound (pg := 5452) (D := 100000) (M := 572) (B := 614) hK rfl

/-- `H_6 ≤ 1,570` (Theorem 3, pure-kernel certified). -/
theorem asym_d6 {K : Set (Rn 6)} (hK : IsConvexBody K) :
    UnitIlluminates K 1570 ∧ CoveredByHomothets K 1570 :=
  thm3CertCheck_sound (pg := 4435) (D := 100000) (M := 1487) (B := 1570) hK rfl

/-- `H_7 ≤ 3,849` (Theorem 3, pure-kernel certified). -/
theorem asym_d7 {K : Set (Rn 7)} (hK : IsConvexBody K) :
    UnitIlluminates K 3849 ∧ CoveredByHomothets K 3849 :=
  thm3CertCheck_sound (pg := 3706) (D := 100000) (M := 3683) (B := 3849) hK rfl

/-- `H_8 ≤ 9,156` (Theorem 3, pure-kernel certified). -/
theorem asym_d8 {K : Set (Rn 8)} (hK : IsConvexBody K) :
    UnitIlluminates K 9156 ∧ CoveredByHomothets K 9156 :=
  thm3CertCheck_sound (pg := 3162) (D := 100000) (M := 8826) (B := 9156) hK rfl

/-- `H_9 ≤ 21,302` (Theorem 3, pure-kernel certified). -/
theorem asym_d9 {K : Set (Rn 9)} (hK : IsConvexBody K) :
    UnitIlluminates K 21302 ∧ CoveredByHomothets K 21302 :=
  thm3CertCheck_sound (pg := 2745) (D := 100000) (M := 20645) (B := 21302) hK rfl

/-- `H_10 ≤ 48,714` (Theorem 3, pure-kernel certified). -/
theorem asym_d10 {K : Set (Rn 10)} (hK : IsConvexBody K) :
    UnitIlluminates K 48714 ∧ CoveredByHomothets K 48714 :=
  thm3CertCheck_sound (pg := 2417) (D := 100000) (M := 47407) (B := 48714) hK rfl

/-- `H_11 ≤ 109,892` (Theorem 3, pure-kernel certified). -/
theorem asym_d11 {K : Set (Rn 11)} (hK : IsConvexBody K) :
    UnitIlluminates K 109892 ∧ CoveredByHomothets K 109892 :=
  thm3CertCheck_sound (pg := 2154) (D := 100000) (M := 107290) (B := 109892) hK rfl

/-- `H_12 ≤ 245,151` (Theorem 3, pure-kernel certified). -/
theorem asym_d12 {K : Set (Rn 12)} (hK : IsConvexBody K) :
    UnitIlluminates K 245151 ∧ CoveredByHomothets K 245151 :=
  thm3CertCheck_sound (pg := 1938) (D := 100000) (M := 239972) (B := 245151) hK rfl

/-- `H_13 ≤ 541,853` (Theorem 3, pure-kernel certified). -/
theorem asym_d13 {K : Set (Rn 13)} (hK : IsConvexBody K) :
    UnitIlluminates K 541853 ∧ CoveredByHomothets K 541853 :=
  thm3CertCheck_sound (pg := 1758) (D := 100000) (M := 531538) (B := 541853) hK rfl

/-- `H_14 ≤ 1,188,317` (Theorem 3, pure-kernel certified). -/
theorem asym_d14 {K : Set (Rn 14)} (hK : IsConvexBody K) :
    UnitIlluminates K 1188317 ∧ CoveredByHomothets K 1188317 :=
  thm3CertCheck_sound (pg := 1606) (D := 100000) (M := 1167766) (B := 1188317) hK rfl

/-- `H_15 ≤ 2,588,662` (Theorem 3, pure-kernel certified). -/
theorem asym_d15 {K : Set (Rn 15)} (hK : IsConvexBody K) :
    UnitIlluminates K 2588662 ∧ CoveredByHomothets K 2588662 :=
  thm3CertCheck_sound (pg := 1477) (D := 100000) (M := 2547700) (B := 2588662) hK rfl

/-- `H_20 ≤ 117,919,709` (Theorem 3, pure-kernel certified). -/
theorem asym_d20 {K : Set (Rn 20)} (hK : IsConvexBody K) :
    UnitIlluminates K 117919709 ∧ CoveredByHomothets K 117919709 :=
  thm3CertCheck_sound (pg := 1041) (D := 100000) (M := 116627021) (B := 117919709) hK rfl

end Certify

end HadwigerHighDim
