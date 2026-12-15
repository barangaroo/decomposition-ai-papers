import ObsfN4.PepSoundness
import ObsfN4.ExteriorAnd1DGap
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp

/-!
# Kernel-Checked Algebraic `OBS-F` Certificates (`N = 1, 2, 3, 4A, 4B, 5`) & Midpoint Barrier

This module bridges cleared-denominator integer polynomial certificates in `ℤ[θ]/(P(θ))` directly
to `pep_rank1_upper_bound` over `ℝ` (and any ordered field `K`) in arbitrary Hilbert
dimension `d : Nat`, verified via pure kernel `decide` (`0 sorry`, `0 native_decide`).
-/

namespace ObsfN4

open scoped BigOperators

/-! ## 1. Integer Polynomial Ring Evaluator & Quotient Certificate Engine -/

/-- Horner evaluation `c₀ + θ * (c₁ + ...)` of an integer polynomial list in `K`. -/
def evalZ {K : Type*} [CommRing K] (θ : K) : List Int → K
  | [] => 0
  | c :: cs => (c : K) + θ * evalZ θ cs

/-- Power-sum evaluation `∑ c_i * θ^(k + i)`. -/
def evalZPow {K : Type*} [CommRing K] (θ : K) : List Int → Nat → K
  | [], _ => 0
  | c :: cs, k => (c : K) * θ ^ k + evalZPow θ cs (k + 1)

lemma evalZPow_succ {K : Type*} [CommRing K] (θ : K) (p : List Int) (k : Nat) :
    evalZPow θ p (k + 1) = θ * evalZPow θ p k := by
  induction p generalizing k with
  | nil => simp [evalZPow]
  | cons c cs ih =>
      simp only [evalZPow, pow_succ]
      rw [ih (k + 1)]
      ring

lemma evalZ_eq_evalZPow {K : Type*} [CommRing K] (θ : K) (p : List Int) :
    evalZ θ p = evalZPow θ p 0 := by
  induction p with
  | nil => rfl
  | cons c cs ih =>
      simp only [evalZ, evalZPow, pow_zero, mul_one]
      rw [ih, evalZPow_succ]

def addZ : List Int → List Int → List Int
  | [], q => q
  | p, [] => p
  | a :: as, b :: bs => (a + b) :: addZ as bs

def scaleZ (s : Int) : List Int → List Int
  | [] => []
  | a :: as => (s * a) :: scaleZ s as

def subZ (p q : List Int) : List Int :=
  addZ p (scaleZ (-1) q)

def mulZ : List Int → List Int → List Int
  | [], _ => []
  | a :: as, q => addZ (scaleZ a q) (0 :: mulZ as q)

lemma evalZ_addZ {K : Type*} [CommRing K] (θ : K) (p q : List Int) :
    evalZ θ (addZ p q) = evalZ θ p + evalZ θ q := by
  induction p generalizing q with
  | nil => simp [addZ, evalZ]
  | cons a as ih =>
      cases q with
      | nil => simp [addZ, evalZ]
      | cons b bs =>
          simp only [addZ, evalZ, Int.cast_add, ih bs]
          ring

lemma evalZ_scaleZ {K : Type*} [CommRing K] (θ : K) (s : Int) (p : List Int) :
    evalZ θ (scaleZ s p) = (s : K) * evalZ θ p := by
  induction p with
  | nil => simp [scaleZ, evalZ]
  | cons a as ih =>
      simp only [scaleZ, evalZ, Int.cast_mul, ih]
      ring

lemma evalZ_subZ {K : Type*} [CommRing K] (θ : K) (p q : List Int) :
    evalZ θ (subZ p q) = evalZ θ p - evalZ θ q := by
  unfold subZ
  rw [evalZ_addZ, evalZ_scaleZ]
  simp
  ring

lemma evalZ_mulZ {K : Type*} [CommRing K] (θ : K) (p q : List Int) :
    evalZ θ (mulZ p q) = evalZ θ p * evalZ θ q := by
  induction p with
  | nil => simp [mulZ, evalZ]
  | cons a as ih =>
      simp only [mulZ, evalZ_addZ, evalZ_scaleZ, evalZ, Int.cast_zero, zero_add, ih]
      ring

lemma evalZ_finSum {K : Type*} [CommRing K] {m : Nat} (θ : K) (f : Fin m → List Int) :
    evalZ θ ((List.finRange m).foldr (fun i acc => addZ (f i) acc) []) =
      ∑ i : Fin m, evalZ θ (f i) := by
  rw [Fin.sum_univ_def]
  generalize (List.finRange m) = xs
  induction xs with
  | nil => simp [evalZ]
  | cons x xs ih =>
      simp only [List.foldr_cons, List.map_cons, List.sum_cons, evalZ_addZ, ih]

/-- Check if all integer coefficients of `p` are zero. -/
def isAllZero : List Int → Bool
  | [] => true
  | c :: cs => decide (c = 0) && isAllZero cs

lemma evalZ_of_isAllZero {K : Type*} [CommRing K] (θ : K) (p : List Int)
    (hz : isAllZero p = true) : evalZ θ p = 0 := by
  induction p with
  | nil => rfl
  | cons c cs ih =>
      simp only [isAllZero, Bool.and_eq_true, decide_eq_true_eq] at hz
      rw [evalZ, hz.1, ih hz.2]
      simp

def shiftZ : Nat → List Int → List Int
  | 0, p => p
  | k + 1, p => 0 :: shiftZ k p

def polyRevTrim (p : List Int) : List Int :=
  p.reverse.dropWhile (fun x => decide (x = 0))

/-- Executable integer polynomial quotient on division by monic `modFull`. -/
def divMonicAux (modFull : List Int) : Nat → List Int → List Int
  | 0, _ => []
  | fuel + 1, rem =>
      let rev := polyRevTrim rem
      if rev.length < modFull.length then []
      else
        let shift := rev.length - modFull.length
        let lead := rev.headD 0
        let stepQ := shiftZ shift [lead]
        let rem' := subZ rem (mulZ stepQ modFull)
        addZ stepQ (divMonicAux modFull fuel rem')

def divMonic (modFull p : List Int) : List Int :=
  divMonicAux modFull (p.length + 1) p

/-- Decidable check that `lhs - rhs` is an exact polynomial multiple of `modFull`. -/
def eqModBool (modFull lhs rhs : List Int) : Bool :=
  let diff := subZ lhs rhs
  let q := divMonic modFull diff
  isAllZero (subZ diff (mulZ q modFull))

lemma evalZ_eq_of_eqModBool {K : Type*} [CommRing K] (θ : K)
    (modFull lhs rhs : List Int) (hmod : evalZ θ modFull = 0)
    (heq : eqModBool modFull lhs rhs = true) :
    evalZ θ lhs = evalZ θ rhs := by
  unfold eqModBool at heq
  have hz := evalZ_of_isAllZero θ _ heq
  rw [evalZ_subZ, evalZ_subZ, evalZ_mulZ, hmod, mul_zero, sub_zero] at hz
  exact sub_eq_zero.mp hz

/-! ## 2. Pure-Integer Homogeneous Interval Positivity Oracle (Zero `Rat` Division) -/

/-- Homogeneous integer lower bound on `(ivlDen ^ (k + p.length)) * evalZPow θ p k`
    for `0 ≤ loNum ≤ θ * ivlDen ≤ hiNum` (`0 < ivlDen`). -/
def lowerBoundHomog (loNum hiNum ivlDen : Int) : List Int → Nat → Int
  | [], _ => 0
  | c :: cs, k =>
      (if 0 ≤ c then c * (loNum ^ k) * (ivlDen ^ (cs.length + 1))
       else c * (hiNum ^ k) * (ivlDen ^ (cs.length + 1))) +
        lowerBoundHomog loNum hiNum ivlDen cs (k + 1)

lemma cast_lowerBoundHomog_le {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (θ : K) (loNum hiNum ivlDen : Int)
    (hivl : (0 : K) ≤ (ivlDen : K))
    (hlo0 : (0 : K) ≤ (loNum : K))
    (hlo : (loNum : K) ≤ θ * (ivlDen : K))
    (hhi : θ * (ivlDen : K) ≤ (hiNum : K))
    (p : List Int) (k : Nat) :
    ((lowerBoundHomog loNum hiNum ivlDen p k : Int) : K) ≤
      ((ivlDen : K) ^ (k + p.length)) * evalZPow θ p k := by
  induction p generalizing k with
  | nil => simp [lowerBoundHomog, evalZPow]
  | cons c cs ih =>
      simp only [lowerBoundHomog, evalZPow, List.length_cons, Int.cast_add]
      have hlen : k + (cs.length + 1) = (k + 1) + cs.length := by omega
      have htail := ih (k + 1)
      rw [← hlen] at htail
      have hivl_pow : (0 : K) ≤ (ivlDen : K) ^ (cs.length + 1) := pow_nonneg hivl _
      have hpow_split : ((ivlDen : K) ^ (k + (cs.length + 1))) * ((c : K) * θ ^ k) =
          (c : K) * ((θ * (ivlDen : K)) ^ k) * ((ivlDen : K) ^ (cs.length + 1)) := by
        rw [pow_add, mul_pow]
        ring
      have hterm :
          ((if 0 ≤ c then c * loNum ^ k * ivlDen ^ (cs.length + 1)
            else c * hiNum ^ k * ivlDen ^ (cs.length + 1) : Int) : K) ≤
          ((ivlDen : K) ^ (k + (cs.length + 1))) * ((c : K) * θ ^ k) := by
        rw [hpow_split]
        by_cases hc : 0 ≤ c
        · simp only [hc, ↓reduceIte, Int.cast_mul, Int.cast_pow]
          have hcK : (0 : K) ≤ (c : K) := by exact_mod_cast hc
          have hp : (loNum : K) ^ k ≤ (θ * (ivlDen : K)) ^ k := pow_le_pow_left₀ hlo0 hlo k
          have hp1 : (c : K) * (loNum : K) ^ k ≤ (c : K) * (θ * (ivlDen : K)) ^ k :=
            mul_le_mul_of_nonneg_left hp hcK
          exact mul_le_mul_of_nonneg_right hp1 hivl_pow
        · simp only [hc, ↓reduceIte, Int.cast_mul, Int.cast_pow]
          have hc_le : c ≤ 0 := le_of_lt (not_le.mp hc)
          have hcK : (c : K) ≤ 0 := Int.cast_nonpos.mpr hc_le
          have hθ0 : (0 : K) ≤ θ * (ivlDen : K) := le_trans hlo0 hlo
          have hp : (θ * (ivlDen : K)) ^ k ≤ (hiNum : K) ^ k := pow_le_pow_left₀ hθ0 hhi k
          have hp1 : (c : K) * (hiNum : K) ^ k ≤ (c : K) * (θ * (ivlDen : K)) ^ k :=
            mul_le_mul_of_nonpos_left hp hcK
          exact mul_le_mul_of_nonneg_right hp1 hivl_pow
      have hcomb := add_le_add hterm htail
      linarith

def nonnegOnIvlBool (loNum hiNum ivlDen : Int) (p : List Int) : Bool :=
  decide (0 < ivlDen) && decide (0 ≤ lowerBoundHomog loNum hiNum ivlDen p 0)

def posOnIvlBool (loNum hiNum ivlDen : Int) (p : List Int) : Bool :=
  decide (0 < ivlDen) && decide (0 < lowerBoundHomog loNum hiNum ivlDen p 0)

lemma evalZ_nonneg_of_bool {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (θ : K) (loNum hiNum ivlDen : Int)
    (hlo0 : (0 : K) ≤ (loNum : K))
    (hlo : (loNum : K) ≤ θ * (ivlDen : K))
    (hhi : θ * (ivlDen : K) ≤ (hiNum : K))
    (p : List Int) (hb : nonnegOnIvlBool loNum hiNum ivlDen p = true) :
    (0 : K) ≤ evalZ θ p := by
  unfold nonnegOnIvlBool at hb
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
  have hivl_pos : (0 : K) < (ivlDen : K) := Int.cast_pos.mpr hb.1
  have hpow_pos : (0 : K) < (ivlDen : K) ^ p.length := pow_pos hivl_pos p.length
  have h1 : (0 : K) ≤ ((lowerBoundHomog loNum hiNum ivlDen p 0 : Int) : K) := by
    exact_mod_cast hb.2
  have h2 := cast_lowerBoundHomog_le θ loNum hiNum ivlDen (le_of_lt hivl_pos) hlo0 hlo hhi p 0
  simp only [Nat.zero_add] at h2
  rw [evalZ_eq_evalZPow]
  have hprod : (0 : K) ≤ ((ivlDen : K) ^ p.length) * evalZPow θ p 0 := le_trans h1 h2
  by_contra hneg
  rw [not_le] at hneg
  have hlt : ((ivlDen : K) ^ p.length) * evalZPow θ p 0 < 0 :=
    mul_neg_of_pos_of_neg hpow_pos hneg
  linarith

lemma evalZ_pos_of_bool {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (θ : K) (loNum hiNum ivlDen : Int)
    (hlo0 : (0 : K) ≤ (loNum : K))
    (hlo : (loNum : K) ≤ θ * (ivlDen : K))
    (hhi : θ * (ivlDen : K) ≤ (hiNum : K))
    (p : List Int) (hb : posOnIvlBool loNum hiNum ivlDen p = true) :
    (0 : K) < evalZ θ p := by
  unfold posOnIvlBool at hb
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
  have hivl_pos : (0 : K) < (ivlDen : K) := Int.cast_pos.mpr hb.1
  have hpow_pos : (0 : K) < (ivlDen : K) ^ p.length := pow_pos hivl_pos p.length
  have h1 : (0 : K) < ((lowerBoundHomog loNum hiNum ivlDen p 0 : Int) : K) :=
    Int.cast_pos.mpr hb.2
  have h2 := cast_lowerBoundHomog_le θ loNum hiNum ivlDen (le_of_lt hivl_pos) hlo0 hlo hhi p 0
  simp only [Nat.zero_add] at h2
  rw [evalZ_eq_evalZPow]
  have hprod : (0 : K) < ((ivlDen : K) ^ p.length) * evalZPow θ p 0 := lt_of_lt_of_le h1 h2
  by_contra hle
  rw [not_lt] at hle
  have hnp : ((ivlDen : K) ^ p.length) * evalZPow θ p 0 ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (le_of_lt hpow_pos) hle
  linarith

/-! ## 3. Cleared-Denominator Polynomial PEP Certificate Checker -/

def pepXPoly {N : Nat} (D : Int) (hP : Fin N → List Int) :
    Fin (N + 2) → Fin (N + 2) → List Int :=
  Fin.cases (fun _ => [])
    (fun k : Fin (N + 1) =>
      Fin.cases [D]
        (fun m : Fin (N + 1) =>
          if hm : m.val < k.val then scaleZ (-1) (hP ⟨m.val, Nat.lt_of_lt_of_le hm (Nat.le_of_lt_succ k.isLt)⟩)
          else []))

def pepGInt {N : Nat} : Fin (N + 2) → Fin (N + 2) → Int :=
  Fin.cases (fun _ => 0)
    (fun k : Fin (N + 1) =>
      Fin.cases 0 (fun m : Fin (N + 1) => if m = k then 1 else 0))

def pepTwoMPoly {N : Nat} (D : Int) (hP : Fin N → List Int)
    (i j a c : Fin (N + 2)) : List Int :=
  let dx_a := subZ (pepXPoly D hP i a) (pepXPoly D hP j a)
  let dx_c := subZ (pepXPoly D hP i c) (pepXPoly D hP j c)
  let dg_a := pepGInt i a - pepGInt j a
  let dg_c := pepGInt i c - pepGInt j c
  addZ (addZ (scaleZ (pepGInt j a) dx_c) (scaleZ (pepGInt j c) dx_a))
       [D * dg_a * dg_c]

lemma evalZ_pepXPoly_of_ne {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {N : Nat}
    (θ : K) (D : Int) (hD : (D : K) ≠ 0) (hP : Fin N → List Int) (i a : Fin (N + 2)) :
    evalZ θ (pepXPoly D hP i a) =
      (D : K) * pepX (fun m => evalZ θ (hP m) / (D : K)) i a := by
  cases i using Fin.cases with
  | zero => simp [pepXPoly, pepX, evalZ]
  | succ k =>
      cases a using Fin.cases with
      | zero => simp [pepXPoly, pepX, evalZ]
      | succ m =>
          simp only [pepXPoly, pepX, Fin.cases_succ]
          by_cases hm : m.val < k.val
          · simp only [hm, ↓reduceDIte, evalZ_scaleZ, Int.cast_neg, Int.cast_one]
            field_simp [hD]
          · simp [hm, evalZ]

lemma cast_pepGInt {K : Type*} [Ring K] {N : Nat} (i a : Fin (N + 2)) :
    ((pepGInt i a : Int) : K) = pepG i a := by
  cases i using Fin.cases with
  | zero => simp [pepGInt, pepG]
  | succ k =>
      cases a using Fin.cases with
      | zero => simp [pepGInt, pepG]
      | succ m =>
          simp only [pepGInt, pepG, Fin.cases_succ]
          by_cases hmk : m = k <;> simp [hmk]

lemma evalZ_pepTwoMPoly {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {N : Nat}
    (θ : K) (D : Int) (hD : (D : K) ≠ 0) (hP : Fin N → List Int)
    (i j a c : Fin (N + 2)) :
    evalZ θ (pepTwoMPoly D hP i j a c) =
      (D : K) * pepTwoM (fun m => evalZ θ (hP m) / (D : K)) i j a c := by
  unfold pepTwoMPoly pepTwoM
  simp only [evalZ_addZ, evalZ_scaleZ, evalZ_subZ, evalZ_pepXPoly_of_ne θ D hD hP,
             evalZ, mul_zero, add_zero, Int.cast_mul, Int.cast_sub, cast_pepGInt]
  ring

/-- Executable `Bool` certificate check for a cleared-denominator `OBS-F` PEP certificate. -/
def checkObsfCertBool (N m : Nat) (D : Int) (modFull : List Int)
    (loNum hiNum ivlDen : Int)
    (hP : Fin N → List Int) (cStarP : List Int)
    (pairs : Fin m → Fin (N + 2) × Fin (N + 2))
    (lamP : Fin m → List Int) (wP : Fin (N + 2) → List Int) : Bool :=
  decide (0 < D) &&
  decide (0 < ivlDen) &&
  decide (0 ≤ loNum) &&
  (List.finRange m).all (fun p => nonnegOnIvlBool loNum hiNum ivlDen (lamP p)) &&
  (List.finRange (N + 2)).all (fun v =>
    let lhs := (List.finRange m).foldr (fun p acc =>
      let coeff : Int := (if (pairs p).1 = v then 1 else 0) - (if (pairs p).2 = v then 1 else 0)
      addZ (scaleZ coeff (lamP p)) acc) []
    let rhsCoeff : Int := (if v = 0 then D else 0) - (if v = Fin.last (N + 1) then D else 0)
    eqModBool modFull lhs [rhsCoeff]) &&
  (List.finRange (N + 2)).all (fun a =>
    (List.finRange (N + 2)).all (fun c =>
      let base := if a = 0 ∧ c = 0 then scaleZ (2 * D) cStarP else []
      let sumM := (List.finRange m).foldr (fun p acc =>
        addZ (mulZ (lamP p) (pepTwoMPoly D hP (pairs p).1 (pairs p).2 a c)) acc) []
      let lhs := addZ base sumM
      let rhs := mulZ (wP a) (wP c)
      eqModBool modFull lhs rhs))

/-- **Master Cleared-Denominator `OBS-F` Soundness Theorem**:
Once `checkObsfCertBool ... = true` is verified by `decide`, the algebraic schedule achieves
worst-case rate `≤ C^*` over ALL `1`-smooth convex functions in EVERY dimension `d : Nat`! -/
theorem obsf_upper_bound_of_certBool {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {N m d : Nat}
    (D : Int) (modFull : List Int) (loNum hiNum ivlDen : Int)
    (hP : Fin N → List Int) (cStarP : List Int)
    (pairs : Fin m → Fin (N + 2) × Fin (N + 2))
    (lamP : Fin m → List Int) (wP : Fin (N + 2) → List Int)
    (hcert : checkObsfCertBool N m D modFull loNum hiNum ivlDen hP cStarP pairs lamP wP = true)
    (θ : K) (hmod : evalZ θ modFull = 0)
    (hlo : (loNum : K) ≤ θ * (ivlDen : K))
    (hhi : θ * (ivlDen : K) ≤ (hiNum : K))
    (f : (Fin d → K) → K) (g : (Fin d → K) → (Fin d → K))
    (hsmooth : IsOneSmoothConvex f g) (xStar x0 : Fin d → K) (hgStar : g xStar = 0) :
    f (gdIter g x0 (fun i => evalZ θ (hP i) / (D : K)) (Fin.last N)) - f xStar ≤
      (evalZ θ cStarP / (D : K)) * normSq (fun r => x0 r - xStar r) := by
  unfold checkObsfCertBool at hcert
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hcert
  rcases hcert with ⟨⟨⟨⟨⟨hD_pos, _hivl_pos⟩, hlo0_z⟩, hlam_b⟩, hflow_b⟩, hgram_b⟩
  have hDK_pos : (0 : K) < (D : K) := Int.cast_pos.mpr hD_pos
  have hDK_ne : (D : K) ≠ 0 := ne_of_gt hDK_pos
  have hlo0 : (0 : K) ≤ (loNum : K) := by exact_mod_cast hlo0_z
  let h : Fin N → K := fun i => evalZ θ (hP i) / (D : K)
  let Cstar : K := evalZ θ cStarP / (D : K)
  let lam : Fin m → K := fun p => evalZ θ (lamP p) / (D : K)
  let w : Fin (N + 2) → K := fun a => evalZ θ (wP a) / (D : K)
  apply pep_rank1_upper_bound h Cstar pairs lam w
  · intro p
    have hp := evalZ_nonneg_of_bool θ loNum hiNum ivlDen hlo0 hlo hhi (lamP p)
      (hlam_b p (List.mem_finRange p))
    exact div_nonneg hp (le_of_lt hDK_pos)
  · intro v
    have hv := hflow_b v (List.mem_finRange v)
    have hev := evalZ_eq_of_eqModBool θ modFull _ _ hmod hv
    rw [evalZ_finSum] at hev
    have hsum_cast :
        (∑ i : Fin m, evalZ θ (scaleZ ((if (pairs i).1 = v then (1 : Int) else 0) -
          (if (pairs i).2 = v then (1 : Int) else 0)) (lamP i))) =
        (D : K) * ∑ i : Fin m, ((if (pairs i).1 = v then (1 : K) else 0) -
          (if (pairs i).2 = v then (1 : K) else 0)) * lam i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [evalZ_scaleZ]
      dsimp [lam]
      by_cases h1 : (pairs i).1 = v <;> by_cases h2 : (pairs i).2 = v <;>
        simp [h1, h2] <;> field_simp [hDK_ne]
    have hrhs_cast :
        evalZ θ [(if v = 0 then D else 0) - (if v = Fin.last (N + 1) then D else 0)] =
        (D : K) * ((if v = 0 then (1 : K) else 0) - (if v = Fin.last (N + 1) then (1 : K) else 0)) := by
      simp only [evalZ, mul_zero, add_zero, Int.cast_sub]
      by_cases hv0 : v = 0 <;> by_cases hvl : v = Fin.last (N + 1) <;> simp [hv0, hvl]
    rw [hsum_cast, hrhs_cast] at hev
    exact mul_left_cancel₀ hDK_ne hev
  · intro a c
    have hac := hgram_b a (List.mem_finRange a) c (List.mem_finRange c)
    have hev := evalZ_eq_of_eqModBool θ modFull _ _ hmod hac
    rw [evalZ_addZ, evalZ_finSum, evalZ_mulZ] at hev
    have hbase :
        evalZ θ (if a = 0 ∧ c = 0 then scaleZ (2 * D) cStarP else []) =
        (D : K) ^ 2 * (2 * Cstar * (if a = 0 ∧ c = 0 then (1 : K) else 0)) := by
      by_cases hac0 : a = 0 ∧ c = 0
      · simp only [hac0.1, hac0.2, and_self, ↓reduceIte, evalZ_scaleZ, Int.cast_mul, Int.cast_ofNat]
        dsimp [Cstar]
        field_simp [hDK_ne]
      · have hnot : ¬ (a = 0 ∧ c = 0) := hac0
        simp [hnot, evalZ]
    have hsumM :
        (∑ i : Fin m, evalZ θ (mulZ (lamP i) (pepTwoMPoly D hP (pairs i).1 (pairs i).2 a c))) =
        (D : K) ^ 2 * ∑ i : Fin m, lam i * pepTwoM h (pairs i).1 (pairs i).2 a c := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [evalZ_mulZ, evalZ_pepTwoMPoly θ D hDK_ne hP]
      dsimp [lam, h]
      field_simp [hDK_ne]
    have hrhs :
        evalZ θ (wP a) * evalZ θ (wP c) = (D : K) ^ 2 * (w a * w c) := by
      dsimp [w]
      field_simp [hDK_ne]
    rw [hbase, hsumM, hrhs, ← mul_add] at hev
    exact mul_left_cancel₀ (pow_ne_zero 2 hDK_ne) hev
  · exact hsmooth
  · exact hgStar

/-! ## 4. Concrete `OBS-F` Certificates & Theorems (`N = 1, 2, 3, 4A, 4B, 5`) -/

def ivlDen8 : Int := 100000000

-- N = 1 (`h = [3/2]`, `C_1^* = 1/8`, `D = 8`)
def modN1 : List Int := [0, 1]
def hPolyN1 : Fin 1 → List Int := ![[12]]
def cPolyN1 : List Int := [1]
def pairsN1 : Fin 3 → Fin 3 × Fin 3 := ![(0, 1), (0, 2), (1, 2)]
def lamPolyN1 : Fin 3 → List Int := ![[4], [4], [4]]
def wPolyN1 : Fin 3 → List Int := ![[4], [-8], [-8]]

theorem cert_N1_valid :
    checkObsfCertBool 1 3 8 modN1 0 0 1 hPolyN1 cPolyN1 pairsN1 lamPolyN1 wPolyN1 = true := by
  decide

theorem obsf_n1_upper_bound (d : Nat) (f : (Fin d → ℝ) → ℝ) (g : (Fin d → ℝ) → (Fin d → ℝ))
    (hsmooth : IsOneSmoothConvex f g) (xStar x0 : Fin d → ℝ) (hgStar : g xStar = 0) :
    f (gdIter g x0 (fun _ => (3 / 2 : ℝ)) (Fin.last 1)) - f xStar ≤
      (1 / 8 : ℝ) * normSq (fun r => x0 r - xStar r) := by
  have hmain := obsf_upper_bound_of_certBool 8 modN1 0 0 1 hPolyN1 cPolyN1 pairsN1 lamPolyN1 wPolyN1
    cert_N1_valid (0 : ℝ) (by simp [modN1, evalZ]) (by norm_num) (by norm_num)
    f g hsmooth xStar x0 hgStar
  have hh : (fun i : Fin 1 => evalZ (0 : ℝ) (hPolyN1 i) / (8 : ℝ)) = (fun _ => (3 / 2 : ℝ)) := by
    ext i; fin_cases i; simp [hPolyN1, evalZ]; norm_num
  have hc : evalZ (0 : ℝ) cPolyN1 / (8 : ℝ) = (1 / 8 : ℝ) := by
    simp [cPolyN1, evalZ]
  push_cast at hmain
  rw [hh, hc] at hmain
  exact hmain

-- N = 2 (`g2^4 + 10 g2^2 - 47 = 0`, `D = 96`)
def modN2 : List Int := [-47, 0, 10, 0, 1]
def loNumN2 : Int := 186689083
def hiNumN2 : Int := 186689084
def hPolyN2 : Fin 2 → List Int := ![[80, 0, 16, 0], [72, 44, 0, 4]]
def cPolyN2 : List Int := [4, 1, 2, -1]
def pairsN2 : Fin 6 → Fin 4 × Fin 4 := ![(0, 1), (0, 2), (0, 3), (1, 2), (2, 1), (2, 3)]
def lamPolyN2 : Fin 6 → List Int :=
  ![[38, -14, -2, 2], [54, -10, 6, -2], [4, 24, -4, 0],
    [46, -12, 2, 0], [8, 2, 4, -2], [92, -24, 4, 0]]
def wPolyN2 : Fin 4 → List Int :=
  ![[4, 24, -4, 0], [28, -20, -4, -4], [20, -68, 4, -4], [-96, 0, 0, 0]]

theorem cert_N2_valid :
    checkObsfCertBool 2 6 96 modN2 loNumN2 hiNumN2 ivlDen8 hPolyN2 cPolyN2 pairsN2 lamPolyN2 wPolyN2 = true := by
  decide

theorem obsf_n2_upper_bound (d : Nat) (f : (Fin d → ℝ) → ℝ) (g : (Fin d → ℝ) → (Fin d → ℝ))
    (hsmooth : IsOneSmoothConvex f g) (xStar x0 : Fin d → ℝ) (hgStar : g xStar = 0)
    (g2 : ℝ) (hmod : evalZ g2 modN2 = 0)
    (hlo : (186689083 / 100000000 : ℝ) ≤ g2) (hhi : g2 ≤ (186689084 / 100000000 : ℝ)) :
    f (gdIter g x0 (fun i => evalZ g2 (hPolyN2 i) / (96 : ℝ)) (Fin.last 2)) - f xStar ≤
      (evalZ g2 cPolyN2 / (96 : ℝ)) * normSq (fun r => x0 r - xStar r) :=
  obsf_upper_bound_of_certBool 96 modN2 loNumN2 hiNumN2 ivlDen8 hPolyN2 cPolyN2 pairsN2 lamPolyN2 wPolyN2
    cert_N2_valid g2 hmod (by dsimp [loNumN2, ivlDen8]; push_cast; linarith) (by dsimp [hiNumN2, ivlDen8]; push_cast; linarith)
    f g hsmooth xStar x0 hgStar

-- N = 3 (`t^2 - 2 = 0`, `h = [√2, 1+√2, 3/2]`, `C_3^* = (3 - 2√2)/4`, `D = 4`)
def modN3 : List Int := [-2, 0, 1]
def loNumN3 : Int := 141421356
def hiNumN3 : Int := 141421357
def hPolyN3 : Fin 3 → List Int := ![[0, 4], [4, 4], [6, 0]]
def cPolyN3 : List Int := [3, -2]
def pairsN3 : Fin 9 → Fin 5 × Fin 5 :=
  ![(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (2, 1), (2, 3), (2, 4), (3, 4)]
def lamPolyN3 : Fin 9 → List Int :=
  ![[-8, 6], [4, -2], [4, -2], [4, -2], [-2, 2], [6, -4], [-2, 2], [-2, 2], [2, 0]]
def wPolyN3 : Fin 5 → List Int := ![[4, -2], [4, -4], [-4, 0], [-4, 0], [-4, 0]]

theorem cert_N3_valid :
    checkObsfCertBool 3 9 4 modN3 loNumN3 hiNumN3 ivlDen8 hPolyN3 cPolyN3 pairsN3 lamPolyN3 wPolyN3 = true := by
  decide

theorem obsf_n3_upper_bound (d : Nat) (f : (Fin d → ℝ) → ℝ) (g : (Fin d → ℝ) → (Fin d → ℝ))
    (hsmooth : IsOneSmoothConvex f g) (xStar x0 : Fin d → ℝ) (hgStar : g xStar = 0)
    (sq2 : ℝ) (hmod : evalZ sq2 modN3 = 0)
    (hlo : (141421356 / 100000000 : ℝ) ≤ sq2) (hhi : sq2 ≤ (141421357 / 100000000 : ℝ)) :
    f (gdIter g x0 (fun i => evalZ sq2 (hPolyN3 i) / (4 : ℝ)) (Fin.last 3)) - f xStar ≤
      (evalZ sq2 cPolyN3 / (4 : ℝ)) * normSq (fun r => x0 r - xStar r) :=
  obsf_upper_bound_of_certBool 4 modN3 loNumN3 hiNumN3 ivlDen8 hPolyN3 cPolyN3 pairsN3 lamPolyN3 wPolyN3
    cert_N3_valid sq2 hmod (by dsimp [loNumN3, ivlDen8]; push_cast; linarith) (by dsimp [hiNumN3, ivlDen8]; push_cast; linarith)
    f g hsmooth xStar x0 hgStar

-- N = 4 (`θ₄^8 + 22 θ₄^4 - 7 = 0`, Twin Global Minimizers `N4_A` & `N4_B`, `D = 64`)
def modN4 : List Int := [-7, 0, 0, 0, 22, 0, 0, 0, 1]
def loNumN4 : Int := 74839619
def hiNumN4 : Int := 74839620
def cPolyN4 : List Int := [11, 11, -11, -27, 1, 1, -1, -1]

def hPolyN4A : Fin 4 → List Int :=
  ![[-44, 0, 260, 0, -4, 0, 12, 0],
    [88, 0, 0, 0, 8, 0, 0, 0],
    [0, 108, 0, 260, 0, 4, 0, 12],
    [96, 0, 0, 0, 0, 0, 0, 0]]

def pairsN4A : Fin 13 → Fin 6 × Fin 6 :=
  ![(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3),
    (2, 3), (3, 1), (3, 2), (3, 4), (3, 5), (4, 5)]

def lamPolyN4A : Fin 13 → List Int :=
  ![[-44, -86, 108, 130, -4, -2, 4, 6],
    [32, 32, -32, -76, 0, 0, 0, -4],
    [32, -10, 32, -54, 0, 2, 0, -2],
    [22, 32, -54, 0, 2, 0, -2, 0],
    [22, 32, -54, 0, 2, 0, -2, 0],
    [-8, -22, 32, 22, 8, -2, 0, 2],
    [-2, -16, 22, 16, -6, 0, 2, 0],
    [34, -22, 54, -54, 6, -2, 2, -2],
    [34, 48, -54, -92, 6, 0, -2, -4],
    [10, -32, 54, 0, -2, 0, 2, 0],
    [10, -32, 54, 0, -2, 0, 2, 0],
    [10, -32, 54, 0, -2, 0, 2, 0],
    [32, 0, 0, 0, 0, 0, 0, 0]]

def wPolyN4A : Fin 6 → List Int :=
  ![[22, 32, -54, 0, 2, 0, -2, 0],
    [86, 22, -130, -130, 2, 2, -6, -6],
    [-32, -44, 76, 0, 0, -4, 4, 0],
    [10, -86, 54, -130, -2, -2, 2, -6],
    [-64, 0, 0, 0, 0, 0, 0, 0],
    [-64, 0, 0, 0, 0, 0, 0, 0]]

theorem cert_N4A_valid :
    checkObsfCertBool 4 13 64 modN4 loNumN4 hiNumN4 ivlDen8 hPolyN4A cPolyN4 pairsN4A lamPolyN4A wPolyN4A = true := by
  decide

def hPolyN4B : Fin 4 → List Int :=
  ![[88, 0, 0, 0, 8, 0, 0, 0],
    [-44, 0, 260, 0, -4, 0, 12, 0],
    [0, 108, 0, 260, 0, 4, 0, 12],
    [96, 0, 0, 0, 0, 0, 0, 0]]

def pairsN4B : Fin 12 → Fin 6 × Fin 6 :=
  ![(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2),
    (2, 1), (2, 3), (3, 2), (3, 4), (3, 5), (4, 5)]

def lamPolyN4B : Fin 12 → List Int :=
  ![[32, 32, -32, -76, 0, 0, 0, -4],
    [-44, -86, 108, 130, -4, -2, 4, 6],
    [32, -10, 32, -54, 0, 2, 0, -2],
    [22, 32, -54, 0, 2, 0, -2, 0],
    [22, 32, -54, 0, 2, 0, -2, 0],
    [54, 54, -54, -130, 2, 2, -2, -6],
    [22, 22, -22, -54, 2, 2, -2, -2],
    [32, -38, 76, -38, 0, -2, 4, -2],
    [44, 16, 0, -92, 4, 0, 0, -4],
    [10, -32, 54, 0, -2, 0, 2, 0],
    [10, -32, 54, 0, -2, 0, 2, 0],
    [32, 0, 0, 0, 0, 0, 0, 0]]

def wPolyN4B : Fin 6 → List Int :=
  ![[22, 32, -54, 0, 2, 0, -2, 0],
    [-32, -44, 76, 0, 0, -4, 4, 0],
    [86, 22, -130, -130, 2, 2, -6, -6],
    [10, -86, 54, -130, -2, -2, 2, -6],
    [-64, 0, 0, 0, 0, 0, 0, 0],
    [-64, 0, 0, 0, 0, 0, 0, 0]]

theorem cert_N4B_valid :
    checkObsfCertBool 4 12 64 modN4 loNumN4 hiNumN4 ivlDen8 hPolyN4B cPolyN4 pairsN4B lamPolyN4B wPolyN4B = true := by
  decide

/-- Real existence & rational isolation of `θ₄` (`θ₄^8 + 22 θ₄^4 - 7 = 0`) via IVT. -/
theorem exists_theta4_real :
    ∃ θ₄ : ℝ, evalZ θ₄ modN4 = 0 ∧
      (74839619 / 100000000 : ℝ) ≤ θ₄ ∧ θ₄ ≤ (74839620 / 100000000 : ℝ) := by
  have hab : (74839619 / 100000000 : ℝ) ≤ (74839620 / 100000000 : ℝ) := by norm_num
  let P : ℝ → ℝ := fun x => x ^ 8 + 22 * x ^ 4 - 7
  have hcont : ContinuousOn P (Set.Icc (74839619 / 100000000 : ℝ) (74839620 / 100000000 : ℝ)) := by
    fun_prop
  have h0_mem : (0 : ℝ) ∈ Set.Icc (P (74839619 / 100000000 : ℝ)) (P (74839620 / 100000000 : ℝ)) := by
    constructor <;> { dsimp [P]; norm_num }
  rcases intermediate_value_Icc hab hcont h0_mem with ⟨θ₄, ⟨hlo, hhi⟩, hroot⟩
  refine ⟨θ₄, ?_, hlo, hhi⟩
  have hev : evalZ θ₄ modN4 = P θ₄ := by
    simp [modN4, evalZ, P]
    ring
  rw [hev, hroot]

/-- **Main `N = 4` Twin `OBS-F` Upper-Bound Theorem over `ℝ` (`N4_A` and `N4_B`)**:
Both non-commuting recursive `OBS-F` schedules `h_A^{(4)}` and `h_B^{(4)}` achieve the exact
rate `C_4^{OBS-F} = evalZ θ₄ cPolyN4 / 64` over ALL `1`-smooth convex functions in EVERY
Hilbert dimension `d : Nat`. -/
theorem obsf_n4_twin_upper_bounds (d : Nat) (f : (Fin d → ℝ) → ℝ) (g : (Fin d → ℝ) → (Fin d → ℝ))
    (hsmooth : IsOneSmoothConvex f g) (xStar x0 : Fin d → ℝ) (hgStar : g xStar = 0)
    (θ₄ : ℝ) (hmod : evalZ θ₄ modN4 = 0)
    (hlo : (74839619 / 100000000 : ℝ) ≤ θ₄) (hhi : θ₄ ≤ (74839620 / 100000000 : ℝ)) :
    (f (gdIter g x0 (fun i => evalZ θ₄ (hPolyN4A i) / (64 : ℝ)) (Fin.last 4)) - f xStar ≤
      (evalZ θ₄ cPolyN4 / (64 : ℝ)) * normSq (fun r => x0 r - xStar r)) ∧
    (f (gdIter g x0 (fun i => evalZ θ₄ (hPolyN4B i) / (64 : ℝ)) (Fin.last 4)) - f xStar ≤
      (evalZ θ₄ cPolyN4 / (64 : ℝ)) * normSq (fun r => x0 r - xStar r)) := by
  have hlo' : (loNumN4 : ℝ) ≤ θ₄ * (ivlDen8 : ℝ) := by dsimp [loNumN4, ivlDen8]; push_cast; linarith
  have hhi' : θ₄ * (ivlDen8 : ℝ) ≤ (hiNumN4 : ℝ) := by dsimp [hiNumN4, ivlDen8]; push_cast; linarith
  exact ⟨
    obsf_upper_bound_of_certBool 64 modN4 loNumN4 hiNumN4 ivlDen8 hPolyN4A cPolyN4 pairsN4A lamPolyN4A wPolyN4A
      cert_N4A_valid θ₄ hmod hlo' hhi' f g hsmooth xStar x0 hgStar,
    obsf_upper_bound_of_certBool 64 modN4 loNumN4 hiNumN4 ivlDen8 hPolyN4B cPolyN4 pairsN4B lamPolyN4B wPolyN4B
      cert_N4B_valid θ₄ hmod hlo' hhi' f g hsmooth xStar x0 hgStar⟩

-- Precomputed polynomial division witness for the exact N = 4 midpoint barrier:
def dMidN4 (m : Fin 4) : List Int :=
  subZ (addZ (hPolyN4A m) (hPolyN4B m)) [128]

def sqProdN4Mid : List Int :=
  let prod4 := mulZ (mulZ (dMidN4 0) (dMidN4 1)) (mulZ (dMidN4 2) (dMidN4 3))
  mulZ prod4 prod4

def qSqN4Mid : List Int :=
  [11344640716308480, 16810564273569792, -12901127133593600, -45902886030278656,
   18029410628141056, 98377649696538624, 9788273618583552, -113156408823775232,
   -102564973032505344, 5036695263117312, 226869363334971392, -20947728028663808,
   1848007255392256, -574842717863936, 53487968127549440, -1473994121281536,
   2595149699874816, -46520938266624, 5015115938136064, -45631880036352,
   232951375724544, -869730877440, 233064319942656, -521838526464,
   7994276315136, 0, 5365152350208, 0, 97844723712, 0, 48922361856]

def remSqN4Mid : List Int :=
  [82753643152932864, 106397541196627968, -122160139892424704, -208854432719306752,
   -3940649673949184, 8444249301319680, -6192449487634432, -9570149208162304]

theorem mid_sqProd_div_valid :
    isAllZero (subZ sqProdN4Mid (addZ remSqN4Mid (mulZ qSqN4Mid modN4))) = true := by
  decide

theorem mid_cStar_lt_valid :
    posOnIvlBool loNumN4 hiNumN4 ivlDen8 (subZ [64 * 3339] (scaleZ 100000 cPolyN4)) = true := by
  decide

theorem mid_rate_gt_valid :
    posOnIvlBool loNumN4 hiNumN4 ivlDen8 (subZ (scaleZ 100000 remSqN4Mid) [3339 * 2 * (128 ^ 8)]) = true := by
  decide

/-- **Exact `N = 4` Non-Convexity Midpoint Barrier Theorem over `ℝ`**:
At the midpoint `h_mid = (1/2) (h_A^{(4)} + h_B^{(4)})`, even the 1D quadratic `quadF 1`
exceeds `3339 / 100000 > C_4^{OBS-F}(θ₄)`! -/
theorem obsf_n4_midpoint_barrier (θ₄ : ℝ) (hmod : evalZ θ₄ modN4 = 0)
    (hlo : (74839619 / 100000000 : ℝ) ≤ θ₄) (hhi : θ₄ ≤ (74839620 / 100000000 : ℝ)) :
    let hA : Fin 4 → ℝ := fun i => evalZ θ₄ (hPolyN4A i) / (64 : ℝ)
    let hB : Fin 4 → ℝ := fun i => evalZ θ₄ (hPolyN4B i) / (64 : ℝ)
    let hMid : Fin 4 → ℝ := fun i => (hA i + hB i) / 2
    (evalZ θ₄ cPolyN4 / (64 : ℝ)) < (3339 / 100000 : ℝ) ∧
      (3339 / 100000 : ℝ) <
        quadF 1 (gdIter (quadG 1) (fun _ => 1) hMid (Fin.last 4)) - quadF 1 0 := by
  intro hA hB hMid
  have hlo0 : (0 : ℝ) ≤ (loNumN4 : ℝ) := by dsimp [loNumN4]; norm_num
  have hlo' : (loNumN4 : ℝ) ≤ θ₄ * (ivlDen8 : ℝ) := by dsimp [loNumN4, ivlDen8]; push_cast; linarith
  have hhi' : θ₄ * (ivlDen8 : ℝ) ≤ (hiNumN4 : ℝ) := by dsimp [hiNumN4, ivlDen8]; push_cast; linarith
  constructor
  · have hp1 := evalZ_pos_of_bool θ₄ loNumN4 hiNumN4 ivlDen8 hlo0 hlo' hhi' _ mid_cStar_lt_valid
    rw [evalZ_subZ, evalZ_scaleZ] at hp1
    simp only [evalZ, mul_zero, add_zero] at hp1
    push_cast at hp1
    linarith
  · rw [quad_rate_n4]
    have hz := evalZ_of_isAllZero θ₄ _ mid_sqProd_div_valid
    rw [evalZ_subZ, evalZ_addZ, evalZ_mulZ, hmod, mul_zero, add_zero] at hz
    have hevSq : evalZ θ₄ sqProdN4Mid = evalZ θ₄ remSqN4Mid := sub_eq_zero.mp hz
    have hp2 := evalZ_pos_of_bool θ₄ loNumN4 hiNumN4 ivlDen8 hlo0 hlo' hhi' _ mid_rate_gt_valid
    rw [evalZ_subZ, evalZ_scaleZ, ← hevSq] at hp2
    simp only [evalZ, mul_zero, add_zero] at hp2
    push_cast at hp2
    have hd : ∀ m : Fin 4, evalZ θ₄ (dMidN4 m) = -((128 : ℝ) * (1 - 1 * hMid m)) := by
      intro m
      unfold dMidN4
      rw [evalZ_subZ, evalZ_addZ]
      simp only [evalZ, mul_zero, add_zero, Int.cast_ofNat]
      dsimp [hMid, hA, hB]
      ring
    have hprod_ev : evalZ θ₄ sqProdN4Mid =
        ((1 - (1 : ℝ) * hMid 0) * (1 - 1 * hMid 1) * (1 - 1 * hMid 2) * (1 - 1 * hMid 3)) ^ 2 *
          ((128 : ℝ) ^ 8) := by
      unfold sqProdN4Mid
      dsimp only
      rw [evalZ_mulZ, evalZ_mulZ, evalZ_mulZ, evalZ_mulZ, hd 0, hd 1, hd 2, hd 3]
      ring
    rw [hprod_ev] at hp2
    linarith

-- N = 5 (`θ₅^4 - 46 θ₅^2 + 17 = 0`, `D = 32`)
def modN5 : List Int := [17, 0, -46, 0, 1]
def loNumN5 : Int := 61039577
def hiNumN5 : Int := 61039578
def hPolyN5 : Fin 5 → List Int :=
  ![[46, 0, -2, 0], [64, 0, 0, 0], [46, 0, -2, 0], [0, 188, 0, -4], [48, 0, 0, 0]]
def cPolyN5 : List Int := [-1, -1, 7, -1]
def pairsN5 : Fin 16 → Fin 7 × Fin 7 :=
  ![(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 2), (2, 1),
    (2, 3), (2, 4), (3, 4), (4, 2), (4, 3), (4, 5), (4, 6), (5, 6)]
def lamPolyN5 : Fin 16 → List Int :=
  ![[12, -5, -20, 3], [-4, -4, 28, -4], [12, -5, -20, 3], [16, -18, 16, -2],
    [-2, 16, -2, 0], [-2, 16, -2, 0], [10, -7, -6, 1], [-2, -2, 14, -2],
    [8, -9, 8, -1], [10, -7, -6, 1], [46, -39, -2, 1], [10, -7, -6, 1],
    [26, -25, 10, -1], [18, -16, 2, 0], [18, -16, 2, 0], [16, 0, 0, 0]]
def wPolyN5 : Fin 7 → List Int :=
  ![[-2, 16, -2, 0], [5, -23, -3, 1], [4, -32, 4, 0], [5, -23, -3, 1],
    [18, -110, 2, 2], [-32, 0, 0, 0], [-32, 0, 0, 0]]

theorem cert_N5_valid :
    checkObsfCertBool 5 16 32 modN5 loNumN5 hiNumN5 ivlDen8 hPolyN5 cPolyN5 pairsN5 lamPolyN5 wPolyN5 = true := by
  decide

/-- Real existence & rational isolation of `θ₅` (`θ₅^4 - 46 θ₅^2 + 17 = 0`) via IVT. -/
theorem exists_theta5_real :
    ∃ θ₅ : ℝ, evalZ θ₅ modN5 = 0 ∧
      (61039577 / 100000000 : ℝ) ≤ θ₅ ∧ θ₅ ≤ (61039578 / 100000000 : ℝ) := by
  have hab : (61039577 / 100000000 : ℝ) ≤ (61039578 / 100000000 : ℝ) := by norm_num
  let P : ℝ → ℝ := fun x => x ^ 4 - 46 * x ^ 2 + 17
  have hcont : ContinuousOn P (Set.Icc (61039577 / 100000000 : ℝ) (61039578 / 100000000 : ℝ)) := by
    fun_prop
  have h0_mem : (0 : ℝ) ∈ Set.Icc (P (61039578 / 100000000 : ℝ)) (P (61039577 / 100000000 : ℝ)) := by
    constructor <;> { dsimp [P]; norm_num }
  rcases intermediate_value_Icc' hab hcont h0_mem with ⟨θ₅, ⟨hlo, hhi⟩, hroot⟩
  refine ⟨θ₅, ?_, hlo, hhi⟩
  have hev : evalZ θ₅ modN5 = P θ₅ := by
    simp [modN5, evalZ, P]
    ring
  rw [hev, hroot]

/-- **Main `N = 5` `OBS-F` Upper-Bound Theorem over `ℝ`**:
The 5-step `OBS-F` schedule achieves worst-case rate `C_5^{OBS-F} = evalZ θ₅ cPolyN5 / 32`
over ALL `1`-smooth convex functions in EVERY Hilbert dimension `d : Nat`. -/
theorem obsf_n5_upper_bound (d : Nat) (f : (Fin d → ℝ) → ℝ) (g : (Fin d → ℝ) → (Fin d → ℝ))
    (hsmooth : IsOneSmoothConvex f g) (xStar x0 : Fin d → ℝ) (hgStar : g xStar = 0)
    (θ₅ : ℝ) (hmod : evalZ θ₅ modN5 = 0)
    (hlo : (61039577 / 100000000 : ℝ) ≤ θ₅) (hhi : θ₅ ≤ (61039578 / 100000000 : ℝ)) :
    f (gdIter g x0 (fun i => evalZ θ₅ (hPolyN5 i) / (32 : ℝ)) (Fin.last 5)) - f xStar ≤
      (evalZ θ₅ cPolyN5 / (32 : ℝ)) * normSq (fun r => x0 r - xStar r) :=
  obsf_upper_bound_of_certBool 32 modN5 loNumN5 hiNumN5 ivlDen8 hPolyN5 cPolyN5 pairsN5 lamPolyN5 wPolyN5
    cert_N5_valid θ₅ hmod (by dsimp [loNumN5, ivlDen8]; push_cast; linarith) (by dsimp [hiNumN5, ivlDen8]; push_cast; linarith)
    f g hsmooth xStar x0 hgStar

end ObsfN4
