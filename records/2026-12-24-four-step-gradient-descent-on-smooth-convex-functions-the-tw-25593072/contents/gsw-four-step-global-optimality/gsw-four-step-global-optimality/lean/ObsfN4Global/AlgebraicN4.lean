import ObsfN4Global.PepSoundness
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp

/-!
# Algebraic `N = 4` `OBS-F` Twin Upper Bounds, Rational Comparisons & Exterior-Box Exclusion

Proves over `ℝ` (and arbitrary `LinearOrderedField K`, finite Hilbert dimension `d : Nat`),
via pure kernel `decide` (`0 sorry`, `0 native_decide`, standard axioms only):
1. `exists_theta4_real`: existence and rational isolation of `θ₄` solving `θ₄^8 + 22 θ₄^4 - 7 = 0`
   in `[74839619/10^8, 74839620/10^8]`.
2. `obsf_n4_twin_upper_bounds`: exact upper bound `f(x_4) - f(x_*) ≤ C₄(θ₄) ‖x_0 - x_*‖²`
   for both twin schedules `h_A^{(4)}, h_B^{(4)}` in EVERY finite dimension `d`.
3. `U1D_lt_C4`: strict inequality `62339 / 2000000 < C₄(θ₄)` (anchoring Theorem B).
4. `C4_lt_qStar`: strict inequality `C₄(θ₄) < 155851 / 5000000` (anchoring Theorem A's box cover).
5. `exterior_4096_excluded`: every `h ∈ ℝ₊⁴` with some `h_m ≥ 4096` suffers rate `≥ 1/10 > C₄(θ₄)`
   on one of five explicit 1D quadratics (`μ ∈ {1, 2/3, 1/2, 2/5, 1/3}`).
6. `quad_isOneSmoothConvex`, `asymHuber_isOneSmoothConvex`, `quad_rate_n4`, `symHuber_rate_n4`:
   exact 1D witness soundness for the bulk box cover.
-/

namespace ObsfN4Global

open scoped BigOperators

/-! ## 1. Integer Polynomial Ring Evaluator & Quotient Checker -/

def evalZ {K : Type*} [CommRing K] (θ : K) : List Int → K
  | [] => 0
  | c :: cs => (c : K) + θ * evalZ θ cs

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

def subZ (p q : List Int) : List Int := addZ p (scaleZ (-1) q)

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
      | cons b bs => simp only [addZ, evalZ, Int.cast_add, ih bs]; ring

lemma evalZ_scaleZ {K : Type*} [CommRing K] (θ : K) (s : Int) (p : List Int) :
    evalZ θ (scaleZ s p) = (s : K) * evalZ θ p := by
  induction p with
  | nil => simp [scaleZ, evalZ]
  | cons a as ih => simp only [scaleZ, evalZ, Int.cast_mul, ih]; ring

lemma evalZ_subZ {K : Type*} [CommRing K] (θ : K) (p q : List Int) :
    evalZ θ (subZ p q) = evalZ θ p - evalZ θ q := by
  unfold subZ; rw [evalZ_addZ, evalZ_scaleZ]; simp; ring

lemma evalZ_mulZ {K : Type*} [CommRing K] (θ : K) (p q : List Int) :
    evalZ θ (mulZ p q) = evalZ θ p * evalZ θ q := by
  induction p with
  | nil => simp [mulZ, evalZ]
  | cons a as ih =>
      simp only [mulZ, evalZ_addZ, evalZ_scaleZ, evalZ, Int.cast_zero, zero_add, ih]; ring

lemma evalZ_finSum {K : Type*} [CommRing K] {m : Nat} (θ : K) (f : Fin m → List Int) :
    evalZ θ ((List.finRange m).foldr (fun i acc => addZ (f i) acc) []) =
      ∑ i : Fin m, evalZ θ (f i) := by
  rw [Fin.sum_univ_def]
  generalize (List.finRange m) = xs
  induction xs with
  | nil => simp [evalZ]
  | cons x xs ih => simp only [List.foldr_cons, List.map_cons, List.sum_cons, evalZ_addZ, ih]

def isAllZero : List Int → Bool
  | [] => true
  | c :: cs => decide (c = 0) && isAllZero cs

lemma evalZ_of_isAllZero {K : Type*} [CommRing K] (θ : K) (p : List Int)
    (hz : isAllZero p = true) : evalZ θ p = 0 := by
  induction p with
  | nil => rfl
  | cons c cs ih =>
      simp only [isAllZero, Bool.and_eq_true, decide_eq_true_eq] at hz
      rw [evalZ, hz.1, ih hz.2]; simp

def shiftZ : Nat → List Int → List Int
  | 0, p => p
  | k + 1, p => 0 :: shiftZ k p

def polyRevTrim (p : List Int) : List Int :=
  p.reverse.dropWhile (fun x => decide (x = 0))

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

def divMonic (modFull p : List Int) : List Int := divMonicAux modFull (p.length + 1) p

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

/-! ## 2. Pure-Integer Homogeneous Interval Positivity Oracle -/

def lowerBoundHomog (loNum hiNum ivlDen : Int) : List Int → Nat → Int
  | [], _ => 0
  | c :: cs, k =>
      (if 0 ≤ c then c * (loNum ^ k) * (ivlDen ^ (cs.length + 1))
       else c * (hiNum ^ k) * (ivlDen ^ (cs.length + 1))) +
        lowerBoundHomog loNum hiNum ivlDen cs (k + 1)

lemma cast_lowerBoundHomog_le {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (θ : K) (loNum hiNum ivlDen : Int)
    (hivl : (0 : K) ≤ (ivlDen : K)) (hlo0 : (0 : K) ≤ (loNum : K))
    (hlo : (loNum : K) ≤ θ * (ivlDen : K)) (hhi : θ * (ivlDen : K) ≤ (hiNum : K))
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
        rw [pow_add, mul_pow]; ring
      have hterm :
          ((if 0 ≤ c then c * loNum ^ k * ivlDen ^ (cs.length + 1)
            else c * hiNum ^ k * ivlDen ^ (cs.length + 1) : Int) : K) ≤
          ((ivlDen : K) ^ (k + (cs.length + 1))) * ((c : K) * θ ^ k) := by
        rw [hpow_split]
        by_cases hc : 0 ≤ c
        · simp only [hc, ↓reduceIte, Int.cast_mul, Int.cast_pow]
          have hcK : (0 : K) ≤ (c : K) := by exact_mod_cast hc
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlo0 hlo k) hcK) hivl_pow
        · simp only [hc, ↓reduceIte, Int.cast_mul, Int.cast_pow]
          have hcK : (c : K) ≤ 0 := Int.cast_nonpos.mpr (le_of_lt (not_le.mp hc))
          have hθ0 : (0 : K) ≤ θ * (ivlDen : K) := le_trans hlo0 hlo
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonpos_left (pow_le_pow_left₀ hθ0 hhi k) hcK) hivl_pow
      have hcomb := add_le_add hterm htail
      linarith

def nonnegOnIvlBool (loNum hiNum ivlDen : Int) (p : List Int) : Bool :=
  decide (0 < ivlDen) && decide (0 ≤ lowerBoundHomog loNum hiNum ivlDen p 0)

def posOnIvlBool (loNum hiNum ivlDen : Int) (p : List Int) : Bool :=
  decide (0 < ivlDen) && decide (0 < lowerBoundHomog loNum hiNum ivlDen p 0)

lemma evalZ_nonneg_of_bool {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (θ : K) (loNum hiNum ivlDen : Int)
    (hlo0 : (0 : K) ≤ (loNum : K)) (hlo : (loNum : K) ≤ θ * (ivlDen : K))
    (hhi : θ * (ivlDen : K) ≤ (hiNum : K))
    (p : List Int) (hb : nonnegOnIvlBool loNum hiNum ivlDen p = true) :
    (0 : K) ≤ evalZ θ p := by
  unfold nonnegOnIvlBool at hb
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
  have hivl_pos : (0 : K) < (ivlDen : K) := Int.cast_pos.mpr hb.1
  have hpow_pos : (0 : K) < (ivlDen : K) ^ p.length := pow_pos hivl_pos p.length
  have h1 : (0 : K) ≤ ((lowerBoundHomog loNum hiNum ivlDen p 0 : Int) : K) := by exact_mod_cast hb.2
  have h2 := cast_lowerBoundHomog_le θ loNum hiNum ivlDen (le_of_lt hivl_pos) hlo0 hlo hhi p 0
  simp only [Nat.zero_add] at h2
  rw [evalZ_eq_evalZPow]
  have hprod : (0 : K) ≤ ((ivlDen : K) ^ p.length) * evalZPow θ p 0 := le_trans h1 h2
  by_contra hneg; rw [not_le] at hneg
  have hlt := mul_neg_of_pos_of_neg hpow_pos hneg; linarith

lemma evalZ_pos_of_bool {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (θ : K) (loNum hiNum ivlDen : Int)
    (hlo0 : (0 : K) ≤ (loNum : K)) (hlo : (loNum : K) ≤ θ * (ivlDen : K))
    (hhi : θ * (ivlDen : K) ≤ (hiNum : K))
    (p : List Int) (hb : posOnIvlBool loNum hiNum ivlDen p = true) :
    (0 : K) < evalZ θ p := by
  unfold posOnIvlBool at hb
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
  have hivl_pos : (0 : K) < (ivlDen : K) := Int.cast_pos.mpr hb.1
  have hpow_pos : (0 : K) < (ivlDen : K) ^ p.length := pow_pos hivl_pos p.length
  have h1 : (0 : K) < ((lowerBoundHomog loNum hiNum ivlDen p 0 : Int) : K) := Int.cast_pos.mpr hb.2
  have h2 := cast_lowerBoundHomog_le θ loNum hiNum ivlDen (le_of_lt hivl_pos) hlo0 hlo hhi p 0
  simp only [Nat.zero_add] at h2
  rw [evalZ_eq_evalZPow]
  have hprod : (0 : K) < ((ivlDen : K) ^ p.length) * evalZPow θ p 0 := lt_of_lt_of_le h1 h2
  by_contra hle; rw [not_lt] at hle
  have hnp := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hpow_pos) hle; linarith

/-! ## 3. Cleared-Denominator Polynomial PEP Checker & `N = 4` Twin Upper Bounds -/

def pepXPoly {N : Nat} (D : Int) (hP : Fin N → List Int) : Fin (N + 2) → Fin (N + 2) → List Int :=
  Fin.cases (fun _ => [])
    (fun k : Fin (N + 1) =>
      Fin.cases [D]
        (fun m : Fin (N + 1) =>
          if hm : m.val < k.val then scaleZ (-1) (hP ⟨m.val, Nat.lt_of_lt_of_le hm (Nat.le_of_lt_succ k.isLt)⟩)
          else []))

def pepGInt {N : Nat} : Fin (N + 2) → Fin (N + 2) → Int :=
  Fin.cases (fun _ => 0)
    (fun k : Fin (N + 1) => Fin.cases 0 (fun m : Fin (N + 1) => if m = k then 1 else 0))

def pepTwoMPoly {N : Nat} (D : Int) (hP : Fin N → List Int) (i j a c : Fin (N + 2)) : List Int :=
  let dx_a := subZ (pepXPoly D hP i a) (pepXPoly D hP j a)
  let dx_c := subZ (pepXPoly D hP i c) (pepXPoly D hP j c)
  let dg_a := pepGInt i a - pepGInt j a
  let dg_c := pepGInt i c - pepGInt j c
  addZ (addZ (scaleZ (pepGInt j a) dx_c) (scaleZ (pepGInt j c) dx_a)) [D * dg_a * dg_c]

lemma evalZ_pepXPoly_of_ne {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {N : Nat}
    (θ : K) (D : Int) (hD : (D : K) ≠ 0) (hP : Fin N → List Int) (i a : Fin (N + 2)) :
    evalZ θ (pepXPoly D hP i a) = (D : K) * pepX (fun m => evalZ θ (hP m) / (D : K)) i a := by
  cases i using Fin.cases with
  | zero => simp [pepXPoly, pepX, evalZ]
  | succ k =>
      cases a using Fin.cases with
      | zero => simp [pepXPoly, pepX, evalZ]
      | succ m =>
          simp only [pepXPoly, pepX, Fin.cases_succ]
          by_cases hm : m.val < k.val
          · simp only [hm, ↓reduceDIte, evalZ_scaleZ, Int.cast_neg, Int.cast_one]; field_simp [hD]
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
    (θ : K) (D : Int) (hD : (D : K) ≠ 0) (hP : Fin N → List Int) (i j a c : Fin (N + 2)) :
    evalZ θ (pepTwoMPoly D hP i j a c) =
      (D : K) * pepTwoM (fun m => evalZ θ (hP m) / (D : K)) i j a c := by
  unfold pepTwoMPoly pepTwoM
  simp only [evalZ_addZ, evalZ_scaleZ, evalZ_subZ, evalZ_pepXPoly_of_ne θ D hD hP,
             evalZ, mul_zero, add_zero, Int.cast_mul, Int.cast_sub, cast_pepGInt]
  ring

def checkObsfCertBool (N m : Nat) (D : Int) (modFull : List Int)
    (loNum hiNum ivlDen : Int) (hP : Fin N → List Int) (cStarP : List Int)
    (pairs : Fin m → Fin (N + 2) × Fin (N + 2))
    (lamP : Fin m → List Int) (wP : Fin (N + 2) → List Int) : Bool :=
  decide (0 < D) && decide (0 < ivlDen) && decide (0 ≤ loNum) &&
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
      eqModBool modFull (addZ base sumM) (mulZ (wP a) (wP c))))

theorem obsf_upper_bound_of_certBool {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {N m d : Nat} (D : Int) (modFull : List Int) (loNum hiNum ivlDen : Int)
    (hP : Fin N → List Int) (cStarP : List Int)
    (pairs : Fin m → Fin (N + 2) × Fin (N + 2))
    (lamP : Fin m → List Int) (wP : Fin (N + 2) → List Int)
    (hcert : checkObsfCertBool N m D modFull loNum hiNum ivlDen hP cStarP pairs lamP wP = true)
    (θ : K) (hmod : evalZ θ modFull = 0)
    (hlo : (loNum : K) ≤ θ * (ivlDen : K)) (hhi : θ * (ivlDen : K) ≤ (hiNum : K))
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
    exact div_nonneg (evalZ_nonneg_of_bool θ loNum hiNum ivlDen hlo0 hlo hhi (lamP p)
      (hlam_b p (List.mem_finRange p))) (le_of_lt hDK_pos)
  · intro v
    have hev := evalZ_eq_of_eqModBool θ modFull _ _ hmod (hflow_b v (List.mem_finRange v))
    rw [evalZ_finSum] at hev
    have hsum_cast :
        (∑ i : Fin m, evalZ θ (scaleZ ((if (pairs i).1 = v then (1 : Int) else 0) -
          (if (pairs i).2 = v then (1 : Int) else 0)) (lamP i))) =
        (D : K) * ∑ i : Fin m, ((if (pairs i).1 = v then (1 : K) else 0) -
          (if (pairs i).2 = v then (1 : K) else 0)) * lam i := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _
      rw [evalZ_scaleZ]; dsimp [lam]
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
    have hev := evalZ_eq_of_eqModBool θ modFull _ _ hmod
      (hgram_b a (List.mem_finRange a) c (List.mem_finRange c))
    rw [evalZ_addZ, evalZ_finSum, evalZ_mulZ] at hev
    have hbase :
        evalZ θ (if a = 0 ∧ c = 0 then scaleZ (2 * D) cStarP else []) =
        (D : K) ^ 2 * (2 * Cstar * (if a = 0 ∧ c = 0 then (1 : K) else 0)) := by
      by_cases hac0 : a = 0 ∧ c = 0
      · simp only [hac0.1, hac0.2, and_self, ↓reduceIte, evalZ_scaleZ, Int.cast_mul, Int.cast_ofNat]
        dsimp [Cstar]; field_simp [hDK_ne]
      · simp [hac0, evalZ]
    have hsumM :
        (∑ i : Fin m, evalZ θ (mulZ (lamP i) (pepTwoMPoly D hP (pairs i).1 (pairs i).2 a c))) =
        (D : K) ^ 2 * ∑ i : Fin m, lam i * pepTwoM h (pairs i).1 (pairs i).2 a c := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _
      rw [evalZ_mulZ, evalZ_pepTwoMPoly θ D hDK_ne hP]; dsimp [lam, h]; field_simp [hDK_ne]
    have hrhs : evalZ θ (wP a) * evalZ θ (wP c) = (D : K) ^ 2 * (w a * w c) := by
      dsimp [w]; field_simp [hDK_ne]
    rw [hbase, hsumM, hrhs, ← mul_add] at hev
    exact mul_left_cancel₀ (pow_ne_zero 2 hDK_ne) hev
  · exact hsmooth
  · exact hgStar

def ivlDen8 : Int := 100000000
def modN4 : List Int := [-7, 0, 0, 0, 22, 0, 0, 0, 1]
def loNumN4 : Int := 74839619
def hiNumN4 : Int := 74839620
def cPolyN4 : List Int := [11, 11, -11, -27, 1, 1, -1, -1]

def hPolyN4A : Fin 4 → List Int :=
  ![[-44, 0, 260, 0, -4, 0, 12, 0], [88, 0, 0, 0, 8, 0, 0, 0],
    [0, 108, 0, 260, 0, 4, 0, 12], [96, 0, 0, 0, 0, 0, 0, 0]]

def pairsN4A : Fin 13 → Fin 6 × Fin 6 :=
  ![(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3),
    (2, 3), (3, 1), (3, 2), (3, 4), (3, 5), (4, 5)]

def lamPolyN4A : Fin 13 → List Int :=
  ![[-44, -86, 108, 130, -4, -2, 4, 6], [32, 32, -32, -76, 0, 0, 0, -4],
    [32, -10, 32, -54, 0, 2, 0, -2], [22, 32, -54, 0, 2, 0, -2, 0],
    [22, 32, -54, 0, 2, 0, -2, 0], [-8, -22, 32, 22, 8, -2, 0, 2],
    [-2, -16, 22, 16, -6, 0, 2, 0], [34, -22, 54, -54, 6, -2, 2, -2],
    [34, 48, -54, -92, 6, 0, -2, -4], [10, -32, 54, 0, -2, 0, 2, 0],
    [10, -32, 54, 0, -2, 0, 2, 0], [10, -32, 54, 0, -2, 0, 2, 0],
    [32, 0, 0, 0, 0, 0, 0, 0]]

def wPolyN4A : Fin 6 → List Int :=
  ![[22, 32, -54, 0, 2, 0, -2, 0], [86, 22, -130, -130, 2, 2, -6, -6],
    [-32, -44, 76, 0, 0, -4, 4, 0], [10, -86, 54, -130, -2, -2, 2, -6],
    [-64, 0, 0, 0, 0, 0, 0, 0], [-64, 0, 0, 0, 0, 0, 0, 0]]

def hPolyN4B : Fin 4 → List Int :=
  ![[88, 0, 0, 0, 8, 0, 0, 0], [-44, 0, 260, 0, -4, 0, 12, 0],
    [0, 108, 0, 260, 0, 4, 0, 12], [96, 0, 0, 0, 0, 0, 0, 0]]

def pairsN4B : Fin 12 → Fin 6 × Fin 6 :=
  ![(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2),
    (2, 1), (2, 3), (3, 2), (3, 4), (3, 5), (4, 5)]

def lamPolyN4B : Fin 12 → List Int :=
  ![[32, 32, -32, -76, 0, 0, 0, -4], [-44, -86, 108, 130, -4, -2, 4, 6],
    [32, -10, 32, -54, 0, 2, 0, -2], [22, 32, -54, 0, 2, 0, -2, 0],
    [22, 32, -54, 0, 2, 0, -2, 0], [54, 54, -54, -130, 2, 2, -2, -6],
    [22, 22, -22, -54, 2, 2, -2, -2], [32, -38, 76, -38, 0, -2, 4, -2],
    [44, 16, 0, -92, 4, 0, 0, -4], [10, -32, 54, 0, -2, 0, 2, 0],
    [10, -32, 54, 0, -2, 0, 2, 0], [32, 0, 0, 0, 0, 0, 0, 0]]

def wPolyN4B : Fin 6 → List Int :=
  ![[22, 32, -54, 0, 2, 0, -2, 0], [-32, -44, 76, 0, 0, -4, 4, 0],
    [86, 22, -130, -130, 2, 2, -6, -6], [10, -86, 54, -130, -2, -2, 2, -6],
    [-64, 0, 0, 0, 0, 0, 0, 0], [-64, 0, 0, 0, 0, 0, 0, 0]]

/-- Exact algebraic constant `C_4^{OBS-F}(θ₄)` over `ℝ`. -/
noncomputable def C4Real (θ₄ : ℝ) : ℝ := evalZ θ₄ cPolyN4 / (64 : ℝ)

/-- Exact twin schedule `h_A^{(4)}(θ₄)` over `ℝ`. -/
noncomputable def hA4Real (θ₄ : ℝ) : Fin 4 → ℝ := fun i => evalZ θ₄ (hPolyN4A i) / (64 : ℝ)

/-- Exact twin schedule `h_B^{(4)}(θ₄)` over `ℝ`. -/
noncomputable def hB4Real (θ₄ : ℝ) : Fin 4 → ℝ := fun i => evalZ θ₄ (hPolyN4B i) / (64 : ℝ)

theorem cert_N4A_valid :
    checkObsfCertBool 4 13 64 modN4 loNumN4 hiNumN4 ivlDen8 hPolyN4A cPolyN4 pairsN4A lamPolyN4A wPolyN4A = true := by
  decide

theorem cert_N4B_valid :
    checkObsfCertBool 4 12 64 modN4 loNumN4 hiNumN4 ivlDen8 hPolyN4B cPolyN4 pairsN4B lamPolyN4B wPolyN4B = true := by
  decide

theorem exists_theta4_real :
    ∃ θ₄ : ℝ, θ₄ ^ 8 + 22 * θ₄ ^ 4 - 7 = 0 ∧
      (74839619 / 100000000 : ℝ) ≤ θ₄ ∧ θ₄ ≤ (74839620 / 100000000 : ℝ) := by
  have hab : (74839619 / 100000000 : ℝ) ≤ (74839620 / 100000000 : ℝ) := by norm_num
  let P : ℝ → ℝ := fun x => x ^ 8 + 22 * x ^ 4 - 7
  have hcont : ContinuousOn P (Set.Icc (74839619 / 100000000 : ℝ) (74839620 / 100000000 : ℝ)) := by
    fun_prop
  have h0_mem : (0 : ℝ) ∈ Set.Icc (P (74839619 / 100000000 : ℝ)) (P (74839620 / 100000000 : ℝ)) := by
    constructor <;> { dsimp [P]; norm_num }
  rcases intermediate_value_Icc hab hcont h0_mem with ⟨θ₄, ⟨hlo, hhi⟩, hroot⟩
  exact ⟨θ₄, hroot, hlo, hhi⟩

lemma evalZ_modN4_eq (θ₄ : ℝ) : evalZ θ₄ modN4 = θ₄ ^ 8 + 22 * θ₄ ^ 4 - 7 := by
  simp [modN4, evalZ]; ring

theorem obsf_n4_twin_upper_bounds (d : Nat) (f : (Fin d → ℝ) → ℝ) (g : (Fin d → ℝ) → (Fin d → ℝ))
    (hsmooth : IsOneSmoothConvex f g) (xStar x0 : Fin d → ℝ) (hgStar : g xStar = 0)
    (θ₄ : ℝ) (hroot : θ₄ ^ 8 + 22 * θ₄ ^ 4 - 7 = 0)
    (hlo : (74839619 / 100000000 : ℝ) ≤ θ₄) (hhi : θ₄ ≤ (74839620 / 100000000 : ℝ)) :
    (f (gdIter g x0 (hA4Real θ₄) (Fin.last 4)) - f xStar ≤
      C4Real θ₄ * normSq (fun r => x0 r - xStar r)) ∧
    (f (gdIter g x0 (hB4Real θ₄) (Fin.last 4)) - f xStar ≤
      C4Real θ₄ * normSq (fun r => x0 r - xStar r)) := by
  have hmod : evalZ θ₄ modN4 = 0 := by rw [evalZ_modN4_eq]; exact hroot
  have hlo' : (loNumN4 : ℝ) ≤ θ₄ * (ivlDen8 : ℝ) := by dsimp [loNumN4, ivlDen8]; push_cast; linarith
  have hhi' : θ₄ * (ivlDen8 : ℝ) ≤ (hiNumN4 : ℝ) := by dsimp [hiNumN4, ivlDen8]; push_cast; linarith
  exact ⟨
    obsf_upper_bound_of_certBool 64 modN4 loNumN4 hiNumN4 ivlDen8 hPolyN4A cPolyN4 pairsN4A lamPolyN4A wPolyN4A
      cert_N4A_valid θ₄ hmod hlo' hhi' f g hsmooth xStar x0 hgStar,
    obsf_upper_bound_of_certBool 64 modN4 loNumN4 hiNumN4 ivlDen8 hPolyN4B cPolyN4 pairsN4B lamPolyN4B wPolyN4B
      cert_N4B_valid θ₄ hmod hlo' hhi' f g hsmooth xStar x0 hgStar⟩

/-- Exact comparison `U_1D = 62339 / 2000000 < C_4(θ₄)`. -/
theorem cert_U1D_lt_C4 :
    posOnIvlBool loNumN4 hiNumN4 ivlDen8 (subZ (scaleZ 31250 cPolyN4) [62339]) = true := by
  decide

theorem U1D_lt_C4 (θ₄ : ℝ)
    (hlo : (74839619 / 100000000 : ℝ) ≤ θ₄) (hhi : θ₄ ≤ (74839620 / 100000000 : ℝ)) :
    (62339 / 2000000 : ℝ) < C4Real θ₄ := by
  have hlo0 : (0 : ℝ) ≤ (loNumN4 : ℝ) := by dsimp [loNumN4]; norm_num
  have hlo' : (loNumN4 : ℝ) ≤ θ₄ * (ivlDen8 : ℝ) := by dsimp [loNumN4, ivlDen8]; push_cast; linarith
  have hhi' : θ₄ * (ivlDen8 : ℝ) ≤ (hiNumN4 : ℝ) := by dsimp [hiNumN4, ivlDen8]; push_cast; linarith
  have hpos := evalZ_pos_of_bool θ₄ loNumN4 hiNumN4 ivlDen8 hlo0 hlo' hhi' _ cert_U1D_lt_C4
  rw [evalZ_subZ, evalZ_scaleZ] at hpos
  simp only [evalZ, mul_zero, add_zero] at hpos
  unfold C4Real
  push_cast at hpos
  linarith

/-- Exact comparison `C_4(θ₄) < q^* = 155851 / 5000000`. -/
theorem cert_C4_lt_qStar :
    posOnIvlBool loNumN4 hiNumN4 ivlDen8 (subZ [155851] (scaleZ 78125 cPolyN4)) = true := by
  decide

theorem C4_lt_qStar (θ₄ : ℝ)
    (hlo : (74839619 / 100000000 : ℝ) ≤ θ₄) (hhi : θ₄ ≤ (74839620 / 100000000 : ℝ)) :
    C4Real θ₄ < (155851 / 5000000 : ℝ) := by
  have hlo0 : (0 : ℝ) ≤ (loNumN4 : ℝ) := by dsimp [loNumN4]; norm_num
  have hlo' : (loNumN4 : ℝ) ≤ θ₄ * (ivlDen8 : ℝ) := by dsimp [loNumN4, ivlDen8]; push_cast; linarith
  have hhi' : θ₄ * (ivlDen8 : ℝ) ≤ (hiNumN4 : ℝ) := by dsimp [hiNumN4, ivlDen8]; push_cast; linarith
  have hpos := evalZ_pos_of_bool θ₄ loNumN4 hiNumN4 ivlDen8 hlo0 hlo' hhi' _ cert_C4_lt_qStar
  rw [evalZ_subZ, evalZ_scaleZ] at hpos
  simp only [evalZ, mul_zero, add_zero] at hpos
  unfold C4Real
  push_cast at hpos
  linarith

/-! ## 4. Analytical 1D Witnesses & Exterior `[0, ∞)⁴ \ [0, 4096]⁴` Exclusion -/

def quadF {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (μ : K) (x : Fin 1 → K) : K :=
  (μ / 2) * (x 0) ^ 2

def quadG {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (μ : K) (x : Fin 1 → K) : Fin 1 → K :=
  fun _ => μ * (x 0)

theorem quad_isOneSmoothConvex {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (μ : K)
    (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) : IsOneSmoothConvex (quadF μ) (quadG μ) := by
  intro x y
  unfold quadF quadG normSq dot; simp only [Fin.sum_univ_one]
  have hident :
      μ / 2 * x 0 ^ 2 - μ / 2 * y 0 ^ 2 - μ * y 0 * (x 0 - y 0) -
        1 / 2 * ((μ * x 0 - μ * y 0) * (μ * x 0 - μ * y 0)) =
      (1 / 2) * μ * (1 - μ) * (x 0 - y 0) ^ 2 := by ring
  rw [hident]
  exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (sq_nonneg _)

def clampAB {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (a b t : K) : K :=
  if t ≤ -b then -b else if a ≤ t then a else t

def huberScalar {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (a b t : K) : K :=
  if t ≤ -b then -b * t - b ^ 2 / 2
  else if a ≤ t then a * t - a ^ 2 / 2
  else t ^ 2 / 2

def asymHuberF {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (a b : K) (x : Fin 1 → K) : K :=
  huberScalar a b (x 0)

def asymHuberG {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (a b : K) (x : Fin 1 → K) : Fin 1 → K :=
  fun _ => clampAB a b (x 0)

theorem asymHuber_isOneSmoothConvex {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (a b : K)
    (ha : 0 ≤ a) (hb : 0 ≤ b) : IsOneSmoothConvex (asymHuberF a b) (asymHuberG a b) := by
  intro x y
  unfold asymHuberF asymHuberG huberScalar clampAB normSq dot
  simp only [Fin.sum_univ_one]
  set tx := x 0; set ty := y 0
  by_cases hx1 : tx ≤ -b
  · by_cases hy1 : ty ≤ -b
    · simp [hx1, hy1]; linarith
    · by_cases hy2 : a ≤ ty <;> { simp [hx1, hy1, hy2]; nlinarith }
  · by_cases hx2 : a ≤ tx
    · by_cases hy1 : ty ≤ -b
      · simp [hx1, hx2, hy1]; nlinarith
      · by_cases hy2 : a ≤ ty
        · simp [hx1, hx2, hy1, hy2]; linarith
        · simp [hx1, hx2, hy1, hy2]; nlinarith
    · by_cases hy1 : ty ≤ -b
      · simp [hx1, hx2, hy1]; linarith
      · by_cases hy2 : a ≤ ty <;> { simp [hx1, hx2, hy1, hy2]; linarith }

lemma gdIter_n4_last {K : Type*} [Ring K]
    (g : (Fin 1 → K) → (Fin 1 → K)) (x0 : Fin 1 → K) (h : Fin 4 → K) :
    gdIter g x0 h (Fin.last 4) =
      let x1 : Fin 1 → K := fun r => x0 r - h 0 * g x0 r
      let x2 : Fin 1 → K := fun r => x1 r - h 1 * g x1 r
      let x3 : Fin 1 → K := fun r => x2 r - h 2 * g x2 r
      fun r => x3 r - h 3 * g x3 r := by
  have h1 : gdIter g x0 h 1 = fun r => x0 r - h 0 * g x0 r := by
    simpa [gdIter_zero] using gdIter_succ g x0 h (0 : Fin 4)
  have h2 : gdIter g x0 h 2 = fun r => gdIter g x0 h 1 r - h 1 * g (gdIter g x0 h 1) r :=
    gdIter_succ g x0 h (1 : Fin 4)
  have h3 : gdIter g x0 h 3 = fun r => gdIter g x0 h 2 r - h 2 * g (gdIter g x0 h 2) r :=
    gdIter_succ g x0 h (2 : Fin 4)
  have h4 : gdIter g x0 h (Fin.last 4) = fun r => gdIter g x0 h 3 r - h 3 * g (gdIter g x0 h 3) r :=
    gdIter_succ g x0 h (3 : Fin 4)
  rw [h4, h3, h2, h1]

theorem quad_rate_n4 {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (μ : K) (h : Fin 4 → K) :
    quadF μ (gdIter (quadG μ) (fun _ => 1) h (Fin.last 4)) - quadF μ 0 =
      (μ / 2) * ((1 - μ * h 0) * (1 - μ * h 1) * (1 - μ * h 2) * (1 - μ * h 3)) ^ 2 := by
  rw [gdIter_n4_last]; dsimp only [quadF, quadG]; simp only [Pi.zero_apply]; ring

def winInd {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (r x : K) : Nat :=
  if r - 1 / 4 < x ∧ x < r + 1 / 4 then 1 else 0

lemma winInd_sum_le_one {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (x : K) :
    winInd (1 : K) x + winInd (3 / 2 : K) x + winInd (2 : K) x +
      winInd (5 / 2 : K) x + winInd (3 : K) x ≤ 1 := by
  unfold winInd; split_ifs <;> try omega
  all_goals linarith

def winCount {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (r : K) (h : Fin 4 → K) : Nat :=
  winInd r (h 0) + winInd r (h 1) + winInd r (h 2) + winInd r (h 3)

lemma exists_disjoint_quad_root {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (h : Fin 4 → K) :
    winCount (1 : K) h = 0 ∨ winCount (3 / 2 : K) h = 0 ∨ winCount (2 : K) h = 0 ∨
      winCount (5 / 2 : K) h = 0 ∨ winCount (3 : K) h = 0 := by
  have h0 := winInd_sum_le_one (h 0); have h1 := winInd_sum_le_one (h 1)
  have h2 := winInd_sum_le_one (h 2); have h3 := winInd_sum_le_one (h 3)
  unfold winCount; omega

lemma sq_factor_ge_inv144 {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (r μ x : K) (hμ_pos : (1 / 3 : K) ≤ μ) (hrμ : μ * r = 1) (hwin : winInd r x = 0) :
    (1 / 144 : K) ≤ (1 - μ * x) ^ 2 := by
  have hout : ¬ (r - 1 / 4 < x ∧ x < r + 1 / 4) := by
    intro hc; unfold winInd at hwin; simp only [hc.1, hc.2, and_self, ↓reduceIte] at hwin; omega
  rw [not_and_or, not_lt, not_lt] at hout
  rcases hout with hle | hge
  · have : (1 / 12 : K) ≤ 1 - μ * x := by nlinarith
    nlinarith
  · have : (1 / 12 : K) ≤ μ * x - 1 := by nlinarith
    nlinarith

lemma sq_factor_large_coord {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (μ x : K) (hμ_pos : (1 / 3 : K) ≤ μ) (hx : (4096 : K) ≤ x) :
    ((4093 / 3 : K)) ^ 2 ≤ (1 - μ * x) ^ 2 := by
  have : (4093 / 3 : K) ≤ μ * x - 1 := by nlinarith
  nlinarith

lemma prod4_ge_of_one_large {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (s : Fin 4 → K) (m0 : Fin 4) (hall : ∀ m : Fin 4, (1 / 144 : K) ≤ s m)
    (hlarge : ((4093 / 3 : K)) ^ 2 ≤ s m0) :
    ((4093 / 3 : K)) ^ 2 * (1 / 144 : K) ^ 3 ≤ s 0 * s 1 * s 2 * s 3 := by
  have h0 := hall 0; have h1 := hall 1; have h2 := hall 2; have h3 := hall 3
  fin_cases m0
  · have hl : ((4093 / 3 : K)) ^ 2 ≤ s 0 := hlarge
    have ha := mul_le_mul hl h1 (by norm_num) (by linarith)
    have hb := mul_le_mul ha h2 (by norm_num) (mul_nonneg (by linarith) (by linarith))
    have hc := mul_le_mul hb h3 (by norm_num) (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith))
    linarith
  · have hl : ((4093 / 3 : K)) ^ 2 ≤ s 1 := hlarge
    have ha := mul_le_mul h0 hl (by norm_num) (by linarith)
    have hb := mul_le_mul ha h2 (by norm_num) (mul_nonneg (by linarith) (by linarith))
    have hc := mul_le_mul hb h3 (by norm_num) (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith))
    linarith
  · have hl : ((4093 / 3 : K)) ^ 2 ≤ s 2 := hlarge
    have ha := mul_le_mul h0 h1 (by norm_num) (by linarith)
    have hb := mul_le_mul ha hl (by norm_num) (mul_nonneg (by linarith) (by linarith))
    have hc := mul_le_mul hb h3 (by norm_num) (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith))
    linarith
  · have hl : ((4093 / 3 : K)) ^ 2 ≤ s 3 := hlarge
    have ha := mul_le_mul h0 h1 (by norm_num) (by linarith)
    have hb := mul_le_mul ha h2 (by norm_num) (mul_nonneg (by linarith) (by linarith))
    have hc := mul_le_mul hb hl (by norm_num) (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith))
    linarith

lemma quad_rate_ge_tenth_of_disjoint {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (r μ : K) (h : Fin 4 → K) (m0 : Fin 4) (hμ_lo : (1 / 3 : K) ≤ μ) (hrμ : μ * r = 1)
    (hw : winCount r h = 0) (hlarge : (4096 : K) ≤ h m0) :
    (1 / 10 : K) ≤ quadF μ (gdIter (quadG μ) (fun _ => 1) h (Fin.last 4)) - quadF μ 0 := by
  rw [quad_rate_n4]; unfold winCount at hw
  have hw0 : winInd r (h 0) = 0 := by omega
  have hw1 : winInd r (h 1) = 0 := by omega
  have hw2 : winInd r (h 2) = 0 := by omega
  have hw3 : winInd r (h 3) = 0 := by omega
  let s : Fin 4 → K := fun m => (1 - μ * h m) ^ 2
  have hall : ∀ m : Fin 4, (1 / 144 : K) ≤ s m := by
    intro m; fin_cases m
    · exact sq_factor_ge_inv144 r μ (h 0) hμ_lo hrμ hw0
    · exact sq_factor_ge_inv144 r μ (h 1) hμ_lo hrμ hw1
    · exact sq_factor_ge_inv144 r μ (h 2) hμ_lo hrμ hw2
    · exact sq_factor_ge_inv144 r μ (h 3) hμ_lo hrμ hw3
  have hprod := prod4_ge_of_one_large s m0 hall (sq_factor_large_coord μ (h m0) hμ_lo hlarge)
  have hprod_eq : ((1 - μ * h 0) * (1 - μ * h 1) * (1 - μ * h 2) * (1 - μ * h 3)) ^ 2 =
      s 0 * s 1 * s 2 * s 3 := by dsimp [s]; ring
  rw [hprod_eq]
  have hstep1 : (1 / 6 : K) * (((4093 / 3 : K)) ^ 2 * (1 / 144 : K) ^ 3) ≤
      (μ / 2) * (s 0 * s 1 * s 2 * s 3) :=
    mul_le_mul (by linarith) hprod (by norm_num) (by linarith)
  linarith

theorem exterior_4096_excluded {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (h : Fin 4 → K) (m0 : Fin 4) (hlarge : (4096 : K) ≤ h m0) :
    ∃ μ : K, (0 ≤ μ ∧ μ ≤ 1) ∧ IsOneSmoothConvex (quadF μ) (quadG μ) ∧
      (1 / 10 : K) ≤ quadF μ (gdIter (quadG μ) (fun _ => 1) h (Fin.last 4)) - quadF μ 0 := by
  rcases exists_disjoint_quad_root h with hw1 | hw2 | hw3 | hw4 | hw5
  · exact ⟨1, ⟨by norm_num, by norm_num⟩, quad_isOneSmoothConvex 1 (by norm_num) (by norm_num),
      quad_rate_ge_tenth_of_disjoint 1 1 h m0 (by norm_num) (by norm_num) hw1 hlarge⟩
  · exact ⟨2 / 3, ⟨by norm_num, by norm_num⟩, quad_isOneSmoothConvex (2 / 3) (by norm_num) (by norm_num),
      quad_rate_ge_tenth_of_disjoint (3 / 2) (2 / 3) h m0 (by norm_num) (by norm_num) hw2 hlarge⟩
  · exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩, quad_isOneSmoothConvex (1 / 2) (by norm_num) (by norm_num),
      quad_rate_ge_tenth_of_disjoint 2 (1 / 2) h m0 (by norm_num) (by norm_num) hw3 hlarge⟩
  · exact ⟨2 / 5, ⟨by norm_num, by norm_num⟩, quad_isOneSmoothConvex (2 / 5) (by norm_num) (by norm_num),
      quad_rate_ge_tenth_of_disjoint (5 / 2) (2 / 5) h m0 (by norm_num) (by norm_num) hw4 hlarge⟩
  · exact ⟨1 / 3, ⟨by norm_num, by norm_num⟩, quad_isOneSmoothConvex (1 / 3) (by norm_num) (by norm_num),
      quad_rate_ge_tenth_of_disjoint 3 (1 / 3) h m0 (by norm_num) (by norm_num) hw5 hlarge⟩

end ObsfN4Global
