/-
Copyright (c) 2026 decomposition.ai lab.
Campaign X-82: Exact Integer Cholesky-SDD & LDL^T Quadratic-Form Positivity Engine.

Zero Mathlib dependencies, zero `sorry`, zero `native_decide`, zero floating-point types.
Proves from first principles in Core Lean 4 (`Init` only) that for any symmetric integer matrix
`M : List (List Int)` and scale `q > 0`, if `R := q * M - Gram(L0)` passes `peelSdd` (confirming
symmetry, square dimensions, and non-negative diagonal dominance `R_ii >= sum_{j != i} |R_ij|`),
then `0 <= quadForm M x` for every integer vector `x : List Int`.
-/

namespace X82SpinBounds

/-- Standard integer inner product of two integer lists (truncating to the shorter list). -/
def dot : List Int → List Int → Int
  | a :: as, b :: bs => a * b + dot as bs
  | _, _ => 0

/-- Matrix-vector product `[dot row x | row <- M]`. -/
def matVec (M : List (List Int)) (x : List Int) : List Int :=
  M.map (fun row => dot row x)

/-- Quadratic form `x^T M x = dot x (matVec M x)`. -/
def quadForm (M : List (List Int)) (x : List Int) : Int :=
  dot x (matVec M x)

/-- Absolute value on `Int`. -/
def absInt (z : Int) : Int :=
  if 0 ≤ z then z else -z

/-- Sum of `absInt` across an integer list. -/
def sumAbs : List Int → Int
  | [] => 0
  | z :: zs => absInt z + sumAbs zs

/-- Pointwise vector addition, extending by the remaining tail when lengths differ. -/
def addVecExt : List Int → List Int → List Int
  | a :: as, b :: bs => (a + b) :: addVecExt as bs
  | [], bs => bs
  | as, [] => as

/-- Scalar multiplication of an integer list. -/
def scaleVec (c : Int) : List Int → List Int
  | [] => []
  | a :: as => (c * a) :: scaleVec c as

/-- Linear combination `sum_i x_i * rows_i`. -/
def linCombRows : List Int → List (List Int) → List Int
  | x :: xs, r :: rs => addVecExt (scaleVec x r) (linCombRows xs rs)
  | _, _ => []

/-- Euclidean squared norm `sum_k v_k^2` of an integer list. -/
def normSq : List Int → Int
  | [] => 0
  | v :: vs => v * v + normSq vs

/-- Weighted squared sum `sum_i w_i * x_i^2`. -/
def diagQuad : List Int → List Int → Int
  | w :: ws, x :: xs => w * (x * x) + diagQuad ws xs
  | _, _ => 0

/-- Add `absInt r_i` pointwise to `adj_i`. -/
def zipAddAbs : List Int → List Int → List Int
  | a :: as, r :: rs => (a + absInt r) :: zipAddAbs as rs
  | _, _ => []

/-- Extract the first column and remaining submatrix of `rows`, failing if any row is empty. -/
def splitFirstCol : List (List Int) → Option (List Int × List (List Int))
  | [] => some ([], [])
  | [] :: _ => none
  | (c :: cs) :: rest =>
      match splitFirstCol rest with
      | none => none
      | some (col, sub) => some (c :: col, cs :: sub)

/-- Fuel-bounded recursive symmetric diagonally dominant (SDD) validator with column-abs adjustments `adj`. -/
def peelSddAux : Nat → List Int → List (List Int) → Bool
  | 0, [], [] => true
  | 0, _, _ => false
  | fuel + 1, a0 :: adj', (d :: r) :: rows =>
      if adj'.length != r.length then false
      else
        match splitFirstCol rows with
        | none => false
        | some (col, sub) =>
            decide (col = r) && decide (sumAbs r ≤ d - a0) && peelSddAux fuel (zipAddAbs adj' r) sub
  | _ + 1, _, _ => false

/-- Top-level SDD check on `R : List (List Int)`. -/
def peelSdd (R : List (List Int)) : Bool :=
  peelSddAux R.length (List.replicate R.length 0) R

/-- Build `R_ij = q * M_ij - dot (L0_i) (L0_j)` row by row while checking row/list lengths. -/
def subScaledGramRow (q : Int) (r0 : List Int) : List Int → List (List Int) → Option (List Int)
  | [], [] => some []
  | m :: ms, rj :: rjs =>
      match subScaledGramRow q r0 ms rjs with
      | none => none
      | some rest => some ((q * m - dot r0 rj) :: rest)
  | _, _ => none

def subScaledGramAux (q : Int) (allL0 : List (List Int)) :
    List (List Int) → List (List Int) → Option (List (List Int))
  | [], [] => some []
  | mRow :: mRows, lRow :: lRows =>
      match subScaledGramRow q lRow mRow allL0, subScaledGramAux q allL0 mRows lRows with
      | some rRow, some rRest => some (rRow :: rRest)
      | _, _ => none
  | _, _ => none

/-- Full integer Cholesky + SDD PSD certificate checker:
    checks `0 < q` and `q * M - Gram(L0)` is square, symmetric, and diagonally dominant. -/
def checkCholeskySdd (q : Int) (M L0 : List (List Int)) : Bool :=
  decide (0 < q) &&
  decide (M.length = L0.length) &&
  match subScaledGramAux q L0 M L0 with
  | none => false
  | some R => peelSdd R

/-! ### Elementary `Int` Algebraic Lemmas (Zero Mathlib) -/

theorem int_sq_nonneg (z : Int) : 0 ≤ z * z := by
  by_cases hz : 0 ≤ z
  · exact Int.mul_nonneg hz hz
  · have hnz : 0 ≤ -z := by omega
    have hp : 0 ≤ (-z) * (-z) := Int.mul_nonneg hnz hnz
    rw [Int.neg_mul_neg] at hp
    exact hp

theorem normSq_nonneg (v : List Int) : 0 ≤ normSq v := by
  induction v with
  | nil => simp [normSq]
  | cons a as ih =>
      simp only [normSq]
      have h1 : 0 ≤ a * a := int_sq_nonneg a
      omega

theorem nonneg_of_pos_mul_nonneg {q x : Int} (hq : 0 < q) (h : 0 ≤ q * x) : 0 ≤ x := by
  by_cases hx : 0 ≤ x
  · exact hx
  · have hnx : 0 < -x := by omega
    have hp : 0 < q * (-x) := Int.mul_pos hq hnx
    rw [Int.mul_neg] at hp
    omega

theorem dot_comm (u v : List Int) : dot u v = dot v u := by
  induction u generalizing v with
  | nil =>
      cases v <;> simp [dot]
  | cons a as ih =>
      cases v with
      | nil => simp [dot]
      | cons b bs =>
          simp only [dot, Int.mul_comm a b, ih bs]

theorem dot_nil_right (u : List Int) : dot u [] = 0 := by
  cases u <;> rfl

theorem dot_self_eq_normSq (u : List Int) : dot u u = normSq u := by
  induction u with
  | nil => rfl
  | cons a as ih => simp [dot, normSq, ih]

theorem dot_scale_left (c : Int) (u v : List Int) : dot (scaleVec c u) v = c * dot u v := by
  induction u generalizing v with
  | nil =>
      simp [scaleVec, dot, Int.mul_zero]
  | cons a as ih =>
      cases v with
      | nil => simp [scaleVec, dot, Int.mul_zero]
      | cons b bs =>
          simp only [scaleVec, dot, ih bs, Int.mul_add, Int.mul_assoc]

theorem dot_scale_right (c : Int) (u v : List Int) : dot u (scaleVec c v) = c * dot u v := by
  rw [dot_comm, dot_scale_left, dot_comm]

theorem dot_addVecExt_left (u1 u2 v : List Int) :
    dot (addVecExt u1 u2) v = dot u1 v + dot u2 v := by
  induction u1 generalizing u2 v with
  | nil =>
      simp [addVecExt, dot]
  | cons a1 as1 ih =>
      cases u2 with
      | nil =>
          simp [addVecExt, dot]
      | cons a2 as2 =>
          cases v with
          | nil => simp [addVecExt, dot]
          | cons b bs =>
              simp only [addVecExt, dot, ih as2 bs, Int.add_mul]
              omega

theorem dot_addVecExt_right (v u1 u2 : List Int) :
    dot v (addVecExt u1 u2) = dot v u1 + dot v u2 := by
  rw [dot_comm, dot_addVecExt_left, dot_comm u1 v, dot_comm u2 v]

theorem normSq_addVecExt (u v : List Int) :
    normSq (addVecExt u v) = normSq u + 2 * dot u v + normSq v := by
  induction u generalizing v with
  | nil =>
      simp [addVecExt, normSq, dot]
  | cons a as ih =>
      cases v with
      | nil =>
          simp [addVecExt, normSq, dot]
      | cons b bs =>
          simp only [addVecExt, normSq, dot, ih bs]
          have hab : (a + b) * (a + b) = a * a + 2 * (a * b) + b * b := by
            rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm b a]
            omega
          rw [hab]
          omega

theorem normSq_scaleVec (c : Int) (u : List Int) :
    normSq (scaleVec c u) = (c * c) * normSq u := by
  induction u with
  | nil =>
      simp [scaleVec, normSq, Int.mul_zero]
  | cons a as ih =>
      simp only [scaleVec, normSq, ih, Int.mul_add]
      have hsq : (c * a) * (c * a) = (c * c) * (a * a) := by
        rw [Int.mul_assoc, Int.mul_left_comm a c a, ← Int.mul_assoc]
      rw [hsq]

/-! ### SDD Peeling Soundness (`peelSdd R = true → 0 ≤ quadForm R x`) -/

theorem abs_pair_sos_nonneg (r a b : Int) :
    0 ≤ absInt r * (a * a) + 2 * (r * (a * b)) + absInt r * (b * b) := by
  unfold absInt
  split
  · next hr =>
      have hid : r * (a * a) + 2 * (r * (a * b)) + r * (b * b) = r * ((a + b) * (a + b)) := by
        have hab : (a + b) * (a + b) = a * a + (a * b + b * a) + b * b := by
          rw [Int.add_mul, Int.mul_add, Int.mul_add]
          omega
        rw [hab, Int.mul_comm b a, Int.mul_add, Int.mul_add, Int.mul_add]
        omega
      rw [hid]
      exact Int.mul_nonneg hr (int_sq_nonneg (a + b))
  · next hr =>
      have hnr : 0 ≤ -r := by omega
      have hid : (-r) * (a * a) + 2 * (r * (a * b)) + (-r) * (b * b) = (-r) * ((a - b) * (a - b)) := by
        have hab : a - b = a + (-b) := by omega
        have hsq : (a + (-b)) * (a + (-b)) = a * a + 2 * (a * (-b)) + (-b) * (-b) := by
          rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm (-b) a]
          omega
        have hnb : (-b) * (-b) = b * b := Int.neg_mul_neg b b
        have hnab : a * (-b) = -(a * b) := Int.mul_neg a b
        rw [hab, hsq, hnb, hnab, Int.mul_add, Int.mul_add]
        have hm1 : (-r) * (2 * -(a * b)) = 2 * (r * (a * b)) := by
          rw [Int.neg_mul, Int.mul_left_comm r 2 (-(a * b)), Int.mul_neg]
          omega
        rw [hm1]
      rw [hid]
      exact Int.mul_nonneg hnr (int_sq_nonneg (a - b))

def pairSosSum (x0 : Int) : List Int → List Int → Int
  | r :: rs, x :: xs =>
      (absInt r * (x0 * x0) + 2 * (r * (x0 * x)) + absInt r * (x * x)) + pairSosSum x0 rs xs
  | _, _ => 0

theorem pairSosSum_nonneg (x0 : Int) (rs xs : List Int) : 0 ≤ pairSosSum x0 rs xs := by
  induction rs generalizing xs with
  | nil => simp [pairSosSum]
  | cons r rest ih =>
      cases xs with
      | nil => simp [pairSosSum]
      | cons x xs' =>
          simp only [pairSosSum]
          have h1 := abs_pair_sos_nonneg r x0 x
          have h2 := ih xs'
          omega

theorem sumAbs_nonneg (rs : List Int) : 0 ≤ sumAbs rs := by
  induction rs with
  | nil => simp [sumAbs]
  | cons u us ih =>
      simp only [sumAbs]
      have hu : 0 ≤ absInt u := by unfold absInt; split <;> omega
      omega

theorem pairSosSum_expand (x0 : Int) (rs xs : List Int) :
    pairSosSum x0 rs xs ≤
      sumAbs rs * (x0 * x0) + 2 * (x0 * dot rs xs) + diagQuad (rs.map absInt) xs := by
  induction rs generalizing xs with
  | nil =>
      simp [pairSosSum, sumAbs, dot, diagQuad]
  | cons r rest ih =>
      cases xs with
      | nil =>
          simp only [pairSosSum, sumAbs, dot, diagQuad, List.map, Int.add_mul]
          have har : 0 ≤ absInt r := by unfold absInt; split <;> omega
          have h0 : 0 ≤ absInt r * (x0 * x0) := Int.mul_nonneg har (int_sq_nonneg x0)
          have hrest : 0 ≤ sumAbs rest * (x0 * x0) := Int.mul_nonneg (sumAbs_nonneg rest) (int_sq_nonneg x0)
          omega
      | cons x xs' =>
          simp only [pairSosSum, sumAbs, dot, diagQuad, List.map, Int.add_mul, Int.mul_add]
          have hrec := ih xs'
          have hmid : r * (x0 * x) = x0 * (r * x) := by
            rw [← Int.mul_assoc, Int.mul_comm r x0, Int.mul_assoc]
          rw [hmid]
          omega

theorem diagQuad_zipAddAbs (adj r xs : List Int) (hlen : adj.length = r.length) :
    diagQuad (zipAddAbs adj r) xs = diagQuad adj xs + diagQuad (r.map absInt) xs := by
  induction adj generalizing r xs with
  | nil =>
      cases r with
      | nil => simp [zipAddAbs, diagQuad]
      | cons _ _ => cases hlen
  | cons a as ih =>
      cases r with
      | nil => cases hlen
      | cons rv rs =>
          cases xs with
          | nil => simp [zipAddAbs, diagQuad]
          | cons x xs' =>
              simp only [zipAddAbs, diagQuad, List.map, Int.add_mul]
              have hlen' : as.length = rs.length := Nat.succ.inj hlen
              rw [ih rs xs' hlen']
              omega

theorem splitFirstCol_matVec {rows : List (List Int)} {col : List Int} {sub : List (List Int)}
    (hs : splitFirstCol rows = some (col, sub)) (x0 : Int) (xs : List Int) :
    matVec rows (x0 :: xs) = addVecExt (scaleVec x0 col) (matVec sub xs) ∧
    col.length = sub.length := by
  induction rows generalizing col sub with
  | nil =>
      simp [splitFirstCol] at hs
      rcases hs with ⟨rfl, rfl⟩
      simp [matVec, scaleVec, addVecExt]
  | cons row rest ih =>
      cases row with
      | nil => simp [splitFirstCol] at hs
      | cons c cs =>
          simp only [splitFirstCol] at hs
          cases hrest : splitFirstCol rest with
          | none => simp [hrest] at hs
          | some pair =>
              rcases pair with ⟨col', sub'⟩
              simp only [hrest, Option.some.injEq, Prod.mk.injEq] at hs
              rcases hs with ⟨rfl, rfl⟩
              obtain ⟨hmv, hlen⟩ := ih hrest
              refine ⟨?_, ?_⟩
              · simp only [matVec, List.map, dot, scaleVec, addVecExt, Int.mul_comm c x0]
                unfold matVec at hmv
                rw [hmv]
              · simp [hlen]

theorem peelSddAux_sound (fuel : Nat) :
    ∀ (adj : List Int) (R : List (List Int)) (x : List Int),
      peelSddAux fuel adj R = true → diagQuad adj x ≤ quadForm R x := by
  induction fuel with
  | zero =>
      intro adj R x hp
      cases adj with
      | nil =>
          cases R with
          | nil => simp [diagQuad, quadForm, matVec, dot]
          | cons _ _ => cases hp
      | cons _ _ => cases hp
  | succ k ih =>
      intro adj R x hp
      cases adj with
      | nil => cases hp
      | cons a0 adj' =>
          cases R with
          | nil => cases hp
          | cons row0 rows =>
              cases row0 with
              | nil => cases hp
              | cons d r =>
                  simp only [peelSddAux] at hp
                  by_cases hlen : adj'.length != r.length
                  · simp [hlen] at hp
                  · simp only [hlen, Bool.false_eq_true, ↓reduceIte] at hp
                    have hlen_eq : adj'.length = r.length := by
                      revert hlen; simp
                    cases hsp : splitFirstCol rows with
                    | none => simp [hsp] at hp
                    | some pair =>
                        rcases pair with ⟨col, sub⟩
                        simp only [hsp, Bool.and_eq_true, decide_eq_true_eq] at hp
                        rcases hp with ⟨⟨hcol_eq, hd_dom⟩, hsub_ok⟩
                        subst hcol_eq
                        cases x with
                        | nil => simp [diagQuad, quadForm, dot]
                        | cons x0 xs =>
                            have ⟨hmv, _⟩ := splitFirstCol_matVec hsp x0 xs
                            unfold matVec at hmv
                            simp only [diagQuad, quadForm, matVec, List.map, dot]
                            rw [hmv, dot_addVecExt_right, dot_scale_right]
                            have hih := ih (zipAddAbs adj' col) sub xs hsub_ok
                            rw [diagQuad_zipAddAbs adj' col xs hlen_eq] at hih
                            change diagQuad adj' xs + diagQuad (col.map absInt) xs ≤ quadForm sub xs at hih
                            unfold quadForm matVec at hih
                            have hsos_nn := pairSosSum_nonneg x0 col xs
                            have hsos_ub := pairSosSum_expand x0 col xs
                            have hd0 : 0 ≤ d - a0 - sumAbs col := by omega
                            have hd_sq : 0 ≤ (d - a0 - sumAbs col) * (x0 * x0) :=
                              Int.mul_nonneg hd0 (int_sq_nonneg x0)
                            have hd_exp : (d - a0 - sumAbs col) * (x0 * x0) =
                                d * (x0 * x0) - a0 * (x0 * x0) - sumAbs col * (x0 * x0) := by
                              rw [Int.sub_mul, Int.sub_mul]
                            have hx0d : x0 * (d * x0 + dot col xs) = d * (x0 * x0) + x0 * dot col xs := by
                              rw [Int.mul_add, ← Int.mul_assoc, Int.mul_comm x0 d, Int.mul_assoc]
                            have hdot_sym : dot xs col = dot col xs := dot_comm xs col
                            rw [hx0d, hdot_sym]
                            omega

theorem diagQuad_replicate_zero (n : Nat) (x : List Int) :
    diagQuad (List.replicate n 0) x = 0 := by
  induction n generalizing x with
  | zero => simp [List.replicate, diagQuad]
  | succ k ih =>
      cases x with
      | nil => simp [List.replicate, diagQuad]
      | cons x0 xs => simp [List.replicate, diagQuad, ih xs]

theorem peelSdd_sound {R : List (List Int)} (hp : peelSdd R = true) (x : List Int) :
    0 ≤ quadForm R x := by
  have h := peelSddAux_sound R.length (List.replicate R.length 0) R x hp
  rw [diagQuad_replicate_zero] at h
  exact h

/-! ### Gram Subtract Relation (`q * quadForm M x = normSq (linCombRows x L0) + quadForm R x`) -/

theorem subScaledGramRow_dot (q : Int) (r0 mRow : List Int) :
    ∀ (allL0 : List (List Int)) (rRow x : List Int),
      subScaledGramRow q r0 mRow allL0 = some rRow →
      dot rRow x = q * dot mRow x - dot r0 (linCombRows x allL0) := by
  induction mRow with
  | nil =>
      intro allL0 rRow x h
      cases allL0 with
      | nil =>
          simp only [subScaledGramRow, Option.some.injEq] at h
          subst h
          simp [dot, linCombRows, dot_nil_right]
      | cons _ _ => simp [subScaledGramRow] at h
  | cons m ms ih =>
      intro allL0 rRow x h
      cases allL0 with
      | nil => simp [subScaledGramRow] at h
      | cons rj rjs =>
          simp only [subScaledGramRow] at h
          cases hrec : subScaledGramRow q r0 ms rjs with
          | none => simp [hrec] at h
          | some rest =>
              simp only [hrec, Option.some.injEq] at h
              subst h
              cases x with
              | nil =>
                  simp [dot, linCombRows, dot_nil_right]
              | cons x0 xs =>
                  have hsub := ih rjs rest xs hrec
                  simp only [dot, linCombRows, dot_addVecExt_right, dot_scale_right]
                  rw [hsub, Int.sub_mul, Int.mul_add]
                  have hqm : q * m * x0 = q * (m * x0) := Int.mul_assoc q m x0
                  have hdr : dot r0 rj * x0 = x0 * dot r0 rj := Int.mul_comm (dot r0 rj) x0
                  omega

theorem dot_map_add_linComb (xs : List Int) (rs : List (List Int)) (x0 : Int) (r0 v : List Int) :
    dot xs (rs.map (fun r => x0 * dot r r0 + dot r v)) =
    x0 * dot r0 (linCombRows xs rs) + dot xs (rs.map (fun r => dot r v)) := by
  induction xs generalizing rs with
  | nil =>
      simp [dot, linCombRows]
  | cons x1 xs' ih =>
      cases rs with
      | nil =>
          simp [linCombRows, dot_nil_right]
      | cons r1 rs' =>
          simp only [List.map, dot, linCombRows, dot_addVecExt_right, dot_scale_right]
          have hsub := ih rs'
          rw [Int.mul_add, Int.mul_add]
          have hc1 : x1 * (x0 * dot r1 r0) = x0 * (x1 * dot r0 r1) := by
            rw [dot_comm r1 r0, ← Int.mul_assoc, Int.mul_comm x1 x0, Int.mul_assoc]
          omega

theorem normSq_linCombRows (x : List Int) (L0 : List (List Int)) :
    dot x (L0.map (fun r0 => dot r0 (linCombRows x L0))) = normSq (linCombRows x L0) := by
  induction x generalizing L0 with
  | nil =>
      simp [dot, linCombRows, normSq]
  | cons x0 xs ih =>
      cases L0 with
      | nil =>
          simp [dot, linCombRows, normSq]
      | cons r0 rs =>
          simp only [List.map, dot, linCombRows, normSq_addVecExt, normSq_scaleVec,
                     dot_addVecExt_right, dot_scale_right]
          have hmap := dot_map_add_linComb xs rs x0 r0 (linCombRows xs rs)
          have hrec := ih rs
          rw [hmap, hrec]
          have h1 : x0 * (x0 * dot r0 r0 + dot r0 (linCombRows xs rs)) =
              (x0 * x0) * normSq r0 + x0 * dot r0 (linCombRows xs rs) := by
            rw [Int.mul_add, dot_self_eq_normSq, Int.mul_assoc]
          have h2 : dot (scaleVec x0 r0) (linCombRows xs rs) = x0 * dot r0 (linCombRows xs rs) :=
            dot_scale_left x0 r0 (linCombRows xs rs)
          omega

theorem subScaledGramAux_rows_dot (q : Int) (allL0 : List (List Int)) (x : List Int) :
    ∀ (mRows lRows rRows : List (List Int)) (xs : List Int),
      subScaledGramAux q allL0 mRows lRows = some rRows →
      dot xs (rRows.map (fun row => dot row x)) =
        q * dot xs (mRows.map (fun row => dot row x)) -
        dot xs (lRows.map (fun r0 => dot r0 (linCombRows x allL0))) := by
  intro mRows
  induction mRows with
  | nil =>
      intro lRows rRows xs h
      cases lRows with
      | nil =>
          simp only [subScaledGramAux, Option.some.injEq] at h
          subst h
          simp [dot]
      | cons _ _ => simp [subScaledGramAux] at h
  | cons mr mrs ih =>
      intro lRows rRows xs h
      cases lRows with
      | nil => simp [subScaledGramAux] at h
      | cons lr lrs =>
          simp only [subScaledGramAux] at h
          cases ha : subScaledGramRow q lr mr allL0 with
          | none => simp [ha] at h
          | some rr =>
              cases hb : subScaledGramAux q allL0 mrs lrs with
              | none => simp [ha, hb] at h
              | some rrs =>
                  simp only [ha, hb, Option.some.injEq] at h
                  subst h
                  cases xs with
                  | nil => simp [dot]
                  | cons x1 xs' =>
                      simp only [List.map, dot]
                      have h1 := subScaledGramRow_dot q lr mr allL0 rr x ha
                      have h2 := ih lrs rrs xs' hb
                      rw [h1, h2, Int.mul_sub, Int.mul_add]
                      have hq1 : x1 * (q * dot mr x) = q * (x1 * dot mr x) := by
                        rw [← Int.mul_assoc, Int.mul_comm x1 q, Int.mul_assoc]
                      omega

theorem subScaledGramAux_quadForm (q : Int) (allL0 M L0 R : List (List Int))
    (h : subScaledGramAux q allL0 M L0 = some R) (x : List Int) :
    quadForm R x = q * quadForm M x - dot x (L0.map (fun r0 => dot r0 (linCombRows x allL0))) := by
  unfold quadForm matVec
  exact subScaledGramAux_rows_dot q allL0 x M L0 R x h

/-- **Main Algebraic PSD Soundness Theorem (`0 sorry`, `0 native_decide`):**
    If `checkCholeskySdd q M L0 = true`, then `0 ≤ quadForm M x` for every `x : List Int`. -/
theorem quadForm_nonneg_of_checkCholeskySdd {q : Int} {M L0 : List (List Int)}
    (hcert : checkCholeskySdd q M L0 = true) (x : List Int) :
    0 ≤ quadForm M x := by
  unfold checkCholeskySdd at hcert
  cases hsub : subScaledGramAux q L0 M L0 with
  | none => simp [hsub] at hcert
  | some R =>
      simp only [hsub, Bool.and_eq_true, decide_eq_true_eq] at hcert
      rcases hcert with ⟨⟨hq, _⟩, hsdd⟩
      have hR_nn : 0 ≤ quadForm R x := peelSdd_sound hsdd x
      have hId := subScaledGramAux_quadForm q L0 M L0 R hsub x
      rw [normSq_linCombRows] at hId
      have hL_nn : 0 ≤ normSq (linCombRows x L0) := normSq_nonneg (linCombRows x L0)
      have hqM : 0 ≤ q * quadForm M x := by omega
      exact nonneg_of_pos_mul_nonneg hq hqM

end X82SpinBounds
