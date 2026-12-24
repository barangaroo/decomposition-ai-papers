import ObsfN4Global.AlgebraicN4
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.List.Perm.Basic

/-!
# Unconditional 1D-vs-5D Separation Engine (`Theorem B`) in Lean 4

Provides the completely self-contained, pure-integer kernel checker and soundness proofs
for the 360-cell 1D Performance Estimation Problem at `h_1D = (160277, 141421, 300522, 149869)/10^5`
with upper bound `U_1D = 62339 / 2000000 < C_4^{OBS-F}`.

No external interpolation theorem is assumed: everything follows directly from `IsOneSmoothConvex`
on `Fin 1 → ℝ`.
-/

namespace ObsfN4Global

open scoped BigOperators

/-! ## 1. Pure-Integer List Quadratic Forms & Division-Free Schur PD Checker -/

def rowDot {K : Type*} [CommRing K] : List Int → List K → K
  | [], _ => 0
  | _, [] => 0
  | a :: as, x :: xs => (a : K) * x + rowDot as xs

def quadFormList {K : Type*} [CommRing K] (A : List (List Int)) (y : List K) : K :=
  (y.zip A).foldr (fun p acc => p.1 * rowDot p.2 y + acc) 0

def vecAdd (u v : List Int) : List Int := List.zipWith (· + ·) u v
def vecSub (u v : List Int) : List Int := List.zipWith (· - ·) u v
def vecScale (s : Int) (u : List Int) : List Int := u.map (s * ·)

lemma rowDot_vecAdd {K : Type*} [CommRing K] (u v : List Int) (y : List K)
    (hu : u.length = y.length) (hv : v.length = y.length) :
    rowDot (vecAdd u v) y = rowDot u y + rowDot v y := by
  induction u generalizing v y with
  | nil =>
      cases y with
      | nil => cases v <;> simp [vecAdd, rowDot]
      | cons _ _ => simp at hu
  | cons a as ih =>
      cases y with
      | nil => simp at hu
      | cons x xs =>
          cases v with
          | nil => simp at hv
          | cons b bs =>
              simp only [List.length_cons, Nat.succ.injEq] at hu hv
              unfold vecAdd
              simp only [List.zipWith_cons_cons, rowDot, Int.cast_add]
              rw [show List.zipWith (· + ·) as bs = vecAdd as bs from rfl, ih bs xs hu hv]
              ring

lemma rowDot_vecSub {K : Type*} [CommRing K] (u v : List Int) (y : List K)
    (hu : u.length = y.length) (hv : v.length = y.length) :
    rowDot (vecSub u v) y = rowDot u y - rowDot v y := by
  induction u generalizing v y with
  | nil =>
      cases y with
      | nil => cases v <;> simp [vecSub, rowDot]
      | cons _ _ => simp at hu
  | cons a as ih =>
      cases y with
      | nil => simp at hu
      | cons x xs =>
          cases v with
          | nil => simp at hv
          | cons b bs =>
              simp only [List.length_cons, Nat.succ.injEq] at hu hv
              unfold vecSub
              simp only [List.zipWith_cons_cons, rowDot, Int.cast_sub]
              rw [show List.zipWith (· - ·) as bs = vecSub as bs from rfl, ih bs xs hu hv]
              ring

lemma rowDot_vecScale {K : Type*} [CommRing K] (s : Int) (u : List Int) (y : List K) :
    rowDot (vecScale s u) y = (s : K) * rowDot u y := by
  induction u generalizing y with
  | nil => simp [vecScale, rowDot]
  | cons a as ih =>
      cases y with
      | nil => simp [vecScale, rowDot]
      | cons x xs =>
          unfold vecScale
          simp only [List.map_cons, rowDot, Int.cast_mul]
          rw [show List.map (s * ·) as = vecScale s as from rfl, ih xs]
          ring

/-- One division-free Schur complement step: `A'_{ij} = p * A_{ij} - rTail_i * rTail_j`. -/
def schurRows (p : Int) (rTail : List Int) (rs : List (List Int)) : List (List Int) :=
  (rTail.zip rs).map fun q =>
    (rTail.zip q.2.tail).map fun r => p * r.2 - q.1 * r.1

/-- Recursive executable integer PD checker (checks symmetry, squareness, and positive Schur pivots). -/
def checkPdListAux : Nat → List (List Int) → Bool
  | 0, [] => true
  | 0, _ => false
  | _ + 1, [] => false
  | _ + 1, [] :: _ => false
  | n + 1, (p :: rTail) :: rs =>
      decide (0 < p) &&
      decide (rTail.length = n) &&
      decide (rs.length = n) &&
      decide (rs.map (fun row => row.headD 0) = rTail) &&
      rs.all (fun row => decide (row.length = n + 1)) &&
      checkPdListAux n (schurRows p rTail rs)

def checkPdList (A : List (List Int)) : Bool := checkPdListAux A.length A

lemma rowDot_schurRow {K : Type*} [CommRing K] (p ai : Int) (rTail rowTail : List Int) (xs : List K)
    (hr : rTail.length = xs.length) (hrow : rowTail.length = xs.length) :
    rowDot ((rTail.zip rowTail).map fun r => p * r.2 - ai * r.1) xs =
      (p : K) * rowDot rowTail xs - (ai : K) * rowDot rTail xs := by
  induction rTail generalizing rowTail xs with
  | nil =>
      cases xs with
      | nil => cases rowTail <;> simp [rowDot]
      | cons _ _ => simp at hr
  | cons aj ajs ih =>
      cases xs with
      | nil => simp at hr
      | cons x xs' =>
          cases rowTail with
          | nil => simp at hrow
          | cons b bs =>
              simp only [List.length_cons, Nat.succ.injEq] at hr hrow
              simp only [List.zip_cons_cons, List.map_cons, rowDot, Int.cast_sub, Int.cast_mul,
                         ih bs xs' hr hrow]
              ring

lemma foldr_zip_schur {K : Type*} [CommRing K] (p : Int) (rTail : List Int) (rs : List (List Int))
    (x0 : K) (xs : List K)
    (hr : rTail.length = xs.length)
    (hrs : rs.length = xs.length)
    (hhead : rs.map (fun row => row.headD 0) = rTail)
    (hrowlen : ∀ row ∈ rs, row.length = xs.length + 1) :
    (p : K) * ((xs.zip rs).foldr (fun q acc => q.1 * rowDot q.2 (x0 :: xs) + acc) 0) =
      (p : K) * x0 * rowDot rTail xs +
        (rowDot rTail xs) ^ 2 +
        quadFormList (schurRows p rTail rs) xs := by
  -- Prove by a clean auxiliary sum over (xs, rTail, rs) of equal length!
  have haux : ∀ (ys : List K) (as : List Int) (rows : List (List Int)),
      as.length = ys.length →
      rows.length = ys.length →
      rows.map (fun row => row.headD 0) = as →
      (∀ row ∈ rows, row.length = xs.length + 1) →
      (p : K) * ((ys.zip rows).foldr (fun q acc => q.1 * rowDot q.2 (x0 :: xs) + acc) 0) =
        (p : K) * x0 * rowDot as ys +
          rowDot as ys * rowDot rTail xs +
          (ys.zip ((as.zip rows).map fun q =>
            (rTail.zip q.2.tail).map fun r => p * r.2 - q.1 * r.1)).foldr
              (fun q acc => q.1 * rowDot q.2 xs + acc) 0 := by
    intro ys
    induction ys with
    | nil =>
        intro as rows ha hrw _ _
        cases as with
        | cons _ _ => simp at ha
        | nil =>
            cases rows with
            | cons _ _ => simp at hrw
            | nil => simp [rowDot]
    | cons y ys' ih =>
        intro as rows ha hrw hh hrl
        cases as with
        | nil => simp at ha
        | cons a as' =>
            cases rows with
            | nil => simp at hrw
            | cons row rows' =>
                simp only [List.length_cons, Nat.succ.injEq] at ha hrw
                simp only [List.map_cons, List.cons.injEq] at hh
                have hrow_len : row.length = xs.length + 1 := hrl row List.mem_cons_self
                cases row with
                | nil => simp at hrow_len
                | cons h0 rt =>
                    simp only [List.headD_cons] at hh
                    rcases hh with ⟨hh1, hh2⟩
                    subst hh1
                    simp only [List.length_cons, Nat.succ.injEq] at hrow_len
                    have hrl' : ∀ r ∈ rows', r.length = xs.length + 1 := fun r hr' =>
                      hrl r (List.mem_cons_of_mem _ hr')
                    have hih := ih as' rows' ha hrw hh2 hrl'
                    simp only [List.zip_cons_cons, List.map_cons, List.foldr_cons, List.tail_cons,
                               rowDot]
                    rw [rowDot_schurRow p h0 rTail rt xs hr hrow_len, mul_add, hih]
                    ring
  have hmain := haux xs rTail rs hr hrs hhead hrowlen
  unfold quadFormList schurRows
  rw [sq]
  exact hmain

theorem quadFormList_nonneg_of_checkPdList {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (n : Nat) (A : List (List Int)) (hpd : checkPdListAux n A = true)
    (y : List K) (hlen : y.length = n) :
    (0 : K) ≤ quadFormList A y := by
  induction n generalizing A y with
  | zero =>
      cases A with
      | nil => simp [quadFormList]
      | cons _ _ => simp [checkPdListAux] at hpd
  | succ n ih =>
      cases A with
      | nil => simp [checkPdListAux] at hpd
      | cons r0 rs =>
          cases r0 with
          | nil => simp [checkPdListAux] at hpd
          | cons p rTail =>
              cases y with
              | nil => simp at hlen
              | cons x0 xs =>
                  simp only [List.length_cons, Nat.succ.injEq] at hlen
                  unfold checkPdListAux at hpd
                  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hpd
                  rcases hpd with ⟨⟨⟨⟨⟨hp_pos, hrTail_len⟩, hrs_len⟩, hhead⟩, hrowlen⟩, hrec⟩
                  have hih := ih (schurRows p rTail rs) hrec xs hlen
                  have hschur := foldr_zip_schur p rTail rs x0 xs (by omega) (by omega) hhead
                    (fun row hr => by rw [hlen]; exact hrowlen row hr)
                  have hqf : quadFormList ((p :: rTail) :: rs) (x0 :: xs) =
                      x0 * ((p : K) * x0 + rowDot rTail xs) +
                        (xs.zip rs).foldr (fun q acc => q.1 * rowDot q.2 (x0 :: xs) + acc) 0 := by
                    simp [quadFormList, rowDot]
                  have hscale : (p : K) * quadFormList ((p :: rTail) :: rs) (x0 :: xs) =
                      ((p : K) * x0 + rowDot rTail xs) ^ 2 + quadFormList (schurRows p rTail rs) xs := by
                    rw [hqf, mul_add, hschur]; ring
                  have hnonneg_prod : (0 : K) ≤ (p : K) * quadFormList ((p :: rTail) :: rs) (x0 :: xs) := by
                    rw [hscale]
                    exact add_nonneg (sq_nonneg _) hih
                  have hpK : (0 : K) < (p : K) := Int.cast_pos.mpr hp_pos
                  by_contra hlt
                  have hlt' : quadFormList ((p :: rTail) :: rs) (x0 :: xs) < 0 := not_le.mp hlt
                  have hneg := mul_neg_of_pos_of_neg hpK hlt'
                  linarith

/-! ## 2. Exact Scaled 1D Trajectory Forms at `h_1D` -/

def Dh1D : Int := 100000
def twoDh2U1D : Int := 623390000

def h1D {K : Type*} [Field K] : Fin 4 → K :=
  ![160277 / 100000, 141421 / 100000, 300522 / 100000, 149869 / 100000]

def X1DNat : Nat → List Int
  | 0 => [0, 0, 0, 0, 0, 0]
  | 1 => [100000, 0, 0, 0, 0, 0]
  | 2 => [100000, -160277, 0, 0, 0, 0]
  | 3 => [100000, -160277, -141421, 0, 0, 0]
  | 4 => [100000, -160277, -141421, -300522, 0, 0]
  | 5 => [100000, -160277, -141421, -300522, -149869, 0]
  | _ => [0, 0, 0, 0, 0, 0]

def G1DNat : Nat → List Int
  | 0 => [0, 0, 0, 0, 0, 0]
  | 1 => [0, 100000, 0, 0, 0, 0]
  | 2 => [0, 0, 100000, 0, 0, 0]
  | 3 => [0, 0, 0, 100000, 0, 0]
  | 4 => [0, 0, 0, 0, 100000, 0]
  | 5 => [0, 0, 0, 0, 0, 100000]
  | _ => [0, 0, 0, 0, 0, 0]

def L1DVecs (pi : List Nat) : List (List Int) :=
  let pairForms := (List.range 5).flatMap fun k =>
    let a := pi.getD k 0
    let b := pi.getD (k + 1) 0
    let dg := vecSub (G1DNat b) (G1DNat a)
    let dx := vecSub (X1DNat b) (X1DNat a)
    [dg, vecSub dx dg]
  [100000, 0, 0, 0, 0, 0] :: pairForms

def outerSymAdd (wt : Int) (u v : List Int) (M : List (List Int)) : List (List Int) :=
  (List.range 6).map fun r =>
    let ur := u.getD r 0; let vr := v.getD r 0
    let row := M.getD r [0, 0, 0, 0, 0, 0]
    (List.range 6).map fun c =>
      row.getD c 0 + wt * (ur * v.getD c 0 + vr * u.getD c 0)

def outerSqSub (wt : Int) (u : List Int) (M : List (List Int)) : List (List Int) :=
  (List.range 6).map fun r =>
    let ur := u.getD r 0
    let row := M.getD r [0, 0, 0, 0, 0, 0]
    (List.range 6).map fun c =>
      row.getD c 0 - wt * (ur * u.getD c 0)

def zeroMat6 : List (List Int) := List.replicate 6 [0, 0, 0, 0, 0, 0]

def buildQ1DMat (pi : List Nat) : List (List Int) :=
  let p0 := pi.idxOf 0
  let p5 := pi.idxOf 5
  if p0 < p5 then
    (List.range (p5 - p0)).foldl (fun acc off =>
      let k := p0 + off
      let a := pi.getD k 0; let b := pi.getD (k + 1) 0
      let dx := vecSub (X1DNat b) (X1DNat a)
      let dg := vecSub (G1DNat b) (G1DNat a)
      outerSqSub 1 dg (outerSymAdd 1 (G1DNat b) dx acc)) zeroMat6
  else
    (List.range (p0 - p5)).foldl (fun acc off =>
      let k := p5 + off
      let a := pi.getD k 0; let b := pi.getD (k + 1) 0
      let dx := vecSub (X1DNat b) (X1DNat a)
      let dg := vecSub (G1DNat b) (G1DNat a)
      outerSqSub 1 dg (outerSymAdd (-1) (G1DNat a) dx acc)) zeroMat6

def buildAMat (pi : List Nat) (cDen : Int) (cTerms : List (Nat × Nat × Int)) : List (List Int) :=
  let Q := buildQ1DMat pi
  let Ls := L1DVecs pi
  let base : List (List Int) := (List.range 6).map fun r =>
    let qRow := Q.getD r [0, 0, 0, 0, 0, 0]
    (List.range 6).map fun c =>
      cDen * ((if r = 0 ∧ c = 0 then twoDh2U1D else 0) - qRow.getD c 0)
  cTerms.foldl (fun acc t =>
    let La := Ls.getD t.1 [0, 0, 0, 0, 0, 0]
    let Lb := Ls.getD t.2.1 [0, 0, 0, 0, 0, 0]
    outerSymAdd (-t.2.2) La Lb acc) base

/-- Certificate for one of the 360 1D order polytopes. -/
inductive CellCert where
  | farkas (pi : List Nat) (c0 : Int) (alpha : List Int)
  | sosRlt (pi : List Nat) (cDen : Int) (cTerms : List (Nat × Nat × Int))
  deriving Repr, DecidableEq

def CellCert.pi : CellCert → List Nat
  | .farkas p _ _ => p
  | .sosRlt p _ _ => p

def checkCellCertBool : CellCert → Bool
  | .farkas pi c0 alpha =>
      let Ls := L1DVecs pi
      decide (0 < c0) &&
      decide (alpha.length = 10) &&
      alpha.all (fun v => decide (0 ≤ v)) &&
      (List.range 6).all fun j =>
        let s : Int := (if j = 0 then c0 * Dh1D else 0) +
          ((List.range 10).foldl (fun acc a =>
            acc + alpha.getD a 0 * (Ls.getD (a + 1) []).getD j 0) 0)
        decide (s = 0)
  | .sosRlt pi cDen cTerms =>
      decide (0 < cDen) &&
      cTerms.all (fun t => decide (t.1 < 11) && decide (t.2.1 < 11) && decide (0 ≤ t.2.2)) &&
      checkPdListAux 6 (buildAMat pi cDen cTerms)

/-! ## 3. Exact Matrix-Quadratic Identities for `outerSymAdd`, `outerSqSub`, `buildQ1DMat`, `buildAMat` -/

lemma rowDot_len6 {K : Type*} [CommRing K] (u : List Int) (y0 y1 y2 y3 y4 y5 : K)
    (hu : u.length = 6) :
    rowDot u [y0, y1, y2, y3, y4, y5] =
      (u.getD 0 0 : K) * y0 + (u.getD 1 0 : K) * y1 + (u.getD 2 0 : K) * y2 +
      (u.getD 3 0 : K) * y3 + (u.getD 4 0 : K) * y4 + (u.getD 5 0 : K) * y5 := by
  rcases u with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | _⟩⟩⟩⟩⟩⟩ <;> simp at hu
  simp [rowDot]
  ring

lemma quadFormList_len6 {K : Type*} [CommRing K] (M : List (List Int)) (y0 y1 y2 y3 y4 y5 : K)
    (hM : M.length = 6) (hrows : ∀ r ∈ M, r.length = 6) :
    quadFormList M [y0, y1, y2, y3, y4, y5] =
      ∑ r ∈ Finset.range 6, ∑ c ∈ Finset.range 6,
        (((M.getD r []).getD c 0 : Int) : K) *
          ([y0, y1, y2, y3, y4, y5].getD r 0) * ([y0, y1, y2, y3, y4, y5].getD c 0) := by
  rcases M with _ | ⟨r0, _ | ⟨r1, _ | ⟨r2, _ | ⟨r3, _ | ⟨r4, _ | ⟨r5, _ | _⟩⟩⟩⟩⟩⟩ <;> simp at hM
  have hr0 := rowDot_len6 r0 y0 y1 y2 y3 y4 y5 (hrows r0 (by simp))
  have hr1 := rowDot_len6 r1 y0 y1 y2 y3 y4 y5 (hrows r1 (by simp))
  have hr2 := rowDot_len6 r2 y0 y1 y2 y3 y4 y5 (hrows r2 (by simp))
  have hr3 := rowDot_len6 r3 y0 y1 y2 y3 y4 y5 (hrows r3 (by simp))
  have hr4 := rowDot_len6 r4 y0 y1 y2 y3 y4 y5 (hrows r4 (by simp))
  have hr5 := rowDot_len6 r5 y0 y1 y2 y3 y4 y5 (hrows r5 (by simp))
  simp only [quadFormList, List.zip_cons_cons, List.zip_nil_right, List.foldr_cons, List.foldr_nil,
             hr0, hr1, hr2, hr3, hr4, hr5, Finset.sum_range_succ, Finset.sum_range_zero,
             List.getD_cons_zero, List.getD_cons_succ]
  ring

lemma outerSymAdd_shape (wt : Int) (u v : List Int) (M : List (List Int)) :
    (outerSymAdd wt u v M).length = 6 ∧ ∀ r ∈ outerSymAdd wt u v M, r.length = 6 := by
  unfold outerSymAdd
  constructor
  · simp
  · intro r hr; simp only [List.mem_map] at hr; rcases hr with ⟨_, _, rfl⟩; simp

lemma outerSqSub_shape (wt : Int) (u : List Int) (M : List (List Int)) :
    (outerSqSub wt u M).length = 6 ∧ ∀ r ∈ outerSqSub wt u M, r.length = 6 := by
  unfold outerSqSub
  constructor
  · simp
  · intro r hr; simp only [List.mem_map] at hr; rcases hr with ⟨_, _, rfl⟩; simp

lemma quadFormList_outerSymAdd {K : Type*} [CommRing K] (wt : Int) (u v : List Int)
    (M : List (List Int)) (y0 y1 y2 y3 y4 y5 : K)
    (hu : u.length = 6) (hv : v.length = 6)
    (hM : M.length = 6) (hrows : ∀ r ∈ M, r.length = 6) :
    quadFormList (outerSymAdd wt u v M) [y0, y1, y2, y3, y4, y5] =
      quadFormList M [y0, y1, y2, y3, y4, y5] +
        2 * (wt : K) * rowDot u [y0, y1, y2, y3, y4, y5] * rowDot v [y0, y1, y2, y3, y4, y5] := by
  have hsh := outerSymAdd_shape wt u v M
  rw [quadFormList_len6 _ _ _ _ _ _ _ hsh.1 hsh.2, quadFormList_len6 _ _ _ _ _ _ _ hM hrows,
      rowDot_len6 u _ _ _ _ _ _ hu, rowDot_len6 v _ _ _ _ _ _ hv]
  unfold outerSymAdd
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.range_succ, List.range_zero,
             List.map_cons, List.map_nil, List.nil_append, List.cons_append,
             List.getD_cons_zero, List.getD_cons_succ, Int.cast_add, Int.cast_mul]
  rcases M with _ | ⟨r0, _ | ⟨r1, _ | ⟨r2, _ | ⟨r3, _ | ⟨r4, _ | ⟨r5, _ | _⟩⟩⟩⟩⟩⟩ <;> simp at hM
  simp only [List.getD_cons_zero, List.getD_cons_succ]
  ring

lemma quadFormList_outerSqSub {K : Type*} [CommRing K] (wt : Int) (u : List Int)
    (M : List (List Int)) (y0 y1 y2 y3 y4 y5 : K)
    (hu : u.length = 6) (hM : M.length = 6) (hrows : ∀ r ∈ M, r.length = 6) :
    quadFormList (outerSqSub wt u M) [y0, y1, y2, y3, y4, y5] =
      quadFormList M [y0, y1, y2, y3, y4, y5] -
        (wt : K) * (rowDot u [y0, y1, y2, y3, y4, y5]) ^ 2 := by
  have hsh := outerSqSub_shape wt u M
  rw [quadFormList_len6 _ _ _ _ _ _ _ hsh.1 hsh.2, quadFormList_len6 _ _ _ _ _ _ _ hM hrows,
      rowDot_len6 u _ _ _ _ _ _ hu]
  unfold outerSqSub
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.range_succ, List.range_zero,
             List.map_cons, List.map_nil, List.nil_append, List.cons_append,
             List.getD_cons_zero, List.getD_cons_succ, Int.cast_sub, Int.cast_mul]
  rcases M with _ | ⟨r0, _ | ⟨r1, _ | ⟨r2, _ | ⟨r3, _ | ⟨r4, _ | ⟨r5, _ | _⟩⟩⟩⟩⟩⟩ <;> simp at hM
  simp only [List.getD_cons_zero, List.getD_cons_succ]
  ring

lemma X1DNat_len (i : Nat) : (X1DNat i).length = 6 := by
  rcases i with _ | _ | _ | _ | _ | _ | _ <;> rfl

lemma G1DNat_len (i : Nat) : (G1DNat i).length = 6 := by
  rcases i with _ | _ | _ | _ | _ | _ | _ <;> rfl

lemma vecSub_len6 (u v : List Int) (hu : u.length = 6) (hv : v.length = 6) :
    (vecSub u v).length = 6 := by
  unfold vecSub; rw [List.length_zipWith, hu, hv]; rfl

lemma L1DVecs_getD_len (pi : List Nat) (a : Nat) :
    ((L1DVecs pi).getD a [0, 0, 0, 0, 0, 0]).length = 6 := by
  unfold L1DVecs
  rcases a with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
    simp [List.range_succ, vecSub_len6, X1DNat_len, G1DNat_len]

lemma buildQ1DMat_shape (pi : List Nat) :
    (buildQ1DMat pi).length = 6 ∧ ∀ r ∈ buildQ1DMat pi, r.length = 6 := by
  unfold buildQ1DMat
  dsimp only
  have hz : zeroMat6.length = 6 ∧ ∀ r ∈ zeroMat6, r.length = 6 := by
    unfold zeroMat6; simp
  split_ifs
  · have hstep : ∀ (l : List Nat) (M : List (List Int)),
        (M.length = 6 ∧ ∀ r ∈ M, r.length = 6) →
        let R := l.foldl (fun acc off =>
          let k := pi.idxOf 0 + off
          let a := pi.getD k 0; let b := pi.getD (k + 1) 0
          outerSqSub 1 (vecSub (G1DNat b) (G1DNat a))
            (outerSymAdd 1 (G1DNat b) (vecSub (X1DNat b) (X1DNat a)) acc)) M
        R.length = 6 ∧ ∀ r ∈ R, r.length = 6 := by
      intro l
      induction l with
      | nil => intro M hM; exact hM
      | cons _ t iht => intro M _; exact iht _ (outerSqSub_shape _ _ _)
    exact hstep _ zeroMat6 hz
  · have hstep : ∀ (l : List Nat) (M : List (List Int)),
        (M.length = 6 ∧ ∀ r ∈ M, r.length = 6) →
        let R := l.foldl (fun acc off =>
          let k := pi.idxOf 5 + off
          let a := pi.getD k 0; let b := pi.getD (k + 1) 0
          outerSqSub 1 (vecSub (G1DNat b) (G1DNat a))
            (outerSymAdd (-1) (G1DNat a) (vecSub (X1DNat b) (X1DNat a)) acc)) M
        R.length = 6 ∧ ∀ r ∈ R, r.length = 6 := by
      intro l
      induction l with
      | nil => intro M hM; exact hM
      | cons _ t iht => intro M _; exact iht _ (outerSqSub_shape _ _ _)
    exact hstep _ zeroMat6 hz

/-! ## 4. Soundness of Each Certified Cell (`farkas` and `sosRlt`) -/

/-- Trajectory 6-vector `[x_0 - x_*, g(x_0), g(x_1), g(x_2), g(x_3), g(x_4)]`. -/
def trajY {K : Type*} [Field K]
    (g : (Fin 1 → K) → (Fin 1 → K)) (xStar x0 : Fin 1 → K) : List K :=
  [ x0 0 - xStar 0,
    g (gdIter g x0 h1D 0) 0,
    g (gdIter g x0 h1D 1) 0,
    g (gdIter g x0 h1D 2) 0,
    g (gdIter g x0 h1D 3) 0,
    g (gdIter g x0 h1D 4) 0 ]

lemma rowDot_X1DNat {K : Type*} [Field K] [CharZero K]
    (g : (Fin 1 → K) → (Fin 1 → K)) (xStar x0 : Fin 1 → K) (i : Fin 6) :
    rowDot (X1DNat i.val) (trajY g xStar x0) =
      (100000 : K) * (pepNode g xStar x0 h1D i 0 - xStar 0) := by
  have h1 : gdIter g x0 h1D 1 0 = x0 0 - (160277 / 100000 : K) * g (gdIter g x0 h1D 0) 0 := by
    have := congr_fun (gdIter_succ g x0 h1D (0 : Fin 4)) 0
    simpa [h1D] using this
  have h2 : gdIter g x0 h1D 2 0 = gdIter g x0 h1D 1 0 - (141421 / 100000 : K) * g (gdIter g x0 h1D 1) 0 := by
    have := congr_fun (gdIter_succ g x0 h1D (1 : Fin 4)) 0
    simpa [h1D] using this
  have h3 : gdIter g x0 h1D 3 0 = gdIter g x0 h1D 2 0 - (300522 / 100000 : K) * g (gdIter g x0 h1D 2) 0 := by
    have := congr_fun (gdIter_succ g x0 h1D (2 : Fin 4)) 0
    simpa [h1D] using this
  have h4 : gdIter g x0 h1D 4 0 = gdIter g x0 h1D 3 0 - (149869 / 100000 : K) * g (gdIter g x0 h1D 3) 0 := by
    have := congr_fun (gdIter_succ g x0 h1D (3 : Fin 4)) 0
    simpa [h1D] using this
  have hn0 : pepNode g xStar x0 h1D 0 = xStar := rfl
  have hn1 : pepNode g xStar x0 h1D 1 = gdIter g x0 h1D 0 := rfl
  have hn2 : pepNode g xStar x0 h1D 2 = gdIter g x0 h1D 1 := rfl
  have hn3 : pepNode g xStar x0 h1D 3 = gdIter g x0 h1D 2 := rfl
  have hn4 : pepNode g xStar x0 h1D 4 = gdIter g x0 h1D 3 := rfl
  have hn5 : pepNode g xStar x0 h1D 5 = gdIter g x0 h1D 4 := rfl
  fin_cases i
  · change rowDot (X1DNat 0) (trajY g xStar x0) = (100000 : K) * (pepNode g xStar x0 h1D 0 0 - xStar 0)
    rw [hn0]; simp [X1DNat, trajY, rowDot]
  · change rowDot (X1DNat 1) (trajY g xStar x0) = (100000 : K) * (pepNode g xStar x0 h1D 1 0 - xStar 0)
    rw [hn1, gdIter_zero]; simp [X1DNat, trajY, rowDot]
  · change rowDot (X1DNat 2) (trajY g xStar x0) = (100000 : K) * (pepNode g xStar x0 h1D 2 0 - xStar 0)
    rw [hn2, h1]; simp [X1DNat, trajY, rowDot]; field_simp; ring
  · change rowDot (X1DNat 3) (trajY g xStar x0) = (100000 : K) * (pepNode g xStar x0 h1D 3 0 - xStar 0)
    rw [hn3, h2, h1]; simp [X1DNat, trajY, rowDot]; field_simp; ring
  · change rowDot (X1DNat 4) (trajY g xStar x0) = (100000 : K) * (pepNode g xStar x0 h1D 4 0 - xStar 0)
    rw [hn4, h3, h2, h1]; simp [X1DNat, trajY, rowDot]; field_simp; ring
  · change rowDot (X1DNat 5) (trajY g xStar x0) = (100000 : K) * (pepNode g xStar x0 h1D 5 0 - xStar 0)
    rw [hn5, h4, h3, h2, h1]; simp [X1DNat, trajY, rowDot]; field_simp; ring

lemma rowDot_G1DNat {K : Type*} [Field K]
    (g : (Fin 1 → K) → (Fin 1 → K)) (xStar x0 : Fin 1 → K) (hgStar : g xStar = 0) (i : Fin 6) :
    rowDot (G1DNat i.val) (trajY g xStar x0) =
      (100000 : K) * g (pepNode g xStar x0 h1D i) 0 := by
  fin_cases i
  · change rowDot (G1DNat 0) (trajY g xStar x0) = (100000 : K) * g (pepNode g xStar x0 h1D 0) 0
    have : pepNode g xStar x0 h1D 0 = xStar := rfl
    rw [this, hgStar]; simp [G1DNat, trajY, rowDot]
  · change rowDot (G1DNat 1) (trajY g xStar x0) = (100000 : K) * g (gdIter g x0 h1D 0) 0
    simp [G1DNat, trajY, rowDot]
  · change rowDot (G1DNat 2) (trajY g xStar x0) = (100000 : K) * g (gdIter g x0 h1D 1) 0
    simp [G1DNat, trajY, rowDot]
  · change rowDot (G1DNat 3) (trajY g xStar x0) = (100000 : K) * g (gdIter g x0 h1D 2) 0
    simp [G1DNat, trajY, rowDot]
  · change rowDot (G1DNat 4) (trajY g xStar x0) = (100000 : K) * g (gdIter g x0 h1D 3) 0
    simp [G1DNat, trajY, rowDot]
  · change rowDot (G1DNat 5) (trajY g xStar x0) = (100000 : K) * g (gdIter g x0 h1D 4) 0
    simp [G1DNat, trajY, rowDot]

lemma L1DVecs_nonneg {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (f : (Fin 1 → K) → K) (g : (Fin 1 → K) → (Fin 1 → K))
    (hsmooth : IsOneSmoothConvex f g) (xStar x0 : Fin 1 → K)
    (hgStar : g xStar = 0) (hx0 : xStar 0 ≤ x0 0)
    (σ : Equiv.Perm (Fin 6))
    (hmono : Monotone (fun k : Fin 6 => pepNode g xStar x0 h1D (σ k) 0))
    (a : Nat) (ha : a < 11) :
    (0 : K) ≤ rowDot ((L1DVecs ((List.finRange 6).map fun k => (σ k).val)).getD a [0, 0, 0, 0, 0, 0])
      (trajY g xStar x0) := by
  set pi := (List.finRange 6).map fun k => (σ k).val
  have hpi : ∀ k : Fin 6, pi.getD k.val 0 = (σ k).val := by
    intro k; fin_cases k <;> rfl
  have hadj : ∀ k : Fin 5,
      0 ≤ rowDot (vecSub (G1DNat (σ k.succ).val) (G1DNat (σ k.castSucc).val)) (trajY g xStar x0) ∧
      0 ≤ rowDot (vecSub (vecSub (X1DNat (σ k.succ).val) (X1DNat (σ k.castSucc).val))
            (vecSub (G1DNat (σ k.succ).val) (G1DNat (σ k.castSucc).val))) (trajY g xStar x0) := by
    intro k
    have hle : pepNode g xStar x0 h1D (σ k.castSucc) 0 ≤ pepNode g xStar x0 h1D (σ k.succ) 0 :=
      hmono (Fin.castSucc_le_succ k)
    have hb := oneSmooth_1d_adjacent_bounds f g hsmooth _ _ hle
    have hy_len : (trajY g xStar x0).length = 6 := rfl
    rw [rowDot_vecSub _ _ _ (by rw [G1DNat_len, hy_len]) (by rw [G1DNat_len, hy_len]),
        rowDot_G1DNat g xStar x0 hgStar (σ k.succ),
        rowDot_G1DNat g xStar x0 hgStar (σ k.castSucc),
        rowDot_vecSub _ _ _ (by rw [vecSub_len6 _ _ (X1DNat_len _) (X1DNat_len _), hy_len])
                            (by rw [vecSub_len6 _ _ (G1DNat_len _) (G1DNat_len _), hy_len]),
        rowDot_vecSub _ _ _ (by rw [X1DNat_len, hy_len]) (by rw [X1DNat_len, hy_len]),
        rowDot_vecSub _ _ _ (by rw [G1DNat_len, hy_len]) (by rw [G1DNat_len, hy_len]),
        rowDot_X1DNat g xStar x0 (σ k.succ), rowDot_X1DNat g xStar x0 (σ k.castSucc),
        rowDot_G1DNat g xStar x0 hgStar (σ k.succ), rowDot_G1DNat g xStar x0 hgStar (σ k.castSucc)]
    constructor <;> nlinarith
  have h0_nn : (0 : K) ≤ rowDot [100000, 0, 0, 0, 0, 0] (trajY g xStar x0) := by
    simp only [trajY, rowDot, Int.cast_ofNat, Int.cast_zero, zero_mul, add_zero]
    nlinarith
  have ha_cases : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 ∨ a = 8 ∨ a = 9 ∨ a = 10 := by
    omega
  rcases ha_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h0_nn
  · exact (hadj 0).1
  · exact (hadj 0).2
  · exact (hadj 1).1
  · exact (hadj 1).2
  · exact (hadj 2).1
  · exact (hadj 2).2
  · exact (hadj 3).1
  · exact (hadj 3).2
  · exact (hadj 4).1
  · exact (hadj 4).2

lemma pi_idxOf_eq (σ : Equiv.Perm (Fin 6)) (v : Fin 6) :
    ((List.finRange 6).map fun k => (σ k).val).idxOf v.val = (σ.symm v).val := by
  set pi := (List.finRange 6).map fun k => (σ k).val
  have hlen : pi.length = 6 := by simp [pi]
  have hnd : pi.Nodup := by
    apply List.Nodup.map
    · intro a b hab
      exact σ.injective (Fin.ext hab)
    · exact List.nodup_finRange 6
  have hget : pi[(σ.symm v).val]'(by rw [hlen]; exact (σ.symm v).isLt) = v.val := by
    simp [pi]
  have h := List.Nodup.idxOf_getElem hnd (σ.symm v).val (by rw [hlen]; exact (σ.symm v).isLt)
  rw [hget] at h
  exact h

/-- Exact quadratic telescoping upper bound `2 * 100000^2 * (f(x_4) - f(x_*)) ≤ y^T Q_π y`. -/
lemma buildQ1DMat_upper_bound {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (f : (Fin 1 → K) → K) (g : (Fin 1 → K) → (Fin 1 → K))
    (hsmooth : IsOneSmoothConvex f g) (xStar x0 : Fin 1 → K) (hgStar : g xStar = 0)
    (σ : Equiv.Perm (Fin 6))
    (hmono : Monotone (fun k : Fin 6 => pepNode g xStar x0 h1D (σ k) 0)) :
    2 * (100000 : K) ^ 2 * (f (pepNode g xStar x0 h1D 5) - f (pepNode g xStar x0 h1D 0)) ≤
      quadFormList (buildQ1DMat ((List.finRange 6).map fun k => (σ k).val)) (trajY g xStar x0) := by
  set pi := (List.finRange 6).map fun k => (σ k).val
  set y := trajY g xStar x0
  have hy_eq : y = [x0 0 - xStar 0, g (gdIter g x0 h1D 0) 0, g (gdIter g x0 h1D 1) 0,
                    g (gdIter g x0 h1D 2) 0, g (gdIter g x0 h1D 3) 0, g (gdIter g x0 h1D 4) 0] := rfl
  have hpi_get : ∀ (k : Nat) (hk : k < 6), pi.getD k 0 = (σ ⟨k, hk⟩).val := by
    intro k hk
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have hp0 : pi.idxOf 0 = (σ.symm 0).val := pi_idxOf_eq σ 0
  have hp5 : pi.idxOf 5 = (σ.symm 5).val := pi_idxOf_eq σ 5
  have hp0_lt : pi.idxOf 0 < 6 := by rw [hp0]; exact (σ.symm 0).isLt
  have hp5_lt : pi.idxOf 5 < 6 := by rw [hp5]; exact (σ.symm 5).isLt
  have hy_len : y.length = 6 := rfl
  unfold buildQ1DMat
  dsimp only
  split_ifs with hlt
  · -- Case p0 < p5: telescope forward from p0 to p5
    have htele : ∀ (m : Nat) (hm : pi.idxOf 0 + m ≤ pi.idxOf 5),
        let M := (List.range m).foldl (fun acc off =>
          let k := pi.idxOf 0 + off
          let a := pi.getD k 0; let b := pi.getD (k + 1) 0
          outerSqSub 1 (vecSub (G1DNat b) (G1DNat a))
            (outerSymAdd 1 (G1DNat b) (vecSub (X1DNat b) (X1DNat a)) acc)) zeroMat6
        (M.length = 6 ∧ ∀ r ∈ M, r.length = 6) ∧
        2 * (100000 : K) ^ 2 * (f (pepNode g xStar x0 h1D (σ ⟨pi.idxOf 0 + m, by omega⟩)) -
          f (pepNode g xStar x0 h1D (σ ⟨pi.idxOf 0, by omega⟩))) ≤ quadFormList M y := by
      intro m
      induction m with
      | zero =>
          intro _
          refine ⟨⟨by simp [zeroMat6], by simp [zeroMat6]⟩, ?_⟩
          have hz : quadFormList zeroMat6 y = 0 := by simp [zeroMat6, quadFormList, rowDot, y, trajY]
          simp only [List.range_zero, List.foldl_nil, hz, add_zero, sub_self, mul_zero, le_refl]
      | succ m ih =>
          intro hm
          rcases ih (by omega) with ⟨hsh, hle_prev⟩
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
          refine ⟨outerSqSub_shape _ _ _, ?_⟩
          set k := pi.idxOf 0 + m
          have hk5 : k + 1 < 6 := by omega
          have hka : pi.getD k 0 = (σ ⟨k, by omega⟩).val := hpi_get k (by omega)
          have hkb : pi.getD (k + 1) 0 = (σ ⟨k + 1, hk5⟩).val := hpi_get (k + 1) hk5
          rw [hy_eq, quadFormList_outerSqSub 1 _ _ _ _ _ _ _ _ (vecSub_len6 _ _ (G1DNat_len _) (G1DNat_len _))
                (outerSymAdd_shape _ _ _ _).1 (outerSymAdd_shape _ _ _ _).2,
              quadFormList_outerSymAdd 1 _ _ _ _ _ _ _ _ _ (G1DNat_len _)
                (vecSub_len6 _ _ (X1DNat_len _) (X1DNat_len _)) hsh.1 hsh.2]
          rw [← hy_eq, hka, hkb]
          rw [rowDot_vecSub (X1DNat _) (X1DNat _) y (by rw [X1DNat_len, hy_len]) (by rw [X1DNat_len, hy_len]),
              rowDot_vecSub (G1DNat _) (G1DNat _) y (by rw [G1DNat_len, hy_len]) (by rw [G1DNat_len, hy_len]),
              rowDot_G1DNat g xStar x0 hgStar (σ ⟨k + 1, hk5⟩),
              rowDot_G1DNat g xStar x0 hgStar (σ ⟨k, by omega⟩),
              rowDot_X1DNat g xStar x0 (σ ⟨k + 1, hk5⟩),
              rowDot_X1DNat g xStar x0 (σ ⟨k, by omega⟩)]
          have hstep_mono : pepNode g xStar x0 h1D (σ ⟨k, by omega⟩) 0 ≤
              pepNode g xStar x0 h1D (σ ⟨k + 1, hk5⟩) 0 := hmono (by simp [Fin.le_def])
          have hb := (oneSmooth_1d_adjacent_bounds f g hsmooth _ _ hstep_mono).2.2.1
          push_cast
          have heq_node : (⟨pi.idxOf 0 + (m + 1), by omega⟩ : Fin 6) = ⟨k + 1, hk5⟩ := by ext; simp [k]; omega
          rw [heq_node]
          nlinarith
    have hfinal := (htele (pi.idxOf 5 - pi.idxOf 0) (by omega)).2
    have h5 : (⟨pi.idxOf 0 + (pi.idxOf 5 - pi.idxOf 0), by omega⟩ : Fin 6) = σ.symm 5 := by
      ext; simp [hp5]; omega
    have h0 : (⟨pi.idxOf 0, by omega⟩ : Fin 6) = σ.symm 0 := by ext; exact hp0
    rw [h5, h0, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hfinal
    exact hfinal
  · -- Case p5 ≤ p0: telescope backward from p5 to p0
    have htele : ∀ (m : Nat) (hm : pi.idxOf 5 + m ≤ pi.idxOf 0),
        let M := (List.range m).foldl (fun acc off =>
          let k := pi.idxOf 5 + off
          let a := pi.getD k 0; let b := pi.getD (k + 1) 0
          outerSqSub 1 (vecSub (G1DNat b) (G1DNat a))
            (outerSymAdd (-1) (G1DNat a) (vecSub (X1DNat b) (X1DNat a)) acc)) zeroMat6
        (M.length = 6 ∧ ∀ r ∈ M, r.length = 6) ∧
        2 * (100000 : K) ^ 2 * (f (pepNode g xStar x0 h1D (σ ⟨pi.idxOf 5, by omega⟩)) -
          f (pepNode g xStar x0 h1D (σ ⟨pi.idxOf 5 + m, by omega⟩))) ≤ quadFormList M y := by
      intro m
      induction m with
      | zero =>
          intro _
          refine ⟨⟨by simp [zeroMat6], by simp [zeroMat6]⟩, ?_⟩
          have hz : quadFormList zeroMat6 y = 0 := by simp [zeroMat6, quadFormList, rowDot, y, trajY]
          simp only [List.range_zero, List.foldl_nil, hz, add_zero, sub_self, mul_zero, le_refl]
      | succ m ih =>
          intro hm
          rcases ih (by omega) with ⟨hsh, hle_prev⟩
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
          refine ⟨outerSqSub_shape _ _ _, ?_⟩
          set k := pi.idxOf 5 + m
          have hk0 : k + 1 < 6 := by omega
          have hka : pi.getD k 0 = (σ ⟨k, by omega⟩).val := hpi_get k (by omega)
          have hkb : pi.getD (k + 1) 0 = (σ ⟨k + 1, hk0⟩).val := hpi_get (k + 1) hk0
          rw [hy_eq, quadFormList_outerSqSub 1 _ _ _ _ _ _ _ _ (vecSub_len6 _ _ (G1DNat_len _) (G1DNat_len _))
                (outerSymAdd_shape _ _ _ _).1 (outerSymAdd_shape _ _ _ _).2,
              quadFormList_outerSymAdd (-1) _ _ _ _ _ _ _ _ _ (G1DNat_len _)
                (vecSub_len6 _ _ (X1DNat_len _) (X1DNat_len _)) hsh.1 hsh.2]
          rw [← hy_eq, hka, hkb]
          rw [rowDot_vecSub (X1DNat _) (X1DNat _) y (by rw [X1DNat_len, hy_len]) (by rw [X1DNat_len, hy_len]),
              rowDot_vecSub (G1DNat _) (G1DNat _) y (by rw [G1DNat_len, hy_len]) (by rw [G1DNat_len, hy_len]),
              rowDot_G1DNat g xStar x0 hgStar (σ ⟨k + 1, hk0⟩),
              rowDot_G1DNat g xStar x0 hgStar (σ ⟨k, by omega⟩),
              rowDot_X1DNat g xStar x0 (σ ⟨k + 1, hk0⟩),
              rowDot_X1DNat g xStar x0 (σ ⟨k, by omega⟩)]
          have hstep_mono : pepNode g xStar x0 h1D (σ ⟨k, by omega⟩) 0 ≤
              pepNode g xStar x0 h1D (σ ⟨k + 1, hk0⟩) 0 := hmono (by simp [Fin.le_def])
          have hb := (oneSmooth_1d_adjacent_bounds f g hsmooth _ _ hstep_mono).2.2.2
          push_cast
          have heq_node : (⟨pi.idxOf 5 + (m + 1), by omega⟩ : Fin 6) = ⟨k + 1, hk0⟩ := by ext; simp [k]; omega
          rw [heq_node]
          nlinarith
    have hfinal := (htele (pi.idxOf 0 - pi.idxOf 5) (by omega)).2
    have h0 : (⟨pi.idxOf 5 + (pi.idxOf 0 - pi.idxOf 5), by omega⟩ : Fin 6) = σ.symm 0 := by
      ext; simp [hp0]; omega
    have h5 : (⟨pi.idxOf 5, by omega⟩ : Fin 6) = σ.symm 5 := by ext; exact hp5
    rw [h5, h0, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hfinal
    exact hfinal

/-- Soundness of a single verified `CellCert` for permutation `σ` when `xStar 0 < x0 0`. -/
theorem cellCert_sound {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (f : (Fin 1 → K) → K) (g : (Fin 1 → K) → (Fin 1 → K))
    (hsmooth : IsOneSmoothConvex f g) (xStar x0 : Fin 1 → K)
    (hgStar : g xStar = 0) (hx_lt : xStar 0 < x0 0)
    (σ : Equiv.Perm (Fin 6))
    (hmono : Monotone (fun k : Fin 6 => pepNode g xStar x0 h1D (σ k) 0))
    (cert : CellCert) (hpi_eq : cert.pi = (List.finRange 6).map fun k => (σ k).val)
    (hvalid : checkCellCertBool cert = true) :
    f (gdIter g x0 h1D (Fin.last 4)) - f xStar ≤
      (62339 / 2000000 : K) * normSq (fun r => x0 r - xStar r) := by
  set pi := (List.finRange 6).map fun k => (σ k).val
  set y := trajY g xStar x0
  have hy_eq : y = [x0 0 - xStar 0, g (gdIter g x0 h1D 0) 0, g (gdIter g x0 h1D 1) 0,
                    g (gdIter g x0 h1D 2) 0, g (gdIter g x0 h1D 3) 0, g (gdIter g x0 h1D 4) 0] := rfl
  have hL_nn : ∀ a < 11, (0 : K) ≤ rowDot ((L1DVecs pi).getD a [0, 0, 0, 0, 0, 0]) y :=
    fun a ha => L1DVecs_nonneg f g hsmooth xStar x0 hgStar (le_of_lt hx_lt) σ hmono a ha
  cases cert with
  | farkas pi' c0 alpha =>
      simp only [CellCert.pi] at hpi_eq; subst hpi_eq
      unfold checkCellCertBool at hvalid
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hvalid
      rcases hvalid with ⟨⟨⟨hc0_pos, hlen_a⟩, ha_nn⟩, hzeros⟩
      -- Sum j = 0..5 of (c0 * Dh1D * δ_{j,0} + ∑_{a=0}^9 alpha[a] * Ls[a+1][j]) * y[j] == 0
      have hj0 : ∀ j < 6, ((if j = 0 then c0 * Dh1D else 0) +
          (List.range 10).foldl (fun acc a =>
            acc + alpha.getD a 0 * ((L1DVecs pi).getD (a + 1) []).getD j 0) 0 : Int) = 0 :=
        fun j hj => hzeros j (List.mem_range.mpr hj)
      -- Convert foldl to exact linear combination of rowDot (L[a+1]) y
      have hsum_eq :
          (c0 : K) * (100000 : K) * (x0 0 - xStar 0) +
            ∑ a ∈ Finset.range 10, (alpha.getD a 0 : K) *
              rowDot ((L1DVecs pi).getD (a + 1) [0, 0, 0, 0, 0, 0]) y = 0 := by
        have hget : ∀ a < 10, ∀ j < 6,
            ((L1DVecs pi).getD (a + 1) []).getD j 0 =
            ((L1DVecs pi).getD (a + 1) [0, 0, 0, 0, 0, 0]).getD j 0 := by
          intro a ha j _
          have hlt_L : a + 1 < (L1DVecs pi).length := by
            have : (L1DVecs pi).length = 11 := by simp [L1DVecs, List.range_succ]
            omega
          simp [List.getD, List.getElem?_eq_getElem hlt_L]
        have hfold_eq : ∀ j < 6,
            (((List.range 10).foldl (fun acc a =>
              acc + alpha.getD a 0 * ((L1DVecs pi).getD (a + 1) []).getD j 0) 0 : Int) : K) =
            ∑ a ∈ Finset.range 10, (alpha.getD a 0 : K) *
              (((L1DVecs pi).getD (a + 1) [0, 0, 0, 0, 0, 0]).getD j 0 : K) := by
          intro j hj
          have h0 := hget 0 (by omega) j hj; have h1 := hget 1 (by omega) j hj
          have h2 := hget 2 (by omega) j hj; have h3 := hget 3 (by omega) j hj
          have h4 := hget 4 (by omega) j hj; have h5 := hget 5 (by omega) j hj
          have h6 := hget 6 (by omega) j hj; have h7 := hget 7 (by omega) j hj
          have h8 := hget 8 (by omega) j hj; have h9 := hget 9 (by omega) j hj
          simp only [List.range_succ, List.range_zero, List.foldl_append, List.foldl_cons,
                     List.foldl_nil, Finset.sum_range_succ, Finset.sum_range_zero,
                     h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, Int.cast_add, Int.cast_mul,
                     zero_add]
        have hzK : ∀ j < 6,
            (if j = 0 then (c0 : K) * (100000 : K) else 0) +
              ∑ a ∈ Finset.range 10, (alpha.getD a 0 : K) *
                (((L1DVecs pi).getD (a + 1) [0, 0, 0, 0, 0, 0]).getD j 0 : K) = 0 := by
          intro j hj
          have hcast : (((if j = 0 then c0 * Dh1D else 0) +
              (List.range 10).foldl (fun acc a =>
                acc + alpha.getD a 0 * ((L1DVecs pi).getD (a + 1) []).getD j 0) 0 : Int) : K) = 0 := by
            rw [hj0 j hj]; simp
          rw [Int.cast_add, hfold_eq j hj] at hcast
          by_cases hjz : j = 0
          · subst hjz; simpa [Dh1D] using hcast
          · simpa [hjz] using hcast
        have hdot_expand : ∀ a ∈ Finset.range 10,
            rowDot ((L1DVecs pi).getD (a + 1) [0, 0, 0, 0, 0, 0]) y =
              ∑ j ∈ Finset.range 6,
                (((L1DVecs pi).getD (a + 1) [0, 0, 0, 0, 0, 0]).getD j 0 : K) * y.getD j 0 := by
          intro a _
          rw [hy_eq, rowDot_len6 _ _ _ _ _ _ _ (L1DVecs_getD_len pi (a + 1))]
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_zero, List.getD_cons_succ]
          ring
        have hcomb :
            (c0 : K) * (100000 : K) * (x0 0 - xStar 0) +
              ∑ a ∈ Finset.range 10, (alpha.getD a 0 : K) *
                rowDot ((L1DVecs pi).getD (a + 1) [0, 0, 0, 0, 0, 0]) y =
            ∑ j ∈ Finset.range 6,
              ((if j = 0 then (c0 : K) * (100000 : K) else 0) +
                ∑ a ∈ Finset.range 10, (alpha.getD a 0 : K) *
                  (((L1DVecs pi).getD (a + 1) [0, 0, 0, 0, 0, 0]).getD j 0 : K)) * y.getD j 0 := by
          have h1 : ∀ a ∈ Finset.range 10,
              (alpha.getD a 0 : K) * rowDot ((L1DVecs pi).getD (a + 1) [0, 0, 0, 0, 0, 0]) y =
              ∑ j ∈ Finset.range 6, (alpha.getD a 0 : K) *
                (((L1DVecs pi).getD (a + 1) [0, 0, 0, 0, 0, 0]).getD j 0 : K) * y.getD j 0 := by
            intro a ha
            rw [hdot_expand a ha, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro j _; ring
          rw [Finset.sum_congr rfl h1, Finset.sum_comm]
          have h2 : ∀ j ∈ Finset.range 6,
              (∑ a ∈ Finset.range 10, (alpha.getD a 0 : K) *
                (((L1DVecs pi).getD (a + 1) [0, 0, 0, 0, 0, 0]).getD j 0 : K) * y.getD j 0) =
              (∑ a ∈ Finset.range 10, (alpha.getD a 0 : K) *
                (((L1DVecs pi).getD (a + 1) [0, 0, 0, 0, 0, 0]).getD j 0 : K)) * y.getD j 0 := by
            intro j _; rw [Finset.sum_mul]
          rw [Finset.sum_congr rfl h2]
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, hy_eq,
                     List.getD_cons_zero, List.getD_cons_succ, zero_add,
                     ↓reduceIte, one_ne_zero, OfNat.ofNat_ne_zero]
          ring
        rw [hcomb]
        apply Finset.sum_eq_zero
        intro j hj
        rw [hzK j (Finset.mem_range.mp hj), zero_mul]
      have hpos_first : (0 : K) < (c0 : K) * (100000 : K) * (x0 0 - xStar 0) := by
        have hc0K : (0 : K) < (c0 : K) := Int.cast_pos.mpr hc0_pos
        exact mul_pos (mul_pos hc0K (by norm_num)) (by linarith)
      have hnn_sum : (0 : K) ≤ ∑ a ∈ Finset.range 10, (alpha.getD a 0 : K) *
          rowDot ((L1DVecs pi).getD (a + 1) [0, 0, 0, 0, 0, 0]) y := by
        apply Finset.sum_nonneg
        intro a ha
        have ha10 : a < 10 := Finset.mem_range.mp ha
        have hmem : alpha.getD a 0 ∈ alpha := by
          have : a < alpha.length := by omega
          simp [List.getD, List.getElem?_eq_getElem this]
        have hal_nn : (0 : K) ≤ (alpha.getD a 0 : K) := by exact_mod_cast ha_nn _ hmem
        exact mul_nonneg hal_nn (hL_nn (a + 1) (by omega))
      linarith
  | sosRlt pi' cDen cTerms =>
      simp only [CellCert.pi] at hpi_eq; subst hpi_eq
      unfold checkCellCertBool at hvalid
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hvalid
      rcases hvalid with ⟨⟨hcDen_pos, hterms⟩, hpd⟩
      have hA_nn : (0 : K) ≤ quadFormList (buildAMat pi cDen cTerms) y :=
        quadFormList_nonneg_of_checkPdList 6 (buildAMat pi cDen cTerms) hpd y rfl
      -- Relate quadFormList (buildAMat ...) y to 2*cDen*(twoDh2U1D*y0^2 - Q_pi) - RLT_sum!
      have hQ_sh := buildQ1DMat_shape pi
      set Q := buildQ1DMat pi
      set base : List (List Int) := (List.range 6).map fun r =>
        let qRow := Q.getD r [0, 0, 0, 0, 0, 0]
        (List.range 6).map fun c =>
          cDen * ((if r = 0 ∧ c = 0 then twoDh2U1D else 0) - qRow.getD c 0)
      have hbase_sh : base.length = 6 ∧ ∀ r ∈ base, r.length = 6 := by
        constructor
        · simp [base]
        · intro r hr; simp only [base, List.mem_map] at hr; rcases hr with ⟨_, _, rfl⟩; simp
      have hbase_qf : quadFormList base y =
          (cDen : K) * ((twoDh2U1D : K) * (x0 0 - xStar 0) ^ 2 - quadFormList Q y) := by
        rw [hy_eq, quadFormList_len6 base _ _ _ _ _ _ hbase_sh.1 hbase_sh.2,
            quadFormList_len6 Q _ _ _ _ _ _ hQ_sh.1 hQ_sh.2]
        have hQ_get : ∀ r < 6, Q.getD r [0, 0, 0, 0, 0, 0] = Q.getD r [] := by
          intro r hr
          have hr' : r < Q.length := by rw [hQ_sh.1]; exact hr
          simp [List.getD, List.getElem?_eq_getElem hr']
        simp only [base, Finset.sum_range_succ, Finset.sum_range_zero, List.range_succ, List.range_zero,
                   List.map_cons, List.map_nil, List.nil_append, List.cons_append,
                   List.getD_cons_zero, List.getD_cons_succ, Int.cast_mul, Int.cast_sub,
                   hQ_get 0 (by omega), hQ_get 1 (by omega), hQ_get 2 (by omega),
                   hQ_get 3 (by omega), hQ_get 4 (by omega), hQ_get 5 (by omega),
                   and_self, ↓reduceIte, one_ne_zero, and_false, false_and,
                   OfNat.ofNat_ne_zero, Int.cast_zero]
        ring
      have hfold_le : ∀ (ts : List (Nat × Nat × Int)) (M : List (List Int)),
          (M.length = 6 ∧ ∀ r ∈ M, r.length = 6) →
          (∀ t ∈ ts, t.1 < 11 ∧ t.2.1 < 11 ∧ 0 ≤ t.2.2) →
          quadFormList (ts.foldl (fun acc t =>
            let La := (L1DVecs pi).getD t.1 [0, 0, 0, 0, 0, 0]
            let Lb := (L1DVecs pi).getD t.2.1 [0, 0, 0, 0, 0, 0]
            outerSymAdd (-t.2.2) La Lb acc) M) y ≤ quadFormList M y := by
        intro ts
        induction ts with
        | nil => intro M _ _; exact le_refl _
        | cons t ts' ih =>
            intro M hM hts
            simp only [List.foldl_cons]
            have ht := hts t List.mem_cons_self
            have hnext_sh := outerSymAdd_shape (-t.2.2) ((L1DVecs pi).getD t.1 [0, 0, 0, 0, 0, 0])
              ((L1DVecs pi).getD t.2.1 [0, 0, 0, 0, 0, 0]) M
            have hrec := ih _ hnext_sh (fun t' ht' => hts t' (List.mem_cons_of_mem _ ht'))
            have hstep : quadFormList (outerSymAdd (-t.2.2) ((L1DVecs pi).getD t.1 [0, 0, 0, 0, 0, 0])
                ((L1DVecs pi).getD t.2.1 [0, 0, 0, 0, 0, 0]) M) y ≤ quadFormList M y := by
              rw [hy_eq, quadFormList_outerSymAdd (-t.2.2) _ _ M _ _ _ _ _ _
                    (L1DVecs_getD_len pi t.1) (L1DVecs_getD_len pi t.2.1) hM.1 hM.2, ← hy_eq]
              have hn_nn : (0 : K) ≤ (t.2.2 : K) := by exact_mod_cast ht.2.2
              have hLa : (0 : K) ≤ rowDot ((L1DVecs pi).getD t.1 [0, 0, 0, 0, 0, 0]) y := hL_nn t.1 ht.1
              have hLb : (0 : K) ≤ rowDot ((L1DVecs pi).getD t.2.1 [0, 0, 0, 0, 0, 0]) y := hL_nn t.2.1 ht.2.1
              have hprod_nn : (0 : K) ≤ (t.2.2 : K) * rowDot ((L1DVecs pi).getD t.1 [0, 0, 0, 0, 0, 0]) y *
                  rowDot ((L1DVecs pi).getD t.2.1 [0, 0, 0, 0, 0, 0]) y :=
                mul_nonneg (mul_nonneg hn_nn hLa) hLb
              push_cast
              linarith
            exact le_trans hrec hstep
      have hA_le_base : quadFormList (buildAMat pi cDen cTerms) y ≤ quadFormList base y := by
        unfold buildAMat
        exact hfold_le cTerms base hbase_sh (fun t ht => by
          have := hterms t ht; exact ⟨this.1.1, this.1.2, this.2⟩)
      have hbase_nn : (0 : K) ≤ (cDen : K) * ((twoDh2U1D : K) * (x0 0 - xStar 0) ^ 2 - quadFormList Q y) := by
        rw [← hbase_qf]; exact le_trans hA_nn hA_le_base
      have hcDenK : (0 : K) < (cDen : K) := Int.cast_pos.mpr hcDen_pos
      have hQ_le_U : quadFormList Q y ≤ (twoDh2U1D : K) * (x0 0 - xStar 0) ^ 2 := by
        by_contra hlt
        have hlt' : (twoDh2U1D : K) * (x0 0 - xStar 0) ^ 2 - quadFormList Q y < 0 := by linarith
        have hneg := mul_neg_of_pos_of_neg hcDenK hlt'
        linarith
      have htele := buildQ1DMat_upper_bound f g hsmooth xStar x0 hgStar σ hmono
      have hf_eq : f (pepNode g xStar x0 h1D 5) - f (pepNode g xStar x0 h1D 0) =
          f (gdIter g x0 h1D (Fin.last 4)) - f xStar := rfl
      rw [hf_eq] at htele
      have hnsq : normSq (fun r : Fin 1 => x0 r - xStar r) = (x0 0 - xStar 0) ^ 2 := by
        unfold normSq dot; simp only [Fin.sum_univ_one]; ring
      rw [hnsq]
      dsimp [twoDh2U1D] at hQ_le_U
      push_cast at hQ_le_U
      linarith

/-! ## 5. Complete 360-Permutation Reduction Theorem (`O(360)` Kernel Check) -/

def lexLt : List Nat → List Nat → Bool
  | [], _ :: _ => true
  | a :: as, b :: bs => if a < b then true else if a = b then lexLt as bs else false
  | _, _ => false

def isStrictlySorted : List (List Nat) → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => lexLt a b && isStrictlySorted (b :: rest)

def isValidHalfPerm (p : List Nat) : Bool :=
  decide (p.length = 6) &&
  ([0, 1, 2, 3, 4, 5].all fun v => p.contains v) &&
  decide (p.idxOf 0 < p.idxOf 1)

def checkAll360Coverage (certs : List CellCert) : Bool :=
  let pis := certs.map CellCert.pi
  decide (pis.length = 360) &&
  isStrictlySorted pis &&
  pis.all isValidHalfPerm

lemma lexLt_irrefl (a : List Nat) : lexLt a a = false := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
      unfold lexLt
      simp [ih]

lemma lexLt_trans (a b c : List Nat) :
    lexLt a b = true → lexLt b c = true → lexLt a c = true := by
  induction a generalizing b c with
  | nil =>
      cases b with
      | nil => intro h; simp [lexLt] at h
      | cons _ _ =>
          cases c with
          | nil => intro _ h; simp [lexLt] at h
          | cons _ _ => intros; rfl
  | cons x xs ih =>
      cases b with
      | nil => intro h; simp [lexLt] at h
      | cons y ys =>
          cases c with
          | nil => intro _ h; simp [lexLt] at h
          | cons z zs =>
              unfold lexLt
              intro h1 h2
              by_cases hxy : x < y
              · simp only [hxy, ↓reduceIte] at h1
                by_cases hyz : y < z
                · have hxz : x < z := Nat.lt_trans hxy hyz
                  simp [hxz]
                · by_cases hyzeq : y = z
                  · subst hyzeq; simp [hxy]
                  · simp [hyz, hyzeq] at h2
              · by_cases hxyeq : x = y
                · subst hxyeq
                  simp only [Nat.lt_irrefl, ↓reduceIte] at h1
                  by_cases hyz : x < z
                  · simp [hyz]
                  · by_cases hyzeq : x = z
                    · subst hyzeq
                      simp only [Nat.lt_irrefl, ↓reduceIte] at h2 ⊢
                      exact ih ys zs h1 h2
                    · simp [hyz, hyzeq] at h2
                · simp [hxy, hxyeq] at h1

lemma isStrictlySorted_pairwise (l : List (List Nat)) :
    isStrictlySorted l = true → l.Pairwise (fun a b => lexLt a b = true) := by
  induction l with
  | nil => intro _; exact List.Pairwise.nil
  | cons a rest ih =>
      cases rest with
      | nil => intro _; simp
      | cons b tail =>
          intro h
          unfold isStrictlySorted at h
          simp only [Bool.and_eq_true] at h
          have hp := ih h.2
          refine List.Pairwise.cons ?_ hp
          intro c hc
          rcases List.mem_cons.mp hc with rfl | hct
          · exact h.1
          · exact lexLt_trans a b c h.1 ((List.pairwise_cons.mp hp).1 c hct)

lemma isStrictlySorted_nodup (l : List (List Nat)) (h : isStrictlySorted l = true) : l.Nodup :=
  (isStrictlySorted_pairwise l h).imp (fun {a b} hlt hab => by
    subst hab
    have hirr := lexLt_irrefl a
    rw [hirr] at hlt
    exact Bool.false_ne_true hlt)

def permToList (σ : Equiv.Perm (Fin 6)) : List Nat :=
  (List.finRange 6).map fun k => (σ k).val

lemma permToList_injective : Function.Injective permToList := by
  intro σ₁ σ₂ h
  ext k
  have hk : k.val < 6 := k.isLt
  have h1 : (permToList σ₁)[k.val]'(by simp [permToList, hk]) = (σ₁ k).val := by simp [permToList]
  have h2 : (permToList σ₂)[k.val]'(by simp [permToList, hk]) = (σ₂ k).val := by simp [permToList]
  have heq : (permToList σ₁)[k.val]'(by simp [permToList, hk]) =
      (permToList σ₂)[k.val]'(by simp [permToList, hk]) := by simp [h]
  rw [h1, h2] at heq
  exact heq

lemma isValidHalfPerm_exists_perm (p : List Nat) (h : isValidHalfPerm p = true) :
    ∃ σ : Equiv.Perm (Fin 6), permToList σ = p ∧ σ.symm 0 < σ.symm 1 := by
  unfold isValidHalfPerm at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.contains_eq_mem] at h
  rcases h with ⟨⟨hlen, hmem⟩, hidx⟩
  have hsub : ({0, 1, 2, 3, 4, 5} : Finset Nat) ⊆ p.toFinset := by
    intro v hv
    rw [List.mem_toFinset]
    have hv' : v ∈ ([0, 1, 2, 3, 4, 5] : List Nat) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact hmem v hv'
  have hcard_le : p.toFinset.card ≤ ({0, 1, 2, 3, 4, 5} : Finset Nat).card := by
    have h6 : ({0, 1, 2, 3, 4, 5} : Finset Nat).card = 6 := by decide
    rw [h6, ← hlen]
    exact List.toFinset_card_le p
  have hfin_eq : ({0, 1, 2, 3, 4, 5} : Finset Nat) = p.toFinset :=
    Finset.eq_of_subset_of_card_le hsub hcard_le
  have hlt6 : ∀ k : Fin 6, p[k.val]'(by omega) < 6 := by
    intro k
    have hm : p[k.val]'(by omega) ∈ p.toFinset := List.mem_toFinset.mpr (List.getElem_mem _)
    rw [← hfin_eq] at hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    omega
  let f : Fin 6 → Fin 6 := fun k => ⟨p[k.val]'(by omega), hlt6 k⟩
  have hsurj : Function.Surjective f := by
    intro y
    have hy_mem : y.val ∈ ([0, 1, 2, 3, 4, 5] : List Nat) := by
      fin_cases y <;> decide
    have hy_p : y.val ∈ p := hmem y.val hy_mem
    rcases List.mem_iff_getElem.mp hy_p with ⟨i, hi, hget⟩
    refine ⟨⟨i, by omega⟩, ?_⟩
    ext; exact hget
  let σ : Equiv.Perm (Fin 6) := Equiv.ofBijective f ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩
  have hlist : permToList σ = p := by
    have hσ : ∀ k : Fin 6, (σ k).val = p[k.val]'(by omega) := fun _ => rfl
    apply List.ext_getElem
    · simp [permToList, hlen]
    · intro i hi1 hi2
      simp only [permToList, List.getElem_map, List.getElem_finRange, hσ]
      rfl
  refine ⟨σ, hlist, ?_⟩
  have h0 : p.idxOf 0 = (σ.symm 0).val := by rw [← hlist]; exact pi_idxOf_eq σ 0
  have h1 : p.idxOf 1 = (σ.symm 1).val := by rw [← hlist]; exact pi_idxOf_eq σ 1
  rw [h0, h1] at hidx
  exact Fin.lt_def.mpr hidx

lemma card_halfPerms :
    (Finset.univ.filter (fun σ : Equiv.Perm (Fin 6) => σ.symm 0 < σ.symm 1)).card = 360 := by
  set S1 := Finset.univ.filter (fun σ : Equiv.Perm (Fin 6) => σ.symm 0 < σ.symm 1)
  set S2 := Finset.univ.filter (fun σ : Equiv.Perm (Fin 6) => σ.symm 1 < σ.symm 0)
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro σ h1 h2
    simp only [S1, S2, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact lt_asymm h1 h2
  have hunion : S1 ∪ S2 = Finset.univ := by
    ext σ
    simp only [S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have hne : σ.symm 0 ≠ σ.symm 1 := fun h => by
      have := σ.symm.injective h
      exact absurd this (by decide)
    exact lt_or_gt_of_ne hne
  have hbij : S1.card = S2.card := by
    refine Finset.card_bij (fun σ _ => σ.trans (Equiv.swap (0 : Fin 6) 1)) ?_ ?_ ?_
    · intro σ hσ
      simp only [S1, S2, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      have he0 : (σ.trans (Equiv.swap (0 : Fin 6) 1)).symm 0 = σ.symm 1 := by simp
      have he1 : (σ.trans (Equiv.swap (0 : Fin 6) 1)).symm 1 = σ.symm 0 := by simp
      rw [he0, he1]; exact hσ
    · intro σ₁ _ σ₂ _ h
      ext k
      have hk := congr_arg (fun e : Equiv.Perm (Fin 6) => e k) h
      exact congr_arg Fin.val ((Equiv.swap (0 : Fin 6) 1).injective hk)
    · intro τ hτ
      refine ⟨τ.trans (Equiv.swap (0 : Fin 6) 1), ?_, ?_⟩
      · simp only [S1, S2, Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
        have he0 : (τ.trans (Equiv.swap (0 : Fin 6) 1)).symm 0 = τ.symm 1 := by simp
        have he1 : (τ.trans (Equiv.swap (0 : Fin 6) 1)).symm 1 = τ.symm 0 := by simp
        rw [he0, he1]; exact hτ
      · ext k; simp
  have htot : S1.card + S2.card = 720 := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ,
        Fintype.card_perm, Fintype.card_fin]
    rfl
  omega

lemma allHalfPerms_mem_of_checkAll360Coverage (certs : List CellCert)
    (hcov : checkAll360Coverage certs = true)
    (σ : Equiv.Perm (Fin 6)) (h01 : σ.symm 0 < σ.symm 1) :
    permToList σ ∈ certs.map CellCert.pi := by
  unfold checkAll360Coverage at hcov
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hcov
  rcases hcov with ⟨⟨hlen, hsort⟩, hvalid⟩
  set pis := certs.map CellCert.pi
  set S1 := Finset.univ.filter (fun τ : Equiv.Perm (Fin 6) => τ.symm 0 < τ.symm 1)
  have hnodup : pis.Nodup := isStrictlySorted_nodup pis hsort
  have hsub : pis.toFinset ⊆ S1.image permToList := by
    intro p hp
    rw [List.mem_toFinset] at hp
    rcases isValidHalfPerm_exists_perm p (hvalid p hp) with ⟨τ, rfl, hτ⟩
    exact Finset.mem_image.mpr ⟨τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hτ⟩, rfl⟩
  have hcard : (S1.image permToList).card ≤ pis.toFinset.card := by
    rw [Finset.card_image_of_injective S1 permToList_injective, card_halfPerms,
        List.toFinset_card_of_nodup hnodup, hlen]
  have heq : pis.toFinset = S1.image permToList :=
    Finset.eq_of_subset_of_card_le hsub hcard
  have hmem : permToList σ ∈ pis.toFinset := by
    rw [heq]
    exact Finset.mem_image.mpr ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h01⟩, rfl⟩
  exact List.mem_toFinset.mp hmem

/-- Master 1D Upper-Bound Reduction: if a certificate list `certs` passes `checkAll360Coverage`
    and every entry passes `checkCellCertBool`, then EVERY 1D 1-smooth convex
    function `(f, g)` with `g xStar = 0` satisfies `f(x_4) - f(x_*) ≤ (62339 / 2000000) (x_0 - x_*)²`! -/
theorem oneD_upper_bound_of_certs {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (certs : List CellCert)
    (hall_valid : certs.all checkCellCertBool = true)
    (hall_covered : checkAll360Coverage certs = true)
    (f : (Fin 1 → K) → K) (g : (Fin 1 → K) → (Fin 1 → K))
    (hsmooth : IsOneSmoothConvex f g) (xStar x0 : Fin 1 → K) (hgStar : g xStar = 0) :
    f (gdIter g x0 h1D (Fin.last 4)) - f xStar ≤
      (62339 / 2000000 : K) * normSq (fun r => x0 r - xStar r) := by
  -- Helper proving the bound whenever xStar 0 < x0 0
  have hstrict : ∀ (f' : (Fin 1 → K) → K) (g' : (Fin 1 → K) → (Fin 1 → K)),
      IsOneSmoothConvex f' g' → ∀ (xs x' : Fin 1 → K), g' xs = 0 → xs 0 < x' 0 →
      f' (gdIter g' x' h1D (Fin.last 4)) - f' xs ≤
        (62339 / 2000000 : K) * normSq (fun r => x' r - xs r) := by
    intro f' g' hs' xs x' hgs' hlt
    let z : Fin 6 → K := fun i => pepNode g' xs x' h1D i 0
    let σ : Equiv.Perm (Fin 6) := Tuple.sort z
    have hmono : Monotone (z ∘ σ) := Tuple.monotone_sort z
    have h01 : σ.symm 0 < σ.symm 1 := by
      by_contra hle
      have hge : σ.symm 1 ≤ σ.symm 0 := not_lt.mp hle
      have hz := hmono hge
      have hz0 : z 0 = xs 0 := rfl
      have hz1 : z 1 = x' 0 := rfl
      simp only [Function.comp_apply, Equiv.apply_symm_apply, hz0, hz1] at hz
      linarith
    have hcov := allHalfPerms_mem_of_checkAll360Coverage certs hall_covered σ h01
    rw [List.mem_map] at hcov
    rcases hcov with ⟨cert, hcert_mem, hcert_pi⟩
    rw [List.all_eq_true] at hall_valid
    exact cellCert_sound f' g' hs' xs x' hgs' hlt σ hmono cert hcert_pi (hall_valid cert hcert_mem)
  rcases lt_trichotomy (xStar 0) (x0 0) with hlt | heq | hgt
  · exact hstrict f g hsmooth xStar x0 hgStar hlt
  · have hx_eq : x0 = xStar := by ext r; fin_cases r; exact heq.symm
    subst hx_eq
    rw [gdIter_const_of_eq_xStar g x0 hgStar h1D (Fin.last 4)]
    have hnsq : normSq (fun r : Fin 1 => x0 r - x0 r) = 0 := by
      unfold normSq dot; simp
    rw [hnsq]; linarith
  · -- Reflect x ↦ -x so (-xStar) 0 < (-x0) 0!
    let f' : (Fin 1 → K) → K := fun x => f (fun r => -x r)
    let g' : (Fin 1 → K) → (Fin 1 → K) := fun x r => -g (fun s => -x s) r
    have hs' : IsOneSmoothConvex f' g' := oneSmooth_reflect_1d f g hsmooth
    have hgs' : g' (fun r => -xStar r) = 0 := by
      ext r; dsimp [g']
      have hneg : (fun s => - -xStar s) = xStar := by ext s; exact neg_neg _
      rw [hneg, hgStar]; simp
    have href := hstrict f' g' hs' (fun r => -xStar r) (fun r => -x0 r) hgs' (by linarith)
    rw [gdIter_reflect_1d] at href
    dsimp [f'] at href
    have hnn1 : (fun r => - -gdIter g x0 h1D (Fin.last 4) r) = gdIter g x0 h1D (Fin.last 4) := by
      ext r; exact neg_neg _
    have hnn2 : (fun r => - -xStar r) = xStar := by ext r; exact neg_neg _
    change f (fun r => - -gdIter g x0 h1D (Fin.last 4) r) - f (fun r => - -xStar r) ≤
        (62339 / 2000000 : K) * normSq (fun r => -x0 r - -xStar r) at href
    rw [hnn1, hnn2] at href
    have hnsq : normSq (fun r : Fin 1 => -x0 r - -xStar r) = normSq (fun r : Fin 1 => x0 r - xStar r) := by
      unfold normSq dot; simp only [Fin.sum_univ_one]; ring
    rw [hnsq] at href
    exact href

end ObsfN4Global
