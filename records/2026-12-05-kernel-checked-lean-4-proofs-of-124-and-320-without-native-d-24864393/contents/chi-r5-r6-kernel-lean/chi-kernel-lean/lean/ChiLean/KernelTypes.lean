/-!
# Mathlib-free integer certificate types and Boolean checks

This file uses Lean core only (no Mathlib imports):
- Keeping data definitions (`*Data.lean`) and `decide +kernel` proofs (`*Check.lean`) free of
  Mathlib avoids Mathlib's 740k-constant `OfNat`/`Neg` typeclass table during literal elaboration
  and executes `decide +kernel` in a minimal core environment (**0 axioms** on the certificate
  equality theorems themselves).
- `ChiLean.KernelCert` imports both `Mathlib`/`ChiLean.Cert` and `ChiLean.KernelTypes` to bridge
  accepted certificates to `EuclideanSpace ℝ (Fin n)` and `(unitDistGraph n).chromaticNumber`.
-/

namespace ChiLean

/-! ### 1. Inductive Binary Trie `BTree` for $O(\log N)$ Kernel Lookups -/

inductive BTree (α : Type) where
  | empty : BTree α
  | node  : Option α → BTree α → BTree α → BTree α

def btreeGet? {α : Type} : BTree α → Nat → Option α
  | .empty, _ => none
  | .node v _ _, 0 => v
  | .node _ l r, k + 1 =>
      if k % 2 == 0 then btreeGet? l (k / 2) else btreeGet? r (k / 2)

def btreeAll {α : Type} (p : α → Bool) : BTree α → Bool
  | .empty => true
  | .node none l r => btreeAll p l && btreeAll p r
  | .node (some x) l r => p x && btreeAll p l && btreeAll p r

def btreeNonEmpty {α : Type} : BTree α → Bool
  | .empty => false
  | .node (some _) _ _ => true
  | .node none l r => btreeNonEmpty l || btreeNonEmpty r

def btreeVals {α : Type} : BTree α → List α
  | .empty => []
  | .node none l r => btreeVals l ++ btreeVals r
  | .node (some x) l r => x :: (btreeVals l ++ btreeVals r)

theorem btreeAll_node_none {α : Type} (p : α → Bool) (l r : BTree α)
    (hl : btreeAll p l = true) (hr : btreeAll p r = true) :
    btreeAll p (.node none l r) = true := by
  simp [btreeAll, hl, hr]

theorem btreeAll_node_some {α : Type} (p : α → Bool) (v : α) (l r : BTree α)
    (hv : p v = true) (hl : btreeAll p l = true) (hr : btreeAll p r = true) :
    btreeAll p (.node (some v) l r) = true := by
  simp [btreeAll, hv, hl, hr]

/-! ### 2. Pure-Integer List Vectors and Matrices -/

def headZ : List Int → Int
  | x :: _ => x
  | [] => 0

def tailZ : List Int → List Int
  | _ :: xs => xs
  | [] => []

def getZ : Nat → List Int → Int
  | 0, xs => headZ xs
  | k + 1, xs => getZ k (tailZ xs)

def headNat : List Nat → Nat
  | x :: _ => x
  | [] => 0

def tailNat : List Nat → List Nat
  | _ :: xs => xs
  | [] => []

def getNat : Nat → List Nat → Nat
  | 0, xs => headNat xs
  | k + 1, xs => getNat k (tailNat xs)

def headRow : List (List Int) → List Int
  | r :: _ => r
  | [] => []

def tailRows : List (List Int) → List (List Int)
  | _ :: rs => rs
  | [] => []

def getRow : Nat → List (List Int) → List Int
  | 0, rs => headRow rs
  | k + 1, rs => getRow k (tailRows rs)

def dotZ : Nat → List Int → List Int → Int
  | 0, _, _ => 0
  | n + 1, xs, ys => headZ xs * headZ ys + dotZ n (tailZ xs) (tailZ ys)

def matVecZ : Nat → Nat → List (List Int) → List Int → List Int
  | 0, _, _, _ => []
  | m + 1, n, rs, z => dotZ n (headRow rs) z :: matVecZ m n (tailRows rs) z

def colZ : Nat → Nat → List (List Int) → List Int
  | 0, _, _ => []
  | m + 1, j, rs => getZ j (headRow rs) :: colZ m j (tailRows rs)

def beqListZ : Nat → List Int → List Int → Bool
  | 0, _, _ => true
  | n + 1, xs, ys => (headZ xs == headZ ys) && beqListZ n (tailZ xs) (tailZ ys)

def allZeroN : Nat → List Int → Bool
  | 0, _ => true
  | n + 1, xs => (headZ xs == 0) && allZeroN n (tailZ xs)

def allZeroList : List Int → Bool
  | [] => true
  | x :: xs => (x == 0) && allZeroList xs

def forallRange : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | k + 1, p => forallRange k p && p k

def prodNat : Nat → List Nat → Nat
  | 0, _ => 1
  | r + 1, ms => headNat ms * prodNat r (tailNat ms)

/-! ### 3. Certificate Structures and Pure-Integer Checkers -/

structure FacetZ where
  f      : List Int
  Lf     : List Int
  normSq : Int

structure StepZ where
  fIdx : Nat
  tNum : Int
  tDen : Nat
  nb   : Nat

structure VEntryZ where
  w     : List Int
  dE    : Nat
  eT    : List (List Int)
  steps : List StepZ

structure HalfspaceZ where
  g  : List Int
  dg : Nat
  M  : Int

structure SepEntryZ where
  z    : List Int
  uPos : Nat
  uNeg : Nat

structure KernelCert where
  n     : Nat
  r     : Nat
  dl    : Nat
  dM    : Nat
  dv    : Nat
  L     : List (List Int)
  Minv  : List (List Int)
  rows  : List (List Int)
  mods  : List Nat
  B     : List Nat
  fTree : BTree FacetZ
  vTree : BTree VEntryZ
  hTree : BTree HalfspaceZ
  seps  : List SepEntryZ

def defaultStep : StepZ := ⟨0, 0, 1, 0⟩

def headStep : List StepZ → StepZ
  | s :: _ => s
  | [] => defaultStep

def tailSteps : List StepZ → List StepZ
  | _ :: ss => ss
  | [] => []

def getStep : Nat → List StepZ → StepZ
  | 0, ss => headStep ss
  | k + 1, ss => getStep k (tailSteps ss)

def buildVRows : Nat → List StepZ → BTree FacetZ → List (List Int)
  | 0, _, _ => []
  | m + 1, ss, fTree =>
      let lf := match btreeGet? fTree (headStep ss).fIdx with
        | some fc => fc.Lf
        | none => []
      lf :: buildVRows m (tailSteps ss) fTree

def checkInv (n dl dM : Nat) (Minv L : List (List Int)) : Bool :=
  forallRange n fun i =>
    forallRange n fun j =>
      dotZ n (getRow i Minv) (colZ n j L) ==
        (if i == j then (dM : Int) * (dl : Int) else 0)

def checkMods (r k : Nat) (mods : List Nat) : Bool :=
  (forallRange r fun i => decide (0 < getNat i mods)) && (prodNat r mods == k)

def checkBoxBound (n dM : Nat) (Minv : List (List Int)) (B : List Nat) : Bool :=
  forallRange n fun j =>
    let rj := getRow j Minv
    decide (4 * dotZ n rj rj ≤ ((getNat j B : Int) * (dM : Int)) ^ 2)

def checkFacet (n : Nat) (L : List (List Int)) (fc : FacetZ) : Bool :=
  beqListZ n fc.Lf (matVecZ n n L fc.f) && (fc.normSq == dotZ n fc.Lf fc.Lf)

def checkVertex (n dl dv : Nat) (fTree : BTree FacetZ) (vTree : BTree VEntryZ) (ve : VEntryZ) : Bool :=
  decide (4 * dotZ n ve.w ve.w < (dv : Int) * (dv : Int)) &&
  decide (0 < ve.dE) &&
  (forallRange n fun j =>
    let s := getStep j ve.steps
    match btreeGet? fTree s.fIdx with
    | none => false
    | some fc =>
      (2 * (dl : Int) * dotZ n fc.Lf ve.w == (dv : Int) * fc.normSq) &&
      decide (0 < s.tNum) &&
      decide (0 < s.tDen) &&
      match btreeGet? vTree s.nb with
      | none => false
      | some nbVe =>
        let ej := colZ n j ve.eT
        let scale : Int := (ve.dE : Int) * (s.tDen : Int)
        let stepScale : Int := (dv : Int) * s.tNum
        forallRange n fun k =>
          getZ k ve.w * scale + stepScale * getZ k ej == getZ k nbVe.w * scale) &&
  (let vRows := buildVRows n ve.steps fTree
   forallRange n fun k =>
     forallRange n fun l =>
       dotZ n (getRow k ve.eT) (colZ n l vRows) ==
         (if k == l then -((ve.dE : Int) * (dl : Int)) else 0))

def checkHalfspace (n : Nat) (vTree : BTree VEntryZ) (h : HalfspaceZ) : Bool :=
  decide (0 < h.dg) &&
  btreeAll (fun ve => decide (dotZ n h.g ve.w ≤ h.M)) vTree

/-! ### 4. Branch-and-Prune Sublattice Enumeration (`forallBoxKer`) -/

abbrev RowState := List (Int × List Int × Nat)

def initRowState : Nat → List (List Int) → List Nat → RowState
  | 0, _, _ => []
  | r + 1, rs, ms => (0, headRow rs, headNat ms) :: initRowState r (tailRows rs) (tailNat ms)

def stepRows (st : RowState) (x : Int) : RowState :=
  st.map fun (acc, rem, m) => (acc + headZ rem * x, tailZ rem, m)

def rowsFeasible : RowState → Bool
  | [] => true
  | (acc, rem, m) :: rest =>
      (if allZeroList rem then acc % (m : Int) == 0 else true) && rowsFeasible rest

def rangeInt (lo : Int) : Nat → List Int
  | 0 => []
  | k + 1 => lo :: rangeInt (lo + 1) k

def forallList {α : Type} (p : α → Bool) : List α → Bool
  | [] => true
  | x :: xs => p x && forallList p xs

def forallBoxKer : (m : Nat) → List Nat → RowState → (List Int → Bool) → List Int → Bool
  | 0, _, st, P, revAcc =>
      if rowsFeasible st then P revAcc.reverse else true
  | m + 1, bs, st, P, revAcc =>
      let b := headNat bs
      forallList (fun x =>
        let st' := stepRows st x
        if rowsFeasible st' then
          forallBoxKer m (tailNat bs) st' P (x :: revAcc)
        else true) (rangeInt (-(b : Int)) (2 * b + 1))

def findSep (n : Nat) (d : List Int) : List SepEntryZ → Option (Nat × Nat)
  | [] => none
  | s :: ss => if beqListZ n d s.z then some (s.uPos, s.uNeg) else findSep n d ss

def checkPoint (n dl dv : Nat) (L : List (List Int)) (hTree : BTree HalfspaceZ)
    (seps : List SepEntryZ) (d : List Int) : Bool :=
  if allZeroN n d then true
  else
    let Lz := matVecZ n n L d
    if decide (4 * (dl : Int) * (dl : Int) ≤ dotZ n Lz Lz) then true
    else
      match findSep n d seps with
      | none => false
      | some (u1, u2) =>
        match btreeGet? hTree u1, btreeGet? hTree u2 with
        | some h1, some h2 =>
          (h1.dg == h2.dg) &&
          (forallRange n fun i => getZ i h2.g == -(getZ i h1.g)) &&
          let gap : Int := (dv : Int) * dotZ n Lz h1.g - (dl : Int) * (h1.M + h2.M)
          decide (0 < gap) &&
          decide (((dl : Int) * (dv : Int)) ^ 2 * dotZ n h1.g h1.g < gap * gap)
        | _, _ => false

def checkHeader (c : KernelCert) (k : Nat) : Bool :=
  decide (0 < c.dl) && decide (0 < c.dM) && decide (0 < c.dv) &&
  btreeNonEmpty c.vTree &&
  checkInv c.n c.dl c.dM c.Minv c.L &&
  checkMods c.r k c.mods &&
  checkBoxBound c.n c.dM c.Minv c.B &&
  btreeAll (checkFacet c.n c.L) c.fTree

def checkVertices (c : KernelCert) : Bool :=
  btreeAll (checkVertex c.n c.dl c.dv c.fTree c.vTree) c.vTree

def checkHalfspaces (c : KernelCert) : Bool :=
  btreeAll (checkHalfspace c.n c.vTree) c.hTree

def checkSublattice (c : KernelCert) : Bool :=
  let st0 := initRowState c.r c.rows c.mods
  if rowsFeasible st0 then
    forallBoxKer c.n c.B st0 (checkPoint c.n c.dl c.dv c.L c.hTree c.seps) []
  else true

def checkKernelCert (c : KernelCert) (k : Nat) : Bool :=
  checkHeader c k && checkVertices c && checkHalfspaces c && checkSublattice c

end ChiLean
