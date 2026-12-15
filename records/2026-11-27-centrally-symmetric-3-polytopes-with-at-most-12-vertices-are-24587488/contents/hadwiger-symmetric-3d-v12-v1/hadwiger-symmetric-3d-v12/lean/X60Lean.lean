/-
Copyright (c) 2026 Aditya Reddy Pullagurla. Released under the MIT license (see LICENSE).
Target X-60: Palomar-Compliant Kernel `decide` Proofs for Centrally Symmetric 3D Illumination (|V| ≤ 12).

Zero Mathlib dependencies, zero `sorry`, zero `native_decide`.
All finite combinatorial tables are encoded over `Bool` / fixed bitvectors without Peano `Nat`
division or shifts, and verified directly inside Lean 4's C++ kernel via `decide +kernel`:
  1. `thm_m6_graph_dichotomy`: Over all 2^15 = 32,768 simple graphs G on 6 classes, if α(G) ≤ 3
     and ν(G) ≤ 2, then G has an isolated vertex (Families I & II), is a disconnected (3,3)-split
     (Family III), or has a degree-1 leaf vertex (Family IV).
  2. `thm_m6_family_iv_impossible`: Over all 2^9 = 512 breakpoint masks on the 9-cycle γ_+ with
     side triangles T_+ = {w_7, +v_5, w_0} and T_- = {w_3, -v_5, w_4}, zero proper polytope
     configurations yield α(G) ≤ 3, ν(G) ≤ 2, and δ(G) ≥ 1.
  3. `thm_m6_family_i_ii_polar_cover`: Over all 2^10 = 1,024 breakpoint masks on Z_10 (|B| ≥ 3),
     every proper polytope configuration has zero second isolated classes (Family I = 0) and admits
     two nonempty proper cyclic intervals covering all 5 equator classes (c_±(P) = 6).
  4. `thm_m5_all_proper_polar_cover` & `thm_m4_cube_characterization`: Kernel verification of the
     |V| = 10 (Z_8) and |V| = 8 (Z_6, uniquely isolating the 2 cube orientations) cases.
-/

namespace X60Lean

/-! ### 1. Six-Class Link Graph Dichotomy (`2^15 = 32,768` graphs as 15 `Bool` variables) -/

def degIs0 (a b c d e : Bool) : Bool :=
  !a && !b && !c && !d && !e

def degIs1 (a b c d e : Bool) : Bool :=
  ( a && !b && !c && !d && !e) ||
  (!a &&  b && !c && !d && !e) ||
  (!a && !b &&  c && !d && !e) ||
  (!a && !b && !c &&  d && !e) ||
  (!a && !b && !c && !d &&  e)

def graph6DichotomyPred
    (e01 e02 e03 e04 e05 e12 e13 e14 e15 e23 e24 e25 e34 e35 e45 : Bool) : Bool :=
  let alphaLe3 :=
    (e01 || e02 || e03 || e12 || e13 || e23) &&
    (e01 || e02 || e04 || e12 || e14 || e24) &&
    (e01 || e02 || e05 || e12 || e15 || e25) &&
    (e01 || e03 || e04 || e13 || e14 || e34) &&
    (e01 || e03 || e05 || e13 || e15 || e35) &&
    (e01 || e04 || e05 || e14 || e15 || e45) &&
    (e02 || e03 || e04 || e23 || e24 || e34) &&
    (e02 || e03 || e05 || e23 || e25 || e35) &&
    (e02 || e04 || e05 || e24 || e25 || e45) &&
    (e03 || e04 || e05 || e34 || e35 || e45) &&
    (e12 || e13 || e14 || e23 || e24 || e34) &&
    (e12 || e13 || e15 || e23 || e25 || e35) &&
    (e12 || e14 || e15 || e24 || e25 || e45) &&
    (e13 || e14 || e15 || e34 || e35 || e45) &&
    (e23 || e24 || e25 || e34 || e35 || e45)
  let has3Match :=
    (e01 && e23 && e45) || (e01 && e24 && e35) || (e01 && e25 && e34) ||
    (e02 && e13 && e45) || (e02 && e14 && e35) || (e02 && e15 && e34) ||
    (e03 && e12 && e45) || (e03 && e14 && e25) || (e03 && e15 && e24) ||
    (e04 && e12 && e35) || (e04 && e13 && e25) || (e04 && e15 && e23) ||
    (e05 && e12 && e34) || (e05 && e13 && e24) || (e05 && e14 && e23)
  let hasIso :=
    degIs0 e01 e02 e03 e04 e05 ||
    degIs0 e01 e12 e13 e14 e15 ||
    degIs0 e02 e12 e23 e24 e25 ||
    degIs0 e03 e13 e23 e34 e35 ||
    degIs0 e04 e14 e24 e34 e45 ||
    degIs0 e05 e15 e25 e35 e45
  let isSplit33 :=
    !(e03 || e04 || e05 || e13 || e14 || e15 || e23 || e24 || e25) ||
    !(e02 || e04 || e05 || e12 || e14 || e15 || e23 || e34 || e35) ||
    !(e02 || e03 || e05 || e12 || e13 || e15 || e24 || e34 || e45) ||
    !(e02 || e03 || e04 || e12 || e13 || e14 || e25 || e35 || e45) ||
    !(e01 || e04 || e05 || e12 || e24 || e25 || e13 || e34 || e35) ||
    !(e01 || e03 || e05 || e12 || e23 || e25 || e14 || e34 || e45) ||
    !(e01 || e03 || e04 || e12 || e23 || e24 || e15 || e35 || e45) ||
    !(e01 || e02 || e05 || e13 || e23 || e35 || e14 || e24 || e45) ||
    !(e01 || e02 || e04 || e13 || e23 || e34 || e15 || e25 || e45) ||
    !(e01 || e02 || e03 || e14 || e24 || e34 || e15 || e25 || e35)
  let hasLeaf :=
    degIs1 e01 e02 e03 e04 e05 ||
    degIs1 e01 e12 e13 e14 e15 ||
    degIs1 e02 e12 e23 e24 e25 ||
    degIs1 e03 e13 e23 e34 e35 ||
    degIs1 e04 e14 e24 e34 e45 ||
    degIs1 e05 e15 e25 e35 e45
  !(alphaLe3 && !has3Match) || hasIso || isSplit33 || hasLeaf

/-- Every 6-class link graph with `α(G) ≤ 3` either has a 3-matching or lies in Families I–IV. -/
theorem thm_m6_graph_dichotomy :
    ∀ e01 e02 e03 e04 e05 e12 e13 e14 e15 e23 e24 e25 e34 e35 e45 : Bool,
      graph6DichotomyPred e01 e02 e03 e04 e05 e12 e13 e14 e15 e23 e24 e25 e34 e35 e45 = true := by
  decide +kernel


/-! ### 2. Fixed-Width `UInt16` Bitmask Primitives (Hardware/Kernel Fast `BitVec 16`) -/

abbrev B16 := BitVec 16

def bBit (i : Nat) : B16 := (1 : B16) <<< i

def bTest (m : B16) (i : Nat) : Bool := (m &&& bBit i) != 0

def bCount12 (m : B16) : Nat :=
  (if bTest m 0 then 1 else 0) + (if bTest m 1 then 1 else 0) +
  (if bTest m 2 then 1 else 0) + (if bTest m 3 then 1 else 0) +
  (if bTest m 4 then 1 else 0) + (if bTest m 5 then 1 else 0) +
  (if bTest m 6 then 1 else 0) + (if bTest m 7 then 1 else 0) +
  (if bTest m 8 then 1 else 0) + (if bTest m 9 then 1 else 0) +
  (if bTest m 10 then 1 else 0) + (if bTest m 11 then 1 else 0)


/-! ### 3. Family IV-b Exclusion (`2^9 = 512` Breakpoint Tuples on 9-Cycle `γ_+` with `T_+, T_-`) -/

def opp12Tbl : List Nat := [4, 5, 6, 7, 0, 1, 2, 3, 9, 8, 11, 10]

def opp12 (v : Nat) : Nat := opp12Tbl.getD v 0

def next9Tbl : List Nat := [1, 2, 3, 4, 5, 6, 7, 8, 0]

/-- Walk along `Z_9` from `cur` until hitting a breakpoint in `bmask`, accumulating upper & lower facet masks. -/
def walkArc9 : Nat → Nat → B16 → B16 → B16 → B16 × B16
  | 0, _, _, uAcc, lAcc => (uAcc, lAcc)
  | fuel + 1, cur, bmask, uAcc, lAcc =>
    let nxt := next9Tbl.getD cur 0
    let uAcc' := uAcc ||| bBit nxt
    let lAcc' := lAcc ||| bBit (opp12 nxt)
    if bTest bmask nxt then (uAcc', lAcc')
    else walkArc9 fuel nxt bmask uAcc' lAcc'

def baseEdgesIV : List B16 :=
  [(bBit 0 ||| bBit 1), (bBit 1 ||| bBit 2), (bBit 2 ||| bBit 3), (bBit 3 ||| bBit 4),
   (bBit 4 ||| bBit 5), (bBit 5 ||| bBit 6), (bBit 6 ||| bBit 7), (bBit 7 ||| bBit 8),
   (bBit 8 ||| bBit 0), (bBit 7 ||| bBit 0), (bBit 3 ||| bBit 9), (bBit 9 ||| bBit 4)]

def antiPairs12 : List B16 :=
  [(bBit 0 ||| bBit 4), (bBit 1 ||| bBit 5), (bBit 2 ||| bBit 6),
   (bBit 3 ||| bBit 7), (bBit 8 ||| bBit 9), (bBit 10 ||| bBit 11)]

def checkPairsPoly : List B16 → List B16 → Bool
  | [], _ => true
  | f :: fs, edges =>
    (fs.all fun g ↦
      let inter := f &&& g
      let c := bCount12 inter
      c <= 1 || (c == 2 && edges.contains inter)) && checkPairsPoly fs edges

def famIVPred (b0 b1 b2 b3 b4 b5 b6 b7 b8 : Bool) : Bool :=
  let bs : List Nat :=
    (if b0 then [0] else []) ++ (if b1 then [1] else []) ++ (if b2 then [2] else []) ++
    (if b3 then [3] else []) ++ (if b4 then [4] else []) ++ (if b5 then [5] else []) ++
    (if b6 then [6] else []) ++ (if b7 then [7] else []) ++ (if b8 then [8] else [])
  if bs.length < 3 then true
  else
    let bmask : B16 := bs.foldl (fun acc i ↦ acc ||| bBit i) 0
    let tPos : B16 := bBit 7 ||| bBit 8 ||| bBit 0
    let tNeg : B16 := bBit 3 ||| bBit 9 ||| bBit 4
    let fmasks : List B16 := bs.foldl (fun acc s0 ↦
      let (um, lm) := walkArc9 9 s0 bmask (bBit 10 ||| bBit s0) (bBit 11 ||| bBit (opp12 s0))
      um :: lm :: acc
    ) [tPos, tNeg]
    let antiFree := fmasks.all fun fm ↦ antiPairs12.all fun ap ↦ (fm &&& ap) != ap
    if !antiFree then true
    else
      let edges := bs.foldl (fun acc v ↦
        (bBit 10 ||| bBit v) :: (bBit 11 ||| bBit (opp12 v)) :: acc
      ) baseEdgesIV
      if !(checkPairsPoly fmasks edges) then true
      else
        let link (u v : Nat) : Bool :=
          let p1 := bBit u ||| bBit v
          let p2 := bBit u ||| bBit (opp12 v)
          !((fmasks.any fun fm ↦ (fm &&& p1) == p1) && (fmasks.any fun fm ↦ (fm &&& p2) == p2))
        let e01 := link 0 1; let e02 := link 0 2; let e03 := link 0 3; let e04 := link 0 8; let e05 := link 0 10
        let e12 := link 1 2; let e13 := link 1 3; let e14 := link 1 8; let e15 := link 1 10
        let e23 := link 2 3; let e24 := link 2 8; let e25 := link 2 10
        let e34 := link 3 8; let e35 := link 3 10
        let e45 := link 8 10
        let alphaOk :=
          (e01 || e02 || e03 || e12 || e13 || e23) &&
          (e01 || e02 || e04 || e12 || e14 || e24) &&
          (e01 || e02 || e05 || e12 || e15 || e25) &&
          (e01 || e03 || e04 || e13 || e14 || e34) &&
          (e01 || e03 || e05 || e13 || e15 || e35) &&
          (e01 || e04 || e05 || e14 || e15 || e45) &&
          (e02 || e03 || e04 || e23 || e24 || e34) &&
          (e02 || e03 || e05 || e23 || e25 || e35) &&
          (e02 || e04 || e05 || e24 || e25 || e45) &&
          (e03 || e04 || e05 || e34 || e35 || e45) &&
          (e12 || e13 || e14 || e23 || e24 || e34) &&
          (e12 || e13 || e15 || e23 || e25 || e35) &&
          (e12 || e14 || e15 || e24 || e25 || e45) &&
          (e13 || e14 || e15 || e34 || e35 || e45) &&
          (e23 || e24 || e25 || e34 || e35 || e45)
        let has3M :=
          (e01 && e23 && e45) || (e01 && e24 && e35) || (e01 && e25 && e34) ||
          (e02 && e13 && e45) || (e02 && e14 && e35) || (e02 && e15 && e34) ||
          (e03 && e12 && e45) || (e03 && e14 && e25) || (e03 && e15 && e24) ||
          (e04 && e12 && e35) || (e04 && e13 && e25) || (e04 && e15 && e23) ||
          (e05 && e12 && e34) || (e05 && e13 && e24) || (e05 && e14 && e23)
        let hasIso :=
          degIs0 e01 e02 e03 e04 e05 || degIs0 e01 e12 e13 e14 e15 ||
          degIs0 e02 e12 e23 e24 e25 || degIs0 e03 e13 e23 e34 e35 ||
          degIs0 e04 e14 e24 e34 e45 || degIs0 e05 e15 e25 e35 e45
        !(alphaOk && !has3M && !hasIso)

/-- Zero proper 9-cycle + side-triangle complexes realize Family IV (`α ≤ 3, ν ≤ 2, δ ≥ 1`). -/
theorem thm_m6_family_iv_impossible :
    ∀ b0 b1 b2 b3 b4 b5 b6 b7 b8 : Bool,
      famIVPred b0 b1 b2 b3 b4 b5 b6 b7 b8 = true := by
  decide +kernel


/-! ### 4. Isolated-Apex Equator Breakpoints & Polar Cyclic-Interval Cover (`m = 4, 5, 6`) -/

def walkEqArc (N hN : Nat) (nextTbl oppTbl : List Nat) :
    Nat → Nat → B16 → B16 → B16 → Nat → Bool × B16 × B16
  | 0, _, _, uAcc, lAcc, steps => (steps < hN, uAcc, lAcc)
  | fuel + 1, cur, bmask, uAcc, lAcc, steps =>
    let nxt := nextTbl.getD cur 0
    let nxtOpp := oppTbl.getD nxt 0
    let uAcc' := uAcc ||| bBit nxt
    let lAcc' := lAcc ||| bBit nxtOpp
    let steps' := steps + 1
    if steps' >= hN then (false, 0, 0)
    else if bTest bmask nxt then (true, uAcc', lAcc')
    else walkEqArc N hN nextTbl oppTbl fuel nxt bmask uAcc' lAcc' steps'

def buildEqArcsFast (N hN : Nat) (nextTbl oppTbl bs : List Nat) : Bool × List B16 × List B16 :=
  let bmask : B16 := bs.foldl (fun acc i ↦ acc ||| bBit i) 0
  bs.foldl (fun (ok, ups, lows) s0 ↦
    if !ok then (false, [], [])
    else
      let (ok1, um, lm) :=
        walkEqArc N hN nextTbl oppTbl N s0 bmask (bBit s0) (bBit (oppTbl.getD s0 0)) 0
      if !ok1 then (false, [], [])
      else (true, ups ++ [um], lows ++ [lm])
  ) (true, [], [])

def isProperEqFast (adjEdges : List B16) (ups lows : List B16) : Bool :=
  ups.all fun um ↦
    lows.all fun lm ↦
      let inter := um &&& lm
      let c := bCount12 inter
      c <= 1 || (c == 2 && adjEdges.contains inter)

def hasExtraIsoFast (hN : Nat) (oppTbl : List Nat) (allF : List B16) : Bool :=
  (List.range hN).any fun p ↦
    (List.range hN).all fun q ↦
      if p == q then true
      else
        let p1 := bBit p ||| bBit q
        let p2 := bBit p ||| bBit (oppTbl.getD q 0)
        (allF.any fun fm ↦ (fm &&& p1) == p1) && (allF.any fun fm ↦ (fm &&& p2) == p2)

/-- Build cyclic interval mask of length `lj` starting at `r0` on `Z_k` using modular successor. -/
def cycMask (k : Nat) : Nat → Nat → B16 → B16
  | 0, _, acc => acc
  | lj + 1, cur, acc =>
    let nxt := if cur + 1 == k then 0 else cur + 1
    cycMask k lj nxt (acc ||| bBit cur)

def admitsTwoIntervalsFast (N hN : Nat) (oppTbl clsTbl : List Nat) (ups : List B16) : Bool :=
  let k := ups.length
  let ipos : List B16 := (List.range N).map fun j ↦
    (List.range k).foldl (fun acc r ↦
      if bTest (ups.getD r 0) j then acc ||| bBit r else acc) 0
  let ineg : List B16 := (List.range N).map fun j ↦
    let jOpp := oppTbl.getD j 0
    (List.range k).foldl (fun acc r ↦
      if bTest (ups.getD r 0) jOpp then acc ||| bBit r else acc) 0
  let cMasks : List B16 := (List.range k).foldl (fun acc r0 ↦
    (List.range (k - 1)).foldl (fun acc2 ljm1 ↦
      let jm := cycMask k (ljm1 + 1) r0 0
      let cm : B16 := (List.range N).foldl (fun cAcc j ↦
        let ip := ipos.getD j 0
        let in_ := ineg.getD j 0
        if (ip &&& jm) == ip && (in_ &&& jm) == 0 then
          cAcc ||| bBit (clsTbl.getD j 0)
        else cAcc
      ) 0
      if cm != 0 && !(acc2.contains cm) then cm :: acc2 else acc2
    ) acc
  ) []
  let fullC : B16 := ((1 : B16) <<< hN) - 1
  cMasks.any fun c1 ↦ cMasks.any fun c2 ↦ (c1 ||| c2) == fullC

-- Tables for Z_10 (m = 6), Z_8 (m = 5), Z_6 (m = 4)
def next10 : List Nat := [1, 2, 3, 4, 5, 6, 7, 8, 9, 0]
def opp10  : List Nat := [5, 6, 7, 8, 9, 0, 1, 2, 3, 4]
def cls10  : List Nat := [0, 1, 2, 3, 4, 0, 1, 2, 3, 4]
def adj10  : List B16 :=
  [(bBit 0 ||| bBit 1), (bBit 1 ||| bBit 2), (bBit 2 ||| bBit 3), (bBit 3 ||| bBit 4), (bBit 4 ||| bBit 5),
   (bBit 5 ||| bBit 6), (bBit 6 ||| bBit 7), (bBit 7 ||| bBit 8), (bBit 8 ||| bBit 9), (bBit 9 ||| bBit 0)]

def m6Pred (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool) : Bool :=
  let bs : List Nat :=
    (if b0 then [0] else []) ++ (if b1 then [1] else []) ++ (if b2 then [2] else []) ++
    (if b3 then [3] else []) ++ (if b4 then [4] else []) ++ (if b5 then [5] else []) ++
    (if b6 then [6] else []) ++ (if b7 then [7] else []) ++ (if b8 then [8] else []) ++
    (if b9 then [9] else [])
  if bs.length < 3 then true
  else
    let (ok, ups, lows) := buildEqArcsFast 10 5 next10 opp10 bs
    if !ok || !(isProperEqFast adj10 ups lows) then true
    else
      !(hasExtraIsoFast 5 opp10 (ups ++ lows)) && admitsTwoIntervalsFast 10 5 opp10 cls10 ups

/-- On `Z_10` (`|V| = 12`), Family I (`2K_1 ⊔ K_4`) never occurs and all 223 Family II sets have `c_± = 6`. -/
theorem thm_m6_family_i_ii_polar_cover :
    ∀ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool,
      m6Pred b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 = true := by
  decide +kernel

def next8 : List Nat := [1, 2, 3, 4, 5, 6, 7, 0]
def opp8  : List Nat := [4, 5, 6, 7, 0, 1, 2, 3]
def cls8  : List Nat := [0, 1, 2, 3, 0, 1, 2, 3]
def adj8  : List B16 :=
  [(bBit 0 ||| bBit 1), (bBit 1 ||| bBit 2), (bBit 2 ||| bBit 3), (bBit 3 ||| bBit 4),
   (bBit 4 ||| bBit 5), (bBit 5 ||| bBit 6), (bBit 6 ||| bBit 7), (bBit 7 ||| bBit 0)]

def m5Pred (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) : Bool :=
  let bs : List Nat :=
    (if b0 then [0] else []) ++ (if b1 then [1] else []) ++ (if b2 then [2] else []) ++
    (if b3 then [3] else []) ++ (if b4 then [4] else []) ++ (if b5 then [5] else []) ++
    (if b6 then [6] else []) ++ (if b7 then [7] else [])
  if bs.length < 3 then true
  else
    let (ok, ups, lows) := buildEqArcsFast 8 4 next8 opp8 bs
    if !ok || !(isProperEqFast adj8 ups lows) then true
    else
      !(hasExtraIsoFast 4 opp8 (ups ++ lows)) && admitsTwoIntervalsFast 8 4 opp8 cls8 ups

/-- On `Z_8` (`|V| = 10`), `2K_1 ⊔ K_3` never occurs and all 65 proper sets satisfy `c_±(P) = 6`. -/
theorem thm_m5_all_proper_polar_cover :
    ∀ b0 b1 b2 b3 b4 b5 b6 b7 : Bool,
      m5Pred b0 b1 b2 b3 b4 b5 b6 b7 = true := by
  decide +kernel

def next6 : List Nat := [1, 2, 3, 4, 5, 0]
def opp6  : List Nat := [3, 4, 5, 0, 1, 2]
def cls6  : List Nat := [0, 1, 2, 0, 1, 2]
def adj6  : List B16 :=
  [(bBit 0 ||| bBit 1), (bBit 1 ||| bBit 2), (bBit 2 ||| bBit 3),
   (bBit 3 ||| bBit 4), (bBit 4 ||| bBit 5), (bBit 5 ||| bBit 0)]

def m4Pred (b0 b1 b2 b3 b4 b5 : Bool) : Bool :=
  let bs : List Nat :=
    (if b0 then [0] else []) ++ (if b1 then [1] else []) ++ (if b2 then [2] else []) ++
    (if b3 then [3] else []) ++ (if b4 then [4] else []) ++ (if b5 then [5] else [])
  if bs.length < 3 then true
  else
    let (ok, ups, lows) := buildEqArcsFast 6 3 next6 opp6 bs
    if !ok || !(isProperEqFast adj6 ups lows) then true
    else
      let isCube := (b0 && !b1 && b2 && !b3 && b4 && !b5) || (!b0 && b1 && !b2 && b3 && !b4 && b5)
      if isCube then !(admitsTwoIntervalsFast 6 3 opp6 cls6 ups)
      else admitsTwoIntervalsFast 6 3 opp6 cls6 ups

/-- On `Z_6` (`|V| = 8`), the ONLY proper sets failing `c_± = 6` are `{0,2,4}` and `{1,3,5}` (parallelepipeds). -/
theorem thm_m4_cube_characterization :
    ∀ b0 b1 b2 b3 b4 b5 : Bool,
      m4Pred b0 b1 b2 b3 b4 b5 = true := by
  decide +kernel

end X60Lean

#print axioms X60Lean.thm_m6_graph_dichotomy
#print axioms X60Lean.thm_m6_family_iv_impossible
#print axioms X60Lean.thm_m6_family_i_ii_polar_cover
#print axioms X60Lean.thm_m5_all_proper_polar_cover
#print axioms X60Lean.thm_m4_cube_characterization
