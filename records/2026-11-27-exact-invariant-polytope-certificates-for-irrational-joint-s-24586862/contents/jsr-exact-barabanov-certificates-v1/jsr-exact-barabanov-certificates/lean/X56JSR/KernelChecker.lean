/-!
# Mathlib-Free Pure-Integer Kernel Checker for X-56 & D-031

All certificate predicates in this file operate strictly on `Int`, `Nat`, `List`, and `Bool`
with cleared denominators and explicit `ℤ[x]` polynomial quotient witnesses. Consequently,
every instance proof runs directly inside the Lean 4 kernel via `decide` (`0 native_decide`).
-/

namespace X56JSR

/-! ## 1. Pure-Integer Polynomial Ring Operations (`List Int`, little-endian) -/

def polyAddZ : List Int → List Int → List Int
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: polyAddZ xs ys

def polyScaleZ (s : Int) (xs : List Int) : List Int :=
  xs.map (fun c ↦ s * c)

def polyNegZ (xs : List Int) : List Int :=
  xs.map (fun c ↦ -c)

def polySubZ (xs ys : List Int) : List Int :=
  polyAddZ xs (polyNegZ ys)

def polyMulZ : List Int → List Int → List Int
  | [], _ => []
  | x :: xs, ys => polyAddZ (polyScaleZ x ys) (0 :: polyMulZ xs ys)

def polyPowZ (xs : List Int) : Nat → List Int
  | 0 => [1]
  | n + 1 => polyMulZ xs (polyPowZ xs n)

def polyIsZeroZ : List Int → Bool
  | [] => true
  | c :: cs => (c == 0) && polyIsZeroZ cs

/-- Checks `s > 0` and `s * diff(x) = q(x) * pZ(x)` identically in `ℤ[x]`. -/
def checkModPolyZ (diff pZ : List Int) (quo : Int × List Int) : Bool :=
  (0 < quo.1) && polyIsZeroZ (polySubZ (polyScaleZ quo.1 diff) (polyMulZ quo.2 pZ))

def polyDerivAuxZ : List Int → Int → List Int
  | [], _ => []
  | c :: cs, k => (k * c) :: polyDerivAuxZ cs (k + 1)

def polyDerivZ : List Int → List Int
  | [] => []
  | _ :: cs => polyDerivAuxZ cs 1

def polyPosZ (xs : List Int) : List Int :=
  xs.map (fun c ↦ if 0 ≤ c then c else 0)

def polyNegPartZ (xs : List Int) : List Int :=
  xs.map (fun c ↦ if c < 0 then -c else 0)

/-- Homogeneous evaluation `∑ c_r * num^r * den^(L - 1 - r)` clearing `den^(xs.length)`. -/
def polyEvalHomog : List Int → Int → Int → Int
  | [], _, _ => 0
  | c :: cs, num, den => c * (den ^ cs.length) + num * polyEvalHomog cs num den

/-- Certifies `polyEvalR xs t > 0` for all `t ∈ [lo / den, hi / den]` (`0 ≤ lo ≤ hi, 0 < den`). -/
def checkStrictPosOnIv (xs : List Int) (lo hi den : Int) : Bool :=
  decide (polyEvalHomog (polyNegPartZ xs) hi den < polyEvalHomog (polyPosZ xs) lo den)

/-- Certifies `polyEvalR xs t < 0` for all `t ∈ [lo / den, hi / den]`. -/
def checkStrictNegOnIv (xs : List Int) (lo hi den : Int) : Bool :=
  checkStrictPosOnIv (polyNegZ xs) lo hi den

/-- Homogeneous mod-`q` projective-root exclusion certifying `Irrational` root of `pZ`. -/
def checkNoProjRootMod (pZ : List Int) (q : Nat) : Bool :=
  (decide (2 ≤ q)) &&
    (List.range q).all fun u ↦
      (List.range q).all fun v ↦
        ((u == 0) && (v == 0)) ||
          decide ((polyEvalHomog pZ (Int.ofNat u) (Int.ofNat v)) % (Int.ofNat q) ≠ 0)

/-- Evaluates `∑_{r=0}^m a_r * lamNum(x)^r * lamDen^(m - r)` in `ℤ[x]`. -/
def evalIntPolyAtRatPolyAux (lamNum : List Int) (lamDen : Int) : List Int → Nat → List Int
  | [], _ => []
  | a :: as, r =>
    let rest := evalIntPolyAtRatPolyAux lamNum lamDen as (r + 1)
    let term := polyScaleZ (a * (lamDen ^ as.length)) (polyPowZ lamNum r)
    polyAddZ term rest

/-! ## 2. Safe List Indexing Helpers -/

def getPoly (xs : List (List Int)) (i : Nat) : List Int :=
  xs.getD i []

def getVecPoly (xss : List (List (List Int))) (i : Nat) : List (List Int) :=
  xss.getD i []

def getMatPoly (xsss : List (List (List (List Int)))) (i : Nat) : List (List (List Int)) :=
  xsss.getD i []

def matVecPolyZ (mat : List (List (List Int))) (vec : List (List Int)) (d : Nat) : List (List Int) :=
  (List.range d).map fun r ↦
    let row := mat.getD r []
    (List.range d).foldl
      (fun acc c ↦ polyAddZ acc (polyMulZ (row.getD c []) (vec.getD c [])))
      []

/-! ## 3. Cleared-Denominator Barabanov Certificate Structure & Checker -/

structure IntDecompEntry where
  srcVertex : Nat
  matIdx : Nat
  cDen : Int
  terms : List (Nat × List Int × Int)
  linQuos : List (Int × List Int)
  tieQuo : Option (Int × List Int)
  deriving Repr

structure IntBarabanovCert where
  d : Nat
  k : Nat
  mVerts : Nat
  pZ : List Int
  inertP : Nat
  ivLo : Int
  ivHi : Int
  ivDen : Int
  lamNum : List Int
  lamDen : Int
  lamPZ : List Int
  lamInertP : Nat
  lamRelQuo : Int × List Int
  aNum : List (List (List (List Int)))
  aDen : Int
  word : List Nat
  eigSign : Int
  uSteps : List (List (List Int))
  stepQuos : List (List (Int × List Int))
  closeQuos : List (Int × List Int)
  basis : List Nat
  wNum : List (List (List Int))
  wDen : Int
  wQuos : List (List (Int × List Int))
  vNum : List (List (List Int))
  vDen : Int
  decomps : List IntDecompEntry
  deriving Repr

def checkRootIsolationIv (pZ : List Int) (lo hi den : Int) : Bool :=
  let vLo := polyEvalHomog pZ lo den
  let vHi := polyEvalHomog pZ hi den
  let dp := polyDerivZ pZ
  decide (0 < lo) && decide (lo < hi) && decide (0 < den) &&
    decide (vLo * vHi < 0) &&
    (checkStrictPosOnIv dp lo hi den || checkStrictNegOnIv dp lo hi den)

def checkDecompEntry (cert : IntBarabanovCert) (i j : Nat) (e : IntDecompEntry) : Bool :=
  (e.srcVertex == i) && (e.matIdx == j) && decide (0 < e.cDen) &&
  (e.linQuos.length == cert.d) &&
  -- Check every term: valid vertex < mVerts, sign in {-1, 1}, and s_l * c_l > 0 on [ivLo, ivHi]
  (e.terms.all fun (vl, cz, sgn) ↦
    decide (vl < cert.mVerts) && ((sgn == 1) || (sgn == -1)) &&
    checkStrictPosOnIv (if sgn == 1 then cz else polyNegZ cz) cert.ivLo cert.ivHi cert.ivDen) &&
  -- Check exact linear identity in K^d for every coordinate r < d
  (let av := matVecPolyZ (getMatPoly cert.aNum j) (getVecPoly cert.vNum i) cert.d
   (List.range cert.d).all fun r ↦
     let lhs := polyScaleZ (e.cDen * cert.lamDen) (av.getD r [])
     let rhsSum := e.terms.foldl
       (fun acc (vl, cz, _) ↦ polyAddZ acc (polyMulZ cz ((getVecPoly cert.vNum vl).getD r [])))
       []
     let rhs := polyScaleZ cert.aDen (polyMulZ cert.lamNum rhsSum)
     checkModPolyZ (polySubZ lhs rhs) cert.pZ (e.linQuos.getD r (0, []))) &&
  -- Check L1 norm bound sum |c_l| <= 1 (exact tie mod pZ or strict slack > 0 on [ivLo, ivHi])
  (let absSum := e.terms.foldl
     (fun acc (_, cz, sgn) ↦ polyAddZ acc (if sgn == 1 then cz else polyNegZ cz))
     []
   let slack := polySubZ [e.cDen] absSum
   match e.tieQuo with
   | some qTie => checkModPolyZ slack cert.pZ qTie
   | none => checkStrictPosOnIv slack cert.ivLo cert.ivHi cert.ivDen)

def checkBarabanovCert (c : IntBarabanovCert) : Bool :=
  let L := c.word.length
  decide (1 ≤ c.d) && decide (1 ≤ c.k) && decide (c.d ≤ c.mVerts) &&
  decide (3 ≤ c.pZ.length) && decide (3 ≤ c.lamPZ.length) &&
  decide (0 < c.lamDen) && decide (0 < c.aDen) && decide (0 < c.wDen) && decide (0 < c.vDen) &&
  -- 1. Root isolation & irrationality
  checkRootIsolationIv c.pZ c.ivLo c.ivHi c.ivDen &&
  checkNoProjRootMod c.pZ c.inertP &&
  checkStrictPosOnIv c.lamNum c.ivLo c.ivHi c.ivDen &&
  checkNoProjRootMod c.lamPZ c.lamInertP &&
  (let relZ := evalIntPolyAtRatPolyAux c.lamNum c.lamDen c.lamPZ 0
   checkModPolyZ relZ c.pZ c.lamRelQuo) &&
  -- 2. Dimension sanity of A, V, W, basis
  (c.aNum.length == c.k) &&
  (c.aNum.all fun M ↦ (M.length == c.d) && (M.all fun row ↦ row.length == c.d)) &&
  (c.vNum.length == c.mVerts) && (c.vNum.all fun v ↦ v.length == c.d) &&
  (c.basis.length == c.d) && (c.basis.all fun b ↦ decide (b < c.mVerts)) &&
  (c.wNum.length == c.d) && (c.wNum.all fun row ↦ row.length == c.d) &&
  (c.wQuos.length == c.d) && (c.wQuos.all fun row ↦ row.length == c.d) &&
  -- 3. Full-rank basis witness V_S * W == I_d in K^{d x d}
  ((List.range c.d).all fun r ↦
    (List.range c.d).all fun col ↦
      let prodEntry := (List.range c.d).foldl
        (fun acc s ↦
          let bIdx := c.basis.getD s 0
          polyAddZ acc (polyMulZ ((getVecPoly c.vNum bIdx).getD r []) ((c.wNum.getD s []).getD col [])))
        []
      let target := if r == col then [c.vDen * c.wDen] else []
      checkModPolyZ (polySubZ prodEntry target) c.pZ ((c.wQuos.getD r []).getD col (0, []))) &&
  -- 4. Periodic lower-bound chain uSteps[0..L-1] (nonzero uSteps[0]!)
  decide (1 ≤ L) && (c.word.all fun w ↦ decide (w < c.k)) &&
  ((c.eigSign == 1) || (c.eigSign == -1)) &&
  (c.uSteps.length == L) && (c.uSteps.all fun u ↦ u.length == c.d) &&
  -- Prove uSteps[0] != 0 at alpha_* via strict positivity of u_0[r] or -u_0[r] for some r < d!
  ((List.range c.d).any fun r ↦
    let ur := (getVecPoly c.uSteps 0).getD r []
    checkStrictPosOnIv ur c.ivLo c.ivHi c.ivDen || checkStrictNegOnIv ur c.ivLo c.ivHi c.ivDen) &&
  (c.stepQuos.length == L - 1) && (c.closeQuos.length == c.d) &&
  ((List.range (L - 1)).all fun r ↦
    let jm := c.word.getD (L - 1 - r) 0
    let au := matVecPolyZ (getMatPoly c.aNum jm) (getVecPoly c.uSteps r) c.d
    let uNext := getVecPoly c.uSteps (r + 1)
    let rq := c.stepQuos.getD r []
    (rq.length == c.d) &&
      (List.range c.d).all fun row ↦
        let rhs := polyScaleZ c.aDen (uNext.getD row [])
        checkModPolyZ (polySubZ (au.getD row []) rhs) c.pZ (rq.getD row (0, []))) &&
  (let jm0 := c.word.getD 0 0
   let auLast := matVecPolyZ (getMatPoly c.aNum jm0) (getVecPoly c.uSteps (L - 1)) c.d
   let lamL := polyPowZ c.lamNum L
   let lamDenL := c.lamDen ^ L
   (List.range c.d).all fun row ↦
     let lhs := polyScaleZ lamDenL (auLast.getD row [])
     let rhs := polyScaleZ (c.eigSign * c.aDen) (polyMulZ lamL ((getVecPoly c.uSteps 0).getD row []))
     checkModPolyZ (polySubZ lhs rhs) c.pZ (c.closeQuos.getD row (0, []))) &&
  -- 5. All mVerts * k Barabanov vertex decompositions
  (c.decomps.length == c.mVerts * c.k) &&
  ((List.range c.mVerts).all fun i ↦
    (List.range c.k).all fun j ↦
      let idx := i * c.k + j
      match c.decomps[idx]? with
      | none => false
      | some e => checkDecompEntry c i j e)

/-! ## 4. Pure-Integer Checker for D-031 (`K₁₂(-1/2, 5/6)`) Exact `Uᵀ D U` Gram Congruence -/

def checkD031GramCongruence (gNum uNum uInvNum : List (List Int)) (dNum : List Int)
    (uDen uInvDen dDen : Int) : Bool :=
  (gNum.length == 12) && (gNum.all fun r ↦ r.length == 12) &&
  (uNum.length == 12) && (uNum.all fun r ↦ r.length == 12) &&
  (uInvNum.length == 12) && (uInvNum.all fun r ↦ r.length == 12) &&
  (dNum.length == 12) && (dNum.all fun d ↦ decide (0 < d)) &&
  decide (0 < uDen) && decide (0 < uInvDen) && decide (0 < dDen) &&
  decide ((uDen * uDen * dDen) % 6 == 0) &&
  -- Symmetry of G_num
  ((List.range 12).all fun i ↦
    (List.range 12).all fun j ↦
      ((gNum.getD i []).getD j 0) == ((gNum.getD j []).getD i 0)) &&
  -- U * U_inv == (uDen * uInvDen) * I_12 AND U_inv * U == (uDen * uInvDen) * I_12
  ((List.range 12).all fun i ↦
    (List.range 12).all fun j ↦
      let p1 := (List.range 12).foldl
        (fun acc k ↦ acc + ((uNum.getD i []).getD k 0) * ((uInvNum.getD k []).getD j 0)) 0
      let p2 := (List.range 12).foldl
        (fun acc k ↦ acc + ((uInvNum.getD i []).getD k 0) * ((uNum.getD k []).getD j 0)) 0
      let tgt := if i == j then uDen * uInvDen else 0
      (p1 == tgt) && (p2 == tgt)) &&
  -- Exact congruence: ((uDen^2 * dDen) / 6) * G_num[i, j] == ∑_k U[k, i] * D[k] * U[k, j]
  (let scaleG := (uDen * uDen * dDen) / 6
   (List.range 12).all fun i ↦
     (List.range 12).all fun j ↦
       let lhs := scaleG * ((gNum.getD i []).getD j 0)
       let rhs := (List.range 12).foldl
         (fun acc k ↦ acc + ((uNum.getD k []).getD i 0) * (dNum.getD k 0) * ((uNum.getD k []).getD j 0))
         0
       lhs == rhs) &&
  -- Witness kissing vector e_0 has G_num[0, 0] == 20 (so norm^2 = 20 / 6 = 10 / 3)
  (((gNum.getD 0 []).getD 0 0) == 20)

end X56JSR
