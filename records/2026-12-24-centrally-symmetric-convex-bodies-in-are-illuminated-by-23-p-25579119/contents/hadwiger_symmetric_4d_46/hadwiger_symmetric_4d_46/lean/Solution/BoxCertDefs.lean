namespace Hadwiger4D.BoxCert

/-- Fixed-point scale `D = 10^4` for all box coordinates and leaf witness parameters. -/
def D : Int := 10000

/-- Fixed-point scale `D_PHI = 10^5` for exact rational enclosures of `φ = (1 + √5)/2`. -/
def D_PHI : Int := 100000

/-- Exact lower rational numerator for `φ`: `(2 * 161803 - 10^5)^2 < 5 * 10^{10}`. -/
def PHI_LO : Int := 161803

/-- Exact upper rational numerator for `φ`: `(2 * 161804 - 10^5)^2 > 5 * 10^{10}`. -/
def PHI_HI : Int := 161804

/-- Exact Pythagorean latitude triple `(161, 240, 289)`: `161^2 + 240^2 = 289^2`. -/
def C0_N : Int := 161
def S0_N : Int := 240
def CS_D : Int := 289

/-- Witness for a single leaf box in `[1, 2] × [0, 1]^3`.
All numerical parameters are scaled by `D = 10000`:
- `dod tLo tHi kLo kHi bLo theta`: dodecahedral equatorial direction `q_dod = (0, v̂_3)` with
  pointwise step `τ = r' β` and spindle convex-combination parameter `θ = theta / D ∈ (-1, 1)`.
- `ico tLo tHi kLo kHi aLo tau theta`: icosahedral mid-latitude direction `q_ico = (c₀, s₀ v̂_5)`
  with box-constant step `τ = tau / D > 0` and spindle parameter `θ = theta / D ∈ (-1, 1)`. -/
inductive LeafWit where
  | dod (tLo tHi kLo kHi bLo theta : Int)
  | ico (tLo tHi kLo kHi aLo tau theta : Int)
deriving Repr, DecidableEq

/-- Adaptive binary partition tree over the 4D domain `(R, η, p, q) ∈ [1, 2] × [0, 1]^3`. -/
inductive BoxTree where
  | split (dim : Fin 4) (mid : Int) (left right : BoxTree)
  | leaf (w : LeafWit)
deriving Repr

@[inline] def ile (a b : Int) : Bool := decide (a ≤ b)
@[inline] def ilt (a b : Int) : Bool := decide (a < b)
@[inline] def imax (a b : Int) : Int := if a ≤ b then b else a
@[inline] def iabs (a : Int) : Int := if 0 ≤ a then a else -a

/-- Pure-integer polynomial check that `α(p/D, q/D) ≥ aLo / D` at corner `(p/D, q/D)`. -/
def checkAlphaCorner (p q aLo : Int) : Bool :=
  if ilt 0 aLo then
    let numLo : Int := PHI_LO * D + (PHI_LO - D_PHI) * p
    let yHi : Int := (PHI_HI - D_PHI) * p
    let zHi : Int := (2 * D_PHI - PHI_LO) * (D - p) * q
    let dPhiD2 : Int := D_PHI * D * D
    let yHiD : Int := yHi * D
    let n2Hi : Int := dPhiD2 * dPhiD2 + yHiD * yHiD + zHi * zHi
    let phi2Hi : Int := PHI_HI + 2 * D_PHI
    let D2 : Int := D * D
    let lhs : Int := numLo * numLo * D_PHI * (D2 * D2)
    let rhs : Int := aLo * aLo * phi2Hi * n2Hi
    ile rhs lhs
  else false

/-- Pure-integer polynomial check that `β(p/D, q/D) ≥ bLo / D` at corner `(p/D, q/D)`. -/
def checkBetaCorner (p q bLo : Int) : Bool :=
  if ilt 0 bLo then
    let D2 : Int := D * D
    let numLo : Int := PHI_LO * D2 + (2 * PHI_LO - 3 * D_PHI) * (D - p) * q
    let yHi : Int := (PHI_HI - D_PHI) * p
    let zHi : Int := (2 * D_PHI - PHI_LO) * (D - p) * q
    let dPhiD2 : Int := D_PHI * D2
    let yHiD : Int := yHi * D
    let n2Hi : Int := dPhiD2 * dPhiD2 + yHiD * yHiD + zHi * zHi
    let lhs : Int := numLo * numLo * D2
    let rhs : Int := 3 * bLo * bLo * n2Hi
    ile rhs lhs
  else false

/-- Pure-integer polynomial check that `tLo / D ≤ t' ≤ tHi / D` across the box
`[R0/D, R1/D] × [e0/D, e1/D]`. -/
def checkTBounds (R0 R1 e0 e1 : Int) (useCone : Bool) (tLo tHi kLo kHi : Int) : Bool :=
  if ile 0 tLo && ile tLo tHi then
    let D2 : Int := D * D
    let rLo : Int := D2 + e0 * (R0 - D)
    let rHi : Int := D2 + e1 * (R1 - D)
    let rAtR0e1 : Int := D2 + e1 * (R0 - D)
    let rAtR1e0 : Int := D2 + e0 * (R1 - D)
    let R0D : Int := R0 * D
    let R1D : Int := R1 * D
    let radLo : Int := R0D * R0D - rAtR0e1 * rAtR0e1
    let radHi : Int := R1D * R1D - rAtR1e0 * rAtR1e0
    let tLoD : Int := tLo * D
    let tHiD : Int := tHi * D
    let ballLoOk : Bool := ile tLo 0 || ile (tLoD * tLoD) radLo
    let ballHiOk : Bool := ile radHi (tHiD * tHiD)
    if useCone then
      let R0sq : Int := R0 * R0
      let R1sq : Int := R1 * R1
      let k0Num : Int := R0sq - 3 * D2
      let k1Num : Int := R1sq - 3 * D2
      let kOk : Bool :=
        ile 0 kLo && ile 0 kHi && ile (3 * D2) R0sq &&
        ile (kLo * kLo * (R0sq - D2)) (k0Num * k0Num) &&
        ile (k1Num * k1Num) (kHi * kHi * (R1sq - D2))
      let coneLoOk : Bool := ile tLo 0 || ile (tLo * D2) (R0 * D2 - kHi * rHi)
      let coneHiOk : Bool := ile (R1 * D2 - kLo * rLo) (tHi * D2)
      kOk && ballLoOk && coneLoOk && (ballHiOk || coneHiOk)
    else
      ballLoOk && ballHiOk
  else false

/-- Pure-integer polynomial verifier for a single leaf box and witness. -/
def checkLeaf (R0 R1 e0 e1 p0 p1 q0 q1 : Int) (useCone : Bool) (w : LeafWit) : Bool :=
  let D2 : Int := D * D
  let rLo : Int := D2 + e0 * (R0 - D)
  let rHi : Int := D2 + e1 * (R1 - D)
  match w with
  | .dod tLo tHi kLo kHi bLo theta =>
    if checkTBounds R0 R1 e0 e1 useCone tLo tHi kLo kHi &&
       ilt (-D) theta && ilt theta D && ilt 0 bLo &&
       checkBetaCorner p0 q0 bLo && checkBetaCorner p0 q1 bLo &&
       checkBetaCorner p1 q0 bLo && checkBetaCorner p1 q1 bLo then
      let d1Lo : Int := if ile 0 theta then tLo * D - theta * R1 else tLo * D - theta * R0
      let d1Hi : Int := if ile 0 theta then tHi * D - theta * R0 else tHi * D - theta * R1
      let p1Sq : Int := imax (d1Lo * d1Lo) (d1Hi * d1Hi)
      let oneM : Int := D - iabs theta
      let lhs : Int := p1Sq * D2 + rHi * rHi * (D2 - bLo * bLo)
      let rhs : Int := oneM * oneM * (D2 * D2)
      ilt lhs rhs
    else false
  | .ico tLo tHi kLo kHi aLo tau theta =>
    if checkTBounds R0 R1 e0 e1 useCone tLo tHi kLo kHi &&
       ilt (-D) theta && ilt theta D && ilt 0 aLo && ilt 0 tau &&
       checkAlphaCorner p0 q1 aLo && checkAlphaCorner p1 q1 aLo then
      let d1Lo : Int :=
        if ile 0 theta then CS_D * (tLo * D - theta * R1) - C0_N * tau * D
        else CS_D * (tLo * D - theta * R0) - C0_N * tau * D
      let d1Hi : Int :=
        if ile 0 theta then CS_D * (tHi * D - theta * R0) - C0_N * tau * D
        else CS_D * (tHi * D - theta * R1) - C0_N * tau * D
      let p1Sq : Int := imax (d1Lo * d1Lo) (d1Hi * d1Hi)
      let stD : Int := S0_N * tau * D
      let csRLo : Int := CS_D * rLo
      let csRHi : Int := CS_D * rHi
      let ppLo : Int := csRLo * csRLo - 2 * csRLo * S0_N * tau * aLo + stD * stD
      let ppHi : Int := csRHi * csRHi - 2 * csRHi * S0_N * tau * aLo + stD * stD
      let ppSq : Int := imax ppLo ppHi
      let oneM : Int := D - iabs theta
      let rhsBase : Int := CS_D * oneM * D
      ilt (p1Sq + ppSq) (rhsBase * rhsBase)
    else false

/-- Recursive pure-integer partition verifier for a `BoxTree`. -/
def checkTree (t : BoxTree) (R0 R1 e0 e1 p0 p1 q0 q1 : Int) (useCone : Bool) : Bool :=
  match t with
  | .leaf w => checkLeaf R0 R1 e0 e1 p0 p1 q0 q1 useCone w
  | .split dim mid left right =>
    match dim with
    | ⟨0, _⟩ => ile R0 mid && ile mid R1 &&
        checkTree left R0 mid e0 e1 p0 p1 q0 q1 useCone &&
        checkTree right mid R1 e0 e1 p0 p1 q0 q1 useCone
    | ⟨1, _⟩ => ile e0 mid && ile mid e1 &&
        checkTree left R0 R1 e0 mid p0 p1 q0 q1 useCone &&
        checkTree right R0 R1 mid e1 p0 p1 q0 q1 useCone
    | ⟨2, _⟩ => ile p0 mid && ile mid p1 &&
        checkTree left R0 R1 e0 e1 p0 mid q0 q1 useCone &&
        checkTree right R0 R1 e0 e1 mid p1 q0 q1 useCone
    | ⟨3, _⟩ => ile q0 mid && ile mid q1 &&
        checkTree left R0 R1 e0 e1 p0 p1 q0 mid useCone &&
        checkTree right R0 R1 e0 e1 p0 p1 mid q1 useCone

end Hadwiger4D.BoxCert
