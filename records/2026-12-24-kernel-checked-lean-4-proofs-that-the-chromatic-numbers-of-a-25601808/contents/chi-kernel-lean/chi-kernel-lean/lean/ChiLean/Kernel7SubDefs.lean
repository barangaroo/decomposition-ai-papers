import ChiLean.Kernel7Data

/-!
# Two-level slicing of `checkSublattice kernel7Cert`

`forallBoxKer 7` is unfolded twice: the first two box coordinates `(d0, d1) ∈ [-5, 5]²` give
121 slices `k7sInner x y`, each a `forallBoxKer 5` over the remaining five coordinates.
`k7s_unfold` states that the full check is definitionally this nested loop.
-/

namespace ChiLean

def k7sSt0 : RowState := initRowState kernel7Cert.r kernel7Cert.rows kernel7Cert.mods
def k7sPt : List Int → Bool :=
  checkPoint kernel7Cert.n kernel7Cert.dl kernel7Cert.dv kernel7Cert.L kernel7Cert.hTree kernel7Cert.seps

def k7sInner (x y : Int) : Bool :=
  let st2 := stepRows (stepRows k7sSt0 x) y
  if rowsFeasible st2 then
    forallBoxKer 5 (tailNat (tailNat kernel7Cert.B)) st2 k7sPt [y, x]
  else true

def k7sSlice (x : Int) : Bool :=
  if rowsFeasible (stepRows k7sSt0 x) then forallList (k7sInner x) (rangeInt (-5) 11) else true

theorem k7sSlice_ok (x : Int) (h : forallList (k7sInner x) (rangeInt (-5) 11) = true) :
    k7sSlice x = true := by
  unfold k7sSlice
  split <;> simp_all

theorem k7s_st0_ok : rowsFeasible k7sSt0 = true := by decide +kernel

theorem k7s_unfold : checkSublattice kernel7Cert =
    (if rowsFeasible k7sSt0 then forallList k7sSlice (rangeInt (-5) 11) else true) := rfl

end ChiLean
