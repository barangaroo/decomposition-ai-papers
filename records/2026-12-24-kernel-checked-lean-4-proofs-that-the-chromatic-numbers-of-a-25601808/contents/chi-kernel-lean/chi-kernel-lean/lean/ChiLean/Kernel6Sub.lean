import ChiLean.Kernel6Data

namespace ChiLean

def k6St0 : RowState := initRowState kernel6Cert.r kernel6Cert.rows kernel6Cert.mods
def k6Pt : List Int → Bool :=
  checkPoint kernel6Cert.n kernel6Cert.dl kernel6Cert.dv kernel6Cert.L kernel6Cert.hTree kernel6Cert.seps

def k6SubSlice (x : Int) : Bool :=
  let st' := stepRows k6St0 x
  if rowsFeasible st' then
    forallBoxKer 5 (tailNat kernel6Cert.B) st' k6Pt [x]
  else true

theorem k6_st0_ok : rowsFeasible k6St0 = true := by decide +kernel
theorem k6_sub_m5 : k6SubSlice (-5) = true := by decide +kernel
theorem k6_sub_m4 : k6SubSlice (-4) = true := by decide +kernel
theorem k6_sub_m3 : k6SubSlice (-3) = true := by decide +kernel
theorem k6_sub_m2 : k6SubSlice (-2) = true := by decide +kernel
theorem k6_sub_m1 : k6SubSlice (-1) = true := by decide +kernel
theorem k6_sub_0  : k6SubSlice 0 = true := by decide +kernel
theorem k6_sub_p1 : k6SubSlice 1 = true := by decide +kernel
theorem k6_sub_p2 : k6SubSlice 2 = true := by decide +kernel
theorem k6_sub_p3 : k6SubSlice 3 = true := by decide +kernel
theorem k6_sub_p4 : k6SubSlice 4 = true := by decide +kernel
theorem k6_sub_p5 : k6SubSlice 5 = true := by decide +kernel

theorem kernel6_sublattice_sharded_ok : checkSublattice kernel6Cert = true := by
  have heq : checkSublattice kernel6Cert =
      (if rowsFeasible k6St0 then forallList k6SubSlice (rangeInt (-5) 11) else true) := rfl
  have hrng : rangeInt (-5) 11 = [(-5), (-4), (-3), (-2), (-1), 0, 1, 2, 3, 4, 5] := rfl
  rw [heq, k6_st0_ok, hrng]
  simp [forallList, k6_sub_m5, k6_sub_m4, k6_sub_m3, k6_sub_m2, k6_sub_m1,
        k6_sub_0, k6_sub_p1, k6_sub_p2, k6_sub_p3, k6_sub_p4, k6_sub_p5]

end ChiLean
