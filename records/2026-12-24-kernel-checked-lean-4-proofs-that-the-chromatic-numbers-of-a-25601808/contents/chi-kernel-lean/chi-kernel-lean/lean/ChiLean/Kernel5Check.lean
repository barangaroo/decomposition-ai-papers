import ChiLean.Kernel5Data

/-! Mathlib-free `decide +kernel` verification (**0 axioms**, **0 `native_decide`**). -/

namespace ChiLean

theorem kernel5_header_ok : checkHeader kernel5Cert 124 = true := by
  decide +kernel

theorem kernel5_verts_ok : checkVertices kernel5Cert = true := by
  decide +kernel

theorem kernel5_halfspaces_ok : checkHalfspaces kernel5Cert = true := by
  decide +kernel

theorem kernel5_sublattice_ok : checkSublattice kernel5Cert = true := by
  decide +kernel

#print axioms kernel5_header_ok
#print axioms kernel5_verts_ok
#print axioms kernel5_halfspaces_ok
#print axioms kernel5_sublattice_ok

end ChiLean
