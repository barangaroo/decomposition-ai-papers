import ChiLean.Kernel5Check

/-!
# Tamper-Rejection Suite for `KernelCert` (`0 native_decide`)

Verifies via `decide +kernel` (zero `Lean.ofReduceBool`) that mutating any component of
`kernel5Cert` — dropping a separator, dropping a vertex, changing a modulus, shrinking box
bounds `B`, or claiming 123 colors — is deterministically rejected (`= false`) by the pure-integer
kernel verifier.
-/

namespace ChiLean

-- 1. Dropping the first separator must fail `checkSublattice`
theorem tamper5_drop_sep_rejected :
    checkSublattice { kernel5Cert with seps := kernel5Cert.seps.tail } = false := by
  decide +kernel

-- 2. Dropping the root vertex of `vTree` must fail `checkVertices` (neighbor lookup fails)
theorem tamper5_drop_root_vertex_rejected :
    checkVertices { kernel5Cert with
      vTree := match kernel5Cert.vTree with
               | .empty => .empty
               | .node _ l r => .node none l r } = false := by
  decide +kernel

-- 3. Mutating coloring modulus `[2, 2, 31] -> [2, 2, 29]` (116 colors) must fail `checkSublattice`
theorem tamper5_bad_modulus_rejected :
    checkSublattice { kernel5Cert with mods := [2, 2, 29] } = false := by
  decide +kernel

-- 4. Shrinking box bound `B = [5,5,5,5,5] -> [4,4,4,4,4]` must fail `checkBoxBound` / `checkHeader`
theorem tamper5_small_box_rejected :
    checkHeader { kernel5Cert with B := [4, 4, 4, 4, 4] } 124 = false := by
  decide +kernel

-- 5. Claiming `k = 123` colors instead of `124` must fail `checkHeader`
theorem tamper5_wrong_k_rejected :
    checkHeader kernel5Cert 123 = false := by
  decide +kernel

#print axioms tamper5_drop_sep_rejected
#print axioms tamper5_drop_root_vertex_rejected
#print axioms tamper5_bad_modulus_rejected
#print axioms tamper5_small_box_rejected
#print axioms tamper5_wrong_k_rejected

end ChiLean
