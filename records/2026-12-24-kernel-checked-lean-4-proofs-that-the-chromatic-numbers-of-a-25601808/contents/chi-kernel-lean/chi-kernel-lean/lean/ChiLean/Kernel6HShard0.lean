import ChiLean.Kernel6Data
namespace ChiLean
private def r0 : HalfspaceZ := match kernel6HN_0 with | .node (some v) _ _ => v | _ => ⟨[], 1, 0⟩
private def l0 : BTree HalfspaceZ := match kernel6HN_0 with | .node _ l _ => l | _ => .empty
private def rr0 : BTree HalfspaceZ := match kernel6HN_0 with | .node _ _ r => r | _ => .empty
private theorem r0_ok : checkHalfspace 6 kernel6VTree r0 = true := by decide +kernel
private theorem l0_ok : btreeAll (checkHalfspace 6 kernel6VTree) l0 = true := by decide +kernel
private theorem rr0_ok : btreeAll (checkHalfspace 6 kernel6VTree) rr0 = true := by decide +kernel
theorem kernel6_hn0_ok : btreeAll (checkHalfspace 6 kernel6VTree) kernel6HN_0 = true :=
  btreeAll_node_some _ r0 l0 rr0 r0_ok l0_ok rr0_ok
end ChiLean
