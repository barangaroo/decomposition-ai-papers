import ChiLean.Kernel6Data
namespace ChiLean
private def r3 : HalfspaceZ := match kernel6HN_3 with | .node (some v) _ _ => v | _ => ⟨[], 1, 0⟩
private def l3 : BTree HalfspaceZ := match kernel6HN_3 with | .node _ l _ => l | _ => .empty
private def rr3 : BTree HalfspaceZ := match kernel6HN_3 with | .node _ _ r => r | _ => .empty
private theorem r3_ok : checkHalfspace 6 kernel6VTree r3 = true := by decide +kernel
private theorem l3_ok : btreeAll (checkHalfspace 6 kernel6VTree) l3 = true := by decide +kernel
private theorem rr3_ok : btreeAll (checkHalfspace 6 kernel6VTree) rr3 = true := by decide +kernel
theorem kernel6_hn3_ok : btreeAll (checkHalfspace 6 kernel6VTree) kernel6HN_3 = true :=
  btreeAll_node_some _ r3 l3 rr3 r3_ok l3_ok rr3_ok
end ChiLean
