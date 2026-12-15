import ChiLean.Kernel6Data
namespace ChiLean
private def r1 : HalfspaceZ := match kernel6HN_1 with | .node (some v) _ _ => v | _ => ⟨[], 1, 0⟩
private def l1 : BTree HalfspaceZ := match kernel6HN_1 with | .node _ l _ => l | _ => .empty
private def rr1 : BTree HalfspaceZ := match kernel6HN_1 with | .node _ _ r => r | _ => .empty
private theorem r1_ok : checkHalfspace 6 kernel6VTree r1 = true := by decide +kernel
private theorem l1_ok : btreeAll (checkHalfspace 6 kernel6VTree) l1 = true := by decide +kernel
private theorem rr1_ok : btreeAll (checkHalfspace 6 kernel6VTree) rr1 = true := by decide +kernel
theorem kernel6_hn1_ok : btreeAll (checkHalfspace 6 kernel6VTree) kernel6HN_1 = true :=
  btreeAll_node_some _ r1 l1 rr1 r1_ok l1_ok rr1_ok
end ChiLean
