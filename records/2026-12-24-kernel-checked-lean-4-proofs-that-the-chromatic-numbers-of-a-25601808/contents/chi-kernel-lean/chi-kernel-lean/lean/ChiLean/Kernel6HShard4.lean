import ChiLean.Kernel6Data
namespace ChiLean
private def r4 : HalfspaceZ := match kernel6HN_4 with | .node (some v) _ _ => v | _ => ⟨[], 1, 0⟩
private def l4 : BTree HalfspaceZ := match kernel6HN_4 with | .node _ l _ => l | _ => .empty
private def rr4 : BTree HalfspaceZ := match kernel6HN_4 with | .node _ _ r => r | _ => .empty
private theorem r4_ok : checkHalfspace 6 kernel6VTree r4 = true := by decide +kernel
private theorem l4_ok : btreeAll (checkHalfspace 6 kernel6VTree) l4 = true := by decide +kernel
private theorem rr4_ok : btreeAll (checkHalfspace 6 kernel6VTree) rr4 = true := by decide +kernel
theorem kernel6_hn4_ok : btreeAll (checkHalfspace 6 kernel6VTree) kernel6HN_4 = true :=
  btreeAll_node_some _ r4 l4 rr4 r4_ok l4_ok rr4_ok
end ChiLean
