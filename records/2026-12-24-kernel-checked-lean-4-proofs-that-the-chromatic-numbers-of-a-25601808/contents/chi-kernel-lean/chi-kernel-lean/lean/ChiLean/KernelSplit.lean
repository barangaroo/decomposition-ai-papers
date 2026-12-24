import ChiLean.KernelTypes

/-!
# Generic `BTree` splitting lemmas for sharded `decide +kernel` checks (Mathlib-free)

`btreeAll p t` is proved from three independent pieces: the root value (`btRootOk`), the left
subtree (`btLeft`) and the right subtree (`btRight`). Paths of `btLeft`/`btRight` let shard files
address any subtree of a certificate `BTree` without the exporter having to name it.
-/

namespace ChiLean

def btLeft {α : Type} : BTree α → BTree α
  | .empty => .empty
  | .node _ l _ => l

def btRight {α : Type} : BTree α → BTree α
  | .empty => .empty
  | .node _ _ r => r

def btRootOk {α : Type} (p : α → Bool) : BTree α → Bool
  | .node (some v) _ _ => p v
  | _ => true

theorem btreeAll_split {α : Type} (p : α → Bool) (t : BTree α)
    (h0 : btRootOk p t = true) (hl : btreeAll p (btLeft t) = true)
    (hr : btreeAll p (btRight t) = true) : btreeAll p t = true := by
  cases t with
  | empty => rfl
  | node v l r =>
    cases v with
    | none => exact btreeAll_node_none p l r hl hr
    | some x => exact btreeAll_node_some p x l r h0 hl hr

end ChiLean
