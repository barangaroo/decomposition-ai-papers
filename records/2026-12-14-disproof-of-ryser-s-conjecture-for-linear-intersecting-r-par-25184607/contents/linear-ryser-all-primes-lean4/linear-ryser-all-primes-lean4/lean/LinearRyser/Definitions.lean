import OAI.Combinatorics.Ryser.Hypergraph.Definitions

/-!
# Definitions for Linear Intersecting Hypergraphs and Cluster Edge-Colorings

This module defines linearity (`|e ∩ f| ≤ 1`), strict linear intersection (`|e ∩ f| = 1`),
the linear intersecting Ryser counterexample predicate `LinearExplicitFailureAt`, and the
dual graph-theoretic predicates `IsClusterColoring` (`P₃`-free edge-colorings of complete
graphs), `IsMonoClique`, `InSameMonoComponent`, and `ClusterCliqueCoverFailureAt`.

All base hypergraph definitions (`Hypergraph`, `IsCover`, `Intersecting`, `matchingNumber`,
`coverNumber`, `Uniform`, `PartiteUniform`, `RPartiteUniform`) are imported unmodified from
`OAI.Combinatorics.Ryser.Hypergraph.Definitions`.
-/

namespace LinearRyser

noncomputable section

open scoped Classical
open OAI.RyserCoveringCounterexample

/-- A hypergraph is *linear* if every two distinct edges meet in at most one vertex. -/
def Linear {V : Type*} [DecidableEq V] (H : Hypergraph V) : Prop :=
  ∀ e ∈ H, ∀ f ∈ H, e ≠ f → (e ∩ f).card ≤ 1

/-- A hypergraph is *linear intersecting* if every two distinct edges meet in a unique vertex. -/
def LinearIntersecting {V : Type*} [DecidableEq V] (H : Hypergraph V) : Prop :=
  ∀ e ∈ H, ∀ f ∈ H, e ≠ f → (e ∩ f).card = 1

/-- Linear intersection is equivalent to being both intersecting and linear. -/
theorem linearIntersecting_iff {V : Type*} [DecidableEq V] (H : Hypergraph V) :
    LinearIntersecting H ↔ Intersecting H ∧ Linear H := by
  constructor
  · intro h
    refine ⟨fun e he f hf hne ↦ ?_, fun e he f hf hne ↦ (h e he f hf hne).le⟩
    exact Finset.card_pos.mp (by rw [h e he f hf hne]; decide)
  · rintro ⟨hI, hL⟩ e he f hf hne
    have hpos : 1 ≤ (e ∩ f).card := Finset.card_pos.mpr (hI e he f hf hne)
    exact le_antisymm (hL e he f hf hne) hpos

/-- A finite linear intersecting `r`-partite `r`-uniform hypergraph with `ν(H) = 1` and
`τ(H) = r`, strictly violating Ryser's bound `τ(H) ≤ (r - 1) ν(H)`. -/
def LinearExplicitFailureAt (r : ℕ) : Prop :=
  ∃ (V : Type) (fin : Fintype V) (dec : DecidableEq V),
    letI : Fintype V := fin
    letI : DecidableEq V := dec
    ∃ H : Hypergraph V,
      0 < r ∧ H.Nonempty ∧ RPartiteUniform r H ∧ Uniform r H ∧
        LinearIntersecting H ∧ Intersecting H ∧
        (∃ C : Finset V, IsCover H C) ∧
        matchingNumber H = 1 ∧ coverNumber H = r ∧
        (r - 1) * matchingNumber H < coverNumber H

/-- A symmetric `r`-edge-coloring of the complete graph on `V` in which every color class is
transitive (equivalently, contains no induced `P₃` in any of its three orientations, so every
monochromatic connected component is a clique). -/
def IsClusterColoring {V : Type*} (r : ℕ) (c : V → V → Fin r) : Prop :=
  (∀ x y : V, x ≠ y → c x y = c y x) ∧
  (∀ x y z : V, x ≠ y → y ≠ z → x ≠ z → c x y = c y z → c x z = c x y)

/-- Explicit three-orientation `P₃`-freeness: on any three distinct vertices `x, y, z`, no two
edges of the triangle share a color while the third edge has a different color. -/
def NoInducedP3 {V : Type*} (r : ℕ) (c : V → V → Fin r) : Prop :=
  ∀ x y z : V, x ≠ y → y ≠ z → x ≠ z →
    (c x y = c y z → c x z = c x y) ∧
    (c x y = c x z → c y z = c x y) ∧
    (c x z = c y z → c x y = c x z)

/-- A subset `K` of vertices forms a monochromatic clique of color `i`. -/
def IsMonoClique {V : Type*} {r : ℕ} (c : V → V → Fin r) (i : Fin r) (K : Finset V) : Prop :=
  ∀ x ∈ K, ∀ y ∈ K, x ≠ y → c x y = i

/-- A subset `K` of vertices lies inside a single monochromatic connected component of color `i`. -/
def InSameMonoComponent {V : Type*} {r : ℕ} (c : V → V → Fin r) (i : Fin r)
    (K : Finset V) : Prop :=
  ∀ x ∈ K, ∀ y ∈ K, Relation.ReflTransGen (fun u v ↦ u ≠ v ∧ c u v = i) x y

/-- Dual refutation: a nonempty finite complete graph with a `P₃`-free cluster `r`-edge-coloring
whose vertices can be covered by `r` monochromatic cliques, yet cannot be covered by fewer than
`r` monochromatic connected components (and in particular not by fewer than `r` monochromatic
cliques or trees). -/
def ClusterCliqueCoverFailureAt (r : ℕ) : Prop :=
  ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (_ : Nonempty W) (c : W → W → Fin r),
    IsClusterColoring r c ∧
    (∃ S : Finset (Fin r × Finset W), S.card ≤ r ∧
      (∀ p ∈ S, IsMonoClique c p.1 p.2) ∧ (∀ w : W, ∃ p ∈ S, w ∈ p.2)) ∧
    (∀ S : Finset (Fin r × Finset W),
      (∀ p ∈ S, InSameMonoComponent c p.1 p.2) → (∀ w : W, ∃ p ∈ S, w ∈ p.2) →
      r ≤ S.card)

end

end LinearRyser
