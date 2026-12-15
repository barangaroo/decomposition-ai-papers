import LinearRyser.Definitions
import OAI.Combinatorics.Ryser.Construction.CoordinateCompatibility
import OAI.Combinatorics.Ryser.Field.Extension
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Exact Cubic-Map Obstruction for Primes `p ≡ 1 (mod 3)`

Explains precisely why the original cubic coordinate change `cubeMap (x, y) = (x^3, y)` cannot
yield a linear intersecting hypergraph over any finite field `k` of characteristic `p ≡ 1 (mod 3)`:

1. For every `a : ℕ`, `p % 3 = 1` implies `3 ∣ (p^a - 1)`.
2. Whenever `3 ∣ (|k| - 1)`, the finite field `k` contains a primitive cube root of unity
   `ω ≠ 1` with `ω^3 = 1`, so `x ↦ x^3` is not injective on `k`.
3. Whenever `(1, 0), (ω, 0) ∈ Y`, the two distinct same-group exceptional edges
   `exceptionalEdge cfg i (1, 0)` and `exceptionalEdge cfg i (ω, 0)` share all `|k| - 1`
   special vertices as well as the horizontal axis vertex, giving intersection size at least
   `|k| > 1` and breaking linearity (`¬ Linear (hypergraph cfg)`).

This sharply motivates our generalized power-map / Frobenius construction `f_p(x, y) = (x^p, y)`,
which removes the congruence restriction `p ≢ 1 (mod 3)` completely.
-/

namespace LinearRyser

noncomputable section

open scoped Classical
open OAI.RyserCoveringCounterexample
open OAI.RyserCoveringCounterexample.Construction

/-- If `p ≡ 1 (mod 3)`, then `3` divides `p^a - 1` for every `a : ℕ`. -/
theorem three_dvd_pow_sub_one_of_mod_three_eq_one {p : ℕ} (hp : p % 3 = 1) (a : ℕ) :
    3 ∣ p ^ a - 1 := by
  have hmod : p ^ a % 3 = 1 := by
    rw [Nat.pow_mod, hp, one_pow]
    rfl
  have hpos : 1 ≤ p ^ a := by
    have hp1 : 1 ≤ p := by omega
    exact Nat.one_le_pow a p hp1
  apply Nat.dvd_of_mod_eq_zero
  omega

/-- Any finite field `k` with `3 ∣ (|k| - 1)` contains an element `ω ≠ 1` with `ω^3 = 1`. -/
theorem exists_nontrivial_cube_root {k : Type*} [Field k] [Fintype k]
    (h3 : 3 ∣ Fintype.card k - 1) : ∃ ω : k, ω ≠ 1 ∧ ω ^ 3 = 1 := by
  have hcardU : Fintype.card kˣ = Fintype.card k - 1 := Fintype.card_units k
  have hdvd : 3 ∣ Fintype.card kˣ := hcardU.symm ▸ h3
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card 3 hdvd
  refine ⟨(u : k), ?_, ?_⟩
  · intro h1
    have hu1 : u = 1 := Units.ext h1
    rw [hu1, orderOf_one] at hu
    omega
  · have hp3 : u ^ 3 = 1 := hu ▸ pow_orderOf_eq_one u
    simpa only [Units.val_pow_eq_pow_val, Units.val_one] using
      congrArg (fun v : kˣ ↦ (v : k)) hp3

/-- Whenever `3 ∣ (|k| - 1)`, the cubing map `x ↦ x^3` fails injectivity on `k`. -/
theorem not_injective_cube_of_three_dvd_card_sub_one {k : Type*} [Field k] [Fintype k]
    (h3 : 3 ∣ Fintype.card k - 1) : ¬ Function.Injective (fun x : k ↦ x ^ 3) := by
  obtain ⟨ω, hne, hω3⟩ := exists_nontrivial_cube_root h3
  intro hinj
  exact hne (hinj (show ω ^ 3 = 1 ^ 3 by rw [hω3, one_pow]))

/-- For any cube root of unity `ω` (`ω^3 = 1`) and any group `i : G`, the two exceptional edges
at `(1, 0)` and `(ω, 0)` in `placedConfiguration` share at least `|k|` distinct vertices:
the horizontal axis ordinary vertex plus all `|k| - 1` special vertices of group `i`. -/
theorem placedCubicHypergraph_inter_card_ge_field
    {k F G : Type*} [Field k] [Field F]
    [Fintype k] [Fintype F] [DecidableEq k] [DecidableEq F] [DecidableEq G]
    (σ : k →+* F) (M : G → PlaneLinearMap F) (b : G → Point F)
    (Y : Finset (Point k)) (X : Finset (Point F))
    (i : G) {ω : k} (hω3 : ω ^ 3 = 1) :
    Fintype.card k ≤
      (exceptionalEdge (placedConfiguration σ M b Y X) i (1, 0) ∩
        exceptionalEdge (placedConfiguration σ M b Y X) i (ω, 0)).card := by
  let data := placedConfiguration σ M b Y X
  let w₁ : Point k := (1, 0)
  let w₂ : Point k := (ω, 0)
  let e₁ := exceptionalEdge data i w₁
  let e₂ := exceptionalEdge data i w₂
  have hcube : cubeMap w₁ = cubeMap w₂ := by
    apply Prod.ext
    · change (1 : k) ^ 3 = ω ^ 3
      rw [one_pow, hω3]
    · rfl
  let dHoriz : Direction F := placedDirection σ (M i) (some 0)
  have hHoriz_not_alt : dHoriz ∉ alteredDirections σ (M i) :=
    placedDirection_axis_notMem_alteredDirections σ (M i) (some 0) (Or.inr rfl)
  let vHoriz : Vertex (k := k) data.altered :=
    ordinaryVertex data (lineThrough dHoriz (placedPoint σ (M i) (b i) w₁))
  have hvHoriz_mem : vHoriz ∈ e₁ ∩ e₂ := by
    refine Finset.mem_inter.mpr ⟨?_, ?_⟩
    · exact (ordinaryVertex_mem_exceptionalEdge_iff data i w₁ _).2
        ⟨hHoriz_not_alt, incidence_lineThrough dHoriz _⟩
    · refine (ordinaryVertex_mem_exceptionalEdge_iff data i w₂ _).2 ⟨hHoriz_not_alt, ?_⟩
      change projection dHoriz (placedPoint σ (M i) (b i) w₂) =
        projection dHoriz (placedPoint σ (M i) (b i) w₁)
      exact (projection_placedPoint_eq_iff σ (M i) (b i) (some 0) w₂ w₁).2 (by
        simp [projection, w₁, w₂])
  let f : Option {d : Direction F // d ∈ alteredDirections σ (M i)} →
      Vertex (k := k) data.altered := fun x ↦
    match x with
    | none => vHoriz
    | some d =>
      specialVertex data i d (projection (some (alteredInverseSlope σ (M i) d)) (cubeMap w₁))
  have hf_mem : ∀ x, f x ∈ e₁ ∩ e₂ := by
    intro x
    cases x with
    | none => exact hvHoriz_mem
    | some d =>
      refine Finset.mem_inter.mpr ⟨?_, ?_⟩
      · exact (specialVertex_mem_exceptionalEdge_iff data i w₁ d _).2 rfl
      · refine (specialVertex_mem_exceptionalEdge_iff data i w₂ d _).2 ?_
        change projection (some (alteredInverseSlope σ (M i) d)) (cubeMap w₂) =
          projection (some (alteredInverseSlope σ (M i) d)) (cubeMap w₁)
        rw [← hcube]
  have hf_inj : Function.Injective f := by
    intro x y hxy
    cases x with
    | none =>
      cases y with
      | none => rfl
      | some _ => exact False.elim (Sum.inl_ne_inr hxy)
    | some d₁ =>
      cases y with
      | none => exact False.elim (Sum.inr_ne_inl hxy)
      | some d₂ =>
        congr 1
        apply Subtype.ext
        exact congrArg (vertexPart data) hxy
  have hcard_le :
      Fintype.card (Option {d : Direction F // d ∈ alteredDirections σ (M i)}) ≤
        (e₁ ∩ e₂).card := by
    calc Fintype.card (Option {d : Direction F // d ∈ alteredDirections σ (M i)})
        = (Finset.univ :
            Finset (Option {d : Direction F // d ∈ alteredDirections σ (M i)})).card :=
          (Finset.card_univ).symm
      _ ≤ (e₁ ∩ e₂).card :=
          Finset.card_le_card_of_injOn f (fun x _ ↦ hf_mem x) (fun x _ y _ h ↦ hf_inj h)
  have hcard_opt :
      Fintype.card (Option {d : Direction F // d ∈ alteredDirections σ (M i)}) =
        Fintype.card k := by
    rw [Fintype.card_option, Fintype.card_coe, card_alteredDirections σ (M i)]
    have hpos : 1 ≤ Fintype.card k := Fintype.card_pos
    omega
  exact hcard_opt ▸ hcard_le

/-- Exact linearity obstruction for `placedConfiguration` (with `cubeMap`): if `ω ≠ 1` satisfies
`ω^3 = 1` and `Y` contains `(1, 0)` and `(ω, 0)`, then for any group `i : G` the two exceptional
edges at `(1, 0)` and `(ω, 0)` are distinct yet share at least `|k| > 1` vertices (by
`placedCubicHypergraph_inter_card_ge_field`), violating `Linear`. -/
theorem placedCubicHypergraph_not_linear_of_cubeRoot
    {k F G : Type*} [Field k] [Field F]
    [Fintype k] [Fintype F] [Fintype G] [DecidableEq k] [DecidableEq F] [DecidableEq G]
    (σ : k →+* F) (M : G → PlaneLinearMap F) (b : G → Point F)
    (Y : Finset (Point k)) (X : Finset (Point F))
    (i : G) {ω : k} (hω_ne : ω ≠ 1) (hω3 : ω ^ 3 = 1)
    (h1Y : ((1 : k), (0 : k)) ∈ Y) (hωY : (ω, (0 : k)) ∈ Y) :
    ¬ Linear (hypergraph (placedConfiguration σ M b Y X)) := by
  let data := placedConfiguration σ M b Y X
  let w₁ : Point k := (1, 0)
  let w₂ : Point k := (ω, 0)
  let e₁ := exceptionalEdge data i w₁
  let e₂ := exceptionalEdge data i w₂
  have he₁_mem : e₁ ∈ hypergraph data := (mem_hypergraph data e₁).2 (Or.inr ⟨i, w₁, h1Y, rfl⟩)
  have he₂_mem : e₂ ∈ hypergraph data := (mem_hypergraph data e₂).2 (Or.inr ⟨i, w₂, hωY, rfl⟩)
  -- The two edges differ at the vertical axis direction `placedDirection σ (M i) none`:
  have he_ne : e₁ ≠ e₂ := by
    intro heq
    let dVert : Direction F := placedDirection σ (M i) none
    have hnot_alt : dVert ∉ alteredDirections σ (M i) :=
      placedDirection_axis_notMem_alteredDirections σ (M i) none (Or.inl rfl)
    let ell : AffineLine F := lineThrough dVert (placedPoint σ (M i) (b i) w₁)
    have hv1 : ordinaryVertex data ell ∈ e₁ :=
      (ordinaryVertex_mem_exceptionalEdge_iff data i w₁ ell).2
        ⟨hnot_alt, incidence_lineThrough dVert _⟩
    have hv2 : ordinaryVertex data ell ∈ e₂ := heq ▸ hv1
    have hproj : projection dVert (placedPoint σ (M i) (b i) w₂) =
        projection dVert (placedPoint σ (M i) (b i) w₁) :=
      ((ordinaryVertex_mem_exceptionalEdge_iff data i w₂ ell).1 hv2).2
    have hsmall : projection none w₂ = projection none w₁ :=
      (projection_placedPoint_eq_iff σ (M i) (b i) none w₂ w₁).1 hproj
    exact hω_ne hsmall
  have hcard_k : Fintype.card k ≤ (e₁ ∩ e₂).card :=
    placedCubicHypergraph_inter_card_ge_field σ M b Y X i hω3
  have hk_gt : 1 < Fintype.card k := Fintype.one_lt_card
  intro hLin
  have hle1 : (e₁ ∩ e₂).card ≤ 1 := hLin e₁ he₁_mem e₂ he₂_mem he_ne
  omega

end

end LinearRyser
