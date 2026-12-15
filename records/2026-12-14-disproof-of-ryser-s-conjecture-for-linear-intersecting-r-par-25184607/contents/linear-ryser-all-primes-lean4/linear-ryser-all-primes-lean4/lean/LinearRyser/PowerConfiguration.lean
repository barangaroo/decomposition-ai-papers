import LinearRyser.Definitions
import LinearRyser.PowerGadget
import OAI.Combinatorics.Ryser.Construction.ActualHypergraph

/-!
# Linear Intersecting Power-Map Configuration and Cover Obstruction

Instantiates `OAI.RyserCoveringCounterexample.Construction.ConfigurationData` with the
generalized power coordinate change `powerMap e (x, y) = (x^e, y)` (`e ≥ 2`,
`gcd(e, |k| - 1) = 1`) and proves:

1. **Strict linearity and intersection (`|e ∩ f| = 1`)**: every two distinct edges of the
   placed hypergraph intersect in a unique vertex (`placedPowerHypergraph_linearIntersecting`).
2. **Exact covering number `τ(H) = |F| + 1`**: no vertex cover of size at most `|F|` exists
   (`not_isCover_actual_power_group_configuration`), yielding `LinearExplicitFailureAt (|F| + 1)`
   from any good ambient pool (`linearExplicitFailureAt_of_goodAmbientPool_power`).
-/

namespace LinearRyser

noncomputable section

open scoped Classical
open OAI.RyserCoveringCounterexample
open OAI.RyserCoveringCounterexample.Construction

section Linearity

variable {k F G : Type*} [Field k] [Field F]
variable [Fintype k] [Fintype F] [DecidableEq k] [DecidableEq F] [DecidableEq G]

omit [DecidableEq k] in
/-- Axis projections are preserved up to equality by `powerMap e` whenever `power_bijective`. -/
theorem projection_powerMap_axis_eq_iff {e : ℕ} (he : 1 ≤ e)
    (hcop : Nat.Coprime e (Fintype.card k - 1))
    (d : Direction k) (hd : d = none ∨ d = some 0) (p q : Point k) :
    projection d (powerMap e p) = projection d (powerMap e q) ↔
      projection d p = projection d q := by
  rcases hd with rfl | rfl
  · change p.1 ^ e = q.1 ^ e ↔ p.1 = q.1
    exact (power_bijective he hcop).injective.eq_iff
  · simp only [projection_some_zero, powerMap]

omit [Fintype F] in
theorem projection_placedPoint_powerMap_axis_eq_iff
    (σ : k →+* F) (M : PlaneLinearMap F) (b : Point F)
    {e : ℕ} (he : 1 ≤ e) (hcop : Nat.Coprime e (Fintype.card k - 1))
    (d : Direction k) (hd : d = none ∨ d = some 0) (p q : Point k) :
    projection (placedDirection σ M d) (placedPoint σ M b p) =
        projection (placedDirection σ M d) (placedPoint σ M b q) ↔
      projection d (powerMap e p) = projection d (powerMap e q) :=
  (projection_placedPoint_eq_iff σ M b d p q).trans
    (projection_powerMap_axis_eq_iff he hcop d hd p q).symm

omit [Fintype F] in
theorem powerMap_incidence_axis_of_placed_incidence
    (σ : k →+* F) (M : PlaneLinearMap F) (b : Point F)
    {e : ℕ} (he : 1 ≤ e) (hcop : Nat.Coprime e (Fintype.card k - 1))
    (d : Direction k) (hd : d = none ∨ d = some 0)
    (ell : AffineLine F) (hell : ell.1 = placedDirection σ M d)
    (p q : Point k) (hp : Incidence (placedPoint σ M b p) ell)
    (hq : Incidence (placedPoint σ M b q) ell) :
    Incidence (powerMap e p) (lineThrough d (powerMap e q)) := by
  have hproj : projection ell.1 (placedPoint σ M b p) =
      projection ell.1 (placedPoint σ M b q) := hp.trans hq.symm
  rw [hell] at hproj
  exact (projection_placedPoint_powerMap_axis_eq_iff σ M b he hcop d hd p q).1 hproj

/-- `ConfigurationData` using `transform := powerMap e`. -/
def placedPowerConfiguration (e : ℕ) (σ : k →+* F) (M : G → PlaneLinearMap F)
    (b : G → Point F) (Y : Finset (Point k)) (X : Finset (Point F)) :
    ConfigurationData k F G where
  altered i := alteredDirections σ (M i)
  inverseSlope i := alteredInverseSlope σ (M i)
  base i := placedPoint σ (M i) (b i)
  transform := powerMap e
  retained := Y
  ordinaryPoints := X

omit [Fintype k] in
private theorem ordinaryEdge_inter_ordinaryEdge_card_le_one
    (data : ConfigurationData k F G) {x y : Point F} (hxy : x ≠ y) :
    (ordinaryEdge data x ∩ ordinaryEdge data y).card ≤ 1 := by
  refine Finset.card_le_one.mpr ?_
  intro v₁ hv₁ v₂ hv₂
  rcases Finset.mem_inter.mp hv₁ with ⟨hv₁x, hv₁y⟩
  rcases Finset.mem_inter.mp hv₂ with ⟨hv₂x, hv₂y⟩
  obtain ⟨d₁, _, rfl⟩ := Finset.mem_image.mp hv₁x
  obtain ⟨d₂, _, rfl⟩ := Finset.mem_image.mp hv₂x
  have h1 : projection d₁ y = projection d₁ x :=
    (ordinaryVertex_mem_ordinaryEdge_iff data y _).1 hv₁y
  have h2 : projection d₂ y = projection d₂ x :=
    (ordinaryVertex_mem_ordinaryEdge_iff data y _).1 hv₂y
  have hd : d₁ = d₂ := by
    by_contra hne
    exact hxy (point_eq_of_projection_eq_of_ne_direction hne h1.symm h2.symm)
  subst d₂
  rfl

private theorem ordinaryEdge_inter_exceptionalEdge_power_card_le_one
    (e : ℕ) (σ : k →+* F) (M : G → PlaneLinearMap F) (b : G → Point F)
    (Y : Finset (Point k)) (X : Finset (Point F))
    {x : Point F} {j : G} {z : Point k}
    (havoid : ∀ d ∈ alteredDirections σ (M j),
      projection d x ≠ projection d (placedPoint σ (M j) (b j) z)) :
    (ordinaryEdge (placedPowerConfiguration e σ M b Y X) x ∩
      exceptionalEdge (placedPowerConfiguration e σ M b Y X) j z).card ≤ 1 := by
  let data := placedPowerConfiguration e σ M b Y X
  have hne_pt : x ≠ placedPoint σ (M j) (b j) z := by
    obtain ⟨d₀, hd₀⟩ := alteredDirections_nonempty σ (M j)
    intro heq
    exact havoid d₀ hd₀ (by rw [heq])
  refine Finset.card_le_one.mpr ?_
  intro v₁ hv₁ v₂ hv₂
  rcases Finset.mem_inter.mp hv₁ with ⟨hv₁x, hv₁j⟩
  rcases Finset.mem_inter.mp hv₂ with ⟨hv₂x, hv₂j⟩
  obtain ⟨d₁, _, rfl⟩ := Finset.mem_image.mp hv₁x
  obtain ⟨d₂, _, rfl⟩ := Finset.mem_image.mp hv₂x
  have h1 : projection d₁ (placedPoint σ (M j) (b j) z) = projection d₁ x :=
    ((ordinaryVertex_mem_exceptionalEdge_iff data j z _).1 hv₁j).2
  have h2 : projection d₂ (placedPoint σ (M j) (b j) z) = projection d₂ x :=
    ((ordinaryVertex_mem_exceptionalEdge_iff data j z _).1 hv₂j).2
  have hd : d₁ = d₂ := by
    by_contra hne
    exact hne_pt (point_eq_of_projection_eq_of_ne_direction hne h1.symm h2.symm)
  subst d₂
  rfl

private theorem exceptionalEdge_inter_exceptionalEdge_ne_group_power_card_le_one
    (e : ℕ) (σ : k →+* F) (M : G → PlaneLinearMap F) (b : G → Point F)
    (Y : Finset (Point k)) (X : Finset (Point F))
    {i j : G} (hij : i ≠ j) {w z : Point k}
    (hsep : ∀ d ∈ alteredDirections σ (M i),
      projection d (placedPoint σ (M i) (b i) w) ≠
        projection d (placedPoint σ (M j) (b j) z)) :
    (exceptionalEdge (placedPowerConfiguration e σ M b Y X) i w ∩
      exceptionalEdge (placedPowerConfiguration e σ M b Y X) j z).card ≤ 1 := by
  let data := placedPowerConfiguration e σ M b Y X
  have hne_pt : placedPoint σ (M i) (b i) w ≠ placedPoint σ (M j) (b j) z := by
    obtain ⟨d₀, hd₀⟩ := alteredDirections_nonempty σ (M i)
    intro heq
    exact hsep d₀ hd₀ (by rw [heq])
  have mem_ordinary : ∀ v ∈ exceptionalEdge data i w ∩ exceptionalEdge data j z,
      ∃ ell : AffineLine F, v = ordinaryVertex data ell ∧
        projection ell.1 (placedPoint σ (M i) (b i) w) =
          projection ell.1 (placedPoint σ (M j) (b j) z) := by
    intro v hv
    rcases Finset.mem_inter.mp hv with ⟨hvi, hvj⟩
    cases v with
    | inl ell =>
      have hi := ((ordinaryVertex_mem_exceptionalEdge_iff data i w ell).1 hvi).2
      have hj := ((ordinaryVertex_mem_exceptionalEdge_iff data j z ell).1 hvj).2
      exact ⟨ell, rfl, hi.trans hj.symm⟩
    | inr sv =>
      rcases sv with ⟨g, d, c⟩
      by_cases hgi : g = i
      · subst g
        exact False.elim (specialVertex_notMem_exceptionalEdge_of_ne data i j hij z d c hvj)
      · exact False.elim (specialVertex_notMem_exceptionalEdge_of_ne data g i hgi w d c hvi)
  refine Finset.card_le_one.mpr ?_
  intro v₁ hv₁ v₂ hv₂
  obtain ⟨ell₁, rfl, h1⟩ := mem_ordinary v₁ hv₁
  obtain ⟨ell₂, rfl, h2⟩ := mem_ordinary v₂ hv₂
  have hd : ell₁.1 = ell₂.1 := by
    by_contra hne
    exact hne_pt (point_eq_of_projection_eq_of_ne_direction hne h1 h2)
  exact (exceptionalEdge_partite data i w ell₁.1).unique
    ⟨(Finset.mem_inter.mp hv₁).1, rfl⟩
    ⟨(Finset.mem_inter.mp hv₂).1, hd.symm⟩

private theorem exceptionalEdge_inter_sameGroup_power_card_le_one
    {e : ℕ} (he : 1 ≤ e) (σ : k →+* F) (M : G → PlaneLinearMap F) (b : G → Point F)
    (Y : Finset (Point k)) (X : Finset (Point F))
    (hcop : Nat.Coprime e (Fintype.card k - 1))
    {i : G} {w z : Point k} (hwz : w ≠ z) :
    (exceptionalEdge (placedPowerConfiguration e σ M b Y X) i w ∩
      exceptionalEdge (placedPowerConfiguration e σ M b Y X) i z).card ≤ 1 := by
  let data := placedPowerConfiguration e σ M b Y X
  have hpow_ne : powerMap e w ≠ powerMap e z :=
    (powerMap_bijective he hcop).injective.ne hwz
  have mem_pow_dir : ∀ v ∈ exceptionalEdge data i w ∩ exceptionalEdge data i z,
      ∃ a : Direction k, vertexPart data v = placedDirection σ (M i) a ∧
        projection a (powerMap e w) = projection a (powerMap e z) := by
    intro v hv
    rcases Finset.mem_inter.mp hv with ⟨hvw, hvz⟩
    cases v with
    | inl ell =>
      rcases (ordinaryVertex_mem_exceptionalEdge_iff data i w ell).1 hvw with ⟨hnot, hiw⟩
      rcases (ordinaryVertex_mem_exceptionalEdge_iff data i z ell).1 hvz with ⟨_, hiz⟩
      have hin : ell.1 ∈ alteredDirections σ (M i) ∪ axisDirections σ (M i) := by
        by_contra hout
        exact hwz (placedPoint_eq_of_incidence_outside_altered_axis
          σ (M i) (b i) ell hout w z hiw hiz)
      have haxis : ell.1 ∈ axisDirections σ (M i) :=
        (Finset.mem_union.mp hin).resolve_left hnot
      have hproj : projection ell.1 (placedPoint σ (M i) (b i) w) =
          projection ell.1 (placedPoint σ (M i) (b i) z) := hiw.trans hiz.symm
      rcases (mem_axisDirections_iff σ (M i) ell.1).mp haxis with hnone | hzero
      · refine ⟨none, hnone, ?_⟩
        rw [hnone] at hproj
        exact (projection_placedPoint_powerMap_axis_eq_iff σ (M i) (b i) he hcop
          none (Or.inl rfl) w z).1 hproj
      · refine ⟨some 0, hzero, ?_⟩
        rw [hzero] at hproj
        exact (projection_placedPoint_powerMap_axis_eq_iff σ (M i) (b i) he hcop
          (some 0) (Or.inr rfl) w z).1 hproj
    | inr sv =>
      rcases sv with ⟨g, d, c⟩
      have hgi : g = i := by
        by_contra hne
        exact specialVertex_notMem_exceptionalEdge_of_ne data g i hne w d c hvw
      subst g
      have hiw : projection (some (alteredInverseSlope σ (M i) d)) (powerMap e w) = c :=
        (specialVertex_mem_exceptionalEdge_iff data i w d c).1 hvw
      have hiz : projection (some (alteredInverseSlope σ (M i) d)) (powerMap e z) = c :=
        (specialVertex_mem_exceptionalEdge_iff data i z d c).1 hvz
      refine ⟨some (alteredInverseSlope σ (M i) d), ?_, hiw.trans hiz.symm⟩
      exact (placedDirection_inverseSlope σ (M i) d).symm
  refine Finset.card_le_one.mpr ?_
  intro v₁ hv₁ v₂ hv₂
  obtain ⟨a₁, hp₁, hc₁⟩ := mem_pow_dir v₁ hv₁
  obtain ⟨a₂, hp₂, hc₂⟩ := mem_pow_dir v₂ hv₂
  have ha : a₁ = a₂ := by
    by_contra hne
    exact hpow_ne (point_eq_of_projection_eq_of_ne_direction hne hc₁ hc₂)
  have hpart : vertexPart data v₁ = vertexPart data v₂ := by
    rw [hp₁, hp₂, ha]
  exact (exceptionalEdge_partite data i w (vertexPart data v₁)).unique
    ⟨(Finset.mem_inter.mp hv₁).1, rfl⟩
    ⟨(Finset.mem_inter.mp hv₂).1, hpart.symm⟩

variable [Fintype G]

/-- Every two distinct edges of `placedPowerConfiguration` meet in at most one vertex. -/
theorem placedPowerHypergraph_linear
    {e : ℕ} (he : 1 ≤ e) (σ : k →+* F) (M : G → PlaneLinearMap F) (b : G → Point F)
    (Y : Finset (Point k)) (X : Finset (Point F))
    (hcop : Nat.Coprime e (Fintype.card k - 1))
    (havoid : ∀ x ∈ X, ∀ i, ∀ w ∈ Y, ∀ d ∈ alteredDirections σ (M i),
      projection d x ≠ projection d (placedPoint σ (M i) (b i) w))
    (hseparate : ∀ i j : G, i ≠ j → ∀ w ∈ Y, ∀ z ∈ Y,
      ∀ d ∈ alteredDirections σ (M i),
        projection d (placedPoint σ (M i) (b i) w) ≠
          projection d (placedPoint σ (M j) (b j) z)) :
    Linear (hypergraph (placedPowerConfiguration e σ M b Y X)) := by
  let data := placedPowerConfiguration e σ M b Y X
  intro e₁ he₁ e₂ he₂ hne
  rcases (mem_hypergraph data e₁).mp he₁ with ⟨x, hx, rfl⟩ | ⟨i, w, hw, rfl⟩
  · rcases (mem_hypergraph data e₂).mp he₂ with ⟨y, _, rfl⟩ | ⟨j, z, hz, rfl⟩
    · exact ordinaryEdge_inter_ordinaryEdge_card_le_one data (fun h ↦ hne (by rw [h]))
    · exact ordinaryEdge_inter_exceptionalEdge_power_card_le_one e σ M b Y X (havoid x hx j z hz)
  · rcases (mem_hypergraph data e₂).mp he₂ with ⟨y, hy, rfl⟩ | ⟨j, z, hz, rfl⟩
    · rw [Finset.inter_comm]
      exact ordinaryEdge_inter_exceptionalEdge_power_card_le_one e σ M b Y X (havoid y hy i w hw)
    · by_cases hij : i = j
      · subst j
        exact exceptionalEdge_inter_sameGroup_power_card_le_one he σ M b Y X hcop
          (fun h ↦ hne (by rw [h]))
      · exact exceptionalEdge_inter_exceptionalEdge_ne_group_power_card_le_one
          e σ M b Y X hij (hseparate i j hij w hw z hz)

/-- Every two distinct edges of `placedPowerConfiguration` intersect. -/
theorem placedPowerHypergraph_intersecting
    {e : ℕ} (he : 1 ≤ e) (σ : k →+* F) (M : G → PlaneLinearMap F) (b : G → Point F)
    (Y : Finset (Point k)) (X : Finset (Point F))
    (hcop : Nat.Coprime e (Fintype.card k - 1))
    (havoid : ∀ x ∈ X, ∀ i, ∀ w ∈ Y, ∀ d ∈ alteredDirections σ (M i),
      projection d x ≠ projection d (placedPoint σ (M i) (b i) w))
    (hseparate : ∀ i j : G, i ≠ j → ∀ w ∈ Y, ∀ z ∈ Y,
      ∀ d ∈ alteredDirections σ (M i),
        projection d (placedPoint σ (M i) (b i) w) ≠
          projection d (placedPoint σ (M j) (b j) z)) :
    Intersecting (hypergraph (placedPowerConfiguration e σ M b Y X)) :=
  hypergraph_intersecting_of_geometric_data (placedPowerConfiguration e σ M b Y X)
    (fun i ↦ placedDirection σ (M i))
    (fun i ↦ placedDirection_mem_alteredDirections σ (M i))
    (fun i ↦ inverseSlope_placedDirection σ (M i))
    (fun i ↦ placedDirection_axis_notMem_alteredDirections σ (M i))
    (fun i d hd p q hproj ↦
      (projection_placedPoint_powerMap_axis_eq_iff σ (M i) (b i) he hcop d hd p q).2 hproj)
    havoid hseparate

/-- Every two distinct edges of `placedPowerConfiguration` meet in a **unique** vertex
(`|e₁ ∩ e₂| = 1`). -/
theorem placedPowerHypergraph_linearIntersecting
    {e : ℕ} (he : 1 ≤ e) (σ : k →+* F) (M : G → PlaneLinearMap F) (b : G → Point F)
    (Y : Finset (Point k)) (X : Finset (Point F))
    (hcop : Nat.Coprime e (Fintype.card k - 1))
    (havoid : ∀ x ∈ X, ∀ i, ∀ w ∈ Y, ∀ d ∈ alteredDirections σ (M i),
      projection d x ≠ projection d (placedPoint σ (M i) (b i) w))
    (hseparate : ∀ i j : G, i ≠ j → ∀ w ∈ Y, ∀ z ∈ Y,
      ∀ d ∈ alteredDirections σ (M i),
        projection d (placedPoint σ (M i) (b i) w) ≠
          projection d (placedPoint σ (M j) (b j) z)) :
    LinearIntersecting (hypergraph (placedPowerConfiguration e σ M b Y X)) :=
  (linearIntersecting_iff _).2
    ⟨placedPowerHypergraph_intersecting he σ M b Y X hcop havoid hseparate,
     placedPowerHypergraph_linear he σ M b Y X hcop havoid hseparate⟩

end Linearity

section CoverObstruction

variable {k F G : Type*} [Field k] [Field F]
variable [DecidableEq k] [DecidableEq F] [DecidableEq G] [Fintype k] [Fintype F]

private theorem power_lineCapable_has_line {e : ℕ} (he : 1 ≤ e)
    (σ : k →+* F) (M : G → PlaneLinearMap F) (b : G → Point F)
    (Y : Finset (Point k)) (X : Finset (Point F))
    (hcop : Nat.Coprime e (Fintype.card k - 1)) (i : G)
    (v : Vertex (k := k) (placedPowerConfiguration e σ M b Y X).altered)
    (hv : LineCapable (placedPowerConfiguration e σ M b Y X)
      (fun j ↦ axisDirections σ (M j)) i v) :
    ∃ ell : AffineLine k, ∀ w ∈ Y,
      v ∈ exceptionalEdge (placedPowerConfiguration e σ M b Y X) i w →
        Incidence (powerMap e w) ell := by
  let cfg := placedPowerConfiguration e σ M b Y X
  cases v with
  | inl ell =>
    have ha : ell.1 ∈ axisDirections σ (M i) := hv
    have hex : ∃ d : Direction k, (d = none ∨ d = some 0) ∧
        ell.1 = placedDirection σ (M i) d := by
      rcases (mem_axisDirections_iff σ (M i) ell.1).1 ha with h | h
      · exact ⟨none, Or.inl rfl, h⟩
      · exact ⟨some 0, Or.inr rfl, h⟩
    obtain ⟨d, hd, hdir⟩ := hex
    by_cases hactive : ∃ q ∈ Y, ordinaryVertex cfg ell ∈ exceptionalEdge cfg i q
    · obtain ⟨q, _, hq⟩ := hactive
      refine ⟨lineThrough d (powerMap e q), ?_⟩
      intro w _ hw
      exact powerMap_incidence_axis_of_placed_incidence σ (M i) (b i) he hcop
        d hd ell hdir w q
        ((ordinaryVertex_mem_exceptionalEdge_iff cfg i w ell).1 hw).2
        ((ordinaryVertex_mem_exceptionalEdge_iff cfg i q ell).1 hq).2
    · refine ⟨(none, 0), ?_⟩
      intro w hw hmem
      exact (hactive ⟨w, hw, hmem⟩).elim
  | inr tag =>
    rcases tag with ⟨j, d, c⟩
    have hji : j = i := hv
    subst j
    refine ⟨(some (cfg.inverseSlope i d), c), ?_⟩
    intro w _ hw
    exact (specialVertex_mem_exceptionalEdge_iff cfg i w d c).1 hw

private theorem power_not_lineCapable_has_point (e : ℕ)
    (σ : k →+* F) (M : G → PlaneLinearMap F) (b : G → Point F)
    (Y : Finset (Point k)) (X : Finset (Point F)) (i : G)
    (v : Vertex (k := k) (placedPowerConfiguration e σ M b Y X).altered)
    (hv : ¬ LineCapable (placedPowerConfiguration e σ M b Y X)
      (fun j ↦ axisDirections σ (M j)) i v) :
    ∃ p : Point k, ∀ w ∈ Y,
      v ∈ exceptionalEdge (placedPowerConfiguration e σ M b Y X) i w →
        powerMap e w = p := by
  let cfg := placedPowerConfiguration e σ M b Y X
  by_cases ha : ActiveExceptional cfg i v
  · obtain ⟨q, _, hq⟩ := ha
    refine ⟨powerMap e q, ?_⟩
    intro w _ hw
    cases v with
    | inl ell =>
      have hp' := (ordinaryVertex_mem_exceptionalEdge_iff cfg i w ell).1 hw
      have hq' := (ordinaryVertex_mem_exceptionalEdge_iff cfg i q ell).1 hq
      have hout : ell.1 ∉ alteredDirections σ (M i) ∪ axisDirections σ (M i) := by
        intro h
        rcases Finset.mem_union.mp h with h | h
        · exact hp'.1 h
        · exact hv h
      exact congrArg (powerMap e)
        (placedPoint_eq_of_incidence_outside_altered_axis σ (M i) (b i) ell hout w q hp'.2 hq'.2)
    | inr tag =>
      rcases tag with ⟨j, d, c⟩
      have hji : j ≠ i := hv
      exact (specialVertex_notMem_exceptionalEdge_of_ne cfg j i hji w d c hw).elim
  · refine ⟨(0, 0), ?_⟩
    intro w hw hmem
    exact (ha ⟨w, hw, hmem⟩).elim

private theorem power_exceptional_resource_has_line {e : ℕ} (he : 1 ≤ e)
    (σ : k →+* F) (M : G → PlaneLinearMap F) (b : G → Point F)
    (Y : Finset (Point k)) (X : Finset (Point F))
    (hcop : Nat.Coprime e (Fintype.card k - 1)) (i : G)
    (v : Vertex (k := k) (placedPowerConfiguration e σ M b Y X).altered) :
    ∃ ell : AffineLine k, ∀ w ∈ Y,
      v ∈ exceptionalEdge (placedPowerConfiguration e σ M b Y X) i w →
        Incidence (powerMap e w) ell := by
  by_cases hv : LineCapable (placedPowerConfiguration e σ M b Y X)
      (fun j ↦ axisDirections σ (M j)) i v
  · exact power_lineCapable_has_line he σ M b Y X hcop i v hv
  · obtain ⟨p, hp⟩ := power_not_lineCapable_has_point e σ M b Y X i v hv
    refine ⟨lineThrough none p, ?_⟩
    intro w hw hmem
    rw [hp w hw hmem]
    exact incidence_lineThrough none p

private theorem power_exceptional_cover_card_lower_bound {e : ℕ} (he : 1 ≤ e)
    (σ : k →+* F) (M : G → PlaneLinearMap F) (b : G → Point F)
    (Y : Finset (Point k)) (X : Finset (Point F))
    (hcop : Nat.Coprime e (Fintype.card k - 1))
    (hY : GadgetCoverProperty (Y.image (powerMap e))) (i : G)
    (C : Finset (Vertex (k := k) (placedPowerConfiguration e σ M b Y X).altered))
    (hcover : ∀ w ∈ Y, ∃ v ∈ C, v ∈ exceptionalEdge (placedPowerConfiguration e σ M b Y X) i w) :
    Fintype.card k ≤ C.card := by
  let f := fun v ↦ Classical.choose (power_exceptional_resource_has_line he σ M b Y X hcop i v)
  have hLcover : ∀ y ∈ Y.image (powerMap e), ∃ ell ∈ C.image f, Incidence y ell := by
    intro y hy
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨v, hv, hve⟩ := hcover w hw
    exact ⟨f v, Finset.mem_image_of_mem _ hv,
      Classical.choose_spec (power_exceptional_resource_has_line he σ M b Y X hcop i v) w hw hve⟩
  have hweight := hY.weighted_card_lower_bound ∅ (C.image f) (fun y hy ↦ Or.inr (hLcover y hy))
  have hcard : (C.image f).card ≤ C.card := Finset.card_image_le
  simp only [Finset.card_empty, Nat.add_zero] at hweight
  omega

private theorem power_exceptional_resource_weight_lower_bound {e : ℕ} (he : 1 ≤ e)
    (σ : k →+* F) (M : G → PlaneLinearMap F) (b : G → Point F)
    (Y : Finset (Point k)) (X : Finset (Point F))
    (hcop : Nat.Coprime e (Fintype.card k - 1))
    (hY : GadgetCoverProperty (Y.image (powerMap e))) (i : G)
    (C : Finset (Vertex (k := k) (placedPowerConfiguration e σ M b Y X).altered))
    (hcover : ∀ w ∈ Y, ∃ v ∈ C, v ∈ exceptionalEdge (placedPowerConfiguration e σ M b Y X) i w) :
    2 * Fintype.card k ≤
      2 * (lineResources (placedPowerConfiguration e σ M b Y X)
            (fun j ↦ axisDirections σ (M j)) C i).card +
          (pointResources (placedPowerConfiguration e σ M b Y X)
            (fun j ↦ axisDirections σ (M j)) C i).card := by
  let cfg := placedPowerConfiguration e σ M b Y X
  let axes := fun j ↦ axisDirections σ (M j)
  have hlines : ∀ v : Vertex (k := k) cfg.altered,
      ∃ ell : AffineLine k, LineCapable cfg axes i v →
        ∀ w ∈ Y, v ∈ exceptionalEdge cfg i w → Incidence (powerMap e w) ell := by
    intro v
    by_cases hv : LineCapable cfg axes i v
    · obtain ⟨ell, hell⟩ := power_lineCapable_has_line he σ M b Y X hcop i v hv
      exact ⟨ell, fun _ ↦ hell⟩
    · exact ⟨(none, 0), fun h ↦ (hv h).elim⟩
  have hpoints : ∀ v : Vertex (k := k) cfg.altered,
      ∃ p : Point k, ¬ LineCapable cfg axes i v →
        ∀ w ∈ Y, v ∈ exceptionalEdge cfg i w → powerMap e w = p := by
    intro v
    by_cases hv : LineCapable cfg axes i v
    · exact ⟨(0, 0), fun h ↦ (h hv).elim⟩
    · obtain ⟨p, hp⟩ := power_not_lineCapable_has_point e σ M b Y X i v hv
      exact ⟨p, fun _ ↦ hp⟩
  let f := fun v ↦ Classical.choose (hlines v)
  let g := fun v ↦ Classical.choose (hpoints v)
  have hmixed : ∀ y ∈ Y.image (powerMap e),
      y ∈ (pointResources cfg axes C i).image g ∨
        ∃ ell ∈ (lineResources cfg axes C i).image f, Incidence y ell := by
    intro y hy
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨v, hvC, hve⟩ := hcover w hw
    have hactive : ActiveExceptional cfg i v := ⟨w, hw, hve⟩
    by_cases hv : LineCapable cfg axes i v
    · exact Or.inr ⟨f v, Finset.mem_image_of_mem _
        ((mem_lineResources cfg axes C i v).2 ⟨hvC, hv, hactive⟩),
        Classical.choose_spec (hlines v) hv w hw hve⟩
    · apply Or.inl
      rw [Classical.choose_spec (hpoints v) hv w hw hve]
      exact Finset.mem_image_of_mem _
        ((mem_pointResources cfg axes C i v).2 ⟨hvC, hv, hactive⟩)
  have hweight := hY.weighted_card_lower_bound
    ((pointResources cfg axes C i).image g) ((lineResources cfg axes C i).image f) hmixed
  have hL : ((lineResources cfg axes C i).image f).card ≤ (lineResources cfg axes C i).card :=
    Finset.card_image_le
  have hB : ((pointResources cfg axes C i).image g).card ≤ (pointResources cfg axes C i).card :=
    Finset.card_image_le
  change 2 * Fintype.card k ≤
    2 * (lineResources cfg axes C i).card + (pointResources cfg axes C i).card
  omega

private theorem power_finite_inside_center_impossible [Fintype G] {e : ℕ} (he : 1 ≤ e)
    (σ : k →+* F) (M : G → PlaneLinearMap F) (b : G → Point F)
    (Y : Finset (Point k)) (X : Finset (Point F))
    (hcop : Nat.Coprime e (Fintype.card k - 1))
    (hY : GadgetCoverProperty (Y.image (powerMap e))) (i : G) (wp : Point k)
    (C : Finset (Vertex (k := k) (placedPowerConfiguration e σ M b Y X).altered))
    (hC : IsCover (hypergraph (placedPowerConfiguration e σ M b Y X)) C)
    (hCcard : C.card ≤ Fintype.card F) (B : Finset (AffineLine F))
    (hforced : forcedPencilVertices (placedPowerConfiguration e σ M b Y X) B
      (Sum.inl (placedPoint σ (M i) (b i) wp)) ⊆ C)
    (hdeleted : (B ∩ affinePencil
      (Sum.inl (placedPoint σ (M i) (b i) wp))).card ≤ Fintype.card k - 1) :
    False := by
  let cfg := placedPowerConfiguration e σ M b Y X
  let P := forcedPencilVertices cfg B (Sum.inl (placedPoint σ (M i) (b i) wp))
  let A := C \ P
  let f := fun v ↦ Classical.choose (power_exceptional_resource_has_line he σ M b Y X hcop i v)
  let vertical := lineThrough none (powerMap e wp)
  let horizontal := lineThrough (some 0) (powerMap e wp)
  let L := insert vertical (insert horizontal (A.image f))
  have hvertical : vertical ∈ L := Finset.mem_insert_self _ _
  have hhorizontal : horizontal ∈ L := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hLcard : L.card ≤ A.card + 2 := by
    have h1 := Finset.card_insert_le vertical (insert horizontal (A.image f))
    have h2 := Finset.card_insert_le horizontal (A.image f)
    have h3 : (A.image f).card ≤ A.card := Finset.card_image_le
    change (insert vertical (insert horizontal (A.image f))).card ≤ A.card + 2
    omega
  have hcover : ∀ y ∈ Y.image (powerMap e), ∃ ell ∈ L, Incidence y ell := by
    intro y hy
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨v, hvC, hve⟩ := exceptional_cover_of_vertex_cover cfg C hC i w hw
    by_cases hvP : v ∈ P
    · obtain ⟨ell, hell, rfl⟩ := Finset.mem_image.mp hvP
      have hwp : Incidence (placedPoint σ (M i) (b i) wp) ell :=
        (mem_affinePencil _ ell).1 (Finset.mem_sdiff.mp hell).1
      have hw' := (ordinaryVertex_mem_exceptionalEdge_iff cfg i w ell).1 hve
      by_cases haxis : ell.1 ∈ axisDirections σ (M i)
      · rcases (mem_axisDirections_iff σ (M i) ell.1).1 haxis with hd | hd
        · exact ⟨vertical, hvertical,
            powerMap_incidence_axis_of_placed_incidence σ (M i) (b i) he hcop
              none (Or.inl rfl) ell hd w wp hw'.2 hwp⟩
        · exact ⟨horizontal, hhorizontal,
            powerMap_incidence_axis_of_placed_incidence σ (M i) (b i) he hcop
              (some 0) (Or.inr rfl) ell hd w wp hw'.2 hwp⟩
      · have hout : ell.1 ∉ alteredDirections σ (M i) ∪ axisDirections σ (M i) := by
          intro h
          rcases Finset.mem_union.mp h with h | h
          · exact hw'.1 h
          · exact haxis h
        have hsame : w = wp :=
          placedPoint_eq_of_incidence_outside_altered_axis σ (M i) (b i) ell hout w wp hw'.2 hwp
        subst w
        exact ⟨vertical, hvertical, incidence_lineThrough none (powerMap e wp)⟩
    · have hvA : v ∈ A := Finset.mem_sdiff.mpr ⟨hvC, hvP⟩
      refine ⟨f v, Finset.mem_insert_of_mem
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem f hvA)), ?_⟩
      exact Classical.choose_spec
        (power_exceptional_resource_has_line he σ M b Y X hcop i v) w hw hve
  have hpositive := finite_deletedPencil_card_pos cfg B
    (placedPoint σ (M i) (b i) wp) C hforced hCcard
  have hremaining : A.card ≤
      (B ∩ affinePencil (Sum.inl (placedPoint σ (M i) (b i) wp))).card - 1 :=
    finite_additional_card_le cfg B (placedPoint σ (M i) (b i) wp) C hforced hCcard
  have hsmall : L.card ≤ Fintype.card k := by omega
  have hdirections : vertical.1 ≠ horizontal.1 := by
    simp only [vertical, horizontal, lineThrough_direction, ne_eq, reduceCtorEq, not_false_eq_true]
  exact hY.not_line_cover_of_distinct_directions L hsmall hvertical hhorizontal hdirections hcover

theorem not_isCover_actual_power_group_configuration
    {e : ℕ} (he : 1 ≤ e) (σ : k →+* F) (u v : k) (huv : u ≠ v)
    (a : GadgetOutcome k) (b : ConfigurationGroup σ → Point F) (X : Finset (Point F))
    (hu : u ≠ 0) (hv : v ≠ 0)
    (hcop : Nat.Coprime e (Fintype.card k - 1)) (ha : GoodPowerGadget e a)
    (δ : ℝ) (hδ : 0 < δ)
    (hgap : 1 + (δ / 10) * Fintype.card F < δ * Fintype.card F / 2)
    (hsep : DeletionSeparated σ (groupPlacement σ u v huv) b a)
    (hthin : ∀ p : Point F,
      OffPencilThin (placedPowerConfiguration e σ (groupPlacement σ u v huv)
        b (retainedPoints a) X) p)
    (hline : ∀ ell ∉ allDeletedLines σ (groupPlacement σ u v huv) b a,
      δ * Fintype.card F / 2 ≤ ((X ∩ linePoints ell).card : ℝ))
    (hnear : ∀ L : Finset (AffineLine F), L.card ≤ Fintype.card F →
      (∀ x ∈ X, ∃ ell ∈ L, Incidence x ell) →
      ∃ p : ProjectivePoint F,
        (1 - δ / 10) * Fintype.card F ≤ ((L ∩ affinePencil p).card : ℝ))
    (C : Finset (Vertex (k := k)
      (placedPowerConfiguration e σ (groupPlacement σ u v huv) b (retainedPoints a) X).altered))
    (hCcard : C.card ≤ Fintype.card F) :
    ¬ IsCover (hypergraph (placedPowerConfiguration e σ (groupPlacement σ u v huv)
        b (retainedPoints a) X)) C := by
  let _ := hδ
  classical
  let M := groupPlacement σ u v huv
  let data := placedPowerConfiguration e σ M b (retainedPoints a) X
  let axes := fun i : ConfigurationGroup σ ↦ axisDirections σ (M i)
  intro hC
  let B := allDeletedLines σ M b a
  have hY : GadgetCoverProperty ((retainedPoints a).image (powerMap e)) := ha.2.2
  have hordinary := ordinaryLines_cover_ordinaryPoints data C hC
  obtain ⟨p, hp⟩ := hnear (ordinaryLines data C)
    ((ordinaryLines_card_le data C).trans hCcard) hordinary
  have hforced : forcedPencilVertices data B p ⊆ C :=
    forcedPencilVertices_subset_of_near_pencil data C hC hCcard B p δ (δ / 10)
      hgap hline hp
  cases p with
  | inr d =>
    let I : Finset (ConfigurationGroup σ) :=
      Finset.univ.filter (fun i ↦ d ∈ groupAltered σ u v huv i)
    have hIle : I.card ≤ 2 := groupAltered_multiplicity_le_two σ u v huv d
    have hdeleted : (B ∩ affinePencil (Sum.inr d)).card ≤
        I.card * (Fintype.card k - 1) :=
      card_allDeletedLines_inter_affinePencil_infinite_le σ M b a ha.1 d
    obtain ⟨i, hi⟩ := exists_groupAltered σ u v huv hu hv d
    have hiI : i ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
    by_cases hother : ∃ j ∈ I, j ≠ i
    · obtain ⟨j, hjI, hji⟩ := hother
      have hij : i ≠ j := hji.symm
      have hj : d ∈ groupAltered σ u v huv j := (Finset.mem_filter.mp hjI).2
      have hItwo : I.card = 2 := by
        have hgt : 1 < I.card := Finset.one_lt_card.mpr ⟨i, hiI, j, hjI, hij⟩
        omega
      rw [hItwo] at hdeleted
      let A := C \ forcedPencilVertices data B (Sum.inr d)
      have hcoveri := exceptional_cover_additional_of_altered data C hC B d i hi
      have hcoverj := exceptional_cover_additional_of_altered data C hC B d j hj
      have hiw := power_exceptional_resource_weight_lower_bound he σ M b (retainedPoints a) X
        hcop hY i A hcoveri
      have hjw := power_exceptional_resource_weight_lower_bound he σ M b (retainedPoints a) X
        hcop hY j A hcoverj
      have hbudget : A.card ≤ 2 * (Fintype.card k - 1) :=
        infinite_additional_card_le_of_deleted_le data B d C hforced hCcard
          (2 * (Fintype.card k - 1)) hdeleted
      exact two_group_resource_budget_impossible A
        (lineResources data axes A i) (pointResources data axes A i)
        (lineResources data axes A j) (pointResources data axes A j)
        (Fintype.card k) Fintype.card_pos
        (lineResources_subset data axes A i) (pointResources_subset data axes A i)
        (lineResources_subset data axes A j) (pointResources_subset data axes A j)
        (lineResources_disjoint_pointResources data axes A i)
        (lineResources_disjoint_pointResources data axes A j)
        (lineResources_disjoint_other_of_axis_subset data axes A i j hij
          (shared_groupAltered_axes_subset σ u v huv hu hv hij hi hj))
        (lineResources_disjoint_other_of_axis_subset data axes A j i hij.symm
          (shared_groupAltered_axes_subset σ u v huv hu hv hji hj hi))
        hiw hjw hbudget
    · have hIone : I.card = 1 := by
        have hsub : I ⊆ {i} := by
          intro j hj
          have hji : j = i := by
            by_contra hji
            exact hother ⟨j, hj, hji⟩
          exact Finset.mem_singleton.mpr hji
        have hle : I.card ≤ 1 := by
          simpa only [Finset.card_singleton] using Finset.card_le_card hsub
        have hpos : 0 < I.card := Finset.card_pos.mpr ⟨i, hiI⟩
        omega
      rw [hIone, one_mul] at hdeleted
      have hcover := exceptional_cover_additional_of_altered data C hC B d i hi
      have hlower := power_exceptional_cover_card_lower_bound he σ M b (retainedPoints a) X
        hcop hY i (C \ forcedPencilVertices data B (Sum.inr d)) hcover
      have hupper := infinite_additional_card_le_of_deleted_le data B d C hforced hCcard
        (Fintype.card k - 1) hdeleted
      have hs : 0 < Fintype.card k := Fintype.card_pos
      omega
  | inl p =>
    by_cases hinside : ∃ i : ConfigurationGroup σ, p ∈ placedSubplane σ (M i) (b i)
    · obtain ⟨i, hpi⟩ := hinside
      have hdeleted := card_deletedPencil_le_of_mem_placedSubplane σ M b a hsep i p hpi
      have hpencil : deletedPencil σ M b a p = B ∩ affinePencil (Sum.inl p) := by
        ext ell
        simp only [mem_deletedPencil, Finset.mem_inter, mem_affinePencil,
          projectiveIncidence_finite_affine, B]
      rw [hpencil] at hdeleted
      obtain ⟨wp, rfl⟩ := (mem_placedSubplane_iff σ (M i) (b i) p).1 hpi
      exact power_finite_inside_center_impossible he σ M b (retainedPoints a) X hcop hY
        i wp C hC hCcard B hforced hdeleted
    · have hout : ∀ i : ConfigurationGroup σ, p ∉ placedSubplane σ (M i) (b i) :=
        fun i hi ↦ hinside ⟨i, hi⟩
      exact not_isCover_of_finite_outside_placedSubplanes σ M b a ha.1 hsep data
        (fun _ ↦ rfl) (fun _ ↦ rfl) rfl p hout (hthin p) C hforced hCcard hC

/-- From any good ambient pool and a good power gadget, build a finite linear intersecting
`(|F| + 1)`-partite `(|F| + 1)`-uniform hypergraph with `ν = 1` and `τ = |F| + 1`. -/
theorem linearExplicitFailureAt_of_goodAmbientPool_power
    {k F : Type} [Field k] [Field F] [Fintype k] [Fintype F] [DecidableEq k] [DecidableEq F]
    {e : ℕ} (he : 1 ≤ e) (σ : k →+* F) (u v : k) (huv : u ≠ v) (hu : u ≠ 0) (hv : v ≠ 0)
    (a : GadgetOutcome k) (ha : GoodPowerGadget e a)
    (hcop : Nat.Coprime e (Fintype.card k - 1))
    (K : ℕ) (pool : AmbientPool σ K)
    (hpool : GoodAmbientPool σ u v huv a ha.1 K pool)
    (hgap : 1 + ambientDeletionDelta (Fintype.card k) K / 10 * Fintype.card F <
      ambientDeletionDelta (Fintype.card k) K * Fintype.card F / 2) :
    LinearExplicitFailureAt (Fintype.card F + 1) := by
  classical
  obtain ⟨⟨choiceFin, hchoice⟩, hrigid, hthin⟩ := hpool
  let choice : ConfigurationGroup σ → Fin K := fun i ↦
    choiceFin ((Fintype.equivFin (ConfigurationGroup σ)) i)
  let b : ConfigurationGroup σ → Point F := fun i ↦ pool i (choice i)
  let X := ambientSelectedSurvivors σ u v huv a K pool choice
  let data := placedPowerConfiguration e σ (groupPlacement σ u v huv) b (retainedPoints a) X
  let δ := ambientDeletionDelta (Fintype.card k) K
  have hshift : selectedShifts σ (ambientFlatPoolEquiv σ K pool) choiceFin = b := by
    funext i
    change pool ((Fintype.equivFin (ConfigurationGroup σ)).symm
      ((Fintype.equivFin (ConfigurationGroup σ)) i))
        (choiceFin ((Fintype.equivFin (ConfigurationGroup σ)) i)) =
      pool i (choiceFin ((Fintype.equivFin (ConfigurationGroup σ)) i))
    rw [Equiv.symm_apply_apply]
  have hsep : DeletionSeparated σ (groupPlacement σ u v huv) b a := by
    have h := selectedShifts_deletionSeparated σ u v huv
      (ambientFlatPoolEquiv σ K pool) choiceFin hchoice a
    rw [hshift] at h
    exact h
  obtain ⟨hline, hnear⟩ := ambientPool_goodLineCover_selected
    σ u v huv a ha.1 K pool choice δ (δ / 10) hrigid
  have hnear' : ∀ L : Finset (AffineLine F), L.card ≤ Fintype.card F →
      (∀ x ∈ X, ∃ ell ∈ L, Incidence x ell) →
      ∃ p : ProjectivePoint F,
        (1 - δ / 10) * Fintype.card F ≤ ((L ∩ affinePencil p).card : ℝ) := by
    intro L hL hcover
    have hsub : X ⊆ L.biUnion linePoints := by
      intro x hx
      obtain ⟨ell, hell, hxell⟩ := hcover x hx
      exact Finset.mem_biUnion.mpr ⟨ell, hell, (mem_linePoints x ell).mpr hxell⟩
    obtain ⟨p, hp⟩ := hnear L hL hsub
    refine ⟨p, ?_⟩
    have heq : LineCover.coverPencil L p = L ∩ affinePencil p := by
      ext ell
      simp only [LineCover.mem_coverPencil, Finset.mem_inter, mem_affinePencil]
    rw [heq] at hp
    exact hp
  have hthin' : ∀ p : Point F, OffPencilThin data p := by
    intro p ell hp
    apply (Finset.card_le_card ?_).trans (hthin p ell hp)
    intro i hi
    obtain ⟨w, _, hinc, hdir⟩ := (mem_offPencilGroups data p ell i).mp hi
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, choice i, ?_⟩
    refine ⟨(groupPlacement σ u v huv i).apply (mapPoint σ w), ?_,
      joinDirection p (data.base i w), hdir, hinc, ?_⟩
    · exact Finset.mem_image.mpr ⟨w, Finset.mem_univ _, rfl⟩
    · exact incidence_joinLine_right p (data.base i w)
  have hne : (hypergraph data).Nonempty :=
    hypergraph_nonempty data none ha.retained_nonempty
  have hLI : LinearIntersecting (hypergraph data) := by
    apply placedPowerHypergraph_linearIntersecting he σ (groupPlacement σ u v huv)
      b (retainedPoints a) X hcop
    · intro x hx i w hw d hd
      exact ambientSelectedSurvivors_projection_ne σ u v huv a K pool choice x hx i w hw d hd
    · intro i j hij w hw z _ d hd
      exact DeletionSeparated.retained_projection_ne σ (groupPlacement σ u v huv)
        b a hsep i j hij w hw z d hd
  have hI : Intersecting (hypergraph data) := ((linearIntersecting_iff _).1 hLI).1
  have hpart : RPartiteUniform (Fintype.card F + 1) (hypergraph data) :=
    hypergraph_rPartiteUniform data
  have hrpos : 0 < Fintype.card F + 1 := Nat.zero_lt_succ _
  have hsmall : ∀ C : Finset (Vertex (k := k) data.altered),
      C.card ≤ (Fintype.card F + 1) - 1 → ¬ IsCover (hypergraph data) C := by
    intro C hCcard
    have hCq : C.card ≤ Fintype.card F := by omega
    exact not_isCover_actual_power_group_configuration he σ u v huv a b X hu hv hcop ha
      δ (ambientDeletionDelta_pos _ _) hgap hsep hthin' hline hnear' C hCq
  have hmatch : matchingNumber (hypergraph data) = 1 :=
    matchingNumber_eq_one_of_nonempty_intersecting hne hI
  have hcov : coverNumber (hypergraph data) = Fintype.card F + 1 :=
    coverNumber_eq_rank_of_no_small_cover hrpos hpart.uniform hne hI hsmall
  refine ⟨Vertex (k := k) data.altered, inferInstance, inferInstance, hypergraph data,
    hrpos, hne, hpart, hpart.uniform, hLI, hI,
    (hpart.nonemptyEdges hrpos).exists_cover, hmatch, hcov, ?_⟩
  rw [hmatch, hcov, Nat.mul_one]
  exact Nat.sub_lt hrpos (by decide)

end CoverObstruction

end

end LinearRyser
