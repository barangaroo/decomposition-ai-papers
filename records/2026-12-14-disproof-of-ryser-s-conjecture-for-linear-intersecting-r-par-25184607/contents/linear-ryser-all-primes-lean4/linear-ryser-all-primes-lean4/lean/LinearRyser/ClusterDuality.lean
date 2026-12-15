import LinearRyser.Definitions
import OAI.Combinatorics.Ryser.Hypergraph.Infinitude
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod

/-!
# Exact Duality Between Linear Intersecting `r`-Partite Hypergraphs and Cluster `r`-Colorings

Proves:
1. `isClusterColoring_iff_noInducedP3`: symmetry + transitivity (`IsClusterColoring`) is
   equivalent to symmetry + absence of induced `P₃` in all three orientations (`NoInducedP3`).
2. `isMonoClique_iff_inSameMonoComponent`: in a cluster coloring, monochromatic cliques
   coincide with subsets contained in a single monochromatic connected component.
3. `linearExplicitFailureAt_iff_clusterCliqueCoverFailureAt`: for every `r > 0`, a finite
   linear intersecting `r`-partite `r`-uniform hypergraph with `ν = 1, τ = r` exists if and
   only if a nonempty finite complete graph admits a `P₃`-free cluster `r`-edge-coloring whose
   monochromatic clique-cover number (and monochromatic component-cover number) equals `r`.
-/

namespace LinearRyser

noncomputable section

open scoped BigOperators Classical
open OAI.RyserCoveringCounterexample

/-- A symmetric edge-coloring is a cluster coloring iff it contains no induced `P₃` in any of
the three orientations on every triple of distinct vertices. -/
theorem isClusterColoring_iff_noInducedP3 {V : Type*} {r : ℕ} (c : V → V → Fin r) :
    IsClusterColoring r c ↔ (∀ x y : V, x ≠ y → c x y = c y x) ∧ NoInducedP3 r c := by
  constructor
  · rintro ⟨hsym, htrans⟩
    refine ⟨hsym, fun x y z hxy hyz hxz ↦ ⟨htrans x y z hxy hyz hxz, ?_, ?_⟩⟩
    · intro h
      have h1 : c y x = c x z := (hsym y x hxy.symm).trans h
      have h2 : c y z = c y x := htrans y x z hxy.symm hxz hyz h1
      exact h2.trans (hsym y x hxy.symm)
    · intro h
      have h1 : c x z = c z y := h.trans (hsym y z hyz)
      exact htrans x z y hxz hyz.symm hxy h1
  · rintro ⟨hsym, hno⟩
    exact ⟨hsym, fun x y z hxy hyz hxz h ↦ (hno x y z hxy hyz hxz).1 h⟩

/-- In a cluster coloring, every subset contained in a monochromatic connected component is a
monochromatic clique. -/
theorem isMonoClique_of_inSameMonoComponent {V : Type*} {r : ℕ} {c : V → V → Fin r}
    (hc : IsClusterColoring r c) {i : Fin r} {K : Finset V}
    (hconn : InSameMonoComponent c i K) : IsMonoClique c i K := by
  have step : ∀ u v : V, Relation.ReflTransGen (fun a b ↦ a ≠ b ∧ c a b = i) u v →
      u ≠ v → c u v = i := by
    intro u v hpath
    induction hpath with
    | refl => intro hne; exact (hne rfl).elim
    | @tail b d _ hbd ih =>
      intro hud
      by_cases hub : u = b
      · subst b; exact hbd.2
      · have hub_c : c u b = i := ih hub
        have htrans := hc.2 u b d hub hbd.1 hud (hub_c.trans hbd.2.symm)
        exact htrans.trans hub_c
  intro x hx y hy hxy
  exact step x y (hconn x hx y hy) hxy

/-- Conversely, every monochromatic clique is trivially contained in a monochromatic connected
component. -/
theorem inSameMonoComponent_of_isMonoClique {V : Type*} {r : ℕ} {c : V → V → Fin r}
    {i : Fin r} {K : Finset V} (hclq : IsMonoClique c i K) : InSameMonoComponent c i K := by
  intro x hx y hy
  by_cases hxy : x = y
  · subst y; exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single ⟨hxy, hclq x hx y hy hxy⟩

/-- In a cluster coloring, `InSameMonoComponent` coincides with `IsMonoClique`. -/
theorem isMonoClique_iff_inSameMonoComponent {V : Type*} {r : ℕ} {c : V → V → Fin r}
    (hc : IsClusterColoring r c) {i : Fin r} {K : Finset V} :
    IsMonoClique c i K ↔ InSameMonoComponent c i K :=
  ⟨inSameMonoComponent_of_isMonoClique, isMonoClique_of_inSameMonoComponent hc⟩

/-- Forward duality: a linear intersecting `r`-partite hypergraph with `ν = 1, τ = r` induces
a canonical `P₃`-free cluster `r`-edge-coloring of the complete graph on its edges with
monochromatic clique-cover number and component-cover number equal to `r`. -/
theorem clusterCliqueCoverFailureAt_of_linearExplicitFailureAt {r : ℕ}
    (hfail : LinearExplicitFailureAt r) : ClusterCliqueCoverFailureAt r := by
  classical
  rcases hfail with ⟨V, finV, decV, H, hrpos, hne, ⟨part, hpart⟩, _hU, hLI, _hI,
    _hcovEx, _hmatch, hcovNum, _hstrict⟩
  let _ : Fintype V := finV
  let _ : DecidableEq V := decV
  let W := {e : Finset V // e ∈ H}
  obtain ⟨e₀, he₀⟩ := hne
  have hWne : Nonempty W := ⟨⟨e₀, he₀⟩⟩
  let xOf (e : W) (i : Fin r) : V := Classical.choose (hpart e.1 e.2 i).exists
  have hxOf_mem (e : W) (i : Fin r) : xOf e i ∈ e.1 ∧ part (xOf e i) = i :=
    Classical.choose_spec (hpart e.1 e.2 i).exists
  have hxOf_eq_of_mem (e : W) {v : V} (hv : v ∈ e.1) : xOf e (part v) = v :=
    (hpart e.1 e.2 (part v)).unique (hxOf_mem e (part v)) ⟨hv, rfl⟩
  have huniq_part (e f : W) (hef : e ≠ f) : ∃! i : Fin r, xOf e i = xOf f i := by
    have hne_set : e.1 ≠ f.1 := fun h ↦ hef (Subtype.ext h)
    have hcard1 : (e.1 ∩ f.1).card = 1 := hLI e.1 e.2 f.1 f.2 hne_set
    obtain ⟨v, hv_eq⟩ := Finset.card_eq_one.mp hcard1
    have hv_mem : v ∈ e.1 ∩ f.1 := by rw [hv_eq]; exact Finset.mem_singleton_self v
    rcases Finset.mem_inter.mp hv_mem with ⟨hve, hvf⟩
    refine ⟨part v, ?_, ?_⟩
    · dsimp only
      rw [hxOf_eq_of_mem e hve, hxOf_eq_of_mem f hvf]
    · intro i hi
      have hv' : xOf e i ∈ e.1 ∩ f.1 :=
        Finset.mem_inter.mpr ⟨(hxOf_mem e i).1, hi ▸ (hxOf_mem f i).1⟩
      rw [hv_eq, Finset.mem_singleton] at hv'
      rw [← hv', (hxOf_mem e i).2]
  let c : W → W → Fin r := fun e f ↦
    if h : e = f then ⟨0, hrpos⟩ else Classical.choose (huniq_part e f h).exists
  have hc_spec (e f : W) (hef : e ≠ f) : xOf e (c e f) = xOf f (c e f) := by
    simp only [c, dite_eq_right hef]
    exact Classical.choose_spec (huniq_part e f hef).exists
  have hc_eq_iff (e f : W) (hef : e ≠ f) (i : Fin r) :
      c e f = i ↔ xOf e i = xOf f i := by
    constructor
    · rintro rfl; exact hc_spec e f hef
    · intro hi; exact (huniq_part e f hef).unique (hc_spec e f hef) hi
  have hcluster : IsClusterColoring r c := by
    refine ⟨?_, ?_⟩
    · intro e f hef
      exact (hc_eq_iff e f hef (c f e)).2 (hc_spec f e hef.symm).symm
    · intro e f g hef hfg heg hcf
      have h1 : xOf e (c e f) = xOf f (c e f) := hc_spec e f hef
      have h2 : xOf f (c e f) = xOf g (c e f) := by rw [hcf]; exact hc_spec f g hfg
      exact (hc_eq_iff e g heg (c e f)).2 (h1.trans h2)
  refine ⟨W, inferInstance, inferInstance, hWne, c, hcluster, ?_, ?_⟩
  · let w₀ : W := ⟨e₀, he₀⟩
    let clq (i : Fin r) : Finset W := Finset.univ.filter (fun w ↦ w = w₀ ∨ c w₀ w = i)
    let S : Finset (Fin r × Finset W) := Finset.univ.image (fun i : Fin r ↦ (i, clq i))
    refine ⟨S, ?_, ?_, ?_⟩
    · calc S.card ≤ (Finset.univ : Finset (Fin r)).card := Finset.card_image_le
        _ = r := Fintype.card_fin r
    · intro p hp
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
      intro x hx y hy hxy
      rcases (Finset.mem_filter.mp hx).2 with rfl | hxw
      · rcases (Finset.mem_filter.mp hy).2 with rfl | hyw
        · exact (hxy rfl).elim
        · exact hyw
      · rcases (Finset.mem_filter.mp hy).2 with rfl | hyw
        · exact (hcluster.1 x w₀ hxy).trans hxw
        · have hxi : xOf w₀ i = xOf x i := by
            by_cases h0 : w₀ = x
            · rw [h0]
            · exact (hc_eq_iff w₀ x h0 i).1 hxw
          have hyi : xOf w₀ i = xOf y i := by
            by_cases h0 : w₀ = y
            · rw [h0]
            · exact (hc_eq_iff w₀ y h0 i).1 hyw
          exact (hc_eq_iff x y hxy i).2 (hxi.symm.trans hyi)
    · intro w
      by_cases hw : w = w₀
      · refine ⟨(⟨0, hrpos⟩, clq ⟨0, hrpos⟩),
          Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hw⟩
      · refine ⟨(c w₀ w, clq (c w₀ w)),
          Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr rfl⟩
  · intro S hScomp hScov
    let pick (p : Fin r × Finset W) : Option V :=
      if h : p.2.Nonempty then some (xOf (Classical.choose h) p.1) else none
    let C : Finset V := S.biUnion (fun p ↦ (pick p).toFinset)
    have hCcard : C.card ≤ S.card := by
      calc C.card ≤ ∑ p ∈ S, ((pick p).toFinset).card := Finset.card_biUnion_le
        _ ≤ ∑ _p ∈ S, 1 := Finset.sum_le_sum fun p _ ↦ by cases pick p <;> simp
        _ = S.card := by simp
    have hCisCover : IsCover H C := by
      intro e he
      let w : W := ⟨e, he⟩
      obtain ⟨p, hpS, hwp⟩ := hScov w
      have hne_p : p.2.Nonempty := ⟨w, hwp⟩
      let u : W := Classical.choose hne_p
      have hup : u ∈ p.2 := Classical.choose_spec hne_p
      have hclq : IsMonoClique c p.1 p.2 :=
        isMonoClique_of_inSameMonoComponent hcluster (hScomp p hpS)
      have hx_eq : xOf u p.1 = xOf w p.1 := by
        by_cases huw : u = w
        · rw [huw]
        · exact (hc_eq_iff u w huw p.1).1 (hclq u hup w hwp huw)
      refine ⟨xOf u p.1, ?_, ?_⟩
      · refine Finset.mem_biUnion.mpr ⟨p, hpS, ?_⟩
        simp only [pick, dite_eq_left hne_p, Option.toFinset_some, Finset.mem_singleton]
        rfl
      · rw [hx_eq]
        exact (hxOf_mem w p.1).1
    have hcov_le : coverNumber H ≤ C.card := hCisCover.coverNumber_le
    rw [hcovNum] at hcov_le
    exact hcov_le.trans hCcard

/-- Reverse duality: for `r > 0`, any cluster `r`-edge-colored complete graph with clique-cover
number `r` canonically defines a finite linear intersecting `r`-partite `r`-uniform hypergraph
(whose parts are the maximal monochromatic cliques of each color) with `ν = 1` and `τ = r`. -/
theorem linearExplicitFailureAt_of_clusterCliqueCoverFailureAt {r : ℕ} (hrpos : 0 < r)
    (hfail : ClusterCliqueCoverFailureAt r) : LinearExplicitFailureAt r := by
  classical
  rcases hfail with ⟨W, finW, decW, hWne, c, hcluster, _hup, hlow⟩
  let _ : Fintype W := finW
  let _ : DecidableEq W := decW
  let comp (i : Fin r) (w : W) : Finset W := Finset.univ.filter (fun u ↦ u = w ∨ c w u = i)
  have hcomp_self (i : Fin r) (w : W) : w ∈ comp i w :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ w, Or.inl rfl⟩
  have hcomp_clq (i : Fin r) (w : W) : IsMonoClique c i (comp i w) := by
    intro x hx y hy hxy
    rcases (Finset.mem_filter.mp hx).2 with hxw | hwx
    · subst hxw
      rcases (Finset.mem_filter.mp hy).2 with hyw | hwy
      · exact (hxy hyw.symm).elim
      · exact hwy
    · rcases (Finset.mem_filter.mp hy).2 with hyw | hwy
      · subst hyw
        exact (hcluster.1 x y hxy).trans hwx
      · by_cases hxw_eq : x = w
        · subst hxw_eq; exact hwy
        · by_cases hyw_eq : y = w
          · subst hyw_eq; exact (hcluster.1 x y hxy).trans hwx
          · have hcxw : c x w = i := (hcluster.1 x w hxw_eq).trans hwx
            exact (hcluster.2 x w y hxw_eq (Ne.symm hyw_eq) hxy (hcxw.trans hwy.symm)).trans hcxw
  have hcomp_eq_iff (i : Fin r) (w₁ w₂ : W) :
      comp i w₁ = comp i w₂ ↔ w₁ = w₂ ∨ c w₁ w₂ = i := by
    constructor
    · intro h
      have hm : w₂ ∈ comp i w₁ := h ▸ hcomp_self i w₂
      rcases (Finset.mem_filter.mp hm).2 with h21 | h12
      · exact Or.inl h21.symm
      · exact Or.inr h12
    · rintro (h12eq | h12)
      · rw [h12eq]
      · ext u
        simp only [comp, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro (hu1 | h1u)
          · subst hu1
            by_cases h12eq : u = w₂
            · exact Or.inl h12eq
            · exact Or.inr ((hcluster.1 w₂ u (Ne.symm h12eq)).trans h12)
          · by_cases hu2 : u = w₂
            · exact Or.inl hu2
            · by_cases h12eq : w₁ = w₂
              · subst h12eq; exact Or.inr h1u
              · by_cases hu1 : u = w₁
                · subst hu1; exact Or.inr ((hcluster.1 w₂ u (Ne.symm h12eq)).trans h12)
                · have h21 : c w₂ w₁ = i := (hcluster.1 w₂ w₁ (Ne.symm h12eq)).trans h12
                  exact Or.inr ((hcluster.2 w₂ w₁ u (Ne.symm h12eq) (Ne.symm hu1) (Ne.symm hu2)
                    (h21.trans h1u.symm)).trans h21)
        · rintro (hu2 | h2u)
          · subst hu2
            exact Or.inr h12
          · by_cases hu1 : u = w₁
            · exact Or.inl hu1
            · by_cases h12eq : w₁ = w₂
              · subst h12eq; exact Or.inr h2u
              · by_cases hu2 : u = w₂
                · subst hu2; exact Or.inr h12
                · exact Or.inr ((hcluster.2 w₁ w₂ u h12eq (Ne.symm hu2) (Ne.symm hu1)
                    (h12.trans h2u.symm)).trans h12)
  let V := {p : Fin r × Finset W // ∃ w : W, p.2 = comp p.1 w}
  let mkV (i : Fin r) (w : W) : V := ⟨(i, comp i w), ⟨w, rfl⟩⟩
  let edge (w : W) : Finset V := Finset.univ.image (fun i : Fin r ↦ mkV i w)
  let H : Hypergraph V := Finset.univ.image edge
  have hne : H.Nonempty := by
    obtain ⟨w₀⟩ := hWne
    exact ⟨edge w₀, Finset.mem_image_of_mem _ (Finset.mem_univ w₀)⟩
  have hpart : RPartiteUniform r H := by
    refine ⟨fun v ↦ v.1.1, ?_⟩
    intro e he i
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp he
    refine ⟨mkV i w, ⟨Finset.mem_image_of_mem _ (Finset.mem_univ i), rfl⟩, ?_⟩
    rintro v ⟨hv, hvi⟩
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
    have hji : j = i := hvi
    subst j
    rfl
  have hLI : LinearIntersecting H := by
    intro e he f hf hef
    obtain ⟨w₁, _, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨w₂, _, rfl⟩ := Finset.mem_image.mp hf
    have hw : w₁ ≠ w₂ := fun h ↦ hef (by rw [h])
    refine Finset.card_eq_one.mpr ⟨mkV (c w₁ w₂) w₁, ?_⟩
    ext v
    simp only [Finset.mem_inter, Finset.mem_singleton]
    constructor
    · rintro ⟨hv1, hv2⟩
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv1
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hv2
      have hij : j = i := congrArg (fun x : V ↦ x.1.1) hj
      subst j
      have hce : comp i w₂ = comp i w₁ := congrArg (fun x : V ↦ x.1.2) hj
      have hci : c w₁ w₂ = i := ((hcomp_eq_iff i w₁ w₂).1 hce.symm).resolve_left hw
      subst hci
      rfl
    · rintro rfl
      refine ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
      have heqV : mkV (c w₁ w₂) w₁ = mkV (c w₁ w₂) w₂ :=
        Subtype.ext (congrArg (Prod.mk (c w₁ w₂))
          ((hcomp_eq_iff (c w₁ w₂) w₁ w₂).2 (Or.inr rfl)))
      rw [heqV]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hI : Intersecting H := ((linearIntersecting_iff H).1 hLI).1
  have hsmall : ∀ C : Finset V, C.card ≤ r - 1 → ¬ IsCover H C := by
    intro C hCcard hC
    let S : Finset (Fin r × Finset W) := C.image Subtype.val
    have hScomp : ∀ p ∈ S, InSameMonoComponent c p.1 p.2 := by
      intro p hp
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨w, hw⟩ := v.2
      rw [hw]
      exact inSameMonoComponent_of_isMonoClique (hcomp_clq v.1.1 w)
    have hScov : ∀ w : W, ∃ p ∈ S, w ∈ p.2 := by
      intro w
      obtain ⟨v, hvC, hve⟩ := hC (edge w) (Finset.mem_image_of_mem _ (Finset.mem_univ w))
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hve
      exact ⟨(i, comp i w), Finset.mem_image_of_mem _ hvC, hcomp_self i w⟩
    have hrle : r ≤ S.card := hlow S hScomp hScov
    have hSle : S.card ≤ C.card := Finset.card_image_le
    omega
  have hmatch : matchingNumber H = 1 := matchingNumber_eq_one_of_nonempty_intersecting hne hI
  have hcov : coverNumber H = r :=
    coverNumber_eq_rank_of_no_small_cover hrpos hpart.uniform hne hI hsmall
  have hfinV : Fintype V := Subtype.fintype _
  refine ⟨V, hfinV, inferInstance, H, hrpos, hne, hpart, hpart.uniform, hLI, hI,
    (hpart.nonemptyEdges hrpos).exists_cover, hmatch, hcov, ?_⟩
  rw [hmatch, hcov, Nat.mul_one]
  exact Nat.sub_lt hrpos (by decide)

/-- Exact two-way duality: for every positive integer `r`, a linear intersecting `r`-partite
counterexample to Ryser's conjecture exists if and only if a `P₃`-free cluster `r`-edge-colored
complete graph with monochromatic clique-cover number `r` exists. -/
theorem linearExplicitFailureAt_iff_clusterCliqueCoverFailureAt {r : ℕ} (hrpos : 0 < r) :
    LinearExplicitFailureAt r ↔ ClusterCliqueCoverFailureAt r :=
  ⟨clusterCliqueCoverFailureAt_of_linearExplicitFailureAt,
   linearExplicitFailureAt_of_clusterCliqueCoverFailureAt hrpos⟩

end

end LinearRyser
