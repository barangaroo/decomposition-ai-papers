import TensorFit.RootAction
import TensorFit.Optimal

/-!
# Three-cycles of the true component indices

With three or more columns, for each pair of different indices there
is a permutation of order three moving the first index to the second.
Such actions extend through every finite tower of real radicals.
-/

noncomputable section
namespace TensorFit.Radical
open Matrix MvPolynomial Symmetry

variable {N I : Type} {K : Subfield ℝ} {w : Draw N I}

abbrev Pol (N I : Type) (K : Subfield ℝ) := MvPolynomial (Coord N I) K

def actionOn (K : Subfield ℝ) (π : Equiv.Perm I) : RatF N I K →+* RatF N I K :=
  IsFractionRing.lift
    (g := (algebraMap (Pol N I K) (RatF N I K)).comp
      (rename (perm (N := N) π)).toRingHom)
    ((IsFractionRing.injective (Pol N I K) (RatF N I K)).comp
      (rename_injective (R := K) _ (perm (N := N) π).injective))

lemma action_poly (π : Equiv.Perm I) (p : Pol N I K) :
    actionOn K π (algebraMap (Pol N I K) (RatF N I K) p) =
      algebraMap (Pol N I K) (RatF N I K) (rename (perm π) p) := by
  unfold actionOn
  rw [IsFractionRing.lift_algebraMap]
  rfl

lemma action_var (π : Equiv.Perm I) (i : Coord N I) :
    actionOn K π (variableAt K i) = variableAt K (perm π i) := by
  rw [variableAt, action_poly, rename_X]
  rfl

variable (hw : AlgebraicIndependent K w)

lemma evaluate (π τ : Equiv.Perm I) (p : RatF N I K) :
    atPerm hw τ (actionOn K π p) = atPerm hw (τ * π) p := by
  have he : (atPerm hw τ).toRingHom.comp (actionOn K π) = (atPerm hw (τ * π)).toRingHom := by
    apply IsFractionRing.ringHom_ext (A := Pol N I K)
    intro a
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      action_poly]
    simp only [atPerm, IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]
    simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, aeval_rename]
    rfl
  exact DFunLike.congr_fun he p

def cyclic (π : Equiv.Perm I) (hc : π ^ 3 = 1) : Action where
  F := RatF N I K
  val := (atPerm hw 1).toRingHom
  act := actionOn K π
  cube := by
    intro x
    have inj : Function.Injective (atPerm hw 1) := (atPerm hw 1).injective
    apply inj
    rw [evaluate, evaluate, evaluate, one_mul, ← pow_two, ← pow_succ, hc]

variable [Fintype I] [DecidableEq I]

lemma fixed_base (π : Equiv.Perm I) (hc : π ^ 3 = 1) :
    generated K (Start.tensor w) ≤ (cyclic hw π hc).fixed := by
  intro x hx
  obtain ⟨p, hp⟩ := fixed hw hx
  refine ⟨p, hp 1, ?_⟩
  apply (atPerm hw 1).injective
  change atPerm hw 1 (actionOn K π p) = atPerm hw 1 p
  rw [evaluate, hp, hp]

lemma move (hr : 3 ≤ Fintype.card I) (i j : I) :
    ∃ π : Equiv.Perm I, π ^ 3 = 1 ∧ π i = j := by
  by_cases e : i = j
  · exact ⟨1, one_pow _, e⟩
  have h : 1 < (Finset.univ.erase i).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    omega
  obtain ⟨k, hk, ne⟩ := Finset.exists_mem_ne h j
  have nz := (Finset.mem_erase.mp hk).1
  let π := Equiv.swap i k * Equiv.swap i j
  have hπ : π.IsThreeCycle := Equiv.Perm.isThreeCycle_swap_mul_swap_same nz.symm e ne
  refine ⟨π, hπ.orderOf ▸ pow_orderOf_eq_one π, ?_⟩
  simp only [π, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
  exact Equiv.swap_apply_of_ne_of_ne (Ne.symm e) ne.symm

include hw in
/-- A radical covector cannot annihilate just one hidden column. -/
lemma transfer (hr : 3 ≤ Fintype.card I) (idx : I → N) (z : I → ℝ)
    (hz : ∀ i, z i ∈ closure (generated K (Start.tensor w))) (i j : I)
    (hi : ∑ l, z l * w (0, idx l, i) = 0) : ∑ l, z l * w (0, idx l, j) = 0 := by
  obtain ⟨π, hc, hij⟩ := move hr i j
  obtain ⟨F, chain, hF⟩ := finite hz
  obtain ⟨B, ⟨f, hval, hact⟩, hfix⟩ := (cyclic hw π hc).tower (fixed_base hw π hc) chain
  have rep (l : I) : ∃ b, B.val b = z l ∧ B.act b = b := hfix (hF l)
  choose b hb hσ using rep
  let v (l u : I) := f (variableAt K (0, idx l, u))
  have e (l u : I) : B.val (v l u) = w (0, idx l, u) :=
    (hval _).trans (var_eval hw 1 _ _ _)
  have a (l : I) : B.act (v l i) = v l j := by
    refine (hact (variableAt K (0, idx l, i))).trans (congrArg f ?_)
    exact (action_var π (0, idx l, i)).trans
      (congrArg (fun t ↦ variableAt K (0, idx l, t)) hij)
  have he : ∑ l, b l * v l i = 0 := by
    apply B.val.injective
    simpa only [map_sum, map_mul, hb, e, map_zero] using hi
  have hj := congrArg B.act he
  simp only [map_sum, map_mul, hσ, a, map_zero] at hj
  simpa only [map_sum, map_mul, hb, e, map_zero] using congrArg B.val hj

end TensorFit.Radical
