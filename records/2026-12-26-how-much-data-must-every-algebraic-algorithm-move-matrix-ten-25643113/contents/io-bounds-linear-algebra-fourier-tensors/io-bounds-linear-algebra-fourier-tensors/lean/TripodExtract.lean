import OAI.LinearAlgebra.MatrixExponent.FieldFormula
import OAI.LinearAlgebra.MatrixExponent.Valued.Shared
import OAI.LinearAlgebra.MatrixExponent.Prices.Motion.Tripod
import OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification.Geometry.Ray

/-!
# Unconditional extraction of the homogeneous tripod atlas

The upstream proof of `Valued.contact_of_not_shared` uses its contradiction hypothesis only
through `t.contact` for a witness `t : Leaves F E Y`. Read classically, that proof shows a
`Leaves` witness exists whenever shared pricing fails. Shared pricing fails over the
algebraic closure of every prime field (inline in `contact_of_network_estimates`, with the
inputs that `FieldFormula` supplies). Applying `Leaves.tripod` gives the atlas.
-/

open OAI.LinearAlgebra.MatrixExponent

namespace TripodExtract

/-- Shared pricing fails over `AlgebraicClosure (ZMod p)`; this is the inline step of
`contact_of_network_estimates`, instantiated with the inputs used in `FieldFormula`. -/
theorem not_shared (p : ℕ) [Fact p.Prime] :
    ¬ Prices.SharedPrice (AlgebraicClosure (ZMod p)) := by
  intro sync
  obtain ⟨q, hq, hq', sort⟩ := Routing.sorting_of_shared_price sync
  have shrink := compresses_of_stages hq hq' sort ((Rounds.installable (ZMod p) sync).reduction)
  exact incompatible (seed _) (Tagged.manyList_of_tag (BatchDescent.hard (ZMod p))) shrink.lists

/-- Classical reading of `Valued.contact_of_not_shared`: failure of shared pricing yields a
`Leaves` witness. -/
theorem exists_leaves (F : Type) [Field F] [Infinite F] [Countable F]
    (h : ¬ Prices.SharedPrice F) :
    ∃ (E : Type) (_ : Field E) (_ : Uncountable E) (Y : Type) (_ : PseudoMetricSpace Y),
      Nonempty (Prices.Motion.K0.Leaves F E Y) := by
  by_contra bad
  apply h
  obtain ⟨E, _, _, _, he⟩ := Valued.uncountable_extension F
  refine Valued.sharedPrice_of_disk he fun S _ _ _ f hf hs =>
    Valued.diskSync_of_collapse he f hf hs ?_
  exact fun I _ H => H.gap_eq_zero (fun Y _ t => bad ⟨E, ‹_›, ‹_›, Y, ‹_›, ⟨t⟩⟩)

instance countable_closure (p : ℕ) [Fact p.Prime] : Countable (AlgebraicClosure (ZMod p)) :=
  Cardinal.mk_le_aleph0_iff.mp
    ((Algebra.IsAlgebraic.cardinalMk_le_max (ZMod p) (AlgebraicClosure (ZMod p))).trans
      (max_le Cardinal.mk_le_aleph0 le_rfl))

/-- Unconditional homogeneous tripod atlas with contact over the algebraic closure of every
prime field. -/
theorem exists_tripod (p : ℕ) [Fact p.Prime] :
    ∃ A : Prices.Atlas (AlgebraicClosure (ZMod p)) Rectangle.Twig,
      Rectangle.Twig.Homogeneous A ∧ Rectangle.Face.limit (Rectangle.Twig.label A) 1 1 = 0 := by
  obtain ⟨E, _, _, Y, _, ⟨M⟩⟩ := exists_leaves (AlgebraicClosure (ZMod p)) (not_shared p)
  exact M.tripod

end TripodExtract


section
/-! Copy of the private upstream `Rectangle.StarTripod.face_zero`
(openai/math@25d68c07, `MatrixExponent/Rectangle/Face/Contact.lean:743-781`, Apache-2.0),
renamed `face_zero'` so that it can be used outside its file. Proof text unchanged. -/
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle
open Minimum Face Set Filter
open scoped Topology
variable {F : Type} [Field F] {D : Vec → ℝ}
theorem StarTripod.face_zero' (h : StarTripod F D)
    (hc : Uniform (defect D)) (hz : limit D 1 1 = 0) :
    ∃ v, Positive v ∧ defect D v = 0 := by
  have hl (y : ℝ) (hy : 0 < y) : Tendsto (fun r => defect D ![r, y, 1]) (𝓝[>] 0) (𝓝 0) := by
    have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
    have he := vanishes (regular h) (comparison h hc) (positive zero_lt_one hhalf hhalf)
      (by norm_num [lifted, Matrix.cons_val_two, hz]) (positive hy hhalf hhalf)
    norm_num [lifted, Matrix.cons_val_two] at he
    have hh := tends h hy zero_lt_one
    rwa [he] at hh
  have h₀ (r t : ℝ) : ray (defect D) ![r, 1, 1] 0 t = defect D ![r + t, 1, 1] := by
    unfold ray
    congr 1
    ext i; fin_cases i <;> simp [move]
  have h₁ (r t : ℝ) : ray (defect D) ![r, 1, 1] 1 t = defect D ![r, 1 + t, 1] := by
    unfold ray
    congr 1
    ext i; fin_cases i <;> simp [move]
  obtain ⟨E, _, he⟩ := hc _ (positive zero_lt_one zero_lt_one zero_lt_one)
  apply Minimum.face_zero h.toTripod.regular (E := E) (by norm_num : (0 : ℝ) ≤ 2) hl
  · intro r hr t ht
    have hh := (h.step (positive hr.1 zero_lt_one zero_lt_one) 0 le_rfl ht).1
    rw [ray_zero, h₀, Fin.sum_univ_three] at hh
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, sub_zero] at hh
    have hd : t / (r + 1 + 1) ^ 2 ≤ t := div_le_self ht (by nlinarith [hr.1])
    linarith
  · intro r hr t ht
    have hh := (h.step (positive hr.1 zero_lt_one zero_lt_one) 1 le_rfl ht).2
    rw [ray_zero, h₁] at hh
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, sub_zero, one_pow, div_one] at hh
    linarith
  · intro r hr t ht
    rw [← h₁]
    exact h.tail (positive hr.1 zero_lt_one zero_lt_one) 1 ht
  · intro r hr
    refine he _ (positive hr.1 zero_lt_one zero_lt_one) ?_ le_rfl le_rfl 0 1
    intro i
    fin_cases i <;> simp; linarith [hr.2]

end OAI.LinearAlgebra.MatrixExponent.Rectangle
end

namespace TripodExtract
open OAI.LinearAlgebra.MatrixExponent Rectangle

/-- On a homogeneous tripod atlas with contact, the shared-label price at every positive arm
triple equals `dStar`: `label A a = a0 + a1 + a2 - (a0⁻¹ + a1⁻¹ + a2⁻¹)⁻¹`. -/
theorem label_eq_dStar {F : Type} [Field F] [Infinite F] {A : Prices.Atlas F Twig}
    (h : Twig.Homogeneous A) (hz : Face.limit (Twig.label A) 1 1 = 0)
    (a : Minimum.Vec) (ha : Minimum.Positive a) :
    Twig.label A a = dStar (a 0) (a 1) (a 2) := by
  obtain ⟨v, hv, h0⟩ := h.star.face_zero' h.uniform hz
  have hai : Minimum.Positive a⁻¹ := fun i => inv_pos.mpr (ha i)
  have hh := Minimum.vanishes h.star.toTripod.regular h.uniform.interior hv h0 hai
  rw [defect_inv _ ha, sub_eq_zero] at hh
  exact hh

/-- Transport from the origin: for every raw three-leg tensor `T`, its price at the tips of
arms `a` is at most `sum_i a_i log2 (dim leg i)`. -/
theorem price_le_transport {F : Type} [Field F] (A : Prices.Atlas F Twig)
    (a : Minimum.Vec) (ha : Minimum.Positive a) (T : Spectral.Raw F (Fin 3)) :
    A.price (Twig.mark a) (Spectral.Tensor.ofRaw T) ≤
      ∑ i, a i * (Real.log (Fintype.card (T.leg i)) / Real.log 2) := by
  have hm := A.move_cost T (Twig.mark a) (fun _ => Twig.origin)
  have h0 : A.price (fun _ : Fin 3 => Twig.origin) (Spectral.Tensor.ofRaw T) = 0 :=
    A.collapsed _ (fun _ _ => dist_self _) _
  have hd (i : Fin 3) : dist (Twig.mark a i) Twig.origin = a i := by
    rw [dist_comm, Twig.origin_dist]
    simp [Twig.mark, Twig.radius, (ha i).le]
  simp only [h0, sub_zero, hd] at hm
  exact (le_abs_self _).trans hm

end TripodExtract

#print axioms TripodExtract.exists_tripod
#print axioms TripodExtract.label_eq_dStar
#print axioms TripodExtract.price_le_transport

namespace TripodExtract
open OAI.LinearAlgebra.MatrixExponent Rectangle

/-- Combined unconditional statement over every `AlgebraicClosure (ZMod p)`: one atlas on the
tripod whose shared-label price is `dStar` at every positive arm triple and which transports
every three-leg tensor from the origin. -/
theorem sharp_tripod (p : ℕ) [Fact p.Prime] :
    ∃ A : Prices.Atlas (AlgebraicClosure (ZMod p)) Twig,
      Twig.Homogeneous A ∧
      (∀ a : Minimum.Vec, Minimum.Positive a → Twig.label A a = dStar (a 0) (a 1) (a 2)) ∧
      (∀ a : Minimum.Vec, Minimum.Positive a → ∀ T : Spectral.Raw (AlgebraicClosure (ZMod p)) (Fin 3),
        A.price (Twig.mark a) (Spectral.Tensor.ofRaw T) ≤
          ∑ i, a i * (Real.log (Fintype.card (T.leg i)) / Real.log 2)) := by
  obtain ⟨A, h, hz⟩ := exists_tripod p
  exact ⟨A, h, fun a ha => label_eq_dStar h hz a ha, fun a ha T => price_le_transport A a ha T⟩

end TripodExtract

#print axioms TripodExtract.sharp_tripod
