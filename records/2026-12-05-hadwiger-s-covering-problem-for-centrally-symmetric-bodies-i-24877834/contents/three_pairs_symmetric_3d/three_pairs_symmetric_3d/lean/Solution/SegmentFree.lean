import Solution.Spherical
import Solution.SegmentFree.MeasureOne

open Set Metric MeasureTheory
open scoped ENNReal

namespace Hadwiger3D

noncomputable section

/-- Lemma 4.2 (Borel measure-zero cover): A Lipschitz image on `S²` (with antipodes) is contained
    in a Borel subset of `S²` of `σSphere`-measure `0`. -/
theorem lipschitz_sphere_measurable_null_cover
    {a b L : ℝ} (hab : a < b) (hL : 0 ≤ L) {T : Set ℝ} (hT : T ⊆ Set.Icc a b)
    {F : ℝ → S2} (hLip : ∀ t₁ ∈ T, ∀ t₂ ∈ T, dist (F t₁).1 (F t₂).1 ≤ L * |t₁ - t₂|) :
    ∃ B : Set S2, MeasurableSet B ∧
      {u : S2 | ∃ t ∈ T, u = F t ∨ u.1 = -(F t).1} ⊆ B ∧ σSphere B = 0 :=
  lipschitz_sphere_measure_zero_of_cap
    (fun u₀ _ hδ0 hδ2 => (σSphere_cap_eq u₀ hδ0 hδ2).le) hab hL hT hLip

/-- Lemma 4.2: A Lipschitz image on `S²` (with antipodes) has `σSphere`-measure `0`. -/
theorem lipschitz_sphere_measure_zero
    {a b L : ℝ} (hab : a < b) (hL : 0 ≤ L) {T : Set ℝ} (hT : T ⊆ Set.Icc a b)
    {F : ℝ → S2} (hLip : ∀ t₁ ∈ T, ∀ t₂ ∈ T, dist (F t₁).1 (F t₂).1 ≤ L * |t₁ - t₂|) :
    σSphere {u : S2 | ∃ t ∈ T, u = F t ∨ u.1 = -(F t).1} = 0 :=
  lipschitz_sphere_outer_measure_zero_of_cap
    (fun u₀ _ hδ0 hδ2 => (σSphere_cap_eq u₀ hδ0 hδ2).le) hab hL hT hLip

/-- Lemma 4.3: For a convex body `K` with `0 ∈ interior K`, the union `flatFaceGreatCircles K` of
    great circles orthogonal to 2D exposed faces is measurable and has `σSphere`-measure `0`. -/
theorem flat_faces_countable_measure_zero
    {K : Set R3} (hK : IsConvexBody K) (h0 : (0 : R3) ∈ interior K) :
    MeasurableSet (flatFaceGreatCircles K) ∧ σSphere (flatFaceGreatCircles K) = 0 :=
  flat_faces_countable_measure_zero_of_gc (fun _ hn => σSphere_greatCircle_eq_zero hn) hK h0

/-- Theorem 4.4: For every convex body `K ⊂ ℝ³`, `segmentFreeSet K` is measurable and has
    `σSphere`-measure `1`. -/
theorem segmentFreeSet_measurable_and_measure_one
    {K : Set R3} (hK : IsConvexBody K) :
    MeasurableSet (segmentFreeSet K) ∧ σSphere (segmentFreeSet K) = 1 :=
  segmentFreeSet_measurable_and_measure_one_of_hyp
    (fun u₀ _ hδ0 hδ2 => (σSphere_cap_eq u₀ hδ0 hδ2).le)
    (fun _ hn => σSphere_greatCircle_eq_zero hn)
    (fun Q A => σSphere_preimage_sphereMap Q A)
    hK

end
end Hadwiger3D
