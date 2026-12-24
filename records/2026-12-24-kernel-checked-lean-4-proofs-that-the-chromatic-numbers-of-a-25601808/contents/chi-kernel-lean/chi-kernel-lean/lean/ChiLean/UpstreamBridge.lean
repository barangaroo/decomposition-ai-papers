import ChiLean.Kernel5
import ChiLean.Kernel6
import ChiLean.Kernel7

/-!
# Bridge to `google-deepmind/formal-conjectures`

The graph below is copied verbatim from `FormalConjectures/ErdosProblems/704.lean`
(`Erdos704.unitDistanceGraph`; the definition is the same at upstream commits `d0fda09`, 2026-11-29,
and `5f2098d5`, 2026-12-23). The three theorems are our own statements, stated for this verbatim
copy of the upstream definition; the upstream file has no statement for a fixed dimension. They
are proved from the kernel-checked colourings (`decide +kernel`, no `native_decide`).
-/

namespace ChiLean.Upstream

/-- Verbatim copy of `Erdos704.unitDistanceGraph`. -/
def unitDistanceGraph (n : ℕ) : SimpleGraph (EuclideanSpace ℝ (Fin n)) where
  Adj x y := dist x y = 1
  symm.symm x y := by simp [dist_comm]

theorem colorable_of_coloring {n k : ℕ} (f : EuclideanSpace ℝ (Fin n) → Fin k)
    (hf : ∀ p q, dist p q = 1 → f p ≠ f q) : (unitDistanceGraph n).Colorable k :=
  ⟨SimpleGraph.Coloring.mk f (fun {p q} h => hf p q h)⟩

theorem dim_five_upper : (unitDistanceGraph 5).Colorable 124 :=
  let ⟨f, hf⟩ := ChiLean.chi_R5_le_124_kernel; colorable_of_coloring f hf

theorem dim_six_upper : (unitDistanceGraph 6).Colorable 320 :=
  let ⟨f, hf⟩ := ChiLean.chi_R6_le_320_kernel; colorable_of_coloring f hf

theorem dim_seven_upper : (unitDistanceGraph 7).Colorable 832 :=
  let ⟨f, hf⟩ := ChiLean.chi_R7_le_832_kernel; colorable_of_coloring f hf

#print axioms dim_five_upper
#print axioms dim_six_upper
#print axioms dim_seven_upper

end ChiLean.Upstream
