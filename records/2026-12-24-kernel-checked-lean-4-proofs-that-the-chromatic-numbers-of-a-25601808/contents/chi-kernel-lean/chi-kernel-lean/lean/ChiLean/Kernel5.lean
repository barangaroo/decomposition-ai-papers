import ChiLean.KernelCert
import ChiLean.Kernel5Check

namespace ChiLean

theorem chi_R5_le_124_kernel :
    ∃ f : EuclideanSpace ℝ (Fin 5) → Fin 124, ∀ p q, dist p q = 1 → f p ≠ f q :=
  fin_coloring_of_kernel_parts kernel5Cert 124
    kernel5_header_ok kernel5_verts_ok kernel5_halfspaces_ok kernel5_sublattice_ok

theorem unitDistGraph5_colorable_kernel : (unitDistGraph 5).Colorable 124 := by
  obtain ⟨f, hf⟩ := chi_R5_le_124_kernel
  exact colorable_of_fin_coloring f hf

theorem chromaticNumber_R5_le_124_kernel :
    (unitDistGraph 5).chromaticNumber ≤ 124 :=
  unitDistGraph5_colorable_kernel.chromaticNumber_le

#print axioms chi_R5_le_124_kernel
#print axioms chromaticNumber_R5_le_124_kernel

end ChiLean
