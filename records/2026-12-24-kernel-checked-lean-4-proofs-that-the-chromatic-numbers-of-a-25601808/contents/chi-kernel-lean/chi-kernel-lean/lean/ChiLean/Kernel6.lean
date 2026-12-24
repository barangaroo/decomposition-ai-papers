import ChiLean.KernelCert
import ChiLean.Kernel6Check

namespace ChiLean

theorem chi_R6_le_320_kernel :
    ∃ f : EuclideanSpace ℝ (Fin 6) → Fin 320, ∀ p q, dist p q = 1 → f p ≠ f q :=
  fin_coloring_of_kernel_parts kernel6Cert 320
    kernel6_header_ok kernel6_verts_ok kernel6_halfspaces_ok kernel6_sublattice_ok

theorem unitDistGraph6_colorable_kernel : (unitDistGraph 6).Colorable 320 := by
  obtain ⟨f, hf⟩ := chi_R6_le_320_kernel
  exact colorable_of_fin_coloring f hf

theorem chromaticNumber_R6_le_320_kernel :
    (unitDistGraph 6).chromaticNumber ≤ 320 :=
  unitDistGraph6_colorable_kernel.chromaticNumber_le

#print axioms chi_R6_le_320_kernel
#print axioms chromaticNumber_R6_le_320_kernel

end ChiLean
