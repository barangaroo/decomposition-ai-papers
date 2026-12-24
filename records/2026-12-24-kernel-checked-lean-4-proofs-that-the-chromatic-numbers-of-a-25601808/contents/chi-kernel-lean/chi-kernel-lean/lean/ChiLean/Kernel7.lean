import ChiLean.KernelCert
import ChiLean.Kernel7Check

namespace ChiLean

theorem chi_R7_le_832_kernel :
    ∃ f : EuclideanSpace ℝ (Fin 7) → Fin 832, ∀ p q, dist p q = 1 → f p ≠ f q :=
  fin_coloring_of_kernel_parts kernel7Cert 832
    kernel7_header_ok kernel7_verts_ok kernel7_halfspaces_ok kernel7_sublattice_ok

theorem unitDistGraph7_colorable_kernel : (unitDistGraph 7).Colorable 832 := by
  obtain ⟨f, hf⟩ := chi_R7_le_832_kernel
  exact colorable_of_fin_coloring f hf

theorem chromaticNumber_R7_le_832_kernel :
    (unitDistGraph 7).chromaticNumber ≤ 832 :=
  unitDistGraph7_colorable_kernel.chromaticNumber_le

#print axioms chi_R7_le_832_kernel
#print axioms chromaticNumber_R7_le_832_kernel

end ChiLean
