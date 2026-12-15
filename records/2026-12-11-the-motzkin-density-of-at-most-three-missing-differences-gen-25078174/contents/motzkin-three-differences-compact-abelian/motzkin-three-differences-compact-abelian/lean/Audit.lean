import Basic
import BalancedSigns
import GridPotential
import TorsionSteppedTorus
import TorsionCylinder
import RankOneAndMain

/-! ### Axiom & Declaration Audit for CompactAbelianHaralambis

Every headline theorem below must depend ONLY on Lean's three standard axioms:
`[propext, Classical.choice, Quot.sound]` (zero `sorryAx`, zero `Lean.ofReduceBool`). -/

#print axioms CompactAbelianHaralambis.sharpness_ZMod8
#print axioms CompactAbelianHaralambis.exists_balanced_signs
#print axioms CompactAbelianHaralambis.finite_two_generator_eq_kappa
#print axioms CompactAbelianHaralambis.steppedTorus_local_bound
#print axioms CompactAbelianHaralambis.steppedTorus_window_bound
#print axioms CompactAbelianHaralambis.cyl3b_local_bound
#print axioms CompactAbelianHaralambis.cyl3b_window_bound
#print axioms CompactAbelianHaralambis.subcase3c_window_bound
#print axioms CompactAbelianHaralambis.torsion_kappa_attained_rational
#print axioms CompactAbelianHaralambis.torsion_exists_optimal_periodic
#print axioms CompactAbelianHaralambis.torsion_haralambis_window_bound
#print axioms CompactAbelianHaralambis.torsion_haralambis_folner_main
#print axioms CompactAbelianHaralambis.rank_zero_three_diff
#print axioms CompactAbelianHaralambis.rank_one_three_diff
#print axioms CompactAbelianHaralambis.example_Z_ZMod5
