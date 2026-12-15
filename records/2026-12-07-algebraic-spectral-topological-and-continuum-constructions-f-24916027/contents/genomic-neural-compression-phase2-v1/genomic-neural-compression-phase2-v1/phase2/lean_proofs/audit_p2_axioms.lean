import Lean
import P2Laws

open Lean

/-- Independent axiom & transitive-constant auditor for Phase 2 Core-Lean 4 proofs.
    Fails (exit 1) if any theorem uses `sorryAx`, `Lean.ofReduceBool`, or `Lean.trustCompiler`. -/
def targetTheorems : List Name := [
  `P2Laws.toeplitz_rowStochastic_periodic,
  `P2Laws.toeplitz_reversal_odd_exact,
  `P2Laws.toeplitz_reversal_even_upper_bound,
  `P2Laws.CommDomain.k3_nonshift_perm_impossible,
  `P2Laws.CommDomain.k3_automorphism_impossible,
  `P2Laws.CommDomain.k3_std_reversal_impossible,
  `P2Laws.CommDomain.k3_walsh_nonshift_impossible,
  `P2Laws.CommDomain.sl2_three_shear_diagonal_impossible,
  `P2Laws.CommDomain.sl2_four_shear_diagonal_exact,
  `P2Laws.relu_binary_mul_exact,
  `P2Laws.relu_ternary_mul_exact,
  `P2Laws.relu_parity_exact_all_n,
  `P2Laws.relu_majority_exact_all_n,
  `P2Laws.symmetric_mul_accuracy_ceiling,
  `P2Laws.abelian_hom_kills_commutator,
  `P2Laws.mat3_reluMlpMul_eq_mul,
  `P2Laws.s4_commPairs_eq_120,
  `P2Laws.s4_symmetric_ceiling_348,
  `P2Laws.s4_cube_rep_faithful_and_margin2,
  `P2Laws.s4_relu_mlp_576_exact_margin2,
  -- Cross-stream unification laws (#126):
  `P2Laws.hodge_dirac_is_skew,
  `P2Laws.skew_quad_form_zero,
  `P2Laws.cayley_dirac_gram_eq,
  `P2Laws.cayley_dirac_norm_conserved,
  `P2Laws.cayley_dirac_iterated_norm_conserved,
  `P2Laws.rope_2x2_commutant_iff,
  `P2Laws.rope_offdiag_block_zero,
  `P2Laws.rope_2h_sheaf_endomorphism_iff_Ah,
  `P2Laws.pc_hessian_trace_eq,
  `P2Laws.pc_hessian_spectral_sandwich,
  `P2Laws.pc_hessian_optimal_iff_tight_frame,
  `P2Laws.gershgorin_deviation_bound,
  `P2Laws.gershgorin_quad_sandwich,
  `P2Laws.gershgorin_gram_frame_sandwich,
  `P2Laws.gershgorin_full_rank,
  -- Stream 2 2-Unitary Cauchy-Trace & Nyquist-pi Parity Obstruction laws (#137):
  `P2Laws.Char2Field.sym2x2_char2_det_eq_sq,
  `P2Laws.Char2Field.sym2x2_char2_injective_iff,
  `P2Laws.Char2Field.char2_quad6_det_sum_zero,
  `P2Laws.Char2Field.cauchyW2m_three_bipartitions_iff,
  `P2Laws.quad_phase_f2_2unitary_impossible,
  `P2Laws.cauchyW2m_f2_impossible,
  `P2Laws.cauchyW2m_binMats_fullF2Rank,
  `P2Laws.cauchyW2m_exact_2unitary,
  `P2Laws.gf4_cauchyW2m_exact_2unitary,
  `P2Laws.gf8_cauchyW2m_exact_2unitary,
  `P2Laws.nyquist_pi_rotPowZ_exact,
  `P2Laws.nyquist_pi_kv_inner_product,
  `P2Laws.nyquist_pi_even_odd_margin,
  `P2Laws.so2_order2_iff_nyquist_pi,
  `P2Laws.non_nyquist_lag1_strict_deficit,
  `P2Laws.nyquist_pi_commutant_is_all_M2,
  `P2Laws.nyquist_channel_overcomes_decay,
  `P2Laws.collision_ceiling_geom_identity,
  `P2Laws.collision_ceiling_strictly_lt_one,
  `P2Laws.collision_ceiling_strictly_decreasing
]

def collectTransitive (env : Environment) (root : Name) : NameSet × List Name :=
  let rec go (fuel : Nat) (queue : List Name) (visited : NameSet) (axioms : List Name) :
      NameSet × List Name :=
    match fuel, queue with
    | 0, _ => (visited, axioms)
    | _, [] => (visited, axioms)
    | fuel + 1, n :: rest =>
      if visited.contains n then
        go fuel rest visited axioms
      else
        let visited := visited.insert n
        match env.find? n with
        | none => go fuel rest visited axioms
        | some info =>
          match info with
          | ConstantInfo.axiomInfo _ =>
            go fuel rest visited (n :: axioms)
          | _ =>
            let used := info.getUsedConstantsAsSet.toList
            go fuel (used ++ rest) visited axioms
  go 100000 [root] {} []

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `P2Laws }] {}
  let forbidden : List Name := [`sorryAx, `Lean.ofReduceBool, `Lean.trustCompiler]
  let mut passed := 0
  let mut failed := 0
  for thm in targetTheorems do
    match env.find? thm with
    | none =>
      IO.println s!"  [FAIL] {thm} NOT FOUND in environment!"
      failed := failed + 1
    | some _ =>
      let (visited, axs) := collectTransitive env thm
      let bad := axs.filter (fun a => forbidden.contains a)
      if bad.isEmpty then
        IO.println s!"  [PASS] {thm} | transitive_consts={visited.size} | axioms={axs}"
        passed := passed + 1
      else
        IO.println s!"  [FAIL] {thm} uses FORBIDDEN axioms: {bad}"
        failed := failed + 1
  if failed > 0 then
    IO.println s!"FAILED: {failed} theorem(s) failed axiom audit."
    IO.Process.exit 1
  else
    IO.println s!"All {passed}/{targetTheorems.length} Phase 2 theorems verified: 0 sorryAx, 0 ofReduceBool, 0 trustCompiler."
