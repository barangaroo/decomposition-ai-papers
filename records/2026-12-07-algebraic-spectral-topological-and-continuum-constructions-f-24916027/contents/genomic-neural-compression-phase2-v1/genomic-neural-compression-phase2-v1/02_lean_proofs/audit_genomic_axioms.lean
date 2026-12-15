import Lean
import GenomicSep

open Lean

def targetTheorems : List Name := [
  ``GenomicSep.sumBoolVec_parity_dot,
  ``GenomicSep.quadratic_phase_orthogonal,
  ``GenomicSep.bipartition_unfolding_orthogonal,
  ``GenomicSep.rectangular_quadPhase_row_orthogonal,
  ``GenomicSep.CommField.cauchy_injective_all_K,
  ``GenomicSep.trace_lift_nondegenerate,
  ``GenomicSep.gf4_cauchy2_injective,
  ``GenomicSep.gf8_cauchy3_injective,
  ``GenomicSep.bessel_inequality_rat,
  ``GenomicSep.orthogonal_kernel_frob_lower_bound,
  ``GenomicSep.sparse_entrywise_frob_lower_bound,
  ``GenomicSep.rect_row_orthogonal_kernel_frob_lower_bound,
  ``GenomicSep.cauchyTraceBinMat_hasFullF2RowRank,
  ``GenomicSep.cauchy_trace_rect_orthogonal,
  ``GenomicSep.rank_r_frob_lower_bound,
  ``GenomicSep.cauchy_trace_rank_r_frob_lower_bound,
  ``GenomicSep.gf4_N16_balanced_rank_r_lower_bound,
  ``GenomicSep.gf8_N512_balanced_rank_r_lower_bound,
  ``GenomicSep.gf8_N4096_unbalanced_K2_rank_r_lower_bound
]

def allowedAxioms : List Name := [
  ``propext,
  ``Classical.choice,
  ``Quot.sound
]

def forbiddenConsts : List Name := [
  ``sorryAx,
  `Lean.ofReduceBool,
  `Lean.trustCompiler
]

partial def collectTransitiveConsts (env : Environment) (root : Name) : IO (NameSet × List Name) := do
  let mut visited : NameSet := {}
  let mut axiomsFound : List Name := []
  let mut worklist : List Name := [root]
  while !worklist.isEmpty do
    match worklist with
    | [] => break
    | n :: rest =>
      worklist := rest
      if visited.contains n then
        continue
      visited := visited.insert n
      match env.find? n with
      | none => throw <| IO.userError s!"Missing constant in environment: {n}"
      | some cinfo =>
        if cinfo matches ConstantInfo.axiomInfo _ then
          if !axiomsFound.contains n then
            axiomsFound := axiomsFound ++ [n]
        let mut refs : NameSet := cinfo.type.getUsedConstantsAsSet
        if let some v := cinfo.value? (allowOpaque := true) then
          refs := refs.union v.getUsedConstantsAsSet
        for r in refs.toList do
          if !visited.contains r then
            worklist := r :: worklist
  return (visited, axiomsFound)

unsafe def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `GenomicSep }] {} 0
  IO.println "=== GenomicSep Core-Lean 4 Recursive Trust & Axiom Audit ==="
  for thm in targetTheorems do
    let (visited, axs) ← collectTransitiveConsts env thm
    for bad in forbiddenConsts do
      if visited.contains bad then
        throw <| IO.userError s!"FORBIDDEN constant {bad} reachable from {thm}"
    for ax in axs do
      if !allowedAxioms.contains ax then
        throw <| IO.userError s!"Disallowed axiom {ax} used by {thm}"
    IO.println s!"  [PASS] {thm} | transitive_consts={visited.size} | axioms={axs}"
  IO.println s!"All {targetTheorems.length}/{targetTheorems.length} theorems verified: 0 sorryAx, 0 ofReduceBool, 0 trustCompiler."
