/-
Programmatic Lean 4.34.1 recursive environment & axiom auditor for `X-76` (`EFX4Lean`).
Verifies that EVERY exported theorem depends ONLY on standard Lean axioms
`{propext, Classical.choice, Quot.sound}` (and `[]` on pure `decide +kernel` certificates)
with ZERO transitive references to `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`,
or `*.native_decide.*`.
-/
import Lean

open Lean

def scanTrustGraph (env : Environment) (root : Name) : IO (List Name × List Name) := do
  let mut visited : Std.HashSet Name := {}
  let mut axioms : Std.HashSet Name := {}
  let mut bannedDeps : Std.HashSet Name := {}
  let mut stack : Array Name := #[root]
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    if visited.contains n then
      continue
    visited := visited.insert n
    let s := n.toString
    if n == `sorryAx || n == `Lean.ofReduceBool || n == `Lean.trustCompiler ||
       (s.splitOn "native_decide").length > 1 then
      bannedDeps := bannedDeps.insert n
    match env.find? n with
    | none => pure ()
    | some (.axiomInfo _) =>
      axioms := axioms.insert n
    | some (.inductInfo v) =>
      for dep in v.type.getUsedConstantsAsSet do
        if !visited.contains dep then
          stack := stack.push dep
      for ctor in v.ctors do
        if !visited.contains ctor then
          stack := stack.push ctor
    | some ci =>
      for dep in ci.getUsedConstantsAsSet do
        if !visited.contains dep then
          stack := stack.push dep
  let axList := (axioms.toList.toArray.qsort (fun a b => a.toString < b.toString)).toList
  let banList := (bannedDeps.toList.toArray.qsort (fun a b => a.toString < b.toString)).toList
  return (axList, banList)

unsafe def main (_args : List String) : IO UInt32 := do
  searchPathRef.set (← addSearchPathFromEnv [])
  let env ← importModules #[{ module := `EFX4Lean }] {} 0

  let targets : List Name := [
    -- Basic.lean
    `EFX4Lean.efxPlus_strictly_weaker_than_efx0,
    `EFX4Lean.perturbedVal_pos,
    `EFX4Lean.perturbedVal_nondegenerate,
    `EFX4Lean.isEFX0_of_perturbed,
    `EFX4Lean.forall_exists_efx0_iff_forall_exists_efxPlus,
    `EFX4Lean.isEFX0_scaleRows_iff,
    -- Reductions.lean
    `EFX4Lean.exists_efx0_of_le_goods,
    `EFX4Lean.isEFX0_of_replaceZeroRows,
    `EFX4Lean.isEFX0_relabelAgents,
    `EFX4Lean.exists_efx0_m_le_n_plus_1,
    `EFX4Lean.four_distinct_favorites_efx0_m9,
    `EFX4Lean.four_distinct_favorites_efx0_le_9,
    -- FarkasKernel.lean
    `EFX4Lean.farkas_empty_sound,
    `EFX4Lean.allocWitness_sound,
    `EFX4Lean.checkConeProof_split_stitch,
    `EFX4Lean.exists_efx0_of_coneProof,
    -- ChambersCheck.lean (15 chambers m=5..10 + 5 tampers)
    `EFX4Lean.m5_diag_discordant_chamber_kernel_ok,
    `EFX4Lean.m6_diag_full_order_kernel_ok,
    `EFX4Lean.m6_diag_discordant_tail_kernel_ok,
    `EFX4Lean.m7_diag_discordant_plateau_kernel_ok,
    `EFX4Lean.m7_champion_3mega_dust_kernel_ok,
    `EFX4Lean.m8_diag_heavy_top_vA_kernel_ok,
    `EFX4Lean.m8_diag_plateau_vB_kernel_ok,
    `EFX4Lean.m8_champion_3mega_dust_kernel_ok,
    `EFX4Lean.m9_diag_heavy_top_vA_kernel_ok,
    `EFX4Lean.m9_diag_plateau_vB_kernel_ok,
    `EFX4Lean.m9_champion_3mega_dust_kernel_ok,
    `EFX4Lean.m10_diag_heavy_top_vA_kernel_ok,
    `EFX4Lean.m10_diag_plateau_vB_kernel_ok,
    `EFX4Lean.m10_champion_3mega_dust_kernel_ok,
    `EFX4Lean.m10_diag_discordant_plateau_kernel_ok,
    `EFX4Lean.m10_champion_3mega_dust_exists_efx0,
    `EFX4Lean.tamper1_zero_strict_rejected,
    `EFX4Lean.tamper2_bad_farkas_rejected,
    `EFX4Lean.tamper3_bad_alloc_rejected,
    `EFX4Lean.tamper4_bad_split_rejected,
    `EFX4Lean.tamper5_missing_witness_rejected,
    -- CompleteM6.lean & CompleteM7.lean + EFX4Lean.lean
    `EFX4Lean.checkAllEndomaps4_ok,
    `EFX4Lean.exists_complete_efx0_4agents_m_le_6,
    `EFX4Lean.checkClassifyTwoChampAll_ok,
    `EFX4Lean.checkPatchedCycleHitsJ_ok,
    `EFX4Lean.exists_complete_efx0_4agents_m7,
    `EFX4Lean.exists_complete_efx0_4agents_m_le_7,
    `EFX4Lean.clearRatVal_mul_den,
    `EFX4Lean.exists_complete_efx0_4agents_rat_m_le_7,
    `EFX4Lean.extremalPos4x10_four_survivors_kernel_ok
  ]

  let mut bad := false
  let mut checked := 0
  IO.println s!"=== X-76 EFX4Lean Recursive Axiom & Trust-Base Audit (Lean {Lean.versionString}) ==="
  for t in targets do
    match env.find? t with
    | none =>
      IO.println s!"  [MISSING] {t}"
      bad := true
    | some _ =>
      checked := checked + 1
      let (axs, banned) ← scanTrustGraph env t
      let nonStd := axs.filter fun a =>
        a != `propext && a != `Classical.choice && a != `Quot.sound
      IO.println s!"  [OK] {t} -> axioms: {axs}"
      if !nonStd.isEmpty || !banned.isEmpty then
        IO.println s!"    FAIL: nonStd={nonStd}, bannedDeps={banned}"
        bad := true

  IO.println s!"=== SUMMARY: {checked}/{targets.length} theorems audited | bad={bad} ==="
  if bad then return 1 else return 0
