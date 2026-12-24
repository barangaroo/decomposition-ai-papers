/-
Axiom audit for the kernel-checked proofs of χ(ℝ⁵) ≤ 124, χ(ℝ⁶) ≤ 320 and χ(ℝ⁷) ≤ 832.

Run from this directory after `lake build ChiLean.Kernel5 ChiLean.Kernel6 ChiLean.Kernel7 ChiLean.UpstreamBridge ChiLean.KernelTamper5`:

  lake env lean --run AuditAxioms.lean

For each target theorem it walks every constant the theorem depends on (transitively) and
collects the axioms reached, then prints the statements of the main theorems. Exit code 1 if a target is missing from the environment, or if
any axiom other than `propext`, `Classical.choice`, `Quot.sound` is reached (this would catch
`sorryAx`, `Lean.ofReduceBool` / `Lean.trustCompiler` from `native_decide`, or any user axiom).
-/
import Lean

open Lean

def collectAxioms (env : Environment) (root : Name) : IO (List Name) := do
  let mut visited : Std.HashSet Name := {}
  let mut axioms : Std.HashSet Name := {}
  let mut stack : Array Name := #[root]
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    if visited.contains n then
      continue
    visited := visited.insert n
    match env.find? n with
    | none => pure ()
    | some (.axiomInfo _) => axioms := axioms.insert n
    | some (.inductInfo v) =>
      for dep in v.type.getUsedConstantsAsSet do
        if !visited.contains dep then stack := stack.push dep
      for ctor in v.ctors do
        if !visited.contains ctor then stack := stack.push ctor
    | some ci =>
      for dep in ci.getUsedConstantsAsSet do
        if !visited.contains dep then stack := stack.push dep
  return (axioms.toList.toArray.qsort (fun a b => a.toString < b.toString)).toList

unsafe def main : IO UInt32 := do
  searchPathRef.set (← addSearchPathFromEnv [])
  let mods := #[`ChiLean.Kernel5, `ChiLean.Kernel6, `ChiLean.Kernel7, `ChiLean.UpstreamBridge, `ChiLean.KernelTamper5]
  let env ← importModules (mods.map fun m => { module := m : Import }) {} 0
  let targets : List Name := [
    `ChiLean.fin_coloring_of_kernel_parts,
    `ChiLean.kernel5_header_ok, `ChiLean.kernel5_verts_ok,
    `ChiLean.kernel5_halfspaces_ok, `ChiLean.kernel5_sublattice_ok,
    `ChiLean.chi_R5_le_124_kernel, `ChiLean.chromaticNumber_R5_le_124_kernel,
    `ChiLean.kernel6_header_ok, `ChiLean.kernel6_verts_ok,
    `ChiLean.kernel6_halfspaces_ok, `ChiLean.kernel6_sublattice_ok,
    `ChiLean.chi_R6_le_320_kernel, `ChiLean.chromaticNumber_R6_le_320_kernel,
    `ChiLean.kernel7_header_ok, `ChiLean.kernel7_verts_ok,
    `ChiLean.kernel7_halfspaces_ok, `ChiLean.kernel7_sublattice_ok,
    `ChiLean.chi_R7_le_832_kernel, `ChiLean.chromaticNumber_R7_le_832_kernel,
    `ChiLean.Upstream.dim_five_upper, `ChiLean.Upstream.dim_six_upper, `ChiLean.Upstream.dim_seven_upper,
    `ChiLean.tamper5_drop_sep_rejected, `ChiLean.tamper5_drop_root_vertex_rejected,
    `ChiLean.tamper5_bad_modulus_rejected, `ChiLean.tamper5_small_box_rejected,
    `ChiLean.tamper5_wrong_k_rejected ]
  let mut bad := false
  IO.println s!"Axiom audit (Lean {Lean.versionString})"
  for t in targets do
    match env.find? t with
    | none =>
      IO.println s!"  MISSING {t}"
      bad := true
    | some _ =>
      let axs ← collectAxioms env t
      let nonStd := axs.filter fun a =>
        a != `propext && a != `Classical.choice && a != `Quot.sound
      IO.println s!"  {t} -> axioms: {axs}"
      if !nonStd.isEmpty then
        IO.println s!"    NON-STANDARD AXIOMS {nonStd}"
        bad := true
  IO.println "Statements of the main theorems, as stored in the environment:"
  for t in [`ChiLean.chi_R5_le_124_kernel, `ChiLean.chromaticNumber_R5_le_124_kernel,
            `ChiLean.chi_R6_le_320_kernel, `ChiLean.chromaticNumber_R6_le_320_kernel,
            `ChiLean.chi_R7_le_832_kernel, `ChiLean.chromaticNumber_R7_le_832_kernel,
            `ChiLean.Upstream.dim_seven_upper] do
    match env.find? t with
    | none => bad := true
    | some ci =>
      let (fmt, _) ← (Meta.MetaM.run' (PrettyPrinter.ppExpr ci.type)).toIO
        { fileName := "", fileMap := default } { env := env }
      IO.println s!"  {t} : {fmt}"
  if bad then
    IO.println "AUDIT FAILED"
    return 1
  IO.println "AUDIT OK: all targets present; only propext, Classical.choice, Quot.sound"
  return 0
