/-
Programmatic Gate-1 Axiom & `native_decide` Auditor for `X82SpinBounds`.
Verifies that EVERY theorem in `X82SpinBounds` depends ONLY on `{propext, Classical.choice, Quot.sound}`
with ZERO transitive references to `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`, or
any `*.native_decide.*` auxiliary constant.
-/
import Lean

open Lean

def collectTransitiveAudit (env : Environment) (root : Name) : IO (List Name × List Name) := do
  let mut visited : Std.HashSet Name := {}
  let mut axioms : Std.HashSet Name := {}
  let mut badDecls : Std.HashSet Name := {}
  let mut stack : Array Name := #[root]
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    if visited.contains n then continue
    visited := visited.insert n
    let s := n.toString
    if ((s.splitOn "native_decide").length > 1) || n == `Lean.ofReduceBool || n == `Lean.trustCompiler || n == `sorryAx then
      badDecls := badDecls.insert n
    match env.find? n with
    | none => pure ()
    | some (.axiomInfo _) =>
      axioms := axioms.insert n
    | some (.inductInfo v) =>
      for dep in v.type.getUsedConstantsAsSet do
        if !visited.contains dep then stack := stack.push dep
      for ctor in v.ctors do
        if !visited.contains ctor then stack := stack.push ctor
    | some ci =>
      for dep in ci.getUsedConstantsAsSet do
        if !visited.contains dep then stack := stack.push dep
  let axSorted := (axioms.toList.toArray.qsort (fun a b ↦ a.toString < b.toString)).toList
  let badSorted := (badDecls.toList.toArray.qsort (fun a b ↦ a.toString < b.toString)).toList
  return (axSorted, badSorted)

unsafe def main : IO UInt32 := do
  searchPathRef.set (← addSearchPathFromEnv [])
  let env ← importModules #[{ module := `X82SpinBounds }] {} 0
  let targets : List Name := [
    `X82SpinBounds.quadForm_nonneg_of_checkCholeskySdd,
    `X82SpinBounds.peelSdd_sound,
    `X82SpinBounds.soundness_of_checkClusterCert,
    `X82SpinBounds.ratGt_of_ratGtBool,
    `X82SpinBounds.certPyroTet4_kernel_ok,
    `X82SpinBounds.pyro_tet4_lower_bound_sound,
    `X82SpinBounds.certPyroHourglass7_kernel_ok,
    `X82SpinBounds.pyro_hourglass7_lower_bound_sound,
    `X82SpinBounds.certPyroCrown18StarCore_kernel_ok,
    `X82SpinBounds.pyro_crown18_star_core_sound,
    `X82SpinBounds.pyro_crown18_star_strictly_beats_kranitz_penc,
    `X82SpinBounds.tamper_pyro_orbit_balance_rejected,
    `X82SpinBounds.certKagomeTri3_kernel_ok,
    `X82SpinBounds.kagome_tri3_lower_bound_sound,
    `X82SpinBounds.certKagomeBowtie5_kernel_ok,
    `X82SpinBounds.kagome_bowtie5_lower_bound_sound,
    `X82SpinBounds.certKagomeDavid12_kernel_ok,
    `X82SpinBounds.kagome_david12_lower_bound_sound,
    `X82SpinBounds.kagome_david12_beats_triangle,
    `X82SpinBounds.tamper_kagome_psd_rejected
  ]
  let mut failed := false
  IO.println s!"=== X-82 Axiom & Kernel Audit (Lean {Lean.versionString}) ==="
  for t in targets do
    match env.find? t with
    | none =>
      IO.println s!"  [FAIL: MISSING] {t}"
      failed := true
    | some _ =>
      let (axs, bads) ← collectTransitiveAudit env t
      let nonStd := axs.filter fun a ↦
        a != `propext && a != `Classical.choice && a != `Quot.sound
      IO.println s!"  [OK] {t} -> axioms: {axs}"
      if !nonStd.isEmpty || !bads.isEmpty then
        IO.println s!"    [FAIL] nonStd={nonStd}, forbiddenDecls={bads}"
        failed := true
  if failed then return 1 else
    IO.println "=== ALL 20 TARGET THEOREMS VERIFIED: 0 sorry, 0 native_decide, STANDARD AXIOMS ONLY ==="
    return 0
