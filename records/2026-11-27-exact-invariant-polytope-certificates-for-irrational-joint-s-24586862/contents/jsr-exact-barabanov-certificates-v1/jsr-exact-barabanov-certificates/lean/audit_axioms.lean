/-
Axiom and `native_decide` audit for `X56JSR`.
Verifies that EVERY headline theorem depends ONLY on `{propext, Classical.choice, Quot.sound}`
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
  let env ← importModules #[{ module := `X56JSR }] {} 0
  let targets : List Name := [
    `X56JSR.algebraic_barabanov_jsr_exact,
    `X56JSR.elliptic_plane_lower_bound,
    `X56JSR.irrational_of_noProjRootMod,
    `X56JSR.soundness_of_checkBarabanovCert,
    `X56JSR.certEulerM3_kernel_ok,
    `X56JSR.certDGL4ptW3_32_kernel_ok,
    `X56JSR.certBJPCap3D_kernel_ok,
    `X56JSR.certCDF3_5Wavelet_kernel_ok,
    `X56JSR.certDaubechiesDB2_kernel_ok,
    `X56JSR.tamper_euler_m3_reducible_rejected,
    `X56JSR.euler_m3_irrational_jsr,
    `X56JSR.dgl_4pt_w3_32_irrational_jsr,
    `X56JSR.bjp_cap_3d_irrational_jsr,
    `X56JSR.cdf_3_5_wavelet_irrational_jsr,
    `X56JSR.daubechies_db2_irrational_jsr
  ]
  let mut failed := false
  IO.println s!"=== X56JSR axiom audit (Lean {Lean.versionString}) ==="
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
    IO.println "=== ALL 15 TARGET THEOREMS: no sorryAx, no native_decide, standard axioms only ==="
    return 0
