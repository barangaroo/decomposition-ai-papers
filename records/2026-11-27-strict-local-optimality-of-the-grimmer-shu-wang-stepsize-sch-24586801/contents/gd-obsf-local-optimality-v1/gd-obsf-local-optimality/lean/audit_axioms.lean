/-
Programmatic Palomar Gate-1 Axiom & `native_decide` Auditor for `ObsfN4` (`X-55`).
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
  let axSorted := (axioms.toList.toArray.qsort (fun a b => a.toString < b.toString)).toList
  let badSorted := (badDecls.toList.toArray.qsort (fun a b => a.toString < b.toString)).toList
  return (axSorted, badSorted)

unsafe def main : IO UInt32 := do
  searchPathRef.set (← addSearchPathFromEnv [])
  let env ← importModules #[{ module := `ObsfN4 }] {} 0
  let targets : List Name := [
    `ObsfN4.pep_rank1_upper_bound,
    `ObsfN4.quad_isOneSmoothConvex,
    `ObsfN4.asymHuber_isOneSmoothConvex,
    `ObsfN4.quad_rate_n4,
    `ObsfN4.symHuber_rate_n4,
    `ObsfN4.exterior_4096_excluded,
    `ObsfN4.obsf_upper_bound_of_certBool,
    `ObsfN4.cert_N1_valid,
    `ObsfN4.cert_N2_valid,
    `ObsfN4.cert_N3_valid,
    `ObsfN4.cert_N4A_valid,
    `ObsfN4.cert_N4B_valid,
    `ObsfN4.cert_N5_valid,
    `ObsfN4.exists_theta4_real,
    `ObsfN4.exists_theta5_real,
    `ObsfN4.obsf_n1_upper_bound,
    `ObsfN4.obsf_n2_upper_bound,
    `ObsfN4.obsf_n3_upper_bound,
    `ObsfN4.obsf_n4_twin_upper_bounds,
    `ObsfN4.obsf_n4_midpoint_barrier,
    `ObsfN4.obsf_n5_upper_bound
  ]
  let mut failed := false
  IO.println s!"=== X-55 (ObsfN4) Palomar Gate-1 Axiom Audit (Lean {Lean.versionString}) ==="
  for t in targets do
    match env.find? t with
    | none =>
      IO.println s!"  [FAIL: MISSING] {t}"
      failed := true
    | some _ =>
      let (axs, bads) ← collectTransitiveAudit env t
      let nonStd := axs.filter fun a =>
        a != `propext && a != `Classical.choice && a != `Quot.sound
      IO.println s!"  [OK] {t} -> axioms: {axs}"
      if !nonStd.isEmpty || !bads.isEmpty then
        IO.println s!"    [FAIL] nonStd={nonStd}, forbiddenDecls={bads}"
        failed := true
  if failed then return 1 else
    IO.println "=== ALL 21 TARGET THEOREMS VERIFIED: 0 sorry, 0 native_decide, STANDARD AXIOMS ONLY ==="
    return 0
