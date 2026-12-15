/-
Programmatic Lean 4.34.1 environment & axiom auditor for the HKZ D5 formalization (`HKZ5`).

Verifies:
1. Every listed headline and kernel theorem exists in the compiled `HKZ5` environment.
2. Every `decide +kernel` certificate and tamper theorem has ZERO axioms (`[]`).
3. Every headline theorem and EVERY declaration in the `HKZ5.*` namespace depends ONLY on
   standard Lean axioms `{propext, Classical.choice, Quot.sound}`, with ZERO transitive
   references to `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`, or `*native_decide*`.
4. Exits with status 1 on any violation.
-/
import Lean

open Lean

def collectDepsAndAxioms (env : Environment) (root : Name) :
    IO (List Name × List Name) := do
  let mut visited : Std.HashSet Name := {}
  let mut axioms : Std.HashSet Name := {}
  let mut forbidden : Std.HashSet Name := {}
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
      forbidden := forbidden.insert n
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
  let axSorted := (axioms.toList.toArray.qsort (fun a b => a.toString < b.toString)).toList
  let forbSorted := (forbidden.toList.toArray.qsort (fun a b => a.toString < b.toString)).toList
  return (axSorted, forbSorted)

def isStdAxiom (a : Name) : Bool :=
  a == `propext || a == `Classical.choice || a == `Quot.sound

unsafe def main (args : List String) : IO UInt32 := do
  searchPathRef.set (← addSearchPathFromEnv [])
  let modNames := (if args.isEmpty then ["HKZ5"] else args).map String.toName |>.toArray
  let imports := modNames.map fun m => { module := m : Import }
  let env ← importModules imports {} 0

  let zeroAxiomTargets : List Name := [
    `HKZ5.champion_checkHKZ_kernel,
    `HKZ5.tamper_r5_minus_1e12_rejected,
    `HKZ5.tamper_mu54_minus_1e12_rejected,
    `HKZ5.tamper_mu43_half_rejected,
    `HKZ5.tamper_size_reduced_rejected
  ]

  let headlineTargets : List Name := [
    `HKZ5.checkHKZ_sound,
    `HKZ5.champion_static_box_bound,
    `HKZ5.champion_projected_svp_int,
    `HKZ5.witnessBasis_linearIndependent,
    `HKZ5.witnessBasis_gramSchmidt,
    `HKZ5.witnessBasis_projOrtho_ofLp,
    `HKZ5.witnessBasis_isHKZReduced,
    `HKZ5.witnessBasis_projectedSVP_tail,
    `HKZ5.det_gramMatrix_eq_prod_gramSchmidt,
    `HKZ5.covolume_sq_eq_prod_gramSchmidt,
    `HKZ5.champion_norm_sq_0,
    `HKZ5.champion_norm_sq_1,
    `HKZ5.champion_norm_sq_2,
    `HKZ5.champion_norm_sq_3,
    `HKZ5.champion_norm_sq_4,
    `HKZ5.champion_prod_norm_sq,
    `HKZ5.champion_prod_gso_norm_sq,
    `HKZ5.champion_det_gram,
    `HKZ5.champion_det_basis_sq,
    `HKZ5.champion_covolume_sq,
    `HKZ5.champion_isHKZReduced,
    `HKZ5.champion_linearIndependent,
    `HKZ5.champion_sizeReduced,
    `HKZ5.champion_projectedSVP,
    `HKZ5.champion_projectedSVP_tail,
    `HKZ5.champion_sqOrthogonalityDefect,
    `HKZ5.champion_sqOrthogonalityDefect_via_gram,
    `HKZ5.champion_sqOrthogonalityDefect_via_covolume,
    `HKZ5.champion_beats_D5_star,
    `HKZ5.champion_beats_gamma5_pow5,
    `HKZ5.exists_hkz_reduced_fin5_defect_eq,
    `HKZ5.exists_hkz_basis_5d_literal
  ]

  let mut failed := false
  IO.println s!"=== HKZ5 Axiom & Trust-Base Audit (Lean {Lean.versionString}) ==="
  IO.println s!"Loaded modules: {modNames.toList}"
  IO.println ""
  IO.println "--- 1. Zero-Axiom Kernel Decide Certificates & Tamper Rejections ---"
  for t in zeroAxiomTargets do
    match env.find? t with
    | none =>
      IO.println s!"  [FAIL/MISSING] {t}"
      failed := true
    | some _ =>
      let (axs, forb) ← collectDepsAndAxioms env t
      IO.println s!"  {t} -> axioms: {axs}"
      if !axs.isEmpty then
        IO.println s!"    [FAIL] expected 0 axioms, got {axs}"
        failed := true
      if !forb.isEmpty then
        IO.println s!"    [FAIL] forbidden transitive constants: {forb}"
        failed := true

  IO.println ""
  IO.println "--- 2. Headline Theorems (Standard Axioms Only) ---"
  for t in headlineTargets do
    match env.find? t with
    | none =>
      IO.println s!"  [FAIL/MISSING] {t}"
      failed := true
    | some _ =>
      let (axs, forb) ← collectDepsAndAxioms env t
      let nonStd := axs.filter (fun a => !isStdAxiom a)
      IO.println s!"  {t} -> axioms: {axs}"
      if !nonStd.isEmpty then
        IO.println s!"    [FAIL] non-standard axioms: {nonStd}"
        failed := true
      if !forb.isEmpty then
        IO.println s!"    [FAIL] forbidden transitive constants: {forb}"
        failed := true

  IO.println ""
  IO.println "--- 3. Exhaustive Namespace Scan (`HKZ5.*`) ---"
  let mut hkzRoots : Array Name := #[]
  for (n, _) in env.constants.map₁.toList do
    if n.getRoot == `HKZ5 then
      hkzRoots := hkzRoots.push n
  let mut visited : Std.HashSet Name := {}
  let mut allAxioms : Std.HashSet Name := {}
  let mut allForbidden : Std.HashSet Name := {}
  let mut stack : Array Name := hkzRoots
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    if visited.contains n then
      continue
    visited := visited.insert n
    let s := n.toString
    if n == `sorryAx || n == `Lean.ofReduceBool || n == `Lean.trustCompiler ||
        (s.splitOn "native_decide").length > 1 then
      allForbidden := allForbidden.insert n
    match env.find? n with
    | none => pure ()
    | some (.axiomInfo _) =>
      allAxioms := allAxioms.insert n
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
  let allAxSorted := (allAxioms.toList.toArray.qsort (fun a b => a.toString < b.toString)).toList
  let nonStdAll := allAxSorted.filter (fun a => !isStdAxiom a)
  let forbAll := (allForbidden.toList.toArray.qsort (fun a b => a.toString < b.toString)).toList
  IO.println s!"  Scanned {hkzRoots.size} constants in namespace `HKZ5.*` ({visited.size} transitive constants)."
  IO.println s!"  Union of all axioms across `HKZ5.*`: {allAxSorted}"
  IO.println s!"  Non-standard axioms: {nonStdAll}"
  IO.println s!"  Forbidden transitive constants (sorryAx/ofReduceBool/trustCompiler/native_decide): {forbAll}"
  if !nonStdAll.isEmpty || !forbAll.isEmpty then
    failed := true

  IO.println ""
  if failed then
    IO.println "AUDIT RESULT: FAIL"
    return 1
  else
    IO.println "AUDIT RESULT: PASS (0 sorryAx, 0 native_decide, 0 ofReduceBool, 0 trustCompiler, standard axioms only)"
    return 0
