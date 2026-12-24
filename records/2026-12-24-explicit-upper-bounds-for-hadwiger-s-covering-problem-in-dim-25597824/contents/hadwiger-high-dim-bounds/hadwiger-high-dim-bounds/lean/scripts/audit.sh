#!/usr/bin/env bash
# Audit of the challenge/solution interface. Run from lean/ after
#   lake build HighDimHadwigerChallenge Solution HighDimHadwigerSolution
# For EVERY constant declared in the module HighDimHadwigerChallenge (no hard-coded list) it checks:
#   1. the constant is a theorem;
#   2. a theorem of the same name exists in HighDimHadwigerSolution;
#   3. the two statements are identical kernel expressions (Expr equality, no universe parameters);
#   4. the solution proof uses no axioms other than propext, Classical.choice, Quot.sound
#      (so no sorryAx, no Lean.ofReduceBool / native_decide, no custom axiom).
# Negative control: the same axiom collection run on the challenge file must report sorryAx.
# Exits non-zero if any check fails; prints AUDIT OK only after all checks ran.
set -euo pipefail
cd "$(dirname "$0")/.."
lake env lean --stdin <<'EOF'
import Lean
open Lean

def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

def axiomsOf (env : Environment) (n : Name) : IO (Array Name) := do
  let ctx : Core.Context := { fileName := "<audit>", fileMap := default }
  let (axs, _) ← (collectAxioms n : CoreM (Array Name)).toIO ctx { env := env }
  return axs

#eval show IO Unit from do
  initSearchPath (← findSysroot)
  let envC ← importModules #[{ module := `HighDimHadwigerChallenge }] {}
  let envS ← importModules #[{ module := `HighDimHadwigerSolution }] {}
  let some cIdx := envC.getModuleIdx? `HighDimHadwigerChallenge
    | throw <| IO.userError "module HighDimHadwigerChallenge not found"
  let mut names : Array Name := #[]
  for (n, idx) in envC.const2ModIdx.toList do
    if idx == cIdx && !n.isInternal then names := names.push n
  names := names.qsort Name.lt
  IO.println s!"challenge constants found: {names.size}"
  if names.size == 0 then throw <| IO.userError "no challenge constants found"
  let mut failures : Nat := 0
  let mut controlOk := true
  for n in names do
    let c1 := (envC.find? n).get!
    let isThm1 := match c1 with | .thmInfo _ => true | _ => false
    let isThm2 := match envS.find? n with | some (.thmInfo _) => true | _ => false
    if !isThm1 || !isThm2 then
      IO.println s!"FAIL {n}: theorem in challenge = {isThm1}, theorem in solution = {isThm2}"
      failures := failures + 1
      continue
    let c2 := (envS.find? n).get!
    let sameType := c1.type == c2.type && c1.levelParams.isEmpty && c2.levelParams.isEmpty
    let axs ← axiomsOf envS n
    let ok := sameType && axs.all (allowedAxioms.contains ·)
    if !ok then failures := failures + 1
    let ctrl ← axiomsOf envC n
    if !ctrl.contains ``sorryAx then controlOk := false
    IO.println s!"{if ok then "ok  " else "FAIL"} {n}: statement identical = {sameType}; axioms = {axs.toList}"
  if !controlOk then
    throw <| IO.userError "negative control failed: some challenge statement does not report sorryAx"
  IO.println "negative control: every challenge statement reports sorryAx (the axiom check can fail)"
  if failures > 0 then
    throw <| IO.userError s!"{failures} check(s) failed"
  IO.println s!"AUDIT OK: {names.size} challenge theorems, all statements identical, axioms within {allowedAxioms}"
EOF
