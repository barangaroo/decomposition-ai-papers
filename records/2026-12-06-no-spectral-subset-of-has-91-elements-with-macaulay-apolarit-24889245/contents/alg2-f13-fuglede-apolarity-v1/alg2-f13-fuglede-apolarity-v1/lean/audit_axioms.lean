import Lean
import Alg2Lean

open Lean

def targetTheorems : List Name := [
  ``Alg2Lean.veronese_deg7_m91,
  ``Alg2Lean.pm1_sum_mod13_constant,
  ``Alg2Lean.veronese_deg8_m91,
  ``Alg2Lean.veronese_deg9_m91,
  ``Alg2Lean.veronese_deg10_m91,
  ``Alg2Lean.m91_fourth_moment_forces_c_ge_8,
  ``Alg2Lean.m91_expander_mixing_kill,
  ``Alg2Lean.macaulay_slope3_all_primes,
  ``Alg2Lean.central_lower_size_divisibility,
  ``Alg2Lean.veronese_deg5_m39
]

def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]
def forbiddenConsts : List Name := [``sorryAx, `Lean.ofReduceBool, `Lean.trustCompiler]

partial def collectTransitive (env : Environment) (root : Name) : IO (NameSet × List Name) := do
  let mut visited : NameSet := {}
  let mut axiomsFound : List Name := []
  let mut worklist : List Name := [root]
  while !worklist.isEmpty do
    match worklist with
    | [] => break
    | n :: rest =>
      worklist := rest
      if visited.contains n then continue
      visited := visited.insert n
      match env.find? n with
      | none => throw <| IO.userError s!"Missing constant: {n}"
      | some ci =>
        if let ConstantInfo.axiomInfo _ := ci then
          axiomsFound := n :: axiomsFound
        for dep in ci.getUsedConstantsAsSet do
          if !visited.contains dep then worklist := dep :: worklist
  return (visited, axiomsFound)

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Alg2Lean }] {}
  for thm in targetTheorems do
    let (visited, axioms) ← collectTransitive env thm
    for bad in forbiddenConsts do
      if visited.contains bad then
        throw <| IO.userError s!"FORBIDDEN CONSTANT {bad} in {thm}"
    for ax in axioms do
      if !allowedAxioms.contains ax then
        throw <| IO.userError s!"UNEXPECTED AXIOM {ax} in {thm}"
    IO.println s!"[LEAN-AUDIT] {thm}: PASS (axioms={axioms}, 0 sorryAx, 0 native_decide, 0 ofReduceBool)"
  IO.println s!"[LEAN-AUDIT] ALL {targetTheorems.length}/{targetTheorems.length} THEOREMS CLEAN!"
