import Lean
import Alg4Lean

open Lean

def targetTheorems : List Name := [
  ``Alg4Lean.norm_eq_two_impossible,
  ``Alg4Lean.p2_not_principal_in_Z_sqrt_m5,
  ``Alg4Lean.hcf_p2_principal_in_OH,
  ``Alg4Lean.lipschitz_Z_rank_le_8,
  ``Alg4Lean.hurwitz_Z_rank_le_8,
  ``Alg4Lean.dihedral_Z_rank_le_8,
  ``Alg4Lean.eichler_gamma0_2_Z_rank_le_7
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
  let env ← importModules #[{ module := `Alg4Lean }] {}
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
