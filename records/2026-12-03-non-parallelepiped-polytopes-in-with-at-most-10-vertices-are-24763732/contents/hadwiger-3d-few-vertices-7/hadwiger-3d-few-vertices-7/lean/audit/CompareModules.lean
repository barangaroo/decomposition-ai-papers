import Lean
-- Loads Hadwiger7Challenge and Hadwiger7Solution in two separate environments and checks
-- that each of the four theorems has the identical kernel type and universe parameters,
-- and that the solution's constant is a theorem.
open Lean in
#eval show IO Unit from do
  initSearchPath (← findSysroot)
  let envChal ← importModules #[{ module := `Hadwiger7Challenge }] {}
  let envSol ← importModules #[{ module := `Hadwiger7Solution }] {}
  for n in [`hadwiger_3d_polytope_le_10_vertices_c7,
            `hadwiger_3d_polytope_le_10_vertices_illumination,
            `hadwiger_3d_planar_shadow_c6,
            `hadwiger_3d_planar_shadow_illumination] do
    let some cC := envChal.find? n | throw <| IO.userError s!"missing in challenge: {n}"
    let some cS := envSol.find? n | throw <| IO.userError s!"missing in solution: {n}"
    let same := cC.type == cS.type && cC.levelParams == cS.levelParams
    IO.println s!"{n}: typesEqual={same} solutionIsTheorem={cS matches .thmInfo _}"
    unless same do throw <| IO.userError s!"MISMATCH {n}"
