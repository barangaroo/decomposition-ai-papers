import Lean
import Lean.Util.CollectAxioms

open Lean

/-!
# Independent Kernel `Expr` & Axiom Audit for 3D Strict Hadwiger `c(K) ≤ 7`

Loads the compiled environments of `Hadwiger3DC7Challenge` and `Hadwiger3DC7Solution`
independently via `Lean.importModules`, and asserts:
1. All six target theorem names exist in BOTH environments.
2. Their kernel `ConstantInfo.type` expressions are **structurally identical (`==`)**.
3. The solution theorems have ZERO `sorryAx` and depend ONLY on standard Lean axioms
   (`propext`, `Classical.choice`, `Quot.sound`).
-/

private def targetTheorems : List Name :=
  [ `hadwiger_3d_near_cube_4_5_c7
  , `hadwiger_3d_near_cube_4_5_illumination
  , `hadwiger_3d_diff_body_9_10_c7
  , `hadwiger_3d_diff_body_9_10_illumination
  , `hadwiger_3d_high_mean_width_sharp_c7
  , `hadwiger_3d_high_mean_width_sharp_illumination ]

private def allowedAxioms : List Name :=
  [ `propext, `Classical.choice, `Quot.sound ]

#eval show IO Unit from do
  initSearchPath (← findSysroot)
  let envChal ← importModules #[{ module := `Hadwiger3DC7Challenge }] {}
  let envSol  ← importModules #[{ module := `Hadwiger3DC7Solution }] {}
  for nm in targetTheorems do
    let some (.thmInfo ciC) := envChal.find? nm
      | throw (IO.userError s!"Challenge missing theorem {nm}")
    let some (.thmInfo ciS) := envSol.find? nm
      | throw (IO.userError s!"Solution missing theorem {nm} (or not a thmInfo)")
    if ciC.levelParams != ciS.levelParams then
      throw (IO.userError s!"Level params mismatch on {nm}")
    if ciC.type != ciS.type then
      throw (IO.userError s!"Kernel Expr type mismatch on {nm}")
    let (axArr, _) ← ((Lean.collectAxioms nm : CoreM (Array Name))).toIO
      { fileName := "<audit>", fileMap := default }
      { env := envSol }
    let axList := axArr.toList
    for ax in axList do
      if !allowedAxioms.contains ax then
        throw (IO.userError s!"Disallowed axiom {ax} used by {nm}")
    IO.println s!"VERIFIED {nm}: exact kernel Expr match; axioms = {axList}"
  IO.println "ALL 6/6 THEOREMS PASSED EXACT KERNEL EXPR MATCH & STANDARD-AXIOM AUDIT."
