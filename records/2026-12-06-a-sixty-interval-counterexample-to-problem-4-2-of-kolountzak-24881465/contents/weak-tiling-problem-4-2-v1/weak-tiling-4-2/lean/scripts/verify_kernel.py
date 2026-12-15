#!/usr/bin/env python3
"""
Independent Lean 4 kernel Expr-equality and axiom verification for Challenge vs Solution.
Invokes `lake env lean --stdin` so no `import Lean` / `#eval` ever resides inside `.lean` sources.

Checks:
1. Bit-for-bit Lean.Expr equality (type + levelParams, plus def body for the 3 WeakTiling defs)
   between Challenge.olean and Solution.olean loaded in TWO separate Environments.
2. Exact axiom audit via Lean.CollectAxioms.collect on `WeakTiling.problem_4_2` and all
   Corollary 2 theorems in Solution: MUST be a subset of {propext, Classical.choice, Quot.sound}.
3. Non-vacuity check: confirms `Challenge`'s `WeakTiling.problem_4_2` DOES report `sorryAx`.
"""
import os
import pathlib
import subprocess
import sys
import tempfile

LEAN_CHECK_CODE = r"""
import Lean
import Lean.Util.CollectAxioms

open Lean

def allowedAxioms : List Name := [`propext, `Classical.choice, `Quot.sound]

def checkSameExpr (label : String) (e1 e2 : Expr) : IO Unit := do
  if e1 != e2 then
    throw <| IO.userError s!"EXPR MISMATCH on {label}!\n  Challenge: {e1}\n  Solution : {e2}"

def checkSameLevels (label : String) (l1 l2 : List Name) : IO Unit := do
  if l1 != l2 then
    throw <| IO.userError s!"LEVEL MISMATCH on {label}: {l1} vs {l2}"

def collectAxiomsEnv (env : Environment) (decl : Name) : IO (Array Name) := do
  let (axs, _) ← Core.CoreM.toIO (Lean.collectAxioms decl)
    { fileName := "<verify_kernel>", fileMap := default }
    { env := env }
  return axs

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let envC ← importModules #[{ module := `Challenge }] {}
  let envS ← importModules #[{ module := `Solution }] {}

  -- 1. Verify bit-for-bit Expr equality of the 3 WeakTiling definitions (type + value)
  for d in #[`WeakTiling.IsUnionOfNIntervals, `WeakTiling.IsWeakTilingMeasure, `WeakTiling.IsProperTiling] do
    let some ciC := envC.find? d | throw <| IO.userError s!"Missing {d} in Challenge"
    let some ciS := envS.find? d | throw <| IO.userError s!"Missing {d} in Solution"
    checkSameLevels s!"{d}.levelParams" ciC.levelParams ciS.levelParams
    checkSameExpr s!"{d}.type" ciC.type ciS.type
    match ciC.value?, ciS.value? with
    | some vC, some vS => checkSameExpr s!"{d}.value" vC vS
    | _, _ => throw <| IO.userError s!"Expected definition value for {d}"
    IO.println s!"[OK] Exact kernel Expr match (type + body): {d}"

  -- 2. Verify bit-for-bit Expr equality of WeakTiling.problem_4_2 type & levelParams
  let thm := `WeakTiling.problem_4_2
  let some ciC := envC.find? thm | throw <| IO.userError s!"Missing {thm} in Challenge"
  let some ciS := envS.find? thm | throw <| IO.userError s!"Missing {thm} in Solution"
  checkSameLevels s!"{thm}.levelParams" ciC.levelParams ciS.levelParams
  checkSameExpr s!"{thm}.type" ciC.type ciS.type
  IO.println s!"[OK] Exact kernel Expr match (type + levels): {thm}"

  -- 3. Non-vacuity check: Challenge.WeakTiling.problem_4_2 MUST use sorryAx
  let axC ← collectAxiomsEnv envC thm
  if !axC.contains `sorryAx then
    throw <| IO.userError s!"NON-VACUITY FAIL: Challenge.{thm} did not report sorryAx (got {axC})"
  IO.println s!"[OK] Non-vacuity confirmed: Challenge.{thm} axioms = {axC.toList}"

  -- 4. Axiom audit on Solution theorems
  let targets := #[
    `WeakTiling.problem_4_2,
    `WeakTiling.Counterexample.Omega_isUnionOfNIntervals,
    `WeakTiling.Counterexample.Omega_isWeakTilingMeasure,
    `WeakTiling.Counterexample.Omega_not_properTiling,
    `WeakTiling.Counterexample.corollary_2_Z1800
  ]
  for t in targets do
    let some _ := envS.find? t | throw <| IO.userError s!"Missing {t} in Solution"
    let axs ← collectAxiomsEnv envS t
    for ax in axs do
      if !allowedAxioms.contains ax then
        throw <| IO.userError s!"FORBIDDEN AXIOM in Solution.{t}: {ax} (all: {axs.toList})"
    IO.println s!"[OK] Axioms clean for Solution.{t}: {axs.toList}"

  IO.println "ALL KERNEL EXPR-EQUALITY AND AXIOM CHECKS PASSED!"
"""


def main() -> int:
    lean_dir = pathlib.Path(__file__).resolve().parent.parent
    env = os.environ.copy()
    elan_bin = str(pathlib.Path.home() / ".elan" / "bin")
    env["PATH"] = f"{elan_bin}:{env.get('PATH', '')}"
    with tempfile.NamedTemporaryFile(mode="w", suffix=".lean", delete=True) as tf:
        tf.write(LEAN_CHECK_CODE)
        tf.flush()
        proc = subprocess.run(
            ["lake", "env", "lean", "--run", tf.name],
            cwd=str(lean_dir),
            text=True,
            capture_output=True,
            env=env,
        )
    if proc.stdout:
        print(proc.stdout, end="")
    if proc.stderr:
        print(proc.stderr, file=sys.stderr, end="")
    return proc.returncode


if __name__ == "__main__":
    raise SystemExit(main())
