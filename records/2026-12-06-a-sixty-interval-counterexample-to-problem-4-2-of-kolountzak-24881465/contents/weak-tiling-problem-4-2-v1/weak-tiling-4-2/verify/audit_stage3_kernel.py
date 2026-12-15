#!/usr/bin/env python3
"""Independent Stage 3 Gate 3B Lean 4 static + kernel audit (clean-room verifier)."""
import hashlib
import os
import pathlib
import re
import subprocess
import sys
import tempfile

CAMPAIGN = pathlib.Path(__file__).resolve().parent.parent
LEAN_DIR = CAMPAIGN / "lean"
LOCKED_CHALLENGE_SHA256 = "5d3404eb717aaad538c3a5aade21813ef150b05ac3e0212c1d6025aaf135bf21"

FORBIDDEN_TOKENS = [
    (r"\bsorry\b", "sorry"),
    (r"\bsorryAx\b", "sorryAx"),
    (r"\badmit\b", "admit"),
    (r"\baxiom\b", "axiom"),
    (r"\bopaque\b", "opaque"),
    (r"\bpartial\b", "partial"),
    (r"\bunsafe\b", "unsafe"),
    (r"\bextern\b", "extern"),
    (r"\bimplemented_by\b", "implemented_by"),
    (r"\bnative_decide\b", "native_decide"),
    (r"\bofReduceBool\b", "ofReduceBool"),
    (r"\btrustCompiler\b", "trustCompiler"),
    (r"\bset_option\b", "set_option"),
    (r"#eval\b", "#eval"),
    (r"\brun_cmd\b", "run_cmd"),
    (r"\bmacro\b", "macro"),
    (r"\bmacro_rules\b", "macro_rules"),
    (r"\bsyntax\b", "syntax"),
    (r"\belab\b", "elab"),
    (r"\bterm_elab\b", "term_elab"),
    (r"\bcommand_elab\b", "command_elab"),
    (r"\binitialize\b", "initialize"),
    (r"\bimport\s+Lean\b", "import Lean"),
]

LEAN_AUDIT_SCRIPT = r"""
import Lean
import Lean.Util.CollectAxioms

open Lean

def allowedAxioms : List Name := [`propext, `Classical.choice, `Quot.sound]

def collectAxiomsEnv (env : Environment) (decl : Name) : IO (Array Name) := do
  let (axs, _) ← Core.CoreM.toIO (Lean.collectAxioms decl)
    { fileName := "<independent_audit>", fileMap := default }
    { env := env }
  return axs

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let envC ← importModules #[{ module := `Challenge }] {}
  let envS ← importModules #[{ module := `Solution }] {}

  -- 1. Check all 3 WeakTiling definitions are .defnInfo with bit-for-bit identical levels, type, value
  for d in #[`WeakTiling.IsUnionOfNIntervals, `WeakTiling.IsWeakTilingMeasure, `WeakTiling.IsProperTiling] do
    let some ciC := envC.find? d | throw <| IO.userError s!"Missing {d} in Challenge"
    let some ciS := envS.find? d | throw <| IO.userError s!"Missing {d} in Solution"
    match ciC, ciS with
    | .defnInfo vC, .defnInfo vS =>
      if vC.levelParams != vS.levelParams then
        throw <| IO.userError s!"Level mismatch on {d}"
      if vC.type != vS.type then
        throw <| IO.userError s!"Type Expr mismatch on {d}"
      if vC.value != vS.value then
        throw <| IO.userError s!"Value Expr mismatch on {d}"
      IO.println s!"[VERIFIED] .defnInfo bit-for-bit match (levels+type+value): {d}"
    | _, _ =>
      throw <| IO.userError s!"Unexpected ConstantInfo kind for {d}"

  -- 2. Check WeakTiling.problem_4_2 is .thmInfo in BOTH with bit-for-bit identical levels & type
  let thm := `WeakTiling.problem_4_2
  let some ciC := envC.find? thm | throw <| IO.userError s!"Missing {thm} in Challenge"
  let some ciS := envS.find? thm | throw <| IO.userError s!"Missing {thm} in Solution"
  match ciC, ciS with
  | .thmInfo tC, .thmInfo tS =>
    if tC.levelParams != tS.levelParams then
      throw <| IO.userError s!"Level mismatch on {thm}"
    if tC.type != tS.type then
      throw <| IO.userError s!"Type Expr mismatch on {thm}"
    IO.println s!"[VERIFIED] .thmInfo bit-for-bit match (levels+type): {thm}"
  | _, _ =>
    throw <| IO.userError s!"Expected .thmInfo for {thm} in both Challenge and Solution"

  -- 3. Non-vacuity: Challenge.WeakTiling.problem_4_2 must use sorryAx
  let axC ← collectAxiomsEnv envC thm
  if !axC.contains `sorryAx then
    throw <| IO.userError s!"Challenge.{thm} missing sorryAx: {axC.toList}"
  IO.println s!"[VERIFIED] Challenge.{thm} uses sorryAx: {axC.toList}"

  -- 4. Exhaustive scan of EVERY declaration defined in all 6 Solution modules!
  let solMods : Array Name := #[
    `Solution,
    `Solution.Defs,
    `Solution.Construction,
    `Solution.WeakTiling,
    `Solution.NonTiling,
    `Solution.Corollary2
  ]
  let mut totalDecls : Nat := 0
  let mut thmCount : Nat := 0
  for modName in solMods do
    let some idx := envS.getModuleIdx? modName
      | throw <| IO.userError s!"Module {modName} not loaded in Solution env!"
    let modData := envS.header.moduleData[idx.toNat]!
    for cname in modData.constNames do
      totalDecls := totalDecls + 1
      let some ci := envS.find? cname
        | throw <| IO.userError s!"Constant {cname} missing from envS!"
      match ci with
      | .axiomInfo _ =>
        throw <| IO.userError s!"FORBIDDEN axiomInfo in {modName}: {cname}"
      | .opaqueInfo _ =>
        throw <| IO.userError s!"FORBIDDEN opaqueInfo in {modName}: {cname}"
      | .thmInfo _ =>
        thmCount := thmCount + 1
        let axs ← collectAxiomsEnv envS cname
        for ax in axs do
          if !allowedAxioms.contains ax then
            throw <| IO.userError s!"FORBIDDEN AXIOM {ax} in {modName}.{cname} (all: {axs.toList})"
      | .defnInfo _ =>
        let axs ← collectAxiomsEnv envS cname
        for ax in axs do
          if !allowedAxioms.contains ax then
            throw <| IO.userError s!"FORBIDDEN AXIOM {ax} in def {modName}.{cname} (all: {axs.toList})"
      | _ => pure ()
  IO.println s!"[VERIFIED] Exhaustive scan of all 6 Solution modules: {totalDecls} decls ({thmCount} theorems), 0 custom axioms, 0 opaques, 0 non-standard axioms!"

  -- 5. Print exact axioms for headline theorems
  for t in #[
    `WeakTiling.problem_4_2,
    `WeakTiling.Counterexample.Omega_isUnionOfNIntervals,
    `WeakTiling.Counterexample.Omega_isWeakTilingMeasure,
    `WeakTiling.Counterexample.Omega_not_properTiling,
    `WeakTiling.Counterexample.WZMod_dft_exact,
    `WeakTiling.Counterexample.corollary_2_Z1800
  ] do
    let axs ← collectAxiomsEnv envS t
    IO.println s!"[AXIOMS] {t} : {axs.toList}"
"""


def strip_comments(src: str) -> str:
    out = []
    i, n, depth = 0, len(src), 0
    while i < n:
        if depth == 0 and src[i : i + 2] == "--":
            while i < n and src[i] != "\n":
                i += 1
        elif src[i : i + 2] == "/-":
            depth += 1
            i += 2
        elif depth > 0 and src[i : i + 2] == "-/":
            depth -= 1
            i += 2
        else:
            if depth == 0:
                out.append(src[i])
            i += 1
    return "".join(out)


def main() -> int:
    # 1. Check Challenge.lean hash unchanged since Gate 3A
    chal_path = LEAN_DIR / "Challenge.lean"
    got_sha = hashlib.sha256(chal_path.read_bytes()).hexdigest()
    assert got_sha == LOCKED_CHALLENGE_SHA256, (
        f"Challenge.lean hash DRIFT! expected {LOCKED_CHALLENGE_SHA256}, got {got_sha}"
    )
    print(f"[VERIFIED] Challenge.lean SHA-256 unchanged since Gate 3A: {got_sha}")

    # 2. Static scan of every .lean source file
    lean_files = sorted(
        p for p in LEAN_DIR.rglob("*.lean")
        if ".lake" not in p.parts and p.name != "lakefile.lean"
    )
    assert len(lean_files) == 7, f"Expected 7 Lean files, found {len(lean_files)}: {lean_files}"
    for f in lean_files:
        stripped = strip_comments(f.read_text(encoding="utf-8"))
        for pat, label in FORBIDDEN_TOKENS:
            if f.name == "Challenge.lean" and label == "sorry":
                # Exactly 1 sorry expected in Challenge.lean
                matches = list(re.finditer(pat, stripped))
                assert len(matches) == 1, f"Challenge.lean expected 1 sorry, got {len(matches)}"
                continue
            matches = list(re.finditer(pat, stripped))
            assert not matches, f"FORBIDDEN token {label} in {f}: {matches}"
    print(f"[VERIFIED] Independent static scan clean across all {len(lean_files)} .lean files.")

    # 3. Kernel Expr-equality and exhaustive 6-module axiom scan
    env = os.environ.copy()
    env["PATH"] = f"{pathlib.Path.home() / '.elan' / 'bin'}:{env.get('PATH', '')}"
    with tempfile.NamedTemporaryFile(mode="w", suffix=".lean", delete=True) as tf:
        tf.write(LEAN_AUDIT_SCRIPT)
        tf.flush()
        proc = subprocess.run(
            ["lake", "env", "lean", "--run", tf.name],
            cwd=str(LEAN_DIR),
            text=True,
            capture_output=True,
            env=env,
        )
    if proc.stdout:
        print(proc.stdout, end="")
    if proc.stderr:
        print(proc.stderr, file=sys.stderr, end="")
    assert proc.returncode == 0, f"Kernel audit failed with exit {proc.returncode}"
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
