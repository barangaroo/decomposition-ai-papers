#!/usr/bin/env python3
"""Run the Lean build and assert the axiom audit.

Usage (from the archive root, with Lean's `lake` on PATH and Mathlib available to the project):

    python3 verify/check_lean_audit.py            # runs `lake build` in lean/ and checks its output
    python3 verify/check_lean_audit.py --log FILE # checks a saved build log instead of building

What it asserts (the script exits with a non-zero status if any assertion fails):
  1. No Lean source file in lean/ contains the tokens sorry, admit, axiom, native_decide, unsafe,
     implemented_by or extern (as whole words).
  2. `lake build` exits with status 0 and prints "Build completed successfully".
  3. The build output contains no warning or error line and no mention of sorryAx.
  4. For each of the 15 theorems listed in lean/Audit.lean, the build output contains exactly one
     `#print axioms` line, and that line lists exactly [propext, Classical.choice, Quot.sound].

What it does not check: that the Lean statements say what the paper says (that is a matter of
reading them; see Section 8 of the paper), and the correctness of Lean's kernel and of Mathlib.
Standard library only.
"""
import os
import re
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
LEAN_DIR = os.path.join(ROOT, "lean")
NAMESPACE = "CompactAbelianHaralambis"
EXPECTED_AXIOMS = "[propext, Classical.choice, Quot.sound]"
THEOREMS = [
    "sharpness_ZMod8",
    "exists_balanced_signs",
    "finite_two_generator_eq_kappa",
    "steppedTorus_local_bound",
    "steppedTorus_window_bound",
    "cyl3b_local_bound",
    "cyl3b_window_bound",
    "subcase3c_window_bound",
    "torsion_kappa_attained_rational",
    "torsion_exists_optimal_periodic",
    "torsion_haralambis_window_bound",
    "torsion_haralambis_folner_main",
    "rank_zero_three_diff",
    "rank_one_three_diff",
    "example_Z_ZMod5",
]
FORBIDDEN = re.compile(r"\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern)\b")


def check_sources():
    files = sorted(f for f in os.listdir(LEAN_DIR) if f.endswith(".lean"))
    assert len(files) == 7, f"expected 7 Lean files, found {files}"
    total = 0
    for name in files:
        with open(os.path.join(LEAN_DIR, name), encoding="utf-8") as fh:
            for lineno, line in enumerate(fh, 1):
                total += 1
                m = FORBIDDEN.search(line)
                assert m is None, f"forbidden token {m.group(1)!r} at {name}:{lineno}"
    audited = open(os.path.join(LEAN_DIR, "Audit.lean"), encoding="utf-8").read()
    listed = re.findall(r"^#print axioms " + NAMESPACE + r"\.(\w+)\s*$", audited, flags=re.M)
    assert listed == THEOREMS, f"Audit.lean lists {listed}"
    return len(files), total


def check_log(text, returncode):
    assert returncode == 0, f"lake build exited with status {returncode}"
    assert "Build completed successfully" in text, "no 'Build completed successfully' line"
    for line in text.splitlines():
        low = line.lower()
        assert not low.startswith("warning") and "warning:" not in low, f"warning line: {line}"
        assert not low.startswith("error") and "error:" not in low, f"error line: {line}"
        assert "sorryAx" not in line, f"sorryAx in: {line}"
    for name in THEOREMS:
        full = f"'{NAMESPACE}.{name}' depends on axioms: "
        hits = [ln for ln in text.splitlines() if full in ln]
        assert len(hits) == 1, f"{name}: expected one '#print axioms' line, found {len(hits)}"
        axioms = hits[0].split(full, 1)[1].strip()
        assert axioms == EXPECTED_AXIOMS, f"{name}: axioms are {axioms}"


def main():
    nfiles, nlines = check_sources()
    if len(sys.argv) == 3 and sys.argv[1] == "--log":
        text = open(sys.argv[2], encoding="utf-8").read()
        m = re.search(r"^exit=(\d+)", text, flags=re.M)
        assert m is not None, "saved log has no 'exit=<status>' line"
        returncode = int(m.group(1))
    else:
        assert len(sys.argv) == 1, __doc__
        proc = subprocess.run(["lake", "build"], cwd=LEAN_DIR, stdout=subprocess.PIPE,
                              stderr=subprocess.STDOUT, universal_newlines=True)
        text, returncode = proc.stdout, proc.returncode
        sys.stdout.write(text)
    check_log(text, returncode)
    print(f"LEAN AUDIT OK: {nfiles} files, {nlines} lines, no forbidden tokens; build status 0; "
          f"{len(THEOREMS)} audited theorems, each depending only on {EXPECTED_AXIOMS}.")


if __name__ == "__main__":
    main()
