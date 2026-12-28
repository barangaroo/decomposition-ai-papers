#!/usr/bin/env python3
"""Check the upstream statements cited in the paper at their pinned locations.

1. Always: SHA-256 of ../lean/TripodExtract.lean and the line of `theorem sharp_tripod`.
2. If the environment variable OPENAI_MATH_DIR points to a clone of openai/math at commit
   25d68c071b4859f800ddbe07a3d51f37830104d2: the commit, and each cited label or declaration at
   the cited file and line (manuscripts of the two circuit lower bound preprints and the Lean
   files behind the tripod atlas). Without OPENAI_MATH_DIR this stage prints SKIPPED.

This checks that each cited statement is where the paper says it is. It does not check the
upstream proofs.
"""
import hashlib
import os
import subprocess
import sys

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

HERE = os.path.dirname(os.path.abspath(__file__))
COMMIT = "25d68c071b4859f800ddbe07a3d51f37830104d2"
LEAN_SHA = "61604ceb67e6e5ae433f618612d0aaae32df84a6636c4f2d7ece1517b35a03aa"
HC = "preprints/Circuit-lower-bounds-for-Hamiltonian-cycle-and-the-permanent-November-24-2026/build/"
PT = "preprints/Paths-trees-and-grids-separate-Valiants-hierarchy-November-24-2026/build/"
ME = "lean/OAI/LinearAlgebra/MatrixExponent/"
ANCHORS = [
    (HC + "intro.tex", 22, r"\label{thm:main}"),
    (HC + "intro.tex", 42, "degree-component border size"),
    (HC + "intro.tex", 131, "admits ports"),
    (HC + "comparison.tex", 15, r"\label{thm:lowdegree}"),
    (HC + "comparison.tex", 26, "computable in time polynomial in $w$, uniformly in $d$"),
    (HC + "comparison.tex", 29, r"\label{cor:variable-budget}"),
    (HC + "comparison.tex", 240, r"\label{eq:vnphard}"),
    (HC + "comparison.tex", 298, r"\label{cor:sparse-support}"),
    (HC + "gadgets.tex", 12, r"\label{gadget:verifier}"),
    (HC + "gadgets.tex", 15, "Each variable labels a single arc"),
    (HC + "model.tex", 3, "admitting ports"),
    (HC + "model.tex", 90, r"\label{thm:stretch}"),
    (PT + "intro.tex", 40, r"\label{thm:main}"),
    (PT + "grid.tex", 11, r"\label{thm:grid}"),
    (PT + "models.tex", 11, "logarithms have base two"),
    (PT + "models.tex", 59, "is homogeneous of degree"),
    (ME + "Prices/Chord.lean", 408, "theorem move_cost"),
    (ME + "Prices/Chord.lean", 445, "theorem collapsed"),
    (ME + "Rectangle/Rows.lean", 122, "def dStar"),
    (ME + "FieldFormula.lean", 12, "theorem omega_eq"),
]


def check_line(path, lineno, needle):
    with open(path, encoding="utf-8") as fh:
        lines = fh.read().splitlines()
    assert 1 <= lineno <= len(lines), (path, lineno)
    assert needle in lines[lineno - 1], f"{path}:{lineno}: expected {needle!r}"


def main():
    lean = os.path.join(HERE, "..", "lean", "TripodExtract.lean")
    with open(lean, "rb") as fh:
        h = hashlib.sha256(fh.read()).hexdigest()
    assert h == LEAN_SHA, h
    check_line(lean, 151, "theorem sharp_tripod (p : ℕ) [Fact p.Prime] :")
    print(f"lean/TripodExtract.lean: SHA-256 {h[:16]}..., sharp_tripod at line 151 (only hypothesis [Fact p.Prime])")
    oai = os.environ.get("OPENAI_MATH_DIR")
    if not oai:
        print(f"SKIPPED: set OPENAI_MATH_DIR to a clone of openai/math at {COMMIT} to check {len(ANCHORS)} upstream anchors")
        return 0
    head = subprocess.check_output(["git", "-C", oai, "rev-parse", "HEAD"], text=True).strip()
    assert head == COMMIT, head
    for rel, lineno, needle in ANCHORS:
        check_line(os.path.join(oai, rel), lineno, needle)
    # a deliberately wrong anchor must be rejected
    try:
        check_line(os.path.join(oai, ANCHORS[0][0]), ANCHORS[0][1], "NO SUCH LABEL")
        raise SystemExit("false anchor accepted")
    except AssertionError:
        pass
    print(f"UPSTREAM ANCHORS OK: openai/math@{COMMIT[:12]}, {len(ANCHORS)}/{len(ANCHORS)} anchors at the cited lines; 1 false anchor rejected")
    return 0


if __name__ == "__main__":
    sys.exit(main())
