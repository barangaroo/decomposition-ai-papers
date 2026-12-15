#!/usr/bin/env python3
"""Verify exact verbatim match between Circles15 Lean definitions/theorems and
FormalConjectures/Wikipedia/SquarePacking.lean (without modifying formal-conjectures).
"""
from __future__ import annotations

import pathlib
import re
import sys


def strip_lean_comments(src: str) -> str:
    out: list[str] = []
    i = 0
    n = len(src)
    depth = 0
    while i < n:
        if depth == 0 and src[i : i + 2] == "--":
            j = src.find("\n", i)
            if j == -1:
                break
            out.append("\n")
            i = j + 1
        elif src[i : i + 2] == "/-":
            depth += 1
            i += 2
        elif depth > 0 and src[i : i + 2] == "-/":
            depth -= 1
            i += 2
        elif depth == 0:
            out.append(src[i])
            i += 1
        else:
            i += 1
    assert depth == 0, "Unclosed Lean block comment"
    return "".join(out)


def norm_ws(s: str) -> str:
    return re.sub(r"\s+", " ", s).strip()


def extract_decl(src: str, header_re: str, stop_re: str) -> str:
    m = re.search(header_re, src, re.S)
    assert m is not None, f"Could not find declaration matching {header_re!r}"
    rest = src[m.start() :]
    m2 = re.search(stop_re, rest, re.S)
    assert m2 is not None, f"Could not find stop pattern {stop_re!r} after {header_re!r}"
    return norm_ws(rest[: m2.start()])


def main() -> int:
    camp = pathlib.Path(__file__).resolve().parent.parent
    root = camp.parent.parent.parent
    import os
    fc_root = pathlib.Path(os.environ.get("FC_ROOT") or (
        root / "01_LITERATURE/ai-lab-proofs/lab-repos/google-deepmind/formal-conjectures"))
    fc_path = fc_root / "FormalConjectures/Wikipedia/SquarePacking.lean"
    defs_path = camp / "lean/Circles15/Defs.lean"
    main_path = camp / "lean/Circles15/Main.lean"

    fc_src = strip_lean_comments(fc_path.read_text(encoding="utf-8"))
    defs_src = strip_lean_comments(defs_path.read_text(encoding="utf-8"))
    main_src = strip_lean_comments(main_path.read_text(encoding="utf-8"))

    checks = [
        (
            "Circle",
            extract_decl(fc_src, r"\bdef Circle\b", r"\bdef UnitCircle\b"),
            extract_decl(defs_src, r"\bdef Circle\b", r"\bdef UnitCircle\b"),
        ),
        (
            "UnitCircle",
            extract_decl(fc_src, r"\bdef UnitCircle\b", r"\bstructure Packing\b"),
            extract_decl(defs_src, r"\bdef UnitCircle\b", r"\bstructure Packing\b"),
        ),
        (
            "Packing",
            extract_decl(fc_src, r"\bstructure Packing\b", r"@\[category test|\btheorem circle_zero\b"),
            extract_decl(defs_src, r"\bstructure Packing\b", r"\bnoncomputable def least_fifteen"),
        ),
        (
            "fifteen_circle_packing_in_circle_bound",
            extract_decl(fc_src, r"\btheorem fifteen_circle_packing_in_circle_bound\b", r":="),
            extract_decl(main_src, r"\btheorem fifteen_circle_packing_in_circle_bound\b", r":="),
        ),
        (
            "least_fifteen_circle_packing_in_circle",
            extract_decl(fc_src, r"\btheorem least_fifteen_circle_packing_in_circle\b", r":="),
            extract_decl(main_src, r"\btheorem least_fifteen_circle_packing_in_circle\b", r":="),
        ),
    ]

    for name, expected, actual in checks:
        assert expected == actual, (
            f"MISMATCH on {name}:\n  SquarePacking.lean: {expected!r}\n  Circles15:          {actual!r}"
        )
        print(f"MATCH {name}: {actual}")

    print("PASS: All 5 definitions/theorems match FormalConjectures/Wikipedia/SquarePacking.lean verbatim.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
