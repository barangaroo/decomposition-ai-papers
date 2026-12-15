#!/usr/bin/env python3
"""Static cleanliness audit for Lean 4 files (no sorry, admit, axiom, set_option, metaprogramming)."""
import pathlib
import re
import sys

FORBIDDEN = [
    (r"\bsorry\b", "sorry"),
    (r"\badmit\b", "admit"),
    (r"\baxiom\b", "axiom"),
    (r"\bnative_decide\b", "native_decide"),
    (r"\bset_option\b", "set_option"),
    (r"#eval\b", "#eval"),
    (r"\brun_cmd\b", "run_cmd"),
    (r"\bimplemented_by\b", "implemented_by"),
    (r"\bextern\b", "extern"),
    (r"\bunsafe\b", "unsafe"),
    (r"\bmacro\b", "macro"),
    (r"\bmacro_rules\b", "macro_rules"),
    (r"\bsyntax\b", "syntax"),
    (r"\belab\b", "elab"),
    (r"\bterm_elab\b", "term_elab"),
    (r"\bcommand_elab\b", "command_elab"),
    (r"\binitialize\b", "initialize"),
    (r"\bimport\s+Lean\b", "import Lean"),
]


def strip_comments(src: str) -> str:
    out = []
    i = 0
    n = len(src)
    depth = 0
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


def check_file(path: pathlib.Path, allow_sorry: bool = False) -> list[str]:
    text = strip_comments(path.read_text(encoding="utf-8"))
    hits = []
    for pat, label in FORBIDDEN:
        if allow_sorry and label == "sorry":
            continue
        for m in re.finditer(pat, text):
            line_no = text.count("\n", 0, m.start()) + 1
            hits.append(f"{path}:{line_no}: forbidden token `{label}`")
    return hits


def collect_files(target: pathlib.Path) -> list[pathlib.Path]:
    if target.is_file():
        return [target] if target.suffix == ".lean" else []
    if target.is_dir():
        return sorted(
            p for p in target.rglob("*.lean")
            if ".lake" not in p.parts and p.name != "lakefile.lean"
        )
    return []


def main() -> int:
    targets = [pathlib.Path(a) for a in sys.argv[1:]] if len(sys.argv) > 1 else [pathlib.Path(".")]
    files = []
    for t in targets:
        files.extend(collect_files(t))
    files = sorted(set(files))
    if len(files) == 0:
        print("FAILED: 0 Lean files matched the given path(s).")
        return 1
    all_hits = []
    total_lines = 0
    non_comment_lines = 0
    for f in files:
        allow_sorry = f.name == "Challenge.lean"
        all_hits.extend(check_file(f, allow_sorry=allow_sorry))
        raw = f.read_text(encoding="utf-8")
        stripped = strip_comments(raw)
        total_lines += len(raw.splitlines())
        non_comment_lines += sum(1 for ln in stripped.splitlines() if ln.strip())
    if all_hits:
        for h in all_hits:
            print(h)
        print(f"FAILED: {len(all_hits)} forbidden token(s) found.")
        return 1
    print(f"CLEAN: {len(files)} files, {total_lines} total lines, {non_comment_lines} non-comment lines.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
