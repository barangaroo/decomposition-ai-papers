#!/usr/bin/env python3
"""Print the statements (signature up to the proof's `:=`) of the 89 declarations of verify.DECLS as
Markdown code blocks. The build puts this output into Appendix A of the paper, and verify.py
checks that the paper contains each block verbatim."""
import importlib.util
import re
from pathlib import Path

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

HERE = Path(__file__).resolve().parent


def load_verify():
    spec = importlib.util.spec_from_file_location("verify_mod", HERE / "verify.py")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def statement_end(t, start):
    """Index of the `:=` that starts the proof: `:= by`, or `:=` followed by a newline and a
    term indented by exactly two spaces. (`let x := ...` inside a statement is indented deeper.)"""
    m = re.compile(r":=(?= by\b|\n  \S)").search(t, start)
    assert m, start
    return m.start()


def statements(lean_dir, decls):
    out = []
    files = sorted((lean_dir / "Solution").rglob("*.lean"))
    for d in decls:
        short = d.rsplit(".", 1)[1]
        found = None
        for f in files:
            t = f.read_text(encoding="utf-8")
            m = re.search(r"^theorem " + re.escape(short) + r"\b", t, re.M)
            if m:
                j = statement_end(t, m.start())
                nxt = re.compile(r"^(theorem|lemma|def|/--|private|@\[)", re.M).search(t, m.end())
                assert nxt is None or j < nxt.start(), d
                found = (f.relative_to(lean_dir / "Solution").as_posix(), t[m.start():j].rstrip())
                break
        assert found, d
        out.append((d,) + found)
    return out


def markdown(lean_dir, decls):
    parts = []
    for d, fname, stmt in statements(lean_dir, decls):
        ns, short = d.rsplit(".", 1)
        parts.append(f"**`{short}`**\\\n`Solution/{fname}`\n\n```\n{stmt}\n```\n")
    return "\n".join(parts)


if __name__ == "__main__":
    V = load_verify()
    print(markdown(HERE.parent / "lean", V.DECLS))
