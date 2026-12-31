"""Two exact checks of the coupled-turn exclusion. --full is the proof replay."""

import argparse
import hashlib
import importlib.util
import os
from pathlib import Path
import re
import resource
import shutil
import subprocess as sp
import sys
import tempfile

if not __debug__:
    raise RuntimeError("Assertions must be enabled")
sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
SHA = "a40e477ea6de5470e146973d1bc8fef27837bcb5cbd7fc0401928d81aff4477a"
FULL = "one tangent roots 1 leaves 271885 vertex_tests 61135538 cuts 271884 empty 0 depth 110"


def base():
    src = importlib.util.spec_from_file_location(
        "tangent_replay", HERE.parent / "tangent" / "verify.py"
    )
    tangent = importlib.util.module_from_spec(src)
    src.loader.exec_module(tangent)
    tangent.base()
    # The scalar inequality used in a pairing. Check both signs on a grid.
    # The derivation in PROOF.md works for all real weights and angles.
    for c in range(7):
        for a in range(c + 1):
            for b in range(7):
                for x in range(6):
                    for y in range(6):
                        h = min(x, y)
                        d = max(0, a - b)
                        assert x * a - y * b <= (x - h) * c + h * d <= x * c


def build(folder, name, full, sanitize):
    path = HERE / (name + ".cpp")
    if not full:
        # Stop after the first 1,000 complete terminal tests. Only the quick
        # check inserts this stop. The full replay uses the source unmodified.
        src = path.read_text()
        assert src.count("++leaves;") == 1
        counter = "checked" if name == "check" else "points"
        halt = (
            'if (leaves==1000) { cout << "prefix 1000 vertex_tests " << '
            + counter
            + " << endl; exit(0); }\n            ++leaves;"
        )
        path = Path(folder) / (name + ".cpp")
        path.write_text(src.replace("++leaves;", halt))
    binary = Path(folder) / name
    compiler = os.environ.get("CXX", shutil.which("clang++") or "c++")
    flags = [
        "-O3",
        "-std=c++20",
        "-I/opt/homebrew/include",
        "-Wno-unqualified-std-cast-call",
    ]
    if sanitize:
        flags += ["-fsanitize=undefined", "-fno-sanitize-recover=undefined"]
    sp.run([compiler, *flags, str(path), "-o", str(binary)], check=True)
    return [binary, "--one"]


def changes(u):
    yield re.sub(rb"(?m)^[TW][^\n]+", b"T0a", u, count=1)
    yield re.sub(rb"(?m)^H .*", b"H" + b" 0" * 9, u, count=1)
    yield u.replace(b"14000 143", b"14001 143", 1)
    yield u.replace(b"14000 143", b"14000 144", 1)
    yield u.replace(b"2 5 -1 1", b"2 5 1 1", 1)
    yield u.partition(b"\n")[0] + b"\nE\n"


def main():
    p = argparse.ArgumentParser()
    g = p.add_mutually_exclusive_group()
    for opt in ("base", "stress", "full", "mutate"):
        g.add_argument("--" + opt, action="store_true")
    p.add_argument("--sanitize", action="store_true")
    args = p.parse_args()
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    base()
    if args.base:
        print("Three-piece, differential and pairing controls passed")
        return
    data = sp.check_output(["zstd", "-dqc", str(HERE / "corner.zst")])
    assert hashlib.sha256(data).hexdigest() == SHA
    answers = []
    with tempfile.TemporaryDirectory() as td:
        for name in ("check", "audit"):
            cli = build(td, name, args.full, args.sanitize)
            if args.stress:
                for i, bad in enumerate(changes(data)):
                    assert bad != data
                    t = sp.run(cli, input=bad, capture_output=True)
                    assert t.returncode != 0 and not t.stdout
                print(name, "rejected", i + 1, "alterations", flush=True)
            stream = next(changes(data)) if args.mutate else data
            run = sp.run(cli, input=stream, capture_output=True)
            assert run.returncode == 0, run.stderr.decode()
            ans = run.stdout.decode().strip()
            if args.full:
                assert ans == FULL
            else:
                assert re.fullmatch("prefix 1000 vertex_tests [0-9]+", ans), ans
                assert int(ans.split()[-1]) == 256834
            answers.append(ans)
            print(name, ans, flush=True)
    assert answers[0] == answers[1]


if __name__ == "__main__":
    main()
