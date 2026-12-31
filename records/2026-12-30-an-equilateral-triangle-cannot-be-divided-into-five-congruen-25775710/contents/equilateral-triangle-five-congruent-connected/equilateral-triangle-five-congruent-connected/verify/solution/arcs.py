"""Verify the angle-only prerequisites again using integer arc endpoints."""

import argparse
import json
import os
import resource
import shutil
import subprocess as sp
import sys
import tempfile
from collections import Counter
from hashlib import sha256
from pathlib import Path

if not __debug__:
    raise RuntimeError("Assertions are required")
sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "turn"))
from specialize import install

GROUPS = (*range(6), *range(36, 42))
CLI = {"cyclic": (0, 0), "swap": (3, 0), **{"turn-" + str(n): (2, n) for n in GROUPS}}


def build(source, work, sanitize=False):
    mode = "on" if source.stem == "generate" else "off"
    flags = ["-O3", "-std=c++20", "-I/opt/homebrew/include", "-ffp-contract=" + mode]
    if sanitize:
        flags += ["-fsanitize=undefined", "-fno-sanitize-recover=undefined"]
    compiler = os.environ.get("CXX", shutil.which("clang++") or "c++")
    binary = Path(work) / source.stem
    sp.run([compiler, *flags, source, "-o", binary], check=True)
    return binary


def pairs(data):
    w = data.split()
    assert len(w) == 2 * len(set(w[::2]))
    return Counter({k: int(n) for k, n in zip(w[::2], w[1::2])})


def compare(p, counts):
    q = pairs(counts)
    assert (p["roots"], p["leaves"], p["H"], p["S"]) == (
        q["roots"],
        q["leaves"],
        q["cuts"],
        q["angle_splits"],
    )
    assert p["A"] + p["D"] + p["Q"] == q["restrictions"]
    assert sum(p[c] for c in "YGBLWTCEVF") == p["leaves"]


def small(check, mutate):
    data = sp.check_output(["zstd", "-qdc", ROOT / "turn/sample.zst"])
    assert (
        sha256(data).hexdigest()
        == "5d2a4810f1ea89960c283d9ea19d5d44a25255f2d208060b9f31bd8b9fa77f96"
    )
    if mutate:
        bad = data.replace(b"D02 11568 ", b"D02 1 ", 1)
        assert data != bad
        data = bad
    ans = sp.check_output([check, "2", "0", "48", "48"], input=data).decode()
    compare(
        pairs(ans), "roots 1 leaves 25334 cuts 24637 restrictions 1791 angle_splits 696"
    )
    print("Angle sample", ans.strip(), flush=True)


def repeat(check, folder, names, work):
    if not names:
        return Counter()
    root = ROOT / folder
    records = json.loads((root / "streams.json").read_text())
    total = Counter()
    generator = None
    for name in names:
        entry = records[name]
        cache = root / "certificates" / (name + ".zst")
        if cache.is_file():
            cmd = ["zstd", "-qdc", cache]
            infile = None
        else:
            if generator is None:
                base = root
                if folder == "turn":
                    install(work)
                    base = Path(work)
                generator = build(base / "generate.cpp", work)
            cmd = [generator]
            infile = (root / (name + ".plan")).open("rb")
        key = sha256()
        with (
            sp.Popen(cmd, stdin=infile, stdout=sp.PIPE) as src,
            sp.Popen(
                [check, *map(str, CLI[name])], stdin=sp.PIPE, stdout=sp.PIPE
            ) as proc,
        ):
            while buf := src.stdout.read(1 << 20):
                key.update(buf)
                proc.stdin.write(buf)
            proc.stdin.close()
            assert src.wait() == 0 and key.hexdigest() == entry["sha256"]
            ans = proc.stdout.read().decode()
            assert proc.wait() == 0
        if infile:
            infile.close()
        print(name, ans.strip(), flush=True)
        got = pairs(ans)
        compare(got, entry["counts"].split(" ", 2)[2])
        total.update(got)
    return total


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    group = cli.add_mutually_exclusive_group()
    group.add_argument("--all", action="store_true")
    group.add_argument("--mutate", action="store_true")
    group.add_argument("--keys", nargs="+", choices=list(CLI))
    cli.add_argument("--sanitize", action="store_true")
    opt = cli.parse_args()
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    with tempfile.TemporaryDirectory() as work:
        check = build(HERE / "arcs.cpp", work, opt.sanitize)
        small(check, opt.mutate)
        if not (opt.all or opt.keys):
            return
        names = list(CLI) if opt.all else opt.keys
        assert len(set(names)) == len(names)
        tot = Counter()
        for folder in ("cover", "turn"):
            sel = [n for n in names if n.startswith("turn") == (folder == "turn")]
            tot.update(repeat(check, folder, sel, work))
        if opt.all:
            assert tot["roots"] == 65700
        print("Total", dict(tot), flush=True)


if __name__ == "__main__":
    main()
