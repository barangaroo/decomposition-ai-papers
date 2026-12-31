"""Exact replay of the different-tip case with two copies related by a 120 degree turn."""

import argparse
import importlib.util
import json
import re
import resource
import subprocess as sp
import sys
import tempfile
from fractions import Fraction
from hashlib import sha256
from pathlib import Path

if not __debug__:
    raise RuntimeError("Run with assertions on")
sys.dont_write_bytecode = True
from specialize import COMMON, HERE, install

src = importlib.util.spec_from_file_location("common_replay", COMMON / "verify.py")
common = importlib.util.module_from_spec(src)
src.loader.exec_module(common)

GROUPS = (*range(6), *range(36, 42))
SAMPLE = "5d2a4810f1ea89960c283d9ea19d5d44a25255f2d208060b9f31bd8b9fa77f96"
COUNTS = "single turn roots 1 leaves 25334 vertex_tests 1172426 cuts 24637 restrictions 1791 angle_splits 696"


def base():
    common.base()
    # Each cyclic sector can be taken as the prototype for the three-piece example.
    for k in range(1, 10):
        for x in range(k + 1):
            for y in range(k + 1 - x):
                a = Fraction(k - x - y, k)
                b = Fraction(x, k)
                c = Fraction(y, k)
                orbit = [(a, b, c), (c, a, b), (b, c, a)]
                assert sum(z < min(x, y) for x, y, z in orbit) <= 1
                assert any(z <= min(x, y) for x, y, z in orbit)
    assert len(GROUPS) * sum(72 - i for i in range(72)) == 31536


def changes(u):
    yield re.sub(rb"(?m)^G[0-9]+ .*", b"G021 1 365", u, count=1)
    yield re.sub(rb"(?m)^G[0-9]+ .*", b"G021 11569 1", u, count=1)
    yield u.replace(b"D02 11568", b"D02 0", 1)
    yield re.sub(rb"(?m)^A\S+ .*", b"A0a -1 0 0 0 0 0 0", u, count=1)
    yield re.sub(rb"(?m)^H .*", b"H 0 0 0 0 0 0 0", u, count=1)
    yield re.sub(rb"(?m)^T\S+", b"T0a", u, count=1)
    yield u.replace(b"S0\n", b"S3\n", 1)
    yield u.replace(b" 48 1 ", b" 47 1 ", 1)
    yield u.partition(b"\n")[0] + b"\nE\n"
    yield u.rstrip().rsplit(b"\n", 1)[0] + b"\n"
    yield u + b"E\n"


def sample(programs, args):
    block = sp.check_output(["zstd", "-qdc", str(HERE / "sample.zst")])
    assert sha256(block).hexdigest() == SAMPLE
    for prog in programs:
        cli = [prog, "turn", "0", "48", "48"]
        if args.stress:
            for i, bad in enumerate(changes(block)):
                assert bad != block
                attempt = sp.run(cli, input=bad, capture_output=True, check=False)
                assert attempt.returncode != 0 and not attempt.stdout, (
                    i,
                    attempt.stdout,
                )
            print(prog.name, "rejected", i + 1, "alterations", flush=True)
        data = next(changes(block)) if args.mutate else block
        r = sp.run(cli, input=data, capture_output=True, check=False)
        assert r.returncode == 0, r.stderr.decode()
        assert r.stdout.decode().strip() == COUNTS, r.stdout
        print(prog.name, COUNTS, flush=True)


def main():
    p = argparse.ArgumentParser()
    choice = p.add_mutually_exclusive_group()
    for opt in ("base", "stress", "mutate", "full"):
        choice.add_argument("--" + opt, action="store_true")
    choice.add_argument("--group", type=int, choices=GROUPS)
    p.add_argument("--regenerate", action="store_true")
    p.add_argument("--alternate", action="store_true")
    p.add_argument("--sanitize", action="store_true")
    args = p.parse_args()
    if (args.regenerate or args.alternate) and not args.full and args.group is None:
        p.error("Regeneration options require --group or --full")
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    base()
    if args.base:
        print("Half-triangle and cyclic three-piece controls passed")
        return
    with tempfile.TemporaryDirectory() as td:
        install(td)
        common.HERE = Path(td)
        programs = [
            common.compile_one(s, td, args.sanitize) for s in ("verify", "recheck")
        ]
        if args.full or args.group is not None:
            manifest = json.loads((HERE / "streams.json").read_text())
            ids = GROUPS if args.full else [args.group]
            if args.full:
                assert list(manifest) == [f"turn-{j}" for j in GROUPS]
            entries = {f"turn-{j}": manifest[f"turn-{j}"] for j in ids}
            assert [v["args"] for v in entries.values()] == [
                ["turn", str(j)] for j in ids
            ]
            common.replay(td, programs, entries, HERE, args.regenerate, args.alternate)
        else:
            sample(programs, args)


if __name__ == "__main__":
    main()
