"""Replay the local corner exclusion. Run with --full for all signs and both checks."""

import argparse
import hashlib
import os
from pathlib import Path
import re
import resource
import shutil
import subprocess as sp
import tempfile
from fractions import Fraction as F

if not __debug__:
    raise RuntimeError("Assertions must be enabled")
HERE = Path(__file__).resolve().parent
SHA = "3ba0d56de1f14f43eb2edb28b80167a66105deb7afef835a448567d9217e66db"
SMALL = "one tangent roots 1 leaves 4440 vertex_tests 844996 cuts 4439 empty 0 depth 63"
FULL = "full tangent roots 12 leaves 253082 vertex_tests 54685387 cuts 253070 empty 0 depth 98"


def base():
    # A calibrated positive covering. The three open sectors from O to
    # consecutive vertices are disjoint, and the closures partition T by
    # the index of a smallest barycentric coordinate.
    def turn(v):
        return v[2], v[0], v[1]

    for n in range(1, 10):
        for i in range(n + 1):
            for j in range(n - i + 1):
                x = (F(i, n), F(j, n), F(n - i - j, n))
                ims = (x, turn(x), turn(turn(x)))
                assert turn(ims[2]) == x
                assert any(c <= min(a, b) for a, b, c in ims)
                assert sum(c < min(a, b) for a, b, c in ims) <= 1
                for a, b, c in ims:
                    if c <= min(a, b):
                        assert (
                            min(a - c, b - c, 3 * c) >= 0 and a - c + b - c + 3 * c == 1
                        )

    # The linear operator J of the proof squares to -3 on displacements.
    def skew(v):
        return tuple(v[(i - 1) % 3] - v[(i + 1) % 3] for i in range(3))

    for a in range(-4, 5):
        for b in range(-4, 5):
            v = (-a - b, a, b)
            assert skew(skew(v)) == tuple(-3 * x for x in v)
            t = sum(x * x for x in v) // 2
            assert 3 * max(map(abs, v)) ** 2 <= 4 * t <= 4 * max(map(abs, v)) ** 2
    assert F(1734, 1000) ** 2 > 3


def certificate():
    data = sp.check_output(["zstd", "-dqc", str(HERE / "corner.zst")])
    assert hashlib.sha256(data).hexdigest() == SHA
    return data


def build(name, folder):
    dest = Path(folder) / name
    compiler = os.environ.get("CXX", shutil.which("clang++") or "c++")
    sp.run(
        [
            compiler,
            "-O3",
            "-std=c++20",
            "-Wno-unqualified-std-cast-call",
            "-I/opt/homebrew/include",
            str(HERE / (name + ".cpp")),
            "-o",
            str(dest),
        ],
        check=True,
    )
    return dest


def controls(s):
    yield re.sub(rb"(?m)^[TW][^\n]+", b"T0a", s, count=1)
    yield re.sub(rb"(?m)^H .*", b"H 0 0 0 0 0 0 0 0 0", s, count=1)
    yield s.replace(b"13500 180", b"13501 180", 1)
    yield s.partition(b"\n")[0] + b"\nE\n"


def main():
    args = argparse.ArgumentParser()
    group = args.add_mutually_exclusive_group()
    for opt in ["full", "stress", "base", "mutate"]:
        group.add_argument("--" + opt, action="store_true")
    cfg = args.parse_args()
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    base()
    if cfg.base:
        print("Three rotated sectors and skew operator controls passed")
        return
    data = certificate()
    start = data.index(b"R 2 4 1 -1 ")
    one = data[start : data.index(b"\nR ", start) + 1]
    if cfg.mutate:
        one = next(controls(one))
    with tempfile.TemporaryDirectory() as td:
        for name in ["check", "audit"]:
            bin = build(name, td)
            if cfg.stress:
                for bad in controls(one):
                    assert bad != one
                    attempt = sp.run([bin, "--one"], input=bad, capture_output=True)
                    assert attempt.returncode != 0 and not attempt.stdout
                print(name, "rejected four alterations")
            command = [bin] if cfg.full else [bin, "--one"]
            run = sp.run(command, input=data if cfg.full else one, capture_output=True)
            assert run.returncode == 0, run.stderr.decode()
            out = run.stdout.decode().strip()
            assert out == (FULL if cfg.full else SMALL), out
            print(name, out, flush=True)


if __name__ == "__main__":
    main()
