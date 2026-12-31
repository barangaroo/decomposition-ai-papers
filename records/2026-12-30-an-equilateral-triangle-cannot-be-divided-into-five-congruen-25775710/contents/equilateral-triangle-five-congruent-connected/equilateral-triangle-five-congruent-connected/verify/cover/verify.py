"""Exact replays of continuous angular and translation covers for the triangle problem."""

import argparse
from fractions import Fraction as F
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import resource
import shutil
import subprocess as sp
import tempfile

if not __debug__:
    raise RuntimeError("Run with assertions on")

HERE = Path(__file__).resolve().parent
SAMPLE = (
    (
        ["cyclic", "0", "0", "36"],
        "4a04b86be4629f8c8749e097fda9bae2ba168244997497a7af26904c36e1c359",
        "single cyclic roots 1 leaves 573 vertex_tests 8204 cuts 515 restrictions 267 angle_splits 55",
    ),
    (
        ["swap", "0", "0", "0"],
        "da6c3826a783145bf1aeb0ea6eab71f7b9dfa58f7c25147176055b4dcc2788d5",
        "single swap roots 1 leaves 4621 vertex_tests 259499 cuts 4598 restrictions 366 angle_splits 22",
    ),
)


def base():
    # Known positive instance. Copies of the half-triangle 2x+y <= 1 via I,F.
    def reflect(x, y):
        return 1 - x - y, y

    def side(x, y):
        return 1 - 2 * x - y

    def norm2(x, y):
        return x * x + x * y + y * y

    for n in range(1, 12):
        for i in range(n + 1):
            for j in range(n + 1 - i):
                x, y = F(i, n), F(j, n)
                xx, yy = reflect(x, y)
                assert reflect(xx, yy) == (x, y)
                assert side(x, y) == -side(xx, yy)
                assert max(side(x, y), side(xx, yy)) >= 0
                assert min(side(x, y), side(xx, yy)) <= 0
                assert norm2(x, y) == norm2(xx - 1, yy)
                assert norm2(x, y) <= max(abs(x), abs(y), abs(x + y)) ** 2
    # Rational angular parameter, including both endpoints.
    for k in range(101):
        r = F(k, 100)
        d = 1 + r + r * r
        a, b = (1 - r * r) / d, (2 * r + r * r) / d
        assert norm2(a, b) == 1 and min(a, b) >= 0
        assert 2 * b * (2 + r) == (2 + 2 * a + b) * 2 * r
    assert F(1733, 1000) ** 2 > 3
    assert F(86, 100) ** 2 < F(3, 4)
    assert F(49, 1000) < F(1, 20) / F(101, 100)
    assert F(3) * F(12, 10) ** 2 > 4 * F(101, 100) ** 2
    assert F(5, 2) * F(3, 2) ** 2 * (1 - F(29, 50)) ** 2 < 1


def compile_one(name, td, sanitize=False):
    compiler = os.environ.get("CXX", shutil.which("clang++") or "c++")
    dest = Path(td) / name
    flags = [
        "-O3",
        "-std=c++20",
        "-Wno-unqualified-std-cast-call",
        "-I/opt/homebrew/include",
        "-ffp-contract=on" if name == "generate" else "-ffp-contract=off",
    ]
    if sanitize:
        flags += ["-fsanitize=undefined", "-fno-sanitize-recover=undefined"]
    sp.run([compiler, *flags, str(HERE / (name + ".cpp")), "-o", str(dest)], check=True)
    return dest


def examples():
    z = sp.check_output(["zstd", "-qdc", str(HERE / "sample.zst")])
    blocks = z[:31312], z[31312:]
    for (args, h, out), u in zip(SAMPLE, blocks):
        assert sha256(u).hexdigest() == h
        yield args, u, out


def controls(args, u):
    yield re.sub(rb"(?m)^[TW][^\n]+", b"T0a", u, count=1)
    yield u.partition(b"\n")[0] + b"\nE\n"
    yield u + b"H\n"
    yield u.replace(b" 1\n", b" 2\n", 1)
    yield re.sub(
        rb"(?m)^H .*", b"H" + (b" 0" * (5 if args[0] == "cyclic" else 7)), u, count=1
    )
    yield re.sub(
        rb"(?m)^A\S+ .*",
        b"A0a -1" + (b" 0" * (4 if args[0] == "cyclic" else 6)),
        u,
        count=1,
    )
    yield (
        u.replace(b"Z1\n", b"Z3\n", 1)
        if args[0] == "cyclic"
        else u.replace(b"D02 23096", b"D02 1", 1)
    )
    yield u.rstrip().rsplit(b"\n", 1)[0] + b"\n"


def short(programs, args):
    for cli, u, answer in examples():
        if args.mutate:
            u = next(controls(cli, u))
        for c in programs:
            if args.stress:
                for bad in controls(cli, u):
                    assert bad != u
                    r = sp.run([c, *cli], input=bad, capture_output=True)
                    assert r.returncode != 0 and not r.stdout
            r = sp.run([c, *cli], input=u, capture_output=True)
            assert r.returncode == 0, r.stderr.decode()
            assert r.stdout.decode().strip() == answer, r.stdout
            print(c.name, answer, flush=True)


def sha(path):
    h = sha256()
    with path.open("rb") as f:
        for data in iter(lambda: f.read(1024 * 1024), b""):
            h.update(data)
    return h.hexdigest()


def replay(td, programs, manifest, root, regen, permissive):
    generator = None
    for key, entry in manifest.items():
        cache = root / "certificates" / (key + ".zst")
        stream = Path(td) / "stream"
        with stream.open("wb") as out:
            if cache.is_file() and not regen:
                print("Decompressing", key, flush=True)
                sp.run(["zstd", "-qdc", str(cache)], stdout=out, check=True)
            else:
                if generator is None:
                    generator = compile_one("generate", td)
                print("Regenerating", key, flush=True)
                plan = root / (key + ".plan")
                with plan.open("rb") as f:
                    sp.run([generator], stdin=f, stdout=out, check=True)
        digest = sha(stream)
        print(key, digest, flush=True)
        same = digest == entry["sha256"]
        assert same or permissive, (
            "Different stream. Use --alternate to test its proof independently."
        )
        results = []
        for c in programs:
            with stream.open("rb") as f:
                out = sp.check_output([c, *entry["args"]], stdin=f).decode().strip()
            assert out and (not same or out == entry["counts"]), out
            results.append(out)
            print(c.name, out, flush=True)
        assert len(results) == 2 and len(set(results)) == 1
        stream.unlink()


def main():
    p = argparse.ArgumentParser()
    g = p.add_mutually_exclusive_group()
    for opt in ("base", "stress", "mutate", "full"):
        g.add_argument("--" + opt, action="store_true")
    p.add_argument(
        "--regenerate",
        action="store_true",
        help="Rebuild from plans even with cached streams",
    )
    p.add_argument(
        "--alternate",
        action="store_true",
        help="Allow a different digest, still check both proofs",
    )
    p.add_argument("--sanitize", action="store_true")
    args = p.parse_args()
    if (args.regenerate or args.alternate) and not args.full:
        p.error("Regeneration options require --full")
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    base()
    if args.base:
        print("Half-triangle covering and rotation controls passed")
        return
    with tempfile.TemporaryDirectory() as td:
        programs = [compile_one(s, td, args.sanitize) for s in ("verify", "recheck")]
        if args.full:
            manifest = json.loads((HERE / "streams.json").read_text())
            assert [v["args"] for v in manifest.values()] == [["cyclic"], ["swap"]]
            replay(td, programs, manifest, HERE, args.regenerate, args.alternate)
        else:
            short(programs, args)


if __name__ == "__main__":
    main()
