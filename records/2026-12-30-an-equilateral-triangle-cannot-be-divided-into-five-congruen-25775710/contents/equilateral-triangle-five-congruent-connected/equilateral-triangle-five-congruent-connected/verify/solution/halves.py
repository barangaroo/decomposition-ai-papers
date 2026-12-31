"""Discarded half-space and scalar checks with exact angular minima."""

import argparse
import re
import resource
import subprocess as sp
import sys
import tempfile
from collections import Counter

if not __debug__:
    raise RuntimeError("Run with assertions enabled")
sys.dont_write_bytecode = True
from arcs import CLI, HERE, ROOT, build, repeat, small


def badplane(data):
    bad, n = re.subn(rb"(?m)^A0e .*", b"A0e -1 0 0 0 0 0 0", data, count=1)
    assert n == 1 and bad != data
    return bad


def test(exe, mutate):
    assert sp.check_output([exe, "21"]) == b"Interior minimum 1\n"
    for k in ("19", "20"):
        early = sp.run([exe, k], check=False, capture_output=True)
        assert early.returncode != 0 and not early.stdout
    data = sp.check_output(["zstd", "-qdc", ROOT / "turn/sample.zst"])
    args = [exe, "2", "0", "48", "48"]
    result = sp.run(args, input=badplane(data), check=False, capture_output=True)
    if mutate:
        assert result.returncode == 0, result.stderr
        return
    assert result.returncode != 0 and not result.stdout
    small(exe, False)
    print(
        "Rejected endpoint-only tests at 19 and 20 and a false discarded half-space",
        flush=True,
    )


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    g = cli.add_mutually_exclusive_group()
    g.add_argument("--all", action="store_true")
    g.add_argument("--keys", nargs="+", choices=list(CLI))
    g.add_argument("--mutate", action="store_true")
    cli.add_argument("--sanitize", action="store_true")
    args = cli.parse_args()
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    with tempfile.TemporaryDirectory() as work:
        exe = build(HERE / "halves.cpp", work, args.sanitize)
        test(exe, args.mutate)
        if not (args.all or args.keys):
            return
        names = list(CLI) if args.all else args.keys
        assert len(set(names)) == len(names)
        got = Counter()
        for folder in ("cover", "turn"):
            sel = [
                name for name in names if name.startswith("turn") == (folder == "turn")
            ]
            got.update(repeat(exe, folder, sel, work))
        assert got["discarded"] == got["A"] + got["D"] + got["Q"]
        if args.all:
            assert got["roots"] == 65700
        print("Total", dict(got), flush=True)


if __name__ == "__main__":
    main()
