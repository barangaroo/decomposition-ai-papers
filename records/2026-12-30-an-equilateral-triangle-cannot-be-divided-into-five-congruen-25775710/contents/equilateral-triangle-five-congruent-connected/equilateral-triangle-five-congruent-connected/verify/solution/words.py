"""Exact comparison of the nominal coefficients, derivatives and remainder in point words."""

import argparse
import resource
import subprocess as sp
import sys
import tempfile
from collections import Counter

if not __debug__:
    raise RuntimeError("Run with assertions enabled")
sys.dont_write_bytecode = True
from arcs import CLI, HERE, ROOT, build, repeat, small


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
        exe = build(HERE / "words.cpp", work, args.sanitize)
        data = sp.check_output(["zstd", "-qdc", ROOT / "turn/sample.zst"])
        cli = [exe, "2", "0", "48", "48", "shorten"]
        result = sp.run(cli, input=data, check=False, capture_output=True)
        if args.mutate:
            assert result.returncode == 0, result.stderr
            return
        assert result.returncode != 0 and not result.stdout
        small(exe, False)
        print("Rejected an incorrectly shortened power", flush=True)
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
        assert got["words"] + got["hits"] == got["W"] + got["T"]
        assert got["powers"] == sum(got["power" + str(k)] for k in range(1, 9))
        assert got["P"] >= got["powers"]
        if args.all:
            assert got["roots"] == 65700
        print("Total", dict(got), flush=True)


if __name__ == "__main__":
    main()
