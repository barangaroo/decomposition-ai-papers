
"""Build a checker in a fresh directory and verify the mirror certificate."""

import argparse
import gzip
import hashlib
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

if not __debug__:
    raise RuntimeError("refusing optimized Python")

HERE = Path(__file__).resolve().parent
DIGEST = "ee4b066bdcd097a6eb3ffbb91df0bddea1cdccdf7b9363bf265c078b96e7192a"


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--second", action="store_true")
    parser.add_argument("--sanitize", action="store_true")
    control = parser.add_mutually_exclusive_group()
    control.add_argument("--base", action="store_true")
    control.add_argument("--mutate", action="store_true")
    args = parser.parse_args()
    source = HERE / ("verify2.cpp" if args.second else "verify.cpp")
    flags = ["-std=c++20", "-O3", "-Wall", "-Wextra"]
    if args.sanitize:
        flags.extend(("-fsanitize=undefined", "-fno-sanitize-recover=all"))
    data = gzip.decompress((HERE / "proof.txt.gz").read_bytes())
    assert hashlib.sha256(data).hexdigest() == DIGEST
    with TemporaryDirectory(prefix="triangle-mirror-") as root:
        exe = Path(root) / "check"
        subprocess.run(
            [os.environ.get("CXX", "c++"), *flags, source, "-o", exe],
            check=True,
        )
        cmd = [exe]
        if args.base:
            cmd.append("--base")
        if args.mutate:
            cmd.append("--mutate")
        result = subprocess.run(cmd, input=data)
        if result.returncode:
            raise SystemExit(result.returncode)


if __name__ == "__main__":
    main()
