"""Compile torus.cpp and feed it the certificate as plain integers. Needs a C++17 compiler (c++, clang++ or g++)."""
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

HERE = Path(__file__).resolve().parent


LINE = re.compile(r"^(\d,\d)( \d,\d){4} \| \d+ \d+ \d+ \|( [0-7]@-?\d+,-?\d+)+$")


def stream(path):
    """Convert the certificate to plain integers; skip header lines (starting with #) and reject any data line
    that does not match the format exactly."""
    out = []
    for n, line in enumerate(path.read_text(encoding="ascii").splitlines(), 1):
        if line.startswith("#"):
            continue
        if not LINE.match(line):
            raise SystemExit(f"malformed line {n}: {line[:60]}")
        cells, lat, copies = (f.split() for f in line.split("|"))
        nums = [t for c in cells for t in c.split(",")] + lat + [str(len(copies))]
        for cp in copies:
            e, uv = cp.split("@")
            nums += [e] + uv.split(",")
        out.append(" ".join(nums))
    return ("\n".join(out) + "\n").encode()


def compile_checker(directory):
    """Compile torus.cpp into directory and return the path of the program."""
    cxx = os.environ.get("CXX") or next(c for c in ("c++", "clang++", "g++") if shutil.which(c))
    prog = str(Path(directory) / "torus")
    subprocess.run([cxx, "-O2", "-std=c++17", "-Wall", "-Wextra", str(HERE / "torus.cpp"), "-o", prog], check=True)
    return prog


def main():
    cert = Path(sys.argv[1]) if len(sys.argv) > 1 else HERE / "tilings.txt"
    with tempfile.TemporaryDirectory() as tmp:
        prog = compile_checker(tmp)
        r = subprocess.run([prog], input=stream(cert), stdout=subprocess.PIPE)
    sys.stdout.write(r.stdout.decode())
    return r.returncode


if __name__ == "__main__":
    sys.exit(main())
