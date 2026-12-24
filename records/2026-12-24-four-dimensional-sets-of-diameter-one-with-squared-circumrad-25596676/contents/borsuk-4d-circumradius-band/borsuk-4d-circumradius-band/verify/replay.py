"""Build the native helpers and run the two exact replays and the stress file.

Usage (from this directory):
    python3 replay.py a        # replay A: double-description clipper, outward grid
    python3 replay.py b        # replay B: plane-triple reconstruction, separate polar expansion
    python3 replay.py stress   # mutations, boundary cases, coefficient cross-check, -O refusals

Every verdict below comes from an assertion. The certificate is chambers/pilot.json.
"""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

from fractions import Fraction
from pathlib import Path
import hashlib
import json
import os
import platform
import subprocess
import sys

HERE = Path(__file__).resolve().parent
CERT_SHA256 = "129316fa0152101be905ced82ba33fb68cf7cad63acfe423376eddbae2f36608"
BAND = ["731/2000", "733/2000"]
ROWS = 107
COMPARISONS = 424


def compile_one(source: Path, target: Path) -> None:
    if target.exists() and target.stat().st_mtime >= source.stat().st_mtime:
        return
    target.parent.mkdir(parents=True, exist_ok=True)
    cxx = os.environ.get("CXX", "c++")
    shared = "-dynamiclib" if platform.system() == "Darwin" else "-shared"
    cmd = [cxx, "-O2", "-std=c++17", "-fPIC", shared, str(source), "-o", str(target)]
    subprocess.run(cmd, check=True)


def build() -> None:
    compile_one(HERE / "polar" / "sorted_a.cpp", HERE / ".build" / "sorted_a.dylib")
    compile_one(HERE / "polar" / "sorted_b.cpp", HERE / ".build" / "sorted_b.dylib")
    compile_one(HERE / "chambers" / "cross_a.cpp", HERE / "chambers" / "cross_a.dylib")
    compile_one(HERE / "chambers" / "cross_b.cpp", HERE / "chambers" / "cross_b.dylib")


def run(script: str) -> dict:
    env = dict(os.environ, OMP_NUM_THREADS="1", PYTHONDONTWRITEBYTECODE="1")
    out = subprocess.run([sys.executable, "-B", script], cwd=HERE / "chambers",
                         capture_output=True, text=True, env=env)
    assert out.returncode == 0, out.stderr[-2000:]
    return json.loads(out.stdout)


def main(mode: str) -> None:
    raw = (HERE / "chambers" / "pilot.json").read_bytes()
    assert hashlib.sha256(raw).hexdigest() == CERT_SHA256, "certificate hash mismatch"
    build()
    if mode in ("a", "b"):
        data = run("verify_" + mode + ".py")
        assert data["band"] == BAND, data["band"]
        assert data["rows"] == ROWS and data["comparisons"] == COMPARISONS
        top = Fraction(data["maximum"])
        assert top < 1
        assert top < Fraction(999998, 10**6), "headline bound 0.999998 not reached"
        print(f"replay {mode.upper()}: band [{BAND[0]}, {BAND[1]}], {data['rows']} parameter boxes, "
              f"{data['comparisons']} chamber comparisons, {data['dd_calls']} clipping calls")
        print(f"largest squared diameter bound {data['maximum']} = {float(top):.9f} < 0.999998")
        print(f"PASS replay {mode.upper()}")
    elif mode == "stress":
        data = run("stress.py")
        assert data["sha256"] == CERT_SHA256
        assert data["mutations_per_checker"] >= 23 and len(data["attempted"]) == data["mutations_per_checker"]
        assert data["optimized_refusals"] == 5 and data["exact_coefficients"] == 9 * ROWS
        print(f"{data['mutations_per_checker']} corrupted certificates rejected by both replays: "
              + "; ".join(data["attempted"]))
        print(f"{data['exact_coefficients']} polar expansion coefficients agree between the two replays")
        print(f"{data['optimized_refusals']} entry points refuse python -O")
        print("PASS stress")
    else:
        raise SystemExit("usage: python3 replay.py a|b|stress")


if __name__ == "__main__":
    main(sys.argv[1] if len(sys.argv) > 1 else "")
