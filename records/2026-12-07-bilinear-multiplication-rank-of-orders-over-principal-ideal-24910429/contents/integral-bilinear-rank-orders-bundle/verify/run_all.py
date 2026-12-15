#!/usr/bin/env python3
"""Master verification runner for the unified integral bilinear rank release package.

Modes:
  python3 verify/run_all.py           Fast mode: all 5 Python exact verification modules
                                      (covering all 6 theorem pillars, ~20s, zero floats).
  python3 verify/run_all.py --full    Full mode: fast Python suite + compile & execute all 6
                                      C++17 exhaustive mod-4/8/16 verifiers (~3 min).
  python3 verify/run_all.py --cpp-only
                                      Compile & execute only the 6 C++17 exhaustive verifiers.
  python3 verify/run_all.py --pillar {1,2,4,5,6}
                                      Run a single Python pillar verifier.

Requirements:
  - Python 3.10+ with sympy>=1.12 (python-sat optional for F_2 SAT stress test in Pillar 1).
  - C++17 compiler (c++ / clang++ / g++) with pthread support for --full / --cpp-only.
"""
import argparse
import hashlib
import os
import platform
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path

VERIFY_DIR = Path(__file__).resolve().parent
CPP_DIR = VERIFY_DIR / "cpp"
DATA_DIR = VERIFY_DIR / "data"

DATA_SHA256 = {
    "y4_K8.txt": "48be4b245f39c3797be8fd229ec68ac2df491bcd7bf3cdf6db300f407d36272e",
    "orbits_658_hlift.txt": "349d9f3ea3b4c68e34c6a5b51895d8db788a5c8d0577f9b6802989622029c74a",
}

PYTHON_PILLARS = [
    ("1", "Pillar 1 & 3 (Connected-Component LB & Sharp Linear Hasse Defects)", "pillar1_connected_and_hasse.py"),
    ("2", "Pillar 2 (All Rank-3 Commutative Rings: Pure, Monogenic, Delone-Faddeev)", "pillar2_cubic_rings.py"),
    ("4", "Pillar 4 (Universal Minimum Order Rank & Suborder Rank Drops)", "pillar4_min_order_rank.py"),
    ("5", "Pillar 5 (Moduli Space M_{2n-1}(K) & Ideal Factorization Rigidity)", "pillar5_moduli.py"),
    ("6", "Pillar 6 (Degree >= 4 Lifting, Quartics, Quintics, x^8+1)", "pillar6_deg4_higher.py"),
]


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def verify_data_hashes():
    for fname, expected in DATA_SHA256.items():
        p = DATA_DIR / fname
        assert p.is_file(), f"Missing data file: verify/data/{fname}"
        got = sha256_file(p)
        assert got == expected, f"SHA-256 mismatch for verify/data/{fname}: {got} != {expected}"
    print("[OK] Data integrity verified (SHA-256 matched for y4_K8.txt and orbits_658_hlift.txt).")


def run_python_pillars(selected=None):
    timings = []
    env = os.environ.copy()
    env["PYTHONPATH"] = str(VERIFY_DIR) + (os.pathsep + env["PYTHONPATH"] if env.get("PYTHONPATH") else "")
    for key, label, script in PYTHON_PILLARS:
        if selected is not None and key != selected:
            continue
        script_path = VERIFY_DIR / script
        print(f"\n>>> Running {label} [verify/{script}]", flush=True)
        t0 = time.time()
        res = subprocess.run([sys.executable, str(script_path)], env=env)
        dt = time.time() - t0
        if res.returncode != 0:
            raise SystemExit(f"FAILED: verify/{script} exited with code {res.returncode}")
        timings.append((f"verify/{script}", dt))
    return timings


def find_cxx():
    for cand in ("clang++", "g++", "c++"):
        exe = shutil.which(cand)
        if exe:
            return exe
    raise SystemExit("ERROR: No C++17 compiler (clang++, g++, c++) found in PATH.")


def run_cpp_verifiers():
    verify_data_hashes()
    cxx = find_cxx()
    print(f"\n>>> Compiling & executing all 6 C++17 exhaustive verifiers using {Path(cxx).name}", flush=True)
    timings = []
    with tempfile.TemporaryDirectory(prefix="ibr_verify_build_") as tmp:
        tmp_path = Path(tmp)
        y4_data = DATA_DIR / "y4_K8.txt"
        y4_regen = tmp_path / "y4_K8_regen.txt"
        orb_data = DATA_DIR / "orbits_658_hlift.txt"

        jobs = [
            ("deg3_df_mod4_mod8.cpp", ["-O3", "-std=c++17"], ["--all-df256"], "verify/cpp/deg3_df_mod4_mod8.cpp"),
            ("deg4_analyze.cpp", ["-O3", "-std=c++17"], [str(y4_regen)], "verify/cpp/deg4_analyze.cpp"),
            ("deg4_mod8_structure.cpp", ["-O3", "-std=c++17"], [str(y4_data)], "verify/cpp/deg4_mod8_structure.cpp"),
            ("deg4_probe_mod16.cpp", ["-O3", "-std=c++17"], [str(y4_data)], "verify/cpp/deg4_probe_mod16.cpp"),
            ("deg5_all_mod8.cpp", ["-O3", "-std=c++17", "-pthread"], [str(orb_data)], "verify/cpp/deg5_all_mod8.cpp"),
            ("deg5_y5m4_mod16.cpp", ["-O3", "-std=c++17", "-pthread"], [str(orb_data)], "verify/cpp/deg5_y5m4_mod16.cpp"),
        ]
        for src_name, flags, args, label in jobs:
            src = CPP_DIR / src_name
            exe = tmp_path / src.stem
            print(f"\n--- Building & running {label} ---", flush=True)
            t0 = time.time()
            comp = subprocess.run([cxx, *flags, str(src), "-o", str(exe)])
            if comp.returncode != 0:
                raise SystemExit(f"FAILED to compile {label} (exit {comp.returncode})")
            run = subprocess.run([str(exe), *args])
            dt = time.time() - t0
            if run.returncode != 0:
                raise SystemExit(f"FAILED execution of {label} (exit {run.returncode})")
            if src_name == "deg4_analyze.cpp":
                got_hash = sha256_file(y4_regen)
                assert got_hash == DATA_SHA256["y4_K8.txt"], (
                    f"Regenerated y4_K8.txt SHA-256 mismatch: {got_hash} != {DATA_SHA256['y4_K8.txt']}"
                )
                print("[OK] Regenerated y4_K8.txt matches verify/data/y4_K8.txt byte-for-byte (SHA-256 identical).")
            timings.append((label, dt))
    return timings


def main():
    parser = argparse.ArgumentParser(description="Run unified exact verification suite.")
    parser.add_argument("--full", action="store_true", help="Run both Python and all C++17 exhaustive verifiers.")
    parser.add_argument("--cpp-only", action="store_true", help="Run only the C++17 exhaustive verifiers.")
    parser.add_argument("--pillar", choices=["1", "2", "4", "5", "6"], help="Run a single Python pillar verifier.")
    args = parser.parse_args()

    t_all = time.time()
    print(f"Unified Exact Verification Suite — Python {platform.python_version()} on {platform.system()} ({platform.machine()})")
    all_timings = []
    if not args.cpp_only:
        all_timings.extend(run_python_pillars(selected=args.pillar))
    if args.full or args.cpp_only:
        all_timings.extend(run_cpp_verifiers())

    total_dt = time.time() - t_all
    print("\n============================================================")
    print("VERIFICATION SUMMARY (all exact assertions & tamper checks exited 0):")
    for label, dt in all_timings:
        print(f"  {label:<45s}  {dt:7.2f}s")
    print(f"  {'TOTAL':<45s}  {total_dt:7.2f}s")
    print("============================================================")


if __name__ == "__main__":
    main()
