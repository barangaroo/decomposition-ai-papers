"""Master runner for the independent d=20 (N(20)=90) verification suite.

Runs every exact-arithmetic check script in independent/d20/ and exits nonzero
if any script fails.
"""
import os
import subprocess
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))

SCRIPTS = [
    ("Lower bound N(20) >= 90", "check_lower.py"),
    ("Binary Golay model A1^24 (Sec. 4.4)", "check_golay.py"),
    ("Rooted spot check E8^3, D24, D16E8", "check_rooted.py"),
    ("20 general rooted Niemeier models (Sec. 4.3.1-4.3.3, Table 11)", "check_niemeier20.py"),
    ("A4^6 by global shell enumeration (cross-check of the tightest Table 11 row)", "check_global_a4_6.py"),
    ("2 small glue models A2^12, A3^8 (Sec. 4.3.4, Table 12)", "check_small2.py"),
    ("Leech lattice & evaluation code C (Sec. 4.5-4.6)", "check_leech.py"),
]


def main():
    t0 = time.time()
    for label, script in SCRIPTS:
        path = os.path.join(HERE, script)
        print(f"=== [{script}] {label} ===", flush=True)
        ts = time.time()
        # -B: no bytecode cache is written, so a verification run leaves the folder untouched
        res = subprocess.run([sys.executable, "-B", path], cwd=HERE)
        dt = time.time() - ts
        if res.returncode != 0:
            print(f"FAILED: {script} exited with code {res.returncode} after {dt:.2f}s", flush=True)
            return res.returncode
        print(f"--- PASSED: {script} ({dt:.2f}s) ---\n", flush=True)
    print(f"ALL d=20 INDEPENDENT CHECKS PASSED in {time.time() - t0:.2f}s", flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
