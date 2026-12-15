#!/usr/bin/env python3
"""Run every exact check in this archive (standard library only).

Usage, from the archive root:  python3 verify/run_all.py
Expected last line: ALL FIVE EXACT CHECKS PASSED
"""
import os, subprocess, sys, time

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SCRIPTS = [
    "certificates/latitude/check_latitude.py",
    "certificates/latitude/replay_latitude.py",
    "certificates/check_averaged.py",
    "certificates/replay_averaged.py",
    "verify/gate_verify.py",
]
ok = True
for rel in SCRIPTS:
    t = time.time()
    r = subprocess.run([sys.executable, "-I", os.path.join(ROOT, rel)],
                       capture_output=True, text=True)
    print("$ python3 -I " + rel)
    sys.stdout.write(r.stdout)
    if r.stderr:
        sys.stdout.write(r.stderr)
    print("exit=%d  (%.1f s)" % (r.returncode, time.time() - t))
    ok = ok and r.returncode == 0
print("ALL FIVE EXACT CHECKS PASSED" if ok else "SOME CHECK FAILED")
sys.exit(0 if ok else 1)
