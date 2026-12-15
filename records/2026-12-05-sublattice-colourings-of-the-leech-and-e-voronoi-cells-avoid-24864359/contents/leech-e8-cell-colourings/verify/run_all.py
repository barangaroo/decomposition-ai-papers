#!/usr/bin/env python3
"""Run every verifier in this folder; exit nonzero if any fails. Prints exit code and runtime of each."""
import subprocess, sys, time, os
here = os.path.dirname(os.path.abspath(__file__))
scripts = ["check_shells.py", "verify_gram.py", "verify_r29.py", "verify_e8_explicit.py"]
bad = 0
for s in scripts:
    t = time.time()
    r = subprocess.run([sys.executable, "-u", os.path.join(here, s)])
    print(f"== {s}: exit code {r.returncode}, {time.time()-t:.1f} s", flush=True)
    bad |= r.returncode != 0
print("ALL VERIFIERS EXITED 0" if not bad else "SOME VERIFIER FAILED")
sys.exit(1 if bad else 0)
