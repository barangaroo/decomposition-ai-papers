"""First verifier: every check of the paper, in Python with exact integers, rationals and number-field elements. Needs numpy.
Usage: verify_py.py [WORKERS]. The parts are independent and run WORKERS at a time (default 4); the output is printed in a fixed order.
Every part must exit with code 0 and print its own success line."""
import subprocess, sys
if not __debug__: sys.exit("refusing to run under python -O")
from concurrent.futures import ThreadPoolExecutor
faces = (["2", "7"], ["0", "1", "3", "4"], ["5", "6", "8", "9"]); assert sorted(int(f) for g in faces for f in g) == list(range(10))
P = [(["check.py", "upper"], "basic and g-composable", 5)]
P += [(["check.py", "boxes", str(n)], "ball boxes: OK", 1) for n in (2, 3, 4, 5)]
P += [(["check.py", "cones", k], "cones: OK", 1) for k in ("N2", "N3", "N4_A", "N4_B")]+[(["check.py", "cones", "N5", *g], "cones: OK", 1) for g in faces]
P += [(["cover.py", str(n), m], '"volume_exact": true', 1) for m in ("signed", "exact") for n in (2, 3, 4, 5)]
def run(a): p = subprocess.run([sys.executable, "-B", *a], stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True); return p.returncode, p.stdout
slow = lambda a: ("5" not in a and "N5" not in a, "exact" not in a, "N4_A" not in a and "N4_B" not in a)
with ThreadPoolExecutor(int(sys.argv[1]) if len(sys.argv) > 1 else 4) as ex: jobs = {i: ex.submit(run, P[i][0]) for i in sorted(range(len(P)), key=lambda i: slow(P[i][0]))}
bad = 0
for i, (a, line, k) in enumerate(P):
    code, out = jobs[i].result(); print("$ python3", *a); print(out, end=""); bad += code != 0 or out.count(line) != k
if bad: sys.exit(f"FAILED: {bad} of {len(P)} parts")
print(f"all {len(P)} parts passed; the three runs for N5 cover all ten faces"); print("PYTHON VERIFIER: ALL CHECKS PASSED")
