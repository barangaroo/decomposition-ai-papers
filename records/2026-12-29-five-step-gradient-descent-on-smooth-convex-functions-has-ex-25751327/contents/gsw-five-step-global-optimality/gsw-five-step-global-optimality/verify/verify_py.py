"""First verifier: every check of the paper, in Python with exact integers, rationals and number-field elements. Needs numpy.
Usage: verify_py.py [WORKERS]. The parts are independent and run WORKERS at a time (default 4); the output is printed in a fixed order.
Every part must exit with code 0, and the ten faces of Lemma 9 must all be reported complete."""
import json, subprocess, sys
if not __debug__: sys.exit("refusing to run under python -O")
from concurrent.futures import ThreadPoolExecutor
faces = (["6"], ["2", "0", "9"], ["1", "3", "4", "5", "7", "8"]); assert sorted(int(f) for g in faces for f in g) == list(range(10))
parts = [["check_all.py", "boxes", "0", "1"]]+[["check_all.py", "cones", *g] for g in faces]+[["cover_exact.py", "5", "exact"], ["cover_exact.py", "5", "signed"], ["cover_exact.py", "4", "signed"]]
def run(a): p = subprocess.run([sys.executable, "-B", *a], stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True); return p.returncode, p.stdout
order = sorted(range(len(parts)), key=lambda i: ("cones" not in parts[i], "exact" not in parts[i]))      # long parts first
with ThreadPoolExecutor(int(sys.argv[1]) if len(sys.argv) > 1 else 4) as ex: jobs = {i: ex.submit(run, parts[i]) for i in order}
bad, seen = 0, []
for i, a in enumerate(parts):
    code, out = jobs[i].result(); print("$ python3", *a); print(out, end=""); bad += code != 0
    if a[1] == "cones": seen += [d["face"] for d in map(json.loads, (x for x in out.splitlines() if x[:1] == "{")) if d["partition"] is True]
if bad or sorted(seen) != list(range(10)): sys.exit(f"FAILED: {bad} parts with an error, complete faces {sorted(seen)}")
print("all ten faces complete"); print("PYTHON VERIFIER: ALL CHECKS PASSED")
