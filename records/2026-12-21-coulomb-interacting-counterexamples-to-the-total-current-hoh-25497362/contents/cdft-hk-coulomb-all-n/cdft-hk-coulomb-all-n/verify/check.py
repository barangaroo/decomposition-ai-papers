#!/usr/bin/env python3
"""Run the two exact verifiers of the paper and assert their verdicts.

  python3 check.py     -> last line "check: seed_bounds 7 checks, shell_bounds 6 checks; all assertions held"
Refuses to run under python -O (assertions are the verdicts).
"""
import json
import re
import subprocess
import sys
from pathlib import Path

if not __debug__:
    sys.exit("Verification requires assertions; do not run with python -O")

HERE = Path(__file__).resolve().parent


def run(script, *args):
    r = subprocess.run([sys.executable, "-B", str(HERE / script), *args], capture_output=True, text=True)
    assert r.returncode == 0, (script, args, r.returncode, r.stdout[-500:], r.stderr[-500:])
    return r.stdout.strip().splitlines()


counts = {}
for name in ("seed_bounds", "shell_bounds"):
    out = run(name + ".py")
    m = re.fullmatch(name + r": all assertions held \((\d+) checks\)", out[-1])
    assert m, (name, out[-1])
    counts[name] = int(m.group(1))
    if name == "seed_bounds":
        assert "B2 J_1(x)/x > 0 on [0, 19/5] (380 cells)" in out, "coverage of the J_1 cells"
    else:
        assert "S4 shell spacing for K <= 300" in out, "coverage of K"
    for line in out[:-1]:
        print("  " + line)
    mut = run(name + ".py", "--mutate")
    m2 = re.fullmatch(name + r" --mutate: (\d+) mutated inputs rejected", mut[-1])
    assert m2 and int(m2.group(1)) == sum(1 for l in mut if l.startswith("rejected: ")), (name, mut[-1])
    counts[name + "_mutants"] = int(m2.group(1))
assert counts == {"seed_bounds": 7, "seed_bounds_mutants": 4, "shell_bounds": 6, "shell_bounds_mutants": 3}, counts
print("COUNTS " + json.dumps(counts, sort_keys=True))
print("check: seed_bounds %d checks, shell_bounds %d checks; all assertions held"
      % (counts["seed_bounds"], counts["shell_bounds"]))
