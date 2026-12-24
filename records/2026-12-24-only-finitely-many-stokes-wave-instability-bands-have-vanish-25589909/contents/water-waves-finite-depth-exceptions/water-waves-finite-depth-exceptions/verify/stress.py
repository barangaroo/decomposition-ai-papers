"""Stress test: try to make the checks pass on false input.

1. Every check refuses to run under python -O.
2. Base cases of every check pass.
3. Mutated formulas are rejected: wrong sign in the matrix R_j (two checks), negated
   coefficient, dropped reciprocal term in the saturated solution, and three mutants of
   the independent determinant (geometry, index ordering, phase).
4. Damaged witnesses are rejected: each of the 13 target intervals of Table 2 is moved
   by one unit, in a temporary copy of each of the two enclosure programs.
5. Perturbed cited coefficients are rejected: the top harmonics A_3 (constant -27 -> -26)
   and A_4 (coefficient 743 -> 744) of arXiv:2501.01390, changed in a copy of check_intervals.py.
Run with the same interpreter as the checks (needs SymPy, mpmath and python-flint).
"""
import os
import re
import shutil
import subprocess
import sys
import tempfile

if not __debug__:
    raise RuntimeError("assertions must stay enabled")
HERE = os.path.dirname(os.path.abspath(__file__))
PY = sys.executable
CHECKS = ["check_paths.py", "check_intervals.py", "check_determinant.py", "check_identities.py", "check_branch.py"]


def run(script, *args, cwd=HERE):
    r = subprocess.run([PY, "-B", script, *args], cwd=cwd, capture_output=True, text=True, timeout=600)
    return r.returncode, r.stdout + r.stderr


# 1. optimized mode refused
for s in CHECKS:
    r = subprocess.run([PY, "-B", "-O", s], cwd=HERE, capture_output=True, text=True)
    assert r.returncode != 0 and "ssertion" in r.stderr, s
print("python -O refused by", len(CHECKS), "checks")

# 2. base cases
for s in ["check_paths.py", "check_intervals.py", "check_identities.py", "check_branch.py"]:
    code, out = run(s, "--base")
    assert code == 0, (s, out[-400:])
print("base cases pass for 4 checks")

# 3. mutated formulas
mutants = [("check_paths.py", "--mutate"), ("check_intervals.py", "--mutate"),
           ("check_identities.py", "--mutate"), ("check_branch.py", "--mutate"),
           ("check_determinant.py", "--geometry"), ("check_determinant.py", "--ordering"),
           ("check_determinant.py", "--phase")]
for s, flag in mutants:
    code, out = run(s, flag)
    assert code != 0 and "AssertionError" in out, (s, flag, out[-300:])
print(len(mutants), "mutated formulas rejected")

# 4. damaged witnesses
pat = re.compile(r'\[(\d),"([0-9.]+)",(\d+),(-?\d+)\]')
damaged = 0
with tempfile.TemporaryDirectory() as tmp:
    for s in ["check_intervals.py", "check_determinant.py"]:
        src = open(os.path.join(HERE, s), encoding="utf-8").read()
        rows = pat.findall(src.split("samples=[", 1)[1].split("]\n]", 1)[0] + "]")
        assert len(rows) == 13, (s, len(rows))
        for k, (p, h, power, left) in enumerate(rows):
            bad = str(int(left) + (1 if k % 2 == 0 else -1))
            old = '[%s,"%s",%s,%s]' % (p, h, power, left)
            new = '[%s,"%s",%s,%s]' % (p, h, power, bad)
            assert src.count(old) == 1
            body = src.replace(old, new)
            dst = os.path.join(tmp, s)
            open(dst, "w", encoding="utf-8").write(body)
            code, out = run(dst, cwd=tmp)
            assert code != 0 and "AssertionError" in out, (s, k, out[-300:])
            damaged += 1
assert damaged == 26
print(damaged, "damaged Table 2 witnesses rejected")

# 5. perturbed cited top coefficients
perturbed = 0
with tempfile.TemporaryDirectory() as tmp:
    src = open(os.path.join(HERE, "check_intervals.py"), encoding="utf-8").read()
    for old, new in [("*z-318)*z-27)/(64*c**14)", "*z-318)*z-26)/(64*c**14)"), ("*z+743)*z-3042)", "*z+744)*z-3042)")]:
        assert src.count(old) == 1, old
        dst = os.path.join(tmp, "check_intervals.py")
        open(dst, "w", encoding="utf-8").write(src.replace(old, new))
        code, out = run(dst, cwd=tmp)
        assert code != 0 and "AssertionError" in out, (old, out[-300:])
        perturbed += 1
assert perturbed == 2
print(perturbed, "perturbed cited coefficients rejected")
print("stress: all false inputs rejected")
