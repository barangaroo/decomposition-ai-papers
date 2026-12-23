#!/usr/bin/env python3
"""Stress tests for the verifiers of the paper (independent recomputation, boundary cases, mutations).

T1  Independent float recomputation (math module, double precision; a cross-check, not a proof):
    J_0 and J_1 by their power series and, independently, by Bessel's integral (Simpson's rule), the zeros j_{0,1} and j_{1,1} by bisection, compared with the
    certified brackets j_{0,1} < 2.41 < 3.80 < j_{1,1}; the core boundary term at V = 70 (negative)
    and at V = 20 (positive); the margins 36 pi^2 > 70 and 35/48 < 1.
T2  Boundary cases: the certified brackets are not far from tight (j_{0,1} > 2.40, j_{1,1} < 3.84),
    and the core depth at which the boundary term changes sign lies in (20, 70).
T3  Nine altered copies (five with one wrong constant; four with reduced coverage: fewer J_1 cells, a shorter coarse interval, fewer K, fewer j) of seed_bounds.py and shell_bounds.py must fail with the
    expected assertion message.
T4  python -O is refused by every script.
Refuses to run under python -O.
"""
import math
import re
import subprocess
import sys
import tempfile
from pathlib import Path

if not __debug__:
    sys.exit("Verification requires assertions; do not run with python -O")

HERE = Path(__file__).resolve().parent
n_checks = 0


def ok(cond, msg):
    global n_checks
    assert cond, msg
    n_checks += 1


def J0(x):
    y, s, t = (x / 2) ** 2, 0.0, 1.0
    for k in range(60):
        s += t
        t *= -y / ((k + 1) ** 2)
    return s


def J1(x):
    y, s, t = (x / 2) ** 2, 0.0, x / 2
    for k in range(60):
        s += t
        t *= -y / ((k + 1) * (k + 2))
    return s


def J_int(n, x, m=2000):
    """Bessel's integral J_n(x) = (1/pi) int_0^pi cos(n t - x sin t) dt, composite Simpson (independent route)."""
    h = math.pi / m
    s = 0.0
    for i in range(m + 1):
        w = 1 if i in (0, m) else (4 if i % 2 else 2)
        tt = i * h
        s += w * math.cos(n * tt - x * math.sin(tt))
    return s * h / 3 / math.pi


def bisect(f, a, b):
    fa = f(a)
    for _ in range(200):
        m = (a + b) / 2
        if (f(m) > 0) == (fa > 0):
            a, fa = m, f(m)
        else:
            b = m
    return (a + b) / 2


def core_term(V, E=-0.5, s1=15 / 64, s2=5 / 8):
    k, kap = math.sqrt(V + E), math.sqrt(-E)
    return k * math.cos(k * s1) + kap * math.sin(k * s1) / math.tanh(kap * (s2 - s1))


# T1
j01 = bisect(J0, 2.0, 3.0)
j11 = bisect(J1, 3.5, 4.0)
ok(abs(j01 - 2.404825557695773) < 1e-9 and abs(j11 - 3.831705970207512) < 1e-9, "T1: Bessel zeros")
ok(j01 < 2.41 < 3.80 < j11, "T1: brackets")
j01i = bisect(lambda x: J_int(0, x), 2.0, 3.0)
j11i = bisect(lambda x: J_int(1, x), 3.5, 4.0)
ok(abs(j01i - j01) < 1e-8 and abs(j11i - j11) < 1e-8, "T1: integral representation agrees with series")
ok(J_int(0, 2.41) < 0 and min(J_int(1, 0.01 + k * 3.79 / 400) / (0.01 + k * 3.79 / 400) for k in range(401)) > 0,
   "T1: integral route signs")
ok(core_term(70) < 0 and core_term(20) > 0, "T1: core boundary term signs")
ok(abs(core_term(70) - (-0.6818)) < 1e-3, "T1: core term value")
ok(0 < math.sqrt(69.5) * 15 / 64 < math.pi, "T1: k s1 in (0, pi)")
ok(36 * math.pi ** 2 > 70 and 70 / 16 / 6 < 1, "T1: margins")
# T2
ok(j01 > 2.40 and j11 < 3.84, "T2: brackets nearly tight")
vstar = bisect(lambda V: core_term(V), 20.0, 70.0)
ok(20 < vstar < 70, "T2: sign change of the core term in (20, 70)")
# T3: altered copies
ALTER = [
    ("seed_bounds.py", '"x_j0": Fraction(241, 100)', '"x_j0": Fraction(239, 100)', r"B1: J_0 not negative"),
    ("seed_bounds.py", '"V_core": 70', '"V_core": 30', r"C1: boundary term not negative"),
    ("seed_bounds.py", "assert Fraction(512, 577) ** 2 > Fraction(785, 1000)",
     "assert Fraction(512, 577) ** 2 > Fraction(790, 1000)", r"R1a"),
    ("seed_bounds.py", "    for k in range(200):\n        fine += 1", "    for k in range(150):\n        fine += 1", r"B2: cells do not reach 19/5"),
    ("shell_bounds.py", '"Kmax": 300', '"Kmax": 3', r"S4: only K <= 3 checked"),
    ("seed_bounds.py", "coarse_end, n_coarse = Fraction(18, 5), 180", "coarse_end, n_coarse = Fraction(17, 5), 170",
     r"B2: coarse cells must cover"),
    ("shell_bounds.py", "        for j in range(1, K + 1):\n", "        for j in range(1, 2):\n", r"S4: only 300 \(K, j\) pairs checked"),
    ("shell_bounds.py", '"rho": F(1, 20)', '"rho": F(1, 12)', r"S3: trial bound does not certify binding below 0"),
    ("shell_bounds.py", "F(1, 2 * K ** 2)\n", "F(1, K ** 2)\n", r"S4: K=3 j=1"),
]
with tempfile.TemporaryDirectory() as td:
    for script, old, new, expect in ALTER:
        src = (HERE / script).read_text()
        ok(src.count(old) == 1, "T3: pattern not unique in %s: %s" % (script, old))
        p = Path(td) / script
        p.write_text(src.replace(old, new))
        r = subprocess.run([sys.executable, "-B", str(p)], capture_output=True, text=True)
        last = r.stderr.strip().splitlines()[-1] if r.stderr.strip() else ""
        ok(r.returncode != 0 and re.search(r"AssertionError: " + expect, last), "T3: %s %s -> %r" % (script, new.strip(), last))
        print("altered copy rejected: %s [%s] -> %s" % (script, new.strip(), last))
# T4
for script in ("seed_bounds.py", "shell_bounds.py", "check.py", "stress.py"):
    r = subprocess.run([sys.executable, "-B", "-O", str(HERE / script)], capture_output=True, text=True)
    ok(r.returncode != 0 and "Verification requires assertions" in r.stderr, "T4: -O not refused by " + script)
print("stress: all assertions held: %d checks, %d altered copies rejected" % (n_checks, len(ALTER)))
