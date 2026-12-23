#!/usr/bin/env python3
"""Run the exact verifier of the paper and print one summary line.

  gaussian_family.py  Theorem 4.4 (N_0 = 3, 5, 7; calibration N_0 = 2)

The verifier asserts every inequality it reports, refuses python -O, and prints
its final line only after all assertions hold. This script requires exit code 0
and that final line, checks the reported rows (radii, degrees of P_1 and P_2, zero
Sturm counts, and that the printed bounds are consistent with independent
floating-point quadrature estimates of ||grad Phi|| and lambda_min(H_0)), then prints
a COUNTS line (numbers used in the paper) and its own final line.
Standard library only. Runtime about 2 s on one core.
"""
import json
import math
from fractions import Fraction
import re
import subprocess
import sys
from pathlib import Path

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

HERE = Path(__file__).resolve().parent


def run(script):
    p = subprocess.run([sys.executable, "-B", script], cwd=HERE, capture_output=True, text=True)
    sys.stdout.write(p.stdout)
    sys.stdout.write(p.stderr)
    assert p.returncode == 0, f"{script} exited with {p.returncode}"
    return p.stdout


g = run("gaussian_family.py")
assert g.strip().splitlines()[-1] == "gaussian_family: all assertions held (N_0 = 2, 3, 5, 7)"
rows = re.findall(r"N=(\d): \|\|grad\|\|<=([\d.e+-]+) < ([\d.e+-]+) \(lmin>=([\d.]+), r=(1/\d+)\); "
                  r"Sturm P1:(\d) \(deg (\d+)\), P2:(\d) \(deg (\d+)\) OK", g)
assert [r[0] for r in rows] == ["2", "3", "5", "7"], rows
CENTRES = {"2": ["1.639189"], "3": ["2.500703", "2.628612"],
           "5": ["4.476798", "8.779505", "9.890050", "7.161662"],
           "7": ["6.488053", "19.275487", "34.434418", "40.924757", "34.014302", "20.423444"]}
RADII = {"2": "1/100", "3": "1/100", "5": "1/100", "7": "1/200"}


def float_grad_hess(t):
    """Gradient norm and smallest Hessian eigenvalue of Phi at t by composite Simpson quadrature
    (floating point; an independent plausibility check of the printed exact bounds)."""
    n0 = len(t)
    I = [0.0] * n0
    J = [[0.0] * n0 for _ in range(n0)]
    for (a, b, m) in ((0.0, 1.0, 4000), (1.0, 60.0, 24000)):
        h = (b - a) / m
        for i in range(m + 1):
            s = a + i * h
            w = (1 if i in (0, m) else (4 if i % 2 else 2)) * h / 3 * math.exp(-s)
            terms = [t[k] * s ** k for k in range(n0)]
            P = sum(terms)
            p = [x / P for x in terms]
            for k in range(n0):
                I[k] += w * p[k]
                for j in range(n0):
                    J[k][j] += w * p[k] * p[j]
    g = math.sqrt(sum((I[k] - 1 / n0) ** 2 for k in range(1, n0)))
    H = [[(I[k] if k == j else 0.0) - J[k][j] for j in range(1, n0)] for k in range(1, n0)]
    # smallest eigenvalue by bisection on the Cholesky test of H - x I
    def pd(x):
        n = len(H)
        L = [[0.0] * n for _ in range(n)]
        for i in range(n):
            for j in range(i + 1):
                s_ = H[i][j] - (x if i == j else 0.0) - sum(L[i][k] * L[j][k] for k in range(j))
                if i == j:
                    if s_ <= 0:
                        return False
                    L[i][i] = math.sqrt(s_)
                else:
                    L[i][j] = s_ / L[j][j]
        return True
    lo, hi = 0.0, 1.0
    for _ in range(60):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if pd(mid) else (lo, mid)
    return g, lo


for r in rows:
    n0 = int(r[0])
    assert float(r[1]) < float(r[2]) and r[5] == "0" and r[7] == "0"
    assert r[4] == RADII[r[0]] and int(r[6]) == 2 * n0 - 1 and int(r[8]) == 2 * n0, r
    g_f, lmin_f = float_grad_hess([1.0] + [float(x) for x in CENTRES[r[0]]])
    # printed bounds must be consistent with the independent estimates
    assert float(r[1]) >= g_f * (1 - 1e-3) and float(r[3]) <= lmin_f, (r, g_f, lmin_f)
    assert float(r[3]) >= 0.5 * lmin_f, (r, g_f, lmin_f)
    # the printed right-hand side is (1/2) e^{-2r} mu r with mu the certified lower bound of lambda_min,
    # which the row prints rounded down to 4 decimals: so mu lies in [lmin, lmin + 1e-4]
    rad = float(Fraction(r[4]))
    lo = 0.5 * math.exp(-2 * rad) * float(r[3]) * rad
    hi = 0.5 * math.exp(-2 * rad) * (float(r[3]) + 1e-4) * rad
    assert 0.99 * lo <= float(r[2]) <= hi, (r, lo, hi)
    # and it cannot exceed what the true smallest eigenvalue allows
    assert float(r[2]) <= 0.5 * math.exp(-2 * rad) * lmin_f * rad * (1 + 1e-3), (r, lmin_f)

counts = {
    "gauss": {r[0]: {"grad": r[1], "rhs": r[2], "lmin": r[3], "r": r[4], "deg1": r[6], "deg2": r[8]} for r in rows},
}
print("COUNTS " + json.dumps(counts, sort_keys=True))
print("check: all assertions held: Theorem 4.4 (N_0 = 2, 3, 5, 7)")
