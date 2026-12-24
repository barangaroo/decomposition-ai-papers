#!/usr/bin/env python3
"""Stress tests for version 2 (run from verify/: python3 stress.py; about one minute).

The main verifier and run_all.sh confirm the theorems.  This file tries to break the two safeguards that are new in
version 2 and rechecks, by separate exact arithmetic, the constants that the new lemmas of Section 3.7 and the per-cell
rules of Section 3.2 rely on.  Every check asserts.

  A. Mutations, each of which must be rejected (copies in a temporary directory; the archive is not modified):
     1. C certifier with the mixed-term enclosure of the per-cell rule set to [0, 0];
     2. C certifier with the mixed-term bound halved;
     3. C certifier with the factor 1/3 of the c20 and c02 terms replaced by 1/2;
     4. TENSOR_WIDEN = 0 in the main verifier;
     5. TENSOR_WIDEN = 17 * OMEGA_REP (below the 18.01 * OMEGA_REP required by Lemma H);
     6. per-representation widening of 14_k2 shrunk to 1e-14 (the stability certificate must refuse it);
     7. one pinned constant of the regression check changed (0.0057530 -> 0.0057551, the value without the mixed term).
  B. Exact recomputations (Fractions): the per-cell rule encloses the exact integral of random polynomials on random
     cells; the constants 4 and 14 of Lemma G; the constant 18.01 of Lemma H; the two cone constants of Theorems 4 and 5.
  C. Every Python program in verify/ refuses to run under python -O.
"""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

import os
import random
import shutil
import subprocess
import sys
import tempfile
import time
from fractions import Fraction as Fr

HERE = os.path.dirname(os.path.abspath(__file__))
C_SRC = os.path.join(HERE, "certify_hurwitz14_core.c")
CLANG = ["clang", "-O3", "-std=c99", "-Wall", "-Wextra", "-Werror", "-pthread"]
T0 = time.time()
rejected = 0


def sub(text, old, new):
    assert text.count(old) == 1, f"mutation anchor not found exactly once: {old[:60]}"
    return text.replace(old, new)


def c_self_test(src_text, tmp, tag):
    path = os.path.join(tmp, f"{tag}.c"); exe = os.path.join(tmp, tag)
    with open(path, "w") as f:
        f.write(src_text)
    r = subprocess.run(CLANG + [path, "-o", exe], capture_output=True, text=True)
    assert r.returncode == 0, f"{tag}: compile failed\n{r.stderr}"
    return subprocess.run([exe, "--self-test"], capture_output=True, text=True)


def expect_rejected(name, proc, needle):
    global rejected
    out = proc.stdout + proc.stderr
    assert proc.returncode != 0, f"mutation NOT rejected: {name}"
    assert needle in out, f"mutation {name} failed for an unexpected reason:\n{out[-600:]}"
    rejected += 1
    print(f"  rejected mutation {rejected}: {name}")


with tempfile.TemporaryDirectory() as tmp:
    src = open(C_SRC).read()
    # --- A.1-3: the C per-cell rule ---
    clean = c_self_test(src, tmp, "clean")
    assert clean.returncode == 0 and "CELL_RULE_SELF_TEST passed" in clean.stderr, clean.stderr
    print("  unmutated C certifier: per-cell rule self-test passes for N = 36 and N = 6")
    m1 = sub(src, "Iv err_m = iv_mul(jb.c11, mix);", "Iv err_m = iv_make(0, 0); (void)mix;")
    expect_rejected("mixed term of the per-cell rule removed (C)", c_self_test(m1, tmp, "m1"), "MISMATCH")
    m2 = sub(src, "*mix = iv_make(-mix_abs.hi, mix_abs.hi);", "*mix = iv_make(-mix_abs.hi / 2, mix_abs.hi / 2);")
    expect_rejected("mixed-term bound halved (C)", c_self_test(m2, tmp, "m2"), "MISMATCH")
    m3 = sub(src, "*hs2_3 = iv_div_int(iv_sqr(hs), 3);\n    *hv2_3 = iv_div_int(iv_sqr(hv), 3);",
             "*hs2_3 = iv_div_int(iv_sqr(hs), 2);\n    *hv2_3 = iv_div_int(iv_sqr(hv), 2);")
    expect_rejected("factor 1/3 of the c20, c02 terms replaced by 1/2 (C)", c_self_test(m3, tmp, "m3"), "MISMATCH")

    # --- A.4-6: the widening of the representation matrices (Python) ---
    vdir = os.path.join(tmp, "verify"); shutil.copytree(HERE, vdir, ignore=shutil.ignore_patterns("certify_hurwitz14_core", "__pycache__"))
    ddir = os.path.join(tmp, "data"); os.makedirs(ddir)
    vpath = os.path.join(vdir, "verify_hurwitz14_dichotomy.py")
    vsrc = open(vpath).read()
    env = dict(os.environ, PYTHONDONTWRITEBYTECODE="1")

    def run_import(text, tag):
        with open(vpath, "w") as f:
            f.write(text)
        return subprocess.run([sys.executable, "-c", "import verify_hurwitz14_dichotomy"], cwd=vdir,
                              capture_output=True, text=True, env=env)
    ok = run_import(vsrc, "clean")
    assert ok.returncode == 0, ok.stderr[-600:]
    print("  unmutated main verifier: module-level widening checks pass")
    expect_rejected("TENSOR_WIDEN = 0", run_import(sub(vsrc, 'TENSOR_WIDEN = mp.mpf("18.01") * OMEGA_REP\n',
                                                        'TENSOR_WIDEN = mp.mpf(0)\n'), "m4"), "TENSOR_WIDEN below")
    expect_rejected("TENSOR_WIDEN = 17 * OMEGA_REP", run_import(sub(vsrc, 'TENSOR_WIDEN = mp.mpf("18.01") * OMEGA_REP\n',
                                                                     'TENSOR_WIDEN = mp.mpf(17) * OMEGA_REP\n'), "m5"),
                    "TENSOR_WIDEN below")
    with open(vpath, "w") as f:
        f.write(sub(vsrc, '"14_k2": mp.mpf(10) ** -12,', '"14_k2": mp.mpf(10) ** -14,'))
    t6 = time.time()
    p6 = subprocess.run([sys.executable, "certify_reps_hurwitz14.py"], cwd=vdir, capture_output=True, text=True, env=env)
    expect_rejected("widening of 14_k2 shrunk to 1e-14 (stability certificate)", p6, "exceeds widening")
    print(f"    (stability-certificate mutation took {time.time() - t6:.0f} s)")
    with open(vpath, "w") as f:
        f.write(vsrc)

    # --- A.7: the regression pins ---
    import importlib.util
    spec = importlib.util.spec_from_file_location("pins_src", os.path.join(HERE, "check_constants_hurwitz14.py"))
    pin_text = open(os.path.join(HERE, "check_constants_hurwitz14.py")).read()
    start = pin_text.index("PINS = ["); end = pin_text.index("]\n", start) + 2
    ns = {}
    exec(pin_text[start:end], ns)
    pins = ns["PINS"]
    assert len(pins) >= 40
    good = os.path.join(tmp, "good.out"); bad = os.path.join(tmp, "bad.out")
    with open(good, "w") as f:
        f.write("\n".join(pins) + "\n")
    slope_line = [p for p in pins if "0.0057530" in p]
    assert len(slope_line) == 1
    with open(bad, "w") as f:
        f.write("\n".join(p.replace("0.0057530", "0.0057551") for p in pins) + "\n")
    pg = subprocess.run([sys.executable, os.path.join(HERE, "check_constants_hurwitz14.py"), good], capture_output=True, text=True)
    assert pg.returncode == 0 and "REGRESSION PINS PASSED" in pg.stdout, pg.stdout[-400:] + pg.stderr[-400:]
    print(f"  unmutated pin check: all {len(pins)} pinned lines found")
    expect_rejected("cone slope pinned value changed to 0.0057551",
                    subprocess.run([sys.executable, os.path.join(HERE, "check_constants_hurwitz14.py"), bad],
                                   capture_output=True, text=True), "regression pin(s) missing")

# --- B.1: the per-cell rule on random polynomials, in exact rational arithmetic ---
def iv_mul(a, b):
    ps = [a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1]]
    return (min(ps), max(ps))


def iv_add(a, b):
    return (a[0] + b[0], a[1] + b[1])


def iv_pow(a, k):
    lo, hi = a
    if k == 0:
        return (Fr(1), Fr(1))
    vals = [lo ** k, hi ** k]
    if k % 2 == 0 and lo <= 0 <= hi:
        return (Fr(0), max(vals))
    return (min(vals), max(vals))


def ev_box(poly, U, W):  # natural interval extension of a polynomial over the box U x W
    r = (Fr(0), Fr(0))
    for (i, j), c in poly.items():
        t = iv_mul(iv_pow(U, i), iv_pow(W, j))
        r = iv_add(r, (min(c * t[0], c * t[1]), max(c * t[0], c * t[1])))
    return r


def deriv(poly, di, dj):
    out = {}
    for (i, j), c in poly.items():
        if i >= di and j >= dj:
            k = c
            for t in range(di):
                k *= (i - t)
            for t in range(dj):
                k *= (j - t)
            out[(i - di, j - dj)] = out.get((i - di, j - dj), 0) + k
    return out


def exact_integral(poly, h):  # over [-h, h]^2, polynomial in the offsets u, w from the midpoint
    s = Fr(0)
    for (i, j), c in poly.items():
        if i % 2 == 0 and j % 2 == 0:
            s += c * Fr(2 * h ** (i + 1), i + 1) * Fr(2 * h ** (j + 1), j + 1)
    return s


random.seed(20261223)
n_poly, n_free_miss = 500, 0
for _ in range(n_poly):
    deg = random.randint(2, 6)
    poly = {(i, j): Fr(random.randint(-9, 9), random.randint(1, 5))
            for i in range(deg + 1) for j in range(deg + 1 - i) if random.random() < 0.6}
    h = Fr(1, random.choice([2, 3, 8, 12, 72]))
    U = W = (-h, h)
    A = 4 * h * h
    c20 = ev_box({k: v / 2 for k, v in deriv(poly, 2, 0).items()}, U, W)
    c02 = ev_box({k: v / 2 for k, v in deriv(poly, 0, 2).items()}, U, W)
    c11 = ev_box(deriv(poly, 1, 1), U, W)
    f0 = poly.get((0, 0), Fr(0))
    sq = A * h * h / 3                     # = int u^2 = int w^2 over the cell
    base = iv_add((A * f0, A * f0), iv_add(iv_mul(c20, (sq, sq)), iv_mul(c02, (sq, sq))))
    full = iv_add(base, iv_mul(c11, (-h ** 4, h ** 4)))   # h^4 = int |u| |w| over the cell
    I = exact_integral(poly, h)
    assert full[0] <= I <= full[1], f"per-cell rule fails to enclose the exact integral: {poly}, h = {h}"
    if not (base[0] <= I <= base[1]):
        n_free_miss += 1
print(f"  per-cell rule with the mixed term encloses the exact integral of {n_poly} random polynomials (degree <= 6)")
print(f"  illustrative, no verdict: the rule without the mixed term missed the exact integral in {n_free_miss} of these "
      f"{n_poly} cases")


# --- B.2: the constants of Lemma G (stability) ---
def sqrt_hi(x, prec=10 ** 30):  # rational upper bound for sqrt(x), x > 0
    lo, hi = Fr(0), max(Fr(1), x)
    for _ in range(200):
        mid = (lo + hi) / 2
        if mid * mid >= x:
            hi = mid
        else:
            lo = mid
        if hi - lo < Fr(1, prec):
            break
    return hi


eps = Fr(1, 10 ** 6)
g = d = eps                                       # a(g, d) and b(g, d) below are increasing in g and d
s_ = sqrt_hi(1 + g)                               # >= (1 + gamma)^(1/2)
k_ = sqrt_hi(1 / (1 - g))                         # >= (1 - gamma)^(-1/2)
beta = g + 4 * d * k_ * (1 + g)
E = g * s_ + d * (s_ + 4 * k_ * (1 + g))
a_coef = s_ + (2 + beta) * (s_ + E)               # coefficient of gamma
b_coef = s_ + 4 * k_ * (1 + g) + 4 * k_ * (1 + g) * (2 + beta) * (s_ + E)   # coefficient of delta
assert beta < Fr(1, 2) and a_coef <= 4 and b_coef <= 14, (float(a_coef), float(b_coef))
print(f"  Lemma G: for gamma, delta <= 1e-6 the bound is gamma*a + delta*b with a <= {float(a_coef):.7f} <= 4, "
      f"b <= {float(b_coef):.7f} <= 14 (exact rationals)")

# --- B.3: the constant of Lemma H (tensor widening) ---
om = Fr(1, 10 ** 12)
assert 18 * om * (1 + om) ** 17 <= Fr(1801, 100) * om
assert (1 + om) ** 18 - 1 <= 18 * om * (1 + om) ** 17
print("  Lemma H: (1+w)^18 - 1 <= 18 w (1+w)^17 <= 18.01 w for w = 1e-12 (exact rationals)")

# --- B.4: the cone constants of Theorems 4(a) and 5(a) ---
assert Fr("0.0660977") ** 2 >= 132 * Fr("0.0057530") ** 2
assert Fr("0.0519945") ** 2 >= 42 * Fr("0.0080229") ** 2
for m in (12, 7):  # equality case of ||A||_F^2 <= m(m-1)s^2 for traceless A with least eigenvalue -s
    diag = [Fr(-1)] * (m - 1) + [Fr(m - 1)]
    assert sum(diag) == 0 and sum(x * x for x in diag) == m * (m - 1)
print("  cone constants: 0.0660977/sqrt(132) >= 0.0057530 and 0.0519945/sqrt(42) >= 0.0080229 (exact rationals)")

# --- C: python -O refusal of every Python program in verify/ ---
pyfiles = sorted([f for f in os.listdir(HERE) if f.endswith(".py")] +
                 [os.path.join("cleanroom", f) for f in os.listdir(os.path.join(HERE, "cleanroom")) if f.endswith(".py")])
for f in pyfiles:
    r = subprocess.run([sys.executable, "-O", os.path.join(HERE, f)], capture_output=True, text=True)
    assert r.returncode != 0 and "Verification requires assertions" in r.stderr, f"{f} runs under python -O"
print(f"  python -O refused by all {len(pyfiles)} Python programs in verify/")

assert rejected == 7
print(f"STRESS PASSED: rejected {rejected} mutations, per-cell rule exact on {n_poly} polynomials, "
      f"Lemma G and H constants and cone constants rechecked ({time.time() - T0:.0f} s)")
