"""Stress tests for the three checkers and the 11-colouring certificate.

1. python -O is refused by every checker.
2. Independent recomputation: the three checkers return the same exact fraction d*^2.
3. Base cases with known answers: square-grid colourings with 4 and 9 colours (d*^2 = 1/2 and 2), whose
   Voronoi diagrams have degenerate four-cell vertices.
4. Invariances: a unimodular change of period basis, a common translation of all sites and a uniform
   scaling leave d*^2 unchanged.
5. Mutations that must be rejected: a claimed bound just above the true value, a merged colour,
   moved sites, a stretched period lattice, a repeated site, a site outside the period, a missing colour.
6. A floating-point sampling check of the theorem itself: points are coloured from the definition (nearest
   site), without Voronoi cells, and every sampled pair of one colour must obey one of the two distance
   bounds in the proof of Lemma 2 (at most D, or at least d0 D; D taken from checker C), so that no pair has
   distance in [1, 1.73724] after the scaling of Lemma 2.
Prints "stress: all checks passed" only if every assertion holds.
"""
import copy
import json
import os
import random
import subprocess
import sys
from fractions import Fraction as Fr

if not __debug__:
    sys.exit("Verification requires assertions: do not run with python -O")

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import check_halfplane as A          # noqa: E402
import check_delaunay as B           # noqa: E402
import check_minkowski as C          # noqa: E402

CERT = os.path.join(HERE, "k11_colouring.json")
CLAIM = "3.0180028176"               # 1.73724^2
D_CLAIM = 1.73724
TMP = os.path.join(HERE, "_stress_tmp.json")


def quiet(f, *args):
    import io
    import contextlib
    buf = io.StringIO()
    with contextlib.redirect_stdout(buf):
        return f(*args)


def run_on(J, checker, claim="0"):
    json.dump(J, open(TMP, "w"))
    try:
        return quiet(checker.main, TMP, claim)
    finally:
        os.remove(TMP)


def rejected(J, checker, claim=CLAIM):
    try:
        run_on(J, checker, claim)
    except (AssertionError, ZeroDivisionError, ValueError, IndexError):
        return True
    return False


def frac_str(x):
    return str(Fr(x))


J0 = json.load(open(CERT))
n_ok = 0

# 1. -O refusal
for name in ("check_halfplane.py", "check_delaunay.py", "check_minkowski.py"):
    r = subprocess.run([sys.executable, "-O", os.path.join(HERE, name)], capture_output=True, text=True)
    assert r.returncode != 0 and "Verification requires assertions" in (r.stdout + r.stderr), name
    n_ok += 1
print("1. python -O refused by all three checkers")

# 2. independent recomputation
ra = quiet(A.main, CERT, CLAIM)
rb = quiet(B.main, CERT, CLAIM)
rc = quiet(C.main, CERT, CLAIM)
assert ra == rb == rc, "checkers disagree"
assert ra > Fr(CLAIM) and Fr("1.73724") ** 2 == Fr(CLAIM)
n_ok += 1
print("2. checkers A, B, C agree exactly: d*^2 ~ %.15f" % float(ra))


# 3. base cases
def square_grid(m):
    return {"k": m * m, "B": [[str(m), "0"], ["0", str(m)]],
            "F": [[frac_str(Fr(2 * a + 1, 2 * m)), frac_str(Fr(2 * b + 1, 2 * m))] for a in range(m) for b in range(m)],
            "c": list(range(m * m))}


for m, want in ((2, Fr(1, 2)), (3, Fr(2))):
    for chk in (A, B, C):
        got = run_on(square_grid(m), chk)
        assert got == want, (m, chk.__name__, got)
        n_ok += 1
print("3. square grids: d*^2 = 1/2 (4 colours) and 2 (9 colours) from all three checkers")

# 4. invariances
Bm = [[Fr(x) for x in r] for r in J0["B"]]
Fm = [[Fr(x) for x in r] for r in J0["F"]]
# new basis rows: B0' = B0 + B1, B1' = B1  (U = [[1,1],[0,1]]); fractional coords f' = f U^{-1}: (f0, f1 - f0)
J1 = copy.deepcopy(J0)
J1["B"] = [[frac_str(Bm[0][0] + Bm[1][0]), frac_str(Bm[0][1] + Bm[1][1])], [frac_str(Bm[1][0]), frac_str(Bm[1][1])]]
J1["F"] = [[frac_str(f[0]), frac_str((f[1] - f[0]) % 1)] for f in Fm]
J2 = copy.deepcopy(J0)
J2["F"] = [[frac_str((f[0] + Fr(3, 7)) % 1), frac_str((f[1] + Fr(5, 11)) % 1)] for f in Fm]
J3 = copy.deepcopy(J0)
J3["B"] = [[frac_str(Fr(7, 5) * x) for x in r] for r in Bm]
for Jx, label in ((J1, "basis change"), (J2, "translation"), (J3, "scaling")):
    for chk in (A, C):
        assert run_on(Jx, chk) == ra, label
        n_ok += 1
print("4. basis change, translation and scaling leave d*^2 unchanged (checkers A and C)")

# 5. mutations
muts = []
muts.append(("claim above the true value", J0, "3.0180095"))
Jm = copy.deepcopy(J0); Jm["k"] = 10; Jm["c"] = [x if x != 10 else 0 for x in Jm["c"]]
muts.append(("colours 0 and 10 merged", Jm, CLAIM))
for i, (dx, dy) in enumerate([(1, 0), (0, 1), (-1, 0), (0, -1), (1, 1)]):
    Jm = copy.deepcopy(J0)
    f = Fm[i]
    Jm["F"][i] = [frac_str((f[0] + Fr(dx, 1000)) % 1), frac_str((f[1] + Fr(dy, 1000)) % 1)]
    muts.append(("site %d moved by (%d,%d)/1000" % (i, dx, dy), Jm, CLAIM))
Jm = copy.deepcopy(J0); Jm["B"] = [[frac_str(Fr(1001, 1000) * r[0]), frac_str(r[1])] for r in Bm]
muts.append(("lattice stretched by 1.001 in x", Jm, CLAIM))
Jm = copy.deepcopy(J0); Jm["F"][1] = Jm["F"][0]
muts.append(("repeated site", Jm, CLAIM))
Jm = copy.deepcopy(J0); Jm["F"][2] = ["1", Jm["F"][2][1]]
muts.append(("site outside the period", Jm, CLAIM))
Jm = copy.deepcopy(J0); Jm["c"] = [0] + Jm["c"][1:-1] + [0]
muts.append(("missing colour", Jm, CLAIM))
for label, Jm, cl in muts:
    for chk in (A, C):
        assert rejected(Jm, chk, cl), ("mutation accepted", label, chk.__name__)
        n_ok += 1
for label, Jm, cl in muts[:2]:
    assert rejected(Jm, B, cl), ("mutation accepted", label, "B")
    n_ok += 1
print("5. %d mutations rejected (checkers A and C; first two also by B)" % len(muts))

# 6. sampling check of the theorem from the definition (floating point, independent of Voronoi code)
Bf = [[float(x) for x in r] for r in Bm]
S = [(f[0] * Bf[0][0] + f[1] * Bf[1][0], f[0] * Bf[0][1] + f[1] * Bf[1][1]) for f in [[float(x) for x in r] for r in Fm]]
col = J0["c"]
sites = [(S[i][0] + a * Bf[0][0] + b * Bf[1][0], S[i][1] + a * Bf[0][1] + b * Bf[1][1], i, a, b)
         for i in range(len(S)) for a in range(-4, 5) for b in range(-4, 5)]
ratio = float(ra)
# unscaled units: same-cell distances must be <= D and same-colour distances across cells >= d* D
Sx = [(f[0] * Bm[0][0] + f[1] * Bm[1][0], f[0] * Bm[0][1] + f[1] * Bm[1][1]) for f in Fm]
cells = [C.voronoi_cell(i, Sx, Bm, 2 * (C.sq(Bm[0]) + C.sq(Bm[1])))[0] for i in range(len(Sx))]
D = float(max(C.sq(C.sub(p, q)) for P in cells for p in P for q in P)) ** 0.5
rng = random.Random(20261224)
pts = []
for _ in range(1500):
    u, v = rng.uniform(-1.2, 1.2), rng.uniform(-1.2, 1.2)
    x, y = u * Bf[0][0] + v * Bf[1][0], u * Bf[0][1] + v * Bf[1][1]
    s = min(sites, key=lambda p: (p[0] - x) ** 2 + (p[1] - y) ** 2)
    pts.append((x, y, col[s[2]], (s[2], s[3], s[4])))
same_cell_max = 0.0
other_cell_min = 9.0
for i in range(len(pts)):
    xi, yi, ci, ki = pts[i]
    for j in range(i + 1, len(pts)):
        xj, yj, cj, kj = pts[j]
        if ci != cj:
            continue
        d = ((xi - xj) ** 2 + (yi - yj) ** 2) ** 0.5
        if ki == kj:
            same_cell_max = max(same_cell_max, d)
        else:
            other_cell_min = min(other_cell_min, d)
assert same_cell_max <= D + 1e-9
assert other_cell_min >= ratio ** 0.5 * D - 1e-9
assert other_cell_min / same_cell_max > D_CLAIM
n_ok += 1
print("6. sampling: 1500 points, largest same-cell distance %.6f, smallest same-colour distance across cells %.6f"
      % (same_cell_max, other_cell_min))
print("stress: all checks passed (%d assertion groups)" % n_ok)
