#!/usr/bin/env python3
"""Stress tests that try to break the certificates of this archive.

Written separately from verify_global_py.py and verify_global_cpp.cpp; it shares no code with them.
Every check is an assertion or an explicit raise; a failure exits non-zero.

  A. Constants: theta_4 isolated by bisection in exact rationals; C_4, U_1D, q*, the twins, collar disjointness.
  B. Exterior region (some h_m >= 4096): the five quadratic test functions, at random and boundary schedules.
  C. Pointwise recomputation at random schedules in [0,4096]^4: find the leaf of the stored partition that
     contains the point and recompute its lower bound at that point by running gradient descent exactly on the
     one-dimensional test function (bulk leaves) or by rebuilding the six-point Gram certificate and checking
     its 30 interpolation inequalities at that point (rank-5 boxes). Collar points: exact distance to the twin.
  D. Theorem 2: random one-dimensional 1-smooth convex functions (piecewise quadratic), exact gradient descent
     at h_1D; the ratio must stay <= U_1D.
  E. Numerical performance-estimation SDP (needs numpy + cvxpy; skipped with a message if absent):
     Phi(twins) ~ C_4 and Phi(h) > C_4 at random schedules near and away from the twins.
  F. Mutations: corrupted certificate files must make the C++ verifier fail (needs clang++); corrupted inputs
     to the checks above must be rejected.
"""
import json
import os
import random
import shutil
import subprocess
import sys
import tempfile
import time
from fractions import Fraction as Fr

if not __debug__:
    raise AssertionError("refusing to run under python -O: run with assertions enabled")

HERE = os.path.dirname(os.path.abspath(__file__))
CERT = os.path.join(os.path.dirname(HERE), "certificates")
RNG = random.Random(20261224)
T0 = time.time()


def load(name):
    with open(os.path.join(CERT, name), encoding="utf-8") as fh:
        return json.load(fh)


def rat(pair):
    return Fr(int(pair[0]), int(pair[1]))


# ---------------------------------------------------------------- A. constants
def pval(c, x):
    r = Fr(0)
    for a in reversed(c):
        r = r * x + a
    return r


MINPOLY = [-7, 0, 0, 0, 22, 0, 0, 0, 1]          # theta^8 + 22 theta^4 - 7
lo, hi = Fr(74839619, 10**8), Fr(74839620, 10**8)
assert pval(MINPOLY, lo) < 0 < pval(MINPOLY, hi)
# p'(t) = 8t^7 + 88t^3 > 0 for t > 0, so the positive root is unique; bisect to width 2^-120
for _ in range(100):
    mid = (lo + hi) / 2
    if pval(MINPOLY, mid) < 0:
        lo = mid
    else:
        hi = mid
assert hi - lo < Fr(1, 2**120)

CPOLY = [Fr(c, 64) for c in [11, 11, -11, -27, 1, 1, -1, -1]]
HA_POLY = [[-44, 0, 260, 0, -4, 0, 12, 0], [88, 0, 0, 0, 8, 0, 0, 0], [0, 108, 0, 260, 0, 4, 0, 12], [96, 0, 0, 0, 0, 0, 0, 0]]


def enclose(coeffs):
    """Interval [a,b] for sum c_k theta^k with theta in [lo,hi] (lo > 0): monotone pieces by sign of c_k."""
    a = b = Fr(0)
    for k, c in enumerate(coeffs):
        c = Fr(c)
        u, v = c * lo**k, c * hi**k
        a += min(u, v)
        b += max(u, v)
    return a, b


C4 = enclose(CPOLY)
HA = [tuple(x / 64 for x in enclose(p)) for p in HA_POLY]
HB = [HA[1], HA[0], HA[2], HA[3]]
QSTAR = Fr(155851, 5000000)
U1D = Fr(62339, 2000000)
RHO = Fr(5, 64)
assert C4[1] - C4[0] < Fr(1, 10**30)
assert U1D < C4[0] and C4[1] < QSTAR, "U_1D < C_4 < q* fails"
assert abs(float(C4[0]) - 0.031169778960345) < 1e-14
# twins: h_1 = sqrt(2) exactly (theta^4 = 8 sqrt(2) - 11), h_3 = 3/2
assert HA[1][0] ** 2 < 2 < HA[1][1] ** 2 and HA[3] == (Fr(3, 2), Fr(3, 2))
assert HA[0][0] - HA[1][1] > 2 * RHO, "collar balls not disjoint"
print(f"A. constants: theta_4 isolated to 2^-120; U_1D < C_4 < q*; C_4 = {float(C4[0]):.15f}; "
      f"h_A = ({', '.join(f'{float(x[0]):.12f}' for x in HA)}); |h_A-h_B|_inf - 2 rho = {float(HA[0][0]-HA[1][1]-2*RHO):.6f} > 0")


# A2. exact identities in Q(theta_4): f-composability data and the basic constructions of Grimmer-Shu-Wang
def pmul(a, b):
    r = [Fr(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            r[i + j] += Fr(x) * Fr(y)
    while len(r) > 8:                        # reduce with theta^8 = 7 - 22 theta^4
        c = r.pop()
        k = len(r) - 8
        r[k] += 7 * c
        r[k + 4] -= 22 * c
    return r + [Fr(0)] * (8 - len(r))


def padd(*ps):
    r = [Fr(0)] * 8
    for p in ps:
        for i, x in enumerate(p):
            r[i] += Fr(x)
    return r


def psc(c, p):
    return [Fr(c) * Fr(x) for x in p]


def is_zero(p):
    return all(x == 0 for x in p)


ONE = [Fr(1)] + [Fr(0)] * 7
TH4 = [Fr(0)] * 4 + [Fr(1)] + [Fr(0)] * 3
SQRT2 = psc(Fr(1, 8), padd(TH4, psc(11, ONE)))           # theta^4 = 8 sqrt2 - 11
c4 = [Fr(c, 64) for c in [11, 11, -11, -27, 1, 1, -1, -1]]
hA = [[Fr(c, 64) for c in row] for row in HA_POLY]
assert is_zero(padd(pmul(SQRT2, SQRT2), psc(-2, ONE))), "sqrt2 identity"
assert is_zero(padd(hA[1], psc(-1, SQRT2))), "h_A1 = sqrt 2"
S_A = padd(*hA)
assert is_zero(padd(pmul(psc(2, c4), padd(ONE, psc(2, S_A))), psc(-1, ONE))), "2 C_4 (1 + 2 sum h) = 1"
prod = ONE
for row in hA:
    d = padd(row, psc(-1, ONE))
    prod = pmul(prod, pmul(d, d))
assert is_zero(padd(prod, psc(-2, c4))), "prod (h_m - 1)^2 = 2 C_4"
# s-join of [sqrt2] (rate alpha = sqrt2 - 1) with the empty schedule (rate 1): middle step mu1 = h_A0, with
# (2 alpha (mu1 - 1) + alpha + 1)^2 = alpha^2 + 6 alpha + 1 and 2 alpha (mu1 - 1) + alpha + 1 > 0
al = padd(SQRT2, psc(-1, ONE))
mu1, mu2 = hA[0], hA[2]
lhs = padd(pmul(psc(2, al), padd(mu1, psc(-1, ONE))), al, ONE)
assert is_zero(padd(pmul(lhs, lhs), psc(-1, padd(pmul(al, al), psc(6, al), ONE)))), "s-join middle step"
assert enclose(lhs)[0] > 0
# its rate alpha2 = alpha/(1 + alpha mu1); f-join with [3/2] (rate 1/4): mu2^2 = 1 + 2/alpha2, i.e.
# alpha mu2^2 - alpha - 2 (1 + alpha mu1) = 0, mu2 > 0; joined rate (alpha2/2)/(alpha2 + 1 + alpha2 mu2) = 2 C_4
den = padd(ONE, pmul(al, mu1))
assert is_zero(padd(pmul(al, pmul(mu2, mu2)), psc(-1, al), psc(-2, den))), "f-join middle step"
assert enclose(mu2)[0] > 0 and HA[3] == (Fr(3, 2), Fr(3, 2))
assert is_zero(padd(psc(Fr(1, 2), al), psc(-1, pmul(psc(2, c4), padd(al, den, pmul(al, mu2)))))), "joined rate"
print("A2. exact identities in Q(theta_4): 2C_4 = 1/(1+2 sum h_A) = prod (h_A,m - 1)^2; h_A, h_B are the s-join/f-join "
      "constructions (empty . ([empty . empty] or reversed)) . (empty . empty) with rate 2C_4")


# ------------------------------------------------------- 1D gradient descent tools
def gd_1d(grad, x0, h):
    xs = [x0]
    for hk in h:
        xs.append(xs[-1] - hk * grad(xs[-1]))
    return xs


def clamp_fns(a, b):
    """g(u) = clamp(u, -b, a), f(u) its 1-smooth convex primitive with f(0) = 0 (a, b > 0)."""
    def g(u):
        return -b if u <= -b else (a if u >= a else u)

    def f(u):
        if u <= -b:
            return -b * u - b * b / 2
        if u >= a:
            return a * u - a * a / 2
        return u * u / 2
    return f, g


def rate_quad(mu, h):
    xs = gd_1d(lambda u: mu * u, Fr(1), h)
    return mu * xs[-1] ** 2 / 2


def rate_clamp(a, b, h):
    f, g = clamp_fns(a, b)
    xs = gd_1d(g, Fr(1), h)
    return f(xs[-1]), xs


# ------------------------------------------------------- B. exterior region
MUS = [Fr(1), Fr(2, 3), Fr(1, 2), Fr(2, 5), Fr(1, 3)]


def exterior_rate(h):
    """Best of the five quadratics whose root window (1/mu - 1/4, 1/mu + 1/4) avoids every h_m."""
    best = None
    for mu in MUS:
        r = 1 / mu
        if all(not (r - Fr(1, 4) < hm < r + Fr(1, 4)) for hm in h):
            v = rate_quad(mu, h)
            best = v if best is None or v > best else best
    assert best is not None, "pigeonhole failed"
    return best


n_ext = 0
cases = []
for _ in range(1500):
    h = [Fr(RNG.randint(0, 4096 * 64), 64) for _ in range(4)]
    m0 = RNG.randrange(4)
    h[m0] = Fr(4096) + Fr(RNG.randint(0, 10**9), RNG.randint(1, 1000))
    cases.append(h)
# boundary cases: exactly 4096, other steps sitting on window edges and roots
for m0 in range(4):
    for edges in ([1, Fr(3, 2), 2, Fr(5, 2)], [Fr(3, 4), Fr(5, 4), Fr(7, 4), Fr(9, 4)], [Fr(5, 4), Fr(7, 4), Fr(9, 4), Fr(11, 4)], [0, 0, 0, 0]):
        h = [Fr(x) for x in edges]
        h[m0] = Fr(4096)
        cases.append(h)
for h in cases:
    assert exterior_rate(h) >= Fr(1, 10) > QSTAR
    n_ext += 1
print(f"B. exterior: {n_ext} schedules with max h_m >= 4096 (incl. 16 boundary cases): rate >= 1/10 > q* each")

# ------------------------------------------------------- C. pointwise recomputation
bulk = load("obsf_n4_compact_cover.json")
inner = load("theorem_a_interior_boxes.json")
assert bulk["root_box"] == [[0, 4096]] * 4 and bulk["coord_scale_denom"] == 8 and inner["coord_scale_denom"] == 256
assert rat(bulk["threshold_q_star"]) == QSTAR == rat(inner["threshold_q_star"]) and rat(inner["rho"]) == RHO
MU_BANK = [rat(x) for x in bulk["mu_bank"]]
AB_BANK = [(rat(x[0]), rat(x[1])) for x in bulk["ab_huber_bank"]]

leaves = []   # (lo, hi, kind, data) with exact rational corners
for L in bulk["certified_leaves"]:
    leaves.append(([Fr(x, 8) for x in L["lo8"]], [Fr(x, 8) for x in L["hi8"]], "bulk", L["w"]))
for B in inner["rank5_boxes"]:
    leaves.append(([Fr(x, 256) for x in B["lo256"]], [Fr(x, 256) for x in B["hi256"]], "rank5", B))
for B in inner["collar_A_boxes"]:
    leaves.append(([Fr(x, 256) for x in B["lo256"]], [Fr(x, 256) for x in B["hi256"]], "collarA", None))
for B in inner["collar_B_boxes"]:
    leaves.append(([Fr(x, 256) for x in B["lo256"]], [Fr(x, 256) for x in B["hi256"]], "collarB", None))
assert len(leaves) == 9383
vol = sum((lambda l, h: (h[0]-l[0])*(h[1]-l[1])*(h[2]-l[2])*(h[3]-l[3]))(l, h) for l, h, _, _ in leaves)
assert vol == Fr(4096) ** 4, "leaf volumes do not add up to the cube"

# bucket leaves by the integer cell of coordinate 0 they meet
buckets = {}
for idx, (l, h, _, _) in enumerate(leaves):
    k0, k1 = int(l[0]), int(h[0]) if h[0] == int(h[0]) else int(h[0]) + 1
    for k in range(k0, min(k1, k0 + 4097) + 1):
        buckets.setdefault(k, []).append(idx)


def containing(pt):
    out = []
    for k in {int(pt[0]), int(pt[0]) - 1}:
        for idx in buckets.get(k, []):
            l, h, _, _ = leaves[idx]
            if all(l[m] <= pt[m] <= h[m] for m in range(4)):
                out.append(idx)
    return sorted(set(out))


def sym_huber_rate(h):
    s = sum(h)
    d = 1 / (1 + 2 * s)                         # Huber threshold: f = d|u| - d^2/2 outside [-d, d]
    v, xs = rate_clamp(d, d, h)
    assert all(x >= d for x in xs), "sym Huber: iterate left the linear part"
    assert v == Fr(1) / (2 * (1 + 2 * s))
    return v


def overshoot_rate(h, m):
    spre, spost = sum(h[:m], Fr(0)), sum(h[m + 1:], Fr(0))
    assert h[m] > 1
    a = 1 / (1 + spre)
    b = a * (h[m] - 1) / (1 + 2 * spost)
    v, xs = rate_clamp(a, b, h)
    assert all(x >= a for x in xs[:m + 1]) and all(x <= -b for x in xs[m + 1:]), "overshoot path not as designed"
    assert v == (h[m] - 1) ** 2 / (2 * (1 + spre) ** 2 * (1 + 2 * spost))
    return v


def bulk_rate(w, h):
    t = w["type"]
    if t == "quad":
        return rate_quad(MU_BANK[int(w["mu_idx"])], h)
    if t == "sym_huber":
        return sym_huber_rate(h)
    if t == "asym_huber":
        return overshoot_rate(h, int(w["m"]))
    if t == "ab_huber":
        a, b = AB_BANK[int(w["ab_idx"])]
        return rate_clamp(a, b, h)[0]
    raise ValueError(t)


Q_PAIRS = [(r, c) for r in range(5) for c in range(r, 5) if (r, c) != (0, 0)]


def ldl_pd(M):
    n = len(M)
    A = [row[:] for row in M]
    for k in range(n):
        if A[k][k] <= 0:
            return False
        for i in range(k + 1, n):
            f = A[i][k] / A[k][k]
            for j in range(k, n):
                A[i][j] -= f * A[k][j]
    return True


def rank5_point(B, h):
    """Rebuild the certificate's Gram matrix and function values at the point h; return (min slack, f_5)."""
    den = int(B["den"])
    Q = [[Fr(0)] * 5 for _ in range(5)]
    Q[0][0] = Fr(1)
    for (r, c), v in zip(Q_PAIRS, B["Q_num"]):
        Q[r][c] = Q[c][r] = Fr(int(v), den)
    assert ldl_pd(Q), "Q not positive definite"
    piv, vden = int(B["piv"]), int(B["v_den"])
    keep = [j for j in range(6) if j != piv]
    U = [[Fr(0)] * 5 for _ in range(6)]
    for ci, r in enumerate(keep):
        U[r][ci] = Fr(1)
        U[piv][ci] = Fr(-int(B["v_num"][ci]), vden)
    assert U[0] == [1, 0, 0, 0, 0]
    P = [[sum(U[r][a] * Q[a][b] * U[c][b] for a in range(5) for b in range(5)) for c in range(6)] for r in range(6)]
    lo = [Fr(x, 256) for x in B["lo256"]]
    hi = [Fr(x, 256) for x in B["hi256"]]
    ctr = [(lo[m] + hi[m]) / 2 for m in range(4)]
    fv = [Fr(0)] + [Fr(int(x), den) + sum(Fr(int(g), den) * (h[m] - ctr[m]) for m, g in enumerate(row))
                    for x, row in zip(B["f_num"], B["g_num"])]
    # coordinates in the basis (x0 - x*, g1, ..., g5): node 0 = x* (gradient 0), node k+1 = x_k
    X = [[Fr(0)] * 6 for _ in range(6)]
    G = [[Fr(0)] * 6 for _ in range(6)]
    for k in range(1, 6):
        X[k][0] = Fr(1)
        for j in range(1, k):
            X[k][j] = -h[j - 1]
        G[k][k] = Fr(1)

    def ip(u, v):
        return sum(u[a] * P[a][b] * v[b] for a in range(6) for b in range(6) if u[a] and v[b])
    worst = None
    for i in range(6):
        for j in range(6):
            if i == j:
                continue
            dx = [X[i][a] - X[j][a] for a in range(6)]
            dg = [G[i][a] - G[j][a] for a in range(6)]
            s = fv[i] - fv[j] - ip(G[j], dx) - ip(dg, dg) / 2
            worst = s if worst is None or s < worst else worst
    return worst, fv[5]


def dist_inf_upper(pt, twin):
    return max(max(pt[m] - twin[m][0], twin[m][1] - pt[m]) for m in range(4))


samples = []
for _ in range(1200):   # uniform on the whole cube
    samples.append([Fr(RNG.randint(0, 4096 * 2**20), 2**20) for _ in range(4)])
for _ in range(2400):   # the basin [0,8]^4 where the leaves are small
    samples.append([Fr(RNG.randint(0, 8 * 2**24), 2**24) for _ in range(4)])
for twin in (HA, HB):   # just inside and just outside the collar balls
    for _ in range(600):
        r = RHO * Fr(RNG.randint(1, 1300), 1000)
        samples.append([twin[m][0] + r * Fr(RNG.randint(-2**20, 2**20), 2**20) for m in range(4)])
for _ in range(400):    # leaf corners, faces and edges (boundary cases)
    l, h, _, _ = leaves[RNG.randrange(len(leaves))]
    samples.append([RNG.choice([l[m], h[m], (l[m] + h[m]) / 2]) for m in range(4)])
samples = [s for s in samples if all(0 <= x <= 4096 for x in s)]

stats = {"bulk": 0, "rank5": 0, "collarA": 0, "collarB": 0}
min_margin = {"bulk": None, "rank5": None}
for pt in samples:
    ids = containing(pt)
    assert ids, f"point {[float(x) for x in pt]} not covered"
    for idx in ids:
        l, h, kind, data = leaves[idx]
        stats[kind] += 1
        if kind == "bulk":
            v = bulk_rate(data, pt)
            assert v >= QSTAR, f"bulk leaf {idx}: rate {float(v)} < q* at {[float(x) for x in pt]}"
            mm = v - QSTAR
        elif kind == "rank5":
            s, f5 = rank5_point(data, pt)
            assert s >= 0, f"rank-5 box {idx}: interpolation slack {float(s)} < 0"
            assert f5 >= QSTAR, f"rank-5 box {idx}: value {float(f5)} < q*"
            mm = f5 - QSTAR
        else:
            twin = HA if kind == "collarA" else HB
            assert dist_inf_upper(pt, twin) <= RHO, "collar box point outside the closed collar ball"
            continue
        if min_margin[kind] is None or mm < min_margin[kind]:
            min_margin[kind] = mm
print(f"C. pointwise: {len(samples)} schedules in [0,4096]^4, every one covered; leaf hits {stats}; "
      f"smallest margins over q*: bulk {float(min_margin['bulk']):.3e}, rank-5 {float(min_margin['rank5']):.3e}")

# C2. cone certificates rebuilt at points of the collars (exact arithmetic in Q(theta_4))
gram = load("obsf_exact_gram_certificates.json")["schedules"]
collars = load("theorem_a_collars.json")
assert rat(collars["rho"]) == RHO and collars["face_scale"] == 32


def k4(e):
    return [rat(x) for x in e] + [Fr(0)] * (8 - len(e))


def k4sign_pos(p, strict=True):
    a, b = enclose(p)
    return a > 0 if strict else a >= 0


def pd_interval(Q):
    """Lemma 8: entries enclosed in rational intervals; C - diag(R) positive definite => Q positive definite."""
    n = len(Q)
    enc = [[enclose(Q[i][j]) for j in range(n)] for i in range(n)]
    Cm = [[(enc[i][j][0] + enc[i][j][1]) / 2 for j in range(n)] for i in range(n)]
    R = [sum((enc[i][j][1] - enc[i][j][0]) / 2 for j in range(n)) for i in range(n)]
    return ldl_pd([[Cm[i][j] - (R[i] if i == j else 0) for j in range(n)] for i in range(n)])


def const(x):
    return [Fr(x)] + [Fr(0)] * 7


n_cone_pts, min_cone_slack = 0, None
for key, twin_poly in (("N4_A", None), ("N4_B", None)):
    g = gram[key]
    hstar = [k4(e) for e in g["stepsizes"]]
    cst = k4(g["rate_C_star"])
    assert is_zero(padd(cst, psc(-1, c4)))
    w = [k4(e) for e in g["rank1_vector_w"]]
    assert is_zero(padd(w[5], const(1))), "w_5 must be -1"
    col = collars["collars"][key]
    xp = [k4(e) for e in col["x_part"]]
    bas = [[k4(e) for e in vec] for vec in col["basis"]]
    qp = [tuple(x) for x in col["q_pairs"]]
    cones = col["cones"]
    assert len(cones) == col["num_cones"] == {"N4_A": 491, "N4_B": 393}[key]
    for _ in range(45):
        cn = cones[RNG.randrange(len(cones))]
        jc, sig, a32, den = int(cn["jc"]), int(cn["sig"]), int(cn["a32"]), int(cn["den"])
        u = [Fr(int(x), 32) for x in cn["u32"]]
        assert u[jc] == sig
        alpha = Fr(a32, 32)
        other = [m for m in range(4) if m != jc]
        tau = RNG.choice([Fr(1), Fr(1, 2), Fr(RNG.randint(1, 1000), 1000), Fr(1, 10**6)])
        eta = [Fr(0)] * 4
        for m in other:
            eta[m] = RNG.choice([alpha, -alpha, alpha * Fr(RNG.randint(-1000, 1000), 1000)])
        h = [padd(hstar[m], const(tau * RHO * (u[m] + eta[m]))) for m in range(4)]
        # Q0 and f^0 on the optimal face
        beta = [Fr(int(x), den) for x in cn["beta_num"]]
        x = [padd(xp[i], *[psc(beta[k], bas[k][i]) for k in range(len(bas))]) for i in range(18)]
        Q0 = [[const(1) if (r, c) == (0, 0) else None for c in range(5)] for r in range(5)]
        for qi, (r, c) in enumerate(qp):
            Q0[r][c] = Q0[c][r] = x[4 + qi]
        Q1 = [[const(1) if (r, c) == (0, 0) else None for c in range(5)] for r in range(5)]
        for qi, (r, c) in enumerate(qp):
            Q1[r][c] = Q1[c][r] = const(Fr(int(cn["Q1_num"][qi]), den))
        assert pd_interval(Q0) and pd_interval(Q1), "Q0 or Q1 not positive definite"
        Qt = [[padd(psc(1 - tau, Q0[r][c]), psc(tau, Q1[r][c])) for c in range(5)] for r in range(5)]
        Uw = [[const(1) if r == c else const(0) for c in range(5)] for r in range(5)] + [[w[c] for c in range(5)]]
        P = [[padd(*[pmul(Uw[a][pp], pmul(Qt[pp][qq], Uw[b][qq])) for pp in range(5) for qq in range(5)
                     if not is_zero(Uw[a][pp]) and not is_zero(Uw[b][qq])]) for b in range(6)] for a in range(6)]
        fb = [const(0), x[0], x[1], x[2], x[3], cst]
        fe = [Fr(0)] + [Fr(int(v), den) for v in cn["fe_num"]]
        ph = [Fr(0)] + [Fr(int(v), den) for v in cn["phi_num"]]
        gm = [[Fr(0)] * 3] + [[Fr(int(v), den) for v in row] for row in cn["gam_num"]]
        fv = [padd(psc(1 - tau, fb[i]), const(tau * (fe[i] + sum(gm[i][ko] * eta[k] for ko, k in enumerate(other)))
                                              + tau * (1 - tau) * ph[i])) for i in range(6)]
        assert k4sign_pos(padd(fv[5], psc(-1, cst))), "cone value not above C_4"
        X = [[const(0)] * 6 for _ in range(6)]
        for k in range(1, 6):
            X[k][0] = const(1)
            for j in range(1, k):
                X[k][j] = psc(-1, h[j - 1])
        for i in range(6):
            for j in range(6):
                if i == j:
                    continue
                s_ = padd(fv[i], psc(-1, fv[j]))
                if j >= 1:
                    for a in range(6):
                        dxa = padd(X[i][a], psc(-1, X[j][a]))
                        if not is_zero(dxa):
                            s_ = padd(s_, psc(-1, pmul(dxa, P[j][a])))
                dg2 = padd(P[i][i] if i else const(0), P[j][j] if j else const(0), psc(-2, P[i][j]) if (i and j) else const(0))
                s_ = padd(s_, psc(Fr(-1, 2), dg2))
                lo_s = enclose(s_)[0]
                assert lo_s > 0, f"{key} cone slack {float(lo_s)} <= 0 at tau={tau}"
                min_cone_slack = lo_s if min_cone_slack is None or lo_s < min_cone_slack else min_cone_slack
        n_cone_pts += 1
print(f"C2. cone certificates: {n_cone_pts} points h = h* + tau rho (u + eta) in random cones (tau down to 1e-6, eta on "
      f"cube faces): Q0, Q1 positive definite (Lemma 8), all 30 inequalities (2.1) > 0 (smallest {float(min_cone_slack):.2e}), "
      f"value > C_4; the stored correction term phi is used")

# ------------------------------------------------------- D. Theorem 2 falsification
tb = load("theorem_b_1d_certs.json")
H1D = [Fr(int(x), int(tb["h_den"])) for x in tb["h_num"]]
assert H1D == [Fr(160277, 10**5), Fr(141421, 10**5), Fr(300522, 10**5), Fr(149869, 10**5)]
assert Fr(int(tb["U_num"]), int(tb["U_den"])) == U1D


def random_1d_function(rng):
    """1-smooth convex f on R with f'(0) = 0: f' piecewise linear, nondecreasing, slopes in [0, 1]."""
    k = rng.randint(1, 6)
    bps = sorted({Fr(rng.randint(-4000, 4000), 1000) for _ in range(k)} | {Fr(0)})
    slopes = [rng.choice([Fr(0), Fr(1), Fr(rng.randint(0, 1000), 1000)]) for _ in range(len(bps) + 1)]
    i0 = bps.index(Fr(0))

    def grad(u):
        # integrate slopes outward from 0
        s, x = Fr(0), Fr(0)
        if u >= 0:
            j = i0
            while j + 1 < len(bps) and bps[j + 1] <= u:
                s += slopes[j + 1] * (bps[j + 1] - x)
                x = bps[j + 1]
                j += 1
            return s + slopes[j + 1] * (u - x)
        j = i0
        while j - 1 >= 0 and bps[j - 1] >= u:
            s -= slopes[j] * (x - bps[j - 1])
            x = bps[j - 1]
            j -= 1
        return s - slopes[j] * (x - u)

    def fval(u):
        pts = sorted({Fr(0), u} | {b for b in bps if min(Fr(0), u) < b < max(Fr(0), u)})
        tot = sum((grad(p) + grad(q)) * (q - p) / 2 for p, q in zip(pts, pts[1:]))
        return tot if u >= 0 else -tot
    return fval, grad


worst = Fr(0)
n_fun = 0
for _ in range(3000):
    fval, grad = random_1d_function(RNG)
    assert grad(Fr(0)) == 0
    for x0 in (Fr(RNG.choice([-1, 1]) * RNG.randint(1, 5000), 1000),):
        xs = gd_1d(grad, x0, H1D)
        ratio = fval(xs[-1]) / x0**2
        assert ratio <= U1D, f"Theorem 2 violated: ratio {float(ratio)}"
        worst = max(worst, ratio)
        n_fun += 1
# the two classical families at their best parameters on a grid
for k in range(1, 400):
    mu = Fr(k, 400)
    worst = max(worst, rate_quad(mu, H1D))
    assert rate_quad(mu, H1D) <= U1D
    v = rate_clamp(Fr(k, 2000), Fr(k, 2000), H1D)[0]
    assert v <= U1D
    worst = max(worst, v)
print(f"D. Theorem 2: {n_fun} random piecewise-quadratic functions + 798 quadratic/Huber functions at h_1D: "
      f"largest ratio {float(worst):.10f} <= U_1D = {float(U1D)}")

# ------------------------------------------------------- E. numerical PEP SDP
try:
    import warnings
    warnings.filterwarnings("ignore")          # solver accuracy notes would carry local paths into the log
    import numpy as np
    import cvxpy as cp
    HAVE_SDP = True
except Exception:
    HAVE_SDP = False


def pep_value(h):
    P = cp.Variable((6, 6), PSD=True)
    fv = cp.Variable(6)
    X = np.zeros((6, 6))
    G = np.zeros((6, 6))
    for k in range(1, 6):
        X[k, 0] = 1
        for j in range(1, k):
            X[k, j] = -h[j - 1]
        G[k, k] = 1
    cons = [fv[0] == 0, P[0, 0] == 1]
    for i in range(6):
        for j in range(6):
            if i != j:
                dx, dg = X[i] - X[j], G[i] - G[j]
                M = 0.5 * (np.outer(G[j], dx) + np.outer(dx, G[j])) + 0.5 * np.outer(dg, dg)
                cons.append(fv[i] - fv[j] - cp.trace(M @ P) >= 0)
    prob = cp.Problem(cp.Maximize(fv[5]), cons)
    prob.solve(solver=cp.CLARABEL)
    if prob.status != "optimal":
        prob.solve(solver=cp.CLARABEL, max_iter=500, tol_gap_abs=1e-10, tol_gap_rel=1e-10, tol_feas=1e-10)
    assert prob.status in ("optimal", "optimal_inaccurate"), prob.status
    return prob.value


if HAVE_SDP:
    c4 = float(C4[0])
    va = pep_value([float(x[0]) for x in HA])
    vb = pep_value([float(x[0]) for x in HB])
    assert abs(va - c4) < 1e-6 and abs(vb - c4) < 1e-6, (va, vb, c4)
    near_min, far_min, n_sdp = None, None, 0
    for twin in (HA, HB):
        for _ in range(60):
            r = RNG.choice([1e-3, 1e-2, 5e-2, 7e-2])
            d = [RNG.uniform(-1, 1) for _ in range(4)]
            s = max(abs(x) for x in d)
            h = [float(twin[m][0]) + r * d[m] / s for m in range(4)]
            v = pep_value(h)
            assert v > c4 - 1e-7, (h, v)
            near_min = (v - c4) / r if near_min is None else min(near_min, (v - c4) / r)
            n_sdp += 1
    for _ in range(120):
        h = [RNG.uniform(0, 4) for _ in range(4)]
        v = pep_value(h)
        assert v > c4 + 1e-6, (h, v)
        far_min = v - c4 if far_min is None else min(far_min, v - c4)
        n_sdp += 1
    print(f"E. numerical PEP SDP: Phi(h_A) - C_4 = {va - c4:.1e}, Phi(h_B) - C_4 = {vb - c4:.1e}; {n_sdp} other schedules "
          f"all above C_4 (smallest (Phi-C_4)/r at sup-distance r from a twin {near_min:.3e}; smallest gap on [0,4]^4 {far_min:.3e})")
else:
    print("E. numerical PEP SDP: SKIPPED (numpy/cvxpy not installed); parts A-D and F are exact and ran")

# ------------------------------------------------------- F. mutations
# F1: corrupted inputs to the pointwise checks are rejected
l, h, kind, data = next(x for x in leaves if x[2] == "rank5")
bad = json.loads(json.dumps(data))
bad["f_num"][4] = int(bad["f_num"][4]) - 2 * int(bad["den"])        # lower the objective by 2
pt = [(l[m] + h[m]) / 2 for m in range(4)]
s, f5 = rank5_point(bad, pt)
assert f5 < QSTAR, "mutated rank-5 objective not detected"
bad = json.loads(json.dumps(data))
bad["Q_num"][0] = int(bad["Q_num"][0]) + 50 * int(bad["den"])      # break the Gram matrix
try:
    s, f5 = rank5_point(bad, pt)
    detected = s < 0 or f5 < QSTAR
except AssertionError:
    detected = True                                                   # Q no longer positive definite
assert detected, "mutated Gram matrix not detected"
quad_leaf = next(x for x in leaves if x[2] == "bulk" and x[3]["type"] == "quad")
mu = MU_BANK[int(quad_leaf[3]["mu_idx"])]
assert rate_quad(mu, [1 / mu] * 4) == 0 < QSTAR, "quadratic at its root not detected"
assert exterior_rate([Fr(1), Fr(3, 2), Fr(2), Fr(5, 2)]) < Fr(1, 10), "exterior bound must fail inside the cube"
assert sym_huber_rate([Fr(3)] * 4) < QSTAR, "symmetric Huber with large steps must fall below q*"
print("F1. pointwise-check mutations: lowered objective, broken Gram matrix, quadratic at its root, "
      "exterior bound inside the cube, large-step Huber: all rejected")

# F2: corrupted certificate files make the C++ verifier fail
cxx = shutil.which("clang++") or shutil.which("g++")
if cxx:
    work = tempfile.mkdtemp(prefix="stress_")
    exe = os.path.join(work, "vcpp")
    subprocess.run([cxx, "-O2", "-std=c++20", os.path.join(HERE, "verify_global_cpp.cpp"), "-o", exe], check=True)

    def run_with(mutator, label):
        d = os.path.join(work, label)
        shutil.copytree(CERT, d)
        mutator(d)
        r = subprocess.run([exe, d], capture_output=True, text=True, timeout=900)
        msg = (r.stdout + r.stderr).strip().splitlines()
        return r.returncode, (msg[-1][:110] if msg else "")

    def m_drop_leaf(d):
        p = os.path.join(d, "obsf_n4_compact_cover.json")
        j = json.load(open(p)); j["certified_leaves"].pop(RNG.randrange(len(j["certified_leaves"])))
        json.dump(j, open(p, "w"))

    def m_rank5(d):
        p = os.path.join(d, "theorem_a_interior_boxes.json")
        j = json.load(open(p)); b = j["rank5_boxes"][RNG.randrange(len(j["rank5_boxes"]))]
        b["f_num"][4] = int(b["f_num"][4]) - int(b["den"])
        json.dump(j, open(p, "w"))

    def m_collar(d):
        p = os.path.join(d, "theorem_a_collars.json")
        j = json.load(open(p)); cones = j["collars"]["N4_B"]
        cones["cones"].pop(RNG.randrange(len(cones["cones"])))
        cones["num_cones"] = len(cones["cones"])
        json.dump(j, open(p, "w"))

    def m_thm2(d):
        p = os.path.join(d, "theorem_b_1d_certs.json")
        j = json.load(open(p)); j["U_num"] = 50000                       # U = 1/40, below the Huber value 1/32
        json.dump(j, open(p, "w"))

    codes = {}
    for mut, lab in ((m_drop_leaf, "drop_bulk_leaf"), (m_rank5, "rank5_objective"), (m_collar, "drop_collar_cone"), (m_thm2, "lower_U_1D")):
        code, msg = run_with(mut, lab)
        assert code != 0, f"C++ verifier accepted mutated certificates ({lab})"
        codes[lab] = code
        print(f"    {lab}: exit {code}: {msg}")
    shutil.rmtree(work)
    print(f"F2. certificate-file mutations: C++ verifier exit codes {codes}: all rejected")
else:
    print("F2. certificate-file mutations: SKIPPED (no C++ compiler found)")

print(f"stress: all checks passed in {time.time() - T0:.1f} s")
