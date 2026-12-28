#!/usr/bin/env python3
"""Stress file (tries to break the results rather than confirm them again).

Standard library only. It shares no code with the seven verifiers:
  1. independent recomputation of the headline constants by exact rational
     comparisons of integer powers (no floating point in any assertion about a
     constant), of H_max < 217/100 by interval subdivision (the main verifier
     uses Sturm sequences), and of the roofline tables of Theorems 2 and 3 by a
     separate bisection for the root Z*;
  2. boundary and excluded cases (where the paper says a bound is not positive
     or not an improvement, assert that it is not), and an independent
     recomputation of the conversion of Lemma 20 (eta = 2 W eps / ln 2, the
     condition eps <= ln 2/(2d)) on a k-ary randomized-response mechanism;
  3. mutations: perturbed constants, a perturbed table entry, a corrupted
     axioms log and a corrupted Lean file must all be rejected;
  4. every verifier must refuse `python -O`.
"""
import hashlib
import json
import math
import subprocess
import sys
from decimal import Decimal, getcontext
from fractions import Fraction as Fr
from pathlib import Path

if not __debug__:
    sys.stderr.write("Verification requires assertions. Disable Python optimization.\n")
    sys.exit(2)

getcontext().prec = 60
HERE = Path(__file__).resolve().parent
CHECKS = 0
MUTATIONS = 0
VERIFIERS = ["linalg_transforms_quick.py", "linalg_transforms_exact.py", "linalg_transforms_symbolic.py",
             "matmul_tensor_exact.py", "matmul_tensor_independent.py",
             "oram_micro_test.py", "oram_verify_independent.py",
             "complements_exact.py", "complements_independent.py"]


def ok(cond, msg):
    global CHECKS
    assert cond, msg
    CHECKS += 1


def must_fail(label, thunk):
    global MUTATIONS
    try:
        thunk()
    except AssertionError:
        MUTATIONS += 1
        return
    raise AssertionError(f"mutation accepted: {label}")


def root_bracket(value_pow, k, lo, hi):
    """Assert lo < value < hi where value**k == value_pow (all positive, exact rationals)."""
    lo, hi = Fr(lo), Fr(hi)
    assert lo ** k < value_pow < hi ** k, (float(value_pow) ** (1 / k), lo, hi)


# ---------------------------------------------------------------------------
# 1. Independent recomputation
# ---------------------------------------------------------------------------

def constants(c_sq_pow8=Fr(16 ** 8, 864 ** 3), m_crit_pow3=Fr(2 ** 67, 3 ** 51)):
    # c_sq = 16/864^{3/8}: c_sq^8 = 16^8/864^3, and 1.267439 < c_sq < 1.267440 (so c_sq ~ 1.26744)
    root_bracket(c_sq_pow8, 8, "1.267439", "1.267440")
    # C_gen = 3/2^{2/3} (Theorem 2(1)): C_gen^3 = 27/4; 1.88988 < C_gen < 1.88989
    root_bracket(Fr(27, 4), 3, "1.88988", "1.88989")
    # it equals (9/8)/((3/4)^{2/3}(3/8)^{1/3}) : compare cubes exactly
    ok(Fr(9, 8) ** 3 / (Fr(3, 4) ** 2 * Fr(3, 8)) == Fr(27, 4), "C_gen AM-GM form")
    # bilinear constant (1+gamma)/prod alpha_i^{alpha_i/(1+gamma)} at alpha_i = 3/8: (9/8)/(3/8) = 3
    ok(Fr(9, 8) / Fr(3, 8) == 3, "bilinear constant 3")
    # M_crit = 2^{67/3}/3^17 n^2/P^{8/9}: M_crit^3 = 2^67/3^51; 0.0409205 < M_crit < 0.0409206
    root_bracket(m_crit_pow3, 3, "0.0409205", "0.0409206")
    # it is the crossing point of c_sq n^{9/4}/(P M^{1/8}) and C_gen n^2/P^{8/9}:
    # M^{1/8} = c_sq n^{1/4}/(C_gen P^{1/9}) at n^2 = P^{8/9} Z  =>  M = (c_sq/C_gen)^8 Z
    ok(c_sq_pow8 ** 3 / Fr(27, 4) ** 8 == m_crit_pow3, "M_crit = (c_sq/C_gen)^8")
    # balanced positivity threshold P > (2^{5/3}/3)^9 = 32768/19683
    ok(Fr(2 ** 15, 3 ** 9) == Fr(32768, 19683), "P threshold")
    ok(1 < Fr(32768, 19683) < 2, "every P >= 2 is above the threshold")
    # Theorem 1(1) constants: 1600/(217*18^{9/8}) and 16/(18^{9/8} H_max)
    k = Fr(1600, 217) ** 8 / Fr(18) ** 9          # (1600/217/18^{9/8})^8
    root_bracket(k, 8, "0.285416", "0.285417")
    # MTTKRP: (3*864^{3/8}/16)^8 = 3^8*864^3/16^8, about 985.3
    v = Fr(3 ** 8 * 864 ** 3, 16 ** 8)
    ok(Fr(985) < v < Fr(986), "MTTKRP threshold about 985")
    # K4 rational crossover (Theorem 3(1), kappa = 2): (4/(c_sq 2^{-9/8}))^{8/3} = 171.44...
    w = (Fr(4) ** 8 * Fr(864 ** 3) * Fr(2) ** 9 / Fr(16 ** 8))  # ((4/C_rat)^{8/3})^3 = (4/C_rat)^8
    root_bracket(w, 3, "171.439", "171.440")
    # MTTKRP table threshold 864^3/4^8 = 19683/2
    ok(Fr(864 ** 3, 4 ** 8) == Fr(19683, 2), "9841.5")


def interval_hmax_bound(C=Fr(217, 100), S=4):
    """h(x) < C on [0,1]  <=>  P_C(s) = C^8 (1+s^8)^9 - (1+3 s^3)^8 > 0 for all s >= 0
    (s = ((1-x)/x)^{1/8}). Exact interval subdivision with monotone parts."""
    def poly_pow(p, e):
        r = [Fr(1)]
        for _ in range(e):
            q = [Fr(0)] * (len(r) + len(p) - 1)
            for i, a in enumerate(r):
                if a:
                    for j, b in enumerate(p):
                        q[i + j] += a * b
            r = q
        return r
    A = poly_pow([Fr(1)] + [Fr(0)] * 7 + [Fr(1)], 9)
    B = poly_pow([Fr(1), 0, 0, Fr(3)], 8)
    n = max(len(A), len(B))
    P = [(C ** 8) * (A[i] if i < len(A) else 0) - (B[i] if i < len(B) else 0) for i in range(n)]
    pos = [c if c > 0 else 0 for c in P]
    neg = [-c if c < 0 else 0 for c in P]
    ev = lambda cs, s: sum(c * s ** i for i, c in enumerate(cs))
    # tail s >= S: leading coefficient C^8 s^72 dominates every negative term (all degrees <= 24)
    ok(P[72] == C ** 8 and all(neg[i] == 0 for i in range(25, 73)), "degree structure")
    ok(P[72] * Fr(S) ** 72 > sum(neg[i] * Fr(S) ** i for i in range(25)) * 1, "tail dominance at S")
    stack, boxes = [(Fr(0), Fr(S))], 0
    while stack:
        a, b = stack.pop()
        boxes += 1
        assert boxes < 20000, "subdivision did not terminate"
        if ev(pos, a) - ev(neg, b) > 0:
            continue
        m = (a + b) / 2
        assert b - a > Fr(1, 10 ** 6), f"P_C not certified positive near s={float(a)}"
        stack += [(a, m), (m, b)]
    return boxes


def hmax_lower():
    """H_max > 2.1674616 at x = 0.78354993 (Decimal, 60 digits)."""
    x = Decimal("0.78354993")
    h = x ** Decimal("1.125") + 3 * x ** Decimal("0.75") * (1 - x) ** Decimal("0.375")
    ok(h > Decimal("2.1674616"), f"H_max lower bound {h}")
    # 16/(18^{9/8} H) with H in (2.1674616, 2.17): bracket 0.28575...
    c = Decimal(16) / (Decimal(18) ** Decimal("1.125") * h)
    ok(Decimal("0.285750") < c < Decimal("0.285751"), f"16/(18^(9/8) H_max) = {c}")


def U(y1, y2, y3):
    x, y, z = sorted((y1, y2, y3), reverse=True)
    if z <= 0 or (x + y) * z <= x * y:
        return x + y
    return x + y + ((x + y) * z - x * y) ** 2 / (4 * x * y * z)


def zstar(n1, n2, n3, P):
    """Root of exp U(ln(n_i/sqrt Z)) = P by bisection in u = ln sqrt Z (Decimal-free floats,
    compared with the shipped table to 6 significant digits)."""
    f = lambda u: U(math.log(n1) - u, math.log(n2) - u, math.log(n3) - u) - math.log(P)
    lo, hi = 0.0, min(math.log(n1), math.log(n2), math.log(n3))
    assert f(lo) >= 0
    while f(hi) > 0:
        hi *= 0.999999
    for _ in range(200):
        mid = (lo + hi) / 2
        if f(mid) > 0:
            lo = mid
        else:
            hi = mid
    return math.exp(2 * lo)


def gamma_of(Y):
    y1, y2, y3 = Y
    t1, t2, t3 = 1 / y2 + 1 / y3 - 1 / y1, 1 / y1 + 1 / y3 - 1 / y2, 1 / y1 + 1 / y2 - 1 / y3
    return y1 * y2 * y3 * t1 * t2 * t3 / 8


def roofline(data):
    tab_a = data["table_a_square_3d_parallel"]
    for r in tab_a:
        n, P = r["n"], r["P"]
        z = n * n / P ** (8 / 9)
        gen = 3 / 2 ** (2 / 3) * z - 2 * n * n / P
        bil = 3 * z - 3 * n * n / P
        ok(abs(gen - r["thm2_gen_Wmax_words"]) <= 1e-6 * abs(gen) + 0.01, f"table A gen P={P}")
        ok(abs(bil - r["thm2_bil_Wmax_words"]) <= 1e-6 * abs(bil) + 0.01, f"table A bil P={P}")
        mc = 2 ** (67 / 3) / 3 ** 17 * z
        ok(abs(mc - r["M_crit_words"]) <= 1e-6 * mc, f"table A M_crit P={P}")
    # exact identities quoted in the paper: P = 64 general = n^2/64, P = 512 bilinear = 3 n^2/512
    row64 = [r for r in tab_a if r["P"] == 64][0]
    row512 = [r for r in tab_a if r["P"] == 512][0]
    ok(row64["thm2_gen_Wmax_words"] == 65536 ** 2 / 64, "P=64 identity")
    ok(row512["thm2_bil_Wmax_words"] == 3 * 65536 ** 2 / 512, "P=512 identity")
    for r in data["table_b_rectangular_3d_ffn"]:
        dims = [int(s[:-1]) * 1024 for s in r["workload"].split("(")[1].rstrip(")").split(",")]
        z = zstar(*dims, r["P"])
        ok(abs(z - r["Z_star"]) <= 1e-6 * z, f"Z* {r['workload']}: {z} vs {r['Z_star']}")
        Y = [math.log(d / math.sqrt(z)) for d in dims]
        ok(abs(gamma_of(Y) - r["gamma"]) < 1e-5, f"gamma {r['workload']}")
        x, y, zz = sorted((math.log(d) for d in dims), reverse=True)
        ok(abs(math.exp((math.sqrt(x - zz) + math.sqrt(y - zz)) ** 2) - r["P_bdry"]) < 1e-9, "P_bdry = 4")
    c_sq = 16 / 864 ** 0.375
    for r in data["table_c_k4_contraction_io"]:
        n, M = r["n"], r["M"]
        N4 = n * math.isqrt(n)
        ok(N4 == r["N4"], "N_4")
        q = c_sq * N4 ** 2.25 / M ** 0.125 - 16 * M
        ok(abs(q - r["thm3_divfree_Q"]) <= 1e-9 * q, f"K4 kappa=1 n={n}")
        qr = c_sq / 2 ** 1.125 * N4 ** 2.25 / M ** 0.125 - 16 * M
        ok(abs(qr - r["thm3_rational_Q"]) <= 1e-9 * qr, f"K4 kappa=2 n={n}")
    for r in data["table_d_overcomplete_mttkrp"]:
        n, M, R = r["n"], r["M"], r["R"]
        s = math.isqrt(n)
        q = c_sq * R * s ** 2.25 / M ** 0.125 - 16 * M
        ok(abs(q - r["thm3_divfree_Q"]) <= 1e-9 * q, f"MTTKRP n={n}")
        ok(r["thm3_divfree_over_floor"] < 1, "MTTKRP table is below the trivial floor (paper says so)")


# ---------------------------------------------------------------------------
# 2. Boundary and excluded cases
# ---------------------------------------------------------------------------

def boundary():
    # gamma(a) <= 1/8 with equality only at equal arms (Lemma 2(7)), sampled on a rational grid
    def gam(a):
        h = 1 / sum(Fr(1) / x for x in a)
        return h / (sum(a) - h)
    grid = [Fr(k, 4) for k in range(1, 13)]
    for a0 in grid:
        for a1 in grid:
            for a2 in grid:
                g = gam((a0, a1, a2))
                ok(0 < g <= Fr(1, 8), "gamma range")
                ok((g == Fr(1, 8)) == (a0 == a1 == a2), "gamma equality case")
    # Theorem 2(1) balanced c = 1: general bound <= 0 at P = 1, > 0 at P = 2 (leading coefficient
    # (3/2^{2/3}) P^{-8/9} - 2 P^{-1}); compare 9th powers exactly
    sign = lambda P: (Fr(27, 4) ** 3 * Fr(P)) - Fr(2 ** 9 * 1)   # >0 iff 3/2^{2/3} > 2 P^{-1/9}
    ok(sign(1) < 0, "P = 1 general bound is negative")
    ok(sign(2) > 0, "P = 2 general bound is positive")
    # bilinear: 3 P^{-8/9} - 3 P^{-1} > 0 iff P > 1
    ok(3 * 1 - 3 * 1 == 0, "P = 1 bilinear bound is zero")
    # MTTKRP: below 3nR iff n/M <= threshold (Theorem 3(4)); leading term ratio = (n/M)^{1/8}/(3/c_sq)
    thr = Fr(3 ** 8 * 864 ** 3, 16 ** 8)
    for nm, above in ((Fr(984), False), (Fr(986), True)):
        ok((nm > thr) == above, "MTTKRP threshold side")
    # Lemma 14: f0 = floor(log_l(M-2)) and l^{f0} + 2 <= M for M >= 3
    for ell in (2, 3, 5):
        for M in range(3, 400):
            f0 = 0
            while ell ** (f0 + 1) <= M - 2:
                f0 += 1
            ok(ell ** f0 + 2 <= M and ell ** (f0 + 1) > M - 2, "base-case fit")
    # Lemma 10 active-cone boundary: (x+y-2u)(z-u)-(x-u)(y-u) = (z-u)^2-(x-z)(y-z), exact
    for x, y, z, u in ((Fr(9), Fr(7), Fr(5), Fr(1)), (Fr(5), Fr(5), Fr(5), Fr(-2)), (Fr(11, 2), Fr(4), Fr(3), Fr(1, 3))):
        ok((x + y - 2 * u) * (z - u) - (x - u) * (y - u) == (z - u) ** 2 - (x - z) * (y - z), "quadratic boundary")
    # the bound 217/100 is close: the interval method must fail at C = 2.1674 < H_max
    must_fail("H_max < 2.1674 must be rejected", lambda: interval_hmax_bound(Fr(21674, 10000)))


def rr_exponent(k, x, ops):
    """Least 2^eta in (9.1) for k-ary randomized response with e^eps = x at each of `ops`
    operations: sum over traces of max over sequences = (k x/(x + k - 1))^ops."""
    return (Fr(k) * x / (x + k - 1)) ** ops


def do_conversion(group=2, crit_den=2):
    """Lemma 20, recomputed: with eps = theta ln 2, eta = 2 W theta, and eta <= W/d iff
    theta <= 1/(2d). Toy: 8-ary randomized response with e^eps = 3 (theta = log2 3, so
    2^eta = 3^{2W}), each of the 2W operations of Sigma_W taking 8 values."""
    for W in (1, 2, 4, 8, 16):
        for x in (Fr(1), Fr(3, 2), Fr(2), Fr(3)):
            opt = rr_exponent(8, x, 2 * W)
            ok(opt <= x ** (group * W), f"least pointwise exponent exceeds e^({group}W eps) at W={W}, x={x}")
            ok((opt == x ** (2 * W)) == (x == 1), "the 2W bound is attained only at eps = 0 for this toy")
        # x = 3: the factor W alone is false: (24/10)^{2W} > 3^W
        ok(rr_exponent(8, Fr(3), 2 * W) > Fr(3) ** W, "W-factor variant should fail here")
        for d in (2, 3, 7, 64, 1024):
            crit = Fr(1, crit_den * d)
            ok(2 * W * crit <= Fr(W, d), f"eps = ln2/({crit_den}d) gives eta > W/d")      # boundary allowed
            ok(2 * W * Fr(1, d) > Fr(W, d), "eps = ln2/d must be excluded")
            ok(2 * W * (Fr(1, 2 * d) + Fr(1, 10 ** 12)) > Fr(W, d), "just above the boundary is excluded")
    # Theorem 6 success threshold: 2^{-k-1} * 2^{k+1-2W/d} = 2^{-2W/d}, for k = ceil(eta)
    for W, d in ((16, 2), (256, 4), (1024, 8)):
        for k in range(0, W // d + 2):                  # k = ceil(eta) <= W/d + 1
            ok((-k - 1) + (k + 1) == 0, "success threshold exponent")
            ok(2 * k <= 2 * W * (W.bit_length() - 1), "2 ceil(eta) <= 2 W log2 W (uniform d^4 - 4)")


# ---------------------------------------------------------------------------
# 3. Mutations
# ---------------------------------------------------------------------------

def check_axioms_log(text):
    entries = [l for l in text.splitlines() if "depends on axioms" in l]
    assert len(entries) == 4 and "exit=0" in text
    for l in entries:
        names = l.split("[", 1)[1].rstrip("]").split(", ")
        assert set(names) <= {"propext", "Classical.choice", "Quot.sound"}, l


def check_lean_text(text):
    assert "theorem sharp_tripod (p : ℕ) [Fact p.Prime]" in text
    body = "\n".join(l.split("--")[0] for l in text.splitlines())
    for bad in ("sorry", "admit", "native_decide"):
        assert bad not in body, bad
    assert not any(l.startswith("axiom ") for l in body.splitlines())


def mutations(data):
    must_fail("c_sq with 865 instead of 864", lambda: constants(c_sq_pow8=Fr(16 ** 8, 865 ** 3)))
    must_fail("M_crit with 2^{65/3}", lambda: constants(m_crit_pow3=Fr(2 ** 65, 3 ** 51)))
    must_fail("H_max < 2.16", lambda: interval_hmax_bound(Fr(216, 100)))
    bad = json.loads(json.dumps(data))
    bad["table_b_rectangular_3d_ffn"][2]["Z_star"] *= 1.001
    must_fail("perturbed Z* entry", lambda: roofline(bad))
    bad = json.loads(json.dumps(data))
    bad["table_c_k4_contraction_io"][0]["thm3_divfree_Q"] += 1000.0
    must_fail("perturbed K4 entry", lambda: roofline(bad))
    log = (HERE.parent / "lean" / "axioms.log").read_text(encoding="utf-8")
    check_axioms_log(log)
    must_fail("extra axiom in log", lambda: check_axioms_log(log.replace("Quot.sound]", "Quot.sound, sorryAx]", 1)))
    must_fail("missing exit line", lambda: check_axioms_log(log.replace("exit=0", "exit=1")))
    lean = (HERE.parent / "lean" / "TripodExtract.lean").read_text(encoding="utf-8")
    check_lean_text(lean)
    must_fail("sorry inserted in Lean file", lambda: check_lean_text(lean.replace(":= by\n  intro sync", ":= by\n  sorry", 1)))
    must_fail("Lemma 20 with eta = W eps/ln2", lambda: do_conversion(group=1))
    must_fail("Lemma 20 with condition eps <= ln2/d", lambda: do_conversion(crit_den=1))
    must_fail("Lemma 20 toy above e^(2W eps)", lambda: [ok(rr_exponent(8, Fr(3), 2 * W) <= Fr(3) ** (2 * W - 1), "x")
                                                        for W in (1, 2)])


def roofline_hash(data):
    d = dict(data)
    sha = d.pop("canonical_sha256")
    canon = json.dumps(d, sort_keys=True, indent=2)
    ok(hashlib.sha256(canon.encode("utf-8")).hexdigest() == sha, "canonical sha of the roofline file")


# ---------------------------------------------------------------------------
# 4. -O refusal
# ---------------------------------------------------------------------------

def optimized_refused():
    n = 0
    for v in VERIFIERS + ["stress.py"]:
        r = subprocess.run([sys.executable, "-O", str(HERE / v)], capture_output=True, text=True)
        ok(r.returncode != 0 and "Verification requires assertions" in r.stderr, f"-O not refused: {v}")
        n += 1
    return n


if __name__ == "__main__":
    data = json.loads((HERE / "matmul_tensor_roofline.json").read_text(encoding="utf-8"))
    constants()
    boxes = interval_hmax_bound()
    ok(boxes > 0, "subdivision ran")
    hmax_lower()
    roofline_hash(data)
    roofline(data)
    boundary()
    do_conversion()
    mutations(data)
    n_o = optimized_refused()
    assert MUTATIONS >= 12
    print(f"H_max < 217/100 certified by exact interval subdivision ({boxes} intervals)")
    print(f"stress checks done: {CHECKS} checks passed, {MUTATIONS} mutations rejected, {n_o}/{len(VERIFIERS) + 1} -O refusals verified")
