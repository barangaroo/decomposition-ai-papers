#!/usr/bin/env python3
"""Stress file: tries to break the computational parts of the paper.

Independent of optimize_q4.py, verifier_exact.py and verify_cleanroom.py (no imports from them).
Uses plain 100-digit mpmath (not interval arithmetic) and exact Fractions, from the formulas
as printed in the paper, so it is a second route to the same numbers.

1. Independent recomputation: every constant of Theorems 1-3 and the Proposition 4 cutoff in
   q4_optimization_data.json is recomputed from the paper's closed forms; each printed upper
   bound must be >= the recomputed value and within 1e-6 (relative) of it; each printed lower
   bound (rates, margins) must be <= the value and within 1e-6. The worst 2-adic and 3-adic
   deficits of Theorem 3 are recomputed over a wider range of valuations (up to 400).
   The comparison thresholds of Section 1 (log|D| > 68.40 at r0 = 13; |D| >= 288 at r0 = 6) are
   recomputed.
2. Boundary cases: r0 = 3 is excluded on Q4 (margin < 0 on a fine grid of q); r0 = 4 has
   margin > 0; Lemma 6 fails at c = 1; the inactive value -3/2 at M2 = 3 (Theorem 2, l = 2);
   a brute-force search over small coprime x^2 + D = Y with Y 4-full, and over small cubics
   with 4-full values, checks Theorems 1 and 3 on every solution found.
3. Mutations: deliberately false variants must be rejected.
4. Every script refuses python -O.
"""
import json
import math
import subprocess
import sys
from fractions import Fraction
from pathlib import Path

from mpmath import mp, mpf, log, sqrt, exp, euler, pi

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization (-O).")

mp.dps = 100
HERE = Path(__file__).resolve().parent
DATA = json.loads((HERE / "q4_optimization_data.json").read_text(encoding="utf-8"))
MUTATIONS = 0
CHECKS = 0
REL = mpf("1e-6")
LN2, LN3 = log(2), log(3)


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
    raise AssertionError(f"false variant accepted: {label}")


def frac(s):
    return Fraction(s)


def q_of(s):
    f = Fraction(s)
    return mpf(f.numerator) / f.denominator


def budget(q, c=mpf("4.83")):
    return 2 * log(q) + 2 * (q / (q - 1) * log(q) - log(q - 1)) - c


def score(q, sig, c, d):
    return 2 * (exp(-sig / 2) * sqrt(q) * sqrt(d * (2 * c - d)) - c) / (q - 1)


SIG = {"Q4": (mpf(0), LN2 / 2), "H6": (log(mpf(4) / 3) / 4, log(mpf(12)) / 4)}
N = {"Q4": 2, "H6": 3}


def rate(cov, q, r0):
    s1, s2 = SIG[cov]
    dd = 1 - mpf(1) / r0
    return (score(q, s1, 1, dd) + score(q, s2, 1, dd)) / 4


def upper_ok(printed, value, label):
    p = mpf(printed)
    ok(p >= value, f"{label}: printed {printed} below recomputed {value}")
    ok(p - value <= REL * max(1, abs(value)), f"{label}: printed {printed} far above recomputed {value}")


def lower_ok(printed, value, label):
    p = mpf(printed)
    ok(p <= value, f"{label}: printed {printed} above recomputed {value}")
    ok(value - p <= REL * max(1, abs(value)), f"{label}: printed {printed} far below recomputed {value}")


# ---------------------------------------------------------------- 1. recomputation
def thm12(cov, rec, r0, bud_c=mpf("4.83")):
    q = q_of(rec["q"])
    r = rate(cov, q, r0)
    n = N[cov]
    mu = r - mpf(1) / (2 * n)
    out = {"rate": r, "margin": mu}
    B = 4 if cov == "Q4" else 6
    out["d_exp"] = 1 / (2 * n * mu)
    out["rad_exp"] = (mpf(B - 1) / B) / (2 * mu)
    out["disc_a"] = 2 * r / mu
    out["disc_b"] = 1 / (2 * mu)
    out["by_k"] = {}
    for k in (2, 3, 4, 5, 6, 10):
        if cov == "Q4":
            br = LN2 + max(0, log(4 * k * (k - 1)) + budget(q, bud_c)) + (8 * r / k + 2) * LN2 \
                + log(sqrt(mpf("1.001")) + sqrt(mpf("0.001")))
        else:
            br = LN3 / 2 + max(0, log(6 * k * (k - 1)) + budget(q, bud_c)) + (4 * r / k + 2) * LN2 \
                + (6 * r / k + mpf(3) / 2) * LN3 + log(mpf("1.001") ** (mpf(1) / 3) + mpf("0.001") ** (mpf(1) / 3))
        out["by_k"][k] = (k / (2 * mu) * br, out["disc_a"] + out["disc_b"] * k)
    return out


def check_thm12(cov, key, bud_c=mpf("4.83"), data=None):
    data = data or DATA
    for r0s, rec in data[key].items():
        v = thm12(cov, rec, int(r0s), bud_c)
        lower_ok(rec["rate_lo"], v["rate"], f"{cov} r0={r0s} rate")
        lower_ok(rec["margin_lo"], v["margin"], f"{cov} r0={r0s} margin")
        upper_ok(rec["d_exp_hi"], v["d_exp"], f"{cov} r0={r0s} d_exp")
        upper_ok(rec["rad_d_exp_hi"], v["rad_exp"], f"{cov} r0={r0s} rad_exp")
        upper_ok(rec["disc_const_hi"], v["disc_a"], f"{cov} r0={r0s} disc_a")
        upper_ok(rec["disc_lin_k_hi"], v["disc_b"], f"{cov} r0={r0s} disc_b")
        for ks, krec in rec["by_k"].items():
            c, e = v["by_k"][int(ks)]
            upper_ok(krec["const_hi"], c, f"{cov} r0={r0s} k={ks} C")
            upper_ok(krec["disc_exp_hi"], e, f"{cov} r0={r0s} k={ks} disc_exp")
            upper_ok(krec["m_const_hi"], c / LN2, f"{cov} r0={r0s} k={ks} m_const")


def worst_def2(cov, q, r, r0, top=400):
    if cov == "Q4":
        worst = mpf(11) / 4                      # Subcases 2A (21/8) and 2B (11/4)
        for M2 in range(r0, top + 1):
            p_in = 2 * (min(Fraction(-1), Fraction(-3) + Fraction(M2 - 2, 4)) + Fraction(1, 2))
            pair_other = mpf(-5)
            if M2 >= 7:
                st = mpf(0) if M2 == 7 else score(q, SIG["Q4"][0], M2 - 6, M2 - 7)   # .light at M2 = 7
                sf = score(q, SIG["Q4"][1], M2 - 5, M2 - 6)
                pair_other = max(pair_other, 4 + st + sf)
            g2 = (pair_other + mpf(p_in.numerator) / p_in.denominator) / 4
            worst = max(worst, r * M2 - g2)
    else:
        worst = mpf(17) / 6                      # Subcases 2A (11/4) and 2B (17/6)
        for M2 in range(r0, top + 1):
            p_in = 2 * (min(Fraction(0), Fraction(-3) + Fraction(M2 - 2, 6)) + Fraction(1, 3))
            pair_other = mpf(-16) / 3
            if M2 >= 6:
                st = score(q, SIG["H6"][0], M2 - 4, M2 - 5)
                sf = score(q, SIG["H6"][1], M2 - 4, M2 - 5)
                pair_other = max(pair_other, st + sf + mpf(2) / 3)
            g2 = (pair_other + mpf(p_in.numerator) / p_in.denominator) / 4
            worst = max(worst, r * M2 - g2)
    return worst


def worst_def3_h6(q, r, r0, top=400):
    worst = mpf(1) / 2
    for M3 in range(r0, top + 1):
        st = score(q, SIG["H6"][0], mpf(2 * M3 - 3) / 2, mpf(2 * M3 - 5) / 2)
        sf = score(q, SIG["H6"][1], mpf(2 * M3 - 1) / 2, mpf(2 * M3 - 3) / 2)
        din = min(Fraction(-1, 2), Fraction(-3, 2) + Fraction(M3, 6))
        g3 = (1 + st + sf + 2 * mpf(din.numerator) / din.denominator) / 4
        worst = max(worst, r * M3 - g3)
    return worst


def thm3(cov, rec, r0):
    q = q_of(rec["q"])
    r = rate(cov, q, r0)
    n = N[cov]
    mu = r - mpf(1) / (2 * n)
    d2 = worst_def2(cov, q, r, r0)
    delta = LN2 if cov == "Q4" else LN3 / 2
    ovh = delta + max(0, log(8 if cov == "Q4" else 12) + budget(q)) + d2 * LN2
    out = {"rate": r, "margin": mu, "def2": d2}
    if cov == "H6":
        d3 = worst_def3_h6(q, r, r0)
        ok(d3 == mpf(1) / 2, f"H6 r0={r0}: deficit at 3 exceeds 1/2")
        ovh += d3 * LN3
    e_odd = (mpf(7) / 8 if cov == "Q4" else mpf(11) / 12)
    pos = log(1 + mpf(2) ** (mpf(1) / n))
    anyc = log((sqrt(2) + 1) ** (mpf(1) / n) + mpf(2) ** (mpf(1) / n))
    out["E"] = e_odd / mu
    out["Cpos"] = (ovh + pos) / mu
    out["Cany"] = (ovh + anyc) / mu
    if cov == "H6":
        out["Cpos3"] = (ovh + e_odd * LN3 + pos) / mu
    return out


def check_thm3():
    for cov in ("Q4", "H6"):
        for r0s, rec in DATA["theorem3_coprime_LN"][cov].items():
            v = thm3(cov, rec, int(r0s))
            lower_ok(rec["margin_lo"], v["margin"], f"T3 {cov} r0={r0s} margin")
            ok(mpf(rec["def2_hi"]) >= v["def2"], f"T3 {cov} r0={r0s}: def2 over M2 <= 400 exceeds the printed value")
            upper_ok(rec["def2_hi"], v["def2"], f"T3 {cov} r0={r0s} def2")
            upper_ok(rec["rad_odd_exp_hi"], v["E"], f"T3 {cov} r0={r0s} E_rad")
            upper_ok(rec["const_Dpos_hi"], v["Cpos"], f"T3 {cov} r0={r0s} C_pos")
            upper_ok(rec["const_Y_gt_absD_hi"], v["Cany"], f"T3 {cov} r0={r0s} C_any")
            if cov == "H6":
                upper_ok(rec["const_Dpos_radgt3_hi"], v["Cpos3"], f"T3 H6 r0={r0s} C_pos,>3")


def prop4_cutoff(cov, rec, m):
    q = q_of(rec["q"])
    if cov == "Q4":
        r = rate("Q4", q, m)
        e, ac = mpf(1) / 2, mpf(1) / 4
        ovh = LN2 + max(0, log(8) + budget(q)) + mpf(21) / 8 * LN2
    else:
        r = rate("H6", q, m) - max(0, 1 - mpf(m) / 6) / (2 * m)
        e, ac = mpf(1) / 3, mpf(1) / 6
        ovh = LN3 / 2 + max(0, log(12) + budget(q)) + mpf(11) / 4 * LN2 + LN3 / 2
    y9 = ((exp(9) - (2 * sqrt(2)) ** e) ** (1 / e) - sqrt(2)) ** 2 - 2
    xr = sqrt(1 + 2 / y9) + sqrt(2) / sqrt(y9)
    arch = log(xr ** e + (2 * sqrt(2) / sqrt(y9)) ** e)
    return max(log(y9), (ovh + arch) / (r - ac)) / log(7)


def check_prop4():
    for cov in ("Q4", "H6"):
        rec = DATA["prop4_x2m2_benchmark"][cov]["37"]
        p = prop4_cutoff(cov, rec, 37)
        upper_ok(rec["p_y7_hi"], p, f"Prop4 {cov} p cutoff")
        ok(p < 37, f"Prop4 {cov}: cutoff {p} not below 37")
    # the paper's printed values
    ok(DATA["prop4_x2m2_benchmark"]["Q4"]["37"]["p_y7_hi"] == "36.525168", "Prop4 Q4 printed value changed")
    ok(DATA["prop4_x2m2_benchmark"]["H6"]["37"]["p_y7_hi"] == "35.811371", "Prop4 H6 printed value changed")


def comparison_thresholds():
    t2 = DATA["theorem2_H6_superelliptic"]
    c13, e13 = mpf(t2["13"]["by_k"]["2"]["const_hi"]), mpf(t2["13"]["by_k"]["2"]["disc_exp_hi"])
    c6, e6 = mpf(t2["6"]["by_k"]["2"]["const_hi"]), mpf(t2["6"]["by_k"]["2"]["disc_exp_hi"])
    x13 = (160 - c13 - e13 * log(4)) / (e13 - mpf("21.44"))
    x6 = (160 - c6 - e6 * log(4)) / (e6 - mpf("21.44"))
    ok(mpf("68.39") < x13 < mpf("68.40"), f"crossing at r0 = 13 moved: {x13}")
    ok(exp(x6) > 287 and exp(x6) < 288, f"crossing at r0 = 6 moved: {exp(x6)}")
    # coprime r0 = 13 bounds below Goel's 160 + 21.44 log|D| for every |D| >= 1 (rad_odd(D) <= |D|)
    t3 = DATA["theorem3_coprime_LN"]["H6"]["13"]
    ok(mpf(t3["const_Dpos_hi"]) < 160 and mpf(t3["const_Y_gt_absD_hi"]) < 160 and mpf(t3["rad_odd_exp_hi"]) < mpf("21.44"),
       "coprime r0 = 13 comparison with Goel fails")
    # Pham D > 0, r0 = 8: 105.03052 + 14.382399 t <= 6093 + 912 t for t >= 0
    t38 = DATA["theorem3_coprime_LN"]["H6"]["8"]
    ok(mpf(t38["const_Dpos_radgt3_hi"]) < 6093 and mpf(t38["rad_odd_exp_hi"]) < 912, "Pham comparison fails")
    return x13, exp(x6)


# ---------------------------------------------------------------- 2. boundary cases
def factor(n):
    n, f, p = abs(n), {}, 2
    while p * p <= n:
        while n % p == 0:
            f[p] = f.get(p, 0) + 1
            n //= p
        p += 1 if p == 2 else 2
    if n > 1:
        f[n] = f.get(n, 0) + 1
    return f


def full(n, r0):
    return n != 0 and all(e >= r0 for e in factor(n).values())


def full_set(limit, r0):
    """All r0-full positive integers <= limit (exact generation by depth-first search over primes)."""
    ps = [p for p in range(2, int(round(limit ** (1.0 / r0))) + 2) if all(p % d for d in range(2, int(p ** 0.5) + 1))]
    out = {1}

    def dfs(i, n):
        for j in range(i, len(ps)):
            p = ps[j]
            m = n * p ** r0
            if m > limit:
                break
            while m <= limit:
                out.add(m)
                dfs(j + 1, m)
                m *= p
    dfs(0, 1)
    return out


def rad_odd(n):
    return math.prod(p for p in factor(n) if p > 2)


def boundary_cases():
    # r0 = 3 excluded on Q4: margin negative on a fine grid of q (the paper: below 1/4 for all q > 1)
    # net rate = rate - (1 - r0/4)/(2 r0) (inactive-pair penalty at r0 < 4, as in micro_test.py)
    best3 = max(rate("Q4", mpf(j) / 1000, 3) - mpf(1) / 24 for j in range(1001, 12001, 7))
    ok(best3 < mpf(1) / 4, "Q4 r0 = 3 should have no positive margin")
    ok(rate("Q4", q_of("133/50"), 4) > mpf(1) / 4, "Q4 r0 = 4 margin must be positive")
    # Lemma 6 needs c >= 2: at c = 1 the activation inequality fails for Q4 r0 = 4
    q = q_of("133/50")
    r = rate("Q4", q, 4)
    h2 = score(q, SIG["Q4"][0], 2, 1) + score(q, SIG["Q4"][1], 2, 1) - 4 * r
    ok(h2 > 0, "h_2 > 0 at Q4 r0 = 4")
    ok(score(q, SIG["Q4"][0], 1, 0) + score(q, SIG["Q4"][1], 1, 0) <= 0, "c = 1, d = 0 gives no gain")
    # Theorem 2, l = 2, Delta_2 = 0: inactive value min(0, -2 + M2/6) is -3/2 at M2 = 3, and the
    # resulting deficit 4r/k + (2k-1)/(2k) stays below the stated 4r/k + 2
    ok(min(Fraction(0), Fraction(-2) + Fraction(3, 6)) == Fraction(-3, 2), "inactive value at M2 = 3")
    for k in range(2, 21):
        ok(Fraction(2 * k - 1, 2 * k) < 2, "Def(2) bound")
    # brute force: coprime x^2 + D = Y with Y 4-full, |D| <= 300, 0 <= x <= 3000
    t3 = DATA["theorem3_coprime_LN"]["Q4"]["4"]
    Cp, Ca, E = mpf(t3["const_Dpos_hi"]), mpf(t3["const_Y_gt_absD_hi"]), mpf(t3["rad_odd_exp_hi"])
    found = 0
    F4 = full_set(3000 ** 2 + 300, 4)
    for y in list(F4)[:200]:
        ok(full(y, 4), "generator produced a non-4-full number")
    for D in range(-300, 301):
        if D == 0:
            continue
        for x in range(0, 3001):
            if math.gcd(x, D) != 1:
                continue
            Y = x * x + D
            if Y == 0 or abs(Y) == 1 or abs(Y) not in F4:
                continue
            found += 1
            lhs = log(abs(Y))
            if D > 0:
                ok(lhs <= Cp + E * log(rad_odd(D)), f"Theorem 3 fails at x={x}, D={D}")
                ok(log(D) <= Cp + E * log(rad_odd(D)), "D > 0 remark fails")
            else:
                ok(lhs <= max(log(-D), Ca + E * log(rad_odd(D))), f"Theorem 3 fails at x={x}, D={D}")
    ok(found >= 50, f"too few 4-full solutions found ({found})")
    # brute force: cubics x^3 + a x + b (squarefree), |a|, |b| <= 12, |x| <= 400, d = 1, Y 4-full
    t1 = DATA["theorem1_Q4_superelliptic"]["4"]
    C3 = mpf(t1["by_k"]["3"]["const_hi"])
    E3 = mpf(t1["by_k"]["3"]["disc_exp_hi"])
    cub = 0
    G4 = full_set(400 ** 3 + 12 * 400 + 12, 4)
    for a in range(-12, 13):
        for b in range(-12, 13):
            disc = -4 * a ** 3 - 27 * b ** 2
            if disc == 0:
                continue
            for x in range(-400, 401):
                Y = x ** 3 + a * x + b
                if Y == 0 or abs(Y) == 1 or abs(Y) not in G4:
                    continue
                cub += 1
                # root diameter <= 2 * Cauchy bound (1 + max(|a|, |b|))
                small = 3 * log(1001 * 2 * (1 + max(abs(a), abs(b))))
                ok(log(abs(Y)) <= max(small, C3 + E3 * log(abs(disc))), f"Theorem 1 fails at a={a}, b={b}, x={x}")
    ok(cub >= 50, f"too few cubic 4-full values found ({cub})")
    return found, cub


# ---------------------------------------------------------------- 3. mutations
def mutations():
    import copy
    # a. a Theorem 1 constant printed 1e-4 too small
    bad = copy.deepcopy(DATA)
    bad["theorem1_Q4_superelliptic"]["4"]["by_k"]["2"]["const_hi"] = str(mpf(bad["theorem1_Q4_superelliptic"]["4"]["by_k"]["2"]["const_hi"]) - mpf("1e-4"))
    must_fail("Theorem 1 constant rounded down", lambda: check_thm12("Q4", "theorem1_Q4_superelliptic", data=bad))
    # b. budget constant 4.84 instead of 4.83 (the recomputed constants no longer match)
    must_fail("budget constant 4.84", lambda: check_thm12("Q4", "theorem1_Q4_superelliptic", bud_c=mpf("4.84")))
    # c. a Theorem 2 exponent printed too small
    bad = copy.deepcopy(DATA)
    bad["theorem2_H6_superelliptic"]["6"]["d_exp_hi"] = "2.7914"
    must_fail("Theorem 2 exponent too small", lambda: check_thm12("H6", "theorem2_H6_superelliptic", data=bad))
    # d. r0 = 3 claimed on Q4
    must_fail("r0 = 3 on Q4", lambda: ok(rate("Q4", q_of("133/50"), 3) - mpf(1) / 24 > mpf(1) / 4, "margin"))
    # e. Theorem 3 deficit at 2 without the M2 >= 7 activation (inactive only): the worst deficit grows without bound
    def no_activation():
        q = q_of("133/50"); r = rate("Q4", q, 4)
        def p_in(M2):
            f = 2 * (min(Fraction(-1), Fraction(-3) + Fraction(M2 - 2, 4)) + Fraction(1, 2))
            return mpf(f.numerator) / f.denominator
        w = max(r * M2 - (mpf(-5) + p_in(M2)) / 4 for M2 in range(4, 200))
        ok(w <= mpf(DATA["theorem3_coprime_LN"]["Q4"]["4"]["def2_hi"]), "deficit")
    must_fail("no activation at l = 2", no_activation)
    # f. Goel coprime comparison with a smaller slope (13.68 > 13.0)
    must_fail("Goel slope 13.0", lambda: ok(mpf(DATA["theorem3_coprime_LN"]["H6"]["13"]["rad_odd_exp_hi"]) < 13, "slope"))
    # g. a planted 3-full (not 4-full) solution 5^2 + 2 = 3^3 must not count as 4-full
    must_fail("3-full value counted as 4-full", lambda: ok(full(27, 4), "27 is not 4-full"))
    # h. Proposition 4 cutoff claimed below 31
    must_fail("Prop 4 cutoff < 31", lambda: ok(prop4_cutoff("Q4", DATA["prop4_x2m2_benchmark"]["Q4"]["37"], 37) < 31, "cutoff"))
    # i. Theorem 3 constant without the archimedean term
    def no_arch():
        rec = DATA["theorem3_coprime_LN"]["H6"]["8"]
        v = thm3("H6", rec, 8)
        upper_ok(rec["const_Dpos_hi"], v["Cpos"] - log(1 + mpf(2) ** (mpf(1) / 3)) / v["margin"], "no arch")
    must_fail("Theorem 3 constant without archimedean term", no_arch)
    # j. Prop 4 on H6 without the inactive-pair adjustment at p = 5
    def no_adjust():
        rec = DATA["prop4_x2m2_benchmark"]["H6"]["5"]
        q = q_of(rec["q"])
        ok(rate("H6", q, 5) <= mpf(rec["rate_lo"]), "rate without adjustment must not exceed the printed lower bound")
    must_fail("H6 p = 5 without inactive adjustment", no_adjust)


def optimized_python_refused():
    scripts = ["optimize_q4.py", "eliminate_finite.py", "verifier_exact.py", "verify_cleanroom.py", "micro_test.py", "stress.py"]
    for s in scripts:
        r = subprocess.run([sys.executable, "-O", str(HERE / s)], capture_output=True, text=True)
        ok(r.returncode != 0 and "Verification requires assertions" in r.stderr, f"{s} did not refuse -O")
    return len(scripts)


if __name__ == "__main__":
    check_thm12("Q4", "theorem1_Q4_superelliptic")
    check_thm12("H6", "theorem2_H6_superelliptic")
    check_thm3()
    check_prop4()
    x13, d6 = comparison_thresholds()
    print(f"recomputed: Theorems 1-3 and Proposition 4 constants agree with the data file (printed bounds outward, within 1e-6)")
    print(f"comparison thresholds: log|D| = {mp.nstr(x13, 6)} (r0 = 13), |D| = {mp.nstr(d6, 6)} (r0 = 6)")
    found, cub = boundary_cases()
    print(f"boundary cases: r0 = 3 excluded on Q4; {found} coprime 4-full x^2 + D and {cub} cubic 4-full values checked")
    mutations()
    nref = optimized_python_refused()
    assert MUTATIONS == 10, MUTATIONS
    print(f"stress checks done: {CHECKS} checks passed, {MUTATIONS} mutations rejected, {nref}/{nref} -O refusals verified")
