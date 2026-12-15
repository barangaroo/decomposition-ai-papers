#!/usr/bin/env python3
"""
Second pure-Python exact rational verifier: an independent implementation of the same checker (it shares the certificate format and the Prop 3.5 transcription with verify_axisym_proof.py) for the 2D
axisymmetric proof of Theta_L(t) <= Theta_{Z^n}(t).

Differs from verify_axisym_proof.py at every algorithmic layer:
  - pi bounds via Stormer's formula (6*atan(1/8) + 2*atan(1/57) + atan(1/239))
  - exp(-x) via reciprocal of direct positive Taylor series for exp(+x) with geometric tail
  - sqrt(x) via pure-rational Babylonian Newton iteration (no math.isqrt)
  - Laguerre polynomials via 3-term recurrence + exact differential equation check
  - Axis minimum on [U_lo, U_hi] via direct Mobius substitution u = (U_lo + U_hi*s)/(1+s)
  - Independent bivariate polynomial arithmetic using dict[(i,j) -> Fraction]

Uses ONLY Python standard library (`fractions.Fraction`, `json`, `pathlib`, `sys`, `time`).
"""
import json
import re
import sys
import time
from fractions import Fraction
from pathlib import Path


# ==============================================================================
# 1. INDEPENDENT EXACT ARITHMETIC OVER Q
# ==============================================================================
def atan_inv_stormer(m: int, pairs: int):
    s = Fraction(0)
    p = Fraction(m)
    m2 = m * m
    for k in range(2 * pairs):
        s += Fraction(1 if k % 2 == 0 else -1, (2 * k + 1) * p)
        p *= m2
    return s, s + Fraction(1, (4 * pairs + 1) * p)


def stormer_pi_bounds():
    """Stormer's identity: pi/4 = 6*atan(1/8) + 2*atan(1/57) + atan(1/239)."""
    a8_lo, a8_hi = atan_inv_stormer(8, 10)
    a57_lo, a57_hi = atan_inv_stormer(57, 6)
    a239_lo, a239_hi = atan_inv_stormer(239, 5)
    lo = 4 * (6 * a8_lo + 2 * a57_lo + a239_lo)
    hi = 4 * (6 * a8_hi + 2 * a57_hi + a239_hi)
    # Truncate outward to 10^-11
    D = 10**11
    p_lo = Fraction((lo.numerator * D) // lo.denominator, D)
    p_hi = Fraction((hi.numerator * D + hi.denominator - 1) // hi.denominator, D)
    assert p_lo <= lo < hi <= p_hi
    assert Fraction(31415926535, 10**10) < p_lo < p_hi < Fraction(31415926536, 10**10)
    return p_lo, p_hi


def exp_pos_bounds_small(x: Fraction):
    """Exact bounds on exp(+x) for 0 <= x <= 2 via direct positive Taylor series."""
    assert Fraction(0) <= x <= Fraction(2)
    N = 22
    s = Fraction(1)
    term = Fraction(1)
    for k in range(1, N + 1):
        term = term * x / k
        s += term
    # Remainder <= term * (x/(N+1)) / (1 - x/(N+2))
    next_t = term * x / (N + 1)
    rem_ub = next_t * Fraction(N + 2) / (Fraction(N + 2) - x)
    assert rem_ub > 0
    return s, s + rem_ub


def exp_neg_via_reciprocal(x: Fraction):
    """Exact bounds 0 < lo < exp(-x) < hi via exp(-x) = (exp(x/m))^{-m} (m = ceil(x/2))."""
    assert x >= 0
    if x == 0:
        return Fraction(1), Fraction(1)
    m = (x.numerator // (2 * x.denominator)) + 1
    r = x / m
    assert Fraction(0) <= r <= Fraction(2)
    ep_lo, ep_hi = exp_pos_bounds_small(r)
    # Outward compact before integer power
    D = 10**15
    ep_lo = Fraction((ep_lo.numerator * D) // ep_lo.denominator, D)
    ep_hi = Fraction((ep_hi.numerator * D + ep_hi.denominator - 1) // ep_hi.denominator, D)
    # exp(-x) = 1 / (exp(r))^m in [1/ep_hi^m, 1/ep_lo^m]
    lo = Fraction(1) / (ep_hi ** m)
    hi = Fraction(1) / (ep_lo ** m)
    assert Fraction(0) < lo < hi
    return lo, hi


def newton_sqrt_bounds(x: Fraction):
    """Pure-rational Babylonian Newton sqrt enclosure lo <= sqrt(x) <= hi."""
    assert x > 0
    # Coarse initial guess strictly > sqrt(x) via integer bit shift
    # Write x = num / den -> shift = (num.bit_length() - den.bit_length()) // 2
    sh = (x.numerator.bit_length() - x.denominator.bit_length()) // 2
    g = Fraction(1 << (sh + 1)) if sh >= 0 else Fraction(1, 1 << (-sh - 1))
    if g * g < x:
        g = max(Fraction(1), x)
    for _ in range(12):
        g = (g + x / g) / 2
        if g.denominator.bit_length() > 80:
            S = 1 << 64
            g = Fraction((g.numerator * S + g.denominator - 1) // g.denominator, S)
    # Ensure g >= sqrt(x)
    while g * g < x:
        g = (g + x / g) / 2
    hi = g
    lo = x / hi
    assert lo > 0 and lo * lo <= x <= hi * hi
    return lo, hi


def pow_neg_half(t: Fraction, n: int):
    if n % 2 == 0:
        v = (Fraction(1) / t) ** (n // 2)
        return v, v
    sl, sh = newton_sqrt_bounds(t)
    return (Fraction(1) / sh) ** n, (Fraction(1) / sl) ** n


def theta_Z_enclosure(t: Fraction, pi_lo: Fraction, pi_hi: Fraction):
    if t >= 1:
        e1_lo = exp_neg_via_reciprocal(pi_hi * t)[0]
        e1_hi = exp_neg_via_reciprocal(pi_lo * t)[1]
        e4_lo = exp_neg_via_reciprocal(4 * pi_hi * t)[0]
        e4_hi = exp_neg_via_reciprocal(4 * pi_lo * t)[1]
        e5_hi = exp_neg_via_reciprocal(5 * pi_lo * t)[1]
        assert e5_hi < 1
        return 1 + 2 * e1_lo + 2 * e4_lo, 1 + 2 * e1_hi + (2 * e4_hi) / (1 - e5_hi)
    il, ih = theta_Z_enclosure(Fraction(1) / t, pi_lo, pi_hi)
    sl, sh = newton_sqrt_bounds(t)
    return il / sh, ih / sl


# ==============================================================================
# 2. INDEPENDENT SPARSE-DICT POLYNOMIAL ALGEBRA & 3-TERM LAGUERRE + ODE CHECK
# ==============================================================================
def p1_add(a, b, sc=Fraction(1)):
    out = dict(a)
    for k, v in b.items():
        nv = out.get(k, Fraction(0)) + sc * v
        if nv == 0:
            out.pop(k, None)
        else:
            out[k] = nv
    return out


def p1_mul(a, b):
    out = {}
    for k1, v1 in a.items():
        for k2, v2 in b.items():
            k = k1 + k2
            out[k] = out.get(k, Fraction(0)) + v1 * v2
    return {k: v for k, v in out.items() if v != 0}


def p1_pow(a, e):
    out = {0: Fraction(1)}
    for _ in range(e):
        out = p1_mul(out, a)
    return out


def p1_deriv(a):
    return {k - 1: k * v for k, v in a.items() if k >= 1}


def laguerre_3term_and_ode_check(deg_max: int, alpha: Fraction):
    """Build L_k^{(alpha)}(x) via 3-term recurrence, assert Laguerre ODE, then return L_k(2u)/L_k(0)."""
    L = [{0: Fraction(1)}]
    if deg_max >= 1:
        L.append({0: alpha + 1, 1: Fraction(-1)})
    for k in range(1, deg_max):
        # (k+1) L_{k+1}(x) = (2k + alpha + 1 - x) L_k(x) - (k + alpha) L_{k-1}(x)
        term1 = p1_mul({0: 2 * k + alpha + 1, 1: Fraction(-1)}, L[k])
        term2 = p1_add(term1, L[k - 1], -(k + alpha))
        L.append({p: v / (k + 1) for p, v in term2.items()})

    # Assert exact Laguerre ODE: x*L'' + (alpha + 1 - x)*L' + k*L == 0 for every k!
    for k, Lk in enumerate(L):
        d1 = p1_deriv(Lk)
        d2 = p1_deriv(d1)
        ode = p1_add(
            p1_add(p1_mul({1: Fraction(1)}, d2), p1_mul({0: alpha + 1, 1: Fraction(-1)}, d1)),
            Lk,
            Fraction(k),
        )
        assert ode == {}, f"Laguerre ODE failed at k={k}, alpha={alpha}: {ode}"

    # Return normalized L_k^{(alpha)}(2u) / L_k^{(alpha)}(0)
    out = []
    for Lk in L:
        L0 = Lk[0]
        assert L0 > 0
        out.append({p: v * (Fraction(2) ** p) / L0 for p, v in Lk.items()})
    return out


def p2_add(a, b, sc=Fraction(1)):
    out = dict(a)
    for k, v in b.items():
        nv = out.get(k, Fraction(0)) + sc * v
        if nv == 0:
            out.pop(k, None)
        else:
            out[k] = nv
    return out


def p2_mul(a, b):
    out = {}
    for (i1, j1), v1 in a.items():
        for (i2, j2), v2 in b.items():
            k = (i1 + i2, j1 + j2)
            out[k] = out.get(k, Fraction(0)) + v1 * v2
    return {k: v for k, v in out.items() if v != 0}


def p2_pow(a, e):
    out = {(0, 0): Fraction(1)}
    for _ in range(e):
        out = p2_mul(out, a)
    return out


def mobius_min_1d(poly_dict, deg: int, lo: Fraction, hi: Fraction):
    """
    Independent exact lower bound on poly(u) for u in [lo, hi] via Mobius map:
      u = (lo + hi*s) / (1 + s), s >= 0.
    Then (1+s)^deg * poly(u) = sum_{j=0}^deg C_j s^j, and since (1+s)^deg = sum binom(deg,j) s^j:
      poly(u) >= min_{0 <= j <= deg} (C_j / binom(deg, j))  for ALL u in [lo, hi]!
    """
    assert lo <= hi
    num = {}
    lin_u = {0: lo, 1: hi}
    lin_1 = {0: Fraction(1), 1: Fraction(1)}
    for k, v in poly_dict.items():
        assert 0 <= k <= deg
        term = p1_mul(p1_pow(lin_u, k), p1_pow(lin_1, deg - k))
        num = p1_add(num, term, v)
    # Binomial coefficients comb(deg, j)
    comb = [1] * (deg + 1)
    for j in range(1, deg + 1):
        comb[j] = comb[j - 1] * (deg - j + 1) // j
    return min(num.get(j, Fraction(0)) / comb[j] for j in range(deg + 1))


def eval_atom_2d_dict(spec, gs, deg_max):
    kind = spec[0]
    e = spec[1]
    assert len(e) == 3 and all(isinstance(x, int) and x >= 0 for x in e)
    pref = p2_mul(p2_mul(p2_pow(gs[0], e[0]), p2_pow(gs[1], e[1])), p2_pow(gs[2], e[2]))
    if kind == "M":
        assert sum(e) <= deg_max
        return pref
    elif kind == "SL":
        assert sum(e) + 2 <= deg_max
        a0, a1, a2, a3 = [Fraction(x) for x in spec[2]]
        L = p2_add(p2_add(p2_add({(0, 0): a0}, gs[0], a1), gs[1], a2), gs[2], a3)
        return p2_mul(pref, p2_mul(L, L))
    elif kind == "SQ":
        assert sum(e) + 4 <= deg_max
        a0, a1, a2, a11, a12, a22 = [Fraction(x) for x in spec[2]]
        Q = {(0, 0): a0}
        Q = p2_add(Q, gs[0], a1)
        Q = p2_add(Q, gs[1], a2)
        Q = p2_add(Q, p2_mul(gs[0], gs[0]), a11)
        Q = p2_add(Q, p2_mul(gs[0], gs[1]), a12)
        Q = p2_add(Q, p2_mul(gs[1], gs[1]), a22)
        return p2_mul(pref, p2_mul(Q, Q))
    raise AssertionError(f"Bad 2D spec: {spec}")


def eval_atom_1d_dict(spec, x0: Fraction, deg_max: int):
    kind = spec[0]
    e = spec[1]
    assert isinstance(e, int) and e >= 0
    s = {0: -x0, 1: Fraction(1)}
    pref = p1_pow(s, e)
    if kind == "M":
        assert e <= deg_max
        return pref
    elif kind == "SL":
        assert e + 2 <= deg_max
        a0, a1 = [Fraction(x) for x in spec[2]]
        L = p1_add({0: a0}, s, a1)
        return p1_mul(pref, p1_mul(L, L))
    elif kind == "SQ":
        assert e + 4 <= deg_max
        a0, a1, a2 = [Fraction(x) for x in spec[2]]
        Q = p1_add(p1_add({0: a0}, s, a1), p1_mul(s, s), a2)
        return p1_mul(pref, p1_mul(Q, Q))
    raise AssertionError(f"Bad 1D spec: {spec}")


# ==============================================================================
# 3. FULL INDEPENDENT VERIFICATION OF A CERTIFICATE FILE
# ==============================================================================
def verify_file_independent(path: Path, my_pi_lo: Fraction, my_pi_hi: Fraction):
    data = json.loads(path.read_text())
    n = int(data["n"])
    assert n >= 5
    # Verify the certificate's rational pi enclosure contains our independent Stormer enclosure!
    pi_lo = Fraction(data["pi_lo"])
    pi_hi = Fraction(data["pi_hi"])
    assert pi_lo <= my_pi_lo < my_pi_hi <= pi_hi, f"Cert pi enclosure [{pi_lo}, {pi_hi}] fails Stormer check!"
    t_max = Fraction(data["t_max"])
    G_n = Fraction(data["G_n"])
    u_cut = Fraction(n + 2, 2)
    assert pi_lo * t_max > u_cut

    # Independent Blichfeldt check
    if n % 2 == 0:
        m = n // 2
        fac = 1
        for k in range(2, m + 2):
            fac *= k
        assert (pi_lo * G_n / 2) ** m > fac
    else:
        m = (n - 1) // 2
        odd_fac = 1
        for k in range(1, 2 * m + 4, 2):
            odd_fac *= k
        assert (pi_lo * G_n / 2) ** n > pi_hi * (Fraction(odd_fac, 2 ** (m + 2)) ** 2)

    # Build Laguerre 1D basis via 3-term recurrence + ODE check!
    L1 = laguerre_3term_and_ode_check(5, Fraction(-1, 2))
    L2 = laguerre_3term_and_ode_check(5, Fraction(n - 3, 2))

    # Tensor products in sparse dict format
    def build_PQ_basis(deg):
        pairs = [(j, k) for j in range(deg + 1) for k in range(deg + 1 - j)]
        BP, BQ = [], []
        for j, k in pairs:
            sgn = Fraction(1 if (j + k) % 2 == 0 else -1)
            bp = {(a, b): ca * cb for a, ca in L1[j].items() for b, cb in L2[k].items()}
            bq = {m: sgn * v for m, v in bp.items()}
            BP.append(bp)
            BQ.append(bq)
        return pairs, BP, BQ

    basis = {3: build_PQ_basis(3), 5: build_PQ_basis(5)}
    tH = {
        (2, 0): Fraction((n - 1) ** 2, n * n),
        (1, 1): Fraction(-2 * (n - 1), n * n),
        (0, 2): Fraction(1, n * n),
        (1, 0): Fraction(-((n - 1) ** 2), n * n),
        (0, 1): Fraction(-1, n * n),
    }
    tI = {(1, 0): Fraction(n - 1, n), (0, 1): Fraction(-1, n)}
    tD = {
        (2, 0): Fraction(1, n * n),
        (1, 1): Fraction(2, n * n),
        (0, 2): Fraction(1, n * n),
        (1, 0): -u_cut / (n * n),
        (0, 1): -u_cut / (n * n),
    }

    leaves = [0]

    def walk(node, t1, t2, a1, a2, b1, b2):
        assert Fraction(1) <= t1 < t2 and Fraction(1) <= a1 < a2 and Fraction(1) <= b1 < b2
        if "split" in node:
            ax = node["split"]
            mid = Fraction(node["mid"])
            if ax == "t":
                assert t1 < mid < t2
                walk(node["left"], t1, mid, a1, a2, b1, b2)
                walk(node["right"], mid, t2, a1, a2, b1, b2)
            elif ax == "a":
                assert a1 < mid < a2
                walk(node["left"], t1, t2, a1, mid, b1, b2)
                walk(node["right"], t1, t2, mid, a2, b1, b2)
            elif ax == "b":
                assert b1 < mid < b2
                walk(node["left"], t1, t2, a1, a2, b1, mid)
                walk(node["right"], t1, t2, a1, a2, mid, b2)
            else:
                raise AssertionError(ax)
            return

        leaves[0] += 1
        kind = node["type"]
        if kind == "RSD_triv":
            if node["side"] == "P":
                assert pi_lo * t1 * a1 >= u_cut
            elif node["side"] == "D":
                assert pi_lo * b1 / t2 >= u_cut
            else:
                raise AssertionError(node["side"])
            return
        if kind == "Deg1_RegI":
            U_lo = pi_lo * t1 * a1
            V_lo = pi_lo * b1 / t2
            th2, _ = theta_Z_enclosure(t2, pi_lo, pi_hi)
            th1i, _ = theta_Z_enclosure(Fraction(1) / t1, pi_lo, pi_hi)
            assert th2 >= 1 and th1i >= 1
            assert 2 * U_lo * (1 - Fraction(1) / (th2 ** n)) + 2 * V_lo * (1 - Fraction(1) / (th1i ** n)) > n
            return

        assert kind == "SOS"
        deg = int(node["deg"])
        side = node["side"]
        assert deg in (3, 5) and side in ("P", "D")
        pairs, BP, BQ = basis[deg]
        c_Q = [Fraction(x) for x in node["c"]]
        assert len(c_Q) == len(pairs)
        lH, mI, lD, lT, lInd = [Fraction(x) for x in node["lams"]]
        assert lH >= 0 and lD >= 0 and lT >= 0 and lInd >= 0

        if side == "P":
            tt1, tt2, aa1, aa2, bb1, bb2 = t1, t2, a1, a2, b1, b2
        else:
            tt1, tt2, aa1, aa2, bb1, bb2 = Fraction(1) / t2, Fraction(1) / t1, b1, b2, a1, a2

        U_lo = pi_lo * tt1 * aa1
        U_hi = pi_hi * tt2 * aa2
        V_lo = pi_lo * bb1 / tt2
        U2_lo = pi_lo * tt1 / aa2
        V1_lo = (pi_lo * pi_lo) / U_hi

        P_d = {}
        Q_d = {}
        for idx, cv in enumerate(c_Q):
            if cv != 0:
                P_d = p2_add(P_d, BP[idx], cv)
                Q_d = p2_add(Q_d, BQ[idx], cv)
        FP_d = p2_add(p2_add(p2_add(p2_add({}, tH, lH), tI, mI), tD, lD), {(0, 0): Fraction(1)}, -lT)
        FP_d = p2_add(FP_d, P_d, Fraction(-1))
        FAx_d = {j: v for (j, k), v in FP_d.items() if k == 0}
        FM0_d = p1_add({k: v for (j, k), v in Q_d.items() if j == 0}, {0: Fraction(1)}, lInd)

        gs_P = [{(1, 0): Fraction(1)}, {(0, 0): -U2_lo, (0, 1): Fraction(1)}, {(0, 0): -U_lo, (1, 0): Fraction(1), (0, 1): Fraction(1)}]
        sP = {}
        for sp, ws in node["atoms_P"]:
            w = Fraction(ws)
            assert w > 0
            sP = p2_add(sP, eval_atom_2d_dict(sp, gs_P, deg), w)
        assert sP == FP_d, "Independent 2D Primal identity failed!"

        gs_Q = [{(0, 0): -V1_lo, (1, 0): Fraction(1)}, {(0, 1): Fraction(1)}, {(0, 0): -V_lo, (1, 0): Fraction(1), (0, 1): Fraction(1)}]
        sQ = {}
        for sp, ws in node["atoms_Q"]:
            w = Fraction(ws)
            assert w > 0
            sQ = p2_add(sQ, eval_atom_2d_dict(sp, gs_Q, deg), w)
        assert sQ == Q_d, "Independent 2D Dual identity failed!"

        sAx = {}
        for sp, ws in node["atoms_Ax"]:
            w = Fraction(ws)
            assert w > 0
            sAx = p1_add(sAx, eval_atom_1d_dict(sp, 4 * U_lo, deg), w)
        assert sAx == FAx_d, "Independent 1D Higher-Axis identity failed!"

        sM0 = {}
        for sp, ws in node["atoms_M0"]:
            w = Fraction(ws)
            assert w > 0
            sM0 = p1_add(sM0, eval_atom_1d_dict(sp, V_lo, deg), w)
        assert sM0 == FM0_d, "Independent 1D Dual m=0 identity failed!"

        p0_Q = P_d.get((0, 0), Fraction(0))
        q0_Q = Q_d.get((0, 0), Fraction(0))
        s_lo, _ = pow_neg_half(tt2, n)
        _, s_hi = pow_neg_half(tt1, n)
        t1_Q = (s_lo * q0_Q if q0_Q >= 0 else s_hi * q0_Q) - p0_Q

        r_min = mobius_min_1d(FAx_d, deg, U_lo, U_hi)
        e_hi_lo = exp_neg_via_reciprocal(U_hi)[0]
        e_lo_hi = exp_neg_via_reciprocal(U_lo)[1]
        t2_Q = 2 * (e_hi_lo * r_min if r_min >= 0 else e_lo_hi * r_min)

        th2_lo, _ = theta_Z_enclosure(tt2, pi_lo, pi_hi)
        t3_Q = lT * (th2_lo ** n - 1)

        _, th2i_hi = theta_Z_enclosure(Fraction(1) / tt2, pi_lo, pi_hi)
        _, th1_hi = theta_Z_enclosure(tt1, pi_lo, pi_hi)
        sl1, _ = newton_sqrt_bounds(tt1)
        ub_ind = min(s_hi * (th2i_hi ** (n - 1) - 1), (th1_hi ** (n - 1)) / sl1 - s_lo)
        t4_Q = -lInd * ub_ind

        assert t1_Q + t2_Q + t3_Q + t4_Q > 0, "Independent box objective check failed!"

    walk(data["tree"], Fraction(1), t_max, Fraction(1), G_n, Fraction(1), G_n)
    return n, leaves[0]


EXPECTED_TOTAL_LEAVES = 406


def check_cert_set(seen_n, total_leaves=None):
    assert sorted(seen_n) == list(range(5, 13)), f"certificate set must be exactly n=5..12, got {sorted(seen_n)}"
    if total_leaves is not None:
        assert total_leaves == EXPECTED_TOTAL_LEAVES, f"leaf total {total_leaves} != {EXPECTED_TOTAL_LEAVES}"


def assert_dropped_file_rejected(seen_n):
    try:
        check_cert_set(seen_n[:-1])
    except AssertionError:
        return
    raise RuntimeError("Mutation (dropped certificate file) was NOT rejected!")


def main():
    t0 = time.time()
    pi_lo, pi_hi = stormer_pi_bounds()
    lo_10 = (pi_lo.numerator * 10**10) // pi_lo.denominator
    hi_10 = (pi_hi.numerator * 10**10 + pi_hi.denominator - 1) // pi_hi.denominator
    print(f"Proved {lo_10 / 10**10:.10f} < pi < {hi_10 / 10**10:.10f} (exact Q Stormer series)")

    here = Path(__file__).resolve().parent
    cert_dir = here / "certs"
    args = [a for a in sys.argv[1:] if not a.startswith("--")]
    cert_files = [Path(a) for a in args] if args else sorted(cert_dir.glob("cert_n*.json"))
    assert cert_files, f"No certificates found in {cert_dir}"

    seen_n = []
    tot_leaves = 0
    for cf in cert_files:
        ts = time.time()
        m = re.fullmatch(r"cert_n(\d+)\.json", cf.name)
        assert m is not None and int(m.group(1)) == int(json.loads(cf.read_text())["n"]), \
            f"file name {cf.name} does not match stored n"
        n, nl = verify_file_independent(cf, pi_lo, pi_hi)
        seen_n.append(n)
        tot_leaves += nl
        print(f"  n={n:2d}: VERIFIED EXACT OVER Q (second implementation) | leaves={nl:4d} | {time.time()-ts:.2f}s")
    assert len(seen_n) == len(set(seen_n)), f"duplicate dimensions: {sorted(seen_n)}"
    if not args:
        check_cert_set(seen_n, tot_leaves)
        if "--test-mutations" in sys.argv:
            assert_dropped_file_rejected(seen_n)
            print("Mutation test: certificate set with one file dropped rejected.")
    print(f"ALL {len(cert_files)} DIMENSIONS ({tot_leaves} leaves) VERIFIED IN {time.time()-t0:.2f}s (second implementation).")


if __name__ == "__main__":
    main()
