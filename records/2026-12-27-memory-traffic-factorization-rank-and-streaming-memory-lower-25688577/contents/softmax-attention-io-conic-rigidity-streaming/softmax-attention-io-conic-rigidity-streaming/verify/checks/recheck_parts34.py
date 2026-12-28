#!/usr/bin/env python3
"""Independent recomputation and boundary checks for Parts III and IV of
paper/manuscript.tex.

Uses stdlib, mpmath (65-digit floating point), exact Fractions and one SymPy
expansion, with zero shared code from micro_test.py or verify_independent.py.
"""
from __future__ import annotations

import sys

if not __debug__:
    sys.stderr.write("ERROR: recheck_parts34.py refuses to run under python3 -O (__debug__ is False).\n")
    sys.exit(2)

import json
import math
from fractions import Fraction
from pathlib import Path
import mpmath as mp
import sympy as sp

mp.mp.dps = 65
IV = mp.iv
IV.dps = 50
METRICS = json.loads((Path(__file__).resolve().parents[1] / "exact_metrics.json").read_text())


def r_(x, nd: int) -> str:
    """Round-half-even of an mpmath value or Fraction to nd decimals (via Decimal)."""
    from decimal import Decimal, ROUND_HALF_EVEN
    if isinstance(x, Fraction):
        d = Decimal(x.numerator) / Decimal(x.denominator)
    else:
        d = Decimal(mp.nstr(mp.mpf(x), 50, min_fixed=-mp.inf, max_fixed=mp.inf))
    return f"{d.quantize(Decimal(1).scaleb(-nd), rounding=ROUND_HALF_EVEN):.{nd}f}"


def _exact(x) -> Fraction:
    """Exact rational value of an int, a Fraction, an mpf, or the upper endpoint of an mpmath interval.

    For an mpf and for an interval endpoint the stored signed dyadic (sign, mantissa, exponent) is read directly
    (mpf._mpf_, ivmpf._mpi_[1]), never by converting at the current working precision, so a value created at a higher
    precision than the current one is not rounded first."""
    if isinstance(x, (int, Fraction)):
        return Fraction(x)
    if isinstance(x, mp.ctx_iv.ivmpf):
        raw = x._mpi_[1]                                      # certified upper endpoint, as stored
    elif isinstance(x, mp.mpf):
        raw = x._mpf_
    else:
        raise TypeError(f"_exact: unsupported type {type(x).__name__}")
    sign, man, exp, _bc = raw
    if man == 0:
        assert raw == mp.mpf(0)._mpf_, "_exact: infinity or NaN"
        return Fraction(0)
    return (-1) ** sign * Fraction(int(man)) * Fraction(2) ** int(exp)


def sig_up(x, nd: int) -> str:
    """x > 0 to nd significant digits, rounded upward from its exact value (never below x).

    The ceiling is taken on the exact rational value (from _exact), and the decimal string is written from the integer
    digits of that ceiling, with no Decimal context (whose 28-digit default would round), so an excess far below any
    working precision still rounds up."""
    q = _exact(x)
    assert q > 0 and nd >= 1
    e = len(str(q.numerator)) - len(str(q.denominator))      # floor(log10 q) is e or e - 1
    if q < Fraction(10) ** e:
        e -= 1
    assert Fraction(10) ** e <= q < Fraction(10) ** (e + 1)
    unit = Fraction(10) ** (e - nd + 1)
    m = -((-q) // unit)                                       # exact ceiling of q / unit
    if m == 10 ** nd:
        m, e = 10 ** (nd - 1), e + 1
        unit = Fraction(10) ** (e - nd + 1)
    assert m * unit >= q and 10 ** (nd - 1) <= m < 10 ** nd
    digits = str(m)
    out = digits[0] + ("." + digits[1:] if nd > 1 else "") + "e" + ("+" if e >= 0 else "-") + str(abs(e))
    assert Fraction(out) == m * unit >= q                    # Fraction parses the string exactly
    return out


def _regress_sig_up() -> None:
    """Regressions for sig_up: excesses far below the working precision, values created at a higher precision than the
    current one (mpf and interval), and a 30-digit rounding."""
    assert sig_up(Fraction(1) + Fraction(1, 2 ** 190), 6) == "1.00001e+0"
    assert sig_up(mp.mpf(1) + mp.mpf(2) ** -190, 6) == "1.00001e+0"
    assert sig_up(Fraction(1), 6) == "1.00000e+0" and sig_up(Fraction(999999, 10 ** 13), 6) == "9.99999e-8"
    assert sig_up(Fraction(9999995, 10 ** 13), 6) == "1.00000e-6"
    saved = (mp.mp.dps, IV.dps)
    try:
        mp.mp.dps, IV.dps = 100, 100                          # created at 100 digits ...
        x_mp = mp.mpf(1) + mp.mpf(2) ** -240
        x_iv = IV.mpf(1) + IV.mpf(2) ** -240
        mp.mp.dps, IV.dps = 65, 65                            # ... read at 65 digits
        assert sig_up(x_mp, 6) == "1.00001e+0" and sig_up(x_iv, 6) == "1.00001e+0"
        assert _exact(x_mp) == 1 + Fraction(1, 2 ** 240) and _exact(x_iv) >= 1 + Fraction(1, 2 ** 240)
    finally:
        mp.mp.dps, IV.dps = saved
    # 30 significant digits: the last digit must round up, and the string must carry all 30 digits
    q30 = Fraction(10 ** 30 - 1, 10 ** 30) + Fraction(1, 10 ** 40)        # 0.999...9 (30 nines) + 1e-40
    assert sig_up(q30, 30) == "1." + "0" * 29 + "e+0"
    q30b = Fraction(123456789012345678901234567890, 10 ** 29) + Fraction(1, 10 ** 45)
    assert sig_up(q30b, 30) == "1.23456789012345678901234567891e+0"
    assert sig_up(Fraction(123456789012345678901234567890, 10 ** 29), 30) == "1.23456789012345678901234567890e+0"


_regress_sig_up()


def h2_mp(p: mp.mpf) -> mp.mpf:
    return -(p * mp.log(p, 2) + (1 - p) * mp.log(1 - p, 2))


def audit_part3_pass2() -> dict:
    report = {}

    # 1. Theorem III.1A(2) & III.1B: Varshamov all w=1..2000, exact B_AS, 5Nw vs 2Nw ratios (only K varies)
    H2_011 = h2_mp(mp.mpf("0.11"))
    assert H2_011 < mp.mpf("0.5")
    code_exp_rate = mp.mpf("1.76") / mp.log(2) - 1
    for w in range(1, 2001):
        d_req = -((-22 * w) // 100)                 # exact ceil(0.22 w)
        assert Fraction(d_req - 2, 2 * w - 1) <= Fraction(11, 100)
        n_, acc_, c_ = 2 * w - 1, 0, 1             # incremental binomials C(2w-1, j)
        for j in range(max(0, d_req - 1)):
            acc_ += c_
            c_ = c_ * (n_ - j) // (j + 1)
        assert acc_ < (1 << w)
        if w <= 20:
            assert ((1 << w) - 1) * mp.exp(-mp.mpf(8 * d_req)) < mp.power(2, -mp.mpf("1.539143") * w)

    # Check dual 5Nw / 2Nw table at N in {1024, 65536, 1048576}
    bc_checks = []
    for N_v, S_v, exp_5, exp_3 in [(1024, 32, "0.06", "0.16"), (65536, 256, "0.33", "0.83"), (1048576, 1024, "1.06", "2.66")]:
        w_v = int(math.log2(N_v))
        t_lb = Fraction(5, 12) * (N_v // (S_v + 2)) * (N_v // 4 - 1)
        r5 = r_(t_lb / (5 * N_v * w_v), 2)
        r3 = r_(t_lb / (2 * N_v * w_v), 2)
        assert r5 == exp_5 and r3 == exp_3
        bc_checks.append({"N": N_v, "S": S_v, "t_lb": r_(t_lb, 2), "r5": r5, "r2_K_only": r3})
    report["thm3_1_check"] = {"varshamov_w1_2000": True, "bc_dual_ratios": bc_checks}

    # 2. Theorem III.2: the global rounding round(x) = 1[x >= 1/2] of a sign-magnitude fixed-point word with I integer
    # bits equals (not sign) and (int_{I-1} or ... or int_0 or frac_{-1}) for EVERY representable value (not only on
    # (-1/2, 3/2)); checked exhaustively for I = 1, 2, 3 with 4 fractional bits.  For clamped unsigned words 0.f1 f2 ...
    # in [0, 1), round(x) = f1.
    checked_sm = {}
    for I_bits in (1, 2, 3):
        cnt = 0
        for bits in range(2 ** (1 + I_bits + 4)):
            sign = (bits >> (I_bits + 4)) & 1
            ints = [(bits >> (4 + k)) & 1 for k in range(I_bits)]          # int_k, weight 2^k
            fr = [(bits >> (3 - k)) & 1 for k in range(4)]                  # frac_{-(k+1)}, weight 2^{-(k+1)}
            mag = sum(Fraction(b * 2 ** k) for k, b in enumerate(ints)) + sum(Fraction(b, 2 ** (k + 1)) for k, b in enumerate(fr))
            val = -mag if sign else mag
            gate_out = int((not sign) and (any(ints) or fr[0]))
            assert gate_out == int(val >= Fraction(1, 2)), f"sign-magnitude rounding fails at I={I_bits}, value {val}"
            cnt += 1
        checked_sm[f"I={I_bits}"] = cnt
    # integer-only words (no fractional bits, f1 := 0 as in the paper): round(x) = (not sign) and (int_{I-1} or ... or
    # int_0), for every sign-magnitude word with I = 1, ..., 12 integer bits (16,380 words)
    checked_int = 0
    for I_bits in range(1, 13):
        for bits in range(2 ** (1 + I_bits)):
            sign = (bits >> I_bits) & 1
            ints = [(bits >> k) & 1 for k in range(I_bits)]
            mag = sum(b_ << k for k, b_ in enumerate(ints))
            val = Fraction(-mag if sign else mag)
            f1 = 0
            gate_out = int((not sign) and (any(ints) or f1))
            assert gate_out == int(val >= Fraction(1, 2)), f"integer-only rounding fails at I={I_bits}, value {val}"
            checked_int += 1
    assert checked_int == 16380
    checked_sm["integer_only_I=1..12"] = checked_int
    for bits in range(16):
        fr = [(bits >> (3 - k)) & 1 for k in range(4)]
        val = sum(Fraction(b, 2 ** (k + 1)) for k, b in enumerate(fr))
        assert fr[0] == int(val >= Fraction(1, 2))
    # Batcher: 13 M(M+1)(M+2) + 12 M <= 90 M^3 evaluated for M = 1..500 only.  The proof for every M >= 1 is the
    # factorization 90 M^3 - 13 M(M+1)(M+2) - 12 M = M(M-1)(77M+38) in the paper (expanded below with SymPy and checked
    # symbolically in verify_independent.py).
    for M in range(1, 501):
        assert 13 * M * (M + 1) * (M + 2) + 12 * M <= 90 * (M ** 3)
    M_sym = sp.Symbol("M")
    assert sp.expand(90 * M_sym ** 3 - 13 * M_sym * (M_sym + 1) * (M_sym + 2) - 12 * M_sym - M_sym * (M_sym - 1) * (77 * M_sym + 38)) == 0
    report["thm3_2_check"] = {
        "rounding_sign_magnitude_all_representable_values_checked": checked_sm,
        "rounding_clamped_unsigned_checked": 16,
        "batcher_90_numeric_M_1_to_500": True,
        "batcher_90_all_M_by_factorization_M(M-1)(77M+38)": True,
    }

    # 3. Theorem III.4A(3): Full explicit (4n^2 + n + 1)-dim vector construction for ALL even k, ALL x,y (n=2, 4)
    mha_vec_checks = {}
    for n in (2, 4):
        N = 1 << n
        beta = mp.log(n + 2) + 15
        sb = mp.sqrt(beta)
        P_sum = [[mp.mpf(0)] * N for _ in range(N)]
        max_entry = mp.mpf(0)
        for k in range(0, n + 1, 2):
            # Explicit coordinates:
            # [0 .. n^2-1]: -beta sum_{a,b} (x_a x_b)(y_a y_b)
            # [n^2 .. n^2 + 2kn - 1]: +2k beta sum_a x_a y_a (2k copies per a)
            # [n^2 + 2kn .. n^2 + 2kn + k^2 - 1]: -beta k^2 (k^2 copies)
            # [next n coords]: dummy positive logit ln(2^n - c(|x|, k)) / n
            # [last 1 coord]: dummy negative logit -beta at (0^n, 0)
            d_non = n * n + 2 * k * n + k * k
            d_tot = d_non + n + 1
            assert d_non <= 4 * n * n and d_tot <= 4 * n * n + n + 1

            # Build K vectors for all real y in [N] and dummy y*
            K_vecs = []
            for y in range(N):
                yb = [(y >> b) & 1 for b in range(n)]
                kv = [sb * yb[a] * yb[b] for a in range(n) for b in range(n)]
                for a in range(n):
                    kv += [sb * yb[a]] * (2 * k)
                kv += [sb] * (k * k)
                kv += [mp.mpf(0)] * (n + 1)
                max_entry = max(max_entry, max(abs(v) for v in kv))
                K_vecs.append(kv)
            # Dummy key y*
            k_dum = [mp.mpf(0)] * d_non + [mp.mpf(1)] * n + [sb]
            max_entry = max(max_entry, max(abs(v) for v in k_dum))
            K_vecs.append(k_dum)

            # Build Q vectors for all real x in [N] and compute exact inner products + softmax
            for x in range(N):
                xb = [(x >> b) & 1 for b in range(n)]
                wx = bin(x).count('1')
                c_xk = math.comb(wx, k) * (1 << (n - wx)) if k <= wx else 0
                qv = [-sb * xb[a] * xb[b] for a in range(n) for b in range(n)]
                for a in range(n):
                    qv += [sb * xb[a]] * (2 * k)
                qv += [-sb] * (k * k)
                if c_xk == N:
                    assert x == 0 and k == 0
                    qv += [mp.mpf(0)] * n + [-sb]
                else:
                    qv += [mp.log(N - c_xk) / n] * n + [mp.mpf(0)]
                max_entry = max(max_entry, max(abs(v) for v in qv))
                # Exact logits via explicit dot products!
                logits = [sum(qv[c] * K_vecs[j][c] for c in range(d_tot)) for j in range(N + 1)]
                # Verify real logits match -beta*(<x,y> - k)^2 and dummy matches expected
                for y in range(N):
                    exp_l = -beta * ((bin(x & y).count('1') - k) ** 2)
                    assert abs(logits[y] - exp_l) < mp.mpf("1e-50")
                exp_dum = (-beta) if (x == 0 and k == 0) else mp.log(N - c_xk)
                assert abs(logits[N] - exp_dum) < mp.mpf("1e-50")
                mxl = max(logits)
                exps = [mp.exp(v - mxl) for v in logits]
                Z = sum(exps)
                for y in range(N):
                    P_sum[x][y] += exps[y] / Z
        assert max_entry <= max(mp.mpf(1), sb) + mp.mpf("1e-55")
        err_inf = max(abs(2 * N * P_sum[x][y] - (1 + (-1 if (bin(x & y).count('1') & 1) else 1)))
                      for x in range(N) for y in range(N))
        assert err_inf <= (n + 2) * mp.exp(-beta)
        mha_vec_checks[f"n={n}"] = {
            # both decimals are rounded upward, so neither prints a value below the quantity it reports
            "max_err": sig_up(err_inf, 6),
            "bound": sig_up((n + 2) * mp.exp(-beta), 6),
            "max_entry": mp.nstr(max_entry, 6),
            "entry_limit": mp.nstr(max(mp.mpf(1), sb), 6),
        }
    report["thm3_4a3_explicit_vectors"] = mha_vec_checks

    # 4. Theorem III.1B margin (interval-certified): N^{-1.539} + eps < 0.0141 + 3/8 < 1/2 for N >= 16
    c16 = IV.mpf(16) ** IV.mpf("-1.539")
    assert c16.b < mp.mpf("0.0141") and c16.a > mp.mpf("0.014")
    assert Fraction(141, 10000) + Fraction(3, 8) < Fraction(1, 2)
    report["thm3_1a_margin"] = {"16^-1.539": r_(mp.mpf(16) ** mp.mpf("-1.539"), 6), "bound": "0.0141"}

    # 5. Theorem III.6 GPU table at N = 1024 (FP8 E4M3 values lie in 2^-9 Z, so b = 9), interval-certified
    vals = set()
    for e_b in range(16):
        for mnt in range(8):
            if e_b == 15 and mnt == 7:
                continue
            vals.add(Fraction(mnt, 8 * 64) if e_b == 0 else (1 + Fraction(mnt, 8)) * Fraction(2) ** (e_b - 7))
    assert all((v * 512).denominator == 1 for v in vals) and min(v for v in vals if v > 0) == Fraction(1, 512)
    w5 = 10
    e2, e4 = IV.exp(IV.mpf(-18)), IV.exp(IV.mpf(-36))
    p5 = 1 / (1 + e2) ** w5
    dP = IV.sqrt((1 - p5) ** 2 + (1 + e4) ** w5 / (1 + e2) ** (2 * w5) - p5 ** 2)
    gpu = []
    for (b, q, eps_s), row in zip([(9, 8, "0.10"), (4, 16, "0.10"), (4, 32, "0.10"), (0, 1, "0.25")],
                                  METRICS["part3_rigidity_approx_quantized"]["gpu_table_N1024"]):
        ep = IV.mpf(eps_s) + dP
        lb = (1 - ep ** 2) * 1024 * (q - IV.log(1 + ep / IV.sqrt(1 - ep ** 2)) / IV.log(2)) / (q + b)
        c_lo, c_hi = int(mp.ceil(mp.mpf(lb.a))), int(mp.ceil(mp.mpf(lb.b)))
        assert c_lo == c_hi and (row["b"], row["q"]) == (b, q) and row["lb_ceil"] == c_lo
        assert r_(mp.mpf(lb.a), 6) == r_(mp.mpf(lb.b), 6) == row["lb_exact_6dp"]
        assert r_(Fraction(c_lo * 100, 1024), 2) + "%" == row["ceil_pct_2dp"]
        gpu.append({"b": b, "q": q, "lb": row["lb_exact_6dp"], "ceil": c_lo})
    assert [g["ceil"] for g in gpu] == [469, 805, 898, 642]
    report["thm3_6_gpu_table"] = gpu

    return report


def audit_part4_pass2() -> dict:
    report = {}

    # 1. Theorem IV.1B: Exact Fraction verification of simultaneous-arrival dummy (0, 0) covariance identity!
    # D_q A_new(0) = (T / (T+1)) * (alpha * v_scale) * [Sigma'_T ; S^T Sigma'_T]
    # where Sigma'_T = Sigma_T + (1/(T+1)) x_bar x_bar^T >= Sigma_T!
    s_f = [Fraction(3, 5), Fraction(4, 5), Fraction(0, 1)]
    xs_f = [
        [Fraction(1), Fraction(2), Fraction(1)],
        [Fraction(3), Fraction(1), Fraction(-1)],
        [Fraction(0), Fraction(2), Fraction(2)],
        [Fraction(2), Fraction(-1), Fraction(1)],
        [Fraction(1), Fraction(1), Fraction(3)],
    ]
    T_f, d_f = len(xs_f), 3
    alpha_f, vsc_f = Fraction(1, 5), Fraction(1, 7)
    ys_f = [sum(xs_f[t][j] * s_f[j] for j in range(d_f)) for t in range(T_f)]
    mean_x = [sum(xs_f[t][j] for t in range(T_f)) / T_f for j in range(d_f)]
    Sigma_T = [[sum((xs_f[t][i] - mean_x[i]) * (xs_f[t][j] - mean_x[j]) for t in range(T_f)) / T_f
                for j in range(d_f)] for i in range(d_f)]
    Sigma_prime = [[Sigma_T[i][j] + mean_x[i] * mean_x[j] / (T_f + 1)
                    for j in range(d_f)] for i in range(d_f)]
    # Build (T+1) tokens with dummy (0, 0) at index T_f
    K_new = [[alpha_f * xs_f[t][j] for j in range(d_f)] + [Fraction(0)] for t in range(T_f)] + [[Fraction(0)] * (d_f + 1)]
    V_new = [[vsc_f * xs_f[t][j] for j in range(d_f)] + [vsc_f * ys_f[t]] for t in range(T_f)] + [[Fraction(0)] * (d_f + 1)]
    mu_k = [sum(K_new[t][j] for t in range(T_f + 1)) / (T_f + 1) for j in range(d_f + 1)]
    mu_v = [sum(V_new[t][i] for t in range(T_f + 1)) / (T_f + 1) for i in range(d_f + 1)]
    # Exact Jacobian D_q A_new(0)_{i, j} = Cov_{T+1}(V_i, K_j)
    sf = Fraction(T_f, T_f + 1) * alpha_f * vsc_f
    for i in range(d_f):
        for j in range(d_f):
            cov_ij = sum((V_new[t][i] - mu_v[i]) * (K_new[t][j] - mu_k[j]) for t in range(T_f + 1)) / (T_f + 1)
            assert cov_ij == sf * Sigma_prime[i][j]
    for j in range(d_f):
        cov_dj = sum((V_new[t][d_f] - mu_v[d_f]) * (K_new[t][j] - mu_k[j]) for t in range(T_f + 1)) / (T_f + 1)
        rhs_dj = sf * sum(s_f[i] * Sigma_prime[i][j] for i in range(d_f))
        assert cov_dj == rhs_dj
    # Check 32*sqrt(2) * (65/64) < 46 and truncation slack e + 0.01 < 3
    assert 32 * mp.sqrt(2) * mp.mpf(65) / 64 < 46
    assert mp.e + mp.mpf("0.01") < 3
    # Check Part A truncation + oracle slack: log((1+eps)/(1-eps)) + 1e-3*eps <= 2.002*eps for eps <= 0.01
    eps_chk = mp.mpf("0.01")
    assert mp.log((1 + eps_chk) / (1 - eps_chk)) + mp.mpf("0.001") * eps_chk <= mp.mpf("2.002") * eps_chk
    report["thm4_1_check"] = {
        "dummy_zero_token_cov_identity_exact": True,
        "scale_65_64_factor": mp.nstr(32 * mp.sqrt(2) * mp.mpf(65) / 64, 7),
        "truncation_slack_ok": True,
    }

    # 2. Theorem IV.2: Check Regime A (n >= 262, r^2 >= 6) AND probe Regime B (eps in (0.05, 0.10] edge case!)
    for r_sq in (mp.mpf(6), mp.mpf("6.001"), mp.mpf(8), mp.mpf(12), mp.mpf(20)):
        r1_sq = r_sq - 1
        m_e = int(mp.floor(mp.exp(2 * r1_sq) / 22000))
        assert m_e >= 1
        for n in (262, 263, 500, 100000):
            m_n = int(mp.floor((n - 132) / (1 + 354 * mp.exp(-r_sq))))
            m_att = min(m_n, m_e)
            assert m_att >= 1
            for m in (1, m_att):
                D = 354 * (mp.exp(r1_sq) + m)
                J = int(mp.ceil(D / mp.exp(r_sq)))
                B = J * mp.exp(r_sq)
                assert m + J <= n
                assert D <= B < (1 + mp.e / 354) * D

    # Probe Regime B edge case: n=2, d=4, r=5, eps=0.10
    d_b, r_b, eps_b = 4, mp.mpf(5), mp.mpf("0.10")
    k_b = min(d_b, int(mp.floor(r_b ** 4 / (400 * eps_b ** 2))))  # 4
    r_eff_b = min(r_b, mp.mpf(k_b) ** mp.mpf("0.25"))  # sqrt(2)
    u_b = (r_eff_b ** 2) / mp.sqrt(k_b)  # 1.0
    gap_b = mp.tanh(u_b / 2)  # 0.462117
    assert gap_b > 2 * eps_b
    min_gap_over_eps = mp.mpf(10) ** 9
    for eps_t in ("1e-5", "1e-4", "0.01", "0.05", "0.08", "0.10"):
        eps_t = mp.mpf(eps_t)
        for r_t in ("0.2", "1.0", "1.5", "5.0", "20.0"):
            r_t = mp.mpf(r_t)
            for d_t in (2, 4, 100, 10000):
                k_t = min(d_t, int(mp.floor(r_t ** 4 / (400 * eps_t ** 2))))
                if k_t == 0:
                    continue
                r_eff_t = min(r_t, mp.mpf(k_t) ** mp.mpf("0.25"))
                u_t = (r_eff_t ** 2) / mp.sqrt(k_t)
                gap_t = mp.tanh(u_t / 2)
                min_gap_over_eps = min(min_gap_over_eps, gap_t / eps_t)
                assert gap_t > mp.mpf("4.6") * eps_t
                yp = 1 / (1 + mp.exp(u_t))
                ym = 1 / (1 + mp.exp(-u_t))
                assert abs((ym - yp) - gap_t) < mp.mpf("1e-55")
                assert mp.sqrt((1 - yp) ** 2 + yp ** 2) <= 1
    report["thm4_2_check"] = {
        "regime_A_m_plus_J_le_n_ok": True,
        "regime_B_edge_eps010": {
            "u": r_(u_b, 6), "20_eps": r_(20 * eps_b, 2),
            "u_in_20eps_to_1_fails_when_eps_gt_0p05": bool(not (20 * eps_b <= u_b <= 1)),
            "actual_gap_tanh_u_over_2": r_(gap_b, 6),
            "min_gap_over_eps_all_grid": r_(min_gap_over_eps, 4),
            "always_gt_2eps": True,
        },
    }

    # 3. Theorem IV.4: Table 6 in 65-digit mpmath, all five columns, with an explicit tail bound for the
    #    Chebyshev-Bessel sums: sum_{k>=K} I_k(R) <= 2 (R/2)^K / K! * exp(R^2/(4(K+1))) for K >= R.
    eps_t = mp.mpf("1e-4")
    th = IV.mpf("1.268")
    c_low_i = th / IV.log((2 + th) / (2 - th) + IV.sqrt(((2 + th) / (2 - th)) ** 2 - 1))
    assert c_low_i.a >= mp.mpf("0.58258285") and c_low_i.b < mp.mpf("0.58258286")
    rows = []
    for R, mrow in zip((1, 4, 16, 40), METRICS["part4_streaming_kv"]["deg_table_eps1e_4"]):
        R_mp = mp.mpf(R)
        eR = mp.exp(R_mp)
        K = 180
        I_vals = [mp.besseli(k, R_mp) for k in range(K)]
        tailK = 2 * (R_mp / 2) ** K / mp.factorial(K) * mp.exp(R_mp ** 2 / (4 * (K + 1)))
        assert tailK < mp.mpf("1e-60")
        p_tri = next(p for p in range(1, K - 1) if 2 * eR * (sum(I_vals[k] for k in range(p + 1, K)) + tailK) <= eps_t)
        p_alt = next(p for p in range(1, K - 1) if 2 * eR * (abs(sum(((-1) ** k) * I_vals[k] for k in range(p + 1, K))) + tailK) <= eps_t)
        assert p_tri == p_alt
        t_sum, term, p_tay = Fraction(1), Fraction(1), None
        for p in range(1, 400):
            term = term * (-R) / p
            t_sum += term
            if abs(mp.mpf(t_sum.numerator) / t_sum.denominator - mp.exp(-R_mp)) * eR <= eps_t:
                p_tay = p
                break
        p_1t = next(p for p in range(max(1, R), 400) if eR * mp.mpf(R) ** (p + 1) / mp.factorial(p + 1) <= eps_t)
        ext_i = c_low_i * R - 3
        ext = max(0, int(mp.ceil(mp.mpf(ext_i.a))))
        assert ext == max(0, int(mp.ceil(mp.mpf(ext_i.b))))
        got = {"R": R, "p_tay_exact": p_tay, "p_tay_first_term_ub": p_1t, "p_cheb": p_tri, "extremal_lb": ext}
        assert got == mrow, f"Table 6 mismatch at R={R}: {got} vs {mrow}"
        rows.append(got)
    assert [r["p_cheb"] for r in rows] == [6, 13, 40, 93] and [r["extremal_lb"] for r in rows] == [0, 0, 7, 21]
    report["thm4_4_check"] = {"degree_table_65digit": rows, "c_low_theta1268_floor8": "0.58258285"}
    return report


def main() -> None:
    out = {
        "script": "recheck_parts34",
        "part3": audit_part3_pass2(),
        "part4": audit_part4_pass2(),
    }
    print(json.dumps(out, indent=2))
    print("RECHECK_PARTS_3_4: COMPLETE (independent recomputation and boundary checks passed).")


if __name__ == "__main__":
    main()
