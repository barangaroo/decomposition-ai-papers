#!/usr/bin/env python3
"""Exact checks for the Gaussian family of Section 4 of the paper (Theorem 4.4).

All quantities that enter an assertion are exact: integrals are enclosed by
outward-rounded fixed-point integer intervals (scale D = 10^18) with
second-derivative midpoint-rule remainders and the exact tail bound e^{-S_max};
positive definiteness of the Hessian is checked by exact Fraction leading
principal minors; positivity of the barrier polynomials P_1, P_2 on [0, inf)
is checked by exact Sturm sequences of primitive integer polynomials.
Floats appear only in printed summaries: the certified bounds printed on success
are rounded outward (and asserted to be so); numbers inside failure messages are
rounded to nearest and are diagnostics only.

Checks:
  1. N_0 = 2 (calibration against Laestadius-Csirik arXiv:2610.27294v1,
     Theorem 3.1(i)): encloses the minimiser u* in B_2(u_0, 1/100) and checks
     that P_1, P_2 have no root on [0, inf) (Lemmas 4.1 and 4.3).
  2. N_0 = 3, 5, 7: the same certificate (Theorem 4.4):
       - outward interval bound on ||grad Phi(u_0)||_2,
       - Hessian H_0 enclosure and lambda_min(H_0) >= mu_0 by Sylvester minors,
       - Lemma 4.1(2): u* in B_2(u_0, r),
       - Sturm: P_1 > 0 and P_2 > 0 on [0, inf), giving (I1) and (I2).
  3. Exact rational spot checks at three points s in {1/3, 1, 2} for
     P(s) = 1 + (5/2)s + (21/8)s^2 of the factorisation identities of
     Lemma 4.2, B_z > 0, j^p + rho A = 0, and the axial parameter thresholds.

Refuses to run under python -O. Options: --base (N_0 = 2 only), --mutate
(four negative controls: known-false statements that the routines above must
refute; then a final, intentional assertion failure, so the exit code is 1).
"""
import argparse
import math
import sys
from fractions import Fraction


# ---- Exact outward-rounded fixed-point interval arithmetic (scale D = 10^18) ----
D = 10 ** 18


def _fdiv(a, b):
    # floor(a / b) for b > 0
    return a // b


def _cdiv(a, b):
    # ceil(a / b) for b > 0
    return -((-a) // b)


def iv_from_frac(fr):
    n, d = fr.numerator, fr.denominator
    return (_fdiv(n * D, d), _cdiv(n * D, d))


def iv_from_int(k):
    return (k * D, k * D)


def iv_add(x, y):
    return (x[0] + y[0], x[1] + y[1])


def iv_sub(x, y):
    return (x[0] - y[1], x[1] - y[0])


def iv_neg(x):
    return (-x[1], -x[0])


def iv_mul(x, y):
    prods = (x[0] * y[0], x[0] * y[1], x[1] * y[0], x[1] * y[1])
    return (_fdiv(min(prods), D), _cdiv(max(prods), D))


def iv_div_pos(x, y):
    # Requires y[0] > 0
    if y[0] <= 0:
        raise ValueError(f"Non-positive denominator interval: {y}")
    cands = (
        _fdiv(x[0] * D, y[0]), _fdiv(x[0] * D, y[1]),
        _fdiv(x[1] * D, y[0]), _fdiv(x[1] * D, y[1]),
    )
    cands_hi = (
        _cdiv(x[0] * D, y[0]), _cdiv(x[0] * D, y[1]),
        _cdiv(x[1] * D, y[0]), _cdiv(x[1] * D, y[1]),
    )
    return (min(cands), max(cands_hi))


def iv_exp_pos(s_lo, s_hi, M=64):
    """Strict enclosure of [e^{s_lo}, e^{s_hi}] for 0 <= s_lo <= s_hi < M + 1."""
    def _exp_bounds(s_int, want_hi):
        # e^s = sum_{j=0}^M s^j/j! + rem, where 0 <= rem <= s^{M+1}/(M+1)! * (M+2)/(M+2-s)
        term = D
        tot = D
        for j in range(1, M + 1):
            if want_hi:
                term = _cdiv(term * s_int, j * D)
            else:
                term = _fdiv(term * s_int, j * D)
            tot += term
        if want_hi:
            rem = _cdiv(term * s_int, (M + 1) * D)
            denom = (M + 2) * D - s_int
            if denom <= 0:
                raise ValueError("M too small for exp bound")
            rem = _cdiv(rem * (M + 2) * D, denom)
            return tot + rem
        return tot

    return (_exp_bounds(s_lo, False), _exp_bounds(s_hi, True))


def iv_exp_neg(s_lo, s_hi):
    """Strict enclosure of [e^{-s_hi}, e^{-s_lo}] for 0 <= s_lo <= s_hi."""
    ep = iv_exp_pos(s_lo, s_hi, M=64)
    return (_fdiv(D * D, ep[1]), _cdiv(D * D, ep[0]))


def iv_exp_neg_signed(x_frac, M=24):
    """Strict enclosure of e^{x} for small rational |x| <= 1/2 using Taylor."""
    assert abs(x_frac) <= Fraction(1, 2), f"|x|={x_frac} > 1/2"
    if x_frac >= 0:
        lo, hi = iv_from_frac(x_frac)
        return iv_exp_pos(lo, hi, M=M)
    ax = -x_frac
    lo, hi = iv_from_frac(ax)
    ep = iv_exp_pos(lo, hi, M=M)
    return (_fdiv(D * D, ep[1]), _cdiv(D * D, ep[0]))


def _poly_eval_iv(coeffs, x):
    acc = coeffs[-1]
    for c in reversed(coeffs[:-1]):
        acc = iv_add(iv_mul(acc, x), c)
    return acc


def integrate_pk(t_ivs, k, S_max=16, n_sub=400, want_pk_pj=None):
    """Strictly enclose I_k = int_0^inf e^{-s} (t_k s^k / P(s)) ds (and optionally
    J_{kj} = int_0^inf e^{-s} (t_k t_j s^{k+j} / P(s)^2) ds for all k,j>=1) using
    exact midpoint + Leibniz second-derivative remainder on each subinterval."""
    N = len(t_ivs)
    # Build derivative coefficients of P, P', P''
    tp_ivs = [iv_mul(iv_from_int(i), t_ivs[i]) for i in range(1, N)] or [(0, 0)]
    tpp_ivs = [iv_mul(iv_from_int(i * (i - 1)), t_ivs[i]) for i in range(2, N)] or [(0, 0)]

    # Build grid: exact even-integer widths so m = (a + b) // 2 is exact (0 ulp).
    # Pick n1, n2 dividing 10^6 so 2*D and (S_max-2)*D are divisible by 2*n1, 2*n2.
    pts = []
    n1 = n_sub // 2
    n2 = n_sub - n1
    assert (2 * D) % (2 * n1) == 0 and ((S_max - 2) * D) % (2 * n2) == 0, (n1, n2, S_max)
    for i in range(n1):
        pts.append(2 * D * i // n1)
    for i in range(n2 + 1):
        pts.append(2 * D + (S_max - 2) * D * i // n2)

    if want_pk_pj is None:
        tot = (0, 0)
        for i in range(len(pts) - 1):
            a, b = pts[i], pts[i + 1]
            width = b - a
            assert width % 2 == 0
            h_up = width // 2
            m = (a + b) // 2
            assert 2 * m == a + b
            # Midpoint value g(m) = e^{-m} * t_k * m^k / P(m)
            em_m = iv_exp_neg(m, m)
            mk = iv_from_int(1)
            for _ in range(k):
                mk = iv_mul(mk, (m, m))
            Pm = _poly_eval_iv(t_ivs, (m, m))
            gm = iv_div_pos(iv_mul(em_m, iv_mul(t_ivs[k], mk)), Pm)
            # Certified interval enclosure of g''(s) on [a, b]
            # Write g = u * v where u = t_k s^k e^{-s}, v = 1/P(s)
            # u' = t_k e^{-s} (k s^{k-1} - s^k)
            # u'' = t_k e^{-s} (k(k-1) s^{k-2} - 2k s^{k-1} + s^k)
            # v' = -P'/P^2,  v'' = (2 (P')^2 - P P'') / P^3
            # g'' = u'' v + 2 u' v' + u v''
            s_iv = (a, b)
            es = iv_exp_neg(a, b)
            # powers of s_iv
            sp = [iv_from_int(1)]
            for _ in range(k):
                sp.append(iv_mul(sp[-1], s_iv))
            uk = sp[k]
            uk1 = sp[k - 1] if k >= 1 else (0, 0)
            uk2 = sp[k - 2] if k >= 2 else (0, 0)
            tk_es = iv_mul(t_ivs[k], es)
            u = iv_mul(tk_es, uk)
            up = iv_mul(tk_es, iv_sub(iv_mul(iv_from_int(k), uk1), uk))
            upp = iv_mul(
                tk_es,
                iv_add(iv_sub(iv_mul(iv_from_int(k * (k - 1)), uk2), iv_mul(iv_from_int(2 * k), uk1)), uk),
            )
            P = _poly_eval_iv(t_ivs, s_iv)
            Pp = _poly_eval_iv(tp_ivs, s_iv)
            Ppp = _poly_eval_iv(tpp_ivs, s_iv)
            P2 = iv_mul(P, P)
            P3 = iv_mul(P2, P)
            v = iv_div_pos(iv_from_int(1), P)
            vp = iv_neg(iv_div_pos(Pp, P2))
            vpp = iv_div_pos(iv_sub(iv_mul(iv_from_int(2), iv_mul(Pp, Pp)), iv_mul(P, Ppp)), P3)
            gpp = iv_add(iv_add(iv_mul(upp, v), iv_mul(iv_from_int(2), iv_mul(up, vp))), iv_mul(u, vpp))
            M2 = max(abs(gpp[0]), abs(gpp[1]))
            # Remainder bound: (h^3 / 3) * M2
            h3 = _cdiv(_cdiv(h_up * h_up, D) * h_up, D)
            rem = _cdiv(h3 * M2, 3 * D)
            # Contribution: width * g(m) +/- rem
            c_lo = _fdiv(width * gm[0], D) - rem
            c_hi = _cdiv(width * gm[1], D) + rem
            tot = (tot[0] + c_lo, tot[1] + c_hi)
        # Exact tail: 0 <= int_{S_max}^inf e^{-s} p_k(s) ds <= e^{-S_max}
        tail_hi = iv_exp_neg(S_max * D, S_max * D)[1]
        return (tot[0], tot[1] + tail_hi)

    # Joint fast pass for all I_k (k=1..N-1) and J_{kj} (1<=k<=j<=N-1)
    I_tot = [(0, 0)] * N
    J_tot = [[(0, 0)] * N for _ in range(N)]
    for i in range(len(pts) - 1):
        a, b = pts[i], pts[i + 1]
        width = b - a
        assert width % 2 == 0
        h_up = width // 2
        h3 = _cdiv(_cdiv(h_up * h_up, D) * h_up, D)
        m = (a + b) // 2
        assert 2 * m == a + b
        s_iv = (a, b)
        es = iv_exp_neg(a, b)
        em_m = iv_exp_neg(m, m)
        P = _poly_eval_iv(t_ivs, s_iv)
        Pp = _poly_eval_iv(tp_ivs, s_iv)
        Ppp = _poly_eval_iv(tpp_ivs, s_iv)
        P2 = iv_mul(P, P)
        P3 = iv_mul(P2, P)
        P4 = iv_mul(P2, P2)
        Pm = _poly_eval_iv(t_ivs, (m, m))
        Pm2 = iv_mul(Pm, Pm)
        # v = 1/P, w = 1/P^2
        v = iv_div_pos(iv_from_int(1), P)
        vp = iv_neg(iv_div_pos(Pp, P2))
        vpp = iv_div_pos(iv_sub(iv_mul(iv_from_int(2), iv_mul(Pp, Pp)), iv_mul(P, Ppp)), P3)
        w = iv_div_pos(iv_from_int(1), P2)
        wp = iv_neg(iv_div_pos(iv_mul(iv_from_int(2), Pp), P3))
        wpp = iv_div_pos(iv_sub(iv_mul(iv_from_int(6), iv_mul(Pp, Pp)), iv_mul(iv_mul(iv_from_int(2), P), Ppp)), P4)

        sp = [iv_from_int(1)]
        mp = [iv_from_int(1)]
        for _ in range(2 * N - 1):
            sp.append(iv_mul(sp[-1], s_iv))
            mp.append(iv_mul(mp[-1], (m, m)))

        for k in range(1, N):
            tk_es = iv_mul(t_ivs[k], es)
            uk = sp[k]
            uk1 = sp[k - 1]
            uk2 = sp[k - 2] if k >= 2 else (0, 0)
            u = iv_mul(tk_es, uk)
            up = iv_mul(tk_es, iv_sub(iv_mul(iv_from_int(k), uk1), uk))
            upp = iv_mul(
                tk_es,
                iv_add(iv_sub(iv_mul(iv_from_int(k * (k - 1)), uk2), iv_mul(iv_from_int(2 * k), uk1)), uk),
            )
            gm = iv_div_pos(iv_mul(em_m, iv_mul(t_ivs[k], mp[k])), Pm)
            gpp = iv_add(iv_add(iv_mul(upp, v), iv_mul(iv_from_int(2), iv_mul(up, vp))), iv_mul(u, vpp))
            rem = _cdiv(h3 * max(abs(gpp[0]), abs(gpp[1])), 3 * D)
            I_tot[k] = (I_tot[k][0] + _fdiv(width * gm[0], D) - rem, I_tot[k][1] + _cdiv(width * gm[1], D) + rem)

            if want_pk_pj:
                for j in range(k, N):
                    q = k + j
                    tkj_es = iv_mul(iv_mul(t_ivs[k], t_ivs[j]), es)
                    uq = iv_mul(tkj_es, sp[q])
                    uqp = iv_mul(tkj_es, iv_sub(iv_mul(iv_from_int(q), sp[q - 1]), sp[q]))
                    uqpp = iv_mul(
                        tkj_es,
                        iv_add(
                            iv_sub(iv_mul(iv_from_int(q * (q - 1)), sp[q - 2]), iv_mul(iv_from_int(2 * q), sp[q - 1])),
                            sp[q],
                        ),
                    )
                    hm = iv_div_pos(iv_mul(em_m, iv_mul(iv_mul(t_ivs[k], t_ivs[j]), mp[q])), Pm2)
                    hpp = iv_add(iv_add(iv_mul(uqpp, w), iv_mul(iv_from_int(2), iv_mul(uqp, wp))), iv_mul(uq, wpp))
                    remj = _cdiv(h3 * max(abs(hpp[0]), abs(hpp[1])), 3 * D)
                    lo = J_tot[k][j][0] + _fdiv(width * hm[0], D) - remj
                    hi = J_tot[k][j][1] + _cdiv(width * hm[1], D) + remj
                    J_tot[k][j] = (lo, hi)
                    J_tot[j][k] = (lo, hi)

    tail_hi = iv_exp_neg(S_max * D, S_max * D)[1]
    for k in range(1, N):
        I_tot[k] = (I_tot[k][0], I_tot[k][1] + tail_hi)
        if want_pk_pj:
            for j in range(1, N):
                J_tot[k][j] = (J_tot[k][j][0], J_tot[k][j][1] + tail_hi)
    return I_tot, J_tot


# ---- Exact primitive-integer polynomial Sturm theorem on [0, +inf) ----
def _p_trim(p):
    p = list(p)
    while len(p) > 1 and p[-1] == 0:
        p.pop()
    return p


def _p_prim(p):
    p = _p_trim(p)
    g = 0
    for c in p:
        g = math.gcd(g, abs(c))
    if g > 1:
        p = [c // g for c in p]
    return p


def _p_deriv(p):
    if len(p) <= 1:
        return [0]
    return [i * p[i] for i in range(1, len(p))]


def _p_neg_prem(a, b):
    """Return -pseudo_rem(a, b) with positive scaling (preserves Sturm signs!)."""
    a = list(_p_trim(a))
    b = _p_trim(b)
    db = len(b) - 1
    lb = b[-1]
    while len(a) - 1 >= db and not (len(a) == 1 and a[0] == 0):
        da = len(a) - 1
        la = a[-1]
        # Multiply a by |lb| (positive!) so leading term cancels without sign flip
        # if lb < 0, multiply by lb^2? Better: multiply by |lb|, subtract la*sign(lb)*s^{da-db}*b.
        mul = abs(lb)
        sgn = 1 if lb > 0 else -1
        shift = da - db
        new_a = [c * mul for c in a]
        for j in range(db + 1):
            new_a[shift + j] -= la * sgn * b[j]
        a = _p_trim(new_a)
    return _p_prim([-c for c in a])


def _sign_changes(seq):
    nz = [1 if x > 0 else -1 for x in seq if x != 0]
    return sum(1 for i in range(len(nz) - 1) if nz[i] != nz[i + 1])


def sturm_roots_ge0(int_coeffs):
    """Count distinct real roots in [0, +inf) of a square-free integer polynomial."""
    p = _p_prim(int_coeffs)
    seq = [p, _p_prim(_p_deriv(p))]
    while len(seq[-1]) > 1:
        r = _p_neg_prem(seq[-2], seq[-1])
        if len(r) == 1 and r[0] == 0:
            raise ValueError("Polynomial is not square-free (non-trivial GCD with derivative)!")
        seq.append(r)
    # Verify exact sign at 0 (assume p(0) != 0)
    if p[0] == 0:
        raise ValueError("Root at 0!")
    v0 = _sign_changes([q[0] for q in seq])
    vinf = _sign_changes([q[-1] for q in seq])
    return v0 - vinf


def _poly_add(a, b):
    n = max(len(a), len(b))
    return [(a[i] if i < len(a) else Fraction(0)) + (b[i] if i < len(b) else Fraction(0)) for i in range(n)]


def _poly_sub(a, b):
    n = max(len(a), len(b))
    return [(a[i] if i < len(a) else Fraction(0)) - (b[i] if i < len(b) else Fraction(0)) for i in range(n)]


def _poly_mul(a, b):
    r = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            r[i + j] += x * y
    return r


def _poly_scale(a, c):
    return [x * c for x in a]


def _poly_shift(a, k):
    return [Fraction(0)] * k + list(a)


def _poly_to_int(a):
    lcm_d = 1
    for x in a:
        lcm_d = math.lcm(lcm_d, x.denominator)
    return _p_prim([int(x * lcm_d) for x in a])


def build_barrier_polys(t_fracs, r_frac):
    """Build exact Fraction polynomials P_1(s) and P_2(s) whose strict positivity
    on [0, inf) proves (I1) and (I2) uniformly for ALL u in B_2(u_0, r)."""
    N = len(t_fracs)
    em_iv = iv_exp_neg_signed(-2 * r_frac)
    ep_iv = iv_exp_neg_signed(2 * r_frac)
    em4_iv = iv_exp_neg_signed(-4 * r_frac)
    em = Fraction(em_iv[0], D)       # exact lower bound <= e^{-2r}
    ep = Fraction(ep_iv[1], D)       # exact upper bound >= e^{2r}
    em4 = Fraction(em4_iv[0], D)     # exact lower bound <= e^{-4r}
    assert em > 0 and em4 > 0 and ep > 0, (em, ep, em4)

    P = list(t_fracs)
    Pp = [i * P[i] for i in range(1, N)] or [Fraction(0)]
    Ppp = [i * (i - 1) * P[i] for i in range(2, N)] or [Fraction(0)]
    P2 = _poly_mul(P, P)
    sP = _poly_shift(P, 1)
    sPp = _poly_shift(Pp, 1)
    # Numerator of s * f_0'(s): s * ((P' + s P'') P - s (P')^2)
    f0_num = sPp
    fp0_num = _poly_sub(_poly_mul(_poly_add(Pp, _poly_shift(Ppp, 1)), P), _poly_shift(_poly_mul(Pp, Pp), 1))
    # P_1(s) = s P^2 + 2 em (s P' P + fp0_num) - 2(N-1) P^2
    P1 = _poly_add(
        _poly_sub(_poly_shift(P2, 1), _poly_scale(P2, 2 * (N - 1))),
        _poly_scale(_poly_add(_poly_mul(f0_num, P), fp0_num), 2 * em),
    )
    # P_2(s) = s^2 P^2 + 2 em s^2 P' P - 2 ep s fp0_num - 2(ep - em4) s^2 (P')^2 - 2 N s P^2 + (P + em s P')^2
    Q = _poly_add(P, _poly_scale(sPp, em))
    P2_poly = _poly_add(
        _poly_add(
            _poly_sub(_poly_shift(P2, 2), _poly_scale(_poly_shift(P2, 1), 2 * N)),
            _poly_scale(_poly_shift(_poly_mul(Pp, P), 2), 2 * em),
        ),
        _poly_add(
            _poly_sub(
                _poly_scale(_poly_shift(fp0_num, 1), -2 * ep),
                _poly_scale(_poly_shift(_poly_mul(Pp, Pp), 2), 2 * (ep - em4)),
            ),
            _poly_mul(Q, Q),
        ),
    )
    return P1, P2_poly


def _det_frac(M):
    n = len(M)
    A = [list(row) for row in M]
    det = Fraction(1)
    for i in range(n):
        piv = next((r for r in range(i, n) if A[r][i] != 0), -1)
        if piv == -1:
            return Fraction(0)
        if piv != i:
            A[i], A[piv] = A[piv], A[i]
            det = -det
        pv = A[i][i]
        det *= pv
        for r in range(i + 1, n):
            if A[r][i] != 0:
                fac = A[r][i] / pv
                for c in range(i, n):
                    A[r][c] -= fac * A[i][c]
    return det


def _sylvester_pd(M_frac):
    """Exact Sylvester criterion: return True iff all leading principal minors > 0."""
    for k in range(1, len(M_frac) + 1):
        sub = [row[:k] for row in M_frac[:k]]
        if _det_frac(sub) <= 0:
            return False
    return True


def certify_N(N, t_strs, r_frac, S_max=16, n_sub=400, mu_try=None):
    t_fracs = [Fraction(1)] + [Fraction(s) for s in t_strs]
    assert len(t_fracs) == N
    t_ivs = [iv_from_frac(x) for x in t_fracs]
    I_ivs, J_ivs = integrate_pk(t_ivs, 0, S_max=S_max, n_sub=n_sub, want_pk_pj=True)
    target = iv_from_frac(Fraction(1, N))
    # Upper bound on ||grad Phi(u_0)||_2^2
    g2_hi = 0
    max_g = 0
    for k in range(1, N):
        diff = iv_sub(I_ivs[k], target)
        abs_hi = max(abs(diff[0]), abs(diff[1]))
        max_g = max(max_g, abs_hi)
        g2_hi += _cdiv(abs_hi * abs_hi, D)
    # Build midpoint Hessian H_mid and exact entrywise error bound delta
    d = N - 1
    H_mid = [[Fraction(0)] * d for _ in range(d)]
    delta_int = 0
    for i in range(1, N):
        for j in range(1, N):
            iv = iv_sub(I_ivs[i], J_ivs[i][i]) if i == j else iv_neg(J_ivs[i][j])
            mid = (iv[0] + iv[1]) // 2
            rad = _cdiv(iv[1] - iv[0], 2)
            H_mid[i - 1][j - 1] = Fraction(mid, D)
            delta_int = max(delta_int, rad)
    # Gershgorin / Frobenius norm error bound: ||H_0 - H_mid||_2 <= d * delta
    err_op = d * Fraction(delta_int, D)
    assert mu_try is not None
    shifted = [[H_mid[i][j] - (mu_try if i == j else Fraction(0)) for j in range(d)] for i in range(d)]
    assert _sylvester_pd(shifted), f"N={N}: H_mid - {mu_try} I not PD!"
    lmin_lb = mu_try - err_op
    assert lmin_lb > 0, f"N={N}: lmin_lb={lmin_lb} <= 0"
    em_lb = Fraction(iv_exp_neg_signed(-2 * r_frac)[0], D)
    # Strong convexity enclosure check: ||grad||_2 < (1/2) e^{-2r} lmin_lb * r
    rhs = Fraction(1, 2) * em_lb * lmin_lb * r_frac
    g2_frac = Fraction(g2_hi, D)
    assert g2_frac < rhs * rhs, f"N={N}: grad {float(g2_frac)**0.5:.3e} >= rhs {float(rhs):.3e}"
    # Exact Sturm positivity of P_1(s) and P_2(s) on [0, +inf)
    P1, P2 = build_barrier_polys(t_fracs, r_frac)
    p1i, p2i = _poly_to_int(P1), _poly_to_int(P2)
    assert p1i[0] > 0 and p1i[-1] > 0, (N, "P1 endpoint", p1i[0], p1i[-1])
    assert p2i[0] > 0 and p2i[-1] > 0, (N, "P2 endpoint", p2i[0], p2i[-1])
    r1 = sturm_roots_ge0(p1i)
    r2 = sturm_roots_ge0(p2i)
    assert r1 == 0 and r2 == 0, f"N={N}: Sturm roots r1={r1}, r2={r2}"
    def _fmt_up(frac, digits=2):
        # Conservative upward scientific format (never rounds down)
        v = float(frac)
        if v == 0.0:
            return "0.00e+00"
        exp = int(math.floor(math.log10(abs(v))))
        scale = Fraction(10) ** (digits - exp)
        m_int = _cdiv(frac.numerator * scale.numerator, frac.denominator * scale.denominator)
        out = Fraction(m_int, scale)
        return f"{float(out):.{digits}e}"

    def _fmt_dn(frac, digits=2, fixed=None):
        # Conservative downward format (never rounds up)
        if fixed is not None:
            scale = 10 ** fixed
            m_int = _fdiv(frac.numerator * scale, frac.denominator)
            return f"{m_int / scale:.{fixed}f}"
        v = float(frac)
        exp = int(math.floor(math.log10(abs(v))))
        scale = Fraction(10) ** (digits - exp)
        m_int = _fdiv(frac.numerator * scale.numerator, frac.denominator * scale.denominator)
        out = Fraction(m_int, scale)
        return f"{float(out):.{digits}e}"

    _s_hi = math.isqrt(g2_hi * D)
    g_ub = Fraction(_s_hi if _s_hi * _s_hi == g2_hi * D else _s_hi + 1, D)
    assert g_ub * g_ub >= g2_frac
    s_g, s_rhs, s_lmin = _fmt_up(g_ub, 2), _fmt_dn(rhs, 2), _fmt_dn(lmin_lb, fixed=4)
    # the printed bounds are themselves certified: rounded outward and still separated
    assert Fraction(s_g) >= g_ub and Fraction(s_rhs) <= rhs and Fraction(s_lmin) <= lmin_lb, (N, s_g, s_rhs, s_lmin)
    assert Fraction(s_g) < Fraction(s_rhs), (N, s_g, s_rhs)
    print(f"  N={N}: ||grad||<={s_g} < {s_rhs} (lmin>={s_lmin}, r={r_frac}); Sturm P1:{r1} (deg {len(p1i)-1}), P2:{r2} (deg {len(p2i)-1}) OK")
    return g2_frac, rhs, lmin_lb, r1, r2


def axial_margin(c2, top):
    """Gap between the axial excitation threshold c^2 and the highest occupied planar level."""
    return c2 - top


def check_algebra_identities():
    print("[Algebra] Exact operator identities, curl positivity, and M-well parameters:")
    # Verify Sturm implementation on known control polynomials
    assert sturm_roots_ge0([2, -3, 1]) == 2   # (s-1)(s-2)
    assert sturm_roots_ge0([-2, 3, -1]) == 2  # -(s-1)(s-2), negative leading coeff
    assert sturm_roots_ge0([1, 0, 1]) == 0    # s^2 + 1
    assert sturm_roots_ge0([-1, 0, 1]) == 1   # s^2 - 1
    assert sturm_roots_ge0([6, 11, 6, 1]) == 0  # (s+1)(s+2)(s+3), all negative roots
    # Verify D_k^* D_k = L_{-k} - 2k and D_k D_k^* + 2k = L_{-(k+1)} + 2 + 2 B_z symbolically
    # in terms of indeterminates (s_inv, s, ra, rap, a2) representing (1/r^2, r^2, r*a, (ra)'/r, a^2)
    # test on exact rational P(s) = 1 + (5/2)s + (21/8)s^2 at s = 2, r = sqrt(2), k in {0, 1, 2}.
    P = [Fraction(1), Fraction(5, 2), Fraction(21, 8)]
    def eval_f_fp(s):
        pv = sum(P[i] * s ** i for i in range(3))
        pp = sum(i * P[i] * s ** (i - 1) for i in range(1, 3))
        ppp = 2 * P[2]
        f = s * pp / pv
        fp = ((pp + s * ppp) * pv - s * pp * pp) / (pv * pv)
        return f, fp
    for s in (Fraction(1, 3), Fraction(1), Fraction(2)):
        f, fp = eval_f_fp(s)
        a2 = f * f / s
        rap = 2 * fp
        # B_z(r) = (ra)'/r = 2 f'(s) > 0 everywhere.
        assert rap > 0
        v_perp = s - 2 - rap + 2 * f
        for k in (0, 1, 2):
            # Potential of D_k^* D_k = U_k^2 - U_k' - U_k/r where U_k = r + a - k/r
            # U_k^2 = s + (f - k)^2/s + 2f - 2k
            # -U_k' - U_k/r = -2 - rap
            pot_DkD = s + (f - k) ** 2 / s + 2 * f - 2 * k - 2 - rap
            # Potential of L_{-k} - 2k = (-k + f)^2/s + v_perp - 2k
            pot_Lm = (f - k) ** 2 / s + v_perp - 2 * k
            assert pot_DkD == pot_Lm
            # Potential of D_k D_k^* + 2k = U_k^2 + U_k' + 1/s - U_k/r + 2k
            # Note a' = rap - f/s, so U_k' = 1 + a' + k/s = 1 + rap - f/s + k/s
            # -U_k/r = -1 - f/s + k/s
            # sum U_k' + 1/s - U_k/r = rap - 2f/s + (2k+1)/s
            pot_DDk = s + (f - k) ** 2 / s + 2 * f + rap - 2 * f / s + Fraction(2 * k + 1) / s
            pot_Wk = ((k + 1 - f) ** 2) / s + s + 2 * f + 2 * fp
            assert pot_DDk == pot_Wk
            # Also check cancellation of current: sum k p_k = f = r * a.
            pv = sum(P[i] * s ** i for i in range(3))
            num_j = sum(k2 * P[k2] * s ** k2 for k2 in range(3))
            assert num_j / pv == f
    # Axial thresholds. Even case (Theorem 3.2): planar levels 0 and lambda = 20, planar essential
    # spectrum from beta^2 = 441/4, axial chain with c = 5, so the first excitation threshold c^2 = 25
    # must exceed the highest occupied level 20.
    beta_b = Fraction(21, 2)
    lam_b = Fraction(20)
    assert beta_b * beta_b == Fraction(441, 4) > lam_b
    assert axial_margin(Fraction(25), lam_b) == 5
    # Gaussian multiples (Theorem 4.4(2)): c^2 = 2 N_0 + 1 against the highest occupied planar level 2(N_0 - 1)
    for N0 in (2, 3, 5, 7):
        assert axial_margin(Fraction(2 * N0 + 1), Fraction(2 * (N0 - 1))) == 3
    print("  Sturm controls, D_k^*D_k / D_kD_k^* identities, B_z>0, j^p+rho A=0, and M-well thresholds OK")


def run_base():
    print("[Base] N=2 exact Laestadius-Csirik (2610.27294v1 Thm 3.1(i)) benchmark:")
    certify_N(2, ["1.639189"], Fraction(1, 100), S_max=16, n_sub=250, mu_try=Fraction(15, 100))
    print("BASE CASE OK.")


def run_mutants():
    killed = 0
    # Mutant 1: falsely claim s^2 - 3s + 2 has 0 nonnegative roots
    r_bad = sturm_roots_ge0([2, -3, 1])
    assert r_bad == 2, f"Mutant 1 unexpected: {r_bad}"
    print(f"Mutant 1 (false positivity of s^2-3s+2 on [0,inf): Sturm found {r_bad} roots) rejected.")
    killed += 1
    # Mutant 2: falsely claim t_0 = (2.0, 2.628612) satisfies N=3 enclosure with r=1/100
    t_bad = [iv_from_frac(Fraction(1)), iv_from_frac(Fraction(2)), iv_from_frac(Fraction("2.628612"))]
    I_bad, _ = integrate_pk(t_bad, 0, S_max=14, n_sub=200, want_pk_pj=False)
    diff1 = iv_sub(I_bad[1], iv_from_frac(Fraction(1, 3)))
    assert diff1[1] < 0, f"Mutant 2 unexpected: {diff1}"
    # stronger: on the whole ball B_2(u_bad, 1/100) one has I_1 <= e^{2r} I_1(u_bad) <= 1.0203 I_1(u_bad) < 1/3
    assert I_bad[1][1] * 10203 < D * 10000 // 3, f"Mutant 2 ball not excluded: {I_bad[1]}"
    print(f"Mutant 2 (false N=3 root near t1=2.0, t2=2.628612: I1-1/3 <= {diff1[1]/D:+.4f}) rejected.")
    killed += 1
    # Mutant 3: falsely claim P_1(s) >= 0 at s=0 when t1 = 1.5 < N - 1 = 2 (N=3)
    P1_bad, _ = build_barrier_polys([Fraction(1), Fraction(3, 2), Fraction(2)], Fraction(1, 100))
    assert P1_bad[0] < 0, f"Mutant 3 unexpected: {P1_bad[0]}"
    print(f"Mutant 3 (false P_1(0) >= 0 at t1=1.5, N=3: P_1(0)={float(P1_bad[0]):+.4f}) rejected.")
    killed += 1
    # Mutant 4: falsely claim M-well axial potential can have c^2 = lambda = 20 (fails gap!)
    m4 = axial_margin(Fraction(20), Fraction(20))
    assert not m4 > 0, "Mutant 4 unexpected"
    print(f"Mutant 4 (false c^2 = lambda = 20 gives positive continuum gap: margin {m4}) rejected.")
    killed += 1
    assert killed == 4
    assert r_bad == 0, "MUTATE: intentionally false claim failed"


def main():
    if not __debug__:
        print("Verification requires assertions. Disable Python optimization.", file=sys.stderr)
        return 2
    ap = argparse.ArgumentParser()
    ap.add_argument("--base", action="store_true")
    ap.add_argument("--mutate", action="store_true")
    args = ap.parse_args()
    if args.mutate:
        run_mutants()
        return 1
    if args.base:
        run_base()
        return 0
    run_base()
    print("\n[OddN] Exact rational strong-convexity enclosures & Sturm certificates (N=3, 5, 7):")
    certify_N(3, ["2.500703", "2.628612"], Fraction(1, 100), S_max=16, n_sub=400, mu_try=Fraction(6, 100))
    certify_N(5, ["4.476798", "8.779505", "9.890050", "7.161662"], Fraction(1, 100), S_max=18, n_sub=1000, mu_try=Fraction(18, 1000))
    certify_N(7, ["6.488053", "19.275487", "34.434418", "40.924757", "34.014302", "20.423444"], Fraction(1, 200), S_max=20, n_sub=2000, mu_try=Fraction(8, 1000))
    print()
    check_algebra_identities()
    print("\ngaussian_family: all assertions held (N_0 = 2, 3, 5, 7)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
