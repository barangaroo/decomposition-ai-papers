#!/usr/bin/env python3
"""Exact checks of the numerical inequalities used for the reference pair (Section 3 of the paper).

All arithmetic is in integers and fractions. Real functions (pi, sin, cos, exp, coth, J_0, J_1(x)/x) are
enclosed by intervals of integers at scale D = 10^20 with outward rounding and explicit truncation
remainders. Every verdict comes from an assert; the script refuses to run under python -O.

Checks (Section 3):
  B1  J_0(241/100) < 0                                  -> j_{0,1} < 2.41
  B2  J_1(x)/x > 0 on [0, 19/5] (380 midpoint cells,  |(J_1(x)/x)'| <= 1/2 proved in the text)
                                                         -> j_{1,1} > 3.80
  B3  64 (3.80^2 - 2.41^2) - 1/2 > 500 and 64 * 2.41^2 + 1 < 373
  C1  core test function at V = 70, E = -1/2, s1 = 15/64, s2 = 5/8: 0 < k s1 < pi and the
      boundary term k cos(k s1) + kappa sin(k s1) coth(kappa (s2 - s1)) < 0
  C2  (3 pi / (2 b))^2 > 70 for b = 1/4
  C3  70 b^2 / (2 (2l + 1)) <= 35/48 < 1 for every l >= 1
  R1  (512/577)^2 > 0.785;  (1 + 23/16)^6 (1 + (9/16)^2) / (9/16)^4 < 75^2;  64 * 65 < 65^2
Usage: python3 seed_bounds.py            (all checks; last line "seed_bounds: all assertions held ...")
       python3 seed_bounds.py --mutate   (each mutated input must fail its check; exit 0 if all fail)
"""
import math
import sys
from fractions import Fraction

if not __debug__:
    sys.exit("Verification requires assertions; do not run with python -O")

D = 10 ** 20


def _fdiv(a, b):
    assert b > 0
    return a // b


def _cdiv(a, b):
    assert b > 0
    return -((-a) // b)


def _isqrt_floor(n):
    assert n >= 0
    return math.isqrt(n)


def _isqrt_ceil(n):
    assert n >= 0
    r = math.isqrt(n)
    return r if r * r == n else r + 1


def iv_frac(q):
    return (_fdiv(q.numerator * D, q.denominator), _cdiv(q.numerator * D, q.denominator))


def iv_add(a, b):
    return (a[0] + b[0], a[1] + b[1])


def iv_sub(a, b):
    return (a[0] - b[1], a[1] - b[0])


def iv_mul(a, b):
    p = (a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1])
    return (_fdiv(min(p), D), _cdiv(max(p), D))


def iv_div_pos(a, b):
    assert b[0] > 0
    lo_n = _fdiv(a[0] * D, b[1]) if a[0] >= 0 else _fdiv(a[0] * D, b[0])
    hi_n = _cdiv(a[1] * D, b[0]) if a[1] >= 0 else _cdiv(a[1] * D, b[1])
    return (lo_n, hi_n)


def iv_sqrt_pos(x):
    assert x[0] >= 0
    return (_isqrt_floor(x[0] * D), _isqrt_ceil(x[1] * D))


def iv_pow_pos(x, n):
    assert x[0] >= 0 and n >= 0
    res = (D, D)
    for _ in range(n):
        res = iv_mul(res, x)
    return res


def iv_pi():
    def iv_atan_inv(m):
        m2 = m * m
        lo, hi = 0, 0
        pow_m = m
        for j in range(25):
            den = (2 * j + 1) * pow_m
            t_lo = _fdiv(D, den)
            t_hi = _cdiv(D, den)
            if j % 2 == 0:
                lo += t_lo
                hi += t_hi
            else:
                lo -= t_hi
                hi -= t_lo
            pow_m *= m2
        return (lo - 1, hi + 1)

    a1 = iv_atan_inv(5)
    a2 = iv_atan_inv(239)
    return (16 * a1[0] - 4 * a2[1], 16 * a1[1] - 4 * a2[0])


PI_IV = iv_pi()
assert 31415926535897932 * D // 10 ** 16 <= PI_IV[0] <= PI_IV[1] <= 31415926535897933 * D // 10 ** 16


def iv_sin_cos_small(x):
    """Rigorous enclosure of (sin x, cos x) for 0 <= x <= pi/2 via Taylor series."""
    assert 0 <= x[0] and x[1] <= PI_IV[0] // 2
    s_lo, s_hi = 0, 0
    c_lo, c_hi = D, D
    p_lo, p_hi = D, D
    fact = 1
    for n in range(1, 28):
        p_lo, p_hi = iv_mul((p_lo, p_hi), x)
        fact *= n
        t_lo = _fdiv(p_lo, fact)
        t_hi = _cdiv(p_hi, fact)
        if n % 2 == 1:
            if ((n - 1) // 2) % 2 == 0:
                s_lo += t_lo
                s_hi += t_hi
            else:
                s_lo -= t_hi
                s_hi -= t_lo
        else:
            if (n // 2) % 2 == 0:
                c_lo += t_lo
                c_hi += t_hi
            else:
                c_lo -= t_hi
                c_hi -= t_lo
    rem = _cdiv(iv_mul((p_lo, p_hi), x)[1], fact * 28) + 2
    return ((max(0, s_lo - rem), s_hi + rem), (max(0, c_lo - rem), c_hi + rem))


def iv_sin_cos_0_pi(x):
    """Rigorous enclosure of (sin x, cos x) for 0 <= x <= pi."""
    assert 0 <= x[0] and x[1] <= PI_IV[1]
    if x[1] <= PI_IV[0] // 2:
        return iv_sin_cos_small(x)
    assert x[0] >= PI_IV[1] // 2
    u = iv_sub(PI_IV, x)
    su, cu = iv_sin_cos_small(u)
    return (su, (-cu[1], -cu[0]))


def iv_exp_pos(x):
    """Rigorous enclosure of exp(x) for 0 <= x <= 1 via Taylor series."""
    assert 0 <= x[0] and x[1] <= D
    lo, hi = D, D
    p_lo, p_hi = D, D
    fact = 1
    for n in range(1, 26):
        p_lo, p_hi = iv_mul((p_lo, p_hi), x)
        fact *= n
        lo += _fdiv(p_lo, fact)
        hi += _cdiv(p_hi, fact)
    # Remainder for 0 <= x <= 1: x^26 / 26! * 2 <= 2 / 26! < 1
    rem = _cdiv(2 * iv_mul((p_lo, p_hi), x)[1], fact * 26) + 2
    return (lo, hi + rem)


def iv_coth_pos(x):
    """Rigorous enclosure of coth(x) = (e^x + e^{-x}) / (e^x - e^{-x}) for 0 < x <= 1."""
    assert 0 < x[0] and x[1] <= D
    ex = iv_exp_pos(x)
    emx = iv_div_pos((D, D), ex)
    num = iv_add(ex, emx)
    den = iv_sub(ex, emx)
    assert den[0] > 0
    return iv_div_pos(num, den)


def iv_bessel_J0(x):
    """Rigorous enclosure of J_0(x) = sum_{n>=0} (-1)^n (x/2)^{2n} / (n!)^2 for 0 <= x <= 4."""
    assert 0 <= x[0] and x[1] <= 4 * D
    y = iv_div_pos(iv_mul(x, x), (4 * D, 4 * D))
    lo, hi = D, D
    p_lo, p_hi = D, D
    fact = 1
    N = 18
    for n in range(1, N):
        p_lo, p_hi = iv_mul((p_lo, p_hi), y)
        fact *= n
        den = fact * fact
        t_lo = _fdiv(p_lo, den)
        t_hi = _cdiv(p_hi, den)
        if n % 2 == 0:
            lo += t_lo
            hi += t_hi
        else:
            lo -= t_hi
            hi -= t_lo
    # Alternating series with |t_{n+1}/t_n| = y/(n+1)^2 <= 4/324 < 1 for n >= N:
    next_p = iv_mul((p_lo, p_hi), y)
    rem = _cdiv(next_p[1], (fact * N) ** 2) + 2
    return (lo - rem, hi + rem)


def iv_bessel_J1_over_x(x):
    """Rigorous enclosure of J_1(x)/x = (1/2) * sum_{n>=0} (-1)^n (x/2)^{2n} / (n! (n+1)!)
    for 0 <= x <= 4."""
    assert 0 <= x[0] and x[1] <= 4 * D
    y = iv_div_pos(iv_mul(x, x), (4 * D, 4 * D))
    lo, hi = D // 2, (D + 1) // 2
    p_lo, p_hi = D, D
    fact = 1
    N = 18
    for n in range(1, N):
        p_lo, p_hi = iv_mul((p_lo, p_hi), y)
        fact *= n
        den = 2 * fact * fact * (n + 1)
        t_lo = _fdiv(p_lo, den)
        t_hi = _cdiv(p_hi, den)
        if n % 2 == 0:
            lo += t_lo
            hi += t_hi
        else:
            lo -= t_hi
            hi -= t_lo
    next_p = iv_mul((p_lo, p_hi), y)
    rem = _cdiv(next_p[1], 2 * (fact * N) ** 2 * (N + 1)) + 2
    return (lo - rem, hi + rem)


def core_boundary_jump(Vc_q, E_q, a_q, b0_q):
    """Exact interval enclosure of k*cos(k*a) + kappa*sin(k*a)*coth(kappa*(b0 - a))
    for u(s) = sin(k*s) on [0, a], sin(k*a)*sinh(kappa*(b0-s))/sinh(kappa*(b0-a)) on [a, b0].
    Since -u'' - (Vc*1_{[0,a]} + E) u = 0 on (0,a) and on (a,b0) with u(0)=u(b0)=0 and sin(k*a) > 0,
    a negative value strictly certifies lambda_0(h_{out,0}^D) < E!"""
    assert Vc_q + E_q > 0 and -E_q > 0 and 0 < a_q < b0_q
    k_iv = iv_sqrt_pos(iv_frac(Vc_q + E_q))
    kap_iv = iv_sqrt_pos(iv_frac(-E_q))
    ka = iv_mul(k_iv, iv_frac(a_q))
    kap_d = iv_mul(kap_iv, iv_frac(b0_q - a_q))
    assert 0 < ka[0] and ka[1] < PI_IV[0]
    assert 0 < kap_d[0] and kap_d[1] <= D
    sk, ck = iv_sin_cos_0_pi(ka)
    assert sk[0] > 0
    coth_iv = iv_coth_pos(kap_d)
    term1 = iv_mul(k_iv, ck)
    term2 = iv_mul(iv_mul(kap_iv, sk), coth_iv)
    return iv_add(term1, term2)




def j0_negative_at(xq):
    return iv_bessel_J0(iv_frac(xq))[1] < 0


def j1_over_x_positive_cells(xmax, ncells):
    """Return the smallest certified lower bound of J_1(x)/x over [0, xmax] using ncells midpoint cells
    and Lipschitz constant 1 (the text proves 1/2). Returns None if some cell is not certified."""
    worst = None
    h = Fraction(xmax) / ncells
    done = 0
    for k in range(ncells):
        done += 1
        xm = h * k + h / 2
        val = iv_bessel_J1_over_x(iv_frac(xm))
        lo = val[0] - iv_frac(h / 2)[1]
        if lo <= 0:
            return None
        worst = lo if worst is None or lo < worst else worst
    assert done == ncells and h * done == Fraction(xmax), "B2: coarse cover incomplete"
    return worst


def core_term(V, E, s1, s2):
    return core_boundary_jump(V, E, s1, s2)


def run(params):
    out = []
    # B1
    assert j0_negative_at(params["x_j0"]), "B1: J_0 not negative"
    out.append("B1 J_0(%s) < 0" % params["x_j0"])
    # B2: coarse cells on [0, 18/5] (step 1/50), fine cells on [18/5, 19/5] (step 1/1000)
    coarse_end, n_coarse = Fraction(18, 5), 180
    lo1 = j1_over_x_positive_cells(coarse_end, n_coarse)
    assert lo1 is not None, "B2: J_1(x)/x not certified on [0, 3.6]"
    assert coarse_end == Fraction(18, 5) and n_coarse == 180, "B2: coarse cells must cover [0, 18/5]"
    worst = None
    h = Fraction(1, 1000)
    fine = 0
    for k in range(200):
        fine += 1
        xm = coarse_end + h * k + h / 2
        val = iv_bessel_J1_over_x(iv_frac(xm))
        lo = val[0] - iv_frac(h / 2)[1]
        assert lo > 0, "B2: J_1(x)/x not certified near %s" % xm
        worst = lo if worst is None or lo < worst else worst
    xend = coarse_end + h * fine
    assert fine == 200 and xend == params["x_j1"], "B2: cells do not reach %s" % params["x_j1"]
    out.append("B2 J_1(x)/x > 0 on [0, %s] (%d cells)" % (xend, 180 + fine))
    # B3
    gap = 64 * (Fraction(380, 100) ** 2 - params["x_j0"] ** 2) - Fraction(1, 2)
    assert gap > 500, "B3: gap"
    assert 64 * params["x_j0"] ** 2 + 1 < 373, "B3: V_1 bound"
    out.append("B3 gap %s > 500" % float(gap))
    # C1
    jump = core_term(params["V_core"], Fraction(-1, 2), Fraction(15, 64), Fraction(5, 8))
    assert jump[1] < 0, "C1: boundary term not negative"
    out.append("C1 boundary term <= %.4f < 0" % (jump[1] / D))
    # C2
    b = params["b"]
    e = iv_mul(iv_frac(Fraction(3, 2) / b), PI_IV)
    assert iv_mul(e, e)[0] > params["V_core"] * D, "C2"
    out.append("C2 (3 pi/(2b))^2 > %s" % params["V_core"])
    # C3
    for l in range(1, 50):
        assert params["V_core"] * b ** 2 / (2 * (2 * l + 1)) < 1, "C3: l = %d" % l
    assert params["V_core"] * b ** 2 / 6 == Fraction(35, 48)
    out.append("C3 trace bound 35/48 < 1")
    # R1
    assert Fraction(512, 577) ** 2 > Fraction(785, 1000), "R1a"
    assert (1 + Fraction(23, 16)) ** 6 * (1 + Fraction(9, 16) ** 2) / Fraction(9, 16) ** 4 < 75 ** 2, "R1b"
    assert 64 * 65 < 65 ** 2, "R1c"
    out.append("R1 rational margins")
    return out


BASE = {"x_j0": Fraction(241, 100), "x_j1": Fraction(19, 5), "V_core": 70, "b": Fraction(1, 4)}
MUTANTS = [
    ("J_0(2.30) < 0 (false: j_{0,1} = 2.4048...)", {"x_j0": Fraction(23, 10)}, "B1"),
    ("V_core = 20 (core well too shallow)", {"V_core": 20}, "C1"),
    ("V_core = 100 (breaks the l >= 1 trace bound C3)", {"V_core": 100}, "C"),
    ("b = 1/2 (core radius too large for the trace bound C3)", {"b": Fraction(1, 2)}, "C"),
]


def main():
    if len(sys.argv) > 1 and sys.argv[1] == "--mutate":
        for name, change, tag in MUTANTS:
            p = dict(BASE)
            p.update(change)
            try:
                run(p)
            except (AssertionError, ValueError) as exc:
                msg = str(exc)
                assert msg.startswith(tag) or tag == "C" and msg.startswith("C"), (name, msg)
                print("rejected: %s -> %s" % (name, msg))
                continue
            raise AssertionError("mutant passed: " + name)
        print("seed_bounds --mutate: %d mutated inputs rejected" % len(MUTANTS))
        return 0
    lines = run(BASE)
    for l in lines:
        print(l)
    print("seed_bounds: all assertions held (%d checks)" % len(lines))
    return 0


if __name__ == "__main__":
    sys.exit(main())
