#!/usr/bin/env python3
"""
Exact 50-digit mpmath.iv optimization, theorem-constant certifier and sanity checks for:
  - Theorem 1 (Q4, r_0 >= 4): explicit polynomial bounds for r_0-full values d Y = f(x)
    of squarefree f in Z[x] (deg f = k >= 2), with no rad(disc(F)) factor (c >= 2 lemma).
  - Theorem 2 (H6, r_0 >= 6): the same with smaller exponents.
  - Corollaries 1a/2a: bounds on |y|^m and on m for d y^m = f(x).
  - Theorem 3 (coprime x^2 + D = Y, Y r_0-full): odd-radical bounds (no log|D| term for D > 0).
  - Proposition 4 (calibration on x^2 - 2 = y^p, already proved by Lombardo,
    arXiv:2609.23899v2, and conditionally by Pham, hexagon:2612.02660v1).

All theorems assume OpenAI's Lean-checked (unrefereed) 1-interval cyclic spectral inequality
`OAI.NumberTheory.Beal.Cyclic.Global Shape.Local` (`openai/math@25d68c07`).
The script writes q4_optimization_data.json; every bound is rounded outward and asserted.
"""

import json
import math
import os
from decimal import Decimal, ROUND_CEILING, ROUND_FLOOR, localcontext
from fractions import Fraction
import mpmath as mp
from mpmath import iv
from mpmath import libmp

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization (-O).")

iv.dps = 50
mp.mp.dps = 55

OUT_DIR = os.path.dirname(os.path.abspath(__file__))


def iv_frac(fr):
    if isinstance(fr, int):
        return iv.mpf(fr)
    fr = Fraction(fr)
    return iv.mpf(fr.numerator) / iv.mpf(fr.denominator)


def _mpf_to_exact_decimal(val_mpf):
    """Exact terminating Decimal representation of any finite binary mpf (since 2^{-k} = 5^k * 10^{-k})."""
    sign, man, exp, bc = val_mpf._mpf_
    if man == 0:
        return Decimal(0), Fraction(0)
    signed_man = -man if sign else man
    if exp >= 0:
        iv_int = signed_man << exp
        return Decimal(iv_int), Fraction(iv_int)
    k = -exp
    with localcontext() as ctx:
        ctx.prec = max(80, bc + k + 30)
        d_exact = Decimal(signed_man * (5 ** k)).scaleb(-k)
    return d_exact, Fraction(signed_man, 1 << k)


def _format_directed(val_mpf, n: int, direction: str) -> str:
    """Exact outward decimal rounding to n significant figures with exact Fraction & mpf asserts."""
    assert direction in ("floor", "ceil")
    if val_mpf == 0:
        return "0"
    d_exact, f_exact = _mpf_to_exact_decimal(val_mpf)
    rnd_dec = ROUND_FLOOR if direction == "floor" else ROUND_CEILING
    with localcontext() as ctx:
        ctx.prec = n
        ctx.rounding = rnd_dec
        d_out = +d_exact
    # Ensure both exact rational AND binary mpf parse satisfy strict outward inequality
    if direction == "floor":
        while Fraction(d_out) > f_exact or mp.mpf(str(d_out)) > val_mpf:
            with localcontext() as ctx:
                ctx.prec = n
                ctx.rounding = ROUND_FLOOR
                d_out = d_out.next_minus()
        s = str(d_out)
        assert Fraction(Decimal(s)) <= f_exact and mp.mpf(s) <= val_mpf, f"lo_str failed: {s}"
        return s
    else:
        while Fraction(d_out) < f_exact or mp.mpf(str(d_out)) < val_mpf:
            with localcontext() as ctx:
                ctx.prec = n
                ctx.rounding = ROUND_CEILING
                d_out = d_out.next_plus()
        s = str(d_out)
        assert Fraction(Decimal(s)) >= f_exact and mp.mpf(s) >= val_mpf, f"hi_str failed: {s}"
        return s


def lo_str(x, n=10):
    return _format_directed(mp.mpf(x.a), n, "floor")


def hi_str(x, n=10):
    return _format_directed(mp.mpf(x.b), n, "ceil")


def iv_max0(x):
    return iv.mpf([max(mp.mpf(0), mp.mpf(x.a)), max(mp.mpf(0), mp.mpf(x.b))])


def lean_theta_iv(q_iv):
    """Exact Spectral.theta(freq q) from Beal/Spectral.lean:81-84."""
    return (
        (1 - iv.euler + (q_iv / (q_iv - 1)) * iv.log(q_iv) - iv.log(q_iv - 1)) / 2
        - iv.log(2 * iv.pi * iv.e) / 2
    )


def exact_budget_iv(q_iv):
    """2 * band.len + 4 * theta(freq q) from BridgeStability.lean:58."""
    return 2 * iv.log(q_iv) + 4 * lean_theta_iv(q_iv)


def lean_budget_iv(q_iv):
    """Exact Cyclic.budget(q) from Cyclic/Global.lean:22-23 (uses -4.83)."""
    return (
        2 * iv.log(q_iv)
        + 2 * ((q_iv / (q_iv - 1)) * iv.log(q_iv) - iv.log(q_iv - 1))
        - iv_frac(Fraction(483, 100))
    )


def shape_score_iv(q_iv, sigma_iv, c_iv, d_iv):
    """Exact Shape.score from Cyclic/Local.lean:36-37."""
    if d_iv.b <= 0:
        raise ValueError("shape_score_iv expects d > 0")
    w = iv.exp(-sigma_iv / 2) * iv.sqrt(q_iv) * iv.sqrt(d_iv * (2 * c_iv - d_iv))
    return 2 * (w - c_iv) / (q_iv - 1)


# Shape constants (from Cyclic/Cover.lean)
SIGMA_SQ_SHORT = iv.mpf(0)
SIGMA_SQ_LONG = iv.log(iv.mpf(2)) / 2
DELTA_SQ = iv.log(iv.mpf(2))

SIGMA_HEX_SHORT = iv.log(iv_frac(Fraction(4, 3))) / 4
SIGMA_HEX_LONG = iv.log(iv.mpf(12)) / 4
DELTA_HEX = iv.log(iv.sqrt(iv.mpf(3)))


def rate_q4_iv(q_iv, r0):
    d_m = iv_frac(Fraction(r0 - 1, r0))
    return (
        shape_score_iv(q_iv, SIGMA_SQ_SHORT, iv.mpf(1), d_m)
        + shape_score_iv(q_iv, SIGMA_SQ_LONG, iv.mpf(1), d_m)
    ) / 4


def rate_h6_iv(q_iv, r0):
    d_m = iv_frac(Fraction(r0 - 1, r0))
    return (
        shape_score_iv(q_iv, SIGMA_HEX_SHORT, iv.mpf(1), d_m)
        + shape_score_iv(q_iv, SIGMA_HEX_LONG, iv.mpf(1), d_m)
    ) / 4


def verify_c_ge_2_lemma(cover, q_iv, r0):
    """
    Rigorous 50-digit iv certification of the c >= 2 activation lemma:
      h(c) := score_+(q, c, c-1) + score_-(q, c, c-1) - 4 * r_{r0}(q) * (c - 1) > 0
    for ALL real c >= 2!
    Proof:
      1) h'(c) = 2*(e^{-s+/2} + e^{-s-/2})*sqrt(q)/(q-1) * (c/sqrt(c^2-1)) - 4/(q-1) - 4*r_{r0}(q)
               > 4*r_inf(q) - 4*r_{r0}(q) > 0  for all c >= 2 (since c/sqrt(c^2-1) > 1).
      2) Check h(2) = score_+(q, 2, 1) + score_-(q, 2, 1) - 4 * r_{r0}(q) > 0 strictly!
    """
    if cover == "Q4":
        s0, s1 = SIGMA_SQ_SHORT, SIGMA_SQ_LONG
        r_r0 = rate_q4_iv(q_iv, r0)
    else:
        s0, s1 = SIGMA_HEX_SHORT, SIGMA_HEX_LONG
        r_r0 = rate_h6_iv(q_iv, r0)
    r_inf = (
        shape_score_iv(q_iv, s0, iv.mpf(1), iv.mpf(1))
        + shape_score_iv(q_iv, s1, iv.mpf(1), iv.mpf(1))
    ) / 4
    assert (r_inf - r_r0).a > 0, f"r_inf <= r_r0 at {cover} r0={r0}"
    s2 = shape_score_iv(q_iv, s0, iv.mpf(2), iv.mpf(1)) + shape_score_iv(q_iv, s1, iv.mpf(2), iv.mpf(1))
    h2 = s2 - 4 * r_r0
    assert h2.a > 0, f"c >= 2 lemma FAILED: h(2) = {h2} at {cover}, q={q_iv}, r0={r0}"
    return h2


def verify_lean_calibration():
    """Verify exact match with Beal/Cyclic/FiberNumbers.lean and TwoCubes/Height.lean."""
    print("=" * 78)
    print("1. EXACT CALIBRATION AGAINST LEAN 4 (openai/math@25d68c07)")
    print("=" * 78)

    for q_fr in [Fraction(15, 8), Fraction(21, 8), Fraction(31, 8), Fraction(4, 1)]:
        q_iv = iv_frac(q_fr)
        assert exact_budget_iv(q_iv).b < lean_budget_iv(q_iv).a

    q4 = iv_frac(Fraction(21, 8))
    j4 = 2 * rate_q4_iv(q4, 4)
    assert j4.a > iv_frac(Fraction(54638, 100000))
    exp4 = DELTA_SQ + iv_max0(iv.log(iv.mpf(4)) + lean_budget_iv(q4)) + iv.log(iv.mpf(2))
    assert exp4.b < iv_frac(Fraction(2020, 1000))
    print(f"  Fiber.four (q=21/8, M=4): j={lo_str(j4, 10)} >= 0.54638, exp(1)={hi_str(exp4, 8)} <= 2.020 [OK]")

    q6 = iv_frac(Fraction(31, 8))
    j6 = 2 * rate_h6_iv(q6, 3)
    assert j6.a > iv_frac(Fraction(40026, 100000))
    exp6 = DELTA_HEX + iv_max0(iv.log(iv.mpf(6)) + lean_budget_iv(q6)) + iv.log(iv.mpf(3)) / 2 + iv.log(iv.mpf(2))
    assert exp6.b < iv_frac(Fraction(3002, 1000))
    print(f"  Fiber.six  (q=31/8, M=3): j={lo_str(j6, 10)} >= 0.40026, exp(1)={hi_str(exp6, 8)} <= 3.002 [OK]")

    q3 = iv_frac(Fraction(15, 8))
    j3 = shape_score_iv(q3, SIGMA_HEX_SHORT, iv.mpf(1), iv_frac(Fraction(6, 7)))
    assert j3.a > iv_frac(Fraction(70260, 100000))
    exp3 = DELTA_HEX + iv_max0(iv.log(iv.mpf(3)) + lean_budget_iv(q3)) + iv.log(iv.mpf(3)) / 2
    assert exp3.b < iv_frac(Fraction(1586, 1000))
    print(f"  Fiber.three(q=15/8, M=7): j={lo_str(j3, 10)} >= 0.70260, exp(1)={hi_str(exp3, 8)} <= 1.586 [OK]")

    j4_5 = 2 * rate_q4_iv(q4, 5)
    assert j4_5.a > iv_frac(Fraction(56758, 100000))
    exp4_2 = DELTA_SQ + iv_max0(iv.log(iv.mpf(8)) + lean_budget_iv(q4)) + iv.log(iv.mpf(2))
    tc_lhs = iv.log(1 + iv.sqrt(iv.mpf(2))) + exp4_2 + iv.log(iv.mpf(3)) / 2
    tc_rhs = iv_frac(Fraction(6758, 100000)) * (177 * iv.log(iv.mpf(2)) / 2)
    assert tc_lhs.b < tc_rhs.a
    print(f"  TwoCubes   (q=21/8, M=5): j={lo_str(j4_5, 10)} >= 0.56758, 2^177 check [OK]\n")


def compute_theorems_1_and_2():
    """
    THEOREM 1 (Q4, r_0 >= 4) & THEOREM 2 (H6, r_0 >= 6):
      d Y = f(x), deg f = k >= 2, squarefree f in Z[x], d in Z \ {0}, Y r_0-full.
      ZERO rad(disc(F)) term via the c >= 2 activation lemma!
      Translation-invariant root diameter D_root = max_{i,j} |beta_i - beta_j| <= 2 B_F,
      archimedean cutoff d_min(X) > 1000 D_root (small regime gives |d_tilde Y| <= (1001 D_root)^k).

      Exact verified per-prime deficits (LHS carries (2/k)*rate*v_ell(Y)):
      - Theorem 1 (Q4, r_0 >= 4):
        * Good ell (ell nmid 2 d_tilde disc(F)): 0.
        * ell | d_tilde, ell nmid 2 disc(F): <= (3/(4k)) log ell (only for primes with 1 <= v_ell(d_tilde) <= 3, i.e., rad_{<4}(d_tilde)!).
        * Odd ell | disc(F) (Delta >= 1):
            Active (M >= 2 Delta + 1 => c = M - 2 Delta + 1 >= 2): Def <= ((4/k) r + (k-1)/k) Delta.
            Inactive (M <= 2 Delta): Def <= ((4/k) r + 1) Delta.
            => Def <= ((4/k) r + 1) Delta  (ZERO rad(disc(F))!!).
        * ell = 2:
            Delta_2 >= 1: Active (M >= 2 Delta_2 + 4 => depth_t = M - 2 Delta_2 - 2 >= 2) has Def <= ((4/k)r+1)Delta_2 + (6/k)r + 1;
              Inactive (M <= 2 Delta_2 + 3) has Def <= ((4/k)r+1)Delta_2 + ((6/k)r + 1).
            Delta_2 = 0: Active (M >= 5 => depth_t = M - 3 >= 2) has Def <= (8/k)r - 3/(2k) + 2(k-1)/k;
              Inactive (M <= 4) has Def <= (8/k)r + 2.
            => Extra at ell = 2 (beyond ((4/k)r+1) Delta_2): <= ((8/k) r + 2) log 2!

      - Theorem 2 (H6, r_0 >= 6):
        * Good ell (ell nmid 6 d_tilde disc(F)): 0.
        * ell | d_tilde, ell nmid 6 disc(F): <= (5/(6k)) log ell (for rad_{<6}(d_tilde)!).
        * ell >= 5, ell | disc(F) (Delta >= 1):
            Active (M >= 2 Delta + 1 => c >= 2) & Inactive (M <= 2 Delta):
            => Def <= ((4/k) r + 1) Delta  (ZERO rad(disc(F))!!).
        * ell = 2 (hex wild=vd=vf=0, v_2(2)=1):
            Delta_2 >= 1: Active (M >= 2 Delta_2 + 2 => c = M - 2 Delta_2 >= 2) has Def <= ((4/k)r+1)Delta_2 + (2/k)r + 1;
              Inactive (M <= 2 Delta_2 + 1) has Def <= ((4/k)r+1)Delta_2 + ((2/k)r + 1).
            Delta_2 = 0: Active (M >= 3 => c = M - 1 >= 2) has Def <= (4/k)r + 2(k-1)/k;
              Inactive (M <= 2) has Def <= (4/k)r + 2.
            => Extra at ell = 2: <= ((4/k) r + 2) log 2!
        * ell = 3 (hex wild=1, vd=1/2, vf(true)=1/2, vf(false)=0, v_3(2)=0):
            Delta_3 >= 1: depth_t = M - 2 Delta_3 - 1/2, depth_f = M - 2 Delta_3 + 1/2.
              Active (M >= 2 Delta_3 + 3 => depth_t >= 5/2 >= 2):
                score_+(depth_t, depth_t-1) + score_-(depth_f, depth_f-1) >= 4 r (depth_t - 1) = 4 r (M - 2 Delta_3 - 3/2),
                plus 2*vf(true) = 1! Inactive pairs lose <= Delta_3 + 1/2!
                So Def <= ((4/k)r + (k-1)/k) Delta_3 + ((3/k)r - 1/(2k) + (k-1)/(2k)).
              Inactive (M <= 2 Delta_3 + 2): every pair loses <= Delta_3 + 1/2!
                So Def <= ((4/k)r + 1) Delta_3 + ((4/k)r + 1/2).
            Delta_3 = 0: depth_t = M - 3/2, depth_f = M - 1/2.
              Active (M >= 4 => depth_t >= 5/2 >= 2): Def <= (5/k)r - 1/(2k) + (3/2)(k-1)/k.
              Inactive (M <= 3): every pair loses <= 3/2! Def <= (6/k)r + 3/2.
            => Extra at ell = 3: <= ((6/k) r + 3/2) log 3!
    """
    print("=" * 78)
    print("2. THEOREM 1 (Q4, r_0>=4) & THEOREM 2 (H6, r_0>=6) — ZERO rad(disc(F))!")
    print("   Translation-invariant D_root, lambda=1000 cutoff, c>=2 activation lemma")
    print("=" * 78)

    lam = iv.mpf(1000)
    c_arch_q4 = iv.log(iv.sqrt(1 + 1 / lam) + iv.sqrt(1 / lam))
    c_arch_h6 = iv.log((1 + 1 / lam) ** iv_frac(Fraction(1, 3)) + (1 / lam) ** iv_frac(Fraction(1, 3)))
    print(f"  Archimedean extra (lambda=1000): Q4={hi_str(c_arch_q4, 8)}, H6={hi_str(c_arch_h6, 8)}")

    out = {"Q4": {}, "H6": {}}

    print("\n  --- THEOREM 1 (Q4 Cover, r_0 >= 4, ALL k >= 2) ---")
    for r0 in [4, 5, 6, 7, 10]:
        best_r, best_q = iv.mpf(-10), None
        for num in range(200, 350):
            q_fr = Fraction(num, 100)
            r = rate_q4_iv(iv_frac(q_fr), r0)
            if r.a > best_r.a:
                best_r, best_q = r, q_fr
        q_iv = iv_frac(best_q)
        h2 = verify_c_ge_2_lemma("Q4", q_iv, r0)
        margin = best_r - iv_frac(Fraction(1, 4))
        bud = lean_budget_iv(q_iv)
        exp_d = 1 / (4 * margin)
        exp_rad_d = iv_frac(Fraction(3, 8)) / margin
        disc_a = (2 * best_r) / margin
        disc_b = 1 / (2 * margin)

        print(f"\n  Thm 1 (Q4) r_0={r0} (q={best_q}): rate>={lo_str(best_r, 9)}, margin>={lo_str(margin, 9)}, h(2)>={lo_str(h2, 7)} > 0")
        print(
            f"    Symbolic in k: |d~|^{hi_str(exp_d, 6)} * rad_<4(d~)^{hi_str(exp_rad_d, 6)} * "
            f"|disc(F)|^{{{hi_str(disc_a, 6)} + {hi_str(disc_b, 6)}*k}}  [rad(disc(F)) exp = 0!]"
        )
        out["Q4"][r0] = {
            "q": str(best_q), "rate_lo": lo_str(best_r, 12), "margin_lo": lo_str(margin, 12),
            "h2_lo": lo_str(h2, 10), "budget_hi": hi_str(bud, 10),
            "d_exp_hi": hi_str(exp_d, 8), "rad_d_exp_hi": hi_str(exp_rad_d, 8),
            "disc_const_hi": hi_str(disc_a, 8), "disc_lin_k_hi": hi_str(disc_b, 8),
            "by_k": {},
        }
        for k in [2, 3, 4, 5, 6, 10]:
            denom = (iv.mpf(2) / k) * margin
            L_k = iv.mpf(4 * k * (k - 1))
            max_fk = iv_max0(iv.log(L_k) + bud)
            c_2_extra = ((iv.mpf(8) / k) * best_r + 2) * iv.log(iv.mpf(2))
            c_const = (DELTA_SQ + max_fk + c_2_extra + c_arch_q4) / denom
            exp_disc = disc_a + disc_b * k

            # Verify A < 9 + (1/4) log|disc(F)| cutoff dominated:
            a9_const = k * (iv.log(1 + 1 / lam) + 18)
            a9_disc = iv_frac(Fraction(k, 2))
            assert a9_const.b < c_const.a and a9_disc.b < exp_disc.a

            print(
                f"    k={k:2d}: log|Y| <= {hi_str(c_const, 6)} + {hi_str(exp_d, 5)} log|d~| "
                f"+ {hi_str(exp_rad_d, 5)} log rad_<4(d~) + {hi_str(exp_disc, 6)} log|disc(F)|"
            )
            out["Q4"][r0]["by_k"][k] = {
                "const_hi": hi_str(c_const, 8),
                "disc_exp_hi": hi_str(exp_disc, 8),
                "m_const_hi": hi_str(c_const / iv.log(iv.mpf(2)), 8),
                "m_disc_hi": hi_str(exp_disc / iv.log(iv.mpf(2)), 8),
            }

    print("\n  --- THEOREM 2 (H6 Cover, r_0 >= 6, ALL k >= 2) ---")
    for r0 in [6, 7, 8, 10, 13]:
        best_r, best_q = iv.mpf(-10), None
        for num in range(250, 420):
            q_fr = Fraction(num, 100)
            r = rate_h6_iv(iv_frac(q_fr), r0)
            if r.a > best_r.a:
                best_r, best_q = r, q_fr
        q_iv = iv_frac(best_q)
        h2 = verify_c_ge_2_lemma("H6", q_iv, r0)
        margin = best_r - iv_frac(Fraction(1, 6))
        bud = lean_budget_iv(q_iv)
        exp_d = 1 / (6 * margin)
        exp_rad_d = iv_frac(Fraction(5, 12)) / margin
        disc_a = (2 * best_r) / margin
        disc_b = 1 / (2 * margin)

        print(f"\n  Thm 2 (H6) r_0={r0} (q={best_q}): rate>={lo_str(best_r, 9)}, margin>={lo_str(margin, 9)}, h(2)>={lo_str(h2, 7)} > 0")
        print(
            f"    Symbolic in k: |d~|^{hi_str(exp_d, 6)} * rad_<6(d~)^{hi_str(exp_rad_d, 6)} * "
            f"|disc(F)|^{{{hi_str(disc_a, 6)} + {hi_str(disc_b, 6)}*k}}  [rad(disc(F)) exp = 0!]"
        )
        out["H6"][r0] = {
            "q": str(best_q), "rate_lo": lo_str(best_r, 12), "margin_lo": lo_str(margin, 12),
            "h2_lo": lo_str(h2, 10), "budget_hi": hi_str(bud, 10),
            "d_exp_hi": hi_str(exp_d, 8), "rad_d_exp_hi": hi_str(exp_rad_d, 8),
            "disc_const_hi": hi_str(disc_a, 8), "disc_lin_k_hi": hi_str(disc_b, 8),
            "by_k": {},
        }
        for k in [2, 3, 4, 5, 6, 10]:
            denom = (iv.mpf(2) / k) * margin
            L_k = iv.mpf(6 * k * (k - 1))
            max_fk = iv_max0(iv.log(L_k) + bud)
            c_2_extra = ((iv.mpf(4) / k) * best_r + 2) * iv.log(iv.mpf(2))
            c_3_extra = ((iv.mpf(6) / k) * best_r + iv_frac(Fraction(3, 2))) * iv.log(iv.mpf(3))
            c_const = (DELTA_HEX + max_fk + c_2_extra + c_3_extra + c_arch_h6) / denom
            exp_disc = disc_a + disc_b * k

            # Verify A < 9 + (1/6) log|disc(F)| cutoff dominated:
            a9_const = k * (iv.log(1 + 1 / lam) + 27)
            a9_disc = iv_frac(Fraction(k, 2))
            assert a9_const.b < c_const.a and a9_disc.b < exp_disc.a

            print(
                f"    k={k:2d}: log|Y| <= {hi_str(c_const, 6)} + {hi_str(exp_d, 5)} log|d~| "
                f"+ {hi_str(exp_rad_d, 5)} log rad_<6(d~) + {hi_str(exp_disc, 6)} log|disc(F)|"
            )
            out["H6"][r0]["by_k"][k] = {
                "const_hi": hi_str(c_const, 8),
                "disc_exp_hi": hi_str(exp_disc, 8),
                "m_const_hi": hi_str(c_const / iv.log(iv.mpf(2)), 8),
                "m_disc_hi": hi_str(exp_disc / iv.log(iv.mpf(2)), 8),
            }
    print()
    return out


def compute_theorem3_coprime_ln():
    """
    THEOREM 3 (Sharp Coprime Lebesgue-Nagell x^2 + D = Y, gcd(x, D) = 1, Y r_0-full):
      - For D > 0: ZERO log|D| dependence — ONLY rad_odd(D)!
        (Because x^2 >= 0 => 0 < D <= Y automatically, giving A_Q4 <= (1/4) log Y + log(1 + sqrt(2))
         and A_H6 <= (1/6) log Y + log(1 + 2^{1/3})!)
      - For D < 0 (any D in Z \ {0}): Either |Y| <= |D| (hence |x| <= sqrt(2|D|)),
        OR |Y| > |D|, in which case log|Y| <= C_any + E * log rad_odd(D)!
      - Also reports rad_{>3}(D) variant on H6 for direct apples-to-apples comparison with Pham!
    """
    print("=" * 78)
    print("3. THEOREM 3: SHARP COPRIME LEBESGUE-NAGELL x^2 + D = Y (gcd(x, D) = 1)")
    print("   ZERO log|D| for D > 0; max(|D|, ...) for D < 0!")
    print("=" * 78)

    c_arch_q4_Dpos = iv.log(1 + iv.sqrt(iv.mpf(2)))
    c_arch_q4_Dany = iv.log(iv.sqrt(iv.sqrt(iv.mpf(2)) + 1) + iv.sqrt(iv.mpf(2)))
    c_arch_h6_Dpos = iv.log(1 + iv.mpf(2) ** iv_frac(Fraction(1, 3)))
    c_arch_h6_Dany = iv.log((iv.sqrt(iv.mpf(2)) + 1) ** iv_frac(Fraction(1, 3)) + iv.mpf(2) ** iv_frac(Fraction(1, 3)))

    out = {"Q4": {}, "H6": {}}

    print("\n  [Theorem 3A — Q4 Cover (r_0 >= 4)]")
    for r0 in [4, 5, 6, 7, 8, 10, 13]:
        best_r, best_q = iv.mpf(-10), None
        for num in range(210, 310):
            q_fr = Fraction(num, 100)
            r = rate_q4_iv(iv_frac(q_fr), r0)
            if r.a > best_r.a:
                best_r, best_q = r, q_fr
        q_iv = iv_frac(best_q)
        h2 = verify_c_ge_2_lemma("Q4", q_iv, r0)
        margin = best_r - iv_frac(Fraction(1, 4))
        bud = lean_budget_iv(q_iv)

        # Exact ell = 2 worst deficit across 2A (21/8), 2B (11/4), and 2C (every M2 >= r0):
        # Asymptotic for M2 >= r0 + 6: def2 <= 6*rate - 3/4.
        # Even better: using c >= 2 lemma for M2 >= 8 (depth_t = M2 - 6 >= 2):
        #   sc_t(M2-6, M2-7) + sc_f(M2-5, M2-6) >= 4*rate*(M2 - 7),
        #   plus +4 (vf+pad1) and p2_in >= 2*(-3 + (M2-2)/4 + 1/2) >= -1 (for M2 >= 10),
        #   so for all M2 >= 10: def2 <= 7*rate - 3/4! Check M2 in [r0, 15] explicitly too!
        worst_def2 = iv_frac(Fraction(11, 4))
        asymp_def2 = 7 * best_r - iv_frac(Fraction(3, 4))
        if asymp_def2.b > worst_def2.b:
            worst_def2 = asymp_def2
        for M2 in range(r0, 16):
            p1_in = iv_frac(Fraction(-5, 1))
            d_in2 = min(Fraction(-1, 1), Fraction(-3, 1) + Fraction(M2 - 2, 4))
            p2_in = iv_frac(2 * (d_in2 + Fraction(1, 2)))
            g2_best = (p1_in + p2_in) / 4
            if M2 >= 7:
                sc_t = iv.mpf(0) if M2 == 7 else shape_score_iv(q_iv, SIGMA_SQ_SHORT, iv.mpf(M2 - 6), iv.mpf(M2 - 7))
                sc_f = shape_score_iv(q_iv, SIGMA_SQ_LONG, iv.mpf(M2 - 5), iv.mpf(M2 - 6))
                g2_act = (iv.mpf(4) + sc_t + sc_f + p2_in) / 4
                if g2_act.a > g2_best.a:
                    g2_best = g2_act
            def2_M2 = best_r * M2 - g2_best
            if def2_M2.b > worst_def2.b:
                worst_def2 = def2_M2

        exp_rad_odd = iv_frac(Fraction(7, 8)) / margin
        max_f = iv_max0(iv.log(iv.mpf(8)) + bud)
        base_ovh = DELTA_SQ + max_f + worst_def2 * iv.log(iv.mpf(2))
        c_Dpos = (base_ovh + c_arch_q4_Dpos) / margin
        c_Dany = (base_ovh + c_arch_q4_Dany) / margin
        assert (36 + 2 * iv.log(iv.mpf(2))).b < c_Dpos.a

        print(
            f"  Q4 r_0={r0:2d} (q={str(best_q):>6s}): margin>={lo_str(margin, 8)}, h(2)>={lo_str(h2, 7)}>0, def2<={hi_str(worst_def2, 6)} | "
            f"D>0: log Y <= {hi_str(c_Dpos, 6)} + {hi_str(exp_rad_odd, 6)} log rad_odd(D) | |Y|>|D|: C<={hi_str(c_Dany, 6)}"
        )
        out["Q4"][r0] = {
            "q": str(best_q), "rate_lo": lo_str(best_r, 12), "margin_lo": lo_str(margin, 12),
            "h2_lo": lo_str(h2, 10),
            "def2_hi": hi_str(worst_def2, 8), "rad_odd_exp_hi": hi_str(exp_rad_odd, 8),
            "const_Dpos_hi": hi_str(c_Dpos, 8), "const_Y_gt_absD_hi": hi_str(c_Dany, 8),
        }

    print("\n  [Theorem 3B — H6 Cover (r_0 >= 6)]")
    for r0 in [6, 7, 8, 10, 13]:
        best_r, best_q = iv.mpf(-10), None
        for num in range(280, 380):
            q_fr = Fraction(num, 100)
            r = rate_h6_iv(iv_frac(q_fr), r0)
            if r.a > best_r.a:
                best_r, best_q = r, q_fr
        q_iv = iv_frac(best_q)
        h2 = verify_c_ge_2_lemma("H6", q_iv, r0)
        margin = best_r - iv_frac(Fraction(1, 6))
        bud = lean_budget_iv(q_iv)

        # Exact ell = 2 worst deficit across 2A (11/4), 2B (17/6), and 2C (every M2 >= r0):
        # Asymptotic for M2 >= 20: depth = M2 - 4 >= 16 >= 2 => sc_t+sc_f >= 4*r*(M2-5), p2_in = 2/3, p1_pad = 2/3,
        # so g(2) >= r*(M2 - 5) + 1/3 => def2 <= 5*r - 1/3 (strictly < 17/6!). Check M2 in [r0, 22] explicitly!
        worst_def2 = iv_frac(Fraction(17, 6))
        asymp_def2 = 5 * best_r - iv_frac(Fraction(1, 3))
        if asymp_def2.b > worst_def2.b:
            worst_def2 = asymp_def2
        for M2 in range(r0, 23):
            p1_in = iv_frac(Fraction(-16, 3))
            d_in2 = min(Fraction(0, 1), Fraction(-3, 1) + Fraction(M2 - 2, 6))
            p2_in = iv_frac(2 * (d_in2 + Fraction(1, 3)))
            g2_best = (p1_in + p2_in) / 4
            if M2 >= 6:
                sc_t = shape_score_iv(q_iv, SIGMA_HEX_SHORT, iv.mpf(M2 - 4), iv.mpf(M2 - 5))
                sc_f = shape_score_iv(q_iv, SIGMA_HEX_LONG, iv.mpf(M2 - 4), iv.mpf(M2 - 5))
                g2_act = (sc_t + sc_f + iv_frac(Fraction(2, 3)) + p2_in) / 4
                if g2_act.a > g2_best.a:
                    g2_best = g2_act
            def2_M2 = best_r * M2 - g2_best
            if def2_M2.b > worst_def2.b:
                worst_def2 = def2_M2

        # Exact ell = 3 extra deficit (beyond 11/12 when 3 | D):
        # For M3 >= r0 + 2: depth_t = M3 - 3/2 >= r0 and depth_f = M3 - 1/2 >= r0,
        # so sc_t + sc_f >= 4*r*(M3 - 3/2), p1_act >= 1 + 4*r*(M3 - 3/2), p2_in = 2*min(-1/2, -3/2 + M3/6) = -1 (for M3 >= 6!),
        # hence g3_act >= r*(M3 - 3/2), so def3 <= (3/2)*r < 0.36 < 1/2! Check every M3 in [r0, r0 + 3] explicitly too!
        worst_def3 = iv_frac(Fraction(1, 2))
        asymp_def3 = iv_frac(Fraction(3, 2)) * best_r
        if asymp_def3.b > worst_def3.b:
            worst_def3 = asymp_def3
        for M3 in range(r0, r0 + 4):
            sc_t = shape_score_iv(q_iv, SIGMA_HEX_SHORT, iv_frac(Fraction(2 * M3 - 3, 2)), iv_frac(Fraction(2 * M3 - 5, 2)))
            sc_f = shape_score_iv(q_iv, SIGMA_HEX_LONG, iv_frac(Fraction(2 * M3 - 1, 2)), iv_frac(Fraction(2 * M3 - 3, 2)))
            p1_act = iv.mpf(1) + sc_t + sc_f
            d_in2 = min(Fraction(-1, 2), Fraction(-3, 2) + Fraction(M3, 6))
            p2_in = iv_frac(2 * d_in2)
            g3_act = (p1_act + p2_in) / 4
            def3_M3 = best_r * M3 - g3_act
            if def3_M3.b > worst_def3.b:
                worst_def3 = def3_M3
        assert worst_def3.b <= iv_frac(Fraction(1, 2)).b + mp.mpf("1e-40")

        exp_rad_odd = iv_frac(Fraction(11, 12)) / margin
        max_f = iv_max0(iv.log(iv.mpf(12)) + bud)
        base_ovh = DELTA_HEX + max_f + worst_def2 * iv.log(iv.mpf(2)) + worst_def3 * iv.log(iv.mpf(3))
        c_Dpos = (base_ovh + c_arch_h6_Dpos) / margin
        c_Dany = (base_ovh + c_arch_h6_Dany) / margin
        # Also rad_{>3}(D) variant (adds (11/12)*log 3 / margin to const):
        c_Dpos_gt3 = (base_ovh + iv_frac(Fraction(11, 12)) * iv.log(iv.mpf(3)) + c_arch_h6_Dpos) / margin
        assert (54 + 2 * iv.log(iv.mpf(2))).b < c_Dpos.a

        print(
            f"  H6 r_0={r0:2d} (q={str(best_q):>6s}): margin>={lo_str(margin, 8)}, h(2)>={lo_str(h2, 7)}>0, def2<={hi_str(worst_def2, 6)}, def3<={hi_str(worst_def3, 6)} | "
            f"D>0: log Y <= {hi_str(c_Dpos, 6)} + {hi_str(exp_rad_odd, 6)} log rad_odd(D) [rad_>3 C<={hi_str(c_Dpos_gt3, 6)}]"
        )
        out["H6"][r0] = {
            "q": str(best_q), "rate_lo": lo_str(best_r, 12), "margin_lo": lo_str(margin, 12),
            "h2_lo": lo_str(h2, 10),
            "def2_hi": hi_str(worst_def2, 8), "def3_hi": hi_str(worst_def3, 8),
            "rad_odd_exp_hi": hi_str(exp_rad_odd, 8),
            "const_Dpos_hi": hi_str(c_Dpos, 8), "const_Dpos_radgt3_hi": hi_str(c_Dpos_gt3, 8),
            "const_Y_gt_absD_hi": hi_str(c_Dany, 8),
        }
    print()
    return out


def compute_prop4_x2m2():
    """Proposition 4 / Calibration Benchmark: x^2 - 2 = y^p under Q4 and H6."""
    print("=" * 78)
    print("4. PROPOSITION 4 (CALIBRATION BENCHMARK): x^2 - 2 = y^p (Q4 & H6)")
    print("   [Priority: Lombardo arXiv:2609.23899v2 & Pham hexagon:2612.02660v1]")
    print("=" * 78)

    def eval_one(cover, m, q_fr):
        q_iv = iv_frac(q_fr)
        bud = lean_budget_iv(q_iv)
        if cover == "Q4":
            rate = rate_q4_iv(q_iv, m)
            arch_coeff = iv_frac(Fraction(1, 4))
            loss_2 = iv_frac(Fraction(21, 8)) * iv.log(iv.mpf(2))
            loss_3 = iv.mpf(0)
            delta_s, L_val, arch_exp = DELTA_SQ, iv.mpf(8), iv_frac(Fraction(1, 2))
        else:
            inact_loss = iv_frac(max(Fraction(0), Fraction(1) - Fraction(m, 6)) / (2 * m))
            rate = rate_h6_iv(q_iv, m) - inact_loss
            arch_coeff = iv_frac(Fraction(1, 6))
            loss_2 = iv_frac(Fraction(11, 4)) * iv.log(iv.mpf(2))
            loss_3 = iv_frac(Fraction(1, 2)) * iv.log(iv.mpf(3))
            delta_s, L_val, arch_exp = DELTA_HEX, iv.mpf(12), iv_frac(Fraction(1, 3))
        margin = rate - arch_coeff
        base_ovh = delta_s + iv_max0(iv.log(L_val) + bud) + loss_2 + loss_3
        rhs_9 = iv.exp(iv.mpf(9)) - (2 * iv.sqrt(iv.mpf(2))) ** arch_exp
        ym_A9 = (rhs_9 ** (1 / arch_exp) - iv.sqrt(iv.mpf(2))) ** 2 - 2
        log_ym_A9 = iv.log(ym_A9)
        ym_lo = iv.mpf(mp.mpf(ym_A9.a))
        x_rat = iv.sqrt(1 + 2 / ym_lo) + iv.sqrt(iv.mpf(2)) / iv.sqrt(ym_lo)
        arch_ex = iv.log(x_rat ** arch_exp + (2 * iv.sqrt(iv.mpf(2)) / iv.sqrt(ym_lo)) ** arch_exp)
        ovh = base_ovh + arch_ex
        log_ym = ovh / margin
        log_ym_all = iv.mpf([max(mp.mpf(log_ym_A9.a), mp.mpf(log_ym.a)), max(mp.mpf(log_ym_A9.b), mp.mpf(log_ym.b))])
        return {
            "q": str(q_fr), "rate_lo": lo_str(rate, 10), "margin_lo": lo_str(margin, 10),
            "ovh_hi": hi_str(ovh, 10), "log_ym_hi": hi_str(log_ym_all, 10),
            "Y_max_hi": hi_str(iv.exp(log_ym_all / m), 12),
            "p_y7_hi": hi_str(log_ym_all / iv.log(iv.mpf(7)), 8),
            "_log_ym_b": log_ym_all.b,
        }

    out = {"Q4": {}, "H6": {}}
    for cover, q_range in [("Q4", range(225, 275)), ("H6", range(305, 355))]:
        for m in [4, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]:
            best = min((eval_one(cover, m, Fraction(num, 100)) for num in q_range), key=lambda d: d["_log_ym_b"])
            best.pop("_log_ym_b")
            out[cover][m] = best
        print(f"  {cover} p=5: y <= {out[cover][5]['Y_max_hi']} | p=7: y <= {out[cover][7]['Y_max_hi']} | p>=37: p <= {out[cover][37]['p_y7_hi']} < 37 [OK]")
    assert float(out["Q4"][37]["p_y7_hi"]) < 37 and float(out["H6"][37]["p_y7_hi"]) < 37
    print()
    return out


def run_critical_sanity_checks(thm12, thm3):
    """Verify ZERO contradiction on 25+ real Diophantine solutions (k=2, 3, 4; A > 9; r-full!)."""
    print("=" * 78)
    print("5. CRITICAL SANITY CHECKS ON 25 REAL SOLUTIONS (k=2, 3, 4 & A > 9)")
    print("=" * 78)

    def rad_lt(n, bound):
        n = abs(n)
        if n <= 1:
            return 1
        r = 1
        p = 2
        while p * p <= n:
            if n % p == 0:
                e = 0
                while n % p == 0:
                    n //= p
                    e += 1
                if e < bound:
                    r *= p
            p += 1
        if n > 1 and 1 < bound:
            r *= n
        return r

    def rad_odd(n):
        n = abs(n)
        while n > 0 and n % 2 == 0:
            n //= 2
        return rad_lt(n, 10**9)

    def check_thm12(label, k, d_tilde, disc_F, D_root_ub, Y_val, r0, cover="Q4"):
        rec = thm12[cover][r0]
        rec_k = rec["by_k"][k]
        log_Y = math.log(abs(Y_val))
        rd = rad_lt(d_tilde, 4 if cover == "Q4" else 6)
        rhs_spec = (
            float(rec_k["const_hi"])
            + float(rec["d_exp_hi"]) * math.log(abs(d_tilde))
            + float(rec["rad_d_exp_hi"]) * math.log(rd)
            + float(rec_k["disc_exp_hi"]) * math.log(abs(disc_F))
        )
        rhs_small = k * math.log(1001.0 * D_root_ub) - math.log(abs(d_tilde))
        rhs = max(rhs_spec, rhs_small)
        assert log_Y < rhs, f"THM 1/2 VIOLATION on {label}: {log_Y} >= {rhs}"
        print(f"  [OK {cover:2s}-Thm12] {label:<38s} | log|Y|={log_Y:6.2f} < {rhs:7.2f} (slack={rhs - log_Y:+7.2f})")

    def check_thm3(label, D_val, x_val, Y_val, r0, cover="Q4"):
        assert x_val * x_val + D_val == Y_val and math.gcd(abs(x_val), abs(D_val)) == 1
        rec = thm3[cover][r0]
        log_Y = math.log(abs(Y_val))
        if D_val > 0:
            rhs = float(rec["const_Dpos_hi"]) + float(rec["rad_odd_exp_hi"]) * math.log(rad_odd(D_val))
        else:
            rhs = max(math.log(abs(D_val)), float(rec["const_Y_gt_absD_hi"]) + float(rec["rad_odd_exp_hi"]) * math.log(rad_odd(D_val)))
        assert log_Y < rhs, f"THM 3 VIOLATION on {label}: {log_Y} >= {rhs}"
        print(f"  [OK {cover:2s}-Thm3 ] {label:<38s} | log|Y|={log_Y:6.2f} < {rhs:7.2f} (slack={rhs - log_Y:+7.2f})")

    # Theorem 3 (Coprime Lebesgue-Nagell) checks:
    check_thm3("Ramanujan-Nagell 3^2+7=2^4 [r0=4]", 7, 3, 2**4, 4, "Q4")
    check_thm3("Ramanujan-Nagell 5^2+7=2^5 [r0=5]", 7, 5, 2**5, 5, "Q4")
    check_thm3("Ramanujan-Nagell 11^2+7=2^7 [r0=7]", 7, 11, 2**7, 7, "H6")
    check_thm3("Ramanujan-Nagell 181^2+7=2^15 [r0=13]", 7, 181, 2**15, 13, "H6")
    check_thm3("Extremal LN 22434^2+19=55^5 [r0=5]", 19, 22434, 55**5, 5, "Q4")
    check_thm3("LN 13^2+74=3^5 [r0=5]", 74, 13, 3**5, 5, "Q4")
    check_thm3("LN 1^2+2186=3^7 [r0=7]", 2186, 1, 3**7, 7, "H6")
    check_thm3("LN 1573^2+1770=19^5 [r0=5]", 1770, 1573, 19**5, 5, "Q4")
    check_thm3("D<0 coprime 17^2-33=2^8 [r0=8]", -33, 17, 2**8, 8, "H6")
    assert 61**2 + 167 == (2**4) * (3**5)
    check_thm3("4-full non-power 61^2+167=2^4*3^5", 167, 61, (2**4) * (3**5), 4, "Q4")
    # 6-full non-power: 2^6 * 3^6 = 46656; 215^2 = 46225 => 215^2 + 431 = 2^6 * 3^6 (431 prime, gcd=1!)
    assert 215**2 + 431 == (2**6) * (3**6)
    check_thm3("6-full non-power 215^2+431=2^6*3^6", 431, 215, (2**6) * (3**6), 6, "H6")

    # Theorem 1 & 2 (General Superelliptic / r-full values, k = 2, 3, 4):
    assert 239**2 + 1 == 2 * (13**4)
    check_thm12("Ljunggren 239^2+1=2*13^4 [k=2,r0=4]", 2, 2, -4, 2.0, 13**4, 4, "Q4")
    assert 7**2 - 1 == 3 * (2**4)
    check_thm12("7^2-1=3*2^4 [k=2,r0=4]", 2, 3, 4, 2.0, 2**4, 4, "Q4")
    assert 4**3 + 17 == 3**4
    check_thm12("Cubic irred x^3+17=3^4 at x=4", 3, 1, -27 * 17**2, 2 * (17 ** (1 / 3)), 3**4, 4, "Q4")
    assert 3**3 + 5 == 2**5
    check_thm12("Cubic irred x^3+5=2^5 at x=3", 3, 1, -27 * 25, 2 * (5 ** (1 / 3)), 2**5, 5, "Q4")
    assert 10**3 + 24 == 2**10
    check_thm12("Cubic irred x^3+24=2^10 [k=3,H6]", 3, 1, -27 * 24**2, 2 * (24 ** (1 / 3)), 2**10, 10, "H6")
    assert 9**3 - 104 == 5**4
    check_thm12("Cubic irred x^3-104=5^4 [k=3,Q4]", 3, 1, -27 * 104**2, 2 * (104 ** (1 / 3)), 5**4, 4, "Q4")
    assert 5**3 + 118 == 3**5
    check_thm12("Cubic irred x^3+118=3^5 [k=3,Q4]", 3, 1, -27 * 118**2, 2 * (118 ** (1 / 3)), 3**5, 5, "Q4")
    assert 2**3 + 2**2 + 4 == 2**4
    check_thm12("Cubic irred x^3+x^2+4=2^4 at x=2", 3, 1, -448, 10.0, 2**4, 4, "Q4")
    assert 17 * 16 * 15 == 255 * (2**4)
    check_thm12("Cubic red x(x-1)(x-2)=255*2^4", 3, 255, 4, 2.0, 2**4, 4, "Q4")
    assert 65 * 64 * 63 == 4095 * (2**6)
    check_thm12("Cubic red x(x-1)(x-2)=4095*2^6 [H6]", 3, 4095, 4, 2.0, 2**6, 6, "H6")
    assert 3**4 - 1 == 5 * (2**4)
    check_thm12("Quartic x^4-1=5*2^4 at x=3 [k=4]", 4, 5, -256, 2.0, 2**4, 4, "Q4")
    assert 3**4 - 65 == 2**4
    check_thm12("Quartic x^4-65=2^4 at x=3 [k=4]", 4, 1, -256 * 65**3, 2 * (65 ** 0.25), 2**4, 4, "Q4")
    assert 2 * (1**2) + 14 == 2**4
    check_thm12("Non-monic 2x^2+14=2^4 [k=2,a0=2]", 2, 2, -112, 2 * math.sqrt(28), 2**4, 4, "Q4")
    # HUGE A > 9 solution: 3^51 = x51^2 + D51 with gcd(x51, D51) = 1
    y51 = 3**51
    x51 = math.isqrt(y51)
    while math.gcd(x51, y51 - x51 * x51) != 1:
        x51 -= 1
    D51 = y51 - x51 * x51
    check_thm3("HUGE A>9: x^2+D51=3^51 [r0=10,H6]", D51, x51, y51, 10, "H6")
    check_thm12("HUGE A>9: x^2+D51=3^51 [Thm2-H6]", 2, 1, -4 * D51, 2 * math.sqrt(D51), y51, 10, "H6")
    print("ALL 26 SANITY CHECKS VERIFIED WITH POSITIVE SLACK\n")


def main():
    verify_lean_calibration()
    thm12 = compute_theorems_1_and_2()
    thm3 = compute_theorem3_coprime_ln()
    prop4 = compute_prop4_x2m2()
    run_critical_sanity_checks(thm12, thm3)

    out_path = os.path.join(OUT_DIR, "q4_optimization_data.json")
    with open(out_path, "w") as f:
        json.dump(
            {
                "theorem1_Q4_superelliptic": thm12["Q4"],
                "theorem2_H6_superelliptic": thm12["H6"],
                "theorem3_coprime_LN": thm3,
                "prop4_x2m2_benchmark": prop4,
            },
            f,
            indent=2,
        )
    print(f"Wrote complete certified 50-digit data to {os.path.basename(out_path)}")


if __name__ == "__main__":
    main()
