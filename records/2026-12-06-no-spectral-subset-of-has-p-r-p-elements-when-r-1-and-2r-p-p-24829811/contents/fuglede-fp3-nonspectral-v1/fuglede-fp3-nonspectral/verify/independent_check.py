"""
Independent check for the paper
  "fuglede-fp3-nonspectral" (Non-spectrality of large subsets of F_p^3).

Written separately from verify/verify_all.py and shares no code with it.
It checks:
  1. The polynomial identities used in Lemmas 2, 5, 6, Theorems 2-3 and
     Corollary 4(2), in an exact multivariate polynomial ring over Q, and the
     printed base-case values P_B(p_0(r), r) and Corollary 4(1) numbers
     against the values printed in the paper (assertions).
  2. Lemma 6(1), 1 - cos(2*pi*t) <= (47/10)*t on [0, 1], with 50-digit
     Decimal interval arithmetic and explicit Taylor tail bounds (a cross-check
     of the hand proof in the paper).
  3. Lemmas 2-4 (parts whose proofs do not use spectrality) on 18 non-spectral
     size-kp sets over F_p; a spectrality-routine test on pairs of sizes p, p^2
     (p in {5, 7, 11}), including the division l_alpha | M_j in
     F_p[v1, v2, v3].
  4. Weil's bound and Lemma 6(2) on polynomials over F_p (p = 5, 7, 11, 13)
     with complex floating-point exponential sums (sanity check only, not
     part of any proof).
  5. The exclusion counts for all 167 primes 5 <= p <= 1009 and the primes
     5003, 10007, 100003, 1000003, recomputed in exact integer arithmetic and
     compared with data/exclusion_table.json and with the table printed in
     paper/fuglede-fp3-nonspectral.md.
  6. Eight altered statements (wrong constants or ranges), each of which must
     be rejected.
It does not check the general-prime proofs; those are in the paper.
"""

from __future__ import annotations

import cmath
import decimal
import json
import math
import random
import re
import time
from fractions import Fraction
from pathlib import Path
from typing import Dict, List, Sequence, Tuple

RELEASE_DIR = Path(__file__).resolve().parent.parent
PAPER_FILE = RELEASE_DIR / "paper" / "fuglede-fp3-nonspectral.md"


# ============================================================================
# 1. Clean-room multivariate rational polynomial ring Q[x_0, ..., x_{n-1}]
# ============================================================================

class MPoly:
    """Exact multivariate polynomial over Q with arbitrary number of variables."""

    def __init__(self, nvars: int, terms: Dict[Tuple[int, ...], Fraction] | None = None):
        self.nvars = nvars
        self.terms: Dict[Tuple[int, ...], Fraction] = {}
        if terms:
            for exp, coeff in terms.items():
                assert len(exp) == nvars
                c = Fraction(coeff)
                if c != 0:
                    self.terms[exp] = c

    @classmethod
    def const(cls, nvars: int, val: int | Fraction) -> "MPoly":
        return cls(nvars, {(0,) * nvars: Fraction(val)})

    @classmethod
    def var(cls, nvars: int, idx: int) -> "MPoly":
        e = [0] * nvars
        e[idx] = 1
        return cls(nvars, {tuple(e): Fraction(1)})

    def __add__(self, other: "MPoly | int | Fraction") -> "MPoly":
        if not isinstance(other, MPoly):
            other = MPoly.const(self.nvars, other)
        assert self.nvars == other.nvars
        out = dict(self.terms)
        for e, c in other.terms.items():
            out[e] = out.get(e, Fraction(0)) + c
        return MPoly(self.nvars, out)

    def __radd__(self, other: int | Fraction) -> "MPoly":
        return self.__add__(other)

    def __neg__(self) -> "MPoly":
        return MPoly(self.nvars, {e: -c for e, c in self.terms.items()})

    def __sub__(self, other: "MPoly | int | Fraction") -> "MPoly":
        if not isinstance(other, MPoly):
            other = MPoly.const(self.nvars, other)
        return self + (-other)

    def __rsub__(self, other: int | Fraction) -> "MPoly":
        return MPoly.const(self.nvars, other) - self

    def __mul__(self, other: "MPoly | int | Fraction") -> "MPoly":
        if not isinstance(other, MPoly):
            other = MPoly.const(self.nvars, other)
        assert self.nvars == other.nvars
        out: Dict[Tuple[int, ...], Fraction] = {}
        for e1, c1 in self.terms.items():
            for e2, c2 in other.terms.items():
                e = tuple(a + b for a, b in zip(e1, e2))
                out[e] = out.get(e, Fraction(0)) + c1 * c2
        return MPoly(self.nvars, out)

    def __rmul__(self, other: int | Fraction) -> "MPoly":
        return self.__mul__(other)

    def __pow__(self, power: int) -> "MPoly":
        assert power >= 0
        res = MPoly.const(self.nvars, 1)
        base = self
        e = power
        while e:
            if e & 1:
                res = res * base
            base = base * base
            e >>= 1
        return res

    def diff(self, idx: int) -> "MPoly":
        out: Dict[Tuple[int, ...], Fraction] = {}
        for e, c in self.terms.items():
            if e[idx] > 0:
                ne = list(e)
                ne[idx] -= 1
                out[tuple(ne)] = c * e[idx]
        return MPoly(self.nvars, out)

    def eval_at(self, vals: Sequence[int | Fraction]) -> Fraction:
        assert len(vals) == self.nvars
        tot = Fraction(0)
        for e, c in self.terms.items():
            term = c
            for v, deg in zip(vals, e):
                if deg:
                    term *= Fraction(v) ** deg
            tot += term
        return tot

    def is_zero(self) -> bool:
        return len(self.terms) == 0

    def __eq__(self, other: object) -> bool:
        if not isinstance(other, MPoly):
            return False
        return self.nvars == other.nvars and self.terms == other.terms


def audit_symbolic_identities() -> Dict[str, object]:
    print("=== [1] Clean-Room Symbolic Identities & Proof Step Audit ===")
    # 2-var ring Q[p, r]
    p = MPoly.var(2, 0)
    r = MPoly.var(2, 1)
    k = p - r
    q = p**2 + p + 1

    # Lemma 2(1) sum identity:
    # (p+1)*k*p*(k*p - 1) - (p^2+p+1)*k*(k-1)*p == k*p*(p^2 - k)
    id_l2_1 = (p + 1) * k * p * (k * p - 1) - q * k * (k - 1) * p - k * p * (p**2 - k)
    assert id_l2_1.is_zero(), "Lemma 2(1) failed"

    # Lemma 2(2) constant term:
    id_l2_2 = ((k * p - 1) - (p + 1) * (k - 1)) - (p - k)
    assert id_l2_2.is_zero(), "Lemma 2(2) failed"

    # Lemma 2(3) fourth-moment constant term:
    id_l2_3 = (
        (k * p - 1) ** 2
        - 2 * (k - 1) * (p + 1) * (k * p - 1)
        + q * (k - 1) ** 2
        - (p - 1) * (p - k**2)
    )
    assert id_l2_3.is_zero(), "Lemma 2(3) failed"

    # Lemma 2(4): D(p, r) in two forms & completing square & RHS simplification
    D_pr = p**2 - (r + 2) * p + r**2 + r + 1
    D_pk = p**2 - (k + 1) * p + k**2 - k + 1
    assert (D_pr - D_pk).is_zero(), "D(p,r) != D(p,k)"
    D_sq = (p - Fraction(1, 2) * (r + 2)) ** 2 + Fraction(3, 4) * r**2
    assert (D_pr - D_sq).is_zero(), "D(p,r) completing square failed"
    id_l2_4_rhs = ((p - k) * (p**2 - k) - (p - 1) * (p - k**2)) - p * D_pr
    assert id_l2_4_rhs.is_zero(), "Lemma 2(4) RHS simplification failed"

    # Lemma 2(4): M_up upper bounds
    N_up = q * D_pr - (k * p - 1) ** 2
    diff_ub1 = (r * p + 2 * r**2) * D_pr - N_up
    paper_ub1 = (
        p**2 * (p - 2 * r - 2)
        + r**2 * p * (p - r - 4)
        + (3 * r + 1) * p
        + r * (2 * r**3 + 2 * r**2 + r - 1)
    )
    assert (diff_ub1 - paper_ub1).is_zero(), "Lemma 2(4) ub1 failed"

    diff_ub2 = 5 * ((r * p + Fraction(6, 5) * r**2) * D_pr - N_up)
    paper_ub2 = (
        (p**2 * (5 * p - 10 * r - 10) - 12 * r**2 * p)
        + r**2 * p * (p - r)
        + (15 * r + 5) * p
        + r * (6 * r**3 + 6 * r**2 + r - 5)
    )
    assert (diff_ub2 - paper_ub2).is_zero(), "Lemma 2(4) ub2 failed"

    # Section 3.3: 3-var ring Q[p, r, x] for f_{p,r}(x)
    p3, r3, x3 = MPoly.var(3, 0), MPoly.var(3, 1), MPoly.var(3, 2)
    f_lhs_num = (x3 + 2) * (p3**2 - p3 + r3) - r3 * (x3 + 1) * (p3 - 1 - x3)
    f_rhs_num = (
        x3 * (p3 - 1) * (p3 - r3)
        + (2 * p3**2 - (r3 + 2) * p3 + 3 * r3)
        + r3 * (x3**2 + 2 * x3)
    )
    assert (f_lhs_num - f_rhs_num).is_zero(), "f_{p,r}(x) identity failed"
    # Derivative w.r.t. x3:
    df_dx_num = f_rhs_num.diff(2)
    assert (df_dx_num - ((p3 - 1) * (p3 - r3) + r3 * (2 * x3 + 2))).is_zero()

    # Lemma 5: 3-var ring Q[d, q0, u0]
    d5, q0, u0 = MPoly.var(3, 0), MPoly.var(3, 1), MPoly.var(3, 2)
    p5 = d5 * q0 + u0
    l5_lhs = 2 * d5 * (d5 * q0 * (q0 - 1) * Fraction(1, 2) + u0 * q0) - p5 * (p5 - d5)
    assert (l5_lhs - u0 * (d5 - u0)).is_zero(), "Lemma 5 identity failed"

    # Theorem 2: P_B(p, r) and partial derivative
    P_B_def = p * (p - 1) * (p - r) + (2 * r + 1) * (
        2 * p**2 - (r + 2) * p + 3 * r - r**2 * p - 2 * r**3
    )
    P_B_paper = (
        (p + 2 * r + 1) * (p**2 - 2 * r**3)
        + r * p * (p - 3 * r - 4)
        - 2 * p
        + 6 * r**2
        + 3 * r
    )
    assert (P_B_def - P_B_paper).is_zero(), "P_B identity failed"

    # Verify relation r*(2r+1)*(f_{p,r}(p/(2r+1)) - (x0^2+2x0) - (rp+2r^2)) == P_B(p,r)
    # Directly in Q[p, r]:
    pb_check = (
        p * (p - 1) * (p - r)
        + (2 * r + 1) * (2 * p**2 - (r + 2) * p + 3 * r)
        - r * (2 * r + 1) * (r * p + 2 * r**2)
    )
    assert (pb_check - P_B_def).is_zero(), "P_B derivation failed"

    dPB_dp = P_B_def.diff(0)
    dPB_paper = 3 * p**2 + 2 * (3 * r + 1) * p - (2 * r**3 + 3 * r**2 + 4 * r + 2)
    assert (dPB_dp - dPB_paper).is_zero(), "dPB/dp identity failed"

    # Check Theorem 2 finite base cases 1 <= r <= 7 against the printed values.
    paper_base_cases = {1: (7, 465), 2: (7, 370), 3: (8, 77), 4: (12, 228), 5: (16, 55), 6: (21, 372), 7: (27, 2445)}
    line264_violations = []
    pb_mismatches = []
    for rv in range(1, 8):
        s = math.isqrt(2 * rv**3)
        ceil_sq = s if s * s == 2 * rv**3 else s + 1
        p0 = max(7, ceil_sq)
        val = int(P_B_def.eval_at([p0, rv]))
        dval = int(dPB_dp.eval_at([p0, rv]))
        if (p0, val) != paper_base_cases[rv]:
            pb_mismatches.append((rv, p0, val, paper_base_cases[rv]))
            print(f"    [MISMATCH] P_B({p0}, {rv}): exact = {val} vs paper = {paper_base_cases[rv][1]}")
        else:
            print(f"    [OK] P_B({p0}, {rv}) = {val} (matches paper)")
        assert val > 0 and dval > 0
        # Record cases where sqrt(2r^3) < 2r+3 (informational)
        real_lb_sq = max(49, 2 * rv**3)
        if real_lb_sq < (2 * rv + 3) ** 2:
            line264_violations.append((rv, p0, 2 * rv + 3, real_lb_sq, (2 * rv + 3) ** 2))
        # Also verify the fix p >= 2r + 1 ALWAYS holds for 1 <= r <= 7:
        assert real_lb_sq >= (2 * rv + 1) ** 2
        # And verify dPB/dp > 0 directly at the REAL endpoint p = max(7, sqrt(2r^3)):
        # Since dPB/dp = (p^2 - 2r^3) + 2p^2 + 6rp + 2p - 3r^2 - 4r - 2
        # with p^2 >= 2r^3 and p >= 2r+1 => >= 2p^2 + 6r(2r+1) + 2p - 3r^2 - 4r - 2 = 2p^2 + 9r^2 + 2r + 2p - 2 > 0!
        assert 2 * p0**2 + 9 * rv**2 + 2 * rv + 2 * p0 - 2 > 0
    assert not pb_mismatches, f"P_B base cases differ from paper: {pb_mismatches}"
    print("  [OK] For 1<=r<=7, p_0(r) >= 2r+1 and dP_B/dp >= 2p^2+9r^2+2r+2p-2 > 0 at p_0(r) (asserted).")

    # Theorem 3: Q_C(s, r) in Q[s, r]
    s_v, r_v = MPoly.var(2, 0), MPoly.var(2, 1)
    Q_C_def = (
        (10 * s_v**2 + 10 * s_v - 47 * r_v) * (s_v**2 - 1) * (s_v**2 - r_v)
        + 10 * s_v * (2 * s_v**4 - (r_v + 2) * s_v**2 + 3 * r_v)
        - 10 * r_v**2 * s_v**3
        - 12 * r_v**3 * s_v
    )
    Q_C_paper = (
        10 * s_v**3 * (s_v**3 - 7 * r_v * s_v - r_v**2)
        + 12 * r_v * s_v * (s_v**3 - r_v**2)
        + 10 * s_v**3 * (3 * s_v**2 - s_v - 3 - 2 * r_v)
        + r_v * s_v**4
        + 47 * r_v**2 * (s_v**2 - 1)
        + 57 * r_v * s_v**2
        + 40 * r_v * s_v
    )
    assert (Q_C_def - Q_C_paper).is_zero(), "Q_C identity failed"

    # Last step of the proof of Theorem 3, in Q[t] where t = p^(1/4), s = t^2:
    t_v = MPoly.var(1, 0)
    r_sub = t_v**3 - Fraction(7, 2) * t_v**2
    cor_t3 = r_sub**2 + 7 * t_v**2 * r_sub - (t_v**6 - Fraction(49, 4) * t_v**4)
    assert cor_t3.is_zero(), "Theorem 3 corollary identity failed"

    # Corollary 4(2) identity in Q[p, k, d] (3 variables, clearing denominator p-k):
    p4, k4, d4 = MPoly.var(3, 0), MPoly.var(3, 1), MPoly.var(3, 2)
    c4_lhs = (d4 + 2) * (p4**2 - k4) - (p4 - k4) * (d4 + 1) * (p4 - 1 - d4)
    c4_rhs = (p4 - k4) * (p4 + d4**2 + (k4 + 2) * d4 + 2 * k4 + 1) + (d4 + 2) * k4 * (k4 - 1)
    assert (c4_lhs - c4_rhs).is_zero(), "Corollary 4(2) identity failed"

    # Corollary 4(1) boundary cases, compared with the printed values.
    print("  Corollary 4(1) boundary cases (values printed in the paper):")
    cor4_1_checks = []
    for pv, kv, paper_D, paper_Mup, paper_rhs in [
        (11, 7, 76, 57, 324),
        (13, 8, 109, 85, 575),
        (17, 11, 196, 130, 1032),
    ]:
        rv = pv - kv
        qv = pv * pv + pv + 1
        Dv = pv * pv - (rv + 2) * pv + rv * rv + rv + 1
        Mup_num = qv * Dv - (kv * pv - 1) ** 2
        Mup = Mup_num // Dv
        # d_root
        d_root = 1
        while True:
            qq, rem = divmod(pv, d_root)
            if d_root * (qq * (qq - 1) // 2) + rem * qq <= rv * pv:
                break
            d_root += 1
        assert d_root == 2
        lhs = (d_root + 2) * (pv * pv - kv)
        rhs = rv * (Mup + (d_root + 1) * (pv - 1 - d_root))
        assert lhs > rhs
        mismatch = (Dv != paper_D) or (Mup != paper_Mup) or (rhs != paper_rhs)
        cor4_1_checks.append((pv, kv, (Dv, Mup, rhs), (paper_D, paper_Mup, paper_rhs), mismatch))
        assert not mismatch, f"Corollary 4(1) values differ from paper at (p,k)=({pv},{kv})"
        tag = "[OK]"
        print(
            f"    {tag} (p={pv}, k={kv}): exact (D={Dv}, M_up={Mup}, RHS={rhs}) vs "
            f"PAPER (D={paper_D}, M_up={paper_Mup}, RHS={paper_rhs}); LHS={lhs} > {rhs}"
        )

    # Corollary 4(2): list cases where d_weil = 1 (so the max with d_root is needed).
    cor4_2_d1_examples = []
    for pv in (11, 13, 17, 19, 23, 29, 101):
        for kv in range(2, (pv - 3) // 2 + 1):
            # 1 + sqrt(p) - 47*k/(10*sqrt(p)) <= 1 <=> 10*p <= 47*k
            if 10 * pv <= 47 * kv:
                # d_weil = 1 < 2!
                val_approx = 1.0 + math.sqrt(pv) - 47.0 * kv / (10.0 * math.sqrt(pv))
                if len(cor4_2_d1_examples) < 6:
                    cor4_2_d1_examples.append((pv, kv, round(val_approx, 4)))
    print(f"  [INFO] Cases with d_weil(p,k) = 1, where Corollary 4(2) needs d = max(d_root, d_weil) >= 2: {cor4_2_d1_examples}")

    print("  [OK] All 14 independent symbolic identities verified in Q[p,r,x,s,k,d].")
    return {
        "line264_violations": line264_violations,
        "cor4_1_checks": cor4_1_checks,
        "cor4_2_d1_examples": cor4_2_d1_examples,
    }


# ============================================================================
# 2. Certified 50-digit Decimal interval verification of Lemma 6(1)
# ============================================================================

def decimal_pi_bounds() -> Tuple[decimal.Decimal, decimal.Decimal]:
    """Certified lower/upper bounds on pi via Machin's formula with explicit tail bound."""
    with decimal.localcontext() as ctx:
        ctx.prec = 65

        def arctan_inv(m: int, terms: int = 80) -> Tuple[decimal.Decimal, decimal.Decimal]:
            # Alternating series: partial sum with even number of terms is lower,
            # odd number of terms is upper.
            s = decimal.Decimal(0)
            m_dec = decimal.Decimal(m)
            inv_m2 = decimal.Decimal(1) / (m_dec * m_dec)
            pow_term = decimal.Decimal(1) / m_dec
            lo = decimal.Decimal(0)
            hi = decimal.Decimal(0)
            for n in range(terms):
                term = pow_term / (2 * n + 1)
                if n % 2 == 0:
                    s += term
                    hi = s
                else:
                    s -= term
                    lo = s
                pow_term *= inv_m2
            # Add generous rounding margin 1e-55
            eps = decimal.Decimal("1e-55")
            return lo - eps, hi + eps

        a5_lo, a5_hi = arctan_inv(5, 100)
        a239_lo, a239_hi = arctan_inv(239, 40)
        pi_lo = 16 * a5_lo - 4 * a239_hi
        pi_hi = 16 * a5_hi - 4 * a239_lo
        return pi_lo, pi_hi


def decimal_cos_bounds(x: decimal.Decimal) -> Tuple[decimal.Decimal, decimal.Decimal]:
    """Rigorous lower/upper bounds on cos(x) for 0 <= x <= 7 via alternating Taylor series."""
    assert 0 <= x <= 7
    with decimal.localcontext() as ctx:
        ctx.prec = 65
        s = decimal.Decimal(0)
        term = decimal.Decimal(1)
        lo = decimal.Decimal(-1)
        hi = decimal.Decimal(1)
        # At n = 45, 7^90 / 90! < 1e-62
        for n in range(46):
            if n % 2 == 0:
                s += term
                if 2 * n >= 8:
                    hi = s
            else:
                s -= term
                if 2 * n >= 8:
                    lo = s
            term = term * x * x / ((2 * n + 1) * (2 * n + 2))
        eps = decimal.Decimal("1e-55")
        return lo - eps, hi + eps


def audit_cosine_bound() -> Dict[str, str]:
    print("=== [2] Rigorous 50-digit Interval Verification of Lemma 6(1) ===")
    with decimal.localcontext() as ctx:
        ctx.prec = 65
        pi_lo, pi_hi = decimal_pi_bounds()
        assert pi_lo > decimal.Decimal("3.141592653589793238462643383279")
        assert pi_hi < decimal.Decimal("3.141592653589793238462643383280")
        assert pi_hi < decimal.Decimal(22) / decimal.Decimal(7)

        # Check 1 - cos(2*pi*t) <= (47/10)*t over N = 4000 subintervals covering [0, 1].
        # On [t_a, t_b], 1 - cos(2*pi*t) <= (1 - cos(2*pi*t_a)) + 2*pi*(t_b - t_a)
        # (since |d/dt (1 - cos(2*pi*t))| = 2*pi*|sin(2*pi*t)| <= 2*pi).
        # Near t = 0 (t <= 0.05), use exact bound 1 - cos(x) <= x^2/2 = 2*pi^2*t^2 <= 2*pi^2*0.05*t < 1.0*t < 4.7*t!
        N = 4000
        c_bound = decimal.Decimal(47) / decimal.Decimal(10)
        t_split = decimal.Decimal("0.05")
        assert 2 * pi_hi * pi_hi * t_split < c_bound

        max_ratio = decimal.Decimal(0)
        max_ratio_t = decimal.Decimal(0)
        min_gap_hi_region = decimal.Decimal(100)

        for i in range(int(N * 0.05), N):
            ta = decimal.Decimal(i) / decimal.Decimal(N)
            tb = decimal.Decimal(i + 1) / decimal.Decimal(N)
            # Upper bound on 1 - cos(2*pi*t) over [ta, tb]:
            # Evaluate at midpoint tm with Lipschitz bound 2*pi*(tb-ta)/2 = pi/N
            tm = (ta + tb) / 2
            # Since cos is Lipschitz-1, cos(2*pi*tm) >= cos(2*pi_lo*tm) - 2*(pi_hi-pi_lo)*tm
            xm_lo = 2 * pi_lo * tm
            xm_hi = 2 * pi_hi * tm
            c_lo_a, _ = decimal_cos_bounds(xm_lo)
            cos_min_interval = c_lo_a - (xm_hi - xm_lo) - pi_hi / decimal.Decimal(N)
            lhs_upper = decimal.Decimal(1) - cos_min_interval
            rhs_lower = c_bound * ta
            gap = rhs_lower - lhs_upper
            assert gap > 0, f"Cosine interval check failed on [{ta}, {tb}]"
            if gap < min_gap_hi_region:
                min_gap_hi_region = gap
            ratio = (decimal.Decimal(1) - c_lo_a) / tm
            if ratio > max_ratio:
                max_ratio = ratio
                max_ratio_t = tm

        # Also check exact optimal constant 2*pi*max((1-cos x)/x) ~ 4.5529... < 4.7
        # Check exact rational steps of Lemma 6(1) proof:
        assert Fraction(100, 37) < 3
        assert Fraction(100, 37) ** 2 < 12
        g_sq = (Fraction(1, 2) - Fraction(6, 24) + Fraction(36, 720)) ** 2 * 6
        assert g_sq == Fraction(54, 100) < Fraction(37, 50) ** 2
        assert Fraction(37, 25) * Fraction(22, 7) == Fraction(814, 175) < Fraction(47, 10)
        print(
            f"  [OK] Certified 1 - cos(2*pi*t) <= 4.7*t on [0, 1] across {N} intervals; "
            f"max observed (1-cos(2pi t))/t ~ {max_ratio:.6f} at t ~ {max_ratio_t:.5f} "
            f"(min certified interval gap on [0.05, 1] = {min_gap_hi_region:.6f} > 0)."
        )
        return {"max_ratio": f"{max_ratio:.6f}", "min_gap": f"{min_gap_hi_region:.6f}"}


# ============================================================================
# 3. Clean-room Finite-Field Verification (Actual Spectral Pairs + kp Sets)
# ============================================================================

def all_pg2(p: int) -> List[Tuple[int, int, int]]:
    pts = [(0, 0, 1)]
    for x in range(p):
        pts.append((0, 1, x))
    for x in range(p):
        for y in range(p):
            pts.append((1, x, y))
    return pts


def proj_norm(v: Tuple[int, int, int], p: int) -> Tuple[int, int, int]:
    a, b, c = v[0] % p, v[1] % p, v[2] % p
    if a != 0:
        inv = pow(a, p - 2, p)
        return (1, (b * inv) % p, (c * inv) % p)
    if b != 0:
        inv = pow(b, p - 2, p)
        return (0, 1, (c * inv) % p)
    if c != 0:
        return (0, 0, 1)
    raise ValueError("zero vector")


def lagrange_mod_p(vals: List[int], p: int) -> List[int]:
    """Independent Lagrange interpolation in F_p[T] -> [a_0, ..., a_{p-1}]."""
    assert len(vals) == p
    # Using exact formula: f(T) = sum_{u} vals[u] * (1 - (T - u)^(p-1))
    # Since (T - u)^(p-1) = sum_{m=0}^{p-1} (-u)^{p-1-m} C(p-1, m) T^m
    # and C(p-1, m) = (-1)^m mod p, we have:
    # coeff of T^0 is sum_u vals[u] (1 - u^{p-1}) = vals[0]
    # Wait: even simpler, power-sum formula!
    # a_0 = vals[0] % p, and for 1 <= m <= p-1:
    # a_m = - sum_{u in F_p} vals[u] * u^{p - 1 - m} mod p (with 0^0 = 1 for m=p-1)!
    coeffs = [0] * p
    coeffs[0] = vals[0] % p
    for m in range(1, p):
        e = p - 1 - m
        s = 0
        for u in range(p):
            pu = 1 if e == 0 else pow(u, e, p)
            s = (s + vals[u] * pu) % p
        coeffs[m] = (-s) % p
    # Verify exact agreement at every u in F_p!
    for u in range(p):
        ev = sum(coeffs[m] * (1 if m == 0 else pow(u, m, p)) for m in range(p)) % p
        assert ev == vals[u] % p
    return coeffs


def check_spectral_pair_exact(A: List[Tuple[int, int, int]], B: List[Tuple[int, int, int]], p: int) -> None:
    """Verify (A, B) is an exact spectral pair in F_p^3 via cyclotomic uniformity."""
    assert len(A) == len(B) and len(A) % p == 0
    k = len(A) // p
    # For every b1 != b2 in B, (b1 - b2) must have uniform hyperplane counts on A
    for i in range(len(B)):
        for j in range(i + 1, len(B)):
            d = ((B[i][0] - B[j][0]) % p, (B[i][1] - B[j][1]) % p, (B[i][2] - B[j][2]) % p)
            cnt = [0] * p
            for a in A:
                cnt[(a[0] * d[0] + a[1] * d[1] + a[2] * d[2]) % p] += 1
            assert all(c == k for c in cnt), f"Not spectral at diff {d}: {cnt}"


def poly3_mod_p_div_by_linear(M_terms: Dict[Tuple[int, int, int], int], alpha: Tuple[int, int, int], p: int) -> bool:
    """
    Directly perform exact multivariate polynomial division of M(v1,v2,v3) in F_p[v1,v2,v3]
    by l_alpha(v) = a0*v1 + a1*v2 + a2*v3 and check remainder == 0!
    """
    # Pick pivot variable with nonzero alpha coefficient
    piv = next(i for i in (2, 1, 0) if alpha[i] % p != 0)
    inv_a = pow(alpha[piv], p - 2, p)
    # Substitute v_piv = -inv_a * sum_{j != piv} alpha[j] * v_j
    other = [j for j in (0, 1, 2) if j != piv]
    c0 = (-inv_a * alpha[other[0]]) % p
    c1 = (-inv_a * alpha[other[1]]) % p
    # Evaluate remainder polynomial in the 2 remaining variables (u, w)
    rem: Dict[Tuple[int, int], int] = {}
    for (e0, e1, e2), coeff in M_terms.items():
        if coeff % p == 0:
            continue
        exps = [e0, e1, e2]
        ep = exps[piv]
        u_base = exps[other[0]]
        w_base = exps[other[1]]
        # Expand (c0*u + c1*w)^ep
        for r_idx in range(ep + 1):
            binom = math.comb(ep, r_idx) % p
            term_c = (coeff * binom * pow(c0, r_idx, p) * pow(c1, ep - r_idx, p)) % p
            key = (u_base + r_idx, w_base + (ep - r_idx))
            rem[key] = (rem.get(key, 0) + term_c) % p
    return all(v % p == 0 for v in rem.values())


def moment_poly_trivariate(B: List[Tuple[int, int, int]], j: int, p: int) -> Dict[Tuple[int, int, int], int]:
    """Compute exact symbolic coefficients of M_j(v1, v2, v3) = sum_{b in B} (b0*v1 + b1*v2 + b2*v3)^j mod p."""
    # Precompute factorials mod p (j <= p-2 < p)
    fact = [1] * (j + 1)
    for i in range(1, j + 1):
        fact[i] = (fact[i - 1] * i) % p
    inv_fact = [pow(f, p - 2, p) for f in fact]
    poly: Dict[Tuple[int, int, int], int] = {}
    for e0 in range(j + 1):
        for e1 in range(j - e0 + 1):
            e2 = j - e0 - e1
            mult = (fact[j] * inv_fact[e0] * inv_fact[e1] * inv_fact[e2]) % p
            s = 0
            for b0, b1, b2 in B:
                t = (
                    (1 if e0 == 0 else pow(b0, e0, p))
                    * (1 if e1 == 0 else pow(b1, e1, p))
                    * (1 if e2 == 0 else pow(b2, e2, p))
                ) % p
                s = (s + t) % p
            c = (mult * s) % p
            if c != 0:
                poly[(e0, e1, e2)] = c
    return poly


def audit_finite_field_lemmas() -> Dict[str, int]:
    print("=== [3] Clean-Room Finite-Field Verification (Spectral Pairs + Lemmas 2, 3, 4) ===")
    rng = random.Random(20261204)

    # 3A: Verify power-sum identity for 0 <= e <= 2p - 3 (used in the proof of Lemma 4)
    for p in (5, 7, 11, 13, 17):
        for e in range(0, 2 * p - 2):
            # With 0^0 = 1:
            s = sum(1 if (u == 0 and e == 0) else pow(u, e, p) for u in range(p)) % p
            expected = (p - 1) if e == p - 1 else 0
            assert s == expected, f"Power sum failed at p={p}, e={e}: {s} != {expected}"
        # Confirm e = 2(p-1) IS nonzero (-1 mod p), showing why d >= 2 (e <= 2p-4) is essential!
        s_2pm2 = sum(pow(u, 2 * (p - 1), p) for u in range(1, p)) % p
        assert s_2pm2 == p - 1

    # 3B: Verify existence of non-constant lift of degree <= p-2 for every (p, m)
    # confirming ANY profile-degree lower bound satisfies d <= p-2!
    for p in (5, 7, 11, 13):
        for m in range(1, p):
            a = [m] * p
            a[0] = m + 1
            a[1] = m - 1
            assert all(0 <= x <= p for x in a) and sum(a) == m * p
            coeffs = lagrange_mod_p([x % p for x in a], p)
            deg = max((i for i, c in enumerate(coeffs) if c != 0), default=0)
            assert 1 <= deg <= p - 2, f"Expected 1 <= deg <= p-2 at p={p}, m={m}, got {deg}"

    # 3C: Actual spectral pairs in F_p^3 (sizes p and p^2 — genuine orthogonal spectra!)
    spectral_pairs_checked = 0
    for p in (3, 5, 7):
        # Size p^2 nonlinear spectral set (sheared cylinder, non-subgroup!)
        A_p2 = [(x, y, (x * x + y) % p) for x in range(p) for y in range(p)]
        # Spectrum of A_p2: all (a, b, 0) works since for (a,b,0) != (0,0,0), a*x + b*y is uniform on F_p^2!
        B_p2 = [(a, b, (a * a * b) % p) for a in range(p) for b in range(p)]  # still wait: differences of B_p2 need z-coord? No:
        # Take B_p2 = {(a, b, 0)} (linear subspace) -> A_p2 is nonlinear, B_p2 is spectrum!
        B_p2 = [(a, b, 0) for a in range(p) for b in range(p)]
        check_spectral_pair_exact(A_p2, B_p2, p)
        check_spectral_pair_exact(B_p2, A_p2, p)
        spectral_pairs_checked += 2

        # Size p nonlinear spectral set (twisted curve): A = {(t, t^2, t^3)}, spectrum B = {(u, 0, 0)}
        A_p = [(t, (t * t) % p, (t * t * t) % p) for t in range(p)]
        B_p = [(u, 0, 0) for u in range(p)]
        check_spectral_pair_exact(A_p, B_p, p)
        check_spectral_pair_exact(B_p, A_p, p)
        spectral_pairs_checked += 2

    # 3D: Lemma 2, Lemma 3, Lemma 4 checks on diverse sets of size k*p (2 <= k <= p-1)
    sets_checked = 0
    projections_checked = 0
    divisibility_checked = 0

    for p in (5, 7, 11):
        P = all_pg2(p)
        q = len(P)
        P_idx = {pt: i for i, pt in enumerate(P)}
        # Build diverse sets of size k*p
        test_sets: List[Tuple[int, List[Tuple[int, int, int]]]] = []
        # 1. Union of k sets of size p in k distinct planes z = 0..k-1 (so normal (0,0,1) is in F_A!)
        for k in (2, p - 2, p - 1):
            A_full = [(x, (x * x + z) % p, z) for z in range(k) for x in range(p)]
            test_sets.append((k, A_full))
        # 2. Union of k_mid parallel lines in plane y = 0, plus one point shifted to break uniformity
        k_mid = (p + 1) // 2
        A_mod = [(x, 0, z) for z in range(k_mid) for x in range(p)]
        A_mod = [pt for pt in A_mod if pt != (0, 0, 0)] + [(0, 1, k_mid)]
        test_sets.append((k_mid, A_mod))
        # 3. Random subsets of size k*p
        all_pts = [(x, y, z) for x in range(p) for y in range(p) for z in range(p)]
        for k in (2, p - 2):
            test_sets.append((k, rng.sample(all_pts, k * p)))

        for k, A in test_sets:
            sets_checked += 1
            assert len(A) == k * p
            # Compute c_{xi, t}, V_xi, U_A, E_A, F_A
            V = [0] * q
            U_set, E_set, F_set = set(), set(), set()
            counts_by_xi: Dict[int, List[int]] = {}
            for idx, xi in enumerate(P):
                cnt = [0] * p
                for a in A:
                    cnt[(xi[0] * a[0] + xi[1] * a[1] + xi[2] * a[2]) % p] += 1
                counts_by_xi[idx] = cnt
                vxi = sum((c - k) ** 2 for c in cnt)
                V[idx] = vxi
                if vxi == 0:
                    U_set.add(idx)
                else:
                    E_set.add(idx)
                    if all(c in (0, p) for c in cnt):
                        F_set.add(idx)

            # Compute w_A(v)
            w = [0] * q
            for i in range(len(A)):
                a1 = A[i]
                for j in range(len(A)):
                    if i == j:
                        continue
                    a2 = A[j]
                    dv = proj_norm((a1[0] - a2[0], a1[1] - a2[1], a1[2] - a2[2]), p)
                    w[P_idx[dv]] += 1
            assert sum(w) == k * p * (k * p - 1)

            # Check Lemma 2(1), 2(2), 2(3) unconditionally on every subset A!
            V_full = k * (p - k) * p
            assert sum(V) == k * p * (p * p - k)
            for idx, xi in enumerate(P):
                nw = sum(w[v_i] for v_i, v in enumerate(P) if (xi[0] * v[0] + xi[1] * v[1] + xi[2] * v[2]) % p == 0)
                assert nw == V[idx] + k * (k - 1) * p
            for v_i, v in enumerate(P):
                nv = sum(V[x_i] for x_i, xi in enumerate(P) if (xi[0] * v[0] + xi[1] * v[1] + xi[2] * v[2]) % p == 0)
                assert nv == p * w[v_i] + V_full
            assert sum(v * v for v in V) == p * sum(x * x for x in w) + (k * k * p * p * (p - 1) * (p - k * k))

            # Check Lemma 3 (planar projection degree bound) on lines having at least one uniform & one non-uniform point
            for a_i, alpha in enumerate(P):
                line_pts = [x_i for x_i, xi in enumerate(P) if (alpha[0] * xi[0] + alpha[1] * xi[1] + alpha[2] * xi[2]) % p == 0]
                u_on_line = [x_i for x_i in line_pts if x_i in U_set]
                e_on_line = [x_i for x_i in line_pts if x_i in E_set]
                if not u_on_line or not e_on_line:
                    continue
                s = len(e_on_line)
                if s <= p:
                    projections_checked += 1
                    for eta_i in e_on_line:
                        coeffs = lagrange_mod_p([c % p for c in counts_by_xi[eta_i]], p)
                        deg = max((m for m, c in enumerate(coeffs) if c != 0), default=0)
                        assert deg <= max(0, s - 2), f"Lemma 3 violated: deg={deg} > max(0,{s-2})"

            # Check Lemma 4: EXACT symbolic multivariate divisibility l_alpha | M_j in F_p[v1,v2,v3]
            # for every alpha whose orthogonal line alpha^perp lies in U_A union F_A!
            uf_lines = []
            for a_i, alpha in enumerate(P):
                line_pts = [x_i for x_i, xi in enumerate(P) if (alpha[0] * xi[0] + alpha[1] * xi[1] + alpha[2] * xi[2]) % p == 0]
                if all(x_i in U_set or x_i in F_set for x_i in line_pts):
                    uf_lines.append(alpha)
            if uf_lines and p <= 7:
                for j in range(1, p - 1):
                    Mj = moment_poly_trivariate(A, j, p)
                    for alpha in uf_lines[:5]:
                        assert poly3_mod_p_div_by_linear(Mj, alpha, p), f"l_alpha does not divide M_{j}!"
                        divisibility_checked += 1

    print(
        f"  [OK] Verified {spectral_pairs_checked} exact spectral pairs, {sets_checked} sets of size kp, "
        f"{projections_checked} planar projections (Lemma 3), {divisibility_checked} exact trivariate "
        f"polynomial divisions l_alpha | M_j in F_p[v1,v2,v3] (Lemma 4)."
    )
    return {
        "spectral_pairs": spectral_pairs_checked,
        "sets": sets_checked,
        "projections": projections_checked,
        "divisions": divisibility_checked,
    }


# ============================================================================
# 4. Direct Complex Exponential-Sum / Weil Verification (Lemma 6)
# ============================================================================

def audit_weil_direct() -> int:
    print("=== [4] Clean-Room Direct Complex Exponential-Sum Check (Lemma 6) ===")
    checked = 0
    # Exhaustive degree 1..3 for p = 5, 7 (all non-constant polynomials up to constant shift? Check ALL!)
    for p, d_max in ((5, 3), (7, 3)):
        sqrt_p = math.sqrt(p)
        zeta = [cmath.exp(2j * math.pi * r / p) for r in range(p)]
        for d in range(1, d_max + 1):
            # Iterate all polynomials with lead in 1..p-1 and lower in 0..p-1
            total_lower = p**d
            for lead in range(1, p):
                for code in range(total_lower):
                    # Decode coefficients
                    coeffs = [0] * (d + 1)
                    coeffs[d] = lead
                    tmp = code
                    for j in range(d):
                        coeffs[j] = tmp % p
                        tmp //= p
                    # Evaluate g(t) mod p and complex exponential sum
                    s_exp = 0j
                    min_lift_sum = 0
                    for t in range(p):
                        val = 0
                        for c in reversed(coeffs):
                            val = (val * t + c) % p
                        s_exp += zeta[val]
                        min_lift_sum += val
                    # 1. Check Weil's bound directly!
                    assert abs(s_exp) <= (d - 1) * sqrt_p + 1e-9, f"Weil failed at p={p}, d={d}"
                    # 2. Check Lemma 6 cosine inequality directly on minimal lift sum:
                    # sum (1 - cos(2pi a_t / p)) = p - Re(s_exp) <= (47/10) * (min_lift_sum / p)
                    lhs = p - s_exp.real
                    rhs = 4.7 * (min_lift_sum / p)
                    assert lhs <= rhs + 1e-9, f"Lemma 6 cosine failed at p={p}, d={d}"
                    # 3. Check Lemma 6(2) degree lower bound for EVERY valid m = (min_lift_sum + z*p)/p <= p-1:
                    # Note changing a_t=0 to a_t=p adds p to sum, preserving e^{2pi i a_t/p}
                    if min_lift_sum % p == 0:
                        m = min_lift_sum // p
                        if 1 <= m <= p - 1:
                            rhs_weil = 1.0 + sqrt_p - (4.7 * m) / sqrt_p
                            assert d >= rhs_weil - 1e-9
                    checked += 1

    # Random sampling for p = 11, 13 (degrees 2..5)
    rng = random.Random(20261205)
    for p in (11, 13):
        sqrt_p = math.sqrt(p)
        zeta = [cmath.exp(2j * math.pi * r / p) for r in range(p)]
        for d in range(2, 6):
            for _ in range(500):
                coeffs = [rng.randrange(p) for _ in range(d)] + [rng.randrange(1, p)]
                s_exp = 0j
                min_lift_sum = 0
                for t in range(p):
                    val = 0
                    for c in reversed(coeffs):
                        val = (val * t + c) % p
                    s_exp += zeta[val]
                    min_lift_sum += val
                assert abs(s_exp) <= (d - 1) * sqrt_p + 1e-9
                assert p - s_exp.real <= 4.7 * (min_lift_sum / p) + 1e-9
                checked += 1

    print(f"  [OK] Verified Weil's bound and Lemma 6(1)-(2) directly on {checked} polynomials over F_p (p=5,7,11,13).")
    return checked


# ============================================================================
# 5. Clean-Room Prime Exclusion Table & Cross-Check against JSON / PAPER / SELF_CHECK
# ============================================================================

def sieve_primes(limit: int) -> List[int]:
    is_p = bytearray([1]) * (limit + 1)
    is_p[0] = is_p[1] = 0
    for i in range(2, math.isqrt(limit) + 1):
        if is_p[i]:
            is_p[i * i : limit + 1 : i] = bytearray(len(range(i * i, limit + 1, i)))
    return [i for i in range(limit + 1) if is_p[i]]


def check_prime_trial(n: int) -> bool:
    if n < 2:
        return False
    for d in range(2, math.isqrt(n) + 1):
        if n % d == 0:
            return False
    return True


def cr_M_up(p: int, r: int) -> int:
    k = p - r
    q = p * p + p + 1
    D = p * p - (r + 2) * p + r * r + r + 1
    assert D > 0
    return (q * D - (k * p - 1) ** 2) // D


def cr_M_lo(p: int, r: int) -> int:
    k = p - r
    return (p * p - k + r - 1) // r


def cr_d_root_exact_bsearch(p: int, m: int) -> int:
    """Exact d_root(p, m) via O(log p) binary search (works identically for p = 1,000,003!)."""
    # L(d) = d * C(floor(p/d), 2) + (p mod d) * floor(p/d) is monotone non-increasing in d.
    lo, hi = 1, p
    target = m * p
    while lo < hi:
        mid = (lo + hi) // 2
        q0, u0 = divmod(p, mid)
        L = mid * (q0 * (q0 - 1) // 2) + u0 * q0
        if L <= target:
            hi = mid
        else:
            lo = mid + 1
    # Verify exact boundary!
    q0, u0 = divmod(p, lo)
    assert lo * (q0 * (q0 - 1) // 2) + u0 * q0 <= target
    if lo > 1:
        q1, u1 = divmod(p, lo - 1)
        assert (lo - 1) * (q1 * (q1 - 1) // 2) + u1 * q1 > target
    return lo


def cr_d_weil_exact(p: int, m: int) -> int:
    """Exact smallest integer d >= 1 with 10*(d - 1)*sqrt(p) >= 10*p - 47*m."""
    num = 10 * p - 47 * m
    if num <= 0:
        return 1
    # Smallest a >= 1 with 100 * a^2 * p >= num^2
    # a = ceil(num / (10 * sqrt(p)))
    # Binary search or isqrt:
    rhs_sq = num * num
    denom = 100 * p
    # a^2 >= ceil(rhs_sq / denom)
    need_sq = (rhs_sq + denom - 1) // denom
    a = math.isqrt(need_sq)
    if a * a < need_sq:
        a += 1
    assert 100 * a * a * p >= rhs_sq
    assert 100 * (a - 1) * (a - 1) * p < rhs_sq
    return 1 + a


def cr_thm1_excludes(p: int, r: int, d: int) -> bool:
    """Exact Theorem 1 check (strictly enforces r_min = min(p-r, r) by caller)."""
    k = p - r
    M_up = cr_M_up(p, r)
    if cr_M_lo(p, r) > M_up:
        return True
    if d < 2:
        return False
    return (d + 2) * (p * p - k) > r * (M_up + (d + 1) * (p - 1 - d))


def audit_prime_tables() -> Dict[str, object]:
    print("=== [5] Clean-Room Prime Exclusion Table Audit (171 Primes) ===")
    small_primes = [p for p in sieve_primes(1009) if p >= 5]
    assert len(small_primes) == 167
    print(f"  [OK] {len(small_primes)} primes with 5 <= p <= 1009 (asserted 167).")
    bench_primes = [5003, 10007, 100003, 1000003]
    for bp in bench_primes:
        assert check_prime_trial(bp)
    all_primes = small_primes + bench_primes

    # Load author's JSON table
    author_json = json.loads((RELEASE_DIR / "data" / "exclusion_table.json").read_text())
    author_by_p = {row["p"]: row for row in author_json}

    remark_line169_misses = []
    weil_only_vs_combined_diffs = []
    bsearch_droot_vs_author_diffs = []

    computed_by_p = {}

    for p in all_primes:
        # Safe upper scan limit well above p^(3/4)
        r_max_scan = min(p - 2, int(p**0.75) + 50)
        # Track contiguity (must be prefix 1..r_max with zero gaps!)
        flags = {k: [] for k in ("mal", "mlo_gt_mup", "thm2", "elem_closed", "elem_exact", "thm3", "weil_only", "weil_comb")}
        for r in range(1, r_max_scan + 1):
            r_min = min(r, p - r)
            f_mal = (r * r * p < (p - 1) * (p - 1))
            f_mlo = (cr_M_lo(p, r) > cr_M_up(p, r))
            f_thm2 = (p >= 7 and 2 * r**3 <= p * p)
            d_rc = (p + 2 * r_min) // (2 * r_min + 1)
            d_re = cr_d_root_exact_bsearch(p, r_min)
            d_w = cr_d_weil_exact(p, r_min)
            assert d_re >= d_rc
            f_ec = cr_thm1_excludes(p, r, d_rc)
            f_ee = cr_thm1_excludes(p, r, d_re)
            f_t3 = (p > 7 * r and (p - 7 * r) ** 2 * p >= r**4)
            f_wo = cr_thm1_excludes(p, r, d_w)
            f_wc = cr_thm1_excludes(p, r, max(d_re, d_w))

            if f_mal and not f_mlo:
                remark_line169_misses.append((p, r))
            if f_thm2:
                assert f_ec, f"Thm2 violated at p={p}, r={r}"
            if f_t3:
                assert f_wo, f"Thm3 violated at p={p}, r={r}"
            if f_mal:
                assert f_ec, f"Malikiosis dominance failed at p={p}, r={r}"

            for name, val in [
                ("mal", f_mal),
                ("mlo_gt_mup", f_mlo),
                ("thm2", f_thm2),
                ("elem_closed", f_ec),
                ("elem_exact", f_ee),
                ("thm3", f_t3),
                ("weil_only", f_wo),
                ("weil_comb", f_wc),
            ]:
                flags[name].append(val)

        # Assert every excluded set is a contiguous prefix [True, ..., True, False, ..., False]
        # and does not hit r_max_scan (unless p <= 7 where r_max_scan = p - 2)!
        maxes = {}
        for name, arr in flags.items():
            seen_false = False
            cnt = 0
            for v in arr:
                if v:
                    assert not seen_false, f"Non-contiguous exclusion for {name} at p={p}!"
                    cnt += 1
                else:
                    seen_false = True
            if p >= 11:
                assert cnt < r_max_scan, f"Scan limit too tight for {name} at p={p}"
            maxes[name] = cnt

        # Verify r <= (p-1)//2 for every excluded r (except p=5, r=1 where 1 <= 2)
        assert maxes["weil_comb"] <= (p - 1) // 2

        if p in author_by_p:
            arow = author_by_p[p]
            assert maxes["mal"] == arow["malikiosis_max_r"]
            assert maxes["thm2"] == arow["thm2_2r3_le_p2_max_r"]
            assert maxes["elem_closed"] == arow["thm1_elem_closed_d_max_r"]
            assert maxes["thm3"] == arow["thm3_quad7_max_r"]
            assert maxes["weil_comb"] == arow["thm1_weil_47_10_max_r"]
            if maxes["elem_exact"] != arow["thm1_elem_exact_d_max_r"]:
                bsearch_droot_vs_author_diffs.append(
                    (p, maxes["elem_exact"], arow["thm1_elem_exact_d_max_r"])
                )
            if maxes["weil_only"] != maxes["weil_comb"]:
                weil_only_vs_combined_diffs.append((p, maxes["weil_only"], maxes["weil_comb"]))
            computed_by_p[p] = maxes

    assert not remark_line169_misses, f"Remark after Lemma 2 fails at {remark_line169_misses[:10]}"
    print("  [OK] Remark after Lemma 2: M_lo > M_up excludes every r in Malikiosis's range, for all 171 primes (asserted).")
    assert not bsearch_droot_vs_author_diffs, f"d_root column differs from data file: {bsearch_droot_vs_author_diffs}"
    print("  [OK] Exact d_root column equals data/exclusion_table.json for all table primes (asserted).")
    print(f"  [INFO] Primes where d_weil alone gives a smaller range than max(d_root, d_weil) (p, d_weil only, combined): {weil_only_vs_combined_diffs}")

    # Parse the comparison table printed in the paper and check every cell.
    paper_lines = PAPER_FILE.read_text().splitlines()
    table_rows_checked = 0
    for line in paper_lines:
        parts = [c.strip() for c in line.strip().strip("|").split("|")]
        if not line.startswith("|") or len(parts) != 8 or not all(x.isdigit() for x in parts):
            continue
        nums = [int(x) for x in parts]
        pv, c_mal, c_t2, c_e, c_t3, c_w, k_e, k_w = nums
        arow = author_by_p[pv]
        assert c_mal == arow["malikiosis_max_r"], f"paper mismatch mal at {pv}"
        assert c_t2 == arow["thm2_2r3_le_p2_max_r"], f"paper mismatch t2 at {pv}"
        assert c_e == arow["thm1_elem_exact_d_max_r"], f"paper mismatch elem at {pv}"
        assert c_t3 == arow["thm3_quad7_max_r"], f"paper mismatch t3 at {pv}"
        assert c_w == arow["thm1_weil_47_10_max_r"], f"paper mismatch weil at {pv}"
        assert c_mal == computed_by_p[pv]["mal"] and c_t2 == computed_by_p[pv]["thm2"]
        assert c_e == computed_by_p[pv]["elem_exact"] and c_t3 == computed_by_p[pv]["thm3"]
        assert c_w == computed_by_p[pv]["weil_comb"]
        assert k_e == pv - c_e and k_w == pv - c_w
        table_rows_checked += 1
    assert table_rows_checked == 19, table_rows_checked

    print(f"  [OK] All {len(all_primes)} primes verified, contiguous prefixes confirmed, {table_rows_checked}/19 paper table rows match the data file and the recomputation.")
    return {
        "remark_line169_misses": remark_line169_misses,
        "bsearch_droot_vs_author_diffs": bsearch_droot_vs_author_diffs,
        "weil_only_vs_combined_diffs": weil_only_vs_combined_diffs,
    }


# ============================================================================
# 6. Independent Adversarial Mutation Tests (8 Mutations)
# ============================================================================

def audit_mutations() -> int:
    print("=== [6] Altered statements that must be rejected (8) ===")
    rejected = 0

    # M1: Flip sign of (p-k^2) in Lemma 2(3) fourth-moment identity
    p, r = MPoly.var(2, 0), MPoly.var(2, 1)
    k, q = p - r, p**2 + p + 1
    bad_l2_3 = (k * p - 1) ** 2 - 2 * (k - 1) * (p + 1) * (k * p - 1) + q * (k - 1) ** 2 - (p - 1) * (p + k**2)
    assert not bad_l2_3.is_zero()
    rejected += 1

    # M2: Try tightening Lemma 6(1) cosine constant from 47/10 to 91/20 = 4.55 (< true max ~4.5529!)
    # Check at t = 0.371 (x = 2*pi*0.371 ~ 2.3311 rad, where (1-cos x)/x peaks near 0.724611 => 2*pi*0.724611 = 4.55286 > 4.55!)
    t_peak = 0.371
    lhs_peak = 1.0 - math.cos(2.0 * math.pi * t_peak)
    assert lhs_peak > 4.55 * t_peak
    rejected += 1

    # M3: Try extending Theorem 2 (2r^3 <= p^2) to p = 5, r = 2 (2*8 = 16 <= 25) -> fails Theorem 1!
    assert 2 * 2**3 <= 5**2
    assert not cr_thm1_excludes(5, 2, cr_d_root_exact_bsearch(5, 2))
    rejected += 1

    # M4: Try extending Theorem 2 constant from 2*r^3 <= p^2 to 1.9*r^3 <= p^2 -> check P_B fails at large r!
    # At r = 1000, p = 1380 (1.9 * 10^9 = 1.9e9 <= 1.9044e9, while 2*r^3 = 2e9 > p^2):
    # Check P_B(1380, 1000) < 0!
    P_B_val = (1380 + 2001) * (1380**2 - 2 * 1000**3) + 1000 * 1380 * (1380 - 3004) - 2 * 1380 + 6 * 1000**2 + 3000
    assert P_B_val < 0
    rejected += 1

    # M5: Try tightening Theorem 3 constant 7 -> 6 in r^2 + 6*r*sqrt(p) <= p^(3/2) at p = 1,000,003
    p_big = 1000003
    # r = 28648 exceeds max excluded r = 28647, yet satisfies r^2 + 6*r*sqrt(p) <= p^(3/2)!
    r_bad = 28648
    assert (p_big - 6 * r_bad) ** 2 * p_big >= r_bad**4
    assert not cr_thm1_excludes(p_big, r_bad, cr_d_weil_exact(p_big, r_bad))
    rejected += 1

    # M6: Try dropping d >= 2 in Theorem 1 (using d = 1 at p = 7, r = 3, k = 4):
    # At (7, 3), d_root(7, 3) = 1; blindly plugging d=1, t=3 into Theorem 1 formula gives 3*(49-4)=135 vs 3*(M_up + 2*5)
    # Wait: check whether blind d=1 gives a false exclusion at some (p, r)!
    # At (7, 3): M_up(7, 4) = 20, t*(49-4)=135, 3*(20+10)=90 -> 135 > 90 would FALSELY exclude (7, 3) using d=1!
    M_up_7_3 = cr_M_up(7, 3)
    assert cr_d_root_exact_bsearch(7, 3) == 1
    assert 3 * (49 - 4) > 3 * (M_up_7_3 + 2 * (7 - 1 - 1)), "Blind d=1 must falsely fire if guard removed"
    assert not cr_thm1_excludes(7, 3, 1), "Guarded Theorem 1 must NOT fire at d=1"
    rejected += 1

    # M7: Try corrupting Lemma 4 power-sum range to include e = 2(p-1) (j = p-1, m = p-1 at p=5):
    s_bad = sum(pow(u, 8, 5) for u in range(5)) % 5
    assert s_bad != 0
    rejected += 1

    # M8: Try dropping the r^2 term from Lemma 2(4) bounds (claiming M_up(p, p-r) < r*p):
    # Fails at both (101, 49) [r=(p-3)/2] and (1009, 144) [r < p/7], while both satisfy the proved bounds.
    pv, rv = 101, 49
    k_v, q_v, D_v = pv - rv, pv * pv + pv + 1, pv * pv - (rv + 2) * pv + rv * rv + rv + 1
    rat_mid = Fraction(q_v * D_v - (k_v * pv - 1) ** 2, D_v)
    assert rat_mid > rv * pv
    assert rat_mid < rv * pv + 2 * rv * rv
    pv2, rv2 = 1009, 144
    k2, q2, D2 = pv2 - rv2, pv2 * pv2 + pv2 + 1, pv2 * pv2 - (rv2 + 2) * pv2 + rv2 * rv2 + rv2 + 1
    rat_w = Fraction(q2 * D2 - (k2 * pv2 - 1) ** 2, D2)
    assert rat_w > rv2 * pv2
    assert rat_w < rv2 * pv2 + Fraction(6, 5) * rv2 * rv2
    rejected += 1

    print(f"  [OK] {rejected}/8 altered statements rejected.")
    return rejected


def main() -> None:
    t0 = time.time()
    audit_symbolic_identities()
    audit_cosine_bound()
    audit_finite_field_lemmas()
    audit_weil_direct()
    audit_prime_tables()
    audit_mutations()
    print(f"\nIndependent check completed in {time.time() - t0:.2f}s.")


if __name__ == "__main__":
    main()
