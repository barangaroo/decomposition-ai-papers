#!/usr/bin/env python3
"""
Zero-float exact integer certifier of the FINITE STEP in the proof that every centrally
symmetric convex body K = -K in R^4 has c(K) <= c_pm(K) <= 46 (23 antipodal direction pairs).

It checks only the finite step: the reduced inequality on the parameter box (Section 7.1 of the
paper), the symmetry group and direction set used to reach it (Lemma 4), and the exact numbers
behind the split at R = 37/20. It does NOT check the reduction itself (Proposition 1, Lemmas 1-3),
which is proved in the paper and in Lean.

Uses ONLY Python standard library arbitrary-precision integers (ZERO floats,
ZERO trigonometry, ZERO external libraries in the proof verification).

Checks performed:
  [Check 1] Exact Q(sqrt(5)) verification of the icosahedral group I_h (order 120),
            V_ico (12), V_dodec (20), U_46 (46 distinct symmetric unit directions
            with (c0, s0) = (161/289, 240/289)), and the 3-step reduction of S^2
            to the right spherical triangle Delta_{I_h}.
  [Check 2] Split at 37/20: exact integer check that 3R^4 - 15R^2 + 16 < 0 at R^2 = 3
            and at R = 37/20 (so the cone of Lemma 3 does not cut the ball on
            (sqrt 3, 1.85]) and that (37/20)^2 > 3 (so k(R) > 0 on [1.85, 2]).
  [Check 3] Zero-float fixed-point integer interval certification (scale S = 10^15)
            over the entire compact domain (R, eta, p, q) in [1, 2] x [0, 1]^3,
            proving min(mu_1, mu_2, mu_3) <= 985/1000 < 1 with tau > 0 on every
            box and verifying exact 4D partition volume sum == S^4.
"""

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

import math
import platform
import sys
import time

# ==============================================================================
# PART 0: ZERO-FLOAT EXACT INTEGER INTERVAL ARITHMETIC (SCALE S = 10^15)
# ==============================================================================
S = 10**15
ONE = (S, S)


def i_const_rat(num: int, den: int):
    """Exact interval enclosure [floor(num*S/den), ceil(num*S/den)] of num / den."""
    assert den > 0
    lo = (num * S) // den
    hi = (num * S + den - 1) // den
    assert lo <= hi
    return (lo, hi)


def i_add(a, b):
    return (a[0] + b[0], a[1] + b[1])


def i_sub(a, b):
    return (a[0] - b[1], a[1] - b[0])


def i_abs(a):
    if a[0] >= 0:
        return a
    if a[1] <= 0:
        return (-a[1], -a[0])
    return (0, max(-a[0], a[1]))


def i_mul(a, b):
    p0 = a[0] * b[0]
    p1 = a[0] * b[1]
    p2 = a[1] * b[0]
    p3 = a[1] * b[1]
    lo = min(p0, p1, p2, p3) // S
    hi = (max(p0, p1, p2, p3) + S - 1) // S
    return (lo, hi)


def i_sqr(a):
    if a[0] <= 0 <= a[1]:
        m = max(-a[0], a[1])
        return (0, (m * m + S - 1) // S)
    s0 = a[0] * a[0]
    s1 = a[1] * a[1]
    if s0 > s1:
        s0, s1 = s1, s0
    return (s0 // S, (s1 + S - 1) // S)


def i_sqrt(a):
    assert a[0] >= 0, f"i_sqrt negative lower bound: {a}"
    lo = math.isqrt(a[0] * S)
    hi_sq = a[1] * S
    hi = math.isqrt(hi_sq)
    if hi * hi < hi_sq:
        hi += 1
    assert lo * lo <= a[0] * S and hi * hi >= a[1] * S
    return (lo, hi)


def i_div_pos(a, b):
    assert b[0] > 0, f"i_div_pos non-positive denominator: {b}"
    q_los = [(x * S) // y for x in a for y in b]
    q_his = [(x * S + y - 1) // y for x in a for y in b]
    return (min(q_los), max(q_his))


def i_min(a, b):
    return (min(a[0], b[0]), min(a[1], b[1]))


# ==============================================================================
# PART 1: EXACT Q(sqrt(5)) VERIFICATION OF I_h, V_ico, V_dodec, U_46, Delta_{I_h}
# ==============================================================================
class QSqrt5:
    """Exact element (p + q*sqrt(5)) / d of Q(sqrt(5)) with integer p, q, d > 0."""
    __slots__ = ("p", "q", "d")

    def __init__(self, p: int, q: int = 0, d: int = 1):
        assert d != 0
        if d < 0:
            p, q, d = -p, -q, -d
        g = math.gcd(math.gcd(abs(p), abs(q)), d)
        self.p = p // g
        self.q = q // g
        self.d = d // g

    def __add__(self, o):
        return QSqrt5(self.p * o.d + o.p * self.d, self.q * o.d + o.q * self.d, self.d * o.d)

    def __sub__(self, o):
        return QSqrt5(self.p * o.d - o.p * self.d, self.q * o.d - o.q * self.d, self.d * o.d)

    def __neg__(self):
        return QSqrt5(-self.p, -self.q, self.d)

    def __mul__(self, o):
        return QSqrt5(self.p * o.p + 5 * self.q * o.q, self.p * o.q + self.q * o.p, self.d * o.d)

    def __truediv__(self, o):
        norm = o.p * o.p - 5 * o.q * o.q
        assert norm != 0
        return self * QSqrt5(o.p * o.d, -o.q * o.d, norm)

    def __eq__(self, o):
        return self.p == o.p and self.q == o.q and self.d == o.d

    def __hash__(self):
        return hash((self.p, self.q, self.d))

    def is_zero(self):
        return self.p == 0 and self.q == 0

    def is_pos(self):
        if self.p >= 0 and self.q >= 0:
            return self.p > 0 or self.q > 0
        if self.p <= 0 and self.q <= 0:
            return False
        if self.p > 0:
            return self.p * self.p > 5 * self.q * self.q
        return 5 * self.q * self.q > self.p * self.p


def verify_Ih_and_U46_exact(c0_num: int, s0_num: int, den: int):
    """Verify I_h (order 120), U_46 (46 distinct symmetric unit vectors), and Delta_{I_h}."""
    assert c0_num > 0 and s0_num > 0 and den > 0
    assert c0_num * c0_num + s0_num * s0_num == den * den

    Z = QSqrt5(0)
    U = QSqrt5(1)
    TWO = QSqrt5(2)
    PHI = QSqrt5(1, 1, 2)       # (1 + sqrt(5)) / 2
    PHII = QSqrt5(-1, 1, 2)     # (sqrt(5) - 1) / 2 = phi^{-1}
    assert PHI * PHII == U and PHI * PHI == PHI + U

    def dot(u, v):
        return u[0] * v[0] + u[1] * v[1] + u[2] * v[2]

    def vadd(u, v):
        return (u[0] + v[0], u[1] + v[1], u[2] + v[2])

    def vsub(u, v):
        return (u[0] - v[0], u[1] - v[1], u[2] - v[2])

    def vscale(c, u):
        return (c * u[0], c * u[1], c * u[2])

    def reflect(n, x):
        coeff = (TWO * dot(n, x)) / dot(n, n)
        return vsub(x, vscale(coeff, n))

    # V_ico (12 rays of norm^2 = phi + 2), closed under negation
    V_ico = set()
    for s1 in (U, -U):
        for s2 in (U, -U):
            V_ico.add((Z, s1, s2 * PHI))
            V_ico.add((s2 * PHI, Z, s1))
            V_ico.add((s1, s2 * PHI, Z))
    assert len(V_ico) == 12
    for v in V_ico:
        assert dot(v, v) == PHI + TWO
        assert vscale(-U, v) in V_ico

    # V_dodec (20 rays of norm^2 = 3), closed under negation
    V_dodec = set()
    for s1 in (U, -U):
        for s2 in (U, -U):
            for s3 in (U, -U):
                V_dodec.add((s1, s2, s3))
    for s1 in (U, -U):
        for s2 in (U, -U):
            V_dodec.add((Z, s1 * PHI, s2 * PHII))
            V_dodec.add((s2 * PHII, Z, s1 * PHI))
            V_dodec.add((s1 * PHI, s2 * PHII, Z))
    assert len(V_dodec) == 20
    for v in V_dodec:
        assert dot(v, v) == QSqrt5(3)
        assert vscale(-U, v) in V_dodec

    # Check U_46 has exactly 46 distinct centrally symmetric unit directions:
    # 2 polar (+/- e_1) + 24 mid-latitude (+/- (c0, s0 * v/||v||)) + 20 equatorial ((0, w/||w||))
    # Disjointness is immediate from first coordinate in {+1, -1}, {+c0, -c0}, {0},
    # since 0 < c0 < 1, and each subset is closed under negation (12+12=24, 20, 2 => 46 = 23 pairs).
    assert 0 < c0_num < den
    assert 2 + 2 * len(V_ico) + len(V_dodec) == 46

    # Canonical fundamental triangle vertices
    v5 = (Z, U, PHI)                       # ||v5||^2 = phi + 2
    v5p = (U, PHI, Z)                      # adjacent V_ico vertex
    v3 = (U, U, U)                         # ||v3||^2 = 3
    v3p = (Z, PHI, PHII)                   # adjacent V_dodec vertex
    v2 = (PHII / TWO, PHI / TWO, U / TWO)  # EXACT unit vector
    assert v5 in V_ico and v5p in V_ico
    assert v3 in V_dodec and v3p in V_dodec
    assert dot(v2, v2) == U
    assert vadd(v5, v5p) == vscale(TWO * PHI, v2)
    assert vadd(v3, v3p) == vscale(TWO * PHI, v2)

    # Orthonormal basis (e_x, e_y, e_z)
    e_x = v2
    e_y = vscale(U / TWO, vsub(v5, v5p))
    e_z = vscale(PHI / TWO, vsub(v3, v3p))
    assert dot(e_x, e_x) == U and dot(e_y, e_y) == U and dot(e_z, e_z) == U
    assert dot(e_x, e_y).is_zero() and dot(e_x, e_z).is_zero() and dot(e_y, e_z).is_zero()

    # Coordinates of v5, v3 in (e_x, e_y, e_z)
    assert v5 == vadd(vscale(PHI, e_x), e_y)
    assert v3 == vadd(vscale(PHI, e_x), vscale(PHII, e_z))

    # Wall 3 inward normal n3 = e_x - phi*e_y - phi^2*e_z
    n3 = vsub(vsub(e_x, vscale(PHI, e_y)), vscale(PHI * PHI, e_z))
    assert dot(n3, v5).is_zero() and dot(n3, v3).is_zero() and dot(n3, v2) == U
    assert dot(n3, n3) == QSqrt5(4) * PHI * PHI

    # Generate Coxeter group I_h from the 3 wall reflections
    basis = [(U, Z, Z), (Z, U, Z), (Z, Z, U)]

    def refl_mat(n):
        cols = [reflect(n, b) for b in basis]
        return tuple(tuple(cols[j][i] for j in range(3)) for i in range(3))

    def mat_mul(A, B):
        return tuple(
            tuple(A[i][0] * B[0][j] + A[i][1] * B[1][j] + A[i][2] * B[2][j] for j in range(3))
            for i in range(3)
        )

    def mat_vec(A, v):
        return (
            A[0][0] * v[0] + A[0][1] * v[1] + A[0][2] * v[2],
            A[1][0] * v[0] + A[1][1] * v[1] + A[1][2] * v[2],
            A[2][0] * v[0] + A[2][1] * v[1] + A[2][2] * v[2],
        )

    gens = [refl_mat(e_y), refl_mat(e_z), refl_mat(n3)]
    I3 = ((U, Z, Z), (Z, U, Z), (Z, Z, U))
    for G in gens:
        assert mat_mul(G, G) == I3
        GT = tuple(tuple(G[j][i] for j in range(3)) for i in range(3))
        assert mat_mul(GT, G) == I3
        assert {mat_vec(G, v) for v in V_ico} == V_ico
        assert {mat_vec(G, v) for v in V_dodec} == V_dodec

    group = {I3}
    frontier = [I3]
    while frontier:
        cur = frontier.pop()
        for g in gens:
            nxt = mat_mul(g, cur)
            if nxt not in group:
                group.add(nxt)
                frontier.append(nxt)
    assert len(group) == 120

    # Transitivity on V_ico and Stab(v5) transitivity on the 5 closest V_dodec vertices
    assert {mat_vec(g, v5) for g in group} == V_ico
    stab_v5 = [g for g in group if mat_vec(g, v5) == v5]
    assert len(stab_v5) == 10
    dodec_near_v5 = {w for w in V_dodec if dot(w, v5) == PHI * PHI}
    assert len(dodec_near_v5) == 5
    for w in V_dodec - dodec_near_v5:
        assert (PHI * PHI - dot(w, v5)).is_pos()
    assert {mat_vec(g, v3) for g in stab_v5} == dodec_near_v5

    # Stabilizer of (v5, v3) contains reflection r3 = gens[2], swapping v5p/v3p into V_ico/dodec_near_v5
    r3 = gens[2]
    assert mat_vec(r3, v5) == v5 and mat_vec(r3, v3) == v3
    assert mat_vec(r3, n3) == vscale(-U, n3)
    assert v5p in V_ico and mat_vec(r3, v5p) in V_ico and mat_vec(r3, v5p) != v5p
    assert v3p in dodec_near_v5 and mat_vec(r3, v3p) in dodec_near_v5 and mat_vec(r3, v3p) != v3p
    return True


def verify_split_exact(a: int = 37, b: int = 20):
    """Exact integer check of the split at R_split = a/b (default 37/20 = 1.85)."""
    # On u = R^2 in [3, (a/b)^2], P(u) = 3u^2 - 15u + 16 is convex (leading coeff 3 > 0),
    # so P(u) < 0 on [3, (a/b)^2] iff P(3) < 0 and P((a/b)^2) < 0.
    assert 3 * 9 - 15 * 3 + 16 == -2 < 0
    # P(a^2 / b^2) * b^4 = 3 * a^4 - 15 * a^2 * b^2 + 16 * b^4
    p_at_split = 3 * a**4 - 15 * a**2 * b**2 + 16 * b**4
    assert p_at_split < 0, f"P at the split is not negative: {p_at_split}"
    if (a, b) == (37, 20):
        assert p_at_split == -31517
    # (a/b)^2 > 3 strictly, so k(R) > 0 above the split
    assert a * a > 3 * b * b
    return True


# ==============================================================================
# PART 2: ZERO-FLOAT EXACT INTEGER INTERVAL CERTIFIER FOR U_46
# ==============================================================================
def build_constants():
    S5 = i_sqrt(i_const_rat(5, 1))
    PHI = i_div_pos(i_add(ONE, S5), i_const_rat(2, 1))
    PHII = i_div_pos(i_sub(S5, ONE), i_const_rat(2, 1))
    PHII2 = i_sub(i_const_rat(2, 1), PHI)
    AP = i_div_pos(ONE, i_sqrt(i_add(PHI, i_const_rat(2, 1))))
    A = i_mul(PHI, AP)
    S3 = i_sqrt(i_const_rat(3, 1))
    BP = i_div_pos(PHII, S3)
    B = i_div_pos(PHI, S3)
    return {"PHII": PHII, "PHII2": PHII2, "A": A, "AP": AP, "B": B, "BP": BP}


def k_exact_interval(R_lo: int, R_hi: int):
    """Exact interval for k(R) = (R^2 - 3)/sqrt(R^2 - 1), valid for R_lo >= 1.85 > sqrt(3).
    Uses exact strict monotonicity dk/dR = R/sqrt(R^2-1) + 2R/(R^2-1)^{3/2} > 0."""
    assert R_lo * R_lo > 3 * S * S
    def k_at(R_int):
        R_iv = (R_int, R_int)
        R2 = i_sqr(R_iv)
        num = i_sub(R2, i_const_rat(3, 1))
        den = i_sqrt(i_sub(R2, ONE))
        return i_div_pos(num, den)
    k0 = k_at(R_lo)
    k1 = k_at(R_hi)
    assert k0[0] > 0
    return (k0[0], k1[1])


def mu_SR_upper(p0_iv, pp_iv, R_iv, sR_iv):
    """Guaranteed upper bound (in fixed-point S) on mu_{S_R}(p0, pp)."""
    assert p0_iv[0] >= 0 and pp_iv[0] >= 0 and R_iv[0] >= S
    # Unconditional Euclidean ball upper bound sqrt(p0^2 + pp^2)
    ball_sq_hi = (p0_iv[1] * p0_iv[1] + pp_iv[1] * pp_iv[1] + S - 1) // S
    ball_hi = i_sqrt((0, ball_sq_hi))[1]

    # Cone branch valid whenever sR * p0 >= pp holds on the entire box
    if sR_iv[0] * p0_iv[0] >= pp_iv[1] * S:
        num_hi = p0_iv[1] + (sR_iv[1] * pp_iv[1] + S - 1) // S
        cone_hi = (num_hi * S + R_iv[0] - 1) // R_iv[0]
        return min(ball_hi, cone_hi)
    return ball_hi


def certify_U46(c0_num: int, s0_num: int, den: int, target_num: int, target_den: int):
    """Certify min(mu_1, mu_2, mu_3) <= target_num / target_den < 1 on [1, 2] x [0, 1]^3."""
    assert c0_num * c0_num + s0_num * s0_num == den * den
    assert 0 < target_num < target_den

    C = build_constants()
    C0 = i_const_rat(c0_num, den)
    S0 = i_const_rat(s0_num, den)
    INV_S0 = i_const_rat(den, s0_num)
    TARGET = (target_num * S) // target_den

    # Exact rational split R_split = 37/20 = 1.85 (divides S = 10^15 evenly!)
    assert (37 * S) % 20 == 0
    R_SPLIT = (37 * S) // 20
    assert R_SPLIT * R_SPLIT > 3 * S * S

    def check_box(R_iv, eta_iv, p_iv, q_iv, use_cone: bool):
        R2_iv = i_sqr(R_iv)
        assert R2_iv[1] >= S
        R2m1 = (max(0, R2_iv[0] - S), R2_iv[1] - S)
        sR_iv = i_sqrt(R2m1)
        s_iv = i_mul(eta_iv, sR_iv)

        denom_ball = i_sqrt(i_add(ONE, i_sqr(s_iv)))
        r_ball = i_div_pos(R_iv, denom_ball)

        if use_cone:
            k_iv = k_exact_interval(R_iv[0], R_iv[1])
            r_cone = i_div_pos(R_iv, i_add(s_iv, k_iv))
            r_iv = i_min(r_ball, r_cone)
        else:
            r_iv = r_ball

        # Polar-cap exclusion: if r_hi < 1, entire box has r < 1 (illuminated by -e_1)
        if r_iv[1] < S:
            return (True, 0, 0)

        # Restrict to points in the box with r >= 1
        r_clamped = (max(r_iv[0], S), r_iv[1])
        t_iv = i_mul(s_iv, r_clamped)

        # Exact tangent-plane parametrization of Delta_{I_h}:
        #   y0 = phi^{-1} * p,  z0 = phi^{-2} * (1 - p) * q,  N = sqrt(1 + y0^2 + z0^2) >= 1
        y0_iv = i_mul(C["PHII"], p_iv)
        z0_iv = i_mul(C["PHII2"], i_mul(i_sub(ONE, p_iv), q_iv))
        nrm = i_sqrt(i_add(ONE, i_add(i_sqr(y0_iv), i_sqr(z0_iv))))
        assert nrm[0] >= S

        alpha_iv = i_div_pos(i_add(C["A"], i_mul(C["AP"], y0_iv)), nrm)
        beta_iv = i_div_pos(i_add(C["B"], i_mul(C["BP"], z0_iv)), nrm)
        assert alpha_iv[0] > 0 and alpha_iv[0] <= S
        assert beta_iv[0] > 0 and beta_iv[0] <= S
        alpha_iv = (alpha_iv[0], min(alpha_iv[1], S))
        beta_iv = (beta_iv[0], min(beta_iv[1], S))

        sin5_sq = i_sub(ONE, i_sqr(alpha_iv))
        assert sin5_sq[1] >= 0
        sin5_iv = i_sqrt((max(0, sin5_sq[0]), sin5_sq[1]))

        sin3_sq = i_sub(ONE, i_sqr(beta_iv))
        assert sin3_sq[1] >= 0
        sin3_iv = i_sqrt((max(0, sin3_sq[0]), sin3_sq[1]))

        r_sin5 = i_mul(r_clamped, sin5_iv)
        r_sin3 = i_mul(r_clamped, sin3_iv)

        # Witness 1 (Dodecahedral equatorial, tau_dod = r * beta >= beta_lo > 0)
        u1 = mu_SR_upper(t_iv, r_sin3, R_iv, sR_iv)
        if u1 <= TARGET:
            return (True, u1, 1)

        # Shared exact cancellation term D = s0 * t - c0 * r * alpha
        D_iv = i_sub(i_mul(S0, t_iv), i_mul(C0, i_mul(r_clamped, alpha_iv)))
        absD_iv = i_abs(D_iv)

        # Witness 2 (Icosahedral ball-projection, tau_B = c0*t + s0*r*alpha >= s0*alpha_lo > 0)
        p0_2 = i_mul(S0, absD_iv)
        pp_2 = i_sqrt(i_add(i_mul(i_sqr(C0), i_sqr(D_iv)), i_sqr(r_sin5)))
        u2 = mu_SR_upper(p0_2, pp_2, R_iv, sR_iv)
        if u2 <= TARGET:
            return (True, u2, 2)

        # Witness 3 (Icosahedral equator-projection, tau_P = r * alpha / s0 > 0)
        p0_3 = i_mul(INV_S0, absD_iv)
        u3 = mu_SR_upper(p0_3, r_sin5, R_iv, sR_iv)
        if u3 <= TARGET:
            return (True, u3, 3)

        return (False, min(u1, u2, u3), -1)

    stack = [
        ((S, R_SPLIT), (0, S), (0, S), (0, S), False),
        ((R_SPLIT, 2 * S), (0, S), (0, S), (0, S), True),
    ]

    certified_boxes = 0
    witness_counts = {0: 0, 1: 0, 2: 0, 3: 0}
    max_cert_mu = 0
    total_vol = 0
    t0 = time.perf_counter()

    while stack:
        R_iv, eta_iv, p_iv, q_iv, use_cone = stack.pop()
        ok, u_hi, wid = check_box(R_iv, eta_iv, p_iv, q_iv, use_cone)
        if ok:
            certified_boxes += 1
            witness_counts[wid] += 1
            if u_hi > max_cert_mu:
                max_cert_mu = u_hi
            total_vol += (
                (R_iv[1] - R_iv[0])
                * (eta_iv[1] - eta_iv[0])
                * (p_iv[1] - p_iv[0])
                * (q_iv[1] - q_iv[0])
            )
            continue

        ivs = [R_iv, eta_iv, p_iv, q_iv]
        widths = [iv[1] - iv[0] for iv in ivs]
        dim = max(range(4), key=lambda i: widths[i])
        iv = ivs[dim]
        assert iv[1] - iv[0] >= 2, f"Box collapsed without certifying: {ivs}"
        mid = (iv[0] + iv[1]) // 2
        b1 = list(ivs); b1[dim] = (iv[0], mid)
        b2 = list(ivs); b2[dim] = (mid, iv[1])
        stack.append((*b1, use_cone))
        stack.append((*b2, use_cone))

    elapsed = time.perf_counter() - t0
    # Exact 4D volume conservation: proves ZERO boxes were lost or omitted!
    assert total_vol == S**4, f"Volume mismatch: {total_vol} != {S**4}"
    assert max_cert_mu <= TARGET < S
    return {
        "ok": True,
        "boxes": certified_boxes,
        "witness_counts": witness_counts,
        "max_cert_mu_int": max_cert_mu,
        "max_cert_mu_str": f"{max_cert_mu // S}.{max_cert_mu % S:015d}",
        "exact_volume_match": True,
        "elapsed": elapsed,
    }


def main():
    print(f"Environment: Python {sys.version.split()[0]} on {platform.platform()} ({platform.machine()})")
    t_start = time.perf_counter()

    c0_num, s0_num, den = 161, 240, 289
    t1 = time.perf_counter()
    verify_Ih_and_U46_exact(c0_num, s0_num, den)
    print(f"[PASS Check 1] Exact Q(sqrt(5)) I_h (order 120), U_46 (c0={c0_num}/{den}, s0={s0_num}/{den}), and Delta_{{I_h}} ({time.perf_counter()-t1:.3f}s)")

    t2 = time.perf_counter()
    verify_split_exact()
    print(f"[PASS Check 2] Split at 37/20: exact sign of 3R^4 - 15R^2 + 16 and (37/20)^2 > 3 ({time.perf_counter()-t2:.4f}s)")

    res99 = certify_U46(c0_num, s0_num, den, 99, 100)
    print(
        f"[PASS Check 3a] Zero-float certification (target <= 0.990): "
        f"boxes={res99['boxes']}, max_mu={res99['max_cert_mu_str']} < 1, "
        f"witnesses={res99['witness_counts']}, vol==S^4, time={res99['elapsed']:.3f}s"
    )

    res985 = certify_U46(c0_num, s0_num, den, 985, 1000)
    print(
        f"[PASS Check 3b] Zero-float certification (target <= 0.985): "
        f"boxes={res985['boxes']}, max_mu={res985['max_cert_mu_str']} < 1, "
        f"witnesses={res985['witness_counts']}, vol==S^4, time={res985['elapsed']:.3f}s"
    )

    print(f"\nALL EXACT CHECKS PASSED in {time.perf_counter()-t_start:.3f}s (ZERO floats used in certification).")


if __name__ == "__main__":
    main()
