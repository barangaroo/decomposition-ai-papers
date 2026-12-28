"""Stress tests: try to break the result. Every check asserts. Standard library only, exact arithmetic.

1. Independent recomputation: the interpolated coefficient arrays (interpolate.py) equal 4 times the
   directly expanded separation polynomials (expand.py), entry by entry (16 polynomials, 1056
   coefficients), and equal the expanded motion polynomials exactly (2 polynomials, 10 coefficients).
   The arrays are compared with the polynomials returned by expand.py itself, including their sizes.
2. Inequality (1) evaluated straight from its trigonometric definition at exact sample tilts, for
   both cuts and all four normals; equality at zero tilt and t = 0.
3. The point construction of Section 3, built exactly for sampled tilts of both signs, bottom
   heights including both extremes and both cuts: the point lies in the square, at or left of the end of
   the cut section, with coordinate sum at least c - Y - f(v).
4. The angle facts of Section 3.4 (opposite tilt signs only increase the projected sum).
5. Mutations: each corrupted input or weakened constant must be rejected.
6. Every program refuses to run under python -O.
"""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

import subprocess
import sys
from fractions import Fraction
from pathlib import Path

import interpolate as I
import expand as E
import motion as MO
import constants as CO
from qsqrt2 import F, SQ2, W, D, rot

HERE = Path(__file__).resolve().parent
MUTATIONS = []


def q(p, r):
    return F(Fraction(p, r))


def must_fail(label, thunk):
    try:
        thunk()
    except AssertionError:
        MUTATIONS.append(label)
        return
    raise AssertionError(f"mutation accepted: {label}")


# 1. Interpolation versus direct expansion ---------------------------------------------------------
def compare_routes():
    """Entry-by-entry comparison with every array size and the total count asserted."""
    arrays = I.all_arrays()
    n = 0
    nonzero = 0
    for name, cut in (("1/sqrt2", E.r), ("d", 2 * E.gap)):
        polys = E.separation_polys(cut)
        assert len(polys) == len(arrays[name]) == 8
        for r, (c, p) in enumerate(zip(arrays[name], polys)):
            assert len(c) == I.X_DEGREE + 1
            assert all(len(line) == I.Y_DEGREE[r] + 1 for line in c)
            assert all(0 <= k <= I.X_DEGREE and 0 <= l <= I.Y_DEGREE[r] for k, l in p.t), "degree mismatch"
            for k, line in enumerate(c):
                for l, v in enumerate(line):
                    a, b = p.t.get((k, l), (0, 0))
                    assert (v.a, v.b) == (4 * a, 4 * b), (name, r, k, l)
                    n += 1
            assert sum(1 for line in c for v in line if (v.a, v.b) != (0, 0)) == len(p.t)
            nonzero += len(p.t)
    motion_arrays, motion_polys = arrays["motion"], E.motion_polys()
    assert len(motion_arrays) == len(motion_polys) == 2
    for c, p in zip(motion_arrays, motion_polys):
        assert len(c) == 1 and len(c[0]) == 5
        assert all(l == 0 and 0 <= k <= 4 for k, l in p.t), "degree mismatch"
        for k, v in enumerate(c[0]):
            assert (v.a, v.b) == p.t.get((k, 0), (0, 0)), ("motion", k)
            n += 1
        nonzero += len(p.t)
    assert n == 1066 and nonzero == 994, (n, nonzero)
    return n


# 2. Inequality (1) from the definitions -----------------------------------------------------------
def h(c, s):
    return (c + s) / 2


def lhs1(cu, su, cv, sv, ct, st, lam, w=W, four=F(4)):
    hu, hv = h(cu, su), h(cv, sv)
    cd = cu * cv + su * sv                        # cos(u - v)
    sd = su * cv - cu * sv                        # sin(u - v)
    sd = sd if sd >= 0 else -sd
    B = q(1, 2) + h(cd, sd)
    Dd = w - hu - hv
    tan = sv / cv
    f = (1 - tan) * tan * (cv - lam)
    return B - Dd * st + ct * (cu + cv + hu + hv - four - f)


def check_inequality_1(K=16, four=F(4)):
    pts = [rot((SQ2 - 1) * q(i, K)) for i in range(K + 1)]
    count = 0
    lo = None
    for lam in (SQ2 / 2, D):
        for cu, su in pts:
            for cv, sv in pts:
                for ct, st in ((cu, su), (su, cu), (cv, sv), (sv, cv)):
                    val = lhs1(cu, su, cv, sv, ct, st, lam, four=four)
                    assert val >= 0, ("inequality (1) fails", float(cu), float(cv))
                    lo = val if lo is None or val < lo else lo
                    count += 1
        assert lhs1(F(1), F(0), F(1), F(0), F(1), F(0), lam, four=four) == 0   # equality case
    return count


# 3. The point construction of Section 3 ------------------------------------------------------------
def section_right_end(poly, eta):
    """Largest xi of the convex polygon at height eta (local coordinates)."""
    xs = []
    for (x1, y1), (x2, y2) in zip(poly, poly[1:] + poly[:1]):
        if (y1 - eta).sign() * (y2 - eta).sign() <= 0 and not (y1 == y2):
            xs.append(x1 + (eta - y1) * (x2 - x1) / (y2 - y1))
        elif y1 == eta:
            xs.append(x1)
    assert xs
    m = xs[0]
    for x in xs[1:]:
        m = x if x > m else m
    return m


def in_square(pt, c, s):
    """Point (local coordinates) lies in the closed unit square of tilt (c, s)."""
    x, y = pt
    a = c * x + s * y                             # coordinates in the square's own axes
    b = -s * x + c * y
    half = q(1, 2)
    return -half <= a <= half and -half <= b <= half


def check_points(K=12, upper=True):
    count = 0
    for i in range(K + 1):
        c, s0 = rot((SQ2 - 1) * q(i, K))
        H = (c + s0) / 2
        for sign in (1, -1):
            s = s0 * sign                         # signed sine; s0 >= 0 is the paper's s
            # vertices of the square rotated by the signed tilt, counterclockwise
            poly = [(c * x - s * y, s * x + c * y) for x, y in
                    ((q(1, 2), q(-1, 2)), (q(1, 2), q(1, 2)), (q(-1, 2), q(1, 2)), (q(-1, 2), q(-1, 2)))]
            top_height = W - c - s0               # Y <= w - c - s0 < W - c - s0; the limit is tested too
            for Y in (F(0), top_height / 3, top_height / 2, top_height):
                for lam in (SQ2 / 2, D):
                    tan = s0 / c
                    f = (1 - tan) * tan * (c - lam)
                    assert F(0) <= lam - Y <= c          # lambda - Y > 0 strictly off the limiting height
                    assert Y == top_height or lam - Y > 0
                    eta = lam - Y - H              # cut height in local coordinates
                    end = section_right_end(poly, eta)
                    if i == 0:
                        p = (q(1, 2), q(1, 2))
                    elif sign == 1:               # tilt +v: the upper vertex
                        p = ((c - s0) / 2, H)
                    else:                          # tilt -v: along the upper edge from the rightmost vertex
                        b = tan * (c + Y - lam)
                        assert F(0) <= b <= s0 <= c
                        if upper:
                            p = (H - b, (c - s0) / 2 + tan * b)
                        else:                      # mutation: the cut endpoint on the lower edge
                            p = (end, eta)
                    assert in_square(p, c, s), "point outside the square"
                    assert p[0] <= end, "point beyond the end of the cut"
                    assert p[0] + p[1] >= c - Y - f, "coordinate sum too small"
                    count += 1
    return count


# 4. Angle facts of Section 3.4 -----------------------------------------------------------------------
def check_angles(K=12):
    pts = [rot((SQ2 - 1) * q(i, K)) for i in range(K + 1)]
    n = 0
    for cu, su in pts:
        for cv, sv in pts:
            plus = h(cu * cv - su * sv, su * cv + cu * sv)
            d = su * cv - cu * sv
            minus = h(cu * cv + su * sv, d if d >= 0 else -d)
            assert plus >= minus                  # h(u+v) >= h(|u-v|)
            Dd = W - h(cu, su) - h(cv, sv)
            assert Dd < 1                          # vertical centre gap below one
            n += 1
    return n


def main():
    n1 = compare_routes()
    print(f"interpolation = 4 x direct expansion on 1056 separation coefficients, = direct expansion on 10 motion coefficients ({n1} in all)")
    n2 = check_inequality_1()
    print(f"inequality (1) from its definition: {n2} exact evaluations nonnegative, equality at zero tilt for both cuts")
    n3 = check_points()
    print(f"Section 3 points: {n3} exact constructions satisfy the three conditions")
    n4 = check_angles()
    print(f"Section 3.4 angle facts: {n4} tilt pairs")

    # Positive controls: the intact inputs pass the checks that the mutations below must fail.
    assert MO.CENTRES == [(q(-3, 2), D), (q(-1, 2), F(0)), (q(1, 2), F(0)), (q(3, 2), D)]   # Proposition 7
    MO.run(8)
    check_points(K=6)
    check_inequality_1(K=2)
    I.certify(I.coefficients_1d(lambda X: I.motion_value(X, 0), 4))
    E.motion()
    E.separation(E.r)

    # 5. Mutations
    must_fail("cut height 0 in (4), interpolation",
              lambda: [I.certify(I.coefficients_2d(lambda X, Y: I.pair_value(X, Y, r, I.R(0)), 10, I.Y_DEGREE[r]))
                       for r in range(8)])
    must_fail("cut height 0 in (4), direct expansion",
              lambda: E.separation(E.P.const(0)))
    must_fail("outer squares not raised (d = 0) in the first motion polynomial",
              lambda: I.certify(I.coefficients_1d(lambda X: I.motion_value(X, 0, I.W, I.R(0)), 4)))
    must_fail("narrower corridor 3(sqrt2-1) in the motion polynomials",
              lambda: E.motion(width=3 * (E.r - 1)))
    must_fail("one grid value off by one",
              lambda: I.coefficients_2d(lambda X, Y: I.pair_value(X, Y, 0, I.SQ2) + (1 if (X, Y) == (3, 2) else 0),
                                        10, I.Y_DEGREE[0]))
    must_fail("degree bound in y lowered by one",
              lambda: I.coefficients_2d(lambda X, Y: I.pair_value(X, Y, 2, I.SQ2), 10, I.Y_DEGREE[2] - 1))
    must_fail("constant 4 raised to 4.01 in (1)", lambda: check_inequality_1(K=2, four=q(401, 100)))
    must_fail("Section 3 point taken on the lower edge", lambda: check_points(K=6, upper=False))
    must_fail("corridor narrowed by 1/10^6 for the staircase", lambda: MO.run(8, width=W - q(1, 10 ** 6)))
    flat = [(q(-3, 2), F(0)), (q(-1, 2), F(0)), (q(1, 2), F(0)), (q(3, 2), F(0))]
    must_fail("one central square deleted from the staircase", lambda: MO.run(8, centres=MO.CENTRES[:1] + MO.CENTRES[2:]))
    must_fail("staircase flattened (all four squares on the floor)", lambda: MO.run(8, centres=flat))
    def bad_constants():
        for name, ok in CO.facts(w=W - q(1, 1000)):
            assert ok, name
    must_fail("W lowered by 1/1000 in the constant facts", bad_constants)
    print(f"{len(MUTATIONS)} mutations rejected: " + "; ".join(MUTATIONS))

    # 6. -O refusal
    progs = sorted(p.name for p in HERE.glob("*.py"))
    for name in progs:
        r = subprocess.run([sys.executable, "-O", name], cwd=HERE, capture_output=True, text=True)
        assert r.returncode != 0 and "Verification requires assertions" in r.stderr, name
    print(f"STRESS OK: routes agree on {n1} coefficients, (1) at {n2} exact evaluations, {n3} point constructions, "
          f"{n4} angle pairs, {len(MUTATIONS)} mutations rejected, {len(progs)} -O refusals")


if __name__ == "__main__":
    main()
