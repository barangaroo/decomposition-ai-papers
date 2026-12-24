"""Exact checks for Laza's gamma family in diagonal form (six variables).

Coordinates (x0, x1, x2, u, v, w) = indices 0..5.  For a, b, c the cubic
  G(a,b,c) = x0 (a u^2 - b v^2 - c w^2) + u (x1^2 + x2^2) + v (x1^2 - x2^2) + 2 w x1 x2,
stored as the polarization of 6 G (integral entries):
  T033 = 2a, T044 = -2b, T055 = -2c, T113 = 2, T223 = 2, T114 = 2, T224 = -2, T125 = 2.

Checks:
 1. P(G(1,2,3)) != 0 (concise, apolar product rank 120) and P(G(-2,-2,1)) = 0
    (concise, exact product rank < 120).
 2. D(1,1,1) != 0 and D(2,2,2) = 2^26 D(1,1,1) (degree of homogeneity, see text).
    With q0 = x0 + u, the determinant of the projected flattening on the
    complement C (nonstable_lib) satisfies, at a = 1,
        det = kappa * b^8 c^8 (b + c + bc)^3
    at all 378 points (b, c) in Z_{>=0}^2 with b + c <= 26, for one nonzero
    integer kappa (printed).  Together with homogeneity of degree 26 (proved in
    the text) this is the polynomial identity det = kappa a^4 b^8 c^8 e2(a,b,c)^3.
 3. Control at (a,b,c) = (3,6,-2) (abc != 0, e2 = 0): P(G) = 0, the flattening
    determinant at q0 vanishes, and P(G + q0^3) != 0, so h(G,q0) != 0.
"""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

import sys
import time

from nonstable_lib import add_cube, det_bareiss, degree_ten_status, flattening_form


def gamma(a, b, c):
    return {(0, 3, 3): 2 * a, (0, 4, 4): -2 * b, (0, 5, 5): -2 * c,
            (1, 1, 3): 2, (2, 2, 3): 2, (1, 1, 4): 2, (2, 2, 4): -2, (1, 2, 5): 2}


Q0 = (1, 0, 0, 1, 0, 0)


def main():
    start = time.time()
    ess, r = degree_ten_status(gamma(1, 2, 3))
    assert ess == 6 and r == 120, (ess, r)
    print("ok: G(1,2,3) concise with apolar product rank 120, so P(G(1,2,3)) != 0")
    ess, r = degree_ten_status(gamma(-2, -2, 1))
    assert ess == 6 and r < 120, (ess, r)
    print(f"ok: G(-2,-2,1) concise with exact apolar product rank {r} < 120, so P = 0")

    _, M1 = flattening_form(gamma(1, 1, 1), Q0)
    _, M2 = flattening_form(gamma(2, 2, 2), Q0)
    d1, d2 = det_bareiss(M1), det_bareiss(M2)
    assert d1 != 0 and d2 == 2 ** 26 * d1
    print("ok: D(1,1,1) != 0 and D(2,2,2) = 2^26 D(1,1,1): homogeneity degree 26")
    kappa = None
    count = 0
    for b in range(27):
        for c in range(27 - b):
            _, M = flattening_form(gamma(1, b, c), Q0)
            d = det_bareiss(M)
            rhs = b ** 8 * c ** 8 * (b + c + b * c) ** 3
            if rhs != 0:
                assert d % rhs == 0, (b, c)
                if kappa is None:
                    kappa = d // rhs
                    assert kappa != 0
            if kappa is not None:
                assert d == kappa * rhs, (b, c, d)
            else:
                assert d == 0, (b, c, d)
            count += 1
    assert count == 378
    # recheck the points visited before kappa was fixed
    for b in range(27):
        for c in range(27 - b):
            if b ** 8 * c ** 8 * (b + c + b * c) ** 3 == 0:
                _, M = flattening_form(gamma(1, b, c), Q0)
                assert det_bareiss(M) == 0
    assert kappa == 2 ** 63, kappa
    print(f"ok: flattening determinant at q0 equals kappa*b^8 c^8 (b+c+bc)^3 at a=1 on all "
          f"378 grid points, kappa = 2^63")

    G = gamma(3, 6, -2)
    ess, r = degree_ten_status(G)
    assert ess == 6 and r < 120
    _, M = flattening_form(G, Q0)
    assert det_bareiss(M) == 0
    ess2, r2 = degree_ten_status(add_cube(G, Q0))
    assert ess2 == 6 and r2 == 120
    print("ok: control (3,6,-2): P = 0, flattening determinant 0 at q0, P(G + q0^3) != 0")
    print(f"ALL ASSERTIONS HOLD ({time.time() - start:.1f} s)")


if __name__ == "__main__":
    try:
        main()
    except AssertionError as exc:
        print("ASSERTION FAILED:", exc)
        sys.exit(1)
