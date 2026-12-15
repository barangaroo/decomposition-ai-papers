"""Computational observation 18 (numerical, not a proof): exact counts at inflation roots against the
asymptotic equivalents of Theorem 4 and the refined two-term expansion of Remark 15.
Exact integers come from formulas.py; the comparison uses 50-digit decimal arithmetic.
Asserted: (i) G/(equivalent in H) increases with p along the tested roots and stays in (0,1);
(ii) the refined expansion has relative error below 1e-5 for H >= 19 and below 1e-15 for H >= 150;
(iii) consecutive root counts have ratio decreasing towards 1 along the tested p."""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")
import os as _os, sys as _sys
_sys.path.insert(0, _os.path.dirname(_os.path.abspath(__file__)))
import math, time
from decimal import Decimal as D, getcontext
from formulas import hex_series, square_factors, hex_count, square_count, hex_H, square_H

getcontext().prec = 50
PI = D("3.14159265358979323846264338327950288419716939937510")
assert abs(float(PI) - math.pi) < 1e-15
t0 = time.time()
b6 = hex_series(420)
sf = square_factors(420)
rows = []
for lat, d, C, A, shift, ps in (
        ("hex", 6, 1 / (8 * D(3).sqrt()), PI ** 2, D(1) / 4, [60, 120, 240, 480, 960, 1500, 2400]),
        ("square", 4, 1 / (9 * D(2).sqrt()), 8 * PI ** 2 / 9, D(1) / 3, [40, 80, 160, 320, 640, 1280, 1600])):
    prev_ratio, prev_G = D(0), None
    for p in ps:
        if lat == "hex":
            n = 1 + ((p - 1) ** 2 + 3) // 12
            G, H = hex_count(n, b6), hex_H(n)
        else:
            n = 1 + ((p - 1) ** 2 + 4) // 8
            G, H = square_count(n, sf), square_H(n)
        Hd = D(H.numerator) / D(H.denominator)
        equiv = C * (2 * (A * Hd).sqrt()).exp() / Hd ** D("1.5")
        X = Hd - shift
        R = (A * X).sqrt()
        refined = C * (2 * R).exp() / X ** D("1.5") * (1 - D(3) / (2 * R) + D(3) / (4 * R * R))
        ratio = D(G) / equiv
        err = abs(D(G) / refined - 1)
        assert 0 < ratio < 1 and ratio > prev_ratio, (lat, p, ratio)
        if Hd >= 19:
            assert err < D("1e-5"), (lat, p, err)
        if Hd >= 150:
            assert err < D("1e-15"), (lat, p, err)
        # next root count, for the consecutive-root ratio
        if lat == "hex":
            m = 1 + (p ** 2 + 3) // 12
            G2 = hex_count(m, b6)
        else:
            m = 1 + (p ** 2 + 4) // 8
            G2 = square_count(m, sf)
        cr = D(G2) / D(G)
        assert cr > 1
        if prev_G is not None:
            assert cr < prev_G, (lat, p, cr)
        prev_G = cr
        prev_ratio = ratio
        rows.append((lat, p, n, float(Hd), "%.6e" % G, "%.6f" % ratio, "%.1e" % err, "%.6f" % cr))
print("lattice p n H G(n) G/equivalent |G/refined-1| G(next root)/G(n)")
for r in rows:
    print(*r)
print("[asymptotics] equivalents approached monotonically; refined expansion within 1e-15 for H>=150; "
      "consecutive root ratios decrease towards 1 (numerical observation)")
print(f"asymptotics time {time.time() - t0:.1f} s")
