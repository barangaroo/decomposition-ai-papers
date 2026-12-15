"""Part C (LABELLED ESTIMATES, float arithmetic on rigorous interval midpoints):
zero crossings in alpha and T -> infinity extrapolation."""
import json, os, math
here = os.path.dirname(os.path.abspath(__file__))

# alpha scan (degree-192 own polynomial, re-optimised per alpha), from partC_poly192_scan.txt
rows = []
for line in open(os.path.join(here, "partC_poly192_scan.txt")):
    t = line.split()
    if not t: continue
    a = t[2]; n, d = map(int, a.split("/"))
    lo = float(t[5]); hi = float(t[8]); tay = float(t[11])
    rows.append((n / d, (lo + hi) / 2, tay))
rows.sort()
print("alpha          Psi_poly192(own R)    Psi_Taylor192")
for a, p, t in rows:
    print("%.6f   %+.6e        %+.6e" % (a, p, t))
def crossing(idx):
    for (a0, *v0), (a1, *v1) in zip(rows, rows[1:]):
        y0, y1 = v0[idx], v1[idx]
        if y0 > 0 >= y1:
            return a0 + (a1 - a0) * y0 / (y0 - y1)
c_poly = crossing(0); c_tay = crossing(1)
print("zero crossing, degree-192 polynomial (linear interp):  %.10f" % c_poly)
print("zero crossing, Taylor T=192 (linear interp):           %.7f" % c_tay)
# local slope at v2 alpha
a_v2 = 853357 / 200000
for (a0, p0, _), (a1, p1, _) in zip(rows, rows[1:]):
    if abs(a0 - 4.26678) < 1e-9 and abs(a1 - a_v2) < 1e-12:
        slope = (p1 - p0) / (a1 - a0)
print("slope dPsi/dalpha near v2 alpha: %.6f" % slope)

# Taylor T -> infinity at v2 alpha: fit Psi_T = Psi_inf + A T^-p on T = 2560, 4096, 5120
d = json.load(open(os.path.join(here, "partB_T5120_P2560_853357_200000.json")))
mid = {int(k): (float(v["Psi_lo"]) + float(v["Psi_hi"])) / 2 for k, v in d["rows"].items()}
def fit(T1, T2, T3):
    r = (mid[T1] - mid[T2]) / (mid[T2] - mid[T3])
    lo_, hi_ = 1.0, 8.0
    f = lambda p: (T1 ** -p - T2 ** -p) / (T2 ** -p - T3 ** -p) - r
    for _ in range(200):
        m = (lo_ + hi_) / 2
        if f(lo_) * f(m) <= 0: hi_ = m
        else: lo_ = m
    p = (lo_ + hi_) / 2
    A = (mid[T2] - mid[T3]) / (T2 ** -p - T3 ** -p)
    return p, mid[T3] - A * T3 ** -p
for trip in [(1024, 2048, 4096), (1536, 3072, 5120), (2560, 4096, 5120), (2048, 3072, 4096)]:
    p, inf = fit(*trip)
    print("Taylor fit on T=%s: exponent p=%.3f, Psi_inf ~ %.4e, crossing ~ %.9f" % (trip, p, inf, a_v2 - inf / slope))
for T in (192, 512, 1024, 4096, 5120):
    print("Taylor T=%d: Psi_T=%+.6e, Psi_T zero crossing ~ %.9f (linear with slope above; approx since slope differs slightly)" %
          (T, mid[T], a_v2 - mid[T] / slope))
