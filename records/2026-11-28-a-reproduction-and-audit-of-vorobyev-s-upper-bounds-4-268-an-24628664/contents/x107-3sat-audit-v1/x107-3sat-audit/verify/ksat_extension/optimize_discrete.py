"""ESTIMATES: optimise discrete coin laws for the general-k functional.
usage: python3 -I optimize_discrete.py k npts T [seed]
"""
import sys, math, json, random, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from psi_est import nu_list, site_sum_from_nu, correction

CAV = {3: 4.26675, 4: 9.931, 5: 21.117, 6: 43.37, 7: 87.79}


def unpack(x, npts):
    rates = [1 / (1 + math.exp(-z)) for z in x[:npts]]
    w = [0.0] + list(x[npts:])
    m = max(w)
    e = [math.exp(v - m) for v in w]
    s = sum(e)
    return [(r, ei / s) for r, ei in zip(rates, e)]


def root(law, k, T, guess):
    prec = int(T * 0.302) + 40
    nu = nu_list(law, k, T, prec)
    C = correction(law, k)

    def f(a):
        S, _ = site_sum_from_nu(nu, k * a / 2.0, T, prec)
        return -float(S) + (k - 1) * a * C

    # find a point with f<0 near guess by scanning upward from 0.95*guess
    lo = 0.9 * guess
    if f(lo) <= 0:
        # move down
        while f(lo) <= 0 and lo > 0.3 * guess:
            lo *= 0.97
        if f(lo) <= 0:
            return 0.0
    hi = None
    a = lo
    for i in range(40):
        a = a * 1.01
        if f(a) < 0:
            hi = a
            break
    if hi is None:
        return float('inf')
    a0, a1 = lo, hi
    f0, f1 = f(a0), f(a1)
    for _ in range(80):
        a2 = a1 - f1 * (a1 - a0) / (f1 - f0)
        f2 = f(a2)
        if abs(a1 - a0) < 1e-9 * guess or f2 == 0:
            return a2
        if f2 * f1 < 0:
            a0, f0 = a1, f1
        else:
            f0 = f0 / 2
        a1, f1 = a2, f2
    return a1


def nelder_mead(fun, x0, step=0.5, iters=600, tol=1e-10):
    n = len(x0)
    pts = [list(x0)]
    for i in range(n):
        y = list(x0)
        y[i] += step
        pts.append(y)
    vals = [fun(p) for p in pts]
    for it in range(iters):
        order = sorted(range(n + 1), key=lambda i: vals[i])
        pts = [pts[i] for i in order]
        vals = [vals[i] for i in order]
        if abs(vals[-1] - vals[0]) < tol * abs(vals[0]) and it > 50:
            break
        cen = [sum(p[j] for p in pts[:-1]) / n for j in range(n)]
        xr = [cen[j] + (cen[j] - pts[-1][j]) for j in range(n)]
        fr = fun(xr)
        if fr < vals[0]:
            xe = [cen[j] + 2 * (cen[j] - pts[-1][j]) for j in range(n)]
            fe = fun(xe)
            if fe < fr:
                pts[-1], vals[-1] = xe, fe
            else:
                pts[-1], vals[-1] = xr, fr
        elif fr < vals[-2]:
            pts[-1], vals[-1] = xr, fr
        else:
            xc = [cen[j] + 0.5 * (pts[-1][j] - cen[j]) for j in range(n)]
            fc = fun(xc)
            if fc < vals[-1]:
                pts[-1], vals[-1] = xc, fc
            else:
                for i in range(1, n + 1):
                    pts[i] = [pts[0][j] + 0.5 * (pts[i][j] - pts[0][j]) for j in range(n)]
                    vals[i] = fun(pts[i])
    i = min(range(n + 1), key=lambda i: vals[i])
    return pts[i], vals[i]


def main():
    k = int(sys.argv[1]); npts = int(sys.argv[2]); T = int(sys.argv[3])
    seed = int(sys.argv[4]) if len(sys.argv) > 4 else 0
    random.seed(seed)
    guess = CAV[k]
    best = None
    starts = []
    for s in range(3):
        rates = sorted(random.uniform(-3, 3) for _ in range(npts))
        starts.append(rates + [random.uniform(-0.5, 0.5) for _ in range(npts - 1)])
    # a symmetric-ish start
    starts.append([(-2.5 + 5 * i / (npts - 1)) for i in range(npts)] + [0.0] * (npts - 1))
    for x0 in starts:
        fun = lambda x: root(unpack(x, npts), k, T, guess)
        x, v = nelder_mead(fun, x0, step=0.6, iters=150 * len(x0))
        x, v = nelder_mead(fun, x, step=0.1, iters=100 * len(x0))
        print(json.dumps({"k": k, "npts": npts, "T": T, "alpha_est": v,
                          "law": unpack(x, npts)}), flush=True)
        if best is None or v < best[1]:
            best = (x, v)
    print("BEST", json.dumps({"k": k, "npts": npts, "T": T, "alpha_est": best[1],
                              "law": unpack(best[0], npts), "x": best[0]}), flush=True)


if __name__ == "__main__":
    main()
