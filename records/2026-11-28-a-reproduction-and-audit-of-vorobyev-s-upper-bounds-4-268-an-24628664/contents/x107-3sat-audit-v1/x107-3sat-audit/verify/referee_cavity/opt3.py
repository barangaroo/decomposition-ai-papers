"""(a) Optimise the three-point law (3 atoms r1<r2<r3 in (0,1), weights p1,p2,p3=1-p1-p2)
to minimise Psi_128(alpha), then locate the smallest alpha with min Psi_128 < 0.
NON-RIGOROUS: Nelder-Mead on Decimal(prec 70) evaluations; outputs are estimates.
Fast path: nu_j computed directly from the 9 atom pairs (no cancellation),
mu_k via binomial transform at prec 70 (C(128,64) ~ 2.4e37, leaves ~30 digits).
"""
import sys, math, json
from decimal import Decimal as D, localcontext
from math import comb
T = 128
COMB = [[(comb(k, j) if j % 2 == 0 else -comb(k, j)) for j in range(k + 1)] for k in range(T + 1)]


def psi3(alpha, x, prec=70):
    # x = (r1,r2,r3,p1,p2) floats
    r = [x[0], x[1], x[2]]; p = [x[3], x[4], 1 - x[3] - x[4]]
    if min(p) < 0 or min(r) <= 0 or max(r) >= 1:
        return D(10)
    with localcontext() as ctx:
        ctx.prec = prec
        rd = [D(v) for v in r]; pd = [D(v) for v in p]; a = D(alpha)
        pairs = [(1 - rd[i] * rd[l], pd[i] * pd[l]) for i in range(3) for l in range(3)]
        nu = []
        pw = [w for b, w in pairs]
        for j in range(T + 1):
            nu.append(sum(pw))
            pw = [pw[t] * pairs[t][0] for t in range(9)]
        M = [((3 * a / 2) * (v - 1)).exp() for v in nu]
        site = D(0)
        for k in range(1, T + 1):
            row = COMB[k]
            mu = sum(row[j] * M[j] for j in range(k + 1))
            site -= mu * mu / k
        corr = D(0)
        for i in range(3):
            for j in range(3):
                for l in range(3):
                    corr += pd[i] * pd[j] * pd[l] * (1 - rd[i] * rd[j] * rd[l]).ln()
        return site - 2 * a * corr


def nelder_mead(f, x0, step, iters=600, tol=1e-16):
    n = len(x0)
    pts = [list(x0)] + [[x0[i] + (step[i] if i == k else 0) for i in range(n)] for k in range(n)]
    vals = [float(f(p)) for p in pts]
    for it in range(iters):
        order = sorted(range(n + 1), key=lambda i: vals[i])
        pts = [pts[i] for i in order]; vals = [vals[i] for i in order]
        if abs(vals[-1] - vals[0]) < tol:
            break
        c = [sum(pts[i][d] for i in range(n)) / n for d in range(n)]
        xr = [c[d] + (c[d] - pts[-1][d]) for d in range(n)]; fr = float(f(xr))
        if fr < vals[0]:
            xe = [c[d] + 2 * (c[d] - pts[-1][d]) for d in range(n)]; fe = float(f(xe))
            if fe < fr: pts[-1], vals[-1] = xe, fe
            else: pts[-1], vals[-1] = xr, fr
        elif fr < vals[-2]:
            pts[-1], vals[-1] = xr, fr
        else:
            xc = [c[d] + 0.5 * (pts[-1][d] - c[d]) for d in range(n)]; fc = float(f(xc))
            if fc < vals[-1]:
                pts[-1], vals[-1] = xc, fc
            else:
                for i in range(1, n + 1):
                    pts[i] = [pts[0][d] + 0.5 * (pts[i][d] - pts[0][d]) for d in range(n)]
                    vals[i] = float(f(pts[i]))
    i = min(range(n + 1), key=lambda i: vals[i])
    return pts[i], vals[i]


if __name__ == '__main__':
    res = {}
    x = [0.05, 0.4, 0.85, 0.25, 0.5]
    print('author law at 4.268:', float(psi3('4.268', x)), flush=True)
    for alpha in sys.argv[1:]:
        best = None
        for start in ([0.05, 0.4, 0.85, 0.25, 0.5], [0.03, 0.35, 0.8, 0.2, 0.55], [0.08, 0.45, 0.9, 0.3, 0.45]):
            xs, v = nelder_mead(lambda y: psi3(alpha, y), start, [0.01, 0.03, 0.03, 0.03, 0.03], iters=500)
            xs, v = nelder_mead(lambda y: psi3(alpha, y), xs, [0.002, 0.005, 0.005, 0.005, 0.005], iters=400)
            if best is None or v < best[1]:
                best = (xs, v)
        res[alpha] = dict(x=best[0], psi128=best[1])
        print(alpha, json.dumps(res[alpha]), flush=True)
    json.dump(res, open('opt3_%s.json' % '_'.join(sys.argv[1:]), 'w'), indent=1)
