"""ESTIMATES: density coin law rho(r) ~ r^(a-1) (1-r)^b (1 + c1 r + c2 r^2) on (0,1)
(the v2 law is a=1, b=1/3, poly 24-34r+37r^2).  Optimise smallest alpha with Psi^(k)_T < 0.
usage: python3 -I optimize_density.py k T [a b c1 c2 start]
"""
import sys, os, math, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from decimal import Decimal as D, getcontext
from optimize_discrete import nelder_mead, CAV
from psi_est import site_sum_from_nu

HCORR = 3000


def moments(a, b, cs, N, prec):
    getcontext().prec = prec
    a = D(repr(a)); b = D(repr(b)); cs = [D(repr(c)) for c in cs]
    deg = len(cs) - 1
    beta = [D(1)]
    for s in range(N + deg + 1):
        beta.append(beta[-1] * (a + s) / (a + b + 1 + s))
    norm = sum(c * beta[i] for i, c in enumerate(cs))
    return [sum(c * beta[h + i] for i, c in enumerate(cs)) / norm for h in range(N + 1)]


def positive(cs):
    return all(sum(c * (x / 200) ** i for i, c in enumerate(cs)) > 0 for x in range(201))


def functional(a, b, cs, k, T):
    prec = int(T * 0.302) + 50
    m = moments(a, b, cs, max(T, HCORR), prec)
    getcontext().prec = prec
    # nu_j = sum_h (-1)^h C(j,h) m_h^(k-1)
    mk1 = [x ** (k - 1) for x in m[:T + 1]]
    nu = []
    for j in range(T + 1):
        s = D(0); cf = 1
        for h in range(j + 1):
            s += (cf if h % 2 == 0 else -cf) * mk1[h]
            cf = cf * (j - h) // (h + 1)
        nu.append(s)
    C = sum(float(m[h]) ** k / h for h in range(1, HCORR + 1))
    # tail estimate (ESTIMATE): m_h ~ m_H (H/h)^(b+1)
    p = k * (b + 1) + 1
    C += float(m[HCORR]) ** k * HCORR / (p - 1)
    return nu, C, prec


def root(a, b, cs, k, T, guess):
    nu, C, prec = functional(a, b, cs, k, T)

    def f(al):
        S, _ = site_sum_from_nu(nu, k * al / 2.0, T, prec)
        return -float(S) + (k - 1) * al * C
    lo = 0.9 * guess
    if f(lo) <= 0:
        return 0.0
    hi = None; x = lo
    for _ in range(40):
        x *= 1.01
        if f(x) < 0:
            hi = x; break
    if hi is None:
        return float('inf')
    a0, a1 = lo, hi; f0, f1 = f(a0), f(a1)
    for _ in range(80):
        a2 = a1 - f1 * (a1 - a0) / (f1 - f0); f2 = f(a2)
        if abs(a1 - a0) < 1e-9 * guess or f2 == 0:
            return a2
        if f2 * f1 < 0:
            a0, f0 = a1, f1
        else:
            f0 /= 2
        a1, f1 = a2, f2
    return a1


def obj(x, k, T):
    a = math.exp(x[0]); b = math.exp(x[1]) - 1
    cs = [1.0, x[2], x[3]]
    if not positive(cs) or a > 5000:
        return float('inf')
    return root(a, b, cs, k, T, CAV[k])


if __name__ == "__main__":
    k = int(sys.argv[1]); T = int(sys.argv[2])
    if len(sys.argv) > 3:
        a, b, c1, c2 = map(float, sys.argv[3:7])
    else:
        a, b, c1, c2 = 1.0, 1 / 3, -34 / 24, 37 / 24
    x0 = [math.log(a), math.log(b + 1), c1, c2]
    print("start", obj(x0, k, T), flush=True)
    x, v = nelder_mead(lambda x: obj(x, k, T), x0, step=0.3, iters=300)
    print(json.dumps({"k": k, "T": T, "alpha_est": v, "a": math.exp(x[0]),
                      "b": math.exp(x[1]) - 1, "c1": x[2], "c2": x[3]}), flush=True)
    x, v = nelder_mead(lambda x: obj(x, k, T), x, step=0.05, iters=300)
    print("BEST", json.dumps({"k": k, "T": T, "alpha_est": v, "a": math.exp(x[0]),
                              "b": math.exp(x[1]) - 1, "c1": x[2], "c2": x[3]}), flush=True)
