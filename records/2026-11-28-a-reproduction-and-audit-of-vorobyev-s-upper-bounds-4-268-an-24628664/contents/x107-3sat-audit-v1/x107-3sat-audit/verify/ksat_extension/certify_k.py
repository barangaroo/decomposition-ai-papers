"""RIGOROUS rational upper bound on Psi^(k)_T(alpha, law) for a discrete coin law
with rational atoms and rational weights.  Python stdlib only (Fraction / int).

  Psi^(k)_T = -sum_{t=1}^T mu_t^2/t - (k-1) alpha E log(1 - R_1...R_k)
  nu_j = E(1 - R_2...R_k)^j,  M_j = exp((k alpha/2)(nu_j - 1)),
  mu_t = sum_j (-1)^j C(t,j) M_j   (>= 0, since mu_t = E(1-A_v)^t).

Enclosures (all outward, proofs in DERIVATION.md section 4):
 * x_j = c(nu_j-1) is an exact rational in [-c,0]; it is rounded outward to the
   dyadic grid 2^-P:  X_lo = floor(x_j 2^P), X_hi = ceil(x_j 2^P).
 * exp(x), x<=0: y = x/2^m with |y| <= 2^-8; Taylor sum S_N(y) = sum_{n<N} y^n/n!,
   |e^y - S_N(y)| <= |y|^N/N! * e^{|y|} <= 2|y|^N/N!  (Lagrange remainder, |y|<=1/2).
   lower = floor((S-2R) 2^P) clamped at >=0, upper = ceil((S+2R) 2^P); then m
   squarings with floor (lower) / ceil (upper) on the grid.  Monotonicity of
   squaring on [0,inf) keeps l <= e^x <= u.  exp is increasing, so we use
   X_lo for the lower and X_hi for the upper end.
 * L_t = sum_j (-1)^j C(t,j) (l_j if (-1)^j C>0 else u_j) <= mu_t,
   site part  V = -sum_t max(0,L_t)^2/t  >= -sum mu_t^2/t.
 * -log(1-z) <= sum_{h=1}^{H} z^h/h + z^{H+1}/((H+1)(1-z))  for 0<=z<1,
   so W = (k-1) alpha E[ that ]  >= -(k-1) alpha E log(1-R_1...R_k).
 Result: Psi <= V + W  exactly (a Fraction).
usage: python3 -I certify_k.py <json spec>
spec: {"k":4,"alpha":"993/100","T":128,"atoms":["1/20",...],"weights":["1/4",...],
       "P":700,"H":64,"out":"cert_k4.json"}
"""
import sys, json
sys.set_int_max_str_digits(0)
from fractions import Fraction as F
from math import comb


def product_law(atoms, weights, m):
    d = {F(1): F(1)}
    for _ in range(m):
        nd = {}
        for v, p in d.items():
            for r, q in zip(atoms, weights):
                nd[v * r] = nd.get(v * r, F(0)) + p * q
        d = nd
    return d


def floor_div(a, b):
    return a // b


def ceil_div(a, b):
    return -((-a) // b)


def exp_enclosure(x, P, N=40):
    """x Fraction <= 0. returns integers (lo, hi) with lo/2^P <= e^x <= hi/2^P."""
    G = 1 << P
    assert x <= 0
    m = 0
    while abs(x) / (1 << m) > F(1, 256):
        m += 1
    y = x / (1 << m)
    S = F(0)
    term = F(1)
    for n in range(N):
        S += term
        term = term * y / (n + 1)
    R = abs(term)  # = |y|^N / N!
    lo = floor_div((S - 2 * R).numerator * G, (S - 2 * R).denominator)
    hi = ceil_div((S + 2 * R).numerator * G, (S + 2 * R).denominator)
    lo = max(lo, 0)
    for _ in range(m):
        lo = floor_div(lo * lo, G)
        hi = ceil_div(hi * hi, G)
    return lo, hi


def certify(spec):
    k = spec["k"]
    alpha = F(spec["alpha"])
    T = spec["T"]
    atoms = [F(a) for a in spec["atoms"]]
    weights = [F(w) for w in spec["weights"]]
    P = spec.get("P", 700)
    H = spec.get("H", 64)
    assert sum(weights) == 1 and all(w > 0 for w in weights)
    assert all(0 <= a < 1 for a in atoms)
    G = 1 << P
    c = k * alpha / 2
    # nu_j exactly
    d = product_law(atoms, weights, k - 1)
    items = [(1 - v, p) for v, p in d.items()]
    pw = [F(1)] * len(items)
    lows, highs = [], []
    for j in range(T + 1):
        nu = sum(p * w for (x, p), w in zip(items, pw))
        pw = [w * x for (x, _), w in zip(items, pw)]
        xj = c * (nu - 1)
        Xlo = floor_div(xj.numerator * G, xj.denominator)
        Xhi = ceil_div(xj.numerator * G, xj.denominator)
        lo, _ = exp_enclosure(F(Xlo, G), P)
        _, hi = exp_enclosure(F(min(Xhi, 0), G), P)
        lows.append(lo)
        highs.append(hi)
    V = F(0)
    Ls = []
    for t in range(1, T + 1):
        L = 0
        for j in range(t + 1):
            cf = comb(t, j)
            if j % 2 == 0:
                L += cf * lows[j]
            else:
                L -= cf * highs[j]
        Lq = F(L, G)
        Ls.append(Lq)
        if Lq > 0:
            V -= Lq * Lq / t
    # correction
    dk = product_law(atoms, weights, k)
    W = F(0)
    for z, p in dk.items():
        s = F(0)
        zp = F(1)
        for h in range(1, H + 1):
            zp *= z
            s += zp / h
        s += zp * z / ((H + 1) * (1 - z))
        W += p * s
    W *= (k - 1) * alpha
    total = V + W
    return {"k": k, "alpha": str(alpha), "T": T, "atoms": [str(a) for a in atoms],
            "weights": [str(w) for w in weights], "P": P, "H": H,
            "site_upper_float": float(V), "correction_upper_float": float(W),
            "psi_upper_float": float(total),
            "psi_upper_exact": str(total),
            "psi_upper_dyadic_2^-100": "%d/2^100" % (-((-total.numerator * 2**100) // total.denominator)),
            "certified_negative": total < 0,
            "num_negative_Lt": sum(1 for L in Ls if L <= 0)}


if __name__ == "__main__":
    spec = json.loads(sys.argv[1])
    res = certify(spec)
    out = spec.get("out")
    if out:
        with open(out, "w") as f:
            json.dump(res, f, indent=1)
    r = dict(res)
    r["psi_upper_exact"] = r["psi_upper_exact"][:60] + "..."
    print(json.dumps(r, indent=1))
