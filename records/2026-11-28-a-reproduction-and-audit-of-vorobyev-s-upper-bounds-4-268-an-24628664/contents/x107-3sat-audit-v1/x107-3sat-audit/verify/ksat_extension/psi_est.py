"""Non-rigorous (labelled ESTIMATE) evaluation of the general-k functional

  Psi^(k)_T(alpha, law) = -sum_{t=1}^T mu_t^2/t - (k-1) alpha E log(1 - R_1...R_k)

  nu_j = E (1 - R_2...R_k)^j        (k-1 iid coins)
  M_j  = exp((k alpha/2)(nu_j - 1))
  mu_t = sum_j (-1)^j C(t,j) M_j

Discrete laws: list of (rate, prob).  Decimal with high precision is used for the
alternating binomial sums (catastrophic cancellation); results are ESTIMATES only.
"""
import math
from decimal import Decimal, getcontext


def product_law(law, m):
    """distribution of the product of m iid coins: dict value->prob (floats)."""
    d = {1.0: 1.0}
    for _ in range(m):
        nd = {}
        for v, p in d.items():
            for r, q in law:
                key = v * r
                nd[key] = nd.get(key, 0.0) + p * q
        d = nd
    return d


def product_law_dec(law, m):
    d = {Decimal(1): Decimal(1)}
    for _ in range(m):
        nd = {}
        for v, p in d.items():
            for r, q in law:
                key = v * r
                nd[key] = nd.get(key, Decimal(0)) + p * q
        d = nd
    return d


def correction(law, k):
    """C = -E log(1 - R_1...R_k)  (>0), float estimate."""
    d = product_law(law, k)
    return -sum(p * math.log1p(-v) for v, p in d.items())


def site_sum_from_nu(nu, c, T, prec):
    """S = sum_{t=1}^T mu_t^2/t with M_j=exp(c(nu_j-1)), Decimal arithmetic."""
    getcontext().prec = prec
    cD = Decimal(repr(c)) if not isinstance(c, Decimal) else c
    M = [(cD * (nu[j] - 1)).exp() for j in range(T + 1)]
    S = Decimal(0)
    # forward differences: mu_t = sum (-1)^j C(t,j) M_j = ((I - E)^t M)_0
    row = M[:]
    mus = []
    for t in range(1, T + 1):
        row = [row[j] - row[j + 1] for j in range(len(row) - 1)]
        mus.append(row[0])
    for t, mu in enumerate(mus, 1):
        S += mu * mu / t
    return S, mus


def nu_list(law, k, T, prec):
    getcontext().prec = prec
    lawD = [(Decimal(repr(r)), Decimal(repr(p))) for r, p in law]
    d = product_law_dec(lawD, k - 1)
    nu = []
    items = [(1 - v, p) for v, p in d.items()]
    pw = [Decimal(1)] * len(items)
    for j in range(T + 1):
        nu.append(sum(p * w for (x, p), w in zip(items, pw)))
        pw = [w * x for (x, _), w in zip(items, pw)]
    return nu


def psi(law, k, alpha, T=128, prec=None):
    if prec is None:
        prec = int(T * 0.302) + 40
    nu = nu_list(law, k, T, prec)
    S, _ = site_sum_from_nu(nu, k * alpha / 2.0, T, prec)
    return -float(S) + (k - 1) * alpha * correction(law, k)


def alpha_root(law, k, T=128, lo=None, hi=None, tol=1e-7, prec=None):
    """smallest alpha with Psi<0 (Psi assumed to change sign once in [lo,hi])."""
    if prec is None:
        prec = int(T * 0.302) + 40
    nu = nu_list(law, k, T, prec)
    C = correction(law, k)

    def f(a):
        S, _ = site_sum_from_nu(nu, k * a / 2.0, T, prec)
        return -float(S) + (k - 1) * a * C

    a0 = lo
    a1 = hi
    f0, f1 = f(a0), f(a1)
    if f0 * f1 > 0:
        return None
    # regula falsi (Illinois) then bisection safety
    for _ in range(60):
        a2 = a1 - f1 * (a1 - a0) / (f1 - f0)
        f2 = f(a2)
        if abs(a1 - a0) < tol or abs(f2) < 1e-13:
            return a2
        if f2 * f1 < 0:
            a0, f0 = a1, f1
        else:
            f0 = f0 / 2
        a1, f1 = a2, f2
    return a1


if __name__ == "__main__":
    v1 = [(0.05, 0.25), (0.4, 0.5), (0.85, 0.25)]
    print("k=3 v1 law alpha=4.268 T=128 Psi est:", psi(v1, 3, 4.268, 128))
    print("k=3 v1 law root T=128 est:", alpha_root(v1, 3, 128, 4.25, 4.30))
