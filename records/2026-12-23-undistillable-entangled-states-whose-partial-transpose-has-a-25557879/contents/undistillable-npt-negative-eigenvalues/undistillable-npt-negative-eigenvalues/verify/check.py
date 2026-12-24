#!/usr/bin/env python3
"""Exact checks of the formulas in Lemma 1, Theorems 2 and 3 and Propositions 4 and 5.

Method: rational arithmetic (fractions.Fraction) on one-copy matrices, the projector
identity for the tensor power, and the eigenvalue formulas of the proofs evaluated on
every pattern of the product eigenbasis.  The independent recomputation from explicit
matrices is verify/spectrum.py.

Seeds: Werner states omega = (I - t F)/(d0^2 - t d0) with 1/d0 < t < 1, in particular
the six states named in Faisal, arXiv:2611.34921v2 (Table I, Theorem 2 and Sec. VII):
t = 543/1579 (d0 = 3), 6/23 (d0 = 4), 5/23 (d0 = 5), 3/17 (d0 = 7), 6/47 and
4427/25000 (d0 = 8).

What this program checks:
  * Lemma 1 for each seed: p, b and eta; the mixture identity pi = (1-b) omega + b I/d0^2
    entry by entry; omega^Gamma = (1+eta)/(d0^2-1) P - eta |Phi><Phi|; pi^Gamma = P/(d0^2-1).
  * Theorem 2: every entry of rho_n^Gamma, computed from the LOCC subset mixture, equals
    the closed form, for (d0, n) = (3, 1), (3, 2), (4, 1), (4, 2), (8, 1); the scaled
    projector is idempotent with trace (d0^2-1)^n.  For n <= 30: eigenvalues, signs,
    multiplicities and trace of the closed form for every seed.
  * Theorem 3 for every seed and 1 <= k <= n <= 6 (n <= 8 for d0 = 3): eigenvalues on all
    patterns, the negative count, the negative mass and the trace-norm bound.
  * Proposition 4 for d0 = 3 and 3 <= d <= 3^7: evaluates n(d) and the bound d^2 - 8^n (a formula, not a count).
  * Proposition 4 for d0 = 3: the d <= 81 with a positive bound, and positivity for n(d) >= 19.
  * Proposition 5 comparison for d0 = 3 and 1 <= n <= 60.
  * The count (d0^(2k) - (d0^2-2)^k)/2 for (omega^Gamma)^(x)k, k <= 6, and p = 1/370 for t = 6/47.
What it does not check: the paper proofs for general n, and the undistillability input,
which is an external theorem (Faisal, arXiv:2611.34921v2).
"""
from fractions import Fraction as Q
from itertools import product
from math import prod

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

SEEDS = [(3, Q(543, 1579)), (4, Q(6, 23)), (5, Q(5, 23)), (7, Q(3, 17)), (8, Q(6, 47)), (8, Q(4427, 25000))]
D0, T0 = SEEDS[0]
B = Q(25, 724)                                      # mixing weight b for the qutrit seed tau
ETA = Q(25, 6291)                                   # |negative eigenvalue of tau^Gamma|


def params(d0, t):
    """p(omega), b and eta for the Werner seed (I - tF)/(d0^2 - t d0)."""
    assert Q(1, d0) < t < 1                    # t = 1 makes rho_n singular
    p = (t * d0 - 1) / (d0 - t)
    b = d0 * p / (1 + d0 * p)
    eta = p / d0
    assert 0 < b < 1 and eta > 0
    return p, b, eta


def basis(d0):
    return tuple(product(range(d0), repeat=2))


def swap(x, y):
    return int(x == (y[1], y[0]))


def werner(d0, t):
    return lambda x, y: (Q(int(x == y)) - t * swap(x, y)) / (d0 * d0 - t * d0)


def white(d0):
    return lambda x, y: Q(int(x == y), d0 * d0)


def pt(m):
    """Partial transpose on the second system of a one-copy matrix given as a function."""
    return lambda x, y: m((x[0], y[1]), (y[0], x[1]))


def proj(d0):
    """P = I - |Phi><Phi|, Phi the normalized maximally entangled vector of C^d0 (x) C^d0."""
    return lambda x, y: Q(int(x == y)) - Q(int(x[0] == x[1] and y[0] == y[1]), d0)


def lemma1(d0, t, b_claim=None):
    p, b, eta = params(d0, t)
    if b_claim is not None:
        b = b_claim
    om, pi, wh, pr = werner(d0, t), werner(d0, Q(1, d0)), white(d0), proj(d0)
    for x, y in product(basis(d0), repeat=2):
        assert pi(x, y) == (1 - b) * om(x, y) + b * wh(x, y)
        assert pt(pi)(x, y) == pr(x, y) / (d0 * d0 - 1)
        phi = Q(int(x[0] == x[1] and y[0] == y[1]), d0)
        assert pt(om)(x, y) == (1 + eta) / (d0 * d0 - 1) * pr(x, y) - eta * phi
    assert sum(om(x, x) for x in basis(d0)) == 1 == sum(pi(x, x) for x in basis(d0))
    return p, b, eta


def theorem2_entries(d0, t, n):
    """Entry-wise comparison of the LOCC subset mixture with the closed form."""
    _, b, _ = params(d0, t)
    m = d0 * d0 - 1
    full = list(product(basis(d0), repeat=n))
    subsets = [(s, (1 - b) ** sum(s) * b ** (n - sum(s))) for s in product((0, 1), repeat=n) if any(s)]
    assert sum(w for _, w in subsets) == 1 - b ** n
    one = {0: pt(white(d0)), 1: pt(werner(d0, t))}
    pr = proj(d0)
    trace = Q(0)
    scaled = {}
    for x in full:
        for y in full:
            mix = sum(w * prod(one[u](xi, yi) for u, xi, yi in zip(s, x, y)) for s, w in subsets) / (1 - b ** n)
            q = prod(d0 * pr(xi, yi) for xi, yi in zip(x, y))       # d0^n P^(x)n, integer entries
            assert q.denominator == 1
            closed = (q / (d0 ** n * m ** n) - b ** n * Q(int(x == y), d0 ** (2 * n))) / (1 - b ** n)
            assert mix == closed
            if q:
                scaled[x, y] = int(q)
            if x == y:
                trace += mix
    assert trace == 1
    rows = {}
    for (x, y), v in scaled.items():
        rows.setdefault(x, {})[y] = v
    for x, r in rows.items():                                    # (d0^n P)^2 = d0^n (d0^n P)
        for y in full:
            assert sum(v * rows.get(z, {}).get(y, 0) for z, v in r.items()) == d0 ** n * scaled.get((x, y), 0)
    assert sum(scaled.get((x, x), 0) for x in full) == d0 ** n * m ** n
    return len(full)


def theorem2_formula(n, d0=D0, t=T0):
    _, b, _ = params(d0, t)
    m = d0 * d0 - 1
    neg = -b ** n / (d0 ** (2 * n) * (1 - b ** n))
    pos = (Q(1, m ** n) - b ** n / d0 ** (2 * n)) / (1 - b ** n)
    assert neg < 0 < pos
    assert (d0 ** (2 * n) - m ** n) * neg + m ** n * pos == 1
    return d0 ** (2 * n) - m ** n


def theorem3(n, k, d0=D0, t=T0):
    """Eigenvalues of sigma_(n,k)^Gamma on the patterns of the product eigenbasis."""
    _, b, eta = params(d0, t)
    if (d0, t) == (D0, T0):
        assert b == B and eta == ETA                 # the printed constants of the qutrit seed
    m = d0 * d0 - 1
    pos1 = (1 + eta) / m
    count, mass, trace, norm = 0, Q(0), Q(0), Q(0)
    for pattern in product((0, 1), repeat=n):         # 1 = position in span(Phi)
        ha, hb = sum(pattern[:k]), sum(pattern[k:])
        mult = m ** (n - ha - hb)
        first = ((Q(1, m ** n) if ha + hb == 0 else 0) - b ** n / d0 ** (2 * n)) / (1 - b ** n)
        second = (-eta) ** ha * pos1 ** (k - ha) * Q(1, m ** (n - k)) if hb == 0 else Q(0)
        lam = (first + second) / 2
        trace += mult * lam
        norm += mult * abs(lam)
        if lam < 0:
            count += mult
            mass -= mult * lam
    assert trace == 1 and norm == 1 + 2 * mass
    assert count >= d0 ** (2 * n) - d0 ** (2 * k) * m ** (n - k)
    assert norm >= (1 + (1 + 2 * eta) ** k) / 2
    if k == 1:
        assert count == d0 ** (2 * n) - m ** n and mass >= eta / 2
    return count, mass


def proposition4(d, d0=3):
    n = 1
    while d0 ** n < d:
        n += 1
    assert d0 ** (n - 1) < d <= d0 ** n
    return n, d * d - (d0 * d0 - 1) ** n


def tensor_power_count(k, d0=D0, t=T0):
    """Negative eigenvalues of (omega^Gamma)^(x)k, by patterns: (d0^(2k) - (d0^2-2)^k)/2."""
    _, _, eta = params(d0, t)
    m = d0 * d0 - 1
    count = 0
    for pattern in product((0, 1), repeat=k):
        j = sum(pattern)
        if ((-eta) ** j * ((1 + eta) / m) ** (k - j)) < 0:
            count += m ** (k - j)
    assert 2 * count == d0 ** (2 * k) - (d0 * d0 - 2) ** k
    return count


def corner_positive_range():
    """d <= 81 with d^2 > 8^n(d); and d^2 > 8^n(d) for all d once n(d) >= 19."""
    good = [d for d in range(3, 82) if proposition4(d)[1] > 0]
    assert good == [3, 9] + list(range(23, 28)) + list(range(65, 82))
    assert all(9 ** (n - 1) >= 8 ** n for n in range(19, 200)) and 9 ** 17 < 8 ** 18
    return good


def proposition5(n):
    lower, upper = 9 ** n - 8 ** n, (3 ** n - 2) ** 2
    assert lower <= upper and ((lower == upper) == (n == 1))


def main():
    for d0, t in SEEDS:
        p, b, eta = lemma1(d0, t)
        if (d0, t) == (D0, T0):
            assert (p, b, eta) == (Q(25, 2097), B, ETA)
        for n in range(1, 31):
            theorem2_formula(n, d0, t)
        for n in range(1, (9 if d0 == 3 else 7)):
            for k in range(1, n + 1):
                theorem3(n, k, d0, t)
    sizes = [theorem2_entries(d0, t, n) for d0, t, n in
             ((3, T0, 1), (3, T0, 2), (4, Q(6, 23), 1), (4, Q(6, 23), 2), (8, Q(6, 47), 1))]
    counts = [theorem2_formula(n) for n in range(1, 5)]
    assert counts == [1, 17, 217, 2465]
    assert theorem3(3, 1)[0] == 217
    for d in range(3, 3 ** 7 + 1):
        proposition4(d)
    assert proposition4(26) == (3, 164) and proposition4(27) == (3, 217)
    for n in range(1, 61):
        proposition5(n)
    for d0, t in SEEDS:
        for k in range(1, 7):
            tensor_power_count(k, d0, t)
    corner_positive_range()
    assert params(8, Q(6, 47))[0] == Q(1, 370)
    print(f"Lemma 1 holds for {len(SEEDS)} Werner seeds.")
    print(f"Closed form of rho_n agrees entrywise on {', '.join(map(str, sizes))} basis vectors.")
    print(f"Qutrit seed: {counts[0]}, {counts[1]}, {counts[2]}, {counts[3]} negative eigenvalues for n = 1..4.")
    print("The sigma_(n,k) inequalities hold for all seeds; corner bound 164 at d = 26.")


if __name__ == "__main__":
    main()
