#!/usr/bin/env python3
"""Independent exact-rational Stage 2 referee audit for weak-tiling-problem-4-2/PROOF.md.

Uses strictly int and fractions.Fraction for every proof check (zero floats in assertions).
Also runs 5 adversarial mutation tests confirming every check fails when data is corrupted.
"""
from fractions import Fraction
import math
import sys


def vp(x: int, p: int) -> int:
    if x % (p * p) == 0:
        return 2
    if x % p == 0:
        return 1
    return 0


def build_witness():
    A1 = sorted({(225 * a + 100 * b + 180 * c) % 900 for a in range(2) for b in range(3) for c in range(5)})
    A2 = sorted({(450 * a + 300 * b + 576 * c) % 900 for a in range(2) for b in range(3) for c in range(5)})
    A = sorted([2 * x for x in A1] + [2 * y + 1801 for y in A2])
    A0 = sorted([2 * x for x in A1] + [2 * y + 1 for y in A2])
    w_tilde = {
        (0, 0, 0): Fraction(1, 24), (1, 0, 0): Fraction(1, 24), (2, 0, 0): Fraction(1, 24),
        (0, 1, 0): Fraction(1, 30), (0, 2, 0): Fraction(1, 30),
        (0, 1, 1): Fraction(1, 20), (0, 1, 2): Fraction(1, 20),
        (1, 1, 1): Fraction(3, 16), (2, 1, 1): Fraction(3, 16),
        (1, 2, 1): Fraction(1, 4),
        (2, 2, 2): Fraction(1, 1),
    }
    for i in range(3):
        for j in range(3):
            for k in range(3):
                w_tilde.setdefault((i, j, k), Fraction(0))
    w = [w_tilde[(vp(m, 2), vp(m, 3), vp(m, 5))] for m in range(900)]
    W = [w[m // 2] if m % 2 == 0 else Fraction(0) for m in range(1800)]
    what_d = {
        1: Fraction(30), 10: Fraction(5), 15: Fraction(15, 2), 18: Fraction(1),
        30: Fraction(5), 90: Fraction(1), 100: Fraction(5, 4), 225: Fraction(9, 8),
        300: Fraction(5, 4), 450: Fraction(9, 8), 900: Fraction(5, 4),
    }
    return A1, A2, A, A0, w_tilde, w, W, what_d


def totient(n: int) -> int:
    res, t, p = n, n, 2
    while p * p <= t:
        if t % p == 0:
            while t % p == 0:
                t //= p
            res = res // p * (p - 1)
        p += 1
    if t > 1:
        res = res // t * (t - 1)
    return res


def mobius(n: int) -> int:
    if n == 1:
        return 1
    t, p, cnt = n, 2, 0
    while p * p <= t:
        if t % p == 0:
            t //= p
            if t % p == 0:
                return 0
            cnt += 1
        p += 1
    if t > 1:
        cnt += 1
    return -1 if cnt % 2 else 1


def ramanujan_sum(d: int, m: int) -> Fraction:
    g = math.gcd(d, m)
    q = d // g
    return Fraction(mobius(q) * totient(d), totient(q))


def verify_all(A1, A2, A, A0, w, W, what_d) -> None:
    # 1. Interval separation and cardinalities
    assert len(A1) == 30 and len(A2) == 30 and len(A) == 60 and len(A0) == 60
    assert len(set(A)) == 60 and len(set(A0)) == 60
    assert min(A[i + 1] - A[i] for i in range(len(A) - 1)) >= 2, "intervals not strictly separated"
    assert max(A) == 3553 and min(A) == 0

    # 2. Nonnegativity and anchoring
    assert all(val >= 0 for val in w), "negative w weight"
    assert w[0] == 1 and W[0] == 1, "not anchored at 0"
    assert sum(w) == 30 and sum(W) == 30, "total weight mismatch"

    # 3. Exact Z_900 convolutions
    for q in range(900):
        assert sum(w[(q - a) % 900] for a in A1) == 1, f"A1 conv failed at q={q}"
        assert sum(w[(q - a) % 900] for a in A2) == 1, f"A2 conv failed at q={q}"

    # 4. Exact Z convolution on [-1800, 5400) (covers > 3 full periods and all of A)
    A_set = set(A)
    for k in range(-1800, 5400):
        tot = Fraction(0)
        for a in A:
            if (k - a) % 2 == 0:
                m = (k - a) // 2
                if m != 0:
                    tot += w[m % 900]
        exp = Fraction(0) if k in A_set else Fraction(1)
        assert tot == exp, f"Z weak tiling failed at k={k}: got {tot}, exp {exp}"

    # 5. Exact Z_1800 convolution
    for x in range(1800):
        assert sum(W[(x - a) % 1800] for a in A0) == 1, f"Z_1800 conv failed at x={x}"

    # 6. Exact Ramanujan inversion & positive definiteness (all 27 divisors of 900)
    divs900 = [d for d in range(1, 901) if 900 % d == 0]
    assert len(divs900) == 27
    assert all(val >= 0 for val in what_d.values()), "negative spectrum"
    for g in divs900:
        reconstructed = sum(what_d.get(d, Fraction(0)) * ramanujan_sum(d, g) for d in divs900) / 900
        assert reconstructed == w[g % 900], f"Ramanujan inversion failed at g={g}"

    # 7. Exact non-divisibility Phi_{5^k} nmid A(X) and A0(X) for all k >= 1
    for name, S in [("A", A), ("A0", A0)]:
        maxS = max(S)
        for k in range(1, 7):
            d, s = 5 ** k, 5 ** (k - 1)
            cnts = [sum(1 for a in S if a % d == t * s) for t in range(5)]
            assert len(set(cnts)) > 1, f"Phi_{d} divides {name}(X) at r=0: {cnts}"
        # For k >= 7: 5^(k-1) >= 15625 > max(S), so c_0 >= 1 (0 in S) and c_s = 0
        assert 0 in S and 5 ** 6 > maxS

    # 8. Exact (T1) failure on Z_1800 for A0 and W
    SA0 = []
    for p, k in [(2, 1), (2, 2), (2, 3), (3, 1), (3, 2), (5, 1), (5, 2)]:
        d, s = p ** k, p ** (k - 1)
        divides = all(
            len({sum(1 for a in A0 if a % d == r + t * s) for t in range(p)}) == 1
            for r in range(s)
        )
        if divides:
            SA0.append(d)
    assert SA0 == [2], f"Expected S_A0=[2], got {SA0}"
    SW = []
    for d in [2, 4, 8, 3, 9, 5, 25]:
        xi = 1800 // d
        d900 = 900 // math.gcd(xi % 900, 900)
        if what_d.get(d900, Fraction(0)) == 0:
            SW.append(d)
    assert SW == [4, 8, 3, 9, 5, 25], f"Expected S_W=[4,8,3,9,5,25], got {SW}"


def run_mutations():
    A1, A2, A, A0, _, w, W, what_d = build_witness()

    # M1: Perturb one entry of w
    w_bad = list(w)
    w_bad[1] += Fraction(1, 240)
    try:
        verify_all(A1, A2, A, A0, w_bad, W, what_d)
        raise RuntimeError("Mutation M1 was not caught!")
    except AssertionError:
        pass

    # M2: Drop 1800 shift so A = A0 (adjacent intervals (0,1),(1,2))
    try:
        verify_all(A1, A2, A0, A0, w, W, what_d)
        raise RuntimeError("Mutation M2 was not caught!")
    except AssertionError:
        pass

    # M3: Perturb one element of A
    A_bad = list(A)
    A_bad[-1] += 2
    try:
        verify_all(A1, A2, A_bad, A0, w, W, what_d)
        raise RuntimeError("Mutation M3 was not caught!")
    except AssertionError:
        pass

    # M4: Perturb one Ramanujan spectrum value
    what_bad = dict(what_d)
    what_bad[10] = Fraction(4)
    try:
        verify_all(A1, A2, A, A0, w, W, what_bad)
        raise RuntimeError("Mutation M4 was not caught!")
    except AssertionError:
        pass

    # M5: Negative weight in what_d
    what_neg = dict(what_d)
    what_neg[2] = Fraction(-1)
    try:
        verify_all(A1, A2, A, A0, w, W, what_neg)
        raise RuntimeError("Mutation M5 was not caught!")
    except AssertionError:
        pass


def main():
    A1, A2, A, A0, _, w, W, what_d = build_witness()
    verify_all(A1, A2, A, A0, w, W, what_d)
    run_mutations()
    print("OK: All exact rational checks and all 5 adversarial mutation tests passed.")


if __name__ == "__main__":
    main()
