#!/usr/bin/env python3
"""Stress tests for the five-agent, seven-good count (independent of count_five_seven*.py).

1. Third recomputation: owner vectors built by a mixed-radix counter (no itertools), EFX_0
   tested with Fractions on normalised rows (scale invariance check).
2. Calibration on published instances: Neoh-Teh (AAAI 2025) Remark 1 instances for
   (n, m) = (2, 4), (3, 5), (4, 6) have exactly n EFX allocations; their Theorem 3.7
   instance with n = 5, m = 7 has exactly n^2 = 25.
3. Mutation tests: wrong claimed counts (4, 6) are rejected; a survivor list with one entry
   changed is rejected; a checker that skips one removal (only removes the most valuable good)
   gives a different count; each single-entry change of the matrix by +1 or -1 is recounted
   and the counts are reported (the witness is not claimed to be robust).
4. Evidence for the lower bound (not a proof): a seeded sample of random positive 5 x 7 integer
   profiles all have at least 5 EFX_0 allocations, as Neoh-Teh Theorem 3.8 asserts.
5. Refuses python -O.
Expected last line: STRESS PASS
"""
import json
import random
from fractions import Fraction
from pathlib import Path

if not __debug__:
    raise SystemExit("Verification requires assertions; do not run with python -O")

ROOT = Path(__file__).resolve().parent.parent


def owners_all(n, m):
    a = [0] * m
    while True:
        yield tuple(a)
        k = 0
        while k < m and a[k] == n - 1:
            a[k] = 0
            k += 1
        if k == m:
            return
        a[k] += 1


def is_efx0(V, a):
    n = len(V)
    for i in range(n):
        own = sum(V[i][g] for g, o in enumerate(a) if o == i)
        for j in range(n):
            if j == i:
                continue
            Aj = [g for g, o in enumerate(a) if o == j]
            for g in Aj:
                if sum(V[i][h] for h in Aj) - V[i][g] > own:
                    return False
    return True


def count(V, pred=is_efx0):
    n, m = len(V), len(V[0])
    return sum(1 for a in owners_all(n, m) if pred(V, a))


def survivors(V):
    n, m = len(V), len(V[0])
    return [a for a in owners_all(n, m) if is_efx0(V, a)]


def main():
    d = json.loads((ROOT / "data" / "five_seven.json").read_text())
    V = d["V"]
    # 1. third recomputation, also on rows normalised to sum 1 (Fractions)
    s = survivors(V)
    assert len(s) == 5
    W = [[Fraction(x, sum(r)) for x in r] for r in V]
    assert sorted(survivors(W)) == sorted(s)
    print("recomputation (mixed-radix, also row-normalised Fractions): 5")

    # 2. calibration on published instances
    remark1 = {
        2: [[1, 0, 0, 0], [1, 0, 0, 0]],
        3: [[281, 472, 47, 660, 36], [569, 936, 173, 343, 135], [522, 641, 52, 793, 571]],
        4: [[95, 114, 196, 171, 871, 667], [254, 973, 200, 240, 907, 536],
            [3, 910, 444, 627, 730, 693], [382, 651, 425, 182, 548, 811]],
    }
    for n, M in remark1.items():
        c = count(M)
        assert c == n, (n, c)
        print(f"Neoh-Teh Remark 1 instance n={n}, m={n + 2}: {c} EFX allocations (expected {n})")
    n = 5
    T37 = [[3 if i == j else (1 if j >= n else 0) for j in range(n + 2)] for i in range(n)]
    c = count(T37)
    assert c == n * n, c
    print(f"Neoh-Teh Theorem 3.7 instance n=5, m=7: {c} (expected 25)")

    # 3. mutations
    def check_claim(V, claimed, listed):
        got = survivors(V)
        return len(got) == claimed and sorted(got) == sorted(listed)
    listed = [tuple(o - 1 for o in a) for a in d["surviving_allocations_owner_of_each_good_1based"]]
    assert check_claim(V, 5, listed)
    for wrong in (4, 6):
        assert not check_claim(V, wrong, listed)
    bad = list(listed)
    bad[0] = (1,) + bad[0][1:]
    assert not check_claim(V, 5, bad)
    print("mutated claims rejected: counts 4 and 6, one altered survivor")

    def weak_pred(V, a):  # removes only each envier's most valuable good: EFX1-style, weaker
        n = len(V)
        for i in range(n):
            own = sum(V[i][g] for g, o in enumerate(a) if o == i)
            for j in range(n):
                Aj = [g for g, o in enumerate(a) if o == j]
                if j != i and Aj and sum(V[i][h] for h in Aj) - max(V[i][g] for g in Aj) > own:
                    return False
        return True
    cw = count(V, weak_pred)
    assert cw > 5
    print(f"checker weakened to 'remove the most valuable good' (EF1): {cw} allocations, not 5 (mutant killed)")
    hist = {}
    for i in range(5):
        for g in range(7):
            for delta in (-1, 1):
                M = [row[:] for row in V]
                M[i][g] += delta
                if M[i][g] <= 0:
                    continue
                c = count(M)
                assert c >= 5, (i, g, delta, c)
                hist[c] = hist.get(c, 0) + 1
    assert sum(hist.values()) == 59 and hist.get(5) == 43 and min(hist) == 5, hist
    print("single-entry +-1 changes, recount histogram {count: cases}:", dict(sorted(hist.items())))
    print("59 positive single-entry changes, all with at least 5; 43 keep exactly 5")

    # 4. random sample (evidence only)
    rng = random.Random(20261224)
    lo = None
    for _ in range(300):
        M = [[rng.randint(1, 30) for _ in range(7)] for _ in range(5)]
        c = count(M)
        lo = c if lo is None else min(lo, c)
        assert c >= 5
    print(f"300 seeded random positive 5x7 profiles (entries 1..30): minimum count {lo} (>= 5)")
    print("STRESS PASS")


if __name__ == "__main__":
    main()
