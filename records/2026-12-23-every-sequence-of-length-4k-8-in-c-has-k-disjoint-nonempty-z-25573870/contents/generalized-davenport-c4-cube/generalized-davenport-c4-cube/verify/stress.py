#!/usr/bin/env python3
"""Stress tests for the finite lemmas behind D_k(C_4^3) = 4k + 8. Shares no code with check.py.

  A. Lemma 6 by a second method: the closed form m_0 + p + c(r) (zeros, pairs of equal
     elements, and the odd leftover set) equals an exact search over subsets for every
     zero-sum sequence over C_2^3 of length <= 11.
  B. Lemma 9 by linear algebra over F_2: the incidence system has rank 4, its 512 solutions are
     listed directly, 204 of them take only nonzero values, and each has the required pair.
  C. Boundary of Theorem 1 at k = 2: the extremal sequence S_{4,1,2} of length 15 has no two
     disjoint nonempty zero-sum subsequences, and S_{4,1,2} with any one of the 64 group
     elements appended has two (as D_2(C_4^3) = 16 requires). Exact search over subsets.
  D. Mutations: corrupted inputs must be rejected.
"""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

from itertools import combinations, product

# ---------- C_2^3 as F_2^3 bit vectors ----------
PTS = [1, 2, 3, 4, 5, 6, 7]


def fano_lines():
    out = []
    for a, b in combinations(PTS, 2):
        L = tuple(sorted((a, b, a ^ b)))
        if L not in out:
            out.append(L)
    return out


def exact_pack_list(seq):
    """Largest number of disjoint nonempty zero-sum subsets of a list over C_2^3, by
    recursion on the first element: it is unused, or it lies in a zero-sum block."""
    if not seq:
        return 0
    first, rest = seq[0], seq[1:]
    best = exact_pack_list(rest)
    n = len(rest)
    for size in range(0, min(3, n) + 1):
        for idx in combinations(range(n), size):
            s = first
            for i in idx:
                s ^= rest[i]
            if s == 0:
                remaining = [rest[i] for i in range(n) if i not in idx]
                best = max(best, 1 + exact_pack_list(remaining))
    return best


def closed_form(mult):
    m0 = mult[0]
    p = sum(mult[g] // 2 for g in PTS)
    r = sum(mult[g] % 2 for g in PTS)
    c = {0: 0, 3: 1, 4: 1, 7: 2}[r]
    return m0 + p + c


def part_a(nmax=11, cform=closed_form):
    seen = 0
    for n in range(nmax + 1):
        for combo in combinations_with_replacement(range(8), n):
            s = 0
            for g in combo:
                s ^= g
            if s:
                continue
            mult = [combo.count(g) for g in range(8)]
            assert exact_pack_list(list(combo)) == cform(mult), (combo,)
            seen += 1
    return seen


def combinations_with_replacement(pool, n):
    if n == 0:
        yield ()
        return
    for i, x in enumerate(pool):
        for rest in combinations_with_replacement(pool[i:], n - 1):
            yield (x,) + rest


def rank_f2(rows):
    rows = [r for r in rows]
    rk = 0
    width = max(r.bit_length() for r in rows) if rows else 0
    for bit in reversed(range(width)):
        piv = next((i for i in range(rk, len(rows)) if rows[i] >> bit & 1), None)
        if piv is None:
            continue
        rows[rk], rows[piv] = rows[piv], rows[rk]
        for i in range(len(rows)):
            if i != rk and rows[i] >> bit & 1:
                rows[i] ^= rows[rk]
        rk += 1
    return rk


def part_b(lines):
    inc = [sum(1 << j for j, L in enumerate(lines) if p in L) for p in PTS]  # row p: lines through p
    rk = rank_f2(inc)
    assert rk == 4, rk
    # Each coordinate bit of f is an independent F_2 system  A x = (bit of p)_p.
    # Enumerate x in F_2^7 per coordinate and keep the solutions.
    per_bit = []
    for b in range(3):
        sols = []
        for x in range(128):
            if all(bin(inc[i] & x).count("1") % 2 == (PTS[i] >> b & 1) for i in range(7)):
                sols.append(x)
        per_bit.append(sols)
    assert all(len(s) == 8 for s in per_bit)  # 2^(7 - rank) each
    total, nonzero, good_all = 0, 0, True
    for x0, x1, x2 in product(*per_bit):
        total += 1
        f = [((x0 >> j) & 1) | (((x1 >> j) & 1) << 1) | (((x2 >> j) & 1) << 2) for j in range(7)]
        if 0 in f:
            continue
        nonzero += 1
        found = False
        for i, j in combinations(range(7), 2):
            q = (set(lines[i]) & set(lines[j])).pop()
            if f[i] != f[j] and f[i] != q and f[j] != q:
                found = True
                break
        good_all = good_all and found
    assert (total, nonzero, good_all) == (512, 204, True), (total, nonzero, good_all)
    return total, nonzero


# ---------- C_4^3 ----------
def add4(a, b):
    return tuple((x + y) % 4 for x, y in zip(a, b))


def s412():
    e1, e2, e3 = (1, 0, 0), (0, 1, 0), (0, 0, 1)
    return ([e1] * 3 + [e2] * 3 + [e3] * 3 + [add4(e1, e2)] * 2 + [add4(e1, e3)] * 2
            + [add4(e2, e3)] * 2)


def two_disjoint(seq):
    """Exact: does seq contain two disjoint nonempty zero-sum subsequences? (bitmask search)"""
    n = len(seq)
    full = (1 << n) - 1
    sums = [(0, 0, 0)] * (1 << n)
    zero = bytearray(1 << n)
    for mask in range(1, 1 << n):
        low = mask & -mask
        i = low.bit_length() - 1
        sums[mask] = add4(sums[mask ^ low], seq[i])
        zero[mask] = sums[mask] == (0, 0, 0)
    has = bytearray(1 << n)  # has[mask]: some nonempty zero-sum subset of mask
    for mask in range(1, 1 << n):
        if zero[mask]:
            has[mask] = 1
        else:
            m = mask
            while m:
                low = m & -m
                if has[mask ^ low]:
                    has[mask] = 1
                    break
                m ^= low
    return any(zero[a] and has[full ^ a] for a in range(1, 1 << n))


def part_c():
    S = s412()
    assert len(S) == 15
    assert not two_disjoint(S)
    count = 0
    for g in product(range(4), repeat=3):
        assert two_disjoint(S + [g]), g
        count += 1
    return count


def part_d(lines):
    caught = 0
    try:  # replace a line by three points that do not form a line
        bad = [tuple(L) for L in lines]
        bad[0] = (1, 2, 4)
        part_b(bad)
    except AssertionError:
        caught += 1
    try:  # closed form with the wrong value c(7) = 1
        part_a(7, lambda m: closed_form(m) - (1 if sum(m[g] % 2 for g in PTS) == 7 else 0))
    except AssertionError:
        caught += 1
    try:  # corrupted input: S_(4,1,2) with one more copy of e2 + e3 has two disjoint zero-sums
        assert not two_disjoint(s412() + [(0, 1, 1)])
    except AssertionError:
        caught += 1
    try:  # closed form with the wrong value c(3) = 0
        part_a(7, lambda m: closed_form(m) - (1 if sum(m[g] % 2 for g in PTS) == 3 else 0))
    except AssertionError:
        caught += 1
    assert caught == 4, caught
    return caught


def main():
    lines = fano_lines()
    assert len(lines) == 7
    n = part_a()
    print(f"A. Lemma 6 closed form equals exact subset search on {n} zero-sum sequences of length <= 11.")
    total, nonzero = part_b(lines)
    print(f"B. Lemma 9: incidence rank 4, {total} solutions, {nonzero} with nonzero values, all with the required pair.")
    c = part_c()
    print(f"C. S_(4,1,2) has no two disjoint zero-sums; with each of the {c} elements appended it has two.")
    caught = part_d(lines)
    print(f"D. Mutations: {caught}/4 corrupted inputs rejected.")
    print("All stress checks succeeded.")


if __name__ == "__main__":
    main()
