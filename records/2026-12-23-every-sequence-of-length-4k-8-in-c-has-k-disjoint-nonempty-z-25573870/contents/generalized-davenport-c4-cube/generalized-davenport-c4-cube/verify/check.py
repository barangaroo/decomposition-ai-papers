#!/usr/bin/env python3
"""Exact checks of the finite lemmas behind D_k(C_4^3) = 4k + 8.

The script asserts, by exhaustive computation:
  1. Lemma 6 for zero-sum sequences over C_2^3 of every length n <= 13: the largest number
     N(T) of disjoint nonempty zero-sum subsequences satisfies N(T) >= ceil((n - 3)/2), and for
     n = 2k + 3 one has N(T) <= k exactly when 0 does not occur and each of the 7 nonzero
     elements occurs an odd number of times;
  2. Lemma 7: for all u, h in C_2^3 (including 0) there is no map f from the 7 lines of the
     Fano plane to {u, u + h} with sum_{L through p} f(L) = p + h for all p;
  3. Lemma 9 for all 7^7 maps f from lines to nonzero points satisfying
     sum_{L through p} f(L) = p for all p;
  4. Proposition 4 for 2 <= m <= 4, 1 <= n <= 2, 2 <= k <= 3: the sequence S_{m,n,k} has the
     stated length and no k disjoint nonempty zero-sum subsequences;
  5. the arithmetic of Theorems 1 and 3.
It does not check the arguments of Lemma 8, Proposition 10 or Theorems 1 and 3 beyond these
finite inputs; the Lean development in lean/ checks those.
"""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

from functools import lru_cache
from itertools import product

# ---------- C_2^3: elements are integers 0..7 (bit vectors), addition is XOR ----------
NONZERO = list(range(1, 8))
LINES = sorted({frozenset((a, b, a ^ b)) for a in NONZERO for b in NONZERO if a != b}, key=sorted)
assert len(LINES) == 7 and all(len(L) == 3 for L in LINES)


@lru_cache(maxsize=None)
def max_pack_c2(mult):
    """Largest number of disjoint nonempty zero-sum subsequences of the multiset with
    multiplicities mult[0..7] over C_2^3 (exact search over minimal zero-sum blocks)."""
    best = 0
    for blk in MIN_ZS_C2:
        if all(blk[i] <= mult[i] for i in range(8)):
            rest = tuple(mult[i] - blk[i] for i in range(8))
            best = max(best, 1 + max_pack_c2(rest))
    return best


def minimal_zero_sums_c2():
    """Multiplicity vectors of minimal zero-sum sequences over C_2^3 (lengths <= 4)."""
    out = []
    for vec in product(range(3), repeat=8):
        n = sum(vec)
        if n == 0 or n > 4:
            continue
        s = 0
        for g in range(8):
            if vec[g] % 2:
                s ^= g
        if s:
            continue
        minimal = True
        for sub in product(*[range(v + 1) for v in vec]):
            if 0 < sum(sub) < n:
                t = 0
                for g in range(8):
                    if sub[g] % 2:
                        t ^= g
                if t == 0:
                    minimal = False
                    break
        if minimal:
            out.append(vec)
    return out


MIN_ZS_C2 = minimal_zero_sums_c2()


def compositions(n, parts):
    if parts == 1:
        yield (n,)
        return
    for i in range(n + 1):
        for rest in compositions(n - i, parts - 1):
            yield (i,) + rest


def check_lemma6(nmax=13):
    count = 0
    for n in range(0, nmax + 1):
        for mult in compositions(n, 8):
            s = 0
            for g in range(8):
                if mult[g] % 2:
                    s ^= g
            if s:
                continue
            count += 1
            N = max_pack_c2(mult)
            assert 2 * N >= n - 3, (mult, N)
            if n >= 3 and n % 2 == 1:
                k = (n - 3) // 2
                special = mult[0] == 0 and all(mult[g] % 2 == 1 for g in NONZERO)
                assert (N <= k) == special, (mult, N, k)
    return count


def lines_through(p):
    return [L for L in LINES if p in L]


def check_lemma7():
    excluded = 0
    for u in range(8):
        for h in range(8):
            v = u ^ h
            for choice in product((u, v), repeat=7):
                f = dict(zip(LINES, choice))
                ok = True
                for p in NONZERO:
                    s = 0
                    for L in lines_through(p):
                        s ^= f[L]
                    if s != p ^ h:
                        ok = False
                        break
                assert not ok, (u, h, choice)
                excluded += 1
    return excluded


def check_lemma9():
    sols = 0
    for vals in product(NONZERO, repeat=7):
        f = dict(zip(LINES, vals))
        if any((f[lines_through(p)[0]] ^ f[lines_through(p)[1]] ^ f[lines_through(p)[2]]) != p
               for p in NONZERO):
            continue
        sols += 1
        good = False
        for i, L1 in enumerate(LINES):
            for L2 in LINES[i + 1:]:
                (q,) = tuple(L1 & L2)
                if f[L1] != f[L2] and f[L1] != q and f[L2] != q:
                    good = True
                    break
            if good:
                break
        assert good, vals
    return sols


# ---------- Proposition 4: G = C_m + C_mn + C_mn ----------
def lower_sequence(m, n, k):
    t, r = m // 2, m % 2
    e1, e2, e3 = (1, 0, 0), (0, 1, 0), (0, 0, 1)
    add = lambda a, b: tuple(x + y for x, y in zip(a, b))
    return [(e1, m - 1), (e2, m * n - 1), (e3, m * n - 1), (add(e1, e2), t + r),
            (add(e1, e3), t), (add(e2, e3), (k - 1) * m * n - t - r)]


def max_pack_sequence(items, orders):
    """Largest number of disjoint nonempty zero-sum subsequences of the multiset given by
    (element, multiplicity) pairs over the group with the given orders."""
    elems = [e for e, _ in items]
    bounds = [c for _, c in items]

    def is_zero(vec):
        return all(sum(vec[i] * elems[i][j] for i in range(len(elems))) % orders[j] == 0
                   for j in range(3))

    blocks = []
    for vec in product(*[range(b + 1) for b in bounds]):
        if sum(vec) == 0 or not is_zero(vec):
            continue
        blocks.append(vec)
    # keep minimal blocks only
    def leq(a, b):
        return all(x <= y for x, y in zip(a, b))
    minimal = [b for b in blocks if not any(c != b and leq(c, b) for c in blocks)]

    @lru_cache(maxsize=None)
    def pack(vec):
        best = 0
        for b in minimal:
            if leq(b, vec):
                best = max(best, 1 + pack(tuple(x - y for x, y in zip(vec, b))))
        return best

    return pack(tuple(bounds))


def check_prop4():
    cases = 0
    for m in (2, 3, 4):
        for n in (1, 2):
            for k in (2, 3):
                items = lower_sequence(m, n, k)
                length = sum(c for _, c in items)
                assert length + 1 == (k + 1) * m * n + 3 * (m // 2) + m % 2 - 2
                assert max_pack_sequence(items, (m, m * n, m * n)) == k - 1, (m, n, k)
                cases += 1
    return cases


def check_arithmetic():
    for k in range(2, 60):
        for n in range(1, 30):
            j = (k + 1) * n - 1
            assert j >= 2
            assert 4 * j + 8 == 4 * (k + 1) * n + 4
            assert (k + 1) * 4 * n + 3 * 2 + 0 - 2 == 4 * (k + 1) * n + 4
        assert 4 * k + 8 == 10 + 3 * 2 + 0 + (k - 2) * 4  # Freeze-Schmid Thm 4.1, r = s = 3, t = 1
        assert 2 * (2 * k + 3) + 3 == 4 * k + 9  # earlier bound D_{D_k(C_2^3)}(C_2^3), D_j(C_2^3) = 2j + 3
    assert 4 * 3 + 8 + 4 >= 25 - 1  # eta(C_4^3) <= 25 suffices for the step k = 3 -> 4
    assert all(25 - 2 * j >= 8 for j in range(9))  # 9 blocks of length <= 2 from 25 elements


def main():
    zs = check_lemma6()
    print(f"1. Lemma 6: {zs} zero-sum sequences over C_2^3 of length <= 13 checked.")
    ex = check_lemma7()
    print(f"2. Lemma 7: no admissible map among all {ex} candidate maps (u, h in C_2^3).")
    sols = check_lemma9()
    print(f"3. Lemma 9: all {sols} admissible maps f have a pair of lines as required.")
    cases = check_prop4()
    print(f"4. Proposition 4: {cases} cases (m <= 4, n <= 2, k <= 3) have exactly k - 1 disjoint zero-sums.")
    check_arithmetic()
    print("5. Arithmetic of Theorems 1 and 3 checked.")
    print("All finite checks succeeded.")


if __name__ == "__main__":
    main()
