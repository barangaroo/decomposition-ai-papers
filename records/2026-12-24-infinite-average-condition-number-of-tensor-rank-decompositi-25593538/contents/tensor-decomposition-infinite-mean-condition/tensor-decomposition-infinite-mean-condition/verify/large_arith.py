"""Exact integer replay of the allocations used in the proofs of Theorem 20 (order at least
four) and Theorem 21 (balanced three-way formats), and of the ranges stated after
Proposition 17.  The paper proves every inequality for all parameters; this program runs the
allocation procedures of the proofs on finite lists of formats and asserts every inequality the
proofs use.  It does not check the geometric arguments.  Standard library only.
"""
from math import isqrt, prod
from itertools import combinations_with_replacement

if not __debug__:
    raise SystemExit("Verification requires assertions. Disable Python optimization.")


def ceil_div(x, y):
    return -(-x // y)


# ---------------------------------------------------------------- Corollary 22
def cor22_max(sides):
    """Largest rank r covered by Corollary 22 (Theorem 1 with [7, Theorem 3.3]):
    (2m+1)^2 < Pi and (r+2m-1)(m+1) < Pi.  None if the first inequality fails."""
    P, m = prod(sides), sum(x - 1 for x in sides)
    if (2 * m + 1) ** 2 >= P:
        return None
    return (P - 1) // (m + 1) - 2 * m + 1


def top_rank(sides):
    """Largest r with D = r(m+1) <= Pi."""
    return prod(sides) // (1 + sum(x - 1 for x in sides))


# ---------------------------------------------------------------- Theorem 20
def theorem20_allocation(n, others):
    """Run the allocation of the proof of Theorem 20 for the format n x others."""
    M, b = prod(others), sum(x - 1 for x in others)
    r = n * M // (n + b)
    assert len(others) >= 3 and n >= 3 and min(others) >= n and r >= 8 * b * b
    assert b >= 3 * (n - 1) and b >= 6 and 2 * n <= b and M >= 24 * b * b
    K = M - r
    assert n * K - r * b + 1 >= 1 and n * K >= r * b          # spare capacity, K >= rb/n
    c_slot, a_slot = 0, 1                                     # special labels in slots 0 and 1
    eps = [1 if i == c_slot else 0 for i in range(n)]
    # loads before transfers are b*h_i - eps_i; choose h_i with sum r, |h_i - r/n| <= 2
    if b % 2:
        want = [(K + eps[i]) % 2 for i in range(n)]
        if (sum(want) - r) % 2:
            want[n - 1] ^= 1
        h = []
        for i in range(n):
            x = r // n
            if x % 2 != want[i]:
                x -= 1
            h.append(x)
        deficit = r - sum(h)
        assert deficit % 2 == 0 and 0 <= deficit < 2 * n
        for i in range(deficit // 2):
            h[i] += 2
        assert all((K - (b * h[i] - eps[i])) % 2 == 0 or i == n - 1 for i in range(n))
    else:
        h = [r // n + (1 if i < r % n else 0) for i in range(n)]
    assert sum(h) == r and all(abs(n * x - r) <= 2 * n for x in h)
    assert all(x >= 16 * b - 2 for x in h)
    load = [b * h[i] - eps[i] for i in range(n)]
    in_groups = [0] * n                                       # labels of a slot in pairs or triples
    gain = [0] * n
    odd = [i for i in range(n) if (K - load[i]) % 2]
    if len(odd) > 1:                                          # only when b even and K odd
        assert b % 2 == 0 and K % 2 == 1 and c_slot not in odd and len(odd) == n - 1
        for x, y in zip(odd[0::2], odd[1::2]):                # triple: donor x, receivers y and c
            load[x] -= 5
            load[y] += 3
            load[c_slot] += 2
            gain[y] += 3
            gain[c_slot] += 2
            in_groups[x] += 3
    assert sum(1 for i in range(n) if (K - load[i]) % 2) <= 1
    assert all(g <= n for g in gain)
    assert sum(load) == r * b - 1
    assert sum((K - x) // 2 for x in load) >= 0
    # pairs: two units each from overloaded slots to slots with two units free
    need = [2 * ceil_div(x - K, 2) if x > K else 0 for x in load]
    room = [2 * ((K - x) // 2) if x <= K else 0 for x in load]
    assert sum(need) <= sum(room)
    j = 0
    for i in range(n):
        assert need[i] <= 2 * b + n + 1 <= 3 * b
        while need[i]:
            while room[j] == 0:
                j += 1
            load[i] -= 2
            load[j] += 2
            need[i] -= 2
            room[j] -= 2
            in_groups[i] += 2
    assert all(x <= K for x in load)
    assert all(g <= 3 * b + 3 for g in in_groups)
    assert all(h[i] - (i in (a_slot, c_slot)) >= in_groups[i] + 1 for i in range(n))
    for i in range(n):                                        # directness in slot i
        free = r - 2 - h[i] - n * (3 * b + 3)
        assert free > 3 * b * b
        big = (3 * b + 3) * (b + 1) + b + 2                   # spaces of dimension > b+1
        assert big + (3 * b) ** 2 < M                         # first step, Lemma 6
        assert b * (3 * b) < free                             # second step, Lemma 6
    return r, b, M


def check_cor22_gap(sides, r0):
    """Corollary 22 applies, stops below r0, and leaves at most 2m ranks up to the top."""
    m = sum(x - 1 for x in sides)
    r7 = cor22_max(sides)
    assert r7 is not None and r7 < r0 <= top_rank(sides) and top_rank(sides) - r7 <= 2 * m
    return r0 - r7


EXTRA20 = [(286, [286, 286, 286]), (286, [300, 320, 350]), (24, [24, 24, 24, 24]),
           (24, [25, 30, 40, 50]), (10, [10] * 5), (10, [11, 12, 13, 14, 15])]


def theorem20():
    count, first = 0, None
    for n, others in EXTRA20:                 # orders 4, 5, 6 with larger sides
        M, b = prod(others), sum(x - 1 for x in others)
        assert n * M // (n + b) >= 8 * b * b
        r0, _, _ = theorem20_allocation(n, others)
        assert smaller_format_overparametrized([n] + others, r0)
        check_cor22_gap([n] + others, r0)
    for length in range(4, 16):
        for sides in combinations_with_replacement(range(3, 9), length):
            n, others = sides[0], list(sides[1:])
            M, b = prod(others), sum(x - 1 for x in others)
            if n * M // (n + b) >= 8 * b * b:
                r0, _, _ = theorem20_allocation(n, others)
                assert smaller_format_overparametrized([n] + others, r0)
                check_cor22_gap([n] + others, r0)
                count += 1
    assert cor22_max([3] * 10) == 2772 and top_rank([3] * 10) == 2811
    # all-threes formats: the threshold holds from order 10 on and fails at order 9
    for d in range(4, 40):
        e = d - 1
        holds = 3 * 3**e // (3 + 2 * e) >= 8 * (2 * e) ** 2
        assert holds == (d >= 10), d
        if holds and d <= 16:
            theorem20_allocation(3, [3] * e)
    return count


def smaller_format_overparametrized(sides, r):
    """True if (n_1-2) x ... x (n_d-2) at rank r-2 has more parameters than its dimension,
    so that it is not generically (r-2)-identifiable."""
    small = [x - 2 for x in sides]
    return (r - 2) * (1 + sum(x - 1 for x in small)) > prod(small)


# ---------------------------------------------------------------- Theorem 21
def groups_for(w):
    """Group sizes of the proof of Theorem 21 for an even w: three groups of size g and
    `rest` groups of size two, with the sum of g(g-1) over groups equal to w.  Returns
    (g, rest, number of labels used)."""
    if w == 0:
        return 0, 0, 0
    m = w // 2
    g = (1 + isqrt(1 + 8 * m // 3)) // 2 + 2
    while 3 * g * (g - 1) > 2 * m:
        g -= 1
    assert g >= 2 and 3 * g * (g - 1) <= 2 * m < 3 * (g + 1) * g
    rest = m - 3 * (g * (g - 1) // 2)
    assert 0 <= rest < 3 * g
    assert 3 * g * (g - 1) + 2 * rest == w                 # sum of g(g-1) over the groups
    assert 2 * g * (g - 1) <= w and 4 <= w                 # each group at most half of w
    return g, rest, 3 * g + 2 * rest


def theorem21_allocation(n, p, q):
    assert 10**6 <= p <= q <= n <= 2 * p
    b = p + q - 2
    r = (n * p * q - 1) // (n + b)
    C = p * q - r
    E = n * C - r * b
    assert 1 <= E <= n + b and E == n * p * q - r * (n + b)
    K2b = 2 * C                       # K = 2C/b, kept exact as fractions below
    # p/2 <= K <= 4p/5 + 2 and r >= p^2/3 - 1
    assert 2 * K2b >= p * b and 5 * K2b <= (4 * p + 10) * b and 3 * (r + 1) >= p * p
    h = n // 2
    sq = isqrt(p)
    if n % 2:
        s = 0
        while s + 1 <= p / 2 and (s + 1) * (b + 1 - (s + 1)) <= C:
            s += 1
        assert s * (b + 1 - s) <= C < (s + 1) * (b - s)
        t = s - 1
        u = C - t * (b + 1 - t)
        wh = 2 * (u // 2)
        rho = u - wh
        assert 4 * t >= p - 8 and 2 * t < p
        assert 3 * t * b <= 2 * 2 * C                     # t <= 2K/3
        assert p - 2 <= b - 2 * t <= u < 2 * b and t <= h
        alpha = [2 * max(t - i, 0) for i in range(1, h + 1)]
        assert sum(alpha) == t * (t - 1)
        # the singleton fits: (p-t)(q-t) = r - t + u
        assert (p - t) * (q - t) == r - t + u
    else:
        t, u, wh, rho, alpha = 0, 0, 0, 0, [0] * h
    H_prev, w_prev, D = 0, 0, 0
    ks, kmin, kmax = [], None, None
    for i in range(1, h + 1):
        a_i = alpha[i - 1]
        if i < h:
            D += 2 * C - a_i
            H = 2 + 2 * ceil_div(D, 2 * b)
            w = b * H - D
            assert 2 * b <= w < 4 * b and w % 2 == 0
        else:
            H, w = r - t, wh
        k = H - H_prev
        lhs = k * b + a_i + w_prev - w
        if i < h:
            assert lhs == 2 * C
        else:
            assert lhs == 2 * C - E + rho and rho <= E
        # K - 8 <= k <= K + 4, with K = 2C/b
        assert (k + 8) * b >= 2 * C and (k - 4) * b <= 2 * C
        # block test quantities
        P, Q = p - k, q - k
        assert 5 * P >= p - 30 and 5 * Q >= p - 30
        z = r - k - P * Q
        assert z == -C + k * (b + 1 - k) and 12 * z > p * p
        v = w_prev + a_i
        assert 2 * z + v <= k * (P + Q) + w           # inequality (1)
        assert 2 * z >= w                              # the w/2 internal pairs fit
        g, rest, used = groups_for(w)
        assert used <= 20 * sq and used < 9 * max(g, 1) + 1
        # ungrouped internal indices left after incoming coordinates
        assert k - 2 - 20 * sq - t - 20 * sq > p // 10
        H_prev, w_prev = H, w
        ks.append(k)
    assert sum(ks) + t == r
    return r, t


def theorem21():
    P0 = 10**6
    cases = [(P0, P0, P0), (P0 + 1, P0 + 1, P0 + 1), (P0, P0, 2 * P0), (P0, 2 * P0, 2 * P0),
             (P0 + 1, P0 + 1, 2 * P0 + 2), (P0, P0 + 3, P0 + 7), (1234567, 1500001, 2000001),
             (1234567, 1234567, 2469134), (P0 + 2, 1700003, 1700004), (1999999, 1999999, 3999997)]
    for n_p_q in cases:
        p, q, n = n_p_q
        r, _ = theorem21_allocation(n, p, q)
        assert smaller_format_overparametrized([n, p, q], r)
        check_cor22_gap([n, p, q], r)
    return len(cases)


# ---------------------------------------------------------------- Proposition 17 examples
def prop17_two_cubes(N):
    """Ranks of 2 x N x N x N covered by Proposition 17 (slots e1, e2)."""
    n, M, b = 2, N**3, 3 * (N - 1)
    top = n * M // (n + b)                   # largest rank allowed by the parameter count
    smax = ceil_div(2 * M - b * (b + 1), 2 * (b + 1))   # ceil(M/(b+1) - b/2)
    covered = [r for r in range(2, top + 1)
               if M - r >= ceil_div(r, n) * b and ceil_div(r, n) <= max(smax, 2)]
    return top, covered


def prop17():
    rows = []
    for N in (10, 20, 40, 80, 160):
        top, cov = prop17_two_cubes(N)
        assert cov == list(range(2, max(cov) + 1))
        rows.append((N, top, max(cov), cor22_max([2, N, N, N])))
    assert [x[1:3] for x in rows] == [(68, 46), (271, 220), (1075, 968), (4284, 4066), (17102, 16662)]
    assert [x[3] for x in rows] == [None, 156, 840, 3809, 16147]
    assert all(x[3] is None or x[3] < x[2] for x in rows)     # Proposition 17 goes beyond
    # at N = 160 the criterion covers every rank up to at least 97% of the largest rank
    assert rows[-1][2] * 100 >= 97 * rows[-1][1]
    return rows


def main():
    c20 = theorem20()
    c21 = theorem21()
    rows = prop17()
    print("Theorem 20: allocation replayed in %d formats with sides 3..8 (orders 7..15 meet the "
          "hypothesis), in 3x...x3 of orders 10..16, and in %d formats of orders 4..6 with larger sides"
          % (c20, len(EXTRA20)))
    print("Corollary 22 applies in all these formats and leaves at most 2m ranks below the top; "
          "3^10: covered up to %d of %d" % (cor22_max([3] * 10), top_rank([3] * 10)))
    print("Theorem 21: allocation replayed in %d formats with p >= 10^6" % c21)
    print("Proposition 17, 2xNxNxN: (N, largest rank, largest rank covered by Prop. 17, "
          "largest rank covered by Corollary 22) = %s" % rows)
    print("arithmetic of the large-format proofs replayed")


if __name__ == "__main__":
    main()
