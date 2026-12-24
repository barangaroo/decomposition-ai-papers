"""Exact finite checks for the paper on rank-one deletion and direct-sum savings.

Every printed line follows assertions that can fail. The checks use integers, bit vectors
over GF(2) and GF(3) arithmetic. They test small models of the linear-algebra steps and
the integer arithmetic of the theorems. They do not compute an optimal decomposition of
the large tensors of Theorem 1, and they do not check the proofs for arbitrary fields.

Run from this directory: python3 check.py   (Python 3.8 or later, standard library only).
"""
from itertools import product
from math import comb, isqrt
import sys

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

MUTANT = "--mutate" in sys.argv  # drops the one-step shift in the selector test (must fail)


# ---------------------------------------------------------------- GF(2) helpers
def rank2(vectors):
    """Rank over GF(2) of integers read as bit vectors."""
    pivots = {}
    for v in vectors:
        while v:
            top = v.bit_length() - 1
            if top not in pivots:
                pivots[top] = v
                break
            v ^= pivots[top]
    return len(pivots)


def apply2(rows, x):
    return sum(((x & a).bit_count() % 2) << i for i, a in enumerate(rows))


# ------------------------------------------------- Section A: Theorem 1 mechanism
def shift_perm(n):
    """pi(a,b) = (b, a+1) on index pairs modulo n, flattened as a*n+b."""
    return [b * n + (a + 1) % n for a, b in product(range(n), repeat=2)]


def selector(n):
    """Lemma 6 in the smallest format p=2, h=1 over GF(2), every 2x2 matrix H and G.

    Keep the interior sites 1..2n-2 of each cycle of P. For the column u chosen as in the
    proof, the equations of C -> CU + PC(HU) + P^{-1}C(GU) at the kept sites are independent."""
    nxt = shift_perm(n)
    keep, seen = [], set()
    for start in range(n * n):
        if start in seen:
            continue
        site, cycle = start, []
        while site not in seen:
            seen.add(site)
            cycle.append(site)
            site = nxt[site]
        assert site == start and len(cycle) == 2 * n, "cycle length is 2n"
        keep += cycle[1:-1]
    assert len(keep) == n * n - n
    prev = [nxt.index(i) for i in range(n * n)]
    for H in product(range(4), repeat=2):
        for G in product(range(4), repeat=2):
            u = next((v for v in (1, 2, 3) if apply2(H, v)), 1)
            a, b = apply2(H, u), apply2(G, u)
            rows = []
            for i in keep:
                j = i if MUTANT else prev[i]
                rows.append((a << (2 * j)) ^ (u << (2 * i)) ^ (b << (2 * nxt[i])))
            assert rank2(rows) == len(keep), ("lost a leading equation", n, H, G)
    return 256


def triangular():
    """Toy model of the triangular structure in Lemma 7 (q=1, not the parameters (5)): two clean
    diagonal blocks of dimension two with all one-sided corrections over GF(2). In all 65,536
    cases the corrected slices span a space of dimension >= 4, which bounds the rank below by 4."""
    q = 1
    corrected = [(1 + 4 * i, 2 + 4 * j) for i, j in product(range(4), repeat=2)]
    checks = 0
    for L, R in product(corrected, repeat=2):
        for u, v in product(range(16), repeat=2):
            cols = (*L, u ^ (R[0] << 4), v ^ (R[1] << 4))
            assert rank2(cols) >= 2 * (q + 1)
            checks += 1
    assert checks == 65536
    return checks


def construction_sizes(m):
    """Parameters (5) of Section 4 for even m: deficit (6) and the forced count B."""
    n, p, N = m * m, m ** 3, m ** 4
    q, h = N - 20 * p, p // 2
    deficit = h * (N - n - q - 3 * p) - 8 * n * N
    B = 2 * (q + 1) - N - 2 * n
    assert 2 * h == p and deficit == p * (p - n) // 2 and deficit > 2
    assert B == N - 40 * p - 2 * n + 2 and B > 0
    return n, p, q, deficit, B


def auxiliary_inequalities(n):
    """The three probability bounds (A.1)-(A.3) of Appendix A, worst case f=2 where it matters."""
    a, s = 5 * n, (7 * n) // 5
    e = s - n + 1
    # (A.1): 2^(1-a) * sum_{j<=n+7} C(2a,j) < 1/4
    term, total = 1, 1
    for j in range(n + 7):
        term = term * (2 * a - j) // (j + 1)
        total += term
    assert term == comb(2 * a, n + 7)
    assert 8 * total < 2 ** a, ("A.1", n)
    # (A.2): exponent 1 + 2a - 5(a-2s) <= 1-n, hence < 1/4 for n >= 3
    assert 1 + 2 * a - 5 * (a - 2 * s) <= 1 - n
    # (A.3): s + 2a - e^2 <= -7n/5 < -2 (in base-2 exponent; f >= 2)
    assert 5 * (2 * a + s - e * e) <= -7 * n
    assert 2 * a + s - e * e <= -3
    return True


# --------------------------------------- Section B: simultaneous-deletion restoration
def subspaces2(d):
    found = {frozenset({0})}
    for i in range(d):
        top = 1 << i
        found |= {u.union(x ^ j for x in u) for u in found for j in range(top, 2 * top)}
    return found


def plus(u, v):
    return {x ^ y for x in u for y in v}


def restoration():
    """Corollary 2 in coordinates over GF(2)^5: restoring all pure coordinates except the
    designated ones recovers a section of A modulo the designated span J."""
    count = 0
    for a in subspaces2(5):
        for j in (1, 3):
            if not set(range(j + 1)) <= a:
                continue
            for pure in range(j, 32):
                if pure & j != j:
                    continue
                p = set(x for x in range(32) if x & ~pure == 0)
                enlarged = plus(a, p)
                digested = {x for x in enlarged if x & pure == 0}
                restore = {x for x in p if x & j == 0}
                left = plus(digested, restore)
                section = {x for x in a if x & j == 0}
                assert section <= left, "section absent"
                assert plus(section, set(range(j + 1))) == a
                assert len(section) * (j + 1) == len(a)
                assert left == {x for x in enlarged if x & j == 0}
                count += 1
    assert count == 67 * 16 + 16 * 8
    return count


# ------------------------------------- Section C: deletion-free bound (Theorem 3)
def products2(rows, cols):
    """All nonzero binary rank-one rows x cols matrices, row-major bit layout."""
    return sorted({sum(y << (cols * i) for i in range(rows) if x >> i & 1)
                   for x in range(1, 1 << rows) for y in range(1, 1 << cols)})


def span_mask(vectors, dim):
    """The subspace spanned by the vectors, as a bit mask over all 2^dim elements."""
    elems = {0}
    for v in vectors:
        if v not in elems:
            elems |= {x ^ v for x in elems}
    return sum(1 << x for x in elems), len(elems).bit_length() - 1


def matrix_space_excess(rows, cols):
    """max over binary subspaces U of rows x cols matrices of R(U) - dim U, computed via
    the lattice of all subspaces spanned by rank-one matrices."""
    dim = rows * cols
    prods = products2(rows, cols)
    covers = {span_mask([], dim)}
    frontier = list(covers)
    while frontier:
        new = []
        for mask, d in frontier:
            elems = [x for x in range(1 << dim) if mask >> x & 1]
            for v in prods:
                if not mask >> v & 1:
                    c = span_mask(elems[1:] + [v], dim)
                    if c not in covers:
                        covers.add(c)
                        new.append(c)
        frontier = new
    covers = sorted(covers, key=lambda c: c[1])
    worst = 0
    count = 0
    for u in subspaces2(dim):
        umask = sum(1 << x for x in u)
        r = next(d for mask, d in covers if mask & umask == umask)
        worst = max(worst, r - (len(u).bit_length() - 1))
        count += 1
    return worst, count


def hyperplanes_product_spanned(rows, cols):
    """Every hyperplane of binary rows x cols matrices is spanned by its rank-one elements."""
    prods = products2(rows, cols)
    full = rows * cols - 1
    for normal in range(1, 1 << (rows * cols)):
        inside = [v for v in prods if (v & normal).bit_count() % 2 == 0]
        assert rank2(inside) == full, ("hyperplane not product-spanned", rows, cols, normal)
    return (1 << (rows * cols)) - 1


def theorem3_bound(e):
    return max(0, e - 1 - ceil_sqrt(e + 1))


def ceil_sqrt(x):
    r = isqrt(x)
    return r if r * r == x else r + 1


def li_cre(e):
    """Control function (3.2) of Li, arXiv:2611.04502v1."""
    if e <= 4:
        return 0
    if e <= 20:
        return e - 4
    return e - ceil_sqrt_frac(e)


def ceil_sqrt_frac(e):
    """ceil((sqrt(4e+1)-1)/2): least integer u with u^2+u >= e."""
    u = 0
    while u * u + u < e:
        u += 1
    return u


def rectangle_arithmetic():
    """Section 7: with l,u >= 2 and k = e - Delta, (12) and (13) force Delta<=k(k-3)
    and Delta<=0 for k<=3; then e=Delta+k <= (k-1)^2-1 gives (2)."""
    cases = 0
    for k in range(1, 101):
        for l, u in product(range(2, k + 1), repeat=2):
            excess = (l - 1) * (u - 1)
            if l == u == 3 or min(l, u) >= 4:
                excess -= 1
            if min(l, u) >= 4:
                assert l + u - 1 <= (l - 1) * (u - 1) - 1
            delta = k - l - u + excess
            assert delta <= max(0, k * (k - 3))
            if k <= 3:
                assert delta <= 0
            cases += 1
    for k in range(4, 3000):
        for delta in (1, k * (k - 3)):
            if delta < 1:
                continue
            e = delta + k
            assert e <= (k - 1) ** 2 - 1
            assert delta <= theorem3_bound(e)
    return cases


# --------------------------------- Section D: matrix-space maximum (Theorem 4)
def evaluate(m, x):
    return ((m & 7) if x & 1 else 0) ^ ((m >> 3) if x & 2 else 0)


def cover_dim(vectors, normals):
    return rank2(v for v in vectors if all((v & z).bit_count() % 2 == 0 for z in normals))


def joint_pairs():
    """Lemma 14 in the binary model A=K^2, B=K^4: two maps whose four evaluations at the two
    basis vectors are jointly independent have product-spanned annihilator of dimension 6."""
    seen = 0
    pts = products2(2, 4)
    for a, b, c, d in product(range(16), repeat=4):
        if MUTANT:
            if rank2([a, b]) < 2 or rank2([c, d]) < 2:
                continue
        elif rank2([a, b, c, d]) < 4:
            continue
        seen += 1
        m, t = a + (c << 4), b + (d << 4)
        value = cover_dim(pts, [m, t])
        assert value == 6, ("insufficient products", a, b, c, d, value)
    assert seen == 15 * 14 * 12 * 8
    return seen


def pruning():
    """All 715 binary spaces L of maps K^2 -> K^3 with dim L >= 4: after at most one pruning
    step some nonzero map has a product-spanned annihilator of dimension 5."""
    total = removed = 0
    pts = products2(2, 3)
    for space in subspaces2(6):
        if len(space) < 16:
            continue
        total += 1
        bad = next((x for x in (1, 2, 3) if len({evaluate(m, x) for m in space}) < 4), 0)
        if bad:
            removed += 1
            rest = {m for m in space if not evaluate(m, bad)}
            assert len(rest) >= 4
            m = next(i for i in rest if i)
        else:
            good = [m for m in space if rank2([evaluate(m, 1), evaluate(m, 2)]) == 2]
            assert len(good) * 4 >= len(space)
            m = good[0]
        assert cover_dim(pts, [m]) == 5
    assert total == 651 + 63 + 1 and removed > 0
    return total, removed


def block_inequalities():
    """Proof of Theorem 4: s + floor(n/r) h >= n sqrt(2h) - n/2 - h, checked as the squared integer
    inequality (2(s + floor(n/r)h) + n + 2h)^2 >= 8 h n^2, for every n < 150 and every s."""
    cases = 0
    for n in range(1, 150):
        threshold = (n + 1) // 2
        h = (n - 1) // 4
        if h:
            assert 2 * ((1 << (2 * h)) - 1) < (1 << threshold)
        for s in range(n * n + 1):
            r = max(1, (2 * s + n - 1) // n)
            assert 2 * s <= r * n
            assert 2 * h <= threshold - 1
            loss = s + (n // r) * h
            assert (2 * loss + n + 2 * h) ** 2 >= 8 * h * n * n
            cases += 1
    return cases


SCALE = 10 ** 30


def quarter_ceiling(e):
    """ceil(sqrt(e) + e^(1/4)/(2 sqrt 2) - 1) by integer interval arithmetic.

    The quantity is an integer exactly when e = 64 j^4 (then it equals 8j^2 + j - 1); for any
    other e it is irrational, so a narrow enough interval decides the ceiling."""
    j = isqrt(isqrt(e // 64)) if e >= 0 else 0
    for jj in (j, j + 1):
        if 64 * jj ** 4 == e:
            return 8 * jj * jj + jj - 1
    r2_lo = isqrt(e * SCALE ** 2)                    # floor(sqrt(e) * SCALE)
    r4_lo = isqrt(isqrt(e * SCALE ** 4))             # floor(e^(1/4) * SCALE)
    s8_lo = isqrt(8 * SCALE ** 2)                    # floor(2 sqrt 2 * SCALE)
    lo = r2_lo * SCALE + (r4_lo * SCALE ** 2) // (s8_lo + 1) - SCALE ** 2   # lower bound * SCALE^2
    hi = (r2_lo + 1) * SCALE + ((r4_lo + 1) * SCALE ** 2) // s8_lo + 1 - SCALE ** 2
    c_lo, c_hi = -((-lo) // SCALE ** 2), -((-hi) // SCALE ** 2)
    assert c_lo == c_hi, ("interval too wide", e)
    return c_lo


def corollary5_bound(e):
    return max(0, e - max(1 + ceil_sqrt(e + 1), quarter_ceiling(e)))


def inversion(limit):
    """For every e <= limit: the least k >= 4 allowed by (16), e <= k^2 - k sqrt(k/2) + 2k,
    together with k >= 1 + ceil(sqrt(e+1)) from Theorem 3, is at least the quarter ceiling."""
    k = 4
    for e in range(1, limit + 1):
        while not (k * k + 2 * k - e >= 0 and k ** 3 <= 2 * (k * k + 2 * k - e) ** 2):
            k += 1
        kk = max(k, 1 + ceil_sqrt(e + 1))
        assert kk >= quarter_ceiling(e), ("inversion", e)
    return limit


def six_regimes():
    """(16) for 5 <= k <= 1024 and all t = 2k-l-u in [0,2k], from (15) with F bounded by (3)
    and the rectangle bound; the radical sqrt(2h) is taken as a lower integer approximation (safe direction)."""
    for k in range(5, 1025):
        h = (k - 1) // 4
        f = k * k - (k * isqrt(2 * h * 10 ** 8)) // 10 ** 4 + (k + 1) // 2 + h
        for t in range(2 * k + 1):
            e = min(t + f, t + ((2 * k - t) ** 2) // 4)
            assert k * k + 2 * k - e >= 0
            assert 2 * (k * k + 2 * k - e) ** 2 >= k ** 3
    for b in (1, 2, 3, 4, 8, 19, 123, 3072, 65536, 10 ** 16, 10 ** 32):
        for k in range(4 * b + 1, 4 * b + 5):
            val = 8 * k - 32 * b - 9
            assert val <= 0 or val * val <= 1152 * b
    return True


def comparison_table():
    rows = []
    for e in (5, 9, 21, 100, 10 ** 4, 10 ** 6):
        rows.append((e, li_cre(e), theorem3_bound(e), corollary5_bound(e)))
    for e in range(0, 20001):
        t3, c5 = theorem3_bound(e), corollary5_bound(e)
        assert c5 <= t3 <= li_cre(e)
        if e >= 9:
            assert t3 < li_cre(e)
    for e in range(5, 21):  # Li's middle branch, (3.2)
        assert li_cre(e) == e - 4
    assert rows == [(5, 1, 1, 1), (9, 5, 4, 4), (21, 16, 15, 15), (100, 90, 88, 88),
                    (10 ** 4, 9900, 9898, 9897), (10 ** 6, 999000, 998998, 998989)], rows
    return rows


def main():
    assert sum(selector(n) for n in (2, 4, 6, 8)) == 1024
    tri = triangular()
    for m in range(64, 4098, 2):
        construction_sizes(m)
    n, p, q, deficit, B = construction_sizes(64)
    for nn in list(range(80, 301, 2)) + [4096]:
        auxiliary_inequalities(nn)
    print(f"Theorem 1 models: 1024 shift operators with independent interior equations, "
          f"{tri} toy triangular arrays spanning dimension at least 4.")
    print(f"At m=64: n={n}, p={p}, q={q}, deficit {deficit}, forced count B={B}.")
    print(f"Corollary 2 model: {restoration()} restorations recover a section.")
    w22, c22 = matrix_space_excess(2, 2)
    w23, c23 = matrix_space_excess(2, 3)
    assert (w22, w23) == (1, 2) and (c22, c23) == (67, 2825)
    hyp = sum(hyperplanes_product_spanned(r, c) for r, c in ((2, 2), (2, 3), (3, 3), (3, 4)))
    cases = rectangle_arithmetic()
    print(f"Theorem 3 models: max R(U)-dim U is {w22} on {c22} binary 2x2 spaces and {w23} on "
          f"{c23} binary 2x3 spaces; {hyp} binary hyperplanes product-spanned; "
          f"{cases} rectangle cases.")
    pairs = joint_pairs()
    total, removed = pruning()
    blocks = block_inequalities()
    six_regimes()
    inv = inversion(10 ** 6)
    print(f"Theorem 4 models: {pairs} jointly independent pairs, {total} operator spaces "
          f"({removed} pruned), {blocks} block inequalities, inversion for all e <= {inv}.")
    for e, li, t3, c5 in comparison_table():
        print(f"e={e}: Li (3.2) {li}, Theorem 3 {t3}, Corollary 5 {c5}")
    print("All assertions passed.")


if __name__ == "__main__":
    main()
