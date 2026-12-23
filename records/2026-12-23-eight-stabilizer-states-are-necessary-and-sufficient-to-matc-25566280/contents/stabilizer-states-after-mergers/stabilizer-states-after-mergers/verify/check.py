"""Exact finite data for the stabilizer merger problem. Python 3.9+, standard library.

Source of the input: Z. Diao, Hexagon 2612.01834v1, §§4–6, Table 1.
This implementation counts intersections of actual subgroups by a superset sum.
No entropies are computed numerically. The infinite lower bound is in the note.
"""
if not __debug__:
    raise SystemExit("Verification requires assertions. Remove -O.")

from itertools import combinations, product
from collections import Counter
from hashlib import sha256

LABELS = "x1 x2 x3 x4 y1 y2 y3 y4 a q12 q34 q13 q24 q23 c d".split()
ALL = (1 << 16) - 1
# lambda, ordered basis of the quotient kernel's projection to the first factor
ROWS = (
    (2, (36, 16, 14)), (22, (48, 18, 1)), (1, (8, 7, 2)), (13, (40, 4)),
    (6, (48, 28, 2)), (18, (16, 4, 3)), (5, (40, 12, 1)), (9, (34, 8)),
    (4, (19, 13)), (16, (48, 16)), (8, (40, 8)), (7, (36, 2)),
    (31, (34, 4)), (19, (7, 1)), (24, (32, 6)), (11, (44, 6)),
)
COMM = (8, 18, 18, 0, 7, 30, 22, 8, 6, 18, 12, 5, 4, 2, 1)
# The right sides in each additive model are dot products with these masks.
# Unlisted labels use the zero form.
FORMS = {
    1: {"x1": 6, "y3": 5}, 2: {"x1": 2, "y1": 2}, 6: {"d": 2},
    16: {"x1": 18}, 30: {"x1": 2}, 32: {"x1": 18, "q12": 48},
    34: {"y4": 2}, 38: {"x1": 6, "q13": 4},
}


def span(gens):
    out = {0}
    for g in gens:
        out |= {g ^ v for v in out}
    return out


def dot(a, b):
    return bin(a & b).count("1") % 2


def beta(u, v, comm=COMM):
    val = 2 if u & v & 8 else 0  # the fourth bit in one-based numbering
    for (i, j), c in zip(combinations(range(6), 2), comm):
        if u & (1 << j) and v & (1 << i):
            val ^= c
    return val


def rhs(i, v):
    return int(i == 0 and v in (42, 58))


def group_checks(comm=COMM):
    assert len(comm) == 15 and all(0 <= x < 32 for x in comm)
    assert beta(2, 1, comm) == 8 and beta(1, 2, comm) == 0
    # A bilinear cocycle gives associativity. Check the entire cocycle table too.
    b = [[beta(u, v, comm) for v in range(64)] for u in range(64)]
    assert all(b[u][v] ^ b[u ^ v][w] == b[v][w] ^ b[u][v ^ w]
               for u, v, w in product(range(64), repeat=3))
    for i, (mask, gens) in enumerate(ROWS):
        U = span(gens)
        assert len(U) == 1 << len(gens) and 0 < mask < 32
        for u in U:
            for v in U:
                assert dot(mask, b[u][v]) == rhs(i, u) ^ rhs(i, v) ^ rhs(i, u ^ v)
            for v in range(64):
                assert dot(mask, b[u][v] ^ b[v][u]) == 0


def projection_sizes(forms=None):
    """Count kernel elements in all intersections, then take exact log indices."""
    counts = [0] * (ALL + 1)
    for u in range(64):
        visible = []
        for i, (lam, gens) in enumerate(ROWS):
            if u in span(gens):
                val = rhs(i, u) if forms is None else dot(forms.get(LABELS[i], 0), u)
                visible.append((1 << i, lam, val))
        for z in range(32):
            m = sum(bit for bit, lam, val in visible if dot(lam, z) == val)
            counts[m] += 1
    for i in range(16):
        b = 1 << i
        for m in range(ALL + 1):
            if not (m & b):
                counts[m] += counts[m | b]
    assert counts[0] == 2048 and counts[-1] == 1
    assert all(k > 0 and k & (k - 1) == 0 for k in counts)
    return [12 - k.bit_length() for k in counts]


def profile(f):
    assert f[0] == 0 and f[ALL] == 11
    h = [a + b - 11 for a, b in zip(f, reversed(f))]
    assert h[0] == h[ALL] == 0 and min(h) == 0 and h == h[::-1]
    return h


def cut(names):
    names = names.split()
    assert len(names) == len(set(names))
    return sum(1 << LABELS.index(s) for s in names)


def signed_terms():
    """Diao's directed functional, expanded with multiplicity (positive first)."""
    rows = [(f"q{i}{j}", f"x{i} y{j}", f"y{i} x{j}")
            for i, j in ("12", "34", "13", "24", "23")]
    rows.extend([("c", "q12 q34", "q13 q24"), ("d", "c q23", "x4 y1")])
    for v, p, q in rows:
        x, y, z = map(cut, (v, p, q))
        yield 1, x | y
        yield 1, x | z
        yield -1, x
        yield -1, x | y | z
    for i in (2, 3, 4):
        yield 1, cut(f"x{i} y{i} a")
        yield -1, cut(f"x{i} y{i}")
    yield 1, cut("x1 y1 a")
    yield -1, cut("y1 a")
    yield -1, cut("x1 d y4")
    yield 1, cut("d y4")
    for _ in range(3):
        yield 1, cut("x1 x2 x3 x4 y1 y2 y3 y4")
        yield -1, cut("x1 x2 x3 x4 y1 y2 y3 y4 a")


def equation(a, b, c, d):
    """Canonical equality of unordered pairs, independent of the side written first."""
    return tuple(sorted((tuple(sorted((a, b))), tuple(sorted((c, d))))))


def certificate(h, terms):
    """The sign controls which kind of tight square the proof needs."""
    assert len(terms) == 44
    assert sum(sign * h[a] for sign, a in terms) == -1
    assert all(sum(sign for sign, a in terms if a & (1 << i)) == 0 for i in range(16))
    large = Counter((s, a) for s, a in terms if bin(a).count("1") > 3)
    assert len(large) == 9 and sum(large.values()) == 13
    small = len(terms) - sum(large.values())
    assert small == 31 and small + 3 * sum(large.values()) == 70
    ordinary = special = upper = 0
    seen = Counter()
    for sign, a in large:
        inside = [1 << i for i in range(16) if a & (1 << i)]
        outside = [1 << i for i in range(16) if not a & (1 << i)]
        if sign == -1:
            assert len(inside) in (5, 9)
            for i, j in product(inside, outside):
                assert h[a] + h[a ^ i ^ j] == h[a ^ i] + h[a ^ j]
                seen[equation(a, a ^ i ^ j, a ^ i, a ^ j)] += 1
                if len(inside) == 5:
                    ordinary += 1
                else:
                    special += 1
        else:
            assert sign == 1 and len(inside) == 8
            for i, j in combinations(outside, 2):
                assert h[a] + h[a | i | j] == h[a | i] + h[a | j]
                seen[equation(a, a | i | j, a | i, a | j)] += 1
                upper += 1
    assert (ordinary, special, upper) == (385, 63, 28)
    base = cut("x1 x2 x3 x4 y1 y2 y3 y4")
    z = cut("a")
    shared = {equation(base, base | z | (1 << j), base | z, base | (1 << j))
              for j in range(9, 16)}
    assert len(seen) == 469 and Counter(seen.values()) == {1: 462, 2: 7}
    assert {k for k, v in seen.items() if v == 2} == shared
    return ordinary + special + upper


def witnesses(target_f, forms):
    h = profile(target_f)
    wrong = []
    for w, coeffs in forms.items():
        assert 0 < w < 64 and all(k in LABELS and 0 <= v < 64 for k, v in coeffs.items())
        a = sum(1 << i for i, (_, basis) in enumerate(ROWS) if w in span(basis))
        assert bin(a).count("1") == 3
        f = projection_sizes(coeffs)
        assert [m for m in range(ALL + 1) if f[m] != target_f[m]] == [a]
        assert f[a] == target_f[a] + 1
        s = profile(f)
        assert {m for m in range(ALL + 1) if s[m] != h[m]} == {a, ALL ^ a}
        assert sum(sign * s[b] for sign, b in signed_terms()) == 0
        wrong.append(a)
    signatures = [tuple((a >> i) & 1 for a in wrong) for i in range(16)]
    assert len(set(signatures)) == 16
    assert len(wrong) == len(set(wrong)) == 8
    covered = sum(any((a >> i ^ a >> j) & 1 for a in wrong)
                  for i, j in combinations(range(16), 2))
    assert covered == 120
    return covered


def main():
    group_checks()
    f = projection_sizes()
    h = profile(f)
    assert certificate(h, list(signed_terms())) == 476
    assert [h[1 << i] for i in range(16)] == [4, 4, 4, 5, 4, 4, 4, 5] + [5] * 8
    assert witnesses(f, FORMS) == 120
    print("Target group and 16 normal kernels checked on 2048 elements")
    print("Target cut profile SHA256", sha256(bytes(h)).hexdigest())
    print("Separator score -1, 31 small terms, 13 large terms, 476 indexed checks, 469 distinct equations")
    print("8 binary codes checked on all 65536 subsets each, 120 pair mergers covered")


if __name__ == "__main__":
    main()
