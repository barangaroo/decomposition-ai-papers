"""Counts of minimum-perimeter animals by symmetry (Theorem 17 of the paper), standard library only.

fixed(d, n, h): number of translation classes of n-cell minimizers fixed by every element of the
    subgroup h of the point group of the square (d = 4) or hexagonal (d = 6) grid, computed by the
    corner-product rule of Theorem 17 (sum over invariant envelopes of a coefficient of a product of
    corner series).
exact(d, n): number of translation classes whose stabilizer is exactly h, for every subgroup h
    (Moebius inversion over the subgroup lattice).
count(d, n): (G, J, rotation classes, congruence classes), where G is the number of translation
    classes and J the number with a nontrivial symmetry.

All arithmetic is exact integer arithmetic. Power series are multiplied by packing their
(nonnegative) coefficients into one Python integer (Kronecker substitution).
"""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")
from functools import lru_cache
from itertools import permutations, product
from math import isqrt


# ---------------------------------------------------------------- power series, nonnegative

def mul(a, b, K):
    """Truncated product of two coefficient lists with nonnegative integer entries."""
    a, b = a[:K + 1], b[:K + 1]
    assert min(a) >= 0 and min(b) >= 0
    top = max(a) * max(b) * (min(len(a), len(b)))
    w = (top.bit_length() + 8) // 8 + 1
    A = int.from_bytes(b"".join(x.to_bytes(w, "little") for x in a), "little")
    B = int.from_bytes(b"".join(x.to_bytes(w, "little") for x in b), "little")
    raw = (A * B).to_bytes(w * (len(a) + len(b)), "little")
    return [int.from_bytes(raw[i * w:(i + 1) * w], "little") for i in range(K + 1)]


def inflate(a, h, K):
    """a(q^h), truncated."""
    out = [0] * (K + 1)
    for i, x in enumerate(a):
        if i * h > K:
            break
        out[i * h] = x
    return out


def times_sparse(c, j, terms, K):
    """Multiply c in place by 1 + q^j + ... + q^((terms-1) j)."""
    for i in range(K, -1, -1):
        s = 0
        for t in range(1, terms):
            if i - t * j >= 0:
                s += c[i - t * j]
        c[i] += s


@lru_cache(None)
def series(name, K):
    """Corner series of Theorem 17, coefficients 0..K."""
    c = [1] + [0] * K
    if name in ("P", "F0", "F1"):
        steps = {"P": [1], "F0": [1], "F1": [4]}[name]
        for step in steps:
            m = step
            while m <= K:
                for i in range(m, K + 1):
                    c[i] += c[i - m]
                m += step
    if name == "S":                      # prod_{j odd} (1 + q^j)
        for j in range(1, K + 1, 2):
            times_sparse(c, j, 2, K)
    if name == "F0":                     # P(q) B(q^2) prod_{m odd} (1 + q^{3m})
        for j in range(2, K + 1, 2):
            times_sparse(c, j, 2, K)
        for j in range(3, K + 1, 6):
            times_sparse(c, j, 2, K)
    if name == "F1":                     # P(q^4) B(q)^2 B(q^6)
        for j in range(1, K + 1):
            times_sparse(c, j, 2, K)
            times_sparse(c, j, 2, K)
        for j in range(6, K + 1, 6):
            times_sparse(c, j, 2, K)
    if name == "S0":                     # prod_{j odd} (1 + q^j + q^{2j})
        for j in range(1, K + 1, 2):
            times_sparse(c, j, 3, K)
    if name == "S1":                     # prod_{j even} (1 + q^j + q^{2j})
        for j in range(2, K + 1, 2):
            times_sparse(c, j, 3, K)
    assert c[0] == 1 and min(c) >= 0
    return tuple(c)


@lru_cache(None)
def polynomial(orbits, K):
    """Product over corner orbits (type, size) of series(type)(q^size), coefficients 0..K."""
    a = [1] + [0] * K
    for t, size in orbits:
        a = mul(a, inflate(series(t, K // size), size, K), K)
    return tuple(a)


# ---------------------------------------------------------------- point groups and subgroups

@lru_cache(None)
def group(d):
    """Elements (perm, signs). d = 6: permutations of (x, y, -x-y) with a common sign.
    d = 4: signed permutations of the diagonal coordinates (u, v)."""
    assert d in (4, 6)
    size = d // 2
    signs = [(1,) * 3, (-1,) * 3] if d == 6 else list(product((1, -1), repeat=2))
    return tuple((p, s) for p in permutations(range(size)) for s in signs)


def compose(A, B):
    p, s = A
    f, h = B
    return tuple(f[j] for j in p), tuple(s[i] * h[j] for i, j in enumerate(p))


@lru_cache(None)
def groups(d):
    """All subgroups, as frozensets of indices into group(d), largest first."""
    G = group(d)
    op = [[G.index(compose(g, h)) for h in G] for g in G]
    seq = [frozenset([0])]
    seen = set(seq)
    for h in seq:
        for i in range(1, len(G)):
            if i in h:
                continue
            k = list(h) + [i]
            for x in k:
                for y in k:
                    if op[x][y] not in k:
                        k.append(op[x][y])
            r = frozenset(k)
            if r not in seen:
                seen.add(r)
                seq.append(r)
    assert len(seq) == (16 if d == 6 else 10)
    return tuple(sorted(seq, key=lambda r: (-len(r), sorted(r))))


@lru_cache(None)
def orbit_types(d, h, flags=0):
    """Corner orbits of subgroup h: (series name, orbit size). flags: types of the four square corners."""
    elements = [group(d)[i] for i in h]
    corners = list(permutations(range(3), 2)) if d == 6 else list(product(range(2), repeat=2))
    rest = set(corners)
    result = []
    while rest:
        r = min(rest)
        orbit = set()
        sym = False
        for p, s in elements:
            if d == 6:
                out = tuple(p.index(j) for j in r)
                swap = s[0] < 0
                if swap:
                    out = out[::-1]
            else:
                out = tuple(r[u] ^ (s[i] < 0) for i, u in enumerate(p))
                swap = p[0] == 1
                assert flags[corners.index(r)] == flags[corners.index(out)]
            if out == r and swap:
                sym = True
            orbit.add(out)
        assert orbit <= rest
        rest -= orbit
        if d == 6:
            kind = "S" if sym else "P"
        else:
            kind = ("S" if sym else "F") + str(flags[corners.index(r)])
        result.append((kind, len(orbit)))
    return tuple(sorted(result))


# ---------------------------------------------------------------- invariant envelopes

def square_envelopes(n, p, h):
    bound = isqrt(p * p + 4 - 8 * n)
    for w in range(max(2, (p - bound + 1) // 2), min(p - 2, (p + bound) // 2) + 1):
        side = (w, p - w)
        if not all(tuple(side[k] for k in u) == side and
                   sum((s[i] < 0) * (side[u[i]] - 1) for i in range(2)) % 2 == 0
                   for u, s in (group(4)[j] for j in h)):
            continue
        for e in (0, 1):
            deficit = (w * (p - w) + (1 - 2 * e) * (w * (p - w) % 2)) // 2 - n
            if deficit >= 0:
                yield deficit, tuple((i + j + e) % 2 for i in (0, w - 1) for j in (0, p - w - 1))


def hex_envelopes(n, p, h):
    G = group(6)
    zero = any(G[i][1][0] < 0 for i in h)          # a sign change forces z = 0
    if zero and p % 2 == 0:
        return
    image = {G[i][0] for i in h}
    transitive = len({u[0] for u in image}) == 3
    bound = 2 * (1 + isqrt((p * p + 3) // 12 - n)) + 2
    if transitive:
        if p % 3:
            return
        pairs = [(p // 3, p // 3)]
    else:
        full = range(max(1, p // 3 - bound), min(p - 1, p // 3 + bound + 1))
        # a transposition fixes two equal widths; relabel them as A, B
        pairs = ((a, a) for a in full) if len(image) == 2 else product(full, repeat=2)
    for a, b in pairs:
        c = p - a - b
        if c <= 0:
            continue
        lpr = a + b - 1 - c
        middle = lpr // 2
        for l in ([middle] if zero else range(middle - bound, middle + bound + 1)):
            r = lpr - l
            if not (0 <= l < min(a, b) and 0 <= r < min(a, b)):
                continue
            deficit = a * b - (l * (l + 1) + r * (r + 1)) // 2 - n
            if deficit >= 0:
                yield deficit, 0


def perimeter_parameter(d, n):
    return isqrt(2 * d * n - (4 if d == 6 else 5)) + 1


def fixed(d, n, h):
    assert n >= 1 and h in groups(d)
    if n == 1:
        return 1
    p = perimeter_parameter(d, n)
    cap = (p * p + (3 if d == 6 else 4)) // (2 * d) - n
    assert cap >= 0, "capacity"
    total = 0
    for k, flags in (hex_envelopes if d == 6 else square_envelopes)(n, p, h):
        assert 0 <= k <= cap
        total += polynomial(orbit_types(d, h, flags), cap)[k]
    return total


def exact(d, n, symmetric_only=False):
    found = {}
    for h in groups(d):
        if symmetric_only and len(h) == 1:
            continue
        total = fixed(d, n, h)
        found[h] = total - sum(v for k, v in found.items() if k > h)
        assert found[h] >= 0
    return found


def rotations(d):
    G = group(d)
    rot = [i for i, (p, s) in enumerate(G) if
           (-1) ** sum(a > b for j, a in enumerate(p) for b in p[j + 1:]) * s[0] * (s[1] if d == 4 else s[0]) > 0]
    assert len(rot) == d
    return rot


def count(d, n):
    e = exact(d, n)
    rot = rotations(d)
    G = sum(e.values())
    one = sum(v * len(h.intersection(rot)) for h, v in e.items())
    free = sum(v * len(h) for h, v in e.items())
    assert one % d == 0 and free % (2 * d) == 0
    return (G, G - e[frozenset({0})], one // d, free // (2 * d))
