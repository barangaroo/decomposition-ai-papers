"""Second calculation, adversarial cases and cross-checks. Python 3.9+, standard library.

The mathematical calculations below do not import check.py. Only compare_and_mutate
loads it, after the rank, parity, accessibility and counting checks have finished.
"""
if not __debug__:
    raise SystemExit("Verification requires assertions. Remove -O.")

from collections import Counter, deque
from fractions import Fraction
from hashlib import sha256
from importlib.util import module_from_spec, spec_from_file_location
from itertools import combinations, product
from operator import xor
from functools import reduce
from pathlib import Path
import subprocess
import sys

# Independently keyed from Diao's supplementary proof, §17.1. The last data
# on each line represent the action of the bilinear form on the row basis.
SOURCE = """
x1  2  36 16 14 / 8 0 12
x2 22  48 18 1  / 0 12 0
x3  1  8 7 2    / 0 0 0
x4 13  40 4     / 16 0
y1  6  48 28 2  / 0 0 0
y2 18  16 4 3   / 0 0 0
y3  5  40 12 1  / 16 0 0
y4  9  34 8     / 20 0
a   4  19 13    / 12 0
q12 16 48 16    / 0 0
q34 8  40 8     / 0 0
q13 7  36 2     / 24 0
q24 31 34 4     / 24 0
q23 19 7 1      / 0 0
c   24 32 6     / 0 0
d   11 44 6     / 16 0
"""
N = 1 << 16
SITES = range(16)
BITS = tuple(1 << i for i in SITES)
WEIGHTS = (1, 2, 6, 16, 30, 32, 34, 38)
EXPECTED = "5da583bb3ba18e658c6716bc78180324ce02e7c3695355e4708f444303c560fc"


def parity(x):
    p = 0
    while x:
        x &= x - 1
        p ^= 1
    return p


def extend(base, extra):
    """Add binary rows, keeping distinct leading bits in decreasing order."""
    b = list(base)
    for x in extra:
        for r in b:
            x = min(x, x ^ r)
        if x:
            b.append(x)
            b.sort(reverse=True)
    return tuple(b)


def read_source():
    labels, lam, spaces, checks = [], [], [], []
    # Columns of the lower triangular 6 by 6 matrix of central masks.
    columns = ((0, 8, 18, 18, 0, 7), (0, 0, 30, 22, 8, 6),
               (0, 0, 0, 18, 12, 5), (0, 0, 0, 2, 4, 2),
               (0, 0, 0, 0, 0, 1), (0, 0, 0, 0, 0, 0))
    for i, line in enumerate(SOURCE.strip().splitlines()):
        first, second = line.split("/")
        name, k, *gens = first.split()
        labels.append(name)
        lam.append(int(k))
        g, rows = tuple(map(int, gens)), tuple(map(int, second.split()))
        assert len(g) == len(rows) == len(extend((), g))
        for u, expected in zip(g, rows):
            for j in range(6):
                left = sum(parity(lam[i] & columns[j][b]) for b in range(6) if u >> b & 1)
                right = sum(parity(lam[i] & columns[b][j]) for b in range(6) if u >> b & 1)
                assert left % 2 == right % 2 == (expected >> j & 1)
        for a, b in product(range(len(g)), repeat=2):
            assert parity(g[a] & rows[b]) == (i == 0 and {a, b} == {0, 2})
        U = {reduce(xor, (r for r, bit in zip(g, bits) if bit), 0)
             for bits in product((0, 1), repeat=len(g))}
        if i == 0:
            assert {g[0] ^ g[2], g[0] ^ g[1] ^ g[2]} == {42, 58}
        spaces.append(U)
        annihilator = extend((), (r for r in range(1, 64)
                                   if all(not parity(r & u) for u in g)))
        assert len(annihilator) + len(g) == 6
        checks.append(annihilator)
    assert len(set(labels)) == 16
    return labels, lam, spaces, checks


def row_ranks(rows):
    """Rank of the stack of all quotient maps indexed by each subset."""
    basis = [()]
    for block in rows:
        basis.extend([extend(b, block) for b in basis])
    assert len(basis) == N and len(basis[-1]) == 11
    return list(map(len, basis))


def cut_ranks(f):
    return [f[a] + f[-1 - a] - f[-1] for a in range(N)]


def generate_codes(lam, spaces):
    occ = {v: tuple(i for i in SITES if v in spaces[i]) for v in range(1, 64)}
    repeated = {v: t for v, t in occ.items() if len(t) >= 2}
    assert len(repeated) == len(set(repeated.values())) == 18
    assert occ[42] == (0, 7, 15) and occ[58] == (0,)
    for v, t in repeated.items():
        assert len(t) == 3 and set.intersection(*(spaces[i] for i in t)) == {0, v}
        assert len({lam[i] for i in t}) == 3 and reduce(xor, (lam[i] for i in t)) == 0
    # Regenerate the linear forms by transporting a parity along a shortest path.
    paths = {42: [0] * 16}
    queue = deque([42])
    while queue:
        v = queue.popleft()
        for i in repeated[v]:
            row = spaces[i].intersection(repeated)
            for u in sorted(row - paths.keys()):
                k = next(k for k in range(1, 64)
                         if all(parity(k & z) == (z in (v, u)) for z in row))
                add = paths[v].copy()
                add[i] ^= k
                paths[u] = add
                queue.append(u)
    assert set(paths) == set(repeated)
    for w, add in paths.items():
        bad = {v for v, t in repeated.items() if sum(parity(v & add[i]) for i in t) % 2}
        assert bad == {42} ^ {w}
    return paths, {v: sum(BITS[i] for i in t) for v, t in repeated.items()}


def algebra():
    labels, lam, spaces, checks = read_source()
    paths, triples = generate_codes(lam, spaces)
    raw = row_ranks([checks[i] + (lam[i] << 6,) for i in SITES])
    # For a fixed nonzero vector in the common U-space the central equations
    # are inconsistent only at 42 for the exact set {x1,y4,d}.
    target = raw.copy()
    target[triples[42]] += 1
    h = cut_ranks(target)
    assert sha256(bytes(h)).hexdigest() == EXPECTED
    exceptions = {}
    for w in WEIGHTS:
        rows = [checks[i] + ((lam[i] << 6) ^ paths[w][i],) for i in SITES]
        f = row_ranks(rows)
        assert [(a, f[a] - target[a]) for a in range(N) if f[a] != target[a]] == [(triples[w], 1)]
        state = cut_ranks(f)
        exceptions[w] = [a for a in range(N) if h[a] != state[a]]
        assert sorted([triples[w], N - 1 - triples[w]]) == exceptions[w]
        assert all(state[a] == h[a] + 1 for a in exceptions[w])
    edges = list(combinations(BITS, 2))
    choices = [{w for w in WEIGHTS if all(bool(x & a) != bool(y & a) for a in exceptions[w])}
               for x, y in edges]
    assert len(choices) == 120 and all(choices)
    assert {next(iter(c)) for c in choices if len(c) == 1} == set(WEIGHTS)
    # Each histogram counts dot products against all 31 nonzero dual vectors.
    assert Counter(sum(parity(k & l) for l in lam) for k in range(1, 32)) == {
        6: 4, 7: 6, 8: 7, 9: 8, 10: 4, 11: 2}
    assert Counter(sum(parity(k & l) for l in lam[8:]) for k in range(1, 32)) == {
        0: 1, 3: 6, 4: 14, 5: 8, 7: 2}
    assert [parity(3 & l) for l in lam] == [1] * 8 + [0] * 8
    return h, labels, paths, lam


def signed_data(h, lam):
    # Zero-based party numbers, expanded independently, instead of string unions.
    rows = ((9, 0, 5, 4, 1), (10, 2, 7, 6, 3), (11, 0, 6, 4, 2),
            (12, 1, 7, 5, 3), (13, 1, 6, 5, 2), (14, 9, 10, 11, 12),
            (15, 14, 13, 3, 4))
    out = []
    for v, x, y, z, t in rows:
        five = sum(BITS[j] for j in (v, x, y, z, t))
        assert len(extend((), [lam[j] for j in (v, x, y, z, t)])) == 3
        u, w = BITS[x] + BITS[y], BITS[z] + BITS[t]
        assert [h[a] for a in (BITS[v], u, u + BITS[v], w + BITS[v], five)] == [5, 7, 7, 7, 9]
        out.extend(((1, u + BITS[v]), (1, w + BITS[v]), (-1, BITS[v]), (-1, five)))
    for plus, minus, val in ((290, 34, 7), (324, 68, 7), (392, 136, 8),
                             (273, 272, 7), (32896, 32897, 7)):
        assert h[plus] == val and h[minus] == val + (minus == 32897)
        out.extend(((1, plus), (-1, minus)))
    assert h[255] == h[511] == 10
    # Nearest distinct positive integer to 16 or 32 in multiplicative distance.
    assert {h[t] for t in BITS} == {4, 5}
    boundary = Fraction(33, 32)
    assert min(min(Fraction(r, r - 1), Fraction(r + 1, r)) for r in (16, 32)) == boundary
    assert boundary < 2 < boundary**70
    out.extend([(1, 255), (-1, 511)] * 3)
    assert sum(e * h[a] for e, a in out) == -1
    return out


def edge_stress(h, terms):
    # Test the actual accessibility needed for every pair of distinct mergers,
    # allowing the two inside endpoints to coincide. Enumerate both directions.
    pairs = tuple(combinations(BITS, 2))
    assert len([1 for u, v in combinations(pairs, 2) if not set(u).intersection(v)]) == 5460
    large = {(s, a) for s, a in terms if sum(bool(t & a) for t in BITS) > 3}
    checked = coincident = 0
    intervals = set()
    for sign, a in large:
        oriented = [(x, y) if a & x else (y, x) for x, y in pairs if bool(a & x) != bool(a & y)]
        for (x, y), (w, z) in product(oriented, repeat=2):
            if y == z:
                continue
            if sign == 1:
                b, c = a | y, a | z
                assert b & c == a
                other = (b, c, b | c)
                intervals.add((b & c, b | c))
                assert h[b] + h[c] == h[a] + h[b | c]
            else:
                b = (a - x) | z
                other = (a & b, a | b, b)
                intervals.add((a & b, a | b))
                assert h[a] + h[b] == h[a & b] + h[a | b]
            assert all(bool(t & x) == bool(t & y) or bool(t & w) == bool(t & z) for t in other)
            checked += 1
            coincident += int(x == w)
    assert len(intervals) == 469 and coincident == 4676
    assert checked == 7 * 5**2 * 11 * 10 + 9**2 * 7 * 6 + 8**2 * 8 * 7
    allowance = sum(1 if sum(bool(b & a) for b in BITS) <= 3 else 3 for _, a in terms)
    assert allowance == 70 and Fraction(1, 71) * allowance < 1 == Fraction(1, 70) * allowance
    # For k=7 the cheapest sixteen distinct binary words already cost 23 > 21.
    weights = sorted(bin(m).count("1") for m in range(128))
    assert sum(weights[:16]) == 23 > 21
    # The incidence count cannot exclude 15 labels: a seven-cycle attains 15.
    sharp = {0, *BITS[:7], *(BITS[i] + BITS[(i + 1) % 7] for i in range(7))}
    assert len(sharp) == 15 and all(sum(bool(v & i) for v in sharp) == 3 for i in BITS[:7])
    return checked


def rejected(fn, *args):
    try:
        fn(*args)
    except AssertionError:
        return 1
    raise RuntimeError("Undetected corruption: " + fn.__name__)


def compare_and_mutate(h, terms, labels, paths):
    root = Path(__file__).resolve().parent
    spec = spec_from_file_location("first_calculation", root / "check.py")
    mod = module_from_spec(spec)
    spec.loader.exec_module(mod)
    assert mod.LABELS == labels and Counter(mod.signed_terms()) == Counter(terms)
    mod.group_checks()
    f = mod.projection_sizes()
    assert mod.profile(f) == h
    assert {w: {labels[i]: k for i, k in enumerate(paths[w]) if k} for w in WEIGHTS} == mod.FORMS
    assert mod.certificate(h, terms) == 476
    assert mod.witnesses(f, mod.FORMS) == 120
    n = rejected(mod.certificate, h, terms[1:])
    n += rejected(mod.certificate, h, [(-1, terms[0][1])] + terms[1:])
    n += rejected(mod.group_checks, mod.COMM[:-1] + (0,))
    for a in (255 + 512 + 1024, 511 - 1 + 1024, 563 - 1 + 4096):
        broken = h.copy()
        assert a not in {b for _, b in terms}
        broken[a] += 1
        broken[-1 - a] += 1
        n += rejected(mod.certificate, broken, terms)
    for w in WEIGHTS:
        n += rejected(mod.witnesses, f, {u: m for u, m in mod.FORMS.items() if u != w})
    n += rejected(mod.witnesses, f, mod.FORMS | {1: {}})
    for name in ("check.py", "stress.py"):
        run = subprocess.run([sys.executable, "-I", "-B", "-O", str(root / name)],
                             capture_output=True, text=True)
        assert run.returncode != 0 and "Remove -O" in run.stderr
        n += 1
    assert n == 17
    return n


def main():
    h, labels, paths, lam = algebra()
    terms = signed_data(h, lam)
    cases = edge_stress(h, terms)
    n = compare_and_mutate(h, terms, labels, paths)
    print("Independent binary row ranks and regenerated linear forms agree on all 65536 subsets")
    print("Target cut profile SHA256", sha256(bytes(h)).hexdigest())
    print(cases, "ordered two-merger cases checked for accessible corners")
    print(n, "invalid inputs or unsafe runs rejected, including both -O tests")


if __name__ == "__main__":
    main()
