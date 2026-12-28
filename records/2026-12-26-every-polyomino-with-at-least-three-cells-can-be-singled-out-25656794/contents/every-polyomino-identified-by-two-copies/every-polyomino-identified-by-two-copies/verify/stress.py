"""Attempts to break Theorems 1 to 4. Shape handling, enumeration and packing are written again here;
only the frames under test come from construct.py, small.txt and bands.py. Standard library, exact arithmetic."""
import subprocess
import sys
from itertools import product
from pathlib import Path

import bands
import check  # refuses python -O
import construct

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")
HERE = Path(__file__).resolve().parent
MUT = 0
DIRS = ((0, 1), (0, -1), (1, 0), (-1, 0))


def nb(c):
    return ((c[0] + 1, c[1]), (c[0] - 1, c[1]), (c[0], c[1] + 1), (c[0], c[1] - 1))


def images(c):
    out, d = set(), list(c)
    for _ in (0, 1):
        for _ in range(4):
            d = [(y, -x) for x, y in d]
            a, b = min(x for x, _ in d), min(y for _, y in d)
            out.add(tuple(sorted((x - a, y - b) for x, y in d)))
        d = [(-x, y) for x, y in d]
    return out


def free(c):
    return min(images(c))


def grow(shapes):
    return {free(p + (q,)) for p in shapes for c in p for q in nb(c) if q not in p}


def packs(ms, g):
    """Are there g pairwise disjoint sets in ms? Greedy first, then exhaustive."""
    used, n = set(), 0
    for m in ms:
        if used.isdisjoint(m):
            used |= m
            n += 1
    if n >= g:
        return True

    def rec(c, g):
        if g == 0:
            return True
        return any(rec([x for x in c[i + 1:] if x.isdisjoint(m)], g - 1) for i, m in enumerate(c) if len(c) - i >= g)
    return rec(ms, g)


def exact(F, t, top):
    """All free shapes with at most top cells whose packing number in F is exactly t."""
    F, win = set(F), set()
    layer = {frozenset([c]) for c in F}
    for r in range(1, top + 1):
        by = {}
        for m in layer:
            by.setdefault(free(m), []).append(m)
        for q, ms in by.items():
            ms.sort(key=min)
            if packs(ms, t) and not packs(ms, t + 1):
                win.add(q)
        if r < top:
            layer = {m | {d} for m in layer for c in m for d in nb(c) if d in F and d not in m}
    return win


def cells(s):
    return tuple((i, j) for i, r in enumerate(s.split('/')) for j, c in enumerate(r) if c == '#')


def connected_subsets(F, top):
    """Connected subsets of F with at most top cells, grouped by free shape."""
    by, layer = {}, {frozenset([c]) for c in F}
    for r in range(1, top + 1):
        for m in layer:
            by.setdefault(free(m), []).append(m)
        if r < top:
            layer = {m | {d} for m in layer for c in m for d in nb(c) if d in F and d not in m}
    return by


def star(F, P):
    """P packs exactly twice, proper subshapes at least three times, all other shapes at most once."""
    by, sub, p = connected_subsets(set(F), len(F) // 2), set(connected_subsets(set(P), len(P))), free(P)
    assert p in by and sub <= set(by)
    for q, ms in by.items():
        ms.sort(key=min)
        if q == p:
            assert packs(ms, 2) and not packs(ms, 3), q
        elif q in sub:
            assert packs(ms, 3), q
        else:
            assert not packs(ms, 2), q


def small_frames():
    n = 0
    for line in (HERE / 'small.txt').read_text().splitlines():
        p, f = map(cells, line.split())
        star(f, p)
        n += 1
    return n


def large_frames():
    jobs = [('##/##', 2, 9), ('##/##', 3, 8), ('##./.##', 2, 9), ('##./.##', 4, 8), ('#.#/###', 2, 8), ('####/#.../#...', 2, 7), ('.#./###/##.', 3, 7)]
    for s, t, top in jobs:
        F, _ = construct.construct(frozenset(cells(s)), True, t)
        assert exact(F, t, top) == {free(cells(s))}, (s, t)
    return len(jobs)


def attachment():
    """Lemma 2 by brute force: all shapes through order 8, and all shapes of width two through height 9."""
    def copies(O, F):
        return {frozenset(m) for o in O for f in F for m in [[(x - o[0][0] + f[0], y - o[0][1] + f[1]) for x, y in o]] if all(q in F for q in m)}

    def side(P, d):
        h = max(x * d[0] + y * d[1] for x, y in P)
        return [c for c in P if c[0] * d[0] + c[1] * d[1] == h]

    def ray(v, d, n):
        return {(v[0] + d[0] * i, v[1] + d[1] * i) for i in range(1, n + 1)}

    def good(p):
        P, k, O = frozenset(p), len(p), images(p)
        for d in DIRS:
            for v in side(P, d):
                if copies(O, P | ray(v, d, k)) != {P}:
                    continue
                Q = set(P) - {v}
                if not check.connected(Q):
                    return True
                for e in DIRS:
                    h = max(x * e[0] + y * e[1] for x, y in Q)
                    for c in Q:
                        R, q = set(Q), c
                        while q[0] * e[0] + q[1] * e[1] < h:
                            q = (q[0] + e[0], q[1] + e[1])
                            R.add(q)
                        if len(R) <= 2 * k and not copies(O, R | ray(q, e, k)):
                            return True
        return False
    skip = {free(cells('###/##.'))}
    for k in range(1, 12):
        skip |= {free([(i, 0) for i in range(k)]), free([(i, 0) for i in range(k)] + [(0, 1)])}
    shapes, layer = set(), {((0, 0),)}
    for _ in range(7):
        layer = grow(layer)
        shapes |= layer
    for h in range(2, 10):
        for rows in product((1, 2, 3), repeat=h):
            if all(a & b for a, b in zip(rows, rows[1:])):
                shapes.add(free([(x, y) for y, r in enumerate(rows) for x in (0, 1) if r >> x & 1]))
    shapes -= skip
    assert all(good(p) for p in shapes)
    assert not good(cells('###/##.'))      # the excluded pentomino really is an exception
    return len(shapes)


def all_small_frames():
    """Every connected frame through area 9: no count one for k >= 3, and the lower bound of Lemma 1."""
    n, layer = 0, {((0, 0),)}
    for area in range(1, 10):
        for F in layer:
            for t in range(1, area + 1):
                w = exact(F, t, area // t)
                if len(w) == 1:
                    k = len(next(iter(w)))
                    assert k <= 2 or (t >= 2 and area >= max(k * t, (k - 1) * (t + 1)))
            n += 1
        layer = grow(layer)
    return n


def constants():
    """Theorem 2: explicit constants, with the exact cell count of the frame from bands.build."""
    n = 0
    for L in (64, 65, 80, 81, 82, 100, 121, 160, 225, 256):
        for H in range(L, L + 4):
            k = 3 * L + H - 3
            assert (L, H) == ((k + 3) // 4, k - 3 * ((k + 3) // 4) + 3)
            R, groups, width, top = bands.build(L, H)
            q = next(i for i in range(1, L + 1) if i * i >= L)
            m = 6 * q + 2
            assert len(groups) <= 3 * q + 6
            area = 1 + 10 * k + 3 * ((m + 3) * (30 * k + 2) + (m - 1) * 10 * k + 16 * k + len(R))
            assert area ** 2 <= 500 ** 2 * k ** 3
            assert 625 * L * L * (L - 2) >= 8 * k ** 3     # (L sqrt((L-2)/8))^2 >= (k^(3/2)/25)^2
            n += 1
    return n


def must_fail(label, thunk):
    global MUT
    try:
        thunk()
    except (AssertionError, ValueError):
        MUT += 1
        return
    raise AssertionError('mutation accepted: ' + label)


def mutations():
    T, F = (frozenset(cells(s)) for s in ('###/.#.', '.###/###./.###/..#.'))
    check.verify(T, F)
    must_fail('wrong target', lambda: check.verify(frozenset(cells('###/#..')), F))
    for c in sorted(F):
        G = F - {c}
        if check.connected(G):
            must_fail('cell removed', lambda: check.verify(T, G))
    S = frozenset(cells('##./.##'))
    G, d = construct.construct(S, True, 2)
    U = construct.mounted(d['stem'][-1], (0, -1), d['V'])

    def drop(H, t):
        assert exact(H, t, 5) == {free(S)}
    must_fail('full property, wrong target', lambda: star(F, cells('##./.##')))
    must_fail('full property, cells added', lambda: star(set(F) | {(0, 0), (0, 1), (0, 2), (0, 3), (3, 0), (3, 1)}, T))
    G = set(cells('######/#.###.')) - {(1, 0)}  # still packs the L tetromino exactly twice; one smaller shape packs only twice
    assert packs(connected_subsets(G, 4)[free(cells('###/#..'))], 2)
    must_fail('full property, cell removed', lambda: star(G, cells('###/#..')))
    G, d = construct.construct(S, True, 2)
    must_fail('second copy removed', lambda: drop(set(G) - U, 2))
    must_fail('one ordinary arm removed', lambda: drop(set(G) - d['arms'][2], 2))
    must_fail('claimed count off by one', lambda: drop(G, 3))
    must_fail('disconnected target', lambda: construct.construct(frozenset({(0, 0), (2, 0)})))
    must_fail('count one for four cells', lambda: construct.construct(S, False, 1))


if __name__ == '__main__':
    parts = {'small': small_frames, 'large': large_frames, 'attach': attachment, 'frames': all_small_frames, 'constants': constants, 'mutations': mutations}
    got = {k: f() for k, f in parts.items() if len(sys.argv) < 2 or k in sys.argv[1:]}
    if len(sys.argv) < 2:
        for f in ('check', 'construct', 'audit', 'counts', 'bands', 'paths'):
            r = subprocess.run([sys.executable, '-O', str(HERE / (f + '.py'))], capture_output=True, text=True)
            assert r.returncode and 'Verification requires assertions' in r.stderr, f
        assert MUT == 16, MUT
        print(f"STRESS OK: {got['small']} listed frames and {got['large']} constructed frames searched again, Lemma 2 on {got['attach']} shapes, "
              f"all {got['frames']} frames through area 9, constants on {got['constants']} pairs, {MUT} mutations rejected, 6 -O refusals")
    else:
        print('partial run', got, MUT)
