"""Enumeration of window colourings of C_9 (2026-12-24) for the alpha(C_9^4) <= 348 case analysis.
Edge i is the window {i, i+1} along an axis. Colour 0 = loose (<= 77 points), colours 1.. = rigid (78 points) windows,
equal colour = equal template. All colourings (no symmetry reduction): rigid edges get a set partition (restricted growth labels).
Rule B1: a slice whose two windows are rigid with different colours -> N <= 33 + 4*78 = 345.
Rule A(w): exists disjoint R = U R_c (R_c subset of slices lying in a colour-c window, |R_c| >= 3), Delta = sum(|R_c| - 2) >= 2,
           covered by M colour-c windows, with w*M < 45*(Delta - 1).   (w = 12 in round 1, w = 10 in round 2.)"""
import itertools, sys
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")
def colourings():
    for mask in range(1 << 9):
        rigid = [i for i in range(9) if mask >> i & 1]
        if 9 - len(rigid) > 4: continue
        # restricted growth strings over rigid edges
        def rg(k, cur, mx):
            if k == len(rigid):
                col = [0] * 9
                for e, c in zip(rigid, cur): col[e] = c
                yield tuple(col); return
            for c in range(1, mx + 2):
                yield from rg(k + 1, cur + [c], max(mx, c))
        yield from rg(0, [], 0)
def B1(col):
    return any(col[(i - 1) % 9] and col[i] and col[(i - 1) % 9] != col[i] for i in range(9))
def min_cover(col, c, Rc):
    edges = [e for e in range(9) if col[e] == c]
    for m in range(len(edges) + 1):
        for es in itertools.combinations(edges, m):
            if Rc <= {s for e in es for s in (e, (e + 1) % 9)}: return m
    return None
def A(col, w):
    colours = sorted(set(col) - {0})
    avail = {c: {s for e in range(9) if col[e] == c for s in (e, (e + 1) % 9)} for c in colours}
    opts = {}
    for c in colours:
        o = [frozenset()]
        for k in range(3, len(avail[c]) + 1):
            o += [frozenset(x) for x in itertools.combinations(sorted(avail[c]), k)]
        opts[c] = o
    def rec(i, used, delta, M):
        if i == len(colours):
            return delta >= 2 and w * M < 45 * (delta - 1)
        c = colours[i]
        for Rc in opts[c]:
            if Rc & used: continue
            m = min_cover(col, c, Rc) if Rc else 0
            if rec(i + 1, used | Rc, delta + (len(Rc) - 2 if Rc else 0), M + m): return True
        return False
    return rec(0, frozenset(), 0, 0)
def dihedral(col):
    out = set()
    for r in range(9):
        a = tuple(col[(e + r) % 9] for e in range(9))
        b = tuple(col[(-e - 1 + r) % 9] for e in range(9))     # reflection of the cycle: edge e -> edge -e-1
        for x in (a, b):
            ren = {}; y = []
            for c in x:
                if c == 0: y.append(0)
                else: ren.setdefault(c, len(ren) + 1); y.append(ren[c])
            out.add(tuple(y))
    return out
def mu2count(col):
    return sum(1 for m in range(9) if col[m] and col[(m - 1) % 9])
if __name__ == '__main__':
    allc = list(colourings()); print('colourings with <= 4 loose windows', len(allc))
    assert len(allc) == 113583 and len(set(allc)) == len(allc)
    surv1 = [c for c in allc if not B1(c) and not A(c, 12)]
    print('survivors of round 1', len(surv1))
    TA, TB, TC = (0, 0, 1, 0, 2, 2, 0, 3, 3), (0, 0, 1, 1, 0, 2, 0, 3, 3), (0, 1, 0, 2, 0, 3, 0, 4, 4)
    orb = {n: dihedral(t) for n, t in (('TA', TA), ('TB', TB), ('TC', TC))}
    cls = {}
    for c in surv1:
        k = [n for n in orb if c in orb[n]]
        assert len(k) == 1, ('unexpected survivor', c); cls[k[0]] = cls.get(k[0], 0) + 1
    print('survivor classes', cls)
    assert all(mu2count(c) <= 2 for c in surv1)
    surv2 = [c for c in surv1 if not A(c, 10)]
    print('survivors of round 2', len(surv2), 'all in orbit of TC:', all(c in orb['TC'] for c in surv2))
    assert surv2 and all(c in orb['TC'] for c in surv2)
    # Round 3: T_C forced slice sizes
    w = [77 if TC[i] == 0 else 78 for i in range(9)]
    a0 = sum(w[i] * (-1) ** i for i in range(9)) // 2
    a = [a0]
    for i in range(8): a.append(w[i] - a[-1])
    assert a[8] + a[0] == w[8] and sum(a) == 349 and 2 * 349 == sum(w)
    print('T_C forced slices', a)
