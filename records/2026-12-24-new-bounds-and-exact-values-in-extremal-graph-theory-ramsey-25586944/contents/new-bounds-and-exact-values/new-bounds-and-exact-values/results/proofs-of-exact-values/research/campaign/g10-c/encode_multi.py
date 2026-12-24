#!/usr/bin/env python3
"""Generalisation of encode_col.py to any number of columns of size > 3.  Proofs: MULTI.md.

Usage: python3 encode_multi.py m n E bigs out.cnf --w0=D --t0=T [--thru=i,j,..] [--nosym]
  bigs = 0 (none) or the sizes > 3, comma separated, non-increasing, e.g. 5,4
  thru = indices (>= 1, into bigs) of the further big columns through row 0
All other columns have size 2 or 3.  `python3 encode_multi.py --cases m n E` lists every
(bigs,w0,t0,thru) needed to refute E edges when all columns have degree >= 2.

Variables beyond encode_col.py: y[i][a] row a is in L_i; s[i][a,b] <-> y[i][a] & y[i][b].
"""
import itertools
import sys

from encode_col import Enc, counter, write_dimacs
from profiles import profiles


def params(m, n, E, bigs):
    """(t3, graph edges, W, q, slack) for the profile; bigs = tuple of the sizes > 3."""
    n1, E1 = n - len(bigs), E - sum(bigs)
    t3 = E1 - 2 * n1
    t2 = n1 - t3
    assert t3 >= 0 and t2 >= 0 and all(s > 3 for s in bigs)
    assert list(bigs) == sorted(bigs, reverse=True)
    W = 2 * t2 + 6 * t3 + sum(s * (s - 1) for s in bigs)
    Q = 2 * t2 + 12 * t3 + sum(s * (s - 1) ** 2 for s in bigs)
    q = W // m
    return t3, W // 2, W, q, m * m - m - W + Q - ((2 * q + 1) * W - q * (q + 1) * m)


def cases(m, n, E, bigs):
    """All (w0,t0,thru) needed for the cover (Lemma 4')."""
    t3, _, W, q, slack = params(m, n, E, bigs)
    out = []
    for r in range(max(len(bigs), 1)):
        for thru in itertools.combinations(range(1, len(bigs)), r):
            # equal sizes are interchangeable: take the lowest indices first
            if any(i - 1 >= 1 and bigs[i - 1] == bigs[i] and i - 1 not in thru for i in thru):
                continue
            base = sum(bigs[i] - 1 for i in thru) + (bigs[0] - 1 if bigs else 0)
            for w0 in range(base if bigs else -(-W // m), m):
                if (w0 - q) * (w0 - q - 1) <= slack:
                    for t0 in range(min(t3, (w0 - base) // 2) + 1):
                        out.append((w0, t0, thru))
    return out


def build(m, n, E, bigs, w0=0, t0=0, thru=(), sym=True):
    enc = Enc()
    t3, edges, W, q, slack = params(m, n, E, bigs)
    V, P = range(m), list(itertools.combinations(range(m), 2))
    g = {}
    for a, b in P:
        g[a, b] = g[b, a] = enc.new()
    # big columns: size, clique, pairwise at most one common row
    y = [[enc.new() for _ in V] for _ in bigs]
    s = []
    for i, size in enumerate(bigs):
        enc.card("equals", y[i], size)
        si = {}
        for a, b in P:
            v = si[a, b] = enc.new()
            enc.add([-v, y[i][a]])
            enc.add([-v, y[i][b]])
            enc.add([v, -y[i][a], -y[i][b]])
            enc.add([-v, g[a, b]])
        s.append(si)
    for si, sj in itertools.combinations(s, 2):
        for p in P:
            enc.add([-si[p], -sj[p]])
    # 4-cycle a-c-b-d  =>  a,b in a common big column; triangle on a pair of L_i => in L_i
    h = {}
    for a, b in P:
        others = [c for c in V if c not in (a, b)]
        for c in others:
            v = h[a, b, c] = enc.new()
            enc.add([-v, g[a, c]])
            enc.add([-v, g[b, c]])
            enc.add([v, -g[a, c], -g[b, c]])
            for i in range(len(bigs)):
                enc.add([-s[i][a, b], -v, y[i][c]])
        for c, d in itertools.combinations(others, 2):
            enc.add([-h[a, b, c], -h[a, b, d]] + [si[a, b] for si in s])
    # triangles: t3 columns of size 3, and C(size,3) inside each big column
    tri = []
    for a, b, c in itertools.combinations(V, 3):
        v = enc.new()
        tri.append(v)
        enc.add([-v, h[a, b, c]])
        enc.add([-v, g[a, b]])
        enc.add([v, -h[a, b, c], -g[a, b]])
    total = t3 + sum(k * (k - 1) * (k - 2) // 6 for k in bigs)
    if total:
        enc.card("equals", tri, total)
    else:
        for v in tri:
            enc.add([-v])
    enc.card("equals", [g[p] for p in P], edges)
    ge = [counter(enc, [g[a, b] for b in V if b != a]) for a in V]
    # Lemma 2 budget, as in encode_col.py
    budget = slack // 2
    if budget < 0:
        enc.add([])
    cost = []
    for a in V:
        for i in range(1, m):
            hi, lo = q + 1 + i, q - i + 1
            if hi <= m - 1:
                cost.append((ge[a][hi], i))
            if 1 <= lo <= m - 1:
                cost.append((-ge[a][lo], i))
    for a, b in P:
        v = enc.new()
        enc.add([v, g[a, b]] + [h[a, b, c] for c in V if c not in (a, b)])
        cost.append((v, 1))
    lits = []
    for v, w in cost:
        if w > budget:
            enc.add([-v])
            continue
        lits.append(v)
        for _ in range(w - 1):      # fresh copies, so the totalizer sees distinct inputs
            z = enc.new()
            enc.add([-v, z])
            lits.append(z)
    if 0 < budget < len(lits):
        enc.card("atmost", lits, budget)
    if sym:
        for b in range(1, m):
            enc.add([g[0, b] if b <= w0 else -g[0, b]])
        for a in (range(bigs[0]) if bigs else V):
            if a and w0 + 1 <= m - 1:
                enc.add([-ge[a][w0 + 1]])
        # blocks of neighbours of row 0: L_0, the columns in thru, t0 pairs, singles
        blocks, k = {}, 1
        for i in ((0,) if bigs else ()) + tuple(thru):
            blocks[i] = set(range(k, k + bigs[i] - 1))
            k += bigs[i] - 1
        pairs = [{k + 2 * i, k + 2 * i + 1} for i in range(t0)]
        assert k + 2 * t0 - 1 <= w0
        for i in range(len(bigs)):
            if i in blocks:
                for a in V:
                    enc.add([y[i][a] if a == 0 or a in blocks[i] else -y[i][a]])
            else:
                enc.add([-y[i][0]])
        groups = list(blocks.values()) + pairs
        for a, b in itertools.combinations(range(1, w0 + 1), 2):
            joined = any({a, b} <= B for B in groups)
            enc.add([g[a, b] if joined else -g[a, b]])
        for v in range(w0 + 1, m - 1):
            for i in range(1, w0 + 1):
                for j in range(1, i):
                    enc.add([-g[i, v], -g[j, v + 1]])
                enc.add([g[k_, v] for k_ in range(1, w0 + 1)] + [-g[i, v + 1]])
    return enc, g, y


def all_cases(m, n, E):
    for sizes, *_ in profiles(m, n, E):
        bigs = tuple(sorted((k for k in sizes for _ in range(sizes[k]) if k > 3), reverse=True))
        for c in cases(m, n, E, bigs):
            yield (bigs,) + c


def main():
    if sys.argv[1] == "--cases":
        for bigs, w0, t0, thru in all_cases(*map(int, sys.argv[2:5])):
            print(",".join(map(str, bigs)) or "0", "--w0=%d --t0=%d" % (w0, t0)
                  + (" --thru=" + ",".join(map(str, thru)) if thru else ""))
        return
    pos = [a for a in sys.argv[1:] if not a.startswith("--")]
    opt = dict((a[2:] + "=1").split("=")[:2] for a in sys.argv[1:] if a.startswith("--"))
    if set(opt) - {"w0", "t0", "thru", "nosym"}:
        sys.exit("unknown option")
    m, n, E = map(int, pos[:3])
    bigs = () if pos[3] == "0" else tuple(map(int, pos[3].split(",")))
    thru = tuple(map(int, opt["thru"].split(","))) if "thru" in opt else ()
    case = (int(opt.get("w0", 0)), int(opt.get("t0", 0)), thru)
    if "nosym" not in opt and case not in cases(m, n, E, bigs):
        sys.exit("not a case of this profile (see --cases)")
    enc, _, _ = build(m, n, E, bigs, *case, sym="nosym" not in opt)
    write_dimacs(enc, pos[4])
    print("vars=%d clauses=%d params=%s" % (enc.nv, len(enc.clauses), params(m, n, E, bigs)))


if __name__ == "__main__":
    main()
