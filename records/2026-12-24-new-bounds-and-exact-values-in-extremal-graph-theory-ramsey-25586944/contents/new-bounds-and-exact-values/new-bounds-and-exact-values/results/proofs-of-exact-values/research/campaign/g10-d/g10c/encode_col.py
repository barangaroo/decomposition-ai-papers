#!/usr/bin/env python3
"""CNF encoder on the collinearity graph of the rows.  See README.md for the proofs.

Usage: python3 encode_col.py m n E big out.cnf --w0=D --t0=T [--nosym]
  big = 0 : profile "all columns have size 2 or 3";
  big = s >= 4 : profile "one column L of size s, the others of size 2 or 3".
The number of size-3 columns, t3, and the edge count of the graph are determined by m,n,E,big.

Variables: g[a][b] rows a,b are collinear (share a column); h[a][b][c] <-> g[a][c] & g[b][c];
T[a][b][c] <-> triangle; exact unary degree counters; u[a][b]: a,b at graph distance > 2.
"""
import itertools
import sys

from pysat.card import CardEnc, EncType


class Enc:
    def __init__(self):
        self.nv = 0
        self.clauses = []

    def new(self):
        self.nv += 1
        return self.nv

    def add(self, cl):
        self.clauses.append(list(cl))

    def card(self, kind, lits, bound):
        if kind == "equals" and bound > len(lits):   # impossible: more than there are
            self.clauses.append([])
            return
        cnf = getattr(CardEnc, kind)(lits=lits, bound=bound, top_id=self.nv,
                                     encoding=EncType.totalizer)
        self.nv = max(self.nv, cnf.nv)
        self.clauses.extend(cnf.clauses)


def counter(enc, vec):
    """ge[t] <-> at least t of vec are true, for 1 <= t <= len(vec) (ge[0] unused)."""
    prev = [None]
    for v in vec:
        cur = [None]
        for t in range(1, len(prev) + 1):
            w = enc.new()
            a = prev[t] if t < len(prev) else False     # >= t without v
            b = prev[t - 1] if t > 1 else True          # >= t-1 without v
            # w <-> a | (b & v)
            if a is not False:
                enc.add([-a, w])
            enc.add([-v, w] if b is True else [-b, -v, w])
            tail = [] if a is False else [a]
            enc.add([-w, v] + tail)
            if b is not True:
                enc.add([-w, b] + tail)
            cur.append(w)
        prev = cur
    return prev


def params(m, n, E, big):
    """(t3, graph edges, W, q, slack) for the profile."""
    n1, E1 = (n - 1, E - big) if big else (n, E)
    t3 = E1 - 2 * n1
    t2 = n1 - t3
    assert t3 >= 0 and t2 >= 0
    W = 2 * t2 + 6 * t3 + (big * (big - 1) if big else 0)
    Q = 2 * t2 + 12 * t3 + (big * (big - 1) ** 2 if big else 0)
    q = W // m
    slack = m * m - m - W + Q - ((2 * q + 1) * W - q * (q + 1) * m)
    return t3, W // 2, W, q, slack


def build(m, n, E, big, w0, t0, sym=True):
    enc = Enc()
    t3, edges, W, q, slack = params(m, n, E, big)
    L = set(range(big))
    g = {}
    for a, b in itertools.combinations(range(m), 2):
        g[a, b] = g[b, a] = enc.new()
    # L is a column
    for a, b in itertools.combinations(sorted(L), 2):
        enc.add([g[a, b]])
    # every 4-cycle a-c-b-d lies inside L
    h = {}
    for a, b in itertools.combinations(range(m), 2):
        others = [c for c in range(m) if c not in (a, b)]
        for c in others:
            v = h[a, b, c] = enc.new()
            enc.add([-v, g[a, c]])
            enc.add([-v, g[b, c]])
            enc.add([v, -g[a, c], -g[b, c]])
        for c, d in itertools.combinations(others, 2):
            if not {a, b, c, d} <= L:
                enc.add([-h[a, b, c], -h[a, b, d]])
    # exactly t3 triangles not inside L, exactly `edges` edges
    tri = []
    for a, b, c in itertools.combinations(range(m), 3):
        if {a, b, c} <= L:
            continue
        v = enc.new()
        tri.append(v)
        enc.add([-v, h[a, b, c]])
        enc.add([-v, g[a, b]])
        enc.add([v, -h[a, b, c], -g[a, b]])
    if t3:
        enc.card("equals", tri, t3)
    else:
        for v in tri:
            enc.add([-v])
    enc.card("equals", [g[p] for p in itertools.combinations(range(m), 2)], edges)
    ge = [counter(enc, [g[a, b] for b in range(m) if b != a]) for a in range(m)]
    # Lemma 2: sum_a (w_a-q)(w_a-q-1)/2 + #{pairs at distance > 2} <= slack/2
    budget = slack // 2
    if budget < 0:
        enc.add([])
    cost = []
    for a in range(m):
        for i in range(1, m):   # cost of w >= q+1+i, and of w <= q-i, grows by i
            hi, lo = q + 1 + i, q - i + 1
            if hi <= m - 1:
                cost.append((ge[a][hi], i))
            if 1 <= lo <= m - 1:
                cost.append((-ge[a][lo], i))
    for a, b in itertools.combinations(range(m), 2):
        v = enc.new()
        enc.add([v, g[a, b]] + [h[a, b, c] for c in range(m) if c not in (a, b)])
        cost.append((v, 1))
    lits = []
    for v, w in cost:
        if w > budget:
            enc.add([-v])
        else:
            lits += [v] * w
    # repeated literals get fresh copies, so that the totalizer sees distinct inputs
    seen, fresh = set(), []
    for v in lits:
        if v in seen:
            y = enc.new()
            enc.add([-v, y])
            v = y
        seen.add(v)
        fresh.append(v)
    if budget > 0:
        enc.card("atmost", fresh, budget)
    if sym:
        # vertex 0: degree w0, maximal among all rows (big=0) or among L (big>0)
        for b in range(1, m):
            enc.add([g[0, b] if b <= w0 else -g[0, b]])
        for a in (sorted(L) if big else range(m)):
            if a and w0 + 1 <= m - 1:
                enc.add([-ge[a][w0 + 1]])
        # triangles at vertex 0 outside L are (s,s+1),(s+2,s+3),... with s = max(1,big)
        s = max(1, big)
        paired = {(s + 2 * i, s + 2 * i + 1) for i in range(t0)}
        assert s + 2 * t0 - 1 <= w0
        for a, b in itertools.combinations(range(1, w0 + 1), 2):
            if not {a, b} <= L:
                enc.add([g[a, b] if (a, b) in paired else -g[a, b]])
        # the rest is sorted by parent (the unique neighbour in 1..w0); orphans last
        for v in range(w0 + 1, m - 1):
            for i in range(1, w0 + 1):
                for j in range(1, i):
                    enc.add([-g[i, v], -g[j, v + 1]])
                enc.add([g[k, v] for k in range(1, w0 + 1)] + [-g[i, v + 1]])
    return enc, g


def cases(m, n, E, big):
    """All (w0,t0) needed for the cover (Lemma 4 of README.md)."""
    t3, edges, W, q, slack = params(m, n, E, big)
    lo = big - 1 if big else -(-W // m)
    s = max(1, big)
    out = []
    for w0 in range(max(lo, 0), m):
        if (w0 - q) * (w0 - q - 1) <= slack:
            for t0 in range(0, min(t3, (w0 - s + 1) // 2) + 1):
                out.append((w0, t0))
    return out


def write_dimacs(enc, path):
    with open(path, "w") as f:
        f.write("p cnf %d %d\n" % (enc.nv, len(enc.clauses)))
        for cl in enc.clauses:
            f.write(" ".join(map(str, cl)) + (" 0\n" if cl else "0\n"))


def main():
    pos = [a for a in sys.argv[1:] if not a.startswith("--")]
    opt = dict(a[2:].split("=") if "=" in a else (a[2:], "1")
               for a in sys.argv[1:] if a.startswith("--"))
    m, n, E, big = map(int, pos[:4])
    if set(opt) - {"w0", "t0", "nosym"}:
        sys.exit("unknown option")
    enc, _ = build(m, n, E, big, int(opt.get("w0", 0)), int(opt.get("t0", 0)),
                   "nosym" not in opt)
    write_dimacs(enc, pos[4])
    print("vars=%d clauses=%d params=%s" % (enc.nv, len(enc.clauses), params(m, n, E, big)))


if __name__ == "__main__":
    main()
