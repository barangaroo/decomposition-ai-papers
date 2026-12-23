#!/usr/bin/env python3
"""Standalone checker for the higher-girth package (python3, standard library only).

Usage (from this directory):
    python3 check.py                 # verify every certificate and results.csv
    python3 check.py --baseline98    # also re-run the 98_10 trivial-derivation baseline search

What is checked
  certs/main/girth{g}_n{n}_e{m}.g6            n vertices, m edges, simple, girth exactly g
  certs/addendum-98-10/girth6_n{n}_e{m}.g6    same, g = 6
  certs/girth6-merged/girth6_n{n}_e{m}.g6     same, g = 6 (graphs from the second, independent search)
  certs/competing/girth{g}_n{n}_e{m}_*.g6     same (a competitor's graph, not ours)
  certs/prior-graphs/configuration_98_10_bipartite_196.g6
                                               196 vertices, 10-regular, bipartite 98+98, girth 6
  certs/zarankiewicz-z2/z2_n{n}_e{m}.g6       2n vertices, m edges, bipartite with both sides
                                               of size n, no 4-cycle (so an n x n 0/1 matrix with
                                               m ones and no 2x2 all-ones submatrix)
  results.csv                                  every row's value equals the edge count of its cert
It also rebuilds the configuration 98_10 from the difference sets over Z_7^2 quoted in the
README (independently of the .g6 file) and checks that it is a 98_10 configuration.

The graph6 decoder, the girth routine and the bipartition routine are written from scratch
here; nothing is imported from the search code.
"""
import sys as _sys_guard
if not __debug__:
    _sys_guard.exit("This checker relies on assert statements; run it without python -O.")
import csv
import os
import random
import re
import sys
from collections import deque

HERE = os.path.dirname(os.path.abspath(__file__))


# ---------------------------------------------------------------- graph6 decoding
def decode_graph6(s):
    s = s.strip()
    if s.startswith(">>graph6<<"):
        s = s[10:]
    data = [ord(c) - 63 for c in s]
    if any(x < 0 or x > 63 for x in data):
        raise ValueError("illegal graph6 character")
    if data[0] < 63:
        n, pos = data[0], 1
    elif data[1] < 63:
        n = (data[1] << 12) | (data[2] << 6) | data[3]
        pos = 4
    else:
        n = 0
        for x in data[2:8]:
            n = (n << 6) | x
        pos = 8
    nbits = n * (n - 1) // 2
    need = (nbits + 5) // 6
    body = data[pos:]
    if len(body) != need:
        raise ValueError("graph6 length %d, expected %d" % (len(body), need))
    adj = [set() for _ in range(n)]
    k = 0
    for j in range(1, n):
        for i in range(j):
            if (body[k // 6] >> (5 - k % 6)) & 1:
                adj[i].add(j)
                adj[j].add(i)
            k += 1
    # padding bits must be zero
    for kk in range(nbits, need * 6):
        if (body[kk // 6] >> (5 - kk % 6)) & 1:
            raise ValueError("non-zero padding bit")
    return adj


def read_single_graph(path):
    with open(path) as f:
        lines = [ln for ln in f.read().split("\n") if ln.strip()]
    if len(lines) != 1:
        raise ValueError("%s: expected exactly one graph6 line, got %d" % (path, len(lines)))
    return decode_graph6(lines[0])


# ---------------------------------------------------------------- invariants
def edge_count(adj):
    for v, nb in enumerate(adj):
        if v in nb:
            raise ValueError("loop")
    return sum(len(nb) for nb in adj) // 2


def girth(adj):
    """Exact girth (0 if acyclic). BFS from every vertex; the minimum over all roots of
    d(u)+d(w)+1 over non-tree edges uw is the girth."""
    n = len(adj)
    best = 10 ** 9
    for r in range(n):
        dist = [-1] * n
        par = [-1] * n
        dist[r] = 0
        q = deque([r])
        while q:
            u = q.popleft()
            if 2 * dist[u] + 1 >= best:
                break
            for w in adj[u]:
                if dist[w] < 0:
                    dist[w] = dist[u] + 1
                    par[w] = u
                    q.append(w)
                elif w != par[u]:
                    c = dist[u] + dist[w] + 1
                    if c < best:
                        best = c
    return 0 if best == 10 ** 9 else best


def bipartite_side_sizes(adj):
    """Return list of (a,b) colour-class sizes of the components, or None if not bipartite."""
    n = len(adj)
    col = [-1] * n
    comps = []
    for s in range(n):
        if col[s] >= 0:
            continue
        col[s] = 0
        cnt = [1, 0]
        q = deque([s])
        while q:
            u = q.popleft()
            for w in adj[u]:
                if col[w] < 0:
                    col[w] = 1 - col[u]
                    cnt[col[w]] += 1
                    q.append(w)
                elif col[w] == col[u]:
                    return None
        comps.append(tuple(cnt))
    return comps


def can_balance(comps, half):
    """Can we orient each component so that one side has exactly `half` vertices?"""
    reach = {0}
    for a, b in comps:
        reach = {x + a for x in reach} | {x + b for x in reach}
        reach = {x for x in reach if x <= half}
    return half in reach


def has_c4(adj):
    n = len(adj)
    seen = {}
    for v in range(n):
        nb = sorted(adj[v])
        for i in range(len(nb)):
            for j in range(i + 1, len(nb)):
                key = (nb[i], nb[j])
                if key in seen:
                    return True
                seen[key] = v
    return False


# ---------------------------------------------------------------- 98_10 rebuild
def build_98_10():
    """Funk-Labbate-Napolitano 2009: configuration 98_10 from difference sets over Z_7^2.
    Points (a,i), lines (b,j), a,b in Z_7^2, i,j in {0,1}; point (a,i) lies on line (b,j)
    iff a - b in D_ij.  Returns the 196-vertex incidence graph (points 0..97, lines 98..195)."""
    D = {
        (0, 0): {(x % 7, (x * x) % 7) for x in range(7)},
        (0, 1): {(0, 0), (0, 1), (0, 3)},
        (1, 0): {(0, 2), (0, 3), (0, 5)},
        (1, 1): {(x % 7, (6 * x * x) % 7) for x in range(7)},
    }
    def idx(a, cls):
        return cls * 49 + a[0] * 7 + a[1]
    adj = [set() for _ in range(196)]
    elems = [(x, y) for x in range(7) for y in range(7)]
    for i in (0, 1):
        for j in (0, 1):
            for b in elems:
                for d in D[(i, j)]:
                    a = ((b[0] + d[0]) % 7, (b[1] + d[1]) % 7)
                    p, l = idx(a, i), 98 + idx(b, j)
                    adj[p].add(l)
                    adj[l].add(p)
    return adj


# ex(k; {C3,C4,C5}) for k = 0..12 (Afzaly-McKay exact values; also A205805)
EX6_SMALL = [0, 0, 1, 2, 3, 4, 6, 7, 9, 10, 12, 14, 16]


def dist_from(adj, s, alive=None):
    n = len(adj)
    d = [-1] * n
    d[s] = 0
    q = deque([s])
    while q:
        u = q.popleft()
        for w in adj[u]:
            if d[w] < 0 and (alive is None or alive[w]):
                d[w] = d[u] + 1
                q.append(w)
    return d


def greedy_fill(adj, alive, rng, g=6):
    """Add edges uv (u,v alive, deficient) with dist(u,v) >= g-1, random greedy order."""
    added = 0
    maxdeg = max(len(adj[v]) for v in range(len(adj)) if alive[v])
    while True:
        cand = [v for v in range(len(adj)) if alive[v] and len(adj[v]) < maxdeg]
        rng.shuffle(cand)
        pairs = []
        for u in cand:
            d = dist_from(adj, u, alive)
            for v in cand:
                if v > u and (d[v] < 0 or d[v] >= g - 1):
                    pairs.append((u, v))
        if not pairs:
            return added
        u, v = rng.choice(pairs)
        adj[u].add(v)
        adj[v].add(u)
        added += 1


def baseline98(trials=40, seed=2026):
    """Trivial-derivation baseline from 98_10 for n = 186..198:
       n < 196: delete k = 196-n vertices (connected set grown greedily to maximise the number of
                induced edges, or a random set), then greedily add edges at distance >= 5;
       n > 196: add vertices one at a time, each joined greedily to a set of vertices pairwise at
                distance >= 4, then the same greedy edge fill."""
    rng = random.Random(seed)
    base = build_98_10()
    out = {}
    for n in range(186, 199):
        best = 0
        for t in range(trials):
            adj = [set(s) for s in base]
            alive = [True] * 196
            if n <= 196:
                k = 196 - n
                if t % 2 == 0 and k > 0:
                    S = [rng.randrange(196)]
                    while len(S) < k:
                        inS = set(S)
                        front = {w for v in S for w in base[v]} - inS
                        sc = {}
                        for w in front:
                            sc[w] = len(base[w] & inS)
                        mx = max(sc.values())
                        S.append(rng.choice([w for w in sc if sc[w] == mx]))
                else:
                    S = rng.sample(range(196), k)
                for v in S:
                    alive[v] = False
                    for w in adj[v]:
                        adj[w].discard(v)
                    adj[v] = set()
            else:
                for _ in range(n - 196):
                    v = len(adj)
                    adj.append(set())
                    alive.append(True)
                    order = list(range(v))
                    rng.shuffle(order)
                    A = []
                    for u in order:
                        if not alive[u]:
                            continue
                        du = dist_from(adj, u)
                        if all(du[a] < 0 or du[a] >= 4 for a in A):
                            A.append(u)
                    for u in A:
                        adj[u].add(v)
                        adj[v].add(u)
            greedy_fill(adj, alive, rng)
            m = sum(len(adj[v]) for v in range(len(adj)) if alive[v]) // 2
            assert girth([sorted(adj[v]) if alive[v] else [] for v in range(len(adj))]) >= 6
            best = max(best, m)
        out[n] = best
    return out


# ---------------------------------------------------------------- main
def main():
    ok = True
    report = []

    def line(s):
        report.append(s)
        print(s)

    pat = re.compile(r"girth(\d+)_n(\d+)_e(\d+)(?:_.*)?\.g6$")
    verified = {}
    for sub in ("main", "addendum-98-10", "girth6-merged", "competing"):
        d = os.path.join(HERE, "certs", sub)
        files = sorted(os.listdir(d), key=lambda f: tuple(int(x) for x in pat.match(f).groups()))
        npass = 0
        for f in files:
            g, n, m = (int(x) for x in pat.match(f).groups())
            adj = read_single_graph(os.path.join(d, f))
            got_n, got_m, got_g = len(adj), edge_count(adj), girth(adj)
            good = got_n == n and got_m == m and got_g == g
            ok &= good
            npass += good
            verified[(sub, g, n)] = got_m if good else None
            line("%-5s %-15s %-48s n=%3d m=%4d girth=%d" % ("PASS" if good else "FAIL", sub, f, got_n, got_m, got_g))
        line("== %s: %d/%d certificates pass" % (sub, npass, len(files)))

    # configuration 98_10 file
    f = os.path.join(HERE, "certs", "prior-graphs", "configuration_98_10_bipartite_196.g6")
    adj = read_single_graph(f)
    degs = {len(x) for x in adj}
    sides = bipartite_side_sizes(adj)
    good = len(adj) == 196 and edge_count(adj) == 980 and degs == {10} and girth(adj) == 6 \
        and sides is not None and can_balance(sides, 98)
    ok &= good
    line("%-5s configuration_98_10_bipartite_196.g6: n=%d m=%d degrees=%s girth=%d bipartite 98+98=%s"
         % ("PASS" if good else "FAIL", len(adj), edge_count(adj), sorted(degs), girth(adj),
            sides is not None and can_balance(sides, 98)))

    # independent rebuild of 98_10 from its difference sets
    R = build_98_10()
    degs = {len(x) for x in R}
    good = edge_count(R) == 980 and degs == {10} and girth(R) == 6
    ok &= good
    line("%-5s rebuilt 98_10 from difference sets over Z_7^2: m=%d degrees=%s girth=%d (a 98_10 configuration)"
         % ("PASS" if good else "FAIL", edge_count(R), sorted(degs), girth(R)))
    line("      deletion bound 980-10k+ex(k;{C3,C4,C5}) for any 10-regular girth-6 host on 196 vertices:")
    line("      " + "  ".join("n=%d:%d" % (196 - k, 980 - 10 * k + EX6_SMALL[k]) for k in range(1, 11)))

    # Zarankiewicz z(n;2)
    d = os.path.join(HERE, "certs", "zarankiewicz-z2")
    zp = re.compile(r"z2_n(\d+)_e(\d+)\.g6$")
    files = sorted(os.listdir(d), key=lambda f: int(zp.match(f).group(1)))
    npass = 0
    for f in files:
        n, m = (int(x) for x in zp.match(f).groups())
        adj = read_single_graph(os.path.join(d, f))
        sides = bipartite_side_sizes(adj)
        bal = sides is not None and can_balance(sides, n)
        c4 = has_c4(adj)
        good = len(adj) == 2 * n and edge_count(adj) == m and bal and not c4
        ok &= good
        npass += good
        verified[("z2", 2, n)] = m if good else None
        line("%-5s zarankiewicz-z2 %-22s 2n=%3d ones=%4d bipartite n+n=%s C4-free=%s girth=%d"
             % ("PASS" if good else "FAIL", f, len(adj), edge_count(adj), bal, not c4, girth(adj)))
    line("== zarankiewicz-z2: %d/%d certificates pass" % (npass, len(files)))

    # results.csv consistency
    bad = 0
    rows = list(csv.DictReader(open(os.path.join(HERE, "results.csv"))))
    for r in rows:
        cert = os.path.join(HERE, r["cert"])
        if not os.path.exists(cert):
            bad += 1
            line("FAIL  results.csv: missing cert %s" % r["cert"])
            continue
        adj = read_single_graph(cert)
        n, v = int(r["n"]), int(r["value"])
        if r["family"] == "z2":
            sides = bipartite_side_sizes(adj)
            good = len(adj) == 2 * n and sides is not None and can_balance(sides, n) and not has_c4(adj)
        else:
            good = len(adj) == n and girth(adj) == int(r["girth"])
        if edge_count(adj) != v or not good:
            bad += 1
            line("FAIL  results.csv: row %s %s n=%s value %s does not match cert %s"
                 % (r["family"], r["girth"], r["n"], r["value"], r["cert"]))
    ok &= bad == 0
    line("== results.csv: %d rows, %d inconsistencies" % (len(rows), bad))

    if "--baseline98" in sys.argv:
        line("98_10 trivial-derivation baseline (greedy, seed 2026):")
        b = baseline98()
        line("      " + "  ".join("n=%d:%d" % (n, b[n]) for n in sorted(b)))

    line("OVERALL: %s" % ("ALL PASS" if ok else "SOME CHECKS FAILED"))
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
