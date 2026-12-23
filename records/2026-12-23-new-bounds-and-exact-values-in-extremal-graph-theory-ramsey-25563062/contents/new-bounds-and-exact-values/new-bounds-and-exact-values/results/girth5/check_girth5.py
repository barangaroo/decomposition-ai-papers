#!/usr/bin/env python3
"""Standalone checker for girth-5 lower-bound certificates for ex(n;{C3,C4}).

Python 3 standard library only. Usage (from this directory):

    python3 -I check_girth5.py certs no_literature

Each argument is a .g6 file or a directory (its *.g6 files are checked, not
recursively). The file name must be  n<N>_e<E>.g6  and the file must hold
exactly one graph in graph6 format. The certificate proves
ex(N;{C3,C4}) >= E if and only if:

  * the graph6 string decodes cleanly (valid characters, exact length,
    zero padding bits) to a simple graph on exactly N vertices;
  * it has exactly E edges;
  * it has no C3 and no C4, checked two independent ways:
      (a) common-neighbour criterion: for every vertex v and every pair
          {u,w} of neighbours of v, u and w are non-adjacent (no C3) and
          the pair {u,w} occurs below no other vertex (no C4);
      (b) exact girth by BFS from every vertex (min over non-tree edges
          xy of d(x)+d(y)+1), which must be >= 5.

The result is compared with previous_records.csv (best previously
published lower bound for each N). Exit status 0 iff every certificate
passes. Run with --selftest to test the checker on known graphs first.
"""
import sys as _sys_guard
if not __debug__:
    _sys_guard.exit("This checker relies on assert statements; run it without python -O.")
import csv
import os
import re
import sys
from collections import deque


def decode_graph6(s):
    s = s.strip()
    if s.startswith(">>graph6<<"):
        s = s[10:]
    data = [ord(c) - 63 for c in s]
    if any(x < 0 or x > 63 for x in data):
        raise ValueError("invalid graph6 character")
    if not data:
        raise ValueError("empty graph6 string")
    if data[0] < 63:
        n, pos = data[0], 1
    elif len(data) > 1 and data[1] < 63:
        if len(data) < 4:
            raise ValueError("truncated header")
        n = (data[1] << 12) | (data[2] << 6) | data[3]
        pos = 4
        if n < 63:
            raise ValueError("non-canonical header")
    else:
        if len(data) < 8:
            raise ValueError("truncated header")
        n = 0
        for x in data[2:8]:
            n = (n << 6) | x
        pos = 8
        if n < 258048:
            raise ValueError("non-canonical header")
    nbits = n * (n - 1) // 2
    nchars = (nbits + 5) // 6
    body = data[pos:]
    if len(body) != nchars:
        raise ValueError("body length %d, expected %d" % (len(body), nchars))
    bits = []
    for x in body:
        for k in range(5, -1, -1):
            bits.append((x >> k) & 1)
    if any(bits[nbits:]):
        raise ValueError("nonzero padding bits")
    adj = [set() for _ in range(n)]
    i = 0
    for j in range(1, n):
        for k in range(j):
            if bits[i]:
                adj[j].add(k)
                adj[k].add(j)
            i += 1
    return n, adj


def no_c3_c4_common_neighbour(n, adj):
    """Return (ok, reason). Independent of BFS."""
    seen = {}
    for v in range(n):
        nb = sorted(adj[v])
        for a in range(len(nb)):
            u = nb[a]
            for b in range(a + 1, len(nb)):
                w = nb[b]
                if w in adj[u]:
                    return False, "triangle %d-%d-%d" % (v, u, w)
                key = (u, w)
                if key in seen:
                    return False, "4-cycle %d-%d-%d-%d" % (u, v, w, seen[key])
                seen[key] = v
    return True, "ok"


def girth_bfs(n, adj):
    """Exact girth (0 if acyclic) via BFS from every vertex."""
    best = 0
    for s in range(n):
        dist = [-1] * n
        par = [-1] * n
        dist[s] = 0
        q = deque([s])
        while q:
            x = q.popleft()
            if best and 2 * dist[x] + 1 >= best:
                break
            for y in adj[x]:
                if dist[y] < 0:
                    dist[y] = dist[x] + 1
                    par[y] = x
                    q.append(y)
                elif par[x] != y:
                    c = dist[x] + dist[y] + 1
                    if best == 0 or c < best:
                        best = c
    return best


def load_records(path):
    rec = {}
    if not os.path.exists(path):
        return rec
    with open(path, newline="") as f:
        for row in csv.DictReader(f):
            rec[int(row["n"])] = (int(row["previous_best"]), row["source"])
    return rec


def check_file(path, records):
    m = re.fullmatch(r"n(\d+)_e(\d+)\.g6", os.path.basename(path))
    if not m:
        return False, "%s: bad file name" % path
    N, E = int(m.group(1)), int(m.group(2))
    with open(path) as f:
        lines = [ln for ln in f.read().split("\n") if ln.strip()]
    if len(lines) != 1:
        return False, "%s: expected exactly one graph, got %d" % (path, len(lines))
    try:
        n, adj = decode_graph6(lines[0])
    except ValueError as e:
        return False, "%s: decode error: %s" % (path, e)
    if any(v in adj[v] for v in range(n)):
        return False, "%s: loop" % path
    if n != N:
        return False, "%s: %d vertices, name says %d" % (path, n, N)
    e = sum(len(a) for a in adj) // 2
    if e != E:
        return False, "%s: %d edges, name says %d" % (path, e, E)
    ok, why = no_c3_c4_common_neighbour(n, adj)
    if not ok:
        return False, "%s: common-neighbour test FAILED: %s" % (path, why)
    g = girth_bfs(n, adj)
    if g != 0 and g < 5:
        return False, "%s: BFS girth %d < 5" % (path, g)
    degs = [len(a) for a in adj]
    cmp = ""
    if N in records:
        pb, src = records[N]
        d = E - pb
        cmp = "previous=%d (%s) diff=%+d %s" % (
            pb, src, d, "BEATS" if d > 0 else ("TIES" if d == 0 else "BELOW"))
    else:
        cmp = "previous=none published"
    return True, "n=%d e=%d girth=%d deg=%d..%d noC3C4=yes  %s" % (
        n, e, g, min(degs), max(degs), cmp)


def selftest():
    def g6(n, edges):
        bits = []
        es = set(tuple(sorted(x)) for x in edges)
        for j in range(1, n):
            for k in range(j):
                bits.append(1 if (k, j) in es else 0)
        while len(bits) % 6:
            bits.append(0)
        out = [chr(n + 63)]
        for i in range(0, len(bits), 6):
            v = 0
            for b in bits[i:i + 6]:
                v = (v << 1) | b
            out.append(chr(v + 63))
        return "".join(out)
    pet = [(i, (i + 1) % 5) for i in range(5)] + \
          [(5 + i, 5 + (i + 2) % 5) for i in range(5)] + [(i, i + 5) for i in range(5)]
    n, adj = decode_graph6(g6(10, pet))
    assert sum(len(a) for a in adj) // 2 == 15
    assert no_c3_c4_common_neighbour(n, adj)[0] and girth_bfs(n, adj) == 5
    assert decode_graph6("IheA@GUAo")[0] == 10  # nauty Petersen graph
    n, adj = decode_graph6("IheA@GUAo")
    assert no_c3_c4_common_neighbour(n, adj)[0] and girth_bfs(n, adj) == 5
    c4 = [(0, 1), (1, 2), (2, 3), (3, 0)]
    n, adj = decode_graph6(g6(4, c4))
    assert not no_c3_c4_common_neighbour(n, adj)[0] and girth_bfs(n, adj) == 4
    k3 = [(0, 1), (1, 2), (0, 2)]
    n, adj = decode_graph6(g6(3, k3))
    assert not no_c3_c4_common_neighbour(n, adj)[0] and girth_bfs(n, adj) == 3
    c7 = [(i, (i + 1) % 7) for i in range(7)]
    n, adj = decode_graph6(g6(7, c7))
    assert no_c3_c4_common_neighbour(n, adj)[0] and girth_bfs(n, adj) == 7
    # adding one edge to Petersen must create a C3 or C4
    n, adj = decode_graph6(g6(10, pet + [(0, 2)]))
    assert not no_c3_c4_common_neighbour(n, adj)[0] and girth_bfs(n, adj) < 5
    try:
        decode_graph6("IheA@GUAp")  # nonzero padding bit
        raise AssertionError("padding not rejected")
    except ValueError:
        pass
    print("selftest: OK (Petersen accepted; C3, C4, Petersen+edge, bad padding rejected)")


def main(argv):
    here = os.path.dirname(os.path.abspath(__file__))
    if "--selftest" in argv:
        selftest()
        argv = [a for a in argv if a != "--selftest"]
        if not argv:
            return 0
    records = load_records(os.path.join(here, "previous_records.csv"))
    files = []
    for a in argv:
        if os.path.isdir(a):
            files += sorted(os.path.join(a, f) for f in os.listdir(a) if f.endswith(".g6"))
        else:
            files.append(a)
    if not files:
        print(__doc__)
        return 2
    bad = 0
    for p in files:
        ok, msg = check_file(p, records)
        print(("PASS " if ok else "FAIL ") + os.path.relpath(p) + "  " + msg)
        bad += not ok
    print("%d certificate(s), %d passed, %d failed" % (len(files), len(files) - bad, bad))
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
