#!/usr/bin/env python3
"""Standalone checker for bi-regular cage certificates ({r,m};g).

Python 3 standard library only. Usage:

    python3 -I check_biregular.py certs certs/not_new

Each argument is a .g6 file or a directory (its *.g6 files are checked, not
recursively). The file name must be  r<R>_m<M>_g<G>_n<N>.g6  and the file
must hold exactly one graph in graph6 format. The graph is accepted as an
({R,M};G)-graph on N vertices if and only if

  * the graph6 string decodes cleanly (valid characters, exact length,
    zero padding bits) to a simple graph on exactly N vertices;
  * the set of vertex degrees is exactly {R, M}, with both degrees present;
  * the girth is exactly G, computed two independent exact ways:
      (a) BFS from every vertex: min over non-tree edges uw of d(u)+d(w)+1;
      (b) edge deletion: 1 + min over edges uv of dist_{G-uv}(u, v);
    and, in addition, an explicit G-cycle is extracted and checked edge by
    edge (so girth <= G is witnessed directly).

Connectivity and the positions of the degree-M vertices are reported for
information; they are not part of the definition.

Run with --selftest to check the checker on known graphs first.
"""
import sys as _sys_guard
if not __debug__:
    _sys_guard.exit("This checker relies on assert statements; run it without python -O.")
import os
import re
import sys
from collections import deque

NAME_RE = re.compile(r"^r(\d+)_m(\d+)_g(\d+)_n(\d+)\.g6$")


class CertError(Exception):
    pass


# ---------------------------------------------------------------- graph6
def decode_graph6(s):
    """Strict graph6 decoder. Returns (n, sorted edge list)."""
    if s.startswith(">>graph6<<"):
        s = s[len(">>graph6<<"):]
    for ch in s:
        if not (63 <= ord(ch) <= 126):
            raise CertError("illegal graph6 character %r" % ch)
    data = [ord(c) - 63 for c in s]
    if not data:
        raise CertError("empty graph6 string")
    if data[0] != 63:
        n, pos = data[0], 1
    elif len(data) >= 4 and data[1] != 63:
        n = (data[1] << 12) | (data[2] << 6) | data[3]
        pos = 4
    elif len(data) >= 8:
        n = 0
        for k in range(2, 8):
            n = (n << 6) | data[k]
        pos = 8
    else:
        raise CertError("truncated graph6 header")
    nbits = n * (n - 1) // 2
    need = (nbits + 5) // 6
    body = data[pos:]
    if len(body) != need:
        raise CertError("graph6 body has %d bytes, expected %d" % (len(body), need))
    bits = []
    for v in body:
        for sh in range(5, -1, -1):
            bits.append((v >> sh) & 1)
    if any(bits[nbits:]):
        raise CertError("nonzero graph6 padding bits")
    edges = []
    k = 0
    for j in range(1, n):
        for i in range(j):
            if bits[k]:
                edges.append((i, j))
            k += 1
    return n, edges


def adjacency(n, edges):
    adj = [set() for _ in range(n)]
    for u, v in edges:
        if u == v:
            raise CertError("loop at %d" % u)
        if v in adj[u]:
            raise CertError("repeated edge %d-%d" % (u, v))
        adj[u].add(v)
        adj[v].add(u)
    return [sorted(a) for a in adj]


# ---------------------------------------------------------------- girth
INF = float("inf")


def girth_bfs(adj):
    """Exact girth: BFS from every root, min of d(u)+d(w)+1 over non-tree edges."""
    n = len(adj)
    best = INF
    for s in range(n):
        dist = [-1] * n
        par = [-1] * n
        dist[s] = 0
        q = deque([s])
        while q:
            u = q.popleft()
            if 2 * dist[u] + 1 >= best:
                break  # no shorter cycle can be found from this root
            for w in adj[u]:
                if dist[w] < 0:
                    dist[w] = dist[u] + 1
                    par[w] = u
                    q.append(w)
                elif par[u] != w:
                    c = dist[u] + dist[w] + 1
                    if c < best:
                        best = c
    return best


def dist_without_edge(adj, u, v):
    """BFS distance from u to v in G minus the edge uv; also returns the path."""
    n = len(adj)
    par = [-2] * n
    par[u] = -1
    q = deque([u])
    while q:
        x = q.popleft()
        for y in adj[x]:
            if x == u and y == v:
                continue
            if par[y] == -2:
                par[y] = x
                if y == v:
                    path = [v]
                    while path[-1] != u:
                        path.append(par[path[-1]])
                    return len(path) - 1, path
                q.append(y)
    return INF, None


def girth_edge_deletion(adj):
    """Exact girth: 1 + min over edges uv of dist_{G-uv}(u,v). Returns (g, cycle)."""
    best, cyc = INF, None
    for u in range(len(adj)):
        for v in adj[u]:
            if u < v:
                d, path = dist_without_edge(adj, u, v)
                if d + 1 < best:
                    best, cyc = d + 1, path
    return best, cyc


def verify_cycle(adj, cyc, length):
    if cyc is None or len(cyc) != length or len(set(cyc)) != length:
        return False
    nb = [set(a) for a in adj]
    return all(cyc[(i + 1) % length] in nb[cyc[i]] for i in range(length))


def components(adj):
    n = len(adj)
    seen = [False] * n
    comps = 0
    for s in range(n):
        if seen[s]:
            continue
        comps += 1
        seen[s] = True
        stack = [s]
        while stack:
            x = stack.pop()
            for y in adj[x]:
                if not seen[y]:
                    seen[y] = True
                    stack.append(y)
    return comps


def bfs_dist(adj, s):
    dist = [-1] * len(adj)
    dist[s] = 0
    q = deque([s])
    while q:
        x = q.popleft()
        for y in adj[x]:
            if dist[y] < 0:
                dist[y] = dist[x] + 1
                q.append(y)
    return dist


# ---------------------------------------------------------------- check
def check_graph(adj, r, m, g, n_claim, out):
    """Return True iff adj is an ({r,m};g)-graph on n_claim vertices."""
    ok = True
    n = len(adj)
    out("  order n = %d (claimed %d): %s" % (n, n_claim, "OK" if n == n_claim else "FAIL"))
    ok &= n == n_claim
    m_edges = sum(len(a) for a in adj) // 2
    out("  edges = %d" % m_edges)
    counts = {}
    for a in adj:
        counts[len(a)] = counts.get(len(a), 0) + 1
    degset = set(counts)
    good_deg = r != m and degset == {r, m}
    out("  degree counts: %s" % dict(sorted(counts.items())))
    out("  degree set == {%d,%d}, both present: %s" % (r, m, "OK" if good_deg else "FAIL"))
    ok &= good_deg
    g1 = girth_bfs(adj)
    g2, cyc = girth_edge_deletion(adj)
    out("  girth (BFS from every root) = %s" % g1)
    out("  girth (edge deletion)       = %s" % g2)
    wit = g2 != INF and verify_cycle(adj, cyc, g2)
    out("  explicit %s-cycle witness verified: %s  %s" % (g2, "OK" if wit else "FAIL", cyc))
    good_g = g1 == g2 == g and wit
    out("  girth exactly %d (so >= %d and a %d-cycle exists): %s"
        % (g, g, g, "OK" if good_g else "FAIL"))
    ok &= good_g
    comps = components(adj)
    out("  connected components = %d (informational)" % comps)
    if good_deg:
        hubs = [v for v in range(n) if len(adj[v]) == m]
        if 1 < len(hubs) <= 4:
            d0 = bfs_dist(adj, hubs[0])
            out("  degree-%d vertices %s; distance between first two = %d (informational)"
                % (m, hubs, d0[hubs[1]]))
        else:
            out("  number of degree-%d vertices = %d (informational)" % (m, len(hubs)))
    return bool(ok)


def check_file(path, out):
    base = os.path.basename(path)
    out("== %s" % path)
    mt = NAME_RE.match(base)
    if not mt:
        out("  FAIL: file name not of the form r<R>_m<M>_g<G>_n<N>.g6")
        return False
    r, m, g, n = map(int, mt.groups())
    with open(path, "r", encoding="ascii") as fh:
        lines = [ln.strip() for ln in fh.read().splitlines() if ln.strip()]
    if len(lines) != 1:
        out("  FAIL: expected exactly one graph, found %d lines" % len(lines))
        return False
    try:
        nn, edges = decode_graph6(lines[0])
        adj = adjacency(nn, edges)
    except CertError as e:
        out("  FAIL: %s" % e)
        return False
    ok = check_graph(adj, r, m, g, n, out)
    out("  VERDICT: %s for n({%d,%d};%d) <= %d" % ("VALID" if ok else "INVALID", r, m, g, n))
    return ok


# ---------------------------------------------------------------- selftest
def encode_graph6(n, edges):
    assert n < 63
    es = set((min(u, v), max(u, v)) for u, v in edges)
    bits = [1 if (i, j) in es else 0 for j in range(1, n) for i in range(j)]
    bits += [0] * (-len(bits) % 6)
    chars = [chr(n + 63)]
    for k in range(0, len(bits), 6):
        v = 0
        for b in bits[k:k + 6]:
            v = (v << 1) | b
        chars.append(chr(v + 63))
    return "".join(chars)


def selftest():
    quiet = lambda s: None
    res = []

    def expect(name, cond):
        res.append(cond)
        print("  selftest %-55s %s" % (name, "pass" if cond else "FAIL"))

    petersen = [(i, (i + 1) % 5) for i in range(5)] + \
               [(i, i + 5) for i in range(5)] + \
               [(5 + i, 5 + (i + 2) % 5) for i in range(5)]
    heawood = [(i, (i + 1) % 14) for i in range(14)] + \
              [(i, (i + 5) % 14) for i in range(0, 14, 2)]
    for nm, n, es, gg in [("Petersen", 10, petersen, 5), ("Heawood", 14, heawood, 6)]:
        nn, ee = decode_graph6(encode_graph6(n, es))
        adj = adjacency(nn, ee)
        expect("%s girth (both methods) = %d" % (nm, gg),
               girth_bfs(adj) == gg and girth_edge_deletion(adj)[0] == gg)
    # Petersen is 3-regular: must be rejected as a {3,4} graph.
    adj = adjacency(*decode_graph6(encode_graph6(10, petersen)))
    expect("Petersen rejected as ({3,4};5) (degree set {3})",
           not check_graph(adj, 3, 4, 5, 10, quiet))
    # Heawood + chord 0-9 (endpoints at distance 3 -> creates a 4-cycle): degrees {3,4}, girth 4.
    hc = heawood + [(0, 9)]
    adj = adjacency(*decode_graph6(encode_graph6(14, hc)))
    g_hc = girth_bfs(adj)
    expect("Heawood+chord accepted as ({3,4};%d)" % g_hc,
           check_graph(adj, 3, 4, g_hc, 14, quiet))
    expect("Heawood+chord rejected with girth claim 6",
           not check_graph(adj, 3, 4, 6, 14, quiet))
    expect("Heawood+chord rejected with wrong order 15",
           not check_graph(adj, 3, 4, g_hc, 15, quiet))
    # Cycle C7 has girth 7 but degree set {2}: rejected.
    c7 = [(i, (i + 1) % 7) for i in range(7)]
    adj = adjacency(*decode_graph6(encode_graph6(7, c7)))
    expect("C7 girth 7, rejected as ({2,3};7)", girth_bfs(adj) == 7 and
           not check_graph(adj, 2, 3, 7, 7, quiet))
    # Acyclic graph: girth infinite -> rejected.
    tree = [(0, 1), (0, 2), (0, 3), (1, 4)]
    adj = adjacency(*decode_graph6(encode_graph6(5, tree)))
    expect("tree rejected (no cycle)", not check_graph(adj, 1, 3, 7, 5, quiet))
    # Strict decoder: nonzero padding bits rejected.
    bad = False
    try:
        decode_graph6("B_")  # n=3, 3 bits, pad bits must be zero
        decode_graph6("Bo")  # 'o' = 48 = 110000b -> bits 1,1,0 + pad 000 ok
        decode_graph6("Bp")  # 'p' = 49 -> pad bit set -> must fail
    except CertError:
        bad = True
    expect("decoder rejects nonzero padding", bad)
    return all(res)


def main(argv):
    if "--selftest" in argv:
        sys.exit(0 if selftest() else 1)
    if not argv:
        print(__doc__)
        sys.exit(2)
    print("Self-tests:")
    if not selftest():
        print("SELFTEST FAILED")
        sys.exit(1)
    files = []
    for a in argv:
        if os.path.isdir(a):
            files += sorted(os.path.join(a, f) for f in os.listdir(a) if f.endswith(".g6"))
        else:
            files.append(a)
    allok = True
    for f in files:
        allok &= check_file(f, print)
    print("ALL VALID" if allok and files else "SOME CERTIFICATE FAILED")
    sys.exit(0 if allok and files else 1)


if __name__ == "__main__":
    main(sys.argv[1:])
