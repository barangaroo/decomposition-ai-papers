#!/usr/bin/env python3
"""Independent referee checker for bi-regular cage certificates (graph6).

Written from scratch; no shared code with the claimant.
Checks: graph6 decoding, simple graph, order, degree set exactly {r,m}
(both present), exact girth (two independent methods + networkx if
installed), connectivity.
Usage: referee_checker.py FILE_OR_DIR [...]
Filenames must look like r{r}_m{m}_g{g}_n{n}.g6
"""
import os
import re
import sys
from collections import deque, Counter


def decode_graph6(line):
    s = line.strip()
    if s.startswith(">>graph6<<"):
        s = s[len(">>graph6<<"):]
    data = [ord(c) - 63 for c in s]
    for x in data:
        if not 0 <= x <= 63:
            raise ValueError("invalid graph6 character")
    # order
    if data[0] < 63:
        n = data[0]
        pos = 1
    elif data[1] < 63:
        n = (data[1] << 12) | (data[2] << 6) | data[3]
        pos = 4
    else:
        n = 0
        for k in range(2, 8):
            n = (n << 6) | data[k]
        pos = 8
    nbits = n * (n - 1) // 2
    need = (nbits + 5) // 6
    body = data[pos:]
    if len(body) != need:
        raise ValueError(f"graph6 length mismatch: have {len(body)} bytes, need {need}")
    bits = []
    for x in body:
        for b in range(5, -1, -1):
            bits.append((x >> b) & 1)
    # padding bits must be zero
    if any(bits[nbits:]):
        raise ValueError("nonzero padding bits")
    edges = []
    k = 0
    for j in range(1, n):          # column-wise upper triangle: (0,1),(0,2),(1,2),(0,3)...
        for i in range(j):
            if bits[k]:
                edges.append((i, j))
            k += 1
    return n, edges


def girth_bfs_all_roots(n, adj):
    """Exact girth: BFS from every vertex; every non-tree edge closes a
    closed walk of length d[u]+d[w]+1 containing a cycle no longer than it,
    and from a root on a shortest cycle this bound is attained. No cap."""
    best = float("inf")
    for s in range(n):
        dist = [-1] * n
        par = [-1] * n
        dist[s] = 0
        q = deque([s])
        while q:
            u = q.popleft()
            if 2 * dist[u] + 1 >= best:
                # cannot improve further from this root (exact pruning)
                break
            for w in adj[u]:
                if dist[w] == -1:
                    dist[w] = dist[u] + 1
                    par[w] = u
                    q.append(w)
                elif w != par[u]:
                    c = dist[u] + dist[w] + 1
                    if c < best:
                        best = c
    return best


def girth_edge_deletion(n, adj, edges):
    """Second method: girth = 1 + min over edges uv of dist(u,v) in G - uv."""
    best = float("inf")
    for (a, b) in edges:
        dist = {a: 0}
        q = deque([a])
        found = None
        while q and found is None:
            u = q.popleft()
            for w in adj[u]:
                if (u == a and w == b):
                    continue
                if w not in dist:
                    dist[w] = dist[u] + 1
                    if w == b:
                        found = dist[w]
                        break
                    q.append(w)
        if found is not None:
            best = min(best, found + 1)
    return best


def components(n, adj):
    seen = [False] * n
    cnt = 0
    for s in range(n):
        if not seen[s]:
            cnt += 1
            seen[s] = True
            st = [s]
            while st:
                u = st.pop()
                for w in adj[u]:
                    if not seen[w]:
                        seen[w] = True
                        st.append(w)
    return cnt


def check(path):
    name = os.path.basename(path)
    m_ = re.fullmatch(r"r(\d+)_m(\d+)_g(\d+)_n(\d+)\.g6", name)
    out = [f"== {name}"]
    if not m_:
        out.append("  FAIL: filename does not match pattern")
        return False, out
    r, m, g, nclaim = map(int, m_.groups())
    lines = [l for l in open(path).read().splitlines() if l.strip()]
    out.append(f"  graphs in file: {len(lines)}")
    if len(lines) != 1:
        out.append("  FAIL: expected exactly one graph")
        return False, out
    n, edges = decode_graph6(lines[0])
    ok = True
    # simple-graph checks (graph6 cannot encode loops/multi-edges, but verify anyway)
    es = set()
    for (a, b) in edges:
        if a == b:
            out.append("  FAIL: loop"); ok = False
        key = (min(a, b), max(a, b))
        if key in es:
            out.append("  FAIL: multi-edge"); ok = False
        es.add(key)
    adj = [[] for _ in range(n)]
    for a, b in edges:
        adj[a].append(b)
        adj[b].append(a)
    out.append(f"  order n = {n} (filename {nclaim}) -> {'OK' if n == nclaim else 'FAIL'}")
    ok &= n == nclaim
    out.append(f"  edges = {len(edges)}; simple: {'OK' if len(es) == len(edges) else 'FAIL'}")
    degs = Counter(len(a) for a in adj)
    out.append(f"  degree counts: {dict(sorted(degs.items()))}")
    dset_ok = set(degs) == {r, m} and r != m
    out.append(f"  degree set == {{{r},{m}}} with both present: {'OK' if dset_ok else 'FAIL'}")
    ok &= dset_ok
    g1 = girth_bfs_all_roots(n, adj)
    g2 = girth_edge_deletion(n, adj, edges)
    out.append(f"  girth (BFS all roots)   = {g1}")
    out.append(f"  girth (edge deletion)   = {g2}")
    gnx = None
    try:
        import networkx as nx
        G = nx.Graph()
        G.add_nodes_from(range(n))
        G.add_edges_from(edges)
        H = nx.from_graph6_bytes(lines[0].strip().encode())
        same = (H.number_of_nodes() == n and
                {(min(a, b), max(a, b)) for a, b in H.edges()} == es)
        out.append(f"  networkx graph6 decoder agrees with own decoder: {same}")
        ok &= same
        if hasattr(nx, "girth"):
            gnx = nx.girth(G)
            out.append(f"  girth (networkx.girth)  = {gnx}  [networkx {nx.__version__}]")
        out.append(f"  networkx: connected={nx.is_connected(G)}, "
                   f"degree set={sorted(set(d for _, d in G.degree()))}, "
                   f"selfloops={nx.number_of_selfloops(G) if hasattr(nx,"number_of_selfloops") else len(list(nx.selfloop_edges(G)))}")
    except ImportError:
        out.append("  networkx not installed")
    gs = {g1, g2} | ({gnx} if gnx is not None else set())
    gir_ok = gs == {g}
    out.append(f"  girth == {g}: {'OK' if gir_ok else 'FAIL'}")
    ok &= gir_ok
    c = components(n, adj)
    out.append(f"  connected components = {c} ({'connected' if c == 1 else 'DISCONNECTED'})")
    out.append(f"  VERDICT: {'VALID' if ok else 'INVALID'} for n({{{r},{m}}};{g}) <= {n}")
    return ok, out


def main(args):
    files = []
    for a in args:
        if os.path.isdir(a):
            files += sorted(os.path.join(a, f) for f in os.listdir(a)
                           if f.endswith(".g6") and os.path.isfile(os.path.join(a, f)))
        else:
            files.append(a)
    allok = True
    for f in files:
        ok, out = check(f)
        allok &= ok
        print("\n".join(out))
    return 0 if allok else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
