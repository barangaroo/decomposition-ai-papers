#!/usr/bin/env python3
"""Independent referee checker (referee 2) for bi-regular cage certificates.

Usage: python3 referee2_checker.py CERT_DIR
Checks every top-level *.g6 named r{r}_m{m}_g{g}_n{n}.g6:
  - own graph6 decoder (strict: header, length, padding bits, charset)
  - simple graph (no loops; graph6 cannot encode multi-edges; symmetric adjacency)
  - order == n from filename
  - degree set exactly {r, m}, counts of each
  - girth by BFS from every vertex (exact), cross-checked with networkx
  - connectivity (own BFS + networkx)
"""
import sys, os, re, glob, hashlib
from collections import deque

def decode_graph6(s):
    s = s.strip()
    if s.startswith('>>graph6<<'):
        s = s[10:]
    data = [ord(c) - 63 for c in s]
    if any(x < 0 or x > 63 for x in data):
        raise ValueError("invalid graph6 character")
    if data[0] < 63:
        n = data[0]; pos = 1
    elif data[1] < 63:
        n = (data[1] << 12) | (data[2] << 6) | data[3]; pos = 4
    else:
        n = 0
        for x in data[2:8]:
            n = (n << 6) | x
        pos = 8
    nbits = n * (n - 1) // 2
    need = (nbits + 5) // 6
    body = data[pos:]
    if len(body) != need:
        raise ValueError(f"body length {len(body)} != expected {need}")
    bits = []
    for x in body:
        for k in range(5, -1, -1):
            bits.append((x >> k) & 1)
    if any(bits[nbits:]):
        raise ValueError("nonzero padding bits")
    adj = [set() for _ in range(n)]
    k = 0
    for j in range(1, n):
        for i in range(j):
            if bits[k]:
                adj[i].add(j); adj[j].add(i)
            k += 1
    return n, adj

def girth_bfs(n, adj):
    """Exact girth: BFS from every vertex; a non-tree edge (u,w) seen with
    w already discovered and w != parent(u) closes a closed walk of length
    d(u)+d(w)+1 that contains a cycle of at most that length; the minimum over all
    roots equals the girth (attained at a root on a shortest cycle)."""
    best = float('inf')
    for s in range(n):
        dist = [-1] * n; par = [-1] * n
        dist[s] = 0; q = deque([s])
        while q:
            u = q.popleft()
            if 2 * dist[u] + 1 >= best:
                break
            for w in adj[u]:
                if dist[w] == -1:
                    dist[w] = dist[u] + 1; par[w] = u; q.append(w)
                elif w != par[u]:
                    best = min(best, dist[u] + dist[w] + 1)
    return best

def connected_components(n, adj):
    seen = [False] * n; comps = 0
    for s in range(n):
        if seen[s]: continue
        comps += 1; seen[s] = True; q = deque([s])
        while q:
            u = q.popleft()
            for w in adj[u]:
                if not seen[w]:
                    seen[w] = True; q.append(w)
    return comps

def nx_girth(G):
    import networkx as nx
    if hasattr(nx, 'girth'):
        return nx.girth(G)
    # fallback: minimum cycle basis
    return min(len(c) for c in nx.minimum_cycle_basis(G))

def nx_girth_cycle_basis(G):
    import networkx as nx
    cb = nx.minimum_cycle_basis(G)
    return min(len(c) for c in cb) if cb else float('inf')

def main(d):
    import networkx as nx
    pat = re.compile(r'^r(\d+)_m(\d+)_g(\d+)_n(\d+)\.g6$')
    files = sorted(glob.glob(os.path.join(d, '*.g6')))
    allok = True
    print(f"networkx {nx.__version__}")
    for f in files:
        name = os.path.basename(f)
        raw = open(f, 'rb').read()
        sha = hashlib.sha256(raw).hexdigest()
        print(f"== {name}\n   sha256 {sha}")
        m_ = pat.match(name)
        if not m_:
            print("   FAIL: filename does not match pattern"); allok = False; continue
        r, m, g, n_claim = map(int, m_.groups())
        lines = [l for l in raw.decode('ascii').splitlines() if l.strip()]
        if len(lines) != 1:
            print(f"   FAIL: expected exactly 1 graph line, got {len(lines)}"); allok = False; continue
        try:
            n, adj = decode_graph6(lines[0])
        except Exception as e:
            print(f"   FAIL decode: {e}"); allok = False; continue
        ok = True
        loops = sum(1 for v in range(n) if v in adj[v])
        sym = all(u in adj[w] for u in range(n) for w in adj[u])
        simple = loops == 0 and sym
        E = sum(len(a) for a in adj) // 2
        degs = [len(a) for a in adj]
        dset = sorted(set(degs))
        cnt = {k: degs.count(k) for k in dset}
        gir = girth_bfs(n, adj)
        comps = connected_components(n, adj)
        G = nx.Graph(); G.add_nodes_from(range(n))
        G.add_edges_from((u, w) for u in range(n) for w in adj[u] if u < w)
        G2 = nx.from_graph6_bytes(lines[0].encode())
        iso_same = sorted(map(tuple, map(sorted, G.edges()))) == sorted(map(tuple, map(sorted, G2.edges()))) and G2.number_of_nodes() == n
        g_nx = nx_girth(G)
        g_cb = nx_girth_cycle_basis(G)
        conn_nx = nx.is_connected(G)
        print(f"   order n={n} (filename {n_claim}) {'OK' if n == n_claim else 'FAIL'}")
        print(f"   simple: loops={loops} symmetric={sym} -> {'OK' if simple else 'FAIL'}; edges={E}")
        print(f"   degree set {dset} counts {cnt} (expected exactly {{{r},{m}}}) {'OK' if dset == sorted({r, m}) and r != m else 'FAIL'}")
        print(f"   handshake check: {r}*{cnt.get(r,0)}+{m}*{cnt.get(m,0)} = {r*cnt.get(r,0)+m*cnt.get(m,0)} = 2E={2*E}")
        print(f"   girth own-BFS={gir}  networkx.girth={g_nx}  nx.min_cycle_basis={g_cb}  (expected {g}) {'OK' if gir == g == g_nx == g_cb else 'FAIL'}")
        print(f"   own decoder == networkx decoder: {iso_same}")
        print(f"   connected: own components={comps}, networkx is_connected={conn_nx}")
        ok = (n == n_claim and simple and dset == sorted({r, m}) and r != m
              and gir == g == g_nx == g_cb and iso_same)
        print(f"   VERDICT: {'VALID' if ok else 'INVALID'}")
        allok &= ok
    print(f"ALL VALID: {allok}  ({len(files)} files)")
    return 0 if allok else 1

if __name__ == '__main__':
    sys.exit(main(sys.argv[1] if len(sys.argv) > 1 else '.'))
