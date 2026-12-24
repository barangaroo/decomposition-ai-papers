#!/usr/bin/env python3
"""Referee-3 independent checker for bi-regular cage certificates (graph6).
Written from scratch; does not use any project code."""
import sys, os, re, hashlib, glob
from collections import deque, Counter

def decode_g6(s):
    """Strict graph6 decoder. Returns (n, adjacency list of sets)."""
    if s.startswith('>>graph6<<'):
        s = s[10:]
    for ch in s:
        if not (63 <= ord(ch) <= 126):
            raise ValueError("illegal char %r" % ch)
    b = [ord(c) - 63 for c in s]
    if not b:
        raise ValueError("empty")
    if b[0] < 63:
        n = b[0]; p = 1
    elif len(b) >= 4 and b[1] < 63:
        n = (b[1] << 12) | (b[2] << 6) | b[3]; p = 4
        if n < 63: raise ValueError("non-minimal N(n) encoding")
    else:
        if len(b) < 8 or b[1] != 63: raise ValueError("bad header")
        n = 0
        for x in b[2:8]: n = (n << 6) | x
        p = 8
        if n < 258048: raise ValueError("non-minimal N(n) encoding")
    nbits = n * (n - 1) // 2
    need = (nbits + 5) // 6
    data = b[p:]
    if len(data) != need:
        raise ValueError("length mismatch: have %d bytes, need %d" % (len(data), need))
    bits = []
    for x in data:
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
    """Exact girth: BFS from every vertex; for edge (u,w) non-tree with
    dist d(u), d(w): cycle length d(u)+d(w)+1 bounds girth; minimum over all
    roots is exact."""
    best = float('inf')
    for s in range(n):
        dist = [-1] * n; par = [-1] * n
        dist[s] = 0; q = deque([s])
        while q:
            u = q.popleft()
            if 2 * dist[u] + 1 >= best: break
            for w in adj[u]:
                if dist[w] == -1:
                    dist[w] = dist[u] + 1; par[w] = u; q.append(w)
                elif par[u] != w:
                    best = min(best, dist[u] + dist[w] + 1)
    return best

def connected(n, adj):
    seen = {0}; st = [0]
    while st:
        u = st.pop()
        for w in adj[u]:
            if w not in seen: seen.add(w); st.append(w)
    return len(seen) == n

def check(path):
    m = re.match(r'r(\d+)_m(\d+)_g(\d+)_n(\d+)\.g6$', os.path.basename(path))
    if not m: return None, "BAD FILENAME"
    r, mm, g, nn = map(int, m.groups())
    raw = open(path, 'rb').read()
    sha = hashlib.sha256(raw).hexdigest()
    lines = [l for l in raw.decode('ascii').split('\n') if l.strip() != '']
    out = dict(file=os.path.basename(path), r=r, m=mm, g=g, n=nn, sha=sha)
    errs = []
    if len(lines) != 1: errs.append("expected 1 graph, found %d lines" % len(lines))
    s = lines[0].rstrip('\r')
    try:
        n, adj = decode_g6(s)
    except ValueError as e:
        out['ok'] = False; out['errs'] = ["decode: %s" % e]; return out, None
    # simple: decoder only fills upper triangle -> no loops/multi; double-check
    for v in range(n):
        if v in adj[v]: errs.append("loop at %d" % v)
    if n != nn: errs.append("order %d != filename %d" % (n, nn))
    degs = Counter(len(a) for a in adj)
    out['degcount'] = dict(sorted(degs.items()))
    if set(degs) != {r, mm}: errs.append("degree set %s != {%d,%d}" % (sorted(degs), r, mm))
    gb = girth_bfs(n, adj)
    out['girth_bfs'] = gb
    import networkx as nx
    G = nx.Graph(); G.add_nodes_from(range(n))
    G.add_edges_from((u, w) for u in range(n) for w in adj[u] if u < w)
    gnx = nx.girth(G)
    out['girth_nx'] = gnx
    if gb != g: errs.append("girth(BFS) %s != %d" % (gb, g))
    if gnx != g: errs.append("girth(nx) %s != %d" % (gnx, g))
    out['edges'] = G.number_of_edges()
    out['connected'] = connected(n, adj) and nx.is_connected(G)
    if not out['connected']: errs.append("disconnected")
    out['ok'] = not errs; out['errs'] = errs
    return out, None

if __name__ == '__main__':
    files = sorted(glob.glob(os.path.join(sys.argv[1], '*.g6')),
                   key=lambda p: tuple(int(x) for x in re.findall(r'\d+', os.path.basename(p))))
    allok = True
    for f in files:
        o, e = check(f)
        if o is None: print(f, e); allok = False; continue
        allok &= o['ok']
        print("%-24s %s n=%d E=%s deg=%s girthBFS=%s girthNX=%s conn=%s sha256=%s %s" % (
            o['file'], 'PASS' if o['ok'] else 'FAIL', o['n'], o.get('edges'), o.get('degcount'),
            o.get('girth_bfs'), o.get('girth_nx'), o.get('connected'), o['sha'], '; '.join(o['errs'])))
    print("TOTAL %d files, %s" % (len(files), "ALL PASS" if allok else "SOME FAIL"))

# ---------------------------------------------------------------------------
# Prior-art table compiled by referee 3 (re-derived, not copied from cells.txt):
#   GJV = arXiv:2411.17351 v2 tables.tex (identical to v1), (lower, upper)
#   LOOP = Zenodo 24641243 v1.2.0 (latest; md5 59d9fa85...) claims.tsv
#   None = cell absent from that source.
PRIOR = {
 (3,5,10):(98,126,None),(3,6,10):(115,135,None),(3,7,10):(134,182,178),
 (3,8,10):(151,206,202),(3,9,10):(168,200,None),(3,10,10):(186,272,246),
 (3,11,10):(204,274,268),(3,12,10):(221,265,None),(3,13,10):(240,338,314),
 (3,14,10):(257,342,334),(3,15,10):(274,330,None),(3,16,10):(292,404,382),
 (3,17,10):(310,410,400),(3,18,10):(327,395,None),
 (3,7,12):(272,334,None),(3,8,12):(308,374,None),(3,10,12):(381,488,None),
 (3,11,12):(418,498,None),
 (4,9,8):(165,201,None),(4,10,8):(182,206,None),(4,11,8):(199,302,236),
 (5,10,7):(211,302,296),
 # (4,14,7) is outside the GJV table (r=4 stops at m=13).  Lower bound = Moore
 # bound 183.  Exoo-Jajcay JGT 81 (2016) Th. 1.2 (cited by GJV for the Moore-bound
 # cages {4,8};7 and {4,10};7) -> treated as known; see report.
 (4,14,7):(183,None,None),
}

def moore(r, m, g):
    if g % 2:
        t = (g - 1) // 2
        return 1 + m * sum((r - 1) ** i for i in range(t))
    t = g // 2
    s = sum((r - 1) ** i for i in range(t - 1))
    return (1 + (m - 1) * s) + (1 + (r - 1) * s)

def classify(r, m, g, n):
    lb, gjv, loop = PRIOR[(r, m, g)]
    if (r, m, g) == (4, 14, 7):
        return lb, None, "EJ2016 Th1.2 (Moore cage, even m)", "NOT-NEW (EXACT, already known)"
    cands = [(gjv, "GJV table")] + ([(loop, "Loop Zenodo 24641243")] if loop else [])
    prev, src = min(cands)
    if n >= prev: return lb, prev, src, "NOT-NEW"
    frac = (prev - n) / (prev - lb)
    cls = "NEW-STRONG" if frac >= 0.25 else "NEW-WEAK"
    if n == lb: cls += " EXACT"
    return lb, prev, src, "%s (closes %.0f%% of gap)" % (cls, 100 * frac)

if __name__ == '__main__':
    print()
    print("| r | m | g | ours | Moore-type LB (own calc) | proven LB | previous best | source | class |")
    print("|---|---|---|---|---|---|---|---|---|")
    for f in files:
        r, mm, g, n = map(int, re.match(r'r(\d+)_m(\d+)_g(\d+)_n(\d+)', os.path.basename(f)).groups())
        if (r, mm, g) not in PRIOR:
            print("| %d | %d | %d | %d | %d | ? | ? | ? | UNREVIEWED (no prior-art entry) |" % (r, mm, g, n, moore(r, mm, g))); continue
        lb, prev, src, cls = classify(r, mm, g, n)
        print("| %d | %d | %d | %d | %d | %d | %s | %s | %s |" % (r, mm, g, n, moore(r, mm, g), lb, prev if prev else "183 (=LB)", src, cls))
