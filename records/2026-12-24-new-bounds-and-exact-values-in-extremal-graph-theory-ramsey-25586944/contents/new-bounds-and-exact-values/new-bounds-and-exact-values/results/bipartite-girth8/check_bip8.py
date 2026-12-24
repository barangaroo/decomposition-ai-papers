#!/usr/bin/env python3
"""Standalone checker for the bipartite-girth8 package (python3, standard library only).

Usage (from any directory):
    python3 -I check_bip8.py            # full run (about a minute)
    python3 -I check_bip8.py --quick    # skip the W(q) deletion search (part D)

The quantity is ex(n,n;{C4,C6}): the largest number of edges in a bipartite graph whose two
parts both have n vertices and which has no 4-cycle and no 6-cycle (girth >= 8).

Part A  certificates.  For every certs/**/bip8_n<N>_e<E>.g6 it
        - decodes graph6 strictly (legal characters, exact length, zero padding bits, one graph);
        - checks 2N vertices, exactly E edges, no loops;
        - 2-colours every component (so the graph is bipartite) and runs a subset sum over the
          components to decide whether some proper 2-colouring has both colour classes of size N;
        - computes the girth twice: BFS from every root, and 1 + min over edges uv of
          dist_{G-uv}(u,v).  Both must be exactly 8, and an explicit 8-cycle is extracted and
          checked edge by edge.
Part B  exact values n = 18, 20, 27.  Decodes the Afzaly-McKay sparse6 files in
        reference/afzaly-mckay/ (SHA-256 pinned), checks each listed graph (order, edge count,
        bipartite, girth >= 8) and lists every achievable part size.  If no listed graph on 2n
        vertices has an (n,n) split, then, PROVIDED the list is complete (Afzaly-McKay's claim,
        not peer-reviewed), ex(n,n) <= b46(2n) - 1, which the certificate attains.
Part C  dominance between rows.  For every row it computes what the OTHER certificates give
        for free: (i) the certificate for n-1 plus one new vertex on each side (pendant step,
        +2, or +3 when some left/right pair is at distance >= 5), and (ii) greedy deletion of
        vertex pairs (one per side, minimum lost edges first) from every larger certificate.
        Rows where this reaches the claimed value are flagged IMPLIED; a row where it beats the
        claimed value is a FAIL.
Part D  trivial baselines.  Builds the symplectic generalized quadrangle W(q), q = 3, 4, 5,
        from scratch (GF(4) by table) and checks its incidence graph ((q+1)-regular, girth 8).
        D1 checks the explicit W(q) deletion witnesses in reference/wq_deletions.txt (n points
        and n lines spanning E incidences); these certify the NEW-WEAK rows.  D2 iterates the
        add_pair step on W(3) and W(4).  D3 (skipped with --quick) runs a seeded tabu search for
        W(q) deletions at every row, so NEW-STRONG rows are compared with a fresh baseline.
Part E  records.csv.  Every row's value equals its certificate's edge count, and the
        classification column is consistent with parts A-D.

Nothing here is imported from the search code or from earlier referee scripts.
"""
import sys as _sys_guard
if not __debug__:
    _sys_guard.exit("This checker relies on assert statements; run it without python -O.")
import csv
import glob
import hashlib
import os
import random
import re
import sys
from collections import deque

HERE = os.path.dirname(os.path.abspath(__file__))
QUICK = "--quick" in sys.argv
FAILS = []


def fail(msg):
    FAILS.append(msg)
    print("  FAIL: " + msg)


# ------------------------------------------------------------------ decoders
def decode_graph6(text):
    lines = [ln for ln in text.split("\n") if ln.strip()]
    if len(lines) != 1:
        raise ValueError("expected exactly one graph, found %d lines" % len(lines))
    s = lines[0].strip()
    if s.startswith(">>"):
        raise ValueError("header not accepted")
    d = [ord(c) - 63 for c in s]
    if not d or any(x < 0 or x > 63 for x in d):
        raise ValueError("illegal graph6 character")
    if d[0] < 63:
        n, pos = d[0], 1
    else:
        if len(d) < 4 or d[1] == 63:
            raise ValueError("unsupported size field")
        n, pos = (d[1] << 12) | (d[2] << 6) | d[3], 4
    nbits = n * (n - 1) // 2
    body = d[pos:]
    if len(body) != (nbits + 5) // 6:
        raise ValueError("body length %d, expected %d" % (len(body), (nbits + 5) // 6))
    bits = []
    for x in body:
        for b in range(5, -1, -1):
            bits.append((x >> b) & 1)
    if any(bits[nbits:]):
        raise ValueError("nonzero padding bits")
    adj = [set() for _ in range(n)]
    k = 0
    for j in range(1, n):
        for i in range(j):
            if bits[k]:
                adj[i].add(j)
                adj[j].add(i)
            k += 1
    return adj


def decode_sparse6(line):
    s = line.strip()
    if not s.startswith(":"):
        raise ValueError("not sparse6")
    d = [ord(c) - 63 for c in s[1:]]
    if any(x < 0 or x > 63 for x in d):
        raise ValueError("illegal sparse6 character")
    if d[0] < 63:
        n, pos = d[0], 1
    else:
        n, pos = (d[1] << 12) | (d[2] << 6) | d[3], 4
    k = max(1, (n - 1).bit_length())
    bits = []
    for x in d[pos:]:
        for b in range(5, -1, -1):
            bits.append((x >> b) & 1)
    adj = [set() for _ in range(n)]
    v, p, nedge = 0, 0, 0
    while p + 1 + k <= len(bits):
        b = bits[p]
        x = 0
        for t in bits[p + 1:p + 1 + k]:
            x = (x << 1) | t
        p += 1 + k
        if b:
            v += 1
        if x >= n or v >= n:
            break
        if x > v:
            v = x
        else:
            if x == v:
                raise ValueError("loop")
            if v in adj[x]:
                raise ValueError("multi-edge")
            adj[x].add(v)
            adj[v].add(x)
            nedge += 1
    return adj


def encode_graph6(adj):
    n = len(adj)
    assert n < 63 * 64 * 64
    out = [chr(n + 63)] if n < 63 else [chr(126), chr((n >> 12) + 63), chr(((n >> 6) & 63) + 63), chr((n & 63) + 63)]
    acc, cnt = 0, 0
    for j in range(1, n):
        for i in range(j):
            acc = (acc << 1) | (1 if j in adj[i] else 0)
            cnt += 1
            if cnt == 6:
                out.append(chr(acc + 63))
                acc, cnt = 0, 0
    if cnt:
        out.append(chr((acc << (6 - cnt)) + 63))
    return "".join(out)


# ------------------------------------------------------------------ graph routines
def nedges(adj):
    return sum(len(a) for a in adj) // 2


def two_colour(adj):
    """Return (colour list, [(size0,size1,comp vertex list)...]) or None if not bipartite."""
    n = len(adj)
    col = [-1] * n
    comps = []
    for s in range(n):
        if col[s] >= 0:
            continue
        col[s] = 0
        q = [s]
        for u in q:
            for w in adj[u]:
                if col[w] < 0:
                    col[w] = 1 - col[u]
                    q.append(w)
                elif col[w] == col[u]:
                    return None
        c0 = sum(1 for u in q if col[u] == 0)
        comps.append((c0, len(q) - c0, q))
    return col, comps


def balanced_colouring(adj, half):
    """Subset sum over components: a proper 2-colouring with both classes of size `half`,
    or None.  Also returns the set of achievable class-0 sizes."""
    tc = two_colour(adj)
    if tc is None:
        return None, None
    col, comps = tc
    reach = {0: []}
    for idx, (a, b, _) in enumerate(comps):
        nxt = {}
        for s, choice in reach.items():
            for flip, add in ((0, a), (1, b)):
                if s + add not in nxt:
                    nxt[s + add] = choice + [flip]
        reach = nxt
    sizes = sorted(reach)
    if half not in reach:
        return None, sizes
    side = [0] * len(adj)
    for (a, b, verts), flip in zip(comps, reach[half]):
        for u in verts:
            side[u] = col[u] ^ flip
    return side, sizes


def girth_bfs(adj, want_cycle=False):
    """Exact girth by BFS from every root; optionally a shortest cycle (list of vertices)."""
    n = len(adj)
    best, cyc = float("inf"), None
    for r in range(n):
        dist = [-1] * n
        par = [-1] * n
        dist[r] = 0
        q = deque([r])
        while q:
            u = q.popleft()
            if 2 * dist[u] > best:  # any cycle closed at u has length >= 2*dist[u]
                break
            for w in adj[u]:
                if dist[w] < 0:
                    dist[w] = dist[u] + 1
                    par[w] = u
                    q.append(w)
                elif w != par[u]:
                    L = dist[u] + dist[w] + 1
                    if L < best or (want_cycle and cyc is None and L == best):
                        p1, p2 = [u], [w]
                        while par[p1[-1]] >= 0:
                            p1.append(par[p1[-1]])
                        while par[p2[-1]] >= 0:
                            p2.append(par[p2[-1]])
                        c = p1[::-1] + p2[:-1]
                        if len(set(c)) == len(c) == L:
                            best, cyc = L, c
                        elif L < best:
                            best, cyc = L, None
    return best, cyc


def girth_edge_deletion(adj, cap):
    """1 + min over edges uv of dist_{G-uv}(u,v), searching only up to distance cap-1."""
    best = float("inf")
    for u in range(len(adj)):
        for v in adj[u]:
            if v < u:
                continue
            dist = {u: 0}
            q = deque([u])
            found = None
            while q and found is None:
                x = q.popleft()
                if dist[x] + 1 > min(best, cap) - 2:  # only paths giving a cycle < min(best,cap)
                    break
                for y in adj[x]:
                    if x == u and y == v:
                        continue
                    if y not in dist:
                        dist[y] = dist[x] + 1
                        if y == v:
                            found = dist[y]
                            break
                        q.append(y)
            if found is not None:
                best = min(best, found + 1)
    return best


def check_cycle(adj, cyc, L):
    return (cyc is not None and len(cyc) == L and len(set(cyc)) == L
            and all(cyc[(i + 1) % L] in adj[cyc[i]] for i in range(L)))


def bfs_dist(adj, s):
    dist = {s: 0}
    q = deque([s])
    while q:
        x = q.popleft()
        for y in adj[x]:
            if y not in dist:
                dist[y] = dist[x] + 1
                q.append(y)
    return dist


# ------------------------------------------------------------------ self-tests
def cycle_graph(n):
    adj = [set() for _ in range(n)]
    for i in range(n):
        adj[i].add((i + 1) % n)
        adj[(i + 1) % n].add(i)
    return adj


def heawood():
    adj = [set() for _ in range(14)]
    for i in range(7):  # points i, lines 7+j ; line j = {j, j+1, j+3}
        for d in (0, 1, 3):
            adj[(i + d) % 7].add(7 + i)
            adj[7 + i].add((i + d) % 7)
    return adj


def selftests():
    print("Self-tests:")
    ok = True

    def t(name, cond):
        nonlocal ok
        ok &= bool(cond)
        print("  %-62s %s" % (name, "pass" if cond else "FAIL"))

    h = heawood()
    t("Heawood graph: girth 6 both methods", girth_bfs(h)[0] == 6 and girth_edge_deletion(h, 9) == 6)
    t("Heawood graph: balanced (7,7)", balanced_colouring(h, 7)[0] is not None)
    tc = build_wq(2)
    g, c = girth_bfs(tc, True)
    t("W(2) incidence graph (Tutte-Coxeter): 30 vertices, 45 edges, girth 8",
      len(tc) == 30 and nedges(tc) == 45 and g == 8 and check_cycle(tc, c, 8)
      and girth_edge_deletion(tc, 9) == 8)
    c8 = cycle_graph(8)
    t("C8: girth 8, balanced (4,4)", girth_bfs(c8)[0] == 8 and balanced_colouring(c8, 4)[0] is not None)
    c7 = cycle_graph(7)
    t("C7: not bipartite", two_colour(c7) is None)
    star = [set() for _ in range(4)]
    for i in (1, 2, 3):
        star[0].add(i)
        star[i].add(0)
    t("K_{1,3}: bipartite but no (2,2) split", balanced_colouring(star, 2)[0] is None)
    two = [set() for _ in range(8)]  # K_{1,3} + K_{1,3}: components (1,3),(1,3) -> 4 = 1+3
    for base in (0, 4):
        for i in (1, 2, 3):
            two[base].add(base + i)
            two[base + i].add(base)
    t("2 x K_{1,3}: (4,4) split found by subset sum over components",
      balanced_colouring(two, 4)[0] is not None)
    t("graph6 round trip on W(3)", decode_graph6(encode_graph6(build_wq(3))) == build_wq(3))
    try:
        s = encode_graph6(c8)
        decode_graph6(s[:-1] + chr(ord(s[-1]) + 1))
        bad = False
    except ValueError:
        bad = True
    t("graph6 decoder rejects nonzero padding", bad)
    return ok


# ------------------------------------------------------------------ W(q)
GF4_MUL = [[0, 0, 0, 0], [0, 1, 2, 3], [0, 2, 3, 1], [0, 3, 1, 2]]  # 2 = a, 3 = a^2 = a+1


def field(q):
    if q == 4:
        add = lambda x, y: x ^ y
        mul = lambda x, y: GF4_MUL[x][y]
        neg = lambda x: x
    else:
        add = lambda x, y: (x + y) % q
        mul = lambda x, y: (x * y) % q
        neg = lambda x: (-x) % q
    inv = {x: next(y for y in range(1, q) if mul(x, y) == 1) for x in range(1, q)}
    return add, mul, neg, inv


def build_wq(q):
    """Incidence graph of W(q): points of PG(3,q), lines totally isotropic for
    B(x,y) = x0y1 - x1y0 + x2y3 - x3y2.  Points are vertices 0..P-1, lines P..2P-1."""
    add, mul, neg, inv = field(q)

    def norm(v):
        for c in v:
            if c:
                i = inv[c]
                return tuple(mul(i, x) for x in v)
        return None

    pts = sorted({norm(v) for v in __import__("itertools").product(range(q), repeat=4) if any(v)})
    idx = {p: i for i, p in enumerate(pts)}

    def B(x, y):
        return add(add(mul(x[0], y[1]), neg(mul(x[1], y[0]))), add(mul(x[2], y[3]), neg(mul(x[3], y[2]))))

    lines = set()
    for i, x in enumerate(pts):
        for y in pts[i + 1:]:
            if B(x, y) == 0:
                span = set()
                for a in range(q):
                    for b in range(q):
                        if a or b:
                            span.add(idx[norm(tuple(add(mul(a, xi), mul(b, yi)) for xi, yi in zip(x, y)))])
                lines.add(frozenset(span))
    lines = sorted(sorted(l) for l in lines)
    P = len(pts)
    assert len(lines) == P, (q, P, len(lines))
    adj = [set() for _ in range(2 * P)]
    for j, l in enumerate(lines):
        for p in l:
            adj[p].add(P + j)
            adj[P + j].add(p)
    return adj


def wq_deletion(adj, keep, iters, seed):
    """Choose `keep` points and `keep` lines of the incidence graph adj (points 0..P-1, lines
    P..2P-1) spanning as many incidences as possible.  Greedy peeling, then tabu swaps."""
    rnd = random.Random(seed)
    P = len(adj) // 2
    inS = [True] * (2 * P)
    g = [len(a) for a in adj]  # neighbours inside S
    def remove(x):
        inS[x] = False
        for y in adj[x]:
            g[y] -= 1

    def add(x):
        inS[x] = True
        for y in adj[x]:
            g[y] += 1

    cnt = [P, P]
    while cnt[0] > keep or cnt[1] > keep:
        side = 0 if cnt[0] >= cnt[1] else 1
        lo, hi = (0, P) if side == 0 else (P, 2 * P)
        m = min(g[x] for x in range(lo, hi) if inS[x])
        cand = [x for x in range(lo, hi) if inS[x] and g[x] == m]
        remove(rnd.choice(cand))
        cnt[side] -= 1
    cur = sum(g[x] for x in range(P) if inS[x])
    best, bestS = cur, inS[:]
    tabu = [0] * (2 * P)
    for it in range(1, iters + 1):
        side = it & 1
        lo, hi = (0, P) if side == 0 else (P, 2 * P)
        ins = [x for x in range(lo, hi) if inS[x]]
        outs = [x for x in range(lo, hi) if not inS[x] and tabu[x] <= it]
        if not ins or not outs:
            continue
        m = min(g[x] for x in ins)
        M = max(g[x] for x in outs)
        x = rnd.choice([u for u in ins if g[u] == m])
        y = rnd.choice([u for u in outs if g[u] == M])
        cur += M - m
        remove(x)
        add(y)
        tabu[x] = it + 4 + rnd.randrange(8)
        if cur > best:
            best, bestS = cur, inS[:]
    return best, bestS


def induced(adj, S):
    idx = {}
    for x in range(len(adj)):
        if S[x]:
            idx[x] = len(idx)
    out = [set() for _ in idx]
    for x, i in idx.items():
        for y in adj[x]:
            if y in idx:
                out[i].add(idx[y])
    return out


# ------------------------------------------------------------------ dominance helpers
def greedy_delete_profile(adj, side, n_from, n_to):
    """Delete vertex pairs (one per side), cheapest first; returns {n: edges} for n_to..n_from-1."""
    alive = set(range(len(adj)))
    deg = [len(a) for a in adj]
    A = [set(a) for a in adj]
    e = nedges(adj)
    prof = {}
    n = n_from
    while n > n_to:
        L = [v for v in alive if side[v] == 0]
        R = [v for v in alive if side[v] == 1]
        bL = min(L, key=lambda v: (deg[v], v))
        bR = min(R, key=lambda v: (deg[v], v))
        bestc, pair = deg[bL] + deg[bR], (bL, bR)
        for a in alive:
            for b in A[a]:
                if side[a] == 0:
                    c = deg[a] + deg[b] - 1
                    if c < bestc:
                        bestc, pair = c, (a, b)
        for v in pair:
            for w in A[v]:
                A[w].discard(v)
                deg[w] -= 1
            A[v] = set()
            deg[v] = 0
            alive.discard(v)
        e -= bestc
        n -= 1
        prof[n] = e
    return prof


def add_pair(adj, side):
    """Add a new left vertex u and a new right vertex v with the edge uv; join u to a set W of
    old right vertices and v to a set X of old left vertices.  The new graph is balanced and
    still has girth >= 8 iff (distances in the old graph, infinite across components)
      - the vertices of W are pairwise at distance >= 6 (cycles u-w..w'-u),
      - the vertices of X are pairwise at distance >= 6 (cycles v-x..x'-v),
      - every x in X and w in W are at distance >= 5 (cycles u-v-x..w-u).
    (A cycle through u and v that avoids uv has length >= 4 + 5 + 5.)  The gain is
    |W| + |X| + 1.  W = {w}, X = {} always works (the +2 pendant step).  Here: for every start
    pair (x,w) at distance >= 5, greedily extend X (lowest index first), then W.
    Returns (gain, X, W)."""
    n = len(adj)
    D = [bfs_dist(adj, s) for s in range(n)]
    L = [v for v in range(n) if side[v] == 0]
    R = [v for v in range(n) if side[v] == 1]
    far = lambda a, t: sum(1 << b for b in range(n) if D[a].get(b, 99) >= t)
    maskL = sum(1 << v for v in L)
    maskR = sum(1 << v for v in R)
    f6 = {v: far(v, 6) for v in range(n)}
    f5 = {v: far(v, 5) for v in range(n)}
    best = (2, [], [R[0]] if R else [])
    for x in L:
        for w in R:
            if not (f5[x] >> w) & 1:
                continue
            X, W = [x], [w]
            cand = maskL & f6[x] & f5[w]
            while cand:
                b = (cand & -cand).bit_length() - 1
                X.append(b)
                cand &= f6[b] & ~(1 << b)
            cand = maskR & f6[w]
            for a in X:
                cand &= f5[a]
            while cand:
                b = (cand & -cand).bit_length() - 1
                W.append(b)
                cand &= f6[b] & ~(1 << b)
            if len(X) + len(W) + 1 > best[0]:
                best = (len(X) + len(W) + 1, X, W)
    return best


def apply_add_pair(adj, side, X, W):
    n = len(adj)
    out = [set(a) for a in adj] + [set(), set()]
    u, v = n, n + 1
    for a, b in [(u, v)] + [(u, w) for w in W] + [(v, x) for x in X]:
        out[a].add(b)
        out[b].add(a)
    return out, list(side) + [0, 1]


# ------------------------------------------------------------------ main
def main():
    print("bipartite-girth8 checker (stdlib only)\n")
    if not selftests():
        fail("self-tests")

    # ---------------- Part A
    print("\nPart A: certificates")
    certs = {}
    files = sorted(glob.glob(os.path.join(HERE, "certs", "**", "bip8_n*_e*.g6"), recursive=True),
                   key=lambda p: (("superseded" in p), int(re.search(r"_n(\d+)_", p).group(1))))
    for path in files:
        rel = os.path.relpath(path, HERE)
        m = re.fullmatch(r"bip8_n(\d+)_e(\d+)\.g6", os.path.basename(path))
        N, E = int(m.group(1)), int(m.group(2))
        raw = open(path, "rb").read()
        try:
            adj = decode_graph6(raw.decode("ascii"))
        except ValueError as ex:
            fail("%s: %s" % (rel, ex))
            continue
        if any(i in a for i, a in enumerate(adj)):
            fail("%s: loop" % rel)
        side, sizes = balanced_colouring(adj, N)
        g1, cyc = girth_bfs(adj, True)
        g2 = girth_edge_deletion(adj, 9)
        comps = len(two_colour(adj)[1]) if two_colour(adj) else None
        degs = [len(a) for a in adj]
        ok = (len(adj) == 2 * N and nedges(adj) == E and side is not None
              and g1 == 8 and g2 == 8 and check_cycle(adj, cyc, 8))
        print("  %s %-38s order=%d edges=%d bipartite=%s (%d,%d)-split=%s comps=%s deg=%d..%d "
              "girth_bfs=%s girth_edge=%s 8-cycle=%s sha256=%s"
              % ("PASS" if ok else "FAIL", rel, len(adj), nedges(adj), sizes is not None, N, N,
                 side is not None, comps, min(degs), max(degs), g1, g2,
                 "ok" if check_cycle(adj, cyc, 8) else "MISSING",
                 hashlib.sha256(raw).hexdigest()[:16]))
        if not ok:
            fail("%s invalid" % rel)
        elif "superseded" not in rel:
            if N in certs:
                fail("two main certificates for n=%d" % N)
            certs[N] = (E, adj, side, rel)
    print("  %d main certificates valid" % len(certs))

    # ---------------- Part B
    print("\nPart B: exact values from Afzaly-McKay b46 lists (conditional on completeness)")
    ref = {
        18: ("b46_n36e55.s6", 55, 1, "aaed1a9a512d74c0f79730f574fe2500604628cb1e1f9abbc3233d73c75d0066"),
        20: ("b46_n40e63.s6", 63, 1, "e24361d3b35a1d6dafb8d03bda5866d555ddf7fd24b3f5acae91b633a602297f"),
        27: ("b46_n54e92.s6", 92, 2, "014bb093a354c76544ff1721f372bfc98899d7429ff7ebc8796fdd7bb9611937"),
    }
    exact = {}
    for n, (fn, ne, ng, sha) in ref.items():
        p = os.path.join(HERE, "reference", "afzaly-mckay", fn)
        raw = open(p, "rb").read()
        h = hashlib.sha256(raw).hexdigest()
        graphs = [decode_sparse6(ln) for ln in raw.decode("ascii").split("\n") if ln.strip()]
        good = h == sha and len(graphs) == ng
        anybal = False
        for k, gr in enumerate(graphs):
            bal, sizes = balanced_colouring(gr, n)
            gg = girth_bfs(gr)[0]
            okg = len(gr) == 2 * n and nedges(gr) == ne and sizes is not None and gg >= 8
            good &= okg
            anybal |= bal is not None
            print("  %s graph %d: order=%d edges=%d bipartite=%s girth=%s achievable part sizes=%s "
                  "(n,n) possible=%s" % (fn, k, len(gr), nedges(gr), sizes is not None, gg,
                                         sorted(set(min(s, 2 * n - s) for s in sizes)) if sizes else None,
                                         bal is not None))
        cert_ok = n in certs and certs[n][0] == ne - 1
        if good and not anybal and cert_ok:
            exact[n] = ne - 1
            print("  n=%d: sha256 ok; list of %d extremal graph(s) on %d vertices has no (n,n) split -> "
                  "ex(%d,%d) <= %d; certificate has %d -> ex(%d,%d) = %d  [CONDITIONAL on completeness]"
                  % (n, ng, 2 * n, n, n, ne - 1, certs[n][0], n, n, ne - 1))
        else:
            fail("exact value n=%d not established" % n)

    # ---------------- Part C
    print("\nPart C: what the other certificates give (pendant/add step and greedy pair deletion)")
    implied = {}
    how = {}
    Ns = sorted(certs)
    profiles = {}
    for m_ in Ns:
        lo = max(Ns[0], m_ - 40)
        profiles[m_] = greedy_delete_profile(certs[m_][1], certs[m_][2], m_, lo)
    gains = {}
    for m_ in Ns:
        gain, X, W = add_pair(certs[m_][1], certs[m_][2])
        big, bside = apply_add_pair(certs[m_][1], certs[m_][2], X, W)
        okb = (nedges(big) == certs[m_][0] + gain and balanced_colouring(big, m_ + 1)[0] is not None
               and girth_bfs(big)[0] >= 8)
        if not okb:
            fail("add-pair construction on n=%d does not give a valid graph" % m_)
        gains[m_] = gain
    for n in Ns:
        bestv, src = -1, ""
        if n - 1 in certs:
            v = certs[n - 1][0] + gains[n - 1]
            if v > bestv:
                bestv, src = v, "n=%d cert + added pair (+%d)" % (n - 1, gains[n - 1])
        for m_ in Ns:
            if m_ > n and n in profiles[m_]:
                v = profiles[m_][n]
                if v > bestv:
                    bestv, src = v, "n=%d cert minus %d pairs" % (m_, m_ - n)
        implied[n], how[n] = bestv, src
        E = certs[n][0]
        tag = "IMPLIED" if bestv >= E else ""
        if bestv > E:
            tag = "DOMINATED"
            fail("n=%d: claimed %d but other certificates give %d (%s)" % (n, E, bestv, src))
        print("  n=%3d claimed=%4d  best from other rows=%4s (%s) %s" % (n, E, bestv if bestv >= 0 else "-", src, tag))
    # superseded n=97 graph: show it is dominated
    for path in files:
        if "superseded" in path:
            m = re.search(r"_n(\d+)_e(\d+)", path)
            n, E = int(m.group(1)), int(m.group(2))
            print("  superseded %s: %d < current n=%d certificate %d" % (os.path.basename(path), E, n, certs[n][0]))

    # ---------------- Part D
    print("\nPart D: trivial baselines from the generalized quadrangle W(q)")
    hosts = {}
    for q in (3, 4, 5):
        H = build_wq(q)
        gq, cq = girth_bfs(H, True)
        okh = (all(len(a) == q + 1 for a in H) and len(H) == 2 * (q ** 3 + q ** 2 + q + 1)
               and gq == 8 and check_cycle(H, cq, 8))
        print("  W(%d): %d points, %d lines, (q+1)-regular, girth 8: %s" % (q, len(H) // 2, len(H) // 2, okh))
        if not okh:
            fail("W(%d) construction" % q)
        hosts[q] = H
    # D1: explicit W(q) deletion witnesses
    print("  D1: W(q) deletion witnesses (reference/wq_deletions.txt)")
    wq_wit = {}
    for ln in open(os.path.join(HERE, "reference", "wq_deletions.txt")):
        if ln.startswith("#") or not ln.strip():
            continue
        head, pts, lns = ln.split("|")
        n, q, E = map(int, head.split())
        pts = [int(x) for x in pts.split(",")]
        lns = [int(x) for x in lns.split(",")]
        H = hosts[q]
        P = len(H) // 2
        S = [False] * (2 * P)
        for x in pts:
            S[x] = True
        for x in lns:
            S[P + x] = True
        sub = induced(H, S)
        ok = len(set(pts)) == len(set(lns)) == n and all(0 <= x < P for x in pts + lns) and nedges(sub) == E
        print("    n=%3d: %d points + %d lines of W(%d) span %d incidences (claimed %d) %s"
              % (n, len(set(pts)), len(set(lns)), q, nedges(sub), E, "ok" if ok else "FAIL"))
        if not ok:
            fail("W(q) witness n=%d" % n)
        else:
            wq_wit[n] = E
    # D2: W(q) plus greedily added vertex pairs (the add_pair step of part C, iterated)
    print("  D2: W(q) + added vertex pairs (greedy chain)")
    chain = {}
    for q, top in ((3, 60), (4, 110)):
        g = hosts[q]
        P = len(g) // 2
        side = [0] * P + [1] * P
        e = nedges(g)
        steps = []
        for k in range(P + 1, min(top, max(Ns)) + 1):
            gain, X, W = add_pair(g, side)
            g, side = apply_add_pair(g, side, X, W)
            e += gain
            chain[k] = max(chain.get(k, -1), e)
            steps.append("%d:%d" % (k, e))
        if girth_bfs(g)[0] < 8 or nedges(g) != e or balanced_colouring(g, len(g) // 2)[0] is None:
            fail("W(%d) chain invalid" % q)
        print("    W(%d) chain: %s" % (q, " ".join(steps)))
    # D3: tabu search for W(q) deletions (informational, skipped with --quick)
    wq_search = {}
    if not QUICK:
        print("  D3: W(q) deletion search (seeded tabu search; a lower bound on the deletion baseline)")
        for n in Ns:
            best, bq = -1, None
            for q in (3, 4, 5):
                P = len(hosts[q]) // 2
                if n > P or n < P - 75:
                    continue
                for seed in range(4):
                    v, S = wq_deletion(hosts[q], n, 6000, seed)
                    sub = induced(hosts[q], S)
                    assert len(sub) == 2 * n and nedges(sub) == v
                    if v > best:
                        best, bq = v, q
            wq_search[n] = best
            E = certs[n][0]
            print("    n=%3d claimed=%4d  found=%4s (q=%s) %s"
                  % (n, E, best if best >= 0 else "-", bq, "REACHED" if best >= E else "margin +%d" % (E - best)))

    # ---------------- Part E
    print("\nPart E: records.csv consistency")
    rows = list(csv.DictReader(open(os.path.join(HERE, "records.csv"))))
    seen = set()
    for r in rows:
        n, E, cls = int(r["n"]), int(r["edges"]), r["classification"]
        seen.add(n)
        problems = []
        if n not in certs or certs[n][0] != E or certs[n][3] != r["cert"]:
            problems.append("value/cert mismatch")
        base = int(r["best_trivial_baseline"]) if r["best_trivial_baseline"] else -1
        pub = int(r["published"]) if r["published"] and r["published_kind"] == "lower" else -1
        trivial = max(wq_wit.get(n, -1), chain.get(n, -1), wq_search.get(n, -1))
        if cls == "NEW-WEAK" or cls.startswith("EXACT"):
            if max(wq_wit.get(n, -1), chain.get(n, -1)) < E:
                problems.append("no W(q) deletion witness or W(q) chain reaches the value")
            if base != E:
                problems.append("best_trivial_baseline should equal the value")
        if cls == "NEW-STRONG":
            if max(trivial, pub, base) >= E:
                problems.append("a trivial baseline or published value reaches it")
            if base != max(base, trivial):
                problems.append("best_trivial_baseline %d below checker's %d" % (base, trivial))
            if r["margin"] != "+%d" % (E - base):
                problems.append("margin column")
        if cls.startswith("EXACT"):
            if exact.get(n) != E:
                problems.append("exact value not established")
        elif cls not in ("NEW-WEAK", "NEW-STRONG"):
            problems.append("unknown classification")
        flag = r["implied_by_other_rows"].strip().lower()
        if (flag == "yes") != (implied.get(n, -1) >= E):
            problems.append("implied_by_other_rows=%s but part C gives %d" % (flag, implied.get(n, -1)))
        print("  n=%3d %-4d %-30s %s" % (n, E, cls, "ok" if not problems else "; ".join(problems)))
        if problems:
            fail("records.csv n=%d: %s" % (n, "; ".join(problems)))
    if seen != set(certs):
        fail("records.csv rows and certificates differ: %s" % sorted(seen ^ set(certs)))

    print()
    print("ALL CHECKS PASSED" if not FAILS else "FAILURES: %d" % len(FAILS))
    return 0 if not FAILS else 1


if __name__ == "__main__":
    sys.exit(main())
