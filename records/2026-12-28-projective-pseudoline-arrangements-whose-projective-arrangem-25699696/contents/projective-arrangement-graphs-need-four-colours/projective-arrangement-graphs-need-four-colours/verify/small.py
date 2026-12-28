"""Exhaustive check for n = 4..8 pseudolines (standard library; about 10 seconds).

Every simple projective arrangement of n pseudolines arises from a simple Euclidean arrangement of m = n-1
pseudolines (a commutation class of reduced words of the longest permutation) by adding the line at infinity.
For each class: build the projective arrangement graph, 3-colour it by exact backtracking (colourings re-checked),
and compute a canonical form of the projective arrangement from its local sequences (minimum over the choice of a
pseudoline, a starting crossing on it and a direction).  Checks the class counts (A006245 for commutation classes,
A006248 for projective classes), the number of non-3-colourable projective classes, and that the triangle-saturated
arrangement of 6 pseudolines has the Petersen graph as triangle graph (cubic, 10 vertices, 15 edges, girth 5)."""
import sys, itertools
from common import proj_seqs, graph, three_colouring, triangle_partition

def classes(m):
    out = []; pos = list(range(m)); word = []; total = m * (m - 1) // 2
    def rec():
        if len(word) == total: out.append(tuple(word)); return
        for r in range(1, m):
            if pos[r - 1] < pos[r]:
                ok = True
                for s in reversed(word):        # lexicographically least word of its commutation class
                    if abs(s - r) <= 1: break
                    if s > r: ok = False; break
                if not ok: continue
                word.append(r); pos[r - 1], pos[r] = pos[r], pos[r - 1]; rec()
                pos[r - 1], pos[r] = pos[r], pos[r - 1]; word.pop()
    rec(); return out

def canon(seqs):
    n = len(seqs); best = None
    for l in range(n):
        s = seqs[l]; k = len(s)
        for st in range(k):
            for d in (1, -1):
                order = [s[(st + d * t) % k] for t in range(k)]
                lab = {l: 0}; lab.update({x: t + 1 for t, x in enumerate(order)})
                rows = []
                for x in order:
                    c = [lab[y] for y in seqs[x]]; i0 = c.index(0); c = c[i0:] + c[:i0]
                    if c[1] > c[-1]: c = [c[0]] + c[1:][::-1]
                    rows.append(tuple(c))
                key = tuple(rows)
                if best is None or key < best: best = key
    return best

def girth(adj):
    g = 10 ** 9
    for s in adj:
        dist = {s: 0}; par = {s: None}; q = [s]
        while q:
            v = q.pop(0)
            for w in adj[v]:
                if w not in dist: dist[w] = dist[v] + 1; par[w] = v; q.append(w)
                elif par[v] != w: g = min(g, dist[v] + dist[w] + 1)
    return g

EXPECT = {4: (2, 1, 0), 5: (8, 1, 1), 6: (62, 4, 2), 7: (908, 11, 0), 8: (24698, 135, 0)}
if __name__ == "__main__":
    lines = []
    for n in range(4, 9):
        reps = {}
        W = classes(n - 1)
        for w in W:
            sq = proj_seqs(n - 1, list(w)); reps.setdefault(canon(sq), sq)
        bad = []
        for sq in reps.values():
            N, E = graph(sq)
            if three_colouring(N, E) is None: bad.append(sq)
        assert (len(W), len(reps), len(bad)) == EXPECT[n], (n, len(W), len(reps), len(bad))
        lines.append("n=%d: %d words, %d classes, %d not 3-colourable" % (n, len(W), len(reps), len(bad)))
        if n == 6:
            sat = []
            for sq in bad:
                N, E = graph(sq); tris, rest = triangle_partition(N, E)
                if not rest:
                    tl = sorted(tris); H = {i: set() for i in range(len(tl))}
                    for v in range(N):
                        ts = [i for i, t in enumerate(tl) if v in t]; assert len(ts) == 2
                        H[ts[0]].add(ts[1]); H[ts[1]].add(ts[0])
                    nE = sum(len(x) for x in H.values()) // 2
                    sat.append((len(H), nE, all(len(x) == 3 for x in H.values()), girth(H)))
                else: sat.append(("not saturated", len(tris)))
            assert sorted(map(str, sat)) == sorted(map(str, [(10, 15, True, 5), ("not saturated", 7)])), sat
    for s in lines: print(s)
    print("SMALL OK: commutation classes 2, 8, 62, 908, 24698 and projective classes 1, 1, 4, 11, 135 for n = 4..8; "
          "non-3-colourable classes 0, 1, 2, 0, 0; for n = 6 they are the saturated arrangement (triangle graph cubic on 10 "
          "vertices with girth 5, i.e. the Petersen graph) and one whose graph has 7 3-cycles")
