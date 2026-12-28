"""Shared definitions (standard library only).

A simple projective arrangement of n pseudolines is given here by its local sequences: for each pseudoline l,
the cyclic order in which l meets the other pseudolines.  The projective arrangement graph has the C(n,2)
crossings {l,a} as vertices; two crossings are adjacent when they are cyclically consecutive on some pseudoline.

Wiring diagrams: a word over {1..m-1} in which letter r swaps the wires on tracks r and r+1 (tracks 1..m bottom
to top; wire i starts on track i+1), every pair of wires swapped exactly once, is a simple Euclidean arrangement
of m pseudolines.  Adding the line at infinity (index m), which meets the wires in the order of their tracks at
the left end, gives a simple projective arrangement of n = m+1 pseudolines.
"""
import sys, itertools
if not __debug__:
    sys.exit("Verification requires assertions; do not run with python -O.")


def is_reduced_w0(m, word):
    """True iff the word swaps every pair of the m wires exactly once (a simple arrangement)."""
    pos = list(range(m)); seen = set()
    for r in word:
        if not 1 <= r <= m - 1: return False
        a, b = pos[r - 1], pos[r]; p = (min(a, b), max(a, b))
        if p in seen: return False
        seen.add(p); pos[r - 1], pos[r] = b, a
    return len(seen) == m * (m - 1) // 2


def proj_seqs(m, word):
    """Local sequences of the projective closure (pseudolines 0..m-1 = wires, m = line at infinity)."""
    assert is_reduced_w0(m, word), "not a simple arrangement"
    pos = list(range(m)); seqs = {i: [m] for i in range(m)}
    for r in word:
        a, b = pos[r - 1], pos[r]; seqs[a].append(b); seqs[b].append(a); pos[r - 1], pos[r] = b, a
    seqs[m] = list(range(m))
    return seqs


def graph(seqs):
    """Vertices 0..C(n,2)-1 (pairs in lexicographic order) and the edge set of the projective arrangement graph."""
    n = len(seqs); V = {p: k for k, p in enumerate(itertools.combinations(range(n), 2))}
    E = set()
    for l, s in seqs.items():
        assert sorted(s) == [x for x in range(n) if x != l], "bad local sequence"
        for t in range(len(s)):
            a = (min(l, s[t]), max(l, s[t])); b = (min(l, s[(t + 1) % len(s)]), max(l, s[(t + 1) % len(s)]))
            E.add((min(V[a], V[b]), max(V[a], V[b])))
    return len(V), E


def adjacency(N, E):
    adj = {v: set() for v in range(N)}
    for u, w in E: adj[u].add(w); adj[w].add(u)
    return adj


def triangle_partition(N, E):
    """All 3-cycles (asserted pairwise edge-disjoint) and the edges on no 3-cycle."""
    adj = adjacency(N, E)
    assert all(len(adj[v]) == 4 for v in adj), "graph is not 4-regular"
    tris = {tuple(sorted((u, w, x))) for u, w in E for x in adj[u] & adj[w]}
    tedges = [frozenset(e) for t in tris for e in itertools.combinations(t, 2)]
    assert len(tedges) == len(set(tedges)), "two 3-cycles share an edge"
    covered = set(tedges)
    rest = [e for e in E if frozenset(e) not in covered]
    return tris, rest


def is_single_5_cycle(edges):
    if len(edges) != 5: return False
    deg = {}
    for u, w in edges: deg[u] = deg.get(u, 0) + 1; deg[w] = deg.get(w, 0) + 1
    if sorted(deg.values()) != [2] * 5: return False
    adj = {v: [] for v in deg}
    for u, w in edges: adj[u].append(w); adj[w].append(u)
    seen, st = set(), [next(iter(deg))]
    while st:
        v = st.pop()
        if v not in seen: seen.add(v); st += adj[v]
    return len(seen) == 5


def three_colouring(N, E):
    """A proper 3-colouring (list) found by exact backtracking, re-checked; or None if none exists."""
    adj = adjacency(N, E)
    order, seen = [], set()
    for s in range(N):
        if s in seen: continue
        q = [s]; seen.add(s)
        while q:
            v = q.pop(0); order.append(v)
            for w in sorted(adj[v]):
                if w not in seen: seen.add(w); q.append(w)
    col = [-1] * N
    sys.setrecursionlimit(10000 + 4 * N)
    def bt(i):
        if i == N: return True
        v = order[i]; used = {col[w] for w in adj[v]}
        for c in range(3):
            if c not in used:
                col[v] = c
                if bt(i + 1): return True
        col[v] = -1
        return False
    if not bt(0): return None
    assert all(col[u] != col[w] and 0 <= col[u] <= 2 for u, w in E), "colouring re-check failed"
    return col
