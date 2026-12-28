"""Shared definitions (standard library only).

Wiring diagrams: a simple Euclidean arrangement of n pseudolines is a word over {1..n-1}; letter r swaps the
wires on tracks r and r+1 (tracks 1..n bottom to top, wires 0..n-1 start on tracks 1..n), and every pair of
wires is swapped exactly once. The arrangement graph has the crossings as vertices, two crossings adjacent
when they are consecutive along a wire; the projective graph adds, for each wire, an edge between its first
and last crossing.
"""
import sys
if not __debug__:
    sys.exit("Verification requires assertions; do not run with python -O.")


def crossings(n, word):
    """Crossings in order as (frozenset of two wires, row) and, for each wire, the indices of its crossings."""
    pos = list(range(n)); seen = set(); cr = []; along = {w: [] for w in range(n)}
    for r in word:
        assert 1 <= r <= n - 1, "letter out of range"
        a, b = pos[r - 1], pos[r]
        p = frozenset((a, b))
        assert p not in seen, "a pair of wires crosses twice"
        seen.add(p); along[a].append(len(cr)); along[b].append(len(cr)); cr.append((p, r))
        pos[r - 1], pos[r] = b, a
    assert len(seen) == n * (n - 1) // 2, "some pair of wires does not cross"
    return cr, along


def graph(n, word, projective=False):
    cr, along = crossings(n, word)
    adj = {v: set() for v in range(len(cr))}
    for L in along.values():
        for a, b in zip(L, L[1:]):
            adj[a].add(b); adj[b].add(a)
        if projective:
            assert n >= 4 and L[-1] not in adj[L[0]], "closing edge would duplicate an edge"
            adj[L[0]].add(L[-1]); adj[L[-1]].add(L[0])
    return cr, adj


def is_odd_colouring(adj, col):
    """Proper, and every vertex of positive degree sees some colour an odd number of times."""
    for v, nb in adj.items():
        for u in nb:
            if col[u] == col[v]:
                return False
        if nb:
            cnt = {}
            for u in nb:
                cnt[col[u]] = cnt.get(col[u], 0) + 1
            if not any(c % 2 for c in cnt.values()):
                return False
    return True


def regular_polygon_word(m):
    """Wiring word of the side lines of a regular m-gon (m odd), and the circle index of the line on each track.
    Line k meets, in its own counter-clockwise direction, k-q, ..., k-1, k+1, ..., k+q (mod m), q=(m-1)/2;
    lines 0..q are traversed clockwise when read from left to right, lines q+1..2q counter-clockwise."""
    assert m % 2 == 1 and m >= 3
    q = (m - 1) // 2
    order = []
    for i in range(q):
        order += [q - i, 2 * q - i]
    order.append(0)
    nxt = []
    for k in range(m):
        ccw = [(k - d) % m for d in range(q, 0, -1)] + [(k + d) % m for d in range(1, q + 1)]
        nxt.append(ccw[::-1] if k <= q else ccw)
    tracks = list(order); ptr = [0] * m; w = []
    while len(w) < m * (m - 1) // 2:
        for r in range(m - 1):
            a, b = tracks[r], tracks[r + 1]
            if ptr[a] < m - 1 and ptr[b] < m - 1 and nxt[a][ptr[a]] == b and nxt[b][ptr[b]] == a:
                w.append(r + 1); tracks[r], tracks[r + 1] = b, a; ptr[a] += 1; ptr[b] += 1
                break
        else:
            raise AssertionError("no adjacent pair is ready: the local orders are inconsistent")
    return w, order


def doubled_word(m):
    """Doubled regular m-gon: wire 2b is L_k^0 and wire 2b+1 is L_k^1 for k = order[b]. Each crossing of two
    bundles becomes a 2x2 block; the twin crossing T(k) is at the far end in the direction of Lemma 4."""
    mw, order = regular_polygon_word(m)
    w = [2 * b + 1 for b in range(m) if b % 2 == 0]
    bo = list(range(m))
    for R in mw:
        off = 2 * (R - 1)
        w += [off + 2, off + 3, off + 1, off + 2]
        bo[R - 1], bo[R] = bo[R], bo[R - 1]
    w += [2 * pos + 1 for pos, b in enumerate(bo) if b % 2 == 1]
    wire = {}
    for b, k in enumerate(order):
        wire[2 * b] = (k, 0); wire[2 * b + 1] = (k, 1)
    return 2 * m, w, wire


def label(m, wire, pair):
    (k1, s1), (k2, s2) = sorted(wire[x] for x in pair)
    if k1 == k2:
        return ('T', k1)
    q = (m - 1) // 2; d = (k2 - k1) % m
    if d <= q:
        return ('X', k1, d, s1, s2)
    return ('X', k2, m - d, s2, s1)


def lemma1_sequences(m):
    """For each line L_k^s, its crossings in the order of Lemma 4."""
    q = (m - 1) // 2; seqs = {}
    for k in range(m):
        for s in (0, 1):
            seq = []
            for d in range(q, 0, -1):
                kk = (k - d) % m
                seq += [('X', kk, d, 0, s), ('X', kk, d, 1, s)]
            for d in range(1, q + 1):
                seq += [('X', k, d, s, 1), ('X', k, d, s, 0)]
            seq.append(('T', k))
            seqs[(k, s)] = seq
    return seqs


def lemma1_graph(m):
    adj = {}
    for seq in lemma1_sequences(m).values():
        for u, v in zip(seq, seq[1:]):
            adj.setdefault(u, set()).add(v); adj.setdefault(v, set()).add(u)
    return adj


def colour(m, v):
    """The colouring of Theorem 1 (m = 6t+3, t >= 1)."""
    q = (m - 1) // 2
    if v[0] == 'T':
        return (2 - v[1]) % 3
    _, k, d, a, b = v
    if a != b:
        return (-k) % 3
    if a == 0:
        return (2 - k) % 3 if d < q else (1 - k) % 3
    return (2 - k) % 3 if d == 1 else (1 - k) % 3


def band(d, q):
    if d == 1: return '1'
    if d == q: return 'q'
    if d == 2: return '2'
    if d == q - 1: return 'q-1'
    return 'mid'
