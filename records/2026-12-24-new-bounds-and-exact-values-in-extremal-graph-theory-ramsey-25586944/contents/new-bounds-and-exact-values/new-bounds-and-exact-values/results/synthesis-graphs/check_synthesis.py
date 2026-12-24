#!/usr/bin/env python3
"""Standalone checker for research/results/synthesis-graphs/.

Usage (from this directory):
    python3 -I check_synthesis.py

Python 3 standard library only. Written fresh for this package: it does not import or copy the synthesis
branch's verify.py or closure.cpp, or the referee's chk.py.

What it checks
  A. Self-tests of the graph routines (Heawood, Petersen, C8, Tutte-Coxeter, strict graph6 rejection).
  B. Every certificate in certs/: strict graph6 decoding (length, character range, zero padding), the vertex
     count, the edge count, simplicity, and the exact girth by breadth-first search from every vertex.
       <g>_n<n>_e<m>.g6   general graph, n vertices, girth exactly g (g = 6, 7, 8)
       b6_n<n>_e<m>.g6    bipartite with an n+n split, no 4-cycle (girth >= 6), 2n vertices
       b8_n<n>_e<m>.g6    bipartite with an n+n split, girth exactly 8, 2n vertices
  C. records.csv: every row names an existing certificate whose checked edge count and order match the row.
  D. M1, the one-vertex split of PG(2,q). Rebuilds PG(2,q) for q = 5, 7, 8, 9 from its own finite-field
     arithmetic, replaces one point by k+1 points joined to its q+1 lines by an explicit C4-free bipartite graph H,
     and confirms girth 6 and the edge counts 192, 462, 465, 663, 666, 669, 916, 920, 922 (the nine girth-6 rows
     of ../higher-girth that the referee found follow from M1).
  E. M1b, the point-and-line split of PG(2,q). Builds the corollary graph for (q,k) = (5,2), (5,3), (7,2), (7,3),
     (8,2), (8,3), (9,2), (9,3), (9,4), confirms it is C4-free with a balanced (n+n) split, and that it has
     (q+1)(q^2+q+1) + (k+1)^2 edges. The (9,4) case is z(95;2) >= 935.
"""
import sys as _sys_guard
if not __debug__:
    _sys_guard.exit("This checker relies on assert statements; run it without python -O.")
import csv
import itertools
import os
import re
import sys
from collections import deque

HERE = os.path.dirname(os.path.abspath(__file__))


# ---------------------------------------------------------------- graph6 and basic graph routines

def decode_graph6(text):
    s = text.strip()
    if s.startswith(">>graph6<<"):
        s = s[10:]
    if not s:
        raise ValueError("empty graph6 string")
    v = []
    for ch in s:
        c = ord(ch)
        if c < 63 or c > 126:
            raise ValueError("graph6 character out of range: %r" % ch)
        v.append(c - 63)
    if v[0] < 63:
        n, body = v[0], v[1:]
    elif len(v) >= 4 and v[1] < 63:
        n, body = (v[1] << 12) | (v[2] << 6) | v[3], v[4:]
    else:
        raise ValueError("graph6 orders above 258047 are not supported")
    nbits = n * (n - 1) // 2
    if len(body) != (nbits + 5) // 6:
        raise ValueError("graph6 length mismatch: n=%d needs %d bytes, got %d" % (n, (nbits + 5) // 6, len(body)))
    bits = []
    for x in body:
        for sh in range(5, -1, -1):
            bits.append((x >> sh) & 1)
    if any(bits[nbits:]):
        raise ValueError("graph6 padding bits are not zero")
    adj = [set() for _ in range(n)]
    k = 0
    for j in range(1, n):
        for i in range(j):
            if bits[k]:
                adj[i].add(j)
                adj[j].add(i)
            k += 1
    return adj


def encode_graph6(adj):
    n = len(adj)
    assert n < 63
    bits = [1 if i in adj[j] else 0 for j in range(1, n) for i in range(j)]
    bits += [0] * (-len(bits) % 6)
    out = [chr(n + 63)]
    for t in range(0, len(bits), 6):
        x = 0
        for b in bits[t:t + 6]:
            x = (x << 1) | b
        out.append(chr(x + 63))
    return "".join(out)


def read_graph(path):
    lines = [ln for ln in open(path).read().splitlines() if ln.strip()]
    if len(lines) != 1:
        raise ValueError("%s: expected one graph6 line, found %d" % (path, len(lines)))
    return decode_graph6(lines[0])


def from_edges(n, edges):
    adj = [set() for _ in range(n)]
    for u, w in edges:
        if u == w or w in adj[u]:
            raise ValueError("loop or repeated edge %d-%d" % (u, w))
        adj[u].add(w)
        adj[w].add(u)
    return adj


def edge_count(adj):
    s = sum(len(x) for x in adj)
    assert s % 2 == 0
    return s // 2


def girth(adj):
    """Exact girth (0 for a forest): BFS from every root; a non-tree edge u-w closes a cycle of length
    at most d(u)+d(w)+1, and for a root on a shortest cycle the minimum equals the girth."""
    n = len(adj)
    best = None
    for r in range(n):
        dist = [-1] * n
        par = [-1] * n
        dist[r] = 0
        q = deque([r])
        while q:
            u = q.popleft()
            if best is not None and 2 * dist[u] + 1 >= best:
                break
            for w in adj[u]:
                if dist[w] < 0:
                    dist[w] = dist[u] + 1
                    par[w] = u
                    q.append(w)
                elif w != par[u]:
                    c = dist[u] + dist[w] + 1
                    if best is None or c < best:
                        best = c
    return best or 0


def two_colour(adj):
    """Return (colour list, list of (size0, size1) per component), or None if not bipartite."""
    n = len(adj)
    col = [-1] * n
    comps = []
    for s in range(n):
        if col[s] >= 0:
            continue
        col[s] = 0
        cnt = [1, 0]
        st = [s]
        while st:
            u = st.pop()
            for w in adj[u]:
                if col[w] < 0:
                    col[w] = 1 - col[u]
                    cnt[col[w]] += 1
                    st.append(w)
                elif col[w] == col[u]:
                    return None
        comps.append(tuple(cnt))
    return col, comps


def has_balanced_split(comps, half):
    reach = {0}
    for a, b in comps:
        reach = {x + a for x in reach} | {x + b for x in reach}
    return half in reach


# ---------------------------------------------------------------- finite fields and PG(2,q)

FIELDS = {5: (5, 1, None), 7: (7, 1, None), 8: (2, 3, (1, 1, 0)), 9: (3, 2, (1, 0))}
# (p, e, low coefficients c0..c_{e-1} of the monic irreducible x^e + ... ): GF(8) = GF(2)[x]/(x^3+x+1),
# GF(9) = GF(3)[x]/(x^2+1).


def field_tables(q):
    p, e, low = FIELDS[q]

    def digits(a):
        return [(a // p ** i) % p for i in range(e)]

    def num(d):
        return sum(c * p ** i for i, c in enumerate(d))

    def mul(a, b):
        da, db = digits(a), digits(b)
        prod = [0] * (2 * e - 1)
        for i, x in enumerate(da):
            for j, y in enumerate(db):
                prod[i + j] = (prod[i + j] + x * y) % p
        for k in range(2 * e - 2, e - 1, -1):  # reduce with x^e = -(c0 + c1 x + ...)
            c = prod[k]
            if c:
                prod[k] = 0
                for i in range(e):
                    prod[k - e + i] = (prod[k - e + i] - c * low[i]) % p
        return num(prod[:e])

    add = [[num([(x + y) % p for x, y in zip(digits(a), digits(b))]) for b in range(q)] for a in range(q)]
    mult = [[mul(a, b) for b in range(q)] for a in range(q)]
    # field axioms that matter here: every nonzero element has an inverse, no zero divisors
    for a in range(1, q):
        if sum(1 for b in range(1, q) if mult[a][b] == 1) != 1:
            raise AssertionError("GF(%d) table is not a field" % q)
    return add, mult


def projective_plane(q):
    """Return (points, lines, incidence sets) of PG(2,q): inc[l] = set of point indices on line l."""
    add, mult = field_tables(q)
    vecs = []
    for a in range(q):
        for b in range(q):
            vecs.append((1, a, b))
    for b in range(q):
        vecs.append((0, 1, b))
    vecs.append((0, 0, 1))
    inc = []
    for L in vecs:
        on = set()
        for i, P in enumerate(vecs):
            s = 0
            for x, y in zip(L, P):
                s = add[s][mult[x][y]]
            if s == 0:
                on.add(i)
        inc.append(on)
    v = q * q + q + 1
    assert len(vecs) == v and all(len(x) == q + 1 for x in inc)
    return v, inc


def incidence_graph(v_pts, lines_of_points, n_lines):
    """Bipartite graph: points 0..v_pts-1, lines v_pts..v_pts+n_lines-1."""
    edges = []
    for p, ls in enumerate(lines_of_points):
        for l in ls:
            edges.append((p, v_pts + l))
    return from_edges(v_pts + n_lines, edges)


# ---------------------------------------------------------------- M1: one-vertex split

def blocks_for(m, d):
    """An explicit C4-free bipartite graph H between m new points and d old lines, as d blocks
    (block y = the new points on line y). Pair-disjoint blocks <=> H has no 4-cycle."""
    pairs = [frozenset(c) for c in itertools.combinations(range(m), 2)]
    if m == 4:
        bl = pairs + [frozenset([i % m]) for i in range(d - 6)]
    elif m == 5 and d in (8, 9):
        tri = frozenset([0, 1, 2])
        bl = [tri] + [p for p in pairs if not p <= tri] + [frozenset([3])] * (d - 8)
    elif m == 5 and d == 10:
        bl = pairs
    elif m == 6:
        tris = [frozenset(t) for t in ((0, 1, 2), (0, 3, 4), (1, 3, 5))]
        used = {p for t in tris for p in map(frozenset, itertools.combinations(sorted(t), 2))}
        bl = tris + [p for p in pairs if p not in used] + [frozenset([0])] * (d - 9)
    else:
        raise ValueError("no block list for m=%d d=%d" % (m, d))
    assert len(bl) == d
    seen = set()
    for b in bl:
        for pr in itertools.combinations(sorted(b), 2):
            assert pr not in seen, "H has a 4-cycle"
            seen.add(pr)
    assert set().union(*bl) == set(range(m)), "a new point is isolated"
    return bl


def m1_split(q, k):
    v, inc = projective_plane(q)
    z = 0
    through_z = [l for l in range(v) if z in inc[l]]
    d = len(through_z)
    m = k + 1
    bl = blocks_for(m, d)
    # points: old points except z, then m new points
    old = [p for p in range(v) if p != z]
    pid = {p: i for i, p in enumerate(old)}
    npts = len(old) + m
    lines_of = [[] for _ in range(npts)]
    for l in range(v):
        for p in inc[l]:
            if p != z:
                lines_of[pid[p]].append(l)
    for y, l in enumerate(through_z):
        for i in bl[y]:
            lines_of[len(old) + i].append(l)
    adj = incidence_graph(npts, lines_of, v)
    hedges = sum(len(b) for b in bl)
    return adj, hedges - d


# ---------------------------------------------------------------- M1b: point-and-line split

def disjoint_pair_permutation(k1):
    """A permutation sigma of the 2-subsets of {0..k1-1} with sigma(e) disjoint from e (k1 >= 4)."""
    pairs = [frozenset(c) for c in itertools.combinations(range(k1), 2)]
    match = {}  # right pair -> left pair

    def augment(e, seen):
        for f in pairs:
            if f & e or f in seen:
                continue
            seen.add(f)
            if f not in match or augment(match[f], seen):
                match[f] = e
                return True
        return False

    for e in pairs:
        if not augment(e, set()):
            raise AssertionError("no disjoint-pair permutation for k+1=%d" % k1)
    return {e: f for f, e in match.items()}


def m1b_split(q, k):
    """Corollary construction: a = b = f = k+1. Returns (adjacency, number of points per side)."""
    v, inc = projective_plane(q)
    z = 0
    L = next(l for l in range(v) if z not in inc[l])
    lines_z = [l for l in range(v) if z in inc[l]]          # index x = position in this list
    pts_L = []
    for l in lines_z:
        meet = inc[l] & inc[L]
        assert len(meet) == 1
        pts_L.append(next(iter(meet)))                         # point x = line x meets L
    k1 = k + 1
    nx = q + 1
    R = [set() for _ in range(nx)]   # new points put on old line x
    T = [set() for _ in range(nx)]   # new lines put through old point x
    if k == 2:
        assert nx >= 6
        for x, e in enumerate(itertools.combinations(range(3), 2)):
            third = ({0, 1, 2} - set(e)).pop()
            R[x], T[x] = set(e), {third}
            R[x + 3], T[x + 3] = {third}, set(e)
        used = 6
    else:
        pairs = [frozenset(c) for c in itertools.combinations(range(k1), 2)]
        assert nx >= len(pairs)
        sigma = disjoint_pair_permutation(k1)
        for x, e in enumerate(pairs):
            R[x], T[x] = set(e), set(sigma[e])
        used = len(pairs)
    for x in range(used, nx):
        R[x], T[x] = {x % k1}, {(x + 1) % k1}
    # the three conditions of the lemma, checked directly
    for i, j in itertools.combinations(range(k1), 2):
        assert sum(1 for x in range(nx) if {i, j} <= R[x]) <= 1
        assert sum(1 for x in range(nx) if {i, j} <= T[x]) <= 1
    assert all(not (R[x] & T[x]) for x in range(nx))
    # vertices: old points except z, new points; old lines except L, new lines
    old_pts = [p for p in range(v) if p != z]
    old_lns = [l for l in range(v) if l != L]
    P = {p: i for i, p in enumerate(old_pts)}
    Lid = {l: i for i, l in enumerate(old_lns)}
    npts = len(old_pts) + k1
    nln = len(old_lns) + k1
    lines_of = [[] for _ in range(npts)]
    for l in old_lns:
        for p in inc[l]:
            if p != z:
                lines_of[P[p]].append(Lid[l])
    for x in range(nx):
        for i in R[x]:
            lines_of[len(old_pts) + i].append(Lid[lines_z[x]])
        for j in T[x]:
            lines_of[P[pts_L[x]]].append(len(old_lns) + j)
    for i in range(k1):                                         # the matching p_i - l_i
        lines_of[len(old_pts) + i].append(len(old_lns) + i)
    assert npts == nln == q * q + q + 1 + k
    return incidence_graph(npts, lines_of, nln), npts


# ---------------------------------------------------------------- main

def main():
    ok = True
    out = []

    def say(s):
        out.append(s)
        print(s)

    # A. self-tests
    say("== A. self-tests")
    hea = from_edges(14, [(i, 7 + (i + d) % 7) for i in range(7) for d in (0, 1, 3)])
    pet = from_edges(10, [(i, (i + 1) % 5) for i in range(5)] + [(i, i + 5) for i in range(5)]
                     + [(5 + i, 5 + (i + 2) % 5) for i in range(5)])
    c8 = from_edges(8, [(i, (i + 1) % 8) for i in range(8)])
    tests = [
        ("Heawood girth 6, bipartite 7+7", girth(hea) == 6 and has_balanced_split(two_colour(hea)[1], 7)),
        ("Petersen girth 5, not bipartite", girth(pet) == 5 and two_colour(pet) is None),
        ("C8 girth 8, balanced 4+4", girth(c8) == 8 and has_balanced_split(two_colour(c8)[1], 4)),
        ("K_{2,3} girth 4", girth(from_edges(5, [(a, b) for a in (0, 1) for b in (2, 3, 4)])) == 4),
        ("K_{1,3}: no 2+2 split", not has_balanced_split(two_colour(from_edges(4, [(0, 1), (0, 2), (0, 3)]))[1], 2)),
        ("graph6 round trip (Petersen)", decode_graph6(encode_graph6(pet)) == pet),
    ]
    for bad, why in (("Bx", "nonzero padding"), ("C~~", "length"), ("B ", "character range")):
        try:
            decode_graph6(bad)
            tests.append(("reject graph6 with bad " + why, False))
        except ValueError:
            tests.append(("reject graph6 with bad " + why, True))
    for q in (5, 7, 8, 9):
        vq, iq = projective_plane(q)
        g = incidence_graph(vq, [[l for l in range(vq) if p in iq[l]] for p in range(vq)], vq)
        tests.append(("PG(2,%d) incidence graph: %d-regular, girth 6, %d edges" % (q, q + 1, (q + 1) * vq),
                      girth(g) == 6 and {len(x) for x in g} == {q + 1} and edge_count(g) == (q + 1) * vq))
    for name, good in tests:
        ok &= good
        say("%-5s %s" % ("PASS" if good else "FAIL", name))

    # B. certificates
    say("== B. certificates")
    pat = re.compile(r"(b?)([678])_n(\d+)_e(\d+)\.g6$")
    cdir = os.path.join(HERE, "certs")
    files = sorted(os.listdir(cdir), key=lambda f: (pat.match(f).group(1), int(pat.match(f).group(2)),
                                                     int(pat.match(f).group(3))))
    checked = {}
    npass = 0
    for f in files:
        m = pat.match(f)
        if not m:
            ok = False
            say("FAIL  unexpected file %s" % f)
            continue
        bip, g, n, e = m.group(1), int(m.group(2)), int(m.group(3)), int(m.group(4))
        try:
            adj = read_graph(os.path.join(cdir, f))
        except ValueError as err:
            ok = False
            say("FAIL  %s: %s" % (f, err))
            continue
        gi = girth(adj)
        m_ = edge_count(adj)
        if bip:
            tc = two_colour(adj)
            bal = tc is not None and has_balanced_split(tc[1], n)
            gir_ok = gi >= 6 if g == 6 else gi == g
            good = len(adj) == 2 * n and m_ == e and bal and gir_ok
            desc = "vertices=%3d edges=%4d girth=%d split %d+%d=%s" % (len(adj), m_, gi, n, n, bal)
        else:
            good = len(adj) == n and m_ == e and gi == g
            desc = "vertices=%3d edges=%4d girth=%d" % (len(adj), m_, gi)
        checked[f] = (len(adj), m_) if good else None
        ok &= good
        npass += good
        say("%-5s %-18s %s" % ("PASS" if good else "FAIL", f, desc))
    say("== B: %d/%d certificates pass" % (npass, len(files)))

    # C. records.csv
    say("== C. records.csv")
    rows = list(csv.DictReader(open(os.path.join(HERE, "records.csv"))))
    bad = 0
    for r in rows:
        f = os.path.basename(r["cert"])
        want = "%s_n%s_e%s.g6" % (r["table"], r["n"], r["edges"])
        got = checked.get(f)
        if f != want or got is None or got != (int(r["vertices"]), int(r["edges"])):
            bad += 1
            say("FAIL  row %s n=%s edges=%s cert %s" % (r["table"], r["n"], r["edges"], r["cert"]))
    used = {os.path.basename(r["cert"]) for r in rows}
    if used != set(files):
        bad += 1
        say("FAIL  certificates and records.csv rows differ: %s" % sorted(used ^ set(files)))
    cls = {}
    for r in rows:
        cls[r["classification"]] = cls.get(r["classification"], 0) + 1
    ok &= bad == 0
    say("== C: %d rows, %d inconsistencies; classes %s" % (len(rows), bad,
                                                            ", ".join("%s %d" % kv for kv in sorted(cls.items()))))

    # D. M1 one-vertex split
    say("== D. M1: one point of PG(2,q) replaced by k+1 points (no search)")
    hg = {}
    hpath = os.path.join(HERE, "..", "higher-girth", "results.csv")
    if os.path.exists(hpath):
        for r in csv.DictReader(open(hpath)):
            if r["family"] == "ex-girth" and r["girth"] == "6":
                hg[int(r["n"])] = int(r["value"])
    for q, k, target in ((5, 3, 192), (7, 3, 462), (7, 4, 465), (8, 3, 663), (8, 4, 666), (8, 5, 669),
                         (9, 3, 916), (9, 4, 920), (9, 5, 922)):
        adj, gain = m1_split(q, k)
        n = len(adj)
        e = edge_count(adj)
        gi = girth(adj)
        good = e == target and gi == 6 and two_colour(adj) is not None
        ok &= good
        ledger = hg.get(n)
        say("%-5s q=%d k=%d: n=%d edges=%d (PG(2,%d) %d + gain %d) girth=%d; higher-girth row n=%d: %s%s"
            % ("PASS" if good else "FAIL", q, k, n, e, q, (q + 1) * (q * q + q + 1), gain, gi, n,
               ledger, "" if ledger is None else (" (equal)" if ledger == e else " (DIFFERENT)")))

    # E. M1b point-and-line split
    say("== E. M1b: point z and line L (z not on L) both split into k+1 (corollary construction, no search)")
    for q, k in ((5, 2), (5, 3), (7, 2), (7, 3), (8, 2), (8, 3), (9, 2), (9, 3), (9, 4)):
        adj, half = m1b_split(q, k)
        e = edge_count(adj)
        gi = girth(adj)
        tc = two_colour(adj)
        bal = tc is not None and has_balanced_split(tc[1], half)
        target = (q + 1) * (q * q + q + 1) + (k + 1) ** 2
        good = e == target and gi >= 6 and bal
        ok &= good
        say("%-5s q=%d k=%d: z(%d;2) >= %d  (balanced %d+%d=%s, girth %d, as a girth-6 graph on %d vertices)"
            % ("PASS" if good else "FAIL", q, k, half, e, half, half, bal, gi, 2 * half))

    say("OVERALL: %s" % ("ALL PASS" if ok else "SOME CHECKS FAILED"))
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
