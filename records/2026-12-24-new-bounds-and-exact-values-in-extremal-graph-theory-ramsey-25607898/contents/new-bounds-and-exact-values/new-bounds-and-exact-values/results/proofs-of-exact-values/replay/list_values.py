#!/usr/bin/env python3
"""The 118 exact values of the paper that do not use the lists of Afzaly and McKay: consistency of values.csv.
usage: list_values.py PROOFS_DIR
Checks (1) the 109 rows of version 2 are unchanged; (2) every witness graph: sides, number of edges, bipartite, girth (own graph6 reader);
(3) every girth-8 value equals the bound of the derivation in version3/girth8, whose steps use only bounds derived for cells with fewer
vertices; (4) the three girth-10 values new in version 3: the records state the bound, and (27,32) follows from (27,31) by deletion;
(5) every file named in a row exists.  It does not check the proofs: that is done by chain_pinned.py, g10_cells.py and g10_version3.py.
Last line: 118 VALUES CONSISTENT"""
import sys
if not __debug__: sys.exit("This checker relies on assert statements; run it without python -O.")
import csv, json, os, re
D = os.path.abspath(sys.argv[1]); C = os.path.join(D, "research", "campaign"); G8 = os.path.join(D, "version3", "girth8", "research", "campaign", "g8-chain")
rows = list(csv.DictReader(open(D + "/values.csv"))); old = list(csv.DictReader(open(C + "/FREEZE_V2.csv")))
key = lambda r: (r["family"], r["m"], r["n"])
new = [r for r in rows if key(r) not in {key(x) for x in old}]
assert [r for r in rows if r not in new] == old and len(old) == 109 and len(new) == 9 and len({key(r) for r in rows}) == 118, "list of version 2 changed"

def graph(f):
    s = open(f).read().split()[0]; x = [ord(c) - 63 for c in s]; N = x[0]; assert 0 < N < 63, f
    bits = [v >> (5 - i) & 1 for v in x[1:] for i in range(6)]; A = [set() for _ in range(N)]; k = 0
    for j in range(N):
        for i in range(j):
            if bits[k]: A[i].add(j); A[j].add(i)
            k += 1
    return A

def check(f, m, n, e, g):
    A = graph(f); assert len(A) == m + n and sum(map(len, A)) == 2 * e, f
    side, parts = {}, []
    for s in range(len(A)):                                             # two-colour each component
        if s in side: continue
        side[s] = 0; Q = [s]
        for u in Q:
            for w in A[u]:
                if w not in side: side[w] = 1 - side[u]; Q.append(w)
                assert side[w] != side[u], (f, "not bipartite")
        parts.append((sum(side[u] == 0 for u in Q), sum(side[u] for u in Q)))
    S = {0}
    for a, b in parts: S = {t + z for t in S for z in (a, b)}
    assert m in S, (f, "no bipartition into parts m and n")
    for u in range(len(A)):                                             # no closed walk without backtracking of length < g through u: distances
        dist, par, Q = {u: 0}, {u: -1}, [u]
        for v in Q:
            if 2 * dist[v] >= g: break
            for w in A[v]:
                if w not in dist: dist[w] = dist[v] + 1; par[w] = v; Q.append(w)
                else: assert par[v] == w or dist[v] + dist[w] + 1 >= g, (f, "girth")

for r in rows:
    if r["family"] in ("girth8", "girth10"):
        check(os.path.join(C, r["witness"]), int(r["m"]), int(r["n"]), int(r["value"]), int(r["family"][5:]))
    if r in new:
        for c in ("witness", "upper_bound_proof", "checker", "second_run_record", "referee_report"):
            assert os.path.exists(os.path.join(C, r[c].split(" ")[0])), (key(r), c, r[c])

T = {(int(r["m"]), int(r["n"])): (int(r["bound"]), [tuple(map(int, x)) for x in re.findall(r"\((\d+);(\d+)\)<=(\d+)", r["uses"])]) for r in csv.DictReader(open(G8 + "/derivation.csv")) if r["mode"] == "strict"}
star = lambda a, b: min(a * b, b + a * a // 4, a + b * b // 4)
for (m, n), (b, uses) in T.items():
    for a, c, v in uses:
        assert a + c < m + n and (a * c == 0 or min(star(a, c), T.get((min(a, c), max(a, c)), (999,))[0]) <= v), ((m, n), (a, c, v))
g8 = [r for r in rows if r["family"] == "girth8"]
assert all(T[int(r["m"]), int(r["n"])][0] == int(r["value"]) for r in g8), "girth-8 value differs from the derivation"

G10 = os.path.join(D, "version3", "girth10", "research", "campaign"); V = {(int(r["m"]), int(r["n"])): int(r["value"]) for r in rows if r["family"] == "girth10"}
assert json.load(open(G10 + "/g10-theory/cells/29_30.json"))["ex"] == V[29, 30] == 83
assert V[27, 31] == 81 and "ex(27,31) <= 81" in open(G10 + "/g10-e/scan/verify2731.py").read()
assert 84 - 84 // 32 > V[27, 31] and V[27, 32] == 83                    # 84 edges: a column of degree <= 2; without it 82 edges on (27,31)
n = [sum(r["family"] == f for r in rows) for f in ("girth8", "girth10")]; one = sum(bool(r["one_line_from"]) for r in rows)
assert n == [61, 55] and len(rows) == 118
print("girth 8: %d values, girth 10: %d, others: 2; %d follow from another value in one step; new in version 3: %d" % (n[0], n[1], one, len(new)))
print("118 VALUES CONSISTENT")
