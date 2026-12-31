#!/usr/bin/env python3
"""Figure 1: domination polynomial of the six-vertex star, and of all trees on 14 vertices (exact counts)."""
import sys
import matplotlib
matplotlib.use("pdf")
import matplotlib.pyplot as plt
import networkx as nx
if not __debug__:
    sys.exit("refusing to run with -O: the checks need assertions")

def mul(a, b):
    c = [0]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b): c[i+j] += x*y
    return c
def add(a, b):
    n = max(len(a), len(b)); return [(a[i] if i < len(a) else 0)+(b[i] if i < len(b) else 0) for i in range(n)]
def sub(a, b): return add(a, [-y for y in b])

def dom_poly(T):
    """Rooted DP: S = root selected, D = root not selected but dominated by a child, U = root undominated (children dominated)."""
    root = 0; order = list(nx.dfs_postorder_nodes(T, root)); parent = {t: s for s, t in nx.bfs_edges(T, root)}; st = {}
    for v in order:
        ch = [c for c in T[v] if parent.get(v) != c]
        S = [0, 1]; A = [1]; U = [1]
        for c in ch:
            s, d, u = st[c]
            S = mul(S, add(add(s, d), u)); A = mul(A, add(s, d)); U = mul(U, d)
        st[v] = (S, sub(A, U), U)        # A = children all dominated (some maybe selected); D = A - (no child selected)
    s, d, u = st[root]; return add(s, d)

def brute(T):
    n = T.number_of_nodes(); N = [sum(1 << u for u in list(T[v])+[v]) for v in range(n)]; c = [0]*(n+1)
    for m in range(1 << n):
        if all(N[v] & m for v in range(n)): c[bin(m).count("1")] += 1
    return c

star = nx.star_graph(5)
assert dom_poly(star) == [0, 1, 5, 10, 10, 6, 1] == brute(star)
for T in nx.nonisomorphic_trees(9): assert dom_poly(T) == brute(T)
n = 14; trees = list(nx.nonisomorphic_trees(n)); assert len(trees) == 3159
polys = [dom_poly(T) for T in trees]
for p in polys:
    s = [x for x in p if x > 0]; k = s.index(max(s))
    assert all(s[i] < s[i+1] for i in range(k-1)) and all(s[i] > s[i+1] for i in range(k+1, len(s)-1)) and (k+1 == len(s) or s[k] >= s[k+1])

plt.rcParams.update({"font.size": 9, "font.family": "serif"})
fig, ax = plt.subplots(1, 2, figsize=(7.2, 2.7), gridspec_kw={"width_ratios": [1, 1.6]})
c = dom_poly(star); ax[0].bar(range(len(c)), c, color="0.45", width=0.7)
for j, x in enumerate(c):
    if x: ax[0].text(j, x+0.2, str(x), ha="center", fontsize=8)
ax[0].set_xlabel("size $j$"); ax[0].set_ylabel("$d_j$"); ax[0].set_title("star on 6 vertices", fontsize=9); ax[0].set_ylim(0, 11.5); ax[0].set_xticks(range(7))
for p in polys:
    mx = max(p); ax[1].plot([j/n for j in range(len(p))], [x/mx for x in p], color="0.75", lw=0.3)
path = dom_poly(nx.path_graph(n)); st = dom_poly(nx.star_graph(n-1))
ax[1].plot([j/n for j in range(len(path))], [x/max(path) for x in path], color="k", lw=1.2, label="path")
ax[1].plot([j/n for j in range(len(st))], [x/max(st) for x in st], color="k", lw=1.2, ls="--", label="star")
ax[1].set_xlabel("$j/n$"); ax[1].set_ylabel("$d_j/\\max_i d_i$"); ax[1].set_title(f"all {len(trees):,} trees on {n} vertices", fontsize=9); ax[1].legend(frameon=False, fontsize=8)
fig.tight_layout(); fig.savefig("figure1.pdf", metadata={"CreationDate": None, "ModDate": None})
print("figure 1:", len(trees), "trees, all unimodal")
