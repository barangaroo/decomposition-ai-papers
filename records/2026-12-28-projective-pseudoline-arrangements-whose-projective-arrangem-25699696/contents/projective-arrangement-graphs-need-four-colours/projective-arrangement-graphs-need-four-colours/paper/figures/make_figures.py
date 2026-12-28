"""Figure 1: the 26-pseudoline witness in the affine chart Z=1 (25 straight lines; the 26th line is the line at
infinity).  Exact data (integer normals); bounded triangles of the arrangement shaded, the pentagon in red.
The script asserts the counts it draws.  Needs matplotlib; run from paper/figures with ../../verify on the path
(in the archive: paper/figures -> ../../verify)."""
import sys, os, itertools
from fractions import Fraction as F
here = os.path.dirname(os.path.abspath(__file__))
for cand in (os.path.join(here, "..", "..", "verify"), os.path.join(here, "..", "..", "pkgsrc",
             "projective-arrangement-graphs-need-four-colours", "verify")):
    if os.path.isdir(cand): sys.path.insert(0, cand)
from witness26 import NORMALS, seqs_affine
from common import graph, triangle_partition
import matplotlib; matplotlib.use("pdf"); import matplotlib.pyplot as plt

n = len(NORMALS); aff = list(range(n - 1))
s = {i: F(-NORMALS[i][0], NORMALS[i][1]) for i in aff}; d = {i: F(-NORMALS[i][2], NORMALS[i][1]) for i in aff}
def pt(i, j):
    x = (d[j] - d[i]) / (s[i] - s[j]); return (float(x), float(s[i] * x + d[i]))
sq = seqs_affine(NORMALS); N, E = graph(sq); tris, rest = triangle_partition(N, E)
assert len(tris) == 215 and len(rest) == 5
pairs = list(itertools.combinations(range(n), 2))
bounded = [t for t in tris if all(n - 1 not in pairs[v] for v in t)]
rest_v = sorted({v for e in rest for v in e})
pent_lines = sorted({l for v in rest_v for l in pairs[v]})
print("bounded triangles", len(bounded), "pentagon on lines", pent_lines)
assert len(bounded) == 190

fig, axes = plt.subplots(1, 2, figsize=(11, 5.2))
allpts = [pt(*pairs[v]) for v in range(N) if n - 1 not in pairs[v]]
for ax, (xl, yl, title) in zip(axes, [((-1.6, 1.6), (-1.3, 0.9), "(a) central part"), (None, None, "(b) around the pentagon")]):
    if xl is None:
        px = [pt(*pairs[v])[0] for v in rest_v]; py = [pt(*pairs[v])[1] for v in rest_v]
        cx, cy = sum(px) / 5, sum(py) / 5; r = 2.2 * max(max(px) - min(px), max(py) - min(py))
        xl, yl = (cx - r, cx + r), (cy - r, cy + r)
    for t in bounded:
        P = [pt(*pairs[v]) for v in t]
        ax.fill([p[0] for p in P], [p[1] for p in P], color="#9aa7b8", alpha=0.55, lw=0)
    # pentagon: order its vertices along the 5-cycle
    adj = {v: [] for v in rest_v}
    for u, w in rest: adj[u].append(w); adj[w].append(u)
    cyc = [rest_v[0]]
    while len(cyc) < 5: cyc.append([w for w in adj[cyc[-1]] if w not in cyc][0])
    P = [pt(*pairs[v]) for v in cyc]
    ax.fill([p[0] for p in P], [p[1] for p in P], color="#d62728", alpha=0.85, lw=0)
    for i in aff:
        xs = [xl[0] - 1, xl[1] + 1]
        ax.plot(xs, [float(s[i]) * x + float(d[i]) for x in xs], color="black", lw=0.5)
    ax.set_xlim(*xl); ax.set_ylim(*yl); ax.set_title(title, fontsize=10); ax.set_aspect("auto")
    ax.tick_params(labelsize=7)
fig.tight_layout()
fig.savefig(os.path.join(here, "fig1_witness.pdf"))
