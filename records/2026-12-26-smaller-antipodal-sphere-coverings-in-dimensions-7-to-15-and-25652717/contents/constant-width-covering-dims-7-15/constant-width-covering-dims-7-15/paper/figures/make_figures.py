#!/usr/bin/env python3
"""Draw Figure 1 from the certificate file (exact values; no fitting).

Usage: python3 make_figures.py ../../verify/certificates_d7_d15.json
Writes fig1_covering_sizes.pdf in the current folder.
"""
import json
import sys
from fractions import Fraction

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt

# Bondarenko-Prymak-Radchenko, arXiv:2011.06398v3, Theorem 1.
BPR = {7: 112, 8: 240, 9: 470, 10: 692, 11: 2024, 12: 3832, 13: 7074, 14: 11132, 15: 16442}

recs = json.load(open(sys.argv[1]))["records"]
ds = [r["d"] for r in recs]
ours = [int(r["n_points"]) for r in recs]
s0 = [Fraction(int(r["max_norm2"][1]), int(r["max_norm2"][0])) for r in recs]
thr = [Fraction(d - 1, 2 * d) for d in ds]

plt.rcParams.update({"font.size": 9, "pdf.fonttype": 42})
fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(7.0, 2.8))

ax1.semilogy(ds, [BPR[d] for d in ds], "s--", color="0.45", mfc="white", label="Bondarenko–Prymak–Radchenko (2022)")
ax1.semilogy(ds, ours, "o-", color="black", label="this paper")
for d, a, b in zip(ds, ours, [BPR[d] for d in ds]):
    ax1.annotate(str(a), (d, a), textcoords="offset points", xytext=(0, -11), ha="center", fontsize=7)
ax1.set_xlabel("dimension $d$")
ax1.set_ylabel("$|A_d|$ (number of points, log scale)")
ax1.set_xticks(ds)
ax1.set_ylim(50, 40000)
ax1.legend(fontsize=7, loc="upper left", frameon=False)
ax1.set_title("(a) size of the origin-symmetric covering", fontsize=9)

ax2.plot(ds, [float(t) for t in thr], "k:", marker="^", mfc="white", label="required: $(d-1)/(2d)$")
ax2.plot(ds, [float(s) for s in s0], "k-", marker="o", label="certified lower bound on $\\cos^2 r(A_d)$")
ax2.set_xlabel("dimension $d$")
ax2.set_ylabel("$\\cos^2$ of covering radius")
ax2.set_xticks(ds)
ax2.legend(fontsize=7, loc="upper left", frameon=False)
ax2.set_title("(b) certified margin (exact rationals)", fontsize=9)

fig.tight_layout()
fig.savefig("fig1_covering_sizes.pdf")
