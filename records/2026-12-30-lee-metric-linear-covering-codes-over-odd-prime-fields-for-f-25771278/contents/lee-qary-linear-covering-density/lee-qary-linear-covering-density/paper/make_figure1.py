#!/usr/bin/env python3
"""Figure 1: asymptotic covering densities against the radius R, from the exact values computed by verify/tables.py.
   python3 make_figure1.py <path to verify/>   writes figure1.pdf in the current folder"""
import json
import os
import subprocess
import sys
import tempfile

import matplotlib
matplotlib.use("pdf")
import matplotlib.pyplot as plt

verify = sys.argv[1]
with tempfile.TemporaryDirectory() as tmp:
    out = os.path.join(tmp, "fig.json")
    subprocess.run([sys.executable, "-B", "tables.py", "--json", out], cwd=verify, check=True, stdout=subprocess.DEVNULL)
    d = json.load(open(out))
matplotlib.rcParams.update({"font.size": 9, "pdf.fonttype": 42, "svg.fonttype": "none"})
R = d["R"]
fig, ax = plt.subplots(figsize=(6.2, 3.6))
ax.plot(R, d["gw_worst_p7"], "v:", color="#7f7f7f", label="Lee, $p=7$: Golomb–Welch\ndirect sums, worst class")
ax.plot(R[:9], d["lee_ds_p29"], "P:", color="#9467bd", label="Lee, $p=29$: direct sums of Golomb–\nWelch codes and difference bases, worst class")
ax.plot(R, d["gw_worst_p5"], "^:", color="#d62728", label="Lee, $p=5$: Golomb–Welch\ndirect sums, worst class")
ax.plot(R, d["gw_residue0"], "s--", color="#ff7f0e", mfc="none", label="Lee, any $p$: Golomb–Welch\ndirect sums, $s\\equiv0$: $R^R/R!$")
ax.plot(R, d["ternary_worst"], "D-.", color="#2ca02c", mfc="none", label="Ternary Hamming: direct sums of\nknown families, worst class")
ax.plot(R, d["ternary_best"], "x-.", color="#2ca02c", label="Ternary Hamming: same, best class")
ax.plot(R, d["this_paper"], "o-", color="#1f77b4", lw=2, label="Theorem 1 (Lee, every odd $p$) and\nTheorem 3 at $q=3$: $2^{R-1}$")
ax.set_yscale("log")
ax.set_xlabel("covering radius $R$")
ax.set_ylabel("asymptotic covering density (log scale)")
ax.set_xticks(R)
ax.grid(True, which="major", alpha=0.3)
ax.legend(fontsize=7, loc="upper left", bbox_to_anchor=(1.02, 1.0), frameon=False)
fig.tight_layout()
fig.savefig("figure1.pdf", bbox_inches="tight", metadata={"CreationDate": None, "ModDate": None})
print("wrote figure1.pdf")
