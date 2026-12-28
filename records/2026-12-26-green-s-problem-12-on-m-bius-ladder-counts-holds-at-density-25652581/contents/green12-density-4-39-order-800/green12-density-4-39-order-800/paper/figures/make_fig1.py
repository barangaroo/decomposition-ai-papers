#!/usr/bin/env python3
"""Draw Figure 1 (fig1_pairs.pdf) from the exact definitions of the ranges in the paper.

Left: the plane of pairs (N, m) = (|G|, |A|) for N <= 820. Right: the corner 776 <= N <= 804,
76 <= m <= 86, with every integer pair marked by the case of the proof that covers it.
Needs matplotlib (vector PDF output). Nothing is sampled: every marker is an integer pair
classified by integer inequalities.
"""
import sys

if not __debug__:
    sys.exit("Verification requires assertions. Run without -O.")

import matplotlib
matplotlib.use("pdf")
import matplotlib.pyplot as plt  # noqa: E402

matplotlib.rcParams.update({"font.size": 8, "pdf.fonttype": 42, "font.family": "serif",
                            "mathtext.fontset": "cm", "axes.linewidth": 0.6})

NMAX = 800


def case(N, m):
    if m == 0:
        return "empty"
    if 39 * m >= 4 * N:
        return "dense"
    if m ** 5 <= N ** 3:
        return "star"
    return "sparse"


fig, (ax, bx) = plt.subplots(1, 2, figsize=(6.6, 3.45), gridspec_kw={"width_ratios": [1.15, 1]})

# ---- left panel: the whole range
Ns = list(range(1, 821))
ax.plot(Ns, [4 * N / 39 for N in Ns], color="black", lw=1.0, label=r"$m = 4N/39$ (Theorem 1)")
ax.plot(Ns, [2 * N / 19 for N in Ns], color="0.35", lw=0.9, ls="--", label=r"$m = 2N/19$ (earlier cutoff)")
ax.plot(Ns, [N ** 0.6 for N in Ns], color="black", lw=0.9, ls=":", label=r"$m = N^{3/5}$ (star count)")
sp = [(N, m) for N in range(1, NMAX + 1) for m in range(1, N + 1) if case(N, m) == "sparse"]
ax.scatter([p[0] for p in sp], [p[1] for p in sp], s=0.15, color="0.55", marker="s", linewidths=0,
           label="6361 sparse pairs (Theorem 3)", rasterized=False)
ax.axvline(NMAX, color="black", lw=0.6, ls="-.")
ax.text(NMAX - 6, 8, r"$N = 800$", rotation=90, ha="right", va="bottom", fontsize=7)
ax.set_xlim(0, 820)
ax.set_ylim(0, 92)
ax.set_xlabel(r"group order $N = |G|$")
ax.set_ylabel(r"set size $m = |A|$")
ax.legend(loc="upper center", bbox_to_anchor=(0.5, -0.17), ncol=2, fontsize=6.0, frameon=False,
          handlelength=2.2, markerscale=12, columnspacing=0.8)
ax.add_patch(plt.Rectangle((776, 76), 28, 10, fill=False, lw=0.6, color="black"))
ax.set_title("(a) all pairs with $N \\leq 820$", fontsize=8)

# ---- right panel: corner, every integer pair
styles = {
    "sparse": dict(marker="o", s=9, facecolors="none", edgecolors="black", linewidths=0.5),
    "dense_new": dict(marker="^", s=14, color="black", linewidths=0),
    "dense_old": dict(marker="s", s=6, color="0.6", linewidths=0),
    "star": dict(marker=".", s=4, color="0.6"),
    "open": dict(marker="x", s=14, color="black", linewidths=0.8),
}
pts = {k: [] for k in styles}
for N in range(776, 805):
    for m in range(76, 87):
        if N > NMAX:
            if 39 * m < 4 * N and m ** 5 > N ** 3:
                pts["open"].append((N, m))
            elif 39 * m >= 4 * N:
                pts["dense_new" if 19 * m < 2 * N else "dense_old"].append((N, m))
            continue
        c = case(N, m)
        if c == "dense":
            pts["dense_new" if 19 * m < 2 * N else "dense_old"].append((N, m))
        elif c in ("sparse", "star"):
            pts[c].append((N, m))
labels = {
    "sparse": "sparse, three-row test (Thm. 3)",
    "dense_new": r"$4/39 \leq m/N < 2/19$ (Thm. 1 only)",
    "dense_old": r"$m/N \geq 2/19$",
    "star": "star count",
    "open": r"not covered ($N > 800$)",
}
for k, st in styles.items():
    if pts[k]:
        bx.scatter([p[0] for p in pts[k]], [p[1] for p in pts[k]], label=labels[k], **st)
xs = [776, 804]
bx.plot(xs, [4 * N / 39 for N in xs], color="black", lw=0.9)
bx.plot(xs, [2 * N / 19 for N in xs], color="0.35", lw=0.8, ls="--")
bx.axvline(NMAX + 0.5, color="black", lw=0.6, ls="-.")
bx.axvline(788.5, color="0.5", lw=0.5, ls=":")
bx.text(788.3, 76.3, "788", fontsize=6.5, ha="right", color="0.3")
bx.scatter([801], [80], marker="D", s=22, facecolors="none", edgecolors="black", linewidths=0.8)
bx.annotate("(801, 80): the three rows fail", (801, 80), (786.0, 85.6), fontsize=6.3,
            bbox=dict(boxstyle="square,pad=0.15", fc="white", ec="none"),
            arrowprops=dict(arrowstyle="-", lw=0.5))
bx.set_xlim(775.5, 804.5)
bx.set_ylim(75.5, 86.5)
bx.set_xlabel(r"$N$")
bx.set_ylabel(r"$m$")
bx.set_title("(b) the corner $776 \\leq N \\leq 804$", fontsize=8)
bx.legend(loc="upper center", bbox_to_anchor=(0.42, -0.17), ncol=2, fontsize=6.0, frameon=False,
          handletextpad=0.3, columnspacing=0.8)
for a in (ax, bx):
    a.tick_params(labelsize=7, width=0.5, length=2.5)

fig.tight_layout(pad=0.4, w_pad=1.0)
fig.savefig("fig1_pairs.pdf", metadata={"CreationDate": None, "ModDate": None})
n_new = sum(1 for N in range(1, NMAX + 1) for m in range(1, N + 1) if 4 * N <= 39 * m and 19 * m < 2 * N)
print(f"fig1_pairs.pdf written; {len(sp)} sparse pairs drawn; {n_new} pairs with N <= 800 have 4/39 <= m/N < 2/19")
