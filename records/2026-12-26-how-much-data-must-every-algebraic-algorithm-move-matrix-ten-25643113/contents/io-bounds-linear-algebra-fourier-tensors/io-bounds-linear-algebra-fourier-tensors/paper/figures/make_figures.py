#!/usr/bin/env python3
"""Draw Figure 1 of the paper.

(a) Schematic: the tripod (three rays with a common origin), the placement of the
    three legs of a 3-tensor at distances a_0, a_1, a_2, and the transport bound
    price <= sum_i a_i log2 d_i for a segment tensor compressed to a d_0 x d_1 x d_2 core.
(b) Computed: the memory-independent lower bounds of Theorem 2(1) and the crossover
    memory M_crit of Theorem 2(3) for n = 65536, read from
    verify/matmul_tensor_roofline.json (the file written by matmul_tensor_independent.py).

Usage: python3 make_figures.py [path/to/matmul_tensor_roofline.json]
Writes fig1_tripod_and_parallel_bounds.pdf next to this script.
"""
import json
import math
import sys
from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt  # noqa: E402

HERE = Path(__file__).resolve().parent
DEFAULT = HERE.parent.parent / "verify" / "matmul_tensor_roofline.json"


def panel_a(ax):
    ax.set_aspect("equal")
    ax.axis("off")
    angles = [90, 210, 330]
    arms = [1.0, 0.75, 1.25]           # schematic arm lengths a_0, a_1, a_2
    names = ["leg 0 (input $A$)", "leg 1 (input $B$)", "leg 2 (output $C$)"]
    styles = ["-", "--", "-."]
    ax.plot([0], [0], marker="o", color="black", ms=6)
    ax.annotate("origin", (0, 0), xytext=(0.09, 0.07), fontsize=8)
    for ang, a, nm, ls, i in zip(angles, arms, names, styles, range(3)):
        dx, dy = math.cos(math.radians(ang)), math.sin(math.radians(ang))
        ax.plot([0, 1.6 * dx], [0, 1.6 * dy], color="0.6", lw=1, ls=":")
        ax.annotate("", xy=(a * dx, a * dy), xytext=(0, 0),
                    arrowprops=dict(arrowstyle="-|>", lw=1.6, ls=ls, color="black"))
        ax.plot([a * dx], [a * dy], marker=["s", "^", "D"][i], color="black", ms=6)
        off = {0: (0.08, 0.02), 1: (-0.75, -0.42), 2: (-0.35, -0.42)}[i]
        ax.annotate(nm + f"\nat distance $a_{i}$", (a * dx + off[0], a * dy + off[1]), fontsize=8)
    ax.text(-1.55, -1.45,
            "Transport bound (Lemma 1):\n"
            "price$(\\Delta) \\leq \\sum_i a_i \\log_2 d_i$ for a core of format $d_0\\times d_1\\times d_2$,\n"
            "so $\\phi_a(\\Delta) \\leq d_0^{\\alpha_0} d_1^{\\alpha_1} d_2^{\\alpha_2}$, "
            "$\\alpha_i = a_i/d^*(a)$ (Lemma 2).\n"
            "A segment of an algorithm gives $d_i \\leq M + L$ or $M + S$ (Lemmas 6, 9).",
            fontsize=7.5, va="top")
    ax.set_xlim(-1.6, 1.7)
    ax.set_ylim(-2.15, 1.45)
    ax.set_title("(a) Schematic: tripod placement and transport", fontsize=9)


def panel_b(ax, data):
    rows = sorted(data["table_a_square_3d_parallel"], key=lambda r: r["P"])
    P = [r["P"] for r in rows]
    gen = [r["thm2_gen_Wmax_words"] for r in rows]
    bil = [r["thm2_bil_Wmax_words"] for r in rows]
    mc = [r["M_crit_words"] for r in rows]
    loc = [r["local_1copy_gen_words"] / 2 for r in rows]   # n^2/P
    ax.loglog(P, gen, "o-", color="black", label="general bound, Thm 2(1)")
    ax.loglog(P, bil, "s--", color="0.35", label="bilinear bound, Thm 2(1)")
    ax.loglog(P, mc, "^:", color="0.2", label="$M_{\\mathrm{crit}}$, Thm 2(3)")
    ax.loglog(P, loc, "x-.", color="0.55", label="$n^2/P$ (one copy of the data)")
    ax.set_xlabel("number of processors $P$", fontsize=8)
    ax.set_ylabel("words per processor", fontsize=8)
    ax.tick_params(labelsize=7)
    ax.grid(True, which="major", color="0.85", lw=0.5)
    ax.legend(fontsize=7, loc="lower left")
    ax.set_title("(b) Computed: $n = 65536$, $M = \\infty$, balanced data", fontsize=9)


def main():
    src = Path(sys.argv[1]) if len(sys.argv) > 1 else DEFAULT
    data = json.loads(src.read_text(encoding="utf-8"))
    fig, (a, b) = plt.subplots(1, 2, figsize=(7.2, 3.6), gridspec_kw={"width_ratios": [1.05, 1]})
    panel_a(a)
    panel_b(b, data)
    fig.tight_layout()
    out = HERE / "fig1_tripod_and_parallel_bounds.pdf"
    fig.savefig(out, metadata={"CreationDate": None, "ModDate": None, "Creator": None, "Producer": None})
    print(f"wrote {out.name}")


if __name__ == "__main__":
    main()
