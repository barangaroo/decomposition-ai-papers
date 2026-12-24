#!/usr/bin/env python3
"""Figure 1 (vector PDF): subgroups of S4^diag x S3 with the values and bounds proved in the paper.

Schematic layout; every value is copied from the statements of the paper. Labels are at least 8 pt
when the figure is printed 6.3 inches wide.
"""

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization (-O).")

from pathlib import Path
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import FancyBboxPatch

OUT = Path(__file__).resolve().parent / "fig1_subgroup_lattice.pdf"

# fill, edge colour and line style per result type (the line style keeps the types apart in greyscale)
STYLE = {
    "C_EXACT": ("#dbeafe", "#1d4ed8", "-"),
    "C_BOUND": ("#e0f2fe", "#0369a1", "--"),
    "F3_EXACT": ("#dcfce7", "#15803d", "-."),
    "F3_BOUND": ("#fef3c7", "#b45309", ":"),
    "CONSTR": ("#f3e8ff", "#7e22ce", (0, (5, 1, 1, 1, 1, 1))),
}


def main():
    plt.rcParams["pdf.fonttype"] = 42
    plt.rcParams["font.family"] = "DejaVu Sans"
    fig, ax = plt.subplots(figsize=(8.0, 6.2))
    ax.set_xlim(0, 11)
    ax.set_ylim(0.9, 9.4)
    ax.axis("off")
    H = 1.05
    nodes = {  # key: (x, y, width, title, result, type)
        "S4xS3": (4.6, 8.4, 3.05, r"$S_4^{\mathrm{diag}}\times S_3$ (144)", r"$=27$ over $\mathbb{C},\mathbb{Q}$ (Cor. 1)", "C_EXACT"),
        "AutL": (9.3, 8.4, 2.9, r"$\mathrm{Aut}(\mathcal{L})\cong S_4$ (24)", r"$=23$ over $\mathbb{F}_3,\mathbb{Z}$ (CR 2)", "F3_EXACT"),
        "A4xS3": (3.3, 6.75, 3.05, r"$A_4^{\mathrm{diag}}\times S_3$ (72)", r"$=27$ (Thm. 2)", "C_EXACT"),
        "D4xS3": (7.9, 6.75, 3.05, r"$D_4^{\mathrm{diag}}\times S_3$ (48)", r"$=27$ (Thm. 3)", "C_EXACT"),
        "S3xC3": (1.45, 5.0, 2.6, r"$S_3^{\mathrm{diag}}\times C_3$ (18)", r"$\geq 23$ over $\mathbb{F}_3$ (CR 4)", "F3_BOUND"),
        "A4xC3": (4.15, 5.0, 2.6, r"$A_4^{\mathrm{diag}}\times C_3$ (36)", r"$\geq 22$ over $\mathbb{C}$ (Rem. 1)", "C_BOUND"),
        "C3xS3": (6.85, 5.0, 2.6, r"$C_3^{\mathrm{diag}}\times S_3$ (18)", r"$\geq 23$ over $\mathbb{F}_3$ (CR 3)", "F3_BOUND"),
        "C4xS3": (9.55, 5.0, 2.6, r"$C_4^{\mathrm{diag}}\times S_3$ (24)", r"$\geq 22$ over $\mathbb{C}$ (Rem. 1)", "C_BOUND"),
        "KxC3": (4.15, 3.3, 3.05, r"$K_4\times C_3$ (12)", r"$\leq 25$ over $\mathbb{Z}[1/2]$ (Prop. 1)", "CONSTR"),
        "C4xC3": (9.55, 3.3, 2.6, r"$C_4^{\mathrm{diag}}\times C_3$ (12)", r"$=23$ over $\mathbb{F}_3$ (CR 1)", "F3_EXACT"),
    }
    edges = [("S4xS3", "A4xS3"), ("S4xS3", "D4xS3"), ("A4xS3", "A4xC3"), ("A4xS3", "C3xS3"),
             ("D4xS3", "C4xS3"), ("C4xS3", "C4xC3"), ("A4xC3", "KxC3")]
    for p, c in edges:
        (px, py), (cx, cy) = nodes[p][:2], nodes[c][:2]
        ax.plot([px, cx], [py - H / 2, cy + H / 2], color="#64748b", lw=1.1, zorder=1)
    # S4 x S3 -> S3^diag x C3, routed around the left of A4^diag x S3
    ax.plot([4.6 - 3.05 / 2, 0.45, 0.45], [8.4, 8.4, 5.0 + H / 2], color="#64748b", lw=1.1, zorder=1)
    for key, (x, y, w, t, l1, kind) in nodes.items():
        fc, ec, ls = STYLE[kind]
        ax.add_patch(FancyBboxPatch((x - w / 2, y - H / 2), w, H, boxstyle="round,pad=0.02,rounding_size=0.08",
                                    facecolor=fc, edgecolor=ec, linewidth=1.8, linestyle=ls, zorder=3))
        ax.text(x, y + 0.2, t, ha="center", va="center", fontsize=11, color="#111827", zorder=4)
        ax.text(x, y - 0.22, l1, ha="center", va="center", fontsize=10.5, color="#1f2937", zorder=4)
    ax.text(9.3, 7.55, "symmetry group of\nLaderman's decomposition", ha="center", va="center", fontsize=10.5, color="#334155")
    leg = [("C_EXACT", r"value over $\mathbb{C}$ and $\mathbb{Q}$"), ("C_BOUND", r"lower bound over $\mathbb{C}$ (Remark 1)"),
           ("F3_EXACT", r"value over $\mathbb{F}_3$"), ("F3_BOUND", r"lower bound over $\mathbb{F}_3$"),
           ("CONSTR", "upper bound, explicit")]
    ly = 2.2
    for i, (kind, lbl) in enumerate(leg):
        fc, ec, ls = STYLE[kind]
        lx = 0.3 if i < 3 else 6.0
        yy = ly - 0.45 * (i if i < 3 else i - 3)
        ax.add_patch(FancyBboxPatch((lx, yy - 0.15), 0.45, 0.3, boxstyle="round,pad=0.01,rounding_size=0.04",
                                    facecolor=fc, edgecolor=ec, lw=1.6, linestyle=ls))
        ax.text(lx + 0.6, yy, lbl, ha="left", va="center", fontsize=10.5, color="#1f2937")
    plt.tight_layout(pad=0.1)
    fig.savefig(OUT, format="pdf", bbox_inches="tight")
    assert OUT.exists() and OUT.stat().st_size > 2000
    print(f"wrote {OUT.name} ({OUT.stat().st_size} bytes)")


if __name__ == "__main__":
    main()
