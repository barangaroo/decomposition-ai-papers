"""Figure 1 (schematic): how a published certificate becomes a kernel-checked Lean theorem.
Module counts are those of the archive's lean/ChiLean/ directory. Run: python3 fig1.py"""
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import FancyBboxPatch

fig, ax = plt.subplots(figsize=(7.2, 3.6))
ax.set_xlim(0, 10); ax.set_ylim(0, 5); ax.axis("off")

def box(x, y, w, h, text, fc):
    ax.add_patch(FancyBboxPatch((x, y), w, h, boxstyle="round,pad=0.05", fc=fc, ec="black", lw=0.8))
    ax.text(x + w / 2, y + h / 2, text, ha="center", va="center", fontsize=7.5)

def arrow(x0, y0, x1, y1, label=""):
    ax.annotate("", xy=(x1, y1), xytext=(x0, y0), arrowprops=dict(arrowstyle="->", lw=0.9))
    if label:
        ax.text((x0 + x1) / 2, (y0 + y1) / 2 + 0.12, label, ha="center", fontsize=6.5, style="italic")

box(0.1, 3.6, 2.2, 1.1, "published certificate\n(data/rN/certificate.json)\nlattice L, sublattice S,\nvertices, separations", "#e8eef7")
box(0.05, 0.3, 2.5, 1.1, "exporter\nexport_kernel_cert.py;\nregen_check.py asserts\nbyte-identical output", "#f2f2f2")
box(3.0, 3.6, 2.6, 1.1, "Lean data files\nℝ⁵: 1   ℝ⁶: 9   ℝ⁷: 65\n(Kernel*Data, VData shards)", "#e8eef7")
box(3.0, 0.3, 2.6, 2.6, "four Boolean checks,\neach proved = true\nby decide +kernel\n\nheader · vertices ·\nhalfspaces · sublattice\n\nℝ⁷ split into 64 vertex,\n48 halfspace and\n24 sublattice modules", "#fff4e0")
box(6.4, 2.1, 3.4, 1.4, "soundness theorem (Mathlib)\nfin_coloring_of_kernel_parts:\nall four checks true ⇒ a colouring\nwith k colours and no unit pair\nof equal colour", "#e9f5e9")
box(6.4, 0.3, 3.4, 1.2, "χ(ℝ⁵) ≤ 124, χ(ℝ⁶) ≤ 320,\nχ(ℝ⁷) ≤ 832\naxioms: propext, Classical.choice,\nQuot.sound", "#e9f5e9")
arrow(1.2, 1.4, 1.2, 3.6, "reads")
arrow(2.3, 0.85, 3.0, 4.0, "writes")
arrow(4.3, 3.6, 4.3, 2.9)
arrow(5.6, 1.6, 6.4, 2.6)
arrow(8.1, 2.1, 8.1, 1.5)
ax.text(5.0, 4.93, "Schematic, not to scale", ha="center", fontsize=6.5, color="0.35")
fig.tight_layout()
fig.savefig("fig1.pdf"); fig.savefig("fig1.png", dpi=200)
