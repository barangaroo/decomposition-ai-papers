"""Draw Figure 1 (TikZ, schematic level diagrams, not to scale) for the two constructions.
The levels and thresholds follow the bounds stated in Theorems 3.2 and 4.4; axial level spacings are illustrative.
usage: python3 make_fig1.py   (writes fig1.tex)
"""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")
from pathlib import Path

out = []


def panel(x0, title, sectors, gap_y, gap_label, ymax, ticks):
    """sectors: list of (label, [(y, n_levels)]) ; drawn in a box of height 4 cm (y in [0, ymax])."""
    H = 4.0
    sc = H / ymax
    w = 1.3
    out.append(f"\\node[anchor=south] at ({x0 + w * len(sectors) / 2:.2f},{H + 0.35:.2f}) {{{title}}};")
    out.append(f"\\fill[gray!25] ({x0 - 0.1:.2f},{gap_y * sc:.3f}) rectangle ({x0 + w * len(sectors) - 0.05:.2f},{H:.2f});")
    out.append(f"\\node[anchor=west,font=\\scriptsize] at ({x0 + w * len(sectors) - 0.05:.2f},{gap_y * sc + 0.15:.3f}) {{{gap_label}}};")
    out.append(f"\\draw[->] ({x0 - 0.1:.2f},0) -- ({x0 - 0.1:.2f},{H + 0.2:.2f});")
    for (yv, lab) in ticks:
        out.append(f"\\draw ({x0 - 0.15:.2f},{yv * sc:.3f}) -- ({x0 - 0.05:.2f},{yv * sc:.3f}) node[left=2pt,font=\\scriptsize] {{{lab}}};")
    for i, (lab, levels) in enumerate(sectors):
        xa = x0 + i * w
        out.append(f"\\node[font=\\scriptsize] at ({xa + 0.55:.2f},-0.3) {{{lab}}};")
        for (y, n) in levels:
            for k in range(n):
                # schematic: M chain levels drawn as a small stack around y; order and signs are not claimed
                yy = y * sc + 0.07 * (k - (n - 1) / 2)
                out.append(f"\\draw[very thick] ({xa + 0.1:.2f},{yy:.3f}) -- ({xa + 1.0:.2f},{yy:.3f});")


panel(0.0, "(a) even $N=2M$", [("$m=0$", [(0, 3)]), ("$m=-1$", [(20, 3)])], 25, "$\\ge\\min(\\Sigma_\\perp,25)-\\delta_-$", 27, [(0, "0"), (20, "20")])
panel(6.2, "(b) $N_0=3$", [("$m=0$", [(0, 1)]), ("$m=-1$", [(2, 1)]), ("$m=-2$", [(4, 1)])], 4.35, "$>4$", 5, [(0, "0"), (2, "2"), (4, "4")])
assert len(out) > 20
Path(__file__).with_name("fig1.tex").write_text("\n".join(out) + "\n")
print("fig1.tex written")
