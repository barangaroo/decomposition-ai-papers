"""Draw Figure 1, the two signed cycles of the attaining order, from the five positions.

Requires matplotlib. Fonts are embedded as TrueType (DejaVu Sans, bundled with matplotlib).
Run from any directory; writes ordering.pdf next to this file.
"""
import math
import os
from pathlib import Path

if not __debug__:
    raise SystemExit("Figure generation requires assertions. Run without -O.")

os.environ.setdefault("SOURCE_DATE_EPOCH", "1798502400")
import matplotlib
matplotlib.use("pdf")
import matplotlib.pyplot as plt

matplotlib.rcParams.update({"pdf.fonttype": 42, "font.family": "DejaVu Sans"})
folder = Path(__file__).resolve().parent
NAVY, RUST, SHADE, GRAY, RULE = "#174865", "#AF4E27", "#113449", "#506273", "#B9C9CF"
W, H = 432, 132  # points, as in the original drawing
SCALE = 0.86  # DejaVu Sans is wider than Helvetica

fig = plt.figure(figsize=(W/72, H/72))
ax = fig.add_axes([0, 0, 1, 1])
ax.set_xlim(0, W)
ax.set_ylim(0, H)
ax.axis("off")

positions = [(80+56*math.sin(2*math.pi*i/5), 62+56*math.cos(2*math.pi*i/5)) for i in range(5)]
order = [0, 1, 3, 4, 2]
assert sorted(order) == list(range(5))


def edge(d, p, q):
    ax.plot([p[0], q[0]], [p[1], q[1]], color=NAVY if d == 1 else RUST,
            lw=1.75 if d == 1 else 1.45, ls="-" if d == 1 else (0, (4/1.45, 2/1.45)),
            solid_capstyle="butt", zorder=1)


def text(x, y, s, size, weight="normal", style="normal", color=SHADE, ha="left"):
    ax.text(x, y, s, fontsize=size*SCALE, fontweight=weight, fontstyle=style, color=color,
            ha=ha, va="baseline", zorder=3)


for d in (1, 2):
    for i in range(5):
        edge(d, positions[i], positions[(i+d) % 5])
for label, (x, y) in zip(order, positions):
    ax.add_patch(plt.Circle((x, y), 10.7, facecolor="white", edgecolor=SHADE, lw=1.25, zorder=2))
    text(x, y-3.7, str(label), 11, weight="bold", ha="center")
ax.plot([168, 168], [14, 118], color=RULE, lw=0.55)
text(188, 104, "Computational positions", 11.8, weight="bold")
text(188, 87, "The numbers are amplitude ranks, largest to smallest.", 9.1, color=GRAY)
for d, y, desc in [(1, 63, "Adjacent positions"), (2, 42, "Two positions apart")]:
    edge(d, (189, y), (216, y))
    text(225, y-3, desc, 9.5)
    text(338, y-3, "sign  \u22121" if d == 1 else "sign  +1", 9.6, weight="bold",
         color=NAVY if d == 1 else RUST)
text(188, 16, "Each vertex has two edges of each sign.", 9.5, style="italic")
fig.savefig(folder/"ordering.pdf", metadata={"Title": "The two signed cycles of the optimal alignment",
                                             "Creator": None, "Producer": None, "CreationDate": None})
print("wrote ordering.pdf")
