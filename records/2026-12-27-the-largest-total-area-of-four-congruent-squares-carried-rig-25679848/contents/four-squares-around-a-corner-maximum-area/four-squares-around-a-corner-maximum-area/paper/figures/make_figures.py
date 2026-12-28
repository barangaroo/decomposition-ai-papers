"""Draw Figures 1 and 2 (vector PDF). Needs matplotlib. Not needed for verification.

Coordinates as in Section 3 of the paper: unit squares, corridor {x <= 0, y >= 0, x >= -W or y <= W}
with W = 4(sqrt2 - 1). Poses are computed from the exact formulas of Section 4 in floating point.
"""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")
from math import cos, sin, pi, sqrt
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.patches import Polygon

plt.rcParams.update({'font.size': 9, 'font.family': 'serif', 'mathtext.fontset': 'cm', 'pdf.fonttype': 42})
W = 4 * (sqrt(2) - 1)
d = W - 1
CENTRES = [(-1.5, d), (-0.5, 0.0), (0.5, 0.0), (1.5, d)]
STYLE = [('#f2b66d', '///'), ('#8fb8de', None), ('#8fb8de', None), ('#f2b66d', '///')]


def pose(theta):
    """Vertices of the four squares rotated by theta and pushed against the outer walls."""
    c, s = cos(theta), sin(theta)
    sq = []
    for x0, y0 in CENTRES:
        vs = [(x0 + a, y0 + b) for a, b in ((.5, -.5), (.5, .5), (-.5, .5), (-.5, -.5))]
        sq.append([(c * x - s * y, s * x + c * y) for x, y in vs])
    X = max(x for p in sq for x, _ in p)
    Y0 = min(y for p in sq for _, y in p)
    return [[(x - X, y - Y0) for x, y in p] for p in sq]


def worst(theta):
    sq = pose(theta)
    best = -1.0
    for p in sq:
        pts = list(p)
        for (x1, y1), (x2, y2) in zip(p, p[1:] + p[:1]):
            g1, g2 = -x1 - y1, -x2 - y2          # deficits are -x and y after the push
            if g1 * g2 < 0:
                t = g1 / (g1 - g2)
                pts.append((x1 + t * (x2 - x1), y1 + t * (y2 - y1)))
        best = max(best, max(min(-x, y) for x, y in pts))
    return best


def corridor(ax, lo=-5.2, hi=5.3):
    ax.fill([lo, 0, 0, -W, -W, lo], [0, 0, hi, hi, W, W], color='#f4f4f4', zorder=0)
    ax.plot([lo, 0, 0], [0, 0, hi], 'k', lw=1.4)
    ax.plot([lo, -W, -W], [W, W, hi], 'k', lw=1.4)


def draw(ax, sq, dx=0.0, dy=0.0):
    for p, (col, hat) in zip(sq, STYLE):
        ax.add_patch(Polygon([(x + dx, y + dy) for x, y in p], closed=True, facecolor=col,
                             edgecolor='black', lw=0.8, hatch=hat))


fig, axes = plt.subplots(1, 3, figsize=(6.9, 3.5))
for ax, theta, (dx, dy), lab in zip(axes, (0, pi / 4, pi / 2), ((-0.9, 0), (0, 0), (0, 0.9)),
                                    ('(a) angle $0$', r'(b) angle $\pi/4$', r'(c) angle $\pi/2$')):
    corridor(ax)
    draw(ax, pose(theta), dx, dy)
    ax.plot([-W], [W], 'ko', ms=3.5)
    ax.set_xlim(-5.2, 0.5)
    ax.set_ylim(-0.5, 5.3)
    ax.set_aspect('equal')
    ax.axis('off')
    ax.text(-2.35, -0.45, lab, ha='center', va='top')
axes[0].annotate('', xy=(0.25, 0), xytext=(0.25, W), arrowprops=dict(arrowstyle='<->', lw=0.7))
axes[0].text(0.32, W / 2, '$W$', va='center')
axes[1].annotate('inner corner', xy=(-W, W), xytext=(-4.9, 3.6), fontsize=8,
                 arrowprops=dict(arrowstyle='->', lw=0.6))
fig.tight_layout()
fig.savefig('fig1_motion.pdf', bbox_inches='tight')

# Figure 2: the smaller deficit along the turn
ths = [i * (pi / 2) / 400 for i in range(401)]
vals = [worst(t) for t in ths]
fig, ax = plt.subplots(figsize=(5.2, 2.5))
ax.plot([t * 180 / pi for t in ths], vals, 'k-', lw=1.2, label='largest smaller deficit of the staircase')
ax.axhline(W, color='0.4', ls='--', lw=0.9, label=r'$W=4(\sqrt{2}-1)\approx %.4f$' % W)
ax.plot([45], [W], 'ko', ms=4)
ax.set_xlabel('rotation angle (degrees)')
ax.set_ylabel('deficit (side lengths)')
ax.set_xlim(0, 90)
ax.set_xticks([0, 15, 30, 45, 60, 75, 90])
ax.legend(loc='upper center', bbox_to_anchor=(0.5, -0.28), ncol=2, frameon=False, fontsize=8)
fig.tight_layout()
fig.savefig('fig2_deficit.pdf', bbox_inches='tight')
print('figures written')
