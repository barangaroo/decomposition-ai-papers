"""Draw Figure 1 (vector PDF). Needs numpy and matplotlib; not needed for verification.

Panel (a): the eigenvector components of one member of the family of Theorem 1, computed
numerically in floating point for drawing. Panel (b): a pentagon, its five ears and the
number of ears containing each point; the pentagon is arbitrary (schematic).
"""
if not __debug__:
    raise SystemExit('Run without -O.')
import numpy as np
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.patches import Polygon, FancyArrowPatch
plt.rcParams.update({'font.size': 9, 'font.family': 'serif', 'mathtext.fontset': 'cm', 'pdf.fonttype': 42})

z = 1 + 2j / np.sqrt(3)
s6 = np.sqrt(6)
w = np.array([1, 2, 2, 1, 0, 0]) / s6          # eta = i/(sqrt3 sqrt6), the four-chord member
L6 = np.zeros((6, 6))
for j in range(6):
    L6[j, j] = 1 + w[j]
    L6[j, (j + 1) % 6] -= 1
    L6[j, (j + 2) % 6] -= w[j]
val, vec = np.linalg.eig(L6)
k = int(np.argmin(abs(val - z)))
assert abs(val[k] - z) < 1e-9
v = vec[:, k]
v = v / v[np.argmax(abs(v))] * 1.0

fig, (ax, bx) = plt.subplots(1, 2, figsize=(6.4, 3.3))


def arrow(ax, p, q, style, lw, color, rad=0.0):
    ax.add_patch(FancyArrowPatch((p.real, p.imag), (q.real, q.imag), arrowstyle='-|>', mutation_scale=9,
                                 linestyle=style, lw=lw, color=color, shrinkA=6, shrinkB=6,
                                 connectionstyle=f'arc3,rad={rad}'))


for j in range(6):
    arrow(ax, v[j], v[(j + 1) % 6], '-', 1.3, 'black')
    if w[j] > 0:
        arrow(ax, v[j], v[(j + 2) % 6], '--', 0.9, '0.35', rad=0.12)
for j in range(6):
    ax.plot(v[j].real, v[j].imag, 'o', ms=5, color='black')
    off = v[j] / abs(v[j]) * 0.2
    ax.annotate(f'$v_{j}$', (v[j].real + off.real, v[j].imag + off.imag), ha='center', va='center', fontsize=8.5)
ax.text(0, -1.38, r'$(w_0,\ldots,w_5)=(1,2,2,1,0,0)/\sqrt{6}$', ha='center', fontsize=8)
ax.plot(0, 0, '+', color='black', ms=7)
ax.set_aspect('equal')
ax.set_xlim(-1.45, 1.45)
ax.set_ylim(-1.5, 1.3)
ax.axis('off')
ax.set_title('(a) a realization: weight 1 (solid), $w_j$ (dashed)', fontsize=8.5)

P = np.array([[0, 1.0], [0.95, 0.31], [0.59, -0.81], [-0.59, -0.81], [-0.95, 0.31]])
for r in range(5):
    tri = P[[(r - 1) % 5, r, (r + 1) % 5]]
    bx.add_patch(Polygon(tri, closed=True, facecolor='0.55', alpha=0.35, edgecolor='none',
                         hatch='///' if r % 2 else '\\\\\\'))
bx.add_patch(Polygon(P, closed=True, fill=False, lw=1.2, edgecolor='black'))
for r in range(5):
    a, b = P[(r - 1) % 5], P[(r + 1) % 5]
    bx.plot([a[0], b[0]], [a[1], b[1]], color='0.3', lw=0.6)
for r in range(5):
    bx.annotate(f'${r}$', P[r] * 1.13, ha='center', va='center')
bx.annotate('0 ears', (0, -0.02), ha='center', va='center', fontsize=7.5,
            bbox=dict(boxstyle='round,pad=0.15', fc='white', ec='none'))
bx.annotate('1 ear', (0, 0.62), ha='center', va='center', fontsize=7.5)
bx.annotate('2 ears', (0.50, 0.50), xytext=(1.05, 0.95), ha='center', fontsize=7.5,
            arrowprops=dict(arrowstyle='-', lw=0.6))
bx.set_aspect('equal')
bx.set_xlim(-1.3, 1.3)
bx.set_ylim(-1.15, 1.3)
bx.axis('off')
bx.set_title('(b) ears of a pentagon (schematic)', fontsize=8.5)
fig.tight_layout()
fig.savefig('fig1_realization_and_ears.pdf')
print('eigenvector components (normalised):', np.round(v, 4))
