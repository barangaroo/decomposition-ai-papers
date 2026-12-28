"""Draw Figures 1 and 2 (vector PDF). Needs matplotlib; not needed for verification.

Figure 1 is a diagram of the proof (no data). Figure 2 draws the four closed patches of Table 2
from their exact defining formulas.
"""
if not __debug__:
    raise SystemExit('Run without -O.')
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.patches import FancyBboxPatch
plt.rcParams.update({'font.size': 9, 'font.family': 'serif', 'mathtext.fontset': 'cm', 'pdf.fonttype': 42})

# ---------- Figure 1: proof map ----------
boxes = [
    ('Theorem 1\n$f_q(A,B)\\leq c(q)\\,S(A)\\,\\|B\\|^2$\nall $n\\geq2$, all $q<-1$', 'Section 2'),
    ('Lemma 2: fix $Bu$; quadratic\ninequality (3.3) in $Y$ and $z=Bu$', 'Section 3.1'),
    ('Lemma 3: four test matrices $H$;\ncost bound (3.6); Schur test (3.7)\n$F=\\theta Z^*E_0^{-1}Z-\\eta I_2\\succeq0$', 'Section 3.2'),
    ('Lemma 4: (3.7) follows from the\nsign of one $6\\times6$ determinant,\ninequality (3.9)', 'Section 3.3'),
    ('Computational result 5:\n(3.9) on four patches;\n47,438 terms, 3,680 arrays,\n4,790 nodes', 'Sections 3.4-3.6'),
]
fig, ax = plt.subplots(figsize=(7.4, 2.7))
W, H, gap = 2.7, 1.0, 0.3
xs = [0, W + gap, 2 * (W + gap)]
pos = [(xs[1], 0.0), (xs[0], 1.4), (xs[1], 1.4), (xs[2], 0.0), (xs[2], 1.4)]
for k, ((txt, where), (x, y)) in enumerate(zip(boxes, pos)):
    style = 'round,pad=0.04'
    ax.add_patch(FancyBboxPatch((x, y), W, H, boxstyle=style, fc='#f4f4f4' if k else '#dce8f5',
                                ec='black', lw=1.4 if k == 0 else 0.8, ls='-' if k < 4 else '--'))
    ax.text(x + W / 2, y + H / 2 + 0.08, txt, ha='center', va='center', fontsize=7.2)
    ax.text(x + W / 2, y + 0.07, where, ha='center', va='bottom', fontsize=6.8, style='italic')
arrow = dict(arrowstyle='->', lw=0.9, color='black')
# an arrow from X to Y means that the proof of Y uses X
ax.annotate('', xy=(xs[2] + 0.3, 1.0), xytext=(xs[0] + W - 0.3, 1.4), arrowprops=arrow)   # Lemma 2 -> Lemma 4
ax.annotate('', xy=(xs[2] + 0.8, 1.0), xytext=(xs[1] + W - 0.2, 1.4), arrowprops=arrow)   # Lemma 3 -> Lemma 4
ax.annotate('', xy=(xs[2] + W / 2 + 0.5, 1.0), xytext=(xs[2] + W / 2 + 0.5, 1.4), arrowprops=arrow)  # CR5 -> Lemma 4
ax.annotate('', xy=(xs[1] + W, 0.5), xytext=(xs[2], 0.5), arrowprops=arrow)   # Lemma 4 -> Theorem 1
ax.text(xs[0] + W / 2, 0.55, 'Schematic. An arrow from X to Y\nmeans the proof of Y uses X.\nSolid boxes: proofs on paper.\nDashed box: exact integer\ncomputation, checked by a\nseparate program.',
        ha='center', va='center', fontsize=7)
ax.set_xlim(-0.05, 3 * W + 2 * gap + 0.05)
ax.set_ylim(-0.05, 2.45)
ax.axis('off')
fig.savefig('fig1_proof_map.pdf', bbox_inches='tight')
plt.close(fig)

# ---------- Figure 2: the four patches in the (c, R) rectangle ----------
fig, ax = plt.subplots(figsize=(4.6, 3.1))
N = 400
c = [i / N for i in range(N + 1)]
sq = [x * x for x in c]
ax.fill_between(c, 0, sq, facecolor='#cfe0f1', hatch='...', ec='#4a6f94', lw=0.4)
ax.fill_between(c, sq, c, facecolor='#f6d7a7', hatch='///', ec='#a8721f', lw=0.4)
ax.fill_between(c, c, 1, facecolor='#d9ead3', hatch='\\\\\\', ec='#5b8a4e', lw=0.4)
ax.fill_between(c, 1, 1.5, facecolor='#eeeeee', hatch='xx', ec='#777777', lw=0.4)
ax.plot(c, sq, 'k-', lw=0.8)
ax.plot(c, c, 'k--', lw=0.8)
ax.plot([0, 1], [1, 1], 'k:', lw=0.9)
ax.text(0.78, 0.25, 'A: $0\\leq R\\leq c^2$', fontsize=8, bbox=dict(fc='white', ec='none', pad=1))
ax.annotate('D: $c^2\\leq R\\leq c$', xy=(0.5, 0.37), xytext=(0.47, 0.08), fontsize=8,
            bbox=dict(fc='white', ec='none', pad=1), arrowprops=dict(arrowstyle='->', lw=0.8))
ax.text(0.12, 0.72, 'E: $c\\leq R\\leq 1$', fontsize=8, bbox=dict(fc='white', ec='none', pad=1))
ax.text(0.30, 1.22, 'C: $1\\leq R\\leq 3/2$', fontsize=8, bbox=dict(fc='white', ec='none', pad=1))
ax.set_xlabel('$c=|u^*v|$ (dimensionless)')
ax.set_ylabel('$R=s_2(A)/t$ (dimensionless)')
ax.set_xlim(0, 1)
ax.set_ylim(0, 1.5)
fig.savefig('fig2_patches.pdf', bbox_inches='tight')
plt.close(fig)
print('wrote fig1_proof_map.pdf, fig2_patches.pdf')
