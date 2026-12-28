"""Draw Figures 1 to 3 (vector PDF). Needs matplotlib. Panels marked schematic in the captions are not to scale."""
if not __debug__:
    raise SystemExit('Run without -O.')
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.patches import Rectangle
plt.rcParams.update({'font.size': 9, 'font.family': 'serif', 'mathtext.fontset': 'cm', 'pdf.fonttype': 42})
A, B, G = '#8fb8de', '#f2b66d', '#efefef'


def cell(ax, x, y, c=G, h=None, s=1.0, lw=0.7):
    ax.add_patch(Rectangle((x * s, y * s), s, s, facecolor=c, edgecolor='black', lw=lw, hatch=h))


def parse(s):
    rows = s.split('/')
    return {(j, len(rows) - 1 - i) for i, r in enumerate(rows) for j, c in enumerate(r) if c == '#'}


def finish(ax):
    ax.set_aspect('equal')
    ax.autoscale_view()
    ax.axis('off')


def images(P):
    out, d = [], list(P)
    for _ in (0, 1):
        for _ in range(4):
            d = [(y, -x) for x, y in d]
            out.append(d)
        d = [(-x, y) for x, y in d]
    return out


def two_copies(P, F):
    c = {frozenset((x + a - o[0][0], y + b - o[0][1]) for x, y in o) for o in images(P) for a, b in F}
    c = sorted((m for m in c if m <= F), key=sorted)
    return next((u, v) for u in c for v in c if not u & v)


# Figure 1: a real frame, and the general construction
fig, (a, b) = plt.subplots(1, 2, figsize=(6.9, 3.5), gridspec_kw={'width_ratios': [1, 2.1]})
P, F = parse('###/.#.'), parse('.###/###./.###/..#.')
u, v = two_copies(P, F)
for x, y in P:
    cell(a, x + 0.5, y + 6, A)
for c in F:
    cell(a, *c, A if c in u else B if c in v else G, '///' if c in v else None)
a.text(2, 8.35, 'target $P$', ha='center')
a.text(2, 4.35, 'frame $F$, 10 cells', ha='center')
a.text(2, -0.8, '(a)', ha='center')
finish(a)
lw = 1.6
turn = {0: lambda x, y: (x, y), 1: lambda x, y: (-y, x), 2: lambda x, y: (-x, -y)}
for r, T in turn.items():                       # three congruent ordinary arms
    seg = lambda p, q: b.plot(*zip(T(*p), T(*q)), 'k', lw=lw)
    seg((0, 0), (6.6, 0)); seg((5.4, -1.2), (5.4, 1.2))
    for j in (2.2, 3.7):
        seg((j, 0), (j, 1.1))
        (x1, y1), (x2, y2) = T(j - .4, 1.1), T(j + .4, 1.8)
        b.add_patch(Rectangle((min(x1, x2), min(y1, y2)), abs(x2 - x1), abs(y2 - y1), fc=G, ec='k', hatch='...'))
b.plot([0, 0], [0, -1.4], 'k', lw=lw)
b.add_patch(Rectangle((-.45, -2.1), .9, .7, fc=A, ec='k')); b.text(0, -1.78, '$U$', ha='center', va='center')
b.add_patch(Rectangle((-.05, -2.8), .9, .7, fc=B, ec='k', hatch='///')); b.text(.4, -2.48, '$V$', ha='center', va='center', bbox=dict(fc='white', ec='none', pad=.8))
b.plot([0], [0], 'ko', ms=5); b.text(.15, .2, '$o$'); b.plot([5.4], [0], 'ko', ms=5); b.text(5.55, .2, '$z$')
b.text(3.0, 2.1, 'terminal pieces', ha='center'); b.text(3.0, -.6, 'ordinary arm $O$', ha='center')
b.text(1.1, -2.0, 'special arm $S$', ha='left'); b.text(-3.0, .3, 'ordinary arm', ha='center'); b.text(.3, 4.3, 'ordinary arm')
b.text(0, -3.7, '(b)', ha='center')
finish(b)
fig.tight_layout(pad=0.3); fig.savefig('fig1_construction.pdf', metadata={'CreationDate': None}); plt.close(fig)

# Figure 2: the shape of Theorem 2 and the piece R, small illustrative parameters
fig, (a, b) = plt.subplots(1, 2, figsize=(6.9, 2.9), gridspec_kw={'width_ratios': [1, 1.7]})
L, H = 12, 13
for x in range(L):
    for y in range(3):
        cell(a, x, y, A)
for y in range(3, H):
    cell(a, 0, y, A)
a.plot([0, 0, 0, L, L, L], [-.4, -1.2, -.8, -.8, -.4, -1.2], 'k', lw=.8); a.text(L / 2, -2.4, '$L$', ha='center')
a.plot([-.4, -1.2, -.8, -.8, -.4, -1.2], [0, 0, 0, H, H, H], 'k', lw=.8); a.text(-2.1, H / 2, '$H$', va='center')
a.text(1.4, H - 1, '$v$'); a.text(6, -4.6, '(a)', ha='center')
finish(a); a.set_ylim(bottom=-5.2)
q, W, top = 4, L + 2 * 4 - 2, 17
holes = {(11, 0 * 4 + 1), (10, 1 * 4 + 1), (11, 2 * 4 + 2)}
R = {(x, y) for x in range(0, 2 * q, 2) for y in range(top)}
for j in range(3):
    R |= {(x, 4 * j + y) for x in range(W) for y in range(3)}
R -= holes
h, x0 = 11, 9
copy = {(x + h - x0, y) for x in range(L) for y in range(3) if (x, y) != (x0, 1)} | {(h - x0, y) for y in range(3, H)}
assert copy <= R
for c in R:
    cell(b, *c, A if c in copy else G, lw=.5)
for x, y in holes:
    b.plot([x + .5], [y + .5], 'kx', ms=5)
b.text(W + .5, 1.2, 'band 0'); b.text(W + .5, 5.2, 'band 1'); b.text(W + .5, 9.2, 'band 2')
b.text(3.5, top + .4, 'columns $0,2,\\ldots,2q-2$', ha='center'); b.text(W / 2, -2.6, '(b)', ha='center')
finish(b)
fig.tight_layout(pad=0.3); fig.savefig('fig2_area_family.pdf', metadata={'CreationDate': None}); plt.close(fig)

# Figure 3: exact optimal path frames
def path(word):
    x, y, d = 0, 0, 0
    out = [(0, 0), (1, 0)]
    x = 1
    for w in word:
        d ^= int(w)
        x, y = (x + 1, y) if d == 0 else (x, y + 1)
        out.append((x, y))
    return out


fig, (a, b) = plt.subplots(1, 2, figsize=(6.9, 2.5), gridspec_kw={'width_ratios': [1.1, 1]})
col = [(A, None), (B, '///'), ('#b9d8b0', '...')]
fr = [(0, y) for y in range(3, 0, -1)] + [(x, 0) for x in range(9)]
own = [0] * 4 + [1] * 4 + [2] * 4
for c, i in zip([(0, 3), (0, 2), (0, 1), (0, 0)] + [(x, 0) for x in range(1, 9)], own):
    cell(a, *c, *col[i])
assert len(set(fr)) == 12
a.text(4.5, 2.4, '$k=4,\\ t=3$: 12 cells', ha='center'); a.text(4.5, -1.3, '(a)', ha='center'); finish(a)
X = '010'
pts = path(X + '1' + X + X)
assert len(pts) == 12
for i, c in enumerate(pts):
    cell(b, *c, *(col[0] if i < 5 else col[1] if i >= 7 else (G, None)))
b.text(-1.2, 4.6, '$X=010,\\ b=1$: 12 cells', ha='left'); b.text(3.5, -1.3, '(b)', ha='center'); finish(b)
fig.tight_layout(pad=0.3); fig.savefig('fig3_paths.pdf', metadata={'CreationDate': None}); plt.close(fig)
