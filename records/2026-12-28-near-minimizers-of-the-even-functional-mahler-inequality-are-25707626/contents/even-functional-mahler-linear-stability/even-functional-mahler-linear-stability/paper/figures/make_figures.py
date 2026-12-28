"""Draw Figures 1 and 2 of the paper (vector PDF). Needs matplotlib; not needed for verification.

Figure 1 draws the lifted bodies of the one-dimensional example of Proposition 8 from their exact
vertices, and evaluates the closed forms of Section 3.7 in floating point.
Figure 2 is a diagram of the proof (no data).
"""
if not __debug__:
    raise SystemExit("Run without -O.")
import math

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import FancyBboxPatch, Polygon

plt.rcParams.update({"font.size": 8.5, "font.family": "serif", "mathtext.fontset": "cm",
                     "pdf.fonttype": 42})

# ---------- Figure 1 ----------
EPS = 0.25  # the example f(x) = (|x| - EPS)_+ in dimension n = 1


def closed(vertices):
    return vertices + vertices[:1]


# B(f) = {(x,s): (|x|-e)_+ + |s| <= 1}: hexagon with vertices (+-(1+e),0), (+-e,+-1).
Bf = [(1 + EPS, 0), (EPS, 1), (-EPS, 1), (-1 - EPS, 0), (-EPS, -1), (EPS, -1)]
# B(h) for h(x) = |x|: the square |x| + |s| <= 1.
Bh = [(1, 0), (0, 1), (-1, 0), (0, -1)]
# B(g) for g(y) = e|y| + indicator of [-1,1]: vertices (+-1,+-(1-e)), (0,+-1).
Bg = [(1, 1 - EPS), (0, 1), (-1, 1 - EPS), (-1, -(1 - EPS)), (0, -1), (1, -(1 - EPS))]
# B(h*) for h* = indicator of [-1,1]: the square [-1,1]^2.
Bhs = [(1, 1), (-1, 1), (-1, -1), (1, -1)]

fig, axes = plt.subplots(1, 3, figsize=(6.6, 2.1), gridspec_kw={"width_ratios": [1, 1, 1.3]})
for ax, body, model, dil, title, xl in (
        (axes[0], Bf, Bh, 1 + EPS, r"(a) $\mathcal{B}(f)$, $\mathcal{B}(h)$", "$x$"),
        (axes[1], Bg, Bhs, 1 + EPS, r"(b) $\mathcal{B}(f^*)$, $\mathcal{B}(h^*)$", "$y$")):
    ax.add_patch(Polygon(body, closed=True, fc="#cfe0f1", ec="black", lw=1.2, hatch="///"))
    ax.add_patch(Polygon(model, closed=True, fill=False, ec="#a8401f", lw=1.2, ls="--"))
    big = [(dil * a, dil * b) for a, b in model] if body is Bf else model
    small = model if body is Bf else [(a / dil, b / dil) for a, b in model]
    ax.add_patch(Polygon(big if body is Bf else small, closed=True, fill=False, ec="#555555", lw=0.8, ls=":"))
    ax.set_aspect("equal")
    ax.set_xlim(-1.5, 1.5)
    ax.set_ylim(-1.5, 1.5)
    ax.set_xticks([-1, 0, 1])
    ax.set_yticks([-1, 0, 1])
    ax.set_xlabel(xl)
    ax.set_ylabel("$s$", labelpad=1)
    ax.set_title(title, fontsize=8.5)
axes[0].annotate(r"$(1+\varepsilon,0)$", xy=(1 + EPS, 0), xytext=(0.3, -1.4), fontsize=8,
                 arrowprops=dict(arrowstyle="->", lw=0.6))
axes[1].annotate(r"$(1,1-\varepsilon)$", xy=(1, 1 - EPS), xytext=(-0.2, 1.2), fontsize=8,
                 arrowprops=dict(arrowstyle="->", lw=0.6))

# (c) closed forms of Section 3.7 for n = 1 as functions of eps.
es = [10 ** (-3 + 3 * i / 400) for i in range(401)]
delta, gaps, dist = [], [], []
for e in es:
    ratio = (1 + e) * (1 - math.exp(-e)) / e          # M / 4^n
    delta.append(1 - math.sqrt(1 / ratio))
    gaps.append((1 - math.exp(-e)) / (1 + e))         # S = Delta(f) + Delta(f*)
    dist.append(2 * math.log(1 + e))                  # both distances for the model h(x) = |x|
ax = axes[2]
ax.loglog(delta, gaps, "k-", lw=1.3, label="gap sum")
ax.loglog(delta, dist, color="#1f5fa8", ls="--", lw=1.3, label="(23), $h=|x|$")
ax.loglog(delta, [4 * d for d in delta], color="#777777", ls=":", lw=1.0, label=r"$4\delta$")
ax.loglog(delta, [math.sqrt(d) for d in delta], color="#a8401f", ls="-.", lw=1.0,
          label=r"$\sqrt{\delta}$")
ax.set_xlabel(r"deficit $\delta$ (log scale)")
ax.set_ylabel("value (log scale)", labelpad=1)
ax.set_title(r"(c) $n=1$", fontsize=8.5)
ax.legend(fontsize=8, loc="upper left", frameon=False, handlelength=2.2, borderaxespad=0.2)
ax.set_ylim(5e-4, 1e3)
fig.tight_layout(w_pad=1.0)
fig.savefig("fig1_lifted_bodies.pdf", bbox_inches="tight")
plt.close(fig)

# ---------- Figure 2: proof map ----------
# Main chain in one column; further uses run along three lanes on the left and enter
# boxes from the side, so no line crosses a box or a label.
H, GAP = 0.6, 0.88                      # box height, row pitch (inches = data units)
XM, WM = 2.35, 2.6                      # main column
XR, WR = 5.8, 1.55                      # right column
rows = ["L2", "L3", "L4", "L5", "L6", "T1", "C7"]
Y = {k: (len(rows) - 1 - i) * GAP for i, k in enumerate(rows)}
main = {
    "L2": "Lemma 2 (§3.2): lifted comparison\n(8), (9), (10)",
    "L3": "Lemma 3 (§3.3): compactness to\na split extremizer",
    "L4": "Lemma 4 (§3.4): aligning the\nepigraph, (12), (13)",
    "L5": "Lemma 5 (§3.5): leading change\nconcave in $\\log t$",
    "L6": "Lemma 6 (§3.6): gamma averaging\ngives $D=O(\\delta)$",
    "T1": "Theorem 1 (§3.7): bound (2)",
    "C7": "Corollary 7 (§3.8): lifted bodies,\nboth directions",
}
side = {  # key: (row it sits on, text, kind)
    "A": ("L2", "Aquila [A]\nLemma 3, Section 2", "cited"),
    "O": ("L3", "OpenAI [O]\nTheorem 1.1", "cited"),
    "K": ("L4", "Kim [K]\nMain theorem", "cited"),
    "P8": ("T1", "Proposition 8 (§3.7)\nexponent 1 optimal", "main"),
}
fig, ax = plt.subplots(figsize=(7.3, 6.0))


def box(x, y, w, txt, kind):
    fc = {"cited": "#ffffff", "paper": "#f2f2f2", "main": "#dce8f5"}[kind]
    ax.add_patch(FancyBboxPatch((x, y), w, H, boxstyle="round,pad=0.02", fc=fc, ec="black",
                                lw=1.3 if kind == "main" else 0.8, ls="--" if kind == "cited" else "-"))
    ax.text(x + w / 2, y + H / 2, txt, ha="center", va="center", fontsize=9)


for k in rows:
    box(XM, Y[k], WM, main[k], "main" if k in ("T1", "C7") else "paper")
for k, (r, txt, kind) in side.items():
    box(XR, Y[r], WR, txt, kind)
ARROW = dict(arrowstyle="->", lw=0.9, color="black")


def arrow(p, q, **kw):
    ax.annotate("", xy=q, xytext=p, arrowprops=dict(ARROW, **kw))


# an arrow from X to Y means that the proof of Y uses X
for a, b in zip(rows, rows[1:]):        # the main chain, straight down
    arrow((XM + WM / 2, Y[a]), (XM + WM / 2, Y[b] + H))
mid = lambda k, d=0.0: Y[k] + H / 2 + d
arrow((XR, mid("L2")), (XM + WM, mid("L2")))                 # A -> L2
arrow((XR, mid("L2", -0.15)), (XM + WM, mid("L3", 0.12)))    # A -> L3 (Section 3.3 follows [A, Section 2])
arrow((XR, mid("L3", 0.15)), (XM + WM, mid("L2", -0.12)))    # O -> L2
arrow((XR, mid("L3")), (XM + WM, mid("L3")))                 # O -> L3
arrow((XR, mid("L4")), (XM + WM, mid("L4")))                 # K -> L4
arrow((XR, mid("T1")), (XM + WM, mid("T1")))                 # P8 -> sharpness sentence of Theorem 1
ax.text((XM + WM + XR) / 2, mid("T1") + 0.07, "sharpness", ha="center", va="bottom", fontsize=8, style="italic")

# lanes on the left: further uses of Lemmas 2, 3 and 4 (thin lines)
lanes = {"L2": (2.05, ["L4", "L5", "L6", "T1"], "-"),
         "L3": (1.65, ["T1", "C7"], "--"),
         "L4": (1.25, ["T1", "C7"], ":")}
offset = {"L2": 0.17, "L3": 0.0, "L4": -0.17}
for src, (x, targets, ls) in lanes.items():
    ys = mid(src, -0.17 if src != "L2" else 0.0)
    ye = min(mid(t, offset[src]) for t in targets)
    style = dict(color="#555555", lw=0.8, ls=ls)
    ax.plot([XM, x], [ys, ys], **style)
    ax.plot([x, x], [ys, ye], **style)
    for t in targets:
        yt = mid(t, offset[src])
        ax.annotate("", xy=(XM, yt), xytext=(x, yt),
                    arrowprops=dict(arrowstyle="->", lw=0.8, color="#555555", ls=ls))
ax.set_xlim(1.0, 7.45)
ax.set_ylim(-0.1, Y["L2"] + H + 0.1)
ax.axis("off")
fig.savefig("fig2_proof_map.pdf", bbox_inches="tight")
plt.close(fig)
print("wrote fig1_lifted_bodies.pdf, fig2_proof_map.pdf")
