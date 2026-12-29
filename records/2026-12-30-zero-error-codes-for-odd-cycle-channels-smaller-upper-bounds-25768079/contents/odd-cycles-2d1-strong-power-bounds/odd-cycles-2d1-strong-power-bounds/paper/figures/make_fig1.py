"""Draw Figure 1 (TikZ, written to fig1.tex).

(a) the 18-word independent set {(x, 2x + c) : c in {0, 4}} of C_9 x C_9 (strong product) on the
    9 x 9 torus, with the 3 x 3 block of words confusable with one of its words;
(b) the bounds on alpha(C_9^n), n = 4, 5, 6, divided by the size of the best known code: Theorem 2 for n = 4
    (read from ../../verify/planar), Theorem 5 for n = 5, 6 (read from ../../verify/c9_lines), Theorem 4 for n = 4,
    the Lovasz floors, the announced 350 and the values stated in the concurrent note (346, 1557).
Run from this directory: python3 make_fig1.py
"""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

import json
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
PLANAR = HERE.parent.parent / "verify" / "planar"
LINES = HERE.parent.parent / "verify" / "c9_lines"


def bound(n):
    c = json.loads((PLANAR / f"c9_power{n}_dual.json").read_text())
    D = c["denominator"]
    return Fraction(D + sum(r[-1] for r in c["fourier"]) + c["line"][0] + c["plane"][0], D)


def lines_bound(n):
    c = json.loads((LINES / f"dual-{n}.json").read_text())
    D = c["denominator"]
    return Fraction(D + sum(r[-1] for r in c["fourier"]) + c["plane"][0], D)


code = {4: 325, 5: 1458, 6: 6561}   # n = 4: the 325-word code of doi:10.5281/zenodo.25592477; n = 5, 6: products
lovasz = {4: 361, 5: 1575, 6: 6870}      # floor(theta(C_9)^n), checked by verify/family/theta_floors_check.py
ours = {n: int(bound(n)) for n in (4, 5, 6)}
assert ours == {4: 352, 5: 1547, 6: 6784}
thm5 = {n: int(lines_bound(n)) for n in (5, 6)}
assert thm5 == {5: 1545, 6: 6773}
CONCURRENT = {4: 346, 5: 1557}   # stated in the concurrent note (Mergen, Theorem 1); not checked by us
STAB4 = 348      # Theorem 4; verify/c9_348/topo.py prints the forced slice sizes (sum 349) of the last colouring
_tc = [37, 40, 38, 39, 39, 38, 40, 37, 41]
assert sum(_tc) == STAB4 + 1

out = []
w = out.append
# ---- panel (a)
s = 0.42
w(r"\begin{scope}[shift={(0,0)}]")
words = {(x, (2 * x + c) % 9) for x in range(9) for c in (0, 4)}
assert len(words) == 18
# words confusable with (4, 8): the 3x3 block around it
cx, cy = 4, 8
for dx in (-1, 0, 1):
    for dy in (-1, 0, 1):
        x, y = (cx + dx) % 9, (cy + dy) % 9
        w(rf"\fill[gray!25] ({x*s:.3f},{y*s:.3f}) rectangle ({(x+1)*s:.3f},{(y+1)*s:.3f});")
for i in range(10):
    w(rf"\draw[gray!60,line width=0.3pt] ({i*s:.3f},0) -- ({i*s:.3f},{9*s:.3f});")
    w(rf"\draw[gray!60,line width=0.3pt] (0,{i*s:.3f}) -- ({9*s:.3f},{i*s:.3f});")
for (x, y) in sorted(words):
    w(rf"\fill[black] ({(x+0.5)*s:.3f},{(y+0.5)*s:.3f}) circle (0.11);")
for i in range(9):
    w(rf"\node[font=\scriptsize] at ({(i+0.5)*s:.3f},-0.25) {{{i}}};")
    w(rf"\node[font=\scriptsize] at (-0.25,{(i+0.5)*s:.3f}) {{{i}}};")
w(rf"\node[font=\small] at ({4.5*s:.3f},-0.75) {{$x_1$}};")
w(rf"\node[font=\small,rotate=90] at (-0.75,{4.5*s:.3f}) {{$x_2$}};")
w(rf"\node[font=\small] at ({4.5*s:.3f},{9*s+0.4:.3f}) {{(a) an independent set of $C_9^{{\boxtimes 2}}$}};")
w(r"\end{scope}")
# ---- panel (b)
x0, x1 = 5.6, 12.6            # ratio 1.00 .. 1.12
lo, hi = 1.0, 1.12


def X(r):
    return x0 + (r - lo) / (hi - lo) * (x1 - x0)


w(r"\begin{scope}")
w(rf"\draw[->] ({x0:.3f},0.3) -- ({x1+0.2:.3f},0.3);")
for t in range(0, 13, 2):
    r = 1 + t / 100
    w(rf"\draw ({X(r):.3f},0.3) -- ({X(r):.3f},0.2) node[below,font=\scriptsize] {{{r:.2f}}};")
w(rf"\node[font=\small] at ({(x0+x1)/2:.3f},-0.45) {{bound / size of the best known code}};")
ys = {4: 3.2, 5: 2.2, 6: 1.2}
for n in (4, 5, 6):
    y = ys[n]
    w(rf"\node[font=\small,anchor=east] at ({x0-0.1:.3f},{y:.3f}) {{$n={n}$}};")
    w(rf"\draw[line width=0.4pt,gray] ({X(1):.3f},{y:.3f}) -- ({X(lovasz[n]/code[n]):.3f},{y:.3f});")
    w(rf"\fill[black] ({X(1):.3f},{y:.3f}) circle (0.07);")
    w(rf"\node[font=\scriptsize,above] at ({X(1):.3f},{y+0.05:.3f}) {{{code[n]}}};")
    best, colour = (ours[n], "black") if n == 4 else (thm5[n], "blue!70!black")
    r = best / code[n]
    w(rf"\draw[line width=1.2pt,{colour}] ({X(r):.3f},{y-0.16:.3f}) -- ({X(r):.3f},{y+0.16:.3f});")
    w(rf"\node[font=\scriptsize,below,text={colour}] at ({X(r):.3f},{y-0.14:.3f}) {{{best}}};")
    if n in CONCURRENT:
        r = CONCURRENT[n] / code[n]
        w(rf"\draw[dashed,line width=0.6pt,gray] ({X(r):.3f},{y-0.16:.3f}) -- ({X(r):.3f},{y+0.16:.3f});")
        w(rf"\node[font=\scriptsize,above,text=gray] at ({X(r):.3f},{y+0.12:.3f}) {{{CONCURRENT[n]}}};")
    r = lovasz[n] / code[n]
    w(rf"\draw[line width=0.6pt] ({X(r)-0.09:.3f},{y-0.09:.3f}) -- ({X(r)+0.09:.3f},{y+0.09:.3f}) ({X(r)-0.09:.3f},{y+0.09:.3f}) -- ({X(r)+0.09:.3f},{y-0.09:.3f});")
    w(rf"\node[font=\scriptsize,above] at ({X(r):.3f},{y+0.08:.3f}) {{{lovasz[n]}}};")
# Theorem 4: 348 for n = 4 (read from the colouring step: the forced slice sizes of T_C sum to 349 = 348 + 1)
r = STAB4 / code[4]
w(rf"\draw[line width=1.2pt,blue!70!black] ({X(r):.3f},{ys[4]-0.16:.3f}) -- ({X(r):.3f},{ys[4]+0.16:.3f});")
w(rf"\node[font=\scriptsize,below,text=blue!70!black] at ({X(r):.3f},{ys[4]-0.14:.3f}) {{{STAB4}}};")
r = 350 / code[4]
w(rf"\draw[densely dotted,line width=0.8pt] ({X(r):.3f},{ys[4]-0.16:.3f}) -- ({X(r):.3f},{ys[4]+0.16:.3f});")
w(rf"\node[font=\scriptsize,above] at ({X(r):.3f},{ys[4]+0.12:.3f}) {{350}};")
w(rf"\node[font=\small] at ({(x0+x1)/2:.3f},{9*s+0.4:.3f}) {{(b) bounds on $\alpha(C_9^{{\boxtimes n}})$}};")
w(r"\end{scope}")
(HERE / "fig1.tex").write_text("\n".join(out) + "\n")
json.dump({"code": code, "lovasz": lovasz, "theorem2": ours, "theorem5": thm5, "unpublished_n4": 350, "theorem4_n4": STAB4,
           "concurrent_note": CONCURRENT},
          open(HERE / "fig1_data.json", "w"), indent=1, sort_keys=True)
print("fig1.tex written:", ours, thm5)
