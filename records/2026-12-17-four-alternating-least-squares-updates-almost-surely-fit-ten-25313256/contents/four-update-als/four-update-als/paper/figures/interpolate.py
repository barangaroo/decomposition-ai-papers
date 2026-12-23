"""Write the TikZ body for the exact small example on page one.

From paper/figures run python3 interpolate.py. Geometry is rounded to the
resolution of the figure. All data and interpolation checks are rational.
"""
from fractions import Fraction as Q
from math import prod, sqrt
from pathlib import Path
import json

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

here = Path(__file__).resolve().parent
data = json.loads((here / "parameters.json").read_text())
r, unit = int(data["DEMOR"]), int(data["FIGSCALE"])
d = [Q(int(x), unit) for x in data["FIGPOLES"].split(",")]
t = [Q(int(x), unit) for x in data["FIGNODES"].split(",")]
assert len(d) == r == 3 and len(t) == 2*r-1 == 5
assert t == [Q(i, 2*r) for i in range(1, 2*r)]
assert len(set(t+d)) == len(t+d)
assert all(sum(1/(v**2*(v-x)) for v in d) for x in t)


def mat(x):
    z = [prod(v-x for v in d if v != u) for u in d]
    return [[a*b for b in z] for a in z]


def weight(x, y):
    return prod((x-z)/(y-z) for z in t if z != y)


def grid(x, y, values, label):
    yield rf"\begin{{scope}}[shift={{({x},{y})}}]"
    yield r"\fill[paperblue] (-.83,-.83) rectangle (.83,.83);"
    yield r"\draw[gridgray,line width=.3pt,step=.55] (-.825,-.825) rectangle (.825,.825);"
    for v in (-.275, .275):
        yield rf"\draw[gridgray,line width=.3pt] ({v},-.825) -- ({v},.825) (-.825,{v}) -- (.825,{v});"
    norm = max(abs(a) for row in values for a in row)
    for i,row in enumerate(values):
        for j,a in enumerate(row):
            if not a:
                continue
            rad = .218 * sqrt(abs(a)/norm)
            cx, cy = (j-1)*.55, (1-i)*.55
            if a > 0:
                yield rf"\fill[sea] ({cx},{cy}) circle ({rad:.5f});"
            else:
                yield rf"\draw[ink,line width=.64pt] ({cx},{cy}) circle ({rad:.5f});"
    yield rf"\node[font=\small] at (0,-1.18) {{$ {label} $}};"
    yield r"\end{scope}"


def figure():
    for k,val in enumerate(d):
        for i in range(r):
            for j in range(r):
                target = mat(val)[i][j]
                assert bool(target) == (i == j == k)
                assert sum(weight(val,y)*mat(y)[i][j] for y in t) == target
    yield r"\node[anchor=west,lab] at (-.93,1.48) {PAIRED PRODUCTS};"
    yield r"\node[anchor=west,lab] at (9.0,1.48) {DIAGONAL DIRECTIONS};"
    for i,x in enumerate(t):
        yield from grid(1.91*i,0,mat(x),rf"t_{{{i+1}}}")
    for i,x in enumerate(d):
        yield from grid(9.98+1.91*i,0,mat(x),rf"d_{{{i+1}}}")
    yield r"\draw[ink,very thick,->] (8.54,0) -- (9.06,0);"


(here / "interpolate.tex").write_text("\n".join(figure())+"\n")
