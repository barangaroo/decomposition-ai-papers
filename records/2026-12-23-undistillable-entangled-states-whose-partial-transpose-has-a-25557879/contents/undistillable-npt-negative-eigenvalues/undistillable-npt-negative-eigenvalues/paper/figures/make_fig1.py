"""Draw Figure 1 (TikZ) from exact values: fractions of negative partial-transpose
eigenvalues in local dimension d = 3^n, for n = 1..20.

Series (all exact rationals, rounded to 4 decimals only for drawing):
  general upper bound (d-1)^2/d^2          (Rana 2013, attained by Johnston 2013)
  one-copy-undistillable bound (d-2)^2/d^2 (Proposition 5)
  this construction 1 - (8/9)^n            (Theorem 2)
  NPT Werner states 1/d^2                  (one negative eigenvalue)
"""
from fractions import Fraction as Q
import json

N = 20
XS, YS = 0.55, 5.0          # cm per unit of n, cm per unit of fraction
series = {
    "general": [Q((3 ** n - 1) ** 2, 9 ** n) for n in range(1, N + 1)],
    "onecopy": [Q((3 ** n - 2) ** 2, 9 ** n) for n in range(1, N + 1)],
    "ours": [1 - Q(8, 9) ** n for n in range(1, N + 1)],
    "werner": [Q(1, 9 ** n) for n in range(1, N + 1)],
}
style = {
    "general": ("densely dotted, thick", "\\draw[thick] ({x},{y}) circle (1.6pt);"),
    "onecopy": ("dashed, thick", "\\draw[thick] ({x0},{y0}) rectangle ({x1},{y1});"),
    "ours": ("very thick", "\\fill ({x},{y}) circle (1.8pt);"),
    "werner": ("thin", "\\draw ({x0},{y0}) -- ({x1},{y1}) ({x0},{y1}) -- ({x1},{y0});"),
}
out = []
out.append("\\draw[->] (0,0) -- ({:.2f},0);".format(XS * (N + 1)))
out.append("\\node[below] at ({:.2f},-0.45) {{$n$ (local dimension $d=3^n$)}};".format(XS * 10.5))
out.append("\\draw[->] (0,0) -- (0,{:.2f}) node[above] {{fraction of negative eigenvalues}};".format(YS * 1.08))
for n in (1, 5, 10, 15, 20):
    out.append("\\draw ({x:.2f},0) -- ({x:.2f},-0.1) node[below] {{{n}}};".format(x=XS * n, n=n))
for f in (0, 0.25, 0.5, 0.75, 1):
    out.append("\\draw (0,{y:.2f}) -- (-0.1,{y:.2f}) node[left] {{{f}}};".format(y=YS * f, f=f))
    out.append("\\draw[gray!40] (0,{y:.2f}) -- ({x:.2f},{y:.2f});".format(y=YS * f, x=XS * N))
for key, vals in series.items():
    line, mark = style[key]
    pts = " -- ".join("({:.3f},{:.4f})".format(XS * (i + 1), YS * float(v)) for i, v in enumerate(vals))
    out.append("\\draw[{}] {};".format(line, pts))
    for i, v in enumerate(vals):
        if i % 2 == 0 or i == 0:
            x, y = XS * (i + 1), YS * float(v)
            out.append(mark.format(x="%.3f" % x, y="%.4f" % y, x0="%.3f" % (x - 0.06), x1="%.3f" % (x + 0.06),
                                   y0="%.4f" % (y - 0.06), y1="%.4f" % (y + 0.06)))
# legend
ly = YS * 0.42
items = [("general", "every state: at most $(d-1)^2$ [Rana; Johnston]"),
         ("onecopy", "one-copy undistillable: at most $(d-2)^2$ (Prop.~5)"),
         ("ours", "this paper: $9^n-8^n$ (Thm.~2; undistillable under (H))"),
         ("werner", "NPT Werner states: exactly one")]
for j, (key, text) in enumerate(items):
    y = ly - 0.45 * j
    line, mark = style[key]
    x0, x1 = XS * 7.2, XS * 8.6
    out.append("\\draw[{}] ({:.2f},{:.2f}) -- ({:.2f},{:.2f});".format(line, x0, y, x1, y))
    xm = (x0 + x1) / 2
    out.append(mark.format(x="%.3f" % xm, y="%.3f" % y, x0="%.3f" % (xm - 0.06), x1="%.3f" % (xm + 0.06),
                           y0="%.3f" % (y - 0.06), y1="%.3f" % (y + 0.06)))
    out.append("\\node[right, font=\\scriptsize] at ({:.2f},{:.2f}) {{{}}};".format(x1 + 0.05, y, text))
open("fig1.tex", "w").write("\n".join(out) + "\n")
json.dump({k: [str(v) for v in vals] for k, vals in series.items()}, open("fig1_data.json", "w"), indent=1)
print("fig1.tex written;", {k: "%.4f" % float(v[-1]) for k, v in series.items()}, "at n = 20")
