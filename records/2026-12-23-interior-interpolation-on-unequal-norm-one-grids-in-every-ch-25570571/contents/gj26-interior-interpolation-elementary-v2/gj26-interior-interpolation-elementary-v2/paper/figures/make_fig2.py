"""Draw Figure 2 (TikZ) from fig2_data.json (values computed by verify/multishift.py).

Panel (a): log10(log10 C) for three directions at p = 2, tau = 2^2..2^10: the constant C_3 of Theorem 19
(squares), the constant of [GJ26, Theorem 12.2] at t = 4 (dots) and the constant C_Pas(3, tau; 2) of
Theorem 2 (triangles).
Panel (b): log10 of the exponent of tau for fixed t = 4..8: 1 + (t-2) p_{t-2} for [GJ26, Section 12.5] (dots)
and e_{t-2} for Theorem 20 (squares).
usage: python3 make_fig2.py   (writes fig2.tex)
"""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

import json
from math import log10
from pathlib import Path

HERE = Path(__file__).resolve().parent
D = json.loads((HERE / "fig2_data.json").read_text())
out = ["% body of the tikzpicture of Figure 2 (the environment is opened in the paper source)"]


def mark(kind, u, w):
    if kind == "dot":
        return rf"\fill ({u:.3f},{w:.3f}) circle (1.8pt);"
    if kind == "square":
        return rf"\draw[fill=white] ({u - 0.07:.3f},{w - 0.07:.3f}) rectangle ({u + 0.07:.3f},{w + 0.07:.3f});"
    return rf"\draw[fill=black!30] ({u:.3f},{w + 0.09:.3f}) -- ({u - 0.08:.3f},{w - 0.06:.3f}) -- ({u + 0.08:.3f},{w - 0.06:.3f}) -- cycle;"


def panel(x0, xs, series, ymin, ymax, yticks, xlabel, ylabel, caption, legend):
    W, H = 4.6, 2.6
    X = lambda x: x0 + W * (x - xs[0]) / (xs[-1] - xs[0])
    Y = lambda v: H * (v - ymin) / (ymax - ymin)
    out.append(rf"\draw[->] ({x0:.3f},0) -- ({x0 + W + 0.3:.3f},0) node[right] {{{xlabel}}};")
    out.append(rf"\draw[->] ({x0:.3f},0) -- ({x0:.3f},{H + 0.3:.3f}) node[above] {{{ylabel}}};")
    for e in yticks:
        out.append(rf"\draw ({x0:.3f},{Y(e):.3f}) -- ({x0 - 0.08:.3f},{Y(e):.3f}) node[left] {{${e}$}};")
    for x in xs:
        out.append(rf"\draw ({X(x):.3f},0) -- ({X(x):.3f},-0.08) node[below] {{${x}$}};")
    for vals, style, kind in series:
        assert len(vals) == len(xs) and all(ymin <= v <= ymax for v in vals), (vals, ymin, ymax)
        out.append(rf"\draw[line width=0.9pt,{style}] " + " -- ".join(f"({X(x):.3f},{Y(v):.3f})" for x, v in zip(xs, vals)) + ";")
        out.extend(mark(kind, X(x), Y(v)) for x, v in zip(xs, vals))
    ly = H + 0.05
    for i, (kind, text) in enumerate(legend):
        out.append(mark(kind, x0 + 0.25, ly - 0.35 * i) + rf" \node[right] at ({x0 + 0.35:.3f},{ly - 0.35 * i:.3f}) {{\scriptsize {text}}};")
    out.append(rf"\node at ({x0 + W / 2:.3f},-0.95) {{{caption}}};")


a = D["a"]
xs = [int(k) for k in a["tau_log2"]]
panel(0.0, xs,
      [([float(v) for v in a["Cgj4"]], "solid", "dot"), ([float(v) for v in a["Csh3"]], "dashed", "square"),
       ([float(v) for v in a["Cpas3"]], "dotted", "triangle")],
      0.0, 3.0, [0, 1, 2, 3], r"$\log_2\tau$", r"$\log_{10}\log_{10}C$", r"(a) three directions, $p=2$",
      [("dot", r"[GJ26, Thm.~12.2], $t=4$"), ("square", r"Theorem~\ref{thm:lin3}"), ("triangle", r"Theorem~\ref{thm:interior}(b)")])
b = D["b"]
ts = [int(t) for t in b["t"]]
panel(6.6, ts, [([log10(v) for v in b["exp_gj"]], "solid", "dot"), ([log10(v) for v in b["exp_sh"]], "dashed", "square")],
      0.0, 4.0, [0, 1, 2, 3, 4], r"$t$", r"$\log_{10}(\text{exponent of }\tau)$", r"(b) fixed $t$, $\tau\to\infty$",
      [("dot", r"[GJ26, \S12.5]"), ("square", r"Theorem~\ref{thm:t4}")])
(HERE / "fig2.tex").write_text("\n".join(out) + "\n")
print("fig2.tex written")
