"""Draw Figure 1 (four trees on nine vertices with exact counts) as TikZ.

Run from anywhere: python3 make_figures.py  (writes the standalone LaTeX file fig1_nine.tex next to this
file; `tectonic fig1_nine.tex` turns it into fig1_nine.pdf).
The tree edges and the counts come from ../../verify/illustrate.py, which asserts the four exact values.
"""
from pathlib import Path
import sys

if not __debug__:
    raise SystemExit("Assertions required. Rerun without -O.")

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent.parent / "verify"))
import illustrate  # noqa: E402

EXACT = {"P₉": 401900468261728001, "E₉": 401767002184174801, "D₉": 401680432970312401,
         "S": 402065063319533201}
NAMES = {"P₉": r"$P_9$, the path", "E₉": r"$E_9$, one fork", "D₉": r"$D_9$, two forks",
         "S": r"$S$, five arms"}


def tikz():
    out = [r"\documentclass[border=2pt]{standalone}", r"\usepackage{tikz}", r"\begin{document}",
           r"\begin{tikzpicture}[x=0.62cm,y=0.62cm,font=\small]"]
    for k, (name, symbol, points, edges) in enumerate(illustrate.panels):
        value, deg = illustrate.evaluate(points, edges)
        assert value == EXACT[symbol], (symbol, value)
        ox, oy = (k % 2) * 9.6, -(k // 2) * 4.6
        mid = (max(y for _, y in points) + min(y for _, y in points)) / 2
        pts = [(ox + 4.4 + x, oy - 1.6 + (y - mid)) for x, y in points]
        out.append(rf"\node[anchor=west] at ({ox:.2f},{oy:.2f}) {{{NAMES[symbol]}}};")
        for i, j in edges:
            out.append(rf"\draw[line width=1.1pt] ({pts[i][0]:.2f},{pts[i][1]:.2f}) -- ({pts[j][0]:.2f},{pts[j][1]:.2f});")
        for j, (x, y) in enumerate(pts):
            if deg[j] >= 3:
                out.append(rf"\draw[fill=white,line width=1.1pt] ({x-0.17:.2f},{y-0.17:.2f}) rectangle ({x+0.17:.2f},{y+0.17:.2f});")
            else:
                out.append(rf"\fill ({x:.2f},{y:.2f}) circle (0.12);")
        out.append(rf"\node[anchor=west] at ({ox:.2f},{oy-3.4:.2f}) {{$Z={format(value, ',').replace(',', '{,}')}$}};")
    out.append(r"\end{tikzpicture}")
    out.append(r"\end{document}")
    return "\n".join(out) + "\n"


if __name__ == "__main__":
    (HERE / "fig1_nine.tex").write_text(tikz())
