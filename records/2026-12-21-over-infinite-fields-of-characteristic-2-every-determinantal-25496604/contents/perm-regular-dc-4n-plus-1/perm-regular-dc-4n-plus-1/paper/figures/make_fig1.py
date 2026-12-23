"""Draw Figure 1 (TikZ) from fig1_data.json: the cases of the proof of Theorem 1.

fig1_data.json is the FIGDATA line printed by verify/check.py: for n = 5..8, the list of possible
sizes s of the set of leading cells (assuming a regular representation of size 4n) and, for each,
the kind of argument that closes it: "H" (Hessian witnesses only), "C" (cubic-term or kernel lemmas
only), "B" (both, for different arrangements). This script asserts the ranges again and writes fig1.tex.
usage: python3 make_fig1.py
"""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
D = json.loads((HERE / "fig1_data.json").read_text())
style = {"H": "fill=black!50", "C": "fill=black!8", "B": "pattern=north east lines, pattern color=black!55"}
out = []
W = 0.62
for row, n in enumerate((5, 6, 7, 8)):
    data = D[str(n)]
    ss = [s for s, _ in data]
    assert ss == list(range(n * n - 4 * n + 1, n * n - 2 * n + 1)), (n, ss)
    y = -row * 0.9
    out.append(f"\\node[anchor=east] at (-0.15,{y + 0.3:.2f}) {{$n={n}$}};")
    for k, (s, cat) in enumerate(data):
        assert cat in style
        x = k * W
        out.append(f"\\path[{style[cat]}] ({x:.2f},{y:.2f}) rectangle ++({W:.2f},0.6);")
        out.append(f"\\draw ({x:.2f},{y:.2f}) rectangle ++({W:.2f},0.6);")
        txt = f"\\textbf{{\\color{{white}}{s}}}" if cat == "H" else (f"\\colorbox{{white}}{{\\scriptsize {s}}}" if cat == "B" else f"{s}")
        out.append(f"\\node at ({x + W / 2:.2f},{y + 0.3:.2f}) {{{txt}}};")
y = -4 * 0.9 + 0.1
for k, (cat, label) in enumerate((("H", "Hessian witness"), ("C", "cubic term or Hessian kernel"), ("B", "both"))):
    x = [0, 3.0, 7.6][k]
    out.append(f"\\path[{style[cat]}] ({x:.2f},{y:.2f}) rectangle ++(0.5,0.4);")
    out.append(f"\\draw ({x:.2f},{y:.2f}) rectangle ++(0.5,0.4);")
    out.append(f"\\node[anchor=west] at ({x + 0.6:.2f},{y + 0.2:.2f}) {{{label}}};")
(HERE / "fig1.tex").write_text("\n".join(out) + "\n")
print(f"fig1.tex: {sum(len(v) for v in D.values())} boxes")
