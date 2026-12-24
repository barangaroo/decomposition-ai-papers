"""Draw Figure 1 (TikZ) from the certificate rows and the published thresholds."""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")
from pathlib import Path
import json

here = Path(__file__).resolve().parent
found = sorted(here.parent.parent.glob("**/verify/chambers/pilot.json"))
assert found, "certificate verify/chambers/pilot.json not found"
rows = json.loads(found[0].read_text())
assert len(rows) == 107 and sum(r[7] for r in rows) == 26
out = []
# Left panel: squared circumradius axis from 0.30 to 0.40, 6 cm wide, row labels on the left.
X = lambda r: 2.3 + (max(r, 0.30) - 0.30) * 60
out.append(r"\draw[->] (2.3,0) -- (8.55,0) node[right] {$r$};")
for t in (0.30, 0.32, 0.34, 0.36, 0.38, 0.40):
    out.append(rf"\draw ({X(t):.3f},0.08) -- ({X(t):.3f},-0.08) node[below] {{{t:.2f}}};")
rowsY = {"xiang": 1.8, "older": 1.2, "thm": 0.6}
labels = {"xiang": r"Xiang [6]", "older": r"[5] and Peng--Wu [7]", "thm": r"Theorem 1"}
for k, y in rowsY.items():
    out.append(rf"\node[anchor=east] at (2.2,{y}) {{{labels[k]}}};")
bars = [(0.25, 0.30922, "xiang", "black!45"), (0.36635, 0.40, "xiang", "black!45"),
        (0.25, 0.3092, "older", "black!22"), (0.373, 0.40, "older", "black!22"),
        (0.3655, 0.3665, "thm", "black")]
for a, b, k, col in bars:
    y = rowsY[k]
    out.append(rf"\fill[{col}] ({X(a):.3f},{y-0.15:.2f}) rectangle ({X(b):.3f},{y+0.15:.2f});")
out.append(rf"\node[anchor=east,font=\tiny] at ({X(0.3655)-0.05:.3f},0.6) {{$[0.3655,\,0.3665]$}};")
out.append(rf"\node[font=\tiny] at ({X(0.338):.3f},1.8) {{open}};")
out.append(rf"\draw[dashed] ({X(0.375):.3f},-0.05) -- ({X(0.375):.3f},2.15) node[above] {{$3/8$}};")
# Right panel: the certificate rows in the (h, r) plane.
H = lambda h: 9.9 + h / 0.152 * 5.2
R = lambda r: 0.1 + (r - 0.3655) / 0.001 * 2.1
out.append(rf"\fill[black!8] ({H(0):.3f},{R(0.3655):.3f}) rectangle ({H(0.037):.3f},{R(0.3665):.3f});")
for r in rows:
    l, u, a, b = (v / 1e8 for v in r[:4])
    col = "black!60" if r[7] == 1 else "black!20"
    out.append(rf"\fill[{col}] ({H(a):.4f},{R(l):.4f}) rectangle ({H(b):.4f},{R(u):.4f});")
out.append(rf"\draw ({H(0):.3f},{R(0.3655):.3f}) rectangle ({H(0.152):.3f},{R(0.3665):.3f});")
for t in (0.0, 0.05, 0.10, 0.15):
    out.append(rf"\draw ({H(t):.3f},{R(0.3655):.3f}) -- ({H(t):.3f},{R(0.3655)-0.08:.3f}) node[below] {{{t:.2f}}};")
out.append(rf"\node at ({H(0.076):.3f},-0.55) {{height $h$ of the four retained contacts}};")
for t in (0.3655, 0.3665):
    out.append(rf"\node[left] at ({H(0):.3f},{R(t):.3f}) {{{t}}};")
out.append(rf"\node at ({H(0)-0.55:.3f},{R(0.3660):.3f}) {{$r$}};")
out.append(rf"\node[align=center,font=\tiny] at ({H(0.0185):.3f},{R(0.3660):.3f}) {{four\\anchors}};")
out.append(rf"\node[font=\tiny] at ({H(0.054):.3f},{R(0.3665)+0.18:.3f}) {{tilted}};")
out.append(rf"\node[font=\tiny] at ({H(0.112):.3f},{R(0.3660):.3f}) {{direct}};")
(here / "fig1.tex").write_text("\n".join(out) + "\n")
print("fig1.tex:", len(out), "lines;", len(rows), "rows,", sum(r[7] for r in rows), "tilted")
