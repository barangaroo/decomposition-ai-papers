"""Draw Figure 1 (TikZ) from fig1_data.json: lower and upper bounds on the size of Kochen-Specker sets.

fig1_data.json is copied from the FIGDATA line of verify/check.py: for 3 <= d <= 40, the bound of
Theorem 1 ("ours", 3d+1), the lower bounds of Bu-Wu-Xu ("bwx") and the rank-one upper bounds from the
table of Waegell-Aravind ("wa", null where that table gives none). This script asserts the formulas
again and writes fig1.tex, to be used inside a tikzpicture with x = 0.36cm, y = 0.052cm.
usage: python3 make_fig1.py
"""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
D = json.loads((HERE / "fig1_data.json").read_text())
ds = D["d"]
for d, o, b in zip(ds, D["ours"], D["bwx"]):
    assert o == 3 * d + 1
    assert b == {3: 25, 4: 18, 5: 19, 6: 21}.get(d, 3 * d // 2 + 11)
    if d >= 7:
        assert o > b
    else:
        assert o < b
X0, Y0 = 3, 0          # data origin
YMAX = 160


def X(d):
    return d - X0


def Y(v):
    return v - Y0


out = []
out.append(f"\\draw[->] (0,0) -- ({X(41)},0);")
out.append(f"\\node at ({X(22)},-11) {{dimension $d$}};")
out.append(f"\\draw[->] (0,0) -- (0,{Y(YMAX)}) node[above right] {{number of rays}};")
for d in range(5, 41, 5):
    out.append(f"\\draw ({X(d)},0) -- ({X(d)},-1.5) node[below] {{{d}}};")
for v in range(20, YMAX + 1, 20):
    out.append(f"\\draw (0,{Y(v)}) -- (-0.25,{Y(v)}) node[left] {{{v}}};")
ours = " -- ".join(f"({X(d)},{Y(v)})" for d, v in zip(ds, D["ours"]))
bwx = " -- ".join(f"({X(d)},{Y(v)})" for d, v in zip(ds, D["bwx"]))
out.append(f"\\draw[thick] {ours};")
out.append(f"\\draw[thick,dashed,blue!70!black] {bwx};")
for d, v in zip(ds, D["ours"]):
    out.append(f"\\fill ({X(d)},{Y(v)}) circle (1.3pt);")
for d, v in zip(ds, D["bwx"]):
    out.append(f"\\draw[blue!70!black] ({X(d)}-0.13,{Y(v)}-1.9) rectangle ({X(d)}+0.13,{Y(v)}+1.9);")
wa = [(d, v) for d, v in zip(ds, D["wa"]) if v is not None and v <= YMAX and d >= 4]
out.append("\\draw[dotted,thick,red!70!black] " + " -- ".join(f"({X(d)},{Y(v)})" for d, v in wa) + ";")
for d, v in wa:
    out.append(f"\\draw[red!70!black] ({X(d)},{Y(v)}+2.4) -- ({X(d)}-0.17,{Y(v)}-1.6) -- ({X(d)}+0.17,{Y(v)}-1.6) -- cycle;")
lx, ly = X(4), Y(150)
out.append(f"\\draw[thick] ({lx},{ly}) -- ({lx+2},{ly}); \\fill ({lx+1},{ly}) circle (1.3pt); \\node[right] at ({lx+2.2},{ly}) {{this paper: $3d+1$}};")
ly2 = Y(138)
out.append(f"\\draw[thick,dashed,blue!70!black] ({lx},{ly2}) -- ({lx+2},{ly2}); \\draw[blue!70!black] ({lx+1}-0.13,{ly2}-1.9) rectangle ({lx+1}+0.13,{ly2}+1.9); \\node[right] at ({lx+2.2},{ly2}) {{lower bounds of Bu--Wu--Xu}};")
ly3 = Y(126)
out.append(f"\\draw[dotted,thick,red!70!black] ({lx},{ly3}) -- ({lx+2},{ly3}); \\draw[red!70!black] ({lx+1},{ly3}+2.4) -- ({lx+1}-0.17,{ly3}-1.6) -- ({lx+1}+0.17,{ly3}-1.6) -- cycle; \\node[right] at ({lx+2.2},{ly3}) {{rank-one sets tabulated by Waegell--Aravind}};")
(HERE / "fig1.tex").write_text("\n".join(out) + "\n")
print(f"fig1.tex: {len(ds)} dimensions, {len(wa)} upper-bound points")
