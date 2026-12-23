"""Draw Figure 1 (TikZ) from fig1_data.json (values copied from the verifier log).

Writes fig1.tex. The curve 2V^{(d)}(s) is evaluated in floating point for drawing only.
usage: python3 make_fig1.py
"""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

import json
from math import gamma, log10, pi, sqrt
from pathlib import Path

HERE = Path(__file__).resolve().parent
D = json.loads((HERE / "fig1_data.json").read_text())

W, H = 4.9, 4.0          # panel size in cm
YLO, YHI = -9.0, -4.0    # log10 range of the vertical axis


def twoV(d, s):
    area = 2 * pi ** (d / 2) / gamma(d / 2)
    c = 2 * d ** (d / 2) / (gamma(d) * 2 ** ((d - 1) / 2) * area)
    q = (1 - s) * (1 - 2 * s) ** (d - 2) * (2 * (d - 1) * s - (d - 2))
    return c * sqrt(max(q, 0.0))


def panel(d, x0, s_a, p_bound):
    s_star, s_max = (d - 2) / (2 * (d - 1)), (d - 1) / (2 * d)
    X = lambda s: x0 + W * (s - s_star) / (s_max - s_star)
    Y = lambda v: H * (min(max(log10(v), YLO), YHI) - YLO) / (YHI - YLO)
    out = []
    # condition (a): P = 0 for s <= s_a
    out.append(f"\\draw[dotted] ({X(s_a):.3f},0) -- ({X(s_a):.3f},{H:.3f});")
    out.append(f"\\node[font=\\scriptsize,anchor=west] at ({X(s_a) + 0.05:.3f},{0.9 * H:.3f}) {{$P_L(s)=0$ for $s\\le s_a$}};")
    # axes
    out.append(f"\\draw[->] ({x0:.3f},0) -- ({x0 + W + 0.3:.3f},0) node[right,font=\\scriptsize] {{$s$}};")
    out.append(f"\\draw[->] ({x0:.3f},0) -- ({x0:.3f},{H + 0.3:.3f});")
    for e in range(int(YLO), int(YHI) + 1):
        y = Y(10.0 ** e)
        out.append(f"\\draw ({x0:.3f},{y:.3f}) -- ({x0 - 0.08:.3f},{y:.3f}) node[left,font=\\scriptsize] {{$10^{{{e}}}$}};")
    for s, lab in ((s_star, D[f"lab_sstar_{d}"]), (s_max, D[f"lab_smax_{d}"])):
        out.append(f"\\draw ({X(s):.3f},0) -- ({X(s):.3f},-0.08) node[below,font=\\scriptsize] {{${lab}$}};")
    out.append(f"\\node[font=\\scriptsize,anchor=south west] at ({X(s_a) + 0.04:.3f},0.03) {{$s_a$}};")
    # 2V curve
    pts = []
    n = 200
    for i in range(n + 1):
        s = s_star + (s_max - s_star) * i / n
        v = twoV(d, s)
        if v > 10.0 ** YLO:
            pts.append(f"({X(s):.3f},{Y(v):.3f})")
    out.append("\\draw[thick] " + " -- ".join(pts) + ";")
    out.append(f"\\node[font=\\scriptsize,anchor=south east] at ({X(s_max):.3f},{Y(twoV(d, s_max)) + 0.05:.3f}) {{$2V^{{({d})}}(s)$}};")
    # condition (b): P(s) <= p_bound on [s_a, s_max], below 2V(s_a)
    yb = Y(p_bound)
    out.append(f"\\draw[thick,dashed] ({X(s_a):.3f},{yb:.3f}) -- ({X(s_max):.3f},{yb:.3f});")
    out.append(f"\\node[font=\\scriptsize,anchor=north] at ({(X(s_a) + X(s_max)) / 2:.3f},{yb - 0.05:.3f}) {{$P_L\\le {D[f'P{d}_tex']}$}};")
    out.append(f"\\draw[fill=white] ({X(s_a):.3f},{Y(twoV(d, s_a)):.3f}) circle (0.06);")
    out.append(f"\\node[font=\\small] at ({x0 + W / 2:.3f},{H + 0.45:.3f}) {{$d={d}$, {D[f'k{d}']} lines}};")
    assert p_bound < twoV(d, s_a)
    return out


lines = ["% body of Figure 1; the paper wraps it in a tikzpicture environment"]
lines += panel(7, 0.0, float(D["s_a_7"]), float(D["P_7"]))
lines += panel(8, W + 1.7, float(D["s_a_8"]), float(D["P_8"]))
(HERE / "fig1.tex").write_text("\n".join(lines) + "\n")
print("fig1.tex written")
