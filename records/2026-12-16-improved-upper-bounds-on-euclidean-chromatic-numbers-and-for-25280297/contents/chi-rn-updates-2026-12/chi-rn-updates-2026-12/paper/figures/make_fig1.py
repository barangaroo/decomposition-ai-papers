#!/usr/bin/env python3
"""Generate paper/figures/fig1.tex (TikZ) directly from the exact certificates.

Panel (a): Exact covering-radius upper bound 4 R^2 vs tau^2 for sheared E8 + Z
           (chi(R^9, [1, 2]) <= 327,680): naive product bound vs Ryan Ding's Lemma C.
Panel (b): Exact 5-vertex Simplex Deep-Hole Bound 4 F_S across all subset sizes
           on E8 + sqrt(c) A4* (chi(R^12) <= 367,416) vs naive product and certified
           separation Lw = 7.93 (min D^2 = 27165302761/3420825600 approx 7.9412).
"""
import json
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
CERTS = HERE.parent.parent / "certs"


def to_f(pair):
    return Fraction(pair[0], pair[1])


def main():
    c9 = json.loads((CERTS / "cert_d9_ell2_k327680.json").read_text())
    c12 = json.loads((CERTS / "cert_d12_k367416.json").read_text())

    # --- Panel (a) data ---
    tau2_cert = float(to_f(c9["tau2"]))
    d2_cert = float(to_f(c9["delta2"]))
    U9_cert = float(to_f(c9["U_4R2"]))
    Lw9_div4 = float(to_f(c9["Lw"])) / 4.0  # 4.5

    # Map tau2 in [0.44, 0.86] -> x in [0.0, 5.4]; y_val in [4.20, 4.90] -> y in [0.0, 4.0]
    x0_a, x1_a, W_a = 0.44, 0.86, 5.4
    y0_a, y1_a, H_a = 4.20, 4.90, 4.0

    def xa(t2):
        return (t2 - x0_a) / (x1_a - x0_a) * W_a

    def ya(v):
        return (v - y0_a) / (y1_a - y0_a) * H_a

    npts = 60
    t2_grid = [x0_a + (x1_a - x0_a) * i / (npts - 1) for i in range(npts)]
    naive_pts = []
    lemmac_pts = []
    feas_pts = []
    for t2 in t2_grid:
        nv = 4.0 * (1.0 + t2 / 4.0)
        t1 = 4.0 * (8.0 / 9.0 + (t2 + 1.0 / 9.0) ** 2 / (4.0 * t2))
        t2v = 4.0 * (1.0 + (t2 - d2_cert) / 4.0)
        lc = max(t1, t2v)
        naive_pts.append(f"({xa(t2):.3f},{ya(nv):.3f})")
        lemmac_pts.append(f"({xa(t2):.3f},{ya(lc):.3f})")
        if lc < Lw9_div4:
            feas_pts.append((t2, lc))

    # --- Panel (b) data ---
    c_sc = to_f(c12["c_scale"])
    q_f = to_f(c12["q_spectral"])
    d2_12 = to_f(c12["delta2"])
    Lw12 = float(to_f(c12["Lw"]))
    minD2_12 = float(to_f(c12["min_cert_D2"]))
    Rd2, Rs2 = Fraction(1), Fraction(8, 9)
    RB2 = Fraction(2, 5) * c_sc
    cq = c_sc * q_f
    a0 = d2_12 / (2 * cq)

    subB = float(4 * (Rs2 + RB2 + a0 * (Rd2 - Rs2)))
    ks_vals = []
    for k in (1, 2, 3, 4):
        Ak = (Rd2 - Rs2) - Fraction(k - 1, 2 * k) * d2_12
        Bk = cq / Fraction(5 * k * (5 - k))
        a_star = max(a0, min(Fraction(1), (Fraction(k) + Ak / (10 * Bk)) / 5))
        ks_vals.append(float(4 * (Rs2 + RB2 + a_star * Ak - Bk * (5 * a_star - k) ** 2)))
    k5_val = float(4 * (Rd2 + RB2 - Fraction(2, 5) * d2_12))
    naive_12 = float(4 * (Rd2 + RB2))

    bars = [
        (r"$\alpha{\le}\alpha_0$", subB, "black!20"),
        (r"$|S|{=}1$", ks_vals[0], "black!25"),
        (r"$|S|{=}2$", ks_vals[1], "black!30"),
        (r"$|S|{=}3$", ks_vals[2], "black!35"),
        (r"$|S|{=}4$", ks_vals[3], "black!40"),
        (r"$|S|{=}5$", k5_val, "black!65"),
        (r"Naive", naive_12, "gray!15"),
    ]
    y0_b, y1_b, H_b = 7.60, 8.16, 4.0

    def yb(v):
        return (v - y0_b) / (y1_b - y0_b) * H_b

    lines = [
        r"% === Panel (a): d=9, ell=2 Lemma C ===",
        r"\begin{scope}[xshift=0cm, yshift=0cm]",
        rf"\node[anchor=south] at ({W_a/2:.2f}, {H_a+0.18:.2f}) {{\small\textbf{{(a) $\chi(\mathbb{{R}}^9,[1,2])\le 327{{,}}680$: Lemma C vs.\ product}}}};",
        rf"\draw[->] (0,0) -- ({W_a+0.2:.2f},0);",
        rf"\draw[->] (0,0) -- (0,{H_a+0.12:.2f});",
    ]
    # Grid & ticks panel (a)
    for t2_tick in [0.50, 0.60, 0.70, 0.80]:
        x = xa(t2_tick)
        lines.append(rf"\draw[gray!35, densely dotted] ({x:.3f},0) -- ({x:.3f},{H_a:.3f});")
        lines.append(rf"\draw ({x:.3f},0) -- ({x:.3f},-0.08) node[below] {{{t2_tick:.2f}}};")
    for y_tick in [4.20, 4.35, 4.50, 4.65, 4.80]:
        y = ya(y_tick)
        lines.append(rf"\draw[gray!35, densely dotted] (0,{y:.3f}) -- ({W_a:.3f},{y:.3f});")
        lines.append(rf"\draw (0,{y:.3f}) -- (-0.08,{y:.3f}) node[left] {{{y_tick:.2f}}};")
    lines.append(rf"\node[below] at ({W_a/2:.2f},-0.42) {{Layer scale $\tau^2$}};")
    lines.append(rf"\node[rotate=90, above] at (-0.68,{H_a/2:.2f}) {{Upper bound on $4R(L_9)^2$}};")

    # Shaded feasible region where Lemma C < 4.50
    if feas_pts:
        poly = [f"({xa(feas_pts[0][0]):.3f},{ya(Lw9_div4):.3f})"]
        poly += [f"({xa(t2):.3f},{ya(lc):.3f})" for t2, lc in feas_pts]
        poly.append(f"({xa(feas_pts[-1][0]):.3f},{ya(Lw9_div4):.3f})")
        lines.append(r"\fill[black!12] " + " -- ".join(poly) + " -- cycle;")

    # Threshold line 4.50
    lines.append(rf"\draw[thick, densely dotted] (0,{ya(Lw9_div4):.3f}) -- ({W_a:.3f},{ya(Lw9_div4):.3f});")
    lines.append(rf"\node[anchor=north east, fill=white, inner sep=1pt] at ({W_a-0.04:.3f},{ya(Lw9_div4)-0.08:.3f}) {{$L_w/4=4.50$}};")

    # Curves
    lines.append(r"\draw[thick, dashed] " + " -- ".join(naive_pts) + ";")
    lines.append(r"\draw[very thick] " + " -- ".join(lemmac_pts) + ";")

    # Certified point
    cx, cy = xa(tau2_cert), ya(U9_cert)
    lines.append(rf"\fill[black] ({cx:.3f},{cy:.3f}) circle (2.2pt);")
    lines.append(rf"\draw[thin] ({cx:.3f},{cy:.3f}) -- ({cx+0.15:.3f},{cy-0.68:.3f}) node[anchor=north, fill=white, inner sep=1pt] {{$\tau^2=\frac{{69}}{{100}},\, U\approx{U9_cert:.4f}$}};")

    # Legend panel (a)
    lines += [
        r"\draw[fill=white, draw=black!40] (0.12,2.78) rectangle (3.25,3.88);",
        r"\draw[thick, dashed] (0.22,3.66) -- (0.72,3.66); \node[anchor=west] at (0.78,3.66) {Product $4(1+\tau^2/4)$};",
        r"\draw[very thick] (0.22,3.33) -- (0.72,3.33); \node[anchor=west] at (0.78,3.33) {Lemma C ($\delta=1/2$)};",
        r"\fill[black!12] (0.22,2.92) rectangle (0.72,3.08); \node[anchor=west] at (0.78,3.00) {Feasible ($4R^2<4.50$)};",
        r"\end{scope}",
    ]

    # === Panel (b): d=12, 5-vertex Simplex Deep-Hole Bound ===
    W_b = 5.8
    lines += [
        r"% === Panel (b): d=12 5-vertex Simplex Bound ===",
        r"\begin{scope}[xshift=7.8cm, yshift=0cm]",
        rf"\node[anchor=south] at ({W_b/2:.2f}, {H_b+0.18:.2f}) {{\small\textbf{{(b) $\chi(\mathbb{{R}}^{{12}})\le 367{{,}}416$: 5-vertex simplex bound}}}};",
        rf"\draw[->] (0,0) -- ({W_b+0.15:.2f},0);",
        rf"\draw[->] (0,0) -- (0,{H_b+0.12:.2f});",
    ]
    for y_tick in [7.60, 7.75, 7.90, 8.00, 8.10]:
        y = yb(y_tick)
        lines.append(rf"\draw[gray!35, densely dotted] (0,{y:.3f}) -- ({W_b:.3f},{y:.3f});")
        lines.append(rf"\draw (0,{y:.3f}) -- (-0.08,{y:.3f}) node[left] {{{y_tick:.2f}}};")
    lines.append(rf"\node[rotate=90, above] at (-0.68,{H_b/2:.2f}) {{Squared diameter bound $4F_S$}};")

    bw = 0.56
    gap = 0.22
    for idx, (lab, val, col) in enumerate(bars):
        xL = 0.25 + idx * (bw + gap)
        xR = xL + bw
        yT = yb(val)
        style = "draw=black, dashed" if idx == len(bars) - 1 else "draw=black"
        lines.append(rf"\fill[{col}, {style}] ({xL:.3f},0) rectangle ({xR:.3f},{yT:.3f});")
        lines.append(rf"\node[below, font=\tiny] at ({(xL+xR)/2:.3f},-0.06) {{{lab}}};")
        if idx in (5, 6):
            lines.append(rf"\node[above, font=\tiny] at ({(xL+xR)/2:.3f},{yT+0.02:.3f}) {{{val:.4f}}};")

    # Reference lines Lw = 7.93 and horizontal 3E8 = 8.00
    yLw = yb(Lw12)
    y8 = yb(8.0)
    lines.append(rf"\draw[thick, dash dot] (0,{yLw:.3f}) -- ({W_b:.3f},{yLw:.3f});")
    lines.append(rf"\draw[thick, densely dotted] (0,{y8:.3f}) -- ({W_b:.3f},{y8:.3f});")
    lines.append(rf"\node[anchor=south west, fill=white, inner sep=1pt] at (0.12,{y8+0.06:.3f}) {{$D_{{\mathrm{{horiz}}}}^2=8.00$}};")
    lines.append(rf"\node[anchor=south west, fill=white, inner sep=1pt] at (0.12,{yLw+0.05:.3f}) {{$L_w=7.93$ ($\min D^2\approx{minD2_12:.4f}$)}};")
    lines.append(rf"\node[below] at ({W_b/2:.2f},-0.42) {{Subset case ($c=64/25$, $\delta^2=349/2500$)}};")
    lines += [
        r"\end{scope}",
    ]

    out_tex = HERE / "fig1.tex"
    out_tex.write_text("\n".join(lines) + "\n", encoding="utf-8")
    # Also copy into top-level paper/figures for pandoc build convenience
    top_fig_dir = HERE.parent.parent.parent.parent / "paper" / "figures"
    top_fig_dir.mkdir(parents=True, exist_ok=True)
    (top_fig_dir / "fig1.tex").write_text("\n".join(lines) + "\n", encoding="utf-8")
    print(f"Wrote {out_tex} ({len(lines)} lines)")


if __name__ == "__main__":
    main()
