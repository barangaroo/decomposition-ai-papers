#!/usr/bin/env python3
"""Draw Figure 1 (TikZ body, written to fig1.tex) from exact values.

Bars: gamma_6(L0)^6 = m(P0)^6 / det(P0) for the seven 6-dimensional perfect forms, with the
values checked by verify/check.py and verify/stress.py. Dashed line: gamma_6(E6*)^6 = 4096/243,
the threshold of Proposition 3.4. Heights are drawn to scale (1 unit = 2 mm per unit of gamma^6).
"""
from fractions import Fraction as F

FORMS = [  # name, min, det, kissing
    (r"$E_6$", 2, 3, 72),
    (r"$E_6^*$", 4, 243, 54),
    (r"$D_6$", 2, 4, 60),
    (r"$P_6^4$", 4, 324, 44),
    (r"$P_6^5$", 4, 343, 42),
    (r"$P_6^6$", 4, 351, 42),
    (r"$A_6$", 2, 7, 42),
]
THRESH = F(4096, 243)
SCALE = 0.2  # cm per unit


def main():
    out = []
    w, gap = 1.1, 0.5
    for i, (name, m, d, kiss) in enumerate(FORMS):
        g = F(m) ** 6 / d
        x0 = i * (w + gap)
        h = float(g) * SCALE
        style = "pattern=north east lines" if g > THRESH else ("fill=black!35" if g == THRESH else "fill=black!12")
        out.append(rf"\draw[{style}] ({x0:.3f},0) rectangle ({x0 + w:.3f},{h:.3f});")
        frac = f"{g.numerator}/{g.denominator}" if g.denominator != 1 else f"{g.numerator}"
        out.append(rf"\node[rotate=90,font=\scriptsize,fill=white,inner sep=1pt] at ({x0 + w / 2:.3f},{h / 2:.3f}) {{${frac}$}};")
        out.append(rf"\node[below,font=\footnotesize] at ({x0 + w / 2:.3f},0) {{{name}}};")
        out.append(rf"\node[below,font=\scriptsize] at ({x0 + w / 2:.3f},-0.45) {{{kiss}}};")
    xmax = len(FORMS) * (w + gap) - gap
    t = float(THRESH) * SCALE
    out.append(rf"\draw[thick,dashed] (-0.3,{t:.3f}) -- ({xmax + 0.3:.3f},{t:.3f});")
    out.append(rf"\node[right,font=\scriptsize,align=left] at ({xmax + 0.3:.3f},{t:.3f}) {{$4096/243$\\$=\gamma_6(E_6^*)^6$}};")
    out.append(rf"\draw[->] (-0.3,0) -- (-0.3,{float(F(64, 3)) * SCALE + 0.9:.3f});")
    for y in (0, 5, 10, 15, 20):
        out.append(rf"\draw (-0.4,{y * SCALE:.3f}) -- (-0.3,{y * SCALE:.3f}) node[left,font=\scriptsize,xshift=-1mm] {{{y}}};")
    out.append(rf"\node[rotate=90,font=\footnotesize] at (-1.25,{2.2:.3f}) {{$\gamma_6(\Lambda_0)^6$}};")
    out.append(rf"\node[font=\scriptsize,left] at (-0.35,-0.65) {{kissing no.}};")
    out.append(r"\draw (-0.3,0) -- (%.3f,0);" % (xmax + 0.3))
    with open("fig1.tex", "w", encoding="utf-8") as fh:
        fh.write("\n".join(out) + "\n")
    print("wrote fig1.tex with", len(FORMS), "bars")


if __name__ == "__main__":
    main()
