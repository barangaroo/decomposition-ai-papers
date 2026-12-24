#!/usr/bin/env python3
"""Generate Figure 1 (TikZ body, written to fig1.tex).

Left: schematic of the cancelling pair used in Theorem 1 (not to scale).
Right: for each three-way format 3 x q x n with 3 <= q <= n <= 20, the route of the
proof of Theorem 4 at the largest rank r* = floor(3qn/(q+n+1)) allowed by the
parameter count, computed exactly by the case split of Section 6.
"""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

EXCEPTIONAL = {(2, 1)} | {(3, c) for c in range(1, 9)} | {(4, c) for c in range(1, 6)}


def route(q, n, r):
    a, b = r - n, r - q
    if a <= 0:
        return "mode"
    if 3 * b <= r:
        if r - 3 * a >= 3:
            return "plane"
        assert a == b and r == 3 * a + 2
        return "direct" if a <= 2 else "graph"
    c, v = 3 * b - r, 2 * q - r
    assert c >= 1 and v >= 2
    return "direct" if (v, c) in EXCEPTIONAL else "cubic"


MARK = {  # TikZ marker per route: shape differs so the figure reads in greyscale
    "mode": r"\draw[black] (%s,%s) circle (0.075);",
    "plane": r"\draw[black,fill=gray!35] (%s,%s) ++(-0.07,-0.07) rectangle ++(0.14,0.14);",
    "graph": r"\draw[black,fill=white] (%s,%s) ++(0,0.1) -- ++(0.1,-0.1) -- ++(-0.1,-0.1) -- ++(-0.1,0.1) -- cycle;",
    "cubic": r"\fill[black] (%s,%s) ++(0,0.09) -- ++(0.08,-0.15) -- ++(-0.16,0) -- cycle;",
    "direct": r"\node[black,font=\tiny] at (%s,%s) {$\ast$};",
}

out = []
# ---- left panel: schematic (coordinates in cm) ----
K = 0.25
out.append(r"\begin{scope}[shift={(0,0.6)}]")
out.append(r"\draw[thick,domain=-2.4:2.4,smooth,variable=\s] plot ({\s},{%s*\s*\s});" % K)
out.append(r"\node[font=\scriptsize] at (2.55,1.65) {$\mathcal S$};")
out.append(r"\draw[dashed] (-0.75,0) -- (0.75,0);")
out.append(r"\fill (0,0) circle (0.05) node[below=1pt,font=\scriptsize] {$X(x)$};")
for s, lab, side in ((1.0, r"X(x{+}tv)", "below right"), (-1.0, r"X(x{-}tv)", "below left")):
    out.append(r"\fill (%.3f,%.3f) circle (0.05) node[%s=0pt,font=\scriptsize] {$%s$};" % (s, K * s * s, side, lab))
out.append(r"\draw[->,thick] (1.0,%.3f) -- (1.9,1.45);" % K)
out.append(r"\draw[->,thick] (-1.0,%.3f) -- (-1.9,1.45);" % K)
out.append(r"\node[font=\scriptsize] at (0,2.2) {terms $\pm\frac{1}{2t}X(x\pm tv)$ of size about $\frac{1}{2t}$};")
out.append(r"\node[font=\scriptsize] at (0,-0.85) {their sum tends to the tangent vector $DX(x)v$};")
out.append(r"\node[font=\scriptsize] at (0,-1.3) {$\kappa\gtrsim t^{-2}$ and $\int_0 t^{-2}\,dt=\infty$};")
out.append(r"\node[font=\scriptsize] at (0,-2.0) {(a) schematic, not to scale};")
out.append(r"\end{scope}")
# ---- right panel: routes for 3 x q x n ----
S, X0, Y0 = 0.27, 4.2, -1.2
out.append(r"\begin{scope}")
counts = {}
for q in range(3, 21):
    for n in range(q, 21):
        r = 3 * q * n // (q + n + 1)
        assert r * (q + n + 1) <= 3 * q * n and r >= 2
        kind = route(q, n, r)
        counts[kind] = counts.get(kind, 0) + 1
        x, y = X0 + (n - 3) * S, Y0 + (q - 3) * S
        out.append(MARK[kind] % ("%.3f" % x, "%.3f" % y))
out.append(r"\draw[->] (%.3f,%.3f) -- (%.3f,%.3f) node[right,font=\scriptsize] {$n$};" % (X0 - 0.2, Y0 - 0.25, X0 + 17 * S + 0.3, Y0 - 0.25))
out.append(r"\draw[->] (%.3f,%.3f) -- (%.3f,%.3f) node[above,font=\scriptsize] {$q$};" % (X0 - 0.25, Y0 - 0.2, X0 - 0.25, Y0 + 17 * S + 0.3))
for t in (3, 8, 13, 18):
    out.append(r"\node[font=\tiny,below] at (%.3f,%.3f) {%d};" % (X0 + (t - 3) * S, Y0 - 0.25, t))
    out.append(r"\node[font=\tiny,left] at (%.3f,%.3f) {%d};" % (X0 - 0.25, Y0 + (t - 3) * S, t))
legend = [("mode", "a side $\\ge r$ (Theorem 2)"), ("plane", "Lemma 10, $r-3a\\ge3$"),
          ("graph", "Lemma 10, graph case"), ("cubic", "Lemma 11 and Prop. 13"),
          ("direct", "Computational result 14")]
for i, (kind, text) in enumerate(legend):
    x, y = X0 + 0.1, Y0 + 17 * S + 0.3 - 0.3 * i
    out.append(MARK[kind] % ("%.3f" % x, "%.3f" % y))
    out.append(r"\node[font=\tiny,right] at (%.3f,%.3f) {%s};" % (x + 0.12, y, text))
out.append(r"\node[font=\scriptsize] at (%.3f,%.3f) {(b) $3\times q\times n$ at $r^\ast=\lfloor 3qn/(q+n+1)\rfloor$};" % (X0 + 8.5 * S, Y0 - 0.85))
out.append(r"\end{scope}")
assert sum(counts.values()) == 18 * 19 // 2
open("fig1.tex", "w").write("\n".join(out) + "\n")
print("formats per route at the largest rank:", sorted(counts.items()))
