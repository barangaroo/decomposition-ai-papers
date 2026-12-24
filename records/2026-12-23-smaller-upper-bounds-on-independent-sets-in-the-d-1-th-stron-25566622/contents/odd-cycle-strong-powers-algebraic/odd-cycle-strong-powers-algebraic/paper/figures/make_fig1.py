#!/usr/bin/env python3
"""Draw Figure 1 as TikZ code (fig1.tex) from data/benchmark_tables.md.

For each of the 17 graphs C_p^{(d+1)} of the main table, the gain of an upper bound over the bound
(k p^d - 3)/2, on a logarithmic scale:
  - filled disc:   exact form (14), gain = (Delta* - 3)/2;
  - open square:   closed forms (11)-(12), gain = (D_cf - 3)/2, D_cf the odd ceiling;
  - triangle:      for k = 1 only, the bound (p^d - p)/2 of the companion record, gain = (p - 3)/2.
Usage: python3 make_fig1.py [path/to/benchmark_tables.md] > fig1.tex is not needed; the script
writes fig1.tex next to itself.
"""
import math
import os
import re
import sys

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

HERE = os.path.dirname(os.path.abspath(__file__))
TAB = sys.argv[1] if len(sys.argv) > 1 else os.path.join(HERE, "..", "..", "data", "benchmark_tables.md")
rows = []
for line in open(TAB, encoding="utf-8"):
    m = re.match(r"\|\s*\$C_\{?(\d+)\}?\^\{\\boxtimes (\d+)\}\$\s*\|\s*\$\((\d+), (\d+)\)\$\s*\|(.*)", line)
    if not m:
        continue
    cells = [c.strip() for c in m.group(5).split("|") if c.strip()]
    num = lambda s: int(re.sub(r"[^0-9]", "", s))
    p, D, d, k = (int(m.group(i)) for i in (1, 2, 3, 4))
    Dcf, Ds, bound, baum = num(cells[4]), num(cells[5]), num(cells[7]), num(cells[8])
    assert p == k * 2 ** d + 1 and D == d + 1
    assert bound == (k * p ** d - Ds) // 2 and baum == (k * p ** d - 3) // 2
    assert Dcf % 2 == 1 and 3 < Dcf <= Ds
    rows.append((p, D, d, k, (Ds - 3) // 2, (Dcf - 3) // 2))
assert len(rows) == 17
rows.sort()

# axes: x = row index, y = log10(gain), 0 .. 8
W, H, YMAX = 0.72, 0.62, 8
out = []
w = out.append
n = len(rows)
w(r"\draw[->] (0,0) -- (%.2f,0);" % ((n + 0.3) * W))
w(r"\draw[->] (0,0) -- (0,%.2f);" % ((YMAX + 0.4) * H))
for e in range(0, YMAX + 1):
    y = e * H
    w(r"\draw[gray!40] (0,%.3f) -- (%.2f,%.3f);" % (y, (n + 0.2) * W, y))
    w(r"\node[left] at (0,%.3f) {$10^{%d}$};" % (y, e))
w(r"\node[rotate=90] at (-1.05,%.3f) {gain over $(kp^d-3)/2$};" % (YMAX * H / 2))
for i, (p, D, d, k, gx, gc) in enumerate(rows, 1):
    x = i * W
    w(r"\node[rotate=60,anchor=east] at (%.3f,-0.08) {$C_{%d}^{\boxtimes %d}$};" % (x, p, D))
    yx = math.log10(gx) * H
    yc = math.log10(gc) * H
    w(r"\fill (%.3f,%.3f) circle (0.075);" % (x - 0.14, yx))
    w(r"\draw[thick,fill=white] (%.3f,%.3f) rectangle +(0.13,0.13);" % (x + 0.14 - 0.065, yc - 0.065))
    if k == 1:
        gk = (p - 3) // 2
        assert gk < gc <= gx            # Theorem 2 implies the companion bound for k = 1
        yk = math.log10(gk) * H
        w(r"\draw[thick] (%.3f,%.3f) -- (%.3f,%.3f) -- (%.3f,%.3f) -- cycle;" % (x - 0.08, yk - 0.06, x + 0.08, yk - 0.06, x, yk + 0.08))
# legend
lx, ly = 0.4, (YMAX + 0.1) * H
w(r"\fill (%.3f,%.3f) circle (0.075); \node[right] at (%.3f,%.3f) {exact form (14) (Table 2)};" % (lx, ly, lx + 0.15, ly))
w(r"\draw[thick,fill=white] (%.3f,%.3f) rectangle +(0.13,0.13); \node[right] at (%.3f,%.3f) {closed forms (11)--(12)};" % (lx + 4.0 - 0.065, ly - 0.065, lx + 4.15, ly))
w(r"\draw[thick] (%.3f,%.3f) -- (%.3f,%.3f) -- (%.3f,%.3f) -- cycle; \node[right] at (%.3f,%.3f) {$(p^d-p)/2$ of [9] ($k=1$)};" % (lx + 7.6, ly - 0.06, lx + 7.76, ly - 0.06, lx + 7.68, ly + 0.08, lx + 7.83, ly))
open(os.path.join(HERE, "fig1.tex"), "w", encoding="utf-8").write("\n".join(out) + "\n")
print(f"fig1.tex: {n} graphs; max exact gain {max(r[4] for r in rows)}")
