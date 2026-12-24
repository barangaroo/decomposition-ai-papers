#!/usr/bin/env python3
"""Figure 1: the product code P and the 325-word code S on the 81 x 81 grid (TikZ).

Word (w1, w2, w3, w4) is drawn as the cell in column 9*w1 + w3 and row 9*w2 + w4.
Usage (from the archive root): python3 paper/figures/make_fig1.py [certificate]; default verify/c9_power4_325.json.
Writes fig1.tex next to this script.
"""
import json
import sys
from pathlib import Path

if not __debug__:
    raise SystemExit("Keep assertions enabled.")

HERE = Path(__file__).resolve().parent
CERT = Path(sys.argv[1]) if len(sys.argv) > 1 else HERE.parent.parent / "verify" / "c9_power4_325.json"
S = [tuple(w) for w in json.loads(CERT.read_text(encoding="utf-8"))["words"]]
assert len(S) == 325
L = [(a, b, (2 * a + 4 * b) % 9) for a in range(9) for b in range(9)]
P = [(x,) + c for x in (0, 2, 4, 6) for c in L]
assert len(set(P)) == 324
U = 0.075  # cm per cell


def panel(words, dx, label):
    out = []
    out.append(r"\begin{scope}[xshift=%.3fcm]" % dx)
    side = 81 * U
    out.append(r"\fill[black!3] (0,0) rectangle (%.3f,%.3f);" % (side, side))
    for i in range(1, 9):
        out.append(r"\draw[black!25,line width=0.2pt] (%.3f,0) -- (%.3f,%.3f);" % (9 * i * U, 9 * i * U, side))
        out.append(r"\draw[black!25,line width=0.2pt] (0,%.3f) -- (%.3f,%.3f);" % (9 * i * U, side, 9 * i * U))
    out.append(r"\draw[black!60,line width=0.4pt] (0,0) rectangle (%.3f,%.3f);" % (side, side))
    for w in words:
        x = (9 * w[0] + w[2]) * U
        y = (9 * w[1] + w[3]) * U
        out.append(r"\fill[blue!70!black] (%.3f,%.3f) rectangle +(%.3f,%.3f);" % (x, y, U, U))
    out.append(r"\node[below] at (%.3f,-0.05) {\small %s};" % (side / 2, label))
    out.append(r"\end{scope}")
    return out


lines = [r"\begin{tikzpicture}"]
lines += panel(P, 0.0, "product code $P$, 324 words")
lines += panel(S, 81 * U + 1.0, "new code $S$, 325 words")
lines.append(r"\end{tikzpicture}")
(HERE / "fig1.tex").write_text("\n".join(lines) + "\n", encoding="utf-8")
blocksS = len({(w[0], w[1]) for w in S})
blocksP = len({(w[0], w[1]) for w in P})
assert blocksS == 77 and blocksP == 36, (blocksS, blocksP)
print("wrote fig1.tex: %d + %d cells; blocks met: P %d, S %d" % (len(P), len(S), blocksP, blocksS))
