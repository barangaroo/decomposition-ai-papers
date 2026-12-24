#!/usr/bin/env python3
"""Draw Figure 1 (TikZ body, written to fig1.tex): the Fano plane of nonzero elements of C_2^3.

Points are the seven nonzero classes v of C_4^3 modulo 2, labelled by coordinates; every line
{a, b, a+b} is drawn (six segments and the circle). One line L is drawn thick and its four
complementary points Q are drawn as squares, the split used in Lemma 8. The script asserts that
the drawn lines are exactly the triples {a, b, a xor b}.
"""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

from itertools import combinations

POS = {  # point (as an integer 1..7) -> position in cm
    0b001: (0.0, 0.0), 0b010: (4.0, 0.0), 0b100: (2.0, 3.464),
    0b011: (2.0, 0.0), 0b110: (3.0, 1.732), 0b101: (1.0, 1.732), 0b111: (2.0, 1.155),
}
STRAIGHT = [(0b001, 0b011, 0b010), (0b010, 0b110, 0b100), (0b100, 0b101, 0b001),
            (0b001, 0b111, 0b110), (0b010, 0b111, 0b101), (0b100, 0b111, 0b011)]
CIRCLE = (0b011, 0b110, 0b101)
THICK = (0b001, 0b011, 0b010)


def main():
    lines = {frozenset(L) for L in STRAIGHT} | {frozenset(CIRCLE)}
    expected = {frozenset((a, b, a ^ b)) for a, b in combinations(range(1, 8), 2)}
    assert lines == expected and len(lines) == 7
    out = []
    for L in STRAIGHT:
        a, c = POS[L[0]], POS[L[2]]
        style = "line width=1.6pt" if L == THICK else "thin"
        out.append(rf"\draw[{style}] ({a[0]},{a[1]}) -- ({c[0]},{c[1]});")
    out.append(r"\draw[thin] (2.0,1.155) circle (1.155);")
    for p, (x, y) in POS.items():
        lab = format(p, "03b")[::-1]  # coordinates (x1, x2, x3)
        if p in THICK:
            out.append(rf"\fill ({x},{y}) circle (0.09);")
        else:
            out.append(rf"\filldraw[fill=white] ({x - 0.09},{y - 0.09}) rectangle ({x + 0.09},{y + 0.09});")
        dx, dy = (0.0, -0.32) if y == 0.0 else ((0.35, 0.12) if x >= 2.0 else (-0.35, 0.12))
        if p == 0b100:
            dx, dy = 0.0, 0.3
        if p == 0b111:
            dx, dy = 0.42, -0.05
        out.append(rf"\node[font=\scriptsize] at ({x + dx:.2f},{y + dy:.2f}) {{${lab}$}};")
    out.append(r"\node[font=\scriptsize,align=left,anchor=west] at (4.6,2.6) {thick line: $L$ (dots)\\squares: $Q$, the other four points};")
    with open("fig1.tex", "w", encoding="utf-8") as fh:
        fh.write("\n".join(out) + "\n")
    print("wrote fig1.tex: 7 points, 7 lines checked")


if __name__ == "__main__":
    main()
