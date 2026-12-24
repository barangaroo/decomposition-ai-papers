"""Draw Figure 1 (TikZ) from fig1_data.json.

The data are the balances k_t = #{s < t : h_s in F} - #{s < t : b_s in F} seen at the steps of two
orderings of the exchange pairs for one flat F, with p = 3, a = 4 pairs of U_+ (row form in F,
coordinate not in F) and d = 2 pairs of U_- (row form not in F, coordinate in F). Left: all U_+
pairs first, as in the proof of Lemma 4.2 of Wu-Yang; the fourth U_+ step meets k = 3, a multiple
of p. Right: the ordering of Lemma 9; no U_+ step after the first meets a multiple of p.
The sequences are computed by verify/check.py (test T1, printed on its FIGDATA line) and
copied into fig1_data.json; this script asserts them again.
usage: python3 make_fig1.py   (writes fig1.tex)
"""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
D = json.loads((HERE / "fig1_data.json").read_text())
p = D["p"]


def check(seq, ks):
    k = 0
    for ch, kk in zip(seq, ks):
        assert k == kk
        k += 1 if ch == "+" else -1


check(D["wy_seq"], D["wy_k"])
check(D["our_seq"], D["our_k"])
assert D["wy_seq"].count("+") == D["our_seq"].count("+") == D["a"]
assert D["wy_seq"].count("-") == D["our_seq"].count("-") == D["d"]

DX, DY = 0.62, 0.55
YMAX = max(max(D["wy_k"]), max(D["our_k"])) + 1


def panel(x0, seq, ks, title):
    out = []
    T = len(seq)
    # axes
    out.append(f"\\draw[->] ({x0:.2f},0) -- ({x0 + (T + 0.8) * DX:.2f},0) node[right] {{$t$}};")
    out.append(f"\\draw[->] ({x0:.2f},0) -- ({x0:.2f},{(YMAX + 0.6) * DY:.2f}) node[above] {{$k_t$}};")
    for y in range(0, YMAX + 1):
        out.append(f"\\draw ({x0 - 0.06:.2f},{y * DY:.2f}) -- ({x0 + 0.06:.2f},{y * DY:.2f}) "
                   f"node[left=2pt] {{{y}}};")
    for t in range(1, T + 1):
        out.append(f"\\draw ({x0 + t * DX:.2f},-0.06) -- ({x0 + t * DX:.2f},0.06) node[below=4pt] {{{t}}};")
    # the level k = p
    out.append(f"\\draw[dashed] ({x0:.2f},{p * DY:.2f}) -- ({x0 + (T + 0.5) * DX:.2f},{p * DY:.2f}) "
               f"node[right] {{$k=p$}};")
    # path of balances
    pts = " -- ".join(f"({x0 + (t + 1) * DX:.2f},{k * DY:.2f})" for t, k in enumerate(ks))
    out.append(f"\\draw[thin,gray] {pts};")
    for t, (ch, k) in enumerate(zip(seq, ks)):
        x, y = x0 + (t + 1) * DX, k * DY
        if ch == "+":
            bad = t > 0 and k % p == 0
            if bad:
                out.append(f"\\draw[very thick] ({x - 0.13:.2f},{y - 0.13:.2f}) -- ({x + 0.13:.2f},{y + 0.13:.2f}) "
                           f"({x - 0.13:.2f},{y + 0.13:.2f}) -- ({x + 0.13:.2f},{y - 0.13:.2f});")
            else:
                out.append(f"\\fill ({x:.2f},{y:.2f}) circle (2.4pt);")
        else:
            out.append(f"\\draw[fill=white] ({x - 0.08:.2f},{y - 0.08:.2f}) rectangle ({x + 0.08:.2f},{y + 0.08:.2f});")
    out.append(f"\\node[anchor=south] at ({x0 + (T + 1) * DX / 2:.2f},{(YMAX + 1.1) * DY:.2f}) {{{title}}};")
    return out


lines = []
lines += panel(0.0, D["wy_seq"], D["wy_k"], "(a) $U_+$ pairs first")
lines += panel(6.2, D["our_seq"], D["our_k"], "(b) ordering of Lemma~9")
# legend
lx, ly = 2.0, -1.05
lines.append(f"\\fill ({lx:.2f},{ly:.2f}) circle (2.4pt); \\node[right] at ({lx + 0.1:.2f},{ly:.2f}) {{$U_+$ step}};")
lines.append(f"\\draw[fill=white] ({lx + 2.1:.2f},{ly - 0.08:.2f}) rectangle ({lx + 2.26:.2f},{ly + 0.08:.2f}); "
             f"\\node[right] at ({lx + 2.3:.2f},{ly:.2f}) {{$U_-$ step}};")
cx = lx + 4.4
lines.append(f"\\draw[very thick] ({cx - 0.13:.2f},{ly - 0.13:.2f}) -- ({cx + 0.13:.2f},{ly + 0.13:.2f}) "
             f"({cx - 0.13:.2f},{ly + 0.13:.2f}) -- ({cx + 0.13:.2f},{ly - 0.13:.2f}); "
             f"\\node[right] at ({cx + 0.2:.2f},{ly:.2f}) {{$U_+$ step with $p\\mid k_t$, $t\\ge2$}};")
(HERE / "fig1.tex").write_text("\n".join(lines) + "\n")
print(f"fig1.tex: {len(lines)} lines")
