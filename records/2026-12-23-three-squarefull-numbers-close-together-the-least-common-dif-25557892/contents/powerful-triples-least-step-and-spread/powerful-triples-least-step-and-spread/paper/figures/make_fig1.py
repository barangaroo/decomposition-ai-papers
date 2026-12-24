"""Draw Figure 1: the powerful numbers up to 50, the progression 1, 25, 49 and the triple 4, 8, 9.

Writes fig1.tex (TikZ). The powerful numbers are computed exactly by trial division.
"""
if not __debug__:
    raise SystemExit("Verification requires assertions. Disable Python optimization.")
from pathlib import Path

TOP = 50


def powerful(n):
    m, p = n, 2
    while p * p <= m:
        if m % p == 0:
            e = 0
            while m % p == 0:
                m //= p
                e += 1
            if e == 1:
                return False
        p += 1
    return m == 1


pw = [n for n in range(1, TOP + 1) if powerful(n)]
assert pw == [1, 4, 8, 9, 16, 25, 27, 32, 36, 49], pw
# the two extremal triples of Theorems 1 and 2
assert all(powerful(x) for x in (1, 25, 49, 4, 8, 9))
assert all(not (powerful(n - d) and powerful(n) and powerful(n + d)) for n in range(2, TOP) for d in range(1, min(n, 24)))
assert all(not (powerful(a) and powerful(b) and powerful(c)) for a in range(1, TOP) for b in range(a + 1, a + 5) for c in range(b + 1, a + 5))

sx = 0.27  # cm per unit
out = [r"\begin{tikzpicture}[font=\small]"]
out.append(rf"\draw[->] (0,0) -- ({(TOP + 1) * sx:.3f},0) node[right] {{$n$}};")
for n in range(0, TOP + 1, 10):
    out.append(rf"\draw ({n * sx:.3f},0.08) -- ({n * sx:.3f},-0.08) node[below] {{{n}}};")
for n in range(1, TOP + 1):
    if n not in pw:
        out.append(rf"\draw ({n * sx:.3f},0) circle (0.04);")
for n in pw:
    out.append(rf"\fill ({n * sx:.3f},0) circle (0.09);")
# arcs for 1, 25, 49 (common difference 24)
for a, b in ((1, 25), (25, 49)):
    out.append(rf"\draw[thick] ({a * sx:.3f},0.15) .. controls ({a * sx:.3f},1.35) and ({b * sx:.3f},1.35) .. ({b * sx:.3f},0.15);")
    out.append(rf"\node at ({(a + b) / 2 * sx:.3f},1.25) {{$+24$}};")
# bracket for 4, 8, 9 (spread 5)
out.append(rf"\draw[thick,dashed] ({4 * sx:.3f},-0.65) -- ({4 * sx:.3f},-0.8) -- ({9 * sx:.3f},-0.8) -- ({9 * sx:.3f},-0.65);")
out.append(rf"\node[below] at ({6.5 * sx:.3f},-0.8) {{$4,8,9$: spread $5$}};")
out.append(rf"\node[above] at ({25 * sx:.3f},1.45) {{$1, 25, 49$: common difference $24$}};")
out.append(r"\end{tikzpicture}")
Path(__file__).with_name("fig1.tex").write_text("\n".join(out) + "\n")
print("powerful numbers up to", TOP, ":", pw)
