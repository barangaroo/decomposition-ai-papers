"""Draw Figure 1 (TikZ) from the constructions of Theorems 2 and 4.
Run: python3 make_figure1.py > figure1.tex  (exact; no sampling).
The paper wraps the output in a tikzpicture environment."""
from itertools import product

idx = lambda x, y: 4 * x + y
EV = {idx(x, y) for x, y in product(range(4), range(4)) if (x + y) % 2 == 0}
OD = set(range(16)) - EV


def layers_odd(n):
    return [EV, OD, set()] * (n // 3) + [set()] * (n % 3)


def layers_even(n):
    return [EV - {idx(0, 0), idx(2, 2)}, OD - {idx(1, 0), idx(3, 2)}] * (n // 2)


def panel(layers, x0, y0, title):
    out = [f"\\node[anchor=west,font=\\small] at ({x0},{y0 + 2.45:.2f}) {{{title}}};"]
    for j, L in enumerate(layers):
        ox = x0 + 2.05 * j
        out.append(f"\\node[font=\\scriptsize] at ({ox + 0.8:.2f},{y0 - 0.35:.2f}) {{layer {j}: {len(L)}}};")
        for x, y in product(range(4), range(4)):
            px, py = ox + 0.45 * y, y0 + 0.45 * (3 - x)
            style = "fill=black" if idx(x, y) in L else "fill=white"
            out.append(f"\\draw[{style}] ({px:.2f},{py:.2f}) rectangle ++(0.4,0.4);")
    return out


lines = []
lines += panel(layers_odd(7), 0, 3.6, "(a) $n=7$: layers $P,Q,\\varnothing,P,Q,\\varnothing,\\varnothing$; "
               f"total {sum(map(len, layers_odd(7)))} $=16\\lfloor 7/3\\rfloor$")
lines += panel(layers_even(4), 0, 0, "(b) even $n$: period two, 4 consecutive layers shown; "
               f"{sum(map(len, layers_even(4)))} per 4 layers $=6n$ in total")
print("\n".join(lines))
