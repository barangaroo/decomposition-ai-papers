"""Write the TikZ source of Figure 1 (standard library only), then compile it with
`tectonic fig1_mechanism.tex` in this folder.

Panel (a) is a schematic of the two-object example of Section 1: it draws the prescribed
degree sets, which are definitions, and the script asserts the three composition
conditions on all pairs of members of absolute value up to 2**12 (products of any size).

Panel (b) is exact. For every freely reduced word of length at most 9 in the letters
alpha, alpha^-1, beta, beta^-1 of Section 5 (39,365 words), the script forms the product
P of the matrices A = diag(1,5), B = U A U^-1 with U = [[1,1],[1,2]] and their inverses in
exact integer arithmetic (numerator matrix and a power of 5), computes the least power
5^e making 5^e (1,1) P integral, and asserts e = number of inverse letters (equation (6)).
The bars count the words by that number.
"""
from fractions import Fraction
from pathlib import Path

if not __debug__:
    raise SystemExit("This check requires assertions.")

HERE = Path(__file__).resolve().parent

# ---- panel (a): the worked example --------------------------------------------------
LIMIT = 2**12


def h0(d):
    return d in (0, 1)


def h1(d):
    return d in (0, 1) or (d >= 4 and d & (d - 1) == 0)


def s_ab(d):
    return d == 0 or (d % 3 == 0 and h1(d // 3))


def s_ba(d):
    return d == 0


rng = range(-LIMIT, LIMIT + 1)
ENTRY = {("A", "A"): h0, ("B", "B"): h1, ("A", "B"): s_ab, ("B", "A"): s_ba}
MEMBERS = {k: [d for d in rng if f(d)] for k, f in ENTRY.items()}
for (i, j), f in ENTRY.items():
    assert f(0)
    if i == j:
        assert f(1)
for i in "AB":
    for j in "AB":
        for k in "AB":
            for x in MEMBERS[(i, j)]:
                for y in MEMBERS[(j, k)]:
                    assert ENTRY[(i, k)](x * y), (i, j, k, x, y)
assert s_ab(3) and s_ab(12) and s_ab(24) and not s_ab(6)

# ---- panel (b): exact denominators -------------------------------------------------
A = (1, 0, 0, 5)
B = (-3, 4, -8, 9)


def mul(x, y):
    a, b, c, d = x
    e, f, g, h = y
    return (a*e + b*g, a*f + b*h, c*e + d*g, c*f + d*h)


def adj(x):
    a, b, c, d = x
    return (d, -b, -c, a)


LETTERS = {1: (A, 0), -1: (adj(A), 1), 2: (B, 0), -2: (adj(B), 1)}  # numerator, denominator exponent
counts = {}


def _val5_den(q):
    """Exponent of 5 in the reduced denominator of q (all denominators here are powers of 5)."""
    d, e = q.denominator, 0
    while d % 5 == 0:
        d //= 5
        e += 1
    assert d == 1
    return e


def walk(num, den, last, neg, depth):
    row = (num[0] + num[2], num[1] + num[3])  # (1,1) times numerator
    exponent = max(_val5_den(Fraction(v, 5**den)) for v in row)
    assert exponent == neg, (num, den, neg)
    counts[neg] = counts.get(neg, 0) + 1
    if depth == 0:
        return
    for c, (m, k) in LETTERS.items():
        if c != -last:
            walk(mul(num, m), den + k, c, neg + (c < 0), depth - 1)


walk((1, 0, 0, 1), 0, 0, 0, 9)
total = sum(counts.values())
assert total == 39365, total

# ---- TikZ ---------------------------------------------------------------------------
bars = []
maxc = max(counts.values())
for r in range(10):
    hgt = 3.2 * counts[r] / maxc
    x = 0.55 * r
    bars.append(rf"\fill[gray!55] ({x:.2f},0) rectangle ({x+0.4:.2f},{hgt:.3f});"
                rf"\draw ({x:.2f},0) rectangle ({x+0.4:.2f},{hgt:.3f});"
                rf"\node[font=\scriptsize,rotate=90,anchor=west] at ({x+0.2:.2f},{hgt+0.05:.3f}) {{{counts[r]:,}}};"
                rf"\node[font=\scriptsize] at ({x+0.2:.2f},-0.25) {{{r}}};")
tex = r"""\documentclass[border=4pt]{standalone}
\usepackage{tikz}
\usetikzlibrary{arrows.meta}
\begin{document}
\begin{tikzpicture}[>=Stealth]
\node[font=\small] at (0.6,4.95) {(a) Schematic: a prescribed table on two manifolds};
\node[draw,circle,minimum size=9mm] (A) at (0,2) {$A$};
\node[draw,circle,minimum size=9mm] (B) at (4.2,2) {$B$};
\draw[->,thick] (A) to[bend left=18] node[above,font=\small] {$S_{AB}=3H_1=\{0,3,12,24,48,\dots\}$} (B);
\draw[->,dashed] (B) to[bend left=18] node[below,font=\small] {$S_{BA}=\{0\}$} (A);
\draw[->] (A) to[out=200,in=160,looseness=7] node[left,font=\small] {$H_0=\{0,1\}$} (A);
\draw[->] (B) to[out=20,in=-20,looseness=7] node[right,font=\small,align=left] {$H_1=\{0,1,4,8,16,\dots\}$} (B);
\node[font=\footnotesize,align=center] at (2.1,0.35) {degree $3$ occurs from $A$ to $B$; degree $6$ does not,\\ although $4,8\in H_1$ and $3\cdot 4\in S_{AB}$};
\begin{scope}[xshift=9.6cm,yshift=0.6cm]
\node[font=\small,align=center] at (2.5,4.35) {(b) Exact: least power $5^e$ with $5^e(1,1)P$ integral};
\draw[->] (-0.1,0) -- (5.7,0) node[right,font=\scriptsize] {$r$};
""" + "\n".join(bars) + r"""
\node[font=\scriptsize,align=center] at (2.6,-0.7) {number $r$ of inverse letters; in all """ + f"{total:,}" + r""" reduced words\\ of length $\le 9$ the exponent is $e=r$ (bar height: number of words)};
\end{scope}
\end{tikzpicture}
\end{document}
"""
(HERE / "fig1_mechanism.tex").write_text(tex, encoding="utf-8")
print(f"Figure 1 source written: {total} reduced words, exponent equals inverse-letter count; example table closed up to {LIMIT}.")
