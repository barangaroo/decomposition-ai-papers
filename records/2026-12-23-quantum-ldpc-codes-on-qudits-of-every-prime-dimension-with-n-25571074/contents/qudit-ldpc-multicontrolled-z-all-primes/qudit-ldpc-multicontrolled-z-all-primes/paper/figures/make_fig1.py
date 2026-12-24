#!/usr/bin/env python3
"""Write fig1.tex: the proof map of Theorem 1 (schematic) as TikZ.

Each node is a step of the proof of Tan--Zhu (arXiv:2611.23762v1, Theorem 1.2) with the
statement there it corresponds to; changed steps are shaded and name the lemma of this paper.
Run: python3 make_fig1.py  (writes fig1.tex next to this file).
"""
import os

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

# (key, column, row, text, changed?, dashed?)
NODES = [
    ("pe", 0, 0, r"Hypothesis PE$(p,s)$\\(input; Prop.~\ref{prop:pe-input})", False, True),
    ("occ", 1, 0, r"simple expanding covers\\TZ L.~3.23--3.25\\$\to$ Prop.~\ref{prop:occupancy}", True, False),
    ("mod", 2, 0, r"coprime degrees\\TZ (14) $\to$ Lem.~\ref{lem:moduli}", True, False),
    ("rob", 0, 1, r"local robustness\\DLV L.~5.13, P.~5.14", False, False),
    ("frob", 2, 1, r"polynomial\\representatives, TZ L.~3.32\\$\to$ Lem.~\ref{lem:frobenius}", True, False),
    ("rank", 3, 1, r"dual functionals\\TZ L.~4.31 $\to$ Lem.~\ref{lem:rank}", True, False),
    ("dist", 0, 2, r"distance $N/(\log N)^{s-1}$\\TZ T.~5.3 $\to$ Lem.~\ref{lem:dlv}", True, False),
    ("sel", 2, 2, r"accepted characters\\TZ L.~3.34 ($2stD$ shifts)", True, False),
    ("sign", 1, 3, r"cocycles, cup product\\TZ \S4 $\to$ Lem.~\ref{lem:signs}", True, False),
    ("four", 2, 3, r"Fourier, quotient by $K$\\TZ L.~4.24, 4.28\\$\to$ Lem.~\ref{lem:fourier}", True, False),
    ("sub", 2, 4, r"$s$-linear form, subrank\\TZ T.~4.27, eq.~\eqref{eq:subrank}", False, False),
    ("trace", 1, 4, r"$\mathbb{F}_p$-qudits, gate layer\\TZ \S6 $\to$ Lem.~\ref{lem:trace}", True, False),
    ("main", 0, 4, r"Theorem~\ref{thm:main}", False, False),
]
# (from, to, path operator): "--" straight, "|-" vertical then horizontal
EDGES = [("pe", "rob", "--"), ("rob", "dist", "--"), ("occ", "dist", "--"), ("occ", "rank", "--"),
         ("mod", "frob", "--"), ("frob", "sel", "--"), ("sel", "sign", "--"), ("sel", "four", "--"),
         ("sign", "sub", "--"), ("four", "sub", "--"), ("rank", "sub", "|-"), ("sub", "trace", "--"),
         ("trace", "main", "--"), ("dist", "main", "--")]

keys = {k for k, *_ in NODES}
assert all(a in keys and b in keys and op in ("--", "|-") for a, b, op in EDGES)
assert len(keys) == len(NODES)

lines = [r"\begin{tikzpicture}[x=4.05cm,y=1.75cm,font=\scriptsize,",
         r"  box/.style={draw,align=center,rounded corners=2pt,inner sep=2.5pt,text width=3.35cm},",
         r"  chg/.style={box,fill=black!12,line width=0.7pt},",
         r"  inp/.style={box,dashed},",
         r"  arr/.style={-{Latex[length=1.6mm]},black!70}]"]
for k, c, r, txt, changed, dashed in NODES:
    style = "inp" if dashed else ("chg" if changed else "box")
    lines.append(rf"\node[{style}] ({k}) at ({c},{-r}) {{{txt}}};")
for a, b, op in EDGES:
    lines.append(rf"\draw[arr] ({a}) {op} ({b});")
lines.append(r"\end{tikzpicture}")
out = os.path.join(os.path.dirname(os.path.abspath(__file__)), "fig1.tex")
with open(out, "w", encoding="utf-8") as fh:
    fh.write("\n".join(lines) + "\n")
print(f"fig1: {len(NODES)} nodes, {len(EDGES)} edges written")
