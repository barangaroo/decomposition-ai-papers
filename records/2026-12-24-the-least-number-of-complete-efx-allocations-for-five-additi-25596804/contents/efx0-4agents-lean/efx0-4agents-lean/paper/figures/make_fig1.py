#!/usr/bin/env python3
"""Write fig1.tex: the 5 x 7 profile, with the forced owner of each good shaded and good 4 marked."""
import json
from pathlib import Path

if not __debug__:
    raise SystemExit("Verification requires assertions; do not run with python -O")

here = Path(__file__).resolve().parent
cands = [here.parents[1] / "data" / "five_seven.json",  # inside the archive: paper/figures -> root
         here.parents[1] / "pkgsrc" / "efx0-4agents-lean" / "data" / "five_seven.json"]
d = json.loads(next(c for c in cands if c.exists()).read_text())
V = d["V"]
owner = {0: 0, 1: 2, 2: 3, 4: 1, 5: 1, 6: 4}  # good (0-based) -> agent (0-based), from the survivors
surv = [tuple(o - 1 for o in a) for a in d["surviving_allocations_owner_of_each_good_1based"]]
for a in surv:
    assert all(a[g] == i for g, i in owner.items())
assert sorted(a[3] for a in surv) == [0, 1, 2, 3, 4]
L = [r"\begin{tikzpicture}[x=1.05cm,y=0.62cm,font=\small]"]
L.append(r"\node[anchor=east] at (0.45,0.9) {good};")
for g in range(7):
    L.append(rf"\node at ({g + 1},0.9) {{{g + 1}}};")
for i in range(5):
    y = -i
    L.append(rf"\node[anchor=east] at (0.45,{y}) {{agent {i + 1}}};")
    for g in range(7):
        if owner.get(g) == i:
            L.append(rf"\fill[gray!45] ({g + 0.55},{y - 0.45}) rectangle ({g + 1.45},{y + 0.45});")
        elif g == 3:
            L.append(rf"\fill[gray!12] ({g + 0.55},{y - 0.45}) rectangle ({g + 1.45},{y + 0.45});")
        L.append(rf"\draw[gray!70] ({g + 0.55},{y - 0.45}) rectangle ({g + 1.45},{y + 0.45});")
        L.append(rf"\node at ({g + 1},{y}) {{{V[i][g]}}};")
L.append(r"\draw[thick] (3.55,-4.45) rectangle (4.45,0.45);")
L.append(r"\node[anchor=north,align=center] at (4,-4.6) {any agent};")
L.append(r"\end{tikzpicture}")
(here / "fig1.tex").write_text("\n".join(L) + "\n")
print("fig1.tex written")
