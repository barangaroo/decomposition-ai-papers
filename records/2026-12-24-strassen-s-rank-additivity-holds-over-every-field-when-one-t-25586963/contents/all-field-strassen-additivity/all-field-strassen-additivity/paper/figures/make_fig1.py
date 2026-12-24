#!/usr/bin/env python3
"""Write fig1.tex: the logical dependencies among the statements of the paper (version 2).

The figure is a diagram, not data. Each edge "A -> B" means that the proof of B uses A.
Solid boxes and arrows are the proofs of version 2. Dashed boxes and arrows are the two inputs
that version 1 used and version 2 removes. The script asserts that every edge joins two
declared nodes and that no edge of version 2 starts at a removed node.
"""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization (do not pass -O).")

from pathlib import Path

# name: (x, y, label, removed)
NODES = {
    "P2":   (3.4, 6.0, r"Prop.~2\\ $a\times b\times 2$ pencils", False),
    "L45":  (6.8, 6.0, r"Lemmas 4a--5d\\ (Lean)", False),
    "L316": (0.0, 6.0, r"[4, Lemma 3.16]\\ (no digestion)", False),
    "L10":  (10.6, 6.0, r"Lemmas 10a--10c\\ (Lean)", False),
    "T3":   (0.0, 4.3, r"Thm.~3\\ $(1,2)$-hook additivity", False),
    "T6":   (5.0, 4.3, r"Thm.~6\\ $R\le a+3$ on $a\times3\times3$", False),
    "T10":  (10.6, 4.3, r"Thm.~10\\ $R_{\mathbb F_2}(\mathbb F_2[x]/(x^4))=8$", False),
    "T71":  (3.0, 2.6, r"Thm.~7(1)\\ $a\times3\times3$ additivity", False),
    "ROD":  (6.2, 2.6, r"[14, Thm.~3]\\ gap bound, no digestion", False),
    "L9":   (8.9, 2.6, r"Lemmas 9a--9d\\ arithmetic (Lean)", False),
    "T72":  (0.6, 0.9, r"Thm.~7(2)\\ rank $\le 6$ additivity", False),
    "T9":   (6.0, 0.9, r"Thm.~9\\ excess, rank and $d$ criteria", False),
    "C11":  (10.2, 0.9, r"Cor.~11\\ ranks 16, 15, 14; $M_{\langle2,2,2\rangle}$", False),
    "OLD1": (6.0, -0.7, r"v1, step 3: one-element digestion\\ {[15, Cor.~6.3.5]}, removed", True),
    "OLD2": (0.6, -0.7, r"v1: [4, Thm.~4.17] (via Lemma 4.15),\\ removed", True),
}

# (from, to, removed)
EDGES = [
    ("P2", "T6", False), ("L45", "T6", False), ("P2", "T3", False), ("L316", "T3", False),
    ("T6", "T71", False), ("P2", "T71", False), ("T6", "ROD", False), ("L10", "T10", False),
    ("ROD", "T9", False), ("T71", "T9", False), ("L9", "T9", False),
    ("ROD", "T72", False), ("T71", "T72", False), ("T3", "T72", False),
    ("T9", "C11", False), ("T10", "C11", False),
    ("OLD1", "T9", True), ("OLD2", "T72", True),
]

for a, b, removed in EDGES:
    assert a in NODES and b in NODES, (a, b)
    if not removed:
        assert not NODES[a][3] and not NODES[b][3], (a, b)
    else:
        assert NODES[a][3], (a, b)
assert len({(a, b) for a, b, _ in EDGES}) == len(EDGES)

out = [
    r"\tikzset{st/.style={draw, rounded corners=2pt, align=center, inner sep=2.5pt, font=\scriptsize, minimum width=2.9cm},",
    r"  old/.style={st, dashed, text=black!70},",
    r"  dep/.style={-{Stealth[length=4pt]}, semithick},",
    r"  olddep/.style={-{Stealth[length=4pt]}, semithick, dashed, black!60}}",
]
for name, (x, y, label, removed) in NODES.items():
    style = "old" if removed else "st"
    out.append(rf"\node[{style}] ({name}) at ({x:.2f},{y:.2f}) {{{label}}};")
for a, b, removed in EDGES:
    style = "olddep" if removed else "dep"
    out.append(rf"\draw[{style}] ({a}) -- ({b});")

Path(__file__).with_name("fig1.tex").write_text("\n".join(out) + "\n", encoding="utf-8")
print(f"fig1.tex: {len(NODES)} nodes, {len(EDGES)} edges "
      f"({sum(1 for e in EDGES if e[2])} removed in version 2)")
