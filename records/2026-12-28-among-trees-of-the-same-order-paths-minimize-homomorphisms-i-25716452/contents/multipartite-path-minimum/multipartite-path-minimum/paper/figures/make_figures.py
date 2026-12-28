"""Draw Figure 1 (proof map) as a standalone TikZ file.

Run from anywhere: python3 make_figures.py  (writes fig1_proofmap.tex next to this file;
`tectonic fig1_proofmap.tex` turns it into fig1_proofmap.pdf).
The numbers of polynomial tests in the boxes are copied from the verifier logs (logs/three_signs.log,
four_signs.log, certify5.log, certify6.log, groups.log); the verifiers assert them.
"""
from pathlib import Path

if not __debug__:
    raise SystemExit("Assertions required. Rerun without -O.")

HERE = Path(__file__).resolve().parent

TESTS = {"three": 137, "four": 2910, "five": 764, "six": 1625, "grouped": 2254}
assert TESTS["grouped"] == 2 * (82 + 281 + 764)
assert TESTS["five"] == 7 + 200 + 157 + 400 and TESTS["six"] == 8 + 450 + 267 + 900

# name: (x, y, text, computational)
NODES = {
    "t3": (0.0, 0.0, r"\textbf{Theorem 3}\\three colours\\%d tests" % TESTS["three"], True),
    "t5": (5.0, 0.0, r"\textbf{Theorem 5}\\spectral condition\\$\max a_i\le\lambda/2$, any $r$", False),
    "lem": (10.0, 0.0, r"\textbf{Lemmas 10--16}\\lightest colour, profiles,\\merge identity,\\smallest failure", False),
    "l17": (15.0, 0.0, r"\textbf{Lemma 17}\\variance bound, $r\ge5$", False),
    "t4": (2.5, -3.0, r"\textbf{Theorem 4}\\four colours\\%s tests" % format(TESTS["four"], ","), True),
    "t6": (12.5, -3.0, r"\textbf{Theorem 6}\\finite test for a\\given list, $r\ge5$", False),
    "l18": (17.5, -3.0, r"\textbf{Lemma 18}\\grouping equal weights", False),
    "t2": (5.0, -6.0, r"\textbf{Theorem 2}\\five or six colours\\%d + %s tests" % (TESTS["five"], format(TESTS["six"], ",")), True),
    "t1": (12.5, -6.0, r"\textbf{Theorem 1}\\at most four distinct\\weights, any $r\ge3$\\%s tests" % format(TESTS["grouped"], ","), True),
    "c7": (8.75, -9.0, r"\textbf{Corollary 7}\\the complete multipartite graphs\\of Theorems 1--5 are Hoffman--London", False),
}
EDGES = [("t3", "t4"), ("t5", "t4"), ("lem", "t4"), ("t5", "t6"), ("lem", "t6"), ("l17", "t6"),
         ("t4", "t2"), ("t6", "t2"), ("t4", "t1"), ("t6", "t1"), ("l18", "t1"),
         ("t2", "c7"), ("t1", "c7")]


def tikz():
    out = [r"\documentclass[border=3pt]{standalone}", r"\usepackage{tikz}", r"\usetikzlibrary{arrows.meta}",
           r"\begin{document}", r"\begin{tikzpicture}[x=1cm,y=1cm,font=\large,",
           r"  box/.style={draw,line width=0.8pt,align=center,rounded corners=2pt,inner sep=4pt,text width=4.3cm,fill=white},",
           r"  comp/.style={box,double,double distance=1.6pt},",
           r"  arr/.style={-{Stealth[length=2.6mm]},line width=0.7pt}]"]
    for name, (x, y, text, comp) in NODES.items():
        style = ("comp" if comp else "box") + (",text width=6.4cm" if name == "c7" else "")
        out.append(rf"\node[{style}] ({name}) at ({x:.2f},{y:.2f}) {{{text}}};")
    for a, b in EDGES:
        assert a in NODES and b in NODES
        out.append(rf"\draw[arr] ({a}) -- ({b});")
    # Theorem 5 -> Corollary 7, routed through the gap between Theorems 2 and 1.
    out.append(r"\draw[arr] (t5.south east) -- (8.6,-4.6) -- (c7.north);")
    out += [r"\end{tikzpicture}", r"\end{document}"]
    return "\n".join(out) + "\n"


if __name__ == "__main__":
    (HERE / "fig1_proofmap.tex").write_text(tikz(), encoding="utf-8")
    print("wrote fig1_proofmap.tex with", len(NODES), "boxes and", len(EDGES) + 1, "arrows")
