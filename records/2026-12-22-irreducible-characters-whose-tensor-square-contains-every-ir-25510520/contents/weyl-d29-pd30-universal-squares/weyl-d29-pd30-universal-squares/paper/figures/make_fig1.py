"""Draw Figure 1 (TikZ) from the exact witness partitions: for each pair (alpha, beta) the diagram of beta,
with the cells of alpha white, the cells of beta minus alpha hatched, and main-diagonal cells marked by a dot.
Asserts alpha is contained in beta. Writes fig1.tex. Standard-library Python."""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

WITNESSES = [
    (r"$D_{29}$ (a)", (6, 3, 2, 1, 1, 1), (6, 3, 3, 1, 1, 1)),
    (r"$D_{29}$ (b)", (5, 4, 2, 2, 1), (5, 4, 3, 2, 1)),
    (r"$PD_{30}$ (a)", (5, 4, 2, 2, 1), (6, 4, 2, 2, 1, 1)),
    (r"$PD_{30}$ (b)", (5, 4, 2, 2, 1), (5, 5, 2, 2, 2)),
    (r"$PD_{30}$ (c)", (6, 3, 2, 1, 1, 1), (6, 4, 2, 2, 1, 1)),
]
U = 0.32  # cm per cell


def cells(lam):
    return {(r, c) for r, row in enumerate(lam) for c in range(row)}


out = [r"\begin{tikzpicture}[x=%.2fcm,y=%.2fcm]" % (U, U)]
x0 = 0
ylab = -max(len(be) for _, _, be in WITNESSES) - 0.4  # one baseline for all labels
for label, al, be in WITNESSES:
    A, B = cells(al), cells(be)
    assert A < B, (al, be)
    for (r, c) in sorted(B):
        style = "draw" if (r, c) in A else "draw, pattern=north east lines"
        out.append(r"\path[%s] (%d,%d) rectangle (%d,%d);" % (style, x0 + c, -r, x0 + c + 1, -r - 1))
        if r == c:
            assert isinstance(x0, int)
            out.append(r"\fill (%.1f,%.1f) circle (0.09);" % (x0 + c + 0.5, -r - 0.5))
    out.append(r"\node[anchor=north, align=center, font=\footnotesize] at (%.1f,%.1f) {%s\\$|\alpha|=%d$, $|\beta|=%d$};"
               % (x0 + max(be) / 2, ylab, label, sum(al), sum(be)))
    x0 += max(be) + 4  # integer offsets keep cells and dots aligned
out.append(r"\end{tikzpicture}")
open("fig1.tex", "w").write("\n".join(out) + "\n")
print(f"fig1.tex: {len(WITNESSES)} diagrams")
