"""Task 1: lower bound N(20) >= 90, independently constructed and exactly verified.

Construction (Sec. 4.6 description, re-implemented on our own Golay/Leech build):
take the 276 Leech axes in w-perp, pick a weight-8 word O of the punctured Golay code and
a, b in O, and keep the heptads H with a,b not in H and |H cap O| = 2.
Verification is purely about the resulting integer matrix: Gram = 5I + S with S a
Seidel matrix (+-1 off the diagonal, 0 on it), PSD (exact LDL^T), exact rank 20.

A plain run writes nothing: if the witness files lines90_seidel.txt / lines90_vectors.txt are
present next to this script they are only compared with the freshly verified witness.
Run with --write to (re)create them.
"""
import argparse
import os
import sys
from fractions import Fraction

from common import check, dot, rank_int, ldl_psd_rank
from check_leech import leech_section, classify

HERE = os.path.dirname(os.path.abspath(__file__))


def log(*a):
    print(" ".join(str(x) for x in a), flush=True)


def main(argv=None):
    ap = argparse.ArgumentParser(description="Construct and verify 90 equiangular lines in R^20.")
    ap.add_argument("--write", action="store_true",
                    help="write lines90_seidel.txt and lines90_vectors.txt next to this script")
    args = ap.parse_args(argv)
    code, mins, pts, axes = leech_section()
    cl = classify(axes, code)
    heptads = [(c[1], c[2]) for c in cl if c[0] == "q"]
    ps = [c[2] for c in cl if c[0] == "p"]
    # weight-8 word of the punctured code = octad avoiding coordinate 0
    oct0 = next(c for c in code if bin(c).count("1") == 8 and not (c & 1))
    O = [i for i in range(24) if (oct0 >> i) & 1]
    a, b = O[0], O[1]
    log("O =", O, "a =", a, "b =", b)
    s1 = [V for H, V in heptads if a not in H]
    s2 = [V for H, V in heptads if a not in H and len(H & set(O)) == 2]
    s3 = [V for H, V in heptads if a not in H and b not in H and len(H & set(O)) == 2]
    counts = (276, len(s1), len(s2), len(s3))
    ranks = (rank_int([c[2] for c in cl]), rank_int(s1), rank_int(s2), rank_int(s3))
    log("nested section sizes", counts, "ranks", ranks)
    check(counts == (276, 176, 126, 90), "nested counts 276,176,126,90")
    check(ranks == (23, 22, 21, 20), "nested ranks 23,22,21,20")
    # heptad counts from the paper's incidence numbers
    hO2 = [H for H, _ in heptads if len(H & set(O)) == 2]
    check(len(hO2) == 168 and sum(1 for H in hO2 if a in H) == 42 and sum(1 for H in hO2 if b in H) == 42
          and sum(1 for H in hO2 if a in H and b in H) == 6, "168, 42, 42, 6")
    check({len(H & set(O)) for H, _ in heptads} == {0, 2, 4}, "|H cap O| in {0,2,4}")
    log("heptads meeting O in 2 points: 168; containing a: 42; b: 42; a and b: 6; 168-2*42+6 =", 168 - 84 + 6)
    # Gram matrix of the 90 representatives (V = 4v, so Gram = V V^T / 16)
    n = len(s3)
    G = [[Fraction(dot(s3[i], s3[j]), 16) for j in range(n)] for i in range(n)]
    for i in range(n):
        check(G[i][i] == 5, "diag 5")
        for j in range(n):
            if i != j:
                check(G[i][j] in (1, -1), "off-diagonal +-1")
    S = [[int(G[i][j]) if i != j else 0 for j in range(n)] for i in range(n)]
    psd, rk = ldl_psd_rank([[5 * (i == j) + S[i][j] for j in range(n)] for i in range(n)])
    log("90x90 matrix 5I+S (S Seidel): PSD =", psd, "; exact rank =", rk)
    check(psd and rk == 20, "PSD rank 20")
    check(rank_int([[5 * (i == j) + S[i][j] for j in range(n)] for i in range(n)]) == 20, "Bareiss rank 20")
    # Hence (1/5)(5I+S) is the Gram matrix of 90 unit vectors in R^20 with |cos| = 1/5.
    witness = {
        "lines90_seidel.txt":
            "# Seidel matrix S (90x90); 5I+S is PSD of rank 20 => 90 equiangular lines in R^20, cos 1/5\n"
            + "".join(" ".join("%d" % x for x in row) + "\n" for row in S),
        "lines90_vectors.txt":
            "# 90 integer vectors V in Z^24 (v = V/4, v.v = 5, |v.v'| = 1); span has rank 20\n"
            + "".join(" ".join("%d" % x for x in V) + "\n" for V in s3),
    }
    for name, text in witness.items():
        path = os.path.join(HERE, name)
        if args.write:
            with open(path, "w") as f:
                f.write(text)
            log("wrote", name)
        elif os.path.exists(path):
            with open(path) as f:
                check(f.read() == text, "stored %s differs from the verified witness; regenerate with --write" % name)
            log("stored", name, "is identical to the verified witness (compared, not written)")
        else:
            log(name, "is not present; run with --write to create it")
    log("LOWER BOUND VERIFIED: 90 equiangular lines in R^20 (cosine 1/5), exact arithmetic")
    return 0


if __name__ == "__main__":
    sys.exit(main())
