"""Independent check of the 72-line lower-bound witness for N(19) >= 72.

Reads only the authors' file Asche72_integer_vectors.txt (72 integer vectors in Z^24). That file is NOT
shipped here (no open licence); it is read from an upstream checkout and its SHA-256 is compared with the
hash of the file we audited, see upstream_inputs.py. Without the checkout the script prints SKIPPED and
exits 77 (= not run).

Checks, in exact integer / Fraction arithmetic:
  * all squared norms equal, all off-diagonal inner products = +-(norm/5)  (cosine 1/5),
  * the 72 lines are distinct (no inner product equal to +-norm),
  * exact rank of the 72x24 integer matrix over Q is 19 (so the lines live in R^19),
  * the Gram matrix is PSD (automatic, it is a Gram matrix of real vectors; we also
    check the exact characteristic structure: rank 19 Gram => 53-dim kernel).

Usage: python lower_bound.py [--upstream DIR]
Exit status: 0 pass; 1 fail; 77 skipped because the upstream file is absent.
"""
import argparse
import sys
from fractions import Fraction

import upstream_inputs as ui


def rank_Q(rows):
    M = [[Fraction(x) for x in r] for r in rows]
    nr, nc = len(M), len(M[0])
    rk = 0
    for c in range(nc):
        piv = next((i for i in range(rk, nr) if M[i][c] != 0), None)
        if piv is None:
            continue
        M[rk], M[piv] = M[piv], M[rk]
        for i in range(nr):
            if i != rk and M[i][c] != 0:
                f = M[i][c] / M[rk][c]
                M[i] = [a - f * b for a, b in zip(M[i], M[rk])]
        rk += 1
    return rk


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--upstream", default=None, help="path of the authors' repository checkout (see upstream_inputs.py)")
    a = ap.parse_args(argv)
    name = "Asche72_integer_vectors.txt"
    try:
        with ui.upstream_files([name], a.upstream) as paths:
            text = paths[name].read_text()
    except ui.UpstreamMissing as e:
        print(f"SKIPPED: lower-bound witness check NOT RUN: {e}")
        print("LOWER BOUND WITNESS NOT RUN")
        return ui.SKIP_EXIT
    except ui.UpstreamMismatch as e:
        print(f"FAIL upstream input is not the audited file: {e}")
        print("LOWER BOUND WITNESS FAIL")
        return 1
    V = [list(map(int, l.split())) for l in text.split("\n") if l.strip()]
    ok = True
    n = len(V)
    print("vectors:", n, "ambient length:", len(V[0]))
    ok &= n == 72
    G = [[sum(a * b for a, b in zip(u, v)) for v in V] for u in V]
    norms = {G[i][i] for i in range(n)}
    off = {G[i][j] for i in range(n) for j in range(n) if i != j}
    print("squared norms:", norms, "off-diagonal values:", sorted(off))
    ok &= len(norms) == 1
    N = norms.pop()
    ok &= off == {N // 5, -N // 5} and N % 5 == 0
    print("cosine = %s" % Fraction(max(off), N))
    ok &= Fraction(max(off), N) == Fraction(1, 5)
    rV = rank_Q(V)
    rG = rank_Q(G)
    print("exact rank over Q of vectors:", rV, " of Gram:", rG)
    ok &= rV == 19 and rG == 19
    # PSD: Gram of real vectors; additionally verify via exact LDL^T on Fractions (all pivots >= 0)
    M = [[Fraction(x) for x in r] for r in G]
    psd = True
    for k in range(n):
        p = M[k][k]
        if p < 0:
            psd = False
            break
        if p == 0:
            if any(M[k][j] != 0 for j in range(k, n)):
                psd = False
                break
            continue
        for i in range(k + 1, n):
            if M[i][k] != 0:
                f = M[i][k] / p
                for j in range(k, n):
                    M[i][j] -= f * M[k][j]
    print("exact LDL^T PSD check:", psd)
    ok &= psd
    print("LOWER BOUND WITNESS", "PASS" if ok else "FAIL")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
