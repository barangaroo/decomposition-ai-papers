#!/usr/bin/env python3
"""Independent checks of the three certificates in data/ (Python standard library, exact arithmetic).

This script is not part of the Lean proof. It checks, outside Lean, the facts about the data that
the note states in words:
  1. each certificate is byte-identical to the one in the published archive (SHA-256 below);
  2. the number of colours k equals the index [Z^n : S Z^n] = |det S|;
  3. the colouring map phi(z) = (row_i . z mod m_i)_i kills every column of S, and prod m_i = k,
     so phi induces a bijection Z^n / S Z^n -> prod Z/m_i (the kernel of phi contains S Z^n and both
     groups have k elements once phi is onto, which is checked by counting the image on a box);
  4. the number of listed Voronoi vertices, and that 4|w|^2 < 1 for every listed vertex w
     (the step that bounds the cell diameter below 1);
  5. the numbers of facet vectors and of separation records.
Every PASS comes from an assert. Refuses to run under python -O.
Run from the archive root or from verify/:  python3 verify/check_data.py
"""
import hashlib
import json
import sys
from fractions import Fraction as F
from itertools import product
from pathlib import Path

if not __debug__:
    sys.exit("Verification requires assertions (do not run with python -O)")

ROOT = Path(__file__).resolve().parent.parent
# SHA-256 of data/certificate.json in the published archives:
#   r5: doi:10.5281/zenodo.24521413 (v2), r6: doi:10.5281/zenodo.24521608 (v1.2), r7: doi:10.5281/zenodo.24523816 (v1)
EXPECTED = {
    "r5-124": dict(sha="8d8214e59df787c6864b7696132a0cebfec6d7baf43ba41f2eec315f40f6d238", n=5, k=124,
                   verts=720, facets=62, seps=40),
    "r6-320": dict(sha="76bcece58c7acfe0720606cdf709855bcc1083bdd3a2057b53f8705c7f702559", n=6, k=320,
                   verts=5040, facets=126, seps=60),
    "r7-832": dict(sha="e81196033278e2cea144b42182d5d1b95b6a0f8582d4313d108e230e96449f81", n=7, k=832,
                   verts=40320, facets=254, seps=112),
}


def det_int(M):
    """Exact determinant by fraction-free Gaussian elimination (Bareiss)."""
    A = [list(map(int, r)) for r in M]
    n = len(A)
    sign, prev = 1, 1
    for k in range(n - 1):
        if A[k][k] == 0:
            for i in range(k + 1, n):
                if A[i][k] != 0:
                    A[k], A[i] = A[i], A[k]
                    sign = -sign
                    break
            else:
                return 0
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                num = A[i][j] * A[k][k] - A[i][k] * A[k][j]
                assert num % prev == 0
                A[i][j] = num // prev
        prev = A[k][k]
    return sign * A[n - 1][n - 1]


def check(name, e):
    path = ROOT / "data" / name / "certificate.json"
    raw = path.read_bytes()
    sha = hashlib.sha256(raw).hexdigest()
    assert sha == e["sha"], f"{name}: SHA-256 {sha} differs from the published certificate"
    c = json.loads(raw)
    n, k = e["n"], e["k"]
    assert len(c["L"]) == n and all(len(r) == n for r in c["L"]), f"{name}: dimension"
    assert c.get("d", n) == n and c.get("k", k) == k, f"{name}: header d/k"
    S = c["S"]
    assert len(S) == n and all(len(r) == n for r in S)
    detS = det_int(S)
    assert abs(detS) == k, f"{name}: |det S| = {abs(detS)} != {k}"
    cm = c["coloring_map"]
    mods, rows = cm["moduli"], cm["rows"]
    prod_m = 1
    for m in mods:
        prod_m *= m
    assert prod_m == k, f"{name}: product of moduli {prod_m} != {k}"
    # columns of S lie in ker phi
    for j in range(n):
        col = [S[i][j] for i in range(n)]
        for r, m in zip(rows, mods):
            assert sum(a * b for a, b in zip(r, col)) % m == 0, f"{name}: column {j} of S not in ker phi"
    # phi is onto: its image on the box {0..M-1}^n with M = max modulus has k elements
    M = max(mods)
    img = set()
    for z in product(range(M), repeat=n):
        img.add(tuple(sum(a * b for a, b in zip(r, z)) % m for r, m in zip(rows, mods)))
        if len(img) == k:
            break
    assert len(img) == k, f"{name}: phi not onto ({len(img)} values)"
    V = c["vertices"]
    assert len(V) == e["verts"], f"{name}: {len(V)} vertices"
    worst = max(sum(F(x) ** 2 for x in w) for w in V)
    assert 4 * worst < 1, f"{name}: 4|w|^2 = {4 * worst} >= 1"
    assert len(c["facet_vectors_z"]) == e["facets"], f"{name}: facet count"
    assert len(c["separations"]) == e["seps"], f"{name}: separation count"
    print(f"{name}: sha256 OK; |det S| = {k} = k; phi onto prod Z/m = {mods}, S Z^{n} in ker phi; "
          f"{len(V)} vertices, max 4|w|^2 = {float(4 * worst):.6f} < 1; {e['facets']} facet vectors, "
          f"{e['seps']} separations")
    return float(4 * worst)


if __name__ == "__main__":
    for name, e in EXPECTED.items():
        check(name, e)
    print("DATA CHECK OK: 3 certificates")
