"""Evaluate Theorems 1 and 3 for n = 1..200 and print the first values (exact integers).
Checks: the two parametrisations of Theorem 1 agree; every deficit is a nonnegative integer;
the six side lengths of each hexagonal envelope are at least its deficit (Lemma 8);
and the counts are constant along inflation chains (Barequet-Ben-Shachar, EJC 2022) for p >= 9 (hexagonal) / p >= 7 (square)."""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")
import os as _os, sys as _sys
_sys.path.insert(0, _os.path.dirname(_os.path.abspath(__file__)))
from formulas import *

NMAX = 200
hb = hex_series(80)
sf = square_factors(80)
G6 = {n: hex_count(n, hb) for n in range(1, NMAX + 1)}
G4 = {n: square_count(n, sf) for n in range(1, NMAX + 1)}
for n in range(1, 81):
    assert hex_count_geometric(n) == G6[n], n
# side lengths of every contributing hexagonal envelope are >= deficit
for n in range(2, NMAX + 1):
    p = hex_p(n)
    for (u, v, z, s) in hex_envelopes(n):
        for w in (u, v, -u - v):
            for sgn in (1, -1):
                side = Fr(p, 6) - Fr(1, 2) - w + sgn * z
                assert side.denominator == 1 and side >= s, (n, u, v, z, s)
# square: k < min(W, H)/2 (deficit fits)
for n in range(2, NMAX + 1):
    for (W, Hs, eps, k, c) in square_rectangles(n):
        assert 2 * k < min(W, Hs), (n, W, Hs, k)
# inflation (Barequet-Ben-Shachar): count at n equals count at n + p + d/2 when n is not the last size of its step
def chk_inflation(pfun, d, G, pmin):
    checked = 0
    for n in range(1, NMAX + 1):
        p = pfun(n)
        m = n + p + d // 2
        if p >= pmin and m <= NMAX:
            assert pfun(m) == p + d, (n, m)
            assert G[m] == G[n], (n, m, G[n], G[m])
            checked += 1
    return checked
c6 = chk_inflation(hex_p, 6, G6, 9)
c4 = chk_inflation(square_p, 4, G4, 7)
print("n:  " + " ".join(str(n) for n in range(1, 31)))
print("G6: " + " ".join(str(G6[n]) for n in range(1, 31)))
print("G4: " + " ".join(str(G4[n]) for n in range(1, 31)))
print(f"G6(200) = {G6[200]}, G4(200) = {G4[200]}")
print(f"[counts] Theorems 1 and 3 evaluated for n=1..{NMAX}; both parametrisations of Theorem 1 agree for n<=80; "
      f"side and width bounds hold; inflation preserves counts in {c6}+{c4} cases")
