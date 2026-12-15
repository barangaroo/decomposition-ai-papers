#!/usr/bin/env python3
"""Exact checks supporting NOTES.md: (a) all 64 products r_i r_j r_l lie in [0,1);
(b) lambda gap estimate; (c) rigorous lower bound on Psi_128 is NOT claimed here."""
from fractions import Fraction as F
R = [F(1, 20), F(17, 20), F(2, 5), F(2, 5)]
zs = [a * b * c for a in R for b in R for c in R]
print("max z =", max(zs), float(max(zs)), "all in [0,1):", all(0 <= z < 1 for z in zs))
# tail bound: sum_{h>=33} z^h/h <= z^33 * sum_{h>=0} z^h = z^33/(1-z); actual looseness estimate
import math
zmax = float(max(zs))
tail = sum(zmax ** h / h for h in range(33, 5000))
print("zmax tail (estimate)", tail, "bound", zmax ** 33 / (1 - zmax))
