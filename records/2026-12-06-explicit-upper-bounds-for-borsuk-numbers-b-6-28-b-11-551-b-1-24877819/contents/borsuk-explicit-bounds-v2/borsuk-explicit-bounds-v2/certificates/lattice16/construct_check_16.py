#!/usr/bin/env python3 -I
"""Exact check (stdlib only) that a certificate's Gram matrix is L_{n,m}(c) = Z^n + Z(1/m)1 with
quadratic form Q(x) = |x|^2 + c (sum x)^2, in the basis e_1..e_{n-1}, (1/m)1.
Usage: construct_check_16.py CERT n m c"""
import json, sys
from fractions import Fraction as F
path, n, m, c = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), F(sys.argv[4])
D = json.load(open(path))
cols = [[F(int(i == j)) for i in range(n)] for j in range(n - 1)] + [[F(1, m)] * n]
ip = lambda u, v: sum(a * b for a, b in zip(u, v)) + c * sum(u) * sum(v)
G = [[ip(cols[i], cols[j]) for j in range(n)] for i in range(n)]
Gc = [[F(x, D['G_den']) for x in row] for row in D['G_num']]
assert D['dim'] == n and G == Gc, "Gram mismatch"
# the basis generates Z^n + Z(1/m)1: e_n = m*(1/m)1 - sum_{i<n} e_i, so it contains Z^n and (1/m)1; conversely each
# basis vector lies in Z^n + Z(1/m)1.  det of basis matrix = 1/m, so det Gram = det(I+cJ)/m^2 = (1+nc)/m^2.
print("construct_check OK: Gram(cert) == L_{%d,%d}(%s);  det G = (1+nc)/m^2 = %s" % (n, m, c, (1 + n * c) / m ** 2))
