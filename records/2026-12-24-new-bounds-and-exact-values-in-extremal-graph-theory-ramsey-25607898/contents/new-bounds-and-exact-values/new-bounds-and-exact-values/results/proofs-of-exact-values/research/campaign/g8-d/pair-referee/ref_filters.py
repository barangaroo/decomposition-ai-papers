#!/usr/bin/env python3
"""F1, F2 (g8-b's code) and the lemma and F3 inequalities, evaluated directly on generated girth-8 graphs. ref_filters.py G8B_DIR SEEDS"""
import sys, random
from ref_encoder import graphs, transpose, good
sys.path.insert(0, sys.argv[1]); import pairs as PR
k = bad = tight = 0
for seed in range(int(sys.argv[2])):
    for nm, M0, n0 in graphs(random.Random(1000 + seed), True):
        for M, n in ((M0, n0), (transpose(M0, n0), len(M0))):
            m = len(M); r = [bin(x).count("1") for x in M]; c = [bin(x).count("1") for x in transpose(M, n)]; e = sum(r)
            for i in range(m):                        # the lemma itself, from the matrix
                s = sum(r[q] - 1 for q in range(m) if q != i and M[q] & M[i]); k += 1; bad += s > n - r[i]; tight += s == n - r[i]
            if min(r) and min(c):
                R, D = sorted(r, reverse=True), sorted(c, reverse=True); k += 3
                bad += (not PR.f1(R, D)) + (not PR.f1(D, R)) + (not PR.f2(R, D, e))
            ro = sorted(range(m), key=lambda i: r[i]); co = sorted(range(n), key=lambda j: c[j])
            for s in range(5):
                for t in range(5):
                    left = sum(bin(M[i] & ~sum(1 << j for j in co[:t])).count("1") for i in ro[s:]); k += 1
                    bad += left < e - sum(r[i] for i in ro[:s]) - sum(c[j] for j in co[:t])
print("filters: checks %d, violations %d, lemma met with equality %d times" % (k, bad, tight))
