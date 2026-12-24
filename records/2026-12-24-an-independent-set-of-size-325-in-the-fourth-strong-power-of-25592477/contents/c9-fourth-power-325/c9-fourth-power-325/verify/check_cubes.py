#!/usr/bin/env python3
"""Theorem 1, second check: the words as a packing of cubes in the 9 x 9 x 9 x 9 torus (Lemma 1).

A word w of Z_9^4 is identified with the cube of 16 cells w + e, e in {0,1}^4 (mod 9), of the
discrete torus Z_9^4.  By Lemma 1 two distinct words are adjacent in the fourth strong power of
the 9-cycle exactly when their cubes share a cell.  This program counts, for each of the 6,561
cells, how many cubes cover it, and asserts that no cell is covered twice.  It shares no code
with check_pairs.py and never compares two words directly.

Usage: python3 check_cubes.py [certificate.json]   (default: c9_power4_325.json)
The last line is printed only after every assertion has held.  Do not run with -O.
"""
import json
import os
import sys

if not __debug__:
    raise SystemExit("AssertionError: this check relies on assertions; run without -O")

SIDE, DIM = 9, 4
CORNERS = [(a, b, c, d) for a in (0, 1) for b in (0, 1) for c in (0, 1) for d in (0, 1)]


def cell_index(x):
    """Mixed-radix index of a cell of the torus, coordinates reduced mod SIDE."""
    idx = 0
    for xi in x:
        idx = idx * SIDE + (xi % SIDE)
    return idx


def main():
    here = os.path.dirname(os.path.abspath(__file__))
    path = sys.argv[1] if len(sys.argv) > 1 else os.path.join(here, "c9_power4_325.json")
    with open(path, encoding="utf-8") as f:
        data = json.load(f)
    assert data["m"] == SIDE and data["k"] == DIM
    words = data["words"]
    assert data["N"] == len(words)
    cover = [0] * SIDE ** DIM
    corner_cells = set()
    for w in words:
        assert len(w) == DIM and all(type(x) is int and 0 <= x < SIDE for x in w), w
        ci = cell_index(w)
        assert ci not in corner_cells, "repeated word %r" % (w,)
        corner_cells.add(ci)
        for e in CORNERS:
            cover[cell_index([w[i] + e[i] for i in range(DIM)])] += 1
    n = len(words)
    assert sum(cover) == 16 * n
    assert max(cover) <= 1, "two cubes overlap"
    covered = sum(cover)
    assert n > 4 * 81, "not larger than the product code"
    print("%d cubes of 16 cells cover %d of the %d cells, each at most once" % (n, covered, SIDE ** DIM))
    print("independent set of size %d in the 4th strong power of C_9 (cube packing check)" % n)


if __name__ == "__main__":
    main()
