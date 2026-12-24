#!/usr/bin/env python3
"""Theorem 1, first check: compare every pair of words with the definition of the strong product.

Two distinct words u, v of Z_9^4 are adjacent in the fourth strong power of the 9-cycle
when (u_i - v_i) mod 9 lies in {0, 1, 8} for every coordinate i.  The certificate is an
independent set when the words are distinct and every pair has a coordinate i with
(u_i - v_i) mod 9 in {2, ..., 7}.  This program tests all 52,650 pairs directly.

Usage: python3 check_pairs.py [certificate.json]   (default: c9_power4_325.json)
The last line is printed only after every assertion has held.  Do not run with -O.
"""
import json
import os
import sys

if not __debug__:
    raise SystemExit("AssertionError: this check relies on assertions; run without -O")

M, K = 9, 4


def adjacent(u, v):
    """Adjacency in the strong power: distinct, and every coordinate differs by 0 or +-1 mod M."""
    return u != v and all((a - b) % M in (0, 1, M - 1) for a, b in zip(u, v))


def load(path):
    with open(path, encoding="utf-8") as f:
        data = json.load(f)
    assert data["m"] == M and data["k"] == K, "wrong graph"
    words = data["words"]
    assert isinstance(words, list) and data["N"] == len(words), "N does not match the number of words"
    for w in words:
        assert isinstance(w, list) and len(w) == K, "word of wrong length: %r" % (w,)
        for x in w:
            assert type(x) is int and 0 <= x < M, "coordinate out of range: %r" % (w,)
    return [tuple(w) for w in words]


def main():
    here = os.path.dirname(os.path.abspath(__file__))
    path = sys.argv[1] if len(sys.argv) > 1 else os.path.join(here, "c9_power4_325.json")
    words = load(path)
    n = len(words)
    assert len(set(words)) == n, "repeated word"
    pairs = 0
    for i in range(n):
        for j in range(i + 1, n):
            assert not adjacent(words[i], words[j]), "confusable pair %r %r" % (words[i], words[j])
            pairs += 1
    assert pairs == n * (n - 1) // 2
    assert n > 4 * 81, "not larger than the product code"
    print("checked %d pairs: no two of the %d words are adjacent" % (pairs, n))
    print("independent set of size %d in the 4th strong power of C_9 (pairwise check)" % n)


if __name__ == "__main__":
    main()
