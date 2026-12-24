#!/usr/bin/env python3
"""Proposition 2: structure of the 325-word set S, and comparison with the product code P.

G is the group of maps of Z_9^4 that permute the four coordinates and then apply x -> s*x + t
(s = +-1, t in Z_9) in each coordinate; |G| = 24 * 18^4 = 2,519,424.  Every element of G maps
the strong power to itself.  P = {0,2,4,6} x L with L = {(a, b, 2a+4b mod 9)} is the product
code of size 4 * 81 = 324.

Checked here, by exhaustive computation:
 (a) the slice sizes |{w in S : w_i = x}| for every coordinate i and value x;
 (b) every word outside S is adjacent to at least one word of S (S is maximal); the number of
     outside words adjacent to exactly r words of S, and of P, for each r; and each word of S and
     of P is the only neighbour of at most one outside word;
 (c) the only element of G with g(S) = S is the identity; exactly 972 elements fix P;
 (d) the images of P under G are 2,592 sets, and S shares at most 35 words with each.

Usage: python3 check_structure.py.  Do not run with -O.
"""
import itertools
import json
import os

if not __debug__:
    raise SystemExit("AssertionError: this check relies on assertions; run without -O")

M, K = 9, 4
HERE = os.path.dirname(os.path.abspath(__file__))
DIHEDRAL = [(s, t) for s in (1, -1) for t in range(M)]

EXPECTED_SLICES = [
    [36, 38, 34, 39, 34, 34, 38, 34, 38],
    [36, 34, 38, 36, 38, 34, 36, 36, 37],
    [35, 40, 32, 40, 31, 39, 33, 38, 37],
    [38, 35, 38, 37, 36, 38, 33, 37, 33],
]
EXPECTED_PROFILE = {1: 10, 2: 627, 3: 1502, 4: 1696, 5: 1368, 6: 725, 7: 225, 8: 68, 9: 13, 10: 2}
EXPECTED_PROFILE_P = {1: 162, 2: 243, 3: 2916, 4: 972, 6: 1458, 8: 486}


def load():
    with open(os.path.join(HERE, "c9_power4_325.json"), encoding="utf-8") as f:
        d = json.load(f)
    words = [tuple(w) for w in d["words"]]
    assert d["m"] == M and d["k"] == K and d["N"] == len(words) == 325 == len(set(words))
    return words


def apply(g, w):
    perm, maps = g
    return tuple((maps[i][0] * w[perm[i]] + maps[i][1]) % M for i in range(len(perm)))


def stabiliser_size(words, dim):
    wset = set(words)
    count = 0
    for perm in itertools.permutations(range(dim)):
        for maps in itertools.product(DIHEDRAL, repeat=dim):
            g = (perm, maps)
            if all(apply(g, w) in wset for w in words):
                count += 1
    return count


def main():
    S = load()
    Sset = set(S)
    offsets = [o for o in itertools.product((-1, 0, 1), repeat=K) if any(o)]
    assert len(offsets) == 80
    # sanity: the offsets give exactly the strong-product neighbours
    for w in S[:5]:
        nb = {tuple((a + b) % M for a, b in zip(w, o)) for o in offsets}
        brute = {v for v in itertools.product(range(M), repeat=K)
                 if v != w and all((a - b) % M in (0, 1, M - 1) for a, b in zip(v, w))}
        assert nb == brute

    # (a) slices
    slices = [[sum(1 for w in S if w[i] == x) for x in range(M)] for i in range(K)]
    assert slices == EXPECTED_SLICES, slices
    for row in slices:
        assert sum(row) == 325
        assert all(row[x] + row[(x + 1) % M] <= 81 for x in range(M))
    print("(a) slice sizes:", "; ".join(" ".join(map(str, r)) for r in slices))

    # (b) neighbour profile of the outside words, and private neighbours (outside words with exactly
    # one neighbour in the code), for S and for the product code P
    def profile_of(code_set):
        prof, private_of = {}, {}
        for v in itertools.product(range(M), repeat=K):
            if v in code_set:
                continue
            nbrs = [u for u in (tuple((a + b) % M for a, b in zip(v, o)) for o in offsets) if u in code_set]
            prof[len(nbrs)] = prof.get(len(nbrs), 0) + 1
            if len(nbrs) == 1:
                private_of.setdefault(nbrs[0], []).append(v)
        return prof, private_of

    profile, privS = profile_of(Sset)
    assert 0 not in profile, "S is not maximal"
    assert sum(profile.values()) == M ** K - 325 == 6236
    assert profile == EXPECTED_PROFILE, profile
    assert sum(len(x) for x in privS.values()) == 10 and max(len(x) for x in privS.values()) == 1
    print("(b) outside words by number of neighbours in S:", dict(sorted(profile.items())))

    # (c) stabilisers in G
    A = (0, 2, 4, 6)
    L = [(a, b, (2 * a + 4 * b) % M) for a in range(M) for b in range(M)]
    P = [(x,) + c for x in A for c in L]
    assert len(set(P)) == 324
    for u, v in itertools.combinations(P, 2):
        assert any((a - b) % M not in (0, 1, M - 1) for a, b in zip(u, v))
    profP, privP = profile_of(set(P))
    assert profP == EXPECTED_PROFILE_P, profP
    assert sum(len(x) for x in privP.values()) == 162 and max(len(x) for x in privP.values()) == 1
    print("(b) outside words by number of neighbours in P:", dict(sorted(profP.items())))
    print("(b) each word of S and of P is the only neighbour of at most one outside word")
    stab_S = stabiliser_size(S, K)
    stab_P = stabiliser_size(P, K)
    assert stab_S == 1 and stab_P == 972, (stab_S, stab_P)
    order = 24 * 18 ** 4
    print("(c) elements of G fixing S: %d; fixing P: %d (|G| = %d)" % (stab_S, stab_P, order))

    # (d) images of P: choose the coordinate j carrying the image of A, an image of A under the
    # 18 maps of C_9, and an image of L under the 6 * 18^3 maps of the other three coordinates.
    A_images = {frozenset((s * x + t) % M for x in A) for s, t in DIHEDRAL}
    L_images = set()
    for perm in itertools.permutations(range(3)):
        for maps in itertools.product(DIHEDRAL, repeat=3):
            L_images.add(frozenset(apply((perm, maps), w) for w in L))
    assert len(A_images) == 9 and len(L_images) == 72
    n_images = K * len(A_images) * len(L_images)
    assert n_images * stab_P == order, "orbit-stabiliser mismatch"
    worst = 0
    hist = {}
    for j in range(K):
        for Ai in A_images:
            for Li in L_images:
                ov = sum(1 for w in S if w[j] in Ai and (w[:j] + w[j + 1:]) in Li)
                hist[ov] = hist.get(ov, 0) + 1
                worst = max(worst, ov)
    assert sum(hist.values()) == n_images == 2592
    assert worst == 35
    print("(d) %d images of P; largest intersection with S: %d words" % (n_images, worst))
    print("structure checks passed: slices, maximal with 10 private neighbours, trivial stabiliser, overlap <= 35")


if __name__ == "__main__":
    main()
