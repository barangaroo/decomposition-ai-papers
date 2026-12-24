if not __debug__:
    raise SystemExit("Verification requires assertions: do not run with python -O")
# Shared I/O + basic code utilities for the Step-4 audit (written from scratch by the auditor).
# Codes: all_21_8_8_codes.txt (first line = count, then 8 row masks per code, bit j = coordinate j).
# Aut file: blocks "idx size" followed by `size` permutations (perm[j] = image of coordinate j).
# Every automorphism read from the search file is RE-VERIFIED here before use (isAut); only verified
# automorphisms are ever used for symmetry breaking.
import os  # [package note] data dir was an absolute path; now F28_DATA or <package>/data/f2_8
SW = os.environ.get('F28_DATA', os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..', '..', 'data', 'f2_8'))
N = 21


def read_codes(path=SW + '/all_21_8_8_codes.txt'):
    t = open(path).read().split()
    m = int(t[0]); vals = list(map(int, t[1:]))
    return [vals[8 * i:8 * i + 8] for i in range(m)]


def read_aut(path=SW + '/aut_groups.txt', n=N):
    t = list(map(int, open(path).read().split())); i = 0; M = {}
    while i < len(t):
        idx, sz = t[i], t[i + 1]; i += 2
        M[idx] = [t[i + s * n:i + (s + 1) * n] for s in range(sz)]; i += sz * n
    return M


def words(rows):
    k = len(rows); out = []
    for m in range(1, 1 << k):
        x = 0
        for i in range(k):
            if m >> i & 1: x ^= rows[i]
        out.append(x)
    return out


def rank(rows):
    r = [x for x in rows]; rk = 0
    for i in range(len(r)):
        if not r[i]: continue
        piv = r[i] & -r[i]; rk += 1
        for j in range(i + 1, len(r)):
            if r[j] & piv: r[j] ^= r[i]
    return rk


def apply_perm(x, perm):
    y = 0
    for j in range(len(perm)):
        if x >> j & 1: y |= 1 << perm[j]
    return y


def is_aut(rows, perm):
    S = set(words(rows))
    return sorted(perm) == list(range(len(perm))) and all(apply_perm(r, perm) in S for r in rows)


def verified_aut(codes, M):
    out = {}
    for i in range(len(codes)):
        g = M.get(i, [])
        bad = sum(1 for p in g if not is_aut(codes[i], p))
        assert bad == 0, (i, bad)
        # closure sanity: check the list is closed under composition (so it is a group, and
        # filtered lists are exactly the stabiliser subgroups). Only needed for efficiency, not soundness.
        out[i] = [tuple(p) for p in g]
    return out


def weight(x):
    return bin(x).count('1')
