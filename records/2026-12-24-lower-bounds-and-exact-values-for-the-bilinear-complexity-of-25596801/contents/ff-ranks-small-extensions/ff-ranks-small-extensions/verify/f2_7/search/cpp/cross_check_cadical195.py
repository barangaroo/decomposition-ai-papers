#!/usr/bin/env python3
"""
100% independent cross-check of ALL 35 lossless symmetry-broken sub-branches of
(C_A, C_A), (C_A, C_B), (C_B, C_B) using CaDiCaL195 (ZERO shared C++ code).
Checks that:
  - All 5 sub-branches of (A,A)_Br0 return SAT
  - All 30 sub-branches of (A,A)_Br1, (A,A)_Br2, (A,B)_Br0, (A,B)_Br1, (B,B)_Br0, (B,B)_Br1
    return UNSAT.
"""
if not __debug__:
    raise SystemExit("Verification requires assertions: do not run with python -O")
import time
from pysat.solvers import Cadical195

def popcnt(x): return bin(x).count('1')

def build_CA_CB():
    gens = [0] * 7
    gens[0] = 0xFFFF
    for b in range(4):
        gens[1 + b] = sum(1 << x for x in range(16) if (x >> b) & 1)
    f1 = (1 << 16) | (1 << 17)
    f2 = (1 << 16) | (1 << 18)
    for x in range(16):
        a0, a1, b0, b1 = x & 1, (x >> 1) & 1, (x >> 2) & 1, (x >> 3) & 1
        if (a0 & b0) ^ (a1 & b1): f1 |= (1 << x)
        if (a0 & b1) ^ (a1 & b0) ^ (a1 & b1): f2 |= (1 << x)
    gens[5], gens[6] = f1, f2

    def make_code(glist):
        b, p = [], []
        for g in glist:
            x = g
            for bi, pi in zip(b, p):
                if (x >> pi) & 1: x ^= bi
            if x:
                b.append(x); p.append((x & -x).bit_length() - 1)
        ord_idx = sorted(range(len(b)), key=lambda i: p[i])
        b = [b[i] for i in ord_idx]; p = [p[i] for i in ord_idx]
        for i in range(7):
            for j in range(7):
                if i != j and ((b[j] >> p[i]) & 1): b[j] ^= b[i]
        words = [0]
        for row in b: words += [w ^ row for w in words]
        fcs = [c for c in range(18) if c not in p]
        H = []
        for fc in fcs:
            h = 1 << fc
            for i, pv in enumerate(p):
                if (b[i] >> fc) & 1: h |= (1 << pv)
            H.append(h)
        dual = [0]
        for h in H: dual += [w ^ h for w in dual]
        return b, words, dual

    gA = [(g & 0xFFFF) | ((g >> 17) << 16) for g in gens]
    gB = [g >> 1 for g in gens]
    return make_code(gA), make_code(gB)

def check_subbranch_sat(C1, C2, seed, rmin_j, rgt_js):
    _, W1, D1 = C1
    _, W2, D2 = C2
    n = 18
    W7_1 = [[i for i in range(n) if (v >> i) & 1] for v in W1 if popcnt(v) == 7]
    W7_2 = [[i for i in range(n) if (v >> i) & 1] for v in W2 if popcnt(v) == 7]
    W8_1 = [[i for i in range(n) if (v >> i) & 1] for v in W1 if popcnt(v) == 8]
    W8_2 = [[i for i in range(n) if (v >> i) & 1] for v in W2 if popcnt(v) == 8]
    Dlow_1 = [[i for i in range(n) if (v >> i) & 1] for v in D1 if 1 <= popcnt(v) <= 7]
    Dlow_2 = [[i for i in range(n) if (v >> i) & 1] for v in D2 if 1 <= popcnt(v) <= 7]

    s = Cadical195()
    def xvar(i, j): return 1 + n * i + j
    off1 = 1 + n * n
    def zvar(uid, j): return off1 + n * uid + j
    off2 = off1 + n * len(W7_1)
    def zrev(vid, i): return off2 + n * vid + i

    for i in range(n):
        s.add_clause([xvar(i, j) for j in range(n)])
        for j1 in range(n):
            for j2 in range(j1 + 1, n): s.add_clause([-xvar(i, j1), -xvar(i, j2)])
    for j in range(n):
        s.add_clause([xvar(i, j) for i in range(n)])
        for i1 in range(n):
            for i2 in range(i1 + 1, n): s.add_clause([-xvar(i1, j), -xvar(i2, j)])

    for uid, bits in enumerate(W7_1):
        for j in range(n):
            zv = zvar(uid, j)
            for i in bits: s.add_clause([-xvar(i, j), zv])
        for db in Dlow_2: s.add_clause([-zvar(uid, j) for j in db])

    for vid, bits in enumerate(W7_2):
        for i in range(n):
            zv = zrev(vid, i)
            for j in bits: s.add_clause([-xvar(i, j), zv])
        for db in Dlow_1: s.add_clause([-zrev(vid, i) for i in db])

    for u in W8_1:
        for v in W8_2:
            s.add_clause([xvar(i, j) for i in u for j in v])

    for j, i in seed:
        s.add_clause([xvar(i, j)])

    # Add exact right regular-orbit symmetry break: sigma[rmin_j] < sigma[jj] for jj in rgt_js
    for jj in rgt_js:
        for i1 in range(n):
            for i2 in range(i1 + 1):  # forbid i2 <= i1
                s.add_clause([-xvar(i1, rmin_j), -xvar(i2, jj)])

    t0 = time.time()
    res = s.solve()
    dt = time.time() - t0
    s.delete()
    return res, dt

CA, CB = build_CA_CB()
cases = []
for img2 in [2, 3, 4, 8, 12]:
    cases.append(("(A,A)_Br0", CA, CA, [(16,16),(17,17),(0,0),(1,1),(2,img2)], 4, [5,6,7], True))
for img2 in [2, 3, 4, 8, 12]:
    cases.append(("(A,A)_Br1", CA, CA, [(16,0),(17,16),(0,17),(1,1),(2,img2)], 4, [5,6,7], False))
for img2 in [2, 3, 4, 8, 12]:
    cases.append(("(A,A)_Br2", CA, CA, [(16,0),(17,1),(0,16),(1,17),(2,img2)], 4, [5,6,7], False))
for img1 in [3, 4, 8, 12, 17]:
    cases.append(("(A,B)_Br0", CA, CB, [(15,0),(16,1),(17,2),(0,16),(1,img1)], 3, [4,5,6], False))
for img1 in [2, 3, 4, 8, 12]:
    cases.append(("(A,B)_Br1", CA, CB, [(15,0),(16,16),(17,17),(0,1),(1,img1)], 3, [4,5,6], False))
for img1 in [2, 3, 7, 11, 17]:
    cases.append(("(B,B)_Br0", CB, CB, [(15,0),(16,1),(17,15),(0,16),(1,img1)], 3, [4,5,6], False))
for img1 in [1, 2, 3, 7, 11]:
    cases.append(("(B,B)_Br1", CB, CB, [(15,15),(16,16),(17,17),(0,0),(1,img1)], 3, [4,5,6], False))

T0 = time.time()
for idx, (name, C1, C2, seed, rmin, rgt, expected) in enumerate(cases):
    res, dt = check_subbranch_sat(C1, C2, seed, rmin, rgt)
    status = "OK" if res == expected else "MISMATCH."
    print(f"[{idx+1:2d}/35] {name} seed={seed}: SAT={str(res):5s} (expected={str(expected):5s}) {dt:.3f}s [{status}]", flush=True)
    assert res == expected, f"Mismatch on {name} {seed}!"
print(f"\nALL 35/35 SUB-BRANCHES INDEPENDENTLY VERIFIED BY CaDiCaL195 IN {time.time()-T0:.2f}s.", flush=True)
