#!/usr/bin/env python3
"""Independent audit check for Row 6: no two mutually intersecting [20,8,>=8]_2 codes
=> R_F2(D) >= 21 for every 8-dim division algebra D over F2 (incl. F_{2^8}).

The proof is a human proof (REPORT.md section 1). This script re-checks every numeric step
with exact integer/Fraction arithmetic, and runs consistency checks on a concrete
[20,8,8]_2 code (Golay code shortened 3 times), plus a randomized sanity test of the
final conclusion (random coordinate permutations of that code are never mutually intersecting).
Written from scratch for the audit; standard library only.
"""
from fractions import Fraction
from math import comb
from itertools import combinations
import random

ok = True
def check(cond, msg):
    global ok
    print(("PASS " if cond else "FAIL ") + msg)
    ok &= bool(cond)

# --- Step 1 numeric facts
def griesmer(q, k, d):
    return sum(-(-d // q**i) for i in range(k))
check(griesmer(2, 8, 9) == 23, "Griesmer g2(8,9)=23>20 so d=8")
# residual code Res(C,c) for wt w<2d: [20-w, 7, >= 8 - floor(w/2)]
def hamming_violates(n, k, d):
    t = (d - 1) // 2
    return 2**k * sum(comb(n, i) for i in range(t + 1)) > 2**n
check(hamming_violates(10, 7, 3), "w=9: punctured [10,7,3] violates Hamming")
check(hamming_violates(10, 7, 3), "w=10: [10,7,3] violates Hamming")
check(hamming_violates(9, 7, 3), "w=11: [9,7,3] violates Hamming")
check(7 - 7 + 1 < 2, "w=13: [7,7,2] violates Singleton")
# w=12: [8,7,2] exists, so 12 is allowed (consistent with proof)
for w in (9, 10, 11, 13):
    assert 8 - w // 2 == {9: 4, 10: 3, 11: 3, 13: 2}[w]
# w=17,19,18 combinatorics: exhaustive over intersection sizes
allowed = {8, 12, 16, 20}
bad_set = {9, 10, 11, 13, 14, 15}
for w in (17, 19):
    ivals = range(max(0, 8 - (20 - w)), 9)
    check(all((w + 8 - 2 * i) in bad_set for i in ivals), f"w={w}: x+y always has forbidden weight")
# w=18 case: weights of c compatible with x+c in allowed∪{17,18,19}? only 8/12 with |c∩Z|=1
for wc in (8, 12, 16, 18, 20):
    res = []
    for i in range(max(0, wc - 2), min(wc, 18) + 1):  # i = |x ∩ c|, |c∩Z| = wc - i in {0,1,2}
        wsum = 18 + wc - 2 * i
        if wsum == 0:
            continue
        if wsum >= 8 and wsum not in bad_set and wsum not in (17, 19) and wsum <= 20:
            res.append(wc - i)
    print("   w=18, wt(c)=%d -> allowed |c∩Z| values: %s" % (wc, sorted(set(res))))
    if wc in (8, 12):
        check(set(res) <= {1}, f"w=18 case wt(c)={wc} forces |c∩Z|=1 (or impossible)")
    else:
        check(res == [] or (wc == 18 and False), f"w=18 case wt(c)={wc} impossible unless c=x")

# --- Step 2 MacWilliams
N = 20
def K(k, x):
    return sum((-1)**j * comb(x, j) * comb(N - x, k - j) for j in range(k + 1))
# B_k * 256 = K_k(0) + A8 K_k(8) + A12 K_k(12) + A16 K_k(16) + A20 K_k(20), A8 = 255 - A12 - A16 - A20
def Bk_coeffs(k):
    # returns (const, cA12, cA16, cA20) for 256*B_k
    c0 = K(k, 0) + 255 * K(k, 8)
    return (c0, K(k, 12) - K(k, 8), K(k, 16) - K(k, 8), K(k, 20) - K(k, 8))
co = {k: Bk_coeffs(k) for k in range(1, 5)}
for k in range(1, 5):
    print("   256*B_%d = %d + %d*A12 + %d*A16 + %d*A20" % ((k,) + co[k]))
check(tuple(Fraction(x, 8) for x in co[1]) == (130, -1, -2, -3), "32 B1 = 130 - A12 - 2A16 - 3A20")
check(tuple(Fraction(x, 64) for x in co[2]) == (-5, 0, 1, 3), "4 B2 = -5 + A16 + 3A20")
check(tuple(Fraction(x, 8) for x in co[3]) == (-750, 7, -18, -139), "32 B3 = -750 + 7A12 - 18A16 - 139A20")
check(tuple(Fraction(x, 256) for x in co[4]) == (0, 0, 1, 19), "B4 = A16 + 19 A20")
comb_ = [7 * Fraction(co[1][i], 8) + 32 * Fraction(co[2][i], 64) + Fraction(co[3][i], 8) for i in range(4)]
check(comb_ == [0, 0, 0, -64], "7(32B1)+32(4B2)+32B3 = -64 A20  => 7B1+4B2+B3+2A20=0")
# forced solution
A20 = 0; A16 = 5; A12 = 130 - 2 * A16; A8 = 255 - A12 - A16
check((A8, A12, A16) == (130, 120, 5), "forced A8=130, A12=120, A16=5")
# Full dual distribution must be nonnegative integers for this enumerator
B = [Fraction(K(k, 0) + A8 * K(k, 8) + A12 * K(k, 12) + A16 * K(k, 16), 256) for k in range(N + 1)]
check(all(b.denominator == 1 and b >= 0 for b in B) and B[1:4] == [0, 0, 0] and B[4] == 5,
      "dual weight distribution integral, nonneg, B1..3=0, B4=5")
check(griesmer(2, 4, 8) == 15, "Griesmer g2(4,8)=15 so z<=1 zero coords in K")

# --- Concrete [20,8,8]_2 code: extended Golay [24,12,8] shortened on 4 coords
# Golay [23,12,7] generator poly g(x)=x^11+x^10+x^6+x^5+x^4+x^2+1
g = [1, 0, 1, 0, 1, 1, 1, 0, 0, 0, 1, 1]  # coefficients x^0..x^11
rows = []
for s in range(12):
    v = [0] * 23
    for i, b in enumerate(g):
        v[(i + s) % 23] ^= b
    v.append(sum(v) % 2)
    rows.append(int("".join(map(str, v[::-1])), 2))
def span(gens):
    sp = {0}
    for r in gens:
        sp |= {x ^ r for x in sp}
    return sp
G24 = span(rows)
check(len(G24) == 4096 and min(bin(x).count("1") for x in G24 if x) == 8, "extended Golay [24,12,8]")
# shorten on coords 20..23 (keep words zero there)
C20 = sorted(x for x in G24 if x >> 20 == 0)
wd = {}
for x in C20:
    wd[bin(x).count("1")] = wd.get(bin(x).count("1"), 0) + 1
print("   C20 size", len(C20), "weights", sorted(wd.items()))
check(len(C20) == 256 and wd == {0: 1, 8: 130, 12: 120, 16: 5}, "shortened Golay is [20,8,8] with forced enumerator")
# Step 4 covering lemma on concrete code
w8 = [x for x in C20 if bin(x).count("1") == 8]
allcov = all(any((x & m) == m for x in w8) for m in (sum(1 << i for i in R) for R in combinations(range(20), 4)))
check(allcov, "concrete C20: every 4-subset is covered by a weight-8 codeword (4845/4845)")

# randomized sanity of the theorem: pi(C20) vs C20 never mutually intersecting
def perm_word(x, p):
    y = 0
    for i in range(20):
        if x >> i & 1:
            y |= 1 << p[i]
    return y
random.seed(1)
nz = [x for x in C20 if x]
found_int = False
for t in range(300):
    p = list(range(20)); random.shuffle(p)
    D = [perm_word(x, p) for x in nz]
    Dset = set(D)
    # mutual intersection fails iff some u in C20, v in D with u&v==0
    if not any((u & v) == 0 for u in nz for v in D[:]):
        found_int = True; break
check(not found_int, "300 random permuted pairs (C20, pi C20): none mutually intersecting")
print("ALL PASS" if ok else "SOME FAIL")
