"""Independent re-derivation of the explicit arithmetic in Sec. 3.1.1, 3.2.2 and 3.4.4 (A1^r and A2^7),
written from the manuscript formulas. Exact Fractions / integers throughout.
Exits nonzero on any mismatch with the numbers printed in the paper.

Scope: this checks the paper's arithmetic (minima over the stated integer domains, Table 7 by
enumeration of sign words, Table 8, the A2^7 traces), not the derivation of the formulas and domains
themselves. Checks whose name starts with "(restated)" only repeat a number from the text; they are
kept as a transcription record and prove nothing."""
import sys
from fractions import Fraction as Fr
from math import comb, ceil, floor
from stageA_model import B

ok = True


def check(name, cond):
    global ok
    print(("PASS " if cond else "FAIL ") + name)
    ok &= bool(cond)


# ---- Sec 3.1.1 ----
n, d, q = 73, 19, None
# relative/trace bound n <= d(1+(n-1)/q^2) <=> q^2 <= d(n-1)/(n-d)
check("q^2 <= 76/3 from 73 <= 19(1+72/q^2)", Fr(19 * 72, 73 - 19) == Fr(76, 3))
check("odd q>=3 with q^2<=76/3 are {3,5}", [x for x in range(3, 30, 2) if x * x <= Fr(76, 3)] == [3, 5])
trF = 73 * 5
trF2 = 73 * 25 + 73 * 72
check("tr F = 365, tr F^2 = 7081", (trF, trF2) == (365, 7081))
check("||F-19I||^2 = 70", trF2 - 2 * 19 * trF + 19 * 19 * 19 == 70)
check("rank >= 365^2/7081 = 1825/97 > 18", Fr(365 ** 2, 7081) == Fr(1825, 97) and Fr(1825, 97) > 18)
check("B(d) values: B(18)=59,B(17)=48,B(16)=40,B(15)=36,B(14)=28,B(19)=76",
      [B(x) for x in (18, 17, 16, 15, 14, 19)] == [59, 48, 40, 36, 28, 76])
check("Lemma 3.4: 73-B(18)=14, 73-B(17)=25", (73 - B(18), 73 - B(17)) == (14, 25))
# ||K||^2 with K = F - (365/19) I
a = Fr(365, 19)
check("||F-(365/19)I||^2 = 70-16/19", 70 - 19 * (a - 19) ** 2 == 70 - Fr(16, 19))

# ---- Sec 3.2.2: r <= 10 exclusion ----
# sum_e over all root directions: Lemma 3.5 b_e <= 2(r-1); (12): ||He||^2 >= 72 - 4 b_e; sum (2/h) over e gives
# ||H P_W||^2 >= r*72 - 8 r (r-1) = r(80-8r).
check("r(80-8r) > 70 for 1<=r<=9", all(r * (80 - 8 * r) > 70 for r in range(1, 10)))
check("r=10: r(80-8r)=0 (needs refinement)", 10 * (80 - 80) == 0)
# r = 10 refinement: b_e <= 17 -> sum (2/h)(72-4*17+(t-17)^2 ...) -> 40 + ...
# ||He||^2 = (t-17)^2 + 72 - 4b >= (t-17)^2 + 4 ; sum (2/h) -> 10*4 + (T-170)^2/10 ; complement (365-T-171)^2/9 = (194-T)^2/9
mn = min(Fr(T - 170) ** 2 / 10 + Fr(194 - T) ** 2 / 9 for T in range(0, 400))
# continuous min is (24)^2/19 = 576/19
check("r=10: min over real T of (T-170)^2/10+(194-T)^2/9 = 576/19 and 40+576/19 > 70",
      Fr(24) ** 2 / 19 == Fr(576, 19) and 40 + Fr(576, 19) > 70 and mn >= Fr(576, 19))

# ---- Sec 3.4.1: D_d, d>=11 ----
check("D_d (d>=11): spin w=d/2>5 and (19d-146)^2/d > 70",
      all(Fr(dd, 2) > 5 and Fr((19 * dd - 146) ** 2, dd) > 70 for dd in range(11, 20)))
# T_j <= 146 for vector weights: each of 73 lines has projection square <= 2 -> T <= 146
check("(restated) T_j <= 73*2 = 146 for vector weights", 73 * 2 == 146)

# ---- Sec 3.4.4, A1^r, no quintet ----
def eq21(r, o, dd, t):
    return 72 * r + 4 * o - 4 * dd - 12 * t + Fr((4 + 2 * r) ** 2, 19)

check("r=13: (21) impossible", all(eq21(13, o, dd, 73 - o - dd) > 70 for o in range(74) for dd in range(74 - o)) and
      min(eq21(13, 0, 0, t) for t in range(74)) > 70)
feas12 = [(o, dd, t) for o in range(74) for dd in range(74 - o) for t in range(74 - o - dd) if eq21(12, o, dd, t) <= 70]
check("r=12: (21) forces t>=68, and t=68 forces d=5,o=0", min(x[2] for x in feas12) == 68 and
      {(o, dd) for o, dd, t in feas12 if t == 68} == {(0, 5)})
check("r=12, t=68,d=5: 28+(214-204)^2/12+(232-214)^2/7 > 70",
      864 - 12 * 68 - 4 * 5 == 28 and 28 + Fr(100, 12) + Fr(18 ** 2, 7) > 70)
# 19 triples on 12 points: min sum C(deg,2) with sum deg = 57
def min_pairs(ntrip, pts):
    inc = 3 * ntrip
    q_, rem = divmod(inc, pts)
    return rem * comb(q_ + 1, 2) + (pts - rem) * comb(q_, 2)
check("19 triples: >=108 intersecting pairs; tr T=38, tr T^2<=202, 38^2 > 7*202",
      min_pairs(19, 12) == 108 and 19 * 4 + 2 * (comb(19, 2) - 108) == 202 and 38 ** 2 > 7 * 202)
check("18 triples: >=96 pairs; tr T^2<=186; 36^2 <= 7*186 and 36^2 > 7*184 (even => =186); 36^2 > 6*186",
      min_pairs(18, 12) == 96 and 18 * 4 + 2 * (comb(18, 2) - 96) == 186 and 36 ** 2 <= 7 * 186 and 36 ** 2 > 7 * 184 and 36 ** 2 > 6 * 186)
# P = T - 5I on the 7-dimensional residual space, computed from tr T = 36, tr T^2 = 186, dimension 7:
# tr P = tr T - 5*7, tr P^2 = tr T^2 - 10 tr T + 25*7, tr(PT) = tr T^2 - 5 tr T.
trT, trT2, dimres = 36, 186, 7
check("P=T-5I: tr P = 1, tr P^2 = 1, tr(PT) = 6 (from tr T=36, tr T^2=186, dim 7)",
      (trT - 5 * dimres, trT2 - 10 * trT + 25 * dimres, trT2 - 5 * trT) == (1, 1, 6))
# The next line only restates k^{-k/2} < 1; the AM-GM and integrality steps around it are not machine-checked.
check("(restated) k>=2 eigenvalues, sum sq 1: |prod| <= k^{-k/2} < 1", all(Fr(1, k) ** k < 1 for k in range(2, 8)))
feas11 = [t for o in range(74) for dd in range(74 - o) for t in range(74 - o - dd) if eq21(11, o, dd, t) <= 70]
check("r=11: (21) forces t>=59 (>=15 distinct triples)", min(feas11) == 59 and ceil(59 / 4) == 15)
check("(restated) r=11: dim U <= 10 from 2dimU-12<=8", max(u for u in range(13) if 2 * u - 12 <= 8) == 10)
check("a<=4: (19a - 8C(a,2))^2/a > 70", all(Fr((19 * aa - 8 * comb(aa, 2)) ** 2, aa) > 70 for aa in range(1, 5)))
def Ppack(b):
    if b == 5:
        return 2
    return (b * ((b - 1) // 2)) // 3 if b > 0 else 0
bounds = [Ppack(11 - aa) + min(comb(aa, 2), (11 - aa) * (aa // 2)) for aa in range(5, 12)]
check("combined bounds a=5..11 = 14,17,13,13,8,5,0", bounds == [14, 17, 13, 13, 8, 5, 0])
# true triple packing numbers on b points (pairwise intersections <=1), b<=6, brute force
from itertools import combinations
def pack(b):
    T = list(combinations(range(b), 3)); best = 0
    def rec(i, chosen):
        nonlocal best
        best = max(best, len(chosen))
        for j in range(i, len(T)):
            if all(len(set(T[j]) & set(c)) <= 1 for c in chosen):
                rec(j + 1, chosen + [T[j]])
    rec(0, []); return best
check("packing numbers P(b) used are >= true packing numbers for b=0..6", all(Ppack(b) >= pack(b) for b in range(0, 7)))
vecs = sorted({tuple(sorted(v, reverse=True)) for v in __import__('itertools').product(range(4), repeat=5) if sum(v) >= 13 and sum(v) <= 15})
minimal = [v for v in vecs if sum(v) == 13 or v in [(3, 3, 3, 3, 3), (3, 3, 3, 3, 2)]]
check("matching-size vectors with sum>=13, entries<=3 are the four listed", vecs == [(3, 3, 3, 2, 2), (3, 3, 3, 3, 1), (3, 3, 3, 3, 2), (3, 3, 3, 3, 3)])

# ---- Table 7 (single orthogonal support) ----
# size 1: residuals orthogonal (the value 4m is the paper's formula, not recomputed);
# size 2,3,5: Z-term (5-|I|)*||sum p||^2 minus 4*B1-term, both counted from the sign words (for size 5 the
# residual is zero, so the Z-term vanishes).
# We recompute the minimum over sign-word sets of the given multiplicity, with pairwise Hamming distance 2 or 3
# (distance 1 would be pairing 3; distance 0 equal), words in {+-1}^|I| up to global sign (lines).
from itertools import product as iprod
def table7(I, m):
    if I == 1:
        return 4 * m
    words = list(iprod((1, -1), repeat=I))
    best = None
    for S in combinations(words, m):
        # lines: no two words equal up to sign; pairing of v's: for same residual (oriented equal), (v,v') = (p,p') + h
        good = True
        for x, y in combinations(S, 2):
            if I == 5 and x == tuple(-c for c in y):
                good = False; break  # residual zero: -v is the same line
            pp = sum(a * b for a, b in zip(x, y))
            h = 5 - I
            if I == 5:
                # residual zero: pairing = pp must be +-1
                if abs(pp) != 1:
                    good = False; break
            else:
                if pp + h not in (1, -1):
                    good = False; break
        if not good:
            continue
        s = [sum(w[i] for w in S) for i in range(I)]
        Z = (5 - I) * sum(c * c for c in s)  # zero for quintets
        # edges: pair (x,y) contributes at axis i iff (d,e_i) = +-2 for d = v - (v,v')v'
        e = 0
        for x, y in combinations(S, 2):
            pp = sum(a * b for a, b in zip(x, y)) + (5 - I)
            dvec = [a - pp * b for a, b in zip(x, y)]
            e += sum(1 for c in dvec if abs(c) == 2)
        val = Z - 4 * e
        best = val if best is None else min(best, val)
    return best
T7 = {(1, m): 4 * m for m in range(1, 6)}
T7.update({(2, 1): 6, (2, 2): -8, (3, 1): 6, (3, 2): 0, (3, 3): -18, (3, 4): -48, (5, 1): 0, (5, 2): -8, (5, 3): -24, (5, 4): -48, (5, 5): -80})
mine = {}
for (I, m) in T7:
    mine[(I, m)] = table7(I, m)
check("Table 7 recomputed, every entry EQUAL to the paper (min over allowed sign-word sets); mismatches: "
      + str({k: v for k, v in mine.items() if v != T7[k]}),
      all(mine[k] is not None and mine[k] == T7[k] for k in T7))
# The paper's statement for quintets, "every pair contributes at two axes", i.e. -8*C(m,2), now follows from the count:
check("Table 7 quintet row equals -8*C(m,2) (counted, not assumed)", all(mine[(5, m)] == -8 * comb(m, 2) for m in range(1, 6)))
check("Table 7: multiplicity caps 2,4,5 for sizes 2,3,5 (no valid set of size cap+1)",
      table7(2, 3) is None and table7(3, 5) is None and table7(5, 6) is None)

# ---- Table 8 ----
def Cmin(k, qn):
    best = None
    for a_ in iprod(range(1, 6), repeat=qn):
        if sum(a_) == k:
            v = -4 * sum(x * (x - 1) for x in a_)
            best = v if best is None else min(best, v)
    return best

def one_quintet(r):
    s, c = r - 5, 19 - r
    best = None
    for aa in range(1, 6):
        for t in range(0, 74):
            if ceil(t / 4) > min(comb(s, 2), 5 * (s // 2)):
                break
            for dd in range(0, 74 - aa - t):
                if ceil(dd / 2) + 2 * ceil(t / 4) > 5 * s:
                    break
                U = dd + 2 * t
                E = 72 * r + 292 - 4 * aa * aa - 8 * U + Fr((4 * aa - 12) ** 2, 5) + Fr((U - 17 * s) ** 2, s) + Fr((19 * r - 69 - 4 * aa - U) ** 2, c)
                best = E if best is None else min(best, E)
    return best

def two_quintets(r):
    s, c = r - 9, 19 - r
    best = None
    for k in range(2, 11):
        Ck = Cmin(k, 2)
        for p2 in range(0, 2 * s + 1):
            for p3 in range(0, 4 * (s // 2) + 1):
                if ceil(p2 / 2) + 2 * ceil(p3 / 4) > s:
                    continue
                for a2 in range(0, 33):
                    for a3 in range(0, min(64, 16 * s) + 1):
                        if ceil(a2 / 2) + ceil(a3 / 4) > 16:
                            break
                        p1 = 73 - k - p2 - p3 - a2 - a3
                        if p1 < 0:
                            break
                        T0 = k + p1 + p2 + p3; T1 = 4 * k + 2 * (a2 + a3); T2 = p2 + 2 * p3 + a3
                        E = (72 * r + Ck + 4 * p1 - 4 * (p2 + a2) - 12 * (p3 + a3) + (T0 - 17) ** 2 + Fr((T1 - 136) ** 2, 8)
                             + Fr((T2 - 17 * s) ** 2, s) + Fr((4 + 19 * r - T0 - T1 - T2) ** 2, c))
                        best = E if best is None else min(best, E)
    return best

def three_distinct(r):
    s, c = r - 12, 19 - r
    best = None
    for k in range(3, 16):
        Ck = Cmin(k, 3)
        for dd in range(0, 19):
            for t in range(0, 4 * min(9, 3 * s) + 1):
                if ceil(dd / 2) + ceil(t / 4) > 9:
                    break
                u = 73 - k - dd - t
                if u < 0 or u > 36:
                    continue
                TI = 2 * k + dd + t; TP = 3 * k + dd + t + 3 * u; TE = t
                E = 72 * r + Ck - 4 * dd - 12 * (t + u) + Fr((TI - 51) ** 2, 3) + Fr((TP - 153) ** 2, 9) + Fr((4 + 19 * r - TI - TP - TE) ** 2, c)
                if s > 0:
                    E += Fr((TE - 17 * s) ** 2, s)
                best = E if best is None else min(best, E)
    return best

def three_concurrent():
    r, c = 13, 6
    best = None
    for k in range(3, 16):
        Ck = Cmin(k, 3)
        for t in range(0, 65):
            p = 73 - k - t
            if p < 0:
                break
            E = 72 * 13 + Ck + 4 * p - 12 * t + (k + p - 17) ** 2 + Fr((4 * k + 3 * t - 204) ** 2, 12) + Fr((4 + 19 * 13 - (k + p) - (4 * k + 3 * t)) ** 2, c)
            best = E if best is None else min(best, E)
    return best

T8 = {(11, 1): Fr(454, 5), (11, 2): Fr(280), (12, 1): Fr(2578, 35), (12, 2): Fr(2014, 21), (12, 3): None,
      (13, 1): Fr(2002, 15), (13, 2): Fr(287, 4), (13, 3): Fr(1648, 9), (13, 4): Fr(239, 3)}
got = {}
for r in (11, 12, 13):
    got[(r, 1)] = one_quintet(r)
    got[(r, 2)] = two_quintets(r)
    if r >= 12:
        got[(r, 3)] = three_distinct(r)
got[(13, 4)] = three_concurrent()
for kk in sorted(got):
    print("   Table 8", kk, "ours:", got[kk], " paper:", T8[kk])
check("Table 8 reproduced exactly", all(got[kk] == T8[kk] for kk in T8))
check("Table 8: all finite minima > 70", all(v is None or v > 70 for v in got.values()))

# ---- A2^7 ----
X = [J for J in range(0, 400) if (Fr(4 * J, 3) - 266) ** 2 / 14 + (270 - Fr(4 * J, 3)) ** 2 / 5 <= 70]
check("A2^7: energy forces J>=190", min(X) == 190)
check("A2^7: J<=136+9p => p>=6", min(p for p in range(8) if 136 + 9 * p >= 190) == 6)
trS = 365 - Fr(4 * 190, 3)
trS2 = 73 ** 2 - Fr(8, 9) * Fr(190 ** 2, 7) + 6 * 81 * (1 - 1 + Fr(24, 9)) + 3 * 9 * (Fr(49, 9) - 1 + Fr(16, 9)) + 10 * (Fr(121, 9) - 1 + Fr(8, 9))
check("A2^7 p=6: tr S = 335/3, tr S^2 <= 147559/63, (trS)^2-5trS^2 >= 47780/63 > 0",
      trS == Fr(335, 3) and trS2 == Fr(147559, 63) and trS ** 2 - 5 * trS2 == Fr(47780, 63))
# p = 7: exact recomputation of 9(5 trS^2 - (trS)^2) upper bound for all integer (delta,o)
worst = None
allneg = True
for dl in range(0, 5):
    for o in range(0, 15):
        J = 3 * (63 - dl) + o
        e = 10 + dl - o
        if J < 190 or e < 0:
            continue
        tS = 365 - Fr(4 * J, 3)
        sumsq = 567 - 18 * dl + dl * dl
        tS2 = 73 ** 2 - Fr(8, 9) * Fr(J * J, 7) + sumsq * Fr(24, 9) + o * Fr(120, 9) + e * 24
        val = 9 * (5 * tS2 - tS ** 2)
        poly = Fr(-528, 7) * dl * dl + Fr(912, 7) * dl * o - 2736 * dl - Fr(152, 7) * o * o + 72 * o - 396
        if val != poly:
            print("   p=7 mismatch", dl, o, val, poly)
            allneg = False
        if val >= 0:
            allneg = False
        worst = val if worst is None else max(worst, val)
check(f"A2^7 p=7: stated polynomial equals our expansion on the domain and is <0 (max {worst})", allneg)

print("ARITHMETIC AUDIT", "PASS" if ok else "FAIL")
sys.exit(0 if ok else 1)
