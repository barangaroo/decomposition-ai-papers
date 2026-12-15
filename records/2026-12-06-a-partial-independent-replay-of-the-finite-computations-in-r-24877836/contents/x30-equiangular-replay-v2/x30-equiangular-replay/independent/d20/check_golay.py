"""Task 2: Golay / Steiner checks for Section 4.4 (binary Golay model A1^24).

Independent implementation from the manuscript statements.  Exact integer arithmetic.
"""
from fractions import Fraction
from itertools import combinations
from math import comb
import sys

from common import golay24, bits, popcount, check, dot

LOG = []


def log(*a):
    s = " ".join(str(x) for x in a)
    LOG.append(s)
    print(s)


def max_clique_axes(vecs, compatible):
    """Exact maximum clique size by brute force over subsets (small inputs only)."""
    n = len(vecs)
    adj = [[compatible(vecs[i], vecs[j]) for j in range(n)] for i in range(n)]
    best = 0

    def rec(cand, size):
        nonlocal best
        if size + len(cand) <= best:
            return
        if not cand:
            best = max(best, size)
            return
        v = cand[0]
        rec([u for u in cand[1:] if adj[v][u]], size + 1)
        rec(cand[1:], size)

    rec(list(range(n)), 0)
    return best


def main():
    code, gens = golay24()
    cs = set(code)
    # --- order, linearity, weights
    check(len(code) == 4096, "order")
    # Linearity: every one of the 4096 words stays in the set after adding each of the 12 extended
    # generators.  The set contains 0, so it contains the span of the generators, and it is a union of
    # cosets of that span; having exactly 4096 = 2^12 elements it equals the span (the 12 generators are
    # then independent).  This covers all codewords, so no pairwise loop is needed.
    check(0 in cs, "zero word")
    egens = [a | ((popcount(a) & 1) << 23) for a in gens]
    for c in code:
        for a in egens:
            check((c ^ a) in cs, "closure")
    wd = {}
    for c in code:
        wd[popcount(c)] = wd.get(popcount(c), 0) + 1
    log("Golay weight distribution:", dict(sorted(wd.items())))
    check(wd == {0: 1, 8: 759, 12: 2576, 16: 759, 24: 1}, "weight distribution")
    # self-orthogonality (doubly even + linear => self-dual of dim 12)
    for a in egens:
        for b in egens:
            check(popcount(a & b) % 2 == 0, "self-orthogonal")
    octads = [c for c in code if popcount(c) == 8]
    # --- S(5,8,24): every 5-set in exactly one octad
    cover = {}
    for o in octads:
        for f in combinations(bits(o), 5):
            cover[f] = cover.get(f, 0) + 1
    check(len(cover) == comb(24, 5) and set(cover.values()) == {1}, "S(5,8,24)")
    log("759 octads form S(5,8,24): all", comb(24, 5), "5-sets covered exactly once")
    inter = set()
    for i, o in enumerate(octads):
        for p in octads[i + 1:]:
            inter.add(popcount(o & p))
    log("octad pairwise intersections:", sorted(inter))
    check(inter == {0, 2, 4}, "octad intersections")

    # --- lattice P = {z/sqrt2 : z mod 2 in G24}; norm-8 vectors z (z^2 = 8)
    norm8 = []
    for i, j in combinations(range(24), 2):
        for si in (2, -2):
            for sj in (2, -2):
                z = [0] * 24
                z[i], z[j] = si, sj
                norm8.append(tuple(z))
    for o in octads:
        S = bits(o)
        for s in range(256):
            z = [0] * 24
            for t, k in enumerate(S):
                z[k] = 1 if (s >> t) & 1 else -1
            norm8.append(tuple(z))
    # completeness: z^2=8 patterns are (2,2),(2,1^4),(1^8); (2,1^4) has odd support 4 -> not in code
    check(len(norm8) == 1104 + 759 * 256, "norm8 count")
    log("norm-4 lattice vectors of the A1^24 model:", len(norm8), "(theta check: 196560-24*48 =", 196560 - 24 * 48, ")")
    check(len(norm8) == 196560 - 24 * 48, "theta series shell count")

    def section(b):
        pts = [z for z in norm8 if dot(z, b) == 6 and sum((bb - zz) ** 2 for bb, zz in zip(b, z)) == 8]
        # axes: unordered pairs {z, b-z}
        seen, axes = set(), []
        for z in pts:
            zp = tuple(bb - zz for bb, zz in zip(b, z))
            check(zp in set(pts), "partner")
            key = min(z, zp)
            if key not in seen:
                seen.add(key)
                axes.append(key)
        return pts, axes

    def centered(z, b):
        # v = z - b/2, return 2v (integral)
        return tuple(2 * zz - bb for zz, bb in zip(z, b))

    # ---------------- 4.4.1: three entries 2
    T = [0, 1, 2]
    b = [0] * 24
    for t in T:
        b[t] = 2
    pts, axes = section(b)
    blocks = sorted({tuple(i for i in range(24) if z[i] != 0 and i not in T) for z in pts})
    log("4.4.1: candidate points", len(pts), "axes", len(axes), "blocks", len(blocks))
    check(all(all(z[t] == 1 for t in T) and sum(1 for x in z if x != 0) == 8 for z in pts), "4.4.1 shape")
    check(len(blocks) == 21 and all(len(B) == 5 for B in blocks), "21 blocks of size 5")
    pc = {}
    for B in blocks:
        for pr in combinations(B, 2):
            pc[pr] = pc.get(pr, 0) + 1
    check(len(pc) == comb(21, 2) and set(pc.values()) == {1}, "2-(21,5,1)")
    log("4.4.1: residual design is 2-(21,5,1) (21 blocks, every pair once)")
    # capacity of one block: 16 axes of sign words; compatible iff |<v,v'>| = 1 (v^2 = 5 after centering)
    B0 = blocks[0]
    bl_axes = [centered(z, b) for z in axes if tuple(i for i in range(24) if z[i] and i not in T) == B0]
    check(len(bl_axes) == 16, "16 axes per block")
    check(all(dot(v, v) == 20 for v in bl_axes), "centered norm 5 (x4)")
    cap = max_clique_axes(bl_axes, lambda u, v: abs(dot(u, v)) == 4)
    log("4.4.1: block capacity (exact max clique)", cap)
    check(cap == 5, "block capacity 5")
    # arithmetic of the case split
    check(21 * 5 - (25 - comb(5, 2)) == 90, "105-15")
    check(all(k * (6 - k) >= 5 for k in range(1, 5)) and 105 - 5 * 5 == 80, "k(6-k)")
    # PG(2,4) fact: any 5 points meet >= 15 blocks (check exhaustively on this design)
    pt_blocks = {}
    for i, B in enumerate(blocks):
        for p in B:
            pt_blocks.setdefault(p, set()).add(i)
    pts21 = sorted(pt_blocks)
    mn = min(len(set().union(*(pt_blocks[p] for p in S5))) for S5 in combinations(pts21, 5))
    log("4.4.1: min #blocks meeting a 5-set of points =", mn)
    check(mn >= 15, "5 points meet >=15 blocks")
    # k points (1..4): number of blocks meeting J in exactly one point >= k(6-k)?  check exhaustively
    for k in range(1, 5):
        mk = min(sum(1 for B in blocks if len(set(B) & set(J)) == 1) for J in combinations(pts21, k))
        check(mk >= k * (6 - k), "exactly-one blocks")
    log("4.4.1: blocks meeting J in exactly one point >= k(6-k) for |J|=1..4 (exhaustive)")

    # ---------------- 4.4.2: eight entries 1 and one entry 2
    O = bits(octads[0])
    a = next(i for i in range(24) if i not in O)
    Z = [i for i in range(24) if i not in O and i != a]
    b = [0] * 24
    for i in O:
        b[i] = 1
    b[a] = 2
    pts, axes = section(b)
    vals_a = sorted({z[a] for z in pts})
    log("4.4.2: candidate points", len(pts), "axes", len(axes), "z_a values", vals_a)
    check(set(vals_a) <= {0, 1, 2}, "z_a range")
    exc = [z for z in axes if z[a] != 1]
    log("4.4.2: axes with nonzero centered coordinate a:", len(exc))
    check(len(exc) <= 8, "at most 8 exceptional")
    rest = [z for z in axes if z[a] == 1]
    trip = {}
    for z in rest:
        Bset = tuple(i for i in Z if z[i] != 0)
        Tset = tuple(i for i in O if z[i] == 1)
        check(len(Bset) == 3 and len(Tset) == 4, "shape s_T+q_B")
        # z - b/2 on O is 1_T - 1/2 1_O up to choosing the partner representative
        trip.setdefault(Bset, set()).add(frozenset(Tset))
    # each axis has two representatives; collect T from both z and b-z
    trip2 = {}
    for z in rest:
        zp = tuple(bb - zz for bb, zz in zip(b, z))
        for y in (z, zp):
            Bset = tuple(i for i in Z if y[i] != 0)
            Tset = frozenset(i for i in O if y[i] == 1)
            trip2.setdefault(Bset, set()).add(Tset)
    log("4.4.2: number of exterior triples", len(trip2))
    check(len(trip2) == 35, "35 triples")
    for Bset, Ts in trip2.items():
        check(len(Ts) == 2, "one complementary partition per triple")
        T1, T2 = list(Ts)
        check(T1 | T2 == frozenset(O) and not (T1 & T2), "complementary")
    pc = {}
    for Bset in trip2:
        for pr in combinations(Bset, 2):
            pc[pr] = pc.get(pr, 0) + 1
    check(len(pc) == comb(15, 2) and set(pc.values()) == {1}, "S(2,3,15)")
    log("4.4.2: exterior triples form S(2,3,15); each has exactly one complementary T-partition")
    # internal pairings s_T . s_T' = |T cap T'| - 2
    tl = list(trip2.items())
    for (B1, Ts1), (B2, Ts2) in combinations(tl, 2):
        meet = len(set(B1) & set(B2))
        vals = {len(T1 & T2) - 2 for T1 in Ts1 for T2 in Ts2}
        if meet == 1:
            check(vals == {0}, "meeting triples pairing 0")
        else:
            check(meet == 0 and vals <= {-1, 1}, "disjoint triples pairing +-1")
    log("4.4.2: internal pairing 0 for triples sharing a point, +-1 for disjoint (all pairs)")
    # capacity per triple: sign words q in {+-1}^3 with fixed T; compatible iff 2+q.q' = +-1
    words = [(x, y, w) for x in (1, -1) for y in (1, -1) for w in (1, -1)]
    cap = max_clique_axes(words, lambda u, v: (2 + dot(u, v)) in (1, -1))
    log("4.4.2: triple capacity", cap)
    check(cap == 4, "triple capacity 4")
    # rank inequality q >= 23
    q = 23
    check(Fraction(4) / (Fraction(2, 5) + Fraction(6, q)) > 6, "rank > 6")
    check(-(-91 // 4) == 23 and 35 - 7 - 7 + 1 == 22 and 22 * 4 == 88, "22 triples")

    # b(s) and the partition table
    def bfun(s):
        if s < 0:
            return 0
        return min(comb(s, 2) // 3, (s * ((s - 1) // 2)) // 3, 35 - 7 * s + comb(s, 2))

    # true maxima in this STS(15)
    Zidx = {p: i for i, p in enumerate(Z)}
    tmasks = [sum(1 << Zidx[p] for p in Bset) for Bset in trip2]
    true_max = [0] * 16
    for S in range(1 << 15):
        c = sum(1 for t in tmasks if t & S == t)
        k = popcount(S)
        if c > true_max[k]:
            true_max[k] = c
    log("4.4.2: b(s) formula   s=0..15:", [bfun(s) for s in range(16)])
    log("4.4.2: true max in STS s=0..15:", true_max)
    check(all(true_max[s] <= bfun(s) for s in range(16)), "b(s) is an upper bound in this STS(15)")

    def table(f):
        out = []
        for z in range(10):
            n = 15 - z
            best = None

            def parts(n, mn, acc):
                nonlocal best
                if n == 0:
                    if len(acc) >= 2:
                        v = sum(f(s) for s in acc) + 2 * f(z)
                        best = v if best is None else max(best, v)
                    return
                for s in range(mn, n + 1):
                    parts(n - s, s, acc + [s])

            parts(n, 3, [])
            out.append(best)
        return out

    tab = table(bfun)
    log("4.4.2: partition table (b(s) formula) z=0..9:", tab)
    check(tab == [18, 14, 11, 12, 10, 14, 13, 18, 16, 18], "paper table")
    tab_true = table(lambda s: true_max[s])
    log("4.4.2: partition table with true STS maxima z=0..9:", tab_true)
    check(max(tab) == 18 and 70 + 18 == 88, "M<=88")
    # one-inactive case arithmetic
    check(bfun(6) <= 4 and 28 * 3 + 4 == 88 and bfun(7) == 7 and 28 * 2 + 7 * 2 + 7 == 77, "one inactive")

    # ---------------- 4.4.3: twelve entries 1 (dodecad)
    D = bits(next(c for c in code if popcount(c) == 12))
    b = [0] * 24
    for i in D:
        b[i] = 1
    pts, axes = section(b)
    Dc = [i for i in range(24) if i not in D]
    log("4.4.3: candidate points", len(pts), "axes", len(axes))
    pairs = {}
    for z in pts:
        check(sum(1 for i in D if z[i] == 1) == 6 and all(z[i] != -1 for i in D)
              and sum(1 for i in D if z[i] != 0) == 6, "6 positive on D")
        E = tuple(i for i in Dc if z[i] != 0)
        check(len(E) == 2, "exterior pair")
        pairs.setdefault(E, set()).add(frozenset(i for i in D if z[i] == 1))
    log("4.4.3: exterior pairs used", len(pairs), "of", comb(12, 2))
    for E, Ts in pairs.items():
        check(len(Ts) == 2, "one complementary partition per pair")
        T1, T2 = list(Ts)
        check(T1 | T2 == frozenset(D) and not (T1 & T2), "complementary")
    for (E1, Ts1), (E2, Ts2) in combinations(list(pairs.items()), 2):
        meet = len(set(E1) & set(E2))
        sizes = {len(T1 & T2) for T1 in Ts1 for T2 in Ts2}
        if meet == 1:
            check(sizes == {3}, "sharing a point -> |T cap T'|=3")
        else:
            check(sizes <= {2, 4}, "disjoint -> 2 or 4")
    log("4.4.3: internal intersections 3 (sharing an exterior point) / 2 or 4 (disjoint): all pairs")
    words2 = [(x, y) for x in (1, -1) for y in (1, -1)]
    # internal norm 3, compatible iff 3 + q.q' = +-1
    cap = max_clique_axes(words2, lambda u, v: (3 + dot(u, v)) in (1, -1))
    check(cap == 2, "pair capacity 2")
    check(2 * comb(10, 2) == 90, "a<=10")
    for a_ in (11, 12):
        check(Fraction(9) / (1 - Fraction(4, a_) + Fraction(10, 46)) > 10, "rank H > 10")
    check(11 // (17 - 11) == 1 and 12 // (17 - 12) == 2, "components")
    log("GOLAY CHECKS PASSED")
    return 0


if __name__ == "__main__":
    sys.exit(main())
