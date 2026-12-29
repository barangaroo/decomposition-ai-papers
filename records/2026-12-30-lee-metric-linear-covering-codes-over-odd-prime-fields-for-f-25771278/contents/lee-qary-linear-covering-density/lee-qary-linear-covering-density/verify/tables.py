#!/usr/bin/env python3
"""Recomputes, in exact rational arithmetic, the numbers in Table 1, Table 3 and Figure 1 of the paper
that do not come from the witness programs:

  1. the seeds G11 (in F_5^3) and G23 (in F_5^4) of Theorem 2, checked by a separate enumeration and by the
     checker of verify_qary_lee.py, their minimality, the witness file, and their values A = 242/125 and 1058/625;
  2. Lemma 2 (Lee ball volume) against a dynamic program, for small parameters;
  3. Proposition 5: the asymptotic Lee density (R + g(p-1))^R / (R! p^g) of direct sums of
     Golomb-Welch codes, compared with exact ratios at growing codimension, and the comparison with 2^(R-1);
  4. Computational result 6: the least worst-residue and best-residue asymptotic density of direct sums
     of the ternary families listed in Section 2.3 of the paper, for 2 <= R <= 14, by a dynamic program
     over all block decompositions inside a window that is proved to contain every optimum.

Standard library only.  Every printed number follows the assertions that check it.
   python3 tables.py            prints the tables
   python3 tables.py --json F   also writes the Figure 1 data to F
"""
from __future__ import annotations

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

import itertools
import json
import os
import sys
from fractions import Fraction
from math import comb, factorial

HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(HERE, "..", "data", "qary_lee_witnesses.json")

# ---------------------------------------------------------------- 1. seeds of Theorem 2
G11 = [(1, 0, 1), (1, 1, 4), (3, 1, 3), (0, 1, 0), (2, 3, 3), (1, 3, 4), (1, 4, 4), (3, 0, 2), (1, 3, 4), (0, 1, 3), (0, 4, 4)]
G24 = [(1, 2, 3, 0), (3, 0, 0, 0), (1, 3, 2, 2), (1, 1, 0, 0), (0, 4, 1, 1), (1, 1, 0, 3),
       (2, 0, 1, 2), (4, 1, 4, 4), (2, 1, 4, 4), (2, 3, 4, 1), (1, 2, 1, 3), (1, 4, 1, 2),
       (1, 0, 0, 0), (2, 4, 1, 1), (4, 3, 2, 2), (2, 3, 2, 2), (0, 2, 4, 3), (4, 4, 4, 4),
       (0, 4, 0, 3), (3, 4, 0, 2), (4, 2, 1, 2), (3, 1, 4, 4), (0, 2, 1, 0), (0, 3, 2, 2)]


def is_pm1_seed(cols, p, R):
    """True iff every vector of F_p^s is a sum of +-1 times R columns at distinct positions."""
    s = len(cols[0])
    hit = set()
    for idx in itertools.combinations(range(len(cols)), R):
        for signs in itertools.product((1, p - 1), repeat=R):
            hit.add(tuple(sum(a * cols[i][k] for a, i in zip(signs, idx)) % p for k in range(s)))
    return len(hit) == p ** s


def A_value(L, s, p, R, gamma0):
    """Normalised ratio gamma0^R L^R / (R! p^s) of a seed (Definition 1 of the paper)."""
    return Fraction(gamma0 ** R * L ** R, factorial(R) * p ** s)


G23 = G24[:5] + G24[6:]      # G24 without its 6th column (1, 1, 0, 3): the seed used in Theorem 2


def check_seeds():
    import verify_qary_lee as vql   # the second witness program; its seed checker is written separately from is_pm1_seed
    assert is_pm1_seed(G11, 5, 2) and is_pm1_seed(G24, 5, 2) and is_pm1_seed(G23, 5, 2)
    for g, s in ((G11, 3), (G23, 4), (G24, 4)):
        vql.verify_exact_weight2_template(g, s, 5, "lee")
    # minimality and mutations: every one-column deletion of G11 and of G23 fails; in G24 only the 6th column can go
    killed = 0
    for g in (G11, G23):
        for i in range(len(g)):
            assert not is_pm1_seed(g[:i] + g[i + 1:], 5, 2), i
            killed += 1
    assert [i for i in range(24) if is_pm1_seed(G24[:i] + G24[i + 1:], 5, 2)] == [5]
    bad = list(G23)
    bad[0] = (2, 2, 3, 0)
    assert not is_pm1_seed(bad, 5, 2)
    killed += 1
    w = json.load(open(DATA, encoding="utf-8"))["witnesses"]
    byname = {x["name"]: x for x in w}
    assert [tuple(c) for c in byname["p5_r2_lee_template11_gf25_vandermonde_7x275"]["template_F5_3"]] == G11
    assert [tuple(c) for c in byname["p5_r2_lee_even_seed_4x24"]["columns"]] == G24
    a11, a23, a24 = A_value(11, 3, 5, 2, 2), A_value(23, 4, 5, 2, 2), A_value(24, 4, 5, 2, 2)
    assert (a11, a23, a24) == (Fraction(242, 125), Fraction(1058, 625), Fraction(1152, 625))
    # the replication of G23 over F_25 (Lemma 4): an 8 x 575 matrix, checked on all 5^8 syndromes by the second program
    cols = vql.build_vandermonde_lift_r2(G23, 4, q=5, ext_degree=2)
    rep = vql.verify_parity_check_matrix(cols, 8, q=5, metric="lee", target_radius=2)
    assert rep.rank == 8 and rep.covers_all_fq_s_at_target and rep.exact_covering_radius == 2
    d575 = Fraction(1 + 2 * 575 + 2 * 575 ** 2, 5 ** 8)
    assert rep.exact_density == d575
    # finite densities of the codes of length 11*5^e, codimension 3+2e (and 23*5^e, 4+2e), via Lemma 2(1)
    for e in (2, 3, 4):
        for n0, s0, a in ((11, 3, a11), (23, 4, a23)):
            n, s = n0 * 5 ** e, s0 + 2 * e
            d = Fraction(1 + 2 * n + 2 * n * n, 5 ** s)
            assert a < d < a + Fraction(1, 5 ** (e - 1))
    # direct sum of two even-codimension codes of Theorem 2 at R = 4: density (8/3) (1058/625)^2 < 8 = 2^(R-1)
    ds4 = Fraction(2 ** 4 * 4, factorial(4)) * (a23 / 2) ** 2 * 4
    assert ds4 == Fraction(8, 3) * a23 ** 2 and ds4 < 8
    print(f"seeds: G11 and G23 are exact +-1 seeds of radius 2 (125/125 and 625/625 sums), both minimal; A = {a11} and {a23}; "
          f"G24 = G23 plus one column (A = {a24}); 8x575 replication of G23 covers 390625/390625, density {d575}")
    print(f"direct sum of two Theorem 2 codes, R = 4: density {ds4} = {float(ds4):.4f} < 8")
    print(f"seed mutations rejected: {killed}")
    return killed


# ---------------------------------------------------------------- 2. Lemma 2
def lee_volume_dp(n, R, p):
    w = [min(a, p - a) for a in range(p)]
    cnt = [0] * (R + 1)
    cnt[0] = 1
    for _ in range(n):
        new = [0] * (R + 1)
        for r0, c in enumerate(cnt):
            if c:
                for a in range(p):
                    if r0 + w[a] <= R:
                        new[r0 + w[a]] += c
        cnt = new
    return sum(cnt)


def check_lemma2():
    n_checked = 0
    for p in (3, 5, 7, 11, 13):
        for R in range(1, 6):
            for n in range(0, 9):
                v = lee_volume_dp(n, R, p)
                if p >= 2 * R + 1:
                    assert v == sum(2 ** k * comb(n, k) * comb(R, k) for k in range(min(R, n) + 1))
                # support-R part equals 2^R C(n,R) for every odd p; the rest lies in the Hamming ball of radius R-1
                assert v - 2 ** R * comb(n, R) <= sum(comb(n, k) * (p - 1) ** k for k in range(R))
                assert v >= 2 ** R * comb(n, R)
                n_checked += 1
    print(f"Lemma 2: Lee ball volumes agree with the dynamic program in {n_checked} cases")


# ---------------------------------------------------------------- 3. Proposition 5
def gw_density(p, R, g):
    return Fraction((R + g * (p - 1)) ** R, factorial(R) * p ** g)


def check_prop5():
    # exact ratio V_Lee(N, R) / p^s for the direct sum of R-g Golomb-Welch codes of codimension t and g of codimension t+1
    for p, R in ((5, 2), (5, 3), (7, 2), (7, 3), (3, 3)):
        for g in range(R):
            lim = gw_density(p, R, g)
            errs = []
            for t in range(3, 7):
                N = (R - g) * (p ** t - 1) // 2 + g * (p ** (t + 1) - 1) // 2
                ratio = Fraction(lee_volume_dp_fast(N, R, p), p ** (R * t + g))
                errs.append(abs(ratio - lim))
            assert all(a > b for a, b in zip(errs, errs[1:])) and errs[-1] < lim / 100, (p, R, g)
    # 2^(R-1) against every residue, for several primes and radii (Proposition 5 proves it for all)
    for p in (3, 5, 7, 11, 13, 101):
        for R in range(2, 31):
            for g in range(R):
                d = gw_density(p, R, g)
                assert d >= Fraction(R ** R, factorial(R)) >= 2 ** (R - 1)
                if not (g == 0 and R == 2):
                    assert d > 2 ** (R - 1)
    assert gw_density(5, 2, 1) == Fraction(18, 5) and gw_density(5, 3, 1) == Fraction(343, 30)
    print("Proposition 5: direct sums of Golomb-Welch codes reach (R+g(p-1))^R/(R! p^g) "
          "(exact ratios at t = 3..6 approach it); this exceeds 2^(R-1) unless g = 0 and R = 2 (checked p <= 101, R <= 30)")


def lee_volume_dp_fast(n, R, p):
    """Lee ball volume for large n by counting supports: sum over k of C(n,k) * #(nonzero k-tuples of Lee weight <= R)."""
    w = [min(a, p - a) for a in range(1, p)]
    # f[k][r] = number of k-tuples of nonzero symbols with Lee weight r
    f = [[0] * (R + 1) for _ in range(R + 1)]
    f[0][0] = 1
    for k in range(1, R + 1):
        for r in range(R + 1):
            f[k][r] = sum(f[k - 1][r - x] for x in w if x <= r)
    return sum(comb(n, k) * sum(f[k]) for k in range(R + 1))


# ---------------------------------------------------------------- 4. ternary direct sums
# Length coefficient f_r(delta) = lim n / 3^t for a family of ternary codes of covering radius r and
# codimension r*t + delta (t -> infinity).  f_r(delta + r) = 3 f_r(delta).  Values at one delta per residue:
#   r = 1: Hamming codes, length (3^m - 1)/2:                          f_1(0) = 1/2
#   r = 2: even codimension, [DGMP, eq. (5.4)], density 25/18:        f_2(0) = 5/6
#          odd codimension,  [DGMP, eq. (5.8)], density 25/24:        f_2(1) = 5/4
#   r = 3: codimension 3t+1, [DGMP, eq. (6.3)], density 343/144:      f_3(1) = 7/4
#          codimension 3t+1, Corollary 2.4 of [DGMP] on the [14,7]_3 3 code, length (46/3) 3^m + O(3^(m/2))
#          at codimension 7 + 3m:                                       f_3(1) = 46/27
#          codimension 3t+2, [DGMP, eq. (6.6)], density 1331/432:     f_3(2) = 11/4
BASE = {(1, 0): Fraction(1, 2), (2, 0): Fraction(5, 6), (2, 1): Fraction(5, 4),
        (3, 1): min(Fraction(7, 4), Fraction(46, 27)), (3, 2): Fraction(11, 4)}
LINE = Fraction(5, 12)   # f_r(delta) >= (5/12)(r + delta) for every block and every integer delta (Section 5.5)


def coeff(r, delta):
    """f_r(delta) or None if no family of radius r has codimension = delta mod r."""
    for (rr, d0), c in BASE.items():
        if rr == r and (delta - d0) % r == 0:
            k = (delta - d0) // r
            return c * 3 ** k if k >= 0 else c / 3 ** (-k)
    return None


def check_line():
    for r in (1, 2, 3):
        for delta in range(-40, 41):
            c = coeff(r, delta)
            if c is not None:
                assert c >= LINE * (r + delta), (r, delta)


def ds_table(rmax, lo, hi):
    """best[(R', D)] = least sum of f over multisets of blocks (r_i, delta_i) with sum r_i = R', sum delta_i = D,
    lo <= delta_i <= hi."""
    blocks = [(r, d, coeff(r, d)) for r in (1, 2, 3) for d in range(lo, hi + 1) if coeff(r, d) is not None]
    best = {(0, 0): Fraction(0)}
    for rr in range(1, rmax + 1):
        for D in range(lo * rr, hi * rr + 1):
            cur = None
            for r, d, c in blocks:
                if r <= rr:
                    prev = best.get((rr - r, D - d))
                    if prev is not None and (cur is None or prev + c < cur):
                        cur = prev + c
            if cur is not None:
                best[(rr, D)] = cur
    return best


def ds_density(best, W, R, gamma):
    """Least asymptotic density of a direct sum at codimension R t + gamma; asserts that the window [-W, W] is proved."""
    x = best.get((R, gamma))
    assert x is not None
    # in an optimal decomposition every block has f_r(delta) <= x, and the other blocks cost at least
    # (5/12)(R - r + gamma - delta); so a block outside the window cannot occur
    for r in (1, 2, 3):
        for delta in range(-6 * W, 6 * W + 1):
            c = coeff(r, delta)
            if c is None or -W <= delta <= W:
                continue
            assert not (c <= x and c + LINE * (R - r + gamma - delta) <= x), (R, gamma, r, delta)
    return Fraction(2 ** R) * x ** R / (factorial(R) * 3 ** gamma)


def check_ternary(rmax=14):
    check_line()
    W = rmax + 4
    table = ds_table(rmax, -W, W)
    rows = []
    for R in range(2, rmax + 1):
        dens = [ds_density(table, W, R, g) for g in range(R)]
        worst, best = max(dens), min(dens)
        rows.append((R, worst, best, dens.index(worst)))
    w = {R: worst for R, worst, _, _ in rows}
    for R in range(2, 11):
        assert w[R] < 2 ** (R - 1), R
    for R in range(11, rmax + 1):
        assert w[R] > 2 ** (R - 1), R
    # for R >= 12 the lower bound (5R/6)^R / R! at residue 0 already exceeds 2^(R-1) (Section 5.5)
    for R in range(12, 60):
        assert Fraction(5 * R, 6) ** R / factorial(R) > 2 ** (R - 1), R
    assert Fraction(55, 6) ** 11 / factorial(11) < 2 ** 10      # so R = 11 needs the computation above
    print("ternary direct sums (least asymptotic density over decompositions):")
    print("   R   worst residue      at   best residue     2^(R-1)")
    for R, worst, best, g in rows:
        print(f"  {R:2d}  {float(worst):14.3f}  s=={g:2d}  {float(best):12.3f}  {2 ** (R - 1):10d}")
    print("ternary: 2^(R-1) is smaller than the worst-residue direct-sum density exactly for R >= 11 in 2 <= R <= 14, "
          "and for every R >= 12 by the residue-0 bound")
    return rows


# ---------------------------------------------------------------- 5. Lee direct sums including difference bases
# Blocks of Lee radius r at codimension r*t + delta, length coefficient lim n / p^t:
#   r = 1: Golomb-Welch codes, p^delta / 2 (exact);
#   r = 2, delta = 2k: difference bases of size (1 + o(1)) p^k in F_p^(2k') [Li-Yip, Theorem 1.8]: p^k
#          (the same as two Golomb-Welch blocks);
#   r = 2, delta = 2k + 1: difference bases of size <= (4/sqrt 3) |G|^(1/2) in every finite group
#          [Kozma-Lev, as cited in Li-Yip, Remark 1.2]: (4/sqrt 3) p^(k + 1/2).
# A difference basis D (D - D = F_p^s) is a parity-check matrix of Lee radius 2.  Double precision; the window
# is proved to contain every minimiser (assertion in lee_ds_worst).
def lee_ds_worst(p, R, W):
    import math
    blocks = [(1, d, p ** d / 2) for d in range(-W, W + 1)]
    blocks += [(2, d, (p ** (d // 2) if d % 2 == 0 else 4 / math.sqrt(3) * p ** (d / 2))) for d in range(-W, W + 1)]
    best = {(0, 0): 0.0}
    for rr in range(1, R + 1):
        for D in range(-W * rr, W * rr + 1):
            cur = None
            for r, d, c in blocks:
                if r <= rr and (rr - r, D - d) in best:
                    v = best[(rr - r, D - d)] + c
                    if cur is None or v < cur:
                        cur = v
            if cur is not None:
                best[(rr, D)] = cur
    # window proof: every block has f_r(delta) >= (r/2) p^(delta/r) (r = 1: equality; r = 2: f >= p^(delta/2)), so by the
    # weighted AM-GM inequality blocks of total radius R' >= 1 and total offset D cost at least (R'/2) p^(D/R').
    # A block (r, d) outside [-W, W] in a minimiser of cost x would need f_r(d) <= x and, when r < R,
    # f_r(d) + ((R-r)/2) p^((g-d)/(R-r)) <= x (when r = R, d = g lies inside the window); asserted impossible.
    def cost(r, d):
        e = d if r == 1 else d / 2
        if e * math.log(p) > 700:
            return float("inf")
        return p ** d / 2 if r == 1 else (p ** (d // 2) if d % 2 == 0 else 4 / math.sqrt(3) * p ** (d / 2))
    assert all(cost(r, d) >= (r / 2) * p ** (d / r) * (1 - 1e-12) for r in (1, 2) for d in range(-40, 41))
    for g in range(R):
        x = best[(R, g)]
        for r in (1, 2):
            if r > R:
                continue
            for d in list(range(-12 * W, -W)) + list(range(W + 1, 12 * W)):
                c = cost(r, d)
                rest = ((R - r) / 2 * math.exp(min(700.0, (g - d) / (R - r) * math.log(p))) if R > r else (0.0 if d == g else float("inf")))
                assert not (c <= x and c + rest <= x * (1 + 1e-9)), (p, R, g, r, d)
    return max(2 ** R * best[(R, g)] ** R / (math.factorial(R) * p ** g) for g in range(R))


def check_lee_ds(primes=(5, 7, 11, 13, 29), rmax=10):
    rows = {}
    for p in primes:
        for R in range(2, rmax + 1):
            w1, w2 = lee_ds_worst(p, R, R + 3), lee_ds_worst(p, R, 2 * R + 6)
            assert abs(w1 - w2) <= 1e-9 * w2
            assert w1 > 2 ** (R - 1) * (1 + 1e-6), (p, R, w1)
            rows[(p, R)] = w1
    print("Lee direct sums of Golomb-Welch codes and difference bases, largest density over residues:")
    for p in primes:
        print(f"  p={p:3d}: " + "  ".join(f"R={R}:{rows[(p, R)]:.3f}" for R in range(2, rmax + 1)))
    print(f"Lee: 2^(R-1) is below the worst-residue density of every such direct sum for p in {list(primes)} and 2 <= R <= {rmax}")
    return rows


def main(argv):
    k = check_seeds()
    check_lemma2()
    check_prop5()
    rows = check_ternary()
    lee_rows = check_lee_ds()
    lee = {p: [(R, float(max(gw_density(p, R, g) for g in range(R)))) for R in range(2, 15)] for p in (5, 7)}
    print("Lee direct sums of Golomb-Welch codes, largest density over residues (p = 5, 7), and R^R/R! (residue 0):")
    for R in range(2, 15):
        print(f"  R={R:2d}  p=5: {float(max(gw_density(5, R, g) for g in range(R))):14.3f}  "
              f"p=7: {float(max(gw_density(7, R, g) for g in range(R))):16.3f}  R^R/R!: {R ** R / factorial(R):10.3f}  2^(R-1): {2 ** (R - 1)}")
    if "--json" in argv:
        out = argv[argv.index("--json") + 1]
        data = {"R": list(range(2, 15)), "this_paper": [2 ** (R - 1) for R in range(2, 15)],
                "lee_ds_p5": [lee_rows[(5, R)] for R in range(2, 11)], "lee_ds_p29": [lee_rows[(29, R)] for R in range(2, 11)],
                "gw_worst_p5": [v for _, v in lee[5]], "gw_worst_p7": [v for _, v in lee[7]],
                "gw_residue0": [R ** R / factorial(R) for R in range(2, 15)],
                "ternary_worst": [float(w) for _, w, _, _ in rows], "ternary_best": [float(b) for _, _, b, _ in rows]}
        json.dump(data, open(out, "w"), indent=1)
    print(f"TABLES: all checks passed ({k} corrupted seeds rejected)")


if __name__ == "__main__":
    main(sys.argv[1:])
