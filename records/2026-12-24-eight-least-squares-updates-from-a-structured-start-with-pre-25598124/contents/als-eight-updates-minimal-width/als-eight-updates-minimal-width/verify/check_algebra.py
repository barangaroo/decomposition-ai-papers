"""Exact checks of the finite ingredients of the proofs (no run of the algorithm).

1. Integer side conditions of the eight-update schedule for every r with 1 <= u < p up to 10^5,
   and the claim that this range is exactly {8, 11, 13, 14} together with every r >= 16.
2. Integer side conditions of the ten-update schedule for every 6 <= r <= 10^5.
3. Completion lemma: for distinct poles d_j and the nodes t_i = i/(k+1), the k products
   f_j(t_i) f_a(t_i) (f_j = prod_{b != j}(d_b - t)) are independent; the values at the poles give
   multiples of diagonal units; the cardinal formula L_i(d_j) gives a matrix whose row space is a
   single full-support chain z, zD, ..., zD^(r-1); and resolvent-form factors have rank-one
   displacement.
4. Chain ranks: a chain of length l on l+1 private positions has a full-support kernel vector of its
   first l power rows (Vandermonde), and generic lists of balanced chains have rank r + (count).
"""
from fractions import Fraction
from itertools import product
import random

from exact import rank, nullspace, matmul, transpose

if not __debug__:
    raise SystemExit("Assertions are disabled (python -O); refusing to run.")


def ceil_div(a, b):
    return -(-a // b)


def eight_conditions(r):
    k = 2 * r - 1
    p = k // 5
    u = r - 2 * p
    if not (1 <= u < p):
        return None
    a = 2 * p
    l = p + 1
    checks = {
        "a<=r": a <= r, "5p<=k": 5 * p <= k, "2a-r>=p": 2 * a - r >= p, "2(p+1)<=r": 2 * (p + 1) <= r,
        "u>=2": u >= 2, "p>=2": p >= 2, "rank[L;LD]=k-p": 2 * r - p - 1 == k - p,
        "rank[Q;QD]=2r-p<=k": 2 * r - p <= k, "4p+3u>=k": 4 * p + 3 * u >= k,
        "dimS+=r+u+1": 2 * (2 * r - p) - k == r + u + 1, "r+u+1+p<=k": r + u + 1 + p <= k,
        "p>=u+1": p >= u + 1, "3p>=r": 3 * p >= r,
        "bin(b<s)": r + (r - p - 1) + 2 * ((r - p) - (r - p - 1)) <= k,
        "ceil(r/b)=2": ceil_div(r, r - p - 1) == 2, "reverse r+s<=k": r + (r - p) <= k,
        "B4 test 1": l + 2 + 4 * u + 3 * (p - u - 1) == 4 * p + u and 4 * p + u <= k,
        "B4 test 2": r + 1 + 3 * u + 2 * (p - u - 1) == k,
        "B4 count": (2 * r - p) + (p - 1) == k, "lengths sum": l + 2 * u + (p - u - 1) == r and 1 + u + (p - u - 1) == p,
        "l>2": l > 2,
    }
    bad = [name for name, ok in checks.items() if not ok]
    assert not bad, (r, bad)
    return True


def ten_conditions(r):
    k = 2 * r - 1
    p = k // 5
    a = max(2 * p, ceil_div(r + p, 2))
    s0, s1 = r - p, ceil_div(r, 2)
    s = (r - 1) // 2
    l = r - s + 2

    def m4(sfrom, b):
        return (sfrom - b) * (ceil_div(r, b) - 1) <= r - 1 - sfrom

    checks = {
        "2a>=r+p": 2 * a >= r + p, "a<=r": a <= r, "2a+p<=k": 2 * a + p <= k, "2(p+1)<=r": 2 * (p + 1) <= r,
        "2a-p>=r": 2 * a - p >= r, "s0-s1<=p-1": s0 - s1 <= p - 1, "2<=r-1-s1": 2 <= r - 1 - s1,
        "s=s1-1": s == s1 - 1, "ceil(r/s)=3": ceil_div(r, s) == 3, "M4 s0->s1": s0 == s1 or m4(s0, s1),
        "M4 s1->s": m4(s1, s), "aux r+s0<=k": r + s0 <= k, "r+2s<=k": r + 2 * s <= k,
        "l-3=k-r-s": l - 3 == k - r - s, "test1": l + 2 + 3 * (s - 2) == r + 2 * s - 2 <= k,
        "test2": r + 1 + 2 * (s - 2) == r + 2 * s - 3 <= k, "lengths": l + (s - 2) == r, "s>=2": s >= 2,
    }
    bad = [name for name, ok in checks.items() if not ok]
    assert not bad, (r, bad)
    return True


def completion(r, rng):
    k = 2 * r - 1
    t = [Fraction(i, k + 1) for i in range(1, k + 1)]
    while True:
        d = [Fraction(rng.randint(-40, 40), rng.randint(1, 9)) for _ in range(r)]
        if len(set(d)) == r and not set(d) & set(t):
            break

    def f(j, x):
        v = Fraction(1)
        for b in range(r):
            if b != j:
                v *= d[b] - x
        return v
    prods = [[f(j, ti) * f(a, ti) for j in range(r) for a in range(r)] for ti in t]   # k vectors of length r^2
    assert rank(prods) == k, "products of the completion are dependent"
    for jj in range(r):
        M = [[f(j, d[jj]) * f(a, d[jj]) for a in range(r)] for j in range(r)]
        nz = [(j, a) for j in range(r) for a in range(r) if M[j][a] != 0]
        assert nz == [(jj, jj)], "value at a pole is not a diagonal unit"
    # cardinal formula: X'_c[j][i] = L_i(d_j); its row space is one full-support chain
    def L(i, x):
        v = Fraction(1)
        for nu in range(k):
            if nu != i:
                v *= (x - t[nu]) / (t[i] - t[nu])
        return v
    Xc = [[L(i, d[j]) for i in range(k)] for j in range(r)]
    assert rank(Xc) == r
    # rank-one displacement: rank [Xc; Xc D] = r + 1
    XD = [[Xc[j][i] * t[i] for i in range(k)] for j in range(r)]
    assert rank(Xc + XD) == r + 1
    # full-support seed in row space whose first r shifts span the row space
    # seed w_i = e_i / prod_j (d_j - t_i) with e_i = 1 / prod_{nu != i} (t_i - t_nu)
    w = []
    for i in range(k):
        e = Fraction(1)
        for nu in range(k):
            if nu != i:
                e /= (t[i] - t[nu])
        for j in range(r):
            e /= (d[j] - t[i])
        w.append(e)
    assert all(x != 0 for x in w)
    ch = [w]
    for _ in range(r - 1):
        ch.append([x * ti for x, ti in zip(ch[-1], t)])
    assert rank(ch) == r and rank(ch + Xc) == r, "row space is not a single chain"
    # resolvent form (Lambda - t_i)^-1 p has rank-one displacement
    pvec = [Fraction(rng.randint(1, 9)) for _ in range(r)]
    Yc = [[pvec[j] / (d[j] - t[i]) for i in range(k)] for j in range(r)]
    disp = [[Yc[j][i] * t[i] - d[j] * Yc[j][i] for i in range(k)] for j in range(r)]
    assert rank(disp) == 1 and rank(Yc) == r
    return True


def chain_ranks(rng):
    count = 0
    for l in range(1, 7):
        D = [Fraction(i, 17) for i in range(1, l + 2)]
        rows = [[D[i] ** e for i in range(l + 1)] for e in range(l)]
        ker = nullspace(rows, l + 1)
        assert len(ker) == 1 and all(x != 0 for x in ker[0])
        count += 1
    for r in range(3, 9):
        k = 2 * r - 1
        t = [Fraction(i, k + 1) for i in range(1, k + 1)]
        for s in range(1, r + 1):
            if r + s > k:
                continue
            lens = [r // s + (1 if i < r % s else 0) for i in range(s)]
            seeds = [[Fraction(rng.randint(-9, 9)) for _ in range(k)] for _ in lens]
            Q, Qx = [], []
            for w, ln in zip(seeds, lens):
                cur = w
                for e in range(ln + 1):
                    (Q if e < ln else Qx).append(cur)
                    cur = [x * ti for x, ti in zip(cur, t)]
            assert rank(Q) == r and rank(Q + Qx) == r + s, (r, s)
            count += 1
    return count


def main():
    rng = random.Random(5)
    eight_range = [r for r in range(6, 10 ** 5 + 1) if eight_conditions(r)]
    assert eight_range[:6] == [8, 11, 13, 14, 16, 17] and all(r in eight_range for r in range(16, 10 ** 5 + 1))
    assert [r for r in eight_range if r < 16] == [8, 11, 13, 14]
    for r in range(6, 10 ** 5 + 1):
        ten_conditions(r)
    ncomp = 0
    for r in range(2, 10):
        completion(r, rng)
        ncomp += 1
    nch = chain_ranks(rng)
    print("eight-update side conditions: %d ranks up to 100000 (exactly 8, 11, 13, 14 and every r >= 16)" % len(eight_range))
    print("ten-update side conditions: every 6 <= r <= 100000")
    print("algebra checks passed: schedule conditions to r = 100000, %d completion cases, %d chain-rank cases" % (ncomp, nch))


if __name__ == "__main__":
    main()
