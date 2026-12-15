"""Independent verification of the descended and
order-2-free C++ enumerators (fc_descent_search, fc_p2_except_search) against
independent brute-force Python implementations.

Tests exact hit sets, boundary odd/even H values, exact full-number set
cardinalities and raw/primitive counts, and checks for bugs/edge cases.
"""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

import os
import re
import subprocess
import sys
import time
from math import gcd, isqrt

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from fc_enum import pairs, max_exp, INF, iroot

BIN = sys.argv[1] if len(sys.argv) > 1 else "/tmp/vf"
d_exe = os.path.join(BIN, "fc_descent_search")
p2_exe = os.path.join(BIN, "fc_p2_except_search")

N_CHECKS = 0


def check(cond, msg):
    global N_CHECKS
    assert cond, "FAIL: " + msg
    N_CHECKS += 1
    print("ok  ", msg)


def parse_d24k(H):
    out = subprocess.run([d_exe, "d24k", str(H), "4"], capture_output=True, text=True, check=True).stdout
    sols = set()
    for m in re.finditer(r"SOL \[(.*?)\]: x=(\d+) y=(\d+) z=(\d+) k=(\d+)", out):
        form, x, y, z, k = m.group(1), int(m.group(2)), int(m.group(3)), int(m.group(4)), int(m.group(5))
        t = tuple(sorted((x * x, y ** 4, z ** k)))
        assert t[0] + t[1] == t[2] and t[2] < (1 << H) and gcd(x, y) == 1 and k >= 5, (form, x, y, z, k)
        sols.add(t)
    return sols, out


def parse_d23_2r(H):
    out = subprocess.run([d_exe, "d23_2r", str(H), "4"], capture_output=True, text=True, check=True).stdout
    sols = set()
    for m in re.finditer(r"SOL \[(.*?)\]: x=(\d+) y=(\d+) z=(\d+) 2r=(\d+)", out):
        form, x, y, z, two_r = m.group(1), int(m.group(2)), int(m.group(3)), int(m.group(4)), int(m.group(5))
        assert two_r % 2 == 0 and two_r >= 8
        t = tuple(sorted((x * x, y ** 3, z ** two_r)))
        assert t[0] + t[1] == t[2] and t[2] < (1 << H) and gcd(x, y) == 1, (form, x, y, z, two_r)
        sols.add(t)
    return sols, out


def filter_24k(triples):
    out = set()
    for t in triples:
        for i in range(3):
            S = t[i]
            if S == 1 or isqrt(S) ** 2 == S:
                o = [t[j] for j in range(3) if j != i]
                e0 = INF if o[0] == 1 else max_exp(o[0])
                e1 = INF if o[1] == 1 else max_exp(o[1])
                if ((e0 == INF or e0 % 4 == 0) and e1 >= 5) or ((e1 == INF or e1 % 4 == 0) and e0 >= 5):
                    out.add(t)
    return out


def filter_23_2r(triples):
    out = set()
    for t in triples:
        for i in range(3):
            S = t[i]
            if S == 1 or isqrt(S) ** 2 == S:
                o = [t[j] for j in range(3) if j != i]
                e0 = INF if o[0] == 1 else max_exp(o[0])
                e1 = INF if o[1] == 1 else max_exp(o[1])
                # one is a cube (3 | e), other is a 2r-th power with r >= 4 (i.e. even divisor >= 8)
                def is_2r(e):
                    if e == INF:
                        return True
                    return any(e % (2 * r) == 0 for r in range(4, e // 2 + 1))
                if ((e0 == INF or e0 % 3 == 0) and is_2r(e1)) or ((e1 == INF or e1 % 3 == 0) and is_2r(e0)):
                    out.add(t)
    return out


# 1. Exact boundary tests for d24k (H must be >= 10)
# 2^5 + 7^2 = 3^4 = 81 < 2^10; 3^5 + 11^4 = 122^2 = 14884 in (2^13, 2^14)
for H, expected in [
    (10, {(32, 49, 81)}),
    (13, {(32, 49, 81)}),
    (14, {(32, 49, 81), (243, 14641, 14884)}),
    (25, {(32, 49, 81), (243, 14641, 14884)}),
    (35, {(32, 49, 81), (243, 14641, 14884)}),
]:
    got, _ = parse_d24k(H)
    ref = filter_24k(pairs(1 << H))
    check(got == expected and got == ref, f"d24k H={H}: got {sorted(got)} == ref")

# 2. Exact boundary tests for d23_2r (H >= 12)
# 1 + 8 = 9 (< 2^12); 33^8 + 1549034^2 = 15613^3 = 3805914951397 in (2^41, 2^42);
# 43^8 + 96222^3 = 30042907^2 = 902576261010649 in (2^49, 2^50).
sol_1 = (1, 8, 9)
sol_6 = (1406408618241, 2399506333156, 3805914951397)
sol_10 = (11688200277601, 890888060733048, 902576261010649)
for H, expected in [
    (12, {sol_1}),
    (35, {sol_1}),
    (41, {sol_1}),
    (42, {sol_1, sol_6}),
    (49, {sol_1, sol_6}),
    (50, {sol_1, sol_6, sol_10}),
]:
    got, _ = parse_d23_2r(H)
    check(got == expected, f"d23_2r H={H}: exact boundary match ({len(got)} sols)")
    if H <= 40:
        ref = filter_23_2r(pairs(1 << H))
        check(got == ref, f"d23_2r H={H}: matches independent pairs()")

# 3. Clean-room brute-force verification of two_yr_full (cardinalities + raw & primitive counts!)
def is_odd_4full_outside_3(n):
    if n % 2 == 0:
        return False
    m = n
    d = 3
    while d * d <= m:
        if m % d == 0:
            e = 0
            while m % d == 0:
                m //= d
                e += 1
            if d == 3:
                if e < 3:
                    return False
            else:
                if e < 4:
                    return False
        d += 2
    if m > 1:
        return False
    return True


def is_odd_3full(n):
    if n % 2 == 0:
        return False
    m = n
    d = 3
    while d * d <= m:
        if m % d == 0:
            e = 0
            while m % d == 0:
                m //= d
                e += 1
            if e < 3:
                return False
        d += 2
    if m > 1:
        return False
    return True


for H in (14, 18, 20):
    N = 1 << H
    halfN = 1 << (H - 1)
    X = [n for n in range(1, N, 2) if is_odd_4full_outside_3(n)]
    T = {n for n in range(1, halfN, 2) if is_odd_3full(n)}
    raw_s = raw_d = prim_s = prim_d = 0
    for i, x in enumerate(X):
        for y in X[i + 1:]:
            if x + y < N and (x + y) % 4 == 2 and ((x + y) // 2) in T:
                raw_s += 1
                if gcd(x, y) == 1:
                    prim_s += 1
            if (y - x) % 4 == 2 and ((y - x) // 2) in T:
                raw_d += 1
                if gcd(x, y) == 1:
                    prim_d += 1
    out = subprocess.run([p2_exe, "two_yr_full", str(H), "4"], capture_output=True, text=True, check=True).stdout
    m = re.search(r"\|X\|=(\d+) \|T\|=(\d+) pairs=(\d+) raw_sum=(\d+) raw_diff=(\d+) prim_sum=(\d+) prim_diff=(\d+)", out)
    assert m, out
    got = tuple(map(int, m.groups()))
    exp = (len(X), len(T), len(X) * (len(X) - 1) // 2, raw_s, raw_d, prim_s, prim_d)
    check(got == exp, f"two_yr_full H={H}: exact counts {got} == brute-force {exp}")

# 4. Clean-room brute-force verification of two_yr (b^k +- a^k = 2 y^r, odd coprime, k>=5, r>=3)
for H in (20, 26):
    N = 1 << H
    halfN = 1 << (H - 1)
    R_set = {1}
    for e in range(3, H):
        y = 3
        while y ** e < halfN:
            R_set.add(y ** e)
            y += 2
    ref_sols = set()
    for k in range(5, H):
        a = 1
        while a ** k < N:
            b = a + 2
            while b ** k < N:
                if gcd(a, b) == 1:
                    ak, bk = a ** k, b ** k
                    if ak + bk < N and (ak + bk) % 4 == 2 and ((ak + bk) // 2) in R_set:
                        ref_sols.add((+1, k, a, b, (ak + bk) // 2))
                    if (bk - ak) % 4 == 2 and ((bk - ak) // 2) in R_set:
                        ref_sols.add((-1, k, a, b, (bk - ak) // 2))
                b += 2
            a += 2
    out = subprocess.run([p2_exe, "two_yr", str(H), "4"], capture_output=True, text=True, check=True).stdout
    m = re.search(r"sols=(\d+)", out)
    assert m and int(m.group(1)) == len(ref_sols), (out, ref_sols)
    check(int(m.group(1)) == len(ref_sols) == 0, f"two_yr H={H}: matches brute force ({len(ref_sols)} sols)")

# 5. Clean-room brute-force verification of gauss_2iyr (x^2 + y^(2r) = z^k, r>=3, k>=kmin, z^k < 2^(2*H_alpha))
# Test at H_alpha = 15 (z^k < 2^30) and H_alpha = 22 (z^k < 2^44, kmin=3 MUST find 33^8 + 1549034^2 = 15613^3)
for H_alpha, kmin in [(12, 3), (15, 3), (15, 5)]:
    N = 1 << (2 * H_alpha)
    lim_y = 1 << H_alpha
    # brute force: iterate y^r < 2^H_alpha (r>=3) and z^k < 2^(2*H_alpha) (k>=kmin)
    yrs = {1}
    for r in range(3, H_alpha):
        y = 2
        while y ** r < lim_y:
            yrs.add(y ** r)
            y += 1
    ref_sols = set()
    for k in range(kmin, 2 * H_alpha):
        z = 2
        while z ** k < N:
            zk = z ** k
            for yr in yrs:
                yr2 = yr * yr
                if yr2 >= zk:
                    continue
                x2 = zk - yr2
                x = isqrt(x2)
                if x > 0 and x * x == x2 and gcd(x, yr) == 1:
                    ref_sols.add((k, x, yr, z))
            z += 1
    out = subprocess.run([p2_exe, "gauss_2iyr", str(H_alpha), str(kmin), "4"], capture_output=True, text=True, check=True).stdout
    got = set()
    for m in re.finditer(r"SOL: (\d+)\^2 \+ \((\d+)\)\^2 = (\d+)\^(\d+)", out):
        got.add((int(m.group(4)), int(m.group(1)), int(m.group(2)), int(m.group(3))))
    check(got == ref_sols, f"gauss_2iyr H_alpha={H_alpha} kmin={kmin}: got {sorted(got)} == ref {sorted(ref_sols)}")

# Also check H_alpha = 21 vs 22 boundary for 33^8 + 1549034^2 = 15613^3 (15613^3 = 3805914951397 in (2^41, 2^42))
# Since 2^42 = 2^(2*21), H_alpha = 21 (z^k < 2^42) must find it and H_alpha = 20 (z^k < 2^40) must not.
for H_alpha, expect_found in [(20, False), (21, True), (22, True)]:
    out = subprocess.run([p2_exe, "gauss_2iyr", str(H_alpha), "3", "4"], capture_output=True, text=True, check=True).stdout
    found = "1549034^2 + (1185921)^2 = 15613^3" in out
    check(found == expect_found, f"gauss_2iyr H_alpha={H_alpha} kmin=3 boundary for 15613^3: found={found}")

print(f"cross_descents: {N_CHECKS} checks passed")
