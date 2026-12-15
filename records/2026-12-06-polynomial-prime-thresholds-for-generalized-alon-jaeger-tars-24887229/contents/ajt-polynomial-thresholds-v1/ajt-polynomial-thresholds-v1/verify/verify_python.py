#!/usr/bin/env python3
"""
Independent Verifier 1 (pure Python stdlib, exact int/Fraction arithmetic).
Verifies:
  1. Concrete L-level S_k-type sets (L = 2, 3, 4, 5) against the exact definition in F_p
     and against the closed-form cardinality bound of Theorem 3(b).
  2. Exact rational inequalities for Theorem 2(a) (4-level symmetric threshold p >= 85000*k^7*(k+1)^2)
     and Theorem 2(b) (2-level asymmetric threshold p >= max(500, 36*k^2*floor(log2 p)^2)
     and p >= 1000*k^2*(floor(log2(k+1)) + 4)^2) for k in [1..200] U {500, 1000, 5000, 10000}.
  3. Direct group-ring non-vanishing check of Theorem 1 on concrete matrices in GL_2(F_p)
     for (p, k1, k2) in {(7,1,2), (7,2,2), (11,2,2)}, plus vanishing for the p=3 tetracode at (3,1,1).
  4. Exact algebraic checks for Theorem 4:
       - p=3 tetracode: d_min(K^perp) = 3 = p and all 8 nonempty subset-sum multiplicities equal 2;
       - characteristic-2 Parity Equivalence on concrete invertible matrices over F_5;
       - exact MacWilliams Energy identity over F_5 (LHS = W_K(1/4) = (4/5)^2 W_{K^perp}(3/8) = 41/32).
  5. Exact verification that S_1(p)^2 >= p for the three square-plus-one primes p in {5, 17, 37}.
  6. Mutation tests: corrupted S_k-set and p=3 tetracode MUST fail their respective checks.

Note: This script verifies concrete finite instances, exact rational inequalities on the tested
ranges of k, and explicit algebraic identities. It does not formally machine-check the general
symbolic proofs for all (p, k, n).
"""
from fractions import Fraction
import itertools
import time


def ceil_nth_root(val: int, n: int) -> int:
    if val <= 1:
        return val
    lo, hi = 1, 1 << ((val.bit_length() + n - 1) // n + 1)
    while lo < hi:
        mid = (lo + hi) // 2
        if mid ** n >= val:
            hi = mid
        else:
            lo = mid + 1
    assert lo ** n >= val and (lo - 1) ** n < val
    return lo


def check_sk_definition(p: int, k: int, A: set, steps: list) -> bool:
    if not A:
        return False
    step_mods = [s % p for s in steps if s % p != 0]
    if not step_mods:
        return False
    for v in A:
        if not (0 <= v < p):
            return False
        if not any(all((v + i * d) % p in A for i in range(-k, k + 1)) for d in step_mods):
            return False
    return True


def build_L_level_Sk(p: int, k: int, x_ratios: list):
    L = len(x_ratios) + 1
    assert L >= 2
    for x in x_ratios:
        assert x >= k + 1
    D = [1]
    for x in x_ratios:
        D.append(D[-1] * x)
    assert D[-1] < p

    x1 = x_ratios[0]
    M1 = (k * x1 + k) // 2
    while 2 * M1 < k * x1 + k - 1:
        M1 += 1
    assert 2 * M1 + 1 + x1 <= p

    A_pos = set(j % p for j in range(-M1, M1 + 1))
    requests = []
    for a in range(M1 - k + 1, M1 + 1):
        m = 1
        while (a + m * x1) % p not in A_pos:
            m += 1
        assert (m - 1) * x1 < p
        requests.append((a % p, m))

    for r in range(1, L - 1):
        Dr = D[r]
        xr1 = x_ratios[r]
        Mr1 = (k + 1) * xr1
        next_requests = []
        for a, m in requests:
            if m <= 2 * Mr1 + 1:
                for j in range(1, m):
                    A_pos.add((a + j * Dr) % p)
            else:
                for j in range(1, Mr1 + 1):
                    A_pos.add((a + j * Dr) % p)
                for t in range(1, Mr1 + 1):
                    A_pos.add((a + (m - t) * Dr) % p)
                for j in range(Mr1 - k + 1, Mr1 + 1):
                    sj = (m - Mr1 - j + xr1 - 1) // xr1
                    assert sj >= 1 and (sj - 1) * D[r + 1] < p
                    next_requests.append(((a + j * Dr) % p, sj))
                for t in range(Mr1 - k + 1, Mr1 + 1):
                    idx = m - t
                    st = (idx - Mr1 + xr1 - 1) // xr1
                    assert st >= 1 and (st - 1) * D[r + 1] < p
                    next_requests.append(((a + (idx - st * xr1) * Dr) % p, st))
        requests = next_requests

    D_last = D[-1]
    for a, m in requests:
        for j in range(1, m):
            A_pos.add((a + j * D_last) % p)

    A = A_pos | set((-v) % p for v in A_pos)
    ub = Fraction(2 * M1 + 1, 1)
    for r in range(1, L - 1):
        ub += Fraction(2 * ((2 * k) ** r) * (k + 1) * x_ratios[r], 1)
    ub += Fraction(((2 * k) ** (L - 1)) * p, D[-1])
    assert len(A) <= ub
    return A, D, ub


def group_ring_product_nonzero(p: int, M: list, k1: int, k2: int) -> bool:
    n = len(M)
    N = p ** n
    poly = [0] * N
    poly[0] = 1

    def encode(vec):
        idx = 0
        mult = 1
        for x in vec:
            idx += (x % p) * mult
            mult *= p
        return idx

    def decode(idx):
        vec = []
        for _ in range(n):
            vec.append(idx % p)
            idx //= p
        return vec

    coords = [decode(i) for i in range(N)]

    def mul_factor(vec, power):
        nonlocal poly
        for _ in range(power):
            nxt = [0] * N
            for idx, c in enumerate(poly):
                if c == 0:
                    continue
                nxt[idx] = (nxt[idx] + c) % p
                sh = encode([(coords[idx][j] + vec[j]) % p for j in range(n)])
                nxt[sh] = (nxt[sh] - c) % p
            poly = nxt

    for i in range(n):
        ei = [1 if j == i else 0 for j in range(n)]
        mul_factor(ei, k1)
    for row in M:
        mul_factor(row, k2)
    return any(c != 0 for c in poly)


def exists_s1_of_size(p: int, s: int) -> bool:
    """Exhaustive check (using affine invariance: WLOG {-1, 0, 1} subseteq A) whether an S_1-set of size s exists in F_p."""
    if s < 3:
        return False
    base = {p - 1, 0, 1}
    rem = [x for x in range(2, p - 1)]
    for comb in itertools.combinations(rem, s - 3):
        A = base | set(comb)
        # Check every a in A has b != a in A with (2a - b) % p in A
        ok = True
        for a in A:
            if not any(((2 * a - b) % p) in A for b in A if b != a):
                ok = False
                break
        if ok:
            return True
    return False


def main():
    t0 = time.time()
    # 1. Concrete S_k-set verification (L = 2, 3, 4, 5)
    concrete = [
        (1009, 2, [45]),
        (5003, 2, [100]),
        (5003, 3, [100]),
        (10007, 2, [25, 10]),
        (10007, 3, [35, 10]),
        (50021, 2, [20, 12, 8]),
        (100003, 2, [24, 14, 9]),
        (100003, 3, [30, 15, 10]),
        (500009, 2, [35, 18, 12]),
        (500009, 2, [22, 12, 7, 5]),
    ]
    for p, k, xs in concrete:
        A, steps, ub = build_L_level_Sk(p, k, xs)
        assert check_sk_definition(p, k, A, steps), f"S_k check failed for {(p, k, xs)}"
        print(f"Concrete L={len(xs)+1} p={p:6d} k={k}: |A|={len(A):5d} <= ub={float(ub):.2f}")

    # Mutation test 1: deleting an element from A breaks S_k property
    A_ref, steps_ref, _ = build_L_level_Sk(10007, 2, [25, 10])
    mut_caught = any(not check_sk_definition(10007, 2, A_ref - {v}, steps_ref) for v in sorted(A_ref)[:40])
    assert mut_caught, "Mutation test 1 failed to reject corrupted S_k set"
    print("Mutation test 1 (corrupted S_k set): rejected as expected.")

    # 2. Exact rational check of Theorem 2(a): p >= 85000 * k^7 * (k+1)^2
    C4 = 85000
    worst_4 = Fraction(0, 1)
    for k in list(range(1, 201)) + [500, 1000, 5000, 10000]:
        p = C4 * (k ** 7) * ((k + 1) ** 2)
        A0 = ceil_nth_root(256 * (k ** 7) * ((k + 1) ** 2) * p, 4)
        x1 = (A0 + k - 1) // k
        x2 = (A0 + 4 * k * (k + 1) - 1) // (4 * k * (k + 1))
        x3 = (A0 + 8 * (k ** 2) * (k + 1) - 1) // (8 * (k ** 2) * (k + 1))
        assert x1 >= k + 1 and x2 >= k + 1 and x3 >= k + 1
        M1 = (k * x1 + k) // 2
        while 2 * M1 < k * x1 + k - 1:
            M1 += 1
        assert 2 * M1 + 1 + x1 <= p and x1 * x2 * x3 < p
        ub = Fraction(2 * M1 + 1, 1) + Fraction(4 * k * (k + 1) * x2, 1) \
             + Fraction(8 * (k ** 2) * (k + 1) * x3, 1) + Fraction(8 * (k ** 3) * p, x1 * x2 * x3)
        r2 = (ub * ub) / Fraction(p, 1)
        assert r2 < 1, f"Theorem 2(a) bound failed at k={k}"
        if r2 > worst_4:
            worst_4 = r2
    print(f"Theorem 2(a) exact rational check (k in [1..200] U {{500,1000,5000,10000}}): max ub^2/p = {float(worst_4):.6f} < 1")

    # 3. Exact rational check of Theorem 2(b): p >= max(500, 36*k^2*(floor(log2 p))^2) and p >= 1000*k^2*(floor(log2(k+1))+4)^2
    worst_2 = Fraction(0, 1)
    for k in list(range(1, 201)) + [500, 1000, 5000, 10000]:
        b = (k + 1).bit_length() - 1 + 4
        p = 1000 * k * k * b * b
        log2p = p.bit_length() - 1
        assert p >= 500 and p >= 36 * k * k * log2p * log2p
        x1 = ceil_nth_root(2 * p, 2)
        assert x1 >= k + 1
        M1 = (k * x1 + k) // 2
        while 2 * M1 < k * x1 + k - 1:
            M1 += 1
        assert 2 * M1 + 1 + x1 <= p
        ub_sk = Fraction(2 * M1 + 1, 1) + Fraction(2 * k * p, x1)
        ub_s1 = Fraction(2 * log2p, 1)
        ratio = (ub_s1 * ub_sk) / Fraction(p, 1)
        assert ratio < 1
        if ratio > worst_2:
            worst_2 = ratio
    print(f"Theorem 2(b) exact rational check (k in [1..200] U {{500,1000,5000,10000}}): max S1*Sk/p = {float(worst_2):.6f} < 1")

    # 4. Direct finite group-ring check of Theorem 1 + Mutation test 2 (p=3 tetracode MUST vanish!)
    assert group_ring_product_nonzero(7, [[1, 2], [3, 5]], 1, 2)
    assert group_ring_product_nonzero(7, [[1, 1], [1, 6]], 2, 2)
    assert group_ring_product_nonzero(11, [[1, 2], [3, 4]], 2, 2)
    assert not group_ring_product_nonzero(3, [[1, 1], [1, 2]], 1, 1), "Mutation test 2 failed: tetracode did not vanish"
    print("Group-ring direct checks (p=7,11 nonzero; p=3 tetracode vanishes): OK.")

    # 5. Theorem 4(a)-(c): tetracode d_min=3 & exact multiplicities; F_5 parity equivalence; MacWilliams identity
    dmin = min(
        sum(1 for z in (x0, x1, (x0 + x1) % 3, (x0 + 2 * x1) % 3) if z != 0)
        for x0 in range(3) for x1 in range(3) if (x0, x1) != (0, 0)
    )
    assert dmin == 3
    counts3 = {}
    for a0 in (0, 1):
        for a1 in (0, 1):
            for b0 in (0, 1):
                for b1 in (0, 1):
                    w = ((a0 + b0 + b1) % 3, (a1 + b0 + 2 * b1) % 3)
                    counts3[w] = counts3.get(w, 0) + 1
    assert len(counts3) == 8 and all(v == 2 for v in counts3.values())

    # Characteristic-2 parity equivalence check on concrete invertible matrices over F_5 (and p=3 tetracode)
    for p_test, mat in [(3, [[1, 1], [1, 2]]), (5, [[1, 2], [3, 4]]), (5, [[1, 1], [1, 4]]), (5, [[1, 0], [0, 1]])]:
        has_nz = any(
            x0 != 0 and x1 != 0
            and (mat[0][0]*x0 + mat[0][1]*x1) % p_test != 0
            and (mat[1][0]*x0 + mat[1][1]*x1) % p_test != 0
            for x0 in range(p_test) for x1 in range(p_test)
        )
        cdict = {}
        for a0 in (0, 1):
            for a1 in (0, 1):
                for b0 in (0, 1):
                    for b1 in (0, 1):
                        w = ((a0 + b0*mat[0][0] + b1*mat[1][0]) % p_test,
                             (a1 + b0*mat[0][1] + b1*mat[1][1]) % p_test)
                        cdict[w] = cdict.get(w, 0) + 1
        has_odd = any(v % 2 == 1 for v in cdict.values())
        assert has_nz == has_odd, f"Parity equivalence mismatch on p={p_test}, M={mat}"

    # Exact MacWilliams identity at p=5, n=2, M=[[1,2],[3,4]]
    p = 5
    M5 = [[1, 2], [3, 4]]
    tot_E = 0
    for l0 in range(1, p):
        for l1 in range(1, p):
            for m0 in range(1, p):
                for m1 in range(1, p):
                    cnt = {}
                    for a0 in (0, 1):
                        for a1 in (0, 1):
                            for b0 in (0, 1):
                                for b1 in (0, 1):
                                    w = ((a0*l0 + b0*m0*M5[0][0] + b1*m1*M5[1][0]) % p,
                                         (a1*l1 + b0*m0*M5[0][1] + b1*m1*M5[1][1]) % p)
                                    cnt[w] = cnt.get(w, 0) + 1
                    tot_E += sum(c * c for c in cnt.values())
    lhs = Fraction(tot_E, ((p - 1) ** 4) * (4 ** 2))
    wk = sum(
        Fraction(1, (p - 1) ** sum(1 for z in ((-v0 - 3*v1) % p, (-2*v0 - 4*v1) % p, v0, v1) if z != 0))
        for v0 in range(p) for v1 in range(p)
    )
    arg = Fraction(p - 2, 2 * (p - 1))
    wkp = sum(
        arg ** sum(1 for z in (x0, x1, (x0 + 2*x1) % p, (3*x0 + 4*x1) % p) if z != 0)
        for x0 in range(p) for x1 in range(p)
    )
    rhs = (Fraction(4, p) ** 2) * wkp
    assert lhs == wk == rhs == Fraction(41, 32)
    print(f"Theorem 4 algebraic checks (tetracode d_min=3, 8 counts == 2; F_3/F_5 parity; MacWilliams={lhs}): OK.")

    # 6. Exhaustive check that S_1(p) > m (so S_1(p)^2 >= p) for all (p, m) in {(5,2), (17,4), (37,6)}
    for p_sq, m_sq in [(5, 2), (17, 4), (37, 6)]:
        for s in range(1, m_sq + 1):
            assert not exists_s1_of_size(p_sq, s), f"Unexpected S_1-set of size {s} in F_{p_sq}"
    print("Square-plus-one prime checks (S_1(5)>2, S_1(17)>4, S_1(37)>6): OK.")

    print(f"\nAll assertions succeeded in {time.time() - t0:.2f}s.")


if __name__ == "__main__":
    main()
