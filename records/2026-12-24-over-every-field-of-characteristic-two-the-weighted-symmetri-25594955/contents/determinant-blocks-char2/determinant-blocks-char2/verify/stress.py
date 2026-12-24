#!/usr/bin/env python3
"""Stress tests for the characteristic-two paper: try to break verify_char2.py by other routes.

1. Independent recomputation of least weighted-cube counts:
   - over F_2 and over F_4, the least number of weighted cubes summing to D (k = 1): 7 and 6,
     by testing every set of projective points in increasing size (GF(4) by discrete logarithms,
     not by the bit arithmetic of verify_char2.py);
   - over F_2, the least number of cubes summing to D_2 (k = 2): 13, by running over all 2^22
     elements of the kernel of the cube map F_2^63 -> TS^3(F_2^6) (Gray code) and taking the
     least weight of the coset of the 14-cube direct-sum vector.
2. Boundary cases: D is symmetric only modulo 2 (as a signed tensor over Z it is alternating);
   the six-cube identity fails over F_2 (it needs w with w^2 + w + 1 = 0); over F_2 the binary
   list for D_1 is the unique 7-cube decomposition.
3. Mutation tests, each of which must be rejected.
4. Both programs refuse python -O.
Standard library only, exact arithmetic.
"""
import sys
import os
import subprocess
from itertools import combinations, combinations_with_replacement, permutations, product
if not __debug__:
    raise SystemExit("Run without -O: verification requires assertions")

HERE = os.path.dirname(os.path.abspath(__file__))
MUT = []


def must_fail(label, fn):
    try:
        fn()
    except AssertionError:
        MUT.append(label)
        print("  ok: mutation rejected:", label)
        return
    raise AssertionError("mutation accepted: " + label)


# ---- GF(4) by logarithms: 0, 1, w, w^2 coded 0, 1, 2, 3
LOG = {1: 0, 2: 1, 3: 2}
EXP = [1, 2, 3]


def m4(x, y):
    return 0 if x == 0 or y == 0 else EXP[(LOG[x] + LOG[y]) % 3]


def i4(x):
    assert x
    return EXP[(-LOG[x]) % 3]


MON3 = list(combinations_with_replacement(range(3), 3))


def cube_coords(h, mul):
    return [mul(mul(h[i], h[j]), h[k]) for i, j, k in MON3]


def in_span(vectors, target, mul, inv):
    basis = []
    for r in vectors:
        r = list(r)
        for piv, br in basis:
            if r[piv]:
                f = r[piv]
                r = [x ^ mul(f, y) for x, y in zip(r, br)]
        piv = next((i for i, x in enumerate(r) if x), None)
        if piv is not None:
            f = inv(r[piv])
            basis.append((piv, [mul(f, x) for x in r]))
    t = list(target)
    for piv, br in basis:
        if t[piv]:
            f = t[piv]
            t = [x ^ mul(f, y) for x, y in zip(t, br)]
    return not any(t)


def points(elems):
    return [v for v in product(elems, repeat=3) if any(v) and next(x for x in v if x) == 1]


def least_cubes(q, target):
    if q == 2:
        mul, inv, el = (lambda x, y: x & y), (lambda x: 1), [0, 1]
    else:
        mul, inv, el = m4, i4, [0, 1, 2, 3]
    pts = points(el)
    vec = {h: cube_coords(h, mul) for h in pts}
    for n in range(1, 8):
        for S in combinations(pts, n):
            if in_span([vec[h] for h in S], target, mul, inv):
                return n
    return None


def D_coords():
    return [1 if m == (0, 1, 2) else 0 for m in MON3]


def least_cubes_D2_over_F2():
    """Least number of distinct nonzero v in F_2^6 with sum of v^(x)3 = D_2, by the kernel coset."""
    vs = list(range(1, 64))
    # over F_2 the entry of v^(x)3 at (i,j,k) is v_i v_j v_k; repeated indices give lower monomials,
    # so use the set of distinct-support monomials of sizes 1, 2, 3 (41 coordinates)
    supports = [s for r in (1, 2, 3) for s in combinations(range(6), r)]
    assert len(supports) == 41
    cols = []
    for v in vs:
        col = 0
        for t, s in enumerate(supports):
            if all((v >> i) & 1 for i in s):
                col |= 1 << t
        cols.append(col)
    # kernel of the 41 x 63 map over F_2: Gaussian elimination on columns as an augmented system
    piv = {}
    kernel = []
    for idx, col in enumerate(cols):
        comb = 1 << idx
        c = col
        while c:
            h = c.bit_length() - 1
            if h in piv:
                pc, pcomb = piv[h]
                c ^= pc
                comb ^= pcomb
            else:
                piv[h] = (c, comb)
                break
        if c == 0:
            kernel.append(comb)
    assert len(kernel) == 22
    target_supports = {s for s in supports if len(s) == 3 and (s == (0, 1, 2) or s == (3, 4, 5))}
    x0 = 0
    # direct-sum vector: the 7 nonzero vectors of each block
    for idx, v in enumerate(vs):
        if (v >> 3) == 0 or (v & 7) == 0:
            x0 ^= 1 << idx
    assert bin(x0).count("1") == 14
    # sanity: x0 maps to D_2
    img = 0
    for idx in range(63):
        if (x0 >> idx) & 1:
            img ^= cols[idx]
    want = 0
    for t, s in enumerate(supports):
        if s in target_supports:
            want |= 1 << t
    assert img == want
    best = 14
    cur = x0
    g_prev = 0
    for i in range(1, 1 << 22):
        g = i ^ (i >> 1)
        bit = (g ^ g_prev).bit_length() - 1
        cur ^= kernel[bit]
        g_prev = g
        w = bin(cur).count("1")
        if w < best:
            best = w
    return best


def main():
    print("1. Least weighted-cube counts by exhaustion")
    n2 = least_cubes(2, D_coords())
    n4 = least_cubes(4, D_coords())
    assert (n2, n4) == (7, 6)
    print("  ok: least number of weighted cubes summing to D: 7 over F_2, 6 over F_4")
    b = least_cubes_D2_over_F2()
    assert b == 13
    print("  ok: least number of cubes summing to D_2 over F_2: 13 (all 2^22 kernel elements)")
    print("2. Boundary cases")
    sign = {p: (-1) ** sum(p[i] > p[j] for i in range(3) for j in range(i + 1, 3)) for p in permutations(range(3))}
    assert sign[(0, 1, 2)] == -sign[(1, 0, 2)] and all(s % 2 == 1 for s in sign.values())
    print("  ok: the determinant tensor is alternating over Z and symmetric modulo 2")
    hexa2 = [(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 1), (1, 1, 1), (1, 1, 1)]   # w replaced by 1
    t = [0] * 10
    for h in hexa2:
        t = [a ^ c for a, c in zip(t, cube_coords(h, lambda x, y: x & y))]
    assert t != D_coords()
    print("  ok: the six-cube identity fails when w is replaced by 1 (it needs F_4)")
    pts = points([0, 1])
    sols = [S for S in combinations(pts, 7)
            if in_span([cube_coords(h, lambda x, y: x & y) for h in S], D_coords(), lambda x, y: x & y, lambda x: 1)]
    assert len(sols) == 1
    print("  ok: over F_2 the seven nonzero vectors give the only 7-point decomposition of D")
    print("3. Mutations")
    def wrong_target():
        t = D_coords()
        t[0] = 1
        assert least_cubes(4, t) == 6
    must_fail("D plus x0^3 over F_4 needs a different count", wrong_target)
    def wrong_count_F2():
        assert least_cubes(2, D_coords()) == 6
    must_fail("six cubes claimed over F_2", wrong_count_F2)
    def wrong_kernel():
        assert least_cubes_D2_over_F2() == 12
    must_fail("twelve cubes claimed for D_2 over F_2", wrong_kernel)
    r = subprocess.run([sys.executable, "-B", os.path.join(HERE, "verify_char2.py"), "--mutate"], capture_output=True, text=True)
    def prog_mut():
        assert r.returncode == 0
    must_fail("verify_char2.py --mutate (hexacode vector (1,w,w^2) -> (1,w^2,w^2))", prog_mut)
    src = open(os.path.join(HERE, "verify_char2.py")).read()
    for old, new, label in [("five = [(6, 1, 2),", "five = [(6, 1, 3),", "one factor of the five-product decomposition changed"),
                            ("assert len(piv) == 8 * k", "assert len(piv) == 8 * k + 1", "Koszul rank 8k+1 claimed"),
                            ("p = min(words)", "p = 64 ** m", "binary construction with p outside the list")]:
        assert src.count(old) == 1
        tmp = os.path.join(HERE, "_mut_tmp.py")
        open(tmp, "w").write(src.replace(old, new))
        rr = subprocess.run([sys.executable, "-B", tmp], capture_output=True, text=True)
        os.remove(tmp)
        def chk(rr=rr):
            assert rr.returncode == 0
        must_fail(label, chk)
    print("4. Refusal of python -O")
    for prog in ("verify_char2.py", "stress.py"):
        rr = subprocess.run([sys.executable, "-B", "-O", os.path.join(HERE, prog)], capture_output=True, text=True)
        assert rr.returncode != 0 and "Run without -O" in rr.stderr + rr.stdout
        print("  ok: %s refuses python -O" % prog)
    print("stress: all assertions held; independent recomputations agree; %d mutations rejected." % len(MUT))


if __name__ == "__main__":
    main()
