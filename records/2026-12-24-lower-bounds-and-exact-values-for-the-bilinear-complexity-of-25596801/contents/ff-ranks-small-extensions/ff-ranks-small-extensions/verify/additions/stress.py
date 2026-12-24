"""Stress test for the two statements added in version 2 (tries to break check_additions.py).

- Independent recomputation: F_{5^6} arithmetic redone with the companion matrix of m acting on
  integer-coded vectors (no polynomial division), and every product of two basis elements and
  3,000 random products compared with the 13-term formula.
- Mutation tests: every single-entry change of the vectors a_r = b_r (applied to both, so the
  algorithm stays symmetric), of a_r alone, and of c_r; deletion of each term; every other monic
  sextic m' in place of m. Each mutant must be rejected by check_additions.check_f56.
- Boundary cases for the corollary: the reduction argument on a reducible octic (x^8+1) must fail
  to give a field (detected by the irreducibility test), and a tampered term of the length-27
  polynomial-product decomposition must be rejected.
- Refuses to run under python -O.
"""
import copy
import itertools
import json
import os
import sys

if not __debug__:
    sys.exit("Verification requires assertions: do not run with python -O")

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import check_additions as ca  # noqa: E402

D0 = json.load(open(ca.DATA))


def as_list(v):
    return json.loads(v) if isinstance(v, str) else v


A0, C0, M0 = as_list(D0["a"]), as_list(D0["c"]), as_list(D0["m"])


def companion_mult_table(m, p=5, n=6):
    """t^k as vectors for k = 0..2n-2 by repeated multiplication by t (companion matrix)."""
    powers = []
    v = [1] + [0] * (n - 1)
    for _k in range(2 * n - 1):
        powers.append(v[:])
        top = v[-1]
        v = [0] + v[:-1]
        if top:
            v = [(v[i] - top * m[i]) % p for i in range(n)]
    return powers


def mul_companion(x, y, powers, p=5, n=6):
    out = [0] * n
    for i in range(n):
        if x[i]:
            for j in range(n):
                if y[j]:
                    c = x[i] * y[j] % p
                    out = [(o + c * w) % p for o, w in zip(out, powers[i + j])]
    return out


def formula(x, y, A, B, C, p=5, n=6):
    out = [0] * n
    for a, b, c in zip(A, B, C):
        s = sum(ai * xi for ai, xi in zip(a, x)) * sum(bi * yi for bi, yi in zip(b, y)) % p
        if s:
            out = [(o + s * ci) % p for o, ci in zip(out, c)]
    return out


def independent_recompute():
    powers = companion_mult_table(M0)
    n = 6
    for i, j in itertools.product(range(n), repeat=2):
        ei = [int(k == i) for k in range(n)]
        ej = [int(k == j) for k in range(n)]
        assert mul_companion(ei, ej, powers) == formula(ei, ej, A0, A0, C0)
    st = 2026
    for _ in range(3000):
        xs = []
        for _k in range(12):
            st = (1103515245 * st + 12345) % (1 << 31)
            xs.append(st % 5)
        x, y = xs[:6], xs[6:]
        assert mul_companion(x, y, powers) == formula(x, y, A0, A0, C0)
    print("PASS independent recomputation (companion matrix): 36 basis and 3000 random products agree")


def rejected(D, expect_m=True):
    try:
        ca.check_f56(D, verbose=False, expect_m=expect_m)
    except AssertionError:
        return True
    return False


def mutations():
    n_sym = n_a = n_c = 0
    for r in range(13):
        for k in range(6):
            for delta in range(1, 5):
                D = copy.deepcopy(D0)
                A = copy.deepcopy(A0)
                A[r][k] = (A[r][k] + delta) % 5
                D["a"], D["b"] = A, copy.deepcopy(A)
                assert rejected(D), ("symmetric mutation survived", r, k, delta)
                n_sym += 1
                D = copy.deepcopy(D0)
                D["a"] = A
                D["b"] = copy.deepcopy(A0)
                assert rejected(D), ("one-sided mutation survived", r, k, delta)
                n_a += 1
                D = copy.deepcopy(D0)
                C = copy.deepcopy(C0)
                C[r][k] = (C[r][k] + delta) % 5
                D["c"] = C
                assert rejected(D), ("c mutation survived", r, k, delta)
                n_c += 1
    n_del = 0
    for r in range(13):
        D = copy.deepcopy(D0)
        D["a"] = [v for i, v in enumerate(A0) if i != r]
        D["b"] = copy.deepcopy(D["a"])
        D["c"] = [v for i, v in enumerate(C0) if i != r]
        assert rejected(D)
        n_del += 1
    n_m = 0
    for coeffs in itertools.product(range(5), repeat=6):
        m = list(coeffs) + [1]
        if m == M0:
            continue
        D = copy.deepcopy(D0)
        D["m"] = m
        assert rejected(D, expect_m=False)
        n_m += 1
    print(f"PASS mutations rejected: {n_sym} symmetric, {n_a} one-sided, {n_c} output-vector, "
          f"{n_del} deletions, {n_m} other monic sextics")


def corollary_boundary():
    assert not ca.irreducible([1, 0, 0, 0, 0, 0, 0, 0, 1], 2), "x^8+1 must be reducible"
    terms = ca.karatsuba_terms(8)
    killed = 0
    for t in range(len(terms)):
        bad = copy.deepcopy(terms)
        u, v, w = bad[t]
        w = w[:]
        w[0] ^= 1
        bad[t] = (u, v, w)
        ok = True
        for i in range(8):
            for j in range(8):
                want = [1 if k == i + j else 0 for k in range(15)]
                got = [0] * 15
                for uu, vv, ww in bad:
                    if uu[i] & vv[j]:
                        got = [g ^ b for g, b in zip(got, ww)]
                if got != want:
                    ok = False
        assert not ok
        killed += 1
    print(f"PASS corollary boundary: x^8+1 reducible; {killed} tampered polynomial-product terms rejected")


if __name__ == "__main__":
    ca.main()
    independent_recompute()
    mutations()
    corollary_boundary()
    print("STRESS PASSED")
