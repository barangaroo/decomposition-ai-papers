"""Stress tests: mutated trajectories, mutated tie rules, mutated side conditions and boundary cases,
each of which the checks must reject.  Refuses to run under python -O."""
from fractions import Fraction
import random

if not __debug__:
    raise SystemExit("Assertions are disabled (python -O); refusing to run.")

import alg_current as ls
import alg_eight as eight
import check_algebra as ca
import check_trajectory as ct
from exact import matmul, rank
from instances import sample, to_frac


def expect_failure(fn, label):
    try:
        fn()
    except (AssertionError, ValueError):
        return label
    raise SystemExit("mutation not rejected: " + label)


def run_with(r, seed, patch=None):
    start, slices, _ = sample(r, seed)
    saved = {}
    if patch:
        for name, fn in patch(start).items():
            saved[name] = getattr(eight, name)
            setattr(eight, name, fn)
    try:
        hist, fb = eight.run(slices, start)
    finally:
        for name, fn in saved.items():
            setattr(eight, name, fn)
    return start, slices, hist, fb


def exact_final(slices, hist, r):
    n = r + 1
    Tf = [[[Fraction(int(slices[l][i, j].p), int(slices[l][i, j].q)) for l in range(n)] for j in range(n)] for i in range(n)]
    return ct.residual(Tf, [to_frac(M) for M in hist[-1]]) == 0


def main():
    rejected = []
    r = 8
    start, slices, hist, fb = run_with(r, 0)
    assert fb == 0 and exact_final(slices, hist, r)
    n = r + 1
    Tf = [[[Fraction(int(slices[l][i, j].p), int(slices[l][i, j].q)) for l in range(n)] for j in range(n)] for i in range(n)]

    # 1. one corrupted entry of the third update is no longer a whole-mode minimizer
    def m1():
        g = [to_frac(M) for M in hist[2]]
        f = [to_frac(M) for M in hist[3]]
        f[0][0][0] += 1
        G, R = ct.full_normal(Tf, g, 0)
        assert matmul(f[0], G) == R
    rejected.append(expect_failure(m1, "corrupted entry in update 3 (normal equations)"))

    # 2. corrupted final factor: residual no longer zero
    def m2():
        f = [to_frac(M) for M in hist[-1]]
        f[2][1][0] += Fraction(1, 3)
        assert ct.residual(Tf, f) == 0
    rejected.append(expect_failure(m2, "corrupted final factor (exact fit)"))

    # 3. minimum-norm tie at the first change instead of the prescribed choice
    def patch3(st):
        orig = eight.choose

        def choose(eq, s, index):
            if index == 0:
                E, B = eq
                F = ls.free(E)
                T = ls.basic(E, B)
                if F.nrows():
                    T -= T * F.transpose() * (F * F.transpose()).inv() * F
                return T
            return orig(eq, s, index)
        return {"choose": choose}

    def m3():
        _, sl, h, f = run_with(r, 0, patch3)
        assert f == 0 and exact_final(sl, h, r)
    rejected.append(expect_failure(m3, "minimum-norm tie at change 1"))

    # 4. the reused pinning tape changed at its second use (change 3)
    def patch4(st):
        orig = eight.pin_rows
        calls = {"n": 0}

        def pin_rows(s, Z):
            calls["n"] += 1
            if calls["n"] >= 2:
                s = eight.Start(s.r, s.W, s.P, s.D, (s.pins[0] + 1,) + tuple(s.pins[1:]), s.tape, s.plan)
            return orig(s, Z)
        return {"pin_rows": pin_rows}

    def m4():
        _, sl, h, f = run_with(r, 0, patch4)
        assert f == 0 and exact_final(sl, h, r)
    rejected.append(expect_failure(m4, "pinning tape altered at its second use"))

    # 5. eight-update schedule requested outside its range (r = 12: u = p)
    def m5():
        eight.schedule(12, True)
    rejected.append(expect_failure(m5, "eight-update schedule at r = 12"))
    assert ca.eight_conditions(12) is None and ca.eight_conditions(15) is None

    # 6. completion with only 2r - 2 nodes: products no longer reach the diagonal units
    def m6():
        rr = 5
        k = 2 * rr - 2
        t = [Fraction(i, k + 1) for i in range(1, k + 1)]
        d = [Fraction(-3), Fraction(5), Fraction(7, 2), Fraction(-11, 3), Fraction(13)]
        f = lambda j, x: eval_f(d, j, x)
        prods = [[f(j, ti) * f(a, ti) for j in range(rr) for a in range(rr)] for ti in t]
        unit = [[f(j, d[0]) * f(a, d[0]) for j in range(rr) for a in range(rr)]]
        assert rank(prods + unit) == rank(prods)
    rejected.append(expect_failure(m6, "completion with 2r-2 nodes"))

    # 7. ten-update opening with a = 2p only
    def m7():
        rr = 7
        k = 2 * rr - 1
        p = k // 5
        a = 2 * p
        assert 2 * a >= rr + p
    rejected.append(expect_failure(m7, "ten-update opening with a = 2p at r = 7"))

    # 8. a tie rule that reads data invisible to the affine set is caught by the invariance test
    def m8():
        M, data = ls.step_data(slices, hist[0], 0)
        ker = ls.kernel(M.transpose()).transpose()
        assert ker.ncols() > 0
        pert = ker * ls.Mat([[1] * data.ncols()] + [[0] * data.ncols()] * (ker.ncols() - 1))
        leaky = lambda dat: sum(x * x for x in dat.entries())   # squared norm of the raw data, not a function of the affine set
        assert leaky(data) == leaky(data + pert)
    rejected.append(expect_failure(m8, "tie rule reading invisible data"))

    # boundary: the rank-twelve instance has no eight-update schedule but the ten-update one runs
    assert len(eight.schedule(12)) <= 10

    print("baseline r = 8 trajectory exact; %d mutations rejected" % len(rejected))
    for lab in rejected:
        print("rejected:", lab)
    print("stress: %d mutations rejected, boundary cases pass" % len(rejected))


def eval_f(d, j, x):
    v = Fraction(1)
    for b in range(len(d)):
        if b != j:
            v *= d[b] - x
    return v


if __name__ == "__main__":
    main()
