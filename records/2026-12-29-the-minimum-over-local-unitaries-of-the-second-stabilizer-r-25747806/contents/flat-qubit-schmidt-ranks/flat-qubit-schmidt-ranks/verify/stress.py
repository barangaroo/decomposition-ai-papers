"""Proof diagnostics. Run locally with Python 3.10+, sh and a C++20 compiler."""
import sys
import pathlib
import subprocess
import tempfile
from itertools import product

if not __debug__:
    raise SystemExit("Assertions must be enabled.")

HERE = pathlib.Path(__file__).resolve().parent


def run(cmd, reject=None):
    p = subprocess.run(cmd, cwd=HERE, text=True, capture_output=True, timeout=180)
    if reject:
        assert p.returncode and reject in p.stderr, (cmd, p.returncode, p.stderr[-500:])
    else:
        assert p.returncode == 0, (cmd, p.returncode, p.stderr[-500:])
    return p.stdout


def exact_subsets():
    # Count the cubes contained in each subset of F_2^4 by independent directions.
    n = 16
    cubes = [0]*(1 << n)
    for x, a, b, c in product(range(n), repeat=4):
        m = 0
        for i in (x, x^a, x^b, x^a^b):
            m |= (1 << i) | (1 << (i^c))
        cubes[m] += 1
    for i in range(n):
        bit = 1 << i
        for m in range(bit, 1 << n):
            if m & bit:
                cubes[m] += cubes[m ^ bit]
    assert cubes[-1] == n**4
    # Generate the affine orbits of all prefixes by translations and transvections.
    ops = [[x^(1 << i) for x in range(n)] for i in range(4)]
    ops += [[x^(((x >> i) & 1) << j) for x in range(n)]
            for i in range(4) for j in range(4) if i != j]
    stack = [(1 << s)-1 for s in range(n+1)]
    good = set(stack)
    while stack:
        m = stack.pop()
        for perm in ops:
            v = sum(1 << y for x, y in enumerate(perm) if m >> x & 1)
            if v not in good:
                good.add(v)
                stack.append(v)
    for m, count in enumerate(cubes):
        best = cubes[(1 << m.bit_count())-1]
        assert count <= best and (count == best) == (m in good)
    print(len(cubes), "binary subsets checked including", len(good), "affine prefix images")


def bound18(coefficient=84):
    """Exact check of (18): p - fhat(r-s) >= 84 h s^2 max(1, z/s) on the physical grid.

    The cover's boxes incident on s = 0 rely only on (18), so it is checked here by
    rational arithmetic for every grid value t in [1/16, 1) at meshes 1/16 to 1/256,
    with h the power of two satisfying h <= t <= 2h, z = t - h, and 0 < s <= h/12
    drawn from 24 equally spaced values, dyadic values down to 2^-11/a, and z, z/2, 3z/2.
    Returns the number of cases; raises AssertionError on a violation.
    """
    from fractions import Fraction as Q
    from functools import lru_cache

    @lru_cache(None)
    def fg(R):
        if R == 0:
            return 0, 0
        a = 1 << (R.bit_length()-1)
        b = R-a
        if b == 0:
            return a**4, a**3
        fb, gb = fg(b)
        return a**4+14*a*gb+fb, a**3+6*a*b*b+gb

    def scaled(y, a):
        n = y*a
        assert n.denominator == 1
        return Q(fg(int(n))[0], a**4)

    def interp(y, a):
        lo = Q(int(y*a), a)
        if lo == y:
            return scaled(y, a)
        w = (y-lo)*a
        return (1-w)*scaled(lo, a)+w*scaled(lo+Q(1, a), a)

    cases = 0
    for a in (16, 32, 64, 128, 256):
        for n in range(a//16, a):
            t = Q(n, a)
            h = Q(1)
            while h > t:
                h /= 2
            assert h <= t <= 2*h and (h*a).denominator == 1
            z = t-h
            p = scaled(1+t, a)
            svals = {h/12*Q(k, 24) for k in range(1, 25)}
            svals |= {Q(1, a*2**j) for j in range(1, 12) if Q(1, a*2**j) <= h/12}
            svals |= {v for v in (z, z/2, 3*z/2) if 0 < v <= h/12}
            for s in svals:
                assert p-interp(1+t-s, a) >= coefficient*h*s*s*max(Q(1), z/s), (a, t, s)
                cases += 1
    return cases


def controls():
    for name in ["check.py", "patterns.py", "rows.py", "stress.py", "second/finite.py"]:
        run([sys.executable, "-O", "-B", name], "assertions" if name == "patterns.py" else "Assertions")
    run([sys.executable, "-B", "rows.py", "--mutate"], "incorrect identity row scaling")
    for name in ["check.py", "patterns.py"]:
        run([sys.executable, "-B", name, "--mutate"], "('invalid dual bound', 7, 7, 15, Fraction(-1, 4))")
    run(["c++", "-std=c++17", "-DNDEBUG", "-fsyntax-only", "cover.cpp"], "Assertions are required")
    # Ensure an unmet subdivision limit refuses a proof on a genuine domain.
    with tempfile.TemporaryDirectory() as folder:
        code = pathlib.Path(folder)/"stopped.cpp"
        binary = str(pathlib.Path(folder)/"stopped")
        original = (HERE/"cover.cpp").read_text()
        assert original.count("int limdepth=100;") == 1
        code.write_text(original.replace("int limdepth=100;", "int limdepth=0;"))
        run(["c++", "-std=c++17", "-ftrapv", str(code), "-o", binary])
        run([binary, "2"], "Unresolved 2 level 0")
    print("Assertion, seven-hit and subdivision controls passed")


if __name__ == "__main__":
    exact_subsets()
    print("Bound (18) checked exactly in", bound18(), "grid cases")
    try:
        bound18(85)
    except AssertionError:
        print("Bound (18) with coefficient 85 rejected")
    else:
        raise AssertionError("coefficient 85 in (18) was not rejected")
    controls()
    print(run([sys.executable, "-B", "check.py"]), end="")
    print(run(["sh", "second/replay.sh"]), end="")
