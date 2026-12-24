"""Stress tests for the symmetry counts (Theorems 17 and 18): independent recomputation, boundary cases,
mutations, and the python -O refusal. Every check asserts."""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")
import os as _os, sys as _sys
_sys.path.insert(0, _os.path.dirname(_os.path.abspath(__file__)))
import os, subprocess, sys, time
from decimal import Decimal as Dec
from unittest.mock import patch
import formulas as F
import symmetry
import symmetry_census as SC
import symmetry_asymptotics as SA


def rejects(f, *args):
    try:
        f(*args)
    except AssertionError:
        return True
    return False


def main():
    t0 = time.time()
    here = os.path.dirname(os.path.abspath(__file__))

    # [1] independent recomputation
    K = 200
    F0, F1 = F.square_factors(K)
    assert list(symmetry.series("P", K)) == F.P(K)
    assert list(symmetry.series("F0", K)) == F0 and list(symmetry.series("F1", K)) == F1
    assert list(symmetry.series("S", K)) == F.B(K, 1, odd_only=True)
    # S0 = prod_{j odd} (1-q^{3j})/(1-q^j): partitions into parts coprime to 6; S1(q) = that count at q^2 of
    # partitions with no part divisible by 3; both by a direct partition count
    def parts_count(allowed, K):
        c = [1] + [0] * K
        for m in range(1, K + 1):
            if allowed(m):
                for i in range(m, K + 1):
                    c[i] += c[i - m]
        return c
    s0 = parts_count(lambda m: m % 2 == 1 and m % 3 != 0, K)
    s1 = parts_count(lambda m: m % 2 == 0 and m % 3 != 0, K)
    assert list(symmetry.series("S0", K)) == s0 and list(symmetry.series("S1", K)) == s1
    # Burnside over cyclic subgroups versus Moebius inversion over the subgroup lattice
    burn = 0
    for d in (4, 6):
        G = symmetry.group(d)
        subs = symmetry.groups(d)
        cyclic = {}
        for i in range(len(G)):
            gen = frozenset(h for h in subs if i in h and all(not (i in k and k < h) for k in subs))
            assert len(gen) == 1
            cyclic[i] = next(iter(gen))
        for n in range(1, 61):
            fixes = [symmetry.fixed(d, n, cyclic[i]) for i in range(len(G))]
            rot = symmetry.rotations(d)
            assert sum(fixes) % (2 * d) == 0 and sum(fixes[i] for i in rot) % d == 0
            Gn, J, one, free = symmetry.count(d, n)
            assert (sum(fixes[i] for i in rot) // d, sum(fixes) // (2 * d)) == (one, free), (d, n)
            burn += 1
    print(f"[1] series agree with the formulas of Theorems 1 and 3 and with direct partition counts to q^{K}; "
          f"Burnside sums over the {burn} pairs (grid, n <= 60) equal the subgroup inversion")

    # [2] boundary cases
    assert all(symmetry.count(d, 1) == (1, 1, 1, 1) for d in (4, 6))
    full6, full4 = symmetry.groups(6)[0], symmetry.groups(4)[0]
    for j in range(1, 8):          # regular hexagons: one minimizer, full symmetry
        n = 1 + 3 * j * (j + 1)
        e = symmetry.exact(6, n)
        assert e[full6] == 1 and sum(e.values()) == 1
    for j in range(1, 8):          # square-grid diamonds with n = 2j^2+2j+1 cells: one minimizer, full symmetry
        n = 2 * j * j + 2 * j + 1
        e = symmetry.exact(4, n)
        assert e[full4] == 1 and sum(e.values()) == 1
    invalid = sum(rejects(symmetry.count, d, 0) for d in (4, 6))
    assert invalid == 2
    print("[2] n = 1, regular hexagons (7 sizes) and diamonds (7 sizes) have one class with full symmetry; "
          "n = 0 rejected on both grids")

    # [3] mutations
    exe = os.path.join(here, "minimizers_s%d.bin" % os.getpid())
    subprocess.run(["cc", "-O2", "-o", exe, os.path.join(here, "minimizers.c")], check=True)
    try:
        lines = {d: SC.run_census(d, exe) for d in (4, 6)}
    finally:
        os.remove(exe)
    muts = []
    for d in (4, 6):
        orig = lines[d]
        row = next(i for i, r in enumerate(orig) if r.startswith("A 4 "))
        tot = next(i for i, r in enumerate(orig) if r.startswith("T 1 "))
        assert orig[tot] == "T 1 1"
        for mode in range(4):
            mod = orig[:]
            if mode == 0:
                mod.pop(row)
            if mode == 1:
                mod.append(mod[row])
            if mode == 2:
                mod[row] = "A 4 0 0 0 0 1 0 2 0"
            if mode == 3:
                mod[tot] = "T 1 2"
            muts.append((f"census d={d} mode {mode}", lambda m=mod, d=d: rejects(SC.census, d, m)))
    raw = symmetry.series.__wrapped__
    for label in ("P", "S", "F0", "S0", "F1", "S1"):
        def corrupt(name, K, label=label):
            a = list(raw(name, K))
            if name == label and K >= 3:
                a[3] += 1
            return tuple(a)
        def test(label=label, corrupt=corrupt):
            e = -1 if label in ("P", "S") else int(label[-1])
            with patch.object(symmetry, "series", corrupt):
                return rejects(SC.check_series, e, 6)
        muts.append((f"corner series {label}: coefficient of q^3 increased", test))

    true_orbits = symmetry.orbit_types
    def no_transposition(d, h, flags=0):
        return tuple((t.replace("S", "P") if d == 6 else t.replace("S", "F"), s)
                     for t, s in true_orbits(d, h, flags))
    hex_shapes = {n: SC.hex_direct(n)[0] for n in (22, 49)}
    def test_orbits():
        symmetry.polynomial.cache_clear()
        with patch.object(symmetry, "orbit_types", no_transposition):
            r = rejects(SC.census, 4, lines[4])
            r = r and all(rejects(SC.check_hex_direct, n, hex_shapes[n]) for n in (22, 49))
        symmetry.polynomial.cache_clear()
        return r
    muts.append(("transposed corners counted by the unrestricted series (square census and hexagonal n = 22, 49)", test_orbits))

    def swapped(d, p, n):
        A, C, D, s = SA.constants(d, p, n)
        if d == 6 and p % 2:
            D = SA.constants(d, p, n + 1)[2]
        return A, C, D, s
    def no_shift(d, p, n):
        A, C, D, s = SA.constants(d, p, n)
        return A, C, D, Dec(0)
    def sq_swapped(d, p, n):
        A, C, D, s = SA.constants(d, p, n)
        if d == 4 and p % 2 == 0:
            D = SA.constants(d, p, n + 1)[2]
        return A, C, D, s
    for label, fn in (("hexagonal parity constants 7/(4 sqrt 3) and 9/(4 sqrt 3) exchanged", swapped),
                      ("square parity constants 5/6 and 25/18 exchanged", sq_swapped),
                      ("shift X = H without the correction", no_shift)):
        muts.append((label, lambda fn=fn: rejects(SA.run, fn, True)))
    rejected = 0
    for name, f in muts:
        if f():
            rejected += 1
        else:
            print("NOT REJECTED:", name)
    assert rejected == len(muts) == 18
    print(f"[3] mutations: {rejected}/{len(muts)} corruptions rejected (8 census corruptions, 6 corner series, "
          f"1 orbit rule, 3 asymptotic constants)")

    # [4] python -O refusal
    scripts = ("symmetry.py", "symmetry_census.py", "symmetry_asymptotics.py", "symmetry_stress.py")
    refused = 0
    for script in scripts:
        r = subprocess.run([sys.executable, "-O", "-B", "-I", os.path.join(here, script)], capture_output=True, text=True)
        if r.returncode != 0 and "Verification requires assertions" in r.stderr:
            refused += 1
    assert refused == len(scripts)
    print(f"[4] python -O refused by all {refused} symmetry scripts")
    print(f"time {time.time() - t0:.1f} s")
    print("SYMMETRY STRESS: ALL CHECKS SUCCEEDED")


if __name__ == "__main__":
    main()
