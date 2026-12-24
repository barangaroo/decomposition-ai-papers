"""Stress tests for the programs added in version 2 (large_arith.py, slots_check.py):
optimization refusal, an independent exact recomputation over the rationals, mutations that
must lose rank, and mutated inputs that the allocation replay must reject.  Standard library only.
"""
import sys
from fractions import Fraction
from pathlib import Path
from subprocess import run

if not __debug__:
    raise SystemExit("Verification requires assertions. Disable Python optimization.")

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import slots_check as sc   # noqa: E402
import large_arith as la   # noqa: E402

SCRIPTS = ("large_arith.py", "slots_check.py", "stress_large.py")


def rejected(callback):
    try:
        callback()
    except AssertionError:
        return True
    return False


def optimization_refused():
    for name in SCRIPTS:
        proc = run([sys.executable, "-O", str(HERE / name)], capture_output=True, text=True)
        assert proc.returncode != 0 and "Verification requires assertions" in proc.stderr, name
    return len(SCRIPTS)


def rank_q(rows):
    """Exact rank over the rationals, Gauss-Jordan on the last nonzero coordinate; a
    different arithmetic and pivot order from slots_check.rank.  Entries are lifted from
    residues to the symmetric range, which is exact for the integer inputs used here."""
    half = sc.PR // 2
    mat = [[Fraction(x - sc.PR if x > half else x) for x in row] for row in rows]
    basis = {}
    for v in mat:
        for piv in sorted(basis, reverse=True):
            if v[piv]:
                c = v[piv]
                v = [x - c * y for x, y in zip(v, basis[piv])]
        nz = [i for i, x in enumerate(v) if x]
        if nz:
            piv = nz[-1]
            v = [x / v[piv] for x in v]
            for q in basis:
                if basis[q][piv]:
                    c = basis[q][piv]
                    basis[q] = [x - c * y for x, y in zip(basis[q], v)]
            basis[piv] = v
    return len(basis)


def independent_recomputation():
    """Recompute two instances of slots_check exactly over Q with integer data (t avoided)."""
    out = []
    # Proposition 18, 8x6x6 at rank 11: integer inputs only
    st = sc.Stream("prop18 8x6x6 r=11")
    n, sizes = 8, (6, 6)
    ys, us = sc.general_point(st, sizes), sc.general_point(st, sizes)
    ordinary = []
    for blk in range(3):
        e, f = sc.unit(n, 2 + 2 * blk), sc.unit(n, 3 + 2 * blk)
        for coef in (e, f, sc.add(e, f)):
            ordinary.append((coef, sc.general_point(st, sizes)))
    rows = sc.boundary_space(n, (sc.unit(n, 0), ys), (sc.unit(n, 1), us), ordinary)
    rk = rank_q(rows)
    assert rk == 11 * (8 + 10) - 1
    out.append(rk)
    # Proposition 17, 3x3x3x3 at rank 6
    st = sc.Stream("prop17 3x3x3x3 r=6")
    n, sizes, r = 3, (3, 3, 3), 6
    slots = [i % n for i in range(r)]
    ys, us = sc.general_point(st, sizes), sc.general_point(st, sizes)
    ordinary = [(sc.unit(n, slots[j]), sc.general_point(st, sizes)) for j in range(2, r)]
    rows = sc.boundary_space(n, (sc.unit(n, 0), ys), (sc.unit(n, 1), us), ordinary)
    rk = rank_q(rows)
    assert rk == 6 * 9 - 1
    out.append(rk)
    return out


def mutations():
    """Each mutation must lose rank (be rejected by the check)."""
    count = 0
    # (1) velocity equal to the point in every factor (Proposition 17 instance)
    st = sc.Stream("prop17 3x3x3x3 r=6")
    n, sizes, r = 3, (3, 3, 3), 6
    slots = [i % n for i in range(r)]
    ys, us = sc.general_point(st, sizes), sc.general_point(st, sizes)
    ordinary = [(sc.unit(n, slots[j]), sc.general_point(st, sizes)) for j in range(2, r)]
    assert rejected(lambda: sc.check_full(n, sizes, (sc.unit(n, 0), ys), (sc.unit(n, 1), ys),
                                          ordinary, "velocity along the point"))
    count += 1
    # (2) zero velocity
    zero = [[0] * x for x in sizes]
    assert rejected(lambda: sc.check_full(n, sizes, (sc.unit(n, 0), ys), (sc.unit(n, 1), zero),
                                          ordinary, "zero velocity"))
    count += 1
    # (3) a triple with coefficients e, f, e instead of e, f, e+f (Proposition 18 instance)
    st = sc.Stream("prop18 8x6x6 r=11")
    n, sizes = 8, (6, 6)
    ys, us = sc.general_point(st, sizes), sc.general_point(st, sizes)
    ordinary = []
    for blk in range(3):
        e, f = sc.unit(n, 2 + 2 * blk), sc.unit(n, 3 + 2 * blk)
        for coef in ((e, f, e) if blk == 0 else (e, f, sc.add(e, f))):
            ordinary.append((coef, sc.general_point(st, sizes)))
    assert rejected(lambda: sc.check_full(n, sizes, (sc.unit(n, 0), ys), (sc.unit(n, 1), us),
                                          ordinary, "triple e,f,e"))
    count += 1
    # (4) the triple transfer at t = 0 (no transfer) loses the moved directions
    rk, expect, _ = sc.triple_gadget(t=0)
    assert rk < expect
    count += 1
    # (5) the matrix block with the ungrouped line equal to the group line loses rank
    assert rejected(lambda: sc.block_local(10, 10, 6, (3, 4, 5), False, ungrouped_line=(4, -6)))
    count += 1
    # (6) the matrix block with the ungrouped line equal to the line of e loses rank
    assert rejected(lambda: sc.block_local(10, 10, 6, (3, 4, 5), False, ungrouped_line=(1, 0)))
    count += 1
    return count


def allocation_mutations():
    """The allocation replay must reject inputs outside the hypotheses."""
    count = 0
    # Theorem 20 below the threshold r0 >= 8b^2: 3^9
    assert rejected(lambda: la.theorem20_allocation(3, [3] * 8))
    count += 1
    # Theorem 20 with a smallest side 2
    assert rejected(lambda: la.theorem20_allocation(2, [8] * 12))
    count += 1
    # Theorem 21 below p = 10^6, and with n > 2p
    assert rejected(lambda: la.theorem21_allocation(10**5, 10**5, 10**5))
    count += 1
    assert rejected(lambda: la.theorem21_allocation(2 * 10**6 + 1, 10**6, 10**6))
    count += 1
    # the group decomposition with an odd w is rejected
    assert rejected(lambda: la.groups_for(4 * 10**6 + 1))
    count += 1
    return count


def main():
    k = optimization_refused()
    ind = independent_recomputation()
    nm = mutations()
    na = allocation_mutations()
    print("optimization refused by %d scripts" % k)
    print("exact rational recomputation: dim W = %d (8x6x6, r=11) and %d (3x3x3x3, r=6)" % tuple(ind))
    print("%d mutations lose rank or fail; %d inputs outside the hypotheses rejected by the "
          "allocation replay" % (nm, na))
    print("stress tests of version 2 completed")


if __name__ == "__main__":
    main()
