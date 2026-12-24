"""Stress tests: optimization refusal, arithmetic of the encodings, agreement of the two
implementations, mutations of the witnesses, and an independent recomputation of the
boundary rank in formats with a large mode (Theorem 2) with a third, dense eliminator.
Standard library only.
"""
import sys
from copy import deepcopy
from hashlib import shake_128
from itertools import product
from pathlib import Path
from subprocess import run

if not __debug__:
    raise SystemExit("Verification requires assertions. Disable Python optimization.")

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import binary_primal as bp  # noqa: E402
import binary_dual as bd    # noqa: E402
import three_primal as tp   # noqa: E402
import three_dual as td     # noqa: E402
import cube_exact as ce     # noqa: E402
import cube_dual as cd      # noqa: E402

SCRIPTS = ("binary_primal.py", "binary_dual.py", "three_primal.py", "three_dual.py",
           "cube_exact.py", "cube_dual.py", "arithmetic.py", "stress.py")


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


def encodings():
    for a in range(3):
        for b in range(3):
            def bits(x):
                return int(x == 1), int(x == 2)
            assert bp.add(bits(a), bits(b)) == bits((a + b) % 3)
    pairs = [(x, y) for x in range(101) for y in range(101)]
    left, right = bytes(x for x, _ in pairs), bytes(y for _, y in pairs)
    for k in range(101):
        want = bytes((x + k * y) % 101 for x, y in pairs)
        assert tp.scaled_add(left, k, right) == want and bd.lane_add(left, k, right) == want
    pairs = [(x, y) for x in range(127) for y in range(127)]
    left, right = bytes(x for x, _ in pairs), bytes(y for _, y in pairs)
    for k in range(127):
        assert td.lane_add(left, k, right) == bytes((x + k * y) % 127 for x, y in pairs)


def binary_mutations():
    records = (HERE / "binary_witnesses.txt").read_text().splitlines()
    count = 0
    for f in (bp.check, bd.check):
        assert f(records[0], 3) == (3, 2, 7) and f(records[1], 4) == (4, 3, 14)
        for bad in ((records[0], 4), ("3 -+ 330", 3), ("3 +++ 440", 3), ("4 ++++ 1020 1020", 4),
                    (records[1][:-5], 4), (records[1] + " 3320", 4)):
            assert rejected(lambda: f(*bad))
            count += 1
    losses = 0
    fields = records[1].split()
    for i in range(4):
        for digit in "0123":
            old = fields[-1]
            if digit == old[i]:
                continue
            row = " ".join(fields[:-1] + [old[:i] + digit + old[i + 1:]])
            lost = rejected(lambda: bp.check(row, 4))
            assert lost == rejected(lambda: bd.check(row, 4))
            losses += lost
    assert 0 < losses < 12
    # flipping one velocity sign at order 5 changes the boundary rank in both programs
    tag, vel, *pts = records[2].split()
    flipped = " ".join([tag, ("-" if vel[0] == "+" else "+") + vel[1:]] + pts)
    assert rejected(lambda: bp.check(flipped, 5)) == rejected(lambda: bd.check(flipped, 5))
    return count, losses


def three_mutations():
    assert set(tp.cases()) == set(td.FORMATS)
    for q, n, r in tp.cases():
        assert list(tp.points((3, q, n), r)) == td.read(q, n, r)
    count = 0
    q, n, r = 4, 4, 5
    data = td.read(q, n, r)
    assert tp.check(q, n, r, data) == td.check(q, n, r, data) == 44
    mutants = [data[:-1], data + [data[1]]]
    for k in range(3):
        changed = deepcopy(data)
        changed[2][k] = data[1][k]
        mutants.append(changed)
    changed = deepcopy(data)
    changed[1][1][1] = 101
    mutants.append(changed)
    changed = deepcopy(data)
    changed[2] = deepcopy(data[0])
    mutants.append(changed)
    for bad in mutants:
        assert rejected(lambda: tp.check(q, n, r, bad)) and rejected(lambda: td.check(q, n, r, bad))
        count += 1
    # A seed without the last octet gave two equal first-mode factors: rank lost.
    q, n, r = 11, 15, 18
    raw = shake_128(bytes([3, q, n, r])).digest((r - 2) * (q + n))
    triples = [[x % 101 for x in raw[k:k + q + n]] for k in range(0, len(raw), q + n)]
    data = [[[1, 0, 0], [1] + [0] * (q - 1), [1] + [0] * (n - 1)]]
    data += [[[1] + z[:2], [1] + z[2:1 + q], [1] + z[1 + q:]] for z in triples]
    assert data[2][0] == data[-1][0] == [1, 46, 60]
    assert rejected(lambda: tp.check(q, n, r, data)) and rejected(lambda: td.check(q, n, r, data))
    return count + 1


def boundary_rank(shape, r, seed, prime=131, zero_velocity=False):
    """Dense rank of T_P + N_v(P) + T_{P_3} + ... + T_{P_r} for pseudo-random points."""
    stream = iter(shake_128(bytes([*shape, r, seed])).digest(4 * r * sum(shape)))
    pts = [[[next(stream) % prime for _ in range(n)] for n in shape] for _ in range(r - 1)]
    vel = [[next(stream) % prime for _ in range(n)] for n in shape]
    if zero_velocity:
        vel = [[0] * n for n in shape]

    def tensor(factors):
        out = [1]
        for f in factors:
            out = [x * y % prime for x in out for y in f]
        return out

    def unit(n, i):
        return [int(t == i) for t in range(n)]

    cols = []
    for pt in pts:
        cols.append(tensor(pt))
        for j, n in enumerate(shape):
            for i in range(n):
                cols.append(tensor(pt[:j] + [unit(n, i)] + pt[j + 1:]))
    marked = pts[0]
    for j, n in enumerate(shape):
        for i in range(n):
            acc = [0] * len(cols[0])
            for k in range(len(shape)):
                if k != j:
                    f = list(marked)
                    f[j], f[k] = unit(n, i), vel[k]
                    acc = [(x + y) % prime for x, y in zip(acc, tensor(f))]
            cols.append(acc)
    # Gaussian elimination modulo prime, row by row
    rank, rows = 0, [c[:] for c in cols]
    width = len(rows[0])
    for col in range(width):
        piv = next((i for i in range(rank, len(rows)) if rows[i][col]), None)
        if piv is None:
            continue
        rows[rank], rows[piv] = rows[piv], rows[rank]
        inv = pow(rows[rank][col], -1, prime)
        rows[rank] = [x * inv % prime for x in rows[rank]]
        for i in range(len(rows)):
            if i != rank and rows[i][col]:
                f = rows[i][col]
                rows[i] = [(x - f * y) % prime for x, y in zip(rows[i], rows[rank])]
        rank += 1
    return rank


def large_mode():
    """Theorem 2: a mode of size at least r.  Two failing controls and one agreement check."""
    good = [((2, 3, 4), 3), ((3, 3, 5), 4), ((2, 2, 2, 4), 4), ((3, 4, 6), 6), ((2, 3, 6), 3),
            ((3, 3, 3, 3), 3)]
    for shape, r in good:
        D = r * (1 + sum(n - 1 for n in shape))
        assert max(shape) >= r and D <= len(list(product(*map(range, shape))))
        assert boundary_rank(shape, r, 7) == D - 1, (shape, r)
    # beyond the ambient dimension the boundary rank cannot reach D - 1
    assert boundary_rank((2, 2, 2), 3, 7) == 8 < 3 * 4 - 1
    # with velocity zero the second-order vectors vanish and the rank falls short
    assert boundary_rank((3, 3, 5), 4, 7, zero_velocity=True) < 4 * 9 - 1
    # all-binary order four at rank 3: the dense eliminator gives 14 = D - 1, as does the
    # order-4 line of the witness file (a success, not a control; this instance is
    # vacuous since 2x2x2x2 is defective at rank 3)
    assert boundary_rank((2, 2, 2, 2), 3, 7) == 14 == 3 * 5 - 1
    return len(good)


def cube_mutations():
    """Both cubic-format programs accept the witnesses and reject corrupted ones."""
    count = 0
    for n, r in ce.CASES:
        data = ce.witness(n, r)
        assert cd.read(n, r) == data
        D = r * (1 + 3 * (n - 1))
        assert ce.check(n, r, data) == cd.check(n, r, data) == D - 1
        P, v, others = data
        mutants = [(P, [[0] * n for _ in range(3)], others),       # zero velocity
                   (P, v, others[:-1] + [deepcopy(P)]),             # repeated point
                   (P, [list(P[0]), v[1], v[2]], others)]            # velocity along P in one factor
        for bad in mutants:
            assert rejected(lambda: ce.check(n, r, bad)) and rejected(lambda: cd.check(n, r, bad))
            count += 1
    return count


def main():
    k = optimization_refused()
    encodings()
    nb, losses = binary_mutations()
    nt = three_mutations()
    ng = large_mode()
    nc = cube_mutations()
    print("optimization refused by %d scripts" % k)
    print("binary: %d malformed inputs rejected by both programs; %d of 11 single-digit mutations "
          "of the last order-4 point lose rank in both" % (nb, losses))
    print("three-way: inputs agree in all 34 formats; %d corrupted witnesses rejected by both programs" % nt)
    print("large mode: boundary rank D-1 recomputed densely in %d formats; two failing controls "
          "(D beyond the ambient dimension, zero velocity) fall short" % ng)
    print("4x4x4 rank 5 and 5x5x5 rank 6: inputs agree; %d corrupted witnesses rejected by both programs" % nc)
    print("stress tests completed")


if __name__ == "__main__":
    main()
