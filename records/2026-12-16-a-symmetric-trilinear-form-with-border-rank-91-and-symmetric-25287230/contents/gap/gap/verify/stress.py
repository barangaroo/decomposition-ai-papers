"""Recompute independently, check a boundary configuration, try corruptions."""
if not __debug__:
    raise RuntimeError("Verification requires assertions.")

from hashlib import sha256
from pathlib import Path
import subprocess
import sys

import rebuild
import second_core
import second_local
import slices
import symbolic


def fixed_rows(raw):
    # The same residues can come from a different rational construction.
    assert sha256(raw).hexdigest() == "554b6b6164c19005f2b9575aa1def9947e30b1335d426beec65ed907e66947d9", \
        "Unexpected reflection table"
    numbers = [[int(s) for s in line.split()] for line in raw.splitlines()]
    assert len(numbers) == 8 and all(len(line) == 18 for line in numbers)
    return numbers


def printed_rows():
    root = Path(__file__).resolve().parent
    raw = (root / "rows.txt").read_bytes()
    numbers = fixed_rows(raw)
    paper = root.parent / "paper" / "gap.md"
    if paper.exists():
        block = paper.read_text(encoding="utf-8").split(r"\begin{verbatim}", 1)[1]
        lines = block.split(r"\end{verbatim}", 1)[0].strip().splitlines()
        assert [[int(s) for s in line.split()] for line in lines] == numbers, \
            "Printed reflection table differs from rows.txt"
    return raw


def compare_frame(points):
    # Restore the first construction's block and column order. The second
    # construction reverses the blocks AND the eight columns within each.
    from fractions import Fraction
    from data import witness
    R, weights, labels = witness()
    assert R.shape == (91, 45) and len(points) == len(weights) == len(labels) == 91

    def rational(v):
        return Fraction(int(v.numerator), int(v.denominator))

    for i, (row, weight, label) in enumerate(points):
        j = 18*(4-i//18) + i % 18 if i < 90 else i
        assert len(row) == 45
        ordered = [row[0], *reversed(row[1:41]), *row[41:]]
        assert [rational(t) for t in ordered] == R[j].tolist(), ("point", i, j)
        assert rational(weight) == weights[j], ("weight", i, j)
        assert rational(label) == labels[j], ("label", i, j)


def reversed_sign(points, block):
    # Reflect the last local coordinate about its fixed offset in just
    # one block. The sign disappears from its Gram matrix.
    _, _, offset, _ = rebuild.design()[block]
    changed = list(points)
    for i in range(block * 18, (block + 1) * 18):
        row, weight, label = points[i]
        altered = row[:41] + [2*y - x for y, x in zip(offset, row[41:])]
        changed[i] = (altered, weight, label)
    assert changed != points
    rebuild.frame_checks(changed, report=False)

    def entry(table):
        return sum(weight * row[1 + 8*block]**2 * row[41] for row, weight, _ in table)

    assert entry(changed) != entry(points)
    return changed


def boundary():
    # Reconstruct the restriction of the actual fourth moment to the
    # apolar quadrics. This uses the whole table, without compression.
    from data import witness, mod
    from matrices import P, coords, inverse, kernel, mon, np, rank
    R, w, a = map(mod, witness())
    X = R[:, 1:]
    pairs = mon(44, 2)
    i, j = np.array(pairs).T
    B = X[:, i]*X[:, j] % P
    F = (X.T*w % P) @ B % P
    F[-1, -1] = (F[-1, -1]+3) % P
    I = kernel(F)
    assert I.shape == (990, 946)
    I0 = I @ kernel(I[-1:]) % P
    assert I0.shape == (990, 945)
    M = B @ I % P
    G = M.T @ (w[:, None]*M % P) % P
    assert rank(G) == 2
    M0 = B @ I0 % P
    assert not (M0.T @ (w[:, None]*M0 % P) % P).any()
    _, rows = coords(R.T)
    D = inverse(R[rows]) @ M0[rows] % P
    assert np.array_equal(R @ D % P, M0)
    # A common relation built by matching v_i on each tag, and a core
    # quadratic of leading coefficient one, corrected by tag squares.
    from data import core_data
    _, v, _, s, _ = core_data()
    total = np.zeros(990, dtype=np.int64)
    tag_squares = []
    for b in range(5):
        ids = np.flatnonzero((i >= 8*b) & (j < 8*(b+1)))
        tag_squares.extend(ids)
        T = F[:, ids]
        _, piv = coords(T)
        _, used = coords(T.T)
        rhs = np.append(np.zeros(40, dtype=np.int64), v[b])
        total[ids[piv]] = inverse(T[used][:, piv]) @ rhs[used] % P
    assert not (F @ total % P).any()
    q = np.zeros(990, dtype=np.int64)
    q[-1] = 1
    T = F[:, tag_squares]
    _, piv = coords(T)
    q[np.array(tag_squares)[piv]] = -inverse(T[:, piv]) @ F[:, -1] % P
    assert not (F @ q % P).any()
    f = B @ total % P
    D0 = inverse(R[rows]) @ f[rows] % P
    assert np.array_equal(R @ D0 % P, f)
    assert np.array_equal(v @ D0[-4:] % P, s)
    assert (f*w % P) @ (B @ q % P) % P == P-3
    print("Full 990-coordinate check of the exceptional fourth moment.", flush=True)


def corruptions(raw):
    from data import P
    from shared import base
    from matrices import np
    import finite
    import core
    import scalars
    seen = []

    def reject(fn, *args):
        try:
            fn(*args)
        except AssertionError:
            seen.append(1)
            return
        raise AssertionError("A deliberate corruption was accepted.")

    # This perturbation is invisible modulo p, including to all rank tests.
    assert raw.startswith(b"0 ")
    changed_rows = str(P).encode("ascii") + raw[1:]
    assert changed_rows != raw
    assert all((int(x)-int(y)) % P == 0 for x,y in zip(raw.split(),changed_rows.split()))
    reject(fixed_rows, changed_rows)
    x, w = rebuild.mirrors()
    points = rebuild.frame(x, w, rebuild.design())
    compare_frame(points)
    print("All 91 rational points, weights and labels agree entrywise.", flush=True)
    for block in range(5):
        reject(compare_frame, reversed_sign(points, block))
    reject(rebuild.frame_checks, points[:-1])
    a, b, c = points[0]
    reject(rebuild.frame_checks, [(a, b+1, c)]+points[1:])
    reject(rebuild.frame_checks, [(a, b, c+1)]+points[1:])
    z = list(a)
    z[1] += rebuild.F(1, 17)
    reject(rebuild.frame_checks, [(z, b, c)]+points[1:])
    A = second_local.cubic([[rebuild.red(t) for t in r] for r in x],
                           [rebuild.red(t) for t in w])
    lost_slice = A.copy()
    lost_slice[-1] = 0
    reject(second_local.lower, lost_slice)
    # Keep the polar test intact but create a nonzero element of the
    # variation kernel, the diagonal with entries given by degree.
    changed_private = A.copy()
    degree = np.array([1, 1, -1, -1, 0, 0, 0, 0], dtype=np.int64)
    mask = degree[:, None, None] + degree[None, :, None] + degree[None, None, :]
    changed_private[:8, :8, :8][mask != 0] = 0
    assert np.any(changed_private != A) and np.any(changed_private != lost_slice)
    second_local.lower(changed_private)
    assert second_local.variation_rank(changed_private) == 71
    reject(second_local.variations, changed_private)
    Ai, v, k, s, y, S = base()
    reject(core.gradient, np.zeros((4, 4, 4), dtype=np.int64))
    changed = Ai.copy()
    changed[0, 0, 0] += 1
    # A diagonal cube preserves the canonical curvature identity for
    # this table. Its disagreement with the original rows is detected
    # separately. A mixed perturbation already changes the identity.
    core.canonical(changed, v)
    reject(core.original, changed, v, s, y, S)
    for triple in [(0, 0, 1), (0, 1, 0), (1, 0, 0)]:
        changed[triple] += 1
    reject(core.canonical, changed, v)
    false = s.copy()
    false[1] = (false[1]+1) % P
    reject(scalars.infinity, (Ai, v, k, false, y, S))
    # Violate idempotence at each of the five locations. The first
    # four corruptions also change the fifth entry.
    t = np.zeros(25, dtype=np.int64)
    t[-1] = 1
    loc = np.array(finite.ordered(4))
    for j in range(5):
        t[:4] = 0
        if j == 4:
            t[0:2] = 1
        else:
            t[j] = 2
        reject(finite.force, np.prod(t[loc], axis=1).reshape(-1, 1))
    assert len(seen) == 21
    print("Rejected 21 deliberate corruptions.", flush=True)


def refusal():
    scripts = sorted(Path(__file__).resolve().parent.glob("*.py"))
    assert len(scripts) >= 2
    for src in scripts:
        result = subprocess.run([sys.executable, "-O", str(src)], capture_output=True,
                                text=True, timeout=10)
        assert result.returncode != 0 and "Verification requires assertions." in result.stderr
    print("Every Python verifier refused optimization.", flush=True)


def check():
    raw = printed_rows()
    refusal()
    corruptions(raw)
    boundary()
    second_local.check()
    second_core.check()
    symbolic.tangent()
    slices.check()
    print("Independent calculations and stress assertions hold.", flush=True)


if __name__ == "__main__":
    check()
