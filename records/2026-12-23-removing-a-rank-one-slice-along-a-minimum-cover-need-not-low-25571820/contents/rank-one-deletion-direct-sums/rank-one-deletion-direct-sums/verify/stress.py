"""Stress tests (independent recomputation, boundary cases, mutations, -O refusal).

Each check asserts. The independent recomputations use other methods than check.py:
determinant expansion, explicit shift operators over GF(2) and GF(3), parameter counts
without cancellation, ordered generators, local assignments, a ternary model, a subset
search for R(U), and an exact squared comparison for the ceiling in Corollary 5.
Run from this directory: python3 stress.py
"""
from itertools import combinations, permutations, product
from math import isqrt, prod
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess
import sys

import check  # carries the __debug__ guard

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

HERE = Path(__file__).resolve().parent
MUTATIONS = 0
EXCLUDED = 0


def must_fail(label, thunk):
    global MUTATIONS
    try:
        thunk()
    except (AssertionError, ValueError):
        MUTATIONS += 1
        return
    raise AssertionError(f"mutation accepted: {label}")


# ------------------------------------------------------------ independent recomputation
def determinant(columns):
    d = len(columns)
    val = 0
    for p in permutations(range(d)):
        inv = sum(i > j for a, i in enumerate(p) for j in p[a + 1:])
        val += (-1) ** inv * prod(columns[i][p[i]] for i in range(d))
    return val


def corner():
    """Triangular model by a 4x4 minor on the two even sites of each output block."""
    count = 0
    for x, y, z, t in product(product(range(2), repeat=4), repeat=4):
        l = ((1, x[0], 0, x[1]), (0, x[2], 1, x[3]))
        r = ((1, y[0], 0, y[1]), (0, y[2], 1, y[3]))
        full = [c + (0,) * 4 for c in l] + [z + r[0], t + r[1]]
        assert determinant([tuple(c[j] for j in (0, 2, 4, 6)) for c in full]) == 1
        count += 1
    assert count == 2 ** 16
    return count


def operators(f):
    """Four sites, two features; some basis input gives a full 2-dim image on sites 1,2."""
    mats = list(product(range(f), repeat=4))
    count = 0
    for hh, g in product(mats, repeat=2):
        j = 0 if hh[0] or hh[2] else 1
        vectors = []
        for source, feature in product(range(4), range(2)):
            out = [0] * 4
            out[(source + 1) % 4] = hh[2 * feature + j]
            out[source] = int(feature == j)
            out[(source - 1) % 4] = g[2 * feature + j]
            vectors.append(tuple(out[1:3]))
        assert any((a * d - b * c) % f for (a, b), (c, d) in product(vectors, repeat=2))
        count += 1
    assert count == f ** 8
    return count


def arithmetic():
    """Parameter count of Lemma 6 summed term by term, and B from the two endpoints."""
    for m in range(64, 4098, 2):
        grid, side, cols = m ** 4, m * m, m ** 3
        usable = (2 * side - 2) * (side // 2)
        feats = cols // 2
        target = grid - 20 * cols
        total = grid * cols
        used = (2 * grid) * (4 * side) + 3 * cols * feats + target * feats + total - usable * feats
        assert total - used == (m - 1) * m ** 5 // 2 > 2
        assert total - used == check.construction_sizes(m)[3]
        for d in (1, 11 * side * cols, 22 * side * cols):
            start, end = 2 * d + grid + 2 * side, d + 2 * (target + 1)
            assert d - (start - end) == (m - 40) * cols - 2 * side + 2 == check.construction_sizes(m)[4]
    return 2017


def echelon(rows):
    pivots = {}
    for row in rows:
        while row:
            i = (row & -row).bit_length() - 1
            if i in pivots:
                row ^= pivots[i]
            else:
                pivots[i] = row
                break
    return len(pivots)


def restore_ordered():
    """Restoration of Corollary 2 on ordered generator lists (zero and repeated rows allowed)."""
    runs = 0
    for dim in (1, 2):
        designated = [1 << i for i in range(dim)]
        for extras in product(range(0, 32, 1 << dim), repeat=2):
            a = designated + list(extras)
            for mask in range((1 << dim) - 1, 32, 1 << dim):
                readd = [1 << i for i in range(dim, 5) if (mask >> i) & 1]
                s = [x & ~mask for x in a]
                section = [x >> dim << dim for x in a]
                assert echelon(s + readd + section) == echelon(s + readd)
                assert echelon(section) + dim == echelon(a)
                assert echelon(s) + mask.bit_count() == echelon(a + readd)
                runs += 1
    assert runs == 4608
    return runs


def local_pairs():
    """Lemma 14 model by local assignments on u, v and u+v (no annihilator computation)."""
    seen = 0
    for a in range(1, 16):
        for b in set(range(1, 16)) - {a}:
            u = {0, a, b, a ^ b}
            for c in set(range(16)) - u:
                for d in set(range(16)) - u - {t ^ c for t in u}:
                    v = {0, c, d, c ^ d}
                    w = {0, a ^ c, b ^ d, a ^ b ^ c ^ d}
                    hull = {(i, j) for i in u for j in v if i ^ j in w}
                    assert hull == {(0, 0), (a, c), (b, d), (a ^ b, c ^ d)}
                    seen += 1
    assert seen == 20160 == check.joint_pairs()
    return seen


def prune_dual():
    normal_spaces = {frozenset({0})}
    for a in range(1, 64):
        normal_spaces.add(frozenset({0, a}))
        for b in range(a + 1, 64):
            normal_spaces.add(frozenset({0, a, b, a ^ b}))
    low = 0
    for normals in normal_spaces:
        ops = [(i, j) for i, j in product(range(8), repeat=2)
               if all((((i << 3) | j) & z).bit_count() % 2 == 0 for z in normals)]
        images = [set(i for i, j in ops), set(j for i, j in ops), set(i ^ j for i, j in ops)]
        if min(map(len, images)) < 4:
            low += 1
        else:
            assert 4 * sum(0 not in (i, j) and i != j for i, j in ops) >= len(ops)
    assert (len(normal_spaces), low) == (715, 21) == check.pruning()
    return low


def ternary_star():
    ops = [((1, 0, 0, 0, 0), (0, 0, 1, 0, 0), (0, 0, 0, 1, 1)),
           ((0, 1, 0, 0, 0), (0, 0, 0, 1, 0), (0, 0, 1, 0, 1))]
    join = lambda a, b, i, j: tuple((i * x + j * y) % 3 for x, y in zip(a, b))
    actual = {tuple(join(x, y, i, j) for x, y in zip(*ops)) for i, j in product(range(3), repeat=2)}
    values = [set(t[i] for t in actual) for i in range(3)]
    sums = [{join(t[0], t[j], 1, 1) for t in actual} for j in (1, 2)]
    local = {t for t in product(*values) if all(join(t[0], t[j], 1, 1) in sums[j - 1] for j in (1, 2))}
    assert local == actual and len(actual) == 9
    return 9


def block_losses():
    """Minimum over all row counts of s + floor(n/rows) h, compared with the squared bound."""
    for n in range(1, 1001):
        h = ((n + 1) // 2 - 1) // 2
        assert h == (n - 1) // 4
        v = n * h
        for rows in range(1, n + 2):
            v = min(v, ((rows - 1) * n) // 2 + 1 + (n // rows) * h)
        assert (2 * v + n + 2 * h) ** 2 >= 8 * n * n * h
        if n >= 5:
            diff = 8 * n - 32 * h - 9
            assert diff <= 0 or diff * diff <= 1152 * h
    return 1000


def quarter_k(e):
    """Least t >= ceil(sqrt(e)+e^(1/4)/(2 sqrt 2)-1) via 64 (t+1-sqrt e)^4 >= e, exact up to a
    30-digit bracket of sqrt(e); the integer cases e = 64 j^4 are handled exactly."""
    j = isqrt(isqrt(e // 64))
    for jj in (j, j + 1):
        if 64 * jj ** 4 == e:
            return 8 * jj * jj + jj - 1
    S = 10 ** 30
    s_lo = isqrt(e * S * S)
    t = isqrt(e) - 1
    while True:
        a = t + 1
        if a * a >= e:
            lo = 64 * (a * a * S + e * S - 2 * a * (s_lo + 1)) ** 2
            hi = 64 * (a * a * S + e * S - 2 * a * s_lo) ** 2
            if lo >= e * S * S:
                return t
            assert hi < e * S * S, ("undecided", e)
        t += 1


def li_k(e):
    """Li (3.2) for e >= 21 via the closed form with an integer square root."""
    r = isqrt(4 * e + 1)
    r = r if r * r == 4 * e + 1 else r + 1
    return -((1 - r) // 2)  # ceil((r - 1)/2)


def li_full(e):
    """Li, arXiv:2611.04502v1, (3.2), all three branches, written out from the definition:
    0 for e <= 4; e - 4 for 5 <= e <= 20; e - ceil((sqrt(4e+1)-1)/2) for e >= 21."""
    if e <= 4:
        return 0
    if e <= 20:
        return e - 4
    return e - li_k(e)


def bounds_recomputed():
    for e in range(0, 30001):
        assert li_full(e) == check.li_cre(e), e
    for e in range(1, 30001):
        k5 = max(1 + check.ceil_sqrt(e + 1), quarter_k(e))
        assert max(0, e - k5) == check.corollary5_bound(e), e
        if e >= 21:
            assert e - li_k(e) == check.li_cre(e), e
    return 30000


def r_bruteforce_2x2():
    """R(U) for all 67 binary subspaces of 2x2 matrices by searching sets of rank-one matrices."""
    prods = check.products2(2, 2)
    worst = 0
    for u in check.subspaces2(4):
        best = None
        for size in range(0, 5):
            for combo in combinations(prods, size):
                span = {0}
                for v in combo:
                    span |= {x ^ v for x in span}
                if u <= span:
                    best = size
                    break
            if best is not None:
                break
        worst = max(worst, best - (len(u).bit_length() - 1))
    assert worst == 1 == check.matrix_space_excess(2, 2)[0]
    return 67


# --------------------------------------------------------------------- boundary cases
def boundary_cases():
    for e in range(0, 5):
        assert check.theorem3_bound(e) == check.corollary5_bound(e) == check.li_cre(e) == 0
    assert check.theorem3_bound(5) == check.li_cre(5) == 1
    assert check.theorem3_bound(8) == check.li_cre(8) == 4 and check.theorem3_bound(9) == 4 < check.li_cre(9)
    for j in range(0, 40):  # the only integer values of the quantity in (4)
        assert check.quarter_ceiling(64 * j ** 4) == 8 * j * j + j - 1 == quarter_k(64 * j ** 4)
    # (13) cannot be lowered at (l,u) = (2,2) or (2,3): both maxima are attained
    assert check.matrix_space_excess(2, 2)[0] == (2 - 1) * (2 - 1)
    assert check.matrix_space_excess(2, 3)[0] == (2 - 1) * (3 - 1)
    # the hypotheses on sizes are needed: B <= 0 at m = 40, and (A.3) fails at n = 20
    global EXCLUDED
    before = MUTATIONS
    must_fail("construction at m=40", lambda: check.construction_sizes(40))
    must_fail("auxiliary bounds at n=20", lambda: check.auxiliary_inequalities(20))
    EXCLUDED = MUTATIONS - before
    # the selector needs the one-step shift; separate independence is not enough in Lemma 14
    check.MUTANT = True
    must_fail("selector without shift", lambda: check.selector(4))
    must_fail("separately independent pairs", check.joint_pairs)
    check.MUTANT = False


# ------------------------------------------------------------------ source mutations
SOURCE_MUTATIONS = [
    ("q, h = N - 20 * p, p // 2", "q, h = N - 19 * p, p // 2", "construction_sizes(64)"),
    ("B = 2 * (q + 1) - N - 2 * n", "B = 2 * (q + 1) + 1 - N - 2 * n", "construction_sizes(64)"),
    ("assert rank2(cols) >= 2 * (q + 1)", "assert rank2(cols) >= 2 * (q + 1) + 1", "triangular()"),
    ("left = plus(digested, restore)", "left = plus(digested, {0})", "restoration()"),
    ("            if l == u == 3 or min(l, u) >= 4:\n                excess -= 1",
     "            if min(l, u) >= 4:\n                excess -= 1", "rectangle_arithmetic()"),
    ("assert delta <= max(0, k * (k - 3))", "assert delta <= max(0, k * (k - 3) - 1)", "rectangle_arithmetic()"),
    ("loss = s + (n // r) * h", "loss = s + 0 * h", "block_inequalities()"),
    ("r = max(1, (2 * s + n - 1) // n)", "r = max(1, (2 * s) // n)", "block_inequalities()"),
    ("assert value == 6,", "assert value == 7,", "joint_pairs()"),
    ("        return e - 4\n", "        return e - 5\n", "comparison_table()"),
    ("        return e - 4\n", "        return e - 3\n", "comparison_table()"),
    ("lo = r2_lo * SCALE + (r4_lo * SCALE ** 2) // (s8_lo + 1) - SCALE ** 2",
     "lo = r2_lo * SCALE + (r4_lo * SCALE ** 2) // (s8_lo + 1) - 2 * SCALE ** 2", "comparison_table()"),
]


def source_mutations():
    global MUTATIONS
    src = (HERE / "check.py").read_text()
    with TemporaryDirectory() as tmp:
        for old, new, call in SOURCE_MUTATIONS:
            assert src.count(old) == 1, old
            Path(tmp, "check_mut.py").write_text(src.replace(old, new))
            run = subprocess.run([sys.executable, "-B", "-c", f"import check_mut as c; c.{call}"],
                                 cwd=tmp, capture_output=True, text=True, timeout=120)
            assert run.returncode != 0 and "AssertionError" in run.stderr, (old, run.stderr[-300:])
            MUTATIONS += 1
    # sanity: the unmutated module passes the same calls
    for _, _, call in SOURCE_MUTATIONS:
        eval("check." + call)


def optimized_python_refused():
    for name in ("check.py", "stress.py"):
        run = subprocess.run([sys.executable, "-O", str(HERE / name)], capture_output=True, text=True, timeout=60)
        assert run.returncode != 0 and "Verification requires assertions" in run.stderr, name
    run = subprocess.run([sys.executable, str(HERE / "check.py"), "--mutate"], capture_output=True, text=True, timeout=120)
    assert run.returncode != 0 and "lost a leading equation" in run.stderr


if __name__ == "__main__":
    parts = [corner(), operators(2), operators(3), arithmetic(), restore_ordered(), local_pairs(),
             prune_dual(), ternary_star(), block_losses(), bounds_recomputed(), r_bruteforce_2x2()]
    boundary_cases()
    source_mutations()
    optimized_python_refused()
    assert EXCLUDED == 2 and MUTATIONS - EXCLUDED == 14
    print(f"Independent recomputations agree: {parts[0]} triangular minors, {parts[1]} and {parts[2]} "
          f"shift operators,")
    print(f"{parts[4]} ordered restorations, {parts[5]} local pair tests, {parts[9]} excess bounds.")
    print(f"Boundary cases checked; {EXCLUDED} out-of-range parameter choices fail as expected.")
    print(f"Rejected {MUTATIONS - EXCLUDED} mutations; optimized execution refused.")
