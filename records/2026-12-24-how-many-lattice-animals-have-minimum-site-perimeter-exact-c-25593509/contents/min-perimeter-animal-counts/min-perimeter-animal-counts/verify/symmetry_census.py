"""Computational result 25: symmetry counts of Theorem 17 against actual shapes and explicit ideals.

1. Compiles minimizers.c with the system C compiler and lists every fixed polyhex with at most 14
   cells and every fixed polyomino with at most 16 cells of minimum site perimeter (Redelmeier's
   method; the totals of all animals are asserted to be the known numbers). For every listed shape it
   recomputes the site perimeter, applies every element of the point group directly to the cells, and
   compares, for each n, the histogram of exact stabilizers with symmetry.exact (Theorem 17), and the
   numbers of classes up to rotation and up to all motions with symmetry.count.
2. Enumerates order ideals of the quadrant and of both checkerboard posets up to 18 cells, counts the
   ideals and the transpose-invariant ones, and compares with the six corner series of Theorem 17.
3. At 28 larger sizes compares the total G of symmetry.count with the independent formulas of
   Theorems 1 and 3 (formulas.py).
4. Hexagonal grid beyond the census, at n = 22, 45, 49: lists every minimizer directly as a subset of a
   lattice hexagon with the minimum site perimeter and at most 6 more cells, keeping the subsets that are
   connected and have the minimum site perimeter (computed from the cells). Completeness is asserted by
   comparing the number found with Theorem 1 (formulas.py). Every point-group element is then applied to
   every shape and the stabilizer histogram and both class counts are compared with Theorem 17. At n = 22 and
   49 (not at n <= 14 or n = 45) a reflection-invariant envelope can carry a cut of at least two cells at a
   corner fixed by the reflection, where the self-conjugate series S and the partition series P differ
   (S_2 = 0, P_2 = 2).
Prints the counts up to rotation and up to all motions for n = 1..30 (Table 3 of the paper)."""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")
import os as _os, sys as _sys
_sys.path.insert(0, _os.path.dirname(_os.path.abspath(__file__)))
import itertools, os, subprocess, sys, time
from collections import Counter
from math import isqrt
import symmetry
from formulas import hex_count, square_count

SIZES = {4: 16, 6: 14}
TOTALS = {4: 141787644, 6: 239119557}     # all fixed polyominoes n<=16, polyhexes n<=14 (A001168, A001207)


def normalize(shape):
    p = sorted(shape)
    a, b = p[0]
    return tuple((x - a, y - b) for x, y in p)


def apply(d, shape, perm, sign):
    for x, y in shape:
        if d == 6:
            v = (x, y, -x - y)
            yield sign[0] * v[perm[0]], sign[1] * v[perm[1]]
        else:
            v = (x + y, x - y)
            u, w = (sign[j] * v[perm[j]] for j in (0, 1))
            assert (u + w) % 2 == 0
            yield (u + w) // 2, (u - w) // 2


def run_census(d, exe):
    out = subprocess.run([exe, str(d), str(SIZES[d]), "0", "1"], check=True, capture_output=True, text=True).stdout
    return out.splitlines()


def census(d, lines):
    """Check the listed minimizers of grid d; return the number of shapes."""
    slots = {j: set() for j in range(1, SIZES[d] + 1)}
    count = 0
    for line in lines:
        token, n, *rest = line.split()
        n = int(n)
        if token == "T":
            count += int(rest[0])
            continue
        assert token == "A" and len(rest) == 2 * n
        points = normalize(zip(map(int, rest[::2]), map(int, rest[1::2])))
        assert points not in slots[n] and len(set(points)) == n
        near = {(1, 0), (-1, 0), (0, 1), (0, -1)}
        if d == 6:
            near |= {(1, -1), (-1, 1)}
        ext = {(x + a, y + b) for x, y in points for a, b in near} - set(points)
        assert len(ext) == isqrt(d * 2 * n - (5 if d == 4 else 4)) + 1 + d // 2
        slots[n].add(points)
    assert count == TOTALS[d], (d, count)
    for n, shapes in slots.items():
        histogram = Counter()
        congruence, rots_seen = set(), set()
        for shape in shapes:
            images = [normalize(apply(d, shape, p, s)) for p, s in symmetry.group(d)]
            assert set(images) <= shapes
            histogram[frozenset(j for j, im in enumerate(images) if im == shape)] += 1
            congruence.add(min(images))
            if d == 4:
                rots = [normalize(((-y, x) if a else (x, y)) for x, y in shape) for a in (0, 1)]
                rots += [normalize((-x, -y) for x, y in t) for t in list(rots)]
            else:
                rots = [shape]
                for _ in range(5):
                    rots.append(normalize((-y, x + y) for x, y in rots[-1]))
            rots_seen.add(min(rots))
        predicted = symmetry.exact(d, n)
        assert Counter({k: v for k, v in predicted.items() if v}) == histogram, (d, n)
        assert symmetry.count(d, n) == (len(shapes), len(shapes) - histogram[frozenset([0])],
                                        len(rots_seen), len(congruence)), (d, n)
    return sum(len(v) for v in slots.values())


def ideals(e, cap):
    """Numbers of ideals and of transpose-invariant ideals by size. e = -1: quadrant (Young diagrams);
    e = 0, 1: the checkerboard poset of cells (i, j) with i + j = e mod 2."""
    step = [(1, 0), (0, 1)] if e == -1 else [(2, 0), (1, 1), (0, 2)]
    seeds = {(0, 0)} if e != 1 else {(0, 1), (1, 0)}
    level = {frozenset()}
    a, b = [], []
    for size in range(cap + 1):
        a.append(len(level))
        b.append(sum(all((j, i) in t for i, j in t) for t in level))
        if size == cap:
            break
        nxt = set()
        for t in level:
            cand = seeds | {(i + x, j + y) for i, j in t for x, y in step}
            for i, j in cand - t:
                if all(i < x or j < y or (i - x, j - y) in t for x, y in step):
                    nxt.add(t | {(i, j)})
        level = nxt
    return a, b


def check_series(e, cap):
    name = "P" if e == -1 else "F" + str(e)
    sym = "S" if e == -1 else "S" + str(e)
    a, b = ideals(e, cap)
    for typ, got in ((name, a), (sym, b)):
        ser = symmetry.series(typ, cap)
        assert all(got[x] == ser[x] for x in range(cap + 1)), (e, typ)
    return sum(a), sum(b)


HEX_NEAR = ((1, 0), (-1, 0), (0, 1), (0, -1), (1, -1), (-1, 1))
HEX_DIRECT = (22, 45, 49)


def hex_exterior(cells):
    s = set(cells)
    return {(x + a, y + b) for x, y in cells for a, b in HEX_NEAR} - s


def hex_connected(cells):
    s = set(cells)
    start = next(iter(s))
    seen, stack = {start}, [start]
    while stack:
        x, y = stack.pop()
        for a, b in HEX_NEAR:
            c = (x + a, y + b)
            if c in s and c not in seen:
                seen.add(c)
                stack.append(c)
    return len(seen) == len(s)


def hex_direct(n, extra=6):
    """All fixed polyhex minimizers with n cells, found as subsets of lattice hexagons
    {0<=x<=a, 0<=y<=b, s0<=x+y<=s1} that have the minimum site perimeter and n..n+extra cells."""
    p = isqrt(12 * n - 4) + 4
    envelopes = set()
    for a in range(n + extra):
        for b in range(n + extra):
            if a + b > 2 * isqrt(n + extra) + 6:
                break
            if (a + 1) * (b + 1) < n:
                continue
            for s0 in range(a + b + 1):
                for s1 in range(s0, a + b + 1):
                    cells = [(x, y) for x in range(a + 1) for y in range(b + 1) if s0 <= x + y <= s1]
                    if n <= len(cells) <= n + extra and len(hex_exterior(cells)) == p:
                        envelopes.add(normalize(cells))
    shapes = set()
    for env in envelopes:
        env = list(env)
        for removed in itertools.combinations(range(len(env)), len(env) - n):
            r = set(removed)
            cells = [c for i, c in enumerate(env) if i not in r]
            if len(hex_exterior(cells)) == p and hex_connected(cells):
                shapes.add(normalize(cells))
    return shapes, len(envelopes)


def check_hex_direct(n, shapes):
    """Compare the directly listed polyhex minimizers with Theorems 1 and 17."""
    assert len(shapes) == hex_count(n), (n, len(shapes))
    histogram = Counter()
    congruence, rots_seen = set(), set()
    for shape in shapes:
        images = [normalize(apply(6, shape, p, s)) for p, s in symmetry.group(6)]
        assert set(images) <= shapes
        histogram[frozenset(j for j, im in enumerate(images) if im == shape)] += 1
        congruence.add(min(images))
        rots = [shape]
        for _ in range(5):
            rots.append(normalize((-y, x + y) for x, y in rots[-1]))
        rots_seen.add(min(rots))
    predicted = symmetry.exact(6, n)
    assert Counter({k: v for k, v in predicted.items() if v}) == histogram, n
    assert symmetry.count(6, n) == (len(shapes), len(shapes) - histogram[frozenset([0])],
                                    len(rots_seen), len(congruence)), n
    return symmetry.count(6, n)


LARGER = [19, 25, 31, 57, 79, 113, 157, 183, 291, 386, 501, 719, 820, 975]


def main():
    t0 = time.time()
    here = os.path.dirname(os.path.abspath(__file__))
    exe = os.path.join(here, "minimizers_%d.bin" % os.getpid())
    subprocess.run(["cc", "-O2", "-o", exe, os.path.join(here, "minimizers.c")], check=True)
    try:
        lines = {d: run_census(d, exe) for d in (4, 6)}
    finally:
        os.remove(exe)
    shapes = {d: census(d, lines[d]) for d in (4, 6)}
    print(f"[1] shapes: {shapes[6]} polyhex minimizers (n <= {SIZES[6]}) and {shapes[4]} polyomino minimizers "
          f"(n <= {SIZES[4]}); stabilizer histograms, rotation classes and congruence classes agree with Theorem 17 "
          f"at every n; all {TOTALS[6]} + {TOTALS[4]} animals enumerated")
    ideal_totals = [check_series(e, 18) for e in (-1, 0, 1)]
    print(f"[2] corner series: P, S, F0, S0, F1, S1 agree with explicit ideals up to 18 cells "
          f"(ideals visited: {', '.join(str(x[0]) for x in ideal_totals)}; transpose-invariant: "
          f"{', '.join(str(x[1]) for x in ideal_totals)})")
    for d, ref in ((6, hex_count), (4, square_count)):
        for n in LARGER:
            G, J, rot, free = symmetry.count(d, n)
            assert G == ref(n) and 0 <= J <= G and free <= rot <= G and 2 * d * free >= G + J, (d, n)
    print(f"[3] totals G of Theorem 17 equal Theorems 1 and 3 at {2 * len(LARGER)} larger sizes up to n = {LARGER[-1]}")
    for n in HEX_DIRECT:
        shapes, envs = hex_direct(n)
        G, J, rot, free = check_hex_direct(n, shapes)
        print(f"[4] hexagonal n = {n}: {G} minimizers listed directly from {envs} hexagons (total equals Theorem 1); "
              f"stabilizer histogram, J = {J}, {rot} classes up to rotation and {free} up to all motions agree with Theorem 17")
    for d, label in ((6, "hexagonal"), (4, "square")):
        rows = [symmetry.count(d, n) for n in range(1, 31)]
        print(f"    {label} n=1..30 symmetric J: " + ", ".join(str(r[1]) for r in rows))
        print(f"    {label} n=1..30 up to rotation: " + ", ".join(str(r[2]) for r in rows))
        print(f"    {label} n=1..30 up to rotation and reflection: " + ", ".join(str(r[3]) for r in rows))
    print(f"time {time.time() - t0:.1f} s")
    print("SYMMETRY CENSUS: ALL CHECKS SUCCEEDED")


if __name__ == "__main__":
    main()
