"""Try to break the result. Every check asserts.
1. Count the classes again by Burnside's lemma (no enumeration of shapes).
2. Rebuild actual tilings of the given shapes X in their own coordinates, in Python, without Lemma 1 or 2,
   for every data record with M != I, for data records 1, 26, 51, ... and for the record with m = 60.
3. Test Lemma 2 against brute force and the conjugation step of Lemma 1 on integer matrices.
4. Corrupt the certificate in several ways and require each to be rejected: by an assertion in check.py's tests
   or the Python torus rebuild, by torus.py's format check ("malformed line"), and by the compiled torus.cpp after a
   passing control run, each with its expected "TORUS FAIL" message.
5. Require every program to refuse python -O."""
from collections import Counter
from itertools import combinations, product
from math import comb, gcd
import random
import subprocess
import sys
from pathlib import Path

import check
from common import CERT, K, N, check_row, lattice_tag, lift, motion, normalize, read_certificate, reduce_shape

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")
HERE = Path(__file__).resolve().parent


# 1. Burnside ----------------------------------------------------------------------------------
def box_motion(e, w, h):
    """Motion e as a permutation of the w-by-h box, or None if it does not map the box to itself."""
    if e & 4 and w != h:
        return None
    perm = {}
    for x, y in product(range(w), range(h)):
        p = motion((x, y), e)
        # The image of the box has the same size (w = h when e swaps); move it back onto the box.
        perm[(x, y)] = (p[0] + (w - 1 if e & 1 else 0), p[1] + (h - 1 if e & 2 else 0))
    assert sorted(perm.values()) == sorted(perm)
    return perm


def fixed_sets(perm, w, h):
    """Number of K-sets fixed by perm that meet all four sides of the box (inclusion-exclusion over sides)."""
    seen, cycles = set(), []
    for p in perm:
        if p in seen:
            continue
        cyc, q = [], p
        while q not in seen:
            seen.add(q)
            cyc.append(q)
            q = perm[q]
        cycles.append(cyc)
    sides = [lambda p: p[0] == 0, lambda p: p[0] == w - 1, lambda p: p[1] == 0, lambda p: p[1] == h - 1]
    total = 0
    for mask in range(16):
        avoid = [s for i, s in enumerate(sides) if mask >> i & 1]
        ways = [1] + [0] * K
        for cyc in cycles:
            if any(s(p) for s in avoid for p in cyc):
                continue
            n = len(cyc)
            for t in range(K, n - 1, -1):
                ways[t] += ways[t - n]
        total += (-1) ** bin(mask).count("1") * ways[K]
    return total


def burnside():
    per_motion = Counter()
    weighted = 0
    for w, h in product(range(1, N + 1), repeat=2):
        for e in range(8):
            perm = box_motion(e, w, h)
            if perm is None:
                continue
            f = fixed_sets(perm, w, h)
            per_motion[e] += f
            if e == 0:
                weighted += f * (N + 1 - w) * (N + 1 - h)
    classes = sum(per_motion.values())
    assert classes % 8 == 0
    assert per_motion[0] == 582540 and weighted == comb(N * N, K)
    return classes // 8, [per_motion[e] for e in range(8)]


# 2. Direct tilings in the coordinates of X ----------------------------------------------------
def direct_torus(X, abc, copies):
    """Build the copies of X (not of Y), repeat them over M(L) and cover a torus of side k*d*m once."""
    a, b, c = abc
    m = a * c
    d, half, Y = reduce_shape(X)
    k = 2 if half else 1
    side = k * d * m
    orbit = {normalize([motion(p, e) for p in X]) for e in range(8)}
    for e, u, v in copies:
        cp = [lift((q[0] + u, q[1] + v), d, half) for q in (motion(p, e) for p in Y)]
        assert normalize(cp) in orbit, (X, abc)  # each copy is congruent to X
    # The residues of the lattice M(L) modulo side, found by closure under its two generators.
    gens = [lift((a, 0), d, half), lift((b, c), d, half)]
    residues = {(0, 0)}
    frontier = [(0, 0)]
    while frontier:
        p = frontier.pop()
        for g in gens:
            q = ((p[0] + g[0]) % side, (p[1] + g[1]) % side)
            if q not in residues:
                residues.add(q)
                frontier.append(q)
    assert len(residues) * m * k * d * d == side * side
    cover = Counter()
    for e, u, v in copies:
        cp = [lift((q[0] + u, q[1] + v), d, half) for q in (motion(p, e) for p in Y)]
        for ox, oy in residues:
            for x, y in cp:
                cover[((x + ox) % side, (y + oy) % side)] += 1
    # The tiling of X is obtained by translating this pattern to every coset of M Z^2.
    shifts = [(dx, dy) for dx in range(k * d) for dy in range(d)]
    full = Counter()
    for (x, y), n in cover.items():
        for dx, dy in shifts:
            full[((x + dx) % side, (y + dy) % side)] += n
    assert len(full) == side * side and set(full.values()) == {1}, (X, abc)
    return side


def sample_rows(rows):
    picked = []
    for n, (X, abc, copies) in enumerate(rows):
        d, half, Y = reduce_shape(X)
        if d > 1 or half or n % 25 == 0 or abc[0] * abc[2] == 60:
            picked.append((X, abc, copies))
    return picked


# 3. Lemma 2 by brute force; Lemma 1 conjugation --------------------------------------------------
def lemma2_bruteforce(trials=300):
    rnd = random.Random(1)
    for _ in range(trials):
        a, c = rnd.randint(1, 12), rnd.randint(1, 12)
        b = rnd.randrange(a)
        for _ in range(40):
            p = (rnd.randint(-50, 50), rnd.randint(-50, 50))
            q = (rnd.randint(-50, 50), rnd.randint(-50, 50))
            dx, dy = p[0] - q[0], p[1] - q[1]
            in_lattice = dy % c == 0 and (dx - (dy // c) * b) % a == 0
            assert (lattice_tag(p, a, b, c) == lattice_tag(q, a, b, c)) == in_lattice
        tags = {lattice_tag((x, y), a, b, c) for x in range(a * c) for y in range(a * c)}
        assert len(tags) == a * c  # the index of L is ac


def lemma1_conjugation():
    mats = [((1 if not e & 4 else 0) * (-1 if e & 1 else 1), (1 if e & 4 else 0) * (-1 if e & 1 else 1),
             (1 if e & 4 else 0) * (-1 if e & 2 else 1), (1 if not e & 4 else 0) * (-1 if e & 2 else 1))
            for e in range(8)]
    for e, R in enumerate(mats):  # R matches motion()
        for p in [(1, 0), (0, 1), (2, 3)]:
            assert motion(p, e) == (R[0] * p[0] + R[1] * p[1], R[2] * p[0] + R[3] * p[1])
    S = set(mats)
    for R in mats:  # H R H / 2 with H = [[1,1],[1,-1]]
        a, b, c, d = R
        HR = (a + c, b + d, a - c, b - d)
        C = ((HR[0] + HR[1]) // 2, (HR[0] - HR[1]) // 2, (HR[2] + HR[3]) // 2, (HR[2] - HR[3]) // 2)
        assert all(v % 2 == 0 for v in (HR[0] + HR[1], HR[0] - HR[1], HR[2] + HR[3], HR[2] - HR[3]))
        assert C in S
    return len(S)


# 4. Mutations ---------------------------------------------------------------------------------------
def rejects(fn):
    try:
        fn()
    except AssertionError:
        return True
    return False


def mutations(rows, orbit_of, count):
    rnd = random.Random(7)
    big = [i for i, r in enumerate(rows) if r[1][0] * r[1][2] >= 20]
    tests = []
    for i in rnd.sample(big, 4):
        X, abc, cps = rows[i]
        tests.append(lambda X=X, abc=abc, cps=cps: check_row(X, abc, cps[:1] + cps[:-1]))         # duplicated copy
        tests.append(lambda X=X, abc=abc, cps=cps: check_row(X, (abc[0], (abc[1] + 1) % abc[0], abc[2]), cps)
                     if abc[0] > 1 else check_row(X, (abc[0], abc[1], abc[2] + 5), cps))          # other lattice
        e, u, v = cps[-1]
        Y = reduce_shape(X)[2]
        f = next(f for f in range(8)  # a motion that changes the last copy, not only relabels it
                 if normalize([motion(p, f) for p in Y]) != normalize([motion(p, e) for p in Y]))
        tests.append(lambda X=X, abc=abc, cps=cps, f=f, u=u, v=v:
                     check_row(X, abc, cps[:-1] + [(f, u, v)]))                                    # reoriented copy
        tests.append(lambda X=X, abc=abc, cps=cps, e=e, u=u, v=v:
                     check_row(X, abc, cps[:-1] + [(e, u, v + 1)]))                                # shifted copy
    tests.append(lambda: check.verify(rows[1:], orbit_of, count))                                  # class dropped
    tests.append(lambda: check.verify(rows[:1] + rows[:-1], orbit_of, count))                      # class repeated
    j = next(i for i, r in enumerate(rows) if reduce_shape(r[0])[1] and r[1][0] * r[1][2] > 5)
    X, abc, cps = rows[j]
    other = next(r[0] for r in rows if not reduce_shape(r[0])[1] and reduce_shape(r[0])[0] == 1)
    tests.append(lambda: check_row(other, abc, cps))                                               # wrong shape
    tests.append(lambda: direct_torus(X, abc, cps[:-1] + [cps[0]]))                                # direct check
    n = sum(rejects(t) for t in tests)
    assert n == len(tests), (n, len(tests))
    # The compiled check, built once. A control run on the true data must pass; each corrupted input must then be
    # rejected with its specific diagnostic: an assertion inside torus.cpp, or the format check of torus.py.
    import tempfile
    import torus
    text = CERT.read_text(encoding="ascii")
    with tempfile.TemporaryDirectory() as tmp:
        prog = torus.compile_checker(tmp)
        good = torus.stream(CERT)
        run = lambda data: subprocess.run([prog], input=data, capture_output=True)
        ok = run(good)
        assert ok.returncode == 0 and ok.stdout.startswith(b"TORUS OK"), ok.stderr[-300:]
        lines = text.splitlines()
        k = next(i for i, l in enumerate(lines) if not l.startswith("#") and l.count("@") >= 4)
        head, lat, cps = lines[k].split("|")
        c = cps.split()
        dup = lines[:k] + ["|".join([head, lat, " " + " ".join(c[:1] + c[:-1])])] + lines[k + 1:]
        bad = Path(tmp) / "mutated_tilings.txt"   # private temporary directory
        bad.write_text("\n".join(dup) + "\n", encoding="ascii")
        dup_stream = torus.stream(bad)
        top = int(subprocess.run([prog, "--limits"], capture_output=True, check=True).stdout)
        assert top >= 2 ** 63 - 1
        last = good[:good.rstrip().rindex(b" ") + 1]
        first = b"5 1 1 1 0 0 0\n"                     # the first record's lattice and its only copy (e, u, v)
        assert first in good
        sub = lambda new: good.replace(first, new, 1)
        out = b"TORUS FAIL: copy motion or translation out of range"
        raw = [(dup_stream, b"TORUS FAIL: a torus cell is covered twice"),            # duplicated copy
               (good + b"+", b"TORUS FAIL: unreadable input in the shape"),           # partial token, shape stage
               (sub(b"%d 1 1 1 0 0 0\n" % (top + 1)),
                b"TORUS FAIL: unreadable input in the lattice"),                       # overflow, lattice stage
               (last + str(top + 1).encode() + b"\n",
                b"TORUS FAIL: unreadable input in a copy"),                            # largest long long + 1
               (last + str(top).encode() + b"\n", out),                              # largest long long: read, too big
               (good.replace(b"0 0 0 1 0 2 0 3 0 4 ", b"0 0 0 1 0 2 0 3 0 7 ", 1),
                b"TORUS FAIL: a shape cell lies outside the grid")]                    # shape cell out of the grid
        raw += [(good.replace(b"0 0 0 1 0 2 0 3 0 4 ", b"1 0 1 1 1 2 1 3 1 4 ", 1),
                 b"TORUS FAIL: a shape is not normalized"),                            # translated shape
                (good.replace(b"0 0 0 1 0 2 0 3 0 4 ", b"0 1 0 0 0 2 0 3 0 4 ", 1),
                 b"TORUS FAIL: a shape is not normalized")]                            # cells out of order
        big = 2 ** 32
        for field, values in ((0, (-1, 8, big)), (1, (-1001, 1001, -big)), (2, (-1001, 1001, big))):
            for value in values:
                w = [0, 0, 0]
                w[field] = value
                raw.append((sub(b"5 1 1 1 %d %d %d\n" % tuple(w)), out))  # bounds and +-2^32
        assert len({data for data, _ in raw} | {good}) == len(raw) + 1
        n_raw = 0
        for data, needle in raw:
            r = run(data)
            assert r.returncode != 0 and b"TORUS OK" not in r.stdout
            needles = needle if isinstance(needle, tuple) else (needle,)
            assert any(x in r.stderr for x in needles), (needle, r.stderr[-300:])
            n_raw += 1
    malformed = 0
    for extra in ("X,0 1,1 | 5 0 1 | 0@0,0", "0,01,1 2,2 3,3 4,4 | 5 0 1 | 0@0,0"):
        with tempfile.TemporaryDirectory() as tmp:
            bad = Path(tmp) / "mutated_tilings.txt"
            bad.write_text(text + extra + "\n", encoding="ascii")
            try:
                torus.stream(bad)
            except SystemExit as e:
                assert str(e).startswith("malformed line"), e
                malformed += 1
    assert malformed == 2
    n += n_raw + malformed
    return n


# 5. -O refusal ---------------------------------------------------------------------------------------
def refusals():
    n = 0
    for f in sorted(HERE.glob("*.py")):
        r = subprocess.run([sys.executable, "-O", str(f)], capture_output=True, cwd=HERE)
        assert r.returncode != 0 and b"Verification requires assertions" in r.stderr, f.name
        n += 1
    return n


def main():
    classes, fixed = burnside()
    orbit_of, count, placed = check.classes()
    assert classes == count == 73413
    print("Burnside fixed counts by motion:", fixed)
    rows = read_certificate()
    picked = sample_rows(rows)
    cells = sum(direct_torus(*r) ** 2 for r in picked)
    lifted = sum(1 for X, _, _ in picked if reduce_shape(X)[0] > 1 or reduce_shape(X)[1])
    lemma2_bruteforce()
    assert lemma1_conjugation() == 8
    small = [normalize(S) for S in combinations([(x, y) for x in range(3) for y in range(3)], K)]
    assert all(normalize(S) in orbit_of for S in small)
    m = mutations(rows, orbit_of, count)
    r = refusals()
    print(f"STRESS OK: Burnside count {classes}, {len(picked)} tilings rebuilt directly ({lifted} with a "
          f"rescaled or rotated reduced shape, {cells} torus cells), Lemma 2 against brute force on 300 random lattice draws, "
          f"{m} mutations rejected, {r} -O refusals")


if __name__ == "__main__":
    sys.exit(main())
