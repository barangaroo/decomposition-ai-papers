"""Check the certificate: every five-cell subset of the 7x7 grid is congruent to exactly one listed shape,
and each listed row satisfies the coset criterion of Lemma 2 for the reduced shape (Section 3).
Python 3.9+, standard library, exact integers."""
from collections import Counter
from itertools import combinations
from math import comb
import sys

from common import K, N, check_row, lift, motion, normalize, read_certificate, reduce_shape

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")


def classes():
    """Map every normalized five-cell set in the 7x7 box to the index of its orbit under the eight motions.
    Assert that the translates of the normalized sets are exactly the C(49,5) subsets of the grid."""
    cells = [(x, y) for x in range(N) for y in range(N)]
    orbit_of, count, placed = {}, 0, 0
    for S in combinations(cells, K):
        if min(x for x, _ in S) or min(y for _, y in S):
            continue
        S = tuple(sorted(S))
        placed += (N - max(x for x, _ in S)) * (N - max(y for _, y in S))
        if S in orbit_of:
            continue
        for e in range(8):
            T = normalize([motion(p, e) for p in S])
            assert max(max(p) for p in T) < N
            assert orbit_of.get(T, count) == count
            orbit_of[T] = count
        count += 1
    assert placed == comb(N * N, K), placed
    return orbit_of, count, placed


def verify(rows, orbit_of, count):
    hit = Counter()
    sizes = Counter()
    for X, abc, copies in rows:
        assert len(set(X)) == K and normalize(X) == X, X
        hit[orbit_of[X]] += 1
        sizes[check_row(X, abc, copies)] += 1
    assert len(rows) == count and set(hit) == set(range(count)) and max(hit.values()) == 1
    return sizes


def mixed_orientations(rows):
    """Number of lines in which some two listed copies are not related by a rotation and a translation.
    Rotations are R_0, R_3, R_5, R_6 (determinant +1). Copies are compared in the coordinates of X."""
    n = 0
    for X, abc, copies in rows:
        d, half, Y = reduce_shape(X)
        shapes = [normalize([lift(motion(p, e), d, half) for p in Y]) for e, _, _ in copies]
        turns = {normalize([motion(p, r) for p in shapes[0]]) for r in (0, 3, 5, 6)}
        n += any(s not in turns for s in shapes)
    return n


def main():
    orbit_of, count, placed = classes()
    rows = read_certificate()
    sizes = verify(rows, orbit_of, count)
    print(f"{placed} subsets, {len(orbit_of)} normalized sets, {count} classes")
    print("lines whose copies are not all related by rotations:", mixed_orientations(rows))
    by_m = Counter(f"{reduce_shape(X)[0]}{'H' if reduce_shape(X)[1] else 'I'}" for X, _, _ in rows)
    print("classes by M:", ", ".join(f"{k}: {v}" for k, v in sorted(by_m.items())))
    print("cosets per row:", ", ".join(f"{m}: {n}" for m, n in sorted(sizes.items())))
    print(f"CHECK OK: {count} classes covering all {placed} five-cell subsets of the 7x7 grid, "
          f"each listed tiling passes the coset test, largest index {max(sizes)}")


if __name__ == "__main__":
    sys.exit(main())
