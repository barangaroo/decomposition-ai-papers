"""Exact checks of the projected exterior flattening used in Sections 2, 4 and 5.

Run:  python3 verify_projected_ranks.py      (standard library only; under 1 s)
Exit status 0 only if every assertion holds.
"""
import random
import sys
import time

from common_exact import (PAIRS, SPECIAL_KERNEL, SPECIAL_PROJECTION, TRIPLES,
                          coordinate_projection, projected_map, rank_mod_p, rank_rational)

# Witness on the quartic cone: T_abc depends only on k = #{indices equal to 5} and
# j = sum of the other indices; CONE[k][j] is that value.
CONE = (
    (19, 11, 78, 85, 66, 80, 77, 1, 49, 7, 9, 50, 52),
    (83, 52, 26, 100, 31, 71, 72, 12, 4),
    (9, 83, 100, 97, 79),
    (80,),
)


def cone_tensor(a, b, c):
    idx = (a, b, c)
    return CONE[idx.count(5)][sum(x for x in idx if x != 5)]


def pencil_tensor(t):
    """Symmetric tensor with T_013 = 1, T_044 = -1, T_122 = 1, T_245 = 1, T_355 = 1 (and permutations), T_555 = t."""
    base = {(0, 1, 3): 1, (0, 4, 4): -1, (1, 2, 2): 1, (2, 4, 5): 1, (3, 5, 5): 1, (5, 5, 5): t}

    def tensor(a, b, c):
        return base.get(tuple(sorted((a, b, c))), 0)
    return tensor


def gram(tensor, proj):
    """B(e_a*(x)w, e_b*(x)w') = coefficient of e_0^...^e_4 in pi(T(a,b,.)) ^ w ^ w'."""
    def wedge_sign(seq):
        if len(set(seq)) < len(seq):
            return 0
        s = 1
        seq = list(seq)
        for i in range(len(seq)):
            for j in range(i + 1, len(seq)):
                if seq[i] > seq[j]:
                    s = -s
        return s
    g = [[0] * 60 for _ in range(60)]
    for a in range(6):
        for b in range(6):
            vec = [sum(proj[k][c] * tensor(a, b, c) for c in range(6)) for k in range(5)]
            for m, w in enumerate(PAIRS):
                for n, w2 in enumerate(PAIRS):
                    g[10 * a + m][10 * b + n] = sum(vec[k] * wedge_sign((k,) + w + w2) for k in range(5))
    return g


def lifted_map(tensor, u):
    from itertools import combinations
    p2 = list(combinations(range(6), 2))
    p4 = list(combinations(range(6), 4))

    def wedge(seq):
        if len(set(seq)) < len(seq):
            return 0, None
        s = 1
        for i in range(len(seq)):
            for j in range(i + 1, len(seq)):
                if seq[i] > seq[j]:
                    s = -s
        return s, tuple(sorted(seq))
    rows = [[0] * 90 for _ in range(90)]
    for a in range(6):
        for b in range(6):
            for c in range(6):
                t = tensor(a, b, c)
                if not t:
                    continue
                for m, w in enumerate(p2):
                    for x in range(6):
                        if not u[x]:
                            continue
                        s, key = wedge((x, c) + w)
                        if s:
                            rows[15 * b + p4.index(key)][15 * a + m] += s * u[x] * t
    return rows


def main():
    start = time.time()
    rng = random.Random(20261205)
    # pi kills the stated kernel vector.
    assert all(sum(row[c] * SPECIAL_KERNEL[c] for c in range(6)) == 0 for row in SPECIAL_PROJECTION)

    # One product x(x)y(x)z contributes rank at most 6 (here exactly 6 for random integers).
    x, y, z = ([rng.randint(-9, 9) for _ in range(6)] for _ in range(3))
    prod_rank = rank_rational(projected_map(lambda a, b, c: x[a] * y[b] * z[c], SPECIAL_PROJECTION))
    assert prod_rank == 6, prod_rank

    # On a random symmetric tensor: the bilinear form is symmetric, the five vectors
    # sum_i e_i* (x) (pi(e_i) ^ w) lie in the kernel, and the rank is 55.
    sym = {}
    for a in range(6):
        for b in range(a, 6):
            for c in range(b, 6):
                sym[(a, b, c)] = rng.randint(-20, 20)
    rnd = lambda a, b, c: sym[tuple(sorted((a, b, c)))]
    g = gram(rnd, SPECIAL_PROJECTION)
    assert all(g[i][j] == g[j][i] for i in range(60) for j in range(60))
    mat = projected_map(rnd, SPECIAL_PROJECTION)
    for w in range(5):
        col = [0] * 60
        for i in range(6):
            img = [SPECIAL_PROJECTION[k][i] for k in range(5)]
            for k in range(5):
                if k == w or not img[k]:
                    continue
                pair = tuple(sorted((k, w)))
                sign = 1 if k < w else -1
                col[10 * i + PAIRS.index(pair)] += sign * img[k]
        assert any(col)
        assert all(sum(mat[r][j] * col[j] for j in range(60)) == 0 for r in range(60))
    assert rank_rational(mat) == 55

    # Witness on the quartic cone: rank 55 over Q, confirmed modulo 101 and 103.
    cone = projected_map(cone_tensor, SPECIAL_PROJECTION)
    r_q, r_101, r_103 = rank_rational(cone), rank_mod_p(cone, 101), rank_mod_p(cone, 103)
    assert (r_q, r_101, r_103) == (55, 55, 55), (r_q, r_101, r_103)
    print(f"quartic-cone witness: projected rank over Q = {r_q} (mod 101: {r_101}, mod 103: {r_103})")

    # Second construction, without choosing a quotient: M(e_a* (x) w) = sum_b e_b (x) (u ^ T(a,b,.) ^ w)
    # from V* (x) L^2 C^6 to V (x) L^4 C^6 (90 x 90).  It equals K_{T,u} composed with a surjection and
    # an injection, so it has the same rank.
    lifted = lifted_map(cone_tensor, SPECIAL_KERNEL)
    r_lift = rank_rational(lifted)
    assert r_lift == 55, r_lift
    print(f"quartic-cone witness: lifted map V*(x)L^2 C^6 -> V(x)L^4 C^6 has rank {r_lift} over Q")

    # Pencil T + t e_5^3 at t = 0 and t = 1.
    expected = {0: [49, 49, 54, 49, 54, 54], 1: [49, 49, 54, 53, 54, 54]}
    for t in (0, 1):
        ten = pencil_tensor(t)
        coords = [rank_rational(projected_map(ten, coordinate_projection(i))) for i in range(6)]
        special = rank_rational(projected_map(ten, SPECIAL_PROJECTION))
        assert coords == expected[t], coords
        assert special == 55, special
        assert rank_mod_p(projected_map(ten, SPECIAL_PROJECTION), 101) == 55
        print(f"pencil t={t}: coordinate projections {coords}; special projection {special}")
    print(f"ALL ASSERTIONS HOLD ({time.time() - start:.1f} s)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
