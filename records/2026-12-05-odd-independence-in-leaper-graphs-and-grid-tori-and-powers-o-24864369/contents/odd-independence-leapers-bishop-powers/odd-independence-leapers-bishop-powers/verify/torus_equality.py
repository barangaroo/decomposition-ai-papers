"""Exhaustive check of Proposition 2 on small two-dimensional tori. Exact integers only.

For each torus C_m x C_n in the list, enumerate every independent set S such that no
vertex outside S has all of its neighbours in S ("unsaturated"). Check that
    4d|S| <= (2d - 1) N        (d = 2, N = mn),
and that the sets attaining equality are exactly the sets S = U \\ C described in
Proposition 2 (U a colour class of a proper 2-colouring of the torus, C a subset of U
meeting the neighbourhood of every vertex of the other class W exactly once).
The second family is enumerated independently, by exact-cover search.
It also checks, on the torus (Z_12)^3, that the periodic set of Fernandez Burlo, Theorem 2.1 (d = 3)
has complement components that are stars K_{1,6}, as Proposition 2 predicts.
These are finite checks; the proposition is proved in the paper for all d >= 2.
"""
import sys
from itertools import product

TORI = [(4, 4), (4, 5), (5, 5), (4, 6), (4, 8), (6, 6)]


def torus(dims):
    verts = list(product(*[range(m) for m in dims]))
    index = {v: i for i, v in enumerate(verts)}
    nbr = []
    for v in verts:
        mask = 0
        for ax, m in enumerate(dims):
            for e in (-1, 1):
                w = list(v)
                w[ax] = (w[ax] + e) % m
                mask |= 1 << index[tuple(w)]
        nbr.append(mask)
    return verts, nbr


def unsaturated_independent_sets(nbr):
    N = len(nbr)
    out = []

    def rec(i, S, forbidden):
        if i == N:
            for v in range(N):
                if not (S >> v) & 1 and (nbr[v] & S) == nbr[v]:
                    return
            out.append(S)
            return
        rec(i + 1, S, forbidden)
        if not (forbidden >> i) & 1:
            rec(i + 1, S | (1 << i), forbidden | nbr[i])

    rec(0, 0, 0)
    return out


def predicted_equality_sets(verts, nbr):
    N = len(verts)
    colour = [sum(v) % 2 for v in verts]
    # a proper 2-colouring exists iff every edge joins different parities
    for v in range(N):
        for w in range(N):
            if (nbr[v] >> w) & 1 and colour[v] == colour[w]:
                return set()
    result = set()
    for side in (0, 1):
        U = [v for v in range(N) if colour[v] == side]
        W = [v for v in range(N) if colour[v] != side]
        Umask = sum(1 << u for u in U)
        sols = []

        def cover(covered, C):
            # choose the first W-vertex not yet covered; pick its C-neighbour
            for w in W:
                if not (covered >> w) & 1:
                    break
            else:
                sols.append(C)
                return
            for u in U:
                if (nbr[w] >> u) & 1 and not (nbr[u] & covered):
                    cover(covered | nbr[u], C | (1 << u))

        cover(0, 0)
        for C in sols:
            result.add(Umask & ~C)
    return result


def check_torus(dims):
    d = len(dims)
    verts, nbr = torus(dims)
    N = len(verts)
    sets = unsaturated_independent_sets(nbr)
    best = max(bin(S).count("1") for S in sets)
    assert 4 * d * best <= (2 * d - 1) * N, (dims, best)
    predicted = predicted_equality_sets(verts, nbr)
    if (2 * d - 1) * N % (4 * d) == 0:
        target = (2 * d - 1) * N // (4 * d)
        attained = {S for S in sets if bin(S).count("1") == target}
    else:
        attained = set()
    assert attained == predicted, (dims, len(attained), len(predicted))
    for S in predicted:                      # predicted sets are odd independent
        for v in range(N):
            if not (S >> v) & 1:
                c = bin(nbr[v] & S).count("1")
                assert c == 0 or c % 2 == 1
    print(f"torus {dims}: {len(sets)} unsaturated independent sets, max {best}, "
          f"bound {(2*d-1)*N}/{4*d} = {(2*d-1)*N/(4*d):g}, equality sets {len(attained)}")


def check_star_components(d, side):
    dims = (side,) * d
    verts, nbr = torus(dims)
    index = {v: i for i, v in enumerate(verts)}
    S = 0
    for v in verts:
        h = sum((2 * j + 1) * x for j, x in enumerate(v)) % (4 * d)
        if h % 2 == 0 and h != 0:
            S |= 1 << index[v]
    N = len(verts)
    assert 4 * d * bin(S).count("1") == (2 * d - 1) * N
    H = [v for v in range(N) if not (S >> v) & 1]
    Hmask = sum(1 << v for v in H)
    seen = 0
    for v in H:
        if (seen >> v) & 1:
            continue
        comp, stack = 1 << v, [v]
        while stack:
            x = stack.pop()
            new = nbr[x] & Hmask & ~comp
            while new:
                y = (new & -new).bit_length() - 1
                new &= new - 1
                comp |= 1 << y
                stack.append(y)
        seen |= comp
        members = [x for x in range(N) if (comp >> x) & 1]
        assert len(members) == 2 * d + 1
        degs = sorted(bin(nbr[x] & comp).count("1") for x in members)
        assert degs == [1] * (2 * d) + [2 * d]
    print(f"torus (Z_{side})^{d}: periodic set has density {(2*d-1)}/{4*d}; "
          f"every complement component is a star K_1,{2*d}")


if __name__ == "__main__":
    for dims in TORI:
        check_torus(dims)
    check_star_components(3, 12)
    check_star_components(2, 8)
    print("torus checks complete")
