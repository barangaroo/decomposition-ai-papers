"""Independent stress test of the theorems on small trees, written separately from the sign checkers.

It counts weighted proper colourings of every tree through order 14 by a direct dynamic program over
colours (no splitting of colours, no profiles), cross-checks that program against exhaustive enumeration
and against homomorphism counts into actual complete multipartite graphs, and checks:
  * the path comparison (Z(T) >= Z(P_n), strict for nonpaths unless all weights agree) for lists covered by
    Theorems 1-5 and Computational result 8, including lists with many colours and at most four values;
  * boundary cases: equal weights tie on every tree; two colours (outside the theorems) admit a nonpath that
    ties with the path, as in Theorem 2.6 of arXiv:2512.23828v1;
  * the spectral hypothesis of Theorem 5 on the lists used for it;
  * mutations: a false variant of the comparison (star instead of path) and corrupted counts are rejected.
Every check asserts. Expected last line: 'Stress checks passed.'
"""

from fractions import Fraction
from itertools import product
from math import prod
import sys

if not __debug__:
    raise SystemExit("Assertions required. Rerun without -O.")

import networkx as nx

MAXN = 14

# Lists of weights and the statement that covers them.
COVERED = {
    "Thm 3": [(1, 2, 3), (1, 1, 50), (5, 6, 6)],
    "Thm 4": [(1, 2, 3, 4), (1, 7, 7, 7), (2, 3, 5, 1000)],
    "Thm 2": [(1, 2, 3, 4, 100), (1, 2, 4, 8, 16, 1000)],
    "Thm 1": [
        (1, 1, 1, 1, 1, 2, 2, 7, 7, 40),          # ten colours, four values
        (1,) * 9 + (30,),                          # ten colours, two values
        (2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 200),   # twelve colours, three values
        (1, 1, 2, 2, 5, 5, 5, 60, 60),             # two copies of the maximum
    ],
    "Thm 5": [(1, 2, 3, 4, 5, 6, 7, 8), (3, 4, 5, 6, 7, 8, 9, 10, 11)],
    "Result 8": [(1, 2, 3, 4, 5, 6, 7, 8, 9, 100, 150, 10000)],
}


def trees(n):
    if n == 1:
        return [nx.empty_graph(1)]
    return list(nx.nonisomorphic_trees(n))


def count(T, a):
    """Weighted proper colourings by a dynamic program over the colour of each vertex."""
    root = next(iter(T))
    order, parent = [root], {root: None}
    for v in order:
        for u in T[v]:
            if u != parent[v]:
                parent[u] = v
                order.append(u)
    table = {}
    for v in reversed(order):
        vec = list(a)
        for u in T[v]:
            if u == parent[v]:
                continue
            child = table[u]
            total = sum(child)
            vec = [x * (total - child[i]) for i, x in enumerate(vec)]
        table[v] = vec
    return sum(table[root])


def exhaustive(T, a):
    nodes = list(T)
    idx = {v: i for i, v in enumerate(nodes)}
    edges = [(idx[u], idx[v]) for u, v in T.edges()]
    return sum(prod(a[c] for c in col) for col in product(range(len(a)), repeat=len(nodes))
               if all(col[i] != col[j] for i, j in edges))


def homs_into_multipartite(T, sizes):
    H = nx.complete_multipartite_graph(*sizes)
    hv = list(H)
    nodes = list(T)
    idx = {v: i for i, v in enumerate(nodes)}
    edges = [(idx[u], idx[v]) for u, v in T.edges()]
    return sum(1 for m in product(hv, repeat=len(nodes)) if all(H.has_edge(m[i], m[j]) for i, j in edges))


def spectral_ok(a):
    # lambda solves sum a_i/(lambda+a_i) = 1; bisection in exact rationals to a certified bracket.
    lo, hi = Fraction(0), Fraction(sum(a))
    f = lambda lam: sum(Fraction(x) / (lam + x) for x in a)
    assert f(hi) < 1 < f(lo + Fraction(1, 10**9))
    for _ in range(80):
        mid = (lo + hi) / 2
        if f(mid) > 1:
            lo = mid
        else:
            hi = mid
    return 2 * max(a) <= lo  # max a_i <= lambda/2 with lambda >= lo


def is_path(T):
    return max((d for _, d in T.degree()), default=0) <= 2


def main():
    shapes = {n: trees(n) for n in range(1, MAXN + 1)}
    assert [len(shapes[n]) for n in range(1, MAXN + 1)] == [1, 1, 1, 2, 3, 6, 11, 23, 47, 106, 235, 551, 1301, 3159]

    # Cross-checks of the counting program.
    brute = 0
    for n in range(1, 7):
        for T in shapes[n]:
            for a in [(1, 2, 3), (1, 1, 2, 5), (2, 3, 3, 4, 9)]:
                assert count(T, a) == exhaustive(T, a)
                brute += 1
    homs = 0
    for n in range(1, 6):
        for T in shapes[n]:
            for sizes in [(1, 2, 3), (1, 1, 1, 2), (2, 2, 1)]:
                assert count(T, sizes) == homs_into_multipartite(T, sizes)
                homs += 1

    # The theorems on all trees through order MAXN.
    comparisons = 0
    for label, lists in COVERED.items():
        for a in lists:
            if label == "Thm 1":
                assert len(set(a)) <= 4 and len(a) >= 5 and 3 * max(a) > sum(a)
            if label == "Thm 5":
                assert spectral_ok(a) and 3 * max(a) <= sum(a)
            if label == "Result 8":
                # Not covered by Theorem 5: sum a_i/(lambda+a_i) < 1 at lambda = 1813, so lambda < 1813 < 2 max a_i.
                assert sum(Fraction(x, 1813 + x) for x in a) < 1 and 2 * max(a) > 1813 and not spectral_ok(a)
            for n in range(1, MAXN + 1):
                path = count(nx.path_graph(n), a)
                for T in shapes[n]:
                    z = count(T, a)
                    assert z >= path, (label, a, n)
                    assert (z == path) == is_path(T), (label, a, n)
                    comparisons += 1

    # Boundary: equal weights tie on every tree.
    for r in (3, 5, 9):
        for n in range(1, 10):
            vals = {count(T, (7,) * r) for T in shapes[n]}
            assert vals == {r * (r - 1) ** (n - 1) * 7**n}
    # Outside the theorems: two colours, the nonpath double star on six vertices ties with the path.
    double_star = nx.Graph([(0, 1), (0, 2), (0, 3), (1, 4), (1, 5)])
    assert count(double_star, (1, 2)) == count(nx.path_graph(6), (1, 2))

    # Mutations: the comparison with the star instead of the path must fail; a counting program that
    # forgets properness at the root must disagree with exhaustive enumeration; a list with a perturbed
    # weight must change the count.
    rejected = 0
    for a in [(1, 2, 3), (1, 1, 1, 1, 1, 2, 2, 7, 7, 40)]:
        star = count(nx.star_graph(5), a)
        assert any(count(T, a) < star for T in shapes[6])
        rejected += 1

    def improper(T, a):
        root = next(iter(T))
        return sum(x * prod(count(T.subgraph(c).copy(), a) for c in nx.connected_components(T.subgraph(set(T) - {root})))
                   for x in a)

    T = shapes[5][1]
    assert improper(T, (1, 2, 3)) != exhaustive(T, (1, 2, 3))
    rejected += 1
    assert count(T, (1, 2, 3)) != count(T, (1, 2, 4))
    rejected += 1
    print("counting program agrees with exhaustive enumeration", brute, "and with homomorphism counts", homs)
    print("path comparisons on all trees through order", MAXN, ":", comparisons)
    print("boundary cases and", rejected, "mutations rejected")
    print("Stress checks passed.")


if __name__ == "__main__":
    main()
