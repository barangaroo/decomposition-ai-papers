"""Main checks for "Largest odd independent sets in even-dimensional hypercubes
times odd cycles and in 4xn and 4x4xn tori".

Layer model. A set in H x C_n (Cartesian product, n >= 3) is a cyclic list of
layers X_0..X_{n-1}, each a set of vertices of the base H stored as a bitmask.
The selected neighbours of (v, j) are the selected H-neighbours of v in X_j
plus (v, j-1) and (v, j+1) when selected.

What this program checks (all integer arithmetic, every success line follows
assertions):
  1. Even common-neighbour counts in the cubes Q_r (r <= 8) and in C4 x C4.
  2. The constructions of Theorems 2, 3 and 4 are odd independent and have
     the claimed sizes (ranges of r and n as in the loops below).
  3. Exact values of alpha_od(C4 x C_n), 3 <= n <= 60, by maximum-weight
     closed walks on pairs of layers (the transfer method of Gonzalez,
     Theorem 1), compared with Theorem 3.
  4. Lemma 5 (window lemma) for C4 x C4 by exhaustive enumeration: every
     admissible four-layer window has at most 24 vertices, and 24 occurs.
  5. Computational results 6 and 7, outside the hypotheses (C8 x C5, K2 x C_n).
It does not check the paper proofs of Theorems 1-4.
"""

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

from itertools import product


def pc(x):
    return bin(x).count("1")


def bit(x, v):
    return (x >> v) & 1


# ---------------------------------------------------------------- base graphs
def cube(r):
    return [sum(1 << (w ^ (1 << i)) for i in range(r)) for w in range(1 << r)]


def cycle(m):
    return [(1 << ((v + 1) % m)) | (1 << ((v - 1) % m)) for v in range(m)]


def k2():
    return [0b10, 0b01]


def torus44():
    """C4 x C4 on coordinates (x, y), vertex index 4x + y."""
    nb = []
    for x, y in product(range(4), range(4)):
        m = 0
        for a, b in ((1, 0), (-1, 0), (0, 1), (0, -1)):
            m |= 1 << (4 * ((x + a) % 4) + (y + b) % 4)
        nb.append(m)
    return nb


def codegrees_even(nb):
    M = len(nb)
    return all(pc(nb[u] & nb[w]) % 2 == 0 for u in range(M) for w in range(u + 1, M))


def bipartition(nb):
    """Two colour classes of a connected bipartite base (asserted)."""
    M = len(nb)
    col = [None] * M
    col[0] = 0
    stack = [0]
    while stack:
        v = stack.pop()
        for w in range(M):
            if bit(nb[v], w):
                if col[w] is None:
                    col[w] = 1 - col[v]
                    stack.append(w)
                assert col[w] != col[v]
    assert None not in col
    P = sum(1 << v for v in range(M) if col[v] == 0)
    return P, ((1 << M) - 1) ^ P


# ------------------------------------------------------ odd independence test
def odd_independent(nb, layers):
    n = len(layers)
    assert n >= 3
    if any(not 0 <= L < (1 << len(nb)) for L in layers):
        return False                      # a vertex outside the base graph
    for j in range(n):
        X, L, R = layers[j], layers[j - 1], layers[(j + 1) % n]
        for v in range(len(nb)):
            c = pc(nb[v] & X) + bit(L, v) + bit(R, v)
            if bit(X, v):
                if c:
                    return False
            elif c and c % 2 == 0:
                return False
    return True


def size(layers):
    return sum(map(pc, layers))


# --------------------------------------------------------------- constructions
def three_layer(nb, n):
    """Theorem 2: blocks (P, Q, empty) and an empty tail of n mod 3 layers."""
    P, Q = bipartition(nb)
    return [P, Q, 0] * (n // 3) + [0] * (n % 3)


def c4_period_four(n):
    """Theorem 3, 4 | n: vertices 0 and 2 on even layers, 1 and 3 alternating."""
    assert n % 4 == 0
    return [0b0101 if j % 2 == 0 else (0b0010 if j % 4 == 1 else 0b1000) for j in range(n)]


def t44_even(n):
    """Theorem 4, n even: the even class minus an antipodal pair, then the
    odd class minus an antipodal pair (antipodal in C4 x C4: add (2, 2))."""
    assert n % 2 == 0
    idx = lambda x, y: 4 * x + y
    ev = sum(1 << idx(x, y) for x, y in product(range(4), range(4)) if (x + y) % 2 == 0)
    od = 0xFFFF ^ ev
    ev ^= (1 << idx(0, 0)) | (1 << idx(2, 2))
    od ^= (1 << idx(1, 0)) | (1 << idx(3, 2))
    return [ev, od] * (n // 2)


# ------------------------------------------------------ exact values: transfer
def independent_sets(nb):
    M = len(nb)
    return [S for S in range(1 << M) if all(not (bit(S, v) and nb[v] & S) for v in range(M))]


def admissible(nb, A, B, C):
    """Odd-independence condition at every vertex of the middle layer B."""
    if A & B or B & C:
        return False
    for v in range(len(nb)):
        c = pc(nb[v] & B) + bit(A, v) + bit(C, v)
        if bit(B, v):
            if c:
                return False
        elif c and c % 2 == 0:
            return False
    return True


def closed_walk_max(nb, n):
    """max sum |X_j| over cyclic layer lists satisfying admissibility at every
    layer: alpha_od(H x C_n), by Gonzalez's Theorem 1 (n >= 3)."""
    I = independent_sets(nb)
    succ = {}
    for A in I:
        for B in I:
            if not A & B:
                succ[(A, B)] = [C for C in I if admissible(nb, A, B, C)]
    best = -1
    for (X0, X1) in succ:
        f = {(X0, X1): pc(X0) + pc(X1)}
        for _ in range(n - 2):
            g = {}
            for (A, B), w in f.items():
                for C in succ[(A, B)]:
                    key = (B, C)
                    if g.get(key, -1) < w + pc(C):
                        g[key] = w + pc(C)
            f = g
        for (A, B), w in f.items():
            if admissible(nb, A, B, X0) and admissible(nb, B, X0, X1):
                best = max(best, w)
    return best


# ------------------------------------------------------ window lemma, C4 x C4
def window_census(nb):
    M = len(nb)
    full = (1 << M) - 1
    mis = [0] * (1 << M)
    for m in range(1, 1 << M):
        v = (m & -m).bit_length() - 1
        mis[m] = max(mis[m & ~(1 << v)], 1 + mis[m & ~(1 << v) & ~nb[v]])
    I = independent_sets(nb)
    indep = set(I)

    def best_end(B, C):
        """Largest A with A independent, A & B = 0 and the rule at layer B."""
        forced = free = 0
        for v in range(M):
            if bit(B, v):
                continue
            h = pc(nb[v] & B) + bit(C, v)
            if h == 0:
                free |= 1 << v
            elif h % 2 == 0:
                forced |= 1 << v
        if forced not in indep:
            return None
        nf = 0
        for v in range(M):
            if bit(forced, v):
                nf |= nb[v]
        return pc(forced) + mis[free & ~nf & full]

    top, pairs, hits = -1, 0, 0
    for B in I:
        for C in I:
            if B & C:
                continue
            a, d = best_end(B, C), best_end(C, B)
            if a is None or d is None:
                continue
            pairs += 1
            t = a + pc(B) + pc(C) + d
            if t > top:
                top, hits = t, 0
            if t == top:
                hits += 1
    return len(I), pairs, top


# ---------------------------------------------------------------------- main
def floor3(n):
    return n // 3


def main():
    # 1. hypotheses of Theorem 1
    for r in range(1, 9):
        assert codegrees_even(cube(r))
    assert codegrees_even(torus44()) and codegrees_even(cycle(4)) and codegrees_even(k2())
    assert not codegrees_even(cycle(8))
    print("even common-neighbour counts: Q_1..Q_8, C4, C4xC4, K2; not C8")

    # 2a. Theorem 2 constructions (any n >= 3 gives |V| floor(n/3))
    count = 0
    for r, top in [(2, 61), (4, 61), (6, 31), (8, 13)]:
        nb = cube(r)
        for n in range(3, top + 1):
            L = three_layer(nb, n)
            assert odd_independent(nb, L) and size(L) == (1 << r) * floor3(n)
            count += 1
    nb = torus44()
    for n in range(3, 62):
        L = three_layer(nb, n)
        assert odd_independent(nb, L) and size(L) == 16 * floor3(n)
        count += 1
    assert count == 59 + 59 + 29 + 11 + 59 == 217
    print("Theorem 2 constructions checked:", count)

    # 2b. Theorem 4 construction, even n
    done4 = []
    for n in range(4, 62, 2):
        L = t44_even(n)
        assert odd_independent(nb, L) and size(L) == 6 * n
        done4.append(n)
    assert len(done4) == 29 and done4[-1] == 60
    print("Theorem 4 construction 6n checked, even n = 4..60")

    # 3. C4 x C_n exact values against Theorem 3
    c4 = cycle(4)
    done3 = []
    for n in range(3, 61):
        claim = 3 * n // 2 if n % 4 == 0 else 4 * floor3(n)
        L = c4_period_four(n) if n % 4 == 0 else three_layer(c4, n)
        assert odd_independent(c4, L) and size(L) == claim
        assert closed_walk_max(c4, n) == claim, n
        done3.append(n)
    assert len(done3) == 58 and done3[0] == 3 and done3[-1] == 60
    print("Theorem 3 values alpha_od(C4 x C_n) checked, n = 3..60")

    # 4. Lemma 5 on C4 x C4
    layers, pairs, top = window_census(torus44())
    assert (layers, pairs, top) == (743, 214347, 24)
    window = t44_even(4)
    assert size(window) == 24 and all(admissible(torus44(), *window[j:j + 3]) for j in (0, 1))
    print("Lemma 5: layers", layers, "middle pairs", pairs, "max window", top)

    # 5. outside the hypotheses
    # C8 x C5 = C5 x C8 as a product; transfer with base C5 and cycle length 8
    assert closed_walk_max(cycle(5), 8) == 10 > 8 * floor3(5)
    picks = {(0, 0), (0, 3), (1, 4), (2, 0), (2, 3), (4, 2), (4, 4), (5, 3), (6, 2), (6, 4)}
    L = [sum(1 << y for (x, y) in picks if x == j) for j in range(8)]
    assert odd_independent(cycle(5), L) and size(L) == 10
    print("C8 x C5: alpha_od = 10 > 8 = spacing value")
    k2vals = {n: closed_walk_max(k2(), n) for n in range(3, 22, 2)}
    assert k2vals == {n: (n - 1) // 2 for n in range(3, 22, 2)}
    short = [n for n in k2vals if k2vals[n] < 2 * floor3(n)]
    assert short == [n for n in range(3, 22, 2) if n != 5]
    print("K2 x C_n, odd n = 3..21:", " ".join(str(k2vals[n]) for n in sorted(k2vals)))
    print("  below 2 floor(n/3) for n =", " ".join(map(str, short)))
    # the validator rejects layers naming vertices outside the base graph
    assert not odd_independent(cycle(4), [1 << 4, 0, 0, 0])
    assert not odd_independent(torus44(), t44_even(4)[:3] + [1 << 16])
    print("check.py: all assertions held")


if __name__ == "__main__":
    main()
