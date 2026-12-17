"""Stress tests: try to break the results by routes independent of check.py.

Independent code: graphs are built as explicit vertex tuples with neighbour
lists, and odd independence is tested from the definition on the whole graph.
Nothing is imported from check.py.

  1. Lemma 5 by brute force on Q4 labelled by binary words (an isomorphic copy
     of C4 x C4 with different labels): every independent layer is found by
     testing all 65,536 subsets, and end layers are tested directly; pairs
     that cannot reach 25 by the size bounds are skipped before D is tested.
  2. alpha_od by exhaustive branch and bound on the whole product graph for
     small cases: C4 x C_n (n = 3..10), C4 x C4 x C_n (n = 3, 4, 5),
     Q_r x C3 for r = 2, 4, K2 x C_n (n = 3, 5, 7), C8 x C5.
  3. Boundary cases: the formulas fail where the paper says they may.
  4. Mutations: every single-vertex addition to every extremal witness is
     rejected, and corrupted witnesses are rejected.
"""

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

from itertools import product


# ------------------------------------------------------------ explicit graphs
def torus(sides):
    V = list(product(*[range(s) for s in sides]))
    N = {}
    for v in V:
        out = []
        for i, s in enumerate(sides):
            for a in (1, -1):
                w = v[:i] + ((v[i] + a) % s,) + v[i + 1:]
                if w not in out:
                    out.append(w)
        N[v] = out
    return V, N


def cube_times_cycle(r, n):
    V = [(w, j) for w in range(1 << r) for j in range(n)]
    N = {(w, j): [(w ^ (1 << i), j) for i in range(r)] + [(w, (j + 1) % n), (w, (j - 1) % n)]
         for (w, j) in V}
    return V, N


def is_odd_independent(N, S):
    if len(set(S)) != len(S) or not set(S) <= set(N):
        return False                      # repeated or nonexistent vertices
    S = set(S)
    for v, nbrs in N.items():
        c = sum(w in S for w in nbrs)
        if v in S and c:
            return False
        if v not in S and c and c % 2 == 0:
            return False
    return True


# ------------------------------------------------ exhaustive branch and bound
def alpha_od(V, N):
    """Maximum odd independent set by branch and bound over vertices in order.
    A vertex is tested once all of it and its neighbours are decided."""
    pos = {v: i for i, v in enumerate(V)}
    last = {v: max([pos[v]] + [pos[w] for w in N[v]]) for v in V}
    ready = [[] for _ in V]
    for v in V:
        ready[last[v]].append(v)
    state = {}
    best = [0]

    def ok(v):
        c = sum(state[w] for w in N[v])
        if state[v]:
            return c == 0
        return c == 0 or c % 2 == 1

    def go(i, count):
        if count + (len(V) - i) // 2 + 1 <= best[0] and count + (len(V) - i) <= best[0]:
            return
        if i == len(V):
            best[0] = max(best[0], count)
            return
        v = V[i]
        for choice in (1, 0):
            if choice and any(state.get(w) == 1 for w in N[v]):
                continue
            state[v] = choice
            if all(ok(u) for u in ready[i]):
                go(i + 1, count + choice)
            del state[v]

    go(0, 0)
    return best[0]


def ordered(V, n_axis_last=True):
    """Order vertices layer by layer along the last coordinate (cycle axis)."""
    return sorted(V, key=lambda v: (v[-1],) + tuple(v[:-1]))


# ------------------------------------------------------ 1. Lemma 5 on Q4
def window_bruteforce():
    nbr = [[w ^ (1 << i) for i in range(4)] for w in range(16)]
    layers = [S for S in range(1 << 16)
              if all(not ((S >> v) & 1 and (S >> w) & 1) for v in range(16) for w in nbr[v])]
    assert len(layers) == 743
    sz = {S: bin(S).count("1") for S in layers}
    assert max(sz.values()) == 8

    def rule(A, B, C):
        if A & B or B & C:
            return False
        for v in range(16):
            c = sum((B >> w) & 1 for w in nbr[v]) + ((A >> v) & 1) + ((C >> v) & 1)
            if (B >> v) & 1:
                if c:
                    return False
            elif c and c % 2 == 0:
                return False
        return True

    best = 0
    big = [S for S in layers if sz[S] >= 1]
    for B in layers:
        for C in layers:
            # each layer has at most 8 vertices, so a total of 25 or more
            # needs |B| + |C| >= 9, and then max|A| + 8 >= 25 - |B| - |C|
            # (D has at most 8); 24 is reached below by a direct witness
            if B & C or sz[B] + sz[C] < 9:
                continue
            need = 25 - sz[B] - sz[C]
            As = [sz[A] for A in layers if rule(A, B, C)]
            if not As or max(As) + 8 < need:
                continue
            Ds = [sz[D] for D in layers if rule(B, C, D)]
            if Ds:
                best = max(best, max(As) + sz[B] + sz[C] + max(Ds))
    assert best <= 24, best
    ev = sum(1 << w for w in range(16) if bin(w).count("1") % 2 == 0) ^ (1 | 1 << 15)
    od = sum(1 << w for w in range(16) if bin(w).count("1") % 2 == 1) ^ (1 << 1 | 1 << 14)
    win = [ev, od, ev, od]
    assert rule(*win[0:3]) and rule(*win[1:4]) and sum(sz[S] for S in win) == 24
    return best


def main():
    w = window_bruteforce()
    print("Lemma 5 by brute force on Q4: max window", w, "(witness of size 24)")

    # 2. exhaustive values on whole graphs
    def formula_c4(n):
        return 3 * n // 2 if n % 4 == 0 else 4 * (n // 3)

    seen = 0
    for n in range(3, 11):
        V, N = torus([4, n])
        assert alpha_od(ordered(V), N) == formula_c4(n), n
        seen += 1
    for n, val in [(3, 16), (4, 24), (5, 16)]:
        V, N = torus([4, 4, n])
        assert alpha_od(ordered(V), N) == val, n
        seen += 1
    for r in (2, 4):
        V, N = cube_times_cycle(r, 3)
        assert alpha_od(sorted(V, key=lambda v: (v[1], v[0])), N) == 1 << r
        seen += 1
    k2 = {}
    for n in (3, 5, 7):
        V, N = torus([2, n])
        k2[n] = alpha_od(ordered(V), N)
        seen += 1
    assert k2 == {3: 1, 5: 2, 7: 3}
    V, N = torus([8, 5])
    c85 = alpha_od(sorted(V, key=lambda v: (v[0], v[1])), N)
    assert c85 == 10
    seen += 1
    assert seen == 17
    print("exhaustive alpha_od on whole graphs:", seen, "cases agree")

    # 3. boundary cases
    V8, N8 = torus([8])
    co = {(u, w): len(set(N8[u]) & set(N8[w])) for u in V8 for w in V8 if u < w}
    assert co[((0,), (2,))] == 1                 # odd common-neighbour count in C8
    assert c85 > 8 * (5 // 3)                     # Theorem 1's bound fails for C8 x C5
    assert k2[3] < 2 * (3 // 3) and k2[7] < 2 * (7 // 3)   # odd degree: no equality
    assert formula_c4(6) == 8 > 6 and formula_c4(8) == 12  # n even, 4 does not divide n
    print("boundary: C8 x C5 = 10 > 8; K2 x C3 = 1 < 2; K2 x C7 = 3 < 4")

    # 4. mutations
    rejected = swaps = bogus = 0
    witnesses = []
    for n in (5, 7, 9):                                     # Theorem 2, r = 2, 4
        for r in (2, 4):
            V, N = cube_times_cycle(r, n)
            S = [(w, j) for j in range(3 * (n // 3)) for w in range(1 << r)
                 if (j % 3 == 0 and bin(w).count("1") % 2 == 0)
                 or (j % 3 == 1 and bin(w).count("1") % 2 == 1)]
            assert len(S) == (1 << r) * (n // 3)
            witnesses.append((N, S))
    for n in (4, 6, 8):                                      # Theorem 4
        V, N = cube_times_cycle(4, n)
        S = []
        for j in range(n):
            par = j % 2
            drop = (0, 15) if par == 0 else (1, 14)
            S += [(w, j) for w in range(16) if bin(w).count("1") % 2 == par and w not in drop]
        assert len(S) == 6 * n
        witnesses.append((N, S))
    for n in (8, 12):                                        # Theorem 3, 4 | n
        V, N = torus([4, n])
        S = [(x, j) for j in range(n) for x in range(4)
             if (j % 2 == 0 and x in (0, 2)) or (j % 4 == 1 and x == 1) or (j % 4 == 3 and x == 3)]
        assert len(S) == 3 * n // 2
        witnesses.append((N, S))
    for N, S in witnesses:
        assert is_odd_independent(N, S)
        Sset = set(S)
        for v in N:
            if v not in Sset:
                assert not is_odd_independent(N, S + [v])
                rejected += 1
        # neighbour swaps: replace a selected vertex by a neighbour of it
        for v in S:
            for w in N[v]:
                assert not is_odd_independent(N, [u for u in S if u != v] + [w])
                swaps += 1
        # nonexistent vertices
        assert not is_odd_independent(N, [("x", k) for k in range(4)])
        assert not is_odd_independent(N, S[:-1] + [("x", -1)])
        assert not is_odd_independent(N, S + [S[0]])          # repeated vertex
        bogus += 2
    assert len(witnesses) == 11
    assert (rejected, swaps, bogus) == (530, 1440, 22)
    print("mutations rejected:", rejected + swaps + bogus, "(" + str(rejected), "additions,",
          swaps, "swaps,", bogus, "bogus-vertex sets)")
    print("stress.py: all assertions held")


if __name__ == "__main__":
    main()
