#!/usr/bin/env python3
"""Stress tests for check.py: recompute by other routes, test boundary cases, and run mutations.

Standard library only, exact arithmetic, every verdict from an assert. Run:  python3 stress.py
  R1  Lemma 5 (weighted Hajnal inequality) on random weighted graphs: for random families of cliques of
      maximum weight 1, w(union) + w(intersection) >= 2 (independent of check.py).
  R2  CEG18 and LBPC21 are Kochen-Specker sets by the parity argument (each ray in two bases, odd number of
      bases), and CEG18 also by brute force over all 2^18 assignments; Parseval identity recomputed
      ray by ray (sum over the basis for each ray outside it).
  R3  Components: the length cutoff checked at the boundary lengths; the cycle types removed by the (shared)
      cycle filter compared with the list in Lemma 8; hard components found by brute force over all frozen
      sets (the component generator is shared with check.py).
  R4  Lemma 10 checked by exhaustive search over all admissible graphs for the small block signatures, and
      by random maximal admissible graphs for the large ones; boundary case where the criterion fails.
  R5  Lemma 7 recomputed over all 5-subsets of a 12-ray universe, without identifying relabellings
      (the obstruction predicate is shared with check.py).
  M   Mutations: altered inputs that check.py must reject.
"""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

import random
from fractions import Fraction as Fr
from itertools import combinations, product

import check

rng = random.Random(20261221)


# R1 ------------------------------------------------------------------------------------------
def r1(trials=400):
    """Lemma 5 on random data: a random graph on 8 vertices with random positive rational weights, scaled so
    that the maximum clique weight is 1; every family of at most 4 cliques of weight 1 is tested."""
    tested = 0
    for _ in range(trials):
        nv = 8
        adj = {(a, b) for a, b in combinations(range(nv), 2) if rng.random() < 0.55}
        def clique(S):
            return all((a, b) in adj for a, b in combinations(sorted(S), 2))
        cl = [S for r in range(1, nv + 1) for S in combinations(range(nv), r) if clique(S)]
        wt = [Fr(rng.randint(1, 9)) for _ in range(nv)]
        best = max(sum(wt[v] for v in S) for S in cl)
        wt = [x / best for x in wt]
        maxcl = [frozenset(S) for S in cl if sum(wt[v] for v in S) == 1]
        for r in range(1, min(4, len(maxcl)) + 1):
            for F in combinations(maxcl, r):
                U = frozenset().union(*F)
                P = frozenset(F[0]).intersection(*F)
                assert sum(wt[v] for v in U) + sum(wt[v] for v in P) >= 2
                tested += 1
    return tested


# R2 ------------------------------------------------------------------------------------------
def parity_ks(vecs, d):
    orth, bases = check.ks_structure(vecs, d)
    count = {}
    for b in bases:
        for v in b:
            count[v] = count.get(v, 0) + 1
    assert set(count) == set(range(len(vecs))) and set(count.values()) == {2} and len(bases) % 2 == 1
    return orth, bases


def brute_ceg():
    vecs = check.ceg18()
    orth, bases = parity_ks(vecs, 4)
    bl = [sorted(b) for b in bases]
    n = len(vecs)
    E = [(i, j) for i in range(n) for j in range(i + 1, n) if orth[i][j]]
    for f in range(1 << n):
        if all(sum(f >> v & 1 for v in b) == 1 for b in bl) and not any(f >> i & 1 and f >> j & 1 for i, j in E):
            raise AssertionError("CEG18 coloured")
    return 1 << n


def parseval_direct(vecs, d):
    """Sum over x outside a basis B and u in B with <x|u> != 0 of |<x|u>|^2/(|x|^2|u|^2) equals n - d,
    computed per ray x instead of per ray u."""
    orth, bases = check.ks_structure(vecs, d)
    n = len(vecs)
    for B in bases:
        tot = 0
        for x in range(n):
            if x in B:
                continue
            s = sum(check.weight(vecs, x, u) for u in B if not orth[x][u])
            assert s == 1
            tot += s
        assert tot == n - d
    return len(bases)


# R3 ------------------------------------------------------------------------------------------
PAPER_BAD_CYCLES = {(2, 2, 2), (2, 2, 3), (2, 2, 3, 2, 3), (2, 2, 2, 2, 3), (2, 2, 3, 2, 3, 2, 3),
                    (2, 2, 2, 2, 3, 2, 3), (2, 2, 2, 3, 2, 2, 3)}


def brute_frozen(kind, w):
    _, cliques, adj, spare, _, _ = check.build_component(kind, w)
    frozen = [v for v in range(len(spare)) if spare[v] == 0]
    for r in range(0, len(cliques) + 1):
        for T in combinations(frozen, r):
            Ts = set(T)
            if any(adj[u] & Ts for u in T):
                continue
            if all(Ts & set(c) for c in cliques):
                return True
    return False


def min_size(kind, length):
    """Fewest rays of a path with `length` weights or a cycle with `length` cliques (no adjacent 3s)."""
    best = None
    for code in range(2 ** length):
        w = [2 + ((code >> i) & 1) for i in range(length)]
        if any(w[i] == 3 and w[i + 1] == 3 for i in range(length - 1)):
            continue
        if kind == "C" and length >= 2 and w[0] == 3 and w[-1] == 3:
            continue
        n = 5 * (length + (1 if kind == "P" else 0)) - sum(w)
        best = n if best is None else min(best, n)
    return best


def r3():
    # the generator stops at 7 weights: longer paths and cycles have more than 19 rays
    assert min_size("P", 8) > 19 and min_size("C", 8) > 19 and min_size("P", 7) > 19
    assert all(min_size("P", L) <= min_size("P", L + 1) for L in range(1, 9))
    allc = check.all_components(19, False)
    kept = check.all_components(19, True)
    bad = {check.canon_cycle(w) for k, w in allc - kept}
    assert bad == {check.canon_cycle(w) for w in PAPER_BAD_CYCLES}
    hard = {c for c in kept if not brute_frozen(*c)}
    assert hard == set(check.CERTIFICATES)
    return len(allc), len(hard)


# R4 ------------------------------------------------------------------------------------------
def has_transversal(blocks, edges):
    for pick in product(*blocks):
        if all((pick[i], pick[j]) not in edges for i, j in combinations(range(len(pick)), 2)):
            return True
    return False


def admissible_graphs(sig, limit):
    blocks, nxt = [], 0
    for a, _ in sig:
        blocks.append(list(range(nxt, nxt + a)))
        nxt += a
    cap = {v: d for blk, (_, d) in zip(blocks, sig) for v in blk}
    pairs = [(u, v) for i, j in combinations(range(len(blocks)), 2) for u in blocks[i] for v in blocks[j]]
    def ok(E):
        deg = {}
        for u, v in E:
            deg[u] = deg.get(u, 0) + 1
            deg[v] = deg.get(v, 0) + 1
        return all(deg[x] <= cap[x] for x in deg)
    if len(pairs) <= limit:
        for bits in range(1 << len(pairs)):
            E = [pairs[i] for i in range(len(pairs)) if bits >> i & 1]
            if ok(E):
                yield blocks, E
    else:
        for _ in range(3000):
            order = pairs[:]
            rng.shuffle(order)
            E, deg = [], {}
            for u, v in order:
                if deg.get(u, 0) < cap[u] and deg.get(v, 0) < cap[v]:
                    E.append((u, v))
                    deg[u] = deg.get(u, 0) + 1
                    deg[v] = deg.get(v, 0) + 1
            yield blocks, E


def r4():
    sigs = [tuple(map(tuple, s)) for s in check.check_components()["sig_types"]]
    n_ex = n_rand = 0
    for sig in sigs:
        assert check.selection_ok(list(sig))
        npairs = sum(a * b for (a, _), (b, _) in combinations(sig, 2))
        for blocks, E in admissible_graphs(sig, 18):
            es = set(E) | {(v, u) for u, v in E}
            assert has_transversal(blocks, es), (sig, E)
            if npairs <= 18:
                n_ex += 1
            else:
                n_rand += 1
    assert not check.selection_ok([(3, 3), (3, 3)])
    blocks = [[0, 1, 2], [3, 4, 5]]
    E = {(u, v) for u in blocks[0] for v in blocks[1]}
    assert not has_transversal(blocks, E | {(v, u) for u, v in E})
    return len(sigs), n_ex, n_rand


# R5 ------------------------------------------------------------------------------------------
def r5():
    seen = 0
    for k12 in (2, 3):
        B1 = frozenset(range(5))
        B2 = frozenset(list(range(k12)) + list(range(5, 10 - k12)))
        for B3 in combinations(range(12), 5):
            B3 = frozenset(B3)
            if 0 not in B3 or B3 in (B1, B2) or len(B1 | B2 | B3) - 1 > 7:
                continue
            if len(B3 & B1) not in (2, 3) or len(B3 & B2) not in (2, 3):
                continue
            seen += 1
            assert check.basis_obstructed([B1, B2, B3])
    return seen


# M -------------------------------------------------------------------------------------------
def expect_reject(fn):
    try:
        fn()
    except AssertionError:
        return True
    raise AssertionError("mutation was not rejected")


def mutations():
    killed = 0
    killed += expect_reject(lambda: check.lemma7_configurations(8))
    orig = check.basis_obstructed
    def weaker(cl):     # drop the size-three branch
        from itertools import permutations
        for i, j in permutations(range(3), 2):
            k = 3 - i - j
            if len(cl[i] & cl[j]) == 2 and len(cl[k] & (cl[i] - cl[j])) >= 1 and len(cl[k] & (cl[j] - cl[i])) >= 2:
                return True
        return False
    check.basis_obstructed = weaker
    try:
        killed += expect_reject(lambda: check.lemma7_configurations(7))
    finally:
        check.basis_obstructed = orig
    killed += expect_reject(lambda: check.check_components(use_cycle_filter=False))
    killed += expect_reject(lambda: check.check_components(p0_cap=4))
    bad = dict(check.CERTIFICATES)
    bad[("P", (2, 3))] = ([8], [[0, 1]])
    killed += expect_reject(lambda: check.check_components(certificates=bad))
    bad = dict(check.CERTIFICATES)
    bad[("P", (2, 2))] = ([], [[8, 9, 10]])
    killed += expect_reject(lambda: check.check_components(certificates=bad))
    killed += expect_reject(lambda: check.selection_ok([(0, 3), (5, 3)]))
    killed += expect_reject(lambda: check.base_case("CEG17", check.ceg18()[1:], 4, 9))
    killed += expect_reject(lambda: check.base_case("LBPC21", check.lbpc21(), 6, 7, slack=Fr(5, 2)))
    return killed


def main():
    n1 = r1()
    print(f"R1: Lemma 5 (weighted Hajnal) on {n1} random families of maximum-weight cliques")
    na = brute_ceg()
    parity_ks(check.lbpc21(), 6)
    nb = parseval_direct(check.ceg18(), 4) + parseval_direct(check.lbpc21(), 6)
    print(f"R2: CEG18 and LBPC21 Kochen-Specker sets by parity; CEG18 also by all {na} assignments; "
          f"Parseval recomputed per ray for {nb} bases")
    nc, nh = r3()
    print(f"R3: {nc} component types; the 7 cycle types removed by the shared filter match Lemma 8; {nh} hard "
          f"components recomputed by a brute-force frozen-transversal search")
    ns, nex, nr = r4()
    print(f"R4: {ns} block signatures; {nex} graphs checked exhaustively and {nr} random maximal graphs, "
          f"each with an independent transversal; criterion fails at (3,3)+(3,3) with a counterexample")
    n5 = r5()
    print(f"R5: {n5} configurations for Lemma 7 without identifying relabellings, all obstructed")
    k = mutations()
    print(f"stress: all assertions held: {n1} Hajnal families, {nh} hard components, {nex + nr} selection graphs, "
          f"{k} mutations rejected")


if __name__ == "__main__":
    main()
