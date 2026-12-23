#!/usr/bin/env python3
"""Exact checks for the paper "Every Kochen-Specker set of rays in dimension d has at least 3d+1 rays".

Standard library only, exact arithmetic (fractions.Fraction and the field Q(omega), omega = exp(2 pi i / 3)).
Every verdict comes from an assert. Run:  python3 check.py

What is checked (statement numbers refer to the paper):
  T1  Theorem 1 and Lemmas 4-6 on two known Kochen-Specker sets, CEG18 in R^4 and LBPC21 in C^6: each is a
      KS set; for every ray u of every basis, the residual contexts have weight 1, the weighted Hajnal
      inequality (Lemma 5) holds for every nonempty family of residual contexts (all families when there are
      at most 12 contexts, otherwise the families through each ray), the rays x, y and the
      context D of the proof of Lemma 6 exist and give w(R_u) >= 2 + w(y) > 2; and for every basis B the
      weights w_u(R_u), u in B, sum to n - d exactly (Parseval).
  T2  Lemma 7 (dimension five, maximum degree 7): every configuration of three 5-cliques through a ray is
      excluded by one of the two basis obstructions.
  T3  Lemmas 8-10 and Theorem 2: the clique-incidence components with at most 19 rays, the 19 components
      that survive Lemma 8 and have no frozen transversal, their certificates, the 32 multisets of at most 19 rays, and the
      selection criterion of Lemma 10 for each.
It does not check the proofs written in the paper; it checks the finite statements those proofs use and
tests the argument of Theorem 1 on examples.
"""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

import json
from fractions import Fraction as Fr
from itertools import combinations, permutations

# ----------------------------------------------------------------------------------------------
# Exact arithmetic in Q(omega): a pair (a, b) means a + b*omega, omega^2 = -1 - omega.
# ----------------------------------------------------------------------------------------------
ZERO = (Fr(0), Fr(0))
ONE = (Fr(1), Fr(0))


def q(a, b=0):
    return (Fr(a), Fr(b))


def add(x, y):
    return (x[0] + y[0], x[1] + y[1])


def sub(x, y):
    return (x[0] - y[0], x[1] - y[1])


def mul(x, y):
    a, b = x
    c, d = y
    return (a * c - b * d, a * d + b * c - b * d)


def conj(x):
    a, b = x
    return (a - b, -b)


def inv(x):
    n = mul(x, conj(x))
    assert n[1] == 0 and n[0] != 0
    c = conj(x)
    return (c[0] / n[0], c[1] / n[0])


def iszero(x):
    return x[0] == 0 and x[1] == 0


def inner(x, y):
    s = ZERO
    for a, b in zip(x, y):
        s = add(s, mul(conj(a), b))
    return s


def rank(vectors):
    """Rank over Q(omega) of a list of equal-length vectors."""
    rows = [list(v) for v in vectors]
    if not rows:
        return 0
    ncol = len(rows[0])
    r = 0
    for c in range(ncol):
        piv = next((i for i in range(r, len(rows)) if not iszero(rows[i][c])), None)
        if piv is None:
            continue
        rows[r], rows[piv] = rows[piv], rows[r]
        ip = inv(rows[r][c])
        rows[r] = [mul(ip, e) for e in rows[r]]
        for i in range(len(rows)):
            if i != r and not iszero(rows[i][c]):
                f = rows[i][c]
                rows[i] = [sub(e, mul(f, g)) for e, g in zip(rows[i], rows[r])]
        r += 1
    return r


# ----------------------------------------------------------------------------------------------
# T2. Lemma 7: at most two 5-cliques through a ray in C^5 when the maximum degree is at most cap.
# ----------------------------------------------------------------------------------------------
def basis_obstructed(cl):
    """True if some pair of cliques (Bi, Bj) and a third clique Bk give a contradiction:
    |Bi cap Bj| = 2: Bk holds a ray of Bi minus Bj and two of Bj minus Bi (or vice versa);
    |Bi cap Bj| = 3: Bk holds a ray of Bi minus Bj and a ray of Bj minus Bi."""
    for i, j in permutations(range(3), 2):
        k = 3 - i - j
        Bi, Bj, Bk = cl[i], cl[j], cl[k]
        inter = len(Bi & Bj)
        P, Qs = Bi - Bj, Bj - Bi
        if inter == 2 and len(Bk & P) >= 1 and len(Bk & Qs) >= 2:
            return True
        if inter == 3 and len(Bk & P) >= 1 and len(Bk & Qs) >= 1:
            return True
    return False


def lemma7_configurations(cap=7):
    allowed = {2, 3} | ({1} if 8 <= cap else set())
    checked = 0
    for k12 in sorted(allowed):
        B1 = frozenset(range(5))                      # 0 is the ray x
        B2 = frozenset(list(range(k12)) + list(range(5, 10 - k12)))
        union = B1 | B2
        if len(union) - 1 > cap:
            continue
        pool = sorted(union) + [100 + i for i in range(4)]
        for rest in combinations([v for v in pool if v != 0], 4):
            B3 = frozenset((0,) + rest)
            new = [v for v in rest if v >= 100]
            if new != [100 + i for i in range(len(new))]:
                continue                              # new rays up to relabelling
            if B3 in (B1, B2) or len(union | B3) - 1 > cap:
                continue
            if len(B3 & B1) not in allowed or len(B3 & B2) not in allowed:
                continue
            checked += 1
            assert basis_obstructed([B1, B2, B3]), sorted(B3)
    return checked


# ----------------------------------------------------------------------------------------------
# T3. Components of the clique-incidence graph (Lemmas 8-10, Theorem 2).
# ----------------------------------------------------------------------------------------------
def cycle_ok(w):
    """Lemma 8: the two-dimensional spans of weight-2 shared sets around a cycle."""
    m = len(w)
    twos = [i for i, x in enumerate(w) if x == 2]
    if not twos:
        return False
    parent = list(range(len(twos)))

    def find(a):
        while parent[a] != a:
            a = parent[a]
        return a
    orth = []
    for k in range(len(twos)):
        i, j = twos[k], twos[(k + 1) % len(twos)]
        gap = (j - i) % m
        if len(twos) == 1:
            gap = m
        if gap == 2:
            parent[find(k)] = find((k + 1) % len(twos))
        elif gap == 1:
            orth.append((k, (k + 1) % len(twos)))
        else:
            raise AssertionError(("gap", w))
    edges = {tuple(sorted((find(a), find(b)))) for a, b in orth}
    if any(a == b for a, b in edges):
        return False
    nodes = {find(k) for k in range(len(twos))}
    adj = {u: set() for u in nodes}
    for a, b in edges:
        adj[a].add(b)
        adj[b].add(a)
    return not any(adj[u] & adj[v] for u in nodes for v in adj[u])


def build_component(kind, w):
    """Rays of shared sets first (S_1, S_2, ...), then the private rays of B_1, B_2, ... in order."""
    m = len(w) + 1 if kind == "P" else len(w)
    shared, nxt = [], 0
    for wi in w:
        shared.append(list(range(nxt, nxt + wi)))
        nxt += wi
    cliques = [[] for _ in range(m)]
    for i in range(len(w)):
        cliques[i] += shared[i]
        cliques[(i + 1) % m] += shared[i]
    private = [[] for _ in range(m)]
    for i in range(m):
        assert len(cliques[i]) <= 5
        while len(cliques[i]) < 5:
            cliques[i].append(nxt)
            private[i].append(nxt)
            nxt += 1
    for i, j in combinations(range(m), 2):
        adjacent = j == i + 1 or (kind == "C" and i == 0 and j == m - 1)
        inter = len(set(cliques[i]) & set(cliques[j]))
        if adjacent:
            assert inter == w[i if j == i + 1 else m - 1]
        else:
            assert inter == 0
    adj = [set() for _ in range(nxt)]
    for b in cliques:
        for u, v in combinations(b, 2):
            adj[u].add(v)
            adj[v].add(u)
    spare = [7 - len(adj[u]) for u in range(nxt)]
    return nxt, cliques, adj, spare, shared, private


def has_frozen_transversal(kind, w):
    _, cliques, adj, spare, _, _ = build_component(kind, w)

    def bt(i, chosen):
        if i == len(cliques):
            return True
        if any(v in chosen for v in cliques[i]):
            return bt(i + 1, chosen)
        return any(bt(i + 1, chosen | {v}) for v in cliques[i] if spare[v] == 0 and not adj[v] & chosen)
    return bt(0, frozenset())


def canon_path(w):
    return min(tuple(w), tuple(reversed(w)))


def canon_cycle(w):
    t = tuple(w)
    rots = [t[r:] + t[:r] for r in range(len(t))]
    return min(rots + [tuple(reversed(x)) for x in rots])


def all_components(max_n=19, use_cycle_filter=True):
    comps = set()
    for length in range(0, 8):
        for code in range(2 ** length):
            w = tuple(2 + ((code >> i) & 1) for i in range(length))
            if any(w[i] == 3 and w[i + 1] == 3 for i in range(length - 1)):
                continue
            if 5 * (length + 1) - sum(w) <= max_n:
                comps.add(("P", canon_path(w)))
            if length >= 3 and not (w[0] == 3 and w[-1] == 3) and 5 * length - sum(w) <= max_n:
                if not use_cycle_filter or cycle_ok(w):
                    comps.add(("C", canon_cycle(w)))
    return comps


def size(kind, w):
    return 5 * (len(w) + (1 if kind == "P" else 0)) - sum(w)


# Certificates (frozen rays, blocks) in the labelling of build_component.
CERTIFICATES = {
    ("P", ()): ([], [[0, 1, 2, 3, 4]]),
    ("P", (3,)): ([], [[0, 1, 2]]),
    ("P", (2, 3)): ([0], [[8, 9]]),
    ("P", (2, 2)): ([0], [[8, 9, 10]]),
    ("P", (3, 2, 3)): ([], [[0, 1, 2], [5, 6, 7]]),
    ("P", (2, 2, 3)): ([0], [[4, 5, 6]]),
    ("C", (2, 2, 2, 2, 2)): ([0, 4], [[14]]),
    ("P", (2, 3, 2, 3)): ([0, 5], [[13, 14]]),
    ("P", (3, 2, 2, 3)): ([5], [[0, 1, 2], [13, 14]]),
    ("C", (2, 2, 3, 2, 2, 3)): ([0, 9], [[4, 5, 6]]),
    ("P", (2, 2, 2, 3)): ([0, 4], [[14, 15]]),
    ("P", (2, 2, 3, 2)): ([2, 7], [[9, 10, 11]]),
    ("P", (2, 2, 2, 2)): ([0, 4], [[14, 15, 16]]),
    ("P", (3, 2, 3, 2, 3)): ([], [[0, 1, 2], [5, 6, 7], [10, 11, 12]]),
    ("P", (2, 2, 3, 2, 3)): ([0], [[4, 5, 6], [9, 10, 11]]),
    ("P", (2, 3, 2, 2, 3)): ([0, 5], [[9, 10, 11]]),
    ("P", (3, 2, 2, 2, 3)): ([5], [[0, 1, 2], [9, 10, 11]]),
    ("P", (2, 2, 2, 2, 3)): ([0, 4], [[8, 9, 10]]),
    ("P", (2, 2, 3, 2, 2)): ([0, 9], [[4, 5, 6]]),
}


def describe(kind, w, ray_set, shared, private):
    s = set(ray_set)
    for i, sh in enumerate(shared):
        if s == set(sh):
            return f"S{i + 1}"
        if len(s) == 1 and s <= set(sh):
            return f"ray of S{i + 1}"
    for i, pr in enumerate(private):
        if pr and s == set(pr):
            return f"Q{i + 1}"
    raise AssertionError(("no description", kind, w, ray_set))


def check_certificate(kind, w, cert):
    n, cliques, adj, spare, shared, private = build_component(kind, w)
    frozen, blocks = cert
    assert all(spare[u] == 0 for u in frozen)
    sig = []
    for blk in blocks:
        assert blk
        caps = {spare[u] for u in blk}
        sig.append((len(blk), max(caps)))
    groups = [[u] for u in frozen] + blocks
    flat = [u for g in groups for u in g]
    assert len(flat) == len(set(flat))
    for a, b in combinations(range(len(groups)), 2):
        assert not any(v in adj[u] for u in groups[a] for v in groups[b])

    def picks(i, chosen):
        if i == len(blocks):
            for cl in cliques:
                assert sum(1 for v in cl if v in chosen) == 1
            return 1
        return sum(picks(i + 1, chosen | {u}) for u in blocks[i])
    picks(0, frozenset(frozen))
    desc = ([describe(kind, w, [u], shared, private) for u in frozen],
            [describe(kind, w, blk, shared, private) for blk in blocks])
    return sig, desc


def selection_ok(sig):
    """Lemma 10: blocks of sizes a_i with caps d_i (each ray has at most d_i neighbours outside
    its block). One vertex per block, pairwise non-adjacent, exists under the stated criterion."""
    r = len(sig)
    assert all(a >= 1 for a, _ in sig), "empty block"
    if r == 1:
        return sig[0][0] >= 1
    if r == 2:
        (a, da), (b, db) = sig
        return da < b or db < a
    if r == 3:
        for (a, da), (b, db), (c, dc) in permutations(sig):
            good = a >= 1
            for k2 in range(da + 1):
                for k3 in range(da + 1 - k2):
                    r2, r3 = b - k2, c - k3
                    if r2 < 1 or r3 < 1 or not (r3 > db or r2 > dc):
                        good = False
            if good:
                return True
        return False
    return False


def check_components(use_cycle_filter=True, certificates=None, p0_cap=None):
    certificates = CERTIFICATES if certificates is None else certificates
    comps = all_components(19, use_cycle_filter)
    bad_cycles = sorted(c for c in all_components(19, False) if c[0] == "C" and c not in all_components(19, True))
    hard = sorted((size(*c), c) for c in comps if not has_frozen_transversal(*c))
    sigs, table = {}, []
    for n, c in hard:
        assert c in certificates, f"no certificate for {c}"
        sig, desc = check_certificate(c[0], c[1], certificates[c])
        if p0_cap is not None and c == ("P", ()):
            sig = [(5, p0_cap)]
        sigs[c] = sig
        table.append({"n": n, "kind": c[0], "w": list(c[1]), "frozen": desc[0], "blocks": desc[1],
                      "sig": sig})
    sizes = sorted({n for n, _ in hard})
    by_size = {}
    for n, c in hard:
        by_size.setdefault(n, []).append(c)
    skeletons = []

    def rec(rem, start, cur):
        if cur:
            skeletons.append(list(cur))
        for i in range(start, len(hard)):
            n, c = hard[i]
            if n <= rem:
                rec(rem - n, i, cur + [hard[i]])
    rec(19, 0, [])
    sig_types = set()
    for sk in skeletons:
        blocks = [b for _, c in sk for b in sigs[c]]
        assert len(blocks) <= 3
        assert selection_ok(blocks), (sk, blocks)
        sig_types.add(tuple(sorted(blocks)))
    n19 = [sk for sk in skeletons if sum(n for n, _ in sk) == 19]
    return {"hard": len(hard), "sizes": sizes, "skeletons": len(skeletons), "skeletons19": len(n19),
            "bad_cycles": len(bad_cycles), "sig_types": sorted(sig_types), "table": table,
            "n19": [[f"{c[0]}{c[1]}" for _, c in sk] for sk in n19]}


# ----------------------------------------------------------------------------------------------
# T1. Theorem 1 on the base cases CEG18 (R^4) and LBPC21 (C^6).
# ----------------------------------------------------------------------------------------------
W = q(0, 1)       # omega
WB = q(-1, -1)    # omega bar = omega^2


def ceg18():
    rows = ["1000", "0100", "0010", "++++", "+++-", "+-++", "+-+-", "+--+", "+---", "++00",
            "+00+", "+00-", "+0-0", "0+0+", "0+0-", "0+-0", "00++", "00+-"]
    val = {"1": q(1), "0": q(0), "+": q(1), "-": q(-1)}
    return [[val[ch] for ch in r] for r in rows]


def lbpc21():
    tab = ["111111", "11bwwb", "1b1wbw", "1bwbw1", "1ww1bb", "1wbb1w", "11wbbw", "1w1bwb", "1wbwb1",
           "1bb1ww", "1bww1b", "1bbb11", "1b11bb", "1w1w1w", "1ww1w1", "1ww11w", "11www1", "11b1bb",
           "11bb1b", "111www", "1b1bb1"]
    val = {"1": q(1), "w": W, "b": WB}
    return [[val[ch] for ch in r] for r in tab]


def ks_structure(vecs, d):
    n = len(vecs)
    orth = [[i != j and iszero(inner(vecs[i], vecs[j])) for j in range(n)] for i in range(n)]
    for i, j in combinations(range(n), 2):
        assert rank([vecs[i], vecs[j]]) == 2, "rays must be distinct"
    bases = []

    def grow(cl, cand):
        if len(cl) == d:
            bases.append(frozenset(cl))
            return
        for idx, v in enumerate(cand):
            grow(cl + [v], [u for u in cand[idx + 1:] if orth[v][u]])
    grow([], list(range(n)))
    return orth, bases


def colourable(n, orth, bases):
    order = sorted(bases, key=lambda b: min(b))

    def bt(i, f):
        if i == len(order):
            return True
        b = order[i]
        ones = [v for v in b if f.get(v) == 1]
        if len(ones) > 1:
            return False
        if len(ones) == 1:
            f2 = dict(f)
            for v in b:
                f2.setdefault(v, 0)
            return bt(i + 1, f2)
        for v in b:
            if f.get(v) == 0 or any(f.get(u) == 1 for u in range(n) if orth[v][u]):
                continue
            f2 = dict(f)
            f2[v] = 1
            ok = True
            for u in b:
                if u != v:
                    if f2.get(u) == 1:
                        ok = False
                        break
                    f2[u] = 0
            if ok and bt(i + 1, f2):
                return True
        return False
    return bt(0, {})


def weight(vecs, x, u):
    """|<x|u>|^2 / (|x|^2 |u|^2), an exact rational."""
    c = inner(vecs[x], vecs[u])
    num = mul(c, conj(c))
    nx, nu = inner(vecs[x], vecs[x]), inner(vecs[u], vecs[u])
    assert num[1] == 0 and nx[1] == 0 and nu[1] == 0
    return num[0] / (nx[0] * nu[0])


def is_orthonormal_set(orth, S):
    return all(orth[a][b] for a, b in combinations(sorted(S), 2))


def theorem1_argument(vecs, orth, bases, u, slack=2):
    """The proof of Lemma 6 for the ray u, with exact weights. Returns w(R_u)."""
    n = len(vecs)
    R = [x for x in range(n) if x != u and not orth[u][x]]
    w = {x: weight(vecs, x, u) for x in R}
    A = sorted({frozenset(b & set(R)) for b in bases if u not in b}, key=sorted)
    assert A
    for a in A:
        assert sum(w[x] for x in a) == 1                                   # Lemma 4
        assert is_orthonormal_set(orth, a)
    # Lemma 5 on every nonempty family of contexts (all subfamilies when few, else those through each ray)
    fams = []
    if len(A) <= 12:
        for r in range(1, len(A) + 1):
            fams += list(combinations(A, r))
    for x in R:
        F = [a for a in A if x in a]
        if F:
            fams.append(tuple(F))
    for F in fams:
        U = frozenset().union(*F)
        P = frozenset(F[0]).intersection(*F)
        assert sum(w[z] for z in U) + sum(w[z] for z in P) >= 2              # Lemma 5
    freq = {x: sum(1 for a in A if x in a) for x in R}
    x = max(R, key=lambda z: (freq[z], -z))
    F = [a for a in A if x in a]
    U = frozenset().union(*F)
    P = frozenset(F[0]).intersection(*F)
    A0 = next(a for a in A if x not in a)
    y = next(z for z in A0 if not orth[x][z])
    assert y not in U
    D = next(a for a in A if x not in a and y not in a)
    assert not (D & P)
    assert is_orthonormal_set(orth, P | (D & U))
    assert sum(w[z] for z in D - U) >= sum(w[z] for z in P)
    total = sum(w.values())
    assert total >= sum(w[z] for z in U) + sum(w[z] for z in P) + w[y] > slack
    return total


def base_case(name, vecs, d, expected_bases, slack=2):
    n = len(vecs)
    orth, bases = ks_structure(vecs, d)
    assert len(bases) == expected_bases
    assert not colourable(n, orth, bases), f"{name} must be a Kochen-Specker set"
    assert n >= 3 * d + 1                                                   # Theorem 1
    wmin = None
    for B in bases:
        tot = 0
        for u in B:
            wr = theorem1_argument(vecs, orth, bases, u, slack)
            tot += wr
            wmin = wr if wmin is None else min(wmin, wr)
        assert tot == n - d                                                  # Parseval
    return {"rays": n, "bases": len(bases), "wmin": wmin}


# ----------------------------------------------------------------------------------------------
# Figure data and main
# ----------------------------------------------------------------------------------------------
def wa_upper(d):
    """Rank-one entries of the table in Waegell-Aravind (arXiv:1702.05215v1, Fig. 4)."""
    cands = []
    rows = {3: 49, 4: 18, 5: 29, 6: 21, 7: 32, 8: 34, 9: 39, 10: 39, 11: 40}
    for base, per in rows.items():
        if d % base == 0:
            cands.append(per * (d // base))
    m, rem = divmod(d, 6)
    extra = {1: (21, 11, 2), 2: (21, 13, 1), 3: (21, 18, 2), 4: (21, 18, 1), 5: (21, 20, 2)}
    if rem in extra:
        a, b, mmin = extra[rem]
        if m >= mmin:
            cands.append(a * m + b)
    return min(cands) if cands else None


def bwx_lower(d):
    """Lower bounds stated in Bu-Wu-Xu (arXiv:2612.27917v1): Theorems 1, 2, 4, Appendix D, proof of Theorem 2."""
    return {3: 25, 4: 18, 5: 19, 6: 21}.get(d, 3 * d // 2 + 11)


def main():
    s18 = base_case("CEG18", ceg18(), 4, 9)
    s21 = base_case("LBPC21", lbpc21(), 6, 7)
    print(f"T1 Theorem 1 argument: CEG18 ({s18['rays']} rays, {s18['bases']} bases, min w(R_u) = {s18['wmin']}); "
          f"LBPC21 ({s21['rays']} rays, {s21['bases']} bases, min w(R_u) = {s21['wmin']}); Parseval sums equal n - d")
    n7 = lemma7_configurations(7)
    assert n7 == 22, n7
    print(f"T2 Lemma 7: {n7} configurations of a third 5-clique, each excluded by a basis obstruction")
    comp = check_components()
    assert comp["hard"] == 19 and comp["skeletons"] == 32 and comp["skeletons19"] == 4
    assert comp["bad_cycles"] == 7, comp["bad_cycles"]
    assert comp["sizes"] == [5, 7, 10, 11, 12, 13, 15, 16, 17, 18, 19]
    print(f"T3 Theorem 2: {comp['bad_cycles']} cycle types excluded by Lemma 8, {comp['hard']} components "
          f"without a frozen transversal, {comp['skeletons']} multisets with at most 19 rays "
          f"({comp['skeletons19']} with exactly 19), all meeting Lemma 10")
    dd = list(range(3, 41))
    fig = {"d": dd, "ours": [3 * d + 1 for d in dd], "bwx": [bwx_lower(d) for d in dd],
           "wa": [wa_upper(d) for d in dd]}
    assert min(d for d in dd if 3 * d + 1 > bwx_lower(d)) == 7
    assert all(3 * d + 1 > bwx_lower(d) for d in dd if d >= 7)
    COUNTS = {"lemma7": n7, "hard": comp["hard"], "skeletons": comp["skeletons"],
              "skeletons19": comp["skeletons19"], "bad_cycles": comp["bad_cycles"],
              "ceg_wmin": str(s18["wmin"]), "lbpc_wmin": str(s21["wmin"])}
    print("COUNTS " + json.dumps(COUNTS))
    print("TABLE " + json.dumps(comp["table"]))
    print("SIGTYPES " + json.dumps(comp["sig_types"]))
    print("N19 " + json.dumps(comp["n19"]))
    print("FIGDATA " + json.dumps(fig))
    print("check: all assertions held: Theorem 1 argument on CEG18 and LBPC21, Lemma 7, Theorem 2 enumeration "
          "(Lemmas 8-10)")


if __name__ == "__main__":
    main()
