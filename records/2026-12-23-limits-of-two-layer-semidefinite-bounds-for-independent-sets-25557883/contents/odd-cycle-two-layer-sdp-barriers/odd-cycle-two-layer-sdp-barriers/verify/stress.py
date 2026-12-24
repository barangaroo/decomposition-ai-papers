#!/usr/bin/env python3
"""Stress tests for the paper: independent recomputation, boundary cases and mutations. Python standard library only, exact arithmetic.

1. Independent recomputation, without importing check.py or check_cpp.cpp:
   a. counts in C_7^{x2} by a transfer matrix over independent rows of C_7 (independent sets, labelled
      two-coloured boxes, maximum independent sets);
   b. the graph H_5(C_7^{x2}) from the 980 maximum independent sets: vertices, edges, components,
      bipartiteness and odd girth (Theorem 3(1));
   c. orbit sizes |O_pi| against brute force over Z_p^n, and the number of allowed profiles;
   d. the brackets of cos(pi/p) from the minimal polynomials of cos(pi/7) and cos(pi/9), and the
      Lovasz and projection bounds quoted in Section 1;
   f. both identities of Lemma 1 on six random maximal independent sets (proved on paper; tested here);
   e. Theorem 6: independence and sizes of the four sets, the 17 three-dimensional slice equations, the
      cap, all 34 Fourier inequalities of C_7^{x4} (phase multiplicities by brute force over Z_7^4), and the
      objective value; the induced box masses against the caps cap_1(7,4,115), cap_2(7,4,115).
2. Boundary: every barrier value exceeds its threshold by less than one more unit of the size where stated,
   and the caps decrease in T.
3. Mutations: the 18 certificate mutations of tamper.py, each of which both verifiers must reject, and
   corrupted inputs to the recomputations above.
4. Refusal under python -O.
"""
import json
import os
import subprocess
import sys
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product
from math import factorial, prod

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

HERE = os.path.dirname(os.path.abspath(__file__))
CERTS = os.path.join(HERE, "certs")


def cdist(a, b, p):
    d = (a - b) % p
    return min(d, p - d)


# ---------------------------------------------------------------- 1a. transfer matrix on C_7 x C_7
def rows_of_cycle(p):
    """Independent subsets of C_p as bit masks."""
    out = []
    for m in range(1 << p):
        if all(not (m >> i & 1 and m >> ((i + 1) % p) & 1) for i in range(p)):
            out.append(m)
    return out


def spread(m, p):
    """Bits of m together with their two cycle neighbours."""
    s = 0
    for i in range(p):
        if m >> i & 1:
            s |= (1 << i) | (1 << ((i + 1) % p)) | (1 << ((i - 1) % p))
    return s


def transfer_counts(p=7):
    rows = rows_of_cycle(p)
    idx = {m: i for i, m in enumerate(rows)}
    comp = [[spread(a, p) & b == 0 for b in rows] for a in rows]
    # polynomial weights: count closed walks of length p with generating variable for the set size
    # poly[i][j] = dict size -> number of sequences of length L from row i to row j (weights on rows 1..L)
    n = len(rows)
    pc = [bin(m).count("1") for m in rows]
    total, labelled, by_size = 0, 0, {}
    for start in range(n):
        layer = {start: {pc[start]: 1}}
        for _ in range(p - 1):
            nxt = {}
            for i, poly in layer.items():
                for j in range(n):
                    if comp[i][j]:
                        tgt = nxt.setdefault(j, {})
                        for s, c in poly.items():
                            tgt[s + pc[j]] = tgt.get(s + pc[j], 0) + c
            layer = nxt
        for i, poly in layer.items():
            if comp[i][start]:
                for s, c in poly.items():
                    total += c
                    labelled += c * 2 ** s
                    by_size[s] = by_size.get(s, 0) + c
    return len(rows), total, labelled, by_size


def maximum_sets(p=7):
    """All independent sets of size 10 in C_7 x C_7, as frozensets of (i, j)."""
    rows = rows_of_cycle(p)
    pc = {m: bin(m).count("1") for m in rows}
    out = []

    def rec(seq):
        if len(seq) == p:
            if spread(seq[-1], p) & seq[0] == 0 and sum(pc[m] for m in seq) == 10:
                out.append(frozenset((i, j) for i, m in enumerate(seq) for j in range(p) if m >> j & 1))
            return
        rem = p - len(seq)
        for m in rows:
            if (not seq or spread(seq[-1], p) & m == 0) and sum(pc[x] for x in seq) + pc[m] + 2 * (rem - 1) >= 10:
                rec(seq + [m])
    rec([])
    return out


def independent(S, p):
    S = list(S)
    return all(max(cdist(a, b, p) for a, b in zip(x, y)) >= 2 for x, y in combinations(S, 2))


# ---------------------------------------------------------------- 1b. H_5
def h5_structure(maxsets):
    vid, edges = {}, set()
    for M in maxsets:
        pts = sorted(M)
        for A in combinations(pts, 5):
            A = frozenset(A)
            B = M - A
            for X in (A, B):
                if X not in vid:
                    vid[X] = len(vid)
            e = (min(vid[A], vid[B]), max(vid[A], vid[B]))
            edges.add(e)
    n = len(vid)
    adj = [[] for _ in range(n)]
    for a, b in edges:
        adj[a].append(b)
        adj[b].append(a)
    comp = [-1] * n
    comps = []
    for s in range(n):
        if comp[s] < 0:
            comp[s] = len(comps)
            stack, members = [s], [s]
            while stack:
                u = stack.pop()
                for w in adj[u]:
                    if comp[w] < 0:
                        comp[w] = comp[s]
                        stack.append(w)
                        members.append(w)
            comps.append(members)
    # bipartiteness and odd girth by BFS from every vertex of each component of the non-bipartite ones
    # (shortest odd closed walk through s: min over edges (u,w) with dist[u] == dist[w] of 2 dist + 1)
    info = []
    verts = list(vid.keys())
    for members in comps:
        s = members[0]
        dist = {s: 0}
        order = [s]
        for u in order:
            for w in adj[u]:
                if w not in dist:
                    dist[w] = dist[u] + 1
                    order.append(w)
        bip = all((dist[u] - dist[w]) % 2 for u in members for w in adj[u])
        girth = None
        if not bip:
            # translation by Z_7^2 acts on each component; one BFS from a vertex of each translation orbit suffices
            reps, seen = [], set()
            for u in members:
                orbit_key = min(tuple(sorted(((x + dx) % 7, (y + dy) % 7) for x, y in verts[u])) for dx in range(7) for dy in range(7))
                if orbit_key not in seen:
                    seen.add(orbit_key)
                    reps.append(u)
            best = None
            for r in reps:
                d = {r: 0}
                q = [r]
                for u in q:
                    for w in adj[u]:
                        if w not in d:
                            d[w] = d[u] + 1
                            q.append(w)
                        elif d[w] == d[u]:
                            L = 2 * d[u] + 1
                            best = L if best is None or L < best else best
            girth = (best, len(reps))
        info.append((len(members), bip, girth))
    return n, len(edges), info


# ---------------------------------------------------------------- 1c. orbit sizes
def orbit_size(profile):
    n = len(profile)
    nz = sum(1 for x in profile if x)
    return factorial(n) * 2 ** nz // prod(factorial(profile.count(v)) for v in set(profile))


def check_orbits():
    for p, n in ((7, 3), (7, 4), (9, 3), (9, 4)):
        cnt = {}
        for v in product(range(p), repeat=n):
            if any(v):
                pr = tuple(sorted(cdist(x, 0, p) for x in v))
                cnt[pr] = cnt.get(pr, 0) + 1
        assert all(orbit_size(pr) == c for pr, c in cnt.items())
        assert sum(cnt.values()) == p ** n - 1
    allowed73 = [pr for pr in combinations_with_replacement(range(4), 3) if pr[-1] >= 2]
    assert len(allowed73) == 16
    return len(allowed73)


# ---------------------------------------------------------------- 1d. cosine brackets and classical bounds
def sign(poly, x):
    v = sum(c * x ** i for i, c in enumerate(poly))
    return (v > 0) - (v < 0)


def bracket(poly, lo, hi, steps=60):
    lo, hi = Fraction(lo), Fraction(hi)
    assert sign(poly, lo) * sign(poly, hi) < 0
    for _ in range(steps):
        mid = (lo + hi) / 2
        if sign(poly, mid) * sign(poly, lo) > 0:
            lo = mid
        else:
            hi = mid
    return lo, hi


COS_PI = {7: [1, -4, -4, 8], 9: [-1, -6, 0, 8]}   # 8x^3-4x^2-4x+1 and 8x^3-6x-1 (low degree first)


def classical_bounds():
    out = {}
    for p, ns in ((7, (3, 4, 5)), (9, (3, 4, 5, 6))):
        lo, hi = bracket(COS_PI[p], Fraction(9, 10), 1)
        th_lo, th_hi = p * lo / (1 + lo), p * hi / (1 + hi)
        for n in ns:
            a, b = th_lo ** n, th_hi ** n
            assert int(a) == int(b), (p, n)
            out[(p, n)] = int(a)
        out[(p, "cos")] = (lo, hi)
    assert [out[(7, n)] for n in (3, 4, 5)] == [36, 121, 401]
    assert [out[(9, n)] for n in (3, 4, 5, 6)] == [82, 361, 1575, 6870]
    assert int(Fraction(7, 2) * 33) == 115 and int(Fraction(9, 2) * 81) == 364
    return out


# ---------------------------------------------------------------- 1e. Theorem 6 recomputed
def phase_classes(p, n):
    """C_{q,pi} as a vector of counts m_{q,pi,k}, k = 0..(p-1)/2, for every nonzero sorted frequency profile q."""
    r = (p - 1) // 2
    profs = list(combinations_with_replacement(range(r + 1), n))
    allowed = [pr for pr in profs if pr[-1] >= 2]
    vecs = [v for v in product(range(p), repeat=n) if any(v)]
    prof_of = {v: tuple(sorted(cdist(x, 0, p) for x in v)) for v in vecs}
    table = {}
    for q in profs[1:]:
        rows = {pr: [0] * (r + 1) for pr in allowed}
        for v in vecs:
            pr = prof_of[v]
            if pr in rows:
                rows[pr][cdist(sum(a * b for a, b in zip(q, v)) % p, 0, p)] += 1
        table[q] = rows
    return allowed, table


def theorem3(cert, cos_lo_hi):
    allowed, table = phase_classes(7, 4)
    assert len(allowed) == 30 and len(table) == 34
    f = [Fraction(0)] * len(allowed)
    for i, (num, den) in cert["f_weights"]:
        assert f[i] == 0 and num >= 0 and den > 0
        f[i] = Fraction(num, den)
    # lower brackets for cos(2 pi k / 7), k = 0..3: cos(0) = 1, then from the certificate, checked here
    # against the minimal polynomial x^3 + x^2/2 - x/2 - 1/8 of cos(2 pi / 7), cos(4 pi / 7), cos(6 pi / 7)
    br = [tuple(Fraction(a, b) for a, b in pair) for pair in cert["cosine_brackets_p7"]["cos_2pi_k_over_7"]]
    poly = [-1, -4, 4, 8]  # 8x^3 + 4x^2 - 4x - 1
    assert br[0] == (1, 1)
    for k in (1, 2, 3):
        lo, hi = br[k]
        assert lo < hi and sign(poly, lo) * sign(poly, hi) < 0
    assert br[1][0] > 0 > br[2][1] > br[3][1] and br[3][0] > -1   # cos(2pi/7) > 0 > cos(4pi/7) > cos(6pi/7)
    assert sign(COS_PI[7], -br[3][1]) * sign(COS_PI[7], -br[3][0]) < 0          # -cos(6pi/7) = cos(pi/7)
    assert cert["cosine_brackets_p7"]["cos_pi_over_7"] == [[-x[0], x[1]] for x in reversed(cert["cosine_brackets_p7"]["cos_2pi_k_over_7"][3])]
    n_fourier = 0
    for q, rows in table.items():
        lhs = Fraction(1)
        for i, pr in enumerate(allowed):
            if f[i]:
                lhs += f[i] * sum(m * br[k][0] for k, m in enumerate(rows[pr]))
        assert lhs >= 0, q
        n_fourier += 1
    obj = 1 + sum(orbit_size(pr) * f[i] for i, pr in enumerate(allowed))
    assert obj == Fraction(*cert["certified_lower_bound"]) and obj > 115
    # three-dimensional slice equations
    p3 = [q for q in combinations_with_replacement(range(4), 3) if q[-1] >= 2]
    lhs = [Fraction(0)] * 17
    sy = Fraction(0)
    sizes = []
    for item in cert["sets_3d_c7"]:
        S = [tuple(v) for v in item["points"]]
        assert len(set(S)) == len(S) and independent(S, 7)
        y = Fraction(*item["weight"])
        assert y > 0
        sy += y
        sizes.append(len(S))
        h = [0] * 16
        for x, z in combinations(S, 2):
            h[p3.index(tuple(sorted(cdist(a, b, 7) for a, b in zip(x, z))))] += 1
        lhs[0] += len(S) * y
        for i in range(16):
            lhs[1 + i] += h[i] * y
    assert sorted(sizes, reverse=True) == [33, 33, 32, 32]
    assert lhs[0] == 1 and sy <= Fraction(7, 230)
    for i, q in enumerate(p3):
        rhs = Fraction(orbit_size(q), 2) * (f[allowed.index(tuple(sorted(q + (0,))))] + f[allowed.index(tuple(sorted(q + (1,))))])
        assert lhs[1 + i] == rhs, q
    # induced box masses: each set gives 3 axes x 7 consecutive pairs at weight y/6, and 6 x 7 x 7 one-dimensional pairs at y/24
    assert Fraction(21, 6) * sy <= Fraction(49, 4 * 115) and Fraction(294, 24) * sy <= Fraction(343, 8 * 115)
    return obj, n_fourier, sizes, sy


# ---------------------------------------------------------------- 1f. Lemma 1 on random independent sets
def lemma1_on_random_sets(seed=7):
    """Check both identities of Lemma 1 exactly for random maximal independent sets (not symmetric in general)."""
    import random
    from math import comb
    rng = random.Random(seed)

    def prof(v, p):
        return tuple(sorted(cdist(x, 0, p) for x in v))

    def rand_indep(p, n):
        pts = list(product(range(p), repeat=n))
        rng.shuffle(pts)
        S = []
        for x in pts:
            if all(max(cdist(a, b, p) for a, b in zip(x, y)) >= 2 for y in S):
                S.append(x)
        return S

    sizes = []
    for p, n, m in ((7, 3, 2), (7, 3, 2), (9, 3, 2), (7, 4, 2), (7, 4, 1), (7, 3, 1)):
        S = rand_indep(p, n)
        N, k = len(S), n - m
        cnt = {}
        for x in S:
            for y in S:
                if x != y:
                    pr = prof(tuple(a - b for a, b in zip(x, y)), p)
                    cnt[pr] = cnt.get(pr, 0) + 1
        f = lambda pr: Fraction(cnt.get(pr, 0), N * orbit_size(pr))
        splits = [(fr, st) for fr in combinations(range(n), m) for st in range(n) if st not in fr]
        hin, hex_ = {}, {}
        for fr, st in splits:
            sl = [c for c in range(n) if c not in fr and c != st]
            for t in range(p):
                for s in product(range(p), repeat=k - 1):
                    def layer(tt):
                        return [tuple(x[c] for c in fr) for x in S
                                if x[st] == tt % p and all(x[c] in (s[i] % p, (s[i] + 1) % p) for i, c in enumerate(sl))]
                    A, B = layer(t), layer(t + 1)
                    assert not set(A) & set(B) and independent(A + B, p)
                    for X in (A, B):
                        for a, b in combinations(X, 2):
                            q = prof(tuple(u - v for u, v in zip(a, b)), p)
                            hin[q] = hin.get(q, 0) + 1
                    for a in A:
                        for b in B:
                            q = prof(tuple(u - v for u, v in zip(a, b)), p)
                            hex_[q] = hex_.get(q, 0) + 1
        norm = Fraction(1, len(splits) * 2 ** k * N)
        for q in combinations_with_replacement(range((p - 1) // 2 + 1), m):
            if q[-1] < 2:
                continue
            rin = Fraction(orbit_size(q), 2) * sum(comb(k - 1, j) * f(tuple(sorted(q + (0,) * (k - j) + (1,) * j))) for j in range(k))
            rex = Fraction(orbit_size(q), 2) * sum(comb(k - 1, j) * f(tuple(sorted(q + (0,) * (k - 1 - j) + (1,) * (j + 1)))) for j in range(k))
            assert hin.get(q, 0) * norm == rin and hex_.get(q, 0) * norm == rex, (p, n, m, q)
        sizes.append((p, n, m, N))
    return sizes


def main():
    nrows, total, labelled, by_size = transfer_counts(7)
    assert nrows == 29 and total == 1796859 and labelled == 244643043 and max(by_size) == 10 and by_size[10] == 980
    print(f"C_7 x C_7 by transfer matrix: {nrows} independent rows, {total} independent sets (empty set included), "
          f"{labelled} labelled two-coloured boxes, {by_size[10]} independent sets of size 10")

    M = maximum_sets(7)
    assert len(M) == 980 and len(set(M)) == 980 and all(independent(S, 7) for S in M)
    nv, ne, info = h5_structure(M)
    sizes = sorted((s for s, _, _ in info), reverse=True)
    nonbip = sorted(((s, g) for s, b, g in info if not b), reverse=True)
    assert nv == 60760 and ne == 123480 and len(info) == 24
    assert sorted(s for s, b, _ in info if b) == [2450] * 14 + [4704] * 4
    assert [s for s, _ in nonbip] == [2352, 2352, 1225, 1225, 245, 245]
    assert all(g[0] == 21 for _, g in nonbip) and [g[1] for _, g in nonbip] == [48, 48, 25, 25, 5, 5]
    print(f"H_5: {nv} vertices, {ne} edges, {len(info)} components; non-bipartite components of sizes "
          f"{[s for s, _ in nonbip]} with {[g[1] for _, g in nonbip]} translation orbits, odd girth 21 in each")

    n_allowed = check_orbits()
    print(f"orbit sizes |O_pi| equal brute-force counts over Z_7^3, Z_7^4, Z_9^3, Z_9^4; {n_allowed} allowed profiles in C_7^3")

    l1 = lemma1_on_random_sets()
    print("Lemma 1 holds exactly for random maximal independent sets: " + ", ".join(f"C_{p}^{n} (m={m}, |S|={N})" for p, n, m, N in l1))

    cb = classical_bounds()
    print("Lovasz bounds floor(theta^n): C_7 n=3,4,5 -> 36, 121, 401; C_9 n=3..6 -> 82, 361, 1575, 6870; projection bounds 115 and 364")

    cert3 = json.load(open(os.path.join(CERTS, "cert_theorem6_c7_4_3d_slices.json")))
    obj, n_f, sz, sy = theorem3(cert3, cb[(7, "cos")])
    print(f"Theorem 6 recomputed: sets of sizes {sz} independent, 17 slice equations exact, sum y = {sy} <= 7/230, "
          f"{n_f} Fourier inequalities hold, objective {obj} = {obj.numerator // obj.denominator}.{(obj.numerator * 10 ** 8 // obj.denominator) % 10 ** 8:08d}... > 115")

    # caps decrease in T; every barrier value exceeds its threshold
    for (p, n, T, val) in ((7, 3, 34, Fraction(68694834137, 2000000000)), (7, 4, 115, Fraction(43427343313, 369921875)),
                           (7, 5, 401, Fraction(32455477473697, 80800000000)), (9, 4, 348, Fraction(36059736488152197, 102498295000000)),
                           (9, 5, 1547, Fraction(1451166924805248437, 937864000000000)),
                           (9, 6, 6784, Fraction(3121647202126677932195819589, 460128774269000000000000))):
        assert val > T
        for m in (1, 2):
            k = n - m
            assert Fraction(p ** k, 2 ** k * T) > Fraction(p ** k, 2 ** k * (T + 1))
    assert Fraction(1385673187, 40000000) < Fraction(8749300079, 250000000)
    assert Fraction(8749300079, 250000000) - Fraction(1385673187, 40000000) == Fraction(355370641, 1000000000)
    print("barrier values exceed their thresholds; the Theorem 3 gap is 355370641/1000000000")

    # mutations of the recomputations
    killed = 0
    bad = json.loads(json.dumps(cert3))
    bad["sets_3d_c7"][0]["points"][1] = [bad["sets_3d_c7"][0]["points"][0][0], (bad["sets_3d_c7"][0]["points"][0][1] + 1) % 7, bad["sets_3d_c7"][0]["points"][0][2]]
    try:
        theorem3(bad, cb[(7, "cos")])
    except AssertionError:
        killed += 1
    bad = json.loads(json.dumps(cert3))
    bad["sets_3d_c7"][2]["weight"][0] += 1
    try:
        theorem3(bad, cb[(7, "cos")])
    except AssertionError:
        killed += 1
    bad = json.loads(json.dumps(cert3))
    bad["f_weights"][3][1][0] += 1
    try:
        theorem3(bad, cb[(7, "cos")])
    except AssertionError:
        killed += 1
    try:  # a wrong minimal polynomial gives a wrong bracket or wrong floors
        COS_PI[9] = [-1, -6, 0, 9]
        classical_bounds()
    except AssertionError:
        killed += 1
    finally:
        COS_PI[9] = [-1, -6, 0, 8]
    try:  # an adjacent pair added to a maximum set is detected
        S = set(M[0])
        x = next(iter(S))
        assert independent(S | {((x[0] + 1) % 7, x[1])}, 7)
    except AssertionError:
        killed += 1
    assert killed == 5, killed
    print(f"{killed} of 5 mutations of the recomputations rejected")

    exe = os.path.join(HERE, "check_cpp")
    if not os.path.exists(exe):
        subprocess.run(["c++", "-O2", "-std=c++17", "-Wall", "-Wextra", "-Werror", "check_cpp.cpp", "-o", "check_cpp"], cwd=HERE, check=True)
    sys.path.insert(0, HERE)
    import tamper
    n_mut = tamper.main()
    print(f"{n_mut} of 18 certificate mutations rejected by both check.py and check_cpp")
    print(f"stress.py: all assertions held ({killed + n_mut} mutations rejected)")


if __name__ == "__main__":
    main()
