#!/usr/bin/env python3
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization (-O).")

"""
Method B verifier (written separately from micro_test.py; shares no code with it).

Groups are implemented directly (permutations composed on the fly, modular arithmetic, and the
dihedral group as pairs).  Counts are obtained by full backtracking over all assignments (small
cases) and by inclusion-exclusion formulas (large cases), not by propagation along the tree.

  B1  Theorem 1: counts and pair marginals by backtracking over G^n.
  B2  Proposition 5: counts by backtracking over G^(2t) (or G^(2t-1)).
  B3  Theorem 2: closed-form inclusion-exclusion per orbit representative; the same instances as
      micro_test.py, including the comparison with Proposition 5 at N = 307 (made by both programs).
  B4  Theorem 3: Z_F and gamma_F by inclusion-exclusion over the coinciding classes; b_2^# as the mean over
      the second component of products of the marginal avoidance probabilities 1 - u_1(z); hypotheses and conclusion asserted.
  B5  Proposition 6: unordered triples with given XOR.
  B6  Corollary 7: exact total variation by solving for the last permutation value.

Prints decimals truncated to 8 digits for reading; stress.py compares the exact values with micro_test.py.
"""

import sys
from fractions import Fraction
from itertools import combinations, permutations, product


def compose(p, q):
    return tuple(p[i] for i in q)


def perm_group(gens):
    ident = tuple(range(len(gens[0])))
    elems, todo = {ident}, [ident]
    while todo:
        x = todo.pop()
        for g in gens:
            y = compose(x, g)
            if y not in elems:
                elems.add(y)
                todo.append(y)
    elems = sorted(elems)
    return elems


class PG:
    """Permutation group; multiplication by composition each time (no table)."""

    def __init__(self, name, gens):
        self.name = name
        self.els = perm_group(gens)
        self.N = len(self.els)
        self.e = tuple(range(len(gens[0])))

    def m(self, a, b):
        return compose(a, b)

    def i(self, a):
        r = [0] * len(a)
        for k, v in enumerate(a):
            r[v] = k
        return tuple(r)


class ZN:
    def __init__(self, n):
        self.name, self.N, self.e, self.els = "Z%d" % n, n, 0, list(range(n))

    def m(self, a, b):
        return (a + b) % self.N

    def i(self, a):
        return (self.N - a) % self.N


class F2k:
    def __init__(self, k):
        self.name, self.N, self.e, self.els = "F2^%d" % k, 2 ** k, 0, list(range(2 ** k))

    def m(self, a, b):
        return a ^ b

    def i(self, a):
        return a


class Dih:
    """Pairs (r, s): x -> (-1)^s x + r acting on Z/m; composition of affine maps."""

    def __init__(self, m):
        self.mm, self.N, self.name = m, 2 * m, "D%d" % (2 * m)
        self.e = (0, 0)
        self.els = [(r, s) for s in (0, 1) for r in range(m)]

    def m(self, a, b):
        # (a o b)(x) = a(b(x)) ; b(x) = (-1)^sb x + rb ; a(y) = (-1)^sa y + ra
        ra, sa = a
        rb, sb = b
        return ((ra + (rb if sa == 0 else -rb)) % self.mm, (sa + sb) % 2)

    def i(self, a):
        r, s = a
        return ((-r) % self.mm, 0) if s == 0 else a


S3 = PG("S3", [(1, 0, 2), (1, 2, 0)])
D8 = PG("D8", [(1, 2, 3, 0), (3, 2, 1, 0)])
A4 = PG("A4", [(1, 2, 0, 3), (0, 2, 3, 1)])
assert (S3.N, D8.N, A4.N) == (6, 8, 12)


def pw(G, a, s):
    return a if s == 1 else G.i(a)


def evaluate(G, eq, asg):
    vs, eps, consts = eq
    x = consts[0]
    for k, v in enumerate(vs):
        x = G.m(G.m(x, pw(G, asg[v], eps[k])), consts[k + 1])
    return x


def backtrack(G, n, eqs):
    """All solutions in G^n by assigning vertices 0..n-1 in order; each equation is checked when
    its last vertex is assigned."""
    last = {}
    for q, (vs, _, _) in enumerate(eqs):
        last.setdefault(max(vs), []).append(q)
    sols, asg = [], [None] * n

    def go(v):
        if v == n:
            sols.append(tuple(asg))
            return
        for x in G.els:
            asg[v] = x
            if all(evaluate(G, eqs[q], asg) == G.e for q in last.get(v, [])):
                go(v + 1)
        asg[v] = None

    go(0)
    return sols


def det_consts(G, k, seed):
    els = G.els
    out, s = [], seed
    for _ in range(k):
        s = (1103515245 * s + 12345) % (2 ** 31)
        out.append(els[s % G.N])
    return out


# ---------------------------------------------------------------------------
# B1: Theorem 1
# ---------------------------------------------------------------------------


def b1_theorem1():
    shapes = [
        (3, [(0, 1, 2)]),
        (5, [(0, 1, 2), (0, 3, 4)]),
        (5, [(2, 0, 1), (2, 3, 4)]),
        (4, [(0, 1, 2, 3)]),
        (7, [(0, 1, 2), (2, 3, 4), (4, 5, 6)]),
        (6, [(3, 0, 1, 2), (3, 4, 5)]),
    ]
    inst = pairs = 0
    for G in (ZN(5), ZN(6), F2k(3), S3, D8, A4):
        for si, (n, sh) in enumerate(shapes):
            if G.N ** n > 300000:
                continue
            cs = det_consts(G, 20, 7 + si + G.N)
            eqs = []
            for qi, vs in enumerate(sh):
                t = len(vs)
                eps = tuple(1 if (qi + k + si) % 3 else -1 for k in range(t))
                eqs.append((vs, eps, tuple(cs[qi * 5 + k] for k in range(t + 1))))
            sols = backtrack(G, n, eqs)
            M = len(sols)
            e = len(sh)
            assert M == G.N ** (n - e)
            idx = {x: k for k, x in enumerate(G.els)}
            for u, v in combinations(range(n), 2):
                tab = [[0] * G.N for _ in range(G.N)]
                for s in sols:
                    tab[idx[s[u]]][idx[s[v]]] += 1
                assert all(c * G.N * G.N == M for row in tab for c in row)
                pairs += 1
            inst += 1
    return inst, pairs


# ---------------------------------------------------------------------------
# B2: Proposition 5
# ---------------------------------------------------------------------------


def count_classwise_distinct(sols, cls):
    good = 0
    for s in sols:
        seen = set()
        ok = True
        for v, x in enumerate(s):
            key = (cls[v], x)
            if key in seen:
                ok = False
                break
            seen.add(key)
        good += ok
    return good


P5 = []


def b2_prop5():
    checks = 0
    for G in (ZN(5), S3, ZN(6), D8):
        N = G.N
        for t in (3, 4):
            if t == 4 and N > 6:
                continue
            ones = [G.e] * t
            l1, l2 = G.els[1], G.els[2]
            for a, b in ((l1, l2), (l1, l1)):
                eqs = [(tuple(range(t)), (1,) * t, tuple(ones + [G.i(a)])),
                       (tuple(range(t, 2 * t)), (1,) * t, tuple(ones + [G.i(b)]))]
                c = count_classwise_distinct(backtrack(G, 2 * t, eqs), list(range(t)) * 2)
                if a == b:
                    assert c == N ** (t - 2) * ((N - 1) ** t + (-1) ** t * (N - 1))
                else:
                    assert c == N ** (t - 2) * ((N - 1) ** t - (-1) ** t)
                P5.append((G.name, t, "eq" if a == b else "neq", c))
                checks += 1
            eqs = [(tuple(range(t)), (1,) * t, tuple(ones + [G.i(l1)])),
                   ((0,) + tuple(range(t, 2 * t - 1)), (1,) * t, tuple(ones + [G.i(l2)]))]
            c = count_classwise_distinct(backtrack(G, 2 * t - 1, eqs), list(range(t)) + list(range(1, t)))
            assert c == N ** (t - 2) * ((N - 1) ** (t - 1) - (-1) ** (t - 1))
            P5.append((G.name, t, "star", c))
            checks += 1
    return checks


def valid_stats(G, n, eqs, cls, F):
    """By backtracking: number M of valid solutions (forbidden sets F, distinct values within a class),
    and the largest number of valid solutions with P_u = x, and with (P_u, P_v) = (x, y), u != v."""
    sols = backtrack(G, n, eqs)
    good = [s for s in sols
            if all(s[u] not in F[cls[u]] for u in range(n))
            and len({(cls[u], s[u]) for u in range(n)}) == n]
    one, two = {}, {}
    for s in good:
        for u in range(n):
            one[(u, s[u])] = one.get((u, s[u]), 0) + 1
            for v in range(n):
                if v != u:
                    two[(u, v, s[u], s[v])] = two.get((u, v, s[u], s[v]), 0) + 1
    return len(good), max(one.values(), default=0), max(two.values(), default=0)


# ---------------------------------------------------------------------------
# B3: Theorem 2 (closed-form inclusion-exclusion)
# ---------------------------------------------------------------------------


def ffall(n, k):
    r = 1
    for j in range(k):
        r *= n - j
    return r


def ie_edge(G, X, Y, Z, lam):
    """#{(x,y,z): x not in X, y not in Y, z not in Z, xyz = lam} by inclusion-exclusion."""
    N = G.N
    T = sum(1 for x in X for y in Y for z in Z if G.m(G.m(x, y), z) == lam)
    return N * N - N * (len(X) + len(Y) + len(Z)) + len(X) * len(Y) + len(X) * len(Z) + len(Y) * len(Z) - T


def b3_theorem2():
    out = {}
    for G in (ZN(578), Dih(289), ZN(601)):
        N = G.N
        els = G.els
        l1, l2 = els[5], els[11]
        for lb in (5, 0, 17):
            lamB = els[lb]
            # star: P0 P1 P2 = l1 (vertex 2 is the class-2 vertex of the first edge),
            #       P0 P3 P4 = l2.  Representatives: P0 = P2 = e, hence P1 = l1.
            tot = 0
            for P3 in els:
                P4 = G.m(G.i(P3), l2)
                if P3 == l1 or P4 == G.e:
                    continue
                tot += ie_edge(G, [G.e], [l1, P3], [G.e, P4], lamB)
            tot *= N * N
            main = Fraction(ffall(N, 2) * ffall(N, 3) * ffall(N, 3), N ** 3)  # class sizes 2, 3, 3; e = 3
            ratio = Fraction(tot) / main
            q = Fraction(34, N)
            x = Fraction(18, 5) * q * q
            assert q <= Fraction(1, 17) and ratio >= 1 - x + x * x / 2  # exp(-x) <= 1 - x + x^2/2
            out["%s_lam%d" % (G.name, lb)] = ratio
    G = ZN(307)
    N = 307
    eq = ie_edge(G, [0], [0], [9], 9) * N * N  # first edge rep (0, 0, 9), second edge constant 9
    neq = ie_edge(G, [0], [0], [9], 4) * N * N
    assert eq == N * ((N - 1) ** 3 - (N - 1))
    assert neq == N * ((N - 1) ** 3 + 1)
    ratio = Fraction(eq) / Fraction(ffall(N, 2) ** 3, N * N)
    x = Fraction(18, 5) * Fraction(18, N) ** 2
    assert ratio >= 1 - x + x * x / 2
    out["Z307_disjoint_eq"] = ratio
    return out


# ---------------------------------------------------------------------------
# B4: Theorem 3 (inclusion-exclusion over coinciding classes)
# ---------------------------------------------------------------------------


def edge_sols_middle(G, eps, consts, F, cls):
    """Solutions of c0 a^e0 c1 b^e1 c2 c^e2 c3 = 1, solving for the middle unknown b."""
    out = []
    for a in G.els:
        if a in F[cls[0]]:
            continue
        L = G.m(G.m(consts[0], pw(G, a, eps[0])), consts[1])
        for c in G.els:
            if c in F[cls[2]]:
                continue
            R = G.m(G.m(consts[2], pw(G, c, eps[2])), consts[3])
            # L b^e1 R = 1  =>  b^e1 = L^-1 R^-1
            b = pw(G, G.m(G.i(L), G.i(R)), eps[1])
            if b in F[cls[1]]:
                continue
            out.append((a, b, c))
    return out


def b4_theorem3():
    G = ZN(401)
    N = 401
    cases = [
        (((1, 1, 1), (0, 0, 0, 7)), ((1, -1, 1), (3, 0, 5, 0)), (0, 1, 2), (0, 1, 2),
         [set(range(40)), set(range(100, 103)), set()]),
        (((1, 1, -1), (0, 2, 0, 0)), ((1, 1, 1), (0, 0, 0, 1)), (0, 1, 2), (0, 2, 3),
         [set(range(0, 80, 2)), set(), set(range(50)), set(range(7))]),
        (((-1, 1, 1), (1, 0, 0, 0)), ((1, 1, 1), (0, 0, 0, 0)), (0, 1, 2), (1, 2, 0),
         [set(range(40)), set(range(60, 140, 3)), set(range(300, 320))]),
    ]
    res = []
    for e1, e2, cls1, cls2, F in cases:
        S1 = edge_sols_middle(G, e1[0], e1[1], F, cls1)
        S2 = edge_sols_middle(G, e2[0], e2[1], F, cls2)
        M1, M2 = len(S1), len(S2)
        common = sorted(set(cls1) & set(cls2))
        p1 = {c: cls1.index(c) for c in common}
        p2 = {c: cls2.index(c) for c in common}
        A = {}
        for r in range(len(common) + 1):
            for I in combinations(common, r):
                k1, k2 = {}, {}
                for s in S1:
                    key = tuple(s[p1[c]] for c in I)
                    k1[key] = k1.get(key, 0) + 1
                for s in S2:
                    key = tuple(s[p2[c]] for c in I)
                    k2[key] = k2.get(key, 0) + 1
                A[I] = sum(v * k2.get(key, 0) for key, v in k1.items())
        disjoint = sum((-1) ** len(I) * v for I, v in A.items())
        ZF = Fraction(disjoint, M1 * M2)
        # gamma = E (Y-1)_+ with Y = |B1 cap B2|: sum_{|I|=2} A_I - (|common| choose ... ) handled
        # generally: E (Y-1)_+ = E[Y] - 1 + Pr[Y = 0]
        EY = Fraction(sum(v for I, v in A.items() if len(I) == 1), M1 * M2)
        gamma = EY - 1 + ZF
        # b_2^# = E_{S2} prod_{z in S2} (1 - u_1(z)); u_1 vanishes off the common classes
        u1 = {}
        for s in S1:
            for c in common:
                u1[(c, s[p1[c]])] = u1.get((c, s[p1[c]]), 0) + 1
        num = 0
        for s in S2:
            pr = 1
            for c in common:
                pr *= M1 - u1.get((c, s[p2[c]]), 0)
            num += pr * M1 ** (3 - len(common))
        bs = Fraction(num, M2 * M1 ** 3)
        kt = Fraction(9 * N, M1) + Fraction(9 * N, M2)  # sum n_j^2 / (alpha_j N), alpha_j = M_j / N^2
        # hypotheses of Theorem 3: kappa~ <= 1/16 and sigma_1 * uhat_2 = 3 * max_z u_2(z) <= 1/16
        u2 = {}
        for s2 in S2:
            for k in range(3):
                u2[(cls2[k], s2[k])] = u2.get((cls2[k], s2[k]), 0) + 1
        assert kt <= Fraction(1, 16) and 3 * max(u2.values()) * 16 <= M2
        # conclusion: Z_F >= b_2^# exp(y), y = 13/15 gamma - 3.13 kappa~^2; upper bounds for exp(y):
        y = Fraction(13, 15) * gamma - Fraction(313, 100) * kt * kt
        assert -1 <= y <= 1
        expu = 1 + y + y * y / 2 if y <= 0 else 1 + y + y * y
        assert ZF >= bs * expu
        res.append((ZF, bs, gamma, kt))
    return res


# ---------------------------------------------------------------------------
# B5: Proposition 6 ; B6: Corollary 7
# ---------------------------------------------------------------------------


def b5_prop6():
    out = []
    for N in (8, 16):
        for lam in (0, 1, N - 1):
            tri = [frozenset(c) for c in combinations(range(N), 3) if c[0] ^ c[1] ^ c[2] == lam]
            assert len(tri) * 6 == (N - 1) * (N - 2)
            pairs = sum(1 for a in tri for b in tri if not (a & b))
            out.append(pairs * 36)
    return out


def b6_cor7(G):
    N = G.N
    els = G.els
    total = N * ffall(N, 2) ** 2
    tv = Fraction(0)
    for z1 in els:
        for z2 in els:
            c = 0
            for P0 in els:
                iP0 = G.i(P0)
                for Q1 in els:
                    R1 = G.m(G.i(Q1), G.m(iP0, z1))
                    for Q2 in els:
                        if Q2 == Q1:
                            continue
                        R2 = G.m(G.i(Q2), G.m(iP0, z2))
                        if R2 != R1:
                            c += 1
            d = Fraction(1, N * N) - Fraction(c, total)
            if d > 0:
                tv += d
    return tv


def fmt(x):
    s = "-" if x < 0 else ""
    x = abs(x)
    ip = x.numerator // x.denominator
    fp = (x - ip) * 10 ** 8
    return "%s%d.%08d" % (s, ip, fp.numerator // fp.denominator)


def main():
    inst, pairs = b1_theorem1()
    p5 = b2_prop5()
    t2 = b3_theorem2()
    t3 = b4_theorem3()
    p6 = b5_prop6()
    tvs = {G.name: b6_cor7(G) for G in (ZN(8), D8, F2k(3), ZN(9))}
    for k in sorted(t2):
        print("  T2 %-18s count / main term = %s" % (k, fmt(t2[k])))
    for ZF, bs, gam, kt in t3:
        print("  T3 Z_F = %s  b_2^# = %s  gamma_F = %s  kappa~_F = %s" % (fmt(ZF), fmt(bs), fmt(gam), fmt(kt)))
    for k, v in tvs.items():
        print("  C7 %-5s exact TV = %s" % (k, v))
    print("VERIFY_INDEPENDENT_OK: hypertrees=%d pairs=%d prop5=%d thm2=%d thm3=%d prop6=%s cor7=%d"
          % (inst, pairs, p5, len(t2), len(t3), ",".join(map(str, p6)), len(tvs)))
    return t2, t3, p6, tvs


if __name__ == "__main__":
    main()
