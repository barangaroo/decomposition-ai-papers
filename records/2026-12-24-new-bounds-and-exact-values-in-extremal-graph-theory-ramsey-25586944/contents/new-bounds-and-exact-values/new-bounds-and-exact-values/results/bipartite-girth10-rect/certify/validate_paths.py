#!/usr/bin/env python3
"""Validation of the tree degree bounds of encode.py (--rcr, --crc, --p4, --star31,
--star13, --p5r, --p5c, --chairr, --chairc, --star14, --star41).

1. triple_rule exactness: for random small vectors A, B, C (+ two guard literals), every
   assignment of the primary variables is extendable to a model iff
   (guard false) or |A| + |B| + |C| >= k.
1b. sum_rule exactness (used by --p4/--star31/--star13), with lower bounds on the
   degrees enforced: same check with four vectors.
2. Model counts: with no symmetry breaking and no edge bound, the number of models of the
   CNF with one tree option (projected on x) equals a brute-force count of girth >= 10
   m x n matrices in which every tree of that shape has degree sum >= k.
3. Small cells: with ALL bounds (rowmin, colmin, edgesum, rowpair, colpair, rcr, crc)
   derived from exhaustively computed ex values, the CNF is SAT at ex and UNSAT at ex+1.
4. Table cells given as  m,n,ex,rowmin,colmin,edgesum,rowpair,colpair,rcr,crc,p4,star31,star13
   [,p5r,p5c,chairr,chairc,star14,star41]  (bounds
   computed with E = ex): SAT at E = ex, and the model has girth >= 10.
Usage: python3 validate_paths.py
          [m,n,ex,rmin,cmin,es,rp,cp,rcr,crc,p4,s31,s13[,p5r,p5c,chairr,chairc,star14,star41] ...]
"""
import itertools
import os
import random
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import encode  # noqa: E402
import validate  # noqa: E402
from pysat.solvers import Cadical153  # noqa: E402


def path_ok(M, k, kind, rmin=0, cmin=0):
    m, n = len(M), len(M[0])
    rd = [sum(r) for r in M]
    cd = [sum(M[a][j] for a in range(m)) for j in range(n)]
    if min(rd) < rmin or min(cd) < cmin:
        return False
    if kind == "p4":
        for a, b in itertools.permutations(range(m), 2):
            for j, l in itertools.permutations(range(n), 2):
                if M[a][j] and M[b][j] and M[b][l] and rd[a] + cd[j] + rd[b] + cd[l] < k:
                    return False
        return True
    if kind == "star31":
        for j in range(n):
            for t in itertools.combinations(range(m), 3):
                if all(M[a][j] for a in t) and cd[j] + sum(rd[a] for a in t) < k:
                    return False
        return True
    if kind == "star13":
        for a in range(m):
            for t in itertools.combinations(range(n), 3):
                if all(M[a][j] for j in t) and rd[a] + sum(cd[j] for j in t) < k:
                    return False
        return True
    if kind in ("p5c", "chairc", "star41"):  # transpose
        Mt = [[M[a][j] for a in range(m)] for j in range(n)]
        return path_ok(Mt, k, {"p5c": "p5r", "chairc": "chairr", "star41": "star14"}[kind],
                       cmin, rmin)
    if kind == "p5r":  # a-j-b-l-c
        for b in range(m):
            for j, l in itertools.combinations(range(n), 2):
                if not (M[b][j] and M[b][l]):
                    continue
                for a in range(m):
                    for c in range(m):
                        if len({a, b, c}) == 3 and M[a][j] and M[c][l] and \
                                rd[a] + cd[j] + rd[b] + cd[l] + rd[c] < k:
                            return False
        return True
    if kind == "chairr":  # b with columns j, l, t; row a != b on j
        for b in range(m):
            for j in range(n):
                for l, t in itertools.combinations([c for c in range(n) if c != j], 2):
                    if not (M[b][j] and M[b][l] and M[b][t]):
                        continue
                    for a in range(m):
                        if a != b and M[a][j] and rd[b] + cd[j] + cd[l] + cd[t] + rd[a] < k:
                            return False
        return True
    if kind == "star14":
        for a in range(m):
            for q in itertools.combinations(range(n), 4):
                if all(M[a][j] for j in q) and rd[a] + sum(cd[j] for j in q) < k:
                    return False
        return True
    if kind == "rcr":
        for a, b in itertools.combinations(range(m), 2):
            for j in range(n):
                if M[a][j] and M[b][j] and rd[a] + rd[b] + cd[j] < k:
                    return False
    else:
        for j, l in itertools.combinations(range(n), 2):
            for a in range(m):
                if M[a][j] and M[a][l] and cd[j] + cd[l] + rd[a] < k:
                    return False
    return True


def main():
    ok = True
    print("== 1. triple_rule exactness ==")
    rnd = random.Random(7)
    bad = tests = 0
    for trial in range(60):
        la, lb, lc = rnd.randint(1, 4), rnd.randint(1, 4), rnd.randint(1, 4)
        k = rnd.randint(1, la + lb + lc + 2)
        T = rnd.randint(k, k + 2)
        enc = encode.Enc()
        A = [enc.new() for _ in range(la)]
        B = [enc.new() for _ in range(lb)]
        C = [enc.new() for _ in range(lc)]
        g = [enc.new(), enc.new()]
        ga = encode.unary_counter(enc, A, min(T, la))
        gb = encode.unary_counter(enc, B, min(T, lb))
        gc = encode.unary_counter(enc, C, min(T, lc))
        encode.triple_rule(enc, ga, gb, gc, k, guard=tuple(g))
        prim = A + B + C + g
        with Cadical153(bootstrap_with=enc.clauses) as s:
            for bits in itertools.product((0, 1), repeat=len(prim)):
                val = dict(zip(prim, bits))
                want = not (val[g[0]] and val[g[1]]) or \
                    sum(val[v] for v in A + B + C) >= k
                got = s.solve(assumptions=[v if b else -v for v, b in val.items()])
                bad += got != want
                tests += 1
    print("  %d assignments in 60 random instances, mismatches=%d %s"
          % (tests, bad, "OK" if bad == 0 else "FAIL"))
    ok &= bad == 0

    print("== 1b. sum_rule exactness (4 vectors, with lower bounds) ==")
    from pysat.card import CardEnc
    bad = tests = 0
    for trial in range(40):
        lens = [rnd.randint(1, 3) for _ in range(4)]
        lows = [rnd.randint(0, L) for L in lens]
        k = rnd.randint(1, sum(lens) + 2)
        T = rnd.randint(k, k + 2)
        enc = encode.Enc()
        vecs = [[enc.new() for _ in range(L)] for L in lens]
        g = [enc.new(), enc.new(), enc.new()]
        gs = [encode.unary_counter(enc, v, min(T, len(v))) for v in vecs]
        for v, lo in zip(vecs, lows):
            if lo > 0:
                cnf = CardEnc.atleast(lits=v, bound=lo, top_id=enc.nv)
                enc.nv = max(enc.nv, cnf.nv)
                enc.clauses.extend(cnf.clauses)
        encode.sum_rule(enc, gs, lows, k, guard=tuple(g))
        prim = [u for v in vecs for u in v] + g
        with Cadical153(bootstrap_with=enc.clauses) as s:
            for bits in itertools.product((0, 1), repeat=len(prim)):
                val = dict(zip(prim, bits))
                degs = [sum(val[u] for u in v) for v in vecs]
                want = all(d >= lo for d, lo in zip(degs, lows)) and \
                    (not all(val[u] for u in g) or sum(degs) >= k)
                got = s.solve(assumptions=[v if b else -v for v, b in val.items()])
                bad += got != want
                tests += 1
    print("  %d assignments in 40 random instances, mismatches=%d %s"
          % (tests, bad, "OK" if bad == 0 else "FAIL"))
    ok &= bad == 0

    print("== 2. model counts with --rcr / --crc (no symmetry breaking, no edge bound) ==")
    for (m, n, kind, k) in ((3, 4, "rcr", 5), (3, 4, "crc", 5), (4, 4, "rcr", 6),
                            (4, 4, "crc", 5), (3, 5, "rcr", 6), (3, 5, "crc", 4),
                            (4, 4, "rcr", 4), (3, 4, "p4", 8), (4, 4, "p4", 9),
                            (4, 4, "p4", 7), (3, 4, "star31", 7), (4, 4, "star31", 8),
                            (3, 4, "star13", 7), (3, 5, "star13", 8), (4, 4, "p4+min", 7),
                            (4, 4, "star31+min", 6), (4, 4, "p5r", 11), (4, 4, "p5r", 10),
                            (4, 4, "p5c", 11), (3, 5, "p5r", 10), (5, 3, "p5r", 11),
                            (4, 4, "chairr", 11), (4, 4, "chairc", 10), (3, 5, "chairr", 11),
                            (5, 3, "chairc", 11), (3, 5, "star14", 10), (5, 3, "star41", 10),
                            (4, 4, "p5r+min", 9), (4, 4, "chairr+min", 9)):
        rmin = cmin = 0
        if kind.endswith("+min"):
            kind, rmin, cmin = kind[:-4], 1, 1
        kw = {kind: k}
        enc, x = encode.build(m, n, 0, sym="none", rowmin=rmin, colmin=cmin, **kw)
        xs = [x[a][j] for a in range(m) for j in range(n)]
        cnt_cnf = 0
        cnt_bf = 0
        with Cadical153(bootstrap_with=enc.clauses) as s:
            for bits in itertools.product((0, 1), repeat=m * n):
                M = [list(bits[a * n:(a + 1) * n]) for a in range(m)]
                edges = [(a, j) for a in range(m) for j in range(n) if M[a][j]]
                good = validate.girth_bip(m, n, edges) >= 10 and path_ok(M, k, kind, rmin, cmin)
                cnt_bf += good
                got = s.solve(assumptions=[v if b else -v for v, b in zip(xs, bits)])
                cnt_cnf += got
                if got != good:
                    bad += 1
        print("  (%d,%d) --%s=%d rowmin=%d colmin=%d: cnf=%d brute=%d %s"
              % (m, n, kind, k, rmin, cmin, cnt_cnf, cnt_bf, "OK" if cnt_cnf == cnt_bf else "FAIL"))
        ok &= cnt_cnf == cnt_bf

    print("== 3. small cells with all bounds from exhaustive values ==")
    small = {}

    def kv(a, b):
        if a <= 0 or b <= 0:
            return 0
        key = (min(a, b), max(a, b))
        if key not in small:
            small[key] = validate.exhaustive_ex(*key)
        return small[key]

    for (m, n) in ((5, 6), (6, 6), (5, 7), (6, 7)):
        ex = kv(m, n)
        for E, want in ((ex, True), (ex + 1, False)):
            b = dict(rowmin=E - kv(m - 1, n), colmin=E - kv(m, n - 1),
                     edgesum=E + 1 - kv(m - 1, n - 1), rowpair=E - kv(m - 2, n),
                     colpair=E - kv(m, n - 2), rcr=E + 2 - kv(m - 2, n - 1),
                     crc=E + 2 - kv(m - 1, n - 2), p4=E + 3 - kv(m - 2, n - 2),
                     star31=E + 3 - kv(m - 3, n - 1), star13=E + 3 - kv(m - 1, n - 3),
                     p5r=E + 4 - kv(m - 3, n - 2), p5c=E + 4 - kv(m - 2, n - 3),
                     chairr=E + 4 - kv(m - 2, n - 3), chairc=E + 4 - kv(m - 3, n - 2),
                     star14=E + 4 - kv(m - 1, n - 4), star41=E + 4 - kv(m - 4, n - 1))
            b = {k2: max(0, v) for k2, v in b.items()}
            e1, x1 = encode.build(m, n, E, **b)
            mod = validate.solve(e1, x1)
            good = (mod is not None) == want and (mod is None or
                                                   validate.girth_bip(m, n, mod) >= 10)
            print("  (%d,%d) ex=%d E=%d %s: %s %s"
                  % (m, n, ex, E, " ".join("%s=%d" % kvp for kvp in b.items()),
                     "SAT" if mod else "UNSAT", "OK" if good else "FAIL"))
            ok &= good

    print("== 4. table cells at E = ex with all bounds: SAT, girth >= 10 ==")
    for arg in sys.argv[1:]:
        v = list(map(int, arg.split(",")))
        v += [0] * (19 - len(v))
        m, n, E, rmin, cmin, es, rp, cp, rcr, crc, p4, s31, s13, a5, b5, c5, d5, e5, f5 = v
        e1, x1 = encode.build(m, n, E, rowmin=rmin, colmin=cmin, edgesum=es, rowpair=rp,
                              colpair=cp, rcr=rcr, crc=crc, p4=p4, star31=s31, star13=s13,
                              p5r=a5, p5c=b5, chairr=c5, chairc=d5, star14=e5, star41=f5)
        mod = validate.solve(e1, x1)
        g1 = validate.girth_bip(m, n, mod) if mod else None
        g2 = validate.nx_girth(m, n, mod) if mod else None
        good = mod is not None and len(mod) >= E and g1 >= 10 and g2 >= 10
        print("  (%d,%d) E=ex=%d bounds %s: %s girth_bfs=%s girth_nx=%s %s"
              % (m, n, E, arg, "SAT" if mod else "UNSAT", g1, g2, "OK" if good else "FAIL"))
        ok &= good
    print("ALL OK" if ok else "SOME FAILURES")


if __name__ == "__main__":
    main()
