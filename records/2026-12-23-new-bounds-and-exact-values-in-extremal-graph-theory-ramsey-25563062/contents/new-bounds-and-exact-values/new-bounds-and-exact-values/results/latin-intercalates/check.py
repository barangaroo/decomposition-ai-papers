#!/usr/bin/env python3
"""Standalone checker for the intercalate certificates in this directory.

Python 3 standard library only. Usage (from this directory):

    python3 check.py            # check every certificate in certs/ and not_new/
    python3 check.py FILE...    # check only the given files

Certificate format: first line "n claimed_count", then n lines of n integers
(symbols 0..n-1). A file whose name starts with "DLS_" must also be a
diagonal Latin square (both the main diagonal and the anti-diagonal are
transversals).

For every square the checker
  1. verifies the Latin property (every row and column is a permutation of 0..n-1),
  2. verifies the diagonal property when the file is a DLS certificate,
  3. counts intercalates (2x2 Latin subsquares) by two independent O(n^3)
     methods -- row pairs and symbol pairs -- and, for n <= 30, also by
     plain O(n^4) enumeration,
  4. requires all counts to agree with each other and with the claimed count.

It then rebuilds, from scratch, the constructions in R. Bean's thesis
(arXiv:2606.12996, Chapter 5) and the Heinrich-Wallis direct-product bound,
and prints, for every order with a claim, the best value any of those prior
constructions gives, so the NEW / NOT-NEW classification can be re-derived.
"""
import sys as _sys_guard
if not __debug__:
    _sys_guard.exit("This checker relies on assert statements; run it without python -O.")
import os
import sys
from itertools import permutations

HERE = os.path.dirname(os.path.abspath(__file__))


# ---------------------------------------------------------------- parsing
def load(path):
    tok = open(path).read().split()
    n, claimed = int(tok[0]), int(tok[1])
    vals = [int(t) for t in tok[2:]]
    if len(vals) != n * n:
        raise ValueError(f"{path}: expected {n*n} entries, found {len(vals)}")
    return n, claimed, [vals[i * n:(i + 1) * n] for i in range(n)]


# ---------------------------------------------------------------- properties
def is_latin(L):
    n = len(L)
    full = list(range(n))
    if any(len(r) != n for r in L):
        return False
    if any(sorted(r) != full for r in L):
        return False
    return all(sorted(L[i][j] for i in range(n)) == full for j in range(n))


def is_diagonal(L):
    n = len(L)
    full = list(range(n))
    return (sorted(L[i][i] for i in range(n)) == full and
            sorted(L[i][n - 1 - i] for i in range(n)) == full)


# ---------------------------------------------------------------- counting
def count_rowpairs(L):
    """For rows r<s let p(c) = column of s holding L[r][c]; an intercalate on
    rows r,s is exactly a 2-cycle {c, p(c)} of p."""
    n = len(L)
    pos = [[0] * n for _ in range(n)]          # pos[row][symbol] = column
    for r in range(n):
        for c, v in enumerate(L[r]):
            pos[r][v] = c
    total = 0
    for r in range(n):
        Lr = L[r]
        for s in range(r + 1, n):
            ps = pos[s]
            p = [ps[v] for v in Lr]
            total += sum(1 for c in range(n) if p[c] > c and p[p[c]] == c)
    return total


def count_symbolpairs(L):
    """For symbols a<b let q(r) = row whose b sits in the column of a in row r;
    an intercalate on symbols a,b is exactly a 2-cycle {r, q(r)} of q."""
    n = len(L)
    pos = [[0] * n for _ in range(n)]          # pos[row][symbol] = column
    rowof = [[0] * n for _ in range(n)]        # rowof[col][symbol] = row
    for r in range(n):
        for c, v in enumerate(L[r]):
            pos[r][v] = c
            rowof[c][v] = r
    total = 0
    for a in range(n):
        for b in range(a + 1, n):
            q = [rowof[pos[r][a]][b] for r in range(n)]
            total += sum(1 for r in range(n) if q[r] > r and q[q[r]] == r)
    return total


def count_brute(L):
    n = len(L)
    t = 0
    for r1 in range(n):
        for r2 in range(r1 + 1, n):
            A, B = L[r1], L[r2]
            for c1 in range(n):
                for c2 in range(c1 + 1, n):
                    if A[c1] == B[c2] and A[c2] == B[c1]:
                        t += 1
    return t


def count(L, brute_limit=30):
    a = count_rowpairs(L)
    b = count_symbolpairs(L)
    if a != b:
        raise AssertionError(f"counting methods disagree: {a} vs {b}")
    if len(L) <= brute_limit:
        c = count_brute(L)
        if c != a:
            raise AssertionError(f"brute force disagrees: {c} vs {a}")
    return a


def check_file(path):
    n, claimed, L = load(path)
    name = os.path.basename(path)
    want_diag = name.startswith("DLS_")
    lat = is_latin(L)
    dg = is_diagonal(L) if lat else False
    cnt = count(L) if lat else -1
    ok = lat and (dg or not want_diag) and cnt == claimed
    kind = "diagonal Latin" if want_diag else "Latin"
    print(f"{'OK  ' if ok else 'FAIL'} {os.path.relpath(path, HERE):28s} n={n:2d} "
          f"{kind:14s} latin={lat} diagonal={dg} intercalates={cnt} claimed={claimed}")
    return ok


# ---------------------------------------------------------------- prior constructions
def bean_4m(m):
    """Bean's L' of order 4m (m odd), thesis Section 5.2: 12 m^3 intercalates."""
    A = lambda i, j: (i - j) % m
    AT = lambda i, j: (j - i) % m
    B = lambda i, j: (i + j) % m
    layout = [[(A, 0), (AT, 1), (AT, 2), (B, 3)],
              [(A, 1), (AT, 0), (B, 3), (AT, 2)],
              [(A, 2), (B, 3), (AT, 0), (AT, 1)],
              [(B, 3), (A, 2), (A, 1), (A, 0)]]
    n = 4 * m
    return [[layout[r // m][c // m][0](r % m, c % m) + m * layout[r // m][c // m][1]
             for c in range(n)] for r in range(n)]


def bean_transversal(m):
    """The transversal T of L' given in thesis Section 5.4."""
    T = [(i, j) for i in range(m) for j in range(m) if (i + j) % m == 0]
    T += [(i, j) for i in range(m, 2 * m) for j in range(2 * m, 3 * m) if i % m == j % m]
    T += [(i, j) for i in range(2 * m, 3 * m) for j in range(3 * m, 4 * m) if (i + j) % m == 0]
    T += [(i, j) for i in range(3 * m, 4 * m) for j in range(m, 2 * m) if (i + j) % m == 0]
    return T


def prolong(L, cells):
    n = len(L)
    syms = {L[i][j] for i, j in cells}
    assert len(cells) == n and len({i for i, _ in cells}) == n \
        and len({j for _, j in cells}) == n and len(syms) == n, "not a transversal"
    P = [r[:] + [None] for r in L] + [[None] * (n + 1)]
    for i, j in cells:
        s = L[i][j]
        P[i][j], P[i][n], P[n][j] = n, s, s
    P[n][n] = n
    return P


def direct_product(D, L):
    k, l = len(D), len(L)
    return [[D[a][b] * l + L[i][j] for b in range(k) for j in range(l)]
            for a in range(k) for i in range(l)]


def z2_power(e):
    k = 2 ** e
    return [[i ^ j for j in range(k)] for i in range(k)]


def transversal_of(D):
    k = len(D)
    for p in permutations(range(k)):
        if len({D[i][p[i]] for i in range(k)}) == k:
            return [(i, p[i]) for i in range(k)]
    return None


def bean_squares(nmax=60):
    """All squares of order <= nmax given by thesis Ch.5: L' (4m), Z_2^(a-2) x L'
    (2^a m), and the prolongations of Thm 5.4.5 (4m+1 and 2^a m+1, a=2 or a>=4)."""
    out = {}
    for m in range(3, nmax, 2):
        Lp = bean_4m(m)
        T = bean_transversal(m)
        for a in range(2, 8):
            n = 2 ** a * m
            if n > nmax:
                break
            D = z2_power(a - 2)
            E = direct_product(D, Lp) if a > 2 else Lp
            out[(n, f"Bean L' x Z2^{a-2} (m={m})")] = E
            if n + 1 <= nmax and a != 3:
                Dt = transversal_of(D)
                l = 4 * m
                cells = [(x * l + i, y * l + j) for (x, y) in Dt for (i, j) in T]
                out[(n + 1, f"Bean prolongation of L' x Z2^{a-2} (m={m})")] = prolong(E, cells)
    return out


def hw_product(R, nmax=60):
    """Close a table of lower bounds under I(kl) >= l^2 I(k) + k^2 I(l) + 4 I(k) I(l)."""
    R = dict(R)
    src = {n: "table" for n in R}
    changed = True
    while changed:
        changed = False
        for k in range(2, nmax + 1):
            for l in range(k, nmax // k + 1):
                if k in R and l in R and k * l <= nmax:
                    v = l * l * R[k] + k * k * R[l] + 4 * R[k] * R[l]
                    if v > R.get(k * l, -1):
                        R[k * l] = v
                        src[k * l] = f"HW product {k}x{l}"
                        changed = True
    return R, src


# Prior lower bounds for A092237 (ordinary Latin squares).
# VATUTIN_LS: headers of E. I. Vatutin's pending proving list a092237_3.txt (orders 1..60),
#   the most complete prior table; every witness square in it was recounted (see README).
# PUBLISHED_LS: what was on oeis.org (sequence comments, a092237_2.txt, and A307164,
#   since a diagonal Latin square is a Latin square) on 22 Dec 2026, orders 10..28.
VATUTIN_LS = {1: 0, 2: 1, 3: 0, 4: 12, 5: 4, 6: 27, 7: 42, 8: 112, 9: 72, 10: 125, 11: 172,
              12: 324, 13: 264, 14: 391, 15: 630, 16: 960, 17: 736, 18: 765, 19: 1032,
              20: 1500, 21: 1244, 22: 1497, 23: 2002, 24: 2736, 25: 2342, 26: 2281,
              27: 2376, 28: 4116, 29: 4192, 30: 5265, 31: 6510, 32: 7936, 33: 6976,
              34: 6177, 35: 5272, 36: 6444, 37: 7422, 38: 8788, 39: 10259, 40: 12400,
              41: 11228, 42: 10393, 43: 11112, 44: 12892, 45: 14648, 46: 16567,
              47: 14970, 48: 22464, 49: 20662, 50: 19074, 51: 18192, 52: 18924,
              53: 17724, 54: 19737, 55: 7841, 56: 33712, 57: 16077, 58: 34377,
              59: 2359, 60: 43020}
PUBLISHED_LS = {10: 125, 11: 172, 12: 324, 13: 216, 14: 391, 15: 630, 16: 960, 17: 736,
                18: 729, 19: 472, 20: 1500, 21: 1026, 22: 1497, 23: 985, 24: 2736,
                25: 1888, 26: 2197, 27: 1372, 28: 2940}
# Published A307164 proving list a307164_5.txt (diagonal Latin squares), orders 18..28.
PUBLISHED_DLS = {18: 547, 19: 457, 20: 1500, 21: 785, 22: 887, 23: 899, 24: 2160,
                 25: 1888, 26: 1525, 27: 1372, 28: 2892}
# Claims made during the search that did NOT survive refereeing (no certificate shipped).
WITHDRAWN_LS = {21: 1248, 37: 7493, 44: 13014, 49: 20671, 50: 19094, 52: 20846, 53: 23518}
WITHDRAWN_DLS = {21: 1248}


def diagonalize(L, seed=1, tries=200):
    """Look for a row/column permutation of L that is a diagonal Latin square
    (two transversals placed on the two diagonals). Returns the square or None."""
    import random
    rng = random.Random(seed)
    n = len(L)
    sys.setrecursionlimit(10000)
    for _ in range(tries):
        s1, uc, us = [-1] * n, [0] * n, [0] * n
        budget = [20000]

        def dfs1(i):
            if i == n:
                return True
            budget[0] -= 1
            if budget[0] < 0:
                return False
            cols = list(range(n))
            rng.shuffle(cols)
            for c in cols:
                if not uc[c] and not us[L[i][c]]:
                    uc[c] = us[L[i][c]] = 1
                    s1[i] = c
                    if dfs1(i + 1):
                        return True
                    uc[c] = us[L[i][c]] = 0
            return False
        if not dfs1(0):
            continue
        s2, us2, centre = [-1] * n, [0] * n, [False]
        budget = [200000]

        def dfs2():
            budget[0] -= 1
            if budget[0] < 0:
                return False
            i = next((k for k in range(n) if s2[k] < 0), -1)
            if i < 0:
                return True
            js = list(range(n))
            rng.shuffle(js)
            for j in js:
                if s2[j] >= 0:
                    continue
                if j == i:
                    s = L[i][s1[i]]
                    if n % 2 == 0 or centre[0] or us2[s]:
                        continue
                    us2[s], s2[i], centre[0] = 1, s1[i], True
                    if dfs2():
                        return True
                    us2[s], s2[i], centre[0] = 0, -1, False
                    continue
                a, b = L[i][s1[j]], L[j][s1[i]]
                if a == b or us2[a] or us2[b]:
                    continue
                us2[a] = us2[b] = 1
                s2[i], s2[j] = s1[j], s1[i]
                if dfs2():
                    return True
                us2[a] = us2[b] = 0
                s2[i] = s2[j] = -1
            return False
        if not dfs2():
            continue
        rp, cp, done, k = [-1] * n, [-1] * n, [False] * n, 0
        for i in range(n):
            if done[i]:
                continue
            j = s1.index(s2[i])
            if j == i:
                rp[i] = cp[s1[i]] = n // 2
                done[i] = True
                continue
            rp[i], rp[j] = k, n - 1 - k
            cp[s1[i]], cp[s1[j]] = k, n - 1 - k
            done[i] = done[j] = True
            k += 1
        D = [[0] * n for _ in range(n)]
        for i in range(n):
            for c in range(n):
                D[rp[i]][cp[c]] = L[i][c]
        if is_latin(D) and is_diagonal(D):
            return D
    return None


def prior_table(certs):
    print("\n== Prior constructions rebuilt from scratch (Bean thesis Ch.5) ==")
    bean, bean_diag = {}, {}
    for (n, label), L in sorted(bean_squares().items()):
        assert is_latin(L)
        c = count(L, brute_limit=0)
        dg = ""
        if 18 <= n <= 28:
            D = diagonalize(L)
            if D is not None:
                assert count(D, brute_limit=0) == c
                bean_diag[n] = max(bean_diag.get(n, 0), c)
                dg = "  (a row/column permutation of it is a diagonal Latin square)"
        print(f"   n={n:2d} {label:45s} intercalates={c:6d}{dg}")
        if c > bean.get(n, (-1,))[0]:
            bean[n] = (c, label)
    base = dict(VATUTIN_LS)
    for n, v in PUBLISHED_LS.items():
        base[n] = max(base[n], v)
    for n, (c, _) in bean.items():
        base[n] = max(base.get(n, 0), c)
    closed, src = hw_product(base)

    def best_prior_ls(n):
        cands = [(VATUTIN_LS.get(n, 0), "Vatutin a092237_3 (pending)"),
                 (PUBLISHED_LS.get(n, 0), "OEIS (published)"),
                 (bean.get(n, (0,))[0], "Bean thesis Ch.5")]
        if src.get(n, "table") != "table":
            cands.append((closed[n], src[n]))
        return max(cands)

    print("\n== A092237: certificates vs best prior lower bound ==")
    print("   n    ours   published  Vatutin-draft  Bean  HW-product-closure  -> best prior  verdict")
    rows = [(n, v, "cert") for (n, k), v in certs.items() if k == "LS"]
    rows += [(n, v, "withdrawn") for n, v in WITHDRAWN_LS.items()]
    for n, ours, tag in sorted(rows):
        bp, how = best_prior_ls(n)
        verdict = "NEW-STRONG" if ours > bp else ("tie" if ours == bp else "BEATEN by prior")
        print(f"   {n:2d} {ours:7d} {PUBLISHED_LS.get(n, '-')!s:>9s} {VATUTIN_LS.get(n)!s:>13s} "
              f"{bean.get(n, ('-',))[0]!s:>6s} {closed[n]:>11d}  -> {bp:6d} [{how}]  {verdict}"
              f"{'   (withdrawn claim, no certificate)' if tag == 'withdrawn' else ''}")

    print("\n== A307164: diagonal certificates vs best prior lower bound ==")
    print("   n    ours  published-A307164  Bean-diagonalized  best LS known before  verdict")
    rows = [(n, v, "cert") for (n, k), v in certs.items() if k == "DLS"]
    rows += [(n, v, "withdrawn") for n, v in WITHDRAWN_DLS.items()]
    for n, ours, tag in sorted(rows):
        bls = best_prior_ls(n)[0]
        if ours < max(PUBLISHED_DLS[n], bean_diag.get(n, 0)):
            verdict = "BEATEN by prior"
        elif ours > bls:
            verdict = "NEW-STRONG (beats every known Latin square of this order)"
        elif ours > PUBLISHED_DLS[n]:
            verdict = "NEW-WEAK (beats A307164; count equals a known non-diagonal square)"
        else:
            verdict = "NOT-NEW (ties A307164)"
        print(f"   {n:2d} {ours:7d} {PUBLISHED_DLS[n]:>14d} {bean_diag.get(n, '-')!s:>18s} "
              f"{bls:>16d}      {verdict}"
              f"{'   (withdrawn claim, no certificate)' if tag == 'withdrawn' else ''}")


def main():
    files = sys.argv[1:]
    if not files:
        for sub in ("certs", "not_new"):
            d = os.path.join(HERE, sub)
            if os.path.isdir(d):
                files += [os.path.join(d, f) for f in sorted(os.listdir(d)) if f.endswith(".txt")]
    all_ok = True
    certs = {}
    for f in files:
        ok = check_file(f)
        all_ok &= ok
        name = os.path.basename(f)
        if ok and os.path.basename(os.path.dirname(os.path.abspath(f))) in ("certs", "not_new"):
            n, claimed, _ = load(f)
            certs[(n, "DLS" if name.startswith("DLS_") else "LS")] = claimed
    if certs:
        prior_table(certs)
    print("\nALL CERTIFICATES VALID" if all_ok else "\nSOME CERTIFICATE FAILED")
    sys.exit(0 if all_ok else 1)


if __name__ == "__main__":
    main()
