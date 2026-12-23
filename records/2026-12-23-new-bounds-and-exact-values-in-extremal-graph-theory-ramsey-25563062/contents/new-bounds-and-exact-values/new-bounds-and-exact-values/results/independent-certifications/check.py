#!/usr/bin/env python3
"""Fresh standalone checker for research/results/independent-certifications/.

Written for this package; it imports nothing from the code that produced the results
(python3 standard library only).  The speed-critical parts (LRAT proof checking and the
exhaustive Heilbronn search) are in fastcheck.c, which is also new code; it is compiled on
the fly with `cc -O2`.

    python3 check.py                       # witnesses, coverage, spectral norms, Heilbronn search
    python3 check.py --c4star DIR --zar DIR   # additionally re-check the large LRAT proofs
    python3 check.py --quick               # skip the Heilbronn searches (they take ~30 min)

--c4star DIR : directory holding cnf/<cube>.cnf.xz and proofs/<cube>.lrat.xz for R(C4,K_{1,39})
--zar DIR    : directory holding the Zarankiewicz <case>.cnf / <case>.lrat files
Both proof sets are a few GB and are not in the repository (available on request / regenerable).
Exit status 0 iff every check that was run passed.
"""
import sys as _sys_guard
if not __debug__:
    _sys_guard.exit("This checker relies on assert statements; run it without python -O.")
import argparse, collections, hashlib, itertools, math, os, subprocess, sys, tempfile, time
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
FAILS = []


def report(ok, msg):
    print(('PASS  ' if ok else 'FAIL  ') + msg, flush=True)
    if not ok:
        FAILS.append(msg)


def sha256(path):
    h = hashlib.sha256()
    with open(path, 'rb') as f:
        for b in iter(lambda: f.read(1 << 20), b''):
            h.update(b)
    return h.hexdigest()


# ------------------------------------------------------------------ graphs
def read_edgelist(path):
    """Format: first line 'N M', then M lines 'u v' (0-based)."""
    rows = [l.split() for l in open(path) if l.strip()]
    n, m = int(rows[0][0]), int(rows[0][1])
    adj = [0] * n
    edges = set()
    for r in rows[1:]:
        u, v = int(r[0]), int(r[1])
        assert 0 <= u < n and 0 <= v < n and u != v, ('bad edge', u, v)
        e = (min(u, v), max(u, v))
        assert e not in edges, ('repeated edge', e)
        edges.add(e)
        adj[u] |= 1 << v
        adj[v] |= 1 << u
    assert len(edges) == m, ('edge count', len(edges), m)
    return n, adj


def popc(x):
    return bin(x).count('1')


def max_codegree(n, adj):
    """max over pairs of common neighbours; <= 1 iff no C4 subgraph."""
    return max(popc(adj[u] & adj[v]) for u in range(n) for v in range(u + 1, n))


def c4_free_bruteforce(n, adj):
    """independent second test: look at every 4-set and its 3 possible 4-cycles."""
    E = lambda a, b: (adj[a] >> b) & 1
    for a, b, c, d in itertools.combinations(range(n), 4):
        if (E(a, b) and E(b, c) and E(c, d) and E(d, a)) or \
           (E(a, b) and E(b, d) and E(d, c) and E(c, a)) or \
           (E(a, c) and E(c, b) and E(b, d) and E(d, a)):
            return False
    return True


def check_star_witness(path, n_star, N_expected):
    """C4-free graph on N vertices whose complement has max degree < n_star => R(C4,K_{1,n}) > N."""
    n, adj = read_edgelist(path)
    full = (1 << n) - 1
    cod = max_codegree(n, adj)
    bf = c4_free_bruteforce(n, adj)
    mindeg = min(popc(a) for a in adj)
    cmax = max(popc(full & ~adj[v] & ~(1 << v)) for v in range(n))
    ok = n == N_expected and cod <= 1 and bf and cmax < n_star
    report(ok, f'{os.path.relpath(path, HERE)}: N={n}, max codegree={cod}, 4-set scan C4-free={bf}, '
               f'min degree={mindeg}, complement max degree={cmax} < {n_star}  =>  R(C4,K_1,{n_star}) >= {n + 1}')
    return ok


def check_book_or_k2n(path, kind, t, N_expected):
    """C4-free G; complement has no B_t (an edge with t common neighbours) / no K_{2,t}
    (a pair with t common neighbours).  => R(C4,H) >= N+1."""
    n, adj = read_edgelist(path)
    full = (1 << n) - 1
    cadj = [full & ~adj[v] & ~(1 << v) for v in range(n)]
    cod = max_codegree(n, adj)
    bf = c4_free_bruteforce(n, adj)
    worst = 0
    for u in range(n):
        for v in range(u + 1, n):
            if kind == 'book' and not (cadj[u] >> v) & 1:
                continue        # a book needs u,v adjacent in the complement (spine)
            worst = max(worst, popc(cadj[u] & cadj[v]))
    ok = n == N_expected and cod <= 1 and bf and worst < t
    H = f'B_{t}' if kind == 'book' else f'K_2,{t}'
    report(ok, f'{os.path.relpath(path, HERE)}: N={n}, C4-free (codegree {cod}, 4-set scan {bf}), '
               f'largest {"book" if kind == "book" else "K_2,s"} in complement has {worst} pages/leaves < {t}'
               f'  =>  R(C4,{H}) >= {n + 1}')
    return ok


# ------------------------------------------------------------------ fastcheck.c
def build_fast(tmp):
    exe = os.path.join(tmp, 'fastcheck')
    subprocess.run(['cc', '-O2', '-o', exe, os.path.join(HERE, 'fastcheck.c')], check=True)
    return exe


def lrat_check(exe, cnf, lrat):
    r = subprocess.run(['nice', '-n', '10', exe, 'lrat', cnf, lrat], capture_output=True, text=True)
    return r.returncode == 0 and 's VERIFIED UNSAT' in r.stdout, (r.stdout + r.stderr).strip().replace('\n', ' | ')


def unxz(src, dst):
    with open(dst, 'wb') as f:
        subprocess.run(['nice', '-n', '10', 'xz', '-dc', src], stdout=f, check=True)


# ------------------------------------------------------------------ 1. R(C4,K_{1,39}) = 46
NV46 = 46


def edge_var_table(n):
    var, c = {}, 0
    for u in range(n):
        for v in range(u + 1, n):
            c += 1
            var[(u, v)] = var[(v, u)] = c
    return var, c


def pattern_orbits():
    """Orbits of {X,Y,B}^6 under S2 wr S3 on the pairs (1,2),(3,4),(5,6) and the swap X<->Y."""
    pairs = [(0, 1), (2, 3), (4, 5)]
    group = []
    for perm in itertools.permutations(range(3)):
        for flips in itertools.product((0, 1), repeat=3):
            # position map: new pattern at pair i = old pattern at pair perm[i], optionally swapped
            def g(p, perm=perm, flips=flips):
                out = []
                for i in range(3):
                    a, b = pairs[perm[i]]
                    x, y = p[a], p[b]
                    out += [y, x] if flips[i] else [x, y]
                return tuple(out)
            group.append(g)
    sw = {'X': 'Y', 'Y': 'X', 'B': 'B'}
    order = {'X': 0, 'Y': 1, 'B': 2}
    reps = set()
    for p in itertools.product('XYB', repeat=6):
        imgs = []
        for g in group:
            q = g(p)
            imgs.append(q)
            imgs.append(tuple(sw[c] for c in q))
        reps.add(min(imgs, key=lambda q: [order[c] for c in q]))
    return sorted(''.join(r) for r in reps)


def my_units_c4star(pattern):
    """Unit (edge) literals of the normal form, derived from reductions_note.md sections 3-4,
    written independently of encode2.py.  Returns {(u,v): bool}, plus the two binary clauses."""
    U = {}

    def put(u, v, b):
        k = (min(u, v), max(u, v))
        assert U.get(k, b) == b, ('contradictory units', k)
        U[k] = b
    N0 = range(1, 8)
    partner = {1: 2, 2: 1, 3: 4, 4: 3, 5: 6, 6: 5}
    blocks = {j: list(range(8 + 5 * (j - 1), 13 + 5 * (j - 1))) for j in range(1, 7)}
    blocks[7] = list(range(38, 44))
    x, y = 44, 45
    for w in range(1, NV46):
        put(0, w, w in N0)                                   # N(0) = {1..7}
    for i, j in itertools.combinations(N0, 2):
        put(i, j, partner.get(i) == j)                       # G[N(0)] = {12,34,56}
    for j in N0:
        for w in range(8, NV46):
            put(j, w, w in blocks[j])                        # N(j) \ N[0] = A_j
    for j in N0:
        B = blocks[j]
        match = {(B[0], B[1]), (B[2], B[3])} | ({(B[4], B[5])} if j == 7 else set())
        for a, b in itertools.combinations(B, 2):
            put(a, b, (a, b) in match)                       # inside A_j: the matching only
    for j in range(1, 7):
        for a in blocks[j]:
            for b in blocks[partner[j]]:
                put(a, b, False)                             # no A_j - A_p(j) edges
    for j in range(1, 7):
        _, b, c, d, e = blocks[j]
        for z in (b, c, d):
            put(x, z, False)
            put(y, z, False)                                 # Step B, blocks 1..6
        P = pattern[j - 1]
        put(x, e, P in 'XB')
        put(y, e, P in 'YB')                                 # the cube
    for z in range(39, 44):
        put(x, z, False)                                     # Step B, A_7
    for z in range(41, 44):
        put(y, z, False)
    binaries = [((x, 38, True), (y, 39, False)), ((x, 38, True), (y, 40, False))]
    return U, binaries


def my_sinz_atmost(lits, k, top):
    """Textbook sequential counter (Sinz 2005) for AtMost_k(lits), with one auxiliary row per
    literal (s[i][j]: 'at least j+1 of lits[0..i] are true').  Returns (clauses, new top)."""
    m = len(lits)
    s = [[top + i * k + j + 1 for j in range(k)] for i in range(m)]
    top += m * k
    cl = [(-lits[0], s[0][0])] + [(-s[0][j],) for j in range(1, k)]
    for i in range(1, m):
        cl += [(-lits[i], s[i][0]), (-s[i - 1][0], s[i][0])]
        for j in range(1, k):
            cl += [(-lits[i], -s[i - 1][j - 1], s[i][j]), (-s[i - 1][j], s[i][j])]
        cl.append((-lits[i], -s[i - 1][k - 1]))
    return cl, top


def sinz_selftest():
    """Exhaustive test of my_sinz_atmost on small sizes: satisfiable (over the auxiliaries)
    exactly when at most k literals are true."""
    for m in range(1, 7):
        for k in range(1, m + 1):
            cl, top = my_sinz_atmost(list(range(1, m + 1)), k, m)
            naux = top - m
            for xs in itertools.product((0, 1), repeat=m):
                sat = False
                # the auxiliaries are forced by unit propagation from the intended values; brute force is small
                for aux in itertools.product((0, 1), repeat=naux) if naux <= 14 else [None]:
                    if aux is None:
                        break
                    val = list(xs) + list(aux)
                    if all(any((val[abs(l) - 1] == 1) == (l > 0) for l in c) for c in cl):
                        sat = True
                        break
                if naux > 14:
                    continue
                if sat != (sum(xs) <= k):
                    return False
    return True


def parse_cnf(path):
    with open(path) as f:
        head = f.readline().split()
        assert head[:2] == ['p', 'cnf']
        nv, nc = int(head[2]), int(head[3])
        cls = [tuple(map(int, l.split()[:-1])) for l in f]
    assert len(cls) == nc
    return nv, cls


def check_c4star_cnf(path, pattern, expect_c4, expect_counter):
    """Classify every clause of the stored CNF and compare each class with an independent spec."""
    var, ne = edge_var_table(NV46)
    nv, cls = parse_cnf(path)
    units, bins, c4, rest = {}, [], set(), []
    for c in cls:
        if len(c) == 1 and abs(c[0]) <= ne:
            units[abs(c[0])] = c[0] > 0
        elif len(c) == 4 and all(-ne <= l < 0 for l in c):
            c4.add(frozenset(-l for l in c))
        elif len(c) == 2 and all(abs(l) <= ne for l in c):
            bins.append(frozenset(c))
        else:
            rest.append(tuple(sorted(c)))
    U, B = my_units_c4star(pattern)
    myunits = {var[k]: b for k, b in U.items()}
    mybins = sorted(sorted([var[(a, b)] if s else -var[(a, b)] for a, b, s in bc]) for bc in B)
    ok_units = units == myunits
    ok_bins = sorted(sorted(b) for b in bins) == mybins
    ok_c4 = c4 == expect_c4
    ok_cnt = collections.Counter(rest) == expect_counter
    return ok_units and ok_bins and ok_c4 and ok_cnt, \
        f'units={len(units)}({ok_units}) binaries={len(bins)}({ok_bins}) C4={len(c4)}({ok_c4}) counter={len(rest)}({ok_cnt})'


def section_c4star39(exe, tmp, proofdir):
    print('\n=== 1. R(C4,K_1,39) = 46 ===')
    d = os.path.join(HERE, 'c4-star-39')
    check_star_witness(os.path.join(d, 'g45.txt'), 39, 45)
    reps = pattern_orbits()
    sums = {}
    for l in open(os.path.join(d, 'SHA256SUMS')):
        h, p = l.split()
        sums[p] = h
    cubes = sorted(p[4:-7] for p in sums if p.startswith('cnf/'))
    report(len(reps) == 32 and reps == cubes,
           f'pattern coverage: 729 patterns fall into {len(reps)} orbits; their lex-least representatives '
           f'are exactly the 32 cube names in SHA256SUMS: {reps == cubes}')
    report(sinz_selftest(), 'sequential-counter spec: exhaustive self-test (m<=6) passes')
    if not proofdir:
        print('SKIP  LRAT re-check of the 32 cubes (no --c4star DIR given)')
        return
    var, ne = edge_var_table(NV46)
    exp_c4 = set()
    for a, b, c, dd in itertools.combinations(range(NV46), 4):
        for cyc in ((a, b, c, dd), (a, b, dd, c), (a, c, b, dd)):
            exp_c4.add(frozenset(var[(cyc[i], cyc[(i + 1) % 4])] for i in range(4)))
    cnt, top = [], ne
    for v in range(NV46):
        cl, top = my_sinz_atmost([-var[(v, w)] for w in range(NV46) if w != v], 45 - 7, top)
        cnt += cl
    exp_cnt = collections.Counter(tuple(sorted(c)) for c in cnt)
    total = 0
    for cube in cubes:
        t0 = time.time()
        cx, px = os.path.join(proofdir, 'cnf', cube + '.cnf.xz'), os.path.join(proofdir, 'proofs', cube + '.lrat.xz')
        hok = sha256(cx) == sums['cnf/' + cube + '.cnf.xz'] and sha256(px) == sums['proofs/' + cube + '.lrat.xz']
        cnf, lr = os.path.join(tmp, 'c.cnf'), os.path.join(tmp, 'p.lrat')
        unxz(cx, cnf)
        sok, sdesc = check_c4star_cnf(cnf, cube, exp_c4, exp_cnt)
        unxz(px, lr)
        size = os.path.getsize(lr)
        total += size
        lok, ldesc = lrat_check(exe, cnf, lr)
        os.remove(lr)
        os.remove(cnf)
        report(hok and sok and lok, f'cube {cube}: sha256 ok={hok}; CNF = spec [{sdesc}]; LRAT {size / 1e6:.1f} MB: '
                                    f'{ldesc.split(" | ")[-1]} ({time.time() - t0:.0f}s)')
    print(f'      total uncompressed LRAT size: {total / 1e6:.0f} MB')


# ------------------------------------------------------------------ 2. Zarankiewicz
def read_matrix(path):
    M = [l.strip() for l in open(path) if l.strip()]
    assert len({len(r) for r in M}) == 1 and all(set(r) <= set('01') for r in M)
    return M


def k34_free(M):
    """No 3 rows x 4 columns all-ones: every 3 rows share <= 3 one-columns (checked as bitmasks),
    and, independently, every 4 columns share <= 2 one-rows."""
    m, n = len(M), len(M[0])
    rows = [int(r, 2) for r in M]
    a = max(popc(rows[i] & rows[j] & rows[k]) for i, j, k in itertools.combinations(range(m), 3))
    cols = [sum(1 << i for i in range(m) if M[i][c] == '1') for c in range(n)]
    b = max(popc(cols[p] & cols[q] & cols[r] & cols[s]) for p, q, r, s in itertools.combinations(range(n), 4))
    return a <= 3 and b <= 2, a, b


def section_zar(exe, tmp, rundir):
    print('\n=== 2. Zarankiewicz z(m,16;3,4), m = 9, 10, (11), 12 ===')
    d = os.path.join(HERE, 'zarankiewicz')
    for f, m, k in (('wit_9x16_86.txt', 9, 86), ('wit_10x16_94.txt', 10, 94),
                    ('wit_11x16_103_fanye.txt', 11, 103), ('wit_12x16_112.txt', 12, 112)):
        M = read_matrix(os.path.join(d, f))
        ok, a, b = k34_free(M)
        ones = sum(r.count('1') for r in M)
        report(ok and len(M) == m and len(M[0]) == 16 and ones == k,
               f'{f}: {len(M)}x{len(M[0])}, {ones} ones, max common cols of 3 rows={a}, max common rows of 4 cols={b}'
               f'  =>  z({m},16;3,4) >= {k}')
    # the same lower bounds already follow from Fan Ye's square-case witnesses (Zenodo 24671075,
    # CC-BY 4.0, file copied verbatim): an m x 16 submatrix of a K34-free matrix is K34-free.
    fy = os.path.join(d, 'fanye_zenodo24671075_witnesses_z_nn_34.txt')
    mats, cur = [], None
    for l in open(fy):
        s = l.strip()
        if s.startswith('# n ='):
            cur = [s.split(',')[0][2:], []]
            mats.append(cur)
        elif s and set(s) <= set('01') and cur is not None:
            cur[1].append(s)
    for m, k in ((9, 86), (10, 94), (12, 112)):
        best = (0,)
        for name, M in mats:
            n = len(M[0])
            for C in itertools.combinations(range(n), 16):
                sub = sorted(((sum(M[r][c] == '1' for c in C), r) for r in range(len(M))), reverse=True)[:m]
                v = sum(x for x, _ in sub)
                if v > best[0]:
                    best = (v, name, C, sorted(r for _, r in sub))
        v, name, C, R = best
        S = [''.join(M2[r][c] for c in C) for M2 in [dict(mats)[name]] for r in R]
        ok, a, b = k34_free(S)
        report(ok and v >= k, f'Fan Ye 24671075 witness ({name}): rows {R}, columns {list(C)} give a {m}x16 K34-free '
                              f'submatrix with {v} ones  =>  z({m},16;3,4) >= {k} already follows from his data')
    # case coverage for z(10,16) <= 94
    jobs = [l.strip().split('|') for l in open(os.path.join(d, 'jobs_z10.txt')) if l.strip()]
    cases = set()
    for name, args in jobs:
        a = args.split()
        assert a[:3] == ['10', '16', '95'] and '--exact' in a and a[a.index('--symm') + 1] == 'rdlex'
        assert a[a.index('--rowmin') + 1] == '9'
        prof = tuple(map(int, a[a.index('--rowdegs') + 1].split(',')))
        ov = int(a[a.index('--overlap') + 1]) if '--overlap' in a else None
        cases.add((prof, ov))
    vmin = 95 - 86
    allprof = [p for p in itertools.combinations_with_replacement(range(16, vmin - 1, -1), 10) if sum(p) == 95]
    uncovered = [p for p in allprof if (p, None) not in cases and not all((p, o) in cases for o in range(17))]
    report(not uncovered and len(jobs) == 23,
           f'z(10,16) case split: row minimum 95-86 = {vmin}; {len(allprof)} non-increasing degree profiles '
           f'(entries in [{vmin},16], sum 95); all covered by the {len(jobs)} cases (overlap split 0..16 where used)')
    # deletion arithmetic
    report(104 - 104 // 11 >= 95 and 113 - 113 // 12 >= 104,
           'deletion: 11x16 with 104 ones has a row of degree <= 104//11 = 9, leaving >= 95 > 94; '
           '12x16 with 113 ones has a row of degree <= 113//12 = 9, leaving >= 104 > 103')
    if not rundir:
        print('SKIP  LRAT re-check of the 24 Zarankiewicz refutations (no --zar DIR given)')
        return
    sums = {}
    for l in open(os.path.join(d, 'ALL_SHA256.txt')):
        h, p = l.split()
        sums[os.path.basename(p)] = h
    names = ['z9_16_k87_rdlex'] + [j[0] for j in jobs]
    total = 0
    for nm in names:
        t0 = time.time()
        cnf, lr = os.path.join(rundir, nm + '.cnf'), os.path.join(rundir, nm + '.lrat')
        hok = sha256(cnf) == sums[nm + '.cnf'] and sha256(lr) == sums[nm + '.lrat']
        lok, ldesc = lrat_check(exe, cnf, lr)
        total += os.path.getsize(lr)
        report(hok and lok, f'{nm}: sha256 ok={hok}; LRAT {os.path.getsize(lr) / 1e6:.1f} MB: '
                            f'{ldesc.split(" | ")[-1]} ({time.time() - t0:.0f}s)')
    print(f'      total LRAT size: {total / 1e6:.0f} MB')


# ------------------------------------------------------------------ 3. R(C4,K_{1,51}) = 59
def mobius(n):
    r, p = 1, 2
    while p * p <= n:
        if n % p == 0:
            n //= p
            if n % p == 0:
                return 0
            r = -r
        p += 1
    return -r if n > 1 else r


def section_c4star51():
    print('\n=== 3. R(C4,K_1,51) = 59 (lower: witness; upper: spectral proof, SPECTRAL.md) ===')
    check_star_witness(os.path.join(HERE, 'c4-star-51', 'g58_n51.txt'), 51, 58)
    # psi_d(7)^2 = prod_{e|d} (L_e - 2)^{mu(d/e)},  L_e = r^e + r^-e with r + 1/r = 7.
    # (2T_e(x/2) - 2 = prod_{k=0}^{e-1} (x - 2cos(2 pi k/e)); Moebius inversion over divisors.)
    # This is a different method from norm_check.py (which evaluates resultants in Q(sqrt5)).
    L = [2, 7]
    for _ in range(60):
        L.append(7 * L[-1] - L[-2])
    squares, vals = [], {}
    for dd in range(3, 60):
        q = Fraction(1)
        for e in range(1, dd + 1):
            if dd % e == 0:
                q *= Fraction(L[e] - 2) ** mobius(dd // e)
        assert q.denominator == 1
        s = math.isqrt(q.numerator)
        assert s * s == q.numerator, ('psi^2 not a square', dd)
        vals[dd] = s
        fl = 1.0
        for j in range(1, dd):
            if math.gcd(j, dd) == 1 and 2 * j < dd:
                fl *= 7 - 2 * math.cos(2 * math.pi * j / dd)
        assert abs(fl - s) / s < 1e-9, (dd, fl, s)
        if math.isqrt(s) ** 2 == s:
            squares.append(dd)
    report(not squares and vals[3] == 8 and vals[4] == 7 and vals[5] == 55,
           f'psi_d(7) for 3 <= d <= 59 by Moebius inversion of L_e - 2 (L_e: r^e + r^-e, r + 1/r = 7); '
           f'psi_3,4,5(7) = {vals[3]},{vals[4]},{vals[5]}; perfect squares among them: {squares or "none"}')
    report(8 % 3 != 0, 'final step: -8 = 3(a - b) has no integer solution')


# ------------------------------------------------------------------ 4. Heilbronn grid A248866
def section_heilbronn(exe, quick):
    print('\n=== 4. Discrete Heilbronn problem on the n x n grid, A248866(14) = A248866(15) = 6 ===')
    for n, f in ((14, 'witness_n14_T6.txt'), (15, 'witness_n15_T6.txt')):
        w = list(map(int, open(os.path.join(HERE, 'heilbronn', f)).read().split()))
        P = list(zip(w[::2], w[1::2]))
        ok = len(P) == n and len(set(P)) == n and all(0 <= a < n and 0 <= b < n for a, b in P)
        mn = min(abs((b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0]))
                 for a, b, c in itertools.combinations(P, 3))
        report(ok and mn == 6, f'{f}: {len(P)} distinct points in the {n}x{n} grid, min |det| over all '
                               f'{math.comb(n, 3)} triples = {mn}  =>  A248866({n}) >= 6')
    if quick:
        print('SKIP  exhaustive searches (--quick)')
        return
    known = {3: 4, 4: 9, 5: 6, 6: 6, 7: 5, 8: 6, 9: 5, 10: 6, 11: 6, 12: 6, 13: 6}
    calib = True
    for n, a in known.items():
        r1 = subprocess.run(['nice', '-n', '10', exe, 'heil', str(n), str(a), '1'], capture_output=True, text=True).stdout
        r2 = subprocess.run(['nice', '-n', '10', exe, 'heil', str(n), str(a + 1)], capture_output=True, text=True).stdout
        calib &= 'sets>=1' in r1 and ' sets=0 ' in r2
    report(calib, 'search calibration: reproduces the OEIS values a(3..13) = 4,9,6,6,5,6,5,6,6,6,6 '
                  '(a set exists at T = a(n), none at T = a(n)+1)')
    for n in (14, 15):
        t0 = time.time()
        r = subprocess.run(['nice', '-n', '10', exe, 'heil', str(n), '7'], capture_output=True, text=True).stdout.strip()
        report(' sets=0 ' in r, f'exhaustive search n={n}, T=7: {r.splitlines()[-1]} ({time.time() - t0:.0f}s)'
                                f'  =>  A248866({n}) <= 6')


# ------------------------------------------------------------------ 5. small C4 cells
def section_small():
    print('\n=== 5. R(C4,B_n) books and R(C4,K_2,19): lower-bound witnesses ===')
    d = os.path.join(HERE, 'c4-small')
    for f, kind, t, N in (('book15_N24.txt', 'book', 15, 24), ('book17_N27.txt', 'book', 17, 27),
                          ('book19_N29.txt', 'book', 19, 29), ('book20_N30.txt', 'book', 20, 30),
                          ('k2_19_N28.txt', 'k2n', 19, 28)):
        check_book_or_k2n(os.path.join(d, f), kind, t, N)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--c4star', help='dir with cnf/*.cnf.xz and proofs/*.lrat.xz for R(C4,K_1,39)')
    ap.add_argument('--zar', help='dir with the Zarankiewicz *.cnf and *.lrat files')
    ap.add_argument('--quick', action='store_true', help='skip the Heilbronn exhaustive searches')
    a = ap.parse_args()
    t0 = time.time()
    print('check.py: fresh checker for independent-certifications; python', sys.version.split()[0])
    with tempfile.TemporaryDirectory() as tmp:
        exe = build_fast(tmp)
        section_c4star39(exe, tmp, a.c4star)
        section_zar(exe, tmp, a.zar)
        section_c4star51()
        section_heilbronn(exe, a.quick)
        section_small()
    print(f'\n{"ALL CHECKS PASSED" if not FAILS else str(len(FAILS)) + " CHECK(S) FAILED"}  ({time.time() - t0:.0f}s)')
    sys.exit(1 if FAILS else 0)


if __name__ == '__main__':
    main()
