#!/usr/bin/env python3
"""Standard-library verifier for the record "Recovery from local reports".

Reads only ../data/*. Checks, in exact arithmetic:
  [codes]     the 31 [12,6,6]_5 codes and their duals have minimum distance 6
  [crosstab]  9- and 12-report menus survive every 1 / 2 deletions (279 / 2046 lists), nesting 7<9<12,
              the three counting inequalities, and that no full projective line consists of normals
  [uniform]   every 5-column projection of every code is onto (OA strength 5)
  [star]      the seven-site star A={1,2,3,4,5,8}: information sets, primal unit directions, spans; 168 splits
  [hidden]    supports whose stored quadratic-phase state has all 924 six-site marginals diagonal
  [cuts]      Schmidt-rank tables of the 63 states (exact; rational M_28 blocks by determinants mod p)
              against data/cut_counts.csv, 63 distinct fingerprints, support ceiling on 30 supports
  [design]    31-factor rank 4992 in all 12 conventions, 31/31 label differences; 127-factor 22-batch design
  [precision] exact worst-group traces 15/4, 13/4 in the source convention, and a 19/4 example
  [frontier]  frontier.csv and the published ordering against d(k)=max{0,floor(k/2)-2,k-16}
  [control]   certified-interval variances and the closed-form difference identity
The plane census (794 covering nines), the full precision distribution and the exhaustive 2^31 frontier
search are in verify/cleanroom/ (NumPy / C); see README.md.
Usage: python3 verify.py [--full]   (--full checks all 16256 groups of the 127-factor design, not orbit representatives)
"""
import itertools, json, sys, time, random, csv
from fractions import Fraction as F
from collections import Counter
from pathlib import Path

DATA = Path(__file__).resolve().parent.parent / 'data'
FULL = '--full' in sys.argv
P = 5
INV5 = {1: 1, 2: 3, 3: 2, 4: 4}
SUB6 = list(itertools.combinations(range(12), 6))
MSG = list(itertools.product(range(5), repeat=6))
T0 = time.time()

def say(*a):
    print(*a, flush=True)

# ---------------------------------------------------------------- linear algebra mod p
def rref(rows, p=P):
    A = [[x % p for x in r] for r in rows]
    piv = []; r = 0
    ncol = len(A[0]) if A else 0
    for c in range(ncol):
        k = next((i for i in range(r, len(A)) if A[i][c]), None)
        if k is None: continue
        A[r], A[k] = A[k], A[r]
        iv = pow(A[r][c], p - 2, p)
        A[r] = [x * iv % p for x in A[r]]
        for i in range(len(A)):
            if i != r and A[i][c]:
                f = A[i][c]; A[i] = [(x - f * y) % p for x, y in zip(A[i], A[r])]
        piv.append(c); r += 1
        if r == len(A): break
    return A[:r], piv

def rank(rows, p=P):
    return len(rref(rows, p)[1]) if rows else 0

def nullspace(rows, n, p=P):
    """basis of {x in F_p^n : rows . x = 0}"""
    if not rows: return [[int(i == j) for j in range(n)] for i in range(n)]
    R, piv = rref(rows, p)
    out = []
    for f in [c for c in range(n) if c not in piv]:
        x = [0] * n; x[f] = 1
        for i, pc in enumerate(piv): x[pc] = (-R[i][f]) % p
        out.append(x)
    return out

def cols(G, S):
    return [[row[j] for j in S] for row in G]

def transpose(M):
    return [list(r) for r in zip(*M)]

def encode(u, G):
    return [sum(u[i] * G[i][j] for i in range(len(u))) % P for j in range(len(G[0]))]

def normalize(v):
    v = [x % P for x in v]; f = next(x for x in v if x); iv = INV5[f]
    return tuple(x * iv % P for x in v)

def shortened(G, S):
    """messages u with uG supported inside S"""
    comp = [j for j in range(12) if j not in S]
    return nullspace(transpose(cols(G, comp)), 6)

# ---------------------------------------------------------------- data
classes = json.loads((DATA / 'classes.json').read_text())['classes']
CODES = [(c['name'], [[x % P for x in r] for r in c['G']]) for c in classes]
assert len(CODES) == 31
PHASES = json.loads((DATA / 'quadratic_phases.json').read_text())
MENUS = json.loads((DATA / 'menus.json').read_text())

def polar(q):
    """symmetric bilinear form B(x,y)=Q(x+y)-Q(x)-Q(y) for Q(u)=sum_{i<=j} q_ij u_i u_j (row-major upper triangle)"""
    M = [[0] * 6 for _ in range(6)]; t = 0
    for i in range(6):
        for j in range(i, 6):
            if i == j: M[i][i] = (M[i][i] + 2 * q[t]) % P
            else: M[i][j] = (M[i][j] + q[t]) % P; M[j][i] = (M[j][i] + q[t]) % P
            t += 1
    return lambda x, y: sum(x[i] * M[i][j] * y[j] for i in range(6) for j in range(6)) % P

# ---------------------------------------------------------------- [codes]
def check_codes():
    for name, G in CODES:
        wts = [sum(1 for x in encode(u, G) if x) for u in MSG[1:]]
        assert min(wts) == 6, name
        H = nullspace(G, 12)
        assert len(H) == 6 and all(sum(a * b for a, b in zip(h, g)) % P == 0 for h in H for g in G)
        dw = [sum(1 for x in encode(u, H) if x) for u in MSG[1:]]
        assert min(dw) == 6, name
    say('[codes] 31 codes: rank 6, d = 6, dual rank 6, dual d = 6  ok')

# ---------------------------------------------------------------- [uniform]
def check_uniform():
    for name, G in CODES:
        for S in itertools.combinations(range(12), 5):
            assert rank(cols(G, S)) == 5, (name, S)
    say('[uniform] every 5-site projection of every code is onto (OA strength 5); with d = 6 every code state is 5-uniform  ok')

# ---------------------------------------------------------------- [crosstab]
PTS = [v for v in MSG if any(v) and v[next(i for i in range(6) if v[i])] == 1]
assert len(PTS) == 3906
PID = {p: i for i, p in enumerate(PTS)}

def report(G, S):
    GS = cols(G, S); r = rank(GS)
    if r == 6: return ('info', None, None)
    assert r == 5
    hS = nullspace(GS, 6)                   # G_S h = 0 : dual word supported on S
    nS = nullspace(transpose(GS), 6)        # n G_S = 0 : normal of the frequency hyperplane V_S
    assert len(hS) == 1 and len(nS) == 1
    h = [0] * 12
    for k, j in enumerate(S): h[j] = hS[0][k]
    n = nS[0]
    hyper = frozenset(i for i, p in enumerate(PTS) if sum(a * b for a, b in zip(p, n)) % P == 0)
    return ('check', h, hyper)

def identifies(data):
    checks = [d for d in data if d[0] == 'check']
    if not checks or rank([d[1] for d in checks]) != 6: return False     # local checks must span C-perp
    if any(d[0] == 'info' for d in data): return True
    cov = set()
    for d in checks: cov |= d[2]
    return len(cov) == 3906                                               # frequency spaces cover F5^6

def check_crosstab():
    n1 = n2 = nested = 0
    for name, G in CODES:
        m1, m2 = MENUS[name]['one_loss'], MENUS[name]['two_losses']
        assert len(m1) == 9 and len(m2) == 12 and len({tuple(s) for s in m2}) == 12
        cache = {tuple(S): report(G, [x - 1 for x in S]) for S in m2 + m1}
        d1 = [cache[tuple(S)] for S in m1]; d2 = [cache[tuple(S)] for S in m2]
        assert identifies(d1)
        for i in range(9):
            assert identifies(d1[:i] + d1[i + 1:]), (name, i); n1 += 1
        assert identifies(d2)
        for i, j in itertools.combinations(range(12), 2):
            assert identifies([d for k, d in enumerate(d2) if k not in (i, j)]), (name, i, j); n2 += 1
        if set(map(tuple, m1)) <= set(map(tuple, m2)) and \
           any(identifies([d1[k] for k in keep]) for keep in itertools.combinations(range(9), 7)):
            nested += 1
    say(f'[crosstab] upper bounds: {n1} single-deletion lists and {n2} pair-deletion lists identify; nested 7<9<12 on {nested}/31')
    assert (n1, n2, nested) == (279, 2046, 31)
    h, nz = 5 ** 5 - 1, 5 ** 6 - 1
    assert 8 * h < 2 * nz and 10 * h < 2 * nz and 11 * h < 3 * nz
    say(f'[crosstab] counting: 8*3124={8*h} < 2*15624={2*nz}; 10*3124={10*h} < {2*nz}; 11*3124={11*h} < 3*15624={3*nz}  ok')
    # no full projective line of normals: normals = projective messages whose codeword has weight 6
    for name, G in CODES:
        normals = {normalize(u) for u in MSG[1:] if sum(1 for x in encode(u, G) if x) == 6}
        N = sorted(normals)
        for a, b in itertools.combinations(N, 2):
            line = {normalize([(s * x + t * y) % P for x, y in zip(a, b)]) for s in range(5) for t in range(5) if s or t}
            assert not line <= normals, name
    say('[crosstab] no projective line lies entirely in the set of weight-6 normals, on all 31 supports  ok')

# ---------------------------------------------------------------- [star]
def check_star():
    A = [0, 1, 2, 3, 4, 7]; B = [5, 6, 8, 9, 10, 11]
    for name, G in CODES:
        assert rank(cols(G, A)) == 6 and rank(cols(G, B)) == 6
        prim, dual = [], []
        for b in B:
            D = A + [b]
            L = shortened(G, D); assert len(L) == 1
            w = encode(L[0], G); wB = [w[j] for j in B]
            assert sum(1 for x in wB if x) == 1 and wB[B.index(b)]          # unit direction at b in B-coordinates
            hD = nullspace(cols(G, D), 7); assert len(hD) == 1
            prim.append(L[0]); dual.append(hD[0])
        assert rank(prim) == 6 and rank(dual) == 6
    oriented = 0
    for S in SUB6:
        Sc = [j for j in range(12) if j not in S]
        if all(rank(cols(G, S)) == 6 and rank(cols(G, Sc)) == 6 for _, G in CODES): oriented += 1
    say(f'[star] A={{1,2,3,4,5,8}}: A and complement information sets in all 31 codes; six primal lines span C, each a unit '
        f'direction in B-coordinates (star graph = H(6,5)); six dual lines span C-perp; oriented splits that work in all 31: {oriented}')
    assert oriented == 168

# ---------------------------------------------------------------- [hidden]
def cut_data(G):
    out = []
    for S in SUB6:
        Sc = [j for j in range(12) if j not in S]
        KA, KB = shortened(G, list(S)), shortened(G, Sc)
        assert len(KA) <= 1 and len(KB) <= 1
        out.append((S, KA, KB))
    return out

CUTS = {}
def check_hidden():
    hidden = []
    for name, G in CODES:
        CUTS[name] = cut_data(G)
        Bf = polar(PHASES[name])
        # marginal on A is diagonal iff K_A = 0, or K_B = <b> and B(a,b) != 0 (the fibre sum over t is a full
        # character sum because Q(u+tb+sa)-Q(u+tb) is affine in t with slope s*B(a,b))
        if all((not KA) or (KB and Bf(KA[0], KB[0])) for _, KA, KB in CUTS[name]): hidden.append(name)
    say('[hidden] supports whose stored quadratic-phase state has all 924 six-site marginals diagonal:', hidden)
    assert hidden == ['M_16', 'M_25', 'M_30']
    lam = (1, 2, 0, 3, 0, 4)
    assert Counter(sum(a * b for a, b in zip(lam, u)) % P for u in MSG) == {v: 3125 for v in range(5)}
    say('[hidden] character orthogonality: lambda.u is balanced (3125 each) for nonzero lambda, so the 15,625 states '
        'Q(u)+lambda.u are pairwise orthogonal  ok')

# ---------------------------------------------------------------- [cuts]
def find_prime(start, cond):
    p = start
    while not (cond(p) and all(p % d for d in range(2, int(p ** 0.5) + 1))): p += 1
    return p

def det_mod(M, p):
    M = [list(r) for r in M]; n = len(M); d = 1
    for c in range(n):
        k = next((r for r in range(c, n) if M[r][c] % p), None)
        if k is None: return 0
        if k != c: M[c], M[k] = M[k], M[c]; d = -d
        d = d * M[c][c] % p; iv = pow(M[c][c], p - 2, p)
        for r in range(c + 1, n):
            f = M[r][c] * iv % p
            if f: M[r] = [(x - f * y) % p for x, y in zip(M[r], M[c])]
    return d % p

def sqrt_m1(p):
    for g in range(2, p):
        x = pow(g, (p - 1) // 4, p)
        if x * x % p == p - 1: return x

def rational_ranks(G):
    """log5 Schmidt ranks of the phase z^(m(c)^2), z=(3+4i)/5, on all 924 six-site subsets (exact)."""
    primes = [find_prime(3_000_017, lambda p: p % 4 == 1), 1_000_000_000_061]
    zs = [(3 + 4 * sqrt_m1(p)) * pow(5, p - 2, p) % p for p in primes]
    second = 0; out = []
    for S, KA, KB in cut_data(G):
        blocks = 6 - len(KA) - len(KB)
        if not KA or not KB: out.append(blocks); continue
        x, y = KA[0], KB[0]
        R, piv = rref([x, y]); free = [c for c in range(6) if c not in piv]
        full = 0
        for t in itertools.product(range(5), repeat=4):
            u0 = [0] * 6
            for c, v in zip(free, t): u0[c] = v
            mv = []
            for s in range(5):
                for r in range(5):
                    w = encode([(u0[i] + s * x[i] + r * y[i]) % P for i in range(6)], G)
                    mv.append(sum(d * 5 ** j for j, d in enumerate(w)))
            ex = [[mv[s * 5 + r] ** 2 for r in range(5)] for s in range(5)]
            ok = False
            for k, (p, z) in enumerate(zip(primes, zs)):
                if det_mod([[pow(z, e % (p - 1), p) for e in row] for row in ex], p):
                    ok = True; second += k; break
            assert ok, ('block not certified full rank', S)
            full += 1
        assert full == 625
        out.append(blocks + 1)
    return out, second

def fingerprint(r):
    glob = tuple(sorted(Counter(r).items()))
    site = tuple(sorted(tuple(sorted(Counter(v for S, v in zip(SUB6, r) if i in S).items())) for i in range(12)))
    pair = tuple(sorted(tuple(sorted(Counter(v for S, v in zip(SUB6, r) if i in S and j in S).items()))
                        for i, j in itertools.combinations(range(12), 2)))
    return glob, site, pair

def check_cuts():
    states = {}
    for name, G in CODES:
        states[name] = [6 - len(KA) - len(KB) for _, KA, KB in CUTS[name]]
    ceil_fail = []
    for name, G in CODES:
        Bf = polar(PHASES[name]); r = []; bad = False
        for _, KA, KB in CUTS[name]:
            blocks = 6 - len(KA) - len(KB)
            # 5x5 blocks are Fourier matrices (rank 5) iff B(x,y) != 0, else rank 1
            v = blocks + 1 if (KA and KB and Bf(KA[0], KB[0])) else blocks
            r.append(v)
            if v != min(6 - len(KA), 6 - len(KB)): bad = True
        states[name + '_phased'] = r
        if bad: ceil_fail.append(name)
    G28 = dict(CODES)['M_28']
    states['M_28_rational'], second = rational_ranks(G28)
    table = {row['state']: (int(row['rank625']), int(row['rank3125']), int(row['rank15625']))
             for row in csv.DictReader(open(DATA / 'cut_counts.csv'))}
    mine = {k: (Counter(v)[4], Counter(v)[5], Counter(v)[6]) for k, v in states.items()}
    key = {k: (k.replace('_phased', '_quadratic') if k.endswith('_phased') else k) for k in mine}
    mism = [k for k in mine if table.get(k, table.get(key[k])) != mine[k]]
    nfp = len({fingerprint(v) for v in states.values()})
    say(f'[cuts] 63 states; rank tables differing from data/cut_counts.csv: {mism if mism else "none"}; '
        f'distinct fingerprints {nfp}/63; stored quadratic phase misses the support ceiling only on {ceil_fail}; '
        f'M_28 rational: 18,750 unordered-cut blocks (37,500 ordered) full rank, {second} needed the second prime')
    assert not mism and nfp == 63 and ceil_fail == ['M_28']

# ---------------------------------------------------------------- [design]
def gf(n, poly):
    q = 1 << n
    def mul(a, b):
        r = 0
        while b:
            if b & 1: r ^= a
            b >>= 1; a <<= 1
            if a & q: a ^= poly
        return r
    return q, mul

def trace(x, n, mul):
    t, y = 0, x
    for _ in range(n): t ^= y; y = mul(y, y)
    return t

def groups(n, poly):
    q, mul = gf(n, poly)
    cube = [mul(x, mul(x, x)) for x in range(q)]
    fifth = [mul(cube[x], mul(x, x)) for x in range(q)]
    G = {}
    for k in range(4):
        for T in itertools.combinations(range(1, q), k):
            a = b = w = 0
            for x in T: a ^= x; b ^= cube[x]; w ^= fifth[x]
            G.setdefault((a, b), []).append(w)
    return q, mul, G

def full_col_rank_pm(H, W, pair, p=1_000_003):
    M = [[(1 if pair(h, w) == 0 else p - 1) for w in W] for h in H]
    return rank(M, p) == len(W)

QUINTICS = (0b100101, 0b101001, 0b101111, 0b110111, 0b111011, 0b111101)

def check_design():
    for poly in QUINTICS:
        q, mul, G = groups(5, poly)
        assert sum(len(v) for v in G.values()) == 4992
        big = [v for v in G.values() if len(v) > 1]
        assert len(big) == 992 and all(len(v) == 5 for v in big)
        diffs = {x ^ y for v in big for x, y in itertools.combinations(v, 2)} - {0}
        assert len(diffs) == 31
        for pname, pair in (('trace', lambda h, w: trace(mul(h, w), 5, mul)), ('dot', lambda h, w: bin(h & w).count('1') & 1)):
            assert all(full_col_rank_pm([0, 1, 2, 4, 8, 16], v, pair) for v in G.values()), (poly, pname)
    say('[design] 31 factors: 6 batches x 1024 runs, shifts (0,1,2,4,8,16), rank 4992 for all 6 irreducible quintics x '
        '{trace, dot}; all 31 nonzero label differences occur inside alias groups; counting: 4992/1024 > 4 so >= 5 batches')
    n, poly = 7, 0b10000011
    q, mul, G = groups(n, poly)
    assert sum(len(v) for v in G.values()) == 341504
    sq = lambda x: mul(x, x)
    H = [0]
    for s in (8, 10, 27):
        y = s
        for _ in range(7): H.append(y); y = sq(y)
    assert len(set(H)) == 22
    pair = lambda h, w: trace(mul(h, w), n, mul)
    big = [k for k, v in G.items() if len(v) > 1]
    assert len(big) == 16256 and all(len(G[k]) == 21 for k in big)
    if FULL:
        todo = big
    else:   # H is Frobenius-stable and Tr(h^2 w^2)=Tr(hw): group (a^2,b^2) has squared labels -> same matrix up to row order
        seen = set(); todo = []
        for k in big:
            if k in seen: continue
            a, b = k
            for _ in range(7): seen.add((a, b)); a, b = sq(a), sq(b)
            todo.append(k)
    assert all(full_col_rank_pm(H, G[k], pair) for k in todo)
    say(f'[design] 127 factors: 0 + Frobenius orbits of 8, 10, 27 in F_2[x]/(x^7+x+1), trace pairing: 22 batches x 16384 runs, '
        f'all {len(todo)} {"groups" if FULL else "Frobenius-orbit representative groups"} of size 21 full rank -> rank 341504  ok')

# ---------------------------------------------------------------- [precision]
def worst_trace(H, poly, pname):
    q, mul, G = groups(5, poly)
    pair = (lambda h, w: bin(h & w).count('1') & 1) if pname == 'dot' else (lambda h, w: trace(mul(h, w), 5, mul))
    worst = F(0)
    for W in (v for v in G.values() if len(v) == 5):
        A = [[(-1) ** pair(h, w) for w in W] for h in H]
        M = [[F(sum(A[r][i] * A[r][j] for r in range(6))) for j in range(5)] for i in range(5)]
        I = [[F(int(i == j)) for j in range(5)] for i in range(5)]
        for c in range(5):
            k = next(r for r in range(c, 5) if M[r][c] != 0)
            M[c], M[k] = M[k], M[c]; I[c], I[k] = I[k], I[c]
            iv = 1 / M[c][c]; M[c] = [x * iv for x in M[c]]; I[c] = [x * iv for x in I[c]]
            for r in range(5):
                if r != c and M[r][c] != 0:
                    f = M[r][c]; M[r] = [x - f * y for x, y in zip(M[r], M[c])]; I[r] = [x - f * y for x, y in zip(I[r], I[c])]
        worst = max(worst, sum(I[i][i] for i in range(5)))
    return worst

def check_precision():
    a = worst_trace((0, 1, 2, 4, 8, 16), 0b100101, 'dot')
    b = worst_trace((0, 9, 20, 26, 13, 15), 0b100101, 'dot')
    c = worst_trace((0, 9, 20, 26, 13, 15), 0b100101, 'trace')
    say(f'[precision] source convention (x^5+x^2+1, dot pairing): coordinate design (0,1,2,4,8,16) worst-group trace {a}, '
        f'(0,9,20,26,13,15) {b}; the same shifts under the trace pairing give {c}')
    assert (a, b, c) == (F(15, 4), F(13, 4), F(19, 4))

# ---------------------------------------------------------------- [frontier]
def dk(k):
    return max(0, k // 2 - 2, k - 16)

def breaking(H):
    k = len(H)
    m = max(abs(sum((-1) ** (bin(a & h).count('1') & 1) for h in H)) for a in range(1, 32))
    return (k - m) // 2

def check_frontier():
    rows = list(csv.DictReader(open(DATA / 'frontier.csv')))
    assert all(int(r['minimum_breaking_erasures']) == dk(int(r['batches'])) for r in rows if int(r['batches']) >= 1)
    order = [0, 1, 2, 4, 8, 16, 12, 31, 29, 7, 20, 6, 11, 21, 24, 22, 23, 13, 30, 26, 17, 15, 3, 14, 28, 27, 25, 9, 5, 10, 19, 18]
    assert sorted(order) == list(range(32))
    assert all(breaking(order[:k]) == dk(k) for k in range(1, 33))
    say('[frontier] data/frontier.csv equals d(k)=max{0,floor(k/2)-2,k-16}; the published ordering attains d(k) at all 32 prefixes '
        '(optimality over all 2^31 subsets: verify/cleanroom/frontier_exhaustive.c)  ok')

# ---------------------------------------------------------------- [control]
def check_control():
    d = json.loads((DATA / 'obsf_exact_gram_certificates.json').read_text())['schedules']
    def enclose(e):
        mp = [F(a, b) for a, b in e['minpoly_coeffs']]; lo, hi = [F(a, b) for a, b in e['root_interval']]
        f = lambda x: sum(c * x ** i for i, c in enumerate(mp))
        assert f(lo) * f(hi) < 0
        for _ in range(200):
            m = (lo + hi) / 2
            if f(lo) * f(m) <= 0: hi = m
            else: lo = m
        return lo, hi
    def steps(e):
        lo, hi = enclose(e); out = []
        for h in e['stepsizes']:
            cs = [F(a, b) for a, b in h]
            v1 = sum(c * lo ** i for i, c in enumerate(cs)); v2 = sum(c * hi ** i for i, c in enumerate(cs))
            w = sum(abs(c) * i for i, c in enumerate(cs)) * (hi - lo)
            out.append((min(v1, v2) - w, max(v1, v2) + w))
        return out
    def var(S, lam, G, U):
        lo = hi = F(0)
        for a, b in S:
            c = [(1 - lam * h) ** 2 * V + h * h * G + U for h in (a, b) for V in (lo, hi)]
            lo, hi = min(c), max(c)
        return lo, hi
    A, B = steps(d['N4_A']), steps(d['N4_B'])
    res = {}
    for lam in (F(1, 2), F(1)):
        for nm, G, U in (('update', F(0), F(1)), ('gradient', F(1), F(0))):
            va, vb = var(A, lam, G, U), var(B, lam, G, U)
            assert va[1] < vb[0] or vb[1] < va[0]
            res[(lam, nm)] = (float(va[0]), float(vb[0]))
            say(f'[control] lambda={lam} {nm} noise: Var(A)={float(va[0]):.9f} Var(B)={float(vb[0]):.9f} '
                f'(intervals disjoint) lower={"A" if va[1] < vb[0] else "B"}')
    for nm in ('update', 'gradient'):
        va, vb = res[(F(1), nm)]
        say(f'[control] lambda=1 {nm}: 1 - Var(A)/Var(B) = {100 * (1 - va / vb):.2f}%')
    # closed form, exact polynomial identity at random rationals
    rnd = random.Random(1)
    for _ in range(200):
        a, b, c, dd, lam, G, U, V0 = (F(rnd.randint(-50, 50), rnd.randint(1, 20)) for _ in range(8))
        def v(S):
            V = V0
            for h in S: V = (1 - lam * h) ** 2 * V + h * h * G + U
            return V
        lhs = v((a, b, c, dd)) - v((b, a, c, dd))
        rhs = (1 - lam * c) ** 2 * (1 - lam * dd) ** 2 * lam * (a - b) * (U * (2 - lam * a - lam * b) - 2 * a * b * G)
        assert lhs == rhs
    say('[control] Var(A)-Var(B) = (1-lam c)^2 (1-lam d)^2 lam (a-b) [U(2-lam a-lam b) - 2abG]: exact at 200 random rational points  ok')

# ---------------------------------------------------------------- main
if __name__ == '__main__':
    for f in (check_codes, check_uniform, check_crosstab, check_star, check_hidden, check_cuts,
              check_design, check_precision, check_frontier, check_control):
        t = time.time(); f(); say(f'    ({f.__name__}: {time.time() - t:.1f}s)')
    say(f'ALL CHECKS PASSED  ({time.time() - T0:.1f}s)')
