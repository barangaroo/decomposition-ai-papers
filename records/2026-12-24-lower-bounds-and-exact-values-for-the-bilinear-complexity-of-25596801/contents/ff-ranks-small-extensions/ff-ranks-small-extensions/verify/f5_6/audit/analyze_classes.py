if not __debug__:
    raise SystemExit("Verification requires assertions: do not run with python -O")
# Auditor's own analysis of the 31 class representatives (uses ONLY the generator
# matrices G from their classes.json; all invariants recomputed from scratch).
# Computes: d, d_perp, |S6|, |S6 cap S6^c|, Aut(S6) via backtracking, which perms extend
# to monomial automorphisms (|PAut_mon|), mass formula sum 2073600*|S6|/|PAut|,
# pairwise inequivalence (invariants + explicit isomorphism search for ties).
import json, itertools, sys
P = 5
INV = [0, 1, 3, 2, 4]
data = json.load(open(sys.argv[1]))
Gs = [c['G'] for c in data['classes']]

def codewords(G):
    k = len(G); n = len(G[0]); out = []
    for m in itertools.product(range(P), repeat=k):
        out.append(tuple(sum(m[i] * G[i][j] for i in range(k)) % P for j in range(n)))
    return out

def rank(M):
    M = [r[:] for r in M]; r = 0; n = len(M[0]) if M else 0
    for c in range(n):
        p = next((i for i in range(r, len(M)) if M[i][c] % P), None)
        if p is None: continue
        M[r], M[p] = M[p], M[r]; iv = INV[M[r][c] % P]
        M[r] = [x * iv % P for x in M[r]]
        for i in range(len(M)):
            if i != r and M[i][c] % P:
                f = M[i][c]; M[i] = [(a - f * b) % P for a, b in zip(M[i], M[r])]
        r += 1
    return r

def info(G):
    cw = codewords(G)
    wd = [0] * 13
    for w in cw: wd[sum(1 for x in w if x)] += 1
    S6 = {}
    for w in cw:
        if sum(1 for x in w if x) == 6:
            B = frozenset(i for i, x in enumerate(w) if x)
            S6.setdefault(B, w)  # one representative per support (projectively unique)
    return cw, wd, S6

def dual_dist(G):
    # min weight of dual = smallest dependent column set
    n = 12
    cols = [[G[i][j] for i in range(6)] for j in range(n)]
    for s in range(1, 7):
        for T in itertools.combinations(range(n), s):
            if rank([cols[j] for j in T]) < s: return s
    return 7

def aut_S6(S6set, S6set2=None, first_only=False):
    """all perms p with p(B) in S6set2 for all B in S6set (isomorphisms)."""
    if S6set2 is None: S6set2 = S6set
    A = [sorted(B) for B in S6set]
    target = set(S6set2)
    # pair counts invariant
    def K(S):
        k = [[0] * 12 for _ in range(12)]
        for B in S:
            for i in B:
                for j in B: k[i][j] += 1
        return k
    K1, K2 = K(S6set), K(S6set2)
    res = []
    img = [-1] * 12; used = [False] * 12
    blocks_by_max = [[] for _ in range(12)]
    for B in A: blocks_by_max[max(B)].append(B)
    def rec(i):
        if i == 12:
            res.append(tuple(img)); return first_only
        for v in range(12):
            if used[v] or K1[i][i] != K2[v][v]: continue
            if any(K1[i][j] != K2[v][img[j]] for j in range(i)): continue
            img[i] = v; used[v] = True
            ok = all(frozenset(img[x] for x in B) in target for B in blocks_by_max[i])
            if ok and rec(i + 1): return True
            used[v] = False; img[i] = -1
        return False
    rec(0)
    return res

def mono_extends(G1, G2set, p):
    """does there exist diagonal d with (G1 permuted by p) * diag(d) = code with codeword set G2set?"""
    # codeword u of C1 -> v with v[p[j]] = d[p[j]] u[j]. Determine d by solving via rows of G1.
    # Approach: permuted code C' rows r'[p[j]] = r[j]; need d with r' * d in C2 for all rows.
    rows = []
    for r in G1:
        rp = [0] * 12
        for j in range(12): rp[p[j]] = r[j]
        rows.append(rp)
    # Search d with d[0]=1 normalized... brute 4^11 too large; use weight-6 words: each weight-6
    # word of C' must map to weight-6 word of C2 with same support; the ratios fix d up to scalar.
    return rows

def find_diag(rowsP, S6_C2, cw2set):
    # Determine d by matching weight-6 codewords of C' (span of rowsP) to C2's (same support).
    cwP = codewords(rowsP)
    ratios = {}  # constraints d[j]/d[i]
    d = [0] * 12; d[0] = 0
    # collect equations: for weight-6 word u in C' with support B, v = S6_C2[B] must equal c*(d*u).
    eqs = []
    for u in cwP:
        B = frozenset(i for i, x in enumerate(u) if x)
        if len(B) == 6:
            if B not in S6_C2: return None
            v = S6_C2[B]; eqs.append((B, u, v))
    # d_j * u_j / v_j constant over j in B  => d_j/d_i = (v_j/u_j)/(v_i/u_i)
    # propagate from coord 0
    d = [None] * 12
    for start in range(12):
        if d[start] is None and start == 0: d[0] = 1
    changed = True
    while changed:
        changed = False
        for B, u, v in eqs:
            known = [i for i in B if d[i] is not None]
            if known and len(known) < 6:
                i = known[0]
                c = d[i] * u[i] * INV[v[i]] % P  # d_i u_i / v_i = c
                for j in B:
                    val = c * v[j] * INV[u[j]] % P
                    if d[j] is None: d[j] = val; changed = True
    if any(x is None for x in d): return None
    for u in cwP:
        w = tuple(d[j] * u[j] % P for j in range(12))
        if w not in cw2set: return None
    return d

out = []
for idx, G in enumerate(Gs):
    cw, wd, S6 = info(G)
    assert rank(G) == 6
    dmin = min(i for i in range(1, 13) if wd[i])
    dd = dual_dist(G)
    S6set = set(S6)
    comp = {frozenset(range(12)) - B for B in S6set}
    selfint = len(S6set & comp)
    auts = aut_S6(S6set)
    cwset = set(cw)
    paut = 0
    for p in auts:
        rowsP = mono_extends(G, None, p)
        if find_diag(rowsP, S6, cwset) is not None: paut += 1
    # diagonal-only automorphisms (projective): d with C*diag(d)=C
    out.append(dict(id=idx, wd=wd, d=dmin, dperp=dd, S6=len(S6set), selfint=selfint,
                    autS6=len(auts), paut=paut))
    print(idx, wd[6:], 'd', dmin, 'dperp', dd, '|S6|', len(S6set), '|S6^S6c|', selfint,
          '|Aut S6|', len(auts), '|PAut_mon|', paut, flush=True)

from fractions import Fraction
mass = sum(Fraction(2073600 * o['S6'], o['paut']) for o in out)
print('mass sum |N| =', mass, ' /120 =', mass / 120)
import math
codes = sum(Fraction(math.factorial(12) * 4 ** 11, o['paut']) for o in out)
print('total distinct codes =', codes)
json.dump(out, open('class_invariants_auditor.json', 'w'))
# pairwise inequivalence: invariants, then explicit isomorphism search for ties
cache = {}
def S6of(i):
    if i not in cache: cache[i] = info(Gs[i])
    return cache[i]
ties = 0
for i in range(31):
    for j in range(i + 1, 31):
        a, b = out[i], out[j]
        if (a['wd'], a['S6'], a['selfint'], a['paut']) != (b['wd'], b['S6'], b['selfint'], b['paut']):
            continue
        ties += 1
        cwi, _, S6i = S6of(i); cwj, _, S6j = S6of(j)
        isos = aut_S6(set(S6i), set(S6j))
        ext = [p for p in isos if find_diag(mono_extends(Gs[i], None, p), S6j, set(cwj)) is not None]
        print('tie', i, j, 'S6-isos', len(isos), 'monomial isos', len(ext), flush=True)
        assert not ext, 'EQUIVALENT CLASSES FOUND'
print('tied pairs tested:', ties, ' all inequivalent')
