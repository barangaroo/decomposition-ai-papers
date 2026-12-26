#!/usr/bin/env python3
"""Independent referee checker (standard library only, exact integers, imports nothing from this directory).

  referee_check.py m n e [--jobs J] [--dir D]     check bounds, degree pairs, every LP step and every Farkas certificate
  referee_check.py m n e --weak                   the same without the deletion filter on types and stars; rejections show where that filter matters
  referee_check.py m n e --sat [--timeout T] [--rows i,j,..] [--cuts] [--branch] [--greatest]
                                                  refute the ledger rows that the certificates use with the CNF written in this file

Hypotheses are read from assumes_m_n.csv only.  W(a,b) = the implied upper bound for ex(a,b); need(a,b) = e - W(m-a,n-b) = the least number of
edges met by any a rows and b columns.  A certificate is a vector y on valid (in)equalities of the pair; it is accepted if y.rhs < 0 and every
root type that is not dead has nonnegative value.  A type is dead only by an EARLIER accepted LP step of the same pair or by a ledger row
's VERIFIED UNSAT' of the same pair.  Types are enumerated here with the filter: enough vertices, and every subtree {root}+columns+rows and
every {column}+rows meets >= need edges.  Negative types that this filter removed are therefore excluded by the hypotheses."""
import argparse, ast, csv, json, os, subprocess, sys, time
from collections import Counter
from functools import lru_cache
from itertools import combinations, combinations_with_replacement as cwr
from multiprocessing import Pool

# ---------------------------------------------------------------- bounds
def implied(hyp, m, n):
    """largest edge numbers compatible with the hypotheses, trivial facts and removal of a vertex of least degree"""
    W = {}
    def w(a, b): return W[(a, b) if a <= b else (b, a)]
    for b in range(0, max(m, n) + 1):
        for a in range(0, b + 1):
            if a == 0: W[a, b] = 0; continue
            if a == 1: W[a, b] = b; continue
            if a == 2: W[a, b] = b + 1; continue
            v = a * b
            while v - v // b > w(a, b - 1) or v - v // a > w(a - 1, b): v -= 1
            W[a, b] = min(v, hyp.get((a, b), v))
    return w

class Cell:
    def __init__(s, m, n, e, d):
        s.m, s.n, s.e = m, n, e; s.hyp = {}
        for r in csv.DictReader(open('%s/assumes_%d_%d.csv' % (d, m, n))):
            a, b = sorted((int(r['m']), int(r['n']))); s.hyp[a, b] = int(r['ex_at_most'])
            inside = ((a <= m and b <= n) or (b <= m and a <= n)) and (a, b) != (min(m, n), max(m, n))
            if not inside: sys.exit('hypothesis (%d,%d) is not strictly inside the target' % (a, b))
        w = implied(s.hyp, m, n)
        s.need = [[e - w(m - a, n - b) for b in range(n + 1)] for a in range(m + 1)]
        s.needT = [list(c) for c in zip(*s.need)]

# ---------------------------------------------------------------- degree pairs
def sequences(N, top, total, need):
    """nondecreasing sequences of length N, entries <= top, given sum, with every prefix sum of length j >= need[j]"""
    out = []; seq = [0] * N
    def rec(j, lo, s):
        if j == N:
            if s == total: out.append(tuple(seq))
            return
        for d in range(max(lo, need[j + 1] - s), min(top, (total - s) // (N - j)) + 1):
            seq[j] = d; rec(j + 1, d, s + d)
    rec(0, 0, 0); return out

def degree_pairs(c):
    A = sequences(c.m, c.n, c.e, [r[0] for r in c.need]); B = sequences(c.n, c.m, c.e, c.need[0])
    def pre(q):
        p = [0]
        for x in q: p.append(p[-1] + x)
        return p
    PB = [(b, pre(b)) for b in B]; res = []
    # one demand per a: cheap pairwise test of the prefix sums
    for r in A:
        p = pre(r); dem = [max(c.need[a][b] - p[a] for a in range(c.m + 1)) for b in range(c.n + 1)]
        res += [(r, b) for b, q in PB if all(x >= y for x, y in zip(q, dem))]
    return res

# ---------------------------------------------------------------- types of a root
G = {}
@lru_cache(maxsize=None)
def full_types(side, D, own, oth):
    """side 0: root is a row.  own: ((degree, number of further vertices of the root's side)), oth: same for the other side.
    returns [(type, neighbour degrees, ((k, all degrees around that neighbour)..), Counter pieces)]"""
    c = G['c']; q = c.need if side == 0 else c.needT; M, N = (c.m, c.n) if side == 0 else (c.n, c.m)
    av = dict(own); ak = dict(oth); pieces = []
    for k in sorted(ak):
        if k < 1: continue
        for t in cwr([d for d in sorted(av) if d >= 1 and av[d] > 0], k - 1):
            met = k; ok = True; gain = [k - 1]                      # edges added to {root} by the column and its s cheapest rows
            for s, d in enumerate(t, 1):
                met += d - 1; gain.append(gain[-1] + d - 1); ok = ok and met >= q[s][1]
            if ok: pieces.append((k, t, sum(d - 1 for d in t), gain))
    out = []
    def rec(i, ch, table, roomM, roomN):
        if len(ch) == D: out.append(tuple(ch)); return
        left = D - len(ch)
        for j in range(i, len(pieces)):
            k, t, far, gain = pieces[j]
            if k - 1 > roomM or far > roomN: continue
            if sum(1 for x in ch if x[0] == k) >= ak[k]: continue
            if any(sum(x[1].count(d) for x in ch) + t.count(d) > av[d] for d in set(t)): continue
            T = dict(table); good = True
            for (a, b), v in table.items():                      # subtrees that use the new column
                for s, g in enumerate(gain):
                    key = (a + s, b + 1); w = v + g
                    if w < T.get(key, 1 << 30):
                        T[key] = w
                        if w < q[a + s][b + 1]: good = False; break
                if not good: break
            if good: rec(j, ch + [(k, t)], T, roomM - (k - 1), roomN - far)
    if D >= q[1][0]: rec(0, [], {(1, 0): D}, M - 1, N - D)
    res = []
    for ty in out:
        nb = tuple(sorted(k for k, _ in ty)); cn = Counter(nb); labs = Counter()
        for k, t in ty: labs[tuple(sorted(t + (D,)))] += 1
        two = [(x, y, cn[x] * cn[y] if x < y else cn[x] * (cn[x] - 1) // 2) for x in cn for y in cn if x <= y]
        three = Counter()
        if side == 0:
            for x in cn: three[D, x] += cn[x]                    # edges at the root
            for i, (k, t) in enumerate(ty):                      # paths  other row - column i - root - column j
                for j, (k2, _) in enumerate(ty):
                    if i != j:
                        for d in t: three[d, k2] += 1
        res.append((ty, nb, tuple(labs.items()), [z for z in two if z[2]], tuple(three.items())))
    return res

@lru_cache(maxsize=None)
def star_types(side, D, oth):
    c = G['c']; q = c.need[1] if side == 0 else c.needT[1]; room = (c.m if side == 0 else c.n) - 1; av = dict(oth); out = []
    ds = [d for d in sorted(av) if d >= 1]
    def rec(i, t, met, r):
        if len(t) == D: out.append(tuple(t)); return
        for j in range(i, len(ds)):
            d = ds[j]
            if (d - 1) * (D - len(t)) > r: break
            if t.count(d) < av[d] and met + d - 1 >= q[len(t) + 1]: rec(j, t + [d], met + d - 1, r - d + 1)
    if D >= q[0]: rec(0, [], D, room)
    return [(t, Counter(t)) for t in out]

# ---------------------------------------------------------------- certificates
tup = lambda x: tuple(map(tup, x)) if isinstance(x, list) else x
class Reject(Exception): pass

def read_y(y):
    d = {}
    for k, v in y:
        k = tup(k)
        if type(v) is not int or k in d: raise Reject('malformed vector')
        d[k] = v
    return d

def rhs(y, CR, CC, c, kind):
    """y.rhs; every key must be a true (in)equality, inequalities ('two','three', both '<=') need y >= 0"""
    S = 0; cl = (CR, CC)
    for k, v in y.items():
        if k[0] == 'lab': continue                               # 0 = edges with this label from the rows - from the columns
        if k[0] == 'cnt':
            if k[2] not in cl[k[1]]: raise Reject('unknown class')
            S += v * cl[k[1]][k[2]]; continue
        if v < 0: raise Reject('negative multiplier on an inequality')
        if k[0] == 'two':
            _, s, x, z = k; q = cl[s] if kind == 'nbhd' else cl[1 - s]
            S += v * (q[x] * q[z] if x < z else q[x] * (q[x] - 1) // 2)
            if x > z: raise Reject('order')
        elif k[0] == 'three' and kind == 'nbhd': S += v * CR[k[1]] * CC[k[2]]
        elif k[0] == 'three': S += v * cl[1 - k[1]][k[2]] * ((c.m, c.n)[k[1]] + k[2] * (k[2] - 2))
        else: raise Reject('unknown key')
    return S

def full_value(y, side, D, rec):
    _, nb, labs, two, three = rec; v = y.get(('cnt', side, D), 0)
    for l, x in labs: v += x * y.get(('lab', (nb, l)), 0) if side == 0 else -x * y.get(('lab', (l, nb)), 0)
    for a, b, x in two: v += x * y.get(('two', 1 - side, a, b), 0)
    for (a, b), x in three: v += x * y.get(('three', a, b), 0)
    return v

def star_value(y, side, D, t, cn):
    v = y.get(('cnt', side, D), 0); far = sum(d - 1 for d in t)
    for d, x in cn.items():
        v += (x if side == 0 else -x) * y.get(('lab', (D, d) if side == 0 else (d, D)), 0) + x * far * y.get(('three', side, d), 0)
        for g, z in cn.items():
            if d <= g: v += (x * z if d < g else x * (x - 1) // 2) * y.get(('two', side, d, g), 0)
    return v

def check(job):
    r, col, y, steps, dead, kind = job; c = G['c']; CR, CC = Counter(r), Counter(col); used = set(); n = 0
    try:
        if kind == 'star':
            if steps: raise Reject('steps in a star certificate')
            y = read_y(y)
            if rhs(y, CR, CC, c, kind) >= 0: raise Reject('y.rhs >= 0')
            for side, own, oth in ((0, CR, CC), (1, CC, CR)):
                for D in own:
                    for t, cn in star_types(side, D, tuple((k, min(oth[k], D)) for k in sorted(oth))):
                        n += 1
                        if star_value(y, side, D, t, cn) < 0: raise Reject('negative star %s' % ((side, D, t),))
            return r, col, kind, 'ok', n, 0, []
        T = {}
        for side, own, oth in ((0, CR, CC), (1, CC, CR)):
            for D in own:
                o = tuple((d, own[d] - (d == D)) for d in sorted(own)); k = tuple((k, min(oth[k], D)) for k in sorted(oth))
                for rec in full_types(side, D, o, k): T[side, D, rec[0]] = rec
        n = len(T); killed = set()
        for st in list(steps) + [None]:
            v = read_y(st[3] if st else y); total = rhs(v, CR, CC, c, kind)
            if st:                                               # suppose there is a vertex of this type; the others are x >= 0
                t = ({'row': 0, 'col': 1}[st[0]], st[1], parse(st[2]))
                if t not in T: raise Reject('step on an unlisted type')
                total -= full_value(v, t[0], t[1], T[t])
            if total >= 0: raise Reject('y.rhs >= 0')
            for key, rec in T.items():
                if key not in killed and full_value(v, key[0], key[1], rec) < 0:
                    if key not in dead: raise Reject('negative live type %s' % (key,))
                    used.add(key)
            if st: killed.add(t)
        return r, col, kind, 'ok', n, len(steps), sorted(used)
    except (Reject, KeyError, IndexError, TypeError, ValueError) as x: return r, col, kind, 'REJECT %s %s' % (type(x).__name__, x), n, 0, []

def parse(s):
    return tuple(sorted((int(p.split(':')[0]), tuple(sorted(int(x) for x in p.split(':')[1].split('.') if x))) for p in s.split()))

def lines(path): return [json.loads(l) for l in open(path) if l.strip()] if os.path.exists(path) else []

def load(c, d, tag):
    dead = {}; P = []
    for l in open('%s/pairs_%s.txt' % (d, tag)):
        a, b = l.split('|'); f = lambda s: tuple(sorted(Counter(ast.literal_eval(s[s.index('{'):s.index('}') + 1])).elements())); P.append((f(a), f(b)))
    for r in csv.DictReader(open('%s/ad_%s.csv' % (d, tag))):
        if r['verdict'] == 's VERIFIED UNSAT': dead.setdefault(int(r['pair']), set()).add(({'row': 0, 'col': 1}[r['side']], int(r['D']), parse(r['type'])))
    J = []
    for z in lines('%s/pairfar_%s.jsonl' % (d, tag)): J.append((tuple(sorted(z[0])), tuple(sorted(z[1])), z[2], [], set(), z[3] if len(z) > 3 else 'nbhd'))
    for z in lines('%s/farkas_%s.jsonl' % (d, tag)):
        k = (tuple(sorted(z['R'])), tuple(sorted(z['C'])))
        if P[z['pair']] != k: sys.exit('pair number %d does not match pairs file' % z['pair'])
        J.append(k + (z['y'], z.get('steps', []), dead.get(z['pair'], set()), 'nbhd'))
    return J

# ---------------------------------------------------------------- independent CNF for one root type
class Cnf:
    """literals are ints, constants are True/False"""
    def __init__(s): s.nv = 0; s.cl = []
    def new(s): s.nv += 1; return s.nv
    def add(s, *L):
        o = []
        for l in L:
            if l is True: return
            if l is not False: o.append(l)
        s.cl.append(o)
    @staticmethod
    def no(l): return (not l) if isinstance(l, bool) else -l
    def counter(s, L, cap):
        """c[q] <-> at least q of L are true, q = 0..cap"""
        c = [True] + [False] * cap
        for l in L:
            d = [True]
            for q in range(1, cap + 1):
                a, b = c[q], c[q - 1]                            # new = a or (l and b)
                if l is False or b is False: d.append(a); continue
                if l is True: d.append(b); continue              # b is implied by a
                if a is True: d.append(True); continue
                v = s.new(); s.add(s.no(a), v); s.add(-l, s.no(b), v); s.add(-v, a, l); s.add(-v, a, b); d.append(v)
            c = d
        return c
    def exactly(s, L, k):
        c = s.counter(L, k + 1); s.add(c[k]); s.add(s.no(c[k + 1]))

def encode(R, C, D, ty, need=None, branch=False, greatest=False):
    """bipartite girth >= 8, row degrees R, column degrees C, and row 0 has type ty.  Row 0 lies on columns 0..D-1; the other rows of these columns come
    next, then the other columns of those rows, all distinct by girth >= 8.  The whole matrix is written down with constants where the type fixes it,
    then all C4/C6/degree clauses are produced uniformly.  Symmetry: remaining rows of equal degree, sibling columns and remaining columns are
    ordered so that the row-major 0/1 string is least (every adjacent swap maps solutions to solutions).  branch: also exchange two equal-degree rows on
    one root column with their columns, and two root columns of equal type with all that hangs from them; both preserve the constants.
    greatest: the mirror image (greatest string, remaining rows by descending degree)."""
    m, n = len(R), len(C); F = Cnf(); no = F.no; rest = Counter(R); rest[D] -= 1; deg = [D]; put = [set(range(D))]; free = D; groups = []
    for j, (k, t) in enumerate(ty):
        for d in t: deg.append(d); rest[d] -= 1; put.append({j} | set(range(free, free + d - 1))); groups.append((free, free + d - 1)); free += d - 1
    assert free <= n and min(rest.values()) >= 0
    f = len(deg); deg += sorted(rest.elements(), reverse=greatest); groups.append((free, n)); assert len(deg) == m and sorted(deg) == sorted(R)
    X = [[(z in put[i]) if i < f else (False if z < D else F.new()) for z in range(n)] for i in range(m)]
    N = {}                                                       # N[a,b] is implied by "rows a,b share a column"
    for a, b in combinations(range(m), 2):
        ps = [z for z in range(n) if X[a][z] is not False and X[b][z] is not False]
        if any(X[a][z] is True and X[b][z] is True for z in ps): v = True
        elif not ps: v = False
        else:
            v = F.new()
            for z in ps: F.add(no(X[a][z]), no(X[b][z]), v)
        N[a, b] = N[b, a] = v
        for z, w in combinations(ps, 2): F.add(no(X[a][z]), no(X[b][z]), no(X[a][w]), no(X[b][w]))
    for u, v in combinations(range(m), 2):
        for w in range(m):
            if w != u and w != v and N[u, w] is not False and N[v, w] is not False:
                for z in range(n): F.add(no(X[u][z]), no(X[v][z]), X[w][z], no(N[u, w]), no(N[v, w]))
    for i in range(f, m): F.exactly(X[i], deg[i])
    top = max(C); ge = [F.counter([X[i][z] for i in range(m)], top + 1) for z in range(n)]
    for z in range(n): F.add(no(ge[z][top + 1])); F.add(ge[z][min(C)])
    for j, (k, _) in enumerate(ty): F.add(ge[j][k]); F.add(no(ge[j][k + 1]))
    for q in range(min(C) + 1, top + 1): F.exactly([ge[z][q] for z in range(n)], sum(1 for x in C if x >= q))
    if need:                                                     # optional: a column with s <= 3 of its rows meets >= need[s][1] edges
        for z in range(D, n):
            for s in (1, 2, 3):
                for A in combinations([i for i in range(m) if X[i][z] is not False], s):
                    lack = need[s][1] - sum(deg[i] - 1 for i in A)
                    if lack > min(C): F.add(*[no(X[i][z]) for i in A], ge[z][lack] if lack <= top else False)
    def leq(a, b):                                               # 0/1 strings a <= b
        e = True
        if greatest: a, b = b, a
        for x, y in zip(a, b):
            F.add(no(e), no(x), y); g = F.new(); F.add(no(e), no(x), no(y), g); F.add(no(e), x, y, g); e = g
    for i in range(f, m - 1):
        if deg[i] == deg[i + 1]: leq(X[i], X[i + 1])
    for lo, hi in groups:
        for z in range(lo, hi - 1): leq([X[i][z] for i in range(f, m)], [X[i][z + 1] for i in range(f, m)])
    if branch:
        def blocks(a, b): leq([X[i][z] for i in range(f, m) for z in a], [X[i][z] for i in range(f, m) for z in b])
        g = 0; hang = []                                         # groups[g] = the column interval of fixed row g + 1
        for k, t in ty:
            for x in range(len(t) - 1):
                if t[x] == t[x + 1] > 1: blocks(range(*groups[g + x]), range(*groups[g + x + 1]))
            hang.append(range(groups[g][0], groups[g + len(t) - 1][1]) if t else range(0)); g += len(t)
        for j in range(D - 1):
            if ty[j] == ty[j + 1] and hang[j]: blocks(hang[j], hang[j + 1])
    return F

def sat(a, c, used, d):
    work = a.tmp or os.environ.get('TMPDIR', '/tmp'); p = '%s/ref_%d.cnf' % (work, os.getpid()); bad = 0
    for i, (r, col, (side, D, ty)) in enumerate(used):
        if a.rows and i not in a.rows: continue
        R, C, q = (r, col, c.need) if side == 0 else (col, r, c.needT); F = encode(R, C, D, ty, q if a.cuts else None, a.branch, a.greatest)
        with open(p, 'w') as o: o.write('p cnf %d %d\n' % (F.nv, len(F.cl)) + ''.join(' '.join(map(str, x + [0])) + '\n' for x in F.cl))
        t = time.time(); rc = subprocess.run([a.cadical, '-q', '-n', '-t', str(a.timeout), p], stdout=subprocess.DEVNULL).returncode; bad += rc != 20
        print(i, ['row', 'col'][side], D, ty, dict(Counter(r)), {20: 'UNSAT', 10: 'SAT'}.get(rc, 'UNKNOWN'), '%.1f s' % (time.time() - t), flush=True)
    if os.path.exists(p): os.remove(p)
    print('not refuted:', bad)

def init(c): G['c'] = c
if __name__ == '__main__':
    h = os.path.dirname(os.path.abspath(__file__)); ap = argparse.ArgumentParser(); [ap.add_argument(x, type=int) for x in 'mne']
    ap.add_argument('--jobs', type=int, default=1); ap.add_argument('--dir', default=h); ap.add_argument('--sat', action='store_true'); ap.add_argument('--timeout', type=int, default=100)
    ap.add_argument('--rows', type=lambda s: set(map(int, s.split(',')))); ap.add_argument('--cuts', action='store_true'); ap.add_argument('--weak', action='store_true'); ap.add_argument('--branch', action='store_true'); ap.add_argument('--greatest', action='store_true'); ap.add_argument('--tmp')
    ap.add_argument('--cadical', default=h + '/../../f42-work/bin/cadical'); a = ap.parse_args(); t0 = time.time()
    c = Cell(a.m, a.n, a.e, a.dir); init(c); P = degree_pairs(c); J = load(c, a.dir, '%d_%d_%d' % (a.m, a.n, a.e))
    print('(%d,%d) e=%d: %d hypotheses, %d degree pairs, %d certificates' % (a.m, a.n, a.e, len(c.hyp), len(P), len(J)), flush=True)
    if a.sat: J = [j for j in J if j[4]]
    if a.weak: c.need = [[-9**9] * len(r) for r in c.need]; c.needT = [[-9**9] * len(r) for r in c.needT]
    with Pool(a.jobs, init, (c,)) as p: Z = p.map(check, sorted(J, key=lambda j: j[:2]), chunksize=16)
    ok = {z[:2] for z in Z if z[3] == 'ok'}; bad = [z for z in Z if z[3] != 'ok']; used = [(z[0], z[1], u) for z in Z for u in z[6]]
    if a.sat: sat(a, c, used, a.dir); sys.exit()
    miss = [q for q in P if q not in ok]
    print('accepted %d (%s), rejected %d, types/stars evaluated %d, LP steps %d, ledger types used %d of %d, pairs without accepted certificate %d, %.0f s' % (
        len(Z) - len(bad), dict(Counter(z[2] for z in Z)), len(bad), sum(z[4] for z in Z), sum(z[5] for z in Z), len(used), sum(len(j[4]) for j in J), len(miss), time.time() - t0))
    for z in bad[:8]: print('  REJECTED', z[:4])
    for q in miss[:8]: print('  NOT COVERED', [dict(Counter(x)) for x in q])
    print('REFEREE PASS (given the ledger)' if not bad and not miss else 'REFEREE FAIL')
