"""Referee's own graph test. graphs.py SEED COUNT [MUTATION]
Real girth>=8 graphs -> own canonical labelling (Lemma 3 root, Lemma 5 hill climb) -> case must be in the referee's
list conditions and in shapes.py's; their CNF must accept the labelled graph (all x fixed)."""
import sys, random, glob, re, os, collections
sys.path.insert(0, sys.argv[4] if len(sys.argv) > 4 else '/home/user/decomposition.ai/research/campaign/g8-m26-29'); sys.dont_write_bytecode = True
import encode_root as er, shapes as sh, ref_enum as R
from pysat.solvers import Solver
CERT = sorted(glob.glob('/home/user/decomposition.ai/research/results/bipartite-girth8-rect/certs/*.g6'))

def load(f):
    s = open(f).read().split()[0]; n = ord(s[0]) - 63; assert n < 63
    b = ''.join(format(ord(c) - 63, '06b') for c in s[1:]); A = [set() for _ in range(n)]; i = 0
    for v in range(n):
        for u in range(v):
            if b[i] == '1': A[u].add(v); A[v].add(u)
            i += 1
    M = int(re.search(r'_m(\d+)_', f)[1]); parts = []; col = {}
    for s0 in range(n):
        if s0 in col: continue
        col[s0] = 0; st = [s0]; c = ([s0], [])
        while st:
            v = st.pop()
            for u in A[v]:
                if u not in col: col[u] = 1 - col[v]; c[col[u]].append(u); st.append(u)
                assert col[u] != col[v]
        parts.append(c)
    reach = {0: []}
    for c in parts:                      # choose sides so that one side has M vertices
        new = {}
        for k, L in reach.items():
            for z in (0, 1): new.setdefault(k + len(c[z]), L + c[z])
        reach = new
    X = reach[M]; return X, [v for v in range(n) if v not in set(X)], A

def close(Ar, Ac, a, j):
    """would edge a-j make a cycle of length <= 6, i.e. is j within distance 5 of a?"""
    S, seen = {a}, {a}
    for step in range(3):
        C = set().union(*(Ar[r] for r in S)) if S else set()
        if j in C: return True
        S = (set().union(*(Ac[c] for c in C)) if C else set()) - seen; seen |= S
    return False

def girth8(Ar, Ac):
    for a in range(len(Ar)):
        for j in list(Ar[a]):
            Ar[a].discard(j); Ac[j].discard(a); bad = close(Ar, Ac, a, j); Ar[a].add(j); Ac[j].add(a)
            if bad: return False
    return True

def sample(rng, big):
    f = rng.choice([c for c in CERT if int(re.search(r'_m(\d+)_', c)[1]) >= (24 if big else 15)])
    X, Y, A = load(f)
    if rng.random() < .5: X, Y = Y, X
    X = rng.sample(X, len(X) - rng.choice((0, 0, 1, 2, 3))); Y = rng.sample(Y, len(Y) - rng.choice((0, 0, 1, 2, 3)))
    yi = {v: i for i, v in enumerate(Y)}
    Ar = [{yi[u] for u in A[x] if u in yi} for x in X]; Ac = [set() for _ in Y]
    for a, s in enumerate(Ar):
        for j in s: Ac[j].add(a)
    E = [(a, j) for a, s in enumerate(Ar) for j in s]
    for a, j in rng.sample(E, rng.choice((0, 0, 1, 2, 4, len(E)//10, len(E)//4))): Ar[a].discard(j); Ac[j].discard(a)
    if rng.random() < .6:                # greedy random re-completion gives graphs unlike the certificates
        P = [(a, j) for a in range(len(X)) for j in range(len(Y)) if j not in Ar[a]]; rng.shuffle(P)
        for a, j in P:
            if not close(Ar, Ac, a, j): Ar[a].add(j); Ac[j].add(a)
    want = (rng.random() < .5, rng.random() < .6)    # allow a degree-2 row / column?
    RR, CC = set(range(len(X))), set(range(len(Y)))
    while True:
        lr = sorted((len(Ar[a] & CC), a) for a in RR if len(Ar[a] & CC) < 3); lc = sorted((len(Ac[j] & RR), j) for j in CC if len(Ac[j] & RR) < 3)
        if lr and (len(lr) > want[0] or lr[0][0] < 2): RR.discard(lr[0][1]); continue
        if lc and (len(lc) > want[1] or lc[0][0] < 2): CC.discard(lc[0][1]); continue
        break
    ci = {j: i for i, j in enumerate(sorted(CC))}
    rows = [{ci[j] for j in Ar[a] & CC} for a in sorted(RR)]
    return rows, len(CC)

def canon(rows, n, rng, order=True, tie='small'):
    m = len(rows); cols = [{a for a in range(m) if j in rows[a]} for j in range(n)]
    def w(j):                            # by BFS: rows at distance exactly 3
        near = {c for a in cols[j] for c in rows[a]} - {j}
        return len(set().union(*(cols[c] for c in near)) - cols[j]) if near else 0
    W = [w(j) for j in range(n)]; best = max(W); cand = [j for j in range(n) if W[j] == best]
    root = rng.choice([j for j in cand if len(cols[j]) == min(len(cols[c]) for c in cand)])
    tree = []
    for a in rng.sample(sorted(cols[root]), len(cols[root])):
        ch = [(c, rng.sample(sorted(cols[c] - {a}), len(cols[c]) - 1)) for c in rng.sample(sorted(rows[a] - {root}), len(rows[a]) - 1)]
        ch.sort(key=lambda t: -len(t[1])); tree.append([a, ch])
    tree.sort(key=lambda t: [len(l) + 1 for _, l in t[1]], reverse=True)
    inball = set(cols[root]) | {r for _, ch in tree for _, l in ch for r in l}
    rest = rng.sample([a for a in range(m) if a not in inball], m - len(inball))
    kids = {c for _, ch in tree for c, _ in ch}
    free = [j for j in range(n) if j != root and j not in kids]; rng.shuffle(free); free.sort(key=lambda j: -len(cols[j]))
    ro = lambda: [t[0] for t in tree] + [r for _, ch in tree for _, l in ch for r in l] + rest
    key = lambda: [j in rows[a] for a in ro() for j in free]
    sz = lambda t: [len(l) for _, l in t[1]]
    while order:
        k0 = key(); moved = False
        lists = [(tree, lambda x, y: sz(x) == sz(y)), (rest, lambda x, y: True), (free, lambda x, y: len(cols[x]) == len(cols[y]))]
        for t in tree:
            lists.append((t[1], lambda x, y: len(x[1]) == len(y[1]))); lists += [(l, lambda x, y: True) for _, l in t[1]]
        for L, same in lists:
            for i in range(len(L) - 1):
                if same(L[i], L[i+1]):
                    L[i], L[i+1] = L[i+1], L[i]
                    k = key()
                    if k > k0: k0 = k; moved = True
                    else: L[i], L[i+1] = L[i+1], L[i]
        if not moved: break
    shape = tuple(tuple(len(l) + 1 for _, l in ch) for _, ch in tree)
    return shape, tuple(len(cols[j]) for j in free), ro(), [root] + [c for _, ch in tree for c, _ in ch] + free, len(cand)

def accepts(rows, n, job, shape, sizes, ro, co, order):
    m = len(rows)
    try: enc, x = er.build(*job, shape, sizes, order=order)
    except AssertionError: return False
    with Solver('cadical153', bootstrap_with=er.girth_part(m, n)[0]) as s:
        s.append_formula(enc.cl)
        return s.solve(assumptions=[x[i][j] if co[j] in rows[ro[i]] else -x[i][j] for i in range(m) for j in range(n)])

def main():
    seed, count = int(sys.argv[1]), int(sys.argv[2]); rng = random.Random(seed); st = collections.Counter(); dims = collections.Counter(); fails = collections.Counter(); ns = 0
    while ns < count:
        rows, n = sample(rng, rng.random() < .4); m = len(rows)
        if m < 12 or n < 12: continue
        cols = [{a for a in range(m) if j in rows[a]} for j in range(n)]; assert girth8([set(r) for r in rows], [set(c) for c in cols])
        lr, lc = sum(len(r) == 2 for r in rows), sum(len(c) == 2 for c in cols)
        r2, c2 = max(lr, rng.random() < .15), max(lc, rng.random() < .3); r2, c2 = int(r2), int(c2)
        E = sum(map(len, rows)); job = (m, n, E, r2, c2); ns += 1
        shape, sizes, ro, co, ties = canon(rows, n, rng)
        mine = R.in_list(m, n, E, r2, c2, shape, sizes)
        b = sh.shape_base(m, n, E, r2, c2, shape); theirs = b is not None and sh.sizes_ok(m, n, r2, c2, shape, b, sizes)
        if m <= 28: theirs = theirs and shape in shapeset(m, n, r2, c2)
        if not mine: fails['referee list'] += 1; print('NOT IN REFEREE LIST', job, shape, sizes)
        if not theirs: fails['their list'] += 1
        a1 = accepts(rows, n, job, *canon(rows, n, rng, order=False)[:4], False); a2 = accepts(rows, n, job, shape, sizes, ro, co, True)
        if not a1: fails['cnf no order'] += 1
        if not a2: fails['cnf with order'] += 1
        st['actual deg2 r=%d c=%d; bounds r2=%d c2=%d' % (lr, lc, r2, c2)] += 1; st['w-ties'] += ties > 1; st['m,n>=24'] += min(m, n) >= 24
        kc = (m + 2*r2 + c2)//5; st['max column size = kc'] += max(map(len, cols)) == kc; st['disconnected-root ball full'] += len(shape) + sum(k-1 for t in shape for k in t) == m
        dims[m, n] += 1
    print('seed', seed, 'graphs', ns, 'sizes', len(dims), dict(st)); print('FAILURES', dict(fails))
_c = {}
def shapeset(*a):
    if a not in _c: _c[a] = set(sh.shapes(*a))
    return _c[a]
if __name__ == '__main__': main()
