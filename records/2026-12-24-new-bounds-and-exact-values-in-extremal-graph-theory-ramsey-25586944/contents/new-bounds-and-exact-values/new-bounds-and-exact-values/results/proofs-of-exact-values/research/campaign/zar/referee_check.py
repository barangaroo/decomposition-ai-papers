#!/usr/bin/env python3
"""Independent referee checker (does not import or copy check.py / gen_*.py).
Usage: referee_check.py [zar_dir].  Needs ortools only for the CP-SAT cross-check of the survivor."""
import json, os, sys
from collections import defaultdict
from functools import lru_cache
Z = sys.argv[1] if len(sys.argv) > 1 else os.path.dirname(os.path.abspath(__file__))
R = os.path.join(Z, '../../results/zarankiewicz-rect/certs')

def die(m): sys.exit('REFEREE FAIL: ' + m)

# ---- column sequences -------------------------------------------------------
def profiles(P, L, e):
    """Multiplicity recursion over the size k = P..0. A branch dies only if the DP table below
    says no completion exists, so no convexity bound is used."""
    cap = P * (P - 1) // 2
    @lru_cache(None)
    def minpairs(k, l, s):
        """least sum of C(d,2) over l sizes in 0..k with sum s (None if impossible)"""
        if k == 0: return 0 if s == 0 else None
        best = None
        for n in range(min(l, s // k) + 1):
            r = minpairs(k - 1, l - n, s - n * k)
            if r is not None:
                v = r + n * k * (k - 1) // 2
                if best is None or v < best: best = v
        return best
    out = []
    def rec(k, l, s, c, acc):
        if k == 0:
            if s == 0: out.append(tuple(acc + ([(0, l)] if l else [])))
            return
        for n in range(min(l, s // k) + 1):
            c2 = c - n * k * (k - 1) // 2
            if c2 < 0: break
            m = minpairs(k - 1, l - n, s - n * k)
            if m is None or m > c2: continue
            rec(k - 1, l - n, s - n * k, c2, acc + ([(k, n)] if n else []))
    rec(P, L, e, cap, [])
    return out

def dp_count(P, L, e):
    """Forward knapsack count of the same multisets; no pruning except the pair cap."""
    cap = P * (P - 1) // 2
    st = {(0, 0, 0): 1}
    for k in range(P + 1):
        nx = defaultdict(int)
        for (l, s, c), w in st.items():
            n = 0
            while l + n <= L and s + n * k <= e and c + n * k * (k - 1) // 2 <= cap:
                nx[l + n, s + n * k, c + n * k * (k - 1) // 2] += w; n += 1
        st = nx
    return sum(w for (l, s, c), w in st.items() if l == L and s == e)

# ---- types and functionals --------------------------------------------------
def types(prof, P):
    """Every t with 0<=t_i<=n_i and sum t_i(k_i-1)<=P-1 (sizes 0: t_i=0)."""
    res = [((), 0)]
    for k, n in prof:
        res = [(t + (a,), u + a * max(k - 1, 0)) for t, u in res for a in range((n if k else 0) + 1)
               if u + a * max(k - 1, 0) <= P - 1]
    return [t for t, _ in res]

def expand(w, K):
    """w -> (beta, gamma, delta matrix). Cross terms are ordered (0,1),(0,2),(1,2),(0,3),..."""
    if len(w) != 2 * K + K * (K - 1) // 2: die('length')
    if any(type(x) is not int for x in w): die('non-integer')
    b, g, rest = w[:K], w[K:2 * K], list(w[2 * K:])
    d = {}
    for j in range(K):
        for i in range(j): d[i, j] = rest.pop(0)
    if min(list(g) + list(d.values())) < 0: die('negative multiplier')
    return b, g, d

def evalF(a, W, t):
    b, g, d = W
    return a + sum(x * y for x, y in zip(b, t)) + sum(x * y * (y - 1) // 2 for x, y in zip(g, t)) \
        + sum(v * t[i] * t[j] for (i, j), v in d.items())

def total(a, W, prof, P):
    b, g, d = W; n = [m for _, m in prof]
    return a * P + sum(x * k * m for x, (k, m) in zip(b, prof)) + sum(x * m * (m - 1) // 2 for x, m in zip(g, n)) \
        + sum(v * n[i] * n[j] for (i, j), v in d.items())

def cell(P, L, e, fn):
    pr = profiles(P, L, e); c = dp_count(P, L, e)
    if len(set(pr)) != len(pr) or len(pr) != c: die('enumeration mismatch')
    for p in pr:
        if sum(n for _, n in p) != L or sum(k * n for k, n in p) != e: die('profile')
    C = {}
    for line in open(os.path.join(Z, fn)):
        r = json.loads(line); key = tuple(tuple(x) for x in r['seq'])
        if key in C: die('duplicate certificate')
        C[key] = r
    if set(C) - set(pr): die('certificate for unknown sequence')
    nt = 0; worst = None
    for p in pr:
        if p not in C: continue
        r = C[p]; a = r['alpha']; W = expand(r['w'], len(p))
        if type(a) is not int: die('alpha')
        T = types(p, P); nt += len(T)
        if min(evalF(a, W, t) for t in T) < 0: die('F<0 at %s' % (p,))
        tot = total(a, W, p, P)
        if tot >= 0 or tot != r['total']: die('total at %s' % (p,))
        worst = tot if worst is None else max(worst, tot)
    left = [p for p in pr if p not in C]
    print(f'({P},{L}) e={e}: recursion {len(pr)} = DP {c}; refuted {len(C)}; {nt} inequalities; largest total {worst}; left {left};',
          'max column size', max(p[0][0] for p in pr), 'min', min(p[-1][0] for p in pr))
    return left

# ---- survivor ---------------------------------------------------------------
PROF = ((6, 3), (5, 16), (4, 6))
RHS = (23, 18, 80, 24, 3, 120, 15, 48, 18, 96)   # rows, sums, pair caps 66 55 44, cross caps 65 64 54
def col(t):
    a, b, c = t
    return (1, a, b, c, a*(a-1)//2, b*(b-1)//2, c*(c-1)//2, a*b, a*c, b*c)

def survivor_cpsat():
    from ortools.sat.python import cp_model
    T = types(PROF, 23); m = cp_model.CpModel()
    x = [m.NewIntVar(0, 23, str(t)) for t in T]; V = [col(t) for t in T]
    for i in range(10):
        ex = sum(v[i] * y for v, y in zip(V, x))
        m.Add(ex == RHS[i]) if i < 4 else m.Add(ex <= RHS[i])
    S = set()
    class CB(cp_model.CpSolverSolutionCallback):
        def on_solution_callback(s): S.add(tuple(sorted((t, s.Value(y)) for t, y in zip(T, x) if s.Value(y))))
    s = cp_model.CpSolver(); s.parameters.enumerate_all_solutions = True; s.parameters.num_workers = 1
    s.parameters.max_time_in_seconds = 50
    st = s.Solve(m, CB())
    if s.StatusName(st) != 'OPTIMAL': die('CP-SAT not complete: ' + s.StatusName(st))
    return S

def survivor_dfs():
    """Exhaustive exact integer search over all types. Pruning uses only elementary integer facts:
    residual equalities/caps, and least possible pair counts for the residual rows (convexity),
    computed exactly by a backward DP on (rows, s6, s5, s4) for a few fixed non-negative weightings."""
    T = types(PROF, 23)
    # weights (g66,g55,g44,d65,d64,d54): any non-negative choice is valid
    WS = [(1,1,1,1,1,1), (0,1,0,0,0,0), (0,0,1,0,0,0), (1,0,0,0,0,0), (1,1,0,1,0,0), (0,1,1,0,0,1), (1,0,1,0,1,0),
          (6,1,1,1,1,1), (2,1,2,1,2,1), (2,1,1,2,1,1), (3,2,1,2,2,1), (7,1,0,2,2,0), (7,1,2,2,4,1)]
    cost = {t: [sum(w * c for w, c in zip(W, col(t)[4:])) for W in WS] for t in T}
    import numpy as np
    INF = 10**6
    # best[j][n] = array over (s6,s5,s4,weight): least weighted pair count using n rows of types T[j:]
    T.sort(key=lambda t: (22 - 5*t[0] - 4*t[1] - 3*t[2]), reverse=True)
    cur = np.full((24, 19, 81, 25, len(WS)), INF, dtype=np.int32); cur[0, 0, 0, 0, :] = 0
    best = [None] * (len(T) + 1); best[len(T)] = cur
    for j in range(len(T) - 1, -1, -1):
        a, b, c = T[j]; new = best[j + 1].copy(); add = np.array(cost[T[j]], dtype=np.int32)
        for n in range(1, 24):
            np.minimum(new[n, a:, b:, c:], new[n - 1, :19 - a, :81 - b, :25 - c] + add, out=new[n, a:, b:, c:])
        best[j] = new
    W = np.array(WS); sols = set(); nodes = 0
    level = {RHS: [()]}
    for j, t in enumerate(T):               # breadth-first with merged residual states
        nx = defaultdict(list); v = col(t)
        for r, paths in level.items():
            x = 0; q = r
            while min(q) >= 0:
                nodes += 1
                lb = best[j + 1][q[0], q[1], q[2], q[3]]
                if (lb <= W @ np.array(q[4:])).all():
                    nx[q] += [p + ((t, x),) if x else p for p in paths]
                x += 1; q = tuple(y - z for y, z in zip(q, v))
        level = nx
    for r, paths in level.items():
        if r[:4] == (0, 0, 0, 0): sols |= {tuple(sorted(p)) for p in paths}
    return sols, nodes

def survivor():
    A = survivor_cpsat(); B, nodes = survivor_dfs()
    print('survivor: CP-SAT', len(A), 'solutions; exact search', len(B), 'solutions,', nodes, 'nodes; equal:', A == B)
    if A != B: die('survivor solution sets differ')
    for s in sorted(B):
        dbl = [(t, n) for t, n in s if t[0] == 2]
        if any(t[0] > 2 for t, _ in s) or sum(n for _, n in dbl) != 3: die('double rows')
        D = sum(t[2] * n for t, n in dbl)
        single = [t for t, _ in s if t[0] == 1 and t[2] >= 2]
        if not (D > 6 or (D == 6 and single)): die('solution survives: %s' % (s,))
        print('   D =', D, dict(s), '' if D > 6 else 'killed by row %s' % (single[0],))

# ---- witnesses --------------------------------------------------------------
def read_g6(path):
    raw = open(path, 'rb').read().strip()
    if raw.startswith(b'>>graph6<<'): raw = raw[10:]
    v = [c - 63 for c in raw]; 
    if v[0] == 63: n = v[1] * 4096 + v[2] * 64 + v[3]; v = v[4:]
    else: n = v[0]; v = v[1:]
    if len(v) != (n * (n - 1) // 2 + 5) // 6: die('g6 length')
    M = [0] * n; pos = 0
    for j in range(n):
        for i in range(j):
            if v[pos // 6] >> (5 - pos % 6) & 1: M[i] |= 1 << j; M[j] |= 1 << i
            pos += 1
    return n, M

def bip(M):
    """two-colouring; returns list of (side0, side1) per component"""
    seen = {}; comps = []
    for r in range(len(M)):
        if r in seen: continue
        seen[r] = 0; q = [r]
        for u in q:
            for v in range(len(M)):
                if M[u] >> v & 1:
                    if v not in seen: seen[v] = 1 - seen[u]; q.append(v)
                    elif seen[v] == seen[u]: die('odd cycle')
        comps.append(([u for u in q if seen[u] == 0], [u for u in q if seen[u] == 1]))
    return comps

def witness(m, n, e):
    N, M = read_g6(os.path.join(R, f'z22_m{m}_n{n}_e{e}.g6')); comps = bip(M)
    if len(comps) != 1: die('witness disconnected')
    A, B = comps[0]
    if N != m + n or sorted((len(A), len(B))) != [m, n]: die('parts')
    if sum(bin(M[u]).count('1') for u in A) != e: die('edges')
    if any(bin(M[u] & M[v]).count('1') > 1 for S in (A, B) for u in S for v in S if u < v): die('C4')
    print(f'witness {m}x{n}: {e} ones, C4-free')

def sanity():
    """Every inequality used in the proof holds for the real graphs in certs (both orientations)."""
    k = 0
    for f in sorted(os.listdir(R)):
        if not f.endswith('.g6'): continue
        N, M = read_g6(os.path.join(R, f)); cs = bip(M)
        A = sum((c[0] for c in cs), []); B = sum((c[1] for c in cs), [])
        for rows, cols in ((A, B), (B, A)):
            d = {c: bin(M[c]).count('1') for c in cols}; ks = sorted(set(d.values()), reverse=True)
            prof = tuple((q, sum(1 for c in cols if d[c] == q)) for q in ks); T = set(types(prof, len(rows)))
            ts = [tuple(sum(1 for c in cols if d[c] == q and M[r] >> c & 1) for q in ks) for r in rows]
            if any(t not in T for t in ts): die('sanity domain ' + f)
            for i, (q, n) in enumerate(prof):
                if sum(t[i] for t in ts) != q * n or sum(t[i]*(t[i]-1)//2 for t in ts) > n*(n-1)//2: die('sanity')
                for j in range(i):
                    if sum(t[i] * t[j] for t in ts) > n * prof[j][1]: die('sanity cross')
            k += 1
    print('sanity: constraints hold for', k, 'oriented known graphs')

if __name__ == '__main__':
    witness(23, 25, 121); witness(24, 26, 129); sanity()
    if cell(24, 26, 130, 'farkas_24_26_130.jsonl'): die('24,26 left')
    if cell(23, 25, 122, 'farkas_23_25_122.jsonl') != [PROF]: die('23,25 left')
    survivor()
    print('REFEREE PASS')
