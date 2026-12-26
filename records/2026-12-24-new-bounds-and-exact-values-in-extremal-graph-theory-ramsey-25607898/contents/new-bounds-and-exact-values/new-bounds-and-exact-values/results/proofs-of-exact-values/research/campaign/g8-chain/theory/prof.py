#!/usr/bin/env python3
"""Profile cover: which exact depth-2 neighbourhoods can a row of maximum w(r) have?  (see README.md, Lemmas 2-5)
w(r) = number of columns at distance 1 or 3 from row r."""
from functools import lru_cache
import time
import numpy as np
class Late(Exception): pass          # enumeration exceeded the caller's time budget: no list is returned
def balsq(s, n): q, r = divmod(s, n); return r * (q + 1) ** 2 + (n - r) * q * q
def partitions(x, parts, mx):
    """partitions of x into at most `parts` parts, each <= mx"""
    if x == 0: yield (); return
    if parts == 0 or mx == 0: return
    for p in range(min(x, mx), 0, -1):
        for rest in partitions(x - p, parts - 1, p): yield (p,) + rest
def dmax(M, N, a, b):
    D = 0
    while D < N and 1 + (D + 1) * (b - 1) <= M and (D + 1) * (1 + (b - 1) * (a - 1)) <= N: D += 1
    return D
def seqok(degs, need):
    """any j rows carry at least need[j] = K - U(M-j,N) edges: enough to check the j smallest (degs sorted increasingly)"""
    t = 0
    for j, d in enumerate(degs, 1):
        t += d
        if t < need[j]: return False
    return True
def balanced(total, k):
    if k == 0: return []
    q, r = divmod(total, k); return [q] * (k - r) + [q + 1] * r
@lru_cache(None)
def joint(N, b, Cm, t, smax, y, g):
    """J[s] = least value of sum_c [(t-1) L_c (d_c - 1) + L_c^2] over N columns with integers b <= d_c <= Cm, 0 <= L_c <= g d_c,
    sum d_c = bN + y, sum L_c = s; for s = 0..smax (INF if impossible)."""
    INF = 10 ** 9; T = np.full((smax + 1, y + 1), INF, dtype=np.int64); T[0, 0] = 0
    for _ in range(N):
        n = np.full_like(T, INF)
        for e in range(0, min(Cm - b, y) + 1):
            for l in range(0, min(g * (b + e), smax) + 1):
                c = (t - 1) * l * (b + e - 1) + l * l
                np.minimum(n[l:, e:], T[:smax + 1 - l, :y + 1 - e] + c, out=n[l:, e:])
        T = np.minimum(n, INF)
    return [int(v) for v in T[:, y]]
def degseqs(M, N, K, a, b, nr, nc, mode, deadline=None):
    """all row-degree multisets not excluded by counting, each with a proved lower bound W for max_r w(r) (Lemma 3).
    Returns list of (W, count vector), count vector c[d-a] = number of rows of degree d."""
    x = K - a * M; y = K - b * N; D = dmax(M, N, a, b); Cm = dmax(N, M, b, a)
    if x < 0 or y < 0 or D < a: return []
    if not seqok(balanced(K, N), nc) or not seqok(balanced(K, M), nr): return []      # balanced maximises every j-min-sum
    colsq = balsq(K, N); res = []
    cs = lambda d: max(d * (b - 1), nc[d] - d)                # lower bound for sum_{c~r}(d_c - 1), d = deg r
    def ball(d):                                              # lower bound for w(r), d = deg r (None: r cannot exist)
        best = None
        for n2 in range(max(cs(d), 0), M):
            w = d + max(n2 * (a - 1), nr[n2] - n2 if n2 else 0)
            if w <= N and (best is None or w < best): best = w
        return best
    B = {d: ball(d) for d in range(a, D + 1)}
    for lam in partitions(x, M, D - a):
        deg = [a + l for l in lam] + [a] * (M - len(lam))
        if deadline and time.time() > deadline: raise Late
        if not seqok(deg[::-1], nr): continue
        if any(B[d] is None for d in set(deg)): continue
        rsq = sum(d * d for d in deg)
        tot = max((b - 1) * (rsq - K) + (a - 1) * (colsq - K) - (a - 1) * (b - 1) * K, 0)
        if mode == 'w': W = max(-(-(K + tot) // M), max(B[d] for d in set(deg)))
        else: W = B[deg[0]]
        for t in range(a if mode == 'w' else max(a, deg[0] - 1), deg[0]):
            mu = [(d - t, d) for d in deg if d > t]; S = sum(u for u, d in mu); s = sum(u * d for u, d in mu)
            jt = joint(N, b, Cm, t, x * D, y, D - t)[s]
            if jt >= 10 ** 9: W = N + 1; break
            v = s + max((t - 1) * sum(u * cs(d) for u, d in mu) + balsq(s, N), jt) - sum(u * u * d for u, d in mu) - S * sum(t - d for d in deg if d < t)
            W = max(W, -(-v // S))
        if W <= N: res.append((W, tuple(deg.count(d) for d in range(a, D + 1))))
    return sorted(res)
def profiles(M, N, K, a, b, U, mode='w', deadline=None):
    """U(m,n): proved upper bound for ex(m,n).  Returns (wmin, list of profiles).  profile = tuple of branches,
    branch = non-increasing tuple of degrees of the other rows on that column; branches sorted non-increasingly."""
    nr = [0] + [K - U(M - j, N) for j in range(1, M + 1)]; nc = [0] + [K - U(M, N - j) for j in range(1, N + 1)]
    DS = degseqs(M, N, K, a, b, nr, nc, mode, deadline)
    if not DS: return None, []
    w0 = DS[0][0]
    Dm = dmax(M, N, a, b); Cm = dmax(N, M, b, a); out = []
    @lru_cache(None)
    def compatible(D, w, cnt):       # some possible degree multiset contains the tree rows and allows max w = w
        for W, c in DS:
            if W > w: return False
            if mode == 'd' and max(i for i, q in enumerate(c) if q) != D - a: continue
            if all(p <= q for p, q in zip(cnt, c)): return True
        return False
    @lru_cache(None)
    def branches(size, budget):   # non-increasing degree tuples, sum(d-1) <= budget
        if size == 0: return [()]
        r = []
        for d in range(a, Dm + 1):
            if d - 1 <= budget:
                r += [t + (d,) for t in branches(size - 1, budget - d + 1) if not t or t[-1] >= d]
        return r
    allb = [(c, t, sum(d - 1 for d in t)) for c in range(b, Cm + 1) for t in branches(c - 1, N)]
    allb.sort(key=lambda z: (len(z[1]), z[1]), reverse=True)
    def ok_final(D, br):
        rows = 1 + sum(len(t) for t in br); lev3 = sum(d - 1 for t in br for d in t); w = D + lev3
        if w < w0: return False
        rem = K - D - (rows - 1) - lev3; R = M - rows; F = N - w
        if rem < max(a * R, lev3 * (b - 1) + F * b) or rem > min((Dm if mode == 'w' else D) * R, D * R + F * R): return False
        cnt = [0] * (Dm - a + 1); cnt[D - a] += 1
        for t in br:
            for d in t: cnt[d - a] += 1
        if not compatible(D, w, tuple(cnt)): return False
        cs = [len(t) + 1 for t in br]
        if not seqok(sorted(cs + balanced(K - sum(cs), N - D)), nc): return False
        # deletion inequality for every sub-selection
        dp = {(0, 0, 0): 0, (1, 0, 1): D}          # (rows, cols, root chosen) -> least number of incident edges
        for t in br:
            nd = {}; tt = sorted(t)
            for (p, q, z), e in dp.items():
                acc = 0
                for j in range(len(tt) + 1):
                    if j: acc += tt[j - 1]
                    for col in (0, 1):
                        e2 = e + acc + (len(t) + 1 - j - z if col else 0); key = (p + j, q + col, z)
                        if e2 < nd.get(key, 10 ** 9): nd[key] = e2
            dp = nd
        for (p, q, z), e in dp.items():
            if (p, q) != (0, 0) and K - e > U(M - p, N - q): return False
        return True
    minrow = (b - 1); minlev = (b - 1) * (a - 1)
    def rec(D, i, br, rows, lev):
        if deadline and time.time() > deadline: raise Late
        left = D - len(br)
        if left == 0:
            if ok_final(D, br): out.append(tuple(br))
            return
        for j in range(i, len(allb)):
            c, t, l = allb[j]
            if mode == 'd' and t and t[0] > D: continue
            if rows + len(t) + (left - 1) * minrow <= M and lev + l + (left - 1) * minlev + D <= N \
                    and seqok(sorted([x for q in br for x in q] + list(t)), nr) and seqok(sorted([len(q) + 1 for q in br] + [c]), nc):
                rec(D, j, br + [t], rows + len(t), lev + l)
    for D in range(a, Dm + 1): rec(D, 0, [], 1, 0)
    return w0, out
def row_splits(M, N, K, a, b, U, mode, prof):
    """all possible degree multisets (non-increasing tuples) of the rows outside the tree of this profile"""
    nr = [0] + [K - U(M - j, N) for j in range(1, M + 1)]; nc = [0] + [K - U(M, N - j) for j in range(1, N + 1)]
    D = len(prof); w = D + sum(d - 1 for t in prof for d in t); res = []
    tree = [D] + [d for t in prof for d in t]; cnt = [tree.count(d) for d in range(a, max(tree + [dmax(M, N, a, b)]) + 1)]
    for W, c in degseqs(M, N, K, a, b, nr, nc, mode):
        if W > w or (mode == 'd' and max(i for i, q in enumerate(c) if q) != D - a) or any(p > q for p, q in zip(cnt, c)): continue
        res.append(tuple(d for d in range(a + len(c) - 1, a - 1, -1) for _ in range(c[d - a] - cnt[d - a])))
    return res
def lights(a, need):
    """largest q such that q rows of the minimum degree a are not excluded by deletion"""
    q = 0
    while q + 1 < len(need) and a * (q + 1) >= need[q + 1]: q += 1
    return q
def _step(dp, t, forced):
    """add one branch to the table (rows, cols, root chosen) -> least inc(S); the rows with index in `forced` must be chosen"""
    nd = {}; f = len(forced); base = sum(t[i] for i in forced)
    rest = sorted(d for i, d in enumerate(t) if i not in forced)
    for (p, q, z), e in dp.items():
        acc = base
        for j in range(len(rest) + 1):
            if j: acc += rest[j - 1]
            for col in (0, 1):
                e2 = e + acc + (len(t) + 1 - j - f - z if col else 0); key = (p + j + f, q + col, z)
                if e2 < nd.get(key, 10 ** 9): nd[key] = e2
    return nd
class TreeSets:
    """need(parents, s, c) = max over tree sets S0 containing the given level-2 rows of K - U(M-p-s, N-q-c) - inc(S0):
    a lower bound for the number of further edges met by s outside rows and c outside columns."""
    def __init__(self, M, N, K, prof, U):
        self.a = (M, N, K, U); self.prof = prof; self.at = [(bi, i) for bi, t in enumerate(prof) for i in range(len(t))]; self.memo = {}; self.dp = {}
    def table(self, ps):
        M, N, K, U = self.a; pos = [self.at[p] for p in ps]
        key = tuple(sorted((self.prof[bi], self.prof[bi][i]) for bi, i in pos))
        if key not in self.dp:
            dp = {(0, 0, 0): 0, (1, 0, 1): len(self.prof)}
            for bj, u in enumerate(self.prof): dp = _step(dp, u, [i for bi, i in pos if bi == bj])
            self.dp[key] = dp
        return key, self.dp[key]
    def need(self, ps, s, c):
        M, N, K, U = self.a; key, dp = self.table(ps)
        if (key, s, c) not in self.memo:
            self.memo[key, s, c] = max((K - U(M - p - s, N - q - c) - e for (p, q, z), e in dp.items() if p + s <= M and q + c <= N), default=0)
        return self.memo[key, s, c]
