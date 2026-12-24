"""Helpers for C_9 strong powers (written 2026-12-24 independently of the earlier implementation mentioned in the paper).
Points of Z_9^n are tuples; adjacency in the strong product: distinct and every coordinate differs by 0 or +-1 mod 9."""
import itertools, sys
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")
P = 9
def d9(a, b):
    t = (a - b) % P
    return min(t, P - t)
def adj(u, v):
    return u != v and all(d9(a, b) <= 1 for a, b in zip(u, v))
def pts(n):
    return list(itertools.product(range(P), repeat=n))
def templates3():
    """All cosets {x: c.x = r} with {|c1|,|c2|,|c3|} = {1,2,4}; returned as frozensets, deduplicated."""
    out = set()
    for perm in itertools.permutations((1, 2, 4)):
        for sg in itertools.product((1, -1), repeat=3):
            c = [s * v % P for s, v in zip(sg, perm)]
            for r in range(P):
                out.add(frozenset(p for p in pts(3) if (c[0]*p[0] + c[1]*p[1] + c[2]*p[2]) % P == r))
    return sorted(out, key=lambda s: sorted(s))
def is_indep(S):
    S = list(S)
    return all(not adj(S[i], S[j]) for i in range(len(S)) for j in range(i + 1, len(S)))

class CNF:
    def __init__(self):
        self.nv = 0; self.cl = []
    def new(self, k=1):
        a = self.nv + 1; self.nv += k; return a
    def add(self, c):
        self.cl.append(list(c))
    def atleast(self, lits, m):
        """Sequential counter: s[i][j] -> (at least j of the first i literals are true). Asserts s[n][m].
        Sound: any satisfying assignment has >= m true literals. Complete: any assignment with >= m true extends."""
        n = len(lits)
        if m <= 0: return
        if m > n:
            self.add([]); return
        s = {}
        for i in range(1, n + 1):
            for j in range(1, min(i, m) + 1):
                s[i, j] = self.new()
                l = lits[i - 1]
                prev = s.get((i - 1, j))           # None means false
                c1 = [-s[i, j], l] + ([prev] if prev else [])
                self.add(c1)
                if j >= 2:
                    pj = s[(i - 1, j - 1)]
                    self.add([-s[i, j], pj] + ([prev] if prev else []))
        self.add([s[n, m]])

    def _tot(self, lits, K):
        """Totalizer node outputs o[1..min(n,K)] with o[j] <-> (at least j of lits true), j < K, and o[K] <-> (>= K)
        (clauses in both directions; every clause is a true statement about the counts)."""
        if len(lits) == 1:
            return [lits[0]]
        h = len(lits) // 2
        a = self._tot(lits[:h], K); b = self._tot(lits[h:], K)
        m = min(len(a) + len(b), K)
        r = [self.new() for _ in range(m)]
        A = lambda i: a[i - 1]; B = lambda j: b[j - 1]; R = lambda k: r[k - 1]
        for i in range(0, len(a) + 1):
            for j in range(0, len(b) + 1):
                if i + j >= 1:   # a_i and b_j -> r_{min(i+j, m)}
                    c = [R(min(i + j, m))]
                    if i: c.append(-A(i))
                    if j: c.append(-B(j))
                    self.add(c)
                if i + j + 1 <= m:   # not a_{i+1} and not b_{j+1} -> not r_{i+j+1}
                    c = [-R(i + j + 1)]
                    if i + 1 <= len(a): c.append(A(i + 1))
                    if j + 1 <= len(b): c.append(B(j + 1))
                    self.add(c)
        return r
    def tot_atleast(self, lits, m):
        if m <= 0: return
        if m > len(lits): self.add([]); return
        o = self._tot(list(lits), m); self.add([o[m - 1]])
    def tot_atmost(self, lits, k):
        if k >= len(lits): return
        if k < 0: self.add([]); return
        o = self._tot(list(lits), k + 1); self.add([-o[k]])
    def atmost(self, lits, k):
        self.atleast([-l for l in lits], len(lits) - k)
    def write(self, path):
        with open(path, 'w') as f:
            f.write('p cnf %d %d\n' % (self.nv, len(self.cl)))
            for c in self.cl:
                f.write(' '.join(map(str, c)) + ' 0\n')
