"""Referee U: dense random girth-8 partial linear spaces (lines of size 3/4), low-degree-first greedy."""
import itertools, random
from collections import Counter
def gen(N, rnd, y4, dmax=5, greedy=0.8):
    J = [set() for _ in range(N)]; deg = [0] * N; L = []
    def ok(l): return all(deg[a] < dmax for a in l) and not any(b in J[a] or J[a] & J[b] for a, b in itertools.combinations(l, 2))
    def add(l):
        L.append(list(l))
        for a in l: J[a] |= set(l) - {a}; deg[a] += 1
    for k, want in ((4, y4), (3, 10 ** 9)):
        n = 0
        while n < want:
            pts = list(range(N)); rnd.shuffle(pts)
            if rnd.random() < greedy: pts.sort(key=lambda v: deg[v])
            done = False
            for v in pts[:6]:
                others = [w for w in range(N) if w != v and w not in J[v] and deg[w] < dmax]; rnd.shuffle(others)
                if rnd.random() < greedy: others.sort(key=lambda w: deg[w])
                for c in itertools.combinations(others[:12], k - 1):
                    l = (v,) + c
                    if ok(l): add(l); done = True; break
                if done: break
            if not done: break
            n += 1
    return N, L
def w3():
    """symplectic GQ W(3): 40 points, 40 lines of size 4"""
    F = range(3); P = [v for v in itertools.product(F, repeat=4) if any(v) and next(x for x in v if x) == 1]
    f = lambda u, v: (u[0] * v[1] - u[1] * v[0] + u[2] * v[3] - u[3] * v[2]) % 3
    L = set()
    for a, b in itertools.combinations(range(40), 2):
        if f(P[a], P[b]) == 0:
            L.add(frozenset(c for c in range(40) if f(P[a], P[c]) == 0 and f(P[b], P[c]) == 0))
    L = [sorted(l) for l in L]; assert len(L) == 40 and all(len(l) == 4 for l in L); return L
W3 = []
def fromgq(rnd, M=26, y4=8, add=True, dmax=5):
    if not W3: W3.append(w3())
    L0 = W3[0]
    for _ in range(200):
        D = set(rnd.sample(range(40), 40 - M)); L = [[v for v in l if v not in D] for l in L0]; L = [l for l in L if len(l) >= 3]
        y = sum(len(l) == 4 for l in L)
        if y < y4: continue
        F = [l for l in L if len(l) == 4]; rnd.shuffle(F)
        for l in F[:y - y4]:                         # shrink extra size-4 lines: drop the line (keeps girth)
            L.remove(l)
        pts = sorted(set(range(40)) - D); ix = {v: i for i, v in enumerate(pts)}; L = [[ix[v] for v in l] for l in L]
        if add:                                      # add size-3 lines greedily where possible
            J = [set() for _ in range(M)]; deg = Counter(v for l in L for v in l)
            for l in L:
                for a in l: J[a] |= set(l) - {a}
            tri = [t for t in itertools.combinations(range(M), 3)]; rnd.shuffle(tri)
            for t in tri:
                if all(deg[a] < dmax for a in t) and not any(b in J[a] or J[a] & J[b] for a, b in itertools.combinations(t, 2)):
                    L.append(list(t))
                    for a in t: J[a] |= set(t) - {a}; deg[a] += 1
        return M, L
    return M, None
def gen2(N, rnd, y4, dmax=5, lim=4000):
    """low-degree-first greedy with a wider search; size-4 lines first"""
    J = [set() for _ in range(N)]; deg = [0] * N; L = []
    def ok(l): return all(deg[a] < dmax for a in l) and not any(b in J[a] or J[a] & J[b] for a, b in itertools.combinations(l, 2))
    for k, want in ((4, y4), (3, 10 ** 9)):
        sat = set(); n = 0
        while n < want:
            free = [v for v in range(N) if v not in sat and deg[v] < dmax]
            if not free: break
            m = min(deg[v] for v in free); v = rnd.choice([w for w in free if deg[w] == m])
            others = [w for w in range(N) if w != v and w not in J[v] and deg[w] < dmax]; rnd.shuffle(others); others.sort(key=lambda w: deg[w] + rnd.random() * 2)
            found = None
            for i, c in enumerate(itertools.combinations(others, k - 1)):
                if i > lim: break
                if ok((v,) + c): found = (v,) + c; break
            if not found: sat.add(v); continue
            L.append(list(found)); n += 1
            for a in found: J[a] |= set(found) - {a}; deg[a] += 1
    return N, L
