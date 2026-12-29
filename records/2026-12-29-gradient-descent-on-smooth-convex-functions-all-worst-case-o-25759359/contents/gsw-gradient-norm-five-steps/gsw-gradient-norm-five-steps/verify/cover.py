"""Exact walk of the subdivision of [0,4096]^N (and of the cubes with a nonpositive step) by one-dimensional tests, Lemma 4 of the paper.

  cover.py N signed         exact: every h in [-4096,4096]^N with some h_m <= 0
  cover.py N exact          exact: [0,4096]^N by 1D tests and the boxes stored in data/certificates/

Floating point only picks the test to try; a leaf counts only when the integer test holds. Coordinates are integers over K = 1024.
"""
import collections, glob, json, os, sys
if not __debug__: sys.exit("refusing to run under python -O")
from fractions import Fraction as Fr
import numpy as np
from exact import QS, SC, HERE
K = SC; LIMIT = 100000      # open boxes at one level; the stored data need at most 36,954
RS = sorted({Fr(round(64*x), 64) for x in np.concatenate([np.linspace(1, 6, 81), np.geomspace(6, 5000, 60)])})             # mu = 1/r
AB = [(round(256*a), round(256*b)) for a in np.geomspace(0.03, 1, 24) for b in np.geomspace(0.02, 1.5, 24)]+[(round(256*a), 2048) for a in np.geomspace(0.02, 1, 40)]

def t_huber(l, u, q): return min(l) >= 0 and K*q.denominator >= q.numerator*(K+2*sum(u))
def t_over(l, u, q, m):
    return min(l) >= 0 and l[m] > K and (l[m]-K)**2*K*q.denominator >= q.numerator*(K+sum(u[m+1:]))**2*(K+2*sum(u[:m]))
def t_quad(l, u, q, r):
    if r < 1: return False
    n, d, D = 1, 1, r.numerator*K                                                # 1 - h/(r K)
    for a, b in zip(l, u):
        x, y = D-r.denominator*a, D-r.denominator*b
        if (x > 0) != (y > 0) or x == 0 or y == 0: return False
        n *= min(abs(x), abs(y))**2; d *= D*D
    return n*r.denominator*q.denominator >= r.numerator*d*q.numerator
def t_two(l, u, q, a, b):
    """slope clamped to [-b, a]/256, start at 1, 0 < a <= 256: min slope(x_N)^2 >= 2 q phi(1)."""
    if not (0 < a <= 256 and b > 0): return False
    lo = hi = s = 256
    for tl, tu in zip(l, u):
        A, B = a*(s//256), -b*(s//256); g = lambda x: min(max(x, B), A)
        E = [lo, hi]+[p for p in (A, B) if lo <= p <= hi]; v = [x*K-t*g(x) for x in E for t in (tl, tu)]; lo, hi = min(v), max(v); s *= K
    if lo <= 0 <= hi: return False
    x = min(lo, a*(s//256)) if lo > 0 else min(-hi, b*(s//256))                  # smallest |slope| on [lo, hi], over s
    return x*x*65536*q.denominator >= q.numerator*s*s*(512*a-a*a)

def pick(L, U, q, signed=False):
    n, N = L.shape; kind = np.full(n, -1); ix = np.zeros(n, int); e = q*(1+1e-9)
    def put(mask, k, i): new = mask & (kind < 0); kind[new] = k; ix[new] = i
    if not signed:
        put(1/(1+2*U.sum(1)) >= e, 0, 0)
        for m in range(N): put((L[:, m] > 1) & ((L[:, m]-1)**2/((1+U[:, m+1:].sum(1))**2*(1+2*U[:, :m].sum(1))) >= e), 1, m)
    todo = np.where(kind < 0)[0]
    for i, r in enumerate(RS):
        if not len(todo): break
        a, b = 1-L[todo]/float(r), 1-U[todo]/float(r); ok = np.prod(np.where(a*b > 0, np.minimum(abs(a), abs(b)), 0), axis=1)**2/float(r) >= e
        kind[todo[ok]] = 2; ix[todo[ok]] = i; todo = todo[~ok]
    for i, (a, b) in enumerate(AB):
        if not len(todo): break
        a, b = a/256, b/256; l, u = L[todo], U[todo]; lo = np.ones(len(todo)); hi = lo.copy()
        for k in range(N):
            v = [x-t*np.clip(x, -b, a) for x in (lo, hi, np.clip(-b, lo, hi), np.clip(a, lo, hi)) for t in (l[:, k], u[:, k])]
            lo, hi = np.min(v, axis=0), np.max(v, axis=0)
        g = np.where(lo > 0, np.minimum(lo, a), np.where(hi < 0, np.minimum(-hi, b), 0)); ok = g*g/(2*a-a*a) >= e
        kind[todo[ok]] = 3; ix[todo[ok]] = i; todo = todo[~ok]
    return kind, ix
NAMES = ("Huber", "overshoot", "quadratic", "two-threshold")
def holds(k, i, l, u, q): return t_huber(l, u, q) if k == 0 else t_over(l, u, q, i) if k == 1 else t_quad(l, u, q, RS[i]) if k == 2 else t_two(l, u, q, *AB[i])
def vol(b, N): return int(np.prod([y-x for x, y in zip(b[:N], b[N:])], dtype=object))
def halve(B, N):
    w = B[:, N:]-B[:, :N]; d = np.argmax(w, axis=1); r = np.arange(len(B)); mid = (B[r, d]+B[r, N+d])//2
    B1, B2 = B.copy(), B.copy(); B1[r, N+d] = mid; B2[r, d] = mid; return np.vstack([B1, B2])

def exterior(N, q):
    """Lemma 5: some |h_m| >= 4096."""
    r = [Fr(5, 3)**k for k in range(N+1)]; assert all(r[k]*Fr(5, 4) <= r[k+1]*Fr(3, 4) for k in range(N)) and r[N]*Fr(5, 4) < 4096
    v = min((Fr(4096)/x-1)**2*Fr(1, 4)**(2*(N-1))/x for x in r); assert v > q; return v

def signed_cover(N, q):
    cnt = collections.Counter(); V = 0
    B = np.array([[-4096*K if o >> m & 1 else 0 for m in range(N)]+[0 if o >> m & 1 else 4096*K for m in range(N)] for o in range(1, 2**N)], dtype=np.int64)
    while len(B):
        assert len(B) <= LIMIT, "too many open boxes"
        kind, ix = pick(B[:, :N]/K, B[:, N:]/K, float(q), signed=True); keep = kind < 0
        for t in np.where(~keep)[0]:
            b = B[t].tolist()
            if holds(kind[t], ix[t], b[:N], b[N:], q): cnt[NAMES[kind[t]]] += 1; V += vol(b, N)
            else: keep[t] = True
        B = B[keep]
        if not len(B): break
        L, U = B[:, :N], B[:, N:]; a, b = np.minimum(abs(L), abs(U)), np.maximum(abs(L), abs(U)); ph = np.log1p(b/K/2)-np.log1p(a/K/2)
        d = np.argmax(ph, axis=1); r = np.arange(len(B)); a, b = a[r, d], b[r, d]; assert (b-a).min() >= 2, "uncovered box"
        g = 2*K*(np.sqrt((1+a/K/2)*(1+b/K/2))-1); un = np.where(b-a > 4*K, K, np.where(b-a > K, K//4, 1)); g = (np.round(g/un)*un).astype(np.int64)
        g = np.where((g <= a) | (g >= b), (a+b)//2, g); mid = np.where(L[r, d] < 0, -g, g)
        B1, B2 = B.copy(), B.copy(); B1[r, N+d] = mid; B2[r, d] = mid; B = np.vstack([B1, B2])
    assert V == (2**N-1)*(4096*K)**N, "volume"
    print(json.dumps(dict(N=N, mode="signed", exterior=float(exterior(N, q)), leaves=dict(cnt), volume_exact=True)))

def exact_cover(N, q):
    stored = {}; cnt = collections.Counter(); V = 0; ext = exterior(N, q); peak = 0
    for fn in glob.glob(os.path.join(HERE, "certificates", f"boxes_N{N}_*.json")):
        d = json.load(open(fn)); assert d["scale"] == K and Fr(*d["q"]) == q and d["N"] == N
        for c in d["boxes"]: stored[tuple(c["lo"]+c["hi"])] = "Gram"
        for lo, hi in d["ball"]: stored[tuple(lo+hi)] = "ball"
    B = np.array([[0]*N+[4096*K]*N], dtype=np.int64)
    while len(B):
        peak = max(peak, len(B)); assert len(B) <= LIMIT, "too many open boxes"
        hit = np.array([tuple(b) in stored for b in B.tolist()])
        for b in B[hit].tolist(): cnt["stored "+stored[tuple(b)]] += 1; V += vol(b, N)
        B = B[~hit]
        if not len(B): break
        kind, ix = pick(B[:, :N]/K, B[:, N:]/K, float(q)); keep = kind < 0
        for t in np.where(~keep)[0]:
            b = B[t].tolist()
            if holds(kind[t], ix[t], b[:N], b[N:], q): cnt[NAMES[kind[t]]] += 1; V += vol(b, N)
            else: keep[t] = True
        B = B[keep]
        if not len(B): break
        assert (B[:, N:]-B[:, :N]).max() > 1, "uncovered box"
        B = halve(B, N)
    assert V == (4096*K)**N, "volume"
    print(json.dumps(dict(N=N, mode="exact", exterior=float(ext), stored=len(stored), leaves=dict(cnt), peak_open=peak, volume_exact=True)))

if __name__ == "__main__":
    N, mode = int(sys.argv[1]), sys.argv[2]
    if mode == "signed": signed_cover(N, QS[N])
    elif mode == "exact": exact_cover(N, QS[N])
    else: sys.exit("unknown mode")
