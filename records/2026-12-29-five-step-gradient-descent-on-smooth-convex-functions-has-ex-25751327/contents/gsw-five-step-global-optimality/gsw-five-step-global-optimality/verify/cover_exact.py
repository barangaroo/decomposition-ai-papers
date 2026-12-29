"""Exact walk of the subdivision tree of [0,4096]^N: every leaf is a 1D exclusion (Lemma 4, integer arithmetic) or a stored box.

  cover_exact.py N signed           every h in [-4096,4096]^N with some h_m <= 0, by the two sign-free tests (quadratic, two-threshold)
  cover_exact.py 5 exact            the cube [0,4096]^5, stored boxes = certificates/boxes_N5_*.json

Floating point only chooses which test to try; a leaf counts only when the integer test holds. Boxes are split at the middle of the
first longest side. A stored box is met as a node of the same tree. Also checks the exterior bound for max h >= 4096.
"""
import collections, glob, json, os, sys
if not __debug__: sys.exit("refusing to run under python -O")
from fractions import Fraction as Fr
import numpy as np
from core import CERT, QS, SC
K = SC
RS = sorted({Fr(round(64*x), 64) for x in np.concatenate([np.linspace(1, 6, 81), np.geomspace(6, 5000, 60)])})   # mu = 1/r
AB = [(round(256*a), round(256*b)) for a in np.geomspace(0.03, 1, 24) for b in np.geomspace(0.02, 1.5, 24)] + [(round(256*a), 2048) for a in np.geomspace(0.02, 1, 40)]   # over 256

def t_huber(l, u, q): return K*q.denominator >= 2*q.numerator*(K+2*sum(u))
def t_over(l, u, q, m):
    return l[m] > K and (l[m]-K)**2*K*q.denominator >= 2*q.numerator*(K+sum(u[:m]))**2*(K+2*sum(u[m+1:]))
def t_quad(l, u, q, r):
    n, d, D = 1, 1, r.numerator*K                                        # 1 - h/(rK)
    for a, b in zip(l, u):
        x, y = D-r.denominator*a, D-r.denominator*b
        if (x > 0) != (y > 0) or x == 0 or y == 0: return False
        n *= min(abs(x), abs(y))**2; d *= D*D
    return n*r.denominator*q.denominator >= 2*r.numerator*d*q.numerator
def t_two(l, u, q, a, b):
    lo = hi = s = 256                                                    # points over s; thresholds a s/256, -b s/256
    for tl, tu in zip(l, u):
        A, B = a*(s//256), -b*(s//256); g = lambda x: min(max(x, B), A)
        E = [lo, hi]+[p for p in (A, B) if lo <= p <= hi]
        v = [x*K-t*g(x) for x in E for t in (tl, tu)]; lo, hi = min(v), max(v); s *= K
    A, B = a*(s//256), b*(s//256); x = min(max(0, lo), hi)
    f2 = 2*A*x-A*A if x > A else (-2*B*x-B*B if x < -B else x*x)         # 2 f s^2
    return f2*q.denominator >= 2*q.numerator*s*s

def pick(L, U, q, signed=False):
    """Float choice of a test for each box: code (kind, index) or (-1, 0). Huber and overshoot are used only for h >= 0."""
    n, N = L.shape; kind = np.full(n, -1); ix = np.zeros(n, int); e = q*(1+1e-9)
    if not signed: assert L.min() >= 0
    def put(mask, k, i): new = mask & (kind < 0); kind[new] = k; ix[new] = i
    if not signed: put(1/(2*(1+2*U.sum(1))) >= e, 0, 0)
    for m in range(0 if signed else N):
        put((L[:, m] > 1) & ((L[:, m]-1)**2/(2*(1+U[:, :m].sum(1))**2*(1+2*U[:, m+1:].sum(1))) >= e), 1, m)
    todo = np.where(kind < 0)[0]
    for i, r in enumerate(RS):
        if not len(todo): break
        a, b = 1-L[todo]/float(r), 1-U[todo]/float(r)
        ok = np.prod(np.where(a*b > 0, np.minimum(abs(a), abs(b)), 0), axis=1)**2/(2*float(r)) >= e
        kind[todo[ok]] = 2; ix[todo[ok]] = i; todo = todo[~ok]
    for i, (a, b) in enumerate(AB):
        if not len(todo): break
        a, b = a/256, b/256; l, u = L[todo], U[todo]; lo = np.ones(len(todo)); hi = lo.copy()
        for k in range(N):
            v = [x-t*np.clip(x, -b, a) for x in (lo, hi, np.clip(-b, lo, hi), np.clip(a, lo, hi)) for t in (l[:, k], u[:, k])]
            lo, hi = np.min(v, axis=0), np.max(v, axis=0)
        x = np.clip(0., lo, hi); ok = np.where(x > a, a*x-a*a/2, np.where(x < -b, -b*x-b*b/2, x*x/2)) >= e
        kind[todo[ok]] = 3; ix[todo[ok]] = i; todo = todo[~ok]
    return kind, ix

def exterior(N, q):
    """max |h_m| >= 4096: among mu_k = (3/5)^k, k = 0..N, the open windows (3/4, 5/4)/mu_k are disjoint, so one contains no h_m;
    for that mu, |1 - mu h_m| >= 1/4 for all m and >= 4096 mu - 1 for the long step (either sign)."""
    r = [Fr(5, 3)**k for k in range(N+1)]
    assert all(r[k]*Fr(5, 4) <= r[k+1]*Fr(3, 4) for k in range(N)) and r[N]*Fr(5, 4) < 4096
    v = min((Fr(4096)/x-1)**2*Fr(1, 4)**(2*(N-1))/(2*x) for x in r); assert v > q; return v

def signed_cover(N, q):
    cnt = collections.Counter(); vol = 0
    B = np.array([[-4096*K if o >> m & 1 else 0 for m in range(N)]+[0 if o >> m & 1 else 4096*K for m in range(N)] for o in range(1, 2**N)], dtype=np.int64)
    while len(B):
        kind, ix = pick(B[:, :N]/K, B[:, N:]/K, float(q), signed=True); keep = kind < 0
        for t in np.where(~keep)[0]:
            b = B[t].tolist(); l, u = b[:N], b[N:]
            if t_quad(l, u, q, RS[ix[t]]) if kind[t] == 2 else t_two(l, u, q, *AB[ix[t]]): cnt["quadratic" if kind[t] == 2 else "two-threshold"] += 1; vol += np.prod([y-x for x, y in zip(l, u)], dtype=object)
            else: keep[t] = True; cnt["(float choice refused by exact test)"] += 1
        B = B[keep]
        if not len(B): break
        L, U = B[:, :N], B[:, N:]; a, b = np.minimum(abs(L), abs(U)), np.maximum(abs(L), abs(U)); ph = np.log1p(b/K/2)-np.log1p(a/K/2)
        d = np.argmax(ph, axis=1); r = np.arange(len(B)); a, b = a[r, d], b[r, d]; assert (b-a).min() >= 2, "uncovered"
        g = 2*K*(np.sqrt((1+a/K/2)*(1+b/K/2))-1); un = np.where(b-a > 4*K, K, np.where(b-a > K, K//4, 1)); g = (np.round(g/un)*un).astype(np.int64)
        g = np.where((g <= a) | (g >= b), (a+b)//2, g); mid = np.where(L[r, d] < 0, -g, g)
        B1, B2 = B.copy(), B.copy(); B1[r, N+d] = mid; B2[r, d] = mid; B = np.vstack([B1, B2])
    assert vol == (2**N-1)*(4096*K)**N, "volume"
    print(f"exterior max |h| >= 4096: worst case >= {float(exterior(N, q)):.4f} > q* = {float(q)}")
    print(json.dumps(dict(N=N, mode="signed", leaves=dict(cnt), volume_exact=True)))

LIMIT = 100000      # open boxes at one level: the stored certificates need far fewer; more means that a region is not covered
if __name__ == "__main__":
    N, mode = int(sys.argv[1]), sys.argv[2]; q = QS[N]; stored = {}; assert mode in ("signed", "exact")
    if mode == "signed": signed_cover(N, q); sys.exit(0)
    if True:
        for fn in glob.glob(os.path.join(CERT, f"boxes_N{N}_*of*.json")):
            d = json.load(open(fn)); assert d["scale"] == K and Fr(*d["q"]) == q
            for c in d["boxes"]: stored[tuple(c["lo"]+c["hi"])] = "gram"
            for lo, hi in d["collar"]: stored[tuple(lo+hi)] = "collar"
    print(f"exterior max h >= 4096: worst case >= {float(exterior(N, q)):.4f} > q* = {float(q)}")
    B = np.array([[0]*N+[4096*K]*N], dtype=np.int64); cnt = collections.Counter(); used = 0; vol = 0
    while len(B):
        hit = np.array([tuple(b) in stored for b in B.tolist()]) if (B[:, N:]-B[:, :N]).max() <= K else np.zeros(len(B), bool)
        for b in B[hit].tolist(): cnt["stored "+stored[tuple(b)]] += 1; used += 1
        for b in B[hit].tolist(): vol += np.prod([y-x for x, y in zip(b[:N], b[N:])], dtype=object)
        B = B[~hit]; kind, ix = pick(B[:, :N]/K, B[:, N:]/K, float(q)); keep = kind < 0
        for t, b in enumerate(B.tolist()):
            k, i = kind[t], ix[t]
            if k < 0: continue
            l, u = b[:N], b[N:]
            ok = t_huber(l, u, q) if k == 0 else t_over(l, u, q, i) if k == 1 else t_quad(l, u, q, RS[i]) if k == 2 else t_two(l, u, q, *AB[i])
            if ok: cnt[("Huber", "overshoot", "quadratic", "two-threshold")[k]] += 1; vol += np.prod([y-x for x, y in zip(l, u)], dtype=object)
            else: keep[t] = True; cnt["(float choice refused by exact test)"] += 1
        B = B[keep]; w = B[:, N:]-B[:, :N]
        if len(B) == 0: break
        if len(B) > LIMIT or w.max() <= 1: sys.exit(f"UNCOVERED: {len(B)} boxes left at one level, first {B[0].tolist()}")
        d = np.argmax(w, axis=1); r = np.arange(len(B)); mid = (B[r, d]+B[r, N+d])//2; B1, B2 = B.copy(), B.copy(); B1[r, N+d] = mid; B2[r, d] = mid
        B = np.vstack([B1, B2])
    assert vol == (4096*K)**N, "volume"
    print(json.dumps(dict(N=N, mode=mode, stored=len(stored), stored_used=used, leaves=dict(cnt), volume_exact=True)))
