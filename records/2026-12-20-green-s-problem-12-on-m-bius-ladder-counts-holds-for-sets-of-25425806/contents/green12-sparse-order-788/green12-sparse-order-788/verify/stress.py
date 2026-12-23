"""Stress tests: try to break the certificates and the two checkers (writing standard, section 13).

A. Genuine certificates at seven pairs, including the binding pairs and a Cayley-only pair, pass both checkers.
B. Mutations of genuine certificates; each must be rejected by BOTH checkers (check_certs.py and ref_check.py):
   line value 108 at y_min (strictness), negative r, negative b, b = 0, r + 1, a tripled, start above y_min, range truncated
   below C, a middle piece dropped, and the mode changed from 'int' to 'gen' at (788, 82) (claiming the
   general-host bound where only the Cayley bound holds); also an unknown mode.
C. Calibrated mutations: on 3 pieces at each of 4 pairs, raise the line by 2x the piece's slack (estimated on a
   floating-point grid): both checkers must reject; raising by 0.5x the slack must be accepted by both, so the
   checks are not rejecting everything.
D. Ablation: without the new branches (ii) of the local bound, ref_check rejects the certificates of
   (641,67), (700,73), (779,81), (788,82), (788,55), and still accepts (400,42). D2: with Liu's order-640
   three-line bound in place of the new branches, the certificates of (779,81), (788,82), (788,55) are rejected
   and that of (700,73) is accepted (the certificates were not re-optimised for that bound).
E. Boundary: (789, 83) is a required sparse pair (just below density 2/19) and has no certificate in this archive.
F. Smoke test outside the certified range (m = 2, 3; there the star bound already applies): exact counts L by a
   transfer matrix, checked against a direct count on Z_7, then m^15 < N^5 L on Cayley sum graphs in Z_N and on
   random m-regular bipartite graphs with 19 m < 2 N.
G. Every verifier refuses to run under python -O.
"""
import copy, json, os, subprocess, sys, itertools
from fractions import Fraction as Fr

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import check_certs as cc
import ref_check as rc

CERTS = os.path.join(HERE, '..', 'certs')


def rec_of(N, m):
    return json.load(open(os.path.join(CERTS, f'N{N}.json')))[str(m)]


def author_ok(N, m, r):
    try:
        cc.check_pair(N, m, r); return True
    except AssertionError:
        return False


def referee_ok(N, m, r):
    try:
        rc.check_pair(N, m, r); return True
    except rc.Fail:
        return False


# ---------- A ----------
PAIRS = [(286, 30), (400, 42), (641, 67), (700, 73), (779, 81), (788, 82), (788, 55)]
for N, m in PAIRS:
    r = rec_of(N, m)
    assert author_ok(N, m, r) and referee_ok(N, m, r), (N, m)
assert rec_of(788, 82)['mode'] == 'int' and rec_of(779, 81)['mode'] == 'gen'
print(f'A. genuine certificates accepted by both checkers at {len(PAIRS)} pairs')

# ---------- B ----------
def mutations(N, m):
    rec = rec_of(N, m); k = len(rec['certs'])//2; out = {}
    def mk(name, f):
        r = copy.deepcopy(rec); f(r); out[name] = r
    mk('line value 108 at y_min', lambda r: r['certs'][0].__setitem__(
        'al', str(108 - Fr(r['certs'][0]['sl'])*Fr(r['certs'][0]['y0']))))
    mk('negative r', lambda r: r['certs'][0].__setitem__('r', '-1/100'))
    mk('negative b', lambda r: r['certs'][0].__setitem__('b', '-1/100'))
    mk('b = 0', lambda r: r['certs'][k].__setitem__('b', '0'))
    mk('r + 1', lambda r: r['certs'][k].__setitem__('r', str(Fr(r['certs'][k]['r']) + 1)))
    mk('a tripled', lambda r: r['certs'][0].__setitem__('a', str(Fr(r['certs'][0]['a'])*3)))
    mk('start above y_min', lambda r: r['certs'][0].__setitem__('y0', str(Fr(r['certs'][0]['y0']) + Fr(1, 10**6))))
    mk('range truncated', lambda r: r['certs'].pop())
    mk('middle piece dropped', lambda r: r['certs'].pop(k))
    mk('unknown mode', lambda r: r.__setitem__('mode', 'cayley'))
    if rec['mode'] == 'int':
        mk('mode int -> gen', lambda r: r.__setitem__('mode', 'gen'))
    return out


nmut, bad = 0, []
for N, m in [(400, 42), (779, 81), (788, 82)]:
    for name, r in mutations(N, m).items():
        a, b = author_ok(N, m, r), referee_ok(N, m, r)
        if a or b:
            print(f'   mutation [{name}] at ({N},{m}) accepted: author={a} referee={b}')
        bad.append((a or b, name, N, m))
        nmut += 1
assert not [x for x in bad if x[0]], 'a mutation was accepted'
print(f'B. {nmut} mutated certificates rejected by both checkers (incl. mode int -> gen at (788, 82))')

# ---------- C ----------
def slack(N, m, c):
    P = rc.branch_polys(N, m, *(Fr(c[x]) for x in ('a', 'b', 'r', 'al', 'sl')))
    Cf = N/m; hs = np.linspace(Cf*(2*m - 1)/m**2, Cf, 100001)
    f = {x: np.polyval([float(v) for v in reversed(p)], hs) for x, p in P.items()}
    low = np.maximum(np.maximum(f['old'], f['new0']), np.where(f['F'] >= 0, f['new'], -np.inf))
    val = np.maximum(np.where(f['R'] >= 0, low, -np.inf), np.where(f['R'] <= 0, f['up'], -np.inf))
    return float(val.min())


ncal = 0
for N, m in [(641, 67), (700, 73), (779, 81), (788, 82)]:
    rec = rec_of(N, m)
    for k in (0, len(rec['certs'])//2, len(rec['certs']) - 1):
        s = slack(N, m, rec['certs'][k])
        assert s > 0, (N, m, k, s)
        for fac, expect in ((0.5, True), (2.0, False)):
            r = copy.deepcopy(rec); c = r['certs'][k]
            c['al'] = str(Fr(c['al']) + Fr(s*fac).limit_denominator(10**12))
            a, b = author_ok(N, m, r), referee_ok(N, m, r)
            assert a == b == expect, (N, m, k, fac, a, b)
            ncal += 1
print(f'C. {ncal} calibrated line raises: 0.5x slack accepted and 2x slack rejected by both checkers')

# ---------- D ----------
orig = rc.cond
rc.cond = lambda v: (v['R'] >= 0 and v['old'] >= 0) or (v['R'] <= 0 and v['up'] >= 0)
try:
    for N, m in [(641, 67), (700, 73), (779, 81), (788, 82), (788, 55)]:
        assert not referee_ok(N, m, rec_of(N, m)), (N, m)
    assert referee_ok(400, 42, rec_of(400, 42))
finally:
    rc.cond = orig
print('D. without the new local branches 5 certificates fail ((641,67) ... (788,55)); (400,42) still passes')

# D2: with Liu's order-640 three-line bound in place of the new branches, the shipped certificates of the top pairs fail
orig_bp = rc.branch_polys
def bp640(N, m, a, b, r, al, sl):
    P = orig_bp(N, m, a, b, r, al, sl)
    C, q = Fr(N, m), Fr(1, m)
    h2 = rc.mul(rc.H, rc.H); Ch = [C, Fr(-1)]; C2h = [C, Fr(-2)]
    K640 = rc.add(rc.mul(h2, h2), rc.sc(5*q - 6*q*q, rc.mul(h2, rc.mul(Ch, Ch))),
                  rc.sc(q*q, rc.mul(rc.mul(Ch, Ch), rc.mul(C2h, C2h))))
    # base = old - 108 R Kold, so the l640 branch is old + 108 R (K640 - Kold)
    Kold = rc.add(rc.mul(h2, h2), rc.sc(4*q - 2*q*q, rc.mul(h2, rc.mul(Ch, Ch))), rc.sc(q*q, rc.mul(rc.mul(Ch, Ch), rc.mul(Ch, Ch))))
    P['l640'] = rc.add(P['old'], rc.sc(108, rc.mul(P['R'], rc.add(K640, rc.sc(-1, Kold)))))
    return P
rc.branch_polys = bp640
rc.cond = lambda v: (v['R'] >= 0 and (v['old'] >= 0 or v['l640'] >= 0)) or (v['R'] <= 0 and v['up'] >= 0)
try:
    for N, m in [(779, 81), (788, 82), (788, 55)]:
        assert not referee_ok(N, m, rec_of(N, m)), (N, m)
    assert referee_ok(700, 73, rec_of(700, 73))
finally:
    rc.branch_polys, rc.cond = orig_bp, orig
print("D2. with Liu's order-640 local bound instead, (779,81), (788,82), (788,55) fail and (700,73) passes")

# ---------- E ----------
assert 83 in rc.required(789) and 83*19 < 2*789 and 83**10 > 789**6
assert not os.path.exists(os.path.join(CERTS, 'N789.json'))
print('E. (789, 83) is a required sparse pair with no certificate here; the certified range ends at N = 788')

# ---------- F ----------
def count_L(Adj):
    """L = number of (x,y) with x_i ~ y_j for j in {i, i+1, i+2} (mod 5), by a transfer matrix on (x_{j-1}, x_j)."""
    N = Adj.shape[0]
    c3 = np.einsum('av,bv,cv->abc', Adj, Adj, Adj)          # common neighbours of three rows
    M = np.zeros((N*N, N*N), dtype=np.int64)
    for a in range(N):
        for b in range(N):
            M[a*N + b, b*N:(b + 1)*N] = c3[a, b, :]
    M2 = M @ M; M4 = M2 @ M2
    return int(np.einsum('ij,ji->', M4, M))


def direct_L(Adj):
    N = Adj.shape[0]; L = 0
    for x in itertools.product(range(N), repeat=5):
        p = 1
        for j in range(5):
            p *= int(sum(Adj[x[j], v] and Adj[x[j - 1], v] and Adj[x[j - 2], v] for v in range(N)))
            if not p:
                break
        L += p
    return L


cay = lambda N, S: np.array([[1 if (a + b) % N in S else 0 for b in range(N)] for a in range(N)], dtype=np.int64)
assert count_L(cay(7, {0, 1, 3})) == direct_L(cay(7, {0, 1, 3})) == 5901
rng = np.random.default_rng(5)
nsmoke = 0
for N, m in [(20, 2), (22, 2), (24, 2), (29, 3)]:
    hosts = [cay(N, set(rng.choice(N, m, replace=False).tolist())) for _ in range(2)]
    while len(hosts) < 4:
        A = np.zeros((N, N), np.int64)
        for _ in range(m):
            A[np.arange(N), rng.permutation(N)] += 1
        if A.max() == 1:
            hosts.append(A)
    for A in hosts:
        assert 19*m < 2*N and (A.sum(0) == m).all() and (A.sum(1) == m).all()
        L = count_L(A)
        assert m**15 < N**5*L, (N, m, L)
        nsmoke += 1
print(f'F. smoke test (m = 2, 3; outside the certified range): m^15 < N^5 L on {nsmoke} hosts, '
      f'transfer-matrix count = direct count on Z_7')

# ---------- G ----------
for f in ('check_certs.py', 'ref_check.py', 'author_check.py', 'referee_check.py', 'ingredients.py', 'stress.py'):
    p = subprocess.run([sys.executable, '-O', '-B', os.path.join(HERE, f), '1'], capture_output=True, text=True)
    assert p.returncode != 0 and ('Verification requires assertions' in p.stderr or 'refusing to run under python -O' in p.stderr), f
print('G. all 6 verifiers refuse python -O')
print(f'stress tests finished: {nmut} mutations, {ncal} calibrated raises and 10 ablation runs behaved as required')
