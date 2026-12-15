"""Clean-room check of the random-station-failure formulas (gate referee).
(1) Physical brute force: for every outside target of n=3,5 APN graphs (gold3, inverse), enumerate all simple
    paths of length <=3 from 0 to z, split internal vertices into connected path-components, compute the exact
    all-paths-dead probability by enumerating survivor subsets of each component, compare with
    B(f)^(m-i) * A(f)^i, B=2f^3+3f^4-6f^5+2f^6, A=f^2 (exact Fractions).
(2) Mean outage over outside targets at f=1/2 for q=8,32,128 (gold3 vs inverse) and ratio.
(3) Expected number of bad surviving pairs E[X] for AB graphs at q v^2 = 3 ln q + ln ln q (c=0).
"""
import math, json
from fractions import Fraction as Fr
import numpy as np
from gf2n import Field


def graph(n, d):
    F = Field(n); q = F.q; x = np.arange(q)
    fv = F.power(x, d) if d != 'inv' else F.inv(x)
    S = (x | (fv << n)).astype(np.int64)
    return q, S


def counts(q, S):
    Q = q * q; m = np.zeros(Q, np.int64); ii = np.zeros(Q, np.int64)
    for i in range(q):
        for j in range(i + 1, q):
            np.add.at(m, S[i] ^ S[j] ^ S[j + 1:], 1)
    D = S[1:]
    for a in range(len(D)):
        np.add.at(ii, D[a] ^ D[a + 1:], 1)
    return m, ii


def B(f): return 2 * f**3 + 3 * f**4 - 6 * f**5 + 2 * f**6
def A(f): return f**2


def physical_outage(q, S, z, f):
    D = [int(s) for s in S[1:]]; Dset = set(D)
    paths = []
    for a in D:                      # 2-paths 0-a-z
        if (a ^ z) in Dset:
            paths.append((a,))
    for a in D:                      # 3-paths 0-a-b-z with b = a^c, c in D
        for c in D:
            b = a ^ c
            if b == 0 or b == z or a == z:
                continue
            if (b ^ z) in Dset:
                paths.append((a, b))
    par = {}
    def find(u):
        while par[u] != u:
            par[u] = par[par[u]]; u = par[u]
        return u
    for p in paths:
        for u in p:
            par.setdefault(u, u)
        for u in p[1:]:
            ra, rb = find(p[0]), find(u)
            if ra != rb:
                par[ra] = rb
    comps = {}
    for p in paths:
        comps.setdefault(find(p[0]), []).append(p)
    prob = Fr(1); maxc = 0
    for ps in comps.values():
        verts = sorted({u for p in ps for u in p}); idx = {u: i for i, u in enumerate(verts)}
        maxc = max(maxc, len(verts))
        pm = [sum(1 << idx[u] for u in p) for p in ps]
        tot = Fr(0)
        for mask in range(1 << len(verts)):   # mask = surviving set
            if all((mask & s) != s for s in pm):
                k = bin(mask).count('1')
                tot += (1 - f) ** k * f ** (len(verts) - k)
        prob *= tot
    return prob, maxc


for n, d in [(3, 3), (3, 'inv'), (5, 3), (5, 'inv')]:
    q, S = graph(n, d); m, ii = counts(q, S)
    inS = np.zeros(q * q, bool); inS[S] = True
    bad = 0; tested = 0; maxcomp = 0
    for z in np.nonzero(~inS)[0]:
        for f in (Fr(1, 2), Fr(1, 3)):
            pr, mc = physical_outage(q, S, int(z), f)
            maxcomp = max(maxcomp, mc); tested += 1
            if pr != B(f) ** int(m[z] - ii[z]) * A(f) ** int(ii[z]):
                bad += 1
    print(json.dumps({f'physical_n{n}_{d}': dict(tests=tested, mismatches=bad, max_component_vertices=maxcomp)}), flush=True)

f = Fr(1, 2)
for n in (3, 5, 7):
    res = {}
    for d in (3, 'inv'):
        q, S = graph(n, d); m, ii = counts(q, S)
        inS = np.zeros(q * q, bool); inS[S] = True
        zs = np.nonzero(~inS)[0]
        pairs = {}
        for z in zs:
            key = (int(m[z]), int(ii[z])); pairs[key] = pairs.get(key, 0) + 1
        res[str(d)] = sum(c * B(f) ** (mm - i) * A(f) ** i for (mm, i), c in pairs.items()) / len(zs)
    print(json.dumps(dict(n=n, cubic=float(res['3']), inverse=float(res['inv']),
                          ratio=float(res['inv'] / res['3']))), flush=True)
    if n == 7:
        q = 128
        EX = Fr(q * q * q * (q - 1), 2) * Fr(1, 4) * res['3']
        print(json.dumps(dict(n=7, EX_f_half=float(EX), union_bound_prob=float(1 - EX))), flush=True)


def EX_AB(n, c=0.0):
    q = 2.0 ** n; lnq = n * math.log(2)
    v = math.sqrt((3 * lnq + math.log(lnq) + c) / q)
    f = 1 - v
    m = (q - 2) / 6
    P = (q - 1) * (q - 2) / 2; tot = q * (q - 1)
    log_sum = (m - 1) * math.log(B(f)) + math.log((tot - P) * B(f) + P * A(f))
    return math.exp(2 * math.log(q) - math.log(2) + 2 * math.log(v) + log_sum)


for n in (7, 9, 11, 15, 31, 63, 127, 255):
    print(json.dumps(dict(n=n, EX_c0=EX_AB(n))), flush=True)
