#!/usr/bin/env python3
"""Standard-library verifier for "Worst-case network faults and almost bent functions".

Usage:
    python3 verify/verify.py                 # default run (about 4 minutes on an Apple M5 Max)
    python3 verify/verify.py --full          # also all eight 7-bit APN power maps, brute force for
                                             # n <= 11, reciprocal graphs at q = 529, 625, 729
    python3 verify/verify.py --qmax 128      # shorter reciprocal sweep (about 1 minute in all)

Parts (each compares its results with data/expected.json and stops on the first disagreement):
  A  APN Cayley graphs, n = 3, 5, 7: exact three-hop vertex cut by Konig matching at outside targets,
     compared with 3m - i; explicit disjoint path families and explicit vertex and edge cuts of size
     3m - i (so vertex = edge = mixed cut); adjacent targets; thresholds; AB test by Walsh spectrum.
  B  inverse function, odd n = 3..21: exact exclude multiplicities by three Walsh transforms
     (brute-force cross-check for small n); thresholds T, e_min, and the Mihaila-Thornburgh
     Thm 6.3 bound ceil((q - 5 - max|K - 1|)/6).
  C  reciprocal graph Cay(F_q^2, {(u, 1/u)}): exact T(q) by Konig matching for all prime powers
     q <= qmax; the bound -7/2 <= T - (q/2 - sqrt q) < 11/2 for q >= 13; the three exact families;
     the integral Tate-normal-form identity.
  D  random station failures: the block law B(f) = 2f^3 + 3f^4 - 6f^5 + 2f^6, A(f) = f^2 against
     a physical brute force (exact rationals); E[X] at c = 0; E[X] for the 7-bit Gold graph at f = 1/2.
No third-party packages.
"""
import json
import math
import os
import sys
import time
from fractions import Fraction as Fr

HERE = os.path.dirname(os.path.abspath(__file__))
EXPECTED = json.load(open(os.path.join(HERE, '..', 'data', 'expected.json')))
ARGS = sys.argv[1:]
FULL = '--full' in ARGS
QMAX = int(ARGS[ARGS.index('--qmax') + 1]) if '--qmax' in ARGS else 400
EXTRA_Q = [529, 625, 729] if FULL else []
T0 = time.time()
sys.setrecursionlimit(20000)


def say(*a):
    print('[%7.1fs]' % (time.time() - T0), *a, flush=True)


def check(cond, msg):
    if not cond:
        print('FAILED:', msg, flush=True)
        sys.exit(1)


# ----------------------------------------------------------------------------------------------
# GF(2^n)
# ----------------------------------------------------------------------------------------------
def prime_factors(m):
    out, p = [], 2
    while p * p <= m:
        if m % p == 0:
            out.append(p)
            while m % p == 0:
                m //= p
        p += 1
    if m > 1:
        out.append(m)
    return out


class GF2n:
    """GF(2^n) with a primitive polynomial found by search; exp/log tables."""

    def __init__(self, n):
        self.n = n
        self.q = q = 1 << n
        fac = prime_factors(q - 1)
        poly = q | 1
        while True:
            if all(self._pw(2, (q - 1) // p, poly) != 1 for p in fac) and self._pw(2, q - 1, poly) == 1:
                break
            poly += 2
        self.poly = poly
        exp = [0] * (2 * q)
        x = 1
        for i in range(q - 1):
            exp[i] = x
            x <<= 1
            if x & q:
                x ^= poly
        check(x == 1, 'GF(2^%d): generator order' % n)
        exp[q - 1:2 * (q - 1)] = exp[:q - 1]
        log = [-1] * q
        for i in range(q - 1):
            log[exp[i]] = i
        check(min(log[1:]) >= 0, 'GF(2^%d): not a field' % n)
        self.exp, self.log = exp, log
        # trace mask: Tr is F_2-linear, Tr(x) = parity(x & mask)
        mask = 0
        for i in range(n):
            t, y = 0, 1 << i
            for _ in range(n):
                t ^= y
                y = self.mul(y, y)
            check(t in (0, 1), 'trace value')
            mask |= t << i
        self.trmask = mask

    def _pw(self, a, e, poly):
        n, r = self.n, 1
        while e:
            if e & 1:
                r = self._clmul(r, a, poly)
            a = self._clmul(a, a, poly)
            e >>= 1
        return r

    def _clmul(self, a, b, poly):
        r, q = 0, self.q
        while b:
            if b & 1:
                r ^= a
            b >>= 1
            a <<= 1
            if a & q:
                a ^= poly
        return r

    def mul(self, a, b):
        if a == 0 or b == 0:
            return 0
        if hasattr(self, 'exp'):
            return self.exp[self.log[a] + self.log[b]]
        return self._clmul(a, b, self.poly)

    def power(self, a, d):
        if a == 0:
            return 0 if d else 1
        return self.exp[(self.log[a] * d) % (self.q - 1)]

    def inv(self, a):
        return 0 if a == 0 else self.exp[(-self.log[a]) % (self.q - 1)]


PAR16 = [0] * 65536
for _i in range(1, 65536):
    PAR16[_i] = PAR16[_i >> 1] ^ (_i & 1)


def parity(v):
    p = 0
    while v:
        p ^= PAR16[v & 0xFFFF]
        v >>= 16
    return p


def wht(a):
    """Walsh-Hadamard transform W[w] = sum_y a[y] (-1)^{popcount(w & y)} (exact, Python ints)."""
    a = list(a)
    N = len(a)
    h = 1
    while h < N:
        if h <= N // (2 * h):
            for j in range(h):
                x = a[j::2 * h]
                y = a[j + h::2 * h]
                a[j::2 * h] = [u + v for u, v in zip(x, y)]
                a[j + h::2 * h] = [u - v for u, v in zip(x, y)]
        else:
            for i in range(0, N, 2 * h):
                x = a[i:i + h]
                y = a[i + h:i + 2 * h]
                a[i:i + h] = [u + v for u, v in zip(x, y)]
                a[i + h:i + 2 * h] = [u - v for u, v in zip(x, y)]
        h *= 2
    return a


# ----------------------------------------------------------------------------------------------
# bipartite matching (Kuhn, iterative)
# ----------------------------------------------------------------------------------------------
def max_matching(adj):
    """adj: dict left -> list of right vertices. Size of a maximum matching (Kuhn's algorithm)."""
    match_r = {}

    def augment(u, seen):
        for v in adj[u]:
            if v in seen:
                continue
            seen.add(v)
            if v not in match_r or augment(match_r[v], seen):
                match_r[v] = u
                return True
        return False
    return sum(1 for u in adj if augment(u, set()))


# ----------------------------------------------------------------------------------------------
# Part A: APN Cayley graphs
# ----------------------------------------------------------------------------------------------
def apn_exponents(n):
    q = 1 << n
    out = [('gold3', 3)]
    for j in range(2, n):
        if math.gcd(j, n) == 1 and j <= n // 2:
            out.append(('gold%d' % (2 ** j + 1), 2 ** j + 1))
    for k in range(2, n):
        if math.gcd(k, n) == 1 and k <= n // 2:
            out.append(('kasami%d' % (4 ** k - 2 ** k + 1), 4 ** k - 2 ** k + 1))
    if n >= 5:
        out.append(('welch%d' % (2 ** ((n - 1) // 2) + 3), 2 ** ((n - 1) // 2) + 3))
        if n % 4 == 1:
            out.append(('niho', 2 ** ((n - 1) // 2) + 2 ** ((n - 1) // 4) - 1))
        else:
            out.append(('niho', 2 ** ((n - 1) // 2) + 2 ** ((3 * n - 1) // 4) - 1))
    out.append(('inverse', q - 2))
    if n == 5:
        out.append(('dobbertin29', 29))
    return out


def walsh_abs_values(F, fv):
    q, vals = F.q, set()
    for b in range(1, q):
        h = [1 - 2 * parity(F.mul(b, fv[x]) & F.trmask) for x in range(q)]
        vals |= {abs(w) for w in wht(h)}
    return sorted(vals)


def diff_uniformity(fv):
    q, best = len(fv), 0
    for a in range(1, q):
        cnt = {}
        for x in range(q):
            d = fv[x ^ a] ^ fv[x]
            cnt[d] = cnt.get(d, 0) + 1
        best = max(best, max(cnt.values()))
    return best


def short_paths_exist(D, Dset, z, del_vertices=(), del_first_edges=()):
    """Is there a path of length <= 3 from 0 to z after deleting the given internal vertices
    and the given edges {0, w}?  Brute force over the physical graph (x ~ y iff x ^ y in D)."""
    dv = set(del_vertices)
    de = set(del_first_edges)
    layer1 = [a for a in D if a not in dv and a not in de]
    if z in Dset:
        raise ValueError('adjacent')
    for a in layer1:
        if (a ^ z) in Dset:                      # 0-a-z
            return True
        for d in D:                              # 0-a-b-z
            b = a ^ d
            if b == 0 or b == z or b in dv:
                continue
            if (b ^ z) in Dset:
                return True
    return False


def analyse_apn(n, F, label, d, targets_mode):
    q = F.q
    fv = [F.power(x, d) for x in range(q)]
    S = [x | (fv[x] << n) for x in range(q)]
    D = S[1:]
    Dsorted = sorted(D)
    Dset = set(D)
    Sset = set(S)
    du = diff_uniformity(fv)
    check(du == 2, '%s n=%d not APN' % (label, n))
    # Sidon: unordered pair sums of S distinct
    ps = {}
    for i in range(q):
        for j in range(i + 1, q):
            s = S[i] ^ S[j]
            check(s not in ps, 'not Sidon')
            ps[s] = (S[i], S[j])
    Q = q * q
    m = [0] * Q
    for i in range(q):
        si = S[i]
        for j in range(i + 1, q):
            sij = si ^ S[j]
            for k in range(j + 1, q):
                m[sij ^ S[k]] += 1
    check(all(m[s] == 0 for s in S), 'a triple sums into S')
    ii = [0] * Q
    for a in range(q - 1):
        for b in range(a + 1, q - 1):
            ii[D[a] ^ D[b]] += 1
    check(max(ii) <= 1, 'pair sums not unique')
    outside = [z for z in range(Q) if z not in Sset]
    check(len(outside) == q * (q - 1), 'outside count')
    wv = walsh_abs_values(F, fv)
    ab = set(wv) <= {0, 1 << ((n + 1) // 2)}
    mo = [m[z] for z in outside]
    m_const = min(mo) == max(mo)
    check(sum(mo) * 6 == q * (q - 1) * (q - 2), 'mean of m is (q-2)/6')
    check(ab == m_const, 'AB <=> constant m fails for %s' % label)
    # targets to test physically
    if targets_mode == 'all':
        tests = outside
    else:
        # representatives under the automorphisms (x, y) -> (l x, l^d y), l != 0
        reps = [1 | (t << n) for t in range(q) if (1 | (t << n)) not in Sset] + [1 << n]
        covered = set()
        for l in range(1, q):
            ld = F.power(l, d)
            check({F.mul(l, x) | (F.mul(ld, y) << n) for x, y in ((s & (q - 1), s >> n) for s in S)} == Sset,
                  'scaling is not an automorphism')
        for z in reps:
            x, y = z & (q - 1), z >> n
            orb = {F.mul(l, x) | (F.mul(F.power(l, d), y) << n) for l in range(1, q)}
            check(len({(m[w], ii[w]) for w in orb}) == 1, 'm, i not constant on an orbit')
            covered |= orb
        check(covered == set(outside), 'representatives do not cover the outside targets')
        tests = reps
    mism = 0
    for z in tests:
        Nz = [z ^ a for a in D]
        Nzs = set(Nz)
        common = Dset & Nzs
        L = [a for a in D if a not in common]
        R = Nzs - common
        adj = {a: [a ^ e for e in D if (a ^ e) in R] for a in L}
        k_konig = len(common) + max_matching(adj)
        k_formula = 3 * m[z] - ii[z]
        if k_konig != k_formula:
            mism += 1
            continue
        # explicit families: triples of distinct elements of S summing to z
        triples, pair = [], None
        for ai in range(q - 1):
            a = Dsorted[ai]
            if (a ^ z) in Dset and (a ^ z) > a:
                pair = (a, a ^ z)
            for bi in range(ai + 1, q - 1):
                b = Dsorted[bi]
                c = z ^ a ^ b
                if c in Dset and c > b:
                    triples.append((a, b, c))
        check(len(triples) == m[z] - ii[z] and (pair is not None) == (ii[z] == 1), 'triple count')
        paths = []
        for (a, b, c) in triples:
            paths += [(a, a ^ b), (b, b ^ c), (c, c ^ a)]
        if pair:
            paths += [(pair[0],), (pair[1],)]
        internal = [v for p in paths for v in p]
        check(len(internal) == len(set(internal)), 'paths not internally disjoint')
        for p in paths:
            walk = [0] + list(p) + [z]
            check(all((walk[i] ^ walk[i + 1]) in Dset for i in range(len(walk) - 1)), 'invalid path')
        check(len(paths) == k_formula, 'path count')
        W = [p[0] for p in paths]                # first internal vertices
        check(not short_paths_exist(D, Dset, z, del_vertices=W), 'vertex cut does not cut')
        check(not short_paths_exist(D, Dset, z, del_first_edges=W), 'edge cut does not cut')
    # adjacent targets: q-1 edge- and internally-vertex-disjoint paths; q-1 edges at 0 cut them
    for dd in D:
        paths = [()] + [(b, b ^ dd) for b in D if b != dd]
        internal = [v for p in paths for v in p]
        check(len(internal) == len(set(internal)) and 0 not in internal and dd not in internal,
              'adjacent detours not disjoint')
        for p in paths:
            walk = [0] + list(p) + [dd]
            check(all((walk[i] ^ walk[i + 1]) in Dset for i in range(len(walk) - 1)), 'invalid detour')
        check(len(paths) == q - 1, 'adjacent path count')
    T = min(3 * m[z] - ii[z] for z in outside)
    T_edge = min(T, q - 1)
    return dict(label=label, n=n, d=d, diff_unif=du, walsh_abs=wv, AB=ab, m_min=min(mo), m_max=max(mo),
                T_vertex=T, T_edge=T_edge, T_mixed=T_edge, targets_tested=len(tests),
                konig_mismatches=mism), m, ii, outside


def part_A():
    say('Part A: APN Cayley graphs')
    exp = EXPECTED['A']
    stats = {}
    total_tests = 0
    for n in (3, 5, 7):
        F = GF2n(n)
        q = F.q
        for label, d in apn_exponents(n):
            if n == 7 and not FULL and label not in ('gold3', 'inverse'):
                continue
            mode = 'all' if n <= 5 else 'reps'
            r, m, ii, outside = analyse_apn(n, F, label, d, mode)
            total_tests += r['targets_tested']
            check(r['konig_mismatches'] == 0, 'Konig cut != 3m-i for %s n=%d' % (label, n))
            key = '%d/%s' % (n, label)
            check(exp['T'][key] == r['T_vertex'], 'threshold %s: %s' % (key, r['T_vertex']))
            if r['AB']:
                check(r['T_vertex'] == q // 2 - 2, 'AB threshold != q/2-2')
            else:
                check(r['T_vertex'] <= q // 2 - 4, 'non-AB threshold > q/2-4')
            check(r['T_edge'] == r['T_vertex'], 'edge threshold differs')
            say('  n=%d %-12s AB=%-5s m in [%d,%d]  T_vertex=T_edge=T_mixed=%d  (q/2-2=%d)  targets tested=%d'
                % (n, label, r['AB'], r['m_min'], r['m_max'], r['T_vertex'], q // 2 - 2, r['targets_tested']))
            stats[(n, label)] = (m, ii, outside)
    say('  Part A passed: Konig cut = 3m - i at every tested outside target (%d targets, 0 mismatches)'
        % total_tests)
    return stats


# ----------------------------------------------------------------------------------------------
# Part B: inverse-function exclude multiplicities
# ----------------------------------------------------------------------------------------------
def inverse_table(n, brute):
    F = GF2n(n)
    q, exp, log = F.q, F.exp, F.log
    inv = [0] + [exp[(q - 1 - log[x]) % (q - 1)] for x in range(1, q)]
    mask = F.trmask
    # phi(c): bit i = Tr(c * 2^i); F_2-linear in c
    basis = [sum(parity(F.mul(1 << j, 1 << i) & mask) << i for i in range(n)) for j in range(n)]
    phi = [0] * q
    for c in range(1, q):
        low = c & -c
        phi[c] = phi[c ^ low] ^ basis[low.bit_length() - 1]
    h = [1 - 2 * (PAR16[(v & mask) & 0xFFFF] ^ PAR16[(v & mask) >> 16]) for v in inv]
    Wh = wht(h)
    K = [Wh[phi[c]] for c in range(q)]          # K(c) = sum_x (-1)^{Tr(x + c/x)}, 0^{-1} = 0
    check(K[0] == 0, 'K(0)')
    K3 = [k * k * k for k in K]
    K3[0] = 0
    sumK3 = sum(K3)
    WF = wht(K3)
    G = [WF[phi[inv[y]]] for y in range(q)]
    WG = wht(G)
    q2 = q * q
    N1 = []
    for b in range(q):
        num = WG[phi[b]] - sumK3
        check(num % q2 == 0, 'divisibility by q^2')
        N1.append(q + num // q2)
    check((-sumK3) % q2 == 0, 'axis divisibility')
    N0 = q - sumK3 // q2
    i1 = [0] * q
    for x in range(2, q):
        i1[inv[F.mul(x, x) ^ x]] = 1
    for b in range(q):
        if b != 1:
            check(N1[b] % 6 == 0, 'N(1,b) divisible by 6')
    check(N0 % 6 == 0, 'N(0,1) divisible by 6')
    m1 = [v // 6 for v in N1]
    m0 = N0 // 6
    cuts = [3 * m1[b] - i1[b] for b in range(q) if b != 1]
    T = min(min(cuts), 3 * m0)
    emin = min(min(m1[b] for b in range(q) if b != 1), m0)
    n_att = sum(1 for c in cuts if c == T) + (1 if 3 * m0 == T else 0)
    Kmax = max(abs(K[c] - 1) for c in range(1, q))
    mt = -(-(q - 5 - Kmax) // 6)
    if brute:
        cnt = [0] * q
        cnt0 = 0
        for x in range(q):
            ix = inv[x]
            for y in range(q):
                z = 1 ^ x ^ y
                cnt[ix ^ inv[y] ^ inv[z]] += 1
                if ix ^ inv[y] ^ inv[x ^ y] == 1:
                    cnt0 += 1
        check(all(cnt[b] == N1[b] for b in range(q) if b != 1), 'brute force N(1,b), n=%d' % n)
        check(cnt0 == N0, 'brute force N(0,1), n=%d' % n)
        ib = [0] * q
        for x in range(2, q):
            ib[inv[x] ^ inv[1 ^ x]] = 1
        check(ib == i1, 'brute force i(1,b), n=%d' % n)
    return dict(n=n, T=T, e_min=emin, classes_attaining_T=n_att, max_abs_K_minus_1=Kmax, MT_bound=mt,
                brute=brute)


def part_B():
    say('Part B: inverse function, exclude multiplicities')
    exp = EXPECTED['B']
    for n in (3, 5, 7, 9, 11, 13, 15, 17, 19, 21):
        brute = n <= (11 if FULL else 9)
        r = inverse_table(n, brute)
        e = exp[str(n)]
        check((r['T'], r['e_min']) == (e['T'], e['e_min']), 'inverse table n=%d: %s' % (n, r))
        check(r['e_min'] == -(-r['T'] // 3), 'e_min = ceil(T/3)')
        check(r['max_abs_K_minus_1'] == e['max_abs_K_minus_1'] and r['MT_bound'] == e['MT_bound'],
              'MT bound n=%d' % n)
        if 'classes_attaining_T' in e:
            check(r['classes_attaining_T'] == e['classes_attaining_T'], 'class count n=%d' % n)
        say('  n=%2d  T=%9d  e_min=%7d  MT bound=%7d (max|K-1|=%d)  classes=%d  brute=%s'
            % (n, r['T'], r['e_min'], r['MT_bound'], r['max_abs_K_minus_1'], r['classes_attaining_T'],
               r['brute']))
    say('  Part B passed')


# ----------------------------------------------------------------------------------------------
# Part C: reciprocal graphs over every prime power
# ----------------------------------------------------------------------------------------------
def prime_power(q):
    for p in range(2, q + 1):
        if q % p == 0:
            k, r = 0, q
            while r % p == 0:
                r //= p
                k += 1
            return (p, k) if r == 1 else None
    return None


class GFq:
    """GF(p^k): elements 0..q-1 as base-p digit vectors; primitive polynomial found by search."""

    def __init__(self, p, k):
        self.p, self.k, self.q = p, k, p ** k
        q = self.q
        dig = [[(a // p ** i) % p for i in range(k)] for a in range(q)]
        pw = [p ** i for i in range(k)]
        enc = lambda v: sum(c * w for c, w in zip(v, pw))
        self.add = [[enc([(x + y) % p for x, y in zip(dig[a], dig[b])]) for b in range(q)] for a in range(q)]
        self.neg = [enc([(-x) % p for x in dig[a]]) for a in range(q)]
        exp = None
        if k == 1:
            for g in range(1, p):
                e, x = [], 1
                for _ in range(p - 1):
                    e.append(x)
                    x = x * g % p
                if len(set(e)) == p - 1:
                    exp = e
                    break
        else:
            for c in range(p ** k):
                low = [(c // p ** i) % p for i in range(k)]   # x^k = -sum low_i x^i
                if low[0] == 0:
                    continue
                cur, out = [1] + [0] * (k - 1), []
                for _ in range(q - 1):
                    out.append(enc(cur))
                    top = cur[-1]
                    cur = [0] + cur[:-1]
                    cur = [(cur[i] - top * low[i]) % p for i in range(k)]
                if len(set(out)) == q - 1 and enc(cur) == 1:
                    exp = out
                    break
        check(exp is not None and len(set(exp)) == q - 1, 'GF(%d^%d)' % (p, k))
        self.exp = exp + exp
        self.log = [-1] * q
        for i in range(q - 1):
            self.log[exp[i]] = i
        self.inv = [0] + [self.exp[(q - 1 - self.log[a]) % (q - 1)] for a in range(1, q)]
        # spot-check distributivity
        import random
        rnd = random.Random(1)
        for _ in range(500):
            x, y, z = rnd.randrange(q), rnd.randrange(q), rnd.randrange(q)
            check(self.mul(x, self.add[y][z]) == self.add[self.mul(x, y)][self.mul(x, z)], 'distributivity')

    def mul(self, a, b):
        if a == 0 or b == 0:
            return 0
        return self.exp[self.log[a] + self.log[b]]


def reciprocal_T(q):
    p, k = prime_power(q)
    F = GFq(p, k)
    add, inv = F.add, F.inv
    steps = [(u, inv[u]) for u in range(1, q)]
    stepset = set(steps)
    N0 = set(steps)
    best, nmin = None, 0
    # targets up to the automorphisms (x, y) -> (l x, y / l) and (x, y) -> (y, x): (1, t), t in F_q
    for t in range(q):
        if (1, t) in stepset:
            continue
        Nz = {(add[1][a], add[t][b]) for (a, b) in steps}
        common = N0 & Nz
        R = Nz - common
        adj = {}
        for x in N0 - common:
            ax, bx = x
            adj[x] = [y for y in ((add[ax][a], add[bx][b]) for (a, b) in steps) if y in R]
        c = len(common) + max_matching(adj)
        if best is None or c < best:
            best, nmin = c, 1
        elif c == best:
            nmin += 1
    return best, nmin


def family_formula(q):
    p, k = prime_power(q)
    s = math.isqrt(q)
    if p == 2 and k % 2 == 0:
        return 'binary square', q // 2 - s - (1 if (k // 2) % 2 == 0 else 0)
    if p == 3:
        # 3 * ceil((q + 1 - 2 sqrt q) / 6) - 3 = M/2 - 3, M the least multiple of 6 with M >= q + 1 - 2 sqrt q
        M = 0
        while True:
            M += 6
            d = q + 1 - M
            if d <= 0 or d * d <= 4 * q:
                break
        return '3^j', M // 2 - 3
    if p >= 5 and k % 2 == 0:
        return 'odd square', (q - 3) // 2 - s - (2 if (p % 6 == 5 and (k // 2) % 2 == 0) else 0)
    return None, None


def tate_identity():
    """(U:V:W) = (t(t-1)X : -(t-1)(X+Z) : t^2 (X+Y+Z-tX)), c = -1/t, b = c + c^2.
    Check t^2 * [V^2 W + (1-c) U V W - b V W^2 - U^3 + b U^2 W] = -t^4 (t-1)^2 [S P - t X Y Z]
    as a polynomial identity: degree <= 3 in each of X, Y, Z and <= 8 in t (after clearing 1/t),
    so agreement on a 5 x 5 x 5 x 12 grid with t != 0 proves it."""
    for t in range(1, 13):
        c = Fr(-1, t)
        b = c + c * c
        for X in range(-2, 3):
            for Y in range(-2, 3):
                for Z in range(-2, 3):
                    S = X + Y + Z
                    P = X * Y + Y * Z + Z * X
                    U = t * (t - 1) * X
                    V = -(t - 1) * (X + Z)
                    W = t * t * (S - t * X)
                    lhs = t * t * (V * V * W + (1 - c) * U * V * W - b * V * W * W - U ** 3 + b * U * U * W)
                    rhs = -t ** 4 * (t - 1) ** 2 * (S * P - t * X * Y * Z)
                    if lhs != rhs:
                        return False
    return True


def part_C():
    say('Part C: reciprocal graphs Cay(F_q^2, {(u,1/u)})')
    check(tate_identity(), 'Tate normal form identity')
    say('  Tate normal form identity: holds (exact integer grid check)')
    exp = EXPECTED['C']['T']
    qs = [q for q in range(2, QMAX + 1) if prime_power(q)] + EXTRA_Q
    devs, fam_count = [], {}
    for q in qs:
        T, nmin = reciprocal_T(q)
        check(exp.get(str(q)) == T, 'T(%d) = %d, expected %s' % (q, T, exp.get(str(q))))
        line = '  q=%4d  T=%4d' % (q, T)
        if q >= 13:
            dev = T - (q / 2 - math.sqrt(q))
            # exact test of -7/2 <= T - q/2 + sqrt q < 11/2:  2T - q + 7 >= -2 sqrt q ... done exactly
            lo_ok = (2 * T - q + 7 >= 0) or (2 * T - q + 7) ** 2 <= 4 * q   # 2T-q+7 >= -2 sqrt q
            hi_ok = (11 + q - 2 * T > 0) and ((11 + q - 2 * T) ** 2 > 4 * q)  # 2 sqrt q < 11+q-2T
            check(lo_ok and hi_ok, 'bound fails at q=%d' % q)
            devs.append((dev, q))
            line += '  T-(q/2-sqrt q)=%+.4f' % dev
        fam, pred = family_formula(q)
        if fam:
            check(pred == T, 'family %s formula fails at q=%d' % (fam, q))
            fam_count[fam] = fam_count.get(fam, 0) + 1
            line += '  [%s formula: %d]' % (fam, pred)
        say(line)
    say('  %d prime powers q >= 13 (q <= %d, plus %s) inside the bound; min deviation %+.4f (q=%d), max %+.4f (q=%d)'
        % (len(devs), QMAX, EXTRA_Q, min(devs)[0], min(devs)[1], max(devs)[0], max(devs)[1]))
    say('  exact families checked: %s' % fam_count)
    # values in data/expected.json beyond qmax (from cleanroom/recip_cuts.py) are checked against the bound
    for qs_, T in exp.items():
        q = int(qs_)
        if q >= 13:
            check((2 * T - q + 7 >= 0 or (2 * T - q + 7) ** 2 <= 4 * q) and (11 + q - 2 * T) ** 2 > 4 * q
                  and 11 + q - 2 * T > 0, 'recorded T(%d) outside the bound' % q)
            fam, pred = family_formula(q)
            if fam:
                check(pred == T, 'recorded T(%d) vs %s formula' % (q, fam))
    say('  recorded values up to q=1331 (data/expected.json) also inside the bound and match the families')
    say('  Part C passed')


# ----------------------------------------------------------------------------------------------
# Part D: random station failures
# ----------------------------------------------------------------------------------------------
def Bf(f):
    return 2 * f ** 3 + 3 * f ** 4 - 6 * f ** 5 + 2 * f ** 6


def Af(f):
    return f ** 2


def physical_outage(D, Dset, z, f):
    paths = [(a,) for a in D if (a ^ z) in Dset]
    for a in D:
        for c in D:
            b = a ^ c
            if b == 0 or b == z:
                continue
            if (b ^ z) in Dset:
                paths.append((a, b))
    par = {}

    def find(u):
        while par[u] != u:
            par[u] = par[par[u]]
            u = par[u]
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
    prob = Fr(1)
    for ps in comps.values():
        verts = sorted({u for p in ps for u in p})
        idx = {u: i for i, u in enumerate(verts)}
        pm = [sum(1 << idx[u] for u in p) for p in ps]
        tot = Fr(0)
        for mask in range(1 << len(verts)):
            if all((mask & s) != s for s in pm):
                k = bin(mask).count('1')
                tot += (1 - f) ** k * f ** (len(verts) - k)
        prob *= tot
    return prob


def part_D(statsA):
    say('Part D: random station failures')
    exp = EXPECTED['D']
    tests = 0
    for n, label in ((3, 'gold3'), (3, 'inverse'), (5, 'gold3'), (5, 'inverse')):
        m, ii, outside = statsA[(n, label)]
        F = GF2n(n)
        q = F.q
        d = 3 if label == 'gold3' else q - 2
        S = [x | (F.power(x, d) << n) for x in range(q)]
        D = S[1:]
        Dset = set(D)
        for z in outside:
            for f in (Fr(1, 2), Fr(1, 3)):
                pr = physical_outage(D, Dset, z, f)
                check(pr == Bf(f) ** (m[z] - ii[z]) * Af(f) ** ii[z], 'block law n=%d %s z=%d' % (n, label, z))
                tests += 1
    check(tests == exp['block_law_tests'], 'block-law test count')
    say('  block law B(f)^(m-i) A(f)^i equals the physical brute force in %d exact tests (f = 1/2, 1/3)' % tests)
    # mean conditional outage at f = 1/2 over outside targets, Gold cubic vs inverse
    f = Fr(1, 2)
    ratios = {}
    for n in (3, 5, 7):
        means = {}
        for label in ('gold3', 'inverse'):
            m, ii, outside = statsA[(n, label)]
            means[label] = sum(Bf(f) ** (m[z] - ii[z]) * Af(f) ** ii[z] for z in outside) / len(outside)
        ratios[n] = means['inverse'] / means['gold3']
        say('  n=%d  mean outage at f=1/2: cubic %.11g  inverse %.11g  ratio %.3f'
            % (n, float(means['gold3']), float(means['inverse']), float(ratios[n])))
        if n == 7:
            q = 128
            EX = Fr(q * q * q * (q - 1), 2) * Fr(1, 4) * means['gold3']
            say('  7-bit Gold graph, f=1/2: E[X] = %.5g, so P(every surviving pair within 3 hops) >= %.6f'
                % (float(EX), float(1 - EX)))
            check(abs(float(EX) - exp['EX_gold7_f_half']) < 1e-9, 'E[X] at q=128')
    # E[X] at c = 0 for AB hosts: q v^2 = 3 ln q + ln ln q
    # 1 - B(1 - v) as an exact polynomial in v (B(1) = 1, B'(1) = 0)
    coeffs = [Fr(0)] * 7                          # B(1 - v) = sum coeffs[i] v^i
    for e, cf in ((3, 2), (4, 3), (5, -6), (6, 2)):
        for i in range(e + 1):
            coeffs[i] += cf * math.comb(e, i) * (-1) ** i
    check(coeffs[0] == 1 and coeffs[1] == 0, 'B(1) = 1, B\'(1) = 0')
    for n in (7, 15, 31, 255):
        q = 2.0 ** n
        lnq = n * math.log(2)
        v = math.sqrt((3 * lnq + math.log(lnq)) / q)
        oneminusB = -sum(float(coeffs[i]) * v ** i for i in range(2, 7))
        logB = math.log1p(-oneminusB)
        logA = 2 * math.log1p(-v)
        m = (q - 2) / 6
        P = (q - 1) * (q - 2) / 2
        tot = q * (q - 1)
        logsum = (m - 1) * logB + math.log((tot - P) * math.exp(logB) + P * math.exp(logA))
        EX = math.exp(2 * math.log(q) - math.log(2) + 2 * math.log(v) + logsum)
        say('  AB host, n=%3d bits, c=0: E[X] = %.4f' % (n, EX))
        check(abs(EX - exp['EX_c0'][str(n)]) < 1e-3 * exp['EX_c0'][str(n)], 'E[X] n=%d' % n)
    say('  Part D passed')


if __name__ == '__main__':
    say('verify.py  full=%s  qmax=%d' % (FULL, QMAX))
    stats = part_A()
    part_B()
    part_C()
    part_D(stats)
    say('ALL CHECKS PASSED')
