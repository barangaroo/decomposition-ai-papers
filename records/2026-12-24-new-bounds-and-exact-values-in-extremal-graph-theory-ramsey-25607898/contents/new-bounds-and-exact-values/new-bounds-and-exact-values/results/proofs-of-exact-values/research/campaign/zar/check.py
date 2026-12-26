#!/usr/bin/env python3
"""Exact checker for z(23,25)<=121 and z(24,26)<=129. Standard library, integers only.
Shares no code with the generators (gen_*.py). See README.md for the proof it implements."""
import json, os, itertools
from collections import Counter
HERE = os.path.dirname(os.path.abspath(__file__))
CERTS = os.path.join(HERE, '../../results/zarankiewicz-rect/certs')

def need(c, msg):
    if not c: raise SystemExit('FAIL: ' + msg)

def pairs(x): return x * (x - 1) // 2

def column_sequences(P, L, e):
    """All non-increasing (d_1..d_L), 0<=d_j<=P, sum e, sum C(d_j,2)<=C(P,2), built one column at a time.
    Prune only on: remaining sum unreachable, or pair total already too large
    (completing r columns with sum s costs at least s(s-r)/(2r) pairs, by convexity)."""
    cap = pairs(P); out = []
    def go(j, last, s, c, pre):
        r = L - j
        if r == 0:
            if s == 0 and c >= 0: out.append(tuple(pre))
            return
        for d in range(min(last, s), -1, -1):
            if d * r < s: break
            c2, s2, r2 = c - pairs(d), s - d, r - 1
            if c2 < 0: continue
            if r2 and s2 * (s2 - r2) > 2 * r2 * c2: continue
            pre.append(d); go(j + 1, d, s2, c2, pre); pre.pop()
    go(0, P, e, cap, [])
    return out

def row_types(ks, ns, reach):
    return [t for t in itertools.product(*[range(min(n, reach // (k - 1) if k > 1 else n) + 1) for k, n in zip(ks, ns)])
            if sum(c * (k - 1) for c, k in zip(t, ks)) <= reach]

def quantities(ks, ns):
    """Right-hand sides, in certificate order: equalities, then same-class caps, then cross-class caps."""
    K = len(ks)
    return [k * n for k, n in zip(ks, ns)] + [pairs(n) for n in ns] + [ns[i] * ns[j] for j in range(K) for i in range(j)]

def vec(t):
    K = len(t)
    return list(t) + [pairs(c) for c in t] + [t[i] * t[j] for j in range(K) for i in range(j)]

def dot(a, b):
    need(len(a) == len(b), 'length'); return sum(x * y for x, y in zip(a, b))

def refute(P, L, e, fn):
    certs = {}
    for line in open(os.path.join(HERE, fn)):
        r = json.loads(line); certs[tuple(map(tuple, r['seq']))] = r
    seqs = column_sequences(P, L, e); need(len(set(seqs)) == len(seqs), 'dup'); left = []; ntypes = 0
    for s in seqs:
        need(sum(s) == e and len(s) == L, 'seq')
        cnt = Counter(s); ks = sorted(cnt, reverse=True); ns = [cnt[k] for k in ks]; key = tuple(zip(ks, ns))
        if key not in certs: left.append(key); continue
        r = certs.pop(key); a, w = r['alpha'], r['w']
        need(type(a) is int and all(type(x) is int for x in w), 'ints')
        need(all(x >= 0 for x in w[len(ks):]), 'sign')
        T = row_types(ks, ns, P - 1); ntypes += len(T)
        need(all(a + dot(w, vec(t)) >= 0 for t in T), 'F>=0 %s' % (key,))
        need(a * P + dot(w, quantities(ks, ns)) < 0, 'total<0 %s' % (key,))
    need(not certs, 'unused certificates')
    print(f'({P},{L}) e={e}: {len(seqs)} column sequences, {len(seqs)-len(left)} refuted ({ntypes} type inequalities), left: {left}')
    return left

def survivor():
    P = 23; ks, ns = (6, 5, 4), (3, 16, 6); T = row_types(ks, ns, 22); q = quantities(ks, ns); ub = {}
    for line in open(os.path.join(HERE, 'survivor_bounds.jsonl')):
        r = json.loads(line); a, w, t0 = r['alpha'], r['w'], tuple(r['type'])
        need(all(type(x) is int for x in w + [a]) and all(x >= 0 for x in w[3:]), 'ub ints/sign')
        need(all(a + dot(w, vec(t)) >= 0 for t in T), 'ub F>=0')
        f = a + dot(w, vec(t0)); tot = a * P + dot(w, q); need(f > 0 and tot >= 0, 'ub values')
        ub[t0] = tot // f                      # x_{t0} * F(t0) <= sum x_t F(t) <= tot
    need(set(ub) == set(T), 'ub covers all types')
    live = [t for t in T if ub[t] > 0]; V = [vec(t) for t in live]; sols = []
    for x in itertools.product(*[range(ub[t] + 1) for t in live]):
        if sum(x) != P: continue
        tot = [sum(n * v[i] for n, v in zip(x, V)) for i in range(9)]
        if tot[:3] == q[:3] and all(a <= b for a, b in zip(tot[3:], q[3:])):
            sols.append({t: n for t, n in zip(live, x) if n})
    print('survivor {6:3,5:16,4:6}:', len(live), 'live types,', len(sols), 'solutions')
    for s in sols:
        need(all(t[0] <= 2 for t in s) and sum(n for t, n in s.items() if t[0] == 2) == 3, 'three double rows')
        D = sum(n * t[2] for t, n in s.items() if t[0] == 2)
        if D > 6: why = f'double rows need {D} > 6 columns of size 4'
        else:
            bad = [t for t in s if t[0] == 1 and t[2] >= 2]
            need(D == 6 and bad, 'solution not killed'); why = f'D=6 and row type {bad[0]} meets two 4-columns'
        print('  ', s, '->', why)

def g6(line):
    b = [ord(c) - 63 for c in line.strip()]
    n, b = (b[0], b[1:]) if b[0] < 63 else ((b[1] << 12) | (b[2] << 6) | b[3], b[4:])
    bits = ''.join(format(x, '06b') for x in b); it = iter(bits)
    return n, [(i, j) for j in range(n) for i in range(j) if next(it) == '1']

def witness(m, n, e):
    N, E = g6(open(os.path.join(CERTS, f'z22_m{m}_n{n}_e{e}.g6')).read()); need(N == m + n and len(set(E)) == e, 'size')
    adj = {v: set() for v in range(N)}
    for i, j in E: adj[i].add(j); adj[j].add(i)
    side = {}
    for r in range(N):                         # any unvisited component is put on either side; must give (m,n)
        if r in side: continue
        side[r] = 0; st = [r]
        while st:
            u = st.pop()
            for v in adj[u]:
                if v not in side: side[v] = 1 - side[u]; st.append(v)
    need(all(side[i] != side[j] for i, j in E), 'bipartite')
    need(sorted(Counter(side.values()).values()) == sorted((m, n)), 'parts')
    need(all(len(adj[u] & adj[v]) <= 1 for u in range(N) for v in range(u)), 'C4-free')
    print(f'witness ({m},{n}) with {e} edges: OK')

if __name__ == '__main__':
    witness(23, 25, 121); witness(24, 26, 129)
    need(refute(24, 26, 130, 'farkas_24_26_130.jsonl') == [], '(24,26) leftovers')
    need(refute(23, 25, 122, 'farkas_23_25_122.jsonl') == [((6, 3), (5, 16), (4, 6))], '(23,25) leftovers')
    survivor()
    print('PASS: z(23,25)=121 and z(24,26)=129')
