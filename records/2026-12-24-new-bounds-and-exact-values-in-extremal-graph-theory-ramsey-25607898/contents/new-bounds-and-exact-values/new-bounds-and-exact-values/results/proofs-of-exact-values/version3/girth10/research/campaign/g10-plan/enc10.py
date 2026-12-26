#!/usr/bin/env python3
"""Collinearity-graph encoder for girth >= 10, a leaner and stronger version of encode_multi.py
(claude/exact-g10-c).  Proofs: README.md.  Same setting, same cases (encode_multi.cases):
exactly E edges, all columns of size >= 2, the big columns (size > 3) given by `bigs`, row 0 the root.

Usage: enc10.py m n E bigs out.cnf --w0=D --t0=T [--thru=i,..] [--rowmin=R]
"""
import itertools, sys
from encode_col import Enc, counter
from encode_multi import cases, params


def tot(enc, lits, cap, up=True, down=False):
    """unary totalizer with outputs 1..min(cap,len): o[t-1].  up: >= t true => o[t-1];
    down: o[t-1] => at least t true.  Repeated literals count repeatedly."""
    if len(lits) == 1: return list(lits)
    h = len(lits) // 2
    A, B = tot(enc, lits[:h], cap, up, down), tot(enc, lits[h:], cap, up, down)
    o = [enc.new() for _ in range(min(cap, len(lits)))]
    for i in range(len(A) + 1):
        for j in range(len(B) + 1):
            if up and i + j:
                enc.add(([-A[i - 1]] if i else []) + ([-B[j - 1]] if j else []) + [o[min(i + j, len(o)) - 1]])
            # A <= i and B <= j => o <= i+j; an operand equal to its cap gives no upper bound
            if down and i + j < len(o) and (i < len(A) or i == h) and (j < len(B) or j == len(lits) - h):
                enc.add(([A[i]] if i < len(A) else []) + ([B[j]] if j < len(B) else []) + [-o[i + j]])
    return o


def build(m, n, E, bigs, w0, t0, thru=(), rowmin=0, sym=True):
    enc = Enc()
    t3, edges, W, q, slack = params(m, n, E, bigs)
    V, P = range(m), list(itertools.combinations(range(m), 2))
    g = {}
    for a, b in P: g[a, b] = g[b, a] = enc.new()
    y = [[enc.new() for _ in V] for _ in bigs]
    s = []
    for i, size in enumerate(bigs):
        enc.card('equals', y[i], size)
        si = {}
        for a, b in P:
            v = si[a, b] = si[b, a] = enc.new()
            enc.add([-v, y[i][a]]); enc.add([-v, y[i][b]]); enc.add([v, -y[i][a], -y[i][b]]); enc.add([-v, g[a, b]])
        s.append(si)
    for si, sj in itertools.combinations(s, 2):
        for p in P: enc.add([-si[p], -sj[p]])
    h, z = {}, {}
    for a, b in P:
        z[a, b] = z[b, a] = enc.new()                      # pair inside a column of size 3
        enc.add([-z[a, b], g[a, b]])
        for si in s: enc.add([-z[a, b], -si[a, b]])
        others = [c for c in V if c not in (a, b)]
        for c in others:
            v = h[a, b, c] = enc.new()
            enc.add([-v, g[a, c]]); enc.add([-v, g[b, c]]); enc.add([v, -g[a, c], -g[b, c]])
            for i in range(len(bigs)): enc.add([-s[i][a, b], -v, y[i][c]])
            enc.add([-v, -g[a, b], z[a, b]] + [si[a, b] for si in s])     # triangle
        for c, d in itertools.combinations(others, 2):
            enc.add([-h[a, b, c], -h[a, b, d]] + [si[a, b] for si in s])
    zs = [z[p] for p in P]
    if t3 == 0:
        for v in zs: enc.add([-v])
    else:
        o = tot(enc, zs, 3 * t3 + 1)
        if len(o) > 3 * t3: enc.add([-o[3 * t3]])
    enc.add([tot(enc, [g[p] for p in P], edges, up=False, down=True)[edges - 1]] if edges <= len(P) else [])
    ge = [counter(enc, [g[a, b] for b in V if b != a]) for a in V]
    at = lambda a, t: [] if t > m - 1 else [ge[a][t]]      # clause part "w_a >= t", t >= 1
    # row degree = w - #(size-3 columns) - sum over big columns (size-2) >= rowmin
    if rowmin:
        for a in V:
            zz = tot(enc, [z[a, b] for b in V if b != a], m - 1)
            for r in range(min(3, len(bigs) + 1)):
                for I in itertools.combinations(range(len(bigs)), r):
                    x = rowmin + sum(bigs[i] - 2 for i in I)
                    for t in range(0, min(t3, (m - 1) // 2) + 1):
                        enc.add([-y[i][a] for i in I] + ([-zz[2 * t - 2]] if t else []) + at(a, x + t))
    # Lemma 2 budget
    budget = slack // 2
    if budget < 0: enc.add([])
    cost = []
    for a in V:
        for i in range(1, m):
            if q + 1 + i <= m - 1: cost.append((ge[a][q + 1 + i], i))
            if 1 <= q - i + 1 <= m - 1: cost.append((-ge[a][q - i + 1], i))
    for a, b in P:
        v = enc.new()
        enc.add([v, g[a, b]] + [h[a, b, c] for c in V if c not in (a, b)]); cost.append((v, 1))
    lits = []
    for v, w in cost:
        if w > budget: enc.add([-v])
        else: lits += [v] * w
    if 0 < budget < len(lits): enc.add([-tot(enc, lits, budget + 1)[budget]])
    if sym:
        for b in range(1, m): enc.add([g[0, b] if b <= w0 else -g[0, b]])
        for a in (range(bigs[0]) if bigs else V):
            if a and w0 + 1 <= m - 1: enc.add([-ge[a][w0 + 1]])
        blocks, k = {}, 1
        for i in ((0,) if bigs else ()) + tuple(thru):
            blocks[i] = list(range(k, k + bigs[i] - 1)); k += bigs[i] - 1
        pairs = [[k + 2 * i, k + 2 * i + 1] for i in range(t0)]
        singles = list(range(k + 2 * t0, w0 + 1))
        assert k + 2 * t0 - 1 <= w0
        for i in range(len(bigs)):
            if i in blocks:
                for a in V: enc.add([y[i][a] if a == 0 or a in blocks[i] else -y[i][a]])
            else: enc.add([-y[i][0]])
        groups = list(blocks.values()) + pairs
        for a, b in itertools.combinations(range(1, w0 + 1), 2):
            enc.add([g[a, b] if any(a in B and b in B for B in groups) else -g[a, b]])
        for v in range(w0 + 1, m - 1):                      # parents nondecreasing
            for i in range(1, w0 + 1):
                for j in range(1, i): enc.add([-g[i, v], -g[j, v + 1]])
                enc.add([g[k_, v] for k_ in range(1, w0 + 1)] + [-g[i, v + 1]])
        noninc = lambda a, b, pre=(): [enc.add(list(pre) + [-ge[b][t], ge[a][t]]) for t in range(1, m)]
        for B in groups:                                    # (S1)
            for a, b in zip(B, B[1:]): noninc(a, b)
        for a, b in zip(pairs, pairs[1:]): noninc(a[0], b[0])   # (S2)
        for a, b in zip(singles, singles[1:]): noninc(a, b)
        R = range(w0 + 1, m)
        if w0:                                              # (S3)
            for v in range(w0 + 1, m - 1): noninc(v, v + 1, (-g[1, v], -g[1, v + 1]))
            qv = {}
            for v in R:
                for c in R:
                    if c != v:
                        x = qv[v, c] = enc.new()            # c is a child of 1 adjacent to v
                        enc.add([-x, g[v, c]]); enc.add([-x, g[1, c]]); enc.add([x, -g[v, c], -g[1, c]])
            for v in range(w0 + 1, m - 1):
                for i in range(2, w0 + 1):
                    for c in R:
                        if c not in (v, v + 1):
                            enc.add([-g[i, v], -g[i, v + 1], -qv[v + 1, c]] + [qv[v, d] for d in range(w0 + 1, c + 1) if d not in (v,)])
    return enc, g, y


def main():
    pos = [a for a in sys.argv[1:] if not a.startswith('--')]
    opt = dict(a[2:].split('=') for a in sys.argv[1:] if a.startswith('--'))
    assert not set(opt) - {'w0', 't0', 'thru', 'rowmin'}
    m, n, E = map(int, pos[:3]); bigs = () if pos[3] == '0' else tuple(map(int, pos[3].split(',')))
    thru = tuple(map(int, opt['thru'].split(','))) if 'thru' in opt else ()
    case = (int(opt['w0']), int(opt['t0']), thru)
    assert case in cases(m, n, E, bigs), 'not a case of this profile'
    enc, _, _ = build(m, n, E, bigs, *case, rowmin=int(opt.get('rowmin', 0)))
    with open(pos[4], 'w') as f:
        f.write('p cnf %d %d\n' % (enc.nv, len(enc.clauses)))
        f.write(''.join(' '.join(map(str, c)) + ' 0\n' for c in enc.clauses))


if __name__ == '__main__': main()
