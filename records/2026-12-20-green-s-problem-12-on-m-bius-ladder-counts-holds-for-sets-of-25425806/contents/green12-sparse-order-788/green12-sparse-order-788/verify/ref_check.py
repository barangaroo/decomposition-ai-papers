"""Referee's own exact checker for the sparse-range certificates.

Written by the independent referee from its own derivation of psi and of the K-branches (stated in Section 3 of the paper);
shares no code with generator/certify.py or verify/check_certs.py. Method: exact real-root isolation by Sturm sequences over Fraction
(not Bernstein bisection). On [hmin, C] it isolates every root of R, F and of each branch-minus-line polynomial,
separates roots of different polynomials (gcd test for common roots), and evaluates the branch-validity condition
at a rational point of every open gap between consecutive roots. Each polynomial has constant nonzero sign on each
gap, so the condition holds on the gap; all conditions are closed, so it holds on [hmin, C].

Usage: python ref_check.py CERTDIR N [N ...]          (checks every required pair for each N)
       python ref_check.py CERTDIR N:m [N:m ...]        (checks single pairs)
Refuses python -O. Exit 0 only if everything passes.
"""
import sys, json
from fractions import Fraction as Q

if not __debug__:
    sys.exit('refusing to run under python -O')

class Fail(Exception):
    pass

def need(cond, msg):
    if not cond:
        raise Fail(msg)

# ---------------- polynomials: dict-free lists, index = power ----------------
def trim(p):
    p = list(p)
    while p and p[-1] == 0:
        p.pop()
    return p

def add(*ps):
    n = max(len(p) for p in ps)
    return trim([sum((p[i] if i < len(p) else 0) for p in ps) for i in range(n)])

def mul(p, q):
    if not p or not q:
        return []
    out = [Q(0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            out[i + j] += a * b
    return trim(out)

def sc(c, p):
    return trim([c * a for a in p])

def ev(p, x):
    v = Q(0)
    for a in reversed(p):
        v = v * x + a
    return v

def deriv(p):
    return trim([i * p[i] for i in range(1, len(p))])

def divmod_poly(a, b):
    a = list(a); qt = [Q(0)] * max(len(a) - len(b) + 1, 1)
    while len(a) >= len(b) and a:
        c = a[-1] / b[-1]; k = len(a) - len(b); qt[k] = c
        for i, bi in enumerate(b):
            a[i + k] -= c * bi
        a = trim(a)
    return trim(qt), a

def gcd(a, b):
    a, b = trim(a), trim(b)
    while b:
        a, b = b, divmod_poly(a, b)[1]
    return sc(1 / a[-1], a) if a else a

def squarefree(p):
    g = gcd(p, deriv(p))
    return divmod_poly(p, g)[0] if len(g) > 1 else p

def sturm(p):
    seq = [p, deriv(p)]
    while len(seq[-1]) > 1:
        r = divmod_poly(seq[-2], seq[-1])[1]
        if not r:
            break
        seq.append(sc(-1, r))
    return seq

def var(seq, x):
    s = [v for v in (ev(p, x) for p in seq) if v != 0]
    return sum(1 for i in range(len(s) - 1) if (s[i] > 0) != (s[i + 1] > 0))

def count(seq, a, b):  # distinct roots in (a, b]
    return var(seq, a) - var(seq, b)

def isolate(p, a, b):
    """roots of p in (a, b]: list of (lo, hi) with exactly one root in (lo, hi] (lo == hi means exact root)."""
    p = squarefree(trim(p))
    if len(p) <= 1:
        return [], p
    S = sturm(p); out = []; stack = [(a, b)]
    while stack:
        lo, hi = stack.pop(); n = count(S, lo, hi)
        if n == 0:
            continue
        if n == 1:
            out.append((lo, hi)); continue
        mid = (lo + hi) / 2
        stack += [(lo, mid), (mid, hi)]
    return sorted(out), p

def refine(p, S, box):
    lo, hi = box
    if lo == hi:
        return box
    mid = (lo + hi) / 2
    if ev(p, mid) == 0:
        return (mid, mid)
    return (lo, mid) if count(S, lo, mid) == 1 else (mid, hi)

def all_hold_on(polys, cond, l, u):
    """cond(values dict) must hold on every open gap between consecutive roots of the polys in [l,u]."""
    boxes = []  # [lo, hi, key]
    info = {}
    for key, p in polys.items():
        bx, sf = isolate(p, l, u)
        info[key] = (sf, sturm(sf) if len(sf) > 1 else None)
        boxes += [[lo, hi, key] for lo, hi in bx]
    # box = [lo, hi, key, frozen]; a frozen box is a merged common root of several polynomials
    boxes = [b + [False] for b in boxes]
    for _ in range(600):
        boxes.sort(key=lambda b: (b[0], b[1]))
        changed = False
        for b in boxes:
            if b[0] <= l and b[1] > b[0] and not b[3]:
                sf, S = info[b[2]]; b[0], b[1] = refine(sf, S, (b[0], b[1])); changed = True
        i = 0
        while i < len(boxes) - 1:
            A, B = boxes[i], boxes[i + 1]
            if B[0] <= A[1]:  # not strictly separated
                changed = True
                tiny = all(X[1] - X[0] < Q(1, 10**40) for X in (A, B))
                if tiny and A[2] != B[2]:
                    g = gcd(info[A[2]][0], info[B[2]][0])
                    lo, hi = max(A[0], B[0]), min(A[1], B[1])
                    if len(g) > 1 and lo <= hi and count(sturm(g), lo - Q(1, 10**90), hi) >= 1:
                        boxes[i] = [min(A[0], B[0]), max(A[1], B[1]), A[2], True]; del boxes[i + 1]; continue
                need(not (A[3] and B[3]) or A[2] != B[2], 'frozen overlap')
                for X in (A, B):
                    if X[1] > X[0] and not X[3]:
                        sf, S = info[X[2]]; X[0], X[1] = refine(sf, S, (X[0], X[1]))
                if all(X[1] == X[0] or X[3] for X in (A, B)) and not (tiny and A[2] != B[2]):
                    raise Fail('cannot separate exact/frozen boxes')
            i += 1
        if not changed:
            break
    else:
        raise Fail('could not separate roots')
    edges = [l] + [x for b in boxes for x in (b[0], b[1])] + [u]
    samples = []
    for i in range(0, len(edges) - 1, 2):
        a, b = edges[i], edges[i + 1]
        need(a <= b, 'box ordering')
        if a < b:
            samples.append((a + b) / 2)
    need(samples, 'no sample points')
    for s in samples:
        vals = {k: ev(p, s) for k, p in polys.items()}
        if not cond(vals):
            return False, s
    return True, None

# ---------------- the mathematics (referee's derivation) ----------------
H = [Q(0), Q(1)]

def ymin(N, m, mode):
    C = Q(N, m)
    if mode == 'gen':
        return C * C / N + (N - C) ** 2 / (N * (N - 1))
    need(mode == 'int', f'unknown mode {mode}')
    tot = m * m - m; base = tot // (N - 1); extra = tot - base * (N - 1)
    E = m * m + extra * (base + 1) ** 2 + (N - 1 - extra) * base ** 2
    return Q(N * E, m ** 4)

def branch_polys(N, m, a, b, r, al, sl):
    C = Q(N, m); q = Q(1, m)
    h2, h3, h4 = mul(H, H), mul(H, mul(H, H)), mul(mul(H, H), mul(H, H))
    R = [-r * r, -Q(7, 3) * r, Q(1, 12)]
    lin = add(sc(108 * (Q(64, 9) * a * b + Q(8, 3) * b * r), h2), sc(-144 * b, h3),
              sc(-108 * (Q(32, 9) * a * a * b + Q(4, 3) * b * b), H))
    hm = [-6 * r, Q(1)]
    base = add(lin, sc(-C * C, mul(h2, mul(hm, hm))))
    line = [al, sl]
    Ch = [C, Q(-1)]
    Kold = add(h4, sc(4 * q - 2 * q * q, mul(h2, mul(Ch, Ch))), sc(q * q, mul(mul(Ch, Ch), mul(Ch, Ch))))
    P = add([q * C * C], sc(1 / (1 - q), mul([-q * C, Q(1)], [-q * C, Q(1)])))
    F = add(sc(Q(m * m), P), [2 * C * C, -3 * C * m])
    Knew0 = sc(q * q, add(sc(3 * m * C * C, P), [-2 * C ** 4]))
    Knew = add(Knew0, sc(q * q / ((m - 1) * (m - 2)), mul(F, F)))
    polys = {'R': R, 'F': F,
             'old': add(base, sc(108, mul(R, Kold)), sc(-1, line)),
             'new0': add(base, sc(108, mul(R, Knew0)), sc(-1, line)),
             'new': add(base, sc(108, mul(R, Knew)), sc(-1, line)),
             'up': add(base, sc(108 * C * C, mul(R, h2)), sc(-1, line))}
    return polys

def cond(v):
    lowok = v['R'] >= 0 and (v['old'] >= 0 or v['new0'] >= 0 or (v['F'] >= 0 and v['new'] >= 0))
    upok = v['R'] <= 0 and v['up'] >= 0
    return lowok or upok

def check_pair(N, m, rec):
    need(m >= 3, 'm >= 3 required for the new branches')
    need(rec and rec.get('certs'), f'no certificate N={N} m={m}')
    C = Q(N, m); hmin = C * (2 * m - 1) / (m * m)
    y = ymin(N, m, rec['mode'])
    pieces = rec['certs']
    need(Q(pieces[0]['y0']) <= y, f'start {pieces[0]["y0"]} above ymin {y}')
    for i, c in enumerate(pieces):
        y0, y1 = Q(c['y0']), Q(c['y1'])
        if i:
            need(y0 <= Q(pieces[i - 1]['y1']), 'gap between pieces')
        need(y0 < y1, 'empty piece')
        a, b, r, al, sl = (Q(c[k]) for k in ('a', 'b', 'r', 'al', 'sl'))
        need(b >= 0 and r >= 0, 'b or r negative')
        need(al + sl * y0 > 108 and al + sl * y1 > 108, 'line not above 108 at piece ends')
        ok, s = all_hold_on(branch_polys(N, m, a, b, r, al, sl), cond, hmin, C)
        need(ok, f'psi-branch below line at h={s} (N={N} m={m} piece {i})')
    need(Q(pieces[-1]['y1']) >= C, 'pieces stop below C')
    return len(pieces)

def required(N):
    return [m for m in range(1, N) if 19 * m < 2 * N and m ** 10 > N ** 6]

if __name__ == '__main__':
    d = sys.argv[1]; tot = 0
    for arg in sys.argv[2:]:
        if ':' in arg:
            N, m = map(int, arg.split(':')); data = json.load(open(f'{d}/N{N}.json'))
            need(m in required(N), f'{N}:{m} is not a required pair')
            n = check_pair(N, m, data[str(m)]); tot += n
            print(f'N={N} m={m} mode={data[str(m)]["mode"]} pieces={n} OK', flush=True)
        else:
            N = int(arg); data = json.load(open(f'{d}/N{N}.json'))
            need(sorted(int(k) for k in data) == required(N), f'pair list mismatch at N={N}')
            for m in required(N):
                tot += check_pair(N, m, data[str(m)])
            print(f'N={N} pairs={len(required(N))} OK', flush=True)
    print('REFEREE CHECK ALL OK, y-pieces', tot)
