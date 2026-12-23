"""Exhaustive case split, no symmetry assumed: is there D in ER_q (q prime), |D|=2q-1, leaving min degree >= q-1?
Write t_i = |D meet polar line of i|. Kept i: t_i <= 2 (<= 1 if i is absolute). Take h in D with t_h = T maximal over D.
Up to PGL(2,q), h is one of 3 types and D meet h^perp is a T-subset of the line up to Stab(h): each is one case.
Cuts (all consequences of  sum t = |D|(q+1),  sum C(t,2) = C(|D|,2)):  with S = sum over D of t and
n2 = number of kept i with t_i = 2,  C(|D|,2) - n2 <= (T-1)/2 * S.
needs ortools. usage: richline.py list <q> | run <q> <secs> <part> <parts> [Tmin Tmax] | split <q> <secs> <part> <parts> <case ids> | split2 <q> <secs> <part> <parts> <case> <conic> | check <q> <file with D>"""
import sys as _sys_guard
if not __debug__:
    _sys_guard.exit("This checker relies on assert statements; run it without python -O.")
import sys, itertools
def setup(q):
    def norm(v):
        for c in v:
            if c % q: i = pow(c, -1, q); return tuple(x * i % q for x in v)
    P = [(1, a, b) for a in range(q) for b in range(q)] + [(0, 1, a) for a in range(q)] + [(0, 0, 1)]; ix = {p: i for i, p in enumerate(P)}
    B = lambda u, v: (2 * u[1] * v[1] - u[0] * v[2] - u[2] * v[0]) % q
    L = [[j for j, v in enumerate(P) if B(u, v) == 0] for u in P]; ab = [int(i in L[i]) for i in range(len(P))]
    G = []
    for a, b, c, d in itertools.product(range(q), repeat=4):
        if (a * d - b * c) % q and next(x for x in (a, b, c, d) if x) == 1:
            G.append([ix[norm(((a*a*x + 2*a*b*y + b*b*z) % q, (a*c*x + (a*d + b*c)*y + b*d*z) % q, (c*c*x + 2*c*d*y + d*d*z) % q))] for x, y, z in P])
    assert len(G) == q ** 3 - q and sum(ab) == q + 1
    return P, L, ab, G
def cases(q, L, ab, G):
    n = len(L); seen = set(); out = []
    for h in range(n):
        if h in seen: continue
        seen |= {g[h] for g in G}; ln = L[h]; pos = {p: k for k, p in enumerate(ln)}
        perms = {tuple(pos[g[p]] for p in ln) for g in G if g[h] == h}
        done = bytearray(1 << len(ln))
        for m in range(1 << len(ln)):
            if done[m]: continue
            bits = [k for k in range(len(ln)) if m >> k & 1]
            for p in perms: done[sum(1 << p[k] for k in bits)] = 1
            if ab[h] and h not in [ln[k] for k in bits]: continue          # h itself lies on its line and is in D
            if len(bits) >= 3: out.append((len(bits), h, tuple(ln[k] for k in bits)))
    return sorted(out, key=lambda c: (-c[0], c[1:]))
def solve(q, L, ab, case, secs, fix=None, conic=None, rich=()):
    from ortools.sat.python import cp_model
    T, h, on = case; n = len(L); k = 2 * q - 1; m = cp_model.CpModel(); x = [m.new_bool_var('') for _ in range(n)]
    m.add(sum(x) == k); m.add(x[h] == 1)
    for p in L[h]: m.add(x[p] == int(p in on))
    U, B2 = [], []
    for i in range(n):
        t = sum(x[j] for j in L[i]); m.add(t <= 2 - ab[i] + (T - 2 + ab[i]) * x[i])
        u = m.new_int_var(0, T, ''); m.add(u <= T * x[i]); m.add(u <= t); U.append(u)     # u = t on D is allowed, 0 off D
        if not ab[i]: b = m.new_bool_var(''); m.add(b + x[i] <= 1); m.add(2 * b <= t); B2.append(b)
    for p, t in rich: m.add(sum(x[j] for j in L[p]) == t)
    if conic is not None: m.add(sum(x[i] for i in range(n) if ab[i]) == conic)
    if fix:
        for i in range(n): m.add(x[i] == int(i in fix))
    m.add(2 * (k * (k - 1) // 2 - sum(B2)) <= (T - 1) * sum(U))
    s = cp_model.CpSolver(); s.parameters.max_time_in_seconds = secs; s.parameters.num_workers = 1; r = s.solve(m)
    D = [i for i in range(n) if s.value(x[i])] if r in (cp_model.OPTIMAL, cp_model.FEASIBLE) else None
    return s.status_name(r), s.wall_time, D
def good(q, L, ab, D):
    D = set(D); return len(D) == 2 * q - 1 and all(len(D & set(L[i])) <= 2 - ab[i] for i in range(len(L)) if i not in D)
if __name__ == '__main__':
    q = int(sys.argv[2]); P, L, ab, G = setup(q); C = cases(q, L, ab, G)
    if sys.argv[1] == 'list':
        from collections import Counter; print(q, len(C), sorted(Counter(c[0] for c in C).items()))
    elif sys.argv[1] == 'run':
        secs, part, parts = float(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]); lo, hi = (int(sys.argv[6]), int(sys.argv[7])) if len(sys.argv) > 6 else (0, 99)
        for c in [c for c in enumerate(C) if lo <= c[1][0] <= hi][part::parts]:
            r, w, D = solve(q, L, ab, c[1], secs)
            if D: assert good(q, L, ab, D)
            print(c[0], c[1][0], 'EIA'[2 if ab[c[1][1]] else int(sum(ab[p] for p in L[c[1][1]]) == 0)], r, round(w, 2), *(D or []), flush=True)
    elif sys.argv[1] == 'split':                       # hard cases, one piece per number of absolute points in D
        secs, part, parts = float(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]); ids = list(map(int, sys.argv[6].split(',')))
        for c, a in [(c, a) for a in range(q + 2) for c in ids][part::parts]:
            r, w, D = solve(q, L, ab, C[c], secs, conic=a)
            if D: assert good(q, L, ab, D)
            print(c, C[c][0], a, r, round(w, 2), *(D or []), flush=True)
    elif sys.argv[1] == 'split2':                      # one piece (case, conic) by t_p, t_r for the first two points p, r of D on h^perp
        secs, part, parts, c, a = float(sys.argv[3]), *map(int, sys.argv[4:8]); T, h, on = C[c]; p, r2 = [v for v in on if v != h][:2]
        for t, u in list(itertools.product(range(1, T + 1), repeat=2))[part::parts]:     # h is on both lines, so both counts are >= 1
            r, w, D = solve(q, L, ab, C[c], secs, conic=a, rich=((p, t), (r2, u)))
            if D: assert good(q, L, ab, D)
            print(c, a, t, u, r, round(w, 2), *(D or []), flush=True)
    else:
        for l in open(sys.argv[3]):
            D = set(map(int, l.split())); assert good(q, L, ab, D); tt = {i: len(D & set(L[i])) for i in D}; T = max(tt.values()); h = max(tt, key=tt.get)
            print('T', T, solve(q, L, ab, (T, h, tuple(p for p in L[h] if p in D)), 20, D)[0])
