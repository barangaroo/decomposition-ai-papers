#!/usr/bin/env python3
"""Referee U: (a) sanity of U_indep on planted graphs (SAT expected, with and without fixed incidences);
(b) re-refutation of a random sample of confU cases with U_indep.
usage: U_indep_test.py plant SEED COUNT  |  U_indep_test.py sample CELL SEED COUNT TIMEOUT"""
import sys, os, random, subprocess, itertools, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)) + '/..'); sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from collections import Counter
import U_indep, U_gen
CAD = '/home/user/decomposition.ai/research/f42-work/bin/cadical'; TMP = '/tmp/claude-0/s/346483691501/scratchpad/refU'
def solve(n, cl, to):
    f = TMP + '/ui_%d.cnf' % os.getpid(); U_indep.write(f, n, cl); t = time.time()
    q = subprocess.run([CAD, '-q', '-t', str(to), f], capture_output=True).returncode; os.remove(f); return {10: 'SAT', 20: 'UNSAT', 0: 'TIMEOUT'}.get(q, 'rc%d' % q), round(time.time() - t, 1)
if __name__ == '__main__':
    if sys.argv[1] == 'plant':
        rnd = random.Random(int(sys.argv[2])); want = int(sys.argv[3]); st = Counter()
        import U_plant
        while st['graphs'] < want:
            M, L = U_gen.fromgq(rnd, rnd.choice([22, 23, 24, 25, 26]), rnd.choice([3, 4, 5, 6, 7, 8]))
            if not L: continue
            d = Counter(v for l in L for v in l)
            if any(d[v] < 2 for v in range(M)): continue
            low = [v for v in range(M) if d[v] == 2]; uv = ()
            if low:                                                   # add a size-2 line through the degree-2 points (as in G)
                F2 = [q for q in U_plant.far(M, L) if set(low) <= set(q) and all(d[v] <= 4 for v in q)]
                if not F2: continue
                uv = rnd.choice(F2)
            L2 = L + ([list(uv)] if uv else []); assert U_plant.girth8(M, L2)
            Gd = Counter(v for l in L2 for v in l)
            if not all(3 <= Gd[v] <= 5 for v in range(M)): continue
            F = [l for l in L if len(l) == 4]; y = len(F)
            if y < 2: continue
            B3 = [l for l in L if len(l) == 3]; r = rnd.randrange(y)
            pat = {v: tuple(i for i, l in enumerate(F) if v in l) for v in range(M)}; S = tuple(sorted(s for s in pat.values() if len(s) > 1))
            at = [s for s in S if r in s]; rootp = [next(v for v in F[r] if pat[v] == s) for s in at] + [v for v in F[r] if len(pat[v]) < 2]
            H = Counter(v for l in L for v in l); rd = tuple(H[v] for v in rootp)
            o = rootp + [v for v in range(M) if v not in rootp]; pos = {v: i for i, v in enumerate(o)}
            lines = F + B3 + ([list(uv)] if uv else []); units = {(pos[v], j) for j, l in enumerate(lines) for v in l}
            top = sum(Gd[v] == 5 for v in range(M)); args = (M, y, len(B3), 1 if uv else 0)
            T = {}
            T['units SAT'] = solve(*U_indep.build(*args, top, (S, r, rd), sb=False, units=units), 300)[0] == 'SAT'
            fr = solve(*U_indep.build(*args, top, (S, r, rd)), 40)[0]; st['free ' + fr] += 1
            if fr != 'TIMEOUT': T['free SAT'] = fr == 'SAT'
            if top: T['top-1 UNSAT'] = solve(*U_indep.build(*args, top - 1, (S, r, rd), sb=False, units=units), 300)[0] == 'UNSAT'
            st['graphs'] += 1; st['with Z'] += bool(uv); st['three on a point'] += any(len(s) > 2 for s in S)
            for q in T:
                if not T[q]: st['BAD ' + q] += 1; print('BAD', q, M, L2, S, r, rd, flush=True)
            print(M, y, len(B3), bool(uv), T, flush=True)
        print(dict(st))
    else:
        import confU
        cell, seed, want, to = sys.argv[2], int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5])
        if cell == '26,8,92,3,1': C = confU.cases(26, 8); args = (26, 8, 20, 1, 3)
        else: C = confU.cases(26, 6, mark=False, smin=5); args = (26, 6, 24, 0, 2)
        rnd = random.Random(seed); st = Counter()
        if os.environ.get('PATTERN'):                                             # all cases of a pattern in one CNF (root degrees left free)
            from collections import defaultdict
            G = defaultdict(list)
            for c in C: G[c[0], c[1]].append(c)
            ks = sorted(G); pick = rnd.sample(ks, want)
            for S, r in pick:
                v, t = solve(*U_indep.build(*args, (S, r, None)), to); st[v] += 1; print('pattern', S, r, 'covers', len(G[S, r]), 'cases:', v, t, flush=True)
            print(cell, dict(st)); sys.exit()
        idx = rnd.sample(range(len(C)), want)
        for i in idx:
            v, t = solve(*U_indep.build(*args, C[i]), to); st[v] += 1; print(i, C[i], v, t, flush=True)
        print(cell, dict(st))
