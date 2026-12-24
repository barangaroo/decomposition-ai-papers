#!/usr/bin/env python3
"""Planted tests: published witness graphs are pushed through encode_pts.py with every option.
For each witness (rows = points, columns = lines, columns of degree<2 dropped):
 - relabel with a max-degree pivot first, fix all P variables, no symmetry breaking: must be SAT at its own (L,W),
   with --gamma, and with the strongest rules A:B the graph satisfies; UNSAT at (L+1,W), (L,W+1) and with a rule it violates;
 - same (L,W,D,parts) with symmetry breaking and P free except: 40 random relabelings are NOT needed -> instead we
   compute a lex-maximal labelling by hill climbing over the listed permutations and check it satisfies the full CNF."""
import glob, itertools, os, random, subprocess, sys, tempfile, re
import run_cert as R
def g6(s):
    b = [ord(c) - 63 for c in s.strip()]; n = b[0]; bits = [(x >> k) & 1 for x in b[1:] for k in range(5, -1, -1)]
    k = 0; E = []
    for j in range(1, n):
        for i in range(j):
            if bits[k]: E.append((i, j))
            k += 1
    return n, E
def load(path, m, n):
    N, E = g6(open(path).read().splitlines()[0]); adj = {v: set() for v in range(N)}
    for i, j in E: adj[i].add(j); adj[j].add(i)
    comp = []; seen = set()
    for v in range(N):
        if v in seen: continue
        col = {v: 0}; q = [v]
        for u in q:
            for w in adj[u]:
                if w not in col: col[w] = 1 - col[u]; q.append(w)
        seen |= set(col); comp.append(col)
    for flips in itertools.product((0, 1), repeat=len(comp)):
        side = {v: c ^ f for col, f in zip(comp, flips) for v, c in col.items()}
        rows = [v for v in range(N) if side[v] == 0]
        if len(rows) == m:
            ix = {v: i for i, v in enumerate(rows)}
            return [sorted(ix[u] for u in adj[v]) for v in range(N) if side[v] == 1]
def sat(m, L, W, D, ps, extra, G):
    f = tempfile.mktemp('.cnf'); subprocess.run([sys.executable, R.H + '/encode_pts.py', *map(str, (m, L, W, D)), ps, f] + extra, check=True)
    s = open(f).read(); units = ''.join(f"{k if q in G else -k} 0\n" for k, q in enumerate(itertools.combinations(range(m), 2), 1))
    h, body = s.split('\n', 1); v, c = h.split()[2:]
    open(f, 'w').write(f'p cnf {v} {int(c) + m * (m - 1) // 2}\n' + body + units)
    r = subprocess.run([R.BIN + '/cadical', '-q', f], capture_output=True).returncode; os.remove(f); return r == 10
def test(path, rnd):
    m, n = map(int, re.search(r'_m(\d+)_n(\d+)_', path).groups()); lines = [l for l in load(path, m, n) if len(l) > 1]
    L = len(lines); W = sum(len(l) - 2 for l in lines)
    at = {p: [l for l in lines if p in l] for p in range(m)}; w = {p: sum(len(l) - 1 for l in at[p]) for p in at}
    D = max(w.values()); piv = rnd.choice([p for p in w if w[p] == D]); lp = sorted(at[piv], key=lambda l: -len(l))
    order = [piv] + [q for l in lp for q in rnd.sample([x for x in l if x != piv], len(l) - 1)]
    rest = [q for q in range(m) if q not in order]; rnd.shuffle(rest); pos = {q: i for i, q in enumerate(order + rest)}
    ps = '-'.join(str(len(l) - 1) for l in lp)
    G = {tuple(sorted((pos[x], pos[y]))) for l in lines for x, y in itertools.combinations(l, 2)}
    ab = {p: (sum(len(l) > 2 for l in at[p]), sum(len(l) == 2 for l in at[p])) for p in at}
    good = [f'{A}:{B}' for A in (1, 2, 3) for B in (1, 2, 3, 4, 5, 6) if all(a >= A or b >= B for a, b in ab.values())]
    bad = [f'{A}:{B}' for A in (1, 2, 3, 4) for B in (1, 2, 3, 4, 5, 6) if not all(a >= A or b >= B for a, b in ab.values())]
    res = [sat(m, L, W, D, ps, ['--nosb', '--gamma'] + (['--amin', ','.join(good)] if good else []), G),
           not sat(m, L + 1, W, D, ps, ['--nosb'], G), not sat(m, L, W + 1, D, ps, ['--nosb'], G)]
    res += [not sat(m, L, W, D, ps, ['--nosb', '--amin', b], G) for b in rnd.sample(bad, 2)]
    # lex-max labelling under block structure: hill climb with the same involutions
    blocks = []; x = 1
    for s in map(int, ps.split('-')): blocks.append(list(range(x, x + s))); x += s
    perms = [{i: j, j: i} for B in blocks + [list(range(D + 1, m))] for i, j in itertools.combinations(B, 2)]
    perms += [dict([(A[q], B[(q + r) % len(A)]) for q in range(len(A))] + [(B[(q + r) % len(A)], A[q]) for q in range(len(A))])
              for A, B in itertools.combinations(blocks, 2) if len(A) == len(B) for r in range(len(A))]
    allp = list(itertools.combinations(range(m), 2)); key = lambda g: [q in g for q in allp]
    ch = True
    while ch:
        ch = False
        for p in perms:
            g = {tuple(sorted((p.get(i, i), p.get(j, j)))) for i, j in G}
            if key(g) > key(G): G = g; ch = True
    res.append(sat(m, L, W, D, ps, ['--gamma'] + (['--amin', ','.join(good)] if good else []), G))
    print(os.path.basename(path), (L, W, D, ps), 'rules', ','.join(good), 'OK' if all(res) else ('BAD', res), flush=True); return all(res)
if __name__ == '__main__':
    rnd = random.Random(1); C = R.H + '/../../results/bipartite-girth8-rect/certs/'
    fs = [f'{C}b46_m{m}_n{n}_e{e}.g6' for m, n, e in [(10, 10, 25), (12, 14, 36), (15, 15, 45), (17, 24, 64), (17, 25, 65), (18, 22, 62), (18, 23, 63), (18, 24, 65), (18, 27, 71), (19, 21, 63), (19, 22, 64), (19, 24, 68), (19, 25, 69), (19, 26, 71)]]
    print('ALL OK' if all([test(f, rnd) for f in fs]) else 'FAILED')
