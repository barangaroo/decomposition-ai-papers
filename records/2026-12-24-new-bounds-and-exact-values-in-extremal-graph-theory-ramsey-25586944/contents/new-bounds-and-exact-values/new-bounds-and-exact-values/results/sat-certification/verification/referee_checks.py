#!/usr/bin/env python3
"""Referee checks that need no SAT proofs:
  (a) doubly-lexical ordering: exhaustive/random tests of the sorting argument;
  (b) degree-pruning arithmetic in the CSV;
  (c) dependency-chain consistency in the CSV;
  certificate graphs for NEW cells.
Prints a log to stdout."""
import csv, itertools, random, sys, os
sys.dont_write_bytecode = True

HERE = os.path.dirname(os.path.abspath(__file__))
CSV = os.path.join(HERE, '..', 'certified_cells.csv')
CERTS = os.path.join(HERE, '..', '..', 'bipartite-girth8-rect', 'certs')


# ---------- matrix helpers ----------
def rows_noninc(M):
    return all(tuple(M[i]) >= tuple(M[i + 1]) for i in range(len(M) - 1))

def transpose(M):
    return [list(c) for c in zip(*M)]

def doubly_ok(M):
    return rows_noninc(M) and rows_noninc(transpose(M))

def sort_doubly(M):
    """Alternate: sort rows decreasing, sort columns decreasing. Each step weakly increases
    the row-major reading (as a binary string), strictly if the matrix changes."""
    steps = 0
    while True:
        R = sorted(M, reverse=True)
        C = transpose(sorted(transpose(R), reverse=True))
        steps += 1
        if C == M:
            return M, steps
        M = C

def reading(M):
    return tuple(x for r in M for x in r)

def has_c4(M):
    m, n = len(M), len(M[0])
    for i, k in itertools.combinations(range(m), 2):
        common = sum(1 for j in range(n) if M[i][j] and M[k][j])
        if common >= 2:
            return True
    return False

def has_c6(M):
    """6-cycle in bipartite incidence graph: rows a,b,c distinct, cols x,y,z distinct,
    a~x,b~x,b~y,c~y,c~z,a~z."""
    m, n = len(M), len(M[0])
    for R in itertools.permutations(range(m), 3):
        a, b, c = R
        for x in range(n):
            if not (M[a][x] and M[b][x]): continue
            for y in range(n):
                if y == x or not (M[b][y] and M[c][y]): continue
                for z in range(n):
                    if z in (x, y) or not (M[c][z] and M[a][z]): continue
                    return True
    return False


def part_a(log):
    log('== (a) doubly lexical ordering ==')
    log('Claim: every 0/1 matrix has row and column permutations making rows lex non-increasing '
        '(col 0 most significant) AND columns lex non-increasing (row 0 most significant).')
    log('Proof (potential argument): let P(M) = row-major reading of M as a binary string.')
    log('  * Sorting rows decreasingly is the lex-max of P over row permutations, so P weakly increases.')
    log('  * Sorting columns decreasingly (row 0 most significant) is the lex-max of P over column')
    log('    permutations: greedily row 0 puts its 1s first; among columns tied on rows 0..r-1 the')
    log('    sort maximises row r, which is exactly the greedy lex-max of P. So P weakly increases.')
    log('  * P determines M, so a step that changes M strictly increases P. Finitely many values,')
    log('    hence alternation terminates at a matrix that is fixed by both sorts = doubly ordered.')
    log('  This is Lubiw\'s doubly lexical ordering after reversing both row and column order')
    log('  (her "non-decreasing, last entry most significant" becomes "non-increasing, first most')
    log('  significant" under the 180-degree rotation), so the claimed orientation is achievable.')
    log('  The forbidden structures (C4, C6), the number of ones and the multisets of row/column')
    log('  degrees are invariant under row/column permutation, so the ordering loses no solutions.')
    bad = 0; tested = 0; maxsteps = 0
    for m in range(1, 5):
        for n in range(1, 5):
            for bits in range(1 << (m * n)):
                M = [[(bits >> (i * n + j)) & 1 for j in range(n)] for i in range(m)]
                S, st = sort_doubly([r[:] for r in M])
                tested += 1; maxsteps = max(maxsteps, st)
                if not doubly_ok(S) or sorted(map(sum, S)) != sorted(map(sum, M)) \
                        or reading(S) < reading(M):
                    bad += 1
    log(f'  exhaustive m,n<=4: {tested} matrices, failures={bad}, max alternation rounds={maxsteps}')
    rnd = random.Random(12345); bad2 = 0; maxsteps = 0
    for _ in range(20000):
        m, n = rnd.randint(2, 12), rnd.randint(2, 12); p = rnd.random()
        M = [[1 if rnd.random() < p else 0 for _ in range(n)] for _ in range(m)]
        S, st = sort_doubly(M); maxsteps = max(maxsteps, st)
        if not doubly_ok(S) or sum(map(sum, S)) != sum(map(sum, M)): bad2 += 1
    log(f'  random 20000 matrices up to 12x12: failures={bad2}, max rounds={maxsteps}')
    # Also: the doubly-ordered representative exists within the permutation orbit for small cases
    # (directly by brute force over all permutations), m,n<=4 on a sample.
    bad3 = 0; cnt = 0
    for _ in range(3000):
        m, n = rnd.randint(2, 4), rnd.randint(2, 4)
        M = [[rnd.randint(0, 1) for _ in range(n)] for _ in range(m)]
        found = any(doubly_ok([[M[pr[i]][pc[j]] for j in range(n)] for i in range(m)])
                    for pr in itertools.permutations(range(m)) for pc in itertools.permutations(range(n)))
        cnt += 1; bad3 += (not found)
    log(f'  brute-force orbit search on {cnt} random <=4x4 matrices: orbits without doubly-ordered member={bad3}')
    return bad + bad2 + bad3 == 0


def load_csv():
    rows = list(csv.DictReader(open(CSV)))
    return rows


def part_bc(log, rows):
    log('== (b) degree pruning ==')
    log('Argument: suppose X is m x n, forbidden-free, with >= E ones, and some row has degree d.')
    log('Deleting that row leaves an (m-1) x n forbidden-free matrix (both properties are hereditary')
    log('under deleting rows/columns) with >= E-d ones. If V(m-1,n) is a true upper bound then')
    log('E-d <= V(m-1,n), i.e. d >= E - V(m-1,n). Same for columns with V(m,n-1); V(a,b)=V(b,a)')
    log('since C4 and C6 are transpose-invariant. The constraint is permutation-invariant, so it')
    log('composes with (a). Requires only that dependencies are true upper bounds -> (c).')
    ok = True; nb = 0
    for r in rows:
        E = int(r['unsat_at']); v = int(r['value'])
        if E != v + 1:
            log(f'  FAIL unsat_at != value+1: {r["fam"]} {r["m"]}x{r["n"]}'); ok = False
        for dep, deg in (('dep_rows', 'rowdeg'), ('dep_cols', 'coldeg')):
            if r[dep] == '':
                if int(r[deg]) != 0:
                    log(f'  FAIL {deg}>0 without dependency: {r["fam"]} {r["m"]}x{r["n"]}'); ok = False
            else:
                want = max(E - int(r[dep]), 0)
                if int(r[deg]) != want:
                    log(f'  FAIL {deg}={r[deg]} != unsat_at-{dep}={want}: {r["fam"]} {r["m"]}x{r["n"]}'); ok = False
                nb += 1
    log(f'  {len(rows)} rows: rowdeg/coldeg == max(unsat_at - dep, 0) checked on {nb} dependencies -> {"OK" if ok else "FAIL"}')

    log('== (c) chain consistency ==')
    V = {}
    for r in rows:
        key = (r['fam'], int(r['m']), int(r['n']))
        if key in V: log(f'  duplicate row {key}'); ok = False
        V[key] = int(r['value'])
        if int(r['m']) > int(r['n']): log(f'  row not normalised m<=n: {key}'); ok = False
        if 'VERIFIED UNSAT' not in r['check']: log(f'  row without VERIFIED check: {key}'); ok = False
    missing = []; mismatch = []; checked = 0
    for r in rows:
        f, m, n = r['fam'], int(r['m']), int(r['n'])
        for dep, (a, b) in (('dep_rows', (m - 1, n)), ('dep_cols', (m, n - 1))):
            if r[dep] == '': continue
            checked += 1
            k = (f, min(a, b), max(a, b))
            if k not in V: missing.append((f, m, n, dep, k[1:], r[dep]))
            elif V[k] != int(r[dep]): mismatch.append((f, m, n, dep, k[1:], r[dep], V[k]))
    for x in missing: log(f'  MISSING dependency: fam {x[0]} {x[1]}x{x[2]} {x[3]} -> cell {x[4]} (claimed {x[5]}) not in CSV'); ok = False
    for x in mismatch: log(f'  MISMATCH: fam {x[0]} {x[1]}x{x[2]} {x[3]}={x[5]} but cell {x[4]} has value {x[6]}'); ok = False
    log(f'  {checked} dependency references checked; missing={len(missing)} mismatched={len(mismatch)}')
    # empty deps: is the neighbour cell actually present (would only make the CNF weaker = still sound)
    weak = []
    for r in rows:
        f, m, n = r['fam'], int(r['m']), int(r['n'])
        for dep, (a, b) in (('dep_rows', (m - 1, n)), ('dep_cols', (m, n - 1))):
            if r[dep] == '' and min(a, b) >= 1 and (f, min(a, b), max(a, b)) in V:
                weak.append((f, m, n, dep))
    log(f'  empty dependency while neighbour is in CSV (harmless, weaker CNF): {len(weak)} {weak[:10]}')
    # well-foundedness: dependencies have strictly smaller m+n
    log('  well-founded: every dependency is a cell with m+n one smaller (by construction).')
    return ok


# ---------- graph6 ----------
def g6_decode(s):
    s = s.strip()
    data = [ord(c) - 63 for c in s]
    if data[0] < 63:
        N = data[0]; p = 1
    else:
        N = (data[1] << 12) | (data[2] << 6) | data[3]; p = 4
    bits = []
    for d in data[p:]:
        for k in range(5, -1, -1): bits.append((d >> k) & 1)
    edges = []; t = 0
    for j in range(1, N):
        for i in range(j):
            if bits[t]: edges.append((i, j))
            t += 1
    return N, edges


def bip_sides(N, edges):
    adj = [[] for _ in range(N)]
    for i, j in edges: adj[i].append(j); adj[j].append(i)
    col = [-1] * N; comps = []
    for s in range(N):
        if col[s] >= 0: continue
        col[s] = 0; st = [s]; cnt = [0, 0]; cnt[0] += 1; members = [s]
        while st:
            u = st.pop()
            for w in adj[u]:
                if col[w] < 0:
                    col[w] = 1 - col[u]; cnt[col[w]] += 1; st.append(w); members.append(w)
                elif col[w] == col[u]:
                    return None, None
        comps.append(tuple(cnt))
    return col, comps


def part_certs(log, rows):
    log('== certificate graphs for NEW cells ==')
    ok = True
    for r in rows:
        if not r['table_status'].startswith('NEW'): continue
        f, m, n, v = r['fam'], int(r['m']), int(r['n']), int(r['value'])
        p = os.path.join(CERTS, f'b46_m{m}_n{n}_e{v}.g6')
        if not os.path.exists(p):
            log(f'  {m}x{n}: certificate {p} MISSING'); ok = False; continue
        N, E = g6_decode(open(p).read())
        col, comps = bip_sides(N, E)
        res = []
        if col is None:
            log(f'  {m}x{n}: not bipartite FAIL'); ok = False; continue
        # first-m/last-n split?
        split_ok = all((i < m) != (j < m) for i, j in E)
        # sides achievable via components (subset sum)
        reach = {0}
        for a, b in comps: reach = {x + a for x in reach} | {x + b for x in reach}
        sides_ok = (N == m + n) and (m in reach)
        if split_ok:
            M = [[0] * n for _ in range(m)]
            for i, j in E:
                a, b = (i, j) if i < m else (j, i)
                M[a][b - m] = 1
        else:
            # build matrix from 2-colouring choosing orientation per component to get m rows
            M = None
        good = (len(E) == v) and sides_ok and M is not None and not has_c4(M) and not has_c6(M) \
            and sum(map(sum, M)) == v
        deg_r = sorted(map(sum, M), reverse=True) if M else None
        log(f'  fam {f} {m}x{n} value {v}: N={N} edges={len(E)} first-{m}-vertices-are-rows={split_ok} '
            f'sides-(m,n)-realisable={sides_ok} C4={has_c4(M) if M else "?"} C6={has_c6(M) if M else "?"} '
            f'-> {"OK" if good else "FAIL"}')
        ok &= good
    return ok


if __name__ == '__main__':
    out = []
    def log(s): print(s, flush=True)
    rows = load_csv()
    a = part_a(log)
    bc = part_bc(log, rows)
    c = part_certs(log, rows)
    log(f'SUMMARY checks: (a)={"PASS" if a else "FAIL"} (b,c)={"PASS" if bc else "FAIL"} certs={"PASS" if c else "FAIL"}')
