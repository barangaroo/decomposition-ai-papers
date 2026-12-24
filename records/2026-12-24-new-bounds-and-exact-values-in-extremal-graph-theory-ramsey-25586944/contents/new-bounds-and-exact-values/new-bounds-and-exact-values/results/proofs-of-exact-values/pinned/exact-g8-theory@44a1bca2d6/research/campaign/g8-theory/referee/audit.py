#!/usr/bin/env python3
"""Independent replay of an implications file (written by ../implied.py), and an independent discharge.
usage: audit.py FILE [--budget SEC] [--recert N] [--seed S] [--state PATH]
 1. For every line: U is ONLY the recorded list `assumes` (any other query raises), K = ub+1.  Recompute a, b, the profile list and, for
    split profiles, the row splits; require exactly one `s VERIFIED UNSAT` entry for each; rebuild every CNF and compare sha256.
 2. When all lines are done: re-run cadical + cake_lpr (climb.certify) on N random entries with seconds < 10, same proof hash wanted.
 3. Own discharge in one pass by increasing m+n, using only lines that passed; compared with ../discharge.py's U on every cell.
The work is resumable: results are stored in the state file, keyed by the sha256 of the line and of prof.py, penc.py and this file.
Exit code 0: complete and clean; 1: a problem; 2: budget used up, run again.  Nothing here imports implied.py except discharge.py itself (part 3)."""
import argparse, contextlib, csv, hashlib, io, json, os, random, runpy, sys, time
sys.dont_write_bytecode = True
H = os.path.dirname(os.path.abspath(__file__)); G = os.path.dirname(H); sys.path.insert(0, G)
import prof, penc
OKV = 's VERIFIED UNSAT'
class Missing(Exception): pass
def tup(p): return tuple(tuple(t) for t in p)
def sha(b): return hashlib.sha256(b).hexdigest()
class Only:
    """U = recorded assumptions, nothing else"""
    def __init__(self, r):
        self.d = {}; self.read = set(); N = r['m'] + r['n']
        for a, b, v in r['assumes']:
            if not (0 < a <= b and a + b < N): raise ValueError('assumption (%d,%d) is not a smaller cell' % (a, b))
            if (a, b) in self.d: raise ValueError('assumption (%d,%d) twice' % (a, b))
            self.d[a, b] = v
    def __call__(self, x, y):
        if x < 0 or y < 0: raise Missing('negative query %d,%d' % (x, y))
        if x == 0 or y == 0: return 0
        k = (min(x, y), max(x, y))
        if k not in self.d: raise Missing('U%s was read but is not recorded' % (k,))
        self.read.add(k); return self.d[k]
def cnfsha(top, cl):
    h = hashlib.sha256(b'p cnf %d %d\n' % (top, len(cl))); buf = []
    for c in cl:
        for l in c:
            if l == 0 or abs(l) > top: raise ValueError('literal out of range')
        buf.append(' '.join(map(str, c)) + ' 0\n')
        if len(buf) > 20000: h.update(''.join(buf).encode()); buf = []
    h.update(''.join(buf).encode()); return h.hexdigest()
def args(r, U):
    m, n, K = r['m'], r['n'], r['ub'] + 1; a = K - U(m - 1, n); b = K - U(m, n - 1)
    if a < 1 or b < 1: raise ValueError('a or b < 1')
    z = (m, n, K, a, b) if r['side'] == 'r' else (n, m, K, b, a)
    if r['side'] not in 'rc' or r['mode'] not in 'dw' or (r['amin'], r['bmin']) != z[3:]: raise ValueError('side/mode/amin/bmin')
    return z
def structure(r, U):
    """argument tuple z after the check that the stored entries are exactly the needed case list"""
    z = args(r, U); w, P = prof.profiles(*z, U, r['mode']); E = {}
    if w != r['w']: raise ValueError('w0 differs')
    for e in r['profiles']: E.setdefault(tup(e['profile']), []).append(None if e.get('rows') is None else tuple(e['rows']))
    if len(set(P)) != len(P): raise ValueError('generator repeats a profile')
    if set(P) - set(E): raise ValueError('%d profiles have no entry: %s' % (len(set(P) - set(E)), sorted(set(P) - set(E))[:2]))
    if set(E) - set(P): raise ValueError('%d entries for unknown profiles' % len(set(E) - set(P)))
    ns = 0
    for p, L in E.items():
        if L == [None]: continue
        ns += 1; S = prof.row_splits(*z, U, r['mode'], p)
        if None in L or len(set(L)) != len(L) or len(set(S)) != len(S) or set(L) != set(S): raise ValueError('row splits differ for %s: stored %d, needed %d' % (p, len(L), len(S)))
    for e in r['profiles']:
        if e.get('verdict') != OKV or e.get('status') != 'UNSAT': raise ValueError('not verified: %s' % (e['profile'],))
    return z, len(P), ns
def rebuild(r, z, U, e): return penc.build(*z, tup(e['profile']), U, r['mode'], None if e.get('rows') is None else tuple(e['rows']))
def discharge(lines, S):
    """best proved bounds for all cells with m+n <= S; one pass by m+n; deletion as ex(m,n) <= floor(m ex(m-1,n)/(m-1))"""
    B = {}; by = {}; fired = 0
    for r in lines: by.setdefault((min(r['m'], r['n']), max(r['m'], r['n'])), []).append(r)
    g = lambda a, b: B[min(a, b), max(a, b)]
    for N in range(2, S + 1):
        for m in range(1, N // 2 + 1):
            n = N - m; c = [m * n, n + m * m // 4, m + n * n // 4]
            if m > 1: c.append(m * g(m - 1, n) // (m - 1))
            if n > 1: c.append(n * g(m, n - 1) // (n - 1))
            for r in by.get((m, n), ()):
                if all(g(a, b) <= v for a, b, v in r['assumes']): c.append(r['ub']); fired += 1
            B[m, n] = min(c)
    return B, fired
def main():
    A = argparse.ArgumentParser(); A.add_argument('file'); A.add_argument('--budget', type=float, default=1e9); A.add_argument('--recert', type=int, default=0)
    A.add_argument('--seed', type=int, default=1); A.add_argument('--state'); o = A.parse_args(); t0 = time.time()
    code = sha(b''.join(open(f, 'rb').read() for f in (G + '/prof.py', G + '/penc.py', os.path.abspath(__file__))))
    sp = o.state or os.path.join(os.environ.get('TMP2', '/tmp'), 'audit_state.json'); st = json.load(open(sp)) if os.path.exists(sp) else {}
    def save():
        with open(sp + '.new', 'w') as f: json.dump(st, f)
        os.replace(sp + '.new', sp)
    def stop(): save(); print('BUDGET USED: %d state records, run again' % len(st)); sys.exit(2)
    raw = [l for l in open(o.file) if l.strip()]; L = [json.loads(l) for l in raw]; keys = [sha((code + l.strip()).encode()) for l in raw]; prob = 0
    TAB = {(int(r['m']), int(r['n'])): int(r['ex']) for r in csv.DictReader(open(G + '/../../results/bipartite-girth8-rect/exact_table.csv'))}
    tot = dict(lines=0, profiles=0, split=0, cnfs=0, zero=0, repeated_cnf=0)
    for i, (r, k) in enumerate(zip(L, keys)):
        q = st.setdefault(k, dict(done={}))
        if 'verdict' not in q:
            if time.time() - t0 > o.budget: stop()
            try:
                U = Only(r); z, np_, ns = structure(r, U)
                for j, e in enumerate(r['profiles']):
                    if str(j) in q['done']: continue
                    if time.time() - t0 > o.budget: stop()
                    if cnfsha(*rebuild(r, z, U, e)) != e['cnf_sha']: raise ValueError('CNF hash differs, entry %d' % j)
                    q['done'][str(j)] = len(U.read)
                q.update(verdict='ok', np=np_, ns=ns, nc=len(r['profiles']), dup=len(set(r['cnf_sha'] for r in r['profiles'])) != len(r['profiles']))
            except (Missing, ValueError, KeyError, AssertionError) as x: q['verdict'] = 'BAD %s: %s' % (type(x).__name__, x)
            print(i, (r['m'], r['n']), 'ub', r['ub'], r['side'] + r['mode'], len(r['profiles']), 'entries', q['verdict'], '%.0fs' % (time.time() - t0), flush=True)
        if q['verdict'] != 'ok': prob += 1; print('PROBLEM line', i, (r['m'], r['n'], r['ub']), q['verdict']); continue
        tot['lines'] += 1; tot['profiles'] += q['np']; tot['split'] += q['ns']; tot['cnfs'] += q['nc']; tot['zero'] += q['np'] == 0; tot['repeated_cnf'] += q['dup']
    save(); print('REPLAY', len(L), 'lines;', tot)
    low = [(i, a, b, v) for i, r in enumerate(L) for a, b, v in r['assumes'] if v < TAB.get((a, b), 0)]
    if low: prob += 1; print('PROBLEM: assumptions below a table value (false if the table is right)', low[:5])
    # 2. certification sample
    pool = [(k, r, j) for k, r in zip(keys, L) if st[k]['verdict'] == 'ok' for j, e in enumerate(r['profiles']) if e['seconds'] < 10]
    pick = random.Random(o.seed).sample(pool, min(o.recert, len(pool))); same = good = 0
    if pick: import climb
    for k, r, j in pick:
        q = st[k].setdefault('recert', {})
        if str(j) not in q:
            if time.time() - t0 > o.budget: stop()
            U = Only(r); e = r['profiles'][j]; c = climb.certify(*rebuild(r, args(r, U), U, e), 300)
            q[str(j)] = [c['status'], c.get('verdict'), c['cnf_sha'] == e['cnf_sha'], c.get('proof_sha') == e['proof_sha'], c['seconds']]
            print('recert', (r['m'], r['n'], r['ub']), j, q[str(j)], flush=True)
        v = q[str(j)]; same += v[3]; good += v[:3] == ['UNSAT', OKV, True]
    save()
    if pick: print('RECERT', len(pick), 'of', len(pool), 'verified again:', good, 'same proof hash:', same)
    prob += good != len(pick)
    # 3. discharge
    S = max([sum(c) for c in TAB] + [r['m'] + r['n'] for r in L]); B, fired = discharge([r for k, r in zip(keys, L) if st[k]['verdict'] == 'ok'], S)
    bad = [c for c in TAB if B[c] < TAB[c]]; mine = sorted(c for c in TAB if B[c] == TAB[c]); B0, _ = discharge([], S); triv = sum(B0[c] == TAB[c] for c in TAB)
    print('OWN DISCHARGE fired', fired, 'of', len(L), 'lines; table cells', len(TAB), 'proved', len(mine), '(elementary bounds alone: %d)' % triv)
    print('proved cells', mine); print('not proved', sorted(((c, 'table', TAB[c], 'bound', B[c]) for c in TAB if B[c] > TAB[c]), key=lambda x: (sum(x[0]), x[0])))
    if bad: prob += 1; print('PROBLEM: bound below table value', bad)
    empty = sp + '.emptyledger'; open(empty, 'w').close(); av = sys.argv; sys.argv = ['discharge.py', empty, o.file]; out = io.StringIO()
    with contextlib.redirect_stdout(out): D = runpy.run_path(G + '/discharge.py', run_name='__main__')
    sys.argv = av; print(''.join('   discharge.py| ' + l + '\n' for l in out.getvalue().splitlines()), end='')
    diff = [(m, N - m, B[m, N - m], D['U'](m, N - m)) for N in range(2, S + 1) for m in range(1, N // 2 + 1) if B[m, N - m] != D['U'](m, N - m)]
    print('cells where own discharge and discharge.py differ (all m+n <= %d):' % S, diff)
    prob += bool(diff) + (fired != len(D['fired'])); print('RESULT', 'CLEAN' if not prob else '%d PROBLEM(S)' % prob); sys.exit(1 if prob else 0)
if __name__ == '__main__': main()
