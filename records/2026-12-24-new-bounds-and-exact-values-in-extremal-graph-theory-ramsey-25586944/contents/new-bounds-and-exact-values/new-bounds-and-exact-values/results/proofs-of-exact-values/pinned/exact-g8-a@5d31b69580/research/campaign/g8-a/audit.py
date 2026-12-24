"""Re-check the ledger.  Replays cells.jsonl in order; each cell may use only the older ledgers and
earlier cells.  Checks degree bounds, that no cube is missing, and every verdict.  With 'cnf' it also
regenerates every CNF and compares its sha256 (4 processes).  Usage: audit.py [cnf [m,n ...]]"""
import hashlib, json, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
import driver as D
def load():
    return ([json.loads(l) for l in open('cells.jsonl')], [json.loads(l) for l in open('cubes.jsonl')])
def replay(cells, cubes):
    """yield (cell, used bounds, its cube records); asserts the logic of each cell"""
    base = D.ledger
    V = {}
    for r in cubes:
        if r['verdict'] == 's VERIFIED UNSAT': V[r['encode_args']] = r
    old = {k: v for k, v in base().items() if not v[1].startswith('g8-a')}
    # older values may be shadowed by better g8-a ones: re-read without cells.jsonl
    import csv, os
    cur = {}
    real = os.path.exists
    try:
        os.path.exists = lambda p: False if str(p).endswith('cells.jsonl') else real(p)
        cur = dict(base())
    finally: os.path.exists = real
    for c in cells:
        D.ledger = lambda: cur
        U, why = D.closure(); D.ledger = base
        M, N, k = c['rows'], c['cols'], c['bound'] + 1
        assert D.key(M, N) == (c['m'], c['n'])
        rm, cm = c['rowmin'], c['colmin']; used = []
        def use(a, b, what):
            if min(a, b) >= 1 and (a, b, what) not in seen: seen.add((a, b, what)); q = D.key(a, b); used.append(('(%d;%d)' % q, U[q], why[q], what))
        seen = set()
        assert rm <= max(0, k - U[D.key(M - 1, N)]) and cm <= max(0, k - U[D.key(M, N - 1)])
        if rm: use(M - 1, N, 'rowmin')
        if cm: use(M, N - 1, 'colmin')
        opts = c.get('opts', []); ub = lambda a, b: 0 if min(a, b) <= 0 else U[D.key(a, b)]
        for o, v in zip(opts[::2], opts[1::2]):
            if o == '--edgesum': assert int(v) <= k + 1 - ub(M - 1, N - 1); use(M - 1, N - 1, o[2:])
            elif o == '--rcr': assert int(v) <= k + 2 - ub(M - 2, N - 1); use(M - 2, N - 1, o[2:])
            elif o == '--ball':
                for t, w in (map(int, q.split(':')) for q in v.split(',')): assert w <= k - t - ub(M - 1, N - t); use(M - 1, N - t, o[2:])
            else: raise ValueError(o)
        L, need = D.cubes(M, N, k, rm, cm, U)
        for P in (P for s in range(L, M) for P in D.partitions(s, M - 1, max(cm, 1) - 1, N) if len(P) >= rm):
            if P not in need:
                if sum(P) + len(P) + (N - len(P)) * cm > k: continue      # degree-sum lemma, no citation beyond colmin
                z = P.count(0); ub = 0 if min(M, N - z) <= 0 else U[D.key(M, N - z)]
                if z and z + ub < k: use(M, N - z, 'pendant lemma')
                else: use(M - 1 - sum(P), N - len(P), 'counting lemma')
        cs = [V[' '.join(map(str, [M, N, k, ','.join(map(str, P)) or 'x', '--rowmin', rm, '--colmin', cm] + opts))] for P in need]   # KeyError = missing cube
        assert len(cs) <= c['ncubes']   # early cells were run with more cubes than needed
        yield c, used, cs
        q = (c['m'], c['n'])
        if q not in cur or cur[q][0] > c['bound']: cur[q] = (c['bound'], 'g8-a/cells.jsonl')
def main():
    cells, cubes = load(); todo = []
    only = {tuple(map(int, a.split(','))) for a in sys.argv[2:]}
    for c, used, cs in replay(cells, cubes):
        if not only or (c['m'], c['n']) in only: todo += cs
    print('logic OK for', len(cells), 'cells')
    if 'cnf' in sys.argv[1:2]:
        def f(r):
            x = subprocess.run([sys.executable, 'encode_root.py'] + r['encode_args'].split(), capture_output=True, check=True).stdout
            a = r['encode_args'].split()
            assert a[:4] == [str(r['m']), str(r['n']), str(r['k']), r['P']] and a[4:8] == ['--rowmin', str(r['rowmin']), '--colmin', str(r['colmin'])]
            return hashlib.sha256(x).hexdigest() == r['cnf_sha']
        with ThreadPoolExecutor(4) as e: ok = list(e.map(f, todo))
        print('CNF hashes', sum(ok), 'of', len(ok), 'match')
if __name__ == '__main__': main()
