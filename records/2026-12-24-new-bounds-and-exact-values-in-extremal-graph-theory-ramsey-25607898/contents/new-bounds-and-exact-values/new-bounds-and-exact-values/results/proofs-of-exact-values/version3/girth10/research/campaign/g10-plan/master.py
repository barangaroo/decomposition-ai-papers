#!/usr/bin/env python3
"""Master list for girth 10: what is still missing, from the inputs RECORDED by each thread (read from its branch), not from plan.py.
Base facts: shared ledgers, g10-theory's cell files, star bound (A006856), minimum-degree deletion, closed.  An implication record adds its cell
only once every bound it assumes is reached.  For each target: the smallest sets of open cells (at their table values) that make it follow,
by trying every subset of OPEN.  Bookkeeping, not a proof: it trusts each thread's record.  Usage: master.py > table.md   (run git fetch first)"""
import csv, io, itertools, json, os, subprocess, sys
os.environ.pop('G10_WEAKER', None)
import plan as PL
key = PL.key; HERE = PL.HERE; TV = {k: v[0] for k, v in PL.TABLE.items()}
git = lambda *a: subprocess.run(['git', '-C', HERE, *a], capture_output=True, text=True, check=True).stdout
ref = lambda b: 'origin/claude/exact-' + b
show = lambda b, p: git('show', '%s:research/campaign/%s/%s' % (ref(b), b, p))
sha = lambda b: git('rev-parse', '--short', ref(b)).strip()
F4 = {int(a): int(b) for a, b in (l.split() for l in open(os.path.join(HERE, '../../results/elementary-bounds/a006856.txt')) if l.strip() and l[0] != '#') if int(a) <= 24}
base = dict(PL.PROVED); th = {}; PRI = {}
for f in git('ls-tree', '--name-only', ref('g10-theory'), ':/research/campaign/g10-theory/cells/').split():
    r = json.loads(show('g10-theory', 'cells/' + os.path.basename(f)))
    if r.get('complete') and r.get('by') != 'assumed': th[r['m'], r['n']] = r['ex']; PRI[r['m'], r['n']] = [tuple(x) for x in r.get('prior', [])]
for k, p in PRI.items(): assert all((q in th or q in PL.PROVED) and sum(q) <= sum(k) and q != k for q in p), ('prior not proved', k)
for k, v in th.items(): base[k] = min(v, base.get(k, 999))
REC = []                                                     # (cell, value, thread, note, [(a,b,v)])
own = {}
for r in csv.DictReader(open(os.path.join(HERE, 'implications.csv'))):
    a = [tuple(map(int, x.replace('(', '').replace(')<=', ';').split(';'))) for x in r['assumes'].split()]
    REC.append(((int(r['m']), int(r['n'])), int(r['ex']), 'g10-plan', '', a))
def acsv(p):
    return [(*map(int, r['bound'][3:-1].split(';')), int(r['value'])) for r in csv.DictReader(io.StringIO(show('g10-a', p)))]
for c, v, p, runs in (((22, 33), 75, 'assumes_22_33.csv', 'runs_22_33.csv'), ((23, 30), 73, 'chain23/assumes_23_30.csv', 'chain23/runs_23_30.csv'),
                      ((23, 31), 74, 'chain23/assumes_23_31.csv', 'chain23/runs_23_31.csv'), ((23, 33), 77, 'assumes_23_33.csv', 'runs_23_33.csv')):
    REC.append((c, v, 'g10-a', 'referee pending', acsv(p)))
ok = lambda st: bool(st) and all(q['verdict'] == 's VERIFIED UNSAT' for q in st)
j = json.loads(show('g10-b', 'theory/25_30.json')); assert j['complete'] and j['ex'] == 76 and ok(j['sat']) and j['farkas']
as_ = json.loads(show('g10-b', 'theory/24_30.json')); assert as_['by'] == 'assumed'
REC.append(((25, 30), 76, 'g10-b', '', [(a, b, TV[a, b]) for a, b in j['prior']] + ([] if [24, 30] in j['prior'] else [(24, 30, as_['ex'])])))
for c, v in (((25, 32), 79), ((26, 32), 81)):
    r = json.loads(show('g10-e', 'scan/cond/%d_%d.json' % c)); assert r['ex'] == v and ok(r['sat']) and r['farkas']
    REC.append((c, v, 'g10-e', '', [tuple(x[:3]) for x in r['assumes']]))
for c, v in (((24, 30), 74), ((24, 32), 77), ((24, 33), 79)):
    r = json.loads(show('g10-d', 'implications/%d_%d.json' % c)); assert r['ex'] == v and r.get('complete', True)
    st = [q for t in r['steps'] for q in t.get('sat', [])]; assert all(q['verdict'] == 's VERIFIED UNSAT' for q in st)
    assert (len(st), all(t.get('farkas') for t in r['steps'])) == ({30: 71, 32: 16, 33: 0}[c[1]], True), (c, len(st))     # counts stated in its README
    REC.append((c, v, 'g10-d', 'not refereed', [tuple(x[:3]) for x in r['assumes']]))
OPEN = [(23, 30), (23, 32), (24, 30), (26, 29), (27, 31), (29, 30), (25, 27), (26, 26), (27, 28)]
NEW = [(23, 30), (23, 31), (24, 30), (22, 33), (23, 32), (23, 33), (24, 32), (24, 33), (25, 32), (26, 32), (27, 31), (27, 32), (29, 30)]


def close(extra=(), rec=REC, n=40):
    B = dict(base)
    for c in extra: B[c] = min(TV[c], B.get(c, 999))
    while True:
        V = {}
        for s in range(2, 72):
            for a in range(max(1, s - n), s // 2 + 1):
                b = s - a
                c = [B.get((a, b), 999), b + F4[a] if a in F4 else 999, a + F4[b] if b in F4 else 999, a * b]
                if a > 1: c += [PL.step(V[key(a, b - 1)], b) if b > a else 999, PL.step(V[a - 1, b], a)]
                V[a, b] = min(c)
        ch = False
        for c, v, _, _, a in rec:
            if V[c] > v and all(V[key(x, y)] <= z for x, y, z in a): B[c] = v; ch = True
        if not ch: return V


if __name__ == '__main__':
    V0 = close()
    cache = {S: close(S) for k in range(len(OPEN) + 1) for S in itertools.combinations(OPEN, k)}
    def best(t, C):
        for k in range(len(OPEN) + 1):
            g = [S for S in C if len(S) == k and C[S][t] <= TV[t]]
            if g: return g
        return []
    print('| target | smallest sets of cells still to be proved |\n|---|---|')
    f = lambda g: ' or '.join('+'.join('(%d,%d)' % c for c in S) if S else '**none**' for S in g[:3]) or 'not derivable from OPEN'
    for t in NEW: print('| (%d,%d)=%d | %s |' % (*t, TV[t], f(best(t, cache))))
    al = [S for S in cache if all(cache[S][t] <= TV[t] for t in NEW)]; k = min(map(len, al))
    print('\nAll 13 targets: **%d** cells: %s' % (k, f([S for S in al if len(S) == k])))
    print('\n| implication record | thread | unproved inputs it reads (now proved bound in brackets) |\n|---|---|---|')
    for c, v, th_, note, a in REC:
        u = ['(%d,%d)<=%d [%d]' % (x, y, z, V0[key(x, y)]) for x, y, z in a if V0[key(x, y)] > z]
        print('| (%d,%d)<=%d | %s @%s%s | %s |' % (*c, v, th_, sha(th_) if th_ != 'g10-plan' else 'here', '; ' + note if note else '', ', '.join(u) or 'none'))
    print('\nBase: %d cell files of g10-theory @%s.' % (len(th), sha('g10-theory')))
