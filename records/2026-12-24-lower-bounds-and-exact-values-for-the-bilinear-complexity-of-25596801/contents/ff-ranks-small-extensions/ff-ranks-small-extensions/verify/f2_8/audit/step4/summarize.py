#!/usr/bin/env python3
# Build the per-pair table from sat_all.log (+ drat_recheck.log) and search_all.log; compare with search.
import re, os
import os
HERE = os.path.dirname(os.path.abspath(__file__))  # [package note] absolute paths of the original run replaced:
D = os.environ.get('F28_WORK', os.getcwd())         #   D = working/output dir (default: current dir)
BIN = os.environ.get('F28_BIN', os.path.join(HERE, '..', '..', 'build'))  # compiled mi_search / mi_lemma
DRAT_TRIM = os.environ.get('DRAT_TRIM', 'drat-trim')
SCR = os.environ.get('F28_SCRATCH', os.path.join(D, 'scratch_cnf'))
# file id -> search C++ verifier id (THEOREM_LB22.md table)
F2V = {11: 0, 7: 1, 2: 2, 0: 3, 12: 4, 1: 5, 10: 6, 4: 7, 5: 8, 3: 9, 6: 10, 9: 11, 8: 12}
key = lambda a, b: tuple(sorted((a, b)))
sat, drat, srch = {}, {}, {}
for line in open(D + '/sat_all.log'):
    m = re.search(r'SATPAIR A=(\d+) B=(\d+).*?result=(\w+)(?: time=([\d.]+))?', line)
    if not m: continue
    k = key(int(m[1]), int(m[2])); sat[k] = (m[3], m[4])
    if 's VERIFIED' in line: drat[k] = 'VERIFIED'
    elif 'NOT VERIFIED' in line: drat[k] = 'NOT VERIFIED'
if os.path.exists(D + '/drat_recheck.log'):
    for line in open(D + '/drat_recheck.log'):
        m = re.match(r'RECHECK (\d+) (\d+) (.*)', line)
        if m:
            k = key(int(m[1]), int(m[2]))
            if 's VERIFIED' in m[3]: drat[k] = 'VERIFIED'
            elif 'NOT VERIFIED' in m[3]: drat[k] = 'NOT VERIFIED'
for lf in ('/search_all.log', '/search_hard.log', '/search_hard2.log'):
  if not os.path.exists(D + lf): continue
  for line in open(D + lf):
    m = re.search(r'A=(\d+) B=(\d+).*?result=(\w+)(?:.*nodes=(\d+).*time=([\d.]+))?', line)
    if m and not (m[3] == 'TIMEOUT' and srch.get(key(int(m[1]), int(m[2])), ('-',))[0] in ('UNSAT', 'SAT')):
        srch[key(int(m[1]), int(m[2]))] = (m[3], m[4], m[5])
pairs = [tuple(map(int, l.split())) for l in open(D + '/pairlist.txt')]
rows = []; cnt = {}
for a, b in pairs:
    k = key(a, b)
    search = 'SAT' if k == (4, 4) else 'UNSAT'
    if 11 in k: search = 'UNSAT (via [20,12,5] argument, Step 1)'
    s = sat.get(k, ('-', None)); d = drat.get(k, '-'); e = srch.get(k, ('-', None, None))
    agree = all(x in ('-', 'TIMEOUT', 'TIMEOUT_OR_ERROR') or search.startswith(x) for x in (s[0], e[0]))
    rows.append('| %d,%d | #%d,#%d | %s | %s (%ss) | %s | %s | %s |' % (
        a, b, F2V[a], F2V[b], search, s[0], s[1], d, '%s (%s nodes, %ss)' % e if e[1] else e[0],
        'yes' if agree else '**NO**'))
print('| file ids (A,B) | search verifier ids | search | SAT (CaDiCaL 1.9.5) | DRAT (drat-trim) | exact search | agree |')
print('|---|---|---|---|---|---|---|')
print('\n'.join(rows))
import collections
def status(k):
    s_=sat.get(k,('-',))[0]; d_=drat.get(k,'-'); e_=srch.get(k,('-',))[0]
    cert = (s_=='UNSAT' and d_=='VERIFIED'); ex = e_=='UNSAT'
    if k==(4,4): return 'SAT(both)' if s_=='SAT' and e_=='SAT' else 'SAT?'
    return 'both' if cert and ex else 'DRAT-only' if cert else 'search-only' if ex else 'UNDECIDED'
for grp,name in ((lambda k: 11 not in k,'78 B1=0 pairs'),(lambda k: 11 in k,'13 pairs with #11')):
    c=collections.Counter(status(key(*p)) for p in pairs if grp(key(*p)))
    print('\n%s: %s' % (name, dict(c)))
    print('undecided:', [p for p in pairs if grp(key(*p)) and status(key(*p))=='UNDECIDED'])
