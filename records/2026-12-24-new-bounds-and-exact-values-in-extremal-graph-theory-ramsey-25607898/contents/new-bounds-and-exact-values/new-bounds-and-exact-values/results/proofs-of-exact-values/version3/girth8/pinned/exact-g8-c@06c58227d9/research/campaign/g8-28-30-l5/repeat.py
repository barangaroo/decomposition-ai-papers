#!/usr/bin/env python3
"""repeat.py AUDIT DIR OUT JOBS LIMIT [step ..] : regenerate the CNFs of the listed S and Q steps (default: all) of maxlive_28_30_101_5.json, compare the hash with the steps file, solve and check them again."""
import os, sys
from concurrent.futures import ThreadPoolExecutor
a = sys.argv; HERE = os.path.dirname(os.path.abspath(__file__)); OUT, JOBS, LIM, WHICH = a[3], int(a[4]), int(a[5]), set(map(int, a[6:]))
sys.argv = ['maxlive.py', a[1], a[2], '28', '30', '101', '5', 'lib']
exec(open(HERE + '/maxlive.py').read().split("\nif MODE[0] == 'check':")[0])
J0 = json.load(open(HERE + '/' + FJ)); H = [frozenset(L)]; todo = []
for i, (s0, f, kind, y) in enumerate(J0['steps']):
    if kind != 'P' and (not WHICH or i in WHICH): todo.append((i, (s0, f), kind, y))
    drop((s0, f)); H.append(frozenset(L))


def go(q):
    i, v, kind, y = q
    with drive.CL: F = Q(v, H[y[0]])[0] if kind == 'Q' else cnf2(R, C, SD[v[0]], len(pt(v[1])), pt(v[1]), e)[0]
    r = drive.solve(F, LIM); same = r['cnf_sha'] == (y[1] if kind == 'Q' else y)
    with drive.CL:
        print(i, kind, *v, 'hash equal' if same else 'HASH DIFFERS', r['status'], r.get('verdict', ''), r['solve_s'], flush=True)
        open(OUT, 'a').write(';'.join(map(str, [i, kind, *v, r['cnf_sha'], same, r.get('proof_sha', ''), r.get('verdict', ''), r['solve_s']])) + '\n')


with ThreadPoolExecutor(JOBS) as ex: list(ex.map(go, todo))
print('end', len(todo))
