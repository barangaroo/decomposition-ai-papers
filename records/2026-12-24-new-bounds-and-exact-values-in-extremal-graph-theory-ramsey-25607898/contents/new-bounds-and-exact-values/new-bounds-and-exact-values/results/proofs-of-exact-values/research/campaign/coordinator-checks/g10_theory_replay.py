#!/usr/bin/env python3
"""Run in research/campaign/g10-theory: python3 ../coordinator-checks/g10_theory_replay.py
Replays the dependency order of cells/*.json by m+n, starting from the certified ledger only: each cell's refuted edge count must equal the bound that
follows from cells of smaller m+n (or lie one above it, when a cell proved later already gives the value by deletion). It does not re-check the certificates (referee_check.py) or the SAT steps (g10_theory_reprove.py)."""
import glob, json, os, sys
sys.path.insert(0, os.getcwd())
import chain
t = chain.table(); cert = chain.ledger(); assert all(cert[k] == t[k] for k in cert if k in t)
C = [json.load(open(f)) for f in glob.glob('cells/*.json')]; n = 0
for S in sorted({r['m'] + r['n'] for r in C}):
    U = chain.bounds(cert, stop=S); now = [r for r in C if r['m'] + r['n'] == S]
    for r in now:
        k = r['m'], r['n']; assert r['ex'] == t[k] and r['complete']
        assert r['ex'] <= U[k] <= (r['ex'] if r['e'] is None else r['e']) and (r['e'] is None or r['e'] == r['ex'] + 1), k
        if r['e'] and U[k] == r['ex']: print(k, 'also follows by deletion from cells proved later')
        n += 1; print(k, r['ex'], 'deletion' if r['e'] is None else f"{r['mode']}, {len(r['sat'])} SAT steps")
    cert.update({(r['m'], r['n']): r['ex'] for r in now})
print('PASS', n, 'cells')
