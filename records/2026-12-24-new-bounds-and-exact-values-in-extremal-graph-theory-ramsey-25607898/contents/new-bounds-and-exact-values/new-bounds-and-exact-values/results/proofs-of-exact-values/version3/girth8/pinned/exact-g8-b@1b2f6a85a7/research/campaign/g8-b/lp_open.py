#!/usr/bin/env python3
"""Run thread zar's star LP and neighbourhood LP (claude/exact-zar 88d2be5, research/campaign/g8-hard) on the pairs of a cell that have no
cake_lpr refutation yet.  Usage: G8BOUNDS=conditional/lp_bounds.csv ZAR=<checkout of g8-hard> lp_open.py a,b ...
Appends integer Farkas certificates to conditional/farkas_ROWS_COLS_E.jsonl: {"pair": "D|R", "lp": star|nbhd, "y": [...]}."""
import csv, json, os, sys, time
sys.path.insert(0, os.environ['ZAR'])
import bounds, star_lp, nbhd_lp
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from run_plan import load, job, C
from pairs import pairs
from run_types import name
from run_pairs import verified, balls_done
U, P = load(); U[22, 26] = min(U[22, 26], 78); U[23, 25] = min(U[23, 25], 78)
P0 = load()[0]
for s in sys.argv[1:]:
    m, n, e, cm, rm, _, _ = job(*map(int, s.split(',')), P0, P); t = '%d_%d_%d' % (m, n, e); f = C + '/farkas_%s.jsonl' % t
    have = {json.loads(l)['pair'] for l in open(f)} if os.path.exists(f) else set()
    done = verified(C + '/pairs_%s.csv' % t) | balls_done(C + '/balls_%s.csv' % t) | have; L = [(D, R) for D, R in pairs(m, n, e, cm, rm, P0)]
    todo = [(D, R) for D, R in L if name(D) + '|' + name(R) not in done]; t0 = time.time(); left = []
    for D, R in todo:
        for lp, M in (('star', star_lp), ('nbhd', nbhd_lp)):
            V, K, h, A = M.model(tuple(sorted(R)), tuple(sorted(D)), m, n, e); y = nbhd_lp.farkas(V, K, h, A, set())
            if y is not None: open(f, 'a').write(json.dumps(dict(pair=name(D) + '|' + name(R), lp=lp, y=[[list(k), v] for k, v in zip(K, y) if v]), separators=(',', ':')) + '\n'); break
        else: left.append(name(D) + '|' + name(R))
    print(s, 'pairs', len(L), 'open before LP', len(todo), 'still open', len(left), left[:80], '%.0f s' % (time.time() - t0), flush=True)
