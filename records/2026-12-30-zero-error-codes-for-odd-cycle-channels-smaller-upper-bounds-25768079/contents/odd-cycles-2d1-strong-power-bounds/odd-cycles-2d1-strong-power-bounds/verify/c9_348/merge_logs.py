"""Join logs/<family>.shard*.jsonl into logs/<family>.jsonl (one certified record per case) and assert completeness."""
import sys, os, json, glob
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")
HERE = os.path.dirname(os.path.abspath(__file__)); os.chdir(HERE); sys.path.insert(0, HERE)
import stab2
import l43
n = {'l43': len(l43.BR)}
nb = len(stab2.branches()); n.update({'stab79_76': nb, 'stab80_79': nb, 'stab78_71': nb})
for fam, cnt in n.items():
    recs = {}
    for f in sorted(glob.glob(os.path.join('logs', fam + '.shard*.jsonl'))):
        for l in open(f):
            r = json.loads(l)
            if r['ok']: recs[r['k']] = r
    assert set(recs) == set(range(cnt)), (fam, cnt, len(recs))
    with open(os.path.join('logs', fam + '.jsonl'), 'w') as out:
        for k in range(cnt): out.write(json.dumps(recs[k]) + '\n')
    cpu = sum(r.get('solve_s', 0) + r.get('check_s', 0) for r in recs.values())
    meth = lambda r: r.get('method', 'sat' if 'cnf_sha' in r else 'count')
    cnt_m = {}
    for r in recs.values(): cnt_m[meth(r)] = cnt_m.get(meth(r), 0) + 1
    nsub = sum(len(r['subcases']) for r in recs.values() if meth(r) == 'zsplit')
    nsubsat = sum(1 for r in recs.values() if meth(r) == 'zsplit' for s in r['subcases'] if s['method'] == 'sat')
    print('%s: %d cases certified %s; third-window subcases %d (%d by SAT); solve+check %.0f s' % (fam, cnt, sorted(cnt_m.items()), nsub, nsubsat, cpu))
