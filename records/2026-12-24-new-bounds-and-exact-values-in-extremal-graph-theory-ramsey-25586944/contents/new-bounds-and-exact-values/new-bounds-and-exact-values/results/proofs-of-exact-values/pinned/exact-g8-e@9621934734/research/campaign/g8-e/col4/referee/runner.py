"""run4.certify and cake_lpr under attack; hashes of finished rows regenerated with the present enc4."""
import sys, os, csv, hashlib, subprocess, glob
sys.path.insert(0, '..'); import enc4, run4
W = os.environ['WORK']; B = run4.B
for f in glob.glob('../run_*.csv'):
    for r in csv.DictReader(open(f)):
        if ',' in r['pair'].split('@')[1]: continue
        q, y = r['pair'].split('@'); t = tuple(tuple(map(int, a.split('.'))) for a in r['type'].split()); enc4.write(W + '/h.cnf', *enc4.build(run4.degs(q), int(y), t))
        print(os.path.basename(f), r['pair'], r['type'], r['verdict'], 'hash ok' if hashlib.sha256(open(W + '/h.cnf', 'rb').read()).hexdigest() == r['cnf_sha'] else 'HASH DIFFERS', flush=True)
R = [4]*10 + [3]*12; t = ((4, 0), (3, 0), (3, 0), (3, 0)); print('realisable case ->', run4.certify(R, 1, t, 60)[3])
R = [4]*13 + [3]*11; t = ((4, 2), (3, 0), (3, 0), (3, 0)); print('unsat ->', run4.certify(R, 4, t, 60)[3]); print('timeout ->', run4.certify(R, 4, ((4, 1), (3, 0), (3, 0), (3, 0)), 2)[3])
n, cl = enc4.build(R, 4, t); c = W + '/a.cnf'; enc4.write(c, n, cl); subprocess.run([B + 'cadical', '-q', '--unsat', '--lrat', '--binary=false', c, W + '/a.lrat'], stdout=subprocess.DEVNULL)
def cake(c, p): o = subprocess.run([B + 'cake_lpr', '--CML_HEAP_SIZE=1000', c, p], capture_output=True, text=True); return 's VERIFIED UNSAT' in o.stdout.splitlines(), (o.stdout + o.stderr).strip()[:80]
P = open(W + '/a.lrat').read().splitlines(True); print('good proof', cake(c, W + '/a.lrat'))
open(W + '/b.lrat', 'w').writelines(P[:-1]); print('last step cut', cake(c, W + '/b.lrat')); open(W + '/b.lrat', 'w'); print('empty proof', cake(c, W + '/b.lrat')); print('missing cnf', cake(W + '/none.cnf', W + '/a.lrat'))
R2 = [4]*10 + [3]*12; enc4.write(W + '/s.cnf', *enc4.build(R2, 1, ((4, 0), (3, 0), (3, 0), (3, 0)))); print('other (satisfiable) cnf', cake(W + '/s.cnf', W + '/a.lrat'))
