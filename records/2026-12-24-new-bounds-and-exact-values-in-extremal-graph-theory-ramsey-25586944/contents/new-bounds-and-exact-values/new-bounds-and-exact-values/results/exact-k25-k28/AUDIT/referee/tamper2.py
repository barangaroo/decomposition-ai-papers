import sys, os, hashlib, gzip, subprocess, re
ROOT = '/tmp/claude-0/s/621433997555/scratchpad/exact/k2-bipartite'
sys.path.insert(0, ROOT + '/src'); import audit
R = audit.records(); W = '/tmp/claude-0/s/621433997555/scratchpad/referee/tmp/'
CAKE = ['flock', ROOT + '/logs/.cake.lock', ROOT + '/tools/cake_lpr/cake_lpr']
LC = ROOT + '/tools/drat-trim/lrat-check'
nm = sys.argv[1]
prf, psha, csha = [r for r in R[nm] if os.path.exists(r[0])][0]
cnf = [c for c in audit.gen_leaf(nm, csha) if hashlib.sha256(c).hexdigest()[:16] == csha][0]
cf, pf = W + nm + '.cnf', W + nm + '.lrat'
open(cf, 'wb').write(cnf); open(pf, 'wb').write(gzip.open(prf).read())
r = subprocess.run([LC, cf, pf], capture_output=True, text=True); print('lrat-check:', [l for l in r.stdout.splitlines() if 'VERIF' in l or 'FAIL' in l.upper()][:3])
pl = open(pf).read().splitlines()
adds = [l for l in pl if ' d ' not in l]
# pick a line whose id is used as a hint by the LAST line (empty clause derivation)
last = adds[-1].split(); z = last.index('0'); hints = last[z + 1:-1]
used = {h.lstrip('-') for h in hints}
ids = {l.split()[0]: i for i, l in enumerate(pl) if ' d ' not in l}
cand = [ids[h] for h in used if h in ids]
k = cand[0]; print('dropping proof line id', pl[k].split()[0], 'used by final step')
open(pf + '.t', 'w').write('\n'.join(pl[:k] + pl[k + 1:]) + '\n')
r = subprocess.run(CAKE + [cf, pf + '.t'], capture_output=True, text=True); print('cake on tampered:', repr(r.stdout[:80]), repr(r.stderr[:120]))
r = subprocess.run(CAKE + [cf + 'x', pf], capture_output=True, text=True)
for f in (cf, pf, pf + '.t'): os.remove(f)
