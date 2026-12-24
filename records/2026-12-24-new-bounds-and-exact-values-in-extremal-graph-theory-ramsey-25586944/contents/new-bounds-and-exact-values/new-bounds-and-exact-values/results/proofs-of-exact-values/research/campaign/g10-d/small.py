"""Certify the small base cells (and re-certify (19,26) as the reproduction step) with the published encoder."""
import csv, os, subprocess, sys
from pipe import *
ENC = ROOT + '/research/results/bipartite-girth10-rect/certify/encode.py'
rows = []
A26 = [r for r in csv.DictReader(open(os.path.dirname(ENC) + '/degree_bounds.csv')) if (r['m'], r['n']) == ('19', '26')][0]['encode_args']
for m, n, ex, args in [(5,5,10,''),(5,6,11,''),(6,6,12,''),(6,7,13,''),(7,7,15,''),(7,8,16,''),(7,9,17,''),(8,8,17,''),(19,26,60,A26)]:
    f = '/dev/shm/small_%d_%d.cnf' % (m, n)
    subprocess.run([sys.executable, ENC, str(m), str(n), str(ex+1), f] + args.split(), check=True, stdout=subprocess.DEVNULL)
    c = sha(f); st, ps, nb, t = solve_check(f, 600, heap=2500 if m > 10 else 600); os.remove(f)
    print(m, n, ex, c, st, t, flush=True)
    if m < 10: rows.append(['girth>=10', m, n, ex, c, ps, nb, st, t, args])
with open('small_certified.csv', 'w') as f:
    w = csv.writer(f, lineterminator='\n'); w.writerow('family,m,n,ex,cnf_sha,proof_sha,proof_bytes,verdict,seconds,encode_args'.split(',')); w.writerows(rows)
