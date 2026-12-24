#!/usr/bin/env python3
"""All cases of enc.orbits(): CNF -> cadical --lrat -> cake_lpr.  usage: certify.py OUT.csv [nosb] ; needs WORK (scratch folder)"""
import csv, hashlib, os, subprocess, sys, time
import enc
B = os.path.dirname(os.path.abspath(__file__)) + '/../../../f42-work/bin/'; W = os.environ['WORK']; sb = 'nosb' not in sys.argv; rows = []
for r in enc.orbits():
    f = f'{W}/r_{"-".join(map(str, r)) or "x"}_{int(sb)}'; enc.write(f + '.cnf', *enc.build(r, sb)); t = time.time()
    rc = subprocess.run([B + 'cadical', '-q', '--unsat', '--lrat', '--binary=false', '-t', '900', f + '.cnf', f + '.lrat'], capture_output=True).returncode
    out = subprocess.run([B + 'cake_lpr', '--CML_HEAP_SIZE=1500', f + '.cnf', f + '.lrat'], capture_output=True, text=True).stdout.splitlines() if rc == 20 else []
    h = lambda p: hashlib.sha256(open(p, 'rb').read()).hexdigest()
    rows.append(['-'.join(map(str, r)) or 'x', 3 - len(r), h(f + '.cnf'), h(f + '.lrat'), os.path.getsize(f + '.lrat'), 's VERIFIED UNSAT' if 's VERIFIED UNSAT' in out else f'NOT CERTIFIED rc={rc}', round(time.time() - t, 1)])
    print(rows[-1][0], rows[-1][4:], flush=True); os.remove(f + '.cnf'); os.remove(f + '.lrat')
csv.writer(open(sys.argv[1], 'w'), lineterminator='\n').writerows([['low_second_level', 'low_outer', 'cnf_sha', 'proof_sha', 'proof_bytes', 'verdict', 'seconds']] + rows)
