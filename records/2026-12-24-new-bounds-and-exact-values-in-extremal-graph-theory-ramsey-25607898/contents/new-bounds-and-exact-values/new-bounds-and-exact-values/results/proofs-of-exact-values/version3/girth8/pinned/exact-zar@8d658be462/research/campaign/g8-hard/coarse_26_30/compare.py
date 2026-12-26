"""compare.py MINE.csv FIRST.csv : second run against first run of the same table (pair, conf); CNF and proof hashes"""
import csv, sys
a, b = ({(r['pair'], r['conf']): r for r in csv.DictReader(open(f)) if r['verdict'] == 's VERIFIED UNSAT'} for f in sys.argv[1:3])
bad = [r for r in csv.DictReader(open(sys.argv[1])) if (r['pair'], r['conf']) not in a]; c = [k for k in a if k in b]
print('mine verified', len(a), '| also in first', len(c), '| cnf equal', sum(a[k]['cnf_sha'] == b[k]['cnf_sha'] for k in c), '| proof equal', sum(a[k]['proof_sha'] == b[k]['proof_sha'] for k in c), '| not verified', len(bad))
for r in bad: print('  NOT VERIFIED', r['conf'], r['verdict'], r['seconds'])
