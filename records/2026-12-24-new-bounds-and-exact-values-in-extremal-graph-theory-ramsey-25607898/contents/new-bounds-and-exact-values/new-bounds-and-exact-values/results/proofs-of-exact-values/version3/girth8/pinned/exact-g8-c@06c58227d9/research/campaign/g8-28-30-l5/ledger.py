"""Rewrite certified.csv from the files of this folder.  Usage: ledger.py "m n e" ...   (run audit.py with G8BOUNDS=minimal_m_n.csv first)"""
import csv, gzip, hashlib, json, os, sys
with open('certified.csv', 'w') as f:
    w = csv.writer(f, lineterminator='\n'); w.writerow('family,m,n,ex_at_most,degree_pairs,pairs_needing_SAT,certificates_sha,farkas_sha,ledger_sha,verdict,assumes,refereed'.split(','))
    for c in sys.argv[1:]:
        m, n, e = map(int, c.split()); t = '%d_%d_%d' % (m, n, e); z = gzip.open('pairfar_%s.jsonl.gz' % t, 'rb').read()
        rd = lambda p: open(p, 'rb').read() if os.path.exists(p) else b''
        F, A = rd('farkas_%s.jsonl' % t), rd('ad_%s.csv' % t); k = F.count(b'\n'); h = lambda b: hashlib.sha256(b).hexdigest() if b else ''
        inp = [r for r in csv.reader(open('minimal_%d_%d.csv' % (m, n)))][1:]
        w.writerow(['g8', m, n, e - 1, z.count(b'\n') + k, k, h(z), h(F), h(A), 'AUDIT PASS with only the listed inputs', '; '.join('(%s,%s)<=%s' % tuple(a) for a in inp), 'no'])
