import sys, os, json, hashlib, gzip
from multiprocessing import Pool
ROOT = '/tmp/claude-0/s/621433997555/scratchpad/exact/k2-bipartite'
sys.path.insert(0, ROOT + '/src')
import audit
OUT = sys.argv[1]
ok = {}
for l in open(ROOT + '/logs/audit_proofs.txt'):
    l = l.strip()
    if not l: continue
    d = json.loads(l)
    if d['status'] == 'OK': ok[d['name']] = d
R = audit.records()
def work(nm):
    d = ok[nm]
    recs = R.get(nm, [])
    prf, psha, csha = recs[-1] if recs else (None, None, None)
    for c in recs:
        if os.path.exists(c[0]): prf, psha, csha = c; break
    if not prf or not os.path.exists(prf):
        return (nm, d['cnf_sha256'], '', '', psha or '', 'NO-FILE')
    hu = hashlib.sha256(); hg = hashlib.sha256()
    with open(prf, 'rb') as f: 
        for b in iter(lambda: f.read(1 << 22), b''): hg.update(b)
    with gzip.open(prf, 'rb') as f:
        for b in iter(lambda: f.read(1 << 22), b''): hu.update(b)
    u = hu.hexdigest()
    return (nm, d['cnf_sha256'], u, hg.hexdigest(), psha, 'MATCH' if u[:16] == psha else 'PREFIX-MISMATCH')
if __name__ == '__main__':
    names = sorted(ok)
    with Pool(3) as p, open(OUT, 'w') as fo:
        for r in p.imap(work, names, chunksize=4):
            fo.write('\t'.join(r) + '\n'); fo.flush()
