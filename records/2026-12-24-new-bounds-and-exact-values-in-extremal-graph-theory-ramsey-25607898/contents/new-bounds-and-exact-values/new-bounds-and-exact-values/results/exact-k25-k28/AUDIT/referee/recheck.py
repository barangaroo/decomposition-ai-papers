# Referee re-check: regenerate leaf CNF from the project generators, compare sha with solve-time record,
# decompress stored proof, compare proof sha, run cake_lpr directly (flock on the project lock to avoid OOM).
import sys, os, json, hashlib, gzip, subprocess, time
ROOT = '/tmp/claude-0/s/621433997555/scratchpad/exact/k2-bipartite'
sys.path.insert(0, ROOT + '/src')
import audit
W = '/tmp/claude-0/s/621433997555/scratchpad/referee/tmp'; os.makedirs(W, exist_ok=True)
OUT = '/tmp/claude-0/s/621433997555/scratchpad/referee/recheck.jsonl'
done = set()
if os.path.exists(OUT): done = {json.loads(l)['name'] for l in open(OUT)}
R = audit.records()
for nm in [l.strip() for l in open(sys.argv[1]) if l.strip()]:
    if nm in done: continue
    t0 = time.time(); d = {'name': nm}
    recs = [r for r in R.get(nm, []) if os.path.exists(r[0])]
    if not recs: d['status'] = 'NO-RECORD'; open(OUT, 'a').write(json.dumps(d) + '\n'); continue
    prf, psha, csha = recs[0]
    cands = audit.gen_leaf(nm, csha)
    if csha is None:   # c11: compare with stored cube file
        cnf = cands[0]; f = os.path.join(ROOT, 'cubes11', nm + '.cnf')
        stored = open(f, 'rb').read() if os.path.exists(f) else gzip.open(f + '.gz', 'rb').read()
        d['cnf_match'] = (stored == cnf)
    else:
        m = [c for c in cands if hashlib.sha256(c).hexdigest()[:16] == csha]
        d['cnf_match'] = bool(m); cnf = m[0] if m else cands[0]
    # header sanity: declared clause count equals actual
    hdr = [l for l in cnf.split(b'\n') if l.startswith(b'p cnf')][0].split()
    ncl = sum(1 for l in cnf.split(b'\n') if l and not l.startswith(b'c') and not l.startswith(b'p'))
    d['hdr_ok'] = int(hdr[3]) == ncl
    cf = os.path.join(W, nm + '.cnf'); pf = os.path.join(W, nm + '.lrat')
    open(cf, 'wb').write(cnf)
    h = hashlib.sha256()
    with gzip.open(prf, 'rb') as fi, open(pf, 'wb') as fo:
        while True:
            b = fi.read(1 << 22)
            if not b: break
            h.update(b); fo.write(b)
    d['proof_match'] = h.hexdigest()[:16] == psha; d['proof_bytes'] = os.path.getsize(pf)
    r = ''
    for attempt in range(3):
        r = subprocess.run(['flock', ROOT + '/logs/.cake.lock', 'nice', '-n', '5', ROOT + '/tools/cake_lpr/cake_lpr', cf, pf],
                           capture_output=True, text=True).stdout.strip()
        if r: break
        time.sleep(30)
    d['cake'] = r.replace('\n', ' ')
    os.remove(cf); os.remove(pf)
    d['status'] = 'OK' if (d['cnf_match'] and d['proof_match'] and d['hdr_ok'] and 's VERIFIED UNSAT' in r) else 'FAIL'
    d['secs'] = round(time.time() - t0, 1)
    open(OUT, 'a').write(json.dumps(d) + '\n')
print('done')
