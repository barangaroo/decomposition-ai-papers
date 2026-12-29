"""Parallel LRAT driver: for every instance of a claim, write CNF, run cadical --lrat, check with cake_lpr (formally verified).
Records one JSON line per instance; asserts every instance is cake_lpr 's VERIFIED UNSAT'."""
import sys, os, json, time, subprocess, hashlib
from multiprocessing import get_context
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")
TMP = os.environ.get('LRAT_TMP', os.path.join(os.path.dirname(os.path.abspath(__file__)), 'tmp_lrat'))
os.makedirs(TMP, exist_ok=True)
BUILDERS = {}
def solve(args):
    name, k = args[0], args[1]
    builder = args[2] if len(args) > 2 else BUILDERS[name]
    c = builder(k)
    os.makedirs(TMP, exist_ok=True)
    f = os.path.join(TMP, '%s_%d.cnf' % (name, k))
    c.write(f)
    h = hashlib.sha256(open(f, 'rb').read()).hexdigest()[:16]
    t = time.time()
    r = subprocess.run(['cadical', '-q', '--lrat', '--no-binary', f, f + '.lrat'], capture_output=True, text=True)
    t1 = time.time() - t
    if r.returncode != 20:
        os.remove(f); 
        if os.path.exists(f + '.lrat'): os.remove(f + '.lrat')
        return dict(claim=name, k=k, rc=r.returncode, ok=False, cnf_sha=h)
    v = subprocess.run(['cake_lpr', f, f + '.lrat'], capture_output=True, text=True)
    ok = 's VERIFIED UNSAT' in v.stdout
    os.remove(f); os.remove(f + '.lrat')
    return dict(claim=name, k=k, rc=20, ok=ok, cnf_sha=h, vars=c.nv, clauses=len(c.cl), solve_s=round(t1, 2), check_s=round(time.time() - t - t1, 2))
def run(name, n, builder, workers, log):
    t0 = time.time(); bad = 0
    BUILDERS[name] = builder          # inherited by the forked workers; tasks carry only (name, k)
    with get_context('fork').Pool(workers) as pool, open(log, 'a') as L:
        for i, res in enumerate(pool.imap_unordered(solve, [(name, k) for k in range(n)], chunksize=1)):
            L.write(json.dumps(res) + '\n'); L.flush()
            if not res['ok']: bad += 1
            if (i + 1) % 100 == 0 or i + 1 == n:
                print('%s %d/%d bad=%d t=%.0fs' % (name, i + 1, n, bad, time.time() - t0), flush=True)
    assert bad == 0, '%s: %d instances not certified' % (name, bad)
    print('%s: ALL %d instances cake_lpr VERIFIED UNSAT (%.0fs)' % (name, n, time.time() - t0), flush=True)
