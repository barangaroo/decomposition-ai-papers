import sys as _sys_guard
if not __debug__:
    _sys_guard.exit("This checker relies on assert statements; run it without python -O.")
# Solve a hard leaf cube  c<case>_<k>  by a local case split on edge variables.
#   python3 src/split_runner.py CASE K "u1-v1,u2-v2,..."      (all 2^m colourings of the listed edges)
# Branch j adds unit literals fixing the listed edges; the branches cover every assignment (checked by
# audit.split_covers). The split is recorded in notes/splits.json under the leaf name; branch leaves are
# named <leaf>_s<j> and solved/checked exactly like src/runner.py (CaDiCaL LRAT + cake_lpr), results in
# logs/res_split.txt, proofs in work_split/.
import sys, os, json, subprocess, hashlib, time, gzip, shutil, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import audit
ROOT = audit.ROOT; T = audit.T
c, k, spec = sys.argv[1], int(sys.argv[2]), sys.argv[3]
parent = sys.argv[4] if len(sys.argv) > 4 else ''   # e.g. '15' or '15_3': split branch c<c>_<k>_s15 (_s3) further
use4 = os.environ.get('USE4', '1') == '1'
edges = [tuple(map(int, p.split('-'))) for p in spec.split(',')]
e, D, body = audit.runner_base(c, use4)
vs = [e.x(u, v) for u, v in edges]
branches = [tuple(v if b else -v for v, b in zip(vs, bits)) for bits in itertools.product((1, 0), repeat=len(vs))]
assert audit.split_covers(branches)
leaf = 'c%s_%04d' % (c, k) + ''.join('_s' + t for t in parent.split('_') if t)
_, _, base_units = audit.leaf_parse(leaf) if parent else (None, None, ())
S = json.load(open(audit.SPLITFILE)) if os.path.exists(audit.SPLITFILE) else {}
if leaf in S: assert [tuple(b) for b in S[leaf]] == branches, 'different split already recorded'
S[leaf] = [list(b) for b in branches]
json.dump(S, open(audit.SPLITFILE, 'w'), indent=0)
open(os.path.join(ROOT, 'notes', 'splits_human.txt'), 'a').write(
    '%s: all 2^%d colourings of edges %s (x = 1 means red); variables %s; use4=%s\n' % (leaf, len(vs), edges, vs, use4))
res = os.path.join(ROOT, 'logs', 'res_split.txt'); work = os.path.join(ROOT, 'work_split'); os.makedirs(work, exist_ok=True)
done = {l.split()[0] for l in open(res)} if os.path.exists(res) else set()
TL = os.environ.get('TL', '1800'); NICE = os.environ.get('NICE', '5')
for j, b in enumerate(branches):
    name = '%s_s%d' % (leaf, j)
    if name in done: continue
    try: os.close(os.open(os.path.join(work, name + '.claim'), os.O_CREAT | os.O_EXCL))
    except FileExistsError: continue
    data = audit.runner_cnf(c, k, use4, tuple(base_units) + tuple(b))
    cnf = os.path.join(work, name + '.cnf'); prf = os.path.join(work, name + '.lrat')
    open(cnf, 'wb').write(data); csha = hashlib.sha256(data).hexdigest()[:16]
    t0 = time.time()
    out = subprocess.run(['timeout', TL, 'nice', '-n', NICE, T + '/cadical/build/cadical', '-q', '--lrat', '--binary=false', cnf, prf],
                         capture_output=True, text=True).stdout
    t1 = time.time()
    st = [l for l in out.splitlines() if l.startswith('s ')]; st = st[0] if st else 's ?'
    if st == 's UNSATISFIABLE':
        chk = subprocess.run([ROOT + '/src/cake.sh', cnf, prf], capture_output=True, text=True).stdout.strip().replace('\n', ' ')
        psz = os.path.getsize(prf)
        psha = hashlib.sha256(open(prf, 'rb').read()).hexdigest()[:16]
        with open(prf, 'rb') as fi, gzip.open(prf + '.gz', 'wb', compresslevel=1) as fo: shutil.copyfileobj(fi, fo)
        os.remove(prf)
    else:
        chk = '-'; psz = 0; psha = '-'
        if 'SATISFIABLE' in st: os.rename(cnf, cnf + '.SAT'); open(res + '.SAT', 'a').write(name + '\n' + out)
    if os.path.exists(prf): os.remove(prf)
    if os.path.exists(cnf): os.remove(cnf)
    with open(res, 'a') as f:
        f.write('%s %s | %s | units=%s solve_s=%.2f proof_bytes=%d proof_sha256_16=%s cnf_sha256_16=%s\n' % (name, st, chk, list(base_units) + list(b), t1 - t0, psz, psha, csha))
print('done', leaf)
