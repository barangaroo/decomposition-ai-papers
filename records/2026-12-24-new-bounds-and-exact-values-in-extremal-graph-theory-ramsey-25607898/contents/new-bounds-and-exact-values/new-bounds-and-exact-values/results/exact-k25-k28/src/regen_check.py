"""Regenerate, re-solve and re-check every leaf of the UNSAT side of R(K_{2,5},K_{2,8}) = 22.

For each leaf listed in PROOF_HASHES.tsv this script
  1. regenerates the leaf CNF from the generators in src/ (audit.gen_leaf) and asserts that its sha256
     equals the pinned cnf_sha256 column,
  2. solves it afresh with CaDiCaL, writing an LRAT proof (cadical -q --lrat --binary=false),
  3. checks that proof with cake_lpr, which must print "s VERIFIED UNSAT",
  4. records name, CNF hash match, solve and check seconds and the verdict line, then deletes the CNF and proof.

Usage (tool paths may also be given as environment variables CADICAL, CAKE_LPR, GENG; otherwise PATH is searched):

  python3 src/regen_check.py run --work SCRATCH_DIR --results RESULTS.jsonl [--jobs N]
                                 [--sample K | --only NAME,NAME,... | --only-file FILE]
                                 [--cadical PATH] [--cake PATH] [--geng PATH] [--timeout SEC]
  python3 src/regen_check.py tree --results RESULTS.jsonl --work SCRATCH_DIR
        # case-tree coverage (src/audit.py tree) computed from the OK verdicts in RESULTS.jsonl only
  python3 src/regen_check.py report --results RESULTS.jsonl --out FILE
        # one line per leaf, without machine paths

The results file is appended to line by line, so an interrupted run resumes: leaves with status OK are skipped.
Nothing is trusted from the original solve: the CNF is rebuilt, the proof is new, and the verdict comes from cake_lpr.
"""
import sys as _sys_guard
if not __debug__:
    _sys_guard.exit("This checker relies on assert statements; run it without python -O.")
import sys, os, json, time, hashlib, argparse, shutil, subprocess, resource, collections
from multiprocessing import Pool

HERE = os.path.dirname(os.path.abspath(__file__))
PKG = os.path.dirname(HERE)
sys.path.insert(0, HERE)

TOOLS = {}


def load_audit(geng):
    """import src/audit.py and point its path constants at this checkout (no edit to audit.py)."""
    import audit
    audit.ROOT = PKG
    audit.T = os.path.join(PKG, 'tools')
    audit.GENG = geng
    audit.LOG = os.path.join(PKG, 'logs')
    sf = os.path.join(PKG, 'notes', 'splits.json')
    audit.SPLITFILE = sf
    audit.SPLITS = {k: [tuple(b) for b in v] for k, v in json.load(open(sf)).items()}
    return audit


def pinned():
    out = collections.OrderedDict()
    for l in open(os.path.join(PKG, 'PROOF_HASHES.tsv')):
        if l.startswith('#') or not l.strip():
            continue
        f = l.split('\t')
        out[f[0]] = f[1].strip()
    return out


def family(nm):
    if nm.startswith('iiiB'):
        return 'iiiB'
    base = nm.split('_')[0]
    return base + ('_split' if '_s' in nm else '')


def _init(tools):
    TOOLS.update(tools)
    global AUDIT
    AUDIT = load_audit(tools['geng'])


def _child_cpu():
    r = resource.getrusage(resource.RUSAGE_CHILDREN)
    return r.ru_utime + r.ru_stime


def check_one(args):
    nm, want, work, timeout = args
    out = {'name': nm, 'family': family(nm)}
    t0 = time.time()
    cands = AUDIT.gen_leaf(nm, want[:16])
    shas = [hashlib.sha256(c).hexdigest() for c in cands]
    out['gen_s'] = round(time.time() - t0, 2)
    pick = [i for i, s in enumerate(shas) if s == want]
    out['cnf_sha256'] = want if pick else (shas[0] if shas else None)
    out['cnf_sha_match'] = bool(pick)
    if not pick:
        out['status'] = 'CNF-SHA-MISMATCH'
        return out
    cf = os.path.join(work, nm + '.cnf')
    pf = os.path.join(work, nm + '.lrat')
    try:
        with open(cf, 'wb') as fo:
            fo.write(cands[pick[0]])
        # re-read from disk and re-hash: the file handed to the solver and checker is the pinned CNF
        h = hashlib.sha256()
        with open(cf, 'rb') as fi:
            for b in iter(lambda: fi.read(1 << 22), b''):
                h.update(b)
        assert h.hexdigest() == want, (nm, 'CNF on disk differs from pinned hash')
        c0, t0 = _child_cpu(), time.time()
        try:
            r = subprocess.run([TOOLS['cadical'], '-q', '--lrat', '--binary=false', cf, pf],
                               capture_output=True, text=True, timeout=timeout)
            sol_line = ' '.join(l for l in r.stdout.splitlines() if l.startswith('s '))
            rc = r.returncode
        except subprocess.TimeoutExpired:
            sol_line, rc = 'TIMEOUT', None
        out['solve_s'] = round(time.time() - t0, 2)
        out['solve_cpu_s'] = round(_child_cpu() - c0, 2)
        out['solver'] = sol_line
        out['solver_rc'] = rc
        if rc != 20 or sol_line != 's UNSATISFIABLE':
            out['status'] = 'SOLVE-FAIL'
            return out
        out['lrat_bytes'] = os.path.getsize(pf)
        c0, t0 = _child_cpu(), time.time()
        try:
            r = subprocess.run([TOOLS['cake'], cf, pf], capture_output=True, text=True, timeout=timeout)
            verdict = ' '.join(l.strip() for l in r.stdout.splitlines() if l.startswith('s '))
            crc = r.returncode
            if not verdict:
                verdict = 'NO-VERDICT ' + (r.stdout + r.stderr).strip().replace('\n', ' ')[:200]
        except subprocess.TimeoutExpired:
            verdict, crc = 'TIMEOUT', None
        out['check_s'] = round(time.time() - t0, 2)
        out['check_cpu_s'] = round(_child_cpu() - c0, 2)
        out['verdict'] = verdict
        out['checker_rc'] = crc
        out['status'] = 'OK' if verdict == 's VERIFIED UNSAT' else 'CHECK-FAIL'
        return out
    finally:
        for p in (cf, pf):
            if os.path.exists(p):
                os.remove(p)


def tool(opt, env, name):
    p = opt or os.environ.get(env) or shutil.which(name)
    assert p and os.path.exists(p), 'cannot find %s: give --%s or set %s' % (name, name, env)
    return os.path.abspath(p)


def done_ok(results):
    ok = {}
    if os.path.exists(results):
        for l in open(results):
            if l.strip():
                d = json.loads(l)
                if d.get('status') == 'OK':
                    ok[d['name']] = d
    return ok


def cmd_run(a):
    tools = {'cadical': tool(a.cadical, 'CADICAL', 'cadical'),
             'cake': tool(a.cake, 'CAKE_LPR', 'cake_lpr'),
             'geng': tool(a.geng, 'GENG', 'geng')}
    want = pinned()
    assert len(want) == 2874, len(want)
    names = list(want)
    if a.only:
        names = [n for n in a.only.split(',') if n]
    if a.only_file:
        names = [l.split()[0] for l in open(a.only_file) if l.strip() and not l.startswith('#')]
    for n in names:
        assert n in want, ('not a pinned leaf', n)
    ok = done_ok(a.results)
    todo = [n for n in names if n not in ok]
    if a.sample:
        todo = todo[::max(1, len(todo) // a.sample)][:a.sample]
    os.makedirs(a.work, exist_ok=True)
    print('leaves: %d listed, %d already OK, %d to run, jobs %d' % (len(names), len(ok), len(todo), a.jobs), flush=True)
    t0 = time.time()
    nok = nbad = 0
    tasks = [(n, want[n], a.work, a.timeout) for n in todo]
    with Pool(a.jobs, initializer=_init, initargs=(tools,)) as pool, open(a.results, 'a') as fo:
        for d in pool.imap_unordered(check_one, tasks):
            fo.write(json.dumps(d) + '\n')
            fo.flush()
            if d['status'] == 'OK':
                nok += 1
            else:
                nbad += 1
                print('!!', json.dumps(d), flush=True)
            if (nok + nbad) % 25 == 0 or d['status'] != 'OK':
                print('%6d/%d ok=%d bad=%d elapsed %.0fs' % (nok + nbad, len(todo), nok, nbad, time.time() - t0), flush=True)
    print('done: ok=%d bad=%d wall %.0fs' % (nok, nbad, time.time() - t0), flush=True)
    return 0 if nbad == 0 else 1


def latest(results):
    """Read raw JSON-lines results, or the archived tab-separated report (AUDIT/regen_2026-12-23.txt)."""
    last = collections.OrderedDict()
    for l in open(results):
        if l.strip() and not l.startswith('#'):
            if l.lstrip().startswith('{'):
                d = json.loads(l)
            else:
                f = l.rstrip('\n').split('\t')
                assert len(f) == 6, 'unexpected report line: %r' % l
                d = {'name': f[0], 'cnf_sha_match': f[1] == 'yes', 'status': f[4], 'verdict': f[5]}
                if d['status'] == 'OK':
                    assert d['cnf_sha_match'] and d['verdict'] == 's VERIFIED UNSAT', 'OK line without a match and a verdict: %r' % l
            if d['name'] in last and last[d['name']].get('status') == 'OK' and d.get('status') != 'OK':
                continue
            last[d['name']] = d
    return last


def cmd_report(a):
    want = pinned()
    last = latest(a.results)
    with open(a.out, 'w') as fo:
        fo.write('# leaf\tcnf_sha256_matches_pinned\tsolve_s\tcheck_s\tstatus\tcake_lpr_verdict\n')
        for n in want:
            d = last.get(n)
            if d is None:
                fo.write('%s\t-\t-\t-\tNOT-RUN\t-\n' % n)
                continue
            fo.write('%s\t%s\t%s\t%s\t%s\t%s\n' % (n, 'yes' if d.get('cnf_sha_match') else 'NO',
                                                 d.get('solve_s', '-'), d.get('check_s', '-'),
                                                 d['status'], d.get('verdict', '-')))
    print('wrote', a.out)


def cmd_tree(a):
    # audit.py tree reads <LOG>/audit_proofs.txt and counts lines with status OK; feed it the new verdicts only
    audit = load_audit(a.geng or os.environ.get('GENG') or shutil.which('geng') or 'geng')
    log = os.path.join(a.work, 'tree_logs')
    os.makedirs(log, exist_ok=True)
    with open(os.path.join(log, 'audit_proofs.txt'), 'w') as fo:
        for n, d in latest(a.results).items():
            fo.write(json.dumps({'name': n, 'status': d['status']}) + '\n')
    audit.LOG = log
    return 0 if audit.tree_from_audit() else 1


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    s = p.add_subparsers(dest='cmd', required=True)
    r = s.add_parser('run')
    r.add_argument('--work', required=True)
    r.add_argument('--results', required=True)
    r.add_argument('--jobs', type=int, default=int(os.environ.get('LAB_CORES', '2')))
    r.add_argument('--sample', type=int)
    r.add_argument('--only')
    r.add_argument('--only-file')
    r.add_argument('--cadical')
    r.add_argument('--cake')
    r.add_argument('--geng')
    r.add_argument('--timeout', type=float, default=None)
    t = s.add_parser('tree')
    t.add_argument('--results', required=True)
    t.add_argument('--work', required=True)
    t.add_argument('--geng')
    o = s.add_parser('report')
    o.add_argument('--results', required=True)
    o.add_argument('--out', required=True)
    a = p.parse_args()
    sys.exit({'run': cmd_run, 'tree': cmd_tree, 'report': cmd_report}[a.cmd](a) or 0)
