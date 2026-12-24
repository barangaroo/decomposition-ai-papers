import sys, subprocess, time
sys.path.insert(0, '/tmp/claude-0/s/621433997555/scratchpad/referee')
import myenc, chk
CAD = '/tmp/claude-0/s/621433997555/scratchpad/exact/k2-bipartite/tools/cadical/build/cadical'
DT = '/tmp/claude-0/s/621433997555/scratchpad/exact/k2-bipartite/tools/drat-trim/drat-trim'
W = '/tmp/claude-0/s/621433997555/scratchpad/referee/small/'
def solve(N, m, n, tl=1800, proof=False):
    vid, cls = myenc.encode(N, m, n)
    fn = W + 'k_%d_%d_%d.cnf' % (N, m, n)
    with open(fn, 'w') as f:
        f.write('p cnf %d %d\n' % (len(vid), len(cls)))
        for c in cls: f.write(' '.join(map(str, c)) + ' 0\n')
    t = time.time()
    args = ['timeout', str(tl), 'nice', '-n', '5', CAD, '-q', fn] + ([fn + '.drat', '--binary=false'] if proof else [])
    out = subprocess.run(args, capture_output=True, text=True).stdout
    st = [l for l in out.splitlines() if l.startswith('s ')]
    st = st[0] if st else 's TIMEOUT'
    res = st
    if 's SATISFIABLE' in st:
        model = {int(v) for l in out.splitlines() if l.startswith('v') for v in l.split()[1:] if int(v) > 0}
        res += ' verified=%s' % chk.verify(N, m, n, model)
    elif 'UNSAT' in st and proof:
        d = subprocess.run(['nice', '-n', '5', DT, fn, fn + '.drat', '-t', '20000'], capture_output=True, text=True).stdout
        res += ' drat-trim: ' + ('VERIFIED' if 's VERIFIED' in d else 'NOT VERIFIED ' + d[-300:])
        subprocess.run(['rm', '-f', fn + '.drat'])
    subprocess.run(['rm', '-f', fn])
    return res, time.time() - t
for spec in sys.argv[1:]:
    m, n, N = map(int, spec.split(','))
    r, dt = solve(N, m, n, proof=True)
    print('R(K2,%d,K2,%d) N=%d: %s  (%.1fs)' % (m, n, N, r, dt), flush=True)
