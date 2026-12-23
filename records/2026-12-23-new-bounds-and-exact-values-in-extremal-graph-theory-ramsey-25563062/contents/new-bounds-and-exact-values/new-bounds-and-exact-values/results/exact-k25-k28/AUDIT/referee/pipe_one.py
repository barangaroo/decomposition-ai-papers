import sys, subprocess
sys.path.insert(0, '/tmp/claude-0/s/621433997555/scratchpad/exact/k2-bipartite/src'); sys.path.insert(0, '/tmp/claude-0/s/621433997555/scratchpad/referee')
import gen4, chk
CAD = '/tmp/claude-0/s/621433997555/scratchpad/exact/k2-bipartite/tools/cadical/build/cadical'
m, n, N = map(int, sys.argv[1:4]); fn = '/tmp/claude-0/s/621433997555/scratchpad/referee/small/one.cnf'
for D in map(int, sys.argv[4].split(',')):
    e = gen4.build(N, D, degrange=(0, N - 1), lexN=True, lemE=False, R=n - 1, Bm=m - 1); e.write(fn)
    out = subprocess.run(['timeout', '900', 'nice', '-n', '5', CAD, '-q', fn], capture_output=True, text=True).stdout
    st = [l for l in out.splitlines() if l.startswith('s ')]; st = st[0] if st else 'TIMEOUT'
    if 'SATISFIABLE' in st and 'UN' not in st:
        model = {int(v) for l in out.splitlines() if l.startswith('v') for v in l.split()[1:] if int(v) > 0}
        st += ' verified=%s' % chk.verify(N, m, n, model)
    print(m, n, N, 'D=%d' % D, st, flush=True)
