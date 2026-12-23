# Run the PROJECT's generators (gen3 = gen2+Lemma B+Lemma D, gen4 = gen2+Lemma B+Lemma H, lex-leader in N and M,
# vertex 0 of max degree D) at small parameters; union over D must be SAT below R and UNSAT at R.
import sys, subprocess, itertools
sys.path.insert(0, '/tmp/claude-0/s/621433997555/scratchpad/exact/k2-bipartite/src')
sys.path.insert(0, '/tmp/claude-0/s/621433997555/scratchpad/referee')
import gen3, gen4, chk
CAD = '/tmp/claude-0/s/621433997555/scratchpad/exact/k2-bipartite/tools/cadical/build/cadical'
fn = '/tmp/claude-0/s/621433997555/scratchpad/referee/small/pipe.cnf'
def run(N, m, n, gen):
    res = {}
    for D in range(2, N - 2):
        if gen == 'gen4': e = gen4.build(N, D, degrange=(0, N - 1), lexN=True, lemE=False, R=n - 1, Bm=m - 1)
        else: e = gen3.build(N, D, R=n - 1, Bm=m - 1, degrange=(0, N - 1), lemE=False, lexN=True)
        e.write(fn)
        out = subprocess.run(['timeout', '1200', 'nice', '-n', '5', CAD, '-q', fn], capture_output=True, text=True).stdout
        st = [l for l in out.splitlines() if l.startswith('s ')]; st = st[0][2:] if st else 'TIMEOUT'
        if st == 'SATISFIABLE':
            model = {int(v) for l in out.splitlines() if l.startswith('v') for v in l.split()[1:] if int(v) > 0}
            st += '(ok)' if chk.verify(N, m, n, model) else '(BAD MODEL)'
        res[D] = st
    anysat = any(v.startswith('SAT') for v in res.values())
    print('K2,%d vs K2,%d N=%d %s: %s  -> %s' % (m, n, N, gen, ' '.join('%d:%s' % (D, v[:5]) for D, v in res.items()), 'SAT' if anysat else 'UNSAT'), flush=True)
for spec in sys.argv[1:]:
    m, n, N, g = spec.split(','); run(int(N), int(m), int(n), g)
