"""Test of rootpair.py: real girth >= 8 graphs with minimum degree 3 on both sides (certificates minus random vertices and edges), labelled as in Lemma 5 of
../g8-m26-29, must have their case in case_list() for their own degree pair, and the CNF must accept them.  As a control the CNF for a pair whose largest row degree
is lowered by one must reject the same graph.  Usage: validate_rootpair.py SEED COUNT"""
import random, sys, tempfile
import rootpair as RP
import validate as V            # ../g8-m26-29/validate.py (path set by rootpair)
from pysat.formula import CNF
from pysat.solvers import Solver
rng = random.Random(int(sys.argv[1])); k = ctl = depth = 0; seen = {}
while k < int(sys.argv[2]):
    m, n, cols, lr, lc = V.random_graph(rng)
    if lr or lc or min(m, n) < 14: continue
    e = sum(map(len, cols)); R = sorted(sum(a in c for c in cols) for a in range(m)); C = sorted(map(len, cols))
    s, q, ro, co = V.canonical(m, n, cols)
    if m <= 24: assert (s, q) in RP.case_list(m, n, e, R, C), ('case missing', m, n, cols)
    ro, co = V.improve(m, n, cols, s, q, ro, co)
    ass = [(i * n + j + 1) * (1 if ro[i] in cols[co[j]] else -1) for i in range(m) for j in range(n)]
    def sat(R, split=()):
        with tempfile.NamedTemporaryFile(suffix='.cnf') as f:
            RP.write(m, n, e, R, (s, q), f.name, split)
            with Solver('cadical153', bootstrap_with=CNF(from_file=f.name).clauses) as S: return S.solve(assumptions=ass)
    assert sat(R), ('CNF rejects a real graph', m, n, cols)
    if R[-1] > 4: ctl += 1; assert not sat(R[:-1] + [R[-1] - 1]), 'control accepted'
    free = RP.er.layout(s)[3]; split = ()
    while (ch := RP.children(R, (s, q), split)) is not None:      # follow the graph's own leaf rows down the split
        a = ro[len(s) + len(split)]; j = free; t = []
        for _, mult in RP.classes(q): t.append(sum(a in cols[co[i]] for i in range(j, j + mult))); j += mult
        assert split + (tuple(t),) in ch, ('sub-case missing', split, t, m, n, cols)
        other = rng.choice(ch); split += (tuple(t),); assert sat(R, split), ('sub-case CNF rejects a real graph', split, m, n, cols); depth += 1
        assert other == split or not sat(R, other), 'graph accepted by a wrong sub-case'
    k += 1; seen[m, n] = seen.get((m, n), 0) + 1
print('seed %s: %d graphs accepted, %d controls rejected, %d split nodes accepted; sizes %s' % (sys.argv[1], k, ctl, depth, sorted(seen)))
