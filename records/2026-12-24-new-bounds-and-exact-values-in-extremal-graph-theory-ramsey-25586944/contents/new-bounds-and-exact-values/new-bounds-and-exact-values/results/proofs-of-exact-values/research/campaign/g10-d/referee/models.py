"""End-to-end soundness test on small cells: ALL graphs with E = ex edges (own generator, no SAT, none of the README lemmas)
versus ALL models of ALL cube CNFs (enum + treeenc) for the same E.  Every graph must appear in some cube.
usage: models.py ENUM_BINARY TMPDIR m,n,E ..."""
import itertools, os, subprocess, sys, time
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
import networkx as nx
from functools import lru_cache
from networkx.algorithms.isomorphism import GraphMatcher, categorical_node_match
from pysat.solvers import Solver
import bounds, treeenc as te
from cell import parse, params, getU, HERE

def graph(rows, n):
    G = nx.Graph(); G.add_nodes_from((('r', i) for i in range(len(rows))), s=0); G.add_nodes_from((('c', j) for j in range(n)), s=1)
    G.add_edges_from((('r', i), ('c', j)) for i, r in enumerate(rows) for j in r); return G
NM = categorical_node_match('s', 0)
class Classes:
    def __init__(s, n): s.n = n; s.d = {}; s.seen = set()
    def add(s, rows):
        k = tuple(sorted(tuple(sorted(r)) for r in rows))
        if k in s.seen: return
        s.seen.add(k); G = graph(k, s.n); h = nx.weisfeiler_lehman_graph_hash(G, node_attr='s', iterations=4)
        L = s.d.setdefault(h, [])
        if not any(GraphMatcher(G, H, NM).is_isomorphic() for _, H in L): L.append((k, G))
    def reps(s): return [k for L in s.d.values() for k, _ in L]
    def __len__(s): return sum(map(len, s.d.values()))
    def has(s, k, G, h): return any(GraphMatcher(G, H, NM).is_isomorphic() for _, H in s.d.get(h, []))
    def minus(s, o): return [k for h, L in s.d.items() for k, G in L if not o.has(k, G, h)]

@lru_cache(None)
def gen(m, n, e):
    """all girth>=10 graphs, m rows, n columns, e edges: delete a minimum-degree row (degree <= e/m)"""
    C = Classes(n)
    if min(m, n) <= 4 and e > max(0, m+n-1) or e < 0: return []
    if m == 1:
        if e <= n: C.add([range(e)])
        return C.reps()
    for d in range(0, e//m + 1):
        for R in gen(m-1, n, e-d):
            if min(map(len, R)) < d: continue
            far = {}
            for j in range(n):                      # columns within distance 6 of j
                S = {j}
                for _ in range(3): S |= {c for r in R if S & set(r) for c in r}
                far[j] = S
            for N in itertools.combinations(range(n), d):
                if all(b not in far[a] for a, b in itertools.combinations(N, 2)): C.add(list(R) + [N])
    return C.reps()

enum, tmp = sys.argv[1:3]; T = bounds.table([HERE+'/small_certified.csv', HERE+'/certified.csv']); U = getU(T); bounds.write(T, tmp+'/Um.txt')
for arg in sys.argv[3:]:
    m, n, E = map(int, arg.split(',')); t0 = time.time()
    A = Classes(n)
    for k in gen(m, n, E): A.add(k)
    rm, cm, s = params(m, n, E, U)
    P = subprocess.run([enum, str(m), str(n), str(E), str(cm), str(rm), '1', '13', tmp+'/Um.txt', 'p'], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
    if P.returncode: print(m, n, E, 'graphs', len(A), 'enum rc', P.returncode, P.stderr.strip()[-80:], flush=True); continue
    L = P.stdout.splitlines()
    for opts in ('', 'nolow', 'att,d4'):
        B = Classes(n); cnt = 0; illegal = 0
        for line in L:
            es, degs, leaf = parse(line); r = te.encode(m, n, E, U, len(es), es, degs, rm, cm, s, tuple(opts.split(',')), leaf)
            if r is None: print('encode None', line); continue
            e, x = r; fr = [x[a][j] for a in range(m) for j in range(n) if abs(x[a][j]) != te.T]
            with Solver('cd15' if False else 'g4', bootstrap_with=e.cl) as S:
                while S.solve():
                    M = set(l for l in S.get_model() if l > 0); cnt += 1
                    rows = [tuple(j for j in range(n) if x[a][j] == te.T or x[a][j] in M) for a in range(m)]
                    if sum(map(len, rows)) != E or nx.girth(graph(rows, n)) < 10: illegal += 1
                    B.add(rows)
                    if not fr: break
                    S.add_clause([-v if v in M else v for v in fr])
        lost = A.minus(B); ex = B.minus(A)
        print(m, n, E, 'mins', rm, cm, 'opts', repr(opts), 'cubes', len(L), 'models', cnt, 'graphs', len(A), 'classes in CNFs', len(B), 'LOST', len(lost), 'extra', len(ex), 'illegal', illegal, '%.0fs' % (time.time()-t0), 'OK' if not lost and not ex and not illegal else 'FAIL', flush=True)
        if lost: print('  lost example', lost[0])
