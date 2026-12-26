"""Separate check of graph_M_N_E.txt (lines: row column): sizes, edge count, no C4 and no C6 (standard library only)."""
import glob, os, re, itertools
for f in sorted(glob.glob(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'graph_*.txt'))):
    m, n, e = map(int, re.findall(r'\d+', os.path.basename(f))); E = {tuple(map(int, l.split())) for l in open(f)}
    R = [{c for r, c in E if r == i} for i in range(m)]
    c4 = any(len(a & b) > 1 for a, b in itertools.combinations(R, 2))
    c6 = any(a & b and b & c and a & c and not a & b & c for a, b, c in itertools.combinations(R, 3))
    ok = len(E) == e and all(0 <= r < m and 0 <= c < n for r, c in E) and not c4 and not c6
    print(m, n, e, 'PASS' if ok else 'FAIL')
