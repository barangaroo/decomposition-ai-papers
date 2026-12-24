"""check.py : separate check of every pbd_V_S.txt here (blocks as 0.5.9.12). Uses the incidence matrix: N N^T must be 1 off the diagonal."""
import glob, os, re
import numpy as np
bad = 0
for f in sorted(glob.glob(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'pbd_*_*.txt'))):
    v, s = map(int, re.findall(r'\d+', os.path.basename(f))); B = [list(map(int, b.split('.'))) for b in open(f).read().split()]
    N = np.zeros((v, len(B)), int)
    for j, b in enumerate(B): N[b, j] = 1
    k = N.sum(0); A = N @ N.T; np.fill_diagonal(A, 1)
    ok = (A == 1).all() and (k == 4).sum() == s and (k == 3).sum() == len(B) - s and all(len(set(b)) == len(b) for b in B)
    bad += not ok; print(v, s, 'triples', int((k == 3).sum()), 'PASS' if ok else 'FAIL')
print('ALL PASS' if not bad else 'FAILURES %d' % bad)
