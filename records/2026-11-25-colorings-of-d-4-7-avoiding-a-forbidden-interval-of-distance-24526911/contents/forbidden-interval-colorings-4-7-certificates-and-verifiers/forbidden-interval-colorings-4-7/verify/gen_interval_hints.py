"""Search helper (numpy/scipy): for each critical vector s, find a near-optimal separating
vector u = s - x*, x* = nearest point of 2V to s (NNLS on the convex hull of 2W),
rationalized. Only the exact check in indep_interval_verify.py matters."""
import json, sys
from fractions import Fraction as Fr
import numpy as np
from scipy.optimize import nnls

data = json.load(open(sys.argv[1]))
G = np.array(data['G'], float); B = np.linalg.cholesky(G).T          # G = B^T B
W = np.array([[float(Fr(x)) for x in w] for w in data['W']])
P = (B @ (2 * W).T)                                                    # columns: points of 2V (Euclidean)
M = 1e7
A = np.vstack([P, M * np.ones((1, P.shape[1]))])
Binv = np.linalg.inv(B)
out = []
for s in data['crit']:
    se = B @ np.array(s, float)
    lam, _ = nnls(A, np.append(se, M), maxiter=50 * A.shape[1])
    x = P @ lam
    def score(ue): return (ue @ se - np.max(ue @ P)) / np.linalg.norm(ue)   # certified distance lower bound
    ue = max([se - x, se], key=score)                                      # NNLS direction or u = s
    u = Binv @ ue
    u = u / np.max(np.abs(u))
    uq = [str(Fr(float(v)).limit_denominator(10 ** 12)) for v in u]
    out.append([s, uq])
json.dump({'u': out}, open(sys.argv[2], 'w'))
print(f"{len(out)} separating vectors written")
