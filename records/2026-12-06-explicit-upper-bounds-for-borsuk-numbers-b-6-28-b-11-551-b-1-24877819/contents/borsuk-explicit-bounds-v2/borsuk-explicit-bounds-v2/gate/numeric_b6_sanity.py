#!/usr/bin/env python3
"""Gate numerical falsification (not a proof): search each of the 27 dimension-six
cones for the most negative normalized inner product and compare with -1569/20000."""
import json, sys
import numpy as np
from scipy.optimize import minimize
d = json.load(open(__import__('os').path.join(__import__('os').path.dirname(__import__('os').path.abspath(__file__)), '..', 'certificates', 'b6-sites27.json')))
V = np.array(d['sites'], dtype=float)
mu = 1569 / 20000
rng = np.random.default_rng(7)
worst_all = 1.0
for i, v in enumerate(V):
    A = v[None, :] - np.delete(V, i, axis=0)
    A /= np.linalg.norm(A, axis=1)[:, None]
    u = v / np.linalg.norm(v)
    best = 1.0
    for _ in range(300):
        X0 = np.concatenate([u + 0.8 * rng.standard_normal(5), u + 0.8 * rng.standard_normal(5)])
        cons = [{'type': 'ineq', 'fun': lambda X: A @ X[:5]}, {'type': 'ineq', 'fun': lambda X: A @ X[5:]},
                {'type': 'eq', 'fun': lambda X: X[:5] @ X[:5] - 1}, {'type': 'eq', 'fun': lambda X: X[5:] @ X[5:] - 1}]
        r = minimize(lambda X: X[:5] @ X[5:], X0, constraints=cons, method='SLSQP', options={'maxiter': 400, 'ftol': 1e-13})
        x, y = r.x[:5], r.x[5:]
        if min(A @ x) > -1e-10 and min(A @ y) > -1e-10:
            best = min(best, x @ y / np.linalg.norm(x) / np.linalg.norm(y))
    worst_all = min(worst_all, best)
    print(f"cone {i:2d}: worst found {best:+.6f}")
print(f"overall worst found {worst_all:+.6f}; required >= {-mu:+.6f}; {'consistent' if worst_all >= -mu else 'VIOLATION'}")
