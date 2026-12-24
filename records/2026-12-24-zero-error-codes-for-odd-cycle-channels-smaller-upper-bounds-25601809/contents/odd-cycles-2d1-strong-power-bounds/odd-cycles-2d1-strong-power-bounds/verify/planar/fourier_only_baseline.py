"""Illustrative floating-point computation (not part of any proof): the linear programme with
the Fourier inequalities only (no line or planar slices). Its optimum equals theta(C_9)^n to
printing accuracy, which shows that the slice constraints carry the improvement. Needs SciPy."""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")
import sys, math
from itertools import combinations_with_replacement
from math import factorial, prod
import numpy as np
from scipy.optimize import linprog
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from cyclic_phase import phase_distributions
def orbit(p): return factorial(len(p))*2**sum(v!=0 for v in p)//prod(factorial(p.count(i)) for i in set(p))
for n in (4,5,6):
    P=[p for p in combinations_with_replacement(range(5),n) if p[-1]>=2]
    Q=list(combinations_with_replacement(range(5),n))
    cos=[math.cos(2*math.pi*k/9) for k in range(9)]
    A=[]
    for q in Q:
        dist=phase_distributions(q)
        A.append([-sum(c*x for c,x in zip(cos,dist[p])) for p in P])  # -(F f) <= 1
    res=linprog(-np.array([orbit(p) for p in P],float),A_ub=np.array(A),b_ub=np.ones(len(Q)),bounds=(0,None),method='highs')
    assert res.success
    print('n=%d Fourier-only LP optimum %.6f, theta(C_9)^n %.6f (floating point, illustrative)' % (n, 1-res.fun, (9*math.cos(math.pi/9)/(1+math.cos(math.pi/9)))**n))
