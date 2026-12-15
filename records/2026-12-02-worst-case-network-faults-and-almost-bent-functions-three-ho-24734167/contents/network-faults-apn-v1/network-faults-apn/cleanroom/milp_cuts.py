"""Clean-room exact edge-cut and mixed (vertex+edge) cut for <=3-hop routes in APN Cayley graphs, via 0/1 ILP
(scipy HiGHS milp).  Every target z != 0 (adjacent and nonadjacent) is solved; global thresholds = minimum.
Paths enumerated physically from the adjacency rule (x ~ y iff x^y in D)."""
import sys, json
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
from gf2n import Field


def paths_to(z, D, Dset):
    P = []
    if z in Dset:
        P.append((0, z))
    for a in D:
        if (a ^ z) in Dset and a != z:
            P.append((0, a, z))
    for a in D:
        if a == z:
            continue
        for c in D:
            b = a ^ c
            if b in (0, z, a):
                continue
            if (b ^ z) in Dset:
                P.append((0, a, b, z))
    return P


def min_cut(P, z, mode):
    items = {}
    rows = []
    for p in P:
        its = []
        if mode in ('edge', 'mixed'):
            for u, w in zip(p, p[1:]):
                its.append(('e', min(u, w), max(u, w)))
        if mode in ('vertex', 'mixed'):
            for u in p[1:-1]:
                its.append(('v', u))
        if not its:
            return None   # unbreakable (direct edge in vertex mode)
        rows.append([items.setdefault(t, len(items)) for t in its])
    n = len(items)
    A = np.zeros((len(rows), n))
    for r, idx in enumerate(rows):
        A[r, idx] = 1
    res = milp(c=np.ones(n), constraints=LinearConstraint(A, lb=1, ub=np.inf),
               integrality=np.ones(n), bounds=Bounds(0, 1))
    assert res.status == 0
    return int(round(res.fun))


if __name__ == '__main__':
    n = int(sys.argv[1]); labels = sys.argv[2].split(','); modes = sys.argv[3].split(',')
    F = Field(n); q = F.q; x = np.arange(q)
    for lab in labels:
        fv = F.inv(x) if lab == 'inv' else F.power(x, int(lab))
        S = (x | (fv << n)).astype(np.int64); D = [int(s) for s in S[1:]]; Dset = set(D)
        Sset = set(int(s) for s in S)
        res = {m: {'nonadj': None, 'adj': None} for m in modes}
        for z in range(1, q * q):
            P = paths_to(z, D, Dset)
            for m in modes:
                c = min_cut(P, z, m)
                if c is None:
                    continue
                key = 'adj' if z in Dset else 'nonadj'
                res[m][key] = c if res[m][key] is None else min(res[m][key], c)
        print(json.dumps(dict(n=n, func=lab, q_over_2_minus_2=q // 2 - 2,
                              **{f'{m}_min_{k}': v for m in modes for k, v in res[m].items()})), flush=True)
