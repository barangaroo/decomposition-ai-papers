"""Clean-room check of the crosstab (six-question marginal) minima 7 / 9 / 12.

Model (as stated in research-room statistics/README.md and crosslab/README.md):
population = nonnegative table on a [12,6,6]_5 code C; reports = full marginals on 6-subsets;
a list identifies every table on C among all tables on F5^12 iff
  (a) dual words supported inside some report span C-perp, and
  (b) the frequency spaces V_S = colspan(G_S) cover F5^6.
Surviving t known erasures = every sub-list after deleting t reports passes (a),(b).
"""
import json, itertools, sys, time
import numpy as np
from f5 import *

LAB_STAT = DATA/'menus.json'
PTS = np.array([v for v in itertools.product(range(5), repeat=6)
                if any(v) and v[[i for i in range(6) if v[i]][0]] == 1], dtype=np.int64)  # 3906 projective points
assert len(PTS) == 3906

def report_data(G, S):
    """For a 6-subset S (0-based): ('info',None,None) or ('check', dualword(12), normal(6))."""
    GS = G[:, S]
    r = rank(GS)
    if r == 6: return ('info', None, None)
    assert r == 5, (S, r)
    hS = nullspace(GS)          # G_S h = 0  -> dual word supported on S
    nS = nullspace(GS.T)        # n G_S = 0  -> normal of V_S
    assert hS.shape[0] == 1 and nS.shape[0] == 1
    h = np.zeros(12, dtype=np.int64); h[S] = hS[0]
    return ('check', h, nS[0])

def identifies(G, data):
    checks = [d for d in data if d[0] == 'check']
    if rank(np.array([d[1] for d in checks]).reshape(-1, 12)) != 6 if checks else True:
        return False
    if any(d[0] == 'info' for d in data): return True
    N = np.array([d[2] for d in checks])
    covered = ((PTS @ N.T) % 5 == 0).any(1)
    return bool(covered.all())

def survives(G, menu, t):
    data = [report_data(G, [x - 1 for x in S]) for S in menu]
    for k in range(t + 1):
        for drop in itertools.combinations(range(len(menu)), k):
            if not identifies(G, [d for i, d in enumerate(data) if i not in drop]):
                return False
    return True

def main():
    t0 = time.time()
    menus = json.loads(LAB_STAT.read_text())
    codes = load_codes()
    n1 = n2 = 0; nested = 0
    for name, G, _ in codes:
        m1, m2 = menus[name]['one_loss'], menus[name]['two_losses']
        assert len(m1) == 9 and len(m2) == 12 and len({tuple(s) for s in m2}) == 12
        assert survives(G, m1, 1), name; n1 += 9
        assert survives(G, m2, 2), name; n2 += 66
        # deleting 2 from the 9-menu: is some 7-subset an intact identifying list? (nesting claim)
        data1 = [report_data(G, [x - 1 for x in S]) for S in m1]
        if any(identifies(G, [data1[i] for i in keep]) for keep in itertools.combinations(range(9), 7)) \
           and set(map(tuple, m1)) <= set(map(tuple, m2)):
            nested += 1
    print(f'menus: one-loss 9-report menus survive every single erasure on all 31 codes ({n1} single-deletion lists); '
          f'two-loss 12-report menus survive every pair erasure ({n2} pair-deletion lists); nested 7<9<12 on {nested}/31')

    # lower-bound ingredients
    H3124 = 5**5 - 1; NZ = 5**6 - 1
    assert 8 * H3124 < 2 * NZ and 10 * H3124 < 2 * NZ and 11 * H3124 < 3 * NZ
    print('counting inequalities: 8*3124<2*15624, 10*3124<2*15624 (31240<31248), 11*3124<3*15624: ok')
    total9 = 0; total_fail = 0; dist_hist = {}
    rows = []
    for name, G, _ in codes:
        W = codewords(G); wt = (W != 0).sum(1)
        # normals = projective messages whose codeword has weight 6 ; S = complement of support
        normals = {}
        for i in np.nonzero(wt == 6)[0]:
            key = proj_normalize(MSG[i])
            if key not in normals:
                supp = np.nonzero(W[i])[0]
                S = sorted(set(range(12)) - set(supp.tolist()))
                normals[key] = S
        keys = list(normals); N = np.array(keys)
        nset = set(keys)
        # (1) no full projective line inside the normal set
        lines_full = 0
        for a, b in itertools.combinations(range(len(keys)), 2):
            pts = {proj_normalize((N[a] * s + N[b] * t) % 5) for s in range(5) for t in range(5) if s or t}
            if pts <= nset: lines_full += 1
        assert lines_full == 0, name
        # (2) every 6-subset S whose complement supports a weight-6 word is a 'check' report with that normal
        for key, S in normals.items():
            d = report_data(G, S)
            assert d[0] == 'check' and proj_normalize(d[2]) == key
        # (3) planes spanned by normal triples, with >= 9 normals (vectorised: plane key = sorted ids of its 31 points)
        PID = {tuple(p): i for i, p in enumerate(PTS)}
        pid_arr = np.full(5**6, -1, dtype=np.int64)
        for p, i in PID.items():
            for s_ in range(1, 5):
                v = (np.array(p) * s_) % 5
                pid_arr[int((v * 5 ** np.arange(6)).sum())] = i
        nid = np.array([PID[k] for k in keys])
        isnormal = np.zeros(3906, bool); isnormal[nid] = True
        CO = np.array([c for c in itertools.product(range(5), repeat=3) if any(c)], dtype=np.int64)  # 124
        planes = {}
        for a, b in itertools.combinations(range(len(keys)), 2):
            cs = np.arange(b + 1, len(keys))
            if len(cs) == 0: continue
            trip = np.stack([np.broadcast_to(N[a], (len(cs), 6)), np.broadcast_to(N[b], (len(cs), 6)), N[cs]], 1)  # (m,3,6)
            V = np.einsum('kj,mjl->mkl', CO, trip) % 5                                                        # (m,124,6)
            ids = pid_arr[(V * 5 ** np.arange(6)).sum(2)]
            zero = ((V != 0).sum(2) == 0)
            for row, z in zip(ids, zero):
                if z.any(): continue                         # c in span(a,b): degenerate
                key = tuple(np.unique(row))
                if len(key) != 31 or key in planes: continue
                planes[key] = None
        id2key = {int(nid[i]): keys[i] for i in range(len(keys))}
        for key in planes:
            ins = [id2key[i] for i in key if isnormal[i]]
            planes[key] = (np.array([PTS[i] for i in key]), sorted(ins))
        big = [(R, inside) for R, inside in planes.values() if len(inside) >= 9]
        cov9 = 0; fail = 0
        for R, inside in big:
            # lines of the plane = intersections with hyperplanes f-perp; enumerate via f in PTS
            proj_pts = {tuple(p): i for i, p in enumerate(R)}
            assert len(proj_pts) == 31
            ptsarr = np.array(list(proj_pts))
            inc = (PTS @ ptsarr.T) % 5 == 0                       # (3906, 31)
            linesets = {frozenset(tuple(p) for p in ptsarr[row]) for row in inc if row.sum() == 6}
            assert len(linesets) == 31
            for nine in itertools.combinations(inside, 9):
                s9 = set(nine)
                if all(L & s9 for L in linesets):
                    cov9 += 1
                    hs = np.array([report_data(G, normals[k])[1] for k in nine])
                    assert rank(hs) == 6
                    # syndrome distance: min #deletions dropping rank below 6
                    d = 1 if any(rank(np.delete(hs, [i], 0)) < 6 for i in range(9)) else (
                        2 if any(rank(np.delete(hs, list(p), 0)) < 6 for p in itertools.combinations(range(9), 2)) else 3)
                    dist_hist[d] = dist_hist.get(d, 0) + 1
                    if d < 3: fail += 1
        rows.append((name, len(keys), len(big), cov9, fail))
        total9 += cov9; total_fail += fail
        print(name, 'normals', len(keys), 'planes>=9', len(big), 'covering nines', cov9, 'fail', fail, flush=True)
    print('TOTAL covering nines', total9, 'failing two-erasure dual test', total_fail, 'distance histogram', dist_hist)
    print('elapsed %.1fs' % (time.time() - t0))

if __name__ == '__main__':
    main()
