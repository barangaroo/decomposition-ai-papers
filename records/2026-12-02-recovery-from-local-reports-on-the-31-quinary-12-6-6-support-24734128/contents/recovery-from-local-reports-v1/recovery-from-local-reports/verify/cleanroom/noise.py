"""Clean-room check of the six-batch precision claim (engineering/README.md):
worst-group total OLS variance (sigma^2/1024) * max_groups tr((A^T A)^{-1}), A = 6x5 sign matrix (-1)^{<h,w>}.
Claimed: coordinate design (0,1,2,4,8,16) gives 15/4; optimum 13/4 (e.g. bit-mask design (0,9,20,26,13,15));
some full-rank designs give 19/4.
Row sign flips leave A^T A unchanged, so tr depends on H and on each group's label set W up to translation;
translating H flips column signs, so WLOG 0 in H."""
import itertools, time
from fractions import Fraction as F
import numpy as np
from design import groups, pair_dot, pair_trace, gf

def frac_trace_inv(A):
    M = [[F(int(sum(A[r][i] * A[r][j] for r in range(len(A))))) for j in range(5)] for i in range(5)]
    n = 5; I = [[F(int(i == j)) for j in range(n)] for i in range(n)]
    for c in range(n):
        p = next(r for r in range(c, n) if M[r][c] != 0)
        M[c], M[p] = M[p], M[c]; I[c], I[p] = I[p], I[c]
        iv = 1 / M[c][c]; M[c] = [x * iv for x in M[c]]; I[c] = [x * iv for x in I[c]]
        for r in range(n):
            if r != c and M[r][c] != 0:
                f = M[r][c]; M[r] = [x - f * y for x, y in zip(M[r], M[c])]; I[r] = [x - f * y for x, y in zip(I[r], I[c])]
    return sum(I[i][i] for i in range(n))

def run(poly, pname):
    q, mul, G = groups(5, poly)
    pair = pair_dot if pname == 'dot' else pair_trace(5, mul)
    P = np.array([[pair(h, w) for w in range(32)] for h in range(32)])
    Ws = [v for v in G.values() if len(v) == 5]
    canon = set()
    for W in Ws:
        canon.add(min(tuple(sorted(w ^ t for w in W)) for t in W))
    canon = [list(c) for c in canon]
    Wc = np.array(canon)                                  # (c,5)
    sets = [(0,) + c for c in itertools.combinations(range(1, 32), 5)]
    Hs = np.array(sets)                                   # (N,6)
    tr = np.full(len(sets), np.inf)
    for st in range(0, len(sets), 8000):
        A = 1 - 2 * P[Hs[st:st+8000]][:, :, Wc]               # (n,6,c,5)
        A = np.transpose(A, (0, 2, 1, 3)).astype(float)       # (n,c,6,5)
        Gm = np.einsum('ncri,ncrj->ncij', A, A)
        det = np.linalg.det(Gm)
        good = ~((np.abs(det) < 0.5).any(1))
        idx = np.nonzero(good)[0]
        inv = np.linalg.inv(Gm[good])
        tr[st + idx] = np.trace(inv, axis1=2, axis2=3).max(1)
    ok = np.isfinite(tr)
    vals = np.round(tr[ok] * 4) / 4
    dist = dict(zip(*np.unique(vals, return_counts=True)))
    def exact_worst(H):
        return max(frac_trace_inv([[(-1) ** int(P[h, w]) for w in W] for h in H]) for W in canon)
    std = exact_worst((0, 1, 2, 4, 8, 16))
    best = sets[int(np.argmin(tr))]
    claimed = exact_worst((0, 9, 20, 26, 13, 15))
    print(f'poly={poly:#b} pairing={pname}: {len(canon)} W-classes up to translation; spanning 6-sets with 0: {ok.sum()}; '
          f'worst-group trace distribution {{{", ".join(f"{k}:{v}" for k, v in dist.items())}}}; '
          f'standard (0,1,2,4,8,16) exact {std}; min exact {exact_worst(best)} at {best}; (0,9,20,26,13,15) exact {claimed}', flush=True)

t0 = time.time()
for poly in (0b100101, 0b101001, 0b101111, 0b110111, 0b111011, 0b111101):
    for pname in ('dot', 'trace'):
        run(poly, pname)
print('elapsed %.1fs' % (time.time() - t0))
