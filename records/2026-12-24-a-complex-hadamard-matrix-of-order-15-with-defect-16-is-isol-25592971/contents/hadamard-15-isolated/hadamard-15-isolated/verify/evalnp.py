"""Second, independent evaluation of the certificate terms at a point (NumPy integer arithmetic, no C++).

For a point p in Z^16 it returns exact Python integers:
  n2 = p^T G0 p,  Id[r] = sum_sigma g0(y) (w_r . y)^6,  Gram[t] = sum_sigma F_i(y) F_j(y) for every stored triangle position t,
where y = rho(sigma) p runs over the 720 group images, g0(y) = y^T T3[0] y and F = U m4(y).
int64 is used only where a bound asserted at run time keeps every intermediate value below 2^62.
"""
from common import *   # noqa: F401,F403  (also refuses python -O)
import numpy as np

LIM = 2**62


class Evaluator:
    def __init__(self, cert, st, U):
        self.R = np.array(st["rho"], dtype=np.int64)
        self.T0 = np.array(st["T3"][0], dtype=np.int64)
        self.G0 = np.array(st["G0"], dtype=np.int64)
        self.W = np.array(cert["W"], dtype=np.int64)
        self.U = np.array(U, dtype=np.int64)
        idx = [(i, j, k, l) for i in range(16) for j in range(i, 16) for k in range(j, 16) for l in range(k, 16)]
        assert len(idx) == self.U.shape[1]
        self.mi = np.array(idx, dtype=np.int64).T
        self.sizes = cert["block_sizes"]
        self.tri = [(b, r, c) for b, m in enumerate(self.sizes) for c in range(m) for r in range(c + 1)]
        self.off = np.cumsum([0] + self.sizes[:-1]).tolist()
        self.umax = int(np.abs(self.U).max())

    def evaluate(self, p):
        p = np.array(p, dtype=np.int64)
        n2 = int(p @ self.G0 @ p)
        Y = self.R @ p                                    # (720, 16)
        ymax = int(np.abs(Y).max())
        g0 = np.einsum("si,ij,sj->s", Y, self.T0, Y)     # |g0| <= 256*102*ymax^2
        assert 256*int(np.abs(self.T0).max())*ymax**2 < LIM
        lin = Y @ self.W.T                                # (720, 692)
        lmax = int(np.abs(lin).max())
        assert lmax**6 * int(np.abs(g0).max()) < LIM
        prod = g0[:, None] * lin**6
        Id = [int(v) for v in prod.astype(object).sum(axis=0)]
        assert self.U.shape[1]*self.umax*ymax**4 < LIM
        M4 = Y[:, self.mi[0]]*Y[:, self.mi[1]]*Y[:, self.mi[2]]*Y[:, self.mi[3]]
        F = M4 @ self.U.T                                 # (720, 413)
        fmax = int(np.abs(F).max())
        assert 720*fmax*fmax < LIM
        gram = {}
        for b, m in enumerate(self.sizes):
            Fb = F[:, self.off[b]:self.off[b] + m]
            gram[b] = Fb.T @ Fb
        G = [int(gram[b][r, c]) for (b, r, c) in self.tri]
        return n2, Id, G
