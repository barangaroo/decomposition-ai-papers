"""Clean-room physical 3-hop vertex threshold T(q) for the reciprocal graph Cay(F_q^2, {(u,1/u)}),
any prime power q (gate referee; independent of lab code).
Cut(0,z) = |common nbrs| + max bipartite matching between N(0)\C and N(z)\C with edges = steps.
Targets reduced by the automorphisms (x,y)->(lx,y/l) and (x,y)->(y,x): classes (1,t), t in F_q, and (0,1).
"""
import sys, json, math, time
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_bipartite_matching


def is_prime(n):
    return n > 1 and all(n % d for d in range(2, int(n ** .5) + 1))


def prime_power(q):
    for p in range(2, q + 1):
        if q % p == 0:
            k, r = 0, q
            while r % p == 0:
                r //= p; k += 1
            return (p, k) if r == 1 else None


class GF:
    def __init__(self, p, k):
        self.p, self.k, self.q = p, k, p ** k
        q = self.q
        dig = np.array([[(a // p ** i) % p for i in range(k)] for a in range(q)], dtype=np.int64)
        self.dig = dig
        w = p ** np.arange(k)
        self.add = ((dig[:, None, :] + dig[None, :, :]) % p) @ w
        self.neg = ((-dig) % p) @ w
        # find a primitive polynomial: monic degree k, test that x generates F_q^*
        for c in range(p ** k):
            low = [(c // p ** i) % p for i in range(k)]   # x^k = -(low . x^i)
            if k > 1 and low[0] == 0:
                continue
            exp = self._exp_table(low)
            if exp is not None:
                break
        self.exp = exp
        log = np.full(q, -1, np.int64); log[exp[:q - 1]] = np.arange(q - 1)
        assert (log[1:] >= 0).all()
        self.log = log
        a = np.arange(q)
        L = log[np.maximum(a, 1)]
        self.mul = np.where((a[:, None] == 0) | (a[None, :] == 0), 0,
                            exp[(L[:, None] + L[None, :]) % (q - 1)])
        self.inv = np.where(a == 0, 0, exp[(-L) % (q - 1)])
        # sanity: distributivity spot check
        rng = np.random.default_rng(1)
        x, y, z = rng.integers(0, q, (3, 2000))
        assert (self.mul[x, self.add[y, z]] == self.add[self.mul[x, y], self.mul[x, z]]).all()

    def _exp_table(self, low):
        p, k, q = self.p, self.k, self.q
        if k == 1:
            for g in range(2 if p > 2 else 1, p):
                e = [1]
                for _ in range(p - 2):
                    e.append(e[-1] * g % p)
                if len(set(e)) == p - 1:
                    return np.array(e + e, dtype=np.int64)
            return None
        cur = [1] + [0] * (k - 1)
        out = []
        for _ in range(q - 1):
            out.append(sum(cur[i] * p ** i for i in range(k)))
            top = cur[-1]
            cur = [0] + cur[:-1]
            cur = [(cur[i] - top * low[i]) % p for i in range(k)]
        if len(set(out)) != q - 1:
            return None
        return np.array(out + out, dtype=np.int64)


def threshold(q):
    p, k = prime_power(q)
    F = GF(p, k)
    U = np.arange(1, q)
    steps = np.stack([U, F.inv[U]], 1)            # (u, 1/u)
    stepset = set(map(tuple, steps.tolist()))
    is_step = np.zeros((q, q), bool); is_step[steps[:, 0], steps[:, 1]] = True
    best, cuts = None, {}
    targets = [(1, t) for t in range(q)] + [(0, 1)]
    for z in targets:
        if is_step[z]:
            continue
        Nz = np.stack([F.add[z[0], steps[:, 0]], F.add[z[1], steps[:, 1]]], 1)
        code0 = steps[:, 0] * q + steps[:, 1]; codez = Nz[:, 0] * q + Nz[:, 1]
        common = np.intersect1d(code0, codez)
        Lc = np.setdiff1d(code0, common); Rc = np.setdiff1d(codez, common)
        Lx, Ly = Lc // q, Lc % q; Rx, Ry = Rc // q, Rc % q
        dx = F.add[Rx[None, :], F.neg[Lx][:, None]]
        dy = F.add[Ry[None, :], F.neg[Ly][:, None]]
        A = is_step[dx, dy]
        msize = int((maximum_bipartite_matching(csr_matrix(A.astype(np.int8)), perm_type='column') >= 0).sum()) if A.any() else 0
        c = len(common) + msize
        cuts[z] = c
    T = min(cuts.values())
    return T, sum(1 for v in cuts.values() if v == T)


if __name__ == '__main__':
    lo, hi = int(sys.argv[1]), int(sys.argv[2])
    extra = [int(a) for a in sys.argv[3:]]
    qs = [q for q in range(lo, hi + 1) if prime_power(q)] + extra
    for q in qs:
        t0 = time.time()
        T, nmin = threshold(q)
        dev = T - (q / 2 - math.sqrt(q))
        print(json.dumps(dict(q=q, T=T, n_min_classes=nmin, dev=round(dev, 4),
                              in_bound=(-3.5 <= dev < 5.5) if q >= 13 else None,
                              secs=round(time.time() - t0, 1))))
        sys.stdout.flush()
