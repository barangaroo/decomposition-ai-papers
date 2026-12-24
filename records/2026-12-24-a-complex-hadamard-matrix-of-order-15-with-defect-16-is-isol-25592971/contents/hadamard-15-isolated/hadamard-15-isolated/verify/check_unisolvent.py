"""Computational result 7: the 720 sample points are unisolvent for S6-invariant octic forms on V.

  [U1] Molien: dim (Sym^8 V)^{S6} = (1/720) sum_sigma [t^8] 1/det(I - t rho(sigma)) = 720, from exact characteristic
       polynomials.
  [U2] for 720 seeded random integer vectors v_j, the invariant octics h_j(x) = sum_sigma (v_j . rho(sigma) x)^8 give a
       720 x 720 integer matrix [h_j(p_s)] whose rank modulo the prime q = 2147483629 is 720; hence it is nonsingular
       over Q.
By Lemma 8 of the paper, an S6-invariant octic that vanishes at the 720 points is the zero polynomial.
Requires: numpy (integer arithmetic only), python-flint.
"""
from common import *   # noqa: F401,F403  (also refuses python -O)
import random, time
import numpy as np
import flint

t0 = time.time()
cert = load_certificate()
rho = json.load(open(os.path.join(OUT, "structure.json")))["rho"]


def molien_dim(rho, deg):
    total = Fr(0)
    for r in rho:
        cp = flint.fmpz_mat(r).charpoly()           # det(tI - rho) = sum a_k t^k
        a = [int(cp[k]) for k in range(17)]
        q = [a[16 - k] for k in range(17)]           # det(I - t rho) = sum q_k t^k
        assert q[0] == 1
        inv = [Fr(1)] + [Fr(0)]*deg
        for m in range(1, deg + 1):
            inv[m] = -sum(q[k]*inv[m - k] for k in range(1, min(m, 16) + 1))
        total += inv[deg]
    return total/len(rho)


d8 = molien_dim(rho, 8)
assert d8 == 720, d8
print(f"[U1] Molien: dim (Sym^8 V)^S6 = {d8}")


def eval_rank(points, seed, q):
    rng = random.Random(seed)
    V = np.array([[rng.randint(-3, 3) for _ in range(16)] for _ in range(720)], dtype=np.int64)
    R = np.array(rho, dtype=np.int64)
    P = np.array(points, dtype=np.int64)
    assert q < 2**31
    E = np.zeros((len(points), 720), dtype=np.int64)
    for s in range(len(points)):
        L = ((R @ P[s]) @ V.T) % q                  # entries in [0, q)
        L2 = (L*L) % q; L4 = (L2*L2) % q; L8 = (L4*L4) % q
        E[s] = L8.sum(axis=0) % q                    # 720 terms < 2^31: no overflow
    return flint.nmod_mat(E.tolist(), q).rank()


QPRIME = 2147483629
assert flint.fmpz(QPRIME).is_prime()
rk = eval_rank(cert["points"], 20261224, QPRIME)
assert rk == 720, rk
print(f"[U2] [h_j(p_s)] has rank {rk} modulo the prime {QPRIME}")
print(f"unisolvence check passed: evaluation at the 720 points is injective on invariant octics ({time.time()-t0:.1f}s)")
