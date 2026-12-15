#!/usr/bin/env python3
"""
Non-rigorous sanity check (floating point, finite elements) of the sign of alpha + beta/3
and of the size of c_1, by finite differences of the lambda_1 cluster of the deformed Bolza
metric  g_t = e^{2u_t} rho |dz + t mu dzbar|^2  (the hyperbolic metric in that conformal class).

It does not use the perturbation formulas (3.4)-(3.6) of the paper, the quasimodes, or the
certifier. It uses only: the D_8-equivariant holomorphic polynomials q_0 of the certificate
(as an approximate basis of Q_-), the (2,3,8) reflection group, and a P1 finite-element
discretisation of X_0 as 96 copies of the triangle T glued along edges.

Usage (from the unzipped archive; needs numpy and scipy):
    python3 verify/sanity_fem_sign_check.py [n ...]        # default n = 16 24 32, about 45 s

Floating point throughout. The assertions below only test that the finite-element numbers are
consistent with Theorems 4 and 5 (sign of the mean second derivative, size of the first-order slopes);
they are a sanity check, not part of the proof.
"""
import json
import sys
import time
from pathlib import Path

import numpy as np
import scipy.sparse as sps
import scipy.sparse.linalg as spla

S2 = np.sqrt(2.0)
RM = np.sqrt(S2 - 1.0)
OM = np.exp(1j * np.pi / 4)


def rho(z):
    return 4.0 / (1.0 - np.abs(z) ** 2) ** 2


# ---------------------------------------------------------------- Q_- polynomials
def make_q(cert):
    Q = cert["Q_minus"]
    n3, n1 = Q["n3_list"], Q["n1_list"]
    cf = [float(c) for c in Q["coeffs"]]
    c3, c1 = cf[: len(n3)], cf[len(n3):]

    def q(z):
        z = np.asarray(z, dtype=complex)
        q1 = sum(c * z ** m for c, m in zip(c1, n1))
        q2 = -1j * sum((c if (m // 4) % 2 == 0 else -c) * z ** m for c, m in zip(c1, n1))
        q3 = sum(c * z ** m for c, m in zip(c3, n3))
        return np.array([q1, q2, q3])
    return q


# ---------------------------------------------------------------- reflections
# r_i(z) = h_i(conj z) with h_i holomorphic; pullback of a Beltrami coefficient:
#   (r^* mu)(z) = conj(mu(r z)) * h'(conj z) / conj(h'(conj z))
def r_apply(i, z):
    zb = np.conj(z)
    if i == 0:
        return zb
    if i == 1:
        return OM * zb
    return (RM - zb) / (1 - RM * zb)


def r_ratio(i, z):
    if i == 0:
        return np.ones_like(z)
    if i == 1:
        return np.full_like(z, OM / np.conj(OM))
    zb = np.conj(z)
    hp = (RM * RM - 1) / (1 - RM * zb) ** 2
    return hp / np.conj(hp)


def fit_reps(mu):
    """Least-squares matrices M_i with r_i^* mu_b = sum_c M_i[b,c] mu_c, on points where the polynomial is accurate."""
    rng = np.random.default_rng(1)
    reps, res = [], []
    for i in range(3):
        if i < 2:   # points of T near 0 (r_1, r_2 fix 0)
            rr = 0.3 * np.sqrt(rng.random(400)); th = (np.pi / 8) * rng.random(400)
            z = rr * np.exp(1j * th)
        else:       # points close to the r_3 mirror, inside the half-lens L_+
            th = (np.pi / 8) * rng.random(400)
            ms = np.tan(th); q2 = 1 + ms * ms
            xm = (1 - np.sqrt(1 - RM * RM * q2)) / (RM * q2)
            z = xm * (1 + 1j * ms) * (0.93 + 0.07 * rng.random(400))
        A = mu(z).T                                        # (npts, 3)
        B = (np.conj(mu(r_apply(i, z))) * r_ratio(i, z)).T  # pulled-back basis
        M, *_ = np.linalg.lstsq(A, B, rcond=None)           # A @ M ~ B ; column b of B = sum_c A[:,c] M[c,b]
        Mi = M.T.real                                       # M_i[b, c]
        res.append(np.max(np.abs(A @ M - B)) / np.max(np.abs(B)))
        reps.append(Mi)
    return reps, res


# ---------------------------------------------------------------- group cosets
G_MATS = []
c_, s_ = 1 + S2, S2 * np.sqrt(1 + S2)
for k in range(4):
    g = np.array([[c_, OM ** k * s_], [OM ** (-k) * s_, c_]])
    G_MATS += [g, np.linalg.inv(g)]


def mob(A, z):
    return (A[0, 0] * z + A[0, 1]) / (A[1, 0] * z + A[1, 1])


def reduce_octagon(z):
    for _ in range(200):
        best, bz = abs(z), None
        for A in G_MATS:
            w = mob(A, z)
            if abs(w) < best - 1e-13:
                best, bz = abs(w), w
        if bz is None:
            return z
        z = bz
    raise RuntimeError("reduction did not terminate")


R_MATS = [np.array([[1, 0], [0, 1]], dtype=complex),
          np.array([[OM, 0], [0, 1]], dtype=complex),
          np.array([[-1, RM], [-RM, 1]], dtype=complex)]   # r_i(z) = R_i(conj z)


def cosets(M_list, w0):
    """BFS over Gamma-cosets of Delta*(2,3,8); returns neighbour table nb[c][i] and coefficient vectors."""
    p = 0.11 + 0.023j                      # generic interior point of T
    def key(z):
        z = reduce_octagon(z)
        return (round(z.real, 8), round(z.imag, 8))
    # element: (matrix A, conj flag): gamma(z) = A(z) or A(conj z)
    elems = [(np.eye(2, dtype=complex), False)]
    keys = {key(p): 0}
    W = [np.array(w0, dtype=float)]
    nb = [[None] * 3]
    maxdev = 0.0
    q = [0]
    while q:
        c = q.pop(0)
        A, fl = elems[c]
        for i in range(3):
            Ri = R_MATS[i]
            # gamma o r_i
            if fl:
                B, fl2 = A @ np.conj(Ri), False
            else:
                B, fl2 = A @ Ri, True
            z = mob(B, np.conj(p) if fl2 else p)
            k = key(z)
            wnew = M_list[i].T @ W[c]
            if k not in keys:
                keys[k] = len(elems)
                elems.append((B / np.sqrt(np.linalg.det(B)), fl2))
                W.append(wnew)
                nb.append([None] * 3)
                q.append(keys[k])
            else:
                maxdev = max(maxdev, np.max(np.abs(W[keys[k]] - wnew)))
            nb[c][i] = keys[k]
    return nb, W, maxdev


# ---------------------------------------------------------------- mesh of T
def mesh_T(n):
    idx, pts = {}, []
    for i in range(n + 1):
        for j in range(i + 1):
            if i == 0:
                z = 0j
            else:
                s = j / i
                ms = (S2 - 1) * s; q2 = 1 + ms * ms
                xm = (1 - np.sqrt(1 - RM * RM * q2)) / (RM * q2)
                z = (i / n) * xm * (1 + 1j * ms)
            idx[(i, j)] = len(pts); pts.append(z)
    tris = []
    for i in range(n):
        for j in range(i + 1):
            tris.append((idx[(i, j)], idx[(i + 1, j)], idx[(i + 1, j + 1)]))
        for j in range(i):
            tris.append((idx[(i, j)], idx[(i + 1, j + 1)], idx[(i, j + 1)]))
    edge = [set(), set(), set()]
    for (i, j), k in idx.items():
        if j == 0: edge[0].add(k)       # real axis: mirror of r_1
        if j == i: edge[1].add(k)       # arg z = pi/8: mirror of r_2
        if i == n: edge[2].add(k)       # circular arc: mirror of r_3
    return np.array(pts), np.array(tris), edge


def global_dofs(npt, edge, nb, ncop):
    parent = list(range(ncop * npt))
    def find(a):
        while parent[a] != a:
            parent[a] = parent[parent[a]]; a = parent[a]
        return a
    for c in range(ncop):
        for i in range(3):
            d = nb[c][i]
            for k in edge[i]:
                ra, rb = find(c * npt + k), find(d * npt + k)
                if ra != rb: parent[ra] = rb
    roots = {}
    gid = np.empty(ncop * npt, dtype=np.int64)
    for a in range(ncop * npt):
        r = find(a)
        if r not in roots: roots[r] = len(roots)
        gid[a] = roots[r]
    return gid.reshape(ncop, npt), len(roots)


# ---------------------------------------------------------------- FEM
# 6-point degree-4 rule on the reference triangle (Strang-Fix / Dunavant)
QA = np.array([0.445948490915965, 0.091576213509771])
QW = np.array([0.223381589678011, 0.109951743655322])
QB = []
for a, w in zip(QA, QW):
    for bc in ((a, a, 1 - 2 * a), (a, 1 - 2 * a, a), (1 - 2 * a, a, a)):
        QB.append((bc, w))


class FEM:
    def __init__(self, cert, n, direction):
        q = make_q(cert)
        mu_poly = lambda z: np.conj(q(z)) / rho(z)
        self.basis = mu_poly
        reps_m, res = fit_reps(mu_poly)
        self.reps_m, self.fit_res = reps_m, res
        Mr = [np.round(2 * M) / 2 for M in reps_m]   # entries are 0, +-1 (checked below)
        self.rep_round_err = max(np.max(np.abs(a - b)) for a, b in zip(Mr, reps_m))
        if direction == "plus":     # mu^+ = -i mu^-: transforms with -M_i
            Mr = [-M for M in Mr]
        nb, W, dev = cosets(Mr, [1.0, 0.0, 0.0])
        self.ncop, self.cons_dev = len(W), dev
        pts, tris, edge = mesh_T(n)
        self.gid, self.ndof = global_dofs(len(pts), edge, nb, self.ncop)
        # per-triangle geometry
        P = pts[tris]                                  # (ntri, 3)
        x, y = P.real, P.imag
        det = (x[:, 1] - x[:, 0]) * (y[:, 2] - y[:, 0]) - (x[:, 2] - x[:, 0]) * (y[:, 1] - y[:, 0])
        area = 0.5 * np.abs(det)
        # gradients of barycentric functions
        gx = np.stack([y[:, 1] - y[:, 2], y[:, 2] - y[:, 0], y[:, 0] - y[:, 1]], 1) / det[:, None]
        gy = np.stack([x[:, 2] - x[:, 1], x[:, 0] - x[:, 2], x[:, 1] - x[:, 0]], 1) / det[:, None]
        self.tris, self.area, self.gx, self.gy = tris, area, gx, gy
        bcs = np.array([b for b, _ in QB]); ws = np.array([w for _, w in QB])
        self.bcs, self.ws = bcs, ws
        zq = bcs @ P.T                                 # (nq, ntri)
        self.rhoq = rho(zq)
        mub = mu_poly(zq.ravel()).reshape(3, *zq.shape)  # (3, nq, ntri)
        sign = -1j if direction == "plus" else 1.0
        self.muq = [sign * np.tensordot(W[c], mub, axes=(0, 0)) for c in range(self.ncop)]
        # normalise: int_X |mu|^2 dA = 1
        nrm = sum(np.sum(ws[:, None] * np.abs(m) ** 2 * self.rhoq * area[None, :]) for m in self.muq)
        self.muq = [m / np.sqrt(nrm) for m in self.muq]
        self.area_total = self.ncop * np.sum(ws[:, None] * self.rhoq * area[None, :])
        # sparsity pattern
        I = np.repeat(np.arange(3), 3); J = np.tile(np.arange(3), 3)
        rows = np.concatenate([self.gid[c][tris][:, I] for c in range(self.ncop)])
        cols = np.concatenate([self.gid[c][tris][:, J] for c in range(self.ncop)])
        self.rows, self.cols, self.I, self.J = rows.ravel(), cols.ravel(), I, J

    def assemble(self, t, u=None, want="KM"):
        """K_t (Dirichlet form of g_t, conformally invariant) and weighted mass matrices."""
        tris, gx, gy, area, ws, bcs = self.tris, self.gx, self.gy, self.area, self.ws, self.bcs
        Kd, Md, Fd, Bd = [], [], [], []
        for c in range(self.ncop):
            mu = self.muq[c]
            s = t * t * np.abs(mu) ** 2
            a11 = (1 + s - 2 * t * mu.real) / (1 - s)
            a22 = (1 + s + 2 * t * mu.real) / (1 - s)
            a12 = (-2 * t * mu.imag) / (1 - s)
            A11 = np.sum(ws[:, None] * a11, 0) * area   # elementwise P1 gradients are constant
            A22 = np.sum(ws[:, None] * a22, 0) * area
            A12 = np.sum(ws[:, None] * a12, 0) * area
            Ke = (A11[:, None, None] * gx[:, :, None] * gx[:, None, :]
                  + A22[:, None, None] * gy[:, :, None] * gy[:, None, :]
                  + A12[:, None, None] * (gx[:, :, None] * gy[:, None, :] + gy[:, :, None] * gx[:, None, :]))
            wgt = self.rhoq * (1 - s)                       # dA of rho|dz + t mu dzbar|^2
            if u is not None:
                ul = u[self.gid[c][tris]]                   # (ntri, 3)
                uq = bcs @ ul.T                             # (nq, ntri)
                e2u = np.exp(2 * uq)
            else:
                e2u = np.ones_like(wgt)
            Me = np.einsum("q,qe,qi,qj->eij", ws, wgt * e2u, bcs, bcs) * area[:, None, None]
            Kd.append(Ke.reshape(-1, 9)); Md.append(Me.reshape(-1, 9))
            if "F" in want:
                # residual pieces for Newton: int e^{2u} phi_i wgt  and  int phi_i rho
                Fd.append(np.einsum("q,qe,qi->ei", ws, wgt * e2u, bcs) * area[:, None])
                Bd.append(np.einsum("q,qe,qi->ei", ws, self.rhoq, bcs) * area[:, None])
        sh = (self.ndof, self.ndof)
        K = sps.csr_matrix((np.concatenate(Kd).ravel(), (self.rows, self.cols)), shape=sh)
        M = sps.csr_matrix((np.concatenate(Md).ravel(), (self.rows, self.cols)), shape=sh)
        if "F" not in want:
            return K, M
        rowv = np.concatenate([self.gid[c][tris] for c in range(self.ncop)]).ravel()
        F = np.bincount(rowv, np.concatenate(Fd).ravel(), self.ndof)
        B = np.bincount(rowv, np.concatenate(Bd).ravel(), self.ndof)
        return K, M, F, B

    def solve_u(self, t, tol=1e-13):
        """Newton for  E_t(u, phi) + int e^{2u} phi dA_t~ = int phi rho  (curvature -1)."""
        u = np.zeros(self.ndof)
        for it in range(30):
            K, M, F, B = self.assemble(t, u, want="KMF")
            R = K @ u + F - B
            if np.max(np.abs(R)) < tol:
                return u, it
            Jm = (K + 2 * M).tocsc()
            u -= spla.spsolve(Jm, R)
        raise RuntimeError("Newton did not converge")

    def cluster(self, t, k=8):
        u, _ = self.solve_u(t) if t != 0 else (None, 0)
        K, M = self.assemble(t, u)
        vals = spla.eigsh(K, k=k, M=M, sigma=3.0, which="LM", return_eigenvectors=False)
        vals = np.sort(vals)
        cl = vals[(vals > 3.0) & (vals < 4.6)]
        return cl


def main():
    cert = json.load(open(Path(__file__).resolve().parent.parent / "data" / "bolza_certificates.json"))
    ns = [int(a) for a in sys.argv[1:]] or [16, 24, 32]
    print("Non-rigorous floating-point sanity check (P1 finite elements); NOT part of the proof.")
    for n in ns:
        t0 = time.time()
        F = FEM(cert, n, "minus")
        print(f"\n[n={n}] cosets={F.ncop}, dofs={F.ndof}, area={F.area_total:.6f} (4*pi={4*np.pi:.6f})")
        print(f"  rep fit residuals {['%.1e' % r for r in F.fit_res]}, rounding error {F.rep_round_err:.1e}, "
              f"coset consistency {F.cons_dev:.1e}")
        print("  fitted Q_- reflection matrices (rounded):", [np.round(M).astype(int).tolist() for M in F.reps_m])
        c0 = F.cluster(0.0)
        print(f"  t=0: cluster {np.round(c0, 7)}")
        lam0 = np.mean(c0)
        est = {}
        for t in (0.04, 0.08):
            cp, cm = F.cluster(t), F.cluster(-t)
            assert len(cp) == 3 and len(cm) == 3
            est[t] = (np.mean(cp) + np.mean(cm) - 2 * lam0) / (2 * t * t)
            print(f"  Q_- t=+-{t}: mean(+t)-mean(0)={np.mean(cp)-lam0:+.3e}, mean(-t)-mean(0)={np.mean(cm)-lam0:+.3e}, "
                  f"(alpha+beta/3)_FD={est[t]:+.5f}")
        rich = (4 * est[0.04] - est[0.08]) / 3
        print(f"  Richardson (alpha+beta/3) ~ {rich:+.5f}")
        assert F.ncop == 96 and F.cons_dev < 1e-12 and F.rep_round_err < 1e-6
        assert len(c0) == 3 and max(c0) - min(c0) < 1e-8
        assert est[0.04] < 0 and est[0.08] < 0
        Fp = FEM(cert, n, "plus")
        t = 0.01
        cp, cm = Fp.cluster(t), Fp.cluster(-t)
        slopes = (cp - cm[::-1]) / (2 * t)   # +t and -t clusters are mirror images to first order
        print(f"  Q_+ direction mu_1^+, t=+-{t}: cluster slopes {np.round(slopes, 4)} (first-order prediction c_1*(-1, 0, 1))")
        assert abs(slopes[1]) < 0.05 and 1.95 < slopes[2] < 2.05 and -2.05 < slopes[0] < -1.95
        print(f"  time {time.time()-t0:.1f}s")
    print("\nSANITY CHECK DONE (floating point, not part of the proof): mean second derivative of the lambda_1 cluster")
    print("along Q_- is negative at every mesh; first-order slopes along Q_+ are close to -c_1, 0, +c_1.")


if __name__ == "__main__":
    main()
