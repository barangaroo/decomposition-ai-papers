#!/usr/bin/env python3
"""
Exact-gradient Kempf-Ness capacity probe for Andre's Exterior-Power
Semistability Conjecture and (GI_{delta, c}):

For saturated F <= /\\^c Z^delta of rank s,
  cap(F) = inf_{g in SL_delta(R)} covol((/\\^c g) F).

By Kempf-Ness, F is GIT-semistable iff inf_g ||mu(g)||_F = 0, where
mu(g) in Sym^2_0(R^delta) is the exact traceless 1-body density matrix
(Riemannian gradient of ln covol at g).
"""
import itertools
import math
import time
import numpy as np
from scipy.linalg import expm
from scipy.optimize import minimize

rng = np.random.default_rng(12345)

def combs(delta, c):
    return list(itertools.combinations(range(delta), c))

def build_adj(delta, c, idx_list):
    idx_map = {tup: i for i, tup in enumerate(idx_list)}
    adj = []
    for i, tup in enumerate(idx_list):
        tset = set(tup)
        for pos_a, a in enumerate(tup):
            rest = [k for k in tup if k != a]
            for b in range(delta):
                if b in tset:
                    continue
                new_tup_list = sorted(rest + [b])
                new_tup = tuple(new_tup_list)
                j = idx_map[new_tup]
                if j <= i:
                    continue
                pos_b = new_tup_list.index(b)
                sgn = 1.0 if ((pos_a + pos_b) % 2 == 0) else -1.0
                adj.append((i, j, a, b, sgn, rest))
    if not adj:
        return None
    return (
        np.array([t[0] for t in adj], dtype=int),
        np.array([t[1] for t in adj], dtype=int),
        np.array([t[2] for t in adj], dtype=int),
        np.array([t[3] for t in adj], dtype=int),
        np.array([t[4] for t in adj], dtype=float),
        np.array([t[5] for t in adj], dtype=int),
    )

def sym0_from_vec(x, delta):
    H = np.zeros((delta, delta), dtype=float)
    pos = 0
    diag = np.zeros(delta, dtype=float)
    for i in range(delta - 1):
        diag[i] = x[pos]
        pos += 1
    diag[delta - 1] = -np.sum(diag[:delta - 1])
    np.fill_diagonal(H, diag)
    for i in range(delta):
        for j in range(i + 1, delta):
            H[i, j] = x[pos]
            H[j, i] = x[pos]
            pos += 1
    return H

def moment_map_at_frame(Q_frame, delta, c, idx_list, adj):
    """
    Given orthonormal columns Q_frame (m x s) in /\\^c R^delta,
    compute exact traceless Riemannian gradient mu = d/dX|_{0} ln covol((/\\^c e^X) Q_frame).
    Note: d/dX (ln det(Q^T C(e^{2X}) Q) / 2) = tr(X * M).
    """
    s = Q_frame.shape[1]
    P = Q_frame @ Q_frame.T  # m x m orthogonal projector onto F_g
    M = np.zeros((delta, delta), dtype=float)
    diagP = np.diag(P)
    for i, tup in enumerate(idx_list):
        w = diagP[i]
        for a in tup:
            M[a, a] += w
    if adj is not None:
        adj_i, adj_j, adj_a, adj_b, adj_sgn, _ = adj
        contrib = P[adj_i, adj_j] * adj_sgn
        np.add.at(M, (adj_a, adj_b), contrib)
        np.add.at(M, (adj_b, adj_a), contrib)
    M -= (c * s / delta) * np.eye(delta)
    return M

def make_obj(A_f, delta, c, idx_list, adj):
    idx = np.array(idx_list, dtype=int)
    dim_x = delta * (delta + 1) // 2 - 1

    def obj_and_grad(x):
        H = sym0_from_vec(x, delta)
        eigvals, Q = np.linalg.eigh(H)
        # Shift-invariant! Wait: tr(H)=0, just guard overflow cleanly
        if np.max(np.abs(eigvals)) > 150.0:
            return 1e9, np.zeros_like(x)
        CQ = np.linalg.det(Q[idx[:, None, :, None], idx[None, :, None, :]])
        sum_e = np.sum(eigvals[idx], axis=1)
        # Stabilize logdet with max shift
        shift = np.max(sum_e)
        exp_sum_e_s = np.exp(sum_e - shift)
        B = CQ.T @ A_f  # m x s
        # Compute QR or Cholesky on scaled B: B_scaled = diag(exp(0.5*(sum_e - shift))) @ B
        half_exp = np.exp(0.5 * (sum_e - shift))
        Bs = B * half_exp[:, None]
        # SVD / QR is much more numerically stable than B^T B!
        q_orth, r_mat = np.linalg.qr(Bs, mode="reduced")
        diag_r = np.abs(np.diag(r_mat))
        if np.any(diag_r < 1e-150):
            return -1e6, np.zeros_like(x)
        val = np.sum(np.log(diag_r)) + 0.5 * A_f.shape[1] * shift

        # Projector U_scaled = q_orth @ q_orth.T = diag(half_exp) B M^{-1} B^T diag(half_exp)!
        # WAIT A SECOND! LOOK HOW CLEAN THAT IS!!
        # U_s[I, J] = exp(0.5*(sum_e[I] + sum_e[J]) - shift) * (B M^{-1} B^T)[I, J]!!
        # Let's check:
        # Diagonal: 0.5 * (B M^{-1} B^T)[I, I] * exp(sum_e[I]) = 0.5 * U_s[I, I]!! (NO OVERFLOW!!)
        # Off-diagonal (I = S U {a}, J = S U {b}):
        #   0.5 * (B M^{-1} B^T)[I, J] * sgn * exp(sum_S) * (e^{la} - e^{lb})/(la - lb)
        #   = 0.5 * U_s[I, J] * sgn * exp(-0.5*(la + lb)) * (e^{la} - e^{lb})/(la - lb)
        #   = U_s[I, J] * sgn * sinh(0.5*(la - lb)) / (la - lb)!!
        # OH MY GOD! ZERO OVERFLOW EVEN AT eigvals = +-100!!
        U_s = q_orth @ q_orth.T

        grad_Htilde = np.zeros((delta, delta), dtype=float)
        diag_w = 0.5 * np.diag(U_s)
        for r_idx, tup in enumerate(idx_list):
            w = diag_w[r_idx]
            for a in tup:
                grad_Htilde[a, a] += w

        if adj is not None:
            adj_i, adj_j, adj_a, adj_b, adj_sgn, _ = adj
            diff = eigvals[adj_a] - eigvals[adj_b]
            # 0.5 * (e^{diff/2} - e^{-diff/2}) / diff = 0.5 * sinh(diff/2) / (diff/2) * 0.5 ... wait:
            # 0.5 * exp(-0.5*(la+lb)) * (e^la - e^lb)/(la - lb)
            # = 0.5 * (e^{(la-lb)/2} - e^{-(la-lb)/2}) / (la - lb)
            # = sinh(diff / 2) / diff!
            # At diff -> 0: sinh(diff/2) / diff -> 0.5!
            # Wait: check! In original formula:
            # 0.5 * U_{IJ} * sgn * exp(sum_S) * K_{ab}, and K_{ab} -> exp(la), so
            # 0.5 * U_{IJ} * exp(sum_I) = 0.5 * U_s[I,J]!
            # And sinh(diff/2)/diff -> 0.5 as diff -> 0! EXACT MATCH!
            half_d = 0.5 * diff
            factor = np.where(np.abs(half_d) < 1e-6,
                              0.5 * (1.0 + (half_d ** 2) / 6.0),
                              np.sinh(half_d) / np.where(np.abs(diff) < 1e-12, 1.0, diff))
            # Wait: notice for BOTH (I, J) and (J, I):
            # Each pair (I < J) in adj represents TWO matrix entries (I, J) and (J, I) in C.
            # dC_{IJ}/dH_{ab} = sgn * exp_S * Kab -> contributes 0.5 * U_{IJ} * sgn * exp_S * Kab to dH_{ab}.
            # dC_{JI}/dH_{ba} = sgn * exp_S * Kab -> contributes 0.5 * U_{JI} * sgn * exp_S * Kab to dH_{ba}.
            # So grad_Htilde[a, b] += contrib and grad_Htilde[b, a] += contrib!
            contrib = U_s[adj_i, adj_j] * adj_sgn * factor
            np.add.at(grad_Htilde, (adj_a, adj_b), contrib)
            np.add.at(grad_Htilde, (adj_b, adj_a), contrib)

        grad_H = Q @ grad_Htilde @ Q.T
        gx = np.zeros(dim_x, dtype=float)
        pos = 0
        last_d = grad_H[delta - 1, delta - 1]
        for i in range(delta - 1):
            gx[pos] = grad_H[i, i] - last_d
            pos += 1
        for i in range(delta):
            for j in range(i + 1, delta):
                gx[pos] = 2.0 * grad_H[i, j]
                pos += 1
        return val, gx

    return obj_and_grad

def compute_capacity(A, delta, c, idx_list, adj, maxiter=400):
    A_f = A.astype(float)
    dim_x = delta * (delta + 1) // 2 - 1
    obj_and_grad = make_obj(A_f, delta, c, idx_list, adj)

    # First run L-BFGS-B from x0 = 0
    x = np.zeros(dim_x)
    opt = minimize(obj_and_grad, x, jac=True, method="L-BFGS-B",
                   options={"maxiter": maxiter, "ftol": 1e-15, "gtol": 1e-11})
    val, gx = obj_and_grad(opt.x)

    # Now compute the exact Riemannian moment map norm at g = exp(H/2)
    H = sym0_from_vec(opt.x, delta)
    eigvals, Q = np.linalg.eigh(H)
    idx = np.array(idx_list, dtype=int)
    CQ = np.linalg.det(Q[idx[:, None, :, None], idx[None, :, None, :]])
    sum_e = np.sum(eigvals[idx], axis=1)
    shift = np.max(sum_e)
    Bs = (CQ.T @ A_f) * np.exp(0.5 * (sum_e - shift))[:, None]
    q_orth, _ = np.linalg.qr(Bs, mode="reduced")
    # Note q_orth is in the eigenbasis Q! Moment map in eigenbasis has same Frobenius norm!
    mu_tilde = moment_map_at_frame(q_orth, delta, c, idx_list, adj)
    mu_norm = float(np.linalg.norm(mu_tilde))

    # If mu_norm is still > 1e-6, do a few geodesic steps g -> exp(-alpha * mu) g directly
    # to decisively separate slow-converging semistable from truly unstable!
    if mu_norm > 1e-6:
        # Build explicit g = exp(0.5 * H) ONLY if eigenvalues aren't huge
        if np.max(np.abs(eigvals)) < 25.0:
            # Continue L-BFGS with BFGS or more iters
            opt2 = minimize(obj_and_grad, opt.x, jac=True, method="BFGS",
                            options={"maxiter": 400, "gtol": 1e-10})
            if opt2.fun < val:
                opt = opt2
                val, gx = obj_and_grad(opt.x)
                H = sym0_from_vec(opt.x, delta)
                eigvals, Q = np.linalg.eigh(H)
                CQ = np.linalg.det(Q[idx[:, None, :, None], idx[None, :, None, :]])
                sum_e = np.sum(eigvals[idx], axis=1)
                shift = np.max(sum_e)
                Bs = (CQ.T @ A_f) * np.exp(0.5 * (sum_e - shift))[:, None]
                q_orth, _ = np.linalg.qr(Bs, mode="reduced")
                mu_tilde = moment_map_at_frame(q_orth, delta, c, idx_list, adj)
                mu_norm = float(np.linalg.norm(mu_tilde))

    cap = math.exp(val) if val < 500 else float("inf")
    if mu_norm < 1e-5:
        return cap, "semistable", mu_norm, H
    elif cap < 1e-3 or np.max(np.abs(eigvals)) > 15.0:
        return cap, "unstable", mu_norm, H
    else:
        return cap, "uncertain", mu_norm, H

def is_primitive_saturated(A):
    m, s = A.shape
    if s == 1:
        g = 0
        for v in A[:, 0]:
            g = math.gcd(g, abs(int(v)))
        return g == 1
    if np.linalg.matrix_rank(A) < s:
        return False
    g = 0
    if math.comb(m, s) <= 500:
        for rsub in itertools.combinations(range(m), s):
            d = int(round(np.linalg.det(A[list(rsub), :])))
            if d != 0:
                g = math.gcd(g, abs(d))
                if g == 1:
                    return True
        return g == 1
    for _ in range(400):
        rsub = rng.choice(m, size=s, replace=False)
        d = int(round(np.linalg.det(A[rsub, :])))
        if d != 0:
            g = math.gcd(g, abs(d))
            if g == 1:
                return True
    return False

def saturate_int_matrix(A):
    import sympy as sp
    from sympy.matrices.normalforms import smith_normal_decomp
    M = sp.Matrix(A.tolist())
    D, U, V = smith_normal_decomp(M)
    r = sum(1 for i in range(min(D.rows, D.cols)) if D[i, i] != 0)
    if r < A.shape[1]:
        return None
    Uinv = U.inv()
    return np.array(Uinv[:, :r].tolist(), dtype=int)

# 0. Verify gradient numerically to 1e-7!
def verify_gradient():
    for (delta, c, s) in [(5, 2, 3), (6, 3, 1), (6, 2, 4)]:
        idx_list = combs(delta, c)
        adj = build_adj(delta, c, idx_list)
        A = rng.integers(-2, 3, size=(len(idx_list), s)).astype(float)
        f = make_obj(A, delta, c, idx_list, adj)
        x = rng.normal(0, 0.4, size=delta*(delta+1)//2 - 1)
        val, g = f(x)
        eps = 1e-6
        g_num = np.zeros_like(g)
        for k in range(len(x)):
            xp = x.copy(); xp[k] += eps
            xm = x.copy(); xm[k] -= eps
            g_num[k] = (f(xp)[0] - f(xm)[0]) / (2 * eps)
        err = np.max(np.abs(g - g_num))
        print(f"[GradCheck] (delta={delta}, c={c}, s={s}): max_err = {err:.3e}")
        assert err < 1e-7, f"Gradient mismatch: {err}"

    # Sanity check: rank-5 coordinate pentagon
    idx5 = combs(5, 2)
    adj5 = build_adj(5, 2, idx5)
    imap5 = {t: i for i, t in enumerate(idx5)}
    Apent = np.zeros((10, 5), dtype=int)
    for i in range(5):
        a, b = sorted([(i+1)%5, (i+2)%5])
        Apent[imap5[(a, b)], i] = 1
    cap, st, mu_n, _ = compute_capacity(Apent, 5, 2, idx5, adj5)
    print(f"[Sanity] Rank-5 pentagon: cap={cap:.12f}, status={st}, ||mu||={mu_n:.2e}")
    assert abs(cap - 1.0) < 1e-9 and st == "semistable"

if __name__ == "__main__":
    verify_gradient()

    # 1. Single forms (s=1)
    print("\n=== PART 1: SINGLE FORMS (s=1) in /\\^c Z^delta ===")
    for delta, c, n_trials in [(6, 3, 250), (7, 3, 250), (8, 3, 150), (8, 4, 80)]:
        idx_list = combs(delta, c)
        adj = build_adj(delta, c, idx_list)
        m = len(idx_list)
        min_cap = float("inf")
        best_A = None
        counts = {"semistable": 0, "unstable": 0, "uncertain": 0}
        n_lt1 = 0
        t0 = time.time()
        for trial in range(n_trials):
            if trial < 60:
                k = int(rng.integers(2, min(m, delta + 5)))
                A = np.zeros((m, 1), dtype=int)
                ch = rng.choice(m, size=k, replace=False)
                A[ch, 0] = rng.choice([-1, 1], size=k)
            elif trial < 160:
                A = rng.integers(-1, 2, size=(m, 1))
            else:
                A = rng.integers(-2, 3, size=(m, 1))
            g = 0
            for v in A[:, 0]:
                g = math.gcd(g, abs(int(v)))
            if g == 0:
                continue
            A = A // g
            cap, st, mu_n, H = compute_capacity(A, delta, c, idx_list, adj)
            counts[st] += 1
            if st == "semistable":
                if cap < min_cap:
                    min_cap = cap
                    best_A = (A.copy(), mu_n, H.copy())
                if cap < 0.99999:
                    n_lt1 += 1
                    print(f"  !!! TRUE ALERT (delta={delta},c={c},s=1): cap={cap:.10f}, ||mu||={mu_n:.2e} !!!")
            elif st == "uncertain" and cap < 0.99999:
                print(f"  [uncertain <1] (delta={delta},c={c},s=1): cap={cap:.6f}, ||mu||={mu_n:.2e}")
        print(f"(delta={delta}, c={c}, s=1): {counts}, min_cap={min_cap:.8f}, lt1={n_lt1} ({time.time()-t0:.1f}s)")
        if best_A is not None:
            nz = [(idx_list[i], int(best_A[0][i, 0])) for i in range(m) if best_A[0][i, 0] != 0]
            print(f"    tightest (||mu||={best_A[1]:.2e}, {len(nz)} terms): {nz[:10]}")

    # 2. Sublattices s >= 2 for (6, 2), (6, 3), (7, 2)
    print("\n=== PART 2: SUBLATTICES (s >= 2) in /\\^c Z^delta ===")
    configs = [
        (6, 2, [2, 3, 4, 5, 6, 7], 80),
        (6, 3, [2, 3, 4, 5, 6, 7, 8, 9, 10], 50),
        (7, 2, [2, 3, 4, 5, 6, 7], 40),
    ]
    for delta, c, s_list, n_trials in configs:
        idx_list = combs(delta, c)
        adj = build_adj(delta, c, idx_list)
        m = len(idx_list)
        for s in s_list:
            min_cap = float("inf")
            counts = {"semistable": 0, "unstable": 0, "uncertain": 0}
            n_lt1 = 0
            best_info = None
            t0 = time.time()
            for trial in range(n_trials):
                if trial < n_trials // 2:
                    A = np.zeros((m, s), dtype=int)
                    for col in range(s):
                        k = int(rng.integers(1, min(m, 5)))
                        ch = rng.choice(m, size=k, replace=False)
                        A[ch, col] = rng.choice([-1, 1], size=k)
                else:
                    A = rng.integers(-1, 2, size=(m, s))
                if np.linalg.matrix_rank(A) < s:
                    continue
                if not is_primitive_saturated(A):
                    A = saturate_int_matrix(A)
                    if A is None or A.shape[1] < s:
                        continue
                cap, st, mu_n, H = compute_capacity(A, delta, c, idx_list, adj)
                counts[st] += 1
                if st == "semistable":
                    if cap < min_cap:
                        min_cap = cap
                        best_info = (A.copy(), mu_n, H.copy())
                    if cap < 0.99999:
                        n_lt1 += 1
                        print(f"  !!! TRUE ALERT (delta={delta},c={c},s={s}): cap={cap:.10f}, ||mu||={mu_n:.2e} !!!")
                        print("      A =", A.tolist())
                elif st == "uncertain" and cap < 0.99999:
                    print(f"  [uncertain <1] (delta={delta},c={c},s={s}): cap={cap:.6f}, ||mu||={mu_n:.2e}")
            print(f"(delta={delta}, c={c}, s={s}): {counts}, min_cap={min_cap:.8f}, lt1={n_lt1} ({time.time()-t0:.1f}s)")
