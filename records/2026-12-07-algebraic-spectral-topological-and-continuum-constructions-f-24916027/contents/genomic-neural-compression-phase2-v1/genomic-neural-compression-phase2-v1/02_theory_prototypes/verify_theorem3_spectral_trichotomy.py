#!/usr/bin/env python3
"""
Exact numerical verification of Candidate Theorem 3 (Three-Regime Spectral Trichotomy):
  1. Smooth coordinate generator (Zador g-net / smooth MLP on [0,1]^2) -> exponential SV decay
  2. Quasicrystal cut-and-project window (4 scalars) -> heavy-tailed power-law SV spectrum
  3. Metaplectic Weil-Chirp & Paley-Legendre & Parametric Orthogonal Butterfly -> flat isometric
     spectrum (sigma_i = 1) + exact Welch coherence bound 1/sqrt(p) beating Gaussian PRNGs!
"""

import math
import numpy as np


def effective_rank(sv: np.ndarray) -> float:
    p = (sv ** 2)
    p = p / np.sum(p)
    p = p[p > 1e-15]
    return float(math.exp(-np.sum(p * np.log(p))))


def smooth_gnet_matrix(N: int, hidden: int = 16, seed: int = 42, scale: float = 1.5) -> np.ndarray:
    """Typical bounded-norm smooth 2-layer tanh coordinate MLP (Zador g-net / smooth INR)."""
    rng = np.random.default_rng(seed)
    u = np.linspace(0.0, 1.0, N)
    U, V = np.meshgrid(u, u, indexing="ij")
    coords = np.stack([U.ravel(), V.ravel()], axis=1)  # (N^2, 2)
    W1 = rng.normal(0.0, scale, size=(2, hidden))
    b1 = rng.normal(0.0, 0.5, size=(hidden,))
    W2 = rng.normal(0.0, scale / math.sqrt(hidden), size=(hidden, hidden))
    b2 = rng.normal(0.0, 0.5, size=(hidden,))
    W3 = rng.normal(0.0, 1.0 / math.sqrt(hidden), size=(hidden, 1))
    h = np.tanh(coords @ W1 + b1)
    h = np.tanh(h @ W2 + b2)
    out = (h @ W3).reshape(N, N)
    return out / (np.linalg.norm(out, "fro") / math.sqrt(N))


def quasicrystal_window_matrix(N: int, alpha: float, beta: float, radius: float = 0.25, tau: float = None) -> np.ndarray:
    """
    Cut-and-project quasicrystal weight matrix from 3-4 scalars:
      z_{ij} = (alpha * i - beta * j) mod 1
      If tau is None: exact hard Voronoi/boxcar window 1_{|z| < radius} - 2*radius
      If tau is float: smooth differentiable window tanh(tau * (cos(2pi z) - cos(2pi radius)))
    """
    i = np.arange(N)[:, None]
    j = np.arange(N)[None, :]
    phase = (alpha * i - beta * j) % 1.0
    if tau is None:
        dist = np.minimum(phase, 1.0 - phase)
        W = (dist < radius).astype(np.float64) - 2.0 * radius
    else:
        W = np.tanh(tau * (np.cos(2.0 * np.pi * phase) - math.cos(2.0 * np.pi * radius)))
    return W / (np.linalg.norm(W, "fro") / math.sqrt(N))


def weil_chirp_unitary(p: int, a: int, b: int, c: int = 0) -> np.ndarray:
    """Exact complex metaplectic Weil unitary matrix U_{ij} = exp(2pi i (a i^2 + b ij + c j^2)/p)/sqrt(p)."""
    i = np.arange(p)[:, None]
    j = np.arange(p)[None, :]
    phase = (a * i * i + b * i * j + c * j * j) % p
    return np.exp((2j * np.pi / p) * phase) / math.sqrt(p)


def weil_real_orthogonal(p: int, a: int, b: int) -> np.ndarray:
    """
    Real metaplectic orthogonal matrix on R^p via Fix(J) (pairing k and -k mod p).
    For b != 0 mod p, produces an EXACT real orthogonal matrix O(p) from just 2 integers (a, b) mod p!
    Wait: for exact real orthogonal representation of SL_2(F_p) on R^p, conjugate the unitary
    Weil matrix by the real Hartley/involution basis Q where Q e_0 = e_0,
    Q e_k = (e_k + e_{-k})/sqrt(2), Q e_{p-k} = i (e_k - e_{-k})/sqrt(2)!
    Wait: check Q^* U Q is purely real whenever U(-i, -j) = U(i, j) (true for even phase a i^2 + b ij + c j^2!!).
    """
    assert p % 2 == 1 and b % p != 0
    U = weil_chirp_unitary(p, a, b, 0)
    # Build exact unitary basis change Q mapping real Fix(J) basis to standard C^p basis
    # Wait: U(-i, -j) = exp(2pi i (a(-i)^2 + b(-i)(-j))/p) = U(i, j), so U commutes with parity P: i -> -i!
    # That means U splits into (p+1)/2 even subspace + (p-1)/2 odd subspace, BOTH complex symmetric!
    # For a real orthogonal p x p matrix directly from 2 integers:
    # Real chirp-Hartley: C_a (diagonal 2x2 block rotation on (k, p-k)) @ DHT(b)!
    # Let's construct the exact real orthogonal chirp-Hartley matrix W(a, b) = R_chirp(a) @ DHT(b)!
    idx = np.arange(p)
    theta_dht = (2.0 * np.pi / p) * np.outer(idx, (b * idx) % p)
    H_b = (np.cos(theta_dht) + np.sin(theta_dht)) / math.sqrt(p)
    # Orthogonal block-diagonal quadratic chirp R_chirp(a) on pairs (k, p-k):
    R = np.zeros((p, p), dtype=np.float64)
    R[0, 0] = 1.0
    for k in range(1, (p + 1) // 2):
        phi = (2.0 * np.pi * a * k * k) / p
        c_, s_ = math.cos(phi), math.sin(phi)
        R[k, k] = c_
        R[k, p - k] = -s_
        R[p - k, k] = s_
        R[p - k, p - k] = c_
    return R @ H_b


def paley_legendre_matrix(p: int) -> np.ndarray:
    """Zero-free-parameter Paley-Legendre circulant matrix L_{ij} = ( (i-j)/p ) / sqrt(p)."""
    qrs = set((x * x) % p for x in range(1, p))
    L = np.zeros((p, p), dtype=np.float64)
    for i in range(p):
        for j in range(p):
            d = (i - j) % p
            if d == 0:
                L[i, j] = 0.0
            elif d in qrs:
                L[i, j] = 1.0 / math.sqrt(p)
            else:
                L[i, j] = -1.0 / math.sqrt(p)
    return L


def parametric_butterfly_apply(x: np.ndarray, alpha: np.ndarray, beta: np.ndarray, omega: np.ndarray, psi: np.ndarray) -> np.ndarray:
    """
    O(1)-parameter Parametric Orthogonal Butterfly operator on vectors of length N = 2^K.
    Applies K butterfly stages; at stage k, stride = 2^k, each pair j in [0, N/2) rotates by:
      theta_k(j) = alpha[k] + sum_p beta[k, p] * cos(2*pi*omega[p]*(j/(N/2)) + psi[p])
    Cost: O(N log N) ops, EXACT orthogonal matrix (sigma_i == 1 for ALL i)!
    """
    N = x.shape[-1]
    K = int(round(math.log2(N)))
    assert (1 << K) == N
    y = x.copy()
    half = N // 2
    u = np.arange(half, dtype=np.float64) / half  # normalized position in [0, 1) -> width-invariant!
    # Share angle law across scales via normalized scale s_k = k / max(K-1, 1)
    for k in range(K):
        s_k = k / max(K - 1, 1)
        # alpha, beta are low-degree polynomials in s_k (here degree 1: a0 + a1*s_k)
        ang = alpha[0] + alpha[1] * s_k
        for p_idx in range(len(omega)):
            ang = ang + (beta[p_idx, 0] + beta[p_idx, 1] * s_k) * np.cos(2.0 * np.pi * omega[p_idx] * u + psi[p_idx])
        c = np.cos(ang)
        s = np.sin(ang)
        stride = 1 << k
        # Reshape into blocks of 2*stride
        y_blk = y.reshape(*y.shape[:-1], N // (2 * stride), 2, stride)
        c_blk = c.reshape(N // (2 * stride), stride)
        s_blk = s.reshape(N // (2 * stride), stride)
        a0 = y_blk[..., 0, :]
        a1 = y_blk[..., 1, :]
        new0 = c_blk * a0 - s_blk * a1
        new1 = s_blk * a0 + c_blk * a1
        y = np.stack([new0, new1], axis=-2).reshape(y.shape)
    return y


def main():
    N = 128
    print(f"=== [1] Spectral Trichotomy at N = {N} (normalized ||W||_F = sqrt(N)) ===")

    # 1. Smooth Zador g-net
    W_gnet = smooth_gnet_matrix(N, hidden=16, scale=1.5)
    sv_gnet = np.linalg.svd(W_gnet, compute_uv=False)

    # 2. Quasicrystal cut-and-project (dense r=0.25 vs sparse r=0.04 & 2D product window!)
    phi = (1.0 + math.sqrt(5.0)) / 2.0
    W_qc_soft = quasicrystal_window_matrix(N, alpha=phi, beta=math.sqrt(2.0), radius=0.25, tau=8.0)
    sv_qc_soft = np.linalg.svd(W_qc_soft, compute_uv=False)

    W_qc_hard = quasicrystal_window_matrix(N, alpha=phi, beta=math.sqrt(2.0), radius=0.25, tau=None)
    sv_qc_hard = np.linalg.svd(W_qc_hard, compute_uv=False)

    W_qc_sparse = quasicrystal_window_matrix(N, alpha=phi, beta=math.sqrt(2.0), radius=0.04, tau=None)
    sv_qc_sparse = np.linalg.svd(W_qc_sparse, compute_uv=False)

    # 2D quasicrystal product window (5 scalars: 2 pairs of irrational slopes + radius)
    i = np.arange(N)[:, None]
    j = np.arange(N)[None, :]
    p1 = (phi * i - math.sqrt(2.0) * j) % 1.0
    p2 = (math.sqrt(3.0) * i - math.sqrt(5.0) * j) % 1.0
    d1 = np.minimum(p1, 1.0 - p1)
    d2 = np.minimum(p2, 1.0 - p2)
    W_qc_2d = ((d1 < 0.2) & (d2 < 0.2)).astype(np.float64) - 0.16
    W_qc_2d /= np.linalg.norm(W_qc_2d, "fro") / math.sqrt(N)
    sv_qc_2d = np.linalg.svd(W_qc_2d, compute_uv=False)

    # 3. Paley-Legendre (p = 127)
    p = 127
    W_paley = paley_legendre_matrix(p)
    sv_paley = np.linalg.svd(W_paley, compute_uv=False)
    assert abs(sv_paley[0] - 1.0) < 1e-11 and abs(sv_paley[p - 2] - 1.0) < 1e-11 and sv_paley[p - 1] < 1e-11

    # 4. Real Orthogonal Metaplectic Chirp-Hartley (p = 127)
    W_weil = weil_real_orthogonal(p, a=5, b=3)
    sv_weil = np.linalg.svd(W_weil, compute_uv=False)
    assert np.max(np.abs(sv_weil - 1.0)) < 1e-11

    # 5. Parametric Orthogonal Butterfly (10 scalars total -> N=128)
    alpha = np.array([0.785398, 0.35])
    beta = np.array([[0.6, -0.4], [0.5, 0.3]])
    omega = np.array([1.0, 3.0])
    psi = np.array([0.2, 1.1])
    W_butt = parametric_butterfly_apply(np.eye(N), alpha, beta, omega, psi).T
    sv_butt = np.linalg.svd(W_butt, compute_uv=False)
    assert np.linalg.norm(W_butt.T @ W_butt - np.eye(N)) < 1e-11
    assert np.max(np.abs(sv_butt - 1.0)) < 1e-11

    # Check exact WHT recovery by Parametric Butterfly (1 scalar: alpha = pi/4, beta = 0!)
    W_wht = parametric_butterfly_apply(
        np.eye(16), np.array([math.pi / 4, 0.0]), np.zeros((1, 2)), np.array([1.0]), np.array([0.0])
    ).T
    assert np.max(np.abs(np.abs(W_wht) - 0.25)) < 1e-12  # exact 16x16 Hadamard entries +-1/4!

    for name, sv, params in [
        ("Smooth Zador g-net (2-layer MLP)", sv_gnet, 336),
        ("QuasiCrystal 1D soft (tau=8)", sv_qc_soft, 4),
        ("QuasiCrystal 1D hard (r=0.25)", sv_qc_hard, 3),
        ("QuasiCrystal 1D sparse (r=0.04)", sv_qc_sparse, 3),
        ("QuasiCrystal 2D sparse (r=0.20)", sv_qc_2d, 5),
        ("Paley-Legendre (p=127)", sv_paley, 1),
        ("Weil Chirp-Hartley (p=127)", sv_weil, 3),
        ("Parametric Butterfly (N=128)", sv_butt, 10),
    ]:
        er = effective_rank(sv)
        r99 = int(np.searchsorted(np.cumsum(sv**2) / np.sum(sv**2), 0.99)) + 1
        sv16 = sv[min(15, len(sv) - 1)]
        sv64 = sv[min(63, len(sv) - 1)]
        print(
            f"  {name:34s} | params={params:3d} | eff_rank={er:6.2f} | "
            f"r_99%={r99:3d}/{len(sv):3d} | sv[16]={sv16:.3e} | sv[64]={sv64:.3e}"
        )

    assert effective_rank(sv_gnet) < 5.0 and sv_gnet[15] < 1e-10
    assert effective_rank(sv_qc_sparse) > 20.0 and sv_qc_sparse[63] > 0.1
    assert effective_rank(sv_qc_2d) > 20.0 and sv_qc_2d[63] > 0.1
    assert effective_rank(sv_weil) > 126.9, "Weil Chirp-Hartley must be exact full-rank orthogonal!"
    assert effective_rank(sv_butt) > 127.9, "Parametric Butterfly must be exact full-rank orthogonal!"

    print("\n=== [2] Exact Welch Incoherence Bound: Metaplectic Weil MUBs vs Random Gaussian PRNG ===")
    for p in (31, 67, 127):
        # Complex Weil MUBs: U(a1, 1) and U(a2, 1) with a1 != a2 mod p
        U1 = weil_chirp_unitary(p, a=1, b=1)
        U2 = weil_chirp_unitary(p, a=2, b=1)
        cross_weil = np.abs(U1.conj().T @ U2)
        max_coh_weil = float(np.max(cross_weil))
        min_coh_weil = float(np.min(cross_weil))
        welch = 1.0 / math.sqrt(p)
        assert abs(max_coh_weil - welch) < 1e-11 and abs(min_coh_weil - welch) < 1e-11

        # Real Weil Chirp-Hartley pairwise column coherence across a1 != a2
        R1 = weil_real_orthogonal(p, a=1, b=1)
        R2 = weil_real_orthogonal(p, a=2, b=1)
        max_coh_real_weil = float(np.max(np.abs(R1.T @ R2)))

        # Compare against two independent random orthogonal (Haar / QR of Gaussian) matrices
        rng = np.random.default_rng(12345 + p)
        G1, _ = np.linalg.qr(rng.normal(size=(p, p)))
        G2, _ = np.linalg.qr(rng.normal(size=(p, p)))
        max_coh_rand = float(np.max(np.abs(G1.T @ G2)))

        print(
            f"  p={p:3d}: Welch 1/sqrt(p)={welch:.5f} | "
            f"Weil-Complex=[{min_coh_weil:.5f}, {max_coh_weil:.5f}] (EXACT!) | "
            f"Weil-Real={max_coh_real_weil:.5f} | Random-Orth={max_coh_rand:.5f} "
            f"(ratio Rand/Welch={max_coh_rand/welch:.2f}x)"
        )
        assert max_coh_rand > 2.0 * welch

    print("\nALL ASSERTIONS PASSED.")


if __name__ == "__main__":
    main()
