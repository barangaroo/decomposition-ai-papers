#!/usr/bin/env python3
"""
Independent Exact Verifier #2 (100% pure Python stdlib: zero SymPy, zero NumPy, zero SciPy).
Uses exact fractions.Fraction, two independent primes F_p, and pure stdlib cmath/math.
Independently checks Theorems 1, 2, 3, 4(a), 4(b), and 5 plus four adversarial tamper tests.
"""
from fractions import Fraction
import cmath
import math
import random
import time


# ============================================================
# Pure stdlib exact linear algebra (F_p, Q, and R)
# ============================================================
def rank_mod_p(A, p):
    A = [[x % p for x in row] for row in A]
    m, n = len(A), len(A[0])
    r = 0
    for c in range(n):
        piv = None
        for i in range(r, m):
            if A[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        inv = pow(A[r][c], p - 2, p)
        rr = A[r]
        for j in range(c, n):
            rr[j] = (rr[j] * inv) % p
        for i in range(m):
            if i != r and A[i][c] != 0:
                fac = A[i][c]
                ri = A[i]
                for j in range(c, n):
                    ri[j] = (ri[j] - fac * rr[j]) % p
        r += 1
        if r == m:
            break
    return r


def det_fraction(M):
    n = len(M)
    A = [[Fraction(x) for x in row] for row in M]
    det = Fraction(1)
    for c in range(n):
        piv = None
        for i in range(c, n):
            if A[i][c] != 0:
                piv = i
                break
        if piv is None:
            return Fraction(0)
        if piv != c:
            A[c], A[piv] = A[piv], A[c]
            det = -det
        pv = A[c][c]
        det *= pv
        for i in range(c + 1, n):
            if A[i][c] != 0:
                fac = A[i][c] / pv
                for j in range(c, n):
                    A[i][j] -= fac * A[c][j]
    return det


def matmul_mod(A, B, p):
    N = len(A)
    C = [[0] * N for _ in range(N)]
    for i in range(N):
        ai, ci = A[i], C[i]
        for k in range(N):
            aik = ai[k]
            if aik:
                bk = B[k]
                for j in range(N):
                    ci[j] = (ci[j] + aik * bk[j]) % p
    return C


def matmul_c(A, B):
    N = len(A)
    return [[sum(A[i][k] * B[k][j] for k in range(N)) for j in range(N)] for i in range(N)]


def matvec_c(A, v):
    N = len(A)
    return [sum(A[i][k] * v[k] for k in range(N)) for i in range(N)]


def adj_c(A):
    N = len(A)
    return [[A[j][i].conjugate() for j in range(N)] for i in range(N)]


def frob_diff(A, B):
    N = len(A)
    return math.sqrt(sum(abs(A[i][j] - B[i][j])**2 for i in range(N) for j in range(N)))


def vec_diff(u, v):
    return math.sqrt(sum(abs(a - b)**2 for a, b in zip(u, v)))


def rank_real_gaussian(M, tol=1e-9):
    A = [row[:] for row in M]
    m, n = len(A), len(A[0])
    r = 0
    for c in range(n):
        piv = max(range(r, m), key=lambda i: abs(A[i][c]))
        if abs(A[piv][c]) < tol:
            continue
        A[r], A[piv] = A[piv], A[r]
        pv = A[r][c]
        rr = A[r]
        for j in range(c, n):
            rr[j] /= pv
        for i in range(m):
            if i != r and abs(A[i][c]) > 1e-15:
                fac = A[i][c]
                ri = A[i]
                for j in range(c, n):
                    ri[j] -= fac * rr[j]
        r += 1
        if r == m:
            break
    return r


# ============================================================
# CHECK 1: Theorem 1 — Exact rank over two primes (N=1..14) + Fraction det(Q_N)
# ============================================================
def verify_thm1_mod_p(N, p, eps_val=5, T_val=23, S_val=13, start_type="D", num_factors=None):
    if num_factors is None:
        num_factors = N + 1
    if N == 1:
        return 1
    c = (N + 1) // 2
    q = N // 2
    if N == 2:
        Deltas = [[1, 2]]
    elif N == 3:
        Deltas = [[1, 2, 5], [1, 4, 15]]
    else:
        Deltas = []
        for m in range(c):
            v = [1] * N
            v[2 * m] = (T_val * S_val) % p
            if m < q:
                v[2 * m + 1] = S_val % p
            Deltas.append(v)
    Ds = [Deltas[0]]
    for m in range(1, len(Deltas)):
        Ds.append([(Deltas[m][i] * pow(Deltas[m - 1][i], p - 2, p)) % p for i in range(N)])
    while len(Ds) < num_factors:
        Ds.append([1] * N)

    C = [[(1 + eps_val) % p if i == j else eps_val % p for j in range(N)] for i in range(N)]
    alpha = (eps_val * pow((1 + N * eps_val) % p, p - 2, p)) % p
    Cinv = [[(1 - alpha) % p if i == j else (-alpha) % p for j in range(N)] for i in range(N)]
    prod = matmul_mod(C, Cinv, p)
    for i in range(N):
        for j in range(N):
            assert prod[i][j] == (1 if i == j else 0)

    D_full = [[[1 if (i == r and j == r) else 0 for j in range(N)] for i in range(N)] for r in range(N)]
    D_zero = D_full[1:]
    C_full = [[[1 if (i - j) % N == r else 0 for j in range(N)] for i in range(N)] for r in range(N)]
    C_zero = C_full[1:]

    I = [[1 if i == j else 0 for j in range(N)] for i in range(N)]
    P, Pinv = I, I
    cols = []
    d_idx = 0
    for k in range(num_factors):
        is_D = (k % 2 == 0) if start_type == "D" else (k % 2 == 1)
        basis = (D_full if is_D else C_full) if k == 0 else (D_zero if is_D else C_zero)
        for H in basis:
            M = H if k == 0 else matmul_mod(matmul_mod(P, H, p), Pinv, p)
            cols.append([M[i][j] for i in range(N) for j in range(N)])
        if k < num_factors - 1:
            if is_D:
                dk = Ds[d_idx]
                d_idx += 1
                Bk = [[dk[i] if i == j else 0 for j in range(N)] for i in range(N)]
                Bkinv = [[pow(dk[i], p - 2, p) if i == j else 0 for j in range(N)] for i in range(N)]
            else:
                Bk, Bkinv = C, Cinv
            P = matmul_mod(P, Bk, p)
            Pinv = matmul_mod(Bkinv, Pinv, p)
    mat = [[cols[j][i] for j in range(len(cols))] for i in range(N * N)]
    return rank_mod_p(mat, p)


def check_1():
    print("[1/6] Checking Theorem 1 across N=1..14 over two primes (1000003, 1000033) + Fraction det(Q_N)...")
    for p in [1000003, 1000033]:
        for N in range(1, 15):
            for st in ["D", "C"]:
                rk = verify_thm1_mod_p(N, p, start_type=st)
                assert rk == N * N, f"FAIL N={N} p={p} start={st}: {rk}/{N*N}"
    for N in range(4, 15):
        q = N // 2
        Q = [[Fraction(0) if i == j else Fraction(-N) for j in range(q)] for i in range(q)]
        d = det_fraction(Q)
        assert d == Fraction(-(N**q) * (q - 1)), f"Q_{N} det mismatch: {d}"
    print("  N=1..14 exact full rank N^2/N^2 over both primes (start D & C) and exact det(Q_N) over Q.")


# ============================================================
# CHECK 2: Theorem 2 — Unitary full real Jacobian rank N^2/N^2 (N=2..8)
# ============================================================
def check_2():
    print("[2/6] Checking Theorem 2 (unitary real Jacobian rank N^2/N^2 at actual T^{N(N+1)} phases) for N=2..8...")
    for N in range(2, 9):
        F = [[cmath.exp(-2j * math.pi * j * k / N) / math.sqrt(N) for k in range(N)] for j in range(N)]
        L = N + 1
        Ds = [[cmath.exp(1j * math.sin(1.3 * (k + 1) + 2.7 * (j + 1)**2 + 0.5 * k * j)) for j in range(N)] for k in range(L)]
        A = [[1.0 + 0j if i == j else 0j for j in range(N)] for i in range(N)]
        cols = []
        for k in range(L - 1, -1, -1):
            A_adj = adj_c(A)
            j_range = range(N) if k == L - 1 else range(1, N)
            for r in j_range:
                vec = []
                for i in range(N):
                    val = 1j * A[i][r] * A_adj[r][i]
                    assert abs(val.real) < 1e-11
                    vec.append(val.imag)
                for i in range(N):
                    for j in range(i + 1, N):
                        val = 1j * A[i][r] * A_adj[r][j]
                        vec.append(val.real)
                        vec.append(val.imag)
                cols.append(vec)
            if k > 0:
                Dk = [[Ds[k][i] if i == j else 0j for j in range(N)] for i in range(N)]
                A = matmul_c(matmul_c(A, Dk), F)
        assert len(cols) == N * N
        mat = [[cols[j][i] for j in range(N * N)] for i in range(N * N)]
        rk = rank_real_gaussian(mat, tol=1e-7)
        assert rk == N * N, f"Unitary real Jacobian rank failed at N={N}: {rk}/{N*N}"
    print("  N=2..8 real Jacobian rank N^2/N^2 confirmed at explicit unitary phase masks (float64 sanity check).")


# ============================================================
# CHECK 3: Theorem 3 — Constructive 5-mask factorization of 1 (+) W_2 in U(3)
# ============================================================
def bisection(f, a, b, iters=80):
    fa, fb = f(a), f(b)
    assert fa * fb <= 0, f"Bisection bracket invalid: fa={fa}, fb={fb}"
    for _ in range(iters):
        m = 0.5 * (a + b)
        fm = f(m)
        if fa * fm <= 0:
            b, fb = m, fm
        else:
            a, fa = m, fm
    return 0.5 * (a + b)


def check_3():
    print("[3/6] Checking Theorem 3 (constructive 5-mask U(3) factorization via pure-stdlib bisection)...")
    w = cmath.exp(2j * math.pi / 3)
    F3 = [[cmath.exp(-2j * math.pi * j * k / 3) / math.sqrt(3) for k in range(3)] for j in range(3)]
    F3H = adj_c(F3)
    J3 = [[1, 0, 0], [0, 0, 1], [0, 1, 0]]
    C_flat = [[1 / math.sqrt(3), (w**2) / math.sqrt(3), 1 / math.sqrt(3)],
              [1 / math.sqrt(3), 1 / math.sqrt(3), (w**2) / math.sqrt(3)],
              [(w**2) / math.sqrt(3), 1 / math.sqrt(3), 1 / math.sqrt(3)]]

    # Test 61 diverse W_2 in U(2): 2 edge cases (theta=0, pi/2), 9 exact degenerate z1^3=1 cases, 50 grid points
    cases = []
    cases.append((0.0, 0.0, 0.0, 0.0))
    cases.append((math.pi / 2, 0.3, 0.7, 1.1))
    for th in [math.pi / 6, math.pi / 4, math.pi / 3]:
        for psi in [math.pi / 2, math.pi / 2 + 2 * math.pi / 3, math.pi / 2 + 4 * math.pi / 3]:
            cases.append((th, psi, 0.0, 0.4))
    for it in range(1, 6):
        th = it * math.pi / 12
        for ip in range(10):
            psi = 2 * math.pi * ip / 10 + 0.07
            cases.append((th, psi, 0.3 * it, 0.5 * ip))
    assert len(cases) == 61

    max_err = 0.0
    for (th, psi, beta, gam) in cases:
        a = -math.cos(th) * cmath.exp(1j * (psi + beta + gam))
        c = math.sin(th) * cmath.exp(1j * (beta + gam))
        b = math.sin(th) * cmath.exp(1j * (-beta + gam))
        d = math.cos(th) * cmath.exp(1j * (-psi - beta + gam))
        B = [[1 + 0j, 0j, 0j], [0j, a, b], [0j, c, d]]
        U = matmul_c(matmul_c(F3, B), F3H)
        if abs(c) < 1e-12:
            C1 = [[1 + 0j if i == j else 0j for j in range(3)] for i in range(3)]
        elif abs(a) < 1e-12:
            C1 = C_flat
        else:
            p1 = -a / c
            cot_t, csc_t = abs(p1), 1.0 / abs(c)
            psi0 = cmath.phase(p1)
            k_best = max([0, 1, 2], key=lambda k: math.cos(psi0 - 2 * math.pi * k / 3))
            ck = math.cos(psi0 - 2 * math.pi * k_best / 3)
            rk = ck * cot_t + math.sqrt((ck * cot_t)**2 + 1.0)
            z1_0 = rk * (w**k_best)
            phi_0 = cmath.phase(z1_0 - p1)
            alpha_0 = math.acos(max(-1.0, min(1.0, -abs(a))))
            z1_p = p1 + csc_t * cmath.exp(1j * (psi0 + alpha_0))
            if abs(z1_p**3 - 1.0) < 1e-9:
                wj = z1_p / abs(z1_p)
                g = lambda y: abs(p1.conjugate() + wj.conjugate() * (-0.5 + 1j * y))**2 - csc_t**2
                y_hi = 1.0
                while g(y_hi) <= 0:
                    y_hi *= 2.0
                ystar = bisection(g, 0.0, y_hi)
                z1s, z2s = wj, wj.conjugate() * (-0.5 + 1j * ystar)
            else:
                dphi = (phi_0 - psi0 + math.pi) % (2 * math.pi) - math.pi

                def garc(dp):
                    z1 = p1 + csc_t * cmath.exp(1j * (psi0 + dp))
                    z2 = (z1.conjugate() - z1 * z1) / (abs(z1)**2 - 1.0)
                    return abs(p1.conjugate() + z2)**2 - csc_t**2

                eps_b = 1e-9
                while garc(alpha_0 - eps_b) <= 0:
                    eps_b *= 0.1
                dp_star = bisection(garc, dphi, alpha_0 - eps_b)
                z1s = p1 + csc_t * cmath.exp(1j * (psi0 + dp_star))
                z2s = (z1s.conjugate() - z1s * z1s) / (abs(z1s)**2 - 1.0)
            u0 = 1.0 / math.sqrt(1.0 + abs(z1s)**2 + abs(z2s)**2)
            u1, u2 = u0 * z1s, u0 * z2s
            C1 = [[u0, u1, u2], [u2, u0, u1], [u1, u2, u0]]
        M = matmul_c(C1, B)
        assert abs(abs(M[0][0]) - abs(M[1][1])) < 1e-11
        assert abs(abs(M[0][0]) - abs(M[2][2])) < 1e-11
        r0, r1, r2 = abs(M[0][0]), abs(M[0][1]), abs(M[0][2])
        if min(r0, r1, r2) < 1e-10:
            s = max(range(3), key=lambda k: [r0, r1, r2][k])
            L1d = [M[i][(i + s) % 3] for i in range(3)]
            L2d = [1 + 0j, 1 + 0j, 1 + 0j]
            Cmid = [[1 + 0j if j == (i + s) % 3 else 0j for j in range(3)] for i in range(3)]
        else:
            p00, p01, p02 = cmath.phase(M[0][0]), cmath.phase(M[0][1]), cmath.phase(M[0][2])
            p10, p20 = cmath.phase(M[1][0]), cmath.phase(M[2][0])
            l1n = [cmath.exp(-1j * p00), cmath.exp(-1j * p10), cmath.exp(-1j * p20)]
            l2n = [1 + 0j, cmath.exp(1j * (p00 - p01)), cmath.exp(1j * (p00 - p02))]
            m11 = l1n[1] * M[1][1] * l2n[1]
            m12 = l1n[1] * M[1][2] * l2n[2]
            al, be = cmath.phase(m11), cmath.phase(m12)
            ph2 = (-al - be) / 3.0
            ph1 = -al - ph2
            c0, c1, c2 = r0 + 0j, r1 * cmath.exp(1j * ph1), r2 * cmath.exp(1j * ph2)
            Cmid = [[c0, c1, c2], [c2, c0, c1], [c1, c2, c0]]
            a1 = [1 + 0j, cmath.exp(-1j * ph2), cmath.exp(-1j * ph1)]
            a2 = [1 + 0j, cmath.exp(-1j * ph1), cmath.exp(-1j * ph2)]
            L1d = [l1n[i].conjugate() * a1[i] for i in range(3)]
            L2d = [a2[i] * l2n[i].conjugate() for i in range(3)]
        D5_mat = matmul_c(matmul_c(F3, adj_c(C1)), F3H)
        D3_mat = matmul_c(matmul_c(F3, Cmid), F3H)
        d5 = [[D5_mat[i][i] if i == j else 0j for j in range(3)] for i in range(3)]
        d4 = [[L1d[i] if i == j else 0j for j in range(3)] for i in range(3)]
        d3 = matmul_c(matmul_c(J3, [[D3_mat[i][i] if i == j else 0j for j in range(3)] for i in range(3)]), J3)
        d2 = matmul_c(matmul_c(J3, [[L2d[i] if i == j else 0j for j in range(3)] for i in range(3)]), J3)
        d1 = [[1 + 0j if i == j else 0j for j in range(3)] for i in range(3)]
        Urec = d5
        for Mf in [F3, d4, F3, d3, F3, d2, F3, d1]:
            Urec = matmul_c(Urec, Mf)
        err = frob_diff(Urec, U)
        assert err < 1e-11, f"5-mask recon failed: err={err}"
        max_err = max(max_err, err)
    print(f"  {len(cases)}/61 diverse + degenerate U(3) factorizations confirmed (max ||U_rec - U||_F = {max_err:.2e}).")


# ============================================================
# CHECK 4: Theorem 4(a) & Theorem 4(b) — 2-DFT ceiling (N=2..50) + N=3 3-DFT pure states
# ============================================================
def check_4():
    print("[4/6] Checking Theorem 4(a) (N=2..50) and Theorem 4(b) (N=3 3-DFT pure states incl. zero amplitudes)...")
    for N in range(2, 51):
        alpha_star = -math.pi / 2 + math.pi / (2 * N)
        v0 = sum(cmath.exp(1j * (alpha_star + math.pi * j / N)) for j in range(N)) / N
        v1 = sum(cmath.exp(-2j * math.pi * j / N) * cmath.exp(1j * (alpha_star + math.pi * j / N)) for j in range(N)) / N
        d2_1 = cmath.exp(-2j * alpha_star)
        assert v0.real > 0 and abs(v0.imag) < 1e-13, f"v0 not positive real at N={N}: {v0}"
        assert abs(d2_1 * v1 - v0) < 1e-13, f"D2 phase alignment failed at N={N}"
        fid_att = abs(v0 + d2_1 * v1)**2 / 2.0
        fid_exact = 2.0 / (N**2 * math.sin(math.pi / (2 * N))**2)
        assert abs(fid_att - fid_exact) < 1e-13
        if N == 2:
            assert abs(fid_exact - 1.0) < 1e-14
        else:
            assert fid_exact < 1.0 - 1e-12
            lb2 = 1.0 - math.sqrt(2.0) / (N * math.sin(math.pi / (2 * N)))
            assert lb2 > 0.05

    # Theorem 4(b) pure-stdlib replay on C^3 including zero-amplitude and equal-amplitude edge cases
    F3 = [[cmath.exp(-2j * math.pi * j * k / 3) / math.sqrt(3) for k in range(3)] for j in range(3)]
    F3H = adj_c(F3)
    rng = random.Random(20261207)
    states3 = [
        [1 + 0j, 0j, 0j],
        [0j, 1 + 0j, 0j],
        [0j, 0j, 1j],
        [1 / math.sqrt(2), 1 / math.sqrt(2), 0j],
        [1 / math.sqrt(2), -1j / math.sqrt(2), 0j],
        [0j, 1 / math.sqrt(2), 1 / math.sqrt(2)],
        [1 / math.sqrt(3), 1 / math.sqrt(3), 1 / math.sqrt(3)],
        [1 / math.sqrt(3), 1j / math.sqrt(3), -1 / math.sqrt(3)],
        [1e-12, 1.0 / math.sqrt(1 + 1e-24), 0j],
    ]
    for _ in range(1000):
        v = [complex(rng.gauss(0, 1), rng.gauss(0, 1)) for _ in range(3)]
        nrm = math.sqrt(sum(abs(z)**2 for z in v))
        states3.append([z / nrm for z in v])
    max_err3 = 0.0
    for psi in states3:
        a = [abs(z) for z in psi]
        d3 = [psi[k] / a[k] if a[k] > 0 else 1.0 + 0j for k in range(3)]
        for z in d3:
            assert abs(abs(z) - 1.0) < 1e-13
        w = matvec_c(F3H, [d3[k].conjugate() * psi[k] for k in range(3)])
        x, y = abs(w[0]), abs(w[1])
        assert abs(y - abs(w[2])) < 1e-13
        assert 2 * x > y - 1e-13
        al = math.acos(max(-1.0, min(1.0, -y / (2 * x))))
        v_t = [x + 0j, y * cmath.exp(1j * al), y * cmath.exp(1j * al)]
        d2 = [w[k] / v_t[k] if abs(v_t[k]) > 1e-15 else 1.0 + 0j for k in range(3)]
        for z in d2:
            assert abs(abs(z) - 1.0) < 1e-13
        u = matvec_c(F3H, [d2[k].conjugate() * w[k] for k in range(3)])
        for z in u:
            assert abs(abs(z) - 1 / math.sqrt(3)) < 1e-12
        d1 = [math.sqrt(3) * z for z in u]
        st = matvec_c(F3, [1 + 0j, 0j, 0j])
        st = [d1[k] * st[k] for k in range(3)]
        st = matvec_c(F3, st)
        st = [d2[k] * st[k] for k in range(3)]
        st = matvec_c(F3, st)
        st = [d3[k] * st[k] for k in range(3)]
        err = vec_diff(st, psi)
        assert err < 1e-12, f"Theorem 4(b) error too large: {err}"
        max_err3 = max(max_err3, err)
    print(f"  N=2..50 2-DFT ceiling + {len(states3)} C^3 states (max err = {max_err3:.2e}) confirmed.")


# ============================================================
# CHECK 5: Theorem 5 — Exact 3-DFT pure-state preparation in C^4
# ============================================================
def synth_n4_3dft(psi, omit_sign_flip=False):
    F4 = [[cmath.exp(-2j * math.pi * j * k / 4) / 2.0 for k in range(4)] for j in range(4)]
    F4H = adj_c(F4)
    signs = [1.0, 1.0, 1.0, 1.0] if omit_sign_flip else [1.0, 1.0, -1.0, -1.0]
    a = [abs(z) for z in psi]
    d3 = [(psi[k] / a[k]) * signs[k] if a[k] > 0 else 1.0 + 0j for k in range(4)]
    for z in d3:
        assert abs(abs(z) - 1.0) < 1e-13
    w = matvec_c(F4H, [d3[k].conjugate() * psi[k] for k in range(4)])
    r0, r2, y = abs(w[0]), abs(w[2]), abs(w[1])
    assert abs(y - abs(w[3])) < 1e-13
    if not omit_sign_flip:
        assert y >= 0.5 - 1e-13
    ratio = -(r0 * r2) / (y * y)
    if abs(ratio) > 1.0 + 1e-12:
        raise ValueError(f"ratio out of [-1, 1]: {ratio}")
    eta = 0.5 * math.acos(max(-1.0, min(1.0, ratio)))
    v_t = [r0 + 0j, 1j * y * cmath.exp(1j * eta), r2 + 0j, 1j * y * cmath.exp(-1j * eta)]
    d2 = [w[k] / v_t[k] if abs(v_t[k]) > 1e-15 else 1.0 + 0j for k in range(4)]
    for z in d2:
        assert abs(abs(z) - 1.0) < 1e-13
    u = matvec_c(F4H, [d2[k].conjugate() * w[k] for k in range(4)])
    for z in u:
        assert abs(abs(z) - 0.5) < 1e-12
    d1 = [2.0 * z for z in u]
    st = matvec_c(F4, [1 + 0j, 0j, 0j, 0j])
    st = [d1[k] * st[k] for k in range(4)]
    st = matvec_c(F4, st)
    st = [d2[k] * st[k] for k in range(4)]
    st = matvec_c(F4, st)
    st = [d3[k] * st[k] for k in range(4)]
    return vec_diff(st, psi)


def check_5():
    print("[5/6] Checking Theorem 5 (N=4 3-DFT pure-state universality incl. zero amplitudes)...")
    rng = random.Random(20261207)
    states4 = []
    for k in range(4):
        v = [0j] * 4
        v[k] = 1.0 + 0j
        states4.append(v)
    for i in range(4):
        for j in range(i + 1, 4):
            for ph in [1.0, -1.0, 1j, -1j, cmath.exp(1j * 0.9)]:
                v = [0j] * 4
                v[i] = 1 / math.sqrt(2)
                v[j] = ph / math.sqrt(2)
                states4.append(v)
    states4.extend([
        [0.5 + 0j] * 4,
        [0.5, -0.5, 0.5, -0.5],
        [0.5, 0.5j, -0.5, -0.5j],
        [1 / math.sqrt(3), 1 / math.sqrt(3), 1 / math.sqrt(3), 0j],
        [0j, 1 / math.sqrt(3), 1 / math.sqrt(3), 1 / math.sqrt(3)],
    ])
    for _ in range(1000):
        v = [complex(rng.gauss(0, 1), rng.gauss(0, 1)) for _ in range(4)]
        nrm = math.sqrt(sum(abs(z)**2 for z in v))
        states4.append([z / nrm for z in v])
    max_err4 = 0.0
    for psi in states4:
        err = synth_n4_3dft(psi)
        assert err < 1e-12, f"Theorem 5 error too large: {err}"
        max_err4 = max(max_err4, err)
    print(f"  {len(states4)} C^4 states confirmed (max ||psi_rec - psi||_2 = {max_err4:.2e}).")


# ============================================================
# CHECK 6: Independent Adversarial Tamper Tests
# ============================================================
def check_6():
    print("[6/6] Running five independent adversarial tamper checks...")
    # Tamper A: L = N factors at N = 5, 6 must drop rank below N^2
    for N in [5, 6]:
        rk = verify_thm1_mod_p(N, 1000003, num_factors=N)
        assert rk < N * N, f"Tamper A failed at N={N}"
    print("  Tamper A caught: L=N factors at N=5,6 drop rank below N^2.")

    # Tamper B: Unitary L = 4 masks at N = 4 has real Jacobian rank 13 < 16
    N, L = 4, 4
    F = [[cmath.exp(-2j * math.pi * j * k / N) / math.sqrt(N) for k in range(N)] for j in range(N)]
    Ds = [[cmath.exp(1j * math.sin(1.3 * (k + 1) + 2.7 * (j + 1)**2)) for j in range(N)] for k in range(L)]
    A = [[1.0 + 0j if i == j else 0j for j in range(N)] for i in range(N)]
    cols = []
    for k in range(L - 1, -1, -1):
        A_adj = adj_c(A)
        for r in range(N):
            vec = [(1j * A[i][r] * A_adj[r][i]).imag for i in range(N)]
            for i in range(N):
                for j in range(i + 1, N):
                    val = 1j * A[i][r] * A_adj[r][j]
                    vec.extend([val.real, val.imag])
            cols.append(vec)
        if k > 0:
            Dk = [[Ds[k][i] if i == j else 0j for j in range(N)] for i in range(N)]
            A = matmul_c(matmul_c(A, Dk), F)
    mat = [[cols[j][i] for j in range(len(cols))] for i in range(N * N)]
    rk_u = rank_real_gaussian(mat, tol=1e-7)
    assert rk_u == 13 < 16, f"Tamper B failed: got {rk_u}"
    print(f"  Tamper B caught: unitary L=4 masks at N=4 has real rank {rk_u}/16 < 16.")

    # Tamper C: Wrong sign in z2 formula breaks circulant unitarity
    z1 = 1.7 * cmath.exp(0.4j)
    z2_bad = (z1.conjugate() + z1 * z1) / (abs(z1)**2 - 1.0)
    u0 = 1.0 / math.sqrt(1.0 + abs(z1)**2 + abs(z2_bad)**2)
    C_bad = [[u0, u0 * z1, u0 * z2_bad], [u0 * z2_bad, u0, u0 * z1], [u0 * z1, u0 * z2_bad, u0]]
    I3 = [[1 + 0j if i == j else 0j for j in range(3)] for i in range(3)]
    assert frob_diff(matmul_c(C_bad, adj_c(C_bad)), I3) > 0.5
    print("  Tamper C caught: wrong sign in z2 breaks circulant unitarity.")

    # Tamper D: Omitting (-a2, -a3) half-period sign flip in Theorem 5 fails on (|0>+|2>)/sqrt(2)
    caught_d = False
    try:
        synth_n4_3dft([1 / math.sqrt(2), 0j, 1 / math.sqrt(2), 0j], omit_sign_flip=True)
    except (ValueError, ZeroDivisionError, AssertionError):
        caught_d = True
    assert caught_d, "Tamper D failed: omitting sign flip should fail on (|0>+|2>)/sqrt(2)"
    print("  Tamper D caught: omitting (-a2, -a3) sign flip in Theorem 5 fails on (|0>+|2>)/sqrt(2).")

    # Tamper E: Corrupting alpha_star in Theorem 4(a) breaks explicit D2 alignment and fidelity attainment
    N_t = 5
    alpha_bad = -math.pi / 2 + math.pi / N_t
    v0_bad = sum(cmath.exp(1j * (alpha_bad + math.pi * j / N_t)) for j in range(N_t)) / N_t
    v1_bad = sum(cmath.exp(-2j * math.pi * j / N_t) * cmath.exp(1j * (alpha_bad + math.pi * j / N_t)) for j in range(N_t)) / N_t
    d2_1_bad = cmath.exp(-2j * alpha_bad)
    fid_bad = abs(v0_bad + d2_1_bad * v1_bad)**2 / 2.0
    fid_exact_5 = 2.0 / (N_t**2 * math.sin(math.pi / (2 * N_t))**2)
    assert abs(v0_bad.imag) > 0.1 and abs(fid_bad - fid_exact_5) > 0.05
    print(f"  Tamper E caught: corrupted alpha_star at N={N_t} gives Im(v0)={v0_bad.imag:.3f} and fid={fid_bad:.4f} != {fid_exact_5:.4f}.")


if __name__ == "__main__":
    t0 = time.perf_counter()
    check_1()
    check_2()
    check_3()
    check_4()
    check_5()
    check_6()
    dt = time.perf_counter() - t0
    print(f"\nALL 6 PURE-STDLIB VERIFICATION SUITES + 5 ADVERSARIAL TAMPER CHECKS COMPLETED ({dt:.2f}s).")
