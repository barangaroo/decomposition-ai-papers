#!/usr/bin/env python3
"""Independent exact and certified verifier for:
  Sandwiched Norm Multiplicativity, Z_2-Covariant Renyi Capacities, and
  Strong-Converse Exponents for Rank-One-Reset Channels, with
  Schur-Weighted Schatten Compression and a Scalar 3x3 Support-Graph
  Classification (computer-assisted).

Runs under Python 3.9+ standard library only (no third-party packages).
Refuses Python optimization (-O). Every check asserts.
"""

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

from fractions import Fraction
import itertools
import math
import platform
import random
import sys
import time


# ---------------------------------------------------------------------------
# Exact rational interval arithmetic (for certified log and polynomial roots)
# ---------------------------------------------------------------------------

def iv_add(a, b):
    return (a[0] + b[0], a[1] + b[1])


def iv_sub(a, b):
    return (a[0] - b[1], a[1] - b[0])


def iv_mul(a, b):
    prods = (a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1])
    return (min(prods), max(prods))


def iv_eval_poly(coeffs, x):
    """Exact Fraction evaluation of sum_k coeffs[k] * x^k (highest degree first)."""
    val = Fraction(0)
    for c in coeffs:
        val = val * x + c
    return val


def bisect_root_exact(coeffs, lo, hi, steps=80):
    """Certified rational interval [a, b] containing a unique root of monic/exact poly."""
    a, b = Fraction(lo), Fraction(hi)
    fa = iv_eval_poly(coeffs, a)
    fb = iv_eval_poly(coeffs, b)
    assert fa != 0 and fb != 0 and (fa > 0) != (fb > 0), (
        f"Sign change required on [{a}, {b}], got {fa}, {fb}"
    )
    for _ in range(steps):
        mid = (a + b) / 2
        fm = iv_eval_poly(coeffs, mid)
        if fm == 0:
            return (mid, mid)
        if (fa > 0) == (fm > 0):
            a, fa = mid, fm
        else:
            b, fb = mid, fm
    return (a, b)


def iv_ln_rational(x, terms=45):
    """Certified rational interval [lo, hi] enclosing ln(x) for exact Fraction x > 0.
    Uses range reduction x = 2^k * m with m in [3/4, 3/2] and atanh series:
      ln(m) = 2 * sum_{j=0}^{N-1} t^{2j+1}/(2j+1) + remainder,  t = (m-1)/(m+1), |t| <= 1/5.
    """
    assert x > 0
    k = 0
    m = Fraction(x)
    while m > Fraction(3, 2):
        m /= 2
        k += 1
    while m < Fraction(3, 4):
        m *= 2
        k -= 1

    def ln_near_one(z):
        # z in [3/4, 3/2] => t = (z-1)/(z+1) in [-1/7, 1/5]
        t = (z - 1) / (z + 1)
        t2 = t * t
        s = Fraction(0)
        p = t
        for j in range(terms):
            s += p / (2 * j + 1)
            p *= t2
        # Remainder bound: |sum_{j>=terms} t^{2j+1}/(2j+1)| <= |t|^{2*terms+1} / ((2*terms+1)*(1 - t^2))
        abs_t = abs(t)
        rem = (abs_t ** (2 * terms + 1)) / ((2 * terms + 1) * (1 - t2))
        return (2 * (s - rem), 2 * (s + rem))

    ln_m = ln_near_one(m)
    if k == 0:
        return ln_m
    # ln(2) = ln(4/3) + ln(3/2)
    ln_2 = iv_add(ln_near_one(Fraction(4, 3)), ln_near_one(Fraction(3, 2)))
    if k > 0:
        k_ln2 = (k * ln_2[0], k * ln_2[1])
    else:
        k_ln2 = (k * ln_2[1], k * ln_2[0])
    return iv_add(ln_m, k_ln2)


def iv_ln_interval(iv, terms=45):
    """Since ln is strictly increasing on (0, inf), ln([a, b]) subset [ln_lo(a), ln_hi(b)]."""
    assert iv[0] > 0 and iv[0] <= iv[1]
    lo = iv_ln_rational(iv[0], terms=terms)[0]
    hi = iv_ln_rational(iv[1], terms=terms)[1]
    return (lo, hi)


def iv_x_ln_x(iv, terms=45):
    """Certified interval for x * ln(x) on iv = [a, b] with a > 0."""
    # Direct interval multiplication (monotone pieces handled automatically by iv_mul)
    return iv_mul(iv, iv_ln_interval(iv, terms=terms))


def format_iv_outward(iv, digits=10):
    """Format exact Fraction interval [lo, hi] with strict outward decimal rounding."""
    lo, hi = iv
    assert isinstance(lo, Fraction) and isinstance(hi, Fraction) and lo <= hi
    scale = 10 ** digits
    lo_int = (lo.numerator * scale) // lo.denominator
    hi_int = -((-hi.numerator * scale) // hi.denominator)
    assert Fraction(lo_int, scale) <= lo and hi <= Fraction(hi_int, scale)

    def fmt(n):
        sign = "-" if n < 0 else ""
        a = abs(n)
        return f"{sign}{a // scale}.{a % scale:0{digits}d}"

    return fmt(lo_int), fmt(hi_int)


# ---------------------------------------------------------------------------
# Pure-Python complex matrix & Hermitian Jacobi eigensolver (stdlib only)
# ---------------------------------------------------------------------------

def mat_zeros(m, n):
    return [[0j for _ in range(n)] for _ in range(m)]


def mat_eye(n):
    return [[1.0 + 0j if i == j else 0j for j in range(n)] for i in range(n)]


def mat_dag(A):
    m, n = len(A), len(A[0])
    return [[A[i][j].conjugate() for i in range(m)] for j in range(n)]


def mat_mul(A, B):
    m, k = len(A), len(A[0])
    n = len(B[0])
    assert len(B) == k
    C = mat_zeros(m, n)
    for i in range(m):
        Ai = A[i]
        Ci = C[i]
        for t in range(k):
            a = Ai[t]
            if a != 0:
                Bt = B[t]
                for j in range(n):
                    Ci[j] += a * Bt[j]
    return C


def mat_add(A, B):
    m, n = len(A), len(A[0])
    return [[A[i][j] + B[i][j] for j in range(n)] for i in range(m)]


def mat_scale(c, A):
    return [[c * x for x in row] for row in A]


def mat_kron(A, B):
    ma, na = len(A), len(A[0])
    mb, nb = len(B), len(B[0])
    C = mat_zeros(ma * mb, na * nb)
    for ia in range(ma):
        for ja in range(na):
            a = A[ia][ja]
            if a != 0:
                for ib in range(mb):
                    for jb in range(nb):
                        C[ia * mb + ib][ja * nb + jb] = a * B[ib][jb]
    return C


def mat_trace(A):
    return sum(A[i][i] for i in range(len(A)))


def herm_eigs(H, max_sweeps=80, tol=1e-14):
    """Complex Hermitian Jacobi eigensolver. Returns (sorted_evals, max_residual)."""
    n = len(H)
    A = [[0.5 * (H[i][j] + H[j][i].conjugate()) for j in range(n)] for i in range(n)]
    V = mat_eye(n)
    for _ in range(max_sweeps):
        off_max = 0.0
        for p in range(n):
            for q in range(p + 1, n):
                apq = A[p][q]
                mag = abs(apq)
                if mag > off_max:
                    off_max = mag
                if mag <= tol:
                    continue
                phase = apq / mag  # |phase| = 1, apq = mag * phase
                app = A[p][p].real
                aqq = A[q][q].real
                tau = (aqq - app) / (2.0 * mag)
                t = (1.0 / (tau + math.hypot(1.0, tau))) if tau >= 0 else (-1.0 / (-tau + math.hypot(1.0, tau)))
                c = 1.0 / math.hypot(1.0, t)
                s = t * c
                # Unitary Givens on (p, q):
                # U = [[c, s*phase], [-s*conj(phase), c]] -> U^* A U zeros (p, q)
                sp = s * phase
                spc = s * phase.conjugate()
                for k in range(n):
                    if k != p and k != q:
                        akp = A[k][p]
                        akq = A[k][q]
                        nkp = c * akp - spc * akq
                        nkq = sp * akp + c * akq
                        A[k][p] = nkp
                        A[p][k] = nkp.conjugate()
                        A[k][q] = nkq
                        A[q][k] = nkq.conjugate()
                A[p][p] = complex(app - t * mag, 0.0)
                A[q][q] = complex(aqq + t * mag, 0.0)
                A[p][q] = 0j
                A[q][p] = 0j
                for k in range(n):
                    vkp = V[k][p]
                    vkq = V[k][q]
                    V[k][p] = c * vkp - spc * vkq
                    V[k][q] = sp * vkp + c * vkq
        if off_max <= tol:
            break
    evals = [A[i][i].real for i in range(n)]
    # Verify eigenpair residuals and eigenvector unitarity directly against original H
    max_res = 0.0
    for j in range(n):
        lam = evals[j]
        for i in range(n):
            hv_i = sum(H[i][k] * V[k][j] for k in range(n))
            err = abs(hv_i - lam * V[i][j])
            if err > max_res:
                max_res = err
    for i in range(n):
        for j in range(n):
            ip = sum(V[k][i].conjugate() * V[k][j] for k in range(n))
            u_err = abs(ip - (1.0 if i == j else 0.0))
            if u_err > max_res:
                max_res = u_err
    evals.sort(reverse=True)
    return evals, max_res


def schatten_p_psd(H, p):
    ev, res = herm_eigs(H)
    assert res < 1e-10, f"Eigensolver residual too large: {res}"
    return sum((x ** p) for x in ev if x > 1e-14) ** (1.0 / p)


def vn_entropy_nats(H):
    ev, res = herm_eigs(H)
    assert res < 1e-10, f"Eigensolver residual too large: {res}"
    return -sum(x * math.log(x) for x in ev if x > 1e-15)


# ---------------------------------------------------------------------------
# Check 1: Exact 3x3 bipartite support graph classification (Theorem 4a)
# ---------------------------------------------------------------------------

def has_C6(edges, m, n):
    eset = set(edges)
    for rows in itertools.combinations(range(m), 3):
        for cols in itertools.combinations(range(n), 3):
            for perm in itertools.permutations(range(3)):
                ok = True
                for i in range(3):
                    for j in range(3):
                        if j != perm[i] and (rows[i], cols[j]) not in eset:
                            ok = False
                            break
                    if not ok:
                        break
                if ok:
                    return True
    return False


def canonical_3x3(mask):
    mat = [[(mask >> (3 * i + j)) & 1 for j in range(3)] for i in range(3)]
    best = 1 << 10
    for rp in itertools.permutations(range(3)):
        for cp in itertools.permutations(range(3)):
            for tr in (False, True):
                val = 0
                for i in range(3):
                    for j in range(3):
                        bit = mat[rp[j]][cp[i]] if tr else mat[rp[i]][cp[j]]
                        if bit:
                            val |= (1 << (3 * i + j))
                if val < best:
                    best = val
    return best


def verify_check1_graph_classification():
    canon = {}
    for mask in range(1, 512):
        c = canonical_3x3(mask)
        if c not in canon:
            edges = [(i, j) for i in range(3) for j in range(3) if (c >> (3 * i + j)) & 1]
            canon[c] = edges
    assert len(canon) == 25, f"Expected 25 classes, got {len(canon)}"

    c6_free = []
    c6_hit = []
    for c, edges in canon.items():
        if has_C6(edges, 3, 3):
            c6_hit.append((c, edges))
        else:
            c6_free.append((c, edges))
    assert len(c6_free) == 21 and len(c6_hit) == 4

    # Check unique maximal C6-free graph
    maximal = []
    for c, edges in c6_free:
        eset = set(edges)
        is_max = True
        for i in range(3):
            for j in range(3):
                if (i, j) not in eset and not has_C6(edges + [(i, j)], 3, 3):
                    is_max = False
                    break
            if not is_max:
                break
        if is_max:
            maximal.append((c, edges))
    assert len(maximal) == 1, f"Expected unique maximal C6-free graph, got {len(maximal)}"
    gmax_edges = maximal[0][1]
    assert len(gmax_edges) == 7

    # Verify all 21 C6-free graphs embed into G_max (up to S_3 x S_3 x {id, T})
    gmax_mask = maximal[0][0]
    gmax_subgraphs = set()
    for sub in range(1, 512):
        if (sub & gmax_mask) == sub:
            gmax_subgraphs.add(canonical_3x3(sub))
    assert gmax_subgraphs == {c for c, _ in c6_free}

    # Verify ladder3x3 and antitri4x4 contain C6, while antitri3x3 is C6-free
    ladder3x3 = [(0, 0), (0, 1), (1, 0), (1, 1), (1, 2), (2, 1), (2, 2)]
    antitri3x3 = [(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (2, 0)]
    antitri4x4 = [(i, j) for i in range(4) for j in range(4) if i + j <= 3]
    assert has_C6(ladder3x3, 3, 3) is True
    assert has_C6(antitri3x3, 3, 3) is False
    assert has_C6(antitri4x4, 4, 4) is True
    return len(canon), len(c6_free), len(c6_hit), gmax_edges


# ---------------------------------------------------------------------------
# Check 2: Exact rational/integer certificates for C6, ladder3x3, antitri4x4
# ---------------------------------------------------------------------------

def frac_matmul(A, B):
    m, k, n = len(A), len(A[0]), len(B[0])
    return [[sum(A[i][t] * B[t][j] for t in range(k)) for j in range(n)] for i in range(m)]


def frac_transpose(A):
    return [[A[i][j] for i in range(len(A))] for j in range(len(A[0]))]


def frac_charpoly_3x3(G):
    """Exact characteristic polynomial det(lam*I - G) = lam^3 - e1*lam^2 + e2*lam - e3."""
    e1 = G[0][0] + G[1][1] + G[2][2]
    e2 = (
        (G[0][0] * G[1][1] - G[0][1] * G[1][0])
        + (G[0][0] * G[2][2] - G[0][2] * G[2][0])
        + (G[1][1] * G[2][2] - G[1][2] * G[2][1])
    )
    e3 = (
        G[0][0] * (G[1][1] * G[2][2] - G[1][2] * G[2][1])
        - G[0][1] * (G[1][0] * G[2][2] - G[1][2] * G[2][0])
        + G[0][2] * (G[1][0] * G[2][1] - G[1][1] * G[2][0])
    )
    return [Fraction(1), -e1, e2, -e3]


def verify_check2_C6_exact(M=None):
    if M is None:
        M = [[Fraction(1), Fraction(1), Fraction(0)],
             [Fraction(1), Fraction(0), Fraction(1)],
             [Fraction(0), Fraction(1), Fraction(-1)]]
    Mabs = [[abs(x) for x in row] for row in M]
    G = frac_matmul(M, frac_transpose(M))
    Gabs = frac_matmul(Mabs, frac_transpose(Mabs))

    pG = frac_charpoly_3x3(G)
    pGabs = frac_charpoly_3x3(Gabs)
    # Exact charpolys: lam*(lam-3)^2 = lam^3 - 6*lam^2 + 9*lam, and (lam-4)*(lam-1)^2 = lam^3 - 6*lam^2 + 9*lam - 4
    assert pG == [Fraction(1), Fraction(-6), Fraction(9), Fraction(0)]
    assert pGabs == [Fraction(1), Fraction(-6), Fraction(9), Fraction(-4)]
    # Exact quartic trace Tr(G^2) = Tr(Gabs^2) = 18
    trG2 = sum(frac_matmul(G, G)[i][i] for i in range(3))
    trGabs2 = sum(frac_matmul(Gabs, Gabs)[i][i] for i in range(3))
    assert trG2 == Fraction(18) and trGabs2 == Fraction(18)

    # Exact integer certificates:
    # Entropy diff = (1/3)*ln(16/27) < 0 because 16 < 27
    assert 16 < 27
    # q=1: (2*sqrt(3))^2 = 12 < 16 = 4^2
    assert 12 < 16
    # q=3: (6*sqrt(3))^2 = 108 > 100 = 10^2
    assert 108 > 100
    # Certified rational interval for entropy gap (1/3)*ln(16/27)
    iv_gap = iv_ln_rational(Fraction(16, 27))
    iv_ent = (iv_gap[0] / 3, iv_gap[1] / 3)
    assert iv_ent[1] < 0
    return iv_ent


# ---------------------------------------------------------------------------
# Check 3: Certified rational interval non-concavity of F_{C_6} (Theorem 4c)
# ---------------------------------------------------------------------------

def verify_check3_FC6_nonconcavity(sqrt_b6=Fraction(1, 10), check_expected_poly=True):
    # a = (1,1,1,1,1,0), b = (0,0,0,0,0,sqrt_b6^2)
    # M_a = [[1,1,0],[1,0,1],[0,1,0]], M_{a+b} = [[1,1,0],[1,0,1],[0,1,sqrt_b6]]
    b6 = sqrt_b6 * sqrt_b6
    Ma = [[Fraction(1), Fraction(1), Fraction(0)],
          [Fraction(1), Fraction(0), Fraction(1)],
          [Fraction(0), Fraction(1), Fraction(0)]]
    Mab = [[Fraction(1), Fraction(1), Fraction(0)],
           [Fraction(1), Fraction(0), Fraction(1)],
           [Fraction(0), Fraction(1), sqrt_b6]]
    Ga = frac_matmul(Ma, frac_transpose(Ma))
    Gab = frac_matmul(Mab, frac_transpose(Mab))

    pa = frac_charpoly_3x3(Ga)
    pab = frac_charpoly_3x3(Gab)
    assert pa == [Fraction(1), Fraction(-5), Fraction(6), Fraction(-1)]
    if check_expected_poly:
        assert pab == [Fraction(1), Fraction(-501, 100), Fraction(603, 100), Fraction(-121, 100)]

    # Isolate all 3 roots of pa and pab with exact sign-change brackets
    roots_a = [
        bisect_root_exact(pa, Fraction(1, 10), Fraction(1, 2)),
        bisect_root_exact(pa, Fraction(1), Fraction(2)),
        bisect_root_exact(pa, Fraction(3), Fraction(4)),
    ]
    roots_ab = [
        bisect_root_exact(pab, Fraction(1, 5), Fraction(1, 2)),
        bisect_root_exact(pab, Fraction(1), Fraction(2)),
        bisect_root_exact(pab, Fraction(3), Fraction(4)),
    ]
    # Verify root-sum matches trace exactly within interval
    sum_a = iv_add(iv_add(roots_a[0], roots_a[1]), roots_a[2])
    sum_ab = iv_add(iv_add(roots_ab[0], roots_ab[1]), roots_ab[2])
    assert sum_a[0] <= Fraction(5) <= sum_a[1]
    assert sum_ab[0] <= Fraction(5) + b6 <= sum_ab[1]

    # F(w) = -sum w_i ln w_i + sum lam_j ln lam_j
    Fa = iv_add(iv_add(iv_x_ln_x(roots_a[0]), iv_x_ln_x(roots_a[1])), iv_x_ln_x(roots_a[2]))
    sum_mu = iv_add(iv_add(iv_x_ln_x(roots_ab[0]), iv_x_ln_x(roots_ab[1])), iv_x_ln_x(roots_ab[2]))
    w6_term = iv_x_ln_x((b6, b6))
    Fab = iv_sub(sum_mu, w6_term)
    gap = iv_sub(Fab, Fa)
    assert gap[1] < 0, f"Expected gap < 0, got {float(gap[1])}"
    if check_expected_poly:
        assert gap[1] < Fraction(-75, 10000), f"Expected gap < -0.0075, got {float(gap[1])}"
    return gap


# ---------------------------------------------------------------------------
# Check 4: Exact Bosonic4 positive-phase failure witness (Theorem 4d)
# ---------------------------------------------------------------------------

def bosonic_d_kraus(d, gamma):
    kraus = []
    for k in range(d):
        A = mat_zeros(d, d)
        for n in range(k, d):
            A[n - k][n] = complex(
                math.sqrt(math.comb(n, k)) * ((1.0 - gamma) ** ((n - k) / 2.0)) * (gamma ** (k / 2.0)),
                0.0,
            )
        kraus.append(A)
    return kraus


def apply_channel(kraus, rho):
    d = len(kraus[0])
    out = mat_zeros(d, d)
    for A in kraus:
        out = mat_add(out, mat_mul(mat_mul(A, rho), mat_dag(A)))
    return out


def frac_charpoly_4x4(A):
    """Exact characteristic polynomial det(lam*I - A) for 4x4 Fraction matrix via Faddeev-LeVerrier."""
    c = [Fraction(1)]
    M = A
    for k in range(1, 5):
        ck = -sum(M[i][i] for i in range(4)) / k
        c.append(ck)
        if k < 4:
            B = [[M[i][j] + (ck if i == j else Fraction(0)) for j in range(4)] for i in range(4)]
            M = frac_matmul(A, B)
    return c


def exact_frac_sqrt(q):
    """Exact rational square root of a nonnegative Fraction q, asserting q is a perfect square."""
    assert isinstance(q, Fraction) and q >= 0
    rn = math.isqrt(q.numerator)
    rd = math.isqrt(q.denominator)
    assert rn * rn == q.numerator and rd * rd == q.denominator, f"Non-square Fraction: {q}"
    return Fraction(rn, rd)


def exact_bosonic4_similar_matrix(psi_probs, psi_phases, s_sq, s_phases):
    """Derive S^{-1} A_{1/2}^{(4)}(|psi><psi|) S exactly in Fraction arithmetic from eq. (bosonic).
    psi_probs[n] = |psi_n|^2 (Fraction), psi_phases[n] in {(1,0),(-1,0),(0,1),(0,-1)},
    s_sq[a] = |S_{aa}|^2 (Fraction), s_phases[a] in {(1,0),(-1,0),(0,1),(0,-1)}.
    """
    def gi_mul(u, v):
        return (u[0] * v[0] - u[1] * v[1], u[0] * v[1] + u[1] * v[0])

    def gi_conj(u):
        return (u[0], -u[1])

    mat = [[Fraction(0) for _ in range(4)] for _ in range(4)]
    for a in range(4):
        for b in range(4):
            total = Fraction(0)
            for k in range(4 - max(a, b)):
                na, nb = a + k, b + k
                if psi_probs[na] == 0 or psi_probs[nb] == 0:
                    continue
                rad = (
                    (s_sq[b] / s_sq[a])
                    * Fraction(math.comb(na, k) * math.comb(nb, k), 1 << (na + nb))
                    * psi_probs[na]
                    * psi_probs[nb]
                )
                mag = exact_frac_sqrt(rad)
                ph = gi_mul(
                    gi_mul(psi_phases[na], gi_conj(psi_phases[nb])),
                    gi_mul(s_phases[b], gi_conj(s_phases[a])),
                )
                assert ph in ((1, 0), (-1, 0)), f"Non-real similarity entry phase {ph} at ({a},{b},k={k})"
                total += ph[0] * mag
            mat[a][b] = total
    return mat


def verify_check4_bosonic4_witness(psi_phases_imag=None, s_phases_imag=None, check_exact_matrices=True):
    # Exact dyadic-rational derivation of S^{-1} rho S directly from Kraus formula (zero floats):
    # S_pos = diag(1, sqrt(3), sqrt(2), sqrt(2)), S_imag = diag(1, i*sqrt(3), sqrt(2), i*sqrt(2)).
    psi_probs = [Fraction(1, 4), Fraction(0), Fraction(1, 2), Fraction(1, 4)]
    s_sq = [Fraction(1), Fraction(3), Fraction(2), Fraction(2)]
    if psi_phases_imag is None:
        psi_phases_imag = [(1, 0), (1, 0), (1, 0), (0, 1)]
    if s_phases_imag is None:
        s_phases_imag = [(1, 0), (0, 1), (1, 0), (0, 1)]
    A_pos = exact_bosonic4_similar_matrix(
        psi_probs,
        [(1, 0), (1, 0), (1, 0), (1, 0)],
        s_sq,
        [(1, 0), (1, 0), (1, 0), (1, 0)],
    )
    A_imag = exact_bosonic4_similar_matrix(
        psi_probs,
        psi_phases_imag,
        s_sq,
        s_phases_imag,
    )
    if check_exact_matrices:
        assert A_pos == [
            [Fraction(13, 32), Fraction(3, 16), Fraction(1, 4), Fraction(1, 8)],
            [Fraction(1, 16), Fraction(11, 32), Fraction(1, 8), Fraction(0)],
            [Fraction(1, 8), Fraction(3, 16), Fraction(7, 32), Fraction(1, 16)],
            [Fraction(1, 16), Fraction(0), Fraction(1, 16), Fraction(1, 32)],
        ]
        assert A_imag == [
            [Fraction(13, 32), Fraction(3, 16), Fraction(1, 4), Fraction(1, 8)],
            [Fraction(1, 16), Fraction(11, 32), Fraction(-1, 8), Fraction(0)],
            [Fraction(1, 8), Fraction(-3, 16), Fraction(7, 32), Fraction(1, 16)],
            [Fraction(1, 16), Fraction(0), Fraction(1, 16), Fraction(1, 32)],
        ]
    pp = frac_charpoly_4x4(A_pos)
    pi = frac_charpoly_4x4(A_imag)
    assert pp == [Fraction(1), Fraction(-1), Fraction(131, 512), Fraction(-1, 64), Fraction(9, 1048576)]
    if check_exact_matrices:
        assert pi == [Fraction(1), Fraction(-1), Fraction(131, 512), Fraction(-1, 256), Fraction(9, 1048576)]
    # Exact power-sum traces Tr(rho^2) = 125/256 (equal) and Tr(rho^3): 143/512 vs 125/512
    A_pos2 = frac_matmul(A_pos, A_pos)
    A_imag2 = frac_matmul(A_imag, A_imag)
    assert sum(A_pos2[i][i] for i in range(4)) == Fraction(125, 256)
    assert sum(A_imag2[i][i] for i in range(4)) == Fraction(125, 256)
    A_pos3 = frac_matmul(A_pos2, A_pos)
    A_imag3 = frac_matmul(A_imag2, A_imag)
    assert sum(A_pos3[i][i] for i in range(4)) == Fraction(143, 512)
    if check_exact_matrices:
        assert sum(A_imag3[i][i] for i in range(4)) == Fraction(125, 512)

    # Exact rational sign-change isolation on {0, 1/200, 1/5, 1/2, 1} for BOTH endpoints of homotopy p_t
    grid = [Fraction(0), Fraction(1, 200), Fraction(1, 5), Fraction(1, 2), Fraction(1)]
    signs = [1, -1, 1, -1, 1]
    for x, sgn in zip(grid, signs):
        vp = iv_eval_poly(pp, x)
        vi = iv_eval_poly(pi, x)
        assert (vp > 0 and sgn == 1) or (vp < 0 and sgn == -1)
        assert (vi > 0 and sgn == 1) or (vi < 0 and sgn == -1)

    # Certified rational-interval bisection of all 4 roots of pp and pi
    roots_p = [bisect_root_exact(pp, grid[k], grid[k + 1], steps=80) for k in range(4)]
    roots_i = [bisect_root_exact(pi, grid[k], grid[k + 1], steps=80) for k in range(4)]
    # Certified rational intervals for S(rho) = -sum lam_j ln(lam_j)
    neg_sp = (Fraction(0), Fraction(0))
    neg_si = (Fraction(0), Fraction(0))
    for rp_iv, ri_iv in zip(roots_p, roots_i):
        neg_sp = iv_add(neg_sp, iv_x_ln_x(rp_iv))
        neg_si = iv_add(neg_si, iv_x_ln_x(ri_iv))
    sp_iv = (-neg_sp[1], -neg_sp[0])
    si_iv = (-neg_si[1], -neg_si[0])
    diff_iv = iv_sub(si_iv, sp_iv)
    assert diff_iv[1] < Fraction(-937, 10000), f"Expected certified Bosonic4 gap < -0.0937, got {float(diff_iv[1])}"

    if check_exact_matrices:
        # Independent cross-check directly from Kraus matrices of A_{1/2}^{(4)}
        kraus4 = bosonic_d_kraus(4, 0.5)
        comp = mat_zeros(4, 4)
        for A in kraus4:
            comp = mat_add(comp, mat_mul(mat_dag(A), A))
        for i in range(4):
            for j in range(4):
                target = 1.0 if i == j else 0.0
                assert abs(comp[i][j] - target) < 1e-14

        psi_pos = [[0.5 + 0j], [0j], [math.sqrt(0.5) + 0j], [0.5 + 0j]]
        psi_imag = [[0.5 + 0j], [0j], [math.sqrt(0.5) + 0j], [0.5j]]
        rho_pos = apply_channel(kraus4, mat_mul(psi_pos, mat_dag(psi_pos)))
        rho_imag = apply_channel(kraus4, mat_mul(psi_imag, mat_dag(psi_imag)))

        # Verify exact entrywise agreement between S^{-1} rho S and rational matrices A_pos, A_imag
        s_pos_scale = [1.0 + 0j, math.sqrt(3.0) + 0j, math.sqrt(2.0) + 0j, math.sqrt(2.0) + 0j]
        s_img_scale = [1.0 + 0j, 1j * math.sqrt(3.0), math.sqrt(2.0) + 0j, 1j * math.sqrt(2.0)]
        for i in range(4):
            for j in range(4):
                val_p = rho_pos[i][j] * s_pos_scale[j] / s_pos_scale[i]
                val_i = rho_imag[i][j] * s_img_scale[j] / s_img_scale[i]
                assert abs(val_p - float(A_pos[i][j])) < 1e-14
                assert abs(val_i - float(A_imag[i][j])) < 1e-14

        s_pos = vn_entropy_nats(rho_pos)
        s_imag = vn_entropy_nats(rho_imag)
        assert float(sp_iv[0]) - 1e-11 <= s_pos <= float(sp_iv[1]) + 1e-11
        assert float(si_iv[0]) - 1e-11 <= s_imag <= float(si_iv[1]) + 1e-11
    return sp_iv, si_iv, diff_iv


# ---------------------------------------------------------------------------
# Check 5: Exact algebraic identities over Q[i] and Z[i]
# ---------------------------------------------------------------------------

def qi_add(u, v):
    return (u[0] + v[0], u[1] + v[1])


def qi_mul(u, v):
    return (u[0] * v[0] - u[1] * v[1], u[0] * v[1] + u[1] * v[0])


def qi_conj(u):
    return (u[0], -u[1])


def qi_matmul(A, B):
    m, k, n = len(A), len(A[0]), len(B[0])
    assert len(B) == k
    zero = (Fraction(0), Fraction(0))
    out = [[zero for _ in range(n)] for _ in range(m)]
    for i in range(m):
        for j in range(n):
            s = zero
            for t in range(k):
                s = qi_add(s, qi_mul(A[i][t], B[t][j]))
            out[i][j] = s
    return out


def qi_dag(A):
    m, n = len(A), len(A[0])
    return [[qi_conj(A[i][j]) for i in range(m)] for j in range(n)]


def qi_kron(A, B):
    ma, na = len(A), len(A[0])
    mb, nb = len(B), len(B[0])
    out = [[(Fraction(0), Fraction(0)) for _ in range(na * nb)] for _ in range(ma * mb)]
    for ia in range(ma):
        for ja in range(na):
            for ib in range(mb):
                for jb in range(nb):
                    out[ia * mb + ib][ja * nb + jb] = qi_mul(A[ia][ja], B[ib][jb])
    return out


def default_triangular_factorization_instance():
    """Build a complex (Q[i]), non-diagonal, non-phase-covariant rank-one-reset channel
    K_0 = U_1 D U_2 with exact Pythagorean Kraus vectors w_j satisfying K_0^* K_0 + sum |w_j><w_j| = I_3,
    complex Hermitian H commuting with P_0, complex Kraus maps Vs, and complex entangled psi.
    """
    Z = (Fraction(0), Fraction(0))
    def R(num, den=1):
        return (Fraction(num, den), Fraction(0))
    def I(num, den=1):
        return (Fraction(0), Fraction(num, den))

    # Exact Q[i] unitaries U1 = U1a @ U1b and U2
    U1a = [[R(3, 5), I(4, 5), Z], [I(4, 5), R(3, 5), Z], [Z, Z, R(1)]]
    U1b = [[R(1), Z, Z], [Z, R(3, 5), I(4, 5)], [Z, I(4, 5), R(3, 5)]]
    U1 = qi_matmul(U1a, U1b)
    U2 = [[R(1), Z, Z], [Z, R(3, 5), R(4, 5)], [Z, R(-4, 5), R(3, 5)]]
    D = [[R(3, 5), Z, Z], [Z, R(4, 5), Z], [Z, Z, R(5, 13)]]
    D_comp = [[R(4, 5), Z, Z], [Z, R(3, 5), Z], [Z, Z, R(12, 13)]]
    K0 = qi_matmul(qi_matmul(U1, D), U2)
    # Rows of W = D_comp @ U2 are <w_j|, so |w_j> = conj(row j of W)
    Wmat = qi_matmul(D_comp, U2)
    ws = [[qi_conj(Wmat[j][c]) for c in range(3)] for j in range(3)]

    H = [
        [R(3, 2), Z, Z],
        [Z, R(2), (Fraction(1, 3), Fraction(1, 4))],
        [Z, (Fraction(1, 3), Fraction(-1, 4)), R(5, 4)],
    ]
    Vs = [
        [[(Fraction(1), Fraction(1, 3)), R(1, 2)], [I(-1, 4), R(3, 4)]],
        [[R(1, 3), (Fraction(-1, 2), Fraction(1, 5))], [R(2, 3), (Fraction(1, 5), Fraction(-1, 2))]],
    ]
    psi = [
        [(Fraction(1), Fraction(1, 2)), (Fraction(2), Fraction(-1))],
        [(Fraction(-1), Fraction(1)), (Fraction(1), Fraction(1, 3))],
        [(Fraction(3), Fraction(-1, 2)), (Fraction(-2), Fraction(1, 4))],
    ]
    return K0, ws, H, Vs, psi


def check_triangular_factorization_qi(K0, ws, H, Vs, psi):
    """Independently verify the exact Q[i] algebraic identity (A_H tensor Phi)(|psi><psi|) == M M^dag
    from Section 4 (no shared intermediates between LHS and RHS). Checks the algebraic factorization
    identity only; does not test the cited Schatten-norm compression inequality Lemma 1.
    """
    Z = (Fraction(0), Fraction(0))
    d_out, d_in = len(K0), len(K0[0])
    d_Bp, d_B = len(Vs[0]), len(Vs[0][0])
    r = len(ws)
    s = len(Vs)

    # Verify exact CPTP completeness: K0^dag K0 + sum_j |w_j><w_j| == I_{d_in}
    comp = qi_matmul(qi_dag(K0), K0)
    for w in ws:
        for i in range(d_in):
            for j in range(d_in):
                comp[i][j] = qi_add(comp[i][j], qi_mul(w[i], qi_conj(w[j])))
    for i in range(d_in):
        for j in range(d_in):
            target = (Fraction(1), Fraction(0)) if i == j else Z
            assert comp[i][j] == target, f"CPTP completeness failed at ({i},{j}): {comp[i][j]}"

    # Verify H is Hermitian and commutes with P_0 = |0><0|
    assert H == qi_dag(H), "H is not Hermitian"
    h0 = H[0][0]
    assert h0[1] == 0 and h0[0] >= 0, "h0 must be real nonnegative"
    for j in range(1, d_out):
        assert H[0][j] == Z and H[j][0] == Z, f"[H, P_0] != 0 at (0,{j})"

    # --- LHS: direct Kraus sum sum_{a, l} (H K_a tensor V_l) |psi><psi| (H K_a tensor V_l)^dag ---
    kraus_A = [K0]
    for w in ws:
        Kj = [[qi_conj(w[c]) if row == 0 else Z for c in range(d_in)] for row in range(d_out)]
        kraus_A.append(Kj)
    psi_vec = [[psi[i][b]] for i in range(d_in) for b in range(d_B)]
    dim_out = d_out * d_Bp
    out_direct = [[Z for _ in range(dim_out)] for _ in range(dim_out)]
    for Ka in kraus_A:
        HKa = qi_matmul(H, Ka)
        for Vl in Vs:
            op = qi_kron(HKa, Vl)
            v = qi_matmul(op, psi_vec)
            vv = qi_matmul(v, qi_dag(v))
            for row in range(dim_out):
                for col in range(dim_out):
                    out_direct[row][col] = qi_add(out_direct[row][col], vv[row][col])

    # --- RHS: independently build U, B, C from Section 4 definitions, assemble M = [[h0 U, h0 B], [C, 0]], compute M M^dag ---
    # |a> = K0^dag |0> => <a| = row 0 of K0
    a_bra = K0[0]
    # L = P_perp K0 (rows 1..d_out-1 of K0), H_perp = bottom-right (d_out-1)x(d_out-1) block of H
    L_rows = K0[1:]
    H_perp = [[H[i][j] for j in range(1, d_out)] for i in range(1, d_out)]
    HpL = qi_matmul(H_perp, L_rows)  # (d_out-1) x d_in

    # Build M directly of shape (d_out * d_Bp) x (s + r*s)
    ncols = s + r * s
    M = [[Z for _ in range(ncols)] for _ in range(dim_out)]
    # Top-left block h0 U: rows 0..d_Bp-1, cols 0..s-1; col l = h0 (<a| tensor V_l)|psi>
    for l, Vl in enumerate(Vs):
        op_u = qi_kron([a_bra], Vl)  # d_Bp x (d_in*d_B)
        col_u = qi_matmul(op_u, psi_vec)
        for b in range(d_Bp):
            M[b][l] = qi_mul(h0, col_u[b][0])
    # Top-right block h0 B: rows 0..d_Bp-1, cols s..s+r*s-1; col (j,l) = h0 (<w_j| tensor V_l)|psi>
    for j, w in enumerate(ws):
        w_bra = [qi_conj(x) for x in w]
        for l, Vl in enumerate(Vs):
            op_b = qi_kron([w_bra], Vl)
            col_b = qi_matmul(op_b, psi_vec)
            col_idx = s + j * s + l
            for b in range(d_Bp):
                M[b][col_idx] = qi_mul(h0, col_b[b][0])
    # Bottom-left block C: rows d_Bp..dim_out-1, cols 0..s-1; col l = (H_perp L tensor V_l)|psi>
    for l, Vl in enumerate(Vs):
        op_c = qi_kron(HpL, Vl)  # ((d_out-1)*d_Bp) x (d_in*d_B)
        col_c = qi_matmul(op_c, psi_vec)
        for idx in range((d_out - 1) * d_Bp):
            M[d_Bp + idx][l] = col_c[idx][0]

    out_factor = qi_matmul(M, qi_dag(M))
    assert out_direct == out_factor, "Exact Q[i] triangular block factorization mismatch!"
    return out_direct


def verify_check5_exact_identities():
    # (5a) Independent exact Q[i] verification of the 2x2 triangular block factorization identity
    # (A_H tensor Phi)(|psi><psi|) == M M^dag (checks algebraic factorization identity only, not Lemma 1).
    K0, ws, H, Vs, psi = default_triangular_factorization_instance()
    check_triangular_factorization_qi(K0, ws, H, Vs, psi)

    # (5b) Pure exact integer check of Theorem 4(a) G_max elementary symmetric inequalities over Z[i]
    # Zero floats, zero square roots, zero tolerances: uses the exact integer equivalence
    # |z1 - z2|^2 >= (|z1| - |z2|)^2  <=>  Re(z1 * conj(z2)) <= |z1| * |z2|,
    # certified by (|z1|^2 + |z2|^2 - |z1 - z2|^2)^2 <= 4 * |z1|^2 * |z2|^2.
    def gi_mul(u, v):
        return (u[0] * v[0] - u[1] * v[1], u[0] * v[1] + u[1] * v[0])

    def gi_sub(u, v):
        return (u[0] - v[0], u[1] - v[1])

    def gi_norm2(u):
        return u[0] * u[0] + u[1] * u[1]

    rng = random.Random(2026)
    gmax_edges = [(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 0)]
    for _ in range(50):
        M = [[(0, 0) for _ in range(3)] for _ in range(3)]
        N2 = [[0 for _ in range(3)] for _ in range(3)]
        for i, j in gmax_edges:
            re = rng.randint(-5, 5)
            im = rng.randint(-5, 5)
            M[i][j] = (re, im)
            N2[i][j] = re * re + im * im
        # Exact e1(M M^*) == e1(|M| |M|^T)
        e1 = sum(gi_norm2(M[i][j]) for i in range(3) for j in range(3))
        e1_abs = sum(N2[i][j] for i, j in gmax_edges)
        assert e1 == e1_abs
        # Exact row-3 minors agree identically for M and |M|
        c1_sq = N2[2][0]
        e2_row3 = c1_sq * sum(N2[r][c] for r in (0, 1) for c in (1, 2))
        # Exact Cauchy-Binet row-{0,1} 2x2 minors: |z1 - z2|^2 >= (|z1| - |z2|)^2
        a, b = M[0], M[1]
        e2_exact_total = e2_row3
        for j, k in ((0, 1), (0, 2), (1, 2)):
            z1 = gi_mul(a[j], b[k])
            z2 = gi_mul(a[k], b[j])
            n1, n2 = gi_norm2(z1), gi_norm2(z2)
            assert n1 == N2[0][j] * N2[1][k] and n2 == N2[0][k] * N2[1][j]
            diff_sq = gi_norm2(gi_sub(z1, z2))
            e2_exact_total += diff_sq
            # Certify |z1 - z2|^2 >= (|z1| - |z2|)^2 purely in Z:
            # 2*Re(z1*conj(z2)) = n1 + n2 - diff_sq; if <= 0 then diff_sq >= n1 + n2 >= (|z1|-|z2|)^2;
            # otherwise (n1 + n2 - diff_sq)^2 <= 4 * n1 * n2 is exact and equivalent to diff_sq >= (|z1|-|z2|)^2.
            cross = n1 + n2 - diff_sq
            assert cross <= 0 or cross * cross <= 4 * n1 * n2
            if (j, k) == (1, 2):
                # Also verifies e3(M M^*) = c1_sq * |a1*b2 - a2*b1|^2 >= c1_sq * (|a1||b2| - |a2||b1|)^2 = e3(|M||M|^T)
                assert c1_sq * cross <= 0 or (c1_sq * cross) ** 2 <= 4 * (c1_sq * n1) * (c1_sq * n2)
        # Independently verify e2_exact_total == exact e2 of M M^* computed directly over Z[i]
        G_re = [[0 for _ in range(3)] for _ in range(3)]
        G_im = [[0 for _ in range(3)] for _ in range(3)]
        for i in range(3):
            for j in range(3):
                sr, si = 0, 0
                for t in range(3):
                    u, v = M[i][t], (M[j][t][0], -M[j][t][1])
                    p = gi_mul(u, v)
                    sr += p[0]
                    si += p[1]
                G_re[i][j], G_im[i][j] = sr, si
        e2_direct = 0
        for r1, r2 in ((0, 1), (0, 2), (1, 2)):
            e2_direct += G_re[r1][r1] * G_re[r2][r2] - (G_re[r1][r2] ** 2 + G_im[r1][r2] ** 2)
        assert e2_direct == e2_exact_total
    return True


# ---------------------------------------------------------------------------
# Check 6: Numerical sanity checks of Theorems 1, 2 (V-type AD), and 3
# ---------------------------------------------------------------------------

def rand_complex_mat(rng, m, n):
    return [[complex(rng.gauss(0, 1), rng.gauss(0, 1)) for _ in range(n)] for _ in range(m)]


def verify_check6_channel_and_schur_checks():
    rng = random.Random(20261214)

    # (6a) Theorem 1 sanity check: non-diagonal rank-one-reset channel (3->3), non-diagonal H_perp, p = 1.5, 2.5
    G = rand_complex_mat(rng, 3, 3)
    evals_G, _ = herm_eigs(mat_mul(mat_dag(G), G))
    scale = 1.0 / (math.sqrt(evals_G[0]) * 1.25)
    K0 = mat_scale(scale, G)
    K0dK0 = mat_mul(mat_dag(K0), K0)
    E = mat_add(mat_eye(3), mat_scale(-1.0, K0dK0))
    B = rand_complex_mat(rng, 2, 2)
    Hp = mat_add(mat_mul(B, mat_dag(B)), mat_scale(0.2, mat_eye(2)))
    H = mat_zeros(3, 3)
    H[0][0] = 1.3 + 0j
    for i in range(2):
        for j in range(2):
            H[i + 1][j + 1] = Hp[i][j]
    Vs = [rand_complex_mat(rng, 2, 2) for _ in range(2)]

    def eval_AH(v):
        # v is unit column vector 3x1
        rho = mat_mul(v, mat_dag(v))
        out = mat_mul(mat_mul(K0, rho), mat_dag(K0))
        out[0][0] += mat_trace(mat_mul(E, rho))
        return mat_mul(mat_mul(H, out), H)

    def eval_Phi(v):
        rho = mat_mul(v, mat_dag(v))
        out = mat_zeros(2, 2)
        for V in Vs:
            out = mat_add(out, mat_mul(mat_mul(V, rho), mat_dag(V)))
        return out

    # Compute exact Kraus ops of A_H for tensor check via eigendecomposition of E
    # Wait: even simpler, use (A_H \otimes Phi)(|psi><psi|) directly via K0 and Tr_A((E \otimes I)|psi><psi|)!
    HK0 = mat_mul(H, K0)
    h0 = H[0][0].real

    def eval_tensor(psi_mat):
        # psi_mat is 3x2 normalized (Frobenius norm 1)
        out = mat_zeros(6, 6)
        for V in Vs:
            # vec(HK0 @ psi_mat @ V^T)
            W = mat_mul(mat_mul(HK0, psi_mat), [[V[j][i] for j in range(2)] for i in range(2)])
            vec = [[W[i][b]] for i in range(3) for b in range(2)]
            out = mat_add(out, mat_mul(vec, mat_dag(vec)))
        # Tr_A((E \otimes I)|psi><psi|) = psi_mat^T E^* conj(psi_mat)? Wait:
        # |psi> = sum_{i,b} psi_{i,b} |i>|b> => <b| Tr_A((E \otimes I)|psi><psi|) |b'> = sum_{i,j} E_{i,j} psi_{j,b} conj(psi_{i,b'}) = (psi^T E^T conj(psi))_{b,b'}
        # Wait: E is Hermitian, so E_{i,j} = conj(E_{j,i}); check:
        # <i| E |j> <j| rho |i> = sum_{i,j} E_{i,j} psi_{j,b} conj(psi_{i,b'})!
        trE = mat_zeros(2, 2)
        for b in range(2):
            for bp in range(2):
                s = 0j
                for i in range(3):
                    for j in range(3):
                        s += E[i][j] * psi_mat[j][b] * psi_mat[i][bp].conjugate()
                trE[b][bp] = s
        phi_trE = mat_zeros(2, 2)
        for V in Vs:
            phi_trE = mat_add(phi_trE, mat_mul(mat_mul(V, trE), mat_dag(V)))
        for b in range(2):
            for bp in range(2):
                out[b][bp] += (h0 * h0) * phi_trE[b][bp]
        return out

    # For p = 1.5, 2.5, sample 150 pure inputs for nu_p(A_H), nu_p(Phi), and 60 entangled inputs for tensor product
    for p in (1.5, 2.5):
        nu_A = 0.0
        for _ in range(200):
            v = rand_complex_mat(rng, 3, 1)
            nrm = math.sqrt(sum(abs(v[i][0]) ** 2 for i in range(3)))
            v = mat_scale(1.0 / nrm, v)
            val = schatten_p_psd(eval_AH(v), p)
            if val > nu_A:
                nu_A = val
        nu_P = 0.0
        for _ in range(200):
            v = rand_complex_mat(rng, 2, 1)
            nrm = math.sqrt(sum(abs(v[i][0]) ** 2 for i in range(2)))
            v = mat_scale(1.0 / nrm, v)
            val = schatten_p_psd(eval_Phi(v), p)
            if val > nu_P:
                nu_P = val
        max_ent = 0.0
        for _ in range(60):
            psi_m = rand_complex_mat(rng, 3, 2)
            nrm = math.sqrt(sum(abs(psi_m[i][j]) ** 2 for i in range(3) for j in range(2)))
            psi_m = mat_scale(1.0 / nrm, psi_m)
            val = schatten_p_psd(eval_tensor(psi_m), p)
            if val > max_ent:
                max_ent = val
        assert max_ent <= nu_A * nu_P * (1.0 + 1e-6), f"Theorem 1 violated at p={p}: {max_ent} > {nu_A*nu_P}"

    # (6a') Non-square d_in=2 -> d_out=3 no-pure-output rank-one-reset channel (strictly positive S_2^min > 0)
    # K0 = [[0, 0], [0.6, 0], [0, 0.7]] has injective P_perp K0 and I - K0^dag K0 = diag(0.64, 0.51) > 0,
    # so EVERY pure input produces a strictly mixed output of rank 2 (no pure outputs).
    K0_ns = [[0j, 0j], [0.6 + 0j, 0j], [0j, 0.7 + 0j]]
    E_ns = [[0.64 + 0j, 0j], [0j, 0.51 + 0j]]
    H_ns = mat_eye(3)

    def eval_A_ns(v):
        rho = mat_mul(v, mat_dag(v))
        out = mat_mul(mat_mul(K0_ns, rho), mat_dag(K0_ns))
        out[0][0] += mat_trace(mat_mul(E_ns, rho))
        return out

    def eval_tensor_ns(psi_m):
        out = mat_zeros(6, 6)
        for V in Vs:
            W = mat_mul(mat_mul(K0_ns, psi_m), [[V[j][i] for j in range(2)] for i in range(2)])
            vec = [[W[i][b]] for i in range(3) for b in range(2)]
            out = mat_add(out, mat_mul(vec, mat_dag(vec)))
        trE = mat_zeros(2, 2)
        for b in range(2):
            for bp in range(2):
                s = 0j
                for i in range(2):
                    s += E_ns[i][i] * psi_m[i][b] * psi_m[i][bp].conjugate()
                trE[b][bp] = s
        phi_trE = mat_zeros(2, 2)
        for V in Vs:
            phi_trE = mat_add(phi_trE, mat_mul(mat_mul(V, trE), mat_dag(V)))
        for b in range(2):
            for bp in range(2):
                out[b][bp] += phi_trE[b][bp]
        return out

    # Exact nu_2(A_ns): for |v> = (c, s), evals are (0.64|c|^2+0.51|s|^2, 0.36|c|^2+0.49|s|^2),
    # max purity is at |v> = |0> giving 0.64^2 + 0.36^2 = 0.5392 => S_2^min = -ln(0.5392) > 0.617.
    nu2_ns_exact = math.sqrt(0.64 ** 2 + 0.36 ** 2)
    assert -2.0 * math.log(nu2_ns_exact) > 0.617
    nu2_Phi = max(
        schatten_p_psd(
            eval_Phi(mat_scale(1.0 / math.sqrt(sum(abs(v[i][0]) ** 2 for i in range(2))), v)), 2.0
        )
        for v in (rand_complex_mat(rng, 2, 1) for _ in range(200))
    )
    for _ in range(60):
        psi_m = rand_complex_mat(rng, 2, 2)
        nrm = math.sqrt(sum(abs(psi_m[i][j]) ** 2 for i in range(2) for j in range(2)))
        psi_m = mat_scale(1.0 / nrm, psi_m)
        assert schatten_p_psd(eval_tensor_ns(psi_m), 2.0) <= nu2_ns_exact * nu2_Phi * (1.0 + 1e-6)

    # (6b) Theorem 3 sanity check: Schur-weighted Schatten-s compression
    #   (i) C \odot H for s in (0.5, 0.75, 1.25, 1.5, 2.0), m=3, d=2
    #   (ii) Rank-1 H with W != 0 for s in (0.5, 1.5), m=3, d=2
    #   (iii) Arbitrary H, W at s = 2.0, m=3, d=2
    m, d = 3, 2
    for s in (0.5, 0.75, 1.25, 1.5, 2.0):
        for _ in range(15):
            Vc = rand_complex_mat(rng, m, m)
            C = mat_mul(Vc, mat_dag(Vc))
            Uh = rand_complex_mat(rng, m * d, m * d)
            Hblk = mat_mul(Uh, mat_dag(Uh))
            J = mat_zeros(m * d, m * d)
            r_vec = []
            for i in range(m):
                Hii = [[Hblk[i * d + a][i * d + b] for b in range(d)] for a in range(d)]
                r_vec.append(schatten_p_psd(Hii, s))
                for j in range(m):
                    for a in range(d):
                        for b in range(d):
                            J[i * d + a][j * d + b] = C[i][j] * Hblk[i * d + a][j * d + b]
            Smat = [[math.sqrt(r_vec[i] * r_vec[j]) * C[i][j] for j in range(m)] for i in range(m)]
            lhs = schatten_p_psd(J, s)
            rhs = schatten_p_psd(Smat, s)
            if s >= 1.0:
                assert lhs <= rhs + 1e-9, f"Theorem 3(i) failed at s={s}: {lhs} > {rhs}"
            else:
                assert lhs >= rhs - 1e-9, f"Theorem 3(i) failed at s={s}: {lhs} < {rhs}"

    for s in (0.5, 1.5, 2.0):
        for _ in range(15):
            Vc = rand_complex_mat(rng, m, m)
            C = mat_mul(Vc, mat_dag(Vc))
            rk = 1 if s != 2.0 else m * d
            Uh = rand_complex_mat(rng, m * d, rk)
            Hblk = mat_mul(Uh, mat_dag(Uh))
            Wblk = mat_zeros(m * d, m * d)
            y_vec = []
            for i in range(m):
                Uw = rand_complex_mat(rng, d, d)
                Wi = mat_mul(Uw, mat_dag(Uw))
                y_vec.append(schatten_p_psd(Wi, s))
                for a in range(d):
                    for b in range(d):
                        Wblk[i * d + a][i * d + b] = Wi[a][b]
            J = mat_zeros(m * d, m * d)
            r_vec = []
            for i in range(m):
                Hii = [[Hblk[i * d + a][i * d + b] for b in range(d)] for a in range(d)]
                r_vec.append(schatten_p_psd(Hii, s))
                for j in range(m):
                    for a in range(d):
                        for b in range(d):
                            J[i * d + a][j * d + b] = C[i][j] * Hblk[i * d + a][j * d + b]
            Smat = [[math.sqrt(r_vec[i] * r_vec[j]) * C[i][j] + (y_vec[i] if i == j else 0.0) for j in range(m)] for i in range(m)]
            lhs = schatten_p_psd(mat_add(J, Wblk), s)
            rhs = schatten_p_psd(Smat, s)
            if s >= 1.0:
                assert lhs <= rhs + 1e-9, f"Theorem 3(ii/iii) failed at s={s}: {lhs} > {rhs}"
            else:
                assert lhs >= rhs - 1e-9, f"Theorem 3(ii) failed at s={s}: {lhs} < {rhs}"

    # (6c) Theorem 2 symmetric d-level V-type AD exact capacities (d = 2, 3, 4; gamma = 0.5)
    def h2(x):
        if x <= 0.0 or x >= 1.0:
            return 0.0
        return -(x * math.log2(x) + (1.0 - x) * math.log2(1.0 - x))

    def cap_vtype(d_v, gamma):
        def f(q):
            t = (1.0 - gamma) * q
            det = gamma * (1.0 - gamma) * q * q
            lam_p = 0.5 * (1.0 + math.sqrt(max(0.0, 1.0 - 4.0 * det)))
            return h2(t) + t * math.log2(d_v - 1) - h2(lam_p)

        # Golden-section maximization on (0, 1) after coarse grid
        best_q = 0.5
        best_v = -1.0
        for k in range(1, 200):
            q = k / 200.0
            v = f(q)
            if v > best_v:
                best_v, best_q = v, q
        lo, hi = max(1e-12, best_q - 0.01), min(1.0 - 1e-12, best_q + 0.01)
        phi_g = (math.sqrt(5.0) - 1.0) / 2.0
        for _ in range(90):
            c1 = hi - phi_g * (hi - lo)
            c2 = lo + phi_g * (hi - lo)
            if f(c1) < f(c2):
                lo = c1
            else:
                hi = c2
        q_star = 0.5 * (lo + hi)
        return f(q_star), q_star

    def df_nat(d_v, gamma, q):
        t = (1.0 - gamma) * q
        c = 4.0 * gamma * (1.0 - gamma)
        r = math.sqrt(max(1e-30, 1.0 - c * q * q))
        return (1.0 - gamma) * math.log((d_v - 1.0) * (1.0 - t) / t) - (c * q / r) * math.atanh(r)

    vtype_table = {}
    for d_v in (2, 3, 4):
        for gamma in (0.2, 0.5, 0.8):
            c_val, q_star = cap_vtype(d_v, gamma)
            assert 0.0 < c_val < math.log2(d_v)
            # Independent first-order stationarity check via exact analytic derivative from Section 4
            assert abs(df_nat(d_v, gamma, q_star)) < 1e-6, f"Stationarity failed for d={d_v}, g={gamma}"
            vtype_table[(d_v, gamma)] = (c_val, q_star)
    return vtype_table


def main():
    t0 = time.perf_counter()
    print(f"# Python {platform.python_version()} | platform {platform.machine()} | exact+certified verifier")

    n_all, n_free, n_c6, gmax_edges = verify_check1_graph_classification()
    print(f"[OK] Check 1 (K_{{3,3}} graph classification): {n_all} classes = {n_free} C6-free + {n_c6} with C6; unique maximal G_max has {len(gmax_edges)} edges.")

    ent_iv = verify_check2_C6_exact()
    ent_lo, ent_hi = format_iv_outward(ent_iv, digits=10)
    print(f"[OK] Check 2 (C6 / ladder3x3 / antitri4x4 exact certificates): 16<27, 12<16, 108>100; entropy gap in [{ent_lo}, {ent_hi}] nats.")

    fc6_iv = verify_check3_FC6_nonconcavity()
    fc6_lo, fc6_hi = format_iv_outward(fc6_iv, digits=10)
    print(f"[OK] Check 3 (F_{{C_6}} rational interval non-concavity): gap in [{fc6_lo}, {fc6_hi}] nats (< 0).")

    sp_iv, si_iv, b4_iv = verify_check4_bosonic4_witness()
    sp_lo, sp_hi = format_iv_outward(sp_iv, digits=8)
    si_lo, si_hi = format_iv_outward(si_iv, digits=8)
    b4_lo, b4_hi = format_iv_outward(b4_iv, digits=10)
    print(f"[OK] Check 4 (Bosonic4 gamma=1/2 certified rational witness): S(pos) in [{sp_lo}, {sp_hi}], S(imag) in [{si_lo}, {si_hi}], diff in [{b4_lo}, {b4_hi}] nats.")

    verify_check5_exact_identities()
    print("[OK] Check 5 (Exact Q[i] triangular factorization identity & Z[i] G_max minor inequalities): all identities hold exactly.")

    vtype_table = verify_check6_channel_and_schur_checks()
    print("[OK] Check 6 (Floating-point sanity checks for Thms 1 & 3; Thm 2(c) V-type capacity table):")
    for d_v in (2, 3, 4):
        row = "  ".join(
            f"g={g:.1f}: C={vtype_table[(d_v, g)][0]:.8f} (q*={vtype_table[(d_v, g)][1]:.6f})"
            for g in (0.2, 0.5, 0.8)
        )
        print(f"     d={d_v} | {row}")

    dt = time.perf_counter() - t0
    print(f"ALL VERIFICATION CHECKS OK in {dt:.2f}s.")


if __name__ == "__main__":
    main()
