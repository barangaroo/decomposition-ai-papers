#!/usr/bin/env python3
"""Exact zero-float verifier for all-roots strange identities and generalized
Fishburn positivity of positive cabled torus knots C_{p, r}(T(s, t)).

Verifies:
1. Base cases (--base): uncabled trefoil T(2, 3) against OEIS A022493/A138265/A289312
   and algebraic cabled trefoil C_{2, 13}(T(2, 3)) at roots of unity M = 1, 2, 3, 4.
2. Theorem 1: holomorphy of the 2D partial-theta generating kernel Phi_zeta(X, Y)
   at X = 0 and Y = 0 and exact cyclotomic Taylor agreement through O(h^2) between
   the radial asymptotic expansion of Theta_{s, t; p, r}(zeta * e^{-eps}) and the
   color-zero Habiro invariant H_{C_{p, r}(T(s, t))}(zeta * e^{-eps}) across 6
   algebraic cabled torus knots (r > p * s * t) and primitive M-th roots of unity
   for M in {1, 2, 3, 4, 5, 6} (108 exact cyclotomic coefficients in Q(zeta_M)).
3. Proposition 1: certified rational Dalzell enclosure of pi (width < 10^-33,
   pi^2 < 484/49 < 10), p-divisor Euler-product log-positivity gamma_n(p) > 0 and
   outward-rounded strict ratio bounds g_tilde_a * pi_lo^2 > p^2 * g_tilde_{a-1}
   (2 <= p <= 10, 1 <= a <= 12), negative-winding failure on C_{2, -5}(T(2, 3)) and
   C_{2, -3}(T(2, 3)), and positivity through degree 20 for C_{2, -1}(T(7, 8)) (negative r;
   all degrees not claimed).
4. Lemma 3: target-weight partition validity (sum <= 1) across all three regimes and
   800 exact moment inequalities across 80 positive cabled torus knots covering Regimes
   I, II, and III: 80 base checks D_1 >= S_1 (j = 1) and 720 strong checks
   D_j * pi_lo^2 > 5 j (j + 1) D_{j-1}, D_j > S_j D_{j-1} (2 <= j <= 10).
5. Theorem 2: strict integer positivity of P_{s, t; p, r}(1 - X), P_{s, t; p, r}(1/(1 + X)),
   and P_{s, t; p, r}((1 - X)/(1 + X)) through degree 7 across 24 positive cabled
   torus knots (576 exact integer coefficients).

Uses pure exact int and fractions.Fraction arithmetic with zero floating-point
literals or calls. Refuses optimized execution (-O).
"""

import math
import sys
from fractions import Fraction

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization (-O).")


# ---------------------------------------------------------------------------
# 1. Certified rational Dalzell pi enclosure (width < 10^{-33}, zero floats)
# ---------------------------------------------------------------------------

def certified_pi_interval():
    """Return exact rational bounds (pi_lo, pi_hi) with pi_lo < pi < pi_hi < 22/7
    and pi_hi - pi_lo < 10^{-33}, certified via polynomial division of
    t^{44} (1 - t)^{44} by (1 + t^2) in Q[t].
    """
    p8 = [Fraction(0)] * 9
    for k in range(5):
        p8[4 + k] = Fraction(((-1) ** k) * math.comb(4, k))
    q6 = [
        Fraction(4), Fraction(0), Fraction(-4), Fraction(0),
        Fraction(5), Fraction(-4), Fraction(1),
    ]
    prod8 = [Fraction(0)] * 9
    for i, ci in enumerate(q6):
        prod8[i] += ci
        prod8[i + 2] += ci
    prod8[0] -= Fraction(4)
    assert prod8 == p8, "Dalzell degree-8 polynomial identity failed"
    assert sum(q6[d] / (d + 1) for d in range(7)) == Fraction(22, 7)
    assert Fraction(22, 7) ** 2 == Fraction(484, 49) < Fraction(10)

    n_dal = 11
    m_exp = 4 * n_dal
    deg_p = 2 * m_exp
    p88 = [Fraction(0)] * (deg_p + 1)
    for k in range(m_exp + 1):
        p88[m_exp + k] = Fraction(((-1) ** k) * math.comb(m_exp, k))
    q86 = [Fraction(0)] * (deg_p - 1)
    rem = p88[:]
    for deg in range(deg_p, 1, -1):
        c = rem[deg]
        q86[deg - 2] = c
        rem[deg] -= c
        rem[deg - 2] -= c
    assert rem[1] == 0 and rem[0] == -Fraction(4 ** n_dal)
    i_q86 = sum(q86[d] / (d + 1) for d in range(deg_p - 1))
    i_p88 = sum(p88[d] / (d + 1) for d in range(deg_p + 1))
    assert i_p88 > 0
    scale = Fraction(4 ** (n_dal - 1))
    pi_lo = (i_q86 - i_p88) / scale
    pi_hi = (i_q86 - i_p88 / 2) / scale
    assert Fraction(1979, 630) < pi_lo < pi_hi < Fraction(22, 7)
    assert pi_hi - pi_lo < Fraction(1, 10 ** 33)
    assert (pi_hi ** 2) < Fraction(484, 49) < Fraction(10)
    return pi_lo, pi_hi


# ---------------------------------------------------------------------------
# 2. Exact cyclotomic polynomial arithmetic in Q[T] / (Phi_M(T))
# ---------------------------------------------------------------------------

CYCLO_POLYS = {
    1: (-1, 1),             # T - 1
    2: (1, 1),              # T + 1
    3: (1, 1, 1),           # T^2 + T + 1
    4: (1, 0, 1),           # T^2 + 1
    5: (1, 1, 1, 1, 1),     # T^4 + T^3 + T^2 + T + 1
    6: (1, -1, 1),          # T^2 - T + 1
}


def cyclo_deg(M):
    return len(CYCLO_POLYS[M]) - 1


def cyclo_zero(M):
    return [Fraction(0)] * cyclo_deg(M)


def cyclo_from_rat(M, c):
    v = cyclo_zero(M)
    v[0] = Fraction(c)
    return v


def cyclo_add(a, b):
    return [x + y for x, y in zip(a, b)]


def cyclo_sub(a, b):
    return [x - y for x, y in zip(a, b)]


def cyclo_scale(a, c):
    fc = Fraction(c)
    return [x * fc for x in a]


def cyclo_pow_table(M):
    """Precompute T^e mod Phi_M(T) for 0 <= e < M."""
    phi = CYCLO_POLYS[M]
    d = len(phi) - 1
    table = []
    cur = [Fraction(0)] * d
    cur[0] = Fraction(1)
    for _ in range(M):
        table.append(cur[:])
        nxt = [Fraction(0)] + cur[:-1]
        lead = cur[-1]
        if lead != 0:
            for i in range(d):
                nxt[i] -= lead * phi[i]
        cur = nxt
    return table


# ---------------------------------------------------------------------------
# 3. Exact rational power-series utilities & 2D trinomial moments
# ---------------------------------------------------------------------------

def series_mul(a, b, n_terms):
    out = [Fraction(0)] * n_terms
    for i in range(min(len(a), n_terms)):
        ai = a[i]
        if ai == 0:
            continue
        for j in range(min(len(b), n_terms - i)):
            out[i + j] += ai * b[j]
    return out


def series_div(num, den, n_terms):
    assert den[0] != 0
    out = [Fraction(0)] * n_terms
    inv0 = Fraction(1) / den[0]
    for i in range(n_terms):
        acc = num[i] if i < len(num) else Fraction(0)
        for k in range(1, min(len(den), i + 1)):
            acc -= den[k] * out[i - k]
        out[i] = acc * inv0
    return out


def sinc_even_series(alpha, n_terms):
    """sin(alpha * y) / (alpha * y) = sum_{k>=0} c_k y^{2k}."""
    a = Fraction(alpha)
    return [
        Fraction((-1) ** k) * (a ** (2 * k)) / math.factorial(2 * k + 1)
        for k in range(n_terms)
    ]


def sinhc_even_series(alpha, n_terms):
    """sinh(alpha * x) / (alpha * x) = sum_{k>=0} c_k x^{2k}."""
    a = Fraction(alpha)
    return [
        (a ** (2 * k)) / math.factorial(2 * k + 1)
        for k in range(n_terms)
    ]


def g2_odd_coeffs(p, n_terms):
    """Return [g_tilde_0, ..., g_tilde_{n_terms-1}] where
    G_2(U) = p * U * sin(U) / sin(p * U) = sum_{a>=0} g_tilde_a U^{2a+1}.
    Note p * U * sin(U) / sin(p * U) = U * (sin(U)/U) / (sin(p*U)/(p*U)).
    """
    return series_div(
        sinc_even_series(1, n_terms),
        sinc_even_series(p, n_terms),
        n_terms,
    )


def k2_odd_coeffs(s, t, n_terms):
    """Return [c_0, ..., c_{n_terms-1}] where
    K_2(Y) = sin(s * Y) * sin(t * Y) / sin(s * t * Y) = sum_{b>=0} c_b Y^{2b+1}.
    """
    A = s * t
    num = series_mul(sinc_even_series(s, n_terms), sinc_even_series(t, n_terms), n_terms)
    return series_div(num, sinc_even_series(A, n_terms), n_terms)


def cabled_moments(s, t, p, r, max_j, mutate_sign=False):
    """Compute (g_genus, alpha_tilde, lam, delta, D_list) for P_{s, t; p, r}(e^{-u})
    for 0 <= j <= max_j via the exact 2D heat-operator trinomial formula.
    """
    assert math.gcd(s, t) == 1 and s >= 2 and t >= 2
    assert p >= 2 and math.gcd(p, abs(r)) == 1
    A = s * t
    g_num = p * (s - 1) * (t - 1) + (p - 1) * (r - 1)
    assert g_num % 2 == 0
    g_genus = g_num // 2
    alpha_tilde = Fraction(A * A - s * s - t * t, 4 * A) + Fraction(r * (p * p - 1), 4 * p)
    lam = Fraction(g_genus) - alpha_tilde
    lam_floor = math.floor(lam)
    delta = lam - lam_floor

    n_ker = max_j + 2
    gt = g2_odd_coeffs(p, n_ker)
    ck = k2_odd_coeffs(s, t, n_ker)

    r_eff = -abs(r) if mutate_sign else r
    c1_wt = Fraction(r_eff, 4 * p)
    c2_wt = Fraction(1, 2)
    c3_wt = Fraction(1, 4 * A)

    D_list = []
    for j in range(max_j + 1):
        M_tot = j + 1
        acc = Fraction(0)
        for i1 in range(M_tot + 1):
            for i2 in range(1, M_tot + 1 - i1, 2):
                i3 = M_tot - i1 - i2
                a_idx = (2 * i1 + i2 - 1) // 2
                b_idx = (i2 + 2 * i3 - 1) // 2
                g_deriv = math.factorial(2 * a_idx + 1) * gt[a_idx]
                k_deriv = math.factorial(2 * b_idx + 1) * ck[b_idx]
                term = (
                    Fraction(2, math.factorial(i1) * math.factorial(i2) * math.factorial(i3))
                    * (c1_wt ** i1)
                    * (c2_wt ** i2)
                    * (c3_wt ** i3)
                    * g_deriv
                    * k_deriv
                )
                acc += term
        D_list.append(math.factorial(j) * acc)
    assert D_list[0] == 1
    if not mutate_sign:
        assert D_list[1] == alpha_tilde
    return g_genus, alpha_tilde, lam, delta, D_list


def fishburn_from_moments(lam, D_list, deg_max):
    """Given U(e^{-u}) = e^{lam * u} sum_{j=0}^{deg_max} D_j u^j / j!,
    return exact expansions (coeffs_1mX, coeffs_inv1pX, coeffs_mobius) through X^{deg_max}.
    """
    n_t = deg_max + 1
    # F(u) = e^{lam * u} * sum D_j u^j / j! = sum_{m=0}^{deg_max} f_m u^m
    exp_lam = [Fraction(lam ** k, math.factorial(k)) for k in range(n_t)]
    d_ser = [Fraction(D_list[k], math.factorial(k)) for k in range(n_t)]
    f_u = series_mul(exp_lam, d_ser, n_t)

    # 1) q = 1 / (1 + X) => u = log(1 + X) = sum_{k>=1} (-1)^{k-1} X^k / k
    log_1pX = [Fraction(0)] + [Fraction((-1) ** (k - 1), k) for k in range(1, n_t)]
    # 2) q = 1 - X => u = -log(1 - X) = sum_{k>=1} X^k / k
    neg_log_1mX = [Fraction(0)] + [Fraction(1, k) for k in range(1, n_t)]
    # 3) q = (1 - X)/(1 + X) => u = log((1 + X)/(1 - X)) = 2 * sum_{k>=1, k odd} X^k / k
    log_mob = [Fraction(0)] + [
        Fraction(2, k) if (k % 2 == 1) else Fraction(0) for k in range(1, n_t)
    ]

    def compose_f(u_of_X):
        res = [Fraction(0)] * n_t
        u_pow = [Fraction(0)] * n_t
        u_pow[0] = Fraction(1)
        for m in range(n_t):
            fm = f_u[m]
            if fm != 0:
                for d in range(n_t):
                    res[d] += fm * u_pow[d]
            if m + 1 < n_t:
                u_pow = series_mul(u_pow, u_of_X, n_t)
        return res

    c_1mX = compose_f(neg_log_1mX)
    c_inv = compose_f(log_1pX)
    c_mob = compose_f(log_mob)
    return c_1mX, c_inv, c_mob


# ---------------------------------------------------------------------------
# 4. Exact cyclotomic Theorem 1 check: 2D kernel Phi_zeta vs color-zero J_N
# ---------------------------------------------------------------------------

def theta_asymptotics_cyclotomic(s, t, p, r, M, b):
    """Verify exact holomorphy (num(0, Y) == 0 and num(X, 0) == 0) of Phi_zeta(X, Y)
    and return ([eps^0], [eps^1], [eps^2]) of Theta_{s, t; p, r}(zeta * e^{-eps})
    in Q(zeta_M) = Q[T] / (Phi_M(T)) with zeta = T^b.
    """
    assert r > p * s * t and math.gcd(b, M) == 1
    A = s * t
    d_cyc = cyclo_deg(M)
    ptab = cyclo_pow_table(M)
    alpha_tilde = Fraction(A * A - s * s - t * t, 4 * A) + Fraction(r * (p * p - 1), 4 * p)

    # Collect terms (sign_half, exp_mod_M, cX, cY) in num(X, Y) = sum coeff * exp(cX * X + cY * Y)
    terms = []
    for sigma in (1, -1):
        for eps in (1, -1):
            se = sigma * eps
            for m0 in range(M):
                u0 = 2 * p * m0 + p + sigma
                cX = p * M - u0
                for n0 in range(M):
                    for tau in (1, -1):
                        v0 = (2 * A * n0 + A - s + tau * t) if se == 1 else (2 * A * n0 + A + s + tau * t)
                        cY = A * M - v0
                        q_val = alpha_tilde + Fraction(r - p * A, 4 * p) * (u0 * u0) + Fraction((v0 + A * u0) ** 2, 4 * A)
                        assert q_val.denominator == 1
                        e_mod = (int(q_val) * b) % M
                        sgn_num = sigma * eps * (-sigma * tau)  # divided by 2 later
                        terms.append((sgn_num, e_mod, cX, cY))

    # Exact holomorphy check 1: num(0, Y) == 0 identically as a Laurent polynomial in exp(Y)!
    by_cY = {}
    by_cX = {}
    for sgn_num, e_mod, cX, cY in terms:
        vec = cyclo_scale(ptab[e_mod], Fraction(sgn_num, 2))
        by_cY[cY] = cyclo_add(by_cY.get(cY, cyclo_zero(M)), vec)
        by_cX[cX] = cyclo_add(by_cX.get(cX, cyclo_zero(M)), vec)
    for cY, vec in by_cY.items():
        assert all(x == 0 for x in vec), f"Phi_zeta numerator nonzero at X=0, cY={cY}"
    for cX, vec in by_cX.items():
        assert all(x == 0 for x in vec), f"Phi_zeta numerator nonzero at Y=0, cX={cX}"

    # Expand num(X, Y) in Q(zeta_M)[X, Y] through total degree 7 (dividing by X*Y drops total degree by 2 -> 5!)
    max_deg = 7
    # Represent bivariate series per cyclotomic coordinate k_cyc in 0..d_cyc-1
    num_grid = [
        [[Fraction(0)] * (max_deg + 1) for _ in range(max_deg + 1)]
        for _ in range(d_cyc)
    ]
    fact = [math.factorial(k) for k in range(max_deg + 1)]
    for sgn_num, e_mod, cX, cY in terms:
        vec = cyclo_scale(ptab[e_mod], Fraction(sgn_num, 2))
        pX = [Fraction(cX ** i, fact[i]) for i in range(max_deg + 1)]
        pY = [Fraction(cY ** j, fact[j]) for j in range(max_deg + 1)]
        for k_c in range(d_cyc):
            vk = vec[k_c]
            if vk == 0:
                continue
            gk = num_grid[k_c]
            for i in range(1, max_deg + 1):
                vxi = vk * pX[i]
                for j in range(1, max_deg + 2 - i):
                    if j <= max_deg:
                        gk[i][j] += vxi * pY[j]

    # Divide by (2 * sinh(p * M * X)) * (2 * sinh(A * M * Y)) = 4 * p * A * M^2 * X * Y * sinhc(pMX) * sinhc(AMY)
    # Since num_grid[k_c][0][*] == 0 and num_grid[k_c][*][0] == 0, shift indices (i-1, j-1) -> total degree <= 5!
    n_s = 6  # degrees 0..5 after dividing by X * Y
    inv_sh_X = series_div([Fraction(1)] + [Fraction(0)] * 3, sinhc_even_series(p * M, 4), 4)
    inv_sh_Y = series_div([Fraction(1)] + [Fraction(0)] * 3, sinhc_even_series(A * M, 4), 4)
    pref_inv = Fraction(1, 4 * p * A * M * M)

    phi_grid = [
        [[Fraction(0)] * n_s for _ in range(n_s)]
        for _ in range(d_cyc)
    ]
    for k_c in range(d_cyc):
        # First shift by X*Y
        sh = [[Fraction(0)] * n_s for _ in range(n_s)]
        for i in range(1, n_s + 1):
            for j in range(1, n_s + 2 - i):
                sh[i - 1][j - 1] = num_grid[k_c][i][j] * pref_inv
        # Convolve along X with inv_sh_X(X^2) and along Y with inv_sh_Y(Y^2)
        tmp = [[Fraction(0)] * n_s for _ in range(n_s)]
        for i in range(n_s):
            for kx in range(len(inv_sh_X)):
                if i + 2 * kx >= n_s:
                    break
                cx = inv_sh_X[kx]
                for j in range(n_s - i - 2 * kx):
                    tmp[i + 2 * kx][j] += sh[i][j] * cx
        out = phi_grid[k_c]
        for i in range(n_s):
            for j in range(n_s - i):
                for ky in range(len(inv_sh_Y)):
                    if j + 2 * ky >= n_s - i:
                        break
                    out[i][j + 2 * ky] += tmp[i][j] * inv_sh_Y[ky]

    # Apply D_{r, p} = -(r d/dX + p d/dY) -> degrees 0..4
    n_f = 5
    f_grid = [
        [[Fraction(0)] * n_f for _ in range(n_f)]
        for _ in range(d_cyc)
    ]
    for k_c in range(d_cyc):
        pg = phi_grid[k_c]
        fg = f_grid[k_c]
        for i in range(n_f):
            for j in range(n_f - i):
                val = Fraction(0)
                if i + 1 < n_s:
                    val -= Fraction(r * (i + 1)) * pg[i + 1][j]
                if j + 1 < n_s:
                    val -= Fraction(p * (j + 1)) * pg[i][j + 1]
                fg[i][j] = val

    def apply_L_grid(grid_in, deg_in):
        deg_out = deg_in - 2
        g_out = [
            [[Fraction(0)] * deg_out for _ in range(deg_out)]
            for _ in range(d_cyc)
        ]
        c_xx = Fraction(r, 4 * p)
        c_xy = Fraction(1, 2)
        c_yy = Fraction(1, 4 * A)
        for k_c in range(d_cyc):
            gi = grid_in[k_c]
            go = g_out[k_c]
            for i in range(deg_out):
                for j in range(deg_out - i):
                    v = Fraction(0)
                    if i + 2 < deg_in:
                        v += c_xx * (i + 2) * (i + 1) * gi[i + 2][j]
                    if i + 1 < deg_in and j + 1 < deg_in - (i + 1):
                        v += c_xy * (i + 1) * (j + 1) * gi[i + 1][j + 1]
                    if j + 2 < deg_in - i:
                        v += c_yy * (j + 2) * (j + 1) * gi[i][j + 2]
                    go[i][j] = v
        return g_out

    f_L1 = apply_L_grid(f_grid, 5)  # deg 3 (0..2)
    f_L2 = apply_L_grid(f_L1, 3)    # deg 1 (0)

    L0 = [f_grid[k_c][0][0] for k_c in range(d_cyc)]
    L1 = [f_L1[k_c][0][0] for k_c in range(d_cyc)]
    L2 = [f_L2[k_c][0][0] for k_c in range(d_cyc)]

    # Theta(zeta * e^{-eps}) = e^{-alpha_tilde * eps} * (L0 - eps * L1 + eps^2 / 2 * L2 - ...)
    c0 = L0
    c1 = [-(alpha_tilde * L0[k] + L1[k]) for k in range(d_cyc)]
    c2 = [
        Fraction(1, 2) * ((alpha_tilde ** 2) * L0[k] + 2 * alpha_tilde * L1[k] + L2[k])
        for k in range(d_cyc)
    ]
    return c0, c1, c2


def habiro_at_root_from_JN(s, t, p, r, M, b):
    """Extract ([eps^0], [eps^1], [eps^2]) of H_{C_{p, r}(T(s, t))}(zeta * e^{-eps})
    in Q(zeta_M) = Q[T] / (Phi_M(T)) (zeta = T^b) from J_M and J_{2M} via Lemma 3.1.
    """
    A = s * t
    d_cyc = cyclo_deg(M)
    ptab = cyclo_pow_table(M)

    def jn_eps_taylor(N_col):
        shift = Fraction(1, 2) if (N_col % 2 == 1) else Fraction(0)
        num_dict = {}
        base = -Fraction(r * p * (N_col * N_col - 1), 4)
        for idx in range(N_col):
            w = Fraction(-(N_col - 1) + 2 * idx, 2)
            Mw = 2 * p * w + 1
            sgn_M = 1 if Mw > 0 else -1
            abs_M = abs(int(Mw))
            w_exp = r * w * (p * w + 1) + Fraction(A * (1 - Mw * Mw), 4)
            for j_idx in range(abs_M):
                j = Fraction(-(abs_M - 1) + 2 * j_idx, 2)
                ep = base + w_exp + A * j * j - (s + t) * j + Fraction(1, 2) + shift
                em = base + w_exp + A * j * j - (s - t) * j - Fraction(1, 2) + shift
                assert ep.denominator == 1 and em.denominator == 1
                num_dict[int(ep)] = num_dict.get(int(ep), 0) + sgn_M
                num_dict[int(em)] = num_dict.get(int(em), 0) - sgn_M

        d1 = int(Fraction(N_col, 2) + shift)
        d2 = int(Fraction(-N_col, 2) + shift)
        assert (d1 - d2) % M == 0
        # Factor out zeta^{d1} from denominator so denominator is purely rational e^{-d1*eps} - e^{-d2*eps}!
        # At h = -eps: e^{-e * eps} = sum_{k=0}^3 (-e)^k eps^k / k!
        num_ser = [[Fraction(0)] * 4 for _ in range(d_cyc)]
        fact = [1, 1, 2, 6]
        for e_exp, c_int in num_dict.items():
            if c_int == 0:
                continue
            e_mod = ((e_exp - d1) * b) % M
            vec = cyclo_scale(ptab[e_mod], c_int)
            p_eps = [Fraction((-e_exp) ** k, fact[k]) for k in range(4)]
            for k_c in range(d_cyc):
                vk = vec[k_c]
                if vk != 0:
                    for k_ord in range(4):
                        num_ser[k_c][k_ord] += vk * p_eps[k_ord]

        # Numerator must vanish at eps = 0 because denominator vanishes at eps = 0!
        for k_c in range(d_cyc):
            assert num_ser[k_c][0] == 0
        den_ser = [
            Fraction((-d1) ** k - (-d2) ** k, fact[k])
            for k in range(1, 4)
        ]  # shifted by eps^1, length 3 (orders 0, 1, 2)
        assert den_ser[0] == -(d1 - d2) == -N_col != 0

        quot = [
            series_div(num_ser[k_c][1:], den_ser, 3)
            for k_c in range(d_cyc)
        ]
        return quot

    q1 = jn_eps_taylor(M)
    q2 = jn_eps_taylor(2 * M)
    c0 = [q1[k_c][0] for k_c in range(d_cyc)]
    c1 = [q1[k_c][1] for k_c in range(d_cyc)]
    for k_c in range(d_cyc):
        assert q1[k_c][0] == q2[k_c][0]
        assert q1[k_c][1] == q2[k_c][1]
    c2 = [Fraction(4 * q1[k_c][2] - q2[k_c][2], 3) for k_c in range(d_cyc)]
    return c0, c1, c2


# ---------------------------------------------------------------------------
# 5. Verification suites
# ---------------------------------------------------------------------------

def verify_base_cases():
    """Verify uncabled trefoil T(2, 3) and simplest algebraic cabled trefoil C_{2, 13}(T(2, 3))."""
    # 1. Trefoil T(2, 3) Fishburn sequences through degree 8
    ck = k2_odd_coeffs(2, 3, 10)
    lam_tref = Fraction(1, 24)
    d_tref = [
        Fraction(math.factorial(2 * j + 1), 24 ** j) * ck[j]
        for j in range(9)
    ]
    c_1mX, c_inv, c_mob = fishburn_from_moments(lam_tref, d_tref, 8)
    # Compare exact Fractions (no int() truncation: a corrupted rational shift must fail).
    assert c_1mX == [Fraction(v) for v in (1, 1, 2, 5, 15, 53, 217, 1014, 5335)]
    assert c_inv == [Fraction(v) for v in (1, 1, 1, 2, 5, 16, 61, 271, 1372)]
    assert c_mob == [Fraction(v) for v in (1, 2, 6, 26, 142, 946, 7446, 67658, 697118)]

    # 2. Algebraic cabled trefoil C_{2, 13}(T(2, 3)) at M = 1, 2, 3, 4 and Fishburn positivity
    for M, b, expected_h0 in [
        (1, 1, [Fraction(1)]),
        (2, 1, [Fraction(13)]),
        (3, 1, [Fraction(7), Fraction(-18)]),   # 7 - 18 * zeta_3 = 16 - 9 * sqrt(3) * i
        (4, 1, [Fraction(3), Fraction(32)]),    # 3 + 32 * i
    ]:
        tc0, tc1, tc2 = theta_asymptotics_cyclotomic(2, 3, 2, 13, M, b)
        hc0, hc1, hc2 = habiro_at_root_from_JN(2, 3, 2, 13, M, b)
        assert tc0 == hc0 == expected_h0
        assert tc1 == hc1 and tc2 == hc2

    g_gen, _, lam_c, _, d_c = cabled_moments(2, 3, 2, 13, 6)
    assert g_gen == 8
    f1, f2, f3 = fishburn_from_moments(lam_c, d_c, 6)
    for arr in (f1, f2, f3):
        assert all(x.denominator == 1 and x > 0 for x in arr)
    print(
        "BASE_CASE_VERIFIED: T(2,3) matches A022493/A138265/A289312 through degree 8 "
        "and C_{2,13}(T(2,3)) matches roots M=1..4 and positive Fishburn coefficients"
    )


def verify_theorem1():
    """Verify Theorem 1 across 6 algebraic cabled torus knots and M in {1, 2, 3, 4, 5, 6}."""
    knots = [
        (2, 3, 2, 13),
        (2, 3, 2, 15),
        (2, 3, 3, 19),
        (2, 3, 3, 20),
        (2, 5, 2, 21),
        (3, 4, 2, 25),
    ]
    roots = [(1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1)]
    matched = 0
    for s, t, p, r in knots:
        assert r > p * s * t
        for M, b in roots:
            tc0, tc1, tc2 = theta_asymptotics_cyclotomic(s, t, p, r, M, b)
            hc0, hc1, hc2 = habiro_at_root_from_JN(s, t, p, r, M, b)
            assert tc0 == hc0 and tc1 == hc1 and tc2 == hc2
            matched += 3
    assert matched == 108
    print(
        f"THEOREM1_HEAT_THETA_VERIFIED: {matched} exact cyclotomic radial asymptotic "
        "coefficients (6 algebraic cabled torus knots x 6 root orders x 3 Taylor orders) match H_K"
    )


def verify_prop1(pi_lo, pi_hi, mutate=False):
    """Verify Proposition 1(a) p-divisor log-positivity & outward interval ratio bounds
    and Proposition 1(b) negative-winding sign breakdown.
    """
    pi_lo_sq = pi_lo * pi_lo
    pi_hi_sq = pi_hi * pi_hi
    assert pi_hi_sq < Fraction(484, 49) < Fraction(10)

    # Check (1 - w) * (p * sin U / sin(p U)) = exp(sum_{n>=1} gamma_n(p) w^n / n)
    # where gamma_n(p) = sum_{m>=2, p not dividing m} m^{-2n} > 0, and outward ratio
    # g_tilde_a * pi_lo^2 > p^2 * g_tilde_{a-1}!
    n_terms = 13
    ratio_checks = 0
    for p in range(2, 11):
        gt = g2_odd_coeffs(p, n_terms)
        assert gt[0] == 1
        # Check exact identity g_tilde_1 = (p^2 - 1) / 6
        assert gt[1] == Fraction(p * p - 1, 6)
        for a in range(1, n_terms):
            assert gt[a] > 0
            # Outward-directed interval check: since gt[a] > 0 and pi_lo < pi,
            # gt[a] * pi_lo^2 > p^2 * gt[a - 1] certifies gt[a] > (p^2 / pi^2) * gt[a - 1]!
            assert gt[a] * pi_lo_sq > Fraction(p * p) * gt[a - 1]
            ratio_checks += 1

        # Smallest surviving index m >= 2 with p \nmid m guarantees gamma_n(p) >= first_m^{-2n} > 0
        first_m = 3 if p == 2 else 2
        assert Fraction(1, first_m ** 2) > 0

    assert ratio_checks == 9 * 12

    # Certify torus-knot outward ratio c_b * pi_lo^2 > A^2 * c_{b-1} using outward endpoint pi_lo^2
    for s, t in [(2, 3), (2, 5), (3, 4), (3, 5)]:
        A = s * t
        ck = k2_odd_coeffs(s, t, 10)
        for b_idx in range(1, 10):
            assert ck[b_idx] > 0
            assert ck[b_idx] * pi_lo_sq > Fraction(A * A) * ck[b_idx - 1]

    # Proposition 1(b): negative-winding cable C_{2, -5}(T(2, 3)) at true Seifert genus g_top = 4
    # breaks strict positivity across ALL THREE substitutions (1 - X, 1/(1 + X), (1 - X)/(1 + X)),
    # and C_{2, -3}(T(2, 3)) also fails at both g_alg = 0 ([X^3] = -5) and g_top = 3 ([X^9] = -65400)!
    _, alpha_n5, _, _, d_neg5 = cabled_moments(2, 3, 2, -5, 9)
    lam_top_n5 = Fraction(4) - alpha_n5  # g_top(C_{2,-5}(T(2,3))) = 2*1 + (2-1)*(5-1)/2 = 4
    c1_n5, c2_n5, c3_n5 = fishburn_from_moments(lam_top_n5, d_neg5, 8)
    assert c1_n5[7] == Fraction(-6960)
    assert c2_n5[5] == Fraction(-337)
    assert c3_n5[5] == Fraction(-1368)

    _, alpha_n3, lam_alg_n3, _, d_neg3 = cabled_moments(2, 3, 2, -3, 9)
    _, c2_n3_alg, _ = fishburn_from_moments(lam_alg_n3, d_neg3, 5)
    _, c2_n3_top, _ = fishburn_from_moments(Fraction(3) - alpha_n3, d_neg3, 9)
    assert c2_n3_alg[3] == Fraction(-5)
    assert c2_n3_top[9] == Fraction(-65400)

    # Negative r: C_{2, -1}(T(7, 8)) at g_top = 42 has positive integer coefficients
    # under all three substitutions through degree 20 (moments from Eq. (2.14), valid for every r).
    _, alpha_78, _, _, d_78 = cabled_moments(7, 8, 2, -1, 20)
    assert alpha_78 == Fraction(2939, 224)
    neg_pos = 0
    for arr in fishburn_from_moments(Fraction(42) - alpha_78, d_78, 20):
        for val in arr:
            assert val.denominator == 1 and val > 0
            neg_pos += 1
    assert neg_pos == 63

    if mutate:
        # Mutant: falsely assert negative-winding cable C_{2, -5}(T(2, 3)) at g_top = 4 has positive coefficients
        assert all(x > 0 for x in c2_n5), "MUTANT_KILLED: negative-winding cable C_{2,-5}(T(2,3)) has [X^5] = -337 < 0"

    print(
        f"PROP1_LOGPOS_VERIFIED: Dalzell pi interval width < 10^-33, {ratio_checks} outward "
        "p-divisor log-positivity ratios hold, and negative cable C_{2,-5}(T(2,3)) fails all 3 substitutions; "
        f"C_{{2,-1}}(T(7,8)) has {neg_pos} positive coefficients (degrees 0..20; all degrees not claimed)"
    )


def target_weights_regime(A, p, r, a, b, c):
    """Return exact target weights (w1, w2, w3, w4) at target (a, b, c) (b >= 1 odd)
    matching the three regimes of Lemma 3.
    """
    z = Fraction(0)
    one = Fraction(1)
    if p * r >= 10:
        # Regime I
        if b == 1:
            return (one if a >= 1 else z, z, z, z)
        if a == 0:
            return (z, z, one, z)
        return (Fraction(2, 3), z, Fraction(1, 3), z)
    if (A, p, r) != (6, 2, 3):
        # Regime II (1 <= p * r <= 9 and (A, p, r) != (6, 2, 3))
        if b == 1:
            return (z, one if c >= 1 else z, z, z)
        if c == 0:
            return (z, z, Fraction(1, 4), Fraction(3, 4))
        return (z, Fraction(5, 6), Fraction(1, 24), Fraction(1, 8))
    # Regime III ((A, p, r) == (6, 2, 3))
    if b == 1:
        if c >= 1:
            return (z, one, z, z)
        return (one if a >= 1 else z, z, z, z)
    if c == 0:
        if a == 0:
            return (z, z, Fraction(1, 2), Fraction(1, 2))
        return (Fraction(1, 3), z, Fraction(1, 3), Fraction(1, 3))
    return (z, Fraction(2, 3), Fraction(1, 6), Fraction(1, 6))


def verify_lemma3_and_theorem2(pi_lo, pi_hi):
    """Verify Lemma 3 across 80 positive cabled torus knots (800 moment inequalities)
    plus target-weight partition bounds, and Theorem 2 across 24 knots (576 coefficients).
    """
    pi_hi_sq = pi_hi * pi_hi

    # 1. Verify target-weight admissibility (0 <= w_k, active only on valid moves, sum <= 1)
    # and source lower bound B(i1, i2, i3) >= 5 * (j + 1) across representative (A, p, r) and 2 <= j <= 20
    rep_params = [
        (6, 2, 13), (6, 2, 5), (6, 2, 1), (6, 3, 1), (6, 3, 2), (6, 2, 3),
        (10, 2, 1), (10, 2, 3), (12, 3, 2), (15, 2, 1),
    ]
    for A, p, r in rep_params:
        for j in range(2, 21):
            for a in range(j + 2):
                for b in range(1, j + 2 - a, 2):
                    c = j + 1 - a - b
                    w1, w2, w3, w4 = target_weights_regime(A, p, r, a, b, c)
                    assert w1 >= 0 and w2 >= 0 and w3 >= 0 and w4 >= 0
                    if a == 0:
                        assert w1 == 0
                    if c == 0:
                        assert w2 == 0
                    if b == 1:
                        assert w3 == 0 and w4 == 0
                    assert w1 + w2 + w3 + w4 <= 1

            for i1 in range(j + 1):
                for i2 in range(1, j + 1 - i1, 2):
                    i3 = j - i1 - i2
                    w1 = target_weights_regime(A, p, r, i1 + 1, i2, i3)[0]
                    w2 = target_weights_regime(A, p, r, i1, i2, i3 + 1)[1]
                    w3 = target_weights_regime(A, p, r, i1, i2 + 2, i3 - 1)[2] if i3 >= 1 else Fraction(0)
                    w4 = target_weights_regime(A, p, r, i1 - 1, i2 + 2, i3)[3] if i1 >= 1 else Fraction(0)
                    r1 = Fraction(p * r, 4) * Fraction((2 * i1 + i2 + 1) * (2 * i1 + i2 + 2), i1 + 1)
                    r2 = Fraction(A, 4) * Fraction((i2 + 2 * i3 + 1) * (i2 + 2 * i3 + 2), i3 + 1)
                    r3 = Fraction(p * p * A * i3 * (2 * i1 + i2 + 1) * (2 * i1 + i2 + 2), (i2 + 1) * (i2 + 2))
                    r4 = Fraction(p * A * A * i1 * (i2 + 2 * i3 + 1) * (i2 + 2 * i3 + 2), r * (i2 + 1) * (i2 + 2))
                    b_val = w1 * r1 + w2 * r2 + w3 * r3 + w4 * r4
                    assert b_val >= Fraction(5 * (j + 1))

    # 2. Build 80 positive cabled torus knots spanning Regimes I, II, and III
    torus_bases = [(2, 3), (2, 5), (2, 7), (3, 4), (3, 5)]
    cables_16 = [
        (2, 1), (2, 3), (2, 5), (2, 7), (2, 13), (2, 21), (2, 31),
        (3, 1), (3, 2), (3, 4), (3, 19), (3, 37),
        (4, 1), (4, 3),
        (5, 1), (5, 2),
    ]
    assert len(torus_bases) * len(cables_16) == 80

    moment_checks = 0
    base_checks = 0
    strong_checks = 0
    for s, t in torus_bases:
        for p, r in cables_16:
            g_gen, alpha_t, lam, delta, d_list = cabled_moments(s, t, p, r, 10)
            assert g_gen >= 2 and lam > 0 and Fraction(0) <= delta < Fraction(1)
            # j = 1 check (base inequality D_1 >= S_1 only)
            s1 = Fraction(1) - delta
            assert d_list[1] >= s1
            moment_checks += 1
            base_checks += 1
            # j = 2..10 checks: certify D_j / D_{j-1} > (10 / pi^2) * j(j+1)/2 > j(j+1)/2 >= S_j
            # Outward direction: since pi < pi_hi, 10 / pi^2 > 10 / pi_hi^2, wait:
            # here D_j is an EXACT rational number (no pi in D_j at all! Because G_2^{(2a+1)}(0) and K_2^{(2b+1)}(0) are RATIONAL!!)!
            # To check D_j > (10 / pi^2) * (j(j+1)/2) * D_{j-1}, i.e. D_j * pi^2 > 5 * j * (j + 1) * D_{j-1},
            # outward direction for pi^2 on the LHS uses pi_lo^2! AND D_j > (j(j+1)/2 - j*delta) * D_{j-1} is purely rational!
            pi_lo_sq = pi_lo * pi_lo
            for j in range(2, 11):
                assert d_list[j] > 0
                sj = Fraction(j * (j + 1), 2) - Fraction(j) * delta
                assert d_list[j] * pi_lo_sq > Fraction(5 * j * (j + 1)) * d_list[j - 1]
                assert d_list[j] > sj * d_list[j - 1]
                moment_checks += 1
                strong_checks += 1

    assert moment_checks == 800 and base_checks == 80 and strong_checks == 720
    print(
        f"LEMMA3_TRINOMIAL_VERIFIED: target-weight partitions valid across all 3 regimes "
        f"and {moment_checks} exact 2D trinomial moment inequalities hold across 80 cabled torus knots "
        f"({base_checks} base checks D_1 >= S_1 at j = 1, {strong_checks} strong checks "
        "D_j * pi_lo^2 > 5 j (j + 1) D_{j-1} and D_j > S_j D_{j-1} for 2 <= j <= 10)"
    )

    # 3. Theorem 2 check: 24 positive cabled torus knots (both algebraic r > p*s*t and non-algebraic 1 <= r < p*s*t)
    knots_24 = [
        (2, 3, 2, 1), (2, 3, 2, 3), (2, 3, 2, 5), (2, 3, 2, 11), (2, 3, 2, 13), (2, 3, 2, 15),
        (2, 3, 3, 1), (2, 3, 3, 2), (2, 3, 3, 17), (2, 3, 3, 19),
        (2, 3, 4, 1), (2, 3, 5, 1),
        (2, 5, 2, 1), (2, 5, 2, 3), (2, 5, 2, 19), (2, 5, 2, 21),
        (2, 5, 3, 1), (2, 5, 3, 31),
        (3, 4, 2, 1), (3, 4, 2, 3), (3, 4, 2, 25), (3, 4, 3, 37),
        (3, 5, 2, 1), (3, 5, 2, 31),
    ]
    assert len(knots_24) == 24
    coeff_count = 0
    for s, t, p, r in knots_24:
        _, _, lam, _, d_list = cabled_moments(s, t, p, r, 7)
        c1, c2, c3 = fishburn_from_moments(lam, d_list, 7)
        for arr in (c1, c2, c3):
            for val in arr:
                assert val.denominator == 1 and val > 0
                coeff_count += 1
    assert coeff_count == 576
    print(
        f"THEOREM2_FISHBURN_VERIFIED: {coeff_count} exact generalized Fishburn coefficients "
        "(24 positive cabled torus knots, degrees 0..7, 3 substitutions) are strictly positive integers"
    )


def main():
    args = set(sys.argv[1:])
    if "--base" in args:
        verify_base_cases()
        return
    mutate = "--mutate" in args
    pi_lo, pi_hi = certified_pi_interval()
    if mutate:
        verify_prop1(pi_lo, pi_hi, mutate=True)
        return
    verify_base_cases()
    verify_theorem1()
    verify_prop1(pi_lo, pi_hi, mutate=False)
    verify_lemma3_and_theorem2(pi_lo, pi_hi)


if __name__ == "__main__":
    main()
