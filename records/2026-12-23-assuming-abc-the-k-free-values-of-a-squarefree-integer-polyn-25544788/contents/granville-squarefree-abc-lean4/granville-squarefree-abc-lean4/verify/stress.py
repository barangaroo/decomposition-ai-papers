#!/usr/bin/env python3
"""
Independent stress-testing and mutation suite for granville-squarefree-abc-lean4.

Covers:
  1. Independent Polynomial Belyi verification via exact fraction-free Bareiss
     Sylvester determinants, exact rational Lagrange interpolation of the
     critical-value resultant Res_X(P'(X), P(X) - y) and root-value resultant
     Res_X(F(X), P(X) - y), and exact Sylvester matrix rank for |Z_0| + |Z_1| = M + 1
     (zero calls to verify.py's polynomial division/GCD routines).
  2. Independent recomputation of rho_f(p^k) via explicit Hensel Newton lift
     and independent recomputation of k-free counts via full factorization.
  3. Boundary and excluded cases: degree 0 constants, repeated-root failure
     (f(x) = x^2 satisfies rho(p^2) = p < p^2 yet has only 1 squarefree value),
     local obstruction boundary (x^4 + 3x^2 + 8 at k=2 vs k=3), and non-Belyi
     excess degree (deg R > M + 1).
  4. Live mutations (11/11 asserted to fail): 9 Belyi certificate corruptions
     (including P = X^2 for F = X^2 + 1), each rejected by BOTH the independent
     Bareiss-Sylvester verifier and verify.verify_belyi_certificate, plus
     1 incomplete resultant conductor and 1 ramified Newton-Hensel invocation.
  5. `-O` optimization refusal check on both verify.py and stress.py.
  6. Lean source scan for forbidden tokens (sorry, admit, native_decide,
     ofReduceBool, unsafe, implemented_by, extern, axiom).
"""

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization (-O).")

from fractions import Fraction
import glob
import math
import os
import re
import subprocess
import sys
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import verify as V


# ---------------------------------------------------------------------------
# Completely independent exact Bareiss-Sylvester + Lagrange Belyi verifier
# (uses zero polynomial division, zero polynomial GCD, and zero functions from verify.py)
# ---------------------------------------------------------------------------

def _lcm(a, b):
    return abs(a * b) // math.gcd(a, b) if a and b else 0


def _clear_denoms(coeffs):
    p = [Fraction(c) for c in coeffs]
    while p and p[-1] == 0:
        p.pop()
    L = 1
    for c in p:
        L = _lcm(L, c.denominator)
    return L, [int(c * L) for c in p]


def _poly_add_q(a, b):
    n = max(len(a), len(b))
    out = [Fraction(0)] * n
    for i, c in enumerate(a):
        out[i] += c
    for i, c in enumerate(b):
        out[i] += c
    while out and out[-1] == 0:
        out.pop()
    return out


def _poly_mul_q(a, b):
    if not a or not b:
        return []
    out = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, ca in enumerate(a):
        for j, cb in enumerate(b):
            out[i + j] += ca * cb
    while out and out[-1] == 0:
        out.pop()
    return out


def _poly_comp_q(p, q):
    res = []
    for c in reversed(p):
        res = _poly_add_q(_poly_mul_q(res, q), [Fraction(c)])
    return res


def _sylvester_int(a, b):
    da, db = len(a) - 1, len(b) - 1
    assert da >= 1 and db >= 1
    n = da + db
    mat = [[0] * n for _ in range(n)]
    ar = list(reversed(a))
    br = list(reversed(b))
    for i in range(db):
        for j, c in enumerate(ar):
            mat[i][i + j] = c
    for i in range(da):
        for j, c in enumerate(br):
            mat[db + i][i + j] = c
    return mat


def _bareiss_det_int(mat):
    """Exact fraction-free Bareiss determinant with exact-division assertions."""
    n = len(mat)
    if n == 0:
        return 1
    A = [list(row) for row in mat]
    sign = 1
    prev_piv = 1
    for k in range(n - 1):
        if A[k][k] == 0:
            piv = None
            for i in range(k + 1, n):
                if A[i][k] != 0:
                    piv = i
                    break
            if piv is None:
                return 0
            A[k], A[piv] = A[piv], A[k]
            sign = -sign
        pk = A[k][k]
        for i in range(k + 1, n):
            aik = A[i][k]
            for j in range(k + 1, n):
                num = pk * A[i][j] - aik * A[k][j]
                assert num % prev_piv == 0, "Bareiss non-exact division"
                A[i][j] = num // prev_piv
            A[i][k] = 0
        prev_piv = pk
    return sign * A[n - 1][n - 1]


def _bareiss_rank_int(mat):
    """Exact matrix rank over Q via fraction-free Bareiss elimination."""
    m = len(mat)
    if m == 0:
        return 0
    n = len(mat[0])
    A = [list(row) for row in mat]
    r = 0
    prev = 1
    for col in range(n):
        if r >= m:
            break
        piv = None
        for i in range(r, m):
            if A[i][col] != 0:
                piv = i
                break
        if piv is None:
            continue
        if piv != r:
            A[r], A[piv] = A[piv], A[r]
        pk = A[r][col]
        for i in range(r + 1, m):
            aic = A[i][col]
            for j in range(col + 1, n):
                num = pk * A[i][j] - aic * A[r][j]
                assert num % prev == 0, "Bareiss rank non-exact division"
                A[i][j] = num // prev
            A[i][col] = 0
        prev = pk
        r += 1
    return r


def _lagrange_interpolate_q(xs, ys):
    n = len(xs)
    res = [Fraction(0)] * n
    for i in range(n):
        if ys[i] == 0:
            continue
        basis = [1]
        denom = 1
        for j in range(n):
            if i == j:
                continue
            xj = xs[j]
            denom *= xs[i] - xj
            nb = [0] * (len(basis) + 1)
            for k, c in enumerate(basis):
                nb[k] -= c * xj
                nb[k + 1] += c
            basis = nb
        scale = Fraction(ys[i], denom)
        for k, c in enumerate(basis):
            res[k] += scale * c
    while res and res[-1] == 0:
        res.pop()
    return res


def _assert_roots_supported_on_0_L(poly_y, expected_deg, L, label):
    """Assert poly_y(Y) = c * Y^a * (Y - L)^b with c != 0 and a + b == expected_deg."""
    assert len(poly_y) - 1 == expected_deg, f"{label}: degree {len(poly_y)-1} != {expected_deg}"
    a = 0
    while a < len(poly_y) and poly_y[a] == 0:
        a += 1
    h = poly_y[a:]
    b = expected_deg - a
    # Expand h(t + L): must equal c * t^b (every coefficient of t^i for i < b must vanish)
    shifted = [Fraction(0)] * (b + 1)
    for j, hj in enumerate(h):
        L_pow = 1
        for i in range(j, -1, -1):
            shifted[i] += hj * math.comb(j, i) * L_pow
            L_pow *= L
    for i in range(b):
        assert shifted[i] == 0, f"{label}: root outside {{0, 1}} (shifted coeff {i} = {shifted[i]})"
    assert shifted[b] != 0, f"{label}: vanishing leading coefficient"


def independent_belyi_check(name, F_coeffs, P_coeffs):
    """Verify Belyi certificate completely independently of verify.py:
      1. F is non-constant and squarefree via Bareiss Res(F, F') != 0.
      2. P is non-constant and every critical value lies in {0, 1} via exact
         Lagrange interpolation of Res_X(P'(X), P(X) - y) = c * y^a * (y - 1)^b.
      3. Every root of F maps into {0, 1} via Res_X(F(X), P(X) - y) = c' * y^a' * (y - 1)^b'.
      4. Distinct root counts via Sylvester nullities satisfy |Z_0| + |Z_1| == deg(P) + 1.
    Returns (|Z_0|, |Z_1|, deg_R = |Z_0| + |Z_1|).
    """
    _, Fi = _clear_denoms(F_coeffs)
    LP, Pi = _clear_denoms(P_coeffs)
    D, M = len(Fi) - 1, len(Pi) - 1
    assert D >= 1, f"{name}: F must be non-constant"
    assert M >= 1, f"{name}: P must be non-constant"

    Fp = [Fi[i] * i for i in range(1, len(Fi))]
    Pp = [Pi[i] * i for i in range(1, len(Pi))]

    # 1. Squarefree F via Res(F, F') != 0 (for D = 1, linear poly is trivially squarefree)
    if D >= 2:
        assert _bareiss_det_int(_sylvester_int(Fi, Fp)) != 0, f"{name}: F has repeated root"

    # 2. Critical values of P in {0, 1} <=> critical values of LP * P in {0, LP}
    if M >= 2:
        xs = list(range(M))
        ys = []
        for y in xs:
            P_minus_y = list(Pi)
            P_minus_y[0] -= y
            ys.append(_bareiss_det_int(_sylvester_int(Pp, P_minus_y)))
        phi = _lagrange_interpolate_q(xs, ys)
        _assert_roots_supported_on_0_L(phi, M - 1, LP, f"{name}:crit_values")

    # 3. Every root alpha of F satisfies LP * P(alpha) in {0, LP}
    xsF = list(range(D + 1))
    ysF = []
    for y in xsF:
        P_minus_y = list(Pi)
        P_minus_y[0] -= y
        ysF.append(_bareiss_det_int(_sylvester_int(Fi, P_minus_y)))
    psi = _lagrange_interpolate_q(xsF, ysF)
    _assert_roots_supported_on_0_L(psi, D, LP, f"{name}:F_root_values")

    # 4. Exact distinct root counts |Z_0| and |Z_1| via Sylvester corank
    if M == 1:
        z0, z1 = 1, 1
    else:
        r0 = _bareiss_rank_int(_sylvester_int(Pi, Pp))
        z0 = M - ((2 * M - 1) - r0)
        one_minus_P = [-c for c in Pi]
        one_minus_P[0] += LP
        r1 = _bareiss_rank_int(_sylvester_int(one_minus_P, Pp))
        z1 = M - ((2 * M - 1) - r1)
    assert z0 + z1 == M + 1, f"{name}: |Z_0|+|Z_1|={z0+z1} != M+1={M+1}"
    return z0, z1, z0 + z1


# ---------------------------------------------------------------------------
# Independent Newton-Hensel and brute-force factorization routines
# ---------------------------------------------------------------------------

def hensel_newton_rho(coeffs, p, k):
    """Independently compute rho_f(p^k) via Newton-Hensel lifting from Z/pZ
    (valid when p does not divide the discriminant resultant Res(f, f'))."""
    dcoeffs = [coeffs[i] * i for i in range(1, len(coeffs))]
    roots = []
    for a in range(p):
        if V.poly_eval_int(coeffs, a) % p == 0:
            fp = V.poly_eval_int(dcoeffs, a) % p
            assert fp != 0, f"Ramified root at p={p}, a={a}"
            cur = a
            mod = p
            for _ in range(1, k):
                val = V.poly_eval_int(coeffs, cur)
                assert val % mod == 0
                q = (val // mod) % p
                inv_fp = pow(fp, -1, p)
                t = (-q * inv_fp) % p
                cur = cur + t * mod
                mod *= p
                assert V.poly_eval_int(coeffs, cur) % mod == 0
            roots.append(cur)
    assert len(set(roots)) == len(roots)
    return len(roots)


def factorize_exact(n):
    """Independent brute-force exact integer factorization into {p: e}."""
    n = abs(n)
    assert n > 0
    fac = {}
    d = 2
    while d * d <= n:
        if n % d == 0:
            e = 0
            while n % d == 0:
                n //= d
                e += 1
            fac[d] = e
        d += 1 if d == 2 else 2
    if n > 1:
        fac[n] = fac.get(n, 0) + 1
    return fac


def is_kfree_via_factor(val, k):
    if val == 0:
        return False
    if abs(val) == 1:
        return True
    return all(e < k for e in factorize_exact(val).values())


def main():
    t0 = time.perf_counter()

    # 1. Independent Bareiss-Sylvester + Lagrange Belyi verification of all 6 certificates
    b13 = _poly_mul_q([Fraction(0), Fraction(256, 27)], _poly_mul_q([Fraction(1), Fraction(-1)], _poly_mul_q([Fraction(1), Fraction(-1)], [Fraction(1), Fraction(-1)])))
    p_cubic = _poly_comp_q(b13, _poly_comp_q([Fraction(1, 4), Fraction(1, 4)], [Fraction(1), Fraction(-3), Fraction(0), Fraction(1)]))
    b31 = _poly_mul_q([Fraction(0), Fraction(0), Fraction(0), Fraction(256, 27)], [Fraction(1), Fraction(-1)])
    p_quintic = _poly_comp_q(b31, _poly_comp_q([Fraction(3, 4), Fraction(1, 4)], [Fraction(-1), Fraction(10), Fraction(0), Fraction(-40), Fraction(0), Fraction(32)]))

    belyi_cases = [
        ("x^2 + 1", [1, 0, 1], [1, 0, 1]),
        ("x^4 + 1", [1, 0, 0, 0, 1], [1, 0, 0, 0, 1]),
        ("x^4 + 2", [2, 0, 0, 0, 1], [Fraction(1), 0, 0, 0, Fraction(1, 2)]),
        ("x(x-1)(x-3)", [0, 3, -4, 1], [Fraction(0), Fraction(9, 4), Fraction(-3, 2), Fraction(1, 4)]),
        ("x^3 - 3x + 1", [1, -3, 0, 1], p_cubic),
        ("32x^5 - 40x^3 + 10x - 1", [-1, 10, 0, -40, 0, 32], p_quintic),
    ]
    indep_belyi_checks = 0
    for name, F_c, P_c in belyi_cases:
        _, _, deg_R_indep = independent_belyi_check(name, F_c, P_c)
        res_v = V.verify_belyi_certificate(name, F_c, P_c)
        assert deg_R_indep == res_v["deg_R"], f"deg_R mismatch for {name}: {deg_R_indep} vs {res_v['deg_R']}"
        indep_belyi_checks += 1

    # 2. Independent recomputation of rho_f(p^k) via Newton-Hensel lifting
    newton_checks = 0
    for name, coeffs, bad in [
        ("x^4 + 1", [1, 0, 0, 0, 1], 2),
        ("x^4 + 2", [2, 0, 0, 0, 1], 2),
        ("x^5 - x - 1", [-1, -1, 0, 0, 0, 1], 2869),
        ("x^6 + 1", [1, 0, 0, 0, 0, 0, 1], 6),
        ("x^4 + 3x^2 + 8", [8, 0, 3, 0, 1], 46),
    ]:
        for p in V.sieve_primes(31):
            if bad % p == 0:
                continue
            for k in (2, 3):
                if p ** k > 2000:
                    continue
                r_brute = V.rho_exact(coeffs, p ** k)
                r_newton = hensel_newton_rho(coeffs, p, k)
                assert r_brute == r_newton, f"Mismatch {name} p={p} k={k}: {r_brute} vs {r_newton}"
                newton_checks += 1

    # 3. Independent recomputation of k-free counts via full factorization
    primes_100k = V.sieve_primes(100000)
    indep_count_checks = 0
    for coeffs, k, N in [
        ([1, 0, 0, 0, 1], 2, 150),
        ([2, 0, 0, 0, 1], 2, 150),
        ([-1, -1, 0, 0, 0, 1], 2, 60),
        ([8, 0, 3, 0, 1], 2, 100),
        ([8, 0, 3, 0, 1], 3, 100),
    ]:
        c1 = sum(1 for n in range(1, N + 1) if V.is_kfree_exact(V.poly_eval_int(coeffs, n), k, primes_100k))
        c2 = sum(1 for n in range(1, N + 1) if is_kfree_via_factor(V.poly_eval_int(coeffs, n), k))
        assert c1 == c2, f"Count mismatch for {coeffs} k={k}: {c1} vs {c2}"
        indep_count_checks += 1

    # 4. Boundary and excluded cases
    # (a) Degree 0 constants: f(x) = 6 (squarefree, density 1) vs f(x) = 12 (non-squarefree, density 0; cubefree density 1)
    assert all(V.rho_exact([6], p ** 2) == 0 for p in V.sieve_primes(30))
    assert V.rho_exact([12], 4) == 4
    assert all(V.rho_exact([12], p ** 3) == 0 for p in V.sieve_primes(20))

    # (b) Excluded repeated-root polynomial f(x) = x^2:
    for p in V.sieve_primes(30):
        assert V.rho_exact([0, 0, 1], p ** 2) == p < p ** 2
    sqf_x2 = [n for n in range(1, 2001) if is_kfree_via_factor(n * n, 2)]
    assert sqf_x2 == [1], f"Expected only n=1 squarefree for x^2, got {sqf_x2}"

    # (c) Non-Belyi polynomial P(x) = x^3 - x violates deg R == M + 1 (|Z_0| + |Z_1| = 6 > 4)
    P_nb = [0, -1, 0, 1]
    Pp_nb = [-1, 0, 3]
    r0_nb = _bareiss_rank_int(_sylvester_int(P_nb, Pp_nb))
    z0_nb = 3 - (5 - r0_nb)
    r1_nb = _bareiss_rank_int(_sylvester_int([1, 1, 0, -1], Pp_nb))
    z1_nb = 3 - (5 - r1_nb)
    assert z0_nb + z1_nb == 6 > 4

    # (d) Local obstruction boundary: f(x) = x^4 + 3x^2 + 8 is squarefree over Q,
    # yet rho(4) = 4 forces zero squarefree values, while rho(8) = 2 < 8 yields cubefree values.
    f_obs = [8, 0, 3, 0, 1]
    assert V.rho_exact(f_obs, 4) == 4
    obs_sqf_200 = sum(1 for n in range(1, 201) if is_kfree_via_factor(V.poly_eval_int(f_obs, n), 2))
    assert obs_sqf_200 == 0, f"Expected 0 squarefree values for x^4+3x^2+8, got {obs_sqf_200}"
    assert V.rho_exact(f_obs, 8) == 2 < 8
    obs_cube_200 = sum(1 for n in range(1, 201) if is_kfree_via_factor(V.poly_eval_int(f_obs, n), 3))
    assert obs_cube_200 > 0, f"Expected positive cubefree count for x^4+3x^2+8, got {obs_cube_200}"

    # 5. Live mutation tests: every corruption MUST raise AssertionError
    belyi_mutations = [
        ("repeated_root_F", [1, 0, 2, 0, 1], [1, 0, 1]),                              # (x^2+1)^2 not squarefree
        ("constant_P", [1, 0, 1], [Fraction(1)]),                                     # deg P = 0
        ("non_belyi_P", [0, -1, 0, 1], [0, -1, 0, 1]),                                # critical values not in {0,1}
        ("perturbed_coeff_x4p1", [1, 0, 0, 0, 1], [1, Fraction(1, 10), 0, 0, 1]),     # breaks critical value
        ("shifted_P_x4p2", [2, 0, 0, 0, 1], [Fraction(3, 2), 0, 0, 0, Fraction(1, 2)]),  # P(0)=3/2 != 1
        ("F_not_dividing_R", [3, 0, 0, 0, 1], [1, 0, 0, 0, 1]),                       # x^4+3 does not divide x(x^4+1)
        ("perturbed_cubic_belyi", [0, 3, -4, 1], [0, Fraction(9, 4), Fraction(-3, 2), Fraction(1, 3)]),
        ("corrupted_quintic_F", [1, 10, 0, -40, 0, 32], p_quintic),
        ("wrong_belyi_P_eq_x2", [1, 0, 1], [0, 0, 1]),                                # P(+-i) = -1 not in {0, 1}
    ]
    rejected_mutations = 0
    total_mutations = len(belyi_mutations) + 2
    for mname, F_c, P_c in belyi_mutations:
        # Must be rejected by BOTH independent Bareiss-Sylvester verifier AND verify.py!
        failed_indep = False
        try:
            independent_belyi_check(mname, F_c, P_c)
        except AssertionError:
            failed_indep = True
        assert failed_indep, f"Independent Belyi verifier did NOT reject mutation {mname}!"

        failed_v = False
        try:
            V.verify_belyi_certificate(mname, F_c, P_c)
        except AssertionError:
            failed_v = True
        assert failed_v, f"verify.py did NOT reject mutation {mname}!"
        rejected_mutations += 1

    # Mutation 10: incomplete discriminant conductor (omitting ramified prime 23 of x^4 + 3x^2 + 8)
    failed = False
    try:
        V.assert_bad_prod_covers_resultant("x^4 + 3x^2 + 8 (missing 23)", [8, 0, 3, 0, 1], 2)
    except AssertionError:
        failed = True
    assert failed, "Mutation missing_ramified_prime_23 was NOT rejected!"
    rejected_mutations += 1

    # Mutation 11: Newton-Hensel lifting invoked at ramified prime p = 2 for x^4 + 1
    failed = False
    try:
        hensel_newton_rho([1, 0, 0, 0, 1], 2, 2)
    except AssertionError:
        failed = True
    assert failed, "Mutation ramified_hensel_p2 was NOT rejected!"
    rejected_mutations += 1

    # 6. `-O` refusal test on verify.py and stress.py
    base_dir = os.path.dirname(os.path.abspath(__file__))
    for script in ("verify.py", "stress.py"):
        proc = subprocess.run(
            [sys.executable, "-B", "-I", "-O", os.path.join(base_dir, script)],
            capture_output=True,
            text=True,
        )
        assert proc.returncode != 0, f"{script} failed to refuse -O!"
        assert "RuntimeError" in proc.stderr, f"{script} under -O did not raise RuntimeError: {proc.stderr}"

    # 7. Lean source token scan
    lean_dir = os.path.normpath(os.path.join(base_dir, "..", "lean"))
    lean_files = sorted(
        glob.glob(os.path.join(lean_dir, "GranvilleSquarefree", "*.lean"))
        + [os.path.join(lean_dir, "GranvilleSquarefree.lean"), os.path.join(lean_dir, "AxiomCheck.lean")]
    )
    assert len(lean_files) == 8, f"Expected 8 Lean files, found {lean_files}"
    forbidden_re = re.compile(
        r"\b(sorry|admit|native_decide|ofReduceBool|unsafe|implemented_by|axiom)\b|@\[extern"
    )
    scanned_lines = 0
    for lf in lean_files:
        with open(lf, "r", encoding="utf-8") as fh:
            text = fh.read()
        scanned_lines += len(text.splitlines())
        no_block = re.sub(r"/-.*?-/", "", text, flags=re.DOTALL)
        no_comments = re.sub(r"--.*", "", no_block)
        m_forb = forbidden_re.search(no_comments)
        assert m_forb is None, f"Forbidden token '{m_forb.group(0)}' in {lf}"

    elapsed = time.perf_counter() - t0
    print(f"Independent Bareiss-Sylvester Belyi checks: {indep_belyi_checks}")
    print(f"Independent Newton-Hensel checks: {newton_checks}")
    print(f"Independent factorization count checks: {indep_count_checks}")
    print(f"Boundary & excluded cases verified: 4 (deg 0, repeated-root x^2, local obstruction, non-Belyi)")
    print(f"Rejected live mutations: {rejected_mutations}/{total_mutations} (9 Belyi mutations rejected by both verifiers + 2 resultant/Hensel)")
    print(f"Python -O refusal verified: verify.py, stress.py")
    print(
        f"Lean source scan clean: {len(lean_files)} files, {scanned_lines} lines, "
        "0 sorry/admit/native_decide/ofReduceBool/unsafe/implemented_by/extern/axiom"
    )
    print(f"[VERIFIED] STRESS SUITE COMPLETE in {elapsed:.2f}s")


if __name__ == "__main__":
    main()
