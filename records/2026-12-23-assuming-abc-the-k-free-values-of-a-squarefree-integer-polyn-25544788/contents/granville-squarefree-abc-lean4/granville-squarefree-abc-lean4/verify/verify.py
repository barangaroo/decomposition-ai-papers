#!/usr/bin/env python3
"""
Exact verification suite for Granville's Squarefree / k-Free Polynomial Value
Density Theorem and Explicit Polynomial Belyi Decompositions.

What this script checks (all in exact integer/rational arithmetic except the
finite-range truncated Euler product display):
  1. Exact Sylvester resultant check Res(f, f') != 0 verifying that every
     ramified prime of each test polynomial divides the declared discriminant
     conductor bad_prod.
  2. Exact local root counts rho_f(p^k) and Hensel lifting invariance
     rho_f(p^k) = rho_f(p) <= deg(f) for primes p not dividing bad_prod.
  3. Exact explicit Polynomial Belyi maps P in Q[X] and Riemann-Hurwitz radical
     decompositions Q = P(1 - P), R = Q / gcd(Q, Q') asserting:
       - deg(R) == deg(P) + 1
       - F | R in Q[X]
       - Q | R^(2 * deg(P)) in Q[X]
       - Every critical point of P (root of P') divides R
     for concrete degree 2..5 polynomials (including rational-root, binomial, and
     non-binomial irreducible polynomials).
  4. Exact empirical k-free / squarefree counts up to N <= 10,000 compared with
     truncated Euler products (finite-range numerical sanity checks, while the
     asymptotic theorems are formally proved in Lean 4.34.1).
  5. Local obstruction verification for the squarefree quartic
     x^4 + 3 x^2 + 8 (rho(4) = 4, zero squarefree values, positive cubefree count).

What this script does NOT check:
  It does not re-verify the asymptotic Lean 4 proof; that is checked by Lean 4.34.1
  and `leanchecker` on `lean/GranvilleSquarefree/`.
"""

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization (-O).")

from fractions import Fraction
import json
import math
import sys
import time


# ---------------------------------------------------------------------------
# Exact univariate polynomial arithmetic over Q (Fraction)
# Represented as list of Fractions [c_0, c_1, ..., c_d] with c_d != 0 (or [] for 0)
# ---------------------------------------------------------------------------

def poly_trim(p):
    p = [Fraction(c) for c in p]
    while p and p[-1] == 0:
        p.pop()
    return p


def poly_deg(p):
    p = poly_trim(p)
    return len(p) - 1  # -1 for zero polynomial


def poly_add(a, b):
    n = max(len(a), len(b))
    res = [Fraction(0)] * n
    for i in range(len(a)):
        res[i] += a[i]
    for i in range(len(b)):
        res[i] += b[i]
    return poly_trim(res)


def poly_sub(a, b):
    return poly_add(a, [-c for c in b])


def poly_mul(a, b):
    a, b = poly_trim(a), poly_trim(b)
    if not a or not b:
        return []
    res = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, ca in enumerate(a):
        for j, cb in enumerate(b):
            res[i + j] += ca * cb
    return poly_trim(res)


def poly_pow(a, k):
    res = [Fraction(1)]
    base = poly_trim(a)
    e = k
    while e > 0:
        if e & 1:
            res = poly_mul(res, base)
        base = poly_mul(base, base)
        e >>= 1
    return res


def poly_divmod(a, b):
    a, b = poly_trim(a), poly_trim(b)
    assert b, "Division by zero polynomial"
    if len(a) < len(b):
        return [], a
    q = [Fraction(0)] * (len(a) - len(b) + 1)
    r = list(a)
    lb = b[-1]
    db = len(b) - 1
    while r and len(r) - 1 >= db:
        dr = len(r) - 1
        coef = r[-1] / lb
        shift = dr - db
        q[shift] = coef
        for i in range(len(b)):
            r[shift + i] -= coef * b[i]
        r = poly_trim(r)
    return poly_trim(q), r


def poly_gcd(a, b):
    a, b = poly_trim(a), poly_trim(b)
    while b:
        _, r = poly_divmod(a, b)
        a, b = b, r
    if a:
        lc = a[-1]
        a = [c / lc for c in a]
    return a


def poly_deriv(p):
    p = poly_trim(p)
    if len(p) <= 1:
        return []
    return poly_trim([p[i] * i for i in range(1, len(p))])


def poly_comp(p, q):
    """Return p(q(x)) in exact Fraction arithmetic."""
    p = poly_trim(p)
    if not p:
        return []
    res = []
    for c in reversed(p):
        res = poly_add(poly_mul(res, q), [c])
    return res


def poly_eval_int(coeffs, n):
    """Evaluate integer polynomial at integer n using Horner's rule."""
    val = 0
    for c in reversed(coeffs):
        val = val * n + c
    return val


def poly_resultant_exact(f, g):
    """Exact Sylvester resultant Res(f, g) via Fraction Gaussian elimination."""
    f = poly_trim(f)
    g = poly_trim(g)
    df, dg = len(f) - 1, len(g) - 1
    assert df >= 1 and dg >= 1, "Resultant requires non-constant polynomials"
    n = df + dg
    mat = [[Fraction(0)] * n for _ in range(n)]
    f_rev = list(reversed(f))
    g_rev = list(reversed(g))
    for i in range(dg):
        for j, c in enumerate(f_rev):
            mat[i][i + j] = c
    for i in range(df):
        for j, c in enumerate(g_rev):
            mat[dg + i][i + j] = c
    det = Fraction(1)
    for col in range(n):
        piv = None
        for r in range(col, n):
            if mat[r][col] != 0:
                piv = r
                break
        if piv is None:
            return Fraction(0)
        if piv != col:
            mat[col], mat[piv] = mat[piv], mat[col]
            det = -det
        pv = mat[col][col]
        det *= pv
        for r in range(col + 1, n):
            fac = mat[r][col] / pv
            for c in range(col, n):
                mat[r][c] -= fac * mat[col][c]
    return det


def assert_bad_prod_covers_resultant(name, coeffs, bad_prod):
    """Assert Res(f, f') is a nonzero integer whose prime factors all divide bad_prod."""
    res = poly_resultant_exact(coeffs, poly_deriv(coeffs))
    assert res.denominator == 1 and res.numerator != 0, f"{name}: zero or non-integral resultant {res}"
    rem = abs(res.numerator)
    assert bad_prod >= 1
    while True:
        g = math.gcd(rem, bad_prod)
        if g == 1:
            break
        rem //= g
    assert rem == 1, f"{name}: bad_prod={bad_prod} misses prime factor(s) of Res(f,f')={res.numerator} (remaining={rem})"
    return abs(res.numerator)


def verify_belyi_certificate(name, F_coeffs, P_coeffs):
    """Verify in exact Q[X] arithmetic that P is a polynomial Belyi map covering F,
    and that Q = P(1 - P), R = Q / gcd(Q, Q') satisfy:
      1. deg(P) >= 1 and deg(F) >= 1
      2. F is squarefree (gcd(F, F') = 1)
      3. Every critical point of P is a root of Q (rad(P') | R)
      4. deg(R) == deg(P) + 1 (exact Riemann-Hurwitz identity)
      5. F | R in Q[X] with deg(H) == deg(P) + 1 - deg(F)
      6. Q | R^(2 * deg(P)) in Q[X]
    """
    F = poly_trim(F_coeffs)
    P = poly_trim(P_coeffs)
    M = poly_deg(P)
    D = poly_deg(F)
    assert M >= 1, f"{name}: P must be non-constant"
    assert D >= 1, f"{name}: F must be non-constant"
    assert poly_gcd(F, poly_deriv(F)) == [Fraction(1)], f"{name}: F is not squarefree"

    one_minus_P = poly_sub([Fraction(1)], P)
    Q = poly_mul(P, one_minus_P)
    Qp = poly_deriv(Q)
    G = poly_gcd(Q, Qp)
    R, rem_R = poly_divmod(Q, G)
    assert rem_R == [], f"{name}: gcd did not divide Q"

    # Check Belyi critical-value condition: every root of P' is a root of Q,
    # equivalently P' / gcd(P', P'') divides R.
    Pp = poly_deriv(P)
    Pp_rad, rem_ppr = poly_divmod(Pp, poly_gcd(Pp, poly_deriv(Pp)))
    assert rem_ppr == []
    _, rem_crit = poly_divmod(R, Pp_rad)
    assert rem_crit == [], f"{name}: P has critical point outside P^-1({{0, 1}})!"

    # Check exact Riemann-Hurwitz radical degree identity: deg(R) == M + 1
    deg_R = poly_deg(R)
    assert deg_R == M + 1, f"{name}: expected deg(R)={M+1}, got {deg_R}"

    # Check F | R and deg(H) == M + 1 - D
    H, rem_F = poly_divmod(R, F)
    assert rem_F == [], f"{name}: F does not divide R!"
    assert poly_deg(H) == M + 1 - D, f"{name}: deg(H) mismatch"

    # Check Q | R^(2M) directly via exact binary powering modulo Q.
    def poly_pow_mod(base, exp, mod):
        res = [Fraction(1)]
        b = poly_divmod(base, mod)[1]
        e = exp
        while e > 0:
            if e & 1:
                res = poly_divmod(poly_mul(res, b), mod)[1]
            b = poly_divmod(poly_mul(b, b), mod)[1]
            e >>= 1
        return res

    rem_pow = poly_pow_mod(R, 2 * M, Q)
    assert rem_pow == [], f"{name}: Q does not divide R^(2M)!"

    return {
        "name": name,
        "deg_F": D,
        "deg_P": M,
        "deg_R": deg_R,
        "deg_H": poly_deg(H),
        "verified": True,
    }


# ---------------------------------------------------------------------------
# Primes, exact rho_f(p^k), Hensel check, and exact empirical k-free counts
# ---------------------------------------------------------------------------

def sieve_primes(limit):
    is_prime = bytearray(b"\x01") * (limit + 1)
    is_prime[0] = is_prime[1] = 0
    for i in range(2, math.isqrt(limit) + 1):
        if is_prime[i]:
            is_prime[i * i : limit + 1 : i] = bytearray(len(range(i * i, limit + 1, i)))
    return [i for i in range(2, limit + 1) if is_prime[i]]


def rho_exact(coeffs, q):
    cnt = 0
    for a in range(q):
        if poly_eval_int(coeffs, a) % q == 0:
            cnt += 1
    return cnt


def is_kfree_exact(val, k, primes):
    """Exact k-free test for k >= 2: divides out all primes p <= |val|^(1/k), or when
    reduced n < (primes[-1])^(k+1) checks directly via exact integer binary search."""
    assert k >= 2, f"is_kfree_exact requires k >= 2, got k={k}"
    n = abs(val)
    if n == 0:
        return False
    for p in primes:
        pk = p ** k
        if pk > n:
            return True
        if n % p == 0:
            e = 0
            while n % p == 0:
                n //= p
                e += 1
                if e >= k:
                    return False
    pmax = primes[-1]
    assert n < pmax ** (k + 1), f"Need larger prime table for n={n}, pmax={pmax}, k={k}"
    # Since k >= 2, n < pmax^(k+1), and n has no prime factor <= pmax, any k-th power
    # divisor p^k > pmax^k forces n = p^k (a single prime power). Any composite mid > pmax
    # has mid > pmax^2, hence mid^k > pmax^(2k) >= pmax^(k+2) > n.
    lo, hi = pmax + 1, 1 << ((n.bit_length() + k - 1) // k)
    while lo <= hi:
        mid = (lo + hi) // 2
        mk = mid ** k
        if mk == n:
            return False
        elif mk < n:
            lo = mid + 1
        else:
            hi = mid - 1
    return True


def main():
    t0 = time.perf_counter()

    # ------------------------------------------------------------------
    # 1. Exact Polynomial Belyi & Riemann-Hurwitz Certificates in Q[X]
    # ------------------------------------------------------------------
    belyi_cases = [
        # x^2 + 1: P(x) = x^2 + 1 (M = 2, deg R = 3)
        ("x^2 + 1", [1, 0, 1], [1, 0, 1]),
        # x^4 + 1: P(x) = x^4 + 1 (M = 4, deg R = 5)
        ("x^4 + 1", [1, 0, 0, 0, 1], [1, 0, 0, 0, 1]),
        # x^4 + 2: P(x) = (x^4 + 2)/2 (M = 4, deg R = 5)
        ("x^4 + 2", [2, 0, 0, 0, 1], [Fraction(1), 0, 0, 0, Fraction(1, 2)]),
        # x(x - 1)(x - 3): B_{1,2}(x/3) = (1/4) x (3 - x)^2 (M = 3, deg R = 4)
        (
            "x(x-1)(x-3)",
            [0, 3, -4, 1],
            [Fraction(0), Fraction(9, 4), Fraction(-3, 2), Fraction(1, 4)],
        ),
        # Non-binomial irreducible cubic f(x) = x^3 - 3x + 1:
        # f'(x) = 3(x^2 - 1), critical values f(1) = -1, f(-1) = 3, giving T = {-1, 0, 3}.
        # Affine map L(y) = (y + 1)/4 sends T -> {0, 1/4, 1}; composing with
        # B_{1,3}(t) = (256/27) t (1 - t)^3 gives Belyi polynomial P of degree 12.
        (
            "x^3 - 3x + 1",
            [1, -3, 0, 1],
            poly_comp(
                poly_mul(
                    poly_mul([Fraction(256, 27)], [0, 1]),
                    poly_pow([1, -1], 3),
                ),
                poly_comp([Fraction(1, 4), Fraction(1, 4)], [1, -3, 0, 1]),
            ),
        ),
        # Non-binomial quintic f(x) = 2 T_5(x) - 1 = 32x^5 - 40x^3 + 10x - 1:
        # Critical values of Chebyshev T_5 are +-1, so f has critical values {-3, 1}
        # and T = {-3, 0, 1}. Affine map L(y) = (y + 3)/4 sends T -> {0, 3/4, 1};
        # composing with B_{3,1}(t) = (256/27) t^3 (1 - t) gives Belyi P of degree 20.
        (
            "32x^5 - 40x^3 + 10x - 1",
            [-1, 10, 0, -40, 0, 32],
            poly_comp(
                poly_mul(
                    poly_mul([Fraction(256, 27)], [0, 0, 0, 1]),
                    [1, -1],
                ),
                poly_comp([Fraction(3, 4), Fraction(1, 4)], [-1, 10, 0, -40, 0, 32]),
            ),
        ),
    ]

    belyi_results = []
    for name, F_c, P_c in belyi_cases:
        res = verify_belyi_certificate(name, F_c, P_c)
        belyi_results.append(res)

    # ------------------------------------------------------------------
    # 2. Exact Resultant Check & Hensel Lifting: rho_f(p^k) = rho_f(p) <= deg(f)
    # ------------------------------------------------------------------
    hensel_polys = [
        ("x^4 + 1", [1, 0, 0, 0, 1], 2),              # Res(f, f') = 256 = 2^8
        ("x^4 + 2", [2, 0, 0, 0, 1], 2),              # Res(f, f') = 2048 = 2^11
        ("x^5 - x - 1", [-1, -1, 0, 0, 0, 1], 2869),  # Res(f, f') = 2869 = 19 * 151
        ("x^6 + 1", [1, 0, 0, 0, 0, 0, 1], 6),        # Res(f, f') = 46656 = 2^6 * 3^6
        ("x^4 + 3x^2 + 8", [8, 0, 3, 0, 1], 2 * 23),  # Res(f, f') = 67712 = 2^7 * 23^2
    ]
    resultant_checks = 0
    for name, coeffs, bad_prod in hensel_polys:
        assert_bad_prod_covers_resultant(name, coeffs, bad_prod)
        resultant_checks += 1

    primes_small = sieve_primes(40)
    hensel_checks = 0
    for name, coeffs, bad_prod in hensel_polys:
        deg = len(coeffs) - 1
        for p in primes_small:
            if bad_prod % p == 0:
                continue
            r1 = rho_exact(coeffs, p)
            r2 = rho_exact(coeffs, p * p)
            assert r1 == r2, f"Hensel failed for {name} at p={p}: rho(p)={r1}, rho(p^2)={r2}"
            assert r1 <= deg, f"Root bound failed for {name} at p={p}: rho(p)={r1} > {deg}"
            hensel_checks += 1
            if p <= 11:
                r3 = rho_exact(coeffs, p ** 3)
                assert r1 == r3, f"Hensel k=3 failed for {name} at p={p}: rho(p)={r1}, rho(p^3)={r3}"
                hensel_checks += 1

    # ------------------------------------------------------------------
    # 3. Local Obstruction Check: squarefree quartic f(x) = x^4 + 3x^2 + 8
    # ------------------------------------------------------------------
    f_obs = [8, 0, 3, 0, 1]
    assert poly_gcd(f_obs, poly_deriv(f_obs)) == [Fraction(1)]
    assert rho_exact(f_obs, 4) == 4, "Expected rho(4) = 4 for x^4 + 3x^2 + 8"
    assert rho_exact(f_obs, 8) == 2, f"Expected rho(8) = 2 for x^4 + 3x^2 + 8, got {rho_exact(f_obs, 8)}"
    for n in range(1, 1001):
        assert poly_eval_int(f_obs, n) % 4 == 0
    primes_5000 = sieve_primes(5000)
    for p in sieve_primes(50):
        assert rho_exact(f_obs, p ** 3) < p ** 3
    obs_cubefree_1000 = sum(1 for n in range(1, 1001) if is_kfree_exact(poly_eval_int(f_obs, n), 3, primes_5000))
    assert obs_cubefree_1000 > 500

    # ------------------------------------------------------------------
    # 4. Exact Empirical Counts vs Truncated Euler Products (N <= 10,000)
    # ------------------------------------------------------------------
    empirical_cases = [
        ("x^4 + 1", [1, 0, 0, 0, 1], 2, 10000, 2),
        ("x^4 + 2", [2, 0, 0, 0, 1], 2, 10000, 2),
        ("x^5 - x - 1", [-1, -1, 0, 0, 0, 1], 2, 2000, 2869),
        ("x^6 + 1", [1, 0, 0, 0, 0, 0, 1], 2, 1000, 6),
        ("x^4 + 3x^2 + 8", [8, 0, 3, 0, 1], 2, 10000, 46),
        ("x^4 + 3x^2 + 8", [8, 0, 3, 0, 1], 3, 10000, 46),
    ]

    # Prime table up to max |f(N)|^(1/(k+1)): for x^6 + 1 at N = 1000,
    # |f(1000)| = 10^18 + 1 has cube root ~10^6, so sieve up to 1,050,000.
    primes_1m = sieve_primes(1050000)

    empirical_results = []
    for name, coeffs, k, N, bad_prod in empirical_cases:
        cnt = sum(1 for n in range(1, N + 1) if is_kfree_exact(poly_eval_int(coeffs, n), k, primes_1m))
        emp_dens = cnt / N
        # Truncated Euler product over primes <= 1000 (exact rho(p^k) for p <= 50 or p | bad_prod;
        # Hensel lifting gives rho(p^k) = rho(p) for all unramified primes p not dividing Res(f, f')).
        euler_val = 1.0
        for p in sieve_primes(1000):
            if p <= 50 or bad_prod % p == 0:
                r = rho_exact(coeffs, p ** k)
            else:
                r = rho_exact(coeffs, p)
            euler_val *= 1.0 - r / (p ** k)
        diff = abs(emp_dens - euler_val)
        if name == "x^4 + 3x^2 + 8" and k == 2:
            assert cnt == 0 and euler_val == 0.0
        else:
            assert diff < 0.025, f"Empirical vs Euler mismatch for {name} (k={k}): {emp_dens} vs {euler_val}"
        empirical_results.append({
            "name": name,
            "k": k,
            "N": N,
            "count": cnt,
            "empirical_density": round(emp_dens, 6),
            "euler_product_p_le_1000": round(euler_val, 6),
            "abs_diff": round(diff, 6),
        })

    elapsed = time.perf_counter() - t0
    out = {
        "belyi_certificates": belyi_results,
        "resultant_checks": resultant_checks,
        "hensel_exact_checks": hensel_checks,
        "obs_cubefree_1000": obs_cubefree_1000,
        "empirical_vs_euler": empirical_results,
        "elapsed_seconds": round(elapsed, 3),
    }

    print(f"Belyi certificates verified (exact Q[X]): {len(belyi_results)}")
    for r in belyi_results:
        print(f"  {r['name']:24s} deg F={r['deg_F']}, deg P={r['deg_P']:2d}, deg R={r['deg_R']:2d} (=M+1), deg H={r['deg_H']:2d}")
    print(f"Sylvester resultant conductor checks: {resultant_checks}")
    print(f"Hensel lifting exact checks (rho(p^k)=rho(p)<=deg): {hensel_checks}")
    print("Empirical vs truncated Euler product (p <= 1000):")
    for r in empirical_results:
        print(f"  {r['name']:18s} k={r['k']} N={r['N']:5d} count={r['count']:5d} emp={r['empirical_density']:.6f} euler={r['euler_product_p_le_1000']:.6f} diff={r['abs_diff']:.6f}")
    print(f"[VERIFIED] ALL ASSERTIONS ({len(belyi_results)} Belyi certs, {resultant_checks} resultant checks, {hensel_checks} Hensel checks, {len(empirical_results)} empirical checks) in {elapsed:.2f}s")

    if "--json" in sys.argv:
        idx = sys.argv.index("--json")
        with open(sys.argv[idx + 1], "w") as f:
            json.dump(out, f, indent=2)


if __name__ == "__main__":
    main()
