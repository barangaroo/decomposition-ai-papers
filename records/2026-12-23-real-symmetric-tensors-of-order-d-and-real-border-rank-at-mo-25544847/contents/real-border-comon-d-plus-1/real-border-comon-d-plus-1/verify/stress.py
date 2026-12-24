"""Adversarial stress tests for the preprint "Real symmetric tensors of order d and real
border rank at most d+1 have equal ordinary and symmetric border rank".

Pure Python standard library only; exact integer/rational arithmetic (zero floats).
  1. Independent recomputations (different algorithms / representations; check (1a)
     rebuilds the 8x8 Koszul-Ottaviani matrix from its definition in Lemma 10 without
     any code from verify.py and compares det M_8 with the squares of the Pfaffians
     stated in Lemma 10(b)).
  2. Boundary and excluded cases (sharp thresholds and degenerate edges).
  3. Ten targeted mutations across the checks of verify.py.
  4. Refusal of optimized Python execution (-O) on both script and import.
"""

from collections import deque
from fractions import Fraction
from itertools import combinations
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import verify

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

MUTATIONS = 0


def must_fail(label, thunk):
    """A corrupted witness or false statement must be rejected by the checker."""
    global MUTATIONS
    try:
        thunk()
    except (AssertionError, ValueError):
        MUTATIONS += 1
        return
    raise AssertionError(f"mutation accepted: {label}")


# =============================================================================
# 1. Independent Recomputations
# =============================================================================

def independent_recomputation():
    # (1a) Independent rebuild of M_8 from the definition in Lemma 10 (no verify.py code):
    #      cubic coefficients by Gaussian-integer expansion, T_ijk = c_alpha * alpha! / 6,
    #      K(T)_{(i,a),(j,b)} = sum_k eps_ijk T_kab, M_8 = B^T K B for the standard basis of sl_3,
    #      det by fraction-free (Bareiss) elimination; compared with Pf^2 as stated in Lemma 10(b).
    def gi_mul(p, q):
        return (p[0] * q[0] - p[1] * q[1], p[0] * q[1] + p[1] * q[0])

    def lin_power(coeffs, k):
        # coeffs: dict var_index -> Gaussian integer; returns dict exponent-triple -> Gaussian integer
        poly = {(0, 0, 0): (1, 0)}
        for _ in range(k):
            new = {}
            for mon, c in poly.items():
                for vi, a in coeffs.items():
                    m = list(mon)
                    m[vi] += 1
                    m = tuple(m)
                    prod_c = gi_mul(c, a)
                    old = new.get(m, (0, 0))
                    new[m] = (old[0] + prod_c[0], old[1] + prod_c[1])
            poly = new
        return poly

    def add_re(acc, alpha, poly, scale=Fraction(1)):
        # acc += scale * Re(alpha * poly)
        for mon, c in poly.items():
            re_part = alpha[0] * c[0] - alpha[1] * c[1]
            acc[mon] = acc.get(mon, Fraction(0)) + scale * re_part
        return acc

    X_PLUS_IY = {0: (1, 0), 1: (0, 1)}
    X_PLUS_IZ = {0: (1, 0), 2: (0, 1)}

    def cubic_3a(u_, v_, a_, b_):
        acc = add_re({}, (u_, v_), lin_power(X_PLUS_IY, 3))
        return add_re(acc, (a_, b_), lin_power(X_PLUS_IZ, 3))

    def cubic_3b(u_, v_, a_, b_):
        acc = add_re({}, (u_, v_), lin_power(X_PLUS_IY, 3))
        sq = lin_power(X_PLUS_IY, 2)
        times_z = {(m[0], m[1], m[2] + 1): c for m, c in sq.items()}
        return add_re(acc, (a_, b_), times_z)

    def cubic_2a(u_, v_, d1_, d2_):
        acc = add_re({}, (u_, v_), lin_power(X_PLUS_IY, 3))
        acc = add_re(acc, (d1_, 0), lin_power({2: (1, 0)}, 3))
        return add_re(acc, (d2_, 0), lin_power({0: (1, 0), 2: (1, 0)}, 3))

    def cubic_2b(u_, v_, d1_, d2_):
        acc = add_re({}, (u_, v_), lin_power(X_PLUS_IY, 3))
        acc = add_re(acc, (d1_, 0), lin_power({2: (1, 0)}, 3))
        acc[(1, 0, 2)] = acc.get((1, 0, 2), Fraction(0)) + d2_
        return acc

    def sym_tensor(cubic):
        fact = (1, 1, 2, 6)
        Tt = [[[Fraction(0)] * 3 for _ in range(3)] for _ in range(3)]
        for i in range(3):
            for j in range(3):
                for k in range(3):
                    alpha = [0, 0, 0]
                    for idx in (i, j, k):
                        alpha[idx] += 1
                    c = cubic.get(tuple(alpha), Fraction(0))
                    Tt[i][j][k] = c * fact[alpha[0]] * fact[alpha[1]] * fact[alpha[2]] / 6
        return Tt

    def eps(i, j, k):
        return (i - j) * (j - k) * (k - i) // 2

    def unit(i, a):
        m = [[0] * 3 for _ in range(3)]
        m[i][a] = 1
        return m

    def mat_sub(m1, m2):
        return [[m1[r][c] - m2[r][c] for c in range(3)] for r in range(3)]

    SL3 = [mat_sub(unit(0, 0), unit(1, 1)), mat_sub(unit(1, 1), unit(2, 2))]
    SL3 += [unit(i, a) for i in range(3) for a in range(3) if i != a]

    def m8(Tt):
        K = [[sum(eps(i, j, k) * Tt[k][a][b] for k in range(3)) for j in range(3) for b in range(3)]
             for i in range(3) for a in range(3)]
        Bm = [[SL3[p][r // 3][r % 3] for p in range(8)] for r in range(9)]
        KB = [[sum(K[r][s] * Bm[s][q] for s in range(9)) for q in range(8)] for r in range(9)]
        return [[sum(Bm[r][p] * KB[r][q] for r in range(9)) for q in range(8)] for p in range(8)]

    def bareiss_det(mat):
        n = len(mat)
        M = [[Fraction(x) for x in row] for row in mat]
        sign, prev = 1, Fraction(1)
        for k in range(n - 1):
            if M[k][k] == 0:
                swap = next((r for r in range(k + 1, n) if M[r][k] != 0), None)
                if swap is None:
                    return Fraction(0)
                M[k], M[swap] = M[swap], M[k]
                sign = -sign
            for i in range(k + 1, n):
                for j in range(k + 1, n):
                    M[i][j] = (M[i][j] * M[k][k] - M[i][k] * M[k][j]) / prev
            prev = M[k][k]
        return sign * M[n - 1][n - 1]

    samples = [(2, -3, 5, 1, 7, -2), (-1, 4, -2, 3, -5, 3), (1, 0, 0, 2, 1, 1), (3, 1, -4, 2, 2, -7)]
    for (u_, v_, a_, b_, d1_, d2_) in samples:
        cases = [
            (cubic_3a(u_, v_, a_, b_), 3 * (a_ ** 2 + b_ ** 2) * (u_ ** 2 + v_ ** 2)),
            (cubic_3b(u_, v_, a_, b_), Fraction(1, 27) * (a_ ** 2 + b_ ** 2) ** 2),
            (cubic_2a(u_, v_, d1_, d2_), 3 * d1_ * d2_ * (u_ ** 2 + v_ ** 2)),
            (cubic_2b(u_, v_, d1_, d2_), Fraction(1, 3) * d2_ ** 2 * (u_ ** 2 + v_ ** 2)),
        ]
        for cubic, pf_claim in cases:
            Mt = m8(sym_tensor(cubic))
            assert all(Mt[r][c] == -Mt[c][r] for r in range(8) for c in range(8)), "M_8 not skew"
            assert bareiss_det(Mt) == Fraction(pf_claim) ** 2, "independent det M_8 != stated Pf^2"
    # det M_8 vanishes on sums of three cubes of integer linear forms (Lemma 10(a)) and on
    # the imaginary Fermat cubic x^3+y^3+z^3+6xyz (complex rank 3)
    for forms in (((1, 2, -1), (0, 3, 5), (4, -1, 2)), ((2, 0, 1), (1, 1, 1), (-3, 2, 7))):
        cubic = {}
        for (p0, p1, p2) in forms:
            cubic = add_re(cubic, (1, 0), lin_power({0: (p0, 0), 1: (p1, 0), 2: (p2, 0)}, 3))
        assert bareiss_det(m8(sym_tensor(cubic))) == 0, "det M_8 != 0 on a rank-3 cubic"
    fermat_im = {(3, 0, 0): Fraction(1), (0, 3, 0): Fraction(1), (0, 0, 3): Fraction(1), (1, 1, 1): Fraction(6)}
    assert bareiss_det(m8(sym_tensor(fermat_im))) == 0, "det M_8 != 0 on x^3+y^3+z^3+6xyz"

    # (1b) Independent BFS bipartiteness check on Petersen graph KG(5, 2)
    pairs = list(combinations(range(1, 6), 2))
    adj = {i: [] for i in range(len(pairs))}
    for i in range(len(pairs)):
        for j in range(i + 1, len(pairs)):
            if not (set(pairs[i]) & set(pairs[j])):
                adj[i].append(j)
                adj[j].append(i)
    color = {}
    is_bipartite = True
    for start in range(len(pairs)):
        if start in color:
            continue
        color[start] = 0
        q = deque([start])
        while q and is_bipartite:
            cur = q.popleft()
            for nb in adj[cur]:
                if nb not in color:
                    color[nb] = 1 - color[cur]
                    q.append(nb)
                elif color[nb] == color[cur]:
                    is_bipartite = False
                    break
    assert not is_bipartite, "BFS wrongly found KG(5,2) bipartite"

    # (1c) Independent sign-change root isolation (IVT) for Q4=xy Type(ii) resultant polynomial
    def eval_uni(coeffs, xval):
        acc = Fraction(0)
        for c in reversed(coeffs):
            acc = acc * xval + c
        return acc

    for p in (1, 2, 3):
        for q in (1, 2, 3):
            for lam in (1, -1, 2, -3):
                t_val = Fraction(1, 10)
                sgn_c1 = 1 if (p - 1) % 2 == 0 else -1
                sgn_c2 = (1 if lam > 0 else -1) * (1 if (q - 1) % 2 == 0 else -1)
                eps_val = -(sgn_c1 * sgn_c2) * (Fraction(1, 1000) ** 2)
                F = verify.q4_type2_resultant_poly(p, q, lam, t_val, eps_val)
                # Build exact rational probe grid isolating:
                #   - the two roots near 0 (around +-delta = +-1/1000),
                #   - the p-1 roots near i*t (i=1..p-1),
                #   - the q-1 roots near eps/(j*t) (j=1..q-1).
                pts = set()
                # Roots near i*t (scale 1/10)
                for i in range(1, p):
                    c = i * t_val
                    pts.add(c - Fraction(1, 40))
                    pts.add(c + Fraction(1, 40))
                # Two roots near 0 (scale delta ~ 10^-3, or smaller when |c2/c1| differs)
                # Probe geometric grid around 0 on both sides plus tiny neighborhoods of eps/(j*t)
                for k_exp in range(1, 12):
                    g = Fraction(1, 10 ** k_exp)
                    for mult in (1, 2, 3, 5, 7):
                        pts.add(mult * g)
                        pts.add(-mult * g)
                for j in range(1, q):
                    r0 = eps_val / (j * t_val)
                    # r0 has tiny magnitude; bracket by (1 - 1/10)*r0 and (1 + 1/10)*r0
                    pts.add(r0 * Fraction(9, 10))
                    pts.add(r0 * Fraction(11, 10))
                pts.add(Fraction(0))
                grid = sorted(pts)
                vals = [eval_uni(F, xv) for xv in grid]
                # Count strict sign changes on consecutive non-zero grid points
                sign_changes = 0
                prev_s = 0
                for val in vals:
                    if val == 0:
                        sign_changes += 1
                        prev_s = 0
                    else:
                        s = 1 if val > 0 else -1
                        if prev_s != 0 and s != prev_s:
                            sign_changes += 1
                        prev_s = s
                assert sign_changes >= p + q, (
                    f"IVT grid found only {sign_changes} < {p+q} roots for p={p},q={q},lam={lam}"
                )

    # (1d) Independent mod-10007 Gaussian elimination for catalecticant ranks h1, h2 of normal forms
    def mod_rank(mat, mod=10007):
        rows = [[int(x) % mod for x in r] for r in mat]
        nr, nc = len(rows), len(rows[0])
        rk = 0
        for c in range(nc):
            piv = next((r for r in range(rk, nr) if rows[r][c] != 0), None)
            if piv is None:
                continue
            rows[rk], rows[piv] = rows[piv], rows[rk]
            inv = pow(rows[rk][c], mod - 2, mod)
            prow = [(v * inv) % mod for v in rows[rk]]
            rows[rk] = prow
            for r in range(rk + 1, nr):
                fac = rows[r][c]
                if fac:
                    rows[r] = [(rows[r][j] - fac * prow[j]) % mod for j in range(nc)]
            rk += 1
        return rk

    vt3, (x, y, z) = verify.poly_vars(("x", "y", "z"))
    one, two = verify.Poly.const(vt3, 1), verify.Poly.const(vt3, 2)
    for d in (4, 5, 6):
        forms = [
            verify.re_weighted_power(one, two, x, y, d) + z ** d + 3 * (x + z) ** d,
            verify.re_weighted_power(one, two, x, y, d) + z ** d + 3 * x * (z ** (d - 1)),
            verify.re_weighted_power(one, two, x, y, d) + verify.re_weighted_power(two, one, x, z, d),
            verify.re_weighted_power(one, two, x, y, d) + verify.re_weighted_power(two, one, x, y, d - 1) * z,
        ]
        mons_1 = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
        mons_2 = [(2, 0, 0), (1, 1, 0), (1, 0, 1), (0, 2, 0), (0, 1, 1), (0, 0, 2)]
        mons_d1 = [(i, j, d - 1 - i - j) for i in range(d) for j in range(d - i)]
        mons_d2 = [(i, j, d - 2 - i - j) for i in range(d - 1) for j in range(d - 1 - i)]
        for F in forms:
            M1 = [[F.diff("x", ex).diff("y", ey).diff("z", ez).terms.get(m, Fraction(0)) for m in mons_d1]
                  for ex, ey, ez in mons_1]
            M2 = [[F.diff("x", ex).diff("y", ey).diff("z", ez).terms.get(m, Fraction(0)) for m in mons_d2]
                  for ex, ey, ez in mons_2]
            assert mod_rank(M1) == 3 and mod_rank(M2) == 4


# =============================================================================
# 2. Boundary and Excluded Cases
# =============================================================================

def boundary_cases():
    # (2a) Excluded case KG(4, 2) is 2-colorable (the Petersen argument needs r = 5 terms)
    pairs4 = list(combinations(range(1, 5), 2))
    edges4 = [(i, j) for i in range(len(pairs4)) for j in range(i + 1, len(pairs4))
              if not (set(pairs4[i]) & set(pairs4[j]))]
    valid4 = sum(
        1 for mask in range(1 << len(pairs4))
        if all(((mask >> i) & 1) != ((mask >> j) & 1) for i, j in edges4)
    )
    assert valid4 == 8, f"Expected 8 proper 2-colorings of KG(4,2), got {valid4}"

    # (2b) Excluded boundary: II.3b at d = 4 has d_z^2 T == 0 (rank 0 <= 1)
    vt3, (x, y, z) = verify.poly_vars(("x", "y", "z"))
    T3b = verify.re_weighted_power(verify.Poly.const(vt3, 1), verify.Poly.const(vt3, 2), x, y, 4) + \
          verify.re_weighted_power(verify.Poly.const(vt3, 2), verify.Poly.const(vt3, 1), x, y, 3) * z
    assert T3b.diff("z", 2).is_zero(), "II.3b must satisfy d_z^2 T == 0"
    assert not T3b.diff("z").is_zero(), "II.3b must satisfy d_z T != 0"

    # (2c) Boundary case: imaginary Fermat Re((x+iy)^3) + z^3 has Pf(M8) == 0 (complex border rank 3)
    # and its Hessian -216 z (x^2 + y^2) does not split into real linear forms (Remark 1); the real
    # border rank lower bound itself is Lemma 9 (k = 3), proved on paper, not by this check
    F_imfermat = verify.re_weighted_power(verify.Poly.const(vt3, 1), verify.Poly.const(vt3, 0), x, y, 3) + z ** 3
    assert verify.exact_pfaffian(verify.build_aronhold_m8_poly(F_imfermat), vt3).is_zero()
    H_im = verify.hessian_det_3(F_imfermat)
    assert H_im == -216 * z * (x ** 2 + y ** 2)
    for xv in range(-3, 4):
        for yv in range(-3, 4):
            if xv != 0 or yv != 0:
                assert H_im.eval_dict({"x": xv, "y": yv, "z": 1}) < 0
    # Slice test of the k = 3 proof of Lemma 9: for x^3 - 3 x y^2 + z^3 the matrix
    # N = F_g F_h^{-1} (g = (0,1,0), h = (1,0,1), contraction in the third slot) has
    # characteristic polynomial t^3 + t, whose roots i, -i are not real.
    coeffs = {(3, 0, 0): Fraction(1), (1, 2, 0): Fraction(-3), (0, 0, 3): Fraction(1)}
    fact = (1, 1, 2, 6)

    def tens(i, j, k):
        al = [0, 0, 0]
        for idx in (i, j, k):
            al[idx] += 1
        return coeffs.get(tuple(al), Fraction(0)) * fact[al[0]] * fact[al[1]] * fact[al[2]] / 6

    def slice_at(g):
        return [[sum(tens(i, j, k) * g[k] for k in range(3)) for j in range(3)] for i in range(3)]

    def det3(m):
        return (m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1])
                - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0])
                + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0]))

    def inv3(m):
        dt = det3(m)
        assert dt != 0
        cof = [[(m[(c + 1) % 3][(r + 1) % 3] * m[(c + 2) % 3][(r + 2) % 3]
                 - m[(c + 1) % 3][(r + 2) % 3] * m[(c + 2) % 3][(r + 1) % 3]) for c in range(3)] for r in range(3)]
        return [[cof[r][c] / dt for c in range(3)] for r in range(3)]

    Sg, Sh = slice_at((0, 1, 0)), slice_at((1, 0, 1))
    Sh_inv = inv3(Sh)
    assert all(sum(Sh[r][s] * Sh_inv[s][c] for s in range(3)) == (1 if r == c else 0)
               for r in range(3) for c in range(3))
    N = [[sum(Sg[r][s] * Sh_inv[s][c] for s in range(3)) for c in range(3)] for r in range(3)]
    tr = N[0][0] + N[1][1] + N[2][2]
    m2 = sum(N[r][r] * N[c][c] - N[r][c] * N[c][r] for r in range(3) for c in range(r + 1, 3))
    assert (tr, m2, det3(N)) == (0, 1, 0), "char poly of N is not t^3 + t"

    # (2d) Sharp equality of Macaulay Sperner bound at even k = 6: 2*(6//2) + 1 = 7 == k + 1
    assert 2 * (6 // 2) + 1 == 6 + 1

    # (2e) Q1 = x^2 + y^2 + z^2 strictly positive on all nonzero integer triples in [-3,3]^3
    for xv in range(-3, 4):
        for yv in range(-3, 4):
            for zv in range(-3, 4):
                if (xv, yv, zv) != (0, 0, 0):
                    assert xv * xv + yv * yv + zv * zv > 0


# =============================================================================
# 3. Real Mutations (at least 10 across every module)
# =============================================================================

def mutations():
    # M1: Wrong x^3 coefficient in Weierstrass limit
    must_fail("Weierstrass wrong x^3 coeff", lambda: verify.verify_weierstrass_cubic_limit(coeff_x3=-5))

    # M2: Wrong sign in II.3a Pfaffian identity
    must_fail("Aronhold II.3a wrong sign", lambda: verify.verify_aronhold_pfaffian_identities(sign_override="3a"))

    # M3: Broken skew-symmetry in M_8
    def break_skew():
        vt, (x, y, z) = verify.poly_vars(("x", "y", "z"))
        M8 = verify.build_aronhold_m8_poly(x * y * z)
        M8[0][1] = M8[0][1] + verify.Poly.const(vt, 1)
        verify.exact_pfaffian(M8, vt)
    must_fail("M8 broken skew-symmetry", break_skew)

    # M4: Wrong coefficient in II.2b Hessian boundary identity
    must_fail("Cubic Hessian wrong coeff", lambda: verify.verify_cubic_hessian_identities(coeff_2b=-70))

    # M5: Petersen check with n_terms = 4 (where 2-colorings exist)
    must_fail("Petersen KG(4,2) 2-colorable", lambda: verify.verify_petersen_and_rank2(n_terms=4))

    # M6: Wrong sign in Brahmagupta-Fibonacci identity
    must_fail("Brahmagupta-Fibonacci wrong sign", lambda: verify.verify_ii3b_2slot_obstruction(bf_sign=-1))

    # M7: Wrong sign of eps in Q4=xy Type(ii) smoothing (loses the 2 real roots near the origin)
    must_fail("Q4 Type(ii) wrong eps sign", lambda: verify.verify_five_conics_smoothability(force_wrong_eps_sign=True))

    # M8: Non-squarefree polynomial passed to Sturm real-root counter
    must_fail("Sturm non-squarefree poly", lambda: verify.sturm_real_root_count([1, -2, 1]))

    # M9: Tightened Sperner bound fails at even k = 6
    must_fail("Macaulay Sperner slack=1", lambda: verify.verify_macaulay_wlp_and_normal_forms(sperner_slack=1))

    # M10: Wrong quadric x^2 + y^2 - z^2 claimed to annihilate II.3a
    def wrong_annihilator():
        vt3, (x, y, z) = verify.poly_vars(("x", "y", "z"))
        one, two = verify.Poly.const(vt3, 1), verify.Poly.const(vt3, 2)
        T3a = verify.re_weighted_power(one, two, x, y, 4) + verify.re_weighted_power(two, one, x, z, 4)
        bad_q = x ** 2 + y ** 2 - z ** 2
        acc = verify.Poly.const(vt3, 0)
        for (ex, ey, ez), c in bad_q.terms.items():
            acc = acc + c * T3a.diff("x", ex).diff("y", ey).diff("z", ez)
        assert acc.is_zero(), "bad quadric did not annihilate II.3a"
    must_fail("II.3a wrong apolar quadric", wrong_annihilator)


# =============================================================================
# 4. Refusal of python -O (script execution and module import)
# =============================================================================

def optimized_python_refused():
    r1 = subprocess.run([sys.executable, "-O", str(HERE / "verify.py")], capture_output=True, text=True)
    assert r1.returncode != 0 and "Verification requires assertions" in r1.stderr, f"verify.py -O failed: {r1.stderr}"

    r2 = subprocess.run([sys.executable, "-O", str(HERE / "stress.py")], capture_output=True, text=True)
    assert r2.returncode != 0 and "Verification requires assertions" in r2.stderr, f"stress.py -O failed: {r2.stderr}"

    r3 = subprocess.run(
        [sys.executable, "-O", "-c", f"import sys; sys.path.insert(0, {str(HERE)!r}); import verify"],
        capture_output=True, text=True,
    )
    assert r3.returncode != 0 and "Verification requires assertions" in r3.stderr, f"import -O failed: {r3.stderr}"


if __name__ == "__main__":
    independent_recomputation()
    boundary_cases()
    mutations()
    optimized_python_refused()
    assert MUTATIONS == 10, f"Expected 10 mutations, got {MUTATIONS}"
    print(f"Stress verification complete: independent recomputations, boundary checks, {MUTATIONS} mutations rejected, and python -O refusal all verified.")
