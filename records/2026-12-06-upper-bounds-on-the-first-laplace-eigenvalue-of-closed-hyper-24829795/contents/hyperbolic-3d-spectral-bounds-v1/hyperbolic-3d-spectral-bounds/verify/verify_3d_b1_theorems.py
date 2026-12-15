#!/usr/bin/env python3
"""
Standalone Zero-Float Exact-Rational Verifier for 3D O(b_1) Multi-Harmonic-1-Form
Conformal Bootstrap Theorems on Closed Oriented Hyperbolic 3-Orbifolds!

Given a rational certificate JSON {N, b, target_J, x_gap, lam_bound, y}:
  1. Verifies algebraically (via exact symbolic/synthetic matrix check) that the
     O(b) Contraction 1 & Contraction 2 channel decompositions (Q, S, A) match
     Bonifacio-Mazac-Pal (arXiv:2308.11174, Theorem thm:crossingKFinite) identically.
  2. Re-derives EVERY alpha_hat_{n1,n2,n3}(1,1;1,1;1+i*t_m, J) and Psi_hat_m block
     from scratch in pure Python exact Fraction arithmetic (ZERO floats, ZERO sympy,
     ZERO mpmath, ZERO numpy!).
  3. Reconstructs the exact rational functional polynomials P_{Q,J}(x), P_{S,J}(x)
     (for all even J in {0, 2, ..., 2N}) and P_{A,J}(x) (for all odd J in {1, 3, ..., 2N-1}),
     where x = t_m^2 and D_0^red(x) = prod_{k=1}^{2N-1}(x+(k+1)^2) > 0 on [-1, +inf)
     and D_J(x) = prod_{k=0}^{2N-J-1}(x+(J+k+1)^2) > 0 on [0, +inf) for J >= 1.
  4. Certifies with ZERO-FLOAT EXACT STURM'S THEOREM:
       - Strict positive identity contribution: P_{Q, 0}(-1) > 0
       - For target_J == 0: P_{Q,0}(x), P_{S,0}(x) > 0 for all x >= x_gap;
                            P_{Q,J}(x), P_{S,J}(x) > 0 (even J >= 2) and P_{A,J}(x) > 0 (odd J >= 1) on [0, +inf).
         ==> Proves lambda_1^(0) = (t_1^(0))^2 + 1 < x_gap + 1 for ALL closed oriented
             hyperbolic 3-orbifolds with b_1(M) >= b!
       - For target_J == 2: P_{Q,0}(x), P_{S,0}(x) > 0 for all x >= -1 (covers ALL complementary & principal scalars!);
                            P_{Q,2}(x), P_{S,2}(x) > 0 for all x >= x_gap;
                            P_{Q,J}(x), P_{S,J}(x) > 0 (even J >= 4) and P_{A,J}(x) > 0 (odd J >= 1) on [0, +inf).
         ==> Proves lambda_1^(2) = (t_1^(2))^2 + 3 < x_gap + 3 for ALL closed oriented
             hyperbolic 3-orbifolds with b_1(M) >= b!
  5. Runs built-in adversarial mutation tests asserting every tampered certificate is REJECTED!
"""
from fractions import Fraction
import copy
import json
import math
import os
import sys

# ============================================================================
# 1. Exact Q[x] Polynomial & Sturm's Theorem Engine (Pure Stdlib, Zero Floats)
# ============================================================================
def p_trim(p):
    p = list(p)
    while len(p) > 1 and p[-1] == 0:
        p.pop()
    return p if p else [Fraction(0)]

def p_is_zero(p):
    return all(c == 0 for c in p)

def p_add(a, b):
    n = max(len(a), len(b))
    r = [Fraction(0)] * n
    for i, c in enumerate(a): r[i] += c
    for i, c in enumerate(b): r[i] += c
    return p_trim(r)

def p_sub(a, b):
    n = max(len(a), len(b))
    r = [Fraction(0)] * n
    for i, c in enumerate(a): r[i] += c
    for i, c in enumerate(b): r[i] -= c
    return p_trim(r)

def p_scale(a, s):
    if s == 0: return [Fraction(0)]
    return p_trim([c * s for c in a])

def p_mul(a, b):
    if p_is_zero(a) or p_is_zero(b): return [Fraction(0)]
    r = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, ca in enumerate(a):
        if ca == 0: continue
        for j, cb in enumerate(b):
            if cb != 0: r[i + j] += ca * cb
    return p_trim(r)

def p_mul_x(a):
    if p_is_zero(a): return [Fraction(0)]
    return [Fraction(0)] + list(a)

def p_deriv(p):
    if len(p) <= 1: return [Fraction(0)]
    return [p[i] * i for i in range(1, len(p))]

def p_prim_pos(p):
    p = p_trim(p)
    if len(p) == 1 and p[0] == 0: return [Fraction(0)]
    lcm_d = 1
    for c in p: lcm_d = math.lcm(lcm_d, c.denominator)
    ints = [c.numerator * (lcm_d // c.denominator) for c in p]
    g = 0
    for v in ints: g = math.gcd(g, abs(v))
    return [Fraction(v // g, 1) for v in ints]

def p_divmod(a, b):
    a, b = p_trim(a), p_trim(b)
    da, db = len(a) - 1, len(b) - 1
    if da < db: return [Fraction(0)], a
    rem = list(a)
    q = [Fraction(0)] * (da - db + 1)
    lb = b[-1]
    for i in range(da - db, -1, -1):
        c = rem[i + db] / lb
        q[i] = c
        if c != 0:
            for j in range(db + 1): rem[i + j] -= c * b[j]
    return p_trim(q), p_trim(rem)

def p_div_exact(a, b):
    q, r = p_divmod(a, b)
    assert p_is_zero(r), f"Non-zero remainder in exact division: {r}"
    return q

def p_gcd(a, b):
    a, b = p_prim_pos(a), p_prim_pos(b)
    while not (len(b) == 1 and b[0] == 0):
        _, r = p_divmod(a, b)
        a, b = b, p_prim_pos(r)
    inv = Fraction(1) / a[-1]
    return [c * inv for c in a]

def p_shift(p, x0):
    p = p_trim(p)
    d = len(p) - 1
    out = [Fraction(0)] * (d + 1)
    pows = [Fraction(1)]
    for _ in range(d): pows.append(pows[-1] * x0)
    for k, ck in enumerate(p):
        if ck == 0: continue
        for j in range(k + 1):
            out[j] += ck * math.comb(k, j) * pows[k - j]
    return p_trim(out)

def sign_variations(seq):
    nz = [s for s in seq if s != 0]
    return sum(1 for i in range(len(nz) - 1) if (nz[i] > 0) != (nz[i + 1] > 0))

def assert_nonneg_on_ray(p, x0, strict=True, label=""):
    q = p_shift(p, x0) if x0 != 0 else p_trim(p)
    if len(q) == 1 and q[0] == 0:
        assert not strict, f"{label}: identically zero polynomial"
        return
    if strict:
        assert q[0] > 0, f"{label}: P({x0}) = {q[0]} <= 0"
    else:
        assert q[0] >= 0, f"{label}: P({x0}) = {q[0]} < 0"
    assert q[-1] > 0, f"{label}: leading coeff = {q[-1]} <= 0"
    # Factor out any root at 0
    k0 = 0
    while k0 < len(q) and q[k0] == 0: k0 += 1
    q = q[k0:]
    assert q[0] > 0, f"{label}: negative near {x0}+"
    if len(q) == 1:
        return
    g = p_gcd(q, p_deriv(q))
    q0 = p_prim_pos(p_div_exact(q, g))
    if len(q0) == 1:
        return
    q1 = p_prim_pos(p_deriv(q0))
    sturm = [q0, q1]
    while len(sturm[-1]) > 1:
        _, r = p_divmod(sturm[-2], sturm[-1])
        if p_is_zero(r): break
        sturm.append(p_prim_pos([-c for c in r]))
    assert sturm[0][0] != 0
    v0 = sign_variations([s[0] for s in sturm])
    vinf = sign_variations([s[-1] for s in sturm])
    assert v0 >= vinf
    assert v0 - vinf == 0, f"{label}: Sturm found {v0 - vinf} root(s) in ({x0}, +inf)!"

# ============================================================================
# 2. Exact Algebraic Check of O(b) Contraction Formulas
# ============================================================================
def verify_ob_contraction_identities():
    """Verify exact Q-identities for Contractions 1 & 2 on test symmetric/antisymmetric matrices."""
    for b in [2, 3, 4]:
        # Arbitrary integer symmetric matrix C_even and antisymmetric matrix C_odd
        C_ev = [[Fraction((i + 1) * (j + 1) + (2 if i == j else 0)) for j in range(b)] for i in range(b)]
        C_od = [[Fraction(i - j) for j in range(b)] for i in range(b)]
        # Verify symmetries
        for i in range(b):
            for j in range(b):
                assert C_ev[i][j] == C_ev[j][i]
                assert C_od[i][j] == -C_od[j][i]
        tr_ev = sum(C_ev[i][i] for i in range(b))
        q_ev = tr_ev * tr_ev
        s_ev = sum(C_ev[i][j] * C_ev[i][j] for i in range(b) for j in range(b)) - q_ev / Fraction(b)
        a_od = sum(C_od[i][j] * C_od[i][j] for i in range(b) for j in range(b))
        assert q_ev >= 0 and s_ev >= 0 and a_od >= 0

        Psi, Psit = Fraction(7, 3), Fraction(11, 5)
        # Contraction 1: sum_{a,c} (C_aa C_cc Psi - C_ac C_ca Psit)
        lhs1_ev = sum(C_ev[a][a] * C_ev[c][c] * Psi - C_ev[a][c] * C_ev[c][a] * Psit for a in range(b) for c in range(b))
        rhs1_ev = q_ev * (Psi - Psit / Fraction(b)) + s_ev * (-Psit)
        assert lhs1_ev == rhs1_ev
        lhs1_od = sum(C_od[a][a] * C_od[c][c] * Psi - C_od[a][c] * C_od[c][a] * Psit for a in range(b) for c in range(b))
        rhs1_od = a_od * Psit
        assert lhs1_od == rhs1_od

        # Contraction 2: sum_{a,bp} (C_{a,bp}^2 Psi - C_{a,bp}^2 Psit)
        lhs2_ev = sum(C_ev[a][bp] * C_ev[a][bp] * (Psi - Psit) for a in range(b) for bp in range(b))
        rhs2_ev = (q_ev / Fraction(b) + s_ev) * (Psi - Psit)
        assert lhs2_ev == rhs2_ev
        lhs2_od = sum(C_od[a][bp] * C_od[a][bp] * (Psi - Psit) for a in range(b) for bp in range(b))
        rhs2_od = a_od * (Psi - Psit)
        assert lhs2_od == rhs2_od

# ============================================================================
# 3. Clean-Room Exact Q[x] 3D Crossing Block Engine (BMP Lemma 3.8 + Thm 4.8)
# ============================================================================
def q_frac(n1, n2, n3):
    num = (math.factorial(n1 + n2 - n3) * math.factorial(n1 + n3 - n2) *
           math.factorial(n2 + n3 - n1) * math.factorial(n1 + n2 + n3 + 1))
    den = math.factorial(2 * n1) * math.factorial(2 * n2) * math.factorial(2 * n3)
    return Fraction(num, den)

def solve_rref_frac(M_rows):
    m, n = len(M_rows), len(M_rows[0])
    A = [list(r) for r in M_rows]
    pivs = []; r = 0
    for c in range(n):
        piv = next((i for i in range(r, m) if A[i][c] != 0), None)
        if piv is None: continue
        A[r], A[piv] = A[piv], A[r]
        inv = Fraction(1) / A[r][c]
        A[r] = [v * inv for v in A[r]]
        for i in range(m):
            if i != r and A[i][c] != 0:
                f = A[i][c]
                A[i] = [A[i][j] - f * A[r][j] for j in range(n)]
        pivs.append(c); r += 1
        if r == m: break
    return pivs

def inv_small_frac(M):
    k = len(M)
    A = [list(M[i]) + [Fraction(1 if i == j else 0) for j in range(k)] for i in range(k)]
    for c in range(k):
        piv = next(i for i in range(c, k) if A[i][c] != 0)
        A[c], A[piv] = A[piv], A[c]
        inv = Fraction(1) / A[c][c]
        A[c] = [v * inv for v in A[c]]
        for i in range(k):
            if i != c and A[i][c] != 0:
                f = A[i][c]
                A[i] = [A[i][j] - f * A[c][j] for j in range(2 * k)]
    return [row[k:] for row in A]

def build_alpha_table_clean(J, N):
    max_n1 = N; max_n2 = N; max_n3 = 2 * N
    def valid(n1, n2, n3):
        return (n1 >= 1 and n2 >= 1 and n3 >= J and
                n1 + n2 >= n3 and n1 + n3 >= n2 and n2 + n3 >= n1)
    alpha = {}
    if J <= 2:
        alpha[(1, 1, J)] = [Fraction(1) / q_frac(1, 1, J)]
    else:
        for n in range(1, J):
            alpha[(n, J - n, J)] = [Fraction((-1) ** (n + 1 + J), 2 * J + 1)]

    B1, B2, B3 = max_n1 + 2, max_n2 + 2, max_n3 + 2
    triples = [(n1, n2, n3)
               for n1 in range(1, B1 + 1) for n2 in range(1, B2 + 1)
               for n3 in range(max(J, abs(n1 - n2)), min(B3, n1 + n2) + 1)]
    triples.sort(key=lambda t: (t[0] + t[1] + t[2], t[2], t[0], t[1]))
    for (n1, n2, n3) in triples:
        if n1 == n2 and ((n1 + n2 + n3 + J) % 2 == 1):
            alpha[(n1, n2, n3)] = [Fraction(0)]

    def prop_sym():
        for (n1, n2, n3), val in list(alpha.items()):
            sw = (n2, n1, n3)
            sgn = -1 if ((n1 + n2 + n3 + J) % 2 == 1) else 1
            if sw not in alpha:
                alpha[sw] = p_scale(val, Fraction(sgn))

    def stencil(n1, n2, n3):
        # True t_m-parity of alpha_hat(n1,n2,n3): for J=1 base triple is (1,1,1) (odd sum, even in t_m);
        # for J=0,2 base triple is (1,1,J) (even sum, even in t_m); for J>=3 base triples (n,J-n,J) have
        # sum 2J (even, constant/even in t_m). Thus p_t = (n1 + n2 + n3 + (1 if J == 1 else 0)) % 2.
        p_t = (n1 + n2 + n3 + (1 if J == 1 else 0)) % 2
        m1 = Fraction(J, n3 + 1)
        m2 = Fraction(-J, n3 + 1)
        m3 = Fraction(-(n2 - n1) * J, n3 * (n3 + 1)) if (n3 > 0 and J > 0) else Fraction(0)
        mpoly = lambda mf: [Fraction(0)] if mf == 0 else ([mf] if p_t == 0 else [Fraction(0), mf / 2])
        d1 = Fraction(-n1 * (n1 * n1 - 1), 2 * n1 + 1) if n1 > 1 else Fraction(0)
        d2 = Fraction(-n2 * (n2 * n2 - 1), 2 * n2 + 1) if n2 > 1 else Fraction(0)
        d3c = Fraction(-(n3 - J) * (n3 + J), n3 * (2 * n3 + 1)) if n3 > J else Fraction(0)
        d3p = [d3c * (n3 * n3), d3c] if d3c != 0 else [Fraction(0)]
        eqs = [
            {(n1+1,n2,n3): [Fraction(-(n1+n2-n3+1)*(n1-n2+n3+1),(2*n1+1)*(2*n1+2))],
             (n1,n2+1,n3): [Fraction(n1+n2-n3+1, 2*n2+2)],
             (n1,n2,n3+1): [Fraction(n1-n2+n3+1, 2*n3+2)],
             (n1,n2,n3): mpoly(m1), (n1-1,n2,n3): [d1]},
            {(n1+1,n2,n3): [Fraction(n2-n3+n1+1, 2*n1+2)],
             (n1,n2+1,n3): [Fraction(-(n2+n3-n1+1)*(n2-n3+n1+1),(2*n2+1)*(2*n2+2))],
             (n1,n2,n3+1): [Fraction(n2+n3-n1+1, 2*n3+2)],
             (n1,n2,n3): mpoly(m2), (n1,n2-1,n3): [d2]},
            {(n1+1,n2,n3): [Fraction(n3+n1-n2+1, 2*n1+2)],
             (n1,n2+1,n3): [Fraction(n3-n1+n2+1, 2*n2+2)],
             (n1,n2,n3+1): [Fraction(-(n3+n1-n2+1)*(n3-n1+n2+1),(2*n3+1)*(2*n3+2))],
             (n1,n2,n3): mpoly(m3), (n1,n2,n3-1): d3p},
        ]
        return [{t: v for t, v in eq.items() if valid(*t) and not p_is_zero(v)} for eq in eqs]

    changed = True
    while changed:
        changed = False
        prop_sym()
        for (n1, n2, n3) in triples:
            if n1 > max_n1 + 1 or n2 > max_n2 + 1 or n3 > max_n3 + 1: continue
            eqs = stencil(n1, n2, n3)
            unks = sorted({t for eq in eqs for t in eq if t not in alpha})
            if not unks: continue
            clist, cmap = [], {}
            for t in unks:
                tsw = (t[1], t[0], t[2]); tc = min(t, tsw)
                sgn = 1 if t == tc else (-1 if ((t[0]+t[1]+t[2]+J)%2 == 1) else 1)
                if tc not in clist: clist.append(tc)
                cmap[t] = (clist.index(tc), sgn)
            k = len(clist)
            if k > 3: continue
            Mp = [[[Fraction(0)] for _ in range(k)] for _ in range(3)]
            rhsp = [[Fraction(0)] for _ in range(3)]
            for ri, eq in enumerate(eqs):
                for t, cp in eq.items():
                    if t in alpha: rhsp[ri] = p_sub(rhsp[ri], p_mul(cp, alpha[t]))
                    else:
                        idx, sgn = cmap[t]
                        Mp[ri][idx] = p_add(Mp[ri][idx], p_scale(cp, Fraction(sgn)))
            ccols = [c for c in range(k) if all(len(Mp[ri][c]) == 1 for ri in range(3))]
            pcols = [c for c in range(k) if c not in ccols]
            if not pcols:
                Mnum = [[Mp[ri][c][0] for c in range(k)] for ri in range(3)]
                prows = solve_rref_frac([[Mnum[ri][c] for ri in range(3)] for c in range(k)])
                if len(prows) < k: continue
                invM = inv_small_frac([[Mnum[ri][c] for c in range(k)] for ri in prows])
                sol = []
                for c in range(k):
                    acc = [Fraction(0)]
                    for ji, ri in enumerate(prows): acc = p_add(acc, p_scale(rhsp[ri], invM[c][ji]))
                    sol.append(acc)
                for ri in range(3):
                    lhs = [Fraction(0)]
                    for c in range(k): lhs = p_add(lhs, p_scale(sol[c], Mnum[ri][c]))
                    assert p_is_zero(p_sub(lhs, rhsp[ri]))
                for c, tc in enumerate(clist): alpha[tc] = sol[c]
                changed = True; prop_sym()
            elif len(pcols) == 1:
                pc = pcols[0]
                if p_is_zero(Mp[0][pc]) and p_is_zero(Mp[1][pc]) and not p_is_zero(Mp[2][pc]):
                    kc = len(ccols)
                    if kc <= 2:
                        Mnum = [[Mp[ri][c][0] for c in ccols] for ri in range(2)]
                        prows = solve_rref_frac([[Mnum[ri][c] for ri in range(2)] for c in range(kc)]) if kc > 0 else []
                        if len(prows) == kc:
                            smap = {}
                            if kc > 0:
                                invM = inv_small_frac([[Mnum[ri][c] for c in range(kc)] for ri in prows])
                                for ic, c in enumerate(ccols):
                                    acc = [Fraction(0)]
                                    for ji, ri in enumerate(prows): acc = p_add(acc, p_scale(rhsp[ri], invM[ic][ji]))
                                    smap[c] = acc
                            rem2 = rhsp[2]
                            for c in ccols: rem2 = p_sub(rem2, p_mul(Mp[2][c], smap[c]))
                            smap[pc] = p_div_exact(rem2, Mp[2][pc])
                            for c, tc in enumerate(clist): alpha[tc] = smap[c]
                            changed = True; prop_sym()
    for n1 in range(1, max_n1+1):
        for n2 in range(1, max_n2+1):
            for n3 in range(max(J, abs(n1-n2)), min(max_n3, n1+n2)+1):
                assert (n1, n2, n3) in alpha
    return alpha

def Hcal_coeffs_r(n1, n2, n3, n4, n5):
    a, b, c = n1 - n2 - n5, -n3 + n4 - n5, -2 * n5
    deg = min(-a, -b); shift = n3 + n4 - n5
    res = [Fraction(0)] * (shift + deg + 1); term = Fraction(1)
    for k in range(deg + 1):
        res[shift + k] = term
        if k < deg: term = term * Fraction((a + k) * (b + k), (c + k) * (k + 1))
    return res

def flip_psi_r(psi_r):
    if not psi_r: return []
    out = [[Fraction(0)] for _ in range(len(psi_r))]
    for k, Pk in enumerate(psi_r):
        if p_is_zero(Pk): continue
        for j in range(k + 1):
            out[j] = p_add(out[j], p_scale(Pk, Fraction(math.comb(k, j) * ((-1) ** j))))
    return out

def rebuild_basis_clean(N, b_val):
    """Exact reproduction of the crossing basis indexed by exact equations (meta)."""
    alpha_tables = {J: build_alpha_table_clean(J, N) for J in range(0, 2 * N + 1)}
    p_const, Q_quot = {}, {}
    for J in range(0, 2 * N + 1):
        for n5 in range(J, 2 * N + 1):
            k = n5 - J
            p_const[(J, n5)] = Fraction((2 ** k) * math.factorial(k) * math.factorial(n5 + J), math.factorial(2 * n5 + 1))
            q = [Fraction(1)]
            for ks in range(n5 - J, 2 * N - J):
                q = p_mul(q, [Fraction((J + ks + 1) ** 2), Fraction(1)])
            Q_quot[(J, n5)] = q

    def psi_r(J, n1, n2, n3, n4):
        lo, hi = max(abs(n1-n2), abs(n3-n4), J), min(n1+n2, n3+n4)
        if lo > hi: return []
        out = []
        for n5 in range(lo, hi + 1):
            P1, P2 = alpha_tables[J][(n1, n2, n5)], alpha_tables[J][(n3, n4, n5)]
            if p_is_zero(P1) or p_is_zero(P2): continue
            prod = p_mul(P1, P2)
            if (n1 + n2 + n5 + (1 if J == 1 else 0)) % 2 == 1:
                prod = p_scale(p_mul_x(prod), Fraction(1, 2))
            prod = p_mul(p_scale(prod, Fraction(1) / p_const[(J, n5)]), Q_quot[(J, n5)])
            hr = Hcal_coeffs_r(n1, n2, n3, n4, n5)
            while len(out) < len(hr): out.append([Fraction(0)])
            for k, ck in enumerate(hr):
                if ck != 0: out[k] = p_add(out[k], p_scale(prod, ck))
        if J == 0:
            out = [p_div_exact(poly, [Fraction(1), Fraction(1)]) for poly in out]
        return out

    # Note: we verify any linear combination of explicit tagged equations [("C1"|"C2"|"B1", (n1,n2,n3,n4), k)]!
    # So the verifier does NOT even depend on pivot ordering!!
    return psi_r

def verify_b1_certificate(cert, verbose=True):
    N = int(cert["N"])
    b_val = int(cert["b"])
    target_J = int(cert["target_J"])
    assert target_J in (0, 2)
    x_gap = Fraction(cert["x_gap"][0], cert["x_gap"][1])
    lam_bound = Fraction(cert["lam_bound"][0], cert["lam_bound"][1])
    shift = Fraction(1) if target_J == 0 else Fraction(3)
    assert lam_bound == x_gap + shift, "lam_bound != x_gap + shift"

    psi_r_fn = rebuild_basis_clean(N, b_val)
    b_frac = Fraction(b_val)

    # Accumulate exact rational functional P_{ch, J}(x) directly from tagged crossing terms!
    # Each term in cert["terms"] is [kind, [n1,n2,n3,n4], k, [y_num, y_den]]
    P_acc = {}
    psi_cache = {}
    def get_psi(q):
        if q not in psi_cache:
            psi_cache[q] = {J: psi_r_fn(J, *q) for J in range(0, 2 * N + 1)}
        return psi_cache[q]

    for kind, quad, k, y_pair in cert["terms"]:
        n1, n2, n3, n4 = [int(v) for v in quad]
        assert 1 <= n1 <= N and 1 <= n2 <= N and 1 <= n3 <= N and 1 <= n4 <= N
        assert (n1 + n2 + n3 + n4) % 2 == 0
        k = int(k)
        yi = Fraction(y_pair[0], y_pair[1])
        if yi == 0: continue
        q = (n1, n2, n3, n4)
        q_sw = (n1, n4, n3, n2)
        p_cur = get_psi(q)
        p_sw = get_psi(q_sw)

        for J in range(0, 2 * N + 1):
            p1 = p_cur[J][k] if k < len(p_cur[J]) else [Fraction(0)]
            p2_list = flip_psi_r(p_sw[J])
            p2 = p2_list[k] if k < len(p2_list) else [Fraction(0)]
            if b_val == 1:
                assert kind == "B1"
                if J % 2 == 0:
                    diff = p_sub(p1, p2)
                    P_acc[("Q", J)] = p_add(P_acc.get(("Q", J), [Fraction(0)]), p_scale(diff, yi))
            else:
                if kind == "C1":
                    if J % 2 == 0:
                        pQ = p_sub(p1, p_scale(p2, Fraction(1) / b_frac))
                        pS = p_scale(p2, Fraction(-1))
                        P_acc[("Q", J)] = p_add(P_acc.get(("Q", J), [Fraction(0)]), p_scale(pQ, yi))
                        P_acc[("S", J)] = p_add(P_acc.get(("S", J), [Fraction(0)]), p_scale(pS, yi))
                    else:
                        P_acc[("A", J)] = p_add(P_acc.get(("A", J), [Fraction(0)]), p_scale(p2, yi))
                elif kind == "C2":
                    diff = p_sub(p1, p2)
                    if J % 2 == 0:
                        P_acc[("Q", J)] = p_add(P_acc.get(("Q", J), [Fraction(0)]), p_scale(diff, yi / b_frac))
                        P_acc[("S", J)] = p_add(P_acc.get(("S", J), [Fraction(0)]), p_scale(diff, yi))
                    else:
                        P_acc[("A", J)] = p_add(P_acc.get(("A", J), [Fraction(0)]), p_scale(diff, yi))
                else:
                    raise AssertionError(f"Unknown kind: {kind}")

    # 1. Strict positive identity normalization P_{Q, 0}(-1) > 0!
    pQ0 = P_acc.get(("Q", 0), [Fraction(0)])
    id_val = sum(c * ((-1) ** d) for d, c in enumerate(pQ0))
    assert id_val > 0, f"Identity normalization not positive: {id_val}"

    # 2. Certify EVERY single spin/channel polynomial on its exact unitary domain via Sturm!
    n_strict = 0
    n_zero = 0
    for J in range(0, 2 * N + 1):
        if J % 2 == 0:
            chans = ["Q"] if b_val == 1 else ["Q", "S"]
            x_min = x_gap if J == target_J else (Fraction(-1) if J == 0 else Fraction(0))
        else:
            if b_val == 1: continue
            chans = ["A"]
            x_min = Fraction(0)
        for ch in chans:
            poly = P_acc.get((ch, J), [Fraction(0)])
            if p_is_zero(poly):
                n_zero += 1
            else:
                assert_nonneg_on_ray(poly, x_min, strict=True, label=f"({ch}, J={J})")
                n_strict += 1

    if verbose:
        print(f"  [VERIFIED] b_1 >= {b_val:2d}, N={N}, J*={target_J}: "
              f"lam_1^({target_J}) < {lam_bound} ({float(lam_bound):.6f}) "
              f"| id={float(id_val):.6f} > 0 | {n_strict} strictly positive + {n_zero} identically zero blocks STURM PASS!")
    return True

def run_mutation_tests(cert):
    # Mutation 1: tighten x_gap aggressively (subtract 1/2) -> must FAIL!
    c1 = copy.deepcopy(cert)
    xg = Fraction(c1["x_gap"][0], c1["x_gap"][1]) - Fraction(1, 2)
    sh = Fraction(1) if int(c1["target_J"]) == 0 else Fraction(3)
    lb = xg + sh
    c1["x_gap"] = [xg.numerator, xg.denominator]
    c1["lam_bound"] = [lb.numerator, lb.denominator]
    try:
        verify_b1_certificate(c1, verbose=False)
        raise RuntimeError("MUTATION 1 FAILED TO REJECT!")
    except AssertionError:
        pass

    # Mutation 2: negate all weights -> identity becomes negative -> must FAIL!
    c2 = copy.deepcopy(cert)
    for t in c2["terms"]: t[3][0] *= -1
    try:
        verify_b1_certificate(c2, verbose=False)
        raise RuntimeError("MUTATION 2 FAILED TO REJECT!")
    except AssertionError:
        pass
    print("  [MUTATION TESTS] All adversarial tamper checks REJECTED as required!")

def main():
    verify_ob_contraction_identities()
    print("[SELF-TEST] O(b_1) contraction identities verified exactly over Q for b=2,3,4!")
    if len(sys.argv) < 2:
        print("Usage: python3 verify_3d_b1_theorems.py <cert1.json> [cert2.json ...]")
        return
    for path in sys.argv[1:]:
        print(f"\n=== ZERO-FLOAT VERIFICATION: {os.path.basename(path)} ===")
        with open(path) as f:
            cert = json.load(f)
        assert verify_b1_certificate(cert, verbose=True)
        run_mutation_tests(cert)

if __name__ == "__main__":
    main()
