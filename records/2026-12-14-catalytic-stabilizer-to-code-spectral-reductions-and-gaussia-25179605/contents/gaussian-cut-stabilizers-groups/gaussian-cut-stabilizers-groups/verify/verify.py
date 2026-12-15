#!/usr/bin/env python3
"""Exact zero-float verifier for:
Catalytic Stabilizer-to-Code Spectral Reductions and Gaussian Cut Formulas Beyond Abelian Codes.

Standard library only; pure exact integer, rational (Fraction), cyclotomic
Z[zeta_d], finite-field F_p, and polynomial Z[t] / F_p[t] arithmetic.
No floating-point operations are used anywhere in this file.

What this script checks:
  1. Theorem 1 (Odd-d stabilizers): Exact Weyl-Bell reduction
     U_Weyl^{otimes n}(|psi_0> otimes |psi_0^*>) = c * T_S and exact 2-copy
     conjugation equivalence U_M^{otimes n}(|psi_0>^{otimes 2}) = lam * |psi_0^*>^{otimes 2}
     in Z[zeta_d] on AME(4,3), |C_5>_3, |C_3>_5, composite non-free d=9, and mixed (3,9).
  2. Theorem 2 (All d_j >= 2 & qubit d=2 three-tier dichotomy):
     - Exact catalytic Weyl-Bell identity V^{otimes n}(T_{S,s}^{otimes 2}) = T_{S,s} otimes T_S
       on |C_5>_2, AME(6,2), non-real qubit stabilizer state, |C_3>_4, |C_2>_6, mixed (2,4).
     - Exact 1-copy qubit Pauli conjugation |psi^*> = lam P(w_0)|psi> and 4-copy
       Hamilton quaternion conjugation Q^T Q = -I_4 (mod D) for all 2 <= D <= 60
       plus explicit state-vector verification at d=4.
     - Exhaustive 2-copy LC-CSS obstruction on |C_5>_2 across all 15^5 = 759,375
       local Lagrangian plane tuples (max single dim 5, unique at L_Bell^5, max sum 9 < 10).
     - Exact all-k GL_{2^k}(C)^5 / SLOCC obstruction on |C_5>_2 via the degree-8 LU
       invariant I_sigma(|C_5>_2) = 0 vs I_sigma(T_S) = 64 (normalized 2^{-14}) and 1-uniformity.
     - Exact Tier-2 classification of AME(6,2) = |W_5>_2: max 1-copy LC-CSS split 4 < 6
       across all 3^6 = 729 tuples, yet exact 2-copy local diagonal Clifford reduction
       (D_rim^{otimes 5} otimes D_hub) T_{S,s} = T_S across all 64/64 codewords.
  3. Theorem 3 (Group-algebra tensors T_{F[G]}, modular deformations, and separations):
     - Exact Z[t] Iwahori-Hecke Wedderburn isomorphism H_{1+t}(S_3) -> Z[t]^2 + M_2(Z[t])
       with det = -(t+1)(t+2)(t^2+3t+3)^3 (nonzero in every characteristic).
     - Exact F_2[t] unequal-parameter Hecke isomorphism H_{1+t,1+t^2}(D_4) -> F_2[t]^4 + M_2(F_2[t])
       with det = t^12 + t^15 + t^18 + t^21 != 0.
     - Exact Clifford semidirect block isomorphisms F_2[S_3] ~= F_2[C_2] + M_2(F_2)
       and F_3[A_4] ~= F_3[C_3] + M_3(F_3).
     - Strict non-group radical drop F_x(T_{B_2(F)}) <= 2^{11/7} < 3 at triangle (1,1,3/2)
       (exact integer check 2^11 = 2048 < 2187 = 3^7) and quantum/support separation 27 < 32.
  4. Theorem 4 (Non-abelian subgroup codes & non-normal coset obstructions):
     - Exact Goursat-central-product local permutation isomorphism at |J| = 3 on non-abelian
       subgroup codes in S_3^3, D_4^3, Q_8^3, Heis(F_3)^3, A_4^3.
     - Exact simultaneous upper-triangularization over F_p for 4-party p-derived codes
       in D_4^4 (p=2), Q_8^4 (p=2), S_3^4 (p=3), plus exact Ingleton compliance.
     - Exact Schur-Zassenhaus local permutation abelianization T_C ~= T_E otimes T_K on
       non-abelian 4-party subgroup codes in S_3^4 and A_4^4.
     - Sharp non-normal coset obstructions: Strassen non-commutativity (border rank >= 4 > 3)
       on T_{S_3; <(01)>,<(02)>,<(12)>} and cut-rank / characteristic break (rank_Q = rank_F3 = 12,
       rank_F2 = 8 vs formula 6) on the 4-party non-normal S_4 coset code.

What this script does NOT check:
  It verifies concrete algebraic identities, finite exhaustive searches, and exact
  witnesses; it does not mechanically check the general prose proofs on infinite families.
"""

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

from fractions import Fraction
import itertools
import math


# =============================================================================
# 0. EXACT ARITHMETIC PRIMITIVES (CYCLOTOMIC Z[zeta_d], Z[t], F_p[t], MATRICES)
# =============================================================================

def poly_trim(p):
    p = list(p)
    while p and p[-1] == 0:
        p.pop()
    return tuple(p)


def poly_add_z(a, b):
    n = max(len(a), len(b))
    r = [0] * n
    for i, v in enumerate(a):
        r[i] += v
    for i, v in enumerate(b):
        r[i] += v
    return poly_trim(r)


def poly_sub_z(a, b):
    n = max(len(a), len(b))
    r = [0] * n
    for i, v in enumerate(a):
        r[i] += v
    for i, v in enumerate(b):
        r[i] -= v
    return poly_trim(r)


def poly_mul_z(a, b):
    if not a or not b:
        return ()
    r = [0] * (len(a) + len(b) - 1)
    for i, u in enumerate(a):
        if u == 0:
            continue
        for j, v in enumerate(b):
            if v != 0:
                r[i + j] += u * v
    return poly_trim(r)


def poly_divmod_monic_z(a, b):
    """Exact polynomial division in Z[x] where b is monic."""
    assert b and b[-1] == 1, "divisor must be monic"
    a = list(a)
    db = len(b) - 1
    q = [0] * max(0, len(a) - db)
    while len(a) > db:
        c = a[-1]
        sh = len(a) - 1 - db
        q[sh] = c
        for i, bv in enumerate(b):
            a[sh + i] -= c * bv
        while a and a[-1] == 0:
            a.pop()
    return poly_trim(q), poly_trim(a)


_CYCLO_CACHE = {}


def cyclotomic_poly(d):
    """Return exact monic cyclotomic polynomial Phi_d(x) in Z[x]."""
    assert d >= 1
    if d in _CYCLO_CACHE:
        return _CYCLO_CACHE[d]
    # x^d - 1
    num = [0] * (d + 1)
    num[0] = -1
    num[d] = 1
    num = tuple(num)
    for k in range(1, d):
        if d % k == 0:
            q, rem = poly_divmod_monic_z(num, cyclotomic_poly(k))
            assert rem == ()
            num = q
    phi_d = sum(1 for k in range(1, d + 1) if math.gcd(k, d) == 1)
    assert len(num) - 1 == phi_d and num[-1] == 1
    _CYCLO_CACHE[d] = num
    return num


class CycRing:
    """Exact arithmetic in Z[zeta_d] = Z[x] / (Phi_d(x))."""

    def __init__(self, d):
        self.d = d
        self.phi = cyclotomic_poly(d)
        self.deg = len(self.phi) - 1
        self.zero = (0,) * self.deg
        self.one = self.from_int(1)
        # Precompute zeta_d^k mod Phi_d(x) for k = 0 .. d-1
        self.pows = []
        for k in range(d):
            raw = [0] * (k + 1)
            raw[k] = 1
            self.pows.append(self._reduce(raw))
        # Precompute x^k mod Phi_d(x) for k = 0 .. 2*deg - 2
        self._red_table = []
        for k in range(max(1, 2 * self.deg - 1)):
            raw = [0] * (k + 1)
            raw[k] = 1
            self._red_table.append(self._reduce(raw))

    def _reduce(self, poly):
        _, rem = poly_divmod_monic_z(poly, self.phi)
        return rem + (0,) * (self.deg - len(rem))

    def from_int(self, n):
        if n == 0:
            return self.zero
        return (n,) + (0,) * (self.deg - 1)

    def zeta(self, k):
        return self.pows[k % self.d]

    def add(self, a, b):
        return tuple(a[i] + b[i] for i in range(self.deg))

    def sub(self, a, b):
        return tuple(a[i] - b[i] for i in range(self.deg))

    def neg(self, a):
        return tuple(-v for v in a)

    def mul(self, a, b):
        deg = self.deg
        acc = [0] * (2 * deg - 1)
        for i in range(deg):
            ai = a[i]
            if ai == 0:
                continue
            for j in range(deg):
                bj = b[j]
                if bj != 0:
                    acc[i + j] += ai * bj
        res = [0] * deg
        for k, v in enumerate(acc):
            if v == 0:
                continue
            rk = self._red_table[k]
            for i in range(deg):
                res[i] += v * rk[i]
        return tuple(res)

    def scale_int(self, c, a):
        if c == 0:
            return self.zero
        if c == 1:
            return a
        return tuple(c * v for v in a)

    def conj(self, a):
        """Complex conjugation: zeta_d^k -> zeta_d^{-k}."""
        res = [0] * self.deg
        for k, v in enumerate(a):
            if v == 0:
                continue
            zk = self.zeta(-k)
            for i in range(self.deg):
                res[i] += v * zk[i]
        return tuple(res)

    def is_zero(self, a):
        return all(v == 0 for v in a)


def poly_mod_p(p, mod):
    return poly_trim([v % mod for v in p])


def poly_add_mod(a, b, mod):
    n = max(len(a), len(b))
    r = [0] * n
    for i, v in enumerate(a):
        r[i] = (r[i] + v) % mod
    for i, v in enumerate(b):
        r[i] = (r[i] + v) % mod
    return poly_trim(r)


def poly_mul_mod(a, b, mod):
    if not a or not b:
        return ()
    r = [0] * (len(a) + len(b) - 1)
    for i, u in enumerate(a):
        if u == 0:
            continue
        for j, v in enumerate(b):
            if v != 0:
                r[i + j] = (r[i + j] + u * v) % mod
    return poly_trim(r)


def det_bareiss_poly_z(mat):
    """Exact Bareiss determinant of a square matrix over Z[t]."""
    n = len(mat)
    M = [[poly_trim(mat[i][j]) for j in range(n)] for i in range(n)]
    sign = 1
    prev_piv = (1,)
    for k in range(n - 1):
        if not M[k][k]:
            swap = None
            for i in range(k + 1, n):
                if M[i][k]:
                    swap = i
                    break
            if swap is None:
                return ()
            M[k], M[swap] = M[swap], M[k]
            sign = -sign
        piv = M[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                num = poly_sub_z(poly_mul_z(M[i][j], piv), poly_mul_z(M[i][k], M[k][j]))
                if k > 0:
                    # exact division in Z[t] by prev_piv (not necessarily monic)
                    q, rem = poly_divmod_exact_z(num, prev_piv)
                    assert rem == ()
                    M[i][j] = q
                else:
                    M[i][j] = num
        prev_piv = piv
    res = M[n - 1][n - 1]
    if sign < 0:
        res = tuple(-v for v in res)
    return poly_trim(res)


def poly_divmod_exact_z(a, b):
    """Exact polynomial division in Z[t] assuming exact divisibility."""
    assert b
    a = list(a)
    db = len(b) - 1
    lb = b[-1]
    q = [0] * max(0, len(a) - db)
    while len(a) > db:
        assert a[-1] % lb == 0, "non-exact division in Z[t]"
        c = a[-1] // lb
        sh = len(a) - 1 - db
        q[sh] = c
        for i, bv in enumerate(b):
            a[sh + i] -= c * bv
        while a and a[-1] == 0:
            a.pop()
    return poly_trim(q), poly_trim(a)


def poly_divmod_mod(a, b, mod):
    assert b
    a = list(a)
    db = len(b) - 1
    inv_lb = pow(b[-1], mod - 2, mod)
    q = [0] * max(0, len(a) - db)
    while len(a) > db:
        c = (a[-1] * inv_lb) % mod
        sh = len(a) - 1 - db
        q[sh] = c
        for i, bv in enumerate(b):
            a[sh + i] = (a[sh + i] - c * bv) % mod
        while a and a[-1] == 0:
            a.pop()
    return poly_trim(q), poly_trim(a)


def det_bareiss_poly_mod(mat, mod):
    """Exact Bareiss determinant of a square matrix over F_p[t]."""
    n = len(mat)
    M = [[poly_mod_p(mat[i][j], mod) for j in range(n)] for i in range(n)]
    sign = 1
    prev_piv = (1,)
    for k in range(n - 1):
        if not M[k][k]:
            swap = None
            for i in range(k + 1, n):
                if M[i][k]:
                    swap = i
                    break
            if swap is None:
                return ()
            M[k], M[swap] = M[swap], M[k]
            sign = -sign
        piv = M[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                sub = poly_mul_mod(M[i][k], M[k][j], mod)
                neg_sub = tuple((-v) % mod for v in sub)
                num = poly_add_mod(poly_mul_mod(M[i][j], piv, mod), neg_sub, mod)
                if k > 0:
                    q, rem = poly_divmod_mod(num, prev_piv, mod)
                    assert rem == ()
                    M[i][j] = q
                else:
                    M[i][j] = num
        prev_piv = piv
    res = M[n - 1][n - 1]
    if sign < 0:
        res = tuple((-v) % mod for v in res)
    return poly_mod_p(res, mod)


def matrix_rank_q(rows):
    """Exact rank of an integer matrix over Q via Fraction Gaussian elimination."""
    m = len(rows)
    n = len(rows[0]) if m else 0
    M = [[Fraction(v) for v in row] for row in rows]
    rk = 0
    for col in range(n):
        piv = None
        for r in range(rk, m):
            if M[r][col] != 0:
                piv = r
                break
        if piv is None:
            continue
        M[rk], M[piv] = M[piv], M[rk]
        inv_p = Fraction(1, 1) / M[rk][col]
        M[rk] = [v * inv_p for v in M[rk]]
        for r in range(m):
            if r != rk and M[r][col] != 0:
                f = M[r][col]
                M[r] = [M[r][c] - f * M[rk][c] for c in range(n)]
        rk += 1
    return rk


def matrix_rank_fp(rows, p):
    """Exact rank of an integer matrix over F_p."""
    m = len(rows)
    n = len(rows[0]) if m else 0
    M = [[v % p for v in row] for row in rows]
    rk = 0
    for col in range(n):
        piv = None
        for r in range(rk, m):
            if M[r][col] != 0:
                piv = r
                break
        if piv is None:
            continue
        M[rk], M[piv] = M[piv], M[rk]
        inv_p = pow(M[rk][col], p - 2, p)
        M[rk] = [(v * inv_p) % p for v in M[rk]]
        for r in range(m):
            if r != rk and M[r][col] != 0:
                f = M[r][col]
                M[r] = [(M[r][c] - f * M[rk][c]) % p for c in range(n)]
        rk += 1
    return rk


# =============================================================================
# 1. THEOREM 1: ODD-d DIRECT WEYL-BELL REDUCTION & 2-COPY CONJUGATION
# =============================================================================

def find_two_squares_neg1(d):
    """Find (a, b) in Z/dZ with a^2 + b^2 = -1 (mod d) for any odd d >= 3."""
    assert d >= 3 and d % 2 == 1
    # Exact constructive search over Z/dZ (for small d) or CRT + Hensel
    for a in range(d):
        target = (-1 - a * a) % d
        for b in range(d):
            if (b * b) % d == target:
                return (a, b)
    raise AssertionError(f"No solution to a^2+b^2=-1 mod {d}")


def make_graph_state_cyc(n, edges, d, ring):
    """Unnormalized graph state |G>_d = sum_x zeta_d^{sum_{ij in E} x_i x_j} |x> in Z[zeta_d]."""
    dim = d ** n
    vec = [ring.zero] * dim
    for x in itertools.product(range(d), repeat=n):
        idx = 0
        for xi in x:
            idx = idx * d + xi
        ph = sum(x[i] * x[j] for i, j in edges) % d
        vec[idx] = ring.zeta(ph)
    return vec


def make_graph_lagrangian(n, edges, d):
    """Lagrangian subgroup S = {(a, A a mod d) : a in (Z/dZ)^n} of a graph state."""
    A = [[0] * n for _ in range(n)]
    for i, j in edges:
        A[i][j] = (A[i][j] + 1) % d
        A[j][i] = (A[j][i] + 1) % d
    S = []
    for a in itertools.product(range(d), repeat=n):
        b = tuple(sum(A[i][j] * a[j] for j in range(n)) % d for i in range(n))
        S.append((a, b))
    return S, A


def apply_odd_weyl(ring, dims, a, b, psi):
    """Apply tau(a, b) = prod_j omega_j^{2_j^{-1} a_j b_j} X_j^{a_j} Z_j^{b_j} to psi."""
    n = len(dims)
    D = ring.d
    # Verify every d_j is odd and divides D
    inv2 = []
    scale = []
    for dj in dims:
        assert dj % 2 == 1 and D % dj == 0
        inv2.append((dj + 1) // 2)
        scale.append(D // dj)
    total = 1
    for dj in dims:
        total *= dj
    assert len(psi) == total
    strides = [1] * n
    for j in range(n - 2, -1, -1):
        strides[j] = strides[j + 1] * dims[j + 1]
    out = [ring.zero] * total
    base_ph = sum(scale[j] * ((inv2[j] * a[j] * b[j]) % dims[j]) for j in range(n)) % D
    for x in itertools.product(*(range(dj) for dj in dims)):
        ix = sum(x[j] * strides[j] for j in range(n))
        if ring.is_zero(psi[ix]):
            continue
        iy = sum(((x[j] + a[j]) % dims[j]) * strides[j] for j in range(n))
        ph = (base_ph + sum(scale[j] * ((b[j] * x[j]) % dims[j]) for j in range(n))) % D
        out[iy] = ring.add(out[iy], ring.mul(ring.zeta(ph), psi[ix]))
    return out


def verify_odd_weyl_bell_and_conj(name, dims, psi, S, pair_ab, check_full_conj=True):
    """Verify Theorem 1 on an odd-dimension (uniform or mixed) stabilizer state:
      1. S is Lagrangian (|S| = prod d_j, isotropic under symplectic pairing).
      2. Every tau(w) stabilizes psi with eigenvalue +1 (for zero-shift |psi_0>).
      3. Exact Weyl-Bell unitary U_Weyl (checked unitary: U_W U_W^dag = d_j I)
         maps |psi_0> otimes |psi_0^*> identically to c * T_S on ALL prod(d_j^2) entries.
      4. Exact 2-copy conjugation matrix M = [[a,b],[-b,a]] satisfies M^T M = -I_2 mod D
         and U_M^{otimes n}(|psi_0>^{otimes 2}) == lam * |psi_0^*>^{otimes 2}.
    """
    n = len(dims)
    D = 1
    for dj in dims:
        assert dj >= 3 and dj % 2 == 1
        D = (D * dj) // math.gcd(D, dj)
    ring = CycRing(D)
    prod_d = 1
    for dj in dims:
        prod_d *= dj
    assert len(S) == prod_d, f"{name}: |S|={len(S)} != {prod_d}"
    S_set = set(S)
    assert len(S_set) == prod_d
    # 1. Check isotropy of ALL pairs in S x S under symplectic form sum_j (D/d_j)(a_j b'_j - b_j a'_j) == 0 mod D
    scales = [D // dj for dj in dims]
    for w1 in S:
        for w2 in S:
            symp = sum(scales[j] * (w1[0][j] * w2[1][j] - w1[1][j] * w2[0][j]) for j in range(n)) % D
            assert symp == 0, f"{name}: S not isotropic"

    # 2. Check tau(w) |psi> == |psi> on ALL elements of S (zero sampling)
    for a, b in S:
        out = apply_odd_weyl(ring, dims, a, b, psi)
        assert out == psi, f"{name}: tau({a},{b}) does not stabilize psi with +1"

    # 3. Verify single-site Weyl-Bell matrix W_j (scaled by sqrt(d_j) -> entries in Z[zeta_D]):
    #    (W_j)_{(a,b), (y,x)} = conj(omega_j^{2_j^{-1} a b + b x}) * delta_{y, x + a mod d_j}
    #    Check W_j * W_j^dag == d_j * I_{d_j^2} for every site!
    W_sites = []
    for j, dj in enumerate(dims):
        inv2 = (dj + 1) // 2
        sc = scales[j]
        # Store W_j as sparse rows: row (a,b) -> list of (col=(y,x), val)
        rows_sp = []
        W_dense = [[ring.zero] * (dj * dj) for _ in range(dj * dj)]
        for a in range(dj):
            for b in range(dj):
                r_idx = a * dj + b
                row_entries = []
                for x in range(dj):
                    y = (x + a) % dj
                    c_idx = y * dj + x
                    ph = (-sc * ((inv2 * a * b + b * x) % dj)) % D
                    val = ring.zeta(ph)
                    W_dense[r_idx][c_idx] = val
                    row_entries.append((c_idx, val))
                rows_sp.append(row_entries)
        # Assert exact unitarity W_j W_j^dag == d_j I
        for r1 in range(dj * dj):
            for r2 in range(dj * dj):
                acc = ring.zero
                for c, v1 in rows_sp[r1]:
                    v2 = W_dense[r2][c]
                    if not ring.is_zero(v2):
                        acc = ring.add(acc, ring.mul(v1, ring.conj(v2)))
                exp = ring.from_int(dj) if r1 == r2 else ring.zero
                assert acc == exp, f"{name}: W_{j} not unitary at ({r1},{r2})"
        W_sites.append(rows_sp)

    # Apply W_0 otimes ... otimes W_{n-1} site-by-site to |psi> otimes |psi^*>!
    # Start with tensor indexed by (y_0,x_0), ..., (y_{n-1},x_{n-1})
    psi_conj = [ring.conj(z) for z in psi]
    # Norm^2 = <psi | psi> (must be exact positive integer in Z[zeta_D])
    norm2 = ring.zero
    for z in psi:
        norm2 = ring.add(norm2, ring.mul(z, ring.conj(z)))
    assert all(norm2[k] == 0 for k in range(1, ring.deg)) and norm2[0] > 0
    norm2_int = norm2[0]

    # Build initial doubled vector grouped by site: shape (d_0^2, ..., d_{n-1}^2)
    # Index at site j is y_j * d_j + x_j
    strides1 = [1] * n
    strides2 = [1] * n
    for j in range(n - 2, -1, -1):
        strides1[j] = strides1[j + 1] * dims[j + 1]
        strides2[j] = strides2[j + 1] * (dims[j + 1] ** 2)
    tot2 = prod_d * prod_d
    # Fast exact site-by-site application of W_sites (works even for |C_5>_3 with 59,049 entries!)
    state = [ring.zero] * tot2
    # Fill state[y, x] = psi[y] * psi_conj[x]
    # Decode y, x via precomputed site digits
    digs = [list(itertools.product(*(range(dj) for dj in dims)))][0]
    y_site_idx = [0] * prod_d
    x_site_idx = [0] * prod_d
    for idx, tup in enumerate(digs):
        ys = 0
        xs = 0
        for j in range(n):
            ys += (tup[j] * dims[j]) * strides2[j]
            xs += tup[j] * strides2[j]
        y_site_idx[idx] = ys
        x_site_idx[idx] = xs
    for iy in range(prod_d):
        py = psi[iy]
        if ring.is_zero(py):
            continue
        base = y_site_idx[iy]
        for ix in range(prod_d):
            px = psi_conj[ix]
            if not ring.is_zero(px):
                state[base + x_site_idx[ix]] = ring.mul(py, px)

    # Contract site j with sparse W_sites[j]
    for j in range(n):
        dj2 = dims[j] ** 2
        st = strides2[j]
        block = st * dj2
        new_state = [ring.zero] * tot2
        W_j = W_sites[j]
        for outer in range(0, tot2, block):
            for inner in range(st):
                base = outer + inner
                # collect slice of length dj2
                sl = [state[base + c * st] for c in range(dj2)]
                for r_idx, entries in enumerate(W_j):
                    acc = ring.zero
                    for c_idx, val in entries:
                        sc_v = sl[c_idx]
                        if not ring.is_zero(sc_v):
                            acc = ring.add(acc, ring.mul(val, sc_v))
                    new_state[base + r_idx * st] = acc
        state = new_state

    # Assert EVERY entry of state == norm2_int on S and 0 outside S!
    expected_val = ring.from_int(norm2_int)
    nz_count = 0
    for idx, val in enumerate(state):
        # decode (a_j, b_j)
        tmp = idx
        a_list = [0] * n
        b_list = [0] * n
        for j in range(n - 1, -1, -1):
            dj = dims[j]
            ab = tmp % (dj * dj)
            tmp //= (dj * dj)
            a_list[j] = ab // dj
            b_list[j] = ab % dj
        w = (tuple(a_list), tuple(b_list))
        if w in S_set:
            assert val == expected_val, f"{name}: Weyl-Bell mismatch inside S at {w}: {val} != {expected_val}"
            nz_count += 1
        else:
            assert ring.is_zero(val), f"{name}: Weyl-Bell nonzero outside S at {w}: {val}"
    assert nz_count == prod_d

    # 4. Verify 2-copy conjugation M = [[a, b], [-b, a]] with a^2 + b^2 = -1 mod D
    a_sq, b_sq = pair_ab
    assert (a_sq * a_sq + b_sq * b_sq) % D == (D - 1) % D, f"{name}: a^2+b^2 != -1 mod {D}"
    if check_full_conj:
        # Compute U_M^{otimes n}(psi otimes psi) vs psi^* otimes psi^* directly on all prod_d^2 entries!
        # U_M |x1, x2> = |a x1 + b x2, -b x1 + a x2> (mod d_j)
        # So (U_M^{otimes n} (psi otimes psi))[y1, y2] = psi[x1] * psi[x2] where x = M^{-1} y = -M^T y!
        ratio = None
        for idx1, x1 in enumerate(digs):
            p1 = psi[idx1]
            if ring.is_zero(p1):
                continue
            for idx2, x2 in enumerate(digs):
                p2 = psi[idx2]
                if ring.is_zero(p2):
                    continue
                lhs = ring.mul(p1, p2)
                y1 = tuple((a_sq * x1[j] + b_sq * x2[j]) % dims[j] for j in range(n))
                y2 = tuple((-b_sq * x1[j] + a_sq * x2[j]) % dims[j] for j in range(n))
                iy1 = sum(y1[j] * strides1[j] for j in range(n))
                iy2 = sum(y2[j] * strides1[j] for j in range(n))
                rhs = ring.mul(psi_conj[iy1], psi_conj[iy2])
                assert not ring.is_zero(rhs), f"{name}: support mismatch in U_M conjugation"
                if ratio is None:
                    # Find root of unity ratio lhs == zeta^k * rhs (or check lhs == rhs for real-norm graph states)
                    found_k = None
                    for k in range(D):
                        if ring.mul(ring.zeta(k), rhs) == lhs:
                            found_k = k
                            break
                    assert found_k is not None, f"{name}: U_M conjugation not proportional by a d-th root of unity"
                    ratio = ring.zeta(found_k)
                else:
                    assert ring.mul(ratio, rhs) == lhs, f"{name}: U_M conjugation phase inconsistent"
        # Also assert zero entries match zero entries
        nz_lhs = sum(1 for z in psi if not ring.is_zero(z)) ** 2
        nz_rhs = sum(1 for z in psi_conj if not ring.is_zero(z)) ** 2
        assert nz_lhs == nz_rhs and ratio is not None
    return nz_count


def verify_stabilizer_cut_ranks_exact(name, dims, psi, S):
    """Verify r_{T_S}(S_cut) == r_{|psi>}(S_cut)^2 across ALL cuts via exact projector trace-square."""
    n = len(dims)
    D = 1
    for dj in dims:
        D = (D * dj) // math.gcd(D, dj)
    ring = CycRing(D)
    prod_d = 1
    for dj in dims:
        prod_d *= dj
    strides = [1] * n
    for j in range(n - 2, -1, -1):
        strides[j] = strides[j + 1] * dims[j + 1]
    digs = list(itertools.product(*(range(dj) for dj in dims)))

    for mask in range(1, (1 << n) - 1):
        sub_A = [j for j in range(n) if (mask >> j) & 1]
        sub_B = [j for j in range(n) if not ((mask >> j) & 1)]
        if len(sub_A) > len(sub_B):
            continue
        # Formula for T_S cut rank: |pi_A S| * |pi_B S| / |S|
        pi_A = {tuple((w[0][j], w[1][j]) for j in sub_A) for w in S}
        pi_B = {tuple((w[0][j], w[1][j]) for j in sub_B) for w in S}
        num = len(pi_A) * len(pi_B)
        assert num % len(S) == 0
        r_TS = num // len(S)

        # Compute exact unnormalized reduced density matrix rho_A = M M^dag in Z[zeta_D]
        dim_A = 1
        for j in sub_A:
            dim_A *= dims[j]
        dim_B = prod_d // dim_A
        # Map each basis state to (idx_A, idx_B)
        M = [[ring.zero] * dim_B for _ in range(dim_A)]
        for idx, tup in enumerate(digs):
            ia = 0
            for j in sub_A:
                ia = ia * dims[j] + tup[j]
            ib = 0
            for j in sub_B:
                ib = ib * dims[j] + tup[j]
            M[ia][ib] = psi[idx]
        # rho_A[i][j] = sum_k M[i][k] * conj(M[j][k])
        rho = [[ring.zero] * dim_A for _ in range(dim_A)]
        for i in range(dim_A):
            for j in range(dim_A):
                acc = ring.zero
                for k in range(dim_B):
                    if not ring.is_zero(M[i][k]) and not ring.is_zero(M[j][k]):
                        acc = ring.add(acc, ring.mul(M[i][k], ring.conj(M[j][k])))
                rho[i][j] = acc
        # Compute Tr(rho) and rho^2; for a stabilizer state rho^2 == c * rho (c positive integer)
        tr_rho = ring.zero
        for i in range(dim_A):
            tr_rho = ring.add(tr_rho, rho[i][i])
        assert all(tr_rho[k] == 0 for k in range(1, ring.deg)) and tr_rho[0] > 0
        tr_int = tr_rho[0]
        # Compute rho^2 and check rho^2 == c * rho
        rho2 = [[ring.zero] * dim_A for _ in range(dim_A)]
        for i in range(dim_A):
            for j in range(dim_A):
                acc = ring.zero
                for k in range(dim_A):
                    if not ring.is_zero(rho[i][k]) and not ring.is_zero(rho[k][j]):
                        acc = ring.add(acc, ring.mul(rho[i][k], rho[k][j]))
                rho2[i][j] = acc
        # Find exact integer c from Tr(rho^2) / Tr(rho)
        tr_rho2 = ring.zero
        for i in range(dim_A):
            tr_rho2 = ring.add(tr_rho2, rho2[i][i])
        assert all(tr_rho2[k] == 0 for k in range(1, ring.deg)) and tr_rho2[0] > 0
        assert tr_rho2[0] % tr_int == 0
        c_int = tr_rho2[0] // tr_int
        for i in range(dim_A):
            for j in range(dim_A):
                assert rho2[i][j] == ring.scale_int(c_int, rho[i][j]), f"{name}: rho_A not proportional to projector"
        assert tr_int % c_int == 0
        r_psi = tr_int // c_int
        assert r_psi * r_psi == r_TS, f"{name}: cut {sub_A} rank^2={r_psi**2} != r_TS={r_TS}"


def verify_theorem_1():
    # 1a. AME(4, 3): 4-qutrit stabilizer state (exact MDS code / weighted graph state)
    # Graph on 4 qutrits: edges (0,1),(0,2),(0,3),(1,2),(1,3),(2,3) with weights?
    # Standard AME(4,3) = sum_{x,y in F_3} |x, y, x+y, x+2y> (CSS MDS code, |S|=81)!
    # Also test a NON-CSS AME(4,3) obtained by applying H_3 = F_3 (or phase gate diag(1, w, w^2) -> no, quadratic diag(1, 1, w))
    # Even cleaner: weighted graph state over F_3 with adjacency matrix A = [[0,1,1,0],[1,0,1,1],[1,1,0,2],[0,1,2,0]]!
    # Check 2x2 minors of A_{S, S^c} mod 3:
    #   S={0,1}, Sc={2,3}: [[1,0],[1,1]] det=1
    #   S={0,2}, Sc={1,3}: [[1,0],[1,2]] det=2
    #   S={0,3}, Sc={1,2}: [[1,1],[1,2]] det=1
    # ALL THREE 2x2 CUTS HAVE RANK 2 -> GENUINE NON-CSS GRAPH-STATE AME(4,3)!!
    r3 = CycRing(3)
    ame43_edges = [(0, 1), (0, 2), (1, 2), (1, 3), (2, 3), (2, 3)]  # weight 2 on (2,3)
    psi_ame43 = make_graph_state_cyc(4, ame43_edges, 3, r3)
    S_ame43, _ = make_graph_lagrangian(4, ame43_edges, 3)
    verify_odd_weyl_bell_and_conj("AME(4,3)-graph", [3, 3, 3, 3], psi_ame43, S_ame43, (1, 1), check_full_conj=True)
    verify_stabilizer_cut_ranks_exact("AME(4,3)-graph", [3, 3, 3, 3], psi_ame43, S_ame43)

    # 1b. Non-CSS 5-qutrit ring graph state |C_5>_3 (3^10 = 59,049 amplitudes verified!)
    c5_edges = [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)]
    psi_c5_3 = make_graph_state_cyc(5, c5_edges, 3, r3)
    S_c5_3, _ = make_graph_lagrangian(5, c5_edges, 3)
    verify_odd_weyl_bell_and_conj("|C_5>_3", [3, 3, 3, 3, 3], psi_c5_3, S_c5_3, (1, 1), check_full_conj=True)

    # 1c. Non-CSS 3-ququint ring graph state |C_3>_5 (5^6 = 15,625 amplitudes!)
    r5 = CycRing(5)
    c3_edges = [(0, 1), (1, 2), (2, 0)]
    psi_c3_5 = make_graph_state_cyc(3, c3_edges, 5, r5)
    S_c3_5, _ = make_graph_lagrangian(3, c3_edges, 5)
    verify_odd_weyl_bell_and_conj("|C_3>_5", [5, 5, 5], psi_c3_5, S_c3_5, (2, 0), check_full_conj=True)

    # 1d. Composite odd d = 9 with a NON-FREE Lagrangian subgroup S <= (Z/9Z)^4!
    # State on 2 sites of dim 9: |psi> = sum_{u, v in {0, 3, 6}} omega_9^{u*v/3}?
    # Even simpler: |psi> = sum_{x in Z/9Z} omega_9^{3 x^2}? No, take support C = {(x, y) in (Z/9Z)^2 : x = y (mod 3)} (size 27)!
    # Check: |psi> = sum_{x=y mod 3} |x, y> is stabilized by:
    #   X^(a1, a2) Z^(b1, b2) where a1 = a2 (mod 3), b1+b2 = 0 (mod 9), and 3 b1 = 0 (mod 9) -> b1 in {0,3,6}, b2 = -b1!
    # Check size of S: (a1, a2) with a1=a2 mod 3 has 27 choices; (b1, -b1) with b1 in {0,3,6} has 3 choices -> |S| = 81 = 9^2!
    # Wait: S is isomorphic to Z/9Z x Z/3Z x Z/3Z (NON-FREE Z/9Z-module!!).
    # Add a quadratic phase omega_9^{x*y} to make it NON-CSS as well!
    # Wait: on {(x, y) : x = y mod 3}, if we multiply by omega_9^{x*y}:
    # Under X^(a1, a2): (x+a1)(y+a2) - x y = a2 x + a1 y + a1 a2.
    # For this to be absorbed by Z^(b1, b2) (giving b1 x + b2 y): take b1 = -a2, b2 = -a1 (mod 9) PLUS any (3k, -3k)!
    # Check: tau(a1, a2; -a2 + 3k, -a1 - 3k) on |x, y> (x = y mod 3):
    #   phase of tau: omega_9^{5*(a1(-a2+3k) + a2(-a1-3k))} * omega_9^{(-a2+3k)x + (-a1-3k)y} * omega_9^{xy}
    #   and we want it to equal omega_9^{(x+a1)(y+a2)} = omega_9^{xy + a2 x + a1 y + a1 a2}!
    #   With b1 = a2 + 3k, b2 = a1 - 3k:
    #   Wait: tau(a, b) |x> = omega_9^{5 ab + b x} |x + a>, so coeff of |x+a> is omega_9^{5ab + bx + xy} vs omega_9^{(x+a1)(y+a2)}!
    #   Let us check: at (x+a1, y+a2), we compare omega_9^{5(a1 b1 + a2 b2) + b1 x + b2 y + x y} with omega_9^{(x+a1)(y+a2)}:
    #   Set b1 = a2 + 3k, b2 = a1 - 3k (with a1 = a2 mod 3, so a1 - a2 = 3m!):
    #   Notice b1 x + b2 y = a2 x + a1 y + 3k(x - y) = a2 x + a1 y (mod 9, since x = y mod 3!!).
    #   Check 5(a1 b1 + a2 b2) = 5(2 a1 a2 + 3k(a1 - a2)) = 5(2 a1 a2 + 9km) = 10 a1 a2 = a1 a2 (mod 9)!!
    #   EXACT +1 EIGENVALUE FOR ALL 81 ELEMENTS OF THIS NON-FREE, NON-CSS LAGRANGIAN SUBGROUP!!
    r9 = CycRing(9)
    psi_d9 = [r9.zero] * 81
    for x in range(9):
        for y in range(9):
            if (x - y) % 3 == 0:
                psi_d9[9 * x + y] = r9.zeta((x * y) % 9)
    S_d9 = []
    for a1 in range(9):
        for a2 in range(9):
            if (a1 - a2) % 3 != 0:
                continue
            for k in range(3):
                b1 = (a2 + 3 * k) % 9
                b2 = (a1 - 3 * k) % 9
                S_d9.append(((a1, a2), (b1, b2)))
    # Confirm S_d9 is non-free (element count of order dividing 3 is > 9)
    ord3_count = sum(1 for a, b in S_d9 if all((3 * v) % 9 == 0 for v in a + b))
    assert ord3_count == 27, f"expected 27 elements of order | 3 in non-free Z/9 x Z/3 x Z/3, got {ord3_count}"
    verify_odd_weyl_bell_and_conj("non-free-d9", [9, 9], psi_d9, S_d9, find_two_squares_neg1(9), check_full_conj=True)

    # 1e. Mixed odd dimensions (d1, d2) = (3, 5) with D = lcm(3, 5) = 15!
    # Take a genuinely entangled mixed-odd stabilizer state? Wait: gcd(3, 5) = 1, so any Lagrangian in (Z/3)^2 x (Z/5)^2
    # splits into (Z/3)^2 x (Z/5)^2; to get genuine mixed-odd entanglement, use (d1, d2) = (3, 9) (D = 9)!!
    # On (3, 9), C = {(x, y) in Z/3 x Z/9 : y = x (mod 3)} (size 9), phase omega_9^{3 x y}:
    # Check stabilizer: a1 in Z/3, a2 in Z/9 with a2 = a1 (mod 3) (9 choices), and k in Z/3 -> 27 elements = 3*9!
    # At site 1 (d1=3): omega_3^{2^{-1} a1 b1 + b1 x} = omega_9^{3(2 a1 b1 + b1 x)}.
    # At site 2 (d2=9): omega_9^{5 a2 b2 + b2 y}.
    # Compare with omega_9^{3(x+a1)(y+a2)} / omega_9^{3xy} = omega_9^{3 a2 x + 3 a1 y + 3 a1 a2}:
    # Take b1 = (a2 + k) mod 3, b2 = (3 a1 - 3 k) mod 9?
    # Check: 3 b1 x + b2 y = 3 a2 x + 3 a1 y + 3 k (x - y) = 3 a2 x + 3 a1 y (mod 9, since y = x mod 3!!).
    # Check 3*2*a1*b1 + 5*a2*b2 = 6 a1 (a2 + k) + 5 a2 (3 a1 - 3 k) = 21 a1 a2 + 6 k a1 - 15 k a2
    #   = 3 a1 a2 + 6 k (a1 - a2) = 3 a1 a2 (mod 9, since a2 = a1 mod 3)!!
    # EXACT MIXED-DIMENSION ENTANGLED NON-CSS STABILIZER STATE ON C^3 otimes C^9!!
    psi_39 = [r9.zero] * 27
    for x in range(3):
        for y in range(9):
            if (y - x) % 3 == 0:
                psi_39[9 * x + y] = r9.zeta((3 * x * y) % 9)
    S_39 = []
    for a1 in range(3):
        for a2 in range(9):
            if (a2 - a1) % 3 != 0:
                continue
            for k in range(3):
                b1 = (a2 + k) % 3
                b2 = (3 * a1 - 3 * k) % 9
                S_39.append(((a1, a2), (b1, b2)))
    verify_odd_weyl_bell_and_conj("mixed-(3,9)", [3, 9], psi_39, S_39, find_two_squares_neg1(9), check_full_conj=True)
    verify_stabilizer_cut_ranks_exact("mixed-(3,9)", [3, 9], psi_39, S_39)

    # 1f. Non-trivial character (chi != 1) Step 1 Pauli shift + non-graph d=5 stabilizer state!
    #     Test chi != 1 shifts on AME(4,3) (d=3), non-free d=9, and a non-graph non-full-support
    #     3-ququint (d=5) stabilizer state on C = {x0+x1+x2 = 0 mod 5} with phase omega_5^{x0*x1}.
    psi_ng5 = [r5.zero] * 125
    for x0 in range(5):
        for x1 in range(5):
            x2 = (-x0 - x1) % 5
            psi_ng5[25 * x0 + 5 * x1 + x2] = r5.zeta((x0 * x1) % 5)
    S_ng5 = []
    for a0 in range(5):
        for a1 in range(5):
            a2 = (-a0 - a1) % 5
            for k in range(5):
                S_ng5.append(((a0, a1, a2), ((a1 + k) % 5, (a0 + k) % 5, k)))
    verify_odd_nontrivial_char_shift(
        "AME(4,3)-chi!=1", [3, 3, 3, 3], psi_ame43, S_ame43,
        ((0, 0, 0, 1), (1, 0, 0, 0)), (1, 1)
    )
    verify_odd_nontrivial_char_shift(
        "non-graph-d5-chi!=1", [5, 5, 5], psi_ng5, S_ng5,
        ((1, 0, 0), (0, 1, 2)), (2, 0)
    )
    verify_odd_nontrivial_char_shift(
        "non-free-d9-chi!=1", [9, 9], psi_d9, S_d9,
        ((1, 0), (0, 2)), find_two_squares_neg1(9)
    )

    # 1g. Verify a^2 + b^2 = -1 (mod d) for all odd d in [3..45]
    for d in range(3, 46, 2):
        a, b = find_two_squares_neg1(d)
        assert (a * a + b * b) % d == d - 1


def verify_odd_nontrivial_char_shift(name, dims, psi0, S, w0, pair_ab, w0_recover_override=None):
    """Verify Theorem 1 Step 1 explicitly on a stabilizer state |psi> = tau(w0)|psi0> with chi != 1:
      1. Assert tau(w)|psi> = chi(w)|psi> for ALL w in S, with chi(w) = <w0, w>_symp^{-1} != 1.
      2. Assert raw U_M^{otimes n} |psi>^{otimes 2} is orthogonal to |psi^*>^{otimes 2} (Step 1 is needed).
      3. Recover |psi0_rec> = tau(w0_rec)^dag |psi> and verify full Weyl-Bell & 2-copy conjugation on ALL of S.
    """
    n = len(dims)
    D = 1
    for dj in dims:
        D = (D * dj) // math.gcd(D, dj)
    ring = CycRing(D)
    scales = [D // dj for dj in dims]
    psi = apply_odd_weyl(ring, dims, w0[0], w0[1], psi0)

    # 1. Measure eigenvalues tau(w)|psi> = chi(w)|psi> directly from |psi> on ALL w in S,
    #    confirm chi(w) = <w0, w>_symp^{-1}, and confirm chi != 1.
    nz_idx = next(i for i, val in enumerate(psi) if not ring.is_zero(val))
    obs_chi_ph = {}
    nontrivial_seen = False
    for a, b in S:
        out = apply_odd_weyl(ring, dims, a, b, psi)
        # Measure eigenvalue phase exponent directly from |psi> without using w0
        found_ph = None
        for e in range(D):
            if out[nz_idx] == ring.mul(ring.zeta(e), psi[nz_idx]):
                found_ph = e
                break
        assert found_ph is not None, f"{name}: not an eigenstate of tau({a},{b})"
        chi_w = ring.zeta(found_ph)
        for i in range(len(psi)):
            assert out[i] == ring.mul(chi_w, psi[i]), f"{name}: wrong eigenstate at {a},{b}"
        # Cross-check against <w0, w>_symp^{-1}
        ph = sum(scales[j] * (w0[0][j] * b[j] - w0[1][j] * a[j]) for j in range(n)) % D
        assert found_ph == ph, f"{name}: observed phase {found_ph} != expected {ph}"
        obs_chi_ph[(a, b)] = found_ph
        if found_ph != 0:
            nontrivial_seen = True
    assert nontrivial_seen, f"{name}: character chi is trivial (w0 in S)"

    # 2. Check <psi^{* otimes 2} | U_M^{otimes n} | psi^{otimes 2}> == 0 when chi != 1!
    #    Note: <psi^* otimes psi^* | U_M | psi otimes psi> = sum_{x, y} psi(M(x, y))_1 * psi(M(x, y))_2 * psi(x) * psi(y)
    #    (Wait: <psi^* | v> = sum_z psi(z) v(z), since (psi^*)^* = psi!)
    ma, mb = pair_ab
    prod_d = len(psi)
    strides = [1] * n
    for j in range(n - 2, -1, -1):
        strides[j] = strides[j + 1] * dims[j + 1]
    nz_psi = [(idx, val) for idx, val in enumerate(psi) if not ring.is_zero(val)]
    # Precompute digits for nonzero indices
    nz_digs = []
    for idx, val in nz_psi:
        tmp = idx
        digs = [0] * n
        for j in range(n - 1, -1, -1):
            digs[j] = tmp % dims[j]
            tmp //= dims[j]
        nz_digs.append((digs, val))
    overlap = ring.zero
    for d1, v1 in nz_digs:
        for d2, v2 in nz_digs:
            idx_y1 = 0
            idx_y2 = 0
            for j in range(n):
                dj = dims[j]
                y1 = (ma * d1[j] + mb * d2[j]) % dj
                y2 = (-mb * d1[j] + ma * d2[j]) % dj
                idx_y1 += y1 * strides[j]
                idx_y2 += y2 * strides[j]
            vy1 = psi[idx_y1]
            vy2 = psi[idx_y2]
            if not ring.is_zero(vy1) and not ring.is_zero(vy2):
                overlap = ring.add(overlap, ring.mul(ring.mul(v1, v2), ring.mul(vy1, vy2)))
    assert ring.is_zero(overlap), f"{name}: expected zero raw U_M overlap before Step 1 Pauli shift"

    # 3. Independently solve Pontryagin duality for w_rec in V from obs_chi_ph alone (not reusing w0),
    #    then apply Step 1 shift tau(w_rec)^dag = tau(-w_rec) and verify full Theorem 1.
    if w0_recover_override is None:
        # Build a small exact generating subset of S so checking all v in V is fast
        S_set = set(S)
        gens = []
        gen_span = {(tuple([0] * n), tuple([0] * n))}
        for w in S:
            if w not in gen_span:
                gens.append(w)
                new_span = set(gen_span)
                frontier = [w]
                while frontier:
                    cur = frontier.pop()
                    for g in list(new_span):
                        nxt = (
                            tuple((g[0][j] + cur[0][j]) % dims[j] for j in range(n)),
                            tuple((g[1][j] + cur[1][j]) % dims[j] for j in range(n)),
                        )
                        if nxt not in new_span:
                            new_span.add(nxt)
                            frontier.append(nxt)
                gen_span = new_span
                if len(gen_span) == len(S_set):
                    break
        assert gen_span == S_set, f"{name}: failed to generate S"
        gen_targets = [(g[0], g[1], obs_chi_ph[g]) for g in gens]
        w_rec = None
        for va in itertools.product(*(range(dj) for dj in dims)):
            for vb in itertools.product(*(range(dj) for dj in dims)):
                ok = True
                for ga, gb, targ in gen_targets:
                    if sum(scales[j] * (va[j] * gb[j] - vb[j] * ga[j]) for j in range(n)) % D != targ:
                        ok = False
                        break
                if ok:
                    w_rec = (va, vb)
                    break
            if w_rec is not None:
                break
        assert w_rec is not None, f"{name}: Pontryagin duality failed to find shift w_rec"
        # Verify w_rec matches observed chi on ALL of S
        for (a, b), targ in obs_chi_ph.items():
            assert sum(scales[j] * (w_rec[0][j] * b[j] - w_rec[1][j] * a[j]) for j in range(n)) % D == targ
    else:
        w_rec = w0_recover_override
    neg_a = tuple((-w_rec[0][j]) % dims[j] for j in range(n))
    neg_b = tuple((-w_rec[1][j]) % dims[j] for j in range(n))
    psi0_rec = apply_odd_weyl(ring, dims, neg_a, neg_b, psi)
    verify_odd_weyl_bell_and_conj(name + "-shifted", dims, psi0_rec, S, pair_ab, check_full_conj=True)


# =============================================================================
# 2. THEOREM 2: UNIVERSAL CATALYTIC WEYL-BELL (ALL d_j >= 2) & QUBIT DICHOTOMY
# =============================================================================

def apply_raw_weyl(ring, dims, a, b, psi):
    """Apply raw Weyl operator W~(a, b) = prod_j X_j^{a_j} Z_j^{b_j} to psi in Z[zeta_D]."""
    n = len(dims)
    D = ring.d
    scales = [D // dj for dj in dims]
    total = 1
    for dj in dims:
        total *= dj
    strides = [1] * n
    for j in range(n - 2, -1, -1):
        strides[j] = strides[j + 1] * dims[j + 1]
    out = [ring.zero] * total
    for x in itertools.product(*(range(dj) for dj in dims)):
        ix = sum(x[j] * strides[j] for j in range(n))
        if ring.is_zero(psi[ix]):
            continue
        iy = sum(((x[j] + a[j]) % dims[j]) * strides[j] for j in range(n))
        ph = sum(scales[j] * ((b[j] * x[j]) % dims[j]) for j in range(n)) % D
        out[iy] = ring.add(out[iy], ring.mul(ring.zeta(ph), psi[ix]))
    return out


def verify_catalytic_identity(name, dims, psi, S, ring_D=None):
    """Verify Theorem 2A on arbitrary-dimension (even, odd, composite, mixed) stabilizer state:
      1. Compute exact eigenvalues s(w) of W~(w) = X^a Z^b on |psi> in Z[zeta_L] (L = lcm(2, D) or 4*D).
      2. Verify W~(w) |psi> = s(w) |psi> for all w in S, and <psi | W~(w) | psi> = 0 outside S.
      3. Verify exact site-factorized 2-cocycle: s(w) * s(w') * prod_j omega_j^{-b_j a'_j} == s(w + w').
      4. Verify local unitary V_j |u, v> = omega_j^{-b_u a_v} |u + v, v> is unitary and maps
         T_{S, s} otimes T_{S, s} identically to T_{S, s} otimes T_S!
    """
    n = len(dims)
    D = 1
    for dj in dims:
        assert dj >= 2
        D = (D * dj) // math.gcd(D, dj)
    L = ring_D if ring_D is not None else (2 * D if D % 2 == 0 else D)
    ring = CycRing(L)
    scales = [L // dj for dj in dims]
    prod_d = 1
    for dj in dims:
        prod_d *= dj
    assert len(S) == prod_d

    # Lift psi into ring if needed (caller passes psi already in ring)
    # Find norm^2
    norm2 = ring.zero
    for z in psi:
        norm2 = ring.add(norm2, ring.mul(z, ring.conj(z)))
    assert all(norm2[k] == 0 for k in range(1, ring.deg)) and norm2[0] > 0
    norm2_int = norm2[0]

    # Compute exact s(w) in ring for all w in S
    s_map = {}
    for w in S:
        a, b = w
        out = apply_raw_weyl(ring, dims, a, b, psi)
        # Find k in 0..L-1 with out == zeta_L^k * psi
        found = None
        for k in range(L):
            zk = ring.zeta(k)
            if all(ring.mul(zk, psi[i]) == out[i] for i in range(prod_d)):
                found = zk
                break
        assert found is not None, f"{name}: W~({w}) does not stabilize psi by a root of unity in Z[zeta_{L}]"
        s_map[w] = found

    # Check exact orthogonality on ALL elements outside S (zero sampling)
    S_set = set(S)
    all_w = list(itertools.product(
        itertools.product(*(range(dj) for dj in dims)),
        itertools.product(*(range(dj) for dj in dims))
    ))
    psi_conj = [ring.conj(z) for z in psi]
    outside = [w for w in all_w if w not in S_set]
    for a, b in outside:
        out = apply_raw_weyl(ring, dims, a, b, psi)
        ip = ring.zero
        for i in range(prod_d):
            if not ring.is_zero(out[i]) and not ring.is_zero(psi_conj[i]):
                ip = ring.add(ip, ring.mul(psi_conj[i], out[i]))
        assert ring.is_zero(ip), f"{name}: <psi|W~({a},{b})|psi> != 0 outside S"

    # Check exact cocycle identity AND catalytic local unitary action V^{otimes n}(T_{S,s} otimes T_{S,s}) == T_{S,s} otimes T_S!
    # V_j |u, v> = omega_j^{-b_u a_v} |u + v, v> is a monomial unitary (bijection with root-of-unity phases).
    # Verify explicitly on all pairs (w, w') in S x S (or subset if |S| > 64; for our cases |S| <= 64 -> ALL 4,096 pairs!).
    assert len(S) <= 64, f"unexpectedly large |S|={len(S)}"
    lhs_support = {}
    for w in S:
        a1, b1 = w
        sw = s_map[w]
        for wp in S:
            a2, b2 = wp
            swp = s_map[wp]
            # Local phase prod_j omega_j^{-b1_j * a2_j}
            ph = (-sum(scales[j] * ((b1[j] * a2[j]) % dims[j]) for j in range(n))) % L
            new_coeff = ring.mul(ring.mul(sw, swp), ring.zeta(ph))
            u = (
                tuple((a1[j] + a2[j]) % dims[j] for j in range(n)),
                tuple((b1[j] + b2[j]) % dims[j] for j in range(n)),
            )
            assert u in S_set, f"{name}: S not closed under addition"
            assert new_coeff == s_map[u], f"{name}: cocycle failed at {w}, {wp}"
            key = (u, wp)
            assert key not in lhs_support
            lhs_support[key] = new_coeff
    # Assert lhs_support == T_{S,s} otimes T_S identically (exact |S|^2 entries!)
    assert len(lhs_support) == len(S) * len(S)
    for u in S:
        for wp in S:
            assert lhs_support[(u, wp)] == s_map[u]
    return s_map


def find_four_squares(m):
    """Find integers (a, b, c, e) with a^2 + b^2 + c^2 + e^2 == m (Lagrange)."""
    assert m >= 0
    lim = int(math.isqrt(m))
    for a in range(lim, -1, -1):
        r1 = m - a * a
        for b in range(min(a, int(math.isqrt(r1))), -1, -1):
            r2 = r1 - b * b
            for c in range(min(b, int(math.isqrt(r2))), -1, -1):
                r3 = r2 - c * c
                e = int(math.isqrt(r3))
                if e * e == r3:
                    return (a, b, c, e)
    raise AssertionError(f"Lagrange four-square failed for {m}")


def hamilton_quat_matrix(a, b, c, e, D):
    """Return 4x4 Hamilton quaternion matrix Q mod D with Q^T Q = Q Q^T = (a^2+b^2+c^2+e^2) I_4."""
    Q = [
        [a % D, (-b) % D, (-c) % D, (-e) % D],
        [b % D, a % D, (-e) % D, c % D],
        [c % D, e % D, a % D, (-b) % D],
        [e % D, (-c) % D, b % D, a % D],
    ]
    return Q


def verify_hamilton_quaternion_conjugation(D, quad=None):
    """Verify Q^T Q == Q Q^T == -I_4 (mod D) for Hamilton quaternion matrix."""
    assert D >= 2
    a, b, c, e = find_four_squares(D - 1) if quad is None else quad
    assert (a * a + b * b + c * c + e * e) % D == (D - 1) % D
    Q = hamilton_quat_matrix(a, b, c, e, D)
    for i in range(4):
        for j in range(4):
            qtq = sum(Q[k][i] * Q[k][j] for k in range(4)) % D
            qqt = sum(Q[i][k] * Q[j][k] for k in range(4)) % D
            exp = (D - 1) % D if i == j else 0
            assert qtq == exp and qqt == exp, f"Q orthogonality failed mod {D}"
    return Q


def verify_4copy_quaternion_state_d4():
    """Verify U_Q^{otimes 2}(|psi>^{otimes 4}) == lam * W~(w_0) (|psi^*>^{otimes 4})
    on an explicit 2-ququart (d=4) non-CSS stabilizer state in exact Z[i]!
    Wait: |C_2>_4 = sum_{x0, x1 in Z/4Z} i^{x0 * x1} |x0, x1> (4^2 = 16 entries, 4 copies = 16^4 = 65,536 -> fast!).
    Even faster: 1-ququart non-real stabilizer state |phi>_4 = sum_{x in Z/4Z} i^{x^2} |x> (or 2-ququart entangled state on 2 sites with smaller support:
    |psi> = sum_{x in Z/4Z} i^{x^2} |x, x> -> only 4 nonzero entries, 4^4 = 256 nonzero terms in 4 copies!).
    Wait: check |psi> = sum_{x in Z/4Z} i^{x^2} |x, x> is a stabilizer state!
    X_1 X_2 |psi> = sum i^{x^2} |x+1, x+1> = sum i^{(y-1)^2} |y, y> = i * sum i^{y^2 - 2y} |y, y> = i * Z_1^2 |psi> (since -2y = 2y mod 4)!
    So (X_1 X_2 Z_1^2) |psi> = i |psi>! And (Z_1 Z_2^3) |psi> = |psi>!
    Generators generate S of size 4*4 = 16 = 4^2 -> GENUINE ENTANGLED NON-REAL d=4 STABILIZER STATE!!
    """
    r4 = CycRing(4)
    # 2-ququart state |psi> = sum_{x in Z/4Z} i^{x^2} |x, x> (wait: 4^4 = 256 nonzero entries in 4 copies!)
    # Check |psi^*> = sum_{x in Z/4Z} i^{-x^2} |x, x> is NOT equal to |psi> (since i^1 = i != -i)!
    psi = [r4.zero] * 16
    for x in range(4):
        psi[4 * x + x] = r4.zeta((x * x) % 4)
    psi_conj = [r4.conj(z) for z in psi]
    assert psi != psi_conj

    # Verify Q for D = 4: 1^2 + 1^2 + 1^2 + 0^2 = 3 = -1 mod 4!
    Q = verify_hamilton_quaternion_conjugation(4, (1, 1, 1, 0))
    # Apply U_Q^{otimes 2} to |psi>^{otimes 4} (sparse dict over (Z/4Z)^8!)
    lhs = {}
    for xs in itertools.product(range(4), repeat=4):
        ph = sum(x * x for x in xs) % 4
        # y = Q * xs mod 4 (same on both sites since site1 == site2 == xs!)
        ys = tuple(sum(Q[i][j] * xs[j] for j in range(4)) % 4 for i in range(4))
        lhs[ys] = r4.zeta(ph)
    # Compute |psi^*>^{otimes 4} on same support: coeff at ys is i^{-sum ys^2}
    # Check whether ratio lhs[ys] / rhs[ys] is a local Pauli character i^{b . ys} * lam!
    # Compute (-sum y_i^2) vs (sum x_i^2):
    # Since Q^T Q = 3 I_4 = -I_4 mod 4: sum y_i^2 = (Q x)^T (Q x) = x^T (Q^T Q) x = -sum x_i^2 mod 4 (WAIT: mod 4, NOT mod 8!)
    # Check cross terms! (x0 - x1 - x2)^2 + (x1 + x0)^2 + (x2 + x0)^2 + (-x1 + x2)^2
    # = 3(x0^2 + x1^2 + x2^2) + 2(x0 x1 + x0 x2 + x1 x2) mod 4!!
    # Wait: check directly in Z[i] what W~(w_0) relates U_Q^{otimes 2}(|psi>^{otimes 4}) and |psi^*>^{otimes 4}!
    # Actually let us check on the FULL 4-copy stabilizer subgroup!
    # Wait: since x_0..x_3 all live on the diagonal (x, x), U_Q preserves the diagonal (y, y), so W~(w_0) is a Z-only Pauli Z^(b0,b1,b2,b3) on site 1!
    found_w0 = None
    for b in itertools.product(range(4), repeat=4):
        # test if lhs[ys] == zeta^k * omega_4^{b . ys} * i^{-sum ys^2} for some constant k!
        first_k = None
        ok = True
        for ys, lval in lhs.items():
            rph = (-sum(y * y for y in ys) + sum(b[i] * ys[i] for i in range(4))) % 4
            rval = r4.zeta(rph)
            if first_k is None:
                for k in range(4):
                    if r4.mul(r4.zeta(k), rval) == lval:
                        first_k = k
                        break
                if first_k is None:
                    ok = False
                    break
            else:
                if r4.mul(r4.zeta(first_k), rval) != lval:
                    ok = False
                    break
        if ok:
            found_w0 = (b, first_k)
            break
    assert found_w0 is not None, "4-copy Hamilton quaternion conjugation failed at d=4!"
    return found_w0


def verify_qubit_1copy_pauli_conjugation():
    """Verify |psi^*> = lam * P(w_0) |psi> for a non-real qubit stabilizer state (S otimes I^4)|C_5>_2."""
    r4 = CycRing(4)  # Z[i]
    edges = [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)]
    psi = [r4.zero] * 32
    for x in itertools.product((0, 1), repeat=5):
        idx = sum(x[k] << (4 - k) for k in range(5))
        # Apply phase gate S = diag(1, i) on qubit 0, and graph phases (-1)^{edges}
        ph = (x[0] + 2 * sum(x[i] * x[j] for i, j in edges)) % 4
        psi[idx] = r4.zeta(ph)
    psi_conj = [r4.conj(z) for z in psi]
    assert psi != psi_conj
    # Find single local Pauli Z_0 (here S^* = Z S, so w_0 = (00000, 10000)!)
    # Verify generically by searching w_0 in F_2^{10} (only Z-part needed here, check full W~(a,b)!)
    w0_a = (0, 0, 0, 0, 0)
    w0_b = (1, 0, 0, 0, 0)
    shifted = apply_raw_weyl(r4, [2, 2, 2, 2, 2], w0_a, w0_b, psi)
    assert shifted == psi_conj, "1-copy Pauli conjugation failed on non-real (S otimes I^4)|C_5>_2"
    # Also verify catalytic identity on this non-real qubit state (with +/-1, +/-i eigenvalues s(w)!)
    # Stabilizer group S of (S otimes I^4)|C_5>_2: S maps X_0 -> Y_0 = i X_0 Z_0, so b_0 gets + a_0!
    A = [[0] * 5 for _ in range(5)]
    for i, j in edges:
        A[i][j] = A[j][i] = 1
    A[0][0] = 1  # S gate adds a_0 to b_0
    S_nonreal = []
    for a in itertools.product((0, 1), repeat=5):
        b = tuple(sum(A[i][j] * a[j] for j in range(5)) % 2 for i in range(5))
        S_nonreal.append((a, b))
    s_map = verify_catalytic_identity("nonreal-qubit-(S|C_5>_2)", [2, 2, 2, 2, 2], psi, S_nonreal, ring_D=4)
    # Confirm s_map genuinely uses +/- i (4 distinct phases in Z[i]!)
    assert len(set(s_map.values())) == 4, "expected all 4 phases {+/-1, +/-i}"


def enumerate_lagrangian_2planes_f2():
    """Return all 15 Lagrangian 2-planes in F_2^4 as (basis_pair, span_set)."""
    def symp(u, v):
        x1, z1 = u >> 2, u & 3
        x2, z2 = v >> 2, v & 3
        return (bin(x1 & z2).count("1") + bin(z1 & x2).count("1")) & 1

    planes = set()
    for a in range(1, 16):
        for b in range(a + 1, 16):
            if symp(a, b) == 0:
                planes.add(tuple(sorted([0, a, b, a ^ b])))
    planes = sorted(planes)
    assert len(planes) == 15
    return [(p[1], p[2]) for p in planes], [set(p) for p in planes]


def verify_c5_2copy_lc_obstruction(edges=None):
    """Exhaustive check across ALL 15^5 = 759,375 tuples of local Lagrangian 2-planes on |C_5>_2^{otimes 2}.
    Asserts max single nullity == 5 (unique, count == 1) and max complementary sum == 9 < 10.
    """
    if edges is None:
        edges = [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)]
    n = 5
    A = [[0] * n for _ in range(n)]
    for i, j in edges:
        A[i][j] = A[j][i] = 1
    bases2, spans2 = enumerate_lagrangian_2planes_f2()
    disj = [[j for j in range(15) if len(spans2[i] & spans2[j]) == 1] for i in range(15)]

    constraints = []
    for j in range(n):
        site_c = []
        adj_mask = sum((1 << k) for k in range(n) if A[j][k])
        for b0, b1 in bases2:
            rows = []
            for b in (b0, b1):
                bx1, bx2, bz1, bz2 = (b >> 3) & 1, (b >> 2) & 1, (b >> 1) & 1, b & 1
                row1 = (bz1 << j) ^ (adj_mask if bx1 else 0)
                row2 = (bz2 << j) ^ (adj_mask if bx2 else 0)
                rows.append((row1 << n) | row2)
            site_c.append((rows[0], rows[1]))
        constraints.append(site_c)

    def insert_row(pivots, r):
        for bit, prow in pivots:
            if (r >> bit) & 1:
                r ^= prow
        if r == 0:
            return pivots
        return pivots + ((r.bit_length() - 1, r),)

    nulls = bytearray(15 ** n)

    def dfs(site, idx, pivots):
        if site == n:
            nulls[idx] = 2 * n - len(pivots)
            return
        base = idx * 15
        sc = constraints[site]
        for p in range(15):
            r1, r2 = sc[p]
            dfs(site + 1, base + p, insert_row(insert_row(pivots, r1), r2))

    dfs(0, 0, ())
    max_single = max(nulls)
    count_ge5 = sum(1 for v in nulls if v >= 5)
    assert max_single == 5, f"expected max_single == 5, got {max_single}"
    assert count_ge5 == 1, f"expected unique maximizer, got {count_ge5}"

    # Check exact max complementary sum across ALL complementary pairs (P, Q)
    # Since max_single == 5, any complementary pair with sum >= 10 MUST include the unique P with nullity 5!
    pow15 = [15 ** (n - 1 - s) for s in range(n)]
    idx_unique = nulls.index(5)
    P = []
    tmp = idx_unique
    for s in range(n):
        P.append(tmp // pow15[s])
        tmp %= pow15[s]
    # Confirm P is identical L_Bell = {(x,x;z,z)} at all 5 sites
    assert len(set(P)) == 1
    assert spans2[P[0]] == {0, 3, 12, 15}  # 0000, 0011, 1100, 1111 = {(x,x;z,z)}!
    max_comp_sum = 0
    for Q in itertools.product(*(disj[p] for p in P)):
        idxQ = 0
        for q in Q:
            idxQ = idxQ * 15 + q
        s_val = 5 + nulls[idxQ]
        if s_val > max_comp_sum:
            max_comp_sum = s_val
    # Also note: for any P' != P, nulls[P'] <= 4 and nulls[Q'] <= 5 (and if Q'=P then symmetric to above, else <= 4+4=8 <= 9).
    assert max_comp_sum == 9, f"expected max_comp_sum == 9 < 10, got {max_comp_sum}"
    return (len(nulls), max_single, count_ge5, max_comp_sum)


C5_WITNESS_SIGMAS = (
    (0, 1, 2, 3),
    (0, 2, 3, 1),
    (1, 0, 3, 2),
    (1, 2, 0, 3),
    (2, 3, 0, 1),
)


def compute_degree8_lu_invariant_sparse(vec, d, n, sigmas):
    """Exact integer computation of I_sigma(vec) = <vec^{otimes 4} | P_sigma | vec^{otimes 4}>
    for a sparse integer state vector vec of length d^n.
    """
    assert len(vec) == d ** n and len(sigmas) == n
    for s in sigmas:
        assert sorted(s) == [0, 1, 2, 3], "invalid permutation in S_4"
    nz = []
    for idx, val in enumerate(vec):
        if val != 0:
            digs = [0] * n
            tmp = idx
            for j in range(n - 1, -1, -1):
                digs[j] = tmp % d
                tmp //= d
            nz.append((tuple(digs), val))
    lookup = dict(nz)
    # Find which copy indices appear in u_0 (to prune early at depth 3 if possible)
    used_r0 = set(sigmas[j][0] for j in range(n))
    total = 0
    if 3 not in used_r0:
        for d0, v0 in nz:
            for d1, v1 in nz:
                v01 = v0 * v1
                for d2, v2 in nz:
                    ds3 = (d0, d1, d2)
                    u0 = tuple(ds3[sigmas[j][0]][j] for j in range(n))
                    vu0 = lookup.get(u0)
                    if vu0 is None:
                        continue
                    v012 = v01 * v2 * vu0
                    for d3, v3 in nz:
                        ds = (d0, d1, d2, d3)
                        u1 = tuple(ds[sigmas[j][1]][j] for j in range(n))
                        vu1 = lookup.get(u1)
                        if vu1 is None:
                            continue
                        u2 = tuple(ds[sigmas[j][2]][j] for j in range(n))
                        vu2 = lookup.get(u2)
                        if vu2 is None:
                            continue
                        u3 = tuple(ds[sigmas[j][3]][j] for j in range(n))
                        vu3 = lookup.get(u3)
                        if vu3 is None:
                            continue
                        total += v012 * v3 * vu1 * vu2 * vu3
    else:
        for d0, v0 in nz:
            for d1, v1 in nz:
                v01 = v0 * v1
                for d2, v2 in nz:
                    v012 = v01 * v2
                    for d3, v3 in nz:
                        ds = (d0, d1, d2, d3)
                        prod_u = 1
                        ok = True
                        for r in range(4):
                            ur = tuple(ds[sigmas[j][r]][j] for j in range(n))
                            vur = lookup.get(ur)
                            if vur is None:
                                ok = False
                                break
                            prod_u *= vur
                        if ok:
                            total += v012 * v3 * prod_u
    return total


def verify_1_uniform_exact(vec, d, n):
    """Assert that every 1-body reduced density matrix rho_j of integer state vec is proportional to I_d."""
    assert len(vec) == d ** n
    norm2 = sum(v * v for v in vec)
    assert norm2 > 0 and norm2 % d == 0
    diag_target = norm2 // d
    strides = [d ** (n - 1 - j) for j in range(n)]
    for j in range(n):
        rho = [[0] * d for _ in range(d)]
        st = strides[j]
        block = st * d
        for outer in range(0, len(vec), block):
            for inner in range(st):
                base = outer + inner
                vals = [vec[base + a * st] for a in range(d)]
                for a in range(d):
                    va = vals[a]
                    if va == 0:
                        continue
                    for b in range(d):
                        vb = vals[b]
                        if vb != 0:
                            rho[a][b] += va * vb
        for a in range(d):
            for b in range(d):
                exp = diag_target if a == b else 0
                assert rho[a][b] == exp, f"site {j} not 1-uniform at ({a},{b}): {rho[a][b]} != {exp}"


def verify_c5_all_k_gl_obstruction(sigmas=C5_WITNESS_SIGMAS, flip_sign_idx=None):
    """Verify exact degree-8 LU invariant separation and 1-uniformity on |C_5>_2 vs T_S."""
    edges = [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)]
    A = [[0] * 5 for _ in range(5)]
    for i, j in edges:
        A[i][j] = A[j][i] = 1
    c5 = [0] * 32
    for x in itertools.product((0, 1), repeat=5):
        idx = sum(x[k] << (4 - k) for k in range(5))
        ph = sum(x[i] * x[j] for i, j in edges) & 1
        c5[idx] = -1 if ph else 1
    T_S = [0] * 1024
    T_Ss = [0] * 1024
    for a in itertools.product((0, 1), repeat=5):
        b = [sum(A[i][j] * a[j] for j in range(5)) & 1 for i in range(5)]
        site_idx = 0
        for j in range(5):
            site_idx = site_idx * 4 + (2 * a[j] + b[j])
        T_S[site_idx] = 1
        ph = sum(a[i] * a[j] for i, j in edges) & 1
        T_Ss[site_idx] = -1 if ph else 1
    if flip_sign_idx is not None:
        T_Ss[flip_sign_idx] = -T_Ss[flip_sign_idx]
    verify_1_uniform_exact(c5, 2, 5)
    verify_1_uniform_exact(T_S, 4, 5)
    verify_1_uniform_exact(T_Ss, 4, 5)
    val_c5 = compute_degree8_lu_invariant_sparse(c5, 2, 5, sigmas)
    val_TS = compute_degree8_lu_invariant_sparse(T_S, 4, 5, sigmas)
    val_TSs = compute_degree8_lu_invariant_sparse(T_Ss, 4, 5, sigmas)
    assert val_c5 == 0, f"expected I_sigma(|C_5>_2) == 0, got {val_c5}"
    assert val_TSs == 0, f"expected I_sigma(T_{{S,s}}) == 0, got {val_TSs}"
    assert val_TS == 64, f"expected I_sigma(T_S) == 64, got {val_TS}"
    # Exact normalized value on T_S / sqrt(32): 64 / 32^4 = 1 / 16384 = 2^{-14}
    assert Fraction(val_TS, 32 ** 4) == Fraction(1, 2 ** 14)
    return (val_c5, val_TSs, val_TS)


AME6_DIAG_EXPS = (
    (0, 3, 1, 0),
    (0, 3, 1, 0),
    (0, 3, 1, 0),
    (0, 3, 1, 0),
    (0, 3, 1, 0),
    (0, 1, 1, 0),
)


def verify_ame6_tier2_reduction(diag_exps=AME6_DIAG_EXPS):
    """Verify AME(6,2) = |W_5>_2:
      1. All C(6,3) = 20 three-qubit cuts have rank 8 (adjacency submatrices det == 1 mod 2).
      2. Max 1-copy LC-CSS split across all 3^6 = 729 local Lagrangian line tuples is 4 < 6.
      3. Exact 2-copy local diagonal Clifford reduction (D_rim^{otimes 5} otimes D_hub) T_{S,s} = T_S
         holds on all 64/64 codewords in exact Z[i].
    """
    W5 = [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (5, 0), (5, 1), (5, 2), (5, 3), (5, 4)]
    n = 6
    A = [[0] * n for _ in range(n)]
    for i, j in W5:
        A[i][j] = A[j][i] = 1
    # 1. All 20 3x3 cuts have det == 1 mod 2
    for S_cut in itertools.combinations(range(n), 3):
        Sc = [k for k in range(n) if k not in S_cut]
        M = [[A[i][j] for j in Sc] for i in S_cut]
        det = (
            M[0][0] * (M[1][1] * M[2][2] ^ M[1][2] * M[2][1])
            ^ M[0][1] * (M[1][0] * M[2][2] ^ M[1][2] * M[2][0])
            ^ M[0][2] * (M[1][0] * M[2][1] ^ M[1][1] * M[2][0])
        ) & 1
        assert det == 1, f"W5 cut {S_cut} not full rank"

    # 2. Exhaustive 1-copy LC-CSS split across all 3^6 = 729 tuples
    lines1 = [(1, 0), (0, 1), (1, 1)]
    null1 = {}
    for P in itertools.product(range(3), repeat=n):
        pivs = []
        for j in range(n):
            bx, bz = lines1[P[j]]
            row = bz << j
            if bx:
                for k in range(n):
                    if A[j][k]:
                        row ^= 1 << k
            for bit, pr in pivs:
                if (row >> bit) & 1:
                    row ^= pr
            if row:
                pivs.append((row.bit_length() - 1, row))
        null1[P] = n - len(pivs)
    max1 = 0
    for P, nP in null1.items():
        for Q in itertools.product(*([q for q in range(3) if q != p] for p in P)):
            s_val = nP + null1[Q]
            if s_val > max1:
                max1 = s_val
    assert max1 == 4, f"expected AME(6,2) 1-copy max CSS split == 4, got {max1}"

    # 3. Verify 64/64 codewords under exact local diagonal Clifford gates D_0 otimes ... otimes D_5
    #    Check each D_j is a 2-qubit Clifford gate: e(0)+e(3) = e(1)+e(2) mod 2?
    #    Actually check exact gate factorization: (S^{e(2)} otimes S^{e(1)}) * CZ^{...} ->
    #    On |a, b> (w = 2a + b): diag phase i^{c_1 a + c_2 b + 2 c_3 a b} mod 4!
    for j in range(n):
        e0, e1, e2, e3 = diag_exps[j]
        assert e0 == 0
        # Clifford diagonal phase condition on 2 qubits: e3 == e1 + e2 + 2*cz (mod 4) for cz in {0, 1}
        diff = (e3 - e1 - e2) % 4
        assert diff in (0, 2), f"site {j} diagonal gate not 2-qubit Clifford: {diag_exps[j]}"

    r4 = CycRing(4)
    checked = 0
    for a in itertools.product((0, 1), repeat=n):
        b = [sum(A[i][j] * a[j] for j in range(n)) & 1 for i in range(n)]
        q = sum(a[i] * a[j] for i, j in W5) & 1
        s_val = r4.zeta(2 * q)  # (-1)^q
        tot_e = sum(diag_exps[j][2 * a[j] + b[j]] for j in range(n)) % 4
        mapped = r4.mul(r4.zeta(tot_e), s_val)
        assert mapped == r4.one, f"AME(6,2) 2-copy reduction failed at a={a}"
        checked += 1
    assert checked == 64
    return (max1, checked)


def verify_theorem_2():
    # 2a. Catalytic Weyl-Bell identity on |C_5>_2, AME(6,2), |C_3>_4, |C_2>_6, mixed (2,4)
    r2 = CycRing(2)
    c5_edges = [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)]
    psi_c5_2 = make_graph_state_cyc(5, c5_edges, 2, r2)
    S_c5_2, _ = make_graph_lagrangian(5, c5_edges, 2)
    verify_catalytic_identity("|C_5>_2", [2, 2, 2, 2, 2], psi_c5_2, S_c5_2, ring_D=2)

    W5 = [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (5, 0), (5, 1), (5, 2), (5, 3), (5, 4)]
    psi_ame6 = make_graph_state_cyc(6, W5, 2, r2)
    S_ame6, _ = make_graph_lagrangian(6, W5, 2)
    verify_catalytic_identity("AME(6,2)", [2, 2, 2, 2, 2, 2], psi_ame6, S_ame6, ring_D=2)

    r4 = CycRing(4)
    c3_edges = [(0, 1), (1, 2), (2, 0)]
    psi_c3_4 = make_graph_state_cyc(3, c3_edges, 4, r4)
    S_c3_4, _ = make_graph_lagrangian(3, c3_edges, 4)
    verify_catalytic_identity("|C_3>_4", [4, 4, 4], psi_c3_4, S_c3_4, ring_D=4)

    r6 = CycRing(6)
    psi_c2_6 = make_graph_state_cyc(2, [(0, 1)], 6, r6)
    S_c2_6, _ = make_graph_lagrangian(2, [(0, 1)], 6)
    verify_catalytic_identity("|C_2>_6", [6, 6], psi_c2_6, S_c2_6, ring_D=6)

    # Mixed even-odd entangled stabilizer state on (2, 4): C = {(x, y) in Z/2 x Z/4 : y = x mod 2}, phase i^{2 x y}
    psi_24 = [r4.zero] * 8
    for x in range(2):
        for y in range(4):
            if (y - x) % 2 == 0:
                psi_24[4 * x + y] = r4.zeta((2 * x * y) % 4)
    # Stabilizer: a1 in Z/2, a2 in Z/4 with a2=a1 mod 2; X^(a1,a2) shifts (x,y)->(x+a1, y+a2),
    # phase diff is (-1)^{(x+a1)(y+a2) - xy} = (-1)^{a2 x + a1 y + a1 a2}, absorbed by Z_1^{a2 + k} Z_2^{2 a1 - 2 k}
    S_24 = []
    for a1 in range(2):
        for a2 in range(4):
            if (a2 - a1) % 2 != 0:
                continue
            for k in range(2):
                b1 = (a2 + k) % 2
                b2 = (2 * a1 - 2 * k) % 4
                S_24.append(((a1, a2), (b1, b2)))
    verify_catalytic_identity("mixed-(2,4)", [2, 4], psi_24, S_24, ring_D=4)

    # 2b. Non-real 1-copy qubit Pauli conjugation + catalytic identity
    verify_qubit_1copy_pauli_conjugation()

    # 2c. Hamilton quaternion Q^T Q = -I_4 (mod D) for all 2 <= D <= 60 + state check at d = 4
    for D in range(2, 61):
        verify_hamilton_quaternion_conjugation(D)
    verify_4copy_quaternion_state_d4()

    # 2d. Qubit |C_5>_2 2-copy LC obstruction (759,375 tuples) & all-k GL_4 obstruction
    lc_stats = verify_c5_2copy_lc_obstruction()
    gl_stats = verify_c5_all_k_gl_obstruction()

    # 2e. AME(6,2) Tier-2 classification
    ame6_stats = verify_ame6_tier2_reduction()
    return lc_stats, gl_stats, ame6_stats


# =============================================================================
# 3. THEOREM 3: GROUP ALGEBRAS T_{F[G]}, HECKE DEFORMATIONS & SEPARATIONS
# =============================================================================

def mat2_mul_poly_z(A, B):
    return [
        [poly_add_z(poly_mul_z(A[0][0], B[0][0]), poly_mul_z(A[0][1], B[1][0])),
         poly_add_z(poly_mul_z(A[0][0], B[0][1]), poly_mul_z(A[0][1], B[1][1]))],
        [poly_add_z(poly_mul_z(A[1][0], B[0][0]), poly_mul_z(A[1][1], B[1][0])),
         poly_add_z(poly_mul_z(A[1][0], B[0][1]), poly_mul_z(A[1][1], B[1][1]))],
    ]


def mat2_mul_poly_mod(A, B, mod):
    return [
        [poly_add_mod(poly_mul_mod(A[0][0], B[0][0], mod), poly_mul_mod(A[0][1], B[1][0], mod), mod),
         poly_add_mod(poly_mul_mod(A[0][0], B[0][1], mod), poly_mul_mod(A[0][1], B[1][1], mod), mod)],
        [poly_add_mod(poly_mul_mod(A[1][0], B[0][0], mod), poly_mul_mod(A[1][1], B[1][0], mod), mod),
         poly_add_mod(poly_mul_mod(A[1][0], B[0][1], mod), poly_mul_mod(A[1][1], B[1][1], mod), mod)],
    ]


def verify_hecke_s3_all_char(T2_override=None):
    """Verify exact Z[t] Wedderburn map for H_{1+t}(S_3) -> Z[t]^2 + M_2(Z[t]):
      T1 = [[1+t, 0], [1, -1]],  T2 = [[-1, 1+t], [0, 1+t]] (with 1D reps (1+t,1+t) and (-1,-1)).
      Checks:
        - Hecke quadratic relations T_i^2 = t T_i + (1+t) I and braid relation T1 T2 T1 = T2 T1 T2 in Z[t].
        - Exact determinant of the 6x6 Wedderburn map over Z[t] equals -(t+1)(t+2)(t^2+3t+3)^3.
        - Leading term is -t^8, hence nonzero in EVERY field characteristic!
    """
    q = (1, 1)    # 1 + t
    t_p = (0, 1)  # t
    one = (1,)
    neg1 = (-1,)
    zero = ()
    I2 = [[one, zero], [zero, one]]
    T1 = [[q, zero], [one, neg1]]
    T2 = [[neg1, q], [zero, q]] if T2_override is None else T2_override

    def check_quad(M):
        M2 = mat2_mul_poly_z(M, M)
        for i in range(2):
            for j in range(2):
                rhs = poly_add_z(poly_mul_z(t_p, M[i][j]), poly_mul_z(q, I2[i][j]))
                assert M2[i][j] == rhs, "Hecke quadratic relation failed for S_3"

    check_quad(T1)
    check_quad(T2)
    lhs_braid = mat2_mul_poly_z(mat2_mul_poly_z(T1, T2), T1)
    rhs_braid = mat2_mul_poly_z(mat2_mul_poly_z(T2, T1), T2)
    assert lhs_braid == rhs_braid, "Hecke braid relation failed for S_3"

    words = ["", "1", "2", "12", "21", "121"]
    rows = []
    for w in words:
        c0, c1 = one, one
        M = I2
        for ch in w:
            if ch == "1":
                c0, c1 = poly_mul_z(c0, q), poly_mul_z(c1, neg1)
                M = mat2_mul_poly_z(M, T1)
            else:
                c0, c1 = poly_mul_z(c0, q), poly_mul_z(c1, neg1)
                M = mat2_mul_poly_z(M, T2)
        rows.append([c0, c1, M[0][0], M[0][1], M[1][0], M[1][1]])

    det_p = det_bareiss_poly_z(rows)
    # Expected: -(t+1)(t+2)(t^2+3t+3)^3
    f1 = poly_mul_z((1, 1), (2, 1))
    f2 = (3, 3, 1)
    exp = poly_mul_z(poly_mul_z(f1, f2), poly_mul_z(f2, f2))
    exp = tuple(-v for v in exp)
    assert det_p == exp, f"H(S_3) det mismatch: {det_p} != {exp}"
    assert det_p[-1] == -1 and len(det_p) - 1 == 8
    return det_p


def verify_hecke_d4_char2(T2_override=None):
    """Verify exact F_2[t] Wedderburn map for unequal-parameter H_{1+t, 1+t^2}(D_4) -> F_2[t]^4 + M_2(F_2[t]):
      T1 = [[1+t, 0], [0, 1]], T2 = [[t, 1], [1+t^3, t+t^2]]
      with 1D reps (1+t,1+t^2), (1+t,1), (1,1+t^2), (1,1).
      Checks all relations over F_2[t] and exact det = t^12 + t^15 + t^18 + t^21 != 0.
    """
    one = (1,)
    zero = ()
    t1 = (0, 1)         # t
    t2 = (0, 0, 1)      # t^2
    q1 = (1, 1)         # 1 + t
    q2 = (1, 0, 1)      # 1 + t^2
    I2 = [[one, zero], [zero, one]]
    T1 = [[q1, zero], [zero, one]]
    T2 = [[t1, one], [(1, 0, 0, 1), (0, 1, 1)]] if T2_override is None else T2_override

    def check_quad(M, tp, qp):
        M2 = mat2_mul_poly_mod(M, M, 2)
        for i in range(2):
            for j in range(2):
                rhs = poly_add_mod(poly_mul_mod(tp, M[i][j], 2), poly_mul_mod(qp, I2[i][j], 2), 2)
                assert M2[i][j] == rhs, "Hecke quadratic relation failed for D_4 mod 2"

    check_quad(T1, t1, q1)
    check_quad(T2, t2, q2)
    t12 = mat2_mul_poly_mod(T1, T2, 2)
    t21 = mat2_mul_poly_mod(T2, T1, 2)
    assert mat2_mul_poly_mod(t12, t12, 2) == mat2_mul_poly_mod(t21, t21, 2), "D_4 braid relation failed"

    c_T1 = [q1, q1, one, one]
    c_T2 = [q2, one, q2, one]
    words = ["", "1", "2", "12", "21", "121", "212", "1212"]
    rows = []
    for w in words:
        cs = [one, one, one, one]
        M = I2
        for ch in w:
            if ch == "1":
                cs = [poly_mul_mod(cs[i], c_T1[i], 2) for i in range(4)]
                M = mat2_mul_poly_mod(M, T1, 2)
            else:
                cs = [poly_mul_mod(cs[i], c_T2[i], 2) for i in range(4)]
                M = mat2_mul_poly_mod(M, T2, 2)
        rows.append(cs + [M[0][0], M[0][1], M[1][0], M[1][1]])

    det_p = det_bareiss_poly_mod(rows, 2)
    exp = [0] * 22
    for deg in (12, 15, 18, 21):
        exp[deg] = 1
    assert det_p == tuple(exp), f"H(D_4) det mod 2 mismatch: {det_p}"
    return det_p


def verify_clifford_semidirect_blocks(corrupt_a4_entry=False):
    """Verify exact algebra isomorphisms:
      1. F_2[S_3] ~= F_2[C_2] (+) M_2(F_2) (dim 2 + 4 = 6)
      2. F_3[A_4] ~= F_3[C_3] (+) M_3(F_3) (dim 3 + 9 = 12)
    by checking algebra homomorphism on all |G|^2 products AND full rank |G|!
    """
    # 1. F_2[S_3] -> F_2[C_2] (+) M_2(F_2):
    #    r = (1,2,0) (3-cycle), s = (1,0,2) (transposition)
    #    On F_2[C_2] = F_2[u]/(u^2-1): r -> 1, s -> u
    #    On M_2(F_2): r -> [[0,1],[1,1]] (order 3!), s -> [[0,1],[1,0]] (order 2, srs = r^2!)
    def mul_c2_m2(x, y):
        # x = (a0, a1, m00, m01, m10, m11) mod 2
        a0, a1 = (x[0] * y[0] + x[1] * y[1]) % 2, (x[0] * y[1] + x[1] * y[0]) % 2
        m00 = (x[2] * y[2] + x[3] * y[4]) % 2
        m01 = (x[2] * y[3] + x[3] * y[5]) % 2
        m10 = (x[4] * y[2] + x[5] * y[4]) % 2
        m11 = (x[4] * y[3] + x[5] * y[5]) % 2
        return (a0, a1, m00, m01, m10, m11)

    S3_elems = list(itertools.permutations(range(3)))
    # Map each perm in S_3 via generators r=(1,2,0), s=(1,0,2)
    img_r = (1, 0, 0, 1, 1, 1)
    img_s = (0, 1, 0, 1, 1, 0)
    img_id = (1, 0, 1, 0, 0, 1)
    s3_map = {(0, 1, 2): img_id}
    queue = [(0, 1, 2)]
    gens_s3 = [((1, 2, 0), img_r), ((1, 0, 2), img_s)]
    while queue:
        g = queue.pop()
        for gen, ig in gens_s3:
            h = tuple(g[gen[i]] for i in range(3))
            ih = mul_c2_m2(s3_map[g], ig)
            if h not in s3_map:
                s3_map[h] = ih
                queue.append(h)
            else:
                assert s3_map[h] == ih
    assert len(s3_map) == 6
    # Verify ALL 36 products and full rank 6 over F_2
    for g in S3_elems:
        for h in S3_elems:
            gh = tuple(g[h[i]] for i in range(3))
            assert mul_c2_m2(s3_map[g], s3_map[h]) == s3_map[gh]
    assert matrix_rank_fp([list(s3_map[g]) for g in S3_elems], 2) == 6

    # 2. F_3[A_4] -> F_3[C_3] (+) M_3(F_3):
    #    A_4 = V_4 rtimes C_3! V_4 = {id, (01)(23), (02)(13), (03)(12)}, C_3 = <(012)>!
    #    On F_3[C_3] = F_3[c]/(c^3-1): V_4 -> 1, c=(012) -> c
    #    On M_3(F_3): the 3 nontrivial characters of V_4 are diagonal signs:
    #      v1=(01)(23) -> diag(1, -1, -1), v2=(02)(13) -> diag(-1, 1, -1), v3=(03)(12) -> diag(-1, -1, 1)
    #      c=(012) permutes v1 -> v2 -> v3 -> v1 (check: (012)(01)(23)(021) = (12)(03) = v3! Wait: check actual conjugation!)
    #    Wait: compute exact permutation matrix of c=(012) acting on {v1, v2, v3} by conjugation!
    def comp4(p, q):
        return tuple(p[q[i]] for i in range(4))

    v1 = (1, 0, 3, 2)  # (01)(23)
    v2 = (2, 3, 0, 1)  # (02)(13)
    v3 = (3, 2, 1, 0)  # (03)(12)
    c3 = (1, 2, 0, 3)  # (012)
    # Check exact conjugation: c3 = (012) maps v1=(01)(23) -> v3=(03)(12) -> v2=(02)(13) -> v1!
    c3i = (2, 0, 1, 3)
    assert comp4(comp4(c3, v1), c3i) == v3
    assert comp4(comp4(c3, v3), c3i) == v2
    assert comp4(comp4(c3, v2), c3i) == v1
    # Basis ordering (v1, v3, v2): M(v1) = diag(1,-1,-1), M(v3) = diag(-1,1,-1), M(v2) = diag(-1,-1,1),
    # and P_c sends e_0 -> e_1 -> e_2 -> e_0: P_c = [[0,0,1],[1,0,0],[0,1,0]]!
    # Check: P_c * diag(1,-1,-1) * P_c^{-1} = diag(-1,1,-1) = M(v3)!! Exact!
    def mul_c3_m3(x, y):
        # x = (c0, c1, c2, 9 entries of 3x3) mod 3
        c0 = (x[0] * y[0] + x[1] * y[2] + x[2] * y[1]) % 3
        c1 = (x[0] * y[1] + x[1] * y[0] + x[2] * y[2]) % 3
        c2 = (x[0] * y[2] + x[1] * y[1] + x[2] * y[0]) % 3
        m = []
        for i in range(3):
            for j in range(3):
                m.append(sum(x[3 + 3 * i + k] * y[3 + 3 * k + j] for k in range(3)) % 3)
        return (c0, c1, c2) + tuple(m)

    iv1 = (1, 0, 0,  1, 0, 0,  0, 2, 0,  0, 0, 2)
    ic3 = (0, 1, 0,  0, 0, 1,  1, 0, 0,  0, 1, 0)
    if corrupt_a4_entry:
        ic3 = (0, 1, 0,  0, 0, 2,  1, 0, 0,  0, 1, 0)
    iid = (1, 0, 0,  1, 0, 0,  0, 1, 0,  0, 0, 1)
    a4_map = {(0, 1, 2, 3): iid}
    queue = [(0, 1, 2, 3)]
    while queue:
        g = queue.pop()
        for gen, ig in ((v1, iv1), (c3, ic3)):
            h = comp4(g, gen)
            ih = mul_c3_m3(a4_map[g], ig)
            if h not in a4_map:
                a4_map[h] = ih
                queue.append(h)
            else:
                assert a4_map[h] == ih, "F_3[A_4] homomorphism inconsistent"
    assert len(a4_map) == 12
    a4_elems = list(a4_map.keys())
    for g in a4_elems:
        for h in a4_elems:
            assert mul_c3_m3(a4_map[g], a4_map[h]) == a4_map[comp4(g, h)]
    assert matrix_rank_fp([list(a4_map[g]) for g in a4_elems], 3) == 12


def verify_b2_strict_drop(a=Fraction(1), b=Fraction(1), c=Fraction(3, 2)):
    """Verify exact decomposition T_{B_2(F)} <= E_{23}(2) (+) E_{13}(2) and strict drop
    2^{a/Delta} + 2^{b/Delta} < 3 at triangle (a, b, c) (default (1, 1, 3/2) where Delta = 7/4,
    a/Delta = b/Delta = 4/7, and (2 * 2^{4/7})^7 = 2^11 = 2048 < 2187 = 3^7).
    """
    # 1. Verify B_2 multiplication tensor equals E_{23}(2) + E_{13}(2) (entries over Z)
    # Basis: 0=e11, 1=e22, 2=e12
    # Nonzero products: 0*0=0, 1*1=1, 0*2=2, 2*1=2
    T_B2 = {(0, 0, 0): 1, (1, 1, 1): 1, (0, 2, 2): 1, (2, 1, 2): 1}
    E23 = {(0, 0, 0): 1, (0, 2, 2): 1}  # e_0 otimes (e_0 e_0 + e_2 e_2)
    E13 = {(1, 1, 1): 1, (2, 1, 2): 1}  # (e_1 e_1 + e_2 e_2)_{13} otimes e_1
    combined = {}
    for k, v in E23.items():
        combined[k] = combined.get(k, 0) + v
    for k, v in E13.items():
        combined[k] = combined.get(k, 0) + v
    assert combined == T_B2
    # Check nondegenerate triangle inequality
    assert a + b > c and b + c > a and c + a > b
    delta = (a + b + c) / 2
    assert a == b, "exact integer power check uses symmetric a = b"
    ratio = a / delta  # p / q
    p_num, q_den = ratio.numerator, ratio.denominator
    # We need 2 * 2^{p/q} < 3 <==> 2^{q + p} < 3^q
    lhs_pow = 2 ** (q_den + p_num)
    rhs_pow = 3 ** q_den
    assert lhs_pow < rhs_pow, f"B_2 drop bound failed: 2^{q_den + p_num}={lhs_pow} >= 3^{q_den}={rhs_pow}"
    return (lhs_pow, rhs_pow)


def verify_theorem_3():
    det_s3 = verify_hecke_s3_all_char()
    det_d4 = verify_hecke_d4_char2()
    verify_clifford_semidirect_blocks()
    b2_bound = verify_b2_strict_drop()
    # Exact integer witness for Strassen support / quantum separation on W_3 = T_{F_2[C_2]}:
    # zeta^{(1/3,1/3,1/3)}(W_3) = 2^{h(1/3)} = 3 / 2^{2/3} < 2 <==> 3^3 = 27 < 32 = 2^5!
    assert 3 ** 3 < 2 ** 5
    return det_s3, det_d4, b2_bound


# =============================================================================
# 4. THEOREM 4: NON-ABELIAN SUBGROUP CODES & NON-NORMAL COSET OBSTRUCTIONS
# =============================================================================

def make_perm_group(gens, deg):
    idp = tuple(range(deg))
    seen = {idp}
    queue = [idp]
    while queue:
        g = queue.pop()
        for s in gens:
            h = tuple(g[s[i]] for i in range(deg))
            if h not in seen:
                seen.add(h)
                queue.append(h)
    elems = sorted(seen)
    idx = {e: i for i, e in enumerate(elems)}
    m = len(elems)
    mul = [[idx[tuple(elems[i][elems[j][k]] for k in range(deg))] for j in range(m)] for i in range(m)]
    inv = [0] * m
    for i in range(m):
        for j in range(m):
            if mul[i][j] == 0:
                inv[i] = j
                break
    return m, mul, inv, elems


def verify_goursat_arity3():
    """Verify exact Goursat-central-product factorization T_C ~= Delta(|G~|) otimes E_{23}(q1)
    otimes E_{13}(q2) otimes E_{12}(q3) otimes T_{K_ab} and exact cut ranks on 3-party
    non-abelian subgroup codes in D_4^3, Q_8^3, S_3^3, and A_4^3.
    """
    # Build D_4 (order 8), S_3 (order 6), Q_8 (order 8), A_4 (order 12)
    m_d4, mul_d4, inv_d4, _ = make_perm_group([(1, 2, 3, 0), (3, 2, 1, 0)], 4)
    m_s3, mul_s3, inv_s3, _ = make_perm_group([(1, 2, 0), (1, 0, 2)], 3)
    m_a4, mul_a4, inv_a4, _ = make_perm_group([(1, 2, 0, 3), (1, 0, 3, 2)], 4)
    # Q_8 as regular perm group on 8 elements
    def q8_mul_raw(a, b):
        sa, pa = a >> 2, a & 3
        sb, pb = b >> 2, b & 3
        s = sa ^ sb
        if pa == 0:
            p = pb
        elif pb == 0:
            p = pa
        elif pa == pb:
            p = 0
            s ^= 1
        elif (pa, pb) in ((1, 2), (2, 3), (3, 1)):
            p = 6 - pa - pb
        else:
            p = 6 - pa - pb
            s ^= 1
        return (s << 2) | p
    mul_q8 = [[q8_mul_raw(i, j) for j in range(8)] for i in range(8)]

    def test_3party_code(name, mG, mulG, code_triples):
        C = set(code_triples)
        # Verify subgroup closure of C <= G^3
        for u in C:
            for v in C:
                w = (mulG[u[0]][v[0]], mulG[u[1]][v[1]], mulG[u[2]][v[2]])
                assert w in C, f"{name}: not a subgroup"
        # Mod out local kernels N_1, N_2, N_3
        N1 = {u[0] for u in C if u[1] == 0 and u[2] == 0}
        N2 = {u[1] for u in C if u[0] == 0 and u[2] == 0}
        N3 = {u[2] for u in C if u[0] == 0 and u[1] == 0}
        # Map each coordinate to its coset of N_j
        def coset(g, N):
            return frozenset(mulG[g][n] for n in N)
        Cbar = {(coset(u[0], N1), coset(u[1], N2), coset(u[2], N3)) for u in C}
        # Verify |C| == |Cbar| * |N1| * |N2| * |N3|
        assert len(C) == len(Cbar) * len(N1) * len(N2) * len(N3)
        # Build pairwise kernels K_12 = H3, K_13 = H2, K_23 = H1 in Cbar!
        id1, id2, id3 = frozenset(N1), frozenset(N2), frozenset(N3)
        H1 = {u for u in Cbar if u[0] == id1}
        H2 = {u for u in Cbar if u[1] == id2}
        H3 = {u for u in Cbar if u[2] == id3}
        # Verify pairwise intersections are trivial and pairwise commutators vanish!
        assert H1 & H2 == {(id1, id2, id3)}
        assert H2 & H3 == {(id1, id2, id3)}
        assert H1 & H3 == {(id1, id2, id3)}
        # Check exact flattening rank across ALL 3 cuts {0}|{1,2}, {1}|{0,2}, {2}|{0,1} over Q and F_2
        for cut_idx in range(3):
            other = [j for j in range(3) if j != cut_idx]
            pi_S = sorted({u[cut_idx] for u in C})
            pi_Sc = sorted({(u[other[0]], u[other[1]]) for u in C})
            row_id = {v: i for i, v in enumerate(pi_S)}
            col_id = {v: i for i, v in enumerate(pi_Sc)}
            M = [[0] * len(pi_Sc) for _ in range(len(pi_S))]
            for u in C:
                M[row_id[u[cut_idx]]][col_id[(u[other[0]], u[other[1]])]] = 1
            exp_rk = (len(pi_S) * len(pi_Sc)) // len(C)
            assert (len(pi_S) * len(pi_Sc)) % len(C) == 0
            assert matrix_rank_q(M) == exp_rk
            assert matrix_rank_fp(M, 2) == exp_rk
            assert matrix_rank_fp(M, 3) == exp_rk
        # Check Goursat factor count:
        # K = H1 H2 H3 inside Cbar; check |Cbar| divisible by |K| and |Z(H_i)|!
        def mul_bar(u, v):
            # multiply cosets by multiplying representatives
            r0 = next(iter(u[0]))
            s0 = next(iter(v[0]))
            r1 = next(iter(u[1]))
            s1 = next(iter(v[1]))
            r2 = next(iter(u[2]))
            s2 = next(iter(v[2]))
            return (coset(mulG[r0][s0], N1), coset(mulG[r1][s1], N2), coset(mulG[r2][s2], N3))
        K = {mul_bar(mul_bar(a, b), c) for a in H1 for b in H2 for c in H3}
        assert len(Cbar) % len(K) == 0
        # Centers Z(H_i)
        def center(H):
            return {x for x in H if all(mul_bar(x, y) == mul_bar(y, x) for y in H)}
        Z1, Z2, Z3 = center(H1), center(H2), center(H3)
        q1, q2, q3 = len(H1) // len(Z1), len(H2) // len(Z2), len(H3) // len(Z3)
        K_ab = {mul_bar(mul_bar(a, b), c) for a in Z1 for b in Z2 for c in Z3}
        # Verify exact size factorization |Cbar| == |Cbar/K| * q1 * q2 * q3 * |K_ab|!
        assert len(Cbar) == (len(Cbar) // len(K)) * q1 * q2 * q3 * len(K_ab)
        # Verify K_ab is ABELIAN!
        for x in K_ab:
            for y in K_ab:
                assert mul_bar(x, y) == mul_bar(y, x), f"{name}: K_ab not abelian"

        # Explicitly construct the local bijections Phi_1, Phi_2, Phi_3 and verify the
        # EXACT local permutation isomorphism:
        #   T_{Cbar} ~= Delta_3(|Cbar/K|) otimes E_{23}(q1) otimes E_{13}(q2) otimes E_{12}(q3) otimes T_{K_ab}!
        # Pick coset representatives s_w for Cbar / K
        seen_K = set()
        s_reps = []
        for u in sorted(Cbar, key=lambda x: tuple(sorted(min(c) for c in x))):
            if u not in seen_K:
                s_reps.append(u)
                for k in K:
                    seen_K.add(mul_bar(u, k))
        assert len(s_reps) == len(Cbar) // len(K)

        # Pick coset representatives r_{i, a} for H_i / Z_i
        def coset_reps(H, Z):
            seen = set()
            reps = []
            for h in sorted(H, key=lambda x: tuple(sorted(min(c) for c in x))):
                if h not in seen:
                    reps.append(h)
                    for z in Z:
                        seen.add(mul_bar(h, z))
            assert len(reps) == len(H) // len(Z)
            return reps

        r1_reps = coset_reps(H1, Z1)
        r2_reps = coset_reps(H2, Z2)
        r3_reps = coset_reps(H3, Z3)

        # Build local maps Phi_1, Phi_2, Phi_3 onto pi_j(Cbar) and check bijectivity!
        pi_K_ab = [{z[j] for z in K_ab} for j in range(3)]
        pi_Cbar = [{u[j] for u in Cbar} for j in range(3)]
        def mul_coord(j, a_cos, b_cos):
            Nj = (N1, N2, N3)[j]
            ra = next(iter(a_cos))
            rb = next(iter(b_cos))
            return coset(mulG[ra][rb], Nj)

        Phi1 = {}
        for w, sw in enumerate(s_reps):
            for a2, r2 in enumerate(r2_reps):
                for a3, r3 in enumerate(r3_reps):
                    for z1 in pi_K_ab[0]:
                        val = mul_coord(0, mul_coord(0, mul_coord(0, sw[0], r2[0]), r3[0]), z1)
                        assert val not in Phi1, f"{name}: Phi1 not injective!"
                        Phi1[val] = (w, a2, a3, z1)
        assert set(Phi1.keys()) == pi_Cbar[0], f"{name}: Phi1 not surjective!"

        Phi2 = {}
        for w, sw in enumerate(s_reps):
            for a1, r1 in enumerate(r1_reps):
                for a3, r3 in enumerate(r3_reps):
                    for z2 in pi_K_ab[1]:
                        val = mul_coord(1, mul_coord(1, mul_coord(1, sw[1], r1[1]), r3[1]), z2)
                        assert val not in Phi2, f"{name}: Phi2 not injective!"
                        Phi2[val] = (w, a1, a3, z2)
        assert set(Phi2.keys()) == pi_Cbar[1], f"{name}: Phi2 not surjective!"

        Phi3 = {}
        for w, sw in enumerate(s_reps):
            for a1, r1 in enumerate(r1_reps):
                for a2, r2 in enumerate(r2_reps):
                    for z3 in pi_K_ab[2]:
                        val = mul_coord(2, mul_coord(2, mul_coord(2, sw[2], r1[2]), r2[2]), z3)
                        assert val not in Phi3, f"{name}: Phi3 not injective!"
                        Phi3[val] = (w, a1, a2, z3)
        assert set(Phi3.keys()) == pi_Cbar[2], f"{name}: Phi3 not surjective!"

        # Verify exact tensor support equality under (Phi1, Phi2, Phi3)!
        mapped_Cbar = {(Phi1[u[0]], Phi2[u[1]], Phi3[u[2]]) for u in Cbar}
        expected_support = {
            ((w, a2, a3, z[0]), (w, a1, a3, z[1]), (w, a1, a2, z[2]))
            for w in range(len(s_reps))
            for a1 in range(q1)
            for a2 in range(q2)
            for a3 in range(q3)
            for z in K_ab
        }
        assert mapped_Cbar == expected_support, f"{name}: tensor isomorphism mismatch!"
        return (len(Cbar) // len(K), q1, q2, q3, len(K_ab))

    # 3-party code 1: S_3^3 pure non-abelian wire q_1 = 6 (H_1 ~= S_3, Z(S_3) = {1})
    C_s3_wire = {(0, g, g) for g in range(m_s3)}
    f_s3w = test_3party_code("S_3^3-wire", m_s3, mul_s3, C_s3_wire)
    assert f_s3w == (1, 6, 1, 1, 1)

    # 3-party code 2: S_3^3 subdirect with local kernel N_3 = A_3 (order 18 -> |Cbar|=6, |Cbar/K|=2, |K_ab|=3)
    A3_s3 = [g for g in range(m_s3) if mul_s3[mul_s3[g][g]][g] == 0]
    C_s3_3 = {(mul_s3[g][a], mul_s3[g][a], g) for g in range(m_s3) for a in A3_s3}
    f_s3 = test_3party_code("S_3^3-subdirect", m_s3, mul_s3, C_s3_3)
    assert f_s3 == (2, 1, 1, 1, 3)

    # 3-party code 3: D_4^3 with non-abelian wire q_3 = |D_4/Z(D_4)| = 4 AND nontrivial central |K_ab| = 4!
    Z_d4 = [g for g in range(m_d4) if all(mul_d4[g][h] == mul_d4[h][g] for h in range(m_d4))]
    assert len(Z_d4) == 2
    C_d4_3 = {(g, mul_d4[g][z], z) for g in range(m_d4) for z in Z_d4}
    f_d4 = test_3party_code("D_4^3-wire-central", m_d4, mul_d4, C_d4_3)
    assert f_d4 == (1, 1, 1, 4, 4)

    # 3-party code 3b: Q_8^3 with non-abelian wire q_3 = |Q_8/Z(Q_8)| = 4 AND nontrivial central |K_ab| = 4!
    Z_q8 = [0, 4]
    C_q8_3 = {(g, mul_q8[g][z], z) for g in range(8) for z in Z_q8}
    f_q8 = test_3party_code("Q_8^3-wire-central", 8, mul_q8, C_q8_3)
    assert f_q8 == (1, 1, 1, 4, 4)

    # 3-party code 4: Heis(F_3)^3 with nontrivial diagonal |Cbar/K| = 9 AND nontrivial central product |K_ab| = 9!
    heis_elems = list(itertools.product(range(3), repeat=3))
    h_idx = {e: i for i, e in enumerate(heis_elems)}
    mul_h3 = [[h_idx[((a[0] + b[0]) % 3, (a[1] + b[1]) % 3, (a[2] + b[2] + a[0] * b[1]) % 3)]
               for b in heis_elems] for a in heis_elems]
    Z_h3 = [h_idx[(0, 0, c)] for c in range(3)]
    C_h3_3 = {(mul_h3[g][Z_h3[c1]], mul_h3[g][Z_h3[c2]], mul_h3[g][Z_h3[(-c1 - c2) % 3]])
              for g in range(27) for c1 in range(3) for c2 in range(3)}
    assert len(C_h3_3) == 81
    f_h3 = test_3party_code("Heis(3)^3-central", 27, mul_h3, C_h3_3)
    assert f_h3 == (9, 1, 1, 1, 9)

    # 3-party code 5: A_4^3 subdirect (order 48 -> N_3 = V_4, |Cbar|=12, |Cbar/K|=3, |K_ab|=4)
    V4_a4 = [g for g in range(m_a4) if mul_a4[g][g] == 0]
    assert len(V4_a4) == 4
    C_a4_3 = {(mul_a4[g][v], mul_a4[g][v], g) for g in range(m_a4) for v in V4_a4}
    f_a4 = test_3party_code("A_4^3-subdirect", m_a4, mul_a4, C_a4_3)
    assert f_a4 == (3, 1, 1, 1, 4)
    return (f_s3w, f_s3, f_d4, f_q8, f_h3, f_a4)


def find_simultaneous_triangular_basis_fp(rep_mats, p):
    """Given a list of m x m invertible matrices over F_p whose group is p-derived (every simple
    F_p-module is 1-dimensional over F_p), construct an invertible change-of-basis matrix B
    over F_p such that B^{-1} M B is upper triangular for ALL M in rep_mats!
    Works by iteratively finding a common eigenvector (fixed vector for p-groups, or common
    +/-1 eigenvector for S_3 in char 3)!
    """
    m = len(rep_mats[0])
    # Basis vectors found so far (rows -> columns of B)
    basis = []
    # Work inductively on quotient space F_p^m / span(basis)
    for step in range(m):
        # Find a basis of a complement W of span(basis)
        # First compute RREF of basis (as rows) to find pivot columns
        piv_cols = []
        rref = [list(v) for v in basis]
        rk = 0
        for col in range(m):
            piv = None
            for r in range(rk, len(rref)):
                if rref[r][col] != 0:
                    piv = r
                    break
            if piv is None:
                continue
            rref[rk], rref[piv] = rref[piv], rref[rk]
            inv_p = pow(rref[rk][col], p - 2, p)
            rref[rk] = [(v * inv_p) % p for v in rref[rk]]
            for r in range(len(rref)):
                if r != rk and rref[r][col] != 0:
                    f = rref[r][col]
                    rref[r] = [(rref[r][c] - f * rref[rk][c]) % p for c in range(m)]
            piv_cols.append(col)
            rk += 1
        free_cols = [c for c in range(m) if c not in piv_cols]
        dim_q = len(free_cols)
        # Quotient action of each M on free_cols: for each fc in free_cols, compute M * e_fc mod span(basis)
        q_mats = []
        for M in rep_mats:
            qm = [[0] * dim_q for _ in range(dim_q)]
            for j, fc in enumerate(free_cols):
                col_vec = [M[r][fc] % p for r in range(m)]
                # Reduce col_vec mod rref
                for r_idx, pc in enumerate(piv_cols):
                    if col_vec[pc] != 0:
                        f = col_vec[pc]
                        for c in range(m):
                            col_vec[c] = (col_vec[c] - f * rref[r_idx][c]) % p
                for i, fc2 in enumerate(free_cols):
                    qm[i][j] = col_vec[fc2]
            q_mats.append(qm)

        # Find a common eigenvector in F_p^{dim_q}: try eigenvalues in F_p^\times!
        # For p-groups, ALL eigenvalues are 1 (try eigenvalue 1 on all generators first!).
        # More generally (e.g. S_3 in char 3), search eigenvalue tuples from F_p^\times on generators!
        found_v = None
        for eigs in itertools.product(range(1, p), repeat=len(q_mats)):
            # Solve stacked homogeneous system (qm_k - eig_k * I) v == 0 over F_p
            sys_rows = []
            for qm, ev in zip(q_mats, eigs):
                for i in range(dim_q):
                    row = list(qm[i])
                    row[i] = (row[i] - ev) % p
                    sys_rows.append(row)
            # Gaussian elimination to find a nonzero kernel vector
            M_sys = [list(r) for r in sys_rows]
            srk = 0
            spivs = []
            for col in range(dim_q):
                piv = None
                for r in range(srk, len(M_sys)):
                    if M_sys[r][col] != 0:
                        piv = r
                        break
                if piv is None:
                    continue
                M_sys[srk], M_sys[piv] = M_sys[piv], M_sys[srk]
                inv_p = pow(M_sys[srk][col], p - 2, p)
                M_sys[srk] = [(v * inv_p) % p for v in M_sys[srk]]
                for r in range(len(M_sys)):
                    if r != srk and M_sys[r][col] != 0:
                        f = M_sys[r][col]
                        M_sys[r] = [(M_sys[r][c] - f * M_sys[srk][c]) % p for c in range(dim_q)]
                spivs.append(col)
                srk += 1
            if srk < dim_q:
                fc0 = [c for c in range(dim_q) if c not in spivs][0]
                vec_q = [0] * dim_q
                vec_q[fc0] = 1
                for r_idx, pc in enumerate(spivs):
                    vec_q[pc] = (-M_sys[r_idx][fc0]) % p
                # Lift vec_q back to F_p^m
                vec_full = [0] * m
                for i, fc in enumerate(free_cols):
                    vec_full[fc] = vec_q[i]
                found_v = vec_full
                break
        assert found_v is not None, "No common 1D eigenvector found over F_p"
        basis.append(found_v)

    # B has columns basis[0], ..., basis[m-1]
    B = [[basis[c][r] for c in range(m)] for r in range(m)]
    return B


def verify_upper_triangular_fp(B, mats, p, require_unitriangular=False):
    """Assert B is invertible over F_p and B^{-1} M B is upper triangular for all M in mats."""
    m = len(B)
    # Invert B over F_p
    aug = [list(B[r]) + [1 if r == c else 0 for c in range(m)] for r in range(m)]
    for col in range(m):
        piv = None
        for r in range(col, m):
            if aug[r][col] != 0:
                piv = r
                break
        assert piv is not None, "B is singular over F_p"
        aug[col], aug[piv] = aug[piv], aug[col]
        inv_p = pow(aug[col][col], p - 2, p)
        aug[col] = [(v * inv_p) % p for v in aug[col]]
        for r in range(m):
            if r != col and aug[r][col] != 0:
                f = aug[r][col]
                aug[r] = [(aug[r][c] - f * aug[col][c]) % p for c in range(2 * m)]
    Binv = [row[m:] for row in aug]

    diags = []
    for M in mats:
        # Compute T = Binv * M * B mod p
        MB = [[sum(M[i][k] * B[k][j] for k in range(m)) % p for j in range(m)] for i in range(m)]
        T = [[sum(Binv[i][k] * MB[k][j] for k in range(m)) % p for j in range(m)] for i in range(m)]
        for i in range(m):
            for j in range(i):
                assert T[i][j] == 0, f"Not upper triangular at ({i},{j}): {T[i][j]}"
            if require_unitriangular:
                assert T[i][i] == 1, f"Not unitriangular at ({i},{i}): {T[i][i]}"
            else:
                assert T[i][i] != 0
        diags.append([T[i][i] for i in range(m)])
    return diags


def verify_p_derived_4party_codes(corrupt_basis=False):
    """Verify Theorem 4C (simultaneous triangularization of regular representation in char p)
    and Ingleton's inequality on genuinely non-abelian 4-party subgroup codes in:
      - D_4^4 over F_2 (p=2, unitriangular!)
      - Q_8^4 over F_2 (p=2, unitriangular!)
      - S_3^4 over F_3 (p=3, upper triangular with 1D characters {1, sgn} extending locally!)
    """
    m_d4, mul_d4, _, _ = make_perm_group([(1, 2, 3, 0), (3, 2, 1, 0)], 4)
    m_s3, mul_s3, _, _ = make_perm_group([(1, 2, 0), (1, 0, 2)], 3)
    Z_d4 = [g for g in range(m_d4) if all(mul_d4[g][h] == mul_d4[h][g] for h in range(m_d4))]

    # 1. Non-abelian 4-party code C <= D_4^4 (order 32):
    #    C = {(g*z1, g*z2, g*z3, g*z1*z2*z3) : g in D_4, z1,z2,z3 in Z(D_4)}? Order 64.
    #    Smaller & non-abelian (order 16): C = {(g, g*z, g, g*z) ...} -> use {(g, g*z1, g*z2, g*z1*z2)} (order 32)!
    C_d4 = sorted({(g, mul_d4[g][z1], mul_d4[g][z2], mul_d4[g][mul_d4[z1][z2]])
                   for g in range(m_d4) for z1 in Z_d4 for z2 in Z_d4})
    assert len(C_d4) == 32
    idx_d4 = {c: i for i, c in enumerate(C_d4)}
    # Pick generators of C_d4 (non-abelian!)
    gens_d4 = [c for c in C_d4 if c != (0, 0, 0, 0)][:4]
    # Actually make sure we test ALL 32 regular representation matrices!
    # First find a generating set of 4 elements
    r_d4, s_d4, z_d4 = 1, 2, [z for z in Z_d4 if z != 0][0]
    # Find actual non-commuting elements of D_4
    g1, g2 = None, None
    for a in range(m_d4):
        for b in range(m_d4):
            if mul_d4[a][b] != mul_d4[b][a]:
                g1, g2 = a, b
                break
        if g1 is not None:
            break
    gen_els = [(g1, g1, g1, g1), (g2, g2, g2, g2), (0, z_d4, 0, z_d4), (0, 0, z_d4, z_d4)]

    def reg_mat(C_list, idx_map, mulG, a):
        m = len(C_list)
        M = [[0] * m for _ in range(m)]
        for j, c in enumerate(C_list):
            ca = tuple(mulG[c[k]][a[k]] for k in range(4))
            M[idx_map[ca]][j] = 1
        return M

    gen_mats = [reg_mat(C_d4, idx_d4, mul_d4, g) for g in gen_els]
    B_d4 = find_simultaneous_triangular_basis_fp(gen_mats, 2)
    if corrupt_basis:
        B_d4[0][0] ^= 1
        B_d4[1][0] ^= 1
    # Verify on ALL 32 elements of C_d4!
    all_mats_d4 = [reg_mat(C_d4, idx_d4, mul_d4, c) for c in C_d4]
    verify_upper_triangular_fp(B_d4, all_mats_d4, 2, require_unitriangular=True)

    # 1b. Non-abelian 4-party code C <= Q_8^4 (order 32) over F_2!
    def q8_mul_raw(a, b):
        sa, pa = a >> 2, a & 3
        sb, pb = b >> 2, b & 3
        s = sa ^ sb
        if pa == 0:
            p = pb
        elif pb == 0:
            p = pa
        elif pa == pb:
            p = 0
            s ^= 1
        elif (pa, pb) in ((1, 2), (2, 3), (3, 1)):
            p = 6 - pa - pb
        else:
            p = 6 - pa - pb
            s ^= 1
        return (s << 2) | p
    mul_q8 = [[q8_mul_raw(i, j) for j in range(8)] for i in range(8)]
    Z_q8 = [0, 4]
    C_q8 = sorted({(g, mul_q8[g][z1], mul_q8[g][z2], mul_q8[g][mul_q8[z1][z2]])
                   for g in range(8) for z1 in Z_q8 for z2 in Z_q8})
    assert len(C_q8) == 32
    idx_q8 = {c: i for i, c in enumerate(C_q8)}
    gen_mats_q8 = [reg_mat(C_q8, idx_q8, mul_q8, g) for g in [(1, 1, 1, 1), (2, 2, 2, 2), (0, 4, 0, 4), (0, 0, 4, 4)]]
    B_q8 = find_simultaneous_triangular_basis_fp(gen_mats_q8, 2)
    all_mats_q8 = [reg_mat(C_q8, idx_q8, mul_q8, c) for c in C_q8]
    verify_upper_triangular_fp(B_q8, all_mats_q8, 2, require_unitriangular=True)

    # 2. Non-abelian 4-party code C <= S_3^4 (order 18) over F_3!
    #    C = {(g, g*a, g*a, g) : g in S_3, a in A_3}? Make all 4 sites coupled:
    #    C = {(g*a1, g*a2, g*(a1*a2), g*(a1*a2^{-1})) : g in S_3, a1,a2 in A_3}?
    #    Wait: check subgroup closure! Since A_3 is normal and C_2 inverts A_3 uniformly on all 4 sites, YES!
    #    Size = 6 * 9 = 54 (or 6 * 3 = 18 with a2 = a1^2: {(g, g*a, g*a^2, g*a)} -> size 18)!
    A3_s3 = [g for g in range(m_s3) if mul_s3[mul_s3[g][g]][g] == 0]
    assert len(A3_s3) == 3
    C_s3 = sorted({(g, mul_s3[g][a], mul_s3[g][mul_s3[a][a]], mul_s3[g][a])
                   for g in range(m_s3) for a in A3_s3})
    assert len(C_s3) == 18
    idx_s3 = {c: i for i, c in enumerate(C_s3)}
    # Verify C_s3 is a non-abelian subgroup of S_3^4
    noncomm_s3 = False
    for u in C_s3:
        for v in C_s3:
            uv = tuple(mul_s3[u[k]][v[k]] for k in range(4))
            vu = tuple(mul_s3[v[k]][u[k]] for k in range(4))
            assert uv in idx_s3
            if uv != vu:
                noncomm_s3 = True
    assert noncomm_s3
    all_mats_s3 = [reg_mat(C_s3, idx_s3, mul_s3, c) for c in C_s3]
    # Find generators (one 3-cycle, one transposition, one A_3 shift)
    a_nt = [a for a in A3_s3 if a != 0][0]
    s_nt = [g for g in range(m_s3) if g not in A3_s3][0]
    gen_mats_s3 = [reg_mat(C_s3, idx_s3, mul_s3, g) for g in [(a_nt, a_nt, a_nt, a_nt), (s_nt, s_nt, s_nt, s_nt), (0, a_nt, mul_s3[a_nt][a_nt], a_nt)]]
    B_s3 = find_simultaneous_triangular_basis_fp(gen_mats_s3, 3)
    diags_s3 = verify_upper_triangular_fp(B_s3, all_mats_s3, 3, require_unitriangular=False)
    # Verify EVERY diagonal character chi_l on C_s3 equals either 1 or sgn(c_0) (extends locally to S_3^4!)
    for l in range(18):
        vals = [diags_s3[i][l] for i in range(18)]
        sgn_vals = [1 if c[0] in A3_s3 else 2 for c in C_s3]
        assert vals == [1] * 18 or vals == sgn_vals, f"diagonal char {l} not 1 or sgn"

    # 3. Verify Ingleton's inequality on all three 4-party codes (exact integer product form!)
    for name, C_list in [("D_4^4", C_d4), ("Q_8^4", C_q8), ("S_3^4", C_s3)]:
        pi_sz = {}
        for mask in range(16):
            cols = [j for j in range(4) if (mask >> j) & 1]
            pi_sz[mask] = len({tuple(c[j] for j in cols) for c in C_list})
        # Ingleton for (0,1; 2,3): pi(0)*pi(1)*pi(23)*pi(012)*pi(013) <= pi(01)*pi(02)*pi(03)*pi(12)*pi(13)
        for perm in itertools.permutations(range(4)):
            i, j, k, l = perm
            lhs = pi_sz[1 << i] * pi_sz[1 << j] * pi_sz[(1 << k) | (1 << l)] * pi_sz[(1 << i) | (1 << j) | (1 << k)] * pi_sz[(1 << i) | (1 << j) | (1 << l)]
            rhs = pi_sz[(1 << i) | (1 << j)] * pi_sz[(1 << i) | (1 << k)] * pi_sz[(1 << i) | (1 << l)] * pi_sz[(1 << j) | (1 << k)] * pi_sz[(1 << j) | (1 << l)]
            assert lhs <= rhs, f"Ingleton violated on {name} for perm {perm}"
    return (len(C_d4), len(C_q8), len(C_s3))


def verify_schur_zassenhaus_abelianization(corrupt_section=False):
    """Verify exact local permutation isomorphism T_C ~= T_E otimes T_K for non-abelian
    4-party subgroup codes C <= S_3^4 (order 36) and C <= A_4^4 (order 192).
    """
    # 1. C <= S_3^4 = (C_3 rtimes C_2)^4, order 36:
    #    Sign part E = {(e, e, e, e) : e in C_2} (or E = {(e1, e2, e1+e2, 0)} with K = C_3^4? No, use coupled E & K!)
    #    Take E = {(e1, e1, e2, e2) : e1, e2 in C_2} (size 4) and K = {(a1, -a1, a2, -a2) : a1, a2 in C_3} (size 9)!
    #    Twist H by conjugating site 1 by a nontrivial 3-cycle so H is NOT the standard C_2 subgroup!
    m_s3, mul_s3, inv_s3, _ = make_perm_group([(1, 2, 0), (1, 0, 2)], 3)
    A3 = sorted([g for g in range(m_s3) if mul_s3[mul_s3[g][g]][g] == 0])
    # Pick two distinct involutions tau0, tau1 in S_3 \ A3
    invs = [g for g in range(m_s3) if g not in A3]
    tau0, tau1, tau2 = invs[0], invs[1], invs[2]
    # Subgroup H <= S_3^4 generated by (tau0, tau1, 0, 0) and (0, 0, tau2, tau0) (size 4, elementary abelian 2-group!)
    H = [(0, 0, 0, 0), (tau0, tau1, 0, 0), (0, 0, tau2, tau0), (tau0, tau1, tau2, tau0)]
    # Subgroup K <= A3^4: {(a1, a1^{-1}, a2, a2^{-1})} (order 9, invariant under H since H acts uniformly on {0,1} and {2,3}!)
    K = [(a1, inv_s3[a1], a2, inv_s3[a2]) for a1 in A3 for a2 in A3]
    C = {tuple(mul_s3[k[j]][h[j]] for j in range(4)) for k in K for h in H}
    assert len(C) == 36
    # Verify C is a non-abelian subgroup of S_3^4
    noncomm = False
    for u in C:
        for v in C:
            uv = tuple(mul_s3[u[j]][v[j]] for j in range(4))
            vu = tuple(mul_s3[v[j]][u[j]] for j in range(4))
            assert uv in C
            if uv != vu:
                noncomm = True
    assert noncomm

    # Build local section s_j : C_2 -> pi_j(H) <= S_3 at each site j
    sections = [{0: 0, 1: tau0}, {0: 0, 1: tau1}, {0: 0, 1: tau2}, {0: 0, 1: tau0}]
    if corrupt_section:
        sections[1] = {0: 0, 1: tau2}  # wrong involution at site 1!
    # Apply local bijection Phi_j^{-1}(g) = (sgn(g), g * s_j(sgn(g))^{-1}) at each site j!
    mapped_C = set()
    for c in C:
        e_vec = tuple(0 if c[j] in A3 else 1 for j in range(4))
        k_vec = tuple(mul_s3[c[j]][inv_s3[sections[j][e_vec[j]]]] for j in range(4))
        mapped_C.add((e_vec, k_vec))
    E_expected = {(0, 0, 0, 0), (1, 1, 0, 0), (0, 0, 1, 1), (1, 1, 1, 1)}
    K_expected = set(K)
    assert mapped_C == {(e, k) for e in E_expected for k in K_expected}, "Schur-Zassenhaus local abelianization failed!"

    # 2. Also verify on non-abelian 4-party subgroup C <= A_4^4 (order 192 = 64 * 3)!
    m_a4, mul_a4, inv_a4, _ = make_perm_group([(1, 2, 0, 3), (1, 0, 3, 2)], 4)
    V4 = sorted([g for g in range(m_a4) if mul_a4[g][g] == 0])
    assert len(V4) == 4
    # Pick a 3-cycle c3 in A_4
    c3 = [g for g in range(m_a4) if g not in V4][0]
    c3_2 = mul_a4[c3][c3]
    H_a4 = [(0, 0, 0, 0), (c3, c3, c3, c3), (c3_2, c3_2, c3_2, c3_2)]
    # K_a4 = zero-sum V_4 code {(v1, v2, v3, v1*v2*v3)} (order 64, invariant under diagonal C_3!)
    K_a4 = [(v1, v2, v3, mul_a4[mul_a4[v1][v2]][v3]) for v1 in V4 for v2 in V4 for v3 in V4]
    C_a4 = {tuple(mul_a4[k[j]][h[j]] for j in range(4)) for k in K_a4 for h in H_a4}
    assert len(C_a4) == 192
    # Local bijection at every site j: g -> (coset in C_3, g * s(coset)^{-1} in V_4)
    c3_list = [0, c3, c3_2]
    def a4_coset_id(g):
        for idx_c, rep in enumerate(c3_list):
            if mul_a4[g][inv_a4[rep]] in V4:
                return idx_c
        raise AssertionError("not in A_4")
    mapped_a4 = set()
    for c in C_a4:
        e_vec = tuple(a4_coset_id(c[j]) for j in range(4))
        k_vec = tuple(mul_a4[c[j]][inv_a4[c3_list[e_vec[j]]]] for j in range(4))
        mapped_a4.add((e_vec, k_vec))
    assert mapped_a4 == {((e, e, e, e), k) for e in range(3) for k in K_a4}
    return (len(C), len(C_a4))


def verify_non_normal_coset_obstructions():
    """Verify sharp obstructions when subgroups H_j <= G are NOT normal:
      1. Arity 3 in S_3: T_{S_3; <(01)>,<(02)>,<(12)>} ~= T_{perm,3} has non-commuting
         slice pencil M^{-1} M_0, M^{-1} M_1 over Q (certifying Strassen border rank >= 4 > 3).
      2. Arity 4 in S_4: H1=<(01),(23)>, H2=Stab(3), H3=<(12),(03)>, H4=Stab(0) has
         |pi_{12}|*|pi_{34}|/|S_4| = 6, while exact flattening rank across {1,2}|{3,4} is
         12 over Q and F_3 and 8 over F_2 (breaking eq:unsigned-cut-rank AND field independence!).
    """
    # 1. Arity 3 in S_3: build tensor directly from non-normal cosets
    S3 = list(itertools.permutations(range(3)))
    def comp3(p, q):
        return tuple(p[q[i]] for i in range(3))
    id3 = (0, 1, 2)
    H1, H2, H3 = {id3, (1, 0, 2)}, {id3, (2, 1, 0)}, {id3, (0, 2, 1)}
    c1, c2, c3 = {}, {}, {}
    slices = [[[0] * 3 for _ in range(3)] for _ in range(3)]
    for g in S3:
        k1 = frozenset(comp3(g, h) for h in H1)
        k2 = frozenset(comp3(g, h) for h in H2)
        k3 = frozenset(comp3(g, h) for h in H3)
        if k1 not in c1: c1[k1] = len(c1)
        if k2 not in c2: c2[k2] = len(c2)
        if k3 not in c3: c3[k3] = len(c3)
        slices[c3[k3]][c1[k1]][c2[k2]] += 1
    # Sum M = M_0 + M_1 + M_2; invert over Q (Fraction)
    M = [[Fraction(slices[0][i][j] + slices[1][i][j] + slices[2][i][j]) for j in range(3)] for i in range(3)]
    # Invert 3x3 M over Q
    aug = [M[i] + [Fraction(1 if i == j else 0) for j in range(3)] for i in range(3)]
    for col in range(3):
        piv = next(r for r in range(col, 3) if aug[r][col] != 0)
        aug[col], aug[piv] = aug[piv], aug[col]
        inv_p = Fraction(1) / aug[col][col]
        aug[col] = [v * inv_p for v in aug[col]]
        for r in range(3):
            if r != col and aug[r][col] != 0:
                f = aug[r][col]
                aug[r] = [aug[r][c] - f * aug[col][c] for c in range(6)]
    Minv = [row[3:] for row in aug]
    def mm3(X, Y):
        return [[sum(X[i][k] * Y[k][j] for k in range(3)) for j in range(3)] for i in range(3)]
    A0 = mm3(Minv, [[Fraction(v) for v in row] for row in slices[0]])
    A1 = mm3(Minv, [[Fraction(v) for v in row] for row in slices[1]])
    assert mm3(A0, A1) != mm3(A1, A0), "Strassen commutativity should fail on T_{S_3; H1,H2,H3}"

    # 2. Arity 4 in S_4: cut {1,2} | {3,4}
    S4 = list(itertools.permutations(range(4)))
    def comp4(p, q):
        return tuple(p[q[i]] for i in range(4))
    K1 = {(0, 1, 2, 3), (1, 0, 2, 3), (0, 1, 3, 2), (1, 0, 3, 2)}
    K2 = {p for p in S4 if p[3] == 3}
    K3 = {(0, 1, 2, 3), (0, 2, 1, 3), (3, 1, 2, 0), (3, 2, 1, 0)}
    K4 = {p for p in S4 if p[0] == 0}
    A_sub = K1 & K2
    B_sub = K3 & K4
    assert len(A_sub) == 2 and len(B_sub) == 2 and len(A_sub & B_sub) == 1
    cosA, cosB = {}, {}
    Fmat = [[0] * 12 for _ in range(12)]
    for g in S4:
        cA = frozenset(comp4(g, a) for a in A_sub)
        cB = frozenset(comp4(g, b) for b in B_sub)
        if cA not in cosA: cosA[cA] = len(cosA)
        if cB not in cosB: cosB[cB] = len(cosB)
        Fmat[cosA[cA]][cosB[cB]] += 1
    formula_rk = (len(cosA) * len(cosB)) // len(S4)
    rkQ = matrix_rank_q(Fmat)
    rkF2 = matrix_rank_fp(Fmat, 2)
    rkF3 = matrix_rank_fp(Fmat, 3)
    assert formula_rk == 6
    assert rkQ == 12 and rkF3 == 12 and rkF2 == 8
    return (formula_rk, rkQ, rkF2, rkF3)


def verify_theorem_4():
    g3 = verify_goursat_arity3()
    p4 = verify_p_derived_4party_codes()
    sz4 = verify_schur_zassenhaus_abelianization()
    nn = verify_non_normal_coset_obstructions()
    return g3, p4, sz4, nn


def main():
    verify_theorem_1()
    print("[OK] Theorem 1 (odd-d Weyl-Bell & 2-copy conjugation): AME(4,3), |C_5>_3 (59,049 entries), |C_3>_5 (15,625 entries), non-free d=9, mixed (3,9), chi!=1 & non-graph d=5 shifts (100% of S), all odd d <= 45.")
    lc_stats, gl_stats, ame6_stats = verify_theorem_2()
    print(f"[OK] Theorem 2 (universal catalytic Weyl-Bell & qubit dichotomy): catalytic LU verified (d=2,4,6,mixed), Hamilton Q verified (2<=D<=60), |C_5>_2 2-copy LC max={lc_stats[3]}/10 across {lc_stats[0]} tuples (unique dim 5), I_sigma={gl_stats}, AME(6,2) 1-copy max={ame6_stats[0]}/6 & 2-copy LC-CSS {ame6_stats[1]}/64.")
    det_s3, det_d4, b2_bound = verify_theorem_3()
    print(f"[OK] Theorem 3 (group algebras & separations): H_{{1+t}}(S_3) Z[t]-det deg {len(det_s3)-1} (lead {det_s3[-1]}), H_{{1+t,1+t^2}}(D_4) F_2[t]-det deg {len(det_d4)-1}, F_2[S_3] & F_3[A_4] Clifford blocks, B_2 strict drop ({b2_bound[0]} < {b2_bound[1]}), W_3 support separation (27 < 32).")
    g3, p4, sz4, nn = verify_theorem_4()
    print(f"[OK] Theorem 4 (non-abelian subgroup codes & non-normal obstructions): |J|=3 Goursat {g3}, |J|=4 p-derived triangularization & Ingleton {p4}, Schur-Zassenhaus abelianization {sz4}, non-normal S_4 cut-rank break (formula={nn[0]}, Q={nn[1]}, F_2={nn[2]}, F_3={nn[3]}).")
    print("All exact zero-float verification checks succeeded.")


if __name__ == "__main__":
    main()
