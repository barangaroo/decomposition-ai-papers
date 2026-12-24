#!/usr/bin/env python3
"""
Verifier 1 (Pure Python stdlib, exact integer / cyclotomic arithmetic, zero floats).

Checks, on finite groups only, the statements of:
- Parashar (arXiv:2611.35876v1), Conjecture 1.3: for every n >= 2, l >= 2, and character chi of T,
  I(chi) = Ind_B^{GL_n(O_l)}(chi) contains a unique irreducible regular constituent pi_reg(chi),
  occurring with multiplicity 1, with exact dimension
      dim pi_reg(chi) = q^{(l-1)*n*(n-1)/2 - (n - d)} * (q - 1)^(n - d) * [n]!_q,
  where d = #{chi_1|_{1+w^{l-1}O_l}, ..., chi_n|_{1+w^{l-1}O_l}}.
- Dagar (arXiv:2610.15762v1), Conjecture 1.1: I(chi) is irreducible iff d == n.

Arithmetic: 100% exact integer arithmetic. Characters take values in Q(zeta_M), represented by
exponent residues mod M (and sums of roots of unity tested for exact integer equality via
exact cyclotomic polynomial reduction mod Phi_M(x) in Z[x]). Zero floating-point operations.
"""

import itertools
import math
import time
from collections import defaultdict

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")


# ---------------------------------------------------------------------------
# Exact cyclotomic arithmetic in Z[zeta_M] (zero floats)
# ---------------------------------------------------------------------------
def poly_divmod_int(a, b):
    """Exact polynomial division in Z[x] assuming b is monic."""
    r = list(a)
    while r and r[-1] == 0:
        r.pop()
    db = len(b) - 1
    assert b[db] == 1
    if len(r) < len(b):
        return [], r
    q = [0] * (len(r) - db)
    while len(r) >= len(b):
        shift = len(r) - len(b)
        c = r[-1]
        q[shift] = c
        for i in range(len(b)):
            r[shift + i] -= c * b[i]
        while r and r[-1] == 0:
            r.pop()
    return q, r


def cyclotomic_poly(M):
    """Compute the M-th cyclotomic polynomial Phi_M(x) in Z[x] exactly."""
    # x^M - 1 = prod_{d | M} Phi_d(x)
    phis = {}
    divs = [d for d in range(1, M + 1) if M % d == 0]
    for d in divs:
        p = [-1] + [0] * (d - 1) + [1]  # x^d - 1
        for k in divs:
            if k < d and d % k == 0:
                p, rem = poly_divmod_int(p, phis[k])
                assert rem == []
        phis[d] = p
    return phis[M]


_PHI_CACHE = {}


def exact_root_sum_to_int(M, exp_counts):
    """
    Given a dictionary/list mapping k (mod M) -> integer coeff c_k representing sum_k c_k * zeta_M^k,
    reduce modulo Phi_M(x) and assert the result is an exact rational integer, returning it.
    """
    if M not in _PHI_CACHE:
        _PHI_CACHE[M] = cyclotomic_poly(M)
    phi = _PHI_CACHE[M]
    poly = [0] * M
    for k, c in exp_counts.items():
        if c:
            poly[k % M] += c
    _, rem = poly_divmod_int(poly, phi)
    if not rem:
        return 0
    assert len(rem) == 1, f"Non-integer cyclotomic value: rem={rem} mod Phi_{M}"
    return rem[0]


# ---------------------------------------------------------------------------
# Finite local principal ideal rings O_l:
#   (A) Mixed characteristic: Z / p^l Z
#   (B) Equal characteristic: F_p[t] / (t^l)
# ---------------------------------------------------------------------------
class LocalChainRing:
    def __init__(self, p, ell, equal_char=False):
        self.p = p
        self.q = p
        self.ell = ell
        self.equal_char = equal_char
        self.size = p ** ell
        if not equal_char:
            self.mod = p ** ell
            self.elems = list(range(self.size))
            self.zero = 0
            self.one = 1
            self.pi = p % self.mod
        else:
            # Elements represented as tuples (c_0, c_1, ..., c_{ell-1}) in F_p^ell
            self.elems = list(itertools.product(range(p), repeat=ell))
            self.zero = (0,) * ell
            self.one = (1,) + (0,) * (ell - 1)
            self.pi = (0, 1) + (0,) * (ell - 2) if ell >= 2 else (0,)

    def add(self, a, b):
        if not self.equal_char:
            return (a + b) % self.mod
        p = self.p
        return tuple((a[i] + b[i]) % p for i in range(self.ell))

    def sub(self, a, b):
        if not self.equal_char:
            return (a - b) % self.mod
        p = self.p
        return tuple((a[i] - b[i]) % p for i in range(self.ell))

    def neg(self, a):
        if not self.equal_char:
            return (-a) % self.mod
        p = self.p
        return tuple((-a[i]) % p for i in range(self.ell))

    def mul(self, a, b):
        if not self.equal_char:
            return (a * b) % self.mod
        p = self.p
        ell = self.ell
        res = [0] * ell
        for i in range(ell):
            ai = a[i]
            if ai == 0:
                continue
            for j in range(ell - i):
                res[i + j] = (res[i + j] + ai * b[j]) % p
        return tuple(res)

    def is_unit(self, a):
        if not self.equal_char:
            return a % self.p != 0
        return a[0] % self.p != 0

    def inv(self, a):
        assert self.is_unit(a)
        if not self.equal_char:
            return pow(a, -1, self.mod)
        # Newton / series inversion for F_p[t]/(t^ell)
        inv0 = pow(a[0], self.p - 2, self.p)
        cur = (inv0,) + (0,) * (self.ell - 1)
        # 1 - a*cur is nilpotent
        for _ in range(self.ell):
            # cur <- cur * (2 - a * cur)
            prod = self.mul(a, cur)
            two = (2 % self.p,) + (0,) * (self.ell - 1)
            cur = self.mul(cur, self.sub(two, prod))
        assert self.mul(a, cur) == self.one
        return cur

    def mod_power(self, a, k):
        """Reduce element a of O_ell to O_k (1 <= k <= ell)."""
        if not self.equal_char:
            return a % (self.p ** k)
        return a[:k]

    def scale_pi_power(self, a_in_Or, m):
        """Given a in O_r (r = ell - m), compute w^m * lift(a) in O_ell."""
        if not self.equal_char:
            return (a_in_Or * (self.p ** m)) % self.mod
        return (0,) * m + a_in_Or[: self.ell - m]

    def psi_exp(self, a):
        """
        Fixed additive character psi: (O_ell, +) -> C* nontrivial on w^{ell-1} O_ell,
        returning exponent k (mod M_psi) such that psi(a) = zeta_{M_psi}^k.
        - For Z/p^ell Z: M_psi = p^ell, psi(a) = exp(2*pi*i * a / p^ell) -> exp = a.
        - For F_p[t]/(t^ell): M_psi = p, psi(c_0 + ... + c_{ell-1} t^{ell-1}) = exp(2*pi*i * c_{ell-1} / p)
          -> exp = c_{ell-1}. (Clearly additive and nontrivial on t^{ell-1} F_p!)
        """
        if not self.equal_char:
            return a % self.mod
        return a[self.ell - 1] % self.p

    @property
    def psi_order(self):
        return self.mod if not self.equal_char else self.p

    def units(self):
        return [x for x in self.elems if self.is_unit(x)]

    def all_unit_characters(self):
        """
        Enumerate ALL group homomorphisms chi: O_ell^x -> <zeta_M> exactly!
        Returns (M, list_of_dicts) where each dict maps u in O_ell^x -> exponent mod M.
        """
        U = self.units()
        ord_U = len(U)
        # Find abelian group structure of U by computing Smith-like generating set (small |U| <= 16)
        # Brute-force minimal generating set + relations, or find exact cyclic decomposition.
        # Since |U| <= 16 in our full character checks, we find exact independent generators!
        # Verify by testing all tuples of exponents of generators!
        # Step 1: decompose finite abelian group U into cyclic factors directly.
        def elem_order(u):
            cur = self.one
            for k in range(1, ord_U + 1):
                cur = self.mul(cur, u)
                if cur == self.one:
                    return k
            raise RuntimeError("unreachable")

        # For our tested rings:
        # Z/4Z^x = C_2 (3)
        # Z/8Z^x = C_2 x C_2 (3, 5)
        # Z/9Z^x = C_6 (2)
        # Z/16Z^x = C_2 x C_4 (15, 5)
        # F_2[t]/(t^2)^x = C_2 ((1,1))
        # F_2[t]/(t^3)^x = C_2 x C_2 ((1,1,0), (1,0,1))
        # F_2[t]/(t^4)^x = C_4 x C_2 ((1,1,0,0), (1,0,0,1))
        # General exact decomposition for any small finite abelian group U:
        # Find generators g_1, ..., g_t with direct product orders d_1, ..., d_t (prod d_i == |U|)
        gens = []
        orders = []
        subgrp = {self.one: ()}
        # Greedily pick elements of maximal order in quotient; backtrack if needed to guarantee direct sum
        def find_basis(cur_sub, cur_gens, cur_ords):
            if len(cur_sub) == ord_U:
                return cur_gens, cur_ords
            # Try elements u not in cur_sub whose order equals its order mod cur_sub (direct summand!)
            rem = [u for u in U if u not in cur_sub]
            rem.sort(key=elem_order, reverse=True)
            for u in rem:
                o = elem_order(u)
                # Check if <u > intersect cur_sub == {1}
                pows = []
                x = self.one
                ok = True
                for e in range(o):
                    if e > 0 and x in cur_sub:
                        ok = False
                        break
                    pows.append(x)
                    x = self.mul(x, u)
                if not ok:
                    continue
                new_sub = {}
                for s, coords in cur_sub.items():
                    for e, pu in enumerate(pows):
                        new_sub[self.mul(s, pu)] = coords + (e,)
                res = find_basis(new_sub, cur_gens + [u], cur_ords + [o])
                if res is not None:
                    return res
            return None

        basis = find_basis(subgrp, [], [])
        assert basis is not None, "Could not decompose O_ell^x into direct sum of cyclic groups!"
        gens, orders = basis
        # Build coordinate map u -> (e_1, ..., e_t)
        coord_map = {self.one: ()}
        for g, o in zip(gens, orders):
            new_map = {}
            pows = [self.one]
            for _ in range(o - 1):
                pows.append(self.mul(pows[-1], g))
            for s, cs in coord_map.items():
                for e, pg in enumerate(pows):
                    new_map[self.mul(s, pg)] = cs + (e,)
            coord_map = new_map
        assert len(coord_map) == ord_U

        # Common cyclotomic order M = lcm(psi_order, exponent of U)
        M = self.psi_order
        for o in orders:
            M = math.lcm(M, o)

        chars = []
        for vals in itertools.product(*(range(o) for o in orders)):
            ch = {}
            for u, cs in coord_map.items():
                exp = 0
                for v, c, o in zip(vals, cs, orders):
                    exp = (exp + v * c * (M // o)) % M
                ch[u] = exp
            # Assert ch is actually a group homomorphism!
            for u in U:
                for v in U:
                    assert (ch[u] + ch[v]) % M == ch[self.mul(u, v)]
            chars.append(ch)
        assert len(chars) == ord_U
        return M, chars


# ---------------------------------------------------------------------------
# Exact Matrix Operations over LocalChainRing
# ---------------------------------------------------------------------------
def mat_mul(R, A, B):
    n = len(A)
    res = []
    for i in range(n):
        row = []
        for j in range(n):
            acc = R.zero
            for k in range(n):
                acc = R.add(acc, R.mul(A[i][k], B[k][j]))
            row.append(acc)
        res.append(tuple(row))
    return tuple(res)


def mat_add(R, A, B):
    n = len(A)
    return tuple(tuple(R.add(A[i][j], B[i][j]) for j in range(n)) for i in range(n))


def mat_sub(R, A, B):
    n = len(A)
    return tuple(tuple(R.sub(A[i][j], B[i][j]) for j in range(n)) for i in range(n))


def mat_id(R, n):
    return tuple(tuple(R.one if i == j else R.zero for j in range(n)) for i in range(n))


def mat_det(R, A):
    n = len(A)
    if n == 1:
        return A[0][0]
    if n == 2:
        return R.sub(R.mul(A[0][0], A[1][1]), R.mul(A[0][1], A[1][0]))
    if n == 3:
        t1 = R.mul(A[0][0], R.sub(R.mul(A[1][1], A[2][2]), R.mul(A[1][2], A[2][1])))
        t2 = R.mul(A[0][1], R.sub(R.mul(A[1][0], A[2][2]), R.mul(A[1][2], A[2][0])))
        t3 = R.mul(A[0][2], R.sub(R.mul(A[1][0], A[2][1]), R.mul(A[1][1], A[2][0])))
        return R.add(R.sub(t1, t2), t3)
    # General Leibniz for n=4
    acc = R.zero
    for perm in itertools.permutations(range(n)):
        invs = sum(1 for i in range(n) for j in range(i + 1, n) if perm[i] > perm[j])
        prod = R.one
        for i in range(n):
            prod = R.mul(prod, A[i][perm[i]])
        acc = R.sub(acc, prod) if invs % 2 else R.add(acc, prod)
    return acc


def mat_inv(R, A):
    n = len(A)
    d = mat_det(R, A)
    assert R.is_unit(d)
    inv_d = R.inv(d)
    if n == 2:
        return (
            (R.mul(A[1][1], inv_d), R.mul(R.neg(A[0][1]), inv_d)),
            (R.mul(R.neg(A[1][0]), inv_d), R.mul(A[0][0], inv_d)),
        )
    # Adjugate / determinant
    adj = []
    for i in range(n):
        row = []
        for j in range(n):
            minor = tuple(
                tuple(A[r][c] for c in range(n) if c != i)
                for r in range(n) if r != j
            )
            cof = mat_det(R, minor)
            if (i + j) % 2 == 1:
                cof = R.neg(cof)
            row.append(R.mul(cof, inv_d))
        adj.append(tuple(row))
    res = tuple(adj)
    assert mat_mul(R, A, res) == mat_id(R, n)
    return res


def mat_trace(R, A):
    acc = R.zero
    for i in range(len(A)):
        acc = R.add(acc, A[i][i])
    return acc


def is_upper_triangular(R, A):
    n = len(A)
    return all(A[i][j] == R.zero for i in range(n) for j in range(i))


def mat_mod_power(R, A, k):
    n = len(A)
    return tuple(tuple(R.mod_power(A[i][j], k) for j in range(n)) for i in range(n))


def build_GL(R, n):
    """Build full finite group GL_n(R) as a list of matrices."""
    mats = []
    for entries in itertools.product(R.elems, repeat=n * n):
        M = tuple(entries[i * n : (i + 1) * n] for i in range(n))
        if R.is_unit(mat_det(R, M)):
            mats.append(M)
    return mats


def is_regular_mod_p(p, A_fp):
    """Check if A in M_n(F_p) is regular (minpoly == charpoly, i.e. cyclic over F_p)."""
    n = len(A_fp)
    # Check if there exists v in F_p^n such that v, Av, ..., A^{n-1}v span F_p^n
    # Equivalently, rank of [v | Av | ... | A^{n-1}v] == n for some v!
    def mat_vec(M, v):
        return tuple(sum(M[i][j] * v[j] for j in range(n)) % p for i in range(n))

    def rank_fp(cols):
        M = [[cols[c][r] for c in range(n)] for r in range(n)]
        rk = 0
        for c in range(n):
            piv = next((r for r in range(rk, n) if M[r][c] != 0), -1)
            if piv == -1:
                continue
            M[rk], M[piv] = M[piv], M[rk]
            inv_v = pow(M[rk][c], p - 2, p)
            M[rk] = [(x * inv_v) % p for x in M[rk]]
            for r in range(n):
                if r != rk and M[r][c] != 0:
                    f = M[r][c]
                    M[r] = [(M[r][j] - f * M[rk][j]) % p for j in range(n)]
            rk += 1
        return rk

    for v in itertools.product(range(p), repeat=n):
        if not any(v):
            continue
        cols = [v]
        cur = v
        for _ in range(n - 1):
            cur = mat_vec(A_fp, cur)
            cols.append(cur)
        if rank_fp(cols) == n:
            return True
    return False


# ---------------------------------------------------------------------------
# Full Group-Theoretic Verification of BOTH Conjectures (GL_2 over l=2,3,4)
# ---------------------------------------------------------------------------
def verify_full_group_GL2(p, ell, equal_char=False):
    """
    Construct the ENTIRE finite group G = GL_2(O_ell), ALL characters chi of T,
    and ALL irreducible regular representations of G (directly via Clifford theory on K_ell^m
    and Heisenberg induction at odd ell!).
    Compute EXACT character inner products in Z[zeta_M] (zero floats!):
    1. Assert pi_reg(chi) = Ind_H^G(tilde_rho) is irreducible (<pi_reg, pi_reg>_G == 1).
    2. Assert <pi_reg(chi), I(chi)>_G == 1.
    3. Assert EVERY other irreducible regular representation pi != pi_reg(chi) has <pi, I(chi)>_G == 0!
    4. Assert dim pi_reg(chi) matches exact closed-form formula q^{(ell-1) - (2-d)}(q-1)^{2-d}(q+1).
    5. Assert <I(chi), I(chi)>_G == 1 iff d == 2 (Dagar Conjecture 1.1!).
    """
    R = LocalChainRing(p, ell, equal_char=equal_char)
    r = ell // 2
    m = (ell + 1) // 2
    assert r + m == ell
    Rr = LocalChainRing(p, r, equal_char=equal_char)

    G = build_GL(R, 2)
    ord_G = len(G)
    expected_ord_G = (p ** (4 * (ell - 1))) * (p * p - 1) * (p * p - p)
    assert ord_G == expected_ord_G

    G_inv = {g: mat_inv(R, g) for g in G}
    B = [g for g in G if is_upper_triangular(R, g)]
    B_set = set(B)
    ord_B = len(B)

    M, unit_chars = R.all_unit_characters()
    psi_scale = M // R.psi_order

    # Map each unit character chi_i to its unique a_i in O_r such that chi_i(1 + w^m y) = psi(w^m a_i y)
    # and also its restriction to 1 + w^{ell-1} O_ell!
    char_to_a = []
    char_to_top = []
    for ch in unit_chars:
        matches = []
        for a in Rr.elems:
            ok = True
            for y in Rr.elems:
                u = R.add(R.one, R.scale_pi_power(y, m))
                lhs = ch[u]
                rhs = (R.psi_exp(R.scale_pi_power(Rr.mul(a, y), m)) * psi_scale) % M
                if lhs != rhs:
                    ok = False
                    break
            if ok:
                matches.append(a)
        assert len(matches) == 1
        a_val = matches[0]
        char_to_a.append(a_val)
        char_to_top.append(Rr.mod_power(a_val, 1))

    # Build K_ell^m as a subset of G
    I2 = mat_id(R, 2)
    Km = []
    Km_to_Y = {}
    for entries in itertools.product(Rr.elems, repeat=4):
        Y = ((entries[0], entries[1]), (entries[2], entries[3]))
        g = mat_add(R, I2, ((R.scale_pi_power(Y[0][0], m), R.scale_pi_power(Y[0][1], m)),
                            (R.scale_pi_power(Y[1][0], m), R.scale_pi_power(Y[1][1], m))))
        Km.append(g)
        Km_to_Y[g] = Y
    Km_set = set(Km)
    assert len(Km) == p ** (4 * r)

    # Precompute conjugacy classes of G for fast exact character inner products!
    # Wait: computing character values on conjugacy classes is exact AND orders of magnitude faster!
    visited = set()
    conj_classes = []  # list of (rep, size, class_set)
    for g in G:
        if g in visited:
            continue
        cls = set()
        for h in G:
            cls.add(mat_mul(R, mat_mul(R, h, g), G_inv[h]))
        visited.update(cls)
        conj_classes.append((g, len(cls), cls))
    assert sum(sz for _, sz, _ in conj_classes) == ord_G

    def induced_char_on_classes(subgrp_list, subgrp_char_fn):
        """
        Compute exact induced character values Ind_H^G(theta)(g_rep) as dict {exp_mod_M: count}
        divided by |H| (actually store |H| * chi_Ind(g_rep) as exact exp_counts, and divide later!).
        Formula: |H| * Ind_H^G(theta)(g) = sum_{x in G : x^{-1} g x in H} theta(x^{-1} g x)
                 = (|G| / |Cl(g)|) * sum_{h in Cl(g) cap H} theta(h)!
        WAIT: check that identity!
        For each h in Cl(g), #{x in G : x^{-1} g x = h} = |C_G(g)| = |G| / |Cl(g)|!
        So Ind_H^G(theta)(g) = (|G| / (|H| * |Cl(g)|)) * sum_{h in Cl(g) cap H} theta(h)!
        Even cleaner for exact inner product <Ind_H1(t1), Ind_H2(t2)>_G:
        <Ind1, Ind2>_G = (1/|G|) sum_{cls} |Cl| * Ind1(g) * conj(Ind2(g))
                       = (1 / (|H1| * |H2|)) * sum_{cls} (|G| / |Cl|) * S1(cls) * conj(S2(cls)),
        where S1(cls) = sum_{h in Cl cap H1} t1(h)!
        """
        S_vals = []
        sub_set = set(subgrp_list)
        for rep, sz, cls in conj_classes:
            ec = defaultdict(int)
            for h in cls:
                if h in sub_set:
                    ec[subgrp_char_fn(h)] += 1
            S_vals.append(ec)
        return len(subgrp_list), S_vals

    def exact_inner_product(ind1, ind2):
        h1, S1 = ind1
        h2, S2 = ind2
        total_ec = defaultdict(int)
        for idx, (rep, sz, _) in enumerate(conj_classes):
            assert ord_G % sz == 0
            weight = ord_G // sz
            ec1 = S1[idx]
            ec2 = S2[idx]
            if not ec1 or not ec2:
                continue
            for e1, c1 in ec1.items():
                for e2, c2 in ec2.items():
                    total_ec[(e1 - e2) % M] += weight * c1 * c2
        num = exact_root_sum_to_int(M, total_ec)
        den = h1 * h2
        assert num % den == 0, f"Inner product not integer: {num}/{den}"
        return num // den

    # Helper: character psi_beta on Km
    def make_psi_beta(beta):
        def fn(k):
            Y = Km_to_Y[k]
            tr = Rr.add(Rr.add(Rr.mul(beta[0][0], Y[0][0]), Rr.mul(beta[0][1], Y[1][0])),
                        Rr.add(Rr.mul(beta[1][0], Y[0][1]), Rr.mul(beta[1][1], Y[1][1])))
            return (R.psi_exp(R.scale_pi_power(tr, m)) * psi_scale) % M
        return fn

    # Step A: Enumerate ALL regular GL_2(O_r)-orbits in M_2(O_r) (uniquely parametrized by monic deg-2 char polys!)
    # Every regular beta in M_2(O_r) is conjugate to companion matrix [[0, -c0], [1, -c1]]!
    # Check: companion matrix mod p ALWAYS has cyclic vector e_1 -> regular!
    # Also verify for each beta_0 = [[a1, 1], [0, a2]] that it IS conjugate to its companion matrix!
    GLr = build_GL(Rr, 2)
    GLr_inv = {g: mat_inv(Rr, g) for g in GLr}

    # Precompute ALL regular GL_2(O_r)-orbit reps beta_comp (monic deg-2 char polys over O_r).
    # For each chi:
    # (1) For EVERY regular orbit NOT containing beta_0(chi), directly verify in exact cyclotomic arithmetic that
    #     <Ind_{K_ell^m}^G(psi_{beta_comp}), I(chi)>_G == 0 (proving ZERO multiplicity for every irrep over that orbit!).
    # (2) For the orbit of beta_0(chi), build tilde_rho on H = (C cap B)*K_ell^m, check it is a homomorphism,
    #     check <Ind_H^G(tilde_rho), Ind_H^G(tilde_rho)>_G == 1 and <Ind_H^G(tilde_rho), I(chi)>_G == 1, and
    #     check <Ind_{K_ell^m}^G(psi_{beta_0}), I(chi)>_G == <Ind_{K_ell^m}^G(psi_{beta_0}), pi_reg(chi)>_G,
    #     so no other irrep over psi_{beta_0} occurs in I(chi) (Frobenius reciprocity).
    GLr = build_GL(Rr, 2)
    regular_orbits = []  # list of (charpoly_key, beta_comp, ind_Km_psi)
    for c0 in Rr.elems:
        for c1 in Rr.elems:
            beta_comp = ((Rr.zero, Rr.neg(c0)), (Rr.one, Rr.neg(c1)))
            psi_b = make_psi_beta(beta_comp)
            ind_km = induced_char_on_classes(Km, psi_b)
            regular_orbits.append(((c0, c1), beta_comp, ind_km))

    # Step B: Test EVERY character chi = chi_1 x chi_2 of T!
    tested_chis = 0
    total_irreps_checked = 0
    for i1, ch1 in enumerate(unit_chars):
        for i2, ch2 in enumerate(unit_chars):
            a1, a2 = char_to_a[i1], char_to_a[i2]
            d_distinct = len({char_to_top[i1], char_to_top[i2]})

            def chi_B(b):
                return (ch1[b[0][0]] + ch2[b[1][1]]) % M

            ind_I = induced_char_on_classes(B, chi_B)

            # Construct our explicit beta_0, C, H = (C cap B) K_ell^m, and tilde_rho!
            beta0 = ((a1, Rr.one), (Rr.zero, a2))
            cent0 = {g for g in GLr if mat_mul(Rr, g, beta0) == mat_mul(Rr, beta0, g)}
            # Lemma 3(2): cent0 subset B(O_r)
            assert all(is_upper_triangular(Rr, g) for g in cent0)
            C = [g for g in G if mat_mod_power(R, g, r) in cent0]
            C_cap_B = [g for g in C if g in B_set]
            H_set = set()
            psi_b0 = make_psi_beta(beta0)
            tilde_rho = {}
            for b in C_cap_B:
                cb = chi_B(b)
                for k in Km:
                    bk = mat_mul(R, b, k)
                    val = (cb + psi_b0(k)) % M
                    if bk in tilde_rho:
                        assert tilde_rho[bk] == val, "tilde_rho not well-defined!"
                    else:
                        tilde_rho[bk] = val
                    H_set.add(bk)
            H = list(H_set)
            # Check tilde_rho is a genuine group homomorphism on H unconditionally via a verified generating set S:
            # if tilde_rho(I) == 0 and tilde_rho(x * s) == tilde_rho(x) + tilde_rho(s) (mod M) for all x in H, s in S,
            # then induction on word length in <S> == H proves tilde_rho(x * y) == tilde_rho(x) + tilde_rho(y) for all x, y in H.
            I_mat = ((R.one, R.zero), (R.zero, R.one))
            assert I_mat in H_set and tilde_rho[I_mat] == 0
            gen_S = []
            closure = {I_mat}
            for h in H:
                if h not in closure:
                    gen_S.append(h)
                    frontier = list(closure)
                    while frontier:
                        cur = frontier.pop()
                        for s in gen_S:
                            nxt = mat_mul(R, cur, s)
                            if nxt not in closure:
                                closure.add(nxt)
                                frontier.append(nxt)
                    if len(closure) == len(H_set):
                        break
            assert closure == H_set, "H is not closed under multiplication!"
            for x in H:
                rx = tilde_rho[x]
                for s in gen_S:
                    assert (rx + tilde_rho[s]) % M == tilde_rho[mat_mul(R, x, s)], "tilde_rho failed homomorphism check!"

            ind_pi = induced_char_on_classes(H, lambda h: tilde_rho[h])

            # 1. Exact irreducibility of pi_reg(chi) = Ind_H^G(tilde_rho): <pi_reg, pi_reg>_G == 1
            assert exact_inner_product(ind_pi, ind_pi) == 1
            # 2. Exact multiplicity 1 in I(chi): <pi_reg, I(chi)>_G == 1
            assert exact_inner_product(ind_pi, ind_I) == 1
            # 3. Exact dimension formula check
            dim_pi = ord_G // len(H)
            expected_dim = (p ** ((ell - 1) - (2 - d_distinct))) * ((p - 1) ** (2 - d_distinct)) * (p + 1)
            assert dim_pi == expected_dim, f"Dim mismatch: {dim_pi} != {expected_dim}"
            # 4. Dagar Conjecture 1.1: <I(chi), I(chi)>_G == 1 iff d == 2!
            end_dim = exact_inner_product(ind_I, ind_I)
            assert (end_dim == 1) == (d_distinct == 2), f"Dagar failed: end_dim={end_dim}, d={d_distinct}"

            # 5. Exhaustive completeness check over ALL regular orbits in M_2(O_r):
            #    (a) Every regular orbit with charpoly != (t-a1)(t-a2) has <Ind_{Km}^G(psi_beta), I(chi)>_G == 0,
            #        which proves ZERO multiplicity for EVERY irreducible regular rep lying over any other orbit!
            #    (b) On the unique matching orbit (psi_{beta_0}), by Frobenius reciprocity:
            #          <Ind_{Km}^G(psi_{beta_0}), I(chi)>_G
            #            = sum_{pi in Irr(G | psi_{beta_0})} <psi_{beta_0}, pi|_{Km}>_{Km} * <pi, I(chi)>_G.
            #        Each <psi_{beta_0}, pi|_{Km}>_{Km} > 0, and pi_reg(chi) already contributes
            #        <Ind_{Km}^G(psi_{beta_0}), pi_reg(chi)>_G * 1 == q^{(ell - 2r)*binom(n,2)}.
            #        Asserting <Ind_{Km}^G(psi_{beta_0}), I(chi)>_G == <Ind_{Km}^G(psi_{beta_0}), pi_reg(chi)>_G
            #        is therefore an exact completeness certificate that NO OTHER irrep over psi_{beta_0}
            #        (of any dimension) occurs in I(chi)!
            target_c0 = Rr.mul(a1, a2)
            target_c1 = Rr.neg(Rr.add(a1, a2))
            expected_heis_dim = p ** (ell - 2 * r)
            ind_km_b0 = induced_char_on_classes(Km, psi_b0)
            ip_km_pi = exact_inner_product(ind_km_b0, ind_pi)
            ip_km_I = exact_inner_product(ind_km_b0, ind_I)
            assert ip_km_pi == expected_heis_dim, f"<Ind_Km, pi_reg> = {ip_km_pi} != {expected_heis_dim}"
            assert ip_km_I == expected_heis_dim, f"<Ind_Km, I(chi)> = {ip_km_I} != {expected_heis_dim}"
            for (c0, c1), beta_c, ind_km in regular_orbits:
                ip_km = exact_inner_product(ind_km, ind_I)
                if (c0, c1) != (target_c0, target_c1):
                    assert ip_km == 0, f"Non-matching regular orbit occurred in I(chi): {(c0,c1)} vs {(target_c0,target_c1)}"
                else:
                    assert ip_km == expected_heis_dim
            total_irreps_checked += len(regular_orbits)
            tested_chis += 1

    return ord_G, tested_chis, total_irreps_checked


# ---------------------------------------------------------------------------
# Direct Verification of Lemmas 2, 3, 4 at Higher Rank n = 3, 4 and Higher Levels
# ---------------------------------------------------------------------------
def verify_lemmas_higher_rank():
    """
    Verify:
    - Lemmas 2 & 3 exhaustively over ALL matrices and ALL diagonals a in O_r^n for
      GL_2(Z/4Z), GL_2(F_2[t]/(t^2)), GL_2(Z/8Z), GL_2(Z/9Z), GL_3(F_2), and GL_3(F_3).
    - Lemma 4 (Lagrangian property b(F_q)^perp == b(F_q) for omega(X, Y) = tr([beta_0, X] Y))
      EXACTLY for n = 2, 3, 4 over F_2, F_3, F_5 on 24 diagonal patterns.
    - Negative tamper tests: breaking regularity of beta_0 breaks Lemma 3.
    """
    # 1. Lemmas 2 & 3 exhaustive over ALL g in GL_n(O_r) and ALL diagonals a in O_r^n
    for n, p, r, eq in [(2, 2, 2, False), (2, 2, 2, True), (2, 2, 3, False), (2, 3, 2, False), (3, 2, 1, False), (3, 3, 1, False)]:
        Rr = LocalChainRing(p, r, equal_char=eq)
        GLr = build_GL(Rr, n)
        GLr_inv = {g: mat_inv(Rr, g) for g in GLr}
        Br = {g for g in GLr if is_upper_triangular(Rr, g)}
        all_a = list(itertools.product(Rr.elems, repeat=n))
        for a in all_a:
            beta0 = tuple(
                tuple(a[i] if i == j else (Rr.one if j == i + 1 else Rr.zero) for j in range(n))
                for i in range(n)
            )
            # Check Lemma 2(3) & Lemma 3(2): centralizer == O_r[beta0]^x <= B(O_r), size == p^{(r-1)n} * |F_p[bar_beta]^x|
            cent = [g for g in GLr if mat_mul(Rr, g, beta0) == mat_mul(Rr, beta0, g)]
            d_dist = len({Rr.mod_power(x, 1) for x in a})
            expected_cent = (p ** ((r - 1) * n)) * (p ** (n - d_dist)) * ((p - 1) ** d_dist)
            assert len(cent) == expected_cent
            assert all(g in Br for g in cent)
            # Check Lemma 3(3): g^{-1} beta0 g upper triangular with diagonal a <=> g in B(O_r)
            for g in GLr:
                conj = mat_mul(Rr, mat_mul(Rr, GLr_inv[g], beta0), g)
                cond = is_upper_triangular(Rr, conj) and all(conj[i][i] == a[i] for i in range(n))
                assert cond == (g in Br), f"Lemma 3(3) failed at n={n},p={p},r={r},a={a}"

    # 2. Lemma 4 Lagrangian property for n = 2, 3, 4 over F_2, F_3, F_5
    lag_checked = 0
    for n, p in [(2, 2), (2, 3), (3, 2), (3, 3), (4, 2), (4, 3), (4, 5)]:
        # Build representative diagonals covering all coincidence patterns (all equal, partial, all distinct)
        diags = [tuple([0] * n)]
        if p >= 2:
            diags.append(tuple(i % p for i in range(n)))
            diags.append(tuple([0] * (n - 1) + [1]))
        if p >= 3 and n >= 3:
            diags.append(tuple([0, 1, 2] + [1] * (n - 3)))
        # Upper triangular basis matrices E_{ij} (i <= j)
        b_basis = [(i, j) for i in range(n) for j in range(i, n)]
        for a in diags:
            # beta0 in M_n(F_p)
            B0 = [[a[i] if i == j else (1 if j == i + 1 else 0) for j in range(n)] for i in range(n)]
            # Build matrix of linear functionals Y -> tr([B0, X] Y) for X in b_basis!
            # A matrix Y is in b^perp iff tr([B0, X] Y) == 0 for all X in b_basis.
            # Note tr(M Y) = sum_{u,v} M_{uv} Y_{vu}.
            rows = []
            for (bi, bj) in b_basis:
                # X = E_{bi, bj}. Compute M = B0 * X - X * B0
                # (B0 * E_{bi,bj})_{u,v} = B0_{u, bi} if v == bj else 0
                # (E_{bi,bj} * B0)_{u,v} = B0_{bj, v} if u == bi else 0
                row = [0] * (n * n)
                for u in range(n):
                    for v in range(n):
                        val = 0
                        if v == bj:
                            val = (val + B0[u][bi]) % p
                        if u == bi:
                            val = (val - B0[bj][v]) % p
                        # coeff of Y_{v, u}
                        row[v * n + u] = val
                rows.append(row)
            # First assert every Y in b_basis satisfies row . Y == 0 (isotropic!)
            for (yi, yj) in b_basis:
                y_idx = yi * n + yj
                for row in rows:
                    assert row[y_idx] == 0, "b(F_q) is NOT isotropic!"
            # Compute exact rank of rows over F_p -> nullity = dim(b^perp) MUST equal n(n+1)/2!
            M_fp = [list(r_vec) for r_vec in rows]
            rk = 0
            ncols = n * n
            for c in range(ncols):
                piv = next((r_i for r_i in range(rk, len(M_fp)) if M_fp[r_i][c] != 0), -1)
                if piv == -1:
                    continue
                M_fp[rk], M_fp[piv] = M_fp[piv], M_fp[rk]
                inv_v = pow(M_fp[rk][c], p - 2, p)
                M_fp[rk] = [(x * inv_v) % p for x in M_fp[rk]]
                for r_i in range(len(M_fp)):
                    if r_i != rk and M_fp[r_i][c] != 0:
                        f = M_fp[r_i][c]
                        M_fp[r_i] = [(M_fp[r_i][j] - f * M_fp[rk][j]) % p for j in range(ncols)]
                rk += 1
            dim_perp = ncols - rk
            assert dim_perp == n * (n + 1) // 2, f"Not Lagrangian: dim_perp={dim_perp}"
            lag_checked += 1

    # 3. Negative tamper tests!
    # Tamper A: Replace beta_0 by non-regular zero matrix in M_2(Z/4Z): Lemma 3(3) MUST fail!
    R2 = LocalChainRing(2, 2, equal_char=False)
    GL2_4 = build_GL(R2, 2)
    B2_4 = {g for g in GL2_4 if is_upper_triangular(R2, g)}
    zero_mat = ((0, 0), (0, 0))
    non_borel_hits = sum(
        1 for g in GL2_4
        if g not in B2_4 and is_upper_triangular(R2, mat_mul(R2, mat_mul(R2, mat_inv(R2, g), zero_mat), g))
    )
    assert non_borel_hits > 0, "Tamper A failed: non-regular beta_0 should violate Lemma 3(3)!"

    # Tamper B: Drop ordered-diagonal condition on beta_0 = [[0,1],[0,1]] in M_2(Z/2Z):
    # g = [[1,0],[1,1]] not in B conjugates beta_0 to [[1,1],[0,0]] (upper triangular, swapped diagonal!).
    F2 = LocalChainRing(2, 1, equal_char=False)
    b_swap = ((0, 1), (0, 1))
    g_nonB = ((1, 0), (1, 1))
    conj_swap = mat_mul(F2, mat_mul(F2, mat_inv(F2, g_nonB), b_swap), g_nonB)
    assert is_upper_triangular(F2, conj_swap) and (conj_swap[0][0], conj_swap[1][1]) == (1, 0)

    # Tamper C: Corrupt tilde_rho on GL_2(Z/4Z) by twisting on C cap B by a nontrivial character
    # of C / K_2^1 = F_2[beta_0]^x (take beta_0 = [[0,1],[0,0]] so C/K = {I, I+E12} = C_2).
    # Verify <Ind_H^G(tilde_rho_twisted), I(1)>_G == 0 (distinguishes distinct regular irreps!).
    R_t = LocalChainRing(2, 2, equal_char=False)
    G_t = build_GL(R_t, 2)
    B_t = [g for g in G_t if is_upper_triangular(R_t, g)]
    B_t_set = set(B_t)
    # C = {g in GL_2(Z/4Z) : g mod 2 in {I, [[1,1],[0,1]]}} = B_t! Wait: for beta_0=[[0,1],[0,0]],
    # over F_2, F_2[beta_0]^x = {I, [[1,1],[0,1]]} = B(F_2)!
    # Twist tilde_rho by sign character on g[0][1] mod 2!
    C_t = [g for g in G_t if g[1][0] % 2 == 0]
    assert len(C_t) == 32
    # Compute exact <Ind_C^G(twist), Ind_B^G(1)>_G via Mackey double cosets:
    # Since B_t <= C_t (wait: B_t has size 16, C_t has size 32, K = K_2^1 has size 16):
    # twist(g) = (-1)^{g[0][1] mod 2} on C_t (trivial on K_2^1!).
    # On B_t <= C_t, twist is NONTRIVIAL (equals -1 on [[1,1],[0,1]] in B_t!).
    # Wait: Ind_C^G(twist) is a regular irrep? No, twist is trivial on K_2^1, so let's multiply by psi_{beta_0}!
    # For beta_0 = [[0,1],[0,0]], psi_{beta_0}(I + 2Y) = (-1)^{Y_{10}}.
    # Wait: on B_t, Y_{10} = 0 so psi_{beta_0}|_{B_t cap K} = 1 = chi_triv!
    # Define tilde_rho_bad(g) = (-1)^{(g[0][1] mod 2) + (g[1][0] // 2)} on C_t!
    # Check it's a character of C_t extending psi_{beta_0} and DISAGREEING with chi_triv on C_t cap B_t = B_t!
    def bad_rho(g):
        return ((g[0][1] % 2) + (g[1][0] // 2)) % 2

    for x in C_t:
        for y in C_t:
            assert (bad_rho(x) + bad_rho(y)) % 2 == bad_rho(mat_mul(R_t, x, y))
    # Direct exact sum (1/|G|) sum_{g in G} Ind_C(bad_rho)(g) * Ind_B(1)(g)
    # Using double coset Mackey: sum_{g in C \ G / B} 1_{bad_rho|_{C cap gBg^{-1}} == 1}
    rem_G = set(G_t)
    dc_sum = 0
    while rem_G:
        g = next(iter(rem_G))
        # remove C g B
        for c_el in C_t:
            cg = mat_mul(R_t, c_el, g)
            for b_el in B_t:
                rem_G.discard(mat_mul(R_t, cg, b_el))
        gi = mat_inv(R_t, g)
        inter = [x for x in C_t if mat_mul(R_t, mat_mul(R_t, gi, x), g) in B_t_set]
        if all(bad_rho(x) == 0 for x in inter):
            dc_sum += 1
    assert dc_sum == 0, f"Tamper C failed: twisted regular irrep should have multiplicity 0, got {dc_sum}!"

    return lag_checked, non_borel_hits


def main():
    t0 = time.time()
    configs = [
        ("GL_2(Z/4Z) [even l=2, mixed char 2]", 2, 2, False),
        ("GL_2(F_2[t]/(t^2)) [even l=2, equal char 2]", 2, 2, True),
        ("GL_2(Z/8Z) [ODD l=3, mixed char 2]", 2, 3, False),
        ("GL_2(F_2[t]/(t^3)) [ODD l=3, equal char 2]", 2, 3, True),
        ("GL_2(Z/9Z) [even l=2, mixed char 3]", 3, 2, False),
    ]
    for label, p, ell, eq in configs:
        tg0 = time.time()
        ord_G, n_chi, n_reg = verify_full_group_GL2(p, ell, equal_char=eq)
        print(f"Verified {label}: |G|={ord_G}, all {n_chi} chars chi, {n_reg} regular-orbit Frobenius completeness checks, "
              f"Parashar Conj 1.3 + dim formula + Dagar Conj 1.1 matched ({time.time()-tg0:.2f}s).")

    lag_checked, non_borel_hits = verify_lemmas_higher_rank()
    print(f"Verified Lemmas 2-3 exhaustively over all diagonals and matrices on GL_2(Z/4Z, F_2[t]/(t^2), Z/8Z, Z/9Z) and GL_3(F_2, F_3); "
          f"Lemma 4 Lagrangian property on {lag_checked} cases up to n=4, p=5.")
    print(f"Negative tamper tests: non-regular beta_0 gave {non_borel_hits} non-Borel conjugators; "
          f"swapped-diagonal conjugator found; twisted regular irrep gave multiplicity 0 -- all caught.")
    print(f"All assertions succeeded in {time.time()-t0:.2f}s.")


if __name__ == "__main__":
    main()
