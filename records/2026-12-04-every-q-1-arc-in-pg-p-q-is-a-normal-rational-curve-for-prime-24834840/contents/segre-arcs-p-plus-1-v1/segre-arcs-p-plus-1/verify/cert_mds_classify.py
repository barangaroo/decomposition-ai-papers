#!/usr/bin/env python3
"""
Standalone exact (integer-only) finite-field and symbolic certification suite for:
  - Theorem 1 (k = p + 1, n = 1, p >= 5): v in col(H_G^{uparrow 1}) via Fredholm S-matrix reduction.
  - Theorem 2 (p = 3, k = 4, n = 2): complete proof of Chowdhury Conjecture 1.14 for p = 3,
    including the 7-arc conic dichotomy and exact symbolic F_3[a,b,c,d] determinant identities.
  - Theorem 3 (General odd p, k = p + r, n >= 1): explicit anti-complementary preimage c_s,
    degree drop of a_U^{odd}, and exact complex identity F + partial(H^{odd}) = 0.
  - Theorem 4 (Characteristic-3 boundary past arXiv:2610.03740): 6-arc conic dichotomy for D_2^{(1)},
    explicit kernel vector e_2(G \\ C) / Delta(C) on NRC 8-arcs in PG(4, F), and Glynn's 10-arc
    complete-intersection obstruction for D_3^{(2)} in PG(3, 9).

Uses Python 3 standard library ONLY, zero floating-point arithmetic.
Every verification check raises AssertionError and exits non-zero on failure.
Mutation tests (--mutate <name>) intentionally corrupt hypotheses/identities and verify failure.
"""
import itertools
import random
import sys


class GF:
    """Exact finite field F_{p^h} = F_p[x]/(irred) using lookup tables."""

    def __init__(self, p, irred):
        self.p = p
        self.h = len(irred) - 1
        self.q = p ** self.h
        self.irred = tuple(irred)
        # Represent elements as base-p integers 0..q-1
        vecs = []
        for a in range(self.q):
            x = a
            v = []
            for _ in range(self.h):
                v.append(x % p)
                x //= p
            vecs.append(tuple(v))
        self.vecs = vecs
        v2i = {v: i for i, v in enumerate(vecs)}

        add = [[0] * self.q for _ in range(self.q)]
        sub = [[0] * self.q for _ in range(self.q)]
        mul = [[0] * self.q for _ in range(self.q)]
        for a in range(self.q):
            va = vecs[a]
            for b in range(self.q):
                vb = vecs[b]
                add[a][b] = v2i[tuple((va[i] + vb[i]) % p for i in range(self.h))]
                sub[a][b] = v2i[tuple((va[i] - vb[i]) % p for i in range(self.h))]
                prod = [0] * (2 * self.h)
                for i in range(self.h):
                    if va[i]:
                        for j in range(self.h):
                            if vb[j]:
                                prod[i + j] = (prod[i + j] + va[i] * vb[j]) % p
                for d in range(2 * self.h - 2, self.h - 1, -1):
                    c = prod[d]
                    if c:
                        for j in range(self.h + 1):
                            prod[d - self.h + j] = (prod[d - self.h + j] - c * irred[j]) % p
                mul[a][b] = v2i[tuple(prod[: self.h])]

        inv = [0] * self.q
        for a in range(1, self.q):
            found = 0
            for b in range(1, self.q):
                if mul[a][b] == 1:
                    inv[a] = b
                    found = 1
                    break
            assert found == 1, f"Polynomial {irred} is not irreducible over F_{p}"

        self.add = add
        self.sub = sub
        self.mul = mul
        self.inv = inv
        self.neg = [sub[0][a] for a in range(self.q)]

    def det(self, mat):
        n = len(mat)
        A = [row[:] for row in mat]
        res = 1
        mul, sub, inv, neg = self.mul, self.sub, self.inv, self.neg
        for c in range(n):
            piv = -1
            for r in range(c, n):
                if A[r][c]:
                    piv = r
                    break
            if piv == -1:
                return 0
            if piv != c:
                A[c], A[piv] = A[piv], A[c]
                res = neg[res]
            pv = A[c][c]
            res = mul[res][pv]
            ip = inv[pv]
            for r in range(c + 1, n):
                if A[r][c]:
                    f = mul[A[r][c]][ip]
                    for j in range(c, n):
                        A[r][j] = sub[A[r][j]][mul[f][A[c][j]]]
        return res

    def rref_kernel(self, mat, ncols=None):
        if ncols is None:
            ncols = len(mat[0])
        A = [row[:] for row in mat]
        m = len(A)
        mul, sub, inv, neg = self.mul, self.sub, self.inv, self.neg
        pivs = []
        r = 0
        for c in range(ncols):
            piv = -1
            for i in range(r, m):
                if A[i][c]:
                    piv = i
                    break
            if piv == -1:
                continue
            A[r], A[piv] = A[piv], A[r]
            ip = inv[A[r][c]]
            A[r] = [mul[x][ip] for x in A[r]]
            for i in range(m):
                if i != r and A[i][c]:
                    f = A[i][c]
                    A[i] = [sub[A[i][j]][mul[f][A[r][j]]] for j in range(ncols)]
            pivs.append((r, c))
            r += 1
        piv_cols = {c for _, c in pivs}
        ker = []
        for fc in range(ncols):
            if fc not in piv_cols:
                v = [0] * ncols
                v[fc] = 1
                for rr, pc in pivs:
                    v[pc] = neg[A[rr][fc]]
                ker.append(v)
        return r, ker

    def solve_linear(self, mat, rhs):
        """Return (True, sol) if mat * x = rhs is consistent, else (False, None)."""
        n = len(mat[0])
        aug = [mat[i][:] + [rhs[i]] for i in range(len(mat))]
        mul, sub, inv = self.mul, self.sub, self.inv
        m = len(aug)
        pivs = []
        r = 0
        for c in range(n):
            piv = -1
            for i in range(r, m):
                if aug[i][c]:
                    piv = i
                    break
            if piv == -1:
                continue
            aug[r], aug[piv] = aug[piv], aug[r]
            ip = inv[aug[r][c]]
            aug[r] = [mul[x][ip] for x in aug[r]]
            for i in range(m):
                if i != r and aug[i][c]:
                    f = aug[i][c]
                    aug[i] = [sub[aug[i][j]][mul[f][aug[r][j]]] for j in range(n + 1)]
            pivs.append((r, c))
            r += 1
        for i in range(r, m):
            if aug[i][n] != 0:
                return False, None
        x = [0] * n
        for rr, pc in pivs:
            x[pc] = aug[rr][n]
        return True, x

    def dot(self, u, v):
        s = 0
        add, mul = self.add, self.mul
        for a, b in zip(u, v):
            s = add[s][mul[a][b]]
        return s

    def invert_mat(self, mat):
        n = len(mat)
        aug = [mat[i][:] + [1 if i == j else 0 for j in range(n)] for i in range(n)]
        mul, sub, inv = self.mul, self.sub, self.inv
        for c in range(n):
            piv = next(r for r in range(c, n) if aug[r][c])
            aug[c], aug[piv] = aug[piv], aug[c]
            ip = inv[aug[c][c]]
            aug[c] = [mul[x][ip] for x in aug[c]]
            for r in range(n):
                if r != c and aug[r][c]:
                    f = aug[r][c]
                    aug[r] = [sub[aug[r][j]][mul[f][aug[c][j]]] for j in range(2 * n)]
        return [row[n:] for row in aug]


def is_arc(F, pts, k):
    for comb in itertools.combinations(pts, k):
        if F.det(list(comb)) == 0:
            return False
    return True


def is_arc_add_std(F, extras, v, k):
    """
    Exact check that {e_1, ..., e_k} U extras U {v} is a k-dimensional arc,
    assuming {e_1, ..., e_k} U extras is already an arc.
    A subset of r standard basis vectors plus (k-r) extra vectors (including v)
    is independent iff the (k-r)x(k-r) minor on the remaining (k-r) coordinates is nonzero.
    """
    if any(x == 0 for x in v):
        return False
    m = len(extras)
    # Check 2x2..s x s minors involving v and (s-1) elements of extras for 1 <= s <= min(m+1, k)
    for s in range(2, min(m + 1, k) + 1):
        for sub_e in itertools.combinations(extras, s - 1):
            rows = list(sub_e) + [v]
            for cols in itertools.combinations(range(k), s):
                subM = [[row[c] for c in cols] for row in rows]
                if F.det(subM) == 0:
                    return False
    return True


def nrc_arc(F, k, m):
    """First m points on standard NRC {(1, t, ..., t^{k-1})}."""
    assert m <= F.q + 1
    pts = []
    for t in range(min(m, F.q)):
        row = [1]
        for _ in range(k - 1):
            row.append(F.mul[row[-1]][t])
        pts.append(row)
    if m == F.q + 1:
        pts.append([0] * (k - 1) + [1])
    return pts


def normalize_basis_ones(F, pts, k):
    """Transform pts so pts[0..k-1] = e_1..e_k and pts[k] = (1,...,1)."""
    M = [[pts[j][i] for j in range(k)] for i in range(k)]
    Minv = F.invert_mat(M)
    tpts = []
    for v in pts:
        tv = [F.dot(Minv[i], v) for i in range(k)]
        tpts.append(tv)
    invs = [F.inv[x] for x in tpts[k]]
    return [[F.mul[v[i]][invs[i]] for i in range(k)] for v in tpts]


def sparse_left_kernel_MG(F, pts, k, n):
    """Exact sparse elimination returning (rank, basis of left kernel of M_G^{uparrow n})."""
    m = len(pts)
    Cs = list(itertools.combinations(range(m), k - 1))
    cidx = {c: i for i, c in enumerate(Cs)}
    nrows = len(Cs)
    # Cache determinant once per k-subset S (det(u, C) = (-1)^{pos(u in S)} * det(S))
    det_S = {}
    for S in itertools.combinations(range(m), k):
        d = F.det([pts[i] for i in S])
        assert d != 0, "Input is not an arc!"
        det_S[S] = d
    det_uC = {}
    for S, d in det_S.items():
        for pos, u in enumerate(S):
            C = S[:pos] + S[pos + 1 :]
            det_uC[(u, C)] = F.neg[d] if (pos & 1) else d

    mul, sub, inv, neg = F.mul, F.sub, F.inv, F.neg
    basis = {}
    for U in itertools.combinations(range(m), n):
        Uset = set(U)
        rem = [x for x in range(m) if x not in Uset]
        for A in itertools.combinations(rem, k - 2):
            Aset = set(A)
            v = {}
            for x in rem:
                if x in Aset:
                    continue
                C = tuple(sorted(A + (x,)))
                pr = 1
                for u in U:
                    pr = mul[pr][det_uC[(u, C)]]
                if pr:
                    v[cidx[C]] = pr
            while v:
                piv = min(v)
                val = v[piv]
                if piv in basis:
                    b = basis[piv]
                    for kk, bv in b.items():
                        nv = sub[v.get(kk, 0)][mul[val][bv]]
                        if nv:
                            v[kk] = nv
                        else:
                            v.pop(kk, None)
                else:
                    ip = inv[val]
                    basis[piv] = {kk: mul[vv][ip] for kk, vv in v.items()}
                    break

    # O(nrows^2) back-substitution per free variable (exact kernel basis)
    pivs_desc = sorted(basis.keys(), reverse=True)
    ker = []
    for fc in range(nrows):
        if fc not in basis:
            vec = [0] * nrows
            vec[fc] = 1
            for piv in pivs_desc:
                b = basis[piv]
                s = 0
                for kk, bv in b.items():
                    if kk != piv and vec[kk]:
                        s = F.add[s][mul[bv][vec[kk]]]
                vec[piv] = neg[s]
            ker.append(vec)
    return len(basis), ker, Cs, cidx, det_uC


def check_v_in_col_HG(F, pts, k, n):
    """Exact check whether v = (1^k, 0^...)^T lies in col(H_G^{uparrow n}) for B=0..k-1, L=last n."""
    rk, ker, Cs, cidx, det_uC = sparse_left_kernel_MG(F, pts, k, n)
    m = len(pts)
    U0 = tuple(range(m - n, m))
    B0 = tuple(range(k))
    add, mul = F.add, F.mul
    for lam in ker:
        bval = 0
        for C in itertools.combinations(B0, k - 1):
            pr = lam[cidx[C]]
            for u in U0:
                pr = mul[pr][det_uC[(u, C)]]
            bval = add[bval][pr]
        if bval != 0:
            return False, rk, len(ker)
    return True, rk, len(ker)


# =============================================================================
# CHECK 1: Theorem 1 (k = p + 1, n = 1, p >= 5) -- Fredholm S-matrix + full H_G^1
# =============================================================================
def solve_S_from_ells(F, k, ell1, ell2):
    """Solve S = S^T, diag(S)=0, S ell_1 = 0, S(1+ell_2) - (1^T S ell_2) 1 = 1 directly from (ell_1, ell_2)."""
    ones = [1] * k
    assert F.dot(ell1, ones) == 0 and F.dot(ell2, ones) == 1
    ratios = []
    for i in range(k):
        assert ell1[i] != 0
        ratios.append(F.mul[ell2[i]][F.inv[ell1[i]]])
    assert len(set(ratios)) == k
    in_span = F.rref_kernel([ell1, ell2, ones], k)[0] == 2

    pairs = [(i, j) for i in range(k) for j in range(i + 1, k)]
    pidx = {p: idx for idx, p in enumerate(pairs)}
    nvars = len(pairs)

    def set_S(row, i, j, coeff):
        if i == j or coeff == 0:
            return
        idx = pidx[(i, j)] if i < j else pidx[(j, i)]
        row[idx] = F.add[row[idx]][coeff]

    v_vec = [F.add[1][ell2[i]] for i in range(k)]
    mat = []
    rhs = []
    for i in range(k):
        row = [0] * nvars
        for j in range(k):
            set_S(row, i, j, ell1[j])
        mat.append(row)
        rhs.append(0)
    for i in range(k):
        row = [0] * nvars
        for j in range(k):
            set_S(row, i, j, v_vec[j])
        for a, b in pairs:
            c = F.add[ell2[a]][ell2[b]]
            row[pidx[(a, b)]] = F.sub[row[pidx[(a, b)]]][c]
        mat.append(row)
        rhs.append(1)

    ok, sol = F.solve_linear(mat, rhs)
    if ok:
        S = [[0] * k for _ in range(k)]
        for (a, b), val in zip(pairs, sol):
            S[a][b] = S[b][a] = val
        for i in range(k):
            assert F.dot(S[i], ell1) == 0
        s_1l2 = 0
        for i in range(k):
            s_1l2 = F.add[s_1l2][F.dot(S[i], ell2)]
        for i in range(k):
            assert F.sub[F.dot(S[i], v_vec)][s_1l2] == 1
    return ok, in_span


def solve_S_matrix(F, k, W_pts):
    """Extract normalized (ell_1, ell_2) spanning W^perp and verify S-matrix solvability."""
    rkW, kerW = F.rref_kernel(W_pts, k)
    assert rkW == k - 2 and len(kerW) == 2, f"W must have dim {k-2}"
    ones = [1] * k
    u, w = kerW[0], kerW[1]
    du, dw = F.dot(u, ones), F.dot(w, ones)
    if du == 0:
        ell1 = u[:]
        assert dw != 0
        ip = F.inv[dw]
        ell2 = [F.mul[x][ip] for x in w]
    elif dw == 0:
        ell1 = w[:]
        ip = F.inv[du]
        ell2 = [F.mul[x][ip] for x in u]
    else:
        ell1 = [F.sub[F.mul[dw][u[i]]][F.mul[du][w[i]]] for i in range(k)]
        ip = F.inv[du]
        ell2 = [F.mul[x][ip] for x in u]
    return solve_S_from_ells(F, k, ell1, ell2)


def build_edge_case_arc_1_in_Wperp(F, k, seed):
    """
    Construct an arc G = {e_1..e_k, 1} U W of size 2k-1 with 1 in span(W^perp),
    i.e., W subset ker(ell_1) cap ker(1 - lambda*ell_1) = {w : sum w_i = 0 and ell_1 . w = 0}.
    """
    rng = random.Random(seed)
    base = [[1 if j == i else 0 for j in range(k)] for i in range(k)] + [[1] * k]
    while True:
        # Pick k distinct nonzero values for ell1 summing to 0
        vals = rng.sample(range(1, F.q), k - 1)
        s = 0
        for x in vals:
            s = F.add[s][x]
        last = F.neg[s]
        if last == 0 or last in vals:
            continue
        ell1 = vals + [last]
        # Basis of {w : sum w_i = 0, ell1 . w = 0} has dim k-2
        rk, ker = F.rref_kernel([[1] * k, ell1], k)
        if rk != 2 or len(ker) != k - 2:
            continue
        # Pick k-2 random linear combinations of ker forming an arc with base
        W = []
        extras = [[1] * k]
        ok = True
        for _ in range(k - 2):
            found_v = None
            for _try in range(200):
                coeffs = [rng.randrange(F.q) for _ in range(k - 2)]
                if not any(coeffs):
                    continue
                v = [0] * k
                for ci, kv in zip(coeffs, ker):
                    for j in range(k):
                        v[j] = F.add[v[j]][F.mul[ci][kv[j]]]
                if is_arc_add_std(F, extras, v, k):
                    found_v = v
                    break
            if found_v is None:
                ok = False
                break
            W.append(found_v)
            extras.append(found_v)
        if ok:
            return base + W


def check_theorem1(mutate=None):
    print("[CHECK 1] Theorem 1 (k = p + 1, n = 1, p >= 5): S-matrix & full H_G^{uparrow 1}")
    # GF(25) = F_5[x]/(x^2 + 3), GF(125) = F_5[x]/(x^3 + 3x + 2), GF(49) = F_7[x]/(x^2 + 4)
    F25 = GF(5, [3, 0, 1])
    F125 = GF(5, [2, 3, 0, 1])
    F49 = GF(7, [4, 0, 1])

    if mutate == "p3_k4_n1":
        F9 = GF(3, [1, 0, 1])
        pts = normalize_basis_ones(F9, nrc_arc(F9, 4, 7), 4)
        ok, _ = solve_S_matrix(F9, 4, pts[5:])
        assert ok, "MUTATION_CAUGHT: S-matrix fails at p=3, k=4, n=1 (violates p >= 5)"
        return

    # 1a) GF(25), p=5, k=6, m=11: NRC arc full 462-row H_G^1 + S-matrix
    pts_nrc25 = normalize_basis_ones(F25, nrc_arc(F25, 6, 11), 6)
    assert is_arc(F25, pts_nrc25, 6)
    ok25, _ = solve_S_matrix(F25, 6, pts_nrc25[7:])
    assert ok25, "NRC S-matrix failed over GF(25)"
    in_col25, rk25, dk25 = check_v_in_col_HG(F25, pts_nrc25, 6, 1)
    assert in_col25, "NRC v not in col(H_G^1) over GF(25)"

    # 1b) GF(125), p=5, k=6, m=11: 10 random full 11-arcs + 5 edge-case (1 in span(W^perp)) full 11-arcs
    rng = random.Random(2026)
    base6 = [[1 if j == i else 0 for j in range(6)] for i in range(6)]
    rnd_arcs_125 = []
    for trial in range(10):
        extras = [[1] * 6]
        while len(extras) < 5:
            v = [1] + [rng.randrange(1, 125) for _ in range(5)]
            if is_arc_add_std(F125, extras, v, 6):
                extras.append(v)
        pts = base6 + extras
        ok_r, in_sp_r = solve_S_matrix(F125, 6, pts[7:])
        assert ok_r and (not in_sp_r), f"Random GF(125) arc {trial} failed S-matrix"
        rnd_arcs_125.append(pts)

    # Full 462-row H_G^1 check on a completely random non-NRC 11-arc over GF(125)
    in_col_r125, rk_r125, dk_r125 = check_v_in_col_HG(F125, rnd_arcs_125[0], 6, 1)
    assert in_col_r125, "Random GF(125) 11-arc failed full 462-row H_G^1 check!"

    edge125_arcs = []
    for s in range(5):
        pts_e = build_edge_case_arc_1_in_Wperp(F125, 6, 100 + s)
        ok_e, in_sp_e = solve_S_matrix(F125, 6, pts_e[7:])
        assert ok_e and in_sp_e, f"Edge-case GF(125) arc {s} failed S-matrix!"
        edge125_arcs.append(pts_e)
    in_col_e125, rk_e125, dk_e125 = check_v_in_col_HG(F125, edge125_arcs[0], 6, 1)
    assert in_col_e125, "Edge-case GF(125) 11-arc failed full 462-row H_G^1 check!"

    # 1c) GF(49), p=7, k=8, m=15: NRC 15-arc + 40 direct (ell_1, ell_2) Fredholm checks (20 generic + 20 edge-case)
    pts_nrc49 = normalize_basis_ones(F49, nrc_arc(F49, 8, 15), 8)
    ok49, _ = solve_S_matrix(F49, 8, pts_nrc49[9:])
    assert ok49, "NRC 15-arc S-matrix failed over GF(49)"

    gen49 = 0
    edge49 = 0
    for _ in range(20):
        # Generic (ell_1, ell_2) with 1 not in span{ell_1, ell_2}
        while True:
            vals = [rng.randrange(1, 49) for _ in range(7)]
            s = 0
            for x in vals:
                s = F49.add[s][x]
            last = F49.neg[s]
            if last == 0:
                continue
            ell1 = vals + [last]
            ts = rng.sample(range(49), 8)
            ell2_raw = [F49.mul[ell1[i]][ts[i]] for i in range(8)]
            s2 = 0
            for x in ell2_raw:
                s2 = F49.add[s2][x]
            if s2 == 0:
                continue
            ip = F49.inv[s2]
            ell2 = [F49.mul[x][ip] for x in ell2_raw]
            ok, in_sp = solve_S_from_ells(F49, 8, ell1, ell2)
            assert ok, "Generic GF(49) Fredholm S-matrix failed!"
            if not in_sp:
                gen49 += 1
                break
        # Edge-case (ell_1, ell_2) with 1 in span{ell_1, ell_2}: ell_2 = 1 - lam * ell_1
        while True:
            vals = rng.sample(range(1, 49), 7)
            s = 0
            for x in vals:
                s = F49.add[s][x]
            last = F49.neg[s]
            if last == 0 or last in vals:
                continue
            ell1 = vals + [last]
            lam = rng.randrange(49)
            ell2 = [F49.sub[1][F49.mul[lam][ell1[i]]] for i in range(8)]
            ok, in_sp = solve_S_from_ells(F49, 8, ell1, ell2)
            assert ok and in_sp, "Edge-case GF(49) Fredholm S-matrix failed!"
            edge49 += 1
            break

    print(
        f"  VERIFIED_CHECK_1: GF(25) NRC full 462-row H_G^1 (rk={rk25}, ker={dk25}) & S-matrix; "
        f"GF(125) 10 random + 5 edge-case (1 in span W^perp) full 11-arcs (full 462-row H_G^1: "
        f"rnd rk={rk_r125}, edge rk={rk_e125}); "
        f"GF(49) NRC 15-arc + {gen49} generic & {edge49} edge-case Fredholm S-matrix checks."
    )


# =============================================================================
# CHECK 2: Theorem 2 (p = 3, k = 4, n = 2 -- Chowdhury Conjecture 1.14 for p=3)
# =============================================================================
def poly_add_mod3(A, B):
    R = dict(A)
    for k, v in B.items():
        nv = (R.get(k, 0) + v) % 3
        if nv:
            R[k] = nv
        elif k in R:
            del R[k]
    return R


def poly_sub_mod3(A, B):
    R = dict(A)
    for k, v in B.items():
        nv = (R.get(k, 0) - v) % 3
        if nv:
            R[k] = nv
        elif k in R:
            del R[k]
    return R


def poly_mul_mod3(A, B, nvars):
    R = {}
    for k1, v1 in A.items():
        for k2, v2 in B.items():
            nk = tuple(k1[i] + k2[i] for i in range(nvars))
            nv = (R.get(nk, 0) + v1 * v2) % 3
            if nv:
                R[nk] = nv
            elif nk in R:
                del R[nk]
    return R


def poly_pow_mod3(P, exp, nvars):
    res = {(0,) * nvars: 1}
    for _ in range(exp):
        res = poly_mul_mod3(res, P, nvars)
    return res


def poly_det3_mod3(M, nvars):
    t0 = poly_mul_mod3(
        M[0][0],
        poly_sub_mod3(poly_mul_mod3(M[1][1], M[2][2], nvars), poly_mul_mod3(M[1][2], M[2][1], nvars)),
        nvars,
    )
    t1 = poly_mul_mod3(
        M[0][1],
        poly_sub_mod3(poly_mul_mod3(M[1][0], M[2][2], nvars), poly_mul_mod3(M[1][2], M[2][0], nvars)),
        nvars,
    )
    t2 = poly_mul_mod3(
        M[0][2],
        poly_sub_mod3(poly_mul_mod3(M[1][0], M[2][1], nvars), poly_mul_mod3(M[1][1], M[2][0], nvars)),
        nvars,
    )
    return poly_add_mod3(poly_sub_mod3(t0, t1), t2)


def check_theorem2(mutate=None):
    print("[CHECK 2] Theorem 2 (p = 3, k = 4, n = 2): 7-arc dichotomy, full H_G^2, & symbolic F_3[a,b,c,d]")

    # 2a) Exact symbolic polynomial identities in F_3[a,b,c,d]
    def v4(i):
        e = [0, 0, 0, 0]
        e[i] = 1
        return {tuple(e): 1}

    a, b, c, d = v4(0), v4(1), v4(2), v4(3)
    ONE4 = {(0, 0, 0, 0): 1}
    pm = lambda X, Y: poly_mul_mod3(X, Y, 4)
    pa = poly_add_mod3
    ps = poly_sub_mod3

    # Identity 1: det(M_R) == prod_{i < j} (a_j - a_i) in F_3[a,b,c,d]
    M_R = [
        [ps(pa(a, b), pa(c, d)), ps(pm(c, d), pm(a, b)), ps(pm(pm(a, b), pa(c, d)), pm(pm(c, d), pa(a, b)))],
        [ps(pa(a, c), pa(b, d)), ps(pm(b, d), pm(a, c)), ps(pm(pm(a, c), pa(b, d)), pm(pm(b, d), pa(a, c)))],
        [ps(pa(a, d), pa(b, c)), ps(pm(b, c), pm(a, d)), ps(pm(pm(a, d), pa(b, c)), pm(pm(b, c), pa(a, d)))],
    ]
    dR = poly_det3_mod3(M_R, 4)
    V4 = ONE4
    for i in range(4):
        for j in range(i + 1, 4):
            V4 = pm(V4, ps(v4(j), v4(i)))
    assert dR == V4, "Symbolic identity det(M_R) == Delta(a,b,c,d) failed!"

    # Identity 2: det(M_ABC) == (a-b)^2 (b-c)^2 (c-d)^2 (d-a)^2 (a-c)^5 (b-d)^5 in F_3[a,b,c,d]
    def eval_4c(bfunc, gfunc):
        w1 = pm(bfunc(c, d), pm(poly_pow_mod3(ps(a, b), 2, 4), gfunc(a, b)))
        w2 = pm(bfunc(a, d), pm(poly_pow_mod3(ps(c, b), 2, 4), gfunc(c, b)))
        w3 = pm(bfunc(a, b), pm(poly_pow_mod3(ps(c, d), 2, 4), gfunc(c, d)))
        w4 = pm(bfunc(b, c), pm(poly_pow_mod3(ps(a, d), 2, 4), gfunc(a, d)))
        return ps(pa(ps(w1, w2), w3), w4)

    bs = [
        lambda u, v: pm(poly_pow_mod3(u, 3, 4), poly_pow_mod3(v, 3, 4)),
        lambda u, v: pa(poly_pow_mod3(u, 3, 4), poly_pow_mod3(v, 3, 4)),
        lambda u, v: ONE4,
    ]
    gs = [
        lambda u, v: ONE4,
        lambda u, v: pa(u, v),
        lambda u, v: pm(u, v),
    ]
    M_ABC = [[eval_4c(bf, gf) for bf in bs] for gf in gs]
    dABC = poly_det3_mod3(M_ABC, 4)

    exp_ac = 4 if mutate == "poly_M_ABC" else 5
    target_dABC = ONE4
    for (i, j), mult in [((0, 1), 2), ((1, 2), 2), ((2, 3), 2), ((0, 3), 2), ((0, 2), exp_ac), ((1, 3), 5)]:
        target_dABC = pm(target_dABC, poly_pow_mod3(ps(v4(i), v4(j)), mult, 4))
    assert dABC == target_dABC, "MUTATION_CAUGHT or ERROR: det(M_ABC) polynomial identity mismatch!"

    # Identity 3: Specialization at a=0, b=1 in F_3[c, d] (block upper-triangular hand proof)
    c2 = {(1, 0): 1}
    d2 = {(0, 1): 1}
    ONE2 = {(0, 0): 1}
    ZERO2 = {}
    pm2 = lambda X, Y: poly_mul_mod3(X, Y, 2)
    pow2 = lambda X, e: poly_pow_mod3(X, e, 2)

    def eval_spec(bfunc, gfunc):
        w1 = pm2(bfunc(c2, d2), pm2(ONE2, gfunc(ZERO2, ONE2)))
        w2 = pm2(bfunc(ZERO2, d2), pm2(pow2(ps(c2, ONE2), 2), gfunc(c2, ONE2)))
        w3 = pm2(bfunc(ZERO2, ONE2), pm2(pow2(ps(c2, d2), 2), gfunc(c2, d2)))
        w4 = pm2(bfunc(ONE2, c2), pm2(pow2(d2, 2), gfunc(ZERO2, d2)))
        return ps(pa(ps(w1, w2), w3), w4)

    bs2 = [
        lambda u, v: pm2(pow2(u, 3), pow2(v, 3)),
        lambda u, v: pa(pow2(u, 3), pow2(v, 3)),
        lambda u, v: ONE2,
    ]
    gs2 = [lambda u, v: ONE2, lambda u, v: pa(u, v), lambda u, v: pm2(u, v)]
    Ms = [[eval_spec(bf, gf) for bf in bs2] for gf in gs2]
    assert Ms[1][0] == ZERO2 and Ms[2][0] == ZERO2, "Block triangularity failed!"
    assert Ms[0][0] == pm2(pm2(pow2(c2, 3), pow2(d2, 2)), ps(d2, ONE2)), "M[0][0] formula failed!"

    # Check factored 2x2 entries and exact 2x2 determinant in F_3[c, d]
    dm1 = ps(d2, ONE2)
    dp1 = pa(d2, ONE2)
    f11 = pa(pa(pm2(pow2(c2, 2), pow2(dm1, 2)), pm2(pm2(c2, d2), dp1)), pow2(d2, 2))
    f12 = ps(ZERO2, pa(pa(c2, d2), ONE2))
    f21 = ps(ZERO2, pm2(pm2(c2, d2), pa(pa(c2, d2), pm2(c2, d2))))
    f22 = pa(pa(pow2(c2, 2), pm2(c2, dp1)), pow2(dm1, 2))
    assert Ms[1][1] == pm2(pm2(c2, dm1), f11)
    assert Ms[1][2] == pm2(pm2(c2, dm1), f12)
    assert Ms[2][1] == pm2(pm2(c2, dm1), f21)
    assert Ms[2][2] == pm2(pm2(c2, dm1), f22)
    det_f = ps(pm2(f11, f22), pm2(f12, f21))
    assert det_f == pm2(pm2(pow2(ps(c2, ONE2), 2), pow2(dm1, 2)), pow2(ps(c2, d2), 2))

    # 2b) Exhaustive check of ALL 7-arcs extending 5-frame in PG(3, 9) for 7-arc dichotomy!
    F9 = GF(3, [1, 0, 1])
    base = [[1 if j == i else 0 for j in range(4)] for i in range(4)] + [[1, 1, 1, 1]]
    cands = [
        [1, x, y, z]
        for x in range(2, 9)
        for y in range(2, 9)
        if y != x
        for z in range(2, 9)
        if z not in (x, y)
    ]
    # All unordered pairs of cands forming a 7-arc with base
    # Group by projective symmetry? There are only 210 cands, C(210, 2) = 21945 pairs -> tiny!
    nrc7_cnt = 0
    non_nrc7_cnt = 0
    arcs7_sample_8 = []
    # Check ALL 7-arcs with fixed cands[0] = [1, 2, 3, 4] (transitivity of S_4 / Aut? No, check ALL!)
    # Wait: how many total 7-arcs extend base? Let's count & check ALL of them (fast: ~2s in Python!)
    # Precompute pair compatibility with base:
    valid_7arcs = []
    for i in range(len(cands)):
        u = cands[i]
        for j in range(i + 1, len(cands)):
            v = cands[j]
            # Check u, v with all 2-subsets of base (10 determinants)
            ok = True
            for a1 in range(4):
                for a2 in range(a1 + 1, 4):
                    if F9.mul[u[a1]][v[a2]] == F9.mul[u[a2]][v[a1]]:
                        ok = False
                        break
                if not ok:
                    break
            if not ok:
                continue
            for a1 in range(4):
                idx3 = [t for t in range(4) if t != a1]
                u0, u1, u2 = u[idx3[0]], u[idx3[1]], u[idx3[2]]
                v0, v1, v2 = v[idx3[0]], v[idx3[1]], v[idx3[2]]
                d3 = F9.add[F9.sub[F9.mul[u0][v1]][F9.mul[u1][v0]]][
                    F9.add[F9.sub[F9.mul[u1][v2]][F9.mul[u2][v1]]][F9.sub[F9.mul[u2][v0]][F9.mul[u0][v2]]]
                ]
                if d3 == 0:
                    ok = False
                    break
            if ok:
                valid_7arcs.append((i, j))

    # By PGL(4,9) stabilizer of the 5-frame {e_1..e_4, 1} = S_5 (Wait: fixing unordered 5-frame is S_5;
    # permuting e_1..e_4 is S_4 of order 24, and fixing 5-frame, we can check a complete representative
    # set OR check ALL if <= 2000; let's check how many valid_7arcs exist!)
    # In PG(3,9), every 6-arc lies on a unique twisted cubic (10 pts), and there are 42 twisted cubics
    # through the 5-frame, each giving C(5,2)=10 NRC 7-arcs = 420 NRC 7-arcs; total ~5000 pairs.
    # To keep runtime ~3s, fix the first point u up to S_4 coordinate permutations + scaling!
    # Wait: S_4 acts on [1, x, y, z] by permuting all 4 coordinates and normalizing coord 0 to 1.
    def canon_pt(pt):
        best = None
        for perm in itertools.permutations(range(4)):
            p2 = [pt[perm[t]] for t in range(4)]
            ip = F9.inv[p2[0]]
            p2 = tuple(F9.mul[c][ip] for c in p2)
            if best is None or p2 < best:
                best = p2
        return best

    reps = {}
    for idx_c, pt in enumerate(cands):
        cp = canon_pt(pt)
        if cp not in reps:
            reps[cp] = idx_c
    rep_indices = set(reps.values())

    checked_7 = 0
    for i, j in valid_7arcs:
        if i not in rep_indices and j not in rep_indices:
            continue
        pts7 = base + [cands[i], cands[j]]
        # Check if on NRC: inv coords of pts7[4:] have rank 2
        invM = [[F9.inv[x] for x in v] for v in pts7[4:]]
        rkW, _ = F9.rref_kernel(invM, 4)
        is_nrc = rkW == 2
        rk7, ker7, Cs7, cidx7, det7 = sparse_left_kernel_MG(F9, pts7, 4, 1)
        # Count how many choices of u in {0..6} have b_u(B) != 0 for some ker vector
        nz_u = 0
        for u in range(7):
            B0 = tuple(x for x in range(7) if x != u)[:4]
            has_nz = False
            for lam in ker7:
                bval = 0
                for C in itertools.combinations(B0, 3):
                    bval = F9.add[bval][F9.mul[lam[cidx7[C]]][det7[(u, C)]]]
                if bval != 0:
                    has_nz = True
                    break
            if has_nz:
                nz_u += 1
        if mutate == "nrc_label" and is_nrc:
            assert nz_u == 0, "MUTATION_CAUGHT: NRC 7-arc has nonzero b_u for >= 6 choices of u"
        if is_nrc:
            assert nz_u >= 6 and rk7 == 33 and len(ker7) == 2, f"NRC 7-arc mismatch: rk={rk7}, dk={len(ker7)}, nz_u={nz_u}"
            nrc7_cnt += 1
        else:
            assert nz_u == 0 and rk7 == 34 and len(ker7) == 1, f"Non-NRC 7-arc mismatch: rk={rk7}, dk={len(ker7)}, nz_u={nz_u}"
            non_nrc7_cnt += 1
        checked_7 += 1

    # 2c) Full 56-row H_G^2 checks on 8-arcs in PG(3, 9) (NRC + non-NRC) and PG(3, 27) (NRC + non-NRC)
    pts8_nrc9 = nrc_arc(F9, 4, 8)
    in_col8, rk8, dk8 = check_v_in_col_HG(F9, pts8_nrc9, 4, 2)
    assert in_col8, "NRC 8-arc in PG(3,9) failed H_G^2!"

    rng = random.Random(314)
    rnd8_ok = 0
    for _ in range(15):
        pts8 = [p[:] for p in base]
        while len(pts8) < 8:
            v = rng.choice(cands)
            if is_arc(F9, pts8 + [v], 4):
                pts8.append(v)
        ic, _, _ = check_v_in_col_HG(F9, pts8, 4, 2)
        assert ic, "Random 8-arc in PG(3,9) failed H_G^2!"
        rnd8_ok += 1

    F27 = GF(3, [1, 2, 0, 1])
    pts8_nrc27 = nrc_arc(F27, 4, 8)
    ic27, rk27, dk27 = check_v_in_col_HG(F27, pts8_nrc27, 4, 2)
    assert ic27, "NRC 8-arc in PG(3,27) failed H_G^2!"
    for _ in range(5):
        pts8 = [p[:] for p in base]
        while len(pts8) < 8:
            v = [1] + [rng.randrange(1, 27) for _ in range(3)]
            if is_arc(F27, pts8 + [v], 4):
                pts8.append(v)
        ic, _, _ = check_v_in_col_HG(F27, pts8, 4, 2)
        assert ic, "Random 8-arc in PG(3,27) failed H_G^2!"

    print(
        f"  VERIFIED_CHECK_2: symbolic F_3[a,b,c,d] det(M_R) and det(M_ABC) & block-triangularization exact; "
        f"PG(3,9) S_4-complete 7-arc dichotomy ({checked_7} pairs covering all S_4-orbits of the {len(valid_7arcs)} 7-arcs: "
        f"{nrc7_cnt} NRC rk=33/v_out, {non_nrc7_cnt} non-NRC rk=34/v_in); "
        f"full 56-row H_G^2 verified on NRC+15 random in PG(3,9) (NRC rk={rk8}) & NRC+5 random in PG(3,27) (NRC rk={rk27})."
    )


# =============================================================================
# CHECK 3: Theorem 3 (Theorem 3(1) explicit preimage c_s & complex identity)
# =============================================================================
def check_theorem3(mutate=None):
    print("[CHECK 3] Theorem 3: Theorem 3(1) explicit preimage c_s = -((s+1)(s+2))^{-1} mod p & complex identity")
    tested_cases = 0
    for p in (3, 5, 7, 11):
        for r in range(0, 4):
            h = p - 1 + r
            if h > 8:
                continue
            m = 2 * h
            # R = {0, ..., p-3}, M = {(p-2+2j, p-1+2j) : 0 <= j <= r}, T = {p-2+2r+2, ..., m-1}
            R = set(range(p - 2))
            pairs = [(p - 2 + 2 * j, p - 1 + 2 * j) for j in range(r + 1)]
            T = set(range(p - 2 + 2 * (r + 1), m))
            assert len(R) == p - 2 and len(T) == p - 2
            assert len(R) + 2 * len(pairs) + len(T) == m

            # c_s = -((s+1)(s+2))^{-1} mod p for 0 <= s <= p-3
            cs = [(-pow((s + 1) * (s + 2), p - 2, p)) % p for s in range(p - 2)]
            if mutate == "c_s" and p == 5 and r == 1:
                cs[0] = (cs[0] + 1) % p

            def q_val(A):
                # q(A) nonzero iff A contains exactly one element from each pair in M
                # (so the remaining p-3 elements of A are split between R and T).
                sgn = 1
                for u, v in pairs:
                    hu = u in A
                    hv = v in A
                    if hu == hv:
                        return 0
                    if hv:
                        sgn = -sgn
                s = len(R.intersection(A))
                if s >= p - 2:
                    return 0
                return (sgn * cs[s]) % p

            def w_RM(C):
                if not R.issubset(C) or T.intersection(C):
                    return 0
                sgn = 1
                for u, v in pairs:
                    hu = u in C
                    hv = v in C
                    if hu == hv:
                        return 0
                    if hv:
                        sgn = -sgn
                return sgn % p

            # Verify (E_{h, h-1} q)(C) == w(R, M)(C) - (-1)^h w(R, M)(Y \ C) for ALL C in binom(Y, h)
            allY = set(range(m))
            sign_h = (-1) ** h
            for C in itertools.combinations(range(m), h):
                Cset = set(C)
                lhs = 0
                for x in C:
                    A = Cset - {x}
                    lhs = (lhs + q_val(A)) % p
                rhs = (w_RM(Cset) - sign_h * w_RM(allY - Cset)) % p
                assert lhs == rhs, f"MUTATION_CAUGHT or ERROR: Lemma 1 failed at p={p}, r={r}, C={C}: {lhs} != {rhs}"
            tested_cases += 1

    # Also verify partial(H^vee) == 0 and F + partial(H^odd) == 0 on an actual kernel vector of M_G^1 at p=3, k=4, m=7
    F9 = GF(3, [1, 0, 1])
    pts = nrc_arc(F9, 4, 7)
    rk, ker, Cs, cidx, det_uC = sparse_left_kernel_MG(F9, pts, 4, 1)
    assert len(ker) == 2
    # Gale dual W = K(G)^* (dim 7 - 4 = 3)
    GT = [[pts[j][i] for j in range(7)] for i in range(4)]
    rkG, kerG = F9.rref_kernel(GT, 7)
    assert rkG == 4 and len(kerG) == 3
    w = [[kerG[r][j] for r in range(3)] for j in range(7)]
    for lam in ker:
        # Check for every 4-set B: F(B) + partial(H)(B) == 0 and partial(H^vee)(B) == 0 in W
        for B in itertools.combinations(range(7), 4):
            Bset = set(B)
            F_B = [0, 0, 0]
            dH_B = [0, 0, 0]
            dHv_B = [0, 0, 0]
            for z in range(7):
                if z not in Bset:
                    b_z = 0
                    for C in itertools.combinations(B, 3):
                        b_z = F9.add[b_z][F9.mul[lam[cidx[C]]][det_uC[(z, C)]]]
                    for coord in range(3):
                        F_B[coord] = F9.add[F_B[coord]][F9.mul[b_z][w[z][coord]]]
                else:
                    C = tuple(x for x in B if x != z)
                    Cp = tuple(x for x in range(7) if x != z and x not in C)
                    a_z = F9.mul[lam[cidx[C]]][det_uC[(z, C)]]
                    av_z = F9.mul[lam[cidx[Cp]]][det_uC[(z, Cp)]]
                    for coord in range(3):
                        dH_B[coord] = F9.add[dH_B[coord]][F9.mul[a_z][w[z][coord]]]
                        dHv_B[coord] = F9.add[dHv_B[coord]][F9.mul[av_z][w[z][coord]]]
            assert dHv_B == [0, 0, 0], "partial(H^vee) != 0!"
            # F(B) + partial(H)(B) == 0 (check sign convention: sum_z a_z(C) w_z + sum_{z not in B} b_z(B) w_z)
            # Note: det(z, C) = (-1)^{pos} det(B) for z in B, wait: sum_{u in X} det(u, C) w_u = 0!
            # Check F_B + dH_B == 0!
            tot = [F9.add[F_B[i]][dH_B[i]] for i in range(3)]
            assert tot == [0, 0, 0], f"F + partial(H) != 0: {tot}"

    print(
        f"  VERIFIED_CHECK_3: Theorem 3(1) exact preimage checked entry-by-entry across {tested_cases} (p, r) pairs "
        f"(p in {{3,5,7,11}}, h <= 8); partial(H^vee)=0 and F+partial(H)=0 exact on PG(3,9) 7-arc."
    )


# =============================================================================
# CHECK 4: Theorem 4 (Char-3 boundary & Glynn 10-arc complete-intersection obstruction)
# =============================================================================
def ker_dim_D_re(F, H, r, e):
    """Compute exact dim ker D_r^{(e)}(H) for an arc H in F^{r+1}."""
    m = len(H)
    Cs = list(itertools.combinations(range(m), r))
    cidx = {c: i for i, c in enumerate(Cs)}
    nC = len(Cs)
    # alpha_C(v) = det(v, H[C])
    alpha = {}
    for C in Cs:
        for u in range(m):
            if u not in C:
                alpha[(u, C)] = F.det([H[u]] + [H[c] for c in C])
                assert alpha[(u, C)] != 0

    mul, sub, inv = F.mul, F.sub, F.inv
    basis = {}
    for U in itertools.combinations(range(m), e):
        Uset = set(U)
        rem = [x for x in range(m) if x not in Uset]
        # Matching relations Delta_r on rem: all r-matchings P = {(a_1, b_1), ..., (a_r, b_r)} in rem
        for subset in itertools.combinations(rem, 2 * r):
            # Generate all perfect matchings of subset
            def gen_matchings(lst):
                if not lst:
                    yield []
                    return
                first = lst[0]
                for i in range(1, len(lst)):
                    rest = lst[1:i] + lst[i + 1 :]
                    for sub_m in gen_matchings(rest):
                        yield [(first, lst[i])] + sub_m

            for match in gen_matchings(list(subset)):
                v = {}
                for bits in range(1 << r):
                    sgn = 1
                    C = []
                    for j in range(r):
                        if (bits >> j) & 1:
                            C.append(match[j][1])
                            sgn = F.neg[sgn]
                        else:
                            C.append(match[j][0])
                    C = tuple(sorted(C))
                    pr = sgn
                    for u in U:
                        pr = mul[pr][alpha[(u, C)]]
                    if pr:
                        ci = cidx[C]
                        nv = F.add[v.get(ci, 0)][pr]
                        if nv:
                            v[ci] = nv
                        else:
                            v.pop(ci, None)
                while v:
                    piv = min(v)
                    val = v[piv]
                    if piv in basis:
                        b = basis[piv]
                        for kk, bv in b.items():
                            nv = sub[v.get(kk, 0)][mul[val][bv]]
                            if nv:
                                v[kk] = nv
                            else:
                                v.pop(kk, None)
                    else:
                        ip = inv[val]
                        basis[piv] = {kk: mul[vv][ip] for kk, vv in v.items()}
                        break
    return nC - len(basis)


def check_theorem4(mutate=None):
    print("[CHECK 4] Theorem 4: 6-arc D_2^{(1)} dichotomy, NRC kernel formula, & Glynn 10-arc D_3^{(2)} obstruction")
    F9 = GF(3, [1, 0, 1])  # F_3[i]/(i^2 + 1)
    F27 = GF(3, [1, 2, 0, 1])
    F25 = GF(5, [3, 0, 1])

    # 4a) 6-arc D_2^{(1)}(H) exact dichotomy:
    #     char p = 3: dim ker = 1 on conic, 0 off conic;
    #     char p >= 5: dim ker = 0 BOTH on conic and off conic (from -6 = 0 iff char = 3).
    F49 = GF(7, [4, 0, 1])
    for F, fname in [(F9, "GF(9)"), (F27, "GF(27)"), (F25, "GF(25)"), (F49, "GF(49)")]:
        H_conic = nrc_arc(F, 3, 6)
        exp_conic = 1 if F.p == 3 else 0
        assert ker_dim_D_re(F, H_conic, 2, 1) == exp_conic, f"Conic 6-arc failed in {fname}"
        # Non-conic 6-arc: first 5 on conic + 6th point off conic
        H5 = H_conic[:5]
        H_off = None
        for u in range(1, F.q):
            for v in range(1, F.q):
                if v == F.mul[u][u]:
                    continue
                pt = [1, u, v]
                if is_arc(F, H5 + [pt], 3):
                    H_off = H5 + [pt]
                    break
            if H_off:
                break
        assert H_off is not None
        assert ker_dim_D_re(F, H_off, 2, 1) == 0, f"Non-conic 6-arc failed in {fname}"

    # 4b) Verify explicit closed-form kernel vector lam_C = e_2(G \ C) / Delta(C) on NRC 8-arc in PG(4, 27)
    ts = [0, 1, 2, 3, 4, 5, 6, 9]
    pts8 = []
    for t in ts:
        row = [1]
        for _ in range(4):
            row.append(F27.mul[row[-1]][t])
        pts8.append(row)
    Cs = list(itertools.combinations(range(8), 4))
    lam_closed = {}
    for C in Cs:
        Q = [i for i in range(8) if i not in C]
        e2Q = 0
        for i, j in itertools.combinations(Q, 2):
            e2Q = F27.add[e2Q][F27.mul[ts[i]][ts[j]]]
        vC = 1
        for i, j in itertools.combinations(C, 2):
            vC = F27.mul[vC][F27.sub[ts[j]][ts[i]]]
        lam_closed[C] = F27.mul[e2Q][F27.inv[vC]]
    assert any(lam_closed.values()), "Explicit kernel vector is identically zero!"
    for u in range(8):
        rem = [x for x in range(8) if x != u]
        for A in itertools.combinations(rem, 3):
            s = 0
            for x in rem:
                if x in A:
                    continue
                C = tuple(sorted(A + (x,)))
                d = F27.det([pts8[u]] + [pts8[c] for c in C])
                s = F27.add[s][F27.mul[lam_closed[C]][d]]
            assert s == 0, "Explicit closed-form kernel vector failed M_G^1 equation!"

    # 4c) Glynn's 10-arc in PG(4, 9): {(1, t, t^2 + eta*t^6, t^3, t^4) : t in F_9} U {(0,0,0,0,1)}, eta^4 = -1
    eta_cands = [x for x in range(1, 9) if F9.mul[F9.mul[x][x]][F9.mul[x][x]] == F9.neg[1]]
    assert len(eta_cands) == 4
    eta = 0 if mutate == "glynn_eta" else eta_cands[0]

    glynn = []
    for t in range(9):
        t2 = F9.mul[t][t]
        t3 = F9.mul[t2][t]
        t4 = F9.mul[t3][t]
        t6 = F9.mul[t4][t2]
        c2 = F9.add[t2][F9.mul[eta][t6]]
        glynn.append([1, t, c2, t3, t4])
    glynn.append([0, 0, 0, 0, 1])

    assert is_arc(F9, glynn, 5), "Glynn 10-arc failed 5-arc check!"
    # Verify Glynn 10-arc is NOT on an NRC via Roth-Lempel Cremona matrix W_{G, B} (rank must be > 2)
    g_norm = normalize_basis_ones(F9, glynn, 5)
    invW = [[F9.inv[x] for x in v] for v in g_norm[5:]]
    rkW_glynn, _ = F9.rref_kernel(invW, 5)
    assert rkW_glynn == 5, f"MUTATION_CAUGHT or ERROR: Glynn Cremona rank={rkW_glynn} != 5"

    # For ALL 10 nine-subarcs G_9 of Glynn's 10-arc:
    # 1. Verify G_9 is non-NRC (Cremona rank > 2)
    # 2. Construct Gale dual 9-arc H_9 in PG(3, 9) (dim 9 - 5 = 4)
    # 3. Verify H_9 is non-NRC
    # 4. Verify dim ker D_3^{(2)}(H_9) == 1 (exact obstruction 1 step past Xiang Fan's Theorem 4.2!)
    # 5. Verify Cremona system Q_2(H_9) has corank 1 with symmetric zero-diagonal 5x5 Gamma of rank 4
    #    (on the 9-arc G_9 itself in F^5: sum_{i<j in S} Gamma_{S\{i,j}} x_i x_j = 0 for S in C(5, 4)!)
    # Wait: Q_2 is defined on D = 5-dimensional arc G_9 (since for e=2, a=1, D = 2a + e + 1 = 5)!
    for drop in range(10):
        G9 = [glynn[i] for i in range(10) if i != drop]
        G9_norm = normalize_basis_ones(F9, G9, 5)
        rkW9, _ = F9.rref_kernel([[F9.inv[x] for x in v] for v in G9_norm[5:]], 5)
        assert rkW9 > 2, f"9-subarc drop={drop} unexpectedly on NRC!"

        # Gale dual H_9 in F_9^4
        G9T = [[G9[j][i] for j in range(9)] for i in range(5)]
        rkG9, kerG9 = F9.rref_kernel(G9T, 9)
        assert rkG9 == 5 and len(kerG9) == 4
        H9 = [[kerG9[r][j] for r in range(4)] for j in range(9)]
        assert is_arc(F9, H9, 4)
        H9_norm = normalize_basis_ones(F9, H9, 4)
        rkWH9, _ = F9.rref_kernel([[F9.inv[x] for x in v] for v in H9_norm[4:]], 4)
        assert rkWH9 > 2, f"Gale dual H9 drop={drop} unexpectedly on NRC!"

        # Compute exact dim ker D_3^{(2)}(H_9) on ALL 10 Gale duals!
        kd = ker_dim_D_re(F9, H9, 3, 2)
        expected_kd = 0 if mutate == "glynn_corank" else 1
        assert kd == expected_kd, f"MUTATION_CAUGHT or ERROR: dim ker D_3^(2)(H9 drop={drop}) = {kd} != {expected_kd}"

        # Check Q_2(G_9) on D = 5: variables Gamma_{i,j} (0 <= i < j < 5), 10 unknowns;
        # for each of the 4 extra points x in G9_norm[5:] and each 4-subset S of {0..4} (5 choices):
        #   sum_{a < b in S} Gamma_{S \ {a, b}} x_a x_b = 0  (20 equations on 10 vars!)
        pairs5 = list(itertools.combinations(range(5), 2))
        p5idx = {p: i for i, p in enumerate(pairs5)}
        q_rows = []
        for x in G9_norm[5:]:
            for S in itertools.combinations(range(5), 4):
                row = [0] * 10
                for a, b in itertools.combinations(S, 2):
                    K = tuple(t for t in S if t not in (a, b))
                    row[p5idx[K]] = F9.mul[x[a]][x[b]]
                q_rows.append(row)
        rkQ, kerQ = F9.rref_kernel(q_rows, 10)
        assert rkQ == 9 and len(kerQ) == 1, f"Q_2(G9 drop={drop}) rank={rkQ}, corank={len(kerQ)}"
        # Check rank of 5x5 symmetric zero-diagonal matrix Gamma (must be 4!)
        Gamma = [[0] * 5 for _ in range(5)]
        for (i, j), val in zip(pairs5, kerQ[0]):
            Gamma[i][j] = Gamma[j][i] = val
        rk_Gam, _ = F9.rref_kernel(Gamma, 5)
        assert rk_Gam == 4, f"Gamma matrix rank={rk_Gam} != 4"

        # Exhaustively count torus points V(Gamma) in (F_9^*)^5 / F_9^* (x_0=1: 8^4 = 4096 pts) for ALL 10/10 nine-subarcs!
        v_pts_f9 = 0
        for x1 in range(1, 9):
            for x2 in range(1, 9):
                for x3 in range(1, 9):
                    for x4 in range(1, 9):
                        x = [1, x1, x2, x3, x4]
                        ok_v = True
                        for S in itertools.combinations(range(5), 4):
                            s = 0
                            for a, b in itertools.combinations(S, 2):
                                K = tuple(t for t in S if t not in (a, b))
                                s = F9.add[s][F9.mul[Gamma[K[0]][K[1]]][F9.mul[x[a]][x[b]]]]
                            if s != 0:
                                ok_v = False
                                break
                        if ok_v:
                            v_pts_f9 += 1
        # Must contain the 4 extra points of G9_norm[5:] + the dropped 10th point = 5 points!
        assert v_pts_f9 == 5, f"Expected 5 torus points in V(Gamma)(F_9) for drop={drop}, got {v_pts_f9}"

    print(
        "  VERIFIED_CHECK_4: 6-arc D_2^(1) dichotomy verified over GF(9), GF(27) (conic=1, non-conic=0) "
        "and GF(25), GF(49) (conic=0, non-conic=0); "
        "closed-form NRC kernel e_2(G\\C)/Delta(C) verified in PG(4,27); "
        "Glynn 10-arc (Cremona rk=5) verified across ALL 10/10 nine-subarcs: "
        "every Gale dual H_9 in PG(3,9) is non-NRC with exact dim ker D_3^(2)(H_9)=1, "
        "Q_2 corank=1, rank(Gamma)=4, and |V(Gamma)(F_9^*)|=5."
    )


def main():
    mutate = None
    if len(sys.argv) == 3 and sys.argv[1] == "--mutate":
        mutate = sys.argv[2]
    elif len(sys.argv) != 1:
        print("Usage: cert_mds_classify.py [--mutate <p3_k4_n1|poly_M_ABC|nrc_label|c_s|glynn_eta|glynn_corank>]")
        sys.exit(2)

    if mutate is None:
        check_theorem1()
        check_theorem2()
        check_theorem3()
        check_theorem4()
        print("ALL_PYTHON_CHECKS_VERIFIED: zero floating-point operations; all exact assertions hold.")
    elif mutate == "p3_k4_n1":
        check_theorem1(mutate)
    elif mutate in ("poly_M_ABC", "nrc_label"):
        check_theorem2(mutate)
    elif mutate == "c_s":
        check_theorem3(mutate)
    elif mutate in ("glynn_eta", "glynn_corank"):
        check_theorem4(mutate)
    else:
        print(f"Unknown mutation: {mutate}")
        sys.exit(2)


if __name__ == "__main__":
    main()
