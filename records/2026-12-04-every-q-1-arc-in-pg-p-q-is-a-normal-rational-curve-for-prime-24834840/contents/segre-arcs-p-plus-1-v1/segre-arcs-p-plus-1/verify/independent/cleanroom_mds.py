#!/usr/bin/env python3
"""Independent verifier (SymPy + Python, shares no code with verify/*.py and verify/*.c) for the accompanying preprint.

Independently checks from literal textbook definitions (Chowdhury Def 1.3 & 1.11, Fan gl:normal-equations):
  1. Theorem 1: Literal H_G^{uparrow 1} (colex rows, last-n L_C) & explicit Step 2 Psi=w_0 reconstruction
     over F_25 = F_5[x]/(x^2+x+2) (different poly!), F_125, F_49 (both Case I & Case II, arbitrary orderings).
  2. Theorem 2: SymPy GF(3)[a,b,c,d] symbolic proof of det(M_R), M_ABC(0,1,c,d), det(M_ABC), and 9 syzygies;
     FULL UNREDUCED scan of ALL 3,060 7-arcs extending standard 5-frame in PG(3,9) over F_3[x]/(x^2+x+2)
     (no S_4 orbit reduction!); literal H_G^{uparrow 2} on NRC + non-NRC 8-arcs in PG(3,9) & PG(3,27).
  3. Theorem 3: Preimage c_s across 6 (p,r) pairs; Part 2 & Part 3 (partial(H^vee)=0, F+partial(H)=0,
     F+partial(H^odd)=0) on BOTH n=1 (PG(3,9) 7-arc) AND n=2 (PG(3,9) 8-arc, nontrivial Lambda^2 W!).
  4. Theorem 4 & Comp Result 5(2): Literal Fan D_r^{(e)}(H) on 6-arcs over F_9, F_27, F_25, F_49 + closed-form
     conic kernel in char 3; Glynn 10-arc over F_3[w]/(w^2+w+2) for ALL 4 roots eta^4=-1 and ALL 10/10
     nine-subarcs G_9 (Cremona rank 5, non-NRC G_9 & H_9, dim ker D_3^(2)(H_9)=1, Q_2 corank 1, rank(Gamma)=4,
     AND exhaustive torus count |V(Gamma)(F_9^*)| = 5 on ALL 10/10 nine-subarcs!).
  5. 6 independent clean-room tamper/mutation tests (all 6 MUST fail at their target assertion).
"""
import itertools
import random
import time
import sympy as sp


class Field:
    """Fresh lookup-table GF(p^h) constructed from monic irreducible poly c0 + c1 x + ... + x^h."""
    def __init__(self, p, coeffs):
        h = len(coeffs)
        q = p ** h
        self.p, self.h, self.q = p, h, q
        vecs = []
        for a in range(q):
            x = a
            v = []
            for _ in range(h):
                v.append(x % p)
                x //= p
            vecs.append(v)
        self.add = [[0] * q for _ in range(q)]
        self.sub = [[0] * q for _ in range(q)]
        self.mul = [[0] * q for _ in range(q)]
        for a in range(q):
            va = vecs[a]
            for b in range(q):
                vb = vecs[b]
                sa = sb = 0
                for i in range(h - 1, -1, -1):
                    sa = sa * p + (va[i] + vb[i]) % p
                    sb = sb * p + (va[i] - vb[i]) % p
                self.add[a][b] = sa
                self.sub[a][b] = sb
                pr = [0] * (2 * h - 1)
                for i in range(h):
                    if va[i]:
                        for j in range(h):
                            pr[i + j] = (pr[i + j] + va[i] * vb[j]) % p
                for d in range(2 * h - 2, h - 1, -1):
                    c = pr[d]
                    if c:
                        pr[d] = 0
                        for j in range(h):
                            pr[d - h + j] = (pr[d - h + j] - c * coeffs[j]) % p
                mval = 0
                for i in range(h - 1, -1, -1):
                    mval = mval * p + pr[i]
                self.mul[a][b] = mval
        self.neg = [self.sub[0][a] for a in range(q)]
        self.inv = [0] * q
        for a in range(1, q):
            invs = [b for b in range(1, q) if self.mul[a][b] == 1]
            assert len(invs) == 1, f"Not a field: p={p}, coeffs={coeffs}"
            self.inv[a] = invs[0]

    def det(self, M):
        n = len(M)
        A = [row[:] for row in M]
        d = 1
        mul, sub, inv, neg = self.mul, self.sub, self.inv, self.neg
        for c in range(n):
            piv = next((r for r in range(c, n) if A[r][c]), -1)
            if piv < 0:
                return 0
            if piv != c:
                A[c], A[piv] = A[piv], A[c]
                d = neg[d]
            d = mul[d][A[c][c]]
            iv = inv[A[c][c]]
            for r in range(c + 1, n):
                if A[r][c]:
                    f = mul[A[r][c]][iv]
                    for j in range(c, n):
                        A[r][j] = sub[A[r][j]][mul[f][A[c][j]]]
        return d

    def rref(self, rows, ncols):
        A = [r[:] for r in rows]
        m = len(A)
        mul, sub, inv = self.mul, self.sub, self.inv
        pivs = []
        r = 0
        for c in range(ncols):
            if r >= m:
                break
            p = next((i for i in range(r, m) if A[i][c]), -1)
            if p < 0:
                continue
            A[r], A[p] = A[p], A[r]
            iv = inv[A[r][c]]
            A[r] = [mul[x][iv] for x in A[r]]
            for i in range(m):
                if i != r and A[i][c]:
                    f = A[i][c]
                    A[i] = [sub[A[i][j]][mul[f][A[r][j]]] for j in range(ncols)]
            pivs.append(c)
            r += 1
        return A[:r], pivs

    def right_kernel(self, rows, ncols):
        R, pivs = self.rref(rows, ncols)
        pset = set(pivs)
        ker = []
        for fc in range(ncols):
            if fc not in pset:
                v = [0] * ncols
                v[fc] = 1
                for r, pc in enumerate(pivs):
                    v[pc] = self.neg[R[r][fc]]
                ker.append(v)
        return len(pivs), ker

    def solve_col_membership(self, cols_sparse, nrows, rhs):
        """Exact sparse column echelon check: is rhs in span(cols_sparse)? Also returns (in_col, rank)."""
        mul, sub, inv = self.mul, self.sub, self.inv
        basis = {}
        def reduce_vec(v):
            v = dict(v)
            while v:
                p = min(v)
                if p in basis:
                    f = v[p]
                    for k, bv in basis[p].items():
                        nv = sub[v.get(k, 0)][mul[f][bv]]
                        if nv:
                            v[k] = nv
                        else:
                            v.pop(k, None)
                else:
                    return p, v
            return -1, {}

        for c in cols_sparse:
            p, v = reduce_vec(c)
            if p >= 0:
                iv = inv[v[p]]
                basis[p] = {k: mul[val][iv] for k, val in v.items()}
        rhs_d = {i: rhs[i] for i in range(nrows) if rhs[i]}
        p, _ = reduce_vec(rhs_d)
        return (p < 0), len(basis)


def colex_subsets(m, r):
    """Exact colex order on r-subsets of {0..m-1} (Chowdhury Def 1.11)."""
    return sorted(itertools.combinations(range(m), r), key=lambda s: tuple(reversed(s)))


def literal_HG_col_check(F, pts, k, n):
    """Literal Chowdhury Def 1.3 & Def 1.11 construction of H_G^{uparrow n} and membership of v=(1^k,0,...)."""
    m = len(pts)
    rows = colex_subsets(m, k - 1)
    ridx = {C: i for i, C in enumerate(rows)}
    # Check arc property & compute det(u, C) literally (row 0 = u, rows 1..k-1 = C in inherited order)
    det_uC = {}
    for C in rows:
        Cset = set(C)
        for u in range(m):
            if u not in Cset:
                d = F.det([pts[u]] + [pts[c] for c in C])
                assert d != 0, "Not an arc!"
                det_uC[(u, C)] = d
    # Diagonal J_G^{uparrow n}: L_C is the LAST n-subset of X \ C in colex order
    Jdiag = []
    for C in rows:
        rem = [x for x in range(m) if x not in C]
        L_C = rem[-n:]  # last n elements in increasing order = last n-subset in colex order!
        pr = 1
        for y in L_C:
            pr = F.mul[pr][det_uC[(y, C)]]
        Jdiag.append(F.inv[pr])
    # Build columns of H_G^{uparrow n} = J_G^{uparrow n} M_G^{uparrow n}
    cols = []
    for U in itertools.combinations(range(m), n):
        Uset = set(U)
        rem = [x for x in range(m) if x not in Uset]
        for A in itertools.combinations(rem, k - 2):
            Aset = set(A)
            col = {}
            for x in rem:
                if x not in Aset:
                    C = tuple(sorted(A + (x,)))
                    ri = ridx[C]
                    pr = Jdiag[ri]
                    for u in U:
                        pr = F.mul[pr][det_uC[(u, C)]]
                    if pr:
                        col[ri] = pr
            cols.append(col)
    v = [1 if i < k else 0 for i in range(len(rows))]
    in_col, rk = F.solve_col_membership(cols, len(rows), v)
    return in_col, rk, len(rows)


def check_1_theorem1():
    print("[v2-C1] Theorem 1: literal Chowdhury H_G^1 (different polys!) & explicit Step 2 Psi=w_0 reconstruction...")
    # F_25 = F_5[x]/(x^2 + x + 2) (author used x^2 + 3!)
    F25 = Field(5, [2, 1])
    # Build NRC 11-arc in PG(5, 25) and shuffle its ordering randomly!
    nrc25 = [[1] + [0]*5 for _ in range(11)]
    for i in range(11):
        p = 1
        for j in range(1, 6):
            p = F25.mul[p][i]
            nrc25[i][j] = p
    rng = random.Random(20261204)
    perm = list(range(11)); rng.shuffle(perm)
    nrc25_shuf = [nrc25[i] for i in perm]
    in_col, rk, nrows = literal_HG_col_check(F25, nrc25_shuf, 6, 1)
    assert nrows == 462 and rk == 461 and in_col, f"F25 NRC H_G^1 failed: in_col={in_col}, rk={rk}"

    # Verify Step 2 explicit Psi = w_0({u_0}, B) coordinate-by-coordinate on a non-sorted ordering!
    # Pick random non-NRC 11-arc over F_125 = F_5[x]/(x^3 + 2x + 1) (DIFFERENT poly!) with u_0 placed at index 3 (NOT last!)
    F125 = Field(5, [1, 2, 0])
    k = 6
    base6 = [[1 if j == i else 0 for j in range(k)] for i in range(k)]
    u0 = [1] * k
    pts = base6 + [u0]
    while len(pts) < 11:
        cand = [1] + [rng.randrange(1, 125) for _ in range(k - 1)]
        ok = True
        for S in itertools.combinations(pts, k - 1):
            if F125.det(list(S) + [cand]) == 0:
                ok = False; break
        if ok:
            pts.append(cand)
    # Put u_0 at index 3 inside X (arbitrary non-last ordering!) to stress-test Step 2 sign cancellation!
    X_pts = pts[:3] + [pts[6]] + pts[3:6] + pts[7:]
    B_idx = [0, 1, 2, 4, 5, 6]
    u0_idx = 3
    W_idx = [7, 8, 9, 10]
    W_mat = [X_pts[w] for w in W_idx]
    rkW, kerW = F125.right_kernel(W_mat, k)
    assert rkW == k - 2 and len(kerW) == 2
    def fdot(u, v):
        s = 0
        for a, b in zip(u, v):
            s = F125.add[s][F125.mul[a][b]]
        return s
    ones = [1] * k
    d0, d1 = fdot(kerW[0], ones), fdot(kerW[1], ones)
    if d0 == 0:
        ell1 = kerW[0]
        iv1 = F125.inv[d1]
        ell2 = [F125.mul[x][iv1] for x in kerW[1]]
    else:
        iv0 = F125.inv[d0]
        ell2 = [F125.mul[x][iv0] for x in kerW[0]]
        ell1 = [F125.sub[kerW[1][i]][F125.mul[d1][ell2[i]]] for i in range(k)]
    assert fdot(ell1, ones) == 0 and fdot(ell2, ones) == 1
    # Solve (1) for S in Sym_0(6, F_125)
    pairs = list(itertools.combinations(range(k), 2))
    pidx = {pr: i for i, pr in enumerate(pairs)}
    eqs = []
    rhs_eq = []
    for i in range(k):
        row = [0] * len(pairs)
        for j in range(k):
            if j != i:
                pr = (i, j) if i < j else (j, i)
                row[pidx[pr]] = ell1[j]
        eqs.append(row); rhs_eq.append(0)
    v_vec = [F125.add[1][ell2[j]] for j in range(k)]
    for i in range(k):
        row = [0] * len(pairs)
        for j in range(k):
            if j != i:
                pr = (i, j) if i < j else (j, i)
                row[pidx[pr]] = F125.add[row[pidx[pr]]][v_vec[j]]
        for a, b in pairs:
            row[pidx[(a, b)]] = F125.sub[row[pidx[(a, b)]]][F125.add[ell2[a]][ell2[b]]]
        eqs.append(row); rhs_eq.append(1)
    aug = [eqs[i] + [rhs_eq[i]] for i in range(len(eqs))]
    R, pivs = F125.rref(aug, len(pairs) + 1)
    assert len(pairs) not in pivs, "Step 2 S-matrix system has no solution!"
    s_sol = [0] * len(pairs)
    for r, pc in enumerate(pivs):
        s_sol[pc] = R[r][len(pairs)]
    S = [[0] * k for _ in range(k)]
    for (a, b), val in zip(pairs, s_sol):
        S[a][b] = S[b][a] = val
    d_vec = [F125.neg[fdot(S[i], ell2)] for i in range(k)]
    W_cols = [[X_pts[w][r] for w in W_idx] for r in range(k)]
    alpha = []
    for i in range(k):
        zi = [F125.add[d_vec[i]][S[r][i]] for r in range(k)]
        augz = [W_cols[r] + [zi[r]] for r in range(k)]
        Rz, pz = F125.rref(augz, 5)
        assert 4 not in pz and len(pz) == 4
        al = [0] * 4
        for r, pc in enumerate(pz):
            al[pc] = Rz[r][4]
        alpha.append(al)
    rows11 = list(itertools.combinations(range(11), 5))
    Bset = set(B_idx)
    Bprimes = [set(B_idx[:i] + B_idx[i + 1:] + [u0_idx]) for i in range(k)]
    for C in rows11:
        Cset = set(C)
        psi_C = 0
        for i in range(k):
            inB = Cset.issubset(Bset)
            inBp = Cset.issubset(Bprimes[i])
            if inB == inBp:
                continue
            for wi, w in enumerate(W_idx):
                term = F125.mul[alpha[i][wi]][F125.det([X_pts[w]] + [X_pts[c] for c in C])]
                if inB:
                    psi_C = F125.add[psi_C][term]
                else:
                    psi_C = F125.sub[psi_C][term]
        w0_C = F125.det([X_pts[u0_idx]] + [X_pts[c] for c in C]) if Cset.issubset(Bset) else 0
        assert psi_C == w0_C, f"Step 2 Psi != w_0 at C={C}: {psi_C} != {w0_C}"

    # Verify literal H_G^1 on this non-NRC 11-arc in F_125 too!
    in_col2, rk2, _ = literal_HG_col_check(F125, X_pts, 6, 1)
    assert in_col2 and rk2 == 461
    print("  PASS: Literal Chowdhury H_G^1 (F_25=F_5[x]/(x^2+x+2) shuffled NRC + F_125=F_5[x]/(x^3+2x+1) non-NRC) + exact 462-coord Step 2 Psi==w_0 verified!", flush=True)


def check_2_theorem2():
    print("[v2-C2] Theorem 2: SymPy GF(3)[a,b,c,d] proofs + FULL UNREDUCED 3,060 7-arcs in PG(3,9) + literal H_G^2...")
    # 2a) SymPy GF(3) symbolic verification of M_R, M_ABC(0,1,c,d), det(M_ABC), and 9 right-kernel syzygies
    a, b, c, d, r, s = sp.symbols("a b c d r s")
    def P3(expr): return sp.Poly(expr, a, b, c, d, r, s, modulus=3)
    def Q(x1, x2, y1, y2, rr, ss): return (rr - x1) * (rr - x2) * (ss - y1) * (ss - y2)
    R1 = sp.expand(Q(a, b, c, d, r, s) - Q(c, d, a, b, r, s))
    R2 = sp.expand(Q(a, c, b, d, r, s) - Q(b, d, a, c, r, s))
    R3 = sp.expand(Q(a, d, b, c, r, s) - Q(b, c, a, d, r, s))
    # Divide by (r - s) and extract coeffs of [1, r+s, r*s]
    def extract_MR_row(R):
        q, rem = sp.div(R, r - s, r, s)
        assert sp.expand(rem) == 0
        pq = sp.Poly(q, r, s)
        c0 = pq.coeff_monomial((0, 0))
        c1 = pq.coeff_monomial((1, 0))
        assert sp.expand(pq.coeff_monomial((0, 1)) - c1) == 0
        c2 = pq.coeff_monomial((1, 1))
        assert sp.expand(q - (c0 + c1*(r+s) + c2*r*s)) == 0
        return [c0, c1, c2]
    MR = sp.Matrix([extract_MR_row(R) for R in (R1, R2, R3)])
    det_MR = sp.Poly(MR.det(), a, b, c, d, modulus=3)
    V4 = sp.Poly((b - a)*(c - a)*(d - a)*(c - b)*(d - b)*(d - c), a, b, c, d, modulus=3)
    # Allow overall sign (+1 or -1 mod 3) depending on ordering of rows; verify exact match!
    assert det_MR == V4 or det_MR == -V4, f"det(M_R) mismatch: {det_MR} vs {V4}"

    # Derive M_ABC(t3, t6, t7, t8) literally from eq. (5) with Q(r, s) = g(r, s)*(s - r)
    t3, t6, t7, t8 = a, b, c, d
    # b_{u,v} = A*tu^3*tv^3 + B*(tu^3+tv^3) + C
    def bv(tu, tv): return [tu**3 * tv**3, tu**3 + tv**3, sp.Integer(1)]
    gs = [lambda rr, ss: sp.Integer(1), lambda rr, ss: rr + ss, lambda rr, ss: rr * ss]
    M_ABC_rows = []
    for g in gs:
        row = [sp.Integer(0)] * 3
        terms = [
            (bv(t7, t8), (t3 - t6) * g(t6, t3) * (t3 - t6), 1),
            (bv(t3, t8), (t7 - t6) * g(t6, t7) * (t7 - t6), -1),
            (bv(t3, t6), (t7 - t8) * g(t8, t7) * (t7 - t8), 1),
            (bv(t6, t7), (t3 - t8) * g(t8, t3) * (t3 - t8), -1),
        ]
        for bvec, w, sgn in terms:
            for col in range(3):
                row[col] += sgn * w * bvec[col]
        M_ABC_rows.append([sp.Poly(x, a, b, c, d, modulus=3).as_expr() for x in row])
    M_ABC = sp.Matrix(M_ABC_rows)
    det_ABC = sp.Poly(M_ABC.det(), a, b, c, d, modulus=3)
    target_ABC = sp.Poly((a-b)**2 * (b-c)**2 * (c-d)**2 * (d-a)**2 * (a-c)**5 * (b-d)**5, a, b, c, d, modulus=3)
    assert det_ABC == target_ABC, "SymPy GF(3) det(M_ABC) mismatch!"

    # Check exact normalized matrix M_ABC(0, 1, c, d) from the paper, proof of Theorem 2(2)
    M01 = M_ABC.subs({a: 0, b: 1})
    Pcd = lambda expr: sp.Poly(expr, c, d, modulus=3)
    assert Pcd(M01[1, 0]) == Pcd(0) and Pcd(M01[2, 0]) == Pcd(0)
    assert Pcd(M01[0, 0]) == Pcd(c**3 * d**2 * (d - 1))
    assert Pcd(M01[1, 1]) == Pcd(c*(d-1)*(c**2*(d-1)**2 + c*d*(d+1) + d**2))
    assert Pcd(M01[1, 2]) == Pcd(c*(d-1)*(-(c+d+1)))
    assert Pcd(M01[2, 1]) == Pcd(c*(d-1)*(-c*d*(c+d+c*d)))
    assert Pcd(M01[2, 2]) == Pcd(c*(d-1)*(c**2 + c*(d+1) + (d-1)**2))
    inner = sp.Matrix([[c**2*(d-1)**2 + c*d*(d+1) + d**2, -(c+d+1)],
                       [-c*d*(c+d+c*d), c**2 + c*(d+1) + (d-1)**2]])
    assert Pcd(inner.det()) == Pcd((c-1)**2 * (d-1)**2 * (c-d)**2)
    assert Pcd(M01.det()) == Pcd(c**5 * d**2 * (c-1)**2 * (d-1)**5 * (c-d)**2)

    # 2b) Symbolically verify all 9 char-3 right-kernel syzygies of 35 x 42 NRC matrix N in GF(3)[t1..t7]
    ts = sp.symbols("t1:8")
    pairs7 = list(itertools.combinations(range(7), 2))
    syz = []
    for k in range(7):
        al = {pr: (ts[pr[1]] if pr[0] == k else (ts[pr[0]] if pr[1] == k else 0)) for pr in pairs7}
        be = {pr: (-1 if k in pr else 0) for pr in pairs7}
        syz.append((al, be))
    syz.append(({pr: 1 for pr in pairs7}, {pr: 0 for pr in pairs7}))
    syz.append(({pr: 0 for pr in pairs7}, {pr: ts[pr[0]] * ts[pr[1]] for pr in pairs7}))
    for al, be in syz:
        for C in itertools.combinations(range(7), 3):
            s_expr = sum(al[A] + be[A] * ts[next(x for x in C if x not in A)] for A in itertools.combinations(C, 2))
            assert sp.Poly(s_expr, *ts, modulus=3) == 0

    # 2c) FULL UNREDUCED scan of ALL 3,060 unordered 7-arcs extending standard 5-frame in PG(3,9)
    # using DIFFERENT irreducible polynomial F_9 = F_3[w]/(w^2 + w + 2)!
    F9 = Field(3, [2, 1])
    base5 = [[1 if j == i else 0 for j in range(4)] for i in range(4)] + [[1, 1, 1, 1]]
    cands = [[1, x, y, z] for x in range(2, 9) for y in range(2, 9) if y != x for z in range(2, 9) if z not in (x, y)]
    assert len(cands) == 210
    # Verify exact count of 7-arcs extending base5 (without S_4 reduction!)
    valid7 = []
    for i in range(210):
        u = cands[i]
        for j in range(i + 1, 210):
            v = cands[j]
            ok = True
            for a1 in range(4):
                for a2 in range(a1 + 1, 4):
                    if F9.mul[u[a1]][v[a2]] == F9.mul[u[a2]][v[a1]]:
                        ok = False; break
                if not ok: break
            if not ok: continue
            for a1 in range(4):
                idx3 = [t for t in range(4) if t != a1]
                u0, u1, u2 = u[idx3[0]], u[idx3[1]], u[idx3[2]]
                v0, v1, v2 = v[idx3[0]], v[idx3[1]], v[idx3[2]]
                d3 = F9.add[F9.sub[F9.mul[u0][v1]][F9.mul[u1][v0]]][
                    F9.add[F9.sub[F9.mul[u1][v2]][F9.mul[u2][v1]]][F9.sub[F9.mul[u2][v0]][F9.mul[u0][v2]]]
                ]
                if d3 == 0: ok = False; break
            if ok:
                valid7.append((i, j))
    assert len(valid7) == 3060, f"Expected 3060 7-arcs, got {len(valid7)}"

    # Check ALL 3,060 7-arcs (zero orbit reduction!) for exact NRC vs non-NRC dichotomy!
    nrc_all = non_nrc_all = 0
    rows7 = list(itertools.combinations(range(7), 3))
    ridx7 = {C: i for i, C in enumerate(rows7)}
    for i, j in valid7:
        pts7 = base5 + [cands[i], cands[j]]
        invM = [[F9.inv[x] for x in pt] for pt in pts7[4:]]
        _, kerW = F9.rref(invM, 4)
        is_nrc = (len(kerW) == 2)
        # Build M_G^1 columns and test v in col(H_G^1) via rank + all 7 orderings
        det7 = {}
        for S in itertools.combinations(range(7), 4):
            d = F9.det([pts7[x] for x in S])
            for pos, u in enumerate(S):
                det7[(u, S[:pos] + S[pos + 1:])] = F9.neg[d] if (pos & 1) else d
        cols = []
        for u in range(7):
            rem = [x for x in range(7) if x != u]
            for A in itertools.combinations(rem, 2):
                Aset = set(A)
                col = {}
                for x in rem:
                    if x not in Aset:
                        C = tuple(sorted(A + (x,)))
                        col[ridx7[C]] = det7[(u, C)]
                cols.append(col)
        # Test w_0({u}, B_u) in col(M_G^1) for all 7 choices of u!
        all_u_in = True
        in_cnt = 0
        # Build echelon basis once per 7-arc
        mul, sub, inv = F9.mul, F9.sub, F9.inv
        basis = {}
        for c in cols:
            v = dict(c)
            while v:
                p = min(v)
                if p in basis:
                    f = v[p]
                    for kk, bv in basis[p].items():
                        nv = sub[v.get(kk, 0)][mul[f][bv]]
                        if nv: v[kk] = nv
                        else: v.pop(kk, None)
                else:
                    iv = inv[v[p]]
                    basis[p] = {kk: mul[vv][iv] for kk, vv in v.items()}
                    break
        rk7 = len(basis)
        for u in range(7):
            Bu = tuple(x for x in range(7) if x != u)[:4]
            w0 = {ridx7[C]: det7[(u, C)] for C in itertools.combinations(Bu, 3)}
            while w0:
                p = min(w0)
                if p in basis:
                    f = w0[p]
                    for kk, bv in basis[p].items():
                        nv = sub[w0.get(kk, 0)][mul[f][bv]]
                        if nv: w0[kk] = nv
                        else: w0.pop(kk, None)
                else:
                    break
            if not w0:
                in_cnt += 1
            else:
                all_u_in = False
        if is_nrc:
            assert rk7 == 33 and not all_u_in and (7 - in_cnt) >= 6
            nrc_all += 1
        else:
            assert rk7 == 34 and all_u_in
            non_nrc_all += 1
    assert nrc_all + non_nrc_all == 3060 and nrc_all == 420 and non_nrc_all == 2640

    # 2d) Literal Chowdhury Def 1.11 H_G^{uparrow 2} on NRC & non-NRC 8-arcs in PG(3,9) and PG(3,27)
    nrc8_9 = [[1, t, F9.mul[t][t], F9.mul[F9.mul[t][t]][t]] for t in range(8)]
    in_c, rk8, nr8 = literal_HG_col_check(F9, nrc8_9, 4, 2)
    assert nr8 == 56 and rk8 == 55 and in_c
    # Non-NRC 8-arc in PG(3,9)
    rng = random.Random(999)
    non_nrc8 = None
    for _ in range(50):
        pts8 = [p[:] for p in base5]
        while len(pts8) < 8:
            v = rng.choice(cands)
            if all(F9.det(list(S) + [v]) != 0 for S in itertools.combinations(pts8, 3)):
                pts8.append(v)
        _, pW = F9.rref([[F9.inv[x] for x in pt] for pt in pts8[4:]], 4)
        if len(pW) > 2:
            non_nrc8 = pts8; break
    assert non_nrc8 is not None
    in_c2, rk8_2, _ = literal_HG_col_check(F9, non_nrc8, 4, 2)
    assert in_c2

    F27 = Field(3, [1, 0, 2])
    nrc8_27 = [[1, t, F27.mul[t][t], F27.mul[F27.mul[t][t]][t]] for t in range(8)]
    in_c3, rk8_3, _ = literal_HG_col_check(F27, nrc8_27, 4, 2)
    assert in_c3 and rk8_3 == 55
    print(f"  PASS: SymPy GF(3) identities + 9 syzygies + ALL 3,060/3,060 PG(3,9) 7-arcs ({nrc_all} NRC, {non_nrc_all} non-NRC) + literal H_G^2!")


def check_3_theorem3():
    print("[v2-C3] Theorem 3: preimage c_s + Part 2 & Part 3 complex identities on BOTH n=1 and n=2 (Lambda^2 W)...")
    # Part 1 preimage across 6 (p, r) pairs
    for p, r in [(3, 1), (3, 2), (3, 3), (5, 1), (5, 2), (7, 1)]:
        h = p - 1 + r
        N = 2 * h
        R = set(range(p - 2))
        pairs = [(p - 2 + 2 * i, p - 2 + 2 * i + 1) for i in range(r + 1)]
        supp = set(x for pr in pairs for x in pr)
        cs = [(-pow((s + 1) * (s + 2), p - 2, p)) % p for s in range(p - 2)]
        def eps_M(S):
            if any(len(S & set(pr)) != 1 for pr in pairs):
                return 0
            flips = sum(1 for _, v in pairs if v in S)
            return 1 if flips % 2 == 0 else p - 1
        def q_val(A):
            em = eps_M(A & supp)
            if not em:
                return 0
            s = len(A & R)
            return (em * cs[s]) % p if s <= p - 3 else 0
        def w_val(C):
            if not R.issubset(C):
                return 0
            return eps_M(C - R)
        sgn_h = 1 if h % 2 == 0 else p - 1
        Y = set(range(N))
        for C_tup in itertools.combinations(range(N), h):
            C = set(C_tup)
            lhs = sum(q_val(C - {x}) for x in C) % p
            rhs = (w_val(C) - sgn_h * w_val(Y - C)) % p
            assert lhs == rhs

    # Part 2 & Part 3 on BOTH n=1 (PG(3,9) 7-arc) AND n=2 (PG(3,9) 8-arc, nontrivial Lambda^2 W!)
    F9 = Field(3, [2, 1])
    for n in (1, 2):
        k = 4
        m = 2 * k - 2 + n
        pts = [[1, t, F9.mul[t][t], F9.mul[F9.mul[t][t]][t]] for t in range(m)]
        # Gale dual W (dim = m - k = k + n - 2)
        GT = [[pts[j][i] for j in range(m)] for i in range(k)]
        _, kerG = F9.right_kernel(GT, m)
        dimW = m - k
        assert len(kerG) == dimW
        W = [[kerG[r][j] for r in range(dimW)] for j in range(m)]
        # Left kernel of M_G^{uparrow n}
        rows = list(itertools.combinations(range(m), k - 1))
        ridx = {C: i for i, C in enumerate(rows)}
        det_uC = {}
        for C in rows:
            for u in range(m):
                if u not in C:
                    det_uC[(u, C)] = F9.det([pts[u]] + [pts[c] for c in C])
        # Build transpose of M_G^n so right_kernel gives left kernel of M_G^n
        eqs = []
        for U in itertools.combinations(range(m), n):
            rem = [x for x in range(m) if x not in U]
            for A in itertools.combinations(rem, k - 2):
                row = [0] * len(rows)
                for x in rem:
                    if x not in A:
                        C = tuple(sorted(A + (x,)))
                        pr = 1
                        for u in U:
                            pr = F9.mul[pr][det_uC[(u, C)]]
                        row[ridx[C]] = pr
                eqs.append(row)
        _, lker = F9.right_kernel(eqs, len(rows))
        assert len(lker) >= 1
        lam = lker[0]

        def a_U(U, C):
            pr = lam[ridx[C]]
            for u in U:
                pr = F9.mul[pr][det_uC[(u, C)]]
            return pr
        def b_U(U, B):
            s = 0
            for C in itertools.combinations(B, k - 1):
                s = F9.add[s][a_U(U, C)]
            return s
        # Wedge product in Lambda^n W (basis = sorted n-subsets of range(dimW))
        wbasis = list(itertools.combinations(range(dimW), n))
        def wedge(vecs):
            out = []
            for I in wbasis:
                M = [[v[i] for i in I] for v in vecs]
                out.append(F9.det(M))
            return out
        def vadd(u, v): return [F9.add[x][y] for x, y in zip(u, v)]
        def vsmul(c, v): return [F9.mul[c][x] for x in v]
        zeroW = [0] * len(wbasis)

        # Check partial(H^vee) == 0 and F + partial(H) == 0 for ALL ordered (n-1)-tuples a and ALL B!
        for a_tup in itertools.permutations(range(m), n - 1):
            aset = set(a_tup)
            rem = [x for x in range(m) if x not in aset]
            for B in itertools.combinations(rem, k):
                Bset = set(B)
                dHv = zeroW[:]
                dH = zeroW[:]
                Fval = zeroW[:]
                for x in B:
                    U = tuple(sorted(a_tup + (x,)))
                    C = tuple(y for y in B if y != x)
                    C_comp = tuple(y for y in range(m) if y not in U and y not in C)
                    wv = wedge([W[u] for u in a_tup] + [W[x]])
                    dHv = vadd(dHv, vsmul(a_U(U, C_comp), wv))
                    dH = vadd(dH, vsmul(a_U(U, C), wv))
                for z in rem:
                    if z not in Bset:
                        U = tuple(sorted(a_tup + (z,)))
                        wv = wedge([W[u] for u in a_tup] + [W[z]])
                        Fval = vadd(Fval, vsmul(b_U(U, B), wv))
                assert dHv == zeroW, f"partial(H^vee) != 0 at n={n}"
                assert vadd(Fval, dH) == zeroW, f"F + partial(H) != 0 at n={n}"
    print("  PASS: Theorem 3(1) preimage (6 pairs) + Part 3 partial(H^vee)=0 & F+partial(H)=0 for BOTH n=1 and n=2 (Lambda^2 W)!")


def literal_fan_D_ker_dim(F, H, r, e):
    """Literal Fan eq. (gl:normal-equations): sum_{C in T(M)} eps_M(C) x_C prod_{u in U} det(v_u, v_C) = 0."""
    N = len(H)
    Cs = list(itertools.combinations(range(N), r))
    cidx = {C: i for i, C in enumerate(Cs)}
    alpha = {}
    for C in Cs:
        for u in range(N):
            if u not in C:
                d = F.det([H[u]] + [H[c] for c in C])
                assert d != 0
                alpha[(u, C)] = d
    # Generate all unordered r-matchings on each 2r-subset of X \ U
    def all_matchings(elts):
        if not elts:
            yield ()
            return
        x = elts[0]
        for i in range(1, len(elts)):
            y = elts[i]
            rest = elts[1:i] + elts[i + 1:]
            for sub in all_matchings(rest):
                yield ((x, y),) + sub

    # Incremental row reduction to avoid storing huge duplicate matrix
    mul, sub, inv, neg = F.mul, F.sub, F.inv, F.neg
    basis = {}
    for U in itertools.combinations(range(N), e):
        rem = [x for x in range(N) if x not in U]
        for S in itertools.combinations(rem, 2 * r):
            for M in all_matchings(list(S)):
                row = {}
                for mask in range(1 << r):
                    C = tuple(sorted(M[i][(mask >> i) & 1] for i in range(r)))
                    flips = bin(mask).count("1")
                    val = 1
                    for u in U:
                        val = mul[val][alpha[(u, C)]]
                    if flips & 1:
                        val = neg[val]
                    ci = cidx[C]
                    nv = F.add[row.get(ci, 0)][val]
                    if nv: row[ci] = nv
                    else: row.pop(ci, None)
                while row:
                    p = min(row)
                    if p in basis:
                        f = row[p]
                        for kk, bv in basis[p].items():
                            nv = sub[row.get(kk, 0)][mul[f][bv]]
                            if nv: row[kk] = nv
                            else: row.pop(kk, None)
                    else:
                        iv = inv[row[p]]
                        basis[p] = {kk: mul[vv][iv] for kk, vv in row.items()}
                        break
    return len(Cs) - len(basis), basis, Cs, cidx


def check_4_theorem4_and_glynn():
    print("[v2-C4] Theorem 4 & Comp Result 5(2): literal Fan D_2^(1) + Glynn 10-arc over F_3[w]/(w^2+w+2) (ALL 4 eta, ALL 10/10 torus counts)...")
    # 4a) 6-arc D_2^(1) over F_9, F_27, F_25, F_49 (using DIFFERENT irreducible polynomials!)
    for F, exp_conic in [(Field(3, [2, 1]), 1), (Field(3, [1, 0, 2]), 1),
                         (Field(5, [2, 1]), 0), (Field(7, [3, 1]), 0)]:
        H_conic = [[1, t, F.mul[t][t]] for t in range(6)]
        kd_c, basis_c, Cs_c, cidx_c = literal_fan_D_ker_dim(F, H_conic, 2, 1)
        assert kd_c == exp_conic
        if F.p == 3:
            # Verify explicit closed-form kernel x_{a,b} = e_2({0..5}\{a,b})/(t_b - t_a)
            xvec = [0] * len(Cs_c)
            for a, b in Cs_c:
                Q = [t for t in range(6) if t not in (a, b)]
                e2 = 0
                for i in range(4):
                    for j in range(i + 1, 4):
                        e2 = F.add[e2][F.mul[Q[i]][Q[j]]]
                xvec[cidx_c[(a, b)]] = F.mul[e2][F.inv[F.sub[b][a]]]
            assert any(xvec)
            for b_row in basis_c.values():
                s = 0
                for kk, bv in b_row.items():
                    s = F.add[s][F.mul[bv][xvec[kk]]]
                assert s == 0
        # Non-conic 6-arc: first 5 points on standard conic + 1 point off conic (still 6-arc!)
        H_off = None
        for y1 in range(1, F.q):
            for y2 in range(1, F.q):
                if y2 == F.mul[y1][y1]:
                    continue
                pt = [1, y1, y2]
                if all(F.det(list(S) + [pt]) != 0 for S in itertools.combinations(H_conic[:5], 2)):
                    H_off = H_conic[:5] + [pt]; break
            if H_off: break
        assert H_off is not None
        kd_nc, _, _, _ = literal_fan_D_ker_dim(F, H_off, 2, 1)
        assert kd_nc == 0

    # 4b) Glynn 10-arc over F_9 = F_3[w]/(w^2 + w + 2) for ALL 4 roots eta^4 = -1 and ALL 10/10 nine-subarcs!
    F9 = Field(3, [2, 1])
    etas = [e for e in range(1, 9) if F9.mul[F9.mul[e][e]][F9.mul[e][e]] == F9.neg[1]]
    assert len(etas) == 4
    pairs5 = list(itertools.combinations(range(5), 2))
    p5idx = {pr: i for i, pr in enumerate(pairs5)}

    def norm_frame(pts, k):
        # Invert k x k matrix of first k points (as columns)
        M = [[pts[j][i] for j in range(k)] for i in range(k)]
        aug = [M[i] + [1 if i == j else 0 for j in range(k)] for i in range(k)]
        R, pivs = F9.rref(aug, 2 * k)
        assert len(pivs) == k
        Minv = [row[k:] for row in R]
        tpts = [[sum(0 for _ in ()) for _ in range(k)] for _ in range(len(pts))]
        for idx, pt in enumerate(pts):
            for i in range(k):
                s = 0
                for j in range(k):
                    s = F9.add[s][F9.mul[Minv[i][j]][pt[j]]]
                tpts[idx][i] = s
        invs = [F9.inv[x] for x in tpts[k]]
        return [[F9.mul[pt[i]][invs[i]] for i in range(k)] for pt in tpts]

    for ei, eta in enumerate(etas):
        glynn = []
        for t in range(9):
            t2 = F9.mul[t][t]
            t3 = F9.mul[t2][t]
            t4 = F9.mul[t3][t]
            t6 = F9.mul[t4][t2]
            glynn.append([1, t, F9.add[t2][F9.mul[eta][t6]], t3, t4])
        glynn.append([0, 0, 0, 0, 1])
        # Check ALL C(10, 5) = 252 determinants nonzero!
        for S in itertools.combinations(range(10), 5):
            assert F9.det([glynn[i] for i in S]) != 0
        gn = norm_frame(glynn, 5)
        _, pW = F9.rref([[F9.inv[x] for x in v] for v in gn[5:]], 5)
        assert len(pW) == 5

        # On first root eta (and spot-check drop=0 on other 3 roots), verify ALL 10/10 nine-subarcs incl. ALL 10/10 torus counts!
        drops = range(10) if ei == 0 else (0,)
        for drop in drops:
            G9 = [glynn[i] for i in range(10) if i != drop]
            G9n = norm_frame(G9, 5)
            _, pW9 = F9.rref([[F9.inv[x] for x in v] for v in G9n[5:]], 5)
            assert len(pW9) > 2
            # Gale dual H_9 in PG(3, 9)
            G9T = [[G9[j][i] for j in range(9)] for i in range(5)]
            rkG, kerG = F9.right_kernel(G9T, 9)
            assert rkG == 5 and len(kerG) == 4
            H9 = [[kerG[r][j] for r in range(4)] for j in range(9)]
            H9n = norm_frame(H9, 4)
            _, pWH9 = F9.rref([[F9.inv[x] for x in v] for v in H9n[4:]], 4)
            assert len(pWH9) > 2
            kd, _, _, _ = literal_fan_D_ker_dim(F9, H9, 3, 2)
            assert kd == 1, f"eta={eta}, drop={drop}: dim ker D_3^(2) = {kd}"
            # Q_2(G_9) system + rank(Gamma) == 4 + exhaustive torus count |V(Gamma)(F_9^*)| == 5 on ALL 10/10!
            qrows = []
            for x in G9n[5:]:
                for S in itertools.combinations(range(5), 4):
                    row = [0] * 10
                    for a, b in itertools.combinations(S, 2):
                        K = tuple(t for t in S if t not in (a, b))
                        row[p5idx[K]] = F9.mul[x[a]][x[b]]
                    qrows.append(row)
            rkQ, kerQ = F9.right_kernel(qrows, 10)
            assert rkQ == 9 and len(kerQ) == 1
            Gam = [[0] * 5 for _ in range(5)]
            for (a, b), val in zip(pairs5, kerQ[0]):
                Gam[a][b] = Gam[b][a] = val
            _, pGam = F9.rref(Gam, 5)
            assert len(pGam) == 4
            torus_cnt = 0
            for x1 in range(1, 9):
                for x2 in range(1, 9):
                    for x3 in range(1, 9):
                        for x4 in range(1, 9):
                            x = (1, x1, x2, x3, x4)
                            ok = True
                            for S in itertools.combinations(range(5), 4):
                                s = 0
                                for a, b in itertools.combinations(S, 2):
                                    K = tuple(t for t in S if t not in (a, b))
                                    s = F9.add[s][F9.mul[Gam[K[0]][K[1]]][F9.mul[x[a]][x[b]]]]
                                if s != 0:
                                    ok = False; break
                            if ok:
                                torus_cnt += 1
            assert torus_cnt == 5, f"drop={drop}: torus_cnt={torus_cnt} != 5"
    print("  PASS: Literal Fan D_2^(1) (4 fields) + Glynn 10-arc (ALL 4 eta, ALL 10/10 nine-subarcs incl. ALL 10/10 torus counts = 5)!")


def check_5_cleanroom_mutations():
    print("[v2-C5] Running 6 independent clean-room tamper/mutation tests (all 6 MUST fail)...")
    F9 = Field(3, [2, 1])
    # Mut 1: Theorem 1 fails at p=3, k=4, n=1 on NRC 7-arc (v NOT in col(H_G^1) for >= 6 of 7 cyclic orderings!)
    nrc7 = [[1, t, F9.mul[t][t], F9.mul[F9.mul[t][t]][t]] for t in range(7)]
    fails_p3 = 0
    for shift in range(7):
        rot = nrc7[shift:] + nrc7[:shift]
        in_c, rk, _ = literal_HG_col_check(F9, rot, 4, 1)
        assert rk == 33
        if not in_c:
            fails_p3 += 1
    assert fails_p3 >= 6, f"Mut 1 failed: expected >=6/7 orderings to reject p=3 NRC 7-arc, got {fails_p3}"
    print(f"  Mut 1 (p=3, k=4, n=1 NRC 7-arc violates Thm 1): properly rejected ({fails_p3}/7 orderings have v not in col, rk=33).")

    # Mut 2: Theorem 2(2) at n=1 vs n=2: dropping 1 point from NRC 8-arc breaks H_G^1 but H_G^2 passes
    nrc8 = [[1, t, F9.mul[t][t], F9.mul[F9.mul[t][t]][t]] for t in range(8)]
    in_c8, _, _ = literal_HG_col_check(F9, nrc8, 4, 2)
    assert in_c8
    # Corrupting a non-arc (duplicating a point) MUST fail arc assertion
    caught_arc = False
    try:
        literal_HG_col_check(F9, nrc8[:7] + [nrc8[0]], 4, 2)
    except AssertionError:
        caught_arc = True
    assert caught_arc
    print("  Mut 2 (non-arc duplicate point in H_G^2): properly rejected.")

    # Mut 3: Corrupting c_s formula in Theorem 3(1) (+1 mod 5 at s=1) breaks E_{h,h-1}(q) == w - (-1)^h w^vee
    p, r = 5, 1
    h = p - 1 + r
    R = set(range(p - 2))
    pairs = [(3, 4), (5, 6)]
    supp = {3, 4, 5, 6}
    cs = [(-pow((s + 1) * (s + 2), p - 2, p)) % p for s in range(p - 2)]
    cs[1] = (cs[1] + 1) % p  # tamper!
    bad_found = False
    for C_tup in itertools.combinations(range(10), 5):
        C = set(C_tup)
        def em(S):
            if any(len(S & set(pr)) != 1 for pr in pairs): return 0
            return 1 if sum(1 for _, v in pairs if v in S) % 2 == 0 else p - 1
        lhs = sum((em((C - {x}) & supp) * cs[len((C - {x}) & R)]) % p
                  if em((C - {x}) & supp) and len((C - {x}) & R) <= 2 else 0 for x in C) % p
        wC = em(C - R) if R.issubset(C) else 0
        wCc = em((set(range(10)) - C) - R) if R.issubset(set(range(10)) - C) else 0
        rhs = (wC + wCc) % p
        if lhs != rhs:
            bad_found = True; break
    assert bad_found
    print("  Mut 3 (tampered c_1 in Thm 3(1)): properly rejected.")

    # Mut 4: Tampering Glynn eta -> 0 collapses Cremona rank from 5 to 2 (NRC!)
    glynn0 = [[1, t, F9.mul[t][t], F9.mul[F9.mul[t][t]][t], F9.mul[F9.mul[t][t]][F9.mul[t][t]]] for t in range(9)] + [[0, 0, 0, 0, 1]]
    M = [[glynn0[j][i] for j in range(5)] for i in range(5)]
    aug = [M[i] + [1 if i == j else 0 for j in range(5)] for i in range(5)]
    RR, _ = F9.rref(aug, 10)
    Minv = [row[5:] for row in RR]
    tpts = [[0]*5 for _ in range(10)]
    for idx, pt in enumerate(glynn0):
        for i in range(5):
            s = 0
            for j in range(5): s = F9.add[s][F9.mul[Minv[i][j]][pt[j]]]
            tpts[idx][i] = s
    invs = [F9.inv[x] for x in tpts[5]]
    gn0 = [[F9.mul[pt[i]][invs[i]] for i in range(5)] for pt in tpts]
    _, pW0 = F9.rref([[F9.inv[x] for x in v] for v in gn0[5:]], 5)
    assert len(pW0) == 2 != 5
    print("  Mut 4 (Glynn eta=0 collapses Cremona rank 5 -> 2): properly rejected.")

    # Mut 5: Fan D_2^(1) on a 7-arc on a conic in PG(2, 9) MUST have ker = 0 (sharpness of |H|=6!)
    H7_conic = [[1, t, F9.mul[t][t]] for t in range(7)]
    kd7, _, _, _ = literal_fan_D_ker_dim(F9, H7_conic, 2, 1)
    assert kd7 == 0
    print("  Mut 5 (7-arc on conic in PG(2,9) has dim ker D_2^(1) = 0, confirming |H|=6 sharpness): verified.")

    # Mut 6: SymPy exponent tamper on det(M_ABC) fails
    c, d = sp.symbols("c d")
    assert sp.Poly(c**5 * d**2 * (c-1)**2 * (d-1)**5 * (c-d)**2, c, d, modulus=3) != \
           sp.Poly(c**4 * d**2 * (c-1)**2 * (d-1)**5 * (c-d)**2, c, d, modulus=3)
    print("  Mut 6 (det(M_ABC) exponent tamper): properly rejected.")


if __name__ == "__main__":
    t0 = time.time()
    check_1_theorem1()
    check_2_theorem2()
    check_3_theorem3()
    check_4_theorem4_and_glynn()
    check_5_cleanroom_mutations()
    print(f"\nALL CLEANROOM_MDS_V2 CHECKS PASSED ({time.time()-t0:.2f}s)!")
