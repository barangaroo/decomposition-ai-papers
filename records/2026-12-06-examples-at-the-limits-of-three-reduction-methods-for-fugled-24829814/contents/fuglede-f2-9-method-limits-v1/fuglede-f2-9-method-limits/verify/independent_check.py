#!/usr/bin/env python3
"""Verifier 2 for the note "Examples at the limits of three reduction methods
for Fuglede's conjecture over F_2^8 and F_2^9".

Written separately from verify/verify_all.py and shares no code with it.
Different algorithms: Walsh transforms as direct character sums (no fast
transform); spectral pairs via H H^T = 64 I for the character matrix; clique
numbers by Bron-Kerbosch search with pivoting and separately by SAT (PySAT,
CaDiCaL 1.5.3, sequential-counter cardinality encoding). Every [PASS] line is
printed only after the assertions before it succeed; the script refuses to run
under `python -O`. The SAT calls do not emit DRAT/LRAT proofs.
"""

import sys
from fractions import Fraction
from pysat.card import CardEnc, EncType
from pysat.solvers import Cadical153

if not __debug__:
    sys.exit("refusing to run under python -O: the checks are assert statements")


def popcount(x: int) -> int:
    return bin(x).count("1")


def ip2(x: int, y: int) -> int:
    return popcount(x & y) & 1


def walsh_direct_set(pts, d: int):
    """Exact Walsh transform via direct O(2^d * |pts|) character sum (NO FWHT)."""
    n = 1 << d
    out = []
    for u in range(n):
        s = 0
        for x in pts:
            s += -1 if ip2(u, x) else 1
        out.append(s)
    return out


def walsh_direct_func(vals, d: int):
    """Exact Walsh transform of f: F_2^d -> Z via direct O(4^d) sum (NO FWHT)."""
    n = 1 << d
    assert len(vals) == n
    nz = [(x, v) for x, v in enumerate(vals) if v != 0]
    out = []
    for u in range(n):
        s = 0
        for x, v in nz:
            s += -v if ip2(u, x) else v
        out.append(s)
    return out


def affine_rank(pts, d: int) -> int:
    """GF(2) rank of {p ^ p0 : p in pts} via independent basis insertion."""
    pts = list(pts)
    p0 = pts[0]
    basis = {}
    for p in pts[1:]:
        v = p ^ p0
        while v:
            msb = v.bit_length() - 1
            if msb in basis:
                v ^= basis[msb]
            else:
                basis[msb] = v
                break
    return len(basis)


def check_hadamard_spectral(E, Lam) -> bool:
    """Direct O(|E|^2 * |Lam|) check that character matrix H satisfies H H^T = |E| I."""
    m = len(E)
    if len(Lam) != m:
        return False
    for i in range(m):
        for j in range(i, m):
            s = sum(-1 if ip2(E[i] ^ E[j], l) else 1 for l in Lam)
            if i == j:
                if s != m:
                    return False
            else:
                if s != 0:
                    return False
    return True


def sat_has_cayley_clique_at_0(S_nz, k: int):
    """Exact SAT test (Cadical153) for a clique of size k containing 0 in Cay(F_2^d, S_nz).
    Returns a sorted k-element list containing 0 if SAT, else None (certified UNSAT).
    """
    verts = sorted(set(S_nz))
    assert 0 not in verts
    need = k - 1
    if need == 0:
        return [0]
    if len(verts) < need:
        return None
    S_set = set(verts)
    n = len(verts)
    # Variables 1..n represent membership of verts[i] in C \ {0}
    clauses = []
    for i in range(n):
        vi = verts[i]
        for j in range(i + 1, n):
            if (vi ^ verts[j]) not in S_set:
                clauses.append([-(i + 1), -(j + 1)])
    cnf = CardEnc.atleast(lits=list(range(1, n + 1)), bound=need, encoding=EncType.seqcounter)
    clauses.extend(cnf.clauses)
    with Cadical153(bootstrap_with=clauses) as solver:
        if solver.solve():
            model = set(solver.get_model())
            clq = [0] + [verts[i] for i in range(n) if (i + 1) in model]
            clq = sorted(clq[:k])
            assert len(clq) == k
            for a in clq:
                for b in clq:
                    if a != b:
                        assert (a ^ b) in S_set
            return clq
        return None


def bron_kerbosch_max_clique_at_0(S_nz):
    """Independent Bron-Kerbosch with Tomita pivoting on G[S_nz] (+1 for vertex 0)."""
    verts = sorted(set(S_nz))
    S_set = set(verts)
    idx = {v: i for i, v in enumerate(verts)}
    n = len(verts)
    adj = [0] * n
    for i, u in enumerate(verts):
        m = 0
        for j, v in enumerate(verts):
            if i != j and (u ^ v) in S_set:
                m |= 1 << j
        adj[i] = m

    best = [0]

    def bk(R, P, X):
        nonlocal best
        if P == 0 and X == 0:
            if len(R) + 1 > len(best):
                best = [0] + [verts[i] for i in R]
            return
        if len(R) + 1 + popcount(P) <= len(best):
            return
        # Tomita pivot in P | X maximizing |P & N(u)|
        UX = P | X
        piv_deg = -1
        piv_adj = 0
        tmp = UX
        while tmp:
            lsb = tmp & -tmp
            u = lsb.bit_length() - 1
            d = popcount(P & adj[u])
            if d > piv_deg:
                piv_deg = d
                piv_adj = adj[u]
            tmp ^= lsb
        cand = P & ~piv_adj
        while cand:
            lsb = cand & -cand
            v = lsb.bit_length() - 1
            bk(R + [v], P & adj[v], X & adj[v])
            P &= ~lsb
            X |= lsb
            cand &= ~lsb

    bk([], (1 << n) - 1, 0)
    return len(best), sorted(best)


def audit_theorem_1():
    print("=== AUDIT 1: Theorem 1 (Lambda**, E_0, E_8, FI Prop 7.1) ===")
    labels = [0, 4, 2, 1]
    fibers = [
        [16, 17, 18, 19, 20, 21, 22, 23, 36, 37, 44, 45, 52, 53, 60, 61],
        [1, 2, 4, 7, 16, 19, 21, 22, 32, 36, 40, 44, 48, 52, 56, 60],
        [4, 7, 13, 14, 21, 22, 28, 31, 32, 34, 36, 38, 40, 42, 44, 46],
        [0, 6, 8, 14, 17, 23, 25, 31, 32, 35, 36, 39, 56, 59, 60, 63],
    ]
    lam = sorted({(labels[i] << 6) | x for i, fib in enumerate(fibers) for x in fib})
    assert len(lam) == 64
    lam_set = set(lam)
    periods = [t for t in range(512) if all((x ^ t) in lam_set for x in lam)]
    assert periods == [0]
    assert affine_rank(lam, 9) == 9

    wl = walsh_direct_set(lam, 9)
    mults = {}
    for v in wl:
        assert v % 16 == 0
        mults[v] = mults.get(v, 0) + 1
    assert mults == {-32: 1, -16: 52, 0: 411, 16: 44, 32: 3, 64: 1}

    # Check ALL 511*2 nontrivial affine hyperplane sections directly
    sec_sizes = set()
    for u in range(1, 512):
        c1 = sum(ip2(u, x) for x in lam)
        sec_sizes.add(c1)
        sec_sizes.add(64 - c1)
    assert sec_sizes == {16, 24, 32, 40, 48}

    supp = [u for u in range(512) if wl[u] != 0]
    supp_nz = [u for u in supp if u != 0]
    assert len(supp) == 101
    assert affine_rank(supp, 9) == 9

    # Independent SAT + Bron-Kerbosch clique verification
    bk_om, bk_clq = bron_kerbosch_max_clique_at_0(supp_nz)
    sat_6 = sat_has_cayley_clique_at_0(supp_nz, 6)
    sat_7 = sat_has_cayley_clique_at_0(supp_nz, 7)
    assert bk_om == 6 and sat_6 is not None and sat_7 is None
    # Verify paper's specific 6-clique witness
    paper_clq6 = [0, 1, 2, 64, 130, 449]
    supp_set = set(supp)
    assert all((a ^ b) in supp_set for a in paper_clq6 for b in paper_clq6)

    # Check 3D subgroup tiling complements of Lambda**
    diff_lam = {a ^ b for a in lam for b in lam}
    avail = sorted(set(range(1, 512)) - diff_lam)
    avail_s = set(avail)
    sub3 = set()
    for i, a in enumerate(avail):
        for j in range(i + 1, len(avail)):
            b = avail[j]
            if (a ^ b) not in avail_s:
                continue
            for k in range(j + 1, len(avail)):
                c = avail[k]
                if (a ^ c) in avail_s and (b ^ c) in avail_s and (a ^ b ^ c) in avail_s:
                    sub3.add(frozenset((0, a, b, a ^ b, c, a ^ c, b ^ c, a ^ b ^ c)))
    assert len(sub3) == 112
    k0 = {0, 11, 21, 30, 448, 459, 469, 478}
    assert frozenset(k0) in sub3
    assert len({a ^ k for a in lam for k in k0}) == 512
    e0 = [x for x in range(512) if all(ip2(x, k) == 0 for k in k0)]
    assert len(e0) == 64 and affine_rank(e0, 9) == 6
    assert check_hadamard_spectral(e0, lam)

    # Verify E_8 directly via Hadamard matrix check H H^T = 64 I
    e8 = [
        0, 39, 43, 45, 51, 53, 62, 71, 75, 77, 83, 85, 89, 94, 96, 121,
        135, 153, 158, 160, 170, 172, 178, 180, 185, 192, 202, 204, 210, 212, 231, 254,
        263, 281, 286, 288, 298, 300, 306, 308, 313, 320, 330, 332, 338, 340, 359, 382,
        384, 423, 427, 429, 435, 437, 446, 455, 459, 461, 467, 469, 473, 478, 480, 505,
    ]
    assert len(set(e8)) == 64 and affine_rank(e8, 9) == 8
    e8_set = set(e8)
    assert [t for t in range(512) if all((x ^ t) in e8_set for x in e8)] == [0, 384]
    assert check_hadamard_spectral(e8, lam)
    k_e8 = {0, 1, 2, 3, 64, 65, 66, 67}
    assert len({x ^ k for x in e8 for k in k_e8}) == 512

    # FI Prop 7.1 baseline B_FI = L x F_2
    L_fi = [
        0, 128, 120, 248, 68, 196, 60, 188, 34, 162, 90, 218, 153, 25, 225, 97,
        238, 110, 150, 22, 83, 211, 43, 171, 207, 79, 183, 55, 141, 13, 245, 117,
    ]
    A_fi = [
        0, 1, 2, 3, 4, 5, 6, 7, 8, 16, 32, 56, 64, 88, 104, 112,
        128, 152, 168, 176, 200, 208, 224, 248, 247, 239, 223, 199, 191, 167, 151, 143,
    ]
    B_fi = [x | (b << 8) for x in L_fi for b in (0, 1)]
    E_fi = [x | (b << 8) for x in A_fi for b in (0, 1)]
    assert check_hadamard_spectral(E_fi, B_fi)
    B_set = set(B_fi)
    per_fi = [t for t in range(512) if all((x ^ t) in B_set for x in B_fi)]
    assert len(per_fi) == 8  # 7 nonzero periods
    assert affine_rank(B_fi, 9) == 9
    wb_fi = walsh_direct_set(B_fi, 9)
    supp_fi = [u for u in range(512) if wb_fi[u] != 0]
    supp_fi_nz = [u for u in supp_fi if u != 0]
    assert len(supp_fi) == 29 and affine_rank(supp_fi, 9) == 6
    # Verify 0 3D subspaces in supp_fi
    sfi_set = set(supp_fi)
    for i, a in enumerate(supp_fi_nz):
        for j in range(i + 1, len(supp_fi_nz)):
            b = supp_fi_nz[j]
            if (a ^ b) not in sfi_set:
                continue
            for k in range(j + 1, len(supp_fi_nz)):
                c = supp_fi_nz[k]
                if c in (a ^ b,):
                    continue
                assert not ((a ^ c) in sfi_set and (b ^ c) in sfi_set and (a ^ b ^ c) in sfi_set)
    # Exact omega(B_FI) == 8 via SAT (8 SAT, 9 UNSAT) + Bron-Kerbosch
    bk_fi, _ = bron_kerbosch_max_clique_at_0(supp_fi_nz)
    sat_fi8 = sat_has_cayley_clique_at_0(supp_fi_nz, 8)
    sat_fi9 = sat_has_cayley_clique_at_0(supp_fi_nz, 9)
    assert bk_fi == 8 and sat_fi8 is not None and sat_fi9 is None
    T_fi = [0, 25, 43, 52, 77, 87, 98, 126]
    assert {a ^ b for a in T_fi for b in T_fi} == sfi_set
    print("  [PASS] Theorem 1: omega(Lambda**)=6 (Bron-Kerbosch; SAT: 6 SAT, 7 UNSAT), omega(B_FI)=8 (Bron-Kerbosch; SAT: 9 UNSAT), all invariants exact.")


def audit_theorem_2():
    print("=== AUDIT 2: Theorem 2 (Q*, maximum orthogonal family, h_min) ===")
    q_star = [
        0, 6, 7, 19, 22, 23, 29, 30, 34, 41, 42, 43, 44, 49, 56, 63,
        72, 76, 79, 80, 83, 89, 90, 91, 97, 98, 100, 101, 110, 116, 117, 125,
        131, 134, 135, 141, 142, 144, 150, 151, 161, 168, 175, 178, 185, 186, 187, 188,
        192, 195, 201, 202, 203, 216, 220, 223, 228, 229, 237, 241, 242, 244, 245, 254,
    ]
    assert len(set(q_star)) == 64 and affine_rank(q_star, 8) == 8
    qs_set = set(q_star)
    assert [t for t in range(256) if all((x ^ t) in qs_set for x in q_star)] == [0, 144]
    wq = walsh_direct_set(q_star, 8)
    assert all(v % 16 == 0 for v in wq)
    c = [v // 16 for v in wq]
    assert c[0] == 4 and sum(v * v for v in c[1:]) == 48
    # Exact convolution c * c == 16 c
    for u in range(256):
        assert sum(c[v] * c[u ^ v] for v in range(256)) == 16 * c[u]
    supp_c = [u for u in range(256) if c[u] != 0]
    supp_c_nz = [u for u in supp_c if u != 0]
    assert len(supp_c) == 43 and affine_rank(supp_c, 8) == 7
    nz_mults = {}
    for u in supp_c_nz:
        nz_mults[c[u]] = nz_mults.get(c[u], 0) + 1
    assert nz_mults == {-2: 1, -1: 14, 1: 26, 2: 1}
    # Independent SAT + Bron-Kerbosch clique check on Q*
    bk_q, _ = bron_kerbosch_max_clique_at_0(supp_c_nz)
    assert bk_q == 4
    assert sat_has_cayley_clique_at_0(supp_c_nz, 4) is not None
    assert sat_has_cayley_clique_at_0(supp_c_nz, 5) is None
    assert all(c[a ^ b] != 0 for a in (0, 34, 70, 100) for b in (0, 34, 70, 100))

    # Direct check of 0 4-point tiling complements of Q*
    diff_q = {a ^ b for a in q_star for b in q_star}
    avail_q = sorted(set(range(1, 256)) - diff_q)
    assert len(avail_q) == 10
    assert sat_has_cayley_clique_at_0(avail_q, 4) is None

    # 17-point integer dual h_min
    P = [0, 100, 189, 217]
    B = [38, 46, 74, 78, 99, 111]
    h = [0] * 256
    for u in P:
        h[u] += 2
    for dv in (0, 248):
        h[dv] += 2
        for b in B:
            h[b ^ dv] += 1
    supp_h = [u for u in range(256) if h[u] != 0]
    assert len(supp_h) == 17
    assert set(supp_h).issubset(set(supp_c))
    assert h[0] == 4 and sum(h) == 24
    wh = walsh_direct_func(h, 8)
    assert min(wh) >= 0
    wh_mults = {}
    for v in wh:
        wh_mults[v] = wh_mults.get(v, 0) + 1
    assert wh_mults == {0: 148, 8: 92, 16: 12, 24: 4}
    assert Fraction(256 * h[0], sum(h)) == Fraction(128, 3)

    # Maximum orthogonal family on Q* is exactly 32.
    zero_nz = set(u for u in range(1, 256) if wq[u] == 0)
    fam = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15,
           16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31]  # F_2^5 x {0}
    assert len(set(fam)) == 32
    assert all(wq[a ^ b] == 0 for a in fam for b in fam if a != b)
    H = {0}
    for b in (1, 2, 36, 104, 144):
        H |= {x ^ b for x in H}
    assert len(H) == 32 and affine_rank(sorted(H), 8) == 5
    HZ = sorted(H & zero_nz)
    # inside H: a family containing 0 has at most 4 members (Bron-Kerbosch and SAT)
    # (the clique helpers take the edge set to be the vertex set itself, so pass an
    # explicit adjacency through a dedicated routine)
    def bk_restricted(verts, edges):
        verts = sorted(verts)
        n = len(verts)
        adj = [0] * n
        for i, u in enumerate(verts):
            for j, v in enumerate(verts):
                if i != j and (u ^ v) in edges:
                    adj[i] |= 1 << j
        best = 0

        def bk(r, P, X):
            nonlocal best
            if P == 0 and X == 0:
                best = max(best, r)
                return
            if r + popcount(P) <= best:
                return
            piv = max(range(n), key=lambda u: popcount(P & adj[u]) if ((P | X) >> u) & 1 else -1)
            cand = P & ~adj[piv]
            while cand:
                lsb = cand & -cand
                v = lsb.bit_length() - 1
                bk(r + 1, P & adj[v], X & adj[v])
                P &= ~lsb
                X |= lsb
                cand &= ~lsb

        bk(0, (1 << n) - 1, 0)
        return best + 1  # include 0

    def sat_restricted(verts, edges, k):
        verts = sorted(verts)
        n = len(verts)
        cl = [[-(i + 1), -(j + 1)] for i in range(n) for j in range(i + 1, n)
              if (verts[i] ^ verts[j]) not in edges]
        card = CardEnc.atleast(lits=list(range(1, n + 1)), bound=k - 1, top_id=n,
                               encoding=EncType.seqcounter)
        with Cadical153(bootstrap_with=cl + card.clauses) as solver:
            return solver.solve()

    per_coset = bk_restricted(HZ, zero_nz)
    assert per_coset == 4
    assert sat_restricted(HZ, zero_nz, 4) and not sat_restricted(HZ, zero_nz, 5)
    assert per_coset * (256 // len(H)) == 32 == len(fam)
    print("  [PASS] Theorem 2: Q* invariants, omega=4 (SAT: 5 UNSAT), 0 4-pt complements, "
          "max orthogonal family 32 (coset bound by Bron-Kerbosch and SAT, explicit family), h_min dual 128/3.")
    return bk_restricted, sat_restricted


OA_FLAT_TEST = [None]


def audit_theorem_3():
    print("=== AUDIT 3: Theorem 3 (f_7 and Q_OA sharpness) ===")
    a = [1, 1, 1, 2, 2, 4, 8, 15]
    # f_7(x, z) = (-1)^{a_z . x}, encoded as (x << 3) | z
    f7 = [-1 if ip2(a[z], x) else 1 for x in range(16) for z in range(8)]
    wf7 = walsh_direct_func(f7, 7)
    assert wf7[0] == 0  # balanced
    assert all(v % 16 == 0 for v in wf7)  # hat(f_7) = wf7/128 in (1/8)Z
    assert any(v % 32 != 0 for v in wf7)  # not in (1/4)Z
    supp = [u for u in range(128) if wf7[u] != 0]
    assert len(supp) == 36
    supp_s = set(supp)
    # Contained in {1,2,4,8,15} x F_2^3 and triangle-free
    assert all((u >> 3) in {1, 2, 4, 8, 15} for u in supp)
    assert all((u ^ v) not in supp_s for i, u in enumerate(supp) for v in supp[i + 1:])
    # 0 nonzero periods, 0 antiperiods, full affine span 7 of negative set
    assert [t for t in range(128) if all(f7[y ^ t] == f7[y] for y in range(128))] == [0]
    assert [t for t in range(128) if all(f7[y ^ t] == -f7[y] for y in range(128))] == []
    neg_set = [y for y in range(128) if f7[y] == -1]
    assert len(neg_set) == 64 and affine_rank(neg_set, 7) == 7

    q_oa = [
        6, 8, 9, 11, 13, 16, 18, 28, 34, 35, 36, 39, 49, 53, 54, 63,
        68, 79, 83, 85, 87, 89, 90, 94, 96, 97, 106, 109, 110, 120, 123, 124,
        129, 133, 135, 138, 140, 155, 158, 159, 160, 174, 179, 180, 184, 185, 186, 189,
        194, 195, 198, 200, 208, 209, 212, 221, 229, 233, 235, 236, 239, 242, 246, 247,
    ]
    assert len(set(q_oa)) == 64 and affine_rank(q_oa, 8) == 8

    def oa_flat(pts):
        # affine 3-flat: closed under x + y + z; strength 2: balanced on every
        # pair of coordinates (each of the 4 patterns occurs exactly twice)
        s_ = set(pts)
        if len(s_) != 8:
            return False
        if any((x ^ y ^ z) not in s_ for x in pts for y in pts for z in pts):
            return False
        for i in range(5):
            for j in range(i + 1, 5):
                cnt = {}
                for x in pts:
                    key = ((x >> i) & 1, (x >> j) & 1)
                    cnt[key] = cnt.get(key, 0) + 1
                if sorted(cnt.values()) != [2, 2, 2, 2]:
                    return False
        return True

    OA_FLAT_TEST[0] = oa_flat
    for y in range(8):
        assert oa_flat([q >> 3 for q in q_oa if (q & 7) == y])
    woa = walsh_direct_set(q_oa, 8)
    assert all(v % 8 == 0 for v in woa) and any(v % 16 != 0 for v in woa)
    sigma_48 = [(u << 3) | v for u in (0, 1, 2, 4, 8, 16) for v in range(8)]
    assert len(set(sigma_48)) == 48
    assert all(woa[s1 ^ s2] == 0 for i, s1 in enumerate(sigma_48) for s2 in sigma_48[i + 1:])
    diff_oa = {a ^ b for a in q_oa for b in q_oa}
    avail_oa = sorted(set(range(1, 256)) - diff_oa)
    assert len(avail_oa) == 6
    assert sat_has_cayley_clique_at_0(avail_oa, 4) is None
    print("  [PASS] Theorem 3: f_7 and Q_OA verified completely.")


def audit_mutations(bk_restricted, sat_restricted):
    print("=== AUDIT 4: mutation tests ===")
    # 1. Verify our SAT clique solver catches an injected 7-clique in Lambda**
    labels = [0, 4, 2, 1]
    fibers = [
        [16, 17, 18, 19, 20, 21, 22, 23, 36, 37, 44, 45, 52, 53, 60, 61],
        [1, 2, 4, 7, 16, 19, 21, 22, 32, 36, 40, 44, 48, 52, 56, 60],
        [4, 7, 13, 14, 21, 22, 28, 31, 32, 34, 36, 38, 40, 42, 44, 46],
        [0, 6, 8, 14, 17, 23, 25, 31, 32, 35, 36, 39, 56, 59, 60, 63],
    ]
    lam = sorted((labels[i] << 6) | x for i, fib in enumerate(fibers) for x in fib)
    wl = walsh_direct_set(lam, 9)
    supp_nz = [u for u in range(1, 512) if wl[u] != 0]
    clq6 = [0, 1, 2, 64, 130, 449]
    supp_mut = sorted(set(supp_nz) | ({3 ^ c for c in clq6} - {0}))
    assert sat_has_cayley_clique_at_0(supp_mut, 7) is not None
    # 3. Verify Hadamard spectral checker fails when 1 point of E_8 is changed
    e8 = [
        0, 39, 43, 45, 51, 53, 62, 71, 75, 77, 83, 85, 89, 94, 96, 121,
        135, 153, 158, 160, 170, 172, 178, 180, 185, 192, 202, 204, 210, 212, 231, 254,
        263, 281, 286, 288, 298, 300, 306, 308, 313, 320, 330, 332, 338, 340, 359, 382,
        384, 423, 427, 429, 435, 437, 446, 455, 459, 461, 467, 469, 473, 478, 480, 505,
    ]
    e8_bad = list(e8)
    e8_bad[0] = 1
    assert not check_hadamard_spectral(e8_bad, lam)
    # 4. Verify Q* SAT clique solver catches an injected 5-clique
    q_star = [
        0, 6, 7, 19, 22, 23, 29, 30, 34, 41, 42, 43, 44, 49, 56, 63,
        72, 76, 79, 80, 83, 89, 90, 91, 97, 98, 100, 101, 110, 116, 117, 125,
        131, 134, 135, 141, 142, 144, 150, 151, 161, 168, 175, 178, 185, 186, 187, 188,
        192, 195, 201, 202, 203, 216, 220, 223, 228, 229, 237, 241, 242, 244, 245, 254,
    ]
    wq = walsh_direct_set(q_star, 8)
    sq_nz = [u for u in range(1, 256) if wq[u] != 0]
    sq_mut = sorted(set(sq_nz) | ({1 ^ c for c in (0, 34, 70, 100)} - {0}))
    assert sat_has_cayley_clique_at_0(sq_mut, 5) is not None
    # 4. A 33rd frequency added to the 32-member family breaks orthogonality
    fam_bad = list(range(32)) + [64]
    assert any(wq[a ^ b] != 0 for a in fam_bad for b in fam_bad if a != b)
    # 5. Replacing the basis vector 144 of H by 128 weakens the coset bound beyond 32
    zero_nz = set(u for u in range(1, 256) if wq[u] == 0)
    Hb = {0}
    for b in (1, 2, 36, 104, 128):
        Hb |= {x ^ b for x in Hb}
    assert bk_restricted(sorted(Hb & zero_nz), zero_nz) * 8 > 32
    assert sat_restricted(sorted(Hb & zero_nz), zero_nz, 5)
    # 6. A 3-flat that is not an OA(8,5,2,2) is rejected by the fiber test of audit 3
    assert not OA_FLAT_TEST[0]([0, 1, 2, 3, 4, 5, 6, 7])
    print("  [PASS] 6/6 mutations caught.")


if __name__ == "__main__":
    audit_theorem_1()
    bk_r, sat_r = audit_theorem_2()
    audit_theorem_3()
    audit_mutations(bk_r, sat_r)
    print("[OK] ALL INDEPENDENT CHECKS COMPLETED.")
