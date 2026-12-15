#!/usr/bin/env python3
"""
Independent Python 3 stdlib verifier (Part 2):
  100% from-scratch pure Python 3 stdlib (zero numpy, zero float, <= 4 worker processes):
    1. Enumerates S_{5,5,d} / G_{5,5} for d = 1..7 (independently verifying 1, 2, 6, 19, 80, 481, 4825).
    2. Proves |S_10(T_5 / F_2)| = 0 from scratch (hence R_{F_2}(T_5) >= 11).
    3. Extends max-rank >= 4 parents to S_{5,5,8}^{rk5} / G_{5,5} (independently verifying 35,107).
    4. Runs Covanov Algorithm 6 from scratch and expands orbits under Stab(T_5) (order 4,096)
       to recover ALL 146,944 subspaces in S_11(T_5 / F_2) (matching Covanov Table 6!).
    5. Audits exact orbit counts and Orbit-Stabilizer closure under:
         - Stab(T_5) [with tr, 4,096] -> 128 orbits
         - Stab(T_5) [no tr,   2,048] -> 212 orbits
         - H_lift    [with tr,   512] -> 658 orbits
         - H_lift    [no tr,     256] -> 1,144 orbits
         - Stab(Span(I, N))  [    32] -> 6,960 orbits
         - One-sided P=I     [    16] -> 11,424 orbits (Covanov Table 6!)
         - One-sided Q=I     [    16] -> 11,424 orbits (Covanov Table 6!)
    6. Cross-checks 100% set equality of all 146,944 subspaces against scout-b's
       cpp/orbits_128_stab.txt and cpp/orbits_658_hlift.txt!
    7. Saves independently computed py_orbits_658_hlift.txt for Part 3.
"""

import multiprocessing as mp
import os
import sys
import time

NWORKERS = 4  # Strict CPU cap <= 4 processes

# ============================================================================
# Precomputed exact F_2^5 lookup tables (5-lookup exact 5x5 matrix rank!)
# ============================================================================
POP32 = tuple(bin(x).count("1") for x in range(32))
MSB32 = tuple(x.bit_length() - 1 for x in range(32))
CTZ32 = tuple((x & -x).bit_length() - 1 if x else 0 for x in range(32))
PAR32 = tuple(bin(x).count("1") & 1 for x in range(32))


def _build_subspace5_tables():
    """
    Build exact transition automaton over all 374 subspaces of F_2^5.
    Every subspace state is represented by its canonical sorted RREF tuple.
    TRANS[state * 32 + row] = next_state * 32.
    DIM[state] = dim(subspace).
    """
    def rref5(vecs):
        b = []
        for v in vecs:
            for x in b:
                px = x.bit_length() - 1
                if (v >> px) & 1:
                    v ^= x
            if v:
                pv = v.bit_length() - 1
                b = [x ^ v if ((x >> pv) & 1) else x for x in b]
                b.append(v)
                b.sort(reverse=True)
        return tuple(b)

    states = {(): 0}
    state_list = [()]
    q_idx = 0
    trans = []
    while q_idx < len(state_list):
        st = state_list[q_idx]
        q_idx += 1
        row_out = [0] * 32
        for v in range(32):
            nxt = st if v == 0 else rref5(st + (v,))
            nid = states.get(nxt)
            if nid is None:
                nid = len(state_list)
                states[nxt] = nid
                state_list.append(nxt)
            row_out[v] = nid * 32
        trans.extend(row_out)
    assert len(state_list) == 374
    dims = tuple(len(st) for st in state_list)
    return tuple(trans), dims


SUB5_TRANS, SUB5_DIM = _build_subspace5_tables()


def mat_rank5(m: int, _T=SUB5_TRANS, _D=SUB5_DIM) -> int:
    s = _T[m & 31]
    s = _T[s + ((m >> 5) & 31)]
    s = _T[s + ((m >> 10) & 31)]
    s = _T[s + ((m >> 15) & 31)]
    return _D[_T[s + (m >> 20)] >> 5]


def outer_prod5(u: int, v: int) -> int:
    m = 0
    if u & 1:
        m |= v
    if u & 2:
        m |= v << 5
    if u & 4:
        m |= v << 10
    if u & 8:
        m |= v << 15
    if u & 16:
        m |= v << 20
    return m


# Precompute all 961 nonzero rank-1 5x5 matrices
ALL_G = []
ALL_G_U = []
ALL_G_V = []
for _u in range(1, 32):
    for _v in range(1, 32):
        ALL_G.append(outer_prod5(_u, _v))
        ALL_G_U.append(_u)
        ALL_G_V.append(_v)
ALL_G = tuple(ALL_G)
ALL_G_U = tuple(ALL_G_U)
ALL_G_V = tuple(ALL_G_V)

# Precompute transpose lookup per row (5 tables of 32 ints)
TR_ROW = tuple(
    tuple(
        sum((1 << (5 * j + i)) for j in range(5) if (r >> j) & 1)
        for r in range(32)
    )
    for i in range(5)
)


def transpose5(m: int, _TR=TR_ROW) -> int:
    return (
        _TR[0][m & 31]
        | _TR[1][(m >> 5) & 31]
        | _TR[2][(m >> 10) & 31]
        | _TR[3][(m >> 15) & 31]
        | _TR[4][m >> 20]
    )


def mul5(a: int, b: int) -> int:
    b0 = b & 31
    b1 = (b >> 5) & 31
    b2 = (b >> 10) & 31
    b3 = (b >> 15) & 31
    b4 = (b >> 20) & 31
    out = 0
    for i in range(5):
        ar = (a >> (5 * i)) & 31
        if ar:
            cr = 0
            if ar & 1:
                cr ^= b0
            if ar & 2:
                cr ^= b1
            if ar & 4:
                cr ^= b2
            if ar & 8:
                cr ^= b3
            if ar & 16:
                cr ^= b4
            out |= cr << (5 * i)
    return out


def inv5(m: int) -> int:
    L = [(m >> (5 * i)) & 31 for i in range(5)]
    R = [1 << i for i in range(5)]
    for c in range(5):
        piv = -1
        for r in range(c, 5):
            if (L[r] >> c) & 1:
                piv = r
                break
        assert piv != -1
        L[c], L[piv] = L[piv], L[c]
        R[c], R[piv] = R[piv], R[c]
        Lc = L[c]
        Rc = R[c]
        for r in range(5):
            if r != c and ((L[r] >> c) & 1):
                L[r] ^= Lc
                R[r] ^= Rc
    return R[0] | (R[1] << 5) | (R[2] << 10) | (R[3] << 15) | (R[4] << 20)


def mat_vec5(m: int, x: int, _P=PAR32) -> int:
    out = 0
    if _P[(m & 31) & x]:
        out |= 1
    if _P[((m >> 5) & 31) & x]:
        out |= 2
    if _P[((m >> 10) & 31) & x]:
        out |= 4
    if _P[((m >> 15) & 31) & x]:
        out |= 8
    if _P[(m >> 20) & x]:
        out |= 16
    return out


def rank4_kernels(m: int):
    def rker(mat):
        rows = [(mat >> (5 * i)) & 31 for i in range(5)]
        piv_col = [0] * 5
        rk = 0
        is_piv = 0
        for c in range(5):
            piv = -1
            for r in range(rk, 5):
                if (rows[r] >> c) & 1:
                    piv = r
                    break
            if piv == -1:
                continue
            rows[rk], rows[piv] = rows[piv], rows[rk]
            rrk = rows[rk]
            for r in range(5):
                if r != rk and ((rows[r] >> c) & 1):
                    rows[r] ^= rrk
            piv_col[rk] = c
            rk += 1
            is_piv |= 1 << c
        assert rk == 4
        free_c = CTZ32[(~is_piv) & 31]
        v = 1 << free_c
        for r in range(4):
            if (rows[r] >> free_c) & 1:
                v |= 1 << piv_col[r]
        return v

    return rker(transpose5(m)), rker(m)


ODD_MASK5 = tuple(
    sum(1 << x for x in range(1, 32) if PAR32[k & x])
    for k in range(32)
)


def rref25(gens):
    b = []
    p = []
    for v in gens:
        for x, px in zip(b, p):
            if (v >> px) & 1:
                v ^= x
        if v:
            pv = v.bit_length() - 1
            for i in range(len(b)):
                if (b[i] >> pv) & 1:
                    b[i] ^= v
            b.append(v)
            p.append(pv)
            order = sorted(range(len(b)), key=lambda i: p[i], reverse=True)
            b = [b[i] for i in order]
            p = [p[i] for i in order]
    return tuple(b), tuple(p)


def reduce25(basis, pivs, v: int) -> int:
    for b, p in zip(basis, pivs):
        if (v >> p) & 1:
            v ^= b
    return v


def vec_mask_rank5(mask: int) -> int:
    s = 0
    m = mask >> 1
    x = 1
    while m:
        lsb = m & -m
        bit_idx = lsb.bit_length()  # since m = mask >> 1, vector is bit_idx
        s = SUB5_TRANS[s + bit_idx]
        if SUB5_DIM[s >> 5] == 5:
            return 5
        m ^= lsb
    return SUB5_DIM[s >> 5]


def apply_mat5_cols(Pcol, Qcol, m: int) -> int:
    # Build Qmap[0..31] on the fly? Better: precompute Qmap when building Autom!
    out = 0
    for i in range(5):
        r = (m >> (5 * i)) & 31
        if r:
            qv = 0
            if r & 1:
                qv ^= Qcol[0]
            if r & 2:
                qv ^= Qcol[1]
            if r & 4:
                qv ^= Qcol[2]
            if r & 8:
                qv ^= Qcol[3]
            if r & 16:
                qv ^= Qcol[4]
            out ^= outer_prod5(Pcol[i], qv)
    return out


def make_autom_tables(Pcol, Qcol, tr_flag):
    """Precompute 5x32 lookup tables so applying autom to ANY 5x5 matrix is 5 table lookups + 4 XORs!"""
    qmap = [0] * 32
    for v in range(1, 32):
        lsb = v & -v
        idx = lsb.bit_length() - 1
        qmap[v] = qmap[v ^ lsb] ^ Qcol[idx]
    row_tbl = tuple(
        tuple(outer_prod5(Pcol[i], qmap[r]) for r in range(32))
        for i in range(5)
    )
    return (row_tbl, tr_flag)


def apply_autom_fast(aut, m: int) -> int:
    row_tbl, tr_flag = aut
    if tr_flag:
        m = transpose5(m)
    return (
        row_tbl[0][m & 31]
        ^ row_tbl[1][(m >> 5) & 31]
        ^ row_tbl[2][(m >> 10) & 31]
        ^ row_tbl[3][(m >> 15) & 31]
        ^ row_tbl[4][m >> 20]
    )


# ============================================================================
# Subspace representation with lazy WL colors & sound exact G_{5,5} isomorphism
# ============================================================================
MASK64 = (1 << 64) - 1


def splitmix64(x: int) -> int:
    x = (x + 0x9E3779B97F4A7C15) & MASK64
    x = ((x ^ (x >> 30)) * 0xBF58476D1CE4E5B9) & MASK64
    x = ((x ^ (x >> 27)) * 0x94D049BB133111EB) & MASK64
    return (x ^ (x >> 31)) & MASK64


class Subspace5:
    __slots__ = (
        "dim", "basis", "pivs", "maskL", "maskR", "activeU", "activeV",
        "rkU", "rkV", "n_r1", "rk_hist", "cheap_key", "sigU", "sigV",
    )

    def __init__(self, basis, pivs, maskL, maskR, n_r1, rk_hist):
        self.dim = len(basis)
        self.basis = basis
        self.pivs = pivs
        self.maskL = maskL
        self.maskR = maskR
        self.n_r1 = n_r1
        self.rk_hist = rk_hist
        aU = 0
        dU = []
        for u in range(1, 32):
            ml = maskL[u]
            if ml:
                aU |= 1 << u
                dU.append(bin(ml).count("1"))
        aV = 0
        dV = []
        for v in range(1, 32):
            mr = maskR[v]
            if mr:
                aV |= 1 << v
                dV.append(bin(mr).count("1"))
        self.activeU = aU
        self.activeV = aV
        self.rkU = vec_mask_rank5(aU)
        self.rkV = vec_mask_rank5(aV)
        dU.sort()
        dV.sort()
        pU = (self.rkU, tuple(dU))
        pV = (self.rkV, tuple(dV))
        self.cheap_key = (self.dim, rk_hist, n_r1, pU if pU <= pV else pV, pV if pU <= pV else pU)
        self.sigU = None
        self.sigV = None

    def ensure_wl(self):
        if self.sigU is not None:
            return
        mL = self.maskL
        mR = self.maskR
        cU = [0] + [splitmix64(1000 + bin(mL[u]).count("1")) for u in range(1, 32)]
        cV = [0] + [splitmix64(1000 + bin(mR[v]).count("1")) for v in range(1, 32)]
        actU_list = [u for u in range(1, 32) if (self.activeU >> u) & 1]
        actV_list = [v for v in range(1, 32) if (self.activeV >> v) & 1]
        for _ in range(2):
            nU = [0] * 32
            nV = [0] * 32
            for u in range(1, 32):
                acc_bip = 0
                m = mL[u]
                while m:
                    lsb = m & -m
                    v = lsb.bit_length() - 1
                    acc_bip = (acc_bip + splitmix64(cV[v] ^ 0x123456789ABCDEF0)) & MASK64
                    m ^= lsb
                acc_xor = 0
                mlu = mL[u]
                for u2 in actU_list:
                    if u2 == u:
                        continue
                    term = cU[u2] ^ ((cU[u ^ u2] * 0x9E3779B97F4A7C15) & MASK64) ^ (bin(mlu & mL[u2]).count("1") << 32)
                    acc_xor = (acc_xor + splitmix64(term & MASK64)) & MASK64
                nU[u] = splitmix64(cU[u] ^ ((acc_bip * 0x517CC1B727220A95) & MASK64) ^ ((acc_xor * 0x94D049BB133111EB) & MASK64))
            for v in range(1, 32):
                acc_bip = 0
                m = mR[v]
                while m:
                    lsb = m & -m
                    u = lsb.bit_length() - 1
                    acc_bip = (acc_bip + splitmix64(cU[u] ^ 0x123456789ABCDEF0)) & MASK64
                    m ^= lsb
                acc_xor = 0
                mrv = mR[v]
                for v2 in actV_list:
                    if v2 == v:
                        continue
                    term = cV[v2] ^ ((cV[v ^ v2] * 0x9E3779B97F4A7C15) & MASK64) ^ (bin(mrv & mR[v2]).count("1") << 32)
                    acc_xor = (acc_xor + splitmix64(term & MASK64)) & MASK64
                nV[v] = splitmix64(cV[v] ^ ((acc_bip * 0x517CC1B727220A95) & MASK64) ^ ((acc_xor * 0x94D049BB133111EB) & MASK64))
            cU = nU
            cV = nV
        self.sigU = tuple(cU)
        self.sigV = tuple(cV)


def build_subspace_from_gens(gens) -> Subspace5:
    basis, pivs = rref25(gens)
    dim = len(basis)
    # Build syndromes: syn[p] = reduce25(1 << p)
    syn = [1 << p for p in range(25)]
    for b, pv in zip(basis, pivs):
        syn[pv] = b ^ (1 << pv)
    row_syn = [[0] * 32 for _ in range(5)]
    for i in range(5):
        rs = row_syn[i]
        base = 5 * i
        for v in range(1, 32):
            lsb = v & -v
            rs[v] = rs[v ^ lsb] ^ syn[base + lsb.bit_length() - 1]
    maskL = [0] * 32
    maskR = [0] * 32
    n_r1 = 0
    for u in range(1, 32):
        # Compute 5 column syndromes for u, find kernel in F_2^5
        cols = [0, 0, 0, 0, 0]
        uu = u
        while uu:
            lsb = uu & -uu
            i = lsb.bit_length() - 1
            base = 5 * i
            cols[0] ^= syn[base]
            cols[1] ^= syn[base + 1]
            cols[2] ^= syn[base + 2]
            cols[3] ^= syn[base + 3]
            cols[4] ^= syn[base + 4]
            uu ^= lsb
        # Tiny 5-vector kernel
        cb = []
        comb = []
        cpiv = []
        ker = []
        for j in range(5):
            vec = cols[j]
            c = 1 << j
            for k in range(len(cb)):
                if (vec >> cpiv[k]) & 1:
                    vec ^= cb[k]
                    c ^= comb[k]
            if vec:
                cb.append(vec)
                comb.append(c)
                cpiv.append(vec.bit_length() - 1)
            else:
                ker.append(c)
        if ker:
            vs = [0]
            for kv in ker:
                vs.extend([x ^ kv for x in vs])
            ml = 0
            bit_u = 1 << u
            for v in vs[1:]:
                ml |= 1 << v
                maskR[v] |= bit_u
                n_r1 += 1
            maskL[u] = ml

    # Compute rk_hist
    nmat = 1 << dim
    mats = [0] * nmat
    rk_hist = [0, 0, 0, 0, 0, 0]
    rk_hist[0] = 1
    _mr = mat_rank5
    for mask in range(1, nmat):
        lsb = mask & -mask
        m = mats[mask ^ lsb] ^ basis[lsb.bit_length() - 1]
        mats[mask] = m
        rk_hist[_mr(m)] += 1
    return Subspace5(basis, pivs, tuple(maskL), tuple(maskR), n_r1, tuple(rk_hist))


def build_child_subspace(parent: Subspace5, parent_mats, g: int, extra_uv) -> Subspace5:
    """Fast O(128) construction of W2 = parent + span(g) using precomputed coset rank-1 list!"""
    basis, pivs = rref25(parent.basis + (g,))
    maskL = list(parent.maskL)
    maskR = list(parent.maskR)
    for u, v in extra_uv:
        maskL[u] |= 1 << v
        maskR[v] |= 1 << u
    n_r1 = parent.n_r1 + len(extra_uv)
    rk_hist = list(parent.rk_hist)
    _mr = mat_rank5
    for m in parent_mats:
        rk_hist[_mr(m ^ g)] += 1
    return Subspace5(basis, pivs, tuple(maskL), tuple(maskR), n_r1, tuple(rk_hist))


def transpose_subspace(W: Subspace5) -> Subspace5:
    basis, pivs = rref25([transpose5(b) for b in W.basis])
    Wt = Subspace5(basis, pivs, W.maskR, W.maskL, W.n_r1, W.rk_hist)
    if W.sigU is not None:
        Wt.sigU = W.sigV
        Wt.sigV = W.sigU
    return Wt


def _pick_basis(active1, s1, active2, s2, rk):
    by_sig2 = {}
    for x in range(1, 32):
        if (active2 >> x) & 1:
            by_sig2.setdefault(s2[x], []).append(x)
    order = []
    for x in range(1, 32):
        if (active1 >> x) & 1:
            c = by_sig2.get(s1[x])
            if not c:
                return None
            order.append((len(c), x))
    order.sort()
    b1 = []
    cands = []
    rb = []
    rp = []
    for _, x in order:
        v = x
        for rv, p in zip(rb, rp):
            if (v >> p) & 1:
                v ^= rv
        if v:
            rb.append(v)
            rp.append(v.bit_length() - 1)
            b1.append(x)
            cands.append(by_sig2[s1[x]])
            if len(b1) == rk:
                return b1, cands
    return None


def is_iso_direct(W1: Subspace5, W2: Subspace5) -> bool:
    if W1.dim != W2.dim or W1.n_r1 != W2.n_r1 or W1.rkU != W2.rkU or W1.rkV != W2.rkV:
        return False
    if W1.rk_hist != W2.rk_hist:
        return False
    W1.ensure_wl()
    W2.ensure_wl()
    pU = _pick_basis(W1.activeU, W1.sigU, W2.activeU, W2.sigU, W1.rkU)
    if pU is None:
        return False
    pV = _pick_basis(W1.activeV, W1.sigV, W2.activeV, W2.sigV, W1.rkV)
    if pV is None:
        return False
    bU, candU = pU
    bV, candV = pV
    prodU = 1
    for c in candU:
        prodU *= len(c)
    prodV = 1
    for c in candV:
        prodV *= len(c)

    if prodU <= prodV:
        bA, cA, mA1, mA2, sA1, sA2 = bU, candU, W1.maskL, W2.maskL, W1.sigU, W2.sigU
        bB, cB, mB1, mB2, sB1, sB2 = bV, candV, W1.maskR, W2.maskR, W1.sigV, W2.sigV
    else:
        bA, cA, mA1, mA2, sA1, sA2 = bV, candV, W1.maskR, W2.maskR, W1.sigV, W2.sigV
        bB, cB, mB1, mB2, sB1, sB2 = bU, candU, W1.maskL, W2.maskL, W1.sigU, W2.sigU

    rkA, rkB = len(bA), len(bB)
    nA, nB = 1 << rkA, 1 << rkB
    srcA = [0] * nA
    srcB = [0] * nB
    for m in range(1, nA):
        lsb = m & -m
        srcA[m] = srcA[m ^ lsb] ^ bA[lsb.bit_length() - 1]
    for m in range(1, nB):
        lsb = m & -m
        srcB[m] = srcB[m ^ lsb] ^ bB[lsb.bit_length() - 1]
    mapA = [0] * nA
    mapB = [0] * nB
    fullMapA = [0] * 32

    def dfsB(depth, usedB):
        if depth == rkB:
            return True
        half = 1 << depth
        bd = bB[depth]
        for y in cB[depth]:
            if (usedB >> y) & 1:
                continue
            ok = True
            nu = usedB
            for m in range(half):
                x1 = srcB[m] ^ bd
                x2 = mapB[m] ^ y
                mapB[m | half] = x2
                nu |= 1 << x2
                if sB1[x1] != sB2[x2]:
                    ok = False
                    break
                adj1 = mB1[x1]
                adj2 = mB2[x2]
                if bin(adj1).count("1") != bin(adj2).count("1"):
                    ok = False
                    break
                mapped = 0
                a = adj1
                while a:
                    lsb = a & -a
                    mapped |= 1 << fullMapA[lsb.bit_length() - 1]
                    a ^= lsb
                if mapped != adj2:
                    ok = False
                    break
            if ok and dfsB(depth + 1, nu):
                return True
        return False

    def dfsA(depth, usedA):
        if depth == rkA:
            for m in range(1, nA):
                fullMapA[srcA[m]] = mapA[m]
            return dfsB(0, 1)
        half = 1 << depth
        bd = bA[depth]
        for y in cA[depth]:
            if (usedA >> y) & 1:
                continue
            ok = True
            nu = usedA
            for m in range(half):
                x1 = srcA[m] ^ bd
                x2 = mapA[m] ^ y
                mapA[m | half] = x2
                nu |= 1 << x2
                if sA1[x1] != sA2[x2]:
                    ok = False
                    break
                if bin(mA1[x1]).count("1") != bin(mA2[x2]).count("1"):
                    ok = False
                    break
            if not ok:
                continue
            for m1 in range(half, 2 * half):
                a1 = mA1[srcA[m1]]
                if not a1:
                    continue
                a2 = mA2[mapA[m1]]
                for m0 in range(1, half):
                    if bin(a1 & mA1[srcA[m0]]).count("1") != bin(a2 & mA2[mapA[m0]]).count("1"):
                        ok = False
                        break
                if not ok:
                    break
            if ok and dfsA(depth + 1, nu):
                return True
        return False

    return dfsA(0, 1)


def is_iso_tr(W1: Subspace5, W2: Subspace5) -> bool:
    if W1.cheap_key != W2.cheap_key:
        return False
    if is_iso_direct(W1, W2):
        return True
    return is_iso_direct(transpose_subspace(W1), W2)


def find_some_automs(W: Subspace5, max_automs: int = 128):
    W.ensure_wl()
    res = []

    def complete_basis(b):
        full = list(b)
        rb = []
        rp = []
        for x in b:
            v = x
            for rv, p in zip(rb, rp):
                if (v >> p) & 1:
                    v ^= rv
            rb.append(v)
            rp.append(v.bit_length() - 1)
        for e in range(5):
            if len(full) == 5:
                break
            x = 1 << e
            v = x
            for rv, p in zip(rb, rp):
                if (v >> p) & 1:
                    v ^= rv
            if v:
                rb.append(v)
                rp.append(v.bit_length() - 1)
                full.append(x)
        return full

    def build_col_mat(src, dst):
        S = list(src)
        D = list(dst)
        for col in range(5):
            piv = -1
            for r in range(col, 5):
                if (S[r] >> col) & 1:
                    piv = r
                    break
            assert piv != -1
            S[col], S[piv] = S[piv], S[col]
            D[col], D[piv] = D[piv], D[col]
            for r in range(5):
                if r != col and ((S[r] >> col) & 1):
                    S[r] ^= S[col]
                    D[r] ^= D[col]
        return tuple(D)

    def collect(W1, W2, tr_flag):
        if W1.rkU != W2.rkU or W1.rkV != W2.rkV:
            return
        pU = _pick_basis(W1.activeU, W1.sigU, W2.activeU, W2.sigU, W1.rkU)
        pV = _pick_basis(W1.activeV, W1.sigV, W2.activeV, W2.sigV, W1.rkV)
        if pU is None or pV is None:
            return
        bU, candU = pU
        bV, candV = pV
        fullU = complete_basis(bU)
        fullV = complete_basis(bV)
        rkU, rkV = len(bU), len(bV)
        nU, nV = 1 << rkU, 1 << rkV
        srcU = [0] * nU
        srcV = [0] * nV
        for m in range(1, nU):
            lsb = m & -m
            srcU[m] = srcU[m ^ lsb] ^ bU[lsb.bit_length() - 1]
        for m in range(1, nV):
            lsb = m & -m
            srcV[m] = srcV[m ^ lsb] ^ bV[lsb.bit_length() - 1]
        mapU = [0] * nU
        mapV = [0] * nV
        fullMapU = [0] * 32
        dstU = [0] * rkU
        dstV = [0] * rkV

        def dfsV(depth, usedV):
            if len(res) >= max_automs:
                return
            if depth == rkV:
                Pcol = build_col_mat(fullU, complete_basis(dstU))
                Qcol = build_col_mat(fullV, complete_basis(dstV))
                aut = make_autom_tables(Pcol, Qcol, tr_flag)
                # Verify automorphism strictly stabilizes W!
                for b in W.basis:
                    assert reduce25(W.basis, W.pivs, apply_autom_fast(aut, b)) == 0
                res.append(aut)
                return
            half = 1 << depth
            bd = bV[depth]
            for y in candV[depth]:
                if len(res) >= max_automs:
                    return
                if (usedV >> y) & 1:
                    continue
                ok = True
                nu = usedV
                for m in range(half):
                    x1 = srcV[m] ^ bd
                    x2 = mapV[m] ^ y
                    mapV[m | half] = x2
                    nu |= 1 << x2
                    if W1.sigV[x1] != W2.sigV[x2]:
                        ok = False
                        break
                    adj1 = W1.maskR[x1]
                    adj2 = W2.maskR[x2]
                    if bin(adj1).count("1") != bin(adj2).count("1"):
                        ok = False
                        break
                    mapped = 0
                    a = adj1
                    while a:
                        lsb = a & -a
                        mapped |= 1 << fullMapU[lsb.bit_length() - 1]
                        a ^= lsb
                    if mapped != adj2:
                        ok = False
                        break
                if ok:
                    dstV[depth] = y
                    dfsV(depth + 1, nu)

        def dfsU(depth, usedU):
            if len(res) >= max_automs:
                return
            if depth == rkU:
                for m in range(1, nU):
                    fullMapU[srcU[m]] = mapU[m]
                dfsV(0, 1)
                return
            half = 1 << depth
            bd = bU[depth]
            for y in candU[depth]:
                if len(res) >= max_automs:
                    return
                if (usedU >> y) & 1:
                    continue
                ok = True
                nu = usedU
                for m in range(half):
                    x1 = srcU[m] ^ bd
                    x2 = mapU[m] ^ y
                    mapU[m | half] = x2
                    nu |= 1 << x2
                    if W1.sigU[x1] != W2.sigU[x2]:
                        ok = False
                        break
                    if bin(W1.maskL[x1]).count("1") != bin(W2.maskL[x2]).count("1"):
                        ok = False
                        break
                if not ok:
                    continue
                for m1 in range(half, 2 * half):
                    a1 = W1.maskL[srcU[m1]]
                    if not a1:
                        continue
                    a2 = W2.maskL[mapU[m1]]
                    for m0 in range(1, half):
                        if bin(a1 & W1.maskL[srcU[m0]]).count("1") != bin(a2 & W2.maskL[mapU[m0]]).count("1"):
                            ok = False
                            break
                    if not ok:
                        break
                if ok:
                    dstU[depth] = y
                    dfsU(depth + 1, nu)

        dfsU(0, 1)

    collect(W, W, False)
    if len(res) < max_automs:
        collect(transpose_subspace(W), W, True)
    return res


def has_rank1_basis_fast(V_basis, V_pivs) -> bool:
    dim = len(V_basis)
    syn = [1 << p for p in range(25)]
    for b, pv in zip(V_basis, V_pivs):
        syn[pv] = b ^ (1 << pv)
    r1_b = []
    r1_p = []
    for u in range(1, 32):
        cols = [0, 0, 0, 0, 0]
        uu = u
        while uu:
            lsb = uu & -uu
            i = lsb.bit_length() - 1
            base = 5 * i
            cols[0] ^= syn[base]
            cols[1] ^= syn[base + 1]
            cols[2] ^= syn[base + 2]
            cols[3] ^= syn[base + 3]
            cols[4] ^= syn[base + 4]
            uu ^= lsb
        cb = []
        comb = []
        cpiv = []
        ker = []
        for j in range(5):
            vec = cols[j]
            c = 1 << j
            for k in range(len(cb)):
                if (vec >> cpiv[k]) & 1:
                    vec ^= cb[k]
                    c ^= comb[k]
            if vec:
                cb.append(vec)
                comb.append(c)
                cpiv.append(vec.bit_length() - 1)
            else:
                ker.append(c)
        for kv in ker:
            g = outer_prod5(u, kv)
            for rb, rp in zip(r1_b, r1_p):
                if (g >> rp) & 1:
                    g ^= rb
            if g:
                r1_b.append(g)
                r1_p.append(g.bit_length() - 1)
                if len(r1_b) == dim:
                    return True
    return False


# ============================================================================
# Worker functions for multiprocessing (<= 4 processes)
# ============================================================================
def _expand_batch_worker(args):
    """Expand a chunk of d-dim Subspace5 classes to (d+1)-dim classes, deduplicated locally!"""
    parents_data, require_rk5 = args
    local_buckets = {}  # cheap_key -> list[Subspace5]
    raw_cnt = 0
    built_cnt = 0
    skipped_cnt = 0

    for basis_tup in parents_data:
        W = build_subspace_from_gens(basis_tup)
        dim = W.dim
        # Build all 2^dim matrices of W
        nmat = 1 << dim
        mats = [0] * nmat
        for mask in range(1, nmat):
            lsb = mask & -mask
            mats[mask] = mats[mask ^ lsb] ^ W.basis[lsb.bit_length() - 1]

        already_rk5 = (W.rk_hist[5] > 0)
        can_rk5 = None
        if require_rk5 and not already_rk5:
            can_rk5 = [0] * 32
            for m in mats[1:]:
                if mat_rank5(m) == 4:
                    lk, rk = rank4_kernels(m)
                    um = ODD_MASK5[lk]
                    vm = ODD_MASK5[rk]
                    while um:
                        lsb = um & -um
                        can_rk5[lsb.bit_length() - 1] |= vm
                        um ^= lsb

        # Group ALL 961 rank-1 matrices by their coset modulo W in one single pass!
        by_coset = {}
        Wb, Wp = W.basis, W.pivs
        for idx in range(961):
            g = ALL_G[idx]
            r = reduce25(Wb, Wp, g)
            if r:
                lst = by_coset.get(r)
                if lst is None:
                    by_coset[r] = [(g, ALL_G_U[idx], ALL_G_V[idx])]
                else:
                    lst.append((g, ALL_G_U[idx], ALL_G_V[idx]))

        auts = find_some_automs(W, 128)
        vis = set()
        for r, entries in by_coset.items():
            if r in vis:
                continue
            raw_cnt += 1
            g, gu, gv = entries[0]
            for a in auts:
                r2 = reduce25(Wb, Wp, apply_autom_fast(a, g))
                if r2:
                    vis.add(r2)
            if require_rk5 and not already_rk5 and not ((can_rk5[gu] >> gv) & 1):
                skipped_cnt += 1
                continue
            extra_uv = [(u, v) for (_, u, v) in entries]
            W2 = build_child_subspace(W, mats, g, extra_uv)
            built_cnt += 1
            bkt = local_buckets.get(W2.cheap_key)
            if bkt is None:
                local_buckets[W2.cheap_key] = [W2]
            else:
                dup = False
                for ex in bkt:
                    if is_iso_tr(ex, W2):
                        dup = True
                        break
                if not dup:
                    bkt.append(W2)

    # Return compact (cheap_key, basis) tuples
    out = []
    for ck, lst in local_buckets.items():
        for w in lst:
            out.append((ck, w.basis))
    return out, raw_cnt, built_cnt, skipped_cnt


def _merge_bucket_worker(bucket_bases_list):
    """Deduplicate a group of cheap_key buckets in parallel."""
    kept = []
    for bases in bucket_bases_list:
        if len(bases) == 1:
            kept.append(bases[0])
            continue
        subs = []
        for b in bases:
            w = build_subspace_from_gens(b)
            dup = False
            for ex in subs:
                if is_iso_tr(ex, w):
                    dup = True
                    break
            if not dup:
                subs.append(w)
                kept.append(b)
    return kept


def T_toep_5():
    B = [0] * 5
    for k in range(5):
        m = 0
        for i in range(5 - k):
            m |= 1 << (5 * i + (i + k))
        B[k] = m
    return tuple(B)


def make_J5() -> int:
    J = 0
    for i in range(5):
        J |= 1 << (5 * i + (4 - i))
    return J


DIAG_MASK5 = sum(1 << (5 * i + i) for i in range(5))


def _covanov_alg6_worker(args):
    """Run Covanov Algorithm 6 on a chunk of d-dim classes (d=7 for S_10, d=8 for S_11)."""
    bases_chunk, target_dim = args
    T_toep = T_toep_5()
    Nmat = T_toep[1]
    sols = set()
    nilp_cnt = 0

    for basis_tup in bases_chunk:
        W = build_subspace_from_gens(basis_tup)
        if W.rk_hist[5] == 0 or W.rk_hist[4] == 0:
            continue
        dim = W.dim
        nmat = 1 << dim
        mats = [0] * nmat
        inv_m = []
        rk4_m = []
        for mask in range(1, nmat):
            lsb = mask & -mask
            m = mats[mask ^ lsb] ^ W.basis[lsb.bit_length() - 1]
            mats[mask] = m
            rk = mat_rank5(m)
            if rk == 5:
                inv_m.append(mask)
            elif rk == 4:
                rk4_m.append(mask)

        if target_dim == 11:
            auts = find_some_automs(W, 64)
            if len(auts) > 1:
                vis_m = set()
                rep_inv = []
                for im in inv_m:
                    m = mats[im]
                    if m in vis_m:
                        continue
                    rep_inv.append(im)
                    for a in auts:
                        vis_m.add(apply_autom_fast(a, m))
            else:
                rep_inv = inv_m
        else:
            rep_inv = inv_m

        W1 = [0] * nmat
        for im in rep_inv:
            pinv = inv5(mats[im])
            B1 = [mul5(pinv, W.basis[k]) for k in range(dim)]
            W1[0] = 0
            for mask in range(1, nmat):
                lsb = mask & -mask
                W1[mask] = W1[mask ^ lsb] ^ B1[lsb.bit_length() - 1]
            for nm in rk4_m:
                A = W1[nm]
                if bin(A & DIAG_MASK5).count("1") & 1:
                    continue
                A2 = mul5(A, A)
                A4 = mul5(A2, A2)
                if A4 == 0 or mul5(A4, A) != 0:
                    continue
                nilp_cnt += 1
                cols = [0] * 5
                for e in range(5):
                    v = 1 << e
                    if mat_vec5(A4, v) != 0:
                        cols[4] = v
                        for c in range(3, -1, -1):
                            cols[c] = mat_vec5(A, cols[c + 1])
                        break
                P = 0
                for c in range(5):
                    cc = cols[c]
                    for r in range(5):
                        if (cc >> r) & 1:
                            P |= 1 << (5 * r + c)
                Pinv = inv5(P)
                assert mul5(mul5(Pinv, A), P) == Nmat
                gens = list(T_toep) + [mul5(mul5(Pinv, b), P) for b in B1]
                Vb, Vp = rref25(gens)
                if len(Vb) <= target_dim and has_rank1_basis_fast(Vb, Vp):
                    sols.add(Vb)
    return sols, nilp_cnt


def build_stab_toep_5(with_tr: bool):
    T = T_toep_5()
    Tspan = set()
    for mask in range(32):
        v = 0
        for k in range(5):
            if (mask >> k) & 1:
                v ^= T[k]
        Tspan.add(v)
    upper = []
    for mask in range(1024):
        U = 0
        b = 0
        for i in range(5):
            U |= 1 << (5 * i + i)
            for j in range(i + 1, 5):
                if (mask >> b) & 1:
                    U |= 1 << (5 * i + j)
                b += 1
        upper.append(U)
    res = []
    for P in upper:
        for Q in upper:
            if all(mul5(mul5(P, T[k]), Q) in Tspan for k in range(5)):
                res.append((P, Q, False))
                if with_tr:
                    res.append((P, Q, True))
    return res


def build_H_lift_toep_5(with_tr: bool):
    T = T_toep_5()
    units = []
    for mask in range(16):
        U = T[0]
        for k in range(1, 5):
            if (mask >> (k - 1)) & 1:
                U ^= T[k]
        units.append(U)
    res = []
    for P in units:
        for Q in units:
            res.append((P, Q, False))
            if with_tr:
                res.append((P, Q, True))
    return res


def make_stab_fast_table(elem, J5):
    """Precompute 5x32 row lookup table for g(m) = P * (J m^T J if tr else m) * Q."""
    P, Q, tr_J = elem
    if not tr_J:
        # m_ij -> P[:,i] * Q[j,:] => row i of m (mask r) maps to outer_prod(Pcol_i, r*Q)
        row_tbl = []
        for i in range(5):
            pcol = sum((1 << r) for r in range(5) if (P >> (5 * r + i)) & 1)
            q_rows = [(Q >> (5 * j)) & 31 for j in range(5)]
            tbl = [0] * 32
            for rmask in range(1, 32):
                lsb = rmask & -rmask
                j = lsb.bit_length() - 1
                tbl[rmask] = tbl[rmask ^ lsb] ^ outer_prod5(pcol, q_rows[j])
            row_tbl.append(tuple(tbl))
        return tuple(row_tbl), False
    else:
        # J * m^T * J: (i, j) of m goes to (4-j, 4-i) of m'!
        # Wait: simpler: apply transpose5 + J conjugation, or directly build row_tbl on m!
        # Let's build row_tbl DIRECTLY on original m (ZERO transpose needed at call time!!):
        # Bit (i, j) in m goes to E_{4-j, 4-i} in J m^T J, then P E_{4-j, 4-i} Q = Pcol_{4-j} * Qrow_{4-i}!
        pcols = [sum((1 << r) for r in range(5) if (P >> (5 * r + c)) & 1) for c in range(5)]
        qrows = [(Q >> (5 * r)) & 31 for r in range(5)]
        row_tbl = []
        for i in range(5):
            qrow = qrows[4 - i]
            tbl = [0] * 32
            for rmask in range(1, 32):
                lsb = rmask & -rmask
                j = lsb.bit_length() - 1
                tbl[rmask] = tbl[rmask ^ lsb] ^ outer_prod5(pcols[4 - j], qrow)
            row_tbl.append(tuple(tbl))
        return tuple(row_tbl), True


def apply_stab_fast(tbl, V_basis):
    t0, t1, t2, t3, t4 = tbl[0]
    gens = [
        t0[m & 31] ^ t1[(m >> 5) & 31] ^ t2[(m >> 10) & 31] ^ t3[(m >> 15) & 31] ^ t4[m >> 20]
        for m in V_basis
    ]
    b, _ = rref25(gens)
    return b


def expand_orbits_and_audit(raw_sols, pool):
    t0 = time.time()
    J5 = make_J5()
    T_toep = T_toep_5()
    stab_tr = build_stab_toep_5(True)
    stab_no = build_stab_toep_5(False)
    H_tr = build_H_lift_toep_5(True)
    H_no = build_H_lift_toep_5(False)
    assert len(stab_no) == 2048 and len(stab_tr) == 4096
    assert len(H_no) == 256 and len(H_tr) == 512

    stab_tr_fast = [make_stab_fast_table(g, J5) for g in stab_tr]
    # Sanity check make_stab_fast_table against direct mul5!
    sample_V = next(iter(raw_sols))
    for g, tf in zip(stab_tr[:20] + stab_tr[-20:], stab_tr_fast[:20] + stab_tr_fast[-20:]):
        P, Q, tr_J = g
        direct = rref25([mul5(mul5(P, mul5(mul5(J5, transpose5(m)), J5) if tr_J else m), Q) for m in sample_V])[0]
        assert direct == apply_stab_fast(tf, sample_V)

    # Expand all raw_sols under Stab(T_5) [with tr, 4096]
    orbs_stab_tr = []
    orb_stab_tr_sizes = []
    all_sols = set()
    for V in sorted(raw_sols):
        if V in all_sols:
            continue
        orbs_stab_tr.append(V)
        orb = set()
        for tf in stab_tr_fast:
            orb.add(apply_stab_fast(tf, V))
        orb_stab_tr_sizes.append(len(orb))
        all_sols.update(orb)

    assert len(all_sols) == 146944, f"Expected 146944, got {len(all_sols)}"
    assert len(orbs_stab_tr) == 128, f"Expected 128 Stab(tr) orbits, got {len(orbs_stab_tr)}"
    assert sum(orb_stab_tr_sizes) == 146944
    print(f"[4] Expanded S_11(T_5/F_2): |S_11| = {len(all_sols)}, Stab(with-tr, 4096) orbits = {len(orbs_stab_tr)} (sum={sum(orb_stab_tr_sizes)}, {time.time()-t0:.2f}s)", flush=True)

    all_sorted = sorted(all_sols)

    def partition_orbits(grp_elems, label):
        t1 = time.time()
        fast_g = [make_stab_fast_table(g, J5) for g in grp_elems]
        vis = set()
        reps = []
        sizes = []
        for V in all_sorted:
            if V in vis:
                continue
            reps.append(V)
            sz = 0
            for tf in fast_g:
                w = apply_stab_fast(tf, V)
                if w not in vis:
                    vis.add(w)
                    sz += 1
            sizes.append(sz)
        assert sum(sizes) == 146944
        # Check every orbit size divides |grp|
        gord = len(grp_elems)
        for sz in sizes:
            assert gord % sz == 0, f"Orbit size {sz} does not divide group order {gord}!"
        print(f"    {label:32s} (|G|={gord:4d}) -> {len(reps):5d} orbits (Orbit-Stab sum={sum(sizes)}, {time.time()-t1:.2f}s)", flush=True)
        return reps, sizes

    print("[5] Exact Orbit-Stabilizer Audit across all subgroups:", flush=True)
    reps_stab_no, _ = partition_orbits(stab_no, "Stab(T_5) [no-tr]")
    reps_H_tr, sizes_H_tr = partition_orbits(H_tr, "H_lift [with-tr]")
    reps_H_no, _ = partition_orbits(H_no, "H_lift [no-tr]")

    # Subgroups for Covanov Table 6 reconciliation
    T0, T1 = T_toep[0], T_toep[1]
    T01 = T0 ^ T1
    stab_span_IN = [g for g in stab_no if mul5(mul5(g[0], T0), g[1]) in (T0, T1, T01) and mul5(mul5(g[0], T1), g[1]) in (T0, T1, T01)]
    stab_P_eq_I = [g for g in stab_no if g[0] == T0]
    stab_Q_eq_I = [g for g in stab_no if g[1] == T0]
    reps_IN, _ = partition_orbits(stab_span_IN, "Stab(Span(I, N))")
    reps_PI, _ = partition_orbits(stab_P_eq_I, "One-sided units (P=I)")
    reps_QI, _ = partition_orbits(stab_Q_eq_I, "One-sided units (Q=I)")

    assert len(reps_stab_no) == 212
    assert len(reps_H_tr) == 658
    assert len(reps_H_no) == 1144
    assert len(reps_IN) == 6960
    assert len(reps_PI) == 11424
    assert len(reps_QI) == 11424

    # Cross-check 100% set equality against saved C++ orbit files!
    script_dir = os.path.dirname(os.path.abspath(__file__))
    default_ref_dir = os.path.normpath(os.path.join(script_dir, "..", "..", "..", "data", "quintic"))
    cpp_dir = sys.argv[1] if len(sys.argv) > 1 else default_ref_dir
    out_path = sys.argv[2] if len(sys.argv) > 2 else os.path.join(os.getcwd(), "out", "py_orbits_658_hlift.txt")
    for fname, grp, expected_n in [
        ("orbits_128_stab.txt", stab_tr_fast, 128),
        ("orbits_658_hlift.txt", [make_stab_fast_table(g, J5) for g in H_tr], 658),
    ]:
        path = os.path.join(cpp_dir, fname)
        with open(path) as f:
            lines = [ln.strip() for ln in f if ln.strip()]
        n_orbs = int(lines[0])
        assert n_orbs == expected_n
        cpp_expanded = set()
        for ln in lines[1:]:
            parts = ln.split()
            sz_reported = int(parts[0])
            # Convert standard coordinates back to Toeplitz: M_toep = M_std * J5
            v_std = [int(x, 16) for x in parts[1:]]
            v_toep, _ = rref25([mul5(m, J5) for m in v_std])
            assert v_toep in all_sols, f"C++ rep not in our independent S_11!"
            orb = set(apply_stab_fast(tf, v_toep) for tf in grp)
            if sz_reported > 0:
                assert len(orb) == sz_reported, f"Orbit size mismatch: {len(orb)} vs {sz_reported}"
            cpp_expanded.update(orb)
        assert cpp_expanded == all_sols, f"Set mismatch against {fname}: {len(cpp_expanded)} vs {len(all_sols)}"
        print(f"    [EXACT MATCH] 100% set equality (all 146,944 subspaces) verified against {fname}!", flush=True)

    # Save our independently computed 658 H_lift orbits in standard coordinates!
    os.makedirs(os.path.dirname(os.path.abspath(out_path)), exist_ok=True)
    with open(out_path, "w") as f:
        f.write(f"{len(reps_H_tr)}\n")
        for V, sz in zip(reps_H_tr, sizes_H_tr):
            v_std, _ = rref25([mul5(m, J5) for m in V])
            f.write(f"{sz} " + " ".join(f"{x:x}" for x in v_std) + "\n")
    disp_out = os.path.relpath(out_path, os.getcwd()) if os.path.isabs(out_path) else out_path
    print(f"    Saved independent 658 H_lift orbit reps to {disp_out}", flush=True)


def run_step_expand(cur_bases, require_rk5, pool):
    # Split cur_bases into balanced chunks (interleaved so heavy parents spread evenly)
    nchunks = min(len(cur_bases), NWORKERS * 4)
    chunks = [cur_bases[i::nchunks] for i in range(nchunks)]
    tasks = [(ch, require_rk5) for ch in chunks]
    results = pool.map(_expand_batch_worker, tasks)

    by_ck = {}
    tot_raw = tot_built = tot_skip = 0
    for items, rc, bc, sc in results:
        tot_raw += rc
        tot_built += bc
        tot_skip += sc
        for ck, b in items:
            by_ck.setdefault(ck, []).append(b)

    # Deduplicate across chunks by cheap_key in parallel
    bucket_lists = list(by_ck.values())
    mchunks = [bucket_lists[i::NWORKERS] for i in range(NWORKERS)]
    merged_parts = pool.map(_merge_bucket_worker, mchunks)
    nxt = [b for part in merged_parts for b in part]
    return nxt, tot_raw, tot_built, tot_skip


def main():
    t_start = time.time()
    print("=== Target B Independent Pure Python 3 Stdlib S_10 & S_11 Re-Proof ===", flush=True)
    expected_d = {1: 1, 2: 2, 3: 6, 4: 19, 5: 80, 6: 481, 7: 4825}

    with mp.Pool(processes=NWORKERS) as pool:
        cur = [(outer_prod5(1, 1),)]
        print(f"[1] d=1: {len(cur)} class", flush=True)
        for d in range(2, 8):
            t1 = time.time()
            cur, rc, bc, _ = run_step_expand(cur, False, pool)
            assert len(cur) == expected_d[d], f"Mismatch at d={d}: got {len(cur)}, expected {expected_d[d]}"
            print(f"[1] d={d}: {len(cur)} classes (raw={rc}, time={time.time()-t1:.2f}s)", flush=True)

        # 2. Independent proof of |S_10(T_5 / F_2)| = 0
        t2 = time.time()
        nch = NWORKERS * 4
        chunks7 = [(cur[i::nch], 10) for i in range(nch)]
        res10 = pool.map(_covanov_alg6_worker, chunks7)
        sols10 = set()
        nilp10 = 0
        for s, nc in res10:
            sols10.update(s)
            nilp10 += nc
        assert len(sols10) == 0, f"Unexpected S_10 solution!"
        assert nilp10 == 772, f"nilp10={nilp10} (expected 772)"
        print(f"[2] PROVED |S_10(T_5/F_2)| = 0 (nilp_pairs={nilp10}, time={time.time()-t2:.2f}s) => R_{{F_2}}(T_5) >= 11!", flush=True)

        # 3. Extend max_rk >= 4 parents to d = 8 (rk5 filter)
        t3 = time.time()
        parents_rk45 = []
        for b in cur:
            w = build_subspace_from_gens(b)
            if w.rk_hist[5] > 0 or w.rk_hist[4] > 0:
                parents_rk45.append(b)
        assert len(parents_rk45) == 4120, f"Expected 4120 parents, got {len(parents_rk45)}"
        d8, rc8, bc8, sc8 = run_step_expand(parents_rk45, True, pool)
        assert len(d8) == 35107, f"Expected 35107 d=8 rk5 classes, got {len(d8)}"
        print(f"[3] |S_{{5,5,8}}^{{rk5}} / G_{{5,5}}| = {len(d8)} (parents={len(parents_rk45)}, raw={rc8}, skipped={sc8}, built={bc8}, time={time.time()-t3:.2f}s)", flush=True)

        # 4. Run Covanov Algorithm 6 on all 35,107 d=8 rk5 classes -> S_11(T_5/F_2)
        t4 = time.time()
        nch8 = NWORKERS * 8
        chunks8 = [(d8[i::nch8], 11) for i in range(nch8)]
        res11 = pool.map(_covanov_alg6_worker, chunks8)
        raw_sols11 = set()
        nilp11 = 0
        for s, nc in res11:
            raw_sols11.update(s)
            nilp11 += nc
        print(f"[4a] Covanov Alg 6 complete: nilp_pairs={nilp11}, unique_raw_11={len(raw_sols11)} ({time.time()-t4:.2f}s)", flush=True)

        expand_orbits_and_audit(raw_sols11, pool)

    print(f"\nALL PART 2 CHECKS PASSED IN {time.time() - t_start:.2f}s!", flush=True)


if __name__ == "__main__":
    main()
