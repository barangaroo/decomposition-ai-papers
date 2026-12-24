#!/usr/bin/env python3
"""
Standalone independent exact verifier (zero shared code with micro_test.py).

Performs seven independent checks (numbered 1, 1b, 2, 2b, 3, 3b, 4 in the output):
  1. Direct entry-by-entry tensor evaluation over F_101 of the flag identity (17)
     on concrete random order-d tensors (d = 3, 4, 5) with extra dimensions:
     T^{oplus k} equals the sum over the (d-1) mode cuts of the cut tensors, with
     the mode-t vectors of all flags sharing a key bundled into one vector. Mode d
     carries the flag only (no S_r(L;u) step).
  1b. The same over F_101 including the S_r(L;u) step of Section 4.1: block
     coordinates of side L = 2 on every mode, the L^r slices of each cut tensor
     written through an explicit decomposition of S_r(L;U) (Strassen's 7 products
     per 2x2 block for d = 3; the defining decomposition for d = 4, 5), and every
     entry of T^{oplus k} compared.
  2. Explicit end-to-end exact decomposition of P_{d-1}(m) oplus U_{d-1}(2)
     over the finite field F_2 via F_8 (for d=4, m=7) and F_16 (for d=3, m=5).
     First T(eps) of (14) is expanded coefficient by coefficient: the coefficients
     of eps^0..eps^(d-2) must vanish and eps^(d-1) must equal the target. Then it
     explicitly constructs the (m^(d-1)+1) border rank-1 terms over F_{2^e},
     applies exact Lagrange interpolation over F_{2^e} to extract the top
     epsilon^(d-1) coefficient as an EXACT F_{2^e}-decomposition, then applies
     explicit restriction of scalars pi: F_{2^e} -> F_2 to produce pure F_2
     rank-1 tensors and checks every entry of P_{d-1}(m) oplus U_{d-1}(2) over F_2!
  3. Constructive verification of Theorem 4's characteristic-free upper bound
     max_{T in P_d(F_2^n)} R_{s, F_2}(T) <= O_d(n^(d-1)) by explicitly executing
     the decreasing-support elimination over F_2 for (d=3, n=5) and (d=4, n=4).
  2b. A pure F_5 decomposition of P_2(6) oplus U_2(2) with the forced grid
     m = 2d = 6 (via F_25 -> F_5), the case char(K) | (2d-1), after the same
     coefficient-by-coefficient expansion of (14) over F_25.
  3b. The same elimination over F_3 for (d=4, n=3), where char(K) <= d.
  4. Independent 60-digit Decimal verification of every numerical entry in
     Table 2 of the paper (d = 3..8).
"""

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization (-O).")

import itertools
import math
import random
from decimal import Decimal, getcontext


# ---------------------------------------------------------------------------
# Minimal standalone F_{2^e} arithmetic (irreducible polynomials over F_2)
# ---------------------------------------------------------------------------

class GF2Ext:
    def __init__(self, deg: int, mod_poly: int):
        self.deg = deg
        self.size = 1 << deg
        self.mod_poly = mod_poly  # bitmask including 1 << deg

    def add(self, a: int, b: int) -> int:
        return a ^ b

    def mul(self, a: int, b: int) -> int:
        res = 0
        while b:
            if b & 1:
                res ^= a
            b >>= 1
            a <<= 1
            if a & (1 << self.deg):
                a ^= self.mod_poly
        return res

    def pow(self, a: int, e: int) -> int:
        res = 1
        base = a
        while e > 0:
            if e & 1:
                res = self.mul(res, base)
            base = self.mul(base, base)
            e >>= 1
        return res

    def inv(self, a: int) -> int:
        assert a != 0
        # Fermat's little theorem in F_{2^deg}: a^(2^deg - 2)
        res = self.pow(a, self.size - 2)
        assert self.mul(a, res) == 1
        return res


# ---------------------------------------------------------------------------
# Check 1: Concrete entry-by-entry F_101 tensor replay of Theorem 3
# ---------------------------------------------------------------------------

def check_concrete_flag_tensors() -> dict:
    P = 101
    rng = random.Random(20261223)
    cases = [
        (3, 4, [1, 3], 2),  # d=3, k=4, ps=[1,3], extra side g=2
        (4, 5, [1, 1, 3], 2),  # d=4, k=5, ps=[1,1,3], extra side g=2
        (5, 6, [1, 1, 2, 2], 1),  # d=5, k=6, ps=[1,1,2,2], g=1
    ]
    total_entries = 0
    for d, k, ps, g in cases:
        r = d - 1
        # Enumerate flags directly via partitions of [k]
        def enum_parts(rem, sizes):
            if len(sizes) == 1:
                yield (tuple(rem),)
                return
            for c in itertools.combinations(rem, sizes[0]):
                cs = set(c)
                for rest in enum_parts([x for x in rem if x not in cs], sizes[1:]):
                    yield (c,) + rest

        parts = list(enum_parts(list(range(k)), ps))
        N = len(parts)
        flags = []
        flag_to_idx = {}
        for idx, B in enumerate(parts):
            fl = []
            acc = []
            for t in range(r - 1):
                acc = sorted(acc + list(B[t]))
                fl.append(tuple(acc))
            fl = tuple(fl)
            flags.append(fl)
            flag_to_idx[fl] = idx

        # Random tensor T of format (g)^(d-1) x N over F_101
        T = {}
        for x_ext in itertools.product(range(g), repeat=r):
            for f_idx in range(N):
                T[x_ext + (f_idx,)] = rng.randrange(P)

        # Build T^{oplus k} explicitly on (k*g)^(d-1) x (k*N)
        direct_sum = {}
        for copy_i in range(k):
            for x_ext in itertools.product(range(g), repeat=r):
                for f_idx in range(N):
                    coord = tuple(copy_i * g + x_ext[j] for j in range(r)) + (copy_i * N + f_idx,)
                    direct_sum[coord] = T[x_ext + (f_idx,)]

        # Reconstruct via the (d-1) mode cuts directly on concrete vectors!
        # Evaluate the trilinear/multilinear form on ALL basis coordinates by summing cut tensors
        def eval_E_terms(t, l, fl):
            # Returns list of (coeff_sign, tail_tags_(t+1..r), d_tag, d_flag_idx)
            if t == r:
                return [(1, (), l, flag_to_idx[fl])]
            res = [(1, (l,) * (r - t), l, flag_to_idx[fl])]
            # Reconstruct B_{t+1}
            if t == 1:
                prev_set = set(fl[0])
            else:
                prev_set = set(fl[t - 1])
            next_set = set(fl[t]) if t < r - 1 else set(range(k))
            B_next = sorted(next_set - prev_set)
            for u in B_next:
                new_It = tuple(sorted([x for x in fl[t - 1] if x != l] + [u]))
                new_fl = fl[:t - 1] + (new_It,) + fl[t:]
                for sgn, tail, dl, dfi in eval_E_terms(t + 1, l, new_fl):
                    res.append(((-sgn) % P, (u,) + tail, dl, dfi))
            return res

        # Build the exact cut tensors M_1, ..., M_r with arbitrary vectors on the free mode!
        # Mode t (0-indexed: t_idx = t-1) is outside; inside are extra coords x_other (g^(r-1)) and flag key.
        recon = {}

        def add_entry(coord, val):
            if val % P:
                recon[coord] = (recon.get(coord, 0) + val) % P
                if recon[coord] == 0:
                    del recon[coord]

        # Collect distinct cut tensors M_t by their key and verify the free-mode vector bundling!
        cut_tensors = [{} for _ in range(r)]  # cut_tensors[t-1][key] = (list of (sgn, other_tags, d_tag, d_fidx))
        for f_idx, fl in enumerate(flags):
            B = parts[f_idx]
            # t = 1: key = (i, fl)
            for i in B[0]:
                key = (i, fl)
                if key not in cut_tensors[0]:
                    cut_tensors[0][key] = eval_E_terms(1, i, fl)
            # t = 2..r: key = Ip
            for t in range(2, r + 1):
                prev_I = set(fl[t - 3]) if t >= 3 else set()
                for u in B[t - 1]:
                    Itm1_p = tuple(sorted(fl[t - 2] + (u,)))
                    Ip = fl[:t - 2] + (Itm1_p,) + fl[t - 1:]
                    if Ip not in cut_tensors[t - 1]:
                        terms = []
                        for l in Itm1_p:
                            if l not in prev_I:
                                Itm1_l = tuple(x for x in Itm1_p if x != l)
                                fl_l = Ip[:t - 2] + (Itm1_l,) + Ip[t - 1:]
                                for sgn, tail, dl, dfi in eval_E_terms(t, l, fl_l):
                                    terms.append((sgn, (l,) * (t - 1) + tail, dl, dfi))
                        cut_tensors[t - 1][Ip] = terms

        # Now form the actual rank-sum where for EACH fixed (t, key, x_other) there is ONE bundled vector on mode t!
        for t in range(1, r + 1):
            t_idx = t - 1
            for key, terms in cut_tensors[t_idx].items():
                # Identify all (f_idx, tag_u) that invoke this (t, key)
                invokers = []
                if t == 1:
                    i_val, fl_val = key
                    invokers.append((flag_to_idx[fl_val], i_val))
                else:
                    Ip = key
                    prev_I = set(Ip[t - 3]) if t >= 3 else set()
                    for u_val in Ip[t - 2]:
                        if u_val not in prev_I:
                            Itm1_orig = tuple(x for x in Ip[t - 2] if x != u_val)
                            fl_orig = Ip[:t - 2] + (Itm1_orig,) + Ip[t - 1:]
                            invokers.append((flag_to_idx[fl_orig], u_val))

                # For each fixed x_other in [g]^(r-1), compute the SINGLE bundled vector on mode t_idx
                for x_other in itertools.product(range(g), repeat=r - 1):
                    # Bundled mode-t vector v_t[u_tag * g + x_t] = sum over invokers with tag u_tag of T[...]
                    v_t = {}
                    for f_orig, u_tag in invokers:
                        for x_t in range(g):
                            x_full = x_other[:t_idx] + (x_t,) + x_other[t_idx:]
                            coeff = T[x_full + (f_orig,)]
                            if coeff:
                                idx_t = u_tag * g + x_t
                                v_t[idx_t] = (v_t.get(idx_t, 0) + coeff) % P
                    # Multiply single vector v_t with the fixed (d-1)-tensor `terms` at x_other
                    for idx_t, val_t in v_t.items():
                        if not val_t:
                            continue
                        for sgn, other_tags, dl, dfi in terms:
                            other_coords = tuple(other_tags[j] * g + x_other[j] for j in range(r - 1))
                            full_coord = other_coords[:t_idx] + (idx_t,) + other_coords[t_idx:] + (dl * N + dfi,)
                            add_entry(full_coord, val_t * sgn)

        # Verify exact equality across ALL entries!
        direct_clean = {c: v for c, v in direct_sum.items() if v != 0}
        assert recon == direct_clean, f"Concrete F_101 tensor replay failed at d={d}, k={k}, g={g}"
        total_entries += (k * g) ** r * (k * N)
    return {"cases": len(cases), "total_entries": total_entries}


# ---------------------------------------------------------------------------
# Check 1b: Theorem 3 including the S_r(L; u) step (Section 4.1)
# ---------------------------------------------------------------------------

def _flag_cut_data(d: int, k: int, ps: list, P: int):
    """Flags, cut tensors M_t(key) of (16)-(17) and the (flag, tag) pairs invoking each key."""
    r = d - 1

    def enum_parts(rem, sizes):
        if len(sizes) == 1:
            yield (tuple(rem),)
            return
        for c in itertools.combinations(rem, sizes[0]):
            cs = set(c)
            for rest in enum_parts([x for x in rem if x not in cs], sizes[1:]):
                yield (c,) + rest

    parts = list(enum_parts(list(range(k)), ps))
    flags, flag_to_idx = [], {}
    for idx, B in enumerate(parts):
        acc, fl = [], []
        for t in range(r - 1):
            acc = sorted(acc + list(B[t]))
            fl.append(tuple(acc))
        flags.append(tuple(fl))
        flag_to_idx[tuple(fl)] = idx

    def E_terms(t, l, fl):
        # rank-one terms of E_t(l; fl): (sign, tags on modes t+1..r, mode-d tag, mode-d flag)
        if t == r:
            return [(1, (), l, flag_to_idx[fl])]
        res = [(1, (l,) * (r - t), l, flag_to_idx[fl])]
        prev_set = set(fl[t - 1])
        next_set = set(fl[t]) if t < r - 1 else set(range(k))
        for u in sorted(next_set - prev_set):
            new_fl = fl[:t - 1] + (tuple(sorted([x for x in fl[t - 1] if x != l] + [u])),) + fl[t:]
            for sgn, tail, dl, dfi in E_terms(t + 1, l, new_fl):
                res.append(((-sgn) % P, (u,) + tail, dl, dfi))
        return res

    cuts = [dict() for _ in range(r)]      # cuts[t-1][key] = list of rank-one terms
    invokers = [dict() for _ in range(r)]  # invokers[t-1][key] = list of (flag index, tag on mode t)
    for f_idx, fl in enumerate(flags):
        B = parts[f_idx]
        for i in B[0]:
            key = (i, fl)
            cuts[0].setdefault(key, E_terms(1, i, fl))
            invokers[0].setdefault(key, []).append((f_idx, i))
        for t in range(2, r + 1):
            prev_I = set(fl[t - 3]) if t >= 3 else set()
            for u in B[t - 1]:
                Ip = fl[:t - 2] + (tuple(sorted(fl[t - 2] + (u,))),) + fl[t - 1:]
                if Ip not in cuts[t - 1]:
                    terms = []
                    for l in Ip[t - 2]:
                        if l not in prev_I:
                            fl_l = Ip[:t - 2] + (tuple(x for x in Ip[t - 2] if x != l),) + Ip[t - 1:]
                            for sgn, tail, dl, dfi in E_terms(t, l, fl_l):
                                terms.append((sgn, (l,) * (t - 1) + tail, dl, dfi))
                    cuts[t - 1][Ip] = terms
                invokers[t - 1].setdefault(Ip, []).append((f_idx, u))
    return flags, cuts, invokers


def _star_target(r: int, L: int, U: int) -> dict:
    """S_r(L; U) = sum_s sum_x (x)_j e_{(x_j, s)} (x) e_x as {((x_1,s),...,(x_r,s), x): 1}."""
    return {tuple((x[j], s) for j in range(r)) + (x,): 1
            for s in range(U) for x in itertools.product(range(L), repeat=r)}


def _star_defining(r: int, L: int, U: int) -> list:
    return [([{(x[j], s): 1} for j in range(r)], {x: 1})
            for s in range(U) for x in itertools.product(range(L), repeat=r)]


def _star_strassen(L: int, U: int, P: int) -> list:
    """S_2(2; U) = <2, U, 2> for even U from Strassen's 7 products on each block of two inner indices."""
    assert L == 2 and U % 2 == 0
    # (A-coefficients on (row i, inner c), B-coefficients on (inner c, column j), C-coefficients on (i, j))
    strassen = [
        ({(0, 0): 1, (1, 1): 1}, {(0, 0): 1, (1, 1): 1}, {(0, 0): 1, (1, 1): 1}),
        ({(1, 0): 1, (1, 1): 1}, {(0, 0): 1}, {(1, 0): 1, (1, 1): -1}),
        ({(0, 0): 1}, {(0, 1): 1, (1, 1): -1}, {(0, 1): 1, (1, 1): 1}),
        ({(1, 1): 1}, {(1, 0): 1, (0, 0): -1}, {(0, 0): 1, (1, 0): 1}),
        ({(0, 0): 1, (0, 1): 1}, {(1, 1): 1}, {(0, 0): -1, (0, 1): 1}),
        ({(1, 0): 1, (0, 0): -1}, {(0, 0): 1, (0, 1): 1}, {(1, 1): 1}),
        ({(0, 1): 1, (1, 1): -1}, {(1, 0): 1, (1, 1): 1}, {(0, 0): 1}),
    ]
    dec = []
    for blk in range(U // 2):
        for A, Bc, C in strassen:
            a1 = {(i, 2 * blk + c): v % P for (i, c), v in A.items()}
            a2 = {(j, 2 * blk + c): v % P for (c, j), v in Bc.items()}
            cc = {(i, j): v % P for (i, j), v in C.items()}
            dec.append(([a1, a2], cc))
    return dec


def _expand_star(dec: list, r: int, P: int) -> dict:
    out = {}
    for vecs, c in dec:
        for combo in itertools.product(*(list(v.items()) for v in vecs)):
            for xh, cv in c.items():
                key = tuple(co for co, _ in combo) + (xh,)
                val = cv
                for _, v in combo:
                    val = val * v % P
                out[key] = (out.get(key, 0) + val) % P
    return {key: v for key, v in out.items() if v}


def check_theorem3_with_star_step() -> dict:
    """
    Rebuild T^{oplus k} over F_101 from rank-one terms exactly as in Section 4.1: for each cut t
    and key, the L^r order-r tensors (cut tensor with block coordinates attached) are written as
    images of the output slices of S_r(L; U) under e_{x_j,s} -> v_{j,s} (x) e_{x_j}, using an
    explicit decomposition of S_r(L; U); the mode-t vectors of all flags sharing the key are
    bundled into one vector per term. Mode d carries flag and block coordinates.
    Decompositions: Strassen's (7 products per 2x2 block) for d = 3, the defining one for d = 4, 5.
    """
    P = 101
    rng = random.Random(20261224)
    cases = [(3, 4, [1, 3], 2, "strassen"), (4, 5, [1, 1, 3], 2, "defining"),
             (5, 4, [1, 1, 1, 1], 2, "defining")]
    total_entries = 0
    detail = []
    for d, k, ps, L, kind in cases:
        r = d - 1
        flags, cuts, invokers = _flag_cut_data(d, k, ps, P)
        N = len(flags)
        assert N == math.factorial(k) // math.prod(math.factorial(p) for p in ps)
        # Key counts (9): |K_1| = p_1 n and |K_t| = p_t n / (p_{t-1} + 1)
        assert len(cuts[0]) == ps[0] * N
        for t in range(2, r + 1):
            assert len(cuts[t - 1]) * (ps[t - 2] + 1) == ps[t - 1] * N
        u_needed = max(len(terms) for cut in cuts for terms in cut.values())
        assert u_needed <= (d - 1) * k ** (d - 2)
        U = u_needed + (u_needed % 2 if kind == "strassen" else 0)
        dec = _star_strassen(L, U, P) if kind == "strassen" else _star_defining(r, L, U)
        assert _expand_star(dec, r, P) == _star_target(r, L, U), f"S_r decomposition wrong at d={d}"

        # Random T in (K^L)^{(x) r} (x) (K^flags (x) K^L)
        T = {}
        for x in itertools.product(range(L), repeat=r):
            for f in range(N):
                for xd in range(L):
                    T[(x, f, xd)] = rng.randrange(P)
        direct = {}
        for i in range(k):
            for (x, f, xd), val in T.items():
                if val:
                    direct[tuple(i * L + xj for xj in x) + ((i * N + f) * L + xd,)] = val

        recon = {}
        n_terms = 0
        for t in range(1, r + 1):
            ti = t - 1
            for key, terms in cuts[ti].items():
                # v_{j,s} for the r non-free modes (modes [r] minus t, then mode d); zero for s >= len(terms)
                def phi(j, a_vec):
                    img = {}
                    for (xj, s), av in a_vec.items():
                        if s >= len(terms):
                            continue
                        sgn, other_tags, dl, dfi = terms[s]
                        if j < r - 1:
                            idx, cv = other_tags[j] * L + xj, 1
                        else:
                            idx, cv = (dl * N + dfi) * L + xj, sgn
                        img[idx] = (img.get(idx, 0) + av * cv) % P
                    return {i_: v for i_, v in img.items() if v}

                # w_{key, xhat}: one vector on mode t per xhat = (x over modes [r] minus t, x_d)
                w = {}
                for xhat in itertools.product(range(L), repeat=r):
                    vec = {}
                    for f_orig, tag in invokers[ti][key]:
                        for xt in range(L):
                            x_full = xhat[:ti] + (xt,) + xhat[ti:r - 1]
                            val = T[(x_full, f_orig, xhat[r - 1])]
                            if val:
                                idx = tag * L + xt
                                vec[idx] = (vec.get(idx, 0) + val) % P
                    w[xhat] = vec
                for vecs, c in dec:
                    W = {}
                    for xhat, cv in c.items():
                        for idx, val in w[xhat].items():
                            W[idx] = (W.get(idx, 0) + cv * val) % P
                    W = {i_: v for i_, v in W.items() if v}
                    imgs = [phi(j, vecs[j]) for j in range(r)]
                    if not W or any(not im for im in imgs):
                        continue
                    n_terms += 1
                    for combo in itertools.product(*(list(im.items()) for im in imgs)):
                        val = 1
                        for _, v in combo:
                            val = val * v % P
                        others = tuple(co for co, _ in combo)
                        for idx_t, wv in W.items():
                            coord = others[:ti] + (idx_t,) + others[ti:r - 1] + (others[r - 1],)
                            nv = (recon.get(coord, 0) + val * wv) % P
                            if nv:
                                recon[coord] = nv
                            else:
                                recon.pop(coord, None)
        assert recon == direct, f"Theorem 3 replay with the S_r step failed at d={d}, k={k}"
        n_keys = sum(len(cut) for cut in cuts)
        assert n_terms <= n_keys * len(dec)
        total_entries += (k * L) ** r * (k * N * L)
        detail.append((d, k, len(dec), n_terms))
    return {"cases": len(cases), "total_entries": total_entries,
            "d_k_star_terms_rank1_terms": detail}


# ---------------------------------------------------------------------------
# Check 2: Explicit end-to-end F_2 rank-1 decomposition of P_{d-1}(m) + U_{d-1}(2)
# ---------------------------------------------------------------------------

def expand_grid_identity(r, m, v1m, v2, zpow, fadd, fmul, fneg, zero, one) -> dict:
    """
    Expand the polynomial T(eps) of identity (14) coefficient by coefficient.
    Returns {coordinate: {eps-degree: field element}} with zero entries removed.
    Coordinates: modes 0..r-1 use A_a -> a (a < m), X_1 -> m, X_2 -> m+1;
    mode r uses D_x -> index of x in product order, D_0 -> m^r.
    """
    poly = {}

    def add_term(factors, sign):
        # factors: list over the r+1 modes of lists (index, eps-degree, coefficient)
        for combo in itertools.product(*factors):
            coord = tuple(c[0] for c in combo)
            deg = sum(c[1] for c in combo)
            val = sign
            for c in combo:
                val = fmul(val, c[2])
            slot = poly.setdefault(coord, {})
            slot[deg] = fadd(slot.get(deg, zero), val)

    for idx_x, x in enumerate(itertools.product(range(m), repeat=r)):
        factors = []
        for j in range(r):
            e1 = sum(v1m[j][q] * x[q] for q in range(r)) % m
            e2 = sum(v2[j][q] * x[q] for q in range(r)) % m
            factors.append([(x[j], 0, one), (m, 1, zpow(e1)), (m + 1, 1, zpow(e2))])
        factors.append([(m ** r, 0, one), (idx_x, r, one)])
        add_term(factors, one)
    add_term([[(a, 0, one) for a in range(m)] for _ in range(r)] + [[(m ** r, 0, one)]], fneg(one))
    clean = {}
    for coord, by_deg in poly.items():
        nz = {e: v for e, v in by_deg.items() if v != zero}
        if nz:
            clean[coord] = nz
    return clean


def assert_grid_coefficients(poly: dict, r: int, m: int, mr_value, one) -> int:
    """Coefficients of eps^0..eps^(r-1) vanish; eps^r is P_r(m) + m^r U_r(2); degree <= 2r.
    Returns the number of (degree < r, entry) pairs checked: r times the ambient dimension."""
    top = {}
    for coord, by_deg in poly.items():
        for e, v in by_deg.items():
            assert 0 <= e <= 2 * r, f"eps-degree {e} exceeds 2r at {coord}"
            assert e >= r, f"Nonzero lower coefficient eps^{e} at {coord}: {v}"
            if e == r:
                top[coord] = v
    target = {}
    for idx_x, x in enumerate(itertools.product(range(m), repeat=r)):
        target[x + (idx_x,)] = one
    target[(m,) * r + (m ** r,)] = mr_value
    target[(m + 1,) * r + (m ** r,)] = mr_value
    assert top == target, f"eps^r coefficient mismatch: {len(top)} vs {len(target)} nonzeros"
    return r * (m + 2) ** r * (m ** r + 1)


def check_explicit_f2_base_decompositions(mutate_v1_zero: bool = False) -> dict:
    """
    Construct explicit pure-F_2 rank-1 tensor decompositions of P_{d-1}(m) oplus U_{d-1}(2)
    via F_{2^e} border identity -> Lagrange interpolation -> F_2 restriction of scalars,
    and verify entry-by-entry over F_2!
    Before that, expand T(eps) of (14) over F_{2^e} coefficient by coefficient and assert
    that the coefficients of eps^0..eps^(r-1) vanish (needed for Kronecker powering).
    - d=3, m=5: F_16 = F_2[a]/(a^4+a+1), zeta_5 = a^3 (order 5, 5 | 15)
    - d=4, m=7: F_8  = F_2[a]/(a^3+a+1), zeta_7 = a   (order 7, 7 | 7)
    mutate_v1_zero=True replaces v_1 by 0 (negative control run by stress.py).
    """
    configs = [
        (3, 5, GF2Ext(4, 0b10011), 3),   # a^3 has order 5 in F_16^*
        (4, 7, GF2Ext(3, 0b1011), 1),    # a   has order 7 in F_8^*
    ]
    summary = {}
    for d, m, F, gen_exp in configs:
        r = d - 1
        zeta = F.pow(2, gen_exp)  # 2 represents polynomial 'a'
        assert zeta != 1 and F.pow(zeta, m) == 1
        for k in range(1, m):
            assert F.pow(zeta, k) != 1

        # Frequency vectors v1, v2 in Z_m^r
        v1 = [[2] * r for _ in range(r - 1)] + [[-2 * (r - 1)] * r]
        if mutate_v1_zero:
            v1 = [[0] * r for _ in range(r)]
        w = [[0] * r for _ in range(r)]
        for j in range(r):
            w[j][j] = 1
            w[j][(j + 1) % r] = -1
        v2 = [[(v1[j][q] + w[j][q]) % m for q in range(r)] for j in range(r)]
        v1m = [[x % m for x in row] for row in v1]

        # Full coefficient-by-coefficient expansion of T(eps) over F_{2^e}: the coefficients
        # of eps^0..eps^(r-1) must vanish and eps^r must be P_r(m) + m^r U_r(2) (m^r = 1 in F_2).
        zeta_pows = [F.pow(zeta, e) for e in range(m)]
        poly = expand_grid_identity(r, m, v1m, v2, lambda e: zeta_pows[e % m],
                                    F.add, F.mul, lambda a: a, 0, 1)
        lower_entries = assert_grid_coefficients(poly, r, m, 1, 1)

        # Mode dimensions:
        # Modes 0..r-1: basis A_0..A_{m-1} (indices 0..m-1) and X_0, X_1 (indices m, m+1) -> dim m+2
        # Mode r:       basis D_x (x in Z_m^r, indices 0..m^r-1) and D_0 (index m^r)      -> dim m^r+1
        # Wait: in F_2, m^r = 1 (mod 2) since m is odd! So m^r * U_{r}(2) = U_{r}(2) over F_2!
        assert (m ** r) % 2 == 1

        # Total eps-degree of T(eps) is E = 2*r (r from modes 0..r-1, plus r from mode r).
        # Extract the border coefficient [eps^r] T(eps) via exact Lagrange interpolation on E+1 = 2*r+1 points!
        E = 2 * r
        pts = list(range(E + 1))  # 0..2r are distinct elements of F_{2^e} since 2r+1 <= 7 <= 8
        assert len(set(pts)) == E + 1 and all(p < F.size for p in pts)

        # Exact Lagrange weights c_{a, r} = [eps^r] prod_{b != a} (eps - pts[b]) / (pts[a] - pts[b]) in F_{2^e}
        lag_w = []
        for a in range(E + 1):
            poly = [1]  # polynomial in F_{2^e}[eps]
            denom = 1
            for b in range(E + 1):
                if b != a:
                    nxt = [0] * (len(poly) + 1)
                    for i, c in enumerate(poly):
                        if c:
                            nxt[i] = F.add(nxt[i], F.mul(c, pts[b]))  # -pts[b] == +pts[b] in char 2
                            nxt[i + 1] = F.add(nxt[i + 1], c)
                    poly = nxt
                    denom = F.mul(denom, F.add(pts[a], pts[b]))
            lag_w.append(F.mul(poly[r], F.inv(denom)))

        # Verify Lagrange weights extract [eps^r] cleanly on monomials eps^0 .. eps^E
        for j in range(E + 1):
            acc_j = 0
            for a in range(E + 1):
                acc_j = F.add(acc_j, F.mul(lag_w[a], F.pow(pts[a], j)))
            assert acc_j == (1 if j == r else 0)

        # Build exact F_{2^e} rank-1 terms: list of (vec_0, ..., vec_{r-1}, vec_r) where each vec is a sparse dict
        ext_terms = []
        for a_idx, eps in enumerate(pts):
            wa = lag_w[a_idx]
            if wa == 0:
                continue
            eps_r = F.pow(eps, r)
            # First: the m^r grid terms
            for idx_x, x in enumerate(itertools.product(range(m), repeat=r)):
                vecs = []
                for j in range(r):
                    # A_{x_j} + eps * (zeta^{v1[j].x} X_0 + zeta^{v2[j].x} X_1)
                    e1 = sum(v1m[j][q] * x[q] for q in range(r)) % m
                    e2 = sum(v2[j][q] * x[q] for q in range(r)) % m
                    vj = {x[j]: 1}
                    c1 = F.mul(eps, F.pow(zeta, e1))
                    c2 = F.mul(eps, F.pow(zeta, e2))
                    if c1:
                        vj[m] = c1
                    if c2:
                        vj[m + 1] = c2
                    vecs.append(vj)
                # Mode r: wa * (D_0 + eps^r * D_x)
                vr = {m ** r: wa}
                c_dx = F.mul(wa, eps_r)
                if c_dx:
                    vr[idx_x] = c_dx
                vecs.append(vr)
                ext_terms.append(vecs)
            # Second: subtract (sum A^{(0)}) ... (sum A^{(r-1)}) * (wa * D_0)
            # Over char 2, subtraction == addition!
            vecs_sub = [{k: 1 for k in range(m)} for _ in range(r)]
            vecs_sub.append({m ** r: wa})
            ext_terms.append(vecs_sub)

        assert len(ext_terms) <= (E + 1) * (m ** r + 1)

        # Now apply EXPLICIT restriction of scalars pi: F_{2^deg} -> F_2 (bit 0 = coeff of 1 in basis {1, a, ..., a^(deg-1)})!
        # Verify by building pure F_2 rank-1 terms and summing them into a concrete F_2 tensor!
        # Basis alpha_s = 1 << s for s = 0..deg-1
        deg = F.deg
        # Precompute pi(alpha_{s_0} * ... * alpha_{s_r}) in F_2
        f2_rank1_count = 0
        f2_tensor = {}  # coord -> bit in {0, 1}

        for vecs in ext_terms:
            # Decompose each vecs[j] into deg F_2 vectors: w_{j, s}[coord] = (vecs[j][coord] >> s) & 1
            w_bits = []
            for j in range(d):
                bits_j = []
                for s in range(deg):
                    supp = [c for c, val in vecs[j].items() if (val >> s) & 1]
                    bits_j.append(supp)
                w_bits.append(bits_j)

            # Sum over s_0, ..., s_{r-1} in [deg]^r; bundle s_r into the last mode!
            for s_tuple in itertools.product(range(deg), repeat=r):
                # Skip if any of the first r F_2 vectors is identically zero
                if any(len(w_bits[j][s_tuple[j]]) == 0 for j in range(r)):
                    continue
                prod_prefix = 1
                for sj in s_tuple:
                    prod_prefix = F.mul(prod_prefix, 1 << sj)
                # Build bundled F_2 vector on mode r: sum_{s_r} pi(prod_prefix * alpha_{s_r}) * w_{r, s_r}
                last_supp = set()
                for s_r in range(deg):
                    if F.mul(prod_prefix, 1 << s_r) & 1:
                        for c in w_bits[r][s_r]:
                            if c in last_supp:
                                last_supp.remove(c)
                            else:
                                last_supp.add(c)
                if not last_supp:
                    continue
                f2_rank1_count += 1
                # Accumulate this PURE F_2 rank-1 tensor into f2_tensor!
                for c_prefix in itertools.product(*(w_bits[j][s_tuple[j]] for j in range(r))):
                    for c_last in last_supp:
                        key = c_prefix + (c_last,)
                        if key in f2_tensor:
                            del f2_tensor[key]
                        else:
                            f2_tensor[key] = 1

        # Build target P_{r}(m) oplus U_{r}(2) over F_2
        target = {}
        for idx_x, x in enumerate(itertools.product(range(m), repeat=r)):
            target[x + (idx_x,)] = 1
        target[(m,) * r + (m ** r,)] = 1
        target[(m + 1,) * r + (m ** r,)] = 1

        assert f2_tensor == target, (
            f"Explicit F_2 tensor mismatch at d={d}, m={m}: "
            f"got {len(f2_tensor)} nonzeros, expected {len(target)}"
        )
        assert f2_rank1_count <= (deg ** r) * (E + 1) * (m ** r + 1)
        summary[f"d{d}_m{m}"] = {
            "lower_coeff_entries_zero": lower_entries,
            "ext_rank": len(ext_terms),
            "f2_rank1_used": f2_rank1_count,
            "f2_bound": (deg ** r) * (E + 1) * (m ** r + 1),
            "nonzeros_matched": len(target),
        }
    return summary


# ---------------------------------------------------------------------------
# Check 3: Characteristic-free F_2 symmetric O_d(n^(d-1)) elimination (Thm 4)
# ---------------------------------------------------------------------------

def check_f2_symmetric_upper_order() -> dict:
    """
    Verify Theorem 4's decreasing-support elimination on random tensors in P_d(F_2^n):
    Step 1 uses integral inclusion-exclusion on d-distinct-index entries (<= (2^d-1) C(n, d-1) terms);
    Step 2 eliminates supports A of sizes s = d-1 down to 1 inside P_d(F_2^A).
    """
    rng = random.Random(20261223)
    results = {}
    for d, n in [(3, 5), (4, 4)]:
        # Build random T in P_d(F_2^n) as sum of 40 random u^{otimes d}
        T = {}
        for _ in range(40):
            u = [rng.randrange(2) for _ in range(n)]
            supp = [i for i, v in enumerate(u) if v]
            for coord in itertools.product(supp, repeat=d):
                if coord in T:
                    del T[coord]
                else:
                    T[coord] = 1

        rem = dict(T)
        powers_used = 0

        # Step 1: kill all entries with d distinct indices via inclusion-exclusion
        # For each (d-1)-tuple i_1 < ... < i_{d-1}, form v = sum_{l > i_{d-1}} rem[i_1..i_{d-1}, l] e_l
        for tup in itertools.combinations(range(n), d - 1):
            last = tup[-1]
            v_supp = [l for l in range(last + 1, n) if (tup + (l,)) in rem]
            if not v_supp:
                continue
            # Inclusion-exclusion over nonempty I subset [d] of (sum_{j in I} u_j)^{otimes d}
            # where u_0..u_{d-2} = e_{tup[j]}, u_{d-1} = sum_{l in v_supp} e_l
            vecs = [[idx] for idx in tup] + [v_supp]
            for size in range(1, d + 1):
                for I in itertools.combinations(range(d), size):
                    # Over F_2, sum_{j in I} u_j is symmetric difference (here disjoint supports!)
                    u_supp = []
                    for j in I:
                        u_supp.extend(vecs[j])
                    powers_used += 1
                    for coord in itertools.product(u_supp, repeat=d):
                        if coord in rem:
                            del rem[coord]
                        else:
                            rem[coord] = 1

        # Verify ZERO entries with d distinct indices remain!
        for coord in rem:
            assert len(set(coord)) < d, f"Step 1 failed to eliminate d-distinct entry {coord}"

        # Step 2: for s = d-1 down to 1, for each subset A of size s, solve exact F_2 linear system in P_d(F_2^A)
        for s in range(d - 1, 0, -1):
            # Precompute a basis of P_d(F_2^s) among vectors u in F_2^s
            basis_vecs = []   # list of (u_supp_local, bitmask over s^d coords)
            coord_list = list(itertools.product(range(s), repeat=d))
            coord_idx = {c: idx for idx, c in enumerate(coord_list)}
            pivots = {}  # pivot_bit -> (reduced_mask, comb_indices)
            for u_bits in range(1, 1 << s):
                u_loc = [j for j in range(s) if (u_bits >> j) & 1]
                mask = 0
                for c in itertools.product(u_loc, repeat=d):
                    mask |= 1 << coord_idx[c]
                cur = mask
                for pb, (pmask, _) in pivots.items():
                    if (cur >> pb) & 1:
                        cur ^= pmask
                if cur:
                    pb = (cur & -cur).bit_length() - 1
                    pivots[pb] = (cur, len(basis_vecs))
                    basis_vecs.append((u_loc, mask))

            # Build exact Gaussian elimination table over the basis_vecs
            elim = {}  # pivot_bit -> (reduced_mask, basis_index_bitmask)
            for b_i, (_, bmask) in enumerate(basis_vecs):
                cur = bmask
                comb = 1 << b_i
                for pb, (pmask, pcomb) in elim.items():
                    if (cur >> pb) & 1:
                        cur ^= pmask
                        comb ^= pcomb
                assert cur != 0
                pb = (cur & -cur).bit_length() - 1
                elim[pb] = (cur, comb)

            for A in itertools.combinations(range(n), s):
                # Extract restriction of rem onto A^d
                sub_mask = 0
                for loc_c, idx in coord_idx.items():
                    glob_c = tuple(A[j] for j in loc_c)
                    if glob_c in rem:
                        sub_mask |= 1 << idx
                if sub_mask == 0:
                    continue
                cur = sub_mask
                comb = 0
                for pb, (pmask, pcomb) in elim.items():
                    if (cur >> pb) & 1:
                        cur ^= pmask
                        comb ^= pcomb
                assert cur == 0, f"Restriction to A={A} not in P_d(F_2^A)!"
                # Subtract the chosen basis powers
                for b_i in range(len(basis_vecs)):
                    if (comb >> b_i) & 1:
                        u_loc, _ = basis_vecs[b_i]
                        u_glob = [A[j] for j in u_loc]
                        powers_used += 1
                        for coord in itertools.product(u_glob, repeat=d):
                            if coord in rem:
                                del rem[coord]
                            else:
                                rem[coord] = 1

        assert len(rem) == 0, f"Remainder not zero at d={d}, n={n}: {len(rem)}"
        # Check exact Theorem 4 upper bound formula:
        theo_bound = (2 ** d - 1) * math.comb(n, d - 1) + sum(
            math.comb(n, s) * math.comb(s + d - 1, d) for s in range(1, d)
        )
        assert powers_used <= theo_bound
        results[f"d{d}_n{n}"] = {"powers_used": powers_used, "theoretical_bound": theo_bound}
    return results


# ---------------------------------------------------------------------------
# Check 4: Independent 60-digit Decimal table check
# ---------------------------------------------------------------------------

def check_decimal_table() -> int:
    getcontext().prec = 60
    ln2 = Decimal(2).ln()
    rows = [
        (3, 5, 26, "0.707107", "0.577350", "0.292893", "0.016365"),
        (4, 7, 344, "0.629961", "0.480750", "0.370039", "0.0010350"),
        (5, 9, 6562, "0.594604", "0.438691", "0.405396", "0.000048074"),
        (6, 11, 161052, "0.574349", "0.415244", "0.425651", "1.7949e-6"),
        (7, 13, 4826810, "0.561231", "0.400312", "0.438769", "5.5987e-8"),
        (8, 15, 170859376, "0.552045", "0.389977", "0.447955", "1.4981e-9"),
    ]
    for d, m, M, s_two, s_three, s_save, s_alpha in rows:
        r = d - 1
        assert m == 2 * d - 1 and M == m ** r + 1
        two = Decimal(2) ** (Decimal(-(d - 2)) / Decimal(r))
        three = Decimal(3) ** (Decimal(-(d - 2)) / Decimal(r))
        save = Decimal(1) - two
        alpha = Decimal(r) / (Decimal(M) * (Decimal(M).ln() / ln2))
        assert f"{two:.6f}" == s_two, f"d={d} two: {two:.6f} vs {s_two}"
        assert f"{three:.6f}" == s_three, f"d={d} three: {three:.6f} vs {s_three}"
        assert f"{save:.6f}" == s_save, f"d={d} save: {save:.6f} vs {s_save}"
        # Check alpha to 4 significant digits
        a_target = Decimal(s_alpha)
        rel_err = abs(alpha - a_target) / alpha
        assert rel_err < Decimal("0.002"), f"d={d} alpha: {alpha} vs {s_alpha}"
    # Table 2 caption: alpha_3(6) with m = 2d = 6, M = 37, printed as 1.0376e-2
    alpha36 = Decimal(2) / (Decimal(37) * (Decimal(37).ln() / ln2))
    assert f"{alpha36:.4e}" == "1.0376e-2", alpha36
    return len(rows)


def check_forced_m_2d_odd_char() -> dict:
    """
    Independent end-to-end check of Proposition 5 + Lagrange extraction + restriction of scalars
    when char(K) divides (2d - 1), forcing m = 2d:
      d = 3, char(K) = 5 -> 5 | (2*3 - 1) = 5, so m = 2*3 = 6!
      Work in F_25 = F_5[a]/(a^2 - 2) (2 is a nonsquare mod 5).
    """
    p = 5
    def fadd(x, y):
        return ((x[0] + y[0]) % p, (x[1] + y[1]) % p)

    def fsub(x, y):
        return ((x[0] - y[0]) % p, (x[1] - y[1]) % p)

    def fmul(x, y):
        return ((x[0] * y[0] + 2 * x[1] * y[1]) % p, (x[0] * y[1] + x[1] * y[0]) % p)

    def fpow(x, e):
        res = (1, 0)
        base = x
        while e > 0:
            if e & 1:
                res = fmul(res, base)
            base = fmul(base, base)
            e >>= 1
        return res

    def finv(x):
        assert x != (0, 0)
        res = fpow(x, p * p - 2)
        assert fmul(x, res) == (1, 0)
        return res

    zeta = None
    for c0 in range(p):
        for c1 in range(p):
            cand = (c0, c1)
            if cand != (0, 0) and fpow(cand, 6) == (1, 0):
                if all(fpow(cand, k) != (1, 0) for k in (1, 2, 3)):
                    zeta = cand
                    break
        if zeta is not None:
            break
    assert zeta is not None

    d, r, m = 3, 2, 6
    v1 = [[2, 2], [-2, -2]]
    w = [[1, -1], [-1, 1]]
    v2 = [[(v1[j][q] + w[j][q]) % m for q in range(r)] for j in range(r)]
    v1m = [[x % m for x in row] for row in v1]

    # Coefficient-by-coefficient expansion of T(eps) over F_25 (m^r = 36 = 1 in F_5).
    poly = expand_grid_identity(r, m, v1m, v2, lambda e: fpow(zeta, e % m),
                                fadd, fmul, lambda a: fsub((0, 0), a), (0, 0), (1, 0))
    lower_entries = assert_grid_coefficients(poly, r, m, ((m ** r) % p, 0), (1, 0))

    E = 2 * r
    pts = [(a, 0) for a in range(E + 1)]
    lag_w = []
    for a in range(E + 1):
        poly = [(1, 0)]
        denom = (1, 0)
        for b in range(E + 1):
            if b != a:
                nxt = [(0, 0)] * (len(poly) + 1)
                for i, c in enumerate(poly):
                    if c != (0, 0):
                        nxt[i] = fsub(nxt[i], fmul(c, pts[b]))
                        nxt[i + 1] = fadd(nxt[i + 1], c)
                poly = nxt
                denom = fmul(denom, fsub(pts[a], pts[b]))
        lag_w.append(fmul(poly[r], finv(denom)))

    inv_mr = (pow(m ** r, -1, p), 0)

    ext_terms = []
    for a_idx, eps in enumerate(pts):
        wa = lag_w[a_idx]
        if wa == (0, 0):
            continue
        eps_r = fpow(eps, r)
        for idx_x, x in enumerate(itertools.product(range(m), repeat=r)):
            vecs = []
            for j in range(r):
                e1 = sum(v1m[j][q] * x[q] for q in range(r)) % m
                e2 = sum(v2[j][q] * x[q] for q in range(r)) % m
                vj = {x[j]: (1, 0)}
                c1 = fmul(eps, fpow(zeta, e1))
                c2 = fmul(eps, fpow(zeta, e2))
                if c1 != (0, 0):
                    vj[m] = c1
                if c2 != (0, 0):
                    vj[m + 1] = c2
                vecs.append(vj)
            vr = {m ** r: fmul(wa, inv_mr)}
            c_dx = fmul(wa, eps_r)
            if c_dx != (0, 0):
                vr[idx_x] = c_dx
            vecs.append(vr)
            ext_terms.append(vecs)
        neg_wa = fsub((0, 0), fmul(wa, inv_mr))
        ext_terms.append([{k: (1, 0) for k in range(m)}, {k: (1, 0) for k in range(m)}, {m ** r: neg_wa}])

    basis = [(1, 0), (0, 1)]
    f5_rank1_used = 0
    f5_tensor = {}
    for vecs in ext_terms:
        w_parts = [[{c: val[s] for c, val in vecs[j].items() if val[s]} for s in range(2)] for j in range(d)]
        for s0, s1 in itertools.product(range(2), repeat=2):
            if not w_parts[0][s0] or not w_parts[1][s1]:
                continue
            prod_pre = fmul(basis[s0], basis[s1])
            last_vec = {}
            for s2 in range(2):
                pi_val = fmul(prod_pre, basis[s2])[0]
                if pi_val:
                    for c, v in w_parts[2][s2].items():
                        last_vec[c] = (last_vec.get(c, 0) + pi_val * v) % p
            last_vec = {c: v for c, v in last_vec.items() if v}
            if not last_vec:
                continue
            f5_rank1_used += 1
            for c0, v0 in w_parts[0][s0].items():
                for c1, v1_val in w_parts[1][s1].items():
                    v01 = (v0 * v1_val) % p
                    for c2, v2_val in last_vec.items():
                        key = (c0, c1, c2)
                        f5_tensor[key] = (f5_tensor.get(key, 0) + v01 * v2_val) % p
                        if f5_tensor[key] == 0:
                            del f5_tensor[key]

    target = {}
    for idx_x, x in enumerate(itertools.product(range(m), repeat=r)):
        target[x + (idx_x,)] = 1
    target[(m, m, m ** r)] = 1
    target[(m + 1, m + 1, m ** r)] = 1
    assert f5_tensor == target, f"Forced m=2d F_5 check failed: got {len(f5_tensor)} vs {len(target)}"
    assert f5_rank1_used <= (2 ** r) * (E + 1) * (m ** r + 1)
    return {"char": p, "d": d, "m": m, "lower_coeff_entries_zero": lower_entries,
            "f5_rank1_used": f5_rank1_used, "nonzeros_matched": len(target)}


def check_f3_symmetric_elimination() -> dict:
    """Verify Theorem 4 decreasing-support elimination over F_3 where char(K)=3 <= d=4."""
    p = 3
    d, n = 4, 3
    rng = random.Random(20261224)
    T = {}
    for _ in range(30):
        c_wt = rng.choice([1, 2])
        u = [rng.randrange(p) for _ in range(n)]
        for coord in itertools.product(range(n), repeat=d):
            val = c_wt
            for idx in coord:
                val = (val * u[idx]) % p
            if val:
                T[coord] = (T.get(coord, 0) + val) % p
                if T[coord] == 0:
                    del T[coord]

    rem = dict(T)
    powers_used = 0
    for s in range(min(n, d - 1), 0, -1):
        coord_list = list(itertools.product(range(s), repeat=d))
        m_len = len(coord_list)
        basis_u = []
        elim = {}
        for u in itertools.product(range(p), repeat=s):
            if all(x == 0 for x in u):
                continue
            vec = [0] * m_len
            for idx, c in enumerate(coord_list):
                val = 1
                for j in c:
                    val = (val * u[j]) % p
                vec[idx] = val
            cur = list(vec)
            for pc in sorted(elim):
                if cur[pc]:
                    factor = cur[pc]
                    prow, _ = elim[pc]
                    for k in range(m_len):
                        cur[k] = (cur[k] - factor * prow[k]) % p
            nz = [k for k in range(m_len) if cur[k]]
            if nz:
                pc = nz[0]
                b_idx = len(basis_u)
                basis_u.append(u)
                comb = {b_idx: 1}
                cur2 = list(vec)
                for prev_pc in sorted(elim):
                    if cur2[prev_pc]:
                        factor = cur2[prev_pc]
                        prow, pcomb = elim[prev_pc]
                        for k in range(m_len):
                            cur2[k] = (cur2[k] - factor * prow[k]) % p
                        for bk, bv in pcomb.items():
                            comb[bk] = (comb.get(bk, 0) - factor * bv) % p
                inv_piv2 = pow(cur2[pc], -1, p)
                cur2 = [(x * inv_piv2) % p for x in cur2]
                comb = {bk: (bv * inv_piv2) % p for bk, bv in comb.items() if (bv * inv_piv2) % p}
                elim[pc] = (cur2, comb)

        for A in itertools.combinations(range(n), s):
            sub = [rem.get(tuple(A[j] for j in c), 0) for c in coord_list]
            if all(x == 0 for x in sub):
                continue
            cur = list(sub)
            comb = {}
            for pc in sorted(elim):
                if cur[pc]:
                    factor = cur[pc]
                    prow, pcomb = elim[pc]
                    for k in range(m_len):
                        cur[k] = (cur[k] - factor * prow[k]) % p
                    for bk, bv in pcomb.items():
                        comb[bk] = (comb.get(bk, 0) + factor * bv) % p
            assert all(x == 0 for x in cur)
            for b_idx, coeff in comb.items():
                coeff %= p
                if not coeff:
                    continue
                powers_used += 1
                u_loc = basis_u[b_idx]
                for c in coord_list:
                    val = coeff
                    for j in c:
                        val = (val * u_loc[j]) % p
                    if val:
                        glob_c = tuple(A[j] for j in c)
                        rem[glob_c] = (rem.get(glob_c, 0) - val) % p
                        if rem[glob_c] == 0:
                            del rem[glob_c]

    assert len(rem) == 0
    theo_bound = (2 ** d - 1) * math.comb(n, d - 1) + sum(
        math.comb(n, s) * math.comb(s + d - 1, d) for s in range(1, d)
    )
    assert powers_used <= theo_bound
    return {"char": p, "d": d, "n": n, "powers_used": powers_used, "theoretical_bound": theo_bound}


def main() -> None:
    r1 = check_concrete_flag_tensors()
    r1b = check_theorem3_with_star_step()
    r2 = check_explicit_f2_base_decompositions()
    r2b = check_forced_m_2d_odd_char()
    r3 = check_f2_symmetric_upper_order()
    r3b = check_f3_symmetric_elimination()
    r4 = check_decimal_table()
    print("INDEPENDENT PASS:")
    print(f"  Check 1 (F_101 concrete flag tensors): {r1}")
    print(f"  Check 1b (F_101 Theorem 3 with the S_r(L;u) step): {r1b}")
    print(f"  Check 2 (explicit F_2 base decompositions): {r2}")
    print(f"  Check 2b (forced m=2d odd-char F_5 decomposition): {r2b}")
    print(f"  Check 3 (F_2 symmetric elimination): {r3}")
    print(f"  Check 3b (F_3 symmetric elimination char<=d): {r3b}")
    print(f"  Check 4 (60-digit Decimal table rows): {r4}")


if __name__ == "__main__":
    main()
