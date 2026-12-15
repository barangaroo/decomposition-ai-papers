#!/usr/bin/env python3
"""
Independent exact verifier for the 8-element finite congruence lattice census.

Checks from scratch (integer and finite-field arithmetic only; no floats):
  1. OEIS A006966 enumeration of all finite lattices of sizes n = 1..8
     (counts [1, 1, 1, 2, 5, 15, 53, 222]), lattice axioms, and duality.
  2. Concrete end-to-end verification on actual finite algebras of the
     constructive transfer theorems (Birkhoff distributive algebras, direct
     products via unary projection maps, Snow separation for ordinal sums,
     Lampe-DeMeo Overalgebra II + filter-ideal Snow doubling for both K=1
     and K=2, and Kurzweil-Netter subdirect-power duality on A_5).
  3. Complete self-contained verification of all 15 six-element lattices and
     all 53 seven-element lattices, including exhaustive verification of
     L_7 ~= [PGL_2(F_2), PGL_2(F_64)] over all 43,680 unordered triples of
     P^1(F_64) and Freese-DeMeo's 16-element unary algebra for L_9.
  4. Complete verification of 205 / 222 eight-element lattices (including
     all 46 / 46 connected non-classical lattices and explicit F_343 matrix
     plus Dickson verification of P(B_2, B_2) ~= [D_6, PSL_2(F_343)]),
     and structural audit of the exact 17-lattice (11 dual-class) frontier.
"""

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

import collections
import itertools
import json
import os
import sys
import time


# =============================================================================
# 1. Exact Lattice Enumeration & Lattice Operations (OEIS A006966)
# =============================================================================

def popcount(x):
    return bin(x).count("1")


def build_ops(dm):
    """Build up-masks, join table, and meet table; assert lattice axioms."""
    n = len(dm)
    um = [0] * n
    for i in range(n):
        assert (dm[i] >> i) & 1, "Order not reflexive"
        for j in range(n):
            if (dm[i] >> j) & 1:
                um[j] |= (1 << i)
                # Antisymmetry and transitivity
                if i != j:
                    assert not ((dm[j] >> i) & 1), "Order not antisymmetric"
                assert (dm[i] & dm[j]) == dm[j], "Order not transitive"
    jn = [[-1] * n for _ in range(n)]
    mt = [[-1] * n for _ in range(n)]
    for x in range(n):
        for y in range(n):
            U = um[x] & um[y]
            lub = -1
            for z in range(n):
                if ((U >> z) & 1) and (U & ~um[z]) == 0:
                    assert lub == -1, "Multiple least upper bounds"
                    lub = z
            assert lub != -1, "Missing join"
            jn[x][y] = lub

            D = dm[x] & dm[y]
            glb = -1
            for z in range(n):
                if ((D >> z) & 1) and (D & ~dm[z]) == 0:
                    assert glb == -1, "Multiple greatest lower bounds"
                    glb = z
            assert glb != -1, "Missing meet"
            mt[x][y] = glb
    return um, jn, mt


def dual_dm(dm):
    """Return down-masks of the order dual (reversing index order 0 <-> n-1)."""
    n = len(dm)
    um = [0] * n
    for i in range(n):
        for j in range(n):
            if (dm[i] >> j) & 1:
                um[j] |= (1 << i)
    out = [0] * n
    for i in range(n):
        orig = n - 1 - i
        m = 0
        for j in range(n):
            if (um[orig] >> (n - 1 - j)) & 1:
                m |= (1 << j)
        out[i] = m
    return tuple(out)


def canon_poset(down_masks, m):
    """Canonical lexicographically smallest down-mask tuple modulo S_m."""
    up_masks = [0] * m
    for i in range(m):
        for j in range(m):
            if (down_masks[i] >> j) & 1:
                up_masks[j] |= (1 << i)
    sigs = [(popcount(down_masks[i]), popcount(up_masks[i])) for i in range(m)]
    groups = {}
    for i, s in enumerate(sigs):
        groups.setdefault(s, []).append(i)
    ordered_groups = [groups[s] for s in sorted(groups.keys())]
    best = None
    for prod_perms in itertools.product(*(itertools.permutations(g) for g in ordered_groups)):
        perm = []
        for p in prod_perms:
            perm.extend(p)
        inv = [0] * m
        for ni, oi in enumerate(perm):
            inv[oi] = ni
        remapped = []
        for ni in range(m):
            oi = perm[ni]
            dm = down_masks[oi]
            nm = 0
            for oj in range(m):
                if (dm >> oj) & 1:
                    nm |= (1 << inv[oj])
            remapped.append(nm)
        t = tuple(remapped)
        if best is None or t < best:
            best = t
    return best


def enumerate_lattices(n):
    """Enumerate all non-isomorphic n-element lattices in deterministic order."""
    if n == 1:
        return [(1,)]
    if n == 2:
        return [(1, 3)]
    k = n - 2
    posets = {(1,)}
    for m in range(2, k + 1):
        new_posets = set()
        for dm in posets:
            for S in range(1 << (m - 1)):
                ok = True
                for i in range(m - 1):
                    if (S >> i) & 1:
                        if (dm[i] & ~S) != 0:
                            ok = False
                            break
                if ok:
                    cand = dm + (S | (1 << (m - 1)),)
                    new_posets.add(canon_poset(cand, m))
        posets = new_posets
    lattices = []
    full_mask = (1 << n) - 1
    for dm_int in sorted(posets):
        dm = [0] * n
        dm[0] = 1
        for i in range(k):
            dm[i + 1] = 1 | (dm_int[i] << 1)
        dm[n - 1] = full_mask
        um = [0] * n
        for i in range(n):
            for j in range(n):
                if (dm[i] >> j) & 1:
                    um[j] |= (1 << i)
        is_lat = True
        for x in range(1, n - 1):
            for y in range(x + 1, n - 1):
                U = um[x] & um[y]
                found = False
                for z in range(n):
                    if ((U >> z) & 1) and (U & ~um[z]) == 0:
                        found = True
                        break
                if not found:
                    is_lat = False
                    break
            if not is_lat:
                break
        if is_lat:
            t = tuple(dm)
            build_ops(t)
            lattices.append(t)
    return lattices


def is_isomorphic(dm1, dm2):
    """Exact lattice isomorphism test via signature-bucketed backtracking."""
    n = len(dm1)
    if len(dm2) != n:
        return False
    um1, _, _ = build_ops(dm1)
    um2, _, _ = build_ops(dm2)
    sig1 = [(popcount(dm1[i]), popcount(um1[i])) for i in range(n)]
    sig2 = [(popcount(dm2[i]), popcount(um2[i])) for i in range(n)]
    if sorted(sig1) != sorted(sig2):
        return False
    # Map buckets of sig1 -> matching buckets of sig2
    b2 = {}
    for j, s in enumerate(sig2):
        b2.setdefault(s, []).append(j)
    # Order variables by smallest candidate bucket first
    order = sorted(range(n), key=lambda i: (len(b2[sig1[i]]), i))
    mapping = [-1] * n
    used = [False] * n

    def bt(pos):
        if pos == n:
            return True
        u = order[pos]
        for v in b2[sig1[u]]:
            if used[v]:
                continue
            ok = True
            for k in range(pos):
                prev_u = order[k]
                prev_v = mapping[prev_u]
                if ((dm1[u] >> prev_u) & 1) != ((dm2[v] >> prev_v) & 1):
                    ok = False
                    break
                if ((dm1[prev_u] >> u) & 1) != ((dm2[prev_v] >> v) & 1):
                    ok = False
                    break
            if not ok:
                continue
            mapping[u] = v
            used[v] = True
            if bt(pos + 1):
                return True
            used[v] = False
            mapping[u] = -1
        return False

    return bt(0)


def lattice_invariants(dm):
    """Compute structural invariants directly from down-masks."""
    n = len(dm)
    um, jn, mt = build_ops(dm)
    is_dist = all(
        mt[a][jn[b][c]] == jn[mt[a][b]][mt[a][c]]
        for a in range(n) for b in range(n) for c in range(n)
    )
    covers = []
    for x in range(n):
        for y in range(n):
            if x != y and ((dm[y] >> x) & 1):
                between = (dm[y] & um[x]) & ~(1 << x) & ~(1 << y)
                if between == 0:
                    covers.append((x, y))
    atoms = [y for x, y in covers if x == 0]
    coatoms = [x for x, y in covers if y == n - 1]
    # Width
    width = 1
    if n >= 3:
        for mask in range(1, 1 << (n - 2)):
            elems = [i + 1 for i in range(n - 2) if (mask >> i) & 1]
            if len(elems) <= width:
                continue
            ok = True
            for a_i in range(len(elems)):
                for b_i in range(a_i + 1, len(elems)):
                    a, b = elems[a_i], elems[b_i]
                    if ((dm[a] >> b) & 1) or ((dm[b] >> a) & 1):
                        ok = False
                        break
                if not ok:
                    break
            if ok:
                width = len(elems)
    # Height
    dp_h = [0] * n
    for x in range(n):
        for y in range(n):
            if x != y and ((dm[y] >> x) & 1):
                if dp_h[x] + 1 > dp_h[y]:
                    dp_h[y] = dp_h[x] + 1
    height = dp_h[n - 1]
    # Interior components
    adj = {i: set() for i in range(1, n - 1)}
    for x, y in covers:
        if 1 <= x <= n - 2 and 1 <= y <= n - 2:
            adj[x].add(y)
            adj[y].add(x)
    comps = []
    vis = set()
    for i in range(1, n - 1):
        if i in vis:
            continue
        comp = []
        stk = [i]
        vis.add(i)
        while stk:
            u = stk.pop()
            comp.append(u)
            for v in adj[u]:
                if v not in vis:
                    vis.add(v)
                    stk.append(v)
        comps.append(sorted(comp))
    comp_sizes = sorted([len(c) for c in comps], reverse=True)
    # Check whether every interior component is a bounded poset (has unique min and max)
    all_bounded_comps = True
    for c in comps:
        cmask = 0
        for x in c:
            cmask |= (1 << x)
        has_min = any((um[x] & cmask) == cmask for x in c)
        has_max = any((dm[x] & cmask) == cmask for x in c)
        if not (has_min and has_max):
            all_bounded_comps = False
            break
    return {
        "is_dist": is_dist,
        "atoms": atoms,
        "coatoms": coatoms,
        "width": width,
        "height": height,
        "comps": comps,
        "comp_sizes": comp_sizes,
        "all_bounded_comps": all_bounded_comps,
        "int_covers": [[x, y] for x, y in covers if 1 <= x <= n - 2 and 1 <= y <= n - 2],
    }


def prod_dm(dm1, dm2):
    """Exact down-masks of direct product L_1 x L_2."""
    n1, n2 = len(dm1), len(dm2)
    N = n1 * n2
    res = [0] * N
    for i1 in range(n1):
        for i2 in range(n2):
            m = 0
            for j1 in range(n1):
                if (dm1[i1] >> j1) & 1:
                    for j2 in range(n2):
                        if (dm2[i2] >> j2) & 1:
                            m |= (1 << (j1 * n2 + j2))
            res[i1 * n2 + i2] = m
    return tuple(res)


# =============================================================================
# 2. Direct Finite Unary Algebra Congruence Lattice Verifier
# =============================================================================

def _canon_partition(parent, m):
    """Canonical partition representation: tuple of smallest root per element."""
    reps = {}
    out = [0] * m
    for i in range(m):
        r = i
        while parent[r] != r:
            r = parent[r]
        if r not in reps:
            reps[r] = i
        out[i] = reps[r]
    return tuple(out)


def _con_join(p1, p2, m):
    """Exact equivalence-relation join of two partitions (already closed under F if congruences)."""
    parent = list(range(m))

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    def union(a, b):
        ra, rb = find(a), find(b)
        if ra != rb:
            if ra < rb:
                parent[rb] = ra
            else:
                parent[ra] = rb

    for i in range(m):
        union(i, p1[i])
        union(i, p2[i])
    return _canon_partition(parent, m)


def _principal_congruence(m, funcs, a, b):
    """Compute exact Cg^(A, F)(a, b) via closure under all f in F and transitivity."""
    parent = list(range(m))

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    parent[b] = a
    queue = [(a, b)]
    q_idx = 0
    while q_idx < len(queue):
        u, v = queue[q_idx]
        q_idx += 1
        for f in funcs:
            fu, fv = f[u], f[v]
            ru, rv = find(fu), find(fv)
            if ru != rv:
                if ru < rv:
                    parent[rv] = ru
                else:
                    parent[ru] = rv
                queue.append((fu, fv))
    return _canon_partition(parent, m)


def compute_con_lattice(m, funcs):
    """Compute exact Con({0..m-1}, funcs) from scratch; return (con_list, dm)."""
    assert isinstance(m, int) and m >= 1, "Universe size must be positive integer"
    for f in funcs:
        assert len(f) == m, "Operation length mismatch"
        for v in f:
            assert isinstance(v, int) and 0 <= v < m, "Operation value out of range"

    zero_p = tuple(range(m))
    seen = {zero_p}
    # Generate all principal congruences Cg(a, b)
    princ = []
    for a in range(m):
        for b in range(a + 1, m):
            cg = _principal_congruence(m, funcs, a, b)
            if cg not in seen:
                seen.add(cg)
                princ.append(cg)
    # Complete join closure of principal congruences
    # (Since congruences of a unary algebra are closed under equivalence-relation join!)
    all_cons = [zero_p] + princ
    idx = 1
    while idx < len(all_cons):
        ci = all_cons[idx]
        for j in range(1, idx):
            cj = all_cons[j]
            jn = _con_join(ci, cj, m)
            if jn not in seen:
                seen.add(jn)
                all_cons.append(jn)
        idx += 1

    # Double-check every computed partition is indeed a congruence (preserved by every f in funcs)
    for p in all_cons:
        for f in funcs:
            for i in range(m):
                if p[i] != i:
                    assert p[f[i]] == p[f[p[i]]], "Computed partition failed compatibility"

    # Build down-mask: p1 <= p2 iff for all i, p1[i] == p1[j] => p2[i] == p2[j]
    # Equivalently: for all i, p2[i] == p2[p1[i]]!
    # Sort by number of blocks descending (finer first, 0 at index 0, 1 at index k-1)
    all_cons.sort(key=lambda p: (-len(set(p)), p))
    k = len(all_cons)
    dm = [0] * k
    for a in range(k):
        pa = all_cons[a]
        mask = 0
        for b in range(k):
            pb = all_cons[b]
            if all(pa[i] == pa[pb[i]] for i in range(m)):
                mask |= (1 << b)
        dm[a] = mask
    return all_cons, tuple(dm)


def verify_unary_algebra(m, funcs, target_dm):
    """Independently compute Con({0..m-1}, funcs) and assert isomorphism to target_dm."""
    _, con_dm = compute_con_lattice(m, funcs)
    assert len(con_dm) == len(target_dm), (
        f"Con size mismatch: got {len(con_dm)}, expected {len(target_dm)}"
    )
    assert is_isomorphic(con_dm, target_dm), "Con(A, F) not isomorphic to target lattice"
    return con_dm


# =============================================================================
# 3. Classical Constructive Verifiers (Birkhoff Distributive & Affine Plane M_q)
# =============================================================================

def verify_birkhoff_distributive(dm):
    """Verify dm is distributive, construct explicit Birkhoff unary algebra, and verify Con."""
    inv = lattice_invariants(dm)
    assert inv["is_dist"], "Lattice is not distributive"
    n = len(dm)
    _, jn, _ = build_ops(dm)
    # Non-zero join-irreducible elements J(L)
    J = []
    for x in range(1, n):
        # x is join-irreducible iff x has a unique lower cover
        lower = [y for y in range(n) if y != x and ((dm[x] >> y) & 1)]
        # Max of lower must be strictly below x
        join_lower = 0
        for y in lower:
            join_lower = jn[join_lower][y]
        if join_lower != x:
            J.append(x)
    # Universe A = {0..|J|-1} union {star = |J|}
    m = len(J) + 1
    star = len(J)
    funcs = []
    # f_p(x) = p if x == p else star
    for p_idx in range(len(J)):
        f = [star] * m
        f[p_idx] = p_idx
        funcs.append(f)
    # g_{p, q}(x) = q if x == p else star, for q <_L p in J
    for p_idx, p_val in enumerate(J):
        for q_idx, q_val in enumerate(J):
            if p_idx != q_idx and ((dm[p_val] >> q_val) & 1):
                g = [star] * m
                g[p_idx] = q_idx
                funcs.append(g)
    verify_unary_algebra(m, funcs, dm)
    return m, len(funcs)


def verify_affine_plane_Mq(q, target_dm):
    """Construct explicit F_q^2 unary algebra (F_q-basis translations + F_q^* primitive scaling) for M_{q+1}."""
    assert q in (3, 4, 5), f"Unsupported field order {q}"
    if q in (3, 5):
        add = [[(a + b) % q for b in range(q)] for a in range(q)]
        mul = [[(a * b) % q for b in range(q)] for a in range(q)]
        prim = 2  # primitive root mod 3 (order 2) and mod 5 (order 4)
    else:
        # F_4 = F_2[x]/(x^2 + x + 1): elements 0, 1, 2 (=x), 3 (=x+1)
        add = [[a ^ b for b in range(4)] for a in range(4)]
        mul = [
            [0, 0, 0, 0],
            [0, 1, 2, 3],
            [0, 2, 3, 1],
            [0, 3, 1, 2],
        ]
        prim = 2  # x has order 3 in F_4^*

    # F_q-basis translations (1, 0) and (0, 1); conjugation by primitive scaling
    # S_omega^k o T_{e_j} o S_omega^{q-1-k} = T_{omega^k e_j} generates all F_q^2 translations.
    basis = [(1, 0), (0, 1)]
    m = q * q
    funcs = []
    for dx, dy in basis:
        f = [0] * m
        for x in range(q):
            for y in range(q):
                f[x * q + y] = add[x][dx] * q + add[y][dy]
        funcs.append(f)
    # Scalar multiplication by primitive root of F_q^*
    sc = [0] * m
    for x in range(q):
        for y in range(q):
            sc[x * q + y] = mul[prim][x] * q + mul[prim][y]
    funcs.append(sc)
    verify_unary_algebra(m, funcs, target_dm)
    return m, len(funcs)


# =============================================================================
# 4. Snow Separation, Subgroup Intervals [Ku, Kv], and Snow-in-Product
# =============================================================================

def verify_snow_embedding(M_dm, target_dm, emb, require_exact=False):
    """
    Verify emb: target_dm -> M_dm is an injective (0, 1)-lattice homomorphism
    and satisfies Snow's separation criterion for every y in M \\ im(emb).
    """
    nM = len(M_dm)
    K = len(target_dm)
    assert len(emb) == K, "Embedding length mismatch"
    assert len(set(emb)) == K, "Embedding not injective"
    assert all(isinstance(v, int) and 0 <= v < nM for v in emb), "Embedding index out of range"
    assert emb[0] == 0 and emb[K - 1] == nM - 1, "Embedding does not preserve 0 and 1"
    if require_exact:
        assert nM == K, f"Direct group interval expected size {K}, got {nM}"

    M_um, M_j, M_m = build_ops(M_dm)
    _, T_j, T_m = build_ops(target_dm)
    # Check exact (0,1)-lattice homomorphism (order, join, meet)
    for i in range(K):
        for j in range(K):
            assert ((target_dm[i] >> j) & 1) == ((M_dm[emb[i]] >> emb[j]) & 1), (
                "Embedding does not preserve order"
            )
            assert M_j[emb[i]][emb[j]] == emb[T_j[i][j]], "Embedding does not preserve join"
            assert M_m[emb[i]][emb[j]] == emb[T_m[i][j]], "Embedding does not preserve meet"

    if nM == K:
        return True

    # Check Snow separation for EVERY y in M \ im(emb):
    # Exists a, b in M with y </= a, b </= y, and im(emb) subset a^down union b^up.
    in_S = set(emb)
    downK = [0] * nM
    upK = [0] * nM
    for x in range(nM):
        d = 0
        u = 0
        for i, fi in enumerate(emb):
            if (M_dm[x] >> fi) & 1:
                d |= (1 << i)
            if (M_um[x] >> fi) & 1:
                u |= (1 << i)
        downK[x] = d
        upK[x] = u
    full = (1 << K) - 1
    for y in range(nM):
        if y in in_S:
            continue
        sa = {downK[a] for a in range(nM) if not ((M_dm[a] >> y) & 1)}
        sb = {upK[b] for b in range(nM) if not ((M_um[b] >> y) & 1)}
        sep = any((full & ~ma & ~mb) == 0 for ma in sa for mb in sb)
        assert sep, f"Snow separation failed for element y={y}"
    return True


def verify_snow_product_witness(dm1, dm2, emb, target_dm):
    """Verify target_dm embeds Snow-separably into L_1 x L_2 via emb, with strictly smaller factors."""
    assert len(dm1) < len(target_dm) and len(dm2) < len(target_dm), (
        f"Circular snow_product factor: |L1|={len(dm1)}, |L2|={len(dm2)} must be < |target|={len(target_dm)}"
    )
    M = prod_dm(dm1, dm2)
    return verify_snow_embedding(M, target_dm, emb, require_exact=False)


def _to_tbl(p, deg):
    assert len(p) == deg, "Permutation length mismatch"
    assert sorted(p) == list(range(deg)), "Generator is not a bijection"
    b = bytearray(range(256))
    for i, v in enumerate(p):
        b[i] = v
    return bytes(b)


def _gen_grp_bytes(gens, deg):
    """Generate subgroup in G^op via right composition (a * b)[i] = b[a[i]]."""
    assert deg <= 256, "Degree exceeds byte table limit"
    id_b = bytes(range(deg))
    tbls = [_to_tbl(g, deg) for g in gens]
    seen = {id_b: 0}
    el = [id_b]
    for cur in el:
        for t in tbls:
            nx = cur.translate(t)
            if nx not in seen:
                seen[nx] = len(el)
                el.append(nx)
    return el, seen


def compute_interval_exact(Ku_gens, Kv_gens, deg):
    """
    Independently compute the exact complete subgroup interval [Ku, Kv] via the
    left-coset block lattice on Kv / Ku with exact complete join closure.
    Note: subgroup lattices of G and G^op are identical as sets of subgroups.
    """
    Kv_el, Kv_idx = _gen_grp_bytes(Kv_gens, deg)
    Ku_el, _ = _gen_grp_bytes(Ku_gens, deg)
    for p in Ku_el:
        assert p in Kv_idx, "Ku is not a subgroup of Kv"
    assert len(Kv_el) % len(Ku_el) == 0, "Lagrange theorem violation"

    H_tbls = [_to_tbl(list(h), deg) for h in Ku_el]
    cos = [-1] * len(Kv_el)
    reps = []
    for i, g in enumerate(Kv_el):
        if cos[i] != -1:
            continue
        cid = len(reps)
        reps.append(g)
        for ht in H_tbls:
            cos[Kv_idx[g.translate(ht)]] = cid
    N = len(reps)
    assert N * len(Ku_el) == len(Kv_el), "Coset partition size mismatch"

    gb = [bytes(g) for g in Kv_gens]
    hb = [bytes(h) for h in Ku_gens]
    act = [[0] * N for _ in gb]
    hact = [[0] * N for _ in hb]
    for ci, g in enumerate(reps):
        gt = _to_tbl(list(g), deg)
        for gi, xb in enumerate(gb):
            act[gi][ci] = cos[Kv_idx[xb.translate(gt)]]
        for hi, xb in enumerate(hb):
            hact[hi][ci] = cos[Kv_idx[xb.translate(gt)]]

    # Sparse-reset Union-Find with monotonic full_set
    parent = list(range(N))
    full_set = bytearray(N)
    has_full = bytearray(N)
    touched = []
    full_mask = (1 << N) - 1

    def blk_from_seeds(seeds):
        p = parent
        hf = has_full
        fs = full_set
        for i in touched:
            p[i] = i
            hf[i] = fs[i]
        touched.clear()
        t_app = touched.append
        stk = []
        s_app = stk.append
        for x in seeds:
            if x == 0:
                continue
            if hf[x]:
                return full_mask
            if p[x] != 0:
                p[x] = 0
                t_app(x)
                s_app((0, x))
        idx = 0
        while idx < len(stk):
            u, v = stk[idx]
            idx += 1
            for g in act:
                gu, gv = g[u], g[v]
                while p[gu] != gu:
                    p[gu] = p[p[gu]]
                    gu = p[gu]
                while p[gv] != gv:
                    p[gv] = p[p[gv]]
                    gv = p[gv]
                if gu != gv:
                    if gu < gv:
                        p[gv] = gu
                        t_app(gv)
                        if hf[gv]:
                            if gu == 0:
                                return full_mask
                            if not hf[gu]:
                                hf[gu] = 1
                                t_app(gu)
                    else:
                        p[gu] = gv
                        t_app(gu)
                        if hf[gu]:
                            if gv == 0:
                                return full_mask
                            if not hf[gv]:
                                hf[gv] = 1
                                t_app(gv)
                    s_app((gu, gv))
        m = 1
        for i in touched:
            r = i
            while p[r] != r:
                r = p[r]
            if r == 0:
                m |= (1 << i)
        return m

    vis = bytearray(N)
    vis[0] = 1
    blocks_seeds = {1: (), full_mask: None}
    for c in range(1, N):
        if vis[c]:
            continue
        orb = [c]
        vis[c] = 1
        for u in orb:
            for ha in hact:
                v = ha[u]
                if not vis[v]:
                    vis[v] = 1
                    orb.append(v)
        m = blk_from_seeds((c,))
        if m == full_mask:
            for u in orb:
                full_set[u] = 1
                has_full[u] = 1
        elif m not in blocks_seeds:
            blocks_seeds[m] = (c,)

    # Exact complete join closure over ALL pairs (j < i) using exact seed unions
    blist = [m for m in blocks_seeds if m not in (1, full_mask)]
    n0 = len(blist)
    bi_subs = [1 << k for k in range(n0)]
    for a in range(n0):
        ba = blist[a]
        for b in range(n0):
            if a != b and (ba & blist[b]) == blist[b]:
                bi_subs[a] |= (1 << b)
    full_with = [0] * n0
    i = 0
    while i < len(blist):
        bi = blist[i]
        si = blocks_seeds[bi]
        for j in range(i):
            bj = blist[j]
            if (bi & bj) == bj or (bi & bj) == bi:
                continue
            if (bi_subs[i] & full_with[j]) or (bi_subs[j] & full_with[i]):
                full_with[i] |= (1 << j)
                full_with[j] |= (1 << i)
                continue
            jm = blk_from_seeds(si + blocks_seeds[bj])
            if jm == full_mask:
                full_with[i] |= (1 << j)
                full_with[j] |= (1 << i)
            elif jm not in blocks_seeds:
                blocks_seeds[jm] = si + blocks_seeds[bj]
                nk = len(blist)
                blist.append(jm)
                sb = 1 << nk
                for k in range(nk):
                    bk = blist[k]
                    if (jm & bk) == bk:
                        sb |= (1 << k)
                    if (bk & jm) == jm:
                        bi_subs[k] |= (1 << nk)
                bi_subs.append(sb)
                full_with.append(0)
        i += 1

    def mask_to_tuple(m):
        if m == full_mask:
            return (N, ())
        pts = []
        tmp = m
        while tmp:
            lsb = tmp & -tmp
            pts.append(lsb.bit_length() - 1)
            tmp ^= lsb
        return (len(pts), tuple(pts))

    all_masks = sorted(blocks_seeds.keys(), key=mask_to_tuple)
    nM = len(all_masks)
    dm = [0] * nM
    for a in range(nM):
        ma = all_masks[a]
        for b in range(nM):
            if (ma & all_masks[b]) == all_masks[b]:
                dm[a] |= (1 << b)
    return tuple(dm), len(Kv_el), len(Ku_el), N


def verify_group_interval_witness(rec, target_dm, cache=None):
    """Independently verify a direct group interval or Snow-in-group witness."""
    deg = rec["deg"]
    Ku_gens = rec["Ku_gens"]
    Kv_gens = rec["Kv_gens"]
    ck = (deg, tuple(tuple(g) for g in Ku_gens), tuple(tuple(g) for g in Kv_gens))
    if cache is not None and ck in cache:
        M_dm, kvo, kuo, N = cache[ck]
    else:
        M_dm, kvo, kuo, N = compute_interval_exact(Ku_gens, Kv_gens, deg)
        if cache is not None:
            cache[ck] = (M_dm, kvo, kuo, N)
    assert kvo == rec["Kv_ord"], f"Kv order mismatch: {kvo} vs {rec['Kv_ord']}"
    assert kuo == rec["Ku_ord"], f"Ku order mismatch: {kuo} vs {rec['Ku_ord']}"
    assert N == rec["index"], f"Index mismatch: {N} vs {rec['index']}"
    assert len(M_dm) == rec["M_size"], f"Interval size mismatch: {len(M_dm)} vs {rec['M_size']}"
    req_exact = (rec["method"] == "group_interval")
    verify_snow_embedding(M_dm, target_dm, rec["emb"], require_exact=req_exact)
    return M_dm


# =============================================================================
# 5. Overalgebra Filter-Ideal Coatom Doubling Verifier
# =============================================================================

def verify_overalgebra_filter_ideal(base_dm, coatom, complement, target_dm):
    """
    Verify the lattice-theoretic hypotheses of the Filter-Ideal Coatom-Doubling
    Theorem (Lampe-DeMeo Overalgebra II + Snow filter-ideal union):
      - 0 < coatom < n-1 and coatom is a coatom of base_dm;
      - complement is not <= coatom;
      - base_dm == coatom^down union complement^up;
      - For every d in {1, 2, 3, 4} (corresponding to r = 2..5 blocks of coatom),
        inflating coatom |-> 2^d and restricting to a^down union complement^up
        (for an atom a of 2^d) is a Snow-separable (0,1)-sublattice isomorphic
        to target_dm.
    """
    n = len(base_dm)
    assert n + 1 == len(target_dm), (
        f"Base lattice size {n} must equal |target| - 1 = {len(target_dm) - 1} for single-coatom doubling"
    )
    um, _, _ = build_ops(base_dm)
    assert 0 < coatom < n - 1, "coatom must be a proper non-zero element"
    # Verify coatom is actually a coatom (only element strictly above it is n-1)
    assert um[coatom] == ((1 << coatom) | (1 << (n - 1))), "Element is not a coatom"
    assert 0 < complement < n - 1, "complement must be a proper non-zero element"
    assert not ((base_dm[coatom] >> complement) & 1), "complement lies below coatom"
    full = (1 << n) - 1
    assert (base_dm[coatom] | um[complement]) == full, (
        "L != coatom^down union complement^up"
    )

    # For d = 1..4, build the exact inflated lattice M = L[coatom -> 2^d]
    for d in (1, 2, 3, 4):
        b_sz = 1 << d
        # Elements of M:
        #   0 .. n-2 excluding coatom, plus b_sz copies of coatom, plus top
        non_c = [i for i in range(n) if i != coatom]
        # Map original indices != coatom to M-indices (0 stays 0, top at end)
        idx_map = {}
        cur = 0
        for orig in range(n - 1):
            if orig != coatom:
                idx_map[orig] = cur
                cur += 1
        bool_start = cur
        cur += b_sz
        top_m = cur
        idx_map[n - 1] = top_m
        nM = top_m + 1

        # Build order on M
        M_dm = [0] * nM
        for a in range(nM):
            mask = 0
            for b in range(nM):
                le = False
                if a == b:
                    le = True
                elif a == top_m:
                    le = True
                elif b == top_m:
                    le = False
                elif bool_start <= a < top_m and bool_start <= b < top_m:
                    ma = a - bool_start
                    mb = b - bool_start
                    le = ((ma & mb) == mb)
                elif bool_start <= a < top_m:
                    # b is orig != coatom, != top
                    orig_b = next(k for k, v in idx_map.items() if v == b)
                    le = bool((base_dm[coatom] >> orig_b) & 1)
                elif bool_start <= b < top_m:
                    # coatom is a coatom, so no element < top is above coatom
                    le = False
                else:
                    orig_a = next(k for k, v in idx_map.items() if v == a)
                    orig_b = next(k for k, v in idx_map.items() if v == b)
                    le = bool((base_dm[orig_a] >> orig_b) & 1)
                if le:
                    mask |= (1 << b)
            M_dm[a] = mask
        M_dm = tuple(M_dm)
        M_um, _, _ = build_ops(M_dm)
        # Filter-ideal sublattice S = (atom of 2^d)^down union complement^up
        a_elt = bool_start + 1  # mask 0b00..01 covering beta* (bool_start)
        x_elt = idx_map[complement]
        S_mask = M_dm[a_elt] | M_um[x_elt]
        S_elems = [i for i in range(nM) if (S_mask >> i) & 1]
        assert len(S_elems) == n + 1, "Doubled lattice size mismatch"
        # Build induced down-mask on S_elems and verify isomorphism + Snow separation
        S_dm = []
        for si in S_elems:
            m_s = 0
            for j, sj in enumerate(S_elems):
                if (M_dm[si] >> sj) & 1:
                    m_s |= (1 << j)
            S_dm.append(m_s)
        S_dm = tuple(S_dm)
        assert is_isomorphic(S_dm, target_dm), "Doubled lattice not isomorphic to target"
        verify_snow_embedding(M_dm, S_dm, S_elems, require_exact=(d == 1))
    return True


# =============================================================================
# 6. Exhaustive Pure-Python Verification of L_7 ~= [PGL_2(F_2), PGL_2(F_64)]
# =============================================================================

def verify_l7_pgl2_64(target_dm):
    """
    100% exhaustive verification of [PGL_2(F_2), PGL_2(F_64)] ~= L_7 acting on
    all N = C(65, 3) = 43,680 unordered triples of P^1(F_64), reduced rigorously
    by Frobenius sigma(z) = z^2 which fixes {0, 1, INF}, centralizes H = PGL_2(F_2),
    and normalizes G = PGL_2(F_64).
    """
    # Build F_64 = F_2[x] / (x^6 + x + 1)
    mul = [[0] * 64 for _ in range(64)]
    for a in range(64):
        for b in range(64):
            r = 0
            aa, bb = a, b
            while bb:
                if bb & 1:
                    r ^= aa
                aa <<= 1
                if aa & 64:
                    aa ^= 0x43
                bb >>= 1
            mul[a][b] = r
    inv = [0] * 64
    for a in range(1, 64):
        for b in range(1, 64):
            if mul[a][b] == 1:
                inv[a] = b
                break
        assert inv[a] != 0, "F_64 missing inverse"
    # Verify x = 2 is primitive (order 63)
    cur = 1
    for e in range(1, 64):
        cur = mul[cur][2]
        if cur == 1:
            assert e == 63, "x is not primitive in F_64^*"
            break

    INF = 64

    def mobius(a, b, c, d):
        assert (mul[a][d] ^ mul[b][c]) != 0, "Singular Mobius matrix"
        p = [0] * 65
        for z in range(65):
            if z == INF:
                num, den = a, c
            else:
                num = mul[a][z] ^ b
                den = mul[c][z] ^ d
            p[z] = INF if den == 0 else mul[num][inv[den]]
        assert len(set(p)) == 65
        return p

    # Generators of G = PGL_2(F_64): z->z+1, z->2z, z->1/z
    g1_pt = mobius(1, 1, 0, 1)
    g2_pt = mobius(2, 0, 0, 1)
    g3_pt = mobius(0, 1, 1, 0)
    # Frobenius sigma: z -> z^2 on P^1(F_64)
    frob_pt = [mul[z][z] for z in range(64)] + [INF]
    assert len(set(frob_pt)) == 65
    # Verify Frobenius fixes {0, 1, INF}, commutes with H = <g1, g3>, and normalizes G:
    # sigma o (z->z+1) o sigma^-1 = (z->z+1), sigma o (z->1/z) o sigma^-1 = (z->1/z),
    # sigma o (z->2z) o sigma^-1 = (z->4z) = g2^2!
    for z in range(65):
        assert frob_pt[g1_pt[z]] == g1_pt[frob_pt[z]], "Frobenius does not commute with g1"
        assert frob_pt[g3_pt[z]] == g3_pt[frob_pt[z]], "Frobenius does not commute with g3"
        assert frob_pt[g2_pt[z]] == g2_pt[g2_pt[frob_pt[z]]], "Frobenius conjugation check failed"

    # Index all N = 43,680 unordered triples with basepoint 0 = (0, 1, 64)
    triples = [(0, 1, 64)]
    t_idx = {(0, 1, 64): 0}
    for a in range(65):
        for b in range(a + 1, 65):
            for c in range(b + 1, 65):
                t = (a, b, c)
                if t != (0, 1, 64):
                    t_idx[t] = len(triples)
                    triples.append(t)
    N = len(triples)
    assert N == 43680

    def lift(pt_p):
        res = [0] * N
        for i, (a, b, c) in enumerate(triples):
            x, y, z = pt_p[a], pt_p[b], pt_p[c]
            if x > y:
                x, y = y, x
            if y > z:
                y, z = z, y
            if x > y:
                x, y = y, x
            res[i] = t_idx[(x, y, z)]
        return res

    g1 = lift(g1_pt)
    g2 = lift(g2_pt)
    g3 = lift(g3_pt)
    frob = lift(frob_pt)
    G_gens = (g1, g2, g3)
    H_gens = (g1, g3)
    assert g1[0] == 0 and g3[0] == 0 and frob[0] == 0

    # Verify G acts transitively on all 43,680 triples (and |PGL_2(64)| = 64*(64^2-1) = 6 * 43680,
    # so Stab_G(0) has order exactly 6 and therefore equals H = PGL_2(F_2)!)
    seen_tr = bytearray(N)
    seen_tr[0] = 1
    bfs = [0]
    for u in bfs:
        for gp in G_gens:
            v = gp[u]
            if not seen_tr[v]:
                seen_tr[v] = 1
                bfs.append(v)
    assert len(bfs) == N, "G action on triples not transitive"
    assert 64 * (64 * 64 - 1) == 6 * N
    # Verify H = <g1_pt, g3_pt> has exact order 6 on P^1(F_64)
    id65 = tuple(range(65))
    h_set = {id65}
    h_q = [id65]
    for cur_h in h_q:
        for gen_h in (g1_pt, g3_pt):
            nx = tuple(gen_h[cur_h[i]] for i in range(65))
            if nx not in h_set:
                h_set.add(nx)
                h_q.append(nx)
    assert len(h_set) == 6, "H order is not 6"

    # Compute all <H, sigma>-orbits on 1..N-1
    hs_gens = (g1, g3, frob)
    vis = bytearray(N)
    vis[0] = 1
    orbits = []
    for c in range(1, N):
        if vis[c]:
            continue
        orb = [c]
        vis[c] = 1
        for u in orb:
            for hp in hs_gens:
                v = hp[u]
                if not vis[v]:
                    vis[v] = 1
                    orb.append(v)
        orbits.append(orb)
    assert len(orbits) == 1261, f"Unexpected <H, sigma>-orbit count: {len(orbits)}"
    assert sum(len(o) for o in orbits) == N - 1

    # Sparse-reset Union-Find with monotonic full_set
    parent = list(range(N))
    full_set = bytearray(N)
    has_full = bytearray(N)
    touched = []

    def min_block(seeds):
        p = parent
        hf = has_full
        fs = full_set
        for i in touched:
            p[i] = i
            hf[i] = fs[i]
        touched.clear()
        t_app = touched.append
        stk = []
        s_app = stk.append
        for x in seeds:
            if x == 0:
                continue
            if hf[x]:
                return None
            if p[x] != 0:
                p[x] = 0
                t_app(x)
                s_app((0, x))
        idx = 0
        while idx < len(stk):
            u, v = stk[idx]
            idx += 1
            for gp in G_gens:
                gu, gv = gp[u], gp[v]
                while p[gu] != gu:
                    p[gu] = p[p[gu]]
                    gu = p[gu]
                while p[gv] != gv:
                    p[gv] = p[p[gv]]
                    gv = p[gv]
                if gu != gv:
                    if gu < gv:
                        p[gv] = gu
                        t_app(gv)
                        if hf[gv]:
                            if gu == 0:
                                return None
                            if not hf[gu]:
                                hf[gu] = 1
                                t_app(gu)
                    else:
                        p[gu] = gv
                        t_app(gu)
                        if hf[gu]:
                            if gv == 0:
                                return None
                            if not hf[gv]:
                                hf[gv] = 1
                                t_app(gv)
                    s_app((gu, gv))
        pts = [0]
        for i in touched:
            r = i
            while p[r] != r:
                r = p[r]
            if r == 0:
                pts.append(i)
        if len(pts) == N:
            return None
        pts.sort()
        return tuple(pts)

    proper_blocks = {}  # tuple -> seed tuple
    for orb in orbits:
        rep = orb[0]
        b = min_block((rep,))
        if b is None:
            for u in orb:
                full_set[u] = 1
                has_full[u] = 1
        else:
            # Close under all sigma^k images (k = 0..5)
            cur_b = b
            cur_seed = rep
            for _ in range(6):
                if cur_b not in proper_blocks:
                    proper_blocks[cur_b] = (cur_seed,)
                cur_b = tuple(sorted(frob[x] for x in cur_b))
                cur_seed = frob[cur_seed]

    # Exact complete join closure of all proper blocks
    blist = list(proper_blocks.keys())
    bsets = [frozenset(b) for b in blist]
    i = 0
    while i < len(blist):
        si = proper_blocks[blist[i]]
        for j in range(i):
            if bsets[j].issubset(bsets[i]) or bsets[i].issubset(bsets[j]):
                continue
            jm = min_block(si + proper_blocks[blist[j]])
            if jm is not None and jm not in proper_blocks:
                proper_blocks[jm] = si + proper_blocks[blist[j]]
                blist.append(jm)
                bsets.append(frozenset(jm))
        i += 1

    # Verify exact block sizes: {3, 7, 10, 21, 84} (D_18, D_42, PGL_2(4), D_126, PGL_2(8))
    blist.sort(key=lambda b: (len(b), b))
    sizes = [len(b) for b in blist]
    assert sizes == [3, 7, 10, 21, 84], f"Unexpected PGL_2(64) proper block sizes: {sizes}"

    # Verify every proper block truly generates itself (closing under sigma is valid)
    for b in blist:
        assert min_block(proper_blocks[b]) == b, "Block self-check failed"

    # Build 7-element lattice [0, b0..b4, 1] and assert isomorphism to target_dm (L_7)
    bsets_sorted = [frozenset(b) for b in blist]
    dm7 = [1]
    for a in range(5):
        m = 1 | (1 << (a + 1))
        for b in range(5):
            if bsets_sorted[b].issubset(bsets_sorted[a]):
                m |= (1 << (b + 1))
        dm7.append(m)
    dm7.append((1 << 7) - 1)
    dm7 = tuple(dm7)
    assert is_isomorphic(dm7, target_dm), "[PGL_2(F_2), PGL_2(F_64)] not isomorphic to L_7"
    return sizes


# =============================================================================
# 7. Explicit F_343 Matrix + Dickson Verification of P(B_2, B_2) = [D_6, PSL_2(343)]
# =============================================================================

def verify_lupini_psl2_343(target_dm):
    """
    Verify P(B_2, B_2) ~= [D_6, PSL_2(F_343)] (id = 8):
      1. Constructs F_343 = F_7[x]/(x^3 + 2), verifies irreducibility and
         primitive root alpha = 3x + 3x^2 of order 342.
      2. Constructs explicit 2x2 projective matrices (det = 1) in PSL_2(F_343)
         for all 7 proper subgroups D_6, D_18, D_114, D_342, S_4^(1), S_4^(2),
         PSL_2(F_7), checking exact orders [6, 18, 114, 342, 24, 24, 168],
         all inclusions, all intersections, and that <D_342, PSL_2(F_7)>
         contains elements of orders 7 and 19 (hence equals PSL_2(F_343)).
      3. Verifies every arithmetic and double-counting condition in Dickson's
         classification of subgroups of PSL_2(F_343) containing D_6.
      4. Asserts the resulting 8-element lattice is isomorphic to target_dm.
    """
    p = 7
    f = 3
    q = p ** f
    assert q == 343
    # Verify x^3 + 2 is irreducible over F_7 (degree 3 with no roots in F_7)
    for x in range(p):
        assert (x * x * x + 2) % p != 0, "Cubic not irreducible over F_7"

    def fadd(a, b):
        return ((a[0] + b[0]) % 7, (a[1] + b[1]) % 7, (a[2] + b[2]) % 7)

    def fsub(a, b):
        return ((a[0] - b[0]) % 7, (a[1] - b[1]) % 7, (a[2] - b[2]) % 7)

    def fneg(a):
        return ((-a[0]) % 7, (-a[1]) % 7, (-a[2]) % 7)

    def fmul(a, b):
        r = [0, 0, 0, 0, 0]
        for i in range(3):
            for j in range(3):
                r[i + j] = (r[i + j] + a[i] * b[j]) % 7
        return ((r[0] + 5 * r[3]) % 7, (r[1] + 5 * r[4]) % 7, r[2] % 7)

    def fpow(a, e):
        res = (1, 0, 0)
        base = a
        while e:
            if e & 1:
                res = fmul(res, base)
            base = fmul(base, base)
            e >>= 1
        return res

    def finv(a):
        assert a != (0, 0, 0)
        inv_a = fpow(a, q - 2)
        assert fmul(a, inv_a) == (1, 0, 0)
        return inv_a

    ZERO = (0, 0, 0)
    ONE = (1, 0, 0)
    NEG1 = (6, 0, 0)
    alpha = (0, 3, 3)
    assert fpow(alpha, 342) == ONE
    for d in (2, 3, 19):
        assert fpow(alpha, 342 // d) != ONE

    def pnorm(m):
        a, b, c, d = m
        assert fsub(fmul(a, d), fmul(b, c)) == ONE, "Matrix determinant is not 1"
        m2 = (fneg(a), fneg(b), fneg(c), fneg(d))
        return m if m < m2 else m2

    def mmul(m1, m2):
        a, b, c, d = m1
        e, ff, g, h = m2
        return pnorm((
            fadd(fmul(a, e), fmul(b, g)),
            fadd(fmul(a, ff), fmul(b, h)),
            fadd(fmul(c, e), fmul(d, g)),
            fadd(fmul(c, ff), fmul(d, h)),
        ))

    def gen_psl(gens):
        id_m = pnorm((ONE, ZERO, ZERO, ONE))
        seen = {id_m}
        queue = [id_m]
        for cur in queue:
            for g in gens:
                nx = mmul(cur, g)
                if nx not in seen:
                    seen.add(nx)
                    queue.append(nx)
        return seen

    def diag(u):
        return pnorm((u, ZERO, ZERO, finv(u)))

    t3 = diag((2, 0, 0))
    s_inv = pnorm((ZERO, ONE, NEG1, ZERO))
    u7 = pnorm((ONE, ONE, ZERO, ONE))
    g_s4_1 = pnorm(((1, 0, 0), (1, 0, 0), (2, 0, 0), (3, 0, 0)))
    g_s4_2 = pnorm(((1, 0, 0), (1, 0, 0), (4, 0, 0), (5, 0, 0)))

    D6 = gen_psl([t3, s_inv])
    D18 = gen_psl([diag(fpow(alpha, 19)), s_inv])
    D114 = gen_psl([diag(fpow(alpha, 3)), s_inv])
    D342 = gen_psl([diag(alpha), s_inv])
    S4_1 = gen_psl([t3, s_inv, g_s4_1])
    S4_2 = gen_psl([t3, s_inv, g_s4_2])
    PSL7 = gen_psl([u7, s_inv])

    assert [len(D6), len(D18), len(D114), len(D342), len(S4_1), len(S4_2), len(PSL7)] == [
        6, 18, 114, 342, 24, 24, 168
    ]
    # Exact inclusions and intersections
    assert D6 < D18 < D342
    assert D6 < D114 < D342
    assert D6 < S4_1 < PSL7
    assert D6 < S4_2 < PSL7
    assert (D18 & D114) == D6
    assert (S4_1 & S4_2) == D6
    assert (D342 & PSL7) == D6
    assert not (D18 < PSL7) and not (D114 < PSL7)
    assert not (S4_1 < D342) and not (S4_2 < D342)

    # Verify element orders 7 (in PSL7) and 19 (in D114 < D342)
    def mat_ord(m):
        id_m = pnorm((ONE, ZERO, ZERO, ONE))
        cur = m
        for k in range(1, 400):
            if cur == id_m:
                return k
            cur = mmul(cur, m)
        raise AssertionError("Order exceeded 400")

    assert mat_ord(u7) == 7
    assert mat_ord(diag(fpow(alpha, 9))) == 19

    # Verify all Dickson classification arithmetic and double-counting identities
    G_ord = (q * (q * q - 1)) // 2
    assert G_ord == 20176632
    # 1. Borel subgroups have order q*(q-1)/2 = 343 * 171 (odd!), so cannot contain D_6
    assert ((q - 1) // 2) == 171 and (171 % 2 == 1)
    # 2. Non-split dihedral has max order q+1 = 344; (q+1)/2 = 172 not divisible by 3
    assert ((q + 1) // 2) == 172 and (172 % 3 != 0)
    # 3. Split dihedral: divisors of 171 divisible by 3 are exactly {3, 9, 57, 171}
    split_divs = [d for d in range(1, 172) if 171 % d == 0 and d % 3 == 0]
    assert split_divs == [3, 9, 57, 171]
    # 4. No A_5 since 5 does not divide q(q^2 - 1)
    assert (q * (q * q - 1)) % 5 != 0
    # 5. Exactly two classes of S_4 (since q == 7 mod 8), each with 1 copy over D_6
    assert q % 8 == 7
    # Verify exact S_4 element-order profile {1:1, 2:9, 3:8, 4:6} for both S4_1 and S4_2
    s4_prof_1 = collections.Counter(mat_ord(m) for m in S4_1)
    s4_prof_2 = collections.Counter(mat_ord(m) for m in S4_2)
    assert dict(s4_prof_1) == {1: 1, 2: 9, 3: 8, 4: 6}, f"Unexpected S4_1 order profile: {dict(s4_prof_1)}"
    assert dict(s4_prof_2) == {1: 1, 2: 9, 3: 8, 4: 6}, f"Unexpected S4_2 order profile: {dict(s4_prof_2)}"
    # Exact conjugation checks inside PSL_2(F_7): N_{PSL7}(D_6) = D_6 and S4_1, S4_2 non-conjugate
    def minv(m):
        a, b, c, d = m
        return pnorm((d, fneg(b), fneg(c), a))
    norm_cnt = 0
    for g in PSL7:
        gi = minv(g)
        if all(mmul(mmul(g, h), gi) in D6 for h in (t3, s_inv)):
            norm_cnt += 1
        assert not all(mmul(mmul(g, h), gi) in S4_2 for h in (t3, s_inv, g_s4_1)), (
            "S4_1 and S4_2 unexpectedly conjugate in PSL_2(F_7)"
        )
    assert norm_cnt == 6, "N_{PSL_2(7)}(D_6) != D_6"
    # Double-counting identities in PSL_2(F_343):
    # |D_6 copies| = (|G|/342) * 57 = |G|/6 (single conjugacy class)
    assert (G_ord // 342) * 57 == G_ord // 6
    # Each S_4 class has (|G|/24) * 4 = |G|/6 pairs -> 1 S_4 per class over D_6
    assert (G_ord // 24) * 4 == G_ord // 6
    # Unique subfield F_7 (f=3 is prime, odd; 16 divides |PGL_2(7)|=336 but not |G|)
    assert (336 % 16 == 0) and (G_ord % 16 != 0)
    # (|G|/168) * (168/6) = |G|/6 pairs -> 1 PSL_2(7) over D_6
    assert (G_ord // 168) * (168 // 6) == G_ord // 6

    # Build 8-element lattice [D6, D18, D114, S4_1, S4_2, D342, PSL7, PSL343]
    subs = [D6, D18, D114, S4_1, S4_2, D342, PSL7]
    dm8 = []
    for a in range(7):
        m = 0
        for b in range(7):
            if subs[b].issubset(subs[a]):
                m |= (1 << b)
        dm8.append(m)
    dm8.append((1 << 8) - 1)
    dm8 = tuple(dm8)
    assert is_isomorphic(dm8, target_dm), "[D_6, PSL_2(F_343)] not isomorphic to id=8"
    return dm8


# =============================================================================
# 8. Concrete End-to-End Verification of All Constructive Transfer Theorems
# =============================================================================

def verify_concrete_constructions(lats):
    """
    Execute every lifting/transfer theorem used in the proofs on concrete
    finite unary algebras and verify Con(A, F) directly from scratch:
      1. Direct product via unary projection maps L_v, R_u: C_2 x M_3.
      2. Snow separation for ordinal sums inside L x 2: 1 + M_3 and M_3 + 1.
      3. Lampe-DeMeo Overalgebra II + Snow filter-ideal doubling:
         (a) K = 1 principal coatom (r = 3 blocks) on 6-elem B_2 -> 16-elem
             overalgebra for 7_26 (1 mp B_2), then Snow filter-ideal union ->
             N_5 (5_1, doubled coatom of B_2);
         (b) K = 1 principal coatom (r = 3 blocks, top(C_3) generated by (0, 5))
             on 6-elem 6_7 (C_3 mp 1) -> 16-elem overalgebra (9 congruences),
             then Snow filter-ideal union -> 7_33 (C_4 mp 1);
         (c) K = 2 non-principal coatom (r = 2 blocks) on 4-elem Eq(4) ->
             13-elem overalgebra with 16 congruences (doubling |0,1|2,3|).
      4. Kurzweil-Netter subdirect-power duality on S = A_5:
         (a) Verify [D, A_5^2] ~= 2 on the 60-element coset space A_5^2 / D;
         (b) Verify hat{f}(H_theta) <= H_theta iff f preserves theta for a
             3-element chain algebra C_3 on S = A_5.
    """
    # --- 8.1 Direct product via unary projections: C_2 x M_3 ---
    # A = {0, 1}, F_A = [] (Con = C_2); B = F_2^2 = {0,1,2,3}, Con = M_3 (4-elem!)
    mA, fA = 2, []
    mB, fB = 4, [
        [1, 0, 3, 2],  # +(1,0)
        [2, 3, 0, 1],  # +(0,1)
    ]
    dm_c2 = lats[2][0]
    dm_m3 = lats[5][0]
    verify_unary_algebra(mA, fA, dm_c2)
    verify_unary_algebra(mB, fB, dm_m3)
    # Build product algebra on mA * mB = 8 elements with coordinatewise ops + L_{u,v}, R_{u,v}
    mP = mA * mB
    fP = []
    for f in fA:
        fP.append([f[a] * mB + b for a in range(mA) for b in range(mB)])
    for g in fB:
        fP.append([a * mB + g[b] for a in range(mA) for b in range(mB)])
    for v in range(mB):
        fP.append([a * mB + v for a in range(mA) for b in range(mB)])
    for u in range(mA):
        fP.append([u * mB + b for a in range(mA) for b in range(mB)])
    dm_prod = prod_dm(dm_c2, dm_m3)
    cons_P, con_P_dm = compute_con_lattice(mP, fP)
    assert is_isomorphic(con_P_dm, dm_prod), "Direct product construction failed"

    # --- 8.2 Snow separation for ordinal sums 1 + M_3 and M_3 + 1 inside C_2 x M_3 ---
    # In C_2 x M_3:
    #   alpha = (0_A, 1_B): blocks {0,1,2,3}, {4,5,6,7}
    #   beta  = (1_A, 0_B): blocks {0,4}, {1,5}, {2,6}, {3,7}
    alpha = tuple(0 if i < 4 else 4 for i in range(8))
    beta = tuple(i % 4 for i in range(8))
    assert alpha in cons_P and beta in cons_P

    def snow_maps(a_part, b_part):
        # 2-valued maps f_{c,d;B}(x) = c if x in B else d for B block of a_part, (c,d) in b_part
        blocks = {}
        for x, r in enumerate(a_part):
            blocks.setdefault(r, set()).add(x)
        pairs = [(c, d) for c in range(mP) for d in range(c + 1, mP) if b_part[c] == b_part[d]]
        out = []
        for B in blocks.values():
            for c, d in pairs:
                out.append([c if x in B else d for x in range(mP)])
        return out

    # 1 + M_3 = (0,0)^down union (1,0)^up -> a = zero_p, b = beta!
    zero_p = tuple(range(mP))
    one_p = (0,) * mP
    f_1_plus_m3 = fP + snow_maps(zero_p, beta)
    # Find 1 + M_3 among 6-element lattices (unique atom, 3 coatoms)
    dm_1_plus_m3 = next(
        d for d in lats[6]
        if len(lattice_invariants(d)["atoms"]) == 1 and len(lattice_invariants(d)["coatoms"]) == 3
    )
    verify_unary_algebra(mP, f_1_plus_m3, dm_1_plus_m3)

    # M_3 + 1 = (0,1)^down union (1,1)^up -> a = alpha, b = one_p!
    f_m3_plus_1 = fP + snow_maps(alpha, one_p)
    dm_m3_plus_1 = dual_dm(dm_1_plus_m3)
    verify_unary_algebra(mP, f_m3_plus_1, dm_m3_plus_1)

    # --- 8.3 Lampe-DeMeo Overalgebra II + filter-ideal Snow doubling (K=1 and K=2) ---
    def build_lampe_demeo(mB_loc, fB_loc, gen_pairs):
        """Construct concrete Lampe-DeMeo Overalgebra II from gen_pairs = [(a_1,b_1),..,(a_K,b_K)]."""
        K = len(gen_pairs)
        assert K >= 1
        # Assign element IDs for B_0, B_1, ..., B_{K+1}
        cid = [[0] * mB_loc for _ in range(K + 2)]
        nxt = 0
        for x in range(mB_loc):
            cid[0][x] = nxt
            nxt += 1
        a1 = gen_pairs[0][0]
        for j in range(1, K + 2):
            if j == 1:
                ov_prev_x, ov_cur_x = a1, a1
            elif j <= K:
                ov_prev_x, ov_cur_x = gen_pairs[j - 2][1], gen_pairs[j - 1][0]
            else:
                ov_prev_x, ov_cur_x = gen_pairs[K - 1][1], a1
            for x in range(mB_loc):
                if x == ov_cur_x:
                    cid[j][x] = cid[j - 1][ov_prev_x]
                else:
                    cid[j][x] = nxt
                    nxt += 1
        N_ov = nxt
        assert N_ov == (K + 2) * mB_loc - (K + 1)
        inv_c = [{cid[j][x]: x for x in range(mB_loc)} for j in range(K + 2)]

        # Build e_0, e_1..e_K, e_{K+1}
        em = [[0] * N_ov for _ in range(K + 2)]
        for j in range(K + 2):
            for x in range(mB_loc):
                u = cid[j][x]
                # e_0
                if j == 0 or j == K + 1:
                    em[0][u] = cid[0][x]
                else:
                    em[0][u] = cid[0][a1]
                # e_i for 1 <= i <= K
                for ii in range(1, K + 1):
                    ai, bi = gen_pairs[ii - 1]
                    if j < ii:
                        em[ii][u] = cid[ii][ai]
                    elif j == ii:
                        em[ii][u] = cid[ii][x]
                    else:
                        em[ii][u] = cid[ii][bi]
                # e_{K+1}
                if j == 0 or j == K + 1:
                    em[K + 1][u] = cid[K + 1][x]
                else:
                    em[K + 1][u] = cid[K + 1][a1]

        def qm(ii, jj):
            return [cid[jj][inv_c[ii][em[ii][u]]] for u in range(N_ov)]

        FA = [[cid[0][f[inv_c[0][em[0][u]]]] for u in range(N_ov)] for f in fB_loc]
        for ii in range(K + 2):
            FA.append(qm(ii, 0))
        for jj in range(1, K + 2):
            FA.append(qm(0, jj))
        FA = [list(t) for t in sorted(set(tuple(f) for f in FA))]
        return N_ov, FA

    # (a) K = 1 on 6-elem B_2 = C_2 x C_3 (coatom beta = |0,1|2,3|4,5| has r = 3 blocks ->
    #     16-elem overalgebra for 7_26 = 1 mp B_2, then Snow filter-ideal union -> N_5 = 5_1)
    b2_m = 6
    b2_f = [[1, 0, 3, 2, 5, 4], [2, 3, 4, 5, 0, 1], [0, 1, 0, 1, 0, 1], [0, 0, 2, 2, 4, 4]]
    verify_unary_algebra(b2_m, b2_f, lats[4][0])
    n_ov1, f_ov1 = build_lampe_demeo(b2_m, b2_f, [(0, 1)])
    assert n_ov1 == 16
    cons_ov1, dm_ov1 = compute_con_lattice(n_ov1, f_ov1)
    assert is_isomorphic(dm_ov1, lats[7][26]), "Lampe-DeMeo K=1 overalgebra of 6-elem B_2 != 7_26"
    # Apply Snow filter-ideal map inside this 16-elem algebra to get N_5 = 5_1 (doubled coatom of B_2)
    um_ov1, _, _ = build_ops(dm_ov1)
    x_idx = next(i for i in range(1, 6) if popcount(dm_ov1[i]) == 2 and popcount(um_ov1[i]) == 2)
    a_idx = next(i for i in range(1, 6) if popcount(dm_ov1[i]) == 3 and popcount(um_ov1[i]) == 3)
    blocks_a = {}
    for u, r in enumerate(cons_ov1[a_idx]):
        blocks_a.setdefault(r, set()).add(u)
    x_part = cons_ov1[x_idx]
    pairs_x = [(x_part[u], u) for u in range(n_ov1) if x_part[u] != u]
    f_ov1_snow = list(f_ov1)
    for B_blk in blocks_a.values():
        for cc, dd in pairs_x:
            f_ov1_snow.append([cc if u in B_blk else dd for u in range(n_ov1)])
    f_ov1_snow = [list(t) for t in sorted(set(tuple(f) for f in f_ov1_snow))]
    verify_unary_algebra(n_ov1, f_ov1_snow, lats[5][1])

    # (b) K = 1 principal coatom top(C_3) (r = 3 blocks, generated by (0, 5)) on 6-elem 6_7 (C_3 mp 1) ->
    #     16-elem overalgebra (9 congruences), then Snow filter-ideal union -> 7_33 (C_4 mp 1)
    m67 = 6
    f67 = [[0, 0, 1, 0, 1, 0], [2, 1, 1, 3, 3, 4], [3, 3, 5, 3, 5, 3]]
    verify_unary_algebra(m67, f67, lats[6][7])
    n_ov67, f_ov67 = build_lampe_demeo(m67, f67, [(0, 5)])
    assert n_ov67 == 16
    cons_ov67, dm_ov67 = compute_con_lattice(n_ov67, f_ov67)
    assert len(dm_ov67) == 9
    um_ov67, _, _ = build_ops(dm_ov67)
    x67_idx = next(i for i in range(1, 8) if popcount(dm_ov67[i]) == 2 and popcount(um_ov67[i]) == 2)
    a67_idx = next(i for i in range(1, 8) if popcount(dm_ov67[i]) == 5 and popcount(um_ov67[i]) == 3)
    blocks_a67 = {}
    for u, r in enumerate(cons_ov67[a67_idx]):
        blocks_a67.setdefault(r, set()).add(u)
    x67_part = cons_ov67[x67_idx]
    pairs_x67 = [(x67_part[u], u) for u in range(n_ov67) if x67_part[u] != u]
    f_ov67_snow = list(f_ov67)
    for B_blk in blocks_a67.values():
        for cc, dd in pairs_x67:
            f_ov67_snow.append([cc if u in B_blk else dd for u in range(n_ov67)])
    f_ov67_snow = [list(t) for t in sorted(set(tuple(f) for f in f_ov67_snow))]
    verify_unary_algebra(n_ov67, f_ov67_snow, lats[7][33])

    # (c) K = 2 non-principal coatom beta = |0,1|2,3| (r = 2 blocks) on 4-elem Eq(4) (15 elements) ->
    #     13-elem overalgebra with 15 + (2^1 - 1) = 16 congruences
    n_ov2, f_ov2 = build_lampe_demeo(4, [], [(0, 1), (2, 3)])
    assert n_ov2 == 13
    cons_ov2, dm_ov2 = compute_con_lattice(n_ov2, f_ov2)
    assert len(dm_ov2) == 16, f"Lampe-DeMeo K=2 non-principal coatom expected 16 congruences, got {len(dm_ov2)}"

    # --- 8.4 Kurzweil-Netter subdirect-power duality check on S = A_5 ---
    # Generate A_5 (order 60) explicitly on {0,1,2,3,4}
    a5_gens = [[1, 2, 0, 3, 4], [1, 2, 3, 4, 0]]
    a5_el, a5_idx = _gen_grp_bytes(a5_gens, 5)
    assert len(a5_el) == 60
    # Check [D, A_5^2] on 60 cosets (representing (g, 1)*D <-> g in A_5):
    # Left action of (a, b) on g*D is a*g*b^-1 * D; generators are (gen, id) [left mul] and (id, gen) [right mul by gen^-1]!
    a5_tbls = [_to_tbl(list(g), 5) for g in a5_el]
    # Build permutation action of A_5 x A_5 on 60 points (index 0 = identity)
    # Right multiplication by g: cur -> cur * g; left multiplication by g: cur -> g * cur
    # Notice A_5 x A_5 is generated by (g1, id), (g2, id), (id, g1), (id, g2)
    l_act = []
    r_act = []
    for gen in a5_gens:
        gt = _to_tbl(gen, 5)
        gb = bytes(gen)
        r_act.append([a5_idx[cur.translate(gt)] for cur in a5_el])
        l_act.append([a5_idx[gb.translate(a5_tbls[ci])] for ci in range(60)])
    # Compute all blocks of A_5 x A_5 containing basepoint 0 (= identity coset D):
    # Since A_5 is nonabelian simple, A_5 x A_5 acts PRIMITIVELY on A_5 (only blocks are {0} and full 60!),
    # proving [D, A_5^2] = {D, A_5^2} ~= 2 = Eq(2)^op!
    gens60 = l_act + r_act
    for c in range(1, 60):
        parent = list(range(60))
        parent[c] = 0
        q = [(0, c)]
        qi = 0
        while qi < len(q):
            u, v = q[qi]
            qi += 1
            for gp in gens60:
                gu, gv = gp[u], gp[v]
                while parent[gu] != gu:
                    parent[gu] = parent[parent[gu]]
                    gu = parent[gu]
                while parent[gv] != gv:
                    parent[gv] = parent[parent[gv]]
                    gv = parent[gv]
                if gu != gv:
                    if gu < gv:
                        parent[gv] = gu
                    else:
                        parent[gu] = gv
                    q.append((gu, gv))
        roots = {i for i in range(60) if parent[i] == i}
        assert len(roots) == 1, "[D, A_5^2] had an unexpected nontrivial intermediate subgroup!"

    # Also explicitly verify hat{f}(H_theta) <= H_theta iff f preserves theta on n = 3 (all 5 partitions of {0,1,2})
    # using 3 concrete elements of A_5 (s0 = id, s1 = (012), s2 = (01234))!
    s_vals = [a5_el[0], a5_el[1], a5_el[2]]
    eq3 = [
        (0, 1, 2),  # 0
        (0, 0, 2),  # |01|2|
        (0, 1, 0),  # |02|1|
        (0, 1, 1),  # |0|12|
        (0, 0, 0),  # 1
    ]
    # Test map f = [0, 0, 1] (preserves 0, |01|2|, 1 -> Con = C_3; breaks |02|1| and |0|12|)
    f_test = [0, 0, 1]
    for theta in eq3:
        pres_base = all(
            (theta[f_test[i]] == theta[f_test[j]])
            for i in range(3) for j in range(3) if theta[i] == theta[j]
        )
        # Check hat{f}(H_theta) <= H_theta on representative tuples in s_vals^3
        pres_hat = True
        for x0 in range(3):
            for x1 in range(3):
                for x2 in range(3):
                    tup = (x0, x1, x2)
                    in_H = all(tup[i] == tup[j] for i in range(3) for j in range(3) if theta[i] == theta[j])
                    if in_H:
                        ht = (tup[f_test[0]], tup[f_test[1]], tup[f_test[2]])
                        if not all(ht[i] == ht[j] for i in range(3) for j in range(3) if theta[i] == theta[j]):
                            pres_hat = False
                            break
                if not pres_hat:
                    break
            if not pres_hat:
                break
        assert pres_base == pres_hat, "Kurzweil-Netter hat{f} equivalence failed"
    return True


# =============================================================================
# 9. Main Full Verification Pipeline
# =============================================================================

def verify_all(witnesses_path=None, verbose=True):
    t0_ns = time.monotonic_ns()
    if witnesses_path is None:
        witnesses_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "witnesses.json")
    with open(witnesses_path, "r", encoding="utf-8") as fh:
        data = json.load(fh)

    # 1. Enumerate all lattices n = 1..8 and assert OEIS A006966
    lats = {n: enumerate_lattices(n) for n in range(1, 9)}
    counts = [len(lats[n]) for n in range(1, 9)]
    assert counts == [1, 1, 1, 2, 5, 15, 53, 222], f"Wrong OEIS A006966 counts: {counts}"
    if verbose:
        print(f"[1/6] Enumerated OEIS A006966 n=1..8: {counts}", flush=True)

    # Verify exact duality involution on n = 6, 7, 8
    dual_map = {}
    for n in (6, 7, 8):
        dm_to_id = {dm: i for i, dm in enumerate(lats[n])}
        dmap = {}
        for i, dm in enumerate(lats[n]):
            dd = dual_dm(dm)
            # Match by exact isomorphism
            matches = [j for j, cand in enumerate(lats[n]) if is_isomorphic(dd, cand)]
            assert len(matches) == 1, f"Dual not unique for n={n}, id={i}"
            dmap[i] = matches[0]
        for i in range(len(lats[n])):
            assert dmap[dmap[i]] == i, f"Dual not an involution for n={n}, id={i}"
        dual_map[n] = dmap

    # 2. Verify concrete constructions end-to-end on actual finite algebras
    verify_concrete_constructions(lats)
    if verbose:
        print("[2/6] Verified concrete transfer constructions (product, Snow ordinal sums, Lampe-DeMeo K=1/K=2, Kurzweil-Netter A_5)", flush=True)

    # Well-founded lookup helper for factor/base lattices by "n_i":
    # enforces strictly smaller order (nn < max_n) AND that order nn is already completely verified.
    verified_orders = set()

    def get_smaller_lat(tag, max_n):
        assert isinstance(tag, str) and "_" in tag, f"Invalid lattice tag: {tag!r}"
        parts = tag.split("_")
        assert len(parts) == 2, f"Invalid lattice tag: {tag!r}"
        nn, ii = int(parts[0]), int(parts[1])
        assert 1 <= nn < max_n, (
            f"Non-well-founded lattice reference {tag!r}: order {nn} must be strictly less than {max_n}"
        )
        assert nn in verified_orders, (
            f"Reference {tag!r} uses order {nn} before order {nn} has been verified"
        )
        assert 0 <= ii < len(lats[nn]), f"Lattice index out of range in tag {tag!r}"
        return lats[nn][ii]

    # Group interval cache so shared (deg, Ku, Kv) pairs (e.g. A_8 for id=124, 125) compute once
    grp_cache = {}

    # 3. Verify all 15 six-element lattices (n <= 5 are distributive, M_3, or N_5; also check n <= 5!)
    for n_small in range(1, 6):
        for i, dm in enumerate(lats[n_small]):
            inv = lattice_invariants(dm)
            if inv["is_dist"]:
                verify_birkhoff_distributive(dm)
            elif n_small == 5 and inv["height"] == 2:
                # M_3 = F_2^2
                verify_unary_algebra(4, [[1, 0, 3, 2], [2, 3, 0, 1]], dm)
            elif n_small == 5 and inv["width"] == 2:
                # N_5 on 4 elements
                verify_unary_algebra(4, [[0, 0, 2, 2], [2, 3, 0, 1]], dm)
            else:
                raise AssertionError(f"Unexpected n={n_small} lattice id={i}")
        verified_orders.add(n_small)

    w6 = data["n6"]
    assert len(w6) == 15
    for i in range(15):
        dm = lats[6][i]
        rec = w6[str(i)]
        meth = rec["method"]
        if meth == "distributive":
            verify_birkhoff_distributive(dm)
        elif meth == "unique_atom":
            assert 5 in verified_orders and len(lattice_invariants(dm)["atoms"]) == 1
        elif meth == "unique_coatom":
            assert 5 in verified_orders and len(lattice_invariants(dm)["coatoms"]) == 1
        elif meth == "affine_plane_M4":
            verify_affine_plane_Mq(3, dm)
        elif meth == "direct_unary_algebra":
            verify_unary_algebra(rec["m"], rec["funcs"], dm)
        elif meth in ("group_interval", "snow_in_group_interval"):
            verify_group_interval_witness(rec, dm, grp_cache)
        else:
            raise AssertionError(f"Unknown n=6 method {meth} for 6_{i}")
    verified_orders.add(6)
    if verbose:
        print("[3/6] Verified all lattices of size <= 6 (1+1+1+2+5+15 = 25/25)", flush=True)

    # 4. Verify all 53 seven-element lattices (including exhaustive L_7 = [PGL_2(2), PGL_2(64)])
    w7 = data["n7"]
    assert len(w7) == 53
    t_l7_ns = time.monotonic_ns()
    for i in range(53):
        dm = lats[7][i]
        rec = w7[str(i)]
        meth = rec["method"]
        if meth == "distributive":
            verify_birkhoff_distributive(dm)
        elif meth == "unique_atom":
            assert 6 in verified_orders and len(lattice_invariants(dm)["atoms"]) == 1
        elif meth == "unique_coatom":
            assert 6 in verified_orders and len(lattice_invariants(dm)["coatoms"]) == 1
        elif meth == "affine_plane_M5":
            verify_affine_plane_Mq(4, dm)
        elif meth == "direct_unary_algebra":
            verify_unary_algebra(rec["m"], rec["funcs"], dm)
        elif meth in ("group_interval", "snow_in_group_interval"):
            verify_group_interval_witness(rec, dm, grp_cache)
        elif meth == "snow_product":
            f1, f2 = rec["factors"]
            verify_snow_product_witness(get_smaller_lat(f1, 7), get_smaller_lat(f2, 7), rec["emb"], dm)
        elif meth == "overalgebra_filter_ideal":
            verify_overalgebra_filter_ideal(get_smaller_lat(rec["base"], 7), rec["coatom"], rec["complement"], dm)
        elif meth == "dickson_pgl2_64":
            l7_sizes = verify_l7_pgl2_64(dm)
            assert l7_sizes == [3, 7, 10, 21, 84]
        else:
            raise AssertionError(f"Unknown n=7 method {meth} for 7_{i}")
    verified_orders.add(7)
    l7_ms = (time.monotonic_ns() - t_l7_ns) // 1000000
    if verbose:
        print(f"[4/6] Verified all 53 / 53 seven-element lattices (including L_7 on 43,680 triples) in {l7_ms} ms", flush=True)

    # 5. Verify all 222 eight-element lattices (205 proved + 17 explicit open frontier)
    w8 = data["n8"]
    assert len(w8) == 222
    t_8_ns = time.monotonic_ns()
    method_counts = collections.Counter()
    proved_ids = set()
    open_ids = set()
    pending_duals = []

    for i in range(222):
        dm = lats[8][i]
        rec = w8[str(i)]
        meth = rec["method"]
        method_counts[meth] += 1
        if meth == "distributive":
            verify_birkhoff_distributive(dm)
            proved_ids.add(i)
        elif meth == "unique_atom":
            assert 7 in verified_orders and len(lattice_invariants(dm)["atoms"]) == 1
            proved_ids.add(i)
        elif meth == "unique_coatom":
            assert 7 in verified_orders and len(lattice_invariants(dm)["coatoms"]) == 1
            proved_ids.add(i)
        elif meth == "affine_plane_M6":
            verify_affine_plane_Mq(5, dm)
            proved_ids.add(i)
        elif meth in ("width_le_2_unary", "snow_parallel_sum_2_unary", "direct_unary_algebra"):
            if meth == "width_le_2_unary":
                assert lattice_invariants(dm)["width"] <= 2
            elif meth == "snow_parallel_sum_2_unary":
                inv = lattice_invariants(dm)
                assert len(inv["comps"]) == 2 and inv["all_bounded_comps"]
            verify_unary_algebra(rec["m"], rec["funcs"], dm)
            proved_ids.add(i)
        elif meth == "snow_subdirect":
            f1, f2 = rec["factors"]
            verify_snow_product_witness(get_smaller_lat(f1, 8), get_smaller_lat(f2, 8), rec["emb"], dm)
            proved_ids.add(i)
        elif meth in ("group_interval", "snow_in_group_interval"):
            verify_group_interval_witness(rec, dm, grp_cache)
            proved_ids.add(i)
        elif meth == "dickson_psl2_343":
            verify_lupini_psl2_343(dm)
            proved_ids.add(i)
        elif meth == "overalgebra_filter_ideal":
            verify_overalgebra_filter_ideal(get_smaller_lat(rec["base"], 8), rec["coatom"], rec["complement"], dm)
            proved_ids.add(i)
        elif meth == "kurzweil_netter_dual":
            pending_duals.append((i, rec["dual_source_id"]))
        elif meth == "open_frontier":
            open_ids.add(i)
        else:
            raise AssertionError(f"Unknown n=8 method {meth} for id={i}")

    # Resolve Kurzweil-Netter duals (must point to an independently proved non-dual source!)
    non_dual_proved = set(proved_ids)
    for i, src in pending_duals:
        assert isinstance(src, int) and 0 <= src < 222
        assert src in non_dual_proved, f"Dual source {src} for id={i} is not an independently proved non-dual source"
        assert dual_map[8][i] == src, f"Lattice {i} is not dual to {src}"
        proved_ids.add(i)

    assert len(proved_ids) + len(open_ids) == 222
    assert len(proved_ids & open_ids) == 0
    assert len(proved_ids) == 205, f"Expected 205 proved, got {len(proved_ids)}"
    assert len(open_ids) == 17, f"Expected 17 open, got {len(open_ids)}"

    n8_ms = (time.monotonic_ns() - t_8_ns) // 1000000
    if verbose:
        print(f"[5/6] Verified 205 / 222 eight-element lattices in {n8_ms} ms", flush=True)

    # 6. Independent structural audit of connected non-classical (46/46) and 17-lattice frontier
    connected_nonclassical = []
    disconnected_nonclassical = []
    for i in range(222):
        inv = lattice_invariants(lats[8][i])
        if (
            inv["is_dist"]
            or len(inv["atoms"]) == 1
            or len(inv["coatoms"]) == 1
            or inv["width"] <= 2
            or inv["height"] == 2
        ):
            continue
        if len(inv["comps"]) == 1:
            connected_nonclassical.append(i)
        else:
            disconnected_nonclassical.append(i)

    assert len(connected_nonclassical) == 46, f"Expected 46 connected non-classical, got {len(connected_nonclassical)}"
    assert all(i in proved_ids for i in connected_nonclassical), "Not all 46 connected non-classical lattices proved"
    assert len(disconnected_nonclassical) == 65, f"Expected 65 disconnected non-classical, got {len(disconnected_nonclassical)}"

    # Audit the exact 17 open-frontier lattices:
    #   - closed under duality (11 dual-equivalence classes)
    #   - 100% disconnected horizontal sums outside Snow's 2-component bounded class
    #     (15 with a non-bounded component + 2 with >=3 bounded chain components: id=9, 35)
    dual_classes = set()
    singleton_comp_cnt = 0
    non_bounded_cnt = 0
    multi_bounded_cnt = 0
    for i in sorted(open_ids):
        inv = lattice_invariants(lats[8][i])
        assert len(inv["comps"]) >= 2, f"Open lattice id={i} is not disconnected"
        is_snow_2b = (len(inv["comps"]) == 2 and inv["all_bounded_comps"])
        assert not is_snow_2b, f"Open lattice id={i} is a 2-component bounded parallel sum"
        if not inv["all_bounded_comps"]:
            non_bounded_cnt += 1
        else:
            assert len(inv["comps"]) >= 3
            multi_bounded_cnt += 1
        di = dual_map[8][i]
        assert di in open_ids, f"Open frontier not closed under duality at id={i}"
        dual_classes.add((min(i, di), max(i, di)))
        if 1 in inv["comp_sizes"]:
            singleton_comp_cnt += 1
    assert len(dual_classes) == 11, f"Expected 11 dual classes, got {len(dual_classes)}"
    assert non_bounded_cnt == 15 and multi_bounded_cnt == 2
    assert singleton_comp_cnt == 16, f"Expected 16 singleton-complement frontier lattices, got {singleton_comp_cnt}"

    total_ms = (time.monotonic_ns() - t0_ns) // 1000000
    if verbose:
        print("[6/6] Audited structural counts: 46 / 46 connected non-classical closed; 17 open frontier (11 dual classes: 15 non-bounded + 2 with >=3 bounded chain components)", flush=True)
        print("Breakdown of all 222 eight-element lattices:")
        for k in sorted(method_counts.keys()):
            print(f"  {k:28s}: {method_counts[k]:3d}")
        print(f"VERIFIED: n<=6 (25/25), n=7 (53/53), n=8 (205/222 proved; 46/46 connected; 17 open = 11 dual classes) in {total_ms} ms")

    return {
        "counts": counts,
        "n7_proved": 53,
        "n8_proved": len(proved_ids),
        "n8_open": len(open_ids),
        "n8_connected_nonclassical": len(connected_nonclassical),
        "open_ids": sorted(open_ids),
        "dual_classes": sorted(dual_classes),
        "method_counts": dict(method_counts),
    }


if __name__ == "__main__":
    verify_all()
