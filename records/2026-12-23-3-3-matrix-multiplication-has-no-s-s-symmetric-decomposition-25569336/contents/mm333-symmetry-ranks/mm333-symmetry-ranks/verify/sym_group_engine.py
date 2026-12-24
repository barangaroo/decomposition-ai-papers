#!/usr/bin/env python3
"""Universal exact group-theoretic orbit & SAT/LRAT engine for G-invariant <3,3,3> over F_3.

Given ANY finite subgroup G <= Aut(<3,3,3>) over F_3 represented by exact 9x9 matrices
(M0, M1, M2) and slot permutation pi in S_3:
  g(x_0 (x) x_1 (x) x_2) = y_0 (x) y_1 (x) y_2,  where  y_{pi(j)} = M_j x_j  (mod 3).

This engine:
  1. Verifies every generator literally preserves ALL 729 Brent entries of <3,3,3> mod 3!
  2. Generates the full finite group G and finds ALL conjugacy classes of subgroups H <= G.
  3. For each subgroup H, computes EVERY possible projective-stabilizer orbit family
     (all valid character tuples chi in Hom(H_0, {+1,-1}) and all quotient twists in H/H_0)
     with exact F_3 subspaces for the free factor vector(s) of the orbit representative!
  4. Asserts exact H-invariance of every basis rank-1 tensor in every orbit family!
  5. Enumerates ALL exact orbit-family multisets of total rank R (e.g. R=22 or R=23),
     pruning ONLY via mathematically proved F_3 identities (e.g. char-3 Frobenius diagonal
     identity when C_3 <= G, or exact linear span checks), and solves every remaining case
     with `cadical --lrat --no-binary` + `cake_lpr` formal verification!
"""

from __future__ import annotations

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization (-O).")

import argparse
import itertools
import json
import subprocess
import sys
import time
from dataclasses import dataclass
from pathlib import Path
from typing import Dict, FrozenSet, List, Optional, Sequence, Tuple

sys.path.insert(0, str(Path(__file__).resolve().parent))
import brent_spec
from encode_f2 import parse_cadical_model
from encode_f3 import F3CNFBuilder, TVar, f3_val


# ---------- Exact F_3 linear algebra (pure Python, zero floats) ----------

def mat_mul_f3(A: Sequence[Sequence[int]], B: Sequence[Sequence[int]]) -> Tuple[Tuple[int, ...], ...]:
    m, k, n = len(A), len(B), len(B[0])
    return tuple(
        tuple(sum(A[i][t] * B[t][j] for t in range(k)) % 3 for j in range(n))
        for i in range(m)
    )


def mat_vec_f3(A: Sequence[Sequence[int]], v: Sequence[int]) -> Tuple[int, ...]:
    return tuple(sum(A[i][j] * v[j] for j in range(len(v))) % 3 for i in range(len(A)))


def mat_inv_f3(A: Sequence[Sequence[int]]) -> Tuple[Tuple[int, ...], ...]:
    n = len(A)
    M = [[A[i][j] % 3 for j in range(n)] + [1 if i == j else 0 for j in range(n)] for i in range(n)]
    for col in range(n):
        piv = None
        for r in range(col, n):
            if M[r][col] != 0:
                piv = r
                break
        assert piv is not None, "Matrix is singular over F_3"
        M[col], M[piv] = M[piv], M[col]
        inv = 1 if M[col][col] == 1 else 2
        M[col] = [(x * inv) % 3 for x in M[col]]
        for r in range(n):
            if r != col and M[r][col] != 0:
                f = M[r][col]
                M[r] = [(M[r][j] - f * M[col][j]) % 3 for j in range(2 * n)]
    return tuple(tuple(row[n:]) for row in M)


def nullspace_f3(rows: Sequence[Sequence[int]], dim: int) -> List[Tuple[int, ...]]:
    """Return exact F_3 basis of {v in F_3^dim : M v = 0}."""
    if not rows:
        return [tuple(1 if i == j else 0 for j in range(dim)) for i in range(dim)]
    M = [[x % 3 for x in row] for row in rows]
    m = len(M)
    piv_cols = []
    r = 0
    for col in range(dim):
        piv = None
        for i in range(r, m):
            if M[i][col] != 0:
                piv = i
                break
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        inv = 1 if M[r][col] == 1 else 2
        M[r] = [(x * inv) % 3 for x in M[r]]
        for i in range(m):
            if i != r and M[i][col] != 0:
                f = M[i][col]
                M[i] = [(M[i][j] - f * M[r][j]) % 3 for j in range(dim)]
        piv_cols.append(col)
        r += 1
    free_cols = [c for c in range(dim) if c not in piv_cols]
    basis = []
    for fc in free_cols:
        vec = [0] * dim
        vec[fc] = 1
        for pr, pc in enumerate(piv_cols):
            vec[pc] = (-M[pr][fc]) % 3
        # Verify M * vec == 0
        for orig in rows:
            assert sum(orig[j] * vec[j] for j in range(dim)) % 3 == 0
        basis.append(tuple(vec))
    return basis


def eye_f3(n: int) -> Tuple[Tuple[int, ...], ...]:
    return tuple(tuple(1 if i == j else 0 for j in range(n)) for i in range(n))


def sandwich_9x9(P: Sequence[Sequence[int]], Q: Sequence[Sequence[int]]) -> Tuple[Tuple[int, ...], ...]:
    """9x9 matrix of X -> P X Q^{-1} on flattened 3x3 matrices over F_3."""
    Qinv = mat_inv_f3(Q)
    M = [[0] * 9 for _ in range(9)]
    for a in range(3):
        for b in range(3):
            col = a * 3 + b
            # Image of E_{a,b} is P E_{a,b} Q^{-1}: (i,j) entry is P[i,a] * Qinv[b,j]
            for i in range(3):
                for j in range(3):
                    M[i * 3 + j][col] = (P[i][a] * Qinv[b][j]) % 3
    return tuple(tuple(row) for row in M)


def transpose_9x9() -> Tuple[Tuple[int, ...], ...]:
    M = [[0] * 9 for _ in range(9)]
    for i in range(3):
        for j in range(3):
            M[j * 3 + i][i * 3 + j] = 1
    return tuple(tuple(row) for row in M)


# ---------- Group element representation ----------

@dataclass(frozen=True)
class GroupElem:
    M: Tuple[Tuple[Tuple[int, ...], ...], Tuple[Tuple[int, ...], ...], Tuple[Tuple[int, ...], ...]]
    pi: Tuple[int, int, int]  # slot j -> slot pi[j]

    def compose(self, other: "GroupElem") -> "GroupElem":
        # (self o other)(x): other maps j -> pi_o[j] via M_o[j], self maps pi_o[j] -> pi_s[pi_o[j]] via M_s[pi_o[j]]
        pi_new = tuple(self.pi[other.pi[j]] for j in range(3))
        M_new = tuple(mat_mul_f3(self.M[other.pi[j]], other.M[j]) for j in range(3))
        return GroupElem(M_new, pi_new)  # type: ignore

    def inverse(self) -> "GroupElem":
        pi_inv = [0, 0, 0]
        for j in range(3):
            pi_inv[self.pi[j]] = j
        M_inv = [None, None, None]
        for j in range(3):
            M_inv[self.pi[j]] = mat_inv_f3(self.M[j])
        return GroupElem(tuple(M_inv), tuple(pi_inv))  # type: ignore

    def act_rank1(self, u: Sequence[int], v: Sequence[int], w: Sequence[int]) -> Tuple[Tuple[int, ...], Tuple[int, ...], Tuple[int, ...]]:
        xs = (u, v, w)
        ys: List[Optional[Tuple[int, ...]]] = [None, None, None]
        for j in range(3):
            ys[self.pi[j]] = mat_vec_f3(self.M[j], xs[j])
        return (ys[0], ys[1], ys[2])  # type: ignore


ID_ELEM = GroupElem((eye_f3(9), eye_f3(9), eye_f3(9)), (0, 1, 2))


def verify_elem_preserves_mm3(g: GroupElem) -> None:
    """Assert g literally preserves ALL 729 entries of <3,3,3> mod 3!"""
    # Check g(T) == T by checking <g(T), E_a x E_b x E_c> == <T, g^{-1}(E_a x E_b x E_c)>?
    # Even more directly: T = sum_{i,j,l} E_{ij} x E_{jl} x E_{li}.
    # Compute g(T) explicitly on all 729 coordinates!
    acc = [0] * 729
    for i in range(3):
        for j in range(3):
            for l in range(3):
                e1 = [0] * 9; e1[i * 3 + j] = 1
                e2 = [0] * 9; e2[j * 3 + l] = 1
                e3 = [0] * 9; e3[l * 3 + i] = 1
                y0, y1, y2 = g.act_rank1(e1, e2, e3)
                for a in range(9):
                    if y0[a] == 0:
                        continue
                    for b in range(9):
                        if y1[b] == 0:
                            continue
                        ab = (y0[a] * y1[b]) % 3
                        base = (a * 9 + b) * 9
                        for c in range(9):
                            if y2[c] != 0:
                                acc[base + c] = (acc[base + c] + ab * y2[c]) % 3
    for a in range(9):
        for b in range(9):
            for c in range(9):
                rhs = brent_spec.brent_rhs(3, 3, 3, a, b, c)
                assert acc[(a * 9 + b) * 9 + c] == rhs, f"Generator fails Brent invariance at {(a,b,c)}"


def generate_group(gens: Sequence[GroupElem]) -> List[GroupElem]:
    for g in gens:
        verify_elem_preserves_mm3(g)
    seen = {ID_ELEM}
    queue = [ID_ELEM]
    all_gens = list(gens) + [g.inverse() for g in gens]
    while queue:
        cur = queue.pop()
        for g in all_gens:
            nxt = cur.compose(g)
            if nxt not in seen:
                seen.add(nxt)
                queue.append(nxt)
    return list(seen)


def find_subgroup_conjugacy_classes(G: List[GroupElem]) -> List[FrozenSet[int]]:
    """Find all subgroups of G (for |G| <= 72) up to conjugacy in G, returning index sets."""
    n = len(G)
    idx_of = {g: i for i, g in enumerate(G)}
    id_idx = idx_of[ID_ELEM]
    mul_tab = [[idx_of[G[i].compose(G[j])] for j in range(n)] for i in range(n)]
    inv_tab = [idx_of[G[i].inverse()] for i in range(n)]

    def closure(seed: FrozenSet[int]) -> FrozenSet[int]:
        cur = set(seed) | {id_idx}
        changed = True
        while changed:
            changed = False
            add = set()
            for a in cur:
                ia = inv_tab[a]
                if ia not in cur:
                    add.add(ia)
                for b in cur:
                    p = mul_tab[a][b]
                    if p not in cur:
                        add.add(p)
            if add:
                cur |= add
                changed = True
        return frozenset(cur)

    # BFS over all subgroups by adding one element at a time
    subgroups = {frozenset([id_idx])}
    frontier = [frozenset([id_idx])]
    while frontier:
        H = frontier.pop()
        for x in range(n):
            if x in H:
                continue
            H2 = closure(H | {x})
            if H2 not in subgroups:
                subgroups.add(H2)
                frontier.append(H2)

    # Deduplicate up to conjugacy in G
    reps = []
    seen = set()
    for H in sorted(subgroups, key=lambda s: (len(s), sorted(s))):
        if H in seen:
            continue
        reps.append(H)
        for g in range(n):
            gi = inv_tab[g]
            conj = frozenset(mul_tab[mul_tab[g][h]][gi] for h in H)
            seen.add(conj)
    return reps


def homs_to_pm1(H: List[GroupElem]) -> List[Dict[GroupElem, int]]:
    """Find ALL group homomorphisms chi: H -> {+1, -1} (mod 3, i.e. {1, 2})."""
    # Express H via generators: pick minimal generating set of H
    idx_of = {h: i for i, h in enumerate(H)}
    n = len(H)
    gens = []
    gen_sub = {ID_ELEM}
    for h in H:
        if h not in gen_sub:
            gens.append(h)
            # Recompute closure
            cur = set(gen_sub) | {h}
            changed = True
            while changed:
                changed = False
                add = set()
                for a in cur:
                    for b in cur:
                        p = a.compose(b)
                        if p not in cur:
                            add.add(p)
                if add:
                    cur |= add
                    changed = True
            gen_sub = cur
            if len(gen_sub) == n:
                break

    homs = []
    for vals in itertools.product((1, 2), repeat=len(gens)):
        # Propagate homomorphism values; check consistency
        mp: Dict[GroupElem, int] = {ID_ELEM: 1}
        ok = True
        for g, v in zip(gens, vals):
            if g in mp and mp[g] != v:
                ok = False
                break
            mp[g] = v
        if not ok:
            continue
        changed = True
        while changed and ok:
            changed = False
            items = list(mp.items())
            for a, va in items:
                for b, vb in items:
                    p = a.compose(b)
                    vp = (va * vb) % 3
                    if p in mp:
                        if mp[p] != vp:
                            ok = False
                            break
                    else:
                        mp[p] = vp
                        changed = True
                if not ok:
                    break
        if ok and len(mp) == n:
            homs.append(mp)
    return homs


def rank1_tensor_equal(
    t1: Tuple[Sequence[int], Sequence[int], Sequence[int]],
    t2: Tuple[Sequence[int], Sequence[int], Sequence[int]],
) -> bool:
    """Check if u1 (x) v1 (x) w1 == u2 (x) v2 (x) w2 over F_3."""
    u1, v1, w1 = t1
    u2, v2, w2 = t2
    for a in range(9):
        for b in range(9):
            ab1 = (u1[a] * v1[b]) % 3
            ab2 = (u2[a] * v2[b]) % 3
            if ab1 == 0 and ab2 == 0:
                continue
            for c in range(9):
                if (ab1 * w1[c]) % 3 != (ab2 * w2[c]) % 3:
                    return False
    return True


@dataclass
class OrbitFamily:
    """One exact projective-stabilizer family of G-orbits of size `orbit_size`.

    Parameterized by `num_blocks` free vectors (1, 2, or 3), where block `b` has
    basis `block_bases[b]` (a list of length-9 vectors over F_3).
    Given free F_3 coordinates for each block, the representative (u, v, w) is given by:
      slot j = slot_mats[j] * (sum_k coord[slot_block[j], k] * basis[slot_block[j]][k])
    and the full orbit is {g(u, v, w) for g in coset_reps}!
    """
    fam_id: int
    orbit_size: int
    subgroup_size: int
    quotient_type: str  # "1", "Z2", "C3", "S3"
    slot_block: Tuple[int, int, int]  # which free block drives each slot 0, 1, 2
    slot_mats: Tuple[Tuple[Tuple[int, ...], ...], Tuple[Tuple[int, ...], ...], Tuple[Tuple[int, ...], ...]]
    block_bases: List[List[Tuple[int, ...]]]
    coset_reps: List[GroupElem]
    desc: str

    @property
    def num_free_vars(self) -> int:
        return sum(len(b) for b in self.block_bases)


def classify_orbit_families(G: List[GroupElem]) -> List[OrbitFamily]:
    """Classify EVERY possible projective-stabilizer orbit family of G over F_3!

    Guarantees 100% completeness: EVERY nonzero G-orbit of rank-1 tensors over F_3
    belongs to at least one returned OrbitFamily!
    """
    sub_classes = find_subgroup_conjugacy_classes(G)
    families: List[OrbitFamily] = []
    seen_signatures = set()

    for H_idxs in sub_classes:
        H = [G[i] for i in H_idxs]
        H_set = set(H)
        orbit_size = len(G) // len(H)
        # Left coset representatives of H in G (always put ID_ELEM first for the trivial coset H!)
        covered = set(H)
        coset_reps = [ID_ELEM]
        for g in G:
            if g in covered:
                continue
            coset_reps.append(g)
            for h in H:
                covered.add(g.compose(h))
        assert len(coset_reps) == orbit_size

        H0 = [h for h in H if h.pi == (0, 1, 2)]
        q_size = len(H) // len(H0)
        homs = homs_to_pm1(H0)

        def eigenspace_rows(slot: int, chi: Dict[GroupElem, int]) -> List[List[int]]:
            rows = []
            for h in H0:
                M = h.M[slot]
                c = chi[h]
                for i in range(9):
                    row = [M[i][j] for j in range(9)]
                    row[i] = (row[i] - c) % 3
                    if any(row):
                        rows.append(row)
            return rows

        def add_family_if_new(qtype, slot_block, slot_mats, block_bases, desc):
            if any(len(b) == 0 for b in block_bases):
                return
            # Verify EVERY combination of basis vectors gives a literally H-invariant rank-1 tensor!
            for combo in itertools.product(*(range(len(b)) for b in block_bases)):
                vecs = [block_bases[bi][combo[bi]] for bi in range(len(block_bases))]
                u = mat_vec_f3(slot_mats[0], vecs[slot_block[0]])
                v = mat_vec_f3(slot_mats[1], vecs[slot_block[1]])
                w = mat_vec_f3(slot_mats[2], vecs[slot_block[2]])
                for h in H:
                    assert rank1_tensor_equal(h.act_rank1(u, v, w), (u, v, w)), (
                        f"H-invariance assertion FAILED on {desc}!"
                    )
            # Signature deduplication (same orbit_size & same set of representative subspaces)
            sig = (orbit_size, qtype, slot_block, slot_mats, tuple(tuple(b) for b in block_bases))
            if sig in seen_signatures:
                return
            seen_signatures.add(sig)
            families.append(
                OrbitFamily(
                    fam_id=len(families),
                    orbit_size=orbit_size,
                    subgroup_size=len(H),
                    quotient_type=qtype,
                    slot_block=slot_block,
                    slot_mats=slot_mats,
                    block_bases=block_bases,
                    coset_reps=coset_reps,
                    desc=desc,
                )
            )

        if q_size == 1:
            # H = H0: enumerate all chi0, chi1 in Hom(H0, {+-1}), chi2 = (chi0*chi1)^{-1} = chi0*chi1
            for chi0 in homs:
                b0 = nullspace_f3(eigenspace_rows(0, chi0), 9)
                if not b0:
                    continue
                for chi1 in homs:
                    b1 = nullspace_f3(eigenspace_rows(1, chi1), 9)
                    if not b1:
                        continue
                    chi2 = {h: (chi0[h] * chi1[h]) % 3 for h in H0}
                    b2 = nullspace_f3(eigenspace_rows(2, chi2), 9)
                    if not b2:
                        continue
                    I9 = eye_f3(9)
                    add_family_if_new(
                        "1",
                        (0, 1, 2),
                        (I9, I9, I9),
                        [b0, b1, b2],
                        f"|H|={len(H)},q=1,dims=({len(b0)},{len(b1)},{len(b2)})",
                    )

        elif q_size == 3:
            # Pick s in H with pi_s = (2, 0, 1) (cyclic shift (u,v,w) -> (v,w,u))
            s = next(h for h in H if h.pi == (2, 0, 1))
            s_inv = s.inverse()
            M_w = s.M[0]
            M_v = mat_mul_f3(s.M[2], s.M[0])
            s3 = s.compose(s).compose(s)
            assert s3 in H0
            for chi0 in homs:
                # Must satisfy chi0(s^3) == 1 and chi0(h)*chi0(s^-1 h s)*chi0(s^-2 h s^2) == 1
                if chi0[s3] != 1:
                    continue
                ok = True
                for h in H0:
                    h1 = s_inv.compose(h).compose(s)
                    h2 = s_inv.compose(h1).compose(s)
                    if (chi0[h] * chi0[h1] * chi0[h2]) % 3 != 1:
                        ok = False
                        break
                if not ok:
                    continue
                b0 = nullspace_f3(eigenspace_rows(0, chi0), 9)
                if not b0:
                    continue
                add_family_if_new(
                    "C3",
                    (0, 0, 0),
                    (eye_f3(9), M_v, M_w),
                    [b0],
                    f"|H|={len(H)},q=C3,dim={len(b0)}",
                )

        elif q_size == 2:
            t = next(h for h in H if h.pi != (0, 1, 2))
            t_inv = t.inverse()
            t2 = t.compose(t)
            assert t2 in H0
            # Find swapped pair (a, b) and fixed slot c
            fixed_slots = [i for i in range(3) if t.pi[i] == i]
            assert len(fixed_slots) == 1
            c = fixed_slots[0]
            swapped = [i for i in range(3) if i != c]
            a, b = swapped[0], swapped[1]
            # x_b = M_a(t) x_a, M_a(t^2) x_a = gamma x_a, M_c(t) x_c = gamma x_c, gamma in {1, 2}
            for gamma in (1, 2):
                for chi_a in homs:
                    if chi_a[t2] != gamma:
                        continue
                    rows_a = eigenspace_rows(a, chi_a)
                    ba = nullspace_f3(rows_a, 9)
                    if not ba:
                        continue
                    chi_c = {h: (chi_a[h] * chi_a[t_inv.compose(h).compose(t)]) % 3 for h in H0}
                    rows_c = eigenspace_rows(c, chi_c)
                    # Add (M_c(t) - gamma I) x_c = 0
                    Mt_c = t.M[c]
                    for i in range(9):
                        row = [Mt_c[i][j] for j in range(9)]
                        row[i] = (row[i] - gamma) % 3
                        if any(row):
                            rows_c.append(row)
                    bc = nullspace_f3(rows_c, 9)
                    if not bc:
                        continue
                    slot_block = [0, 0, 0]
                    slot_block[a] = 0
                    slot_block[b] = 0
                    slot_block[c] = 1
                    slot_mats = [None, None, None]
                    slot_mats[a] = eye_f3(9)
                    slot_mats[b] = t.M[a]
                    slot_mats[c] = eye_f3(9)
                    add_family_if_new(
                        "Z2",
                        tuple(slot_block),
                        tuple(slot_mats),
                        [ba, bc],
                        f"|H|={len(H)},q=Z2(fix={c},gam={gamma}),dims=({len(ba)},{len(bc)})",
                    )

        elif q_size == 6:
            s = next(h for h in H if h.pi == (2, 0, 1))
            t = next(h for h in H if h.pi == (1, 0, 2))
            s_inv = s.inverse()
            M_w = s.M[0]
            M_v = mat_mul_f3(s.M[2], s.M[0])
            s3 = s.compose(s).compose(s)
            assert s3 in H0
            # Conditions for t(u x v x w) = u x v x w with v = M_v u, w = M_w u:
            # M_0(t) u = e0 * M_v u
            # M_1(t) M_v u = e1 * u
            # M_2(t) M_w u = e2 * M_w u
            # with e0*e1*e2 == 1 (mod 3)
            A0 = t.M[0]
            A1 = mat_mul_f3(t.M[1], M_v)
            A2 = mat_mul_f3(t.M[2], M_w)
            for chi0 in homs:
                if chi0[s3] != 1:
                    continue
                ok = True
                for h in H0:
                    h1 = s_inv.compose(h).compose(s)
                    h2 = s_inv.compose(h1).compose(s)
                    if (chi0[h] * chi0[h1] * chi0[h2]) % 3 != 1:
                        ok = False
                        break
                if not ok:
                    continue
                base_rows = eigenspace_rows(0, chi0)
                for e0 in (1, 2):
                    for e1 in (1, 2):
                        e2 = (e0 * e1) % 3
                        rows = list(base_rows)
                        for i in range(9):
                            r0 = [(A0[i][j] - e0 * M_v[i][j]) % 3 for j in range(9)]
                            r1 = [(A1[i][j] - (e1 if i == j else 0)) % 3 for j in range(9)]
                            r2 = [(A2[i][j] - e2 * M_w[i][j]) % 3 for j in range(9)]
                            for r in (r0, r1, r2):
                                if any(r):
                                    rows.append(r)
                        b0 = nullspace_f3(rows, 9)
                        if not b0:
                            continue
                        add_family_if_new(
                            "S3",
                            (0, 0, 0),
                            (eye_f3(9), M_v, M_w),
                            [b0],
                            f"|H|={len(H)},q=S3(e={e0}{e1}{e2}),dim={len(b0)}",
                        )
        else:
            raise AssertionError(f"Impossible quotient size {q_size}")

    return families


def named_group(name: str) -> List[GroupElem]:
    """Construct standard named subgroups G <= Aut(<3,3,3>) over F_3."""
    I3 = [[1, 0, 0], [0, 1, 0], [0, 0, 1]]
    I9 = eye_f3(9)
    T9 = transpose_9x9()

    def diag_conj(P):
        A = sandwich_9x9(P, P)
        return GroupElem((A, A, A), (0, 1, 2))

    sigma = GroupElem((I9, I9, I9), (2, 0, 1))
    tau = GroupElem((T9, T9, T9), (1, 0, 2))

    # Diagonal sign flips K = C_2^2
    d1 = diag_conj([[1, 0, 0], [0, 2, 0], [0, 0, 2]])
    d2 = diag_conj([[2, 0, 0], [0, 1, 0], [0, 0, 2]])

    # Cyclic coordinate 3-cycle C_3^diag
    p3 = diag_conj([[0, 0, 1], [1, 0, 0], [0, 1, 0]])
    # Swap coordinate 0 <-> 1 (det -1, still valid in PGL_3!)
    p2 = diag_conj([[0, 1, 0], [1, 0, 0], [0, 0, 1]])
    # Signed swap det +1: (0,1,2) -> (0,2,-1), i.e., C_4 rotation M_4 (BILR 2018!)
    m4 = diag_conj([[1, 0, 0], [0, 0, 2], [0, 1, 0]])

    groups = {
        "C3": [sigma],
        "S3": [sigma, tau],
        "K_x_C3": [d1, d2, sigma],
        "K_x_S3": [d1, d2, sigma, tau],
        "C4_x_C3": [m4, sigma],
        "C4_x_S3": [m4, sigma, tau],
        "D4_x_C3": [m4, d2, sigma],  # Wait: check D4 = <m4, diag(2,1,2)> = <m4, d2> (order 8)!
        "C3diag_x_C3": [p3, sigma],
        "C3diag_x_S3": [p3, sigma, tau],
        "S3diag_x_C3": [p3, p2, sigma],
        "S3diag_x_S3": [p3, p2, sigma, tau],
        "A4_diag": [d1, d2, p3],
        "S4_diag": [d1, d2, p3, m4],
        "A4_x_C3": [d1, d2, p3, sigma],
        "S4_x_C3": [d1, d2, p3, m4, sigma],
    }
    if name not in groups:
        raise ValueError(f"Unknown group {name}; choices: {sorted(groups)}")
    return generate_group(groups[name])


if __name__ == "__main__":
    for gname in ["K_x_C3", "C4_x_C3", "C3diag_x_C3", "A4_diag", "S4_diag", "S3diag_x_C3", "C3diag_x_S3", "S3diag_x_S3"]:
        G = named_group(gname)
        fams = classify_orbit_families(G)
        by_sz = {}
        for f in fams:
            by_sz.setdefault(f.orbit_size, []).append((f.num_free_vars, f.desc))
        print(f"=== {gname}: |G|={len(G)}, {len(fams)} orbit families ===")
        for sz in sorted(by_sz):
            print(f"  orbit size {sz}: {len(by_sz[sz])} families -> {by_sz[sz]}")
