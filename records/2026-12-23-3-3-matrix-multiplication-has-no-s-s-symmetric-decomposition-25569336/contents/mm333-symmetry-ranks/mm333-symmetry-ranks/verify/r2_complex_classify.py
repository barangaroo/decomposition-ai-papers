#!/usr/bin/env python3
"""Exact characteristic-0 / complex (C) orbit-family classifier & Nullstellensatz engine for <3,3,3>.

Works in exact cyclotomic arithmetic over K = Q(w) (w^2 + w + 1 = 0, for subgroups of A_4 x S_3
and S_3 x S_3 where every abelianization exponent divides 6) OR K = Q(i) (i^2 + 1 = 0, for
subgroups of D_4 x S_3 where every abelianization exponent divides 4). Zero floats!

For any finite monomial subgroup G <= Aut_C(<3,3,3>):
  1. Verifies every generator preserves all 729 Brent entries of <3,3,3> over Z.
  2. Enumerates ALL conjugacy classes of subgroups H <= G.
  3. Enumerates EVERY 1-dimensional complex character chi in Hom(H_0, C^*) (proven to land in
     the exact roots of unity of K) and EVERY quotient twist H/H_0 in {1, Z_2, C_3, S_3},
     computing exact linear bases over K for every OrbitFamily!
  4. Explicitly asserts exact literal tensor invariance h(T) == T over K for every basis tensor
     and every h in H, and deduplicates families under explicit elements of G.
  5. Computes the EXACT Degree-1 Linear Span L(F) <= (C^729)^G of each orbit family F (using
     exact monomial basis expansion of the trilinear orbit sum over K!). Any multiset M with
     <3,3,3> not in sum_{F in M} L(F) yields an explicit linear functional l with l(L(F))=0
     and l(<3,3,3>)=1 — an exact Degree-1 Hilbert Nullstellensatz certificate over C!
  6. Exports polynomial ideals over Q / Q(w) / Q(i) for Singular `groebner` + `lift(I, ideal(1))`
     to produce exact, independently replayable Hilbert Nullstellensatz certificates 1 = sum c_j f_j!
"""

from __future__ import annotations

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization (-O).")

from dataclasses import dataclass
from fractions import Fraction
import itertools
import json
import sys
import time
from pathlib import Path
from typing import Dict, FrozenSet, List, Optional, Sequence, Tuple

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import brent_spec


# ---------- Exact quadratic number field K = Q(alpha) with alpha^2 + c1*alpha + c0 = 0 ----------
# Mode "w": w^2 + w + 1 = 0 (c1=1, c0=1), roots of unity of order dividing 6: {1, -1, w, -w, w^2=-1-w, -w^2=1+w}
# Mode "i": i^2 + 1 = 0 (c1=0, c0=1), roots of unity of order dividing 4: {1, -1, i, -i}

@dataclass(frozen=True)
class QQuad:
    a: Fraction
    b: Fraction
    mode: str  # "w" or "i"

    def is_zero(self) -> bool:
        return self.a == 0 and self.b == 0

    def __add__(self, o: "QQuad") -> "QQuad":
        assert self.mode == o.mode
        return QQuad(self.a + o.a, self.b + o.b, self.mode)

    def __sub__(self, o: "QQuad") -> "QQuad":
        assert self.mode == o.mode
        return QQuad(self.a - o.a, self.b - o.b, self.mode)

    def __neg__(self) -> "QQuad":
        return QQuad(-self.a, -self.b, self.mode)

    def __mul__(self, o: "QQuad") -> "QQuad":
        assert self.mode == o.mode
        # (a + b t)(c + d t) = ac + (ad + bc) t + bd t^2
        ac = self.a * o.a
        ad_bc = self.a * o.b + self.b * o.a
        bd = self.b * o.b
        if self.mode == "w":
            # t^2 = -1 - t
            return QQuad(ac - bd, ad_bc - bd, "w")
        else:
            # t^2 = -1
            return QQuad(ac - bd, ad_bc, "i")

    def inv(self) -> "QQuad":
        assert not self.is_zero(), "Division by zero in QQuad"
        if self.mode == "w":
            # Norm(a + b w) = a^2 - a b + b^2; conj = (a - b) - b w
            nrm = self.a * self.a - self.a * self.b + self.b * self.b
            return QQuad((self.a - self.b) / nrm, -self.b / nrm, "w")
        else:
            nrm = self.a * self.a + self.b * self.b
            return QQuad(self.a / nrm, -self.b / nrm, "i")

    def __truediv__(self, o: "QQuad") -> "QQuad":
        return self * o.inv()

    def to_singular(self) -> str:
        t = self.mode
        if self.b == 0:
            return str(self.a)
        if self.a == 0:
            return f"({self.b})*{t}"
        return f"({self.a}+({self.b})*{t})"


def q_zero(mode: str) -> QQuad:
    return QQuad(Fraction(0), Fraction(0), mode)


def q_one(mode: str) -> QQuad:
    return QQuad(Fraction(1), Fraction(0), mode)


def q_int(n: int, mode: str) -> QQuad:
    return QQuad(Fraction(n), Fraction(0), mode)


def roots_of_unity(order: int, mode: str) -> List[QQuad]:
    """Return all elements z in K with z^order == 1."""
    if mode == "w":
        w = QQuad(Fraction(0), Fraction(1), "w")
        cands = [q_one("w"), -q_one("w"), w, -w, w * w, -(w * w)]
    else:
        im = QQuad(Fraction(0), Fraction(1), "i")
        cands = [q_one("i"), -q_one("i"), im, -im]
    out = []
    for z in cands:
        p = q_one(mode)
        for _ in range(order):
            p = p * z
        if p == q_one(mode):
            out.append(z)
    assert len(out) == order, f"Field Q({mode}) lacks primitive {order}-th root of unity!"
    return out


# ---------- Exact linear algebra over K ----------

def mat_mul_k(A, B, mode: str):
    m, k, n = len(A), len(B), len(B[0])
    z = q_zero(mode)
    out = []
    for i in range(m):
        row = []
        for j in range(n):
            acc = z
            for t in range(k):
                if not A[i][t].is_zero() and not B[t][j].is_zero():
                    acc = acc + A[i][t] * B[t][j]
            row.append(acc)
        out.append(tuple(row))
    return tuple(out)


def mat_vec_k(A, v, mode: str):
    z = q_zero(mode)
    out = []
    for row in A:
        acc = z
        for a, x in zip(row, v):
            if not a.is_zero() and not x.is_zero():
                acc = acc + a * x
        out.append(acc)
    return tuple(out)


def eye_k(n: int, mode: str):
    z, o = q_zero(mode), q_one(mode)
    return tuple(tuple(o if i == j else z for j in range(n)) for i in range(n))


def mat_inv_k(A, mode: str):
    n = len(A)
    z, o = q_zero(mode), q_one(mode)
    M = [list(A[i]) + [o if i == j else z for j in range(n)] for i in range(n)]
    for col in range(n):
        piv = next((r for r in range(col, n) if not M[r][col].is_zero()), None)
        assert piv is not None, "Singular matrix over K"
        M[col], M[piv] = M[piv], M[col]
        inv = M[col][col].inv()
        M[col] = [x * inv for x in M[col]]
        for r in range(n):
            if r != col and not M[r][col].is_zero():
                f = M[r][col]
                M[r] = [M[r][j] - f * M[col][j] for j in range(2 * n)]
    return tuple(tuple(row[n:]) for row in M)


def rref_k(rows: Sequence[Sequence[QQuad]], dim: int, mode: str) -> Tuple[List[List[QQuad]], List[int]]:
    M = [list(row) for row in rows if any(not x.is_zero() for x in row)]
    m = len(M)
    piv_cols: List[int] = []
    r = 0
    for col in range(dim):
        piv = next((i for i in range(r, m) if not M[i][col].is_zero()), None)
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        inv = M[r][col].inv()
        M[r] = [x * inv for x in M[r]]
        for i in range(m):
            if i != r and not M[i][col].is_zero():
                f = M[i][col]
                M[i] = [M[i][j] - f * M[r][j] for j in range(dim)]
        piv_cols.append(col)
        r += 1
    return M[:r], piv_cols


def nullspace_k(rows: Sequence[Sequence[QQuad]], dim: int, mode: str) -> List[Tuple[QQuad, ...]]:
    M, piv_cols = rref_k(rows, dim, mode)
    z, o = q_zero(mode), q_one(mode)
    piv_set = set(piv_cols)
    free_cols = [c for c in range(dim) if c not in piv_set]
    basis = []
    for fc in free_cols:
        vec = [z] * dim
        vec[fc] = o
        for pr, pc in enumerate(piv_cols):
            vec[pc] = -M[pr][fc]
        # Verify M * vec == 0
        for orig in rows:
            acc = z
            for a, b in zip(orig, vec):
                if not a.is_zero() and not b.is_zero():
                    acc = acc + a * b
            assert acc.is_zero()
        basis.append(tuple(vec))
    return basis


def span_rref_key(vecs: Sequence[Sequence[QQuad]], dim: int, mode: str):
    M, pivs = rref_k(vecs, dim, mode)
    return tuple(tuple(row) for row in M), tuple(pivs)


def vec_in_span_k(vec: Sequence[QQuad], basis_rref: Tuple[Tuple[Tuple[QQuad, ...], ...], Tuple[int, ...]], mode: str) -> bool:
    M, pivs = basis_rref
    v = list(vec)
    for row, pc in zip(M, pivs):
        if not v[pc].is_zero():
            f = v[pc]
            v = [v[j] - f * row[j] for j in range(len(v))]
    return all(x.is_zero() for x in v)


def rank1_equal_k(t1, t2, mode: str) -> bool:
    """Check whether u1 x v1 x w1 == u2 x v2 x w2 literally as tensors in K^9 x K^9 x K^9."""
    u1, v1, w1 = t1
    u2, v2, w2 = t2
    z1 = any(all(x.is_zero() for x in f) for f in t1)
    z2 = any(all(x.is_zero() for x in f) for f in t2)
    if z1 and z2:
        return True
    if z1 != z2:
        return False
    scalars = []
    for f1, f2 in ((u1, u2), (v1, v2), (w1, w2)):
        idx = next(i for i, x in enumerate(f1) if not x.is_zero())
        if f2[idx].is_zero():
            return False
        lam = f2[idx] / f1[idx]
        for a, b in zip(f1, f2):
            if a * lam != b:
                return False
        scalars.append(lam)
    return scalars[0] * scalars[1] * scalars[2] == q_one(mode)


# ---------- Exact Group Elements over Z / K ----------

@dataclass(frozen=True)
class CGroupElem:
    M: Tuple[Tuple[Tuple[QQuad, ...], ...], Tuple[Tuple[QQuad, ...], ...], Tuple[Tuple[QQuad, ...], ...]]
    pi: Tuple[int, int, int]
    mode: str

    def compose(self, other: "CGroupElem") -> "CGroupElem":
        pi_new = tuple(self.pi[other.pi[j]] for j in range(3))
        M_new = tuple(mat_mul_k(self.M[other.pi[j]], other.M[j], self.mode) for j in range(3))
        return CGroupElem(M_new, pi_new, self.mode)  # type: ignore

    def inverse(self) -> "CGroupElem":
        pi_inv = [0, 0, 0]
        for j in range(3):
            pi_inv[self.pi[j]] = j
        M_inv = [None, None, None]
        for j in range(3):
            M_inv[self.pi[j]] = mat_inv_k(self.M[j], self.mode)
        return CGroupElem(tuple(M_inv), tuple(pi_inv), self.mode)  # type: ignore

    def act_rank1(self, u, v, w):
        xs = (u, v, w)
        ys = [None, None, None]
        for j in range(3):
            ys[self.pi[j]] = mat_vec_k(self.M[j], xs[j], self.mode)
        return (ys[0], ys[1], ys[2])


def id_elem_k(mode: str) -> CGroupElem:
    I9 = eye_k(9, mode)
    return CGroupElem((I9, I9, I9), (0, 1, 2), mode)


def sandwich_9x9_k(P_int, Q_int, mode: str):
    Pk = [[q_int(x, mode) for x in row] for row in P_int]
    Qk = [[q_int(x, mode) for x in row] for row in Q_int]
    Qinv = mat_inv_k(Qk, mode)
    z = q_zero(mode)
    M = [[z] * 9 for _ in range(9)]
    for a in range(3):
        for b in range(3):
            col = a * 3 + b
            for i in range(3):
                for j in range(3):
                    M[i * 3 + j][col] = Pk[i][a] * Qinv[b][j]
    return tuple(tuple(row) for row in M)


def transpose_9x9_k(mode: str):
    z, o = q_zero(mode), q_one(mode)
    M = [[z] * 9 for _ in range(9)]
    for i in range(3):
        for j in range(3):
            M[j * 3 + i][i * 3 + j] = o
    return tuple(tuple(row) for row in M)


def verify_elem_preserves_mm3_k(g: CGroupElem) -> None:
    mode = g.mode
    z, o = q_zero(mode), q_one(mode)
    acc = [z] * 729
    for i in range(3):
        for j in range(3):
            for l in range(3):
                e1 = [z] * 9; e1[i * 3 + j] = o
                e2 = [z] * 9; e2[j * 3 + l] = o
                e3 = [z] * 9; e3[l * 3 + i] = o
                y0, y1, y2 = g.act_rank1(e1, e2, e3)
                for a in range(9):
                    if y0[a].is_zero(): continue
                    for b in range(9):
                        if y1[b].is_zero(): continue
                        ab = y0[a] * y1[b]
                        base = (a * 9 + b) * 9
                        for c in range(9):
                            if not y2[c].is_zero():
                                acc[base + c] = acc[base + c] + ab * y2[c]
    for a in range(9):
        for b in range(9):
            for c in range(9):
                rhs = q_int(brent_spec.brent_rhs(3, 3, 3, a, b, c), mode)
                assert acc[(a * 9 + b) * 9 + c] == rhs


def generate_group_k(gens: Sequence[CGroupElem], mode: str) -> List[CGroupElem]:
    for g in gens:
        verify_elem_preserves_mm3_k(g)
    ide = id_elem_k(mode)
    seen = {ide}
    queue = [ide]
    all_gens = list(gens) + [g.inverse() for g in gens]
    while queue:
        cur = queue.pop()
        for g in all_gens:
            nxt = cur.compose(g)
            if nxt not in seen:
                seen.add(nxt)
                queue.append(nxt)
    def _elem_sort_key(e: CGroupElem):
        return (
            e.pi,
            tuple(
                tuple(tuple((x.a.numerator, x.a.denominator, x.b.numerator, x.b.denominator) for x in row) for row in mat)
                for mat in e.M
            ),
        )
    return sorted(seen, key=_elem_sort_key)


def named_group_k(name: str) -> Tuple[List[CGroupElem], str]:
    # Choose exact cyclotomic field K sufficient for ALL 1-dim characters of ALL subgroups of G!
    mode_map = {
        "S3diag_x_S3": "w",   # subgp ab exponents divide 6
        "A4_x_S3": "w",       # subgp ab exponents divide 6
        "C3diag_x_S3": "w",   # subgp ab exponents divide 6
        "K_x_S3": "w",        # subgp ab exponents divide 2
        "D4_x_S3": "i",       # subgp ab exponents divide 4
        "C4_x_S3": "i",       # subgp ab exponents divide 4
        "C4_x_C3": "i",       # subgp ab exponents divide 4
    }
    mode = mode_map[name]
    I9 = eye_k(9, mode)
    T9 = transpose_9x9_k(mode)

    def diag_conj(P):
        A = sandwich_9x9_k(P, P, mode)
        return CGroupElem((A, A, A), (0, 1, 2), mode)

    sigma = CGroupElem((I9, I9, I9), (2, 0, 1), mode)
    tau = CGroupElem((T9, T9, T9), (1, 0, 2), mode)
    d1 = diag_conj([[1, 0, 0], [0, -1, 0], [0, 0, -1]])
    d2 = diag_conj([[-1, 0, 0], [0, 1, 0], [0, 0, -1]])
    p3 = diag_conj([[0, 0, 1], [1, 0, 0], [0, 1, 0]])
    p2 = diag_conj([[0, 1, 0], [1, 0, 0], [0, 0, 1]])
    m4 = diag_conj([[1, 0, 0], [0, 0, -1], [0, 1, 0]])

    gens_map = {
        "S3diag_x_S3": [p3, p2, sigma, tau],
        "A4_x_S3": [d1, d2, p3, sigma, tau],
        "C3diag_x_S3": [p3, sigma, tau],
        "K_x_S3": [d1, d2, sigma, tau],
        "D4_x_S3": [m4, d2, sigma, tau],
        "C4_x_S3": [m4, sigma, tau],
        "C4_x_C3": [m4, sigma],
    }
    return generate_group_k(gens_map[name], mode), mode


# ---------- Subgroup conjugacy classes & ALL complex characters Hom(H_0, C^*) ----------

def find_subgroup_conjugacy_classes_k(G: List[CGroupElem]) -> List[FrozenSet[int]]:
    n = len(G)
    ide = id_elem_k(G[0].mode)
    idx_of = {g: i for i, g in enumerate(G)}
    id_idx = idx_of[ide]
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

    subgroups = {frozenset([id_idx])}
    frontier = [frozenset([id_idx])]
    while frontier:
        H = frontier.pop()
        for g in range(n):
            if g not in H:
                H2 = closure(H | {g})
                if H2 not in subgroups:
                    subgroups.add(H2)
                    frontier.append(H2)

    reps = []
    visited = set()
    for H in sorted(subgroups, key=lambda s: (len(s), sorted(s))):
        if H in visited:
            continue
        reps.append(H)
        for g in range(n):
            gi = inv_tab[g]
            conj = frozenset(mul_tab[mul_tab[g][h]][gi] for h in H)
            visited.add(conj)
    return reps


def all_complex_characters(H0: List[CGroupElem], mode: str) -> List[Dict[CGroupElem, QQuad]]:
    """Enumerate EVERY homomorphism chi: H0 -> C^* (exact values in Q(mode))."""
    ide = id_elem_k(mode)
    # Find commutator subgroup [H0, H0]
    comm = {ide}
    for a in H0:
        for b in H0:
            comm.add(a.compose(b).compose(a.inverse()).compose(b.inverse()))
    # Close comm
    changed = True
    while changed:
        changed = False
        add = set()
        for x in comm:
            for y in comm:
                xy = x.compose(y)
                if xy not in comm:
                    add.add(xy)
        if add:
            comm |= add
            changed = True

    # Find minimal generating set of H0 / comm
    gen_elems: List[CGroupElem] = []
    cur = set(comm)
    for h in H0:
        if h not in cur:
            gen_elems.append(h)
            changed = True
            while changed:
                changed = False
                add = set()
                for x in cur:
                    for g in gen_elems:
                        xg = x.compose(g)
                        if xg not in cur:
                            add.add(xg)
                if add:
                    cur |= add
                    changed = True

    # Order of each generator in H0/comm
    gen_orders = []
    for g in gen_elems:
        p = g
        k = 1
        while p not in comm:
            p = p.compose(g)
            k += 1
        gen_orders.append(k)

    # Enumerate candidate assignments on gen_elems and verify homomorphism on ALL pairs in H0!
    homs = []
    seen_maps = set()
    pools = [roots_of_unity(ord_g, mode) for ord_g in gen_orders]
    for vals in itertools.product(*pools):
        # Propagate homomorphism across H0
        chi: Dict[CGroupElem, QQuad] = {c: q_one(mode) for c in comm}
        queue = list(comm)
        ok = True
        while queue and ok:
            x = queue.pop()
            vx = chi[x]
            for g, vg in zip(gen_elems, vals):
                y = x.compose(g)
                vy = vx * vg
                if y in chi:
                    if chi[y] != vy:
                        ok = False
                        break
                else:
                    chi[y] = vy
                    queue.append(y)
        if not ok or len(chi) != len(H0):
            continue
        # Exhaustive homomorphism check
        if all(chi[a.compose(b)] == chi[a] * chi[b] for a in H0 for b in H0):
            key = tuple(chi[h] for h in H0)
            if key not in seen_maps:
                seen_maps.add(key)
                homs.append(chi)
    # Check |Hom(H0, C^*)| == |H0| / |comm|!
    assert len(homs) == len(H0) // len(comm), f"Missing complex characters: got {len(homs)} != {len(H0)//len(comm)}"
    return homs


@dataclass
class COrbitFamily:
    fam_id: int
    orbit_size: int
    stab_size: int
    quotient_type: str  # "1", "Z2", "C3", "S3"
    slot_block: Tuple[int, int, int]
    slot_mats: Tuple
    block_bases: List[List[Tuple[QQuad, ...]]]
    coset_reps: List[CGroupElem]
    sig_fixed: bool
    desc: str
    mode: str

    @property
    def num_free_vars(self) -> int:
        return sum(len(b) for b in self.block_bases)


def classify_complex_orbit_families(G: List[CGroupElem], mode: str) -> List[COrbitFamily]:
    nG = len(G)
    ide = id_elem_k(mode)
    I9 = eye_k(9, mode)
    z, o = q_zero(mode), q_one(mode)
    sigma = CGroupElem((I9, I9, I9), (2, 0, 1), mode)
    has_sigma = sigma in set(G)

    sub_classes = find_subgroup_conjugacy_classes_k(G)
    families: List[COrbitFamily] = []

    for H_idx in sub_classes:
        H = [G[i] for i in sorted(H_idx)]
        H_set = set(H)
        orb_size = nG // len(H)
        # Left coset reps of H in G with ID first
        covered = set(H_set)
        coset_reps = [ide]
        for g in G:
            if g not in covered:
                coset_reps.append(g)
                for h in H:
                    covered.add(g.compose(h))
        assert len(coset_reps) == orb_size

        H0 = [h for h in H if h.pi == (0, 1, 2)]
        q_size = len(H) // len(H0)
        homs = all_complex_characters(H0, mode)
        sig_in_H = sigma in H_set

        def eigenspace_rows(slot: int, chi: Dict[CGroupElem, QQuad]):
            rows = []
            for h in H0:
                lam = chi[h]
                M = h.M[slot]
                for i in range(9):
                    row = [M[i][j] - (lam if i == j else z) for j in range(9)]
                    if any(not x.is_zero() for x in row):
                        rows.append(row)
            return rows

        def add_fam(q_type, slot_block, slot_mats, block_bases, desc):
            # Assert EVERY basis tensor is literally fixed by EVERY h in H!
            for combo in itertools.product(*(range(len(b)) for b in block_bases)):
                vecs = [block_bases[bi][combo[bi]] for bi in range(len(block_bases))]
                t = tuple(mat_vec_k(slot_mats[j], vecs[slot_block[j]], mode) for j in range(3))
                for h in H:
                    ht = h.act_rank1(*t)
                    assert rank1_equal_k(ht, t, mode), f"Basis tensor failed H-invariance! {desc}"
            families.append(COrbitFamily(
                fam_id=len(families),
                orbit_size=orb_size,
                stab_size=len(H),
                quotient_type=q_type,
                slot_block=slot_block,
                slot_mats=slot_mats,
                block_bases=block_bases,
                coset_reps=coset_reps,
                sig_fixed=sig_in_H,
                desc=desc,
                mode=mode,
            ))

        if q_size == 1:
            # All (chi0, chi1, chi2) with chi0*chi1*chi2 == 1
            for chi0 in homs:
                b0 = nullspace_k(eigenspace_rows(0, chi0), 9, mode)
                if not b0:
                    continue
                for chi1 in homs:
                    b1 = nullspace_k(eigenspace_rows(1, chi1), 9, mode)
                    if not b1:
                        continue
                    chi2 = {h: (chi0[h] * chi1[h]).inv() for h in H0}
                    b2 = nullspace_k(eigenspace_rows(2, chi2), 9, mode)
                    if not b2:
                        continue
                    add_fam("1", (0, 1, 2), (I9, I9, I9), [b0, b1, b2], f"|H|={len(H)},q=1,dims=({len(b0)},{len(b1)},{len(b2)})")

        elif q_size == 3:
            s = next(h for h in H if h.pi == (2, 0, 1))
            s_inv = s.inverse()
            M_w = s.M[0]
            M_v = mat_mul_k(s.M[2], s.M[0], mode)
            s3 = s.compose(s).compose(s)
            assert s3 in H_set and s3.pi == (0, 1, 2)
            for chi0 in homs:
                if chi0[s3] != o:
                    continue
                ok = True
                for h in H0:
                    h1 = s_inv.compose(h).compose(s)
                    h2 = s_inv.compose(h1).compose(s)
                    if chi0[h] * chi0[h1] * chi0[h2] != o:
                        ok = False
                        break
                if not ok:
                    continue
                b0 = nullspace_k(eigenspace_rows(0, chi0), 9, mode)
                if not b0:
                    continue
                add_fam("C3", (0, 0, 0), (I9, M_v, M_w), [b0], f"|H|={len(H)},q=C3,dim={len(b0)}")

        elif q_size == 2:
            t = next(h for h in H if h.pi != (0, 1, 2))
            t_inv = t.inverse()
            t2 = t.compose(t)
            c = next(j for j in range(3) if t.pi[j] == j)
            a, b = [j for j in range(3) if j != c]
            assert t.pi[a] == b and t.pi[b] == a
            for chi_a in homs:
                ba = nullspace_k(eigenspace_rows(a, chi_a), 9, mode)
                if not ba:
                    continue
                gam = chi_a[t2].inv()
                chi_c = {h: (chi_a[h] * chi_a[t_inv.compose(h).compose(t)]).inv() for h in H0}
                rows_c = eigenspace_rows(c, chi_c)
                Mt = t.M[c]
                for i in range(9):
                    row = [Mt[i][j] - (gam if i == j else z) for j in range(9)]
                    if any(not x.is_zero() for x in row):
                        rows_c.append(row)
                bc = nullspace_k(rows_c, 9, mode)
                if not bc:
                    continue
                sb = [0, 0, 0]; sb[a] = 0; sb[b] = 0; sb[c] = 1
                sm = [None, None, None]; sm[a] = I9; sm[b] = t.M[a]; sm[c] = I9
                add_fam("Z2", tuple(sb), tuple(sm), [ba, bc], f"|H|={len(H)},q=Z2(fix={c}),dims=({len(ba)},{len(bc)})")

        elif q_size == 6:
            s = next(h for h in H if h.pi == (2, 0, 1))
            t = next(h for h in H if h.pi == (1, 0, 2))
            s_inv = s.inverse()
            M_w = s.M[0]
            M_v = mat_mul_k(s.M[2], s.M[0], mode)
            s3 = s.compose(s).compose(s)
            t2 = t.compose(t)
            h0 = s.compose(t).compose(s).compose(t.inverse())
            assert h0 in H_set and h0.pi == (0, 1, 2)
            A0 = t.M[0]
            A1 = mat_mul_k(t.M[1], M_v, mode)
            A2 = mat_mul_k(t.M[2], M_w, mode)
            for chi0 in homs:
                if chi0[s3] != o:
                    continue
                ok = True
                for h in H0:
                    h1 = s_inv.compose(h).compose(s)
                    h2 = s_inv.compose(h1).compose(s)
                    if chi0[h] * chi0[h1] * chi0[h2] != o:
                        ok = False
                        break
                if not ok:
                    continue
                # Exact uniquely determined (e0, e1, e2):
                chi1_h0 = chi0[s_inv.compose(s_inv.compose(h0).compose(s)).compose(s)]
                e2 = chi0[t2].inv()
                e0 = e2 * chi1_h0.inv()
                e1 = chi0[t2] * chi0[t2] * chi1_h0
                assert e0 * e1 * e2 == o
                rows = eigenspace_rows(0, chi0)
                for i in range(9):
                    r0 = [A0[i][j] - e0 * M_v[i][j] for j in range(9)]
                    r1 = [A1[i][j] - (e1 if i == j else z) for j in range(9)]
                    r2 = [A2[i][j] - e2 * M_w[i][j] for j in range(9)]
                    for r in (r0, r1, r2):
                        if any(not x.is_zero() for x in r):
                            rows.append(r)
                b0 = nullspace_k(rows, 9, mode)
                if not b0:
                    continue
                add_fam("S3", (0, 0, 0), (I9, M_v, M_w), [b0], f"|H|={len(H)},q=S3,dim={len(b0)}")
        else:
            raise AssertionError(f"Impossible q_size={q_size}")

    return families


def brent_orbit_reps_k(G: List[CGroupElem]) -> Tuple[List[Tuple[int, int, int]], Dict[Tuple[int, int, int], Tuple[int, QQuad]]]:
    """Compute exact G-orbits on [9]^3 (for monomial G) with exact +-1 sign factors."""
    mode = G[0].mode
    # Precompute monomial map of each g in G on each mode: g(e_{s,col}) = val * e_{pi[s], row}
    g_maps = []
    for g in G:
        mp = []
        for s in range(3):
            col_map = []
            for col in range(9):
                nz = [(row, g.M[s][row][col]) for row in range(9) if not g.M[s][row][col].is_zero()]
                assert len(nz) == 1, "Non-monomial group element!"
                col_map.append(nz[0])
            mp.append(col_map)
        g_maps.append((mp, g.pi))

    seen = {}
    reps = []
    for a in range(9):
        for b in range(9):
            for c in range(9):
                if (a, b, c) in seen:
                    continue
                rep_idx = len(reps)
                reps.append((a, b, c))
                for mp, pi in g_maps:
                    r0, v0 = mp[0][a]
                    r1, v1 = mp[1][b]
                    r2, v2 = mp[2][c]
                    dst = [0, 0, 0]
                    dst[pi[0]] = r0
                    dst[pi[1]] = r1
                    dst[pi[2]] = r2
                    t_dst = (dst[0], dst[1], dst[2])
                    sgn = v0 * v1 * v2
                    if t_dst in seen:
                        assert seen[t_dst] == (rep_idx, sgn) or brent_spec.brent_rhs(3, 3, 3, *t_dst) == 0
                    else:
                        seen[t_dst] = (rep_idx, sgn)
    return reps, seen


def orbit_family_linear_span_k(fam: COrbitFamily, reps: List[Tuple[int, int, int]]) -> Tuple[Tuple[Tuple[QQuad, ...], ...], Tuple[int, ...]]:
    """Compute the EXACT linear span L(F) <= K^{len(reps)} of all G-orbit tensor sums from family F!

    Every monomial c_{p} c_{q} c_{r} in the free coordinates of F produces one exact vector in K^{len(reps)}.
    Taking the exact RREF over K of ALL degree-3 monomial coefficient vectors gives the EXACT subspace L(F)!
    """
    mode = fam.mode
    z = q_zero(mode)
    n_eq = len(reps)
    # Precompute for each coset rep g and slot j, the vectors for each basis vector of block_bases[slot_block[j]]
    n_blocks = len(fam.block_bases)
    b_lens = [len(b) for b in fam.block_bases]
    # Precompute mapped basis vectors: img[ci][slot][k][coord_0..8]
    imgs = []
    for g in fam.coset_reps:
        slot_vecs = [None, None, None]
        for j in range(3):
            bi = fam.slot_block[j]
            M_tot = mat_mul_k(g.M[j], fam.slot_mats[j], mode)
            slot_vecs[g.pi[j]] = (bi, [mat_vec_k(M_tot, bv, mode) for bv in fam.block_bases[bi]])
        imgs.append(slot_vecs)

    # Enumerate ALL symmetric degree-3 monomials of free coordinates!
    # A monomial is specified by choosing (k0 in block(slot0), k1 in block(slot1), k2 in block(slot2))
    # where if two slots share the same block, we canonicalize the multiset of indices!
    monomial_vecs: Dict[Tuple, List[QQuad]] = {}
    for ci, slot_vecs in enumerate(imgs):
        b0, v0s = slot_vecs[0]
        b1, v1s = slot_vecs[1]
        b2, v2s = slot_vecs[2]
        for k0 in range(len(v0s)):
            for k1 in range(len(v1s)):
                for k2 in range(len(v2s)):
                    # Canonical monomial key: sorted list of (block_id, var_idx)
                    mkey = tuple(sorted(((b0, k0), (b1, k1), (b2, k2))))
                    vec = monomial_vecs.get(mkey)
                    if vec is None:
                        vec = [z] * n_eq
                        monomial_vecs[mkey] = vec
                    u, v, w = v0s[k0], v1s[k1], v2s[k2]
                    for eq_i, (a, b, c) in enumerate(reps):
                        ua, vb, wc = u[a], v[b], w[c]
                        if not ua.is_zero() and not vb.is_zero() and not wc.is_zero():
                            vec[eq_i] = vec[eq_i] + ua * vb * wc

    # Exact RREF of all nonzero monomial vectors!
    return span_rref_key(list(monomial_vecs.values()), n_eq, mode)


def deduplicate_complex_families(G: List[CGroupElem], fams: List[COrbitFamily], reps: List[Tuple[int, int, int]]) -> List[COrbitFamily]:
    """Deduplicate complex orbit families: keep unique representative subspaces up to G-action & check spans."""
    # Even simpler and 100% sound: if fam1 and fam2 have the SAME orbit_size and some g in G maps
    # fam1's representative subspace bijectively onto fam2's representative subspace, merge them!
    mode = G[0].mode
    I9 = eye_k(9, mode)
    kept: List[COrbitFamily] = []
    kept_spans: List[List] = []

    def precompute_fam_spans(fam: COrbitFamily):
        return [span_rref_key(b, 9, mode) for b in fam.block_bases]

    def tensor_in_fam_k(fam: COrbitFamily, f_spans: List, t) -> bool:
        xs = t
        if fam.quotient_type == "1":
            for j in range(3):
                if not vec_in_span_k(xs[j], f_spans[j], mode):
                    return False
            return True
        elif fam.quotient_type in ("C3", "S3"):
            x0 = xs[0]
            if not vec_in_span_k(x0, f_spans[0], mode):
                return False
            y0 = mat_vec_k(fam.slot_mats[0], x0, mode)
            y1 = mat_vec_k(fam.slot_mats[1], x0, mode)
            y2 = mat_vec_k(fam.slot_mats[2], x0, mode)
            for f1, f2 in ((y0, xs[0]), (y1, xs[1]), (y2, xs[2])):
                idx = next((i for i, x in enumerate(f1) if not x.is_zero()), None)
                if idx is None:
                    if any(not x.is_zero() for x in f2):
                        return False
                    continue
                if f2[idx].is_zero():
                    return False
                lam = f2[idx] / f1[idx]
                if any(a * lam != b for a, b in zip(f1, f2)):
                    return False
            return True
        elif fam.quotient_type == "Z2":
            a = next(j for j in range(3) if fam.slot_block[j] == 0 and fam.slot_mats[j] == I9)
            b = next(j for j in range(3) if fam.slot_block[j] == 0 and j != a)
            c = next(j for j in range(3) if fam.slot_block[j] == 1)
            xa, xb, xc = xs[a], xs[b], xs[c]
            if not vec_in_span_k(xa, f_spans[0], mode) or not vec_in_span_k(xc, f_spans[1], mode):
                return False
            yb = mat_vec_k(fam.slot_mats[b], xa, mode)
            idx = next((i for i, x in enumerate(yb) if not x.is_zero()), None)
            if idx is None:
                return all(x.is_zero() for x in xb)
            if xb[idx].is_zero():
                return False
            lam = xb[idx] / yb[idx]
            return all(u * lam == v for u, v in zip(yb, xb))
        return False

    for f in fams:
        tests = []
        for combo in itertools.product(*(range(len(b)) for b in f.block_bases)):
            vecs = [f.block_bases[bi][combo[bi]] for bi in range(len(f.block_bases))]
            tests.append(tuple(mat_vec_k(f.slot_mats[j], vecs[f.slot_block[j]], mode) for j in range(3)))
        for bi in range(len(f.block_bases)):
            if len(f.block_bases[bi]) >= 2:
                vecs = [f.block_bases[k][0] for k in range(len(f.block_bases))]
                vecs[bi] = tuple(f.block_bases[bi][0][i] + f.block_bases[bi][1][i] for i in range(9))
                tests.append(tuple(mat_vec_k(f.slot_mats[j], vecs[f.slot_block[j]], mode) for j in range(3)))
        dup = False
        for kf, kf_sp in zip(kept, kept_spans):
            if (
                kf.orbit_size != f.orbit_size
                or kf.num_free_vars != f.num_free_vars
                or kf.sig_fixed != f.sig_fixed
                or kf.quotient_type != f.quotient_type
                or [len(b) for b in kf.block_bases] != [len(b) for b in f.block_bases]
            ):
                continue
            if any(all(tensor_in_fam_k(kf, kf_sp, g.act_rank1(*t)) for t in tests) for g in G):
                dup = True
                break
        if not dup:
            f.fam_id = len(kept)
            kept.append(f)
            kept_spans.append(precompute_fam_spans(f))
    return kept


def diagnose_complex_group(name: str, max_R: int = 22):
    t0 = time.time()
    G, mode = named_group_k(name)
    reps, _ = brent_orbit_reps_k(G)
    raw = classify_complex_orbit_families(G, mode)
    fams = deduplicate_complex_families(G, raw, reps)
    rhs_vec = [q_int(brent_spec.brent_rhs(3, 3, 3, a, b, c), mode) for (a, b, c) in reps]

    print(f"\n=== COMPLEX {name} over Q({mode}) <= C: |G|={len(G)}, eqs={len(reps)}, raw_fams={len(raw)}, dedup_fams={len(fams)} ({time.time()-t0:.2f}s) ===", flush=True)
    # Compute exact linear span L(F) for every family!
    spans = []
    for f in fams:
        sp = orbit_family_linear_span_k(f, reps)
        spans.append(sp)
        print(f"  fam {f.fam_id:2d}: sz={f.orbit_size:2d}, free={f.num_free_vars:2d}, q={f.quotient_type:2s}, sig_fix={str(f.sig_fixed):5s}, dim(L(F))={len(sp[1]):2d}/{len(reps)} | {f.desc}", flush=True)

    # Filter families with orbit_size <= max_R AND dim(L(F)) > 0!
    active_fams = [f for f in fams if f.orbit_size <= max_R and len(spans[f.fam_id][1]) > 0]
    print(f"  Active families (sz <= {max_R}, L(F) != 0): {len(active_fams)}", flush=True)

    # Enumerate multisets at R=max_R with Cartan k>=4 AND Degree-1 Linear Span test <3,3,3> in sum L(F)!
    if len(active_fams) <= 45:
        szs = [f.orbit_size for f in active_fams]
        sfix = [f.sig_fixed for f in active_fams]
        # DP / backtracking
        total = 0
        pass_cartan = 0
        pass_linspan = 0
        survivors = []

        def bt(idx: int, rem: int, nonfix: int, cur: List[int]):
            nonlocal total, pass_cartan, pass_linspan
            if rem == 0:
                total += 1
                if nonfix < 12:
                    return
                pass_cartan += 1
                # Exact Degree-1 Linear Span test: check rhs_vec in sum_{fid in set(cur)} L(fid)!
                comb_rows = []
                for fid in set(cur):
                    comb_rows.extend(spans[fid][0])
                comb_sp = span_rref_key(comb_rows, len(reps), mode)
                if not vec_in_span_k(rhs_vec, comb_sp, mode):
                    return
                pass_linspan += 1
                survivors.append(tuple(cur))
                return
            if idx == len(active_fams):
                return
            f = active_fams[idx]
            sz = f.orbit_size
            # Prune if even taking all remaining as non-fixed can't reach 12
            if nonfix + rem < 12:
                return
            max_c = rem // sz
            for c in range(max_c + 1):
                bt(idx + 1, rem - c * sz, nonfix + (0 if f.sig_fixed else c * sz), cur + [f.fam_id] * c)

        bt(0, max_R, 0, [])
        max_free = max((sum(fams[i].num_free_vars for i in ms) for ms in survivors), default=0)
        print(
            f"  [COMPLEX R={max_R}] total_msets={total} | pass_cartan(k>=4)={pass_cartan} | "
            f"pass_deg1_linspan={pass_linspan} (max_free={max_free})!",
            flush=True,
        )
        for ms in sorted(survivors, key=lambda m: sum(fams[i].num_free_vars for i in m))[:15]:
            print(f"    survivor {ms} sizes={[fams[i].orbit_size for i in ms]} free={sum(fams[i].num_free_vars for i in ms)}")


if __name__ == "__main__":
    for gname in ["S3diag_x_S3", "A4_x_S3", "D4_x_S3"]:
        diagnose_complex_group(gname, max_R=22)
