#!/usr/bin/env python3
"""Canonical Brent equation specification and exact verifier for <d1, d2, d3>.

Index convention (trace form Tr(A B D)):
  A in F^{d1 x d2}, indexed by a = (i, j), i in [d1], j in [d2]
  B in F^{d2 x d3}, indexed by b = (k, l), k in [d2], l in [d3]
  D in F^{d3 x d1}, indexed by c = (m, n), m in [d3], n in [d1]

A rank-R bilinear scheme (U, V, W) with
  U[r] in F^{d1 x d2}, V[r] in F^{d2 x d3}, W[r] in F^{d3 x d1}
computes <d1, d2, d3> iff for all (i,j), (k,l), (m,n):
  sum_{r=0}^{R-1} U[r][i,j] * V[r][k,l] * W[r][m,n] = delta_{j,k} * delta_{l,m} * delta_{n,i}.

Equivalently, (A * B)_{i, l} = sum_{r=0}^{R-1} <U[r], A> <V[r], B> W[r][l, i].
"""

from __future__ import annotations

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization (-O).")

from fractions import Fraction
import json
from typing import Iterable, List, Sequence, Tuple, Union

Scalar = Union[int, Fraction]


def idx_to_pair(idx: int, cols: int) -> Tuple[int, int]:
    return divmod(idx, cols)


def pair_to_idx(r: int, c: int, cols: int) -> int:
    return r * cols + c


def brent_rhs(d1: int, d2: int, d3: int, a: int, b: int, c: int) -> int:
    """Return delta_{j,k} * delta_{l,m} * delta_{n,i} in {0, 1}."""
    i, j = divmod(a, d2)
    k, l = divmod(b, d3)
    m, n = divmod(c, d1)
    return 1 if (j == k and l == m and n == i) else 0


def brent_stats(d1: int, d2: int, d3: int) -> dict:
    nA, nB, nC = d1 * d2, d2 * d3, d3 * d1
    total = nA * nB * nC
    nz = sum(
        brent_rhs(d1, d2, d3, a, b, c)
        for a in range(nA)
        for b in range(nB)
        for c in range(nC)
    )
    assert total == (d1 * d2 * d3) ** 2
    assert nz == d1 * d2 * d3
    return {
        "dims": [d1, d2, d3],
        "factor_dims": [nA, nB, nC],
        "total_equations": total,
        "nonzero_equations": nz,
        "zero_equations": total - nz,
    }


def verify_scheme(
    U: Sequence[Sequence[Scalar]],
    V: Sequence[Sequence[Scalar]],
    W: Sequence[Sequence[Scalar]],
    d1: int,
    d2: int,
    d3: int,
    modulus: int | None = None,
) -> Tuple[bool, List[Tuple[int, int, int, Scalar, int]]]:
    """Exact verification of all (d1*d2*d3)^2 Brent equations.

    If modulus is None, checks exact arithmetic (int or Fraction).
    If modulus is an int p >= 2, checks modulo p.
    Returns (ok, list_of_first_10_mismatches).
    """
    R = len(U)
    assert len(V) == R and len(W) == R, "U, V, W must have same rank R"
    nA, nB, nC = d1 * d2, d2 * d3, d3 * d1
    for r in range(R):
        assert len(U[r]) == nA and len(V[r]) == nB and len(W[r]) == nC

    mismatches = []
    for a in range(nA):
        for b in range(nB):
            for c in range(nC):
                rhs = brent_rhs(d1, d2, d3, a, b, c)
                if modulus is None:
                    acc: Scalar = Fraction(0) if any(isinstance(x, Fraction) for x in (U[0][0], V[0][0], W[0][0])) else 0
                    for r in range(R):
                        acc += U[r][a] * V[r][b] * W[r][c]
                    if acc != rhs:
                        mismatches.append((a, b, c, acc, rhs))
                        if len(mismatches) >= 10:
                            return False, mismatches
                else:
                    acc_m = 0
                    for r in range(R):
                        acc_m = (acc_m + int(U[r][a]) * int(V[r][b]) * int(W[r][c])) % modulus
                    if acc_m != (rhs % modulus):
                        mismatches.append((a, b, c, acc_m, rhs % modulus))
                        if len(mismatches) >= 10:
                            return False, mismatches
    return len(mismatches) == 0, mismatches


def strassen_222() -> Tuple[List[List[int]], List[List[int]], List[List[int]]]:
    """Exact Strassen rank-7 scheme for <2,2,2> in trace form Tr(A B D).

    Note: C = A B, so W[r] = (C_out[r])^T where C_out[r]_{i,l} = W[r]_{l,i}.
    Indices in row-major order: 0=(0,0), 1=(0,1), 2=(1,0), 3=(1,1).
    """
    # M1 = (a00 + a11)(b00 + b11) -> c00 += M1, c11 += M1 => W = [1,0,0,1]
    # M2 = (a10 + a11) b00        -> c10 += M2, c11 -= M2 => W^T = [0,0,1,-1] => W = [0,1,0,-1]
    # M3 = a00 (b01 - b11)        -> c01 += M3, c11 += M3 => W^T = [0,1,0,1]  => W = [0,0,1,1]
    # M4 = a11 (b10 - b00)        -> c00 += M4, c10 += M4 => W^T = [1,0,1,0]  => W = [1,1,0,0]
    # M5 = (a00 + a01) b11        -> c00 -= M5, c01 += M5 => W^T = [-1,1,0,0] => W = [-1,0,1,0]
    # M6 = (a10 - a00)(b00 + b01) -> c11 += M6            => W^T = [0,0,0,1]  => W = [0,0,0,1]
    # M7 = (a01 - a11)(b10 + b11) -> c00 += M7            => W^T = [1,0,0,0]  => W = [1,0,0,0]
    U = [
        [1, 0, 0, 1],
        [0, 0, 1, 1],
        [1, 0, 0, 0],
        [0, 0, 0, 1],
        [1, 1, 0, 0],
        [-1, 0, 1, 0],
        [0, 1, 0, -1],
    ]
    V = [
        [1, 0, 0, 1],
        [1, 0, 0, 0],
        [0, 1, 0, -1],
        [-1, 0, 1, 0],
        [0, 0, 0, 1],
        [1, 1, 0, 0],
        [0, 0, 1, 1],
    ]
    W = [
        [1, 0, 0, 1],
        [0, 1, 0, -1],
        [0, 0, 1, 1],
        [1, 1, 0, 0],
        [-1, 0, 1, 0],
        [0, 0, 0, 1],
        [1, 0, 0, 0],
    ]
    ok, mm = verify_scheme(U, V, W, 2, 2, 2, modulus=None)
    assert ok, f"Strassen verification failed: {mm}"
    return U, V, W


def transpose_flat(vec: Sequence[Scalar], n: int) -> List[Scalar]:
    return [vec[c * n + r] for r in range(n) for c in range(n)]


def mat_transpose_idx(idx: int, n: int) -> int:
    r, c = divmod(idx, n)
    return c * n + r


def symmetry_orbit_analysis_nnn(n: int) -> dict:
    """Compute exact orbits on [n^2]^3 under C3, Z2(tau), S3=<C3,tau>, and S3_coord."""
    N = n * n
    triples = [(a, b, c) for a in range(N) for b in range(N) for c in range(N)]

    def act_c3(t):
        a, b, c = t
        return (b, c, a)

    def act_tau(t):
        a, b, c = t
        return (mat_transpose_idx(b, n), mat_transpose_idx(a, n), mat_transpose_idx(c, n))

    def count_orbits(gens):
        seen = set()
        orbits = []
        for t in triples:
            if t in seen:
                continue
            orb = {t}
            stack = [t]
            while stack:
                cur = stack.pop()
                for g in gens:
                    nxt = g(cur)
                    if nxt not in orb:
                        orb.add(nxt)
                        stack.append(nxt)
            seen |= orb
            orbits.append(sorted(orb))
        sizes = {}
        for o in orbits:
            sizes[len(o)] = sizes.get(len(o), 0) + 1
        return len(orbits), sizes

    c3_cnt, c3_sizes = count_orbits([act_c3])
    tau_cnt, tau_sizes = count_orbits([act_tau])
    s3_cnt, s3_sizes = count_orbits([act_c3, act_tau])

    # Coordinate permutation cyclic shift P: (i,j) -> ((i+1)%n, (j+1)%n)
    def shift_mat_idx(idx):
        r, c = divmod(idx, n)
        return ((r + 1) % n) * n + ((c + 1) % n)

    def act_coord_c3(t):
        a, b, c = t
        return (shift_mat_idx(a), shift_mat_idx(b), shift_mat_idx(c))

    def swap01_mat_idx(idx):
        r, c = divmod(idx, n)
        mp = {0: 1, 1: 0}
        return mp.get(r, r) * n + mp.get(c, c)

    def act_coord_swap(t):
        a, b, c = t
        return (swap01_mat_idx(a), swap01_mat_idx(b), swap01_mat_idx(c))

    c3xc3_cnt, c3xc3_sizes = count_orbits([act_c3, act_coord_c3])
    s3xs3_cnt, s3xs3_sizes = count_orbits([act_c3, act_tau, act_coord_c3, act_coord_swap])

    return {
        "n": n,
        "total_triples": len(triples),
        "C3_cyclic": {"num_orbits": c3_cnt, "size_hist": c3_sizes},
        "Z2_transpose": {"num_orbits": tau_cnt, "size_hist": tau_sizes},
        "S3_cyc_trans": {"num_orbits": s3_cnt, "size_hist": s3_sizes},
        "C3_cyc_x_C3_coord": {"num_orbits": c3xc3_cnt, "size_hist": c3xc3_sizes},
        "S3_cyc_x_S3_coord": {"num_orbits": s3xs3_cnt, "size_hist": s3xs3_sizes},
    }


if __name__ == "__main__":
    for dims in [(2, 2, 2), (2, 3, 3), (3, 3, 3)]:
        print(f"Stats {dims}:", json.dumps(brent_stats(*dims)))
    strassen_222()
    print("Strassen <2,2,2> verified exact over Z!")
    for n in [2, 3]:
        print(f"Orbit analysis <{n},{n},{n}>:", json.dumps(symmetry_orbit_analysis_nnn(n), indent=2))
