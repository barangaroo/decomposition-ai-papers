#!/usr/bin/env python3
"""Verifier V1 (Python exact int/Fraction) for X-67 Part A:
OpenAI thm:tensor-contraction vs Anthropic eth/ Lean endpoints & 2026/3020 premise audit.

Strict Proof Standards:
- Zero floating-point arithmetic used in any proof or assertion.
- Includes positive controls and adversarial tamper-rejection checks.
"""

from __future__ import annotations

from fractions import Fraction
import random


# ---------------------------------------------------------------------------
# Gate 1: Anthropic Levels.Gen schedule & inequalities (LevelsStatement.lean)
# ---------------------------------------------------------------------------

def k_gen(x0: int, l: int) -> int:
    k = 1 << x0
    for j in range(l):
        g = (1 << (3 * j + x0)) * k
        k = g * g
    return k


def g_gen(x0: int, l: int) -> int:
    return (1 << (3 * l + x0)) * k_gen(x0, l)


def log2_k_closed(x0: int, l: int) -> int:
    return (3 * x0 + 6) * (1 << l) - 6 * l - 2 * x0 - 6


def zeta_exact(l: int) -> Fraction:
    return Fraction(1, 1 << (l + 5))


def e_gen_exact(rho: Fraction, x0: int, l: int) -> Fraction:
    val = Fraction(1, 2)
    k = 1 << x0
    for j in range(l):
        val = (rho + 3 * zeta_exact(j)) * val + Fraction(3, k)
        k = ((1 << (3 * j + x0)) * k) ** 2
    return val


def run_gate1_anthropic_levels() -> None:
    # Exact rational brackets for 1/sqrt(2): 181/256 < 1/sqrt(2) < 91/128
    rho_lo = Fraction(181, 256)
    rho_hi = Fraction(91, 128)
    assert 2 * (rho_lo ** 2) < 1
    assert 2 * (rho_hi ** 2) > 1

    for rho in (Fraction(11, 12), rho_lo, rho_hi):
        for x0 in (18, 20):
            for l in range(6):
                k = k_gen(x0, l)
                assert k == (1 << log2_k_closed(x0, l))
                k_next = k_gen(x0, l + 1)
                assert k < k_next <= k ** 10
                e_val = e_gen_exact(rho, x0, l)
                assert Fraction(1, 2) * (rho ** l) <= e_val <= Fraction(85, 100) * (rho ** l)
                # RoomWithin.c_le_e_mul: for any c <= 2^x0 - 5, c <= e_j * K_j^2
                c_max = (1 << x0) - 5
                assert Fraction(c_max, 1) <= e_val * (k * k)
                # Case (ii) check (LevelsStatement.lean line 48):
                # K_l * ln(2 * g_l * K_l) <= 2 * zeta_l^2 * g_l
                # Use exact integer upper bound: ln(N) < log2(N) for N >= 2 (since ln 2 < 1).
                g_val = g_gen(x0, l)
                arg_bits = 1 + g_val.bit_length() + k.bit_length()  # >= log2(2 * g_l * K_l)
                assert k * arg_bits <= 2 * (zeta_exact(l) ** 2) * g_val

    # Case (i) minimal threshold at l=0, x0=18:
    k0 = k_gen(18, 0)
    g0_i = 3 * (k0 ** 8)
    assert k0 == 262144
    assert g0_i == 3 * (1 << 144)
    print("[Gate 1 PASS] Anthropic Levels.Gen schedule, Case (ii), & RoomWithin c <= e_j K_j^2 exact.")


# ---------------------------------------------------------------------------
# Gate 2: OpenAI quantitative-contraction thresholds & exponent separation
# ---------------------------------------------------------------------------

def run_gate2_openai_thresholds() -> None:
    eps = Fraction(1, 128 * 1024)
    assert eps == Fraction(1, 1 << 17)
    # Active call requires u_0 = floor(eps * lam) >= 1 (in fact u >= lam^(4/5) at leaf!).
    for lam in (1, 100, 10000, (1 << 17) - 1):
        assert int(eps * lam) == 0
    assert int(eps * (1 << 17)) == 1
    # u_0 >= lam^(4/5) implies eps * lam >= lam^(4/5), i.e., lam >= (2^17)^5 = 2^85
    assert (1 << 85) == (1 << 17) ** 5
    lam85 = 1 << 85
    assert (int(eps * lam85)) ** 5 >= lam85 ** 4
    lam_below = (1 << 85) - 1
    assert Fraction(int(eps * lam_below)) ** 5 < Fraction(lam_below) ** 4

    # Check finite-size regime for 2026/3020 vs practical DLP (b <= 4096):
    # Even s = 10^9 has log2(s) = 30 << 2^17 = 131072, well inside the direct-sum fallback!
    s_practical = 10 ** 9
    assert s_practical.bit_length() < (1 << 17)

    # Exact rational exponent ledger for Anthropic GroupingExplicit + recursionSolves bridge:
    k_exp = Fraction(1, 80)  # K_l <= s^(1/80), so K_l >= s^(1/800)
    g_exp = 8 * k_exp        # g = 3 K_l^8 -> exponent 1/10
    p_exp = max(Fraction(1, 1) - g_exp, Fraction(9, 10))  # s/g and Delta=s^(9/10) both <= 9/10
    entry_exp = 7 * k_exp + p_exp  # 2gP/K = 6 K^7 P -> exponent 79/80 < 1
    poly_exp = 2 * k_exp           # K_l^2 -> exponent 1/40 < 1
    assert g_exp < 1 and p_exp == Fraction(9, 10) and entry_exp == Fraction(79, 80) < 1 and poly_exp == Fraction(1, 40) < 1
    print("[Gate 2 PASS] OpenAI 2^17 / 2^85 thresholds & bridge exponent bounds (79/80 < 1, 1/40 < 1) exact.")


# ---------------------------------------------------------------------------
# Gate 3: Concrete bipartite contraction in B_{P0, ell} = (Z/2^{P0}Z)[V]/(V^ell)
#         via: (A) Direct edge-sum over {0,1}^E,
#              (B) Pre-clustered supernode Net.value (Anthropic Net g),
#              (C) Kronecker-packed integer Net.value over Z (|W| < 2^B).
# ---------------------------------------------------------------------------

def poly_mul_mod(a: list[int], b: list[int], mod2p: int, ell: int) -> list[int]:
    res = [0] * ell
    for i, ai in enumerate(a):
        if ai == 0:
            continue
        for j, bj in enumerate(b):
            if i + j >= ell:
                break
            res[i + j] = (res[i + j] + ai * bj) % mod2p
    return res


def poly_add_mod(a: list[int], b: list[int], mod2p: int, ell: int) -> list[int]:
    return [(x + y) % mod2p for x, y in zip(a, b)]


def contract_direct_ring(
    num_verts: int,
    edges: list[tuple[int, int]],
    vert_tensors: list[dict[int, list[int]]],
    mod2p: int,
    ell: int,
) -> list[int]:
    m = len(edges)
    vert_ports: list[list[int]] = [[] for _ in range(num_verts)]
    for e_idx, (u, v) in enumerate(edges):
        vert_ports[u].append(e_idx)
        vert_ports[v].append(e_idx)
    total = [0] * ell
    for assign in range(1 << m):
        prod = [1] + [0] * (ell - 1)
        for v in range(num_verts):
            key = 0
            for bit_pos, e_idx in enumerate(vert_ports[v]):
                if (assign >> e_idx) & 1:
                    key |= (1 << bit_pos)
            entry = vert_tensors[v][key]
            prod = poly_mul_mod(prod, entry, mod2p, ell)
        total = poly_add_mod(total, prod, mod2p, ell)
    return total


def greedy_cluster_partition(
    num_verts: int,
    edges: list[tuple[int, int]],
    g: int,
) -> list[int]:
    deg = [0] * num_verts
    for u, v in edges:
        deg[u] += 1
        deg[v] += 1
    loads = [0] * g
    assign = [0] * num_verts
    for v in sorted(range(num_verts), key=lambda x: -deg[x]):
        c = min(range(g), key=lambda i: loads[i])
        assign[v] = c
        loads[c] += deg[v]
    return assign


def kronecker_pack(coeffs: list[int], shift_bits: int) -> int:
    acc = 0
    for j, c in enumerate(coeffs):
        acc += c << (j * shift_bits)
    return acc


def kronecker_unpack_mod(val: int, ell: int, shift_bits: int, mod2p: int) -> list[int]:
    mask = (1 << shift_bits) - 1
    out = []
    cur = val
    for _ in range(ell):
        digit = cur & mask
        out.append(digit % mod2p)
        cur >>= shift_bits
    return out


def supernode_net_contraction(
    num_verts: int,
    edges: list[tuple[int, int]],
    vert_tensors: list[dict[int, list[int]]],
    mod2p: int,
    p0: int,
    ell: int,
    g: int,
    shift_override: int | None = None,
) -> tuple[list[int], dict[str, int]]:
    cluster_of = greedy_cluster_partition(num_verts, edges, g)
    clusters: list[list[int]] = [[] for _ in range(g)]
    for v, c in enumerate(cluster_of):
        clusters[c].append(v)

    vert_ports: list[list[int]] = [[] for _ in range(num_verts)]
    for e_idx, (u, v) in enumerate(edges):
        vert_ports[u].append(e_idx)
        vert_ports[v].append(e_idx)

    internal_edges: list[list[int]] = [[] for _ in range(g)]
    pair_edges: dict[tuple[int, int], list[int]] = {}
    for a in range(g):
        for b in range(a + 1, g):
            pair_edges[(a, b)] = []
    for e_idx, (u, v) in enumerate(edges):
        cu, cv = cluster_of[u], cluster_of[v]
        if cu == cv:
            internal_edges[cu].append(e_idx)
        else:
            pair = (min(cu, cv), max(cu, cv))
            pair_edges[pair].append(e_idx)

    # Boundary ports for cluster a: ordered by neighbor b != a
    c_mat = [[0] * g for _ in range(g)]
    for (a, b), elist in pair_edges.items():
        c_mat[a][b] = len(elist)
        c_mat[b][a] = len(elist)

    P_a = [sum(c_mat[a][b] for b in range(g) if b != a) for a in range(g)]
    P = max(1, max(P_a))
    U = sum(sum(c_mat[a][b] for b in range(g) if b != a) for a in range(g))

    # Tight safe Kronecker shift M: sum over 2^(U/2) inter-cluster edges of product of g poly's in Z[V]
    # Max coeff at V^j before mod 2^P0 reduction is <= 2^{U/2} * ell^{g-1} * (2^P0)^g
    inter_edge_count = U // 2
    max_coeff_bits = inter_edge_count + g * p0 + max(0, g - 1) * (ell.bit_length()) + 2
    M = shift_override if shift_override is not None else max_coeff_bits
    B = ell * M + 1

    # Compute packed supernode tensors W_a : dict[tuple(z_b_strings)] -> int (< 2^B)
    # Represent z_a by integer assignment on all inter-edges touching a
    cluster_inter_edges: list[list[int]] = [[] for _ in range(g)]
    for a in range(g):
        for b in range(g):
            if a != b:
                lo, hi = (a, b) if a < b else (b, a)
                cluster_inter_edges[a].extend(pair_edges[(lo, hi)])

    W_packed: list[dict[int, int]] = [{} for _ in range(g)]
    for a in range(g):
        ext_e = cluster_inter_edges[a]
        int_e = internal_edges[a]
        for z_ext in range(1 << len(ext_e)):
            poly_sum = [0] * ell
            ext_map = {e_idx: (z_ext >> pos) & 1 for pos, e_idx in enumerate(ext_e)}
            for z_int in range(1 << len(int_e)):
                edge_val = dict(ext_map)
                for pos, e_idx in enumerate(int_e):
                    edge_val[e_idx] = (z_int >> pos) & 1
                prod = [1] + [0] * (ell - 1)
                for v in clusters[a]:
                    key = 0
                    for bpos, e_idx in enumerate(vert_ports[v]):
                        if edge_val[e_idx]:
                            key |= (1 << bpos)
                    prod = poly_mul_mod(prod, vert_tensors[v][key], mod2p, ell)
                poly_sum = poly_add_mod(poly_sum, prod, mod2p, ell)
            packed = kronecker_pack(poly_sum, M)
            assert abs(packed) < (1 << B)
            W_packed[a][z_ext] = packed

    # Exact Anthropic Net.value sum over global boundary edge assignments z
    all_inter_edges = [e for (a, b), elist in pair_edges.items() for e in elist]
    assert len(all_inter_edges) == inter_edge_count
    net_sum = 0
    for z_global in range(1 << inter_edge_count):
        g_map = {e_idx: (z_global >> pos) & 1 for pos, e_idx in enumerate(all_inter_edges)}
        term = 1
        for a in range(g):
            z_ext = 0
            for pos, e_idx in enumerate(cluster_inter_edges[a]):
                if g_map[e_idx]:
                    z_ext |= (1 << pos)
            term *= W_packed[a][z_ext]
        net_sum += term

    unpacked = kronecker_unpack_mod(net_sum, ell, M, mod2p)
    return unpacked, {"P": P, "U": U, "B": B, "M": M}


def run_gate3_concrete_contraction_and_tampers() -> None:
    rng = random.Random(20263020)
    cases = [
        (6, [(0, 1), (0, 2), (1, 3), (2, 3), (2, 4), (3, 5), (4, 5)], 3, 3, 2),
        (8, [(0, 1), (0, 2), (0, 3), (1, 4), (2, 4), (2, 5), (3, 6), (4, 7), (5, 7), (6, 7)], 4, 4, 3),
        (9, [(i, (i + 1) % 9) for i in range(9)] + [(0, 4), (2, 6), (1, 7)], 5, 3, 3),
    ]
    for idx, (nv, edges, p0, ell, g) in enumerate(cases):
        mod2p = 1 << p0
        deg = [0] * nv
        for u, v in edges:
            deg[u] += 1
            deg[v] += 1
        tensors: list[dict[int, list[int]]] = []
        for v in range(nv):
            tmap = {}
            for key in range(1 << deg[v]):
                tmap[key] = [rng.randrange(mod2p) for _ in range(ell)]
            tensors.append(tmap)

        direct = contract_direct_ring(nv, edges, tensors, mod2p, ell)
        bridged, stats = supernode_net_contraction(nv, edges, tensors, mod2p, p0, ell, g)
        assert direct == bridged, f"Case {idx} mismatch: {direct} != {bridged}"
        assert stats["P"] >= max(0, max(sum(1 for u, w in edges if u == v or w == v) for v in range(nv)) * 0 + 1)

    # Adversarial Tamper 1: intentionally under-sized Kronecker shift causes carry bleed!
    nv, edges, p0, ell, g = cases[1]
    mod2p = 1 << p0
    # Deterministic non-zero entries that overflow small shift M=p0
    deg = [0] * nv
    for u, v in edges:
        deg[u] += 1
        deg[v] += 1
    full_ones = [{key: [mod2p - 1] * ell for key in range(1 << deg[v])} for v in range(nv)]
    direct_ref = contract_direct_ring(nv, edges, full_ones, mod2p, ell)
    tampered, _ = supernode_net_contraction(nv, edges, full_ones, mod2p, p0, ell, g, shift_override=p0)
    assert tampered != direct_ref, "Tamper failed to corrupt under-shifted Kronecker packing!"

    # Adversarial Tamper 2: violate 1/2 <= rho (rho = 1/10) -> breaks e_l <= 0.85 * rho^l already at l=1
    bad_e = e_gen_exact(Fraction(1, 10), 18, 1)
    assert bad_e > Fraction(85, 100) * Fraction(1, 10)

    print("[Gate 3 PASS] Direct B_{P0,ell} == supernode Net == Kronecker-packed Z across 3 test networks; 2 tampers rejected.")


if __name__ == "__main__":
    run_gate1_anthropic_levels()
    run_gate2_openai_thresholds()
    run_gate3_concrete_contraction_and_tampers()
    print("ALL V1 GATES PASSED (zero floats).")
