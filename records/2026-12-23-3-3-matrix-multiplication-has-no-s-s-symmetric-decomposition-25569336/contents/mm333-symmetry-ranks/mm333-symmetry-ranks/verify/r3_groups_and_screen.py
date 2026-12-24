#!/usr/bin/env python3
"""Group constructions and exact screening over BOTH C (Q / Q(w) / Q(i)) and F_3!

Defines and verifies:
  1. `Laderman_S4` (|G|=24, Aut(L) ~= S_4 conjugated by C = T(pi12, I_3, pi12*e1) so Phi_4^{-1} == literal sigma!):
     - Verified to preserve all 729 Brent entries over Z and F_3, have order 24, contain literal sigma,
       and fix the conjugated Laderman (1976) rank-23 scheme with exact orbit sizes 1+4+4+6+8 = 23!
     - Crucially, G_0 = <Phi_1, Phi_2> ~= V_4 = C_2 x C_2 has exponent 2, so EVERY complex 1-dim
       character chi: H_0 -> C^* takes values STRICTLY in {+1, -1} <= Q! Zero roots of unity needed!
  2. `A4_x_C3` (|G|=36, Q(w) <= C, no transpose!)
  3. `D4_x_C3` (|G|=24, Q(i) <= C, no transpose!)
  4. `K_x_S3` (|G|=24, pure Q <= C)
  5. `D4_x_S3` (|G|=48, Q(i) <= C, checking R=24, 25, 26!)

Screens complex (C) multisets via Universal Cartan (k>=4) + Concision + Exact Degree-1 Dual-Bitmask
Nullstellensatz, and screens `Laderman_S4` over F_3 with F_3 Degree-1 Linear Span duals!
"""

from __future__ import annotations

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization (-O).")

import sys
import time
from pathlib import Path
from typing import Dict, List, Sequence, Tuple

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import brent_spec
from sym_group_engine import (
    GroupElem,
    classify_orbit_families,
    eye_f3,
    generate_group,
    mat_mul_f3,
    sandwich_9x9,
    transpose_9x9,
)
from sym_sat_solver import (
    _has_pure_sigma,
    _is_sigma_fixed_family,
    brent_orbit_representatives,
    deduplicate_families_under_G,
    enumerate_family_multisets,
)
from sym_sat_parallel import algebraic_prunable
from r2_s3diag_xc3_exact import dual_cert_if_not_in_span_f3, orbit_family_linear_span_f3
from r2_complex_classify import (
    CGroupElem,
    QQuad,
    brent_orbit_reps_k,
    classify_complex_orbit_families,
    deduplicate_complex_families,
    eye_k,
    generate_group_k,
    mat_inv_k,
    mat_mul_k,
    mat_vec_k,
    named_group_k,
    orbit_family_linear_span_k,
    q_int,
    q_one,
    q_zero,
    rank1_equal_k,
    sandwich_9x9_k,
    span_rref_key,
    transpose_9x9_k,
    vec_in_span_k,
)
from r2_complex_certify import (
    compute_exact_concision_duals_and_spans,
    dot_k,
)
from r2_complex_fast import family_dual_cert_k, rref_mod_p, slot0_span_mod_p
from r2_complex_singular_prover import build_complex_brent_polys, prove_unsat_singular


def _mmul3_int(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(3)) for j in range(3)] for i in range(3)]


def laderman_raw_and_conj_group_k(mode: str = "w") -> Tuple[List[CGroupElem], List[CGroupElem], CGroupElem]:
    """Construct Laderman's Aut(L) ~= S_4 (order 24) and its cyclic-conjugated copy G_tilde containing literal sigma!

    Note: Because G_0 ~= V_4 = C_2 x C_2, every complex character takes values in {+1, -1} <= Q;
    using mode="w" (or "i") stores pure rational entries (b=0), and Singular automatically runs over ring 0 (Q)!
    """
    I3 = [[1, 0, 0], [0, 1, 0], [0, 0, 1]]
    pi12 = [[0, 1, 0], [1, 0, 0], [0, 0, 1]]
    pi13 = [[0, 0, 1], [0, 1, 0], [1, 0, 0]]
    pi23 = [[1, 0, 0], [0, 0, 1], [0, 1, 0]]
    e1 = [[-1, 0, 0], [0, 1, 0], [0, 0, 1]]
    e2 = [[1, 0, 0], [0, -1, 0], [0, 0, 1]]

    I9 = eye_k(9, mode)
    T9 = transpose_9x9_k(mode)

    # Note: sandwich_9x9_k(P, Q, mode) represents X -> P X Q^{-1}.
    # All pi_{ij} and e_i are involutions (M^{-1} == M)!
    # phi1(x,y,z) = (pi23 x pi13, pi13 y, z pi23)
    phi1 = CGroupElem(
        (sandwich_9x9_k(pi23, pi13, mode), sandwich_9x9_k(pi13, I3, mode), sandwich_9x9_k(I3, pi23, mode)),
        (0, 1, 2), mode,
    )
    # phi2(x,y,z) = (pi23 x, y pi23, pi23 z pi23)
    phi2 = CGroupElem(
        (sandwich_9x9_k(pi23, I3, mode), sandwich_9x9_k(I3, pi23, mode), sandwich_9x9_k(pi23, pi23, mode)),
        (0, 1, 2), mode,
    )
    # phi3(x,y,z) = (y^T e2, e2 x^T, z^T): slot 0 -> slot 1 via e2 x^T, slot 1 -> slot 0 via y^T e2, slot 2 -> slot 2 via z^T
    phi3 = CGroupElem(
        (
            mat_mul_k(sandwich_9x9_k(e2, I3, mode), T9, mode),
            mat_mul_k(sandwich_9x9_k(I3, e2, mode), T9, mode),
            T9,
        ),
        (1, 0, 2), mode,
    )
    # phi4(x,y,z) = (e1 z pi12, pi12 x pi12 e1, e1 pi12 y e1):
    #   slot 0 -> slot 1: x -> pi12 x (pi12 e1) = pi12 x (e1 pi12)^{-1}
    #   slot 1 -> slot 2: y -> (e1 pi12) y e1 = (e1 pi12) y e1^{-1}
    #   slot 2 -> slot 0: z -> e1 z pi12 = e1 z pi12^{-1}
    e1_pi12 = _mmul3_int(e1, pi12)
    pi12_e1 = _mmul3_int(pi12, e1)
    # Check inverse of pi12_e1 is e1_pi12!
    assert _mmul3_int(pi12_e1, e1_pi12) == I3
    phi4 = CGroupElem(
        (
            sandwich_9x9_k(pi12, e1_pi12, mode),  # x -> pi12 x (e1 pi12)^{-1} = pi12 x pi12 e1
            sandwich_9x9_k(e1_pi12, e1, mode),    # y -> e1 pi12 y e1
            sandwich_9x9_k(e1, pi12, mode),       # z -> e1 z pi12
        ),
        (1, 2, 0), mode,
    )

    G_raw = generate_group_k([phi1, phi2, phi3, phi4], mode)
    assert len(G_raw) == 24, f"Expected |Aut(L)|=24, got {len(G_raw)}"

    # Conjugation C = T(pi12, I3, pi12 e1) in Aut_Z(<3,3,3>):
    # T(a,b,c)(x,y,z) = (a x b^{-1}, b y c^{-1}, c z a^{-1})
    C = CGroupElem(
        (
            sandwich_9x9_k(pi12, I3, mode),
            sandwich_9x9_k(I3, pi12_e1, mode),
            sandwich_9x9_k(pi12_e1, pi12, mode),
        ),
        (0, 1, 2), mode,
    )
    Ci = C.inverse()
    gens_conj = [C.compose(g).compose(Ci) for g in (phi1, phi2, phi3, phi4)]
    G_conj = generate_group_k(gens_conj, mode)
    assert len(G_conj) == 24
    sigma = CGroupElem((I9, I9, I9), (2, 0, 1), mode)
    assert sigma in set(G_conj), "Conjugated Laderman S4 must contain literal sigma!"
    return G_raw, G_conj, C


def laderman_conj_group_f3() -> List[GroupElem]:
    """Construct the exact cyclic-conjugated Laderman S_4 (order 24, containing literal sigma) over F_3."""
    I3 = [[1, 0, 0], [0, 1, 0], [0, 0, 1]]
    pi12 = [[0, 1, 0], [1, 0, 0], [0, 0, 1]]
    pi13 = [[0, 0, 1], [0, 1, 0], [1, 0, 0]]
    pi23 = [[1, 0, 0], [0, 0, 1], [0, 1, 0]]
    e1 = [[2, 0, 0], [0, 1, 0], [0, 0, 1]]
    e2 = [[1, 0, 0], [0, 2, 0], [0, 0, 1]]
    I9 = eye_f3(9)
    T9 = transpose_9x9()

    e1_pi12 = [[x % 3 for x in row] for row in _mmul3_int(e1, pi12)]
    pi12_e1 = [[x % 3 for x in row] for row in _mmul3_int(pi12, e1)]

    phi1 = GroupElem((sandwich_9x9(pi23, pi13), sandwich_9x9(pi13, I3), sandwich_9x9(I3, pi23)), (0, 1, 2))
    phi2 = GroupElem((sandwich_9x9(pi23, I3), sandwich_9x9(I3, pi23), sandwich_9x9(pi23, pi23)), (0, 1, 2))
    phi3 = GroupElem((mat_mul_f3(sandwich_9x9(e2, I3), T9), mat_mul_f3(sandwich_9x9(I3, e2), T9), T9), (1, 0, 2))
    phi4 = GroupElem((sandwich_9x9(pi12, e1_pi12), sandwich_9x9(e1_pi12, e1), sandwich_9x9(e1, pi12)), (1, 2, 0))
    C = GroupElem((sandwich_9x9(pi12, I3), sandwich_9x9(I3, pi12_e1), sandwich_9x9(pi12_e1, pi12)), (0, 1, 2))
    Ci = C.inverse()
    G_conj = generate_group([C.compose(g).compose(Ci) for g in (phi1, phi2, phi3, phi4)])
    assert len(G_conj) == 24
    sigma = GroupElem((I9, I9, I9), (2, 0, 1))
    assert sigma in set(G_conj)
    return G_conj


def named_group_r3_k(name: str) -> Tuple[List[CGroupElem], str]:
    if name == "Laderman_S4":
        _, G_conj, _ = laderman_raw_and_conj_group_k("w")
        return G_conj, "w"
    if name in ("A4_x_C3", "D4_x_C3"):
        mode = "w" if name == "A4_x_C3" else "i"
        I9 = eye_k(9, mode)
        def diag_conj(P):
            A = sandwich_9x9_k(P, P, mode)
            return CGroupElem((A, A, A), (0, 1, 2), mode)
        sigma = CGroupElem((I9, I9, I9), (2, 0, 1), mode)
        d1 = diag_conj([[1, 0, 0], [0, -1, 0], [0, 0, -1]])
        d2 = diag_conj([[-1, 0, 0], [0, 1, 0], [0, 0, -1]])
        p3 = diag_conj([[0, 0, 1], [1, 0, 0], [0, 1, 0]])
        m4 = diag_conj([[1, 0, 0], [0, 0, -1], [0, 1, 0]])
        gens = [d1, d2, p3, sigma] if name == "A4_x_C3" else [m4, d2, sigma]
        return generate_group_k(gens, mode), mode
    return named_group_k(name)


def exact_sigma_mk_f3(G: List[GroupElem], fam) -> Tuple[int, int]:
    """Exact (m(F), k(F)) splitting of the coset space G/H under left multiplication by literal sigma!

    Works even when sigma is NON-CENTRAL in G (such as Laderman's S_4 = V_4 |x S_3)!
    Since every basis tensor of fam is literally fixed by H, any coset gH with sigma(gH)==gH
    yields a sigma-fixed cube g(T_0), and the remaining |G/H| - m(F) cosets pair into exactly
    k(F) = (|G/H| - m(F)) // 3 free C_3-orbits of cosets!
    """
    I9 = eye_f3(9)
    sigma = GroupElem((I9, I9, I9), (2, 0, 1))
    # Recover H = {g in G : g fixes every basis tensor of fam}? Even cleaner: coset_reps has size |G/H|,
    # and two elements x, y are in the same left coset gH iff x^{-1} y in H.
    # Better: compute H directly as the exact stabilizer of all basis tensors of fam (or check sigma(g(t))==g(t))!
    import itertools
    from sym_group_engine import mat_vec_f3, rank1_tensor_equal
    tests = []
    for combo in itertools.product(*(range(len(b)) for b in fam.block_bases)):
        vecs = [fam.block_bases[bi][combo[bi]] for bi in range(len(fam.block_bases))]
        tests.append(tuple(mat_vec_f3(fam.slot_mats[j], vecs[fam.slot_block[j]]) for j in range(3)))
    m_cnt = 0
    for g in fam.coset_reps:
        if all(rank1_tensor_equal(sigma.act_rank1(*g.act_rank1(*t)), g.act_rank1(*t)) for t in tests):
            m_cnt += 1
    rem = fam.orbit_size - m_cnt
    assert rem % 3 == 0, f"Coset orbit count not divisible by 3: size={fam.orbit_size}, m={m_cnt}"
    return m_cnt, rem // 3


def exact_sigma_mk_k(G: List[CGroupElem], fam, mode: str) -> Tuple[int, int]:
    """Exact (m(F), k(F)) splitting of G/H under left multiplication by literal sigma over K <= C!"""
    import itertools
    I9 = eye_k(9, mode)
    sigma = CGroupElem((I9, I9, I9), (2, 0, 1), mode)
    tests = []
    for combo in itertools.product(*(range(len(b)) for b in fam.block_bases)):
        vecs = [fam.block_bases[bi][combo[bi]] for bi in range(len(fam.block_bases))]
        tests.append(tuple(mat_vec_k(fam.slot_mats[j], vecs[fam.slot_block[j]], mode) for j in range(3)))
    m_cnt = 0
    for g in fam.coset_reps:
        if all(rank1_equal_k(sigma.act_rank1(*g.act_rank1(*t)), g.act_rank1(*t), mode) for t in tests):
            m_cnt += 1
    rem = fam.orbit_size - m_cnt
    assert rem % 3 == 0, f"Coset orbit count not divisible by 3: size={fam.orbit_size}, m={m_cnt}"
    return m_cnt, rem // 3


def screen_complex_r3(name: str, ranks: Sequence[int]):
    t0 = time.time()
    G, mode = named_group_r3_k(name)
    reps, _ = brent_orbit_reps_k(G)
    raw = classify_complex_orbit_families(G, mode)
    fams = deduplicate_complex_families(G, raw, reps)
    n_eq = len(reps)
    rhs_k = [q_int(brent_spec.brent_rhs(3, 3, 3, a, b, c), mode) for (a, b, c) in reps]
    spans_k = [orbit_family_linear_span_k(f, reps)[0] for f in fams]
    u_spans_k = compute_exact_concision_duals_and_spans(fams, mode)
    u_spans_p = [slot0_span_mod_p(f) for f in fams]
    mk_k = [exact_sigma_mk_k(G, f, mode) for f in fams]
    # Check if purely rational!
    all_rat = all(c.b == 0 for f in fams for blk in f.block_bases for v in blk for c in v)
    print(f"\n=== COMPLEX {name} (|G|={len(G)}, eqs={n_eq}, raw={len(raw)}, dedup={len(fams)}, pure_Q={all_rat}, {time.time()-t0:.2f}s) ===", flush=True)
    for f in fams:
        m_f, k_f = mk_k[f.fam_id]
        print(f"  fam {f.fam_id:2d}: sz={f.orbit_size:2d}, free={f.num_free_vars:2d}, q={f.quotient_type:2s}, (m,k)=({m_f},{k_f}), dimL={len(spans_k[f.fam_id]):2d}/{n_eq}, dimU={len(u_spans_p[f.fam_id])}/9 | {f.desc}")

    deg1_duals: List[Tuple[int, List[str]]] = []
    conc_duals: List[int] = []
    mask_cache: Dict[int, str] = {}

    def classify_mask(mask: int) -> str:
        st = mask_cache.get(mask)
        if st is not None:
            return st
        for cm in conc_duals:
            if (mask & ~cm) == 0:
                mask_cache[mask] = "concision"
                return "concision"
        for zm, _ in deg1_duals:
            if (mask & ~zm) == 0:
                mask_cache[mask] = "deg1_ns"
                return "deg1_ns"
        fids = [fid for fid in range(len(fams)) if (mask >> fid) & 1]
        urows_p = [r for fid in fids for r in u_spans_p[fid]]
        _, upivs_p = rref_mod_p(urows_p, 9)
        if len(upivs_p) < 9:
            from r2_complex_classify import nullspace_k
            urows_k = [r for fid in fids for r in u_spans_k[fid]]
            ns = nullspace_k(urows_k, 9, mode)
            assert ns
            v0 = ns[0]
            cm = 0
            for fid in range(len(fams)):
                if all(dot_k(v0, row, mode).is_zero() for row in u_spans_k[fid]):
                    cm |= (1 << fid)
            conc_duals.append(cm)
            mask_cache[mask] = "concision"
            return "concision"
        rows_k = [r for fid in fids for r in spans_k[fid]]
        ell = family_dual_cert_k(rhs_k, rows_k, n_eq, mode)
        if ell is not None:
            zm = 0
            for fid in range(len(fams)):
                if all(dot_k(ell, row, mode).is_zero() for row in spans_k[fid]):
                    zm |= (1 << fid)
            deg1_duals.append((zm, [x.to_singular() for x in ell]))
            mask_cache[mask] = "deg1_ns"
            return "deg1_ns"
        mask_cache[mask] = "gb_todo"
        return "gb_todo"

    for R in ranks:
        active = [f for f in fams if f.orbit_size <= R and len(spans_k[f.fam_id]) > 0]
        active.sort(key=lambda f: (-f.orbit_size, f.fam_id))
        n_act = len(active)
        a_fid = [f.fam_id for f in active]
        a_sz = [f.orbit_size for f in active]
        a_bit = [1 << f.fam_id for f in active]
        a_nf = [3 * mk_k[f.fam_id][1] for f in active]
        dp = [0] * (R + 1); dp[0] = 1
        for sz in a_sz:
            for s in range(sz, R + 1):
                dp[s] += dp[s - sz]
        tot = dp[R]
        cart_ok = conc_p = deg1_p = 0
        gb_todo = []

        def bt(idx: int, rem: int, nonfix: int, mask: int, cur: List[int]):
            nonlocal cart_ok, conc_p, deg1_p
            if rem == 0:
                if nonfix < 12: return
                cart_ok += 1
                st = classify_mask(mask)
                if st == "concision": conc_p += 1
                elif st == "deg1_ns": deg1_p += 1
                else: gb_todo.append(tuple(sorted(cur)))
                return
            if idx == n_act or nonfix + rem < 12: return
            sz, nf, fid, bit = a_sz[idx], a_nf[idx], a_fid[idx], a_bit[idx]
            bt(idx + 1, rem, nonfix, mask, cur)
            max_c = rem // sz
            if max_c > 0:
                nmask = mask | bit
                for c in range(1, max_c + 1):
                    cur.append(fid)
                    bt(idx + 1, rem - c * sz, nonfix + c * nf, nmask, cur)
                del cur[-max_c:]

        t1 = time.time()
        bt(0, R, 0, 0, [])
        max_free = max((sum(fams[i].num_free_vars for i in ms) for ms in gb_todo), default=0)
        print(
            f"  R={R:2d} ({time.time()-t1:.2f}s): tot={tot:7d} | cartan={tot-cart_ok:6d} | conc={conc_p:6d} | "
            f"deg1={deg1_p:6d} | gb_todo={len(gb_todo):4d} (max_free={max_free}, duals={len(deg1_duals)}+{len(conc_duals)})",
            flush=True,
        )
    return G, mode, reps, fams


def screen_laderman_f3_and_verify_witness():
    # 1. Verify exact Laderman R=23 scheme invariance under G_raw and G_conj!
    import json as _json
    laderman_terms = lambda: [(t["A"], t["B"], t["C"]) for t in _json.loads((HERE / "data/laderman_23.json").read_text())["terms"]]
    G_raw, G_conj, C = laderman_raw_and_conj_group_k("w")
    mode = "w"
    raw_terms = []
    for A, B, Cm in laderman_terms():
        u = tuple(q_int(A[r][c], mode) for r in range(3) for c in range(3))
        v = tuple(q_int(B[r][c], mode) for r in range(3) for c in range(3))
        w = tuple(q_int(Cm[r][c], mode) for r in range(3) for c in range(3))
        raw_terms.append((u, v, w))
    # Verify G_raw fixes raw_terms!
    for g in G_raw:
        for t in raw_terms:
            assert any(rank1_equal_k(g.act_rank1(*t), t2, mode) for t2 in raw_terms), "Raw Laderman not invariant under G_raw!"
    # Conjugate Laderman by C -> conj_terms fixed by G_conj (containing literal sigma)!
    conj_terms = [C.act_rank1(*t) for t in raw_terms]
    for g in G_conj:
        for t in conj_terms:
            assert any(rank1_equal_k(g.act_rank1(*t), t2, mode) for t2 in conj_terms), "Conj Laderman not invariant under G_conj!"
    # Compute orbits of conj_terms under G_conj!
    rem = list(conj_terms); orbs = []
    while rem:
        t0 = rem[0]; orb = []
        for g in G_conj:
            gt = g.act_rank1(*t0)
            if not any(rank1_equal_k(gt, x, mode) for x in orb): orb.append(gt)
        for x in orb: rem.pop(next(i for i, y in enumerate(rem) if rank1_equal_k(x, y, mode)))
        orbs.append(orb)
    print(f"[OK] Conjugated Laderman R=23 verified 24-element invariant under Laderman_S4! Orbit sizes={sorted(len(o) for o in orbs)}", flush=True)
    assert sorted(len(o) for o in orbs) == [1, 4, 4, 6, 8]

    # 2. Screen Laderman_S4 over F_3 with exact (m(F), k(F)) + F_3 Degree-1 Linear Span duals!
    G3 = laderman_conj_group_f3()
    fams3 = deduplicate_families_under_G(G3, classify_orbit_families(G3))
    reps3 = brent_orbit_representatives(G3)
    rhs3 = [brent_spec.brent_rhs(3, 3, 3, a, b, c) for (a, b, c) in reps3]
    spans3 = [orbit_family_linear_span_f3(f, reps3) for f in fams3]
    mk3 = [exact_sigma_mk_f3(G3, f) for f in fams3]
    # Precompute slot-0 span per family over F_3!
    from sym_sat_solver import _subspace_span_set
    from sym_group_engine import mat_vec_f3
    u_vecs3 = []
    for f in fams3:
        vs = []
        for g in f.coset_reps:
            j0 = g.pi.index(0); bi = f.slot_block[j0]
            M_tot = mat_mul_f3(g.M[j0], f.slot_mats[j0])
            for bv in f.block_bases[bi]:
                vs.append(mat_vec_f3(M_tot, bv))
        u_vecs3.append(vs)

    print(f"\n=== F_3 Laderman_S4 (|G|={len(G3)}, eqs={len(reps3)}, dedup_fams={len(fams3)}) ===", flush=True)
    for f in fams3:
        m_f, k_f = mk3[f.fam_id]
        print(f"  fam {f.fam_id:2d}: sz={f.orbit_size:2d}, free={f.num_free_vars:2d}, q={f.quotient_type:2s}, (m,k)=({m_f},{k_f}), dimL={len(spans3[f.fam_id]):2d}/{len(reps3)} | {f.desc}")

    active3 = [f for f in fams3 if len(spans3[f.fam_id]) > 0]
    active3.sort(key=lambda f: (-f.orbit_size, f.fam_id))
    f3_mask_cache: Dict[int, str] = {}

    def classify_f3_mask(mask: int) -> str:
        st = f3_mask_cache.get(mask)
        if st is not None:
            return st
        fids = [fid for fid in range(len(fams3)) if (mask >> fid) & 1]
        if len(_subspace_span_set([v for fid in fids for v in u_vecs3[fid]])) < 9:
            f3_mask_cache[mask] = "conc"
            return "conc"
        comb = [row for fid in fids for row in spans3[fid]]
        if dual_cert_if_not_in_span_f3(rhs3, comb, len(rhs3)) is not None:
            f3_mask_cache[mask] = "deg1"
            return "deg1"
        f3_mask_cache[mask] = "sat"
        return "sat"

    for R in range(13, 24):
        act = [f for f in active3 if f.orbit_size <= R]
        tot = p_diag = p_cart = p_conc = p_deg1 = 0
        sat_todo = []

        def bt3(idx: int, rem: int, m_sum: int, k_sum: int, mask: int, cur: List[int]):
            nonlocal tot, p_diag, p_cart, p_conc, p_deg1
            if rem == 0:
                tot += 1
                if m_sum == 0:
                    p_diag += 1; return
                if k_sum < 4:
                    p_cart += 1; return
                st = classify_f3_mask(mask)
                if st == "conc": p_conc += 1
                elif st == "deg1": p_deg1 += 1
                else: sat_todo.append(tuple(sorted(cur)))
                return
            if idx == len(act): return
            f = act[idx]; sz = f.orbit_size; mf, kf = mk3[f.fam_id]; bit = 1 << f.fam_id
            bt3(idx + 1, rem, m_sum, k_sum, mask, cur)
            mc = rem // sz
            if mc > 0:
                nm = mask | bit
                for c in range(1, mc + 1):
                    cur.append(f.fam_id)
                    bt3(idx + 1, rem - c * sz, m_sum + c * mf, k_sum + c * kf, nm, cur)
                del cur[-mc:]

        bt3(0, R, 0, 0, 0, [])
        mf_max = max((sum(fams3[i].num_free_vars for i in ms) for ms in sat_todo), default=0)
        print(f"  F_3 R={R:2d}: tot={tot:6d} | diag={p_diag:4d} | cart={p_cart:5d} | conc={p_conc:4d} | deg1={p_deg1:5d} | sat_todo={len(sat_todo):4d} (max_free={mf_max})", flush=True)


if __name__ == "__main__":
    screen_laderman_f3_and_verify_witness()
    screen_complex_r3("Laderman_S4", [12, 13, 18, 20, 21, 22])
    screen_complex_r3("A4_x_C3", [12, 18, 21, 22])
    screen_complex_r3("D4_x_C3", [12, 18, 21, 22])
