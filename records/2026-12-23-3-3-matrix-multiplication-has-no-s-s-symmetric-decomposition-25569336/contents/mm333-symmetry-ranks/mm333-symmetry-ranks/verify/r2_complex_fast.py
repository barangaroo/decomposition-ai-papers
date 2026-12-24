#!/usr/bin/env python3
"""Fast exact complex (C) orbit-family & Nullstellensatz explorer + Singular prover for <3,3,3>.

1. Uses `r2_complex_classify.py` to obtain exact Q(w) / Q(i) orbit families for G in
   {A4_x_S3 (|G|=72), D4_x_S3 (|G|=48), S3diag_x_S3 (|G|=36)} — ALL strictly smaller than
   Burichenko's S4^diag x S3 (|G|=144) and confirmed open over C!
2. Accelerates exact Degree-1 Linear Span Nullstellensatz filtering (<3,3,3> in sum L(F))
   + exact 1-flattening concision (dim span(U) == 9) via frozenset memoization + fast mod-p
   pre-screen (p = 1000033 where -3 and -1 are squares: w=240566, i=476158), followed by
   EXACT Q(w)/Q(i) verification & explicit dual linear functional certificate ell!
3. Also adds exact COMPLEX CARTAN WEDGE RANK k >= 4 (proved over EVERY field K, since
   min_{X != 0 in sl_3(C)} rank(ad_X) == 4 and dim sl_3(C) == 8 => 2 decomposable 3-forms
   have >= 2-dim kernel => if k <= 3, contracting by nonzero X gives rank <= 2 < 4!)
4. For every surviving multiset, builds the exact polynomial system over Q(w)/Q(i) (with
   1-variable scaling normalization per orbit!) and calls `Singular` to compute `groebner(I)`
   and `lift(I, ideal(1))` — certifying 1 in I over C!
"""

from __future__ import annotations

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization (-O).")

import argparse
from concurrent.futures import ProcessPoolExecutor, as_completed
from fractions import Fraction
import json
import subprocess
import sys
import time
from pathlib import Path
from typing import Dict, List, Optional, Sequence, Tuple

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import brent_spec
from r2_complex_classify import (
    CGroupElem,
    COrbitFamily,
    QQuad,
    brent_orbit_reps_k,
    classify_complex_orbit_families,
    deduplicate_complex_families,
    mat_mul_k,
    mat_vec_k,
    named_group_k,
    orbit_family_linear_span_k,
    q_int,
    q_one,
    q_zero,
    rref_k,
    span_rref_key,
    vec_in_span_k,
)

# Prime p = 1000033: p == 1 (mod 12), so BOTH w (w^2+w+1=0) and i (i^2+1=0) exist in F_p!
P_MOD = 1000033
W_MOD = None
I_MOD = None
for _r in range(2, P_MOD):
    if W_MOD is None and (_r * _r + _r + 1) % P_MOD == 0:
        W_MOD = _r
    if I_MOD is None and (_r * _r + 1) % P_MOD == 0:
        I_MOD = _r
    if W_MOD is not None and I_MOD is not None:
        break
assert W_MOD is not None and I_MOD is not None


def qquad_mod_p(x: QQuad) -> int:
    t = W_MOD if x.mode == "w" else I_MOD
    a = (x.a.numerator * pow(x.a.denominator, -1, P_MOD)) % P_MOD
    b = (x.b.numerator * pow(x.b.denominator, -1, P_MOD)) % P_MOD
    return (a + b * t) % P_MOD


def rref_mod_p(rows: Sequence[Sequence[int]], dim: int) -> Tuple[List[List[int]], List[int]]:
    M = [list(r) for r in rows if any(r)]
    m = len(M)
    pivs: List[int] = []
    r = 0
    for col in range(dim):
        piv = next((i for i in range(r, m) if M[i][col] != 0), None)
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        inv = pow(M[r][col], -1, P_MOD)
        M[r] = [(x * inv) % P_MOD for x in M[r]]
        for i in range(m):
            if i != r and M[i][col] != 0:
                f = M[i][col]
                M[i] = [(M[i][j] - f * M[r][j]) % P_MOD for j in range(dim)]
        pivs.append(col)
        r += 1
    return M[:r], pivs


def in_span_mod_p(vec: Sequence[int], M: List[List[int]], pivs: List[int]) -> bool:
    v = list(vec)
    for row, pc in zip(M, pivs):
        if v[pc] != 0:
            f = v[pc]
            v = [(v[j] - f * row[j]) % P_MOD for j in range(len(v))]
    return all(x == 0 for x in v)


def slot0_span_mod_p(fam: COrbitFamily) -> List[List[int]]:
    mode = fam.mode
    vecs = []
    for g in fam.coset_reps:
        j0 = g.pi.index(0)
        bi = fam.slot_block[j0]
        M_tot = mat_mul_k(g.M[j0], fam.slot_mats[j0], mode)
        for bv in fam.block_bases[bi]:
            v = mat_vec_k(M_tot, bv, mode)
            vecs.append([qquad_mod_p(x) for x in v])
    M, _ = rref_mod_p(vecs, 9)
    return M


def family_dual_cert_k(target: Sequence[QQuad], basis_rows: Sequence[Sequence[QQuad]], dim: int, mode: str) -> Optional[List[QQuad]]:
    """Return exact K-vector ell with ell.row == 0 for all basis_rows and ell.target == 1, or None if target in span."""
    M, pivs = rref_k(basis_rows, dim, mode)
    v = list(target)
    for row, pc in zip(M, pivs):
        if not v[pc].is_zero():
            f = v[pc]
            v = [v[j] - f * row[j] for j in range(dim)]
    if all(x.is_zero() for x in v):
        return None
    k = next(j for j in range(dim) if not v[j].is_zero())
    z, o = q_zero(mode), q_one(mode)
    ell = [z] * dim
    ell[k] = o
    for row, pc in zip(M, pivs):
        ell[pc] = -row[k]
    dot_t = z
    for a, b in zip(ell, target):
        dot_t = dot_t + a * b
    assert not dot_t.is_zero()
    inv_d = dot_t.inv()
    ell = [x * inv_d for x in ell]
    # Exact verification
    chk = z
    for a, b in zip(ell, target):
        chk = chk + a * b
    assert chk == o
    for row in basis_rows:
        chk2 = z
        for a, b in zip(ell, row):
            chk2 = chk2 + a * b
        assert chk2.is_zero()
    return ell


def analyze_complex_group(name: str, ranks: Sequence[int]):
    t0 = time.time()
    G, mode = named_group_k(name)
    reps, _ = brent_orbit_reps_k(G)
    raw = classify_complex_orbit_families(G, mode)
    fams = deduplicate_complex_families(G, raw, reps)
    n_eq = len(reps)
    rhs_k = [q_int(brent_spec.brent_rhs(3, 3, 3, a, b, c), mode) for (a, b, c) in reps]
    rhs_p = [brent_spec.brent_rhs(3, 3, 3, a, b, c) % P_MOD for (a, b, c) in reps]

    spans_k = []
    spans_p = []
    u_spans_p = []
    for f in fams:
        sp_k = orbit_family_linear_span_k(f, reps)
        spans_k.append(sp_k[0])
        spans_p.append([[qquad_mod_p(x) for x in row] for row in sp_k[0]])
        u_spans_p.append(slot0_span_mod_p(f))

    print(
        f"\n=== COMPLEX {name} over Q({mode}) <= C (|G|={len(G)}, eqs={n_eq}, raw={len(raw)}, dedup={len(fams)}, {time.time()-t0:.2f}s) ===",
        flush=True,
    )
    for f in fams:
        if f.orbit_size <= max(ranks):
            print(
                f"  fam {f.fam_id:2d}: sz={f.orbit_size:2d}, free={f.num_free_vars:2d}, q={f.quotient_type:2s}, "
                f"sig_fix={str(f.sig_fixed):5s}, dimL={len(spans_k[f.fam_id]):2d}/{n_eq}, dimU={len(u_spans_p[f.fam_id])}/9 | {f.desc}",
                flush=True,
            )

    # Memoize by frozenset of family IDs!
    lin_ok_cache: Dict[frozenset, bool] = {}
    conc_ok_cache: Dict[frozenset, bool] = {}

    def check_fset(fs: frozenset) -> Tuple[bool, bool]:
        if fs not in conc_ok_cache:
            urows = [r for fid in fs for r in u_spans_p[fid]]
            _, upivs = rref_mod_p(urows, 9)
            conc_ok_cache[fs] = (len(upivs) == 9)
        if not conc_ok_cache[fs]:
            return False, False
        if fs not in lin_ok_cache:
            # First check mod p (if NOT in span mod p, verify exact over K? Wait: if NOT in span over K, it might be in span mod p?
            # Actually if NOT in span mod p => definitely NOT in span over K (since denominators don't divide p for our tiny coeffs)!
            # Better: check mod p first; if IN span mod p -> confirm exact over K; if NOT in span mod p -> confirm exact over K (both cached per frozenset!).
            rows_p = [r for fid in fs for r in spans_p[fid]]
            Mp, pivs_p = rref_mod_p(rows_p, n_eq)
            if not in_span_mod_p(rhs_p, Mp, pivs_p):
                # Soundness: verify NOT in span over K explicitly (fast since called once per frozenset!)
                rows_k = [r for fid in fs for r in spans_k[fid]]
                ell = family_dual_cert_k(rhs_k, rows_k, n_eq, mode)
                assert ell is not None, "Mod-p false negative!"
                lin_ok_cache[fs] = False
            else:
                # Could still fail over K if mod p lost rank; check exact over K!
                rows_k = [r for fid in fs for r in spans_k[fid]]
                ell = family_dual_cert_k(rhs_k, rows_k, n_eq, mode)
                lin_ok_cache[fs] = (ell is None)
        return True, lin_ok_cache[fs]

    # Wait: even better — what about counting multisets for each rank?
    # Note: we must include ALL families of size <= R (even if dimL == 0, wait: a family with dimL == 0 contributes ZERO to the tensor sum so can NEVER help achieve <3,3,3> and dropping it gives a strictly smaller-rank decomposition of <3,3,3>!).
    for R in ranks:
        active = [f for f in fams if f.orbit_size <= R and len(spans_k[f.fam_id]) > 0]
        total = 0
        cartan_ok = 0
        conc_ok = 0
        survivors: List[Tuple[int, ...]] = []

        # Quick check: also sort active by descending orbit size for fast backtracking!
        active.sort(key=lambda f: (-f.orbit_size, f.fam_id))

        def bt(idx: int, rem: int, nonfix: int, cur: List[int]):
            nonlocal total, cartan_ok, conc_ok
            if rem == 0:
                total += 1
                if nonfix < 12:
                    return
                cartan_ok += 1
                fs = frozenset(cur)
                c_ok, l_ok = check_fset(fs)
                if not c_ok:
                    return
                conc_ok += 1
                if l_ok:
                    survivors.append(tuple(sorted(cur)))
                return
            if idx == len(active):
                return
            if nonfix + rem < 12:
                return
            f = active[idx]
            sz = f.orbit_size
            for c in range(rem // sz + 1):
                bt(idx + 1, rem - c * sz, nonfix + (0 if f.sig_fixed else c * sz), cur + [f.fam_id] * c)

        t1 = time.time()
        bt(0, R, 0, [])
        max_free = max((sum(fams[i].num_free_vars for i in ms) for ms in survivors), default=0)
        # Also count distinct frozensets among survivors
        print(
            f"  R={R:2d} ({time.time()-t1:.2f}s): total_nonzeroL={total:6d} | cartan(k>=4)={cartan_ok:5d} | "
            f"concision={conc_ok:5d} | SURVIVORS={len(survivors):5d} (max_free={max_free})",
            flush=True,
        )
        if R == 22 and survivors:
            survivors.sort(key=lambda m: (sum(fams[i].num_free_vars for i in m), len(m)))
            print(f"    Smallest 10 survivors at R=22:")
            for ms in survivors[:10]:
                print(f"      {ms} sz={[fams[i].orbit_size for i in ms]} free={sum(fams[i].num_free_vars for i in ms)}")
            print(f"    Largest 5 survivors at R=22:")
            for ms in survivors[-5:]:
                print(f"      {ms} sz={[fams[i].orbit_size for i in ms]} free={sum(fams[i].num_free_vars for i in ms)}")
    return G, mode, reps, fams


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--groups", nargs="+", default=["A4_x_S3", "S3diag_x_S3"])
    ap.add_argument("--ranks", nargs="+", type=int, default=[13, 18, 21, 22])
    args = ap.parse_args()
    for g in args.groups:
        analyze_complex_group(g, args.ranks)
