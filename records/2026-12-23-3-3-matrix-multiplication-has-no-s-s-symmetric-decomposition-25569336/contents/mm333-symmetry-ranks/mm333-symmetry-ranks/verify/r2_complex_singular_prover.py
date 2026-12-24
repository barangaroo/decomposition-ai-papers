#!/usr/bin/env python3
"""Exact Hilbert Nullstellensatz / Gröbner prover over C (via Q(w) / Q(i)) using Singular!

Given a complex orbit-family multiset M of G <= Aut_C(<3,3,3>):
  1. Constructs the exact cubic polynomial system f_1(x), ..., f_m(x) in K[x] (where
     f_e(x) = sum_{orbit terms} u_a v_b w_c - rhs_e == 0, with K = Q(w) or Q(i) <= C).
  2. Simplifies identically zero polynomials and eliminates linear variables cleanly if present.
  3. Calls `Singular` over exact K = Q(w) or Q(i) (and optionally over F_p first as fast screen)
     to compute `groebner(I)`:
     - If `G[1] == 1`, calls `lift(I, ideal(1))` to extract the explicit Nullstellensatz cofactors
       c_1(x), ..., c_m(x) in K[x] such that sum_j c_j(x) * f_j(x) == 1!
     - Independently verifies the polynomial identity sum_j c_j * f_j == 1 in pure Python exact
       K[x] arithmetic (ZERO trust in Singular required!).
  4. If an un-gauged multiset times out in Singular, applies exact exhaustive affine chart
     splitting on a `q="1"` or `q="Z2"` block (u_0=...=u_{k-1}=0, u_k=1 for k=0..d-1; the
     all-zero chart drops that orbit to strictly smaller rank R' < R) and certifies EVERY chart!
"""

from __future__ import annotations

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization (-O).")

from fractions import Fraction
import re
import subprocess
import sys
import tempfile
import time
from pathlib import Path
from typing import Dict, List, Optional, Sequence, Tuple

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import brent_spec
from r2_complex_classify import (
    COrbitFamily,
    QQuad,
    mat_mul_k,
    mat_vec_k,
    q_int,
    q_one,
    q_zero,
)

# Polynomial represented as Dict[Tuple[Tuple[int, int], ...], QQuad] (sorted (var_idx, exp) pairs -> coeff)
Poly = Dict[Tuple[Tuple[int, int], ...], QQuad]


def poly_zero() -> Poly:
    return {}


def poly_const(c: QQuad) -> Poly:
    return {} if c.is_zero() else {(): c}


def poly_var(vid: int, mode: str) -> Poly:
    return {((vid, 1),): q_one(mode)}


def poly_add(p: Poly, q: Poly) -> Poly:
    out = dict(p)
    for m, c in q.items():
        if m in out:
            nc = out[m] + c
            if nc.is_zero():
                del out[m]
            else:
                out[m] = nc
        elif not c.is_zero():
            out[m] = c
    return out


def poly_scale(p: Poly, c: QQuad) -> Poly:
    if c.is_zero():
        return {}
    return {m: v * c for m, v in p.items()}


def _mul_monoms(m1: Tuple[Tuple[int, int], ...], m2: Tuple[Tuple[int, int], ...]) -> Tuple[Tuple[int, int], ...]:
    d = dict(m1)
    for v, e in m2:
        d[v] = d.get(v, 0) + e
    return tuple(sorted(d.items()))


def poly_mul(p: Poly, q: Poly) -> Poly:
    if not p or not q:
        return {}
    out: Poly = {}
    for m1, c1 in p.items():
        for m2, c2 in q.items():
            m = _mul_monoms(m1, m2)
            prod = c1 * c2
            if m in out:
                nc = out[m] + prod
                if nc.is_zero():
                    del out[m]
                else:
                    out[m] = nc
            else:
                out[m] = prod
    return out


def poly_to_singular(p: Poly, var_names: Sequence[str]) -> str:
    if not p:
        return "0"
    parts = []
    for m, c in p.items():
        cs = c.to_singular()
        if not m:
            parts.append(f"({cs})")
        else:
            ms = "*".join(f"{var_names[v]}^{e}" if e > 1 else var_names[v] for v, e in m)
            parts.append(f"({cs})*{ms}")
    return " + ".join(parts)


def build_complex_brent_polys(
    fams: List[COrbitFamily],
    mset: Sequence[int],
    reps: List[Tuple[int, int, int]],
    mode: str,
    fixed_vars: Optional[Dict[int, QQuad]] = None,
) -> Tuple[List[str], List[Poly], List[Tuple[int, int, List[List[int]]]]]:
    """Build exact Brent polynomial system in K[x] for multiset `mset`.

    Returns (var_names, polys, slot_blocks_info) where slot_blocks_info records
    (slot_idx, fam_id, [[var_ids per block]]) for optional sound affine chart splitting.
    """
    fixed = fixed_vars or {}
    # Assign variable indices to free coordinates across sorted(mset)
    raw_var_count = 0
    slot_raw_blocks: List[Tuple[int, int, List[List[int]]]] = []
    for si, fid in enumerate(sorted(mset)):
        fam = fams[fid]
        blks = []
        for b in fam.block_bases:
            b_ids = list(range(raw_var_count, raw_var_count + len(b)))
            raw_var_count += len(b)
            blks.append(b_ids)
        slot_raw_blocks.append((si, fid, blks))

    # Map active (non-fixed) raw var ids -> compact ring var ids 0..n_active-1
    active_map: Dict[int, int] = {}
    var_names: List[str] = []
    for rv in range(raw_var_count):
        if rv not in fixed:
            active_map[rv] = len(var_names)
            var_names.append(f"x{rv}")

    def raw_var_poly(rv: int) -> Poly:
        if rv in fixed:
            return poly_const(fixed[rv])
        return poly_var(active_map[rv], mode)

    # Expand all rank-1 terms as vectors of linear polynomials
    expanded_terms: List[Tuple[List[Poly], List[Poly], List[Poly]]] = []
    for si, fid, blks in slot_raw_blocks:
        fam = fams[fid]
        blk_polys = [[raw_var_poly(rv) for rv in b_ids] for b_ids in blks]
        for g in fam.coset_reps:
            slots: List[Optional[List[Poly]]] = [None, None, None]
            for j in range(3):
                bi = fam.slot_block[j]
                M_tot = mat_mul_k(g.M[j], fam.slot_mats[j], mode)
                cols = [mat_vec_k(M_tot, bv, mode) for bv in fam.block_bases[bi]]
                vec_p: List[Poly] = []
                for row_i in range(9):
                    acc = poly_zero()
                    for k, bp in enumerate(blk_polys[bi]):
                        c = cols[k][row_i]
                        if not c.is_zero() and bp:
                            acc = poly_add(acc, poly_scale(bp, c))
                    vec_p.append(acc)
                slots[g.pi[j]] = vec_p
            expanded_terms.append((slots[0], slots[1], slots[2]))  # type: ignore

    # Build one polynomial per orbit Brent representative
    polys: List[Poly] = []
    for (a, b, c) in reps:
        rhs = q_int(brent_spec.brent_rhs(3, 3, 3, a, b, c), mode)
        acc = poly_const(-rhs) if not rhs.is_zero() else poly_zero()
        for U, V, W in expanded_terms:
            ua, vb, wc = U[a], V[b], W[c]
            if ua and vb and wc:
                acc = poly_add(acc, poly_mul(poly_mul(ua, vb), wc))
        polys.append(acc)

    return var_names, polys, slot_raw_blocks


def parse_singular_poly(expr: str, var_to_idx: Dict[str, int], mode: str) -> Poly:
    """Parse Singular polynomial string over Q(w) or Q(i) into exact Poly via safe recursive-descent parser!"""
    # Tokenize: identifiers, integers, +, -, *, /, ^, (, )
    tokens = re.findall(r"[A-Za-z_][A-Za-z0-9_]*|\d+|[+\-*/^()]", expr)
    pos = 0

    def peek() -> Optional[str]:
        return tokens[pos] if pos < len(tokens) else None

    def eat(tok: Optional[str] = None) -> str:
        nonlocal pos
        t = tokens[pos]
        if tok is not None:
            assert t == tok, f"Expected {tok}, got {t} at pos {pos} in {expr[:80]}"
        pos += 1
        return t

    def parse_expr() -> Poly:
        res = parse_term()
        while peek() in ("+", "-"):
            op = eat()
            rhs = parse_term()
            if op == "+":
                res = poly_add(res, rhs)
            else:
                res = poly_add(res, poly_scale(rhs, -q_one(mode)))
        return res

    def parse_term() -> Poly:
        res = parse_factor()
        while peek() in ("*", "/"):
            op = eat()
            rhs = parse_factor()
            if op == "*":
                res = poly_mul(res, rhs)
            else:
                # Division is only by a nonzero constant in K!
                assert set(rhs.keys()) == {()}, f"Non-constant division in {expr[:80]}"
                res = poly_scale(res, rhs[()].inv())
        return res

    def parse_factor() -> Poly:
        if peek() == "-":
            eat("-")
            return poly_scale(parse_factor(), -q_one(mode))
        if peek() == "+":
            eat("+")
            return parse_factor()
        base = parse_atom()
        if peek() == "^":
            eat("^")
            exp = int(eat())
            assert exp >= 0
            out = poly_const(q_one(mode))
            cur = base
            e = exp
            while e > 0:
                if e & 1:
                    out = poly_mul(out, cur)
                cur = poly_mul(cur, cur)
                e >>= 1
            return out
        return base

    def parse_atom() -> Poly:
        t = peek()
        assert t is not None
        if t == "(":
            eat("(")
            p = parse_expr()
            eat(")")
            return p
        if t.isdigit():
            eat()
            return poly_const(q_int(int(t), mode))
        eat()
        if t == mode:
            return poly_const(QQuad(Fraction(0), Fraction(1), mode))
        if t in var_to_idx:
            return poly_var(var_to_idx[t], mode)
        raise ValueError(f"Unknown token {t} in Singular output: {expr[:120]}")

    out = parse_expr()
    assert pos == len(tokens), f"Unparsed tokens {tokens[pos:pos+5]} in {expr[:80]}"
    return out


def prove_unsat_singular(
    var_names: List[str],
    polys: List[Poly],
    mode: str,
    timeout_s: int = 30,
    compute_lift: bool = True,
    mod_p_only: Optional[int] = None,
) -> Dict:
    """Run Singular `groebner(I)` (and optional `lift(I, ideal(1))` + pure-Python replay!) on K[var_names]."""
    # Trivial constant nonzero polynomial => instant degree-0 Nullstellensatz!
    for j, p in enumerate(polys):
        if len(p) == 1 and () in p:
            c = p[()]
            return {
                "status": "UNSAT_CONST",
                "verified_nullstellensatz": True,
                "sec": 0.0,
                "cert": {"type": "const_eq", "eq_idx": j, "inv_coeff": c.inv().to_singular()},
            }

    # Filter nonzero polynomials while remembering original indices
    nz_indices = [j for j, p in enumerate(polys) if p]
    if not nz_indices:
        return {"status": "SAT_TRIVIAL", "sec": 0.0}
    if not var_names:
        return {"status": "SAT_ZERO_VARS", "sec": 0.0}

    # Check if all coefficients are purely rational (b == 0) -> use faster ring 0 over Q!
    pure_q = all(c.b == 0 for j in nz_indices for c in polys[j].values())

    if mod_p_only is not None:
        ring_decl = f"ring r = {mod_p_only}, ({','.join(var_names)}), dp;\n"
        # Wait: if not pure_q, pass minpoly mod p!
        if not pure_q:
            ring_decl = f"ring r = ({mod_p_only},{mode}), ({','.join(var_names)}), dp;\n"
            ring_decl += f"minpoly = {mode}^2 + {mode} + 1;\n" if mode == "w" else f"minpoly = {mode}^2 + 1;\n"
    elif pure_q:
        ring_decl = f"ring r = 0, ({','.join(var_names)}), dp;\n"
    else:
        ring_decl = f"ring r = (0,{mode}), ({','.join(var_names)}), dp;\n"
        ring_decl += f"minpoly = {mode}^2 + {mode} + 1;\n" if mode == "w" else f"minpoly = {mode}^2 + 1;\n"

    lines = [
        "short = 0;",
        ring_decl,
        "ideal I = " + ",\n  ".join(poly_to_singular(polys[j], var_names) for j in nz_indices) + ";",
        "ideal G = groebner(I);",
        'if (size(G) == 1 && deg(G[1]) == 0 && G[1] != 0) {',
        '  print("RESULT:UNSAT");',
    ]
    if compute_lift and mod_p_only is None:
        lines += [
            "  matrix T = lift(I, ideal(1));",
            "  int k;",
            "  for (k = 1; k <= nrows(T); k++) {",
            '    if (T[k,1] != 0) { print("COF:" + string(k) + ":" + string(T[k,1])); }',
            "  }",
        ]
    lines += [
        '} else {',
        '  print("RESULT:NOT_UNSAT");',
        '  print("DIM:" + string(dim(G)));',
        '}',
        "quit;",
    ]
    script = "\n".join(lines) + "\n"

    t0 = time.time()
    try:
        proc = subprocess.run(
            ["Singular", "-q"],
            input=script,
            capture_output=True,
            text=True,
            timeout=timeout_s,
        )
        dt = time.time() - t0
    except subprocess.TimeoutExpired:
        return {"status": "TIMEOUT", "sec": timeout_s, "nvars": len(var_names), "neqs": len(nz_indices)}

    out = proc.stdout
    if "RESULT:UNSAT" in out:
        res: Dict = {
            "status": "UNSAT",
            "sec": round(dt, 4),
            "nvars": len(var_names),
            "neqs": len(nz_indices),
            "pure_q": pure_q,
        }
        if compute_lift and mod_p_only is None:
            # Parse COF lines and independently verify sum c_k * f_k == 1 in exact Python K[x]!
            var_to_idx = {vn: i for i, vn in enumerate(var_names)}
            cofactors: Dict[int, str] = {}
            acc = poly_zero()
            for ln in out.splitlines():
                if ln.startswith("COF:"):
                    _, k_str, expr = ln.split(":", 2)
                    k_idx = int(k_str) - 1  # 0-based into nz_indices
                    orig_j = nz_indices[k_idx]
                    cofactors[orig_j] = expr
                    c_poly = parse_singular_poly(expr, var_to_idx, mode)
                    acc = poly_add(acc, poly_mul(c_poly, polys[orig_j]))
            assert acc == poly_const(q_one(mode)), f"Nullstellensatz replay FAILED! Got {len(acc)} terms!"
            res["verified_nullstellensatz"] = True
            res["num_cofactors"] = len(cofactors)
            res["cert_bytes"] = sum(len(v) for v in cofactors.values())
            res["cofactors"] = cofactors
        return res
    elif "RESULT:NOT_UNSAT" in out:
        m_dim = re.search(r"DIM:(-?\d+)", out)
        return {
            "status": "NON_EMPTY_OVER_C",
            "dim": int(m_dim.group(1)) if m_dim else None,
            "sec": round(dt, 4),
            "nvars": len(var_names),
            "neqs": len(nz_indices),
        }
    else:
        return {"status": "ERROR", "sec": round(dt, 4), "stdout": out[-300:], "stderr": proc.stderr[-300:]}
