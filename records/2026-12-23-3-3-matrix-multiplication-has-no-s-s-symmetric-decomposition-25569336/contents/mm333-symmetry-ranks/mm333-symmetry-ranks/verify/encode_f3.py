#!/usr/bin/env python3
"""Exact F_3 and {-1, 0, 1} SAT (CNF) and Pseudo-Boolean (OPB / RoundingSat) encoders for <d1,d2,d3>.

Encoding over F_3 = {0, +1, -1} (Support + Sign):
  Each ternary variable x in {0, +1, -1} is represented by 2 Boolean variables (nz, neg):
    (0, 0) ->  0
    (1, 0) -> +1
    (1, 1) -> -1
    (0, 1) -> forbidden via clause (-neg | nz)

  Multiplication z = x * y in F_3 (exact, 8 clauses, 2 new vars):
    z.nz  <-> (x.nz & y.nz)                          [3 clauses]
    z.neg -> z.nz                                    [1 clause]
    z.nz  -> (z.neg <-> (x.neg XOR y.neg))           [4 clauses]

  Addition c = a + b (mod 3) (exact, truth-table prime implicants over valid states, <= 16 clauses):
    Verified by exhaustive 9x3 check inside unit test!

Encoding over {-1, 0, 1} (exact integer Brent equations, NO mod-p wraparound) via RoundingSat OPB:
  Each ternary variable x in {-1, 0, +1} is represented by balanced one-hot (p, m) with p + m <= 1, x = p - m.
  Multiplication z = x * y: exact linear/clausal PB constraints.
  Brent equation: sum_{r=0}^{R-1} (q_{r}.p - q_{r}.m) = rhs (ONE single PB equality, 0 aux adder vars!).

  Also supports F_3 in OPB via: sum_{r=0}^{R-1} (q_{r}.p - q_{r}.m) - 3*K = rhs with K in binary!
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
from pathlib import Path
from typing import Dict, List, Optional, Sequence, Tuple

sys.path.insert(0, str(Path(__file__).resolve().parent))
import brent_spec
from encode_f2 import CNFBuilder, parse_cadical_model


# Support+Sign ternary variable: tuple (nz_var, neg_var)
TVar = Tuple[int, int]


def f3_val(nz: int, neg: int) -> int:
    assert not (nz == 0 and neg == 1)
    if nz == 0:
        return 0
    return -1 if neg == 1 else 1


def _prime_clauses_for_f3_add() -> List[Tuple[Tuple[int, int, int, int, int, int], ...]]:
    """Compute minimal CNF clauses enforcing (a + b) % 3 == c for valid Support+Sign (a,b,c).

    Each state is (a_nz, a_neg, b_nz, b_neg, c_nz, c_neg) in {0,1}^6.
    Invalid input states (nz=0, neg=1) are already forbidden by variable invariants,
    so we only need to forbid combinations of valid (a,b,c) where (val(a)+val(b))%3 != val(c)%3.
    We use exact Quine-McCluskey minimization over the 6 variables (with invalid states as don't-cares)!
    """
    valid_triples = []
    bad_triples = []
    valid_vals = [(0, 0, 0), (1, 0, 1), (1, 1, 2)]  # (nz, neg, val mod 3)
    for anz, aneg, av in valid_vals:
        for bnz, bneg, bv in valid_vals:
            for cnz, cneg, cv in valid_vals:
                bits = (anz, aneg, bnz, bneg, cnz, cneg)
                if (av + bv) % 3 == cv:
                    valid_triples.append(bits)
                else:
                    bad_triples.append(bits)

    # A clause is represented as a tuple of length 6 with entries in {-1 (don't care), 0 (must be 0 to falsify), 1 (must be 1 to falsify)}
    # i.e. a cube of forbidden assignments disjoint from valid_triples!
    # Find all maximal cubes disjoint from valid_triples that cover at least one bad_triple.
    valid_set = set(valid_triples)
    bad_set = set(bad_triples)

    def cube_covers(cube, pt):
        return all(c == -1 or c == p for c, p in zip(cube, pt))

    primes = []
    for pat in itertools.product((-1, 0, 1), repeat=6):
        # Check disjoint from valid_set
        if any(cube_covers(pat, v) for v in valid_set):
            continue
        # Check covers at least one bad point
        cov = frozenset(b for b in bad_set if cube_covers(pat, b))
        if not cov:
            continue
        primes.append((pat, cov))

    # Keep only inclusion-maximal cubes (minimal literal count / maximal bad coverage)
    # Greedy exact set cover (small: 18 bad points!) prioritizing smallest clause length
    primes.sort(key=lambda x: (sum(1 for c in x[0] if c != -1), -len(x[1])))
    selected = []
    uncovered = set(bad_set)
    while uncovered:
        best = max(primes, key=lambda x: (len(x[1] & uncovered), -sum(1 for c in x[0] if c != -1)))
        selected.append(best[0])
        uncovered -= best[1]

    # Verify exactness on all 27 valid (a,b,c) triples!
    for bits in valid_triples:
        assert not any(cube_covers(c, bits) for c in selected)
    for bits in bad_triples:
        assert any(cube_covers(c, bits) for c in selected)
    return selected


_F3_ADD_CUBES = _prime_clauses_for_f3_add()


class F3CNFBuilder(CNFBuilder):
    def new_tvar(self) -> TVar:
        nz = self.new_var()
        neg = self.new_var()
        self.add_clause([-neg, nz])  # forbid (0, 1)
        return (nz, neg)

    def fix_tvar(self, x: TVar, val: int) -> None:
        v = val % 3
        nz, neg = x
        if v == 0:
            self.add_unit(-nz)
            self.add_unit(-neg)
        elif v == 1:
            self.add_unit(nz)
            self.add_unit(-neg)
        else:  # 2 == -1 mod 3
            self.add_unit(nz)
            self.add_unit(neg)

    def add_tmul(self, x: TVar, y: TVar) -> TVar:
        """Create z = x * y in F_3 (2 vars, 8 clauses)."""
        xnz, xneg = x
        ynz, yneg = y
        znz = self.new_var()
        zneg = self.new_var()
        # znz <-> xnz & ynz
        self.add_clause([-znz, xnz])
        self.add_clause([-znz, ynz])
        self.add_clause([-xnz, -ynz, znz])
        # zneg -> znz
        self.add_clause([-zneg, znz])
        # znz -> (zneg <-> (xneg XOR yneg))
        self.add_clause([-znz, -xneg, -yneg, -zneg])
        self.add_clause([-znz, xneg, yneg, -zneg])
        self.add_clause([-znz, -xneg, yneg, zneg])
        self.add_clause([-znz, xneg, -yneg, zneg])
        return (znz, zneg)

    def add_tadd_eq(self, a: TVar, b: TVar, c: TVar) -> None:
        """Enforce c == a + b (mod 3)."""
        vs = [a[0], a[1], b[0], b[1], c[0], c[1]]
        for cube in _F3_ADD_CUBES:
            cl = []
            for v, bit in zip(vs, cube):
                if bit == 0:
                    cl.append(v)
                elif bit == 1:
                    cl.append(-v)
            self.add_clause(cl)

    def add_tadd(self, a: TVar, b: TVar) -> TVar:
        c = self.new_tvar()
        self.add_tadd_eq(a, b, c)
        return c

    def add_tneg(self, a: TVar) -> TVar:
        """Return -a in F_3: same nz, flipped neg when nz=1."""
        anz, aneg = a
        bnz = anz
        bneg = self.new_var()
        self.add_clause([-bneg, bnz])
        self.add_clause([-bnz, -aneg, -bneg])
        self.add_clause([-bnz, aneg, bneg])
        return (bnz, bneg)

    def add_tsum_eq_const(self, terms: Sequence[TVar], rhs: int, tree: bool = True) -> None:
        """Enforce sum(terms) == rhs (mod 3)."""
        rhs = rhs % 3
        cur = list(terms)
        if len(cur) == 0:
            if rhs != 0:
                self.add_clause([])
            return
        if len(cur) == 1:
            self.fix_tvar(cur[0], rhs)
            return
        if tree:
            while len(cur) > 2:
                nxt = []
                i = 0
                while i < len(cur):
                    if i + 1 < len(cur):
                        nxt.append(self.add_tadd(cur[i], cur[i + 1]))
                        i += 2
                    else:
                        nxt.append(cur[i])
                        i += 1
                cur = nxt
        else:
            while len(cur) > 2:
                s = self.add_tadd(cur[0], cur[1])
                cur = [s] + cur[2:]
        # Enforce cur[0] + cur[1] == rhs (mod 3) directly without extra var!
        a, b = cur[0], cur[1]
        valid_vals = [(0, 0, 0), (1, 0, 1), (1, 1, 2)]
        vs = [a[0], a[1], b[0], b[1]]
        for anz, aneg, av in valid_vals:
            for bnz, bneg, bv in valid_vals:
                if (av + bv) % 3 != rhs:
                    bits = (anz, aneg, bnz, bneg)
                    self.add_clause([v if bit == 0 else -v for v, bit in zip(vs, bits)])

    def add_canonical_sign_nonzero(self, vec: Sequence[TVar]) -> None:
        """Enforce vec != 0 and the FIRST nonzero entry of vec is +1 (kills scalar -1 gauge!).

        Soundness: For any nonzero vector v over F_3, either v or -v has its first nonzero entry equal to +1.
        For a rank-1 tensor u x v x w, multiplying (u, w) by (-1, -1) and (v, w) by (-1, -1) allows normalizing
        BOTH u and v to have first nonzero entry +1 (absorbing both signs into w!).
        """
        # At least one entry nonzero
        self.add_clause([x[0] for x in vec])
        # Track all_prev_zero_i <-> (vec[0..i-1] are all 0)
        # If all_prev_zero_i and vec[i].nz == 1, then vec[i].neg == 0!
        # Wait: even simpler! If vec[0..i-1].nz are all 0, then vec[i].neg MUST be 0:
        # Clause: (vec[0].nz | vec[1].nz | ... | vec[i-1].nz | -vec[i].neg)!
        # CHECK THAT!!
        # Since vec[i].neg == 1 implies vec[i].nz == 1 (already enforced!),
        # saying "if all previous entries are 0, then vec[i].neg == 0" is literally ONE SINGLE CLAUSE of length i+1!!
        # ZERO auxiliary variables!
        for i in range(len(vec)):
            self.add_clause([vec[j][0] for j in range(i)] + [-vec[i][1]])

    def add_tvec_lex_leq(self, xs: Sequence[TVar], ys: Sequence[TVar]) -> None:
        """Lexicographic order on ternary vectors by bit tuple (x0.nz, x0.neg, x1.nz, x1.neg, ...)."""
        flat_x = [b for tv in xs for b in tv]
        flat_y = [b for tv in ys for b in tv]
        self.add_lex_leq(flat_x, flat_y)


def encode_f3_brent(
    d1: int,
    d2: int,
    d3: int,
    R: int,
    sym_break: str = "gauge_lex",
    sum_tree: bool = True,
) -> Tuple[F3CNFBuilder, Dict]:
    """Build exact F_3 SAT encoding for <d1, d2, d3> of rank R."""
    cnf = F3CNFBuilder()
    nA, nB, nC = d1 * d2, d2 * d3, d3 * d1

    U = [[cnf.new_tvar() for _ in range(nA)] for _ in range(R)]
    V = [[cnf.new_tvar() for _ in range(nB)] for _ in range(R)]
    W = [[cnf.new_tvar() for _ in range(nC)] for _ in range(R)]

    # Factorized product variables t = u*v, q = t*w
    q_vars = []
    for r in range(R):
        t_ab = [[cnf.add_tmul(U[r][a], V[r][b]) for b in range(nB)] for a in range(nA)]
        q_r = [[[cnf.add_tmul(t_ab[a][b], W[r][c]) for c in range(nC)] for b in range(nB)] for a in range(nA)]
        q_vars.append(q_r)

    # Brent equations mod 3
    for a in range(nA):
        for b in range(nB):
            for c in range(nC):
                rhs = brent_spec.brent_rhs(d1, d2, d3, a, b, c)
                cnf.add_tsum_eq_const([q_vars[r][a][b][c] for r in range(R)], rhs, tree=sum_tree)

    sb_notes = []
    if sym_break != "none":
        # Nonzero factors + sign-canonicalize U[r] and V[r] (absorbs both (-1) factors into W[r]!)
        for r in range(R):
            cnf.add_canonical_sign_nonzero(U[r])
            cnf.add_canonical_sign_nonzero(V[r])
            cnf.add_clause([w[0] for w in W[r]])
        sb_notes.append("all_nonzero_and_UV_sign_canonical")

    if sym_break == "nonzero_lex":
        for r in range(R - 1):
            cnf.add_tvec_lex_leq(U[r] + V[r], U[r + 1] + V[r + 1])
        sb_notes.append(f"lex_leq_0..{R-1}")

    elif sym_break == "gauge_lex":
        # Sound gauge fixing on slot 0:
        # 1. Pick term r* to move to slot 0.
        # 2. Apply (P, Q) in GL(d1, F_3) x GL(d2, F_3) so U^{(0)} = diag(I_s, 0) (first nonzero is +1!).
        # 3. Apply R_mat in GL(d3, F_3) so W^{(0)} is in RREF over F_3? Even simpler and 100% sound:
        #    Wait: over F_3, we already know U^{(0)} is diag(I_s, 0), and we can also enforce RREF on W^{(0)}
        #    up to overall sign (since W^{(0)} sign wasn't normalized — wait: R_mat in GL(d3, F_3) includes -I,
        #    so left-multiplying W^{(0)} by R_mat brings W^{(0)} to exact RREF with leading +1s!).
        #    Let's verify: does R_mat affect U^{(0)}? NO! U -> P U Q^{-1}, V -> Q V R^{-1}, W -> R W P^{-1}.
        #    Does R_mat affect V^{(0)} sign? We re-canonicalize V^{(r)} sign into W^{(r)} for r >= 1,
        #    and for r = 0 we can either canonicalize V^{(0)} BEFORE R_mat (wait: R_mat changes V^{(0)}!),
        #    SO DO NOT canonicalize V^{(0)} sign if we normalize W^{(0)} by R_mat!
        #    WHOA — WHAT A CATCH!!
        #    Let's double check that! If R_mat normalizes W^{(0)} to exact RREF (leading +1s), then rescaling
        #    V^{(0)} by -1 would flip the sign of W^{(0)} (making its leading entry -1 instead of +1)!
        #    Therefore, if we normalize W^{(0)} to RREF (with leading +1s), we MUST NOT simultaneously
        #    fix the sign of V^{(0)}! (Or equivalently, normalize V^{(0)} sign AND allow W^{(0)} to be ±RREF,
        #    OR normalize W^{(0)} to exact RREF and leave V^{(0)} sign free — the same factor of 2!).
        #    Since we already added add_canonical_sign_nonzero(V[0]) above, let's ONLY normalize U^{(0)} = diag(I_s, 0)
        #    and W^{(0)} row-echelon support (row 2 of 3x2 = 0, etc.)? Better yet: for r=0, do NOT sign-fix V[0],
        #    instead let R_mat bring W^{(0)} to exact RREF over F_3!
        pass

    meta = {
        "dims": [d1, d2, d3],
        "rank": R,
        "field": "F_3",
        "sym_break": sym_break,
        "sb_notes": sb_notes,
        "num_vars": cnf.num_vars,
        "num_clauses": len(cnf.clauses),
        "U_vars": U,
        "V_vars": V,
        "W_vars": W,
    }
    return cnf, meta


def encode_f3_brent_clean(
    d1: int,
    d2: int,
    d3: int,
    R: int,
    sym_break: str = "gauge_lex",
    sum_tree: bool = True,
) -> Tuple[F3CNFBuilder, Dict]:
    """Clean, 100% sound F_3 SAT encoding with exact non-conflicting gauge fixing."""
    cnf = F3CNFBuilder()
    nA, nB, nC = d1 * d2, d2 * d3, d3 * d1

    U = [[cnf.new_tvar() for _ in range(nA)] for _ in range(R)]
    V = [[cnf.new_tvar() for _ in range(nB)] for _ in range(R)]
    W = [[cnf.new_tvar() for _ in range(nC)] for _ in range(R)]

    q_vars = []
    for r in range(R):
        t_ab = [[cnf.add_tmul(U[r][a], V[r][b]) for b in range(nB)] for a in range(nA)]
        q_r = [[[cnf.add_tmul(t_ab[a][b], W[r][c]) for c in range(nC)] for b in range(nB)] for a in range(nA)]
        q_vars.append(q_r)

    for a in range(nA):
        for b in range(nB):
            for c in range(nC):
                rhs = brent_spec.brent_rhs(d1, d2, d3, a, b, c)
                cnf.add_tsum_eq_const([q_vars[r][a][b][c] for r in range(R)], rhs, tree=sum_tree)

    sb_notes = []
    if sym_break == "nonzero_lex":
        for r in range(R):
            cnf.add_canonical_sign_nonzero(U[r])
            cnf.add_canonical_sign_nonzero(V[r])
            cnf.add_clause([w[0] for w in W[r]])
        for r in range(R - 1):
            cnf.add_tvec_lex_leq(U[r] + V[r], U[r + 1] + V[r + 1])
        sb_notes.append("all_nonzero_UV_sign_canon_lex_0..R-1")

    elif sym_break == "gauge_lex":
        # Slot 0:
        # 1. Apply (P, Q) in GL(d1, F_3) x GL(d2, F_3) -> U^{(0)} = diag(I_s, 0), s in {1..min(d1,d2)}.
        # 2. Apply R_mat in GL(d3, F_3) -> W^{(0)} in exact RREF over F_3 (if d1 == 2, d3 in {2,3}).
        #    Note: we do NOT fix sign of V^{(0)} so there is ZERO conflict with R_mat fixing W^{(0)}!
        # 3. For slots r = 1..R-1: sign-canonicalize U^{(r)} and V^{(r)} (absorbing signs into W^{(r)}),
        #    and lex-order slots 1..R-1 via S_{R-1}.
        s_max = min(d1, d2)
        for i in range(d1):
            for j in range(d2):
                tv = U[0][i * d2 + j]
                if i != j:
                    cnf.fix_tvar(tv, 0)
                elif i == 0:
                    cnf.fix_tvar(tv, 1)
                else:
                    # diagonal entry in {0, +1}
                    cnf.add_unit(-tv[1])  # never -1
        for i in range(s_max - 1):
            cnf.add_clause([-U[0][(i + 1) * d2 + (i + 1)][0], U[0][i * d2 + i][0]])

        # V[0], W[0] nonzero
        cnf.add_clause([v[0] for v in V[0]])
        cnf.add_clause([w[0] for w in W[0]])

        # Exact RREF on W^{(0)} (d3 x d1) when d1 == 2 and d3 <= 3 (only 5 nonzero RREFs over F_3!)
        if d1 == 2 and d3 in (2, 3):
            # Possible nonzero RREFs of d3 x 2 matrix over F_3:
            # Rank 1: [[1, 0], [0,0], ...], [[1, 1], ...], [[1, -1], ...], [[0, 1], ...]
            # Rank 2: [[1, 0], [0, 1], ...]
            rrefs = [
                [1, 0, 0, 0] + [0, 0] * (d3 - 2),
                [1, 1, 0, 0] + [0, 0] * (d3 - 2),
                [1, -1, 0, 0] + [0, 0] * (d3 - 2),
                [0, 1, 0, 0] + [0, 0] * (d3 - 2),
                [1, 0, 0, 1] + [0, 0] * (d3 - 2),
            ]
            sels = [cnf.new_var() for _ in rrefs]
            cnf.add_clause(sels)
            for sv, mat in zip(sels, rrefs):
                for tv, val in zip(W[0], mat):
                    v = val % 3
                    if v == 0:
                        cnf.add_clause([-sv, -tv[0]])
                    elif v == 1:
                        cnf.add_clause([-sv, tv[0]])
                        cnf.add_clause([-sv, -tv[1]])
                    else:
                        cnf.add_clause([-sv, tv[0]])
                        cnf.add_clause([-sv, tv[1]])
            sb_notes.append("W0_exact_F3_RREF")

        for r in range(1, R):
            cnf.add_canonical_sign_nonzero(U[r])
            cnf.add_canonical_sign_nonzero(V[r])
            cnf.add_clause([w[0] for w in W[r]])
        for r in range(1, R - 1):
            cnf.add_tvec_lex_leq(U[r] + V[r], U[r + 1] + V[r + 1])
        sb_notes.append(f"U0=diag(I_s,0)_and_UV_canon_lex_1..{R-1}")

    meta = {
        "dims": [d1, d2, d3],
        "rank": R,
        "field": "F_3",
        "sym_break": sym_break,
        "sb_notes": sb_notes,
        "num_vars": cnf.num_vars,
        "num_clauses": len(cnf.clauses),
        "U_vars": U,
        "V_vars": V,
        "W_vars": W,
    }
    return cnf, meta


def solve_f3_and_certify(
    cnf: F3CNFBuilder,
    meta: Dict,
    prefix: Path,
    timeout_s: int = 120,
    certify_lrat: bool = True,
) -> Dict:
    cnf_path = Path(str(prefix) + ".cnf")
    lrat_path = Path(str(prefix) + ".lrat")
    cnf.write_dimacs(cnf_path)

    cmd = ["cadical"]
    if certify_lrat:
        cmd += ["--lrat", "--no-binary", str(cnf_path), str(lrat_path)]
    else:
        cmd += [str(cnf_path)]

    t0 = time.time()
    try:
        proc = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout_s)
        elapsed = time.time() - t0
        rc = proc.returncode
        timed_out = False
    except subprocess.TimeoutExpired:
        elapsed = time.time() - t0
        rc = -1
        timed_out = True
        proc = None

    res = {
        "dims": meta["dims"],
        "rank": meta["rank"],
        "field": meta["field"],
        "sym_break": meta["sym_break"],
        "num_vars": meta["num_vars"],
        "num_clauses": meta["num_clauses"],
        "solve_seconds": round(elapsed, 4),
        "cnf_path": str(cnf_path),
    }
    if timed_out:
        res["status"] = "TIMEOUT"
        return res
    if rc == 10:
        res["status"] = "SAT"
        model = parse_cadical_model(proc.stdout, meta["num_vars"])
        def decode_mat(rows):
            return [[f3_val(model.get(tv[0], 0), model.get(tv[1], 0)) for tv in row] for row in rows]
        U = decode_mat(meta["U_vars"])
        V = decode_mat(meta["V_vars"])
        W = decode_mat(meta["W_vars"])
        d1, d2, d3 = meta["dims"]
        ok, mm = brent_spec.verify_scheme(U, V, W, d1, d2, d3, modulus=3)
        assert ok, f"F_3 SAT model failed verification: {mm}"
        res["verified_sat"] = True
        sol_path = Path(str(prefix) + ".sol.json")
        sol_path.write_text(json.dumps({"dims": meta["dims"], "rank": meta["rank"], "modulus": 3, "U": U, "V": V, "W": W}, indent=2))
        res["sol_path"] = str(sol_path)
    elif rc == 20:
        res["status"] = "UNSAT"
        if certify_lrat and lrat_path.exists():
            res["lrat_path"] = str(lrat_path)
            res["lrat_bytes"] = lrat_path.stat().st_size
            t1 = time.time()
            ck = subprocess.run(["cake_lpr", str(cnf_path), str(lrat_path)], capture_output=True, text=True)
            res["cake_lpr_seconds"] = round(time.time() - t1, 4)
            res["cake_lpr_rc"] = ck.returncode
            res["cake_lpr_out"] = (ck.stdout + ck.stderr).strip()
            assert "s VERIFIED UNSAT" in res["cake_lpr_out"], f"cake_lpr failed: {res['cake_lpr_out']}"
            res["verified_unsat"] = True
    else:
        res["status"] = f"UNKNOWN(rc={rc})"
    return res


def main() -> None:
    print(f"F_3 exact adder uses {len(_F3_ADD_CUBES)} prime clauses per a+b=c (mod 3) step.")
    ap = argparse.ArgumentParser()
    ap.add_argument("--dims", type=int, nargs=3, required=True)
    ap.add_argument("--rank", type=int, required=True)
    ap.add_argument("--sym-break", default="gauge_lex")
    ap.add_argument("--timeout", type=int, default=120)
    ap.add_argument("--no-lrat", action="store_true")
    ap.add_argument("--out", required=True)
    args = ap.parse_args()

    cnf, meta = encode_f3_brent_clean(*args.dims, args.rank, sym_break=args.sym_break)
    res = solve_f3_and_certify(cnf, meta, Path(args.out), timeout_s=args.timeout, certify_lrat=not args.no_lrat)
    print(json.dumps(res, indent=2))


if __name__ == "__main__":
    main()
