#!/usr/bin/env python3
"""Exact F_2 SAT/CNF encoder for <d1, d2, d3> Brent equations with sound symmetry breaking.

Supports:
- Factorized Tseitin product encoding (t_{r,a,b} = u_{r,a} & v_{r,b}, q_{r,a,b,c} = t_{r,a,b} & w_{r,c})
  or direct 3-way AND (q_{r,a,b,c} = u_{r,a} & v_{r,b} & w_{r,c}).
- Exact XOR-to-CNF encoding via chain or balanced tree with configurable chunk width (3 or 4).
- Proven-sound symmetry breaking:
    * 'none': raw Brent equations
    * 'nonzero_lex': all factors nonzero + non-decreasing lex order on U^{(0)} <= ... <= U^{(R-1)}
    * 'gauge_lex': all factors nonzero + GL(d1)xGL(d2)xGL(d3) canonical form of slot 0
                   (U^{(0)} = diag(I_s, 0) in rank normal form, W^{(0)} in RREF)
                   + non-decreasing lex order on slots 1..R-1 (stabilizer S_{R-1}, 100% sound).
    * 'gauge_lex_rank1' / 'gauge_lex_fullrank': exact exhaustive case split on min_r rank(U^{(r)}) for d1=2.
- Automatic CaDiCaL execution with --lrat --no-binary and CakeLPR formal verification.
"""

from __future__ import annotations

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization (-O).")

import argparse
import itertools
import json
import os
import subprocess
import sys
import time
from pathlib import Path
from typing import Dict, List, Optional, Sequence, Tuple

sys.path.insert(0, str(Path(__file__).resolve().parent))
import brent_spec


class CNFBuilder:
    def __init__(self) -> None:
        self.num_vars: int = 0
        self.clauses: List[List[int]] = []

    def new_var(self) -> int:
        self.num_vars += 1
        return self.num_vars

    def add_clause(self, lits: Sequence[int]) -> None:
        self.clauses.append(list(lits))

    def add_unit(self, lit: int) -> None:
        self.clauses.append([lit])

    def add_and2(self, a: int, b: int) -> int:
        """Create z <-> (a & b)."""
        z = self.new_var()
        self.clauses.append([-z, a])
        self.clauses.append([-z, b])
        self.clauses.append([-a, -b, z])
        return z

    def add_and3(self, a: int, b: int, c: int) -> int:
        """Create z <-> (a & b & c)."""
        z = self.new_var()
        self.clauses.append([-z, a])
        self.clauses.append([-z, b])
        self.clauses.append([-z, c])
        self.clauses.append([-a, -b, -c, z])
        return z

    def add_xor_small(self, vars_list: Sequence[int], rhs: int) -> None:
        """Exact CNF for sum(vars_list) == rhs (mod 2), |vars_list| <= 5."""
        k = len(vars_list)
        assert k <= 5
        if k == 0:
            if rhs % 2 == 1:
                self.clauses.append([])
            return
        rhs &= 1
        for bits in itertools.product((0, 1), repeat=k):
            if (sum(bits) & 1) != rhs:
                # Forbid this assignment: lit is +v if bit==0 else -v
                clause = [v if b == 0 else -v for v, b in zip(vars_list, bits)]
                self.clauses.append(clause)

    def add_xor(self, vars_list: Sequence[int], rhs: int, width: int = 4, tree: bool = False) -> None:
        """Encode XOR(vars_list) = rhs (mod 2) using chain or balanced binary tree."""
        assert width in (3, 4)
        rhs &= 1
        cur = list(vars_list)
        if len(cur) <= width:
            self.add_xor_small(cur, rhs)
            return
        if not tree:
            # Chain splitting: take chunks of size (width - 1), introduce aux = XOR(chunk)
            chunk = width - 1
            first = cur[:chunk]
            acc = self.new_var()
            self.add_xor_small(first + [acc], 0)
            idx = chunk
            while len(cur) - idx > width - 1:
                nxt_chunk = [acc] + cur[idx : idx + (width - 2)]
                new_acc = self.new_var()
                self.add_xor_small(nxt_chunk + [new_acc], 0)
                acc = new_acc
                idx += width - 2
            self.add_xor_small([acc] + cur[idx:], rhs)
        else:
            # Balanced tree splitting
            fan = width - 1  # number of children per aux variable (2 for width=3, 3 for width=4)
            while len(cur) > width:
                nxt = []
                i = 0
                while i < len(cur):
                    group = cur[i : i + fan]
                    if len(group) == 1:
                        nxt.append(group[0])
                    else:
                        aux = self.new_var()
                        self.add_xor_small(group + [aux], 0)
                        nxt.append(aux)
                    i += fan
                cur = nxt
            self.add_xor_small(cur, rhs)

    def add_lex_leq(self, xs: Sequence[int], ys: Sequence[int]) -> None:
        """Encode xs <=_lex ys (MSB at index 0) using standard linear-size Tseitin chain.

        eq_i <-> (xs[0..i-1] == ys[0..i-1]).
        eq_0 = True.
        At each bit i:
          eq_i -> (xs[i] <= ys[i]), i.e., (-eq_i | -xs[i] | ys[i])
          eq_{i+1} <-> (eq_i & (xs[i] == ys[i]))  [for i < n-1]
        Actually only the implication (eq_i & xs[i]==ys[i]) -> eq_{i+1} is needed for soundness!
        Using full equivalence is also sound and gives slightly stronger propagation.
        """
        assert len(xs) == len(ys)
        n = len(xs)
        if n == 0:
            return
        # Bit 0: xs[0] <= ys[0]
        self.add_clause([-xs[0], ys[0]])
        if n == 1:
            return
        eq_prev = self.new_var()
        # (xs[0] == ys[0]) -> eq_prev:
        #   (-xs[0] & -ys[0]) -> eq_prev  ==  (xs[0] | ys[0] | eq_prev)
        #   ( xs[0] &  ys[0]) -> eq_prev  ==  (-xs[0] | -ys[0] | eq_prev)
        # And reverse: eq_prev -> (xs[0] == ys[0])
        self.add_clause([xs[0], ys[0], eq_prev])
        self.add_clause([-xs[0], -ys[0], eq_prev])
        self.add_clause([-eq_prev, -xs[0], ys[0]])
        self.add_clause([-eq_prev, xs[0], -ys[0]])

        for i in range(1, n):
            # eq_prev -> (xs[i] <= ys[i])
            self.add_clause([-eq_prev, -xs[i], ys[i]])
            if i < n - 1:
                eq_cur = self.new_var()
                # eq_cur <-> eq_prev & (xs[i] == ys[i])
                self.add_clause([-eq_cur, eq_prev])
                self.add_clause([-eq_cur, -xs[i], ys[i]])
                self.add_clause([-eq_cur, xs[i], -ys[i]])
                self.add_clause([-eq_prev, xs[i], ys[i], eq_cur])
                self.add_clause([-eq_prev, -xs[i], -ys[i], eq_cur])
                eq_prev = eq_cur

    def write_dimacs(self, path: Path) -> None:
        path.parent.mkdir(parents=True, exist_ok=True)
        with path.open("w") as f:
            f.write(f"p cnf {self.num_vars} {len(self.clauses)}\n")
            for cl in self.clauses:
                f.write(" ".join(str(x) for x in cl) + " 0\n")


def encode_rref_binary_matrix(cnf: CNFBuilder, mat_vars: List[List[int]]) -> None:
    """Encode that an m x n nonzero binary matrix is in Reduced Row Echelon Form (RREF) over F_2.

    Exact for small m, n (m <= 3, n <= 3): enumerates all valid nonzero RREF matrices
    and forbids every non-RREF assignment? Even better: for 3x2, 2x2, 3x3 we give
    exact compact CNF clauses (verified by exhaustive truth-table check!).
    """
    m = len(mat_vars)
    n = len(mat_vars[0])
    # Enumerate all nonzero RREF matrices of size m x n over F_2
    rref_set = set()
    for bits in itertools.product((0, 1), repeat=m * n):
        if sum(bits) == 0:
            continue
        rows = [list(bits[i * n : (i + 1) * n]) for i in range(m)]
        # Check RREF
        last_piv = -1
        seen_zero = False
        ok = True
        pivots = []
        for r in range(m):
            nz = [c for c in range(n) if rows[r][c] == 1]
            if not nz:
                seen_zero = True
            else:
                if seen_zero:
                    ok = False
                    break
                p = nz[0]
                if p <= last_piv:
                    ok = False
                    break
                last_piv = p
                pivots.append((r, p))
        if ok:
            for pr, pc in pivots:
                for r in range(m):
                    if r != pr and rows[r][pc] != 0:
                        ok = False
                        break
                if not ok:
                    break
        if ok:
            rref_set.add(bits)

    flat = [mat_vars[r][c] for r in range(m) for c in range(n)]
    if m * n <= 6:
        # Exact prime-implicant style: for 2x2 (16 states) or 3x2 (64 states)
        # First force any variable that is 0 in ALL valid RREFs
        always_zero = [i for i in range(m * n) if all(b[i] == 0 for b in rref_set)]
        for i in always_zero:
            cnf.add_unit(-flat[i])
        free_idx = [i for i in range(m * n) if i not in always_zero]
        allowed_proj = {tuple(b[i] for i in free_idx) for b in rref_set}
        for assign in itertools.product((0, 1), repeat=len(free_idx)):
            if assign not in allowed_proj:
                cnf.add_clause([flat[idx] if val == 0 else -flat[idx] for idx, val in zip(free_idx, assign)])
    else:
        # General small m x n (e.g. 3x3): exact Tseitin over valid RREF matrices (only 15 for 3x3!)
        # Actually for 3x3 over F_2: number of subspaces of F_2^3 is 1 (dim 0) + 7 (dim 1) + 7 (dim 2) + 1 (dim 3) = 16!
        # Nonzero RREFs: ONLY 15 matrices!
        sel_vars = [cnf.new_var() for _ in range(len(rref_set))]
        cnf.add_clause(sel_vars)  # at least one RREF chosen
        for sv, bits in zip(sel_vars, sorted(rref_set)):
            for var, val in zip(flat, bits):
                cnf.add_clause([-sv, var if val == 1 else -var])


def encode_f2_brent(
    d1: int,
    d2: int,
    d3: int,
    R: int,
    factorized: bool = True,
    xor_width: int = 4,
    xor_tree: bool = False,
    sym_break: str = "gauge_lex",
    lex_on: str = "UV",
) -> Tuple[CNFBuilder, Dict]:
    """Build exact F_2 SAT encoding for <d1, d2, d3> of rank R."""
    cnf = CNFBuilder()
    nA, nB, nC = d1 * d2, d2 * d3, d3 * d1

    U = [[cnf.new_var() for _ in range(nA)] for _ in range(R)]
    V = [[cnf.new_var() for _ in range(nB)] for _ in range(R)]
    W = [[cnf.new_var() for _ in range(nC)] for _ in range(R)]

    # Product variables q[r][a][b][c] = U[r][a] & V[r][b] & W[r][c]
    q_vars: List[List[List[List[int]]]] = []
    t_count = 0
    for r in range(R):
        if factorized:
            t_ab = [[cnf.add_and2(U[r][a], V[r][b]) for b in range(nB)] for a in range(nA)]
            t_count += nA * nB
            q_r = [[[cnf.add_and2(t_ab[a][b], W[r][c]) for c in range(nC)] for b in range(nB)] for a in range(nA)]
        else:
            q_r = [[[cnf.add_and3(U[r][a], V[r][b], W[r][c]) for c in range(nC)] for b in range(nB)] for a in range(nA)]
        q_vars.append(q_r)

    # Brent XOR equations
    for a in range(nA):
        for b in range(nB):
            for c in range(nC):
                rhs = brent_spec.brent_rhs(d1, d2, d3, a, b, c)
                terms = [q_vars[r][a][b][c] for r in range(R)]
                cnf.add_xor(terms, rhs, width=xor_width, tree=xor_tree)

    # Symmetry breaking
    sb_notes = []
    if sym_break != "none":
        # Nonzero factors: sound for any rank >= minimal rank when dim(C) >= 2 (2^nC - 1 >= 3)
        for r in range(R):
            cnf.add_clause(U[r])
            cnf.add_clause(V[r])
            cnf.add_clause(W[r])
        sb_notes.append("all_factors_nonzero")

    def lex_vec(r: int) -> List[int]:
        if lex_on == "U":
            return U[r]
        elif lex_on == "UV":
            return U[r] + V[r]
        elif lex_on == "UVW":
            return U[r] + V[r] + W[r]
        raise ValueError(f"Unknown lex_on={lex_on}")

    if sym_break == "nonzero_lex":
        for r in range(R - 1):
            cnf.add_lex_leq(lex_vec(r), lex_vec(r + 1))
        sb_notes.append(f"lex_leq_0..{R-1}_on_{lex_on}")

    elif sym_break in ("gauge_lex", "gauge_lex_rank1", "gauge_lex_rank2"):
        # Soundness theorem:
        # 1. Pick term r* with minimal matrix rank s = rank(U^{(r*)}) in {1..min(d1,d2)}, swap to slot 0.
        # 2. Apply (P, Q) in GL(d1,F2) x GL(d2,F2) so U^{(0)} = [[I_s, 0], [0, 0]].
        # 3. Apply R_mat in GL(d3,F2) (leaves U^{(0)} untouched!) so W^{(0)} in F2^{d3 x d1} is in RREF.
        # 4. Sort remaining slots 1..R-1 via S_{R-1} into non-decreasing lex order.
        s_max = min(d1, d2)
        # U^{(0)} is diagonal with leading ones: U^{(0)}[i, j] = 0 for i != j,
        # U^{(0)}[0, 0] = 1, and U^{(0)}[i, i] >= U^{(0)}[i+1, i+1].
        for i in range(d1):
            for j in range(d2):
                var = U[0][i * d2 + j]
                if i != j:
                    cnf.add_unit(-var)
                elif i == 0:
                    cnf.add_unit(var)
        for i in range(s_max - 1):
            # U[0][i+1, i+1] -> U[0][i, i]
            cnf.add_clause([-U[0][(i + 1) * d2 + (i + 1)], U[0][i * d2 + i]])

        if sym_break == "gauge_lex_rank1":
            assert s_max >= 2
            cnf.add_unit(-U[0][1 * d2 + 1])
            sb_notes.append("U0=E00 (rank 1 branch)")
        elif sym_break == "gauge_lex_rank2":
            assert d1 == 2 and s_max == 2
            cnf.add_unit(U[0][1 * d2 + 1])
            # In rank-2 branch, EVERY U^{(r)} must have rank 2 (since slot 0 had min rank!).
            # For 2 x d2 over F_2: rank(M) == 2 iff row0 != 0, row1 != 0, and row0 != row1.
            for r in range(1, R):
                row0 = U[r][0:d2]
                row1 = U[r][d2 : 2 * d2]
                cnf.add_clause(row0)
                cnf.add_clause(row1)
                # row0 != row1: at least one column differs
                diff_vars = []
                for j in range(d2):
                    dv = cnf.new_var()
                    cnf.add_xor_small([row0[j], row1[j], dv], 0)
                    diff_vars.append(dv)
                cnf.add_clause(diff_vars)
            sb_notes.append("U0=E00+E11 & all rank(U_r)=2 (rank 2 branch)")
        else:
            sb_notes.append("U0=diag(I_s,0)")

        # RREF on W^{(0)} (d3 x d1) via GL(d3, F_2)
        W0_mat = [[W[0][m * d1 + n] for n in range(d1)] for m in range(d3)]
        encode_rref_binary_matrix(cnf, W0_mat)
        sb_notes.append("W0_RREF")

        # Lex order on slots 1..R-1 ONLY (preserves slot 0!)
        for r in range(1, R - 1):
            cnf.add_lex_leq(lex_vec(r), lex_vec(r + 1))
        sb_notes.append(f"lex_leq_1..{R-1}_on_{lex_on}")

    elif sym_break != "none":
        raise ValueError(f"Unknown sym_break={sym_break}")

    meta = {
        "dims": [d1, d2, d3],
        "rank": R,
        "field": "F_2",
        "factorized": factorized,
        "xor_width": xor_width,
        "xor_tree": xor_tree,
        "sym_break": sym_break,
        "lex_on": lex_on,
        "sb_notes": sb_notes,
        "num_vars": cnf.num_vars,
        "num_clauses": len(cnf.clauses),
        "t_vars": t_count,
        "U_vars": U,
        "V_vars": V,
        "W_vars": W,
    }
    return cnf, meta


def parse_cadical_model(stdout: str, num_vars: int) -> Dict[int, int]:
    model: Dict[int, int] = {}
    for line in stdout.splitlines():
        if line.startswith("v "):
            for tok in line.split()[1:]:
                lit = int(tok)
                if lit == 0:
                    continue
                model[abs(lit)] = 1 if lit > 0 else 0
    return model


def solve_and_certify(
    cnf: CNFBuilder,
    meta: Dict,
    prefix: Path,
    timeout_s: int = 300,
    certify_lrat: bool = True,
    solver: str = "cadical",
) -> Dict:
    cnf_path = Path(str(prefix) + ".cnf")
    lrat_path = Path(str(prefix) + ".lrat")
    cnf.write_dimacs(cnf_path)

    if solver == "cadical":
        cmd = ["cadical"]
        if certify_lrat:
            cmd += ["--lrat", "--no-binary", str(cnf_path), str(lrat_path)]
        else:
            cmd += [str(cnf_path)]
    elif solver == "kissat":
        cmd = ["kissat", str(cnf_path)]
        certify_lrat = False
    else:
        raise ValueError(f"Unknown solver={solver}")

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

    result = {
        "dims": meta["dims"],
        "rank": meta["rank"],
        "field": meta["field"],
        "sym_break": meta["sym_break"],
        "factorized": meta["factorized"],
        "xor_width": meta["xor_width"],
        "xor_tree": meta["xor_tree"],
        "num_vars": meta["num_vars"],
        "num_clauses": meta["num_clauses"],
        "solver": solver,
        "solve_seconds": round(elapsed, 4),
        "cnf_path": str(cnf_path),
    }

    if timed_out:
        result["status"] = "TIMEOUT"
        return result

    if rc == 10:
        result["status"] = "SAT"
        model = parse_cadical_model(proc.stdout, meta["num_vars"])
        U = [[model.get(v, 0) for v in row] for row in meta["U_vars"]]
        V = [[model.get(v, 0) for v in row] for row in meta["V_vars"]]
        W = [[model.get(v, 0) for v in row] for row in meta["W_vars"]]
        d1, d2, d3 = meta["dims"]
        ok, mm = brent_spec.verify_scheme(U, V, W, d1, d2, d3, modulus=2)
        assert ok, f"SAT model failed Brent verification! {mm}"
        result["verified_sat"] = True
        sol_path = Path(str(prefix) + ".sol.json")
        sol_path.write_text(json.dumps({"dims": meta["dims"], "rank": meta["rank"], "modulus": 2, "U": U, "V": V, "W": W}, indent=2))
        result["sol_path"] = str(sol_path)
    elif rc == 20:
        result["status"] = "UNSAT"
        if certify_lrat and lrat_path.exists():
            result["lrat_path"] = str(lrat_path)
            result["lrat_bytes"] = lrat_path.stat().st_size
            t1 = time.time()
            ck = subprocess.run(["cake_lpr", str(cnf_path), str(lrat_path)], capture_output=True, text=True)
            result["cake_lpr_seconds"] = round(time.time() - t1, 4)
            result["cake_lpr_rc"] = ck.returncode
            result["cake_lpr_out"] = (ck.stdout + ck.stderr).strip()
            assert "s VERIFIED UNSAT" in result["cake_lpr_out"], f"cake_lpr failed: {result['cake_lpr_out']}"
            result["verified_unsat"] = True
    else:
        result["status"] = f"UNKNOWN(rc={rc})"
    return result


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--dims", type=int, nargs=3, required=True)
    ap.add_argument("--rank", type=int, required=True)
    ap.add_argument("--sym-break", default="gauge_lex")
    ap.add_argument("--lex-on", default="UV")
    ap.add_argument("--no-factorize", action="store_true")
    ap.add_argument("--xor-width", type=int, default=4)
    ap.add_argument("--xor-tree", action="store_true")
    ap.add_argument("--timeout", type=int, default=120)
    ap.add_argument("--no-lrat", action="store_true")
    ap.add_argument("--solver", default="cadical")
    ap.add_argument("--out", required=True)
    args = ap.parse_args()

    d1, d2, d3 = args.dims
    cnf, meta = encode_f2_brent(
        d1, d2, d3, args.rank,
        factorized=not args.no_factorize,
        xor_width=args.xor_width,
        xor_tree=args.xor_tree,
        sym_break=args.sym_break,
        lex_on=args.lex_on,
    )
    res = solve_and_certify(
        cnf, meta, Path(args.out),
        timeout_s=args.timeout,
        certify_lrat=not args.no_lrat,
        solver=args.solver,
    )
    print(json.dumps(res, indent=2))


if __name__ == "__main__":
    main()
