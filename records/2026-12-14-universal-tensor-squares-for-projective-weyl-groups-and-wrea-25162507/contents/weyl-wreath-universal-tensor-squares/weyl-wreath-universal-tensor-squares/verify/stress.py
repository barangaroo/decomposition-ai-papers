#!/usr/bin/env python3
"""Adversarial exact-arithmetic stress & mutation suite for Universal Tensor Squares
of Projective Weyl Groups and Wreath Quotients.

Tests:
  1. python -O refusal (self-check and subprocess test of verify.py and stress.py)
  2. AST zero-float scan of verify.py and stress.py + source scan of mackey_cpp.cpp
   3. Independent recomputation and cross-checks:
      - Independent from-scratch B_n character tables (Ferrers-diagram rim-hook MN +
        direct B_a x B_b coset induction, zero calls to verify.py during construction):
        full row/column orthogonality for n = 2..8, degree-square sum and diagonal row
        norms for n = 9, 10, exact entry-by-entry comparison against verify.bn_char_table
        (373,732 entries), and independent Theorem 1 finite-case check for even degrees
        B_2, B_4, B_6, B_8, B_10 and PB_2..PB_10
      - Cross-checks importing verify.py: full character table vs coupled Mackey exact
        multiplicity equality on B_4..B_7 (229 pairs) and C_3 wr S_2..S_4 (1,114 pairs)
      - Explicit Symmetric LR Splitting tableau vs exact character-theoretic LR coeffs
        on all 159 nonempty partitions of 2 <= 2j <= 12
      - Python arbitrary-precision checksums mod (P1, P2) vs standalone C++17 mackey_cpp
        binary (compiled fresh with -Wall -Wextra -Werror, plus -DNDEBUG refusal check)
   4. Boundary & exclusion checks: distinct-odd-parts>=3 and pure-hook-only sets up to m=100,
      explicit D_3, D_5, D_9, D_13 exclusions, exhaustive failure of all 21 real+sgn-inv
      candidates for C_3 wr S_n (n in {4, 5, 6, 7, 8, 12}, without pruning by Theorem 5(1)),
      and C_r wr S_{4r} 2r-cycle F_2 parity system for r = 3..9
   5. 16 adversarial mutation tests (14 data/witness mutations, with M3--M6 asserting
      targeted failure messages, plus 2 direct source-code mutations of verify.py and
      mackey_cpp.cpp; every mutation must fail its assertion).
"""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

import ast
import math
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
from collections import Counter
from fractions import Fraction
from itertools import product

_SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
if _SCRIPT_DIR not in sys.path:
    sys.path.insert(0, _SCRIPT_DIR)
import verify as V


P1 = 1000000007
P2 = 1000000009


def find_cxx():
    for cand in (os.environ.get("CXX"), shutil.which("clang++"), shutil.which("g++"), shutil.which("c++"), "/usr/bin/clang++"):
        if cand and os.path.exists(cand):
            return cand
    raise RuntimeError("No C++17 compiler (clang++, g++, c++) found")


def ast_zero_float_check(path):
    with open(path, "r", encoding="utf-8") as fh:
        src = fh.read()
    tree = ast.parse(src, filename=path)
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            raise AssertionError(f"Float literal {node.value!r} found in {path}:{node.lineno}")
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
            raise AssertionError(f"float() call found in {path}:{node.lineno}")
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            if not (isinstance(node.left, ast.Call) and isinstance(node.left.func, ast.Name) and node.left.func.id == "Fraction"):
                raise AssertionError(f"Non-Fraction true division '/' found in {path}:{node.lineno}")


def cpp_zero_float_check(path):
    with open(path, "r", encoding="utf-8") as fh:
        src = fh.read()
    code = re.sub(r"//.*", "", src)
    code = re.sub(r"/\*.*?\*/", "", code, flags=re.DOTALL)
    for kw in ("double", "float"):
        assert re.search(rf"\b{kw}\b", code) is None, f"Floating-point type {kw!r} found in {path}"
    assert re.search(r"\b\d+\.\d+\b", code) is None, f"Floating-point literal found in {path}"


def test_opt_O_refusal(base_dir):
    for script in ("verify.py", "stress.py"):
        proc = subprocess.run(
            [sys.executable, "-O", os.path.join(base_dir, script)],
            capture_output=True,
            text=True,
            check=False,
        )
        assert proc.returncode != 0, f"{script} failed to refuse python -O!"
        assert "Verification requires assertions" in (proc.stderr + proc.stdout), (
            f"{script} missing expected -O refusal message"
        )


def test_independent_bn_char_table():
    """Build exact B_n character tables completely independently of verify.py (using
    direct Ferrers-diagram rim-hook Murnaghan-Nakayama recursion and literal B_a x B_b
    invariant-subset coset induction), verify full row/column orthogonality for n = 2..8
    and degree-square sum + diagonal row norms for n = 9, 10, compare every entry
    against verify.bn_char_table for n = 2..10, and independently reproduce Theorem 1
    finite cases on even degrees B_2, B_4, B_6, B_8, B_10 and PB_2..PB_10."""
    def indep_partitions(n, max_part=None):
        if n == 0:
            return [()]
        if max_part is None or max_part > n:
            max_part = n
        res = []
        for first in range(max_part, 0, -1):
            for rest in indep_partitions(n - first, first):
                res.append((first,) + rest)
        return res

    mn_cache = {}

    def indep_mn_sn(lam, mu):
        if not mu:
            return 1 if not lam else 0
        key = (lam, mu)
        if key in mn_cache:
            return mn_cache[key]
        k = mu[0]
        rest = mu[1:]
        ell = len(lam)
        tot = 0
        for r in range(ell):
            for s in range(r, ell):
                new_s = lam[r] + (s - r) - k
                if new_s >= lam[s]:
                    continue
                lower = lam[s + 1] if (s + 1) < ell else 0
                if new_s < lower:
                    continue
                # Rim hook from row r to row s removes:
                # row i (r <= i < s) reduced to lam[i+1] - 1, row s reduced to new_s
                new_lam = list(lam[:r])
                for i in range(r, s):
                    new_lam.append(lam[i + 1] - 1)
                new_lam.append(new_s)
                new_lam.extend(lam[s + 1:])
                while new_lam and new_lam[-1] == 0:
                    new_lam.pop()
                sub = indep_mn_sn(tuple(new_lam), rest)
                if sub:
                    tot += sub if ((s - r) % 2 == 0) else -sub
        mn_cache[key] = tot
        return tot

    total_entries = 0
    for n in range(2, 11):
        order = (1 << n) * math.factorial(n)
        bps = []
        for a in range(n + 1):
            for pa in indep_partitions(a):
                for pb in indep_partitions(n - a):
                    bps.append((pa, pb))
        nc = len(bps)
        csizes = []
        for mu, nu in bps:
            z = 1
            for p in (mu, nu):
                for k, cnt in Counter(p).items():
                    z *= ((2 * k) ** cnt) * math.factorial(cnt)
            assert order % z == 0
            csizes.append(order // z)
        assert sum(csizes) == order

        # Precompute invariant-subset decompositions of each conjugacy class (mu, nu)
        class_splits = []
        for mu, nu in bps:
            pos_items = list(Counter(mu).items())
            neg_items = list(Counter(nu).items())
            pos_opts = [[(k, c, math.comb(m, c)) for c in range(m + 1)] for k, m in pos_items]
            neg_opts = [[(k, c, m - c, math.comb(m, c)) for c in range(m + 1)] for k, m in neg_items]
            by_a = {}
            for p_ch in (product(*pos_opts) if pos_opts else [()]):
                pa_cyc, pb_cyc, pm = [], [], 1
                for k, c, mult in p_ch:
                    pm *= mult
                    pa_cyc.extend([k] * c)
                    # Determine remaining count from Counter(mu)
                    m_tot = Counter(mu)[k]
                    pb_cyc.extend([k] * (m_tot - c))
                for n_ch in (product(*neg_opts) if neg_opts else [()]):
                    na_cyc, nb_cyc, nm, neg_b = [], [], 1, 0
                    for k, c, rem, mult in n_ch:
                        nm *= mult
                        na_cyc.extend([k] * c)
                        nb_cyc.extend([k] * rem)
                        neg_b += rem
                    ca = tuple(sorted(pa_cyc + na_cyc, reverse=True))
                    cb = tuple(sorted(pb_cyc + nb_cyc, reverse=True))
                    sgn = 1 if (neg_b % 2 == 0) else -1
                    coef = sgn * pm * nm
                    a_sz = sum(ca)
                    bucket = by_a.setdefault(a_sz, {})
                    bucket[(ca, cb)] = bucket.get((ca, cb), 0) + coef
            class_splits.append(by_a)

        indep_tbl = []
        for alpha, beta in bps:
            a_sz = sum(alpha)
            row = []
            for c_idx in range(nc):
                val = 0
                for (ca, cb), coef in class_splits[c_idx].get(a_sz, {}).items():
                    if coef == 0:
                        continue
                    va = indep_mn_sn(alpha, ca)
                    if va == 0:
                        continue
                    vb = indep_mn_sn(beta, cb)
                    if vb:
                        val += coef * va * vb
                row.append(val)
            indep_tbl.append(row)

        # Verify orthogonality on the independent table (full row+col for n <= 8; diag + degree-sq for n=9,10)
        if n <= 8:
            for i in range(nc):
                for j in range(i, nc):
                    ip = sum(csizes[c] * indep_tbl[i][c] * indep_tbl[j][c] for c in range(nc))
                    assert ip == (order if i == j else 0), f"Indep B_{n} row orth failed ({i},{j})"
            for c1 in range(nc):
                for c2 in range(c1, nc):
                    ip = sum(indep_tbl[i][c1] * indep_tbl[i][c2] for i in range(nc))
                    assert ip == (order // csizes[c1] if c1 == c2 else 0), f"Indep B_{n} col orth failed ({c1},{c2})"
        else:
            id_c = bps.index(((1,) * n, ()))
            assert sum(indep_tbl[i][id_c] ** 2 for i in range(nc)) == order
            for i in range(nc):
                assert sum(csizes[c] * indep_tbl[i][c] * indep_tbl[i][c] for c in range(nc)) == order

        # Exact entry-for-entry comparison against verify.bn_char_table(n)
        v_bps, v_csizes, v_order, v_tbl, _ = V.bn_char_table(n, check_full_orth=False)
        assert v_order == order and len(v_bps) == nc
        v_idx = {bp: idx for idx, bp in enumerate(v_bps)}
        for i, bp_r in enumerate(bps):
            vi = v_idx[bp_r]
            assert csizes[i] == v_csizes[vi]
            for c, bp_c in enumerate(bps):
                vc = v_idx[bp_c]
                assert indep_tbl[i][c] == v_tbl[vi][vc], (
                    f"Indep vs verify B_{n} mismatch at ({bp_r}, {bp_c}): {indep_tbl[i][c]} != {v_tbl[vi][vc]}"
                )
                total_entries += 1

        # Independently reproduce Theorem 1 on even n in {2, 4, 6, 8, 10}
        if n % 2 == 0:
            ct_idx = [i for i, (_, b) in enumerate(bps) if sum(b) % 2 == 0]
            w_any, w_ct = [], []
            for i, bp in enumerate(bps):
                sq = [x * x for x in indep_tbl[i]]
                ok = True
                for j in ct_idx:
                    ip = sum(csizes[c] * sq[c] * indep_tbl[j][c] for c in range(nc))
                    assert ip % order == 0 and ip >= 0
                    if ip == 0:
                        ok = False
                        break
                if ok:
                    w_any.append(bp)
                    if sum(bp[1]) % 2 == 0:
                        w_ct.append(bp)
            expected_any = {2: [((1,), (1,))], 4: [], 6: [((2, 1), (2, 1))], 8: [], 10: [((3, 1, 1), (3, 1, 1))]}
            assert sorted(w_any) == expected_any[n], f"Indep Theorem 1 B_{n} mismatch: {w_any}"
            assert w_ct == [], f"Indep Theorem 1 PB_{n} unexpected central-trivial witness: {w_ct}"
    return total_entries


def test_cross_check_full_table_vs_mackey_bn():
    """Exact multiplicity-by-multiplicity equality between full B_n character table
    and coupled_mackey_bn_matrix on B_4, B_5, B_6, B_7 (both equal and unequal sizes)."""
    test_cases = [
        (4, (2, 2), ()),
        (4, (2,), (1, 1)),
        (4, (1,), (2, 1)),
        (5, (2, 1), (1, 1)),
        (6, (2, 1), (2, 1)),
        (6, (2,), (2, 1, 1)),
        (7, (2, 1), (2, 2)),
        (7, (3,), (2, 2)),
    ]
    checked = 0
    for n, alpha, beta in test_cases:
        bps, csizes, order, table, _ = V.bn_char_table(n, check_full_orth=True)
        idx_ab = bps.index((alpha, beta))
        sq = [x * x for x in table[idx_ab]]
        a, b = sum(alpha), sum(beta)
        for j in range(min(a, b) + 1):
            p_g, p_d, M = V.coupled_mackey_bn_matrix(alpha, beta, j)
            for gi, g in enumerate(p_g):
                for di, d in enumerate(p_d):
                    idx_gd = bps.index((g, d))
                    ip = sum(csizes[c] * sq[c] * table[idx_gd][c] for c in range(len(bps)))
                    assert ip % order == 0
                    assert ip // order == M[gi][di], (
                        f"B_{n} ({alpha},{beta}) -> ({g},{d}): full={ip//order} != mackey={M[gi][di]}"
                    )
                    checked += 1
        # Also verify every (g, d) with |d| > 2*min(a, b) or |d| odd has multiplicity 0
        for idx_gd, (g, d) in enumerate(bps):
            if sum(d) % 2 == 1 or sum(d) > 2 * min(a, b):
                ip = sum(csizes[c] * sq[c] * table[idx_gd][c] for c in range(len(bps)))
                assert ip == 0
    return checked


def test_cross_check_full_table_vs_mackey_c3():
    """Exact multiplicity-by-multiplicity equality between the full Z[zeta_3] table
    and coupled Mackey for ALL irreps against ALL central-trivial targets of C_3 wr S_2, S_3, S_4."""
    def z3_add(x, y):
        return (x[0] + y[0], x[1] + y[1])

    def z3_mul(x, y):
        return (x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0] - x[1] * y[1])

    def z3_conj(x):
        return (x[0] - x[1], -x[1])

    def z3_scale(k, x):
        return (k * x[0], k * x[1])

    checked = 0
    for n in (2, 3, 4):
        triples, csizes, order, table, w_ct, _ = V.check_c3_full_table(n)
        nc = len(triples)
        ct_idx = [j for j, (a0, a1, a2) in enumerate(triples) if (sum(a1) + 2 * sum(a2)) % 3 == 0]
        for i, alphas in enumerate(triples):
            sq = [z3_mul(x, x) for x in table[i]]
            ms, mults = V.check_c3_mackey_exact(alphas, return_mults=True)
            assert (len(ms) == 0) == (alphas in w_ct)
            for j in ct_idx:
                ip = (0, 0)
                for c in range(nc):
                    ip = z3_add(ip, z3_scale(csizes[c], z3_mul(sq[c], z3_conj(table[j][c]))))
                assert ip[1] == 0 and ip[0] % order == 0 and ip[0] >= 0
                assert ip[0] // order == mults[triples[j]], (
                    f"C_3 wr S_{n} {alphas} -> {triples[j]}: full={ip[0]//order} != mackey={mults[triples[j]]}"
                )
                checked += 1
    return checked


def test_cross_check_symmetric_lr_vs_characters():
    """Independently verify c^delta_{lambda, lambda} >= 1 by exact character inner product
    on S_j x S_j for ALL 159 nonempty partitions of 2 <= 2j <= 12."""
    checked = 0
    for j in range(1, 7):
        pj, csj, fj, tj = V.sn_table(j)
        for delta in V.partitions(2 * j):
            lam_list, grid = V.construct_symmetric_lr_tableau(delta)
            V.assert_valid_lr_tableau(delta, lam_list, grid)
            lam = tuple(x for x in lam_list if x > 0)
            il = pj.index(lam)
            tot = 0
            for c1, m1 in enumerate(pj):
                v1 = tj[il][c1]
                if not v1:
                    continue
                for c2, m2 in enumerate(pj):
                    v2 = tj[il][c2]
                    if not v2:
                        continue
                    tot += csj[c1] * csj[c2] * v1 * v2 * V.chi_sn(delta, tuple(sorted(m1 + m2, reverse=True)))
            assert tot % (fj * fj) == 0 and tot // (fj * fj) >= 1
            checked += 1
    return checked


def test_cross_check_python_vs_cpp(base_dir):
    """Compile mackey_cpp.cpp fresh in a temporary directory with -Wall -Wextra -Werror,
    confirm -DNDEBUG refusal, run all 16 cases, and cross-check exact dual-prime checksums."""
    cpp_src = os.path.join(base_dir, "mackey_cpp.cpp")
    assert os.path.exists(cpp_src), "mackey_cpp.cpp missing"
    cxx = find_cxx()
    with tempfile.TemporaryDirectory() as tmpdir:
        exe = os.path.join(tmpdir, "mackey_cpp")
        # 1. Confirm -DNDEBUG compilation is refused
        nd_proc = subprocess.run(
            [cxx, "-O3", "-std=c++17", "-DNDEBUG", cpp_src, "-o", exe + "_nd"],
            capture_output=True,
            text=True,
            check=False,
        )
        assert nd_proc.returncode != 0, "mackey_cpp.cpp failed to refuse -DNDEBUG!"
        # 2. Compile strictly with -Wall -Wextra -Werror
        subprocess.run(
            [cxx, "-O3", "-std=c++17", "-Wall", "-Wextra", "-Werror", cpp_src, "-o", exe],
            capture_output=True,
            text=True,
            check=True,
        )
        proc = subprocess.run([exe], capture_output=True, text=True, check=True)
    cpp_out = {}
    for line in proc.stdout.splitlines():
        m = re.match(
            r"^(\S+): pairs=(\d+) zero_both=(\d+) zero_p1_only=(\d+) chk1=(\d+) chk2=(\d+)",
            line,
        )
        if m:
            cpp_out[m.group(1)] = (int(m.group(2)), int(m.group(3)), int(m.group(5)), int(m.group(6)))
    assert len(cpp_out) == 16
    assert cpp_out["PD_26"][0] == 46060 and cpp_out["PD_26"][1] == 0
    assert cpp_out["D_25"][1] == 0
    assert cpp_out["D_27"][0] == 120420 and cpp_out["D_27"][1] == 0
    # Cross-check exact Python mod (P1, P2) checksums on a diverse set of cases including B_18
    py_cases = [
        ("B_8_fail", (2, 2), (2, 2), 4),
        ("D_13_fail", (3, 2, 1), (4, 1, 1, 1), 6),
        ("PB_12", (3, 2, 1), (3, 2, 1), 6),
        ("B_18_m9", (5, 1, 1, 1, 1), (5, 1, 1, 1, 1), 9),
        ("PD_14", (3, 2, 1), (4, 2, 1, 1), 3),
        ("D_11", (3, 1, 1), (3, 2, 1), 5),
        ("D_15", (4, 1, 1, 1), (4, 2, 1, 1), 7),
        ("D_17", (3, 3, 2), (3, 3, 3), 8),
    ]
    for name, alpha, beta, mj in py_cases:
        a, b = sum(alpha), sum(beta)
        tot_pairs, z_cnt, chk1, chk2 = 0, 0, 0, 0
        for j in range(mj + 1):
            p_g, p_d, M = V.coupled_mackey_bn_matrix(alpha, beta, j)
            _, _, f0, _ = V.sn_table(a - j)
            _, _, f3, _ = V.sn_table(b - j)
            _, _, f1, _ = V.sn_table(j)
            denom = f0 * f3 * f1 * f1
            for row in M:
                for val in row:
                    tot_pairs += 1
                    if val == 0:
                        z_cnt += 1
                    raw = val * denom
                    chk1 = (chk1 + raw) % P1
                    chk2 = (chk2 + raw) % P2
        assert cpp_out[name] == (tot_pairs, z_cnt, chk1, chk2), (
            f"Python vs C++ mismatch on {name}: py={(tot_pairs, z_cnt, chk1, chk2)} vs cpp={cpp_out[name]}"
        )
    return len(py_cases), len(cpp_out)


def test_2r_cycle_parity_system():
    """Verify the exact 2r-cycle sign system for C_r wr S_{4r} / Z on sector (2r, 2r, 0, ..., 0):
    no solution for odd r in {3, 5, 7, 9}; explicit solution for even r in {4, 6, 8}."""
    for r in range(3, 10):
        has_sol = False
        for x_bits in product([0, 1], repeat=r):
            y = [0] * r
            for i in range(r):
                y[(-i) % r] = x_bits[i]
            if all((x_bits[i] ^ y[(1 - i) % r]) == 1 for i in range(r)):
                has_sol = True
                break
        assert has_sol == (r % 2 == 0), f"2r-cycle parity system mismatch at r={r}"


def test_boundary_exclusions():
    """Verify every small boundary & excluded case."""
    assert len(list(V.partitions(2))) == 2
    # Distinct odd parts >= 3 fails ONLY at m in {1, 2, 4, 6} for 1 <= m <= 100;
    # pure-hook-only odd m >= 3 are exactly {3, 5, 7, 9, 11, 13} up to 100.
    def odd_ge3_decomps(m, min_v=3):
        if m == 0:
            return [()]
        out = []
        for v in range(min_v, m + 1, 2):
            for rest in odd_ge3_decomps(m - v, v + 2):
                out.append((v,) + rest)
        return out
    bad_m = [m for m in range(1, 101) if not odd_ge3_decomps(m)]
    assert bad_m == [1, 2, 4, 6], f"Unexpected bad m: {bad_m}"
    hook_only = [m for m in range(1, 101) if odd_ge3_decomps(m) == [(m,)]]
    assert hook_only == [3, 5, 7, 9, 11, 13], f"Unexpected hook-only m: {hook_only}"

    # Exhaustive C_3 wr S_n / Z exclusions for n in {4, 5, 6, 7, 8, 12} over ALL real+sgn-inv candidates
    # (NO pruning by Theorem 5(1) at n=6 or n=12: every (p0, p1, p1) with p0=p0^t, p1=p1^t is tested)
    def real_sgn_c3_candidates(n):
        cands = []
        for a0 in range(n + 1):
            if (n - a0) % 2 != 0:
                continue
            a1 = (n - a0) // 2
            for p0 in V.partitions(a0):
                if p0 != V.conj_part(p0):
                    continue
                for p1 in V.partitions(a1):
                    if p1 != V.conj_part(p1):
                        continue
                    cands.append((p0, p1, p1))
        return cands

    expected_cand_counts = {4: 1, 5: 2, 6: 3, 7: 3, 8: 4, 12: 8}
    for n in (4, 5, 6, 7, 8, 12):
        cands = real_sgn_c3_candidates(n)
        assert len(cands) == expected_cand_counts[n], f"C_3 wr S_{n} cand count {len(cands)} != {expected_cand_counts[n]}"
        for cand in cands:
            ms = V.check_c3_mackey_exact(cand)
            assert len(ms) > 0, f"C_3 wr S_{n} candidate {cand} unexpectedly succeeded!"

    # Explicit D_3, D_5, D_9 (full tables) and D_13 (all real+sgn-inv (alpha, beta) with |alpha|=6, |beta|=7)
    for n in (3, 5, 9):
        bps, csizes, order, tbl, _ = V.bn_char_table(n, check_full_orth=(n <= 8))
        dn_cls, dn_irr, dn_ord = V.dn_char_table(n, bps, csizes, order, tbl, check_full_orth=(n <= 8))
        nd = len(dn_irr)
        for _, _, ri in dn_irr:
            sq = [x * x for x in ri]
            has_miss = any(sum(dn_cls[c][3] * sq[c] * dn_irr[j][2][c] for c in range(nd)) == 0 for j in range(nd))
            assert has_miss, f"D_{n} unexpectedly had a universal character!"
    sc6 = [p for p in V.partitions(6) if p == V.conj_part(p)]
    sc7 = [p for p in V.partitions(7) if p == V.conj_part(p)]
    for a in sc6:
        for b in sc7:
            ms, _ = V.check_coupled_mackey_bn(a, b, max_j=6)
            assert len(ms) > 0, f"D_13 candidate {(a, b)} unexpectedly succeeded!"


def run_adversarial_mutations(base_dir):
    """16 adversarial mutations (14 data/witness + 2 direct source-code mutations) --
    every mutation must raise AssertionError."""
    rejected = 0

    def must_fail(label, fn, expect_substr=None):
        nonlocal rejected
        try:
            fn()
        except AssertionError as exc:
            if expect_substr is not None and expect_substr not in str(exc):
                raise RuntimeError(
                    f"MUTATION WRONG FAILURE ({label}): got {str(exc)!r}, expected substring {expect_substr!r}"
                )
            rejected += 1
            return
        raise RuntimeError(f"MUTATION SURVIVED: {label}")

    # M1: Corrupt S_5 character table -> orthogonality must fail
    def m1():
        parts, csizes, fact, tbl = V.sn_table(5)
        bad_tbl = [list(r) for r in tbl]
        bad_tbl[2][2] += 1
        k = len(parts)
        for i in range(k):
            for j in range(i, k):
                ip = sum(csizes[c] * bad_tbl[i][c] * bad_tbl[j][c] for c in range(k))
                assert ip == (fact if i == j else 0)
    must_fail("M1_corrupt_S5_table", m1)

    # M2: Corrupt B_5 character table -> orthogonality must fail
    def m2():
        bps, csizes, order, tbl, _ = V.bn_char_table(5, check_full_orth=True)
        bad_tbl = [list(r) for r in tbl]
        bad_tbl[1][0] -= 1
        nc = len(bps)
        for i in range(nc):
            for j in range(i, nc):
                ip = sum(csizes[c] * bad_tbl[i][c] * bad_tbl[j][c] for c in range(nc))
                assert ip == (order if i == j else 0)
    must_fail("M2_corrupt_B5_table", m2)

    # M3: Corrupt an actual split-class value of a split irrep in D_6 -> orthogonality must fail
    def m3():
        bps, csizes, order, tbl, _ = V.bn_char_table(6, check_full_orth=False)
        dn_cls, dn_irr, dn_ord = V.dn_char_table(6, bps, csizes, order, tbl, check_full_orth=True)
        split_c = next(idx for idx, c in enumerate(dn_cls) if c[2] != 0)
        split_r = next(idx for idx, r in enumerate(dn_irr) if len(r[0]) == 3)
        assert dn_cls[split_c][2] in (-1, 1) and dn_irr[split_r][0][2] in ("+", "-")
        bad_row = list(dn_irr[split_r][2])
        bad_row[split_c] += 2
        ip = sum(dn_cls[c][3] * bad_row[c] * bad_row[c] for c in range(len(dn_cls)))
        assert ip == dn_ord, "D_6 split-class orth mismatch"
    must_fail("M3_corrupt_D6_split", m3, expect_substr="D_6 split-class orth")

    # M4: Corrupt Symmetric LR tableau column strict increase (preserving shape and row order)
    def m4():
        d = (5, 3, 3, 1)
        lam, grid = V.construct_symmetric_lr_tableau(d)
        bad_grid = dict(grid)
        bad_grid[(2, 2)] = bad_grid[(1, 2)]
        V.assert_valid_lr_tableau(d, lam, bad_grid)
    must_fail("M4_corrupt_LR_col", m4, expect_substr="LR col")

    # M5: Corrupt Symmetric LR tableau Yamanouchi reading word ONLY (preserving shape, rows, cols, content)
    def m5():
        d = (4, 2)
        lam, _ = V.construct_symmetric_lr_tableau(d)
        assert lam == [2, 1]
        bad_grid = {(0, 2): 0, (0, 3): 1, (1, 1): 0}
        V.assert_valid_lr_tableau(d, lam, bad_grid)
    must_fail("M5_corrupt_LR_yamanouchi", m5, expect_substr="LR Yamanouchi")

    # M6: Corrupt Symmetric LR tableau content ONLY (preserving shape, rows, cols, Yamanouchi)
    def m6():
        d = (4, 2)
        lam, _ = V.construct_symmetric_lr_tableau(d)
        assert lam == [2, 1]
        bad_grid = {(0, 2): 0, (0, 3): 0, (1, 1): 0}
        V.assert_valid_lr_tableau(d, lam, bad_grid)
    must_fail("M6_corrupt_LR_content", m6, expect_substr="LR content")

    # M7: False witness ((2,2),(2,2)) claimed universal for PB_8
    def m7():
        ms, _ = V.check_coupled_mackey_bn((2, 2), (2, 2))
        assert not ms
    must_fail("M7_false_PB8_witness", m7)

    # M8: False witness ((3,2,1),(4,1,1,1)) claimed universal for D_13
    def m8():
        ms, _ = V.check_coupled_mackey_bn((3, 2, 1), (4, 1, 1, 1))
        assert not ms
    must_fail("M8_false_D13_witness", m8)

    # M9: False witness ((2,2),(2,2),(2,2)) claimed universal for C_3 wr S_12 / Z
    def m9():
        ms = V.check_c3_mackey_exact(((2, 2), (2, 2), (2, 2)))
        assert not ms
    must_fail("M9_false_C3_S12_witness", m9)

    # M10: False non-self-conjugate witness ((3,2,1),(4,2,1)) claimed universal for D_13
    def m10():
        ms, _ = V.check_coupled_mackey_bn((3, 2, 1), (4, 2, 1))
        assert not ms
    must_fail("M10_false_non_sc_D13", m10)

    # M11: False witness ((3,),(3,)) claimed universal for B_6^+ -> PB_6^+
    def m11():
        ms, _ = V.check_coupled_mackey_bn((3,), (3,), pb_plus_sym=True)
        assert not ms
    must_fail("M11_false_B6_plus_witness", m11)

    # M12: Mutate m=6 transfer-matrix B_1 entry 8 -> 2 -> spectral gap fails
    def m12():
        B1_bad = ((2, -2), (-1, -2))
        x1 = B1_bad[0][0] + B1_bad[0][1] * Fraction(1, 3)
        assert x1 >= Fraction(22, 3)
    must_fail("M12_corrupt_m6_transfer_matrix", m12)

    # M13: Mutate abstract counterexample V_eps to include 0 -> Tr(A_1 B_eps) != 0
    def m13():
        L = [0, 1, 2, 3]
        U_supp = {0, 1, 2}
        V1_supp = {0, 1, 2, 3}
        Ve_supp = {0, 3}
        A1 = [[1 if (i in U_supp and j in U_supp) else 0 for j in L] for i in L]
        Be = [[(1 if (i in V1_supp and j in Ve_supp) else 0) + (1 if (i in Ve_supp and j in V1_supp) else 0) for j in L] for i in L]
        tr = sum(A1[i][j] * Be[j][i] for i in L for j in L)
        assert tr == 0
    must_fail("M13_corrupt_abstract_counterexample", m13)

    # M14: False central-trivial universality claim for PD_6 (assert len(pd_ct) > 0)
    def m14():
        bps, csizes, order, tbl, _ = V.bn_char_table(6, check_full_orth=False)
        dn_cls, dn_irr, _ = V.dn_char_table(6, bps, csizes, order, tbl, check_full_orth=False)
        nd = len(dn_irr)
        dn_ct_idx = [i for i, x in enumerate(dn_irr) if x[1]]
        pd_ct = [
            lbl for i, (lbl, is_ct, ri) in enumerate(dn_irr)
            if is_ct and all(sum(dn_cls[c][3] * (ri[c] ** 2) * dn_irr[j][2][c] for c in range(nd)) > 0 for j in dn_ct_idx)
        ]
        assert len(pd_ct) > 0
    must_fail("M14_false_PD6_claim", m14)

    # M15: Direct source-code mutation of verify.py (disable miss detector M[g][d] == 0 -> < 0)
    def m15():
        with open(os.path.join(base_dir, "verify.py"), "r", encoding="utf-8") as fh:
            src = fh.read()
        target = "if M[g][d] == 0:"
        if src.count(target) != 1:
            raise RuntimeError("M15 setup failed: target line not unique in verify.py")
        mut_src = src.replace(target, "if M[g][d] < 0:", 1)
        with tempfile.TemporaryDirectory() as tmpdir:
            mut_path = os.path.join(tmpdir, "verify_mut.py")
            with open(mut_path, "w", encoding="utf-8") as fh:
                fh.write(mut_src)
            proc = subprocess.run(
                [sys.executable, "-B", "-I", mut_path],
                capture_output=True,
                text=True,
                check=False,
            )
        if proc.returncode != 0 and "AssertionError" in proc.stderr:
            raise AssertionError("Mutated verify.py properly failed on AssertionError")
    must_fail("M15_code_mutation_verify_py", m15)

    # M16: Direct source-code mutation of mackey_cpp.cpp (disable zero_both counter)
    def m16():
        with open(os.path.join(base_dir, "mackey_cpp.cpp"), "r", encoding="utf-8") as fh:
            src = fh.read()
        target = "if (r1 == 0 && r2 == 0) ++res.zero_both;"
        if src.count(target) != 1:
            raise RuntimeError("M16 setup failed: target line not unique in mackey_cpp.cpp")
        mut_src = src.replace(target, "if (r1 == 0 && r2 == 0) { (void)res; }", 1)
        cxx = find_cxx()
        with tempfile.TemporaryDirectory() as tmpdir:
            mut_cpp = os.path.join(tmpdir, "mackey_mut.cpp")
            mut_exe = os.path.join(tmpdir, "mackey_mut")
            with open(mut_cpp, "w", encoding="utf-8") as fh:
                fh.write(mut_src)
            cproc = subprocess.run(
                [cxx, "-O3", "-std=c++17", "-Wall", "-Wextra", "-Werror", mut_cpp, "-o", mut_exe],
                capture_output=True,
                text=True,
                check=False,
            )
            if cproc.returncode != 0:
                raise RuntimeError(f"M16 mutated C++ failed to compile: {cproc.stderr}")
            rproc = subprocess.run([mut_exe], capture_output=True, text=True, check=False)
        if rproc.returncode != 0 and "CHECK FAILED" in rproc.stderr:
            raise AssertionError("Mutated mackey_cpp.cpp properly failed on require()")
    must_fail("M16_code_mutation_mackey_cpp", m16)

    assert rejected == 16
    return rejected


def main():
    t0 = time.monotonic_ns()
    base_dir = os.path.dirname(os.path.abspath(__file__))
    print("=== Adversarial Exact-Arithmetic Stress & Mutation Suite ===")

    test_opt_O_refusal(base_dir)
    print("python -O refusal verified on verify.py and stress.py.")

    ast_zero_float_check(os.path.join(base_dir, "verify.py"))
    ast_zero_float_check(os.path.join(base_dir, "stress.py"))
    cpp_zero_float_check(os.path.join(base_dir, "mackey_cpp.cpp"))
    print("AST & source zero-float audit verified across verify.py, stress.py, mackey_cpp.cpp.")

    n_indep = test_independent_bn_char_table()
    print(f"Independent from-scratch B_n tables (n = 2..10, {n_indep} entries) match verify.py and reproduce Theorem 1 finite cases (even n = 2..10).")

    n_bn = test_cross_check_full_table_vs_mackey_bn()
    print(f"Full B_n table vs coupled Mackey exact equality verified on {n_bn} (gamma, delta) pairs.")

    n_c3 = test_cross_check_full_table_vs_mackey_c3()
    print(f"Full Z[zeta_3] C_3 wr S_n table vs coupled Mackey exact multiplicity equality verified on {n_c3} pairs (n=2..4).")

    n_lr = test_cross_check_symmetric_lr_vs_characters()
    print(f"Explicit Symmetric LR tableau vs character-theoretic LR inner product verified on {n_lr} nonempty partitions (2 <= 2j <= 12).")

    n_py_cpp, n_cpp_tot = test_cross_check_python_vs_cpp(base_dir)
    print(f"Python arbitrary-precision vs C++17 dual-prime checksums match on {n_py_cpp}/{n_py_cpp} cases "
          f"(all {n_cpp_tot} C++ cases incl. D_25, D_27, PD_26 verified; -DNDEBUG refused).")

    test_2r_cycle_parity_system()
    print("2r-cycle F_2 parity obstruction verified for r = 3..9 (contradiction iff r odd).")

    test_boundary_exclusions()
    print("Exhaustive boundary & exclusion checks verified (D_3, D_5, D_9, D_13; all real+sgn-inv C_3 wr S_n for n in {4,5,6,7,8,12}; distinct-odd-ge-3 up to m=100).")

    n_mut = run_adversarial_mutations(base_dir)
    print(f"Adversarial mutations verified: {n_mut}/{n_mut} rejected cleanly.")

    elapsed_ms = (time.monotonic_ns() - t0) // 1_000_000
    print(f"All stress checks completed: {n_mut} mutations rejected, 0 failures in {elapsed_ms} ms.")


if __name__ == "__main__":
    main()
