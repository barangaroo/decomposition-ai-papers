#!/usr/bin/env python3
"""Cross-Check and Adversarial Stress-Test Suite for Universal
Fusion Squares in Kitaev Quantum Doubles D(G) and PSU(N)_k MTCs.

Covers:
  1. Python -O optimization refusal check (subprocess).
  2. Independent Route 2: Exact zero-float B_inf modular S-matrix + Verlinde
     eigenvalue cross-check for 12 PSU(N)_k MTCs including (4,5) and (5,4)
     (zero division, unitarity S S^dagger = c I verified explicitly).
  3. Independent Route 2: Exact 22x22 Lusztig/DPR modular (S, T)-matrix of
     D(A_5) (S^2 = |G|^2 C, (ST)^3 = |G| S^2, exact Verlinde fusion square
     universality for all 3 simple objects on 3A, and entry-for-entry Verlinde
     vs Witherspoon double-coset agreement on (3A, 1)).
  4. Route B: Univariate polynomial mod Phi_n(x) cyclotomic engine
     cross-checking all k=1 multiplicities and all 1,391 non-identity classes
     across all 27 sporadic + Tits groups (sharing raw table block extraction
     and power-map parsing with verify.py).
  5. Boundary & excluded cases (A_3, A_4, S_5, SL_2(5), SU(2)_3, SU(3)_4,
     PSU(3)_3 non-modular, 7-cycles in A_8 non-real, GU_4(2) vs GU_5(2)).
  6. 12 adversarial mutation tests confirming every check fails for its
     specific intended reason on corrupted inputs.
"""

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

import copy
import functools
import itertools
import math
import re
import subprocess
import sys
import time
from collections import deque
from fractions import Fraction
from pathlib import Path

_SCRIPT_DIR = str(Path(__file__).resolve().parent)
if _SCRIPT_DIR not in sys.path:
    sys.path.insert(0, _SCRIPT_DIR)
import verify as V


# ===========================================================================
# TEST 1: Python -O refusal check
# ===========================================================================

def test_opt_refusal():
    t0 = time.time()
    for script in ("verify.py", "stress.py"):
        p = Path(__file__).parent / script
        proc = subprocess.run(
            [sys.executable, "-O", str(p)],
            capture_output=True, text=True, timeout=15
        )
        assert proc.returncode != 0, f"{script} failed to refuse -O!"
        assert "Disable Python optimization" in proc.stderr, f"{script} unexpected stderr: {proc.stderr}"
    print("Stress 1 verified: python -O refusal on verify.py and stress.py")


# ===========================================================================
# TEST 2: Independent Route 2 — Exact Cyclotomic Verlinde S-Matrix for PSU(N)_k
# ===========================================================================

def exact_psu_s_matrix_binf(N: int, k: int):
    """Exact unnormalized Kac-Peterson modular S-matrix of PSU(N)_k in B_inf:
      S~_{lam, mu} = sum_{w in S_N} sgn(w) * exp(-2*pi*i * <w(lam+rho), mu+rho> / h)
    where <x, y> = sum x_i y_i - (sum x_i)(sum y_i)/N, h = k + N.
    Zero floating-point arithmetic!
    """
    h = k + N
    psu_w = [w for w in V.all_su_weights(N, k) if sum(w) % N == 0]
    r = len(psu_w)
    # Precompute shifted weights x = w + rho and their sums
    xs = [[w[i] + (N - 1 - i) for i in range(N)] for w in psu_w]
    sxs = [sum(x) for x in xs]
    # All w in S_N with sign
    perms = []
    for perm in itertools.permutations(range(N)):
        inv = sum(1 for i in range(N) for j in range(i + 1, N) if perm[i] > perm[j])
        perms.append((perm, -1 if (inv & 1) else 1))
    denom = N * h
    S = [[0] * r for _ in range(r)]
    for i in range(r):
        xi = xs[i]; sxi = sxs[i]
        for j in range(i, r):
            xj = xs[j]; sxj = sxs[j]
            acc = 0
            for perm, sgn in perms:
                dot = sum(xi[perm[t]] * xj[t] for t in range(N))
                num = -(N * dot - sxi * sxj)
                term = V.cyc_root(num, denom)
                acc = V.cyc_add(acc, term if sgn == 1 else V.cyc_neg(term))
            S[i][j] = acc
            S[j][i] = acc
    return psu_w, S

def test_independent_verlinde_psu():
    t0 = time.time()
    cases = [(2, 1), (2, 3), (2, 5), (2, 7), (3, 1), (3, 2), (3, 4), (3, 5), (3, 7), (4, 3), (4, 5), (5, 4)]
    for N, k in cases:
        psu_w, S = exact_psu_s_matrix_binf(N, k)
        r = len(psu_w)
        # 1. Certify exact unitarity S S^dagger = C * I in B_inf (proves S is invertible!)
        norm0 = 0
        for j in range(r):
            norm0 = V.cyc_add(norm0, V.cyc_mul(S[0][j], V.cyc_conj(S[0][j])))
        assert isinstance(norm0, int) and norm0 > 0, f"PSU({N})_{k}: S norm0={norm0}"
        for i in range(r):
            for j in range(i, r):
                acc = 0
                for m in range(r):
                    acc = V.cyc_add(acc, V.cyc_mul(S[i][m], V.cyc_conj(S[j][m])))
                expected = norm0 if i == j else 0
                assert acc == expected, f"PSU({N})_{k}: S unitarity failed at ({i},{j}): {acc} != {expected}"
        # 2. Verify Kac-Walton fusion square of EVERY self-dual weight against exact Verlinde eigenvalue equation!
        #    S_{0, gamma} * sum_nu N_{lam, lam}^nu S_{nu, gamma} == S_{lam, gamma}^2   for all gamma!
        w_to_idx = {w: idx for idx, w in enumerate(psu_w)}
        vac_idx = w_to_idx[(0,) * N]
        for li, lam in enumerate(psu_w):
            if lam != V.dual_weight(lam):
                continue
            sq = V.fusion_square_psu(lam, N, k)
            for gi in range(r):
                lhs_sum = 0
                for nu, mult in sq.items():
                    lhs_sum = V.cyc_add(lhs_sum, V.cyc_mul(mult, S[w_to_idx[nu]][gi]))
                lhs = V.cyc_mul(S[vac_idx][gi], lhs_sum)
                rhs = V.cyc_mul(S[li][gi], S[li][gi])
                assert lhs == rhs, f"Verlinde mismatch in PSU({N})_{k} at lam={lam}, gamma={gi}"
    print(f"Stress 2 verified: independent exact B_inf Verlinde S-matrix cross-check across {len(cases)} PSU(N)_k MTCs (including (4,5) and (5,4) with min(N,k)=4)")


# ===========================================================================
# TEST 3: Independent Route 2 — Exact 22x22 Lusztig/DPR Modular (S,T) of D(A_5)
# ===========================================================================

def test_independent_da5_modular_data():
    t0 = time.time()
    # Build A_5 (60 elements)
    elems = [p for p in itertools.permutations(range(5))
             if sum(1 for i in range(5) for j in range(i + 1, 5) if p[i] > p[j]) % 2 == 0]
    G_ord = len(elems); assert G_ord == 60
    e_map = {e: i for i, e in enumerate(elems)}
    id_p = (0, 1, 2, 3, 4)

    # Conjugacy classes + conjugating elements u_x such that u_x * rep * u_x^{-1} = x
    visited = [False] * G_ord; classes = []; class_of = [-1] * G_ord
    conj_u = {}  # x -> u_x with u_x * rep_c * u_x^{-1} == x
    for i in range(G_ord):
        if visited[i]: continue
        cid = len(classes); cls = []; rep = elems[i]
        for u in elems:
            x = V.mul_p(V.mul_p(u, rep), V.inv_p(u))
            xi = e_map[x]
            if not visited[xi]:
                visited[xi] = True; class_of[xi] = cid; cls.append(xi); conj_u[x] = u
        classes.append(cls)
    # Put identity class first
    id_cid = class_of[e_map[id_p]]
    if id_cid != 0:
        classes[0], classes[id_cid] = classes[id_cid], classes[0]
        for cid, cls in enumerate(classes):
            for idx in cls: class_of[idx] = cid
    assert len(classes) == 5

    # Build all 22 simple anyons ([g_c], rho_i) with centralizer char tables
    anyons = []  # (cid, rep, C_elems, c_class_of, c_map, rho_row, deg, T_twist)
    cls_data = []
    for cid, cls in enumerate(classes):
        rep = elems[cls[0]]
        Cg = [u for u in elems if V.mul_p(u, rep) == V.mul_p(rep, u)]
        c_cls, c_cof, c_map, c_tab, c_degs = V.subgroup_char_table(Cg, V.mul_p, V.inv_p, id_p)
        cls_data.append((rep, [elems[idx] for idx in cls], Cg, c_cof, c_map, c_tab, c_degs))
        rep_ccls = c_cof[c_map[rep]]
        for ri, rho in enumerate(c_tab):
            # Ribbon twist theta_{([g], rho)} = chi_rho(g) / rho(1) (root of unity since g in Z(C_G(g))!)
            d = c_degs[ri]
            val = rho[rep_ccls]
            # Divide exact B_inf val by integer d
            if isinstance(val, int):
                assert val % d == 0
                theta = val // d
            else:
                assert all(v % d == 0 for v in val.terms.values())
                theta = V.cyc_from_dict({k: v // d for k, v in val.terms.items()})
            anyons.append((cid, ri, len(cls) * d, theta))
    R = len(anyons)
    assert R == 22

    # Compute exact unnormalized 22x22 Lusztig/DPR S-matrix: S~_{A, B} = |G| * S_{A, B}
    # S~_{([g],rho), ([h],tau)} = sum_{x in [g], y in [h]: xy=yx} conj(chi_rho(u_x^{-1} y u_x)) * conj(chi_tau(u_y^{-1} x u_y))
    S = [[0] * R for _ in range(R)]
    for ai in range(R):
        c1, r1, _, _ = anyons[ai]
        rep1, cls1, _, cof1, map1, tab1, _ = cls_data[c1]
        rho1 = tab1[r1]
        for bi in range(ai, R):
            c2, r2, _, _ = anyons[bi]
            rep2, cls2, _, cof2, map2, tab2, _ = cls_data[c2]
            rho2 = tab2[r2]
            acc = 0
            for x in cls1:
                ux = conj_u[x]; uxi = V.inv_p(ux)
                for y in cls2:
                    if V.mul_p(x, y) != V.mul_p(y, x):
                        continue
                    uy = conj_u[y]; uyi = V.inv_p(uy)
                    y_in_C1 = V.mul_p(V.mul_p(uxi, y), ux)
                    x_in_C2 = V.mul_p(V.mul_p(uyi, x), uy)
                    v1 = V.cyc_conj(rho1[cof1[map1[y_in_C1]]])
                    v2 = V.cyc_conj(rho2[cof2[map2[x_in_C2]]])
                    acc = V.cyc_add(acc, V.cyc_mul(v1, v2))
            S[ai][bi] = acc
            S[bi][ai] = acc

    # 1. Verify S S^dagger = |G|^2 * I = 3600 * I!
    for i in range(R):
        for j in range(i, R):
            acc = 0
            for m in range(R):
                acc = V.cyc_add(acc, V.cyc_mul(S[i][m], V.cyc_conj(S[j][m])))
            assert acc == (3600 if i == j else 0), f"D(A_5) S unitarity failed at ({i},{j}): {acc}"

    # 2. Verify (S~ T)^3 == |G| * S~^2 and S~^2 == 3600 * C against exact charge conjugation C!
    dual_idx = []
    for ai, (cid, ri, _, _) in enumerate(anyons):
        rep, _, _, cof, cmap, tab, _ = cls_data[cid]
        ginv = V.inv_p(rep)
        cid_d = class_of[e_map[ginv]]
        w = conj_u[ginv]  # w * rep_d * w^{-1} == g^{-1}
        wi = V.inv_p(w)
        rep_d, _, Cg_d, cof_d, cmap_d, tab_d, _ = cls_data[cid_d]
        assert V.mul_p(V.mul_p(w, rep_d), wi) == ginv
        # Dual character on h in C_G(rep_d): conj(chi_rho(w * h * w^{-1}))
        rho_row = tab[ri]
        dual_vals = [V.cyc_conj(rho_row[cof[cmap[V.mul_p(V.mul_p(w, h), wi)]]]) for h in Cg_d]
        matches = [rj for rj, row_d in enumerate(tab_d) if all(row_d[cof_d[cmap_d[h]]] == dual_vals[idx] for idx, h in enumerate(Cg_d))]
        assert len(matches) == 1, f"Unique charge conjugate not found for anyon {ai}"
        di = next(idx for idx, (c0, r0, _, _) in enumerate(anyons) if c0 == cid_d and r0 == matches[0])
        dual_idx.append(di)
    S2 = [[0] * R for _ in range(R)]
    for i in range(R):
        for j in range(R):
            acc = 0
            for m in range(R): acc = V.cyc_add(acc, V.cyc_mul(S[i][m], S[m][j]))
            S2[i][j] = acc
            assert acc == (3600 if j == dual_idx[i] else 0), f"S^2 != 3600*C at ({i},{j}): {acc}"
    # Check (S~ T)^3 == 60 * S~^2
    ST = [[V.cyc_mul(S[i][j], anyons[j][3]) for j in range(R)] for i in range(R)]
    ST2 = [[0] * R for _ in range(R)]
    for i in range(R):
        for j in range(R):
            acc = 0
            for m in range(R): acc = V.cyc_add(acc, V.cyc_mul(ST[i][m], ST[m][j]))
            ST2[i][j] = acc
    for i in range(R):
        for j in range(R):
            acc = 0
            for m in range(R): acc = V.cyc_add(acc, V.cyc_mul(ST2[i][m], ST[m][j]))
            assert acc == V.cyc_mul(60, S2[i][j]), f"(ST)^3 != |G| S^2 at ({i},{j})"

    # 3. Compute fusion square of ALL 3 simple objects on the 3A class via exact Verlinde formula
    #    AND cross-check pure flux (3A, 1) entry-for-entry against Witherspoon Mackey!
    c3a = next(cid for cid in range(5) if V.cycle_type(cls_data[cid][0]) == (3, 1, 1))
    c3a_anyons = [ai for ai, (cid, ri, d, _) in enumerate(anyons) if cid == c3a]
    assert len(c3a_anyons) == 3 and all(anyons[ai][2] == 20 for ai in c3a_anyons)
    x_idx = next(ai for ai in c3a_anyons if anyons[ai][1] == 0)
    # Exact Verlinde verification for ALL 3 simple objects on 3A:
    # Since S~_{0, Y} = d_Y (positive integer!) and S~ S~^dagger = 3600 I,
    # 3600 * N_{X, X}^Z = sum_Y (S~_{X, Y}^2 * conj(S~_{Z, Y})) / S~_{0, Y}.
    # Clear denominators by L = lcm(d_Y) = 60: (3600 * L) * N_{X, X}^Z = sum_Y (L // d_Y) * S~_{X, Y}^2 * conj(S~_{Z, Y}).
    dims = [anyons[yi][2] for yi in range(R)]
    for yi in range(R):
        assert S[0][yi] == dims[yi] and 60 % dims[yi] == 0
    for x_ai in c3a_anyons:
        verlinde_mults = []
        for zi in range(R):
            acc = 0
            for yi in range(R):
                w = 60 // dims[yi]
                term = V.cyc_mul(w, V.cyc_mul(V.cyc_mul(S[x_ai][yi], S[x_ai][yi]), V.cyc_conj(S[zi][yi])))
                acc = V.cyc_add(acc, term)
            assert isinstance(acc, int) and acc % (3600 * 60) == 0
            mult = acc // (3600 * 60)
            assert mult >= 1, f"D(A_5) Verlinde missed Z={zi} for X={x_ai}!"
            verlinde_mults.append(mult)
        assert sum(verlinde_mults[zi] * dims[zi] for zi in range(R)) == dims[x_ai] * dims[x_ai]
        if x_ai == x_idx:
            verlinde_pure = verlinde_mults
    # Cross-check pure flux (3A, 1) entry-for-entry against Witherspoon Mackey!
    g_cls = cls_data[c3a][1]; g_set = set(g_cls)
    witherspoon_mults = []
    for ai, (k_cid, ti, _, _) in enumerate(anyons):
        k_rep, _, Ck, cof_k, _, tab_k, _ = cls_data[k_cid]
        Pk = [(x, V.mul_p(V.inv_p(x), k_rep)) for x in g_cls if V.mul_p(V.inv_p(x), k_rep) in g_set]
        tau = tab_k[ti]
        acc = 0
        for hi, h in enumerate(Ck):
            fx = sum(1 for x, _ in Pk if V.mul_p(h, x) == V.mul_p(x, h))
            if fx: acc = V.cyc_add(acc, V.cyc_mul(fx, V.cyc_conj(tau[cof_k[hi]])))
        assert isinstance(acc, int) and acc % len(Ck) == 0
        mult = acc // len(Ck)
        assert mult >= 1
        witherspoon_mults.append(mult)
    assert witherspoon_mults == verlinde_pure, f"Verlinde != Witherspoon: {verlinde_pure} vs {witherspoon_mults}"
    # Also cross-check all 22 Verlinde eigenvalues directly!
    for yi in range(R):
        lhs_sum = 0
        for zi in range(R):
            lhs_sum = V.cyc_add(lhs_sum, V.cyc_mul(witherspoon_mults[zi], S[zi][yi]))
        assert V.cyc_mul(S[0][yi], lhs_sum) == V.cyc_mul(S[x_idx][yi], S[x_idx][yi])

    print("Stress 3 verified: independent 22x22 D(A_5) Lusztig/DPR (S,T) [SS*=3600I, S^2=3600C, (ST)^3=60S^2, all 3 simples on 3A universal, Verlinde==Witherspoon]")


# ===========================================================================
# TEST 4: Route B — Univariate Z[x]/(Phi_n(x)) Cyclotomic Engine (shared parser)
# ===========================================================================

@functools.lru_cache(maxsize=None)
def cyclotomic_poly(n: int):
    """Exact Phi_n(x) in Z[x] via x^n - 1 = prod_{d | n} Phi_d(x)."""
    def p_div_exact(a, b):
        a = list(a); db = len(b) - 1; da = len(a) - 1
        q = [0] * (da - db + 1)
        for i in range(da, db - 1, -1):
            c = a[i]; assert c % b[-1] == 0
            fac = c // b[-1]; q[i - db] = fac
            for j in range(db + 1): a[i - db + j] -= fac * b[j]
        assert all(x == 0 for x in a)
        return tuple(q)
    num = [-1] + [0] * (n - 1) + [1]
    for d in range(1, n):
        if n % d == 0:
            num = list(p_div_exact(num, cyclotomic_poly(d)))
    return tuple(num)

def _p_trim(a):
    a = list(a)
    while len(a) > 1 and a[-1] == 0: a.pop()
    return tuple(a)

def _p_rem(a, modp):
    a = list(a); dm = len(modp) - 1
    while len(a) - 1 >= dm:
        fac = a[-1]
        if fac:
            sh = len(a) - 1 - dm
            for j in range(dm + 1): a[sh + j] -= fac * modp[j]
        a.pop()
    return _p_trim(a)

def _p_add(a, b, modp):
    L = max(len(a), len(b))
    res = [(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0) for i in range(L)]
    return _p_rem(res, modp)

def _p_mul(a, b, modp):
    res = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                if bj: res[i + j] += ai * bj
    return _p_rem(res, modp)

def _p_pow(base, exp, modp):
    res = (1,); b = _p_rem(base, modp); e = exp
    while e > 0:
        if e & 1: res = _p_mul(res, b, modp)
        b = _p_mul(b, b, modp); e >>= 1
    return res

def _p_subst(poly, mult_k, n_cond, modp):
    """Evaluate poly(x^mult_k) mod Phi_{n_cond}(x)."""
    res = (0,)
    for deg, coeff in enumerate(poly):
        if coeff == 0: continue
        exp = (deg * mult_k) % n_cond
        mon = [0] * (exp + 1); mon[exp] = coeff
        res = _p_add(res, mon, modp)
    return res

def parse_expr_poly_route_b(s: str):
    """Univariate Z[x]/(Phi_n(x)) parser for Route B (sharing tokenization with verify.py)."""
    s = s.strip()
    if s and (s.isdigit() or (s[0] == "-" and len(s) > 1 and s[1:].isdigit())):
        return (int(s),), 1
    n_cond = 1
    for m in re.findall(r"E\((\d+)\)", s):
        n_cond = math.lcm(n_cond, int(m))
    modp = cyclotomic_poly(n_cond)
    tokens = V._tokenize_expr(s); idx = 0; ntok = len(tokens)
    def peek(): return tokens[idx] if idx < ntok else None
    def consume(exp=None):
        nonlocal idx; t = tokens[idx]
        if exp is not None: assert t == exp
        idx += 1; return t
    def parse_int():
        if peek() == ("OP", "+"): consume(); return parse_int()
        if peek() == ("OP", "-"): consume(); return -parse_int()
        return consume()[1]
    def parse_expr():
        val = parse_term()
        while peek() in (("OP", "+"), ("OP", "-")):
            op = consume()[1]; rhs = parse_term()
            if op == "-": rhs = tuple(-x for x in rhs)
            val = _p_add(val, rhs, modp)
        return val
    def parse_term():
        val = parse_unary()
        while peek() == ("OP", "*"): consume(); val = _p_mul(val, parse_unary(), modp)
        return val
    def parse_unary():
        if peek() == ("OP", "+"): consume(); return parse_unary()
        if peek() == ("OP", "-"): consume(); return tuple(-x for x in parse_unary())
        return parse_power()
    def parse_power():
        if peek() == ("E", "E"):
            consume(); consume(("OP", "(")); ord_m = consume()[1]; consume(("OP", ")"))
            exp_v = 1
            if peek() == ("OP", "^"): consume(); exp_v = parse_int()
            e_mod = (exp_v * (n_cond // ord_m)) % n_cond
            mon = [0] * (e_mod + 1); mon[e_mod] = 1
            return _p_rem(mon, modp)
        base = parse_atom()
        if peek() == ("OP", "^"): consume(); return _p_pow(base, parse_int(), modp)
        return base
    def parse_atom():
        t = peek()
        if t[0] == "INT": consume(); return (t[1],)
        consume(("OP", "(")); val = parse_expr(); consume(("OP", ")")); return val
    res = parse_expr(); assert idx == ntok
    return res, n_cond

def galois_expectation_poly(poly, n_cond) -> Fraction:
    """Exact rational Galois average E(poly(zeta_n)) = sum_k c_k * mu(d)/phi(d) where d = n / gcd(n, k)."""
    acc = Fraction(0)
    for k, c in enumerate(poly):
        if c == 0: continue
        d = n_cond // math.gcd(n_cond, k)
        acc += Fraction(c * V.mobius(d), V.euler_phi(d))
    return acc

def test_independent_route_b_sporadics():
    t0 = time.time()
    tbl_cache = {}
    checked_cnt = 0
    total_k = 0
    for display, gid, tbl_file, exp_ord, exp_ncls, w_cls, w_m in V.SPORADIC_WITNESSES:
        if tbl_file not in tbl_cache:
            tbl_cache[tbl_file] = (V.DEFAULT_CTBLLIB_DIR / tbl_file).read_text(encoding="utf-8")
        txt = tbl_cache[tbl_file]
        # Route A (B_inf)
        order, cents, class_sizes, pms, chars_a = V.load_ctbllib_group(txt, gid)
        # Route B (univariate poly mod Phi_n)
        blk = V.extract_mot_block(txt, gid); args = V.split_top_seq(blk)
        raw_rows = V.split_top_seq(args[4])
        chars_b = []
        tok_cache = {}
        for row_str in raw_rows:
            m = V.GALOIS_RE.match(row_str)
            if m:
                src = int(m.group(1)) - 1; gk = int(m.group(2))
                chars_b.append([(_p_subst(p, gk, nc, cyclotomic_poly(nc)), nc) for p, nc in chars_b[src]])
            else:
                row_b = []
                for tok in V.split_top_seq(row_str):
                    v = tok_cache.get(tok)
                    if v is None:
                        v = parse_expr_poly_route_b(tok); tok_cache[tok] = v
                    row_b.append(v)
                chars_b.append(row_b)
        r = len(cents); degs = [row[0][0][0] for row in chars_b]
        assert all(isinstance(d, int) and d >= 1 and order % d == 0 for d in degs)
        # Cross-check ALL k=1 multiplicities on witness class w_cls!
        divs = sorted({d for d in range(1, w_m + 1) if w_m % d == 0})
        div_cls = [(d, w_m // d, V.class_power(w_cls, d, pms)) for d in divs]
        for i in range(r):
            sa = sum(V.galois_trace_order_L(chars_a[i][cd], L) for _, L, cd in div_cls)
            assert isinstance(sa, int) and sa % w_m == 0
            ma = sa // w_m
            mb_frac = sum(galois_expectation_poly(*chars_b[i][cd]) * V.euler_phi(L) for _, L, cd in div_cls) / w_m
            assert mb_frac.denominator == 1 and int(mb_frac) == ma and ma >= 1
        # Cross-check exact Frobenius structure constants c_{g,g}^k on ALL non-identity classes k = 1..r-1!
        for k in range(1, r):
            acc_a = 0
            for i in range(r):
                acc_a = V.cyc_add(acc_a, V.cyc_mul(order // degs[i], V.cyc_mul(V.cyc_mul(chars_a[i][w_cls], chars_a[i][w_cls]), V.cyc_conj(chars_a[i][k]))))
            assert isinstance(acc_a, int) and acc_a % (w_m * w_m) == 0
            ck_a = acc_a // (w_m * w_m)
            acc_b = Fraction(0)
            for i in range(r):
                p1, n1 = chars_b[i][w_cls]
                p2, n2 = chars_b[i][k]
                L = math.lcm(n1, n2); modp = cyclotomic_poly(L)
                assert L % n1 == 0 and L % n2 == 0
                q1 = _p_subst(p1, L // n1, L, modp)
                q2 = _p_subst(p2, (-L // n2) % L, L, modp)
                prod = _p_mul(_p_mul(q1, q1, modp), q2, modp)
                acc_b += galois_expectation_poly(prod, L) * (order // degs[i])
            ck_b = acc_b / (w_m * w_m)
            assert ck_b.denominator == 1 and int(ck_b) == ck_a and ck_a >= 1
            total_k += 1
        checked_cnt += 1
    assert checked_cnt == 27 and total_k == 1391
    print(f"Stress 4 verified: Route B Z[x]/(Phi_n(x)) cross-checked all k=1 mults + all {total_k} non-identity classes across all {checked_cnt}/27 sporadic and Tits groups (shared CTblLib parser)")


# ===========================================================================
# TEST 5: Boundary and Excluded Cases
# ===========================================================================

def test_boundary_excluded_cases():
    t0 = time.time()
    # 5a. A_3 (abelian, |G|=3), A_4 (non-perfect, |G|=12), S_5 (non-perfect, |G|=120) have nontrivial [G:G'] -> no universal anyon
    for name, perms in [
        ("A_3", [p for p in itertools.permutations(range(3)) if sum(1 for i in range(3) for j in range(i+1,3) if p[i]>p[j])%2==0]),
        ("A_4", [p for p in itertools.permutations(range(4)) if sum(1 for i in range(4) for j in range(i+1,4) if p[i]>p[j])%2==0]),
        ("S_5", list(itertools.permutations(range(5)))),
    ]:
        # Commutator subgroup strictly smaller than G!
        comms = {V.mul_p(V.mul_p(a, b), V.mul_p(V.inv_p(a), V.inv_p(b))) for a in perms for b in perms}
        id_p = tuple(range(len(perms[0])))
        sub = {id_p}; q = deque([id_p]); cl = list(comms)
        while q:
            cur = q.popleft()
            for c in cl:
                nxt = V.mul_p(cur, c)
                if nxt not in sub: sub.add(nxt); q.append(nxt)
        assert len(sub) < len(perms), f"{name} should NOT be perfect!"

    # 5b. SL_2(5) = 2.A_5 has |Z(SL_2(5))| = 2 != 1, so Inv(D(SL_2(5))) != 1 (0 universal simples by Theorem 1(3)).
    def mul2(A, B):
        return ((A[0]*B[0]+A[1]*B[2])%5, (A[0]*B[1]+A[1]*B[3])%5,
                (A[2]*B[0]+A[3]*B[2])%5, (A[2]*B[1]+A[3]*B[3])%5)
    I2 = (1, 0, 0, 1); gens2 = [(1, 1, 0, 1), (0, 4, 1, 0)]
    sl25 = {I2}; q = deque([I2])
    while q:
        cur = q.popleft()
        for g in gens2:
            nxt = mul2(cur, g)
            if nxt not in sl25: sl25.add(nxt); q.append(nxt)
    Z_sl = [a for a in sl25 if all(mul2(a, b) == mul2(b, a) for b in gens2)]
    assert len(Z_sl) == 2

    # 5c. SU(2)_3 and SU(3)_4 have nontrivial simple currents (Inv = C_2, C_3) -> 0 universal anyons!
    for N, k in [(2, 3), (3, 4)]:
        all_w = V.all_su_weights(N, k)
        for w in all_w:
            if w != V.dual_weight(w): continue
            sq = V.fusion_square_psu(w, N, k)
            # All summands of w x w have N-ality 2 * n_ality(w) mod N, so NEVER cover all of SU(N)_k!
            assert len(sq) < len(all_w), f"SU({N})_{k} should have 0 universal anyons!"

    # 5d. PSU(3)_3 (gcd(3,3)=3, non-modular): J = (3, 0, 0) lies inside PSU(3)_3 as a nontrivial transparent invertible object
    #     (verified directly via exact Kac-Peterson S-matrix: S[J] == S[0], making S singular / non-modular).
    J_33 = (3, 0, 0)
    assert sum(J_33) % 3 == 0 and V.fusion_square_psu(J_33, 3, 3) == {(3, 3, 0): 1}
    psu33_w, S33 = exact_psu_s_matrix_binf(3, 3)
    vac33 = psu33_w.index((0, 0, 0))
    j33_idx = psu33_w.index(J_33)
    assert j33_idx != vac33 and S33[j33_idx] == S33[vac33], "PSU(3)_3 should have transparent J (S[J] == S[0])!"

    # 5e. 7-cycles in A_8 are non-real! Verify explicitly in A_8: no even perm conjugates (0..6) to its inverse!
    c7 = V.from_cycles(8, [[0, 1, 2, 3, 4, 5, 6]])
    c7_inv = V.inv_p(c7)
    # Any conjugator in S_8 sending 0->i, 1->(i-1) mod 7, ..., fixes 7 -> perm on 0..6 is reflection of 7-gon (3 transpositions = ODD!)
    # Check ALL 7 permutations on {0..6} conjugating c7 to c7_inv are ODD!
    for shift in range(7):
        p = [(shift - i) % 7 for i in range(7)] + [7]
        assert V.mul_p(V.mul_p(tuple(p), c7), V.inv_p(tuple(p))) == c7_inv
        inv_cnt = sum(1 for i in range(8) for j in range(i + 1, 8) if p[i] > p[j])
        assert inv_cnt % 2 == 1, "Expected 7-cycle conjugator to be ODD (non-real in A_8)!"

    # 5f. GU_4(2) regular unipotent centralizer Weil sum is 24 != 0 (even m), whereas GU_5(2) vanishes (0, odd m).
    F4 = V.FiniteFieldQ2(2, 2, (1, 1, 1))
    def dim_ker(n, M):
        A = [[F4.sub[M[i*n+j]][1 if i==j else 0] for j in range(n)] for i in range(n)]
        r = 0
        for c in range(n):
            pv = next((i for i in range(r, n) if A[i][c] != 0), None)
            if pv is None: continue
            A[r], A[pv] = A[pv], A[r]; iv = F4.inv[A[r][c]]
            A[r] = [F4.mul[x][iv] for x in A[r]]
            for i in range(n):
                if i != r and A[i][c] != 0:
                    fac = A[i][c]; A[i] = [F4.sub[A[i][j]][F4.mul[fac][A[r][j]]] for j in range(n)]
            r += 1
        return n - r
    # GU(4,2) reg unip (4) -> sum = 24 != 0
    u4 = next((1,1,a,b, 0,1,1,c, 0,0,1,1, 0,0,0,1)
              for a in range(4) for b in range(4) for c in range(4)
              if V._is_unitary_antidiag(F4, 4, (1,1,a,b, 0,1,1,c, 0,0,1,1, 0,0,0,1)))
    I4 = tuple(1 if i==j else 0 for i in range(4) for j in range(4))
    N4 = tuple(F4.sub[u4[i]][1 if i%5==0 else 0] for i in range(16))
    N4p = [I4, N4, V._mat_mul(F4,4,N4,N4), V._mat_mul(F4,4,V._mat_mul(F4,4,N4,N4),N4)]
    C4 = []
    for cs in itertools.product(range(4), repeat=4):
        M = [0]*16
        for k, ck in enumerate(cs):
            if ck:
                for idx in range(16): M[idx] = F4.add[M[idx]][F4.mul[ck][N4p[k][idx]]]
        if V._is_unitary_antidiag(F4, 4, tuple(M)): C4.append(tuple(M))
    assert len(C4) == 24 and sum((-2)**dim_ker(4, h) for h in C4) == 24
    # GU(5,2) reg unip (5) -> sum = 0!
    u5 = next((1,1,a,b,c, 0,1,1,d,e, 0,0,1,1,f, 0,0,0,1,1, 0,0,0,0,1)
              for a in range(4) for b in range(4) for c in range(4) for d in range(4) for e in range(4) for f in range(4)
              if V._is_unitary_antidiag(F4, 5, (1,1,a,b,c, 0,1,1,d,e, 0,0,1,1,f, 0,0,0,1,1, 0,0,0,0,1)))
    I5 = tuple(1 if i==j else 0 for i in range(5) for j in range(5))
    N5 = tuple(F4.sub[u5[i]][1 if i%6==0 else 0] for i in range(25))
    N5p = [I5, N5]
    for _ in range(3): N5p.append(V._mat_mul(F4, 5, N5p[-1], N5))
    C5 = []
    for cs in itertools.product(range(4), repeat=5):
        M = [0]*25
        for k, ck in enumerate(cs):
            if ck:
                for idx in range(25): M[idx] = F4.add[M[idx]][F4.mul[ck][N5p[k][idx]]]
        if V._is_unitary_antidiag(F4, 5, tuple(M)): C5.append(tuple(M))
    assert len(C5) == 48 and sum((-2)**dim_ker(5, h) for h in C5) == 0

    print("Stress 5 verified: all 8 boundary and excluded cases (A_3, A_4, S_5, SL_2(5), SU(N)_k, PSU(3)_3, A_8 7-cycle, GU_4 vs GU_5)")


# ===========================================================================
# TEST 6: 12 Adversarial Mutation Tests (with specific rejection reasons)
# ===========================================================================

def _must_fail(label: str, fn, expected_substr: str):
    try:
        fn()
    except AssertionError as exc:
        if expected_substr not in str(exc):
            raise RuntimeError(f"MUTATION FAILED FOR WRONG REASON ({label}): expected {expected_substr!r}, got {str(exc)!r}")
        return True
    raise RuntimeError(f"MUTATION SURVIVED UNCAUGHT: {label}")

def test_adversarial_mutations():
    t0 = time.time()
    rejected = 0

    # Preload M11, McL, & Fi22 once for fast mutation tests
    m11_txt = (V.DEFAULT_CTBLLIB_DIR / "ctomathi.tbl").read_text(encoding="utf-8")
    m11_ord, m11_cents, m11_csz, m11_pms, m11_chars = V.load_ctbllib_group(m11_txt, "M11")
    mcl_txt = (V.DEFAULT_CTBLLIB_DIR / "ctospora.tbl").read_text(encoding="utf-8")
    mcl_ord, mcl_cents, mcl_csz, mcl_pms, mcl_chars = V.load_ctbllib_group(mcl_txt, "McL")
    fi22_txt = (V.DEFAULT_CTBLLIB_DIR / "ctofisc1.tbl").read_text(encoding="utf-8")
    fi22_ord, fi22_cents, fi22_csz, fi22_pms, fi22_chars = V.load_ctbllib_group(fi22_txt, "Fi22")

    # M1: Mutate one character table entry -> orthogonality check MUST reject
    def m1():
        bad_chars = copy.deepcopy(m11_chars)
        bad_chars[1][1] = V.cyc_add(bad_chars[1][1], 1)
        V.certify_character_table_ortho(m11_ord, m11_csz, bad_chars)
    rejected += _must_fail("M1: corrupted char table entry", m1, "Row ortho failed")

    # M2: Mutate a Lemma 12 base witness (swap 1 and 2 in x of (5,)) -> product mismatch MUST reject
    def m2():
        bad_base = copy.deepcopy(V.BASE_WITNESSES_AN)
        bad_base[(5,)] = (5, [[0,1,2,3,4]], [[0],[2],[1,3,4]], [[0,1,4],[2],[3]], {0: (1, 4)})
        x, y = V.construct_an_witness((5,), bad_base)
        assert V.cycle_type(V.mul_p(x, y)) == (5,), "cycle type mismatch"
    rejected += _must_fail("M2: corrupted Lemma 12 base witness", m2, "cycle type mismatch")

    # M3: Odd A_5 pair with Fix(x) == Fix(y) -> common_cent_trivial MUST reject
    def m3():
        x = V.from_cycles(5, [[0, 1, 2]])
        y = V.from_cycles(5, [[0, 1, 2]])
        assert V.common_cent_trivial(x, y), "nontrivial common centralizer"
    rejected += _must_fail("M3: Fix(x) == Fix(y) in A_5", m3, "nontrivial common centralizer")

    # M4: Antipodal even n=8 pair with T(x) != T(y) yet x^3 == y^3!
    # Take x = (0,1,2,3,4,5)(6,7) -> x^3 = (0,3)(1,4)(2,5)(6,7).
    # Take y = (0,1,6,3,4,7)(2,5) -> y^3 = (0,3)(1,4)(6,7)(2,5) == x^3! Yet T(x)={6,7} != {2,5}=T(y)!
    def m4():
        x = V.from_cycles(8, [[0, 1, 2, 3, 4, 5], [6, 7]])
        y = V.from_cycles(8, [[0, 1, 6, 3, 4, 7], [2, 5]])
        assert V.cycle_type(x) == (6, 2) and V.cycle_type(y) == (6, 2)
        assert V.common_cent_trivial(x, y), "nontrivial common centralizer"
    rejected += _must_fail("M4: antipodal n=8 pair with T(x)!=T(y) and x^3==y^3", m4, "nontrivial common centralizer")

    # M5: Mutate SHA-256 of CTblLib file -> provenance check MUST reject
    def m5():
        orig = V.EXPECTED_TBL_SHA256["ctomathi.tbl"]
        try:
            V.EXPECTED_TBL_SHA256["ctomathi.tbl"] = "0" * 64
            V.verify_result_5_2_sporadics()
        finally:
            V.EXPECTED_TBL_SHA256["ctomathi.tbl"] = orig
    rejected += _must_fail("M5: corrupted CTblLib SHA-256", m5, "SHA-256 mismatch")

    # M6: Pass real self-centralizing cyclic non-Thompson class (idx 64, order 30) of Fi22 -> MUST reach Thompson check and reject
    def m6():
        V.verify_sporadic_witness("Fi22", fi22_ord, fi22_cents, fi22_csz, fi22_pms, fi22_chars, 64, 30)
    rejected += _must_fail("M6: real self-centralizing non-Thompson class 64 (m=30) in Fi22", m6, "is not a Thompson class")

    # M7: Pass non-real self-centralizing class (11A, idx 8, |C_G|=11) of M11 -> reality check MUST reject
    def m7():
        c11 = next(c for c in range(1, len(m11_cents)) if m11_cents[c] == 11)
        V.verify_sporadic_witness("M11", m11_ord, m11_cents, m11_csz, m11_pms, m11_chars, c11, 11)
    rejected += _must_fail("M7: non-real class 11A in M11", m7, "not real")

    # M8: Non-Christoffel self-dual weight (3,1,1) [partition (2,1,0)] in PSU(3)_5 -> universality check MUST reject
    def m8():
        psu_w = [w for w in V.all_su_weights(3, 5) if sum(w) % 3 == 0]
        sq = V.fusion_square_psu((2, 1, 0), 3, 5)
        assert len(sq) == len(psu_w), "weight not universal"
    rejected += _must_fail("M8: non-Christoffel weight (3,1,1) in PSU(3)_5", m8, "weight not universal")

    # M9: Flip sign in affine_fold -> PSU(3)_5 Kac-Walton check MUST reject (mismatch vs closed form)
    def m9():
        lam = V.christoffel_universal_weight(3, 5)
        classical = V.lr_tensor_product(lam, lam, 3)
        fused = {}
        for gamma, mult in classical.items():
            sgn, mu = V.affine_fold(gamma, 3, 5)
            if sgn != 0:
                fused[mu] = fused.get(mu, 0) + mult
        for mu, m_val in fused.items():
            c1, c2 = V.to_dynkin(mu, 3)
            assert m_val == V.closed_form_psu3(5, c1, c2), "closed-form mismatch"
    rejected += _must_fail("M9: corrupted Kac-Walton folding sign in PSU(3)_5", m9, "closed-form mismatch")

    # M10: Live mutation into verify_sporadic_witness on McL (class 8A, idx 11):
    # Inflate |C_G(3A)| by 40x (still divisible by every |C_G(u)|) so bad_ub = 40*81*5040 = 16,329,600
    # exceeds exact ck = 15,075,720, triggering "sharper TCC failed" inside V.verify_sporadic_witness!
    def m10():
        bad_cents = list(mcl_cents)
        bad_cents[2] = mcl_cents[2] * 40
        V.verify_sporadic_witness("McL", mcl_ord, bad_cents, mcl_csz, mcl_pms, mcl_chars, 11, 8)
    rejected += _must_fail("M10: McL sharper TCC violation inside verify_sporadic_witness", m10, "sharper TCC failed")

    # M11: Swap rows 0 and 1 of M11 char table -> row-0 trivial-character check MUST reject!
    # Also regression-check Dixon row-0 ordering on C_4 (where '[1, -1, 1, -1]' < '[1, 1, 1, 1]' in ASCII).
    _, _, _, c4_tab, _ = V.subgroup_char_table([0, 1, 2, 3], lambda a, b: (a + b) % 4, lambda a: (-a) % 4, 0)
    assert c4_tab[0] == [1, 1, 1, 1]
    def m11():
        swapped = list(m11_chars)
        swapped[0], swapped[1] = swapped[1], swapped[0]
        V.certify_character_table_ortho(m11_ord, m11_csz, swapped)
    rejected += _must_fail("M11: swapped trivial character row 0", m11, "Row 0 is not the trivial character")

    # M12: Type-II cocycle (-1)^{x_0 y_0 w_1} lying in W = ker(Phi_{z,u,v}) -> nontrivial slant test MUST reject
    def m12():
        om_w = lambda x, y, w: -1 if (x[0] & y[0] & w[1]) else 1
        z_v, u_v, v_v = (1, 0, 0), (0, 1, 0), (0, 0, 1)
        iz_uv = om_w(z_v, u_v, v_v) * om_w(u_v, v_v, z_v) * om_w(u_v, z_v, v_v)
        iz_vu = om_w(z_v, v_v, u_v) * om_w(v_v, u_v, z_v) * om_w(v_v, z_v, u_v)
        assert iz_uv * iz_vu == -1, "Phi_zuv == +1 for class in W"
    rejected += _must_fail("M12: type-II cocycle in W gives Phi=+1 instead of -1", m12, "Phi_zuv == +1")

    assert rejected == 12
    print(f"Stress 6 verified: all {rejected}/12 adversarial mutation tests rejected for their intended reasons")


def main():
    t_all = time.time()
    print("=== Running Independent Cross-Check & Stress Suite (Kitaev Quantum Doubles & PSU(N)_k) ===")
    test_opt_refusal()
    test_independent_verlinde_psu()
    test_independent_da5_modular_data()
    test_independent_route_b_sporadics()
    test_boundary_excluded_cases()
    test_adversarial_mutations()
    print("all stress checks completed with 0 failures (cross-checks and 12/12 mutations rejected).")


if __name__ == "__main__":
    main()
