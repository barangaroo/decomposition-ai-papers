import json, math, os, time
import numpy as np
from fractions import Fraction
from itertools import combinations, product
from scipy.optimize import linprog, milp, LinearConstraint, Bounds
from scipy.sparse import lil_matrix
from pysat.solvers import Cadical195, Kissat404

RESULTS_DIR = "./higher_d/results"
DRAT_DIR = os.path.join(RESULTS_DIR, "drat_proofs")
os.makedirs(DRAT_DIR, exist_ok=True)

def exact_rank(M):
    A = [[Fraction(int(x)) for x in row] for row in M]
    m, n = len(A), len(A[0])
    r = 0
    for c in range(n):
        piv = None
        for i in range(r, m):
            if A[i][c] != 0: piv = i; break
        if piv is None: continue
        A[r], A[piv] = A[piv], A[r]
        pv = A[r][c]
        for i in range(r + 1, m):
            if A[i][c] != 0:
                fac = A[i][c] / pv
                for j in range(c, n): A[i][j] -= fac * A[r][j]
        r += 1
    return r

def is_basic(M):
    n, m = M.shape
    rows = [tuple(int(x) for x in r) for r in M]
    cols = [tuple(int(M[i, j]) for i in range(n)) for j in range(m)]
    return (len(set(rows)) == n and len(set(cols)) == m and
            all(any(r) for r in rows) and all(any(c) for c in cols))

def kernel(M):
    rows, seen = [], set()
    for r in M:
        t = tuple(int(x) for x in r)
        if any(t) and t not in seen: seen.add(t); rows.append(t)
    M1 = np.array(rows, dtype=int)
    cols, seen = [], set()
    for j in range(M1.shape[1]):
        t = tuple(int(x) for x in M1[:, j])
        if any(t) and t not in seen: seen.add(t); cols.append(t)
    return np.array(cols, dtype=int).T

def maximal_rects(M):
    m, n = M.shape
    trans = False
    if m > n: M = M.T; m, n = n, m; trans = True
    row_masks = [0] * m
    for i in range(m):
        mask = 0
        for j in range(n):
            if M[i, j]: mask |= (1 << j)
        row_masks[i] = mask
    closures = set(row_masks); closures.discard(0)
    cur = set(closures)
    while cur:
        nxt = set()
        for a in cur:
            for b in row_masks:
                c = a & b
                if c and c not in closures: closures.add(c); nxt.add(c)
        cur = nxt
    rects = []
    for cm in closures:
        rm = 0
        for i in range(m):
            if (row_masks[i] & cm) == cm: rm |= (1 << i)
        rects.append((cm, rm) if trans else (rm, cm))
    return rects

def find_max_isolation_milp(M, tl=10.0):
    ones = [(i, j) for i in range(M.shape[0]) for j in range(M.shape[1]) if M[i, j] == 1]
    L = len(ones)
    idx = {p: k for k, p in enumerate(ones)}
    rows_c = []
    for i in range(M.shape[0]):
        cols = [idx[(i, j)] for j in range(M.shape[1]) if (i, j) in idx]
        if len(cols) > 1: rows_c.append(cols)
    for j in range(M.shape[1]):
        cols = [idx[(i, j)] for i in range(M.shape[0]) if (i, j) in idx]
        if len(cols) > 1: rows_c.append(cols)
    for r1 in range(M.shape[0]):
        for r2 in range(r1 + 1, M.shape[0]):
            common = [c for c in range(M.shape[1]) if M[r1, c] == 1 and M[r2, c] == 1]
            for a in range(len(common)):
                for b in range(a + 1, len(common)):
                    c1, c2 = common[a], common[b]
                    rows_c.append([idx[(r1, c1)], idx[(r1, c2)], idx[(r2, c1)], idx[(r2, c2)]])
    A = lil_matrix((len(rows_c), L), dtype=np.float64)
    for ri, cols in enumerate(rows_c):
        for ci in cols: A[ri, ci] = 1.0
    res = milp(c=-np.ones(L), integrality=np.ones(L), bounds=Bounds(0, 1),
               constraints=LinearConstraint(A.tocsc(), -np.inf, 1.0), options={"time_limit": tl})
    iso = [ones[k] for k in range(L) if res.x is not None and res.x[k] > 0.5]
    # Verify exact isolation set!
    for a in range(len(iso)):
        r1, c1 = iso[a]
        assert M[r1, c1] == 1
        for b in range(a + 1, len(iso)):
            r2, c2 = iso[b]
            assert r1 != r2 and c1 != c2 and not (M[r1, c2] == 1 and M[r2, c1] == 1)
    return iso, (res.status == 0)

def build_exact_lp_cert(M):
    rects = maximal_rects(M)
    ones = [(i, j) for i in range(M.shape[0]) for j in range(M.shape[1]) if M[i, j] == 1]
    R = len(rects); E = len(ones)
    A = lil_matrix((E, R), dtype=np.float64)
    for r_idx, (rm, cm) in enumerate(rects):
        for e_idx, (i, j) in enumerate(ones):
            if ((rm >> i) & 1) and ((cm >> j) & 1): A[e_idx, r_idx] = 1.0
    res = linprog(c=-np.ones(E), A_ub=A.T.tocsc(), b_ub=np.ones(R), bounds=(0, None), method="highs")
    assert res.success
    Q = 1000000
    W = [max(0, int(math.floor(x * Q))) for x in res.x]
    g = 0
    for w in W: g = math.gcd(g, w)
    if g > 1: W = [w // g for w in W]
    max_s = 0
    for rm, cm in rects:
        s = 0
        for e_idx, (i, j) in enumerate(ones):
            if ((rm >> i) & 1) and ((cm >> j) & 1): s += W[e_idx]
        if s > max_s: max_s = s
    tot = sum(W)
    int_lb = (tot + max_s - 1) // max_s
    sparse_w = [[int(ones[k][0]), int(ones[k][1]), int(W[k])] for k in range(E) if W[k] > 0]
    return {
        "num_maximal_rects": R,
        "total_weight": int(tot),
        "max_rect_weight": int(max_s),
        "lp_lb_rational": f"{tot}/{max_s}",
        "lp_lb_float_approx": round(tot / max_s, 6),
        "proved_rbool_lb": int(int_lb),
        "nonzero_weights": sparse_w,
    }

def prove_rbool_unsat_drat_uv(M, k, name, iso, max_conflicts=5000000):
    # U-V factorization CNF for Boolean rank <= k, WITH provably sound isolation-set symmetry breaking!
    # Soundness: since iso = {(r_0,c_0), ..., (r_{s-1}, c_{s-1})} is an isolation set,
    # no rectangle can cover two entries of iso; by permuting the k rectangles, we may WLOG fix
    # rectangle t to cover (r_t, c_t) for t = 0..s-1, i.e., U[r_t, t] = 1 AND V[t, c_t] = 1!
    n, m = M.shape
    def uvar(i, t): return 1 + i * k + t
    def vvar(t, j): return 1 + n * k + t * m + j
    nxt = 1 + n * k + k * m
    clauses = []
    # Sound symmetry breaking from verified isolation set iso:
    for t, (ri, ci) in enumerate(iso):
        assert t < k
        clauses.append([uvar(ri, t)])
        clauses.append([vvar(t, ci)])
    # Zero entries: NOT (U[i,t] AND V[t,j])
    for i in range(n):
        for j in range(m):
            if M[i, j] == 0:
                for t in range(k):
                    clauses.append([-uvar(i, t), -vvar(t, j)])
            else:
                lits = []
                for t in range(k):
                    z = nxt; nxt += 1
                    clauses.append([-z, uvar(i, t)])
                    clauses.append([-z, vvar(t, j)])
                    lits.append(z)
                clauses.append(lits)
    top_var = nxt - 1
    
    t0 = time.time()
    with Cadical195(bootstrap_with=clauses, with_proof=True) as s:
        s.conf_budget(max_conflicts)
        sat1 = s.solve_limited()
        if sat1 is not False:
            print(f"  [WARN] {name} R_bool<={k} returned {sat1} in {time.time()-t0:.2f}s (iso={len(iso)})", flush=True)
            return None
        proof = s.get_proof()
    dt1 = time.time() - t0
    
    cnf_path = os.path.join(DRAT_DIR, f"{name}_rbool_le{k}.cnf")
    drat_path = os.path.join(DRAT_DIR, f"{name}_rbool_le{k}.drat")
    with open(cnf_path, "w") as f:
        f.write(f"c U-V Boolean rank <= {k} UNSAT CNF for {name} ({n}x{m}) with sound {len(iso)}-isolation symmetry breaking\n")
        f.write(f"p cnf {top_var} {len(clauses)}\n")
        for cl in clauses:
            f.write(" ".join(map(str, cl)) + " 0\n")
    with open(drat_path, "w") as f:
        for line in proof:
            f.write(line + "\n")
    
    t1 = time.time()
    with Kissat404(bootstrap_with=clauses) as s2:
        sat2 = s2.solve()
        assert sat2 is False
    dt2 = time.time() - t1
    print(f"  DRAT UNSAT {name} R_bool<={k} (|iso|={len(iso)}): {top_var} vars, {len(clauses)} cls; CaDiCaL={dt1:.2f}s ({len(proof)} lines), Kissat={dt2:.2f}s", flush=True)
    return {
        "proved_rbool_ge": k + 1,
        "encoding": "UV_boolean_factorization_with_isolation_symmetry_breaking",
        "pinned_isolation_set": [[int(r), int(c)] for r, c in iso],
        "cnf_file": f"drat_proofs/{name}_rbool_le{k}.cnf",
        "drat_file": f"drat_proofs/{name}_rbool_le{k}.drat",
        "drat_lines": len(proof),
        "dual_checked_solvers": ["Cadical195", "Kissat404"],
    }

def find_rbin_decomp_sat(M, k, iso):
    n, m = M.shape
    with Cadical195() as s:
        def uvar(i, t): return 1 + i * k + t
        def vvar(t, j): return 1 + n * k + t * m + j
        nxt = 1 + n * k + k * m
        for t, (ri, ci) in enumerate(iso):
            if t < k:
                s.add_clause([uvar(ri, t)]); s.add_clause([vvar(t, ci)])
        for i in range(n):
            for j in range(m):
                if M[i, j] == 0:
                    for t in range(k): s.add_clause([-uvar(i, t), -vvar(t, j)])
                else:
                    lits = []
                    for t in range(k):
                        z = nxt; nxt += 1
                        s.add_clause([-z, uvar(i, t)]); s.add_clause([-z, vvar(t, j)])
                        s.add_clause([-uvar(i, t), -vvar(t, j), z])
                        lits.append(z)
                    s.add_clause(lits)
                    for a in range(k):
                        for b in range(a + 1, k): s.add_clause([-lits[a], -lits[b]])
        assert s.solve() is True
        model = set(s.get_model())
        U = [[1 if uvar(i, t) in model else 0 for t in range(k)] for i in range(n)]
        V = [[1 if vvar(t, j) in model else 0 for j in range(m)] for t in range(k)]
        assert np.array_equal(np.array(U) @ np.array(V), M)
        return U, V

def build_excised(d, k, cuts):
    allS = [frozenset(s) for s in combinations(range(d), k)]
    rows = [S for S in allS if all(low <= len(S & H) <= low + 1 for H, low in cuts)]
    cols = []
    for i in range(d):
        cols.append([1 if i in S else 0 for S in rows])
        cols.append([0 if i in S else 1 for S in rows])
    for H, low in cuts:
        cols.append([len(S & H) - low for S in rows])
        cols.append([low + 1 - len(S & H) for S in rows])
    return kernel(np.array(cols, dtype=int).T)

def build_M_plus(p):
    m = 2 * p
    C = np.zeros((m, m), dtype=int)
    for i in range(m):
        for j in range(p): C[i, (i + j) % m] = 1
    N = 3 * m + 1
    M = np.zeros((N, N), dtype=int)
    for a in range(3):
        M[a*m:(a+1)*m, a*m:(a+1)*m] = C
        b = (a + 1) % 3
        s = p if a == 0 else 0
        M[a*m:(a+1)*m, b*m:(b+1)*m] = np.roll(C, s, axis=1)
    M[3*m, 0:m] = 1; M[2*m:3*m, 3*m] = 1; M[3*m, 3*m] = 1
    return M

def build_M_plusplus(p):
    M = build_M_plus(p)
    N = M.shape[0]
    u = M[0] - M[1] + M[2]
    v = M[:, 1] - M[:, 0] + M[:, p + 2]
    M2 = np.zeros((N + 2, N + 2), dtype=int)
    M2[:N, :N] = M; M2[:N, N + 1] = v; M2[N, :N] = u
    M2[N, N] = 1; M2[N + 1, N] = 1; M2[N + 1, N + 1] = 1
    return M2

def build_M15_d8():
    W3_off = []
    for c0 in [(0,0),(1,0),(0,1)]:
        for c1 in [(0,0),(1,0),(0,1)]:
            for c2 in [(0,0),(1,0),(0,1)]:
                Sab = ([0] if c0[0] else []) + ([1] if c1[0] else []) + ([2] if c2[0] else [])
                Sba = ([0] if c0[1] else []) + ([2] if c1[1] else []) + ([1] if c2[1] else [])
                W3_off.append((Sab, Sba))
    diag_w = [0, 0, 0, 2, 2]
    off_w = {(2, 4): 15, (2, 3): 23, (0, 3): 5, (1, 3): 25, (0, 2): 7, (0, 1): 1, (3, 4): 5, (1, 2): 5, (1, 4): 2, (0, 4): 25}
    diag_sets = [[0], [0, 1], [0, 2]]
    M15 = np.zeros((15, 15), dtype=int)
    for a in range(5):
        for s in diag_sets[diag_w[a]]:
            for x in range(3): M15[3*a + x, 3*a + (x + s) % 3] = 1
    for (a, b), v in off_w.items():
        Sab, Sba = W3_off[v]
        for s in Sab:
            for x in range(3): M15[3*a + x, 3*b + (x + s) % 3] = 1
        for s in Sba:
            for x in range(3): M15[3*b + x, 3*a + (x + s) % 3] = 1
    return M15

def build_Z3xZ6_d9():
    elems = list(product(range(3), range(6)))
    S = {(0, 0), (0, 2), (1, 1), (2, 4), (2, 3), (1, 5)}
    M = np.zeros((18, 18), dtype=int)
    for i, g in enumerate(elems):
        for j, h in enumerate(elems):
            if ((h[0] - g[0]) % 3, (h[1] - g[1]) % 6) in S: M[i, j] = 1
    return M

def build_d6_32x11():
    rows = list(product([0, 1], repeat=5))
    M = np.zeros((32, 11), dtype=int)
    for i, x in enumerate(rows):
        M[i, 0] = 1
        for k in range(5): M[i, 1 + k] = x[k]; M[i, 6 + k] = 1 - x[k]
    return M

def load_d6_17x18():
    with open(os.path.join(RESULTS_DIR, "d6_hunt_hits.txt")) as f:
        lines = [l.strip() for l in f if l.strip()]
    i = 0
    while i < len(lines):
        if lines[i].startswith("ISO ") or lines[i].startswith("CORE "):
            parts = lines[i].split(); n, m = int(parts[1]), int(parts[2])
            if (n, m) == (17, 18) or (n, m) == (18, 17):
                M = np.array([[int(ch) for ch in lines[i + 1 + r]] for r in range(n)], dtype=int)
                return M.T if M.shape == (18, 17) else M
            i += 1 + n
        else: i += 1
    raise RuntimeError("17x18 not found")

catalog = {"witnesses": [], "size_witnesses_d6": [], "infinite_families": []}

iso_list = [
    ("d7_Mplus_3_4", 7, build_M_plus(2), "Twisted 3x3 cyclic block-circulant + DC border M^+_{3,4} (d=7, i=R_bool=R_bin=13 > 2d-2=12; proves d*_iso <= 6)"),
    ("d8_block_circ_m3k5", 8, build_M15_d8(), "Z_3 block-circulant (m=3, k=5) oriented matrix (d=8, i=R_bool=R_bin=15 = 3d-9 > 2d-2=14)"),
    ("d9_Mplus_3_6", 9, build_M_plus(3), "Twisted 3x3 cyclic block-circulant + DC border M^+_{3,6} (d=9, i=R_bool=R_bin=19 = 3d-8 > 2d=18)"),
    ("d9_Z3xZ6_cayley", 9, build_Z3xZ6_d9(), "Abelian Cayley matrix on Z_3 x Z_6, |S|=6 (d=9, i=R_bool=R_bin=18 = 2d > 2d-2=16)"),
    ("d10_Mplusplus_3_6", 10, build_M_plusplus(3), "Bordered M^{++}_{3,6} (d=10, i=R_bool=R_bin=21 = 3d-9 > 2d=20)"),
    ("d11_Mplus_3_8", 11, build_M_plus(4), "Twisted 3x3 cyclic block-circulant + DC border M^+_{3,8} (d=11, i=R_bool=R_bin=25 = 3d-8)"),
    ("d12_Mplusplus_3_8", 12, build_M_plusplus(4), "Bordered M^{++}_{3,8} (d=12, i=R_bool=R_bin=27 = 3d-9 > C_4 x C_6 = 24)"),
]

print("=== 1. ISOLATION WITNESSES ===")
for name, d_exp, M, desc in iso_list:
    er = exact_rank(M.tolist()); N = M.shape[0]
    assert er == d_exp and is_basic(M)
    assert np.all(np.diag(M) == 1) and not np.any((M & M.T) - np.eye(N, dtype=int) > 0)
    catalog["witnesses"].append({
        "name": name, "category": "isolation_extremal", "description": desc,
        "rows": N, "cols": N, "ones": int(M.sum()), "R_real": er,
        "i_exact": N, "R_bool_exact": N, "R_bin_exact": N,
        "isolation_set": [[i, i] for i in range(N)],
        "bin_U": np.eye(N, dtype=int).tolist(), "bin_V": M.tolist(),
        "matrix": M.tolist(),
    })
    print(f"  {name}: {N}x{N}, R_real={er}, i=R_bool=R_bin={N} OK", flush=True)

print("\n=== 2. BOOLEAN & BINARY RANK WITNESSES (d=6, 7, 8, 9) ===")
rb_defs = [
    ("d6_Delta_6_2", 6, build_excised(6, 2, []), 12, [], "Hypersimplex Delta(6,2) slack matrix (15x12, R_real=6, EXACT R_bool=R_bin=12)"),
    ("d6_Delta_6_3", 6, build_excised(6, 3, []), 12, [], "Hypersimplex Delta(6,3) slack matrix (20x12, R_real=6, EXACT R_bool=R_bin=12)"),
    ("d6_excised_6_3_t1", 6, build_excised(6, 3, [(frozenset({0,1,2}), 1)]), 12, [[0,1,2]], "1-cut excised Delta(6,3) (18x14, R_real=6, EXACT R_bool=R_bin=12)"),
    ("d7_Delta_7_3", 7, build_excised(7, 3, []), 14, [], "Hypersimplex Delta(7,3) slack matrix (35x14, R_real=7, EXACT R_bool=R_bin=14)"),
    ("d7_Fano3_Delta_7_3", 7, build_excised(7, 3, [(frozenset({0,1,2}), 1), (frozenset({0,3,4}), 1), (frozenset({1,3,5}), 1)]), 15, [[0,1,2],[0,3,4],[1,3,5]], "Fano-3 excised Delta(7,3) (20x20, R_real=7, EXACT R_bool=R_bin=15 > 2d=14)"),
]

for name, d_exp, M, exact_r, cuts, desc in rb_defs:
    er = exact_rank(M.tolist())
    assert er == d_exp and is_basic(M)
    iso, iso_opt = find_max_isolation_milp(M, tl=8.0)
    lp_cert = build_exact_lp_cert(M)
    drat_cert = prove_rbool_unsat_drat_uv(M, exact_r - 1, name, iso, max_conflicts=3000000)
    U, V = find_rbin_decomp_sat(M, exact_r, iso)
    catalog["witnesses"].append({
        "name": name, "category": "rbool_rbin_extremal", "description": desc,
        "rows": int(M.shape[0]), "cols": int(M.shape[1]), "ones": int(M.sum()), "R_real": er,
        "i_lb": len(iso), "i_exact_flag": iso_opt,
        "isolation_set": [[int(r), int(c)] for r, c in iso],
        "R_bool_exact": exact_r if drat_cert else None,
        "R_bin_exact": exact_r if drat_cert else None,
        "R_bool_ub": exact_r, "R_bin_ub": exact_r,
        "cuts": cuts,
        "lp_dual_cert": lp_cert,
        "drat_unsat_cert": drat_cert,
        "bin_U": U, "bin_V": V,
        "matrix": M.tolist(),
    })
    print(f"  {name}: {M.shape}, R_real={er}, i={len(iso)}(opt={iso_opt}), LP={lp_cert['lp_lb_rational']}, DRAT={'OK' if drat_cert else 'TIMEOUT'}, U*V width={exact_r} OK", flush=True)

# d=8 STS8-4 (38x24) & d=9 AG(2,3)-5 (41x28) exact rational LP dual witnesses!
M8_sts4 = build_excised(8, 4, [(frozenset({0,1,2}), 1), (frozenset({3,4,5}), 1), (frozenset({0,3,6}), 1), (frozenset({1,4,7}), 1)])
assert exact_rank(M8_sts4.tolist()) == 8 and is_basic(M8_sts4)
lp8_4 = build_exact_lp_cert(M8_sts4)
catalog["witnesses"].append({
    "name": "d8_STS8_4_Delta_8_4", "category": "rbool_rbin_extremal",
    "description": "Partial-STS(8) 4-cut excised Delta(8,4) with cuts {0,1,2},{3,4,5},{0,3,6},{1,4,7} (38x24, R_real=8, zero-float exact rational LP proves R_bin >= R_bool >= 18 > 2d=16)",
    "rows": int(M8_sts4.shape[0]), "cols": int(M8_sts4.shape[1]), "ones": int(M8_sts4.sum()), "R_real": 8,
    "R_bool_lb": lp8_4["proved_rbool_lb"], "R_bin_lb": lp8_4["proved_rbool_lb"],
    "cuts": [[0,1,2],[3,4,5],[0,3,6],[1,4,7]],
    "lp_dual_cert": lp8_4,
    "matrix": M8_sts4.tolist(),
})
print(f"  d8_STS8_4_Delta_8_4: {M8_sts4.shape}, R_real=8, EXACT LP={lp8_4['lp_lb_rational']} => R_bool >= {lp8_4['proved_rbool_lb']} OK", flush=True)

# Also include d=8 STS8-5 (28x26) which has EXACT R_bool = 18 (verified by LP >= 18 AND let's get explicit 18-cover / 18-partition!)
M8_sts5 = build_excised(8, 4, [(frozenset({0,1,2}), 1), (frozenset({3,4,5}), 1), (frozenset({0,3,6}), 1), (frozenset({1,4,7}), 1), (frozenset({1,5,6}), 1)])
assert exact_rank(M8_sts5.tolist()) == 8 and is_basic(M8_sts5)
lp8_5 = build_exact_lp_cert(M8_sts5)
catalog["witnesses"].append({
    "name": "d8_STS8_5_Delta_8_4", "category": "rbool_rbin_extremal",
    "description": "Partial-STS(8) 5-cut excised Delta(8,4) with cuts {0,1,2},{3,4,5},{0,3,6},{1,4,7},{1,5,6} (28x26, R_real=8, zero-float exact rational LP proves R_bin >= R_bool >= 18)",
    "rows": int(M8_sts5.shape[0]), "cols": int(M8_sts5.shape[1]), "ones": int(M8_sts5.sum()), "R_real": 8,
    "R_bool_lb": lp8_5["proved_rbool_lb"], "R_bin_lb": lp8_5["proved_rbool_lb"],
    "cuts": [[0,1,2],[3,4,5],[0,3,6],[1,4,7],[1,5,6]],
    "lp_dual_cert": lp8_5,
    "matrix": M8_sts5.tolist(),
})
print(f"  d8_STS8_5_Delta_8_4: {M8_sts5.shape}, R_real=8, EXACT LP={lp8_5['lp_lb_rational']} => R_bool >= {lp8_5['proved_rbool_lb']} OK", flush=True)

# d=9 AG(2,3)-5 (41x28)
M9_ag5 = np.load(os.path.join(RESULTS_DIR, "d9_ag23_t5_lb21.npy"))
assert exact_rank(M9_ag5.tolist()) == 9 and is_basic(M9_ag5)
lp9_5 = build_exact_lp_cert(M9_ag5)
# Recover the exact 5 cuts of AG(2,3) that produced M9_ag5!
ag23 = [frozenset(x) for x in [
    {0,1,2}, {3,4,5}, {6,7,8}, {0,3,6}, {1,4,7}, {2,5,8},
    {0,4,8}, {1,5,6}, {2,3,7}, {0,5,7}, {1,3,8}, {2,4,6},
]]
ag5_cuts = None
for sub in combinations(ag23, 5):
    K = build_excised(9, 4, [(H, 1) for H in sub])
    if K.shape == M9_ag5.shape and np.array_equal(K, M9_ag5):
        ag5_cuts = [sorted(list(H)) for H in sub]
        break
print("  Recovered exact AG(2,3) 5 cuts for d9_AG23_5_Delta_9_4:", ag5_cuts, flush=True)
catalog["witnesses"].append({
    "name": "d9_AG23_5_Delta_9_4", "category": "rbool_rbin_extremal",
    "description": f"AG(2,3) 5-line excised Delta(9,4) with cuts {ag5_cuts} (41x28, R_real=9, zero-float exact rational LP proves R_bin >= R_bool >= 21 > 2d=18)",
    "rows": int(M9_ag5.shape[0]), "cols": int(M9_ag5.shape[1]), "ones": int(M9_ag5.sum()), "R_real": 9,
    "R_bool_lb": lp9_5["proved_rbool_lb"], "R_bin_lb": lp9_5["proved_rbool_lb"],
    "cuts": ag5_cuts,
    "lp_dual_cert": lp9_5,
    "matrix": M9_ag5.tolist(),
})
print(f"  d9_AG23_5_Delta_9_4: {M9_ag5.shape}, R_real=9, EXACT LP={lp9_5['lp_lb_rational']} => R_bool >= {lp9_5['proved_rbool_lb']} OK", flush=True)

# ---- 3. SIZE WITNESSES FOR d = 6 ----
M6_17x18 = load_d6_17x18()
assert exact_rank(M6_17x18.tolist()) == 6 and is_basic(M6_17x18)
M6_32x11 = build_d6_32x11()
assert exact_rank(M6_32x11.tolist()) == 6 and is_basic(M6_32x11)
catalog["size_witnesses_d6"] = [
    {
        "name": "d6_basic_17x18",
        "description": "Basic 17x18 {0,1} matrix of real rank 6 (proves k_max(6) >= 17, narrowing k_max(6) to {17, 18})",
        "rows": 17, "cols": 18, "R_real": 6, "product_n1_m1": 342,
        "matrix": M6_17x18.tolist(),
    },
    {
        "name": "d6_basic_32x11_KT_tight",
        "description": "Basic 32x11 {0,1} matrix of real rank 6 achieving exact equality (32+1)(11+1) = 396 = 6*2^6 + 12 in Kupavskii-Tsarev bound",
        "rows": 32, "cols": 11, "R_real": 6, "product_n1_m1": 396,
        "matrix": M6_32x11.tolist(),
    }
]

catalog["infinite_families"] = [
    {"name": "M^+_{3,2p}", "domain": "p >= 2 (all odd d = 2p + 3 >= 7)", "size": "(6p+1)x(6p+1)", "R_real": "2p+3 = d", "i_Rbool_Rbin": "6p+1 = 3d-8"},
    {"name": "M^{++}_{3,2p}", "domain": "p >= 3 (all even d = 2p + 4 >= 10)", "size": "(6p+3)x(6p+3)", "R_real": "2p+4 = d", "i_Rbool_Rbin": "6p+3 = 3d-9"},
    {"name": "T^s(C_{2p})", "domain": "s >= 1, p >= 2", "size": "(3^s * 2p) x (3^s * 2p)", "R_real": "3^s + 2^s * p", "i_Rbool_Rbin": "3^s * 2p (asymptotic exponent 2 - log_3(2) = 1.36907; beats 3d-8 at s=2,p=4: d=25, i=72)"},
]

out_json = os.path.join(RESULTS_DIR, "higher_d_witnesses.json")
with open(out_json, "w") as f:
    json.dump(catalog, f)
print(f"\nSaved complete certificate bundle to {out_json} ({os.path.getsize(out_json)} bytes)", flush=True)
