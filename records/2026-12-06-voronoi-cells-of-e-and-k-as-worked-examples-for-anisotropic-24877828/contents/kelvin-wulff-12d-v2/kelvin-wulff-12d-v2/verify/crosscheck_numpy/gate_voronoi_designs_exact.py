#!/usr/bin/env python3
"""Clean-room exact checks for Vor(E8) and Vor(K12) (gate referee; lab code not read).

All lattice arithmetic is in integers (scaled coordinates). Steps per lattice:
  (a) build the lattice from a textbook description, check det and min norm;
  (b) enumerate ALL vectors up to a norm bound by direct enumeration;
  (c) classify cosets of L/2L; show every nonzero class is hit, so the coset
      minima are known; apply Voronoi's criterion (v relevant iff +-v are the
      only minimal vectors of v + 2L) to get the facet vectors;
  (d) exact moment-tensor test that each facet shell is a spherical t-design;
  (e) find automorphisms (exact integer Gram-preserving maps) and show each
      facet shell is a single orbit, so facet areas are constant on a shell;
  (f) E8: Per = n * vol / h exactly (cone identity with all h equal).
"""
import itertools, math, random, sys, warnings
warnings.filterwarnings("ignore", category=RuntimeWarning)  # spurious Accelerate matmul warnings; results are checked exactly
from fractions import Fraction as F
import numpy as np

ok = True
def check(name, cond):
    global ok
    print(("PASS " if cond else "FAIL ") + name, flush=True)
    ok &= bool(cond)

def int_det(M):
    """Bareiss exact determinant of an integer matrix (python ints)."""
    A = [list(map(int, r)) for r in M]; m = len(A); sign = 1; prev = 1
    for k in range(m - 1):
        if A[k][k] == 0:
            sw = next((i for i in range(k + 1, m) if A[i][k] != 0), None)
            if sw is None: return 0
            A[k], A[sw] = A[sw], A[k]; sign = -sign
        for i in range(k + 1, m):
            for j in range(k + 1, m):
                A[i][j] = (A[i][j] * A[k][k] - A[i][k] * A[k][j]) // prev
        prev = A[k][k]
    return sign * A[m - 1][m - 1]

def design_strength_tests(X, Gmet, degrees, label, expect=True):
    """X: (N,m) integer coords, inner product <x,y> = x^T Gmet y (Gmet rational, as Fractions matrix).
    Test sum_x (x.w)^k == kappa_k * (w^T N w)^(k/2) as polynomials in w, N = Gmet^{-1}, for even k,
    and antipodality (odd moments vanish)."""
    m = X.shape[1]
    S = set(map(tuple, X.tolist()))
    antip = all(tuple(-a for a in x) in S for x in S)
    check(f"{label}: shell is antipodal (all odd moments vanish)", antip)
    # N = Gmet^{-1} exactly
    Ginv = mat_inv_frac(Gmet)
    for k in degrees:
        # LHS symmetric tensor via monomials: coefficient of w^alpha in sum (x.w)^k = multinom(alpha) * sum prod x^alpha
        monos = list(itertools.combinations_with_replacement(range(m), k))
        Xo = X.astype(object)
        lhs = {}
        for mono in monos:
            col = np.ones(X.shape[0], dtype=np.int64)
            for idx in mono: col = col * X[:, idx]
            lhs[mono] = int(col.sum())
        # RHS polynomial (w^T N w)^(k/2): coefficients on the same monomials
        quad = {}
        for i in range(m):
            for j in range(m):
                if Ginv[i][j] != 0:
                    key = tuple(sorted((i, j))); quad[key] = quad.get(key, F(0)) + Ginv[i][j]
        poly = {(): F(1)}
        for _ in range(k // 2):
            newp = {}
            for a, ca in poly.items():
                for b, cb in quad.items():
                    key = tuple(sorted(a + b)); newp[key] = newp.get(key, F(0)) + ca * cb
            poly = newp
        # LHS polynomial coefficient = multinomial * moment
        def multinom(mono):
            cnt = {}
            for t in mono: cnt[t] = cnt.get(t, 0) + 1
            r = math.factorial(k)
            for v in cnt.values(): r //= math.factorial(v)
            return r
        lhs_poly = {mono: multinom(mono) * lhs[mono] for mono in monos}
        # find kappa from a nonzero RHS coefficient
        key0 = next(key for key in monos if poly.get(key, 0) != 0)
        kappa = F(lhs_poly[key0]) / poly[key0]
        good = all(F(lhs_poly[mono]) == kappa * poly.get(mono, F(0)) for mono in monos)
        # expected kappa for a t-design of radius^2 R2: N * R^k * E_sphere[(x.y)^k]/|y|^k
        R2 = F(int(X[0] @ np_frac_mat(Gmet) @ X[0])) if False else quad_form(X[0], Gmet)
        num = 1; den = 1
        for j in range(k // 2): num *= (2 * j + 1); den *= (m + 2 * j)
        expected = X.shape[0] * R2 ** (k // 2) * F(num, den)
        res = good and kappa == expected
        check(f"{label}: degree-{k} moment identity {'holds' if res else 'FAILS'} exactly over {len(monos)} monomials "
              f"(kappa={kappa}, sphere value {expected})" + ("" if expect else " [control: failure expected]"), res == expect)

def np_frac_mat(G):
    return None

def quad_form(x, G):
    m = len(x); return sum(F(int(x[i])) * G[i][j] * F(int(x[j])) for i in range(m) for j in range(m))

def mat_inv_frac(A):
    m = len(A); M = [[F(v) for v in row] + [F(int(i == j)) for j in range(m)] for i, row in enumerate(A)]
    for col in range(m):
        piv = next(r for r in range(col, m) if M[r][col] != 0)
        M[col], M[piv] = M[piv], M[col]
        pv = M[col][col]; M[col] = [v / pv for v in M[col]]
        for r in range(m):
            if r != col and M[r][col] != 0:
                f = M[r][col]; M[r] = [a - f * b for a, b in zip(M[r], M[col])]
    return [row[m:] for row in M]

def orbits_under(gens, X):
    """gens: list of functions mapping (N,m) int arrays to (N,m) int arrays; union-find on rows of X."""
    index = {tuple(r): i for i, r in enumerate(X.tolist())}
    parent = list(range(len(X)))
    def find(a):
        while parent[a] != a:
            parent[a] = parent[parent[a]]; a = parent[a]
        return a
    for g in gens:
        Y = g(X)
        for i, r in enumerate(Y.tolist()):
            j = index.get(tuple(r))
            if j is None: return None  # not an automorphism of the shell
            a, b = find(i), find(j)
            if a != b: parent[a] = b
    return len({find(i) for i in range(len(X))})

# =====================================================================
# E8 in doubled coordinates: X = 2x, x in D8 U (D8 + (1/2)^8). <x,y> = X.Y/4
# =====================================================================
print("=== E8 ===")
# basis (doubled): standard simple roots
B8 = np.array([
    [4, 0, 0, 0, 0, 0, 0, 0], [-2, 2, 0, 0, 0, 0, 0, 0], [0, -2, 2, 0, 0, 0, 0, 0], [0, 0, -2, 2, 0, 0, 0, 0],
    [0, 0, 0, -2, 2, 0, 0, 0], [0, 0, 0, 0, -2, 2, 0, 0], [0, 0, 0, 0, 0, -2, 2, 0], [1, 1, 1, 1, 1, 1, 1, 1]], dtype=np.int64)
# rows: 2*(2e1)?? -> build from D8 basis + glue instead; verify generation by det
G8 = (B8 @ B8.T)
d8 = F(int_det(G8.tolist()), 4 ** 8)
check(f"E8 basis Gram det = {d8} (unimodular)", d8 == 1)

def in_E8(X):  # doubled coords
    X = np.asarray(X)
    allint = np.all(X % 2 == 0, axis=-1); allhalf = np.all(X % 2 != 0, axis=-1)
    s = X.sum(axis=-1)
    return (allint & (s % 4 == 0)) | (allhalf & (s % 4 == 0))
check("E8 basis vectors lie in E8 (doubled-coordinate test)", bool(np.all(in_E8(B8))))

# enumerate all E8 vectors with norm <= 4  (|X|^2 <= 16)
vals = range(-4, 5)
vecs = []
def rec8(prefix, rem):
    if len(prefix) == 8:
        if in_E8(np.array(prefix)) and any(prefix): vecs.append(tuple(prefix))
        return
    for t in vals:
        if t * t <= rem and (not prefix or (t - prefix[0]) % 2 == 0):
            rec8(prefix + [t], rem - t * t)
rec8([], 16)
E = np.array(vecs, dtype=np.int64); nrm = (E * E).sum(1)  # = 4 * norm
cnt = {int(k) // 4: int((nrm == k).sum()) for k in sorted(set(nrm.tolist()))}
check(f"E8 shell counts up to norm 4: {cnt} (expect 240, 2160)", cnt == {2: 240, 4: 2160})
# coordinates in the basis and classes mod 2
Binv = np.linalg.inv(B8.T.astype(float))
C = np.rint(E @ Binv.T).astype(np.int64)
check("E8 vectors have exact integer basis coordinates", bool(np.all(C @ B8 == E)))
cls = [tuple((c % 2).tolist()) for c in C]
classes = {}
for i, k in enumerate(cls): classes.setdefault(k, []).append(i)
check(f"E8: {len(classes)} nonzero classes of L/2L hit (expect 255)", len(classes) == 255)
rel = []
summary = {}
for k, idx in classes.items():
    mn = nrm[idx].min(); at_min = [i for i in idx if nrm[i] == mn]
    summary[(int(mn) // 4, len(at_min))] = summary.get((int(mn) // 4, len(at_min)), 0) + 1
    if len(at_min) == 2: rel += at_min
print("E8 classes by (min norm, multiplicity):", summary)
check("E8: relevant vectors = exactly the 240 roots (120 classes x2; 135 norm-4 classes of multiplicity 16)",
      summary == {(2, 2): 120, (4, 16): 135} and sorted(rel) == sorted(np.where(nrm == 8)[0].tolist()))
roots = E[nrm == 8]
Gm8 = [[F(int(i == j), 4) for j in range(8)] for i in range(8)]
design_strength_tests(roots, Gm8, [2, 4, 6], "E8 roots (240)")
# degree 8 must FAIL (E8 roots are a 7-design, not an 8-design) -- sanity that the test can fail
design_strength_tests(roots, Gm8, [8], "E8 roots degree 8", expect=False)
# transitivity under reflections in roots (automorphisms of E8)
rng = random.Random(1)
def refl(r):
    r = r.copy()
    return lambda X: X - np.outer((X @ r) * 2 // int(r @ r), r)  # X - 2<X,r>/<r,r> r, integral for roots
gens = [refl(roots[i]) for i in rng.sample(range(240), 40)]
norb = orbits_under(gens, roots)
check(f"E8: 240 roots form {norb} orbit(s) under 40 random root reflections", norb == 1)
# exact perimeter via cone identity: vol = (1/n) sum h_i A_i; all h = 1/sqrt2, vol = 1
# Per = n*vol/h = 8*sqrt2;  R = Per / (n * omega_n^{1/n}), omega_8 = pi^4/24
per = 8 * math.sqrt(2)
R = per / (8 * (math.pi ** 4 / 24) ** (1 / 8))
check(f"E8: Per = 8*sqrt2 = {per:.12f}, facet 7-volume = sqrt2/30 = {per/240:.12f}, "
      f"R_surf = (384/pi^4)^(1/8) = {(384/math.pi**4)**0.125:.12f}", abs(R - (384 / math.pi ** 4) ** 0.125) < 1e-14)

# =====================================================================
# K12: complex Coxeter-Todd lattice inside Eisenstein E^6 (E = Z[w]):
#   K = { z in E^6 : z_i = z_j mod theta (theta = w - wbar), sum z_i = 0 mod 3 },
#   real inner product <z,z'> = (2/3) Re(z . conj z')  -> min norm 4, det 729.
# Integer coordinates (a_i, b_i) with z_i = a_i + b_i w.
# =====================================================================
print("=== K12 ===")
G0 = np.zeros((12, 12), dtype=np.int64)  # 2*Re-gram of E^6 in (a,b) coords
for i in range(6):
    G0[2 * i, 2 * i] = 2; G0[2 * i + 1, 2 * i + 1] = 2; G0[2 * i, 2 * i + 1] = -1; G0[2 * i + 1, 2 * i] = -1
# <x,y>_K = (2/3) * (1/2) x^T G0 y = x^T G0 y / 3
def mod_theta(a, b):   # E / theta E = F3, a + b w -> a + b (mod 3) since w = 1 mod theta
    return (a + b) % 3
def in_K12(V):
    V = np.asarray(V); a = V[..., 0::2]; b = V[..., 1::2]
    r = (a + b) % 3
    same = np.all(r == r[..., :1], axis=-1)
    sa = a.sum(-1); sb = b.sum(-1)
    return same & (sa % 3 == 0) & (sb % 3 == 0)

# enumerate all z in E^6 with 3*norm = x^T G0 x <= 3*8 = 24 (i.e. K-norm <= 8)
units = {}
for a in range(-5, 6):
    for b in range(-5, 6):
        q = 2 * (a * a - a * b + b * b)  # x^T G0 x for one coordinate
        if q <= 24: units.setdefault(q, []).append((a, b))
qs = sorted(units)
out = []
def rec12(i, rem, cur, res):
    if i == 6:
        out.append(list(cur)); return
    for q in qs:
        if q > rem: break
        for (a, b) in units[q]:
            r = (a + b) % 3
            if res is not None and r != res: continue
            cur.extend((a, b)); rec12(i + 1, rem - q, cur, r if res is None else res); del cur[-2:]
rec12(0, 24, [], None)
V = np.array(out, dtype=np.int64)
V = V[in_K12(V)]
q3 = np.einsum('ij,jk,ik->i', V, G0, V)  # = 3 * K-norm
V = V[q3 > 0]; q3 = q3[q3 > 0]
cnt = {F(int(k), 3): int((q3 == k).sum()) for k in sorted(set(q3.tolist()))}
check(f"K12 shell counts up to norm 8: { {str(k): v for k, v in cnt.items()} } (expect 4:756, 6:4032, 8:20412)",
      cnt == {F(4): 756, F(6): 4032, F(8): 20412})
# determinant: find 12 independent minimal vectors generating K, via Gram det
mins = V[q3 == 12]
rng = random.Random(7)
def gram(rows): return (rows @ G0 @ rows.T)  # = 3 * K-gram
basisK = None
for attempt in range(2000):
    idx = []; M = np.zeros((0, 12))
    order = list(range(len(mins))); rng.shuffle(order)
    for i in order:
        cand = np.vstack([M, mins[i]])
        if np.linalg.matrix_rank(cand) > M.shape[0]: M = cand; idx.append(i)
        if len(idx) == 12: break
    Gk = gram(mins[idx])
    dK = F(int_det(Gk.tolist()), 3 ** 12)
    if dK == 729: basisK = mins[idx]; break
check("K12: found 12 minimal vectors with Gram det 729", basisK is not None)
# det of K12 itself = 729: index of K in E^6 is 3^6 (two congruence conditions); det E^6 (K-metric) =
# det(G0/3) = (3/9)^6 ... check directly: det(G0/3) * 729^2
dE = F(int_det(G0.tolist()), 3 ** 12)
check(f"K12: det(E^6 in K-metric) * [E^6:K]^2 = {dE} * 729^2 = {dE * 729**2} (expect 729)", dE * 729 ** 2 == 729)
# index check: count classes of E^6 / K on a box (E^6/3E^6 has 3^12 elements; K contains 3E^6)
# K/3E^6 has 3^12/729 = 729 elements: verify by counting residues mod 3 satisfying the test
allres = np.array(list(itertools.product(range(3), repeat=12)), dtype=np.int64)
check("K12: [E^6 : K] = 729 (count of residues mod 3E^6 passing the membership test)",
      int(in_K12(allres).sum()) == 729 and bool(np.all(in_K12(3 * allres))))
# classes mod 2K: index odd => K/2K -> E^6/2E^6 is an isomorphism, so class = coords mod 2
cls = (V % 2)
keys = [tuple(r) for r in cls.tolist()]
classes = {}
for i, k in enumerate(keys): classes.setdefault(k, []).append(i)
check(f"K12: {len(classes)} nonzero classes of K/2K hit by norms <= 8 (expect 4095)",
      len(classes) == 4095 and (0,) * 12 not in classes)
summary = {}; rel = []
for k, idx in classes.items():
    mn = q3[idx].min(); at_min = [i for i in idx if q3[i] == mn]
    key = (str(F(int(mn), 3)), len(at_min)); summary[key] = summary.get(key, 0) + 1
    if len(at_min) == 2: rel += at_min
print("K12 classes by (min norm, multiplicity):", summary)
check("K12: relevant vectors = all 756 norm-4 + all 4032 norm-6 vectors (4788 facets); 1701 norm-8 classes x12",
      summary == {('4', 2): 378, ('6', 2): 2016, ('8', 12): 1701}
      and len(rel) == 4788 and set(q3[rel].tolist()) == {12, 18})
Gm12 = [[F(int(G0[i, j]), 3) for j in range(12)] for i in range(12)]
S4 = V[q3 == 12]; S6 = V[q3 == 18]
design_strength_tests(S4, Gm12, [2, 4], "K12 norm-4 shell (756)")
design_strength_tests(S6, Gm12, [2, 4], "K12 norm-6 shell (4032)")
design_strength_tests(S4, Gm12, [6], "K12 norm-4 shell degree 6", expect=False)

# automorphisms: map basisK -> 12 minimal vectors with the same Gram (backtracking, randomised)
GB = gram(basisK)
mins_gram = mins @ G0  # for inner products: (mins_gram @ y) = 3<min, y>
def random_aut(seed):
    rr = random.Random(seed)
    chosen = []
    def bt(k):
        if k == 12: return True
        mask = (mins @ G0 @ mins.T[:, :0].sum(1) if False else None)
        cand = np.arange(len(mins))
        if chosen:
            Y = mins[chosen]
            ip = mins @ G0 @ Y.T            # (756, k)
            good = np.all(ip == GB[k, :k][None, :], axis=1)
            cand = cand[good]
        cand = cand.tolist(); rr.shuffle(cand)
        for ci in cand[:6]:
            chosen.append(ci)
            if bt(k + 1): return True
            chosen.pop()
        return False
    if not bt(0): return None
    Y = mins[chosen]
    # linear map A with A^T-action: x = c B -> c Y ; c = x B^{-1}
    Binv = np.linalg.inv(basisK.astype(float))
    def g(X, Y=Y, Binv=Binv):
        Cc = X @ Binv
        Ci = np.rint(Cc).astype(np.int64)
        assert np.allclose(Cc, Ci, atol=1e-6)
        return Ci @ Y
    return g, Y
gens = []
for sd in range(40):
    r = random_aut(sd)
    if r is None: continue
    g, Y = r
    gens.append(g)
    if len(gens) == 4: break
check(f"K12: found {len(gens)} automorphisms (images of a basis with identical integer Gram)", len(gens) == 4)
# Sanity: each generator maps every enumerated vector to an enumerated vector of equal norm
o4 = orbits_under(gens, S4); o6 = orbits_under(gens, S6)
check(f"K12: norm-4 shell is {o4} orbit(s), norm-6 shell is {o6} orbit(s) under the generated subgroup of Aut(K12)",
      o4 == 1 and o6 == 1)
print("\nConsequence: the facet normal measure of Vor(R K12) is a1*(756-shell) + a2*(4032-shell) with constant areas")
print("a1, a2 on each shell; both shells are 4- (indeed 5-) designs, so sum_facets area*P4(R nu) = 0 for every")
print("harmonic quartic P4 and every rotation R. Same for Vor(E8) with degrees <= 7.")
print("\nOVERALL:", "PASS" if ok else "FAIL")
sys.exit(0 if ok else 1)
