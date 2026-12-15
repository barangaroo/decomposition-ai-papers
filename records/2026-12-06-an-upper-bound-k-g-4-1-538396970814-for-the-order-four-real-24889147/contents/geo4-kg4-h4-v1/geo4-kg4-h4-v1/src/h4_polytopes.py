"""
Exact H_4 (order 14,400) 4D polytope generator, inradius analyzer, and
exact (H_4 x Z_2^swap) signed orbit-collapse engine over Z[phi] for K_G(4).
"""
import math
import time
from collections import deque
import numpy as np
from scipy.spatial import ConvexHull

PHI = (1.0 + math.sqrt(5.0)) / 2.0
INV_PHI = PHI - 1.0  # (sqrt(5) - 1) / 2


# ---- Exact Z[phi] arithmetic: x = (a, b) represents a + b*phi ----
def zp_add(x, y):
    return (x[0] + y[0], x[1] + y[1])

def zp_sub(x, y):
    return (x[0] - y[0], x[1] - y[1])

def zp_neg(x):
    return (-x[0], -x[1])

def zp_mul(x, y):
    # (a + b phi)(c + d phi) = (ac + bd) + (ad + bc + bd) phi
    return (x[0] * y[0] + x[1] * y[1], x[0] * y[1] + x[1] * y[0] + x[1] * y[1])

def zp_to_float(x, denom=1.0):
    return (x[0] + x[1] * PHI) / denom

def zp_dot4(u, v):
    s = (0, 0)
    for i in range(4):
        s = zp_add(s, zp_mul(u[i], v[i]))
    return s

def zp_vec_scale_half(M2, v):
    """Apply (1/2)*M2 to vector v in Z[phi]^4 where result is in Z[phi]^4 (exact div by 2)."""
    out = []
    for i in range(4):
        s = (0, 0)
        for j in range(4):
            s = zp_add(s, zp_mul(M2[i][j], v[j]))
        assert s[0] % 2 == 0 and s[1] % 2 == 0, f"Not divisible by 2: {s}"
        out.append((s[0] // 2, s[1] // 2))
    return tuple(out)

def zp_mat_mul_half(A2, B2):
    """Given 2*A and 2*B in Z[phi]^{4x4}, return 2*(A*B) in Z[phi]^{4x4}."""
    out = []
    for i in range(4):
        row = []
        for j in range(4):
            s = (0, 0)
            for k in range(4):
                s = zp_add(s, zp_mul(A2[i][k], B2[k][j]))
            assert s[0] % 2 == 0 and s[1] % 2 == 0
            row.append((s[0] // 2, s[1] // 2))
        out.append(tuple(row))
    return tuple(out)


def build_h4_generators_zphi():
    """
    Construct the 4 exact Coxeter reflection generators of H_4 (diagram o -5- o -3- o -3- o)
    represented as 2*S_k in Z[phi]^{4x4}, plus their simple roots 2*r_k in Z[phi]^4 (norm^2 = 4)
    and fundamental orthoscheme rays w_1, w_2, w_3, w_4 in Z[phi]^4.

    Simple roots (each is an element of 2I = 2 * 600-cell vertices, norm^2 = 4):
      2*r_1 = (0, 0, 0, 2)             -> r_1 = (0, 0, 0, 1)
      2*r_2 = (0, 1, phi-1, -phi)      -> Wait: check even permutation of (phi, 1, phi-1, 0):
        (phi, 1, phi-1, 0) has positions (0,1,2,3).
        Let's verify: (0, 1, phi-1, -phi) puts (phi, 1, phi-1, 0) at (3, 1, 2, 0) -> swap (0,3) is ODD!
        Instead put (phi, 1, phi-1, 0) at (3, 2, 1, 0) -> (0 3)(1 2) is EVEN!
        So 2*r_2 = (0, phi-1, 1, -phi) -> norm^2 = 4, and (2r_1).(2r_2) = -2*phi => r_1.r_2 = -phi/2!
      2*r_3 = (0, 0, -2, 0)? Check r_2.r_3 = -1/2 => (2r_2).(2r_3) = -2:
        With 2*r_3 = (0, 0, -2, 0): (2r_1).(2r_3) = 0, (2r_2).(2r_3) = -2! Exact!!
      2*r_4: needs (2r_1).(2r_4)=0, (2r_2).(2r_4)=0, (2r_3).(2r_4)=-2, norm^2=4!
        (2r_1).(2r_4)=0 => x_3 = 0.
        (2r_3).(2r_4)=-2 => x_2 = 1.
        (2r_2).(2r_4)=0 => (phi-1)*x_1 + 1*1 = 0 => x_1 = -1/(phi-1) = -phi!
        norm^2 = x_0^2 + phi^2 + 1 = 4 => x_0^2 = 4 - (phi+1) - 1 = 2 - phi = (phi-1)^2 => x_0 = phi - 1!
        So 2*r_4 = (phi-1, -phi, 1, 0)!
        Check permutation of (phi, 1, phi-1, 0) -> positions (1, 2, 0, 3) = cycle (0 1 2) = EVEN!!
    ALL FOUR ROOTS ARE IN 2I!
    """
    Z0 = (0, 0)
    Z1 = (1, 0)
    Zm1 = (-1, 0)
    Z2 = (2, 0)
    Zm2 = (-2, 0)
    Zphi = (0, 1)
    Zmphi = (0, -1)
    Zphim1 = (-1, 1)      # phi - 1 = 1/phi

    roots2 = [
        (Z0,     Z0,     Z0,     Z2),      # 2*r1
        (Z0,     Zphim1, Z1,     Zmphi),   # 2*r2
        (Z0,     Z0,     Zm2,    Z0),      # 2*r3
        (Zphim1, Zmphi,  Z1,     Z0),      # 2*r4
    ]

    # Verify exact Cartan inner products: (2r_i).(2r_j) = 4 * (r_i . r_j)
    # Expected: diag=4, (0,1)=-2*phi, (1,2)=-2, (2,3)=-2, others 0
    expected = [
        [(4, 0),  (0, -2), (0, 0),  (0, 0)],
        [(0, -2), (4, 0),  (-2, 0), (0, 0)],
        [(0, 0),  (-2, 0), (4, 0),  (-2, 0)],
        [(0, 0),  (0, 0),  (-2, 0), (4, 0)],
    ]
    for i in range(4):
        for j in range(4):
            d = zp_dot4(roots2[i], roots2[j])
            assert d == expected[i][j], f"Cartan mismatch at ({i},{j}): got {d}, expected {expected[i][j]}"

    # Reflection matrices: 2*S_k = 2*I - (2r_k)(2r_k)^T / 2
    # Wait: S_k(x) = x - 2 (r_k.x)/(r_k.r_k) r_k = x - (1/2) ((2r_k).x) (2r_k).
    # So 2*S_k = 2*I - (2r_k)(2r_k)^T!
    # CHECK THAT! S_k = I - 2 r_k r_k^T = I - (1/2) (2r_k)(2r_k)^T => 2 S_k = 2 I - (2r_k)(2r_k)^T!
    gens2 = []
    for v in roots2:
        M2 = []
        for i in range(4):
            row = []
            for j in range(4):
                val = zp_neg(zp_mul(v[i], v[j]))
                if i == j:
                    val = zp_add((2, 0), val)
                row.append(val)
            M2.append(tuple(row))
        M2 = tuple(M2)
        # Verify S_k^2 = I
        sq = zp_mat_mul_half(M2, M2)
        I2 = tuple(tuple((2, 0) if i == j else (0, 0) for j in range(4)) for i in range(4))
        assert sq == I2
        gens2.append(M2)

    # Fundamental orthoscheme rays w_0, w_1, w_2, w_3 in Z[phi]^4 such that:
    # r_j . w_i = 0 for j != i, and r_i . w_i > 0!
    # Let's solve explicitly:
    # w0 (perp r2, r3, r4; dot r1 > 0):
    #   r3: x2 = 0.
    #   r4: (phi-1)x0 - phi x1 = 0 => x0 = phi^2 x1 = (phi+1) x1.
    #   r2: (phi-1)x1 - phi x3 = 0 => x3 = (phi-1)/phi x1 = (2-phi) x1.
    #   Choose x1 = phi^2 = phi+1? Even cleaner: x1 = phi => x0 = phi^3 = 2phi+1, x3 = phi-1?
    #   Check: (phi-1)*phi - phi*(phi-1) = 0! YES!
    #   Check r4: (phi-1)*(2phi+1) - phi*phi = (2phi^2 - phi - 1) - (phi+1) = (2phi+2 - phi - 1) - phi - 1 = 0! YES!
    #   Wait: w0 = (2phi+1, phi, 0, phi-1) -> norm^2 = (2phi+1)^2 + phi^2 + (phi-1)^2
    #     = (4phi^2+4phi+1) + (phi+1) + (2-phi) = (8phi+5) + 3 = 8phi+8? Wait: (2phi+1)^2 = 4(phi+1)+4phi+1 = 8phi+5.
    #     Total = 8phi+8 = 8*phi^2 -> divide by phi!
    #   Divide w0 by phi: w0' = (phi+1, 1, 0, 2-phi)? Let's check norm^2: (3phi+2)+1+(5-3phi) = 8!
    #   Divide by something? Wait: w0 = (phi+1, 1, 0, 2-phi) is a 120-cell vertex (600-cell cell-center)!
    # Let's compute all 4 exact fundamental rays:
    # w0: perp r2,r3,r4: (phi+1, 1, 0, 2-phi)  [stabilizer H_3, order 120 -> orbit size 14400/120 = 120? Wait!
    #   r2,r3,r4 has diagram o-3-o-3-o = A_3 (order 24)! So orbit size = 14400/24 = 600 (120-cell vertices!!)]
    # w3: perp r1,r2,r3 (diagram o-5-o-3-o = H_3, order 120 -> orbit size 14400/120 = 120, 600-cell vertices!!):
    #   r1: x3 = 0. r3: x2 = 0. r2: (phi-1)x1 = 0 => x1 = 0.
    #   So w3 = (1, 0, 0, 0)!! CHECK: (2r4).w3 = phi-1 > 0!!
    # w2: perp r1,r2,r4 (diagram o-5-o x o = I_2(5) x A_1, order 20 -> orbit size 14400/20 = 720, 600-cell edges!!):
    #   r1: x3 = 0. r2: (phi-1)x1 + x2 = 0 => x2 = -(phi-1)x1.
    #   r4: (phi-1)x0 - phi x1 + x2 = 0 => (phi-1)x0 = (2phi-1)x1.
    #   Wait: (2r3).w2 = -2 x2 > 0 => x2 < 0 => x1 > 0!
    #   Take x1 = phi-1 => x2 = -(phi-1)^2 = phi-2, x0 = 2phi-1!
    #   Wait: divide by (phi-1): x1=1, x2=1-phi, x0=(2phi-1)/(phi-1) = (2phi-1)phi = 2phi^2-phi = phi+2!
    #   Let's check w2 = (phi+2, 1, 1-phi, 0):
    #     r4.w2: (phi-1)(phi+2) - phi + (1-phi) = (phi^2+phi-2) - 2phi + 1 = (2phi-1) - 2phi + 1 = 0!
    #     r2.w2: (phi-1) + (1-phi) = 0!
    #     (2r3).w2: -2(1-phi) = 2(phi-1) > 0!
    # w1: perp r1,r3,r4 (diagram A_1 x A_2, order 12 -> orbit size 14400/12 = 1200, 600-cell faces!!):
    #   r1: x3 = 0. r3: x2 = 0. r4: (phi-1)x0 - phi x1 = 0 => x0 = (phi+1)x1.
    #   Take x1 = 1 => w1 = (phi+1, 1, 0, 0)!
    #   Check (2r2).w1 = phi-1 > 0!
    rays = [
        ((1, 1),  (1, 0),  (0, 0),  (2, -1)),  # w0: 120-cell (600 verts, m=300)
        ((1, 1),  (1, 0),  (0, 0),  (0, 0)),   # w1: 600-cell face centers (1200 verts, m=600)
        ((2, 1),  (1, 0),  (1, -1), (0, 0)),   # w2: 600-cell edge midpoints (720 verts, m=360)
        ((1, 0),  (0, 0),  (0, 0),  (0, 0)),   # w3: 600-cell vertices (120 verts, m=60)
    ]
    for i in range(4):
        for j in range(4):
            d = zp_dot4(roots2[j], rays[i])
            if i == j:
                assert zp_to_float(d) > 0, f"Ray {i} not positive on root {j}: {d}"
            else:
                assert d == (0, 0), f"Ray {i} not orthogonal to root {j}: {d}"

    return roots2, gens2, rays


def generate_orbit_zphi(seed_zphi, gens2):
    """
    Generate the exact H_4 orbit of a nonzero vector seed_zphi in Z[phi]^4
    under the 4 generators 2*S_k.
    Note: to avoid any fractional division if seed isn't even, scale seed by 2 first!
    Wait: since 2*S_k applied to v gives 2*S_k*v, if v is in Z[phi]^4, does S_k(v) stay in (1/2)Z[phi]^4?
    Wait: S_k(v) = v - (1/2)((2r_k).v)(2r_k), so if v is in 2*Z[phi]^4, S_k(v) might still hit Z[phi]^4!
    Actually, every M in H_4 has 2*M in Z[phi]^{4x4}, so multiplying seed by 2 guarantees ALL M*(2*seed)
    lie in Z[phi]^4!
    """
    s2 = tuple((2 * c[0], 2 * c[1]) for c in seed_zphi)
    # Actually we can keep vectors as exact Z[phi]^4 tuples!
    # Wait: if we apply S_k = (1/2)*(2S_k) to u = M*(2*seed), is S_k(u) ALWAYS in Z[phi]^4?
    # YES! Because S_k * M is ALSO in H_4, so 2*(S_k*M) is in Z[phi]^{4x4}, hence S_k*(2*M*seed) = (2*S_k*M)*seed in Z[phi]^4!
    seen = {s2}
    q = deque([s2])
    while q:
        u = q.popleft()
        for M2 in gens2:
            v = zp_vec_scale_half(M2, u)
            if v not in seen:
                seen.add(v)
                q.append(v)
    return list(seen)


def build_h4_polytope(seeds_zphi, gens2):
    """
    Build centrally symmetric H_4-invariant polytope from a list of Z[phi]^4 seeds.
    Returns:
      verts_zphi: list of exact Z[phi]^4 vectors (each is 2 * M * seed, wait: different orbits may have different norms!
                  So we track (orbit_idx, vec_zphi) and exact unit float64 coords for fast solver!)
      pairs_f: (m, 4) float64 unit antipodal pair representatives
      pairs_zphi: list of length m of exact (vec_zphi, norm2_zphi) pairs
      gen_perm: (4, m) int32 permutation of pairs under the 4 H_4 generators
      gen_sign: (4, m) int8 sign action of the 4 H_4 generators on pairs
    """
    # Generate each orbit separately so we know exact squared norm in Z[phi]!
    all_vecs = []  # (vec_zphi, norm2_zphi)
    pair_map = {}  # canonical_key (vec_zphi with canonical sign) -> pair_idx
    # Wait: two different seeds could theoretically produce the same unit direction with different scale.
    # Deduplicate by normalized float64 + exact cross-check!
    pairs_zphi = []
    pairs_norm2 = []
    pairs_f = []

    def canonical_sign_zphi(v):
        for c in v:
            val = zp_to_float(c)
            if abs(val) > 1e-12:
                if val < 0:
                    return tuple(zp_neg(x) for x in v), -1
                return v, 1
        raise ValueError("Zero vector")

    # Also build exact lookup within each orbit!
    orbit_list = []
    for seed in seeds_zphi:
        orb = generate_orbit_zphi(seed, gens2)
        n2 = zp_dot4(orb[0], orb[0])
        nrm = math.sqrt(zp_to_float(n2))
        # Verify central symmetry: -v in orb for all v
        orb_set = set(orb)
        for v in orb:
            assert tuple(zp_neg(c) for c in v) in orb_set, "Orbit not centrally symmetric!"
            assert zp_dot4(v, v) == n2, "Norm not preserved!"
        # Extract antipodal pairs from this orbit
        added = 0
        for v in sorted(orb):
            vc, sgn = canonical_sign_zphi(v)
            if sgn == -1:
                continue
            vf = np.array([zp_to_float(c) / nrm for c in vc], dtype=np.float64)
            # Check not already present from an earlier seed
            dup = False
            if pairs_f:
                dots = np.abs(np.array(pairs_f) @ vf)
                if np.max(dots) > 1.0 - 1e-10:
                    dup = True
            if not dup:
                idx = len(pairs_f)
                pairs_f.append(vf)
                pairs_zphi.append(vc)
                pairs_norm2.append(n2)
                pair_map[(vc, n2)] = idx
                added += 1
        orbit_list.append((len(orb), added, n2))

    m = len(pairs_f)
    pairs_f = np.array(pairs_f, dtype=np.float64)

    # Exact generator permutations + signs via exact Z[phi] arithmetic!
    gen_perm = np.empty((4, m), dtype=np.int32)
    gen_sign = np.empty((4, m), dtype=np.int8)
    for k, M2 in enumerate(gens2):
        for i in range(m):
            v = pairs_zphi[i]
            n2 = pairs_norm2[i]
            w = zp_vec_scale_half(M2, v)
            wc, sgn = canonical_sign_zphi(w)
            j = pair_map[(wc, n2)]
            gen_perm[k, i] = j
            gen_sign[k, i] = sgn

    return {
        "m": m,
        "orbit_summary": orbit_list,
        "pairs_f": pairs_f,
        "pairs_zphi": pairs_zphi,
        "pairs_norm2": pairs_norm2,
        "gen_perm": gen_perm,
        "gen_sign": gen_sign,
    }


def build_h4_orbit_isometry(poly):
    """
    Fast exact (H_4 x Z_2^swap) signed orbit collapse using ONLY the 4 H_4 reflection generators + swap!
    """
    m = poly["m"]
    gen_perm = poly["gen_perm"]
    gen_sign = poly["gen_sign"]
    pairs_f = poly["pairs_f"]

    orbit_id = np.full((m, m), -2, dtype=np.int32)
    orbit_sign = np.zeros((m, m), dtype=np.int8)
    orbit_weights = []
    orbit_reps = []
    cur_id = 0

    for i0 in range(m):
        for j0 in range(m):
            if orbit_id[i0, j0] != -2:
                continue
            # BFS over the 4 H_4 generators and party swap
            seen = {(i0, j0): 1}
            q = deque([(i0, j0, 1)])
            ok = True
            while q:
                a, b, s = q.popleft()
                # Party swap
                ns = seen.get((b, a))
                if ns is None:
                    seen[(b, a)] = s
                    q.append((b, a, s))
                elif ns != s:
                    ok = False
                # 4 H_4 generators
                for k in range(4):
                    na = int(gen_perm[k, a])
                    nb = int(gen_perm[k, b])
                    nsg = s * int(gen_sign[k, a]) * int(gen_sign[k, b])
                    prev = seen.get((na, nb))
                    if prev is None:
                        seen[(na, nb)] = nsg
                        q.append((na, nb, nsg))
                    elif prev != nsg:
                        ok = False
            if ok:
                for (a, b), s in seen.items():
                    orbit_id[a, b] = cur_id
                    orbit_sign[a, b] = s
                orbit_weights.append(len(seen))
                orbit_reps.append((i0, j0))
                cur_id += 1
            else:
                for (a, b) in seen:
                    orbit_id[a, b] = -1
                    orbit_sign[a, b] = 0

    D = cur_id
    orbit_weights = np.array(orbit_weights, dtype=np.int64)
    P_full = pairs_f @ pairs_f.T  # +<v_i, v_j> (exact Grothendieck Gram matrix)
    p_vec = np.zeros(D, dtype=np.float64)
    for o, (i0, j0) in enumerate(orbit_reps):
        p_vec[o] = P_full[i0, j0] * math.sqrt(orbit_weights[o])

    # Verify exact invariance of P_full on all consistent/inconsistent orbits!
    max_err = 0.0
    for i in range(m):
        for j in range(m):
            o = orbit_id[i, j]
            if o >= 0:
                val = orbit_sign[i, j] * p_vec[o] / math.sqrt(orbit_weights[o])
                max_err = max(max_err, abs(val - P_full[i, j]))
            else:
                max_err = max(max_err, abs(P_full[i, j]))
    assert max_err < 1e-12, f"Target P_full not H_4-invariant! max_err={max_err}"

    return {
        "m": m,
        "D": D,
        "orbit_id": orbit_id,
        "orbit_sign": orbit_sign,
        "orbit_weight": orbit_weights,
        "orbit_reps": orbit_reps,
        "p_vec": p_vec,
        "P_full": P_full,
    }


def compute_inradius_4d(pairs_f):
    """Compute exact 4D spherical inradius eta = r(conv(+-pairs_f)) and deepest hole direction."""
    verts = np.vstack([pairs_f, -pairs_f])
    hull = ConvexHull(verts)
    # hull.equations: [nx, ny, nz, nw, offset] with n.x + offset <= 0, ||n|| = 1
    dists = -hull.equations[:, 4]
    idx = int(np.argmin(dists))
    eta = float(dists[idx])
    hole_dir = hull.equations[idx, :4].copy()
    hole_dir /= np.linalg.norm(hole_dir)
    # Also find distinct facet radii (sorted)
    uniq_d = np.unique(np.round(dists, 8))
    return eta, eta * eta, len(hull.equations), hole_dir, uniq_d[:6]


def fold_to_fundamental_chamber(u, roots2):
    """Reflect unit vector u in R^4 into the fundamental H_4 orthoscheme (r_k . u >= 0)."""
    rf = [np.array([zp_to_float(c) / 2.0 for c in r]) for r in roots2]
    x = u.copy() / np.linalg.norm(u)
    for _ in range(500):
        dots = [float(np.dot(r, x)) for r in rf]
        k = int(np.argmin(dots))
        if dots[k] >= -1e-13:
            break
        x = x - 2.0 * dots[k] * rf[k]
    return x


if __name__ == "__main__":
    t0 = time.time()
    roots2, gens2, rays = build_h4_generators_zphi()
    w0, w1, w2, w3 = rays
    print("H_4 generators & fundamental orthoscheme rays verified exact in Z[phi]!")

    # Verify full H_4 group order = 14,400? (Optional sanity check on a generic vector!)
    gen_seed = ((1, 0), (2, 0), (3, 0), (5, 0))
    # Skip 14400 full orbit if slow, actually 14400 takes ~0.15s in Python! Let's check once!
    t_g = time.time()
    orb_full = generate_orbit_zphi(gen_seed, gens2)
    print(f"Generic H_4 orbit size = {len(orb_full)} (expected 14,400!) in {time.time()-t_g:.2f}s")
    assert len(orb_full) == 14400

    # Test ladder of H_4 polytopes!
    # Also compute barycentric combinations of rays (w0, w1, w2, w3)!
    # Unit rays in float for inspection:
    rf = [np.array([zp_to_float(c) for c in r]) for r in rays]
    rf = [r / np.linalg.norm(r) for r in rf]

    def lincomb_zphi(coeffs):
        # coeffs = (c0, c1, c2, c3) ints -> sum c_i * rays[i]
        out = [(0, 0)] * 4
        for ci, ray in zip(coeffs, rays):
            if ci != 0:
                for d in range(4):
                    out[d] = zp_add(out[d], (ci * ray[d][0], ci * ray[d][1]))
        return tuple(out)

    configs = [
        ("V120 (600-cell)", [w3]),
        ("V600 (120-cell)", [w0]),
        ("V120+V600", [w3, w0]),
        ("V120+V720 (u2_600)", [w3, w2]),
        ("V120+V600+V720", [w3, w0, w2]),
        ("V120+V600+V720+V1200", [w3, w0, w2, w1]),
    ]

    for name, seeds in configs:
        t1 = time.time()
        poly = build_h4_polytope(seeds, gens2)
        eta, eta2, nF, hole, uniq_d = compute_inradius_4d(poly["pairs_f"])
        iso = build_h4_orbit_isometry(poly)
        hole_c = fold_to_fundamental_chamber(hole, roots2)
        # Express hole_c in basis of unit rays rf (solve R^T c = hole_c)
        Rmat = np.column_stack(rf)
        bary = np.linalg.solve(Rmat, hole_c)
        bary /= np.sum(bary)
        print(f"\n[{name}] ({time.time()-t1:.2f}s)")
        print(f"  m={poly['m']} pairs (2m={2*poly['m']} verts), D={iso['D']} orbits, nFacets={nF}")
        print(f"  eta={eta:.10f}, eta^2={eta2:.10f}, 1/eta^2={1/eta2:.6f}")
        print(f"  distinct facet radii (first 6): {uniq_d}")
        print(f"  deepest hole barycentric (w0[120c], w1[face], w2[edge], w3[600c]): {np.round(bary, 4)}")
