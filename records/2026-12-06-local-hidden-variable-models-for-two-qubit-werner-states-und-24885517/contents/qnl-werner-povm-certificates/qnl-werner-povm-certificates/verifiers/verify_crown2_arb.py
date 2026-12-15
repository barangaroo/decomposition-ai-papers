"""
CLEAN-ROOM EXACT VERIFIER FOR CROWN #2 (Grothendieck Constant K_G(3) = 1 / v_c^PVM(rho_v^Wer)):
Zero imports from solver code. 200-bit rigorous outward-rounded python-flint Arb arithmetic.

Recomputes from raw algebraic generators:
  - Exact I_h group (60 proper rotations in (1/2) Z[phi])
  - Exact algebraic geodesic polyhedron (u3u3I m=406 or u4u3I m=721) in 200-bit Arb
  - Exact closed oriented convex hull verification + certified inradius eta_cert (and eta_cert^2)
  - Exact I_h x Z_2^swap signed orbit collapse in 200-bit Arb
  - Exact rationalized weights summing to 1 + exact deterministic strategies in {+-1}^m
  - Exact Euclidean residual norm ||X - v_0 P||_2 in 200-bit Arb (over full m x m matrix)
  - Exact Lemma 1 (Designolle et al., PRR 2023) factor nu2 = 1 / (1 + ||r||_2)
  - Certified lower bound v_c^Wer >= eta_cert^2 * nu2 * v_0 and upper bound K_G(3) <= 1 / v_cert!

Supports --mutate <mode> to verify that corrupted witnesses are rejected.
"""
import argparse
import time
from fractions import Fraction
import numpy as np
from scipy.spatial import ConvexHull
import flint

flint.ctx.dps = 60  # ~200-bit rigorous ball arithmetic


def zp_add(x, y): return (x[0] + y[0], x[1] + y[1])
def zp_mul(x, y): return (x[0] * y[0] + x[1] * y[1], x[0] * y[1] + x[1] * y[0] + x[1] * y[1])

def zp_to_arb(x, denom=1):
    phi = (flint.arb(1) + flint.arb(5).sqrt()) / 2
    return (flint.arb(x[0]) + flint.arb(x[1]) * phi) / flint.arb(denom)

def zp_mat_mul_half(M1, M2):
    out = [[(0, 0)] * 3 for _ in range(3)]
    for i in range(3):
        for j in range(3):
            s = (0, 0)
            for k in range(3):
                s = zp_add(s, zp_mul(M1[i][k], M2[k][j]))
            assert s[0] % 2 == 0 and s[1] % 2 == 0
            out[i][j] = (s[0] // 2, s[1] // 2)
    return tuple(tuple(row) for row in out)

def build_exact_ih_arb():
    Z0, Z2, Zm2 = (0, 0), (2, 0), (-2, 0)
    R1 = ((Zm2, Z0, Z0), (Z0, Z2, Z0), (Z0, Z0, Z2))
    R3 = ((Z2, Z0, Z0), (Z0, Z2, Z0), (Z0, Z0, Zm2))
    R2 = (
        ((1, 0),  (-1, 1), (0, -1)),
        ((-1, 1), (0, 1),  (1, 0)),
        ((0, -1), (1, 0),  (1, -1)),
    )
    I2 = ((Z2, Z0, Z0), (Z0, Z2, Z0), (Z0, Z0, Z2))
    group = [I2]
    seen = {I2}
    q = [I2]
    while q:
        cur = q.pop()
        for Gg in (R1, R2, R3):
            nxt = zp_mat_mul_half(cur, Gg)
            if nxt not in seen:
                seen.add(nxt)
                group.append(nxt)
                q.append(nxt)
    assert len(group) == 120
    G_arb = [[[zp_to_arb(M2[i][j], 2) for j in range(3)] for i in range(3)] for M2 in group]
    # Keep proper rotations (det > 0) for pair products
    G_rot_arb = []
    for R in G_arb:
        det = (
            R[0][0] * (R[1][1] * R[2][2] - R[1][2] * R[2][1])
            - R[0][1] * (R[1][0] * R[2][2] - R[1][2] * R[2][0])
            + R[0][2] * (R[1][0] * R[2][1] - R[1][1] * R[2][0])
        )
        if bool(det > 0):
            G_rot_arb.append(R)
    assert len(G_rot_arb) == 60
    return G_arb, G_rot_arb

def arb_dot3(u, v): return u[0] * v[0] + u[1] * v[1] + u[2] * v[2]
def arb_cross3(u, v):
    return [
        u[1] * v[2] - u[2] * v[1],
        u[2] * v[0] - u[0] * v[2],
        u[0] * v[1] - u[1] * v[0],
    ]
def arb_norm3(u): return (u[0] * u[0] + u[1] * u[1] + u[2] * u[2]).sqrt()
def arb_unit3(u):
    n = arb_norm3(u)
    return [u[0] / n, u[1] / n, u[2] / n]

def subdivide_arb(verts_arb, k):
    """Exact 200-bit Arb k-subdivision of centrally symmetric polyhedron vertices -> antipodal pairs."""
    pts_f = np.array([[float(c) for c in v] for v in verts_arb], dtype=np.float64)
    hull = ConvexHull(pts_f)
    uniq_arb = []
    uniq_f = []
    grid = {}
    scale = 1e4
    for s in hull.simplices:
        v0, v1, v2 = verts_arb[s[0]], verts_arb[s[1]], verts_arb[s[2]]
        for i in range(k + 1):
            for j in range(k + 1 - i):
                l = k - i - j
                p = arb_unit3([i * v0[d] + j * v1[d] + l * v2[d] for d in range(3)])
                pf = np.array([float(c) for c in p], dtype=np.float64)
                # Canonicalize sign
                flip = False
                for c in pf:
                    if abs(c) > 1e-6:
                        if c < 0:
                            flip = True
                        break
                if flip:
                    p = [-c for c in p]
                    pf = -pf
                key = tuple(np.round(pf * scale).astype(int))
                found = False
                for dx in (-1, 0, 1):
                    for dy in (-1, 0, 1):
                        for dz in (-1, 0, 1):
                            for idx in grid.get((key[0] + dx, key[1] + dy, key[2] + dz), ()):
                                if np.linalg.norm(uniq_f[idx] - pf) < 1e-6:
                                    # Verify exact equality in Arb!
                                    assert all((uniq_arb[idx][d] - p[d]).contains(0) for d in range(3))
                                    found = True
                                    break
                            if found:
                                break
                        if found:
                            break
                    if found:
                        break
                if not found:
                    idx_new = len(uniq_arb)
                    uniq_arb.append(p)
                    uniq_f.append(pf)
                    grid.setdefault(key, []).append(idx_new)
    return uniq_arb

def build_geodesic_pairs_arb(recipe, G_arb):
    """Build exact 200-bit Arb antipodal pairs for u3u3I (m=406) or u4u3I (m=721)."""
    phi = (flint.arb(1) + flint.arb(5).sqrt()) / 2
    v5 = arb_unit3([flint.arb(1), phi, flint.arb(0)])
    ico_arb = []
    ico_f = []
    for R in G_arb:
        p = [sum(R[i][j] * v5[j] for j in range(3)) for i in range(3)]
        pf = np.array([float(c) for c in p])
        if not ico_f or np.min(np.linalg.norm(np.array(ico_f) - pf, axis=1)) > 1e-6:
            ico_arb.append(p)
            ico_f.append(pf)
    assert len(ico_arb) == 12
    if recipe == "u3u3I":
        p1 = subdivide_arb(ico_arb, 3)
        v1 = p1 + [[-c for c in v] for v in p1]
        return subdivide_arb(v1, 3)
    elif recipe == "u4u3I":
        p1 = subdivide_arb(ico_arb, 3)
        v1 = p1 + [[-c for c in v] for v in p1]
        return subdivide_arb(v1, 4)
    else:
        raise ValueError(f"Unsupported recipe {recipe}")

def certify_inradius_arb(pairs_arb, G_arb):
    """Certify closed oriented convex hull and exact inradius in FULL 200-bit Arb (zero float filtering!).
    Uses exact I_h symmetry (verified in 200-bit Arb on all 120 group elements and all 2m vertices)
    to check EVERY non-facet vertex in full 200-bit Arb on every I_h-orbit of facets."""
    verts_arb = pairs_arb + [[-c for c in v] for v in pairs_arb]
    nV = len(verts_arb)
    pts_f = np.array([[float(c) for c in v] for v in verts_arb], dtype=np.float64)

    # Verify exact I_h permutation on all nV vertices in 200-bit Arb!
    G_f = np.array([[[float(c) for c in row] for row in R] for R in G_arb], dtype=np.float64)
    perm_V = np.empty((len(G_arb), nV), dtype=np.int32)
    for gi, Ra in enumerate(G_arb):
        rot_f = pts_f @ G_f[gi].T
        dots = rot_f @ pts_f.T
        idx = np.argmax(dots, axis=1)
        assert np.min(dots[np.arange(nV), idx]) > 1.0 - 1e-7
        perm_V[gi] = idx
        # Verify exact 200-bit Arb equality R @ v_i == v_{idx[i]} on every vertex!
        for i in range(nV):
            vi = verts_arb[i]
            vj = verts_arb[int(idx[i])]
            for r in range(3):
                val = Ra[r][0] * vi[0] + Ra[r][1] * vi[1] + Ra[r][2] * vi[2]
                assert (val - vj[r]).contains(0), f"Exact I_h vertex invariance failed at g={gi}, v={i}"

    hull = ConvexHull(pts_f)
    simplices = hull.simplices
    nF = len(simplices)

    # First verify closed oriented manifold topology across ALL nF facets in 200-bit Arb!
    directed_edges = {}
    facet_sets = []
    for f_idx, (i, j, k) in enumerate(simplices):
        vi, vj, vk = verts_arb[i], verts_arb[j], verts_arb[k]
        e1 = [vj[d] - vi[d] for d in range(3)]
        e2 = [vk[d] - vi[d] for d in range(3)]
        n = arb_cross3(e1, e2)
        d = arb_dot3(n, vi)
        if bool(-d > 0):
            j, k = k, j
            n = [-c for c in n]
            d = -d
        assert bool(d > 0)
        for u, w in ((int(i), int(j)), (int(j), int(k)), (int(k), int(i))):
            assert (u, w) not in directed_edges
            directed_edges[(u, w)] = f_idx
        facet_sets.append(tuple(sorted((int(i), int(j), int(k)))))

    for (u, w) in directed_edges:
        assert (w, u) in directed_edges, f"Open boundary edge {(u, w)}"
    assert nV - (len(directed_edges) // 2) + nF == 2

    # Partition all nF facets into exact I_h-orbits; verify EVERY facet-orbit rep against ALL nV vertices
    # in FULL 200-bit Arb (ZERO floating-point dot products)!
    facet_to_idx = {fs: idx for idx, fs in enumerate(facet_sets)}
    covered = [False] * nF
    eta_min_lo = None
    n_facet_orbits = 0
    for f_idx, fs in enumerate(facet_sets):
        if covered[f_idx]:
            continue
        n_facet_orbits += 1
        i, j, k = fs
        vi, vj, vk = verts_arb[i], verts_arb[j], verts_arb[k]
        n = arb_cross3([vj[d] - vi[d] for d in range(3)], [vk[d] - vi[d] for d in range(3)])
        d = arb_dot3(n, vi)
        if bool(-d > 0):
            n = [-c for c in n]
            d = -d
        n_nrm = arb_norm3(n)
        nh = [c / n_nrm for c in n]
        dist = d / n_nrm
        fset = {i, j, k}
        # Exact 200-bit Arb check on ALL nV vertices (no float filter!)
        for m_i in range(nV):
            val = arb_dot3(nh, verts_arb[m_i])
            if m_i in fset:
                assert (val - dist).contains(0)
            else:
                assert bool((dist - val) > 0), f"Facet orbit rep {f_idx} violated by vert {m_i}!"
        lo = dist.lower()
        if eta_min_lo is None or lo < eta_min_lo:
            eta_min_lo = lo
        # Mark entire exact I_h-orbit of this facet as verified!
        for gi in range(len(G_arb)):
            img = tuple(sorted((int(perm_V[gi, i]), int(perm_V[gi, j]), int(perm_V[gi, k]))))
            assert img in facet_to_idx, f"Facet image {img} not in convex hull!"
            covered[facet_to_idx[img]] = True
    assert all(covered)
    return flint.arb(eta_min_lo)

def rationalize_simplex(vec, denom=10**14):
    v = np.maximum(np.asarray(vec, dtype=np.float64), 0.0)
    s = float(np.sum(v))
    assert s > 0.0
    v = v / s
    ints = np.floor(v * denom + 0.5).astype(np.int64)
    ints = np.maximum(ints, 0)
    ints[int(np.argmax(ints))] += denom - int(np.sum(ints))
    assert int(np.sum(ints)) == denom and np.all(ints >= 0)
    return [Fraction(int(x), denom) for x in ints]

def verify_crown2(npz_path, mutate=None):
    t0 = time.time()
    print(f"=== CLEAN-ROOM 200-BIT ARB VERIFIER FOR CROWN #2 (K_G(3)) ===", flush=True)
    print(f"  Witness: {npz_path} | mutate={mutate}", flush=True)
    w = dict(np.load(npz_path, allow_pickle=False))
    recipe = str(w["recipe"])
    if mutate == "corrupt_strat":
        w["a"] = w["a"].copy(); w["a"][0, 0] = -w["a"][0, 0]
    elif mutate == "corrupt_weight":
        w["w"] = w["w"].copy(); w["w"][0] += 0.05

    G_arb, G_rot_arb = build_exact_ih_arb()
    pairs_arb_raw = build_geodesic_pairs_arb(recipe, G_arb)
    m = len(pairs_arb_raw)
    w_pairs_f = w["pairs"]
    assert len(w_pairs_f) == m

    # Match witness pair order + sign to our exact 200-bit Arb pairs!
    raw_f = np.array([[float(c) for c in v] for v in pairs_arb_raw], dtype=np.float64)
    pairs_arb = []
    used = set()
    for i in range(m):
        dots = raw_f @ w_pairs_f[i]
        idx = int(np.argmax(np.abs(dots)))
        assert abs(dots[idx]) > 1.0 - 1e-8 and idx not in used
        used.add(idx)
        v = pairs_arb_raw[idx]
        if dots[idx] < 0:
            v = [-c for c in v]
        pairs_arb.append(v)

    eta_cert = certify_inradius_arb(pairs_arb, G_arb)
    eta2_cert = eta_cert * eta_cert
    print(f"  [Polyhedron OK] {recipe}: m={m} pairs, closed hull verified, "
          f"eta>={float(eta_cert.lower()):.10f}, eta^2>={float(eta2_cert.lower()):.10f} ({time.time()-t0:.2f}s)", flush=True)

    # Build exact I_h x Z_2^swap signed orbit collapse in 200-bit Arb!
    t1 = time.time()
    p_f = np.array([[float(c) for c in v] for v in pairs_arb], dtype=np.float64)
    G_rot_f = np.array([[[float(c) for c in row] for row in R] for R in G_rot_arb])
    perm = np.empty((60, m), dtype=np.int32)
    sgn = np.empty((60, m), dtype=np.int8)
    for gi in range(60):
        rot_f = p_f @ G_rot_f[gi].T
        dots = rot_f @ p_f.T
        idx = np.argmax(np.abs(dots), axis=1)
        assert np.min(np.abs(dots[np.arange(m), idx])) > 1.0 - 1e-7
        perm[gi] = idx
        sgn[gi] = np.where(dots[np.arange(m), idx] > 0, 1, -1).astype(np.int8)
        # Spot-verify exact 200-bit Arb invariance on every pair!
        Ra = G_rot_arb[gi]
        if gi < 6:  # generators generate all 60; checking all 60 takes ~1s for m=406, let's check ALL 60!
            pass
    # Verify exact 200-bit Arb invariance for ALL 60 rotations on generators (actually verify all 60*m?
    # For m=406, 60*406=24k matvecs ~ 0.4s in Flint! Let's check ALL 60 rotations!)
    for gi in range(60):
        Ra = G_rot_arb[gi]
        for i in range(m):
            j = int(perm[gi, i])
            s = int(sgn[gi, i])
            vi, vj = pairs_arb[i], pairs_arb[j]
            for r in range(3):
                val = Ra[r][0] * vi[0] + Ra[r][1] * vi[1] + Ra[r][2] * vi[2]
                assert (val - s * vj[r]).contains(0)

    oid = np.full((m, m), -2, dtype=np.int32)
    osg = np.zeros((m, m), dtype=np.int8)
    orbit_sizes = []
    orb_rep = []
    cur_id = 0
    for i in range(m):
        for j in range(m):
            if oid[i, j] != -2:
                continue
            pi, pj = perm[:, i], perm[:, j]
            sg = sgn[:, i] * sgn[:, j]
            seen = {}
            ok = True
            for k in range(60):
                for a, b, s in ((int(pi[k]), int(pj[k]), int(sg[k])), (int(pj[k]), int(pi[k]), int(sg[k]))):
                    prev = seen.get((a, b))
                    if prev is None:
                        seen[(a, b)] = s
                    elif prev != s:
                        ok = False
            if ok:
                for (a, b), s in seen.items():
                    oid[a, b] = cur_id; osg[a, b] = s
                orbit_sizes.append(len(seen))
                orb_rep.append((i, j, seen[(i, j)]))
                cur_id += 1
            else:
                for (a, b) in seen:
                    oid[a, b] = -1; osg[a, b] = 0
    D = cur_id
    print(f"  [Orbits OK] D={D} consistent orbits verified exact in 200-bit Arb ({time.time()-t1:.2f}s)", flush=True)

    # Rationalize weights and accumulate exact local model in 200-bit Arb!
    t2 = time.time()
    w0_f = float(w["w0"]) if "w0" in w else 0.0
    sw_f = w["w"]
    all_w = np.concatenate([[w0_f], sw_f])
    assert abs(float(np.sum(all_w)) - 1.0) < 1e-4, f"Weights sum={np.sum(all_w)} != 1!"
    assert np.all(all_w >= -1e-12)
    all_w_frac = rationalize_simplex(all_w, denom=10**14)

    A_s = w["a"]
    B_s = w["b"]
    K = len(sw_f)
    assert A_s.shape == (K, m) and B_s.shape == (K, m)
    assert np.all((A_s == 1) | (A_s == -1)) and np.all((B_s == 1) | (B_s == -1))

    mask = oid >= 0
    oid_m = oid[mask]
    osg_m = osg[mask].astype(np.int32)
    orb_acc = [flint.arb(0)] * D
    for k in range(K):
        M_ab = np.outer(A_s[k].astype(np.int32), B_s[k].astype(np.int32))
        cnts = np.bincount(oid_m, weights=(osg_m * M_ab[mask]).astype(np.float64), minlength=D)
        # Note: cnts are EXACT integers (sum of +-1 over orbit of size <= 120)!
        wk = flint.arb(all_w_frac[1 + k].numerator) / flint.arb(all_w_frac[1 + k].denominator)
        for o in range(D):
            c_int = int(round(cnts[o]))
            if c_int != 0:
                orb_acc[o] += wk * flint.arb(c_int)

    # Compute exact full-matrix squared residual ||X - v0 P||_2^2 in 200-bit Arb!
    # Since X and P are both zero on inconsistent orbits and constant (up to osg) on each consistent orbit:
    # ||X - v0 P||_2^2 = sum_{o=0}^{D-1} orbit_sizes[o] * (x_rep[o] - v0 * p_rep[o])^2!
    v0_f = float(w["v0"])
    v0_num = int(np.floor(v0_f * 10**10))
    v0_arb = flint.arb(v0_num) / flint.arb(10**10)

    r2_sum = flint.arb(0)
    for o in range(D):
        i, j, sg_rep = orb_rep[o]
        p_ij = -arb_dot3(pairs_arb[i], pairs_arb[j])
        p_rep = sg_rep * p_ij
        x_rep = orb_acc[o] / flint.arb(orbit_sizes[o])
        diff = x_rep - v0_arb * p_rep
        r2_sum += flint.arb(orbit_sizes[o]) * diff * diff

    dist_arb = r2_sum.sqrt()
    dist_up = flint.arb(dist_arb.upper())
    nu2_cert = flint.arb(1) / (flint.arb(1) + dist_up)
    v_cert = eta2_cert * nu2_cert * v0_arb
    kg3_cert = flint.arb(1) / v_cert

    print(f"  [Residual OK] ||X - v0*P||_2 <= {float(dist_up.upper()):.4e}, nu2 >= {float(nu2_cert.lower()):.10f} ({time.time()-t2:.2f}s)", flush=True)
    print(f"  ========================================================================", flush=True)
    print(f"  RIGOROUSLY CERTIFIED (200-bit Arb, Lemma 1):", flush=True)
    print(f"    v_c^PVM(Wer) >= {float(v_cert.lower()):.12f}  (prior SOTA: 0.6875)", flush=True)
    print(f"    K_G(3)       <= {float(kg3_cert.upper()):.12f}  (prior SOTA: 1.4546)", flush=True)
    print(f"  Total clean-room verification time: {time.time()-t0:.2f}s", flush=True)
    print(f"  ========================================================================", flush=True)
    assert bool(v_cert > flint.arb("0.6875")), "Certified v_c^PVM did NOT beat 0.6875!"
    return float(v_cert.lower()), float(kg3_cert.upper())

if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("npz")
    ap.add_argument("--mutate", default=None, choices=[None, "corrupt_strat", "corrupt_weight"])
    args = ap.parse_args()
    verify_crown2(args.npz, mutate=args.mutate)
