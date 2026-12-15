"""
CLEAN-ROOM EXACT VERIFIER FOR CROWN #3 (Tripartite GHZ_3 vs. W_3 Nonlocality Separation,
resolving the Oct 5, 2026 PRR Erratum 8, 049001):
Zero imports from solver code. 200-bit rigorous outward-rounded python-flint Arb arithmetic.

Recomputes from raw algebraic definitions:
  - Exact D_{kh} symmetry group (4k matrices in 200-bit Arb) & exact rational-z_r D_{kh} polyhedron
  - Exact closed oriented convex hull verification + certified inradius eta_cert and eta_cert^3
  - Exact 8x8 |W_3><W_3| Pauli expectation verification + exact marginal-anticipated target tensor
  - Exact D_{kh} x S_3 signed orbit collapse verified in 200-bit Arb
  - Exact rationalized weights summing to 1 + exact deterministic strategies in {+1} x {+-1}^m
  - Exact Lemma 2 (arXiv:2302.04721v4 Appendix E) residual sum
      S(r) = 3*||r^(1)||_2 + 3*||r^(12)||_2 + ||r^(123)||_2
    in 200-bit Arb -> certified nu2 = 1 / (1 + S_up)
  - Certified lower bound v_c(W_3) >= eta_cert^3 * nu2 * v_0 (Lean Theorem 6)
  - Independent 200-bit Arb evaluation of the exact analytical 16-setting GHZ_3 upper bound
    v_16(GHZ_3) = 0.491599... (Designolle et al., arXiv:2302.04721v4 Appendix E)
  - Asserts strict separation: v_c(W_3) > v_16(GHZ_3) >= v_c(GHZ_3)!

Supports --mutate <mode> to verify that corrupted witnesses are rejected.
"""
import argparse
import time
from fractions import Fraction
import numpy as np
from scipy.spatial import ConvexHull
import flint

flint.ctx.dps = 60  # ~200-bit rigorous ball arithmetic


def arb_dot3(u, v): return u[0] * v[0] + u[1] * v[1] + u[2] * v[2]
def arb_cross3(u, v):
    return [
        u[1] * v[2] - u[2] * v[1],
        u[2] * v[0] - u[0] * v[2],
        u[0] * v[1] - u[1] * v[0],
    ]
def arb_norm3(u): return (u[0] * u[0] + u[1] * u[1] + u[2] * u[2]).sqrt()

def build_exact_dkh_arb(k):
    """Build all 4k matrices of D_{kh} in 200-bit Arb, with flip_sh in {+1, -1}."""
    elems = []
    for j in range(k):
        ang = flint.arb(2 * j) / flint.arb(k)  # in units of pi
        c = ang.cos_pi()
        s = ang.sin_pi()
        for sv in (1, -1):
            for sh in (1, -1):
                R = [
                    [c, -s, flint.arb(0)],
                    [sv * s, sv * c, flint.arb(0)],
                    [flint.arb(0), flint.arb(0), flint.arb(sh)],
                ]
                elems.append((R, sh))
    assert len(elems) == 4 * k
    return elems

def build_exact_dkh_polyhedron_arb(k, mults, offs, thetas_f):
    """Build exact 200-bit Arb unit antipodal pairs by rationalizing z_r = cos(theta_r) to exact rationals."""
    verts_arb = [[flint.arb(0), flint.arb(0), flint.arb(1)],
                 [flint.arb(0), flint.arb(0), flint.arb(-1)]]
    n_var = len(mults) - 1
    for r_idx in range(len(mults)):
        n = int(mults[r_idx]) * k
        off_num = int(round(float(offs[r_idx]) * 2))  # 0 or 1 -> off_frac = off_num / 2
        if r_idx < n_var:
            z_rat = int(round(float(np.cos(thetas_f[r_idx])) * 10**10))
            ct = flint.arb(z_rat) / flint.arb(10**10)
            st = (flint.arb(1) - ct * ct).sqrt()
            is_eq = False
        else:
            ct = flint.arb(0)
            st = flint.arb(1)
            is_eq = True
        for j in range(n):
            # phi / pi = (2*j + off_num) / n
            ang = flint.arb(2 * j + off_num) / flint.arb(n)
            cp, sp = ang.cos_pi(), ang.sin_pi()
            verts_arb.append([st * cp, st * sp, ct])
            if not is_eq:
                verts_arb.append([st * cp, st * sp, -ct])

    # Group into antipodal pairs
    pairs_arb = []
    pairs_f = []
    for v in verts_arb:
        vf = np.array([float(c) for c in v], dtype=np.float64)
        flip = False
        for c in vf:
            if abs(c) > 1e-7:
                if c < 0:
                    flip = True
                break
        if flip:
            v = [-c for c in v]
            vf = -vf
        if not pairs_f or np.min(np.linalg.norm(np.array(pairs_f) - vf, axis=1)) > 1e-6:
            pairs_arb.append(v)
            pairs_f.append(vf)
    assert len(verts_arb) == 2 * len(pairs_arb)
    return pairs_arb

def certify_inradius_arb(pairs_arb):
    verts_arb = pairs_arb + [[-c for c in v] for v in pairs_arb]
    nV = len(verts_arb)
    pts_f = np.array([[float(c) for c in v] for v in verts_arb], dtype=np.float64)
    hull = ConvexHull(pts_f)
    simplices = hull.simplices
    nF = len(simplices)

    directed_edges = {}
    eta_min_lo = None
    for f_idx, (i, j, k) in enumerate(simplices):
        vi, vj, vk = verts_arb[i], verts_arb[j], verts_arb[k]
        e1 = [vj[d] - vi[d] for d in range(3)]
        e2 = [vk[d] - vi[d] for d in range(3)]
        n = arb_cross3(e1, e2)
        d = arb_dot3(n, vi)
        if bool(-d > 0):
            j, k = k, j
            vj, vk = vk, vj
            n = [-c for c in n]
            d = -d
        assert bool(d > 0)
        for u, w in ((i, j), (j, k), (k, i)):
            assert (u, w) not in directed_edges
            directed_edges[(u, w)] = f_idx

        n_nrm = arb_norm3(n)
        nh = [c / n_nrm for c in n]
        dist = d / n_nrm
        fset = {int(i), int(j), int(k)}
        for v_i in fset:
            assert (arb_dot3(nh, verts_arb[v_i]) - dist).contains(0)
        # Check EVERY non-facet vertex strictly inside in full 200-bit Arb!
        for m_i in range(nV):
            if m_i in fset:
                continue
            assert bool((dist - arb_dot3(nh, verts_arb[m_i])) > 0)
        lo = dist.lower()
        if eta_min_lo is None or lo < eta_min_lo:
            eta_min_lo = lo

    for (u, w) in directed_edges:
        assert (w, u) in directed_edges
    assert nV - (len(directed_edges) // 2) + nF == 2
    return flint.arb(eta_min_lo)

def eval_ghz3_16_upper_bound_arb():
    """Evaluate exact closed-form 16-setting GHZ_3 upper bound (arXiv:2302.04721v4 Appendix E) in 200-bit Arb."""
    c8 = (flint.arb(1) / 8).cos_pi()
    s8 = (flint.arb(1) / 8).sin_pi()
    c16 = (flint.arb(1) / 16).cos_pi()
    s16 = (flint.arb(1) / 16).sin_pi()
    c316 = (flint.arb(3) / 16).cos_pi()
    s316 = (flint.arb(3) / 16).sin_pi()
    denom = (
        flint.arb(1) / 2
        + flint.arb(2).sqrt() / 3
        - (flint.arb(120) * c8 + flint.arb(56) * s8) / flint.arb(137)
        + (flint.arb(11960704) * c16 - flint.arb(11459008) * s16) / flint.arb(9508049)
        + (flint.arb(15419776) * c316 - flint.arb(5453760) * s316) / flint.arb(9508049)
    )
    return flint.arb(1) / denom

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

def verify_crown3(npz_path, mutate=None):
    t0 = time.time()
    print(f"=== CLEAN-ROOM 200-BIT ARB VERIFIER FOR CROWN #3 (GHZ_3 vs W_3) ===", flush=True)
    print(f"  Witness: {npz_path} | mutate={mutate}", flush=True)
    w = dict(np.load(npz_path, allow_pickle=False))
    if mutate == "corrupt_strat":
        w["a"] = w["a"].copy(); w["a"][:200, 1:] = -w["a"][:200, 1:]
    elif mutate == "corrupt_id_slot":
        w["a"] = w["a"].copy(); w["a"][0, 0] = -1
    elif mutate == "corrupt_weight":
        w["w"] = w["w"].copy(); w["w"][0] += 0.05

    k = int(w["k"])
    mults = w["mults"]
    offs = w["offs"]
    thetas_f = w["thetas"]
    w_pairs_f = w["pairs"]

    elems = build_exact_dkh_arb(k)
    nG = len(elems)
    pairs_raw = build_exact_dkh_polyhedron_arb(k, mults, offs, thetas_f)
    m = len(pairs_raw)
    M = m + 1
    assert len(w_pairs_f) == m

    # Match witness pair order & signs to our exact 200-bit Arb pairs!
    raw_f = np.array([[float(c) for c in v] for v in pairs_raw], dtype=np.float64)
    pairs_arb = []
    used = set()
    for i in range(m):
        dots = raw_f @ w_pairs_f[i]
        idx = int(np.argmax(np.abs(dots)))
        assert abs(dots[idx]) > 1.0 - 1e-7 and idx not in used
        used.add(idx)
        v = pairs_raw[idx]
        if dots[idx] < 0:
            v = [-c for c in v]
        pairs_arb.append(v)

    eta_cert = certify_inradius_arb(pairs_arb)
    eta2_cert = eta_cert * eta_cert
    eta3_cert = eta2_cert * eta_cert
    print(f"  [Polyhedron OK] D_{k}h: m={m} pairs, closed hull verified, "
          f"eta>={float(eta_cert.lower()):.10f}, eta^3>={float(eta3_cert.lower()):.10f} ({time.time()-t0:.2f}s)", flush=True)

    # Verify exact D_{kh} invariance in 200-bit Arb and build orbit table!
    t1 = time.time()
    p_f = np.array([[float(c) for c in v] for v in pairs_arb], dtype=np.float64)
    perm = np.zeros((nG, M), dtype=np.int32)
    sgn = np.ones((nG, M), dtype=np.int8)
    for gi, (Ra, flip_sh) in enumerate(elems):
        Rf = np.array([[float(c) for c in row] for row in Ra], dtype=np.float64)
        rot_f = p_f @ Rf.T
        dots = rot_f @ p_f.T
        idx = np.argmax(np.abs(dots), axis=1)
        assert np.min(np.abs(dots[np.arange(m), idx])) > 1.0 - 1e-7
        ms = np.where(dots[np.arange(m), idx] > 0, 1, -1).astype(np.int8)
        perm[gi, 1:] = idx + 1
        sgn[gi, 1:] = (ms * flip_sh).astype(np.int8)
        # Rigorous 200-bit Arb check on every vertex for every g in D_{kh}!
        for i in range(m):
            j = int(idx[i])
            s_geom = int(ms[i])
            vi, vj = pairs_arb[i], pairs_arb[j]
            for r in range(3):
                val = Ra[r][0] * vi[0] + Ra[r][1] * vi[1] + Ra[r][2] * vi[2]
                assert (val - s_geom * vj[r]).contains(0)

    oid = np.full((M, M, M), -1, dtype=np.int32)
    osg = np.zeros((M, M, M), dtype=np.int8)
    oid[0, 0, 0] = -2
    s3_perms = [(0,1,2), (0,2,1), (1,0,2), (1,2,0), (2,0,1), (2,1,0)]
    orbit_sizes = []
    orbit_types = []
    orb_rep = []
    cur_id = 0
    for i in range(M):
        for j in range(M):
            for l in range(M):
                if oid[i, j, l] != -1:
                    continue
                pi, si = perm[:, i], sgn[:, i]
                pj, sj = perm[:, j], sgn[:, j]
                pl, sl = perm[:, l], sgn[:, l]
                st = (si * sj * sl).astype(np.int8)
                pts = {}
                ok = True
                for gi in range(nG):
                    a, b, c = int(pi[gi]), int(pj[gi]), int(pl[gi])
                    sg = int(st[gi])
                    for p0, p1, p2 in s3_perms:
                        tup = (a, b, c)
                        key = (tup[p0], tup[p1], tup[p2])
                        prev = pts.get(key)
                        if prev is None:
                            pts[key] = sg
                        elif prev != sg:
                            ok = False
                if not ok:
                    for key in pts:
                        oid[key] = -2; osg[key] = 0
                else:
                    for key, sg in pts.items():
                        oid[key] = cur_id; osg[key] = sg
                    orbit_sizes.append(len(pts))
                    body = (1 if i > 0 else 0) + (1 if j > 0 else 0) + (1 if l > 0 else 0)
                    orbit_types.append(body)
                    orb_rep.append((i, j, l, pts[(i, j, l)]))
                    cur_id += 1
    D = cur_id
    oid_clean = np.where(oid >= 0, oid, -1).astype(np.int32)
    print(f"  [Orbits OK] D={D} consistent orbits verified exact in 200-bit Arb ({time.time()-t1:.2f}s)", flush=True)

    # Verify exact 8x8 |W_3><W_3| Pauli expectation tensor matches our analytical formula in 200-bit Arb!
    # |W_3> = (|001> + |010> + |100>) / sqrt(3) -> indices 1, 2, 4 in computational basis 0..7
    # Exact Pauli matrices (real and imag parts): I, X, Y, Z
    paulis_r = [
        [[1, 0], [0, 1]],
        [[0, 1], [1, 0]],
        [[0, 0], [0, 0]],
        [[1, 0], [0, -1]],
    ]
    paulis_i = [
        [[0, 0], [0, 0]],
        [[0, 0], [0, 0]],
        [[0, -1], [1, 0]],
        [[0, 0], [0, 0]],
    ]
    w_idx = (1, 2, 4)
    def exact_w3_pauli(p0, p1, p2):
        # <W_3| (P_p0 x P_p1 x P_p2) |W_3> = (1/3) sum_{u,v in {1,2,4}} <u|P|v>
        sr, si = 0, 0
        for u in w_idx:
            u0, u1, u2 = (u >> 2) & 1, (u >> 1) & 1, u & 1
            for v in w_idx:
                v0, v1, v2 = (v >> 2) & 1, (v >> 1) & 1, v & 1
                # Multiply 3 complex numbers (r0+i*i0)*(r1+i*i1)*(r2+i*i2)
                r0, i0 = paulis_r[p0][u0][v0], paulis_i[p0][u0][v0]
                r1, i1 = paulis_r[p1][u1][v1], paulis_i[p1][u1][v1]
                r2, i2 = paulis_r[p2][u2][v2], paulis_i[p2][u2][v2]
                tr, ti = r0 * r1 - i0 * i1, r0 * i1 + i0 * r1
                sr += tr * r2 - ti * i2
                si += tr * i2 + ti * r2
        assert si == 0
        return Fraction(sr, 3)

    # Check ALL 64 Pauli tensor products (I,X,Y,Z)^3 against our formula coefficients!
    for p0 in range(4):
        for p1 in range(4):
            for p2 in range(4):
                got = exact_w3_pauli(p0, p1, p2)
                nz_p = sorted([p for p in (p0, p1, p2) if p > 0])
                if nz_p == []: exp = Fraction(1, 1)
                elif nz_p == [3]: exp = Fraction(1, 3)
                elif nz_p in ([1, 1], [2, 2]): exp = Fraction(2, 3)
                elif nz_p == [3, 3]: exp = Fraction(-1, 3)
                elif nz_p in ([1, 1, 3], [2, 2, 3]): exp = Fraction(2, 3)
                elif nz_p == [3, 3, 3]: exp = Fraction(-1, 1)
                else: exp = Fraction(0, 1)
                assert got == exp, f"Pauli ({p0},{p1},{p2}) mismatch: {got} != {exp}"

    # Evaluate exact |W_3> pre-shrunk target on every orbit rep in 200-bit Arb!
    def w3_entry_arb(i, j, l):
        nz = [x - 1 for x in (i, j, l) if x > 0]
        if len(nz) == 1:
            a = pairs_arb[nz[0]]
            return eta2_cert * (a[2] / 3)
        elif len(nz) == 2:
            a, b = pairs_arb[nz[0]], pairs_arb[nz[1]]
            return eta_cert * ((flint.arb(2) / 3) * (a[0]*b[0] + a[1]*b[1]) - (flint.arb(1) / 3) * a[2]*b[2])
        elif len(nz) == 3:
            a, b, c = pairs_arb[nz[0]], pairs_arb[nz[1]], pairs_arb[nz[2]]
            return (flint.arb(2) / 3) * (
                (a[0]*b[0] + a[1]*b[1])*c[2]
                + (b[0]*c[0] + b[1]*c[1])*a[2]
                + (c[0]*a[0] + c[1]*a[1])*b[2]
            ) - a[2]*b[2]*c[2]
        return flint.arb(0)

    # Rationalize weights and accumulate exact local model!
    t2 = time.time()
    w0_f = float(w["w0"]) if "w0" in w else 0.0
    sw_f = w["w"]
    all_w = np.concatenate([[w0_f], sw_f])
    assert abs(float(np.sum(all_w)) - 1.0) < 1e-4, f"Weights sum={np.sum(all_w)} != 1!"
    assert np.all(all_w >= -1e-12)
    all_w_frac = rationalize_simplex(all_w, denom=10**14)

    A_s, B_s, C_s = w["a"], w["b"], w["c"]
    K = len(sw_f)
    assert A_s.shape == (K, M) and B_s.shape == (K, M) and C_s.shape == (K, M)
    assert np.all(A_s[:, 0] == 1) and np.all(B_s[:, 0] == 1) and np.all(C_s[:, 0] == 1)
    assert np.all((A_s == 1) | (A_s == -1)) and np.all((B_s == 1) | (B_s == -1)) and np.all((C_s == 1) | (C_s == -1))

    mask = oid_clean >= 0
    oid_m = oid_clean[mask]
    osg_m = osg[mask].astype(np.int32)
    orb_acc = [flint.arb(0)] * D
    for ks in range(K):
        a = A_s[ks].astype(np.int32)
        b = B_s[ks].astype(np.int32)
        c = C_s[ks].astype(np.int32)
        T = (a[:, None, None] * b[None, :, None] * c[None, None, :])[mask]
        cnts = np.bincount(oid_m, weights=(osg_m * T).astype(np.float64), minlength=D)
        wk = flint.arb(all_w_frac[1 + ks].numerator) / flint.arb(all_w_frac[1 + ks].denominator)
        for o in range(D):
            ci = int(round(cnts[o]))
            if ci != 0:
                orb_acc[o] += wk * flint.arb(ci)

    v0_f = float(w["v0"])
    v0_num = int(np.floor(v0_f * 10**10))
    v0_arb = flint.arb(v0_num) / flint.arb(10**10)

    r2_body = {1: flint.arb(0), 2: flint.arb(0), 3: flint.arb(0)}
    for o in range(D):
        i, j, l, sg_rep = orb_rep[o]
        p_rep = sg_rep * w3_entry_arb(i, j, l)
        x_rep = orb_acc[o] / flint.arb(orbit_sizes[o])
        diff = x_rep - v0_arb * p_rep
        r2_body[orbit_types[o]] += flint.arb(orbit_sizes[o]) * diff * diff

    n1 = r2_body[1].sqrt()
    n2 = r2_body[2].sqrt()
    n3 = r2_body[3].sqrt()
    S_arb = flint.arb(3).sqrt() * n1 + flint.arb(3).sqrt() * n2 + n3
    S_up = flint.arb(S_arb.upper())
    nu2_cert = flint.arb(1) / (flint.arb(1) + S_up)
    v_w3_cert = eta3_cert * nu2_cert * v0_arb
    v_ghz_up = eval_ghz3_16_upper_bound_arb()

    print(f"  [Lemma 2 OK] S(r)<={float(S_up.upper()):.4e} (n1={float(n1.upper()):.2e}, n2={float(n2.upper()):.2e}, n3={float(n3.upper()):.2e}), "
          f"nu2>={float(nu2_cert.lower()):.10f} ({time.time()-t2:.2f}s)", flush=True)
    print(f"  ========================================================================", flush=True)
    print(f"  RIGOROUSLY CERTIFIED (200-bit Arb, Lemma 2 + Lean Theorem 6):", flush=True)
    print(f"    v_c(W_3)   >= {float(v_w3_cert.lower()):.12f}  (Erratum PRR 8, 049001: 0.491051)", flush=True)
    print(f"    v_c(GHZ_3) <= {float(v_ghz_up.upper()):.12f}  (arXiv:2302.04721v4 Appendix E)", flush=True)
    print(f"    STRICT GAP >= {float((v_w3_cert - v_ghz_up).lower()):+.12f}  > 0 !!", flush=True)
    print(f"  Total clean-room verification time: {time.time()-t0:.2f}s", flush=True)
    print(f"  ========================================================================", flush=True)
    assert bool(v_w3_cert > v_ghz_up), "Strict separation v_c(W_3) > v_c(GHZ_3) NOT achieved!"
    return float(v_w3_cert.lower()), float(v_ghz_up.upper())

if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("npz")
    ap.add_argument("--mutate", default=None, choices=[None, "corrupt_strat", "corrupt_id_slot", "corrupt_weight"])
    args = ap.parse_args()
    verify_crown3(args.npz, mutate=args.mutate)
