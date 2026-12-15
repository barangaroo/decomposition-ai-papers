"""
INDEPENDENT CLEAN-ROOM VERIFIER #2 (mpmath 50-digit arbitrary precision + pure Python Fractions)
Zero python-flint, zero solver imports, zero shared code with Verifier #1 (*_arb.py).

Independently cross-checks ALL THREE CROWNS from raw witness bundles:
  - Crown #1: Two-qubit Werner state POVM Bell locality v_c^POVM(rho_v^Wer) > 1/2
  - Crown #2: Grothendieck constant K_G(3) = 1 / v_c^PVM(rho_v^Wer)
  - Crown #3: Tripartite GHZ_3 vs. W_3 nonlocality separation v_c(W_3) > v_c(GHZ_3)
"""
import argparse
import sys
import time
from fractions import Fraction
import numpy as np
from scipy.spatial import ConvexHull
import mpmath as mp

mp.mp.dps = 55  # 55 decimal digits (~183 bits)


def mp_dot3(u, v):
    return u[0] * v[0] + u[1] * v[1] + u[2] * v[2]

def mp_cross3(u, v):
    return [
        u[1] * v[2] - u[2] * v[1],
        u[2] * v[0] - u[0] * v[2],
        u[0] * v[1] - u[1] * v[0],
    ]

def mp_norm3(u):
    return mp.sqrt(mp_dot3(u, u))

def mp_unit3(u):
    n = mp_norm3(u)
    return [u[0] / n, u[1] / n, u[2] / n]

def build_ih_mp():
    phi = (mp.mpf(1) + mp.sqrt(5)) / 2
    n1 = [mp.mpf(1), mp.mpf(0), mp.mpf(0)]
    n2 = [-mp.mpf(1) / 2, (phi - 1) / 2, -phi / 2]
    n3 = [mp.mpf(0), mp.mpf(0), mp.mpf(1)]
    def refl(n):
        return [[(mp.mpf(1) if i == j else mp.mpf(0)) - 2 * n[i] * n[j] for j in range(3)] for i in range(3)]
    gens = [refl(n1), refl(n2), refl(n3)]
    def matmul(A, B):
        return [[sum(A[i][k] * B[k][j] for k in range(3)) for j in range(3)] for i in range(3)]
    def key(M):
        return tuple(int(round(float(M[i][j]) * 1e6)) for i in range(3) for j in range(3))
    I = [[mp.mpf(1 if i == j else 0) for j in range(3)] for i in range(3)]
    grp = [I]
    seen = {key(I)}
    q = [I]
    while q:
        cur = q.pop()
        for g in gens:
            nxt = matmul(cur, g)
            k = key(nxt)
            if k not in seen:
                seen.add(k)
                grp.append(nxt)
                q.append(nxt)
    assert len(grp) == 120
    return grp

def build_u3I_mp(G_mp):
    phi = (mp.mpf(1) + mp.sqrt(5)) / 2
    seeds = [
        [mp.mpf(1), phi, mp.mpf(0)],
        [mp.mpf(0), phi + 1, mp.mpf(1)],
        [mp.mpf(1), 3 * phi, mp.mpf(0)],
    ]
    verts = []
    seen = set()
    for s in seeds:
        su = mp_unit3(s)
        for R in G_mp:
            p = [sum(R[i][j] * su[j] for j in range(3)) for i in range(3)]
            k = tuple(int(round(float(c) * 1e6)) for c in p)
            if k not in seen:
                seen.add(k)
                verts.append(p)
    assert len(verts) == 92
    return verts

def certify_inradius_mp(verts_mp, G_mp=None):
    """Certify closed oriented convex hull and inradius in full 55-digit mpmath (zero float filtering!).
    When G_mp is given, verifies exact G_mp vertex invariance and checks all nV vertices in full mpmath
    on every G_mp-orbit of facets; otherwise checks all nV vertices on every facet directly."""
    nV = len(verts_mp)
    pts_f = np.array([[float(c) for c in v] for v in verts_mp], dtype=np.float64)
    hull = ConvexHull(pts_f)
    nF = len(hull.simplices)
    edges = set()
    facet_sets = []
    for (i, j, k) in hull.simplices:
        vi, vj, vk = verts_mp[i], verts_mp[j], verts_mp[k]
        n = mp_cross3([vj[d] - vi[d] for d in range(3)], [vk[d] - vi[d] for d in range(3)])
        d = mp_dot3(n, vi)
        if d < 0:
            j, k = k, j; d = -d
        assert d > 0
        for e in ((int(i), int(j)), (int(j), int(k)), (int(k), int(i))):
            assert e not in edges
            edges.add(e)
        facet_sets.append(tuple(sorted((int(i), int(j), int(k)))))
    for (u, w) in edges:
        assert (w, u) in edges
    assert nV - len(edges) // 2 + nF == 2

    eta_min = mp.mpf(2)
    if G_mp is not None:
        G_f = np.array([[[float(c) for c in row] for row in R] for R in G_mp], dtype=np.float64)
        perm_V = np.empty((len(G_mp), nV), dtype=np.int32)
        for gi, Rm in enumerate(G_mp):
            dots = (pts_f @ G_f[gi].T) @ pts_f.T
            idx = np.argmax(dots, axis=1)
            perm_V[gi] = idx
            for i in range(nV):
                vi, vj = verts_mp[i], verts_mp[int(idx[i])]
                for r in range(3):
                    assert abs(Rm[r][0]*vi[0] + Rm[r][1]*vi[1] + Rm[r][2]*vi[2] - vj[r]) < mp.mpf("1e-45")
        fto = {fs: idx for idx, fs in enumerate(facet_sets)}
        cov = [False] * nF
        for fi, fs in enumerate(facet_sets):
            if cov[fi]: continue
            i, j, k = fs
            vi, vj, vk = verts_mp[i], verts_mp[j], verts_mp[k]
            n = mp_cross3([vj[d] - vi[d] for d in range(3)], [vk[d] - vi[d] for d in range(3)])
            d = mp_dot3(n, vi)
            if d < 0: n = [-c for c in n]; d = -d
            nh = mp_unit3(n); dist = d / mp_norm3(n)
            fset = {i, j, k}
            for m_i in range(nV):
                val = mp_dot3(nh, verts_mp[m_i])
                if m_i in fset:
                    assert abs(val - dist) < mp.mpf("1e-45")
                else:
                    assert val < dist - mp.mpf("1e-12")
            if dist < eta_min: eta_min = dist
            for gi in range(len(G_mp)):
                img = tuple(sorted((int(perm_V[gi, i]), int(perm_V[gi, j]), int(perm_V[gi, k]))))
                cov[fto[img]] = True
        assert all(cov)
    else:
        for (i, j, k) in facet_sets:
            vi, vj, vk = verts_mp[i], verts_mp[j], verts_mp[k]
            n = mp_cross3([vj[d] - vi[d] for d in range(3)], [vk[d] - vi[d] for d in range(3)])
            d = mp_dot3(n, vi)
            if d < 0: n = [-c for c in n]; d = -d
            nh = mp_unit3(n); dist = d / mp_norm3(n)
            fset = {i, j, k}
            for m_i in range(nV):
                val = mp_dot3(nh, verts_mp[m_i])
                if m_i in fset:
                    assert abs(val - dist) < mp.mpf("1e-45")
                else:
                    assert val < dist - mp.mpf("1e-12")
            if dist < eta_min: eta_min = dist
    return eta_min - mp.mpf("1e-40")

def rat_simplex(vec, denom=10**13):
    v = np.maximum(np.asarray(vec, dtype=np.float64), 0.0)
    v /= float(np.sum(v))
    ints = np.floor(v * denom + 0.5).astype(np.int64)
    ints = np.maximum(ints, 0)
    ints[int(np.argmax(ints))] += denom - int(np.sum(ints))
    assert int(np.sum(ints)) == denom and np.all(ints >= 0)
    return [Fraction(int(x), denom) for x in ints]

def frac_mp(fr):
    return mp.mpf(fr.numerator) / mp.mpf(fr.denominator)

def verify_crown1_mp(npz_path):
    t0 = time.time()
    print(f"\n[MPMATH VERIFIER #2] Crown #1: {npz_path}", flush=True)
    w = dict(np.load(npz_path, allow_pickle=False))
    G_mp = build_ih_mp()
    verts_mp = build_u3I_mp(G_mp)
    verts_f = np.array([[float(c) for c in v] for v in verts_mp], dtype=np.float64)
    eta = certify_inradius_mp(verts_mp)

    # Match u3I_verts from witness
    assert "u3I_verts" in w, "Witness must contain self-contained u3I_verts!"
    w_vf = w["u3I_verts"]
    idx_map = [int(np.argmax(verts_f @ w_vf[i])) for i in range(92)]
    assert len(set(idx_map)) == 92 and all(float(verts_f[idx_map[i]] @ w_vf[i]) > 1 - 1e-8 for i in range(92))

    # Reconstruct M_0 in 55-digit mpmath
    s3 = mp.sqrt(3) / 2
    tr_seed = [[mp.mpf(1), mp.mpf(0), mp.mpf(0)], [-mp.mpf(1)/2, s3, mp.mpf(0)], [-mp.mpf(1)/2, -s3, mp.mpf(0)]]
    trines_mp, trines_f, seen_tr = [], [], set()
    for R in G_mp:
        Ur = [[sum(R[i][j] * v[j] for j in range(3)) for i in range(3)] for v in tr_seed]
        Uf = np.array([[float(c) for c in u] for u in Ur])
        idx = np.lexsort((np.round(Uf[:, 2], 5), np.round(Uf[:, 1], 5), np.round(Uf[:, 0], 5)))
        k = tuple(np.round(Uf[idx].ravel(), 5))
        if k not in seen_tr:
            seen_tr.add(k)
            trines_mp.append([Ur[i] for i in idx]); trines_f.append(Uf[idx])
    assert len(trines_mp) == 30

    offs = w["m0_offs"]
    L = len(offs) - 1
    m0_mp = []
    for x in range(L):
        a0, a1 = int(offs[x]), int(offs[x + 1])
        k = a1 - a0
        Uf = w["m0_U"][a0:a1]
        if k == 2:
            i0 = int(np.argmax(verts_f @ Uf[0]))
            i1 = int(np.argmax(verts_f @ Uf[1]))
            m0_mp.append(([mp.mpf(1), mp.mpf(1)], [verts_mp[i0], verts_mp[i1]]))
        elif k == 3:
            matched = None
            for ti, tf in enumerate(trines_f):
                if np.max(np.abs(tf - Uf)) < 1e-6:
                    matched = trines_mp[ti]; break
            assert matched is not None
            m0_mp.append(([mp.mpf(2)/3]*3, matched))
        elif k == 4:
            vids = [int(np.argmax(verts_f @ Uf[j])) for j in range(4)]
            U = [verts_mp[i] for i in vids]
            A = mp.matrix([[1,1,1,1], [U[0][0],U[1][0],U[2][0],U[3][0]],
                           [U[0][1],U[1][1],U[2][1],U[3][1]], [U[0][2],U[1][2],U[2][2],U[3][2]]])
            sol = mp.lu_solve(A, mp.matrix([2, 0, 0, 0]))
            a = [sol[j] for j in range(4)]
            assert all(x > 0 for x in a)
            m0_mp.append((a, U))
        else:
            raise AssertionError(f"Bad k={k}")
        # Verify exact POVM completeness
        a_l, U_l = m0_mp[-1]
        assert abs(sum(a_l) - 2) < mp.mpf("1e-45")
        for d in range(3):
            assert abs(sum(a_l[j] * U_l[j][d] for j in range(k))) < mp.mpf("1e-45")

    # Step 2: verify all 2,632 orbits using exact 3-axis projective absorption!
    proj_vecs = [np.array([float(c) for c in m0_mp[x][1][0]]) for x in range(46)]
    best_det, bt = 0.0, None
    for i in range(46):
        for j in range(i + 1, 46):
            for k_i in range(j + 1, 46):
                det = abs(float(np.linalg.det([proj_vecs[i], proj_vecs[j], proj_vecs[k_i]])))
                if det > best_det:
                    best_det, bt = det, (i, j, k_i)
                    if det > 0.98: break
            if best_det > 0.98: break
        if best_det > 0.98: break
    e1, e2, e3 = [m0_mp[idx][1][0] for idx in bt]
    E_inv = mp.matrix([[e1[0],e2[0],e3[0]],[e1[1],e2[1],e3[1]],[e1[2],e2[2],e3[2]]]) ** (-1)

    p_effs = [[[a[j], a[j]*U[j][0], a[j]*U[j][1], a[j]*U[j][2]] for j in range(len(a))] for a, U in m0_mp]
    n_orbits = len(w["rep_k"])
    assert n_orbits == 2632
    mu2_num = int(np.floor((float(np.min(w["mus"])) - 3e-6) * 10**7))
    mu2_cert = mp.mpf(mu2_num) / mp.mpf(10**7)
    delta = mp.mpf(1) / mp.mpf(10**6)
    one_m_d = 1 - delta
    z_cur = 0
    max_r = mp.mpf(0)
    for ri in range(n_orbits):
        k_out = int(w["rep_k"][ri])
        tup = [idx_map[int(w["rep_verts"][ri, j])] for j in range(k_out)]
        U = [verts_mp[i] for i in tup]
        if k_out == 2:
            a = [mp.mpf(1), mp.mpf(1)]
        elif k_out == 3:
            nh = mp_unit3(mp_cross3(U[0], U[1]))
            w0 = abs(mp_dot3(mp_cross3(U[1], U[2]), nh))
            w1 = abs(mp_dot3(mp_cross3(U[2], U[0]), nh))
            w2 = abs(mp_dot3(mp_cross3(U[0], U[1]), nh))
            ws = w0 + w1 + w2
            a = [2*w0/ws, 2*w1/ws, 2*w2/ws]
        else:
            A = mp.matrix([[1,1,1,1], [U[0][0],U[1][0],U[2][0],U[3][0]],
                           [U[0][1],U[1][1],U[2][1],U[3][1]], [U[0][2],U[1][2],U[2][2],U[3][2]]])
            sol = mp.lu_solve(A, mp.matrix([2, 0, 0, 0]))
            a = [sol[j] for j in range(4)]

        p0, p1 = int(w["w2_ptr"][ri]), int(w["w2_ptr"][ri + 1])
        pks = w["w2_pk"][p0:p1]
        qs_f = w["w2_q"][p0:p1]
        assert abs(float(np.sum(qs_f)) - 1.0) < 1e-4
        qs_fr = rat_simplex(qs_f, denom=10**12)
        F = [[mp.mpf(0)] * 4 for _ in range(k_out)]
        for li, pk in enumerate(pks):
            pk = int(pk)
            zb0, zb1 = int(w["w2_zptr"][z_cur]), int(w["w2_zptr"][z_cur + 1])
            z_cur += 1
            z_blk = w["w2_z"][zb0:zb1, :k_out]
            for j, eff in enumerate(p_effs[pk]):
                prow = rat_simplex(z_blk[j], denom=10**11)
                for aa in range(k_out):
                    zm = frac_mp(qs_fr[li] * prow[aa])
                    for c in range(4):
                        F[aa][c] += zm * eff[c]
        s_t = float(mu2_cert) / ((1.0 - 1e-6) * float(w["mus"][ri]))
        assert 0.0 < s_t <= 1.0
        s_mp = mp.mpf(min(10**12, max(0, int(np.floor(s_t * 10**12 + 0.5))))) / mp.mpf(10**12)
        for aa in range(k_out):
            c_R = (a[aa] - one_m_d * (s_mp * F[aa][0] + (1 - s_mp) * a[aa])) / delta
            d_R = [(mu2_cert * a[aa] * U[aa][d] - one_m_d * s_mp * F[aa][1 + d]) / delta for d in range(3)]
            lam = E_inv * mp.matrix(d_R)
            for j in range(3):
                r = 3 * abs(lam[j]) / c_R
                assert r < mp.mpf("0.99"), f"Step 2 failed at orbit {ri}: {float(r)}"
                if r > max_r: max_r = r

    # Step 3: verify FULL N x N table in 55-digit mpmath!
    N = int(offs[-1])
    alpha_flat, U_flat = [], []
    for a, U in m0_mp:
        alpha_flat.extend(a); U_flat.extend(U)
    U_m0_f = [np.array([[float(c) for c in u] for u in U]) for _, U in m0_mp]
    pmap = {}
    for x, Uf in enumerate(U_m0_f):
        idx = np.lexsort((np.round(Uf[:, 2], 5), np.round(Uf[:, 1], 5), np.round(Uf[:, 0], 5)))
        pmap[tuple(np.round(Uf[idx].ravel(), 4))] = x
    G_f = np.array([[[float(c) for c in row] for row in R] for R in G_mp])
    perm_N = np.empty((120, N), dtype=np.int32)
    for gi in range(120):
        for x in range(L):
            Ur = U_m0_f[x] @ G_f[gi].T
            idx = np.lexsort((np.round(Ur[:, 2], 5), np.round(Ur[:, 1], 5), np.round(Ur[:, 0], 5)))
            y = pmap[tuple(np.round(Ur[idx].ravel(), 4))]
            mb = np.argmax(Ur @ U_m0_f[y].T, axis=1)
            for ai in range(len(m0_mp[x][0])):
                perm_N[gi, offs[x] + ai] = offs[y] + int(mb[ai])
    oid = np.full((N, N), -1, dtype=np.int32)
    osizes, oreps = [], []
    cur_o = 0
    for i in range(N):
        for j in range(N):
            if oid[i, j] != -1: continue
            pi, pj = perm_N[:, i], perm_N[:, j]
            pts = set()
            for gi in range(120):
                pts.add((int(pi[gi]), int(pj[gi])))
                pts.add((int(pj[gi]), int(pi[gi])))
            for (r, c) in pts: oid[r, c] = cur_o
            osizes.append(len(pts)); oreps.append((i, j)); cur_o += 1
    D = cur_o
    all_w = np.concatenate([[float(w["step3_w0"])], w["step3_w"]])
    assert abs(float(np.sum(all_w)) - 1.0) < 1e-4
    w_fr = rat_simplex(all_w, denom=10**14)
    w0_mp = frac_mp(w_fr[0])
    orb_acc = [mp.mpf(0)] * D
    F_s, G_s = w["step3_F"], w["step3_G"]
    for ks in range(len(w["step3_w"])):
        cnts = np.bincount(oid[np.ix_(F_s[ks], G_s[ks])].ravel(), minlength=D)
        wk = frac_mp(w_fr[1 + ks])
        for o in np.nonzero(cnts)[0]:
            orb_acc[int(o)] += wk * int(cnts[o])
    v0_mp = mp.mpf(int(np.floor(float(w["v0"]) * 10**10))) / mp.mpf(10**10)
    delta_orb = []
    for o in range(D):
        i, j = oreps[o]
        a_ij = alpha_flat[i] * alpha_flat[j] / 4
        p0 = a_ij; p1 = -a_ij * mp_dot3(U_flat[i], U_flat[j])
        delta_orb.append((p0 + v0_mp * p1) - (w0_mp * p0 + orb_acc[o] / osizes[o]))
    pA = [a / 2 for a in alpha_flat]
    dA = [sum(delta_orb[int(oid[i, j])] for j in range(offs[0], offs[1])) for i in range(N)]
    B_m = sum(2 * max(abs(dA[i]) / pA[i] for i in range(offs[x], offs[x + 1])) for x in range(L))
    B_c = mp.mpf(0)
    for o in range(D):
        i, j = oreps[o]
        al, be = pA[i], pA[j]
        gmax = min((al*be)/((1-al)*(1-be)), al/(1-al), be/(1-be), mp.mpf(1))
        B_c += osizes[o] * abs(delta_orb[o] - dA[i]*be - al*dA[j]) / gmax
    B = B_m + B_c + mp.mpf("1e-35")
    eps = B / (1 + B)
    v_cert = (eta * mu2_cert) ** 2 * (1 - eps) * v0_mp
    print(f"  [MPMATH #2 OK] eta={float(eta):.10f}, mu2={float(mu2_cert):.7f}, max_r={float(max_r):.3e}, "
          f"B_ball={float(B):.3e}, v_c^POVM >= {float(v_cert):.12f} > 0.5 ({time.time()-t0:.2f}s)", flush=True)
    assert v_cert > mp.mpf("0.5")

def verify_crown2_mp(npz_path):
    t0 = time.time()
    print(f"\n[MPMATH VERIFIER #2] Crown #2 (K_G(3)): {npz_path}", flush=True)
    w = dict(np.load(npz_path, allow_pickle=False))
    recipe = str(w["recipe"])
    G_mp = build_ih_mp()
    # Build u3u3I or u4u3I directly
    phi = (mp.mpf(1) + mp.sqrt(5)) / 2
    v5 = mp_unit3([mp.mpf(1), phi, mp.mpf(0)])
    ico, ico_f = [], []
    for R in G_mp:
        p = [sum(R[i][j] * v5[j] for j in range(3)) for i in range(3)]
        pf = np.array([float(c) for c in p])
        if not ico_f or np.min(np.linalg.norm(np.array(ico_f) - pf, axis=1)) > 1e-6:
            ico.append(p); ico_f.append(pf)
    def subdiv(vs, k):
        hull = ConvexHull(np.array([[float(c) for c in v] for v in vs]))
        uniq, uniq_f, grid = [], [], {}
        for s in hull.simplices:
            v0, v1, v2 = vs[s[0]], vs[s[1]], vs[s[2]]
            for i in range(k + 1):
                for j in range(k + 1 - i):
                    l = k - i - j
                    p = mp_unit3([i*v0[d] + j*v1[d] + l*v2[d] for d in range(3)])
                    pf = np.array([float(c) for c in p])
                    for c in pf:
                        if abs(c) > 1e-6:
                            if c < 0: p = [-x for x in p]; pf = -pf
                            break
                    key = tuple(np.round(pf * 1e4).astype(int))
                    found = False
                    for dx in (-1,0,1):
                        for dy in (-1,0,1):
                            for dz in (-1,0,1):
                                for idx in grid.get((key[0]+dx, key[1]+dy, key[2]+dz), ()):
                                    if np.linalg.norm(uniq_f[idx] - pf) < 1e-6:
                                        found = True; break
                                if found: break
                            if found: break
                        if found: break
                    if not found:
                        grid.setdefault(key, []).append(len(uniq))
                        uniq.append(p); uniq_f.append(pf)
        return uniq
    p1 = subdiv(ico, 3)
    v1 = p1 + [[-c for c in v] for v in p1]
    raw = subdiv(v1, 3 if recipe == "u3u3I" else 4)
    raw_f = np.array([[float(c) for c in v] for v in raw])
    m = len(raw)
    w_pf = w["pairs"]
    pairs = []
    for i in range(m):
        dots = raw_f @ w_pf[i]
        idx = int(np.argmax(np.abs(dots)))
        assert abs(dots[idx]) > 1 - 1e-8
        pairs.append(raw[idx] if dots[idx] > 0 else [-c for c in raw[idx]])
    eta = certify_inradius_mp(pairs + [[-c for c in v] for v in pairs], G_mp=G_mp)
    G_rot = [R for R in G_mp if (R[0][0]*(R[1][1]*R[2][2]-R[1][2]*R[2][1]) - R[0][1]*(R[1][0]*R[2][2]-R[1][2]*R[2][0]) + R[0][2]*(R[1][0]*R[2][1]-R[1][1]*R[2][0])) > 0]
    p_f = np.array([[float(c) for c in v] for v in pairs])
    Gr_f = np.array([[[float(c) for c in row] for row in R] for R in G_rot])
    perm = np.empty((60, m), dtype=np.int32)
    sgn = np.empty((60, m), dtype=np.int8)
    for gi in range(60):
        dots = (p_f @ Gr_f[gi].T) @ p_f.T
        idx = np.argmax(np.abs(dots), axis=1)
        perm[gi] = idx; sgn[gi] = np.where(dots[np.arange(m), idx] > 0, 1, -1)
    oid = np.full((m, m), -2, dtype=np.int32)
    osg = np.zeros((m, m), dtype=np.int8)
    osizes, oreps = [], []
    cur = 0
    for i in range(m):
        for j in range(m):
            if oid[i, j] != -2: continue
            pi, pj, sg = perm[:, i], perm[:, j], sgn[:, i] * sgn[:, j]
            seen, ok = {}, True
            for k in range(60):
                for a, b, s in ((int(pi[k]), int(pj[k]), int(sg[k])), (int(pj[k]), int(pi[k]), int(sg[k]))):
                    if (a, b) in seen:
                        if seen[(a, b)] != s: ok = False
                    else: seen[(a, b)] = s
            if ok:
                for (a, b), s in seen.items(): oid[a, b] = cur; osg[a, b] = s
                osizes.append(len(seen)); oreps.append((i, j, seen[(i, j)])); cur += 1
            else:
                for (a, b) in seen: oid[a, b] = -1; osg[a, b] = 0
    D = cur
    w0_f = float(w["w0"]) if "w0" in w else 0.0
    w_fr = rat_simplex(np.concatenate([[w0_f], w["w"]]), denom=10**14)
    mask = oid >= 0
    oid_m, osg_m = oid[mask], osg[mask].astype(np.int32)
    acc = [mp.mpf(0)] * D
    A_s, B_s = w["a"], w["b"]
    for ks in range(len(w["w"])):
        Mab = np.outer(A_s[ks].astype(np.int32), B_s[ks].astype(np.int32))
        cnts = np.bincount(oid_m, weights=(osg_m * Mab[mask]).astype(np.float64), minlength=D)
        wk = frac_mp(w_fr[1 + ks])
        for o in range(D):
            ci = int(round(cnts[o]))
            if ci: acc[o] += wk * ci
    v0_mp = mp.mpf(int(np.floor(float(w["v0"]) * 10**10))) / mp.mpf(10**10)
    r2 = mp.mpf(0)
    for o in range(D):
        i, j, sgr = oreps[o]
        diff = (acc[o] / osizes[o]) - v0_mp * (-sgr * mp_dot3(pairs[i], pairs[j]))
        r2 += osizes[o] * diff * diff
    dist = mp.sqrt(r2) + mp.mpf("1e-35")
    nu2 = 1 / (1 + dist)
    v_cert = eta * eta * nu2 * v0_mp
    kg3 = 1 / v_cert
    print(f"  [MPMATH #2 OK] {recipe}: eta^2={float(eta*eta):.10f}, dist={float(dist):.3e}, "
          f"v_c^PVM >= {float(v_cert):.12f}, K_G(3) <= {float(kg3):.12f} ({time.time()-t0:.2f}s)", flush=True)
    assert v_cert > mp.mpf("0.6875")

def verify_crown3_mp(npz_path):
    t0 = time.time()
    print(f"\n[MPMATH VERIFIER #2] Crown #3 (GHZ_3 vs W_3): {npz_path}", flush=True)
    w = dict(np.load(npz_path, allow_pickle=False))
    k = int(w["k"]); mults = w["mults"]; offs = w["offs"]; th = w["thetas"]
    # Build exact D_{kh} polyhedron with rational z_r
    verts = [[mp.mpf(0), mp.mpf(0), mp.mpf(1)], [mp.mpf(0), mp.mpf(0), mp.mpf(-1)]]
    n_var = len(mults) - 1
    for r_i in range(len(mults)):
        n = int(mults[r_i]) * k
        onum = int(round(float(offs[r_i]) * 2))
        if r_i < n_var:
            ct = mp.mpf(int(round(float(np.cos(th[r_i])) * 10**10))) / mp.mpf(10**10)
            st = mp.sqrt(1 - ct * ct); is_eq = False
        else:
            ct, st, is_eq = mp.mpf(0), mp.mpf(1), True
        for j in range(n):
            phi = mp.pi * (2 * j + onum) / n
            cp, sp = mp.cos(phi), mp.sin(phi)
            verts.append([st * cp, st * sp, ct])
            if not is_eq: verts.append([st * cp, st * sp, -ct])
    pairs_raw, pairs_f = [], []
    for v in verts:
        vf = np.array([float(c) for c in v])
        for c in vf:
            if abs(c) > 1e-7:
                if c < 0: v = [-x for x in v]; vf = -vf
                break
        if not pairs_f or np.min(np.linalg.norm(np.array(pairs_f) - vf, axis=1)) > 1e-6:
            pairs_raw.append(v); pairs_f.append(vf)
    raw_f = np.array(pairs_f)
    m = len(pairs_raw); M = m + 1
    pairs = []
    for i in range(m):
        dots = raw_f @ w["pairs"][i]
        idx = int(np.argmax(np.abs(dots)))
        assert abs(dots[idx]) > 1 - 1e-7
        pairs.append(pairs_raw[idx] if dots[idx] > 0 else [-x for x in pairs_raw[idx]])
    eta = certify_inradius_mp(pairs + [[-x for x in v] for v in pairs])
    eta2, eta3 = eta * eta, eta * eta * eta

    # D_{kh} x S_3 orbits
    elems = []
    for j in range(k):
        ang = 2 * mp.pi * j / k
        c, s = mp.cos(ang), mp.sin(ang)
        for sv in (1, -1):
            for sh in (1, -1):
                elems.append(([[c,-s,mp.mpf(0)],[sv*s,sv*c,mp.mpf(0)],[mp.mpf(0),mp.mpf(0),mp.mpf(sh)]], sh))
    nG = len(elems)
    pf = np.array([[float(c) for c in v] for v in pairs])
    perm = np.zeros((nG, M), dtype=np.int32)
    sgn = np.ones((nG, M), dtype=np.int8)
    for gi, (Rm, sh) in enumerate(elems):
        Rf = np.array([[float(c) for c in row] for row in Rm])
        dots = (pf @ Rf.T) @ pf.T
        idx = np.argmax(np.abs(dots), axis=1)
        perm[gi, 1:] = idx + 1
        sgn[gi, 1:] = np.where(dots[np.arange(m), idx] > 0, 1, -1) * sh
    oid = np.full((M, M, M), -1, dtype=np.int32)
    osg = np.zeros((M, M, M), dtype=np.int8)
    oid[0,0,0] = -2
    s3p = [(0,1,2),(0,2,1),(1,0,2),(1,2,0),(2,0,1),(2,1,0)]
    osizes, otypes, oreps = [], [], []
    cur = 0
    for i in range(M):
        for j in range(M):
            for l in range(M):
                if oid[i,j,l] != -1: continue
                pi, si, pj, sj, pl, sl = perm[:,i], sgn[:,i], perm[:,j], sgn[:,j], perm[:,l], sgn[:,l]
                st = (si*sj*sl).astype(np.int8)
                pts, ok = {}, True
                for gi in range(nG):
                    t3, sg = (int(pi[gi]), int(pj[gi]), int(pl[gi])), int(st[gi])
                    for p0,p1,p2 in s3p:
                        key = (t3[p0], t3[p1], t3[p2])
                        if key in pts:
                            if pts[key] != sg: ok = False
                        else: pts[key] = sg
                if not ok:
                    for key in pts: oid[key] = -2; osg[key] = 0
                else:
                    for key, sg in pts.items(): oid[key] = cur; osg[key] = sg
                    osizes.append(len(pts))
                    otypes.append((i>0)+(j>0)+(l>0))
                    oreps.append((i, j, l, pts[(i,j,l)]))
                    cur += 1
    D = cur
    oid_c = np.where(oid >= 0, oid, -1).astype(np.int32)
    w0_f = float(w["w0"]) if "w0" in w else 0.0
    w_fr = rat_simplex(np.concatenate([[w0_f], w["w"]]), denom=10**14)
    mask = oid_c >= 0
    oid_m, osg_m = oid_c[mask], osg[mask].astype(np.int32)
    acc = [mp.mpf(0)] * D
    As, Bs, Cs = w["a"], w["b"], w["c"]
    for ks in range(len(w["w"])):
        T = (As[ks].astype(np.int32)[:,None,None]*Bs[ks].astype(np.int32)[None,:,None]*Cs[ks].astype(np.int32)[None,None,:])[mask]
        cnts = np.bincount(oid_m, weights=(osg_m * T).astype(np.float64), minlength=D)
        wk = frac_mp(w_fr[1 + ks])
        for o in range(D):
            ci = int(round(cnts[o]))
            if ci: acc[o] += wk * ci
    v0_mp = mp.mpf(int(np.floor(float(w["v0"]) * 10**10))) / mp.mpf(10**10)
    r2b = {1: mp.mpf(0), 2: mp.mpf(0), 3: mp.mpf(0)}
    for o in range(D):
        i, j, l, sgr = oreps[o]
        nz = [x - 1 for x in (i, j, l) if x > 0]
        if len(nz) == 1:
            pv = eta2 * pairs[nz[0]][2] / 3
        elif len(nz) == 2:
            a, b = pairs[nz[0]], pairs[nz[1]]
            pv = eta * (mp.mpf(2)/3*(a[0]*b[0]+a[1]*b[1]) - a[2]*b[2]/3)
        else:
            a, b, c = pairs[nz[0]], pairs[nz[1]], pairs[nz[2]]
            pv = mp.mpf(2)/3*((a[0]*b[0]+a[1]*b[1])*c[2]+(b[0]*c[0]+b[1]*c[1])*a[2]+(c[0]*a[0]+c[1]*a[1])*b[2]) - a[2]*b[2]*c[2]
        diff = (acc[o] / osizes[o]) - v0_mp * (sgr * pv)
        r2b[otypes[o]] += osizes[o] * diff * diff
    S = mp.sqrt(3)*mp.sqrt(r2b[1]) + mp.sqrt(3)*mp.sqrt(r2b[2]) + mp.sqrt(r2b[3]) + mp.mpf("1e-35")
    nu2 = 1 / (1 + S)
    v_w3 = eta3 * nu2 * v0_mp
    v_ghz = 1 / (mp.mpf(1)/2 + mp.sqrt(2)/3 - (120*mp.cos(mp.pi/8)+56*mp.sin(mp.pi/8))/137
                 + (11960704*mp.cos(mp.pi/16)-11459008*mp.sin(mp.pi/16))/9508049
                 + (15419776*mp.cos(3*mp.pi/16)-5453760*mp.sin(3*mp.pi/16))/9508049)
    print(f"  [MPMATH #2 OK] D_{k}h: eta^3={float(eta3):.10f}, S={float(S):.3e}, "
          f"v_c(W_3) >= {float(v_w3):.12f} > v_c(GHZ_3) <= {float(v_ghz):.12f} ({time.time()-t0:.2f}s)", flush=True)
    assert v_w3 > v_ghz

if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--crown1", default=None)
    ap.add_argument("--crown2", default=None)
    ap.add_argument("--crown3", default=None)
    args = ap.parse_args()
    if args.crown1: verify_crown1_mp(args.crown1)
    if args.crown2: verify_crown2_mp(args.crown2)
    if args.crown3: verify_crown3_mp(args.crown3)
