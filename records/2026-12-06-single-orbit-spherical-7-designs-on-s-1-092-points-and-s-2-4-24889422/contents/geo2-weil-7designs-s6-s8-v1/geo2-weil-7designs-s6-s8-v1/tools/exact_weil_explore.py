#!/usr/bin/env python3
"""
Exact construction of the even real Weil representation rho_p: PSL_2(F_p) -> SO((p+1)/2)
for p == 1 (mod 4), plus fast numerical + exact invariant analysis on Fix(J), AntiFix(J),
and full S^{d-1} for p = 5, 13, 17, 29.
"""
import numpy as np
from scipy.optimize import minimize
from fractions import Fraction
import math

def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1

def find_primitive_root(p):
    phi = p - 1
    facs = []
    n = phi
    d = 2
    while d * d <= n:
        if n % d == 0:
            facs.append(d)
            while n % d == 0:
                n //= d
        d += 1
    if n > 1:
        facs.append(n)
    for g in range(2, p):
        if all(pow(g, phi // q, p) != 1 for q in facs):
            return g
    raise RuntimeError("No primitive root")

class RealWeilRep:
    """Real orthogonal even Weil representation of PSL_2(F_p) (p == 1 mod 4) in the J-diagonal basis.
    Basis ordering:
      0       : e_0                  (Fix(J))
      1 .. m  : (e_{u_j} + e_{v_j})/sqrt(2)  (Fix(J), dim m+1)
      m+1..2m : i(e_{u_j} - e_{v_j})/sqrt(2) (AntiFix(J), dim m)
    where m = (p-1)/4, g is primitive root mod p, iota = g^m (iota^2 == -1 mod p),
    u_j = min(g^{j-1} mod p, p - g^{j-1} mod p), v_j = min(iota*u_j mod p, p - iota*u_j mod p).
    """
    def __init__(self, p, c_w=1):
        assert p % 4 == 1
        self.p = p
        self.d = (p + 1) // 2
        self.m = (p - 1) // 4
        self.c_w = c_w
        self.gamma = legendre(c_w, p)  # Gauss sum sign (+1 for c_w=1)
        self.g_prim = find_primitive_root(p)
        self.iota = pow(self.g_prim, self.m, p)
        assert (self.iota * self.iota) % p == p - 1

        # Canonical u_j, v_j pairs ordered by powers of g_prim:
        self.pairs = []
        self.u_to_slot = {}  # maps u in 1..(p-1)/2 -> (j, sign in {+1, -1})
        for j in range(self.m):
            r = pow(self.g_prim, j, p)
            u = min(r, p - r)
            rv = (self.iota * u) % p
            v = min(rv, p - rv)
            assert u != v
            self.pairs.append((u, v))
            self.u_to_slot[u] = (j, +1)
            self.u_to_slot[v] = (j, -1)
        assert len(self.u_to_slot) == 2 * self.m

        # Precompute W matrix in float64:
        # In complex basis (e_0, e_u, e_v):
        #   W_{0,0} = gamma/sqrt(p), W_{0,u} = gamma*sqrt(2/p),
        #   W_{u,u'} = gamma*(2/sqrt(p)) * cos(4*pi*c_w*u*u'/p)
        # In real basis:
        #   f_0 = e_0
        #   f_j = (e_{u_j} + e_{v_j})/sqrt(2)
        #   h_j = i(e_{u_j} - e_{v_j})/sqrt(2)
        # Check matrix elements of real symmetric W in (f_0, f_1..f_m, h_1..h_m):
        #   <f_0, W f_0> = gamma/sqrt(p)
        #   <f_0, W f_j> = gamma * (2/sqrt(p))
        #   <f_0, W h_j> = 0  (since W_{0,u} = W_{0,v}!)
        #   <f_j, W f_k> = (1/2)*(W_{uj,uk} + W_{uj,vk} + W_{vj,uk} + W_{vj,vk})
        #                = (W_{uj,uk} + W_{uj,vk})  (since vj*vk = -uj*uk => same cos!)
        #   <h_j, W h_k> = (1/2)*(W_{uj,uk} - W_{uj,vk} - W_{vj,uk} + W_{vj,vk})
        #                = (W_{uj,uk} - W_{uj,vk})  (note <h_j, W h_k> uses conj(i)*i = +1!)
        #   <f_j, W h_k> = 0  (since W is real and J W J = W!)
        # BLOCK DIAGONAL IN Fix(J) (+) AntiFix(J)!!
        self.W = np.zeros((self.d, self.d), dtype=np.float64)
        s_p = math.sqrt(p)
        self.W[0, 0] = self.gamma / s_p
        for j in range(self.m):
            self.W[0, 1 + j] = self.W[1 + j, 0] = self.gamma * 2.0 / s_p
        for j in range(self.m):
            uj, vj = self.pairs[j]
            for k in range(self.m):
                uk, vk = self.pairs[k]
                w_uu = self.gamma * (2.0 / s_p) * math.cos(2.0 * math.pi * ((2 * c_w * uj * uk) % p) / p)
                w_uv = self.gamma * (2.0 / s_p) * math.cos(2.0 * math.pi * ((2 * c_w * uj * vk) % p) / p)
                self.W[1 + j, 1 + k] = w_uu + w_uv
                self.W[1 + self.m + j, 1 + self.m + k] = w_uu - w_uv

    def mat_n(self, b):
        """Matrix for n(b) = [[1, b], [0, 1]] in real basis (f_0, f_1..f_m, h_1..h_m)."""
        b %= self.p
        M = np.zeros((self.d, self.d), dtype=np.float64)
        M[0, 0] = 1.0
        for j, (u, v) in enumerate(self.pairs):
            # n(b) e_u = e^{i theta} e_u, n(b) e_v = e^{-i theta} e_v  where theta = 2*pi*c_w*b*u^2 / p
            # n(b) f_j = (e^{i th} e_u + e^{-i th} e_v)/sqrt(2) = cos(th) f_j + sin(th) h_j
            # n(b) h_j = i(e^{i th} e_u - e^{-i th} e_v)/sqrt(2) = -sin(th) f_j + cos(th) h_j
            ang = 2.0 * math.pi * ((self.c_w * b * u * u) % self.p) / self.p
            cs = math.cos(ang)
            sn = math.sin(ang)
            M[1 + j, 1 + j] = cs
            M[1 + self.m + j, 1 + j] = sn
            M[1 + j, 1 + self.m + j] = -sn
            M[1 + self.m + j, 1 + self.m + j] = cs
        return M

    def mat_d(self, a):
        """Matrix for d(a) = [[a, 0], [0, a^{-1}]] in real basis."""
        a %= self.p
        ai = pow(a, self.p - 2, self.p)
        lg = float(legendre(a, self.p))
        M = np.zeros((self.d, self.d), dtype=np.float64)
        M[0, 0] = lg
        for j, (u, _v) in enumerate(self.pairs):
            y = (ai * u) % self.p
            if y > (self.p - 1) // 2:
                y = self.p - y
            k, sgn = self.u_to_slot[y]
            # d(a) e_{u_j} = lg * e_{y}; if sgn=+1, y=u_k and ai*v_j=v_k => f_j -> lg*f_k, h_j -> lg*h_k
            # if sgn=-1, y=v_k and ai*v_j=u_k => f_j -> lg*f_k, h_j -> -lg*h_k
            M[1 + k, 1 + j] = lg
            M[1 + self.m + k, 1 + self.m + j] = lg * sgn
        return M

    def all_group_matrices(self):
        """Generate all |PSL_2(F_p)| = p(p^2-1)/2 matrices via Bruhat decomposition B U N w B."""
        p = self.p
        # Representatives of F_p^* / {+-1}: 1 .. (p-1)/2
        A_mats = [self.mat_d(a) for a in range(1, (p + 1) // 2)]
        N_mats = [self.mat_n(b) for b in range(p)]
        B_mats = [N_mats[b] @ A_mat for b in range(p) for A_mat in A_mats]
        mats = list(B_mats)
        for b in range(p):
            NW = N_mats[b] @ self.W
            for B in B_mats:
                mats.append(NW @ B)
        return np.array(mats)

    def verify_group(self):
        """Verify orthogonality, det=+1, and Weil presentation relations."""
        p = self.p
        N1 = self.mat_n(1)
        W = self.W
        Dg = self.mat_d(self.g_prim)
        Di = self.mat_d(self.iota)
        I = np.eye(self.d)
        assert np.max(np.abs(W @ W.T - I)) < 1e-13
        assert np.max(np.abs(W @ W - I)) < 1e-13
        assert np.max(np.abs(np.linalg.matrix_power(N1, p) - I)) < 1e-13
        assert np.max(np.abs(np.linalg.matrix_power(W @ N1, 3) - I)) < 1e-13
        # Check d(iota) == eps_p * J
        eps_p = legendre(self.iota, p)
        J = np.diag([1.0] * (self.m + 1) + [-1.0] * self.m)
        assert np.max(np.abs(Di - eps_p * J)) < 1e-13
        # Check W commutes with d(iota)
        assert np.max(np.abs(W @ Di - Di @ W)) < 1e-13
        # Check d(g) n(1) d(g)^{-1} == n(g^2)
        Ng2 = self.mat_n((self.g_prim * self.g_prim) % p)
        assert np.max(np.abs(Dg @ N1 @ Dg.T - Ng2)) < 1e-13
        # Check det == +1 for generators
        assert abs(np.linalg.det(W) - 1.0) < 1e-12
        assert abs(np.linalg.det(N1) - 1.0) < 1e-12
        assert abs(np.linalg.det(Dg) - 1.0) < 1e-12
        return True

def mu_2k(d, k):
    """Exact spherical integral int_{S^{d-1}} x_1^{2k} d sigma = (2k-1)!! / prod_{j=0}^{k-1} (d+2j)."""
    num = 1
    den = 1
    for j in range(k):
        num *= (2 * j + 1)
        den *= (d + 2 * j)
    return Fraction(num, den)

def test_designs_for_prime(p, test_9=False):
    rep = RealWeilRep(p)
    rep.verify_group()
    mats = rep.all_group_matrices()
    d = rep.d
    m = rep.m
    G_ord = len(mats)
    print(f"\n=== p = {p}, d = {d} (S^{d-1}), |G| = {G_ord}, dim Fix(J) = {m+1}, dim AntiFix(J) = {m} ===")

    # Check eigenvalues of W on Fix(J) and AntiFix(J)
    W_fix = rep.W[:m+1, :m+1]
    W_anti = rep.W[m+1:, m+1:]
    ev_fix = np.round(np.linalg.eigvalsh(W_fix)).astype(int)
    ev_anti = np.round(np.linalg.eigvalsh(W_anti)).astype(int)
    print(f"  W eigenvalues on Fix(J):     {sorted(ev_fix)}  (+1: {np.sum(ev_fix==1)}, -1: {np.sum(ev_fix==-1)})")
    print(f"  W eigenvalues on AntiFix(J): {sorted(ev_anti)}  (+1: {np.sum(ev_anti==1)}, -1: {np.sum(ev_anti==-1)})")

    # Note: W is a symmetry of Fix(J) and AntiFix(J)!
    # Check 6th moment target mu_6(d) and 8th moment target mu_8(d):
    m4_tgt = float(mu_2k(d, 2))
    m6_tgt = float(mu_2k(d, 3))
    m8_tgt = float(mu_2k(d, 4))
    print(f"  Targets: mu_4 = {mu_2k(d,2)}, mu_6 = {mu_2k(d,3)}, mu_8 = {mu_2k(d,4)}")

    # Precompute compressed group evaluation on Fix(J):
    # Wait: for v in Fix(J), <v, g v> depends ONLY on the top-left (m+1)x(m+1) block of g!
    # Even better, by symmetry under C_G(d(iota)), we can evaluate directly using mats[:, :m+1, :m+1]!
    M_fix = mats[:, :m+1, :m+1]
    M_anti = mats[:, m+1:, m+1:]

    def obj_6_sub(u, M_sub):
        v = u / np.linalg.norm(u)
        # dots[g] = v^T M_sub[g] v
        Mv = np.einsum('gij,j->gi', M_sub, v)
        dots = Mv @ v
        val = np.mean(dots ** 6) - m6_tgt
        # Exact gradient wrt v (projected):
        # d/dv (v^T M v)^6 = 6 (v^T M v)^5 (M + M^T) v
        # Since G is a group, sum_g (v^T g v)^5 g v = sum_g (v^T g^{-1} v)^5 g^{-1} v = sum_g (v^T g v)^5 g^T v!
        w = (dots ** 5)
        grad_v = (12.0 / G_ord) * (w @ Mv)
        # Chain rule for u -> v = u/||u||:
        nrm = np.linalg.norm(u)
        grad_u = (grad_v - np.dot(grad_v, v) * v) / nrm
        return val, grad_u

    rng = np.random.default_rng(42)

    # 1. Test Fix(J) for 7-design:
    best_val = 1e9
    best_v = None
    n_trials = 25 if p <= 17 else 15
    for t in range(n_trials):
        u0 = rng.normal(size=m + 1)
        res = minimize(obj_6_sub, u0, args=(M_fix,), jac=True, method='BFGS', options={'gtol': 1e-14, 'maxiter': 500})
        if res.fun < best_val:
            best_val = res.fun
            best_v = res.x / np.linalg.norm(res.x)
    # Check m4, m6, m8 and orbit size of best_v:
    v_full = np.zeros(d)
    v_full[:m+1] = best_v
    orb = mats @ v_full
    dots = orb @ v_full
    # Count distinct points in +-orb:
    # Check stabilizer size (number of g with g v == +- v):
    stab = np.sum(np.abs(np.abs(dots) - 1.0) < 1e-8)
    print(f"  [Fix(J) 7-design]     min(m6 - mu6) = {best_val:.3e}, m4-mu4 = {np.mean(dots**4)-m4_tgt:.3e}, m8-mu8 = {np.mean(dots**8)-m8_tgt:.3e}, |Stab(+-v)| = {stab}, orbit = {2*G_ord//stab}")
    print(f"    best v in Fix(J) = {np.round(best_v, 8)}")
    print(f"    W @ best_v       = {np.round(W_fix @ best_v, 8)} (dot={np.dot(best_v, W_fix @ best_v):.8f})")

    # 2. Test AntiFix(J) for 7-design:
    best_anti_val = 1e9
    best_anti_v = None
    for t in range(15):
        u0 = rng.normal(size=m)
        res = minimize(obj_6_sub, u0, args=(M_anti,), jac=True, method='BFGS', options={'gtol': 1e-14, 'maxiter': 500})
        if res.fun < best_anti_val:
            best_anti_val = res.fun
            best_anti_v = res.x / np.linalg.norm(res.x)
    v_af = np.zeros(d)
    v_af[m+1:] = best_anti_v
    dots_af = (mats @ v_af) @ v_af
    stab_af = np.sum(np.abs(np.abs(dots_af) - 1.0) < 1e-8)
    print(f"  [AntiFix(J) 7-design] min(m6 - mu6) = {best_anti_val:.3e}, |Stab(+-v)| = {stab_af}, orbit = {2*G_ord//stab_af}")

    # 3. Test V_4 eigenspaces (E_+(W) and E_-(W) inside Fix(J)) for smaller orbit |G|/2!
    evals, evecs = np.linalg.eigh(W_fix)
    for sgn_label, sgn_val in [("+1", 1), ("-1", -1)]:
        idx = np.where(np.round(evals) == sgn_val)[0]
        if len(idx) >= 2:
            B_sub = evecs[:, idx]  # shape (m+1, k)
            M_v4 = np.einsum('ai,gab,bj->gij', B_sub, M_fix, B_sub)
            bv = 1e9
            for t in range(15):
                u0 = rng.normal(size=len(idx))
                res = minimize(obj_6_sub, u0, args=(M_v4,), jac=True, method='BFGS', options={'gtol': 1e-14, 'maxiter': 500})
                if res.fun < bv:
                    bv = res.fun
            print(f"  [V4 Fix(J) cap E_{sgn_label}(W), dim={len(idx)}] min(m6 - mu6) = {bv:.3e}")

    # 4. Test 9-design on full S^{d-1} (single orbit) and 2-orbit Fix(J) x Fix(J) if requested:
    if test_9:
        def obj_8_single(u):
            v = u / np.linalg.norm(u)
            Mv = np.einsum('gij,j->gi', mats, v)
            dots = Mv @ v
            val = np.mean(dots ** 8) - m8_tgt
            w = (dots ** 7)
            grad_v = (16.0 / G_ord) * (w @ Mv)
            nrm = np.linalg.norm(u)
            grad_u = (grad_v - np.dot(grad_v, v) * v) / nrm
            return val, grad_u

        bv8 = 1e9
        bv8_v = None
        for t in range(30):
            u0 = rng.normal(size=d)
            res = minimize(obj_8_single, u0, jac=True, method='BFGS', options={'gtol': 1e-14, 'maxiter': 800})
            if res.fun < bv8:
                bv8 = res.fun
                bv8_v = res.x / np.linalg.norm(res.x)
        dots8 = (mats @ bv8_v) @ bv8_v
        stab8 = np.sum(np.abs(np.abs(dots8) - 1.0) < 1e-8)
        print(f"  [Full S^{d-1} 1-orbit 9-design] min(m8 - mu8) = {bv8:.3e}, m6-mu6 = {np.mean(dots8**6)-m6_tgt:.3e}, |Stab(+-v)| = {stab8}, orbit = {2*G_ord//stab8}")

        # 2-orbit equal-weight in Fix(J) x Fix(J):
        # For two orbits X = +-G v1 U +-G v2 (equal weight 1/2 each):
        # 8th moment of X is (1/4) [ E_g <v1, g v1>^8 + 2 E_g <v1, g v2>^8 + E_g <v2, g v2>^8 ]!
        def obj_8_two_fix(params, free_weight=False):
            u1 = params[:m+1]
            u2 = params[m+1:2*(m+1)]
            n1 = np.linalg.norm(u1)
            n2 = np.linalg.norm(u2)
            v1 = u1 / n1
            v2 = u2 / n2
            if free_weight:
                s = params[-1]
                w1 = 1.0 / (1.0 + math.exp(-s))
                w2 = 1.0 - w1
            else:
                w1 = w2 = 0.5
            M1 = np.einsum('gij,j->gi', M_fix, v1)
            M2 = np.einsum('gij,j->gi', M_fix, v2)
            d11 = M1 @ v1
            d22 = M2 @ v2
            d12 = M2 @ v1  # <v1, g v2>
            e11 = np.mean(d11 ** 8)
            e22 = np.mean(d22 ** 8)
            e12 = np.mean(d12 ** 8)
            val = (w1 * w1 * e11 + 2.0 * w1 * w2 * e12 + w2 * w2 * e22) - m8_tgt

            # Gradients wrt v1, v2:
            # d/dv1 e11 = (16/G) (d11^7 @ M1)
            # d/dv1 e12 = (8/G) (d12^7 @ M2)
            # d/dv2 e12 = (8/G) (d12^7 @ M1^T) -- wait: <v1, g v2> = <g^T v1, v2> = <g^{-1} v1, v2>
            # Let's compute M1_T = g^T v1 = einsum('gji,j->gi', M_fix, v1)
            M1T = np.einsum('gji,j->gi', M_fix, v1)
            g_v1 = w1 * w1 * (16.0 / G_ord) * ((d11 ** 7) @ M1) + 2.0 * w1 * w2 * (8.0 / G_ord) * ((d12 ** 7) @ M2)
            g_v2 = w2 * w2 * (16.0 / G_ord) * ((d22 ** 7) @ M2) + 2.0 * w1 * w2 * (8.0 / G_ord) * ((d12 ** 7) @ M1T)
            g_u1 = (g_v1 - np.dot(g_v1, v1) * v1) / n1
            g_u2 = (g_v2 - np.dot(g_v2, v2) * v2) / n2
            if free_weight:
                dw1_ds = w1 * w2
                g_s = (2.0 * w1 * e11 + 2.0 * (w2 - w1) * e12 - 2.0 * w2 * e22) * dw1_ds
                return val, np.concatenate([g_u1, g_u2, [g_s]])
            return val, np.concatenate([g_u1, g_u2])

        for fw in (False, True):
            bv2 = 1e9
            bp2 = None
            for t in range(40):
                p0 = rng.normal(size=2*(m+1) + (1 if fw else 0))
                res = minimize(obj_8_two_fix, p0, args=(fw,), jac=True, method='BFGS', options={'gtol': 1e-14, 'maxiter': 1000})
                if res.fun < bv2:
                    bv2 = res.fun
                    bp2 = res.x
            lbl = "weighted" if fw else "equal-wt"
            extra = ""
            if fw:
                w1 = 1.0 / (1.0 + math.exp(-bp2[-1]))
                extra = f", w1={w1:.8f}"
            print(f"  [2-orbit Fix(J)^2 {lbl} 9-design] min(m8 - mu8) = {bv2:.3e}{extra}")

if __name__ == "__main__":
    test_designs_for_prime(5, test_9=False)
    test_designs_for_prime(13, test_9=True)
    test_designs_for_prime(17, test_9=True)
    test_designs_for_prime(29, test_9=False)
