import os, json, time, math
from fractions import Fraction
from concurrent.futures import ProcessPoolExecutor
import numpy as np
from scipy.optimize import linprog

# ==============================================================================
# EXACT RATIONAL ARITHMETIC (100% ZERO-FLOAT VERIFICATION)
# ==============================================================================
def atan_inv_bounds(m, terms=12):
    s = Fraction(0); m_pow = Fraction(m); m2 = m * m
    for k in range(2 * terms):
        s += Fraction(1 if k % 2 == 0 else -1, (2 * k + 1) * m_pow)
        m_pow *= m2
    return s, s + Fraction(1, (4 * terms + 1) * m_pow)

def proved_pi_bounds():
    a5_lo, a5_hi = atan_inv_bounds(5, terms=12)
    a239_lo, a239_hi = atan_inv_bounds(239, terms=6)
    pi_lo = 4 * (4 * a5_lo - a239_hi); pi_hi = 4 * (4 * a5_hi - a239_lo)
    D = 10**10
    p_lo = Fraction(int(pi_lo * D), D); p_hi = Fraction(int(pi_hi * D) + 1, D)
    assert p_lo <= pi_lo < pi_hi <= p_hi
    return p_lo, p_hi

PI_LO, PI_HI = proved_pi_bounds()

def fstr(q: Fraction) -> str:
    return f"{q.numerator}" if q.denominator == 1 else f"{q.numerator}/{q.denominator}"

def exp_neg_bounds(x: Fraction):
    assert x >= 0
    if x == 0: return Fraction(1), Fraction(1)
    k = 0; r = x
    while r > Fraction(1, 2): r /= 2; k += 1
    s = Fraction(0); num = Fraction(1); den = 1
    for j in range(16):
        if j > 0: num *= r; den *= j
        s += (num / den) if (j % 2 == 0) else -(num / den)
    lo = s; hi = s + (num * r) / (den * 16)
    for _ in range(k):
        lo = lo * lo; hi = hi * hi
        if lo.denominator > 10**18:
            shift = max(14, int(-math.floor(math.log10(float(lo)))) + 12) if lo > 0 else 14
            D = 10**shift
            lo = Fraction(int(lo * D), D); hi = Fraction(int(hi * D) + 1, D)
    assert Fraction(0) < lo < hi
    return lo, hi

def sqrt_bounds(x: Fraction):
    assert x > 0
    f = float(x) ** 0.5; D = 10**10
    lo = Fraction(int(f * D) - 1, D); hi = Fraction(int(f * D) + 2, D)
    while lo * lo > x: lo -= Fraction(1, D)
    while hi * hi < x: hi += Fraction(1, D)
    assert lo > 0 and lo * lo <= x <= hi * hi
    return lo, hi

def rpow_neg_half_bounds(t: Fraction, n: int):
    if n % 2 == 0:
        v = (Fraction(1) / t) ** (n // 2)
        return v, v
    sl, sh = sqrt_bounds(t)
    return (Fraction(1) / sh) ** n, (Fraction(1) / sl) ** n

def theta_Z_bounds(t: Fraction):
    if t >= 1:
        e1_lo = exp_neg_bounds(PI_HI * t)[0]; e1_hi = exp_neg_bounds(PI_LO * t)[1]
        e4_lo = exp_neg_bounds(4 * PI_HI * t)[0]; e4_hi = exp_neg_bounds(4 * PI_LO * t)[1]
        e5_hi = exp_neg_bounds(5 * PI_LO * t)[1]
        assert e5_hi < 1
        return 1 + 2 * e1_lo + 2 * e4_lo, 1 + 2 * e1_hi + (2 * e4_hi) / (1 - e5_hi)
    else:
        inv_lo, inv_hi = theta_Z_bounds(Fraction(1) / t)
        sl, sh = sqrt_bounds(t)
        return inv_lo / sh, inv_hi / sl

def proved_blichfeldt_bound(n: int) -> Fraction:
    if n % 2 == 0:
        m = n // 2; rhs = 1
        for k in range(2, m + 2): rhs *= k
        g_est = int(((2.0 / math.pi) * (float(rhs) ** (1.0 / m))) * 100) + 1
        G = Fraction(g_est, 100)
        while (PI_LO * G / 2) ** m <= rhs: G += Fraction(1, 100)
        assert (PI_LO * G / 2) ** m > rhs
        return G
    else:
        m = (n - 1) // 2; odd_fac = 1
        for k in range(1, 2 * m + 4, 2): odd_fac *= k
        rhs_sq = PI_HI * Fraction(odd_fac, 2 ** (m + 2)) ** 2
        g_est = int(((2.0 / math.pi) * (float(rhs_sq) ** (1.0 / n))) * 100) + 1
        G = Fraction(g_est, 100)
        while (PI_LO * G / 2) ** n <= rhs_sq: G += Fraction(1, 100)
        assert (PI_LO * G / 2) ** n > rhs_sq
        return G

# ==============================================================================
# VECTORIZED POLYNOMIAL + EXACT RATIONAL SOS ENGINE (deg = 3, 5)
# ==============================================================================
class PolyEngine:
    def __init__(self, deg: int):
        self.deg = deg
        self.monos = [(j, k) for d in range(deg + 1) for j in range(d, -1, -1) for k in [d - j]]
        self.midx = {m: i for i, m in enumerate(self.monos)}
        self.M = len(self.monos)
        self.pairs = [(j, k) for j in range(deg + 1) for k in range(deg + 1 - j)]
        self.idx_u1 = [self.midx[(k, 0)] for k in range(deg + 1)]
        self.idx_v2 = [self.midx[(0, k)] for k in range(deg + 1)]
        self.mul_triples = []
        for i, (j1, k1) in enumerate(self.monos):
            for l, (j2, k2) in enumerate(self.monos):
                if j1 + j2 + k1 + k2 <= deg:
                    self.mul_triples.append((i, l, self.midx[(j1 + j2, k1 + k2)]))
        self.mi = np.array([t[0] for t in self.mul_triples])
        self.ml = np.array([t[1] for t in self.mul_triples])
        self.mo = np.array([t[2] for t in self.mul_triples])
        self.mul1_triples = [(i, j, i+j) for i in range(deg+1) for j in range(deg+1-i)]
        self.comb = [[0]*(deg+1) for _ in range(deg+1)]
        for i in range(deg+1):
            self.comb[i][0] = 1
            for j in range(1, i+1):
                self.comb[i][j] = self.comb[i-1][j-1] + self.comb[i-1][j]

    def batch_mul_f(self, P, Q):
        out = np.zeros_like(P)
        prod = P[:, self.mi] * Q[:, self.ml]
        np.add.at(out, (slice(None), self.mo), prod)
        return out

    def mul_Q(self, p, q):
        out = [Fraction(0)] * self.M
        for i, l, o in self.mul_triples:
            if p[i] != 0 and q[l] != 0: out[o] += p[i] * q[l]
        return out

    def mul1_f(self, p, q):
        out = np.zeros(self.deg + 1)
        for i, j, o in self.mul1_triples: out[o] += p[i] * q[j]
        return out

    def mul1_Q(self, p, q):
        out = [Fraction(0)] * (self.deg + 1)
        for i, j, o in self.mul1_triples:
            if p[i] != 0 and q[j] != 0: out[o] += p[i] * q[j]
        return out

    def make_Q(self, d):
        p = [Fraction(0)] * self.M
        for k, v in d.items(): p[self.midx[k]] = Fraction(v)
        return p

    def lag_mono_Q(self, k, alpha_Q):
        c = [Fraction(0)] * (k + 1); val = Fraction(1); c[0] = val
        for m in range(1, k + 1):
            val = val * Fraction(-2 * (k - (m - 1)), m) / (alpha_Q + m)
            c[m] = val
        return c

    def make_dim_ctx(self, n):
        L1_Q = [self.lag_mono_Q(j, Fraction(-1, 2)) for j in range(self.deg + 1)]
        L2_Q = [self.lag_mono_Q(k, Fraction(n - 3, 2)) for k in range(self.deg + 1)]
        MP_Q = [[Fraction(0)]*self.M for _ in range(self.M)]
        MQ_Q = [[Fraction(0)]*self.M for _ in range(self.M)]
        for idx, (j, k) in enumerate(self.pairs):
            sgn = Fraction(1 if (j+k)%2 == 0 else -1)
            for a in range(j + 1):
                for b in range(k + 1):
                    MP_Q[self.midx[(a, b)]][idx] += L1_Q[j][a] * L2_Q[k][b]
                    MQ_Q[self.midx[(a, b)]][idx] += sgn * L1_Q[j][a] * L2_Q[k][b]
        u_cut_Q = Fraction(n + 2, 2)
        tH_Q = self.make_Q({(2,0): Fraction((n-1)**2, n*n), (1,1): Fraction(-2*(n-1), n*n), (0,2): Fraction(1, n*n),
                            (1,0): Fraction(-((n-1)**2), n*n), (0,1): Fraction(-1, n*n)})
        tI_Q = self.make_Q({(1,0): Fraction(n-1, n), (0,1): Fraction(-1, n)})
        tD_Q = self.make_Q({(2,0): Fraction(1, n*n), (1,1): Fraction(2, n*n), (0,2): Fraction(1, n*n),
                            (1,0): -u_cut_Q/(n*n), (0,1): -u_cut_Q/(n*n)})
        one_Q = self.make_Q({(0,0): 1})
        return {
            "MP_Q": MP_Q, "MQ_Q": MQ_Q, "tH_Q": tH_Q, "tI_Q": tI_Q, "tD_Q": tD_Q, "one_Q": one_Q,
            "MP_f": np.array([[float(x) for x in r] for r in MP_Q]),
            "MQ_f": np.array([[float(x) for x in r] for r in MQ_Q]),
            "tH_f": np.array([float(x) for x in tH_Q]),
            "tI_f": np.array([float(x) for x in tI_Q]),
            "tD_f": np.array([float(x) for x in tD_Q]),
            "one_f": np.array([float(x) for x in one_Q]),
            "Q0_f": np.array([(-1.0)**(j+k) for (j,k) in self.pairs]),
        }

    def shift_2d_to_g1g2_Q(self, poly_Q, x0_Q, y0_Q):
        px = [self.make_Q({(0,0): 1}), self.make_Q({(0,0): x0_Q, (1,0): 1})]
        py = [self.make_Q({(0,0): 1}), self.make_Q({(0,0): y0_Q, (0,1): 1})]
        for _ in range(2, self.deg + 1):
            px.append(self.mul_Q(px[-1], px[1]))
            py.append(self.mul_Q(py[-1], py[1]))
        out = [Fraction(0)] * self.M
        for idx, (j, k) in enumerate(self.monos):
            c = poly_Q[idx]
            if c == 0: continue
            term = self.mul_Q(px[j], py[k])
            for m in range(self.M): out[m] += c * term[m]
        return out

    def shift_1d_to_s_Q(self, poly_Q, x0_Q):
        d = self.deg
        out = [Fraction(0)] * (d + 1)
        for m in range(d + 1):
            cm = poly_Q[m]
            if cm == 0: continue
            xp = Fraction(1)
            for r in range(m, -1, -1):
                out[r] += cm * self.comb[m][r] * xp
                xp *= x0_Q
        return out

    def exact_bernstein_min_Q(self, poly_1d_Q, lo_Q, hi_Q):
        d = self.deg; span = hi_Q - lo_Q
        sh = self.shift_1d_to_s_Q(poly_1d_Q, lo_Q)
        a = [sh[k] * (span ** k) for k in range(d + 1)]
        return min(sum(Fraction(self.comb[j][k], self.comb[d][k]) * a[k] for k in range(j + 1)) for j in range(d + 1))

    def build_bernstein_1d_f(self, lo_f, hi_f):
        d = self.deg; span = hi_f - lo_f
        B = np.zeros((d + 1, d + 1))
        if span < 1e-12: B[0, 0] = 1.0; return B
        pl = np.zeros(d + 1); pl[0] = -lo_f / span; pl[1] = 1.0 / span
        ph = np.zeros(d + 1); ph[0] = hi_f / span;  ph[1] = -1.0 / span
        for k in range(d + 1):
            p = np.zeros(d + 1); p[0] = 1.0
            for _ in range(k): p = self.mul1_f(p, pl)
            for _ in range(d - k): p = self.mul1_f(p, ph)
            B[:, k] = p
        return B

    def make_specs_2d(self, sx_Q, sy_Q):
        specs = [("M", (j, k, 0)) for (j, k) in self.monos]
        for e1 in range(self.deg + 1):
            for e2 in range(self.deg + 1 - e1):
                for e3 in range(1, self.deg + 1 - e1 - e2):
                    specs.append(("M", (e1, e2, e3)))
        if self.deg == 3:
            ratios = [Fraction(-4), Fraction(-2), Fraction(-1), Fraction(-1,2), Fraction(-1,4),
                      Fraction(1,4), Fraction(1,2), Fraction(1), Fraction(2), Fraction(4)]
            L_list = []
            for b in ratios:
                L_list.append((Fraction(1), b/sx_Q, Fraction(0), Fraction(0)))
                L_list.append((Fraction(1), Fraction(0), b/sy_Q, Fraction(0)))
                L_list.append((Fraction(1), Fraction(0), Fraction(0), b/(sx_Q+sy_Q)))
                L_list.append((Fraction(0), Fraction(1)/sx_Q, b/sy_Q, Fraction(0)))
            for a in [Fraction(-2), Fraction(-1), Fraction(-1,2), Fraction(1,2), Fraction(1), Fraction(2)]:
                for b in [Fraction(-2), Fraction(-1), Fraction(-1,2), Fraction(1,2), Fraction(1), Fraction(2)]:
                    L_list.append((Fraction(1), a/sx_Q, b/sy_Q, Fraction(0)))
            for lc in L_list:
                for mult in [(0,0,0), (1,0,0), (0,1,0), (0,0,1)]:
                    specs.append(("SL", mult, lc))
        else:
            # Lean, high-power deg=5 atom dictionary (~500 atoms -> 3x faster!)
            ratios = [Fraction(-2), Fraction(-1), Fraction(-1,2), Fraction(-1,4), Fraction(1,2), Fraction(1), Fraction(2)]
            L_list = []
            for b in ratios:
                L_list.append((Fraction(1), b/sx_Q, Fraction(0), Fraction(0)))
                L_list.append((Fraction(1), Fraction(0), b/sy_Q, Fraction(0)))
                L_list.append((Fraction(1), Fraction(0), Fraction(0), b/(sx_Q+sy_Q)))
                L_list.append((Fraction(0), Fraction(1)/sx_Q, b/sy_Q, Fraction(0)))
            for a in [Fraction(-1), Fraction(-1,2), Fraction(1,2), Fraction(1)]:
                for b in [Fraction(-1), Fraction(-1,2), Fraction(1,2), Fraction(1)]:
                    L_list.append((Fraction(1), a/sx_Q, b/sy_Q, Fraction(0)))
            mults_keep = [(0,0,0), (1,0,0), (0,1,0), (0,0,1), (2,0,0), (0,2,0), (0,0,2), (1,1,0), (3,0,0), (0,3,0)]
            for lc in L_list:
                for m in mults_keep:
                    specs.append(("SL", m, lc))
            Q_list = []
            for r1 in [Fraction(-2), Fraction(-1), Fraction(-1,2), Fraction(-1,4)]:
                for r2 in [Fraction(-2), Fraction(-1), Fraction(-1,2), Fraction(-1,4)]:
                    if r1 <= r2:
                        Q_list.append((Fraction(1), (r1+r2)/sx_Q, Fraction(0), (r1*r2)/(sx_Q*sx_Q), Fraction(0), Fraction(0)))
                        Q_list.append((Fraction(1), Fraction(0), (r1+r2)/sy_Q, Fraction(0), Fraction(0), (r1*r2)/(sy_Q*sy_Q)))
                        Q_list.append((Fraction(1), r1/sx_Q, r2/sy_Q, Fraction(0), (r1*r2)/(sx_Q*sy_Q), Fraction(0)))
            for a in [Fraction(-1), Fraction(0), Fraction(1)]:
                for b in [Fraction(-1), Fraction(0), Fraction(1)]:
                    for c in [Fraction(-1), Fraction(1,2)]:
                        Q_list.append((Fraction(1), a/sx_Q, b/sy_Q, c/(sx_Q*sx_Q), Fraction(0), c/(sy_Q*sy_Q)))
            for qc in Q_list:
                for m in [(0,0,0), (1,0,0), (0,1,0), (0,0,1)]:
                    specs.append(("SQ", m, qc))
        return specs

    def make_specs_1d(self, sc_Q):
        specs = [("M", e) for e in range(self.deg + 1)]
        ratios = [Fraction(-4), Fraction(-2), Fraction(-1), Fraction(-1,2), Fraction(-1,4),
                  Fraction(1,4), Fraction(1,2), Fraction(1), Fraction(2), Fraction(4)]
        for r in ratios:
            for e in range(self.deg - 1):
                specs.append(("SL", e, (Fraction(1), r / sc_Q)))
        if self.deg == 5:
            q_r = [Fraction(-4), Fraction(-2), Fraction(-1), Fraction(-1,2), Fraction(-1,4), Fraction(1,2), Fraction(1)]
            for i, r1 in enumerate(q_r):
                for r2 in q_r[i:]:
                    specs.append(("SQ", 0, (Fraction(1), (r1+r2)/sc_Q, (r1*r2)/(sc_Q*sc_Q))))
                    specs.append(("SQ", 1, (Fraction(1), (r1+r2)/sc_Q, (r1*r2)/(sc_Q*sc_Q))))
        return specs

    def eval_specs_2d_batch_f(self, specs, g1, g2, g3):
        M = self.M; K = len(specs)
        one = np.zeros(M); one[0] = 1.0
        g1p = [one]; g2p = [one]; g3p = [one]
        for _ in range(self.deg):
            g1p.append(self.batch_mul_f(g1p[-1][None,:], g1[None,:])[0])
            g2p.append(self.batch_mul_f(g2p[-1][None,:], g2[None,:])[0])
            g3p.append(self.batch_mul_f(g3p[-1][None,:], g3[None,:])[0])
        mp = {}
        for a in range(self.deg + 1):
            for b in range(self.deg + 1 - a):
                ab = self.batch_mul_f(g1p[a][None,:], g2p[b][None,:])[0]
                for c in range(self.deg + 1 - a - b):
                    mp[(a, b, c)] = self.batch_mul_f(ab[None,:], g3p[c][None,:])[0]
        out = np.zeros((K, M))
        sl_idx, sl_mult, sl_L = [], [], []
        sq_idx, sq_mult, sq_Q = [], [], []
        for idx, sp in enumerate(specs):
            if sp[0] == "M": out[idx] = mp[sp[1]]
            elif sp[0] == "SL":
                sl_idx.append(idx); sl_mult.append(mp[sp[1]])
                a0, a1, a2, a3 = sp[2]
                sl_L.append(float(a0)*one + float(a1)*g1 + float(a2)*g2 + float(a3)*g3)
            else:
                sq_idx.append(idx); sq_mult.append(mp[sp[1]])
                a0, a1, a2, a11, a12, a22 = sp[2]
                sq_Q.append(float(a0)*one + float(a1)*g1 + float(a2)*g2 + float(a11)*mp[(2,0,0)] + float(a12)*mp[(1,1,0)] + float(a22)*mp[(0,2,0)])
        if sl_idx:
            L_arr = np.array(sl_L); M_arr = np.array(sl_mult)
            out[sl_idx] = self.batch_mul_f(M_arr, self.batch_mul_f(L_arr, L_arr))
        if sq_idx:
            Q_arr = np.array(sq_Q); M_arr = np.array(sq_mult)
            out[sq_idx] = self.batch_mul_f(M_arr, self.batch_mul_f(Q_arr, Q_arr))
        return out.T

    def eval_spec_2d_Q(self, sp, gs_Q):
        one = self.make_Q({(0,0): 1})
        def mul_pow(e):
            p = one
            for gi, cnt in enumerate(e):
                for _ in range(cnt): p = self.mul_Q(p, gs_Q[gi])
            return p
        if sp[0] == "M": return mul_pow(sp[1])
        elif sp[0] == "SL":
            a0, a1, a2, a3 = sp[2]
            L = [a0*one[i] + a1*gs_Q[0][i] + a2*gs_Q[1][i] + a3*gs_Q[2][i] for i in range(self.M)]
            return self.mul_Q(mul_pow(sp[1]), self.mul_Q(L, L))
        else:
            a0, a1, a2, a11, a12, a22 = sp[2]
            g11 = self.mul_Q(gs_Q[0], gs_Q[0]); g12 = self.mul_Q(gs_Q[0], gs_Q[1]); g22 = self.mul_Q(gs_Q[1], gs_Q[1])
            Q = [a0*one[i] + a1*gs_Q[0][i] + a2*gs_Q[1][i] + a11*g11[i] + a12*g12[i] + a22*g22[i] for i in range(self.M)]
            return self.mul_Q(mul_pow(sp[1]), self.mul_Q(Q, Q))

    def eval_specs_1d_f(self, specs, x0_f):
        d = self.deg; one = np.zeros(d + 1); one[0] = 1.0
        s = np.zeros(d + 1); s[0] = -x0_f; s[1] = 1.0
        spow = [one]
        for _ in range(d): spow.append(self.mul1_f(spow[-1], s))
        cols = []
        for sp in specs:
            if sp[0] == "M": cols.append(spow[sp[1]])
            elif sp[0] == "SL":
                a0, a1 = sp[2]; L = float(a0)*one + float(a1)*s
                cols.append(self.mul1_f(spow[sp[1]], self.mul1_f(L, L)))
            else:
                a0, a1, a2 = sp[2]; Q = float(a0)*one + float(a1)*s + float(a2)*spow[2]
                cols.append(self.mul1_f(spow[sp[1]], self.mul1_f(Q, Q)))
        return np.column_stack(cols)

    def eval_spec_1d_Q(self, sp, x0_Q):
        d = self.deg
        one = [Fraction(1)] + [Fraction(0)]*d
        s = [-x0_Q, Fraction(1)] + [Fraction(0)]*(d - 1)
        spow = [one]
        for _ in range(d): spow.append(self.mul1_Q(spow[-1], s))
        if sp[0] == "M": return spow[sp[1]]
        elif sp[0] == "SL":
            a0, a1 = sp[2]; L = [a0*one[i] + a1*s[i] for i in range(d + 1)]
            return self.mul1_Q(spow[sp[1]], self.mul1_Q(L, L))
        else:
            a0, a1, a2 = sp[2]; Q = [a0*one[i] + a1*s[i] + a2*spow[2][i] for i in range(d + 1)]
            return self.mul1_Q(spow[sp[1]], self.mul1_Q(Q, Q))

def serialize_spec_2d(sp):
    if sp[0] == "M": return ["M", list(sp[1])]
    return [sp[0], list(sp[1]), [fstr(x) for x in sp[2]]]

def serialize_spec_1d(sp):
    if sp[0] == "M": return ["M", sp[1]]
    return [sp[0], sp[1], [fstr(x) for x in sp[2]]]

ENG3 = PolyEngine(3)
ENG5 = PolyEngine(5)

def try_leaf_cert(eng: PolyEngine, n, t1, t2, a1, a2, b1, b2, ctx, side="P", exact=True):
    M = eng.M; d1 = eng.deg + 1
    u_cut = Fraction(n + 2, 2)
    U_lo = PI_LO * t1 * a1; U_hi = PI_HI * t2 * a2
    V_lo = PI_LO * b1 / t2
    U2_lo = PI_LO * t1 / a2
    V1_lo = (PI_LO * PI_LO) / U_hi

    if U_lo >= u_cut: return {"type": "RSD_triv", "side": side}
    if V_lo >= u_cut: return {"type": "RSD_triv", "side": "D" if side == "P" else "P"}

    thZ_t2_lo, _ = theta_Z_bounds(t2)
    thZ_inv_t1_lo, _ = theta_Z_bounds(Fraction(1) / t1)
    thZ_n_t2_lo = thZ_t2_lo ** n
    thZ_n_inv_t1_lo = thZ_inv_t1_lo ** n
    lhs_d1 = 2 * U_lo * (1 - Fraction(1) / thZ_n_t2_lo) + 2 * V_lo * (1 - Fraction(1) / thZ_n_inv_t1_lo)
    if lhs_d1 > n:
        return {"type": "Deg1_RegI"}

    sx_p = Fraction(max(2, int(float(U_lo))))
    sx_q = Fraction(max(2, int(float(V_lo))))
    specs_P = eng.make_specs_2d(sx_p, sx_p)
    specs_Q = eng.make_specs_2d(sx_q, sx_q)
    specs_Ax = eng.make_specs_1d(2 * sx_p)
    specs_M0 = eng.make_specs_1d(sx_q)

    u_lo_f, u_hi_f, u2_lo_f = float(U_lo), float(U_hi), float(U2_lo)
    v_lo_f, v1_lo_f = float(V_lo), float(V1_lo)

    g1p_f = np.zeros(M); g1p_f[eng.midx[(1,0)]] = 1.0
    g2p_f = np.zeros(M); g2p_f[0] = -u2_lo_f; g2p_f[eng.midx[(0,1)]] = 1.0
    g3p_f = np.zeros(M); g3p_f[0] = -u_lo_f;  g3p_f[eng.midx[(1,0)]] = 1.0; g3p_f[eng.midx[(0,1)]] = 1.0
    h1q_f = np.zeros(M); h1q_f[0] = -v1_lo_f; h1q_f[eng.midx[(1,0)]] = 1.0
    h2q_f = np.zeros(M); h2q_f[eng.midx[(0,1)]] = 1.0
    h3q_f = np.zeros(M); h3q_f[0] = -v_lo_f;  h3q_f[eng.midx[(1,0)]] = 1.0; h3q_f[eng.midx[(0,1)]] = 1.0

    AP = eng.eval_specs_2d_batch_f(specs_P, g1p_f, g2p_f, g3p_f)
    AQ = eng.eval_specs_2d_batch_f(specs_Q, h1q_f, h2q_f, h3q_f)
    Aax = eng.eval_specs_1d_f(specs_Ax, 4.0 * u_lo_f)
    Am0 = eng.eval_specs_1d_f(specs_M0, v_lo_f)
    ABern = eng.build_bernstein_1d_f(u_lo_f, u_hi_f)

    KP, KQ, Kax, Km0 = len(specs_P), len(specs_Q), len(specs_Ax), len(specs_M0)
    i_lam = M; i_qr = M + 6; i_bern = M + 10; Nb = M + 10 + d1
    Nt = Nb + KP + KQ + Kax + Km0
    N_eq = 2*M + 3*d1 + 1

    MP, MQ = ctx["MP_f"], ctx["MQ_f"]
    tH_m, tI_m, tD_m, one_m = ctx["tH_f"], ctx["tI_f"], ctx["tD_f"], ctx["one_f"]
    iu, iv = eng.idx_u1, eng.idx_v2

    A_eq = np.zeros((N_eq, Nt))
    A_eq[0:M, 0:M] = -MP
    A_eq[0:M, i_lam] = tH_m; A_eq[0:M, i_lam+1] = tI_m; A_eq[0:M, i_lam+2] = -tI_m
    A_eq[0:M, i_lam+3] = tD_m; A_eq[0:M, i_lam+4] = -one_m
    A_eq[0:M, Nb:Nb+KP] = -AP

    A_eq[M:2*M, 0:M] = MQ
    A_eq[M:2*M, Nb+KP:Nb+KP+KQ] = -AQ

    r2 = 2*M
    A_eq[r2:r2+d1, 0:M] = -MP[iu, :]
    A_eq[r2:r2+d1, i_lam] = tH_m[iu]; A_eq[r2:r2+d1, i_lam+1] = tI_m[iu]; A_eq[r2:r2+d1, i_lam+2] = -tI_m[iu]
    A_eq[r2:r2+d1, i_lam+3] = tD_m[iu]; A_eq[r2:r2+d1, i_lam+4] = -one_m[iu]
    A_eq[r2:r2+d1, Nb+KP+KQ:Nb+KP+KQ+Kax] = -Aax

    r3 = 2*M + d1
    A_eq[r3:r3+d1, 0:M] = MQ[iv, :]; A_eq[r3:r3+d1, i_lam+5] = one_m[iv]
    A_eq[r3:r3+d1, Nb+KP+KQ+Kax:Nt] = -Am0

    r4 = 2*M + 2*d1
    A_eq[r4, 0:M] = ctx["Q0_f"]; A_eq[r4, i_qr] = -1.0; A_eq[r4, i_qr+1] = +1.0

    r5 = 2*M + 2*d1 + 1
    A_eq[r5:r5+d1, 0:M] = -MP[iu, :]
    A_eq[r5:r5+d1, i_lam] = tH_m[iu]; A_eq[r5:r5+d1, i_lam+1] = tI_m[iu]; A_eq[r5:r5+d1, i_lam+2] = -tI_m[iu]
    A_eq[r5:r5+d1, i_lam+3] = tD_m[iu]; A_eq[r5:r5+d1, i_lam+4] = -one_m[iu]
    A_eq[r5, i_qr+2] = -1.0; A_eq[r5, i_qr+3] = +1.0
    A_eq[r5:r5+d1, i_bern:i_bern+d1] = -ABern

    A_ub = np.zeros((1, Nt)); A_ub[0, i_lam:i_lam+6] = 1.0
    s_lo_Q, _ = rpow_neg_half_bounds(t2, n)
    _, s_hi_Q = rpow_neg_half_bounds(t1, n)
    eU_lo_hi = exp_neg_bounds(U_lo)[1]
    eU_hi_lo = exp_neg_bounds(U_hi)[0]
    _, thZ_inv_t2_hi = theta_Z_bounds(Fraction(1) / t2)
    _, thZ_t1_hi = theta_Z_bounds(t1)
    sl_t1, _ = sqrt_bounds(t1)
    ub_ind_Q = min(s_hi_Q * (thZ_inv_t2_hi**(n-1) - 1), (thZ_t1_hi**(n-1)) / sl_t1 - s_lo_Q)

    norm_s = max(1.0, float(s_hi_Q))
    c_obj = np.zeros(Nt)
    c_obj[0:M] = +1.0 / norm_s
    c_obj[i_lam+4] = -(float(thZ_n_t2_lo) - 1.0) / norm_s
    c_obj[i_lam+5] = +float(ub_ind_Q) / norm_s
    c_obj[i_qr]   = -float(s_lo_Q) / norm_s
    c_obj[i_qr+1] = +float(s_hi_Q) / norm_s
    c_obj[i_qr+2] = -(2.0 * float(eU_hi_lo)) / norm_s
    c_obj[i_qr+3] = +(2.0 * float(eU_lo_hi)) / norm_s

    eps_cone = 1e-7 if exact else 0.0
    bounds = [(-1e5, 1e5)]*M + [(0.0, 1.0)]*6 + [(0.0, 1e6)]*(4 + d1)
    bounds += [(eps_cone, 1e6)]*M  + [(0.0, 1e6)]*(KP - M)
    bounds += [(eps_cone, 1e6)]*M  + [(0.0, 1e6)]*(KQ - M)
    bounds += [(eps_cone, 1e6)]*d1 + [(0.0, 1e6)]*(Kax - d1)
    bounds += [(eps_cone, 1e6)]*d1 + [(0.0, 1e6)]*(Km0 - d1)

    res = linprog(c_obj, A_ub=A_ub, b_ub=np.array([1.0]), A_eq=A_eq, b_eq=np.zeros(N_eq), bounds=bounds, method='highs')
    if not res.success or -res.fun <= 1e-7:
        return None
    if not exact:
        return {"ok": True}

    x = res.x
    g1p_Q = eng.make_Q({(1,0): 1})
    g2p_Q = eng.make_Q({(0,0): -U2_lo, (0,1): 1})
    g3p_Q = eng.make_Q({(0,0): -U_lo,  (1,0): 1, (0,1): 1})
    h1q_Q = eng.make_Q({(0,0): -V1_lo, (1,0): 1})
    h2q_Q = eng.make_Q({(0,1): 1})
    h3q_Q = eng.make_Q({(0,0): -V_lo,  (1,0): 1, (0,1): 1})

    MP_Q, MQ_Q = ctx["MP_Q"], ctx["MQ_Q"]
    tH_Q, tI_Q, tD_Q, one_Q = ctx["tH_Q"], ctx["tI_Q"], ctx["tD_Q"], ctx["one_Q"]
    wP_f = x[Nb:Nb+KP]; wQ_f = x[Nb+KP:Nb+KP+KQ]
    wAx_f = x[Nb+KP+KQ:Nb+KP+KQ+Kax]; wM0_f = x[Nb+KP+KQ+Kax:Nt]

    act_P = [(j, eng.eval_spec_2d_Q(specs_P[j], [g1p_Q, g2p_Q, g3p_Q])) for j in range(M, KP) if wP_f[j] > 1e-12]
    act_Q = [(j, eng.eval_spec_2d_Q(specs_Q[j], [h1q_Q, h2q_Q, h3q_Q])) for j in range(M, KQ) if wQ_f[j] > 1e-12]
    act_Ax = [(j, eng.eval_spec_1d_Q(specs_Ax[j], 4 * U_lo)) for j in range(d1, Kax) if wAx_f[j] > 1e-12]
    act_M0 = [(j, eng.eval_spec_1d_Q(specs_M0[j], V_lo)) for j in range(d1, Km0) if wM0_f[j] > 1e-12]

    for denom in [10**9, 10**12]:
        c_Q = [Fraction(v).limit_denominator(denom) for v in x[0:M]]
        lH_Q = Fraction(max(0.0, x[i_lam])).limit_denominator(denom)
        mI_Q = Fraction(x[i_lam+1] - x[i_lam+2]).limit_denominator(denom)
        lD_Q = Fraction(max(0.0, x[i_lam+3])).limit_denominator(denom)
        lT_Q = Fraction(max(0.0, x[i_lam+4])).limit_denominator(denom)
        lInd_Q = Fraction(max(0.0, x[i_lam+5])).limit_denominator(denom)

        P_Q = [sum(MP_Q[i][j] * c_Q[j] for j in range(M)) for i in range(M)]
        Q_Q = [sum(MQ_Q[i][j] * c_Q[j] for j in range(M)) for i in range(M)]
        FP_Q = [lH_Q*tH_Q[i] + mI_Q*tI_Q[i] + lD_Q*tD_Q[i] - lT_Q*one_Q[i] - P_Q[i] for i in range(M)]
        FAx_Q = [FP_Q[i] for i in iu]
        FM0_Q = [Q_Q[i] + (lInd_Q if idx == 0 else 0) for idx, i in enumerate(iv)]

        wP_a = [(j, Fraction(wP_f[j]).limit_denominator(denom), pol) for (j, pol) in act_P]
        rem_P = [FP_Q[i] - sum(w * pol[i] for (_, w, pol) in wP_a) for i in range(M)]
        bas_P = eng.shift_2d_to_g1g2_Q(rem_P, Fraction(0), U2_lo)
        if any(v < 0 for v in bas_P): continue

        wQ_a = [(j, Fraction(wQ_f[j]).limit_denominator(denom), pol) for (j, pol) in act_Q]
        rem_Q = [Q_Q[i] - sum(w * pol[i] for (_, w, pol) in wQ_a) for i in range(M)]
        bas_Q = eng.shift_2d_to_g1g2_Q(rem_Q, V1_lo, Fraction(0))
        if any(v < 0 for v in bas_Q): continue

        wAx_a = [(j, Fraction(wAx_f[j]).limit_denominator(denom), pol) for (j, pol) in act_Ax]
        rem_Ax = [FAx_Q[i] - sum(w * pol[i] for (_, w, pol) in wAx_a) for i in range(d1)]
        bas_Ax = eng.shift_1d_to_s_Q(rem_Ax, 4 * U_lo)
        if any(v < 0 for v in bas_Ax): continue

        wM0_a = [(j, Fraction(wM0_f[j]).limit_denominator(denom), pol) for (j, pol) in act_M0]
        rem_M0 = [FM0_Q[i] - sum(w * pol[i] for (_, w, pol) in wM0_a) for i in range(d1)]
        bas_M0 = eng.shift_1d_to_s_Q(rem_M0, V_lo)
        if any(v < 0 for v in bas_M0): continue

        p0_Q = sum(c_Q)
        q0_Q = sum((c_Q[idx] if (j+k)%2 == 0 else -c_Q[idx]) for idx, (j,k) in enumerate(eng.pairs))
        term1_Q = (s_lo_Q * q0_Q if q0_Q >= 0 else s_hi_Q * q0_Q) - p0_Q
        r_min_Q = eng.exact_bernstein_min_Q(FAx_Q, U_lo, U_hi)
        term2_Q = 2 * (eU_hi_lo * r_min_Q if r_min_Q >= 0 else eU_lo_hi * r_min_Q)
        obj_Q = term1_Q + term2_Q + lT_Q * (thZ_n_t2_lo - 1) - lInd_Q * ub_ind_Q
        if obj_Q > 0:
            # Serialize self-describing exact rational atom lists!
            atoms_P = [[serialize_spec_2d(specs_P[i]), fstr(bas_P[i])] for i in range(M) if bas_P[i] > 0]
            atoms_P += [[serialize_spec_2d(specs_P[j]), fstr(w)] for (j, w, _) in wP_a if w > 0]
            atoms_Q = [[serialize_spec_2d(specs_Q[i]), fstr(bas_Q[i])] for i in range(M) if bas_Q[i] > 0]
            atoms_Q += [[serialize_spec_2d(specs_Q[j]), fstr(w)] for (j, w, _) in wQ_a if w > 0]
            atoms_Ax = [[serialize_spec_1d(specs_Ax[i]), fstr(bas_Ax[i])] for i in range(d1) if bas_Ax[i] > 0]
            atoms_Ax += [[serialize_spec_1d(specs_Ax[j]), fstr(w)] for (j, w, _) in wAx_a if w > 0]
            atoms_M0 = [[serialize_spec_1d(specs_M0[i]), fstr(bas_M0[i])] for i in range(d1) if bas_M0[i] > 0]
            atoms_M0 += [[serialize_spec_1d(specs_M0[j]), fstr(w)] for (j, w, _) in wM0_a if w > 0]
            return {
                "type": "SOS", "deg": eng.deg, "side": side,
                "c": [fstr(v) for v in c_Q],
                "lams": [fstr(lH_Q), fstr(mI_Q), fstr(lD_Q), fstr(lT_Q), fstr(lInd_Q)],
                "atoms_P": atoms_P, "atoms_Q": atoms_Q, "atoms_Ax": atoms_Ax, "atoms_M0": atoms_M0,
            }
    return None

def build_tree_for_dim(n, max_leaves=1500):
    t0 = time.time()
    t_max_Q = Fraction(int((Fraction(n + 2, 2) / PI_LO) * 1000) + 1, 1000)
    assert t_max_Q > Fraction(n + 2, 2) / PI_LO
    G_n = proved_blichfeldt_bound(n)
    ctx3 = ENG3.make_dim_ctx(n)
    ctx5 = ENG5.make_dim_ctx(n) if n >= 10 else None
    use_d5 = (n >= 10)
    counts = {"RSD_triv": 0, "Deg1_RegI": 0, "d3_P": 0, "d3_D": 0, "d5_P": 0, "d5_D": 0}
    leaf_budget = [max_leaves]

    def rec(t1, t2, a1, a2, b1, b2):
        if leaf_budget[0] <= 0:
            raise RuntimeError(f"Exceeded max_leaves={max_leaves}")
        # Explicit RSD_triv splits on a2 and b2!
        a_cut_raw = Fraction(n + 2, 2) / (PI_LO * t1)
        a_cut = Fraction(int(a_cut_raw * 10000) + 1, 10000)
        if a1 < a_cut < a2:
            assert PI_LO * t1 * a_cut >= Fraction(n + 2, 2)
            counts["RSD_triv"] += 1; leaf_budget[0] -= 1
            return {"split": "a", "mid": fstr(a_cut),
                    "left": rec(t1, t2, a1, a_cut, b1, b2),
                    "right": {"type": "RSD_triv", "side": "P"}}
        if PI_LO * t1 * a1 >= Fraction(n + 2, 2):
            counts["RSD_triv"] += 1; leaf_budget[0] -= 1
            return {"type": "RSD_triv", "side": "P"}

        b_cut_raw = Fraction(n + 2, 2) * t2 / PI_LO
        b_cut = Fraction(int(b_cut_raw * 10000) + 1, 10000)
        if b1 < b_cut < b2:
            assert PI_LO * b_cut / t2 >= Fraction(n + 2, 2)
            counts["RSD_triv"] += 1; leaf_budget[0] -= 1
            return {"split": "b", "mid": fstr(b_cut),
                    "left": rec(t1, t2, a1, a2, b1, b_cut),
                    "right": {"type": "RSD_triv", "side": "D"}}
        if PI_LO * b1 / t2 >= Fraction(n + 2, 2):
            counts["RSD_triv"] += 1; leaf_budget[0] -= 1
            return {"type": "RSD_triv", "side": "D"}

        # Try Degree 3 Primal & Dual
        cert = try_leaf_cert(ENG3, n, t1, t2, a1, a2, b1, b2, ctx3, "P", exact=True)
        if cert is not None:
            key = f"d3_{cert['side']}" if cert["type"] == "SOS" else cert["type"]
            counts[key] += 1; leaf_budget[0] -= 1
            return cert
        cert = try_leaf_cert(ENG3, n, Fraction(1)/t2, Fraction(1)/t1, b1, b2, a1, a2, ctx3, "D", exact=True)
        if cert is not None:
            key = f"d3_{cert['side']}" if cert["type"] == "SOS" else cert["type"]
            counts[key] += 1; leaf_budget[0] -= 1
            return cert

        # Try Degree 5 Primal & Dual when box is moderate
        if use_d5 and (float(t2)/float(t1) < 1.38) and (float(a2)/float(a1) < 1.55) and (float(b2)/float(b1) < 1.65):
            cert = try_leaf_cert(ENG5, n, t1, t2, a1, a2, b1, b2, ctx5, "P", exact=True)
            if cert is not None:
                key = f"d5_{cert['side']}" if cert["type"] == "SOS" else cert["type"]
                counts[key] += 1; leaf_budget[0] -= 1
                return cert
            cert = try_leaf_cert(ENG5, n, Fraction(1)/t2, Fraction(1)/t1, b1, b2, a1, a2, ctx5, "D", exact=True)
            if cert is not None:
                key = f"d5_{cert['side']}" if cert["type"] == "SOS" else cert["type"]
                counts[key] += 1; leaf_budget[0] -= 1
                return cert

        # Smart split
        tm = (t1 + t2) / 2; am = (a1 + a2) / 2; bm = (b1 + b2) / 2
        p_pt = try_leaf_cert(ENG3, n, tm, tm, am, am, b1, b1, ctx3, "P", exact=False)
        dt = (float(t2) / float(t1)) ** (n / 4.0) - 1.0
        da = (float(a2) / float(a1)) ** 1.5 - 1.0
        db = (float(b2) / float(b1)) ** 1.5 - 1.0
        if p_pt is not None:
            axis = "t" if dt >= da else "a"
        else:
            d_pt = try_leaf_cert(ENG3, n, Fraction(1)/tm, Fraction(1)/tm, bm, bm, a1, a1, ctx3, "D", exact=False)
            if d_pt is not None:
                axis = "t" if dt >= db else "b"
            else:
                if da >= db and da >= dt: axis = "a"
                elif db >= dt: axis = "b"
                else: axis = "t"
        if axis == "t":
            return {"split": "t", "mid": fstr(tm), "left": rec(t1, tm, a1, a2, b1, b2), "right": rec(tm, t2, a1, a2, b1, b2)}
        elif axis == "a":
            return {"split": "a", "mid": fstr(am), "left": rec(t1, t2, a1, am, b1, b2), "right": rec(t1, t2, am, a2, b1, b2)}
        else:
            return {"split": "b", "mid": fstr(bm), "left": rec(t1, t2, a1, a2, b1, bm), "right": rec(t1, t2, a1, a2, bm, b2)}

    out_dir = "02_DISCOVERIES/campaigns/rsd-gaussian-mass/proof_all/certs"
    os.makedirs(out_dir, exist_ok=True)
    try:
        tree = rec(Fraction(1), t_max_Q, Fraction(1), G_n, Fraction(1), G_n)
        payload = {"n": n, "pi_lo": fstr(PI_LO), "pi_hi": fstr(PI_HI), "t_max": fstr(t_max_Q), "G_n": fstr(G_n), "counts": counts, "tree": tree}
        path = f"{out_dir}/cert_n{n:02d}.json"
        with open(path, "w") as f:
            json.dump(payload, f)
        sz = os.path.getsize(path) / 1024.0
        return (n, True, sum(counts.values()), counts, time.time() - t0, sz)
    except Exception as e:
        return (n, False, sum(counts.values()), counts, time.time() - t0, str(e))

if __name__ == "__main__":
    dims = [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]
    print(f"=== PARALLEL EXACT RATIONAL Q CERTIFICATE GENERATION FOR n = {dims} ===", flush=True)
    with ProcessPoolExecutor(max_workers=8) as ex:
        for res in ex.map(build_tree_for_dim, dims):
            n, ok, tot, cnts, el, info = res
            if ok:
                print(f"  n={n:2d}: SAVED & EXACT OVER Q!! | leaves={tot:4d} | {cnts} | {el:5.1f}s | {info:.0f} KB", flush=True)
            else:
                print(f"  n={n:2d}: STOPPED ({info}) | partial={tot} | {cnts} | {el:5.1f}s", flush=True)
