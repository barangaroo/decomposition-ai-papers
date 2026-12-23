#!/usr/bin/env python3
"""Stress tests: try to break the statements of the paper by other routes.

Every check asserts. Floating-point checks here are independent cross-checks
with stated tolerances; they are not part of any proof (the proofs use the
exact verifier gaussian_family.py).

  S1  Gaussian family, other route: float quadrature (composite Simpson) of I_k
      and a Newton iteration for grad Phi = 0 from the exact centres u_0; the
      estimated root lies within r/4 of u_0 (a floating-point estimate).
  S2  The quantities in (I1), (I2) at that root on a dense grid in s: both
      minima exceed 2(N_0 - 1) + 0.3 (Lemma 4.2, Theorem 4.4).
  S3  Finite-volume discretisations of the radial operators of h_perp for
      N_0 = 2, 3, 5 on (0, 9) with 1800 cells: in each sector m = -k with
      0 <= k < N_0 exactly one discretised eigenvalue lies below
      2(N_0 - 1) + 0.2, and it is within 0.02 of 2k; in the other sectors
      m = -N_0 - 2, ..., +3 there is none.
  S4  Factorisation identities of Lemma 4.2 at random rational points for random
      P of degrees 1..6 (exact Fractions; independent of the three points used in
      gaussian_family.py).
  S5  M-well Poeschl-Teller operator (Lemma 3.1), finite differences: for c = 5,
      L = 2 the number of discretised eigenvalues below c^2/2 = 12.5 equals M
      (M = 1..4); for L = 0.05 and M = 3 it is 2 (consistent with the separation
      hypothesis of Lemma 3.1; it does not show that the hypothesis is necessary).
  S6  The planar pair of Laestadius-Csirik used in Theorem 3.2: L_0 f_t = 0 and
      L_{-1}(q_t f_t) = 20 q_t f_t by finite differences (an algebra check: U_t'
      cancels in both residuals), and U_t' + a_t/r > 0, at 5 radii for each of
      3 values of t.
  S8  Negative controls and mutations: the verifier's --mutate mode must refute
      four known-false statements, and three altered copies of the verifier must
      each fail with a specific assertion.
Standard library only.
"""
import math
import random
import re
import shutil
import subprocess
import sys
import tempfile
from fractions import Fraction
from pathlib import Path

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

HERE = Path(__file__).resolve().parent
NCHECK = 0


def ok(cond, msg):
    global NCHECK
    assert cond, msg
    NCHECK += 1


# ---------------------------------------------------------------- S1, S2
CENTRES = {
    2: (["1.639189"], Fraction(1, 100)),
    3: (["2.500703", "2.628612"], Fraction(1, 100)),
    5: (["4.476798", "8.779505", "9.890050", "7.161662"], Fraction(1, 100)),
    7: (["6.488053", "19.275487", "34.434418", "40.924757", "34.014302", "20.423444"], Fraction(1, 200)),
}


def gl_nodes(n):
    """Gauss-Laguerre nodes and weights by Newton iteration on L_n."""
    xs, ws = [], []
    for i in range(1, n + 1):
        # standard initial guesses
        if i == 1:
            x = 3.0 / (1 + 2.4 * n)
        elif i == 2:
            x = xs[0] + 15.0 / (1 + 2.5 * n)
        else:
            ai = i - 2
            x = xs[-1] + (1 + 2.55 * ai) / (1.9 * ai) * (xs[-1] - xs[-2])
        for _ in range(200):
            p0, p1 = 1.0, 1.0 - x
            for k in range(2, n + 1):
                p0, p1 = p1, ((2 * k - 1 - x) * p1 - (k - 1) * p0) / k
            dp = n * (p1 - p0) / x
            dx = p1 / dp
            x -= dx
            if abs(dx) < 1e-15 * max(1.0, x):
                break
        xs.append(x)
        # weight: x / ((n+1)^2 L_{n+1}(x)^2)
        p0, p1 = 1.0, 1.0 - x
        for k in range(2, n + 2):
            p0, p1 = p1, ((2 * k - 1 - x) * p1 - (k - 1) * p0) / k
        ws.append(x / ((n + 1) ** 2 * p1 * p1))
    return xs, ws


def integrals(t, nodes):
    """I_k = int e^{-s} t_k s^k / P(s) ds and J_kj = int e^{-s} p_k p_j ds by composite Simpson
    on [0, 60] after the substitution-free split [0, 1] (fine) and [1, 60]."""
    n0 = len(t)
    pts = []
    for (a, b, m) in ((0.0, 1.0, 400), (1.0, 60.0, 3000)):
        h = (b - a) / m
        for i in range(m + 1):
            w = 1 if i in (0, m) else (4 if i % 2 else 2)
            pts.append((a + i * h, w * h / 3))
    I = [0.0] * n0
    J = [[0.0] * n0 for _ in range(n0)]
    for s, w in pts:
        terms = [t[k] * s ** k for k in range(n0)]
        P = sum(terms)
        p = [x / P for x in terms]
        e = math.exp(-s) * w
        for k in range(n0):
            I[k] += e * p[k]
            for j in range(n0):
                J[k][j] += e * p[k] * p[j]
    return I, J


def solve(A, b):
    n = len(b)
    M = [row[:] + [b[i]] for i, row in enumerate(A)]
    for c in range(n):
        piv = max(range(c, n), key=lambda r: abs(M[r][c]))
        M[c], M[piv] = M[piv], M[c]
        for r in range(n):
            if r != c:
                f = M[r][c] / M[c][c]
                for k in range(c, n + 1):
                    M[r][k] -= f * M[c][k]
    return [M[i][n] / M[i][i] for i in range(n)]


def newton_root(n0, centre):
    u = [math.log(float(x)) for x in centre]
    for _ in range(30):
        t = [1.0] + [math.exp(x) for x in u]
        I, J = integrals(t, None)
        g = [I[k] - 1.0 / n0 for k in range(1, n0)]
        H = [[(I[k] if k == j else 0.0) - J[k][j] for j in range(1, n0)] for k in range(1, n0)]
        du = solve(H, [-x for x in g])
        u = [a + b for a, b in zip(u, du)]
        if max(abs(x) for x in du) < 1e-12:
            break
    return u, max(abs(x) for x in g)


def barrier_minima(n0, u):
    t = [1.0] + [math.exp(x) for x in u]
    m1 = m2 = float("inf")
    s = 1e-6
    while s < 200:
        terms = [t[k] * s ** k for k in range(n0)]
        P = sum(terms)
        p = [x / P for x in terms]
        f = sum(k * p[k] for k in range(n0))
        var = sum(k * k * p[k] for k in range(n0)) - f * f
        fp = var / s
        m1 = min(m1, s + 2 * f + 2 * fp)
        m2 = min(m2, s + 2 * f - 2 * fp - 2 + (1 + f) ** 2 / s)
        s *= 1.002
    return m1, m2


def s1_s2():
    out = {}
    for n0, (c, r) in CENTRES.items():
        u0 = [math.log(float(x)) for x in c]
        u, res = newton_root(n0, c)
        dist = math.sqrt(sum((a - b) ** 2 for a, b in zip(u, u0)))
        ok(res < 1e-9, f"S1 Newton residual N0={n0}: {res}")
        ok(dist < float(r) / 4, f"S1 root outside B(u0, r/4) for N0={n0}: {dist}")
        m1, m2 = barrier_minima(n0, u)
        thr = 2 * (n0 - 1)
        ok(m1 > thr + 0.3 and m2 > thr + 0.3, f"S2 barrier margins N0={n0}: {m1 - thr}, {m2 - thr}")
        out[n0] = (dist, m1 - thr, m2 - thr)
        print(f"S1/S2 N_0={n0}: estimated |u*-u_0|={dist:.2e} (r={r}); (I1) margin {m1 - thr:.3f}, (I2) margin {m2 - thr:.3f}")
    return out


# ---------------------------------------------------------------- finite-volume radial spectra
def fv_count_below(W, R, n, x):
    """Number of eigenvalues < x of the symmetric finite-volume discretisation of
    -u'' - u'/r + W(r) u on (0, R) with u(R) = 0, cell centres r_i = (i - 1/2) h."""
    h = R / n
    cnt = 0
    d_prev = None
    off_prev = 0.0
    for i in range(1, n + 1):
        ri = (i - 0.5) * h
        rm, rp = (i - 1) * h, i * h
        diag = (rp + rm) / (h * h * ri) + W(ri) - x
        if i == n:
            diag = (2 * rp + rm) / (h * h * ri) + W(ri) - x  # Dirichlet at R (ghost)
        if d_prev is None:
            d = diag
        else:
            d = diag - off_prev * off_prev / d_prev
        if d < 0:
            cnt += 1
        if d == 0:
            d = 1e-300
        if i < n:
            rn = (i + 0.5) * h
            off_prev = -rp / (h * h * math.sqrt(ri * rn))
        d_prev = d
    return cnt


def fv_lowest(W, R, n, lo, hi, k=0, tol=1e-6):
    """k-th eigenvalue (0-based) by bisection on the count."""
    while hi - lo > tol:
        mid = 0.5 * (lo + hi)
        if fv_count_below(W, R, n, mid) > k:
            hi = mid
        else:
            lo = mid
    return 0.5 * (lo + hi)


def s3():
    for n0 in (2, 3, 5):
        u, _ = newton_root(n0, CENTRES[n0][0])
        t = [1.0] + [math.exp(x) for x in u]

        def fs(s):
            terms = [t[k] * s ** k for k in range(n0)]
            P = sum(terms)
            p = [x / P for x in terms]
            f = sum(k * p[k] for k in range(n0))
            return f, (sum(k * k * p[k] for k in range(n0)) - f * f) / s

        thr = 2 * (n0 - 1)
        for m in range(-n0 - 2, 4):
            def W(r, m=m):
                s = r * r
                f, fp = fs(s)
                vperp = s - 2 - 2 * fp + 2 * f
                return (m + f) ** 2 / s + vperp
            c = fv_count_below(W, 9.0, 1800, thr + 0.2)
            want = 1 if -n0 < m <= 0 else 0
            ok(c == want, f"S3 N0={n0} sector m={m}: {c} eigenvalues below {thr + 0.2}, expected {want}")
            if want:
                e = fv_lowest(W, 9.0, 1800, -1.0, thr + 0.2)
                ok(abs(e - 2 * (-m)) < 0.02, f"S3 N0={n0} m={m}: ground {e} vs {2 * (-m)}")
        print(f"S3 N_0={n0}: one discretised level within 0.02 of 2k in each sector m=-k (0<=k<{n0}), none elsewhere below {thr}+0.2 (m={-n0 - 2}..3)")


# ---------------------------------------------------------------- S4 exact identities
def s4():
    rng = random.Random(20261221)
    npts = 0
    for deg in range(1, 7):
        for _ in range(3):
            tc = [Fraction(1)] + [Fraction(rng.randint(1, 40), rng.randint(1, 9)) for _ in range(deg)]
            for _ in range(4):
                s = Fraction(rng.randint(1, 60), rng.randint(1, 13))
                # f(s) = s P'/P, f' exact, and second derivative via exact rational differentiation
                P = sum(c * s ** k for k, c in enumerate(tc))
                P1 = sum(k * c * s ** (k - 1) for k, c in enumerate(tc) if k >= 1)
                P2 = sum(k * (k - 1) * c * s ** (k - 2) for k, c in enumerate(tc) if k >= 2)
                P3 = sum(k * (k - 1) * (k - 2) * c * s ** (k - 3) for k, c in enumerate(tc) if k >= 3)
                f = s * P1 / P
                fp = ((P1 + s * P2) * P - s * P1 * P1) / (P * P)
                # f'' by the quotient rule on N = (P1 + s P2) P - s P1^2, Dn = P^2
                Nn = (P1 + s * P2) * P - s * P1 * P1
                Np = (2 * P2 + s * P3) * P + (P1 + s * P2) * P1 - P1 * P1 - 2 * s * P1 * P2
                fpp = (Np * P * P - Nn * 2 * P * P1) / (P ** 4)
                # variance form of f'
                p = [c * s ** k / P for k, c in enumerate(tc)]
                var = sum(k * k * pk for k, pk in enumerate(p)) - f * f
                ok(fp == var / s, "S4 f' = Var/s")
                ok(fp > 0, "S4 f' > 0")
                # Lemma 4.2 identities in the variable r with s = r^2 (r^2 rational suffices):
                # potential of D_k^* D_k + 2k equals (k - f)^2/s + v_perp where v_perp = s - 2 - 2f' + 2f;
                # direct: U^2 - U' - U/r with U = r + a - k/r, a = f/r:
                #   U^2 = s + 2f - 2k + (f - k)^2/s;  U' + U/r = 2 + 2 f'(s) (since (r a)' = 2 r f'(s))
                for k in range(0, deg + 2):
                    U2 = s + 2 * f - 2 * k + (f - k) ** 2 / s
                    lhs = U2 - (2 + 2 * fp) + 2 * k
                    rhs = (f - k) ** 2 / s + (s - 2 - 2 * fp + 2 * f)
                    ok(lhs == rhs, "S4 D*D + 2k = L_{-k}")
                    # D D^* + 2k: U^2 + U' + 1/r^2 - U/r + 2k, with U' = 1 + 2 s f' - ... use U' = 1 + (f' * 2 s - f)/s + k/s
                    Up = 1 + (2 * s * fp - f) / s + Fraction(k) / s
                    Ur = 1 + f / s - Fraction(k) / s
                    lhs2 = U2 + Up + 1 / s - Ur + 2 * k
                    rhs2 = (k + 1 - f) ** 2 / s + s + 2 * f + 2 * fp
                    ok(lhs2 == rhs2, "S4 D D* + 2k potential")
                npts += 1
    print(f"S4 factorisation identities of Lemma 4.2: {npts} random draws of a rational polynomial and point, degrees 1-6, exact")


# ---------------------------------------------------------------- S5 Poeschl-Teller wells
def line_count_below(V, a, b, n, x):
    h = (b - a) / n
    cnt = 0
    d_prev = None
    for i in range(1, n):
        z = a + i * h
        diag = 2 / (h * h) + V(z) - x
        d = diag if d_prev is None else diag - (1 / (h * h)) ** 2 / d_prev
        if d < 0:
            cnt += 1
        if d == 0:
            d = 1e-300
        d_prev = d
    return cnt


def s5():
    c = 5.0
    for (M, L, want) in ((1, 2.0, 1), (2, 2.0, 2), (3, 2.0, 3), (4, 2.0, 4), (3, 0.05, 2)):
        def V(z, M=M, L=L):
            return c * c - 2 * c * c * sum(1 / math.cosh(c * (z - j * L)) ** 2 for j in range(1, M + 1))
        a, b = -4.0, M * L + 4.0
        n = int((b - a) / 0.004)
        cnt = line_count_below(V, a, b, n, c * c / 2)
        ok(cnt == want, f"S5 M={M} L={L}: {cnt} levels below c^2/2, expected {want}")
    print("S5 M-well Poeschl-Teller (c=5): M discretised levels below 12.5 for L=2, M=1..4; 2 levels for M=3, L=0.05 (illustration)")


# ---------------------------------------------------------------- S6 planar pair of Laestadius-Csirik
def s6():
    lam = 20.0

    def parts(r, t):
        g = r / math.sqrt(1 + r * r)
        gp = (1 + r * r) ** -1.5
        R = r * math.exp(math.sqrt(1 + r * r) - 1)
        a = t * R * R / (r * (1 + t * R * R))
        U = (lam * r + r * gp + 3 * g + r * g * g + 2 * a) / (2 * (1 + r * g))
        return g, R, a, U

    def U(r, t):
        return parts(r, t)[3]

    def a_(r, t):
        return parts(r, t)[2]

    for t in (0.05, 0.7, 3.0):
        for r in (0.3, 0.8, 1.5, 2.5, 4.0):
            # log f = -int U; use derivatives of log f: (log f)' = -U, (log f)'' = -U'
            hh = 1e-4
            Up = (U(r + hh, t) - U(r - hh, t)) / (2 * hh)
            a = a_(r, t)
            v = U(r, t) ** 2 - Up - U(r, t) / r - a * a
            # L_0 f / f = -(U^2 - U') + U/r + a^2 + v
            L0 = -(U(r, t) ** 2 - Up) + U(r, t) / r + a * a + v
            ok(abs(L0) < 1e-9, f"S6 L_0 f = 0 at r={r}, t={t}: {L0}")
            # w = q f: (log w)' = l - U with l = 1/r + gamma; L_{-1} w / w
            g = parts(r, t)[0]
            gp = (1 + r * r) ** -1.5
            lw = 1 / r + g - U(r, t)
            lwp = -1 / r ** 2 + gp - Up
            Lm1 = -(lwp + lw * lw) - lw / r + (-1 / r + a) ** 2 + v
            ok(abs(Lm1 - lam) < 1e-6, f"S6 L_-1 (q f) = 20 q f at r={r}, t={t}: {Lm1}")
            ok(Up + a / r > 0, f"S6 margin U' + a/r > 0 at r={r}, t={t}")
    print("S6 planar pair of Theorem 3.2 (algebra check): L_0 f_t = 0, L_-1(q_t f_t) = 20 q_t f_t, U_t' + a_t/r > 0 (5 radii x 3 values of t)")


# ---------------------------------------------------------------- S8 mutations
def expected_failure(new):
    """Run the unaltered certify_N on the input of an altered copy and return its assertion message."""
    sys.path.insert(0, str(HERE))
    import gaussian_family as G
    calls = {
        'certify_N(3, ["2.400703", "2.628612"]': lambda: G.certify_N(3, ["2.400703", "2.628612"], Fraction(1, 100), S_max=16, n_sub=400, mu_try=Fraction(6, 100)),
        "Fraction(1, 100), S_max=20": lambda: G.certify_N(7, ["6.488053", "19.275487", "34.434418", "40.924757", "34.014302", "20.423444"], Fraction(1, 100), S_max=20, n_sub=2000, mu_try=Fraction(8, 1000)),
        'certify_N(5, ["4.476798", "8.779505", "9.890050", "7.461662"]': lambda: G.certify_N(5, ["4.476798", "8.779505", "9.890050", "7.461662"], Fraction(1, 100), S_max=18, n_sub=1000, mu_try=Fraction(18, 1000)),
    }
    import contextlib, io
    with contextlib.redirect_stdout(io.StringIO()):
        try:
            calls[new]()
        except AssertionError as e:
            return "AssertionError: " + str(e)
    raise AssertionError(f"unaltered routine accepted the altered input {new}")



def run(args, cwd):
    return subprocess.run([sys.executable, "-B"] + args, cwd=cwd, capture_output=True, text=True)


def s8():
    nmut = 0
    p = run(["gaussian_family.py", "--mutate"], HERE)
    ctrl = [l for l in p.stdout.splitlines() if l.endswith("rejected.")]
    # the four controls, recomputed here by other routes
    I, _ = integrals([1.0, 2.0, 2.628612], None)
    p1_0 = 2 * math.exp(-0.02) * 1.5 - 2 * (3 - 1)  # P_1(0) = 2 em t_1 - 2 (N_0 - 1), em = e^{-2r}, r = 1/100
    roots = sorted(x for x in ((3 + 1) / 2, (3 - 1) / 2) if x >= 0)  # s^2 - 3 s + 2 = (s - 1)(s - 2)
    want = [f"Mutant 1 (false positivity of s^2-3s+2 on [0,inf): Sturm found {len(roots)} roots) rejected.",
            None,
            f"Mutant 3 (false P_1(0) >= 0 at t1=1.5, N=3: P_1(0)={p1_0:+.4f}) rejected.",
            "Mutant 4 (false c^2 = lambda = 20 gives positive continuum gap: margin 0) rejected."]
    ok(len(ctrl) == 4 and ctrl[0] == want[0] and ctrl[2] == want[2] and ctrl[3] == want[3], f"S8 negative controls: {ctrl}")
    m2 = re.fullmatch(r"Mutant 2 \(false N=3 root near t1=2\.0, t2=2\.628612: I1-1/3 <= ([+-]\d\.\d{4})\) rejected\.", ctrl[1])
    ok(m2 is not None and I[1] - 1 / 3 <= float(m2.group(1)) + 1e-6 and float(m2.group(1)) < I[1] - 1 / 3 + 2e-4,
       f"S8 control 2 bound {ctrl[1]} vs independent I_1 - 1/3 = {I[1] - 1 / 3}")
    ok(p.returncode == 1 and p.stdout.count("rejected") == 4
       and p.stderr.strip().splitlines()[-1] == "AssertionError: MUTATE: intentionally false claim failed",
       "S8 gaussian_family --mutate")
    edits = [
        # enclosure radius too small for the N_0 = 3 centre to contain the minimiser? use a wrong centre instead
        ("gaussian_family.py", 'certify_N(3, ["2.500703", "2.628612"]', 'certify_N(3, ["2.400703", "2.628612"]', r"AssertionError: N=3: grad 9\.\d+e-03 >= rhs 2\.\d+e-04"),
        # barrier: N_0 = 7 with enclosure radius 1/100 instead of 1/200 (the barrier P_2 acquires real roots)
        ("gaussian_family.py", "Fraction(1, 200), S_max=20", "Fraction(1, 100), S_max=20", r"AssertionError: N=7: Sturm roots r1=0, r2=2"),
        # N_0 = 5: perturb the fourth centre coordinate so the enclosure inequality fails
        ("gaussian_family.py", 'certify_N(5, ["4.476798", "8.779505", "9.890050", "7.161662"]', 'certify_N(5, ["4.476798", "8.779505", "9.890050", "7.461662"]', r"AssertionError: N=5: grad 5\.\d+e-03 >= rhs 8\.\d+e-05"),
    ]
    with tempfile.TemporaryDirectory() as td:
        for fn, old, new, why in edits:
            src = (HERE / fn).read_text()
            ok(src.count(old) >= 1, f"S8 mutation anchor missing in {fn}: {old}")
            shutil.copy(HERE / "gaussian_family.py", Path(td) / "gaussian_family.py")
            (Path(td) / fn).write_text(src.replace(old, new, 1))
            q = run([fn], td)
            last = q.stderr.strip().splitlines()[-1]
            mg = re.search(r"centre=([\d., ]+)\]", new)
            if "grad" in why:
                # recompute the gradient norm at the altered centre by quadrature and compare with the message
                cen = [float(x) for x in re.findall(r'"([\d.]+)"', new)]
                n0 = len(cen) + 1
                Ia, _ = integrals([1.0] + cen, None)
                gnorm = math.sqrt(sum((Ia[k] - 1 / n0) ** 2 for k in range(1, n0)))
                mm = re.search(r"grad ([\d.e+-]+) >=", last)
                ok(mm is not None and abs(float(mm.group(1)) - gnorm) < 0.01 * gnorm, f"S8 gradient message {last} vs {gnorm}")
            # the message must equal what the unaltered routine reports for the altered input
            exp = expected_failure(new)
            ok(last == exp, f"S8 altered copy message {last!r} differs from the unaltered routine's {exp!r}")
            ok(q.returncode == 1 and re.fullmatch(why, last) is not None, f"S8 altered copy of {fn} was not rejected ({old} -> {new})")
            print(f"  altered copy rejected: {old} -> {new}: {q.stderr.strip().splitlines()[-1][:110]}")
            nmut += 1
    print(f"S8: 4 negative controls refuted; {nmut} altered copies rejected, each by the expected assertion")
    return nmut


if __name__ == "__main__":
    s1_s2()
    s3()
    s4()
    s5()
    s6()
    nm = s8()
    print(f"stress: all assertions held: {NCHECK} checks, 4 negative controls, {nm} mutations rejected")
