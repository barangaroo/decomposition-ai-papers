"""Stability certificate for representation matrices given by closed-form interval enclosures.

Setting. G is a finite group, s_1, s_2, s_3 generators (the images of the three reflections),
and A_1, A_2, A_3 real d x d matrices given only through interval enclosures (computed from
closed-form algebraic expressions in outward-rounded interval arithmetic).  The matrices A_k are
not assumed to satisfy the relations of G exactly.

For every element g we fix a word g = s_{i1} ... s_{iL} found by breadth-first search from the
identity and put rho(g) := A_{i1} ... A_{iL} (an exact product of the exact matrices A_k).
The program computes, in exact integer midpoint-radius arithmetic (scale 2^SH), rigorous upper bounds for

    eta     = max_k || A_k^T A_k - I ||                        (operator norm, via d * max |entry|)
    delta_e = max over all Cayley edges (x, s_k) of || rho(x) A_k - rho(x s_k) ||
    L       = depth of the breadth-first-search tree.

Lemma G of the paper (Section 3.7).  Let gamma = (1+eta)^L - 1 and delta = L * delta_e * (1+eta)^L.
If gamma, delta <= 1e-6, there is an exact orthogonal representation sigma of G with
|| sigma(g) - rho(g) || <= B := 4*gamma + 14*delta for every g in G.

Alignment.  If, in addition, C_1, C_2 are exact matrices generating an exact representation of the
dihedral subgroup D = <s_1, s_2> (checked structurally below) with
eps_D = max_{h in D} || C(h) - rho(h) ||, then sigma can be conjugated by an orthogonal matrix so that
sigma'(s_1) = C_1, sigma'(s_2) = C_2 exactly and || sigma'(g) - rho(g) || <= Omega := B + 9*(eps_D + B).

All bounds are computed with outward rounding and asserted; the script exits non-zero on failure.
"""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")
from fractions import Fraction
import mpmath as mp

SH = 110
S = 1 << SH


def iv_to_mr(x):
    """mpmath interval -> (midpoint, radius) integers at scale 2^SH, enclosing the interval."""
    with mp.workprec(SH + 64):
        a = mp.mpf(x.a); b = mp.mpf(x.b)
        lo = int(mp.floor(a * S)); hi = int(mp.ceil(b * S))
    m = (lo + hi) // 2
    r = max(hi - m, m - lo) + 1
    return m, r


try:
    import numpy as _np          # optional: only speeds up the exact integer matrix products
except ImportError:              # pragma: no cover
    _np = None


def mat_to_mr(M):
    m = [[iv_to_mr(x)[0] for x in row] for row in M]
    r = [[iv_to_mr(x)[1] for x in row] for row in M]
    if _np is not None:
        return _np.array(m, dtype=object), _np.array(r, dtype=object)
    return m, r


def _ceil_div(x, s):
    return -((-x) // s)


def mr_mul(A, B):
    """(Am, Ar) * (Bm, Br) -> enclosure (Cm, Cr) at scale S, outward.  Exact Python-integer arithmetic."""
    Am, Ar = A; Bm, Br = B
    if _np is not None:
        P = Am.dot(Bm)
        Cm = P // S
        R = abs(Am).dot(Br) + Ar.dot(abs(Bm)) + Ar.dot(Br)
        Cr = (-((-R) // S)) + 1
        return Cm, Cr
    n, k, p = len(Am), len(Bm), len(Bm[0])
    Cm = [[0] * p for _ in range(n)]; Cr = [[0] * p for _ in range(n)]
    for i in range(n):
        for j in range(p):
            sm = 0; sr = 0
            for t_ in range(k):
                am = Am[i][t_]; ar = Ar[i][t_]; bm = Bm[t_][j]; br = Br[t_][j]
                sm += am * bm
                sr += abs(am) * br + ar * abs(bm) + ar * br
            Cm[i][j] = sm // S
            Cr[i][j] = _ceil_div(sr, S) + 1
    return Cm, Cr


def mr_maxabs_diff(A, B):
    """Upper bound (scale S integer) on max_ij |a_ij - b_ij| for exact a in A, b in B."""
    Am, Ar = A; Bm, Br = B
    if _np is not None and isinstance(Am, _np.ndarray) and isinstance(Bm, _np.ndarray):
        return int((abs(Am - Bm) + Ar + Br).max())
    best = 0
    for i in range(len(Am)):
        for j in range(len(Am[0])):
            v = abs(Am[i][j] - Bm[i][j]) + Ar[i][j] + Br[i][j]
            if v > best: best = v
    return best


def mr_T(A):
    Am, Ar = A
    if _np is not None and isinstance(Am, _np.ndarray):
        return Am.T.copy(), Ar.T.copy()
    return [list(r) for r in zip(*Am)], [list(r) for r in zip(*Ar)]


def mr_eye(d):
    m = [[S if i == j else 0 for j in range(d)] for i in range(d)]; r = [[0] * d for _ in range(d)]
    if _np is not None:
        return _np.array(m, dtype=object), _np.array(r, dtype=object)
    return m, r


def opnorm_bound(maxabs_int, d):
    """||X||_2 <= ||X||_F <= d * max|x_ij|; returned as an upper Fraction."""
    return Fraction(d * maxabs_int, S)


def certify(name, gens_iv, elems, mul, gens_el, identity, dihedral=None, extra_compare=None, omega=Fraction(1, 10**13)):
    """gens_iv: [A1, A2, A3] as mpmath interval matrices.  elems: list of group elements.
    mul(g, h): product.  gens_el: (s1, s2, s3).  dihedral: None or (n, C1_iv, C2_iv) with exact canonical
    matrices for s1, s2 (interval enclosures of exact algebraic matrices) whose D_n-relations are verified
    structurally by check_dihedral_structure.  extra_compare: optional dict g -> interval matrix that the
    pipeline uses for g directly (closed-form value); their distance to rho(g) is added to the bound."""
    d = len(gens_iv[0])
    G = [mat_to_mr(A) for A in gens_iv]
    I = mr_eye(d)
    # eta
    eta = Fraction(0)
    for A in G:
        P = mr_mul(mr_T(A), A)
        eta = max(eta, opnorm_bound(mr_maxabs_diff(P, I), d))
    # BFS
    rho = {identity: I}; depth = {identity: 0}; order = [identity]
    delta_e_int = 0
    qi = 0
    while qi < len(order):
        x = order[qi]; qi += 1
        for k, s in enumerate(gens_el):
            xs = mul(x, s)
            P = mr_mul(rho[x], G[k])
            if xs not in rho:
                rho[xs] = P; depth[xs] = depth[x] + 1; order.append(xs)
            else:
                v = mr_maxabs_diff(P, rho[xs])
                if v > delta_e_int: delta_e_int = v
    assert len(rho) == len(elems), f"{name}: BFS reached {len(rho)} of {len(elems)} elements"
    L = max(depth.values())
    delta_e = opnorm_bound(delta_e_int, d)
    # gamma, delta, B (upper bounds with rational arithmetic; (1+eta)^(L/2) <= (1+eta)^L)
    one_eta_L = (1 + eta) ** L
    gamma = one_eta_L - 1
    delta = L * delta_e * one_eta_L
    assert gamma <= Fraction(1, 10**6) and delta <= Fraction(1, 10**6), f"{name}: lemma hypotheses fail"
    B = 4 * gamma + 14 * delta
    Omega = B
    eps_D = None
    if dihedral is not None:
        n = dihedral
        C1, C2 = check_dihedral_structure(name, n, gens_iv[0], gens_iv[1])
        Cmr = {identity: I}
        orderD = [identity]; qi = 0
        s1, s2 = gens_el[0], gens_el[1]
        CG = [mat_to_mr(C1), mat_to_mr(C2)]
        while qi < len(orderD):
            x = orderD[qi]; qi += 1
            for k, s in enumerate((s1, s2)):
                xs = mul(x, s)
                if xs not in Cmr:
                    Cmr[xs] = mr_mul(Cmr[x], CG[k]); orderD.append(xs)
        assert len(Cmr) == 2 * n, f"{name}: dihedral subgroup has {len(Cmr)} elements, expected {2*n}"
        epsD_int = max(mr_maxabs_diff(Cmr[h], rho[h]) for h in Cmr)
        eps_D = opnorm_bound(epsD_int, d)
        e2 = eps_D + B
        assert e2 <= Fraction(1, 10**6)
        Omega = B + 9 * e2
    extra = Fraction(0)
    if extra_compare:
        for g, M in extra_compare.items():
            extra = max(extra, opnorm_bound(mr_maxabs_diff(mat_to_mr(M), rho[g]), d))
    total = Omega + extra
    assert total <= omega, f"{name}: stability bound {float(total):.3e} exceeds widening {float(omega):.3e}"
    print(f"  [rep {name:6s}] d={d:2d} |G|={len(rho)} L={L:2d} eta<={float(eta):.2e} delta_e<={float(delta_e):.2e} "
          f"gamma<={float(gamma):.2e} delta<={float(delta):.2e} B<={float(B):.2e}"
          + (f" eps_D<={float(eps_D):.2e}" if eps_D is not None else "")
          + (f" closed-form<={float(extra):.2e}" if extra_compare else "")
          + f" => ||sigma'-A||<={float(total):.2e} <= omega={float(omega):.0e}")
    return {"eta": eta, "delta_e": delta_e, "L": L, "gamma": gamma, "delta": delta, "B": B, "Omega": total}


def check_dihedral_structure(name, n, C1, C2):
    """C1, C2: the code's interval matrices for s1, s2.  Their entries are matched (non-rigorously, to 1e-25)
    with the canonical values; the canonical exact matrices are then rebuilt from the matched data
    (exact integers e_i, f, q) as fresh interval enclosures and returned.  Matched data:
    0, +-1, cos(pi q/n), sin(pi q/n).  We identify the structure and verify, with integer arithmetic on q,
    that the exact matrices satisfy C1^2 = C2^2 = (C1 C2)^n = I:
      C1 = diag(e_1, ..., e_d), e_i = +-1;
      C2 block-diagonal with 1x1 blocks f = +-1 and 2x2 blocks [[cos t, sin t], [sin t, -cos t]], t = pi q/n.
    For a 1x1 block, (e f)^n = 1 is required; for a 2x2 block with diag(e_i, e_{i+1}) in C1:
      diag(1,-1) R(t) is the rotation by -t,  diag(-1,1) R(t) the rotation by pi - t,
      diag(1,1) or diag(-1,-1) gives a reflection (order 2), allowed only if n is even.
    The rotation angle phi must satisfy n*phi in 2*pi*Z, checked exactly on rationals."""
    d = len(C1)
    def val(x): return mp.mpf(x.mid)
    def near(x, t): return abs(val(x) - t) < mp.mpf("1e-25")
    e = []
    for i in range(d):
        for j in range(d):
            if i != j: assert near(C1[i][j], 0), f"{name}: C1 not diagonal"
        if near(C1[i][i], 1): e.append(1)
        elif near(C1[i][i], -1): e.append(-1)
        else: raise AssertionError(f"{name}: C1 diagonal entry not +-1")
    blocks = []; ones = []
    i = 0
    while i < d:
        offd = [j for j in range(d) if j != i and not near(C2[i][j], 0)]
        if not offd:
            assert near(C2[i][i], 1) or near(C2[i][i], -1), f"{name}: C2 1x1 block not +-1"
            f = 1 if near(C2[i][i], 1) else -1
            assert ((e[i] * f) ** n) == 1, f"{name}: 1x1 block violates (C1C2)^n = I"
            ones.append((i, f))
            i += 1; continue
        assert offd == [i + 1], f"{name}: C2 not block diagonal at {i}"
        for j in range(d):
            if j not in (i, i + 1):
                assert near(C2[i + 1][j], 0) and near(C2[j][i], 0) and near(C2[j][i + 1], 0)
        a, b = val(C2[i][i]), val(C2[i][i + 1])
        assert near(C2[i + 1][i], b) and near(C2[i + 1][i + 1], -a), f"{name}: 2x2 block not a reflection"
        qs = [q for q in range(2 * n) if abs(mp.cos(mp.pi * q / n) - a) < mp.mpf("1e-25") and abs(mp.sin(mp.pi * q / n) - b) < mp.mpf("1e-25")]
        assert len(qs) == 1, f"{name}: angle of 2x2 block not of the form pi q/{n}"
        t = Fraction(qs[0], n)          # angle / pi
        if (e[i], e[i + 1]) == (1, -1): phi = -t
        elif (e[i], e[i + 1]) == (-1, 1): phi = 1 - t
        else: raise AssertionError(f"{name}: C1 block diag(+-1,+-1) of equal signs")
        assert (n * phi) % 2 == 0, f"{name}: rotation block violates (C1C2)^n = I"
        blocks.append((i, qs[0]))
        i += 2
    iv = mp.iv
    K1 = [[iv.mpf(0)] * d for _ in range(d)]; K2 = [[iv.mpf(0)] * d for _ in range(d)]
    for j in range(d): K1[j][j] = iv.mpf(e[j])
    for j, f in ones: K2[j][j] = iv.mpf(f)
    for j, q in blocks:
        c = iv.cos(iv.pi * q / n); s = iv.sin(iv.pi * q / n)
        K2[j][j] = c; K2[j][j + 1] = s; K2[j + 1][j] = s; K2[j + 1][j + 1] = -c
    return K1, K2


def check_sign_character(name, eps, gens_el, mul, identity, n_elems):
    """Exact check that s_k -> eps_k (eps_k = +-1) extends to a homomorphism G -> {+-1} (needed for the
    derived representations obtained by multiplying generator matrices by eps_k): breadth-first search assigns
    a sign to every element and verifies consistency on every Cayley edge, in integer arithmetic."""
    sgn = {identity: 1}; order = [identity]; qi = 0
    while qi < len(order):
        x = order[qi]; qi += 1
        for k, s in enumerate(gens_el):
            xs = mul(x, s); v = sgn[x] * eps[k]
            if xs not in sgn:
                sgn[xs] = v; order.append(xs)
            else:
                assert sgn[xs] == v, f"{name}: sign character {eps} is not well defined on G"
    assert len(sgn) == n_elems
    print(f"  [sign character {name}: {eps}] well defined on all {n_elems} elements (exact)")
