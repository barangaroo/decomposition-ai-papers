#!/usr/bin/env python3
"""Exact verifier for bilinear matrix-multiplication schemes (Brent equations).

Standard library only (fractions, json, sys, random-free deterministic LCG). No floating
point is used anywhere. Every verdict line is printed only after the asserts behind it pass.

Statement checked. A scheme for <m,n,p> of length R is a list of R triples
(U_r, V_r, W_r) with U_r an m x n matrix, V_r an n x p matrix and W_r a p x m matrix
("trace convention"). It computes the m x n by n x p matrix product iff the Brent equations

    sum_{r=1}^R U_r[i][j] * V_r[k][l] * W_r[a][b] = [j==k] [l==a] [b==i]

hold for all i<m, j<n, k<n, l<p, a<p, b<m  (m n * n p * p m equations; 729 for <3,3,3>).
Equivalently Tr(A B C) = sum_r <U_r,A> <V_r,B> <W_r,C> as trilinear forms. In the "output"
convention the file stores Wout_r = W_r^T (m x p), and A B = sum_r <U_r,A><V_r,B> Wout_r.

What is checked
  1. shapes, declared R, entries parse exactly (int or "a/b"), denominators invertible mod q;
  2. all Brent equations, directly from the Kronecker-delta formula;
  3. an independent second route: for every pair of basis matrices E_ij, E_kl the scheme's
     bilinear output is compared with the naive matrix product E_ij E_kl (matmul code path,
     output convention, no delta formula);
  4. a third route: 24 deterministic pseudo-random integer triples (A,B,C): the bilinear
     output equals A B and the trilinear form equals Tr(A B C);
  5. term structure: no zero rank-one term, factor matrix ranks, supports;
  6. denominators: common denominator, its prime factors, per-term content c_r after
     rescaling u_r, v_r to primitive integer vectors, v_2(c_r), v_3(c_r); reduction modulo
     every small prime q not dividing any content, with the Brent equations re-checked mod q;
  7. (square case, --symmetry) the scheme transformed by the cyclic map, the transpose map
     and sample monomial maps is re-verified; the stabiliser of the term multiset in the
     group (S_3 x S_3 x S_3) x| <cyclic, transpose> (order 1296) is computed and reported.

What is NOT checked: anything about minimality of R; claims in any accompanying text.
"""
import json
import sys
from fractions import Fraction
from itertools import permutations

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")


# --------------------------------------------------------------------------- fields
def is_prime(q):
    if q < 2:
        return False
    d = 2
    while d * d <= q:
        if q % d == 0:
            return False
        d += 1
    return True


class FieldQ:
    name = "Q"
    zero = Fraction(0)
    one = Fraction(1)

    def conv(self, x):
        return x if isinstance(x, Fraction) else Fraction(x)

    def inv(self, x):
        assert x != 0
        return 1 / x


class FieldGF:
    def __init__(self, q):
        if not (isinstance(q, int) and is_prime(q)):
            raise ValueError("modulus %r is not a prime" % (q,))
        self.q = q
        self.name = "GF(%d)" % q
        self.zero = 0
        self.one = 1 % q

    def conv(self, x):
        x = Fraction(x)
        if x.denominator % self.q == 0:
            raise ValueError("denominator %d not invertible mod %d" % (x.denominator, self.q))
        return (x.numerator * pow(x.denominator, self.q - 2, self.q)) % self.q

    def inv(self, x):
        assert x % self.q != 0
        return pow(x, self.q - 2, self.q)


def parse_entry(x):
    """Exact parse: int, or string 'a', '-a', 'a/b'. Floats and bools are refused."""
    if isinstance(x, bool) or isinstance(x, float):
        raise ValueError("non-exact entry %r" % (x,))
    if isinstance(x, int):
        return Fraction(x)
    if isinstance(x, str):
        s = x.strip()
        if "." in s or "e" in s.lower():
            raise ValueError("non-exact entry %r" % (x,))
        return Fraction(s)
    raise ValueError("bad entry %r" % (x,))


# --------------------------------------------------------------------------- loading
def load_scheme(d, mod=None):
    """Return (F, m, n, p, R, U, V, Wt, Wout, rawU, rawV, rawWt) with entries in F.
    raw* keep the exact rationals (before reduction) for the denominator report."""
    m, n, p, R = d["m"], d["n"], d["p"], d["R"]
    for v in (m, n, p, R):
        if not (isinstance(v, int) and not isinstance(v, bool) and v >= 1):
            raise ValueError("bad dimension %r" % (v,))
    conv_ = d.get("w_convention")
    if conv_ not in ("output", "trace"):
        raise ValueError("w_convention must be 'output' or 'trace', got %r" % (conv_,))
    field = d.get("field", "Q")
    if field == "Q":
        F = FieldQ() if mod is None else FieldGF(mod)
    elif field.startswith("GF("):
        q = d.get("modulus")
        if field != "GF(%s)" % q:
            raise ValueError("field %r disagrees with modulus %r" % (field, q))
        if mod is not None and mod != q:
            raise ValueError("--mod %r disagrees with declared modulus %r" % (mod, q))
        F = FieldGF(q)
    else:
        raise ValueError("unknown field %r" % (field,))
    U, V, W = d["U"], d["V"], d["W"]
    if not (len(U) == len(V) == len(W) == R):
        raise ValueError("term count %d/%d/%d differs from declared R=%d"
                         % (len(U), len(V), len(W), R))
    wr, wc = (m, p) if conv_ == "output" else (p, m)

    def mat(M, r_, c_, what):
        if len(M) != r_ or any(len(row) != c_ for row in M):
            raise ValueError("%s has wrong shape (want %dx%d)" % (what, r_, c_))
        return [[parse_entry(x) for x in row] for row in M]

    rawU = [mat(U[t], m, n, "U[%d]" % t) for t in range(R)]
    rawV = [mat(V[t], n, p, "V[%d]" % t) for t in range(R)]
    rawW = [mat(W[t], wr, wc, "W[%d]" % t) for t in range(R)]
    if conv_ == "output":
        rawWout = rawW
        rawWt = [[[rawW[t][i][l] for i in range(m)] for l in range(p)] for t in range(R)]
    else:
        rawWt = rawW
        rawWout = [[[rawW[t][l][i] for l in range(p)] for i in range(m)] for t in range(R)]
    cv = lambda T: [[[F.conv(x) for x in row] for row in M] for M in T]
    return F, m, n, p, R, cv(rawU), cv(rawV), cv(rawWt), cv(rawWout), rawU, rawV, rawWt


def red(F, x):
    return x % F.q if isinstance(F, FieldGF) else x


# --------------------------------------------------------------------------- checks
def check_brent(F, m, n, p, R, U, V, Wt):
    """Route 1: the Kronecker-delta Brent equations, every one of them."""
    count = 0
    ones = 0
    for i in range(m):
        for j in range(n):
            for k in range(n):
                for l in range(p):
                    uv = [U[t][i][j] * V[t][k][l] for t in range(R)]
                    for a in range(p):
                        for b in range(m):
                            lhs = red(F, sum(uv[t] * Wt[t][a][b] for t in range(R)))
                            rhs = F.one if (j == k and l == a and b == i) else F.zero
                            assert lhs == rhs, (
                                "Brent equation fails at (i,j,k,l,a,b)=(%d,%d,%d,%d,%d,%d): "
                                "lhs=%s rhs=%s" % (i, j, k, l, a, b, lhs, rhs))
                            count += 1
                            ones += rhs == F.one
    assert count == (m * n) * (n * p) * (p * m)
    assert ones == m * n * p
    return count


def matmul(F, A, B):
    rows, inner, cols = len(A), len(B), len(B[0])
    assert all(len(r) == inner for r in A)
    return [[red(F, sum(A[i][s] * B[s][j] for s in range(inner))) for j in range(cols)]
            for i in range(rows)]


def pairing(F, X, A):
    return red(F, sum(X[i][j] * A[i][j] for i in range(len(A)) for j in range(len(A[0]))))


def scheme_product(F, m, p, R, U, V, Wout, A, B):
    C = [[F.zero] * p for _ in range(m)]
    for t in range(R):
        s = red(F, pairing(F, U[t], A) * pairing(F, V[t], B))
        if s != F.zero:
            for i in range(m):
                for l in range(p):
                    C[i][l] = red(F, C[i][l] + s * Wout[t][i][l])
    return C


def check_basis_products(F, m, n, p, R, U, V, Wout):
    """Route 2: compare the scheme's bilinear output with matmul on all basis pairs."""
    pairs = 0
    for i in range(m):
        for j in range(n):
            A = [[F.one if (x == i and y == j) else F.zero for y in range(n)] for x in range(m)]
            for k in range(n):
                for l in range(p):
                    B = [[F.one if (x == k and y == l) else F.zero for y in range(p)]
                         for x in range(n)]
                    got = scheme_product(F, m, p, R, U, V, Wout, A, B)
                    want = matmul(F, A, B)
                    assert got == want, "basis product E_%d%d * E_%d%d differs" % (i, j, k, l)
                    pairs += 1
    assert pairs == m * n * n * p
    return pairs


class LCG:
    """Deterministic integer generator (no floats): x <- (a x + c) mod 2^64."""

    def __init__(self, seed):
        self.x = seed & ((1 << 64) - 1)

    def small(self):
        self.x = (6364136223846793005 * self.x + 1442695040888963407) & ((1 << 64) - 1)
        return ((self.x >> 33) % 19) - 9  # integer in [-9, 9]


def check_random(F, m, n, p, R, U, V, Wt, Wout, trials=24, seed=20261222):
    """Route 3: random integer matrices, bilinear output and trilinear trace form."""
    g = LCG(seed)
    for _ in range(trials):
        A = [[F.conv(g.small()) for _ in range(n)] for _ in range(m)]
        B = [[F.conv(g.small()) for _ in range(p)] for _ in range(n)]
        C = [[F.conv(g.small()) for _ in range(m)] for _ in range(p)]
        assert scheme_product(F, m, p, R, U, V, Wout, A, B) == matmul(F, A, B), \
            "random bilinear test fails"
        ABC = matmul(F, matmul(F, A, B), C)
        tr = red(F, sum(ABC[i][i] for i in range(m)))
        tri = red(F, sum(pairing(F, U[t], A) * pairing(F, V[t], B) * pairing(F, Wt[t], C)
                         for t in range(R)))
        assert tri == tr, "random trace-form test fails"
    return trials


def mat_rank(F, M):
    M = [list(r) for r in M]
    rows, cols = len(M), len(M[0])
    rank = 0
    for c in range(cols):
        piv = None
        for r in range(rank, rows):
            if red(F, M[r][c]) != F.zero:
                piv = r
                break
        if piv is None:
            continue
        M[rank], M[piv] = M[piv], M[rank]
        iv = F.inv(red(F, M[rank][c]))
        for r in range(rows):
            if r != rank and red(F, M[r][c]) != F.zero:
                f = red(F, M[r][c] * iv)
                M[r] = [red(F, M[r][x] - f * M[rank][x]) for x in range(cols)]
        rank += 1
    return rank


def term_structure(F, R, U, V, Wt):
    rk = []
    for t in range(R):
        ru, rv, rw = mat_rank(F, U[t]), mat_rank(F, V[t]), mat_rank(F, Wt[t])
        assert ru >= 1 and rv >= 1 and rw >= 1, "term %d is the zero tensor" % t
        rk.append((ru, rv, rw))
    hist = {}
    for x in rk:
        hist[x] = hist.get(x, 0) + 1
    return rk, hist


# --------------------------------------------------------------------------- denominators
def vp(x, q):
    """q-adic valuation of a nonzero rational."""
    assert x != 0
    v = 0
    a, b = x.numerator, x.denominator
    while a % q == 0:
        a //= q
        v += 1
    while b % q == 0:
        b //= q
        v -= 1
    return v


def gcd(a, b):
    while b:
        a, b = b, a % b
    return abs(a)


def content(vals):
    """Content of a nonzero rational vector: c with vals = c * (primitive integer vector)."""
    nz = [x for x in vals if x != 0]
    assert nz
    num = 0
    den = 1
    for x in nz:
        num = gcd(num, x.numerator)
        den = den * x.denominator // gcd(den, x.denominator)
    return Fraction(num, den)


def factor(nn):
    fs, d = [], 2
    while d * d <= nn:
        while nn % d == 0:
            fs.append(d)
            nn //= d
        d += 1
    if nn > 1:
        fs.append(nn)
    return fs


def denominator_report(R, rawU, rawV, rawWt):
    allv = [x for T in (rawU, rawV, rawWt) for M in T for row in M for x in row]
    lcd = 1
    for x in allv:
        lcd = lcd * x.denominator // gcd(lcd, x.denominator)
    integral = lcd == 1
    ternary = all(x in (-1, 0, 1) for x in allv)
    maxh = max(max(abs(x.numerator), x.denominator) for x in allv)
    contents = []
    for t in range(R):
        cu = content([x for row in rawU[t] for x in row])
        cv = content([x for row in rawV[t] for x in row])
        cw = content([x for row in rawWt[t] for x in row])
        contents.append(cu * cv * cw)  # Gauss: content of u (x) v (x) w is the product
    primes = sorted(set(q for c in contents for q in factor(c.denominator)))
    v2 = min(vp(c, 2) for c in contents)
    v3 = min(vp(c, 3) for c in contents)
    return {"lcd_entries": lcd, "lcd_factors": factor(lcd), "integral": integral,
            "ternary": ternary, "max_height": maxh,
            "term_contents": [str(c) for c in contents],
            "primes_in_term_contents": primes, "min_v2_term_content": v2,
            "min_v3_term_content": v3}


def primitive_rescaled(R, rawU, rawV, rawWt):
    """Rescale each term to u' v' primitive integral, w' = c * primitive integral."""
    def prim(M):
        c = content([x for row in M for x in row])
        return [[x / c for x in row] for row in M], c
    U2, V2, W2 = [], [], []
    for t in range(R):
        u, cu = prim(rawU[t])
        v, cv = prim(rawV[t])
        w, cw = prim(rawWt[t])
        s = cu * cv * cw
        U2.append(u)
        V2.append(v)
        W2.append([[x * s for x in row] for row in w])
    return U2, V2, W2


# --------------------------------------------------------------------------- symmetry
def T(M):
    return [list(r) for r in zip(*M)]


def perm_mat(F, pi, sgn=None):
    k = len(pi)
    sgn = sgn or [1] * k
    return [[F.conv(sgn[i]) if pi[i] == j else F.zero for j in range(k)] for i in range(k)]


def act_monomial(F, P, Q, S, scheme):
    """u -> P u Q^T, v -> Q v S^T, w -> S w P^T (P,Q,S signed permutations, orthogonal)."""
    U, V, W = scheme
    f = lambda X, A, Y: matmul(F, matmul(F, X, A), T(Y))
    return ([f(P, u, Q) for u in U], [f(Q, v, S) for v in V], [f(S, w, P) for w in W])


def act_cyclic(scheme):
    U, V, W = scheme
    return (V, W, U)


def act_transpose(scheme):
    U, V, W = scheme
    return ([T(v) for v in V], [T(u) for u in U], [T(w) for w in W])


def term_key(F, u, v, w):
    """Canonical form of u (x) v (x) w up to (lambda u, mu v, w/(lambda mu))."""
    def norm(M):
        flat = [red(F, x) for row in M for x in row]
        lead = next(x for x in flat if x != F.zero)
        il = F.inv(lead)
        return tuple(red(F, x * il) for x in flat), lead
    nu, lu = norm(u)
    nv, lv = norm(v)
    nw = tuple(red(F, x * lu * lv) for row in w for x in row)
    return (nu, nv, nw)


def scheme_key(F, scheme):
    U, V, W = scheme
    return sorted(term_key(F, U[t], V[t], W[t]) for t in range(len(U)))


def symmetry_report(F, m, R, U, V, Wt):
    base = (U, V, Wt)
    key0 = scheme_key(F, base)
    # (a) every generator maps a valid scheme to a valid scheme
    gens = {"cyclic": act_cyclic(base), "transpose": act_transpose(base)}
    pis = list(permutations(range(m)))
    sg = [1] + [-1] * (m - 1)
    gens["monomial_sample"] = act_monomial(F, perm_mat(F, pis[1], sg), perm_mat(F, pis[-1]),
                                           perm_mat(F, pis[2 % len(pis)], sg[::-1]), base)
    for name, sch in gens.items():
        check_brent(F, m, m, m, R, sch[0], sch[1], sch[2])
    # (b) stabiliser of the term multiset in (S_m^3) x| <cyclic, transpose>
    outer = [("id", lambda s: s), ("cyc", act_cyclic), ("cyc2", lambda s: act_cyclic(act_cyclic(s))),
             ("tr", act_transpose), ("tr.cyc", lambda s: act_transpose(act_cyclic(s))),
             ("tr.cyc2", lambda s: act_transpose(act_cyclic(act_cyclic(s))))]
    PM = [perm_mat(F, pi) for pi in pis]
    stab = []
    total = 0
    for oname, ofn in outer:
        s1 = ofn(base)
        for a, P in enumerate(PM):
            for b, Q in enumerate(PM):
                for c, S in enumerate(PM):
                    total += 1
                    if scheme_key(F, act_monomial(F, P, Q, S, s1)) == key0:
                        stab.append((oname, pis[a], pis[b], pis[c]))
    assert total == 6 * len(pis) ** 3
    return {"group_order": total, "stabiliser_order": len(stab),
            "stabiliser_outer_parts": sorted(set(x[0] for x in stab)),
            "invariant_under_cyclic": act_key(F, act_cyclic(base)) == key0,
            "invariant_under_transpose": act_key(F, act_transpose(base)) == key0}


def act_key(F, sch):
    return scheme_key(F, sch)


# --------------------------------------------------------------------------- driver
def verify(d, mod=None, symmetry=False, quiet=True, reductions=(2, 3, 5, 7)):
    """Raise AssertionError/ValueError unless the scheme satisfies all checks."""
    F, m, n, p, R, U, V, Wt, Wout, rU, rV, rW = load_scheme(d, mod)
    rep = {"shape": [m, n, p], "R": R, "field": F.name}
    rep["brent_equations"] = check_brent(F, m, n, p, R, U, V, Wt)
    rep["basis_products"] = check_basis_products(F, m, n, p, R, U, V, Wout)
    rep["random_trials"] = check_random(F, m, n, p, R, U, V, Wt, Wout)
    rk, hist = term_structure(F, R, U, V, Wt)
    rep["factor_rank_histogram"] = {"%d%d%d" % k: v for k, v in sorted(hist.items())}
    if isinstance(F, FieldQ):
        den = denominator_report(R, rU, rV, rW)
        rep["denominators"] = den
        U2, V2, W2 = primitive_rescaled(R, rU, rV, rW)
        # the rescaled scheme is the same tensor term by term; re-check it over Q
        assert check_brent(F, m, n, p, R, U2, V2, W2) == rep["brent_equations"]
        red_ok = []
        for q in reductions:
            if q in den["primes_in_term_contents"]:
                continue
            Fq = FieldGF(q)
            cq = lambda TT: [[[Fq.conv(x) for x in row] for row in M] for M in TT]
            check_brent(Fq, m, n, p, R, cq(U2), cq(V2), cq(W2))
            red_ok.append(q)
        rep["reduces_mod"] = red_ok
    if symmetry:
        if not (m == n == p):
            raise ValueError("--symmetry requires a square shape")
        rep["symmetry"] = symmetry_report(F, m, R, U, V, Wt)
    if not quiet:
        print(json.dumps(rep, indent=1))
    return rep


def main(argv):
    args = [a for a in argv[1:] if not a.startswith("--")]
    flags = [a for a in argv[1:] if a.startswith("--")]
    if len(args) != 1:
        print(__doc__)
        print("usage: verify_brent.py SCHEME.json [--mod=q] [--symmetry] [--expect-R=N]")
        return 2
    mod = None
    expectR = None
    for f in flags:
        if f.startswith("--mod="):
            mod = int(f.split("=", 1)[1])
        elif f.startswith("--expect-R="):
            expectR = int(f.split("=", 1)[1])
        elif f not in ("--symmetry", "--report"):
            raise ValueError("unknown flag %s" % f)
    with open(args[0]) as fh:
        d = json.load(fh)
    rep = verify(d, mod=mod, symmetry="--symmetry" in flags, quiet="--report" not in flags)
    if expectR is not None:
        assert rep["R"] == expectR, "R=%d but --expect-R=%d" % (rep["R"], expectR)
    m, n, p = rep["shape"]
    print("BRENT OK: <%d,%d,%d> R=%d over %s: %d Brent equations, %d basis products, "
          "%d random trials" % (m, n, p, rep["R"], rep["field"], rep["brent_equations"],
                                rep["basis_products"], rep["random_trials"]))
    if "denominators" in rep:
        dd = rep["denominators"]
        print("denominators: lcd=%d integral=%s ternary=%s min v2(term content)=%d "
              "min v3(term content)=%d; Brent re-checked mod %s"
              % (dd["lcd_entries"], dd["integral"], dd["ternary"], dd["min_v2_term_content"],
                 dd["min_v3_term_content"], rep["reduces_mod"]))
    print("factor-rank histogram (rk U, rk V, rk W): %s" % rep["factor_rank_histogram"])
    if "symmetry" in rep:
        s = rep["symmetry"]
        print("symmetry: stabiliser order %d in group of order %d; cyclic-invariant=%s "
              "transpose-invariant=%s" % (s["stabiliser_order"], s["group_order"],
                                          s["invariant_under_cyclic"],
                                          s["invariant_under_transpose"]))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
