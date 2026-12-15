#!/usr/bin/env python3
"""
Construct exact ternary (k, m)_3 RMFEs via Algebraic Geometry on the maximal
elliptic curve E: y^2 = x^3 + 2x + 1 over F_3 (N_3(1) = 7 rational points:
(0,1), (0,2), (1,1), (1,2), (2,1), (2,2), and infinity), and verify all
F_3 RMFEs via exact F_3 Gaussian elimination + exhaustive 3^{2k}-pair check
(for k <= 4) and exact basis check (for all k).
"""

import json


def gf3_poly_mul(a, b, mod_poly):
    m = len(mod_poly) - 1
    res = [0] * (2 * m - 1)
    for i, ca in enumerate(a):
        if ca:
            for j, cb in enumerate(b):
                if cb:
                    res[i + j] = (res[i + j] + ca * cb) % 3
    for d in range(2 * m - 2, m - 1, -1):
        if res[d]:
            f = res[d]
            for j in range(m + 1):
                res[d - m + j] = (res[d - m + j] - f * mod_poly[j]) % 3
    return res[:m]


def gf3_poly_add(a, b):
    return [(x + y) % 3 for x, y in zip(a, b)]


def gf3_poly_sub(a, b):
    return [(x - y) % 3 for x, y in zip(a, b)]


def gf3_poly_scale(a, s):
    return [(x * s) % 3 for x in a]


def gf3_poly_pow(a, e, mod_poly):
    m = len(mod_poly) - 1
    res = [1] + [0] * (m - 1)
    base = list(a)
    while e > 0:
        if e & 1:
            res = gf3_poly_mul(res, base, mod_poly)
        base = gf3_poly_mul(base, base, mod_poly)
        e >>= 1
    return res


def gf3_poly_inv(a, mod_poly):
    m = len(mod_poly) - 1
    return gf3_poly_pow(a, 3**m - 2, mod_poly)


def vec_to_id(v):
    out = 0
    p = 1
    for c in v:
        out += c * p
        p *= 3
    return out


def id_to_vec(val, m):
    v = []
    for _ in range(m):
        v.append(val % 3)
        val //= 3
    return v


def f3_rank(rows, m):
    mat = [list(r) for r in rows]
    r = 0
    for c in range(m):
        piv = None
        for i in range(r, len(mat)):
            if mat[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        mat[r], mat[piv] = mat[piv], mat[r]
        inv = 1 if mat[r][c] == 1 else 2
        mat[r] = [(x * inv) % 3 for x in mat[r]]
        for i in range(len(mat)):
            if i != r and mat[i][c] != 0:
                f = mat[i][c]
                mat[i] = [(mat[i][j] - f * mat[r][j]) % 3 for j in range(m)]
        r += 1
    return r


def solve_psi_f3(u_vecs, mod_poly):
    """Find k x m matrix psi over F_3 such that psi(u_i * u_j) = delta_{ij} e_i, or None."""
    k = len(u_vecs)
    m = len(mod_poly) - 1
    # Build linear system: rows are u_i * u_j (i <= j), rhs is e_i if i==j else 0
    eq_rows = []
    eq_rhs = []
    for i in range(k):
        for j in range(i, k):
            prod = gf3_poly_mul(u_vecs[i], u_vecs[j], mod_poly)
            rhs = [1 if (i == j and r == i) else 0 for r in range(k)]
            eq_rows.append(prod)
            eq_rhs.append(rhs)

    # Solve A * X = B where A is (#eqs x m), X is (m x k) = psi^T, B is (#eqs x k)
    nrows = len(eq_rows)
    aug = [eq_rows[i] + eq_rhs[i] for i in range(nrows)]
    piv_cols = []
    r = 0
    for c in range(m):
        piv = None
        for i in range(r, nrows):
            if aug[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        aug[r], aug[piv] = aug[piv], aug[r]
        inv = 1 if aug[r][c] == 1 else 2
        aug[r] = [(x * inv) % 3 for x in aug[r]]
        for i in range(nrows):
            if i != r and aug[i][c] != 0:
                f = aug[i][c]
                aug[i] = [(aug[i][j] - f * aug[r][j]) % 3 for j in range(m + k)]
        piv_cols.append((r, c))
        r += 1

    # Check consistency
    for i in range(r, nrows):
        if any(aug[i][m + j] != 0 for j in range(k)):
            return None

    # Extract psi (k x m)
    psi = [[0] * m for _ in range(k)]
    for row_idx, col_idx in piv_cols:
        for out_r in range(k):
            psi[out_r][col_idx] = aug[row_idx][m + out_r]
    return psi


def verify_f3_witness(k, m, mod_poly, u_ids, exhaustive_pairs=False):
    u_vecs = [id_to_vec(x, m) for x in u_ids]
    psi = solve_psi_f3(u_vecs, mod_poly)
    if psi is None:
        return False, None
    # Verify all k*(k+1)/2 basis products
    for i in range(k):
        for j in range(k):
            prod = gf3_poly_mul(u_vecs[i], u_vecs[j], mod_poly)
            out = [sum(psi[r][c] * prod[c] for c in range(m)) % 3 for r in range(k)]
            expected = [1 if (i == j and r == i) else 0 for r in range(k)]
            if out != expected:
                return False, None
    if exhaustive_pairs:
        # Exhaustive 3^{2k}-pair check
        all_vecs = []
        for idx in range(3**k):
            t = idx
            x = []
            for _ in range(k):
                x.append(t % 3)
                t //= 3
            phi_x = [0] * m
            for i in range(k):
                if x[i]:
                    for c in range(m):
                        phi_x[c] = (phi_x[c] + x[i] * u_vecs[i][c]) % 3
            all_vecs.append((x, phi_x))
        for x, px in all_vecs:
            for y, py in all_vecs:
                prod = gf3_poly_mul(px, py, mod_poly)
                out = [sum(psi[r][c] * prod[c] for c in range(m)) % 3 for r in range(k)]
                exp = [(x[r] * y[r]) % 3 for r in range(k)]
                if out != exp:
                    return False, None
    return True, psi


def construct_ag_elliptic_f3(k, m, mod_poly):
    """
    Construct (k, m)_3 RMFE for k <= 7, m = 2k using the elliptic curve
    E: y^2 = x^3 + 2x + 1 over F_3 (7 rational points: (0,+-1), (1,+-1), (2,+-1), inf).
    Take D = P_1 + ... + P_k (or (k-1)*inf + ...), specifically:
    Wait: simpler! Evaluate a Lagrange basis of L(G) where G has deg k >= 2*1 = 2 (actually
    for an elliptic curve, dim L(G) = deg G = k, dim L(2G) = 2k! And if G = P_0 + ... + P_{k-1}
    Wait: we want the evaluation map ev_{P_1,...,P_k}: L(G) -> F_3^k to be an isomorphism!
    By Riemann-Roch, ker(ev) = L(G - (P_1+...+P_k)) = {0} iff deg(G) = k and
    G is NOT linearly equivalent to P_1 + ... + P_k!
    For G = k * inf: P_1 + ... + P_k ~ k * inf iff P_1 + ... + P_k = O on E!
    On E: y^2 = x^3 + 2x + 1 over F_3, E(F_3) ~= Z/7Z!
    Since 7 is prime, the 6 affine points are {P, 2P, 3P, 4P, 5P, 6P} where P=(0,1).
    Let's pick k points whose sum in E(F_3) is NOT O (for k=6: sum of all 6 affine points IS O!
    So for k=6, pick 5 affine points + inf? Or use G = (k-1)*inf + Q where Q is not O,
    or pick a degree-m point R on E(F_{3^m}) and evaluate the Lagrange basis of L(G) at R!
    """
    # Let's find a point (X, Y) in E(F_{3^m}) whose x-coordinate generates F_{3^m}!
    # Actually, we want a place R of degree m on E(F_{3^m}), i.e. X, Y in F_{3^m} with
    # Y^2 = X^3 + 2X + 1, such that L(2G) embeds injectively into F_{3^m} via eval at (X, Y).
    # Note: the 6 affine points on E(F_3) are (0,1),(0,2),(1,1),(1,2),(2,1),(2,2), plus inf.
    # For k = 6, m = 12:
    # Choose G = 5*inf + (0, 2) (degree 6) and evaluate at the 6 points:
    #   S = {(0,1), (1,1), (1,2), (2,1), (2,2), inf}? No, inf is in supp(G)!
    # Better: pick the 6 evaluation points to be the 6 affine points:
    #   S = {(0,1), (0,2), (1,1), (1,2), (2,1), (2,2)}, whose sum on E is O!
    # So we just need G of degree 6 with G NOT ~ 6*inf!
    # Take G = 5*inf + Q? Wait: if Q is in S, then functions in L(G) have a pole at Q!
    # That's fine if we use a divisor G with support DISJOINT from S!
    # Wait: the only F_3-rational point disjoint from S is inf!
    # Wait: for k=6, if we take S = {inf, (0,1), (1,1), (1,2), (2,1), (2,2)} (5 affine + inf),
    # then the point Q = (0, 2) is DISJOINT from S!
    # Let's check: sum of S on E = (0,1)+(1,1)+(1,2)+(2,1)+(2,2)+O = -(0,2) != O!
    # And take G = 6 * Q (supported ONLY at Q = (0, 2), completely disjoint from S!).
    # Does 6 * Q ~ sum(S)?
    # Sum(S) = -Q = 6Q in Z/7Z!! OOPS! 6Q = -Q in Z/7Z!
    # So instead take G = 5*Q + P_extra? No, we only need G to be an F_3-rational divisor of deg 6
    # disjoint from S with sum(G) != sum(S) in E(F_3)!
    # Take a degree-2 place D_2 on E (e.g. x^2 + 1 = 0 over F_3, irreducible, y^2 = x^3+2x+1 = -x+2x+1 = x+1;
    # wait: (x+1) in F_9 is a square or not? Let's just use G = 4*Q + D_2 where D_2 is any degree-2 place!).
    # EVEN SIMPLER! Take S = 6 points on E(F_3) = {(0,1), (0,2), (1,1), (1,2), (2,1), (2,2)} (sum = O),
    # and take G = 4*inf + D_2 where D_2 is a degree-2 place with sum(D_2) != O!
    # What is the basis of L(4*inf + D_2)?
    # Let D_2 be the place x^2 + a*x + b = 0, y = c*x + d (so (c*x+d)^2 = x^3 + 2x + 1 mod (x^2+ax+b)).
    # Then a basis of L(4*inf + D_2) is:
    #   {1, x, y, x^2, (y + c*x + d)/(x^2 + a*x + b), x*(y + c*x + d)/(x^2 + a*x + b)}!
    # Let's check! Pole order of (y + cx + d)/(x^2 + ax + b):
    # At D_2: y = cx + d, so y + cx + d = 2y != 0, simple pole at D_2!
    # At the conjugate -D_2 (where y = -(cx+d)): y + cx + d = 0, cancels the zero of x^2+ax+b!
    # At inf: deg(y) = 3, deg(x^2) = 4, so pole order at inf is 0 (actually zero of order 1)!
    # And for x*(y+cx+d)/(x^2+ax+b): simple pole at D_2, pole order 1 at inf!
    # Let's find an irreducible quadratic x^2 + ax + b over F_3 such that x^3 + 2x + 1 is a square mod (x^2+ax+b)!
    # Over F_3, irreducible quadratics:
    #   1) x^2 + 1: x^3 + 2x + 1 = x(-1) + 2x + 1 = x + 1. Is (x+1) a square mod (x^2+1)?
    #      Check (cx+d)^2 = (d^2 - c^2) + 2cd x. Need 2cd = 1 => cd = 2 => (c,d) in {(1,2),(2,1)},
    #      then d^2 - c^2 = 1 - 1 = 0 != 1. Not a square.
    #   2) x^2 + x + 2: x^3 + 2x + 1 = x(2x+1) + 2x + 1 = 2x^2 + 3x + 1 = 2(2x+1) + 1 = x + 0 = x.
    #      Check (cx+d)^2 = c^2(2x+1) + 2cd x + d^2 = (2c^2 + 2cd)x + (c^2 + d^2).
    #      Try c=1, d=1: (2+2)x + (1+1) = x + 2.
    #      Try c=1, d=2: (2+1)x + (1+1) = 2.
    #      Try c=1, d=0: 2x + 1.
    #   3) x^2 + 2x + 2: x^3 + 2x + 1 = x(x+1) + 2x + 1 = x^2 + 3x + 1 = (x+1) + 1 = x + 2!
    #      Check (cx+d)^2 = c^2(x+1) + 2cd x + d^2 = (c^2 + 2cd)x + (c^2 + d^2).
    #      Try c=1, d=2: (1 + 1)x + (1 + 1) = 2x + 2.
    #      Try c=2, d=2: (1 + 2)x + 2 = 2.
    #      Try c=1, d=1: (1 + 2)x + 2 = 2.
    #      Try c=1, d=0: x + 1.
    #      Wait: none of those gave x+2? Let's check x^3 + 2x + 1 mod (x^2 + 2x + 2):
    #      x^2 = x + 1 (since x^2 + 2x + 2 = 0 => x^2 = -2x - 2 = x + 1).
    #      x^3 = x^2 + x = 2x + 1.
    #      x^3 + 2x + 1 = 4x + 2 = x + 2!
    #      Check (cx+d)^2 = c^2(x+1) + 2cd x + d^2 = (c^2 + 2cd)x + (c^2 + d^2).
    #      Wait: c^2 + d^2 = 2 => c != 0, d != 0 => c^2 = d^2 = 1.
    #      Then c^2 + 2cd = 1 + 2cd. If cd = 1: 1+2 = 0. If cd = 2: 1+4 = 2. Never 1!
    # Let's just use another maximal elliptic curve over F_3 with 7 points:
    #   E': y^2 = x^3 + 2x + 2? Wait: x=0->2(no), x=1->2(no), x=2->8+4+2=14=2(no) -> 1 pt.
    #   E': y^2 = x^3 + x^2 + 2? x=0->2(no), x=1->1(2), x=2->8+4+2=2(no).
    #   E': y^2 = x^3 + 2x^2 + 1? x=0->1(2), x=1->1(2), x=2->8+8+1=17=2(no).
    #   Wait: over F_3, E: y^2 = x^3 + 2x + 1 has N_1 = 7, so N_2 = 3^2 + 1 - (t^2 - 2q)
    #   where t = 4 - 7 = -3! So t^2 - 2q = 9 - 6 = 3, so N_2 = 10 - 3 = 7!
    #   AHA!! E(F_9) has ONLY 7 points, which are the 7 F_3-rational points! So E has NO degree-2 places!
    #   WHAT ABOUT degree-3 places?!
    #   t_3 = t^3 - 3*q*t = -27 - 9*(-3) = 0, so N_3 = 27 + 1 - 0 = 28!
    #   So there are (28 - 7)/3 = 7 degree-3 places!!
    #   AND EVEN SIMPLER: we can just use G = 3*inf + D_3 (degree 6) where D_3 is a degree-3 place!
    #   Wait: for k=6, we can ALSO just use ANY elliptic curve E over F_3 with 6 rational points (N_1 = 6)!
    #   Let's check N_1 = 6: t = 4 - 6 = -2, t^2 - 2q = 4 - 6 = -2, N_2 = 10 - (-2) = 12 => (12-6)/2 = 3 degree-2 places!
    #   Example with N_1 = 6: y^2 = x^3 + x^2 + 1!
    #     x=0: y^2=1 (2 pts: (0,1),(0,2))
    #     x=1: y^2=0 (1 pt: (1,0))
    #     x=2: y^2=8+4+1=13=1 (2 pts: (2,1),(2,2))
    #     plus inf = 6 rational points!!
    #   Wait: for k=6 on y^2 = x^3 + x^2 + 1, let's check degree-2 place x^2 + 1 = 0:
    #     x^3 + x^2 + 1 = -x - 1 + 1 = 2x!
    #     (cx+d)^2 = (d^2-c^2) + 2cd x = 2x => c=1, d=1 => (x+1)^2 = 2x mod (x^2+1)!!
    #   YES!! D_2 = (x^2 + 1 = 0, y = x + 1) IS a degree-2 place on E: y^2 = x^3 + x^2 + 1!!
    #   And the 6 rational points are {(0,1), (0,2), (1,0), (2,1), (2,2), inf}!
    #   WAIT: inf is one of the 6 points, so we just pick G = 3*D_2 (degree 6, completely disjoint from all 6 rational points!)
    #   OR pick G = 2*D_2 + D_2' — wait: check if 3*D_2 ~ sum(6 rational points) on E!
    #   Let's just evaluate the 6 functions of L(G) at all 6 rational points and check rank == 6!
    pts = [(0, 1), (0, 2), (1, 0), (2, 1), (2, 2)]  # 5 affine + inf
    # Let's check functions in L(4*inf + D_2) on E: y^2 = x^3 + x^2 + 1,
    # Wait: if we want inf to be an evaluation point too, G must not contain inf!
    # Take G = 2*D_2 + D_2''? Even easier: shift coordinates by a rational point so inf is NOT in S!
    # Wait: on E: y^2 = x^3 + 2x + 1 (7 rational points!), we have 6 AFFINE rational points:
    #   S = {(0,1), (0,2), (1,1), (1,2), (2,1), (2,2)}!
    # And we have 7 degree-3 places D_3! Take G = 3*inf + D_3 (disjoint from all 6 affine points!).
    # Wait: on E: y^2 = x^3 + 2x + 1, find a degree-3 irreducible poly f(x) = x^3 + ax^2 + bx + c
    # such that x^3 + 2x + 1 is a square mod f(x):
    #   Try f(x) = x^3 + 2x + 2 (irreducible over F_3 since f(0)=2, f(1)=2, f(2)=2):
    #   x^3 + 2x + 1 = (x^3 + 2x + 2) - 1 = -1 = 2 (not a square in F_27 since 2^{(27-1)/2} = 2^{13} = 2).
    #   Try f(x) = x^3 + x^2 + 2 (f(0)=2, f(1)=1, f(2)=2 -> irred!):
    #   x^3 + 2x + 1 = (-x^2 - 2) + 2x + 1 = 2x^2 + 2x + 2 = 2(x^2 + x + 1).
    #   Try f(x) = x^3 + 2x^2 + 1 (f(0)=1, f(1)=1, f(2)=2 -> irred!):
    #   x^3 + 2x + 1 = x^2 + 2x! Wait: try (x+1)^2 = x^2 + 2x + 1.
    #   Try f(x) = x^3 + 2x^2 + 2 (f(0)=2, f(1)=2, f(2)=1 -> irred!):
    #   x^3 + 2x + 1 = x^2 + 2x + 2.
    #   Try f(x) = x^3 + x^2 + x + 2 (f(0)=2, f(1)=2, f(2)=2 -> irred!):
    #   x^3 + 2x + 1 = 2x^2 + x + 2.
    #   Try f(x) = x^3 + 2x^2 + x + 1 (f(0)=1, f(1)=2, f(2)=2 -> irred!):
    #   x^3 + 2x + 1 = x^2 + x!
    #   Wait: let's just check which irreducible cubic f(x) has a square root g(x) of x^3+2x+1 mod f(x) programmatically!
    def poly_mod(a, f):
        a = list(a)
        df = len(f) - 1
        while len(a) > df:
            if a[-1] != 0:
                c = a[-1]
                off = len(a) - 1 - df
                for j in range(df + 1):
                    a[off + j] = (a[off + j] - c * f[j]) % 3
            a.pop()
        while len(a) < df:
            a.append(0)
        return a

    def poly_mul_mod(a, b, f):
        res = [0] * (len(a) + len(b) - 1)
        for i, ca in enumerate(a):
            for j, cb in enumerate(b):
                res[i + j] = (res[i + j] + ca * cb) % 3
        return poly_mod(res, f)

    # Find irreducible cubic f(x) and quadratic g(x) such that g(x)^2 == x^3+2x+1 mod f(x)
    found_d3 = None
    for c0 in (1, 2):
        for c1 in (0, 1, 2):
            for c2 in (0, 1, 2):
                f = [c0, c1, c2, 1]
                # Check irreducible: no roots in F_3
                if any((c0 + c1 * r + c2 * r * r + r**3) % 3 == 0 for r in (0, 1, 2)):
                    continue
                target = poly_mod([1, 2, 0, 1], f)
                for g0 in (0, 1, 2):
                    for g1 in (0, 1, 2):
                        for g2 in (0, 1, 2):
                            g = [g0, g1, g2]
                            if poly_mul_mod(g, g, f) == target:
                                found_d3 = (f, g)
                                break
                        if found_d3:
                            break
                    if found_d3:
                        break
                if found_d3:
                    break
            if found_d3:
                break
        if found_d3:
            break

    assert found_d3 is not None
    f_poly, g_poly = found_d3
    # Basis of L(3*inf + D_3) on E: y^2 = x^3 + 2x + 1 (dim 6!):
    #   b0 = 1
    #   b1 = x
    #   b2 = y
    #   b3 = (y + g(x)) / f(x)
    #   b4 = x * (y + g(x)) / f(x)
    #   b5 = x^2 * (y + g(x)) / f(x)
    # Check pole orders at inf: deg(y)=3, deg(f)=3, deg(x)=2:
    #   b0: 0, b1: 2, b2: 3, b3: 0 (since deg(y)<=3, deg(f)=3), b4: 1? wait:
    #   At inf, v_inf(x) = -2, v_inf(y) = -3, v_inf(f(x)) = -6!
    #   So v_inf((y + g(x)) / f(x)) >= -4 - (-6) = +2 (zero of order >= 2 at inf!)
    #   v_inf(x * (y + g(x)) / f(x)) >= 0!
    #   v_inf(x^2 * (y + g(x)) / f(x)) >= -2!
    #   v_inf(x^3 * (y + g(x)) / f(x)) >= -4 (too big for 3*inf!).
    #   Wait: v_inf(b3) >= 2, v_inf(b4) >= 0, v_inf(b5) >= -2 -> ALL <= 3*inf!
    #   And at D_3 (where y = g(x)): y + g(x) = 2*g(x) != 0, so simple pole at D_3!
    #   At -D_3 (where y = -g(x)): y + g(x) = 0, cancels the simple zero of f(x)!
    #   So b0..b5 are 6 linearly independent functions in L(3*inf + D_3)!

    def eval_poly_f3(p, x):
        acc = 0
        xp = 1
        for c in p:
            acc = (acc + c * xp) % 3
            xp = (xp * x) % 3
        return acc

    def eval_basis_f3(x, y):
        fx = eval_poly_f3(f_poly, x)
        inv_fx = 1 if fx == 1 else 2
        gx = eval_poly_f3(g_poly, x)
        q = ((y + gx) * inv_fx) % 3
        return [1, x % 3, y % 3, q, (x * q) % 3, (x * x * q) % 3]

    affine_pts = [(0, 1), (0, 2), (1, 1), (1, 2), (2, 1), (2, 2)]
    M_eval = [eval_basis_f3(x, y) for (x, y) in affine_pts]
    assert f3_rank(M_eval, 6) == 6, "Evaluation matrix not full rank!"

    # Invert M_eval over F_3 to get Lagrange basis coeffs L_i = sum_j C[i][j] * b_j
    aug = [M_eval[i] + [1 if i == j else 0 for j in range(6)] for i in range(6)]
    for c in range(6):
        piv = next(i for i in range(c, 6) if aug[i][c] != 0)
        aug[c], aug[piv] = aug[piv], aug[c]
        inv = 1 if aug[c][c] == 1 else 2
        aug[c] = [(x * inv) % 3 for x in aug[c]]
        for i in range(6):
            if i != c and aug[i][c] != 0:
                fac = aug[i][c]
                aug[i] = [(aug[i][j] - fac * aug[c][j]) % 3 for j in range(12)]
    # C[i][j] is column i of inverse = row i of M_eval^{-T}?
    # Wait: M_eval[p][j] = b_j(P_p). We want L_q(P_p) = delta_{pq}, where L_q = sum_j C[q][j] b_j.
    # So sum_j M_eval[p][j] C[q][j] = delta_{pq}, i.e., C^T = M_eval^{-1}, so C[q][j] = (M_eval^{-1})[j][q]!
    invM = [row[6:] for row in aug]
    C = [[invM[j][q] for j in range(6)] for q in range(6)]

    # Find a point (X, Y) on E(F_{3^m}) with Y^2 = X^3 + 2X + 1
    def eval_poly_ext(p, X):
        acc = [0] * m
        xp = [1] + [0] * (m - 1)
        for c in p:
            if c:
                acc = gf3_poly_add(acc, gf3_poly_scale(xp, c))
            xp = gf3_poly_mul(xp, X, mod_poly)
        return acc

    def sqrt_ext(A):
        # In F_{3^m}, for m=12: 3^m = 531441 == 1 mod 4. Use Tonelli-Shanks or Legendre check!
        # Simpler: try random X = x + c, check if rhs^{(3^m-1)/2} == 1, and if m is even
        # use Tonelli-Shanks over F_{3^m}!
        q = 3**m
        if all(c == 0 for c in A):
            return A
        if gf3_poly_pow(A, (q - 1) // 2, mod_poly) != [1] + [0] * (m - 1):
            return None
        # Factor q - 1 = Q * 2^S
        Q = q - 1
        S = 0
        while Q % 2 == 0:
            Q //= 2
            S += 1
        # Find quadratic non-residue z
        z = [0, 1] + [0] * (m - 2)  # x is primitive, hence a non-residue!
        assert gf3_poly_pow(z, (q - 1) // 2, mod_poly) != [1] + [0] * (m - 1)
        M_ts = S
        c_ts = gf3_poly_pow(z, Q, mod_poly)
        t_ts = gf3_poly_pow(A, Q, mod_poly)
        R_ts = gf3_poly_pow(A, (Q + 1) // 2, mod_poly)
        one = [1] + [0] * (m - 1)
        while t_ts != one:
            i = 1
            tmp = gf3_poly_mul(t_ts, t_ts, mod_poly)
            while tmp != one:
                tmp = gf3_poly_mul(tmp, tmp, mod_poly)
                i += 1
            b_ts = gf3_poly_pow(c_ts, 1 << (M_ts - i - 1), mod_poly)
            M_ts = i
            c_ts = gf3_poly_mul(b_ts, b_ts, mod_poly)
            t_ts = gf3_poly_mul(t_ts, c_ts, mod_poly)
            R_ts = gf3_poly_mul(R_ts, b_ts, mod_poly)
        assert gf3_poly_mul(R_ts, R_ts, mod_poly) == A
        return R_ts

    # Try X = [c0, 1, 0, ...] + small perturbations until we get a valid (k, m)_3 RMFE
    for trial in range(1, 500):
        X = id_to_vec(trial * 3 + 1, m)
        X3 = gf3_poly_mul(gf3_poly_mul(X, X, mod_poly), X, mod_poly)
        rhs = gf3_poly_add(gf3_poly_add(X3, gf3_poly_scale(X, 2)), [1] + [0] * (m - 1))
        Y = sqrt_ext(rhs)
        if Y is None:
            continue
        fX = eval_poly_ext(f_poly, X)
        if all(c == 0 for c in fX):
            continue
        inv_fX = gf3_poly_inv(fX, mod_poly)
        gX = eval_poly_ext(g_poly, X)
        Q_ext = gf3_poly_mul(gf3_poly_add(Y, gX), inv_fX, mod_poly)
        XQ = gf3_poly_mul(X, Q_ext, mod_poly)
        X2Q = gf3_poly_mul(X, XQ, mod_poly)
        b_ext = [[1] + [0] * (m - 1), X, Y, Q_ext, XQ, X2Q]
        u_vecs = []
        for q_idx in range(k):
            v = [0] * m
            for j in range(6):
                if C[q_idx][j]:
                    v = gf3_poly_add(v, gf3_poly_scale(b_ext[j], C[q_idx][j]))
            u_vecs.append(v)
        # Normalize u_0 = 1
        inv_u0 = gf3_poly_inv(u_vecs[0], mod_poly)
        u_vecs = [gf3_poly_mul(v, inv_u0, mod_poly) for v in u_vecs]
        u_ids = [vec_to_id(v) for v in u_vecs]
        ok, psi = verify_f3_witness(k, m, mod_poly, u_ids, exhaustive_pairs=False)
        if ok:
            return u_ids, psi, (f_poly, g_poly, vec_to_id(X), vec_to_id(Y))
    return None


if __name__ == "__main__":
    # Verify (6, 12)_3 via AG construction!
    # Primitive poly for GF(3^12): x^12 + x + 2 (let's use the exact one from rmfe_f3_exact!)
    # Wait: let's check x^12 + x^2 + 2 or whatever rmfe_f3_exact uses.
    # For m=12, let's find a primitive poly of degree 12 over F_3:
    # Actually let's just test [2, 1, 0, ..., 1] or find one:
    m = 12
    # Quick check of primitive poly from rmfe_f3_exact default:
    # We'll test x^12 + 2x^2 + 2 or x^12 + x^3 + 2x + 2; let's check order of x!
    def is_prim(p):
        q = 3**m - 1
        # prime factors of 3^12 - 1 = 531440 = 2^4 * 5 * 7 * 13 * 73
        for pf in (2, 5, 7, 13, 73):
            if gf3_poly_pow([0, 1] + [0] * (m - 2), q // pf, p) == [1] + [0] * (m - 1):
                return False
        return gf3_poly_pow([0, 1] + [0] * (m - 2), q, p) == [1] + [0] * (m - 1)

    poly12 = None
    for c0 in (1, 2):
        for i in range(1, m):
            for ci in (1, 2):
                p = [0] * (m + 1)
                p[m] = 1; p[0] = c0; p[i] = ci
                if is_prim(p):
                    poly12 = p
                    break
            if poly12:
                break
        if poly12:
            break
    if poly12 is None:
        for c0 in (1, 2):
            for i in range(1, m):
                for j in range(i + 1, m):
                    for ci in (1, 2):
                        for cj in (1, 2):
                            p = [0] * (m + 1)
                            p[m] = 1; p[0] = c0; p[i] = ci; p[j] = cj
                            if is_prim(p):
                                poly12 = p
                                break
                        if poly12: break
                    if poly12: break
                if poly12: break
            if poly12: break

    print("GF(3^12) primitive poly:", poly12)
    res = construct_ag_elliptic_f3(6, 12, poly12)
    assert res is not None
    u_ids, psi, info = res
    print(f"[AG ELLIPTIC] (6, 12)_3 EXISTS! u={u_ids} (verified exact basis + psi)")
