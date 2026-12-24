"""Supplementary exact checks for the paper. Run with Python 3 and SymPy.

All parameters are symbolic unless a concrete rational construction is tested.
No case-completeness or rank lower-bound decision is delegated to this file.
"""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

from sympy import Matrix, diag, symbols, eye, zeros, expand, cancel, Rational, diff, sympify


def identical(lhs, rhs):
    assert lhs.shape == rhs.shape
    assert all(cancel(entry) == 0 for entry in (lhs - rhs)), (lhs, rhs)


def exterior():
    a, b = [symbols(letter + "0:4") for letter in "ab"]
    m = [a[0]*b[0]]
    for i in (1, 2):
        m.extend((a[0] + s*a[i])*(b[0] + s*b[i]) for s in (1, -1))
    m.extend([a[0]*b[3], a[3]*b[0], (a[1]+a[2])*(b[1]-b[2])])
    output = Matrix([m[0], (m[1]-m[2])/2, (m[3]-m[4])/2,
                     m[5]+m[6]+(m[1]+m[2]-m[3]-m[4])/2-m[7]])
    target = Matrix([a[0]*b[0], a[0]*b[1]+a[1]*b[0], a[0]*b[2]+a[2]*b[0],
                     a[0]*b[3]+a[3]*b[0]+a[1]*b[2]-a[2]*b[1]])
    identical(output, target)
    left = target.jacobian(b)
    i, j, p, q = symbols("i j p q")
    g = left.subs(dict(zip(a, [1, i, 0, j])))
    h = left.subs(dict(zip(a, [0, p, 1, q])))
    z = left.subs(dict(zip(a, [0, p, 1, q-i])))
    identical(g * z, h)
    assert g.det() == 1
    identical(z**2, zeros(4))
    assert z.extract([2, 3], [0, 1]).det() == -1
    assert z[:2, :].rank() <= 1
    identical(z[:, 2], -p*z[:, 1])
    identical(z[:, 3], zeros(4, 1))
    print("Exterior multiplication and both substitution parameters in each slice checked")


def bordered():
    # Lemma 9. Cofactors on the lower three rows and columns of (2).
    a, b, c, h = symbols("a b c h")
    H = Matrix(2, 2, symbols("p:4"))
    q, r, z, w = (Matrix(symbols(letter + ":2")) for letter in "qrzw")
    G = H.row_join(q).col_join(r.T.row_join(Matrix([[h]])))
    X = Matrix([[a]]).row_join(z.T).row_join(Matrix([[b]])).col_join(
        w.col_join(Matrix([[c]])).row_join(G))
    F = X.det(method="berkowitz").expand()
    D = h*H - q*r.T
    identical(G.adjugate()[:2, :2], D.adjugate())
    identical(Matrix(2, 2, lambda i,j: diff(F, z[i], w[j])), -D.adjugate())
    rem = dict.fromkeys([*z, *w], 0)
    identical(Matrix([diff(F, v).subs(rem) for v in z]), c*H.adjugate()*q)
    identical(Matrix([[diff(F, v).subs(rem) for v in w]]), b*r.T*H.adjugate())
    assert expand(F.subs(rem) - a*G.det() + b*c*H.det()) == 0
    assert all(diff(F, v, v) == 0 for v in [*z, *w])
    print("Bordered determinant and its constant, linear and mixed coefficients checked")


def companion():
    # The two free entries in Lemma 11 and the nonzero quadratic discriminant term.
    P = Matrix(2, 2, symbols("p:4"))
    q, m, r, w = (Matrix(symbols(letter + ":2")) for letter in "qmrw")
    v = symbols("v")
    D = q*r.T + v*m*w.T - P
    assert expand(D.trace()**2-4*D.det()).coeff(v, 2) == expand(w.dot(m)**2)
    Y = P.row_join(q).row_join(zeros(2, 1)).col_join(
        r.T.row_join(Matrix([[1, 0]]))).col_join(w.T.row_join(zeros(1, 2)))
    factors = q.row_join(v*m).col_join(eye(2))
    rows = r.T.col_join(w.T).row_join(Matrix([[1, 0], [0, 0]]))
    identical(Y + diag(D, zeros(2)), factors * rows)
    print("Two-slice companion and discriminant coefficient checked")


def normal_form():
    # Coefficient comparison, scaling, and nilpotence are formal identities.
    u, v, x, t, m, c, k, d = symbols("u v x t m c k d")
    N = Matrix([[0, 1], [0, 0]])
    P = m*k*(u+c*v)*diag(1, -1) + m*k**2*t*N.T
    Q = u*eye(2) + v*N
    R = m*c**2*v*eye(2) + m*(u+2*c*v)*N
    D = t*P - Q*R + (Q*R).trace()*eye(2)/2
    y = Matrix([u+c*v, k*t])
    identical(D, -m*y*Matrix([[-k*t, u+c*v]]))
    identical(D**2, zeros(2))
    U = eye(2) - d/k*N
    displaced = -m*Matrix([u+c*v+d*t, k*t])*Matrix([[-k*t, u+c*v+d*t]])
    identical(U*displaced*U.inv(), D)
    W = (x*eye(2)+P).row_join(Q).col_join(R.row_join(t*eye(2)))
    assert expand(W.det(method="berkowitz") - (x*t-m*c**2*u*v)**2) == 0
    left = diag(c/k, 1/k, 1, 1/c)
    right = diag(1/(k*m), c/(k*m), 1, c)
    identical(left * W * right, last_matrix(c*x/(k**2*m), c*u/k, c**2*v/k, t))
    print("Nilpotent identity, shear, determinant and final normalization checked")


def last_matrix(x, u, v, t):
    return Matrix([[x+u+v, 0, u, v], [t, x-u-v, 0, u],
                   [v, u+2*v, t, 0], [0, v, 0, t]])


def six_rows(u, v, t):
    # The entries of the table for 24H.
    return [
        (-3*(u+2*v+2*t), [0, 1, -2, -1], [1, 2, 2, -3]),
        (3*(u-2*v+2*t), [0, 2, -1, -1], [5, 2, -2, 5]),
        (3*(3*u+2*v-2*t), [0, 1, 1, 0], [1, 2, -2, 1]),
        (-8*(u+v+3*t), [0, 1, -1, -1], [1, 0, -1, 3]),
        (3*v, [2, 5, -2, -3], [5, 0, -1, 4]),
        (-(4*u+v), [6, 7, 2, -1], [1, 0, -1, 0]),
    ]


def check_table(table, x, u, v, t):
    total = diag(x+2*u, x-2*u, 0, 0)
    assert len(table) == 6
    for f, b, c in table:
        assert len(b) == len(c) == 4 and any(b) and any(c)
        assert all(sympify(z).is_Rational is True for col in (b, c) for z in col), "constant rational vectors required"
        poly = sympify(f).as_poly(x, u, v, t)
        assert poly is not None and poly.total_degree() == 1, "degree-one polynomial required"
        assert poly.is_homogeneous and all(q.is_Rational is True for q in poly.coeffs()), "rational homogeneous form required"
        total += Rational(1, 24) * f * Matrix(b) * Matrix(c).T
    identical(total, last_matrix(x, u, v, t))


def split():
    x, u, v, t, s, l = symbols("x u v t s l")
    check_table(six_rows(u, v, t), x, u, v, t)
    H = last_matrix(x, u, v, t) - diag(x+2*u, x-2*u, 0, 0)
    B = Matrix([[-3, 2, 2, 0], [-1, 1, 0, 1], [1, 0, 0, 0], [0, 1, -1, 3]]).T
    assert B.det() == -2
    roots = (4*s*(l+2*s)*(l+4*s), -l*(s-l)*(l+3*s))
    nulls = (Matrix([-1, 1, 1, 1]), Matrix([0, 1, 0, 0]))
    expected = (Matrix([[l+4*s, 2*s, 0], [-l-3*s, 0, 2*s], [l+2*s, -l-3*s, l]]),
                Matrix([[-s, s-l, l], [s, 0, -l], [l, s, 3*l]]))
    for i in range(2):
        row = (s*B[:, 2*i] + l*B[:, 2*i+1]).T * H
        assert expand((row * nulls[i])[0]) == 0 and nulls[i][i] != 0
        pencil = row.T.jacobian([u, v, t])
        pencil.row_del(i)
        identical(pencil, expected[i])
        assert expand(pencil.det() - roots[i]) == 0
        assert pencil.det().as_poly(s, l).is_sqf
    print("Eight rational terms and the two squarefree cubic pencils checked")


if __name__ == "__main__":
    exterior()
    bordered()
    companion()
    normal_form()
    split()
