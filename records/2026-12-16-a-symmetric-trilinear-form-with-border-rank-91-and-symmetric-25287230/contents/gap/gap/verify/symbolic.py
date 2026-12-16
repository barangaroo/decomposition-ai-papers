"""Independent polynomial construction for both branches of the scalar test."""
if not __debug__:
    raise RuntimeError("Verification requires assertions.")

from rebuild import basis, combinations, core, fl, nm, np, null, p, product, rref


def variables(n):
    return fl.nmod_mpoly_ctx.get(tuple('x'+str(i) for i in range(n)), p).gens()


def flat(f):
    for v, c in f.terms():
        yield tuple(i for i, k in enumerate(v) for _ in range(int(k))), int(c)


def to_matrix(eqs, columns):
    loc = {t:i for i, t in enumerate(columns)}
    H = np.zeros((len(eqs), len(loc)), dtype=np.int64)
    for i, f in enumerate(eqs):
        for t, c in flat(f):
            H[i, loc[t]] = c
    return H


def defect(A, v, P, s, h, Q):
    n = len(A)-1
    pairs = list(combinations(range(n), 2))

    def T(i, j, k, l):
        # Evaluate the pairing on (e_i e_j, e_k e_l) before exchanging j,l.
        data = 0
        for a in range(n):
            u, b, m = P[a], A[a], v[a]
            data += (s[a]*b[i][j]*b[k][l]-(u[i]*m[j]+u[j]*m[i])*b[k][l]-
                     (u[k]*m[l]+u[l]*m[k])*b[i][j])
        return h*data-Q[i][j]*Q[k][l]

    return [[T(i, k, j, l)-T(i, l, j, k) for k, l in pairs] for i, j in pairs]


def scalar(A, v, s, P, kappa):
    """Direct evaluation of E_a(e_i,e_j) minus E_ref(e_i,e_j), lambda=0."""
    def entry(a, i, j):
        c = P[a][i]*P[a][j]+kappa[a]*s[a]**2*v[a][i]*v[a][j]
        for d in range(4):
            c -= P[a][d]*(P[d][i]*v[d][j]+P[d][j]*v[d][i]-s[d]*A[d][i][j])
        return c
    return [[[entry(a, i, j)-entry(4, i, j) for j in range(4)]
             for i in range(4)] for a in range(4)]


def finite_equations():
    A, v, kappa, *_ = core()
    # h is first, followed by s, all p entries column by column, then Ps.
    x = variables(25)
    h = x[0]
    s = list(x[1:5])+[h-sum(x[1:5])]
    P = [[x[5+j*4+i] for j in range(4)] for i in range(4)]+[[h*0]*4]
    u = x[21:]
    Q = [[P[i][j]+P[j][i]-sum(s[k]*A[k][i][j] for k in range(4))
          for j in range(4)] for i in range(4)]
    T = defect(A, v, P, s, h, Q)
    E = scalar(A, v, s, P, kappa)
    equations = [sum(P[i][j]*s[j] for j in range(4))-u[i]*h for i in range(4)]
    equations.extend(T[i][j] for i, j in basis(6, 2))
    equations.extend(E[a][i][j]+u[a]*Q[i][j] for a in range(4) for i, j in basis(4, 2))
    return equations, s, h


def tangent_equations(infinity=False):
    A, v, kappa, _, _, T = core()
    x = variables(7)
    t, u, b = x[0], x[5], x[6]
    s = list(x[1:5])+[-sum(x[1:5])]
    L = [sum(T[i][j]*t**j for j in range(4)) for i in range(4)]
    g = [f.derivative(0) for f in L]
    if infinity:
        L, g = [[(0*t+r[j]) for r in T] for j in (3, 2)]
    P = [[505*(sum(s[a]*A[a][i][j] for a in range(4))+
               u*(L[i]*g[j]-L[j]*g[i])+b*L[i]*L[j])
          for j in range(4)] for i in range(4)]+[[0*t]*4]
    E = scalar(A, v, s, P, kappa)
    R = [sum(P[i][j]*s[j] for j in range(4)) for i in range(4)]
    for a, j in product(range(4), repeat=2):
        for i, k in combinations(range(4), 2):
            R.append(E[a][i][j]*L[k]-E[a][k][j]*L[i])
    return R, x


def tangent():
    # Row-span membership with the t exponent in the same monomial as
    # the unknowns. Form the actual polynomial products.
    H, x = tangent_equations()
    w = [0, 0, 0, 0, 0, 4, 6]

    def room(t):
        return 3+sum(w[j+1] for j in t)

    columns = [tuple([0]*j+[i+1 for i in t]) for t in basis(6, 4)
               for j in range(room(t)+1)]
    loc = {t:i for i, t in enumerate(columns)}
    W = np.zeros((9352, len(loc)), dtype=np.int64)
    count = 0
    for j, f in enumerate(H):
        pieces = list(flat(f))
        for a in basis(6, 2):
            for d in range(room(a)+1-(3 if j >= 4 else 0)):
                mult = tuple([0]*d+[i+1 for i in a])
                for t, c in pieces:
                    W[count, loc[tuple(sorted(t+mult))]] = c
                count += 1
    assert count == 9352
    required = np.eye(len(loc), dtype=np.int64)[[loc[(i,)*4] for i in range(1, 6)]]
    assert nm(W).rank() == nm(np.vstack((W, required))).rank() == 1308
    g = None
    for f in H:
        v = f.subs({1:0, 2:0, 3:0, 4:0, 5:0, 6:1})
        if v:
            g = v if g is None else g.gcd(v)
    assert g.total_degree() == 5 and all(not g.subs({0:j}) for j in range(1, 6))
    H, x = tangent_equations(True)
    R = [r*x[i+1]*x[j+1] for r in H for i, j in basis(6, 2)]
    V = to_matrix(R, [tuple(i+1 for i in t) for t in basis(6, 4)])
    assert nm(V).rank() == 125
    A, v, _, s, y, T = core()
    at = dict(enumerate([0]+s[:4]+[0, p-3]))
    assert all(not r.subs(at) for r in H)
    assert sum(s) % p == 0 and sum(s[j]*T[j][-1] for j in range(4)) % p == 1
    for i, j in product(range(4), repeat=2):
        dif = 2*(y[i][j]-y[4][j])
        assert (dif+3*T[i][-1]*T[j][-1]-sum(A[k][i][j]*s[k] for k in range(4))) % p == 0
    print("Independent symbolic tangent test, ranks 1308 and 125.", flush=True)


if __name__ == "__main__":
    tangent()
