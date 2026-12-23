"""Independent implementations by projections on two slices.

This code computes dual vectors by recursive orthogonalization. It never
forms a normal matrix. It also differentiates the residual of the original
tensor entry by entry, independently of the two-slice formulas.
"""

from fractions import Fraction as Q

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")


def inner(a, b):
    return sum((x * y for x, y in zip(a, b)), Q(0))


def times(v, c):
    return [c * x for x in v]


def sub(v, w):
    return [x - y for x, y in zip(v, w)]


def duals(cols):
    out = []
    for i, v in enumerate(cols):
        rem = list(v)
        weights = [inner(v, d) for d in out]
        for u, w in zip(cols[:i], weights):
            rem = sub(rem, times(u, w))
        den = inner(v, rem)
        if not den:
            raise ValueError("dependent design")
        new = times(rem, 1 / den)
        out = [sub(d, times(new, w)) for d, w in zip(out, weights)] + [new]
    assert all(inner(v, u) == int(i == j) for i, v in enumerate(cols) for j, u in enumerate(out))
    return out


def apply(data, dual_vectors):
    return [[inner(row, d) for row in data] for d in dual_vectors]


def exact_fit(data, basis):
    out = apply(data, duals(basis))
    for row, coefs in zip(data, zip(*out)):
        assert all(inner(c, coefs) == value for c, value in zip(zip(*basis), row))
    return out


def four(tensor, r, frames, reverse=False):
    n = len(tensor)
    m = 2 * r - 1
    b, a = m + 4, m + 2
    nodes = [Q(i, m + 1) for i in range(1, m + 1)]
    omega = duals(frames.second)
    gamma, eta = duals([frames.g, frames.h])

    def scaled(cols, w):
        return [times(c, w) for c in cols]

    def slice_at(z):
        return [[sum(z[k] * tensor[k][i][j] for k in range(n))
                 for j in range(n)] for i in range(n)]

    def trans(mat):
        return list(zip(*mat))

    def marked(data, one, two, cols, extra=0, flip=False):
        parameters = nodes[::-1] if flip else nodes
        left, right, marks = [], [], []
        for i, t in enumerate(parameters):
            basis = [cols[i]]
            for u, v in zip(one[1:], two[1:]):
                basis.append([x + t * (y - x) for x, y in zip(u, v)])
            solution = exact_fit(data, basis)
            marks.append(times(solution[0], Q(1, m + extra)))
            left.append(scaled(solution[1:], (1 - t) / (m + extra)))
            right.append(scaled(solution[1:], t / (m + extra)))

        def collect(all_terms):
            return [[Q(0)] * n] + [[sum(x) for x in zip(*cols)] for cols in zip(*all_terms)]

        return collect(left), collect(right), marks

    # First update by direct projection onto the initial second and third spaces.
    g, h = slice_at(gamma), slice_at(eta)
    diff = [sub(u, v) for u, v in zip(h, g)]
    u = scaled(apply(h, omega), Q(1, b))
    v = scaled(apply(diff, omega), Q(1, b))
    f = [u[0]] + scaled(u[1:], Q(1) + Q(m, 2))
    k = scaled(apply(g, omega), Q(1, b))
    j = scaled(k, m + 3)
    marks = [u[0]] * m
    first = u + v + f + f + j + k + marks

    # Second update by exact expansion of matrix slices in each selected basis.
    yu, yv, ym = marked(trans(h), u, v, marks, 2)
    yr = scaled(exact_fit(trans(h), f), Q(1, a))
    ys = scaled(exact_fit(trans(diff), f), Q(1, a))
    yj = scaled(exact_fit(trans(g), j), Q(m + 1, a))
    yk = scaled(exact_fit(trans(g), k), Q(1, a))
    second = yu + yv + yr + ys + yj + yk + ym

    # Third update, then exact expansion in the paired products.
    xr, xs, xm = marked(h, yr, ys, ym, flip=reverse)
    xj = exact_fit(g, yj)
    zeros = [[Q(0)] * n] * r
    third = zeros + zeros + xr + xs + xj + zeros + xm
    basis = [[a * b for a in x for b in y] for x, y in zip(xm, ym)]
    data = [[value for row in s for value in row] for s in tensor]
    last = zeros * 6 + exact_fit(data, basis)
    return first, second, third, last


def residual(tensor, factors):
    x, y, z = factors
    n = len(tensor)
    assert len(x) == len(y) == len(z) > 0
    assert all(len(col) == n for block in factors for col in block)
    assert all(isinstance(v, (int, Q)) for block in factors for col in block for v in col)
    out = [[list(row) for row in s] for s in tensor]
    for u, v, w in zip(x, y, z):
        for k, c in enumerate(w):
            if c:
                for j, b in enumerate(v):
                    if b:
                        for i, a in enumerate(u):
                            out[k][i][j] -= (c * b) * a
    return out


def squared_error(res):
    return sum(v * v for s in res for row in s for v in row)


def stationary(tensor, factors, mode):
    """All partial derivatives in the selected mode vanish."""
    res = residual(tensor, factors)
    n = len(tensor)
    for x, y, z in zip(*factors):
        grad = [Q(0)] * n
        for k, s in enumerate(res):
            for i, row in enumerate(s):
                for j, entry in enumerate(row):
                    if entry:
                        if mode == 0:
                            grad[i] += entry * y[j] * z[k]
                        elif mode == 1:
                            grad[j] += entry * x[i] * z[k]
                        else:
                            grad[k] += entry * x[i] * y[j]
        assert not any(grad), (mode, "nonzero gradient")
    return squared_error(res)


def plain(tensor, r, frames):
    """Reconstruct the longer schedule in two physical slice coordinates.

    Balanced, ordinary and marked coefficients are computed directly.
    This routine never reads the list data from the tested implementation.
    """
    n = len(tensor)
    nodes = [Q(i, 2*r) for i in range(1, 2*r)]
    gamma, eta = duals([frames.g, frames.h])

    def slice_at(z):
        return [[sum(z[k] * tensor[k][i][j] for k in range(n))
                 for j in range(n)] for i in range(n)]

    def scale(cols, c):
        return [times(v, c) for v in cols]

    def tilt(h, g, t):
        return [sub(u, times(v, t)) for u, v in zip(h, g)]

    def outer(x, y):
        return [times(y, v) for v in x]

    g0, h0 = slice_at(gamma), slice_at(eta)
    half = Q(1, 2)
    middle = tilt(h0, g0, half)
    omega = duals(frames.second)
    xp = scale(apply(middle, omega), half)
    weights = [Q(1, 2*r+1)] + [half]*(r-1)
    xj = [times(v, w) for v, w in zip(apply(g0, omega), weights)]
    x = xp*2 + xj*2 + [xj[0]]*len(nodes)
    yp = scale(exact_fit(list(zip(*middle)), xp), half)
    yj = [times(v, w) for v, w in zip(exact_fit(list(zip(*g0)), xj), weights)]
    y = yp*2 + yj*2 + [yj[0]]*len(nodes)
    history = [x, y]

    def update(mode, t, s, mark=None, initial=False):
        fixed = x if mode else y
        old = y if mode else x
        g, h = g0, h0
        marks = list(old[4*r:])
        for i, node in enumerate(nodes):
            if initial or i == mark:
                marks[i] = [Q(0)]*n
                continue
            term = outer(x[4*r+i], y[4*r+i])
            g = tilt(g, term, 1)
            h = tilt(h, term, node)
        if mode:
            g, h = list(zip(*g)), list(zip(*h))
        p, q, j, k = (fixed[l*r:(l+1)*r] for l in range(4))
        out = (scale(exact_fit(tilt(h, g, t), p), half)
               + scale(exact_fit(tilt(h, g, s), q), half)
               + scale(exact_fit(g, j), 1 - (t+s)*half)
               + scale(exact_fit(g, k), (t+s)*half))
        if mark is not None:
            assert t == s == nodes[mark]
            out = scale(out, Q(3, 4))
            w = fixed[4*r+mark]
            sol = exact_fit(h, [w] + (q if mode else p)[1:])
            new = times(sol[0], 1/t)
            marks[mark] = times(new, Q(1, 4))
            other = exact_fit(tilt(g, outer(new, w), 1), j)
            for pos, block in ((mode*r+1, sol[1:]), (2*r, other)):
                for l, col in enumerate(block, pos):
                    out[l] = sub(out[l], times(col, Q(-1, 4)))
        history.append(out + marks)
        return history[-1]

    x = update(0, half, half, initial=True)
    s = half
    for i, t in enumerate(nodes):
        y = update(1, t, s)
        x = update(0, t, t, i)
        y = update(1, t, t, i)
        if i != len(nodes) - 1:
            x = update(0, t, t)
        s = t
    basis = [[a*b for a in u for b in v] for u, v in zip(x[4*r:], y[4*r:])]
    data = [[entry for row in plane for entry in row] for plane in tensor]
    history.append([[Q(0)] * n] * (4*r) + exact_fit(data, basis))
    return history
