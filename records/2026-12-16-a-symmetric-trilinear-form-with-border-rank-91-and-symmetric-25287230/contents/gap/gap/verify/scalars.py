"""Homogeneous scalar tests on the parameter line, including infinity."""
if not __debug__:
    raise RuntimeError("Verification requires assertions.")

from flint import nmod_poly
from matrices import P, exterior, kernel, mon, np
from curve import interpolate
from shared import HALF, base, curve, drift, quad_coeffs

WEIGHT = (0, 0, 0, 0, 4, 6)
EXTRA = (0,)*4+(3,)*96


def wt(t):
    return sum(WEIGHT[j] for j in t)


def equations(t, data):
    Ai, v, kappa, _, _, S = data
    l, g = curve(t, S)
    B = np.outer(l, g)-np.outer(g, l)
    i, j = np.array(exterior(4, 2)).T

    def value(x):
        s = v @ x[:4] % P
        p = Ai @ x[:4]
        p[:4] += x[4]*B+x[5]*np.outer(l, l)
        p = p*HALF % P
        E = drift(Ai, v, kappa, s, p)
        U = l[None, i, None]*E[:, j]-l[None, j, None]*E[:, i]
        return np.concatenate([p[:4] @ s[:4], U.ravel()]) % P

    return quad_coeffs(value, 6)


def coefficients(data):
    M = np.array([equations(t, data) for t in range(16)])
    E = interpolate(M)
    assert E.shape == (16, 100, 21)
    for i, h in enumerate(EXTRA):
        for j, t in enumerate(mon(6, 2)):
            assert not E[wt(t)+h+1:, i, j].any()
    return E


def finite(E):
    pairs = mon(6, 2)
    columns = [(t, j) for t in mon(6, 4) for j in range(4+wt(t))]
    rows = [(t, i, h) for t in pairs for i, d in enumerate(EXTRA)
            for h in range(4+wt(t)-d)]
    loc = {t:i for i, t in enumerate(columns)}
    H = np.zeros((len(rows), len(columns)), dtype=np.int64)
    nonzero = [[(j, pairs[k], E[j, i, k]) for j, k in zip(*np.nonzero(E[:, i]))]
               for i in range(len(EXTRA))]
    for a, (t, i, h) in enumerate(rows):
        for j, u, c in nonzero[i]:
            H[a, loc[(tuple(sorted(t+u)), h+j)]] = c
    assert H.shape == (9352, 1344)
    Z = kernel(H)
    assert Z.shape == (1344, 36)
    for i in range(5):
        assert not Z[loc[((i,)*4, 0)]].any()
    # With only b nonzero, the b^2 coefficients must all vanish.
    G = nmod_poly([], P)
    for col in E[:, :, -1].T:
        G = G.gcd(nmod_poly(col.tolist(), P))
    f = nmod_poly([1], P)
    for a in range(1, 6):
        f *= nmod_poly([-a, 1], P)
    assert G == f


def infinity(data):
    M = equations(None, data)
    pairs = mon(6, 2)
    loc = {t:i for i, t in enumerate(mon(6, 4))}
    H = np.zeros((len(pairs), len(M), len(loc)), dtype=np.int64)
    for j, t in enumerate(pairs):
        H[j][:, [loc[tuple(sorted(t+u))] for u in pairs]] = M
    Z = kernel(H.reshape(-1, len(loc)))
    assert Z.shape == (126, 1)
    s0 = data[3]
    f = np.concatenate((s0[:4], [0, P-3]))
    assert f[0] and not (M @ np.array([f[i]*f[j] for i, j in pairs]) % P).any()
    assert np.any(Z)
    X = np.array([f[i]*f[j]*f[k]*f[l] for i, j, k, l in loc]) % P
    assert not ((Z[:, 0]*X[0]-X*Z[0, 0]) % P).any()


def check():
    data = base()
    finite(coefficients(data))
    infinity(data)
    print("Tangent scalars: nullities 36 and 1. Five finite labels and the original direction.",
          flush=True)


if __name__ == "__main__":
    check()
