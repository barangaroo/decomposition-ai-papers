"""The small core, in coordinates v_1,...,v_n, and its two scalar tests."""

if not __debug__:
    raise RuntimeError("Verification requires assertions.")

from matrices import P, exterior, inverse, mon, np
from data import core_data

HALF = (P+1)//2


def transform(A, S):
    return np.einsum('ijk,ia,jb,kc->abc', A, S, S, S, optimize=True) % P


def base(delete=None):
    A, v, kappa, s0, y = core_data()
    if delete is not None:
        # Polynomial multiplication by t-a_i in increasing powers of t.
        H = np.eye(4, 3, k=-1, dtype=np.int64)-(delete+1)*np.eye(4, 3, dtype=np.int64)
        assert not np.any(v[delete] @ H % P)
        v = np.delete(v, delete, axis=0) @ H % P
        A = transform(A, H)
    n = len(A)
    S = inverse(v[:n])
    V = v @ S % P
    assert np.array_equal(V[:-1], np.eye(n, dtype=np.int64))
    assert (V[-1] == P-1).all()
    A = transform(A, S)
    Ai = np.concatenate([A, np.zeros((1, n, n), dtype=np.int64)])
    if delete is not None:
        return Ai, V
    return Ai, V, kappa, s0, y @ S % P, S


def compound(T):
    """Exchanges giving the two by two minors when T is a square."""
    i, j = np.array(exterior(T.shape[0], 2)).T
    a, b, c, d = i[:, None], j[:, None], i[None], j[None]
    return (T[a, c, b, d]-T[a, d, b, c]) % P


def square(R):
    return np.einsum("ij,kl->ijkl", R, R) % P


def mixed(A, B):
    return (np.einsum("ij,kl->ijkl", A, B)+np.einsum("ij,kl->ijkl", B, A)) % P


def skewpart(Ai, v, p):
    return sum(mixed(A, np.outer(a, b)+np.outer(b, a))
               for a, b, A in zip(v, p, Ai)) % P


def skewcolumns(Ai, v):
    n = v.shape[-1]
    skew = []
    for i, j in exterior(n, 2):
        R = np.zeros((n+1, n), dtype=np.int64)
        R[i, j], R[j, i] = 1, -1
        skew.append(compound(skewpart(Ai, v, R)))
    return np.array(skew)


def drift(Ai, v, kappa, s, p):
    """D_i at lambda=0 and E_i-E_5. A full row for i=5 is included in p."""
    assert not p[-1].any()
    M = p[:, :, None]*v[:, None, :]+v[:, :, None]*p[:, None, :]
    D = (M-s[:, None, None]*Ai) % P
    E = (p[:, :, None]*p[:, None, :]+
         ((kappa*s*s % P)[:, None, None]*v[:, :, None]*v[:, None, :])-
         np.einsum("ij,jkl->ikl", p, D[:-1])) % P
    return (E[:-1]-E[-1]) % P


def quad_coeffs(fun, n):
    """Coefficient array of a vector of homogeneous quadrics."""
    eye = np.eye(n, dtype=np.int64)
    f = [fun(x) for x in eye]
    return np.column_stack([f[i] if i == j else fun(eye[i]+eye[j])-f[i]-f[j]
                            for i, j in mon(n, 2)]) % P


def curve(t, S):
    if t is None:
        return S[-1], S[-2]
    return (np.array([1, t, t**2, t**3]) @ S % P,
            np.array([0, 1, 2*t, 3*t*t]) @ S % P)
