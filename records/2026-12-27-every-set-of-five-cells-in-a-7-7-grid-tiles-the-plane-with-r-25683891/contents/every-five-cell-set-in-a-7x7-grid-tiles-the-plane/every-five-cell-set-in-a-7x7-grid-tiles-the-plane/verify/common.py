"""Shared definitions for check.py and stress.py: the eight motions, shapes, the certificate file."""
from math import gcd
from pathlib import Path

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

N = 7          # side of the grid
K = 5          # cells per shape
CERT = Path(__file__).resolve().parent / "tilings.txt"


def motion(p, e):
    """R_e(x, y): swap the coordinates if e >= 4, then negate the first if e is odd
    and the second if e mod 4 >= 2."""
    assert 0 <= e < 8
    x, y = p
    if e & 4:
        x, y = y, x
    if e & 1:
        x = -x
    if e & 2:
        y = -y
    return (x, y)


def normalize(cells):
    """Translate so that both coordinate minima are zero; return the sorted tuple."""
    u = min(x for x, _ in cells)
    v = min(y for _, y in cells)
    return tuple(sorted((x - u, y - v) for x, y in cells))


def reduce_shape(X):
    """Return (d, H?, Y) with X = z + M Y, M = d I or d H, H = [[1,1],[1,-1]] (Section 3)."""
    x0, y0 = X[0]
    d = 0
    for x, y in X:
        d = gcd(d, x - x0, y - y0)
    assert d > 0
    Z = [((x - x0) // d, (y - y0) // d) for x, y in X]
    assert all(d * a + x0 == x and d * b + y0 == y for (a, b), (x, y) in zip(Z, X))
    half = all((a + b) % 2 == 0 for a, b in Z)
    if half:
        Z = [((a + b) // 2, (a - b) // 2) for a, b in Z]
    return d, half, normalize(Z)


def lift(p, d, half):
    """Apply M = d I or d H to a point."""
    x, y = p
    return (d * (x + y), d * (x - y)) if half else (d * x, d * y)


def read_certificate(path=CERT):
    """Parse tilings.txt into a list of (X, (a, b, c), [(e, u, v), ...])."""
    rows = []
    for line in path.read_text(encoding="ascii").splitlines():
        if line.startswith("#"):
            continue
        cells, lat, copies = (f.split() for f in line.split("|"))
        X = tuple(tuple(int(t) for t in c.split(",")) for c in cells)
        a, b, c = (int(t) for t in lat)
        cps = []
        for cp in copies:
            e, uv = cp.split("@")
            u, v = uv.split(",")
            cps.append((int(e), int(u), int(v)))
        rows.append((X, (a, b, c), cps))
    return rows


def lattice_tag(p, a, b, c):
    """Two points have equal tags iff their difference lies in L = <(a,0),(b,c)> (Lemma 2)."""
    x, y = p
    return (y % c, (c * x - b * y) % (a * c))


def check_row(X, abc, copies):
    """Assert the criterion of Lemma 2 for the reduced shape of X. Return m."""
    a, b, c = abc
    m = a * c
    assert a >= 1 and c >= 1 and 0 <= b < a, abc
    assert m % K == 0 and len(copies) == m // K, (abc, len(copies))
    d, half, Y = reduce_shape(X)
    # X is a translate of M Y.
    assert normalize([lift(p, d, half) for p in Y]) == normalize(X)
    tags = set()
    for e, u, v in copies:
        assert 0 <= e < 8
        for p in Y:
            q = motion(p, e)
            tags.add(lattice_tag((q[0] + u, q[1] + v), a, b, c))
    assert len(tags) == m, (X, abc, "two cell occurrences share a coset")
    return m
