"""Independent checks using symmetric tensors in ordered entries, with no factorials."""
from fractions import Fraction as F
from itertools import combinations_with_replacement as multisets
from itertools import product
from math import prod
from pathlib import Path
import subprocess
import sys

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

import check


def lin(*terms):
    out = {}
    for c, v in terms:
        for i, a in v.items():
            out[i] = out.get(i, 0) + c * a
    return {i: a for i, a in out.items() if a}


def unit(i):
    return {i: 1}


def power(z, d=3):
    return {k: prod(z[i] for i in k) for k in multisets(sorted(z), d)}


def place(x, y, z):
    """Sum over three placements with y,z symmetrized inside the pair."""
    out = {}
    for i, j, k in product(x, y, z):
        key = tuple(sorted((i, j, k)))
        # 3 times full symmetrization has coefficient 3, 1 or 1/2
        # for a specified ordered index of type iii, iij or ijk.
        c = (0, 3, 1, F(1, 2))[len(set(key))]
        out[key] = out.get(key, 0) + c * x[i] * y[j] * z[k]
    return {k: v for k, v in out.items() if v}


def residue(x, p):
    if not p:
        return F(x)
    return x.numerator * pow(x.denominator, -1, p) % p


def echelon(rows, p=0, start=None):
    """Rational or prime-field sparse elimination. Never change the original rows."""
    result = dict(start or {})
    for v in rows:
        r = {j: residue(a, p) for j, a in v.items() if residue(a, p)}
        while r:
            k = min(r)
            if k not in result:
                t = pow(r[k], -1, p) if p else 1 / r[k]
                result[k] = {j: residue(a * t, p) for j, a in r.items()}
                break
            pivot = r[k]
            for j, a in result[k].items():
                b = residue(r.get(j, 0) - a * pivot, p)
                if b:
                    r[j] = b
                elif j in r:
                    del r[j]
    return result


def grids():
    # Invert the two coordinate triples of G for the fourfold grid vectors.
    out = []
    for t in range(2):
        for i, j in product(range(3), repeat=2):
            if t and i == j == 2:
                continue
            s = [4 * int(a == i) for a in range(3)]
            r = [4 * int(a == j) for a in range(3)]
            u, v = sum(s[:2]), sum(r[:2])
            z = {0: sum(s), 1: (u + v) // 4, 2 + t: (u - v) // 4,
                 4 + 2*t: (s[0] - s[1]) // 2, 5 + 2*t: (r[0] - r[1]) // 2}
            assert sum(s) == sum(r) and s[2] == z[0] - 2*z[1] - 2*z[2 + t]
            assert r[2] == z[0] - 2*z[1] + 2*z[2 + t]
            out.append({k: a for k, a in z.items() if a})
    return out


V = list(map(unit, range(8)))
W, D, A, B, G, H, P, Q = V
COLS = grids()
ALPHA = (1, 1, -2)


def verify_rank(rows, rank, p):
    assert len(echelon(rows, p)) == rank


def verify_squares(cols, data=None):
    assert [tuple(z.get(j, 0) for j in range(8)) for z in cols] == list(check.ROWS)
    data = check.data() if data is None else data
    assert list(data) == [row + (0,)*17 for row in check.ROWS]
    expected = [[0, 0] for _ in cols]
    for side, (labels, private) in enumerate([(range(9), A), (list(range(9, 17)) + [8], B)]):
        terms = []
        for i, k in enumerate(labels):
            z = cols[k]
            expected[k][side] = -2 * ALPHA[i // 3] * ALPHA[i % 3]
            terms.append((expected[k][side], power(z, 2)))
        # This verifies every entry of both matrix relations in the ordinary decomposition.
        assert lin(*terms) == lin((16, power(private, 2)), (-16, power(D, 2)))
    assert list(data.values()) == expected


def split_triples(p, extra, corner=1):
    """Compare actual and claimed bases and intersect with the original binary space."""
    assert extra >= 1
    z = unit(0)
    parts = [unit(i) for i in range(1, extra + 2)]
    v = lin(*[(1, part) for part in parts])
    actual, claimed = [], []
    for t in parts:
        cubes = [power(lin((1, z), (sign, t))) for sign in (1, -1)] + [power(t)]
        third = lin((corner, power(z)), (1, place(z, t, t)))
        basis = [power(t), place(t, z, z), third]
        for family in (cubes, basis, cubes + basis):
            verify_rank(family, 3, p)
        actual.extend(cubes)
        claimed.extend(basis)
    length = 3 * len(parts)
    for family in (actual, claimed, actual + claimed):
        verify_rank(family, length, p)
    line = [place(v, z, z)]
    binary = line + [power(z), power(v), place(z, v, v)]
    verify_rank(line, 1, p)
    verify_rank(binary, 4, p)
    verify_rank(actual + line, length, p)
    verify_rank(actual + binary, length + 3, p)


def tensors(extra=0, shift=F(1, 4)):
    """An independent weighted expansion, splitting the corner for passive variables."""
    src = [(16, power(z)) for z in (D, A, B)]
    cubes = [(16, D), (4, lin((1, A), (1, B)))]
    for i, t in enumerate(COLS):
        y = unit(8 + i)
        src.append((1, place(y, t, t)))
        j = i if i <= 8 else i - 9
        s = 0 if i == 8 else -2 if i < 8 else 2
        factor = shift * s * ALPHA[j // 3] * ALPHA[j % 3]
        z = lin((1, y), (factor, A), (-factor, B))
        fresh = [unit(25 + h) for h in range(extra)] if i == 8 else []
        for r in [lin((1, z), *((-1, v) for v in fresh))] + fresh:
            cubes.extend(((F(1, 2), lin((1, t), (1, r))),
                          (-F(1, 2), lin((1, t), (-1, r))), (-1, r)))
    target = lin(*src)
    assert all(target.get(ijk, 0) == check.target(ijk) for ijk in multisets(range(25), 3))
    assert len(cubes) == 53 + 3 * extra
    assert lin(*[(c, power(z)) for c, z in cubes]) == target
    for p in (0, 3, 5):
        verify_rank([v for _, v in cubes], 25 + extra, p)
        verify_rank([power(v) for _, v in cubes], len(cubes), p)
        assert all(residue(c, p) for c, _ in cubes)


def quotient(p):
    """Compute the tensor correction space, including grid cubes even at p=3."""
    verify_rank(COLS, 8, p)
    verify_rank([power(z, 2) for z in COLS], 17, p)
    rows = [place(v, z, z) for z in COLS for v in V] + [power(z) for z in COLS]
    basis = echelon(rows, p)
    normal = [place(W, D, z) for z in (D, A, B)]
    normal += [place(D, A, B)]
    normal += [place(W, v, u) for v in (A, G, H) for u in (B, P, Q)]
    assert len(basis) == 107
    assert len(echelon(normal, p, basis)) == 120
    assert len(echelon([power(z) for z in (D, A, B)], p, basis)) == 110
    return basis


def exceptional(basis, p, sign=1, coeff=3):
    # x = 4 z + b where z is at the boundary of the first grid.
    # Its class has coefficients 1, ±3, 1.
    for i in ([2, 5] if sign > 0 else [6, 7]):
        x = lin((1, COLS[i]), (1, B))
        row = lin((1, power(x)), (-1, power(D)), (-sign * coeff, power(A)), (-1, power(B)))
        assert len(echelon([row], p, basis)) == len(basis)


def finite_classification(p, factor=3):
    """Check the nine necessary tests on all vectors, including zero."""
    inv = pow(4, -1, p)
    actual = set()
    for w, d, a, b, g, h, r, t in product(range(p), repeat=8):
        x, y = g*g - h*h, r*r - t*t
        v = w - 2*d
        if (4*a*b*d - b*x - a*y) % p or (w*a*b - b*x - a*y) % p:
            continue
        if g*(2*b*(v - 2*a) - y) % p or h*(2*b*(v + 2*a) - y) % p:
            continue
        if r*(2*a*(v - 2*b) - x) % p or t*(2*a*(v + 2*b) - x) % p:
            continue
        s = g*g + h*h + r*r + t*t
        c = 4*d*(d*d + 3*a*a + 3*b*b) - 2*w*(d*d + a*a + b*b) + v*s - 2*a*x - 2*b*y
        e = 4*a*(a*a + 3*b*b + 3*d*d - d*w) - 2*a*s + v*x
        f = 4*b*(b*b + 3*a*a + 3*d*d - d*w) - 2*b*s + v*y
        actual.add(tuple(n * inv % p for n in (c, e, f)))
    predicted = {(c, e, f) for c, e, f in product(range(p), repeat=3)
                 if c*e*f*(e*e - factor**2*c*c)*(f*f - factor**2*c*c) % p == 0}
    assert actual == predicted
    return len(actual)


def split_ternary(p, tilt=1):
    x, y, z = V[:3]
    ideal = [place(t, x, y) for t in (x, y, z)] + [place(t, z, z) for t in (x, y, z)]
    ideal.append(power(z))
    u, v = lin((1, x), (tilt, z)), lin((1, y), (1, z))
    images = [power(u), power(v), place(v, u, u), place(u, v, v)]
    verify_rank(ideal, 6, p)
    verify_rank(ideal + images, 10, p)


def charges(reserve=True, diagonal=True):
    for h in range(1, 10):
        for fixed in range(h + 1):
            space = h - fixed
            for lines in range(space + 1):
                for triples in range((space - lines) // 3 + 1):
                    others = space - lines - 3 * triples
                    for halves in range(others + 1):
                        if reserve and (lines or halves) and not fixed:
                            continue
                        spent = 12*lines + 12*triples + 6*halves + 3*(others - halves)
                        limit = 6 if h <= 2 else 12*(h - 2)
                        assert spent <= limit + 12*int(diagonal and lines > 0)
    for defect in range(10):
        for dim in range(defect + 1):
            for off in range(dim + 1):
                assert dim + dim + off + (dim - off) <= 3 * defect
    for n in range(2, 10):
        for thin in range(n + 1):
            required = 2*thin + n - thin
            assert required <= 2*(n - 1 + int(n - thin <= 1))


def refuse():
    for name in ("check", "stress"):
        for option in ("-O", "-OO"):
            for args in ([name + ".py"], ["-c", "import " + name]):
                child = subprocess.run([sys.executable, option] + args, capture_output=True,
                                       text=True, cwd=Path(__file__).resolve().parent)
                assert child.returncode and "Verification requires assertions" in child.stderr


def main():
    assert check.verify() == 774
    verify_squares(COLS)
    for c in (0, 1, 3):
        tensors(c)
    for p in (0, 3, 5):
        for extra in (1, 2, 3):
            split_triples(p, extra)
        basis = quotient(p)
        for sign in (1, -1):
            exceptional(basis, p, sign)
        split_ternary(p)
    counts = [finite_classification(p) for p in (3, 5)]
    assert counts == [19, 109]
    print("Tested 53, 56 and 62 cubes over Q, F3 and F5, with quotient dimension 13.")
    print("Coefficient triples attained by the nine tests over F3 and F5:", *counts)
    rejected = []

    def reject(name, test):
        try:
            test()
        except AssertionError:
            rejected.append(name)
            return
        raise AssertionError("Accepted mutation " + name)

    charges()
    broken = list(check.ROWS)
    broken[15] = (4, 1, 0, -1, 0, 0, 2, 0)
    reject("row b31", lambda: check.verify(rows=broken))
    altered = check.data()
    altered[next(iter(altered))][0] *= -1
    reject("matrix coefficient", lambda: verify_squares(COLS, altered))
    reject("missing cube in split span", lambda: split_triples(3, 2, corner=0))
    reject("merged axes", lambda: check.verify(axis=lambda i: check.basis(max(i, 9))))
    reject("opening weight", lambda: check.verify(opening=511))
    reject("reversed correction", lambda: check.verify(shift=-1))
    reject("missing corner", lambda: verify_squares(COLS[:8] + COLS[9:]))
    reject("independent shift", lambda: tensors(1, shift=F(1, 3)))
    reject("ratio", lambda: exceptional(basis, 5, coeff=2))
    reject("exceptional locus", lambda: finite_classification(5, factor=1))
    reject("ternary tilt", lambda: split_ternary(3, 0))
    reject("reservation", lambda: charges(reserve=False))
    reject("diagonal allowance", lambda: charges(diagonal=False))
    assert len(rejected) == 13
    refuse()
    print(f"Rejected {len(rejected)} mutations and checked optimized execution and import refusal.")


if __name__ == "__main__":
    main()
