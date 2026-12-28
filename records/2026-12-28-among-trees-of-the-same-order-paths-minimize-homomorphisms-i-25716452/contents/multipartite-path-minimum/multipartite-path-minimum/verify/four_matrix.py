"""Independent integer-sign reconstruction for four colours with unreduced three by three operators.
The program never reads the first four-colour verifier or its output. It keeps the full matrix acting on
the three ordinary colours (no characteristic reduction) and uses python-flint integer polynomials.
"""

import sys
from itertools import combinations, combinations_with_replacement, product

if not __debug__:
    raise SystemExit("Assertions required. Rerun without -O.")

from flint import fmpz_mpoly_ctx

ring = fmpz_mpoly_ctx.get(("x", "y", "z"))
x, y, z = ring.gens()
one = ring.constant(1)
zero = ring.constant(0)


def ring_elt(v):
    return v if hasattr(v, "coeffs") else ring.constant(v)


class Mat:
    """A 3 by 3 matrix of polynomials."""

    def __init__(self, rows):
        self.r = [[ring_elt(v) for v in row] for row in rows]

    def __add__(self, o):
        return Mat([[a + b for a, b in zip(r, s)] for r, s in zip(self.r, o.r)])

    def __sub__(self, o):
        return Mat([[a - b for a, b in zip(r, s)] for r, s in zip(self.r, o.r)])

    def scale(self, c):
        return Mat([[c * a for a in r] for r in self.r])

    def __mul__(self, o):
        return Mat([[sum((self.r[i][k] * o.r[k][j] for k in range(3)), zero) for j in range(3)]
                    for i in range(3)])

    def rowsums(self):
        return [sum(r, zero) for r in self.r]

    def __pow__(self, k):
        out = I
        for _ in range(k):
            out = out * self
        return out


w = [1 + x, 1 + x + y, 1 + x + y + z]
B = sum(w, zero)
I = Mat([[one if i == j else zero for j in range(3)] for i in range(3)])
A = Mat([[zero if i == j else w[j] for j in range(3)] for i in range(3)])
ZERO = Mat([[zero] * 3 for _ in range(3)])


# The scalar is the contribution if the root uses the lightest colour of weight 1.
# The matrix acts on ordinary colour states. No characteristic reduction is used.
class Node:
    def __init__(self, h, R):
        self.h = ring_elt(h)
        self.R = R
        self.v = R.rowsums()
        self.a = [p * q for p, q in zip(self.v, w)]
        self.mass = sum(self.a, zero)

    def __add__(self, U):
        return Node(self.h + U.h, self.R + U.R)

    def __sub__(self, U):
        return Node(self.h - U.h, self.R - U.R)

    def by(self, b):
        return Node(b * self.h, self.R.scale(ring_elt(b)))

    def join(self, U):
        return Node(self.h * U.h, self.R * U.R)

    def grow(self):
        return Node(self.mass, A * self.R + I.scale(self.h))

    def total(self):
        return self.h + self.mass

    def inner(self, U):
        return self.h * U.h + sum((p * q for p, q in zip(self.a, U.v)), zero)

    def edge(self, U):
        return self.grow().inner(U)


selected = Node(one, ZERO)
units = [Node(0, A**k) for k in range(3)]
P = [Node(one, I)]
for _ in range(11):
    P.append(P[-1].grow())
s = [0] + [p.total() for p in P]
d = [B * v.total() - v.grow().total() for v in P]
W = d[0]
gap = W * s[2] - B * d[1]
arms = range(1, 4)
upper = [selected] + [v + selected.by(v.v[0]) for v in units]
lower = units + [u.by(B) + selected.by(u.total()) for u in units]


def fingerprint(values):
    import hashlib
    return hashlib.sha256(repr(values).encode()).hexdigest()[:16]


STRICT = {"threshold", "d", "gamma"}
# Named coverage per table: tests per label, identically zero entries, and a fingerprint of the values of
# all tested polynomials at x=2, y=3, z=5. The threshold and pair fingerprints equal those of four_signs.py.
EXPECTED = {
    "threshold": ({"block": 54, "path": 4, "slope": 18, "threshold": 2}, 1, "e55f34b48412346e"),
    "pairs": ({"base": 24, "beta": 6, "d": 6, "gamma": 12, "mass": 6, "secant": 48, "slope": 48}, 0,
              "70273056459335d3"),
    "adjacent": ({"adj": 144}, 20, "8731fa35d4d978d7"),
    "transfer": ({"move": 2268, "neg": 216, "pos": 54}, 54, "09f20143e9e87ea4"),
}


def verify(rows, expected, coverage=None):
    n, c, m = 0, 0, 0
    labels, zero, vals = {}, 0, []
    for label, h in rows:
        poly = ring_elt(h)
        n += 1
        labels[label] = labels.get(label, 0) + 1
        zero += not poly
        vals.append(int(poly(2, 3, 5)) if poly else 0)
        if label in STRICT or (coverage and coverage[0] == "threshold" and label == "slope"):
            assert poly, ("strict test vanishes", label, n)
        if poly:
            coeff = poly.coeffs()
            assert min(coeff) > 0, ("sign violation", n, min(coeff))
            c += len(coeff)
            m = max(m, int(poly.total_degree()))
    out = (n, c, m)
    assert out == expected, (out, expected)
    if coverage is not None:
        got = (dict(sorted(labels.items())), zero, fingerprint(vals))
        assert got == coverage[1], (coverage[0], got)
        print(coverage[0], "named tests", got[0], "identically zero", zero)
    print(out, flush=True)


def blocks():
    yield "threshold", gap
    yield "threshold", d[1]
    for k in range(4):
        yield "path", s[2] * d[k] - s[k + 1] * d[1]
    for i, j in combinations_with_replacement(arms, 2):
        for k in arms:
            Y = P[k].join(P[i]).join(P[j])
            Z = P[k].join(P[i + j])
            yield "slope", Z.edge(selected) - Y.edge(selected)
            for U in units:
                # Evaluate at the boundary, without dividing by a polynomial.
                R = U.by(B * d[1]) + selected.by(gap * U.total())
                yield "block", Y.edge(R) - Z.edge(R)


def secants():
    q = [B * U.total() - U.grow().total() for U in units]
    for i, j in combinations_with_replacement(arms, 2):
        Old = P[i].join(P[j])
        Path = P[i + j]
        gain = Path.edge(selected) - Old.edge(selected)
        assert gain
        H = Old.edge(selected)
        defect = [H * V.total() - Old.edge(V) for V in units]
        # The endpoint in each direction sets the direct gain of the merge to zero.
        corners = [v.by(gain) + selected.by(Old.edge(v) - Path.edge(v)) for v in units]
        for c in corners:
            assert Old.edge(c) == Path.edge(c)
        masses = [c.total() for c in corners]
        yield "mass", H * W - B * defect[0]
        yield "beta", defect[0]
        yield "d", gain
        for k in range(1, 3):
            across = W * masses[k] - q[k] * masses[0]
            up = gain * (W * defect[k] - q[k] * defect[0])
            assert across
            yield "gamma", across
            for l in range(1, 5):
                path = P[l + i + j]
                drop = H * s[l] - path.total()
                plain = W * drop - d[l - 1] * defect[0]
                if k == 1:
                    yield "base", plain
                yield "slope", across * drop - up * s[l]
                # Determinant of the two differences after scaling to clear masses.
                yield "secant", across * gain * plain - up * (
                    gain * W * s[l] - masses[0] * d[l - 1]
                )


def opposite(mutant):
    weights = {
        (1, 1): (1, 0),
        (1, 2): (1, 0),
        (1, 3): (1, 0),
        (2, 1): (0, 1),
        (3, 1): (0, 1),
        (2, 2): (1, 1),
        (3, 3): (1, 1),
        (2, 3): (P[2].h, 2 * B**2),
        (3, 2): (2 * B**2, P[2].h),
    }
    if mutant:
        weights[2, 3] = weights[2, 3][::-1]
    for (i, j), (p, q) in weights.items():
        outer = [selected] + [
            v.by(B * d[1] * P[j].h) + selected.by(gap * P[j].inner(v)) for v in units
        ]
        for A0, Z in product(upper, outer):
            U = A0
            old = U.join(P[i]).edge(Z.join(P[j]))
            yield "adj", (
                (p + q) * old
                - p * U.join(P[i + j]).edge(Z)
                - q * U.edge(Z.join(P[i + j]))
            )


def moves():
    for i, j in product(arms, repeat=2):
        Left = P[i].join(P[j])

        def test(r, u):
            remaining = r.join(u.grow())
            return Left.edge(remaining) - P[i + j].edge(remaining)

        for r in lower:
            yield "pos", test(r, selected)
        for C in upper:
            source = C.join(P[i])

            def diff(r, u):
                return source.join(P[j]).edge(r.join(u.grow())) - source.edge(
                    r.join(u.join(P[j]).grow())
                )

            for r in lower:
                yield "neg", -diff(r, selected)
            for X in units:

                def on(r):
                    boundary = X.by(test(r, selected)) - selected.by(test(r, X))
                    assert not test(r, boundary)
                    return diff(r, boundary)

                v = [on(r) for r in lower]
                for z0 in v:
                    yield "move", 2 * z0
                for a, b in combinations(range(6), 2):
                    yield "move", on(lower[a] + lower[b]) - v[a] - v[b]


def main(flags):
    assert int(P[3].total()(1, 1, 1)) == 3546
    assert int(P[1].join(P[1]).join(P[1]).total()(1, 1, 1)) == 3596
    if flags == ["--base"]:
        print("Direct four-vertex comparison passed.")
        return
    if flags == ["--mutate"]:
        verify(opposite(True), (144, 71880, 20))
        raise RuntimeError("Mutation survived")
    if flags:
        raise ValueError(flags)
    verify(blocks(), (78, 25909, 16), ("threshold", EXPECTED["threshold"]))
    verify(secants(), (150, 154628, 30), ("pairs", EXPECTED["pairs"]))
    verify(opposite(False), (144, 71880, 20), ("adjacent", EXPECTED["adjacent"]))
    verify(moves(), (2538, 2459643, 26), ("transfer", EXPECTED["transfer"]))
    print("All 2910 signs confirmed by direct matrix recomputation.")


if __name__ == "__main__":
    main(sys.argv[1:])
