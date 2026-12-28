"""Test an arbitrary fixed palette, or verify the symbolic tables for five or six colours."""

from itertools import product, combinations_with_replacement, accumulate
from fractions import Fraction
from math import gcd, lcm
import argparse
import sys

if not __debug__:
    raise SystemExit("Assertions required. Rerun without -O.")


def plus(x, y):
    return tuple(a + b for a, b in zip(x, y))


def minus(x, y):
    return tuple(a - b for a, b in zip(x, y))


def times(x, a):
    return tuple(s * a for s in x)


def mul(x, y):
    return tuple(a * b for a, b in zip(x, y))


class Palette:
    def __init__(self, weights):
        t, *u = weights
        self.u = u
        q = len(u)
        r = q + 1
        self.q = q
        self.r = r
        self.t = t
        self.B = B = sum(u)
        self.e = tuple(t**0 for s in u)
        self.V = [self.e]
        self.h = [t**0]
        self.L = [times(self.e, 0)]
        for _ in range(3 * q + 3):
            b = self.L[-1]
            self.L.append(tuple(self.h[-1] - s * o for s, o in zip(u, b)))
            self.h.append(self.E(self.V[-1]))
            self.V.append(plus(times(self.e, t * self.h[-2]), self.A(self.V[-1])))
        self.w = tuple(s * (s - t) for s in u)
        self.S = S = [t**0] + [h * t + self.E(v) for h, v in zip(self.h, self.V)]
        self.P = P = [B * x - y for x, y in zip(S, S[1:])]
        self.W = P[1]
        self.tn = P[1] * S[2] - B * P[2]
        self.td = P[2]
        self.O = [self.e]
        for _ in range(3 * q + 3):
            self.O.append(self.A(self.O[-1]))
        self.EO = list(map(self.E, self.O))
        self.row = [None] + [
            tuple(h - x for x in v) for h, v in zip(self.h[1:], self.V[1:])
        ]
        self.ii = range(1, q + 1)

    def E(self, x):
        return sum(a * b for a, b in zip(self.u, x))

    def A(self, x):
        s = self.E(x)
        return tuple(s - a * b for a, b in zip(self.u, x))

    def f(self, i, j):
        return mul(self.row[i], self.L[j])

    def basic(self):
        yield "tn", self.tn
        yield "td", self.td
        for k in range(1, self.r + 1):
            yield "ratios", self.S[2] * self.P[k] - self.P[2] * self.S[k]

    def triple(self, i, j):
        f = self.f(i, j)
        d = self.E(f)
        U = f
        for k in self.ii:
            U = plus(self.A(U), times(f, self.t * self.h[k - 1]))
            m = self.E(U)
            yield "block-slope", m
            D = minus(times(self.e, d * self.h[k]), self.A(U))
            for n in range(self.q):
                yield (
                    "block",
                    self.B * self.td * self.E(mul(self.O[n], D))
                    - self.tn * self.EO[n] * m,
                )

    def pair(self, i, j):
        t = self.t
        B = self.B
        S = self.S
        P = self.P
        W = self.W
        f = self.f(i, j)
        d = self.E(f)
        k = i + j + 1
        H = self.h[k] - t * d

        def xy(n):
            y = self.O[n]
            L = self.E(mul(y, plus(mul(self.u, f), times(self.e, d))))
            C = self.E(mul(y, self.row[k])) - t * L
            return C, L

        c0, l0 = xy(0)
        yield "mass", H * W - B * c0
        yield "beta", c0
        yield "d", d
        T = [0] + [H * S[l] - S[l + k] for l in range(1, self.r + 1)]
        R = [0] + [W * T[l] - c0 * P[l] for l in range(1, self.r + 1)]
        easy = self.td * l0 - W * d * S[2]
        if isinstance(easy, int):
            short = easy >= 0
        else:
            short = i % 2 == 1 or j % 2 == 1
        if short:
            yield "shortcut", easy
        else:
            for p in R[1:]:
                yield "base", p
        for n in range(1, self.q):
            c, L = xy(n)
            p = self.E(mul(self.O[n], tuple(s - t for s in self.u)))
            Y = W * L - l0 * p
            X = d * (W * c - c0 * p)
            if isinstance(Y, int) and Y == 0 and X <= 0:
                yield "flat", -X
                continue
            yield "gamma", Y
            yield "slope", Y * T[2] - X * S[2]
            if not short:
                for l in range(1, self.r + 1):
                    yield (
                        "secant",
                        L * R[l]
                        + p * (d * c0 * S[l] - l0 * T[l])
                        + c * (l0 * P[l] - d * W * S[l]),
                    )

    def weights(self, i, j):
        if i == 1:
            return 1, 0
        if j == 1:
            return 0, 1
        if i == j:
            return 1, 1
        if i % 2 == 0 and j % 2 == 0:
            return i // 2, j // 2
        if i % 2 == 1 and j % 2 == 1:
            return 1, 1
        if i % 2 == 1:
            return self.weights(j, i)[::-1]
        if (i, j) == (4, 5):
            b = self.u[-2] + self.t
            return (b + self.u[0] + self.t) * self.h[2], b * self.B**2
        return (i // 2) * (j // 2) * self.h[2], 2 * self.B * self.B

    def adjdata(self, i, j):
        t = self.t
        Delta = self.row[i + j]
        f = self.f(i, j)
        d = self.E(f)
        h = self.h
        J = self.A(f)
        a = minus(times(self.e, d), times(self.row[i], h[j]))
        b = minus(times(self.e, d), times(self.row[j], h[i]))
        W = self.B * self.td * h[j] * t
        cij = [self.E(mul(self.O[k], J)) for k in range(2 * self.q)]
        A = [
            (self.O[k][0], self.E(mul(a, self.O[k])), self.E(mul(Delta, self.O[k])))
            for k in range(self.q)
        ]
        Z = [
            (
                self.tn * self.E(mul(self.V[j], self.O[k])),
                W * self.E(mul(b, self.O[k])),
                W * self.E(mul(Delta, self.O[k])),
            )
            for k in range(self.q)
        ]
        yield "zero", 0, 0
        for h0, a, dlt in A:
            yield "A", a + dlt, a
        for z, b, dlt in Z:
            yield "Z", b, b + dlt
        for r, (h0, a, s) in enumerate(A):
            for k, (z, b, t0) in enumerate(Z):
                base = z * a + h0 * b - W * cij[r + k]
                yield "cross", base + z * s, base + h0 * t0

    def adj(self, i, j):
        p, q = self.weights(i, j)
        for name, x, y in self.adjdata(i, j):
            yield name, p * x + q * y

    def feasible(self, i, j):
        """Intersect the exact intervals of permissible convex weights for one arm pair."""
        low, high = Fraction(0), Fraction(1)
        for _, x, y in self.adjdata(i, j):
            if x == y:
                if y < 0:
                    return None
            elif x > y:
                low = max(low, Fraction(-y, x - y))
            else:
                high = min(high, Fraction(-y, x - y))
            if low > high:
                return None
        return low, high


def symbolic(q):
    from flint import fmpz_mpoly_ctx

    ctx = fmpz_mpoly_ctx.get(tuple(f"x{i}" for i in range(q)))
    return Palette(tuple(accumulate((ctx.constant(1), *ctx.gens()))))


def blocks(m, kind):
    if kind == "basic":
        yield (0, 0), m.basic()
    if kind in ("pair", "triple"):
        for i, j in combinations_with_replacement(m.ii, 2):
            yield (i, j), getattr(m, kind)(i, j)
    if kind == "adj":
        for i, j in product(m.ii, repeat=2):
            yield (i, j), m.adj(i, j)


def valid(k, v):
    if not v:
        return k not in ("tn", "td", "d", "gamma", "block-slope")
    if isinstance(v, int):
        return v > 0
    return min(v.coeffs()) > 0


def verify(m, kind, mutant=False):
    count = terms = deg = 0
    for pair, entries in blocks(m, kind):
        for label, v in entries:
            if mutant and kind == "pair" and label == "secant":
                v = -v
            assert valid(label, v), (kind, pair, label, "negative or degenerate")
            terms += len(v) if v else 0
            deg = max(deg, int(v.total_degree())) if v else deg
            count += 1
    return count, terms, deg


def check_one(palette):
    """Apply the sufficient tests after the known comparisons at lower colour counts."""
    a = sorted(Fraction(w) for w in palette)
    if not a or a[0] <= 0:
        raise ValueError("Expected positive rational weights.")
    if len(a) < 3:
        raise ValueError("At least three colours are required; with two colours a nonpath can tie with the path.")
    common = lcm(*(w.denominator for w in a))
    a = [int(common * w) for w in a]
    g = gcd(*a)
    a = [w // g for w in a]
    result = []
    while len(a) > 4:
        if sum(a) >= 3 * a[-1]:
            result.append((len(a), "spectral comparison", 0))
            break
        m = Palette(a)
        checks = 0
        for kind in ("basic", "triple", "pair"):
            for pair, entries in blocks(m, kind):
                for name, v in entries:
                    if not valid(name, v):
                        return False, result + [
                            (len(a), "inconclusive", (kind, pair, name))
                        ]
                    checks += 1
        for i, j in product(m.ii, repeat=2):
            if m.feasible(i, j) is None:
                return False, result + [(len(a), "inconclusive", ("opposite", i, j))]
            checks += 1
        result.append((len(a), "finite tests", checks))
        a = a[1:]
    if len(a) <= 4:
        result.append((len(a), "base case", 0))
    return True, result


EXPECTED = {
    5: [(7, 1054, 8), (200, 551946, 20), (157, 925165, 28), (400, 2004478, 25)],
    6: [(8, 4501, 9), (450, 9631995, 24), (267, 12430635, 30), (900, 46517624, 31)],
}


def main(args):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("palette", nargs="*", help="positive integers or fractions")
    parser.add_argument(
        "--parts",
        choices=[5, 6],
        type=int,
        help="prove the polynomial signs for the specified number of parts",
    )
    parser.add_argument("--base", action="store_true")
    parser.add_argument("--mutate", action="store_true")
    args = parser.parse_args(args)
    if args.palette:
        if args.parts or args.base or args.mutate:
            parser.error("Supply weights or run a symbolic check separately.")
        try:
            passed, record = check_one(args.palette)
        except ValueError as err:
            parser.error(str(err))
        print("reduction by part count", record)
        if not passed:
            raise SystemExit("Inconclusive. This is not a counterexample.")
        print("Sufficient conditions passed for all tree orders.")
        return
    if args.base:
        assert check_one((1, 2, 3, 4))[0]
        m = symbolic(3)
        assert tuple(verify(m, k)[:2] for k in ("basic", "triple", "adj")) == (
            (6, 226),
            (72, 25683),
            (144, 71880),
        )
        print("Base. Four colours. 222 threshold and opposite-arm tests.")
        return
    r = args.parts or 5
    m = symbolic(r - 1)
    total = []
    for kind in ["basic", "triple", "pair", "adj"]:
        tally = verify(m, kind, args.mutate)
        print(kind, tally, flush=True)
        total.append(tally)
    if args.mutate:
        raise RuntimeError("Mutation survived")
    assert total == EXPECTED[r], total
    print("Sign tests passed", r, sum(p[0] for p in total), sum(p[1] for p in total))


if __name__ == "__main__":
    main(sys.argv[1:])
