"""Exact local blocks. Integer histogram powers and every change of slope."""
from argparse import ArgumentParser
from fractions import Fraction as Q
from math import lcm

if not __debug__:
    raise SystemExit("Assertions required. Rerun without -O.")

CASES = [((2, 7), 7), ((2,), 9), ((3,), 8), ((3, 4), 7),
         ((4, 6), 8), ((3, 5, 7), 7), ((2, 3), 4)]
ORDERS = ("test", "convex", "cdf")


def block(G, N, mode, tie=True):
    H = max(G)
    w = (H+1) * max(H, N) + 1
    R = (H+1)*w
    t = Q(1, 8*(4*N*H+2)*(H+2)**N)
    a = {H+1-g: t**g for g in (0, *G)}
    b = {H: t}
    if tie:
        a[0] = b[0] = t**((H+1)**2)
    diff = sum(a.values()) - sum(b.values())
    d = 0
    if mode != "cdf":
        value = (lambda x: 2**x) if mode == "test" else (lambda x: x)
        d = (sum(m*(value(w)-value(x)) for x, m in a.items())
             - sum(m*(value(w)-value(x)) for x, m in b.items())) / (value(R)-value(w))
        assert d > 0
        a[R] = d
    b[w] = d + diff
    assert diff > 0 and sum(a.values()) == sum(b.values())
    L = lcm(*(m.denominator for m in [*a.values(), *b.values()]))
    return [{x: int(m*L) for x, m in law.items()} for law in (a, b)]


def multiply(p, q):
    result = {}
    for x, v in p.items():
        for y, w in q.items():
            result[x+y] = result.get(x+y, 0) + v*w
    return result


def compare(a, b, mode):
    # Integrated difference of cumulative masses at successive support values.
    prev = mass = payoff = 0
    decisions = []
    for x in sorted(a.keys() | b.keys()):
        if mode != "cdf":
            step = 2**x - 2**prev if mode == "test" else x - prev
            payoff += step * mass
            decisions.append(payoff >= 0)
        mass += a.get(x, 0) - b.get(x, 0)
        if mode == "cdf":
            decisions.append(mass >= 0)
        prev = x
    assert mass == 0 and payoff == 0
    return all(decisions)


def run(G, N, mode, tie, mutate=False):
    p, q = block(G, N, mode, tie)
    a = b = {0: 1}
    successes = [0]
    for n in range(1, N+1):
        a, b = multiply(a, p), multiply(b, q)
        want = any(n-g in successes for g in G)
        if mutate and n == 3:
            want = True  # Force persistence immediately after the success at 2.
        assert compare(a, b, mode) == want, (G, mode, tie, n, want)
        if want:
            successes.append(n)
        else:
            h = n*max(G)
            # Upper bound relative to a single term of the losing side.
            assert (4*h+2)*sum(v for x, v in a.items() if x <= h) < q[max(G)]**n
    return successes[1:]


def example():
    p, q = {0: 8, 2: 32, 4: 5}, {1: 24, 3: 21}
    a = b = {0: 1}
    # Minimum at interior knots after multiplication by 45**n * 2**x.
    want = [-24, 192, -308736, 12288, -2670034944, 786432, 6291456]
    for n, expected in enumerate(want, 1):
        a, b = multiply(a, p), multiply(b, q)
        def score(law, x):
            return sum(v*(2**x-2**j) for j, v in law.items() if j < x)
        values = {x: score(a, x)-score(b, x) for x in sorted(a.keys() | b.keys())[1:-1]}
        assert min(values.values()) == expected
        assert compare(a, b, "test") == (n in (2, 4, 6, 7))
        if expected < 0:
            assert values[2*n] == expected
    print("Three versus two signals, sizes 1 to 7 confirmed.")


def main():
    parser = ArgumentParser()
    parser.add_argument("--base", action="store_true")
    parser.add_argument("--mutate", action="store_true")
    args = parser.parse_args()
    if args.base:
        # A mean-preserving spread of the constant 2 on the scale 2**D.
        assert compare({0: 2, 2: 1}, {1: 3}, "test")
        assert not compare({1: 3}, {0: 2, 2: 1}, "test")
        assert compare({0: 1, 2: 1}, {1: 2}, "convex")
        assert compare({0: 1}, {1: 1}, "cdf")
        print("Two-point spread and point-mass controls confirmed.")
        return
    count = 0
    for G, N in CASES:
        patterns = []
        for mode in ORDERS:
            for tie in (True, False):
                patterns.append(run(G, N, mode, tie, args.mutate))
                count += N
        assert all(patterns[0] == x for x in patterns)
        print(f"{G} through {N} gives {patterns[0]}")
    example()
    assert count == 300
    print(f"All {count} comparisons and strict gap estimates confirmed.")


if __name__ == "__main__":
    main()
