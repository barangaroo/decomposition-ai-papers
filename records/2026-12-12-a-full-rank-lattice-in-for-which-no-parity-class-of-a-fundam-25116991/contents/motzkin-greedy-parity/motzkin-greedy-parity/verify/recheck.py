"""Independent finite tests. The classification proof covers unbounded inputs."""

import json
from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import gcd, lcm
from pathlib import Path

from strips import phase_test, succeeds

if not __debug__:
    raise RuntimeError("Use Python with assertions enabled")


@lru_cache(None)
def masks(k, step=1):
    # Enumerate all subsets of the cycle directly.
    return [
        m
        for m in range(1 << k)
        if bin(m).count("1") == k // 2
        and not any((m >> i) & (m >> ((i + step) % k)) & 1 for i in range(k))
    ]


def prescribed(a, b, p, q):
    # For coprime a,b the quotient is Z via b*x-a*y. Any interval of
    # k=a+b sites induces a cycle with steps b modulo k. Simultaneous
    # equality on successive intervals forces the indicator to repeat.
    k = a + b
    x = next(i for i in range(a) if (i * b - 1) % a == 0)
    y = (b * x - 1) // a
    n = p * a + q * b
    eligible = [(1 << k) - 1] * 2
    for t in range(lcm(2 * abs(n), k)):
        # Directly reduce (tx,ty) into the representative strip.
        mult = (t * (p * x + q * y)) // n
        color = (t * (x + y) - k * mult) % 2
        eligible[1 - color] &= ~(1 << (t % k))
    return any(m & allowed == m for m in masks(k, b) for allowed in eligible)


def layer_cycle(k, l, beta):
    # One free generator. Determine whether the list graph has ANY cycle,
    # permitting solutions of larger period than the lists themselves.
    for c in (0, 1):
        graph = {}
        n = beta.denominator
        for i in range(n):
            colors = [int(2 * ((Fraction(l * j, k) + beta * i) % 1)) for j in range(k)]
            graph[i] = [
                m for m in masks(k) if all(colors[j] == c for j in range(k) if (m >> j) & 1)
            ]
        live = {(i, m) for i in graph for m in graph[i]}
        while live:
            keep = {
                (i, m)
                for i, m in live
                if any(m & v == 0 and ((i + 1) % n, v) in live for v in graph[(i + 1) % n])
            }
            if keep == live:
                return True
            live = keep
    return False


def path_max(length, distances):
    # Transfer states record the last max(distances) bits.
    cap = (1 << max(distances)) - 1
    conflict = sum(1 << (d - 1) for d in set(distances))
    states = {0: 0}
    for _ in range(length):
        nxt = {}
        for tail, score in states.items():
            for bit in range(1 if tail & conflict else 2):
                key = ((tail << 1) | bit) & cap
                nxt[key] = max(nxt.get(key, 0), score + bit)
        states = nxt
    return max(states.values())


def main():
    records = json.loads(Path(__file__).with_name("cases.json").read_text())
    assert len(records) == 24
    for i, rec in enumerate(records, 1):
        assert rec["m"] == [1, 2 * i]
        # For large cycles use leaf branching: excluding 0 leaves a path
        # of 2i sites, including 0 leaves 2i-2. Both have the same optimum.
        k = 2 * i + 1
        best = max(path_max(k - 1, [1]), 1 + path_max(k - 3, [1]))
        if i <= 7:
            assert path_max(k, [1, 2 * i]) == best
        assert Fraction(best, k) == Fraction(rec["unrestricted"])
        assert Fraction(path_max(2, [1]), 4) == Fraction(rec["prescribed"])
        assert Fraction(k, 4 * best) == Fraction(rec["ratio"])
    pairs = layers = 0
    for k in range(3, 14, 2):
        for a in range(1, k):
            b = k - a
            if gcd(a, b) > 1:
                continue
            for p, q in product(range(-4, 5), repeat=2):
                if not a * p + b * q:
                    continue
                assert prescribed(a, b, p, q) == succeeds([a, b], [p, q]), (a, b, p, q)
                pairs += 1
        for l in range(k):
            for beta in sorted({Fraction(j, n) for n in range(1, 21) for j in range(n)}):
                assert layer_cycle(k, l, beta) == phase_test(k, l, [beta]), (k, l, beta)
                layers += 1
    print(len(records), "density pairs,", pairs, "prescribed strips,", layers, "layer graphs")


if __name__ == "__main__":
    main()
