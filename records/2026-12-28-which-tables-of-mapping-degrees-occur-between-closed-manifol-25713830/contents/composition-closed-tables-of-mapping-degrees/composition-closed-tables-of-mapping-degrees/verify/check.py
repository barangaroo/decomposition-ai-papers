"""Check directed paths against the single integral row, with integer arithmetic."""
import argparse
from fractions import Fraction
from itertools import product

if not __debug__:
    raise SystemExit("This check requires assertions.")

# The last coordinate is the denominator exponent, never normalized.
I = (1, 0, 0, 1, 0)
A = (1, 0, 0, 5, 0)
B = (-3, 4, -8, 9, 0)


def mul(x, y):
    a, b, c, d, r = x
    f, g, h, k, s = y
    return (a*f+b*h, a*g+b*k, c*f+d*h, c*g+d*k, r+s)


def inv(x, length):
    a, b, c, d, k = x
    assert k == 0 and a*d-b*c == 5**length
    return (d, -b, -c, a, length)


def passes(x):
    a, b, c, d, k = x
    return (a+c) % 5**k == 0 and (b+d) % 5**k == 0


def encoded(i, mutate):
    power = (1, 0, 0, 5**i, 0)
    half = mul(power, A if mutate else B)
    return mul(half, mul(half, power))


def base():
    assert passes(I) and passes(A) and passes(B)
    for x in (A, B):
        assert not passes(inv(x, 1))
        assert mul(x, inv(x, 1)) == mul(inv(x, 1), x) == (5, 0, 0, 5, 1)
        assert passes(mul(x, inv(x, 1)))
    assert not passes(mul(A, inv(B, 1))) and not passes(mul(inv(A, 1), B))
    print("Identities, both cancellations and distinct inverse letters passed.")


def test(mutate):
    # The cycle at vertex 2 cannot be adjoined to an arrow from 0 to 1.
    # The arrows labelled 4 and 8 give the same quotient 2 as that cycle.
    graph = ((0, 1, 4), (0, 1, 8), (1, 0, -3), (2, 2, 2))
    vertices = range(3)
    p = {i: encoded(i, mutate) for i in range(1, 8)}
    q = {i: inv(x, 3*i+2) for i, x in p.items()}
    roots = [2, 4, 6]
    entries = {}
    for e, (u, v, d) in enumerate(graph, start=1):
        tag = 2*e-1
        entries[e] = (mul(q[roots[v]], mul(p[tag], p[roots[u]])), Fraction(d))
        entries[-e] = (mul(q[roots[u]], mul(q[tag], p[roots[v]])), Fraction(1, d))
    count = success = 0
    labels01 = set()
    single = set()
    for length in range(5):
        for word in product(entries, repeat=length):
            reduced = []
            r = I
            label = Fraction(1)
            for e in word:
                block, s = entries[e]
                r = mul(block, r)
                label *= s
                if reduced and reduced[-1] == -e:
                    reduced.pop()
                else:
                    reduced.append(e)
            for source in vertices:
                now = source
                expected = 1
                for e in reduced:
                    if e < 0 or graph[e-1][0] != now:
                        now = None
                        break
                    _, now, d = graph[e-1]
                    expected *= d
                for target in vertices:
                    actual = passes(mul(p[roots[target]], mul(r, q[roots[source]])))
                    assert actual == (now == target), (word, source, target, reduced)
                    if actual:
                        assert label == expected and label.denominator == 1
                        success += 1
                        if (source, target) == (0, 1):
                            labels01.add(label)
                        if len(reduced) == 1:
                            single.add((source, target, label))
                    count += 1
    assert count == 42129
    # Stated independently of the graph above: the directed paths 0 -> 1 of
    # length at most 3 in the test graph of the paper have labels 4, 8, -48, -96, -192.
    assert labels01 == {4, 8, -48, -96, -192}, labels01
    # The four arrows of the test graph, stated independently: each accepted
    # one-arrow word is one of them, with its own endpoints and label.
    assert single == {(0, 1, 4), (0, 1, 8), (1, 0, -3), (2, 2, 2)}, single
    print(f"{count} path comparisons including {success} integral rows passed.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--base", action="store_true")
    parser.add_argument("--mutate", action="store_true")
    options = parser.parse_args()
    base()
    if not options.base:
        test(options.mutate)
