"""Exact controls and tests of the path, single fork and paired forks."""
from argparse import ArgumentParser
from math import prod

if not __debug__:
    raise SystemExit("Assertions required. Rerun without -O.")

W = (1, 400, 1200, 960000)
UNIT = (1, 1, 1, 1)


def step(x):
    a, b, c, d = x
    return a + 400*b, a + 3*c, b + 800*d, c


def multiply(*xs):
    return tuple(prod(row) for row in zip(*xs)) if xs else UNIT


def count(x, y=UNIT):
    return sum(m*a*b for m, a, b in zip(W, x, y))


FORK = multiply(step(UNIT), step(step(UNIT)))


def base():
    p, e = UNIT, FORK
    for _ in range(3):
        p = step(p)
    for u, v in ((1547053601, 1547053601), (619861629601, 620125313201),
                 (1246390925601, 1251457489201), (498962158974001, 498919881388401)):
        assert count(p) == u and count(e) == v
        p, e = step(p), step(e)
    print("Path and single-fork counts agree with all eight source values.")


def crossings(mutate):
    path, single, double = UNIT, FORK, FORK
    for i in range(6):
        path = step(path)
        if i >= 3:
            single = step(single)
    assert count(path) == 498962158974001
    for n in range(7, 11001):
        p, e, d = count(path), count(single), count(double, FORK)
        assert (p > e) == (n % 2 == 1 or n >= 10868), (n, "one fork")
        assert (p > d) == ((n % 2 == 1 and n >= 9) or
                           n >= (10868 if mutate else 10866)), (n, "two forks")
        assert (e > d) == ((n % 2 == 1 and n >= 9) or n >= 10864), (n, "relative")
        assert len({p, e, d}) == 3
        path, single, double = step(path), step(single), step(double)
    print("All three strict comparisons for orders 7 through 11000.")


GAP_NUM = 402065063319533201
GAP_DEN = 401900468261728001


def special(n):
    """All rooted encodings of the exceptional unrooted trees."""
    names = {}

    def add(kind, spine, left=(), right=()):
        adj = [[] for _ in range(n)]
        k = 1

        def arm(o, length):
            nonlocal k
            for _ in range(length):
                adj[o].append(k)
                adj[k].append(o)
                o = k
                k += 1
            return o

        end = arm(0, spine)
        for u in left:
            arm(0, u)
        for u in right:
            arm(end, u)
        assert k == n

        def word(i, par):
            return "(" + "".join(sorted(word(j, i) for j in adj[i] if j != par)) + ")"

        for root in range(n):
            key = word(root, -1)
            assert names.setdefault(key, kind) == kind

    add("P", n-1)
    if n >= 5:
        add("E", n-4, (1, 2))
    if n >= 7:
        add("D", n-7, (1, 2), (1, 2))
    if n == 9:
        add("S", 0, (1, 1, 2, 2, 2))
    return names


def small():
    # Each rooted tree is a multiset of rooted components. Mark a centroid
    # of an unrooted tree, so no component can contain more than half its order.
    sizes, words, messages = [1], ["()"], [step(UNIT)]

    def forests(lo, left, limit):
        if not left:
            yield ()
            return
        for j in range(lo, len(sizes)):
            if sizes[j] > min(left, limit):
                break
            for tail in forests(j, left - sizes[j], limit):
                yield (j,) + tail

    def encode(f):
        return "(" + "".join(sorted(words[j] for j in f)) + ")"

    def vector(f):
        return multiply(*(messages[j] for j in f))

    for k in range(2, 9):
        for f in list(forests(0, k-1, k-1)):
            sizes.append(k)
            words.append(encode(f))
            messages.append(step(vector(f)))
    assert len(words) == len(set(words)) == 200

    p, e, d = UNIT, FORK, FORK
    total = 0
    for n in range(1, 18):
        lookup = special(n)
        seen = set()
        for f in forests(0, n-1, n//2):
            total += 1
            z = count(vector(f))
            kind = lookup.get(encode(f))
            seen.add(kind)
            if kind == "P":
                assert z == count(p)
            elif kind == "E":
                assert z == count(e)
                assert z > count(p) if n in (5, 6) else (z < count(p)) == (n % 2 == 1)
            elif kind == "D":
                assert z == count(d, FORK)
            else:
                margin = z * GAP_DEN - count(p) * GAP_NUM
                assert margin >= 0 and (margin == 0) == (kind == "S"), (n, f, z)
                if kind == "S":
                    assert z == GAP_NUM and count(p) == GAP_DEN
        assert seen - {None} == set(lookup.values())
        p = step(p)
        if n >= 4:
            e = step(e)
        if n >= 7:
            d = step(d)
    assert total == 89053
    print(total, "trees with a marked centroid through order 17, including the sharp gap.")


if __name__ == "__main__":
    cli = ArgumentParser()
    cli.add_argument("--base", action="store_true")
    cli.add_argument("--mutate", action="store_true")
    args = cli.parse_args()
    if args.base:
        base()
    else:
        crossings(args.mutate)
        small()
