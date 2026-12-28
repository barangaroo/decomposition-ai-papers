"""Independent replay using explicit lists, sorted prefixes and integer bounds."""
from fractions import Fraction as Q
from itertools import accumulate, product
from math import prod

if not __debug__:
    raise SystemExit("Verification requires assertions. Disable Python optimization.")


def words(a, n):
    return sorted((prod(w) for w in product(a, repeat=n)), reverse=True)


def compare(a, b):
    assert len(a) == len(b) and sum(a) == sum(b)
    return all(s <= t for s, t in zip(accumulate(a), accumulate(b)))


def copy_test():
    u, v = [39, 39, 12, 11], [50, 25, 25, 1]
    assert [compare(words(u, n), words(v, n)) for n in (1, 2, 3)] == [False, True, True]
    times = lambda a: sorted((b*c for b in a for c in [2, 3]), reverse=True)
    assert [j-i for i, j in zip(accumulate(times(u)), accumulate(times(v)))] == [
        33, 16, 13, 10, 24, 41, 20, 0]
    for p, q, start in [(50, 1, 3), (1167*2-1, 44, 3), (1167, 22, 2),
                        (71, 1, 2), (72, 1, 2), (2500, 31, 2), (5001, 62, 3),
                        (89, 1, 3), (625, 7, 3), (62501, 700, 99), (90, 1, 99)]:
        x, y = [p]+[q*t for t in u], [p]+[q*t for t in v]
        assert compare(times(x), times(y))
        for n in range(1, 7):
            assert compare(words(x, n), words(y, n)) == (n >= start), (p, q, n)
    print("Explicit sorted lists confirm catalyst and copied states, including both sides of each cutoff.")


def signature(z, n, t):
    # The top k prefix minus kt is maximized after including all entries > t.
    s = 0
    for i in words(z, n):
        if i <= t:
            return s
        s += i-t
    return s


def tied_ends():
    trials = 0
    for n in range(1, 6):
        for m in (1, 2, 3):
            hi, lo = [90]*m, [1]*m
            u, v = hi+[39, 39, 12, 11], hi+[50, 25, 25, 1]
            for numerator in (250, 251, 252, 300, 351, 410, 450):
                t = Q(numerator, 9)
                s = t*90**(n-1)
                diff = signature(v, n, s)-signature(u, n, s)
                assert diff == n*(90*m)**(n-1)*(50-t-2*max(39-t, 0))
                trials += 1
            u, v = [38, 38, 15, 14]+lo, [50, 25, 25, 5]+lo
            for t in (5, 12, 14, 15, 21, 25):
                diff = signature(v, n, t)-signature(u, n, t)
                assert diff == n*m**(n-1)*(t-5-max(t-14, 0)-max(t-15, 0))
                trials += 1
    print("Independent checks of extreme terms:", trials)


def scan(first):
    y = [first, 50, 25, 25, 1]
    survivors = []
    done = set()
    for v, ends in [(y[i:], (Q(y[i]*50, first), y[i])) for i in range(1, 5)] + [
            (y[:j], (y[j-1], 25*y[j-1])) for j in range(1, 5)]:
        for k in range(1, len(v)):
            a, b = ends
            arg = [a, b]+[i for i in v if a <= i <= b]
            top = Q(min(k*t+sum(max(z-t, 0) for z in v) for t in arg))
            z = [top/k]*k+[(sum(v)-top)/(len(v)-k)]*(len(v)-k)
            if z[0] < v[0] and z[-1] > v[-1] and sum(t*t for t in z) < sum(t*t for t in v):
                survivors.append((v, k, z))
            done.add((tuple(v), k))
    # Blocks (y_i..y_5), i = 2..5, and (y_1..y_j), j = 1..4: 3+2+1+0 and 0+1+2+3 choices of k.
    want = {(tuple(y[i:]), k) for i in range(1, 5) for k in range(1, 5-i)}
    want |= {(tuple(y[:j]), k) for j in range(1, 5) for k in range(1, j)}
    assert len(want) == 12 and done == want, done ^ want
    return survivors


def certificate():
    assert scan(71) == []
    assert scan(72) == [([50, 25, 25, 1], 2, [Q(1525, 36)]*2+[Q(293, 36)]*2)]
    rows = [
        (50, 70710678, 14142135, 92044675, 40345728),
        (150, 35355339, 282842, 77982294, 6567387),
        (228, 20589775, 13376, 68522615, 1593811),
        (230, 20306309, 12369, 68295781, 1536981),
        (231, 20166043, 11895, 68182646, 1509331),
    ]
    p = 100000000
    intervals = {}
    for k, *row in rows:
        for i, z in zip(row, (900, 36, 1525, 293)):
            assert (i**100)*1800**k <= p**100*z**k < (i+1)**100*1800**k
        c = p+sum(t*r for t, r in zip([2, 1, -2, -2], row))
        intervals[k] = (c-4, c+3)
    assert intervals[50][1] < 0
    assert intervals[150][0] > intervals[228][1]
    assert intervals[230][1] < min(intervals[228][0], intervals[231][0])
    assert p+2*rows[-1][1]-2*(rows[2][3]+rows[2][4]+2) > 99000
    print("Both target scans and the 20 separate power enclosures agree.")


if __name__ == "__main__":
    copy_test()
    tied_ends()
    certificate()
