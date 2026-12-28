"""Integer counts of product levels and exact tests at the endpoint thresholds."""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction as Q

if not __debug__:
    raise SystemExit("Verification requires assertions. Disable Python optimization.")


def prod(u, v):
    z = Counter()
    for i, a in u.items():
        for j, b in v.items():
            z[i*j] += a*b
    return z


def powers(u, n):
    a = [Counter({1: 1})]
    for _ in range(n):
        a.append(prod(a[-1], Counter(u)))
    return a


def gap(x, y, t):
    return sum((k-t)*(y[k]-x[k]) for k in x.keys() | y.keys() if k > t)


def ordered(x, y):
    assert sum(x.values()) == sum(y.values())
    assert sum(k*v for k, v in x.items()) == sum(k*v for k, v in y.items())
    # Advance the hinge total between consecutive thresholds.
    last = slope = value = 0
    neg = False
    for k in sorted(x.keys() | y.keys(), reverse=True):
        value += (last-k)*slope
        neg |= value < 0
        slope += y[k]-x[k]
        last = k
    assert value == slope == 0
    return not neg


def control():
    # A majorized pair, then the four-component catalysis example with a zero.
    a, b = powers([3, 3, 2], 4), powers([5, 2, 1], 4)
    assert all(ordered(x, y) for x, y in zip(a, b))
    x, y, c = map(Counter, ([8, 8, 2, 2], [10, 5, 5, 0], [3, 2]))
    assert not ordered(x, y)
    assert ordered(prod(x, c), prod(y, c))
    print("Majorized base and zero-entry catalyst control confirmed.")


def window(x, y, t, b, m, n):
    ax, ay = powers(x, n), powers(y, n)
    actual = gap(ax[n], ay[n], t*b**(n-1))
    predicted = n*(b*m)**(n-1)*gap(ax[1], ay[1], t)
    assert actual == predicted, ("endpoint", n, t, actual, predicted)
    return actual


def boundary(mutate):
    for n in range(1, 10):
        t = Q(25) if mutate else Q(250, 9)
        assert window([90, 39, 39, 12, 11], [90, 50, 25, 25, 1], t, 90, 1, n) < 0
        assert window([90, 90, 39, 39, 12, 11, 0],
                      [90, 90, 50, 25, 25, 1, 0], Q(250, 9), 90, 2, n) < 0
        assert window([38, 38, 15, 14, 1], [50, 25, 25, 5, 1], 25, 1, 1, n) < 0
        assert window([38, 38, 15, 14, 1, 1], [50, 25, 25, 5, 1, 1], 25, 1, 2, n) < 0
        # The first changed entry need not be the runner-up.
        assert window([100, 80, 31, 20, 19], [100, 80, 35, 25, 10],
                      Q(35*80, 100), 100, 1, n) > 0
        assert window([60, 26, 24, 6, 5], [62, 28, 20, 6, 5], 24, 5, 1, n) > 0
    print("Both endpoint identities confirmed through 9 copies, including repeated extremes.")


def example():
    to_int = lambda m: ([m.numerator] + [i*m.denominator for i in (39, 39, 12, 11)],
                        [m.numerator] + [i*m.denominator for i in (50, 25, 25, 1)])
    u, v = (39, 39, 12, 11), (50, 25, 25, 1)
    a, b = powers(u, 3), powers(v, 3)
    assert [ordered(a[i], b[i]) for i in range(1, 4)] == [False, True, True]
    assert ordered(prod(a[1], Counter([3, 2])), prod(b[1], Counter([3, 2])))
    lo, hi, end = Q(1167, 22), Q(2500, 31), Q(625, 7)
    grid = {Q(i) for i in range(50, 101)}
    grid.update(r+e for r in (lo, hi, end) for e in (Q(-1, 1000), 0, Q(1, 1000)))
    for m in sorted(grid):
        x, y = to_int(m)
        ax, ay = powers(x, 8), powers(y, 8)
        for n in range(1, 9):
            want = (lo <= m <= hi) if n == 2 else n >= 3 and m <= end
            assert ordered(ax[n], ay[n]) == want, (m, n)
    # The hinge formula on the negative interval and each piece of its square.
    assert {i for i in (a[1].keys() | b[1].keys()) if 22 < i < 28} == {25}
    assert [gap(a[1], b[1], i) for i in (22, 25, 28)] == [0, -3, 0]
    assert {i for i in (a[2].keys() | b[2].keys()) if i >= 1100} == {1250, 1521, 2500}
    assert [gap(a[2], b[2], i) for i in (1100, 1250, 1521, 2500)] == [316, 166, 979, 0]
    assert 25*166 > 3*1250 and 44*lo == 2334 and 31*hi == 28*end == 2500
    print(f"Copy tests confirmed for {len(grid)} exact parameters through 8 copies.")
    print("Exact thresholds", lo, hi, end)


def p_floor(r, p):
    # Floor of 10^8 times the (p/100)-th power.
    top = r.numerator**p*10**800
    den = r.denominator**p
    left, right = 0, 10**8
    while right-left > 1:
        mid = (right+left)//2
        if mid**100*den <= top:
            left = mid
        else:
            right = mid
    assert left**100*den <= top < right**100*den
    return left


def separation():
    s = Q(50)+Q(2500, 71)
    assert (s*s+(101-s)**2)/2 > 50**2+2*25**2+1 == 3751
    b = Q(50)+Q(2500, 72)
    assert b/100 == Q(61, 72) and (101-b)/100 == Q(293, 1800)
    bases = [Q(1, 2), Q(1, 50), Q(61, 72), Q(293, 1800)]
    table = {k: [p_floor(r, k) for r in bases] for k in (50, 150, 228, 230, 231)}
    out = [10**8+2*i+j-2*h-2*l for i, j, h, l in table.values()]
    assert out == [-9217315, 1894158, 960074, 959463, 960027]
    assert out[0]+3 < 0 < out[3]-4
    assert min(out[2], out[4])-4 > out[3]+3 and out[1]-4 > out[2]+3
    assert 10**8+2*table[231][0]-2*sum(table[228][2:])-4 > 99000
    for k, row in table.items():
        print(k, *row)
    print("Moment sign tests at shared weights 71 and 72 confirmed.")


if __name__ == "__main__":
    p = ArgumentParser()
    g = p.add_mutually_exclusive_group()
    g.add_argument("--base", action="store_true")
    g.add_argument("--mutate", action="store_true")
    args = p.parse_args()
    if args.base:
        control()
    else:
        boundary(args.mutate)
        example()
        separation()
